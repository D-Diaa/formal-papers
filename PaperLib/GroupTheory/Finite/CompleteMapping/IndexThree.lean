module

public import PaperLib.GroupTheory.Finite.CompleteMapping.Orthomorphism
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Index-Three Normal Subgroups and Collapsed Permutation Matrices of Orthomorphisms

For a subgroup $H \le G$ and coset representatives $d : \mathrm{Fin}\,s \to G$, the *collapsed
permutation matrix* of $\theta : G \to G$ counts elements $h \in H$ with $\theta(d_j h) \in d_i H$.
When $H \trianglelefteq G$ has index $3$ with cosets $H, aH, bH$ and $\theta$ is an orthomorphism,
row, column, and diagonal sums force the collapsed permutation matrix to be symmetric and
anti-circulant with first row $(\alpha, \beta, \gamma)$ satisfying $\alpha + \beta + \gamma = |H|$
and $\alpha \ge 1$ for normalized $\theta$.

Partitioning $\mathrm{Orth}(G)$ into $\mathcal{O}(\alpha, \beta, \gamma)$ and analyzing the
homology and right-translation actions yields the class-reduction identities for $|H| = 4$ and
$|H| = 5$.

## Main definitions

- `PaperLib.Group.blockSubmatrix`, `PaperLib.Group.collapsedPermMatrix`: block submatrices and
  collapsed permutation matrices along coset representatives.
- `PaperLib.Subgroup.IsIndexThreeTriple`, `PaperLib.Subgroup.IsIndexThreeTriple.cosetRep`,
  `PaperLib.Subgroup.IsIndexThreeTriple.cosetEquiv`: index-$3$ normal subgroup triples, canonical
  coset representatives, and explicit coset decomposition.
- `PaperLib.Group.orthClass`, `PaperLib.Group.orthClassFinset`, `PaperLib.Group.deltaSet`:
  orthomorphism classes $\mathcal{O}(\alpha, \beta, \gamma)$ and coset cells $\Delta_{i, j}$.

## Main results

- `PaperLib.Group.blockSubmatrix_apply`, `PaperLib.Group.collapsedPermMatrix_apply`,
  `PaperLib.Group.collapsedPermMatrix_apply_eq_card`: entrywise evaluation and cardinality formula
  for collapsed permutation matrices.
- `PaperLib.Subgroup.isIndexThreeTriple_def`, `PaperLib.Subgroup.isIndexThreeTriple_iff`,
  `PaperLib.Subgroup.IsIndexThreeTriple.cosetRep_bijective`: characterization and coset algebra
  for index-$3$ normal subgroup triples.
- `PaperLib.Group.collapsedPermMatrix_index_three_sum`,
  `PaperLib.Group.collapsedPermMatrix_index_three`,
  `PaperLib.Group.one_le_collapsedPermMatrix_zero_zero`: symmetric anti-circulant structure of the
  collapsed permutation matrix for index $3$.
- `PaperLib.Group.mem_orthClassFinset`, `PaperLib.Group.mem_orthClass_iff`,
  `PaperLib.Group.exists_unique_mem_orthClass`, `PaperLib.Group.inv_mem_orthClass_iff`,
  `PaperLib.Group.card_deltaSet_eq_collapsedPermMatrix`,
  `PaperLib.Group.biUnion_deltaSet_eq_coset`, `PaperLib.Group.biUnion_image_deltaSet_eq_coset`:
  class partition, inversion invariance, and coset-cell identities.
- `PaperLib.Group.homology_mem_orthClass_swap_iff`,
  `PaperLib.Group.card_orthClass_swap_of_mulAut`,
  `PaperLib.Group.homology_mem_orthClass_invariant_iff`,
  `PaperLib.Group.homology_conj_mem_orthClass_iff`, `PaperLib.Group.card_orthClass_mul_eq`:
  homology symmetry, conjugation invariance, and
  $|\mathcal{O}(\alpha, \beta, 1)| = \alpha |\mathcal{O}(1, \alpha, \beta)|$.
- `PaperLib.Group.card_normalizedOrthomorphism_of_index_three_card_four`,
  `PaperLib.Group.card_normalizedOrthomorphism_of_index_three_card_five`,
  `PaperLib.Group.zmodThreeProdZModFour_card_normalizedOrthomorphism`,
  `PaperLib.Group.zmodThreeProdZModFive_card_normalizedOrthomorphism`: class-reduction theorems for
  $|H| = 4$ and $|H| = 5$, with non-degenerate witnesses on
  $(\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$ and
  $(\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/5\mathbb{Z})$.

## References

- A. B. Evans, *Orthomorphism Graphs of Groups*, Lecture Notes in Mathematics 1535, Springer,
  1992, doi:10.1007/bfb0092363.
- A. B. Evans, *Orthogonal Latin Squares Based on Groups*, Developments in Mathematics 57,
  Springer, 2018, doi:10.1007/978-3-319-94430-2.
-/

public section

open scoped Pointwise

namespace PaperLib

/-! ### 1. Collapsed Permutation Matrices -/

namespace Group

open scoped Matrix

/-- The $(i, j)$-block submatrix of `permMatrix θ` indexed by $H \le G$ along coset
representatives $d : \mathrm{Fin}\,s \to G$, with $(h_1, h_2)$-entry
`permMatrix θ (d i * h₁) (d j * h₂)`. -/
@[expose] def blockSubmatrix {G : Type*} [Group G] [DecidableEq G] {s : ℕ} (θ : G → G)
    (H : Subgroup G) (d : Fin s → G) (i j : Fin s) : Matrix H H ℕ :=
  Matrix.of fun h₁ h₂ ↦ permMatrix θ (d i * h₁) (d j * h₂)

/-- Entrywise evaluation of `Group.blockSubmatrix`. -/
@[simp] theorem blockSubmatrix_apply {G : Type*} [Group G] [DecidableEq G] {s : ℕ}
    (θ : G → G) (H : Subgroup G) (d : Fin s → G) (i j : Fin s) (h₁ h₂ : H) :
    blockSubmatrix θ H d i j h₁ h₂ = permMatrix θ (d i * h₁) (d j * h₂) := rfl

/-- The $s \times s$ collapsed permutation matrix of $\theta : G \to G$ with respect to $H \le G$
and representatives $d : \mathrm{Fin}\,s \to G$, summing each block `blockSubmatrix θ H d i j`. -/
@[expose] def collapsedPermMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G] {s : ℕ}
    (θ : G → G) (H : Subgroup G) [DecidablePred (· ∈ H)] (d : Fin s → G) :
    Matrix (Fin s) (Fin s) ℕ :=
  Matrix.of fun i j ↦ ∑ h₁ : H, ∑ h₂ : H, permMatrix θ (d i * h₁) (d j * h₂)

/-- Entrywise evaluation of `Group.collapsedPermMatrix`. -/
@[simp] theorem collapsedPermMatrix_apply {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {s : ℕ} (θ : G → G) (H : Subgroup G) [DecidablePred (· ∈ H)] (d : Fin s → G)
    (i j : Fin s) :
    collapsedPermMatrix θ H d i j =
      ∑ h₁ : H, ∑ h₂ : H, permMatrix θ (d i * h₁) (d j * h₂) := rfl

private theorem collapsedPermMatrix_apply_eq_card_aux {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {s : ℕ} (θ : G → G) (H : Subgroup G) [DecidablePred (· ∈ H)]
    (d : Fin s → G) (i j : Fin s) :
    collapsedPermMatrix θ H d i j =
      (Finset.univ.filter fun h : H ↦ (d i)⁻¹ * θ (d j * h) ∈ (H : Set G)).card := by
  classical
  rw [collapsedPermMatrix_apply, Finset.sum_comm, Finset.card_filter]
  refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
  split_ifs with hmem
  · let h₀ : H := ⟨(d i)⁻¹ * θ (d j * h₂), hmem⟩
    have heq : ∀ h₁ : H, (θ (d j * h₂) = d i * h₁) ↔ h₁ = h₀ := fun h₁ ↦ by
      rw [Subtype.ext_iff, eq_inv_mul_iff_mul_eq, eq_comm]
    simp only [permMatrix_apply]; simp_rw [heq]; simp
  · refine Finset.sum_eq_zero fun h₁ _ ↦ ?_
    rw [permMatrix_apply, ite_eq_right]
    intro heq; exact hmem (by rw [heq, inv_mul_cancel_left]; exact h₁.2)

end Group

/-! ### 2. Index-Three Normal Subgroup Triples -/

namespace Group.IndexThree

/-- Left coset membership `x ∈ a • (H : Set G)` is decidable when `H` has decidable
membership. -/
scoped instance instDecidableMemLeftCoset {G : Type*} [Group G] (H : Subgroup G)
    [DecidablePred (· ∈ H)] (a : G) : DecidablePred (· ∈ a • (H : Set G)) :=
  fun x ↦ decidable_of_iff (a⁻¹ * x ∈ H) (_root_.mem_leftCoset_iff a).symm

end Group.IndexThree

open scoped Group.IndexThree

namespace Subgroup

/-- A triple `(H, a, b)` of a subgroup $H \le G$ and elements $a, b \in G$ is an *index-three
triple* if $H \trianglelefteq G$ has index $3$ and $1, a, b$ lie in pairwise distinct left
cosets of $H$. -/
def IsIndexThreeTriple {G : Type*} [Group G] (H : Subgroup G) (a b : G) : Prop :=
  H.Normal ∧ H.index = 3 ∧ a ∉ H ∧ b ∉ H ∧ a⁻¹ * b ∉ H

/-- Definitional unfolding of `PaperLib.Subgroup.IsIndexThreeTriple`. -/
theorem isIndexThreeTriple_def {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    IsIndexThreeTriple H a b ↔ H.Normal ∧ H.index = 3 ∧ a ∉ H ∧ b ∉ H ∧ a⁻¹ * b ∉ H := Iff.rfl

/-- Characterization of `PaperLib.Subgroup.IsIndexThreeTriple`. -/
@[grind =] theorem isIndexThreeTriple_iff {G : Type*} [Group G] {H : Subgroup G} {a b : G} :
    IsIndexThreeTriple H a b ↔ H.Normal ∧ H.index = 3 ∧ a ∉ H ∧ b ∉ H ∧ a⁻¹ * b ∉ H := Iff.rfl

namespace IsIndexThreeTriple

section Basic

variable {G : Type*} [Group G] {H : Subgroup G} {a b : G}

/-- Normality of $H$ extracted from `Subgroup.IsIndexThreeTriple`. -/
theorem normal (hHab : IsIndexThreeTriple H a b) : H.Normal := hHab.1

/-- Index $[G : H] = 3$ extracted from `Subgroup.IsIndexThreeTriple`. -/
theorem index_eq (hHab : IsIndexThreeTriple H a b) : H.index = 3 := hHab.2.1

/-- Membership exclusion $a \notin H$ extracted from `Subgroup.IsIndexThreeTriple`. -/
theorem a_notMem (hHab : IsIndexThreeTriple H a b) : a ∉ H := hHab.2.2.1

/-- Membership exclusion $b \notin H$ extracted from `Subgroup.IsIndexThreeTriple`. -/
theorem b_notMem (hHab : IsIndexThreeTriple H a b) : b ∉ H := hHab.2.2.2.1

/-- Membership exclusion $a^{-1} b \notin H$ extracted from `Subgroup.IsIndexThreeTriple`. -/
theorem inv_mul_notMem (hHab : IsIndexThreeTriple H a b) : a⁻¹ * b ∉ H := hHab.2.2.2.2

/-- The canonical coset representatives `![1, a, b]` for an index-three triple. -/
@[expose] def cosetRep (_hHab : IsIndexThreeTriple H a b) : Fin 3 → G := ![1, a, b]

/-- Evaluation of `cosetRep` at `0`. -/
@[simp] theorem cosetRep_zero (hHab : IsIndexThreeTriple H a b) : hHab.cosetRep 0 = 1 := rfl

/-- Evaluation of `cosetRep` at `1`. -/
@[simp] theorem cosetRep_one (hHab : IsIndexThreeTriple H a b) : hHab.cosetRep 1 = a := rfl

/-- Evaluation of `cosetRep` at `2`. -/
@[simp] theorem cosetRep_two (hHab : IsIndexThreeTriple H a b) : hHab.cosetRep 2 = b := rfl

/-- The canonical coset representatives `![1, a, b]` map `Fin 3` bijectively onto $G / H$. -/
theorem cosetRep_bijective (hHab : IsIndexThreeTriple H a b) :
    Function.Bijective (fun i ↦ (hHab.cosetRep i : G ⧸ H)) := by
  have hinj : Function.Injective (fun i ↦ (hHab.cosetRep i : G ⧸ H)) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> dsimp at hij
    · rfl
    · exact absurd (by simpa using QuotientGroup.eq.mp hij) hHab.a_notMem
    · exact absurd (by simpa using QuotientGroup.eq.mp hij) hHab.b_notMem
    · exact absurd (H.inv_mem_iff.mp (by simpa using QuotientGroup.eq.mp hij)) hHab.a_notMem
    · rfl
    · exact absurd (QuotientGroup.eq.mp hij) hHab.inv_mul_notMem
    · exact absurd (H.inv_mem_iff.mp (by simpa using QuotientGroup.eq.mp hij)) hHab.b_notMem
    · exact absurd (by simpa using H.inv_mem (QuotientGroup.eq.mp hij)) hHab.inv_mul_notMem
    · rfl
  have hfin : Finite (G ⧸ H) :=
    Nat.finite_of_card_ne_zero (by rw [← _root_.Subgroup.index_eq_card, hHab.index_eq]; omega)
  let _ := Fintype.ofFinite (G ⧸ H)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin,
    ← _root_.Subgroup.index_eq_card, hHab.index_eq]

/-- Every element of $G$ lies in `hHab.cosetRep i • (H : Set G)` for a unique `i : Fin 3`. -/
theorem exists_unique_cosetRep (hHab : IsIndexThreeTriple H a b) (g : G) :
    ∃! i : Fin 3, g ∈ hHab.cosetRep i • (H : Set G) := by
  obtain ⟨i, hi⟩ := hHab.cosetRep_bijective.surjective (g : G ⧸ H)
  refine ⟨i, (_root_.mem_leftCoset_iff _).mpr (QuotientGroup.eq.mp hi), fun j hj ↦ ?_⟩
  exact hHab.cosetRep_bijective.injective
    (QuotientGroup.eq.mpr ((_root_.mem_leftCoset_iff _).mp hj) |>.trans hi.symm)

/-- Every element of $G$ lies in $H$, $aH$, or $bH$. -/
theorem mem_or_mem_or_mem (hHab : IsIndexThreeTriple H a b) (g : G) :
    g ∈ (H : Set G) ∨ g ∈ a • (H : Set G) ∨ g ∈ b • (H : Set G) := by
  obtain ⟨i, hi, -⟩ := hHab.exists_unique_cosetRep g
  fin_cases i
  · exact Or.inl (by simpa using hi)
  · exact Or.inr (Or.inl (by simpa using hi))
  · exact Or.inr (Or.inr (by simpa using hi))

/-- The three cosets `hHab.cosetRep i • (H : Set G)` are pairwise disjoint. -/
theorem pairwiseDisjoint_coset (hHab : IsIndexThreeTriple H a b) :
    Pairwise fun i j : Fin 3 ↦ Disjoint (hHab.cosetRep i • (H : Set G))
      (hHab.cosetRep j • (H : Set G)) := by
  intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
  exact hij (hHab.cosetRep_bijective.injective
    ((QuotientGroup.eq.mpr ((_root_.mem_leftCoset_iff _).mp hxi)).trans
      (QuotientGroup.eq.mpr ((_root_.mem_leftCoset_iff _).mp hxj)).symm))

/-- The cosets $H$ and $aH$ are disjoint. -/
theorem disjoint_coe_smul_left (hHab : IsIndexThreeTriple H a b) :
    Disjoint (H : Set G) (a • (H : Set G)) := by
  simpa using hHab.pairwiseDisjoint_coset (by decide : (0 : Fin 3) ≠ 1)

/-- The cosets $H$ and $bH$ are disjoint. -/
theorem disjoint_coe_smul_right (hHab : IsIndexThreeTriple H a b) :
    Disjoint (H : Set G) (b • (H : Set G)) := by
  simpa using hHab.pairwiseDisjoint_coset (by decide : (0 : Fin 3) ≠ 2)

/-- The cosets $aH$ and $bH$ are disjoint. -/
theorem disjoint_smul_smul (hHab : IsIndexThreeTriple H a b) :
    Disjoint (a • (H : Set G)) (b • (H : Set G)) := by
  simpa using hHab.pairwiseDisjoint_coset (by decide : (1 : Fin 3) ≠ 2)

private theorem mk_eq_one_iff (hHab : IsIndexThreeTriple H a b) (x : G) :
    (x : G ⧸ H) = @OfNat.ofNat (G ⧸ H) 1 (@One.toOfNat1 _
      (@QuotientGroup.Quotient.group G _ H hHab.normal).toOne) ↔ x ∈ H := by
  have : H.Normal := hHab.normal; exact QuotientGroup.eq_one_iff x

private theorem mk_eq_smul_iff (c x : G) : (x : G ⧸ H) = c ↔ x ∈ c • (H : Set G) := by
  rw [eq_comm, QuotientGroup.eq, ← SetLike.mem_coe, ← _root_.mem_leftCoset_iff]

private theorem a_mul_b_mem (hHab : IsIndexThreeTriple H a b) : a * b ∈ H := by
  rcases hHab.mem_or_mem_or_mem (a * b) with h | h | h
  · exact h
  · rw [_root_.mem_leftCoset_iff, inv_mul_cancel_left] at h; exact absurd h hHab.b_notMem
  · rw [_root_.mem_leftCoset_iff] at h
    have hconj := hHab.normal.conj_mem _ h b
    rw [show b * (b⁻¹ * (a * b)) * b⁻¹ = a by group] at hconj; exact absurd hconj hHab.a_notMem

private theorem b_mul_a_mem (hHab : IsIndexThreeTriple H a b) : b * a ∈ H := by
  rcases hHab.mem_or_mem_or_mem (b * a) with h | h | h
  · exact h
  · rw [_root_.mem_leftCoset_iff] at h
    have hconj := hHab.normal.conj_mem _ h a
    rw [show a * (a⁻¹ * (b * a)) * a⁻¹ = b by group] at hconj; exact absurd hconj hHab.b_notMem
  · rw [_root_.mem_leftCoset_iff, inv_mul_cancel_left] at h; exact absurd h hHab.a_notMem

private theorem a_mul_a_mem_b (hHab : IsIndexThreeTriple H a b) : a * a ∈ b • (H : Set G) := by
  rcases hHab.mem_or_mem_or_mem (a * a) with h | h | h
  · have hmul := H.mul_mem (H.inv_mem hHab.a_mul_b_mem) h
    rw [show (a * b)⁻¹ * (a * a) = b⁻¹ * a by group] at hmul
    exact absurd (by simpa using H.inv_mem hmul) hHab.inv_mul_notMem
  · rw [_root_.mem_leftCoset_iff, inv_mul_cancel_left] at h; exact absurd h hHab.a_notMem
  · exact h

private theorem b_mul_b_mem_a (hHab : IsIndexThreeTriple H a b) : b * b ∈ a • (H : Set G) := by
  rcases hHab.mem_or_mem_or_mem (b * b) with h | h | h
  · have hmul := H.mul_mem (H.inv_mem hHab.b_mul_a_mem) h
    rw [show (b * a)⁻¹ * (b * b) = a⁻¹ * b by group] at hmul
    exact absurd hmul hHab.inv_mul_notMem
  · exact h
  · rw [_root_.mem_leftCoset_iff, inv_mul_cancel_left] at h; exact absurd h hHab.b_notMem

/-- In $G / H$, the coset representatives `hHab.cosetRep` form a homomorphism from `Fin 3`. -/
theorem cosetRep_add_mk (hHab : IsIndexThreeTriple H a b) (i j : Fin 3) :
    (hHab.cosetRep (i + j) : G ⧸ H) = hHab.cosetRep i * hHab.cosetRep j := by
  have hn : H.Normal := hHab.normal
  fin_cases i <;> fin_cases j <;> dsimp
  all_goals first
    | simp
    | exact ((mk_eq_smul_iff b (a * a)).mpr hHab.a_mul_a_mem_b).symm
    | exact ((hHab.mk_eq_one_iff (a * b)).mpr hHab.a_mul_b_mem).symm
    | exact ((hHab.mk_eq_one_iff (b * a)).mpr hHab.b_mul_a_mem).symm
    | exact ((mk_eq_smul_iff a (b * b)).mpr hHab.b_mul_b_mem_a).symm

/-- Product of an element of $aH$ and an element of $bH$ lies in $H$. -/
theorem mul_mem_of_mem_a_mem_b (hHab : IsIndexThreeTriple H a b) {x y : G}
    (hx : x ∈ a • (H : Set G)) (hy : y ∈ b • (H : Set G)) : x * y ∈ H := by
  have hn : H.Normal := hHab.normal
  rw [← hHab.mk_eq_one_iff, QuotientGroup.mk_mul, (mk_eq_smul_iff a x).mpr hx,
    (mk_eq_smul_iff b y).mpr hy]; exact (hHab.mk_eq_one_iff (a * b)).mpr hHab.a_mul_b_mem

/-- Product of an element of $bH$ and an element of $aH$ lies in $H$. -/
theorem mul_mem_of_mem_b_mem_a (hHab : IsIndexThreeTriple H a b) {x y : G}
    (hx : x ∈ b • (H : Set G)) (hy : y ∈ a • (H : Set G)) : x * y ∈ H := by
  have hn : H.Normal := hHab.normal
  rw [← hHab.mk_eq_one_iff, QuotientGroup.mk_mul, (mk_eq_smul_iff b x).mpr hx,
    (mk_eq_smul_iff a y).mpr hy]; exact (hHab.mk_eq_one_iff (b * a)).mpr hHab.b_mul_a_mem

/-- Product of two elements of $aH$ lies in $bH$. -/
theorem mul_mem_b_of_mem_a (hHab : IsIndexThreeTriple H a b) {x y : G}
    (hx : x ∈ a • (H : Set G)) (hy : y ∈ a • (H : Set G)) : x * y ∈ b • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_mul, (mk_eq_smul_iff a x).mpr hx,
    (mk_eq_smul_iff a y).mpr hy]; exact (mk_eq_smul_iff b (a * a)).mpr hHab.a_mul_a_mem_b

/-- Product of two elements of $bH$ lies in $aH$. -/
theorem mul_mem_a_of_mem_b (hHab : IsIndexThreeTriple H a b) {x y : G}
    (hx : x ∈ b • (H : Set G)) (hy : y ∈ b • (H : Set G)) : x * y ∈ a • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_mul, (mk_eq_smul_iff b x).mpr hx,
    (mk_eq_smul_iff b y).mpr hy]; exact (mk_eq_smul_iff a (b * b)).mpr hHab.b_mul_b_mem_a

/-- Inverse of an element of $aH$ lies in $bH$. -/
theorem inv_mem_b_of_mem_a (hHab : IsIndexThreeTriple H a b) {x : G}
    (hx : x ∈ a • (H : Set G)) : x⁻¹ ∈ b • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_inv, (mk_eq_smul_iff a x).mpr hx]
  exact inv_eq_of_mul_eq_one_right ((hHab.mk_eq_one_iff (a * b)).mpr hHab.a_mul_b_mem)

/-- Inverse of an element of $bH$ lies in $aH$. -/
theorem inv_mem_a_of_mem_b (hHab : IsIndexThreeTriple H a b) {x : G}
    (hx : x ∈ b • (H : Set G)) : x⁻¹ ∈ a • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_inv, (mk_eq_smul_iff b x).mpr hx]
  exact inv_eq_of_mul_eq_one_right ((hHab.mk_eq_one_iff (b * a)).mpr hHab.b_mul_a_mem)

/-- Conjugation by any $g \in G$ preserves $aH$. -/
theorem conj_mem_a_of_mem_a (hHab : IsIndexThreeTriple H a b) {x : G}
    (hx : x ∈ a • (H : Set G)) (g : G) : g * x * g⁻¹ ∈ a • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    (mk_eq_smul_iff a x).mpr hx]
  rcases hHab.mem_or_mem_or_mem g with hg | hg | hg
  · rw [(hHab.mk_eq_one_iff g).mpr hg]; simp
  · rw [(mk_eq_smul_iff a g).mpr hg]; simp
  · rw [(mk_eq_smul_iff b g).mpr hg, ← QuotientGroup.mk_mul,
      (hHab.mk_eq_one_iff (b * a)).mpr hHab.b_mul_a_mem, one_mul]
    exact inv_eq_of_mul_eq_one_right ((hHab.mk_eq_one_iff (b * a)).mpr hHab.b_mul_a_mem)

/-- Conjugation by any $g \in G$ preserves $bH$. -/
theorem conj_mem_b_of_mem_b (hHab : IsIndexThreeTriple H a b) {x : G}
    (hx : x ∈ b • (H : Set G)) (g : G) : g * x * g⁻¹ ∈ b • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    (mk_eq_smul_iff b x).mpr hx]
  rcases hHab.mem_or_mem_or_mem g with hg | hg | hg
  · rw [(hHab.mk_eq_one_iff g).mpr hg]; simp
  · rw [(mk_eq_smul_iff a g).mpr hg, ← QuotientGroup.mk_mul,
      (hHab.mk_eq_one_iff (a * b)).mpr hHab.a_mul_b_mem, one_mul]
    exact inv_eq_of_mul_eq_one_right ((hHab.mk_eq_one_iff (a * b)).mpr hHab.a_mul_b_mem)
  · rw [(mk_eq_smul_iff b g).mpr hg]; simp

/-- Left multiplication by $h \in H$ preserves $aH$. -/
theorem mul_mem_a_of_mem_left (hHab : IsIndexThreeTriple H a b) {h x : G}
    (hh : h ∈ H) (hx : x ∈ a • (H : Set G)) : h * x ∈ a • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_mul, (hHab.mk_eq_one_iff h).mpr hh,
    (mk_eq_smul_iff a x).mpr hx, one_mul]

/-- Right multiplication by $h \in H$ preserves $aH$. -/
theorem mul_mem_a_of_mem_right (hHab : IsIndexThreeTriple H a b) {x h : G}
    (hx : x ∈ a • (H : Set G)) (hh : h ∈ H) : x * h ∈ a • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_mul, (mk_eq_smul_iff a x).mpr hx,
    (hHab.mk_eq_one_iff h).mpr hh, mul_one]

/-- Left multiplication by $h \in H$ preserves $bH$. -/
theorem mul_mem_b_of_mem_left (hHab : IsIndexThreeTriple H a b) {h x : G}
    (hh : h ∈ H) (hx : x ∈ b • (H : Set G)) : h * x ∈ b • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_mul, (hHab.mk_eq_one_iff h).mpr hh,
    (mk_eq_smul_iff b x).mpr hx, one_mul]

/-- Right multiplication by $h \in H$ preserves $bH$. -/
theorem mul_mem_b_of_mem_right (hHab : IsIndexThreeTriple H a b) {x h : G}
    (hx : x ∈ b • (H : Set G)) (hh : h ∈ H) : x * h ∈ b • (H : Set G) := by
  have hn : H.Normal := hHab.normal
  rw [← mk_eq_smul_iff, QuotientGroup.mk_mul, (mk_eq_smul_iff b x).mpr hx,
    (hHab.mk_eq_one_iff h).mpr hh, mul_one]

/-- Explicit coset decomposition `Fin 3 × H ≃ G` induced by `hHab.cosetRep`. -/
@[expose] def cosetEquiv (hHab : IsIndexThreeTriple H a b) [DecidablePred (· ∈ H)] :
    Fin 3 × H ≃ G where
  toFun p := hHab.cosetRep p.1 * p.2
  invFun g :=
    let i := if g ∈ H then (0 : Fin 3) else if g ∈ a • (H : Set G) then 1 else 2
    ⟨i, ⟨(hHab.cosetRep i)⁻¹ * g, by
      rcases hHab.mem_or_mem_or_mem g with hg | hg | hg
      · have hgH : g ∈ H := hg; have hi : i = 0 := by simp [i, hgH]
        simpa [hi] using hgH
      · have hg0 : g ∉ H := Set.disjoint_right.mp hHab.disjoint_coe_smul_left hg
        have hi : i = 1 := by simp [i, hg0, hg]
        rw [_root_.mem_leftCoset_iff] at hg; simpa [hi] using hg
      · have hg0 : g ∉ H := Set.disjoint_right.mp hHab.disjoint_coe_smul_right hg
        have hg1 : g ∉ a • (H : Set G) := Set.disjoint_right.mp hHab.disjoint_smul_smul hg
        have hi : i = 2 := by simp [i, hg0, hg1]
        rw [_root_.mem_leftCoset_iff] at hg; simpa [hi] using hg⟩⟩
  left_inv := fun ⟨i, h⟩ ↦ by
    fin_cases i
    · ext <;> simp
    · have ha : a * h ∈ a • (H : Set G) := mem_leftCoset a h.2
      have ha0 : a * h ∉ H := Set.disjoint_right.mp hHab.disjoint_coe_smul_left ha
      ext <;> simp [ha0, ha]
    · have hb : b * h ∈ b • (H : Set G) := mem_leftCoset b h.2
      have hb0 : b * h ∉ H := Set.disjoint_right.mp hHab.disjoint_coe_smul_right hb
      have hb1 : b * h ∉ a • (H : Set G) := Set.disjoint_right.mp hHab.disjoint_smul_smul hb
      ext <;> simp [hb0, hb1]
  right_inv g := mul_inv_cancel_left _ g

/-- Applying `hHab.cosetEquiv` multiplies the coset representative and subgroup element. -/
@[simp] theorem cosetEquiv_apply (hHab : IsIndexThreeTriple H a b) [DecidablePred (· ∈ H)]
    (p : Fin 3 × H) : hHab.cosetEquiv p = hHab.cosetRep p.1 * p.2 := rfl

end Basic

end IsIndexThreeTriple

end Subgroup

/-! ### 3. Collapsed Permutation Matrix of Index Three -/

namespace Group

open scoped Matrix

/-- For any $d : \mathrm{Fin}\,s \to G$ and $H \le G$, the $(i, j)$-entry of
`collapsedPermMatrix θ H d` equals $|\{h \in H : \theta(d_j h) \in d_i H\}|$. -/
theorem collapsedPermMatrix_apply_eq_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {s : ℕ} (θ : G → G) (H : Subgroup G) [DecidablePred (· ∈ H)] (d : Fin s → G)
    (i j : Fin s) :
    collapsedPermMatrix θ H d i j =
      (Finset.univ.filter fun h : H ↦ θ (d j * h) ∈ (d i : G) • (H : Set G)).card := by
  rw [collapsedPermMatrix_apply_eq_card_aux]; simp only [_root_.mem_leftCoset_iff]

private lemma collapsedPermMatrix_row_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) (i : Fin 3) :
    ∑ j : Fin 3, collapsedPermMatrix θ H hHab.cosetRep i j = Fintype.card H := by
  have hrow := (isOrthomorphism_iff_permMatrix hθ.bijective).mp hθ |>.1
  simp_rw [collapsedPermMatrix_apply]; rw [Finset.sum_comm]
  have h1 : ∀ h₁ : H,
      (∑ j : Fin 3, ∑ h₂ : H, permMatrix θ (hHab.cosetRep i * h₁) (hHab.cosetRep j * h₂)) = 1 :=
    fun h₁ ↦ by
      rw [← Fintype.sum_prod_type
        (fun p : Fin 3 × H ↦ permMatrix θ (hHab.cosetRep i * h₁) (hHab.cosetRep p.1 * p.2))]
      exact (Fintype.sum_equiv hHab.cosetEquiv
        (fun p ↦ permMatrix θ (hHab.cosetRep i * h₁) (hHab.cosetRep p.1 * p.2))
        (fun x ↦ permMatrix θ (hHab.cosetRep i * h₁) x) (fun _ ↦ rfl)).trans
        (hrow (hHab.cosetRep i * h₁))
  simp_rw [h1]; simp

private lemma collapsedPermMatrix_col_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) (j : Fin 3) :
    ∑ i : Fin 3, collapsedPermMatrix θ H hHab.cosetRep i j = Fintype.card H := by
  have hcol := (isOrthomorphism_iff_permMatrix hθ.bijective).mp hθ |>.2.1
  simp_rw [collapsedPermMatrix_apply]
  have hswap : ∀ i : Fin 3,
      (∑ h₁ : H, ∑ h₂ : H, permMatrix θ (hHab.cosetRep i * h₁) (hHab.cosetRep j * h₂)) =
        ∑ h₂ : H, ∑ h₁ : H, permMatrix θ (hHab.cosetRep i * h₁) (hHab.cosetRep j * h₂) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]; rw [Finset.sum_comm]
  have h2 : ∀ h₂ : H,
      (∑ i : Fin 3, ∑ h₁ : H, permMatrix θ (hHab.cosetRep i * h₁) (hHab.cosetRep j * h₂)) = 1 :=
    fun h₂ ↦ by
      rw [← Fintype.sum_prod_type
        (fun p : Fin 3 × H ↦ permMatrix θ (hHab.cosetRep p.1 * p.2) (hHab.cosetRep j * h₂))]
      exact (Fintype.sum_equiv hHab.cosetEquiv
        (fun p ↦ permMatrix θ (hHab.cosetRep p.1 * p.2) (hHab.cosetRep j * h₂))
        (fun y ↦ permMatrix θ y (hHab.cosetRep j * h₂)) (fun _ ↦ rfl)).trans
        (hcol (hHab.cosetRep j * h₂))
  simp_rw [h2]; simp

private lemma collapsedPermMatrix_diag_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) (m : Fin 3) :
    ∑ j : Fin 3, collapsedPermMatrix θ H hHab.cosetRep (j + m) j = Fintype.card H := by
  have hdiag := (isOrthomorphism_iff_permMatrix hθ.bijective).mp hθ |>.2.2
  have hsum_k : (∑ k : H, ∑ p ∈ diagonalPairs (hHab.cosetRep m * k), permMatrix θ p.1 p.2) =
      Fintype.card H := by simp_rw [hdiag (hHab.cosetRep m * _)]; simp
  have hfilt : ∀ k : G, (∑ p ∈ diagonalPairs k, permMatrix θ p.1 p.2) =
      ∑ p : G × G, if p.2⁻¹ * p.1 = k then permMatrix θ p.1 p.2 else 0 := fun k ↦ by
    rw [← Finset.univ_inter (diagonalPairs k), ← Finset.sum_ite_mem]; simp_rw [mem_diagonalPairs]
  simp_rw [hfilt] at hsum_k
  rw [← hsum_k, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
  have heq1 : (∑ x₂ : G, ∑ x₁ : G, ∑ k : H,
      if x₂⁻¹ * x₁ = hHab.cosetRep m * k then permMatrix θ x₁ x₂ else 0) =
      ∑ p₂ : Fin 3 × H, ∑ p₁ : Fin 3 × H, ∑ k : H,
        if (hHab.cosetEquiv p₂)⁻¹ * hHab.cosetEquiv p₁ = hHab.cosetRep m * k then
          permMatrix θ (hHab.cosetEquiv p₁) (hHab.cosetEquiv p₂) else 0 := by
    refine (Fintype.sum_equiv hHab.cosetEquiv
      (fun p₂ ↦ ∑ x₁ : G, ∑ k : H, if (hHab.cosetEquiv p₂)⁻¹ * x₁ = hHab.cosetRep m * k then
        permMatrix θ x₁ (hHab.cosetEquiv p₂) else 0)
      (fun x₂ ↦ ∑ x₁ : G, ∑ k : H,
        if x₂⁻¹ * x₁ = hHab.cosetRep m * k then permMatrix θ x₁ x₂ else 0)
      (fun _ ↦ rfl)).symm.trans ?_
    refine Finset.sum_congr rfl fun p₂ _ ↦ (Fintype.sum_equiv hHab.cosetEquiv
      (fun p₁ ↦ ∑ k : H, if (hHab.cosetEquiv p₂)⁻¹ * hHab.cosetEquiv p₁ = hHab.cosetRep m * k then
        permMatrix θ (hHab.cosetEquiv p₁) (hHab.cosetEquiv p₂) else 0)
      (fun x₁ ↦ ∑ k : H, if (hHab.cosetEquiv p₂)⁻¹ * x₁ = hHab.cosetRep m * k then
        permMatrix θ x₁ (hHab.cosetEquiv p₂) else 0)
      (fun _ ↦ rfl)).symm
  rw [heq1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
  simp only [Subgroup.IsIndexThreeTriple.cosetEquiv_apply]
  have hinner : ∀ i : Fin 3,
      (∑ h₂ : H, ∑ h₁ : H, ∑ k : H,
        if (hHab.cosetRep j * h₂)⁻¹ * (hHab.cosetRep i * h₁) = hHab.cosetRep m * k then
          permMatrix θ (hHab.cosetRep i * h₁) (hHab.cosetRep j * h₂) else 0) =
      if i = j + m then
        ∑ h₁ : H, ∑ h₂ : H, permMatrix θ (hHab.cosetRep i * h₁) (hHab.cosetRep j * h₂)
      else 0 := fun i ↦ by
    have hn : H.Normal := hHab.normal
    have hcos : ∀ (h₁ h₂ : H),
        (∃ k : H, (hHab.cosetRep j * h₂)⁻¹ * (hHab.cosetRep i * h₁) = hHab.cosetRep m * k) ↔
          i = j + m := fun h₁ h₂ ↦ by
      have hmk : (((hHab.cosetRep j * h₂)⁻¹ * (hHab.cosetRep i * h₁) : G) : G ⧸ H) =
          (hHab.cosetRep m : G ⧸ H) ↔ i = j + m := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul,
          QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr h₁.2,
          (QuotientGroup.eq_one_iff _).mpr h₂.2, mul_one, mul_one,
          inv_mul_eq_iff_eq_mul, ← QuotientGroup.mk_mul, ← hHab.cosetRep_add_mk]
        exact hHab.cosetRep_bijective.injective.eq_iff
      rw [← hmk]
      refine ⟨fun ⟨k, hk⟩ ↦ by rw [hk, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr k.2,
        mul_one], fun hq ↦ ⟨⟨(hHab.cosetRep m)⁻¹ * ((hHab.cosetRep j * h₂)⁻¹ *
        (hHab.cosetRep i * h₁)), QuotientGroup.eq.mp hq.symm⟩,
        (mul_inv_cancel_left (hHab.cosetRep m) _).symm⟩⟩
    split_ifs with hij
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h₁ _ ↦ Finset.sum_congr rfl fun h₂ _ ↦ ?_
      obtain ⟨k₀, hk₀⟩ := (hcos h₁ h₂).mpr hij
      simp_rw [show ∀ k : H, ((hHab.cosetRep j * h₂)⁻¹ * (hHab.cosetRep i * h₁) =
        hHab.cosetRep m * k) ↔ k = k₀ from
        fun k ↦ by rw [hk₀, mul_left_cancel_iff, Subtype.ext_iff, eq_comm]]
      simp
    · refine Finset.sum_eq_zero fun h₂ _ ↦ Finset.sum_eq_zero fun h₁ _ ↦
        Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hk
      · exact absurd ((hcos h₁ h₂).mp ⟨k, hk⟩) hij
      · rfl
  refine Eq.symm ((Finset.sum_congr rfl fun i _ ↦ hinner i).trans ?_)
  rw [Finset.sum_eq_single (j + m)
      (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi)
      (fun h ↦ absurd (Finset.mem_univ _) h),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, collapsedPermMatrix_apply]

/-- The entries in row `0` of `collapsedPermMatrix θ H hHab.cosetRep` sum to `Fintype.card H`. -/
theorem collapsedPermMatrix_index_three_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) :
    collapsedPermMatrix θ H hHab.cosetRep 0 0 +
      collapsedPermMatrix θ H hHab.cosetRep 0 1 +
      collapsedPermMatrix θ H hHab.cosetRep 0 2 = Fintype.card H :=
  (Fin.sum_univ_three _).symm.trans (collapsedPermMatrix_row_sum H hHab hθ 0)

/-- For an index-three normal subgroup triple, the collapsed permutation matrix of any
orthomorphism is symmetric and anti-circulant. -/
theorem collapsedPermMatrix_index_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) :
    collapsedPermMatrix θ H hHab.cosetRep =
      Matrix.of fun i j : Fin 3 ↦ collapsedPermMatrix θ H hHab.cosetRep 0 (i + j) := by
  let M := collapsedPermMatrix θ H hHab.cosetRep
  have hr0 : M 0 0 + M 0 1 + M 0 2 = Fintype.card H := by
    have h := collapsedPermMatrix_row_sum H hHab hθ 0; rw [Fin.sum_univ_three] at h; exact h
  have hr1 : M 1 0 + M 1 1 + M 1 2 = Fintype.card H := by
    have h := collapsedPermMatrix_row_sum H hHab hθ 1; rw [Fin.sum_univ_three] at h; exact h
  have hr2 : M 2 0 + M 2 1 + M 2 2 = Fintype.card H := by
    have h := collapsedPermMatrix_row_sum H hHab hθ 2; rw [Fin.sum_univ_three] at h; exact h
  have hc0 : M 0 0 + M 1 0 + M 2 0 = Fintype.card H := by
    have h := collapsedPermMatrix_col_sum H hHab hθ 0; rw [Fin.sum_univ_three] at h; exact h
  have hc1 : M 0 1 + M 1 1 + M 2 1 = Fintype.card H := by
    have h := collapsedPermMatrix_col_sum H hHab hθ 1; rw [Fin.sum_univ_three] at h; exact h
  have hd0 : M 0 0 + M 1 1 + M 2 2 = Fintype.card H := by
    have h := collapsedPermMatrix_diag_sum H hHab hθ 0; rw [Fin.sum_univ_three] at h; exact h
  have hd1 : M 1 0 + M 2 1 + M 0 2 = Fintype.card H := by
    have h := collapsedPermMatrix_diag_sum H hHab hθ 1; rw [Fin.sum_univ_three] at h; exact h
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  · rfl
  · rfl
  · rfl
  · change M 1 0 = M 0 1; omega
  · change M 1 1 = M 0 2; omega
  · change M 1 2 = M 0 0; omega
  · change M 2 0 = M 0 2; omega
  · change M 2 1 = M 0 0; omega
  · change M 2 2 = M 0 1; omega

/-- Entry `(1, 0)` of `collapsedPermMatrix θ H hHab.cosetRep` equals entry `(0, 1)`. -/
theorem collapsedPermMatrix_one_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) :
    collapsedPermMatrix θ H hHab.cosetRep 1 0 = collapsedPermMatrix θ H hHab.cosetRep 0 1 := by
  rw [collapsedPermMatrix_index_three H hHab hθ]; rfl

/-- Entry `(1, 1)` of `collapsedPermMatrix θ H hHab.cosetRep` equals entry `(0, 2)`. -/
theorem collapsedPermMatrix_one_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) :
    collapsedPermMatrix θ H hHab.cosetRep 1 1 = collapsedPermMatrix θ H hHab.cosetRep 0 2 := by
  rw [collapsedPermMatrix_index_three H hHab hθ]; rfl

/-- Entry `(1, 2)` of `collapsedPermMatrix θ H hHab.cosetRep` equals entry `(0, 0)`. -/
theorem collapsedPermMatrix_one_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) :
    collapsedPermMatrix θ H hHab.cosetRep 1 2 = collapsedPermMatrix θ H hHab.cosetRep 0 0 := by
  rw [collapsedPermMatrix_index_three H hHab hθ]; rfl

/-- Entry `(2, 0)` of `collapsedPermMatrix θ H hHab.cosetRep` equals entry `(0, 2)`. -/
theorem collapsedPermMatrix_two_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) :
    collapsedPermMatrix θ H hHab.cosetRep 2 0 = collapsedPermMatrix θ H hHab.cosetRep 0 2 := by
  rw [collapsedPermMatrix_index_three H hHab hθ]; rfl

/-- Entry `(2, 1)` of `collapsedPermMatrix θ H hHab.cosetRep` equals entry `(0, 0)`. -/
theorem collapsedPermMatrix_two_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) :
    collapsedPermMatrix θ H hHab.cosetRep 2 1 = collapsedPermMatrix θ H hHab.cosetRep 0 0 := by
  rw [collapsedPermMatrix_index_three H hHab hθ]; rfl

/-- Entry `(2, 2)` of `collapsedPermMatrix θ H hHab.cosetRep` equals entry `(0, 1)`. -/
theorem collapsedPermMatrix_two_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) :
    collapsedPermMatrix θ H hHab.cosetRep 2 2 = collapsedPermMatrix θ H hHab.cosetRep 0 1 := by
  rw [collapsedPermMatrix_index_three H hHab hθ]; rfl

/-- For a normalized orthomorphism, the `(0, 0)`-entry of `collapsedPermMatrix θ H hHab.cosetRep`
is at least `1`. -/
theorem one_le_collapsedPermMatrix_zero_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsNormalizedOrthomorphism θ) :
    1 ≤ collapsedPermMatrix θ H hHab.cosetRep 0 0 := by
  rw [collapsedPermMatrix_apply_eq_card θ H hHab.cosetRep]
  exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hθ.map_one]⟩⟩

/-! ### 4. Orthomorphism Classes and Coset Cells -/

/-- The class $\mathcal{O}(\alpha, \beta, \gamma)$ of normalized orthomorphisms whose collapsed
permutation matrix with respect to `hHab` has first row $(\alpha, \beta, \gamma)$. -/
def orthClass {G : Type*} [Group G] [Fintype G] [DecidableEq G] {H : Subgroup G}
    [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b) (α β γ : ℕ) :
    Set (NormalizedOrthomorphism G) :=
  {θ | collapsedPermMatrix θ H hHab.cosetRep 0 0 = α ∧
       collapsedPermMatrix θ H hHab.cosetRep 0 1 = β ∧
       collapsedPermMatrix θ H hHab.cosetRep 0 2 = γ}

/-- Definitional unfolding of `Group.orthClass`. -/
theorem orthClass_def {G : Type*} [Group G] [Fintype G] [DecidableEq G] {H : Subgroup G}
    [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b) (α β γ : ℕ)
    (θ : NormalizedOrthomorphism G) :
    θ ∈ orthClass hHab α β γ ↔
      collapsedPermMatrix θ H hHab.cosetRep 0 0 = α ∧
      collapsedPermMatrix θ H hHab.cosetRep 0 1 = β ∧
      collapsedPermMatrix θ H hHab.cosetRep 0 2 = γ := Iff.rfl

/-- Membership in `Group.orthClass` is decidable. -/
instance instDecidablePredMemOrthClass {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (α β γ : ℕ) : DecidablePred (· ∈ orthClass hHab α β γ) :=
  fun θ ↦ decidable_of_iff _ (orthClass_def hHab α β γ θ).symm

/-- The `Finset` of normalized orthomorphisms in `Group.orthClass hHab α β γ`. -/
noncomputable def orthClassFinset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (α β γ : ℕ) : Finset (NormalizedOrthomorphism G) :=
  Finset.univ.filter (· ∈ orthClass hHab α β γ)

/-- Membership characterization for `Group.orthClassFinset`. -/
@[simp] theorem mem_orthClassFinset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (α β γ : ℕ) (θ : NormalizedOrthomorphism G) :
    θ ∈ orthClassFinset hHab α β γ ↔ θ ∈ orthClass hHab α β γ := by
  simp [orthClassFinset]

private lemma card_filter_H_eq_one_add {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] (θ : NormalizedOrthomorphism G) :
    (Finset.univ.filter fun h : H ↦ θ h ∈ (H : Set G)).card =
      1 + (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ θ h ∈ (H : Set G)).card := by
  have hunion : Finset.univ.filter (fun h : H ↦ θ h ∈ (H : Set G)) =
      insert (1 : H) (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ θ h ∈ (H : Set G)) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, SetLike.mem_coe, true_and, Finset.mem_insert]
    by_cases h1 : (h : G) = 1
    · obtain rfl : h = 1 := Subtype.ext h1; simp
    · simp [Subtype.ext_iff, h1]
  rw [hunion, Finset.card_insert_of_notMem (by simp), add_comm]

private lemma card_filter_coset_eq_ne_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {c : G} (hc : Disjoint (H : Set G) (c • (H : Set G)))
    (θ : NormalizedOrthomorphism G) :
    (Finset.univ.filter fun h : H ↦ θ h ∈ c • (H : Set G)).card =
      (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ θ h ∈ c • (H : Set G)).card := by
  congr 1; ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hh ↦ ⟨fun h1 ↦ Set.disjoint_left.mp hc
    (by rw [h1, θ.map_one]; exact H.one_mem) hh, hh⟩, fun hh ↦ hh.2⟩

/-- Characterization of `Group.orthClass hHab α β γ` by the images of $H \setminus \{1\}$ in
$H$, $aH$, and $bH$. -/
theorem mem_orthClass_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G] {H : Subgroup G}
    [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b) (α β γ : ℕ)
    (θ : NormalizedOrthomorphism G) :
    θ ∈ orthClass hHab α β γ ↔
      1 ≤ α ∧ α + β + γ = Fintype.card H ∧
      (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ θ h ∈ (H : Set G)).card = α - 1 ∧
      (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ θ h ∈ a • (H : Set G)).card = β ∧
      (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ θ h ∈ b • (H : Set G)).card = γ := by
  have hm0 : collapsedPermMatrix θ H hHab.cosetRep 0 0 =
      1 + (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ θ h ∈ (H : Set G)).card := by
    rw [collapsedPermMatrix_apply_eq_card θ H hHab.cosetRep]
    simpa only [hHab.cosetRep_zero, one_mul, one_smul] using card_filter_H_eq_one_add θ
  have hm1 : collapsedPermMatrix θ H hHab.cosetRep 0 1 =
      (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ θ h ∈ a • (H : Set G)).card := by
    rw [← collapsedPermMatrix_one_zero H hHab θ.isOrthomorphism,
      collapsedPermMatrix_apply_eq_card θ H hHab.cosetRep]
    simpa only [hHab.cosetRep_zero, one_mul, hHab.cosetRep_one] using
      card_filter_coset_eq_ne_one hHab.disjoint_coe_smul_left θ
  have hm2 : collapsedPermMatrix θ H hHab.cosetRep 0 2 =
      (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ θ h ∈ b • (H : Set G)).card := by
    rw [← collapsedPermMatrix_two_zero H hHab θ.isOrthomorphism,
      collapsedPermMatrix_apply_eq_card θ H hHab.cosetRep]
    simpa only [hHab.cosetRep_zero, one_mul, hHab.cosetRep_two] using
      card_filter_coset_eq_ne_one hHab.disjoint_coe_smul_right θ
  have hsum := collapsedPermMatrix_index_three_sum H hHab θ.isOrthomorphism
  rw [orthClass_def, hm0, hm1, hm2] at *
  omega

/-- Every normalized orthomorphism belongs to a unique `Group.orthClass hHab α β γ` with
$1 \le \alpha$ and $\alpha + \beta + \gamma = |H|$. -/
theorem exists_unique_mem_orthClass {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (θ : NormalizedOrthomorphism G) :
    ∃! t : ℕ × ℕ × ℕ,
      1 ≤ t.1 ∧ t.1 + t.2.1 + t.2.2 = Fintype.card H ∧ θ ∈ orthClass hHab t.1 t.2.1 t.2.2 := by
  refine ⟨(collapsedPermMatrix θ H hHab.cosetRep 0 0,
      collapsedPermMatrix θ H hHab.cosetRep 0 1,
      collapsedPermMatrix θ H hHab.cosetRep 0 2),
    ⟨one_le_collapsedPermMatrix_zero_zero H hHab θ.isNormalizedOrthomorphism,
      collapsedPermMatrix_index_three_sum H hHab θ.isOrthomorphism, ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨α, β, γ⟩ ⟨_, _, h0, h1, h2⟩
  exact Prod.ext h0.symm (Prod.ext h1.symm h2.symm)

/-- Inversion on `NormalizedOrthomorphism G` preserves `Group.orthClass hHab α β γ`. -/
theorem inv_mem_orthClass_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (α β γ : ℕ) (θ : NormalizedOrthomorphism G) :
    θ⁻¹ ∈ orthClass hHab α β γ ↔ θ ∈ orthClass hHab α β γ := by
  have hmat : ∀ i j : Fin 3,
      collapsedPermMatrix (θ⁻¹ : NormalizedOrthomorphism G) H hHab.cosetRep i j =
        collapsedPermMatrix θ H hHab.cosetRep j i := fun i j ↦ by
    simp only [collapsedPermMatrix_apply, permMatrix_inv, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [orthClass_def, orthClass_def, hmat 0 0, hmat 0 1, hmat 0 2,
    collapsedPermMatrix_one_zero H hHab θ.isOrthomorphism,
    collapsedPermMatrix_two_zero H hHab θ.isOrthomorphism]

/-- Inversion on `NormalizedOrthomorphism G` preserves `Group.orthClassFinset hHab α β γ`. -/
theorem inv_mem_orthClassFinset_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (α β γ : ℕ) (θ : NormalizedOrthomorphism G) :
    θ⁻¹ ∈ orthClassFinset hHab α β γ ↔ θ ∈ orthClassFinset hHab α β γ := by
  simp [inv_mem_orthClass_iff]

/-- The coset cell $\Delta_{i, j}(\theta) = \{\delta \in d_i H : \theta(\delta) \in d_j H\}$. -/
def deltaSet {G : Type*} [Group G] [Fintype G] {H : Subgroup G}
    [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (θ : G → G) (i j : Fin 3) : Finset G :=
  Finset.univ.filter fun δ ↦
    δ ∈ hHab.cosetRep i • (H : Set G) ∧ θ δ ∈ hHab.cosetRep j • (H : Set G)

/-- Membership characterization for `Group.deltaSet`. -/
@[simp] theorem mem_deltaSet {G : Type*} [Group G] [Fintype G] {H : Subgroup G}
    [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (θ : G → G) (i j : Fin 3) (δ : G) :
    δ ∈ deltaSet hHab θ i j ↔
      δ ∈ hHab.cosetRep i • (H : Set G) ∧ θ δ ∈ hHab.cosetRep j • (H : Set G) := by
  simp [deltaSet]

/-- For an orthomorphism $\theta$, the cardinality of `deltaSet hHab θ i j` equals the
`(i, j)`-entry of `collapsedPermMatrix θ H hHab.cosetRep`. -/
theorem card_deltaSet_eq_collapsedPermMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : IsOrthomorphism θ) (i j : Fin 3) :
    (deltaSet hHab θ i j).card = collapsedPermMatrix θ H hHab.cosetRep i j := by
  have hsymm : collapsedPermMatrix θ H hHab.cosetRep i j =
      collapsedPermMatrix θ H hHab.cosetRep j i := by
    rw [collapsedPermMatrix_index_three H hHab hθ]; simp [add_comm]
  rw [hsymm, collapsedPermMatrix_apply_eq_card θ H hHab.cosetRep]
  refine Finset.card_bij
    (fun δ hδ ↦ ⟨(hHab.cosetRep i)⁻¹ * δ,
      (_root_.mem_leftCoset_iff _).mp ((mem_deltaSet hHab θ i j δ).mp hδ).1⟩)
    (fun δ hδ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [mul_inv_cancel_left] using ((mem_deltaSet hHab θ i j δ).mp hδ).2⟩)
    (fun δ₁ _ δ₂ _ h ↦ mul_left_cancel (Subtype.ext_iff.mp h))
    (fun h hh ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
  exact ⟨hHab.cosetRep i * h, (mem_deltaSet hHab θ i j _).mpr ⟨mem_leftCoset _ h.2, hh⟩,
    Subtype.ext (inv_mul_cancel_left _ _)⟩

/-- Entry `(i, j)` of `deltaSet hHab θ i j` has cardinality `![α, β, γ] (i + j)` for
$\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_of_mem_orthClass {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ)
    (i j : Fin 3) :
    (deltaSet hHab θ i j).card = ![α, β, γ] (i + j) := by
  rw [card_deltaSet_eq_collapsedPermMatrix hHab θ.isOrthomorphism i j,
    collapsedPermMatrix_index_three H hHab θ.isOrthomorphism, Matrix.of_apply]
  obtain ⟨h0, h1, h2⟩ := hθ
  rcases eq_or_ne (i + j) 0 with hk | hk
  · rw [hk, h0]; rfl
  · rcases eq_or_ne (i + j) 1 with hk1 | hk1
    · rw [hk1, h1]; rfl
    · have hk2 : i + j = 2 := by omega
      rw [hk2, h2]; rfl

/-- Cardinality of $\Delta_{0, 0}(\theta)$ for $\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_zero_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ) :
    (deltaSet hHab θ 0 0).card = α := by simpa using card_deltaSet_of_mem_orthClass hHab hθ 0 0

/-- Cardinality of $\Delta_{0, 1}(\theta)$ for $\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_zero_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ) :
    (deltaSet hHab θ 0 1).card = β := by simpa using card_deltaSet_of_mem_orthClass hHab hθ 0 1

/-- Cardinality of $\Delta_{0, 2}(\theta)$ for $\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_zero_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ) :
    (deltaSet hHab θ 0 2).card = γ := by simpa using card_deltaSet_of_mem_orthClass hHab hθ 0 2

/-- Cardinality of $\Delta_{1, 0}(\theta)$ for $\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_one_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ) :
    (deltaSet hHab θ 1 0).card = β := by simpa using card_deltaSet_of_mem_orthClass hHab hθ 1 0

/-- Cardinality of $\Delta_{1, 1}(\theta)$ for $\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_one_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ) :
    (deltaSet hHab θ 1 1).card = γ := by simpa using card_deltaSet_of_mem_orthClass hHab hθ 1 1

/-- Cardinality of $\Delta_{1, 2}(\theta)$ for $\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_one_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ) :
    (deltaSet hHab θ 1 2).card = α := by simpa using card_deltaSet_of_mem_orthClass hHab hθ 1 2

/-- Cardinality of $\Delta_{2, 0}(\theta)$ for $\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_two_zero {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ) :
    (deltaSet hHab θ 2 0).card = γ := by simpa using card_deltaSet_of_mem_orthClass hHab hθ 2 0

/-- Cardinality of $\Delta_{2, 1}(\theta)$ for $\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_two_one {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ) :
    (deltaSet hHab θ 2 1).card = α := by simpa using card_deltaSet_of_mem_orthClass hHab hθ 2 1

/-- Cardinality of $\Delta_{2, 2}(\theta)$ for $\theta \in \mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem card_deltaSet_two_two {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β γ : ℕ} {θ : NormalizedOrthomorphism G} (hθ : θ ∈ orthClass hHab α β γ) :
    (deltaSet hHab θ 2 2).card = β := by simpa using card_deltaSet_of_mem_orthClass hHab hθ 2 2

/-- For each `i : Fin 3`, the cells `deltaSet hHab θ i j` (`j : Fin 3`) are pairwise
disjoint. -/
theorem pairwiseDisjoint_deltaSet_right {G : Type*} [Group G] [Fintype G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (θ : G → G) (i : Fin 3) :
    Pairwise fun j₁ j₂ : Fin 3 ↦ Disjoint (deltaSet hHab θ i j₁) (deltaSet hHab θ i j₂) := by
  intro j₁ j₂ hj; rw [Finset.disjoint_left]; intro δ h1 h2
  exact Set.disjoint_left.mp (hHab.pairwiseDisjoint_coset hj)
    ((mem_deltaSet hHab θ i j₁ δ).mp h1).2 ((mem_deltaSet hHab θ i j₂ δ).mp h2).2

/-- For each `i : Fin 3`, the disjoint union $\bigcup_{j} \Delta_{i, j}(\theta)$ equals the
left coset $d_i H$. -/
theorem biUnion_deltaSet_eq_coset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (θ : G → G) (i : Fin 3) :
    Finset.univ.biUnion (fun j : Fin 3 ↦ deltaSet hHab θ i j) =
      Finset.univ.filter fun δ : G ↦ δ ∈ hHab.cosetRep i • (H : Set G) := by
  ext δ
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_deltaSet, true_and, Finset.mem_filter]
  refine ⟨fun ⟨_, hδi, _⟩ ↦ hδi, fun hδi ↦ ?_⟩
  obtain ⟨j, hj, -⟩ := hHab.exists_unique_cosetRep (θ δ)
  exact ⟨j, hδi, hj⟩

/-- For a bijection $\theta$ and each `j : Fin 3`, the images $\theta(\Delta_{i, j}(\theta))$
(`i : Fin 3`) are pairwise disjoint. -/
theorem pairwiseDisjoint_image_deltaSet_left {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hinj : Function.Injective θ) (j : Fin 3) :
    Pairwise fun i₁ i₂ : Fin 3 ↦
      Disjoint ((deltaSet hHab θ i₁ j).image θ) ((deltaSet hHab θ i₂ j).image θ) := by
  intro i₁ i₂ hi; rw [Finset.disjoint_left]; rintro y hy1 hy2
  obtain ⟨δ₁, hδ1, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨δ₂, hδ2, heq⟩ := Finset.mem_image.mp hy2
  obtain rfl : δ₂ = δ₁ := hinj heq
  exact Set.disjoint_left.mp (hHab.pairwiseDisjoint_coset hi)
    ((mem_deltaSet hHab θ i₁ j δ₂).mp hδ1).1 ((mem_deltaSet hHab θ i₂ j δ₂).mp hδ2).1

/-- For a bijection $\theta$ and each `j : Fin 3`, the disjoint union
$\bigcup_{i} \theta(\Delta_{i, j}(\theta))$ equals the left coset $d_j H$. -/
theorem biUnion_image_deltaSet_eq_coset {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {θ : G → G} (hθ : Function.Bijective θ) (j : Fin 3) :
    Finset.univ.biUnion (fun i : Fin 3 ↦ (deltaSet hHab θ i j).image θ) =
      Finset.univ.filter fun y : G ↦ y ∈ hHab.cosetRep j • (H : Set G) := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, mem_deltaSet, true_and,
    Finset.mem_filter]
  constructor
  · rintro ⟨_, δ, ⟨_, hδj⟩, rfl⟩; exact hδj
  · intro hy; obtain ⟨δ, rfl⟩ := hθ.surjective y
    obtain ⟨i, hi, -⟩ := hHab.exists_unique_cosetRep δ
    exact ⟨i, δ, ⟨hi, hy⟩, rfl⟩

/-! ### 5. Homology and Translation Class Identities -/

private lemma mulAut_mem_leftCoset_iff_of_mem {G : Type*} [Group G] {H : Subgroup G}
    {c d : G} (ψ : MulAut G) (hH : ∀ x, ψ x ∈ H ↔ x ∈ H) (hc : ψ c ∈ d • (H : Set G))
    (x : G) : ψ x ∈ d • (H : Set G) ↔ x ∈ c • (H : Set G) := by
  rw [_root_.mem_leftCoset_iff, _root_.mem_leftCoset_iff]
  have hcd : d⁻¹ * ψ c ∈ H := (_root_.mem_leftCoset_iff d).mp hc
  have heq : d⁻¹ * ψ x = (d⁻¹ * ψ c) * ψ (c⁻¹ * x) := by rw [map_mul, map_inv]; group
  rw [heq, SetLike.mem_coe, H.mul_mem_cancel_left hcd, SetLike.mem_coe, hH]

private lemma mulAut_swap_cosets {G : Type*} [Group G] {H : Subgroup G} {a b : G}
    (hHab : Subgroup.IsIndexThreeTriple H a b) (ψ : MulAut G) (hH : ∀ x, ψ x ∈ H ↔ x ∈ H)
    (ha : ψ a ∈ b • (H : Set G)) :
    (∀ x, ψ x ∈ b • (H : Set G) ↔ x ∈ a • (H : Set G)) ∧
      (∀ x, ψ x ∈ a • (H : Set G) ↔ x ∈ b • (H : Set G)) := by
  have hba := mulAut_mem_leftCoset_iff_of_mem ψ hH ha
  have hbinv : ψ b⁻¹ ∈ b • (H : Set G) :=
    (hba b⁻¹).mpr (hHab.inv_mem_a_of_mem_b ⟨1, H.one_mem, mul_one b⟩)
  have hb : ψ b ∈ a • (H : Set G) := by
    have hinv := hHab.inv_mem_a_of_mem_b hbinv; rwa [← map_inv, inv_inv] at hinv
  exact ⟨hba, mulAut_mem_leftCoset_iff_of_mem ψ hH hb⟩

private lemma mulAut_preserve_cosets {G : Type*} [Group G] {H : Subgroup G} {a b : G}
    (hHab : Subgroup.IsIndexThreeTriple H a b) (ψ : MulAut G) (hH : ∀ x, ψ x ∈ H ↔ x ∈ H)
    (ha : ψ a ∈ a • (H : Set G)) :
    (∀ x, ψ x ∈ a • (H : Set G) ↔ x ∈ a • (H : Set G)) ∧
      (∀ x, ψ x ∈ b • (H : Set G) ↔ x ∈ b • (H : Set G)) := by
  have haa := mulAut_mem_leftCoset_iff_of_mem ψ hH ha
  have hbinv : ψ b⁻¹ ∈ a • (H : Set G) :=
    (haa b⁻¹).mpr (hHab.inv_mem_a_of_mem_b ⟨1, H.one_mem, mul_one b⟩)
  have hb : ψ b ∈ b • (H : Set G) := by
    have hinv := hHab.inv_mem_b_of_mem_a hbinv; rwa [← map_inv, inv_inv] at hinv
  exact ⟨haa, mulAut_mem_leftCoset_iff_of_mem ψ hH hb⟩

private lemma card_filter_homology_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] (ψ : MulAut G) (hH : ∀ x, ψ x ∈ H ↔ x ∈ H)
    (P Q : G → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ y, P (ψ y) ↔ Q y) (θ : NormalizedOrthomorphism G) :
    (Finset.univ.filter fun h : H ↦
        (h : G) ≠ 1 ∧ P (OrthomorphismAut.homology ψ θ h)).card =
      (Finset.univ.filter fun h : H ↦ (h : G) ≠ 1 ∧ Q (θ h)).card := by
  refine Finset.card_bij (fun h _ ↦ ⟨ψ⁻¹ h, (hH (ψ⁻¹ h)).mp (by simp)⟩)
    (fun h hh ↦ ?_) (fun h₁ _ h₂ _ h ↦ Subtype.ext (ψ⁻¹.injective (Subtype.ext_iff.mp h)))
    (fun h' hh' ↦ ?_)
  · rw [Finset.mem_filter] at hh ⊢; rcases hh with ⟨-, h1, hP⟩
    exact ⟨Finset.mem_univ _, fun h2 ↦ h1 (by simpa using congrArg ψ h2),
      (hPQ _).mp (by simpa [OrthomorphismAut.homology_apply] using hP)⟩
  · simp_rw [Finset.mem_filter, Finset.mem_univ, true_and] at hh' ⊢
    refine ⟨⟨ψ h', (hH h').mpr h'.2⟩, ⟨fun h2 ↦ hh'.1 (by simpa using h2), ?_⟩,
      Subtype.ext (by simp)⟩
    simpa [OrthomorphismAut.homology_apply] using (hPQ (θ h')).mpr hh'.2

/-- If $\psi \in \mathrm{Aut}(G)$ fixes $H$ and maps $a$ into $bH$, then `OrthomorphismAut.homology`
swaps $\mathcal{O}(\alpha, \beta, \gamma)$ and $\mathcal{O}(\alpha, \gamma, \beta)$. -/
theorem homology_mem_orthClass_swap_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (ψ : MulAut G) (hH : ∀ x, ψ x ∈ H ↔ x ∈ H) (ha : ψ a ∈ b • (H : Set G))
    (α β γ : ℕ) (θ : NormalizedOrthomorphism G) :
    OrthomorphismAut.homology ψ θ ∈ orthClass hHab α β γ ↔ θ ∈ orthClass hHab α γ β := by
  obtain ⟨hba, hab⟩ := mulAut_swap_cosets hHab ψ hH ha
  have c0 := card_filter_homology_eq ψ hH (· ∈ (H : Set G)) (· ∈ (H : Set G))
    (fun y ↦ by simpa using hH y) θ
  have c1 := card_filter_homology_eq ψ hH (· ∈ a • (H : Set G)) (· ∈ b • (H : Set G)) hab θ
  have c2 := card_filter_homology_eq ψ hH (· ∈ b • (H : Set G)) (· ∈ a • (H : Set G)) hba θ
  rw [mem_orthClass_iff, mem_orthClass_iff, c0, c1, c2]; omega

/-- If $\psi \in \mathrm{Aut}(G)$ fixes $H$ and swaps $aH \leftrightarrow bH$, then
$|\mathcal{O}(\alpha, \beta, \gamma)| = |\mathcal{O}(\alpha, \gamma, \beta)|$. -/
theorem card_orthClass_swap_of_mulAut {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (ψ : MulAut G) (hH : ∀ x, ψ x ∈ H ↔ x ∈ H) (ha : ψ a ∈ b • (H : Set G))
    (α β γ : ℕ) :
    (orthClassFinset hHab α β γ).card = (orthClassFinset hHab α γ β).card := by
  refine Finset.card_bij (fun θ _ ↦ OrthomorphismAut.homology ψ θ)
    (fun θ hθ ↦ by simpa [homology_mem_orthClass_swap_iff hHab ψ hH ha] using hθ)
    (fun θ₁ _ θ₂ _ h ↦ (OrthomorphismAut.homology ψ).injective h)
    (fun θ' hθ' ↦ ?_)
  refine ⟨OrthomorphismAut.homology ψ⁻¹ θ', ?_, by ext x; simp⟩
  rw [mem_orthClassFinset, ← homology_mem_orthClass_swap_iff hHab ψ hH ha]
  have heq : OrthomorphismAut.homology ψ (OrthomorphismAut.homology ψ⁻¹ θ') = θ' := by ext x; simp
  simpa [heq] using hθ'

/-- If $\psi \in \mathrm{Aut}(G)$ preserves $H, aH, bH$, then `OrthomorphismAut.homology ψ`
preserves $\mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem homology_mem_orthClass_invariant_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (ψ : MulAut G) (hH : ∀ x, ψ x ∈ H ↔ x ∈ H) (ha : ψ a ∈ a • (H : Set G))
    (α β γ : ℕ) (θ : NormalizedOrthomorphism G) :
    OrthomorphismAut.homology ψ θ ∈ orthClass hHab α β γ ↔ θ ∈ orthClass hHab α β γ := by
  obtain ⟨haa, hbb⟩ := mulAut_preserve_cosets hHab ψ hH ha
  have c0 := card_filter_homology_eq ψ hH (· ∈ (H : Set G)) (· ∈ (H : Set G))
    (fun y ↦ by simpa using hH y) θ
  have c1 := card_filter_homology_eq ψ hH (· ∈ a • (H : Set G)) (· ∈ a • (H : Set G)) haa θ
  have c2 := card_filter_homology_eq ψ hH (· ∈ b • (H : Set G)) (· ∈ b • (H : Set G)) hbb θ
  rw [mem_orthClass_iff, mem_orthClass_iff, c0, c1, c2]

/-- Conjugation by any $g \in G$ via `OrthomorphismAut.homology (MulAut.conj g)` preserves
$\mathcal{O}(\alpha, \beta, \gamma)$. -/
theorem homology_conj_mem_orthClass_iff {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (g : G) (α β γ : ℕ) (θ : NormalizedOrthomorphism G) :
    OrthomorphismAut.homology (MulAut.conj g) θ ∈ orthClass hHab α β γ ↔
      θ ∈ orthClass hHab α β γ :=
  homology_mem_orthClass_invariant_iff hHab (MulAut.conj g)
    (fun x ↦ by simp only [MulAut.conj_apply]; rw [mul_assoc, hHab.normal.mem_comm_iff]; simp)
    (hHab.conj_mem_a_of_mem_a ⟨1, H.one_mem, mul_one a⟩ g) α β γ θ

private lemma mul_right_coset_equiv_of_mem_a {G : Type*} [Group G] {H : Subgroup G} {a b : G}
    (hHab : Subgroup.IsIndexThreeTriple H a b) {z : G} (hz : z ∈ a • (H : Set G)) :
    (∀ x, x * z⁻¹ ∈ H ↔ x ∈ a • (H : Set G)) ∧
      (∀ x, x * z⁻¹ ∈ a • (H : Set G) ↔ x ∈ b • (H : Set G)) ∧
      (∀ x, x * z⁻¹ ∈ b • (H : Set G) ↔ x ∈ H) := by
  have hzinv : z⁻¹ ∈ b • (H : Set G) := hHab.inv_mem_b_of_mem_a hz
  refine ⟨fun x ↦ ⟨fun hx ↦ by simpa using hHab.mul_mem_a_of_mem_left hx hz,
      fun hx ↦ hHab.mul_mem_of_mem_a_mem_b hx hzinv⟩,
    fun x ↦ ⟨fun hx ↦ by simpa using hHab.mul_mem_b_of_mem_a hx hz,
      fun hx ↦ hHab.mul_mem_a_of_mem_b hx hzinv⟩,
    fun x ↦ ⟨fun hx ↦ by simpa using hHab.mul_mem_of_mem_b_mem_a hx hz,
      fun hx ↦ hHab.mul_mem_b_of_mem_left hx hzinv⟩⟩

private lemma mul_right_coset_equiv_of_mem_b {G : Type*} [Group G] {H : Subgroup G} {a b : G}
    (hHab : Subgroup.IsIndexThreeTriple H a b) {z : G} (hz : z ∈ b • (H : Set G)) :
    (∀ x, x * z⁻¹ ∈ H ↔ x ∈ b • (H : Set G)) ∧
      (∀ x, x * z⁻¹ ∈ a • (H : Set G) ↔ x ∈ H) ∧
      (∀ x, x * z⁻¹ ∈ b • (H : Set G) ↔ x ∈ a • (H : Set G)) := by
  have hzinv : z⁻¹ ∈ a • (H : Set G) := hHab.inv_mem_a_of_mem_b hz
  refine ⟨fun x ↦ ⟨fun hx ↦ by simpa using hHab.mul_mem_b_of_mem_left hx hz,
      fun hx ↦ hHab.mul_mem_of_mem_b_mem_a hx hzinv⟩,
    fun x ↦ ⟨fun hx ↦ by simpa using hHab.mul_mem_of_mem_a_mem_b hx hz,
      fun hx ↦ hHab.mul_mem_a_of_mem_left hx hzinv⟩,
    fun x ↦ ⟨fun hx ↦ by simpa using hHab.mul_mem_a_of_mem_b hx hz,
      fun hx ↦ hHab.mul_mem_b_of_mem_a hx hzinv⟩⟩

private lemma card_filter_translation_eq {G : Type*} [Group G] [Fintype G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] (h : H)
    (P Q : G → Prop) [DecidablePred P] [DecidablePred Q]
    (θ : NormalizedOrthomorphism G) (hPQ : ∀ y, P (y * (θ h)⁻¹) ↔ Q y) :
    (Finset.univ.filter fun u : H ↦ P (OrthomorphismAut.translation (h : G) θ u)).card =
      (Finset.univ.filter fun x : H ↦ Q (θ x)).card := by
  refine Finset.card_bij (fun u _ ↦ u * h)
    (fun u hu ↦ by rw [Finset.mem_filter] at hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hPQ _).mp (by simpa [OrthomorphismAut.translation_apply] using hu.2)⟩)
    (fun _ _ _ _ hu ↦ mul_right_cancel hu)
    (fun x hx ↦ by rw [Finset.mem_filter] at hx; exact ⟨x * h⁻¹, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hPQ _).mpr (by simpa [OrthomorphismAut.translation_apply,
        mul_assoc] using hx.2)⟩, by simp⟩)

private lemma translation_mem_orthClass_of_cosets {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (θ : NormalizedOrthomorphism G) (h : H) {i₀ i₁ i₂ : Fin 3}
    (hP0 : ∀ y, y * (θ h)⁻¹ ∈ H ↔ y ∈ hHab.cosetRep i₀ • (H : Set G))
    (hP1 : ∀ y, y * (θ h)⁻¹ ∈ a • (H : Set G) ↔ y ∈ hHab.cosetRep i₁ • (H : Set G))
    (hP2 : ∀ y, y * (θ h)⁻¹ ∈ b • (H : Set G) ↔ y ∈ hHab.cosetRep i₂ • (H : Set G)) :
    OrthomorphismAut.translation (h : G) θ ∈
      orthClass hHab
        (collapsedPermMatrix θ H hHab.cosetRep 0 i₀)
        (collapsedPermMatrix θ H hHab.cosetRep 0 i₁)
        (collapsedPermMatrix θ H hHab.cosetRep 0 i₂) := by
  have c0 := card_filter_translation_eq h (· ∈ (H : Set G))
    (· ∈ hHab.cosetRep i₀ • (H : Set G)) θ hP0
  have c1 := card_filter_translation_eq h (· ∈ a • (H : Set G))
    (· ∈ hHab.cosetRep i₁ • (H : Set G)) θ hP1
  have c2 := card_filter_translation_eq h (· ∈ b • (H : Set G))
    (· ∈ hHab.cosetRep i₂ • (H : Set G)) θ hP2
  have hsymm : ∀ i : Fin 3, collapsedPermMatrix θ H hHab.cosetRep 0 i =
      collapsedPermMatrix θ H hHab.cosetRep i 0 := fun i ↦ by
    rw [collapsedPermMatrix_index_three H hHab θ.isOrthomorphism]; simp [add_comm]
  refine ⟨?_, ?_, ?_⟩
  · rw [collapsedPermMatrix_apply_eq_card _ H hHab.cosetRep,
      hsymm i₀, collapsedPermMatrix_apply_eq_card θ H hHab.cosetRep]
    simpa only [hHab.cosetRep_zero, one_mul, one_smul] using c0
  · have htr1 := (OrthomorphismAut.translation (h : G) θ).isOrthomorphism
    rw [← collapsedPermMatrix_one_zero H hHab htr1,
      collapsedPermMatrix_apply_eq_card _ H hHab.cosetRep,
      hsymm i₁, collapsedPermMatrix_apply_eq_card θ H hHab.cosetRep]
    simpa only [hHab.cosetRep_zero, one_mul, hHab.cosetRep_one] using c1
  · have htr2 := (OrthomorphismAut.translation (h : G) θ).isOrthomorphism
    rw [← collapsedPermMatrix_two_zero H hHab htr2,
      collapsedPermMatrix_apply_eq_card _ H hHab.cosetRep,
      hsymm i₂, collapsedPermMatrix_apply_eq_card θ H hHab.cosetRep]
    simpa only [hHab.cosetRep_zero, one_mul, hHab.cosetRep_two] using c2

private lemma existsUnique_mem_b_of_mem_orthClass {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β : ℕ} {ψ : NormalizedOrthomorphism G} (hψ : ψ ∈ orthClass hHab α β 1) :
    ∃! k : H, ψ k ∈ b • (H : Set G) := by
  have hcard : (Finset.univ.filter fun k : H ↦ ψ k ∈ b • (H : Set G)).card = 1 := by
    have h20 := hψ.2.2
    rw [← collapsedPermMatrix_two_zero H hHab ψ.isOrthomorphism,
      collapsedPermMatrix_apply_eq_card ψ H hHab.cosetRep] at h20
    simpa using h20
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
  rw [Finset.eq_singleton_iff_unique_mem] at hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  exact ⟨k, hk.1, hk.2⟩

private noncomputable def uniqueB {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β : ℕ} {ψ : NormalizedOrthomorphism G} (hψ : ψ ∈ orthClass hHab α β 1) : H :=
  Classical.choose (existsUnique_mem_b_of_mem_orthClass hHab hψ).exists

private lemma uniqueB_mem {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β : ℕ} {ψ : NormalizedOrthomorphism G} (hψ : ψ ∈ orthClass hHab α β 1) :
    ψ (uniqueB hHab hψ) ∈ b • (H : Set G) :=
  Classical.choose_spec (existsUnique_mem_b_of_mem_orthClass hHab hψ).exists

private lemma uniqueB_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    {α β : ℕ} {ψ : NormalizedOrthomorphism G} (hψ : ψ ∈ orthClass hHab α β 1)
    {k : H} (hk : ψ k ∈ b • (H : Set G)) : uniqueB hHab hψ = k :=
  (existsUnique_mem_b_of_mem_orthClass hHab hψ).unique (uniqueB_mem hHab hψ) hk

/-- **Translation class identity**: for any index-three triple `(H, a, b)` and
$\alpha, \beta \in \mathbb{N}$,
$|\mathcal{O}(\alpha, \beta, 1)| = \alpha \cdot |\mathcal{O}(1, \alpha, \beta)|$. -/
theorem card_orthClass_mul_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G} (hHab : Subgroup.IsIndexThreeTriple H a b)
    (α β : ℕ) :
    (orthClassFinset hHab α β 1).card = α * (orthClassFinset hHab 1 α β).card := by
  let Dom := {p : orthClassFinset hHab 1 α β × H // (p.2 : G) ≠ 1 ∧ p.1.1 p.2 ∈ a • (H : Set G)}
  have hfwd : ∀ (θ : NormalizedOrthomorphism G), θ ∈ orthClass hHab 1 α β →
      ∀ h : H, θ h ∈ a • (H : Set G) →
      OrthomorphismAut.translation (h : G) θ ∈ orthClass hHab α β 1 := by
    intro θ hθ h hh
    obtain ⟨hP0, hP1, hP2⟩ := mul_right_coset_equiv_of_mem_a hHab hh
    have htr := translation_mem_orthClass_of_cosets hHab θ h (i₀ := 1) (i₁ := 2) (i₂ := 0)
      (by simpa using hP0) (by simpa using hP1) (by simpa using hP2)
    rwa [hθ.1, hθ.2.1, hθ.2.2] at htr
  have hbwd : ∀ (ψ : NormalizedOrthomorphism G), ψ ∈ orthClass hHab α β 1 →
      ∀ k : H, ψ k ∈ b • (H : Set G) →
      OrthomorphismAut.translation (k : G) ψ ∈ orthClass hHab 1 α β := by
    intro ψ hψ k hk
    obtain ⟨hP0, hP1, hP2⟩ := mul_right_coset_equiv_of_mem_b hHab hk
    have htr := translation_mem_orthClass_of_cosets hHab ψ k (i₀ := 2) (i₁ := 0) (i₂ := 1)
      (by simpa using hP0) (by simpa using hP1) (by simpa using hP2)
    rwa [hψ.1, hψ.2.1, hψ.2.2] at htr
  let e : Dom ≃ orthClassFinset hHab α β 1 :=
    { toFun := fun ⟨⟨⟨θ, hθ⟩, h⟩, _, hh⟩ ↦
        ⟨OrthomorphismAut.translation (h : G) θ,
          (mem_orthClassFinset hHab α β 1 _).mpr
            (hfwd θ ((mem_orthClassFinset hHab 1 α β θ).mp hθ) h hh)⟩
      invFun := fun ⟨ψ, hψ⟩ ↦
        let hψ' := (mem_orthClassFinset hHab α β 1 ψ).mp hψ
        let k := uniqueB hHab hψ'
        let hk := uniqueB_mem hHab hψ'
        ⟨⟨⟨OrthomorphismAut.translation (k : G) ψ,
            (mem_orthClassFinset hHab 1 α β _).mpr (hbwd ψ hψ' k hk)⟩, k⁻¹⟩,
          fun hk1 ↦ by
            have hk_one : (k : G) = 1 := by simpa using inv_eq_one.mp hk1
            have hmem : ψ k ∈ (H : Set G) := by rw [hk_one, ψ.map_one]; exact H.one_mem
            exact Set.disjoint_left.mp hHab.disjoint_coe_smul_right hmem hk,
          by simpa [OrthomorphismAut.translation_apply] using hHab.inv_mem_a_of_mem_b hk⟩
      left_inv := fun ⟨⟨⟨θ, hθ⟩, h⟩, _, hh⟩ ↦ by
        have hinv_mem : OrthomorphismAut.translation (h : G) θ h⁻¹ ∈ b • (H : Set G) := by
          simpa [OrthomorphismAut.translation_apply] using hHab.inv_mem_b_of_mem_a hh
        have hk_eq : ∀ hψ' : OrthomorphismAut.translation (h : G) θ ∈ orthClass hHab α β 1,
            uniqueB hHab hψ' = h⁻¹ := fun hψ' ↦ uniqueB_eq hHab hψ' hinv_mem
        refine Subtype.ext (Prod.ext (Subtype.ext (DFunLike.ext _ _ fun x ↦ ?_)) (Subtype.ext ?_))
        · dsimp only; rw [hk_eq]; simp [OrthomorphismAut.translation_mul_apply]
        · dsimp only; rw [hk_eq]; simp
      right_inv := fun ⟨ψ, hψ⟩ ↦ by
        ext x
        simp only [_root_.Subgroup.coe_inv, OrthomorphismAut.translation_mul_apply,
          inv_mul_cancel, OrthomorphismAut.translation_one, OrthomorphismAut.one_apply] }
  have hdom_equiv : Dom ≃
      (θ : orthClassFinset hHab 1 α β) × {h : H // (h : G) ≠ 1 ∧ θ.1 h ∈ a • (H : Set G)} :=
    { toFun := fun ⟨⟨θ, h⟩, hh1, hh⟩ ↦ ⟨θ, ⟨h, hh1, hh⟩⟩
      invFun := fun ⟨θ, ⟨h, hh1, hh⟩⟩ ↦ ⟨⟨θ, h⟩, hh1, hh⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
  have hfiber : ∀ θ : orthClassFinset hHab 1 α β,
      Fintype.card {h : H // ¬ h = 1 ∧ θ.1 h ∈ a • (H : Set G)} = α := fun ⟨θ, hθ⟩ ↦ by
    rw [Fintype.card_subtype]
    have hmem := (mem_orthClass_iff hHab 1 α β θ).mp ((mem_orthClassFinset hHab 1 α β θ).mp hθ)
    simpa [Subtype.coe_ne_coe] using hmem.2.2.2.1
  rw [← Fintype.card_coe (orthClassFinset hHab α β 1), ← Fintype.card_congr e,
    Fintype.card_congr hdom_equiv, Fintype.card_sigma]
  simp [hfiber, mul_comm]

/-! ### 6. General Class-Reduction Theorems -/

private def indexThreeTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 n).biUnion fun α ↦ (Finset.Iic (n - α)).image fun β ↦ (α, β, n - α - β)

private lemma mem_indexThreeTriples (n : ℕ) (t : ℕ × ℕ × ℕ) :
    t ∈ indexThreeTriples n ↔ 1 ≤ t.1 ∧ t.1 + t.2.1 + t.2.2 = n := by
  rcases t with ⟨α, β, γ⟩
  simp only [indexThreeTriples, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_Iic, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨h1, _⟩, _, _, rfl, rfl, rfl⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, hsum⟩; exact ⟨α, ⟨h1, by omega⟩, β, by omega, rfl, rfl, by omega⟩

private lemma card_normalizedOrthomorphism_eq_sum_orthClassFinset {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G}
    (hHab : Subgroup.IsIndexThreeTriple H a b) :
    Fintype.card (NormalizedOrthomorphism G) =
      ∑ t ∈ indexThreeTriples (Fintype.card H), (orthClassFinset hHab t.1 t.2.1 t.2.2).card := by
  have huniv : (Finset.univ : Finset (NormalizedOrthomorphism G)) =
      (indexThreeTriples (Fintype.card H)).biUnion
        fun t ↦ orthClassFinset hHab t.1 t.2.1 t.2.2 := by
    ext θ; simp only [Finset.mem_univ, Finset.mem_biUnion, mem_orthClassFinset, true_iff]
    obtain ⟨t, ht, -⟩ := exists_unique_mem_orthClass hHab θ
    exact ⟨t, (mem_indexThreeTriples _ t).mpr ⟨ht.1, ht.2.1⟩, ht.2.2⟩
  have hdisj : (indexThreeTriples (Fintype.card H) : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint
      fun t ↦ orthClassFinset hHab t.1 t.2.1 t.2.2 := by
    intro t₁ ht₁ t₂ ht₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro θ h1 h2; obtain ⟨_, _, huniq⟩ := exists_unique_mem_orthClass hHab θ
    have e1 := huniq t₁ ⟨((mem_indexThreeTriples _ t₁).mp ht₁).1,
      ((mem_indexThreeTriples _ t₁).mp ht₁).2, (mem_orthClassFinset hHab _ _ _ θ).mp h1⟩
    have e2 := huniq t₂ ⟨((mem_indexThreeTriples _ t₂).mp ht₂).1,
      ((mem_indexThreeTriples _ t₂).mp ht₂).2, (mem_orthClassFinset hHab _ _ _ θ).mp h2⟩
    exact hne (e1.trans e2.symm)
  rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj]

/-- **Index-three class reduction for $|H| = 4$**: when $[G : H] = 3$, $|H| = 4$, and an
automorphism of $G$ fixes $H$ and swaps the two nontrivial cosets, the number of normalized
orthomorphisms of $G$ reduces to four class sizes. -/
theorem card_normalizedOrthomorphism_of_index_three_card_four {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G}
    (hHab : Subgroup.IsIndexThreeTriple H a b) (hcard : Fintype.card H = 4)
    (hψ : ∃ ψ : MulAut G, (∀ x, ψ x ∈ H ↔ x ∈ H) ∧ ψ a ∈ b • (H : Set G)) :
    Fintype.card (NormalizedOrthomorphism G) =
      (orthClassFinset hHab 4 0 0).card +
      2 * (orthClassFinset hHab 2 2 0).card +
      8 * (orthClassFinset hHab 1 3 0).card +
      4 * (orthClassFinset hHab 1 2 1).card := by
  obtain ⟨ψ, hH, ha⟩ := hψ
  have htriples : indexThreeTriples 4 =
      {(4, 0, 0), (3, 1, 0), (3, 0, 1), (2, 2, 0), (2, 1, 1), (2, 0, 2),
       (1, 3, 0), (1, 2, 1), (1, 1, 2), (1, 0, 3)} := by decide
  rw [card_normalizedOrthomorphism_eq_sum_orthClassFinset hHab, hcard, htriples]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; dsimp only
  have s301 := card_orthClass_swap_of_mulAut hHab ψ hH ha 3 0 1
  have s202 := card_orthClass_swap_of_mulAut hHab ψ hH ha 2 0 2
  have s103 := card_orthClass_swap_of_mulAut hHab ψ hH ha 1 0 3
  have s112 := card_orthClass_swap_of_mulAut hHab ψ hH ha 1 1 2
  have m30 := card_orthClass_mul_eq hHab 3 0
  have m21 := card_orthClass_mul_eq hHab 2 1
  omega

/-- **Index-three class reduction for $|H| = 5$**: when $[G : H] = 3$, $|H| = 5$, and an
automorphism of $G$ fixes $H$ and swaps the two nontrivial cosets, the number of normalized
orthomorphisms of $G$ reduces to six class sizes. -/
theorem card_normalizedOrthomorphism_of_index_three_card_five {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {H : Subgroup G} [DecidablePred (· ∈ H)] {a b : G}
    (hHab : Subgroup.IsIndexThreeTriple H a b) (hcard : Fintype.card H = 5)
    (hψ : ∃ ψ : MulAut G, (∀ x, ψ x ∈ H ↔ x ∈ H) ∧ ψ a ∈ b • (H : Set G)) :
    Fintype.card (NormalizedOrthomorphism G) =
      (orthClassFinset hHab 5 0 0).card +
      10 * (orthClassFinset hHab 1 4 0).card +
      2 * (orthClassFinset hHab 2 3 0).card +
      2 * (orthClassFinset hHab 3 2 0).card +
      5 * (orthClassFinset hHab 1 3 1).card +
      5 * (orthClassFinset hHab 1 2 2).card := by
  obtain ⟨ψ, hH, ha⟩ := hψ
  have htriples : indexThreeTriples 5 =
      {(5, 0, 0), (4, 1, 0), (4, 0, 1), (3, 2, 0), (3, 1, 1), (3, 0, 2),
       (2, 3, 0), (2, 2, 1), (2, 1, 2), (2, 0, 3),
       (1, 4, 0), (1, 3, 1), (1, 2, 2), (1, 1, 3), (1, 0, 4)} := by decide
  rw [card_normalizedOrthomorphism_eq_sum_orthClassFinset hHab, hcard, htriples]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; dsimp only
  have s401 := card_orthClass_swap_of_mulAut hHab ψ hH ha 4 0 1
  have s302 := card_orthClass_swap_of_mulAut hHab ψ hH ha 3 0 2
  have s212 := card_orthClass_swap_of_mulAut hHab ψ hH ha 2 1 2
  have s203 := card_orthClass_swap_of_mulAut hHab ψ hH ha 2 0 3
  have s104 := card_orthClass_swap_of_mulAut hHab ψ hH ha 1 0 4
  have s113 := card_orthClass_swap_of_mulAut hHab ψ hH ha 1 1 3
  have m40 := card_orthClass_mul_eq hHab 4 0
  have m31 := card_orthClass_mul_eq hHab 3 1
  have m22 := card_orthClass_mul_eq hHab 2 2
  omega

/-! ### 7. Concrete Witnesses -/

private def zmodThreeProdZModFourSubgroup :
    Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 4)) :=
  (MonoidHom.fst (Multiplicative (ZMod 3)) (Multiplicative (ZMod 4))).ker

private instance instDecidablePredMemZModFourSubgroup :
    DecidablePred (· ∈ zmodThreeProdZModFourSubgroup) :=
  fun p ↦ inferInstanceAs (Decidable (p.1 = 1))

private lemma zmodThreeProdZModFour_isIndexThreeTriple :
    Subgroup.IsIndexThreeTriple zmodThreeProdZModFourSubgroup
      (Multiplicative.ofAdd 1, 1) (Multiplicative.ofAdd 2, 1) := by
  refine ⟨MonoidHom.normal_ker _, ?_, by decide, by decide, by decide⟩
  have hmul := zmodThreeProdZModFourSubgroup.card_mul_index
  have hG : Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hH : Nat.card zmodThreeProdZModFourSubgroup = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hH, hG] at hmul; omega

/-- Non-degenerate instantiation of the $|H| = 4$ index-three class reduction on
$(\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$. -/
theorem zmodThreeProdZModFour_card_normalizedOrthomorphism :
    ∃ (H : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 4)))
      (_ : DecidablePred (· ∈ H))
      (a b : Multiplicative (ZMod 3) × Multiplicative (ZMod 4))
      (hHab : Subgroup.IsIndexThreeTriple H a b),
      Nontrivial (Multiplicative (ZMod 3) × Multiplicative (ZMod 4)) ∧
      Fintype.card (NormalizedOrthomorphism (Multiplicative (ZMod 3) × Multiplicative (ZMod 4))) =
        (orthClassFinset hHab 4 0 0).card +
        2 * (orthClassFinset hHab 2 2 0).card +
        8 * (orthClassFinset hHab 1 3 0).card +
        4 * (orthClassFinset hHab 1 2 1).card := by
  let G := Multiplicative (ZMod 3) × Multiplicative (ZMod 4)
  let a : G := (Multiplicative.ofAdd 1, 1)
  let b : G := (Multiplicative.ofAdd 2, 1)
  have hHab := zmodThreeProdZModFour_isIndexThreeTriple
  have hcard : Fintype.card zmodThreeProdZModFourSubgroup = 4 := by decide
  let ψ : MulAut G :=
    { toFun := fun p ↦ (p.1⁻¹, p.2)
      invFun := fun p ↦ (p.1⁻¹, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      map_mul' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ Prod.ext (mul_inv x₁ x₂) rfl }
  have hψ : ∃ φ : MulAut G,
      (∀ x, φ x ∈ zmodThreeProdZModFourSubgroup ↔ x ∈ zmodThreeProdZModFourSubgroup) ∧
        φ a ∈ b • (zmodThreeProdZModFourSubgroup : Set G) := by
    refine ⟨ψ, by decide, ?_⟩
    rw [_root_.mem_leftCoset_iff]
    change (Multiplicative.ofAdd 2, 1)⁻¹ * ((Multiplicative.ofAdd 1)⁻¹, 1) ∈
      zmodThreeProdZModFourSubgroup
    decide
  exact ⟨zmodThreeProdZModFourSubgroup, instDecidablePredMemZModFourSubgroup, a, b, hHab,
    ⟨⟨1, a, by decide⟩⟩,
    card_normalizedOrthomorphism_of_index_three_card_four hHab hcard hψ⟩

private def zmodThreeProdZModFiveSubgroup :
    Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 5)) :=
  (MonoidHom.fst (Multiplicative (ZMod 3)) (Multiplicative (ZMod 5))).ker

private instance instDecidablePredMemZModSubgroup :
    DecidablePred (· ∈ zmodThreeProdZModFiveSubgroup) :=
  fun p ↦ inferInstanceAs (Decidable (p.1 = 1))

private lemma zmodThreeProdZModFive_isIndexThreeTriple :
    Subgroup.IsIndexThreeTriple zmodThreeProdZModFiveSubgroup
      (Multiplicative.ofAdd 1, 1) (Multiplicative.ofAdd 2, 1) := by
  refine ⟨MonoidHom.normal_ker _, ?_, by decide, by decide, by decide⟩
  have hmul := zmodThreeProdZModFiveSubgroup.card_mul_index
  have hG : Nat.card (Multiplicative (ZMod 3) × Multiplicative (ZMod 5)) = 15 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hH : Nat.card zmodThreeProdZModFiveSubgroup = 5 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [hH, hG] at hmul; omega

/-- Non-degenerate instantiation of the $|H| = 5$ index-three class reduction and
$\mathcal{O}(5, 0, 0)$ nonemptiness on
$(\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/5\mathbb{Z})$. -/
theorem zmodThreeProdZModFive_card_normalizedOrthomorphism :
    ∃ (H : Subgroup (Multiplicative (ZMod 3) × Multiplicative (ZMod 5)))
      (_ : DecidablePred (· ∈ H))
      (a b : Multiplicative (ZMod 3) × Multiplicative (ZMod 5))
      (hHab : Subgroup.IsIndexThreeTriple H a b),
      Nontrivial (Multiplicative (ZMod 3) × Multiplicative (ZMod 5)) ∧
      1 ≤ (orthClassFinset hHab 5 0 0).card ∧
      Fintype.card (NormalizedOrthomorphism (Multiplicative (ZMod 3) × Multiplicative (ZMod 5))) =
        (orthClassFinset hHab 5 0 0).card +
        10 * (orthClassFinset hHab 1 4 0).card +
        2 * (orthClassFinset hHab 2 3 0).card +
        2 * (orthClassFinset hHab 3 2 0).card +
        5 * (orthClassFinset hHab 1 3 1).card +
        5 * (orthClassFinset hHab 1 2 2).card := by
  let G := Multiplicative (ZMod 3) × Multiplicative (ZMod 5)
  let a : G := (Multiplicative.ofAdd 1, 1)
  let b : G := (Multiplicative.ofAdd 2, 1)
  have hHab := zmodThreeProdZModFive_isIndexThreeTriple
  have hcard : Fintype.card zmodThreeProdZModFiveSubgroup = 5 := by decide
  let ψ : MulAut G :=
    { toFun := fun p ↦ (p.1⁻¹, p.2)
      invFun := fun p ↦ (p.1⁻¹, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      map_mul' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ Prod.ext (mul_inv x₁ x₂) rfl }
  have hψ : ∃ φ : MulAut G,
      (∀ x, φ x ∈ zmodThreeProdZModFiveSubgroup ↔ x ∈ zmodThreeProdZModFiveSubgroup) ∧
        φ a ∈ b • (zmodThreeProdZModFiveSubgroup : Set G) := by
    refine ⟨ψ, by decide, ?_⟩
    rw [_root_.mem_leftCoset_iff]
    change (Multiplicative.ofAdd 2, 1)⁻¹ * ((Multiplicative.ofAdd 1)⁻¹, 1) ∈
      zmodThreeProdZModFiveSubgroup
    decide
  let θ : NormalizedOrthomorphism G :=
    ⟨fun x ↦ x⁻¹, isOrthomorphism_iff.mpr ⟨inv_bijective, by decide⟩, inv_one⟩
  have hθ : θ ∈ orthClass hHab 5 0 0 := by
    rw [orthClass_def, collapsedPermMatrix_apply_eq_card, collapsedPermMatrix_apply_eq_card,
      collapsedPermMatrix_apply_eq_card]
    refine ⟨?_, ?_, ?_⟩
    · have hfilt : (Finset.univ.filter fun h : zmodThreeProdZModFiveSubgroup ↦
          θ (hHab.cosetRep 0 * h) ∈
            (hHab.cosetRep 0 : G) • (zmodThreeProdZModFiveSubgroup : Set G)) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun h ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [θ]⟩
      rw [hfilt, Finset.card_univ, hcard]
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun h hh ↦ ?_)
      have hmem : (a * h)⁻¹ ∈ zmodThreeProdZModFiveSubgroup := by simpa [θ] using hh
      rw [inv_mem_iff, mul_mem_cancel_right h.2] at hmem
      exact hHab.a_notMem hmem
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun h hh ↦ ?_)
      have hmem : (b * h)⁻¹ ∈ zmodThreeProdZModFiveSubgroup := by simpa [θ] using hh
      rw [inv_mem_iff, mul_mem_cancel_right h.2] at hmem
      exact hHab.b_notMem hmem
  exact ⟨zmodThreeProdZModFiveSubgroup, instDecidablePredMemZModSubgroup, a, b, hHab,
    ⟨⟨1, a, by decide⟩⟩,
    Finset.card_pos.mpr ⟨θ, (mem_orthClassFinset hHab 5 0 0 θ).mpr hθ⟩,
    card_normalizedOrthomorphism_of_index_three_card_five hHab hcard hψ⟩

end Group

end PaperLib

end
