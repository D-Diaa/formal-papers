module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Matchings, Assignment Costs, and Quantitative Short Augmenting Paths

This module develops finite assignment costs via Birkhoff's theorem and the structural theory of
matchings and odd-length augmenting paths on general bipartite relations `E : L → R → Prop`:

## Main definitions

- `PaperLib.BipartiteMatching.matchingCost`, `PaperLib.BipartiteMatching.minAssignmentCost`:
  permutation assignment cost and minimum-weight perfect matching value on a finite type.
- `PaperLib.BipartiteMatching.Matching`: symmetric partial-map bipartite matching, with
  `Matching.disjointUnion`, `Matching.card`, `maxMatchingCard`, `leftDegree`, `rightDegree`,
  and `HasDegreeBound`.
- `PaperLib.BipartiteMatching.AugPath`: odd-length augmenting path of index `ℓ` (edge length
  `2 * ℓ + 1`), with `AugPath.Disjoint`, `Matching.augmentMany`, and `Matching.augmentManySigma`.
- `PaperLib.BipartiteMatching.maxDisjointAugPathsAt`,
  `PaperLib.BipartiteMatching.maxDisjointShortAugPaths`,
  `PaperLib.BipartiteMatching.augPathConflictBound`.

## Main results

- `PaperLib.BipartiteMatching.minAssignmentCost_le_sum_of_mem_doublyStochastic`: Birkhoff–von
  Neumann lower bound relating minimum assignment cost to any doubly stochastic matrix.
- `PaperLib.BipartiteMatching.Matching.exists_vertexDisjoint_card_le_of_isMaximal`,
  `PaperLib.BipartiteMatching.Matching.exists_vertexDisjoint_card_le_of_card_eq_maxMatchingCard`:
  knockout disjoint-union survival bounds on `E₁ ⊔ E₂`.
- `PaperLib.BipartiteMatching.Matching.exists_equiv_extending`,
  `PaperLib.BipartiteMatching.Matching.minAssignmentCost_le_of_matching`:
  bijective completion and two-level assignment-cost upper bound.
- `PaperLib.BipartiteMatching.maxMatchingCard_sub_card_le`,
  `PaperLib.BipartiteMatching.card_eq_maxMatchingCard_iff_forall_isEmpty_augPath`:
  quantitative and classical Berge short-augmenting-path theorems.
- `PaperLib.BipartiteMatching.AugPath.card_not_disjoint_le_augPathConflictBound`:
  uniform bounded-degree augmenting-path conflict bound `2 * (ℓ + 1)^2 * d^(ℓ + 1)`.

## References

- C. Berge, *Two theorems in graph theory*, Proc. Natl. Acad. Sci. USA 43 (1957), 842–844,
  doi:10.1073/pnas.43.9.842.
- G. Birkhoff, *Tres observaciones sobre el álgebra lineal*, Univ. Nac. Tucumán Rev. Ser. A
  5 (1946), 147–151.
- H. N. Nguyen and K. Onak, *Constant-time approximation algorithms via local improvements*,
  Proc. 49th FOCS (2008), 327–336, doi:10.1109/FOCS.2008.81.
-/

public section

namespace PaperLib.BipartiteMatching

/-! ### Permutation assignment cost and Birkhoff–von Neumann bound -/

section AssignmentCost

variable {ι : Type*} [Fintype ι]

/-- Total assignment cost `∑ i, w i (σ i)` of a permutation `σ` under cost matrix `w`. -/
def matchingCost (w : ι → ι → ℝ) (σ : Equiv.Perm ι) : ℝ := ∑ i : ι, w i (σ i)

@[simp]
lemma matchingCost_apply (w : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    matchingCost w σ = ∑ i : ι, w i (σ i) := by rfl

/-- Minimum assignment (minimum-weight perfect matching) cost over all permutations of `ι`. -/
noncomputable def minAssignmentCost (w : ι → ι → ℝ) : ℝ := sInf (Set.range (matchingCost w))

private lemma range_matchingCost_nonempty (w : ι → ι → ℝ) :
    (Set.range (matchingCost w)).Nonempty := ⟨matchingCost w (Equiv.refl ι), Equiv.refl ι, rfl⟩

private lemma range_matchingCost_bddBelow (w : ι → ι → ℝ) :
    BddBelow (Set.range (matchingCost w)) := by
  classical
  exact (Set.finite_range (matchingCost w)).bddBelow

/-- Every permutation's assignment cost upper-bounds `minAssignmentCost w`. -/
theorem minAssignmentCost_le_matchingCost (w : ι → ι → ℝ) (σ : Equiv.Perm ι) :
    minAssignmentCost w ≤ matchingCost w σ := csInf_le (range_matchingCost_bddBelow w) ⟨σ, rfl⟩

/-- Diagonal upper bound `minAssignmentCost w ≤ ∑ i, w i i`. -/
theorem minAssignmentCost_le_sum_diag (w : ι → ι → ℝ) :
    minAssignmentCost w ≤ ∑ i : ι, w i i := minAssignmentCost_le_matchingCost w (Equiv.refl ι)

/-- `r ≤ minAssignmentCost w` iff `r` is bounded by every permutation's assignment cost. -/
theorem le_minAssignmentCost_iff {w : ι → ι → ℝ} {r : ℝ} :
    r ≤ minAssignmentCost w ↔ ∀ σ : Equiv.Perm ι, r ≤ matchingCost w σ := by
  refine ⟨fun h σ ↦ h.trans (minAssignmentCost_le_matchingCost w σ), fun h ↦ ?_⟩
  exact le_csInf (range_matchingCost_nonempty w) (by rintro _ ⟨σ, rfl⟩; exact h σ)

/-- Attainment of `minAssignmentCost w` by some permutation `σ : Equiv.Perm ι`. -/
theorem exists_matchingCost_eq_minAssignmentCost (w : ι → ι → ℝ) :
    ∃ σ : Equiv.Perm ι, matchingCost w σ = minAssignmentCost w := by
  classical
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ (matchingCost w) Finset.univ_nonempty
  exact ⟨σ, le_antisymm (le_minAssignmentCost_iff.mpr fun τ ↦ hσ τ (Finset.mem_univ τ))
    (minAssignmentCost_le_matchingCost w σ)⟩

/-- **Birkhoff–von Neumann bound**: `minAssignmentCost w` is at most the Frobenius inner product
`∑ i, ∑ j, w i j * M i j` for every doubly stochastic matrix `M`. -/
theorem minAssignmentCost_le_sum_of_mem_doublyStochastic [DecidableEq ι] (w : ι → ι → ℝ)
    {M : Matrix ι ι ℝ} (hM : M ∈ doublyStochastic ℝ ι) :
    minAssignmentCost w ≤ ∑ i : ι, ∑ j : ι, w i j * M i j := by
  obtain ⟨c, hc0, hc1, hsum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hperm : ∀ σ : Equiv.Perm ι,
      ∑ i : ι, ∑ j : ι, w i j * (σ.permMatrix ℝ) i j = matchingCost w σ := by
    intro σ
    rw [matchingCost_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have heval : ∑ i : ι, ∑ j : ι, w i j * M i j = ∑ σ : Equiv.Perm ι, c σ * matchingCost w σ := by
    rw [← hsum]
    calc ∑ i : ι, ∑ j : ι, w i j * (∑ σ : Equiv.Perm ι, c σ • (σ.permMatrix ℝ)) i j
        = ∑ i : ι, ∑ σ : Equiv.Perm ι, ∑ j : ι, w i j * (c σ * (σ.permMatrix ℝ) i j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ σ : Equiv.Perm ι, ∑ i : ι, ∑ j : ι, w i j * (c σ * (σ.permMatrix ℝ) i j) :=
          Finset.sum_comm
      _ = ∑ σ : Equiv.Perm ι, c σ * matchingCost w σ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [← hperm σ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heval]
  calc minAssignmentCost w
      = (∑ σ : Equiv.Perm ι, c σ) * minAssignmentCost w := by rw [hc1, one_mul]
    _ = ∑ σ : Equiv.Perm ι, c σ * minAssignmentCost w := Finset.sum_mul _ _ _
    _ ≤ ∑ σ : Equiv.Perm ι, c σ * matchingCost w σ :=
        Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (minAssignmentCost_le_matchingCost w σ) (hc0 σ)

end AssignmentCost

/-! ### Bipartite matchings, disjoint unions, cardinality, and degree bounds -/

/-- Partial matching on a bipartite relation `E : L → R → Prop`, represented symmetrically by
mutually inverse partial partner maps `partnerL : L → Option R` and `partnerR : R → Option L`. -/
@[ext]
structure Matching {L R : Type*} (E : L → R → Prop) where
  /-- Right partner assigned to a left vertex (`none` if unmatched). -/
  partnerL : L → Option R
  /-- Left partner assigned to a right vertex (`none` if unmatched). -/
  partnerR : R → Option L
  /-- Reciprocity between left-to-right and right-to-left partner assignments. -/
  partnerL_eq_some_iff : ∀ u v, partnerL u = some v ↔ partnerR v = some u
  /-- Every matched pair satisfies the bipartite relation `E`. -/
  adj_of_partnerL : ∀ u v, partnerL u = some v → E u v

section BasicMatching

variable {L R : Type*} {E E₁ E₂ : L → R → Prop}

/-- Two matchings are equal whenever their left partner maps agree pointwise. -/
theorem Matching.ext_partnerL {M₁ M₂ : Matching E} (h : ∀ u, M₁.partnerL u = M₂.partnerL u) :
    M₁ = M₂ := by
  ext u v <;> [rw [h]; rw [← M₁.partnerL_eq_some_iff, ← M₂.partnerL_eq_some_iff, h]]

/-- Every right-to-left matched pair satisfies `E`. -/
theorem Matching.adj_of_partnerR (M : Matching E) {v : R} {u : L}
    (h : M.partnerR v = some u) : E u v :=
  M.adj_of_partnerL u v ((M.partnerL_eq_some_iff u v).mpr h)

/-- Partial injectivity of `partnerL` on matched left vertices. -/
theorem Matching.partnerL_injOn_some (M : Matching E) {u₁ u₂ : L} {v : R}
    (h₁ : M.partnerL u₁ = some v) (h₂ : M.partnerL u₂ = some v) : u₁ = u₂ :=
  Option.some.inj <|
    ((M.partnerL_eq_some_iff u₁ v).mp h₁).symm.trans ((M.partnerL_eq_some_iff u₂ v).mp h₂)

/-- Partial injectivity of `partnerR` on matched right vertices. -/
theorem Matching.partnerR_injOn_some (M : Matching E) {v₁ v₂ : R} {u : L}
    (h₁ : M.partnerR v₁ = some u) (h₂ : M.partnerR v₂ = some u) : v₁ = v₂ :=
  Option.some.inj <|
    ((M.partnerL_eq_some_iff u v₁).mpr h₁).symm.trans ((M.partnerL_eq_some_iff u v₂).mpr h₂)

/-- Empty matching on `E` leaving every vertex unmatched. -/
def Matching.empty (E : L → R → Prop) : Matching E :=
  ⟨fun _ ↦ none, fun _ ↦ none, fun _ _ ↦ by simp, fun _ _ h ↦ by cases h⟩

@[simp]
lemma Matching.empty_partnerL (u : L) : (Matching.empty E).partnerL u = none := by rfl

@[simp]
lemma Matching.empty_partnerR (v : R) : (Matching.empty E).partnerR v = none := by rfl

/-- Inhabitation of `Matching E` by the empty matching. -/
instance Matching.instInhabited : Inhabited (Matching E) := ⟨Matching.empty E⟩

/-- Predicate that `u : L` is matched in `M`. -/
@[expose] def Matching.IsMatchedL (M : Matching E) (u : L) : Prop := ∃ v, M.partnerL u = some v

/-- Predicate that `v : R` is matched in `M`. -/
@[expose] def Matching.IsMatchedR (M : Matching E) (v : R) : Prop := ∃ u, M.partnerR v = some u

lemma Matching.isMatchedL_iff_isSome (M : Matching E) (u : L) :
    M.IsMatchedL u ↔ (M.partnerL u).isSome = true := Option.isSome_iff_exists.symm

lemma Matching.isMatchedR_iff_isSome (M : Matching E) (v : R) :
    M.IsMatchedR v ↔ (M.partnerR v).isSome = true := Option.isSome_iff_exists.symm

lemma Matching.not_isMatchedL_iff (M : Matching E) (u : L) :
    ¬ M.IsMatchedL u ↔ M.partnerL u = none := by cases h : M.partnerL u <;> simp [IsMatchedL, h]

lemma Matching.not_isMatchedR_iff (M : Matching E) (v : R) :
    ¬ M.IsMatchedR v ↔ M.partnerR v = none := by cases h : M.partnerR v <;> simp [IsMatchedR, h]

@[simp]
lemma Matching.not_isMatchedL_empty (u : L) : ¬ (Matching.empty E).IsMatchedL u := by
  simp [IsMatchedL]

@[simp]
lemma Matching.not_isMatchedR_empty (v : R) : ¬ (Matching.empty E).IsMatchedR v := by
  simp [IsMatchedR]

/-- Canonical bijection between matched left vertices and matched right vertices of `M`. -/
def Matching.matchedEquiv (M : Matching E) :
    {u : L // M.IsMatchedL u} ≃ {v : R // M.IsMatchedR v} where
  toFun u := ⟨(M.partnerL u.1).get ((M.isMatchedL_iff_isSome u.1).mp u.2),
    ⟨u.1, (M.partnerL_eq_some_iff _ _).mp (Option.some_get _).symm⟩⟩
  invFun v := ⟨(M.partnerR v.1).get ((M.isMatchedR_iff_isSome v.1).mp v.2),
    ⟨v.1, (M.partnerL_eq_some_iff _ _).mpr (Option.some_get _).symm⟩⟩
  left_inv u := Subtype.ext <| Option.some.inj <|
    (Option.some_get _).trans ((M.partnerL_eq_some_iff u.1 _).mp (Option.some_get _).symm)
  right_inv v := Subtype.ext <| Option.some.inj <|
    (Option.some_get _).trans ((M.partnerL_eq_some_iff _ v.1).mpr (Option.some_get _).symm)

/-- Pushforward of a matching along `E₁ ≤ E₂`. -/
def Matching.mono (h : E₁ ≤ E₂) (M : Matching E₁) : Matching E₂ :=
  ⟨M.partnerL, M.partnerR, M.partnerL_eq_some_iff, fun u v huv ↦ h u v (M.adj_of_partnerL u v huv)⟩

@[simp]
lemma Matching.mono_partnerL (h : E₁ ≤ E₂) (M : Matching E₁) (u : L) :
    (M.mono h).partnerL u = M.partnerL u := by rfl

@[simp]
lemma Matching.mono_partnerR (h : E₁ ≤ E₂) (M : Matching E₁) (v : R) :
    (M.mono h).partnerR v = M.partnerR v := by rfl

@[simp]
lemma Matching.mono_isMatchedL (h : E₁ ≤ E₂) (M : Matching E₁) (u : L) :
    (M.mono h).IsMatchedL u ↔ M.IsMatchedL u := Iff.rfl

@[simp]
lemma Matching.mono_isMatchedR (h : E₁ ≤ E₂) (M : Matching E₁) (v : R) :
    (M.mono h).IsMatchedR v ↔ M.IsMatchedR v := Iff.rfl

/-- Inclusion-maximality of `M` in `E`: every edge of `E` meets `M`. -/
def Matching.IsMaximal (M : Matching E) : Prop :=
  ∀ u v, E u v → M.IsMatchedL u ∨ M.IsMatchedR v

/-- Vertex disjointness of two matchings `M₁` and `M₂` on `(L, R)`. -/
@[expose] def Matching.VertexDisjoint (M₁ : Matching E₁) (M₂ : Matching E₂) : Prop :=
  (∀ u, ¬ (M₁.IsMatchedL u ∧ M₂.IsMatchedL u)) ∧ (∀ v, ¬ (M₁.IsMatchedR v ∧ M₂.IsMatchedR v))

/-- Symmetry of `Matching.VertexDisjoint`. -/
theorem Matching.VertexDisjoint.symm {M₁ : Matching E₁} {M₂ : Matching E₂}
    (h : M₁.VertexDisjoint M₂) : M₂.VertexDisjoint M₁ :=
  ⟨fun u hu ↦ h.1 u ⟨hu.2, hu.1⟩, fun v hv ↦ h.2 v ⟨hv.2, hv.1⟩⟩

/-- Disjoint union of vertex-disjoint matchings `M₁ : Matching E₁` and `M₂ : Matching E₂`. -/
def Matching.disjointUnion (M₁ : Matching E₁) (M₂ : Matching E₂)
    (h : M₁.VertexDisjoint M₂) : Matching (fun u v ↦ E₁ u v ∨ E₂ u v) where
  partnerL u := (M₁.partnerL u).or (M₂.partnerL u)
  partnerR v := (M₁.partnerR v).or (M₂.partnerR v)
  partnerL_eq_some_iff u v := by
    constructor <;> intro hm
    · cases h₁ : M₁.partnerL u with
      | some w =>
        rw [h₁] at hm; injection hm with hw; subst hw
        rw [(M₁.partnerL_eq_some_iff u w).mp h₁]; rfl
      | none =>
        rw [h₁, Option.none_or] at hm
        have h₂R := (M₂.partnerL_eq_some_iff u v).mp hm
        rw [(M₁.not_isMatchedR_iff v).mp fun hv₁ ↦ h.2 v ⟨hv₁, ⟨u, h₂R⟩⟩, Option.none_or, h₂R]
    · cases h₁ : M₁.partnerR v with
      | some x =>
        rw [h₁] at hm; injection hm with hx; subst hx
        rw [(M₁.partnerL_eq_some_iff x v).mpr h₁]; rfl
      | none =>
        rw [h₁, Option.none_or] at hm
        have h₂L := (M₂.partnerL_eq_some_iff u v).mpr hm
        rw [(M₁.not_isMatchedL_iff u).mp fun hu₁ ↦ h.1 u ⟨hu₁, ⟨v, h₂L⟩⟩, Option.none_or, h₂L]
  adj_of_partnerL u v huv := by
    cases h₁ : M₁.partnerL u with
    | some w =>
      rw [h₁] at huv; injection huv with hw; subst hw; exact Or.inl (M₁.adj_of_partnerL _ _ h₁)
    | none => rw [h₁, Option.none_or] at huv; exact Or.inr (M₂.adj_of_partnerL u v huv)

@[simp]
lemma Matching.disjointUnion_partnerL (M₁ : Matching E₁) (M₂ : Matching E₂)
    (h : M₁.VertexDisjoint M₂) (u : L) :
    (M₁.disjointUnion M₂ h).partnerL u = (M₁.partnerL u).or (M₂.partnerL u) := by rfl

@[simp]
lemma Matching.disjointUnion_partnerR (M₁ : Matching E₁) (M₂ : Matching E₂)
    (h : M₁.VertexDisjoint M₂) (v : R) :
    (M₁.disjointUnion M₂ h).partnerR v = (M₁.partnerR v).or (M₂.partnerR v) := by rfl

@[simp]
lemma Matching.disjointUnion_isMatchedL (M₁ : Matching E₁) (M₂ : Matching E₂)
    (h : M₁.VertexDisjoint M₂) (u : L) :
    (M₁.disjointUnion M₂ h).IsMatchedL u ↔ M₁.IsMatchedL u ∨ M₂.IsMatchedL u := by
  simp [isMatchedL_iff_isSome]

@[simp]
lemma Matching.disjointUnion_isMatchedR (M₁ : Matching E₁) (M₂ : Matching E₂)
    (h : M₁.VertexDisjoint M₂) (v : R) :
    (M₁.disjointUnion M₂ h).IsMatchedR v ↔ M₁.IsMatchedR v ∨ M₂.IsMatchedR v := by
  simp [isMatchedR_iff_isSome]

end BasicMatching

section FiniteMatching

variable {L R : Type*}

/-- Number of matched edges of `M`, counting left vertices `u : L` with `(M.partnerL u).isSome`. -/
@[expose] def Matching.card [Fintype L] {E : L → R → Prop} (M : Matching E) : ℕ :=
  (Finset.univ.filter fun u : L ↦ (M.partnerL u).isSome).card

@[simp] lemma Matching.empty_card [Fintype L] (E : L → R → Prop) : (Matching.empty E).card = 0 := by
  simp [card]
@[simp] lemma Matching.mono_card [Fintype L] {E₁ E₂ : L → R → Prop} (h : E₁ ≤ E₂)
    (M : Matching E₁) : (M.mono h).card = M.card := by rfl

/-- Matching cardinality is at most `Fintype.card L`. -/
theorem Matching.card_le_card_left [Fintype L] {E : L → R → Prop} (M : Matching E) :
    M.card ≤ Fintype.card L := Finset.card_filter_le _ _

theorem Matching.card_eq_card_isMatchedL [Fintype L] {E : L → R → Prop} (M : Matching E)
    [DecidablePred fun u : L ↦ M.IsMatchedL u] :
    M.card = (Finset.univ.filter fun u : L ↦ M.IsMatchedL u).card :=
  congrArg Finset.card (Finset.filter_congr fun u _ ↦ (M.isMatchedL_iff_isSome u).symm)

/-- Matching cardinality equals the number of matched right vertices when `[Fintype R]`. -/
theorem Matching.card_eq_card_filter_partnerR [Fintype L] [Fintype R] {E : L → R → Prop}
    (M : Matching E) :
    M.card = (Finset.univ.filter fun v : R ↦ (M.partnerR v).isSome).card := by
  refine Finset.card_bij (fun u hu ↦ (M.partnerL u).get (Finset.mem_filter.mp hu).2) ?_ ?_ ?_
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(M.partnerL_eq_some_iff _ _).mp (Option.some_get _).symm]; rfl
  · intro u₁ hu₁ u₂ hu₂ heq
    have h₁ : M.partnerL u₁ = some ((M.partnerL u₁).get (Finset.mem_filter.mp hu₁).2) :=
      (Option.some_get _).symm
    exact M.partnerL_injOn_some (heq ▸ h₁) (Option.some_get _).symm
  · intro v hv
    let u := (M.partnerR v).get (Finset.mem_filter.mp hv).2
    have hL : M.partnerL u = some v := (M.partnerL_eq_some_iff u v).mpr (Option.some_get _).symm
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hL]⟩,
      Option.some.inj ((Option.some_get _).trans hL)⟩

/-- Matching cardinality is at most `Fintype.card R`. -/
theorem Matching.card_le_card_right [Fintype L] [Fintype R] {E : L → R → Prop}
    (M : Matching E) : M.card ≤ Fintype.card R :=
  M.card_eq_card_filter_partnerR ▸ Finset.card_filter_le _ _

/-- Additivity of `Matching.card` across vertex-disjoint unions. -/
@[simp]
theorem Matching.disjointUnion_card [Fintype L] {E₁ E₂ : L → R → Prop}
    (M₁ : Matching E₁) (M₂ : Matching E₂) (h : M₁.VertexDisjoint M₂) :
    (M₁.disjointUnion M₂ h).card = M₁.card + M₂.card := by
  classical
  have hunion : (Finset.univ.filter fun u : L ↦ ((M₁.disjointUnion M₂ h).partnerL u).isSome) =
      (Finset.univ.filter fun u : L ↦ (M₁.partnerL u).isSome) ∪
        (Finset.univ.filter fun u : L ↦ (M₂.partnerL u).isSome) := by ext u; simp
  have hdisj : Disjoint (Finset.univ.filter fun u : L ↦ (M₁.partnerL u).isSome)
      (Finset.univ.filter fun u : L ↦ (M₂.partnerL u).isSome) :=
    Finset.disjoint_filter.mpr fun u _ h₁ h₂ ↦
      h.1 u ⟨(M₁.isMatchedL_iff_isSome u).mpr h₁, (M₂.isMatchedL_iff_isSome u).mpr h₂⟩
  rw [card, hunion, Finset.card_union_of_disjoint hdisj, ← card, ← card]

/-- Every bipartite relation on finite types admits only finitely many matchings. -/
instance Matching.instFinite [Finite L] [Finite R] {E : L → R → Prop} : Finite (Matching E) :=
  Finite.of_injective Matching.partnerL fun _ _ h ↦ Matching.ext_partnerL (congr_fun h)

/-- Computable `Fintype` instance on `Matching E` under decidable equality and relation. -/
instance Matching.instFintype [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    {E : L → R → Prop} [DecidableRel E] : Fintype (Matching E) :=
  Fintype.ofEquiv
    {p : (L → Option R) × (R → Option L) //
      (∀ u v, p.1 u = some v ↔ p.2 v = some u) ∧ ∀ u v, p.1 u = some v → E u v}
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩,
     fun M ↦ ⟨⟨M.partnerL, M.partnerR⟩, M.partnerL_eq_some_iff, M.adj_of_partnerL⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Maximum cardinality `ν(E)` of a matching on `E : L → R → Prop`. -/
noncomputable def maxMatchingCard [Fintype L] (E : L → R → Prop) : ℕ :=
  sSup (Set.range (Matching.card (E := E)))

private lemma range_matchingCard_bddAbove [Fintype L] {E : L → R → Prop} :
    BddAbove (Set.range (Matching.card (E := E))) :=
  ⟨Fintype.card L, by rintro _ ⟨M, rfl⟩; exact M.card_le_card_left⟩

/-- Every matching of `E` has cardinality at most `maxMatchingCard E`. -/
theorem card_le_maxMatchingCard [Fintype L] {E : L → R → Prop} (M : Matching E) :
    M.card ≤ maxMatchingCard E := le_csSup range_matchingCard_bddAbove ⟨M, rfl⟩

/-- Existence of a maximum matching attaining `maxMatchingCard E`. -/
theorem exists_card_eq_maxMatchingCard [Fintype L] (E : L → R → Prop) :
    ∃ M : Matching E, M.card = maxMatchingCard E := by
  have hne : (Set.range (Matching.card (E := E))).Nonempty :=
    ⟨0, Matching.empty E, Matching.empty_card E⟩
  exact Nat.sSup_mem hne range_matchingCard_bddAbove

/-- Monotonicity of `maxMatchingCard` with respect to `E₁ ≤ E₂`. -/
@[gcongr]
theorem maxMatchingCard_mono [Fintype L] {E₁ E₂ : L → R → Prop} (h : E₁ ≤ E₂) :
    maxMatchingCard E₁ ≤ maxMatchingCard E₂ := by
  obtain ⟨M, hM⟩ := exists_card_eq_maxMatchingCard E₁; exact hM ▸ card_le_maxMatchingCard (M.mono h)

/-- Upper bound `maxMatchingCard E ≤ Fintype.card L`. -/
theorem maxMatchingCard_le_card_left [Fintype L] (E : L → R → Prop) :
    maxMatchingCard E ≤ Fintype.card L := by
  obtain ⟨M, hM⟩ := exists_card_eq_maxMatchingCard E; exact hM ▸ M.card_le_card_left

/-- Upper bound `maxMatchingCard E ≤ Fintype.card R`. -/
theorem maxMatchingCard_le_card_right [Fintype L] [Fintype R] (E : L → R → Prop) :
    maxMatchingCard E ≤ Fintype.card R := by
  obtain ⟨M, hM⟩ := exists_card_eq_maxMatchingCard E; exact hM ▸ M.card_le_card_right

@[simp]
lemma maxMatchingCard_bot [Fintype L] :
    maxMatchingCard (fun (_ : L) (_ : R) ↦ False) = 0 := by
  obtain ⟨M, hM⟩ := exists_card_eq_maxMatchingCard (fun (_ : L) (_ : R) ↦ False)
  have hzero : M = Matching.empty _ := Matching.ext_partnerL fun u ↦ by
    cases hL : M.partnerL u <;> [rfl; exact False.elim (M.adj_of_partnerL u _ hL)]
  rw [← hM, hzero, Matching.empty_card]

/-- Degree of a left vertex `u : L` in `E : L → R → Prop`. -/
noncomputable def leftDegree [Fintype R] (E : L → R → Prop) (u : L) : ℕ :=
  (Set.toFinite {v : R | E u v}).toFinset.card

/-- Degree of a right vertex `v : R` in `E : L → R → Prop`. -/
noncomputable def rightDegree [Fintype L] (E : L → R → Prop) (v : R) : ℕ :=
  (Set.toFinite {u : L | E u v}).toFinset.card

@[simp]
lemma leftDegree_eq_card_filter [Fintype R] (E : L → R → Prop) (u : L)
    [DecidablePred (E u)] : leftDegree E u = (Finset.univ.filter (E u)).card := by
  rw [leftDegree]; congr 1; ext v; simp

@[simp]
lemma rightDegree_eq_card_filter [Fintype L] (E : L → R → Prop) (v : R)
    [DecidablePred fun u ↦ E u v] :
    rightDegree E v = (Finset.univ.filter fun u ↦ E u v).card := by
  rw [rightDegree]; congr 1; ext u; simp

/-- Uniform bipartite maximum-degree bound `d` on both parts of `E`. -/
@[expose]
def HasDegreeBound [Fintype L] [Fintype R] (E : L → R → Prop) (d : ℕ) : Prop :=
  (∀ u : L, leftDegree E u ≤ d) ∧ ∀ v : R, rightDegree E v ≤ d

/-- Monotonicity of `HasDegreeBound` in the degree bound `d`. -/
theorem HasDegreeBound.mono_bound [Fintype L] [Fintype R] {E : L → R → Prop} {d₁ d₂ : ℕ}
    (h : HasDegreeBound E d₁) (hd : d₁ ≤ d₂) : HasDegreeBound E d₂ :=
  ⟨fun u ↦ (h.1 u).trans hd, fun v ↦ (h.2 v).trans hd⟩

end FiniteMatching

/-! ### Odd-length augmenting paths and simultaneous disjoint augmentation -/

/-- Augmenting path of index `ℓ` (edge length `2 * ℓ + 1`) for `M : Matching E`, alternating
between `ℓ + 1` forward edges of `E` and `ℓ` backward matched edges of `M` from a free left vertex
`lefts 0` to a free right vertex `rights (Fin.last ℓ)`. -/
@[ext]
structure AugPath {L R : Type*} (E : L → R → Prop) (M : Matching E) (ℓ : ℕ) where
  /-- Sequence of `ℓ + 1` distinct left vertices along the path. -/
  lefts : Fin (ℓ + 1) → L
  /-- Sequence of `ℓ + 1` distinct right vertices along the path. -/
  rights : Fin (ℓ + 1) → R
  /-- Left vertices along the path are pairwise distinct. -/
  injective_lefts : Function.Injective lefts
  /-- Right vertices along the path are pairwise distinct. -/
  injective_rights : Function.Injective rights
  /-- Initial left vertex `lefts 0` is unmatched in `M`. -/
  start_free : M.partnerL (lefts 0) = none
  /-- Terminal right vertex `rights (Fin.last ℓ)` is unmatched in `M`. -/
  end_free : M.partnerR (rights (Fin.last ℓ)) = none
  /-- Every forward step `(lefts i, rights i)` lies in `E`. -/
  step_edge : ∀ i : Fin (ℓ + 1), E (lefts i) (rights i)
  /-- Every backward step `(rights i.castSucc, lefts i.succ)` is matched in `M`. -/
  step_matched : ∀ i : Fin ℓ, M.partnerR (rights i.castSucc) = some (lefts i.succ)

section AugmentingPath

variable {L R : Type*} {E : L → R → Prop} {M : Matching E}

lemma AugPath.partnerL_lefts_succ {ℓ : ℕ} (P : AugPath E M ℓ) (i : Fin ℓ) :
    M.partnerL (P.lefts i.succ) = some (P.rights i.castSucc) :=
  (M.partnerL_eq_some_iff _ _).mpr (P.step_matched i)

/-- Vertex disjointness of two augmenting paths (possibly of different lengths). -/
def AugPath.Disjoint {ℓ₁ ℓ₂ : ℕ} (P : AugPath E M ℓ₁) (Q : AugPath E M ℓ₂) : Prop :=
  _root_.Disjoint (Set.range P.lefts) (Set.range Q.lefts) ∧
    _root_.Disjoint (Set.range P.rights) (Set.range Q.rights)

lemma AugPath.disjoint_iff {ℓ₁ ℓ₂ : ℕ} (P : AugPath E M ℓ₁) (Q : AugPath E M ℓ₂) :
    P.Disjoint Q ↔ (∀ i j, P.lefts i ≠ Q.lefts j) ∧ ∀ i j, P.rights i ≠ Q.rights j := by
  simp [AugPath.Disjoint, Set.disjoint_iff_forall_ne]

/-- Symmetry of `AugPath.Disjoint`. -/
theorem AugPath.Disjoint.symm {ℓ₁ ℓ₂ : ℕ} {P : AugPath E M ℓ₁} {Q : AugPath E M ℓ₂}
    (h : P.Disjoint Q) : Q.Disjoint P := ⟨h.1.symm, h.2.symm⟩

@[simp]
lemma AugPath.not_disjoint_self {ℓ : ℕ} (P : AugPath E M ℓ) : ¬ P.Disjoint P := by
  rw [AugPath.disjoint_iff]; push Not; exact fun h ↦ absurd rfl (h 0 0)

/-- Finiteness of `AugPath E M ℓ` on finite vertex types. -/
instance AugPath.instFinite [Finite L] [Finite R] {ℓ : ℕ} : Finite (AugPath E M ℓ) :=
  Finite.of_injective (fun P : AugPath E M ℓ ↦ (P.lefts, P.rights)) fun _ _ h ↦ by
    ext <;> [exact congr_fun (Prod.mk.inj h).1 _; exact congr_fun (Prod.mk.inj h).2 _]

/-- Computable `Fintype` instance on `AugPath E M ℓ` under decidable equality and relation. -/
instance AugPath.instFintype [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    [DecidableRel E] {ℓ : ℕ} : Fintype (AugPath E M ℓ) :=
  Fintype.ofEquiv
    {p : (Fin (ℓ + 1) → L) × (Fin (ℓ + 1) → R) //
      Function.Injective p.1 ∧ Function.Injective p.2 ∧
        M.partnerL (p.1 0) = none ∧ M.partnerR (p.2 (Fin.last ℓ)) = none ∧
        (∀ i, E (p.1 i) (p.2 i)) ∧ ∀ i : Fin ℓ, M.partnerR (p.2 i.castSucc) = some (p.1 i.succ)}
    ⟨fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩,
     fun P ↦ ⟨⟨P.lefts, P.rights⟩, P.injective_lefts, P.injective_rights, P.start_free,
       P.end_free, P.step_edge, P.step_matched⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Simultaneous augmentation of `M` along an indexed pairwise-disjoint family of augmenting
paths. -/
noncomputable def Matching.augmentIndexed {ι : Type*} {ℓ : ι → ℕ} (M : Matching E)
    (P : ∀ a : ι, AugPath E M (ℓ a)) (hDisj : Pairwise fun a b ↦ (P a).Disjoint (P b)) :
    Matching E := by
  classical
  have hLu : ∀ {a₁ a₂ : ι} {i₁ : Fin (ℓ a₁ + 1)} {i₂ : Fin (ℓ a₂ + 1)},
      (P a₁).lefts i₁ = (P a₂).lefts i₂ → (P a₁).rights i₁ = (P a₂).rights i₂ := by
    intro a₁ a₂ i₁ i₂ heq
    have ha : a₁ = a₂ := by
      by_contra hne; exact ((AugPath.disjoint_iff _ _).mp (hDisj hne)).1 i₁ i₂ heq
    subst ha; rw [(P a₁).injective_lefts heq]
  have hRu : ∀ {a₁ a₂ : ι} {j₁ : Fin (ℓ a₁ + 1)} {j₂ : Fin (ℓ a₂ + 1)},
      (P a₁).rights j₁ = (P a₂).rights j₂ → (P a₁).lefts j₁ = (P a₂).lefts j₂ := by
    intro a₁ a₂ j₁ j₂ heq
    have ha : a₁ = a₂ := by
      by_contra hne; exact ((AugPath.disjoint_iff _ _).mp (hDisj hne)).2 j₁ j₂ heq
    subst ha; rw [(P a₁).injective_rights heq]
  refine
    { partnerL := fun u ↦
        if h : ∃ (a : ι) (i : Fin (ℓ a + 1)), (P a).lefts i = u then
          some ((P h.choose).rights h.choose_spec.choose)
        else M.partnerL u
      partnerR := fun v ↦
        if h : ∃ (a : ι) (j : Fin (ℓ a + 1)), (P a).rights j = v then
          some ((P h.choose).lefts h.choose_spec.choose)
        else M.partnerR v
      partnerL_eq_some_iff := fun u v ↦ ?_
      adj_of_partnerL := fun u v huv ↦ ?_ }
  · constructor <;> intro hm
    · split_ifs at hm with hu
      · injection hm with hv; subst hv
        have hv' : ∃ (a : ι) (j : Fin (ℓ a + 1)),
            (P a).rights j = (P hu.choose).rights hu.choose_spec.choose :=
          ⟨hu.choose, hu.choose_spec.choose, rfl⟩
        simp only [hv', ↓reduceDIte, Option.some.injEq]
        exact (hRu hv'.choose_spec.choose_spec).trans hu.choose_spec.choose_spec
      · have hv : ¬ ∃ (a : ι) (j : Fin (ℓ a + 1)), (P a).rights j = v := by
          rintro ⟨a, j, rfl⟩
          refine j.lastCases (fun hlast ↦ ?_) (fun k hk ↦ ?_) ((M.partnerL_eq_some_iff _ _).mp hm)
          · rw [(P a).end_free] at hlast; cases hlast
          · rw [(P a).step_matched k] at hk; injection hk with hk'; exact hu ⟨a, k.succ, hk'⟩
        simp only [hv, ↓reduceDIte]; exact (M.partnerL_eq_some_iff u v).mp hm
    · split_ifs at hm with hv
      · injection hm with hu; subst hu
        have hu' : ∃ (a : ι) (i : Fin (ℓ a + 1)),
            (P a).lefts i = (P hv.choose).lefts hv.choose_spec.choose :=
          ⟨hv.choose, hv.choose_spec.choose, rfl⟩
        simp only [hu', ↓reduceDIte, Option.some.injEq]
        exact (hLu hu'.choose_spec.choose_spec).trans hv.choose_spec.choose_spec
      · have hu : ¬ ∃ (a : ι) (i : Fin (ℓ a + 1)), (P a).lefts i = u := by
          rintro ⟨a, i, rfl⟩
          refine Fin.cases (fun h0 ↦ ?_) (fun k hk ↦ ?_) i ((M.partnerL_eq_some_iff _ _).mpr hm)
          · rw [(P a).start_free] at h0; cases h0
          · rw [(P a).partnerL_lefts_succ k] at hk; injection hk with hk'
            exact hv ⟨a, k.castSucc, hk'⟩
        simp only [hu, ↓reduceDIte]; exact (M.partnerL_eq_some_iff u v).mpr hm
  · split_ifs at huv with hu
    · injection huv with hv; subst hv
      exact Eq.mp (congrArg (fun x ↦ E x _) hu.choose_spec.choose_spec)
        ((P hu.choose).step_edge hu.choose_spec.choose)
    · exact M.adj_of_partnerL u v huv

/-- Left-vertex matchedness in `M.augmentIndexed P hDisj`. -/
@[simp]
theorem Matching.augmentIndexed_isMatchedL {ι : Type*} {ℓ : ι → ℕ}
    (M : Matching E) (P : ∀ a : ι, AugPath E M (ℓ a))
    (hDisj : Pairwise fun a b ↦ (P a).Disjoint (P b)) (u : L) :
    (M.augmentIndexed P hDisj).IsMatchedL u ↔ M.IsMatchedL u ∨ ∃ a : ι, (P a).lefts 0 = u := by
  unfold Matching.IsMatchedL Matching.augmentIndexed; dsimp only
  split_ifs with hu
  · simp only [Option.some.injEq, exists_eq', true_iff]
    rcases hu with ⟨a, i, rfl⟩
    exact Fin.cases (Or.inr ⟨a, rfl⟩)
      (fun k ↦ Or.inl ⟨(P a).rights k.castSucc, (P a).partnerL_lefts_succ k⟩) i
  · exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨a, ha⟩ ↦ False.elim (hu ⟨a, 0, ha⟩)⟩

/-- Right-vertex matchedness in `M.augmentIndexed P hDisj`. -/
@[simp]
theorem Matching.augmentIndexed_isMatchedR {ι : Type*} {ℓ : ι → ℕ}
    (M : Matching E) (P : ∀ a : ι, AugPath E M (ℓ a))
    (hDisj : Pairwise fun a b ↦ (P a).Disjoint (P b)) (v : R) :
    (M.augmentIndexed P hDisj).IsMatchedR v ↔
      M.IsMatchedR v ∨ ∃ a : ι, (P a).rights (Fin.last (ℓ a)) = v := by
  unfold Matching.IsMatchedR Matching.augmentIndexed; dsimp only
  split_ifs with hv
  · simp only [Option.some.injEq, exists_eq', true_iff]
    rcases hv with ⟨a, j, rfl⟩
    exact j.lastCases (Or.inr ⟨a, rfl⟩) fun k ↦ Or.inl ⟨(P a).lefts k.succ, (P a).step_matched k⟩
  · exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨a, ha⟩ ↦ False.elim (hv ⟨a, Fin.last (ℓ a), ha⟩)⟩

/-- Cardinality of `M.augmentIndexed P hDisj` equals `M.card + Fintype.card ι`. -/
@[simp]
theorem Matching.augmentIndexed_card [Fintype L] {ι : Type*} [Fintype ι]
    {ℓ : ι → ℕ} (M : Matching E) (P : ∀ a : ι, AugPath E M (ℓ a))
    (hDisj : Pairwise fun a b ↦ (P a).Disjoint (P b)) :
    (M.augmentIndexed P hDisj).card = M.card + Fintype.card ι := by
  classical
  let sM := Finset.univ.filter fun u : L ↦ (M.partnerL u).isSome
  let sS := Finset.univ.image fun a : ι ↦ (P a).lefts 0
  have heq : (Finset.univ.filter fun u : L ↦ ((M.augmentIndexed P hDisj).partnerL u).isSome) =
      sM ∪ sS := by ext u; simp [sM, sS, ← Matching.isMatchedL_iff_isSome]
  have hdisj_set : Disjoint sM sS := Finset.disjoint_left.mpr fun u huM huS ↦ by
    rcases Finset.mem_image.mp huS with ⟨a, _, rfl⟩; simp [sM, (P a).start_free] at huM
  have hinj : Function.Injective fun a : ι ↦ (P a).lefts 0 := fun a₁ a₂ h ↦ by
    by_contra hne; exact ((AugPath.disjoint_iff _ _).mp (hDisj hne)).1 0 0 h
  rw [Matching.card, heq, Finset.card_union_of_disjoint hdisj_set,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Matching.card]

/-- Simultaneous augmentation of `M` along a finite pairwise-disjoint set
`S : Finset (AugPath E M ℓ)`. -/
noncomputable def Matching.augmentMany {ℓ : ℕ} (M : Matching E) (S : Finset (AugPath E M ℓ))
    (hDisj : (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint) : Matching E :=
  M.augmentIndexed (fun P : S ↦ P.1)
    (show Pairwise fun P Q : S ↦ P.1.Disjoint Q.1 from
      fun P Q hPQ ↦ hDisj P.2 Q.2 (Subtype.coe_ne_coe.mpr hPQ))

@[simp]
theorem Matching.augmentMany_card [Fintype L] {ℓ : ℕ} (M : Matching E)
    (S : Finset (AugPath E M ℓ)) (hDisj : (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint) :
    (M.augmentMany S hDisj).card = M.card + S.card := by
  rw [Matching.augmentMany, Matching.augmentIndexed_card, Fintype.card_coe]

@[simp]
theorem Matching.augmentMany_isMatchedL {ℓ : ℕ} (M : Matching E)
    (S : Finset (AugPath E M ℓ)) (hDisj : (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint)
    (u : L) : (M.augmentMany S hDisj).IsMatchedL u ↔ M.IsMatchedL u ∨ ∃ P ∈ S, P.lefts 0 = u := by
  rw [Matching.augmentMany, Matching.augmentIndexed_isMatchedL]
  exact or_congr_right ⟨fun ⟨⟨P, hP⟩, h⟩ ↦ ⟨P, hP, h⟩, fun ⟨P, hP, h⟩ ↦ ⟨⟨P, hP⟩, h⟩⟩

@[simp]
theorem Matching.augmentMany_isMatchedR {ℓ : ℕ} (M : Matching E)
    (S : Finset (AugPath E M ℓ)) (hDisj : (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint)
    (v : R) : (M.augmentMany S hDisj).IsMatchedR v ↔
      M.IsMatchedR v ∨ ∃ P ∈ S, P.rights (Fin.last ℓ) = v := by
  rw [Matching.augmentMany, Matching.augmentIndexed_isMatchedR]
  exact or_congr_right ⟨fun ⟨⟨P, hP⟩, h⟩ ↦ ⟨P, hP, h⟩, fun ⟨P, hP, h⟩ ↦ ⟨⟨P, hP⟩, h⟩⟩

/-- Pointwise left-partner characterization of `Matching.augmentMany`. -/
theorem Matching.augmentMany_partnerL_eq_some_iff {ℓ : ℕ} (M : Matching E)
    (S : Finset (AugPath E M ℓ)) (hDisj : (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint)
    (x : L) (y : R) :
    (M.augmentMany S hDisj).partnerL x = some y ↔
      (∃ P ∈ S, ∃ i : Fin (ℓ + 1), P.lefts i = x ∧ P.rights i = y) ∨
        (M.partnerL x = some y ∧ ∀ P ∈ S, ∀ i : Fin (ℓ + 1), P.lefts i ≠ x) := by
  unfold Matching.augmentMany Matching.augmentIndexed; dsimp only
  split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun hy ↦ Or.inl ⟨h.choose.1, h.choose.2, h.choose_spec.choose,
      h.choose_spec.choose_spec, hy⟩, ?_⟩
    rintro (⟨Q, hQ, j, hQj, rfl⟩ | ⟨_, hno⟩)
    · by_cases hPQ : h.choose.1 = Q
      · have hi : h.choose_spec.choose = j := (h.choose.1).injective_lefts
          (h.choose_spec.choose_spec.trans (hPQ ▸ hQj).symm)
        rw [hi]; cases hPQ; rfl
      · exact False.elim (((AugPath.disjoint_iff _ _).1 (hDisj h.choose.2 hQ hPQ)).1 _ _
          (h.choose_spec.choose_spec.trans hQj.symm))
    · exact False.elim (hno h.choose.1 h.choose.2 h.choose_spec.choose h.choose_spec.choose_spec)
  · simp only [Subtype.exists, not_exists] at h
    exact ⟨fun hm ↦ Or.inr ⟨hm, fun P hP i hi ↦ h P hP i hi⟩,
      fun ho ↦ ho.elim (fun ⟨P, hP, i, hPi, _⟩ ↦ False.elim (h P hP i hPi)) And.left⟩

/-- Pointwise right-partner characterization of `Matching.augmentMany`. -/
theorem Matching.augmentMany_partnerR_eq_some_iff {ℓ : ℕ} (M : Matching E)
    (S : Finset (AugPath E M ℓ)) (hDisj : (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint)
    (y : R) (x : L) :
    (M.augmentMany S hDisj).partnerR y = some x ↔
      (∃ P ∈ S, ∃ j : Fin (ℓ + 1), P.rights j = y ∧ P.lefts j = x) ∨
        (M.partnerR y = some x ∧ ∀ P ∈ S, ∀ j : Fin (ℓ + 1), P.rights j ≠ y) := by
  unfold Matching.augmentMany Matching.augmentIndexed; dsimp only
  split_ifs with h
  · simp only [Option.some.injEq]
    refine ⟨fun hx ↦ Or.inl ⟨h.choose.1, h.choose.2, h.choose_spec.choose,
      h.choose_spec.choose_spec, hx⟩, ?_⟩
    rintro (⟨Q, hQ, k, hQk, rfl⟩ | ⟨_, hno⟩)
    · by_cases hPQ : h.choose.1 = Q
      · have hj : h.choose_spec.choose = k := (h.choose.1).injective_rights
          (h.choose_spec.choose_spec.trans (hPQ ▸ hQk).symm)
        rw [hj]; cases hPQ; rfl
      · exact False.elim (((AugPath.disjoint_iff _ _).1 (hDisj h.choose.2 hQ hPQ)).2 _ _
          (h.choose_spec.choose_spec.trans hQk.symm))
    · exact False.elim (hno h.choose.1 h.choose.2 h.choose_spec.choose h.choose_spec.choose_spec)
  · simp only [Subtype.exists, not_exists] at h
    exact ⟨fun hm ↦ Or.inr ⟨hm, fun P hP j hj ↦ h P hP j hj⟩,
      fun ho ↦ ho.elim (fun ⟨P, hP, j, hPj, _⟩ ↦ False.elim (h P hP j hPj)) And.left⟩

/-- Simultaneous augmentation of `M` along a finite pairwise-disjoint set
`S : Finset (Σ ℓ, AugPath E M ℓ)` of mixed-length augmenting paths. -/
noncomputable def Matching.augmentManySigma (M : Matching E) (S : Finset (Σ ℓ, AugPath E M ℓ))
    (hDisj : (S : Set (Σ ℓ, AugPath E M ℓ)).Pairwise fun p q ↦ p.2.Disjoint q.2) : Matching E :=
  M.augmentIndexed (ℓ := fun p : S ↦ p.1.1) (fun p : S ↦ p.1.2)
    (show Pairwise fun p q : S ↦ p.1.2.Disjoint q.1.2 from
      fun p q hpq ↦ hDisj p.2 q.2 (Subtype.coe_ne_coe.mpr hpq))

@[simp]
theorem Matching.augmentManySigma_card [Fintype L] (M : Matching E)
    (S : Finset (Σ ℓ, AugPath E M ℓ))
    (hDisj : (S : Set (Σ ℓ, AugPath E M ℓ)).Pairwise fun p q ↦ p.2.Disjoint q.2) :
    (M.augmentManySigma S hDisj).card = M.card + S.card := by
  rw [Matching.augmentManySigma, Matching.augmentIndexed_card, Fintype.card_coe]

@[simp]
theorem Matching.augmentManySigma_isMatchedL (M : Matching E)
    (S : Finset (Σ ℓ, AugPath E M ℓ))
    (hDisj : (S : Set (Σ ℓ, AugPath E M ℓ)).Pairwise fun p q ↦ p.2.Disjoint q.2) (u : L) :
    (M.augmentManySigma S hDisj).IsMatchedL u ↔ M.IsMatchedL u ∨ ∃ p ∈ S, p.2.lefts 0 = u := by
  rw [Matching.augmentManySigma, Matching.augmentIndexed_isMatchedL]
  exact or_congr_right ⟨fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨⟨p, hp⟩, h⟩⟩

end AugmentingPath

/-! ### Knockout disjoint-union survival and bijective assignment completion -/

section KnockoutAndCompletion

variable {L R : Type*}

/-- Every maximum matching attaining `maxMatchingCard E` is inclusion-maximal in `E`. -/
theorem Matching.isMaximal_of_card_eq_maxMatchingCard [Fintype L] {E : L → R → Prop}
    {M : Matching E} (hM : M.card = maxMatchingCard E) : M.IsMaximal := by
  intro u v huv; by_contra hfree; push Not at hfree
  let P : AugPath E M 0 :=
    ⟨fun _ ↦ u, fun _ ↦ v, fun _ _ _ ↦ Fin.ext (by omega), fun _ _ _ ↦ Fin.ext (by omega),
     (M.not_isMatchedL_iff u).mp hfree.1, (M.not_isMatchedR_iff v).mp hfree.2,
     fun _ ↦ huv, fun i ↦ Fin.elim0 i⟩
  have hle := card_le_maxMatchingCard (M.augmentMany {P} (by simp))
  rw [M.augmentMany_card, Finset.card_singleton, hM] at hle; omega

/-- Submatching retaining matched pairs `(u, v)` of `M` satisfying `P u v`. -/
noncomputable def Matching.filterEdges {E₁ E₂ : L → R → Prop} (M : Matching E₁)
    (P : L → R → Prop) (hE : ∀ u v, M.partnerL u = some v → P u v → E₂ u v) : Matching E₂ := by
  classical
  refine
    { partnerL := fun u ↦ (M.partnerL u).bind fun v ↦ if P u v then some v else none
      partnerR := fun v ↦ (M.partnerR v).bind fun u ↦ if P u v then some u else none
      partnerL_eq_some_iff := fun u v ↦ ?_
      adj_of_partnerL := fun u v huv ↦ ?_ }
  · simp only [Option.bind_eq_some_iff]
    constructor <;> rintro ⟨w, hw, hite⟩ <;> split_ifs at hite with hc <;>
      injection hite with hw' <;> subst hw'
    · exact ⟨u, (M.partnerL_eq_some_iff u w).mp hw, by simp [hc]⟩
    · exact ⟨v, (M.partnerL_eq_some_iff w v).mpr hw, by simp [hc]⟩
  · rcases Option.bind_eq_some_iff.mp huv with ⟨w, hw, hite⟩
    split_ifs at hite with hc; injection hite with hw'; subst hw'; exact hE u w hw hc

@[simp]
lemma Matching.filterEdges_partnerL_eq_some {E₁ E₂ : L → R → Prop} (M : Matching E₁)
    (P : L → R → Prop) (hE : ∀ u v, M.partnerL u = some v → P u v → E₂ u v) (u : L) (v : R) :
    (M.filterEdges P hE).partnerL u = some v ↔ M.partnerL u = some v ∧ P u v := by
  classical
  simp only [filterEdges, Option.bind_eq_some_iff]
  refine ⟨fun ⟨w, hw, hite⟩ ↦ ?_, fun ⟨huv, hP⟩ ↦ ⟨v, huv, by simp [hP]⟩⟩
  split_ifs at hite with hc; injection hite with h; subst h; exact ⟨hw, hc⟩

private lemma exists_knockout_decomp [Fintype L] {E₁ E₂ : L → R → Prop} (M₁ : Matching E₁)
    (M₁₂ : Matching (fun u v ↦ E₁ u v ∨ E₂ u v)) :
    ∃ (M₂' : Matching E₂) (rem₁ : Matching E₁),
      M₁.VertexDisjoint M₂' ∧ M₁.VertexDisjoint rem₁ ∧
      (∀ u v, rem₁.partnerL u = some v → ¬ M₁.IsMatchedL u ∧ ¬ M₁.IsMatchedR v ∧ E₁ u v) ∧
      M₁₂.card ≤ 2 * M₁.card + rem₁.card + M₂'.card := by
  classical
  let M₂' : Matching E₂ := M₁₂.filterEdges
    (fun u v ↦ ¬ M₁.IsMatchedL u ∧ ¬ M₁.IsMatchedR v ∧ E₂ u v) fun _ _ _ h ↦ h.2.2
  let rem₁ : Matching E₁ := M₁₂.filterEdges
    (fun u v ↦ ¬ M₁.IsMatchedL u ∧ ¬ M₁.IsMatchedR v ∧ ¬ E₂ u v)
    fun u v huv h ↦ (M₁₂.adj_of_partnerL u v huv).resolve_right h.2.2
  have hdisj₂ : M₁.VertexDisjoint M₂' :=
    ⟨fun u ⟨hu₁, v, hv⟩ ↦ ((M₁₂.filterEdges_partnerL_eq_some _ _ u v).mp hv).2.1 hu₁,
     fun v ⟨hv₁, u, hu⟩ ↦ ((M₁₂.filterEdges_partnerL_eq_some _ _ u v).mp
       ((M₂'.partnerL_eq_some_iff u v).mpr hu)).2.2.1 hv₁⟩
  have hdisj₁ : M₁.VertexDisjoint rem₁ :=
    ⟨fun u ⟨hu₁, v, hv⟩ ↦ ((M₁₂.filterEdges_partnerL_eq_some _ _ u v).mp hv).2.1 hu₁,
     fun v ⟨hv₁, u, hu⟩ ↦ ((M₁₂.filterEdges_partnerL_eq_some _ _ u v).mp
       ((rem₁.partnerL_eq_some_iff u v).mpr hu)).2.2.1 hv₁⟩
  refine ⟨M₂', rem₁, hdisj₂, hdisj₁, fun u v h ↦ ?_, ?_⟩
  · obtain ⟨huv, huL, hvR, hn₂⟩ := (M₁₂.filterEdges_partnerL_eq_some _ _ u v).mp h
    exact ⟨huL, hvR, (M₁₂.adj_of_partnerL u v huv).resolve_right hn₂⟩
  · let sL := Finset.univ.filter fun u : L ↦ (M₁.partnerL u).isSome
    let sR := Finset.univ.filter fun u : L ↦ ∃ v, M₁₂.partnerL u = some v ∧ M₁.IsMatchedR v
    let s₁ := Finset.univ.filter fun u : L ↦ (rem₁.partnerL u).isSome
    let s₂ := Finset.univ.filter fun u : L ↦ (M₂'.partnerL u).isSome
    have hsub : (Finset.univ.filter fun u : L ↦ (M₁₂.partnerL u).isSome) ⊆ sL ∪ sR ∪ s₁ ∪ s₂ := by
      intro u hu
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu).2 with ⟨v, huv⟩
      simp only [sL, sR, s₁, s₂, M₂', rem₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Option.isSome_iff_exists, M₁₂.filterEdges_partnerL_eq_some]
      by_cases huL : M₁.IsMatchedL u
      · exact Or.inl (Or.inl (Or.inl huL))
      · by_cases hvR : M₁.IsMatchedR v
        · exact Or.inl (Or.inl (Or.inr ⟨v, huv, hvR⟩))
        · exact if hE₂ : E₂ u v then Or.inr ⟨v, huv, huL, hvR, hE₂⟩
            else Or.inl (Or.inr ⟨v, huv, huL, hvR, hE₂⟩)
    have hsR : sR.card ≤ sL.card := Finset.card_le_card_of_injOn
      (fun u ↦ ((M₁₂.partnerL u).bind M₁.partnerR).getD u)
      (fun u hu ↦ by
        rcases (Finset.mem_filter.mp hu).2 with ⟨v, huv, x, hvx⟩
        simp [sL, huv, hvx, (M₁.partnerL_eq_some_iff x v).mpr hvx])
      (fun u₁ hu₁ u₂ hu₂ heq ↦ by
        rcases (Finset.mem_filter.mp hu₁).2 with ⟨v₁, hn₁, x₁, hm₁⟩
        rcases (Finset.mem_filter.mp hu₂).2 with ⟨v₂, hn₂, x₂, hm₂⟩
        simp only [hn₁, Option.bind_some, hm₁, Option.getD_some, hn₂, hm₂] at heq
        subst heq; exact M₁₂.partnerL_injOn_some (M₁.partnerR_injOn_some hm₁ hm₂ ▸ hn₁) hn₂)
    have hcu : M₁₂.card ≤ sL.card + sR.card + s₁.card + s₂.card :=
      calc M₁₂.card ≤ (sL ∪ sR ∪ s₁ ∪ s₂).card := Finset.card_le_card hsub
        _ ≤ (sL ∪ sR ∪ s₁).card + s₂.card := Finset.card_union_le _ _
        _ ≤ (sL ∪ sR).card + s₁.card + s₂.card := by gcongr; exact Finset.card_union_le _ _
        _ ≤ sL.card + sR.card + s₁.card + s₂.card := by gcongr; exact Finset.card_union_le _ _
    change M₁₂.card ≤ 2 * sL.card + s₁.card + s₂.card; omega

/-- Unrestricted union knockout bound: for any `M₁ : Matching E₁` and `M₁₂` on `E₁ ⊔ E₂`, there
exists `M₂' : Matching E₂` vertex-disjoint from `M₁` with
`M₁₂.card ≤ M₁.card + maxMatchingCard E₁ + M₂'.card`. -/
theorem Matching.exists_vertexDisjoint_card_le_add_maxMatchingCard [Fintype L]
    {E₁ E₂ : L → R → Prop} (M₁ : Matching E₁) (M₁₂ : Matching (fun u v ↦ E₁ u v ∨ E₂ u v)) :
    ∃ M₂' : Matching E₂, M₁.VertexDisjoint M₂' ∧
      M₁₂.card ≤ M₁.card + maxMatchingCard E₁ + M₂'.card := by
  obtain ⟨M₂', rem₁, hdisj₂, hdisj₁, _, hle⟩ := exists_knockout_decomp M₁ M₁₂
  let U₁ : Matching E₁ := (M₁.disjointUnion rem₁ hdisj₁).mono fun _ _ h ↦ h.elim id id
  have hcomb : M₁.card + rem₁.card ≤ maxMatchingCard E₁ := by
    simpa [U₁, Matching.disjointUnion_card] using card_le_maxMatchingCard U₁
  exact ⟨M₂', hdisj₂, by omega⟩

/-- Knockout disjoint-union survival theorem under inclusion-maximality of `M₁`. -/
theorem Matching.exists_vertexDisjoint_card_le_of_isMaximal [Fintype L]
    {E₁ E₂ : L → R → Prop} {M₁ : Matching E₁} (hM₁ : M₁.IsMaximal)
    (M₁₂ : Matching (fun u v ↦ E₁ u v ∨ E₂ u v)) :
    ∃ M₂' : Matching E₂, M₁.VertexDisjoint M₂' ∧ M₁₂.card ≤ 2 * M₁.card + M₂'.card := by
  obtain ⟨M₂', rem₁, hdisj₂, _, hrem, hle⟩ := exists_knockout_decomp M₁ M₁₂
  have hzero : rem₁ = Matching.empty E₁ := Matching.ext_partnerL fun u ↦ by
    cases hL : rem₁.partnerL u with
    | none => rfl
    | some v =>
      exact False.elim ((hM₁ u v (hrem u v hL).2.2).elim (hrem u v hL).1 (hrem u v hL).2.1)
  rw [hzero, Matching.empty_card] at hle; exact ⟨M₂', hdisj₂, by omega⟩

/-- Knockout disjoint-union survival theorem for a maximum matching `M₁` of `E₁`. -/
theorem Matching.exists_vertexDisjoint_card_le_of_card_eq_maxMatchingCard [Fintype L]
    {E₁ E₂ : L → R → Prop} {M₁ : Matching E₁} (hM₁ : M₁.card = maxMatchingCard E₁)
    (M₁₂ : Matching (fun u v ↦ E₁ u v ∨ E₂ u v)) :
    ∃ M₂' : Matching E₂, M₁.VertexDisjoint M₂' ∧ M₁₂.card ≤ 2 * M₁.card + M₂'.card :=
  M₁.exists_vertexDisjoint_card_le_of_isMaximal (M₁.isMaximal_of_card_eq_maxMatchingCard hM₁) M₁₂

/-- Integer-difference formulation of the knockout survival bound for a maximum matching `M₁`. -/
theorem Matching.exists_vertexDisjoint_sub_le_of_card_eq_maxMatchingCard [Fintype L]
    {E₁ E₂ : L → R → Prop} {M₁ : Matching E₁} (hM₁ : M₁.card = maxMatchingCard E₁)
    (M₁₂ : Matching (fun u v ↦ E₁ u v ∨ E₂ u v)) :
    ∃ M₂' : Matching E₂, M₁.VertexDisjoint M₂' ∧
      (M₁₂.card : ℤ) - 2 * (M₁.card : ℤ) ≤ (M₂'.card : ℤ) := by
  obtain ⟨M₂', hdisj, hle⟩ := M₁.exists_vertexDisjoint_card_le_of_card_eq_maxMatchingCard hM₁ M₁₂
  exact ⟨M₂', hdisj, by omega⟩

/-- Direct knockout bound when `M₂ : Matching E₂` is already supported on `E₂`. -/
theorem Matching.exists_vertexDisjoint_card_le_right [Fintype L]
    {E₁ E₂ : L → R → Prop} (M₁ : Matching E₁) (M₂ : Matching E₂) :
    ∃ M₂' : Matching E₂, M₁.VertexDisjoint M₂' ∧ M₂.card ≤ 2 * M₁.card + M₂'.card := by
  let M₁' : Matching (fun u v ↦ M₁.partnerL u = some v) :=
    ⟨M₁.partnerL, M₁.partnerR, M₁.partnerL_eq_some_iff, fun _ _ h ↦ h⟩
  exact M₁'.exists_vertexDisjoint_card_le_of_isMaximal (fun _ v huv ↦ Or.inl ⟨v, huv⟩)
    (M₂.mono fun _ _ h ↦ Or.inr h)

/-- Every partial matching `M : Matching E` between finite types of equal cardinality extends to a
bijection `σ : L ≃ R` agreeing with `M` on all matched pairs. -/
theorem Matching.exists_equiv_extending [Fintype L] [Fintype R] {E : L → R → Prop}
    (M : Matching E) (hcard : Fintype.card L = Fintype.card R) :
    ∃ σ : L ≃ R, ∀ u v, M.partnerL u = some v → σ u = v := by
  classical
  have hfree : Fintype.card {u : L // ¬ M.IsMatchedL u} =
      Fintype.card {v : R // ¬ M.IsMatchedR v} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard,
      Fintype.card_congr M.matchedEquiv]
  let σ : L ≃ R := (Equiv.sumCompl M.IsMatchedL).symm.trans
    ((Equiv.sumCongr M.matchedEquiv (Fintype.equivOfCardEq hfree)).trans
      (Equiv.sumCompl M.IsMatchedR))
  refine ⟨σ, fun u v huv ↦ ?_⟩
  have hu : M.IsMatchedL u := ⟨v, huv⟩
  simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hu, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.sumCompl_apply_inl, Matching.matchedEquiv]
  exact Option.some.inj ((Option.some_get _).trans huv)

/-- Two-level upper bound on `minAssignmentCost w` induced by `M : Matching E`. -/
theorem Matching.minAssignmentCost_le_of_matching [Fintype L] {E : L → L → Prop}
    (M : Matching E) {w : L → L → ℝ} {a b : ℝ}
    (ha : ∀ u v, E u v → w u v ≤ a) (hb : ∀ u v, w u v ≤ b) :
    minAssignmentCost w ≤ a * (M.card : ℝ) + b * ((Fintype.card L : ℝ) - (M.card : ℝ)) := by
  obtain ⟨σ, hσ⟩ := M.exists_equiv_extending rfl
  let s := Finset.univ.filter fun x : L ↦ (M.partnerL x).isSome
  let s' := Finset.univ.filter fun x : L ↦ ¬ (M.partnerL x).isSome
  have hcomp : s'.card = Fintype.card L - M.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
      (fun x : L ↦ (M.partnerL x).isSome = true)
    rw [Finset.card_univ] at hadd; change M.card + s'.card = Fintype.card L at hadd; omega
  calc minAssignmentCost w ≤ matchingCost w σ := minAssignmentCost_le_matchingCost _ _
    _ = (∑ u ∈ s, w u (σ u)) + ∑ u ∈ s', w u (σ u) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
    _ ≤ (∑ _u ∈ s, a) + ∑ _u ∈ s', b := by
        gcongr with u hu u _
        · rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hu).2 with ⟨v, huv⟩
          rw [hσ u v huv]; exact ha u v (M.adj_of_partnerL u v huv)
        · exact hb u (σ u)
    _ = a * (M.card : ℝ) + b * ((Fintype.card L : ℝ) - (M.card : ℝ)) := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          show s.card = M.card from rfl, hcomp, Nat.cast_sub M.card_le_card_left]; ring

/-- Two-level upper bound on `minAssignmentCost w` via `maxMatchingCard E`. -/
theorem minAssignmentCost_le_of_maxMatchingCard [Fintype L] (E : L → L → Prop)
    {w : L → L → ℝ} {a b : ℝ} (ha : ∀ u v, E u v → w u v ≤ a) (hb : ∀ u v, w u v ≤ b) :
    minAssignmentCost w ≤
      a * (maxMatchingCard E : ℝ) + b * ((Fintype.card L : ℝ) - (maxMatchingCard E : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_card_eq_maxMatchingCard E
  simpa [hM] using M.minAssignmentCost_le_of_matching ha hb

/-- Monotone lower-estimate bound on `minAssignmentCost w` when `a ≤ b` and `m ≤ M.card`. -/
theorem Matching.minAssignmentCost_le_of_le_card [Fintype L] {E : L → L → Prop}
    (M : Matching E) {w : L → L → ℝ} {a b m : ℝ}
    (ha : ∀ u v, E u v → w u v ≤ a) (hb : ∀ u v, w u v ≤ b) (hab : a ≤ b) (hm : m ≤ (M.card : ℝ)) :
    minAssignmentCost w ≤ a * m + b * ((Fintype.card L : ℝ) - m) := by
  have h1 := M.minAssignmentCost_le_of_matching ha hb
  have h2 : 0 ≤ (b - a) * ((M.card : ℝ) - m) := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hm)
  linarith

end KnockoutAndCompletion

/-! ### Quantitative Berge short-augmenting-path theorem -/

section QuantitativeBerge

variable {L R : Type*}

/-- Maximum cardinality of a pairwise vertex-disjoint family in `AugPath E M ℓ`. -/
noncomputable def maxDisjointAugPathsAt (E : L → R → Prop) (M : Matching E) (ℓ : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (AugPath E M ℓ),
    (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint ∧ S.card = n}

/-- Maximum cardinality of a pairwise vertex-disjoint family of short augmenting paths of index
`ℓ < k` (edge length at most `2 * k - 1`) for `M : Matching E`. -/
noncomputable def maxDisjointShortAugPaths (E : L → R → Prop) (M : Matching E) (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset (Σ ℓ, AugPath E M ℓ), (∀ p ∈ S, p.1 < k) ∧
    (S : Set (Σ ℓ, AugPath E M ℓ)).Pairwise (fun p q ↦ p.2.Disjoint q.2) ∧ S.card = n}

private lemma disjointAugAt_bddAbove [Finite L] {E : L → R → Prop} {M : Matching E} {ℓ : ℕ} :
    BddAbove {n : ℕ | ∃ S : Finset (AugPath E M ℓ),
      (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint ∧ S.card = n} := by
  let _ := Fintype.ofFinite L; refine ⟨Fintype.card L, ?_⟩
  rintro _ ⟨S, hD, rfl⟩
  have hle := (M.augmentMany S hD).card_le_card_left; rw [M.augmentMany_card] at hle; omega

private lemma disjointShortAug_bddAbove [Finite L] {E : L → R → Prop} {M : Matching E} {k : ℕ} :
    BddAbove {n : ℕ | ∃ S : Finset (Σ ℓ, AugPath E M ℓ), (∀ p ∈ S, p.1 < k) ∧
      (S : Set (Σ ℓ, AugPath E M ℓ)).Pairwise (fun p q ↦ p.2.Disjoint q.2) ∧ S.card = n} := by
  let _ := Fintype.ofFinite L; refine ⟨Fintype.card L, ?_⟩
  rintro _ ⟨S, _, hD, rfl⟩
  have hle := (M.augmentManySigma S hD).card_le_card_left
  rw [M.augmentManySigma_card] at hle; omega

/-- Upper bound by `maxDisjointAugPathsAt E M ℓ` for any pairwise-disjoint `S`. -/
theorem card_le_maxDisjointAugPathsAt [Finite L] {E : L → R → Prop}
    {M : Matching E} {ℓ : ℕ} (S : Finset (AugPath E M ℓ))
    (hDisj : (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint) :
    S.card ≤ maxDisjointAugPathsAt E M ℓ := le_csSup disjointAugAt_bddAbove ⟨S, hDisj, rfl⟩

/-- Upper bound by `maxDisjointShortAugPaths E M k` for any pairwise-disjoint short family `S`. -/
theorem card_le_maxDisjointShortAugPaths [Finite L] {E : L → R → Prop}
    {M : Matching E} {k : ℕ} (S : Finset (Σ ℓ, AugPath E M ℓ)) (hk : ∀ p ∈ S, p.1 < k)
    (hDisj : (S : Set (Σ ℓ, AugPath E M ℓ)).Pairwise fun p q ↦ p.2.Disjoint q.2) :
    S.card ≤ maxDisjointShortAugPaths E M k :=
  le_csSup disjointShortAug_bddAbove ⟨S, hk, hDisj, rfl⟩

/-- Attainment of `maxDisjointAugPathsAt E M ℓ`. -/
theorem exists_card_eq_maxDisjointAugPathsAt [Finite L]
    (E : L → R → Prop) (M : Matching E) (ℓ : ℕ) :
    ∃ S : Finset (AugPath E M ℓ), (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint ∧
      S.card = maxDisjointAugPathsAt E M ℓ := by
  have hne : {n : ℕ | ∃ S : Finset (AugPath E M ℓ),
      (S : Set (AugPath E M ℓ)).Pairwise AugPath.Disjoint ∧ S.card = n}.Nonempty :=
    ⟨0, ∅, by simp⟩
  exact Nat.sSup_mem hne disjointAugAt_bddAbove

/-- Attainment of `maxDisjointShortAugPaths E M k`. -/
theorem exists_card_eq_maxDisjointShortAugPaths [Finite L]
    (E : L → R → Prop) (M : Matching E) (k : ℕ) :
    ∃ S : Finset (Σ ℓ, AugPath E M ℓ), (∀ p ∈ S, p.1 < k) ∧
      (S : Set (Σ ℓ, AugPath E M ℓ)).Pairwise (fun p q ↦ p.2.Disjoint q.2) ∧
      S.card = maxDisjointShortAugPaths E M k := by
  have hne : {n : ℕ | ∃ S : Finset (Σ ℓ, AugPath E M ℓ), (∀ p ∈ S, p.1 < k) ∧
      (S : Set (Σ ℓ, AugPath E M ℓ)).Pairwise (fun p q ↦ p.2.Disjoint q.2) ∧
      S.card = n}.Nonempty :=
    ⟨0, ∅, by simp⟩
  exact Nat.sSup_mem hne disjointShortAug_bddAbove

@[simp]
lemma maxDisjointShortAugPaths_zero [Finite L]
    (E : L → R → Prop) (M : Matching E) : maxDisjointShortAugPaths E M 0 = 0 := by
  obtain ⟨S, hk, _, hS⟩ := exists_card_eq_maxDisjointShortAugPaths E M 0
  have hemp : S = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ Nat.not_lt_zero p.1 (hk p hp)
  rw [← hS, hemp, Finset.card_empty]

/-- Augmenting along an optimal short-path packing yields
`M.card + maxDisjointShortAugPaths E M k ≤ maxMatchingCard E`. -/
theorem card_add_maxDisjointShortAugPaths_le_maxMatchingCard [Fintype L]
    (E : L → R → Prop) (M : Matching E) (k : ℕ) :
    M.card + maxDisjointShortAugPaths E M k ≤ maxMatchingCard E := by
  obtain ⟨S, _, hDisj, hS⟩ := exists_card_eq_maxDisjointShortAugPaths E M k
  have hle := card_le_maxMatchingCard (M.augmentManySigma S hDisj)
  rwa [M.augmentManySigma_card, hS] at hle

/-- Inclusion bound `maxDisjointAugPathsAt E M ℓ ≤ maxDisjointShortAugPaths E M k` for `ℓ < k`. -/
theorem maxDisjointAugPathsAt_le_maxDisjointShortAugPaths [Finite L]
    {E : L → R → Prop} {M : Matching E} {ℓ k : ℕ} (hℓ : ℓ < k) :
    maxDisjointAugPathsAt E M ℓ ≤ maxDisjointShortAugPaths E M k := by
  classical
  obtain ⟨S, hDisj, hS⟩ := exists_card_eq_maxDisjointAugPathsAt E M ℓ
  have hinj : Function.Injective (fun P : AugPath E M ℓ ↦ (⟨ℓ, P⟩ : Σ m, AugPath E M m)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  rw [← hS, ← Finset.card_image_of_injective S hinj]
  refine card_le_maxDisjointShortAugPaths (S.image fun P ↦ ⟨ℓ, P⟩) ?_ ?_
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩; exact hℓ
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨P, hP, rfl⟩; rcases Finset.mem_image.mp hq with ⟨Q, hQ, rfl⟩
    exact hDisj hP hQ fun h ↦ hpq (congrArg _ h)

/-- Subadditivity of `maxDisjointShortAugPaths` across indices `0, ..., k - 1`. -/
theorem maxDisjointShortAugPaths_le_sum [Finite L]
    (E : L → R → Prop) (M : Matching E) (k : ℕ) :
    maxDisjointShortAugPaths E M k ≤ ∑ ℓ ∈ Finset.range k, maxDisjointAugPathsAt E M ℓ := by
  classical
  obtain ⟨S, hk, hDisj, hS⟩ := exists_card_eq_maxDisjointShortAugPaths E M k
  rw [← hS, Finset.card_eq_sum_card_fiberwise
    (f := fun p : Σ m, AugPath E M m ↦ p.1) (t := Finset.range k)
    (fun p hp ↦ Finset.mem_range.mpr (hk p hp))]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  let fib := S.filter fun p ↦ p.1 = ℓ
  let castP : ∀ p ∈ fib, AugPath E M ℓ := fun p hp ↦ (Finset.mem_filter.mp hp).2 ▸ p.2
  have hinj : Function.Injective fun p : {p // p ∈ fib} ↦ castP p.1 p.2 := by
    rintro ⟨⟨m₁, P₁⟩, h₁⟩ ⟨⟨m₂, P₂⟩, h₂⟩ heq
    have hm₁ : m₁ = ℓ := (Finset.mem_filter.mp h₁).2
    have hm₂ : m₂ = ℓ := (Finset.mem_filter.mp h₂).2
    subst hm₁; subst hm₂; dsimp [castP] at heq; subst heq; rfl
  rw [← Finset.card_attach (s := fib), ← Finset.card_image_of_injective _ hinj]
  refine card_le_maxDisjointAugPathsAt _ fun P hP Q hQ hPQ ↦ ?_
  rcases Finset.mem_image.mp hP with ⟨⟨⟨m₁, P₁⟩, h₁⟩, _, rfl⟩
  rcases Finset.mem_image.mp hQ with ⟨⟨⟨m₂, P₂⟩, h₂⟩, _, rfl⟩
  have hm₁ : m₁ = ℓ := (Finset.mem_filter.mp h₁).2
  have hm₂ : m₂ = ℓ := (Finset.mem_filter.mp h₂).2
  subst hm₁; subst hm₂; dsimp [castP] at hPQ ⊢
  exact hDisj (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 fun h ↦
    hPQ (eq_of_heq (Sigma.mk.inj h).2)

/-- Pigeonhole single-length concentration: for `1 ≤ k`, there exists `ℓ < k` with
`maxDisjointShortAugPaths E M k ≤ k * maxDisjointAugPathsAt E M ℓ`. -/
theorem exists_lt_maxDisjointShortAugPaths_le_mul [Finite L]
    (E : L → R → Prop) (M : Matching E) {k : ℕ} (hk : 1 ≤ k) :
    ∃ ℓ < k, maxDisjointShortAugPaths E M k ≤ k * maxDisjointAugPathsAt E M ℓ := by
  obtain ⟨ℓ, hℓmem, hℓmax⟩ := Finset.exists_max_image (Finset.range k)
    (maxDisjointAugPathsAt E M) (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨ℓ, Finset.mem_range.mp hℓmem, ?_⟩
  calc maxDisjointShortAugPaths E M k ≤ ∑ m ∈ Finset.range k, maxDisjointAugPathsAt E M m :=
        maxDisjointShortAugPaths_le_sum E M k
    _ ≤ ∑ _m ∈ Finset.range k, maxDisjointAugPathsAt E M ℓ :=
        Finset.sum_le_sum fun m hm ↦ hℓmax m hm
    _ = k * maxDisjointAugPathsAt E M ℓ := by simp

private def altNext {E : L → R → Prop} (Mstar M : Matching E) (u : L) : Option L :=
  (Mstar.partnerL u).bind M.partnerR

private lemma altNext_injOn_some {E : L → R → Prop} (Mstar M : Matching E) {u₁ u₂ w : L}
    (h₁ : altNext Mstar M u₁ = some w) (h₂ : altNext Mstar M u₂ = some w) : u₁ = u₂ := by
  rcases Option.bind_eq_some_iff.mp h₁ with ⟨v₁, hv₁, hw₁⟩
  rcases Option.bind_eq_some_iff.mp h₂ with ⟨v₂, hv₂, hw₂⟩
  exact Mstar.partnerL_injOn_some (M.partnerR_injOn_some hw₁ hw₂ ▸ hv₁) hv₂

private lemma isMatchedL_of_altNext_eq_some {E : L → R → Prop} {Mstar M : Matching E} {u w : L}
    (h : altNext Mstar M u = some w) : M.IsMatchedL w := by
  rcases Option.bind_eq_some_iff.mp h with ⟨v, _, hw⟩
  exact ⟨v, (M.partnerL_eq_some_iff w v).mpr hw⟩

private def altChain {E : L → R → Prop} (Mstar M : Matching E) (u : L) : ℕ → Option L
  | 0 => some u
  | n + 1 => (altChain Mstar M u n).bind (altNext Mstar M)

private lemma altChain_isSome_mono {E : L → R → Prop} {Mstar M : Matching E} {u : L}
    {m n : ℕ} (hmn : m ≤ n) (hn : (altChain Mstar M u n).isSome = true) :
    (altChain Mstar M u m).isSome = true := by
  induction n, hmn using Nat.le_induction with
  | base => exact hn
  | succ _ _ ih =>
    rcases Option.isSome_iff_exists.mp hn with ⟨_, hz⟩
    rcases Option.bind_eq_some_iff.mp hz with ⟨y, hy, _⟩
    exact ih (Option.isSome_iff_exists.mpr ⟨y, hy⟩)

private lemma altChain_unique {E : L → R → Prop} {Mstar M : Matching E} {u₁ u₂ : L}
    (hu₁ : ¬ M.IsMatchedL u₁) (hu₂ : ¬ M.IsMatchedL u₂) :
    ∀ {n₁ n₂ : ℕ} {x : L},
      altChain Mstar M u₁ n₁ = some x → altChain Mstar M u₂ n₂ = some x → u₁ = u₂ ∧ n₁ = n₂
  | 0, 0, _, h₁, h₂ => by
    injection h₁ with hx₁; injection h₂ with hx₂; exact ⟨hx₁.trans hx₂.symm, rfl⟩
  | 0, _ + 1, _, h₁, h₂ => by
    injection h₁ with hx₁; subst hx₁; rcases Option.bind_eq_some_iff.mp h₂ with ⟨_, _, hyx⟩
    exact False.elim (hu₁ (isMatchedL_of_altNext_eq_some hyx))
  | _ + 1, 0, _, h₁, h₂ => by
    injection h₂ with hx₂; subst hx₂; rcases Option.bind_eq_some_iff.mp h₁ with ⟨_, _, hyx⟩
    exact False.elim (hu₂ (isMatchedL_of_altNext_eq_some hyx))
  | _ + 1, _ + 1, _, h₁, h₂ => by
    rcases Option.bind_eq_some_iff.mp h₁ with ⟨_, hc₁, hn₁⟩
    rcases Option.bind_eq_some_iff.mp h₂ with ⟨_, hc₂, hn₂⟩
    obtain ⟨hu, hm⟩ := altChain_unique hu₁ hu₂ (altNext_injOn_some Mstar M hn₁ hn₂ ▸ hc₁) hc₂
    exact ⟨hu, congrArg Nat.succ hm⟩

/-- **Quantitative Berge Short-Augmenting-Path Theorem**: for `[Fintype L]`,
`M : Matching E`, and `1 ≤ k`,
`maxMatchingCard E - M.card ≤ maxDisjointShortAugPaths E M k + M.card / k`. -/
theorem maxMatchingCard_sub_card_le [Fintype L] (E : L → R → Prop) (M : Matching E)
    {k : ℕ} (hk : 1 ≤ k) :
    maxMatchingCard E - M.card ≤ maxDisjointShortAugPaths E M k + M.card / k := by
  classical
  obtain ⟨Mstar, hMstar⟩ := exists_card_eq_maxMatchingCard E
  let A := Finset.univ.filter fun u : L ↦ (Mstar.partnerL u).isSome
  let B := Finset.univ.filter fun u : L ↦ (M.partnerL u).isSome
  let U₀ := A \ B; let W₀ := B \ A
  have hbal : Mstar.card + W₀.card = M.card + U₀.card := by
    have h₁ := Finset.card_sdiff_add_card_inter A B
    have h₂ := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h₂; change U₀.card + (A ∩ B).card = Mstar.card at h₁
    change W₀.card + (A ∩ B).card = M.card at h₂; omega
  have hU₀_free : ∀ u ∈ U₀, ¬ M.IsMatchedL u := fun u hu ↦ by
    rw [M.isMatchedL_iff_isSome]
    exact fun h ↦ (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
  have hU₀_star : ∀ u ∈ U₀, Mstar.IsMatchedL u := fun u hu ↦
    (Mstar.isMatchedL_iff_isSome u).mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  let Long := U₀.filter fun u ↦ (altChain Mstar M u k).isSome
  let Short := U₀.filter fun u ↦ ¬ (altChain Mstar M u k).isSome
  have hU₀_split : U₀.card = Long.card + Short.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hLong_le : Long.card ≤ M.card / k := by
    rw [Nat.le_div_iff_mul_le (by omega),
      show Long.card * k = (Long ×ˢ (Finset.univ : Finset (Fin k))).card by simp]
    refine Finset.card_le_card_of_injOn (fun p ↦ (altChain Mstar M p.1 (p.2.1 + 1)).getD p.1) ?_ ?_
    · rintro ⟨u, j⟩ hp
      have hu := (Finset.mem_product.mp hp).1
      rcases Option.isSome_iff_exists.mp
        (altChain_isSome_mono (m := j.1 + 1) (by omega) (Finset.mem_filter.mp hu).2) with ⟨x, hx⟩
      rcases Option.bind_eq_some_iff.mp hx with ⟨_, _, hy⟩
      simp [hx, (M.isMatchedL_iff_isSome x).mp (isMatchedL_of_altNext_eq_some hy)]
    · rintro ⟨u₁, j₁⟩ hp₁ ⟨u₂, j₂⟩ hp₂ heq
      have hu₁ := (Finset.mem_product.mp hp₁).1; have hu₂ := (Finset.mem_product.mp hp₂).1
      obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp
        (altChain_isSome_mono (m := j₁.1 + 1) (by omega) (Finset.mem_filter.mp hu₁).2)
      obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp
        (altChain_isSome_mono (m := j₂.1 + 1) (by omega) (Finset.mem_filter.mp hu₂).2)
      simp only [hx₁, hx₂, Option.getD_some] at heq; subst heq
      obtain ⟨hu, hj⟩ := altChain_unique (hU₀_free u₁ (Finset.mem_filter.mp hu₁).1)
        (hU₀_free u₂ (Finset.mem_filter.mp hu₂).1) hx₁ hx₂
      exact Prod.ext hu (Fin.ext (Nat.succ.inj hj))
  have hShort_ex : ∀ u ∈ Short, ∃ r, altChain Mstar M u (r + 1) = none := fun u hu ↦
    ⟨k - 1, by
      rw [show k - 1 + 1 = k by omega]
      exact Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hu).2⟩
  let stopIdx (u : L) : ℕ := if h : ∃ r, altChain Mstar M u (r + 1) = none then Nat.find h else 0
  let endVert (u : L) : L := (altChain Mstar M u (stopIdx u)).getD u
  have hstop_eq : ∀ u (hu : u ∈ Short), stopIdx u = Nat.find (hShort_ex u hu) :=
    fun u hu ↦ dite_eq_left (hShort_ex u hu)
  have hstop_lt : ∀ u ∈ Short, stopIdx u < k := fun u hu ↦ by
    rw [hstop_eq u hu]
    have hle : Nat.find (hShort_ex u hu) ≤ k - 1 := Nat.find_min' (hShort_ex u hu) (by
      rw [show k - 1 + 1 = k by omega]
      exact Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hu).2)
    omega
  have hstop_none : ∀ u ∈ Short, altChain Mstar M u (stopIdx u + 1) = none := fun u hu ↦ by
    rw [hstop_eq u hu]; exact Nat.find_spec (hShort_ex u hu)
  have hstop_some : ∀ u ∈ Short, ∀ {i : ℕ}, i ≤ stopIdx u →
      (altChain Mstar M u i).isSome = true := by
    intro u hu i hi; rw [hstop_eq u hu] at hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · cases hr : Nat.find (hShort_ex u hu) with
      | zero => simp [altChain]
      | succ m =>
        exact Option.ne_none_iff_isSome.mp (Nat.find_min (hShort_ex u hu) (by omega))
    · exact altChain_isSome_mono (Nat.le_succ i)
        (Option.ne_none_iff_isSome.mp (Nat.find_min (hShort_ex u hu) hlt))
  have hend_eq : ∀ u ∈ Short, altChain Mstar M u (stopIdx u) = some (endVert u) := fun u hu ↦ by
    rcases Option.isSome_iff_exists.mp (hstop_some u hu le_rfl) with ⟨x, hx⟩
    simp [endVert, hx]
  let Aug := Short.filter fun u ↦ (Mstar.partnerL (endVert u)).isSome
  let Dead := Short.filter fun u ↦ ¬ (Mstar.partnerL (endVert u)).isSome
  have hShort_split : Short.card = Aug.card + Dead.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hDead_le : Dead.card ≤ W₀.card := Finset.card_le_card_of_injOn endVert
    (fun u huD ↦ by
      have hu := (Finset.mem_filter.mp huD).1
      have hnone := Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp huD).2
      have hr_ne : stopIdx u ≠ 0 := fun hr0 ↦ by
        have hc := hend_eq u hu; rw [hr0] at hc; injection hc with hev
        exact ((Mstar.not_isMatchedL_iff u).mpr (hev ▸ hnone))
          (hU₀_star u (Finset.mem_filter.mp hu).1)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hr_ne
      have hc : altChain Mstar M u (m + 1) = some (endVert u) := by
        rw [← Nat.succ_eq_add_one, ← hm]; exact hend_eq u hu
      rcases Option.bind_eq_some_iff.mp hc with ⟨_, _, hy⟩
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (M.isMatchedL_iff_isSome _).mp (isMatchedL_of_altNext_eq_some hy)⟩,
         by simp [A, hnone]⟩)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ by
      have hs₁ := (Finset.mem_filter.mp hu₁).1; have hs₂ := (Finset.mem_filter.mp hu₂).1
      exact (altChain_unique (hU₀_free u₁ (Finset.mem_filter.mp hs₁).1)
        (hU₀_free u₂ (Finset.mem_filter.mp hs₂).1) (heq ▸ hend_eq u₁ hs₁) (hend_eq u₂ hs₂)).1)
  have hAug_le : Aug.card ≤ maxDisjointShortAugPaths E M k := by
    let mkPath : ∀ u : {x // x ∈ Aug}, Σ ℓ, AugPath E M ℓ := fun ⟨u, huA⟩ ↦
      have hu : u ∈ Short := (Finset.mem_filter.mp huA).1
      have huf : ¬ M.IsMatchedL u := hU₀_free u (Finset.mem_filter.mp hu).1
      let r := stopIdx u
      let v₀ : R := (Mstar.partnerL (endVert u)).get (Finset.mem_filter.mp huA).2
      let lft : Fin (r + 1) → L := fun i ↦ (altChain Mstar M u i.1).getD u
      let rgt : Fin (r + 1) → R := fun i ↦ (Mstar.partnerL (lft i)).getD v₀
      have hlft : ∀ i : Fin (r + 1), altChain Mstar M u i.1 = some (lft i) := fun i ↦ by
        rcases Option.isSome_iff_exists.mp (hstop_some u hu (Nat.lt_succ_iff.mp i.2)) with ⟨x, hx⟩
        simp [lft, hx]
      have hrgt : ∀ i : Fin (r + 1), Mstar.partnerL (lft i) = some (rgt i) := fun i ↦ by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hi_eq | hi_lt
        · have hev : lft i = endVert u := by simp only [lft, endVert, r, hi_eq]
          rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp huA).2 with ⟨v, hv⟩
          simp [rgt, hev, hv]
        · obtain ⟨_, hw⟩ :=
            Option.isSome_iff_exists.mp (hstop_some u hu (Nat.succ_le_of_lt hi_lt))
          rcases Option.bind_eq_some_iff.mp hw with ⟨y, hy, hyw⟩
          have hy_eq : y = lft i := Option.some.inj (hy.symm.trans (hlft i))
          rcases Option.bind_eq_some_iff.mp (hy_eq ▸ hyw) with ⟨v, hv, _⟩; simp [rgt, hv]
      ⟨r,
        { lefts := lft
          rights := rgt
          injective_lefts := fun i j hij ↦
            Fin.ext (altChain_unique huf huf (hij ▸ hlft i) (hlft j)).2
          injective_rights := fun i j hij ↦ Fin.ext (altChain_unique huf huf
            (Mstar.partnerL_injOn_some (hij ▸ hrgt i) (hrgt j) ▸ hlft i) (hlft j)).2
          start_free := (M.not_isMatchedL_iff u).mp huf
          end_free := by
            have hstep := hstop_none u hu
            change (altChain Mstar M u r).bind (altNext Mstar M) = none at hstep
            have hlast := hlft (Fin.last r)
            simp only [Fin.val_last] at hlast
            rw [hlast] at hstep; dsimp [altNext] at hstep
            rwa [hrgt (Fin.last r)] at hstep
          step_edge := fun i ↦ Mstar.adj_of_partnerL _ _ (hrgt i)
          step_matched := fun i ↦ by
            have hc := hlft i.succ
            change (altChain Mstar M u i.1).bind (altNext Mstar M) = some (lft i.succ) at hc
            have hcs := hlft i.castSucc
            simp only [Fin.val_castSucc] at hcs
            rw [hcs] at hc; dsimp [altNext] at hc; rwa [hrgt i.castSucc] at hc }⟩
    have hmk_inj : Function.Injective mkPath := fun x y hxy ↦
      Subtype.ext (congrArg (fun p : Σ ℓ, AugPath E M ℓ ↦ p.2.lefts 0) hxy)
    rw [← Fintype.card_coe Aug, ← Finset.card_univ, ← Finset.card_image_of_injective _ hmk_inj]
    refine card_le_maxDisjointShortAugPaths (Finset.univ.image mkPath) ?_ ?_
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨⟨u, huA⟩, _, rfl⟩
      exact hstop_lt u (Finset.mem_filter.mp huA).1
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨⟨u₁, huA₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨⟨u₂, huA₂⟩, _, rfl⟩
      have hu₁ := (Finset.mem_filter.mp huA₁).1; have hu₂ := (Finset.mem_filter.mp huA₂).1
      have huf₁ := hU₀_free u₁ (Finset.mem_filter.mp hu₁).1
      have huf₂ := hU₀_free u₂ (Finset.mem_filter.mp hu₂).1
      have hne : u₁ ≠ u₂ := fun h ↦ hpq (by subst h; rfl)
      have hl₁ : ∀ i, altChain Mstar M u₁ i.1 = some ((mkPath ⟨u₁, huA₁⟩).2.lefts i) := fun i ↦ by
        rcases Option.isSome_iff_exists.mp (hstop_some u₁ hu₁ (Nat.lt_succ_iff.mp i.2)) with ⟨_, hx⟩
        simp [mkPath, hx]
      have hl₂ : ∀ j, altChain Mstar M u₂ j.1 = some ((mkPath ⟨u₂, huA₂⟩).2.lefts j) := fun j ↦ by
        rcases Option.isSome_iff_exists.mp (hstop_some u₂ hu₂ (Nat.lt_succ_iff.mp j.2)) with ⟨_, hx⟩
        simp [mkPath, hx]
      have hr : ∀ (u : L) (huA : u ∈ Aug) (hl : ∀ i, altChain Mstar M u i.1 =
          some ((mkPath ⟨u, huA⟩).2.lefts i)) (i : Fin (stopIdx u + 1)),
          Mstar.partnerL ((mkPath ⟨u, huA⟩).2.lefts i) = some ((mkPath ⟨u, huA⟩).2.rights i) := by
        intro u huA hl i
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.2) with hi_eq | hi_lt
        · rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp huA).2 with ⟨v, hv⟩
          simp [mkPath, endVert, hi_eq, hv]
        · rcases Option.isSome_iff_exists.mp
            (hstop_some u (Finset.mem_filter.mp huA).1 (Nat.succ_le_of_lt hi_lt)) with ⟨_, hw⟩
          rcases Option.bind_eq_some_iff.mp hw with ⟨y, hy, hyw⟩
          have hy_eq : y = (mkPath ⟨u, huA⟩).2.lefts i := Option.some.inj (hy.symm.trans (hl i))
          rcases Option.bind_eq_some_iff.mp (hy_eq ▸ hyw) with ⟨v, hv, _⟩; simp [mkPath, hv]
      rw [AugPath.disjoint_iff]
      exact ⟨fun i j hl ↦ hne (altChain_unique huf₁ huf₂ (hl ▸ hl₁ i) (hl₂ j)).1,
        fun i j hr' ↦ hne (altChain_unique huf₁ huf₂
          (Mstar.partnerL_injOn_some (hr' ▸ hr u₁ huA₁ hl₁ i) (hr u₂ huA₂ hl₂ j) ▸ hl₁ i)
          (hl₂ j)).1⟩
  omega

/-- Classical Berge optimality characterization: `M.card = maxMatchingCard E` if and only if no
augmenting path exists at any index `ℓ`. -/
theorem card_eq_maxMatchingCard_iff_forall_isEmpty_augPath [Fintype L]
    (E : L → R → Prop) (M : Matching E) :
    M.card = maxMatchingCard E ↔ ∀ ℓ, IsEmpty (AugPath E M ℓ) := by
  refine ⟨fun hM ℓ ↦ ⟨fun P ↦ ?_⟩, fun hemp ↦ ?_⟩
  · have hle := card_le_maxMatchingCard (M.augmentMany {P} (by simp))
    rw [M.augmentMany_card, Finset.card_singleton, hM] at hle; omega
  · have hle := card_le_maxMatchingCard M
    have hsub := maxMatchingCard_sub_card_le E M (k := M.card + 1) (by omega)
    have hdiv : M.card / (M.card + 1) = 0 := Nat.div_eq_of_lt (by omega)
    obtain ⟨S, _, _, hS⟩ := exists_card_eq_maxDisjointShortAugPaths E M (M.card + 1)
    have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p _ ↦ (hemp p.1).false p.2
    rw [← hS, hS0, Finset.card_empty, hdiv] at hsub; omega

end QuantitativeBerge

/-! ### Bounded-degree augmenting-path conflict bound -/

section ConflictBound

/-- Uniform upper bound `2 * (ℓ + 1)^2 * d^(ℓ + 1)` on the number of index-`ℓ` augmenting paths
not vertex-disjoint from `P` in any bipartite graph of degree bound `d`. -/
@[expose]
def augPathConflictBound (d ℓ : ℕ) : ℕ := 2 * (ℓ + 1) ^ 2 * d ^ (ℓ + 1)

@[simp]
lemma augPathConflictBound_zero_left (ℓ : ℕ) : augPathConflictBound 0 ℓ = 0 := by
  simp [augPathConflictBound]

/-- Under `HasDegreeBound E d`, any `S : Finset (AugPath E M ℓ)` with `∀ Q ∈ S, ¬ P.Disjoint Q`
satisfies `S.card ≤ augPathConflictBound d ℓ` (independent of `|L|` and `|R|`). -/
theorem AugPath.card_not_disjoint_le_augPathConflictBound {L R : Type*} [Fintype L] [Fintype R]
    {E : L → R → Prop} {M : Matching E} {d ℓ : ℕ} (hd : HasDegreeBound E d)
    (P : AugPath E M ℓ) (S : Finset (AugPath E M ℓ)) (hS : ∀ Q ∈ S, ¬ P.Disjoint Q) :
    S.card ≤ augPathConflictBound d ℓ := by
  classical
  have hcardR : ∀ u : L, Fintype.card {v : R // E u v} ≤ d := fun u ↦ by
    simpa [leftDegree_eq_card_filter, Fintype.card_subtype] using hd.1 u
  have hcardL : ∀ v : R, Fintype.card {u : L // E u v} ≤ d := fun v ↦ by
    simpa [rightDegree_eq_card_filter, Fintype.card_subtype] using hd.2 v
  let rankR : ∀ u : L, {v : R // E u v} → Fin d :=
    fun u v ↦ Fin.castLE (hcardR u) ((Fintype.equivFin {w : R // E u w}) v)
  let rankL : ∀ v : R, {u : L // E u v} → Fin d :=
    fun v u ↦ Fin.castLE (hcardL v) ((Fintype.equivFin {x : L // E x v}) u)
  have hrankR_eq : ∀ {u₁ u₂ : L} {v₁ v₂ : R} (he₁ : E u₁ v₁) (he₂ : E u₂ v₂),
      u₁ = u₂ → rankR u₁ ⟨v₁, he₁⟩ = rankR u₂ ⟨v₂, he₂⟩ → v₁ = v₂ := by
    rintro u _ v₁ v₂ he₁ he₂ rfl h; exact congrArg Subtype.val
      (((Fin.castLE_injective (hcardR u)).comp (Fintype.equivFin _).injective) h)
  have hrankL_eq : ∀ {v₁ v₂ : R} {u₁ u₂ : L} (he₁ : E u₁ v₁) (he₂ : E u₂ v₂),
      v₁ = v₂ → rankL v₁ ⟨u₁, he₁⟩ = rankL v₂ ⟨u₂, he₂⟩ → u₁ = u₂ := by
    rintro v _ u₁ u₂ he₁ he₂ rfl h; exact congrArg Subtype.val
      (((Fin.castLE_injective (hcardL v)).comp (Fintype.equivFin _).injective) h)
  have hwit : ∀ Q ∈ S, ∃ w : Bool × Fin (ℓ + 1) × Fin (ℓ + 1),
      (w.1 = false → Q.lefts w.2.2 = P.lefts w.2.1) ∧
      (w.1 = true → Q.rights w.2.2 = P.rights w.2.1) := fun Q hQ ↦ by
    have hnd := (AugPath.disjoint_iff P Q).not.mp (hS Q hQ); push Not at hnd
    by_cases hL : ∃ i j, P.lefts i = Q.lefts j
    · rcases hL with ⟨i, j, hij⟩; exact ⟨(false, i, j), fun _ ↦ hij.symm, by simp⟩
    · push Not at hL; rcases hnd hL with ⟨i, j, hij⟩
      exact ⟨(true, i, j), by simp, fun _ ↦ hij.symm⟩
  let encode : {Q // Q ∈ S} → Bool × Fin (ℓ + 1) × Fin (ℓ + 1) × (Fin (ℓ + 1) → Fin d) :=
    fun ⟨Q, hQ⟩ ↦ let w := (hwit Q hQ).choose
      (w.1, w.2.1, w.2.2, fun m ↦
        if m < w.2.2 then rankL (Q.rights m) ⟨Q.lefts m, Q.step_edge m⟩
        else if w.2.2 < m then rankR (Q.lefts m) ⟨Q.rights m, Q.step_edge m⟩
        else if w.1 then rankL (Q.rights m) ⟨Q.lefts m, Q.step_edge m⟩
        else rankR (Q.lefts m) ⟨Q.rights m, Q.step_edge m⟩)
  have henc_inj : Function.Injective encode := by
    rintro ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩ heq
    rcases Prod.mk.inj heq with ⟨hb, hrest⟩; rcases Prod.mk.inj hrest with ⟨hi, hrest₂⟩
    rcases Prod.mk.inj hrest₂ with ⟨hp, hcode⟩
    let w₁ := (hwit Q₁ hQ₁).choose; let w₂ := (hwit Q₂ hQ₂).choose
    have hw₁s := (hwit Q₁ hQ₁).choose_spec; have hw₂s := (hwit Q₂ hQ₂).choose_spec
    change w₁.1 = w₂.1 at hb; change w₁.2.1 = w₂.2.1 at hi; change w₁.2.2 = w₂.2.2 at hp
    let p := w₁.2.2
    have hcode_at : ∀ m : Fin (ℓ + 1),
        (if m < p then rankL (Q₁.rights m) ⟨Q₁.lefts m, Q₁.step_edge m⟩
          else if p < m then rankR (Q₁.lefts m) ⟨Q₁.rights m, Q₁.step_edge m⟩
          else if w₁.1 then rankL (Q₁.rights m) ⟨Q₁.lefts m, Q₁.step_edge m⟩
          else rankR (Q₁.lefts m) ⟨Q₁.rights m, Q₁.step_edge m⟩) =
        (if m < p then rankL (Q₂.rights m) ⟨Q₂.lefts m, Q₂.step_edge m⟩
          else if p < m then rankR (Q₂.lefts m) ⟨Q₂.rights m, Q₂.step_edge m⟩
          else if w₁.1 then rankL (Q₂.rights m) ⟨Q₂.lefts m, Q₂.step_edge m⟩
          else rankR (Q₂.lefts m) ⟨Q₂.rights m, Q₂.step_edge m⟩) := fun m ↦ by
      have hm := congr_fun hcode m
      change (if m < w₁.2.2 then _ else if w₁.2.2 < m then _ else if w₁.1 then _ else _) =
        (if m < w₂.2.2 then _ else if w₂.2.2 < m then _ else if w₂.1 then _ else _) at hm
      rwa [← hp, ← hb] at hm
    have hbase : Q₁.lefts p = Q₂.lefts p ∧ Q₁.rights p = Q₂.rights p := by
      have hcp := hcode_at p; simp only [lt_irrefl, ↓reduceIte] at hcp
      cases hbw : w₁.1
      · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at hcp
        have h₁ := hw₁s.1 hbw; have h₂ := hw₂s.1 (hb.symm.trans hbw)
        change Q₁.lefts p = P.lefts w₁.2.1 at h₁; rw [← hp, ← hi] at h₂
        have hl := h₁.trans h₂.symm; exact ⟨hl, hrankR_eq _ _ hl hcp⟩
      · simp only [hbw, ↓reduceIte] at hcp
        have h₁ := hw₁s.2 hbw; have h₂ := hw₂s.2 (hb.symm.trans hbw)
        change Q₁.rights p = P.rights w₁.2.1 at h₁; rw [← hp, ← hi] at h₂
        have hr := h₁.trans h₂.symm; exact ⟨hrankL_eq _ _ hr hcp, hr⟩
    have hfwd : ∀ s : ℕ, ∀ m : Fin (ℓ + 1), m.1 = p.1 + s →
        Q₁.lefts m = Q₂.lefts m ∧ Q₁.rights m = Q₂.rights m := by
      intro s; induction s with
      | zero => intro m hm; exact Fin.ext (by omega : m.1 = p.1) ▸ hbase
      | succ s ih =>
        intro m hm; obtain ⟨_, hr_prev⟩ := ih ⟨p.1 + s, by omega⟩ rfl
        let idx : Fin ℓ := ⟨p.1 + s, by omega⟩
        have hm_s : idx.succ = m := Fin.ext (by simp [idx, hm]; omega)
        have hl_m : Q₁.lefts m = Q₂.lefts m := by
          have h1 := Q₁.step_matched idx; have h2 := Q₂.step_matched idx; rw [hm_s] at h1 h2
          have hcs : idx.castSucc = ⟨p.1 + s, by omega⟩ := rfl
          rw [hcs, hr_prev] at h1; rw [hcs] at h2; exact Option.some.inj (h1.symm.trans h2)
        have hpm : p < m := Fin.lt_def.mpr (by omega)
        have hcm := hcode_at m; simp only [not_lt_of_gt hpm, hpm, ↓reduceIte] at hcm
        exact ⟨hl_m, hrankR_eq _ _ hl_m hcm⟩
    have hbwd : ∀ s : ℕ, ∀ m : Fin (ℓ + 1), m.1 + s = p.1 →
        Q₁.lefts m = Q₂.lefts m ∧ Q₁.rights m = Q₂.rights m := by
      intro s; induction s with
      | zero => intro m hm; exact Fin.ext (by omega : m.1 = p.1) ▸ hbase
      | succ s ih =>
        intro m hm; obtain ⟨hl_next, _⟩ := ih ⟨m.1 + 1, by omega⟩ (by dsimp; omega)
        let idx : Fin ℓ := ⟨m.1, by omega⟩
        have hr_m : Q₁.rights m = Q₂.rights m := Option.some.inj
          ((hl_next ▸ Q₁.partnerL_lefts_succ idx).symm.trans (Q₂.partnerL_lefts_succ idx))
        have hmp : m < p := Fin.lt_def.mpr (by omega)
        have hcm := hcode_at m; simp only [hmp, ↓reduceIte] at hcm
        exact ⟨hrankL_eq _ _ hr_m hcm, hr_m⟩
    ext m
    · exact if h : p.1 ≤ m.1 then (hfwd (m.1 - p.1) m (by omega)).1
        else (hbwd (p.1 - m.1) m (by omega)).1
    · exact if h : p.1 ≤ m.1 then (hfwd (m.1 - p.1) m (by omega)).2
        else (hbwd (p.1 - m.1) m (by omega)).2
  calc S.card = Fintype.card {Q // Q ∈ S} := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Bool × Fin (ℓ + 1) × Fin (ℓ + 1) × (Fin (ℓ + 1) → Fin d)) :=
        Fintype.card_le_of_injective encode henc_inj
    _ = augPathConflictBound d ℓ := by simp [augPathConflictBound, sq]; ring

/-- Subtype `Nat.card` formulation of `card_not_disjoint_le_augPathConflictBound`. -/
theorem AugPath.natCard_not_disjoint_le_augPathConflictBound {L R : Type*} [Fintype L] [Fintype R]
    {E : L → R → Prop} {M : Matching E} {d ℓ : ℕ} (hd : HasDegreeBound E d) (P : AugPath E M ℓ) :
    Nat.card {Q : AugPath E M ℓ // ¬ P.Disjoint Q} ≤ augPathConflictBound d ℓ := by
  classical
  let _ := Fintype.ofFinite (AugPath E M ℓ); rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact P.card_not_disjoint_le_augPathConflictBound hd _ fun _ hQ ↦ (Finset.mem_filter.mp hQ).2

private def pathFourRel (u v : Fin 2) : Prop := (u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 1)

private def pathFourCenterMatching : Matching pathFourRel :=
  ⟨fun u ↦ if u = 1 then some 0 else none, fun v ↦ if v = 0 then some 1 else none,
   fun u v ↦ by fin_cases u <;> fin_cases v <;> simp,
   fun u v huv ↦ by fin_cases u <;> fin_cases v <;> simp [pathFourRel] at huv ⊢⟩

example : maxMatchingCard pathFourRel - pathFourCenterMatching.card =
    maxDisjointShortAugPaths pathFourRel pathFourCenterMatching 1 +
      pathFourCenterMatching.card / 1 := by
  have hmax : maxMatchingCard pathFourRel = 2 := by
    apply le_antisymm ((maxMatchingCard_le_card_left pathFourRel).trans (by simp))
    let M₂ : Matching pathFourRel := ⟨some, some, fun _ _ ↦ by simp [eq_comm], fun u v huv ↦ by
      injection huv with h; subst h; fin_cases u <;> simp [pathFourRel]⟩
    exact (by decide : 2 = M₂.card).trans_le (card_le_maxMatchingCard M₂)
  have h0 : maxDisjointShortAugPaths pathFourRel pathFourCenterMatching 1 = 0 := by
    have hle := maxDisjointShortAugPaths_le_sum pathFourRel pathFourCenterMatching 1
    simp only [Finset.range_one, Finset.sum_singleton] at hle
    obtain ⟨S, _, hS⟩ := exists_card_eq_maxDisjointAugPathsAt pathFourRel pathFourCenterMatching 0
    have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun P _ ↦ by
      have h0 := P.start_free; have h1 := P.end_free; have he := P.step_edge 0
      simp only [Fin.last_zero] at h1
      obtain ⟨u, hu⟩ : ∃ u, P.lefts 0 = u := ⟨P.lefts 0, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, P.rights 0 = v := ⟨P.rights 0, rfl⟩
      rw [hu] at h0 he; rw [hv] at h1 he
      fin_cases u <;> fin_cases v <;> simp [pathFourCenterMatching, pathFourRel] at h0 h1 he
    rw [← hS, hemp, Finset.card_empty] at hle; omega
  rw [hmax, (by decide : pathFourCenterMatching.card = 1), h0]

end ConflictBound

end PaperLib.BipartiteMatching
