module

public import PaperLib.Combinatorics.Hypergraph.DivisibilityRounding
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Baranyai's Equitable Hypergraph Partition Theorem, One-Factorizations, and Block Coverage

This module formalizes Baranyai's 1975 equitable hypergraph partition theorem for complete
`k`-uniform hypergraphs `S.powersetCard k`, together with degree handshaking, hypergraph matching
and `1`-factor characterizations, Sylvester's `1`-factorization problem (Baranyai's
`1`-factorization theorem), and coverage-optimal block decompositions:

1. **Hypergraph vertex degrees, matchings, and `1`-factors** (`Finset.memberDeg`,
   `Finset.IsDegreeEquitable`, `Finset.IsMatching`, `Finset.IsOneFactor`):
   vertex degree `ℬ.memberDeg x = #{E ∈ ℬ | x ∈ E}`, double-counting handshaking
   `∑ x ∈ S, ℬ.memberDeg x = k * #ℬ` for `ℬ ⊆ S.powersetCard k`, the equivalence
   `(∀ x ∈ S, ℬ.memberDeg x ≤ 1) ↔ ℬ.IsMatching` with `#(ℬ.biUnion id) = k * #ℬ`, and the
   `1`-factor characterization `IsOneFactor S ℬ ↔ ℬ.IsMatching ∧ ℬ.biUnion id = S` together with
   `k ∣ #S` and `#ℬ = #S / k` when `1 ≤ k`.
2. **Baranyai's equitable hypergraph partition theorem**
   (`Finset.exists_equitable_powersetCard_partition`): for any `S : Finset α`, `k ≤ #S`, finite
   index type `ι`, and block sizes `a : ι → ℕ` summing to `(#S).choose k`, revealing elements of
   `S` one by one and applying `Finset.exists_quotient_matrix_rounding` at each step partitions
   `S.powersetCard k` into pairwise-disjoint subfamilies `ℬ j` of exact sizes `#(ℬ j) = a j` in
   which every vertex `x ∈ S` has degree bracketed between `(a j * k) / #S` and
   `(a j * k + #S - 1) / #S` whenever `1 ≤ #S`.
3. **Baranyai's `1`-factorization theorem** (`Finset.exists_oneFactorization_powersetCard`,
   `Finset.exists_isOneFactor_powersetCard_iff_dvd`): when `1 ≤ #S`, `1 ≤ k`, and `k ∣ #S`,
   `S.powersetCard k` decomposes into `(#S - 1).choose (k - 1)` pairwise-disjoint `1`-factors of
   cardinality `#S / k`.
4. **Coverage-optimal block partition** (`Finset.exists_coverage_powersetCard_blocks`): for
   `r ≤ #S` and `1 ≤ l`, `S.powersetCard r` decomposes into `((#S).choose r) / l` full blocks
   `ℬ j` of size `l` and a disjoint remainder block `ℛ` of size `(#S).choose r - c * l < l` such
   that every full block covers `#((ℬ j).biUnion id) = min #S (l * r)` vertices, forming a
   matching when `l * r ≤ #S` and a spanning cover when `#S ≤ l * r` (`1 ≤ #S`).

## Main declarations

- `Finset.memberDeg`, `Finset.memberDeg_def`, `Finset.memberDeg_empty`,
  `Finset.memberDeg_singleton`, `Finset.memberDeg_insert_of_notMem`,
  `Finset.memberDeg_union_of_disjoint`, `Finset.memberDeg_mono`, `Finset.memberDeg_le_card`,
  `Finset.memberDeg_eq_zero_iff`, `Finset.memberDeg_pos_iff`, `Finset.memberDeg_map`:
  hypergraph vertex degree and structural API.
- `Finset.IsDegreeEquitable`, `Finset.isDegreeEquitable_def`, `Finset.isDegreeEquitable_iff`:
  floor/ceiling degree-equitability predicate on a nonempty ground finset.
- `Finset.IsMatching`, `Finset.isMatching_def`, `Finset.isMatching_iff`, `Finset.IsMatching.empty`,
  `Finset.IsMatching.singleton`, `Finset.IsMatching.subset`, `Finset.IsMatching.map`:
  pairwise-disjoint hyperedge matching predicate.
- `Finset.IsOneFactor`, `Finset.isOneFactor_def`, `Finset.isOneFactor_iff`:
  spanning `1`-factor predicate relative to a ground finset `S`.
- `Finset.sum_memberDeg_eq_mul_card`, `Finset.forall_memberDeg_le_one_iff_isMatching`,
  `Finset.IsMatching.card_biUnion_eq_mul_card`, `Finset.isOneFactor_iff_isMatching_and_biUnion_eq`,
  `Finset.IsOneFactor.dvd_card_and_card_eq_div`: degree handshaking and characterizations of
  matchings and `1`-factors.
- `Finset.exists_equitable_powersetCard_partition`: Baranyai's equitable hypergraph partition
  theorem.
- `Finset.exists_oneFactorization_powersetCard`, `Finset.exists_isOneFactor_powersetCard_iff_dvd`:
  Baranyai's `1`-factorization theorem and divisibility criterion for `1`-factors.
- `Finset.exists_coverage_powersetCard_blocks`: coverage-optimal block partition of
  `S.powersetCard r`.
- `Finset.exists_oneFactorization_fin_four_two`,
  `Finset.exists_coverage_powersetCard_blocks_fin_seven_three`,
  `Finset.exists_isOneFactor_card_ne_div_at_zero`: concrete `K_4` and `(7, 3)` witnesses and
  `k = 0` boundary sharpness.
-/

@[expose] public section

namespace Finset

/-! ### 1. Vertex Degrees, Matchings, `1`-Factors, and Handshaking -/

section HypergraphDegree

variable {α β : Type*}

/-- The vertex degree `d_ℬ(x)` of `x : α` in a finite set family `ℬ : Finset (Finset α)`: the
number of hyperedges `E ∈ ℬ` containing `x`. -/
def memberDeg [DecidableEq α] (ℬ : Finset (Finset α)) (x : α) : ℕ :=
  #{E ∈ ℬ | x ∈ E}

/-- Definitional unfolding of `Finset.memberDeg`. -/
lemma memberDeg_def [DecidableEq α] (ℬ : Finset (Finset α)) (x : α) :
    ℬ.memberDeg x = #{E ∈ ℬ | x ∈ E} := rfl

/-- Every vertex has degree `0` in the empty set family. -/
@[simp, grind =]
lemma memberDeg_empty [DecidableEq α] (x : α) :
    (∅ : Finset (Finset α)).memberDeg x = 0 := by simp [memberDeg]

/-- The degree of `x` in a singleton family `{E}` is `1` if `x ∈ E` and `0` otherwise. -/
@[simp, grind =]
lemma memberDeg_singleton [DecidableEq α] (E : Finset α) (x : α) :
    ({E} : Finset (Finset α)).memberDeg x = if x ∈ E then 1 else 0 := by
  rw [memberDeg, filter_singleton]; split_ifs <;> simp

/-- Inserting a fresh hyperedge `E ∉ ℬ` increments `memberDeg` by `1` on `E` and `0` outside `E`. -/
lemma memberDeg_insert_of_notMem [DecidableEq α] {E : Finset α} {ℬ : Finset (Finset α)}
    (hE : E ∉ ℬ) (x : α) :
    (insert E ℬ).memberDeg x = (if x ∈ E then 1 else 0) + ℬ.memberDeg x := by
  rw [memberDeg, memberDeg, filter_insert]
  have hnot : E ∉ {F ∈ ℬ | x ∈ F} := fun hm ↦ hE (mem_filter.mp hm).1
  split_ifs
  · rw [card_insert_of_notMem hnot, Nat.add_comm]
  · simp

/-- Additivity of `Finset.memberDeg` across a disjoint union of set families. -/
lemma memberDeg_union_of_disjoint [DecidableEq α] {ℬ₁ ℬ₂ : Finset (Finset α)}
    (h : Disjoint ℬ₁ ℬ₂) (x : α) :
    (ℬ₁ ∪ ℬ₂).memberDeg x = ℬ₁.memberDeg x + ℬ₂.memberDeg x := by
  rw [memberDeg, memberDeg, memberDeg, filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

/-- Monotonicity of `Finset.memberDeg` under set-family inclusion. -/
lemma memberDeg_mono [DecidableEq α] {ℬ₁ ℬ₂ : Finset (Finset α)} (h : ℬ₁ ⊆ ℬ₂) (x : α) :
    ℬ₁.memberDeg x ≤ ℬ₂.memberDeg x := card_le_card (filter_subset_filter _ h)

/-- The degree of any vertex in `ℬ` is at most `#ℬ`. -/
lemma memberDeg_le_card [DecidableEq α] (ℬ : Finset (Finset α)) (x : α) :
    ℬ.memberDeg x ≤ #ℬ := card_filter_le _ _

/-- A vertex `x` has degree `0` in `ℬ` if and only if `x` does not lie in `ℬ.biUnion id`. -/
lemma memberDeg_eq_zero_iff [DecidableEq α] {ℬ : Finset (Finset α)} {x : α} :
    ℬ.memberDeg x = 0 ↔ x ∉ ℬ.biUnion id := by
  simp [memberDeg, card_eq_zero, filter_eq_empty_iff, mem_biUnion]

/-- A vertex `x` has positive degree in `ℬ` if and only if `x ∈ ℬ.biUnion id`. -/
lemma memberDeg_pos_iff [DecidableEq α] {ℬ : Finset (Finset α)} {x : α} :
    0 < ℬ.memberDeg x ↔ x ∈ ℬ.biUnion id := by
  rw [Nat.pos_iff_ne_zero, not_iff_comm, memberDeg_eq_zero_iff]

/-- Injective embeddings preserve `Finset.memberDeg`. -/
lemma memberDeg_map [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (ℬ : Finset (Finset α)) (x : α) :
    (ℬ.map (mapEmbedding f).toEmbedding).memberDeg (f x) = ℬ.memberDeg x := by
  rw [memberDeg, memberDeg, filter_map, card_map]
  congr 1; ext E; simp [mapEmbedding_apply]

/-- A finite set family `ℬ` is `k`-degree-equitable (almost regular) on a nonempty ground finset
`S` (`1 ≤ #S`) if every vertex `x ∈ S` has degree bracketed between `(#ℬ * k) / #S` and
`(#ℬ * k + #S - 1) / #S`. -/
def IsDegreeEquitable [DecidableEq α] (S : Finset α) (k : ℕ) (ℬ : Finset (Finset α)) : Prop :=
  1 ≤ #S ∧ ∀ x ∈ S, (#ℬ * k) / #S ≤ ℬ.memberDeg x ∧ ℬ.memberDeg x ≤ (#ℬ * k + #S - 1) / #S

/-- Definitional unfolding of `Finset.IsDegreeEquitable`. -/
lemma isDegreeEquitable_def [DecidableEq α] (S : Finset α) (k : ℕ) (ℬ : Finset (Finset α)) :
    IsDegreeEquitable S k ℬ = (1 ≤ #S ∧
      ∀ x ∈ S, (#ℬ * k) / #S ≤ ℬ.memberDeg x ∧ ℬ.memberDeg x ≤ (#ℬ * k + #S - 1) / #S) := rfl

/-- Logical characterization of `Finset.IsDegreeEquitable`. -/
@[simp, grind =]
lemma isDegreeEquitable_iff [DecidableEq α] {S : Finset α} {k : ℕ} {ℬ : Finset (Finset α)} :
    IsDegreeEquitable S k ℬ ↔ 1 ≤ #S ∧
      ∀ x ∈ S, (#ℬ * k) / #S ≤ ℬ.memberDeg x ∧ ℬ.memberDeg x ≤ (#ℬ * k + #S - 1) / #S := Iff.rfl

/-- A finite set family `ℬ : Finset (Finset α)` is a hypergraph matching if its hyperedges are
pairwise disjoint. -/
def IsMatching (ℬ : Finset (Finset α)) : Prop :=
  (ℬ : Set (Finset α)).PairwiseDisjoint id

/-- Definitional unfolding of `Finset.IsMatching`. -/
lemma isMatching_def (ℬ : Finset (Finset α)) :
    ℬ.IsMatching = (ℬ : Set (Finset α)).PairwiseDisjoint id := rfl

/-- Characterization of `Finset.IsMatching` via pairwise disjointness of distinct members. -/
@[simp, grind =]
lemma isMatching_iff {ℬ : Finset (Finset α)} :
    ℬ.IsMatching ↔ ∀ E ∈ ℬ, ∀ F ∈ ℬ, E ≠ F → Disjoint E F := by
  simp only [isMatching_def, Set.PairwiseDisjoint, Set.Pairwise, mem_coe]; rfl

/-- The empty set family is a matching. -/
theorem IsMatching.empty : (∅ : Finset (Finset α)).IsMatching := by simp

/-- Any singleton set family `{E}` is a matching. -/
theorem IsMatching.singleton (E : Finset α) : ({E} : Finset (Finset α)).IsMatching := by simp

/-- Any subfamily of a matching is a matching. -/
theorem IsMatching.subset {ℬ₁ ℬ₂ : Finset (Finset α)} (h : ℬ₂.IsMatching) (hsub : ℬ₁ ⊆ ℬ₂) :
    ℬ₁.IsMatching :=
  Set.PairwiseDisjoint.subset h hsub

/-- Pushing a matching forward along an injective map yields a matching. -/
theorem IsMatching.map (f : α ↪ β) {ℬ : Finset (Finset α)} (h : ℬ.IsMatching) :
    (ℬ.map (mapEmbedding f).toEmbedding).IsMatching := by
  rw [isMatching_iff] at h ⊢
  intro E' hE' F' hF' hne
  rcases mem_map.mp hE' with ⟨E, hE, rfl⟩
  rcases mem_map.mp hF' with ⟨F, hF, rfl⟩
  exact disjoint_map f |>.mpr (h E hE F hF fun heq ↦ hne (congrArg _ heq))

/-- A finite set family `ℬ` is a `1`-factor (spanning matching) on a ground finset `S` if every
member of `ℬ` is a subset of `S` (`ℬ ⊆ S.powerset`) and every `x ∈ S` belongs to a unique
hyperedge of `ℬ` (`ℬ.memberDeg x = 1`). -/
def IsOneFactor [DecidableEq α] (S : Finset α) (ℬ : Finset (Finset α)) : Prop :=
  ℬ ⊆ S.powerset ∧ ∀ x ∈ S, ℬ.memberDeg x = 1

/-- Definitional unfolding of `Finset.IsOneFactor`. -/
lemma isOneFactor_def [DecidableEq α] (S : Finset α) (ℬ : Finset (Finset α)) :
    IsOneFactor S ℬ = (ℬ ⊆ S.powerset ∧ ∀ x ∈ S, ℬ.memberDeg x = 1) := rfl

/-- Logical characterization of `Finset.IsOneFactor`. -/
@[simp, grind =]
lemma isOneFactor_iff [DecidableEq α] {S : Finset α} {ℬ : Finset (Finset α)} :
    IsOneFactor S ℬ ↔ ℬ ⊆ S.powerset ∧ ∀ x ∈ S, ℬ.memberDeg x = 1 := Iff.rfl

/-- **Degree handshaking for uniform hypergraphs.** For any `k`-uniform subfamily
`ℬ ⊆ S.powersetCard k`, the sum of vertex degrees over `S` equals `k * #ℬ`. -/
theorem sum_memberDeg_eq_mul_card [DecidableEq α] {S : Finset α} {k : ℕ}
    {ℬ : Finset (Finset α)} (hℬ : ℬ ⊆ S.powersetCard k) :
    ∑ x ∈ S, ℬ.memberDeg x = k * #ℬ := by
  have hdeg : ∀ x ∈ S, ℬ.memberDeg x = ∑ E ∈ ℬ, if x ∈ E then 1 else 0 := fun x _ ↦ by
    rw [memberDeg, card_eq_sum_ones, sum_filter]
  calc
    ∑ x ∈ S, ℬ.memberDeg x
        = ∑ x ∈ S, ∑ E ∈ ℬ, if x ∈ E then 1 else 0 := sum_congr rfl hdeg
    _ = ∑ E ∈ ℬ, ∑ x ∈ S, if x ∈ E then 1 else 0 := sum_comm
    _ = ∑ _E ∈ ℬ, k := sum_congr rfl fun E hE ↦ by
      obtain ⟨hES, hcardE⟩ := mem_powersetCard.mp (hℬ hE)
      rw [← sum_filter, ← card_eq_sum_ones, filter_mem_eq_inter, inter_eq_right.mpr hES, hcardE]
    _ = k * #ℬ := by simp [Nat.mul_comm]

private lemma forall_mem_powerset_memberDeg_le_one_iff [DecidableEq α] {S : Finset α}
    {ℬ : Finset (Finset α)} (hℬ : ℬ ⊆ S.powerset) :
    (∀ x ∈ S, ℬ.memberDeg x ≤ 1) ↔ ℬ.IsMatching := by
  rw [isMatching_iff]
  constructor
  · intro hle E hE F hF hne
    rw [disjoint_left]
    intro x hxE hxF
    have hxS : x ∈ S := mem_powerset.mp (hℬ hE) hxE
    have hlt : 1 < ℬ.memberDeg x :=
      one_lt_card.mpr ⟨E, mem_filter.mpr ⟨hE, hxE⟩, F, mem_filter.mpr ⟨hF, hxF⟩, hne⟩
    exact absurd (hle x hxS) (not_le_of_gt hlt)
  · intro hm x _
    rw [memberDeg, card_le_one]
    intro E hE F hF
    by_contra hne
    exact disjoint_left.mp (hm E (mem_filter.mp hE).1 F (mem_filter.mp hF).1 hne)
      (mem_filter.mp hE).2 (mem_filter.mp hF).2

/-- **Matching degree characterization.** A subfamily `ℬ ⊆ S.powersetCard k` is a matching if and
only if every vertex `x ∈ S` has degree at most `1` in `ℬ`. -/
theorem forall_memberDeg_le_one_iff_isMatching [DecidableEq α] {S : Finset α} {k : ℕ}
    {ℬ : Finset (Finset α)} (hℬ : ℬ ⊆ S.powersetCard k) :
    (∀ x ∈ S, ℬ.memberDeg x ≤ 1) ↔ ℬ.IsMatching :=
  forall_mem_powerset_memberDeg_le_one_iff fun _ hE ↦
    mem_powerset.mpr (mem_powersetCard.mp (hℬ hE)).1

/-- In a `k`-uniform matching `ℬ ⊆ S.powersetCard k`, the union `ℬ.biUnion id` has cardinality
`k * #ℬ`. -/
theorem IsMatching.card_biUnion_eq_mul_card [DecidableEq α] {S : Finset α} {k : ℕ}
    {ℬ : Finset (Finset α)} (h : ℬ.IsMatching) (hℬ : ℬ ⊆ S.powersetCard k) :
    #(ℬ.biUnion id) = k * #ℬ := by
  rw [card_biUnion h]
  calc
    ∑ E ∈ ℬ, #E = ∑ _E ∈ ℬ, k := sum_congr rfl fun E hE ↦ (mem_powersetCard.mp (hℬ hE)).2
    _ = k * #ℬ := by simp [Nat.mul_comm]

/-- **`1`-factor characterization.** A finite set family `ℬ` is a `1`-factor on `S` if and only if
`ℬ` is a pairwise-disjoint matching whose hyperedges have union `S`. -/
theorem isOneFactor_iff_isMatching_and_biUnion_eq [DecidableEq α] {S : Finset α}
    {ℬ : Finset (Finset α)} :
    IsOneFactor S ℬ ↔ ℬ.IsMatching ∧ ℬ.biUnion id = S := by
  constructor
  · rintro ⟨hsub, hdeg⟩
    refine ⟨(forall_mem_powerset_memberDeg_le_one_iff hsub).mp fun x hx ↦ (hdeg x hx).le, ?_⟩
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases mem_biUnion.mp hx with ⟨E, hE, hxE⟩
      exact mem_powerset.mp (hsub hE) hxE
    · have h1 := hdeg x hx
      exact memberDeg_pos_iff.mp (by omega)
  · rintro ⟨hm, hcov⟩
    have hsub : ℬ ⊆ S.powerset := fun E hE ↦
      mem_powerset.mpr fun x hxE ↦ hcov ▸ mem_biUnion.mpr ⟨E, hE, hxE⟩
    refine ⟨hsub, fun x hx ↦ ?_⟩
    have hle : ℬ.memberDeg x ≤ 1 := (forall_mem_powerset_memberDeg_le_one_iff hsub).mpr hm x hx
    have hpos : 0 < ℬ.memberDeg x := memberDeg_pos_iff.mpr (hcov.symm ▸ hx)
    omega

/-- Every `k`-uniform `1`-factor `ℬ ⊆ S.powersetCard k` with `1 ≤ k` satisfies `k ∣ #S` and
`#ℬ = #S / k`. -/
theorem IsOneFactor.dvd_card_and_card_eq_div [DecidableEq α] {S : Finset α} {k : ℕ}
    {ℬ : Finset (Finset α)} (hk : 1 ≤ k) (hℬ : ℬ ⊆ S.powersetCard k) (h : IsOneFactor S ℬ) :
    k ∣ #S ∧ #ℬ = #S / k := by
  have hsum : #S = k * #ℬ := by
    calc
      #S = ∑ _x ∈ S, 1 := card_eq_sum_ones S
      _ = ∑ x ∈ S, ℬ.memberDeg x := sum_congr rfl fun x hx ↦ (h.2 x hx).symm
      _ = k * #ℬ := sum_memberDeg_eq_mul_card hℬ
  exact ⟨⟨#ℬ, hsum⟩, by rw [hsum, Nat.mul_div_right _ hk]⟩

end HypergraphDegree

/-! ### 2. Baranyai's Equitable Hypergraph Partition Theorem -/

section BaranyaiPartitionHelpers

/-- Bijection splitting subsets of `Fin (t + 1)` into a prefix trace in `Finset (Fin t)` and a
Boolean flag recording membership of `Fin.last t`. -/
private def finSetSuccEquiv (t : ℕ) : Finset (Fin t) × Bool ≃ Finset (Fin (t + 1)) where
  toFun p :=
    if p.2 then insert (Fin.last t) (p.1.map Fin.castSuccEmb) else p.1.map Fin.castSuccEmb
  invFun A' :=
    (univ.filter (fun u : Fin t ↦ u.castSucc ∈ A'), decide (Fin.last t ∈ A'))
  left_inv := by
    rintro ⟨A, b⟩
    have hlast : Fin.last t ∉ A.map Fin.castSuccEmb := by simp
    cases b <;> ext u <;> simp [hlast]
  right_inv A' := by
    ext v
    refine Fin.lastCases ?_ ?_ v
    · by_cases h : Fin.last t ∈ A' <;> simp [h]
    · intro u
      by_cases h : Fin.last t ∈ A' <;> simp [h]

private lemma card_finSetSuccEquiv_false (t : ℕ) (A : Finset (Fin t)) :
    #(finSetSuccEquiv t (A, false)) = #A :=
  card_map Fin.castSuccEmb

private lemma card_finSetSuccEquiv_true (t : ℕ) (A : Finset (Fin t)) :
    #(finSetSuccEquiv t (A, true)) = #A + 1 := by
  have hlast : Fin.last t ∉ A.map Fin.castSuccEmb := by simp
  change #(insert (Fin.last t) (A.map Fin.castSuccEmb)) = #A + 1
  rw [card_insert_of_notMem hlast, card_map]

private lemma castSucc_mem_finSetSuccEquiv (t : ℕ) (A : Finset (Fin t)) (b : Bool) (u : Fin t) :
    u.castSucc ∈ finSetSuccEquiv t (A, b) ↔ u ∈ A := by
  cases b <;> simp [finSetSuccEquiv]

private lemma last_mem_finSetSuccEquiv (t : ℕ) (A : Finset (Fin t)) (b : Bool) :
    Fin.last t ∈ finSetSuccEquiv t (A, b) ↔ b = true := by
  cases b <;> simp [finSetSuccEquiv]

private lemma sum_finSetSucc (t : ℕ) (f : Finset (Fin (t + 1)) → ℕ) :
    ∑ A' : Finset (Fin (t + 1)), f A' =
      ∑ A : Finset (Fin t),
        (f (finSetSuccEquiv t (A, false)) + f (finSetSuccEquiv t (A, true))) := by
  rw [← (finSetSuccEquiv t).sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun A _ ↦ by rw [Fintype.sum_bool, Nat.add_comm]

/-- Arithmetic step preserving the residual degree-budget envelope `(I4)` from stage `t` to
`t + 1`. -/
private lemma residual_envelope_step {D q q' R R' d' : ℕ} (hD : 1 ≤ D)
    (hsum : R' + d' = R) (hR : D * q ≤ R ∧ R ≤ D * q')
    (hd : R / D ≤ d' ∧ d' ≤ (R + D - 1) / D) :
    (D - 1) * q ≤ R' ∧ R' ≤ (D - 1) * q' := by
  let m := R / D
  have hdiv : D * m + R % D = R := Nat.div_add_mod R D
  have hmod_lt : R % D < D := Nat.mod_lt R hD
  have hDm_split : (D - 1) * m + m = D * m := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hD]
  by_cases hdvd : D ∣ R
  · have hmod0 : R % D = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hR_eq : R = D * m := by omega
    have hceil : (R + D - 1) / D = m := by
      rw [show R + D - 1 = (D - 1) + D * m by omega, Nat.add_mul_div_left _ _ hD,
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hqm : q ≤ m := Nat.le_of_mul_le_mul_left (hR_eq ▸ hR.1) hD
    have hmq' : m ≤ q' := Nat.le_of_mul_le_mul_left (hR_eq ▸ hR.2) hD
    have hR'_eq : R' = (D - 1) * m := by omega
    exact ⟨hR'_eq ▸ Nat.mul_le_mul_left _ hqm, hR'_eq ▸ Nat.mul_le_mul_left _ hmq'⟩
  · have hmod_pos : 1 ≤ R % D := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hdvd)
    have hd_hi : d' ≤ m + 1 := Nat.InDivCell.bounds_of_not_dvd hD hdvd ▸ hd.2
    have hqm : q ≤ m := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hD).mp (by
      rw [Nat.mul_add_one]; omega))
    have hmq' : m + 1 ≤ q' := (Nat.mul_lt_mul_left hD).mp (by omega)
    have hDm1_split : (D - 1) * (m + 1) + m = D * m + (D - 1) := by rw [Nat.mul_add_one]; omega
    exact ⟨(Nat.mul_le_mul_left _ hqm).trans (by omega),
      (by omega : R' ≤ (D - 1) * (m + 1)).trans (Nat.mul_le_mul_left _ hmq')⟩

/-- Stage-`t` invariant bundle for Baranyai's inductive trace-multiplicity matrix on `Fin t`. -/
private def StageInvariant {ι : Type*} [Fintype ι] (n k : ℕ) (a : ι → ℕ)
    (t : ℕ) (M : Finset (Fin t) → ι → ℕ) : Prop :=
  (∀ A : Finset (Fin t),
      ∑ j : ι, M A j = if #A ≤ k then (n - t).choose (k - #A) else 0) ∧
  (∀ j : ι, ∑ A : Finset (Fin t), M A j = a j) ∧
  (∀ (u : Fin t) (j : ι),
      (a j * k) / n ≤ (∑ A : Finset (Fin t), if u ∈ A then M A j else 0) ∧
      (∑ A : Finset (Fin t), if u ∈ A then M A j else 0) ≤ (a j * k + n - 1) / n) ∧
  (∀ j : ι,
      (n - t) * ((a j * k) / n) ≤ ∑ A : Finset (Fin t), (k - #A) * M A j ∧
      (∑ A : Finset (Fin t), (k - #A) * M A j) ≤ (n - t) * ((a j * k + n - 1) / n))

/-- Single vertex-reveal step `t → t + 1` in Baranyai's induction via quotient matrix rounding. -/
private lemma exists_stageInvariant_succ {ι : Type*} [Fintype ι] {n k t : ℕ} (ht : t < n)
    (a : ι → ℕ) {M : Finset (Fin t) → ι → ℕ} (hM : StageInvariant n k a t M) :
    ∃ M' : Finset (Fin (t + 1)) → ι → ℕ, StageInvariant n k a (t + 1) M' := by
  rcases hM with ⟨hI1, hI2, hI3, hI4⟩
  let D := n - t
  have hD : 1 ≤ D := by omega
  have hD_sub : D - 1 = n - (t + 1) := by omega
  let B : Finset (Fin t) → ι → ℕ := fun A j ↦ (k - #A) * M A j
  let ρ : Finset (Fin t) → ℕ := fun A ↦ if #A < k then (D - 1).choose (k - #A - 1) else 0
  have hrow : ∀ A : Finset (Fin t), ∑ j : ι, B A j = D * ρ A := fun A ↦ by
    dsimp only [B, ρ]; rw [← mul_sum]
    by_cases hAk : #A < k
    · have hAle : #A ≤ k := hAk.le
      simp only [hI1 A, hAle, hAk, ↓reduceIte]
      have hr : k - #A = (k - #A - 1) + 1 := by omega
      have hDeq : D = (D - 1) + 1 := by omega
      calc
        (k - #A) * (n - t).choose (k - #A)
            = ((D - 1) + 1).choose ((k - #A - 1) + 1) * ((k - #A - 1) + 1) := by
              rw [← hr, ← hDeq, Nat.mul_comm]
        _ = D * (D - 1).choose (k - #A - 1) := by rw [← Nat.add_one_mul_choose_eq, ← hDeq]
    · simp [show k - #A = 0 by omega, hAk]
  obtain ⟨X, hX_entry, hX_row, hX_col⟩ := exists_quotient_matrix_rounding hD B ρ hrow
  have hX_zero_of_ge : ∀ (A : Finset (Fin t)) (j : ι), k ≤ #A → X A j = 0 := fun A j _ ↦ by
    have hhi := (hX_entry A j).2
    rw [show B A j = 0 by dsimp only [B]; rw [show k - #A = 0 by omega, Nat.zero_mul],
      Nat.zero_add, Nat.div_eq_of_lt (by omega)] at hhi
    omega
  have hX_le_M : ∀ (A : Finset (Fin t)) (j : ι), X A j ≤ M A j := fun A j ↦ by
    by_cases hM0 : M A j = 0
    · have hhi := (hX_entry A j).2
      rw [show B A j = 0 by simp [B, hM0], Nat.zero_add, Nat.div_eq_of_lt (by omega)] at hhi
      omega
    · have hpos : 0 < ∑ j' : ι, M A j' :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero hM0)
          (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j))
      rw [hI1 A] at hpos
      have hAle : #A ≤ k := by by_contra hnot; simp only [hnot, ↓reduceIte] at hpos; omega
      simp only [hAle, ↓reduceIte] at hpos
      have hr_le_D : k - #A ≤ D := by
        by_contra hgt; rw [Nat.choose_eq_zero_of_lt (by omega)] at hpos; omega
      have hBle : B A j ≤ D * M A j := Nat.mul_le_mul_right (M A j) hr_le_D
      calc
        X A j ≤ (B A j + D - 1) / D := (hX_entry A j).2
        _ ≤ ((D - 1) + D * M A j) / D := Nat.div_le_div_right (by omega)
        _ = (D - 1) / D + M A j := Nat.add_mul_div_left _ _ hD
        _ = M A j := by rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
  let M' : Finset (Fin (t + 1)) → ι → ℕ := fun A' j ↦
    match (finSetSuccEquiv t).symm A' with
    | (A, true) => X A j
    | (A, false) => M A j - X A j
  have hM'_true : ∀ A j, M' (finSetSuccEquiv t (A, true)) j = X A j := fun _ _ ↦ by simp [M']
  have hM'_false : ∀ A j, M' (finSetSuccEquiv t (A, false)) j = M A j - X A j :=
    fun _ _ ↦ by simp [M']
  refine ⟨M', ?_, ?_, ?_, ?_⟩
  · intro A'
    obtain ⟨⟨A, b⟩, rfl⟩ := (finSetSuccEquiv t).surjective A'
    cases b
    · rw [card_finSetSuccEquiv_false]
      have hsum_split : (∑ j : ι, M' (finSetSuccEquiv t (A, false)) j) + ρ A = ∑ j : ι, M A j := by
        rw [← hX_row A, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by rw [hM'_false A j]; exact Nat.sub_add_cancel (hX_le_M A j)
      rw [hI1 A] at hsum_split
      by_cases hAk : #A < k
      · have hAle : #A ≤ k := hAk.le
        simp only [hAle, hAk, ρ, ↓reduceIte] at hsum_split ⊢
        have hr : k - #A = (k - #A - 1) + 1 := by omega
        have hpasc : (n - t).choose (k - #A) =
            (D - 1).choose (k - #A - 1) + (D - 1).choose (k - #A) := by
          change D.choose (k - #A) = _
          conv_lhs => rw [show D = (D - 1) + 1 by omega, hr]
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hr]
        rw [← hD_sub]; omega
      · by_cases hAeq : #A = k
        · subst hAeq
          simp only [le_refl, lt_self_iff_false, ρ, ↓reduceIte, Nat.sub_self,
            Nat.choose_zero_right, Nat.add_zero] at hsum_split ⊢
          exact hsum_split
        · have hnotle : ¬ #A ≤ k := by omega
          simp only [hnotle, hAk, ρ, ↓reduceIte, Nat.add_zero] at hsum_split ⊢
          exact hsum_split
    · rw [card_finSetSuccEquiv_true]; simp_rw [hM'_true A]; rw [hX_row A]; dsimp only [ρ]
      by_cases hAk : #A < k
      · simp only [hAk, show #A + 1 ≤ k by omega, ↓reduceIte, hD_sub,
          show k - (#A + 1) = k - #A - 1 by omega]
      · simp only [hAk, show ¬ #A + 1 ≤ k by omega, ↓reduceIte]
  · intro j
    rw [sum_finSetSucc t]
    exact (sum_congr rfl fun A _ ↦ by
      rw [hM'_false A j, hM'_true A j]; exact Nat.sub_add_cancel (hX_le_M A j)).trans (hI2 j)
  · intro v j
    refine Fin.lastCases ?_ ?_ v
    · have hlast_sum : (∑ A' : Finset (Fin (t + 1)), if Fin.last t ∈ A' then M' A' j else 0) =
          ∑ A : Finset (Fin t), X A j := by
        rw [sum_finSetSucc t]
        exact sum_congr rfl fun A _ ↦ by simp [last_mem_finSetSuccEquiv, hM'_true]
      rw [hlast_sum]
      have hcol := hX_col j
      have hR1 : D * ((a j * k) / n) ≤ ∑ A, B A j := (hI4 j).1
      have hR2 : ∑ A, B A j ≤ D * ((a j * k + n - 1) / n) := (hI4 j).2
      refine ⟨?_, ?_⟩
      · exact ((Nat.mul_div_right _ hD).symm.le.trans (Nat.div_le_div_right hR1)).trans hcol.1
      · calc
          ∑ A, X A j ≤ (∑ A, B A j + D - 1) / D := hcol.2
          _ ≤ ((D - 1) + D * ((a j * k + n - 1) / n)) / D := Nat.div_le_div_right (by omega)
          _ = (a j * k + n - 1) / n := by
            rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · intro u
      have hu_sum : (∑ A' : Finset (Fin (t + 1)), if u.castSucc ∈ A' then M' A' j else 0) =
          ∑ A : Finset (Fin t), if u ∈ A then M A j else 0 := by
        rw [sum_finSetSucc t]
        refine sum_congr rfl fun A _ ↦ ?_
        simp only [castSucc_mem_finSetSuccEquiv, hM'_false, hM'_true]
        by_cases hu : u ∈ A
        · simp only [hu, ↓reduceIte]; exact Nat.sub_add_cancel (hX_le_M A j)
        · simp [hu]
      rw [hu_sum]; exact hI3 u j
  · intro j
    have hsum_R : (∑ A' : Finset (Fin (t + 1)), (k - #A') * M' A' j) +
        (∑ A : Finset (Fin t), X A j) = ∑ A : Finset (Fin t), (k - #A) * M A j := by
      rw [sum_finSetSucc t, ← sum_add_distrib]
      refine sum_congr rfl fun A _ ↦ ?_
      rw [card_finSetSuccEquiv_false, card_finSetSuccEquiv_true, hM'_false, hM'_true]
      by_cases hAk : #A < k
      · calc
          (k - #A) * (M A j - X A j) + (k - (#A + 1)) * X A j + X A j
              = (k - #A) * (M A j - X A j) + (k - #A) * X A j := by
                rw [Nat.add_assoc, ← Nat.add_one_mul, show k - (#A + 1) + 1 = k - #A by omega]
          _ = (k - #A) * M A j := by rw [← Nat.mul_add, Nat.sub_add_cancel (hX_le_M A j)]
      · simp [hX_zero_of_ge A j (by omega), show k - #A = 0 by omega,
          show k - (#A + 1) = 0 by omega]
    rw [← hD_sub]
    exact residual_envelope_step hD hsum_R (hI4 j) (hX_col j)

/-- Inductive construction of `StageInvariant n k a t` across all stages `0 ≤ t ≤ n` (`1 ≤ n`). -/
private lemma exists_stageInvariant_of_pos {ι : Type*} [Fintype ι] {n k : ℕ} (hn : 1 ≤ n)
    (a : ι → ℕ) (hsum : ∑ j : ι, a j = n.choose k) :
    ∀ t : ℕ, t ≤ n → ∃ M : Finset (Fin t) → ι → ℕ, StageInvariant n k a t M := by
  intro t
  induction t with
  | zero =>
    intro _
    let M₀ : Finset (Fin 0) → ι → ℕ := fun _ j ↦ a j
    have huniv0 : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext A; simp only [mem_singleton]
      exact ⟨fun _ ↦ eq_empty_of_forall_notMem fun u ↦ Fin.elim0 u, fun _ ↦ mem_univ _⟩
    refine ⟨M₀, ?_, fun _ ↦ by rw [huniv0, sum_singleton], fun u ↦ Fin.elim0 u, ?_⟩
    · intro A
      have hA : A = ∅ := eq_empty_of_forall_notMem fun u ↦ Fin.elim0 u
      subst hA; simp [M₀, hsum]
    · intro j
      rw [huniv0, sum_singleton]; dsimp only [M₀]
      rw [card_empty, Nat.sub_zero, Nat.sub_zero, Nat.mul_comm k (a j)]
      exact Nat.InDivCell.refl hn (a j * k)
  | succ t ih =>
    intro ht_succ
    obtain ⟨M, hM⟩ := ih (by omega)
    exact exists_stageInvariant_succ (by omega) a hM

/-- Core equitable partition theorem on the canonical ground set `Finset.univ : Finset (Fin n)`. -/
private lemma exists_equitable_powersetCard_partition_fin {ι : Type*} [Fintype ι]
    (n : ℕ) {k : ℕ} (hk : k ≤ n) (a : ι → ℕ) (hsum : ∑ j : ι, a j = n.choose k) :
    ∃ ℬ : ι → Finset (Finset (Fin n)),
      (∀ j, ℬ j ⊆ (univ : Finset (Fin n)).powersetCard k) ∧
      (Set.univ : Set ι).PairwiseDisjoint ℬ ∧
      univ.biUnion ℬ = (univ : Finset (Fin n)).powersetCard k ∧
      (∀ j, #(ℬ j) = a j) ∧
      (1 ≤ n → ∀ (j : ι) (u : Fin n),
        (a j * k) / n ≤ (ℬ j).memberDeg u ∧
        (ℬ j).memberDeg u ≤ (a j * k + n - 1) / n) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [Nat.choose_zero_right] at hsum
    let ℬ : ι → Finset (Finset (Fin 0)) := fun j ↦ if a j = 1 then {∅} else ∅
    have ha_le : ∀ j : ι, a j ≤ 1 := fun j ↦
      hsum ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    refine ⟨ℬ, ?_, ?_, ?_, ?_, fun h1 ↦ by omega⟩
    · intro j E hE
      have hE_emp : E = ∅ := eq_empty_of_forall_notMem fun u ↦ Fin.elim0 u
      subst hE_emp; simp
    · intro j₁ _ j₂ _ hne
      change Disjoint (ℬ j₁) (ℬ j₂)
      by_cases h₁ : a j₁ = 1
      · by_cases h₂ : a j₂ = 1
        · have hpair : a j₁ + a j₂ ≤ ∑ j : ι, a j :=
            add_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j₁) (mem_univ j₂) hne
          omega
        · rw [show ℬ j₂ = ∅ by simp [ℬ, h₂]]; exact disjoint_bot_right
      · rw [show ℬ j₁ = ∅ by simp [ℬ, h₁]]; exact disjoint_bot_left
    · ext E
      have hE_emp : E = ∅ := eq_empty_of_forall_notMem fun u ↦ Fin.elim0 u
      subst hE_emp
      simp only [mem_biUnion, mem_univ, true_and, powersetCard_zero, mem_singleton, iff_true]
      have hne0 : ∃ j : ι, a j ≠ 0 := by
        by_contra! hall
        have : ∑ j : ι, a j = 0 := sum_eq_zero fun j _ ↦ hall j
        omega
      obtain ⟨j₀, hj₀⟩ := hne0
      have hj₀1 : a j₀ = 1 := by have := ha_le j₀; omega
      exact ⟨j₀, (show ℬ j₀ = {∅} by simp [ℬ, hj₀1]) ▸ mem_singleton_self _⟩
    · intro j
      by_cases h1 : a j = 1
      · simp [ℬ, h1]
      · rw [show ℬ j = ∅ by simp [ℬ, h1], card_empty]; have := ha_le j; omega
  · obtain ⟨M, hI1, hI2, hI3, _⟩ := exists_stageInvariant_of_pos hn a hsum n le_rfl
    have hsum_term : ∀ E : Finset (Fin n), ∑ j : ι, M E j = if #E = k then 1 else 0 := fun E ↦ by
      rw [hI1 E, Nat.sub_self]
      by_cases hEk : #E = k
      · simp [hEk]
      · by_cases hEle : #E ≤ k
        · simp only [hEle, hEk, ↓reduceIte]; exact Nat.choose_eq_zero_of_lt (by omega)
        · simp [hEle, hEk]
    have hM_le_one : ∀ (E : Finset (Fin n)) (j : ι), M E j ≤ 1 := fun E j ↦ by
      have hle := single_le_sum (f := fun j' ↦ M E j') (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      rw [hsum_term E] at hle; split_ifs at hle <;> omega
    let ℬ : ι → Finset (Finset (Fin n)) := fun j ↦ univ.filter fun E : Finset (Fin n) ↦ M E j = 1
    refine ⟨ℬ, ?_, ?_, ?_, ?_, ?_⟩
    · intro j E hE
      have hle : 1 ≤ ∑ j' : ι, M E j' :=
        (mem_filter.mp hE).2 ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
      rw [hsum_term E] at hle
      have hEk : #E = k := by by_contra hne; simp only [hne, ↓reduceIte] at hle; omega
      exact mem_powersetCard.mpr ⟨subset_univ E, hEk⟩
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro E hE₁ hE₂
      have hpair : M E j₁ + M E j₂ ≤ ∑ j : ι, M E j :=
        add_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j₁) (mem_univ j₂) hne
      rw [(mem_filter.mp hE₁).2, (mem_filter.mp hE₂).2, hsum_term E] at hpair
      split_ifs at hpair <;> omega
    · ext E
      simp only [mem_biUnion, mem_univ, true_and, mem_powersetCard, subset_univ, ℬ, mem_filter]
      refine ⟨fun ⟨j, hME⟩ ↦ ?_, fun hEk ↦ ?_⟩
      · have hle : 1 ≤ ∑ j' : ι, M E j' :=
          hME ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
        rw [hsum_term E] at hle
        by_contra hne; simp only [hne, ↓reduceIte] at hle; omega
      · have h1 : ∑ j : ι, M E j = 1 := by simp [hsum_term E, hEk]
        have hne0 : ∃ j : ι, M E j ≠ 0 := by
          by_contra! hall; rw [sum_eq_zero fun j _ ↦ hall j] at h1; omega
        obtain ⟨j, hj⟩ := hne0
        have := hM_le_one E j
        exact ⟨j, by omega⟩
    · intro j
      rw [card_eq_sum_ones, sum_filter]
      refine (sum_congr rfl fun E _ ↦ ?_).trans (hI2 j)
      have hle := hM_le_one E j
      by_cases h1 : M E j = 1
      · simp [h1]
      · simp [h1]; omega
    · intro _ j u
      rw [show (ℬ j).memberDeg u = ∑ E : Finset (Fin n), if u ∈ E then M E j else 0 by
        rw [memberDeg]; dsimp only [ℬ]; rw [filter_filter, card_eq_sum_ones, sum_filter]
        refine sum_congr rfl fun E _ ↦ ?_
        have hle := hM_le_one E j
        by_cases hu : u ∈ E
        · by_cases h1 : M E j = 1
          · simp [hu, h1]
          · simp [hu, h1]; omega
        · simp [hu]]
      exact hI3 u j

end BaranyaiPartitionHelpers

/-- **Baranyai's equitable hypergraph partition theorem.** For any finite ground set `S`,
uniformity `k ≤ #S`, finite index type `ι`, and block sizes `a : ι → ℕ` with
`∑ j, a j = (#S).choose k`, the complete `k`-uniform hypergraph `S.powersetCard k` partitions into
pairwise-disjoint subfamilies `ℬ j ⊆ S.powersetCard k` of exact cardinalities `#(ℬ j) = a j` such
that whenever `1 ≤ #S`, every vertex `x ∈ S` and every index `j : ι` satisfy
`(a j * k) / #S ≤ (ℬ j).memberDeg x ≤ (a j * k + #S - 1) / #S`. -/
theorem exists_equitable_powersetCard_partition {α ι : Type*} [DecidableEq α] [Fintype ι]
    (S : Finset α) {k : ℕ} (hk : k ≤ #S) (a : ι → ℕ)
    (hsum : ∑ j : ι, a j = (#S).choose k) :
    ∃ ℬ : ι → Finset (Finset α),
      (∀ j, ℬ j ⊆ S.powersetCard k) ∧
      (Set.univ : Set ι).PairwiseDisjoint ℬ ∧
      univ.biUnion ℬ = S.powersetCard k ∧
      (∀ j, #(ℬ j) = a j) ∧
      (1 ≤ #S → ∀ j, ∀ x ∈ S,
        (a j * k) / #S ≤ (ℬ j).memberDeg x ∧
        (ℬ j).memberDeg x ≤ (a j * k + #S - 1) / #S) := by
  let e : Fin #S ≃ S := S.equivFin.symm
  let f : Fin #S ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have huniv_map : (univ : Finset (Fin #S)).map f = S := by
    ext x
    simp only [mem_map, mem_univ, true_and, f, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hpow_map :
      S.powersetCard k =
        ((univ : Finset (Fin #S)).powersetCard k).map (mapEmbedding f).toEmbedding :=
    (congrArg (fun T : Finset α ↦ T.powersetCard k) huniv_map.symm).trans
      (powersetCard_map f k univ)
  obtain ⟨ℬ₀, hsub₀, hdisj₀, hcov₀, hcard₀, hdeg₀⟩ :=
    exists_equitable_powersetCard_partition_fin #S hk a hsum
  let ℬ : ι → Finset (Finset α) := fun j ↦ (ℬ₀ j).map (mapEmbedding f).toEmbedding
  refine ⟨ℬ, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [hpow_map]; exact map_subset_map.mpr (hsub₀ j)
  · intro j₁ hj₁ j₂ hj₂ hne
    exact disjoint_map (mapEmbedding f).toEmbedding |>.mpr (hdisj₀ hj₁ hj₂ hne)
  · ext E
    rw [hpow_map, ← hcov₀]
    simp only [ℬ, mem_biUnion, mem_univ, true_and, mem_map, RelEmbedding.coe_toEmbedding,
      mapEmbedding_apply]
    exact ⟨fun ⟨j, A, hA, hEA⟩ ↦ ⟨A, ⟨j, hA⟩, hEA⟩,
      fun ⟨A, ⟨j, hA⟩, hEA⟩ ↦ ⟨j, A, hA, hEA⟩⟩
  · intro j; rw [card_map, hcard₀ j]
  · intro hS1 j x hx
    let u : Fin #S := e.symm ⟨x, hx⟩
    have hfu : f u = x := by simp [f, u]
    rw [← hfu, memberDeg_map]
    exact hdeg₀ hS1 j u

/-! ### 3. Baranyai's `1`-Factorization Theorem and Coverage-Optimal Block Partitions -/

/-- **Baranyai's `1`-factorization theorem.** Let `S` be a nonempty finite ground set (`1 ≤ #S`)
and let `1 ≤ k` be a divisor of `#S`. Put `p = (#S - 1).choose (k - 1)`. Then
`(#S).choose k = p * (#S / k)`, and `S.powersetCard k` decomposes into `p` pairwise-disjoint
`1`-factors `ℳ j` (`j : Fin p`), each of cardinality `#S / k` consisting of pairwise-disjoint
`k`-subsets whose union is `S`. -/
theorem exists_oneFactorization_powersetCard {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : 1 ≤ #S) {k : ℕ} (hk : 1 ≤ k) (hdvd : k ∣ #S) :
    (#S).choose k = (#S - 1).choose (k - 1) * (#S / k) ∧
    ∃ ℳ : Fin ((#S - 1).choose (k - 1)) → Finset (Finset α),
      (∀ j, ℳ j ⊆ S.powersetCard k) ∧
      (Set.univ : Set (Fin ((#S - 1).choose (k - 1)))).PairwiseDisjoint ℳ ∧
      univ.biUnion ℳ = S.powersetCard k ∧
      (∀ j, #(ℳ j) = #S / k) ∧
      (∀ j, IsOneFactor S (ℳ j)) ∧
      (∀ j, (ℳ j).IsMatching) ∧
      (∀ j, (ℳ j).biUnion id = S) := by
  let n := #S
  let p := (n - 1).choose (k - 1)
  let m := n / k
  have hkle : k ≤ n := Nat.le_of_dvd hS hdvd
  have hmk : m * k = n := Nat.div_mul_cancel hdvd
  have hchoose : n.choose k = p * m := by
    have habs : n * p = n.choose k * k := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [show (n - 1) + 1 = n by omega, show (k - 1) + 1 = k by omega] at h
      exact h
    have hmul : n.choose k * k = (p * m) * k := by
      rw [← habs, ← hmk, Nat.mul_right_comm, Nat.mul_comm m p]
    exact Nat.eq_of_mul_eq_mul_right hk hmul
  refine ⟨hchoose, ?_⟩
  have hsum_a : ∑ _j : Fin p, m = n.choose k := by simp [hchoose]
  obtain ⟨ℳ, hsub, hdisj, hcov, hcard, hdeg⟩ :=
    exists_equitable_powersetCard_partition S hkle (fun _ : Fin p ↦ m) hsum_a
  have hone : ∀ j : Fin p, IsOneFactor S (ℳ j) := fun j ↦ by
    refine ⟨fun E hE ↦ mem_powerset.mpr (mem_powersetCard.mp (hsub j hE)).1, fun x hx ↦ ?_⟩
    have hbounds := hdeg hS j x hx
    change (m * k) / n ≤ (ℳ j).memberDeg x ∧ (ℳ j).memberDeg x ≤ (m * k + n - 1) / n at hbounds
    rw [hmk, Nat.div_self hS, show (n + n - 1) / n = 1 by
      rw [show n + n - 1 = (n - 1) + n * 1 by omega, Nat.add_mul_div_left _ _ hS,
        Nat.div_eq_of_lt (by omega), Nat.zero_add]] at hbounds
    omega
  exact ⟨ℳ, hsub, hdisj, hcov, hcard, hone,
    fun j ↦ (isOneFactor_iff_isMatching_and_biUnion_eq.mp (hone j)).1,
    fun j ↦ (isOneFactor_iff_isMatching_and_biUnion_eq.mp (hone j)).2⟩

/-- Necessary and sufficient divisibility criterion for the existence of a `k`-uniform `1`-factor
on `S` (`1 ≤ k`): `S.powersetCard k` contains a `1`-factor on `S` if and only if `k ∣ #S`. -/
theorem exists_isOneFactor_powersetCard_iff_dvd {α : Type*} [DecidableEq α]
    (S : Finset α) {k : ℕ} (hk : 1 ≤ k) :
    (∃ ℬ, ℬ ⊆ S.powersetCard k ∧ IsOneFactor S ℬ) ↔ k ∣ #S := by
  constructor
  · rintro ⟨ℬ, hℬ, hone⟩
    exact (hone.dvd_card_and_card_eq_div hk hℬ).1
  · intro hdvd
    rcases eq_empty_or_nonempty S with rfl | hSne
    · exact ⟨∅, empty_subset _, by simp⟩
    · have hS : 1 ≤ #S := card_pos.mpr hSne
      obtain ⟨_, ℳ, hsub, _, _, _, hone, _, _⟩ :=
        exists_oneFactorization_powersetCard S hS hk hdvd
      have hkle : k ≤ #S := Nat.le_of_dvd hS hdvd
      have hp : 0 < (#S - 1).choose (k - 1) := Nat.choose_pos (by omega)
      exact ⟨ℳ ⟨0, hp⟩, hsub ⟨0, hp⟩, hone ⟨0, hp⟩⟩

/-- **Coverage-optimal block partition.** For any finite ground set `S`, uniformity `r ≤ #S`, and
positive block size `1 ≤ l`, put `c = ((#S).choose r) / l`. Then `S.powersetCard r` decomposes into
`c` pairwise-disjoint full blocks `ℬ : Fin c → Finset (Finset α)` of size `l` together with a
disjoint remainder block `ℛ ⊆ S.powersetCard r` of size `(#S).choose r - c * l < l` such that
every full block covers exactly `min #S (l * r)` vertices, forming a matching whenever `l * r ≤ #S`
and a vertex cover of `S` whenever `#S ≤ l * r` (`1 ≤ #S`). -/
theorem exists_coverage_powersetCard_blocks {α : Type*} [DecidableEq α]
    (S : Finset α) {r l : ℕ} (hr : r ≤ #S) (hl : 1 ≤ l) :
    ∃ (ℬ : Fin (((#S).choose r) / l) → Finset (Finset α)) (ℛ : Finset (Finset α)),
      (∀ j, ℬ j ⊆ S.powersetCard r) ∧
      ℛ ⊆ S.powersetCard r ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (ℬ j₁) (ℬ j₂)) ∧
      (∀ j, Disjoint (ℬ j) ℛ) ∧
      univ.biUnion ℬ ∪ ℛ = S.powersetCard r ∧
      (∀ j, #(ℬ j) = l) ∧
      #ℛ = (#S).choose r - (((#S).choose r) / l) * l ∧
      #ℛ < l ∧
      (∀ j, min #S (l * r) ≤ #((ℬ j).biUnion id)) ∧
      (∀ j, #((ℬ j).biUnion id) = min #S (l * r)) ∧
      (1 ≤ #S → ∀ j,
        (l * r ≤ #S → (ℬ j).IsMatching) ∧
        (#S ≤ l * r → (ℬ j).biUnion id = S)) := by
  let N := (#S).choose r
  let c := N / l
  let q := N - c * l
  have hcl : c * l + q = N := Nat.add_sub_of_le (Nat.div_mul_le_self N l)
  have hq_lt : q < l := by
    dsimp only [q, c]
    have hdiv := Nat.div_add_mod N l
    have hmod := Nat.mod_lt N hl
    have hcomm := Nat.mul_comm l (N / l)
    omega
  let a : Option (Fin c) → ℕ
    | some _ => l
    | none => q
  have hsum_a : ∑ x : Option (Fin c), a x = N := by
    rw [Fintype.sum_option]
    simp [a, Nat.add_comm, hcl]
  obtain ⟨ℱ, hsubℱ, hdisjℱ, hcovℱ, hcardℱ, hdegℱ⟩ :=
    exists_equitable_powersetCard_partition S hr a hsum_a
  let ℬ : Fin c → Finset (Finset α) := fun j ↦ ℱ (some j)
  let ℛ : Finset (Finset α) := ℱ none
  have hsubℬ : ∀ j : Fin c, ℬ j ⊆ S.powersetCard r := fun j ↦ hsubℱ (some j)
  have hcardℬ : ∀ j : Fin c, #(ℬ j) = l := fun j ↦ hcardℱ (some j)
  have hcardℛ : #ℛ = q := hcardℱ none
  have hmatch_cov :
      1 ≤ #S → ∀ j : Fin c,
        (l * r ≤ #S → (ℬ j).IsMatching) ∧ (#S ≤ l * r → (ℬ j).biUnion id = S) := by
    intro hS1 j
    refine ⟨fun hlr ↦ ?_, fun hSlr ↦ ?_⟩
    · rw [← forall_memberDeg_le_one_iff_isMatching (hsubℬ j)]
      intro x hx
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · have hdeg0 : (ℬ j).memberDeg x = 0 := by
          rw [memberDeg_eq_zero_iff, mem_biUnion]
          rintro ⟨E, hE, hxE⟩
          rw [card_eq_zero.mp (mem_powersetCard.mp (hsubℬ j hE)).2] at hxE
          exact notMem_empty x hxE
        omega
      · have hhi : (ℬ j).memberDeg x ≤ (l * r + #S - 1) / #S := (hdegℱ hS1 (some j) x hx).2
        calc
          (ℬ j).memberDeg x ≤ (l * r + #S - 1) / #S := hhi
          _ ≤ ((#S - 1) + #S * 1) / #S := Nat.div_le_div_right (by omega)
          _ = (#S - 1) / #S + 1 := Nat.add_mul_div_left _ _ hS1
          _ = 1 := by rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
    · ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases mem_biUnion.mp hx with ⟨E, hE, hxE⟩
        exact (mem_powersetCard.mp (hsubℬ j hE)).1 hxE
      · have hlo : (l * r) / #S ≤ (ℬ j).memberDeg x := (hdegℱ hS1 (some j) x hx).1
        have h1 : 1 ≤ (l * r) / #S := (Nat.div_self hS1).symm ▸ Nat.div_le_div_right hSlr
        exact memberDeg_pos_iff.mp (lt_of_lt_of_le Nat.zero_lt_one (h1.trans hlo))
  have hcard_union : ∀ j : Fin c, #((ℬ j).biUnion id) = min #S (l * r) := by
    intro j
    rcases eq_empty_or_nonempty S with rfl | hSne
    · have hr0 : r = 0 := by simpa using hr
      subst hr0
      have hemp : (ℬ j).biUnion id = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
        rcases mem_biUnion.mp hx with ⟨E, hE, hxE⟩
        exact notMem_empty x ((mem_powersetCard.mp (hsubℬ j hE)).1 hxE)
      simp [hemp]
    · have hS1 : 1 ≤ #S := card_pos.mpr hSne
      rcases le_total (l * r) #S with hlr | hSlr
      · rw [((hmatch_cov hS1 j).1 hlr).card_biUnion_eq_mul_card (hsubℬ j), hcardℬ j,
          Nat.mul_comm r l, min_eq_right hlr]
      · rw [(hmatch_cov hS1 j).2 hSlr, min_eq_left hSlr]
  refine ⟨ℬ, ℛ, hsubℬ, hsubℱ none, ?_, ?_, ?_, hcardℬ, hcardℛ, hcardℛ.symm ▸ hq_lt,
    fun j ↦ (hcard_union j).ge, hcard_union, hmatch_cov⟩
  · intro j₁ j₂ hne
    exact hdisjℱ (Set.mem_univ (some j₁)) (Set.mem_univ (some j₂)) (by simp [hne])
  · intro j
    exact hdisjℱ (Set.mem_univ (some j)) (Set.mem_univ none) (by simp)
  · ext E
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    rw [← hcovℱ, mem_biUnion]
    simp only [mem_univ, true_and, Option.exists]
    exact or_comm

/-! ### 4. Concrete Witnesses and Boundary Sharpness -/

/-- Concrete `1`-factorization witness for `K_4`: `(Finset.univ : Finset (Fin 4)).powersetCard 2`
of cardinality `6` decomposes into `3` pairwise-disjoint `1`-factors of cardinality `2`. -/
theorem exists_oneFactorization_fin_four_two :
    ∃ ℳ : Fin 3 → Finset (Finset (Fin 4)),
      (∀ j, ℳ j ⊆ (univ : Finset (Fin 4)).powersetCard 2) ∧
      (Set.univ : Set (Fin 3)).PairwiseDisjoint ℳ ∧
      univ.biUnion ℳ = (univ : Finset (Fin 4)).powersetCard 2 ∧
      (∀ j, #(ℳ j) = 2) ∧
      (∀ j, IsOneFactor (univ : Finset (Fin 4)) (ℳ j)) := by
  have hcardS : #(univ : Finset (Fin 4)) = 4 := by rw [card_univ, Fintype.card_fin]
  obtain ⟨_, ℳ, hsub, hdisj, hcov, hcard, hone, _, _⟩ :=
    exists_oneFactorization_powersetCard (univ : Finset (Fin 4)) (by omega)
      (by decide : 1 ≤ 2) (by omega)
  let e : Fin 3 ≃ Fin ((#(univ : Finset (Fin 4)) - 1).choose (2 - 1)) :=
    finCongr (by rw [hcardS]; decide)
  have hbi : univ.biUnion (fun j ↦ ℳ (e j)) = univ.biUnion ℳ := by
    ext E; simp only [mem_biUnion, mem_univ, true_and]; exact e.exists_congr_left
  refine ⟨fun j ↦ ℳ (e j), fun j ↦ hsub (e j),
    fun _ _ _ _ hne ↦ hdisj (Set.mem_univ _) (Set.mem_univ _) (e.injective.ne hne),
    by rw [hbi, hcov], fun j ↦ by rw [hcard (e j), hcardS], fun j ↦ hone (e j)⟩

/-- Concrete non-divisible block-coverage witness on `(Finset.univ : Finset (Fin 7))` with `r = 3`
and `l = 2`: the `35` triples partition into `17` pairwise-disjoint matchings of size `2` (each
covering `6` vertices) and a disjoint singleton remainder block `ℛ` of size `1`. -/
theorem exists_coverage_powersetCard_blocks_fin_seven_three :
    ∃ (ℬ : Fin 17 → Finset (Finset (Fin 7))) (ℛ : Finset (Finset (Fin 7))),
      (∀ j, ℬ j ⊆ (univ : Finset (Fin 7)).powersetCard 3) ∧
      ℛ ⊆ (univ : Finset (Fin 7)).powersetCard 3 ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (ℬ j₁) (ℬ j₂)) ∧
      (∀ j, Disjoint (ℬ j) ℛ) ∧
      univ.biUnion ℬ ∪ ℛ = (univ : Finset (Fin 7)).powersetCard 3 ∧
      (∀ j, #(ℬ j) = 2 ∧ (ℬ j).IsMatching ∧ #((ℬ j).biUnion id) = 6) ∧
      #ℛ = 1 := by
  have hcardS : #(univ : Finset (Fin 7)) = 7 := by rw [card_univ, Fintype.card_fin]
  obtain ⟨ℬ, ℛ, hsubℬ, hsubℛ, hdisj, hdisjℛ, hcov, hcardℬ, hcardℛ, _, _, hunion, hmc⟩ :=
    exists_coverage_powersetCard_blocks (univ : Finset (Fin 7)) (r := 3) (by omega)
      (by decide : 1 ≤ 2)
  let e : Fin 17 ≃ Fin (((#(univ : Finset (Fin 7))).choose 3) / 2) :=
    finCongr (by rw [hcardS]; decide)
  have hbi : univ.biUnion (fun j ↦ ℬ (e j)) = univ.biUnion ℬ := by
    ext E; simp only [mem_biUnion, mem_univ, true_and]; exact e.exists_congr_left
  refine ⟨fun j ↦ ℬ (e j), ℛ, fun j ↦ hsubℬ (e j), hsubℛ,
    fun _ _ hne ↦ hdisj (e.injective.ne hne), fun j ↦ hdisjℛ (e j), by rw [hbi, hcov], ?_, ?_⟩
  · intro j
    exact ⟨hcardℬ (e j), (hmc (by omega) (e j)).1 (by omega), by rw [hunion (e j), hcardS]; decide⟩
  · rw [hcardℛ, hcardS]; decide

/-- Sharpness of the `1 ≤ k` guard in `IsOneFactor.dvd_card_and_card_eq_div`: at `k = 0` on
`S = ∅ : Finset (Fin 0)`, `ℬ = {∅} ⊆ S.powersetCard 0` is a `1`-factor on `S`, yet
`#ℬ = 1 ≠ 0 = #S / 0`. -/
theorem exists_isOneFactor_card_ne_div_at_zero :
    ∃ (S : Finset (Fin 0)) (ℬ : Finset (Finset (Fin 0))),
      ℬ ⊆ S.powersetCard 0 ∧ IsOneFactor S ℬ ∧ #ℬ ≠ #S / 0 :=
  ⟨∅, {∅}, by simp, by simp, by simp⟩

end Finset
