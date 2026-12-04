module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import PaperLib.Combinatorics.LatinSquare.Basic
public import PaperLib.Combinatorics.LatinSquare.CriticalSet
public import PaperLib.Combinatorics.LatinSquare.Interchange
public import PaperLib.Combinatorics.LatinSquare.LatinTrade
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Partial Steiner Triple Systems, Steiner Trades, and Partial Steiner Latin Squares

This module develops the combinatorial theory of partial Steiner triple systems, mutually
balanced collections of triples, Steiner trades, minimal Steiner trades, and the associated
totally symmetric partial Latin squares.

## Main Definitions

- `SteinerTrade.IsPartialSteinerTriple`: a finite collection of `3`-element blocks in which
  every unordered pair of distinct points lies in at most one block.
- `SteinerTrade.replicationNumber`: the number of blocks containing a given point.
- `SteinerTrade.coveredPairs`: the finset of `2`-element subsets covered by a collection of blocks.
- `SteinerTrade.IsMutuallyBalanced`: two partial Steiner triple systems of equal cardinality
  covering the exact same `2`-element subsets.
- `SteinerTrade.volume` and `SteinerTrade.foundation`: the block count and point support of a
  collection of blocks.
- `SteinerTrade.IsSteinerTrade` and `SteinerTrade.IsMinimalSteinerTrade`: nonempty disjoint
  mutually balanced partial Steiner triple systems and minimal ones under block removal.
- `SteinerTrade.partialSteinerLatinSquare`: the totally symmetric partial Latin square induced
  by a partial Steiner triple system.
- `SteinerTrade.paschTradeLeft` and `SteinerTrade.paschTradeRight`: the canonical volume-`4`
  Pasch trade on `Fin 6`.

## Main Results

- `SteinerTrade.sum_replicationNumber_eq_three_mul_card`: double counting of point-block
  incidences in a partial Steiner triple system.
- `SteinerTrade.card_coveredPairs_eq_three_mul_card` and
  `SteinerTrade.isSteinerTriple_iff_card_eq`: pair-counting characterization of complete Steiner
  triple systems among partial ones.
- `SteinerTrade.IsMutuallyBalanced.replicationNumber_eq` and
  `SteinerTrade.IsMutuallyBalanced.foundation_eq`: mutually balanced systems agree in point
  replication numbers and foundation.
- `SteinerTrade.IsSteinerTrade.two_le_replicationNumber` and
  `SteinerTrade.IsSteinerTrade.four_le_volume`: every point in the foundation of a Steiner trade
  has replication number at least `2`, and every Steiner trade has volume at least `4`.
- `SteinerTrade.IsSteinerTrade.isMinimalSteinerTrade_of_volume_eq_four`: every volume-`4`
  Steiner trade is minimal.
- `SteinerTrade.IsPartialSteinerTriple.isPartialLatinSquare_partialSteinerLatinSquare`,
  `SteinerTrade.IsPartialSteinerTriple.isTotallySymmetricPartial_partialSteinerLatinSquare`, and
  `SteinerTrade.IsPartialSteinerTriple.filledCellCount_partialSteinerLatinSquare`: structural
  properties of the partial Steiner Latin square.

All proofs use standard Lean axioms.
-/

public section

namespace SteinerTrade

/-! ### Partial Steiner Triple Systems -/

/-- A finite collection of blocks on `V` is a *partial Steiner triple system* if every block has
cardinality `3` and every pair of distinct points lies in at most one block. -/
def IsPartialSteinerTriple {V : Type*} (blocks : Finset (Finset V)) : Prop :=
  (∀ b ∈ blocks, b.card = 3) ∧
    ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, ∀ x y : V,
      x ≠ y → x ∈ b₁ → y ∈ b₁ → x ∈ b₂ → y ∈ b₂ → b₁ = b₂

/-- Definitional unfolding of `IsPartialSteinerTriple`. -/
lemma isPartialSteinerTriple_def {V : Type*} (blocks : Finset (Finset V)) :
    IsPartialSteinerTriple blocks =
      ((∀ b ∈ blocks, b.card = 3) ∧
        ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, ∀ x y : V,
          x ≠ y → x ∈ b₁ → y ∈ b₁ → x ∈ b₂ → y ∈ b₂ → b₁ = b₂) := by rfl

/-- Characterization of `IsPartialSteinerTriple`. -/
lemma isPartialSteinerTriple_iff {V : Type*} {blocks : Finset (Finset V)} :
    IsPartialSteinerTriple blocks ↔
      (∀ b ∈ blocks, b.card = 3) ∧
        ∀ b₁ ∈ blocks, ∀ b₂ ∈ blocks, ∀ x y : V,
          x ≠ y → x ∈ b₁ → y ∈ b₁ → x ∈ b₂ → y ∈ b₂ → b₁ = b₂ := by rfl

/-- Every complete Steiner triple system is a partial Steiner triple system. -/
theorem IsSteinerTriple.isPartialSteinerTriple {V : Type*} {blocks : Finset (Finset V)}
    (h : IsSteinerTriple blocks) : IsPartialSteinerTriple blocks := by
  refine ⟨fun b hb ↦ h.card_eq_three b hb, fun b₁ hb₁ b₂ hb₂ x y hxy hx₁ hy₁ hx₂ hy₂ ↦ ?_⟩
  exact SteinerTriple.eq_of_mem_of_mem (hS := h) hb₁ hb₂ hxy hx₁ hy₁ hx₂ hy₂

/-- Any subcollection of blocks of a partial Steiner triple system is again a partial Steiner
triple system. -/
theorem IsPartialSteinerTriple.subset {V : Type*} {S blocks : Finset (Finset V)}
    (h : IsPartialSteinerTriple blocks) (hS : S ⊆ blocks) : IsPartialSteinerTriple S :=
  ⟨fun b hb ↦ h.1 b (hS hb),
    fun b₁ hb₁ b₂ hb₂ x y hxy hx₁ hy₁ hx₂ hy₂ ↦
      h.2 b₁ (hS hb₁) b₂ (hS hb₂) x y hxy hx₁ hy₁ hx₂ hy₂⟩

/-- The empty collection of blocks is a partial Steiner triple system. -/
theorem isPartialSteinerTriple_empty {V : Type*} :
    IsPartialSteinerTriple (∅ : Finset (Finset V)) := by
  simp [isPartialSteinerTriple_iff]

/-- The *replication number* of a point `x` in `blocks` is the number of blocks containing `x`. -/
def replicationNumber {V : Type*} [DecidableEq V] (blocks : Finset (Finset V)) (x : V) : ℕ :=
  (SteinerTriple.blocksContaining blocks x).card

/-- Definitional unfolding of `replicationNumber`. -/
lemma replicationNumber_def {V : Type*} [DecidableEq V] (blocks : Finset (Finset V)) (x : V) :
    replicationNumber blocks x = (SteinerTriple.blocksContaining blocks x).card := by rfl

/-- Expressing `replicationNumber` directly as the cardinality of a filtered block finset. -/
lemma replicationNumber_eq_card_filter {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (x : V) :
    replicationNumber blocks x = (blocks.filter (x ∈ ·)).card := by
  rw [replicationNumber_def, SteinerTriple.blocksContaining_def]

/-- Double counting of incidences: in a partial Steiner triple system on a finite point set, the
sum of all replication numbers equals `3 * blocks.card`. -/
theorem sum_replicationNumber_eq_three_mul_card {V : Type*} [Fintype V] [DecidableEq V]
    {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks) :
    ∑ x : V, replicationNumber blocks x = 3 * blocks.card := by
  have hsum :
      ∑ x : V, replicationNumber blocks x =
        ∑ b ∈ blocks, (Finset.univ.filter (· ∈ b)).card := by
    simp_rw [replicationNumber_eq_card_filter, Finset.card_filter]
    exact Finset.sum_comm
  rw [hsum]
  calc
    ∑ b ∈ blocks, (Finset.univ.filter (· ∈ b)).card
      = ∑ b ∈ blocks, b.card := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hfil : Finset.univ.filter (· ∈ b) = b := by
            ext x
            simp
          rw [hfil]
    _ = ∑ _b ∈ blocks, 3 := Finset.sum_congr rfl fun b hb ↦ h.1 b hb
    _ = 3 * blocks.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Covered Pairs and Mutual Balance -/

/-- The finset of unordered `2`-element subsets covered by at least one block in `blocks`. -/
def coveredPairs {V : Type*} [DecidableEq V] (blocks : Finset (Finset V)) : Finset (Finset V) :=
  blocks.biUnion fun b ↦ b.powersetCard 2

/-- Definitional unfolding of `coveredPairs`. -/
lemma coveredPairs_def {V : Type*} [DecidableEq V] (blocks : Finset (Finset V)) :
    coveredPairs blocks = blocks.biUnion fun b ↦ b.powersetCard 2 := by rfl

/-- Membership characterization for `coveredPairs`. -/
@[simp]
lemma mem_coveredPairs_iff {V : Type*} [DecidableEq V] {blocks : Finset (Finset V)}
    {p : Finset V} :
    p ∈ coveredPairs blocks ↔ ∃ b ∈ blocks, p ⊆ b ∧ p.card = 2 := by
  simp [coveredPairs_def, Finset.mem_biUnion, Finset.mem_powersetCard]

/-- A pair `{x, y}` belongs to `coveredPairs blocks` if and only if `x ≠ y` and some block of
`blocks` contains both `x` and `y`. -/
lemma pair_mem_coveredPairs_iff {V : Type*} [DecidableEq V] {blocks : Finset (Finset V)}
    {x y : V} :
    ({x, y} : Finset V) ∈ coveredPairs blocks ↔ x ≠ y ∧ ∃ b ∈ blocks, x ∈ b ∧ y ∈ b := by
  rw [mem_coveredPairs_iff]
  constructor
  · rintro ⟨b, hb, hsub, hcard⟩
    have hxy : x ≠ y := by
      intro heq
      subst heq
      simp at hcard
    exact ⟨hxy, b, hb, hsub (by simp), hsub (by simp)⟩
  · rintro ⟨hxy, b, hb, hx, hy⟩
    refine ⟨b, hb, ?_, Finset.card_pair hxy⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

private lemma pairwiseDisjoint_powersetCard_two {V : Type*}
    {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks) :
    (blocks : Set (Finset V)).PairwiseDisjoint (fun b ↦ b.powersetCard 2) := by
  classical
  intro b₁ hb₁ b₂ hb₂ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [Finset.mem_powersetCard] at hp₁ hp₂
  rcases Finset.card_eq_two.mp hp₁.2 with ⟨x, y, hxy, rfl⟩
  have hx₁ : x ∈ b₁ := hp₁.1 (by simp)
  have hy₁ : y ∈ b₁ := hp₁.1 (by simp)
  have hx₂ : x ∈ b₂ := hp₂.1 (by simp)
  have hy₂ : y ∈ b₂ := hp₂.1 (by simp)
  exact hne (h.2 b₁ hb₁ b₂ hb₂ x y hxy hx₁ hy₁ hx₂ hy₂)

/-- Every block of a partial Steiner triple system covers `3` distinct pairs, and distinct blocks
cover disjoint sets of pairs, so `(coveredPairs blocks).card = 3 * blocks.card`. -/
theorem card_coveredPairs_eq_three_mul_card {V : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks) :
    (coveredPairs blocks).card = 3 * blocks.card := by
  rw [coveredPairs_def, Finset.card_biUnion (pairwiseDisjoint_powersetCard_two h)]
  calc
    ∑ b ∈ blocks, (b.powersetCard 2).card
      = ∑ b ∈ blocks, b.card.choose 2 := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.card_powersetCard 2 b
    _ = ∑ _b ∈ blocks, (3 : ℕ).choose 2 := by
          refine Finset.sum_congr rfl fun b hb ↦ by rw [h.1 b hb]
    _ = 3 * blocks.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
          norm_num

/-- A partial Steiner triple system on a finite point set is a complete Steiner triple system if
and only if `6 * blocks.card = Fintype.card V * (Fintype.card V - 1)`. -/
theorem isSteinerTriple_iff_card_eq {V : Type*} [Fintype V]
    {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks) :
    IsSteinerTriple blocks ↔ 6 * blocks.card = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have htwo_choose : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd]
  constructor
  · intro hS
    have h3 : 3 * blocks.card = (Fintype.card V).choose 2 :=
      SteinerTriple.three_mul_card_blocks (X := V) blocks
    omega
  · intro hcard
    have hsub : coveredPairs blocks ⊆ (Finset.univ : Finset V).powersetCard 2 := by
      intro p hp
      rw [mem_coveredPairs_iff] at hp
      rcases hp with ⟨_, _, _, hp2⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ p, hp2⟩
    have hcov_card :
        ((Finset.univ : Finset V).powersetCard 2).card ≤ (coveredPairs blocks).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, card_coveredPairs_eq_three_mul_card h]
      omega
    have hcov_eq : coveredPairs blocks = (Finset.univ : Finset V).powersetCard 2 :=
      Finset.eq_of_subset_of_card_le hsub hcov_card
    refine ⟨h.1, fun x y hxy ↦ ?_⟩
    have hpair_mem : ({x, y} : Finset V) ∈ coveredPairs blocks := by
      rw [hcov_eq, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hxy⟩
    rcases (pair_mem_coveredPairs_iff.mp hpair_mem).2 with ⟨b, hb, hx, hy⟩
    refine ⟨b, ⟨hb, hx, hy⟩, fun b' ⟨hb', hx', hy'⟩ ↦ ?_⟩
    exact h.2 b' hb' b hb x y hxy hx' hy' hx hy

/-- Two collections of blocks `T` and `T'` are *mutually balanced* if both are partial Steiner
triple systems of the same cardinality covering the same `2`-element subsets. -/
def IsMutuallyBalanced {V : Type*} [DecidableEq V] (T T' : Finset (Finset V)) : Prop :=
  IsPartialSteinerTriple T ∧ IsPartialSteinerTriple T' ∧
    T.card = T'.card ∧ coveredPairs T = coveredPairs T'

/-- Definitional unfolding of `IsMutuallyBalanced`. -/
lemma isMutuallyBalanced_def {V : Type*} [DecidableEq V] (T T' : Finset (Finset V)) :
    IsMutuallyBalanced T T' =
      (IsPartialSteinerTriple T ∧ IsPartialSteinerTriple T' ∧
        T.card = T'.card ∧ coveredPairs T = coveredPairs T') := by rfl

/-- Characterization of `IsMutuallyBalanced`. -/
lemma isMutuallyBalanced_iff {V : Type*} [DecidableEq V] {T T' : Finset (Finset V)} :
    IsMutuallyBalanced T T' ↔
      IsPartialSteinerTriple T ∧ IsPartialSteinerTriple T' ∧
        T.card = T'.card ∧ coveredPairs T = coveredPairs T' := by rfl

/-- Reflexivity of mutual balance on partial Steiner triple systems. -/
theorem IsMutuallyBalanced.refl {V : Type*} [DecidableEq V] {T : Finset (Finset V)}
    (h : IsPartialSteinerTriple T) : IsMutuallyBalanced T T :=
  ⟨h, h, rfl, rfl⟩

/-- Symmetry of mutual balance. -/
theorem IsMutuallyBalanced.symm {V : Type*} [DecidableEq V] {T T' : Finset (Finset V)}
    (h : IsMutuallyBalanced T T') : IsMutuallyBalanced T' T :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Transitivity of mutual balance. -/
theorem IsMutuallyBalanced.trans {V : Type*} [DecidableEq V] {T₁ T₂ T₃ : Finset (Finset V)}
    (h₁₂ : IsMutuallyBalanced T₁ T₂) (h₂₃ : IsMutuallyBalanced T₂ T₃) :
    IsMutuallyBalanced T₁ T₃ :=
  ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.trans h₂₃.2.2.2⟩

/-- Two partial Steiner triple systems covering the same pairs automatically have the same
cardinality and are therefore mutually balanced. -/
theorem isMutuallyBalanced_of_coveredPairs_eq {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (hT : IsPartialSteinerTriple T) (hT' : IsPartialSteinerTriple T')
    (hcov : coveredPairs T = coveredPairs T') : IsMutuallyBalanced T T' := by
  refine ⟨hT, hT', ?_, hcov⟩
  have h1 := card_coveredPairs_eq_three_mul_card hT
  have h2 := card_coveredPairs_eq_three_mul_card hT'
  rw [hcov] at h1
  omega

private lemma card_coveredPairs_filter_mem {V : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks) (x : V) :
    ((coveredPairs blocks).filter (x ∈ ·)).card = 2 * replicationNumber blocks x := by
  have hbi :
      (coveredPairs blocks).filter (x ∈ ·) =
        (SteinerTriple.blocksContaining blocks x).biUnion
          (fun b ↦ (b.powersetCard 2).filter (x ∈ ·)) := by
    ext p
    simp only [Finset.mem_filter, mem_coveredPairs_iff, Finset.mem_biUnion,
      SteinerTriple.mem_blocksContaining, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨b, hb, hpb, hp2⟩, hxp⟩
      exact ⟨b, ⟨hb, hpb hxp⟩, ⟨hpb, hp2⟩, hxp⟩
    · rintro ⟨b, ⟨hb, _⟩, ⟨hpb, hp2⟩, hxp⟩
      exact ⟨⟨b, hb, hpb, hp2⟩, hxp⟩
  have hdisj :
      ((SteinerTriple.blocksContaining blocks x : Set (Finset V))).PairwiseDisjoint
        (fun b ↦ (b.powersetCard 2).filter (x ∈ ·)) := by
    intro b₁ hb₁ b₂ hb₂ hne
    have hpair := pairwiseDisjoint_powersetCard_two h
      (SteinerTriple.mem_blocksContaining.mp hb₁).1
      (SteinerTriple.mem_blocksContaining.mp hb₂).1 hne
    exact hpair.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hbi, Finset.card_biUnion hdisj]
  have hterm :
      ∀ b ∈ SteinerTriple.blocksContaining blocks x,
        ((b.powersetCard 2).filter (x ∈ ·)).card = 2 := by
    intro b hb
    rcases SteinerTriple.mem_blocksContaining.mp hb with ⟨hb_mem, hxb⟩
    have heq :
        (b.powersetCard 2).filter (x ∈ ·) = (b.erase x).image (fun y ↦ ({x, y} : Finset V)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hpb, hp2⟩, hxp⟩
        rcases Finset.card_eq_two.mp hp2 with ⟨u, v, huv, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
        rcases hxp with rfl | rfl
        · exact ⟨v, ⟨huv.symm, hpb (by simp)⟩, rfl⟩
        · refine ⟨u, ⟨huv, hpb (by simp)⟩, ?_⟩
          rw [Finset.pair_comm]
      · rintro ⟨y, ⟨hyx, hyb⟩, rfl⟩
        refine ⟨⟨?_, Finset.card_pair hyx.symm⟩, by simp⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
    rw [heq, Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem hxb, h.1 b hb_mem]
    · intro y₁ hy₁ y₂ hy₂ hpair
      dsimp only at hpair
      have hy₁x : y₁ ≠ x := (Finset.mem_erase.mp hy₁).1
      have hmem : y₁ ∈ ({x, y₂} : Finset V) := by
        rw [← hpair]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hy₁x
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm, replicationNumber_def]

/-- Mutually balanced partial Steiner triple systems have the same replication number at every
point. -/
theorem IsMutuallyBalanced.replicationNumber_eq {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (h : IsMutuallyBalanced T T') (x : V) :
    replicationNumber T x = replicationNumber T' x := by
  have h1 := card_coveredPairs_filter_mem h.1 x
  have h2 := card_coveredPairs_filter_mem h.2.1 x
  rw [h.2.2.2] at h1
  omega

/-! ### Steiner Trades, Foundation, Volume, and Minimality -/

/-- The *volume* of a collection of blocks is its number of blocks. -/
def volume {V : Type*} (T : Finset (Finset V)) : ℕ := T.card

/-- Definitional unfolding of `volume`. -/
lemma volume_def {V : Type*} (T : Finset (Finset V)) : volume T = T.card := by rfl

/-- The *foundation* of a collection of blocks is the finset of all points belonging to at least
one block. -/
def foundation {V : Type*} [DecidableEq V] (T : Finset (Finset V)) : Finset V :=
  T.biUnion id

/-- Definitional unfolding of `foundation`. -/
lemma foundation_def {V : Type*} [DecidableEq V] (T : Finset (Finset V)) :
    foundation T = T.biUnion id := by rfl

/-- A point belongs to `foundation T` if and only if it belongs to some block of `T`. -/
@[simp]
lemma mem_foundation_iff {V : Type*} [DecidableEq V] {T : Finset (Finset V)} {x : V} :
    x ∈ foundation T ↔ ∃ b ∈ T, x ∈ b := by
  simp [foundation_def]

/-- Mutually balanced partial Steiner triple systems have the same foundation. -/
theorem IsMutuallyBalanced.foundation_eq {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (h : IsMutuallyBalanced T T') :
    foundation T = foundation T' := by
  ext x
  have hiff : ∀ S : Finset (Finset V), x ∈ foundation S ↔ 0 < replicationNumber S x := by
    intro S
    rw [mem_foundation_iff, replicationNumber_def, Finset.card_pos]
    simp only [Finset.Nonempty, SteinerTriple.mem_blocksContaining]
  rw [hiff T, hiff T', h.replicationNumber_eq x]

/-- A pair `(T, T')` of block collections is a *Steiner trade* if `T` and `T'` are mutually
balanced, disjoint, and nonempty. -/
def IsSteinerTrade {V : Type*} [DecidableEq V] (T T' : Finset (Finset V)) : Prop :=
  IsMutuallyBalanced T T' ∧ Disjoint T T' ∧ T.Nonempty

/-- Definitional unfolding of `IsSteinerTrade`. -/
lemma isSteinerTrade_def {V : Type*} [DecidableEq V] (T T' : Finset (Finset V)) :
    IsSteinerTrade T T' = (IsMutuallyBalanced T T' ∧ Disjoint T T' ∧ T.Nonempty) := by rfl

/-- Characterization of `IsSteinerTrade`. -/
lemma isSteinerTrade_iff {V : Type*} [DecidableEq V] {T T' : Finset (Finset V)} :
    IsSteinerTrade T T' ↔ IsMutuallyBalanced T T' ∧ Disjoint T T' ∧ T.Nonempty := by rfl

/-- The second leg of a Steiner trade is nonempty. -/
theorem IsSteinerTrade.nonempty_right {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (h : IsSteinerTrade T T') : T'.Nonempty := by
  rw [← Finset.card_pos, ← h.1.2.2.1, Finset.card_pos]
  exact h.2.2

/-- Symmetry of Steiner trades. -/
theorem IsSteinerTrade.symm {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (h : IsSteinerTrade T T') : IsSteinerTrade T' T :=
  ⟨h.1.symm, h.2.1.symm, h.nonempty_right⟩

/-- Both legs of a Steiner trade have identical point replication numbers. -/
theorem IsSteinerTrade.replicationNumber_eq {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (h : IsSteinerTrade T T') (x : V) :
    replicationNumber T x = replicationNumber T' x :=
  h.1.replicationNumber_eq x

/-- Both legs of a Steiner trade have the same foundation. -/
theorem IsSteinerTrade.foundation_eq {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (h : IsSteinerTrade T T') :
    foundation T = foundation T' :=
  h.1.foundation_eq

private lemma exists_triple_of_card_three_mem {V : Type*} [DecidableEq V]
    {b : Finset V} {x : V} (hb : b.card = 3) (hx : x ∈ b) :
    ∃ y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ b = {x, y, z} := by
  have herase : (b.erase x).card = 2 := by
    rw [Finset.card_erase_of_mem hx, hb]
  rcases Finset.card_eq_two.mp herase with ⟨y, z, hyz, heq⟩
  have hy_mem : y ∈ b.erase x := by rw [heq]; simp
  have hz_mem : z ∈ b.erase x := by rw [heq]; simp
  have hxy : x ≠ y := (Finset.mem_erase.mp hy_mem).1.symm
  have hxz : x ≠ z := (Finset.mem_erase.mp hz_mem).1.symm
  refine ⟨y, z, hxy, hxz, hyz, ?_⟩
  rw [← Finset.insert_erase hx, heq]

/-- Every point in the foundation of a Steiner trade belongs to at least two blocks of each leg. -/
theorem IsSteinerTrade.two_le_replicationNumber {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (h : IsSteinerTrade T T') {x : V} (hx : x ∈ foundation T) :
    2 ≤ replicationNumber T x := by
  rcases mem_foundation_iff.mp hx with ⟨b, hbT, hxb⟩
  rcases exists_triple_of_card_three_mem (h.1.1.1 b hbT) hxb with
    ⟨y, z, hxy, hxz, hyz, hb_eq⟩
  have hyb : y ∈ b := by rw [hb_eq]; simp
  have hxy_cov : ({x, y} : Finset V) ∈ coveredPairs T' := by
    rw [← h.1.2.2.2, pair_mem_coveredPairs_iff]
    exact ⟨hxy, b, hbT, hxb, hyb⟩
  rcases (pair_mem_coveredPairs_iff.mp hxy_cov).2 with ⟨b', hb'T', hxb', hyb'⟩
  have herase : ((b'.erase x).erase y).card = 1 := by
    have hy_er : y ∈ b'.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyb'⟩
    rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hxb', h.1.2.1.1 b' hb'T']
  rcases Finset.card_eq_one.mp herase with ⟨w, hw_eq⟩
  have hw_mem : w ∈ (b'.erase x).erase y := by rw [hw_eq]; simp
  have hwy : w ≠ y := (Finset.mem_erase.mp hw_mem).1
  have hwx : w ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).1
  have hwb' : w ∈ b' := (Finset.mem_erase.mp (Finset.mem_erase.mp hw_mem).2).2
  have hb'_eq : b' = {x, y, w} := by
    have hy_er : y ∈ b'.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyb'⟩
    rw [← Finset.insert_erase hxb', ← Finset.insert_erase hy_er, hw_eq]
  have hwz : w ≠ z := by
    intro hweq
    subst hweq
    have hbb' : b = b' := by rw [hb_eq, hb'_eq]
    exact Finset.disjoint_left.mp h.2.1 hbT (hbb' ▸ hb'T')
  have hwb : w ∉ b := by
    rw [hb_eq]
    simp [hwx, hwy, hwz]
  have hxw_cov : ({x, w} : Finset V) ∈ coveredPairs T := by
    rw [h.1.2.2.2, pair_mem_coveredPairs_iff]
    exact ⟨hwx.symm, b', hb'T', hxb', hwb'⟩
  rcases (pair_mem_coveredPairs_iff.mp hxw_cov).2 with ⟨b₂, hb₂T, hxb₂, hwb₂⟩
  have hb₂_ne : b₂ ≠ b := by
    intro heq
    exact hwb (heq ▸ hwb₂)
  have hsub : ({b, b₂} : Finset (Finset V)) ⊆ SteinerTriple.blocksContaining T x := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact SteinerTriple.mem_blocksContaining.mpr ⟨hbT, hxb⟩
    · exact SteinerTriple.mem_blocksContaining.mpr ⟨hb₂T, hxb₂⟩
  calc
    2 = ({b, b₂} : Finset (Finset V)).card := (Finset.card_pair hb₂_ne.symm).symm
    _ ≤ (SteinerTriple.blocksContaining T x).card := Finset.card_le_card hsub
    _ = replicationNumber T x := rfl

/-- Every Steiner trade has volume at least `4`. -/
theorem IsSteinerTrade.four_le_volume {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (h : IsSteinerTrade T T') : 4 ≤ volume T := by
  rcases h.2.2 with ⟨b, hbT⟩
  have hb_nonempty : b.Nonempty := Finset.card_pos.mp (by rw [h.1.1.1 b hbT]; decide)
  rcases hb_nonempty with ⟨x, hxb⟩
  rcases exists_triple_of_card_three_mem (h.1.1.1 b hbT) hxb with
    ⟨y, z, hxy, hxz, hyz, hb_eq⟩
  have hyb : y ∈ b := by rw [hb_eq]; simp
  have hzb : z ∈ b := by rw [hb_eq]; simp
  have exists_other : ∀ u ∈ b, ∃ b' ∈ T, u ∈ b' ∧ b' ≠ b := by
    intro u hub
    have hrep : 2 ≤ (SteinerTriple.blocksContaining T u).card :=
      h.two_le_replicationNumber (mem_foundation_iff.mpr ⟨b, hbT, hub⟩)
    have h1lt : 1 < (SteinerTriple.blocksContaining T u).card := by omega
    rcases Finset.exists_mem_ne h1lt b with ⟨b', hb'c, hne⟩
    rcases SteinerTriple.mem_blocksContaining.mp hb'c with ⟨hb'T, hub'⟩
    exact ⟨b', hb'T, hub', hne⟩
  rcases exists_other x hxb with ⟨bₓ, hbₓT, hxbₓ, hbₓ_ne⟩
  rcases exists_other y hyb with ⟨bᵧ, hbᵧT, hybᵧ, hbᵧ_ne⟩
  rcases exists_other z hzb with ⟨b_z, hb_zT, hzb_z, hb_z_ne⟩
  have hxy_blk : bₓ ≠ bᵧ := by
    intro heq
    exact hbₓ_ne (h.1.1.2 bₓ hbₓT b hbT x y hxy hxbₓ (heq ▸ hybᵧ) hxb hyb)
  have hxz_blk : bₓ ≠ b_z := by
    intro heq
    exact hbₓ_ne (h.1.1.2 bₓ hbₓT b hbT x z hxz hxbₓ (heq ▸ hzb_z) hxb hzb)
  have hyz_blk : bᵧ ≠ b_z := by
    intro heq
    exact hbᵧ_ne (h.1.1.2 bᵧ hbᵧT b hbT y z hyz hybᵧ (heq ▸ hzb_z) hyb hzb)
  have hsub : ({b, bₓ, bᵧ, b_z} : Finset (Finset V)) ⊆ T := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({b, bₓ, bᵧ, b_z} : Finset (Finset V)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hyz_blk]
    · simp [hxy_blk, hxz_blk]
    · simp [hbₓ_ne.symm, hbᵧ_ne.symm, hb_z_ne.symm]
  calc
    4 = ({b, bₓ, bᵧ, b_z} : Finset (Finset V)).card := hcard4.symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ = volume T := rfl

/-- A Steiner trade `(T, T')` is *minimal* if removing nonempty proper subcollections from `T` and
`T'` never leaves a Steiner trade. -/
def IsMinimalSteinerTrade {V : Type*} [DecidableEq V] (T T' : Finset (Finset V)) : Prop :=
  IsSteinerTrade T T' ∧
    ∀ B B' : Finset (Finset V),
      B.Nonempty → B ⊂ T → B'.Nonempty → B' ⊂ T' → ¬ IsSteinerTrade (T \ B) (T' \ B')

/-- Definitional unfolding of `IsMinimalSteinerTrade`. -/
lemma isMinimalSteinerTrade_def {V : Type*} [DecidableEq V] (T T' : Finset (Finset V)) :
    IsMinimalSteinerTrade T T' =
      (IsSteinerTrade T T' ∧
        ∀ B B' : Finset (Finset V),
          B.Nonempty → B ⊂ T → B'.Nonempty → B' ⊂ T' → ¬ IsSteinerTrade (T \ B) (T' \ B')) := by
  rfl

/-- Characterization of `IsMinimalSteinerTrade`. -/
lemma isMinimalSteinerTrade_iff {V : Type*} [DecidableEq V] {T T' : Finset (Finset V)} :
    IsMinimalSteinerTrade T T' ↔
      IsSteinerTrade T T' ∧
        ∀ B B' : Finset (Finset V),
          B.Nonempty → B ⊂ T → B'.Nonempty → B' ⊂ T' → ¬ IsSteinerTrade (T \ B) (T' \ B') := by
  rfl

/-- A Steiner trade `(T, T')` is minimal if and only if it contains no proper subtrade
`(S, S')` with `S ⊂ T` and `S' ⊂ T'`. -/
theorem isMinimalSteinerTrade_iff_no_proper_subtrade {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} :
    IsMinimalSteinerTrade T T' ↔
      IsSteinerTrade T T' ∧
        ∀ S S' : Finset (Finset V), S ⊂ T → S' ⊂ T' → ¬ IsSteinerTrade S S' := by
  constructor
  · rintro ⟨hT, hmin⟩
    refine ⟨hT, fun S S' hST hS'T' hS ↦ ?_⟩
    have hBne : (T \ S).Nonempty := Finset.sdiff_nonempty.mpr (Finset.not_subset.mpr
      (Finset.exists_of_ssubset hST))
    have hB'ne : (T' \ S').Nonempty := Finset.sdiff_nonempty.mpr (Finset.not_subset.mpr
      (Finset.exists_of_ssubset hS'T'))
    have hBT : T \ S ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      rcases hS.2.2 with ⟨b, hbS⟩
      have hbT : b ∈ T := hST.1 hbS
      have hmem : b ∈ T \ S := by
        rw [heq]
        exact hbT
      exact (Finset.mem_sdiff.mp hmem).2 hbS
    have hB'T' : T' \ S' ⊂ T' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      rcases hS.nonempty_right with ⟨b', hb'S'⟩
      have hb'T' : b' ∈ T' := hS'T'.1 hb'S'
      have hmem : b' ∈ T' \ S' := by
        rw [heq]
        exact hb'T'
      exact (Finset.mem_sdiff.mp hmem).2 hb'S'
    have hS_eq : T \ (T \ S) = S := Finset.sdiff_sdiff_eq_self hST.1
    have hS'_eq : T' \ (T' \ S') = S' := Finset.sdiff_sdiff_eq_self hS'T'.1
    exact hmin (T \ S) (T' \ S') hBne hBT hB'ne hB'T' (by rwa [hS_eq, hS'_eq])
  · rintro ⟨hT, hno⟩
    refine ⟨hT, fun B B' hBne hBT hB'ne hB'T' hsub ↦ ?_⟩
    have hST : T \ B ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      rcases hBne with ⟨b, hbB⟩
      have hmem : b ∈ T \ B := by
        rw [heq]
        exact hBT.1 hbB
      exact (Finset.mem_sdiff.mp hmem).2 hbB
    have hS'T' : T' \ B' ⊂ T' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro heq
      rcases hB'ne with ⟨b', hb'B'⟩
      have hmem : b' ∈ T' \ B' := by
        rw [heq]
        exact hB'T'.1 hb'B'
      exact (Finset.mem_sdiff.mp hmem).2 hb'B'
    exact hno (T \ B) (T' \ B') hST hS'T' hsub

/-- Every Steiner trade of volume `4` is minimal. -/
theorem IsSteinerTrade.isMinimalSteinerTrade_of_volume_eq_four {V : Type*} [DecidableEq V]
    {T T' : Finset (Finset V)} (h : IsSteinerTrade T T') (hvol : volume T = 4) :
    IsMinimalSteinerTrade T T' := by
  rw [isMinimalSteinerTrade_iff_no_proper_subtrade]
  refine ⟨h, fun S S' hST _ hS ↦ ?_⟩
  have h4 : 4 ≤ volume S := hS.four_le_volume
  have hlt : S.card < T.card := Finset.card_lt_card hST
  rw [volume_def] at h4 hvol
  omega

/-! ### Partial Steiner Latin Square -/

/-- The partial array on `V × V` associated to a collection of triples `blocks`: entry `(i, j)`
is `some k` when `{i, j, k} ∈ blocks` with `i, j, k` pairwise distinct, and `none` otherwise. -/
noncomputable def partialSteinerLatinSquare {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (i j : V) : Option V :=
  @dite (Option V)
    (∃ k : V, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i, j, k} : Finset V) ∈ blocks)
    (Classical.propDecidable _)
    (fun h ↦ some (Classical.choose h))
    (fun _ ↦ none)

/-- Definitional unfolding of `partialSteinerLatinSquare`. -/
lemma partialSteinerLatinSquare_def {V : Type*} [DecidableEq V] (blocks : Finset (Finset V)) :
    partialSteinerLatinSquare blocks =
      fun i j ↦
        @dite (Option V)
          (∃ k : V, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i, j, k} : Finset V) ∈ blocks)
          (Classical.propDecidable _)
          (fun h ↦ some (Classical.choose h))
          (fun _ ↦ none) := by rfl

/-- Pointwise evaluation of `partialSteinerLatinSquare`. -/
lemma partialSteinerLatinSquare_apply {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (i j : V) :
    partialSteinerLatinSquare blocks i j =
      @dite (Option V)
        (∃ k : V, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i, j, k} : Finset V) ∈ blocks)
        (Classical.propDecidable _)
        (fun h ↦ some (Classical.choose h))
        (fun _ ↦ none) := by rfl

/-- Diagonal entries of `partialSteinerLatinSquare` are always empty. -/
@[simp]
lemma partialSteinerLatinSquare_diag {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (i : V) :
    partialSteinerLatinSquare blocks i i = none := by
  rw [partialSteinerLatinSquare_apply]
  split_ifs with h
  · rcases h with ⟨_, hne, _⟩
    exact False.elim (hne rfl)
  · rfl

/-- In a partial Steiner triple system, `partialSteinerLatinSquare blocks i j = some k` if and
only if `i, j, k` are pairwise distinct and `{i, j, k} ∈ blocks`. -/
theorem IsPartialSteinerTriple.partialSteinerLatinSquare_eq_some_iff {V : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks) (i j k : V) :
    partialSteinerLatinSquare blocks i j = some k ↔
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ({i, j, k} : Finset V) ∈ blocks := by
  rw [partialSteinerLatinSquare_apply]
  constructor
  · intro heq
    split_ifs at heq with hex
    injection heq with hk
    rw [← hk]
    exact Classical.choose_spec hex
  · rintro ⟨hij, hik, hjk, hmem⟩
    have hex : ∃ k' : V, i ≠ j ∧ i ≠ k' ∧ j ≠ k' ∧ ({i, j, k'} : Finset V) ∈ blocks :=
      ⟨k, hij, hik, hjk, hmem⟩
    simp only [hex, ↓reduceDIte]
    congr 1
    have hspec := Classical.choose_spec hex
    set k' := Classical.choose hex
    have hblk : ({i, j, k'} : Finset V) = {i, j, k} :=
      h.2 {i, j, k'} hspec.2.2.2 {i, j, k} hmem i j hij (by simp) (by simp) (by simp) (by simp)
    have hk'_mem : k' ∈ ({i, j, k} : Finset V) := by
      rw [← hblk]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'_mem
    rcases hk'_mem with hki | hkj | hkk
    · exact False.elim (hspec.2.1 hki.symm)
    · exact False.elim (hspec.2.2.1 hkj.symm)
    · exact hkk

/-- The partial Steiner Latin square of a partial Steiner triple system is a partial Latin
square. -/
theorem IsPartialSteinerTriple.isPartialLatinSquare_partialSteinerLatinSquare
    {V : Type*} [DecidableEq V] {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks) :
    IsPartialLatinSquare (partialSteinerLatinSquare blocks) := by
  rw [isPartialLatinSquare_iff]
  refine ⟨fun r c₁ c₂ s h₁ h₂ ↦ ?_, fun c r₁ r₂ s h₁ h₂ ↦ ?_⟩
  · rw [h.partialSteinerLatinSquare_eq_some_iff] at h₁ h₂
    have hblk : ({r, c₁, s} : Finset V) = {r, c₂, s} :=
      h.2 {r, c₁, s} h₁.2.2.2 {r, c₂, s} h₂.2.2.2 r s h₁.2.1
        (by simp) (by simp) (by simp) (by simp)
    have hc₁ : c₁ ∈ ({r, c₂, s} : Finset V) := by
      rw [← hblk]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁
    rcases hc₁ with hr | hc | hs
    · exact False.elim (h₁.1 hr.symm)
    · exact hc
    · exact False.elim (h₁.2.2.1 hs)
  · rw [h.partialSteinerLatinSquare_eq_some_iff] at h₁ h₂
    have hblk : ({r₁, c, s} : Finset V) = {r₂, c, s} :=
      h.2 {r₁, c, s} h₁.2.2.2 {r₂, c, s} h₂.2.2.2 c s h₁.2.2.1
        (by simp) (by simp) (by simp) (by simp)
    have hr₁ : r₁ ∈ ({r₂, c, s} : Finset V) := by
      rw [← hblk]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁
    rcases hr₁ with hr | hc | hs
    · exact hr
    · exact False.elim (h₁.1 hc)
    · exact False.elim (h₁.2.1 hs)

/-- The partial Steiner Latin square of a partial Steiner triple system is totally symmetric. -/
theorem IsPartialSteinerTriple.isTotallySymmetricPartial_partialSteinerLatinSquare
    {V : Type*} [DecidableEq V] {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks) :
    LatinSquare.IsTotallySymmetricPartial (partialSteinerLatinSquare blocks) := by
  rw [LatinSquare.isTotallySymmetricPartial_iff]
  intro i j k hijk
  rw [h.partialSteinerLatinSquare_eq_some_iff] at hijk
  rcases hijk with ⟨hij, hik, hjk, hmem⟩
  have hperm : ∀ a b c : V, ({a, b, c} : Finset V) = {i, j, k} →
      a ≠ b → a ≠ c → b ≠ c → partialSteinerLatinSquare blocks a b = some c := by
    intro a b c heq hab hac hbc
    rw [h.partialSteinerLatinSquare_eq_some_iff, heq]
    exact ⟨hab, hac, hbc, hmem⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hperm j i k (by ext x; simp; tauto) hij.symm hjk hik
  · exact hperm i k j (by ext x; simp; tauto) hik hij hjk.symm
  · exact hperm j k i (by ext x; simp; tauto) hjk hij.symm hik.symm
  · exact hperm k i j (by ext x; simp; tauto) hik.symm hjk.symm hij
  · exact hperm k j i (by ext x; simp; tauto) hjk.symm hik.symm hij.symm

/-- Characterization of the row symbol set of `partialSteinerLatinSquare`. -/
theorem IsPartialSteinerTriple.mem_partialRowSymbols_partialSteinerLatinSquare_iff
    {V : Type*} [DecidableEq V] {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks)
    (i s : V) :
    s ∈ LatinTrade.partialRowSymbols (partialSteinerLatinSquare blocks) i ↔
      ∃ j, i ≠ j ∧ i ≠ s ∧ j ≠ s ∧ ({i, j, s} : Finset V) ∈ blocks := by
  simp [LatinTrade.mem_partialRowSymbols_iff, h.partialSteinerLatinSquare_eq_some_iff]

/-- Characterization of the column symbol set of `partialSteinerLatinSquare`. -/
theorem IsPartialSteinerTriple.mem_partialColSymbols_partialSteinerLatinSquare_iff
    {V : Type*} [DecidableEq V] {blocks : Finset (Finset V)} (h : IsPartialSteinerTriple blocks)
    (j s : V) :
    s ∈ LatinTrade.partialColSymbols (partialSteinerLatinSquare blocks) j ↔
      ∃ i, i ≠ j ∧ i ≠ s ∧ j ≠ s ∧ ({i, j, s} : Finset V) ∈ blocks := by
  simp [LatinTrade.mem_partialColSymbols_iff, h.partialSteinerLatinSquare_eq_some_iff]

/-- On a finite point set, each block of a partial Steiner triple system contributes `6` filled
cells to `partialSteinerLatinSquare`, giving `filledCellCount = 6 * blocks.card`. -/
theorem IsPartialSteinerTriple.filledCellCount_partialSteinerLatinSquare
    {V : Type*} [Fintype V] [DecidableEq V] {blocks : Finset (Finset V)}
    (h : IsPartialSteinerTriple blocks) :
    LatinSquare.filledCellCount (partialSteinerLatinSquare blocks) = 6 * blocks.card := by
  rw [LatinSquare.filledCellCount_def]
  have hcells :
      LatinSquare.filledCells (partialSteinerLatinSquare blocks) =
        blocks.biUnion Finset.offDiag := by
    ext ⟨i, j⟩
    simp only [LatinSquare.mem_filledCells_iff, Option.isSome_iff_exists,
      h.partialSteinerLatinSquare_eq_some_iff, Finset.mem_biUnion, Finset.mem_offDiag]
    constructor
    · rintro ⟨k, hij, _, _, hmem⟩
      exact ⟨{i, j, k}, hmem, by simp, by simp, hij⟩
    · rintro ⟨b, hb, hib, hjb, hij⟩
      have herase : ((b.erase i).erase j).card = 1 := by
        have hj_er : j ∈ b.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjb⟩
        rw [Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem hib, h.1 b hb]
      rcases Finset.card_eq_one.mp herase with ⟨k, hk_eq⟩
      have hk_mem : k ∈ (b.erase i).erase j := by rw [hk_eq]; simp
      have hkj : k ≠ j := (Finset.mem_erase.mp hk_mem).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_mem).2).1
      have hb_eq : b = {i, j, k} := by
        have hj_er : j ∈ b.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjb⟩
        rw [← Finset.insert_erase hib, ← Finset.insert_erase hj_er, hk_eq]
      exact ⟨k, hij, hki.symm, hkj.symm, hb_eq ▸ hb⟩
  have hdisj : (blocks : Set (Finset V)).PairwiseDisjoint Finset.offDiag := by
    intro b₁ hb₁ b₂ hb₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hp₁ hp₂
    simp only [Finset.mem_offDiag] at hp₁ hp₂
    exact hne (h.2 b₁ hb₁ b₂ hb₂ i j hp₁.2.2 hp₁.1 hp₁.2.1 hp₂.1 hp₂.2.1)
  rw [hcells, Finset.card_biUnion hdisj]
  calc
    ∑ b ∈ blocks, b.offDiag.card
      = ∑ b ∈ blocks, (b.card * b.card - b.card) :=
          Finset.sum_congr rfl fun b _ ↦ Finset.offDiag_card b
    _ = ∑ _b ∈ blocks, 6 := by
          refine Finset.sum_congr rfl fun b hb ↦ by rw [h.1 b hb]
    _ = 6 * blocks.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### The Pasch Trade on `Fin 6` -/

/-- The left leg of the canonical Pasch Steiner trade of volume `4` on `Fin 6`. -/
def paschTradeLeft : Finset (Finset (Fin 6)) :=
  {{0, 1, 2}, {0, 4, 5}, {3, 2, 4}, {3, 1, 5}}

/-- Definitional unfolding of `paschTradeLeft`. -/
lemma paschTradeLeft_def :
    paschTradeLeft = {{0, 1, 2}, {0, 4, 5}, {3, 2, 4}, {3, 1, 5}} := by rfl

/-- The right leg of the canonical Pasch Steiner trade of volume `4` on `Fin 6`. -/
def paschTradeRight : Finset (Finset (Fin 6)) :=
  {{0, 1, 5}, {0, 2, 4}, {3, 1, 2}, {3, 4, 5}}

/-- Definitional unfolding of `paschTradeRight`. -/
lemma paschTradeRight_def :
    paschTradeRight = {{0, 1, 5}, {0, 2, 4}, {3, 1, 2}, {3, 4, 5}} := by rfl

/-- The Pasch configuration `(paschTradeLeft, paschTradeRight)` is a Steiner trade. -/
theorem isSteinerTrade_pasch : IsSteinerTrade paschTradeLeft paschTradeRight := by
  have hpsts : ∀ T : Finset (Finset (Fin 6)),
      (∀ b ∈ T, b.card = 3) →
      (∀ b₁ ∈ T, ∀ b₂ ∈ T, b₁ ≠ b₂ → (b₁ ∩ b₂).card ≤ 1) →
      IsPartialSteinerTriple T := by
    intro T hcard hinter
    refine ⟨hcard, fun b₁ hb₁ b₂ hb₂ x y hxy hx₁ hy₁ hx₂ hy₂ ↦ ?_⟩
    by_contra hne
    have hsub : ({x, y} : Finset (Fin 6)) ⊆ b₁ ∩ b₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨‹_›, ‹_›⟩
    have h2 : 2 ≤ (b₁ ∩ b₂).card := by
      rw [← Finset.card_pair hxy]
      exact Finset.card_le_card hsub
    have h1 := hinter b₁ hb₁ b₂ hb₂ hne
    omega
  rw [isSteinerTrade_iff, isMutuallyBalanced_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hpsts paschTradeLeft (by rw [paschTradeLeft_def]; decide)
      (by rw [paschTradeLeft_def]; decide)
  · exact hpsts paschTradeRight (by rw [paschTradeRight_def]; decide)
      (by rw [paschTradeRight_def]; decide)
  · rw [paschTradeLeft_def, paschTradeRight_def]; decide
  · rw [coveredPairs_def, coveredPairs_def, paschTradeLeft_def, paschTradeRight_def]; decide
  · rw [paschTradeLeft_def, paschTradeRight_def]; decide
  · rw [paschTradeLeft_def]; exact Finset.insert_nonempty _ _

/-- The volume of `paschTradeLeft` is `4`. -/
theorem volume_paschTradeLeft : volume paschTradeLeft = 4 := by
  rw [volume_def, paschTradeLeft_def]
  decide

/-- The foundation of `paschTradeLeft` is all of `Fin 6`. -/
theorem foundation_paschTradeLeft : foundation paschTradeLeft = Finset.univ := by
  rw [foundation_def, paschTradeLeft_def]
  decide

/-- The Pasch trade `(paschTradeLeft, paschTradeRight)` is a minimal Steiner trade. -/
theorem isMinimalSteinerTrade_pasch : IsMinimalSteinerTrade paschTradeLeft paschTradeRight :=
  isSteinerTrade_pasch.isMinimalSteinerTrade_of_volume_eq_four volume_paschTradeLeft

/-- The partial Steiner Latin square associated to `paschTradeLeft` has `24` filled cells. -/
theorem filledCellCount_partialSteinerLatinSquare_pasch :
    LatinSquare.filledCellCount (partialSteinerLatinSquare paschTradeLeft) = 24 := by
  rw [isSteinerTrade_pasch.1.1.filledCellCount_partialSteinerLatinSquare]
  have hcard : paschTradeLeft.card = 4 := volume_paschTradeLeft
  rw [hcard]

end SteinerTrade
