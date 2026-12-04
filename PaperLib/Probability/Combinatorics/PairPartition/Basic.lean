module

public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Pair Partitions of a Finite Set and Uniform Pair-Partition Measure

This module develops the combinatorial and measure-theoretic API for *pair partitions* (perfect
matchings) of a finite set `S : Finset α`:

1. **Pairs and pair partitions**: the `2`-subset family `ProbabilityTheory.pairFinset S`, the
   pair-partition predicate `ProbabilityTheory.IsPairPartition S X`, cardinality divisibility and
   parity (`ProbabilityTheory.card_eq_div_two_of_isPairPartition`,
   `ProbabilityTheory.even_card_of_isPairPartition`), and the finite space
   `ProbabilityTheory.pairPartitionFinset S`.
2. **Bijection with fixed-point-free involutions and double-factorial enumeration**: the canonical
   map `ProbabilityTheory.toPairPartition S` from `SimpleGraph.pairingFinset {x : α // x ∈ S}` onto
   `ProbabilityTheory.pairPartitionFinset S`, the explicit equivalence
   `ProbabilityTheory.pairPartitionEquivPairing S`, exact enumeration
   `#(pairPartitionFinset S) = (2 * k - 1)‼` when `S.card = 2 * k`, and nonemptiness iff
   `Even S.card`.
3. **Uniform pair-partition measure and exact 1- and 2-pair marginals**:
   `ProbabilityTheory.uniformPairPartitionMeasure S` defined via `ProbabilityTheory.uniformOn`,
   pushforward identification with `SimpleGraph.uniformPairingMeasure {x : α // x ∈ S}`, and exact
   marginal probabilities `1 / (S.card - 1)` for a single pair and
   `1 / ((S.card - 1) * (S.card - 3))` for two disjoint pairs (plus `0` for distinct intersecting
   pairs).
4. **Concrete nontrivial witnesses**: explicit positive and negative witnesses on `Fin 4` and
   `Fin 3` (`ProbabilityTheory.exists_nontrivial_isPairPartition_and_not`,
   `ProbabilityTheory.card_pairPartitionFinset_fin_four`).

## Main declarations

- `ProbabilityTheory.pairFinset`, `ProbabilityTheory.pairFinset_def`,
  `ProbabilityTheory.mem_pairFinset`, `ProbabilityTheory.card_pairFinset`,
  `ProbabilityTheory.pair_mem_pairFinset`.
- `ProbabilityTheory.IsPairPartition`, `ProbabilityTheory.isPairPartition_def`,
  `ProbabilityTheory.isPairPartition_iff`,
  `ProbabilityTheory.card_eq_div_two_of_isPairPartition`,
  `ProbabilityTheory.even_card_of_isPairPartition`.
- `ProbabilityTheory.pairPartitionFinset`, `ProbabilityTheory.pairPartitionFinset_def`,
  `ProbabilityTheory.mem_pairPartitionFinset`, `ProbabilityTheory.toPairPartition`,
  `ProbabilityTheory.mem_toPairPartition`, `ProbabilityTheory.pair_mem_toPairPartition`,
  `ProbabilityTheory.isPairPartition_toPairPartition`, `ProbabilityTheory.bijOn_toPairPartition`,
  `ProbabilityTheory.pairPartitionEquivPairing`,
  `ProbabilityTheory.card_pairPartitionFinset_eq_card_pairingFinset`,
  `ProbabilityTheory.card_pairPartitionFinset`,
  `ProbabilityTheory.pairPartitionFinset_nonempty_iff`,
  `ProbabilityTheory.card_eq_div_two_of_mem_pairPartitionFinset`.
- `ProbabilityTheory.uniformPairPartitionMeasure`,
  `ProbabilityTheory.uniformPairPartitionMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_uniformPairPartitionMeasure`,
  `ProbabilityTheory.uniformPairPartitionMeasure_singleton`,
  `ProbabilityTheory.ae_mem_pairPartitionFinset`,
  `ProbabilityTheory.uniformPairPartitionMeasure_real_setOf`,
  `ProbabilityTheory.map_uniformPairingMeasure_eq_uniformPairPartitionMeasure`,
  `ProbabilityTheory.uniformPairPartitionMeasure_real_mem`,
  `ProbabilityTheory.uniformPairPartitionMeasure_real_mem_pair`,
  `ProbabilityTheory.uniformPairPartitionMeasure_real_mem_pair_of_not_disjoint`.
- `ProbabilityTheory.exists_nontrivial_isPairPartition_and_not`,
  `ProbabilityTheory.card_pairPartitionFinset_fin_four`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal Finset Nat

/-! ### 1. Pairs and pair partitions -/

section PairAndPartition

/-- The finset of all 2-element subsets (unordered pairs) of a finite set `S : Finset α`. -/
def pairFinset {α : Type*} (S : Finset α) : Finset (Finset α) :=
  S.powersetCard 2

/-- Definitional equality for `ProbabilityTheory.pairFinset`. -/
theorem pairFinset_def {α : Type*} (S : Finset α) :
    pairFinset S = S.powersetCard 2 := rfl

/-- Membership characterization for `ProbabilityTheory.pairFinset`. -/
@[simp, grind =]
theorem mem_pairFinset {α : Type*} {S : Finset α} {e : Finset α} :
    e ∈ pairFinset S ↔ e ⊆ S ∧ e.card = 2 := by
  simp [pairFinset_def]

/-- The number of unordered pairs in `S` is `S.card.choose 2`. -/
@[simp, grind =]
theorem card_pairFinset {α : Type*} (S : Finset α) :
    #(pairFinset S) = S.card.choose 2 := by
  rw [pairFinset_def, Finset.card_powersetCard]

/-- An unordered pair `{a, b}` of distinct elements belongs to `pairFinset S` iff `a ∈ S` and
`b ∈ S`. -/
theorem pair_mem_pairFinset {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (hab : a ≠ b) : ({a, b} : Finset α) ∈ pairFinset S ↔ a ∈ S ∧ b ∈ S := by
  simp [Finset.insert_subset_iff, Finset.card_pair hab]

/-- `IsPairPartition S X` asserts that `X : Finset (Finset α)` is a partition of `S : Finset α`
into pairwise disjoint 2-element subsets (`X ⊆ pairFinset S`, pairwise disjoint, and
`X.biUnion id = S`). -/
def IsPairPartition {α : Type*} [DecidableEq α] (S : Finset α) (X : Finset (Finset α)) : Prop :=
  X ⊆ pairFinset S ∧ (X : Set (Finset α)).PairwiseDisjoint id ∧ X.biUnion id = S

/-- Definitional equality for `ProbabilityTheory.IsPairPartition`. -/
theorem isPairPartition_def {α : Type*} [DecidableEq α] (S : Finset α) (X : Finset (Finset α)) :
    IsPairPartition S X =
      (X ⊆ pairFinset S ∧ (X : Set (Finset α)).PairwiseDisjoint id ∧ X.biUnion id = S) := rfl

/-- Characterization of `ProbabilityTheory.IsPairPartition`. -/
@[simp, grind =]
theorem isPairPartition_iff {α : Type*} [DecidableEq α] {S : Finset α} {X : Finset (Finset α)} :
    IsPairPartition S X ↔
      X ⊆ pairFinset S ∧ (X : Set (Finset α)).PairwiseDisjoint id ∧ X.biUnion id = S :=
  Iff.rfl

/-- Decidability of `ProbabilityTheory.IsPairPartition` when `α` has decidable equality. -/
instance instDecidableIsPairPartition {α : Type*} [DecidableEq α]
    (S : Finset α) (X : Finset (Finset α)) : Decidable (IsPairPartition S X) :=
  decidable_of_iff
    (X ⊆ pairFinset S ∧ (∀ a ∈ X, ∀ b ∈ X, a ≠ b → Disjoint a b) ∧ X.biUnion id = S)
    isPairPartition_iff.symm

/-- Every block of a pair partition of `S` is a 2-element subset of `S`. -/
theorem IsPairPartition.subset {α : Type*} [DecidableEq α] {S : Finset α}
    {X : Finset (Finset α)} (hX : IsPairPartition S X) : X ⊆ pairFinset S := hX.1

/-- The blocks of a pair partition of `S` are pairwise disjoint. -/
theorem IsPairPartition.pairwiseDisjoint {α : Type*} [DecidableEq α] {S : Finset α}
    {X : Finset (Finset α)} (hX : IsPairPartition S X) :
    (X : Set (Finset α)).PairwiseDisjoint id := hX.2.1

/-- The union of all blocks of a pair partition of `S` equals `S`. -/
theorem IsPairPartition.biUnion_eq {α : Type*} [DecidableEq α] {S : Finset α}
    {X : Finset (Finset α)} (hX : IsPairPartition S X) : X.biUnion id = S := hX.2.2

/-- Distinct blocks of a pair partition of `S` are disjoint. -/
theorem IsPairPartition.disjoint_of_mem {α : Type*} [DecidableEq α] {S : Finset α}
    {X : Finset (Finset α)} (hX : IsPairPartition S X) {e f : Finset α}
    (he : e ∈ X) (hf : f ∈ X) (hne : e ≠ f) : Disjoint e f :=
  hX.pairwiseDisjoint he hf hne

private lemma two_mul_card_of_isPairPartition {α : Type*} [DecidableEq α]
    {S : Finset α} {X : Finset (Finset α)} (hX : IsPairPartition S X) :
    2 * X.card = S.card := by
  have hsum : S.card = ∑ e ∈ X, e.card := by
    rw [← hX.biUnion_eq]
    exact Finset.card_biUnion (fun e he f hf hne ↦ hX.disjoint_of_mem he hf hne)
  have hconst : ∑ e ∈ X, e.card = ∑ _e ∈ X, 2 :=
    Finset.sum_congr rfl fun e he ↦ (mem_pairFinset.mp (hX.subset he)).2
  rw [hsum, hconst, Finset.sum_const, smul_eq_mul]
  ring

/-- Every pair partition of `S` consists of `S.card / 2` pairs. -/
theorem card_eq_div_two_of_isPairPartition {α : Type*} [DecidableEq α]
    {S : Finset α} {X : Finset (Finset α)} (hX : IsPairPartition S X) :
    X.card = S.card / 2 := by
  have h := two_mul_card_of_isPairPartition hX
  omega

/-- Any finite set admitting a pair partition has even cardinality. -/
theorem even_card_of_isPairPartition {α : Type*} [DecidableEq α]
    {S : Finset α} {X : Finset (Finset α)} (hX : IsPairPartition S X) :
    Even S.card := by
  refine ⟨X.card, ?_⟩
  have h := two_mul_card_of_isPairPartition hX
  omega

end PairAndPartition

/-! ### 2. The finite space of pair partitions and bijection with pairings -/

section PairPartitionFinset

/-- The finite set of all pair partitions of `S : Finset α`. -/
def pairPartitionFinset {α : Type*} [DecidableEq α] (S : Finset α) :
    Finset (Finset (Finset α)) :=
  (pairFinset S).powerset.filter (IsPairPartition S)

/-- Definitional equality for `ProbabilityTheory.pairPartitionFinset`. -/
theorem pairPartitionFinset_def {α : Type*} [DecidableEq α] (S : Finset α) :
    pairPartitionFinset S = (pairFinset S).powerset.filter (IsPairPartition S) := rfl

/-- Membership characterization for `ProbabilityTheory.pairPartitionFinset`. -/
@[simp, grind =]
theorem mem_pairPartitionFinset {α : Type*} [DecidableEq α] {S : Finset α}
    {X : Finset (Finset α)} :
    X ∈ pairPartitionFinset S ↔ IsPairPartition S X := by
  simp only [pairPartitionFinset_def, Finset.mem_filter, Finset.mem_powerset,
    and_iff_right_iff_imp]
  exact fun h ↦ h.subset

/-- Every pair partition `X ∈ pairPartitionFinset S` has cardinality `S.card / 2`. -/
theorem card_eq_div_two_of_mem_pairPartitionFinset {α : Type*} [DecidableEq α]
    {S : Finset α} {X : Finset (Finset α)} (hX : X ∈ pairPartitionFinset S) :
    X.card = S.card / 2 :=
  card_eq_div_two_of_isPairPartition (mem_pairPartitionFinset.mp hX)

/-- The canonical pair partition induced by a permutation `σ` on `{x : α // x ∈ S}`:
each element `x` yields the unordered pair `{x.1, (σ x).1}`. -/
def toPairPartition {α : Type*} [DecidableEq α] (S : Finset α)
    (σ : Equiv.Perm {x : α // x ∈ S}) : Finset (Finset α) :=
  Finset.univ.image fun x : {x : α // x ∈ S} ↦ ({x.1, (σ x).1} : Finset α)

/-- Definitional characterization of membership in `toPairPartition S σ`. -/
theorem mem_toPairPartition {α : Type*} [DecidableEq α] {S : Finset α}
    {σ : Equiv.Perm {x : α // x ∈ S}} {e : Finset α} :
    e ∈ toPairPartition S σ ↔ ∃ x : {x : α // x ∈ S}, ({x.1, (σ x).1} : Finset α) = e := by
  simp [toPairPartition]

/-- For a pairing `σ` on `{x : α // x ∈ S}` and distinct `a, b ∈ S`, the pair `{a, b}` belongs
to `toPairPartition S σ` if and only if `σ ⟨a, ha⟩ = ⟨b, hb⟩`. -/
theorem pair_mem_toPairPartition {α : Type*} [DecidableEq α] {S : Finset α}
    {σ : Equiv.Perm {x : α // x ∈ S}} (hσ : SimpleGraph.IsPairing σ)
    {a b : α} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) :
    ({a, b} : Finset α) ∈ toPairPartition S σ ↔ σ ⟨a, ha⟩ = ⟨b, hb⟩ := by
  rw [mem_toPairPartition]
  constructor
  · rintro ⟨x, hx⟩
    have ha_mem : a ∈ ({x.1, (σ x).1} : Finset α) := hx ▸ by simp
    have hb_mem : b ∈ ({x.1, (σ x).1} : Finset α) := hx ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with hax | haσx
    · have hxeq : x = ⟨a, ha⟩ := Subtype.ext hax.symm
      rw [hxeq] at hb_mem
      rcases hb_mem with hba | hbσ
      · exact (hab hba.symm).elim
      · exact Subtype.ext hbσ.symm
    · have hσxeq : σ x = ⟨a, ha⟩ := Subtype.ext haσx.symm
      have hx_eq : x = σ ⟨a, ha⟩ := by
        rw [← hσxeq, hσ.apply_apply]
      rcases hb_mem with hbx | hbσx
      · exact Subtype.ext (hbx.trans (congrArg Subtype.val hx_eq)).symm
      · exact (hab (haσx.trans hbσx.symm)).elim
  · intro h
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [h]

private lemma pair_eq_of_mem_pair_toPairPartition {α : Type*} [DecidableEq α] {S : Finset α}
    {σ : Equiv.Perm {x : α // x ∈ S}} (hσ : SimpleGraph.IsPairing σ)
    {x z : {w : α // w ∈ S}} (hz : z.1 ∈ ({x.1, (σ x).1} : Finset α)) :
    ({x.1, (σ x).1} : Finset α) = ({z.1, (σ z).1} : Finset α) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with hzx | hzσx
  · have h : x = z := Subtype.ext hzx.symm
    rw [h]
  · have h : z = σ x := Subtype.ext hzσx
    rw [h, hσ.apply_apply, Finset.pair_comm]

/-- Any pairing `σ` on `{x : α // x ∈ S}` maps under `toPairPartition S` to a pair partition of
`S`. -/
theorem isPairPartition_toPairPartition {α : Type*} [DecidableEq α] {S : Finset α}
    {σ : Equiv.Perm {x : α // x ∈ S}} (hσ : SimpleGraph.IsPairing σ) :
    IsPairPartition S (toPairPartition S σ) := by
  refine isPairPartition_iff.mpr ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, rfl⟩ := mem_toPairPartition.mp he
    have hne : x.1 ≠ (σ x).1 := fun h ↦ hσ.apply_ne x (Subtype.ext h.symm)
    exact (pair_mem_pairFinset hne).mpr ⟨x.2, (σ x).2⟩
  · intro e he f hf hne
    obtain ⟨x, rfl⟩ := mem_toPairPartition.mp he
    obtain ⟨y, rfl⟩ := mem_toPairPartition.mp hf
    refine Finset.disjoint_left.mpr fun z hzx hzy ↦ ?_
    have hzS : z ∈ S := by
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hzx
      rcases hzx with rfl | rfl
      · exact x.2
      · exact (σ x).2
    have hzx' : z ∈ ({x.1, (σ x).1} : Finset α) := by simpa only [id_eq] using hzx
    have hzy' : z ∈ ({y.1, (σ y).1} : Finset α) := by simpa only [id_eq] using hzy
    have hx_eq := pair_eq_of_mem_pair_toPairPartition hσ (z := ⟨z, hzS⟩) hzx'
    have hy_eq := pair_eq_of_mem_pair_toPairPartition hσ (z := ⟨z, hzS⟩) hzy'
    exact hne (hx_eq.trans hy_eq.symm)
  · ext z
    simp only [Finset.mem_biUnion, id_eq, mem_toPairPartition]
    constructor
    · rintro ⟨e, ⟨x, rfl⟩, hz⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact x.2
      · exact (σ x).2
    · intro hz
      refine ⟨{z, (σ ⟨z, hz⟩).1}, ⟨⟨z, hz⟩, rfl⟩, by simp⟩

private lemma existsUnique_partner_of_isPairPartition {α : Type*} [DecidableEq α]
    {S : Finset α} {X : Finset (Finset α)} (hX : IsPairPartition S X)
    (x : {a : α // a ∈ S}) :
    ∃! y : {b : α // b ∈ S}, ({x.1, y.1} : Finset α) ∈ X := by
  have hx_mem : x.1 ∈ X.biUnion id := hX.biUnion_eq.symm ▸ x.2
  obtain ⟨e, heX, hxe⟩ := Finset.mem_biUnion.mp hx_mem
  simp only [id_eq] at hxe
  have he_pair : e ∈ pairFinset S := hX.subset heX
  obtain ⟨heS, he2⟩ := mem_pairFinset.mp he_pair
  have hcard_erase : (e.erase x.1).card = 1 := by
    rw [Finset.card_erase_of_mem hxe, he2]
  obtain ⟨b, hbe⟩ := Finset.card_eq_one.mp hcard_erase
  have hb_erase : b ∈ e.erase x.1 := hbe ▸ Finset.mem_singleton_self b
  have hbe_mem : b ∈ e := (Finset.mem_erase.mp hb_erase).2
  have hbS : b ∈ S := heS hbe_mem
  have he_eq : e = {x.1, b} := by
    rw [← Finset.insert_erase hxe, hbe]
  refine ⟨⟨b, hbS⟩, ?_, ?_⟩
  · simpa [← he_eq] using heX
  intro y hyX
  have hnd : ¬ Disjoint ({x.1, y.1} : Finset α) ({x.1, b} : Finset α) :=
    Finset.not_disjoint_iff.mpr ⟨x.1, by simp, by simp⟩
  have heq : ({x.1, y.1} : Finset α) = {x.1, b} := by
    by_contra hne
    exact hnd (hX.disjoint_of_mem hyX (he_eq ▸ heX) hne)
  have hyx : y.1 ≠ x.1 := by
    intro heqyx
    have hcard1 : ({x.1, y.1} : Finset α).card = 1 := by simp [heqyx]
    have hcard2 := (mem_pairFinset.mp (hX.subset hyX)).2
    omega
  have hy_in : y.1 ∈ ({x.1, b} : Finset α) := heq ▸ by simp
  rcases Finset.mem_insert.mp hy_in with hyx' | hyb
  · exact (hyx hyx').elim
  · exact Subtype.ext (Finset.mem_singleton.mp hyb)

private noncomputable def ofPairPartition {α : Type*} [DecidableEq α]
    {S : Finset α} {X : Finset (Finset α)} (hX : IsPairPartition S X) :
    Equiv.Perm {a : α // a ∈ S} := by
  classical
  let f : {a : α // a ∈ S} → {b : α // b ∈ S} :=
    fun x ↦ Classical.choose (existsUnique_partner_of_isPairPartition hX x).exists
  have hf_mem : ∀ x, ({x.1, (f x).1} : Finset α) ∈ X :=
    fun x ↦ Classical.choose_spec (existsUnique_partner_of_isPairPartition hX x).exists
  have hf_inv : ∀ x, f (f x) = x := by
    intro x
    have hfx : ({(f x).1, x.1} : Finset α) ∈ X := by
      rw [Finset.pair_comm]
      exact hf_mem x
    exact ((existsUnique_partner_of_isPairPartition hX (f x)).unique (hf_mem (f x)) hfx)
  exact
    { toFun := f
      invFun := f
      left_inv := hf_inv
      right_inv := hf_inv }

private lemma ofPairPartition_mem {α : Type*} [DecidableEq α]
    {S : Finset α} {X : Finset (Finset α)} (hX : IsPairPartition S X)
    (x : {a : α // a ∈ S}) :
    ({x.1, (ofPairPartition hX x).1} : Finset α) ∈ X := by
  classical
  exact Classical.choose_spec (existsUnique_partner_of_isPairPartition hX x).exists

private lemma isPairing_ofPairPartition {α : Type*} [DecidableEq α]
    {S : Finset α} {X : Finset (Finset α)} (hX : IsPairPartition S X) :
    SimpleGraph.IsPairing (ofPairPartition hX) := by
  refine ⟨fun x ↦ (ofPairPartition hX).left_inv x, fun x hx ↦ ?_⟩
  have hmem := ofPairPartition_mem hX x
  have hcard2 := (mem_pairFinset.mp (hX.subset hmem)).2
  have hxval : (ofPairPartition hX x).1 = x.1 := congrArg Subtype.val hx
  rw [hxval, Finset.pair_eq_singleton, Finset.card_singleton] at hcard2
  omega

private lemma toPairPartition_ofPairPartition {α : Type*} [DecidableEq α]
    {S : Finset α} {X : Finset (Finset α)} (hX : IsPairPartition S X) :
    toPairPartition S (ofPairPartition hX) = X := by
  ext e
  rw [mem_toPairPartition]
  constructor
  · rintro ⟨x, rfl⟩
    exact ofPairPartition_mem hX x
  · intro heX
    obtain ⟨heS, he2⟩ := mem_pairFinset.mp (hX.subset heX)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
    have ha : a ∈ S := heS (by simp)
    have hb : b ∈ S := heS (by simp)
    have heX' : ({(⟨a, ha⟩ : {w // w ∈ S}).1, (⟨b, hb⟩ : {w // w ∈ S}).1} : Finset α) ∈ X := heX
    have huniq := (existsUnique_partner_of_isPairPartition hX ⟨a, ha⟩).unique
      (ofPairPartition_mem hX ⟨a, ha⟩) heX'
    exact ⟨⟨a, ha⟩, by rw [huniq]⟩

/-- `toPairPartition S` restricts to a bijection from `SimpleGraph.pairingFinset {x : α // x ∈ S}`
onto `pairPartitionFinset S`. -/
theorem bijOn_toPairPartition {α : Type*} [DecidableEq α] (S : Finset α) :
    Set.BijOn (toPairPartition S)
      (SimpleGraph.pairingFinset {x : α // x ∈ S} : Set (Equiv.Perm {x : α // x ∈ S}))
      (pairPartitionFinset S : Set (Finset (Finset α))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    exact mem_pairPartitionFinset.mpr
      (isPairPartition_toPairPartition (SimpleGraph.mem_pairingFinset.mp hσ))
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    have h₁ := SimpleGraph.mem_pairingFinset.mp hσ₁
    have h₂ := SimpleGraph.mem_pairingFinset.mp hσ₂
    ext x
    have hmem₁ : ({x.1, (σ₁ x).1} : Finset α) ∈ toPairPartition S σ₁ :=
      mem_toPairPartition.mpr ⟨x, rfl⟩
    rw [heq] at hmem₁
    have hne : x.1 ≠ (σ₁ x).1 := fun h ↦ h₁.apply_ne x (Subtype.ext h.symm)
    have hres := (pair_mem_toPairPartition h₂ hne x.2 (σ₁ x).2).mp hmem₁
    exact congrArg Subtype.val hres.symm
  · intro X hX
    have hXp : IsPairPartition S X := mem_pairPartitionFinset.mp hX
    exact ⟨ofPairPartition hXp, SimpleGraph.mem_pairingFinset.mpr (isPairing_ofPairPartition hXp),
      toPairPartition_ofPairPartition hXp⟩

/-- Explicit bijection between pair partitions of `S` and fixed-point-free involutions on
`{x : α // x ∈ S}`. -/
noncomputable def pairPartitionEquivPairing {α : Type*} [DecidableEq α] (S : Finset α) :
    pairPartitionFinset S ≃ SimpleGraph.pairingFinset {x : α // x ∈ S} :=
  ((bijOn_toPairPartition S).equiv (toPairPartition S)).symm

/-- The inverse of `pairPartitionEquivPairing S` acts via `toPairPartition S`. -/
@[simp]
theorem pairPartitionEquivPairing_symm_apply {α : Type*} [DecidableEq α] (S : Finset α)
    (σ : SimpleGraph.pairingFinset {x : α // x ∈ S}) :
    (((pairPartitionEquivPairing S).symm σ : pairPartitionFinset S) : Finset (Finset α)) =
      toPairPartition S σ.1 := rfl

/-- Under `pairPartitionEquivPairing S`, a pair `{a, b}` of distinct elements of `S` lies in `X` iff
the corresponding involution swaps `⟨a, ha⟩` and `⟨b, hb⟩`. -/
theorem pairPartitionEquivPairing_apply_eq_iff {α : Type*} [DecidableEq α] {S : Finset α}
    (X : pairPartitionFinset S) {a b : α} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) :
    (pairPartitionEquivPairing S X).1 ⟨a, ha⟩ = ⟨b, hb⟩ ↔
      ({a, b} : Finset α) ∈ (X : Finset (Finset α)) := by
  have hsymm : ((pairPartitionEquivPairing S).symm (pairPartitionEquivPairing S X) :
      Finset (Finset α)) = X.1 := by
    rw [Equiv.symm_apply_apply]
  have hmem : X.1 = toPairPartition S (pairPartitionEquivPairing S X).1 := by
    rw [← hsymm, pairPartitionEquivPairing_symm_apply]
  rw [hmem]
  exact (pair_mem_toPairPartition
    (SimpleGraph.mem_pairingFinset.mp (pairPartitionEquivPairing S X).2) hab ha hb).symm

/-- The number of pair partitions of `S` equals the number of pairings on `{x : α // x ∈ S}`. -/
theorem card_pairPartitionFinset_eq_card_pairingFinset {α : Type*} [DecidableEq α] (S : Finset α) :
    #(pairPartitionFinset S) = #(SimpleGraph.pairingFinset {x : α // x ∈ S}) := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (pairPartitionEquivPairing S)

/-- Exact double-factorial enumeration: if `S.card = 2 * k`, then
`#(pairPartitionFinset S) = (2 * k - 1)‼`. -/
theorem card_pairPartitionFinset {α : Type*} [DecidableEq α] {S : Finset α} {k : ℕ}
    (hcard : S.card = 2 * k) :
    #(pairPartitionFinset S) = (2 * k - 1)‼ := by
  rw [card_pairPartitionFinset_eq_card_pairingFinset]
  exact SimpleGraph.card_pairingFinset (by simpa using hcard)

/-- `pairPartitionFinset S` is nonempty if and only if `S.card` is even. -/
theorem pairPartitionFinset_nonempty_iff {α : Type*} [DecidableEq α] {S : Finset α} :
    (pairPartitionFinset S).Nonempty ↔ Even S.card := by
  rw [← Finset.card_pos, card_pairPartitionFinset_eq_card_pairingFinset, Finset.card_pos,
    SimpleGraph.pairingFinset_nonempty_iff, Fintype.card_coe]

end PairPartitionFinset

/-! ### 3. Uniform pair-partition measure and exact 1- and 2-pair marginals -/

section UniformPairPartitionMeasure

/-- The uniform probability measure on all pair partitions of a finite set `S : Finset α`, defined
as `ProbabilityTheory.uniformOn (pairPartitionFinset S : Set (Finset (Finset α)))`. -/
noncomputable def uniformPairPartitionMeasure {α : Type*} [DecidableEq α] (S : Finset α)
    [MeasurableSpace (Finset (Finset α))] : Measure (Finset (Finset α)) :=
  uniformOn (pairPartitionFinset S : Set (Finset (Finset α)))

/-- Definitional equality for `ProbabilityTheory.uniformPairPartitionMeasure`. -/
theorem uniformPairPartitionMeasure_def {α : Type*} [DecidableEq α] (S : Finset α)
    [MeasurableSpace (Finset (Finset α))] :
    uniformPairPartitionMeasure S =
      uniformOn (pairPartitionFinset S : Set (Finset (Finset α))) := rfl

/-- When `S.card` is even, `uniformPairPartitionMeasure S` is a probability measure. -/
theorem isProbabilityMeasure_uniformPairPartitionMeasure {α : Type*} [DecidableEq α]
    {S : Finset α} [MeasurableSpace (Finset (Finset α))]
    [MeasurableSingletonClass (Finset (Finset α))] (heven : Even S.card) :
    IsProbabilityMeasure (uniformPairPartitionMeasure S) :=
  isProbabilityMeasure_uniformOn (pairPartitionFinset S).finite_toSet
    (Finset.coe_nonempty.mpr (pairPartitionFinset_nonempty_iff.mpr heven))

/-- Singleton `ℝ≥0∞` mass of `uniformPairPartitionMeasure S`. -/
@[simp]
theorem uniformPairPartitionMeasure_singleton {α : Type*} [DecidableEq α] {S : Finset α}
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (X : Finset (Finset α)) :
    uniformPairPartitionMeasure S {X} =
      if IsPairPartition S X then (#(pairPartitionFinset S) : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformPairPartitionMeasure_def, Finset.uniformOn_coe_finset_apply_singleton]
  by_cases hX : IsPairPartition S X
  · rw [ite_eq_left (mem_pairPartitionFinset.mpr hX), ite_eq_left hX]
  · rw [ite_eq_right (fun h ↦ hX (mem_pairPartitionFinset.mp h)), ite_eq_right hX]

/-- A sample from `uniformPairPartitionMeasure S` lies in `pairPartitionFinset S` almost surely. -/
theorem ae_mem_pairPartitionFinset {α : Type*} [DecidableEq α] (S : Finset α)
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))] :
    ∀ᵐ X ∂uniformPairPartitionMeasure S, X ∈ pairPartitionFinset S := by
  rw [ae_iff]
  have hcompl : {X : Finset (Finset α) | ¬ X ∈ pairPartitionFinset S} =
      (pairPartitionFinset S : Set (Finset (Finset α)))ᶜ := rfl
  rw [hcompl, uniformPairPartitionMeasure_def,
    ← uniformOn_inter_self (pairPartitionFinset S).finite_toSet, Set.inter_compl_self,
    measure_empty]

/-- Real-valued probability of an arbitrary predicate `P` under `uniformPairPartitionMeasure S`,
expressed as a normalized cardinality ratio over `pairPartitionFinset S`. -/
theorem uniformPairPartitionMeasure_real_setOf {α : Type*} [DecidableEq α] (S : Finset α)
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (P : Finset (Finset α) → Prop) [DecidablePred P] :
    (uniformPairPartitionMeasure S).real {X | P X} =
      (#((pairPartitionFinset S).filter P) : ℝ) / #(pairPartitionFinset S) := by
  have hinter : (pairPartitionFinset S : Set (Finset (Finset α))) ∩ {X | P X} =
      (((pairPartitionFinset S).filter P : Finset (Finset (Finset α))) :
        Set (Finset (Finset α))) := by
    ext X
    simp
  rw [measureReal_def, uniformPairPartitionMeasure_def,
    ← uniformOn_inter_self (pairPartitionFinset S).finite_toSet, hinter, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset P _), ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Pushing forward the uniform pairing measure on `{x : α // x ∈ S}` along `toPairPartition S`
yields `uniformPairPartitionMeasure S`. -/
theorem map_uniformPairingMeasure_eq_uniformPairPartitionMeasure
    {α : Type*} [DecidableEq α] (S : Finset α)
    [MeasurableSpace (Equiv.Perm {x : α // x ∈ S})]
    [MeasurableSingletonClass (Equiv.Perm {x : α // x ∈ S})]
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))] :
    (SimpleGraph.uniformPairingMeasure {x : α // x ∈ S}).map (toPairPartition S) =
      uniformPairPartitionMeasure S := by
  rw [SimpleGraph.uniformPairingMeasure_def, uniformPairPartitionMeasure_def]
  exact (bijOn_toPairPartition S).map_uniformOn

private lemma measureReal_uniformPairPartitionMeasure_eq_uniformPairingMeasure
    {α : Type*} [DecidableEq α] (S : Finset α)
    [MeasurableSpace (Equiv.Perm {x : α // x ∈ S})]
    [MeasurableSingletonClass (Equiv.Perm {x : α // x ∈ S})]
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (P : Finset (Finset α) → Prop) (Q : Equiv.Perm {x : α // x ∈ S} → Prop)
    (hPQ : ∀ σ, SimpleGraph.IsPairing σ → (P (toPairPartition S σ) ↔ Q σ)) :
    (uniformPairPartitionMeasure S).real {X | P X} =
      (SimpleGraph.uniformPairingMeasure {x : α // x ∈ S}).real {σ | Q σ} := by
  classical
  let T : Finset (Finset (Finset α)) := (pairPartitionFinset S).filter P
  have hinterT : (pairPartitionFinset S : Set (Finset (Finset α))) ∩ {X | P X} =
      (T : Set (Finset (Finset α))) := by
    ext X
    simp [T]
  have hmeas_lhs : uniformPairPartitionMeasure S {X | P X} =
      ((SimpleGraph.uniformPairingMeasure {x : α // x ∈ S}).map (toPairPartition S))
        (T : Set (Finset (Finset α))) := by
    rw [map_uniformPairingMeasure_eq_uniformPairPartitionMeasure, uniformPairPartitionMeasure_def,
      ← uniformOn_inter_self (pairPartitionFinset S).finite_toSet, hinterT]
  have hmap : ((SimpleGraph.uniformPairingMeasure {x : α // x ∈ S}).map (toPairPartition S))
        (T : Set (Finset (Finset α))) =
      SimpleGraph.uniformPairingMeasure {x : α // x ∈ S}
        ((toPairPartition S) ⁻¹' (T : Set (Finset (Finset α)))) := by
    rw [SimpleGraph.uniformPairingMeasure_def]
    exact Measure.map_apply_of_aemeasurable
      (Finset.aemeasurable_uniformOn_finset (SimpleGraph.pairingFinset {x : α // x ∈ S})
        (toPairPartition S))
      T.measurableSet
  have hinter_perm :
      (SimpleGraph.pairingFinset {x : α // x ∈ S} : Set (Equiv.Perm {x : α // x ∈ S})) ∩
          ((toPairPartition S) ⁻¹' (T : Set (Finset (Finset α)))) =
        (SimpleGraph.pairingFinset {x : α // x ∈ S} : Set (Equiv.Perm {x : α // x ∈ S})) ∩
          {σ | Q σ} := by
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe, SimpleGraph.mem_pairingFinset,
      Set.mem_ofPred_eq, T, Finset.mem_filter, mem_pairPartitionFinset]
    constructor
    · rintro ⟨hσ, -, hP⟩
      exact ⟨hσ, (hPQ σ hσ).mp hP⟩
    · rintro ⟨hσ, hQ⟩
      exact ⟨hσ, isPairPartition_toPairPartition hσ, (hPQ σ hσ).mpr hQ⟩
  have hmeas_eq : uniformPairPartitionMeasure S {X | P X} =
      SimpleGraph.uniformPairingMeasure {x : α // x ∈ S} {σ | Q σ} := by
    rw [hmeas_lhs, hmap, SimpleGraph.uniformPairingMeasure_def,
      ← uniformOn_inter_self (SimpleGraph.pairingFinset {x : α // x ∈ S}).finite_toSet,
      hinter_perm, uniformOn_inter_self (SimpleGraph.pairingFinset {x : α // x ∈ S}).finite_toSet]
  simp only [measureReal_def, hmeas_eq]

/-- **Single-pair marginal**: if `S.card` is even and `e ∈ pairFinset S`, the probability that
`e` belongs to a uniform pair partition of `S` is `1 / (S.card - 1)`. -/
theorem uniformPairPartitionMeasure_real_mem {α : Type*} [DecidableEq α] {S : Finset α}
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (heven : Even S.card) {e : Finset α} (he : e ∈ pairFinset S) :
    (uniformPairPartitionMeasure S).real {X | e ∈ X} = 1 / ((S.card : ℝ) - 1) := by
  obtain ⟨heS, he2⟩ := mem_pairFinset.mp he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
  have ha : a ∈ S := heS (by simp)
  have hb : b ∈ S := heS (by simp)
  let _ : MeasurableSpace (Equiv.Perm {x : α // x ∈ S}) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm {x : α // x ∈ S}) := ⟨fun _ ↦ trivial⟩
  rw [measureReal_uniformPairPartitionMeasure_eq_uniformPairingMeasure S
    (fun X ↦ ({a, b} : Finset α) ∈ X) (fun σ ↦ σ ⟨a, ha⟩ = ⟨b, hb⟩)
    (fun _ hσ ↦ pair_mem_toPairPartition hσ hab ha hb)]
  have hne : (⟨a, ha⟩ : {x : α // x ∈ S}) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
  have heven' : Even (Fintype.card {x : α // x ∈ S}) := by simpa using heven
  rw [SimpleGraph.uniformPairingMeasure_real_pair hne heven', Fintype.card_coe]

/-- **Two-disjoint-pair marginal**: if `S.card` is even and `e, f ∈ pairFinset S` are disjoint,
the probability that both `e` and `f` belong to a uniform pair partition of `S` is
`1 / ((S.card - 1) * (S.card - 3))`. -/
theorem uniformPairPartitionMeasure_real_mem_pair {α : Type*} [DecidableEq α] {S : Finset α}
    [MeasurableSpace (Finset (Finset α))] [MeasurableSingletonClass (Finset (Finset α))]
    (heven : Even S.card) {e f : Finset α} (he : e ∈ pairFinset S) (hf : f ∈ pairFinset S)
    (hdisj : Disjoint e f) :
    (uniformPairPartitionMeasure S).real {X | e ∈ X ∧ f ∈ X} =
      1 / (((S.card : ℝ) - 1) * ((S.card : ℝ) - 3)) := by
  obtain ⟨heS, he2⟩ := mem_pairFinset.mp he
  obtain ⟨hfS, hf2⟩ := mem_pairFinset.mp hf
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he2
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hf2
  have ha : a ∈ S := heS (by simp)
  have hb : b ∈ S := heS (by simp)
  have hc : c ∈ S := hfS (by simp)
  have hd : d ∈ S := hfS (by simp)
  have hac : a ≠ c := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _) (Finset.mem_insert_self a _)
  have had : a ≠ d := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self a))
  have hbc : b ≠ c := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (Finset.mem_insert_self b _)
  have hbd : b ≠ d := by
    rintro rfl
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  let u : Fin 2 → {x : α // x ∈ S} := fun i ↦ if i.1 = 0 then ⟨a, ha⟩ else ⟨c, hc⟩
  let v : Fin 2 → {x : α // x ∈ S} := fun i ↦ if i.1 = 0 then ⟨b, hb⟩ else ⟨d, hd⟩
  have hinj : Function.Injective (Sum.elim u v) := by
    rintro (i | i) (j | j) h <;> fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val h) hac
    · exact absurd (congrArg Subtype.val h).symm hac
    · rfl
    · exact absurd (congrArg Subtype.val h) hab
    · exact absurd (congrArg Subtype.val h) had
    · exact absurd (congrArg Subtype.val h).symm hbc
    · exact absurd (congrArg Subtype.val h) hcd
    · exact absurd (congrArg Subtype.val h).symm hab
    · exact absurd (congrArg Subtype.val h) hbc
    · exact absurd (congrArg Subtype.val h).symm had
    · exact absurd (congrArg Subtype.val h).symm hcd
    · rfl
    · exact absurd (congrArg Subtype.val h) hbd
    · exact absurd (congrArg Subtype.val h).symm hbd
    · rfl
  let _ : MeasurableSpace (Equiv.Perm {x : α // x ∈ S}) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm {x : α // x ∈ S}) := ⟨fun _ ↦ trivial⟩
  have hPQ : ∀ σ : Equiv.Perm {x : α // x ∈ S}, SimpleGraph.IsPairing σ →
      ((({a, b} : Finset α) ∈ toPairPartition S σ ∧ ({c, d} : Finset α) ∈ toPairPartition S σ) ↔
        ∀ i : Fin 2, σ (u i) = v i) := by
    intro σ hσ
    rw [pair_mem_toPairPartition hσ hab ha hb, pair_mem_toPairPartition hσ hcd hc hd]
    constructor
    · intro ⟨h1, h2⟩ i
      fin_cases i
      · exact h1
      · exact h2
    · intro hall
      exact ⟨hall 0, hall 1⟩
  rw [measureReal_uniformPairPartitionMeasure_eq_uniformPairingMeasure S
    (fun X ↦ ({a, b} : Finset α) ∈ X ∧ ({c, d} : Finset α) ∈ X)
    (fun σ ↦ ∀ i : Fin 2, σ (u i) = v i) hPQ]
  have heven' : Even (Fintype.card {x : α // x ∈ S}) := by simpa using heven
  rw [SimpleGraph.uniformPairingMeasure_real_pairs hinj heven', Fintype.card_coe]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  congr 1
  simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_one, mul_one]
  ring

/-- Two distinct non-disjoint pairs cannot both appear in any pair partition of `S`, so their
joint marginal probability under `uniformPairPartitionMeasure S` is `0`. -/
theorem uniformPairPartitionMeasure_real_mem_pair_of_not_disjoint {α : Type*} [DecidableEq α]
    {S : Finset α} [MeasurableSpace (Finset (Finset α))]
    [MeasurableSingletonClass (Finset (Finset α))]
    {e f : Finset α} (hne : e ≠ f) (hnd : ¬ Disjoint e f) :
    (uniformPairPartitionMeasure S).real {X | e ∈ X ∧ f ∈ X} = 0 := by
  have hinter : (pairPartitionFinset S : Set (Finset (Finset α))) ∩ {X | e ∈ X ∧ f ∈ X} = ∅ := by
    ext X
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_pairPartitionFinset, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hX he hf
    exact hnd (hX.disjoint_of_mem he hf hne)
  rw [measureReal_def, uniformPairPartitionMeasure_def,
    ← uniformOn_inter_self (pairPartitionFinset S).finite_toSet, hinter, measure_empty,
    ENNReal.toReal_zero]

end UniformPairPartitionMeasure

/-! ### 4. Concrete nontrivial witnesses on `Fin 4` and `Fin 3` -/

section Witnesses

/-- Positive and negative witnesses for `IsPairPartition` on `Fin 4` together with a parity
obstruction on `Fin 3`. -/
theorem exists_nontrivial_isPairPartition_and_not :
    (∃ X : Finset (Finset (Fin 4)), IsPairPartition Finset.univ X) ∧
      (∃ Y : Finset (Finset (Fin 4)), ¬ IsPairPartition Finset.univ Y) ∧
      (∀ Z : Finset (Finset (Fin 3)), ¬ IsPairPartition Finset.univ Z) := by
  refine ⟨⟨{{0, 1}, {2, 3}}, by decide⟩, ⟨{{0, 1}, {1, 2}}, by decide⟩, fun Z hZ ↦ ?_⟩
  have heven := even_card_of_isPairPartition hZ
  exact absurd heven (by decide)

/-- On `Fin 4`, there are exactly `(4 - 1)‼ = 3` pair partitions. -/
theorem card_pairPartitionFinset_fin_four :
    #(pairPartitionFinset (Finset.univ : Finset (Fin 4))) = 3 := by
  rw [card_pairPartitionFinset (k := 2) (by decide)]
  decide

end Witnesses

end ProbabilityTheory
