module

public import PaperLib.NumberTheory.Additive.CompleteSequence.Basic
public import PaperLib.RingTheory.PowerSeries.UltrametricProduct

/-!
# Subset-Sum Multiplicity and Generating Functions

This module develops the theory of finite subset-sum representation sets and multiplicities,
distinct-value subset sums and their bijection with index-subset sums under injectivity, injective
summand-insertion multiplicity bounds, `C`-fold completeness and its tail-shift lifting theorem,
binary subset-sum uniqueness, and the formal power series generating function
`∏_{i=0}^∞ (1 + X^{a_i})` in `ℤ⟦X⟧`.

## Main declarations

- `PaperLib.Nat.subsetSumSet`, `PaperLib.Nat.subsetSumSet_def`,
  `PaperLib.Nat.mem_subsetSumSet_iff`, `PaperLib.Nat.prefixSubsetSumFinset`,
  `PaperLib.Nat.prefixSubsetSumFinset_def`, `PaperLib.Nat.mem_prefixSubsetSumFinset_iff`,
  `PaperLib.Nat.subsetSumCount`, `PaperLib.Nat.subsetSumCount_def`,
  `PaperLib.Nat.subset_range_of_mem_subsetSumSet_of_forall_ge_gt`,
  `PaperLib.Nat.subsetSumSet_eq_coe_prefixSubsetSumFinset`,
  `PaperLib.Nat.subsetSumCount_eq_card_prefixSubsetSumFinset`, `PaperLib.Nat.finite_subsetSumSet`,
  `PaperLib.Nat.subsetSumCount_pos_iff`, `PaperLib.Nat.subsetSumCount_zero_of_pos`: index-subset
  representation sets, prefix cutoffs, finiteness under divergence to infinity, and multiplicity
  counts.
- `PaperLib.Nat.distinctValueSumSet`, `PaperLib.Nat.distinctValueSumSet_def`,
  `PaperLib.Nat.mem_distinctValueSumSet_iff`, `PaperLib.Nat.distinctValueSumCount`,
  `PaperLib.Nat.distinctValueSumCount_def`, `PaperLib.Nat.distinctValueSums`,
  `PaperLib.Nat.distinctValueSums_def`, `PaperLib.Nat.mem_distinctValueSums_iff`,
  `PaperLib.Nat.finite_distinctValueSumSet_of_pos`,
  `PaperLib.Nat.distinctValueSumCount_pos_iff_of_pos`,
  `PaperLib.Nat.distinctValueSums_subset_subsetSums`,
  `PaperLib.Nat.subsetSumSetEquivDistinctValueSumSet`,
  `PaperLib.Nat.subsetSumSetEquivDistinctValueSumSet_apply`,
  `PaperLib.Nat.subsetSumSetEquivDistinctValueSumSet_symm_apply`,
  `PaperLib.Nat.subsetSumCount_eq_distinctValueSumCount`,
  `PaperLib.Nat.distinctValueSums_eq_subsetSums`: distinct-value subset sums and their
  equivalence with index-subset sums when `a` is injective.
- `PaperLib.Nat.subsetSumCount_le_subsetSumCount_add`,
  `PaperLib.Nat.distinctValueSumCount_le_distinctValueSumCount_add`,
  `PaperLib.Nat.subsetSumCount_comp_le`: multiplicity monotonicity under inserting a strictly larger
  summand and under injective reindexing.
- `PaperLib.Nat.IsMultiplicityCompleteSeq`, `PaperLib.Nat.isMultiplicityCompleteSeq_def`,
  `PaperLib.Nat.isMultiplicityCompleteSeq_iff`, `PaperLib.Nat.isMultiplicityCompleteSeq_zero`,
  `PaperLib.Nat.IsMultiplicityCompleteSeq.mono`, `PaperLib.Nat.isMultiplicityCompleteSeq_one_iff`,
  `PaperLib.Nat.IsMultiplicityCompleteSeq.of_comp_injective`,
  `PaperLib.Nat.isMultiplicityCompleteSeq_of_forall_shift`, `PaperLib.Nat.subsetSumCount_two_pow`,
  `PaperLib.Nat.not_isMultiplicityCompleteSeq_two_pow_two`: `C`-fold completeness, lifting
  completeness of all tail shifts to arbitrary multiplicity `C`, and the powers-of-two uniqueness
  witness showing sharpness of the tail-shift hypothesis.
- `PaperLib.Nat.subsetSumGenFun`, `PaperLib.Nat.subsetSumGenFun_def`,
  `PaperLib.Nat.hasCofiniteOrderTendsto_X_pow`, `PaperLib.Nat.coeff_prod_one_add_X_pow`,
  `PaperLib.Nat.coeff_prod_range_one_add_X_pow`, `PaperLib.Nat.coeff_subsetSumGenFun`: the formal
  infinite product `∏_{i=0}^∞ (1 + X^{a_i})` in `PowerSeries ℤ` and the identity equating its
  `n`-th coefficient with `subsetSumCount a n`.

## References

- J. L. Brown, *Note on Complete Sequences of Integers*, Amer. Math. Monthly **68** (1961), no. 6,
  557, `doi:10.2307/2311150`.
- J. Folkman, *On the Representation of Integers as Sums of Distinct Terms from a Fixed Sequence*,
  Canad. J. Math. **18** (1966), 643–655, `doi:10.4153/cjm-1966-065-2`.
- H. Halberstam and K. F. Roth, *Sequences*, Springer, 1983, ISBN `978-0-387-90801-4`,
  `doi:10.1007/978-1-4613-8227-0`.
- M. B. Nathanson, *Additive Number Theory*, Springer, 1996, ISBN `9781441928481`,
  `doi:10.1007/978-1-4757-3845-2`.
-/

public section

namespace PaperLib.Nat

/-! ### 1. Index-Subset Representation Sets and Multiplicity -/

/-- The set of finite index subsets `F : Finset ℕ` whose subset sum `∑ i ∈ F, a i` equals `n`. -/
@[expose] def subsetSumSet (a : ℕ → ℕ) (n : ℕ) : Set (Finset ℕ) :=
  {F : Finset ℕ | ∑ i ∈ F, a i = n}

/-- Definitional equality for `PaperLib.Nat.subsetSumSet`. -/
theorem subsetSumSet_def (a : ℕ → ℕ) (n : ℕ) :
    subsetSumSet a n = {F : Finset ℕ | ∑ i ∈ F, a i = n} :=
  rfl

/-- Membership characterization for `PaperLib.Nat.subsetSumSet`. -/
@[simp, grind =]
theorem mem_subsetSumSet_iff {a : ℕ → ℕ} {n : ℕ} {F : Finset ℕ} :
    F ∈ subsetSumSet a n ↔ ∑ i ∈ F, a i = n :=
  Iff.rfl

/-- The `Finset` of finite index subsets `F ⊆ Finset.range M` whose subset sum `∑ i ∈ F, a i`
equals `n`. -/
@[expose] def prefixSubsetSumFinset (a : ℕ → ℕ) (M n : ℕ) : Finset (Finset ℕ) :=
  (Finset.range M).powerset.filter (fun F ↦ ∑ i ∈ F, a i = n)

/-- Definitional equality for `PaperLib.Nat.prefixSubsetSumFinset`. -/
theorem prefixSubsetSumFinset_def (a : ℕ → ℕ) (M n : ℕ) :
    prefixSubsetSumFinset a M n =
      (Finset.range M).powerset.filter (fun F ↦ ∑ i ∈ F, a i = n) :=
  rfl

/-- Membership characterization for `PaperLib.Nat.prefixSubsetSumFinset`. -/
@[simp, grind =]
theorem mem_prefixSubsetSumFinset_iff {a : ℕ → ℕ} {M n : ℕ} {F : Finset ℕ} :
    F ∈ prefixSubsetSumFinset a M n ↔ F ⊆ Finset.range M ∧ ∑ i ∈ F, a i = n := by
  simp [prefixSubsetSumFinset]

/-- The multiplicity of `n` as a finite subset sum of `a : ℕ → ℕ`, defined as
`Nat.card (subsetSumSet a n)` (and equal to `0` if `subsetSumSet a n` is infinite). -/
@[expose] noncomputable def subsetSumCount (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card (subsetSumSet a n)

/-- Definitional equality for `PaperLib.Nat.subsetSumCount`. -/
theorem subsetSumCount_def (a : ℕ → ℕ) (n : ℕ) :
    subsetSumCount a n = Nat.card (subsetSumSet a n) :=
  rfl

/-- If `n < a i` for every index `i ≥ M`, then every index subset `F ∈ subsetSumSet a n` is
contained in `Finset.range M`. -/
theorem subset_range_of_mem_subsetSumSet_of_forall_ge_gt {a : ℕ → ℕ} {M n : ℕ}
    (hgt : ∀ i ≥ M, n < a i) {F : Finset ℕ} (hF : F ∈ subsetSumSet a n) :
    F ⊆ Finset.range M := by
  intro i hi
  rw [Finset.mem_range]
  by_contra hni
  have hiM : M ≤ i := Nat.le_of_not_lt hni
  have hlt : n < a i := hgt i hiM
  have hle : a i ≤ ∑ j ∈ F, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  rw [mem_subsetSumSet_iff.mp hF] at hle
  omega

/-- If `n < a i` for all `i ≥ M`, then `subsetSumSet a n` coincides with the coercion of
`prefixSubsetSumFinset a M n`. -/
theorem subsetSumSet_eq_coe_prefixSubsetSumFinset {a : ℕ → ℕ} {M n : ℕ}
    (hgt : ∀ i ≥ M, n < a i) :
    subsetSumSet a n = (prefixSubsetSumFinset a M n : Set (Finset ℕ)) := by
  ext F
  simp only [mem_subsetSumSet_iff, Finset.mem_coe, mem_prefixSubsetSumFinset_iff]
  exact ⟨fun h ↦ ⟨subset_range_of_mem_subsetSumSet_of_forall_ge_gt hgt h, h⟩, fun h ↦ h.2⟩

/-- If `n < a i` for all `i ≥ M`, then `subsetSumCount a n` equals the cardinality of
`prefixSubsetSumFinset a M n`. -/
theorem subsetSumCount_eq_card_prefixSubsetSumFinset {a : ℕ → ℕ} {M n : ℕ}
    (hgt : ∀ i ≥ M, n < a i) :
    subsetSumCount a n = (prefixSubsetSumFinset a M n).card := by
  rw [subsetSumCount_def, subsetSumSet_eq_coe_prefixSubsetSumFinset hgt]
  exact Nat.card_eq_finsetCard (prefixSubsetSumFinset a M n)

/-- When `a` tends to infinity, `subsetSumSet a n` is finite for every `n : ℕ`. -/
theorem finite_subsetSumSet {a : ℕ → ℕ} (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (n : ℕ) : (subsetSumSet a n).Finite := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ha.eventually_gt_atTop n)
  rw [subsetSumSet_eq_coe_prefixSubsetSumFinset hM]
  exact (prefixSubsetSumFinset a M n).finite_toSet

/-- When `a` tends to infinity, `0 < subsetSumCount a n` holds if and only if
`n ∈ subsetSums a`. -/
theorem subsetSumCount_pos_iff {a : ℕ → ℕ} (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (n : ℕ) : 0 < subsetSumCount a n ↔ n ∈ subsetSums a := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ha.eventually_gt_atTop n)
  rw [subsetSumCount_eq_card_prefixSubsetSumFinset hM, Finset.card_pos, ← Finset.coe_nonempty,
    ← subsetSumSet_eq_coe_prefixSubsetSumFinset hM, mem_subsetSums_iff]
  rfl

/-- If every term of `a` is positive, then `0` has a unique subset-sum representation (the empty
index set), so `subsetSumCount a 0 = 1`. -/
theorem subsetSumCount_zero_of_pos {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) :
    subsetSumCount a 0 = 1 := by
  rw [subsetSumCount_eq_card_prefixSubsetSumFinset (M := 0) (fun i _ ↦ hpos i)]
  have hempty : prefixSubsetSumFinset a 0 0 = {∅} := by
    ext F; simp only [mem_prefixSubsetSumFinset_iff, Finset.range_zero, Finset.subset_empty,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
  rw [hempty]; rfl

/-! ### 2. Distinct-Value Subset Sums and Equivalence Under Injectivity -/

/-- The set of finite value subsets `V : Finset ℕ` contained in `Set.range a` whose elements sum
to `n`. -/
@[expose] def distinctValueSumSet (a : ℕ → ℕ) (n : ℕ) : Set (Finset ℕ) :=
  {V : Finset ℕ | (V : Set ℕ) ⊆ Set.range a ∧ ∑ v ∈ V, v = n}

/-- Definitional equality for `PaperLib.Nat.distinctValueSumSet`. -/
theorem distinctValueSumSet_def (a : ℕ → ℕ) (n : ℕ) :
    distinctValueSumSet a n = {V : Finset ℕ | (V : Set ℕ) ⊆ Set.range a ∧ ∑ v ∈ V, v = n} :=
  rfl

/-- Membership characterization for `PaperLib.Nat.distinctValueSumSet`. -/
@[simp, grind =]
theorem mem_distinctValueSumSet_iff {a : ℕ → ℕ} {n : ℕ} {V : Finset ℕ} :
    V ∈ distinctValueSumSet a n ↔ (V : Set ℕ) ⊆ Set.range a ∧ ∑ v ∈ V, v = n :=
  Iff.rfl

/-- The number of finite subsets `V ⊆ Set.range a` summing to `n`, defined as
`Nat.card (distinctValueSumSet a n)` (equal to `0` if `distinctValueSumSet a n` is infinite). -/
@[expose] noncomputable def distinctValueSumCount (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card (distinctValueSumSet a n)

/-- Definitional equality for `PaperLib.Nat.distinctValueSumCount`. -/
theorem distinctValueSumCount_def (a : ℕ → ℕ) (n : ℕ) :
    distinctValueSumCount a n = Nat.card (distinctValueSumSet a n) :=
  rfl

/-- The set of natural numbers representable as the sum of a finite subset of distinct values from
`Set.range a`. -/
@[expose] def distinctValueSums (a : ℕ → ℕ) : Set ℕ :=
  {n | (distinctValueSumSet a n).Nonempty}

/-- Definitional equality for `PaperLib.Nat.distinctValueSums`. -/
theorem distinctValueSums_def (a : ℕ → ℕ) :
    distinctValueSums a = {n | (distinctValueSumSet a n).Nonempty} :=
  rfl

/-- Membership characterization for `PaperLib.Nat.distinctValueSums`. -/
@[simp, grind =]
theorem mem_distinctValueSums_iff {a : ℕ → ℕ} {n : ℕ} :
    n ∈ distinctValueSums a ↔ (distinctValueSumSet a n).Nonempty :=
  Iff.rfl

/-- If every term of `a` is positive, then `distinctValueSumSet a n` is finite for all `n : ℕ`. -/
theorem finite_distinctValueSumSet_of_pos {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) (n : ℕ) :
    (distinctValueSumSet a n).Finite := by
  refine ((Finset.Icc 1 n).powerset.finite_toSet).subset fun V hV ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  obtain ⟨hVrange, hVsum⟩ := mem_distinctValueSumSet_iff.mp hV
  intro v hv
  obtain ⟨i, rfl⟩ := hVrange hv
  exact Finset.mem_Icc.mpr
    ⟨hpos i, hVsum ▸ Finset.single_le_sum (f := fun v ↦ v) (fun _ _ ↦ Nat.zero_le _) hv⟩

/-- When every term of `a` is positive, `0 < distinctValueSumCount a n` holds if and only if
`n ∈ distinctValueSums a`. -/
theorem distinctValueSumCount_pos_iff_of_pos {a : ℕ → ℕ} (hpos : ∀ i, 0 < a i) (n : ℕ) :
    0 < distinctValueSumCount a n ↔ n ∈ distinctValueSums a := by
  have hfin : Finite (distinctValueSumSet a n) :=
    (finite_distinctValueSumSet_of_pos hpos n).to_subtype
  rw [distinctValueSumCount_def, Nat.card_pos_iff, mem_distinctValueSums_iff, nonempty_subtype]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hfin⟩⟩

/-- Every sum of distinct values from `Set.range a` is a finite index-subset sum of `a`. -/
theorem distinctValueSums_subset_subsetSums (a : ℕ → ℕ) :
    distinctValueSums a ⊆ subsetSums a := by
  have hlift : ∀ V : Finset ℕ, (V : Set ℕ) ⊆ Set.range a →
      ∃ F : Finset ℕ, F.image a = V ∧ ∑ i ∈ F, a i = ∑ v ∈ V, v := by
    intro V
    induction V using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨∅, by simp, by simp⟩
    | insert v V hv ih =>
      intro hsub
      obtain ⟨i, rfl⟩ : v ∈ Set.range a := hsub (Finset.mem_insert_self v V)
      obtain ⟨F, hFimg, hFsum⟩ :=
        ih fun u hu ↦ hsub (Finset.mem_insert_of_mem hu)
      have hiF : i ∉ F := fun hmem ↦ hv (hFimg ▸ Finset.mem_image_of_mem a hmem)
      refine ⟨insert i F, ?_, ?_⟩
      · rw [Finset.image_insert, hFimg]
      · rw [Finset.sum_insert hiF, Finset.sum_insert hv, hFsum]
  rintro n ⟨V, hVrange, rfl⟩
  obtain ⟨F, _, hFsum⟩ := hlift V hVrange
  exact ⟨F, hFsum⟩

/-- When `a : ℕ → ℕ` is injective, imaging finite index subsets along `a` gives an equivalence
between `subsetSumSet a n` and `distinctValueSumSet a n`. -/
@[expose] noncomputable def subsetSumSetEquivDistinctValueSumSet {a : ℕ → ℕ}
    (hinj : Function.Injective a) (n : ℕ) :
    subsetSumSet a n ≃ distinctValueSumSet a n where
  toFun F :=
    ⟨F.1.image a, by
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_image]
        exact Set.image_subset_range a _
      · rw [Finset.sum_image (f := fun v ↦ v) (fun _ _ _ _ h ↦ hinj h),
          mem_subsetSumSet_iff.mp F.2]⟩
  invFun V :=
    ⟨V.1.preimage a hinj.injOn, by
      have himg : (V.1.preimage a hinj.injOn).image a = V.1 := by
        ext v
        simp only [Finset.mem_image, Finset.mem_preimage]
        refine ⟨fun ⟨i, hi, hiv⟩ ↦ hiv ▸ hi, fun hv ↦ ?_⟩
        obtain ⟨i, rfl⟩ := V.2.1 hv
        exact ⟨i, hv, rfl⟩
      rw [mem_subsetSumSet_iff, ← Finset.sum_image (f := fun v ↦ v) (fun _ _ _ _ h ↦ hinj h),
        himg, V.2.2]⟩
  left_inv F := by
    ext i
    simp only [Finset.mem_preimage, Finset.mem_image]
    exact ⟨fun ⟨j, hj, hja⟩ ↦ hinj hja ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  right_inv V := by
    ext v
    simp only [Finset.mem_image, Finset.mem_preimage]
    refine ⟨fun ⟨i, hi, hiv⟩ ↦ hiv ▸ hi, fun hv ↦ ?_⟩
    obtain ⟨i, rfl⟩ := V.2.1 hv
    exact ⟨i, hv, rfl⟩

/-- Forward evaluation of `PaperLib.Nat.subsetSumSetEquivDistinctValueSumSet` sends `F` to
`F.image a`. -/
@[simp, grind =]
theorem subsetSumSetEquivDistinctValueSumSet_apply {a : ℕ → ℕ}
    (hinj : Function.Injective a) (n : ℕ) (F : subsetSumSet a n) :
    (subsetSumSetEquivDistinctValueSumSet hinj n F : Finset ℕ) = (F : Finset ℕ).image a :=
  rfl

/-- Inverse evaluation of `PaperLib.Nat.subsetSumSetEquivDistinctValueSumSet` sends `V` to its
`Finset` preimage `V.preimage a hinj.injOn`. -/
@[simp, grind =]
theorem subsetSumSetEquivDistinctValueSumSet_symm_apply {a : ℕ → ℕ}
    (hinj : Function.Injective a) (n : ℕ) (V : distinctValueSumSet a n) :
    ((subsetSumSetEquivDistinctValueSumSet hinj n).symm V : Finset ℕ) =
      (V : Finset ℕ).preimage a hinj.injOn :=
  rfl

/-- For an injective sequence `a : ℕ → ℕ`, index-subset multiplicity and distinct-value
multiplicity coincide at every `n : ℕ`. -/
theorem subsetSumCount_eq_distinctValueSumCount {a : ℕ → ℕ} (hinj : Function.Injective a)
    (n : ℕ) : subsetSumCount a n = distinctValueSumCount a n := by
  rw [subsetSumCount_def, distinctValueSumCount_def]
  exact Nat.card_congr (subsetSumSetEquivDistinctValueSumSet hinj n)

/-- For an injective sequence `a : ℕ → ℕ`, the set of distinct-value subset sums equals
`subsetSums a`. -/
theorem distinctValueSums_eq_subsetSums {a : ℕ → ℕ} (hinj : Function.Injective a) :
    distinctValueSums a = subsetSums a := by
  refine Set.Subset.antisymm (distinctValueSums_subset_subsetSums a) ?_
  rintro n ⟨F, hF⟩
  exact ⟨subsetSumSetEquivDistinctValueSumSet hinj n ⟨F, hF⟩,
    (subsetSumSetEquivDistinctValueSumSet hinj n ⟨F, hF⟩).2⟩

/-! ### 3. Injective Summand-Insertion Bounds -/

/-- When `a` tends to infinity and `m < a k`, inserting the index `k` injects `subsetSumSet a m`
into `subsetSumSet a (m + a k)`, so `subsetSumCount a m ≤ subsetSumCount a (m + a k)`. -/
theorem subsetSumCount_le_subsetSumCount_add {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop) {k m : ℕ} (hlt : m < a k) :
    subsetSumCount a m ≤ subsetSumCount a (m + a k) := by
  have : Finite (subsetSumSet a (m + a k)) := (finite_subsetSumSet ha (m + a k)).to_subtype
  have hnotMem : ∀ F : subsetSumSet a m, k ∉ (F : Finset ℕ) := by
    intro F hkF
    have hle : a k ≤ ∑ i ∈ (F : Finset ℕ), a i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hkF
    rw [mem_subsetSumSet_iff.mp F.2] at hle
    omega
  refine Nat.card_le_card_of_injective
    (fun F : subsetSumSet a m ↦ ⟨insert k F.1, ?_⟩) ?_
  · rw [mem_subsetSumSet_iff, Finset.sum_insert (hnotMem F), mem_subsetSumSet_iff.mp F.2, add_comm]
  · intro F₁ F₂ hEq
    have hval : insert k F₁.1 = insert k F₂.1 := congrArg Subtype.val hEq
    have herase : (insert k F₁.1).erase k = (insert k F₂.1).erase k :=
      congrArg (fun S ↦ S.erase k) hval
    rw [Finset.erase_insert (hnotMem F₁), Finset.erase_insert (hnotMem F₂)] at herase
    exact Subtype.ext herase

/-- When every term of `a` is positive and `m < a k`, inserting the value `a k` injects
`distinctValueSumSet a m` into `distinctValueSumSet a (m + a k)`, giving
`distinctValueSumCount a m ≤ distinctValueSumCount a (m + a k)`. -/
theorem distinctValueSumCount_le_distinctValueSumCount_add {a : ℕ → ℕ}
    (hpos : ∀ i, 0 < a i) {k m : ℕ} (hlt : m < a k) :
    distinctValueSumCount a m ≤ distinctValueSumCount a (m + a k) := by
  have : Finite (distinctValueSumSet a (m + a k)) :=
    (finite_distinctValueSumSet_of_pos hpos (m + a k)).to_subtype
  have hnotMem : ∀ V : distinctValueSumSet a m, a k ∉ (V : Finset ℕ) := by
    intro V hakV
    have hle : a k ≤ ∑ v ∈ (V : Finset ℕ), v :=
      Finset.single_le_sum (f := fun v ↦ v) (fun _ _ ↦ Nat.zero_le _) hakV
    rw [V.2.2] at hle
    omega
  refine Nat.card_le_card_of_injective
    (fun V : distinctValueSumSet a m ↦ ⟨insert (a k) V.1, ?_, ?_⟩) ?_
  · rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨⟨k, rfl⟩, V.2.1⟩
  · rw [Finset.sum_insert (hnotMem V), V.2.2, add_comm]
  · intro V₁ V₂ hEq
    have hval : insert (a k) V₁.1 = insert (a k) V₂.1 := congrArg Subtype.val hEq
    have herase : (insert (a k) V₁.1).erase (a k) = (insert (a k) V₂.1).erase (a k) :=
      congrArg (fun S ↦ S.erase (a k)) hval
    rw [Finset.erase_insert (hnotMem V₁), Finset.erase_insert (hnotMem V₂)] at herase
    exact Subtype.ext herase

/-- When `a` tends to infinity and `f : ℕ → ℕ` is injective, reindexing along `f` cannot increase
subset-sum multiplicity: `subsetSumCount (a ∘ f) n ≤ subsetSumCount a n`. -/
theorem subsetSumCount_comp_le {a : ℕ → ℕ} (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    {f : ℕ → ℕ} (hf : Function.Injective f) (n : ℕ) :
    subsetSumCount (a ∘ f) n ≤ subsetSumCount a n := by
  have : Finite (subsetSumSet a n) := (finite_subsetSumSet ha n).to_subtype
  refine Nat.card_le_card_of_injective
    (fun F : subsetSumSet (a ∘ f) n ↦ ⟨F.1.image f, ?_⟩) ?_
  · rw [mem_subsetSumSet_iff, Finset.sum_image (fun _ _ _ _ h ↦ hf h)]
    exact mem_subsetSumSet_iff.mp F.2
  · intro F₁ F₂ hEq
    exact Subtype.ext (Finset.image_injective hf (congrArg Subtype.val hEq))

/-! ### 4. `C`-Fold Completeness and Tail-Shift Lifting -/

/-- A sequence `a : ℕ → ℕ` is `C`-fold complete (complete with multiplicity at least `C`) if every
sufficiently large natural number has at least `C` finite index-subset representations. -/
@[expose] def IsMultiplicityCompleteSeq (a : ℕ → ℕ) (C : ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, C ≤ subsetSumCount a n

/-- Definitional equality for `PaperLib.Nat.IsMultiplicityCompleteSeq`. -/
theorem isMultiplicityCompleteSeq_def (a : ℕ → ℕ) (C : ℕ) :
    IsMultiplicityCompleteSeq a C = (∀ᶠ n in Filter.atTop, C ≤ subsetSumCount a n) :=
  rfl

/-- Explicit threshold characterization of `PaperLib.Nat.IsMultiplicityCompleteSeq`. -/
@[grind =]
theorem isMultiplicityCompleteSeq_iff {a : ℕ → ℕ} {C : ℕ} :
    IsMultiplicityCompleteSeq a C ↔ ∃ N, ∀ n ≥ N, C ≤ subsetSumCount a n :=
  Filter.eventually_atTop

/-- Every sequence is `0`-fold complete. -/
theorem isMultiplicityCompleteSeq_zero (a : ℕ → ℕ) : IsMultiplicityCompleteSeq a 0 :=
  Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _

/-- Monotonicity of `IsMultiplicityCompleteSeq` in the multiplicity parameter `C`. -/
theorem IsMultiplicityCompleteSeq.mono {a : ℕ → ℕ} {C₁ C₂ : ℕ} (h : C₁ ≤ C₂) :
    IsMultiplicityCompleteSeq a C₂ → IsMultiplicityCompleteSeq a C₁ :=
  fun hC₂ ↦ Filter.Eventually.mono hC₂ fun _ hn ↦ h.trans hn

/-- When `a` tends to infinity, `1`-fold completeness is equivalent to `IsCompleteSeq a`. -/
theorem isMultiplicityCompleteSeq_one_iff {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop) :
    IsMultiplicityCompleteSeq a 1 ↔ IsCompleteSeq a := by
  rw [isMultiplicityCompleteSeq_def, isCompleteSeq_def]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, subsetSumCount_pos_iff ha n])

/-- When `a` tends to infinity, `C`-fold completeness passes from an injective subsequence `a ∘ f`
to the ambient sequence `a`. -/
theorem IsMultiplicityCompleteSeq.of_comp_injective {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop) {f : ℕ → ℕ} (hf : Function.Injective f)
    {C : ℕ} (h : IsMultiplicityCompleteSeq (a ∘ f) C) :
    IsMultiplicityCompleteSeq a C :=
  Filter.Eventually.mono h fun n hn ↦ hn.trans (subsetSumCount_comp_le ha hf n)

private lemma subsetSumCount_shift_succ_add_le {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop) (j : ℕ) {n : ℕ} (hle : a j ≤ n) :
    subsetSumCount (fun k ↦ a (k + (j + 1))) n +
        subsetSumCount (fun k ↦ a (k + (j + 1))) (n - a j) ≤
      subsetSumCount a n := by
  set b : ℕ → ℕ := fun k ↦ a (k + (j + 1))
  have hb : Filter.Tendsto b Filter.atTop Filter.atTop :=
    ha.comp (Filter.tendsto_add_atTop_nat (j + 1))
  have : Finite (subsetSumSet a n) := (finite_subsetSumSet ha n).to_subtype
  have : Finite (subsetSumSet b n) := (finite_subsetSumSet hb n).to_subtype
  have : Finite (subsetSumSet b (n - a j)) := (finite_subsetSumSet hb (n - a j)).to_subtype
  have hj_notMem : ∀ E : Finset ℕ, j ∉ E.image (· + (j + 1)) := by
    intro E hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    omega
  have hsum_img : ∀ E : Finset ℕ, ∑ i ∈ E.image (· + (j + 1)), a i = ∑ k ∈ E, b k :=
    fun E ↦ Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective (j + 1) h)
  let g : subsetSumSet b n ⊕ subsetSumSet b (n - a j) → subsetSumSet a n :=
    Sum.elim
      (fun E ↦ ⟨E.1.image (· + (j + 1)), by
        rw [mem_subsetSumSet_iff, hsum_img, mem_subsetSumSet_iff.mp E.2]⟩)
      (fun E ↦ ⟨insert j (E.1.image (· + (j + 1))), by
        rw [mem_subsetSumSet_iff, Finset.sum_insert (hj_notMem E.1), hsum_img,
          mem_subsetSumSet_iff.mp E.2]
        omega⟩)
  have hg : Function.Injective g := by
    rintro (E₁ | E₁) (E₂ | E₂) hEq
    · exact congrArg Sum.inl (Subtype.ext
        (Finset.image_injective (add_left_injective (j + 1)) (congrArg Subtype.val hEq)))
    · exfalso
      have hval : E₁.1.image (· + (j + 1)) = insert j (E₂.1.image (· + (j + 1))) :=
        congrArg Subtype.val hEq
      exact hj_notMem E₁.1 (hval ▸ Finset.mem_insert_self _ _)
    · exfalso
      have hval : insert j (E₁.1.image (· + (j + 1))) = E₂.1.image (· + (j + 1)) :=
        congrArg Subtype.val hEq
      exact hj_notMem E₂.1 (hval ▸ Finset.mem_insert_self _ _)
    · have herase : (insert j (E₁.1.image (· + (j + 1)))).erase j =
          (insert j (E₂.1.image (· + (j + 1)))).erase j :=
        congrArg (fun S ↦ S.erase j) (congrArg Subtype.val hEq)
      rw [Finset.erase_insert (hj_notMem E₁.1), Finset.erase_insert (hj_notMem E₂.1)] at herase
      exact congrArg Sum.inr (Subtype.ext
        (Finset.image_injective (add_left_injective (j + 1)) herase))
  calc
    subsetSumCount b n + subsetSumCount b (n - a j) =
        Nat.card (subsetSumSet b n ⊕ subsetSumSet b (n - a j)) :=
      (Nat.card_sum (α := subsetSumSet b n) (β := subsetSumSet b (n - a j))).symm
    _ ≤ subsetSumCount a n := Nat.card_le_card_of_injective g hg

/-- If `a : ℕ → ℕ` tends to infinity and every tail shift `k ↦ a (k + m)` is complete, then `a`
is `C`-fold complete for every `C : ℕ`. -/
theorem isMultiplicityCompleteSeq_of_forall_shift {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop)
    (hshift : ∀ m : ℕ, IsCompleteSeq (fun k ↦ a (k + m))) (C : ℕ) :
    IsMultiplicityCompleteSeq a C := by
  induction C generalizing a with
  | zero => exact isMultiplicityCompleteSeq_zero a
  | succ C ih =>
    obtain ⟨j, hj⟩ := (ha.eventually_gt_atTop 0).exists
    set b : ℕ → ℕ := fun k ↦ a (k + (j + 1))
    have hb : Filter.Tendsto b Filter.atTop Filter.atTop :=
      ha.comp (Filter.tendsto_add_atTop_nat (j + 1))
    have hb_shift : ∀ m : ℕ, IsCompleteSeq (fun k ↦ b (k + m)) := fun m ↦
      (hshift (m + (j + 1))).congr fun k ↦ by
        dsimp [b]
        rw [Nat.add_assoc]
    obtain ⟨N₁, hN₁⟩ := isMultiplicityCompleteSeq_iff.mp (ih hb hb_shift)
    obtain ⟨N₂, hN₂⟩ := isMultiplicityCompleteSeq_iff.mp
      ((isMultiplicityCompleteSeq_one_iff hb).mpr (hshift (j + 1)))
    rw [isMultiplicityCompleteSeq_iff]
    refine ⟨max N₁ N₂ + a j, fun n hn ↦ ?_⟩
    have hn₁ : C ≤ subsetSumCount b n := hN₁ n (by omega)
    have hn₂ : 1 ≤ subsetSumCount b (n - a j) := hN₂ (n - a j) (by omega)
    have hstep : subsetSumCount b n + subsetSumCount b (n - a j) ≤ subsetSumCount a n :=
      subsetSumCount_shift_succ_add_le ha j (n := n) (by omega)
    omega

private lemma sum_range_two_pow_lt (M : ℕ) : ∑ i ∈ Finset.range M, 2 ^ i < 2 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private lemma lt_sum_two_pow_of_lt_mem {A B : Finset ℕ} {M : ℕ} (hMA : M ∈ A)
    (hBM : ∀ j ∈ B, j < M) : ∑ j ∈ B, 2 ^ j < ∑ i ∈ A, 2 ^ i := by
  have hBsub : B ⊆ Finset.range M := fun j hj ↦ Finset.mem_range.mpr (hBM j hj)
  have h1 : ∑ j ∈ B, 2 ^ j ≤ ∑ j ∈ Finset.range M, 2 ^ j := Finset.sum_le_sum_of_subset hBsub
  have h2 : ∑ j ∈ Finset.range M, 2 ^ j < 2 ^ M := sum_range_two_pow_lt M
  have h3 : 2 ^ M ≤ ∑ i ∈ A, 2 ^ i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hMA
  omega

private lemma eq_of_sum_two_pow_eq {F G : Finset ℕ}
    (h : ∑ i ∈ F, 2 ^ i = ∑ i ∈ G, 2 ^ i) : F = G := by
  have hF : ∑ i ∈ F \ G, 2 ^ i + ∑ i ∈ F ∩ G, 2 ^ i = ∑ i ∈ F, 2 ^ i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter F G), Finset.sdiff_union_inter]
  have hG : ∑ i ∈ G \ F, 2 ^ i + ∑ i ∈ G ∩ F, 2 ^ i = ∑ i ∈ G, 2 ^ i := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter G F), Finset.sdiff_union_inter]
  rw [Finset.inter_comm G F] at hG
  have hdiff : ∑ i ∈ F \ G, 2 ^ i = ∑ i ∈ G \ F, 2 ^ i := by omega
  by_contra hne
  have hunion : ((F \ G) ∪ (G \ F)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
    have hFG : F ⊆ G := Finset.sdiff_eq_empty_iff_subset.mp hemp.1
    have hGF : G ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp hemp.2
    exact hne (Finset.Subset.antisymm hFG hGF)
  let M : ℕ := ((F \ G) ∪ (G \ F)).max' hunion
  have hMmem : M ∈ (F \ G) ∪ (G \ F) := Finset.max'_mem _ hunion
  rcases Finset.mem_union.mp hMmem with hMF | hMG
  · have hlt : ∑ j ∈ G \ F, 2 ^ j < ∑ i ∈ F \ G, 2 ^ i := by
      refine lt_sum_two_pow_of_lt_mem hMF fun j hj ↦ ?_
      have hjle : j ≤ M := Finset.le_max' _ j (Finset.mem_union_right _ hj)
      have hjne : j ≠ M := fun hEq ↦ (Finset.mem_sdiff.mp hMF).2 (hEq ▸ (Finset.mem_sdiff.mp hj).1)
      omega
    omega
  · have hlt : ∑ j ∈ F \ G, 2 ^ j < ∑ i ∈ G \ F, 2 ^ i := by
      refine lt_sum_two_pow_of_lt_mem hMG fun j hj ↦ ?_
      have hjle : j ≤ M := Finset.le_max' _ j (Finset.mem_union_left _ hj)
      have hjne : j ≠ M := fun hEq ↦ (Finset.mem_sdiff.mp hMG).2 (hEq ▸ (Finset.mem_sdiff.mp hj).1)
      omega
    omega

/-- Every natural number `n` has a unique representation as a finite subset sum of powers of two
`k ↦ 2 ^ k`, so `subsetSumCount (fun k ↦ 2 ^ k) n = 1`. -/
theorem subsetSumCount_two_pow (n : ℕ) : subsetSumCount (fun k ↦ 2 ^ k) n = 1 := by
  rw [subsetSumCount_def, Nat.card_eq_one_iff_exists]
  obtain ⟨F, hF⟩ := isStronglyCompleteSeq_iff.mp isStronglyCompleteSeq_two_pow n
  exact ⟨⟨F, hF⟩, fun ⟨G, hG⟩ ↦ Subtype.ext (eq_of_sum_two_pow_eq (hG.trans hF.symm))⟩

/-- The sequence `k ↦ 2 ^ k` is not `2`-fold complete, showing that completeness of `a` alone
(without completeness of its tail shifts) does not imply `2`-fold completeness. -/
theorem not_isMultiplicityCompleteSeq_two_pow_two :
    ¬ IsMultiplicityCompleteSeq (fun k ↦ 2 ^ k) 2 := by
  rw [isMultiplicityCompleteSeq_iff]
  rintro ⟨N, hN⟩
  have h := hN N (le_refl N)
  rw [subsetSumCount_two_pow] at h
  omega

/-! ### 5. Subset-Sum Formal Power Series Generating Function -/

/-- The formal power series generating function `∏_{i=0}^∞ (1 + X^{a_i})` in `PowerSeries ℤ`
associated with a sequence `a : ℕ → ℕ`. -/
@[expose] noncomputable def subsetSumGenFun (a : ℕ → ℕ) : PowerSeries ℤ :=
  PowerSeries.infProdOneAdd (fun i : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ a i)

/-- Definitional equality for `PaperLib.Nat.subsetSumGenFun`. -/
theorem subsetSumGenFun_def (a : ℕ → ℕ) :
    subsetSumGenFun a =
      PowerSeries.infProdOneAdd (fun i : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ a i) :=
  rfl

private lemma mem_range_of_coeff_X_pow_ne_zero {a : ℕ → ℕ} {M n : ℕ} (hM : ∀ i ≥ M, n < a i)
    {i : ℕ} (h : ∃ k ≤ n, PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℤ) ^ a i) ≠ 0) :
    i ∈ Finset.range M := by
  obtain ⟨k, hk, hne⟩ := h
  have hka : k = a i := by
    by_contra hka
    simp [PowerSeries.coeff_X_pow, hka] at hne
  rw [Finset.mem_range]
  by_contra hni
  have hlt : n < a i := hM i (Nat.le_of_not_lt hni)
  omega

/-- When `a` tends to infinity, the monomial family `i ↦ X ^ a i` in `PowerSeries ℤ` has cofinite
high-order vanishing. -/
theorem hasCofiniteOrderTendsto_X_pow {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop) :
    PowerSeries.HasCofiniteOrderTendsto
      (fun i : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ a i) := by
  rw [PowerSeries.hasCofiniteOrderTendsto_def]
  intro n
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ha.eventually_gt_atTop n)
  exact (Finset.range M).finite_toSet.subset fun _ hi ↦
    Finset.mem_coe.mpr (mem_range_of_coeff_X_pow_ne_zero hM hi)

/-- For any finite index set `s : Finset ℕ`, the `n`-th coefficient of
`∏ i ∈ s, (1 + X ^ a i)` in `PowerSeries ℤ` equals the number of subsets `F ⊆ s` with
`∑ i ∈ F, a i = n`. -/
theorem coeff_prod_one_add_X_pow (a : ℕ → ℕ) (s : Finset ℕ) (n : ℕ) :
    PowerSeries.coeff n (∏ i ∈ s, (1 + (PowerSeries.X : PowerSeries ℤ) ^ a i)) =
      ((s.powerset.filter (fun F ↦ ∑ i ∈ F, a i = n)).card : ℤ) := by
  rw [Finset.prod_one_add, map_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow, eq_comm (a := n)]
  rw [Finset.sum_boole]

/-- If `n < a i` for all `i ≥ M`, then the `n`-th coefficient of the prefix product
`∏ i ∈ Finset.range M, (1 + X ^ a i)` equals `(subsetSumCount a n : ℤ)`. -/
theorem coeff_prod_range_one_add_X_pow {a : ℕ → ℕ} {M n : ℕ} (hgt : ∀ i ≥ M, n < a i) :
    PowerSeries.coeff n (∏ i ∈ Finset.range M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ a i)) =
      (subsetSumCount a n : ℤ) := by
  rw [coeff_prod_one_add_X_pow, ← prefixSubsetSumFinset_def,
    subsetSumCount_eq_card_prefixSubsetSumFinset hgt]

/-- When `a` tends to infinity, the `n`-th coefficient of `subsetSumGenFun a` in `PowerSeries ℤ`
equals `(subsetSumCount a n : ℤ)`. -/
@[simp]
theorem coeff_subsetSumGenFun {a : ℕ → ℕ}
    (ha : Filter.Tendsto a Filter.atTop Filter.atTop) (n : ℕ) :
    PowerSeries.coeff n (subsetSumGenFun a) = (subsetSumCount a n : ℤ) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ha.eventually_gt_atTop n)
  rw [subsetSumGenFun_def,
    PowerSeries.coeff_infProdOneAdd_eq_coeff_prod (hasCofiniteOrderTendsto_X_pow ha)
      (fun _ hi ↦ mem_range_of_coeff_X_pow_ne_zero hM hi),
    coeff_prod_range_one_add_X_pow hM]

end PaperLib.Nat
