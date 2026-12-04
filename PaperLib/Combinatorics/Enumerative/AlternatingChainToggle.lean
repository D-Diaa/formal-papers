module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Preorder.Chain

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Alternating Chain Sums and Sign-Reversing Toggle Involutions

Algebraic framework for alternating sums over rooted inclusion chains `C ⊆ U.powerset` containing
`∅` (`Finset.chainsIn U`), built on Mathlib's canonical `IsChain (· ⊆ ·)` predicate and polymorphic
over arbitrary rings `[Ring R]`, commutative semirings `[CommSemiring R]`, and commutative rings
`[CommRing R]`.

## Main declarations

- **Chains**: `Finset.chainsIn`, `Finset.mem_chainsIn`, `Finset.card_pos_of_mem_chainsIn`,
  `Finset.card_le_of_mem_chainsIn`, `Finset.chainsIn_empty`, `Finset.sup_id_mem_of_isChain`,
  `Finset.filter_chainsIn_sup_id_eq`, `Finset.filter_chainsIn_sup_id_sdiff_eq`.
- **Toggle involution**: `Finset.chainToggleTarget`, `Finset.chainToggle`,
  `Finset.chainToggle_chainToggle`, `Finset.chainToggle_mem_chainsIn`,
  `Finset.neg_one_pow_card_chainToggle`, `Finset.prod_chainToggle_eq`.
- **One-weight cancellation**: `Finset.sum_chainsIn_neg_one_pow_eq_zero`,
  `Finset.sum_chainsIn_eq_zero_of_insert_absorb`, `Finset.chainMaxWeight`,
  `Finset.chainMaxWeight_eq_neg_one_pow`, `Finset.sum_chainsIn_eq_of_ssubset_absorb`,
  `Finset.sum_chainsIn_eq_of_subset_absorb`.
- **Two-weight cancellation**: `Finset.prod_add_eq_of_ssubset_mul_eq_zero`,
  `Finset.prod_add_eq_of_subset_mul_eq_zero`, `Finset.sum_chainsIn_filter_mem_eq_zero`,
  `Finset.chainMidTopWeight`, `Finset.sum_chainsIn_filter_mem_eq_mul_of_absorb`,
  `Finset.sum_chainsIn_filter_mem_eq_zero_of_ne`, `Finset.sum_chainsIn_add_eq_of_ssubset`,
  `Finset.sum_chainsIn_add_eq`.
- **Witnesses**: `Finset.chainsIn_fin2_witness`, `Finset.sum_chainsIn_add_eq_witness_top_int`,
  `Finset.sum_chainsIn_add_eq_of_ssubset_witness_top_int`,
  `Finset.sum_chainsIn_add_eq_witness_proper_int`,
  `Finset.sum_chainsIn_add_eq_counterexample_no_h_zero`,
  `Finset.sum_chainsIn_add_eq_counterexample_no_h_β0`.
-/

@[expose] public section

namespace Finset

/-! ### 1. Rooted Inclusion Chains (`chainsIn`) -/

section ChainsIn

variable {ι : Type*}

/-- Mathlib's `IsChain (· ⊆ ·)` on a finite family equals pairwise inclusion comparability. -/
theorem isChain_subset_finset_iff {C : Finset (Finset ι)} :
    IsChain (· ⊆ ·) (C : Set (Finset ι)) ↔ ∀ X ∈ C, ∀ Y ∈ C, X ⊆ Y ∨ Y ⊆ X := by
  refine ⟨fun h X hX Y hY ↦ ?_, fun h X hX Y hY _ ↦ h X hX Y hY⟩
  by_cases hXY : X = Y
  · exact Or.inl (hXY ▸ Subset.rfl)
  · exact h hX hY hXY

private lemma isChain_subset_of_subset {C₁ C₂ : Finset (Finset ι)} (hsub : C₁ ⊆ C₂)
    (hC₂ : IsChain (· ⊆ ·) (C₂ : Set (Finset ι))) :
    IsChain (· ⊆ ·) (C₁ : Set (Finset ι)) :=
  hC₂.mono (by exact_mod_cast hsub)

variable [DecidableEq ι]

private lemma subset_sup_id {C : Finset (Finset ι)} {X : Finset ι} (hX : X ∈ C) :
    X ⊆ C.sup id :=
  le_sup (f := id) hX

/-- Every nonempty inclusion chain `C` of finite subsets contains its union `C.sup id`. -/
theorem sup_id_mem_of_isChain {C : Finset (Finset ι)}
    (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) (hne : C.Nonempty) : C.sup id ∈ C := by
  induction C using Finset.cons_induction with
  | empty => exact absurd hne not_nonempty_empty
  | cons X s _ ih =>
    rw [sup_cons, id_eq]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · have hm := ih (isChain_subset_of_subset (subset_cons _) hC) hs
      rcases isChain_subset_finset_iff.mp hC X (mem_cons_self X s) (s.sup id)
        (mem_cons_of_mem hm) with hsub | hsup
      · rw [show X ⊔ s.sup id = s.sup id from union_eq_right.mpr hsub]; exact mem_cons_of_mem hm
      · rw [show X ⊔ s.sup id = X from union_eq_left.mpr hsup]; exact mem_cons_self X s

/-- The finite set of all inclusion chains `C ⊆ U.powerset` containing `∅`. -/
def chainsIn (U : Finset ι) : Finset (Finset (Finset ι)) :=
  U.powerset.powerset.filter fun C ↦ ∅ ∈ C ∧ ∀ X ∈ C, ∀ Y ∈ C, X ⊆ Y ∨ Y ⊆ X

theorem chainsIn_def (U : Finset ι) :
    chainsIn U =
      U.powerset.powerset.filter fun C ↦ ∅ ∈ C ∧ ∀ X ∈ C, ∀ Y ∈ C, X ⊆ Y ∨ Y ⊆ X :=
  rfl

@[simp]
theorem mem_chainsIn {U : Finset ι} {C : Finset (Finset ι)} :
    C ∈ chainsIn U ↔ ∅ ∈ C ∧ (∀ X ∈ C, X ⊆ U) ∧ IsChain (· ⊆ ·) (C : Set (Finset ι)) := by
  rw [chainsIn_def, mem_filter, mem_powerset, isChain_subset_finset_iff]
  exact ⟨fun ⟨hCU, h0, hch⟩ ↦ ⟨h0, fun _ hX ↦ mem_powerset.mp (hCU hX), hch⟩,
    fun ⟨h0, hCU, hch⟩ ↦ ⟨fun X hX ↦ mem_powerset.mpr (hCU X hX), h0, hch⟩⟩

/-- Every chain in `chainsIn U` has cardinality at least `1`. -/
theorem card_pos_of_mem_chainsIn {U : Finset ι} {C : Finset (Finset ι)} (hC : C ∈ chainsIn U) :
    1 ≤ C.card :=
  one_le_card.mpr ⟨∅, (mem_chainsIn.mp hC).1⟩

/-- Every chain in `chainsIn U` has cardinality at most `U.card + 1`. -/
theorem card_le_of_mem_chainsIn {U : Finset ι} {C : Finset (Finset ι)} (hC : C ∈ chainsIn U) :
    C.card ≤ U.card + 1 := by
  rcases mem_chainsIn.mp hC with ⟨_, hCU, hch⟩
  have hmaps : ∀ X ∈ C, X.card ∈ range (U.card + 1) :=
    fun X hX ↦ mem_range.mpr (Nat.lt_succ_of_le (card_le_card (hCU X hX)))
  have hinj : Set.InjOn Finset.card (C : Set (Finset ι)) := fun X hX Y hY hcard ↦ by
    rcases isChain_subset_finset_iff.mp hch X hX Y hY with hXY | hYX
    · exact eq_of_subset_of_card_le hXY (by omega)
    · exact (eq_of_subset_of_card_le hYX (by omega)).symm
  simpa using card_le_card_of_injOn Finset.card hmaps hinj

/-- The only rooted inclusion chain in `∅` is `{∅}`. -/
@[simp]
theorem chainsIn_empty : chainsIn (∅ : Finset ι) = {{∅}} := by
  ext C; simp only [mem_chainsIn, mem_singleton, subset_empty]
  exact ⟨fun ⟨h0, hCU, _⟩ ↦ ext fun X ↦ by simp only [mem_singleton]; exact ⟨hCU X, (· ▸ h0)⟩,
    fun h ↦ h ▸ ⟨mem_singleton_self ∅, fun _ hX ↦ mem_singleton.mp hX, by simp⟩⟩

/-- The trivial singleton chain `{∅}` belongs to `chainsIn U` for every `U`. -/
theorem singleton_empty_mem_chainsIn {U : Finset ι} : {∅} ∈ chainsIn U :=
  mem_chainsIn.mpr ⟨mem_singleton_self ∅,
    fun _ hX ↦ (mem_singleton.mp hX).symm ▸ empty_subset U, by simp⟩

/-- `chainsIn` is monotone with respect to inclusion of the ground set. -/
theorem chainsIn_mono {U V : Finset ι} (hUV : U ⊆ V) : chainsIn U ⊆ chainsIn V := fun _ hC ↦ by
  rcases mem_chainsIn.mp hC with ⟨h0, hCU, hch⟩
  exact mem_chainsIn.mpr ⟨h0, fun X hX ↦ (hCU X hX).trans hUV, hch⟩

/-- Erasing any nonempty set `X` from a chain in `chainsIn U` preserves membership. -/
theorem erase_mem_chainsIn {U : Finset ι} {C : Finset (Finset ι)} (hC : C ∈ chainsIn U)
    {X : Finset ι} (hX : X ≠ ∅) : C.erase X ∈ chainsIn U := by
  rcases mem_chainsIn.mp hC with ⟨h0, hCU, hch⟩
  exact mem_chainsIn.mpr ⟨mem_erase.mpr ⟨hX.symm, h0⟩,
    fun A hA ↦ hCU A (mem_of_mem_erase hA), isChain_subset_of_subset (erase_subset X C) hch⟩

/-- Inserting `A ⊆ U` comparable with every element of `C ∈ chainsIn U` preserves membership. -/
theorem insert_mem_chainsIn {U : Finset ι} {C : Finset (Finset ι)} (hC : C ∈ chainsIn U)
    {A : Finset ι} (hAU : A ⊆ U) (hcomp : ∀ X ∈ C, A ⊆ X ∨ X ⊆ A) : insert A C ∈ chainsIn U := by
  rcases mem_chainsIn.mp hC with ⟨h0, hCU, hch⟩
  refine mem_chainsIn.mpr ⟨mem_insert_of_mem h0, fun X hX ↦ ?_, by
    rw [coe_insert]; exact hch.insert fun X hX _ ↦ hcomp X hX⟩
  rcases mem_insert.mp hX with rfl | hXC
  · exact hAU
  · exact hCU X hXC

/-- Inserting the ground set `U` into any chain in `chainsIn U` preserves membership. -/
theorem insert_top_mem_chainsIn {U : Finset ι} {C : Finset (Finset ι)} (hC : C ∈ chainsIn U) :
    insert U C ∈ chainsIn U :=
  insert_mem_chainsIn hC Subset.rfl fun X hX ↦ Or.inr ((mem_chainsIn.mp hC).2.1 X hX)

/-- The union `C.sup id` of a chain `C ∈ chainsIn U` belongs to `C`. -/
theorem sup_id_mem_of_mem_chainsIn {U : Finset ι} {C : Finset (Finset ι)} (hC : C ∈ chainsIn U) :
    C.sup id ∈ C :=
  sup_id_mem_of_isChain (mem_chainsIn.mp hC).2.2 ⟨∅, (mem_chainsIn.mp hC).1⟩

/-- The union `C.sup id` of a chain `C ∈ chainsIn U` is a subset of `U`. -/
theorem sup_id_subset_of_mem_chainsIn {U : Finset ι} {C : Finset (Finset ι)}
    (hC : C ∈ chainsIn U) : C.sup id ⊆ U :=
  Finset.sup_le fun X hX ↦ (mem_chainsIn.mp hC).2.1 X hX

/-- Chains in `chainsIn U` with maximum `Y ⊆ U` are precisely chains in `chainsIn Y` containing
`Y`. -/
theorem filter_chainsIn_sup_id_eq {U Y : Finset ι} (hYU : Y ⊆ U) :
    (chainsIn U).filter (fun C ↦ C.sup id = Y) = (chainsIn Y).filter (fun C ↦ Y ∈ C) := by
  ext C; simp only [mem_filter, mem_chainsIn]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨h0, _, hch⟩, rfl⟩
    exact ⟨⟨h0, fun _ hX ↦ subset_sup_id hX, hch⟩, sup_id_mem_of_isChain hch ⟨∅, h0⟩⟩
  · rintro ⟨⟨h0, hCY, hch⟩, hYC⟩
    exact ⟨⟨h0, fun X hX ↦ (hCY X hX).trans hYU, hch⟩,
      Subset.antisymm (Finset.sup_le hCY) (subset_sup_id hYC)⟩

/-- Chains in `chainsIn U` containing `Y` with `C.sup id \ Y = Q` (`Q ⊆ U \ Y`) are precisely
chains in `chainsIn (Y ∪ Q)` containing both `Y` and `Y ∪ Q`. -/
theorem filter_chainsIn_sup_id_sdiff_eq {U Y Q : Finset ι} (hYU : Y ⊆ U) (hQ : Q ⊆ U \ Y) :
    ((chainsIn U).filter (fun C ↦ Y ∈ C)).filter (fun C ↦ C.sup id \ Y = Q) =
      (chainsIn (Y ∪ Q)).filter (fun C ↦ Y ∈ C ∧ Y ∪ Q ∈ C) := by
  have hYUQ : Y ∪ Q ⊆ U := union_subset hYU (hQ.trans sdiff_subset)
  ext C; simp only [mem_filter]
  refine ⟨fun ⟨⟨hCU, hYC⟩, hsupQ⟩ ↦ ?_, fun ⟨hCYQ, hYC, hYQC⟩ ↦ ?_⟩
  · have hmem : C ∈ (chainsIn (Y ∪ Q)).filter (fun C ↦ Y ∪ Q ∈ C) := by
      rw [← filter_chainsIn_sup_id_eq hYUQ]
      exact mem_filter.mpr ⟨hCU, by rw [← hsupQ, union_sdiff_of_subset (subset_sup_id hYC)]⟩
    exact ⟨(mem_filter.mp hmem).1, hYC, (mem_filter.mp hmem).2⟩
  · have hmem : C ∈ (chainsIn U).filter (fun C ↦ C.sup id = Y ∪ Q) := by
      rw [filter_chainsIn_sup_id_eq hYUQ]; exact mem_filter.mpr ⟨hCYQ, hYQC⟩
    exact ⟨⟨(mem_filter.mp hmem).1, hYC⟩, by
      rw [(mem_filter.mp hmem).2,
        union_sdiff_cancel_left (disjoint_of_subset_right hQ disjoint_sdiff_self_right)]⟩

end ChainsIn

/-! ### 2. Sign-Reversing Toggle Involution (`chainToggle`) -/

section ChainToggle

variable {ι : Type*} [DecidableEq ι]

/-- Union (and for inclusion chains containing `∅`, maximum element) of `{X ∈ C | u₀ ∉ X}`. -/
def chainToggleTarget (u₀ : ι) (C : Finset (Finset ι)) : Finset ι :=
  (C.filter fun X ↦ u₀ ∉ X).sup id

theorem chainToggleTarget_def (u₀ : ι) (C : Finset (Finset ι)) :
    chainToggleTarget u₀ C = (C.filter fun X ↦ u₀ ∉ X).sup id := rfl

/-- For a chain `C` containing `∅`, `chainToggleTarget u₀ C` lies in `{X ∈ C | u₀ ∉ X}`. -/
theorem chainToggleTarget_mem_filter {u₀ : ι} {C : Finset (Finset ι)}
    (h0 : ∅ ∈ C) (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) :
    chainToggleTarget u₀ C ∈ C.filter (fun X ↦ u₀ ∉ X) :=
  sup_id_mem_of_isChain (isChain_subset_of_subset (filter_subset _ C) hC)
    ⟨∅, mem_filter.mpr ⟨h0, notMem_empty u₀⟩⟩

/-- For any `C ∈ chainsIn U`, `chainToggleTarget u₀ C` belongs to `C`. -/
theorem chainToggleTarget_mem_of_mem_chainsIn {U : Finset ι} {u₀ : ι} {C : Finset (Finset ι)}
    (hC : C ∈ chainsIn U) : chainToggleTarget u₀ C ∈ C :=
  mem_of_mem_filter _ (chainToggleTarget_mem_filter (mem_chainsIn.mp hC).1 (mem_chainsIn.mp hC).2.2)

/-- For any `C ∈ chainsIn U`, `u₀ ∉ chainToggleTarget u₀ C`. -/
theorem notMem_chainToggleTarget_of_mem_chainsIn {U : Finset ι} {u₀ : ι} {C : Finset (Finset ι)}
    (hC : C ∈ chainsIn U) : u₀ ∉ chainToggleTarget u₀ C :=
  (mem_filter.mp (chainToggleTarget_mem_filter (mem_chainsIn.mp hC).1
    (mem_chainsIn.mp hC).2.2)).2

/-- For any `C ∈ chainsIn U`, `chainToggleTarget u₀ C ⊆ U`. -/
theorem chainToggleTarget_subset_of_mem_chainsIn {U : Finset ι} {u₀ : ι} {C : Finset (Finset ι)}
    (hC : C ∈ chainsIn U) : chainToggleTarget u₀ C ⊆ U :=
  (mem_chainsIn.mp hC).2.1 _ (chainToggleTarget_mem_of_mem_chainsIn hC)

/-- Every member of `C` avoiding `u₀` is contained in `chainToggleTarget u₀ C`. -/
theorem subset_chainToggleTarget {u₀ : ι} {C : Finset (Finset ι)} {X : Finset ι}
    (hX : X ∈ C) (hu₀ : u₀ ∉ X) : X ⊆ chainToggleTarget u₀ C :=
  subset_sup_id (mem_filter.mpr ⟨hX, hu₀⟩)

/-- The sign-reversing toggle involution on rooted chains: inserts or removes
`insert u₀ (chainToggleTarget u₀ C)` from `C`. -/
def chainToggle (u₀ : ι) (C : Finset (Finset ι)) : Finset (Finset ι) :=
  let Z := chainToggleTarget u₀ C
  if insert u₀ Z ∈ C then C.erase (insert u₀ Z) else insert (insert u₀ Z) C

theorem chainToggle_def (u₀ : ι) (C : Finset (Finset ι)) :
    chainToggle u₀ C =
      if insert u₀ (chainToggleTarget u₀ C) ∈ C then
        C.erase (insert u₀ (chainToggleTarget u₀ C))
      else insert (insert u₀ (chainToggleTarget u₀ C)) C := rfl

/-- Toggling `u₀` leaves the sub-family `{X ∈ C | u₀ ∉ X}` unchanged. -/
theorem filter_notMem_chainToggle (u₀ : ι) (C : Finset (Finset ι)) :
    (chainToggle u₀ C).filter (fun X ↦ u₀ ∉ X) = C.filter (fun X ↦ u₀ ∉ X) := by
  dsimp [chainToggle]; split_ifs <;> ext X
  · simp only [mem_filter, mem_erase]
    exact ⟨fun ⟨⟨_, hX⟩, hu⟩ ↦ ⟨hX, hu⟩,
      fun ⟨hX, hu⟩ ↦ ⟨⟨fun hEq ↦ hu (hEq ▸ mem_insert_self u₀ _), hX⟩, hu⟩⟩
  · simp only [mem_filter, mem_insert]
    exact ⟨fun ⟨hX, hu⟩ ↦ ⟨hX.resolve_left (fun hEq ↦ hu (hEq ▸ mem_insert_self u₀ _)), hu⟩,
      fun ⟨hX, hu⟩ ↦ ⟨Or.inr hX, hu⟩⟩

@[simp]
theorem chainToggleTarget_chainToggle (u₀ : ι) (C : Finset (Finset ι)) :
    chainToggleTarget u₀ (chainToggle u₀ C) = chainToggleTarget u₀ C := by
  simp only [chainToggleTarget, filter_notMem_chainToggle]

/-- `chainToggle u₀` is an involution on all finite families `C : Finset (Finset ι)`. -/
@[simp]
theorem chainToggle_chainToggle (u₀ : ι) (C : Finset (Finset ι)) :
    chainToggle u₀ (chainToggle u₀ C) = C := by
  rw [chainToggle_def u₀ (chainToggle u₀ C), chainToggleTarget_chainToggle, chainToggle_def u₀ C]
  split_ifs with h1 h2 h2
  · exact absurd h2 (notMem_erase _ _)
  · exact insert_erase h1
  · exact erase_insert h1
  · exact absurd (mem_insert_self _ _) h2

/-- `chainToggle u₀` satisfies `Function.Involutive`. -/
theorem chainToggle_involutive (u₀ : ι) : Function.Involutive (chainToggle u₀) :=
  chainToggle_chainToggle u₀

/-- `chainToggle u₀` has no fixed points. -/
theorem chainToggle_ne_self (u₀ : ι) (C : Finset (Finset ι)) : chainToggle u₀ C ≠ C := by
  intro hEq; dsimp [chainToggle] at hEq
  set Z := chainToggleTarget u₀ C
  split_ifs at hEq with hins
  · have h := notMem_erase (insert u₀ Z) C; rw [hEq] at h; exact h hins
  · have h := mem_insert_self (insert u₀ Z) C; rw [hEq] at h; exact hins h

/-- If `u₀ ∈ U`, then `chainToggle u₀` maps `chainsIn U` into `chainsIn U`. -/
theorem chainToggle_mem_chainsIn {U : Finset ι} {u₀ : ι} (hu₀ : u₀ ∈ U)
    {C : Finset (Finset ι)} (hC : C ∈ chainsIn U) : chainToggle u₀ C ∈ chainsIn U := by
  have hZ_mem := chainToggleTarget_mem_of_mem_chainsIn (u₀ := u₀) hC
  have hZ_not := notMem_chainToggleTarget_of_mem_chainsIn (u₀ := u₀) hC
  have hch := isChain_subset_finset_iff.mp (mem_chainsIn.mp hC).2.2
  dsimp [chainToggle]; split_ifs with hins
  · exact erase_mem_chainsIn hC (insert_ne_empty u₀ _)
  · refine insert_mem_chainsIn hC
      (insert_subset hu₀ (chainToggleTarget_subset_of_mem_chainsIn hC)) fun X hX ↦ ?_
    by_cases huX : u₀ ∈ X
    · rcases hch X hX _ hZ_mem with hXZ | hZX
      · exact absurd (hXZ huX) hZ_not
      · exact Or.inl (insert_subset huX hZX)
    · exact Or.inr ((subset_chainToggleTarget hX huX).trans (subset_insert u₀ _))

/-- Sign-reversing parity flip over an arbitrary ring `R`: for any family `C` containing `∅`,
`chainToggle u₀` negates `(-1 : R) ^ (C.card - 1)`. -/
theorem neg_one_pow_card_chainToggle {R : Type*} [Ring R] {u₀ : ι} {C : Finset (Finset ι)}
    (h0 : ∅ ∈ C) : (-1 : R) ^ ((chainToggle u₀ C).card - 1) = -(-1 : R) ^ (C.card - 1) := by
  dsimp [chainToggle]; set Z := chainToggleTarget u₀ C
  split_ifs with hins
  · have hpos : 1 ≤ (C.erase (insert u₀ Z)).card :=
      one_le_card.mpr ⟨∅, mem_erase.mpr ⟨(insert_ne_empty u₀ Z).symm, h0⟩⟩
    rw [(card_erase_add_one hins).symm, Nat.add_sub_cancel]
    conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_neg_one, neg_neg]
  · have hpos : 1 ≤ C.card := one_le_card.mpr ⟨∅, h0⟩
    rw [card_insert_of_notMem hins, Nat.add_sub_cancel]
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_neg_one]

private lemma prod_insert_absorb {R : Type*} [CommMonoid R] {S : Finset (Finset ι)}
    {A B : Finset ι} (hA : A ∈ S) (hB : B ∉ S) {f : Finset ι → R}
    (hf : f A * f B = f A) : ∏ X ∈ insert B S, f X = ∏ X ∈ S, f X := by
  rw [prod_insert hB, ← mul_prod_erase S f hA, ← mul_assoc, mul_comm (f B), hf]

private lemma prod_erase_absorb {R : Type*} [CommMonoid R] {S : Finset (Finset ι)}
    {A B : Finset ι} (hA : A ∈ S) (hB : B ∈ S) (hne : A ≠ B) {f : Finset ι → R}
    (hf : f B * f A = f A) : ∏ X ∈ S.erase B, f X = ∏ X ∈ S, f X := by
  conv_rhs => rw [← insert_erase hB]
  exact (prod_insert_absorb (mem_erase.mpr ⟨hne, hA⟩) (notMem_erase B S)
    (by rw [mul_comm, hf])).symm

/-- Product invariance under `chainToggle u₀` over any commutative monoid `R`. -/
theorem prod_chainToggle_eq {R : Type*} [CommMonoid R] {u₀ : ι} {C : Finset (Finset ι)}
    (hZ_mem : chainToggleTarget u₀ C ∈ C) (hZ_not : u₀ ∉ chainToggleTarget u₀ C)
    {f : Finset ι → R}
    (hf : f (chainToggleTarget u₀ C) * f (insert u₀ (chainToggleTarget u₀ C)) =
      f (chainToggleTarget u₀ C)) :
    ∏ X ∈ chainToggle u₀ C, f X = ∏ X ∈ C, f X := by
  have hne : chainToggleTarget u₀ C ≠ insert u₀ (chainToggleTarget u₀ C) :=
    fun hEq ↦ hZ_not (hEq ▸ mem_insert_self u₀ _)
  dsimp [chainToggle]; split_ifs with hins
  · exact prod_erase_absorb hZ_mem hins hne (by rw [mul_comm, hf])
  · exact prod_insert_absorb hZ_mem hins hf

end ChainToggle

/-! ### 3. One-Weight Cancellation, Euler Weights, and Absorption -/

section OneWeightCancellation

variable {ι : Type*}

private lemma sum_powerset_neg_one_pow_card {R : Type*} [Ring R] {U : Finset ι}
    (hU : U.Nonempty) : ∑ X ∈ U.powerset, (-1 : R) ^ X.card = 0 := by
  classical
  have hZ : ∑ X ∈ U.powerset, (-1 : ℤ) ^ X.card = 0 := by
    have h := prod_sub (fun _ ↦ (1 : ℤ)) (fun _ ↦ (1 : ℤ)) U
    simp only [sub_self, prod_const_one, mul_one] at h
    exact h.symm.trans (prod_eq_zero hU.choose_spec rfl)
  simpa using congrArg (Int.castRingHom R) hZ

private lemma eq_mul_neg_one_pow_of_sum_powerset_eq_zero {R : Type*} [Ring R]
    {V : Finset ι} {g : Finset ι → R}
    (hsum : ∀ Q ⊆ V, Q.Nonempty → ∑ P ∈ Q.powerset, g P = 0)
    {Q : Finset ι} (hQV : Q ⊆ V) : g Q = (-1 : R) ^ Q.card * g ∅ := by
  classical
  induction Q using Finset.strongInduction with
  | H Q ih =>
    rcases Q.eq_empty_or_nonempty with rfl | hQ
    · simp
    · have h1 := hsum Q hQV hQ
      have h2 : ∑ P ∈ Q.powerset, (-1 : R) ^ P.card * g ∅ = 0 := by
        rw [← sum_mul, sum_powerset_neg_one_pow_card hQ, zero_mul]
      rw [← insert_erase (mem_powerset.mpr Subset.rfl), sum_insert (notMem_erase _ _)] at h1 h2
      have heq : ∑ P ∈ Q.powerset.erase Q, g P =
          ∑ P ∈ Q.powerset.erase Q, (-1 : R) ^ P.card * g ∅ := sum_congr rfl fun P hP ↦ by
        rw [mem_erase, mem_powerset] at hP
        exact ih P (ssubset_iff_subset_ne.mpr ⟨hP.2, hP.1⟩) (hP.2.trans hQV)
      rw [heq] at h1; exact add_right_cancel (h1.trans h2.symm)

variable [DecidableEq ι]

/-- Over any ring `R`, the unweighted alternating chain sum vanishes for nonempty `U`. -/
theorem sum_chainsIn_neg_one_pow_eq_zero {R : Type*} [Ring R] {U : Finset ι} (hU : U.Nonempty) :
    ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) = 0 := by
  obtain ⟨u₀, hu₀⟩ := hU
  exact sum_involution (fun C _ ↦ chainToggle u₀ C)
    (fun C hC ↦ by rw [neg_one_pow_card_chainToggle (mem_chainsIn.mp hC).1, add_neg_cancel])
    (fun C _ _ hEq ↦ chainToggle_ne_self u₀ C hEq)
    (fun _ hC ↦ chainToggle_mem_chainsIn hu₀ hC) (fun C _ ↦ chainToggle_chainToggle u₀ C)

/-- Over any commutative ring `R`, if `f X * f (insert u₀ X) = f X` for all `X ⊆ U` avoiding
`u₀ ∈ U`, then the alternating chain sum vanishes. -/
theorem sum_chainsIn_eq_zero_of_insert_absorb {R : Type*} [CommRing R]
    {U : Finset ι} {u₀ : ι} (hu₀ : u₀ ∈ U) {f : Finset ι → R}
    (hf : ∀ X ⊆ U, u₀ ∉ X → f X * f (insert u₀ X) = f X) :
    ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, f X = 0 := by
  refine sum_involution (fun C _ ↦ chainToggle u₀ C) ?_
    (fun C _ _ hEq ↦ chainToggle_ne_self u₀ C hEq)
    (fun _ hC ↦ chainToggle_mem_chainsIn hu₀ hC) (fun C _ ↦ chainToggle_chainToggle u₀ C)
  intro C hC
  have hZ_not := notMem_chainToggleTarget_of_mem_chainsIn (u₀ := u₀) hC
  rw [neg_one_pow_card_chainToggle (mem_chainsIn.mp hC).1,
    prod_chainToggle_eq (chainToggleTarget_mem_of_mem_chainsIn hC) hZ_not
      (hf _ (chainToggleTarget_subset_of_mem_chainsIn hC) hZ_not), neg_mul, add_neg_cancel]

/-- Sharp product collapse over any commutative monoid `R`: if `f X * f Y = f Y` for
`X ⊂ Y ⊆ U`, then along any nonempty chain `C`, `∏ X ∈ C, f X = f (C.sup id)`. -/
theorem prod_eq_of_ssubset_absorb {R : Type*} [CommMonoid R]
    {U : Finset ι} {C : Finset (Finset ι)}
    (hCU : ∀ X ∈ C, X ⊆ U) (hC : IsChain (· ⊆ ·) (C : Set (Finset ι))) (hne : C.Nonempty)
    {f : Finset ι → R} (hf : ∀ X ⊆ U, ∀ Y ⊆ U, X ⊂ Y → f X * f Y = f Y) :
    ∏ X ∈ C, f X = f (C.sup id) := by
  have hM := sup_id_mem_of_isChain hC hne
  have hsub : ∀ S ⊆ C, C.sup id ∈ S → ∏ X ∈ S, f X = f (C.sup id) := fun S ↦ by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro hSC hMS
      rcases (S.erase (C.sup id)).eq_empty_or_nonempty with hemp | ⟨B, hB⟩
      · have hS_eq : S = {C.sup id} := by rw [← insert_erase hMS, hemp]; rfl
        rw [hS_eq, prod_singleton]
      · have hBS := mem_of_mem_erase hB
        have hne_BM : B ≠ C.sup id := (mem_erase.mp hB).1
        rw [← prod_erase_absorb hMS hBS hne_BM.symm (hf B (hCU B (hSC hBS)) (C.sup id) (hCU _ hM)
          (ssubset_iff_subset_ne.mpr ⟨subset_sup_id (hSC hBS), hne_BM⟩))]
        exact ih (S.erase B) (erase_ssubset hBS) ((erase_subset B S).trans hSC)
          (mem_erase.mpr ⟨hne_BM.symm, hMS⟩)
  exact hsub C Subset.rfl hM

/-- Euler characteristic weight `∑ C ∈ (chainsIn Y).filter (Y ∈ ·), (-1 : R) ^ (C.card - 1)` of
rooted chains in `Y` with maximum `Y`, over an arbitrary ring `R`. -/
def chainMaxWeight (R : Type*) [Ring R] (Y : Finset ι) : R :=
  ∑ C ∈ (chainsIn Y).filter (fun C ↦ Y ∈ C), (-1 : R) ^ (C.card - 1)

theorem chainMaxWeight_def (R : Type*) [Ring R] (Y : Finset ι) :
    chainMaxWeight R Y = ∑ C ∈ (chainsIn Y).filter (fun C ↦ Y ∈ C), (-1 : R) ^ (C.card - 1) := rfl

@[simp]
theorem chainMaxWeight_empty (R : Type*) [Ring R] : chainMaxWeight R (∅ : Finset ι) = 1 := by
  have hfilt : (chainsIn (∅ : Finset ι)).filter (fun C ↦ ∅ ∈ C) = {{∅}} := by
    rw [chainsIn_empty]; ext C; simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
    rintro rfl; exact mem_singleton_self ∅
  rw [chainMaxWeight_def, hfilt, sum_singleton, card_singleton, Nat.sub_self, pow_zero]

/-- Grouping an alternating chain sum depending only on `C.sup id` by the maximum element. -/
theorem sum_chainsIn_sup_eq_sum_chainMaxWeight {R : Type*} [Ring R]
    (U : Finset ι) (h : Finset ι → R) :
    ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * h (C.sup id) =
      ∑ Y ∈ U.powerset, chainMaxWeight R Y * h Y := by
  have hmaps : ∀ C ∈ chainsIn U, C.sup id ∈ U.powerset :=
    fun _ hC ↦ mem_powerset.mpr (sup_id_subset_of_mem_chainsIn hC)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun Y hY ↦ ?_
  have hcongr : ∑ C ∈ (chainsIn U).filter (fun C ↦ C.sup id = Y),
      (-1 : R) ^ (C.card - 1) * h (C.sup id) =
      ∑ C ∈ (chainsIn U).filter (fun C ↦ C.sup id = Y), (-1 : R) ^ (C.card - 1) * h Y :=
    sum_congr rfl fun _ hC ↦ by rw [(mem_filter.mp hC).2]
  rw [hcongr, ← sum_mul, filter_chainsIn_sup_id_eq (mem_powerset.mp hY), ← chainMaxWeight_def]

/-- For every finite set `Y` and every ring `R`, `chainMaxWeight R Y = (-1 : R) ^ Y.card`. -/
theorem chainMaxWeight_eq_neg_one_pow (R : Type*) [Ring R] (Y : Finset ι) :
    chainMaxWeight R Y = (-1 : R) ^ Y.card := by
  have h := eq_mul_neg_one_pow_of_sum_powerset_eq_zero (V := Y) (g := chainMaxWeight R)
    (fun Q _ hQ ↦ by
      have hsum := sum_chainsIn_sup_eq_sum_chainMaxWeight (R := R) Q (fun _ ↦ (1 : R))
      simp only [mul_one] at hsum; rw [← hsum]; exact sum_chainsIn_neg_one_pow_eq_zero hQ)
    Subset.rfl
  simpa [chainMaxWeight_empty] using h

/-- Sharp one-weight absorption reduction over any commutative ring `R` (`A ⊂ B ⊆ U`). -/
theorem sum_chainsIn_eq_of_ssubset_absorb {R : Type*} [CommRing R] {U : Finset ι}
    {f : Finset ι → R} (hf : ∀ A ⊆ U, ∀ B ⊆ U, A ⊂ B → f A * f B = f B) :
    ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, f X =
      ∑ P ∈ U.powerset, (-1 : R) ^ P.card * f P := by
  have hcongr : ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, f X =
      ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * f (C.sup id) :=
    sum_congr rfl fun _ hC ↦ by
      rcases mem_chainsIn.mp hC with ⟨h0, hCU, hch⟩
      rw [prod_eq_of_ssubset_absorb hCU hch ⟨∅, h0⟩ hf]
  rw [hcongr, sum_chainsIn_sup_eq_sum_chainMaxWeight]
  exact sum_congr rfl fun P _ ↦ by rw [chainMaxWeight_eq_neg_one_pow]

/-- One-weight absorption reduction over any commutative ring `R` (`A ⊆ B ⊆ U`). -/
theorem sum_chainsIn_eq_of_subset_absorb {R : Type*} [CommRing R] {U : Finset ι}
    {f : Finset ι → R} (hf : ∀ A ⊆ U, ∀ B ⊆ U, A ⊆ B → f A * f B = f B) :
    ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, f X =
      ∑ P ∈ U.powerset, (-1 : R) ^ P.card * f P :=
  sum_chainsIn_eq_of_ssubset_absorb fun A hAU B hBU hAB ↦ hf A hAU B hBU hAB.subset

/-- Strict-inclusion absorption reduction for chains in `chainsIn U` avoiding `U`. -/
theorem sum_chainsIn_filter_not_mem_eq_of_ssubset_absorb {R : Type*} [CommRing R]
    {U : Finset ι} {f : Finset ι → R} (hf : ∀ A ⊆ U, ∀ B ⊆ U, A ⊂ B → f A * f B = f B) :
    ∑ C ∈ (chainsIn U).filter (fun C ↦ U ∉ C), (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, f X =
      ∑ P ∈ U.powerset.erase U, (-1 : R) ^ P.card * f P := by
  have hsplit := sum_filter_add_sum_filter_not (chainsIn U) (fun C ↦ U ∈ C)
    (fun C ↦ (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, f X)
  have htop : ∑ C ∈ (chainsIn U).filter (fun C ↦ U ∈ C),
      (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, f X = (-1 : R) ^ U.card * f U := by
    rw [← filter_chainsIn_sup_id_eq Subset.rfl]
    have hcongr : ∑ C ∈ (chainsIn U).filter (fun C ↦ C.sup id = U),
        (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, f X =
        ∑ C ∈ (chainsIn U).filter (fun C ↦ C.sup id = U), (-1 : R) ^ (C.card - 1) * f U :=
      sum_congr rfl fun _ hC ↦ by
        rcases mem_filter.mp hC with ⟨hCU, hsup⟩
        rcases mem_chainsIn.mp hCU with ⟨h0, hsub, hch⟩
        rw [prod_eq_of_ssubset_absorb hsub hch ⟨∅, h0⟩ hf, hsup]
    rw [hcongr, ← sum_mul, filter_chainsIn_sup_id_eq Subset.rfl, ← chainMaxWeight_def,
      chainMaxWeight_eq_neg_one_pow]
  have hpow_split : ∑ P ∈ U.powerset, (-1 : R) ^ P.card * f P =
      (-1 : R) ^ U.card * f U + ∑ P ∈ U.powerset.erase U, (-1 : R) ^ P.card * f P := by
    conv_lhs => rw [← insert_erase (mem_powerset.mpr Subset.rfl)]
    exact sum_insert (notMem_erase U U.powerset)
  rw [htop, sum_chainsIn_eq_of_ssubset_absorb hf, hpow_split] at hsplit
  exact add_left_cancel hsplit

end OneWeightCancellation

/-! ### 4. Two-Weight Product Expansion and Filtered Toggle Cancellation -/

section TwoWeightChainCancellation

variable {ι : Type*}

private lemma prod_add_mul_eq_prod_mul {R : Type*} [CommSemiring R] {S : Finset (Finset ι)}
    {α β : Finset ι → R} {c : R} (h : ∀ X ∈ S, β X * c = 0) :
    (∏ X ∈ S, (α X + β X)) * c = (∏ X ∈ S, α X) * c := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons A s _ ih =>
    rw [prod_cons, prod_cons, mul_assoc, ih (fun X hX ↦ h X (mem_cons_of_mem hX))]
    calc (α A + β A) * ((∏ X ∈ s, α X) * c)
      _ = (α A * (∏ X ∈ s, α X)) * c + (β A * c) * (∏ X ∈ s, α X) := by ring
      _ = (α A * (∏ X ∈ s, α X)) * c := by rw [h A (mem_cons_self A s), zero_mul, add_zero]

private lemma prod_eq_zero_of_mul_eq_zero {R : Type*} [CommMonoidWithZero R]
    {C : Finset (Finset ι)} {γ : Finset ι → R} {A B : Finset ι}
    (hA : A ∈ C) (hB : B ∈ C) (hne : A ≠ B) (hzero : γ A * γ B = 0) :
    ∏ X ∈ C, γ X = 0 := by
  classical
  rw [← mul_prod_erase C γ hA, ← mul_prod_erase (C.erase A) γ (mem_erase.mpr ⟨hne.symm, hB⟩),
    ← mul_assoc, hzero, zero_mul]

variable [DecidableEq ι]

/-- Sharp product expansion along a chain over any commutative semiring `R`: if
`β X * α Y = 0` whenever `X ⊂ Y` in `C`, then `∏ X ∈ C, (α X + β X)` expands into the pure
`α`-product plus a sum over the minimum element `Y ∈ C` at which `β` is chosen. -/
theorem prod_add_eq_of_ssubset_mul_eq_zero {R : Type*} [CommSemiring R]
    {C : Finset (Finset ι)} (hC : IsChain (· ⊆ ·) (C : Set (Finset ι)))
    {α β : Finset ι → R} (hzero : ∀ X ∈ C, ∀ Y ∈ C, X ⊂ Y → β X * α Y = 0) :
    ∏ X ∈ C, (α X + β X) =
      (∏ X ∈ C, α X) + ∑ Y ∈ C, ∏ X ∈ C, (if Y ⊆ X then β X else α X) := by
  induction C using Finset.strongInduction with
  | H C ih =>
    rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hM := sup_id_mem_of_isChain hC hne
      set M := C.sup id; set C' := C.erase M
      have hC_eq : C = insert M C' := (insert_erase hM).symm
      have hMC' : M ∉ C' := notMem_erase M C
      have hαM : (∏ X ∈ C', (α X + β X)) * α M = (∏ X ∈ C', α X) * α M :=
        prod_add_mul_eq_prod_mul fun X hX ↦ hzero X (mem_of_mem_erase hX) M hM
          (ssubset_iff_subset_ne.mpr ⟨subset_sup_id (mem_of_mem_erase hX), (mem_erase.mp hX).1⟩)
      have ihC' := ih C' (erase_ssubset hM) (isChain_subset_of_subset (erase_subset M C) hC)
        (fun X hX Y hY ↦ hzero X (mem_of_mem_erase hX) Y (mem_of_mem_erase hY))
      have hlhs : ∏ X ∈ C, (α X + β X) = (∏ X ∈ C', α X) * α M + (∏ X ∈ C', α X) * β M +
          ∑ Y ∈ C', (∏ X ∈ C', (if Y ⊆ X then β X else α X)) * β M := by
        conv_lhs => rw [hC_eq, prod_insert hMC']
        calc (α M + β M) * ∏ X ∈ C', (α X + β X)
          _ = (∏ X ∈ C', (α X + β X)) * α M + (∏ X ∈ C', (α X + β X)) * β M := by ring
          _ = _ := by rw [hαM, ihC', add_mul, sum_mul, add_assoc]
      have htermM : ∏ X ∈ C, (if M ⊆ X then β X else α X) = (∏ X ∈ C', α X) * β M := by
        rw [hC_eq, prod_insert hMC', mul_comm (if M ⊆ M then β M else α M)]
        simp only [Subset.rfl, ↓reduceIte]
        refine congrArg (· * β M) (prod_congr rfl fun X hX ↦ ?_)
        have hnot : ¬M ⊆ X := fun hMX ↦
          (mem_erase.mp hX).1 (Subset.antisymm (subset_sup_id (mem_of_mem_erase hX)) hMX)
        simp only [hnot, ↓reduceIte]
      have htermC' : ∑ Y ∈ C', (∏ X ∈ C', (if Y ⊆ X then β X else α X)) * β M =
          ∑ Y ∈ C', ∏ X ∈ C, (if Y ⊆ X then β X else α X) := sum_congr rfl fun Y hY ↦ by
        have hYM : Y ⊆ M := subset_sup_id (mem_of_mem_erase hY)
        rw [hC_eq, prod_insert hMC', mul_comm (if Y ⊆ M then β M else α M)]
        simp only [hYM, ↓reduceIte]
      have hprodα : ∏ X ∈ C, α X = (∏ X ∈ C', α X) * α M := by
        rw [hC_eq, prod_insert hMC', mul_comm]
      have hsumY := sum_insert hMC' (f := fun Y ↦ ∏ X ∈ C, (if Y ⊆ X then β X else α X))
      rw [← hC_eq] at hsumY
      rw [hlhs, ← hprodα, ← htermM, htermC', add_assoc, ← hsumY]

/-- Product expansion along a chain over any commutative semiring `R` (`X ⊆ Y`). -/
theorem prod_add_eq_of_subset_mul_eq_zero {R : Type*} [CommSemiring R]
    {C : Finset (Finset ι)} (hC : IsChain (· ⊆ ·) (C : Set (Finset ι)))
    {α β : Finset ι → R} (hzero : ∀ X ∈ C, ∀ Y ∈ C, X ⊆ Y → β X * α Y = 0) :
    ∏ X ∈ C, (α X + β X) =
      (∏ X ∈ C, α X) + ∑ Y ∈ C, ∏ X ∈ C, (if Y ⊆ X then β X else α X) :=
  prod_add_eq_of_ssubset_mul_eq_zero hC fun X hX Y hY hXY ↦ hzero X hX Y hY hXY.subset

/-- Filtered sign-reversing cancellation over any commutative ring `R`: on chains in `chainsIn U`
containing `Y`, if toggling `u₀ ∈ U` either hits `Y` with `γ Z₀ * γ Y = 0` or absorbs
`γ Z₀ * γ (insert u₀ Z₀) = γ Z₀` away from `Y`, the alternating sum vanishes. -/
theorem sum_chainsIn_filter_mem_eq_zero {R : Type*} [CommRing R]
    {U Y : Finset ι} {u₀ : ι} (hu₀ : u₀ ∈ U) {γ : Finset ι → R}
    (h_abs : ∀ C ∈ chainsIn U, Y ∈ C →
      insert u₀ (chainToggleTarget u₀ C) ≠ Y →
        γ (chainToggleTarget u₀ C) * γ (insert u₀ (chainToggleTarget u₀ C)) =
          γ (chainToggleTarget u₀ C))
    (h_kill : ∀ C ∈ chainsIn U, Y ∈ C →
      insert u₀ (chainToggleTarget u₀ C) = Y →
        γ (chainToggleTarget u₀ C) * γ Y = 0) :
    ∑ C ∈ (chainsIn U).filter (fun C ↦ Y ∈ C), (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, γ X = 0 := by
  let g : Finset (Finset ι) → Finset (Finset ι) := fun C ↦
    if insert u₀ (chainToggleTarget u₀ C) = Y then C else chainToggle u₀ C
  have hkill_prod : ∀ C ∈ chainsIn U, Y ∈ C →
      insert u₀ (chainToggleTarget u₀ C) = Y → ∏ X ∈ C, γ X = 0 := fun C hC hYC hZY ↦
    prod_eq_zero_of_mul_eq_zero (chainToggleTarget_mem_of_mem_chainsIn hC) hYC
      (fun hEq ↦ notMem_chainToggleTarget_of_mem_chainsIn hC (hEq ▸ hZY ▸ mem_insert_self u₀ _))
      (h_kill C hC hYC hZY)
  refine sum_involution (fun C _ ↦ g C) ?_ ?_ ?_ ?_
  · intro C hC; rcases mem_filter.mp hC with ⟨hCU, hYC⟩; dsimp [g]; split_ifs with hZY
    · simp [hkill_prod C hCU hYC hZY]
    · rw [neg_one_pow_card_chainToggle (mem_chainsIn.mp hCU).1,
        prod_chainToggle_eq (chainToggleTarget_mem_of_mem_chainsIn hCU)
          (notMem_chainToggleTarget_of_mem_chainsIn hCU) (h_abs C hCU hYC hZY),
        neg_mul, add_neg_cancel]
  · intro C hC hne hEq; rcases mem_filter.mp hC with ⟨hCU, hYC⟩; dsimp [g] at hEq
    split_ifs at hEq with hZY
    · exact hne (by simp [hkill_prod C hCU hYC hZY])
    · exact chainToggle_ne_self u₀ C hEq
  · intro C hC; rcases mem_filter.mp hC with ⟨hCU, hYC⟩; dsimp [g]; split_ifs with hZY
    · exact hC
    · refine mem_filter.mpr ⟨chainToggle_mem_chainsIn hu₀ hCU, ?_⟩
      dsimp [chainToggle]; split_ifs
      · exact mem_erase.mpr ⟨Ne.symm hZY, hYC⟩
      · exact mem_insert_of_mem hYC
  · intro C _; dsimp [g]; split_ifs with h1 h2
    · rfl
    · exact absurd (chainToggleTarget_chainToggle u₀ C ▸ h2) h1
    · exact chainToggle_chainToggle u₀ C

/-- Base case (`Q = ∅`) of the transition weight for nonempty `Y` and downward-absorbing `α`. -/
theorem sum_chainsIn_filter_mem_top_eq {R : Type*} [CommRing R]
    {Y : Finset ι} (hY : Y.Nonempty) {α : Finset ι → R}
    (hα : ∀ A ⊆ Y, ∀ B ⊆ Y, A ⊂ B → α A * α B = α B) :
    ∑ C ∈ (chainsIn Y).filter (fun C ↦ Y ∈ C),
      (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then (1 : R) else α X) =
      - ∑ P ∈ Y.powerset.erase Y, (-1 : R) ^ P.card * α P := by
  rw [← sum_chainsIn_filter_not_mem_eq_of_ssubset_absorb hα, ← sum_neg_distrib]
  refine sum_bij (fun C _ ↦ C.erase Y)
    (fun C hC ↦ mem_filter.mpr ⟨erase_mem_chainsIn (mem_filter.mp hC).1 hY.ne_empty,
      notMem_erase Y C⟩)
    (fun _ hC₁ _ hC₂ hEq ↦ by
      rw [← insert_erase (mem_filter.mp hC₁).2, ← insert_erase (mem_filter.mp hC₂).2, hEq])
    (fun C' hC' ↦ ⟨insert Y C', mem_filter.mpr
      ⟨insert_top_mem_chainsIn (mem_filter.mp hC').1, mem_insert_self Y C'⟩,
      erase_insert (mem_filter.mp hC').2⟩) ?_
  intro C hC; rcases mem_filter.mp hC with ⟨hCY, hYC⟩
  have hpos : 1 ≤ (C.erase Y).card :=
    one_le_card.mpr ⟨∅, mem_erase.mpr ⟨hY.ne_empty.symm, (mem_chainsIn.mp hCY).1⟩⟩
  have hpow : (-1 : R) ^ (C.card - 1) = -((-1 : R) ^ ((C.erase Y).card - 1)) := by
    rw [(card_erase_add_one hYC).symm, Nat.add_sub_cancel]
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_neg_one]
  have hprod : ∏ X ∈ C, (if Y ⊆ X then (1 : R) else α X) = ∏ X ∈ C.erase Y, α X := by
    conv_lhs => rw [← insert_erase hYC, prod_insert (notMem_erase Y C)]
    simp only [Subset.rfl, ↓reduceIte, one_mul]
    refine prod_congr rfl fun X hX ↦ ?_
    have hnot : ¬Y ⊆ X := fun hYX ↦ (mem_erase.mp hX).1
      (Subset.antisymm ((mem_chainsIn.mp hCY).2.1 X (mem_of_mem_erase hX)) hYX)
    simp only [hnot, ↓reduceIte]
  rw [hpow, hprod, neg_mul]

private lemma prod_ite_subset_eq_mul_sup {R : Type*} [CommMonoid R]
    {U Y : Finset ι} {C : Finset (Finset ι)} (hC : C ∈ chainsIn U) (hYC : Y ∈ C)
    {α β : Finset ι → R}
    (hβ : ∀ A ⊆ U, ∀ B ⊆ U, Y ⊆ A → A ⊂ B → β A * β B = β B) :
    ∏ X ∈ C, (if Y ⊆ X then β X else α X) =
      (∏ X ∈ C, (if Y ⊆ X then (1 : R) else α X)) * β (C.sup id) := by
  rcases mem_chainsIn.mp hC with ⟨_, hCU, hch⟩
  have hsplit1 := (prod_filter_mul_prod_filter_not C (fun X ↦ Y ⊆ X)
    (fun X ↦ if Y ⊆ X then β X else α X)).symm
  have hsplit2 := (prod_filter_mul_prod_filter_not C (fun X ↦ Y ⊆ X)
    (fun X ↦ if Y ⊆ X then (1 : R) else α X)).symm
  have hnot : ∏ X ∈ C.filter (fun X ↦ ¬Y ⊆ X), (if Y ⊆ X then β X else α X) =
      ∏ X ∈ C.filter (fun X ↦ ¬Y ⊆ X), (if Y ⊆ X then (1 : R) else α X) :=
    prod_congr rfl fun _ hX ↦ by simp [(mem_filter.mp hX).2]
  have hone : ∏ X ∈ C.filter (fun X ↦ Y ⊆ X), (if Y ⊆ X then (1 : R) else α X) = 1 :=
    prod_eq_one fun _ hX ↦ by simp [(mem_filter.mp hX).2]
  set S := C.filter (fun X ↦ Y ⊆ X)
  have hYS : Y ∈ S := mem_filter.mpr ⟨hYC, Subset.rfl⟩
  have hsup_eq : S.sup id = C.sup id := Subset.antisymm (sup_mono (filter_subset _ C))
    (Finset.sup_le fun X hX ↦ by
      rcases isChain_subset_finset_iff.mp hch X hX Y hYC with hXY | hYX
      · exact hXY.trans (subset_sup_id hYS)
      · exact subset_sup_id (mem_filter.mpr ⟨hX, hYX⟩))
  have hS_prod : ∏ X ∈ S, (if Y ⊆ X then β X else α X) = β (C.sup id) := by
    have hcongr : ∏ X ∈ S, (if Y ⊆ X then β X else α X) =
        ∏ X ∈ S, (if Y ⊆ X then β X else (1 : R)) :=
      prod_congr rfl fun _ hX ↦ by simp [(mem_filter.mp hX).2]
    rw [hcongr, prod_eq_of_ssubset_absorb (fun X hX ↦ hCU X (mem_of_mem_filter X hX))
      (isChain_subset_of_subset (filter_subset _ C) hch) ⟨Y, hYS⟩]
    · rw [hsup_eq]; simp only [subset_sup_id hYC, ↓reduceIte]
    · intro A hAU B hBU hAB
      by_cases hYA : Y ⊆ A
      · simp [hYA, hYA.trans hAB.subset, hβ A hAU B hBU hYA hAB]
      · simp [hYA]
  rw [hsplit1, hsplit2, hnot, hone, one_mul, hS_prod, mul_comm]

/-- Auxiliary Euler weight summing `(-1 : R) ^ (C.card - 1) * ∏_{X ∈ C, ¬Y ⊆ X} α X` over
chains `C ∈ chainsIn (Y ∪ Q)` containing both `Y` and `Y ∪ Q`. -/
def chainMidTopWeight {R : Type*} [CommRing R] (Y : Finset ι) (α : Finset ι → R)
    (Q : Finset ι) : R :=
  ∑ C ∈ (chainsIn (Y ∪ Q)).filter (fun C ↦ Y ∈ C ∧ Y ∪ Q ∈ C),
    (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then (1 : R) else α X)

theorem chainMidTopWeight_def {R : Type*} [CommRing R] (Y : Finset ι) (α : Finset ι → R)
    (Q : Finset ι) :
    chainMidTopWeight Y α Q =
      ∑ C ∈ (chainsIn (Y ∪ Q)).filter (fun C ↦ Y ∈ C ∧ Y ∪ Q ∈ C),
        (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then (1 : R) else α X) := rfl

/-- Grouping the filtered alternating chain sum containing `Y` by `Q = C.sup id \ Y`. -/
theorem sum_chainsIn_filter_mem_sup_eq {R : Type*} [CommRing R]
    {U Y : Finset ι} (hYU : Y ⊆ U) (α h : Finset ι → R) :
    ∑ C ∈ (chainsIn U).filter (fun C ↦ Y ∈ C),
      (-1 : R) ^ (C.card - 1) * (∏ X ∈ C, (if Y ⊆ X then (1 : R) else α X)) * h (C.sup id) =
      ∑ Q ∈ (U \ Y).powerset, chainMidTopWeight Y α Q * h (Y ∪ Q) := by
  have hmaps : ∀ C ∈ (chainsIn U).filter (fun C ↦ Y ∈ C), C.sup id \ Y ∈ (U \ Y).powerset :=
    fun _ hC ↦ mem_powerset.mpr
      (sdiff_subset_sdiff (sup_id_subset_of_mem_chainsIn (mem_filter.mp hC).1) Subset.rfl)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun Q hQ ↦ ?_
  have hcongr : ∑ C ∈ ((chainsIn U).filter (fun C ↦ Y ∈ C)).filter (fun C ↦ C.sup id \ Y = Q),
      (-1 : R) ^ (C.card - 1) * (∏ X ∈ C, (if Y ⊆ X then (1 : R) else α X)) * h (C.sup id) =
      ∑ C ∈ ((chainsIn U).filter (fun C ↦ Y ∈ C)).filter (fun C ↦ C.sup id \ Y = Q),
        ((-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then (1 : R) else α X)) * h (Y ∪ Q) :=
    sum_congr rfl fun C hC ↦ by
      rcases mem_filter.mp hC with ⟨hCY, hsupQ⟩
      have hsup : C.sup id = Y ∪ Q := by
        rw [← hsupQ, union_sdiff_of_subset (subset_sup_id (mem_filter.mp hCY).2)]
      rw [hsup]
  rw [hcongr, ← sum_mul, filter_chainsIn_sup_id_sdiff_eq hYU (mem_powerset.mp hQ),
    ← chainMidTopWeight_def]

/-- Base-case evaluation `chainMidTopWeight Y α ∅` for nonempty `Y` and absorbing `α`. -/
theorem chainMidTopWeight_empty {R : Type*} [CommRing R] {Y : Finset ι} (hY : Y.Nonempty)
    {α : Finset ι → R} (hα : ∀ A ⊆ Y, ∀ B ⊆ Y, A ⊂ B → α A * α B = α B) :
    chainMidTopWeight Y α ∅ = - ∑ P ∈ Y.powerset.erase Y, (-1 : R) ^ P.card * α P := by
  rw [chainMidTopWeight_def]
  simp only [union_empty, and_self, sum_chainsIn_filter_mem_top_eq hY hα]

/-- Evaluation of `chainMidTopWeight Y α Q` for `Q ⊆ U \ Y`. -/
theorem chainMidTopWeight_eq {R : Type*} [CommRing R] {U Y : Finset ι} (hY : Y.Nonempty)
    {α : Finset ι → R} (hα : ∀ A ⊆ Y, ∀ B ⊆ Y, A ⊂ B → α A * α B = α B)
    {Q : Finset ι} (hQ : Q ⊆ U \ Y) :
    chainMidTopWeight Y α Q =
      (-1 : R) ^ Q.card * (- ∑ P ∈ Y.powerset.erase Y, (-1 : R) ^ P.card * α P) := by
  rw [← chainMidTopWeight_empty hY hα]
  refine eq_mul_neg_one_pow_of_sum_powerset_eq_zero (fun S hS hS_ne ↦ ?_) hQ
  have hdisj : Disjoint Y S := disjoint_of_subset_right hS disjoint_sdiff_self_right
  have hsum := sum_chainsIn_filter_mem_sup_eq (subset_union_left (s₁ := Y) (s₂ := S))
    α (fun _ ↦ (1 : R))
  simp only [mul_one, union_sdiff_cancel_left hdisj] at hsum; rw [← hsum]
  obtain ⟨u₀, hu₀S⟩ := hS_ne
  have hu₀Y : u₀ ∉ Y := disjoint_right.mp hdisj hu₀S
  refine sum_chainsIn_filter_mem_eq_zero (mem_union_right Y hu₀S)
    (fun _ _ hYC _ ↦ by
      have hYZ := subset_chainToggleTarget hYC hu₀Y; simp [hYZ, hYZ.trans (subset_insert u₀ _)])
    (fun _ _ _ hZY ↦ False.elim (hu₀Y (hZY ▸ mem_insert_self u₀ _)))

/-- Sharp factorization at the transition set `Y ⊆ U` (`Y.Nonempty`) over any `[CommRing R]`. -/
theorem sum_chainsIn_filter_mem_eq_mul_of_ssubset_absorb {R : Type*} [CommRing R]
    {U Y : Finset ι} (hYU : Y ⊆ U) (hY : Y.Nonempty) {α β : Finset ι → R}
    (hα : ∀ A ⊆ Y, ∀ B ⊆ Y, A ⊂ B → α A * α B = α B)
    (hβ : ∀ A ⊆ U, ∀ B ⊆ U, Y ⊆ A → A ⊂ B → β A * β B = β B) :
    ∑ C ∈ (chainsIn U).filter (fun C ↦ Y ∈ C),
      (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then β X else α X) =
      - (∑ P ∈ Y.powerset.erase Y, (-1 : R) ^ P.card * α P) *
        (∑ Q ∈ (U \ Y).powerset, (-1 : R) ^ Q.card * β (Y ∪ Q)) := by
  have hcongr : ∑ C ∈ (chainsIn U).filter (fun C ↦ Y ∈ C),
      (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then β X else α X) =
      ∑ C ∈ (chainsIn U).filter (fun C ↦ Y ∈ C),
        (-1 : R) ^ (C.card - 1) * (∏ X ∈ C, (if Y ⊆ X then (1 : R) else α X)) * β (C.sup id) :=
    sum_congr rfl fun _ hC ↦ by
      rcases mem_filter.mp hC with ⟨hCU, hYC⟩
      rw [prod_ite_subset_eq_mul_sup hCU hYC hβ, mul_assoc]
  rw [hcongr, sum_chainsIn_filter_mem_sup_eq hYU α β, mul_sum]
  exact sum_congr rfl fun Q hQ ↦ by rw [chainMidTopWeight_eq hY hα (mem_powerset.mp hQ)]; ring

/-- Factorization at the transition set `Y ⊆ U` (`Y.Nonempty`) over any `[CommRing R]`. -/
theorem sum_chainsIn_filter_mem_eq_mul_of_absorb {R : Type*} [CommRing R]
    {U Y : Finset ι} (hYU : Y ⊆ U) (hY : Y.Nonempty) {α β : Finset ι → R}
    (hα : ∀ A ⊆ Y, ∀ B ⊆ Y, A ⊆ B → α A * α B = α B)
    (hβ : ∀ A ⊆ U, ∀ B ⊆ U, Y ⊆ A → A ⊆ B → β A * β B = β B) :
    ∑ C ∈ (chainsIn U).filter (fun C ↦ Y ∈ C),
      (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then β X else α X) =
      - (∑ P ∈ Y.powerset.erase Y, (-1 : R) ^ P.card * α P) *
        (∑ Q ∈ (U \ Y).powerset, (-1 : R) ^ Q.card * β (Y ∪ Q)) :=
  sum_chainsIn_filter_mem_eq_mul_of_ssubset_absorb hYU hY
    (fun A hAY B hBY hAB ↦ hα A hAY B hBY hAB.subset)
    (fun A hAU B hBU hYA hAB ↦ hβ A hAU B hBU hYA hAB.subset)

/-- Double-sum interchange over any additive commutative monoid `R`. -/
theorem sum_chainsIn_sum_mem_eq {R : Type*} [AddCommMonoid R] (U : Finset ι)
    (F : Finset (Finset ι) → Finset ι → R) :
    ∑ C ∈ chainsIn U, ∑ Y ∈ C, F C Y =
      ∑ Y ∈ U.powerset, ∑ C ∈ (chainsIn U).filter (fun C ↦ Y ∈ C), F C Y := by
  calc ∑ C ∈ chainsIn U, ∑ Y ∈ C, F C Y
    _ = ∑ C ∈ chainsIn U, ∑ Y ∈ U.powerset, if Y ∈ C then F C Y else 0 :=
        sum_congr rfl fun C hC ↦ by
          rw [← sum_filter, filter_mem_eq_inter,
            inter_eq_right.mpr (fun _ hX ↦ mem_powerset.mpr ((mem_chainsIn.mp hC).2.1 _ hX))]
    _ = ∑ Y ∈ U.powerset, ∑ C ∈ chainsIn U, if Y ∈ C then F C Y else 0 := sum_comm
    _ = _ := sum_congr rfl fun _ _ ↦ (sum_filter _ _).symm

/-- Off-transition vanishing over any `[CommRing R]`: for every `Y ⊆ U` with `Y ≠ J`, the
filtered alternating sum over chains containing `Y` vanishes. -/
theorem sum_chainsIn_filter_mem_eq_zero_of_ne {R : Type*} [CommRing R]
    {U J Y : Finset ι} (hJU : J ⊆ U) (hYU : Y ⊆ U) (hYJ : Y ≠ J) {α β : Finset ι → R}
    (h_α_up : ∀ X ⊆ U, ∀ u₀ ∈ U \ J, u₀ ∉ X → α X * α (insert u₀ X) = α X)
    (h_β_up : ∀ X ⊆ U, ∀ u₀ ∈ J, u₀ ∉ X → β X * β (insert u₀ X) = β X)
    (h_kill : ∀ X ⊆ U, ∀ u₀ ∈ Y \ J, u₀ ∉ X → insert u₀ X = Y → α X * β Y = 0) :
    ∑ C ∈ (chainsIn U).filter (fun C ↦ Y ∈ C),
      (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then β X else α X) = 0 := by
  by_cases hYsubJ : Y ⊆ J
  · obtain ⟨u₀, hu₀J, hu₀Y⟩ := not_subset.mp fun hJY ↦ hYJ (Subset.antisymm hYsubJ hJY)
    refine sum_chainsIn_filter_mem_eq_zero (hJU hu₀J) (fun C hC hYC _ ↦ ?_)
      (fun _ _ _ hZY ↦ False.elim (hu₀Y (hZY ▸ mem_insert_self u₀ _)))
    have hYZ := subset_chainToggleTarget hYC hu₀Y
    simp [hYZ, hYZ.trans (subset_insert u₀ _), h_β_up _
      (chainToggleTarget_subset_of_mem_chainsIn hC) u₀ hu₀J
      (notMem_chainToggleTarget_of_mem_chainsIn hC)]
  · obtain ⟨u₀, hu₀Y, hu₀J⟩ := not_subset.mp hYsubJ
    refine sum_chainsIn_filter_mem_eq_zero (hYU hu₀Y) (fun C hC hYC hne_ZY ↦ ?_)
      (fun C hC _ hZY ↦ ?_)
    · set Z₀ := chainToggleTarget u₀ C
      have hZ_not := notMem_chainToggleTarget_of_mem_chainsIn (u₀ := u₀) hC
      have hnotYZ : ¬Y ⊆ Z₀ := fun hYZ ↦ hZ_not (hYZ hu₀Y)
      have hZY_sub : Z₀ ⊆ Y := (isChain_subset_finset_iff.mp (mem_chainsIn.mp hC).2.2 Z₀
        (chainToggleTarget_mem_of_mem_chainsIn hC) Y hYC).resolve_right hnotYZ
      have hnotYins : ¬Y ⊆ insert u₀ Z₀ := fun hYins ↦
        hne_ZY (Subset.antisymm (insert_subset hu₀Y hZY_sub) hYins)
      simp [hnotYZ, hnotYins, h_α_up Z₀ (chainToggleTarget_subset_of_mem_chainsIn hC) u₀
        (mem_sdiff.mpr ⟨hYU hu₀Y, hu₀J⟩) hZ_not]
    · set Z₀ := chainToggleTarget u₀ C
      have hZ_not := notMem_chainToggleTarget_of_mem_chainsIn (u₀ := u₀) hC
      have hnotYZ : ¬Y ⊆ Z₀ := fun hYZ ↦ hZ_not (hYZ hu₀Y)
      simp [hnotYZ, h_kill Z₀ (chainToggleTarget_subset_of_mem_chainsIn hC) u₀
        (mem_sdiff.mpr ⟨hu₀Y, hu₀J⟩) hZ_not hZY]

/-- Sharp two-weight alternating chain cancellation identity over an arbitrary commutative ring `R`
using strict inclusions `⊂` (requiring no idempotence on `α` or `β`). -/
theorem sum_chainsIn_add_eq_of_ssubset {R : Type*} [CommRing R] {U J : Finset ι} (hJU : J ⊆ U)
    {α β : Finset ι → R}
    (h_zero : ∀ X ⊆ U, ∀ Y ⊆ U, X ⊂ Y → β X * α Y = 0)
    (h_β0 : β ∅ = 0)
    (h_α_down : ∀ A ⊆ J, ∀ B ⊆ J, A ⊂ B → α A * α B = α B)
    (h_α_up : ∀ X ⊆ U, ∀ u₀ ∈ U \ J, u₀ ∉ X → α X * α (insert u₀ X) = α X)
    (h_β_up : ∀ X ⊆ U, ∀ u₀ ∈ J, u₀ ∉ X → β X * β (insert u₀ X) = β X)
    (h_β_down : ∀ A ⊆ U, ∀ B ⊆ U, J ⊆ A → A ⊂ B → β A * β B = β B)
    (h_kill : ∀ X ⊆ U, ∀ Y ⊆ U, ∀ u₀ ∈ Y \ J, u₀ ∉ X → insert u₀ X = Y → α X * β Y = 0) :
    ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (α X + β X) =
      (if J = U then ∑ P ∈ U.powerset, (-1 : R) ^ P.card * α P else 0) -
        (∑ P ∈ J.powerset.erase J, (-1 : R) ^ P.card * α P) *
          (∑ Q ∈ (U \ J).powerset, (-1 : R) ^ Q.card * β (J ∪ Q)) := by
  have hexp : ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (α X + β X) =
      (∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, α X) +
        ∑ C ∈ chainsIn U, ∑ Y ∈ C,
          (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then β X else α X) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun _ hC ↦ ?_
    rcases mem_chainsIn.mp hC with ⟨_, hCU, hch⟩
    rw [prod_add_eq_of_ssubset_mul_eq_zero hch (fun X hX Y hY ↦ h_zero X (hCU X hX) Y (hCU Y hY)),
      left_distrib, mul_sum]
  have hpart1 : ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, α X =
      if J = U then ∑ P ∈ U.powerset, (-1 : R) ^ P.card * α P else 0 := by
    split_ifs with hJU_eq
    · subst hJU_eq; exact sum_chainsIn_eq_of_ssubset_absorb h_α_down
    · obtain ⟨u₀, hu₀U, hu₀J⟩ := not_subset.mp fun hUJ ↦ hJU_eq (Subset.antisymm hJU hUJ)
      exact sum_chainsIn_eq_zero_of_insert_absorb hu₀U
        (fun X hXU hu₀X ↦ h_α_up X hXU u₀ (mem_sdiff.mpr ⟨hu₀U, hu₀J⟩) hu₀X)
  have hpart2 : ∑ C ∈ chainsIn U, ∑ Y ∈ C,
      (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (if Y ⊆ X then β X else α X) =
      - (∑ P ∈ J.powerset.erase J, (-1 : R) ^ P.card * α P) *
        (∑ Q ∈ (U \ J).powerset, (-1 : R) ^ Q.card * β (J ∪ Q)) := by
    rw [sum_chainsIn_sum_mem_eq, sum_eq_single J]
    · rcases J.eq_empty_or_nonempty with rfl | hJ_ne
      · simp only [powerset_empty, erase_singleton, sum_empty, neg_zero, zero_mul]
        exact sum_eq_zero fun _ hC ↦ by
          rw [prod_eq_zero (mem_filter.mp hC).2 (by simp [h_β0]), mul_zero]
      · exact sum_chainsIn_filter_mem_eq_mul_of_ssubset_absorb hJU hJ_ne h_α_down h_β_down
    · intro Y hY hYJ
      exact sum_chainsIn_filter_mem_eq_zero_of_ne hJU (mem_powerset.mp hY) hYJ
        h_α_up h_β_up (fun X hXU ↦ h_kill X hXU Y (mem_powerset.mp hY))
    · exact fun hJ_not ↦ False.elim (hJ_not (mem_powerset.mpr hJU))
  rw [hexp, hpart1, hpart2, neg_mul, ← sub_eq_add_neg]

/-- General two-weight alternating chain cancellation identity over an arbitrary `[CommRing R]`:
evaluates `∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (α X + β X)` under the seven
algebraic hypotheses (`h_zero`, `h_β0`, `h_α_down`, `h_α_up`, `h_β_up`, `h_β_down`, `h_kill`). -/
theorem sum_chainsIn_add_eq {R : Type*} [CommRing R] {U J : Finset ι} (hJU : J ⊆ U)
    {α β : Finset ι → R}
    (h_zero : ∀ X ⊆ U, ∀ Y ⊆ U, X ⊆ Y → β X * α Y = 0)
    (h_β0 : β ∅ = 0)
    (h_α_down : ∀ A ⊆ J, ∀ B ⊆ J, A ⊆ B → α A * α B = α B)
    (h_α_up : ∀ X ⊆ U, ∀ u₀ ∈ U \ J, u₀ ∉ X → α X * α (insert u₀ X) = α X)
    (h_β_up : ∀ X ⊆ U, ∀ u₀ ∈ J, u₀ ∉ X → β X * β (insert u₀ X) = β X)
    (h_β_down : ∀ A ⊆ U, ∀ B ⊆ U, J ⊆ A → A ⊆ B → β A * β B = β B)
    (h_kill : ∀ X ⊆ U, ∀ Y ⊆ U, ∀ u₀ ∈ Y \ J, u₀ ∉ X → insert u₀ X = Y → α X * β Y = 0) :
    ∑ C ∈ chainsIn U, (-1 : R) ^ (C.card - 1) * ∏ X ∈ C, (α X + β X) =
      (if J = U then ∑ P ∈ U.powerset, (-1 : R) ^ P.card * α P else 0) -
        (∑ P ∈ J.powerset.erase J, (-1 : R) ^ P.card * α P) *
          (∑ Q ∈ (U \ J).powerset, (-1 : R) ^ Q.card * β (J ∪ Q)) :=
  sum_chainsIn_add_eq_of_ssubset hJU
    (fun X hXU Y hYU hXY ↦ h_zero X hXU Y hYU hXY.subset) h_β0
    (fun A hAJ B hBJ hAB ↦ h_α_down A hAJ B hBJ hAB.subset) h_α_up h_β_up
    (fun A hAU B hBU hJA hAB ↦ h_β_down A hAU B hBU hJA hAB.subset) h_kill

end TwoWeightChainCancellation

/-! ### 5. Non-Vacuity and Sharpness Witnesses over `ℤ` -/

section Witnesses

/-- Non-vacuity and non-tautology witness on `U = {0, 1} : Finset (Fin 2)`. -/
theorem chainsIn_fin2_witness :
    let U : Finset (Fin 2) := {0, 1}
    (chainsIn U).card = 6 ∧ ({∅, {0}, {0, 1}} : Finset (Finset (Fin 2))) ∈ chainsIn U ∧
      ({∅, {0}, {1}} : Finset (Finset (Fin 2))) ∉ chainsIn U := by
  decide

/-- Nontrivial nonzero witness over `ℤ` for `sum_chainsIn_add_eq` with `J = U = {0, 1}`
(sum equals `-1 ≠ 0`). -/
theorem sum_chainsIn_add_eq_witness_top_int :
    let U : Finset (Fin 2) := {0, 1}
    let α : Finset (Fin 2) → ℤ := fun X ↦ if X = {0, 1} then 0 else 1
    let β : Finset (Fin 2) → ℤ := fun _ ↦ 0
    (∀ X ⊆ U, ∀ Y ⊆ U, X ⊆ Y → β X * α Y = 0) ∧ β ∅ = 0 ∧
    (∀ A ⊆ U, ∀ B ⊆ U, A ⊆ B → α A * α B = α B) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ U \ U, u₀ ∉ X → α X * α (insert u₀ X) = α X) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ U, u₀ ∉ X → β X * β (insert u₀ X) = β X) ∧
    (∀ A ⊆ U, ∀ B ⊆ U, U ⊆ A → A ⊆ B → β A * β B = β B) ∧
    (∀ X ⊆ U, ∀ Y ⊆ U, ∀ u₀ ∈ Y \ U, u₀ ∉ X → insert u₀ X = Y → α X * β Y = 0) ∧
    (∑ C ∈ chainsIn U, (-1 : ℤ) ^ (C.card - 1) * ∏ X ∈ C, (α X + β X)) = -1 := by decide

/-- Non-idempotent nonzero witness over `ℤ` for `sum_chainsIn_add_eq_of_ssubset` with
`J = U = {0, 1}` and both `α ≠ 0`, `β ≠ 0` (sum equals `7 ≠ 0`). -/
theorem sum_chainsIn_add_eq_of_ssubset_witness_top_int :
    let U : Finset (Fin 2) := {0, 1}
    let α : Finset (Fin 2) → ℤ := fun X ↦ if X = {0, 1} then 5 else 1
    let β : Finset (Fin 2) → ℤ := fun X ↦ if X = {0, 1} then 3 else 0
    (∀ X ⊆ U, ∀ Y ⊆ U, X ⊂ Y → β X * α Y = 0) ∧ β ∅ = 0 ∧
    (∀ A ⊆ U, ∀ B ⊆ U, A ⊂ B → α A * α B = α B) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ U \ U, u₀ ∉ X → α X * α (insert u₀ X) = α X) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ U, u₀ ∉ X → β X * β (insert u₀ X) = β X) ∧
    (∀ A ⊆ U, ∀ B ⊆ U, U ⊆ A → A ⊂ B → β A * β B = β B) ∧
    (∀ X ⊆ U, ∀ Y ⊆ U, ∀ u₀ ∈ Y \ U, u₀ ∉ X → insert u₀ X = Y → α X * β Y = 0) ∧
    (∑ C ∈ chainsIn U, (-1 : ℤ) ^ (C.card - 1) * ∏ X ∈ C, (α X + β X)) = 7 := by decide

/-- Nontrivial nonzero witness over `ℤ` for `sum_chainsIn_add_eq` with proper nonempty
`J = {0} ≠ U = {0, 1}` and both `α ≠ 0`, `β ≠ 0` (sum equals `-1 ≠ 0`). -/
theorem sum_chainsIn_add_eq_witness_proper_int :
    let U : Finset (Fin 2) := {0, 1}
    let J : Finset (Fin 2) := {0}
    let α : Finset (Fin 2) → ℤ := fun X ↦ if (0 : Fin 2) ∉ X then 1 else 0
    let β : Finset (Fin 2) → ℤ := fun X ↦ if X = {0} then 1 else 0
    J ⊆ U ∧ J ≠ U ∧ J.Nonempty ∧
    (∀ X ⊆ U, ∀ Y ⊆ U, X ⊆ Y → β X * α Y = 0) ∧ β ∅ = 0 ∧
    (∀ A ⊆ J, ∀ B ⊆ J, A ⊆ B → α A * α B = α B) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ U \ J, u₀ ∉ X → α X * α (insert u₀ X) = α X) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ J, u₀ ∉ X → β X * β (insert u₀ X) = β X) ∧
    (∀ A ⊆ U, ∀ B ⊆ U, J ⊆ A → A ⊆ B → β A * β B = β B) ∧
    (∀ X ⊆ U, ∀ Y ⊆ U, ∀ u₀ ∈ Y \ J, u₀ ∉ X → insert u₀ X = Y → α X * β Y = 0) ∧
    (∑ C ∈ chainsIn U, (-1 : ℤ) ^ (C.card - 1) * ∏ X ∈ C, (α X + β X)) = -1 := by decide

/-- Negative sharpness witness for `h_zero`: on `U = {0, 1}`, `J = {0}` over `ℤ`, all six remaining
hypotheses hold, `h_zero` fails at `{0} ⊂ {0, 1}`, and `LHS = 0 ≠ -1 = RHS`. -/
theorem sum_chainsIn_add_eq_counterexample_no_h_zero :
    let U : Finset (Fin 2) := {0, 1}
    let J : Finset (Fin 2) := {0}
    let α : Finset (Fin 2) → ℤ := fun _ ↦ 1
    let β : Finset (Fin 2) → ℤ := fun X ↦ if X = {0} then 1 else 0
    J ⊆ U ∧ β ∅ = 0 ∧ (∀ A ⊆ J, ∀ B ⊆ J, A ⊆ B → α A * α B = α B) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ U \ J, u₀ ∉ X → α X * α (insert u₀ X) = α X) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ J, u₀ ∉ X → β X * β (insert u₀ X) = β X) ∧
    (∀ A ⊆ U, ∀ B ⊆ U, J ⊆ A → A ⊆ B → β A * β B = β B) ∧
    (∀ X ⊆ U, ∀ Y ⊆ U, ∀ u₀ ∈ Y \ J, u₀ ∉ X → insert u₀ X = Y → α X * β Y = 0) ∧
    ¬(∀ X ⊆ U, ∀ Y ⊆ U, X ⊂ Y → β X * α Y = 0) ∧
    (∑ C ∈ chainsIn U, (-1 : ℤ) ^ (C.card - 1) * ∏ X ∈ C, (α X + β X)) = 0 ∧
    ((if J = U then ∑ P ∈ U.powerset, (-1 : ℤ) ^ P.card * α P else 0) -
      (∑ P ∈ J.powerset.erase J, (-1 : ℤ) ^ P.card * α P) *
        (∑ Q ∈ (U \ J).powerset, (-1 : ℤ) ^ Q.card * β (J ∪ Q))) = -1 := by decide

/-- Negative sharpness witness for `h_β0`: on `U = {0, 1}`, `J = ∅` over `ℤ`, all six remaining
hypotheses hold, `β ∅ = 1 ≠ 0`, and `LHS = 1 ≠ 0 = RHS`. -/
theorem sum_chainsIn_add_eq_counterexample_no_h_β0 :
    let U : Finset (Fin 2) := {0, 1}
    let J : Finset (Fin 2) := ∅
    let α : Finset (Fin 2) → ℤ := fun _ ↦ 0
    let β : Finset (Fin 2) → ℤ := fun X ↦ if X = ∅ then 1 else 0
    J ⊆ U ∧ (∀ X ⊆ U, ∀ Y ⊆ U, X ⊆ Y → β X * α Y = 0) ∧ β ∅ ≠ 0 ∧
    (∀ A ⊆ J, ∀ B ⊆ J, A ⊆ B → α A * α B = α B) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ U \ J, u₀ ∉ X → α X * α (insert u₀ X) = α X) ∧
    (∀ X ⊆ U, ∀ u₀ ∈ J, u₀ ∉ X → β X * β (insert u₀ X) = β X) ∧
    (∀ A ⊆ U, ∀ B ⊆ U, J ⊆ A → A ⊆ B → β A * β B = β B) ∧
    (∀ X ⊆ U, ∀ Y ⊆ U, ∀ u₀ ∈ Y \ J, u₀ ∉ X → insert u₀ X = Y → α X * β Y = 0) ∧
    (∑ C ∈ chainsIn U, (-1 : ℤ) ^ (C.card - 1) * ∏ X ∈ C, (α X + β X)) = 1 ∧
    ((if J = U then ∑ P ∈ U.powerset, (-1 : ℤ) ^ P.card * α P else 0) -
      (∑ P ∈ J.powerset.erase J, (-1 : ℤ) ^ P.card * α P) *
        (∑ Q ∈ (U \ J).powerset, (-1 : ℤ) ^ Q.card * β (J ∪ Q))) = 0 := by decide

end Witnesses

end Finset
