module

public import PaperLib.Order.UpperLower.CompactPoset
public import Mathlib.Order.Ideal
public import Mathlib.Order.WellQuasiOrder

import PaperLib.Order.UpperLower.Dilworth
import PaperLib.Order.UpperLower.NoetherianPoset
import PaperLib.Order.WellQuasiOrder.ForbiddenBasis
import PaperLib.Order.WellQuasiOrder.Higman
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Compactness.Compact

/-!
# Infinite Dilworth, Smyth Domination, Rado's Structure, and Jančar's $\omega^2$-WQO Theorem

This module develops four interconnected pillars of infinitary order and well-quasi-order theory:

1. **Infinite Dilworth's theorem**: Combining finite Dilworth chain partitions
   (`Finset.exists_chain_partition_of_forall_antichain_le`) with Tychonoff compactness on
   `P → Fin w` (discrete `Fin w`), every partial order of bounded finite antichain width `w`
   admits a chain coloring (`Order.exists_chain_coloring_of_forall_antichain_le`) and a finite
   chain partition (`Order.exists_chain_partition_of_forall_antichain_le`), yielding the exact
   finite-width min--max duality `Order.hasFiniteAntichainWidth_iff_exists_chain_partition`
   (including `w = 0`).
2. **Countability in countable WQO preorders**: Using Robertson--Seymour finite forbidden bases
   (`Order.isLowerSet_iff_exists_finite_isForbiddenBasis`), countable WQO preorders have only
   countably many lower sets, upper sets, and ideals
   (`Order.countable_lowerSet_of_wellQuasiOrderedLE`,
   `Order.countable_upperSet_of_wellQuasiOrderedLE`,
   `Order.countable_ideal_of_wellQuasiOrderedLE`).
3. **Smyth / upward-domination quasi-order**: `Order.SmythLE X Y` (`∀ y ∈ Y, ∃ x ∈ X, x ≤ y`)
   with upper-closure/complement characterizations (`Order.smythLE_iff_upperClosure_subset`,
   `Order.smythLE_iff_compl_upperClosure_subset`), antisymmetry on antichains
   (`Order.eq_of_isAntichain_of_smythLE_of_smythLE`), and embedding pullback.
4. **Rado's poset and Jančar's $\omega^2$-WQO theorem**: Rado's partial order `Order.RadoPoset`
   (`{(i, j) ∈ ℕ × ℕ | i < j}`), proof that `Order.RadoPoset` is WQO
   (`Order.wellQuasiOrderedLE_radoPoset`) yet has an infinite ideal antichain
   (`Order.isAntichain_radoIdeal`), `Order.IsOmegaTwoWQO`, finite ideal decomposition of lower sets
   (`Order.exists_finset_ideal_eq_lowerSet`), finite-tuple Infinite Ramsey
   (`Order.exists_strictMono_ramsey_fin`), and Jančar's four-way equivalence
   (`Order.tfae_isOmegaTwoWQO`).

## Main declarations

- `Order.HasFiniteAntichainWidth`, `Order.card_le_ncard_of_chain_cover`,
  `Order.exists_chain_coloring_of_forall_antichain_le`,
  `Order.exists_chain_partition_of_forall_antichain_le`,
  `Order.hasFiniteAntichainWidth_iff_exists_chain_partition`
- `Order.countable_lowerSet_of_wellQuasiOrderedLE`,
  `Order.countable_upperSet_of_wellQuasiOrderedLE`,
  `Order.countable_ideal_of_wellQuasiOrderedLE`
- `Order.SmythLE`, `Order.smythLE_iff_upperClosure_subset`,
  `Order.smythLE_iff_compl_upperClosure_subset`, `Order.eq_of_isAntichain_of_smythLE_of_smythLE`,
  `OrderEmbedding.wellQuasiOrdered_smythLE`
- `Order.RadoPoset`, `Order.wellQuasiOrderedLE_radoPoset`, `Order.radoIdeal`,
  `Order.isAntichain_radoIdeal`, `Order.not_wellQuasiOrderedLE_ideal_radoPoset`,
  `Order.not_wellQuasiOrderedLE_lowerSet_radoPoset`, `Order.not_wellQuasiOrdered_smythLE_radoPoset`
- `Order.IsOmegaTwoWQO`, `OrderIso.isOmegaTwoWQO_iff`, `OrderEmbedding.isOmegaTwoWQO`,
  `Order.exists_finset_ideal_eq_lowerSet`,
  `Order.wellQuasiOrderedLE_ideal_iff_wellQuasiOrderedLE_lowerSet`,
  `Order.wellQuasiOrdered_smythLE_iff_wellQuasiOrderedLE_lowerSet`,
  `Order.exists_strictMono_ramsey_fin`, `Order.wellQuasiOrdered_smythLE_iff_isOmegaTwoWQO`,
  `Order.wellQuasiOrderedLE_lowerSet_iff_isOmegaTwoWQO`, `Order.tfae_isOmegaTwoWQO`
-/

@[expose] public section

namespace Order

section InfiniteDilworth

/-- A type `P` equipped with `≤` has exact finite antichain width `w` if every finite antichain
in `P` has cardinality at most `w` and there exists a finite antichain in `P` of cardinality `w`.
-/
def HasFiniteAntichainWidth (P : Type*) [LE P] (w : ℕ) : Prop :=
  (∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w) ∧
    ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = w

/-- Definitional characterization of `Order.HasFiniteAntichainWidth`. -/
theorem hasFiniteAntichainWidth_def (P : Type*) [LE P] (w : ℕ) :
    HasFiniteAntichainWidth P w ↔
      (∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w) ∧
        ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = w :=
  Iff.rfl

/-- Characterization of `Order.HasFiniteAntichainWidth P w`. -/
@[simp, grind =]
theorem hasFiniteAntichainWidth_iff {P : Type*} [LE P] {w : ℕ} :
    HasFiniteAntichainWidth P w ↔
      (∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w) ∧
        ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = w :=
  Iff.rfl

/-- Every preorder with exact finite antichain width `w` satisfies
`Order.HasBoundedAntichainWidth P w`. -/
theorem HasFiniteAntichainWidth.hasBoundedAntichainWidth {P : Type*} [Preorder P] {w : ℕ}
    (h : HasFiniteAntichainWidth P w) : HasBoundedAntichainWidth P w :=
  h.1

/-- A type equipped with `≤` has exact finite antichain width `0` if and only if it is empty. -/
theorem HasFiniteAntichainWidth.zero_iff_isEmpty (P : Type*) [LE P] :
    HasFiniteAntichainWidth P 0 ↔ IsEmpty P := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_⟩
    have hcard := h.1 {x} (by simpa only [Finset.coe_singleton] using IsAntichain.singleton)
    simp at hcard
  · intro _
    refine ⟨fun A _ ↦ ?_, ∅, by simp, rfl⟩
    rw [Finset.eq_empty_of_isEmpty A]
    exact le_rfl

/-- On a finite partial order `P`, `Order.HasFiniteAntichainWidth P w` holds if and only if
`Order.antichainWidth P = w`. -/
theorem hasFiniteAntichainWidth_iff_antichainWidth_eq {P : Type*} [PartialOrder P] [Fintype P]
    {w : ℕ} : HasFiniteAntichainWidth P w ↔ antichainWidth P = w := by
  constructor
  · rintro ⟨hw, A, hA, rfl⟩
    exact le_antisymm ((antichainWidth_le_iff A.card).mpr hw) (card_le_antichainWidth hA)
  · rintro rfl
    exact ⟨(antichainWidth_le_iff (P := P) _).mp le_rfl,
      exists_isAntichain_card_eq_antichainWidth P⟩

/-- Weak duality for infinite partial orders: every finite antichain `A` has cardinality at most
the cardinality of any finite chain cover `𝒞` of `Set.univ`. -/
theorem card_le_ncard_of_chain_cover {P : Type*} [PartialOrder P] {𝒞 : Set (Set P)}
    (hfin : 𝒞.Finite) (hchain : ∀ C ∈ 𝒞, IsChain (· ≤ ·) C) (hcov : ⋃₀ 𝒞 = Set.univ)
    {A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P)) : A.card ≤ 𝒞.ncard := by
  classical
  have hmem : ∀ x ∈ (A : Set P), ∃ C ∈ 𝒞, x ∈ C := fun x _ ↦ by
    have hx : x ∈ ⋃₀ 𝒞 := hcov ▸ Set.mem_univ x
    exact Set.mem_sUnion.mp hx
  choose pick hpick_mem hpick_in using hmem
  let f : P → Set P := fun x ↦ if hx : x ∈ (A : Set P) then pick x hx else ∅
  have hf_mem : ∀ x ∈ (A : Set P), f x ∈ 𝒞 := fun x hx ↦ by
    simpa only [f, dite_eq_left hx] using hpick_mem x hx
  have hf_in : ∀ x ∈ (A : Set P), x ∈ f x := fun x hx ↦ by
    simpa only [f, dite_eq_left hx] using hpick_in x hx
  have hf_inj : Set.InjOn f (A : Set P) := by
    intro x hx y hy hxy
    by_contra hne
    have hch := hchain (f x) (hf_mem x hx)
    have hyfx : y ∈ f x := hxy ▸ hf_in y hy
    rcases hch (hf_in x hx) hyfx hne with hle | hle
    · exact hA hx hy hne hle
    · exact hA hy hx (fun h ↦ hne h.symm) hle
  rw [← Set.ncard_coe_finset A]
  exact Set.ncard_le_ncard_of_injOn f hf_mem hf_inj hfin

private lemma exists_finset_chain_coloring_of_forall_antichain_le {P : Type*} [PartialOrder P]
    {w : ℕ} (hw_pos : 0 < w)
    (hw : ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w) (s : Finset P) :
    ∃ c : P → Fin w, ∀ i : Fin w, IsChain (· ≤ ·) ((s : Set P) ∩ c ⁻¹' {i}) := by
  classical
  obtain ⟨𝒞, hcard, hmem, -, hunion⟩ :=
    Finset.exists_chain_partition_of_forall_antichain_le s fun A _ hA ↦ hw A hA
  let e : 𝒞 ≃ Fin 𝒞.card :=
    (Fintype.equivFin 𝒞).trans (Fin.castOrderIso (Fintype.card_coe 𝒞)).toEquiv
  let colorChain : 𝒞 → Fin w := fun C ↦ Fin.castLE hcard (e C)
  have hcolor_inj : Function.Injective colorChain := fun C₁ C₂ h ↦
    e.injective (Fin.castLE_injective hcard h)
  have hcov : ∀ x ∈ s, ∃ C ∈ 𝒞, x ∈ C := fun x hx ↦
    Finset.mem_biUnion.mp (hunion.symm ▸ hx)
  let c : P → Fin w := fun x ↦
    if hx : x ∈ s then
      let C := (hcov x hx).choose
      colorChain ⟨C, (hcov x hx).choose_spec.1⟩
    else ⟨0, hw_pos⟩
  refine ⟨c, fun i x hx y hy hne ↦ ?_⟩
  rcases hx with ⟨hxs, hcx⟩
  rcases hy with ⟨hys, hcy⟩
  have hxs' : x ∈ s := hxs
  have hys' : y ∈ s := hys
  simp only [Set.mem_preimage, Set.mem_singleton_iff, c, dite_eq_left hxs',
    dite_eq_left hys'] at hcx hcy
  have hC_eq : (hcov x hxs').choose = (hcov y hys').choose :=
    congrArg Subtype.val (hcolor_inj (hcx.trans hcy.symm))
  have hxC : x ∈ (hcov x hxs').choose := (hcov x hxs').choose_spec.2
  have hyC : y ∈ (hcov x hxs').choose := hC_eq ▸ (hcov y hys').choose_spec.2
  exact (hmem _ (hcov x hxs').choose_spec.1).2.2 hxC hyC hne

/-- **Infinite Dilworth's theorem (coloring form)**: in an arbitrary partial order `P`, if every
finite antichain has cardinality at most `w`, then there exists a coloring `c : P → Fin w` whose
fibers `c ⁻¹' {i}` are all chains. Handles `w = 0` (`IsEmpty P`) via `isEmptyElim`. -/
theorem exists_chain_coloring_of_forall_antichain_le {P : Type*} [PartialOrder P] {w : ℕ}
    (hw : ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w) :
    ∃ c : P → Fin w, ∀ i : Fin w, IsChain (· ≤ ·) (c ⁻¹' {i}) := by
  classical
  rcases Nat.eq_zero_or_pos w with rfl | hw_pos
  · have : IsEmpty P := ⟨fun x ↦ by
      have h := hw {x} (by simpa only [Finset.coe_singleton] using IsAntichain.singleton)
      simp at h⟩
    exact ⟨isEmptyElim, fun i ↦ i.elim0⟩
  · let _ : TopologicalSpace (Fin w) := ⊥
    have _ : DiscreteTopology (Fin w) := discreteTopology_bot _
    let K (s : Finset P) : Set (P → Fin w) :=
      {c | ∀ i : Fin w, IsChain (· ≤ ·) ((s : Set P) ∩ c ⁻¹' {i})}
    have hK_eq (s : Finset P) :
        K s = ⋂ x ∈ s, ⋂ y ∈ s,
          if x = y ∨ x ≤ y ∨ y ≤ x then Set.univ else {c : P → Fin w | c x ≠ c y} := by
      ext c
      simp only [K, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hc x hx y hy
        split_ifs with hxy
        · trivial
        · intro hce
          push Not at hxy
          rcases hxy with ⟨hne, hxy, hyx⟩
          rcases hc (c x) ⟨hx, rfl⟩ ⟨hy, hce.symm⟩ hne with hle | hle
          · exact hxy hle
          · exact hyx hle
      · intro hc i x hx y hy hne
        have hcxy := hc x hx.1 y hy.1
        split_ifs at hcxy with hxy
        · rcases hxy with rfl | hle | hle
          · exact (hne rfl).elim
          · exact Or.inl hle
          · exact Or.inr hle
        · exact (hcxy (hx.2.trans hy.2.symm)).elim
    have hK_closed (s : Finset P) : IsClosed (K s) := by
      rw [hK_eq s]
      refine isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦ ?_
      split_ifs
      · exact isClosed_univ
      · have hcont : Continuous (fun c : P → Fin w ↦ (c x, c y)) :=
          (continuous_apply x).prodMk (continuous_apply y)
        exact (isClosed_discrete {p : Fin w × Fin w | p.1 ≠ p.2}).preimage hcont
    have hK_compact (s : Finset P) : IsCompact (K s) :=
      isCompact_univ.of_isClosed_subset (hK_closed s) (Set.subset_univ _)
    have hK_ne (s : Finset P) : (K s).Nonempty :=
      exists_finset_chain_coloring_of_forall_antichain_le hw_pos hw s
    have hK_dir : Directed (· ⊇ ·) K := fun s₁ s₂ ↦ by
      refine ⟨s₁ ∪ s₂, fun c hc i ↦ (hc i).mono ?_, fun c hc i ↦ (hc i).mono ?_⟩
      · exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr Finset.subset_union_left)
      · exact Set.inter_subset_inter_left _ (Finset.coe_subset.mpr Finset.subset_union_right)
    obtain ⟨c, hc⟩ :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        K hK_dir hK_ne hK_compact hK_closed
    refine ⟨c, fun i x hx y hy hne ↦ ?_⟩
    have hcxy := Set.mem_iInter.mp hc {x, y} i
    exact hcxy ⟨Finset.mem_insert_self x {y}, hx⟩
      ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self y), hy⟩ hne

/-- **Infinite Dilworth's theorem (chain-partition form)**: in an arbitrary partial order `P` (with
no finiteness assumption), if every finite antichain has cardinality at most `w`, then `P` can be
partitioned into a finite family of at most `w` pairwise disjoint nonempty chains. -/
theorem exists_chain_partition_of_forall_antichain_le {P : Type*} [PartialOrder P] {w : ℕ}
    (hw : ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w) :
    ∃ 𝒞 : Set (Set P), 𝒞.Finite ∧ 𝒞.ncard ≤ w ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) C) ∧ 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = Set.univ := by
  obtain ⟨c, hc⟩ := exists_chain_coloring_of_forall_antichain_le hw
  let 𝒞 : Set (Set P) := (fun i : Fin w ↦ c ⁻¹' {i}) '' {i : Fin w | (c ⁻¹' {i}).Nonempty}
  refine ⟨𝒞, (Set.toFinite _).image _, ?_, ?_, ?_, ?_⟩
  · calc
      𝒞.ncard ≤ (Set.range (fun i : Fin w ↦ c ⁻¹' {i})).ncard :=
        Set.ncard_le_ncard (Set.image_subset_range _ _) (Set.finite_range _)
      _ ≤ (Set.univ : Set (Fin w)).ncard := by
        rw [← Set.image_univ]
        exact Set.ncard_image_le (Set.finite_univ : (Set.univ : Set (Fin w)).Finite)
      _ = w := by simp
  · rintro _ ⟨i, hi, rfl⟩
    exact ⟨hi, hc i⟩
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    exact hxi.symm.trans hxj
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_sUnion.mpr ?_
    exact ⟨c ⁻¹' {c x}, ⟨c x, ⟨x, rfl⟩, rfl⟩, rfl⟩

/-- If `P` has exact finite antichain width `w`, then `P` admits a partition into exactly `w`
pairwise disjoint nonempty chains. -/
theorem exists_chain_partition_ncard_eq_of_hasFiniteAntichainWidth {P : Type*} [PartialOrder P]
    {w : ℕ} (hw : HasFiniteAntichainWidth P w) :
    ∃ 𝒞 : Set (Set P), 𝒞.Finite ∧ 𝒞.ncard = w ∧
      (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) C) ∧ 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = Set.univ := by
  obtain ⟨𝒞, hfin, hle, hmem, hdisj, hunion⟩ :=
    exists_chain_partition_of_forall_antichain_le hw.hasBoundedAntichainWidth
  obtain ⟨A, hA, rfl⟩ := hw.2
  have hge : A.card ≤ 𝒞.ncard :=
    card_le_ncard_of_chain_cover hfin (fun C hC ↦ (hmem C hC).2) hunion hA
  exact ⟨𝒞, hfin, le_antisymm hle hge, hmem, hdisj, hunion⟩

/-- **Exact-width Infinite Dilworth Duality**: a partial order `P` has exact finite antichain
width `w` if and only if `P` admits a partition into `w` pairwise disjoint nonempty chains and every
finite chain cover of `P` has cardinality at least `w`. -/
theorem hasFiniteAntichainWidth_iff_exists_chain_partition {P : Type*} [PartialOrder P] {w : ℕ} :
    HasFiniteAntichainWidth P w ↔
      (∃ 𝒞 : Set (Set P), 𝒞.Finite ∧ 𝒞.ncard = w ∧
        (∀ C ∈ 𝒞, C.Nonempty ∧ IsChain (· ≤ ·) C) ∧ 𝒞.PairwiseDisjoint id ∧ ⋃₀ 𝒞 = Set.univ) ∧
      (∀ 𝒞' : Set (Set P), 𝒞'.Finite → (∀ C ∈ 𝒞', IsChain (· ≤ ·) C) →
        ⋃₀ 𝒞' = Set.univ → w ≤ 𝒞'.ncard) := by
  constructor
  · intro hw
    refine ⟨exists_chain_partition_ncard_eq_of_hasFiniteAntichainWidth hw,
      fun 𝒞' hfin hchain hunion ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := hw.2
    exact card_le_ncard_of_chain_cover hfin hchain hunion hA
  · rintro ⟨⟨𝒞, hfin, hcard, hmem, _, hunion⟩, hmin⟩
    refine ⟨fun A hA ↦ ?_, ?_⟩
    · exact (card_le_ncard_of_chain_cover hfin (fun C hC ↦ (hmem C hC).2) hunion hA).trans
        hcard.le
    · rcases Nat.eq_zero_or_pos w with rfl | hw_pos
      · exact ⟨∅, by simp, rfl⟩
      · by_contra hno
        push Not at hno
        have hlt : ∀ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) → A.card ≤ w - 1 := by
          intro A hA
          have hle := card_le_ncard_of_chain_cover hfin (fun C hC ↦ (hmem C hC).2) hunion hA
          have hne : A.card ≠ w := hno A hA
          omega
        obtain ⟨𝒞', hfin', hcard', hmem', _, hunion'⟩ :=
          exists_chain_partition_of_forall_antichain_le hlt
        have hwle := hmin 𝒞' hfin' (fun C hC ↦ (hmem' C hC).2) hunion'
        omega

/-- Positive witness on an infinite poset: `ℕ` has exact finite antichain width `1`. -/
theorem hasFiniteAntichainWidth_nat_one : HasFiniteAntichainWidth ℕ 1 := by
  refine ⟨fun A hA ↦ Finset.card_le_one.mpr fun x hx y hy ↦ ?_, {0}, by simp, rfl⟩
  by_contra hne
  exact (le_total x y).elim (hA hx hy hne) (hA hy hx fun h ↦ hne h.symm)

/-- Boundary witness for `w = 0`: `Fin 0` has exact finite antichain width `0`. -/
theorem hasFiniteAntichainWidth_fin_zero : HasFiniteAntichainWidth (Fin 0) 0 :=
  (HasFiniteAntichainWidth.zero_iff_isEmpty (Fin 0)).mpr inferInstance

/-- Negative witness: `ℕ × ℕ` fails `Order.HasBoundedAntichainWidth (ℕ × ℕ) w` for every `w`,
since `{(k, w - k) | k ≤ w}` is an antichain of cardinality `w + 1`. -/
theorem not_hasBoundedAntichainWidth_nat_prod (w : ℕ) :
    ¬ HasBoundedAntichainWidth (ℕ × ℕ) w := by
  intro hw
  let A : Finset (ℕ × ℕ) := (Finset.range (w + 1)).image fun k ↦ (k, w - k)
  have hanti : IsAntichain (· ≤ ·) (A : Set (ℕ × ℕ)) := by
    rintro _ hx _ hy hne ⟨h1, h2⟩
    simp only [A, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx hy
    rcases hx with ⟨k₁, hk₁, rfl⟩
    rcases hy with ⟨k₂, hk₂, rfl⟩
    apply hne
    have heq : k₁ = k₂ := by omega
    subst heq
    rfl
  have hinj : Set.InjOn (fun k : ℕ ↦ (k, w - k)) (Finset.range (w + 1) : Set ℕ) :=
    fun _ _ _ _ h ↦ congrArg Prod.fst h
  have hcard : A.card = w + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle := hw A hanti
  omega

end InfiniteDilworth

section CountableWQO

/-- Every countable well-quasi-ordered preorder has only countably many lower sets. -/
theorem countable_lowerSet_of_wellQuasiOrderedLE {P : Type*} [Preorder P] [Countable P]
    [WellQuasiOrderedLE P] : Countable (LowerSet P) := by
  classical
  let φ : Finset P → LowerSet P := fun F ↦ (upperClosure (F : Set P)).compl
  have hsurj : Function.Surjective φ := fun L ↦ by
    obtain ⟨F, hF_fin, hF_basis⟩ := isLowerSet_iff_exists_finite_isForbiddenBasis.mp L.lower
    refine ⟨hF_fin.toFinset, SetLike.coe_injective ?_⟩
    have hL_eq : (L : Set P) = (upperClosure F : Set P)ᶜ :=
      isForbiddenBasis_iff_eq_compl_upperClosure.mp hF_basis
    simpa only [φ, UpperSet.coe_compl, Set.Finite.coe_toFinset] using hL_eq.symm
  exact hsurj.countable

/-- Every countable well-quasi-ordered preorder has only countably many upper sets. -/
theorem countable_upperSet_of_wellQuasiOrderedLE {P : Type*} [Preorder P] [Countable P]
    [WellQuasiOrderedLE P] : Countable (UpperSet P) :=
  have : Countable (LowerSet P) := countable_lowerSet_of_wellQuasiOrderedLE
  Countable.of_equiv (LowerSet P) upperSetIsoLowerSet.toEquiv.symm

/-- Every countable well-quasi-ordered preorder has only countably many upward-directed order ideals
(`Order.Ideal P`). -/
theorem countable_ideal_of_wellQuasiOrderedLE {P : Type*} [Preorder P] [Countable P]
    [WellQuasiOrderedLE P] : Countable (Order.Ideal P) :=
  have : Countable (LowerSet P) := countable_lowerSet_of_wellQuasiOrderedLE
  Function.Injective.countable Order.Ideal.toLowerSet_injective

end CountableWQO

section SmythDomination

/-- The **Smyth (upward-domination) quasi-order** on subsets `Set α`: `SmythLE X Y` holds if every
element `y ∈ Y` lies above some element `x ∈ X`. -/
def SmythLE {α : Type*} [LE α] (X Y : Set α) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, x ≤ y

/-- Definitional characterization of `Order.SmythLE`. -/
theorem smythLE_def {α : Type*} [LE α] (X Y : Set α) :
    SmythLE X Y ↔ ∀ y ∈ Y, ∃ x ∈ X, x ≤ y :=
  Iff.rfl

/-- Characterization of `Order.SmythLE X Y`. -/
@[simp, grind =]
theorem smythLE_iff {α : Type*} [LE α] {X Y : Set α} :
    SmythLE X Y ↔ ∀ y ∈ Y, ∃ x ∈ X, x ≤ y :=
  Iff.rfl

/-- Every set is Smyth-related to the empty set on the right. -/
theorem smythLE_empty_right {α : Type*} [LE α] (X : Set α) : SmythLE X ∅ :=
  fun _ h ↦ False.elim h

/-- `SmythLE ∅ Y` holds if and only if `Y = ∅`. -/
theorem smythLE_empty_left_iff {α : Type*} [LE α] {Y : Set α} :
    SmythLE (∅ : Set α) Y ↔ Y = ∅ := by
  simp [Set.eq_empty_iff_forall_notMem]

/-- Characterization of `Order.SmythLE X {y}`. -/
@[grind =]
theorem smythLE_singleton_iff {α : Type*} [LE α] {X : Set α} {y : α} :
    SmythLE X {y} ↔ ∃ x ∈ X, x ≤ y := by
  simp

/-- Characterization of `Order.SmythLE {x} Y`. -/
theorem smythLE_singleton_left_iff {α : Type*} [LE α] {x : α} {Y : Set α} :
    SmythLE ({x} : Set α) Y ↔ ∀ y ∈ Y, x ≤ y := by
  simp

/-- On singletons, `Order.SmythLE {x} {y}` reduces to `x ≤ y`. -/
theorem smythLE_singleton_singleton_iff {α : Type*} [LE α] {x y : α} :
    SmythLE ({x} : Set α) {y} ↔ x ≤ y := by
  simp

section SmythPreorder

variable {α β : Type*} [Preorder α] [Preorder β]

/-- Reflexivity of `Order.SmythLE` on preorders. -/
theorem SmythLE.refl (X : Set α) : SmythLE X X :=
  fun y hy ↦ ⟨y, hy, le_rfl⟩

/-- Transitivity of `Order.SmythLE` on preorders. -/
theorem SmythLE.trans {X Y Z : Set α} (hXY : SmythLE X Y) (hYZ : SmythLE Y Z) : SmythLE X Z :=
  fun z hz ↦
    let ⟨y, hy, hyz⟩ := hYZ z hz
    let ⟨x, hx, hxy⟩ := hXY y hy
    ⟨x, hx, hxy.trans hyz⟩

/-- `Order.SmythLE` forms a preorder relation on `Set α` whenever `α` is a preorder. -/
instance instIsPreorderSmythLE : IsPreorder (Set α) (SmythLE (α := α)) where
  refl := SmythLE.refl
  trans _ _ _ := SmythLE.trans

/-- Inclusion reverses `Order.SmythLE`: `Y ⊆ X` implies `SmythLE X Y`. -/
theorem smythLE_of_subset {X Y : Set α} (hYX : Y ⊆ X) : SmythLE X Y :=
  fun y hy ↦ ⟨y, hYX hy, le_rfl⟩

/-- `SmythLE X Y` holds if and only if `(upperClosure Y : Set α) ⊆ (upperClosure X : Set α)`. -/
theorem smythLE_iff_upperClosure_subset {X Y : Set α} :
    SmythLE X Y ↔ (upperClosure Y : Set α) ⊆ (upperClosure X : Set α) := by
  refine ⟨fun h z ⟨y, hy, hyz⟩ ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨x, hx, hxy⟩ := h y hy
    exact ⟨x, hx, hxy.trans hyz⟩
  · exact h (subset_upperClosure hy)

/-- `SmythLE X Y` holds if and only if
`(upperClosure X : Set α)ᶜ ⊆ (upperClosure Y : Set α)ᶜ`. -/
theorem smythLE_iff_compl_upperClosure_subset {X Y : Set α} :
    SmythLE X Y ↔ (upperClosure X : Set α)ᶜ ⊆ (upperClosure Y : Set α)ᶜ :=
  smythLE_iff_upperClosure_subset.trans Set.compl_subset_compl.symm

/-- `SmythLE X Y` holds if and only if `(upperClosure X).compl ≤ (upperClosure Y).compl` in
`LowerSet α`. -/
theorem smythLE_iff_upperClosure_compl_le {X Y : Set α} :
    SmythLE X Y ↔ (upperClosure X).compl ≤ (upperClosure Y).compl :=
  smythLE_iff_compl_upperClosure_subset

/-- On complements of lower sets, `SmythLE` coincides with inclusion of lower sets. -/
theorem smythLE_compl_lowerSet_iff {L₁ L₂ : LowerSet α} :
    SmythLE (L₁ : Set α)ᶜ (L₂ : Set α)ᶜ ↔ L₁ ≤ L₂ := by
  rw [smythLE_iff_compl_upperClosure_subset]
  have h1 : (upperClosure (L₁ : Set α)ᶜ : Set α) = (L₁ : Set α)ᶜ := L₁.lower.compl.upperClosure
  have h2 : (upperClosure (L₂ : Set α)ᶜ : Set α) = (L₂ : Set α)ᶜ := L₂.lower.compl.upperClosure
  rw [h1, h2, compl_compl, compl_compl]
  rfl

end SmythPreorder

/-- On antichains in a partial order, mutual `Order.SmythLE`-domination implies equality. -/
theorem eq_of_isAntichain_of_smythLE_of_smythLE {α : Type*} [PartialOrder α] {X Y : Set α}
    (hX : IsAntichain (· ≤ ·) X) (hY : IsAntichain (· ≤ ·) Y)
    (hXY : SmythLE X Y) (hYX : SmythLE Y X) : X = Y := by
  refine Set.Subset.antisymm (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨b, hb, hba⟩ := hYX a ha
    obtain ⟨a', ha', ha'b⟩ := hXY b hb
    obtain rfl : a' = a := hX.eq ha' ha (ha'b.trans hba)
    exact (le_antisymm ha'b hba) ▸ hb
  · obtain ⟨a, ha, hab⟩ := hXY b hb
    obtain ⟨b', hb', hb'a⟩ := hYX a ha
    obtain rfl : b' = b := hY.eq hb' hb (hb'a.trans hab)
    exact (le_antisymm hb'a hab) ▸ ha

/-- Direct image along an order isomorphism preserves and reflects `Order.SmythLE`. -/
@[grind =]
theorem _root_.OrderIso.smythLE_image_iff {α β : Type*} [LE α] [LE β] (e : α ≃o β)
    {X Y : Set α} : SmythLE (e '' X) (e '' Y) ↔ SmythLE X Y := by
  simp only [smythLE_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun y _ ↦ ?_
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hle⟩
    exact ⟨x, hx, e.map_rel_iff.mp hle⟩
  · rintro ⟨x, hx, hle⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, e.map_rel_iff.mpr hle⟩

/-- Pulling back `WellQuasiOrdered Order.SmythLE` along an order embedding `e : α ↪o β`. -/
theorem _root_.OrderEmbedding.wellQuasiOrdered_smythLE {α β : Type*} [LE α] [LE β] (e : α ↪o β)
    (hβ : WellQuasiOrdered (SmythLE (α := β))) : WellQuasiOrdered (SmythLE (α := α)) := by
  refine hβ.onFun (fun X ↦ e '' X) fun X Y hXY y hy ↦ ?_
  obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := hXY (e y) ⟨y, hy, rfl⟩
  exact ⟨x, hx, e.map_rel_iff.mp hle⟩

/-- Positive witness: in `ℕ`, `{1}` Smyth-dominates `{2, 3}`. -/
theorem smythLE_singleton_nat : SmythLE ({1} : Set ℕ) {2, 3} := by
  intro y hy
  rcases hy with rfl | rfl
  · exact ⟨1, rfl, by decide⟩
  · exact ⟨1, rfl, by decide⟩

/-- Negative witness: in `ℕ`, `{2}` does not Smyth-dominate `{1}`. -/
theorem not_smythLE_singleton_nat : ¬ SmythLE ({2} : Set ℕ) {1} := by
  intro h
  obtain ⟨x, hx, hle⟩ := h 1 rfl
  rw [Set.mem_singleton_iff] at hx
  subst hx
  omega

end SmythDomination

section RadoPosetAndOmegaTwoWQO

/-- **Rado's poset**: the set `{(i, j) ∈ ℕ × ℕ | i < j}` equipped with the partial order
`(i₁, j₁) ≤ (i₂, j₂) ↔ (i₁ = i₂ ∧ j₁ ≤ j₂) ∨ j₁ < i₂`. -/
@[ext]
structure RadoPoset : Type where
  /-- First natural-number coordinate. -/
  fst : ℕ
  /-- Second natural-number coordinate, strictly exceeding `fst`. -/
  snd : ℕ
  /-- Defining strict inequality `fst < snd`. -/
  lt : fst < snd
  deriving DecidableEq

namespace RadoPoset

/-- `Order.RadoPoset` is nontrivial. -/
instance instNontrivial : Nontrivial RadoPoset :=
  ⟨⟨⟨0, 1, Nat.zero_lt_one⟩, ⟨0, 2, by decide⟩, by decide⟩⟩

/-- `Order.RadoPoset` is countable. -/
instance instCountable : Countable RadoPoset :=
  Function.Injective.countable (f := fun p : RadoPoset ↦ (p.fst, p.snd)) fun _ _ h ↦
    RadoPoset.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The Rado ordering relation `(a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ a.snd < b.fst`. -/
def le (a b : RadoPoset) : Prop :=
  (a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ a.snd < b.fst

/-- Definitional characterization of `Order.RadoPoset.le`. -/
theorem le_def (a b : RadoPoset) :
    le a b ↔ (a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ a.snd < b.fst :=
  Iff.rfl

/-- Canonical `PartialOrder` structure on `Order.RadoPoset`. -/
instance instPartialOrder : PartialOrder RadoPoset where
  le := le
  le_refl a := Or.inl ⟨rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases hab with ⟨hab₁, hab₂⟩ | hab <;> rcases hbc with ⟨hbc₁, hbc₂⟩ | hbc
    · exact Or.inl ⟨hab₁.trans hbc₁, hab₂.trans hbc₂⟩
    · exact Or.inr (lt_of_le_of_lt hab₂ hbc)
    · exact Or.inr (hbc₁ ▸ hab)
    · exact Or.inr (hab.trans (b.lt.trans hbc))
  le_antisymm a b hab hba := by
    have alt := a.lt
    have blt := b.lt
    rcases hab with ⟨hab₁, hab₂⟩ | hab <;> rcases hba with ⟨hba₁, hba₂⟩ | hba
    · exact RadoPoset.ext hab₁ (le_antisymm hab₂ hba₂)
    · omega
    · omega
    · omega

/-- Order comparison `a ≤ b` in `Order.RadoPoset`. -/
@[simp, grind =]
theorem le_iff {a b : RadoPoset} :
    a ≤ b ↔ (a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ a.snd < b.fst :=
  Iff.rfl

/-- Strict order comparison `a < b` in `Order.RadoPoset`. -/
theorem lt_iff {a b : RadoPoset} :
    a < b ↔ (a.fst = b.fst ∧ a.snd < b.snd) ∨ a.snd < b.fst := by
  rw [lt_iff_le_not_ge, le_iff, le_iff]
  have alt := a.lt
  have blt := b.lt
  omega

/-- Decidability of `≤` on `Order.RadoPoset`. -/
instance instDecidableLE : DecidableRel (· ≤ · : RadoPoset → RadoPoset → Prop) :=
  fun a b ↦ decidable_of_iff ((a.fst = b.fst ∧ a.snd ≤ b.snd) ∨ a.snd < b.fst) le_iff.symm

end RadoPoset

/-- Rado's poset `Order.RadoPoset` is well-quasi-ordered under `≤`. -/
theorem wellQuasiOrderedLE_radoPoset : WellQuasiOrderedLE RadoPoset := by
  refine ⟨fun f ↦ ?_⟩
  by_cases hgt : ∃ n : ℕ, 0 < n ∧ (f 0).snd < (f n).fst
  · obtain ⟨n, hn, hlt⟩ := hgt
    exact ⟨0, n, hn, RadoPoset.le_iff.mpr (Or.inr hlt)⟩
  · push Not at hgt
    let g : ℕ → Fin ((f 0).snd + 1) × ℕ := fun n ↦
      (⟨(f (n + 1)).fst, Nat.lt_succ_of_le (hgt (n + 1) (Nat.succ_pos n))⟩, (f (n + 1)).snd)
    obtain ⟨i, j, hij, hfst, hsnd⟩ := exists_lt_fst_eq_and_snd_le_of_finite g
    refine ⟨i + 1, j + 1, Nat.succ_lt_succ hij, RadoPoset.le_iff.mpr (Or.inl ⟨?_, hsnd⟩)⟩
    exact congrArg Fin.val hfst

/-- The `i`-th canonical ideal `{p : RadoPoset | p.fst = i ∨ p.snd < i}` in `Order.RadoPoset`. -/
def radoIdeal (i : ℕ) : Order.Ideal RadoPoset where
  carrier := {p : RadoPoset | p.fst = i ∨ p.snd < i}
  lower' q p hpq hq := by
    rcases hpq with ⟨h₁, h₂⟩ | hlt
    · rcases hq with hq₁ | hq₂
      · exact Or.inl (h₁.trans hq₁)
      · exact Or.inr (h₂.trans_lt hq₂)
    · rcases hq with hq₁ | hq₂
      · exact Or.inr (hq₁ ▸ hlt)
      · exact Or.inr (hlt.trans (q.lt.trans hq₂))
  nonempty' := ⟨⟨i, i + 1, Nat.lt_succ_self i⟩, Or.inl rfl⟩
  directed' p hp q hq := by
    let u : RadoPoset := ⟨i, max p.snd q.snd + (i + 1), by omega⟩
    refine ⟨u, Or.inl rfl, ?_, ?_⟩
    · rcases hp with hp₁ | hp₂
      · exact Or.inl ⟨hp₁, by dsimp only [u]; omega⟩
      · exact Or.inr hp₂
    · rcases hq with hq₁ | hq₂
      · exact Or.inl ⟨hq₁, by dsimp only [u]; omega⟩
      · exact Or.inr hq₂

/-- Definitional characterization of `Order.radoIdeal`. -/
theorem radoIdeal_def (i : ℕ) :
    (radoIdeal i : Set RadoPoset) = {p : RadoPoset | p.fst = i ∨ p.snd < i} :=
  rfl

/-- Membership characterization for `Order.radoIdeal i`. -/
@[simp, grind =]
theorem mem_radoIdeal_iff {i : ℕ} {p : RadoPoset} :
    p ∈ radoIdeal i ↔ p.fst = i ∨ p.snd < i :=
  Iff.rfl

/-- Two canonical ideals `Order.radoIdeal i` and `Order.radoIdeal j` satisfy
`radoIdeal i ≤ radoIdeal j` if and only if `i = j`. -/
theorem radoIdeal_le_radoIdeal_iff {i j : ℕ} : radoIdeal i ≤ radoIdeal j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hmem := mem_radoIdeal_iff.mp (h (mem_radoIdeal_iff.mpr (Or.inl (rfl :
      (⟨i, j + 1, by omega⟩ : RadoPoset).fst = i))))
    dsimp only at hmem
    omega
  · rfl
  · have hmem := mem_radoIdeal_iff.mp (h (mem_radoIdeal_iff.mpr (Or.inl (rfl :
      (⟨i, i + 1, Nat.lt_succ_self i⟩ : RadoPoset).fst = i))))
    dsimp only at hmem
    omega

/-- The family `Order.radoIdeal : ℕ → Order.Ideal RadoPoset` is injective. -/
theorem radoIdeal_injective : Function.Injective radoIdeal :=
  fun _ _ h ↦ radoIdeal_le_radoIdeal_iff.mp h.le

/-- The family `{Order.radoIdeal i | i : ℕ}` forms an infinite antichain in
`Order.Ideal RadoPoset`. -/
theorem isAntichain_radoIdeal : IsAntichain (· ≤ ·) (Set.range radoIdeal) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hle
  exact hne (congrArg radoIdeal (radoIdeal_le_radoIdeal_iff.mp hle))

/-- `Order.Ideal RadoPoset` is not well-quasi-ordered. -/
theorem not_wellQuasiOrderedLE_ideal_radoPoset :
    ¬ WellQuasiOrderedLE (Order.Ideal RadoPoset) := by
  intro hwqo
  obtain ⟨m, n, hmn, hle⟩ := @wellQuasiOrdered_le (Order.Ideal RadoPoset) _ hwqo radoIdeal
  exact hmn.ne (radoIdeal_le_radoIdeal_iff.mp hle)

/-- `LowerSet RadoPoset` is not well-quasi-ordered. -/
theorem not_wellQuasiOrderedLE_lowerSet_radoPoset :
    ¬ WellQuasiOrderedLE (LowerSet RadoPoset) := by
  intro hwqo
  obtain ⟨m, n, hmn, hle⟩ :=
    @wellQuasiOrdered_le (LowerSet RadoPoset) _ hwqo (fun i ↦ (radoIdeal i).toLowerSet)
  exact hmn.ne (radoIdeal_le_radoIdeal_iff.mp hle)

/-- `Order.SmythLE` is not well-quasi-ordered on `Set RadoPoset`. -/
theorem not_wellQuasiOrdered_smythLE_radoPoset :
    ¬ WellQuasiOrdered (SmythLE (α := RadoPoset)) := by
  intro hwqo
  obtain ⟨m, n, hmn, hle⟩ := hwqo (fun i ↦ ((radoIdeal i : Set RadoPoset))ᶜ)
  have hsub : radoIdeal m ≤ radoIdeal n := by
    intro p hp
    by_contra hp'
    obtain ⟨q, hq, hqp⟩ := hle p hp'
    exact hq ((radoIdeal m).lower hqp hp)
  exact hmn.ne (radoIdeal_le_radoIdeal_iff.mp hsub)

/-- A preordered type `P` is **$\omega^2$-well-quasi-ordered** (`Order.IsOmegaTwoWQO P`) if `P` is
well-quasi-ordered (`WellQuasiOrderedLE P`) and does not order-embed `Order.RadoPoset`. -/
def IsOmegaTwoWQO (P : Type*) [Preorder P] : Prop :=
  WellQuasiOrderedLE P ∧ IsEmpty (RadoPoset ↪o P)

/-- Definitional characterization of `Order.IsOmegaTwoWQO`. -/
theorem isOmegaTwoWQO_def (P : Type*) [Preorder P] :
    IsOmegaTwoWQO P ↔ WellQuasiOrderedLE P ∧ IsEmpty (RadoPoset ↪o P) :=
  Iff.rfl

/-- Characterization of `Order.IsOmegaTwoWQO P`. -/
@[simp, grind =]
theorem isOmegaTwoWQO_iff {P : Type*} [Preorder P] :
    IsOmegaTwoWQO P ↔ WellQuasiOrderedLE P ∧ IsEmpty (RadoPoset ↪o P) :=
  Iff.rfl

/-- Every `Order.IsOmegaTwoWQO` preorder is well-quasi-ordered. -/
theorem IsOmegaTwoWQO.wellQuasiOrderedLE {P : Type*} [Preorder P] (hP : IsOmegaTwoWQO P) :
    WellQuasiOrderedLE P :=
  hP.1

/-- Every `Order.IsOmegaTwoWQO` preorder admits no order embedding from `Order.RadoPoset`. -/
theorem IsOmegaTwoWQO.isEmpty_radoPoset_embedding {P : Type*} [Preorder P]
    (hP : IsOmegaTwoWQO P) : IsEmpty (RadoPoset ↪o P) :=
  hP.2

/-- Pulling back `Order.IsOmegaTwoWQO` along an order embedding `e : P ↪o Q`. -/
theorem _root_.OrderEmbedding.isOmegaTwoWQO {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ↪o Q) (hQ : IsOmegaTwoWQO Q) : IsOmegaTwoWQO P :=
  ⟨@OrderEmbedding.wellQuasiOrderedLE P Q _ _ hQ.1 e, ⟨fun f ↦ hQ.2.false (f.trans e)⟩⟩

/-- `Order.IsOmegaTwoWQO` is invariant under order isomorphism. -/
theorem _root_.OrderIso.isOmegaTwoWQO_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) : IsOmegaTwoWQO P ↔ IsOmegaTwoWQO Q :=
  ⟨fun hP ↦ e.symm.toOrderEmbedding.isOmegaTwoWQO hP, fun hQ ↦ e.toOrderEmbedding.isOmegaTwoWQO hQ⟩

/-- Every well-ordered linear order satisfies `Order.IsOmegaTwoWQO`. -/
theorem isOmegaTwoWQO_of_linearOrder {P : Type*} [LinearOrder P] [WellQuasiOrderedLE P] :
    IsOmegaTwoWQO P := by
  refine ⟨inferInstance, ⟨fun e ↦ ?_⟩⟩
  let p : RadoPoset := ⟨0, 1, by decide⟩
  let q : RadoPoset := ⟨1, 2, by decide⟩
  rcases le_total (e p) (e q) with h | h
  · have hpq : p ≤ q := e.map_rel_iff.mp h
    simp only [RadoPoset.le_iff, p, q] at hpq
    omega
  · have hqp : q ≤ p := e.map_rel_iff.mp h
    simp only [RadoPoset.le_iff, p, q] at hqp
    omega

/-- Positive witness: `ℕ` satisfies `Order.IsOmegaTwoWQO ℕ`. -/
theorem isOmegaTwoWQO_nat : IsOmegaTwoWQO ℕ :=
  isOmegaTwoWQO_of_linearOrder

/-- Negative witness: `Order.RadoPoset` is well-quasi-ordered yet fails `Order.IsOmegaTwoWQO`. -/
theorem not_isOmegaTwoWQO_radoPoset : ¬ IsOmegaTwoWQO RadoPoset :=
  fun h ↦ h.2.false (RelEmbedding.refl (· ≤ ·))

end RadoPosetAndOmegaTwoWQO

section FiniteIdealDecompositionAndJancar

/-- In any preorder `P` whose `LowerSet P` satisfies `WellFoundedLT`, every lower set `D` is a
finite union of upward-directed order ideals `Order.Ideal P`. -/
theorem exists_finset_ideal_eq_lowerSet_of_wellFoundedLT {P : Type*} [Preorder P]
    [WellFoundedLT (LowerSet P)] (D : LowerSet P) :
    ∃ S : Finset (Order.Ideal P), (D : Set P) = ⋃ I ∈ S, (I : Set P) := by
  classical
  refine (wellFounded_lt (α := LowerSet P)).induction
    (C := fun D ↦ ∃ S : Finset (Order.Ideal P), (D : Set P) = ⋃ I ∈ S, (I : Set P))
    D fun D ih ↦ ?_
  by_cases hne : (D : Set P).Nonempty
  · by_cases hdir : DirectedOn (· ≤ ·) (D : Set P)
    · refine ⟨{⟨D, hne, hdir⟩}, ?_⟩
      simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
      rfl
    · simp only [DirectedOn, not_forall, not_exists, not_and] at hdir
      rcases hdir with ⟨x, hx, y, hy, hno⟩
      let D₁ : LowerSet P :=
        ⟨{z ∈ (D : Set P) | ¬ x ≤ z}, fun a b hab ⟨hbD, hxb⟩ ↦
          ⟨D.lower hab hbD, fun hxa ↦ hxb (hxa.trans hab)⟩⟩
      let D₂ : LowerSet P :=
        ⟨{z ∈ (D : Set P) | ¬ y ≤ z}, fun a b hab ⟨hbD, hyb⟩ ↦
          ⟨D.lower hab hbD, fun hya ↦ hyb (hya.trans hab)⟩⟩
      have hD₁ : D₁ < D := lt_of_le_of_ne (fun _ hz ↦ hz.1) fun heq ↦ by
        have hxD₁ : x ∈ D₁ := heq.symm ▸ hx
        exact hxD₁.2 le_rfl
      have hD₂ : D₂ < D := lt_of_le_of_ne (fun _ hz ↦ hz.1) fun heq ↦ by
        have hyD₂ : y ∈ D₂ := heq.symm ▸ hy
        exact hyD₂.2 le_rfl
      obtain ⟨S₁, hS₁⟩ := ih D₁ hD₁
      obtain ⟨S₂, hS₂⟩ := ih D₂ hD₂
      refine ⟨S₁ ∪ S₂, ?_⟩
      have hsup : (D : Set P) = (D₁ : Set P) ∪ (D₂ : Set P) := by
        ext z
        simp only [Set.mem_union, SetLike.mem_coe, D₁, D₂, LowerSet.coe_mk, Set.mem_ofPred_eq]
        constructor
        · intro hz
          by_cases hxz : x ≤ z
          · exact Or.inr ⟨hz, fun hyz ↦ hno z hz hxz hyz⟩
          · exact Or.inl ⟨hz, hxz⟩
        · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      rw [hsup, hS₁, hS₂]
      ext z
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_union, exists_prop]
      exact ⟨fun h ↦ h.elim (fun ⟨i, hi, hz⟩ ↦ ⟨i, Or.inl hi, hz⟩)
          (fun ⟨i, hi, hz⟩ ↦ ⟨i, Or.inr hi, hz⟩),
        fun ⟨i, hi, hz⟩ ↦ hi.elim (fun hi₁ ↦ Or.inl ⟨i, hi₁, hz⟩)
          (fun hi₂ ↦ Or.inr ⟨i, hi₂, hz⟩)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨∅, by simp [hne]⟩

/-- In any well-quasi-ordered preorder `P`, every lower set `D : LowerSet P` is a finite union of
upward-directed order ideals `Order.Ideal P`. -/
theorem exists_finset_ideal_eq_lowerSet {P : Type*} [Preorder P] [WellQuasiOrderedLE P]
    (D : LowerSet P) :
    ∃ S : Finset (Order.Ideal P), (D : Set P) = ⋃ I ∈ S, (I : Set P) :=
  have : WellFoundedLT (LowerSet P) := wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet.mp ‹_›
  exists_finset_ideal_eq_lowerSet_of_wellFoundedLT D

/-- If `Order.Ideal P` is well-quasi-ordered under inclusion, then `P` is well-quasi-ordered. -/
theorem wellQuasiOrderedLE_of_wellQuasiOrderedLE_ideal {P : Type*} [Preorder P]
    (hI : WellQuasiOrderedLE (Order.Ideal P)) : WellQuasiOrderedLE P :=
  ⟨(@wellQuasiOrdered_le (Order.Ideal P) _ hI).onFun Order.Ideal.principal
    fun _ _ h ↦ Order.Ideal.principal_le_iff.mp h⟩

private lemma exists_mem_right_of_sublistForall₂ {α : Type*} {r : α → α → Prop} {u v : List α}
    (h : List.SublistForall₂ r u v) {a : α} (ha : a ∈ u) : ∃ b ∈ v, r a b :=
  (dominatedSubword_iff_sublistForall₂.mpr h).exists_mem_right ha

/-- In any preorder `P`, `Order.Ideal P` is well-quasi-ordered if and only if `LowerSet P` is
well-quasi-ordered. -/
theorem wellQuasiOrderedLE_ideal_iff_wellQuasiOrderedLE_lowerSet {P : Type*} [Preorder P] :
    WellQuasiOrderedLE (Order.Ideal P) ↔ WellQuasiOrderedLE (LowerSet P) := by
  classical
  constructor
  · intro hI
    have : WellQuasiOrderedLE P := wellQuasiOrderedLE_of_wellQuasiOrderedLE_ideal hI
    refine ⟨fun f ↦ ?_⟩
    choose S hS using fun n ↦ exists_finset_ideal_eq_lowerSet (f n)
    have hsub := (@wellQuasiOrdered_le (Order.Ideal P) _ hI).sublistForall₂
    obtain ⟨m, n, hmn, hrel⟩ := hsub (fun k ↦ (S k).toList)
    refine ⟨m, n, hmn, fun x hx ↦ ?_⟩
    have hx' : x ∈ ⋃ I ∈ S m, (I : Set P) := (hS m) ▸ hx
    obtain ⟨I, hIm, hxI⟩ := Set.mem_iUnion₂.mp hx'
    obtain ⟨J, hJn, hIJ⟩ := exists_mem_right_of_sublistForall₂ hrel ((Finset.mem_toList).mpr hIm)
    rw [Finset.mem_toList] at hJn
    change x ∈ (f n : Set P)
    rw [hS n]
    exact Set.mem_iUnion₂.mpr ⟨J, hJn, hIJ hxI⟩
  · intro hL
    let e : Order.Ideal P ↪o LowerSet P :=
      { toFun := Order.Ideal.toLowerSet
        inj' := Order.Ideal.toLowerSet_injective
        map_rel_iff' := Iff.rfl }
    exact @OrderEmbedding.wellQuasiOrderedLE (Order.Ideal P) (LowerSet P) _ _ hL e

/-- In any preorder `P`, `Order.SmythLE` is well-quasi-ordered on `Set P` if and only if
`LowerSet P` is well-quasi-ordered under inclusion. -/
theorem wellQuasiOrdered_smythLE_iff_wellQuasiOrderedLE_lowerSet {P : Type*} [Preorder P] :
    WellQuasiOrdered (SmythLE (α := P)) ↔ WellQuasiOrderedLE (LowerSet P) := by
  constructor
  · intro hS
    refine ⟨fun f ↦ ?_⟩
    obtain ⟨m, n, hmn, hle⟩ := hS (fun k ↦ (f k : Set P)ᶜ)
    exact ⟨m, n, hmn, smythLE_compl_lowerSet_iff.mp hle⟩
  · intro hL f
    obtain ⟨m, n, hmn, hle⟩ := @wellQuasiOrdered_le (LowerSet P) _ hL
      fun k ↦ (upperClosure (f k)).compl
    exact ⟨m, n, hmn, smythLE_iff_upperClosure_compl_le.mpr hle⟩

/-- **Infinite Ramsey's Theorem for finite tuples**: for every finite color type `C` and every
coloring `c : (Fin k → ℕ) → C` of `k`-tuples, there exist a monochromatic color `color : C` and a
strictly monotone map `g : ℕ → ℕ` such that `c (g ∘ v) = color` for every strictly monotone
`v : Fin k → ℕ`. -/
theorem exists_strictMono_ramsey_fin {C : Type*} [Finite C] :
    ∀ (k : ℕ) (c : (Fin k → ℕ) → C),
      ∃ (color : C) (g : ℕ → ℕ), StrictMono g ∧
        ∀ v : Fin k → ℕ, StrictMono v → c (g ∘ v) = color
  | 0, c =>
    ⟨c Fin.elim0, id, strictMono_id, fun v _ ↦ by
      have hv : v = Fin.elim0 := Subsingleton.elim _ _
      simp [hv]⟩
  | k + 1, c => by
    classical
    let State : Type := {f : ℕ → ℕ // StrictMono f}
    let stepAux (f : State) :
        {p : C × (ℕ → ℕ) //
          StrictMono p.2 ∧
            ∀ v : Fin k → ℕ, StrictMono v →
              c (Fin.cons (f.1 0) ((fun j ↦ f.1 (j + 1)) ∘ p.2 ∘ v)) = p.1} := by
      have h := exists_strictMono_ramsey_fin k
        (fun v ↦ c (Fin.cons (f.1 0) ((fun j ↦ f.1 (j + 1)) ∘ v)))
      exact ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec⟩
    let nextState (f : State) : State :=
      ⟨(fun j ↦ f.1 (j + 1)) ∘ (stepAux f).1.2,
        fun i j hij ↦ f.2 (Nat.succ_lt_succ ((stepAux f).2.1 hij))⟩
    let S : ℕ → State := Nat.rec ⟨id, strictMono_id⟩ (fun _ f ↦ nextState f)
    let φ (m : ℕ) (j : ℕ) : ℕ := (stepAux (S m)).1.2 j + 1
    have hφ_mono (m : ℕ) : StrictMono (φ m) :=
      fun _ _ hij ↦ Nat.succ_lt_succ ((stepAux (S m)).2.1 hij)
    have hφ_pos (m j : ℕ) : 0 < φ m j := Nat.succ_pos _
    have hS_step (m : ℕ) : (S (m + 1)).1 = (S m).1 ∘ φ m := rfl
    let F : ℕ → ℕ → ℕ → ℕ := fun m d ↦ Nat.rec id (fun k acc ↦ acc ∘ φ (m + k)) d
    have hF_comp (m d : ℕ) : (S (m + d)).1 = (S m).1 ∘ F m d := by
      induction d with
      | zero => rfl
      | succ d ih =>
        ext j
        calc (S (m + (d + 1))).1 j
            = (S (m + d)).1 (φ (m + d) j) := congrFun (hS_step (m + d)) j
          _ = (S m).1 (F m d (φ (m + d) j)) := congrFun ih _
          _ = (S m).1 (F m (d + 1) j) := rfl
    have hF_mono (m d : ℕ) : StrictMono (F m d) := by
      induction d with
      | zero => exact strictMono_id
      | succ d ih => exact ih.comp (hφ_mono (m + d))
    have hF_pos (m d : ℕ) (hd : 0 < d) (j : ℕ) : 0 < F m d j := by
      cases d with
      | zero => exact absurd hd (lt_irrefl 0)
      | succ d =>
        change 0 < F m d (φ (m + d) j)
        exact lt_of_le_of_lt (Nat.zero_le (F m d 0)) ((hF_mono m d) (hφ_pos (m + d) j))
    have hF_add (m d₁ d₂ : ℕ) : F m (d₁ + d₂) = F m d₁ ∘ F (m + d₁) d₂ := by
      induction d₂ with
      | zero => rfl
      | succ d₂ ih =>
        ext j
        change F m (d₁ + d₂) (φ (m + (d₁ + d₂)) j) =
          F m d₁ (F (m + d₁) d₂ (φ (m + d₁ + d₂) j))
        rw [ih, add_assoc]
        rfl
    let a (m : ℕ) : ℕ := (S m).1 0
    let col (m : ℕ) : C := (stepAux (S m)).1.1
    have ha_mono : StrictMono a := by
      intro m n hmn
      have hcomp := congrFun (hF_comp m (n - m)) 0
      rw [Nat.add_sub_of_le hmn.le] at hcomp
      change (S m).1 0 < (S n).1 0
      rw [hcomp]
      exact (S m).2 (hF_pos m (n - m) (Nat.sub_pos_of_lt hmn) 0)
    have hcolor_a : ∀ v : Fin (k + 1) → ℕ, StrictMono v → c (a ∘ v) = col (v 0) := by
      intro v hv
      let m := v 0
      let w : Fin k → ℕ := fun i ↦ F (m + 1) (v i.succ - (m + 1)) 0
      have hw_mono : StrictMono w := by
        intro i j hij
        have hlt : v i.succ < v j.succ := hv (Fin.succ_lt_succ_iff.mpr hij)
        have hmi : m + 1 ≤ v i.succ := hv (Fin.succ_pos i)
        let d₁ := v i.succ - (m + 1)
        let d₂ := v j.succ - v i.succ
        have hd₂_pos : 0 < d₂ := Nat.sub_pos_of_lt hlt
        have hd_sum : d₁ + d₂ = v j.succ - (m + 1) := by omega
        have hadd := congrFun (hF_add (m + 1) d₁ d₂) 0
        rw [hd_sum, Nat.add_sub_of_le hmi] at hadd
        change F (m + 1) d₁ 0 < F (m + 1) (v j.succ - (m + 1)) 0
        rw [hadd]
        exact (hF_mono (m + 1) d₁) (hF_pos (v i.succ) d₂ hd₂_pos 0)
      have hcons : a ∘ v = Fin.cons ((S m).1 0) ((fun j ↦ (S m).1 (j + 1)) ∘
          (stepAux (S m)).1.2 ∘ w) := by
        ext i
        refine Fin.cases rfl (fun i' ↦ ?_) i
        have hmi : m + 1 ≤ v i'.succ := hv (Fin.succ_pos i')
        have hcomp := congrFun (hF_comp (m + 1) (v i'.succ - (m + 1))) 0
        rw [Nat.add_sub_of_le hmi] at hcomp
        change (S (v i'.succ)).1 0 = (S (m + 1)).1 (w i')
        exact hcomp
      rw [hcons]
      exact (stepAux (S m)).2.2 w hw_mono
    obtain ⟨color, hinf⟩ := Finite.exists_infinite_fiber col
    have : Infinite {m : ℕ | col m = color} := hinf
    let emb : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet {m : ℕ | col m = color}
    refine ⟨color, a ∘ emb, ha_mono.comp emb.strictMono, fun v hv ↦ ?_⟩
    have hv' : StrictMono (emb ∘ v) := emb.strictMono.comp hv
    change c (a ∘ (emb ∘ v)) = color
    rw [hcolor_a (emb ∘ v) hv']
    have hmem : emb (v 0) ∈ {m : ℕ | col m = color} := by
      rw [← Nat.orderEmbeddingOfSet_range {m : ℕ | col m = color}]
      exact Set.mem_range_self (v 0)
    exact hmem

private def mk4 (x₀ x₁ x₂ x₃ : ℕ) : Fin 4 → ℕ :=
  fun i ↦ if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else if i.1 = 2 then x₂ else x₃

private lemma strictMono_mk4 {x₀ x₁ x₂ x₃ : ℕ} (h01 : x₀ < x₁) (h12 : x₁ < x₂)
    (h23 : x₂ < x₃) : StrictMono (mk4 x₀ x₁ x₂ x₃) := by
  intro i j hij
  have hij' : i.1 < j.1 := hij
  have hi4 : i.1 < 4 := i.2
  have hj4 : j.1 < 4 := j.2
  dsimp only [mk4]
  split_ifs <;> omega

private def jancarColor {P : Type*} [LE P] [DecidableRel (· ≤ · : P → P → Prop)]
    (a : ℕ → ℕ → P) (v : Fin 4 → ℕ) (idx : Fin 11) : Bool :=
  match idx.1 with
  | 0 => decide (a (v 0) (v 1) ≤ a (v 0) (v 2))
  | 1 => decide (a (v 0) (v 2) ≤ a (v 0) (v 1))
  | 2 => decide (a (v 0) (v 1) ≤ a (v 2) (v 3))
  | 3 => decide (a (v 2) (v 3) ≤ a (v 0) (v 1))
  | 4 => decide (a (v 1) (v 2) ≤ a (v 0) (v 1))
  | 5 => decide (a (v 0) (v 2) ≤ a (v 1) (v 3))
  | 6 => decide (a (v 1) (v 3) ≤ a (v 0) (v 2))
  | 7 => decide (a (v 0) (v 2) ≤ a (v 1) (v 2))
  | 8 => decide (a (v 1) (v 2) ≤ a (v 0) (v 2))
  | 9 => decide (a (v 0) (v 3) ≤ a (v 1) (v 2))
  | _ => decide (a (v 1) (v 2) ≤ a (v 0) (v 3))

private lemma exists_radoPoset_embedding_of_isBadSeq_smythLE {P : Type*} [Preorder P]
    [WellQuasiOrderedLE P] {A : ℕ → Set P} (hA_bad : IsBadSeq SmythLE A) :
    Nonempty (RadoPoset ↪o P) := by
  classical
  have hpick : ∀ m n : ℕ, m < n → ∃ y ∈ A n, ∀ x ∈ A m, ¬ x ≤ y := fun m n hmn ↦ by
    have hnot := hA_bad hmn
    simp only [smythLE_iff, not_forall, not_exists, not_and] at hnot
    obtain ⟨y, hy, hno⟩ := hnot
    exact ⟨y, hy, hno⟩
  let a (m n : ℕ) : P :=
    if h : m < n then (hpick m n h).choose else (hpick 0 1 Nat.zero_lt_one).choose
  have ha_mem {m n : ℕ} (hmn : m < n) : a m n ∈ A n := by
    simpa only [a, dite_eq_left hmn] using (hpick m n hmn).choose_spec.1
  have ha_avoid {m n : ℕ} (hmn : m < n) {x : P} (hx : x ∈ A m) : ¬ x ≤ a m n := by
    simpa only [a, dite_eq_left hmn] using (hpick m n hmn).choose_spec.2 x hx
  have ha_not_le {i j k : ℕ} (hij : i < j) (hjk : j < k) : ¬ a i j ≤ a j k :=
    ha_avoid hjk (ha_mem hij)
  obtain ⟨color, g, hg_mono, hg_color⟩ := exists_strictMono_ramsey_fin 4 (jancarColor a)
  have hcoord (idx : Fin 11) {x₀ x₁ x₂ x₃ : ℕ} (h01 : x₀ < x₁) (h12 : x₁ < x₂)
      (h23 : x₂ < x₃) :
      jancarColor a (g ∘ mk4 x₀ x₁ x₂ x₃) idx = color idx :=
    congrFun (hg_color (mk4 x₀ x₁ x₂ x₃) (strictMono_mk4 h01 h12 h23)) idx
  have hc0 : color 0 = true := by
    obtain ⟨i, j, hij, hle⟩ := @wellQuasiOrdered_le P _ ‹_› (fun n ↦ a (g 0) (g (n + 1)))
    exact (hcoord 0 (Nat.succ_pos i) (Nat.succ_lt_succ hij) (Nat.lt_succ_self (j + 1))).symm.trans
      (decide_eq_true hle)
  have hc2 : color 2 = true := by
    obtain ⟨i, j, hij, hle⟩ :=
      @wellQuasiOrdered_le P _ ‹_› (fun n ↦ a (g (2 * n)) (g (2 * n + 1)))
    exact (hcoord 2 (Nat.lt_succ_self (2 * i)) (by omega)
      (Nat.lt_succ_self (2 * j))).symm.trans (decide_eq_true hle)
  have hR0 {x₀ x₁ x₂ : ℕ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) :
      a (g x₀) (g x₁) ≤ a (g x₀) (g x₂) :=
    of_decide_eq_true ((hcoord 0 h01 h12 (Nat.lt_succ_self x₂)).trans hc0)
  have hR2 {x₀ x₁ x₂ x₃ : ℕ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
      a (g x₀) (g x₁) ≤ a (g x₂) (g x₃) :=
    of_decide_eq_true ((hcoord 2 h01 h12 h23).trans hc2)
  have hfalse (idx : Fin 11) (hcontra : color idx = true → False) : color idx = false := by
    cases hval : color idx
    · rfl
    · exact False.elim (hcontra hval)
  have hle_of {idx : Fin 11} {x₀ x₁ x₂ x₃ : ℕ} (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃)
      (h : color idx = true) :
      jancarColor a (g ∘ mk4 x₀ x₁ x₂ x₃) idx = true := (hcoord idx h01 h12 h23).trans h
  have hc1 : color 1 = false := hfalse 1 fun h1 ↦
    ha_not_le (hg_mono (by omega : 0 < 2)) (hg_mono (by omega : 2 < 3))
      ((of_decide_eq_true (hle_of (by decide : 0 < 1) (by decide : 1 < 2)
        (by decide : 2 < 3) h1)).trans
        (hR2 (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3)))
  have hc3 : color 3 = false := hfalse 3 fun h3 ↦
    ha_not_le (hg_mono (by omega : 0 < 1)) (hg_mono (by omega : 1 < 2))
      ((hR2 (by decide : 0 < 1) (by decide : 1 < 3) (by decide : 3 < 4)).trans
        (of_decide_eq_true (hle_of (by decide : 1 < 2) (by decide : 2 < 3)
          (by decide : 3 < 4) h3)))
  have hc4 : color 4 = false := hfalse 4 fun h4 ↦
    ha_not_le (hg_mono (by omega : 0 < 1)) (hg_mono (by omega : 1 < 2))
      ((hR2 (by decide : 0 < 1) (by decide : 1 < 3) (by decide : 3 < 4)).trans
        ((of_decide_eq_true (hle_of (by decide : 2 < 3) (by decide : 3 < 4)
          (by decide : 4 < 5) h4)).trans
          (of_decide_eq_true (hle_of (by decide : 1 < 2) (by decide : 2 < 3)
            (by decide : 3 < 4) h4))))
  have hc5 : color 5 = false := hfalse 5 fun h5 ↦
    ha_not_le (hg_mono (by omega : 0 < 1)) (hg_mono (by omega : 1 < 3))
      ((hR0 (by decide : 0 < 1) (by decide : 1 < 2)).trans
        (of_decide_eq_true (hle_of (by decide : 0 < 1) (by decide : 1 < 2)
          (by decide : 2 < 3) h5)))
  have hc6 : color 6 = false := hfalse 6 fun h6 ↦
    ha_not_le (hg_mono (by omega : 0 < 1)) (hg_mono (by omega : 1 < 3))
      ((hR2 (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 4)).trans
        (of_decide_eq_true (hle_of (by decide : 1 < 2) (by decide : 2 < 3)
          (by decide : 3 < 4) h6)))
  have hc7 : color 7 = false := hfalse 7 fun h7 ↦
    ha_not_le (hg_mono (by omega : 0 < 1)) (hg_mono (by omega : 1 < 2))
      ((hR0 (by decide : 0 < 1) (by decide : 1 < 2)).trans
        (of_decide_eq_true (hle_of (by decide : 0 < 1) (by decide : 1 < 2)
          (by decide : 2 < 3) h7)))
  have hc8 : color 8 = false := hfalse 8 fun h8 ↦
    ha_not_le (hg_mono (by omega : 0 < 1)) (hg_mono (by omega : 1 < 3))
      ((hR2 (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3)).trans
        (of_decide_eq_true (hle_of (by decide : 1 < 2) (by decide : 2 < 3)
          (by decide : 3 < 4) h8)))
  have hc9 : color 9 = false := hfalse 9 fun h9 ↦
    ha_not_le (hg_mono (by omega : 0 < 1)) (hg_mono (by omega : 1 < 2))
      ((hR0 (by decide : 0 < 1) (by decide : 1 < 3)).trans
        (of_decide_eq_true (hle_of (by decide : 0 < 1) (by decide : 1 < 2)
          (by decide : 2 < 3) h9)))
  have hc10 : color 10 = false := hfalse 10 fun h10 ↦
    ha_not_le (hg_mono (by omega : 0 < 1)) (hg_mono (by omega : 1 < 4))
      ((hR2 (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3)).trans
        (of_decide_eq_true (hle_of (by decide : 1 < 2) (by decide : 2 < 3)
          (by decide : 3 < 4) h10)))
  have hmap_iff : ∀ p q : RadoPoset,
      a (g p.fst) (g p.snd) ≤ a (g q.fst) (g q.snd) ↔ p ≤ q := by
    rintro ⟨i, j, hij⟩ ⟨k, l, hkl⟩
    rw [RadoPoset.le_iff]
    dsimp only
    constructor
    · intro hle
      by_contra hnot
      rcases lt_trichotomy i k with hik | rfl | hki
      · have hkj : k ≤ j := by omega
        rcases hkj.eq_or_lt with rfl | hkj_lt
        · exact ha_not_le (hg_mono hij) (hg_mono hkl) hle
        · rcases lt_trichotomy j l with hjl | rfl | hlj
          · exact (of_decide_eq_false ((hcoord 5 hik hkj_lt hjl).trans hc5)) hle
          · exact (of_decide_eq_false ((hcoord 7 hik hkj_lt (Nat.lt_succ_self j)).trans hc7)) hle
          · exact (of_decide_eq_false ((hcoord 9 hik hkl hlj).trans hc9)) hle
      · have hlj : l < j := by omega
        exact (of_decide_eq_false ((hcoord 1 hkl hlj (Nat.lt_succ_self j)).trans hc1)) hle
      · rcases lt_trichotomy l i with hli | rfl | hil
        · exact (of_decide_eq_false ((hcoord 3 hkl hli hij).trans hc3)) hle
        · exact (of_decide_eq_false ((hcoord 4 hkl hij (Nat.lt_succ_self j)).trans hc4)) hle
        · rcases lt_trichotomy l j with hlj | rfl | hjl
          · exact (of_decide_eq_false ((hcoord 6 hki hil hlj).trans hc6)) hle
          · exact (of_decide_eq_false ((hcoord 8 hki hil (Nat.lt_succ_self l)).trans hc8)) hle
          · exact (of_decide_eq_false ((hcoord 10 hki hij hjl).trans hc10)) hle
    · rintro (⟨rfl, hjl⟩ | hjk)
      · rcases hjl.eq_or_lt with rfl | hjl_lt
        · exact le_rfl
        · exact hR0 hij hjl_lt
      · exact hR2 hij hjk hkl
  exact
    ⟨{ toFun := fun p ↦ a (g p.fst) (g p.snd)
       inj' := fun p q h ↦ le_antisymm ((hmap_iff p q).mp h.le) ((hmap_iff q p).mp h.ge)
       map_rel_iff' := fun {p q} ↦ hmap_iff p q }⟩

/-- **Jančar's Theorem (Smyth form)**: for any preorder `P`, `Order.SmythLE` is well-quasi-ordered
on `Set P` if and only if `Order.IsOmegaTwoWQO P`. -/
theorem wellQuasiOrdered_smythLE_iff_isOmegaTwoWQO {P : Type*} [Preorder P] :
    WellQuasiOrdered (SmythLE (α := P)) ↔ IsOmegaTwoWQO P := by
  constructor
  · intro hSmyth
    refine ⟨⟨fun f ↦ ?_⟩, ⟨fun e ↦ ?_⟩⟩
    · obtain ⟨m, n, hmn, hle⟩ := hSmyth (fun k ↦ {f k})
      exact ⟨m, n, hmn, smythLE_singleton_singleton_iff.mp hle⟩
    · exact not_wellQuasiOrdered_smythLE_radoPoset (e.wellQuasiOrdered_smythLE hSmyth)
  · rintro ⟨hWQO, hNoRado⟩
    by_contra hbad
    rw [wellQuasiOrdered_iff_not_exists_isBadSeq] at hbad
    push Not at hbad
    obtain ⟨A, hA_bad⟩ := hbad
    exact (exists_radoPoset_embedding_of_isBadSeq_smythLE hA_bad).elim hNoRado.false

/-- **Jančar's Theorem (lower-set form)**: for any preorder `P`, `LowerSet P` is well-quasi-ordered
if and only if `Order.IsOmegaTwoWQO P`. -/
theorem wellQuasiOrderedLE_lowerSet_iff_isOmegaTwoWQO {P : Type*} [Preorder P] :
    WellQuasiOrderedLE (LowerSet P) ↔ IsOmegaTwoWQO P :=
  wellQuasiOrdered_smythLE_iff_wellQuasiOrderedLE_lowerSet.symm.trans
    wellQuasiOrdered_smythLE_iff_isOmegaTwoWQO

/-- **Jančar's Theorem (order-ideal form)**: for any preorder `P`, `Order.Ideal P` is
well-quasi-ordered if and only if `Order.IsOmegaTwoWQO P`. -/
theorem wellQuasiOrderedLE_ideal_iff_isOmegaTwoWQO {P : Type*} [Preorder P] :
    WellQuasiOrderedLE (Order.Ideal P) ↔ IsOmegaTwoWQO P :=
  wellQuasiOrderedLE_ideal_iff_wellQuasiOrderedLE_lowerSet.trans
    wellQuasiOrderedLE_lowerSet_iff_isOmegaTwoWQO

/-- **Jančar's Four-Way Equivalence**: for any preordered set `P`, the following are equivalent:
1. `Order.IsOmegaTwoWQO P` (`WellQuasiOrderedLE P` and `IsEmpty (RadoPoset ↪o P)`),
2. `WellQuasiOrdered (Order.SmythLE (α := P))`,
3. `WellQuasiOrderedLE (LowerSet P)`,
4. `WellQuasiOrderedLE (Order.Ideal P)`. -/
theorem tfae_isOmegaTwoWQO (P : Type*) [Preorder P] :
    List.TFAE
      [IsOmegaTwoWQO P,
       WellQuasiOrdered (SmythLE (α := P)),
       WellQuasiOrderedLE (LowerSet P),
       WellQuasiOrderedLE (Order.Ideal P)] := by
  tfae_have 2 ↔ 1 := wellQuasiOrdered_smythLE_iff_isOmegaTwoWQO
  tfae_have 2 ↔ 3 := wellQuasiOrdered_smythLE_iff_wellQuasiOrderedLE_lowerSet
  tfae_have 4 ↔ 3 := wellQuasiOrderedLE_ideal_iff_wellQuasiOrderedLE_lowerSet
  tfae_finish

/-- Positive benchmark: `Order.SmythLE` is well-quasi-ordered on `Set ℕ`. -/
theorem wellQuasiOrdered_smythLE_nat : WellQuasiOrdered (SmythLE (α := ℕ)) :=
  wellQuasiOrdered_smythLE_iff_isOmegaTwoWQO.mpr isOmegaTwoWQO_nat

/-- Positive benchmark: `LowerSet ℕ` is well-quasi-ordered. -/
theorem wellQuasiOrderedLE_lowerSet_nat : WellQuasiOrderedLE (LowerSet ℕ) :=
  wellQuasiOrderedLE_lowerSet_iff_isOmegaTwoWQO.mpr isOmegaTwoWQO_nat

/-- Positive benchmark: `Order.Ideal ℕ` is well-quasi-ordered. -/
theorem wellQuasiOrderedLE_ideal_nat : WellQuasiOrderedLE (Order.Ideal ℕ) :=
  wellQuasiOrderedLE_ideal_iff_isOmegaTwoWQO.mpr isOmegaTwoWQO_nat

end FiniteIdealDecompositionAndJancar

end Order
