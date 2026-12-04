module

public import PaperLib.Combinatorics.CentralSet.StoneCech
public import PaperLib.Order.Filter.SelectiveUltrafilter

import Mathlib.Data.PNat.Basic

/-!
# Schur Ultrafilters, Infinitary Schur Ultrafilters, and Cardinal Obstructions

This module develops the paper-independent Stone--Čech and ultrafilter theory of Schur ultrafilters
(due to Protasov and Bardyla--Zlatoš):

1. Schur ultrafilters (`Ultrafilter.IsSchur`, `Ultrafilter.IsAddSchur`) and infinitary Schur
   ultrafilters (`Ultrafilter.IsInfinitarySchur`, `Ultrafilter.IsAddInfinitarySchur`) on arbitrary
   multiplicative and additive structures `S : Type*`, together with the hierarchy
   free idempotent -> infinitary Schur -> Schur.
2. Subspaces of free Schur ultrafilters (`Ultrafilter.freeSchurUltrafilters`), free infinitary
   Schur ultrafilters (`Ultrafilter.freeInfinitarySchurUltrafilters`), and free non-infinitary
   Schur ultrafilters (`Ultrafilter.freeFinSchurUltrafilters`), plus additive counterparts.
3. Cardinal and topological obstructions: free idempotent ultrafilters on countable groups are not
   weak P-points (`Ultrafilter.IsWeakPPoint`); free Schur ultrafilters on commutative groups admit
   arbitrarily many witnesses in every member
   (`Ultrafilter.IsAddSchur.exists_finset_add_mem_card_eq`);
   free infinitary Schur ultrafilters on countable groups do not have countable pseudo-intersections
   and are not P-points (`Ultrafilter.IsPPointOn`); and Schur ultrafilters on countable commutative
   groups are not selective (`Ultrafilter.IsSelectiveOn`).
4. Concrete separation and non-vacuity witnesses on `ℤ`.

## Main declarations

- `Ultrafilter.IsSchur`, `Ultrafilter.IsAddSchur`, `Ultrafilter.IsInfinitarySchur`,
  `Ultrafilter.IsAddInfinitarySchur`, `Ultrafilter.IsInfinitarySchur.isSchur`,
  `Ultrafilter.isInfinitarySchur_of_mul_self`, `Ultrafilter.isInfinitarySchur_of_isIdempotentElem`.
- `Ultrafilter.freeSchurUltrafilters`, `Ultrafilter.freeAddSchurUltrafilters`,
  `Ultrafilter.freeInfinitarySchurUltrafilters`, `Ultrafilter.freeAddInfinitarySchurUltrafilters`,
  `Ultrafilter.freeFinSchurUltrafilters`, `Ultrafilter.freeAddFinSchurUltrafilters`.
- `Ultrafilter.not_isWeakPPoint_of_mul_self`, `Ultrafilter.not_isWeakPPoint_of_isIdempotentElem`,
  `Ultrafilter.IsAddSchur.exists_finset_add_mem_card_eq`,
  `Ultrafilter.IsSchur.exists_finset_mul_mem_card_eq`,
  `Ultrafilter.IsAddInfinitarySchur.not_hasCountablePseudointersections`,
  `Ultrafilter.IsAddInfinitarySchur.not_isPPointOn`,
  `Ultrafilter.IsInfinitarySchur.not_hasCountablePseudointersections`,
  `Ultrafilter.IsInfinitarySchur.not_isPPointOn`,
  `Ultrafilter.IsAddSchur.not_isSelectiveOn`, `Ultrafilter.IsSchur.not_isSelectiveOn`.
- `Ultrafilter.exists_nontrivial_schurUltrafilter_witnesses`.
-/

public section

open Filter Function Set Topology

section SchurUltrafilters

namespace Ultrafilter

private lemma infinite_of_mem_of_isFree {α : Type*} {u : Ultrafilter α} (hfree : u.IsFree)
    {U : Set α} (hU : U ∈ u) : U.Infinite :=
  fun hfin ↦ u.empty_notMem (Set.inter_compl_self U ▸ Filter.inter_mem hU
    (((Ultrafilter.isFree_iff u).mp hfree) (Filter.mem_cofinite.mpr (by simpa using hfin))))

private lemma compl_mem_of_finite_of_isFree {α : Type*} {u : Ultrafilter α}
    (hfree : u.IsFree) {F : Set α} (hF : F.Finite) : Fᶜ ∈ u :=
  ((Ultrafilter.isFree_iff u).mp hfree) (Filter.mem_cofinite.mpr (by simpa using hF))

private lemma isFree_map_equiv_iff {α β : Type*} (e : α ≃ β) (u : Ultrafilter α) :
    (u.map e).IsFree ↔ u.IsFree := by
  rw [Ultrafilter.isFree_iff, Ultrafilter.isFree_iff]
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · have hfin : (e '' s)ᶜ.Finite :=
      e.image_compl s ▸ (Filter.mem_cofinite.mp hs).image e
    have hmem : e '' s ∈ u.map e := h (Filter.mem_cofinite.mpr hfin)
    rwa [Ultrafilter.mem_map, e.preimage_image] at hmem
  · rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
    exact h (Filter.mem_cofinite.mpr ((Filter.mem_cofinite.mp hs).preimage e.injective.injOn))

section Mul

section

variable {S : Type*} [Mul S]

/-- An ultrafilter `u` on a multiplicative structure `S` is *Schur* if every `U ∈ u` contains
elements `a, b ∈ U` such that `a * b ∈ U`. -/
@[to_additive IsAddSchur
  /-- An ultrafilter `u` on an additive structure `S` is *Schur* if every `U ∈ u` contains
  elements `a, b ∈ U` such that `a + b ∈ U`. -/]
def IsSchur (u : Ultrafilter S) : Prop :=
  ∀ U ∈ u, ∃ a ∈ U, ∃ b ∈ U, a * b ∈ U

/-- Definitional unfolding of `Ultrafilter.IsSchur`. -/
@[to_additive isAddSchur_def /-- Definitional unfolding of `Ultrafilter.IsAddSchur`. -/]
theorem isSchur_def (u : Ultrafilter S) :
    u.IsSchur = ∀ U ∈ u, ∃ a ∈ U, ∃ b ∈ U, a * b ∈ U := by rfl

/-- Logical equivalence unfolding `Ultrafilter.IsSchur`. -/
@[to_additive (attr := simp, grind =) isAddSchur_iff
  /-- Logical equivalence unfolding `Ultrafilter.IsAddSchur`. -/]
theorem isSchur_iff {u : Ultrafilter S} :
    u.IsSchur ↔ ∀ U ∈ u, ∃ a ∈ U, ∃ b ∈ U, a * b ∈ U := by rfl

/-- An ultrafilter `u` on a multiplicative structure `S` is *infinitary Schur* if every `U ∈ u`
contains an element `a ∈ U` and an infinite subset `B ⊆ U` such that `a * b ∈ U` for all
`b ∈ B`. -/
@[to_additive IsAddInfinitarySchur
  /-- An ultrafilter `u` on an additive structure `S` is *infinitary Schur* if every `U ∈ u`
  contains an element `a ∈ U` and an infinite subset `B ⊆ U` such that `a + b ∈ U` for all
  `b ∈ B`. -/]
def IsInfinitarySchur (u : Ultrafilter S) : Prop :=
  ∀ U ∈ u, ∃ a ∈ U, ∃ B : Set S, B ⊆ U ∧ B.Infinite ∧ (a * ·) '' B ⊆ U

/-- Definitional unfolding of `Ultrafilter.IsInfinitarySchur`. -/
@[to_additive isAddInfinitarySchur_def
  /-- Definitional unfolding of `Ultrafilter.IsAddInfinitarySchur`. -/]
theorem isInfinitarySchur_def (u : Ultrafilter S) :
    u.IsInfinitarySchur =
      ∀ U ∈ u, ∃ a ∈ U, ∃ B : Set S, B ⊆ U ∧ B.Infinite ∧ (a * ·) '' B ⊆ U := by rfl

/-- Logical equivalence unfolding `Ultrafilter.IsInfinitarySchur`. -/
@[to_additive (attr := simp, grind =) isAddInfinitarySchur_iff
  /-- Logical equivalence unfolding `Ultrafilter.IsAddInfinitarySchur`. -/]
theorem isInfinitarySchur_iff {u : Ultrafilter S} :
    u.IsInfinitarySchur ↔
      ∀ U ∈ u, ∃ a ∈ U, ∃ B : Set S, B ⊆ U ∧ B.Infinite ∧ (a * ·) '' B ⊆ U := by rfl

/-- Every infinitary Schur ultrafilter is Schur. -/
@[to_additive IsAddInfinitarySchur.isAddSchur
  /-- Every additive infinitary Schur ultrafilter is additive Schur. -/]
theorem IsInfinitarySchur.isSchur {u : Ultrafilter S} (h : u.IsInfinitarySchur) :
    u.IsSchur := by
  intro U hU
  obtain ⟨a, ha, B, hBU, hBinf, haB⟩ := isInfinitarySchur_iff.mp h U hU
  obtain ⟨b, hb⟩ := hBinf.nonempty
  exact ⟨a, ha, b, hBU hb, haB ⟨b, hb, rfl⟩⟩

end

/-- The subset `freeSchurUltrafilters S` ($\mathrm{Sch}(S)$) of free Schur ultrafilters in
`Ultrafilter S`. -/
@[to_additive freeAddSchurUltrafilters
  /-- The subset `freeAddSchurUltrafilters S` ($\mathrm{Sch}(S)$) of free additive Schur
  ultrafilters in `Ultrafilter S`. -/]
def freeSchurUltrafilters (S : Type*) [Mul S] : Set (Ultrafilter S) :=
  {u : Ultrafilter S | u.IsFree ∧ u.IsSchur}

/-- Definitional unfolding of `Ultrafilter.freeSchurUltrafilters`. -/
@[to_additive freeAddSchurUltrafilters_def
  /-- Definitional unfolding of `Ultrafilter.freeAddSchurUltrafilters`. -/]
theorem freeSchurUltrafilters_def (S : Type*) [Mul S] :
    freeSchurUltrafilters S = {u : Ultrafilter S | u.IsFree ∧ u.IsSchur} := by rfl

/-- The subset `freeInfinitarySchurUltrafilters S` ($\mathrm{Sch}^\infty(S)$) of free infinitary
Schur ultrafilters in `Ultrafilter S`. -/
@[to_additive freeAddInfinitarySchurUltrafilters
  /-- The subset `freeAddInfinitarySchurUltrafilters S` ($\mathrm{Sch}^\infty(S)$) of free
  additive infinitary Schur ultrafilters in `Ultrafilter S`. -/]
def freeInfinitarySchurUltrafilters (S : Type*) [Mul S] : Set (Ultrafilter S) :=
  {u : Ultrafilter S | u.IsFree ∧ u.IsInfinitarySchur}

/-- Definitional unfolding of `Ultrafilter.freeInfinitarySchurUltrafilters`. -/
@[to_additive freeAddInfinitarySchurUltrafilters_def
  /-- Definitional unfolding of `Ultrafilter.freeAddInfinitarySchurUltrafilters`. -/]
theorem freeInfinitarySchurUltrafilters_def (S : Type*) [Mul S] :
    freeInfinitarySchurUltrafilters S =
      {u : Ultrafilter S | u.IsFree ∧ u.IsInfinitarySchur} := by rfl

/-- The subset `freeFinSchurUltrafilters S` ($\mathrm{Sch}^{\mathrm{fin}}(S)$) of free Schur
ultrafilters on `S` that are not infinitary Schur. -/
@[to_additive freeAddFinSchurUltrafilters
  /-- The subset `freeAddFinSchurUltrafilters S` ($\mathrm{Sch}^{\mathrm{fin}}(S)$) of free
  additive Schur ultrafilters on `S` that are not additive infinitary Schur. -/]
def freeFinSchurUltrafilters (S : Type*) [Mul S] : Set (Ultrafilter S) :=
  {u : Ultrafilter S | u.IsFree ∧ u.IsSchur ∧ ¬ u.IsInfinitarySchur}

/-- Definitional unfolding of `Ultrafilter.freeFinSchurUltrafilters`. -/
@[to_additive freeAddFinSchurUltrafilters_def
  /-- Definitional unfolding of `Ultrafilter.freeAddFinSchurUltrafilters`. -/]
theorem freeFinSchurUltrafilters_def (S : Type*) [Mul S] :
    freeFinSchurUltrafilters S =
      {u : Ultrafilter S | u.IsFree ∧ u.IsSchur ∧ ¬ u.IsInfinitarySchur} := by rfl

variable {S : Type*} [Mul S]

/-- Membership characterization for `Ultrafilter.freeSchurUltrafilters`. -/
@[to_additive (attr := simp, grind =) mem_freeAddSchurUltrafilters_iff
  /-- Membership characterization for `Ultrafilter.freeAddSchurUltrafilters`. -/]
theorem mem_freeSchurUltrafilters_iff {u : Ultrafilter S} :
    u ∈ freeSchurUltrafilters S ↔ u.IsFree ∧ u.IsSchur := by
  rw [freeSchurUltrafilters_def]; rfl

/-- Membership characterization for `Ultrafilter.freeInfinitarySchurUltrafilters`. -/
@[to_additive (attr := simp, grind =) mem_freeAddInfinitarySchurUltrafilters_iff
  /-- Membership characterization for `Ultrafilter.freeAddInfinitarySchurUltrafilters`. -/]
theorem mem_freeInfinitarySchurUltrafilters_iff {u : Ultrafilter S} :
    u ∈ freeInfinitarySchurUltrafilters S ↔ u.IsFree ∧ u.IsInfinitarySchur := by
  rw [freeInfinitarySchurUltrafilters_def]; rfl

/-- Membership characterization for `Ultrafilter.freeFinSchurUltrafilters`. -/
@[to_additive (attr := simp, grind =) mem_freeAddFinSchurUltrafilters_iff
  /-- Membership characterization for `Ultrafilter.freeAddFinSchurUltrafilters`. -/]
theorem mem_freeFinSchurUltrafilters_iff {u : Ultrafilter S} :
    u ∈ freeFinSchurUltrafilters S ↔
      u.IsFree ∧ u.IsSchur ∧ ¬ u.IsInfinitarySchur := by
  rw [freeFinSchurUltrafilters_def]; rfl

/-- Inclusion `freeInfinitarySchurUltrafilters S ⊆ freeSchurUltrafilters S`. -/
@[to_additive freeAddInfinitarySchurUltrafilters_subset_freeAddSchurUltrafilters
  /-- Inclusion `freeAddInfinitarySchurUltrafilters S ⊆ freeAddSchurUltrafilters S`. -/]
theorem freeInfinitarySchurUltrafilters_subset_freeSchurUltrafilters :
    freeInfinitarySchurUltrafilters S ⊆ freeSchurUltrafilters S := by
  intro u hu
  rw [mem_freeInfinitarySchurUltrafilters_iff] at hu
  exact mem_freeSchurUltrafilters_iff.mpr ⟨hu.1, hu.2.isSchur⟩

/-- Inclusion `freeFinSchurUltrafilters S ⊆ freeSchurUltrafilters S`. -/
@[to_additive freeAddFinSchurUltrafilters_subset_freeAddSchurUltrafilters
  /-- Inclusion `freeAddFinSchurUltrafilters S ⊆ freeAddSchurUltrafilters S`. -/]
theorem freeFinSchurUltrafilters_subset_freeSchurUltrafilters :
    freeFinSchurUltrafilters S ⊆ freeSchurUltrafilters S := by
  intro u hu
  rw [mem_freeFinSchurUltrafilters_iff] at hu
  exact mem_freeSchurUltrafilters_iff.mpr ⟨hu.1, hu.2.1⟩

end Mul

section Semigroup

open scoped PaperLib.UltrafilterSemigroup

/-- Every free idempotent ultrafilter `u * u = u` on a semigroup `S` is infinitary Schur. -/
@[to_additive isAddInfinitarySchur_of_add_self
  /-- Every free additive idempotent ultrafilter `u + u = u` on an additive semigroup `S` is
  additive infinitary Schur. -/]
theorem isInfinitarySchur_of_mul_self {S : Type*} [Semigroup S] {u : Ultrafilter S}
    (hidem : u * u = u) (hfree : u.IsFree) : u.IsInfinitarySchur := by
  rw [isInfinitarySchur_iff]
  intro U hU
  have hmem : U ∈ u * u := hidem.symm ▸ hU
  rw [mem_mul_iff_leftPreimageSet] at hmem
  obtain ⟨a, haU, haPre⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU hmem)
  refine ⟨a, haU, U ∩ Set.leftPreimageSet a U, Set.inter_subset_left, ?_, ?_⟩
  · exact infinite_of_mem_of_isFree hfree (Filter.inter_mem hU haPre)
  · rintro _ ⟨b, ⟨_, hb⟩, rfl⟩
    exact hb

/-- Every free idempotent ultrafilter on a semigroup `S` is infinitary Schur. -/
theorem isInfinitarySchur_of_isIdempotentElem {S : Type*} [Semigroup S] {u : Ultrafilter S}
    (hidem : IsIdempotentElem u) (hfree : u.IsFree) : u.IsInfinitarySchur :=
  isInfinitarySchur_of_mul_self hidem.eq hfree

end Semigroup

end Ultrafilter

end SchurUltrafilters

/-! ### Graph Coloring, Bounded Outdegree, and Bardyla--Zlatoš Obstructions -/

section Obstructions

private lemma exists_mem_iInter_of_directed_isClosed {X ι : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty ι] (K : ι → Set X) (hclosed : ∀ i, IsClosed (K i))
    (hne : ∀ i, (K i).Nonempty) (hdir : Directed (· ⊇ ·) K) :
    (⋂ i, K i).Nonempty := by
  classical
  by_contra! hempty
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subfamily_closed K hclosed
    (Set.disjoint_univ.mpr hempty).symm
  have hlower : ∀ G : Finset ι, ∃ j : ι, ∀ i ∈ G, K j ⊆ K i := by
    intro G
    induction G using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | @insert a G _ ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨k, hka, hkj⟩ := hdir a j
      exact ⟨k, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hka)
        fun hiG ↦ hkj.trans (hj i hiG)⟩
  obtain ⟨j, hj⟩ := hlower F
  obtain ⟨x, hx⟩ := hne j
  have hxF : x ∈ ⋂ i ∈ F, K i := Set.mem_iInter₂.mpr fun i hi ↦ hj i hi hx
  exact (Set.disjoint_left.mp hF (Set.mem_univ x) hxF).elim

private lemma exists_fin_three_coloring_of_forall_ne {α : Type*}
    (f : α → α) (hf : ∀ x : α, f x ≠ x) :
    ∀ T : Finset α, ∃ c : α → Fin 3, ∀ x ∈ T, f x ∈ T → c (f x) ≠ c x := by
  classical
  intro T
  suffices h : ∀ m : ℕ, ∀ S : Finset α, S.card ≤ m →
      ∃ c : α → Fin 3, ∀ x ∈ S, f x ∈ S → c (f x) ≠ c x from h T.card T le_rfl
  intro m
  induction m with
  | zero =>
    intro S hS
    rw [Nat.le_zero, Finset.card_eq_zero] at hS
    subst hS
    exact ⟨fun _ ↦ 0, by simp⟩
  | succ m ih =>
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨fun _ ↦ 0, by simp⟩
    · let inDeg : α → Finset α := fun v ↦ S.filter (fun u ↦ f u = v)
      have hsum_le : ∑ v ∈ S, (inDeg v).card ≤ S.card := by
        have hpart : S.filter (fun u ↦ f u ∈ S) = S.biUnion inDeg := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_biUnion, inDeg]
          exact ⟨fun ⟨hu, hfu⟩ ↦ ⟨f u, hfu, hu, rfl⟩, fun ⟨v, hv, hu, huv⟩ ↦ ⟨hu, huv ▸ hv⟩⟩
        have hdisj : (S : Set α).PairwiseDisjoint inDeg := by
          intro v₁ _ v₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro u hu₁ hu₂
          simp only [Finset.mem_filter, inDeg] at hu₁ hu₂
          exact hne (hu₁.2.symm.trans hu₂.2)
        rw [← Finset.card_biUnion hdisj, ← hpart]
        exact Finset.card_filter_le S _
      have hex_le1 : ∃ v ∈ S, (inDeg v).card ≤ 1 := by
        by_contra! hall
        have h2 : ∑ _v ∈ S, 2 ≤ ∑ v ∈ S, (inDeg v).card :=
          Finset.sum_le_sum fun v hv ↦ hall v hv
        rw [Finset.sum_const, smul_eq_mul] at h2
        have hpos : 0 < S.card := Finset.Nonempty.card_pos hSne
        omega
      obtain ⟨v, hvS, hvin⟩ := hex_le1
      have hcard_erase : (S.erase v).card ≤ m := by
        have := Finset.card_erase_lt_of_mem hvS
        omega
      obtain ⟨c', hc'⟩ := ih (S.erase v) hcard_erase
      let nbrs : Finset α := insert (f v) (inDeg v)
      have hnbrs_card : (nbrs.image c').card < (Finset.univ : Finset (Fin 3)).card := by
        have h1 : (nbrs.image c').card ≤ nbrs.card := Finset.card_image_le
        have h2 : nbrs.card ≤ (inDeg v).card + 1 := Finset.card_insert_le _ _
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hnbrs_card
      refine ⟨Function.update c' v col, fun x hxS hfxS ↦ ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hfx_ne : f x ≠ x := hf x
        rw [Function.update_self, Function.update_of_ne hfx_ne]
        intro hEq
        exact hcol (Finset.mem_image.mpr ⟨f x, Finset.mem_insert_self _ _, hEq⟩)
      · by_cases hfxv : f x = v
        · rw [hfxv, Function.update_self, Function.update_of_ne hxv]
          intro hEq
          exact hcol (Finset.mem_image.mpr
            ⟨x, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxS, hfxv⟩), hEq.symm⟩)
        · rw [Function.update_of_ne hfxv, Function.update_of_ne hxv]
          exact hc' x (Finset.mem_erase.mpr ⟨hxv, hxS⟩) (Finset.mem_erase.mpr ⟨hfxv, hfxS⟩)

private lemma exists_three_coloring_of_forall_ne_global {α : Type*} (f : α → α)
    (hf : ∀ x : α, f x ≠ x) :
    ∃ c : α → Fin 3, ∀ x : α, c (f x) ≠ c x := by
  classical
  let K : Finset α → Set (α → Fin 3) := fun T ↦ {c | ∀ x ∈ T, f x ∈ T → c (f x) ≠ c x}
  have hK_closed : ∀ T : Finset α, IsClosed (K T) := by
    intro T
    have hEq : K T = ⋂ x ∈ T, ⋂ (_ : f x ∈ T), {c : α → Fin 3 | c (f x) ≠ c x} := by
      ext c; simp [K]
    rw [hEq]
    refine isClosed_biInter fun x _ ↦ isClosed_iInter fun _ ↦ ?_
    exact (isClosed_discrete ({p : Fin 3 × Fin 3 | p.1 ≠ p.2})).preimage
      ((continuous_apply (f x) : Continuous fun c : α → Fin 3 ↦ c (f x)).prodMk
        (continuous_apply x))
  have hK_ne : ∀ T : Finset α, (K T).Nonempty := exists_fin_three_coloring_of_forall_ne f hf
  have hK_dir : Directed (· ⊇ ·) K := fun T₁ T₂ ↦ ⟨T₁ ∪ T₂,
    fun c hc x hx hfx ↦ hc x (Finset.mem_union_left T₂ hx) (Finset.mem_union_left T₂ hfx),
    fun c hc x hx hfx ↦ hc x (Finset.mem_union_right T₁ hx) (Finset.mem_union_right T₁ hfx)⟩
  obtain ⟨c, hc⟩ := exists_mem_iInter_of_directed_isClosed K hK_closed hK_ne hK_dir
  refine ⟨c, fun x ↦ ?_⟩
  exact Set.mem_iInter.mp hc {x, f x} x (Finset.mem_insert_self x {f x})
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self (f x)))

private lemma exists_three_coloring_nonzero_double {G : Type*} [AddGroup G] (y₀ : G)
    (hy₀ : y₀ ≠ 0) :
    ∃ d : {x : G // x ≠ 0} → Fin 3,
      ∀ (x : G) (hx : x ≠ 0) (hxx : x + x ≠ 0), d ⟨x + x, hxx⟩ ≠ d ⟨x, hx⟩ := by
  classical
  let α := Option {x : G // x ≠ 0}
  let f : α → α := fun z ↦ match z with
    | none => some ⟨y₀, hy₀⟩
    | some y => if h : y.1 + y.1 = 0 then none else some ⟨y.1 + y.1, h⟩
  have hf : ∀ z : α, f z ≠ z := by
    rintro (_ | ⟨y, hy⟩)
    · simp [f]
    · dsimp [f]
      split_ifs with h
      · simp
      · intro hEq
        have h1 : y + y = y := congrArg Subtype.val (Option.some.inj hEq)
        exact hy (add_right_cancel (h1.trans (zero_add y).symm))
  obtain ⟨d', hd'⟩ := exists_three_coloring_of_forall_ne_global f hf
  refine ⟨fun y ↦ d' (some y), fun x hx hxx ↦ ?_⟩
  have hf_eq : f (some ⟨x, hx⟩) = some ⟨x + x, hxx⟩ := by
    dsimp [f]
    rw [dite_eq_right hxx]
  have h := hd' (some ⟨x, hx⟩)
  rw [hf_eq] at h
  exact h

private lemma exists_fin_coloring_of_bounded_deg {α : Type*}
    (R : α → α → Prop) (hR_symm : ∀ x y, R x y → R y x) (n : ℕ) (hn : 0 < n)
    (hdeg : ∀ x : α, ∃ S : Finset α, S.card < n ∧ ∀ y, x ≠ y → R x y → y ∈ S) :
    ∀ T : Finset α, ∃ c : α → Fin n, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → R x y → c x ≠ c y := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ ⟨0, hn⟩, by simp⟩
  | @insert x T hx ih =>
    obtain ⟨c', hc'⟩ := ih
    obtain ⟨S, hScard, hS⟩ := hdeg x
    have hused : (S.image c').card < (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_image_le.trans_lt hScard
    obtain ⟨col, -, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
    refine ⟨Function.update c' x col, fun a ha b hb hab hRab ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haT <;> rcases Finset.mem_insert.mp hb with rfl | hbT
    · exact absurd rfl hab
    · rw [Function.update_self, Function.update_of_ne hab.symm]
      intro hEq
      exact hcol (Finset.mem_image.mpr ⟨b, hS b hab hRab, hEq.symm⟩)
    · rw [Function.update_of_ne hab, Function.update_self]
      intro hEq
      exact hcol (Finset.mem_image.mpr ⟨a, hS a hab.symm (hR_symm a b hRab), hEq⟩)
    · have hax : a ≠ x := fun h ↦ hx (h ▸ haT)
      have hbx : b ≠ x := fun h ↦ hx (h ▸ hbT)
      rw [Function.update_of_ne hax, Function.update_of_ne hbx]
      exact hc' a haT b hbT hab hRab

private lemma exists_coloring_of_bounded_deg {α : Type*}
    (R : α → α → Prop) (hR_symm : ∀ x y, R x y → R y x) (n : ℕ) (hn : 0 < n)
    (hdeg : ∀ x : α, ∃ S : Finset α, S.card < n ∧ ∀ y, x ≠ y → R x y → y ∈ S) :
    ∃ c : α → Fin n, ∀ x y : α, x ≠ y → R x y → c x ≠ c y := by
  classical
  let K : Finset α → Set (α → Fin n) :=
    fun T ↦ {c | ∀ x ∈ T, ∀ y ∈ T, x ≠ y → R x y → c x ≠ c y}
  have hK_closed : ∀ T : Finset α, IsClosed (K T) := by
    intro T
    have hEq : K T = ⋂ x ∈ T, ⋂ y ∈ T, ⋂ (_ : x ≠ y), ⋂ (_ : R x y),
        {c : α → Fin n | c x ≠ c y} := by
      ext c; simp [K]
    rw [hEq]
    refine isClosed_biInter fun x _ ↦ isClosed_biInter fun y _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
    exact (isClosed_discrete ({p : Fin n × Fin n | p.1 ≠ p.2})).preimage
      ((continuous_apply x : Continuous fun c : α → Fin n ↦ c x).prodMk
        (continuous_apply y))
  have hK_ne : ∀ T : Finset α, (K T).Nonempty :=
    exists_fin_coloring_of_bounded_deg R hR_symm n hn hdeg
  have hK_dir : Directed (· ⊇ ·) K := fun T₁ T₂ ↦ ⟨T₁ ∪ T₂,
    fun c hc x hx y hy ↦ hc x (Finset.mem_union_left T₂ hx) y (Finset.mem_union_left T₂ hy),
    fun c hc x hx y hy ↦ hc x (Finset.mem_union_right T₁ hx) y (Finset.mem_union_right T₁ hy)⟩
  obtain ⟨c, hc⟩ := exists_mem_iInter_of_directed_isClosed K hK_closed hK_ne hK_dir
  refine ⟨c, fun x y hne hR ↦ ?_⟩
  exact Set.mem_iInter.mp hc {x, y} x (Finset.mem_insert_self x {y})
    y (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) hne hR

namespace Ultrafilter

open scoped PaperLib.UltrafilterSemigroup

/-- No free idempotent ultrafilter `u * u = u` on a countable group is a weak P-point. -/
@[to_additive
  /-- No free additive idempotent ultrafilter `u + u = u` on a countable additive group is a
  weak P-point. -/]
theorem not_isWeakPPoint_of_mul_self {G : Type*} [Group G] [Countable G]
    {u : Ultrafilter G} (hidem : u * u = u) (hfree : u.IsFree) :
    ¬ u.IsWeakPPoint := by
  classical
  intro hwp
  have hne1_mem : ({1}ᶜ : Set G) ∈ u :=
    compl_mem_of_finite_of_isFree hfree (Set.finite_singleton 1)
  have hne1_ne : ({1}ᶜ : Set G).Nonempty := Filter.nonempty_of_mem hne1_mem
  obtain ⟨f, hf⟩ := (Set.to_countable ({1}ᶜ : Set G)).exists_eq_range hne1_ne
  have hf_ne1 : ∀ n : ℕ, f n ≠ 1 := fun n h1 ↦ (hf ▸ Set.mem_range_self n) h1
  let V : ℕ → Ultrafilter G := fun n ↦ pure (f n) * u
  have hV : ∀ n : ℕ, (V n).IsFree ∧ V n ≠ u := by
    intro n
    rw [show V n = u.map (f n * ·) from pure_mul (f n) u]
    refine ⟨(isFree_map_equiv_iff (Equiv.mulLeft (f n)) u).mpr hfree, fun hEq ↦ ?_⟩
    obtain ⟨c, hc⟩ := exists_three_coloring_of_forall_ne_global (fun y : G ↦ f n * y)
      fun y hEq1 ↦ hf_ne1 n (mul_right_cancel (hEq1.trans (one_mul y).symm))
    have huniv_mem : (⋃ i ∈ (Set.univ : Set (Fin 3)), c ⁻¹' {i}) ∈ u :=
      Filter.mem_of_superset Filter.univ_mem fun y _ ↦
        Set.mem_iUnion₂.mpr ⟨c y, Set.mem_univ _, rfl⟩
    obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp huniv_mem
    have hi_pre : (f n * ·) ⁻¹' (c ⁻¹' {i}) ∈ u := by
      rw [← Ultrafilter.mem_map, hEq]
      exact hi
    obtain ⟨y, hy1, hy2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hi hi_pre)
    exact hc y ((Set.mem_singleton_iff.mp hy2).trans (Set.mem_singleton_iff.mp hy1).symm)
  obtain ⟨X, hXu, hXnot⟩ := hwp.2 V hV
  have hXuu : X ∈ u * u := hidem.symm ▸ hXu
  rw [mem_mul_iff_leftPreimageSet] at hXuu
  obtain ⟨x, hxne1, hxPre⟩ := Filter.nonempty_of_mem (Filter.inter_mem hne1_mem hXuu)
  have hxr : x ∈ Set.range f := hf ▸ hxne1
  obtain ⟨n, rfl⟩ := hxr
  apply hXnot n
  rw [show V n = pure (f n) * u from rfl, mem_pure_mul_iff]
  exact hxPre

/-- No free idempotent ultrafilter on a countable group is a weak P-point. -/
theorem not_isWeakPPoint_of_isIdempotentElem {G : Type*} [Group G] [Countable G]
    {u : Ultrafilter G} (hidem : IsIdempotentElem u) (hfree : u.IsFree) :
    ¬ u.IsWeakPPoint :=
  not_isWeakPPoint_of_mul_self hidem.eq hfree

/-- **Multiple witnesses theorem (Bardyla--Zlatoš)**: if `u` is a free additive Schur ultrafilter
on an abelian group `G`, then for every `U ∈ u` and `n : ℕ`, there exists `x ∈ U` such that
`{y ∈ U | x + y ∈ U}` contains at least `n` elements. -/
theorem IsAddSchur.exists_finset_add_mem_card_eq {G : Type*} [AddCommGroup G]
    {u : Ultrafilter G} (hfree : u.IsFree) (hschur : u.IsAddSchur)
    {U : Set G} (hU : U ∈ u) (n : ℕ) :
    ∃ x ∈ U, ∃ F : Finset G, F.card = n ∧ (F : Set G) ⊆ {y ∈ U | x + y ∈ U} := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hU
    exact ⟨x, hx, ∅, rfl, by simp⟩
  · by_contra! hno
    have hdeg : ∀ x : U, ∃ S : Finset U, S.card < n ∧
        ∀ y : U, x ≠ y → x.1 + y.1 ∈ U → y ∈ S := by
      intro x
      have hfin : {y ∈ U | x.1 + y ∈ U}.Finite := by
        by_contra hinf
        obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
        exact hno x.1 x.2 F hFcard hFsub
      have hlt : hfin.toFinset.card < n := by
        by_contra! hge
        obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hge
        exact hno x.1 x.2 F hFcard
          (fun z hz ↦ (hfin.mem_toFinset).mp (hFsub hz))
      let S : Finset U := hfin.toFinset.subtype (· ∈ U)
      have hScard : S.card ≤ hfin.toFinset.card :=
        Finset.card_le_card_of_injOn Subtype.val
          (fun _ hy ↦ Finset.mem_subtype.mp hy) Subtype.val_injective.injOn
      refine ⟨S, hScard.trans_lt hlt, fun y _ hxy ↦ ?_⟩
      exact Finset.mem_subtype.mpr (hfin.mem_toFinset.mpr ⟨y.2, hxy⟩)
    obtain ⟨c, hc⟩ := exists_coloring_of_bounded_deg
      (fun x y : U ↦ x.1 + y.1 ∈ U) (fun x y h ↦ add_comm x.1 y.1 ▸ h) n hn hdeg
    let U' : Set G := U \ {0}
    have hU'u : U' ∈ u :=
      Filter.inter_mem hU (compl_mem_of_finite_of_isFree hfree (Set.finite_singleton 0))
    have hU'ne : U'.Nonempty := Filter.nonempty_of_mem hU'u
    obtain ⟨d, hd⟩ := exists_three_coloring_nonzero_double hU'ne.some hU'ne.some_mem.2
    let χ : G → Fin n × Fin 3 := fun g ↦
      if hg : g ∈ U' then (c ⟨g, hg.1⟩, d ⟨g, fun h0 ↦ hg.2 h0⟩) else (⟨0, hn⟩, 0)
    have hfinite_range : (Set.range χ).Finite :=
      (Set.univ : Set (Fin n × Fin 3)).toFinite.subset (Set.subset_univ _)
    have hU'sub : U' ⊆ ⋃ p ∈ Set.range χ, (U' ∩ χ ⁻¹' {p}) := fun g hg ↦
      Set.mem_iUnion₂.mpr ⟨χ g, Set.mem_range_self g, hg, rfl⟩
    obtain ⟨p, _, hp⟩ := (Ultrafilter.finite_biUnion_mem_iff hfinite_range).mp
      (Filter.mem_of_superset hU'u hU'sub)
    obtain ⟨a, ⟨haU', haχ⟩, b, ⟨hbU', hbχ⟩, habU', habχ⟩ := isAddSchur_iff.mp hschur _ hp
    have ha0 : a ≠ 0 := fun h0 ↦ haU'.2 h0
    have hb0 : b ≠ 0 := fun h0 ↦ hbU'.2 h0
    have hab0 : a + b ≠ 0 := fun h0 ↦ habU'.2 h0
    have hap : (c ⟨a, haU'.1⟩, d ⟨a, ha0⟩) = p := by
      simpa [χ, dite_eq_left haU'] using haχ
    have hbp : (c ⟨b, hbU'.1⟩, d ⟨b, hb0⟩) = p := by
      simpa [χ, dite_eq_left hbU'] using hbχ
    have habp : (c ⟨a + b, habU'.1⟩, d ⟨a + b, hab0⟩) = p := by
      simpa [χ, dite_eq_left habU'] using habχ
    by_cases hab : a = b
    · subst hab
      have hd_eq : d ⟨a + a, hab0⟩ = d ⟨a, ha0⟩ :=
        (congrArg Prod.snd habp).trans (congrArg Prod.snd hap).symm
      exact hd a ha0 hab0 hd_eq
    · have hab_sub : (⟨a, haU'.1⟩ : U) ≠ ⟨b, hbU'.1⟩ := fun hEq ↦ hab (congrArg Subtype.val hEq)
      have hc_eq : c ⟨a, haU'.1⟩ = c ⟨b, hbU'.1⟩ :=
        (congrArg Prod.fst hap).trans (congrArg Prod.fst hbp).symm
      exact hc ⟨a, haU'.1⟩ ⟨b, hbU'.1⟩ hab_sub habU'.1 hc_eq

/-- Multiplicative version of `Ultrafilter.IsAddSchur.exists_finset_add_mem_card_eq`. -/
theorem IsSchur.exists_finset_mul_mem_card_eq {G : Type*} [CommGroup G]
    {u : Ultrafilter G} (hfree : u.IsFree) (hschur : u.IsSchur)
    {U : Set G} (hU : U ∈ u) (n : ℕ) :
    ∃ x ∈ U, ∃ F : Finset G, F.card = n ∧ (F : Set G) ⊆ {y ∈ U | x * y ∈ U} := by
  let e : G ≃ Additive G :=
    ⟨Additive.ofMul, Additive.toMul, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfree' : (u.map e).IsFree := (isFree_map_equiv_iff e u).mpr hfree
  have hschur' : (u.map e).IsAddSchur := by
    rw [isAddSchur_iff]
    intro V hV
    obtain ⟨a, ha, b, hb, hab⟩ := isSchur_iff.mp hschur (e ⁻¹' V) (Ultrafilter.mem_map.mp hV)
    exact ⟨e a, ha, e b, hb, hab⟩
  have hUimg : e '' U ∈ u.map e :=
    Ultrafilter.mem_map.mpr (Filter.mem_of_superset hU (Set.subset_preimage_image e U))
  obtain ⟨x, hx, F, hFcard, hFsub⟩ :=
    IsAddSchur.exists_finset_add_mem_card_eq hfree' hschur' hUimg n
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  refine ⟨x₀, hx₀, F.map e.symm.toEmbedding, by simp [hFcard], fun y hy ↦ ?_⟩
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hy
  obtain ⟨y', hy'F, rfl⟩ := hy
  have hy'mem := hFsub hy'F
  obtain ⟨y₀, hy₀, hy₀eq⟩ := hy'mem.1
  have hy₀_eq : e.symm y' = y₀ := by rw [← hy₀eq, e.symm_apply_apply]
  refine ⟨hy₀_eq ▸ hy₀, ?_⟩
  obtain ⟨z₀, hz₀, hz₀eq⟩ := hy'mem.2
  have hz₀_eq : x₀ * e.symm y' = z₀ := by
    apply e.injective
    exact hz₀eq.symm
  exact hz₀_eq ▸ hz₀

/-- **Bardyla--Zlatoš obstruction**: no free additive infinitary Schur ultrafilter on a countable
group has countable pseudo-intersections. -/
theorem IsAddInfinitarySchur.not_hasCountablePseudointersections {G : Type*} [AddGroup G]
    [Countable G] {u : Ultrafilter G} (hfree : u.IsFree) (hinf : u.IsAddInfinitarySchur) :
    ¬ (u : Filter G).HasCountablePseudointersections := by
  classical
  intro hp
  have hcolor : ∀ g : G, g ≠ 0 → ∃ U ∈ u, ∀ y ∈ U, g + y ∉ U := by
    intro g hg
    obtain ⟨c, hc⟩ := exists_three_coloring_of_forall_ne_global (fun y : G ↦ g + y)
      fun y hEq ↦ hg (add_right_cancel (hEq.trans (zero_add y).symm))
    have huniv_mem : (⋃ i ∈ (Set.univ : Set (Fin 3)), c ⁻¹' {i}) ∈ u :=
      Filter.mem_of_superset Filter.univ_mem fun y _ ↦
        Set.mem_iUnion₂.mpr ⟨c y, Set.mem_univ _, rfl⟩
    obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp huniv_mem
    exact ⟨c ⁻¹' {i}, hi, fun y hy hgy ↦ hc y (hgy.trans hy.symm)⟩
  obtain ⟨s, hs⟩ := exists_surjective_nat G
  have hV_ex : ∀ n : ℕ,
      ∃ W ∈ u, (s n = 0 → W = {0}ᶜ) ∧ (s n ≠ 0 → ∀ y ∈ W, s n + y ∉ W) := by
    intro n
    by_cases h : s n = 0
    · exact ⟨{0}ᶜ, compl_mem_of_finite_of_isFree hfree (Set.finite_singleton 0),
        fun _ ↦ rfl, fun hne ↦ absurd h hne⟩
    · obtain ⟨W, hWu, hW⟩ := hcolor (s n) h
      exact ⟨W, hWu, fun h0 ↦ absurd h0 h, fun _ ↦ hW⟩
  let V : ℕ → Set G := fun n ↦ (hV_ex n).choose
  have hVu : ∀ n : ℕ, V n ∈ u := fun n ↦ (hV_ex n).choose_spec.1
  obtain ⟨B, hBu, hBfin⟩ := Filter.hasCountablePseudointersections_iff.mp hp V hVu
  let U : Set G := B \ {0}
  have hUu : U ∈ u :=
    Filter.inter_mem hBu (compl_mem_of_finite_of_isFree hfree (Set.finite_singleton 0))
  obtain ⟨a, haU, C, hCU, hCinf, haC⟩ := isAddInfinitarySchur_iff.mp hinf U hUu
  have ha0 : a ≠ 0 := fun h0 ↦ haU.2 (Set.mem_singleton_iff.mpr h0)
  obtain ⟨n, rfl⟩ := hs a
  have hVn_free : ∀ y ∈ V n, s n + y ∉ V n := (hV_ex n).choose_spec.2.2 ha0
  have hfin_diff : (B \ V n).Finite := hBfin n
  have hCsub : C ⊆ (B \ V n) ∪ ((s n + ·) ⁻¹' (B \ V n)) := by
    intro y hyC
    have hyU : y ∈ U := hCU hyC
    have hayU : s n + y ∈ U := haC ⟨y, hyC, rfl⟩
    by_cases hyW : y ∈ V n
    · exact Or.inr ⟨hayU.1, hVn_free y hyW⟩
    · exact Or.inl ⟨hyU.1, hyW⟩
  have hinj : Function.Injective (fun y : G ↦ s n + y) := fun _ _ h ↦ add_left_cancel h
  exact hCinf ((hfin_diff.union (hfin_diff.preimage hinj.injOn)).subset hCsub)

/-- No additive infinitary Schur ultrafilter on a countable group is a P-point. -/
theorem IsAddInfinitarySchur.not_isPPointOn {G : Type*} [AddGroup G] [Countable G]
    {u : Ultrafilter G} (hinf : u.IsAddInfinitarySchur) : ¬ u.IsPPointOn :=
  fun hp ↦ hinf.not_hasCountablePseudointersections hp.isFree hp.hasCountablePseudointersections

/-- Multiplicative version of `IsAddInfinitarySchur.not_hasCountablePseudointersections`. -/
theorem IsInfinitarySchur.not_hasCountablePseudointersections {G : Type*} [Group G] [Countable G]
    {u : Ultrafilter G} (hfree : u.IsFree) (hinf : u.IsInfinitarySchur) :
    ¬ (u : Filter G).HasCountablePseudointersections := by
  let e : G ≃ Additive G :=
    ⟨Additive.ofMul, Additive.toMul, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfree' : (u.map e).IsFree := (isFree_map_equiv_iff e u).mpr hfree
  have hinf' : (u.map e).IsAddInfinitarySchur := by
    rw [isAddInfinitarySchur_iff]
    intro V hV
    obtain ⟨a, ha, B, hBU, hBinf, haB⟩ :=
      isInfinitarySchur_iff.mp hinf (e ⁻¹' V) (Ultrafilter.mem_map.mp hV)
    refine ⟨e a, ha, e '' B, Set.image_subset_iff.mpr hBU, hBinf.image e.injective.injOn, ?_⟩
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact haB ⟨b, hb, rfl⟩
  have : Countable (Additive G) := e.symm.injective.countable
  intro hp
  exact IsAddInfinitarySchur.not_hasCountablePseudointersections hfree' hinf'
    ((isPPointOn_map_equiv_iff e u).mpr
      (isPPointOn_iff.mpr ⟨hfree, hp⟩)).hasCountablePseudointersections

/-- No infinitary Schur ultrafilter on a countable group is a P-point. -/
theorem IsInfinitarySchur.not_isPPointOn {G : Type*} [Group G] [Countable G]
    {u : Ultrafilter G} (hinf : u.IsInfinitarySchur) : ¬ u.IsPPointOn :=
  fun hp ↦ hinf.not_hasCountablePseudointersections hp.isFree hp.hasCountablePseudointersections

private lemma not_schur_of_sum_free_mem {G : Type*} [Add G] {u : Ultrafilter G}
    (hschur : u.IsAddSchur) {S : Set G} (hSu : S ∈ u)
    (hfree : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) : False := by
  obtain ⟨a, ha, b, hb, hab⟩ := isAddSchur_iff.mp hschur S hSu
  exact hfree a ha b hb hab

/-- **Bardyla--Zlatoš obstruction**: no additive Schur ultrafilter on a countable abelian group
is selective. -/
theorem IsAddSchur.not_isSelectiveOn {G : Type*} [AddCommGroup G] [Countable G]
    {u : Ultrafilter G} (hschur : u.IsAddSchur) : ¬ u.IsSelectiveOn := by
  classical
  intro hsel
  have hfree : u.IsFree := hsel.isFree
  have hsel_part := (isSelectiveOn_iff.mp hsel).2
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  let H : ℕ → AddSubgroup G := fun n ↦ AddSubgroup.closure (g '' {k : ℕ | k < n})
  have hH0 : H 0 = ⊥ := by simp [H]
  have hH_mono : Monotone H := fun m n hmn ↦
    AddSubgroup.closure_mono (Set.image_mono fun k hk ↦ lt_of_lt_of_le hk hmn)
  have hH_succ : ∀ n : ℕ, H (n + 1) = AddSubgroup.zmultiples (g n) ⊔ H n := by
    intro n
    have hset : g '' {k : ℕ | k < n + 1} = insert (g n) (g '' {k : ℕ | k < n}) := by
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
        · exact Or.inr ⟨k, hlt, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    have hsing : AddSubgroup.closure ({g n} : Set G) = AddSubgroup.zmultiples (g n) := by
      ext z
      rw [AddSubgroup.mem_closure_singleton, AddSubgroup.mem_zmultiples_iff]
    dsimp only [H]
    rw [hset, ← Set.singleton_union, AddSubgroup.closure_union, hsing]
  have hex_H : ∀ x : G, ∃ n : ℕ, x ∈ H (n + 1) := by
    intro x
    obtain ⟨m, rfl⟩ := hg x
    exact ⟨m, AddSubgroup.subset_closure ⟨m, Nat.lt_succ_self m, rfl⟩⟩
  let deg : G → ℕ := fun x ↦ Nat.find (hex_H x)
  have hdeg_mem : ∀ x : G, x ∈ H (deg x + 1) := fun x ↦ Nat.find_spec (hex_H x)
  have hdeg_notMem : ∀ x : G, x ≠ 0 → x ∉ H (deg x) := by
    intro x hx
    cases h0 : deg x with
    | zero => simpa [hH0] using hx
    | succ m => exact Nat.find_min (hex_H x) (by omega : m < deg x)
  have hdeg_eq : ∀ {x : G} {n : ℕ}, x ∈ H (n + 1) → x ∉ H n → deg x = n := by
    intro x n hn1 hn
    apply le_antisymm
    · exact Nat.find_min' (hex_H x) hn1
    · by_contra! hlt
      exact hn (hH_mono (Nat.add_one_le_iff.mpr hlt) (hdeg_mem x))
  let C : ℕ → Set G := fun n ↦ if n = 0 then {0} else {x : G | x ≠ 0 ∧ deg x = n - 1}
  have hC_disj : Pairwise (Disjoint on C) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · exact hij (hi0.trans hj0.symm)
    · simp only [C, hi0, ↓reduceIte, Set.mem_singleton_iff] at hxi
      simp only [C, hj0, ↓reduceIte, Set.mem_ofPred_eq] at hxj
      exact hxj.1 hxi
    · simp only [C, hi0, ↓reduceIte, Set.mem_ofPred_eq] at hxi
      simp only [C, hj0, ↓reduceIte, Set.mem_singleton_iff] at hxj
      exact hxi.1 hxj
    · simp only [C, hi0, ↓reduceIte, Set.mem_ofPred_eq] at hxi
      simp only [C, hj0, ↓reduceIte, Set.mem_ofPred_eq] at hxj
      exact hij (by omega)
  have hC_cov : (⋃ n : ℕ, C n) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [C, hx0]⟩
    · exact ⟨deg x + 1, by simp [C, hx0]⟩
  have hC0_not : C 0 ∉ u := by
    simp only [C, ↓reduceIte]
    exact Ultrafilter.compl_mem_iff_notMem.mp
      (compl_mem_of_finite_of_isFree hfree (Set.finite_singleton 0))
  by_cases hall : ∀ n : ℕ, C n ∉ u
  · obtain ⟨U₀, hU₀u, hU₀sub⟩ := hsel_part C hC_disj hC_cov hall
    let U₁ : Set G := U₀ \ {0}
    have hU₁u : U₁ ∈ u :=
      Filter.inter_mem hU₀u (compl_mem_of_finite_of_isFree hfree (Set.finite_singleton 0))
    have hU₁ne : U₁.Nonempty := Filter.nonempty_of_mem hU₁u
    obtain ⟨d, hd⟩ := exists_three_coloring_nonzero_double hU₁ne.some hU₁ne.some_mem.2
    have huniv3 : (⋃ i ∈ (Set.univ : Set (Fin 3)),
        {x ∈ U₁ | ∃ hx : x ≠ 0, d ⟨x, hx⟩ = i}) ∈ u := by
      refine Filter.mem_of_superset hU₁u fun x hxU₁ ↦ ?_
      have hx0 : x ≠ 0 := fun h0 ↦ hxU₁.2 h0
      exact Set.mem_iUnion₂.mpr ⟨d ⟨x, hx0⟩, Set.mem_univ _, ⟨hxU₁, hx0, rfl⟩⟩
    obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp huniv3
    refine not_schur_of_sum_free_mem hschur hi fun a ⟨haU₁, ha0, hda⟩ b ⟨hbU₁, hb0, hdb⟩
        ⟨habU₁, hab0, hdab⟩ ↦ ?_
    have hlt_contra : ∀ x y : G, x ∈ U₁ → x ≠ 0 → y ∈ U₁ → y ≠ 0 →
        x + y ∈ U₁ → x + y ≠ 0 → deg x < deg y → False := by
      intro x y hxU₁ hx0 hyU₁ hy0 hxyU₁ hxy0 hlt
      have hx_mem : x ∈ H (deg y) := hH_mono hlt (hdeg_mem x)
      have hxy_mem1 : x + y ∈ H (deg y + 1) :=
        H (deg y + 1) |>.add_mem (hH_mono (Nat.le_succ _) hx_mem) (hdeg_mem y)
      have hxy_notMem : x + y ∉ H (deg y) := fun hmem ↦
        hdeg_notMem y hy0 (by simpa using (H (deg y)).sub_mem hmem hx_mem)
      have hdeg_xy : deg (x + y) = deg y := hdeg_eq hxy_mem1 hxy_notMem
      have hsame : x + y = y := hU₀sub (deg y + 1)
        ⟨hxyU₁.1, by simp [C, hxy0, hdeg_xy]⟩ ⟨hyU₁.1, by simp [C, hy0]⟩
      exact hx0 (add_right_cancel (hsame.trans (zero_add y).symm))
    rcases lt_trichotomy (deg a) (deg b) with hlt | hEq | hgt
    · exact hlt_contra a b haU₁ ha0 hbU₁ hb0 habU₁ hab0 hlt
    · by_cases hab : a = b
      · subst hab
        exact hd a ha0 hab0 (hdab.trans hda.symm)
      · exact hab (hU₀sub (deg a + 1) ⟨haU₁.1, by simp [C, ha0]⟩ ⟨hbU₁.1, by simp [C, hb0, hEq]⟩)
    · exact hlt_contra b a hbU₁ hb0 haU₁ ha0 (add_comm a b ▸ habU₁) (add_comm a b ▸ hab0) hgt
  · push Not at hall
    obtain ⟨m, hm⟩ := hall
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hC0_not (h0 ▸ hm)
    let S : Set G := C (k + 1)
    have hSu : S ∈ u := hm
    have hS_sub : ∀ x ∈ S, x ∈ H (k + 1) ∧ x ∉ H k := by
      intro x hx
      simp only [S, C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hx
      exact ⟨hx.2 ▸ hdeg_mem x, hx.2 ▸ hdeg_notMem x hx.1⟩
    let Q := G ⧸ H k
    let mkQ : G →+ Q := QuotientAddGroup.mk' (H k)
    let q : Q := mkQ (g k)
    have hmap_H : (H (k + 1)).map mkQ = AddSubgroup.zmultiples q := by
      rw [hH_succ, AddSubgroup.map_sup]
      have hHk_ker : (H k).map mkQ = ⊥ := by
        ext z
        simp only [AddSubgroup.mem_map, AddSubgroup.mem_bot, mkQ]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (QuotientAddGroup.eq_zero_iff x).mpr hx
        · rintro rfl
          exact ⟨0, (H k).zero_mem, rfl⟩
      rw [hHk_ker, sup_bot_eq]
      ext z
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨t, map_zsmul mkQ t (g k)⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t • g k, ⟨t, rfl⟩, map_zsmul mkQ t (g k)⟩
    have hex_t : ∀ x : H (k + 1), ∃ t : ℤ, t • q = mkQ x.1 := by
      intro x
      have hmem : mkQ x.1 ∈ AddSubgroup.zmultiples q :=
        hmap_H ▸ AddSubgroup.mem_map_of_mem mkQ x.2
      exact AddSubgroup.mem_zmultiples_iff.mp hmem
    rcases eq_or_ne (addOrderOf q) 0 with hord0 | hord_ne0
    · let ψ : H (k + 1) →+ ℤ :=
        AddMonoidHom.mk' (fun x ↦ (hex_t x).choose) fun x y ↦ by
          have hsub : ((hex_t (x + y)).choose -
              ((hex_t x).choose + (hex_t y).choose)) • q = 0 := by
            rw [sub_zsmul, add_zsmul, (hex_t (x + y)).choose_spec,
              (hex_t x).choose_spec, (hex_t y).choose_spec]
            have hmk : mkQ (x.1 + y.1 : G) + -(mkQ x.1 + mkQ y.1) = 0 := by
              rw [mkQ.map_add, add_neg_cancel]
            exact hmk
          have hdvd := addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
          rw [hord0, Nat.cast_zero, zero_dvd_iff] at hdvd
          omega
      have hψ_ne : ∀ (x : G) (hx : x ∈ H (k + 1)), x ∉ H k → ψ ⟨x, hx⟩ ≠ 0 := by
        intro x hx hnot h0
        have hmk0 : mkQ x = 0 := by
          have hspec := (hex_t ⟨x, hx⟩).choose_spec
          change ψ ⟨x, hx⟩ • q = mkQ x at hspec
          rw [h0, zero_zsmul] at hspec
          exact hspec.symm
        exact hnot ((QuotientAddGroup.eq_zero_iff x).mp hmk0)
      let P : ℕ → Set G := fun n ↦
        if n = 0 then Sᶜ else
          {x : G | ∃ hx : x ∈ S, 2 ^ (n - 1) ≤ (ψ ⟨x, (hS_sub x hx).1⟩).natAbs ∧
            (ψ ⟨x, (hS_sub x hx).1⟩).natAbs < 2 ^ n}
      have hP_disj : Pairwise (Disjoint on P) := by
        suffices hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (P i) (P j) by
          intro i j hij
          rcases lt_trichotomy i j with h | rfl | h
          · exact hlt_disj h
          · exact absurd rfl hij
          · exact (hlt_disj h).symm
        intro i j hlt
        rw [Set.disjoint_left]
        intro x hxi hxj
        by_cases hi0 : i = 0
        · have hj0 : j ≠ 0 := by omega
          simp only [P, hi0, ↓reduceIte, Set.mem_compl_iff] at hxi
          simp only [P, hj0, ↓reduceIte, Set.mem_ofPred_eq] at hxj
          exact hxi hxj.choose
        · have hj0 : j ≠ 0 := by omega
          simp only [P, hi0, ↓reduceIte, Set.mem_ofPred_eq] at hxi
          simp only [P, hj0, ↓reduceIte, Set.mem_ofPred_eq] at hxj
          obtain ⟨_, _, hhi₁⟩ := hxi
          obtain ⟨_, hlo₂, _⟩ := hxj
          have h2 : 2 ^ i ≤ 2 ^ (j - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          omega
      have hP_cov : (⋃ n : ℕ, P n) = Set.univ := by
        refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
        by_cases hxS : x ∈ S
        · obtain ⟨hx1, hxk⟩ := hS_sub x hxS
          have hne0 : (ψ ⟨x, hx1⟩).natAbs ≠ 0 :=
            Int.natAbs_ne_zero.mpr (hψ_ne x hx1 hxk)
          let r := Nat.log 2 (ψ ⟨x, hx1⟩).natAbs
          refine ⟨r + 1, ?_⟩
          simp only [P, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          exact ⟨hxS, Nat.pow_log_le_self 2 hne0, Nat.lt_pow_succ_log_self (by decide) _⟩
        · exact ⟨0, by simp [P, hxS]⟩
      have hP_not : ∀ n : ℕ, P n ∉ u := by
        intro n hn
        by_cases hn0 : n = 0
        · subst hn0
          simp only [P, ↓reduceIte] at hn
          exact Ultrafilter.compl_notMem_iff.mpr hSu hn
        · simp only [P, hn0, ↓reduceIte] at hn
          refine not_schur_of_sum_free_mem hschur hn fun a ha b hb hab ↦ ?_
          obtain ⟨haS, halo, hahi⟩ := ha
          obtain ⟨hbS, hblo, hbhi⟩ := hb
          obtain ⟨habS, hablo, habhi⟩ := hab
          have hadd_eq : ψ ⟨a + b, (hS_sub (a + b) habS).1⟩ =
              ψ ⟨a, (hS_sub a haS).1⟩ + ψ ⟨b, (hS_sub b hbS).1⟩ :=
            ψ.map_add ⟨a, (hS_sub a haS).1⟩ ⟨b, (hS_sub b hbS).1⟩
          set va := ψ ⟨a, (hS_sub a haS).1⟩
          set vb := ψ ⟨b, (hS_sub b hbS).1⟩
          have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
            have h1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)).symm
            conv_lhs => rw [h1, pow_succ, mul_two]
          rw [hadd_eq] at hablo habhi
          rcases le_total 0 va with hva | hva <;> rcases le_total 0 vb with hvb | hvb
          · have : (va + vb).natAbs = va.natAbs + vb.natAbs := Int.natAbs_add_of_nonneg hva hvb
            omega
          · have : (va + vb).natAbs < max va.natAbs vb.natAbs := by omega
            omega
          · have : (va + vb).natAbs < max va.natAbs vb.natAbs := by omega
            omega
          · have : (va + vb).natAbs = va.natAbs + vb.natAbs :=
              Int.natAbs_add_of_nonpos hva hvb
            omega
      obtain ⟨U₀, hU₀u, hU₀sub⟩ := hsel_part P hP_disj hP_cov hP_not
      let U₁ : Set G := U₀ ∩ S
      have hU₁u : U₁ ∈ u := Filter.inter_mem hU₀u hSu
      have hU₁_part : U₁ ⊆ ⋃ q ∈ (Set.univ : Set (Bool × Bool)),
          {x ∈ U₁ | ∃ hx : x ∈ H (k + 1),
            (0 < ψ ⟨x, hx⟩) = q.1 ∧ (Nat.log 2 (ψ ⟨x, hx⟩).natAbs % 2 = 0) = q.2} := by
        intro x hx
        refine Set.mem_iUnion₂.mpr ⟨(decide (0 < ψ ⟨x, (hS_sub x hx.2).1⟩),
          decide (Nat.log 2 (ψ ⟨x, (hS_sub x hx.2).1⟩).natAbs % 2 = 0)),
          Set.mem_univ _, hx, (hS_sub x hx.2).1, ?_, ?_⟩ <;> simp
      obtain ⟨q2, _, hW₀⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp
        (Filter.mem_of_superset hU₁u hU₁_part)
      have hW₀ne : ({x ∈ U₁ | ∃ hx : x ∈ H (k + 1),
          (0 < ψ ⟨x, hx⟩) = q2.1 ∧
            (Nat.log 2 (ψ ⟨x, hx⟩).natAbs % 2 = 0) = q2.2} : Set G).Nonempty :=
        Filter.nonempty_of_mem hW₀
      have hW₀some_ne0 : hW₀ne.some ≠ 0 := by
        intro h0
        have hS0 := hW₀ne.some_mem.1.2
        simp only [S, C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hS0
        exact hS0.1 h0
      obtain ⟨d, hd⟩ := exists_three_coloring_nonzero_double hW₀ne.some hW₀some_ne0
      have hW₁_part : {x ∈ U₁ | ∃ hx : x ∈ H (k + 1),
          (0 < ψ ⟨x, hx⟩) = q2.1 ∧ (Nat.log 2 (ψ ⟨x, hx⟩).natAbs % 2 = 0) = q2.2} ⊆
          ⋃ c3 ∈ (Set.univ : Set (Fin 3)), {x ∈ U₁ | ∃ hx : x ∈ H (k + 1),
            (0 < ψ ⟨x, hx⟩) = q2.1 ∧ (Nat.log 2 (ψ ⟨x, hx⟩).natAbs % 2 = 0) = q2.2 ∧
            ∃ hx0 : x ≠ 0, d ⟨x, hx0⟩ = c3} := by
        rintro x ⟨hxU₁, hx1, hq1, hq2⟩
        have hx0 : x ≠ 0 := by
          have hS0 := hxU₁.2
          simp only [S, C, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hS0
          exact hS0.1
        exact Set.mem_iUnion₂.mpr
          ⟨d ⟨x, hx0⟩, Set.mem_univ _, ⟨hxU₁, hx1, hq1, hq2, hx0, rfl⟩⟩
      obtain ⟨c3, _, hW⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp
        (Filter.mem_of_superset hW₀ hW₁_part)
      refine not_schur_of_sum_free_mem hschur hW fun a ha b hb hab ↦ ?_
      obtain ⟨⟨haU₀, haS⟩, ha1, haq1, haq2, ha0, had⟩ := ha
      obtain ⟨⟨hbU₀, hbS⟩, hb1, hbq1, hbq2, hb0, hbd⟩ := hb
      obtain ⟨⟨habU₀, habS⟩, hab1, habq1, habq2, hab0, habd⟩ := hab
      have hlog_contra : ∀ (x y : G) (hxU₀ : x ∈ U₀) (hxS : x ∈ S) (hx1 : x ∈ H (k + 1))
          (hxq1 : (0 < ψ ⟨x, hx1⟩) = q2.1)
          (hxq2 : (Nat.log 2 (ψ ⟨x, hx1⟩).natAbs % 2 = 0) = q2.2) (hx0 : x ≠ 0)
          (hyU₀ : y ∈ U₀) (hyS : y ∈ S) (hy1 : y ∈ H (k + 1))
          (hyq1 : (0 < ψ ⟨y, hy1⟩) = q2.1)
          (hyq2 : (Nat.log 2 (ψ ⟨y, hy1⟩).natAbs % 2 = 0) = q2.2)
          (hxyU₀ : x + y ∈ U₀) (hxyS : x + y ∈ S) (hxy1 : x + y ∈ H (k + 1))
          (hxyq2 : (Nat.log 2 (ψ ⟨x + y, hxy1⟩).natAbs % 2 = 0) = q2.2),
          Nat.log 2 (ψ ⟨x, hx1⟩).natAbs < Nat.log 2 (ψ ⟨y, hy1⟩).natAbs → False := by
        intro x y _ hxS hx1 hxq1 hxq2 hx0 hyU₀ hyS hy1 hyq1 hyq2 hxyU₀ hxyS hxy1 hxyq2 hlt
        set rx := Nat.log 2 (ψ ⟨x, hx1⟩).natAbs
        set ry := Nat.log 2 (ψ ⟨y, hy1⟩).natAbs
        have hpar : rx % 2 = ry % 2 := by
          have hpar_iff : (rx % 2 = 0) ↔ (ry % 2 = 0) := by
            simpa [rx, ry] using hxq2.trans hyq2.symm
          omega
        have hr_step : rx + 2 ≤ ry := by omega
        have hx_abs_lt : (ψ ⟨x, hx1⟩).natAbs < 2 ^ (ry - 1) := by
          have h1 : (ψ ⟨x, hx1⟩).natAbs < 2 ^ (rx + 1) :=
            Nat.lt_pow_succ_log_self (by decide) _
          have h2 : 2 ^ (rx + 1) ≤ 2 ^ (ry - 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          exact h1.trans_le h2
        have hy_abs_ge : 2 ^ ry ≤ (ψ ⟨y, hy1⟩).natAbs :=
          Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr (hψ_ne y hy1 (hS_sub y hyS).2))
        have hy_abs_lt : (ψ ⟨y, hy1⟩).natAbs < 2 ^ (ry + 1) :=
          Nat.lt_pow_succ_log_self (by decide) _
        have hsign : (0 < ψ ⟨x, hx1⟩) ↔ (0 < ψ ⟨y, hy1⟩) := by
          simpa using hxq1.trans hyq1.symm
        have hadd_eq : ψ ⟨x + y, hxy1⟩ = ψ ⟨x, hx1⟩ + ψ ⟨y, hy1⟩ :=
          ψ.map_add ⟨x, hx1⟩ ⟨y, hy1⟩
        have hxy_abs_eq : (ψ ⟨x + y, hxy1⟩).natAbs =
            (ψ ⟨x, hx1⟩).natAbs + (ψ ⟨y, hy1⟩).natAbs := by
          rw [hadd_eq]
          rcases lt_trichotomy (ψ ⟨x, hx1⟩) 0 with hnx | hzx | hpx
          · have hny : ψ ⟨y, hy1⟩ < 0 := by
              by_contra! hpy
              rcases eq_or_lt_of_le hpy with hzy | hpy
              · exact hψ_ne y hy1 (hS_sub y hyS).2 hzy.symm
              · exact absurd (hsign.mpr hpy) (not_lt.mpr hnx.le)
            exact Int.natAbs_add_of_nonpos hnx.le hny.le
          · exact absurd hzx (hψ_ne x hx1 (hS_sub x hxS).2)
          · have hpy : 0 < ψ ⟨y, hy1⟩ := hsign.mp hpx
            exact Int.natAbs_add_of_nonneg hpx.le hpy.le
        have hpow_split : 2 ^ (ry + 1) + 2 ^ (ry - 1) < 2 ^ (ry + 2) := by
          have hr1 : ry = (ry - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ ry)).symm
          have hry_eq : 2 ^ ry = 2 * 2 ^ (ry - 1) := by
            conv_lhs => rw [hr1, pow_succ']
          calc 2 ^ (ry + 1) + 2 ^ (ry - 1)
              = 2 * 2 ^ ry + 2 ^ (ry - 1) := by rw [pow_succ']
            _ = 2 * (2 * 2 ^ (ry - 1)) + 2 ^ (ry - 1) := by rw [hry_eq]
            _ = 5 * 2 ^ (ry - 1) := by ring
            _ < 8 * 2 ^ (ry - 1) := by omega
            _ = 2 ^ (ry + 2) := by
              have h3 : ry + 2 = (ry - 1) + 3 := by omega
              rw [h3, pow_add]; ring
        have hxy_lo : 2 ^ ry ≤ (ψ ⟨x + y, hxy1⟩).natAbs := by omega
        have hxy_hi : (ψ ⟨x + y, hxy1⟩).natAbs < 2 ^ (ry + 2) := by omega
        set rxy := Nat.log 2 (ψ ⟨x + y, hxy1⟩).natAbs
        have hrxy_ge : ry ≤ rxy := Nat.le_log_of_pow_le (by decide) hxy_lo
        have hrxy_lt : rxy < ry + 2 := Nat.log_lt_of_lt_pow (by omega) hxy_hi
        have hrxy_par : rxy % 2 = ry % 2 := by
          have hrxy_iff : (rxy % 2 = 0) ↔ (ry % 2 = 0) := by
            simpa [rxy, ry] using hxyq2.trans hyq2.symm
          omega
        have hrxy_eq : rxy = ry := by omega
        have hxyP : x + y ∈ P (ry + 1) := by
          simp only [P, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel, ← hrxy_eq]
          exact ⟨hxyS, Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr (hψ_ne (x + y) hxy1
            (hS_sub (x + y) hxyS).2)), Nat.lt_pow_succ_log_self (by decide) _⟩
        have hyP : y ∈ P (ry + 1) := by
          simp only [P, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          exact ⟨hyS, hy_abs_ge, hy_abs_lt⟩
        have hsame := hU₀sub (ry + 1) ⟨hxyU₀, hxyP⟩ ⟨hyU₀, hyP⟩
        exact hx0 (add_right_cancel (hsame.trans (zero_add y).symm))
      rcases lt_trichotomy (Nat.log 2 (ψ ⟨a, ha1⟩).natAbs)
          (Nat.log 2 (ψ ⟨b, hb1⟩).natAbs) with hlt | hEq | hgt
      · exact hlog_contra a b haU₀ haS ha1 haq1 haq2 ha0 hbU₀ hbS hb1 hbq1 hbq2
          habU₀ habS hab1 habq2 hlt
      · by_cases heq : a = b
        · subst heq
          exact hd a ha0 hab0 (habd.trans had.symm)
        · set ra := Nat.log 2 (ψ ⟨a, ha1⟩).natAbs
          have haP : a ∈ P (ra + 1) := by
            simp only [P, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            exact ⟨haS,
              Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr (hψ_ne a ha1 (hS_sub a haS).2)),
              Nat.lt_pow_succ_log_self (by decide) _⟩
          have hbP : b ∈ P (ra + 1) := by
            simp only [P, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, ra, hEq]
            exact ⟨hbS,
              Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr (hψ_ne b hb1 (hS_sub b hbS).2)),
              Nat.lt_pow_succ_log_self (by decide) _⟩
          exact heq (hU₀sub (ra + 1) ⟨haU₀, haP⟩ ⟨hbU₀, hbP⟩)
      · have hbaq2 :
            (Nat.log 2 (ψ ⟨b + a, add_comm a b ▸ hab1⟩).natAbs % 2 = 0) = q2.2 :=
          (congrArg (fun z : H (k + 1) ↦ (Nat.log 2 (ψ z).natAbs % 2 = 0) = q2.2)
            (Subtype.ext (add_comm a b))).mp habq2
        exact hlog_contra b a hbU₀ hbS hb1 hbq1 hbq2 hb0 haU₀ haS ha1 haq1 haq2
          (add_comm a b ▸ habU₀) (add_comm a b ▸ habS) (add_comm a b ▸ hab1) hbaq2 hgt
    · set d := addOrderOf q
      have : NeZero d := ⟨hord_ne0⟩
      let ψ : H (k + 1) →+ ZMod d :=
        AddMonoidHom.mk' (fun x ↦ ((hex_t x).choose : ZMod d)) fun x y ↦ by
          have hsub : ((hex_t (x + y)).choose -
              ((hex_t x).choose + (hex_t y).choose)) • q = 0 := by
            rw [sub_zsmul, add_zsmul, (hex_t (x + y)).choose_spec,
              (hex_t x).choose_spec, (hex_t y).choose_spec]
            have hmk : mkQ (x.1 + y.1 : G) + -(mkQ x.1 + mkQ y.1) = 0 := by
              rw [mkQ.map_add, add_neg_cancel]
            exact hmk
          have hdvd : (d : ℤ) ∣ ((hex_t (x + y)).choose -
              ((hex_t x).choose + (hex_t y).choose)) :=
            addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
          have hcast0 : (((hex_t (x + y)).choose -
              ((hex_t x).choose + (hex_t y).choose) : ℤ) : ZMod d) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd
          push_cast at hcast0
          exact sub_eq_zero.mp hcast0
      have hψ_ne : ∀ (x : G) (hx : x ∈ H (k + 1)), x ∉ H k → ψ ⟨x, hx⟩ ≠ 0 := by
        intro x hx hnot h0
        have hdvd : (d : ℤ) ∣ (hex_t ⟨x, hx⟩).choose :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp h0
        have hz0 : (hex_t ⟨x, hx⟩).choose • q = 0 :=
          addOrderOf_dvd_iff_zsmul_eq_zero.mp hdvd
        have hmk0 : mkQ x = 0 := (hex_t ⟨x, hx⟩).choose_spec.symm.trans hz0
        exact hnot ((QuotientAddGroup.eq_zero_iff x).mp hmk0)
      have hS_part : S ⊆ ⋃ c ∈ (Set.univ : Set (ZMod d)),
          {x ∈ S | ∃ hx : x ∈ H (k + 1), ψ ⟨x, hx⟩ = c} :=
        fun x hxS ↦ Set.mem_iUnion₂.mpr
          ⟨ψ ⟨x, (hS_sub x hxS).1⟩, Set.mem_univ _, hxS, (hS_sub x hxS).1, rfl⟩
      obtain ⟨c₀, _, hc₀⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp
        (Filter.mem_of_superset hSu hS_part)
      refine not_schur_of_sum_free_mem hschur hc₀
        fun a ⟨haS, ha1, hac⟩ b ⟨hbS, hb1, hbc⟩ ⟨habS, hab1, habc⟩ ↦ ?_
      have hc₀_ne : c₀ ≠ 0 := hac ▸ hψ_ne a ha1 (hS_sub a haS).2
      have hsum : ψ ⟨a + b, hab1⟩ = ψ ⟨a, ha1⟩ + ψ ⟨b, hb1⟩ :=
        ψ.map_add ⟨a, ha1⟩ ⟨b, hb1⟩
      rw [hac, hbc, habc] at hsum
      exact hc₀_ne (add_right_cancel (hsum.symm.trans (zero_add c₀).symm))

/-- Multiplicative version of `IsAddSchur.not_isSelectiveOn`. -/
theorem IsSchur.not_isSelectiveOn {G : Type*} [CommGroup G] [Countable G]
    {u : Ultrafilter G} (hschur : u.IsSchur) : ¬ u.IsSelectiveOn := by
  let e : G ≃ Additive G :=
    ⟨Additive.ofMul, Additive.toMul, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hschur' : (u.map e).IsAddSchur := by
    rw [isAddSchur_iff]
    intro V hV
    obtain ⟨a, ha, b, hb, hab⟩ := isSchur_iff.mp hschur (e ⁻¹' V) (Ultrafilter.mem_map.mp hV)
    exact ⟨e a, ha, e b, hb, hab⟩
  have : Countable (Additive G) := e.symm.injective.countable
  intro hsel
  exact IsAddSchur.not_isSelectiveOn hschur'
    ((isSelectiveOn_map_equiv_iff e u).mpr hsel)

end Ultrafilter

end Obstructions

/-! ### Non-Vacuity Witnesses -/

section Witnesses

open scoped PaperLib.UltrafilterSemigroup

/-- Concrete positive and negative witnesses for Schur ultrafilters, infinitary Schur ultrafilters,
and P-point / selective obstructions on `ℤ`. -/
theorem Ultrafilter.exists_nontrivial_schurUltrafilter_witnesses :
    (∃ u : Ultrafilter ℤ, u ∈ Ultrafilter.freeAddInfinitarySchurUltrafilters ℤ ∧
      u ∈ Ultrafilter.freeAddSchurUltrafilters ℤ ∧ ¬ u.IsWeakPPoint ∧ ¬ u.IsPPointOn ∧
      ¬ u.IsSelectiveOn) ∧
    (¬ (pure (0 : ℤ) : Ultrafilter ℤ).IsFree ∧ (pure (0 : ℤ) : Ultrafilter ℤ).IsAddSchur) ∧
    (¬ (pure (1 : ℤ) : Ultrafilter ℤ).IsAddSchur) := by
  obtain ⟨q, hq_idem⟩ :=
    AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative (S := Ultrafilter ℕ+)
  have hq_rem : q ∈ Ultrafilter.remainderSet ℕ+ :=
    Ultrafilter.addMinimalIdeal_subset_remainderSet_of_isCancelAdd
      (AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hq_idem).1
  let f : ℕ+ → ℤ := fun n ↦ (n : ℤ)
  have hf_add : ∀ a b : ℕ+, f (a + b) = f a + f b := fun a b ↦ Int.natCast_add a b
  let u : Ultrafilter ℤ := q.map f
  have hf_inj : Function.Injective f := fun a b h ↦ PNat.coe_injective (Int.ofNat.inj h)
  have hu_free : u.IsFree := (Ultrafilter.isFree_iff u).mpr fun s hs ↦ by
    rw [Ultrafilter.mem_coe, Ultrafilter.mem_map]
    have hfin_pre : (f ⁻¹' sᶜ).Finite :=
      (Filter.mem_cofinite.mp hs).preimage hf_inj.injOn
    have hnot : f ⁻¹' sᶜ ∉ q :=
      Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hq_rem _ hfin_pre
    rw [Set.preimage_compl] at hnot
    exact Ultrafilter.compl_notMem_iff.mp hnot
  have hu_add : u + u = u := by
    ext A
    simp only [u, Ultrafilter.mem_add_iff_leftAddPreimageSet, Ultrafilter.mem_map]
    have hpre : {a : ℕ+ | Set.leftAddPreimageSet a (f ⁻¹' A) ∈ q} =
        f ⁻¹' {s : ℤ | f ⁻¹' Set.leftAddPreimageSet s A ∈ q} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have hset : Set.leftAddPreimageSet a (f ⁻¹' A) =
          f ⁻¹' Set.leftAddPreimageSet (f a) A := by
        ext b
        simp [Set.leftAddPreimageSet, hf_add a b]
      rw [hset]
    rw [← hpre]
    exact Ultrafilter.ext_iff.mp hq_idem.add_self (f ⁻¹' A)
  have hu_inf : u.IsAddInfinitarySchur :=
    Ultrafilter.isAddInfinitarySchur_of_add_self hu_add hu_free
  refine ⟨⟨u, Ultrafilter.mem_freeAddInfinitarySchurUltrafilters_iff.mpr ⟨hu_free, hu_inf⟩,
      Ultrafilter.mem_freeAddSchurUltrafilters_iff.mpr ⟨hu_free, hu_inf.isAddSchur⟩,
      Ultrafilter.not_isWeakPPoint_of_add_self hu_add hu_free, hu_inf.not_isPPointOn,
      hu_inf.isAddSchur.not_isSelectiveOn⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Ultrafilter.not_isFree_pure 0
  · rw [Ultrafilter.isAddSchur_iff]
    intro U hU
    rw [Ultrafilter.mem_pure] at hU
    exact ⟨0, hU, 0, hU, by simpa using hU⟩
  · rw [Ultrafilter.isAddSchur_iff]
    intro h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1 {1} (Ultrafilter.mem_pure.mpr rfl)
    rw [Set.mem_singleton_iff] at ha hb hab
    omega

end Witnesses
