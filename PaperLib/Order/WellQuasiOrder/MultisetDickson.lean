module

public import PaperLib.Order.WellQuasiOrder.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Order.Minimal
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.WellQuasiOrder

import Mathlib.Data.Set.Finite.Basic

/-!
# Dickson's Lemma for Finite-Alphabet Multisets

This module develops Dickson's Lemma and basic well-quasi-order and well-foundedness theory for
`Multiset α` under the submultiset partial order `≤`:

1. **Multiplicity order embedding**: `Multiset.countOrderEmbedding` embeds `Multiset α`
   order-isomorphically onto its image in `α → ℕ` via `m ↦ fun a ↦ m.count a`, accompanied by its
   unfolding equation `Multiset.countOrderEmbedding_def`, evaluation lemma
   `Multiset.countOrderEmbedding_apply`, and additive compatibility
   (`Multiset.countOrderEmbedding_zero`, `Multiset.countOrderEmbedding_add`).
2. **Dickson's Lemma for finite alphabets**: when `[Finite α]`, `Multiset α` is well-quasi-ordered
   (`Multiset.wellQuasiOrderedLE`, exposed as a theorem rather than a global instance), every
   sequence is good (`Multiset.isGoodSeq`, `Multiset.exists_le_of_seq`) and admits a monotone
   subsequence (`Multiset.exists_monotone_subseq`), every infinite subset contains a strictly
   comparable pair (`Multiset.exists_le_of_infinite`), and every `≤`-antichain is finite
   (`Multiset.finite_of_isAntichain`).
3. **Minimal finite bases and upper sets**: for any `S : Set (Multiset α)`, the set of `≤`-minimal
   elements of `S` is an antichain (`Multiset.isAntichain_setOf_minimal`), hence finite when
   `[Finite α]` (`Multiset.finite_setOf_minimal`), yielding Dickson's finite minimal basis theorem
   (`Multiset.exists_finite_minimal_basis`, `Multiset.exists_finite_antichain_basis`) and finite
   generation of upper sets (`Multiset.isUpperSet_iff_exists_finset_iUnion_Ici`).
4. **Monotonicity and strict submultiset well-foundedness**: strict decrease under subtraction
   (`Multiset.sub_lt_self_iff`, `Multiset.sub_lt_self_of_nonempty`), additive decomposition of
   strict inclusion (`Multiset.lt_iff_exists_add_ne_zero`), and well-foundedness of `<`
   (`Multiset.strictSubmultiset_wellFounded`).
5. **Non-vacuity and sharpness witnesses**: an explicit 3-element `≤`-antichain in
   `Multiset (Fin 2)` (`Multiset.exists_nontrivial_dickson_antichain`), together with the infinite
   antichain `fun n : ℕ ↦ ({n} : Multiset ℕ)` (`Multiset.isAntichain_range_singleton_nat`,
   `Multiset.exists_infinite_antichain_nat`, `Multiset.not_isGoodSeq_singleton_nat`,
   `Multiset.not_wellQuasiOrderedLE_nat`) proving that `[Finite α]` cannot be dropped.

## Main declarations

- `Multiset.countOrderEmbedding`, `Multiset.countOrderEmbedding_def`,
  `Multiset.countOrderEmbedding_apply`, `Multiset.countOrderEmbedding_zero`,
  `Multiset.countOrderEmbedding_add`: multiplicity order embedding into `α → ℕ` and API.
- `Multiset.wellQuasiOrderedLE`, `Multiset.isGoodSeq`, `Multiset.exists_le_of_seq`,
  `Multiset.exists_monotone_subseq`, `Multiset.exists_le_of_infinite`,
  `Multiset.finite_of_isAntichain`: Dickson's Lemma for `Multiset α` over finite alphabets.
- `Multiset.isAntichain_setOf_minimal`, `Multiset.finite_setOf_minimal`,
  `Multiset.exists_finite_minimal_basis`, `Multiset.exists_finite_antichain_basis`,
  `Multiset.isUpperSet_iff_exists_finset_iUnion_Ici`: Dickson's finite minimal basis theorem.
- `Multiset.sub_lt_self_iff`, `Multiset.sub_lt_self_of_nonempty`,
  `Multiset.lt_iff_exists_add_ne_zero`, `Multiset.strictSubmultiset_wellFounded`: monotonicity
  and well-foundedness helpers.
- `Multiset.exists_nontrivial_dickson_antichain`, `Multiset.isAntichain_range_singleton_nat`,
  `Multiset.exists_infinite_antichain_nat`, `Multiset.not_isGoodSeq_singleton_nat`,
  `Multiset.not_wellQuasiOrderedLE_nat`: finite antichain and infinite-alphabet counterexample.
-/

public section

namespace Multiset

section CountEmbedding

/-- The canonical order embedding of `Multiset α` into `α → ℕ`, sending a multiset `m` to its
multiplicity function `a ↦ m.count a`. -/
noncomputable def countOrderEmbedding (α : Type*) : Multiset α ↪o (α → ℕ) := by
  classical
  exact
    { toFun := fun m a ↦ m.count a
      inj' := fun _ _ h ↦ Multiset.ext.mpr fun a ↦ congr_fun h a
      map_rel_iff' := fun {s t} ↦ by
        change (∀ a, s.count a ≤ t.count a) ↔ s ≤ t
        exact Multiset.le_iff_count.symm }

/-- Definitional unfolding of `Multiset.countOrderEmbedding α` as the multiplicity map
`fun m a ↦ m.count a`. -/
theorem countOrderEmbedding_def (α : Type*) [DecidableEq α] :
    ⇑(countOrderEmbedding α) = fun m a ↦ m.count a := by
  classical
  ext m a
  have h : (Classical.decEq α) = ‹DecidableEq α› := Subsingleton.elim _ _
  change @Multiset.count α (Classical.decEq α) a m = m.count a
  rw [h]

/-- Coordinate evaluation of `Multiset.countOrderEmbedding α m` at `a : α`. -/
@[simp, grind =]
theorem countOrderEmbedding_apply {α : Type*} [DecidableEq α] (m : Multiset α) (a : α) :
    countOrderEmbedding α m a = m.count a := by
  rw [countOrderEmbedding_def]

/-- `Multiset.countOrderEmbedding α` maps the empty multiset `0` to the zero function `0`. -/
@[simp]
theorem countOrderEmbedding_zero (α : Type*) : countOrderEmbedding α 0 = 0 := by
  classical
  ext a
  simp

/-- `Multiset.countOrderEmbedding α` sends multiset addition to pointwise addition in `α → ℕ`. -/
@[simp]
theorem countOrderEmbedding_add {α : Type*} (s t : Multiset α) :
    countOrderEmbedding α (s + t) = countOrderEmbedding α s + countOrderEmbedding α t := by
  classical
  ext a
  simp

end CountEmbedding

section DicksonsLemma

variable {α : Type*}

/-- **Dickson's Lemma for finite-alphabet multisets**: whenever `α` is finite, `Multiset α` is
well-quasi-ordered under the submultiset partial order `≤`. Exposed as a theorem rather than a
global instance. -/
theorem wellQuasiOrderedLE [Finite α] : WellQuasiOrderedLE (Multiset α) :=
  (countOrderEmbedding α).wellQuasiOrderedLE

/-- Every sequence `f : ℕ → Multiset α` over a finite alphabet `α` is good. -/
theorem isGoodSeq [Finite α] (f : ℕ → Multiset α) : Order.IsGoodSeq f :=
  @Order.IsGoodSeq.of_wellQuasiOrderedLE (Multiset α) _ wellQuasiOrderedLE f

/-- Every sequence `f : ℕ → Multiset α` over a finite alphabet `α` admits indices `i < j` with
`f i ≤ f j`. -/
theorem exists_le_of_seq [Finite α] (f : ℕ → Multiset α) :
    ∃ i j : ℕ, i < j ∧ f i ≤ f j :=
  Order.isGoodSeq_iff.mp (isGoodSeq f)

/-- Every sequence `f : ℕ → Multiset α` over a finite alphabet `α` admits a `≤`-monotone
subsequence `f ∘ g` indexed by an order embedding `g : ℕ ↪o ℕ`. -/
theorem exists_monotone_subseq [Finite α] (f : ℕ → Multiset α) :
    ∃ g : ℕ ↪o ℕ, ∀ m n : ℕ, m ≤ n → f (g m) ≤ f (g n) :=
  @WellQuasiOrdered.exists_monotone_subseq (Multiset α) (· ≤ ·) _
    wellQuasiOrderedLE.wqo f

/-- Every infinite set `S : Set (Multiset α)` over a finite alphabet `α` contains distinct
comparable elements `s ≤ t`. -/
theorem exists_le_of_infinite [Finite α] {S : Set (Multiset α)} (hS : S.Infinite) :
    ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ s ≤ t := by
  let e : ℕ ↪ S := hS.natEmbedding S
  obtain ⟨i, j, hij, hle⟩ := exists_le_of_seq (fun n ↦ (e n : Multiset α))
  exact ⟨e i, (e i).2, e j, (e j).2,
    fun heq ↦ hij.ne (e.injective (Subtype.ext heq)), hle⟩

/-- Every `≤`-antichain of multisets over a finite alphabet `α` is finite. -/
theorem finite_of_isAntichain [Finite α] {S : Set (Multiset α)}
    (hS : IsAntichain (· ≤ ·) S) : S.Finite :=
  @WellQuasiOrderedLE.finite_of_isAntichain (Multiset α) _ wellQuasiOrderedLE S hS

end DicksonsLemma

section MinimalBasis

variable {α : Type*}

/-- For any set `S : Set (Multiset α)`, its `≤`-minimal elements form an antichain under
`(· ≤ ·)`. -/
theorem isAntichain_setOf_minimal (S : Set (Multiset α)) :
    IsAntichain (· ≤ ·) {b : Multiset α | Minimal (· ∈ S) b} := by
  intro b₁ hb₁ b₂ hb₂ hne hle
  exact hne (hb₂.eq_of_le hb₁.prop hle)

/-- For any set `S : Set (Multiset α)` over a finite alphabet `α`, the set of `≤`-minimal
elements of `S` is finite. -/
theorem finite_setOf_minimal [Finite α] (S : Set (Multiset α)) :
    {b : Multiset α | Minimal (· ∈ S) b}.Finite :=
  finite_of_isAntichain (isAntichain_setOf_minimal S)

/-- **Dickson's minimal finite basis theorem (antichain form)**: every set `S : Set (Multiset α)`
over a finite alphabet `α` admits a finite antichain `B : Finset (Multiset α)` contained in `S`
such that every `s ∈ S` lies above some `b ∈ B`. -/
theorem exists_finite_antichain_basis [Finite α] (S : Set (Multiset α)) :
    ∃ B : Finset (Multiset α),
      (↑B : Set (Multiset α)) ⊆ S ∧
      IsAntichain (· ≤ ·) (↑B : Set (Multiset α)) ∧
      ∀ s ∈ S, ∃ b ∈ B, b ≤ s := by
  have hfin := finite_setOf_minimal S
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · intro b hb
    rw [Finset.mem_coe, hfin.mem_toFinset] at hb
    exact hb.prop
  · rw [hfin.coe_toFinset]
    exact isAntichain_setOf_minimal S
  · intro s hs
    obtain ⟨b, hbs, hbmin⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ S) s hs
    exact ⟨b, hfin.mem_toFinset.mpr hbmin, hbs⟩

/-- **Dickson's minimal finite basis theorem**: every set `S : Set (Multiset α)` over a finite
alphabet `α` admits a finite subset `B : Finset (Multiset α)` contained in `S` such that every
`s ∈ S` satisfies `b ≤ s` for some `b ∈ B`. -/
theorem exists_finite_minimal_basis [Finite α] (S : Set (Multiset α)) :
    ∃ B : Finset (Multiset α), (↑B : Set (Multiset α)) ⊆ S ∧ ∀ s ∈ S, ∃ b ∈ B, b ≤ s := by
  obtain ⟨B, hsub, _, hbasis⟩ := exists_finite_antichain_basis S
  exact ⟨B, hsub, hbasis⟩

/-- Over a finite alphabet `α`, a subset `S : Set (Multiset α)` is an upper set if and only if it
is a finite union of principal upper cones `Set.Ici b`. -/
theorem isUpperSet_iff_exists_finset_iUnion_Ici [Finite α] {S : Set (Multiset α)} :
    IsUpperSet S ↔ ∃ B : Finset (Multiset α), S = ⋃ b ∈ B, Set.Ici b := by
  constructor
  · intro hS
    obtain ⟨B, hsub, hbasis⟩ := exists_finite_minimal_basis S
    refine ⟨B, Set.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
    · obtain ⟨b, hbB, hbs⟩ := hbasis s hs
      exact Set.mem_iUnion₂.mpr ⟨b, hbB, hbs⟩
    · obtain ⟨b, hbB, hbs⟩ := Set.mem_iUnion₂.mp hs
      exact hS hbs (hsub hbB)
  · rintro ⟨B, rfl⟩
    exact isUpperSet_iUnion₂ fun b _ ↦ IsUpperSet.Ici b

end MinimalBasis

section MonotonicityHelpers

variable {α : Type*}

/-- For multisets `s, t : Multiset α`, `s - t < s` holds if and only if `s` and `t` share at
least one element. -/
theorem sub_lt_self_iff [DecidableEq α] {s t : Multiset α} :
    s - t < s ↔ ∃ a ∈ s, a ∈ t := by
  rw [lt_iff_le_and_ne, and_iff_right (Multiset.sub_le_self s t), ne_eq, Multiset.ext]
  push Not
  constructor
  · rintro ⟨a, hne⟩
    have hlt : (s - t).count a < s.count a :=
      lt_of_le_of_ne (Multiset.count_le_of_le a (Multiset.sub_le_self s t)) hne
    rw [count_sub] at hlt
    refine ⟨a, count_pos.mp (by omega), count_pos.mp ?_⟩
    by_contra h0
    have hcount0 : t.count a = 0 := by omega
    rw [hcount0, Nat.sub_zero] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨a, has, hat⟩
    refine ⟨a, ?_⟩
    rw [count_sub]
    have hs : 0 < s.count a := count_pos.mpr has
    have ht : 0 < t.count a := count_pos.mpr hat
    omega

/-- Subtracting a nonzero submultiset `t ≤ s` strictly decreases `s`. -/
theorem sub_lt_self_of_nonempty [DecidableEq α] {s t : Multiset α} (hts : t ≤ s)
    (ht : t ≠ 0) : s - t < s := by
  obtain ⟨a, hat⟩ := exists_mem_of_ne_zero ht
  exact sub_lt_self_iff.mpr ⟨a, mem_of_le hts hat, hat⟩

/-- Additive characterization of strict submultiset inclusion: `s < t` if and only if
`t = s + u` for some nonzero multiset `u`. -/
theorem lt_iff_exists_add_ne_zero {s t : Multiset α} :
    s < t ↔ ∃ u : Multiset α, u ≠ 0 ∧ t = s + u := by
  constructor
  · intro hst
    obtain ⟨u, rfl⟩ := le_iff_exists_add.mp hst.le
    refine ⟨u, ?_, rfl⟩
    rintro rfl
    rw [Multiset.add_zero] at hst
    exact lt_irrefl _ hst
  · rintro ⟨u, hu, rfl⟩
    refine lt_of_le_of_ne (le_add_right s u) ?_
    intro heq
    have hcard : card s = card (s + u) := congr_arg card heq
    rw [card_add] at hcard
    have hzero : card u = 0 := by omega
    exact hu (card_eq_zero.mp hzero)

/-- The strict submultiset relation `(· < ·)` on `Multiset α` is well-founded for any type `α`. -/
theorem strictSubmultiset_wellFounded (α : Type*) :
    WellFounded (· < · : Multiset α → Multiset α → Prop) :=
  Subrelation.wf (fun {_ _} h ↦ card_lt_card h) (measure card).wf

end MonotonicityHelpers

section Witnesses

private theorem card_fin_two_pair_antichain_aux :
    ({({0, 0} : Multiset (Fin 2)), {0, 1}, {1, 1}} : Finset (Multiset (Fin 2))).card = 3 ∧
      IsAntichain (· ≤ ·)
        (↑({({0, 0} : Multiset (Fin 2)), {0, 1}, {1, 1}} :
          Finset (Multiset (Fin 2))) : Set (Multiset (Fin 2))) := by
  let A : Finset (Multiset (Fin 2)) := {({0, 0} : Multiset (Fin 2)), {0, 1}, {1, 1}}
  have hcard : A.card = 3 := by decide
  have hanti : IsAntichain (· ≤ ·) (↑A : Set (Multiset (Fin 2))) := by
    intro x hx y hy hne hle
    have hcard_eq : x.card = y.card := by
      simp only [Finset.mem_coe, A, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rfl
    exact hne (eq_of_le_of_card_le hle hcard_eq.ge)
  exact ⟨hcard, hanti⟩

/-- **Non-vacuity witness for Dickson's Lemma**: over the finite nontrivial alphabet `Fin 2`,
the three-element set `{{0, 0}, {0, 1}, {1, 1}}` forms a nontrivial `≤`-antichain. -/
theorem exists_nontrivial_dickson_antichain :
    ∃ (α : Type) (_ : Finite α) (_ : Nontrivial α) (A : Finset (Multiset α)),
      A.card = 3 ∧ IsAntichain (· ≤ ·) (↑A : Set (Multiset α)) :=
  ⟨Fin 2, inferInstance, inferInstance, {({0, 0} : Multiset (Fin 2)), {0, 1}, {1, 1}},
    card_fin_two_pair_antichain_aux⟩

/-- Over `ℕ`, the range of singleton multisets `{n}` is a `≤`-antichain. -/
theorem isAntichain_range_singleton_nat :
    IsAntichain (· ≤ ·) (Set.range fun n : ℕ ↦ ({n} : Multiset ℕ)) := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne hle
  have hm : m ∈ ({n} : Multiset ℕ) := mem_of_le hle (mem_singleton_self m)
  rw [mem_singleton] at hm
  exact hne (congr_arg (fun k : ℕ ↦ ({k} : Multiset ℕ)) hm)

/-- **Sharpness witness (`[Finite α]` cannot be dropped)**: `Set.range (fun n : ℕ ↦ ({n} :
Multiset ℕ))` is an infinite `≤`-antichain in `Multiset ℕ`. -/
theorem exists_infinite_antichain_nat :
    ∃ S : Set (Multiset ℕ), S.Infinite ∧ IsAntichain (· ≤ ·) S := by
  refine ⟨Set.range fun n : ℕ ↦ ({n} : Multiset ℕ), ?_, isAntichain_range_singleton_nat⟩
  refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
  have hm : m ∈ ({n} : Multiset ℕ) := hmn ▸ mem_singleton_self m
  exact mem_singleton.mp hm

/-- Over `ℕ`, the singleton sequence `n ↦ {n}` is not good. -/
theorem not_isGoodSeq_singleton_nat :
    ¬ Order.IsGoodSeq (fun n : ℕ ↦ ({n} : Multiset ℕ)) := by
  rintro ⟨i, j, hij, hle⟩
  have hi : i ∈ ({j} : Multiset ℕ) := mem_of_le hle (mem_singleton_self i)
  rw [mem_singleton] at hi
  exact hij.ne hi

/-- **Sharpness witness**: `Multiset ℕ` is not well-quasi-ordered under `≤`. -/
theorem not_wellQuasiOrderedLE_nat : ¬ WellQuasiOrderedLE (Multiset ℕ) := by
  intro h
  exact not_isGoodSeq_singleton_nat (@Order.IsGoodSeq.of_wellQuasiOrderedLE (Multiset ℕ) _ h _)

end Witnesses

end Multiset
