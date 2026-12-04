module

public import PaperLib.Combinatorics.Additive.ShapleyFolkman
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sumset Size Races, Order Normalization, and Discrete Realizations

This module formalizes order normalization of finite tuples, interval and iterated sumset calculus
for `Finset` and `Set`, and three discrete sumset-size realization theorems:

1. **Order normalization (`Tuple.orderNorm`)**:
   Each finite tuple `u : Fin n → α` into a linear order `α` is normalized to the rank tuple
   `i ↦ #{v ∈ Finset.univ.image u | v ≤ u i}`, preserving weak, strict, and equality relations
   between coordinates, invariant under strictly monotone reparametrizations, positive left scaling,
   and right translation, with concrete 6-tuple evaluations.
2. **Interval and iterated sumset calculus (`Finset` and `Set`)**:
   Exact sumset and `j`-fold iterated sumset formulas for integer intervals `Finset.Icc a b`,
   binomial-style expansion `j • (A ∪ B)` for unions, the middle-third hole-filling lemma
   `Finset.nsmul_Icc_sdiff_eq`, order-interval sumset and `Set.sumsetNsmul` formulas, union,
   translation, and scaling rules for `Set.sumsetNsmul`, openness under `Set.sumsetNsmul`, and
   null-measurability of `Set.Icc 0 L + S` on `ℝ`.
3. **Discrete sumset-size race theorems (`Finset`)**:
   - **Fox–Kravitz–Zhang (`Finset.exists_card_nsmul_sub_eq`)**: realizing arbitrary prescribed
     adjacent cardinality differences `(#(h • A i) : ℤ) - (#(h • A (i + 1)) : ℤ) = m i h` across
     `1 ≤ h ≤ H`.
   - **Péringuey–de Roton (`Finset.exists_oscillating_card_nsmul`)**: constructing equal-size sets
     `A, B ⊆ ℤ` whose iterated sumset cardinalities alternate strictly in inequality direction
     across `m` strictly increasing multiplicities.
   - **Kravitz (`Finset.exists_orderNorm_card_nsmul_eq`,
     `Finset.exists_orderNorm_card_nsmul_eq_nat`)**:
     realizing any prescribed sequence of order-normalized cardinality profiles `u 1, ..., u H`
     followed by a prescribed eventual asymptotic profile `uInf` for all `h > H`.

## Main declarations

* `Tuple.orderNorm`, `Tuple.orderNorm_def`, `Tuple.orderNorm_apply`, `Tuple.orderNorm_pos`,
  `Tuple.orderNorm_le_card`, `Tuple.orderNorm_le_iff`, `Tuple.orderNorm_lt_iff`,
  `Tuple.orderNorm_eq_iff`, `Tuple.orderNorm_eq_orderNorm_iff`,
  `Tuple.orderNorm_comp_of_strictMono`, `Tuple.orderNorm_comp_of_strictMonoOn`,
  `Tuple.orderNorm_mul_left_of_pos`, `Tuple.orderNorm_add_right`,
  `Tuple.orderNorm_concrete_examples`: order normalization and its invariance API.
* `Finset.Icc_add_Icc_int`, `Finset.nsmul_Icc_int`, `Finset.nsmul_union_eq_biUnion`,
  `Finset.nsmul_Icc_sdiff_eq`: discrete interval and union iterated-sumset identities.
* `Set.Icc_add_Icc_of_le`, `Set.sumsetNsmul_Icc`, `Set.sumsetNsmul_union`,
  `Set.sumsetNsmul_vadd`, `Set.smul_sumsetNsmul`, `Set.sumsetNsmul_mono_of_zero_mem`,
  `Set.isOpen_sumsetNsmul`, `Set.Icc_add_nullMeasurableSet_real`: ordered, topological, and
  measure-theoretic iterated-sumset calculus.
* `Finset.card_zero_nsmul_eq_one`, `Finset.exists_card_nsmul_sub_eq`,
  `Finset.exists_card_nsmul_sub_eq_witness`, `Finset.exists_oscillating_card_nsmul`,
  `Finset.exists_orderNorm_card_nsmul_eq`, `Finset.exists_orderNorm_card_nsmul_eq_nat`:
  discrete sumset-size race realization theorems and non-vacuity witness.
-/

@[expose] public section

open Finset
open scoped Pointwise

/-! ### Order normalization of finite tuples -/

namespace Tuple

section OrderNorm

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- The order normalization of a finite tuple `u : Fin n → α`, assigning to each index `i` the
rank of `u i` among the distinct values of `u` (starting at `1`). -/
def orderNorm (u : Fin n → α) : Fin n → ℕ :=
  fun i ↦ ((Finset.univ.image u).filter (· ≤ u i)).card

theorem orderNorm_def (u : Fin n → α) :
    orderNorm u = fun i ↦ ((Finset.univ.image u).filter (· ≤ u i)).card :=
  rfl

theorem orderNorm_apply (u : Fin n → α) (i : Fin n) :
    orderNorm u i = ((Finset.univ.image u).filter (· ≤ u i)).card :=
  rfl

@[simp]
theorem orderNorm_pos (u : Fin n → α) (i : Fin n) : 0 < orderNorm u i := by
  rw [orderNorm_apply]
  exact Finset.card_pos.mpr ⟨u i, Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), le_rfl⟩⟩

theorem orderNorm_le_card (u : Fin n → α) (i : Fin n) :
    orderNorm u i ≤ (Finset.univ.image u).card := by
  rw [orderNorm_apply]
  exact Finset.card_filter_le _ _

@[simp]
theorem orderNorm_le_iff {u : Fin n → α} {i j : Fin n} :
    orderNorm u i ≤ orderNorm u j ↔ u i ≤ u j := by
  rw [orderNorm_apply, orderNorm_apply]
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have hss : (Finset.univ.image u).filter (· ≤ u j) ⊂
        (Finset.univ.image u).filter (· ≤ u i) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, hv.2.trans hlt.le⟩
      · have hmem : u i ∈ (Finset.univ.image u).filter (· ≤ u i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ i), le_rfl⟩
        rw [← heq, Finset.mem_filter] at hmem
        exact (not_le_of_gt hlt) hmem.2
    have hlt_card := Finset.card_lt_card hss
    omega
  · intro hij
    refine Finset.card_le_card fun v hv ↦ ?_
    simp only [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, hv.2.trans hij⟩

@[simp]
theorem orderNorm_lt_iff {u : Fin n → α} {i j : Fin n} :
    orderNorm u i < orderNorm u j ↔ u i < u j := by
  rw [← not_le, ← not_le, orderNorm_le_iff]

@[simp]
theorem orderNorm_eq_iff {u : Fin n → α} {i j : Fin n} :
    orderNorm u i = orderNorm u j ↔ u i = u j := by
  rw [le_antisymm_iff, le_antisymm_iff, orderNorm_le_iff, orderNorm_le_iff]

/-- Two tuples (possibly with values in different linear orders) have equal order normalizations
if and only if they induce the same coordinatewise `≤` preorder on `Fin n`. -/
theorem orderNorm_eq_orderNorm_iff {β : Type*} [LinearOrder β] (u : Fin n → α) (v : Fin n → β) :
    orderNorm u = orderNorm v ↔ ∀ i j : Fin n, (u i ≤ u j ↔ v i ≤ v j) := by
  classical
  constructor
  · intro h i j
    rw [← orderNorm_le_iff (u := u), ← orderNorm_le_iff (u := v), h]
  · intro h
    ext i
    rw [orderNorm_apply, orderNorm_apply]
    have hex : ∀ w ∈ (Finset.univ.image u).filter (· ≤ u i), ∃ k : Fin n, u k = w := fun w hw ↦
      let ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1; ⟨k, hk⟩
    refine Finset.card_bij (fun w hw ↦ v (Classical.choose (hex w hw))) ?_ ?_ ?_
    · intro w hw
      have hk := Classical.choose_spec (hex w hw)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v (Finset.mem_univ _),
        (h _ i).mp (hk.symm ▸ (Finset.mem_filter.mp hw).2)⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [← Classical.choose_spec (hex w₁ hw₁), ← Classical.choose_spec (hex w₂ hw₂)]
      exact le_antisymm ((h _ _).mpr heq.le) ((h _ _).mpr heq.symm.le)
    · intro z hz
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
      have hmem : u k ∈ (Finset.univ.image u).filter (· ≤ u i) := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem u (Finset.mem_univ k), (h k i).mpr (Finset.mem_filter.mp hz).2⟩
      have hk := Classical.choose_spec (hex (u k) hmem)
      exact ⟨u k, hmem, le_antisymm ((h _ k).mp hk.le) ((h k _).mp hk.symm.le)⟩

theorem orderNorm_comp_of_strictMonoOn {β : Type*} [LinearOrder β] {f : α → β} {s : Set α}
    (hf : StrictMonoOn f s) {u : Fin n → α} (hu : ∀ i, u i ∈ s) :
    orderNorm (f ∘ u) = orderNorm u :=
  (orderNorm_eq_orderNorm_iff (f ∘ u) u).mpr fun i j ↦ hf.le_iff_le (hu i) (hu j)

theorem orderNorm_comp_of_strictMono {β : Type*} [LinearOrder β] {f : α → β}
    (hf : StrictMono f) (u : Fin n → α) :
    orderNorm (f ∘ u) = orderNorm u :=
  orderNorm_comp_of_strictMonoOn (hf.strictMonoOn Set.univ) fun _ ↦ Set.mem_univ _

end OrderNorm

theorem orderNorm_mul_left_of_pos {n : ℕ} {α : Type*} [Mul α] [Zero α] [LinearOrder α]
    [PosMulStrictMono α] {c : α} (hc : 0 < c) (u : Fin n → α) :
    orderNorm (fun i ↦ c * u i) = orderNorm u :=
  orderNorm_comp_of_strictMono (fun _ _ h ↦ mul_lt_mul_of_pos_left h hc) u

theorem orderNorm_add_right {n : ℕ} {α : Type*} [Add α] [LinearOrder α] [AddRightStrictMono α]
    (u : Fin n → α) (c : α) :
    orderNorm (fun i ↦ u i + c) = orderNorm u :=
  orderNorm_comp_of_strictMono (fun _ _ h ↦ add_lt_add_left h c) u

/-- Concrete 6-tuple verification of `Tuple.orderNorm` on the four benchmark tuples. -/
theorem orderNorm_concrete_examples :
    orderNorm ![(1 : ℤ), 2, 3, 4, 5, 6] = ![1, 2, 3, 4, 5, 6] ∧
    orderNorm ![(-2 : ℤ), 13, 11, 0, 22, 4] = ![1, 5, 4, 2, 6, 3] ∧
    orderNorm ![(7 : ℤ), 3, 2, 9, 3, 5] = ![4, 2, 1, 5, 2, 3] ∧
    orderNorm ![(9 : ℤ), 7, 8, 9, 7, 8] = ![3, 1, 2, 3, 1, 2] := by
  decide

end Tuple

/-! ### Interval and iterated sumset calculus (`Finset` and `Set`) -/

namespace Finset

/-- Exact formula for the pointwise sumset of two nonempty integer intervals `Finset.Icc`. -/
theorem Icc_add_Icc_int {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  ext z
  simp only [mem_add, mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    omega
  · rintro ⟨hac, hbd⟩
    by_cases hbc : z ≤ b + c
    · exact ⟨z - c, ⟨by omega, by omega⟩, c, ⟨le_rfl, hcd⟩, by omega⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by omega, by omega⟩, by omega⟩

/-- Exact formula for the `j`-fold pointwise sumset of a nonempty integer interval when `1 ≤ j`. -/
theorem nsmul_Icc_int {a b : ℤ} (hab : a ≤ b) {j : ℕ} (hj : 1 ≤ j) :
    j • Icc a b = Icc ((j : ℤ) * a) ((j : ℤ) * b) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hka : (k : ℤ) * a ≤ (k : ℤ) * b :=
      mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg k)
    rw [succ_nsmul, ih, Icc_add_Icc_int hka hab]
    congr 1 <;> push_cast <;> ring

/-- Binomial-index union formula for the `j`-fold iterated sumset of a binary union `A ∪ B`. -/
theorem nsmul_union_eq_biUnion {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (j : ℕ) (A B : Finset G) :
    j • (A ∪ B) = (Finset.range (j + 1)).biUnion fun k ↦ (j - k) • A + k • B := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ih, add_union]
    ext x
    simp only [mem_union, mem_add, mem_biUnion, mem_range]
    constructor
    · rintro (⟨y, ⟨k, hk, hy⟩, a, ha, rfl⟩ | ⟨y, ⟨k, hk, hy⟩, b, hb, rfl⟩)
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k, Nat.lt_succ_of_lt hk, u + a, ?_, v, hv, by ac_rfl⟩
        rw [show j + 1 - k = (j - k) + 1 by omega, succ_nsmul]
        exact add_mem_add hu ha
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k + 1, Nat.succ_lt_succ hk, u, ?_, v + b, ?_, by ac_rfl⟩
        · rwa [show j + 1 - (k + 1) = j - k by omega]
        · rw [succ_nsmul]
          exact add_mem_add hv hb
    · rintro ⟨k, hk, u, hu, v, hv, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · left
        rw [Nat.sub_zero, succ_nsmul] at hu
        obtain ⟨u', hu', a, ha, rfl⟩ := mem_add.mp hu
        refine ⟨u' + v, ⟨0, Nat.succ_pos j, u', hu', v, hv, rfl⟩, a, ha, by ac_rfl⟩
      · right
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        rw [succ_nsmul] at hv
        obtain ⟨v', hv', b, hb, rfl⟩ := mem_add.mp hv
        refine ⟨u + v', ⟨k', by omega, u, ?_, v', hv', rfl⟩, b, hb, by ac_rfl⟩
        rwa [show j - k' = j + 1 - (k' + 1) by omega]

/-- Middle-third hole-filling lemma: removing a proper subset `Y` of the middle third
`[ℓ, 2 * ℓ - 1]` from `[0, 3 * ℓ - 1]` produces a set whose `j`-fold sumset for every `j ≥ 2`
equals the full interval `[0, j * (3 * ℓ - 1)]`. -/
theorem nsmul_Icc_sdiff_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {Y : Finset ℤ}
    (hY : Y ⊆ Icc (ℓ : ℤ) (2 * (ℓ : ℤ) - 1))
    (hx : ∃ x ∈ Icc (ℓ : ℤ) (2 * (ℓ : ℤ) - 1), x ∉ Y)
    {j : ℕ} (hj : 2 ≤ j) :
    j • (Icc 0 (3 * (ℓ : ℤ) - 1) \ Y) = Icc 0 ((j : ℤ) * (3 * (ℓ : ℤ) - 1)) := by
  set S : Finset ℤ := Icc 0 (3 * (ℓ : ℤ) - 1) \ Y
  have hS_sub : S ⊆ Icc 0 (3 * (ℓ : ℤ) - 1) := sdiff_subset
  have h0S : (0 : ℤ) ∈ S := mem_sdiff.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, fun h ↦ by have := mem_Icc.mp (hY h); omega⟩
  have htopS : (3 * (ℓ : ℤ) - 1) ∈ S := mem_sdiff.mpr
    ⟨mem_Icc.mpr ⟨by omega, le_rfl⟩, fun h ↦ by have := mem_Icc.mp (hY h); omega⟩
  have hL_sub : Icc (0 : ℤ) ((ℓ : ℤ) - 1) ⊆ S := fun z hz ↦ by
    have hz' := mem_Icc.mp hz
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hz'.1, by omega⟩,
      fun h ↦ by have := mem_Icc.mp (hY h); omega⟩
  have hR_sub : Icc (2 * (ℓ : ℤ)) (3 * (ℓ : ℤ) - 1) ⊆ S := fun z hz ↦ by
    have hz' := mem_Icc.mp hz
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, hz'.2⟩,
      fun h ↦ by have := mem_Icc.mp (hY h); omega⟩
  obtain ⟨x₀, hx₀_Icc, hx₀_nY⟩ := hx
  have hx₀_bounds := mem_Icc.mp hx₀_Icc
  have hx₀_S : x₀ ∈ S := mem_sdiff.mpr
    ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hx₀_nY⟩
  have h2 : 2 • S = Icc 0 (2 * (3 * (ℓ : ℤ) - 1)) := by
    apply Subset.antisymm
    · have hsub := nsmul_subset_nsmul_left (n := 2) hS_sub
      rwa [nsmul_Icc_int (by omega) (by omega), Nat.cast_ofNat, mul_zero] at hsub
    · intro z hz
      have hz' := mem_Icc.mp hz
      rw [two_nsmul, mem_add]
      by_cases h1 : z ≤ 2 * (ℓ : ℤ) - 2
      · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp (by
          rw [Icc_add_Icc_int (by omega) (by omega)]
          exact mem_Icc.mpr ⟨hz'.1, by omega⟩ :
          z ∈ Icc (0 : ℤ) ((ℓ : ℤ) - 1) + Icc 0 ((ℓ : ℤ) - 1))
        exact ⟨u, hL_sub hu, v, hL_sub hv, rfl⟩
      · by_cases h2' : z = 2 * (ℓ : ℤ) - 1
        · exact ⟨x₀, hx₀_S, z - x₀, hL_sub (mem_Icc.mpr ⟨by omega, by omega⟩), by ring⟩
        · by_cases h3 : z ≤ 4 * (ℓ : ℤ) - 2
          · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp (by
              rw [Icc_add_Icc_int (by omega) (by omega)]
              exact mem_Icc.mpr ⟨by omega, by omega⟩ :
              z ∈ Icc (0 : ℤ) ((ℓ : ℤ) - 1) + Icc (2 * (ℓ : ℤ)) (3 * (ℓ : ℤ) - 1))
            exact ⟨u, hL_sub hu, v, hR_sub hv, rfl⟩
          · by_cases h4 : z = 4 * (ℓ : ℤ) - 1
            · exact ⟨x₀, hx₀_S, z - x₀, hR_sub (mem_Icc.mpr ⟨by omega, by omega⟩), by ring⟩
            · obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp (by
                rw [Icc_add_Icc_int (by omega) (by omega)]
                exact mem_Icc.mpr ⟨by omega, by omega⟩ :
                z ∈ Icc (2 * (ℓ : ℤ)) (3 * (ℓ : ℤ) - 1) + Icc (2 * (ℓ : ℤ)) (3 * (ℓ : ℤ) - 1))
              exact ⟨u, hR_sub hu, v, hR_sub hv, rfl⟩
  induction j, hj using Nat.le_induction with
  | base => exact h2
  | succ k hk ih =>
    apply Subset.antisymm
    · have hsub := nsmul_subset_nsmul_left (n := k + 1) hS_sub
      rwa [nsmul_Icc_int (by omega) (by omega), mul_zero] at hsub
    · intro z hz
      have hz' := mem_Icc.mp hz
      rw [succ_nsmul, ih, mem_add]
      by_cases hzk : z ≤ (k : ℤ) * (3 * (ℓ : ℤ) - 1)
      · exact ⟨z, mem_Icc.mpr ⟨hz'.1, hzk⟩, 0, h0S, add_zero z⟩
      · have hk2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
        have hmul_le : 3 * (ℓ : ℤ) - 1 ≤ (k : ℤ) * (3 * (ℓ : ℤ) - 1) :=
          le_mul_of_one_le_left (by omega) (by omega)
        have hz_sub_le : z - (3 * (ℓ : ℤ) - 1) ≤ (k : ℤ) * (3 * (ℓ : ℤ) - 1) := by
          have : ((k + 1 : ℕ) : ℤ) * (3 * (ℓ : ℤ) - 1) =
              (k : ℤ) * (3 * (ℓ : ℤ) - 1) + (3 * (ℓ : ℤ) - 1) := by
            push_cast; ring
          omega
        refine ⟨z - (3 * (ℓ : ℤ) - 1), mem_Icc.mpr ⟨by omega, hz_sub_le⟩,
          3 * (ℓ : ℤ) - 1, htopS, by ring⟩

end Finset

namespace Set

section SumsetCalculus

theorem Icc_add_Icc_of_le {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc a b + Set.Icc c d = Set.Icc (a + c) (b + d) :=
  Set.Icc_add_Icc hab hcd

theorem sumsetNsmul_Icc {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    {a b : α} (hab : a ≤ b) {h : ℕ} (hh : 1 ≤ h) :
    Set.sumsetNsmul h (Set.Icc a b) = Set.Icc (h • a) (h • b) := by
  induction h, hh using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Set.sumsetNsmul_succ, ih, Icc_add_Icc_of_le (nsmul_le_nsmul_right hab k) hab,
      succ_nsmul, succ_nsmul]

theorem sumsetNsmul_union {G : Type*} [AddCommMonoid G] (h : ℕ) (S T : Set G) :
    Set.sumsetNsmul h (S ∪ T) =
      ⋃ k ∈ Finset.range (h + 1), Set.sumsetNsmul (h - k) S + Set.sumsetNsmul k T := by
  induction h with
  | zero => simp [Set.sumsetNsmul_zero]
  | succ h ih =>
    rw [Set.sumsetNsmul_succ, ih, Set.add_union]
    ext x
    simp only [Set.mem_union, Set.mem_add, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro (⟨y, ⟨k, hk, hy⟩, a, ha, rfl⟩ | ⟨y, ⟨k, hk, hy⟩, b, hb, rfl⟩)
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k, Nat.lt_succ_of_lt hk, u + a, ?_, v, hv, by ac_rfl⟩
        rw [show h + 1 - k = (h - k) + 1 by omega, Set.sumsetNsmul_succ]
        exact Set.add_mem_add hu ha
      · obtain ⟨u, hu, v, hv, rfl⟩ := hy
        refine ⟨k + 1, Nat.succ_lt_succ hk, u, ?_, v + b, ?_, by ac_rfl⟩
        · rwa [show h + 1 - (k + 1) = h - k by omega]
        · rw [Set.sumsetNsmul_succ]
          exact Set.add_mem_add hv hb
    · rintro ⟨k, hk, u, hu, v, hv, rfl⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · left
        rw [Nat.sub_zero, Set.sumsetNsmul_succ] at hu
        obtain ⟨u', hu', a, ha, rfl⟩ := hu
        refine ⟨u' + v, ⟨0, Nat.succ_pos h, u', hu', v, hv, rfl⟩, a, ha, by ac_rfl⟩
      · right
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        rw [Set.sumsetNsmul_succ] at hv
        obtain ⟨v', hv', b, hb, rfl⟩ := hv
        refine ⟨u + v', ⟨k', by omega, u, ?_, v', hv', rfl⟩, b, hb, by ac_rfl⟩
        rwa [show h - k' = h + 1 - (k' + 1) by omega]

theorem sumsetNsmul_vadd {G : Type*} [AddCommMonoid G] (h : ℕ) (x : G) (S : Set G) :
    Set.sumsetNsmul h (x +ᵥ S) = (h • x) +ᵥ Set.sumsetNsmul h S := by
  induction h with
  | zero => simp [Set.sumsetNsmul_zero]
  | succ h ih =>
    rw [Set.sumsetNsmul_succ, ih, Set.sumsetNsmul_succ]
    ext z
    simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by rw [succ_nsmul]; ac_rfl⟩
    · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨h • x + u, ⟨u, hu, rfl⟩, x + v, ⟨v, hv, rfl⟩, by rw [succ_nsmul]; ac_rfl⟩

theorem smul_sumsetNsmul {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (r : R) (h : ℕ) (S : Set E) :
    r • Set.sumsetNsmul h S = Set.sumsetNsmul h (r • S) := by
  induction h with
  | zero => simp [Set.sumsetNsmul_zero]
  | succ h ih =>
    rw [Set.sumsetNsmul_succ, Set.sumsetNsmul_succ, ← ih]
    ext z
    simp only [Set.mem_smul_set, Set.mem_add]
    constructor
    · rintro ⟨w, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨r • u, ⟨u, hu, rfl⟩, r • v, ⟨v, hv, rfl⟩, (smul_add r u v).symm⟩
    · rintro ⟨a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, smul_add r u v⟩

theorem sumsetNsmul_mono_of_zero_mem {G : Type*} [AddCommMonoid G] {S : Set G}
    (h0 : (0 : G) ∈ S) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    Set.sumsetNsmul h₁ S ⊆ Set.sumsetNsmul h₂ S := by
  have h_eq : h₂ = h₁ + (h₂ - h₁) := (Nat.add_sub_of_le hh).symm
  rw [h_eq, Set.sumsetNsmul_add]
  intro x hx
  have h0' : (0 : G) ∈ Set.sumsetNsmul (h₂ - h₁) S := by
    simpa only [nsmul_zero] using Set.nsmul_mem_sumsetNsmul h0 (h₂ - h₁)
  simpa only [add_zero] using Set.add_mem_add hx h0'

theorem isOpen_sumsetNsmul {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {S : Set G} (hS : IsOpen S) {h : ℕ} (hh : 1 ≤ h) :
    IsOpen (Set.sumsetNsmul h S) := by
  induction h, hh using Nat.le_induction with
  | base => rwa [Set.sumsetNsmul_one]
  | succ k _ _ =>
    rw [Set.sumsetNsmul_succ]
    exact IsOpen.add_left hS

/-- Adding a closed interval `[0, L]` (`0 ≤ L`) to a Lebesgue null-measurable subset `S ⊆ ℝ`
yields a Lebesgue null-measurable subset of `ℝ`. -/
theorem Icc_add_nullMeasurableSet_real {L : ℝ} (hL : 0 ≤ L) {S : Set ℝ}
    (hS : MeasureTheory.NullMeasurableSet S MeasureTheory.volume) :
    MeasureTheory.NullMeasurableSet (Set.Icc 0 L + S) MeasureTheory.volume := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · simpa using hS
  · have hIcc : Set.Icc (0 : ℝ) L = Set.Ioo 0 L ∪ {0} ∪ {L} := by
      ext x
      simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · intro ⟨h0, hL'⟩
        rcases eq_or_lt_of_le h0 with rfl | hx0
        · exact Or.inl (Or.inr rfl)
        · rcases eq_or_lt_of_le hL' with rfl | hxL
          · exact Or.inr rfl
          · exact Or.inl (Or.inl ⟨hx0, hxL⟩)
      · rintro ((⟨h0, hL'⟩ | rfl) | rfl)
        · exact ⟨h0.le, hL'.le⟩
        · exact ⟨le_rfl, hL_pos.le⟩
        · exact ⟨hL_pos.le, le_rfl⟩
    have h0S : ({0} : Set ℝ) + S = S := by simp
    have hLS : ({L} : Set ℝ) + S = L +ᵥ S := by
      ext z
      simp only [Set.mem_add, Set.mem_singleton_iff, exists_eq_left, Set.mem_vadd_set, vadd_eq_add]
    have hsum : Set.Icc (0 : ℝ) L + S = (Set.Ioo 0 L + S) ∪ S ∪ (L +ᵥ S) := by
      rw [hIcc, Set.union_add, Set.union_add, h0S, hLS]
    rw [hsum]
    exact ((isOpen_Ioo.add_right.nullMeasurableSet).union hS).union (hS.vadd L)

end SumsetCalculus

end Set

/-! ### Discrete sumset-size race theorems (`Finset`) -/

namespace Finset

/-- The `0`-fold pointwise sumset of any finset is `{0}`, so its cardinality is `1`. -/
@[simp]
theorem card_zero_nsmul_eq_one {G : Type*} [AddMonoid G] [DecidableEq G] (A : Finset G) :
    #(0 • A) = 1 := by
  simp

section DiscreteRaceHelpers

private lemma zero_mem_nsmul_of_mem {A : Finset ℤ} (h0 : (0 : ℤ) ∈ A) (h : ℕ) :
    (0 : ℤ) ∈ h • A := by
  simpa using nsmul_mem_nsmul (n := h) h0

private lemma nsmul_mem_nsmul_mul {A : Finset ℤ} {m : ℤ} (hm : m ∈ A) (h : ℕ) :
    (h : ℤ) * m ∈ h • A := by
  simpa [nsmul_eq_mul] using nsmul_mem_nsmul (n := h) hm

private lemma nsmul_subset_Icc_zero_mul {A : Finset ℤ} {m : ℤ} (hm : 0 ≤ m)
    (hA : A ⊆ Icc 0 m) (h : ℕ) : h • A ⊆ Icc 0 ((h : ℤ) * m) := by
  cases h with
  | zero => rw [zero_nsmul]; intro z hz; rw [Finset.mem_zero.mp hz]; simp
  | succ k =>
    have hsub := nsmul_subset_nsmul_left (n := k + 1) hA
    rwa [nsmul_Icc_int hm (by omega), mul_zero] at hsub

private lemma card_vadd_finset_int (c : ℤ) (S : Finset ℤ) : #(c +ᵥ S) = #S :=
  Finset.card_image_of_injective S (add_right_injective c)

private lemma zero_vadd_finset_int (S : Finset ℤ) : (0 : ℤ) +ᵥ S = S := by
  ext z; simp [mem_vadd_finset]

private lemma nsmul_vadd_finset_int (k : ℕ) (P : ℤ) (S : Finset ℤ) :
    k • (P +ᵥ S) = ((k : ℤ) * P) +ᵥ (k • S) := by
  induction k with
  | zero => rw [zero_nsmul, zero_nsmul, Nat.cast_zero, zero_mul, zero_vadd_finset_int]
  | succ k ih =>
    rw [succ_nsmul, ih, succ_nsmul]; ext z; simp only [mem_add, mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨a, ⟨u, hu, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by push_cast; ring⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨(k : ℤ) * P + u, ⟨u, hu, rfl⟩, P + v, ⟨v, hv, rfl⟩, by push_cast; ring⟩

private lemma add_Icc_int_eq_of_zero_mem {S : Finset ℤ} {m a b : ℤ} (h0 : (0 : ℤ) ∈ S)
    (hm : m ∈ S) (hS : S ⊆ Icc 0 m) (hmab : m ≤ b - a + 1) :
    S + Icc a b = Icc a (b + m) := by
  ext z; simp only [mem_add, mem_Icc]; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩; have := mem_Icc.mp (hS hx); omega
  · rintro ⟨hza, hzb⟩; by_cases hzb' : z ≤ b
    · exact ⟨0, h0, z, ⟨hza, hzb'⟩, zero_add z⟩
    · exact ⟨m, hm, z - m, ⟨by omega, by omega⟩, by ring⟩

private lemma mono_apply_zero_le {f : ℕ → ℤ} {k : ℕ} (hmono : ∀ j < k, f j ≤ f (j + 1)) :
    f 0 ≤ f k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact (ih fun j hj ↦ hmono j (Nat.lt_succ_of_lt hj)).trans (hmono k (Nat.lt_succ_self k))

private lemma biUnion_Icc_eq_Icc_of_overlapping (h : ℕ) (lo hi : ℕ → ℤ)
    (hle : ∀ k ≤ h, lo k ≤ hi k) (hmono_lo : ∀ k < h, lo k ≤ lo (k + 1))
    (hmono_hi : ∀ k < h, hi k ≤ hi (k + 1)) (hover : ∀ k < h, lo (k + 1) ≤ hi k + 1) :
    (Finset.range (h + 1)).biUnion (fun k ↦ Icc (lo k) (hi k)) = Icc (lo 0) (hi h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, union_comm,
      ih (fun k hk ↦ hle k (by omega)) (fun k hk ↦ hmono_lo k (by omega))
        (fun k hk ↦ hmono_hi k (by omega)) (fun k hk ↦ hover k (by omega))]
    ext z; simp only [mem_union, mem_Icc]; constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have := hmono_hi h (Nat.lt_succ_self h); omega
      · have := mono_apply_zero_le hmono_lo; omega
    · rintro ⟨h1, h2⟩; by_cases hz : z ≤ hi h
      · exact Or.inl ⟨h1, hz⟩
      · have := hover h (Nat.lt_succ_self h); exact Or.inr ⟨by omega, h2⟩

private lemma card_biUnion_of_sep (h : ℕ) (f : ℕ → Finset ℤ) (lo hi : ℕ → ℤ)
    (hsub : ∀ k ≤ h, f k ⊆ Icc (lo k) (hi k)) (hle : ∀ k ≤ h, lo k ≤ hi k)
    (hsep : ∀ k < h, hi k < lo (k + 1)) :
    #((Finset.range (h + 1)).biUnion f) = ∑ k ∈ Finset.range (h + 1), #(f k) := by
  have hlt : ∀ a b, a < b → b ≤ h → hi a < lo b := by
    intro a b hab hb; induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hab'
      · exact hsep a (by omega)
      · have := ih hab' (by omega); have := hle b (by omega); have := hsep b (by omega); omega
  refine Finset.card_biUnion fun a ha b hb hab ↦ Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
  have hxa' := mem_Icc.mp (hsub a (Nat.lt_succ_iff.mp (mem_range.mp ha)) hxa)
  have hxb' := mem_Icc.mp (hsub b (Nat.lt_succ_iff.mp (mem_range.mp hb)) hxb)
  rcases lt_or_gt_of_ne hab with h1 | h1
  · have := hlt a b h1 (Nat.lt_succ_iff.mp (mem_range.mp hb)); omega
  · have := hlt b a h1 (Nat.lt_succ_iff.mp (mem_range.mp ha)); omega

private lemma biUnion_add_finset {ι : Type*} (s : Finset ι) (f : ι → Finset ℤ) (T : Finset ℤ) :
    s.biUnion f + T = s.biUnion (fun i ↦ f i + T) := by
  ext z; simp only [mem_add, mem_biUnion]; constructor
  · rintro ⟨x, ⟨i, hi, hx⟩, y, hy, rfl⟩; exact ⟨i, hi, x, hx, y, hy, rfl⟩
  · rintro ⟨i, hi, x, hx, y, hy, rfl⟩; exact ⟨x, ⟨i, hi, hx⟩, y, hy, rfl⟩

private lemma nsmul_add_Icc_int_eq {S : Finset ℤ} {m a : ℤ} (h0 : (0 : ℤ) ∈ S)
    (hm : m ∈ S) (hS : S ⊆ Icc 0 m) (r : ℕ) :
    ∀ b : ℤ, m ≤ b - a + 1 → r • S + Icc a b = Icc a (b + (r : ℤ) * m) := by
  have hm0 : 0 ≤ m := (mem_Icc.mp (hS h0)).2
  induction r with
  | zero => intro b _; rw [zero_nsmul, zero_add, Nat.cast_zero, zero_mul, add_zero]
  | succ r ih =>
    intro b hmab
    rw [succ_nsmul, add_assoc, add_Icc_int_eq_of_zero_mem h0 hm hS hmab, ih (b + m) (by omega),
      Nat.cast_add, Nat.cast_one]; congr 1; ring

private lemma sum_Icc_one_sub (h : ℕ) : ∑ k ∈ Finset.Icc 1 h, (h - k) = h * (h - 1) / 2 := by
  rw [← Finset.sum_range_id h]
  refine Finset.sum_bij (fun k _ ↦ h - k)
    (fun k hk ↦ mem_range.mpr (by have := mem_Icc.mp hk; omega))
    (fun a ha b hb _ ↦ by have := mem_Icc.mp ha; have := mem_Icc.mp hb; omega)
    (fun j hj ↦ ⟨h - j, mem_Icc.mpr ⟨by have := mem_range.mp hj; omega, by omega⟩,
      by have := mem_range.mp hj; omega⟩)
    (fun _ _ ↦ rfl)

private lemma union_Icc_nsmul_block {J : Finset ℤ} {D' L D : ℕ} (h0J : (0 : ℤ) ∈ J)
    (hDJ : (D' : ℤ) ∈ J) (hJ : J ⊆ Icc 0 (D' : ℤ)) (hD'L : D' ≤ L) (_hLD : L ≤ D)
    {h k : ℕ} (hk1 : 1 ≤ k) (_hkh : k ≤ h) :
    (h - k) • J + k • Icc ((D : ℤ) - L) D =
      Icc ((k : ℤ) * ((D : ℤ) - L)) ((k : ℤ) * D + ((h - k : ℕ) : ℤ) * D') := by
  rw [nsmul_Icc_int (by omega) hk1]
  have hmab : (D' : ℤ) ≤ (k : ℤ) * D - (k : ℤ) * ((D : ℤ) - L) + 1 := by
    have h1 : (D' : ℤ) ≤ (L : ℤ) := by exact_mod_cast hD'L
    have h2 : (L : ℤ) ≤ (k : ℤ) * L :=
      le_mul_of_one_le_left (Nat.cast_nonneg L) (by exact_mod_cast hk1)
    have h3 : (k : ℤ) * D - (k : ℤ) * ((D : ℤ) - L) = (k : ℤ) * L := by ring
    linarith
  exact nsmul_add_Icc_int_eq h0J hDJ hJ (h - k) ((k : ℤ) * D) hmab

private lemma union_Icc_nsmul_eq_Icc {J : Finset ℤ} {D' L D : ℕ} (h0J : (0 : ℤ) ∈ J)
    (hDJ : (D' : ℤ) ∈ J) (hJ : J ⊆ Icc 0 (D' : ℤ)) (hD'L : D' ≤ L) (hLD : L ≤ D)
    {h : ℕ} (_hh : 2 ≤ h) (hJ_full : h • J = Icc 0 ((h : ℤ) * D'))
    (hover : ∀ k < h, ((k + 1 : ℕ) : ℤ) * ((D : ℤ) - L) ≤
      (k : ℤ) * D + ((h - k : ℕ) : ℤ) * D' + 1) :
    h • (J ∪ Icc ((D : ℤ) - L) D) = Icc 0 ((h : ℤ) * D) := by
  rw [nsmul_union_eq_biUnion]
  let lo : ℕ → ℤ := fun k ↦ (k : ℤ) * ((D : ℤ) - L)
  let hi : ℕ → ℤ := fun k ↦ (k : ℤ) * D + ((h - k : ℕ) : ℤ) * D'
  have hbi : (Finset.range (h + 1)).biUnion
        (fun k ↦ (h - k) • J + k • Icc ((D : ℤ) - L) D) =
      (Finset.range (h + 1)).biUnion (fun k ↦ Icc (lo k) (hi k)) := by
    refine Finset.biUnion_congr rfl fun k hk ↦ ?_
    have hkh : k ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [zero_nsmul, add_zero, Nat.sub_zero, hJ_full]
      simp [lo, hi]
    · exact union_Icc_nsmul_block h0J hDJ hJ hD'L hLD hk_pos hkh
  have hD'D : (D' : ℤ) ≤ D := by exact_mod_cast (hD'L.trans hLD)
  have hDL : 0 ≤ (D : ℤ) - L := by omega
  rw [hbi, biUnion_Icc_eq_Icc_of_overlapping h lo hi
    (fun k _ ↦ by
      simp only [lo, hi]
      have h1 : (k : ℤ) * ((D : ℤ) - L) ≤ (k : ℤ) * D :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg k)
      have h2 : (0 : ℤ) ≤ ((h - k : ℕ) : ℤ) * D' := by positivity
      linarith)
    (fun k _ ↦ by simp only [lo]; exact mul_le_mul_of_nonneg_right (by omega) hDL)
    (fun k hk ↦ by
      simp only [hi]
      have h1 : ((h - k : ℕ) : ℤ) = ((h - (k + 1) : ℕ) : ℤ) + 1 := by
        exact_mod_cast (by omega : h - k = h - (k + 1) + 1)
      have h2 : ((h - k : ℕ) : ℤ) * D' = ((h - (k + 1) : ℕ) : ℤ) * D' + D' := by
        rw [h1]; ring
      have h3 : ((k + 1 : ℕ) : ℤ) * D = (k : ℤ) * D + D := by push_cast; ring
      linarith)
    hover]
  simp [lo, hi]

private lemma union_Icc_nsmul_card {J : Finset ℤ} {D' L D : ℕ} (h0J : (0 : ℤ) ∈ J)
    (hDJ : (D' : ℤ) ∈ J) (hJ : J ⊆ Icc 0 (D' : ℤ)) (hD'L : D' ≤ L) (hLD : L ≤ D)
    {h : ℕ} (hh : 1 ≤ h) (hsep_bound : (h + 1) * L < D) :
    #(h • (J ∪ Icc ((D : ℤ) - L) D)) =
      #(h • J) + ∑ k ∈ Finset.Icc 1 h, ((h - k) * D' + k * L + 1) := by
  rw [nsmul_union_eq_biUnion]
  let lo : ℕ → ℤ := fun k ↦ (k : ℤ) * ((D : ℤ) - L)
  let hi : ℕ → ℤ := fun k ↦ (k : ℤ) * D + ((h - k : ℕ) : ℤ) * D'
  have hsub : ∀ k ≤ h, (h - k) • J + k • Icc ((D : ℤ) - L) D ⊆ Icc (lo k) (hi k) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [zero_nsmul, add_zero, Nat.sub_zero]
      simpa [lo, hi] using nsmul_subset_Icc_zero_mul (Nat.cast_nonneg D') hJ h
    · rw [union_Icc_nsmul_block h0J hDJ hJ hD'L hLD hk_pos hk]
  have hle : ∀ k ≤ h, lo k ≤ hi k := fun k _ ↦ by
    simp only [lo, hi]
    have h1 : (k : ℤ) * ((D : ℤ) - L) ≤ (k : ℤ) * D :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg k)
    have h2 : (0 : ℤ) ≤ ((h - k : ℕ) : ℤ) * D' := by positivity
    linarith
  have hsep : ∀ k < h, hi k < lo (k + 1) := fun k hk ↦ by
    simp only [lo, hi]
    have h1 : (h - k) * D' ≤ (h - k) * L := Nat.mul_le_mul_left _ hD'L
    have h2 : (h - k) * L + (k + 1) * L = (h + 1) * L := by
      rw [← Nat.add_mul]; congr 1; omega
    have h3 : ((h - k : ℕ) : ℤ) * D' + ((k + 1 : ℕ) : ℤ) * L < D := by exact_mod_cast (by omega)
    have h4 : ((k + 1 : ℕ) : ℤ) * ((D : ℤ) - L) = (k : ℤ) * D + D - ((k + 1 : ℕ) : ℤ) * L := by
      push_cast; ring
    linarith
  rw [card_biUnion_of_sep h _ lo hi hsub hle hsep]
  have hr_split : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr_split, Finset.sum_insert (by simp), Nat.sub_zero, zero_nsmul, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_Icc.mp hk
  rw [union_Icc_nsmul_block h0J hDJ hJ hD'L hLD hk'.1 hk'.2, Int.card_Icc]
  have h1 : (k : ℤ) * D - (k : ℤ) * ((D : ℤ) - L) = (k : ℤ) * L := by ring
  omega

private lemma card_nsmul_Icc_insert_add {H r k d a W : ℕ} (hr1 : 1 ≤ r) (hrH : r ≤ H)
    (hda : d + k * W < a) {J : Finset ℤ} (h0J : (0 : ℤ) ∈ J) (hWJ : (W : ℤ) ∈ J)
    (hJ : J ⊆ Icc 0 (W : ℤ)) :
    let b : ℤ := ((H + 1 : ℕ) : ℤ) * a + 1 - d
    #(r • (Icc 0 (a : ℤ) ∪ {b}) + k • J) =
      (∑ j ∈ Finset.range r, ((r - j) * a + k * W + 1)) + #(k • J) := by
  intro b
  have h0kJ : (0 : ℤ) ∈ k • J := zero_mem_nsmul_of_mem h0J k
  have hkWJ : ((k * W : ℕ) : ℤ) ∈ k • J := by
    simpa [Nat.cast_mul] using nsmul_mem_nsmul_mul hWJ k
  have hkJ_sub : k • J ⊆ Icc 0 ((k * W : ℕ) : ℤ) := by
    simpa [Nat.cast_mul] using nsmul_subset_Icc_zero_mul (Nat.cast_nonneg W) hJ k
  have hX_union : r • (Icc 0 (a : ℤ) ∪ {b}) + k • J =
      (Finset.range (r + 1)).biUnion fun j ↦
        ((r - j) • Icc 0 (a : ℤ) + j • ({b} : Finset ℤ) + k • J) := by
    rw [nsmul_union_eq_biUnion, biUnion_add_finset]
  let lo : ℕ → ℤ := fun j ↦ (j : ℤ) * b
  let hi : ℕ → ℤ := fun j ↦ (j : ℤ) * b + ((r - j : ℕ) : ℤ) * a + ((k * W : ℕ) : ℤ)
  have hf_eq : ∀ j < r,
      (r - j) • Icc 0 (a : ℤ) + j • ({b} : Finset ℤ) + k • J = Icc (lo j) (hi j) := by
    intro j hj
    have hrj : 1 ≤ r - j := by omega
    have hsub1 : (r - j) • Icc 0 (a : ℤ) + j • ({b} : Finset ℤ) =
        Icc (lo j) ((j : ℤ) * b + ((r - j : ℕ) : ℤ) * a) := by
      rw [nsmul_Icc_int (Nat.cast_nonneg a) hrj, mul_zero, nsmul_singleton, nsmul_eq_mul,
        ← Icc_self ((j : ℤ) * b), Icc_add_Icc_int (by positivity) le_rfl]
      congr 1 <;> ring
    rw [hsub1, add_comm]
    have hkWa : ((k * W : ℕ) : ℤ) ≤ ((r - j : ℕ) : ℤ) * a := by
      exact_mod_cast (by omega : k * W ≤ a).trans (Nat.le_mul_of_pos_left a hrj)
    simpa [hi, add_assoc] using add_Icc_int_eq_of_zero_mem h0kJ hkWJ hkJ_sub (a := lo j)
      (b := (j : ℤ) * b + ((r - j : ℕ) : ℤ) * a) (by simp only [lo]; linarith)
  have hf_top : (r - r) • Icc 0 (a : ℤ) + r • ({b} : Finset ℤ) + k • J =
      ((r : ℤ) * b) +ᵥ (k • J) := by
    rw [Nat.sub_self, zero_nsmul, nsmul_singleton, nsmul_eq_mul, zero_add]
    ext z; simp [mem_add, mem_vadd_finset, vadd_eq_add, add_comm]
  have hsub : ∀ j ≤ r, (r - j) • Icc 0 (a : ℤ) + j • ({b} : Finset ℤ) + k • J ⊆
      Icc (lo j) (hi j) := fun j hj ↦ by
    rcases lt_or_eq_of_le hj with hj' | rfl
    · rw [hf_eq j hj']
    · rw [hf_top]; intro z hz; obtain ⟨w, hw, rfl⟩ := mem_vadd_finset.mp hz
      have hw' := mem_Icc.mp (hkJ_sub hw)
      simp only [lo, hi, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, vadd_eq_add,
        mem_Icc]; omega
  have hle : ∀ j ≤ r, lo j ≤ hi j := fun j _ ↦ by
    simp only [lo, hi]
    linarith [show (0 : ℤ) ≤ ((r - j : ℕ) : ℤ) * a by positivity,
      show (0 : ℤ) ≤ ((k * W : ℕ) : ℤ) by positivity]
  have hsep : ∀ j < r, hi j < lo (j + 1) := fun j hj ↦ by
    simp only [lo, hi, b]
    have h_a : ((r - j : ℕ) : ℤ) * (a : ℤ) ≤ (H : ℤ) * (a : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r - j ≤ H)) (Nat.cast_nonneg a)
    have h_step : ((j + 1 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 - d) =
        (j : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 - d) + (((H + 1 : ℕ) : ℤ) * a + 1 - d) := by
      push_cast; ring
    have h_mul : ((H + 1 : ℕ) : ℤ) * (a : ℤ) = (H : ℤ) * a + a := by push_cast; ring
    have hda' : (d : ℤ) + ((k * W : ℕ) : ℤ) < (a : ℤ) := by
      rw [← Nat.cast_add]; exact_mod_cast hda
    linarith
  rw [hX_union, card_biUnion_of_sep r _ lo hi hsub hle hsep, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hf_eq j (mem_range.mp hj), Int.card_Icc]; simp only [lo, hi]; omega
  · rw [hf_top, card_vadd_finset_int]

private lemma card_nsmul_Icc_insert_succ {H d a : ℕ} (hH : 1 ≤ H) (hda : d < a) :
    let b : ℤ := ((H + 1 : ℕ) : ℤ) * a + 1 - d
    (#((H + 1) • (Icc 0 (a : ℤ) ∪ {b})) : ℤ) =
      ((∑ j ∈ Finset.range (H + 2), ((H + 1 - j) * a + 1) : ℕ) : ℤ) - d := by
  intro b
  have hda' : (d : ℤ) < (a : ℤ) := by exact_mod_cast hda
  have ha_H : (a : ℤ) ≤ (H : ℤ) * a :=
    le_mul_of_one_le_left (Nat.cast_nonneg a) (by exact_mod_cast hH)
  have hS_union : (H + 1) • (Icc 0 (a : ℤ) ∪ {b}) = (Finset.range (H + 2)).biUnion fun j ↦
      Icc ((j : ℤ) * b) ((j : ℤ) * b + ((H + 1 - j : ℕ) : ℤ) * a) := by
    rw [nsmul_union_eq_biUnion]
    refine Finset.biUnion_congr rfl fun j hj ↦ ?_
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj)) with rfl | hjlt
    · simp
    · rw [nsmul_Icc_int (Nat.cast_nonneg a) (by omega), mul_zero, nsmul_singleton, nsmul_eq_mul,
        ← Icc_self ((j : ℤ) * b), Icc_add_Icc_int (by positivity) le_rfl]
      congr 1 <;> ring
  let lo : ℕ → ℤ := fun t ↦ if t = 0 then 0 else ((t + 1 : ℕ) : ℤ) * b
  let hi : ℕ → ℤ := fun t ↦
    if t = 0 then b + (H : ℤ) * a else ((t + 1 : ℕ) : ℤ) * b + ((H - t : ℕ) : ℤ) * a
  have h_eq : (H + 1) • (Icc 0 (a : ℤ) ∪ {b}) =
      (Finset.range (H + 1)).biUnion fun t ↦ Icc (lo t) (hi t) := by
    rw [hS_union]
    have h01 : Icc 0 (((H + 1 : ℕ) : ℤ) * a) ∪ Icc b (b + (H : ℤ) * a) =
        Icc (0 : ℤ) (b + (H : ℤ) * a) := by
      have hH1 : ((H + 1 : ℕ) : ℤ) * a = (H : ℤ) * a + a := by push_cast; ring
      have h1 : b ≤ ((H + 1 : ℕ) : ℤ) * a + 1 := by simp only [b]; omega
      have h2 : ((H + 1 : ℕ) : ℤ) * a ≤ b + (H : ℤ) * a := by simp only [b]; push_cast; linarith
      ext z; simp only [mem_union, mem_Icc]; omega
    ext z; simp only [mem_biUnion, mem_range]
    constructor
    · rintro ⟨j, hj, hz⟩
      rcases j with _ | _ | t
      · exact ⟨0, Nat.succ_pos H,
          by simpa [lo, hi] using h01.subset (mem_union_left _ (by simpa using hz))⟩
      · exact ⟨0, Nat.succ_pos H,
          by simpa [lo, hi] using h01.subset (mem_union_right _ (by simpa using hz))⟩
      · exact ⟨t + 1, by omega, by simpa [lo, hi, add_assoc] using hz⟩
    · rintro ⟨t, ht, hz⟩
      rcases t with _ | t
      · simp only [lo, hi, ↓reduceIte] at hz
        rcases mem_union.mp (h01.symm.subset hz) with h0 | h1
        · exact ⟨0, by omega, by simpa using h0⟩
        · exact ⟨1, by omega, by simpa using h1⟩
      · exact ⟨t + 2, by omega, by simpa [lo, hi, add_assoc] using hz⟩
  have hle : ∀ t ≤ H, lo t ≤ hi t := fun t _ ↦ by
    cases t with
    | zero =>
      simp only [lo, hi, ↓reduceIte]
      have : 0 ≤ b := by simp only [b]; push_cast; linarith
      positivity
    | succ u =>
      simp only [lo, hi, Nat.succ_ne_zero, ↓reduceIte]
      linarith [show (0 : ℤ) ≤ ((H - (u + 1) : ℕ) : ℤ) * a by positivity]
  have hsep : ∀ t < H, hi t < lo (t + 1) := fun t ht ↦ by
    cases t with
    | zero => simp only [lo, hi, ↓reduceIte, Nat.succ_ne_zero, b]; push_cast; linarith
    | succ u =>
      simp only [lo, hi, Nat.succ_ne_zero, ↓reduceIte, b]
      have h1 : ((H - (u + 1) : ℕ) : ℤ) * a ≤ (H : ℤ) * a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : H - (u + 1) ≤ H))
          (Nat.cast_nonneg a)
      push_cast; linarith
  have hc := card_biUnion_of_sep H (fun t ↦ Icc (lo t) (hi t)) lo hi (fun _ _ ↦ Subset.rfl) hle hsep
  have h0c : (#(Icc (lo 0) (hi 0)) : ℤ) = b + (H : ℤ) * a + 1 := by
    simp only [lo, hi, ↓reduceIte, Int.card_Icc, sub_zero]
    rw [Int.toNat_of_nonneg (by simp only [b]; push_cast; linarith)]
  have htail : ∑ t ∈ Finset.range H, #(Icc (lo (t + 1)) (hi (t + 1))) =
      ∑ j ∈ Finset.Icc 2 (H + 1), ((H + 1 - j) * a + 1) := by
    refine Finset.sum_bij (fun t _ ↦ t + 2)
      (fun t ht ↦ mem_Icc.mpr ⟨by omega, by have := mem_range.mp ht; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 2, mem_range.mpr (by have := mem_Icc.mp hj; omega),
        by have := mem_Icc.mp hj; omega⟩) fun t ht ↦ ?_
    have ht' := mem_range.mp ht
    simp only [lo, hi, Nat.succ_ne_zero, ↓reduceIte, Int.card_Icc]
    rw [show ((t + 1 + 1 : ℕ) : ℤ) * b + ((H - (t + 1) : ℕ) : ℤ) * a + 1 -
        ((t + 1 + 1 : ℕ) : ℤ) * b = (((H + 1 - (t + 2)) * a + 1 : ℕ) : ℤ) by
      rw [show H + 1 - (t + 2) = H - (t + 1) by omega]; push_cast; ring, Int.toNat_natCast]
  have hr_split : Finset.range (H + 2) = insert 0 (insert 1 (Finset.Icc 2 (H + 1))) := by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [h_eq, hc, Finset.sum_range_succ', htail]
  push_cast
  rw [h0c, hr_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  simp only [b, Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

end DiscreteRaceHelpers

section FoxKravitzZhang

private lemma fkz_base (n : ℕ) (w : ℕ → Fin n → ℤ) :
    ∃ (W : ℕ) (A : Fin n → Finset ℤ),
      (∀ i, (0 : ℤ) ∈ A i ∧ (W : ℤ) ∈ A i ∧ A i ⊆ Icc 0 (W : ℤ)) ∧
      ∀ h, 1 ≤ h → h ≤ 1 → ∀ i j : Fin n,
        (#(h • A i) : ℤ) - (#(h • A j) : ℤ) = w h i - w h j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun _ _ _ i ↦ i.elim0⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let maxW : ℤ := Finset.univ.sup' Finset.univ_nonempty (w 1)
    let y : Fin n → ℕ := fun i ↦ (maxW - w 1 i).toNat
    have hy_cast : ∀ i, (y i : ℤ) = maxW - w 1 i := fun i ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_sup' (w 1) (Finset.mem_univ i)))
    let ℓ : ℕ := Finset.univ.sup y + 2
    let W : ℕ := 3 * ℓ - 1
    let Y : Fin n → Finset ℤ := fun i ↦ (Finset.range (y i)).image fun t : ℕ ↦ (ℓ : ℤ) + t
    let A : Fin n → Finset ℤ := fun i ↦ Icc 0 (W : ℤ) \ Y i
    have hy_le : ∀ i, y i ≤ ℓ - 2 := fun i ↦ by
      have := Finset.le_sup (f := y) (Finset.mem_univ i); dsimp [ℓ]; omega
    have hW_eq : W = 3 * ℓ - 1 := rfl
    have hY_sub : ∀ i, Y i ⊆ Icc (ℓ : ℤ) (2 * (ℓ : ℤ) - 1) := fun i z hz ↦ by
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      have ht' := mem_range.mp ht; have := hy_le i; exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hY_sub_W : ∀ i, Y i ⊆ Icc 0 (W : ℤ) := fun i z hz ↦ by
      have hz' := mem_Icc.mp (hY_sub i hz); have : 2 ≤ ℓ := by dsimp [ℓ]; omega
      rw [hW_eq]; exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hY_card : ∀ i, #(Y i) = y i := fun i ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
    refine ⟨W, A, fun i ↦ ⟨mem_sdiff.mpr ⟨mem_Icc.mpr ⟨le_rfl, by rw [hW_eq]; omega⟩,
        fun h ↦ by have := mem_Icc.mp (hY_sub i h); omega⟩,
      mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by rw [hW_eq]; omega, le_rfl⟩,
        fun h ↦ by have := mem_Icc.mp (hY_sub i h); omega⟩, sdiff_subset⟩, ?_⟩
    intro h hh1 hh2 i j
    have : h = 1 := by omega
    subst this; simp only [one_nsmul]
    have hAi : #(A i) = W + 1 - y i := by
      rw [Finset.card_sdiff_of_subset (hY_sub_W i), Int.card_Icc, hY_card i, hW_eq]; omega
    have hAj : #(A j) = W + 1 - y j := by
      rw [Finset.card_sdiff_of_subset (hY_sub_W j), Int.card_Icc, hY_card j, hW_eq]; omega
    have hy_le_W : ∀ k, y k ≤ W + 1 := fun k ↦ (hy_le k).trans (by rw [hW_eq]; omega)
    rw [hAi, hAj, Nat.cast_sub (hy_le_W i), Nat.cast_sub (hy_le_W j), hy_cast i, hy_cast j]; ring

private lemma fkz_step_card {H n a W : ℕ} (P : ℤ) {J : Fin n → Finset ℤ} {d : Fin n → ℕ}
    (ha_eq : a = Finset.univ.sup d + H * W + 2)
    (hP_eq : P = ((H + 2 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 + W) + 1)
    (hJ_mem : ∀ i, (0 : ℤ) ∈ J i ∧ (W : ℤ) ∈ J i ∧ J i ⊆ Icc 0 (W : ℤ))
    (hX_sub : ∀ i, Icc 0 (a : ℤ) ∪ {((H + 1 : ℕ) : ℤ) * a + 1 - d i} ⊆
      Icc 0 (((H + 1 : ℕ) : ℤ) * a + 1)) :
    ∀ h, 1 ≤ h → h ≤ H + 1 → ∀ i : Fin n,
      #(h • ((Icc 0 (a : ℤ) ∪ {((H + 1 : ℕ) : ℤ) * a + 1 - d i}) ∪ (P +ᵥ J i))) =
        #(h • (Icc 0 (a : ℤ) ∪ {((H + 1 : ℕ) : ℤ) * a + 1 - d i})) +
          ∑ k ∈ Finset.Icc 1 h,
            ((∑ j ∈ Finset.range (h - k), ((h - k - j) * a + k * W + 1)) + #(k • J i)) := by
  intro h hh1 hhH i
  let X := Icc 0 (a : ℤ) ∪ {((H + 1 : ℕ) : ℤ) * a + 1 - d i}
  have hunion : h • (X ∪ (P +ᵥ J i)) = (Finset.range (h + 1)).biUnion fun k ↦
      ((k : ℤ) * P) +ᵥ ((h - k) • X + k • J i) := by
    rw [nsmul_union_eq_biUnion]
    refine Finset.biUnion_congr rfl fun k _ ↦ ?_
    rw [nsmul_vadd_finset_int k P (J i)]
    ext z; simp only [mem_add, mem_vadd_finset, vadd_eq_add]; constructor
    · rintro ⟨x, hx, y, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨x + u, ⟨x, hx, u, hu, rfl⟩, by ring⟩
    · rintro ⟨w₀, ⟨x, hx, u, hu, rfl⟩, rfl⟩; exact ⟨x, hx, (k : ℤ) * P + u, ⟨u, hu, rfl⟩, by ring⟩
  let lo : ℕ → ℤ := fun k ↦ (k : ℤ) * P
  let hi : ℕ → ℤ := fun k ↦
    (k : ℤ) * P + ((h - k : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1) + (k : ℤ) * W
  have hsub : ∀ k ≤ h, ((k : ℤ) * P) +ᵥ ((h - k) • X + k • J i) ⊆ Icc (lo k) (hi k) := by
    intro k _ z hz
    obtain ⟨w₀, hw₀, rfl⟩ := mem_vadd_finset.mp hz; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hw₀
    have hx' := mem_Icc.mp (nsmul_subset_Icc_zero_mul (by positivity) (hX_sub i) (h - k) hx)
    have hy' := mem_Icc.mp (nsmul_subset_Icc_zero_mul (Nat.cast_nonneg W) (hJ_mem i).2.2 k hy)
    simp only [lo, hi, vadd_eq_add, mem_Icc]; omega
  have hle : ∀ k ≤ h, lo k ≤ hi k := fun k _ ↦ by
    simp only [lo, hi]
    linarith [show (0 : ℤ) ≤ ((h - k : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1) by positivity,
      show (0 : ℤ) ≤ (k : ℤ) * W by positivity]
  have hsep : ∀ k < h, hi k < lo (k + 1) := fun k hk ↦ by
    simp only [lo, hi, hP_eq]
    have h1 : ((h - k : ℕ) : ℤ) ≤ ((H + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : h - k ≤ H + 1)
    have h2 : (k : ℤ) ≤ ((H + 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : k ≤ H + 1)
    have hnn : (0 : ℤ) ≤ ((H + 1 : ℕ) : ℤ) * a + 1 := by positivity
    have ha' := mul_le_mul_of_nonneg_right h1 hnn
    have hkw := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg W)
    have h_mul2 : ((H + 1 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 + W) ≤
        ((H + 2 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 + W) :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have hstep : ((k + 1 : ℕ) : ℤ) * (((H + 2 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 + W) + 1) =
        (k : ℤ) * (((H + 2 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 + W) + 1) +
        (((H + 2 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 + W) + 1) := by push_cast; ring
    linarith
  rw [hunion, card_biUnion_of_sep h _ lo hi hsub hle hsep]
  have hr_split : Finset.range (h + 1) = insert 0 (Finset.Icc 1 h) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr_split, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul, zero_vadd_finset_int,
    Nat.sub_zero, zero_nsmul, add_zero]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_Icc.mp hk; rw [card_vadd_finset_int]
  rcases eq_or_lt_of_le hk'.2 with rfl | hklt
  · simp
  · have hdi : d i + k * W < a := by
      have := Finset.le_sup (f := d) (Finset.mem_univ i)
      have := Nat.mul_le_mul_right W (by omega : k ≤ H); rw [ha_eq]; omega
    exact card_nsmul_Icc_insert_add (by omega) (by omega) hdi (hJ_mem i).1 (hJ_mem i).2.1
      (hJ_mem i).2.2

private lemma fkz_step {H : ℕ} (hH : 1 ≤ H)
    (ih : ∀ (n : ℕ) (w : ℕ → Fin n → ℤ),
      ∃ (W : ℕ) (A : Fin n → Finset ℤ),
        (∀ i, (0 : ℤ) ∈ A i ∧ (W : ℤ) ∈ A i ∧ A i ⊆ Icc 0 (W : ℤ)) ∧
        ∀ h, 1 ≤ h → h ≤ H → ∀ i j : Fin n,
          (#(h • A i) : ℤ) - (#(h • A j) : ℤ) = w h i - w h j) :
    ∀ (n : ℕ) (w : ℕ → Fin n → ℤ),
      ∃ (W : ℕ) (A : Fin n → Finset ℤ),
        (∀ i, (0 : ℤ) ∈ A i ∧ (W : ℤ) ∈ A i ∧ A i ⊆ Icc 0 (W : ℤ)) ∧
        ∀ h, 1 ≤ h → h ≤ H + 1 → ∀ i j : Fin n,
          (#(h • A i) : ℤ) - (#(h • A j) : ℤ) = w h i - w h j := by
  intro n w
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun _ _ _ i ↦ i.elim0⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let w' : ℕ → Fin n → ℤ := fun h i ↦ if h ≤ 1 then w 1 i else w h i - w (h - 1) i
    obtain ⟨W, J, hJ_mem, hJ_diff⟩ := ih n w'
    have hJ_tele : ∀ h, 1 ≤ h → h ≤ H → ∀ i j : Fin n,
        (∑ k ∈ Finset.Icc 1 h, ((#(k • J i) : ℤ) - (#(k • J j) : ℤ))) = w h i - w h j := by
      intro h hh1 hhH i j
      induction h, hh1 using Nat.le_induction with
      | base => simpa [w'] using hJ_diff 1 le_rfl hH i j
      | succ k hk ihk =>
        rw [Finset.sum_Icc_succ_top (by omega), ihk (by omega), hJ_diff (k + 1) (by omega) hhH i j]
        simp only [w', show ¬ (k + 1 ≤ 1) by omega, ↓reduceIte, Nat.add_sub_cancel]; ring
    let target : Fin n → ℤ := fun i ↦ w (H + 1) i - w H i - (#((H + 1) • J i) : ℤ)
    let M_t : ℤ := Finset.univ.sup' Finset.univ_nonempty target
    let d : Fin n → ℕ := fun i ↦ (M_t - target i).toNat
    have hd_cast : ∀ i, (d i : ℤ) = M_t - target i := fun i ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_sup' target (Finset.mem_univ i)))
    let a : ℕ := Finset.univ.sup d + H * W + 2
    let b : Fin n → ℤ := fun i ↦ ((H + 1 : ℕ) : ℤ) * a + 1 - d i
    let X : Fin n → Finset ℤ := fun i ↦ Icc 0 (a : ℤ) ∪ {b i}
    let P : ℤ := ((H + 2 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 + W) + 1
    let A : Fin n → Finset ℤ := fun i ↦ X i ∪ (P +ᵥ J i)
    let W_new : ℕ := P.toNat + W
    have ha_eq : a = Finset.univ.sup d + H * W + 2 := rfl
    have hP_eq : P = ((H + 2 : ℕ) : ℤ) * (((H + 1 : ℕ) : ℤ) * a + 1 + W) + 1 := rfl
    have hP_pos : 1 ≤ P := by
      have h0 : (0 : ℤ) ≤ ((H + 1 : ℕ) : ℤ) * a + 1 + W := by positivity
      have h1 : (1 : ℤ) ≤ ((H + 2 : ℕ) : ℤ) := by omega
      rw [hP_eq]; nlinarith
    have hW_new : (W_new : ℤ) = P + W := by
      simp only [W_new, Nat.cast_add, Int.toNat_of_nonneg (by omega : 0 ≤ P)]
    have hb_bounds : ∀ i, (a : ℤ) < b i ∧ b i ≤ ((H + 1 : ℕ) : ℤ) * a + 1 := fun i ↦ by
      have hdi : d i ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ i)
      have ha : (H : ℤ) * a + a = ((H + 1 : ℕ) : ℤ) * a := by push_cast; ring
      have hHa : (a : ℤ) ≤ (H : ℤ) * a :=
        le_mul_of_one_le_left (Nat.cast_nonneg a) (by exact_mod_cast hH)
      have : a = Finset.univ.sup d + H * W + 2 := rfl
      simp only [b]; omega
    have hX_sub : ∀ i, X i ⊆ Icc 0 (((H + 1 : ℕ) : ℤ) * a + 1) := fun i z hz ↦ by
      rcases mem_union.mp hz with hz1 | hz2
      · have hz1' := mem_Icc.mp hz1
        have := (hb_bounds i).1; have := (hb_bounds i).2; exact mem_Icc.mpr ⟨hz1'.1, by omega⟩
      · rw [mem_singleton.mp hz2]; have := (hb_bounds i).1; have := (hb_bounds i).2
        exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hA_mem : ∀ i, (0 : ℤ) ∈ A i ∧ (W_new : ℤ) ∈ A i ∧ A i ⊆ Icc 0 (W_new : ℤ) := fun i ↦
      ⟨mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg a⟩)),
        mem_union_right _ (mem_vadd_finset.mpr ⟨W, (hJ_mem i).2.1, by rw [vadd_eq_add, hW_new]⟩),
        fun z hz ↦ by
          rcases mem_union.mp hz with hzX | hzJ
          · have hzX' := mem_Icc.mp (hX_sub i hzX)
            have hP_gt : ((H + 1 : ℕ) : ℤ) * a + 1 ≤ P + W := by
              have h0 : (0 : ℤ) ≤ ((H + 1 : ℕ) : ℤ) * a + 1 + W := by positivity
              have h12 : (1 : ℤ) ≤ ((H + 2 : ℕ) : ℤ) := by omega
              rw [hP_eq]; nlinarith
            exact mem_Icc.mpr ⟨hzX'.1, hzX'.2.trans (hW_new ▸ hP_gt)⟩
          · obtain ⟨w₀, hw₀, rfl⟩ := mem_vadd_finset.mp hzJ
            have hw₀' := mem_Icc.mp ((hJ_mem i).2.2 hw₀)
            simp only [vadd_eq_add, mem_Icc, hW_new]; omega⟩
    have hA_card := fkz_step_card P ha_eq hP_eq hJ_mem hX_sub
    refine ⟨W_new, A, hA_mem, fun h hh1 hh2 i j ↦ ?_⟩
    rw [hA_card h hh1 hh2 i, hA_card h hh1 hh2 j]
    rcases lt_or_eq_of_le hh2 with hhlt | rfl
    · have hX_eq : ∀ k : Fin n,
          #(h • (Icc 0 (a : ℤ) ∪ {((H + 1 : ℕ) : ℤ) * a + 1 - d k})) =
            ∑ r ∈ Finset.range (h + 1), ((h - r) * a + 1) := fun k ↦ by
        have hdk : d k + 0 * 0 < a := by
          have := Finset.le_sup (f := d) (Finset.mem_univ k); rw [ha_eq]; omega
        have h00 : (0 : ℤ) ∈ ({0} : Finset ℤ) := mem_singleton_self 0
        have hcard := card_nsmul_Icc_insert_add (H := H) (r := h) (k := 0) (d := d k) (a := a)
          (W := 0) hh1 (by omega) hdk h00 h00 (by simp)
        dsimp only at hcard
        have h0card : (#(0 : Finset ℤ)) = 1 := by simp
        rw [zero_nsmul, add_zero, h0card] at hcard; simp only [mul_zero, add_zero] at hcard
        rw [hcard, Finset.sum_range_succ, Nat.sub_self, zero_mul, zero_add, add_comm]
      rw [hX_eq i, hX_eq j]; push_cast
      have h_cancel : ∀ C D₁ D₂ : ℤ, (C + D₁) - (C + D₂) = D₁ - D₂ := fun _ _ _ ↦ by ring
      rw [h_cancel, ← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.Icc 1 h,
              ((∑ r ∈ Finset.range (h - k), (((h - k - r : ℕ) : ℤ) * a + k * W + 1) + #(k • J i)) -
               (∑ r ∈ Finset.range (h - k), (((h - k - r : ℕ) : ℤ) * a + k * W + 1) + #(k • J j)))
          = ∑ k ∈ Finset.Icc 1 h, ((#(k • J i) : ℤ) - (#(k • J j) : ℤ)) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = w h i - w h j := hJ_tele h hh1 (by omega) i j
    · have hdi : d i < a := by have := Finset.le_sup (f := d) (Finset.mem_univ i); rw [ha_eq]; omega
      have hdj : d j < a := by have := Finset.le_sup (f := d) (Finset.mem_univ j); rw [ha_eq]; omega
      have hXi := card_nsmul_Icc_insert_succ hH hdi
      have hXj := card_nsmul_Icc_insert_succ hH hdj
      dsimp only at hXi hXj
      have hIcc_split : Finset.Icc 1 (H + 1) = insert (H + 1) (Finset.Icc 1 H) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hpush_lhs : ∀ s : Fin n,
          ((#((H + 1) • (Icc 0 (a : ℤ) ∪ {((H + 1 : ℕ) : ℤ) * a + 1 - d s})) +
            ∑ k ∈ Finset.Icc 1 (H + 1),
              ((∑ j ∈ Finset.range (H + 1 - k), ((H + 1 - k - j) * a + k * W + 1)) +
                #(k • J s)) : ℕ) : ℤ) =
          (#((H + 1) • (Icc 0 (a : ℤ) ∪ {((H + 1 : ℕ) : ℤ) * a + 1 - d s})) : ℤ) +
            ∑ k ∈ Finset.Icc 1 (H + 1),
              ((∑ j ∈ Finset.range (H + 1 - k), (((H + 1 - k - j : ℕ) : ℤ) * a + k * W + 1)) +
                (#(k • J s) : ℤ)) := by
        intro s; push_cast; rfl
      rw [hpush_lhs i, hpush_lhs j, hXi, hXj, hIcc_split, Finset.sum_insert (by simp),
        Finset.sum_insert (by simp)]
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, zero_add]
      have hsum_tail :
          (∑ k ∈ Finset.Icc 1 H,
            ((∑ r ∈ Finset.range (H + 1 - k), (((H + 1 - k - r : ℕ) : ℤ) * a + k * W + 1)) +
              (#(k • J i) : ℤ))) -
          (∑ k ∈ Finset.Icc 1 H,
            ((∑ r ∈ Finset.range (H + 1 - k), (((H + 1 - k - r : ℕ) : ℤ) * a + k * W + 1)) +
              (#(k • J j) : ℤ))) =
          ∑ k ∈ Finset.Icc 1 H, ((#(k • J i) : ℤ) - (#(k • J j) : ℤ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hteleH := hJ_tele H hH le_rfl i j
      have hdi_cast := hd_cast i; have hdj_cast := hd_cast j
      dsimp only [target] at hdi_cast hdj_cast
      linarith

private theorem exists_card_nsmul_diff_eq_aux (H : ℕ) (hH : 1 ≤ H) :
    ∀ (n : ℕ) (w : ℕ → Fin n → ℤ),
      ∃ (W : ℕ) (A : Fin n → Finset ℤ),
        (∀ i, (0 : ℤ) ∈ A i ∧ (W : ℤ) ∈ A i ∧ A i ⊆ Icc 0 (W : ℤ)) ∧
        ∀ h, 1 ≤ h → h ≤ H → ∀ i j : Fin n,
          (#(h • A i) : ℤ) - (#(h • A j) : ℤ) = w h i - w h j := by
  induction H, hH using Nat.le_induction with
  | base => exact fkz_base
  | succ _ hH ih => exact fkz_step hH ih

/-- **Fox–Kravitz–Zhang sumset difference realization**: for any `n, H : ℕ` and any prescribed
differences `m : ℕ → ℕ → ℤ`, there exist nonempty finite sets `A : Fin n → Finset ℤ` such that
`(#(h • A i) : ℤ) - (#(h • A (i + 1)) : ℤ) = m i h` for all `i + 1 < n` and `1 ≤ h ≤ H`. -/
theorem exists_card_nsmul_sub_eq (n H : ℕ) (m : ℕ → ℕ → ℤ) :
    ∃ A : Fin n → Finset ℤ,
      (∀ i, (A i).Nonempty) ∧
      ∀ i (hi : i + 1 < n) h, 1 ≤ h → h ≤ H →
        (#(h • A ⟨i, Nat.lt_of_succ_lt hi⟩) : ℤ) - (#(h • A ⟨i + 1, hi⟩) : ℤ) = m i h := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · refine ⟨fun _ ↦ {0}, fun _ ↦ ⟨0, mem_singleton_self 0⟩, fun _ _ h hh1 hh0 ↦ by omega⟩
  · let w : ℕ → Fin n → ℤ := fun h i ↦ -∑ k ∈ Finset.range i.val, m k h
    obtain ⟨_, A, hA_mem, hA_diff⟩ := exists_card_nsmul_diff_eq_aux H hH n w
    refine ⟨A, fun i ↦ ⟨0, (hA_mem i).1⟩, fun i hi h hh1 hhH ↦ ?_⟩
    rw [hA_diff h hh1 hhH ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩]
    simp only [w, Finset.sum_range_succ]
    ring

/-- Concrete non-vacuity witness for `Finset.exists_card_nsmul_sub_eq` at `n = 2`, `H = 2`:
`A 0 = {0, 1, 2}` and `A 1 = {0, 1, 3}` satisfy `#(1 • A 0) - #(1 • A 1) = 0` and
`#(2 • A 0) - #(2 • A 1) = -1`. -/
theorem exists_card_nsmul_sub_eq_witness :
    let A : Fin 2 → Finset ℤ := ![{0, 1, 2}, {0, 1, 3}]
    (∀ i, (A i).Nonempty) ∧
      ((#(1 • A 0) : ℤ) - (#(1 • A 1) : ℤ) = 0) ∧
      ((#(2 • A 0) : ℤ) - (#(2 • A 1) : ℤ) = -1) := by
  decide

end FoxKravitzZhang

section PeringueyDeRoton

/-- **Péringuey–de Roton oscillating sumset race**: for every `m : ℕ`, there exist nonempty
finite sets `A, B ⊆ ℤ` of equal cardinality `#A = #B` and a strictly increasing sequence of
positive multiplicities `h 0 < h 1 < ... < h (m - 1)` along which `#(h i • A)` and `#(h i • B)`
alternate strictly in inequality direction (`<` for `Odd (i + 1)`, `>` for `Even (i + 1)`). -/
theorem exists_oscillating_card_nsmul (m : ℕ) :
    ∃ (A B : Finset ℤ) (h : Fin m → ℕ),
      A.Nonempty ∧ B.Nonempty ∧ StrictMono h ∧ (∀ i, 0 < h i) ∧ #A = #B ∧
      ∀ i : Fin m,
        (Odd (i.val + 1) → #(h i • A) < #(h i • B)) ∧
        (Even (i.val + 1) → #(h i • A) > #(h i • B)) := by
  let diff : ℕ → ℕ → ℤ := fun _ k ↦ if k ≤ 1 then 0 else if Even k then -1 else 1
  obtain ⟨C, hC_ne, hC_diff⟩ := exists_card_nsmul_sub_eq 2 (m + 1) diff
  let h : Fin m → ℕ := fun i ↦ i.val + 2
  refine ⟨C 0, C 1, h, hC_ne 0, hC_ne 1, fun i j hij ↦ by simpa [h] using hij,
    fun i ↦ by simp [h], ?_, fun i ↦ ?_⟩
  · have h1 := hC_diff 0 (by omega) 1 le_rfl (by omega)
    simp only [one_nsmul, diff, le_refl, ↓reduceIte] at h1
    change (#(C 0) : ℤ) - (#(C 1) : ℤ) = 0 at h1; omega
  · have hi := hC_diff 0 (by omega) (h i) (by simp [h]) (by dsimp [h]; omega)
    change (#(h i • C 0) : ℤ) - (#(h i • C 1) : ℤ) = diff 0 (h i) at hi
    have hne1 : ¬ h i ≤ 1 := by simp [h]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hev : Even (h i) := ⟨k + 1, by simp [h]; omega⟩
      simp only [diff, hne1, ↓reduceIte, hev] at hi; omega
    · have hnev : ¬ Even (h i) := fun ⟨r, hr⟩ ↦ by simp only [h] at hr; omega
      simp only [diff, hne1, ↓reduceIte, hnev] at hi; omega

end PeringueyDeRoton

section Kravitz

private lemma kravitz_base (n : ℕ) (d : Fin n → ℕ) (B : ℕ) (w : ℕ → Fin n → ℤ) :
    ∃ (D₀ : ℕ) (A : Fin n → Finset ℤ),
      B ≤ D₀ ∧
      (∀ i, (0 : ℤ) ∈ A i ∧ ((D₀ + d i : ℕ) : ℤ) ∈ A i ∧
        A i ⊆ Icc 0 ((D₀ + d i : ℕ) : ℤ)) ∧
      (∀ h : ℕ, 1 ≤ h → h ≤ 1 → ∀ i j : Fin n,
        (#(h • A i) : ℤ) - (#(h • A j) : ℤ) = (1 : ℕ) * (w h i - w h j)) ∧
      (∀ h : ℕ, 2 ≤ h → ∀ i : Fin n,
        h • A i = Icc 0 ((h : ℤ) * ((D₀ + d i : ℕ) : ℤ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨B, Fin.elim0, le_rfl, fun i ↦ i.elim0, fun _ _ _ i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let maxW : ℤ := Finset.univ.sup' Finset.univ_nonempty (w 1)
    let y : Fin n → ℕ := fun i ↦ (maxW - w 1 i).toNat
    have hy_cast : ∀ i, (y i : ℤ) = maxW - w 1 i := fun i ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_sup' (w 1) (Finset.mem_univ i)))
    let m : ℕ := B + Finset.univ.sup d + Finset.univ.sup y + 2
    let D₀ : ℕ := 7 * m
    let L : ℕ := 3 * m - 1
    let D : Fin n → ℕ := fun i ↦ D₀ + d i
    let Y : Fin n → Finset ℤ := fun i ↦ (Finset.range (y i)).image fun t : ℕ ↦ (m : ℤ) + t
    let S : Fin n → Finset ℤ := fun i ↦ Icc 0 (L : ℤ) \ Y i
    let T : Fin n → Finset ℤ := fun i ↦ Icc ((D i : ℤ) - L) (D i : ℤ)
    let A : Fin n → Finset ℤ := fun i ↦ S i ∪ T i
    have hm2 : 2 ≤ m := by dsimp [m]; omega
    have hL_val : L = 3 * m - 1 := rfl
    have hL_eq : (L : ℤ) = 3 * (m : ℤ) - 1 := by dsimp [L]; omega
    have hd_le : ∀ i, d i ≤ m := fun i ↦
      (Finset.le_sup (f := d) (Finset.mem_univ i)).trans (by dsimp [m]; omega)
    have hy_le : ∀ i, y i ≤ m - 2 := fun i ↦ by
      have := Finset.le_sup (f := y) (Finset.mem_univ i); dsimp [m]; omega
    have hD_lo : ∀ i, 7 * m ≤ D i := fun i ↦ by dsimp [D, D₀]; omega
    have hD_hi : ∀ i, D i ≤ 8 * m := fun i ↦ by have := hd_le i; dsimp [D, D₀]; omega
    have hLD : ∀ i, L ≤ D i := fun i ↦ by have := hD_lo i; dsimp [L]; omega
    have hY_sub : ∀ i, Y i ⊆ Icc (m : ℤ) (2 * (m : ℤ) - 1) := fun i z hz ↦ by
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      have ht' := mem_range.mp ht; have := hy_le i; exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hY_prop : ∀ i, ∃ x ∈ Icc (m : ℤ) (2 * (m : ℤ) - 1), x ∉ Y i := fun i ↦ by
      refine ⟨2 * (m : ℤ) - 1, mem_Icc.mpr ⟨by omega, by omega⟩, fun hmem ↦ ?_⟩
      obtain ⟨t, ht, heq⟩ := mem_image.mp hmem
      have ht' := mem_range.mp ht; have := hy_le i; omega
    have h0S : ∀ i, (0 : ℤ) ∈ S i := fun i ↦ mem_sdiff.mpr
      ⟨mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg L⟩,
        fun h ↦ by have := mem_Icc.mp (hY_sub i h); omega⟩
    have hLS : ∀ i, (L : ℤ) ∈ S i := fun i ↦ mem_sdiff.mpr
      ⟨mem_Icc.mpr ⟨Nat.cast_nonneg L, le_rfl⟩,
        fun h ↦ by have := mem_Icc.mp (hY_sub i h); omega⟩
    have hDisj : ∀ i, Disjoint (S i) (T i) := fun i ↦ Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      have h1' := mem_Icc.mp (sdiff_subset h1); have h2' := mem_Icc.mp h2
      have := hD_lo i; rw [hL_val] at *; omega
    refine ⟨D₀, A, by dsimp [D₀, m]; omega, fun i ↦ ⟨mem_union_left _ (h0S i),
      mem_union_right _ (mem_Icc.mpr ⟨sub_le_self _ (Nat.cast_nonneg L), le_rfl⟩),
      fun z hz ↦ ?_⟩, ?_, ?_⟩
    · have hLDz : (L : ℤ) ≤ (D i : ℤ) := by exact_mod_cast hLD i
      rcases mem_union.mp hz with hz1 | hz2
      · have hz1' := mem_Icc.mp (sdiff_subset hz1)
        exact mem_Icc.mpr ⟨hz1'.1, hz1'.2.trans hLDz⟩
      · have hz2' := mem_Icc.mp hz2
        exact mem_Icc.mpr ⟨(sub_nonneg.mpr hLDz).trans hz2'.1, hz2'.2⟩
    · intro h hh1 hh2 i j
      have : h = 1 := by omega
      subst this; simp only [one_nsmul, Nat.cast_one, one_mul]
      have hcard : ∀ k : Fin n, #(A k) = 6 * m - y k := fun k ↦ by
        have hY_Icc : Y k ⊆ Icc 0 (L : ℤ) := fun z hz ↦ by
          have := mem_Icc.mp (hY_sub k hz); rw [hL_eq]; exact mem_Icc.mpr ⟨by omega, by omega⟩
        have hY_card : #(Y k) = y k := by
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
        have hSk : #(S k) = 3 * m - y k := by
          rw [Finset.card_sdiff_of_subset hY_Icc, Int.card_Icc, sub_zero, hL_eq,
            show 3 * (m : ℤ) - 1 + 1 = (3 * m : ℕ) by push_cast; ring,
            Int.toNat_natCast, hY_card]
        have hTk : #(T k) = 3 * m := by
          rw [Int.card_Icc, show (D k : ℤ) - (L : ℤ) = (D k : ℤ) - L from rfl]
          have hL_nn : (0 : ℤ) ≤ L := Nat.cast_nonneg L
          rw [show (D k : ℤ) + 1 - ((D k : ℤ) - L) = ((L + 1 : ℕ) : ℤ) by push_cast; ring,
            Int.toNat_natCast, hL_val]; omega
        rw [Finset.card_union_of_disjoint (hDisj k), hSk, hTk]
        have := hy_le k; omega
      have hy_le6 : ∀ k, y k ≤ 6 * m := fun k ↦ (hy_le k).trans (by omega)
      rw [hcard i, hcard j, Nat.cast_sub (hy_le6 i), Nat.cast_sub (hy_le6 j),
        hy_cast i, hy_cast j]; ring
    · intro h hh2 i
      have hS_full : h • S i = Icc 0 ((h : ℤ) * L) := by
        have hns := nsmul_Icc_sdiff_eq hm2 (hY_sub i) (hY_prop i) hh2
        change h • (Icc 0 (3 * (m : ℤ) - 1) \ Y i) = Icc 0 ((h : ℤ) * (3 * (m : ℤ) - 1)) at hns
        rwa [← hL_eq] at hns
      refine union_Icc_nsmul_eq_Icc (h0S i) (hLS i) sdiff_subset le_rfl (hLD i) hh2 hS_full ?_
      intro k hk
      have hDi_le : (D i : ℤ) ≤ 8 * (m : ℤ) := by exact_mod_cast hD_hi i
      have h3L : 3 * (L : ℤ) ≤ ((h + 1 : ℕ) : ℤ) * L :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 3 ≤ h + 1)) (Nat.cast_nonneg L)
      have h_exp : ((h + 1 : ℕ) : ℤ) * L = ((h - k : ℕ) : ℤ) * L + ((k + 1 : ℕ) : ℤ) * L := by
        have : h + 1 = (h - k) + (k + 1) := by omega
        rw [this, Nat.cast_add]; ring
      have h_step : ((k + 1 : ℕ) : ℤ) * ((D i : ℤ) - L) =
          (k : ℤ) * (D i : ℤ) + (D i : ℤ) - ((k + 1 : ℕ) : ℤ) * L := by push_cast; ring
      linarith

private lemma kravitz_step {H M : ℕ} (_hH : 1 ≤ H) (hM : 1 ≤ M)
    (ih : ∀ (n : ℕ) (d : Fin n → ℕ) (B : ℕ) (w : ℕ → Fin n → ℤ),
      ∃ (D₀ : ℕ) (A : Fin n → Finset ℤ),
        B ≤ D₀ ∧
        (∀ i, (0 : ℤ) ∈ A i ∧ ((D₀ + d i : ℕ) : ℤ) ∈ A i ∧
          A i ⊆ Icc 0 ((D₀ + d i : ℕ) : ℤ)) ∧
        (∀ h, 1 ≤ h → h ≤ H → ∀ i j : Fin n,
          (#(h • A i) : ℤ) - (#(h • A j) : ℤ) = (M : ℤ) * (w h i - w h j)) ∧
        (∀ h, H + 1 ≤ h → ∀ i : Fin n,
          h • A i = Icc 0 ((h : ℤ) * ((D₀ + d i : ℕ) : ℤ)))) :
    ∃ M' : ℕ, 1 ≤ M' ∧
      ∀ (n : ℕ) (d : Fin n → ℕ) (B : ℕ) (w : ℕ → Fin n → ℤ),
        ∃ (D₀ : ℕ) (A : Fin n → Finset ℤ),
          B ≤ D₀ ∧
          (∀ i, (0 : ℤ) ∈ A i ∧ ((D₀ + d i : ℕ) : ℤ) ∈ A i ∧
            A i ⊆ Icc 0 ((D₀ + d i : ℕ) : ℤ)) ∧
          (∀ h, 1 ≤ h → h ≤ H + 1 → ∀ i j : Fin n,
            (#(h • A i) : ℤ) - (#(h • A j) : ℤ) = (M' : ℤ) * (w h i - w h j)) ∧
          (∀ h, H + 2 ≤ h → ∀ i : Fin n,
            h • A i = Icc 0 ((h : ℤ) * ((D₀ + d i : ℕ) : ℤ))) := by
  let K : ℕ := (H + 1) * (H + 2) / 2
  have hdiv2 : ∀ t : ℕ, 2 ∣ t * (t + 1) := fun t ↦ by
    rcases Nat.even_or_odd t with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r * (2 * r + 1), by ring⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  have h2K : 2 * K = (H + 1) * (H + 2) := Nat.mul_div_cancel' (hdiv2 (H + 1))
  have h2K' : 2 * ((H + 1) * H / 2) = (H + 1) * H := by
    rw [Nat.mul_comm (H + 1) H]; exact Nat.mul_div_cancel' (hdiv2 H)
  have h_mul : (H + 1) * (H + 2) = 2 * (H + 1) + (H + 1) * H := by ring
  have hK_split : K = (H + 1) + (H + 1) * H / 2 := by omega
  have hK_pos : 1 ≤ K := by omega
  refine ⟨K * M, Nat.mul_pos hK_pos hM, fun n d B w ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨B, Fin.elim0, le_rfl, fun i ↦ i.elim0, fun _ _ _ i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let minW : ℤ := Finset.univ.inf' Finset.univ_nonempty (w (H + 1))
    let d' : Fin n → ℕ := fun i ↦ M * (w (H + 1) i - minW).toNat
    have hd'_cast : ∀ i, (d' i : ℤ) = (M : ℤ) * (w (H + 1) i - minW) := fun i ↦ by
      dsimp [d']
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le (w (H + 1)) (Finset.mem_univ i)))]
    let w' : ℕ → Fin n → ℤ := fun h i ↦
      (K : ℤ) * w h i - ((h * (h - 1) / 2 : ℕ) : ℤ) * w (H + 1) i
    let dMax : ℕ := Finset.univ.sup d
    let d'Max : ℕ := Finset.univ.sup d'
    let B' : ℕ := B + 2 * dMax + 2 * (H + 2) * (d'Max + 1) + 10
    obtain ⟨D'₀, J, hD'₀, hJ_mem, hJ_diff, hJ_full⟩ := ih n d' B' w'
    let L : ℕ := D'₀ + d'Max
    let D₀ : ℕ := (H + 2) * L + L / 2
    let D' : Fin n → ℕ := fun i ↦ D'₀ + d' i
    let D : Fin n → ℕ := fun i ↦ D₀ + d i
    let A : Fin n → Finset ℤ := fun i ↦ J i ∪ Icc ((D i : ℤ) - L) (D i : ℤ)
    have hD'_eq : ∀ i, D' i = D'₀ + d' i := fun _ ↦ rfl
    have hD₀_eq : D₀ = (H + 2) * L + L / 2 := rfl
    have hD_eq : ∀ i, D i = D₀ + d i := fun _ ↦ rfl
    have hL_eq : L = D'₀ + d'Max := rfl
    have hB'_eq : B' = B + 2 * dMax + 2 * ((H + 2) * (d'Max + 1)) + 10 := by dsimp [B']; ring
    have hD'_le_L : ∀ i, D' i ≤ L := fun i ↦ by
      have := Finset.le_sup (f := d') (Finset.mem_univ i); rw [hD'_eq i, hL_eq]; omega
    have hL_ge : B' ≤ L := by rw [hL_eq]; omega
    have hLD₀ : L ≤ D₀ := Nat.le_trans (Nat.le_mul_of_pos_left L (by omega : 0 < H + 2))
      (by rw [hD₀_eq]; exact Nat.le_add_right _ _)
    have hLD : ∀ i, L ≤ D i := fun i ↦ hLD₀.trans (by rw [hD_eq i]; exact Nat.le_add_right _ _)
    have hB_le : B ≤ D₀ := le_trans (by rw [hB'_eq] at hL_ge; omega) hLD₀
    have hL_half : 2 * (dMax + (H + 2) * d'Max + 4) ≤ L := by
      have h1 : (H + 2) * d'Max ≤ (H + 2) * (d'Max + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    refine ⟨D₀, A, hB_le, fun i ↦ ⟨mem_union_left _ (hJ_mem i).1,
      mem_union_right _ (mem_Icc.mpr ⟨sub_le_self _ (Nat.cast_nonneg L), le_rfl⟩),
      fun z hz ↦ ?_⟩, ?_, ?_⟩
    · have hLDz : (L : ℤ) ≤ (D i : ℤ) := by exact_mod_cast hLD i
      rcases mem_union.mp hz with hz1 | hz2
      · have hz1' := mem_Icc.mp ((hJ_mem i).2.2 hz1)
        exact mem_Icc.mpr ⟨hz1'.1, hz1'.2.trans (by exact_mod_cast (hD'_le_L i).trans (hLD i))⟩
      · have hz2' := mem_Icc.mp hz2
        exact mem_Icc.mpr ⟨(sub_nonneg.mpr hLDz).trans hz2'.1, hz2'.2⟩
    · intro h hh1 hh2 i j
      have hsep_bd : ∀ s, (h + 1) * L < D s := fun s ↦ by
        have := Nat.mul_le_mul_right L (by omega : h + 1 ≤ H + 2); have := hD_eq s; omega
      rw [union_Icc_nsmul_card (hJ_mem i).1 (hJ_mem i).2.1 (hJ_mem i).2.2 (hD'_le_L i) (hLD i)
          hh1 (hsep_bd i),
        union_Icc_nsmul_card (hJ_mem j).1 (hJ_mem j).2.1 (hJ_mem j).2.2 (hD'_le_L j) (hLD j)
          hh1 (hsep_bd j)]
      have hsum_d' :
          (∑ k ∈ Finset.Icc 1 h, ((h - k : ℕ) : ℤ) * (D' i : ℤ)) -
          (∑ k ∈ Finset.Icc 1 h, ((h - k : ℕ) : ℤ) * (D' j : ℤ)) =
          ((h * (h - 1) / 2 : ℕ) : ℤ) * ((d' i : ℤ) - (d' j : ℤ)) := by
        have h1 : ∀ k ∈ Finset.Icc 1 h,
            ((h - k : ℕ) : ℤ) * (D' i : ℤ) - ((h - k : ℕ) : ℤ) * (D' j : ℤ) =
            ((h - k : ℕ) : ℤ) * ((d' i : ℤ) - (d' j : ℤ)) := fun k _ ↦ by
          simp only [D', Nat.cast_add]; ring
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl h1, ← Finset.sum_mul]
        congr 1; exact_mod_cast sum_Icc_one_sub h
      have hpush : ∀ s : Fin n,
          ((#(h • J s) + ∑ k ∈ Finset.Icc 1 h, ((h - k) * D' s + k * L + 1) : ℕ) : ℤ) =
          (#(h • J s) : ℤ) + ∑ k ∈ Finset.Icc 1 h, ((h - k : ℕ) : ℤ) * (D' s : ℤ) +
            ∑ k ∈ Finset.Icc 1 h, ((k : ℤ) * L + 1) := by
        intro s; push_cast; simp only [← Finset.sum_add_distrib, add_assoc]
      rw [hpush i, hpush j, show
          ((#(h • J i) : ℤ) + ∑ k ∈ Finset.Icc 1 h, ((h - k : ℕ) : ℤ) * (D' i : ℤ) +
            ∑ k ∈ Finset.Icc 1 h, ((k : ℤ) * L + 1)) -
          ((#(h • J j) : ℤ) + ∑ k ∈ Finset.Icc 1 h, ((h - k : ℕ) : ℤ) * (D' j : ℤ) +
            ∑ k ∈ Finset.Icc 1 h, ((k : ℤ) * L + 1)) =
          ((#(h • J i) : ℤ) - (#(h • J j) : ℤ)) +
            ((h * (h - 1) / 2 : ℕ) : ℤ) * ((d' i : ℤ) - (d' j : ℤ)) by linarith [hsum_d']]
      rcases lt_or_eq_of_le hh2 with hhlt | rfl
      · rw [hJ_diff h hh1 (by omega) i j, hd'_cast i, hd'_cast j]; simp only [w']; push_cast; ring
      · have hJi : (#((H + 1) • J i) : ℤ) = ((H + 1 : ℕ) : ℤ) * (D' i : ℤ) + 1 := by
          rw [hJ_full (H + 1) le_rfl i, Int.card_Icc, sub_zero,
            Int.toNat_of_nonneg (by positivity), hD'_eq i]
        have hJj : (#((H + 1) • J j) : ℤ) = ((H + 1 : ℕ) : ℤ) * (D' j : ℤ) + 1 := by
          rw [hJ_full (H + 1) le_rfl j, Int.card_Icc, sub_zero,
            Int.toNat_of_nonneg (by positivity), hD'_eq j]
        have hD'diff : (D' i : ℤ) - (D' j : ℤ) = (d' i : ℤ) - (d' j : ℤ) := by
          simp only [D', Nat.cast_add]; ring
        have hK' : ((K : ℕ) : ℤ) = ((H + 1 : ℕ) : ℤ) + (((H + 1) * H / 2 : ℕ) : ℤ) := by
          exact_mod_cast hK_split
        have hmul_eq : ((H + 1 : ℕ) : ℤ) * (D' i : ℤ) + 1 -
            (((H + 1 : ℕ) : ℤ) * (D' j : ℤ) + 1) =
            ((H + 1 : ℕ) : ℤ) * ((d' i : ℤ) - (d' j : ℤ)) := by rw [← hD'diff]; ring
        rw [hJi, hJj, hmul_eq, show H + 1 - 1 = H from rfl, ← add_mul, ← hK',
          hd'_cast i, hd'_cast j]; push_cast; ring
    · intro h hh2 i
      refine union_Icc_nsmul_eq_Icc (hJ_mem i).1 (hJ_mem i).2.1 (hJ_mem i).2.2 (hD'_le_L i)
        (hLD i) (by omega) (hJ_full h (by omega) i) ?_
      intro k hk
      have hDi_le : D i ≤ (H + 2) * L + L / 2 + dMax := by
        have := Finset.le_sup (f := d) (Finset.mem_univ i); rw [hD_eq i, hD₀_eq]; omega
      have hnat : D i ≤ (k + 1) * L + (h - k) * D' i := by
        rcases le_or_gt (H + 2) k with hk_ge | hk_lt
        · have h1 : (H + 3) * L ≤ (k + 1) * L := Nat.mul_le_mul_right L (by omega)
          have h3 : (H + 3) * L = (H + 2) * L + L := by ring
          exact hDi_le.trans ((by omega : (H + 2) * L + L / 2 + dMax ≤ (H + 3) * L).trans
            (h1.trans (Nat.le_add_right _ _)))
        · have hprod1 : (H + 2 - k) * (L - d'Max) ≤ (h - k) * D' i :=
            Nat.mul_le_mul (by omega) (by rw [hD'_eq i, hL_eq]; omega)
          have h_exp : (H + 2) * L + L = (k + 1) * L + (H + 2 - k) * L := by
            have : H + 3 = (k + 1) + (H + 2 - k) := by omega
            rw [← Nat.add_mul, ← this]; ring
          have h_sub : (H + 2 - k) * (L - d'Max) + (H + 2 - k) * d'Max = (H + 2 - k) * L := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by rw [hL_eq]; omega)]
          have h_d' := Nat.mul_le_mul_right d'Max (by omega : H + 2 - k ≤ H + 2)
          omega
      have hint : (D i : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * L + ((h - k : ℕ) : ℤ) * D' i := by
        exact_mod_cast hnat
      have hstep : ((k + 1 : ℕ) : ℤ) * ((D i : ℤ) - L) =
          (k : ℤ) * (D i : ℤ) + (D i : ℤ) - ((k + 1 : ℕ) : ℤ) * L := by push_cast; ring
      linarith

private theorem exists_kravitz_realization (H : ℕ) (hH : 1 ≤ H) :
    ∃ M : ℕ, 1 ≤ M ∧
      ∀ (n : ℕ) (d : Fin n → ℕ) (B : ℕ) (w : ℕ → Fin n → ℤ),
        ∃ (D₀ : ℕ) (A : Fin n → Finset ℤ),
          B ≤ D₀ ∧
          (∀ i, (0 : ℤ) ∈ A i ∧ ((D₀ + d i : ℕ) : ℤ) ∈ A i ∧
            A i ⊆ Icc 0 ((D₀ + d i : ℕ) : ℤ)) ∧
          (∀ h, 1 ≤ h → h ≤ H → ∀ i j : Fin n,
            (#(h • A i) : ℤ) - (#(h • A j) : ℤ) = (M : ℤ) * (w h i - w h j)) ∧
          (∀ h, H + 1 ≤ h → ∀ i : Fin n,
            h • A i = Icc 0 ((h : ℤ) * ((D₀ + d i : ℕ) : ℤ))) := by
  induction H, hH using Nat.le_induction with
  | base => exact ⟨1, le_rfl, kravitz_base⟩
  | succ _ hH ih =>
    obtain ⟨M, hM, ih_spec⟩ := ih
    exact kravitz_step hH hM ih_spec

/-- **Kravitz's sumset-size race theorem**: for any `n, H : ℕ`, any finite sequence of `n`-tuples
`u 1, ..., u H : Fin n → ℤ`, and any asymptotic `n`-tuple `uInf : Fin n → ℤ`, there exist
nonempty finite sets `A : Fin n → Finset ℤ` such that the order normalization of `i ↦ #(h • A i)`
agrees with `Tuple.orderNorm (u h)` for `1 ≤ h ≤ H` and with `Tuple.orderNorm uInf` for all
`h > H`. -/
theorem exists_orderNorm_card_nsmul_eq (n H : ℕ) (u : ℕ → Fin n → ℤ) (uInf : Fin n → ℤ) :
    ∃ A : Fin n → Finset ℤ,
      (∀ i, (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm (u h)) ∧
      (∀ h, H < h → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm uInf) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun _ _ _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ Subsingleton.elim _ _⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let minInf : ℤ := Finset.univ.inf' Finset.univ_nonempty uInf
    let d : Fin n → ℕ := fun i ↦ (uInf i - minInf).toNat
    have hd_cast : ∀ i, (d i : ℤ) = uInf i - minInf := fun i ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.inf'_le uInf (Finset.mem_univ i)))
    rcases Nat.eq_zero_or_pos H with rfl | hH
    · let A : Fin n → Finset ℤ := fun i ↦ Icc 0 (d i : ℤ)
      refine ⟨A, fun i ↦ ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg _⟩⟩,
        fun _ h1 h0 ↦ by omega, fun h hh ↦ (Tuple.orderNorm_eq_orderNorm_iff _ _).mpr fun i j ↦ ?_⟩
      have hcard : ∀ s : Fin n, #(h • A s) = h * d s + 1 := fun s ↦ by
        rw [nsmul_Icc_int (Nat.cast_nonneg _) hh, mul_zero, Int.card_Icc]; omega
      rw [hcard i, hcard j]
      exact ⟨fun hle ↦ by
          have := Nat.le_of_mul_le_mul_left (by omega : h * d i ≤ h * d j) hh
          rw [← Int.ofNat_le, hd_cast i, hd_cast j] at this; omega,
        fun hle ↦ by
          have : (d i : ℤ) ≤ d j := by rw [hd_cast i, hd_cast j]; omega
          exact Nat.add_le_add_right (Nat.mul_le_mul_left h (Int.ofNat_le.mp this)) 1⟩
    · obtain ⟨M, hM, hreal⟩ := exists_kravitz_realization H hH
      obtain ⟨D₀, A, _, hA_mem, hA_diff, hA_full⟩ := hreal n d 0 u
      refine ⟨A, fun i ↦ ⟨0, (hA_mem i).1⟩,
        fun h hh1 hh2 ↦ (Tuple.orderNorm_eq_orderNorm_iff _ _).mpr fun i j ↦ ?_,
        fun h hh ↦ (Tuple.orderNorm_eq_orderNorm_iff _ _).mpr fun i j ↦ ?_⟩
      · have hM_pos : (0 : ℤ) < M := by exact_mod_cast hM
        rw [← Int.ofNat_le]
        refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
        · have : 0 ≤ (M : ℤ) * (u h j - u h i) := by have := hA_diff h hh1 hh2 j i; omega
          nlinarith
        · have : (M : ℤ) * (u h i - u h j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hM_pos.le (sub_nonpos.mpr hle)
          have := hA_diff h hh1 hh2 i j; omega
      · have hcard : ∀ s : Fin n, #(h • A s) = h * (D₀ + d s) + 1 := fun s ↦ by
          rw [hA_full h hh s, Int.card_Icc]; omega
        rw [hcard i, hcard j]
        exact ⟨fun hle ↦ by
            have := Nat.le_of_mul_le_mul_left (by omega : h * (D₀ + d i) ≤ h * (D₀ + d j))
              (by omega : 0 < h)
            have : d i ≤ d j := by omega
            rw [← Int.ofNat_le, hd_cast i, hd_cast j] at this; omega,
          fun hle ↦ by
            have : d i ≤ d j := by rw [← Int.ofNat_le, hd_cast i, hd_cast j]; omega
            exact Nat.add_le_add_right (Nat.mul_le_mul_left h (by omega)) 1⟩

/-- Natural-number version of `Finset.exists_orderNorm_card_nsmul_eq`: realizing any prescribed
sequence of `ℕ`-valued order-normalized profiles `u 1, ..., u H` and asymptotic profile `uInf`. -/
theorem exists_orderNorm_card_nsmul_eq_nat (n H : ℕ) (u : ℕ → Fin n → ℕ) (uInf : Fin n → ℕ) :
    ∃ A : Fin n → Finset ℤ,
      (∀ i, (A i).Nonempty) ∧
      (∀ h, 1 ≤ h → h ≤ H → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm (u h)) ∧
      (∀ h, H < h → Tuple.orderNorm (fun i ↦ #(h • A i)) = Tuple.orderNorm uInf) := by
  obtain ⟨A, hA_ne, h_le, h_gt⟩ :=
    exists_orderNorm_card_nsmul_eq n H (fun h i ↦ (u h i : ℤ)) (fun i ↦ (uInf i : ℤ))
  exact ⟨A, hA_ne,
    fun h hh1 hh2 ↦ (h_le h hh1 hh2).trans
      (Tuple.orderNorm_comp_of_strictMono Nat.strictMono_cast _),
    fun h hh ↦ (h_gt h hh).trans (Tuple.orderNorm_comp_of_strictMono Nat.strictMono_cast _)⟩

end Kravitz

end Finset
