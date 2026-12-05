module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import PaperLib.InformationTheory.Coding.ReedSolomon

import Mathlib.FieldTheory.Finite.GaloisField
import PaperLib.InformationTheory.Coding.SelfDualGRSCode.NodalKernel
import PaperLib.InformationTheory.Coding.SelfDualGRSCode.ShiftPolyChar
import PaperLib.InformationTheory.Coding.SelfDualGRSCode.WeilShiftBound

/-!
# Paley Shift Square-Count Bounds, Ordered Square-Difference Loci, and MDS Self-Dual GRS Codes

This module proves quantitative Paley shift square-count bounds, existence of ordered
square-difference evaluation tuples, and MDS Euclidean self-dual GRS code constructions.

## Main definitions

* `PaperLib.FiniteField.paleyShiftSquareCount`: the number of elements `x ∈ F \ A` such that
  `x - a` is a nonzero square for every `a ∈ A`.

## Main results

* **Paley shift square-count bound**: `PaperLib.FiniteField.abs_paleyShiftSquareCount_sub_le` and
  `PaperLib.FiniteField.abs_paleyShiftSquareCount_image_sub_le`, bounding
  `|N - q / 2^(n - 1)| ≤ ((n - 3) / 2 + 1 / 2^(n - 1)) * √q + (n - 1) / 2`.
* **Ordered square-difference evaluation tuples**:
  `PaperLib.FiniteField.exists_injective_isSquare_sub_of_lt`, proving over **every** finite field
  `F` (even or odd characteristic) that whenever `4 ^ n * n ^ 2 ≤ Fintype.card F`, there exist
  `n` distinct elements `α_0, …, α_{n-1} ∈ F` such that `α_j - α_i` is a nonzero square for all
  `i < j`.
* **MDS Euclidean self-dual GRS codes for even `q` (`n ≤ q`) and `q ≡ 1 (mod 4)` (`4^n n^2 ≤ q`)**:
  `PaperLib.Coding.exists_mds_isSelfDual_grsCode_of_even_card` and
  `PaperLib.Coding.exists_mds_isSelfDual_grsCode_of_card_mod_four_eq_one`.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996,
  DOI: 10.1017/CBO9780511525926.
* A. Zhang and K. Feng, *A Unified Approach to Construct MDS Self-Dual Codes via Reed-Solomon
  Codes*, IEEE Trans. Inform. Theory **66** (2020), no. 6, 3650–3656,
  DOI: 10.1109/TIT.2020.2963975.
-/

public section

noncomputable section

namespace PaperLib.FiniteField

open _root_.FiniteField

/-! ### Combinatorial weighted binomial identity and Paley shift square count -/

private lemma sum_powerset_card_ge_two_sub_one {α : Type*} (A : Finset α) :
    (∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), ((S.card - 1 : ℕ) : ℝ)) / 2 ^ A.card =
      ((A.card : ℝ) - 2) / 2 + 1 / 2 ^ A.card := by
  classical
  set m := A.card
  have h1 :
      ∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), ((S.card - 1 : ℕ) : ℝ) =
        ∑ S ∈ A.powerset, (S.card : ℝ) - (2 ^ m - 1 : ℝ) := by
    have hsplit : A.powerset =
        A.powerset.filter (fun S ↦ S.card = 0) ∪
          (A.powerset.filter (fun S ↦ S.card = 1) ∪
            A.powerset.filter (fun S ↦ 2 ≤ S.card)) := by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h ↦ by have : S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card := by omega
                        rcases this with h0 | h1 | h2
                        · exact Or.inl ⟨h, h0⟩
                        · exact Or.inr (Or.inl ⟨h, h1⟩)
                        · exact Or.inr (Or.inr ⟨h, h2⟩),
        fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    have hd01 : Disjoint (A.powerset.filter fun S ↦ S.card = 0)
        (A.powerset.filter (fun S ↦ S.card = 1) ∪ A.powerset.filter (fun S ↦ 2 ≤ S.card)) := by
      rw [Finset.disjoint_left]
      intro S h0 h12
      have hc0 := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; omega
      · have := (Finset.mem_filter.mp h2).2; omega
    have hd12 : Disjoint (A.powerset.filter fun S ↦ S.card = 1)
        (A.powerset.filter fun S ↦ 2 ≤ S.card) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have h0_eq : A.powerset.filter (fun S ↦ S.card = 0) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset A, h⟩⟩
    have hsum_all : ∑ S ∈ A.powerset, (S.card : ℝ) =
        ∑ _S ∈ A.powerset.filter (fun S ↦ S.card = 1), (1 : ℝ) +
          ∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), (S.card : ℝ) := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hd01, Finset.sum_union hd12, h0_eq, Finset.sum_singleton,
        Finset.card_empty, Nat.cast_zero, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2, Nat.cast_one]
    have hcard_all : (2 ^ m : ℝ) =
        1 + ∑ _S ∈ A.powerset.filter (fun S ↦ S.card = 1), (1 : ℝ) +
          ∑ _S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), (1 : ℝ) := by
      have hc := congrArg (fun T : Finset (Finset α) ↦ (T.card : ℝ)) hsplit
      rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat,
        Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd12, h0_eq,
        Finset.card_singleton] at hc
      push_cast at hc
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    have hsub_sum :
        ∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), ((S.card - 1 : ℕ) : ℝ) =
          ∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), (S.card : ℝ) -
            ∑ _S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), (1 : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have h2 := (Finset.mem_filter.mp hS).2
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
    linarith
  have hsum_card : ∑ S ∈ A.powerset, (S.card : ℝ) = (m : ℝ) * 2 ^ (m - 1) := by
    rcases Nat.eq_zero_or_pos m with hm0 | _hm_pos
    · have hA0 : A = ∅ := Finset.card_eq_zero.mp hm0
      subst hA0; simp [m]
    · have hswap :
          ∑ S ∈ A.powerset, (S.card : ℝ) =
            ∑ a ∈ A, ((A.powerset.filter fun S ↦ a ∈ S).card : ℝ) := by
        have hsc : ∀ S ∈ A.powerset, (S.card : ℝ) =
            ∑ a ∈ A, if a ∈ S then (1 : ℝ) else 0 := by
          intro S hSA
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hSA),
            Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hsc, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      have hper_a : ∀ a ∈ A, (A.powerset.filter fun S ↦ a ∈ S).card = 2 ^ (m - 1) := by
        intro a ha
        have hcard_er : (A.erase a).card = m - 1 := Finset.card_erase_of_mem ha
        rw [← hcard_er, ← Finset.card_powerset]
        refine Finset.card_bij (fun S _ ↦ S.erase a)
          (fun S hS ↦ Finset.mem_powerset.mpr
            (Finset.erase_subset_erase a (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)))
          (fun S₁ hS₁ S₂ hS₂ heq ↦ by
            rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
              ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq])
          (fun T hT ↦ ⟨insert a T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset_iff.mpr
              ⟨ha, (Finset.mem_powerset.mp hT).trans (Finset.erase_subset a A)⟩),
            Finset.mem_insert_self a T⟩,
            Finset.erase_insert (fun haT ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hT haT)).1
              rfl)⟩)
      rw [hswap, Finset.sum_congr rfl fun a ha ↦ by rw [hper_a a ha],
        Finset.sum_const, nsmul_eq_mul]
      push_cast; rfl
  rw [h1, hsum_card]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0]; norm_num
  · have h2pow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
    have hpos : (2 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h2pow]
    field_simp [hpos]
    ring

/-- Number of elements `x ∈ F \ A` such that `quadraticChar F (x - a) = 1` (i.e. `x - a` is a
nonzero square in `F`) for every `a ∈ A`. -/
def paleyShiftSquareCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) : ℕ :=
  (Finset.univ.filter fun x : F ↦ x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = 1).card

/-- Explicit filter-cardinality formula for `paleyShiftSquareCount A`. -/
theorem paleyShiftSquareCount_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) :
    paleyShiftSquareCount A =
      (Finset.univ.filter fun x : F ↦ x ∉ A ∧ ∀ a ∈ A, quadraticChar F (x - a) = 1).card :=
  (rfl)

/-- For the empty shift set, `paleyShiftSquareCount ∅ = Fintype.card F`. -/
@[simp]
theorem paleyShiftSquareCount_empty {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    paleyShiftSquareCount (∅ : Finset F) = Fintype.card F := by
  simp [paleyShiftSquareCount_def]

private lemma sum_prod_one_add_quadraticChar_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (A : Finset F) :
    ∑ x : F, (∏ a ∈ A, (1 + (quadraticChar F (x - a) : ℝ))) =
      (Fintype.card F : ℝ) + ∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card),
        ∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ) := by
  have hind_pow : ∀ x : F, (∏ a ∈ A, (1 + (quadraticChar F (x - a) : ℝ))) =
      ∑ S ∈ A.powerset, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ) := by
    intro x
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_prod (quadraticChar F), Int.cast_prod]
  simp_rw [hind_pow]
  rw [Finset.sum_comm]
  have hsplit : A.powerset =
      {∅} ∪ (A.powerset.filter (fun S ↦ S.card = 1) ∪
        A.powerset.filter (fun S ↦ 2 ≤ S.card)) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h ↦ by
      rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ 2 ≤ S.card) with h0 | h1 | h2
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · exact Or.inr (Or.inl ⟨h, h1⟩)
      · exact Or.inr (Or.inr ⟨h, h2⟩),
      fun h ↦ by
        rcases h with rfl | ⟨h, _⟩ | ⟨h, _⟩
        · exact Finset.empty_subset A
        · exact h
        · exact h⟩
  have hd0 : Disjoint ({∅} : Finset (Finset F))
      (A.powerset.filter (fun S ↦ S.card = 1) ∪
        A.powerset.filter (fun S ↦ 2 ≤ S.card)) := by
    rw [Finset.disjoint_singleton_left]
    simp
  have hd12 : Disjoint (A.powerset.filter fun S ↦ S.card = 1)
      (A.powerset.filter fun S ↦ 2 ≤ S.card) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union hd0, Finset.sum_union hd12, Finset.sum_singleton]
  have h0 : ∑ _x : F, (quadraticChar F (∏ a ∈ (∅ : Finset F), (_x - a)) : ℝ) =
      (Fintype.card F : ℝ) := by simp
  have h1 : ∑ S ∈ A.powerset.filter (fun S ↦ S.card = 1),
      ∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hS).2
    simp only [Finset.prod_singleton, ← Int.cast_sum,
      PaperLib.FiniteField.sum_quadraticChar_sub_eq_zero hchar a, Int.cast_zero]
  rw [h0, h1, zero_add]

/-- Quantitative Paley shift square-count bound: for any finite field `F` with
`ringChar F ≠ 2` and any subset `A : Finset F`,
`|(paleyShiftSquareCount A : ℝ) - |F| / 2^|A|| ≤ ((|A| - 2) / 2 + 1 / 2^|A|) * √|F| + |A| / 2`. -/
theorem abs_paleyShiftSquareCount_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (A : Finset F) :
    |(paleyShiftSquareCount A : ℝ) - (Fintype.card F : ℝ) / 2 ^ A.card| ≤
      (((A.card : ℝ) - 2) / 2 + 1 / 2 ^ A.card) * Real.sqrt (Fintype.card F) +
        (A.card : ℝ) / 2 := by
  set q := Fintype.card F
  set m := A.card
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp hm0
    subst hA0
    simp [q, m]
  · let ind (x : F) : ℝ := ∏ a ∈ A, (1 + (quadraticChar F (x - a) : ℝ))
    -- Split `∑ x : F, ind x` into `x ∉ A` (`2^m * N`) and `x ∈ A` (`R ∈ [0, m * 2^(m - 1)]`).
    have hind_notMem : ∀ x ∉ A,
        ind x = if ∀ a ∈ A, quadraticChar F (x - a) = 1 then (2 : ℝ) ^ m else 0 := by
      intro x hxA
      by_cases hall : ∀ a ∈ A, quadraticChar F (x - a) = 1
      · rw [ite_eq_left hall]
        dsimp [ind]
        have h2 : ∀ a ∈ A, 1 + (quadraticChar F (x - a) : ℝ) = 2 := fun a ha ↦ by
          rw [hall a ha]; norm_num
        rw [Finset.prod_congr rfl h2, Finset.prod_const]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨a, ha, hne1⟩ := hall
        have hx_ne : x - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hxA (h ▸ ha)
        have hhm1 : quadraticChar F (x - a) = -1 :=
          (quadraticChar_dichotomy hx_ne).resolve_left hne1
        dsimp [ind]
        exact Finset.prod_eq_zero ha (by rw [hhm1]; norm_num)
    set R : ℝ := ∑ x ∈ A, ind x
    have hR_nonneg : 0 ≤ R := by
      refine Finset.sum_nonneg fun x _ ↦ Finset.prod_nonneg fun a _ ↦ ?_
      by_cases hxa : x - a = 0
      · simp [hxa]
      · rcases quadraticChar_dichotomy hxa with h1 | hm1
        · rw [h1]; norm_num
        · rw [hm1]; norm_num
    have hR_le : R ≤ (m : ℝ) * (2 : ℝ) ^ (m - 1) := by
      have hprod_bound : ∀ (B : Finset F) (x : F),
          ∏ a ∈ B, (1 + (quadraticChar F (x - a) : ℝ)) ≤ (2 : ℝ) ^ B.card := by
        intro B x
        induction B using Finset.induction_on with
        | empty => simp
        | insert a B haB ih =>
          rw [Finset.prod_insert haB, Finset.card_insert_of_notMem haB, pow_succ']
          have h2 : 1 + (quadraticChar F (x - a) : ℝ) ≤ 2 := by
            by_cases hxa : x - a = 0
            · simp [hxa]
            · rcases quadraticChar_dichotomy hxa with h1 | hm1
              · rw [h1]; norm_num
              · rw [hm1]; norm_num
          have hB0 : (0 : ℝ) ≤ ∏ b ∈ B, (1 + (quadraticChar F (x - b) : ℝ)) := by
            refine Finset.prod_nonneg fun b _ ↦ ?_
            by_cases hxb : x - b = 0
            · simp [hxb]
            · rcases quadraticChar_dichotomy hxb with h1 | hm1
              · rw [h1]; norm_num
              · rw [hm1]; norm_num
          exact mul_le_mul h2 ih hB0 (by norm_num)
      have hper_x : ∀ x ∈ A, ind x ≤ (2 : ℝ) ^ (m - 1) := by
        intro x hxA
        dsimp [ind]
        rw [← Finset.mul_prod_erase A _ hxA, sub_self, quadraticChar_zero, Int.cast_zero,
          add_zero, one_mul, ← Finset.card_erase_of_mem hxA]
        exact hprod_bound (A.erase x) x
      calc R ≤ ∑ _x ∈ A, (2 : ℝ) ^ (m - 1) := Finset.sum_le_sum hper_x
        _ = (m : ℝ) * (2 : ℝ) ^ (m - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_split : ∑ x : F, ind x = (2 : ℝ) ^ m * (paleyShiftSquareCount A : ℝ) + R := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : F ↦ x ∈ A)]
      have hA_filt : Finset.univ.filter (fun x : F ↦ x ∈ A) = A := by ext x; simp
      rw [hA_filt, add_comm]
      congr 1
      have hnotA :
          ∑ x ∈ Finset.univ.filter (fun x : F ↦ x ∉ A), ind x =
            ∑ x ∈ Finset.univ.filter (fun x : F ↦ x ∉ A),
              if ∀ a ∈ A, quadraticChar F (x - a) = 1 then (2 : ℝ) ^ m else 0 :=
        Finset.sum_congr rfl fun x hx ↦ hind_notMem x (Finset.mem_filter.mp hx).2
      rw [hnotA, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    have hexpand := sum_prod_one_add_quadraticChar_eq hchar A
    -- Combine and divide by `2 ^ m`.
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
    have hdiff :
        (paleyShiftSquareCount A : ℝ) - (q : ℝ) / (2 : ℝ) ^ m =
          (∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card),
            ∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)) / (2 : ℝ) ^ m -
            R / (2 : ℝ) ^ m := by
      field_simp [h2pos.ne']
      linarith [hsum_split.symm.trans hexpand]
    have hweil_sum :
        |∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card),
          ∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)| / (2 : ℝ) ^ m ≤
          (((m : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ m) * Real.sqrt (q : ℝ) := by
      have htri :
          |∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card),
            ∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)| ≤
            (∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), ((S.card - 1 : ℕ) : ℝ)) *
              Real.sqrt (q : ℝ) := by
        rw [Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS ↦
          PaperLib.FiniteField.abs_sum_quadraticChar_prod_sub_le hchar
            (Finset.card_pos.mp (by have := (Finset.mem_filter.mp hS).2; omega)))
      calc |∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card),
              ∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)| / (2 : ℝ) ^ m
          ≤ ((∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), ((S.card - 1 : ℕ) : ℝ)) *
              Real.sqrt (q : ℝ)) / (2 : ℝ) ^ m :=
            div_le_div_of_nonneg_right htri h2pos.le
        _ = ((∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card), ((S.card - 1 : ℕ) : ℝ)) /
              (2 : ℝ) ^ m) * Real.sqrt (q : ℝ) := by ring
        _ = (((m : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ m) * Real.sqrt (q : ℝ) := by
            rw [sum_powerset_card_ge_two_sub_one A]
    have hR_div_abs : |R / (2 : ℝ) ^ m| ≤ (m : ℝ) / 2 := by
      rw [abs_of_nonneg (div_nonneg hR_nonneg h2pos.le)]
      have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ']
      rw [h2m, div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos (by norm_num) (m - 1)))
        (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    rw [hdiff]
    calc |(∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card),
            ∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)) / (2 : ℝ) ^ m -
            R / (2 : ℝ) ^ m|
        ≤ |(∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card),
            ∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)) / (2 : ℝ) ^ m| +
            |R / (2 : ℝ) ^ m| := abs_sub _ _
      _ = |∑ S ∈ A.powerset.filter (fun S ↦ 2 ≤ S.card),
            ∑ x : F, (quadraticChar F (∏ a ∈ S, (x - a)) : ℝ)| / (2 : ℝ) ^ m +
            |R / (2 : ℝ) ^ m| := by rw [abs_div, abs_of_pos h2pos]
      _ ≤ (((m : ℝ) - 2) / 2 + 1 / (2 : ℝ) ^ m) * Real.sqrt (q : ℝ) + (m : ℝ) / 2 :=
          add_le_add hweil_sum hR_div_abs

/-- Tuple-indexed Paley shift square-count bound: for `1 ≤ n` and injective
`a : Fin (n - 1) → F` over a finite field `F` with `ringChar F ≠ 2`,
`|(paleyShiftSquareCount (Finset.univ.image a) : ℝ) - |F| / 2^(n - 1)| ≤
(((n : ℝ) - 3) / 2 + 1 / 2^(n - 1)) * √|F| + ((n : ℝ) - 1) / 2`. -/
theorem abs_paleyShiftSquareCount_image_sub_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn1 : 1 ≤ n)
    {a : Fin (n - 1) → F} (ha : Function.Injective a) :
    |(paleyShiftSquareCount (Finset.univ.image a) : ℝ) -
        (Fintype.card F : ℝ) / 2 ^ (n - 1)| ≤
      (((n : ℝ) - 3) / 2 + 1 / 2 ^ (n - 1)) * Real.sqrt (Fintype.card F) +
        ((n : ℝ) - 1) / 2 := by
  have hcard : (Finset.univ.image a).card = n - 1 := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have h := abs_paleyShiftSquareCount_sub_le hchar (Finset.univ.image a)
  rw [hcard, Nat.cast_sub hn1, Nat.cast_one] at h
  have hsub3 : (n : ℝ) - 1 - 2 = (n : ℝ) - 3 := by ring
  rwa [hsub3] at h

/-! ### Existence of ordered square-difference tuples for `4 ^ n * n ^ 2 ≤ |F|` -/

/-- Over any finite field `F` (of even or odd characteristic), whenever
`4 ^ n * n ^ 2 ≤ Fintype.card F`, there exists an injective tuple `α : Fin n → F` such that
`IsSquare (α j - α i)` for every `i < j`. -/
theorem exists_injective_isSquare_sub_of_lt {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hq : 4 ^ n * n ^ 2 ≤ Fintype.card F) :
    ∃ α : Fin n → F, Function.Injective α ∧ ∀ i j : Fin n, i < j → IsSquare (α j - α i) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · by_cases hchar : ringChar F = 2
    · have hn_le : n ≤ Fintype.card F := by
        have h4 : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
        have hn2 : n ≤ n ^ 2 := by nlinarith
        nlinarith
      let α : Fin n → F := (Fin.castLEEmb hn_le).trans (Fintype.equivFin F).symm.toEmbedding
      exact ⟨α, EmbeddingLike.injective _,
        fun i j _ ↦ _root_.FiniteField.isSquare_of_char_two hchar _⟩
    · suffices h_ind : ∀ m ≤ n, ∃ α : Fin m → F,
          Function.Injective α ∧ ∀ i j : Fin m, i < j → IsSquare (α j - α i) from h_ind n le_rfl
      intro m hm_le
      induction m with
      | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      | succ m ih =>
        obtain ⟨α, hα_inj, hα_sq⟩ := ih (by omega)
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · refine ⟨fun _ ↦ 0, fun i j _ ↦ Fin.ext (by omega), fun i j hij ↦ ?_⟩
          exact absurd (Fin.ext (by omega) : i = j) hij.ne
        · let A : Finset F := Finset.univ.image α
          have hA_card : A.card = m := by
            rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_fin]
          have hbd := abs_paleyShiftSquareCount_sub_le hchar A
          rw [hA_card] at hbd
          have hpos_count : 0 < paleyShiftSquareCount A := by
            by_contra h0
            have hN0 : (paleyShiftSquareCount A : ℝ) = 0 := by
              rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero]
            rw [hN0, zero_sub, abs_neg,
              abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))] at hbd
            set s : ℝ := Real.sqrt (Fintype.card F : ℝ)
            have hs_ge : (2 : ℝ) ^ n * (n : ℝ) ≤ s := by
              have hsq_le : ((2 : ℝ) ^ n * (n : ℝ)) ^ 2 ≤ (Fintype.card F : ℝ) := by
                have hcast : ((4 ^ n * n ^ 2 : ℕ) : ℝ) ≤ (Fintype.card F : ℝ) :=
                  Nat.cast_le.mpr hq
                have h42 : ((4 ^ n * n ^ 2 : ℕ) : ℝ) = ((2 : ℝ) ^ n * (n : ℝ)) ^ 2 := by
                  push_cast
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
                  ring
                linarith
              exact (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr hsq_le
            have hs_ge1 : (2 : ℝ) ≤ s := by
              have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) := by
                have : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
                  calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
                    _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_pos
                have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
                nlinarith
              linarith
            have hq_s2 : (Fintype.card F : ℝ) = s ^ 2 :=
              (Real.sq_sqrt (Nat.cast_nonneg _)).symm
            have h2m_le : (2 : ℝ) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := by
              rw [← pow_succ']
              exact pow_le_pow_right₀ (by norm_num) hm_le
            have hdiv_ge : 2 * (n : ℝ) * s ≤ (Fintype.card F : ℝ) / (2 : ℝ) ^ m := by
              rw [hq_s2, le_div_iff₀ (pow_pos (by norm_num) m)]
              have : (2 : ℝ) * (2 : ℝ) ^ m * (n : ℝ) ≤ s := by nlinarith
              nlinarith
            have hpow_le_half : (1 : ℝ) / (2 : ℝ) ^ m ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (pow_pos (by norm_num) m) (by norm_num)]
              have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm_pos
              linarith
            have hm_le_n : (m : ℝ) ≤ (n : ℝ) - 1 := by
              have : m + 1 ≤ n := hm_le
              have hcast : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr this
              push_cast at hcast
              linarith
            nlinarith
          obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos_count
          obtain ⟨hx_notA, hx_sq⟩ := (Finset.mem_filter.mp hx).2
          let α' : Fin (m + 1) → F := Fin.snoc α x
          refine ⟨α', ?_, ?_⟩
          · intro i j
            refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;>
              refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · intro _; rfl
            · intro hij
              simp only [α', Fin.snoc_last, Fin.snoc_castSucc] at hij
              exact (hx_notA (hij ▸ Finset.mem_image_of_mem α (Finset.mem_univ j₀))).elim
            · intro hij
              simp only [α', Fin.snoc_castSucc, Fin.snoc_last] at hij
              exact (hx_notA (hij.symm ▸ Finset.mem_image_of_mem α (Finset.mem_univ i₀))).elim
            · intro hij
              simp only [α', Fin.snoc_castSucc] at hij
              exact congrArg Fin.castSucc (hα_inj hij)
          · intro i j
            refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;>
              refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · intro hij; exact (lt_irrefl _ hij).elim
            · intro hij
              exact (not_lt_of_ge (Fin.le_last (Fin.castSucc j₀)) hij).elim
            · intro _
              simp only [α', Fin.snoc_castSucc, Fin.snoc_last]
              have hmemA : α i₀ ∈ A := Finset.mem_image_of_mem α (Finset.mem_univ i₀)
              have hne0 : x - α i₀ ≠ 0 := sub_ne_zero.mpr fun h ↦ hx_notA (h ▸ hmemA)
              exact (quadraticChar_one_iff_isSquare hne0).mp (hx_sq (α i₀) hmemA)
            · intro hij
              simp only [α', Fin.snoc_castSucc]
              exact hα_sq i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hij)

end PaperLib.FiniteField

namespace PaperLib.Coding

open TauCeti

/-! ### MDS Euclidean self-dual GRS codes for even `q` (`n ≤ q`) and `q ≡ 1 (mod 4)` -/

section PaleySelfDualGRS

/-- Over any finite field `F` of even cardinality (`Even (Fintype.card F)`), for every even `n`
with `2 ≤ n ≤ Fintype.card F`, there exist an injective locus `α : Fin n → F` and multipliers
`v : Fin n → Fˣ` such that `grsCode α v (n / 2)` is MDS and Euclidean self-dual. -/
theorem exists_mds_isSelfDual_grsCode_of_even_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (heven_q : Even (Fintype.card F)) {n : ℕ} (hn2 : 2 ≤ n) (heven_n : Even n)
    (hle : n ≤ Fintype.card F) :
    ∃ (α : Fin n → F) (v : Fin n → Fˣ),
      Function.Injective α ∧ IsMDS (grsCode α v (n / 2)) ∧ (grsCode α v (n / 2)).IsSelfDual := by
  have hchar2 : ringChar F = 2 := by
    by_contra hne2
    have hodd : Odd (Fintype.card F) :=
      Nat.odd_iff.mpr (_root_.FiniteField.odd_card_of_char_ne_two hne2)
    exact (Nat.not_even_iff_odd.mpr hodd) heven_q
  let α : Fin n → F := (Fin.castLEEmb hle).trans (Fintype.equivFin F).symm.toEmbedding
  have hα : Function.Injective α := EmbeddingLike.injective _
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have heven_fin : Even (Fintype.card (Fin n)) := by rwa [Fintype.card_fin]
  obtain ⟨v, hsd⟩ := (exists_isSelfDual_grsCode_half_iff_exists_isSquare heven_fin hα).mpr
    ⟨1, fun i ↦ _root_.FiniteField.isSquare_of_char_two hchar2 _⟩
  rw [Fintype.card_fin] at hsd
  have hn_div : n / 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact Nat.div_le_self n 2
  exact ⟨α, v, hα, isMDS_grsCode hα v (by omega) hn_div, hsd⟩

/-- Over any finite field `F` with `Fintype.card F % 4 = 1`, for every even `n ≥ 2` satisfying
`4 ^ n * n ^ 2 ≤ Fintype.card F`, there exist an injective locus `α : Fin n → F` and multipliers
`v : Fin n → Fˣ` such that `grsCode α v (n / 2)` is MDS and Euclidean self-dual. -/
theorem exists_mds_isSelfDual_grsCode_of_card_mod_four_eq_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq4 : Fintype.card F % 4 = 1) {n : ℕ} (hn2 : 2 ≤ n) (heven_n : Even n)
    (hlarge : 4 ^ n * n ^ 2 ≤ Fintype.card F) :
    ∃ (α : Fin n → F) (v : Fin n → Fˣ),
      Function.Injective α ∧ IsMDS (grsCode α v (n / 2)) ∧ (grsCode α v (n / 2)).IsSelfDual := by
  obtain ⟨α, hα, hsq_lt⟩ :=
    PaperLib.FiniteField.exists_injective_isSquare_sub_of_lt (F := F) hlarge
  have hsq_neg1 : IsSquare (-1 : F) := _root_.FiniteField.isSquare_neg_one_iff.mpr (by omega)
  have hsq_all : ∀ i j : Fin n, i ≠ j → IsSquare (α i - α j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hneg : α i - α j = (-1 : F) * (α j - α i) := by ring
      rw [hneg]
      exact hsq_neg1.mul (hsq_lt i j hlt)
    · exact hsq_lt j i hgt
  have hsq_nodal : ∀ i : Fin n, IsSquare (grsNodalUnit hα i : F) := by
    intro i
    rw [coe_grsNodalUnit, Finset.prod_inv_distrib]
    refine (Finset.prod_induction _ IsSquare (fun _ _ ha hb ↦ ha.mul hb) IsSquare.one
      fun j hj ↦ ?_).inv
    exact hsq_all i j (Ne.symm (Finset.mem_erase.mp hj).1)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have heven_fin : Even (Fintype.card (Fin n)) := by rwa [Fintype.card_fin]
  obtain ⟨v, hsd⟩ := (exists_isSelfDual_grsCode_half_iff_exists_isSquare heven_fin hα).mpr
    ⟨1, fun i ↦ by simpa using hsq_nodal i⟩
  rw [Fintype.card_fin] at hsd
  have hn_div : n / 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact Nat.div_le_self n 2
  exact ⟨α, v, hα, isMDS_grsCode hα v (by omega) hn_div, hsd⟩

end PaleySelfDualGRS

/-! ### Concrete `[Nontrivial]` witnesses over `GaloisField 2 2` and `ZMod 73` -/

section ConcreteWitness

local instance instFactPrimeTwoPaley : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instFactPrime73Paley : Fact (Nat.Prime 73) := ⟨by decide⟩

/-- Non-vacuity witness: over `GaloisField 2 2` (`𝔽_4`, even order `4`) and `ZMod 73`
(`73 ≡ 1 (mod 4)`, `4^2 * 2^2 = 64 ≤ 73`), both branches produce MDS Euclidean self-dual GRS
codes. -/
private theorem exists_mds_isSelfDual_grsCode_paley_witnesses :
    (let _ := Classical.decEq (GaloisField 2 2)
     ∃ (α : Fin 4 → GaloisField 2 2) (v : Fin 4 → (GaloisField 2 2)ˣ),
      Function.Injective α ∧ IsMDS (grsCode α v 2) ∧ (grsCode α v 2).IsSelfDual) ∧
    (∃ (α : Fin 2 → ZMod 73) (v : Fin 2 → (ZMod 73)ˣ),
      Function.Injective α ∧ IsMDS (grsCode α v 1) ∧ (grsCode α v 1).IsSelfDual) := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by decide)
  refine ⟨?_, ?_⟩
  · simpa using exists_mds_isSelfDual_grsCode_of_even_card (F := GaloisField 2 2)
      (by rw [hcard4]; decide) (n := 4) (by decide) (by decide) (by rw [hcard4])
  · exact exists_mds_isSelfDual_grsCode_of_card_mod_four_eq_one (F := ZMod 73)
      (by rw [ZMod.card 73]) (n := 2) (by decide) (by decide) (by rw [ZMod.card 73]; decide)

end ConcreteWitness

end PaperLib.Coding
