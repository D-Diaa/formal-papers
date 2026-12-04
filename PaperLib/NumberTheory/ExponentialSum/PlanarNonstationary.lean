module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Basic

import PaperLib.NumberTheory.ExponentialSum.PlanarWeyl

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Smoothed Non-Stationary Exponential Sum Bounds

This module proves lattice tail estimates on $\mathbb{Z}^2 \setminus \{(0, 0)\}$, slice
derivative formulas for smooth functions of two variables, and the two-dimensional smoothed
non-stationary exponential sum bound via 2D Poisson summation and 1D integration by parts.

## Main results

* `PaperLib.ExponentialSum.summable_inv_max_cube_twoDim`: summability of $\max(|u|, |v|)^{-3}$
  over $\mathbb{Z}^2 \setminus \{(0, 0)\}$.
* `PaperLib.ExponentialSum.tsum_inv_max_cube_twoDim_le`: quantitative bound $\le 24$ on
  $\sum_{(u, v) \ne (0, 0)} \max(|u|, |v|)^{-3}$.
* `PaperLib.ExponentialSum.twoDim_smoothed_phase_nonstationary_sum_bound`: non-stationary
  exponential sum bound on boxes $[a, a + r] \times [c, c + r]$ with $r \ge 1$.

## References

* E. C. Titchmarsh, *On Epstein's Zeta-Function (I)*, Proc. London Math. Soc. (2) **36** (1934),
  485–500.
* S.-H. Min, *On the order of $\zeta(1/2 + it)$*, Trans. Amer. Math. Soc. **65** (1949), 448–472.
* S. W. Graham and G. Kolesnik, *Van der Corput's Method of Exponential Sums*, LMS Lecture Note
  Series **126**, Cambridge Univ. Press (1991), Ch. 6.
-/

public section
noncomputable section

open scoped BigOperators Real ComplexConjugate Topology
open Complex MeasureTheory Set

namespace PaperLib.ExponentialSum

/-! ### Section 1: 2D lattice tail sums and slice derivative helpers -/

private lemma card_max_abs_eq_le (m : ℕ) (hm : 1 ≤ m) :
    (((Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ)).filter
      fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs = m).card : ℝ) ≤ 12 * (m : ℝ) := by
  set I := Finset.Icc (-(m : ℤ)) (m : ℤ)
  set F1 : Finset (ℤ × ℤ) := ({(m : ℤ), -(m : ℤ)} : Finset ℤ) ×ˢ I
  set F2 : Finset (ℤ × ℤ) := I ×ˢ ({(m : ℤ), -(m : ℤ)} : Finset ℤ)
  have hsub :
      (I ×ˢ I).filter (fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs = m) ⊆ F1 ∪ F2 := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hp1, hp2⟩, hmax⟩
    have hcases : p.1.natAbs = m ∨ p.2.natAbs = m := by
      rcases max_cases p.1.natAbs p.2.natAbs with h | h <;> [left; right] <;> omega
    simp only [Finset.mem_union, F1, F2, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, I, Finset.mem_Icc]
    rcases hcases with h1 | h2
    · left; refine ⟨by omega, hp2⟩
    · right; refine ⟨hp1, by omega⟩
  have hI_card : (I.card : ℝ) ≤ 3 * (m : ℝ) := by
    have hcast : (I.card : ℕ) = (2 * (m : ℤ) + 1).toNat := by
      simp only [I, Int.card_Icc]; congr 1; omega
    have h1 : (I.card : ℝ) = 2 * (m : ℝ) + 1 := by
      rw [hcast]; exact_mod_cast (by omega : ((2 * (m : ℤ) + 1).toNat : ℤ) = 2 * m + 1)
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hF1 : (F1.card : ℝ) ≤ 2 * (3 * (m : ℝ)) := by
    have hle : F1.card ≤ 2 * I.card := by
      simp only [F1, Finset.card_product]
      exact Nat.mul_le_mul_right _ Finset.card_le_two
    have : (F1.card : ℝ) ≤ 2 * (I.card : ℝ) := by exact_mod_cast hle
    linarith
  have hF2 : (F2.card : ℝ) ≤ 2 * (3 * (m : ℝ)) := by
    have hle : F2.card ≤ I.card * 2 := by
      simp only [F2, Finset.card_product]
      exact Nat.mul_le_mul_left _ Finset.card_le_two
    have : (F2.card : ℝ) ≤ (I.card : ℝ) * 2 := by exact_mod_cast hle
    linarith
  have hle : ((I ×ˢ I).filter fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs = m).card ≤
      F1.card + F2.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have : (((I ×ˢ I).filter fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs = m).card : ℝ) ≤
      (F1.card : ℝ) + (F2.card : ℝ) := by exact_mod_cast hle
  linarith

private lemma sum_Icc_inv_sq_le {K N : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc K N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmain : ∀ M : ℕ,
      ∑ m ∈ Finset.Icc K M, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / (K : ℝ) - 1 / ((max K M : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero =>
      rcases Nat.eq_zero_or_pos K with rfl | _
      · omega
      · rw [Finset.Icc_eq_empty_of_lt hK, Finset.sum_empty, Nat.max_eq_left (Nat.zero_le K)]
        rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by norm_num) hK_pos.le
    | succ m ih =>
      by_cases hm : m + 1 < K
      · rw [Finset.Icc_eq_empty_of_lt hm, Finset.sum_empty, Nat.max_eq_left hm.le, sub_nonneg]
        exact div_le_div_of_nonneg_right (by norm_num) hK_pos.le
      · have hKm : K ≤ m + 1 := not_lt.mp hm
        rw [Finset.sum_Icc_succ_top hKm]
        rcases eq_or_lt_of_le hKm with heq | hlt
        · rw [Finset.Icc_eq_empty_of_lt (by omega : m < K), Finset.sum_empty, zero_add,
            ← heq, Nat.max_eq_left le_rfl]
          have h1 : (1 : ℝ) / ((K : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hK_pos]
            have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
            nlinarith
          linarith [show 2 / (K : ℝ) - 1 / (K : ℝ) = 1 / (K : ℝ) by ring]
        · have hKm' : K ≤ m := by omega
          have ih' := ih
          rw [Nat.max_eq_right hKm'] at ih'
          rw [Nat.max_eq_right hKm]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hstep : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
            rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne',
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          push_cast at ih' ⊢
          linarith
  exact (hmain N).trans (sub_le_self _ (by positivity))

private lemma sum_box_compl_zero_le_of_radial (N : ℕ) (f : ℕ → ℝ) (hf : ∀ m, 1 ≤ m → 0 ≤ f m) :
    ∑ p ∈ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) \ {(0, 0)},
        f (max p.1.natAbs p.2.natAbs) ≤
      12 * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * f m := by
  set I := Finset.Icc (-(N : ℤ)) N
  set H := (I ×ˢ I) \ {(0, 0)}
  have hmaps : ∀ p ∈ H, max p.1.natAbs p.2.natAbs ∈ Finset.Icc 1 N := fun p hp ↦ by
    simp only [H, I, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_product,
      Finset.mem_Icc] at hp
    simp only [Finset.mem_Icc]
    have h0 : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
      by_contra h; push Not at h; exact hp.2 (Prod.ext h.1 h.2)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  simp only [Finset.mem_Icc] at hm
  have hconst :
      ∑ _p ∈ H.filter (fun p ↦ max p.1.natAbs p.2.natAbs = m), f (max _p.1.natAbs _p.2.natAbs) =
        ((H.filter (fun p ↦ max p.1.natAbs p.2.natAbs = m)).card : ℝ) * f m := by
    have h1 : ∀ p ∈ H.filter (fun p ↦ max p.1.natAbs p.2.natAbs = m),
        f (max p.1.natAbs p.2.natAbs) = f m := fun p hp ↦ by
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hsub : H.filter (fun p ↦ max p.1.natAbs p.2.natAbs = m) ⊆
      (Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m).filter
        (fun p ↦ max p.1.natAbs p.2.natAbs = m) := fun p hp ↦ by
    simp only [Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have hcard :
      ((H.filter (fun p ↦ max p.1.natAbs p.2.natAbs = m)).card : ℝ) ≤ 12 * (m : ℝ) :=
    le_trans (by exact_mod_cast Finset.card_le_card hsub) (card_max_abs_eq_le m hm.1)
  have hf_nn : 0 ≤ f m := hf m hm.1
  calc ((H.filter (fun p ↦ max p.1.natAbs p.2.natAbs = m)).card : ℝ) * f m
      ≤ (12 * (m : ℝ)) * f m := by gcongr
    _ = 12 * ((m : ℝ) * f m) := by ring

private lemma sum_s_inv_max_cube_le_24 (s : Finset (ℤ × ℤ)) :
    ∑ p ∈ s, (if p = (0, 0) then (0 : ℝ) else ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹) ≤ 24 := by
  rcases s.eq_empty_or_nonempty with rfl | _
  · simp
  · set N := s.sup fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs
    set B := (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) \ {(0, 0)}
    have hs_sub : s \ {(0, 0)} ⊆ B := fun p hp ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hp
      have hle : max p.1.natAbs p.2.natAbs ≤ N :=
        Finset.le_sup (f := fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs) hp.1
      simp only [B, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hp.2⟩
    have hs_eq :
        ∑ p ∈ s, (if p = (0, 0) then (0 : ℝ) else ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹) =
          ∑ p ∈ s \ {(0, 0)}, ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹ := by
      rw [← Finset.sum_subset Finset.sdiff_subset]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp0 : p ≠ (0, 0) := by simpa using (Finset.mem_sdiff.mp hp).2
        simp [hp0]
      · intro p hp hnot
        have hp0 : p = (0, 0) := by
          by_contra hne; exact hnot (Finset.mem_sdiff.mpr ⟨hp, by simp [hne]⟩)
        simp [hp0]
    have hB_le :
        ∑ p ∈ B, ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹ ≤
          12 * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 := by
      simp_rw [← Nat.cast_max]
      have hr := sum_box_compl_zero_le_of_radial N (fun m : ℕ ↦ ((m : ℝ) ^ 3)⁻¹)
        fun _ _ ↦ by positivity
      refine hr.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_pos : (m : ℝ) ≠ 0 := by have : 1 ≤ m := (Finset.mem_Icc.mp hm).1; positivity
      field_simp [hm_pos]
    rw [hs_eq]
    calc ∑ p ∈ s \ {(0, 0)}, ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹
        ≤ ∑ p ∈ B, ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
      _ ≤ 12 * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 := hB_le
      _ ≤ 12 * (2 / ((1 : ℕ) : ℝ)) := by gcongr; exact sum_Icc_inv_sq_le le_rfl
      _ = 24 := by norm_num

lemma summable_inv_max_cube_twoDim :
    Summable fun p : ℤ × ℤ ↦
      if p = (0, 0) then (0 : ℝ) else ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹ :=
  summable_of_sum_le (fun p ↦ by split_ifs <;> positivity) (c := 24) sum_s_inv_max_cube_le_24

lemma tsum_inv_max_cube_twoDim_le :
    ∑' p : ℤ × ℤ,
      (if p = (0, 0) then (0 : ℝ) else ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹) ≤ 24 :=
  summable_inv_max_cube_twoDim.tsum_le_of_sum_le sum_s_inv_max_cube_le_24

lemma sum_min_one_inv_cube_twoDim_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ p ∈ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N) \ {(0, 0)},
        min 1 (((α * (max p.1.natAbs p.2.natAbs : ℝ)) ^ 3)⁻¹) ≤ 36 / α ^ 2 := by
  simp_rw [← Nat.cast_max]
  refine (sum_box_compl_zero_le_of_radial N
    (fun m : ℕ ↦ min 1 (((α * (m : ℝ)) ^ 3)⁻¹)) fun _ _ ↦ by positivity).trans ?_
  set M₀ : ℕ := Nat.floor (1 / α)
  have hsplit :
      ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * min 1 (((α * (m : ℝ)) ^ 3)⁻¹) ≤
        (∑ m ∈ Finset.Icc 1 M₀, (m : ℝ)) +
          ∑ m ∈ Finset.Icc (M₀ + 1) N, (m : ℝ) * ((α * (m : ℝ)) ^ 3)⁻¹ := by
    have hle1 :
        ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * min 1 (((α * (m : ℝ)) ^ 3)⁻¹) ≤
          (∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) * min 1 (((α * (m : ℝ)) ^ 3)⁻¹)) +
            ∑ m ∈ Finset.Icc (M₀ + 1) N, (m : ℝ) * min 1 (((α * (m : ℝ)) ^ 3)⁻¹) := by
      have hsub : Finset.Icc 1 N ⊆ Finset.Icc 1 M₀ ∪ Finset.Icc (M₀ + 1) N := fun m hm ↦ by
        simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 M₀) (Finset.Icc (M₀ + 1) N) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Icc] at hm1 hm2; omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_union hdisj]
    refine hle1.trans (add_le_add ?_ ?_)
    · refine Finset.sum_le_sum fun m _ ↦ ?_
      exact mul_le_of_le_one_right (Nat.cast_nonneg m) (min_le_left _ _)
    · refine Finset.sum_le_sum fun m _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg m)
  have hpart1 : ∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) ≤ 1 / α ^ 2 := by
    have htri : ∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) ≤ (M₀ : ℝ) ^ 2 := by
      have h1 : ∑ m ∈ Finset.Icc 1 M₀, (m : ℝ) ≤ ∑ _m ∈ Finset.Icc 1 M₀, (M₀ : ℝ) :=
        Finset.sum_le_sum fun m hm ↦ by exact_mod_cast (Finset.mem_Icc.mp hm).2
      refine h1.trans ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : (M₀ + 1 - 1 : ℕ) = M₀ := by omega
      rw [hcard, sq]
    have hM0_le : (M₀ : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
    refine htri.trans ?_
    calc (M₀ : ℝ) ^ 2 ≤ (1 / α) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM0_le 2
      _ = 1 / α ^ 2 := by ring
  have hpart2 : ∑ m ∈ Finset.Icc (M₀ + 1) N, (m : ℝ) * ((α * (m : ℝ)) ^ 3)⁻¹ ≤ 2 / α ^ 2 := by
    have hrew :
        ∑ m ∈ Finset.Icc (M₀ + 1) N, (m : ℝ) * ((α * (m : ℝ)) ^ 3)⁻¹ =
          (1 / α ^ 3) * ∑ m ∈ Finset.Icc (M₀ + 1) N, (1 : ℝ) / (m : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_pos : (m : ℝ) ≠ 0 := by
        have hm_ge : M₀ + 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have : 1 ≤ m := by omega
        positivity
      field_simp [hα.ne', hm_pos]
    rw [hrew]
    have hsum_sq := sum_Icc_inv_sq_le (K := M₀ + 1) (N := N) (by omega)
    have hM0_gt : 1 / α < ((M₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (1 / α)
    have hinv_le : 2 / ((M₀ + 1 : ℕ) : ℝ) ≤ 2 * α := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ ((M₀ + 1 : ℕ) : ℝ) * α := by
        calc (1 : ℝ) = (1 / α) * α := by field_simp [hα.ne']
          _ ≤ ((M₀ + 1 : ℕ) : ℝ) * α := by gcongr
      linarith
    calc (1 / α ^ 3) * ∑ m ∈ Finset.Icc (M₀ + 1) N, (1 : ℝ) / (m : ℝ) ^ 2
        ≤ (1 / α ^ 3) * (2 / ((M₀ + 1 : ℕ) : ℝ)) := by gcongr
      _ ≤ (1 / α ^ 3) * (2 * α) := by gcongr
      _ = 2 / α ^ 2 := by field_simp [hα.ne']
  calc 12 * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) * min 1 (((α * (m : ℝ)) ^ 3)⁻¹)
      ≤ 12 * (1 / α ^ 2 + 2 / α ^ 2) := by gcongr; exact hsplit.trans (add_le_add hpart1 hpart2)
    _ = 36 / α ^ 2 := by ring

/-! ### Section 2: Slice derivatives and 2D smooth second-derivative test -/

lemma iteratedDeriv_slice_fst_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℝ n f U) {j : ℕ} (hj : j ≤ n) {x y : ℝ} (hxy : (x, y) ∈ U) :
    iteratedDeriv j (fun t ↦ f (t, y)) x =
      iteratedFDeriv ℝ j f (x, y) (fun _ ↦ ((1 : ℝ), (0 : ℝ))) := by
  induction j generalizing x with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hcontDiffAt : ContDiffAt ℝ (k + 1) f (x, y) :=
      (hf.contDiffAt (hU.mem_nhds hxy)).of_le (by exact_mod_cast hj)
    have hnhds : ∀ᶠ t in 𝓝 x, (t, y) ∈ U :=
      (Continuous.prodMk_left y).continuousAt.eventually (hU.mem_nhds hxy)
    have hev : (fun t ↦ iteratedDeriv k (fun s ↦ f (s, y)) t) =ᶠ[𝓝 x]
        fun t ↦ iteratedFDeriv ℝ k f (t, y) (fun _ ↦ ((1 : ℝ), (0 : ℝ))) :=
      hnhds.mono fun t ht ↦ ih (Nat.le_of_succ_le hj) ht
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hfderiv_d :
        HasFDerivAt (iteratedFDeriv ℝ k f) (fderiv ℝ (iteratedFDeriv ℝ k f) (x, y)) (x, y) :=
      (hcontDiffAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have hcomp :
        HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ k f (t, y))
          (fderiv ℝ (iteratedFDeriv ℝ k f) (x, y) ((1 : ℝ), (0 : ℝ))) x :=
      hfderiv_d.comp_hasDerivAt x hline
    have heval :
        HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ k f (t, y) (fun _ ↦ ((1 : ℝ), (0 : ℝ))))
          ((fderiv ℝ (iteratedFDeriv ℝ k f) (x, y) ((1 : ℝ), (0 : ℝ)))
            (fun _ ↦ ((1 : ℝ), (0 : ℝ)))) x :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) F
        (fun _ ↦ ((1 : ℝ), (0 : ℝ)))).hasFDerivAt.comp_hasDerivAt x hcomp)
    rw [heval.deriv, iteratedFDeriv_succ_eq_comp_left]
    rfl

lemma iteratedDeriv_slice_snd_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℝ n f U) {j : ℕ} (hj : j ≤ n) {x y : ℝ} (hxy : (x, y) ∈ U) :
    iteratedDeriv j (fun s ↦ f (x, s)) y =
      iteratedFDeriv ℝ j f (x, y) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  induction j generalizing y with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hcontDiffAt : ContDiffAt ℝ (k + 1) f (x, y) :=
      (hf.contDiffAt (hU.mem_nhds hxy)).of_le (by exact_mod_cast hj)
    have hnhds : ∀ᶠ s in 𝓝 y, (x, s) ∈ U :=
      (Continuous.prodMk_right x).continuousAt.eventually (hU.mem_nhds hxy)
    have hev : (fun s ↦ iteratedDeriv k (fun t ↦ f (x, t)) s) =ᶠ[𝓝 y]
        fun s ↦ iteratedFDeriv ℝ k f (x, s) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) :=
      hnhds.mono fun s hs ↦ ih (Nat.le_of_succ_le hj) hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hfderiv_d :
        HasFDerivAt (iteratedFDeriv ℝ k f) (fderiv ℝ (iteratedFDeriv ℝ k f) (x, y)) (x, y) :=
      (hcontDiffAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hcomp :
        HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k f (x, s))
          (fderiv ℝ (iteratedFDeriv ℝ k f) (x, y) ((0 : ℝ), (1 : ℝ))) y :=
      hfderiv_d.comp_hasDerivAt y hline
    have heval :
        HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k f (x, s) (fun _ ↦ ((0 : ℝ), (1 : ℝ))))
          ((fderiv ℝ (iteratedFDeriv ℝ k f) (x, y) ((0 : ℝ), (1 : ℝ)))
            (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) y :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) F
        (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).hasFDerivAt.comp_hasDerivAt y hcomp)
    rw [heval.deriv, iteratedFDeriv_succ_eq_comp_left]
    rfl

lemma norm_iteratedDeriv_slice_fst_le {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {n : ℕ} (hf : ContDiffOn ℝ n f U) {j : ℕ} (hj : j ≤ n) {x y : ℝ} (hxy : (x, y) ∈ U) :
    |iteratedDeriv j (fun t ↦ f (t, y)) x| ≤ ‖iteratedFDeriv ℝ j f (x, y)‖ := by
  rw [iteratedDeriv_slice_fst_eq hU hf hj hxy, ← Real.norm_eq_abs]
  have h1 : ∀ _i : Fin j, ‖((1 : ℝ), (0 : ℝ))‖ = 1 := fun _ ↦ by
    rw [Prod.norm_def]; norm_num
  have hprod : (∏ _ : Fin j, ‖((1 : ℝ), (0 : ℝ))‖) = 1 :=
    Finset.prod_eq_one fun i _ ↦ h1 i
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [hprod, mul_one]

lemma norm_iteratedDeriv_slice_snd_le {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {n : ℕ} (hf : ContDiffOn ℝ n f U) {j : ℕ} (hj : j ≤ n) {x y : ℝ} (hxy : (x, y) ∈ U) :
    |iteratedDeriv j (fun s ↦ f (x, s)) y| ≤ ‖iteratedFDeriv ℝ j f (x, y)‖ := by
  rw [iteratedDeriv_slice_snd_eq hU hf hj hxy, ← Real.norm_eq_abs]
  have h1 : ∀ _i : Fin j, ‖((0 : ℝ), (1 : ℝ))‖ = 1 := fun _ ↦ by
    rw [Prod.norm_def]; norm_num
  have hprod : (∏ _ : Fin j, ‖((0 : ℝ), (1 : ℝ))‖) = 1 :=
    Finset.prod_eq_one fun i _ ↦ h1 i
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  rw [hprod, mul_one]


lemma fderiv_slice_fst_eq {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    deriv (fun t ↦ f (t, p.2)) p.1 = fderiv ℝ f p ((1 : ℝ), (0 : ℝ)) := by
  have h1 := iteratedDeriv_slice_fst_eq hU hf (j := 1) (by norm_num) hp
  rw [iteratedDeriv_one] at h1
  rw [h1, iteratedFDeriv_one_apply]

lemma fderiv_slice_snd_eq {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    deriv (fun s ↦ f (p.1, s)) p.2 = fderiv ℝ f p ((0 : ℝ), (1 : ℝ)) := by
  have h1 := iteratedDeriv_slice_snd_eq hU hf (j := 1) (by norm_num) hp
  rw [iteratedDeriv_one] at h1
  rw [h1, iteratedFDeriv_one_apply]

lemma hessian_mixed_eq {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    deriv (fun s ↦ deriv (fun t ↦ f (t, s)) p.1) p.2 =
      fderiv ℝ (fderiv ℝ f) p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
  have hnhds : ∀ᶠ s in 𝓝 p.2, (p.1, s) ∈ U :=
    (Continuous.prodMk_right p.1).continuousAt.eventually (hU.mem_nhds hp)
  have hev : (fun s ↦ deriv (fun t ↦ f (t, s)) p.1) =ᶠ[𝓝 p.2]
      fun s ↦ fderiv ℝ f (p.1, s) ((1 : ℝ), (0 : ℝ)) :=
    hnhds.mono fun s hs ↦ fderiv_slice_fst_eq hU hf (p := (p.1, s)) hs
  rw [hev.deriv_eq]
  have hf_cd : ContDiffAt ℝ 2 f p := hf.contDiffAt (hU.mem_nhds hp)
  have hfd_d : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    (hf_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hcomp : HasDerivAt (fun s ↦ fderiv ℝ f (p.1, s))
      (fderiv ℝ (fderiv ℝ f) p ((0 : ℝ), (1 : ℝ))) p.2 := hfd_d.comp_hasDerivAt p.2 hline
  have heval : HasDerivAt (fun s ↦ fderiv ℝ f (p.1, s) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ f) p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))) p.2 :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt p.2 hcomp
  exact heval.deriv


private lemma hasDerivAt_intervalIntegral_of_contDiff {a b : ℝ} {H : ℝ × ℝ → ℂ} {k : ℕ}
    (hH : ContDiff ℝ (k + 1) H) (y₀ : ℝ) :
    HasDerivAt (fun y ↦ ∫ x in a..b, H (x, y))
      (∫ x in a..b, fderiv ℝ H (x, y₀) ((0 : ℝ), (1 : ℝ))) y₀ := by
  let H' : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ H p ((0 : ℝ), (1 : ℝ))
  have hH_slice : ∀ y, Continuous fun x ↦ H (x, y) := fun y ↦
    hH.continuous.comp (continuous_id.prodMk continuous_const)
  have hH'_cont : Continuous H' :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).continuous.comp
      (hH.fderiv_right (m := 0) (by norm_num)).continuous
  have hcomp : IsCompact (uIcc a b ×ˢ Icc (y₀ - 1) (y₀ + 1)) := isCompact_uIcc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hH'_cont.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := a) (b := b) (μ := volume) (x₀ := y₀) (s := Icc (y₀ - 1) (y₀ + 1))
    (bound := fun _ ↦ B) (F := fun y x ↦ H (x, y)) (F' := fun y x ↦ H' (x, y))
    (Icc_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun y ↦ (hH_slice y).aestronglyMeasurable)
    ((hH_slice y₀).intervalIntegrable a b)
    (hH'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x hx y hy ↦ hB (x, y) ⟨uIoc_subset_uIcc hx, hy⟩)
    (continuous_const.intervalIntegrable a b)
    (Filter.Eventually.of_forall fun x _ y _ ↦ by
      have hd : HasFDerivAt H (fderiv ℝ H (x, y)) (x, y) :=
        (hH.differentiable (by norm_num) (x, y)).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ ↦ (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
        (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
      exact hd.comp_hasDerivAt y hline)).2

private lemma contDiff_intervalIntegral_of_contDiff {a b : ℝ} :
    ∀ (m : ℕ) {H : ℝ × ℝ → ℂ}, ContDiff ℝ (m + 1) H →
      ContDiff ℝ m (fun y ↦ ∫ x in a..b, H (x, y)) := by
  intro m
  induction m with
  | zero =>
    intro H hH
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun y₀ ↦
      (hasDerivAt_intervalIntegral_of_contDiff hH y₀).differentiableAt.continuousAt
  | succ k ih =>
    intro H hH
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    let H' : ℝ × ℝ → ℂ := fun p ↦ fderiv ℝ H p ((0 : ℝ), (1 : ℝ))
    have hH'_cd : ContDiff ℝ (k + 1) H' :=
      (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        (hH.fderiv_right (m := k + 1) le_rfl)
    refine ⟨fun y₀ ↦ (hasDerivAt_intervalIntegral_of_contDiff hH y₀).differentiableAt,
      fun htop ↦ by simp at htop, ?_⟩
    have hdeq : deriv (fun y ↦ ∫ x in a..b, H (x, y)) = fun y ↦ ∫ x in a..b, H' (x, y) := by
      ext y₀; exact (hasDerivAt_intervalIntegral_of_contDiff hH y₀).deriv
    rw [hdeq]
    exact ih hH'_cd

private lemma real_eq_zero_at_left_of_cont_supp {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ)
    (h0 : ∀ x < a, f x = 0) : f a = 0 := by
  by_contra h
  rcases Metric.eventually_nhds_iff.mp
    (hf.continuousAt.eventually (Metric.ball_mem_nhds (f a) (abs_pos.mpr h))) with ⟨δ, hδ, hb⟩
  have hdist : dist (a - δ / 2) a < δ := by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have hball := hb hdist
  rw [h0 (a - δ / 2) (by linarith), dist_zero_left, Real.norm_eq_abs] at hball
  exact lt_irrefl _ hball

private lemma real_eq_zero_at_right_of_cont_supp {f : ℝ → ℝ} (hf : Continuous f) (b : ℝ)
    (h0 : ∀ x > b, f x = 0) : f b = 0 := by
  by_contra h
  rcases Metric.eventually_nhds_iff.mp
    (hf.continuousAt.eventually (Metric.ball_mem_nhds (f b) (abs_pos.mpr h))) with ⟨δ, hδ, hb⟩
  have hdist : dist (b + δ / 2) b < δ := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have hball := hb hdist
  rw [h0 (b + δ / 2) (by linarith), dist_zero_left, Real.norm_eq_abs] at hball
  exact lt_irrefl _ hball

private lemma slice_vanish_endpoints {w : ℝ → ℝ} {a b : ℝ} (hw : ContDiff ℝ 3 w)
    (hsupp : ∀ x, x ∉ Icc a b → w x = 0) :
    w a = 0 ∧ w b = 0 ∧ deriv w a = 0 ∧ deriv w b = 0 ∧
      iteratedDeriv 2 w a = 0 ∧ iteratedDeriv 2 w b = 0 := by
  have hw1_cd : ContDiff ℝ 2 (deriv w) := ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hw).2.2
  have hw2_cd : ContDiff ℝ 1 (deriv (deriv w)) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hw1_cd).2.2
  have h1_left : ∀ x < a, deriv w x = 0 := fun x hx ↦ by
    have hev : w =ᶠ[𝓝 x] fun _ ↦ 0 := Filter.eventually_of_mem (Iio_mem_nhds hx)
      fun y hy ↦ hsupp y fun hm ↦ by linarith [hm.1, show y < a from hy]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev |>.deriv
  have h1_right : ∀ x > b, deriv w x = 0 := fun x hx ↦ by
    have hev : w =ᶠ[𝓝 x] fun _ ↦ 0 := Filter.eventually_of_mem (Ioi_mem_nhds hx)
      fun y hy ↦ hsupp y fun hm ↦ by linarith [hm.2, show b < y from hy]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev |>.deriv
  have h2_left : ∀ x < a, deriv (deriv w) x = 0 := fun x hx ↦ by
    have hev : deriv w =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ h1_left y hy
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev |>.deriv
  have h2_right : ∀ x > b, deriv (deriv w) x = 0 := fun x hx ↦ by
    have hev : deriv w =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ h1_right y hy
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev |>.deriv
  refine ⟨real_eq_zero_at_left_of_cont_supp hw.continuous a
      (fun x hx ↦ hsupp x fun hm ↦ by linarith [hm.1]),
    real_eq_zero_at_right_of_cont_supp hw.continuous b
      (fun x hx ↦ hsupp x fun hm ↦ by linarith [hm.2]),
    real_eq_zero_at_left_of_cont_supp hw1_cd.continuous a h1_left,
    real_eq_zero_at_right_of_cont_supp hw1_cd.continuous b h1_right, ?_, ?_⟩
  · simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      real_eq_zero_at_left_of_cont_supp hw2_cd.continuous a h2_left
  · simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      real_eq_zero_at_right_of_cont_supp hw2_cd.continuous b h2_right

private lemma contDiff_three_smoothed_phase {a c r : ℝ} {W φ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hBU : Icc a (a + r) ×ˢ Icc c (c + r) ⊆ U)
    (hW : ContDiff ℝ 3 W) (hW_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → W (x, y) = 0)
    (hφ : ContDiffOn ℝ 4 φ U) :
    ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ (W p : ℂ) * cexp (2 * π * I * (φ p : ℂ))) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ Icc a (a + r) ×ˢ Icc c (c + r)
  · have hφ_at : ContDiffAt ℝ 3 φ p := (hφ.contDiffAt (hU.mem_nhds (hBU hp))).of_le (by norm_num)
    have hW_at : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ (W q : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p hW.contDiffAt
    have hexp_at : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ cexp (2 * π * I * (φ q : ℂ))) p := by
      have harg : ContDiffAt ℝ 3 (fun q : ℝ × ℝ ↦ (2 * π * I : ℂ) * (φ q : ℂ)) p :=
        contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp p hφ_at)
      exact Complex.contDiff_exp.contDiffAt.comp p harg
    exact hW_at.mul hexp_at
  · have hopen : IsOpen ((Icc a (a + r) ×ˢ Icc c (c + r))ᶜ) :=
      (isClosed_Icc.prod isClosed_Icc).isOpen_compl
    have hev : (fun q : ℝ × ℝ ↦ (W q : ℂ) * cexp (2 * π * I * (φ q : ℂ))) =ᶠ[𝓝 p] fun _ ↦ 0 := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq ↦ ?_
      have h0 : W q = 0 := by
        apply hW_supp q.1 q.2
        by_contra hmem
        push Not at hmem
        exact hq ⟨hmem.1, hmem.2⟩
      simp [h0]
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev

private lemma twoDim_fourier_ibp_x {a c r B_W : ℝ} (hr : 0 < r) (hBW : 0 ≤ B_W)
    {W φ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hBU : Icc a (a + r) ×ˢ Icc c (c + r) ⊆ U)
    (hW : ContDiff ℝ 3 W)
    (hW_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → W (x, y) = 0)
    (hW_bd : ∀ j ≤ 3, ∀ x y, |iteratedDeriv j (fun t ↦ W (t, y)) x| ≤ B_W / r ^ j)
    (hφ_cd : ContDiffOn ℝ 4 φ U)
    {y : ℝ} (hy : y ∈ Icc c (c + r)) (u v : ℤ) {Λ D : ℝ} (hΛ : 0 < Λ) (hD : 0 ≤ D)
    (hlb : ∀ x ∈ Icc a (a + r), Λ ≤ |deriv (fun t ↦ φ (t, y)) x - (u : ℝ)|)
    (hdj : ∀ j, 2 ≤ j → j ≤ 4 → ∀ x ∈ Icc a (a + r),
      |iteratedDeriv j (fun t ↦ φ (t, y)) x| ≤ D * Λ / r ^ (j - 1)) :
    ‖∫ x in a..(a + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
        cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ))‖ ≤
      (1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) / (2 * π) ^ 3 * (B_W * r / (r * Λ) ^ 3) := by
  let wx : ℝ → ℝ := fun x ↦ W (x, y)
  let φx : ℝ → ℝ := fun x ↦ φ (x, y) - (u : ℝ) * x - (v : ℝ) * y
  have hwx_cd : ContDiff ℝ 3 wx := hW.comp (contDiff_id.prodMk contDiff_const)
  have hvan := slice_vanish_endpoints hwx_cd fun x hx ↦ hW_supp x y (Or.inl hx)
  have hφx_at : ∀ x ∈ Icc a (a + r), ContDiffAt ℝ 4 φx x := fun x hx ↦
    ((hφ_cd.contDiffAt (hU.mem_nhds (hBU ⟨hx, hy⟩))).comp x
      (contDiffAt_id.prodMk contDiffAt_const) |>.sub
      (contDiffAt_const.mul contDiffAt_id)).sub contDiffAt_const
  have h_deriv_eq : ∀ x ∈ Icc a (a + r), deriv φx x = deriv (fun t ↦ φ (t, y)) x - (u : ℝ) := by
    intro x hx
    have hd1 : HasDerivAt (fun t ↦ φ (t, y)) (deriv (fun t ↦ φ (t, y)) x) x :=
      ((hφ_cd.contDiffAt (hU.mem_nhds (hBU ⟨hx, hy⟩))).comp x
        (contDiffAt_id.prodMk contDiffAt_const) |>.differentiableAt (by norm_num)).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ ↦ (u : ℝ) * t) (u : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (u : ℝ)
    exact ((hd1.sub hd2).sub_const _).deriv
  have h_iter_eq : ∀ j, 2 ≤ j → j ≤ 4 → ∀ x ∈ Icc a (a + r),
      iteratedDeriv j φx x = iteratedDeriv j (fun t ↦ φ (t, y)) x := by
    intro j hj2 hj4 x hx
    have hcd1 : ContDiffAt ℝ j (fun t ↦ φ (t, y)) x :=
      ((hφ_cd.contDiffAt (hU.mem_nhds (hBU ⟨hx, hy⟩))).of_le (by exact_mod_cast hj4)).comp x
        (contDiffAt_id.prodMk contDiffAt_const)
    have hcd2 : ContDiffAt ℝ j (fun t : ℝ ↦ (u : ℝ) * t + (v : ℝ) * y) x :=
      ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt
    have hfun : (fun t ↦ φ (t, y) - (u : ℝ) * t - (v : ℝ) * y) =
        (fun t ↦ φ (t, y)) - (fun t : ℝ ↦ (u : ℝ) * t + (v : ℝ) * y) := by
      ext t; simp only [Pi.sub_apply]; ring
    change iteratedDeriv j (fun t ↦ φ (t, y) - (u : ℝ) * t - (v : ℝ) * y) x = _
    rw [hfun, iteratedDeriv_sub hcd1 hcd2]
    have hzero : iteratedDeriv j (fun t : ℝ ↦ (u : ℝ) * t + (v : ℝ) * y) x = 0 := by
      rcases j with _ | _ | k; · omega
      · omega
      · rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hd1 : deriv (fun t : ℝ ↦ (u : ℝ) * t + (v : ℝ) * y) = fun _ ↦ (u : ℝ) := by
          ext t
          exact (((hasDerivAt_id t).const_mul (u : ℝ)).add_const _).deriv.trans (mul_one _)
        rw [hd1]
        have hd2 : deriv (fun _ : ℝ ↦ (u : ℝ)) = 0 := by ext t; exact deriv_const t (u : ℝ)
        rw [hd2]
        simp
    rw [hzero, sub_zero]
  have hint_eq :
      ∫ x in a..(a + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)) =
        ∫ x in a..(a + r), (wx x : ℂ) * cexp (2 * π * I * (φx x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [wx, φx, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hint_eq]
  have hres := norm_intervalIntegral_exp_le_of_nonstationary (a := a) (b := a + r)
    (by linarith) hBW hr hΛ hD hwx_cd hφx_at hvan.1 hvan.2.1 hvan.2.2.1 hvan.2.2.2.1
    hvan.2.2.2.2.1 hvan.2.2.2.2.2 (fun j hj x _ ↦ hW_bd j hj x y)
    (fun x hx ↦ by rw [h_deriv_eq x hx]; exact hlb x hx)
    (fun j hj2 hj4 x hx ↦ by rw [h_iter_eq j hj2 hj4 x hx]; exact hdj j hj2 hj4 x hx)
  simpa only [add_sub_cancel_left] using hres

private lemma twoDim_fourier_ibp_y {a c r B_W : ℝ} (hr : 0 < r) (hBW : 0 ≤ B_W)
    {W φ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hBU : Icc a (a + r) ×ˢ Icc c (c + r) ⊆ U)
    (hW : ContDiff ℝ 3 W)
    (hW_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → W (x, y) = 0)
    (hW_bd : ∀ j ≤ 3, ∀ x y, |iteratedDeriv j (fun s ↦ W (x, s)) y| ≤ B_W / r ^ j)
    (hφ_cd : ContDiffOn ℝ 4 φ U)
    {x : ℝ} (hx : x ∈ Icc a (a + r)) (u v : ℤ) {Λ D : ℝ} (hΛ : 0 < Λ) (hD : 0 ≤ D)
    (hlb : ∀ y ∈ Icc c (c + r), Λ ≤ |deriv (fun s ↦ φ (x, s)) y - (v : ℝ)|)
    (hdj : ∀ j, 2 ≤ j → j ≤ 4 → ∀ y ∈ Icc c (c + r),
      |iteratedDeriv j (fun s ↦ φ (x, s)) y| ≤ D * Λ / r ^ (j - 1)) :
    ‖∫ y in c..(c + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
        cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ))‖ ≤
      (1 + 20 * D + 60 * D ^ 2 + 30 * D ^ 3) / (2 * π) ^ 3 * (B_W * r / (r * Λ) ^ 3) := by
  let wy : ℝ → ℝ := fun y ↦ W (x, y)
  let φy : ℝ → ℝ := fun y ↦ φ (x, y) - (u : ℝ) * x - (v : ℝ) * y
  have hwy_cd : ContDiff ℝ 3 wy := hW.comp (contDiff_const.prodMk contDiff_id)
  have hvan := slice_vanish_endpoints hwy_cd fun y hy ↦ hW_supp x y (Or.inr hy)
  have hφy_at : ∀ y ∈ Icc c (c + r), ContDiffAt ℝ 4 φy y := fun y hy ↦
    ((hφ_cd.contDiffAt (hU.mem_nhds (hBU ⟨hx, hy⟩))).comp y
      (contDiffAt_const.prodMk contDiffAt_id) |>.sub contDiffAt_const).sub
      (contDiffAt_const.mul contDiffAt_id)
  have h_deriv_eq : ∀ y ∈ Icc c (c + r), deriv φy y = deriv (fun s ↦ φ (x, s)) y - (v : ℝ) := by
    intro y hy
    have hd1 : HasDerivAt (fun s ↦ φ (x, s)) (deriv (fun s ↦ φ (x, s)) y) y :=
      ((hφ_cd.contDiffAt (hU.mem_nhds (hBU ⟨hx, hy⟩))).comp y
        (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt (by norm_num)).hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ (v : ℝ) * s) (v : ℝ) y := by
      simpa using (hasDerivAt_id y).const_mul (v : ℝ)
    exact ((hd1.sub_const _).sub hd2).deriv
  have h_iter_eq : ∀ j, 2 ≤ j → j ≤ 4 → ∀ y ∈ Icc c (c + r),
      iteratedDeriv j φy y = iteratedDeriv j (fun s ↦ φ (x, s)) y := by
    intro j hj2 hj4 y hy
    have hcd1 : ContDiffAt ℝ j (fun s ↦ φ (x, s)) y :=
      ((hφ_cd.contDiffAt (hU.mem_nhds (hBU ⟨hx, hy⟩))).of_le (by exact_mod_cast hj4)).comp y
        (contDiffAt_const.prodMk contDiffAt_id)
    have hcd2 : ContDiffAt ℝ j (fun s : ℝ ↦ (u : ℝ) * x + (v : ℝ) * s) y :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    have hfun : (fun s ↦ φ (x, s) - (u : ℝ) * x - (v : ℝ) * s) =
        (fun s ↦ φ (x, s)) - (fun s : ℝ ↦ (u : ℝ) * x + (v : ℝ) * s) := by
      ext s; simp only [Pi.sub_apply]; ring
    change iteratedDeriv j (fun s ↦ φ (x, s) - (u : ℝ) * x - (v : ℝ) * s) y = _
    rw [hfun, iteratedDeriv_sub hcd1 hcd2]
    have hzero : iteratedDeriv j (fun s : ℝ ↦ (u : ℝ) * x + (v : ℝ) * s) y = 0 := by
      rcases j with _ | _ | k; · omega
      · omega
      · rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hd1 : deriv (fun s : ℝ ↦ (u : ℝ) * x + (v : ℝ) * s) = fun _ ↦ (v : ℝ) := by
          ext s
          exact (((hasDerivAt_id s).const_mul (v : ℝ)).const_add _).deriv.trans (mul_one _)
        rw [hd1]
        have hd2 : deriv (fun _ : ℝ ↦ (v : ℝ)) = 0 := by ext s; exact deriv_const s (v : ℝ)
        rw [hd2]
        simp
    rw [hzero, sub_zero]
  have hint_eq :
      ∫ y in c..(c + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)) =
        ∫ y in c..(c + r), (wy y : ℂ) * cexp (2 * π * I * (φy y : ℂ)) := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [wy, φy, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hint_eq]
  have hres := norm_intervalIntegral_exp_le_of_nonstationary (a := c) (b := c + r)
    (by linarith) hBW hr hΛ hD hwy_cd hφy_at hvan.1 hvan.2.1 hvan.2.2.1 hvan.2.2.2.1
    hvan.2.2.2.2.1 hvan.2.2.2.2.2 (fun j hj y _ ↦ hW_bd j hj x y)
    (fun y hy ↦ by rw [h_deriv_eq y hy]; exact hlb y hy)
    (fun j hj2 hj4 y hy ↦ by rw [h_iter_eq j hj2 hj4 y hy]; exact hdj j hj2 hj4 y hy)
  simpa only [add_sub_cancel_left] using hres

private lemma twoDim_fourier_swap {a c r : ℝ} (hr : 0 ≤ r) {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (u v : ℤ) :
    (∫ x in a..(a + r), ∫ y in c..(c + r),
        F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ))) =
      ∫ y in c..(c + r), ∫ x in a..(a + r),
        F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)) := by
  simp only [intervalIntegral.integral_of_le (by linarith : a ≤ a + r),
    intervalIntegral.integral_of_le (by linarith : c ≤ c + r)]
  refine MeasureTheory.integral_integral_swap ?_
  have hcomp : IsCompact (Icc a (a + r) ×ˢ Icc c (c + r)) := isCompact_Icc.prod isCompact_Icc
  have hcont : Continuous fun z : ℝ × ℝ ↦
      F z * cexp (-2 * π * I * ((u : ℝ) * z.1 + (v : ℝ) * z.2 : ℂ)) :=
    hF.mul (Complex.continuous_exp.comp (by fun_prop))
  have hint_cc : IntegrableOn (Function.uncurry fun x y ↦
      F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)))
      (Icc a (a + r) ×ˢ Icc c (c + r)) volume :=
    hcont.continuousOn.integrableOn_compact hcomp
  have hint_sub := hint_cc.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict] using hint_sub

private lemma twoDim_fourier_offdiag_bd {a c r B_W D_off : ℝ}
    (hr : 1 ≤ r) (hBW : 0 ≤ B_W) (hD_off : 0 ≤ D_off)
    {W φ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hBU : Icc a (a + r) ×ˢ Icc c (c + r) ⊆ U)
    (hW : ContDiff ℝ 3 W)
    (hW_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → W (x, y) = 0)
    (hW_bd : ∀ j ≤ 3, ∀ x y,
      |iteratedDeriv j (fun t ↦ W (t, y)) x| ≤ B_W / r ^ j ∧
      |iteratedDeriv j (fun s ↦ W (x, s)) y| ≤ B_W / r ^ j)
    (hφ_cd : ContDiffOn ℝ 4 φ U)
    (hφ_d1 : ∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r), ‖fderiv ℝ φ p‖ ≤ 1 / 4)
    (hφ_d_off : ∀ j, 2 ≤ j → j ≤ 4 → ∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r),
      ‖iteratedFDeriv ℝ j φ p‖ ≤ D_off / r ^ (j - 1))
    (hF_cont : Continuous fun p ↦ (W p : ℂ) * cexp (2 * π * I * (φ p : ℂ)))
    {p : ℤ × ℤ} (hp0 : p ≠ (0, 0)) :
    ‖∫ x in a..(a + r), ∫ y in c..(c + r),
        ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * ((p.1 : ℝ) * x + (p.2 : ℝ) * y : ℂ))‖ ≤
      ((1 + 20 * (4 / 3 * D_off) + 60 * (4 / 3 * D_off) ^ 2 + 30 * (4 / 3 * D_off) ^ 3) /
          (2 * π) ^ 3 * (4 / 3) ^ 3) * (B_W / r) *
        ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹ := by
  rcases p with ⟨u, v⟩
  have hr_pos : 0 < r := by linarith
  have hab : a ≤ a + r := by linarith
  have hcd : c ≤ c + r := by linarith
  let M : ℕ := max u.natAbs v.natAbs
  have hM_pos : 1 ≤ M := by
    by_contra h
    have h0 : M = 0 := by omega
    exact hp0 (Prod.ext (Int.natAbs_eq_zero.mp (by omega)) (Int.natAbs_eq_zero.mp (by omega)))
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  let Λ : ℝ := 3 / 4 * (M : ℝ)
  have hΛ_pos : 0 < Λ := by positivity
  have hΛ_ge : 3 / 4 ≤ Λ := by simp only [Λ]; linarith
  by_cases huv : v.natAbs ≤ u.natAbs
  · have hMu : (M : ℝ) = |(u : ℝ)| := by
      have h1 : M = u.natAbs := max_eq_left huv
      rw [h1, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have h_in (y : ℝ) (hy : y ∈ Icc c (c + r)) :
        ‖∫ x in a..(a + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
            cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ))‖ ≤
          (1 + 20 * (4 / 3 * D_off) + 60 * (4 / 3 * D_off) ^ 2 +
            30 * (4 / 3 * D_off) ^ 3) / (2 * π) ^ 3 * (B_W * r / (r * Λ) ^ 3) := by
      refine twoDim_fourier_ibp_x hr_pos hBW hU hBU hW hW_supp (fun j hj x y ↦ (hW_bd j hj x y).1)
        hφ_cd hy u v hΛ_pos (by positivity) (fun x hx ↦ ?_) (fun j hj2 hj4 x hx ↦ ?_)
      · have hd1 : |deriv (fun t ↦ φ (t, y)) x| ≤ 1 / 4 := by
          rw [fderiv_slice_fst_eq hU (hφ_cd.of_le (by norm_num)) (p := (x, y)) (hBU ⟨hx, hy⟩),
            ← Real.norm_eq_abs]
          refine ((fderiv ℝ φ (x, y)).le_opNorm _).trans ?_
          have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by rw [Prod.norm_def]; norm_num
          rw [h10, mul_one]
          exact hφ_d1 (x, y) ⟨hx, hy⟩
        have htri := abs_sub_abs_le_abs_sub (u : ℝ) (deriv (fun t ↦ φ (t, y)) x)
        rw [abs_sub_comm] at htri
        change Λ ≤ |deriv (fun t ↦ φ (t, y)) x - (u : ℝ)|
        simp only [Λ]; linarith [hMu, hM_real]
      · have hslice := norm_iteratedDeriv_slice_fst_le hU hφ_cd (j := j)
          (by exact_mod_cast hj4) (hBU ⟨hx, hy⟩)
        have hbd := hslice.trans (hφ_d_off j hj2 hj4 (x, y) ⟨hx, hy⟩)
        have hmul : D_off ≤ (4 / 3 * D_off) * Λ := by
          calc D_off = (4 / 3 * D_off) * (3 / 4) := by ring
            _ ≤ (4 / 3 * D_off) * Λ := by gcongr
        calc |iteratedDeriv j (fun t ↦ φ (t, y)) x| ≤ D_off / r ^ (j - 1) := hbd
          _ ≤ (4 / 3 * D_off) * Λ / r ^ (j - 1) := by gcongr
    have hout := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + r)
      (C := (1 + 20 * (4 / 3 * D_off) + 60 * (4 / 3 * D_off) ^ 2 +
        30 * (4 / 3 * D_off) ^ 3) / (2 * π) ^ 3 * (B_W * r / (r * Λ) ^ 3))
      (f := fun y ↦ ∫ x in a..(a + r),
        ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)))
      fun y hy ↦ h_in y (by rw [uIoc_of_le hcd] at hy; exact ⟨hy.1.le, hy.2⟩)
    rw [twoDim_fourier_swap hr_pos.le hF_cont]
    rw [show |c + r - c| = r by rw [add_sub_cancel_left, abs_of_pos hr_pos]] at hout
    refine hout.trans_eq ?_
    rw [← Nat.cast_max]
    change _ = _ * (B_W / r) * ((M : ℝ) ^ 3)⁻¹
    simp only [Λ]
    field_simp [hr_pos.ne', hM_real]
  · have hMv : (M : ℝ) = |(v : ℝ)| := by
      have h1 : M = v.natAbs := max_eq_right (le_of_not_ge huv)
      rw [h1, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have h_in (x : ℝ) (hx : x ∈ Icc a (a + r)) :
        ‖∫ y in c..(c + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
            cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ))‖ ≤
          (1 + 20 * (4 / 3 * D_off) + 60 * (4 / 3 * D_off) ^ 2 +
            30 * (4 / 3 * D_off) ^ 3) / (2 * π) ^ 3 * (B_W * r / (r * Λ) ^ 3) := by
      refine twoDim_fourier_ibp_y hr_pos hBW hU hBU hW hW_supp (fun j hj x y ↦ (hW_bd j hj x y).2)
        hφ_cd hx u v hΛ_pos (by positivity) (fun y hy ↦ ?_) (fun j hj2 hj4 y hy ↦ ?_)
      · have hd1 : |deriv (fun s ↦ φ (x, s)) y| ≤ 1 / 4 := by
          rw [fderiv_slice_snd_eq hU (hφ_cd.of_le (by norm_num)) (p := (x, y)) (hBU ⟨hx, hy⟩),
            ← Real.norm_eq_abs]
          refine ((fderiv ℝ φ (x, y)).le_opNorm _).trans ?_
          have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by rw [Prod.norm_def]; norm_num
          rw [h01, mul_one]
          exact hφ_d1 (x, y) ⟨hx, hy⟩
        have htri := abs_sub_abs_le_abs_sub (v : ℝ) (deriv (fun s ↦ φ (x, s)) y)
        rw [abs_sub_comm] at htri
        change Λ ≤ |deriv (fun s ↦ φ (x, s)) y - (v : ℝ)|
        simp only [Λ]; linarith [hMv, hM_real]
      · have hslice := norm_iteratedDeriv_slice_snd_le hU hφ_cd (j := j)
          (by exact_mod_cast hj4) (hBU ⟨hx, hy⟩)
        have hbd := hslice.trans (hφ_d_off j hj2 hj4 (x, y) ⟨hx, hy⟩)
        have hmul : D_off ≤ (4 / 3 * D_off) * Λ := by
          calc D_off = (4 / 3 * D_off) * (3 / 4) := by ring
            _ ≤ (4 / 3 * D_off) * Λ := by gcongr
        calc |iteratedDeriv j (fun s ↦ φ (x, s)) y| ≤ D_off / r ^ (j - 1) := hbd
          _ ≤ (4 / 3 * D_off) * Λ / r ^ (j - 1) := by gcongr
    have hout := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + r)
      (C := (1 + 20 * (4 / 3 * D_off) + 60 * (4 / 3 * D_off) ^ 2 +
        30 * (4 / 3 * D_off) ^ 3) / (2 * π) ^ 3 * (B_W * r / (r * Λ) ^ 3))
      (f := fun x ↦ ∫ y in c..(c + r),
        ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * ((u : ℝ) * x + (v : ℝ) * y : ℂ)))
      fun x hx ↦ h_in x (by rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩)
    rw [show |a + r - a| = r by rw [add_sub_cancel_left, abs_of_pos hr_pos]] at hout
    refine hout.trans_eq ?_
    rw [← Nat.cast_max]
    change _ = _ * (B_W / r) * ((M : ℝ) ^ 3)⁻¹
    simp only [Λ]
    field_simp [hr_pos.ne', hM_real]

private lemma twoDim_fourier_zero_bd {a c r B_W D₀ Λ₀ : ℝ}
    (hr : 1 ≤ r) (hBW : 0 ≤ B_W) (hΛ₀ : 0 < Λ₀) (hD₀ : 0 ≤ D₀)
    {W φ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hBU : Icc a (a + r) ×ˢ Icc c (c + r) ⊆ U)
    (hW : ContDiff ℝ 3 W)
    (hW_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → W (x, y) = 0)
    (hW_bd : ∀ j ≤ 3, ∀ x y,
      |iteratedDeriv j (fun t ↦ W (t, y)) x| ≤ B_W / r ^ j ∧
      |iteratedDeriv j (fun s ↦ W (x, s)) y| ≤ B_W / r ^ j)
    (hφ_cd : ContDiffOn ℝ 4 φ U)
    (hφ_lb :
      (∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r), Λ₀ ≤ |deriv (fun t ↦ φ (t, p.2)) p.1|) ∨
      (∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r), Λ₀ ≤ |deriv (fun s ↦ φ (p.1, s)) p.2|))
    (hφ_d0 : ∀ j, 2 ≤ j → j ≤ 4 → ∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r),
      ‖iteratedFDeriv ℝ j φ p‖ ≤ D₀ * Λ₀ / r ^ (j - 1))
    (hF_cont : Continuous fun p ↦ (W p : ℂ) * cexp (2 * π * I * (φ p : ℂ))) :
    ‖∫ x in a..(a + r), ∫ y in c..(c + r),
        ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y : ℂ))‖ ≤
      min (r ^ 2 * B_W)
        ((1 + 20 * D₀ + 60 * D₀ ^ 2 + 30 * D₀ ^ 3) / (2 * π) ^ 3 * (B_W / (r * Λ₀ ^ 3))) := by
  have hr_pos : 0 < r := by linarith
  have hab : a ≤ a + r := by linarith
  have hcd : c ≤ c + r := by linarith
  refine le_min ?_ ?_
  · have hin : ∀ x ∈ uIoc a (a + r),
        ‖∫ y in c..(c + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
            cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y : ℂ))‖ ≤
          r * B_W := fun x _ ↦ by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + r)
        (C := B_W) (f := fun y ↦ ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y : ℂ)))
        fun y _ ↦ by
          have hW0 : |W (x, y)| ≤ B_W := by
            simpa [iteratedDeriv_zero] using (hW_bd 0 (by omega) x y).1
          have hexp1 : ‖cexp (2 * π * I * (φ (x, y) : ℂ))‖ = 1 := by
            rw [show (2 : ℂ) * π * I * (φ (x, y) : ℂ) =
              ((2 * π * φ (x, y) : ℝ) : ℂ) * I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          have hexp2 :
              ‖cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y : ℂ))‖ = 1 := by
            simp
          rw [norm_mul, norm_mul, hexp1, hexp2, mul_one, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
          exact hW0
      rw [show |c + r - c| = r by rw [add_sub_cancel_left, abs_of_pos hr_pos]] at hbd
      linarith
    have hout := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + r)
      (C := r * B_W) (f := fun x ↦ ∫ y in c..(c + r),
        ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y : ℂ))) hin
    rw [show |a + r - a| = r by rw [add_sub_cancel_left, abs_of_pos hr_pos]] at hout
    calc _ ≤ r * B_W * r := hout
      _ = r ^ 2 * B_W := by ring
  · rcases hφ_lb with hlb_x | hlb_y
    · have h_in (y : ℝ) (hy : y ∈ Icc c (c + r)) :
          ‖∫ x in a..(a + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
              cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y : ℂ))‖ ≤
            (1 + 20 * D₀ + 60 * D₀ ^ 2 + 30 * D₀ ^ 3) / (2 * π) ^ 3 *
              (B_W * r / (r * Λ₀) ^ 3) := by
        refine twoDim_fourier_ibp_x hr_pos hBW hU hBU hW hW_supp
          (fun j hj x y ↦ (hW_bd j hj x y).1) hφ_cd hy 0 0 hΛ₀ hD₀
          (fun x hx ↦ by simpa using hlb_x (x, y) ⟨hx, hy⟩)
          (fun j hj2 hj4 x hx ↦ (norm_iteratedDeriv_slice_fst_le hU hφ_cd (j := j)
            (by exact_mod_cast hj4) (hBU ⟨hx, hy⟩)).trans (hφ_d0 j hj2 hj4 (x, y) ⟨hx, hy⟩))
      have hout := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := c + r)
        (C := (1 + 20 * D₀ + 60 * D₀ ^ 2 + 30 * D₀ ^ 3) / (2 * π) ^ 3 *
          (B_W * r / (r * Λ₀) ^ 3))
        (f := fun y ↦ ∫ x in a..(a + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y : ℂ)))
        fun y hy ↦ h_in y (by rw [uIoc_of_le hcd] at hy; exact ⟨hy.1.le, hy.2⟩)
      rw [twoDim_fourier_swap hr_pos.le hF_cont]
      rw [show |c + r - c| = r by rw [add_sub_cancel_left, abs_of_pos hr_pos]] at hout
      refine hout.trans_eq ?_
      field_simp [hr_pos.ne', hΛ₀.ne']
    · have h_in (x : ℝ) (hx : x ∈ Icc a (a + r)) :
          ‖∫ y in c..(c + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
              cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y : ℂ))‖ ≤
            (1 + 20 * D₀ + 60 * D₀ ^ 2 + 30 * D₀ ^ 3) / (2 * π) ^ 3 *
              (B_W * r / (r * Λ₀) ^ 3) := by
        refine twoDim_fourier_ibp_y hr_pos hBW hU hBU hW hW_supp
          (fun j hj x y ↦ (hW_bd j hj x y).2) hφ_cd hx 0 0 hΛ₀ hD₀
          (fun y hy ↦ by simpa using hlb_y (x, y) ⟨hx, hy⟩)
          (fun j hj2 hj4 y hy ↦ (norm_iteratedDeriv_slice_snd_le hU hφ_cd (j := j)
            (by exact_mod_cast hj4) (hBU ⟨hx, hy⟩)).trans (hφ_d0 j hj2 hj4 (x, y) ⟨hx, hy⟩))
      have hout := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + r)
        (C := (1 + 20 * D₀ + 60 * D₀ ^ 2 + 30 * D₀ ^ 3) / (2 * π) ^ 3 *
          (B_W * r / (r * Λ₀) ^ 3))
        (f := fun x ↦ ∫ y in c..(c + r), ((W (x, y) : ℂ) * cexp (2 * π * I * (φ (x, y) : ℂ))) *
          cexp (-2 * π * I * (((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y : ℂ)))
        fun x hx ↦ h_in x (by rw [uIoc_of_le hab] at hx; exact ⟨hx.1.le, hx.2⟩)
      rw [show |a + r - a| = r by rw [add_sub_cancel_left, abs_of_pos hr_pos]] at hout
      refine hout.trans_eq ?_
      field_simp [hr_pos.ne', hΛ₀.ne']

lemma twoDim_smoothed_phase_nonstationary_sum_bound
    {a c r B_W D_off D₀ Λ₀ : ℝ}
    (hr : 1 ≤ r) (hBW : 0 ≤ B_W) (hD_off : 0 ≤ D_off) (hΛ₀ : 0 < Λ₀) (hD₀ : 0 ≤ D₀)
    {W φ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hBU : Icc a (a + r) ×ˢ Icc c (c + r) ⊆ U)
    (hW : ContDiff ℝ 3 W)
    (hW_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → W (x, y) = 0)
    (hW_bd : ∀ j ≤ 3, ∀ x y,
      |iteratedDeriv j (fun t ↦ W (t, y)) x| ≤ B_W / r ^ j ∧
      |iteratedDeriv j (fun s ↦ W (x, s)) y| ≤ B_W / r ^ j)
    (hφ_cd : ContDiffOn ℝ 4 φ U)
    (hφ_d1 : ∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r), ‖fderiv ℝ φ p‖ ≤ 1 / 4)
    (hφ_d_off : ∀ j, 2 ≤ j → j ≤ 4 → ∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r),
      ‖iteratedFDeriv ℝ j φ p‖ ≤ D_off / r ^ (j - 1))
    (hφ_lb :
      (∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r), Λ₀ ≤ |deriv (fun t ↦ φ (t, p.2)) p.1|) ∨
      (∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r), Λ₀ ≤ |deriv (fun s ↦ φ (p.1, s)) p.2|))
    (hφ_d0 : ∀ j, 2 ≤ j → j ≤ 4 → ∀ p ∈ Icc a (a + r) ×ˢ Icc c (c + r),
      ‖iteratedFDeriv ℝ j φ p‖ ≤ D₀ * Λ₀ / r ^ (j - 1))
    {A₁ B₁ A₂ B₂ : ℤ}
    (hA₁ : (A₁ : ℝ) ≤ a) (hB₁ : a + r ≤ (B₁ : ℝ))
    (hA₂ : (A₂ : ℝ) ≤ c) (hB₂ : c + r ≤ (B₂ : ℝ)) :
    ‖∑ m ∈ Finset.Icc A₁ B₁, ∑ n ∈ Finset.Icc A₂ B₂,
        (W (m, n) : ℂ) * cexp (2 * π * I * (φ (m, n) : ℂ))‖ ≤
      24 * ((1 + 20 * (4 / 3 * D_off) + 60 * (4 / 3 * D_off) ^ 2 + 30 * (4 / 3 * D_off) ^ 3) /
          (2 * π) ^ 3 * (4 / 3) ^ 3) * (B_W / r) +
        min (r ^ 2 * B_W)
          ((1 + 20 * D₀ + 60 * D₀ ^ 2 + 30 * D₀ ^ 3) / (2 * π) ^ 3 * (B_W / (r * Λ₀ ^ 3))) := by
  let F : ℝ × ℝ → ℂ := fun p ↦ (W p : ℂ) * cexp (2 * π * I * (φ p : ℂ))
  have hab : a ≤ a + r := by linarith
  have hcd : c ≤ c + r := by linarith
  have hF_cd : ContDiff ℝ 3 F := contDiff_three_smoothed_phase hU hBU hW hW_supp hφ_cd
  have hF_supp : ∀ x y, (x ∉ Icc a (a + r) ∨ y ∉ Icc c (c + r)) → F (x, y) = 0 := fun x y hxy ↦ by
    simp [F, hW_supp x y hxy]
  have hFx : ∀ y, ContDiff ℝ 2 (fun x ↦ F (x, y)) := fun y ↦
    (hF_cd.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hFy_hat : ∀ u : ℤ, ContDiff ℝ 2
      (fun y ↦ ∫ x in a..(a + r), F (x, y) * cexp (-2 * π * I * ((u : ℝ) * x : ℂ))) := fun u ↦ by
    let H : ℝ × ℝ → ℂ := fun p ↦ F p * cexp (-2 * π * I * ((u : ℝ) * p.1 : ℂ))
    have hH_cd : ContDiff ℝ 3 H := hF_cd.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))))
    simpa only [Nat.cast_ofNat, H] using contDiff_intervalIntegral_of_contDiff 2 hH_cd
  let Ihat : ℤ × ℤ → ℂ := fun p ↦
    ∫ x in a..(a + r), ∫ y in c..(c + r),
      F (x, y) * cexp (-2 * π * I * ((p.1 : ℝ) * x + (p.2 : ℝ) * y : ℂ))
  let C_off : ℝ :=
    (1 + 20 * (4 / 3 * D_off) + 60 * (4 / 3 * D_off) ^ 2 + 30 * (4 / 3 * D_off) ^ 3) /
      (2 * π) ^ 3 * (4 / 3) ^ 3
  have h_offdiag_bd : ∀ p : ℤ × ℤ, p ≠ (0, 0) →
      ‖Ihat p‖ ≤ C_off * (B_W / r) * ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹ := fun p hp ↦
    twoDim_fourier_offdiag_bd hr hBW hD_off hU hBU hW hW_supp hW_bd hφ_cd hφ_d1 hφ_d_off
      hF_cd.continuous hp
  have h_zero_bd :
      ‖Ihat (0, 0)‖ ≤
        min (r ^ 2 * B_W)
          ((1 + 20 * D₀ + 60 * D₀ ^ 2 + 30 * D₀ ^ 3) / (2 * π) ^ 3 * (B_W / (r * Λ₀ ^ 3))) :=
    twoDim_fourier_zero_bd hr hBW hΛ₀ hD₀ hU hBU hW hW_supp hW_bd hφ_cd hφ_lb hφ_d0
      hF_cd.continuous
  have hIhat_sum : Summable Ihat := by
    let dom : ℤ × ℤ → ℝ := fun p ↦
      if p = (0, 0) then ‖Ihat (0, 0)‖
      else C_off * (B_W / r) * ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹
    have hdom_sum : Summable dom := by
      have h1 := summable_inv_max_cube_twoDim.mul_left (C_off * (B_W / r))
      have h2 : Summable fun p : ℤ × ℤ ↦ if p = (0, 0) then ‖Ihat (0, 0)‖ else 0 :=
        summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp ↦ by simp_all
      refine (h2.add h1).congr fun p ↦ ?_
      by_cases hp : p = (0, 0)
      · subst hp; simp only [dom, ↓reduceIte, mul_zero, add_zero]
      · simp only [dom, hp, ↓reduceIte, zero_add]
    refine Summable.of_norm_bounded hdom_sum fun p ↦ ?_
    by_cases hp : p = (0, 0)
    · subst hp; simp only [dom, ↓reduceIte, le_refl]
    · simp only [dom, hp, ↓reduceIte]; exact h_offdiag_bd p hp
  have hpoiss := sum_eq_tsum_fourierIntegral_twoDim hab hcd hA₁ hB₁ hA₂ hB₂
    hF_supp hFx hFy_hat hIhat_sum hF_cd.continuous
  rw [hpoiss]
  let I0 : ℤ × ℤ → ℂ := fun p ↦ if p = (0, 0) then Ihat (0, 0) else 0
  let Irest : ℤ × ℤ → ℂ := fun p ↦ if p = (0, 0) then 0 else Ihat p
  have hI0_sum : Summable I0 :=
    summable_of_ne_finset_zero (s := {(0, 0)}) fun p hp ↦ by simp_all [I0]
  have hIrest_sum : Summable Irest :=
    (hIhat_sum.sub hI0_sum).congr fun p ↦ by
      by_cases h : p = (0, 0)
      · simp only [I0, Irest, h, ↓reduceIte, sub_self]
      · simp only [I0, Irest, h, ↓reduceIte, sub_zero]
  have hsplit : ∑' p : ℤ × ℤ, Ihat p = Ihat (0, 0) + ∑' p : ℤ × ℤ, Irest p := by
    have heq : Ihat = fun p ↦ I0 p + Irest p := funext fun p ↦ by
      by_cases h : p = (0, 0)
      · simp only [I0, Irest, h, ↓reduceIte, add_zero]
      · simp only [I0, Irest, h, ↓reduceIte, zero_add]
    rw [heq, hI0_sum.tsum_add hIrest_sum,
      tsum_eq_single (0, 0) fun p hp ↦ by simp only [I0, hp, ↓reduceIte]]
    simp only [I0, Irest, ↓reduceIte, add_zero]
  have hrest_dom : Summable fun p : ℤ × ℤ ↦
      if p = (0, 0) then (0 : ℝ)
      else C_off * (B_W / r) * ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹ := by
    refine (summable_inv_max_cube_twoDim.mul_left (C_off * (B_W / r))).congr fun p ↦ ?_
    by_cases hp : p = (0, 0) <;> simp only [hp, ↓reduceIte, mul_zero]
  have hrest_bd : ‖∑' p : ℤ × ℤ, Irest p‖ ≤ 24 * C_off * (B_W / r) := by
    have h1 := norm_tsum_le_tsum_norm hIrest_sum.norm
    have h2 : ∑' p : ℤ × ℤ, ‖Irest p‖ ≤
        ∑' p : ℤ × ℤ, (if p = (0, 0) then (0 : ℝ)
          else C_off * (B_W / r) * ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹) := by
      refine hIrest_sum.norm.tsum_le_tsum (fun p ↦ ?_) hrest_dom
      by_cases hp : p = (0, 0)
      · simp only [Irest, hp, ↓reduceIte, norm_zero, le_refl]
      · simp only [Irest, hp, ↓reduceIte]; exact h_offdiag_bd p hp
    have h3 :
        ∑' p : ℤ × ℤ, (if p = (0, 0) then (0 : ℝ)
          else C_off * (B_W / r) * ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹) =
          (C_off * (B_W / r)) *
            ∑' p : ℤ × ℤ, (if p = (0, 0) then (0 : ℝ)
              else ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹) := by
      rw [← tsum_mul_left]
      congr 1 with p
      by_cases hp : p = (0, 0) <;> simp only [hp, ↓reduceIte, mul_zero]
    refine h1.trans (h2.trans (h3 ▸ ?_))
    calc (C_off * (B_W / r)) *
            ∑' p : ℤ × ℤ, (if p = (0, 0) then (0 : ℝ)
              else ((max p.1.natAbs p.2.natAbs : ℝ) ^ 3)⁻¹)
        ≤ (C_off * (B_W / r)) * 24 :=
          mul_le_mul_of_nonneg_left tsum_inv_max_cube_twoDim_le (by positivity)
      _ = 24 * C_off * (B_W / r) := by ring
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add h_zero_bd hrest_bd).trans_eq (add_comm _ _))

end PaperLib.ExponentialSum
