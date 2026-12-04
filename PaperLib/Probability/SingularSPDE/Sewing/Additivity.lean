module

public import PaperLib.Probability.SingularSPDE.Sewing.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sewing Additivity, Uniqueness, Hölder Inheritance, and Critical Divergence

This module establishes follow-up results to `Sewing.Basic` for Gubinelli's Banach-valued sewing
lemma: Young's partition-coarsening induction and unconditional Chasles additivity of
`ProbabilityTheory.sewingMap` without any continuity hypothesis on the germ, uniqueness of
additive superlinear approximations, $\alpha$-Hölder inheritance and continuity of the sewn
primitive, and the borderline $\theta = 1$ logarithmic counterexample proving sharpness of the
$\theta > 1$ threshold.

## Main declarations

- `ProbabilityTheory.sewingMap_add_adjacent`, `ProbabilityTheory.isAdditiveOn_sewingMap`:
  unconditional Chasles additivity of `sewingMap` via Young's partition-coarsening induction.
- `ProbabilityTheory.eq_zero_of_isAdditiveOn_of_norm_le`,
  `ProbabilityTheory.eq_sewingMap_of_isAdditiveOn_of_sub_bound`,
  `ProbabilityTheory.existsUnique_isAdditiveOn_and_sub_bound`: uniqueness and existence-uniqueness
  of Gubinelli's sewing map.
- `ProbabilityTheory.norm_sewingMap_le_of_holder`,
  `ProbabilityTheory.continuousOn_sewingMap_right`: $\alpha$-Hölder inheritance and continuity of
  the sewn primitive.
- `ProbabilityTheory.criticalLogGerm`, `ProbabilityTheory.continuous_criticalLogGerm`,
  `ProbabilityTheory.norm_sewingCoboundary_criticalLogGerm_le`,
  `ProbabilityTheory.hasSewingBoundOn_criticalLogGerm`,
  `ProbabilityTheory.dyadicSewingSum_criticalLogGerm_zero_one`,
  `ProbabilityTheory.tendsto_dyadicSewingSum_criticalLogGerm_atTop`: borderline $\theta = 1$
  counterexample with linearly diverging dyadic sewing sums.
-/

open Filter Finset Real
open scoped Topology

namespace ProbabilityTheory

/-! ### Young's partition-coarsening induction and unconditional Chasles additivity -/

section SewingAdditivity
variable {E : Type*} [NormedAddCommGroup E]

private def natSkip (k i : ℕ) : ℕ := if i < k then i else i + 1

private lemma natSkip_mono (k : ℕ) : Monotone (natSkip k) := by
  intro i j hij; simp only [natSkip]; split_ifs <;> omega

private lemma sum_range_erase_interior (A : ℝ → ℝ → E) (y : ℕ → ℝ) {m j : ℕ} (hj : j ≤ m) :
    (∑ i ∈ range (m + 2), A (y i) (y (i + 1))) -
      (∑ i ∈ range (m + 1), A (y (natSkip (j + 1) i)) (y (natSkip (j + 1) (i + 1)))) =
      -sewingCoboundary A (y j) (y (j + 1)) (y (j + 2)) := by
  induction m with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp only [sum_range_succ, sum_range_zero, zero_add, natSkip, ↓reduceIte, lt_self_iff_false,
      sewingCoboundary_apply]; abel
  | succ k ih =>
    rcases Nat.of_le_succ hj with hjk | rfl
    · rw [sum_range_succ (fun i ↦ A (y i) (y (i + 1))) (k + 2),
        sum_range_succ (fun i ↦ A (y (natSkip (j + 1) i)) (y (natSkip (j + 1) (i + 1)))) (k + 1)]
      simp only [natSkip, show ¬ k + 1 < j + 1 by omega, show ¬ k + 1 + 1 < j + 1 by omega,
        ↓reduceIte, ← ih hjk]; abel
    · rw [sum_range_succ (fun i ↦ A (y i) (y (i + 1))) (k + 2),
        sum_range_succ (fun i ↦ A (y i) (y (i + 1))) (k + 1),
        sum_range_succ (fun i ↦ A (y i) (y (i + 1))) k,
        sum_range_succ (fun i ↦ A (y (natSkip (k + 2) i)) (y (natSkip (k + 2) (i + 1)))) (k + 1),
        sum_range_succ (fun i ↦ A (y (natSkip (k + 2) i)) (y (natSkip (k + 2) (i + 1)))) k]
      have hsum : ∑ i ∈ range k, A (y (natSkip (k + 2) i)) (y (natSkip (k + 2) (i + 1))) =
          ∑ i ∈ range k, A (y i) (y (i + 1)) := sum_congr rfl fun i hi ↦ by
        have hik := mem_range.mp hi
        simp only [natSkip, show i < k + 2 by omega, show i + 1 < k + 2 by omega, ↓reduceIte]
      rw [hsum]
      simp only [natSkip, show k < k + 2 by omega, show k + 1 < k + 2 by omega, lt_self_iff_false,
        ↓reduceIte, sewingCoboundary_apply]
      abel

private lemma exists_interior_small_span_nat (y : ℕ → ℝ) {m : ℕ}
    (hy : MonotoneOn y (Set.Iic (m + 2))) :
    ∃ j ≤ m, y (j + 2) - y j ≤ 2 / ((m + 1 : ℕ) : ℝ) * (y (m + 2) - y 0) := by
  have hsum : ∑ j ∈ range (m + 1), (y (j + 2) - y j) = (y (m + 2) - y 1) + (y (m + 1) - y 0) := by
    simp_rw [show ∀ j, y (j + 2) - y j = (y (j + 2) - y (j + 1)) + (y (j + 1) - y j) from
      fun _ ↦ by ring, sum_add_distrib]
    rw [sum_range_sub (fun j ↦ y (j + 1)) (m + 1), sum_range_sub y (m + 1)]
  have h01 : y 0 ≤ y 1 := hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
  have hmm : y (m + 1) ≤ y (m + 2) :=
    hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
  have hsum_le : ∑ j ∈ range (m + 1), (y (j + 2) - y j) ≤
      ∑ _j ∈ range (m + 1), (2 / ((m + 1 : ℕ) : ℝ) * (y (m + 2) - y 0)) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hrhs : ((m + 1 : ℕ) : ℝ) * (2 / ((m + 1 : ℕ) : ℝ) * (y (m + 2) - y 0)) =
        2 * (y (m + 2) - y 0) := by field_simp [hm_ne]
    linarith
  obtain ⟨j, hj_mem, hj_le⟩ := exists_le_of_sum_le ⟨0, mem_range.mpr (by omega)⟩ hsum_le
  exact ⟨j, Nat.lt_succ_iff.mp (mem_range.mp hj_mem), hj_le⟩

private lemma norm_sum_range_sub_germ_le_harmonic {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hK : 0 ≤ K) (hθ : 0 ≤ θ) :
    ∀ m : ℕ, ∀ y : ℕ → ℝ, MonotoneOn y (Set.Iic (m + 1)) → (∀ i ≤ m + 1, y i ∈ Set.Icc a b) →
      ‖(∑ i ∈ range (m + 1), A (y i) (y (i + 1))) - A (y 0) (y (m + 1))‖ ≤
        K * (y (m + 1) - y 0) ^ θ * ∑ r ∈ Finset.Icc 1 m, (2 / (r : ℝ)) ^ θ
  | 0, _, _, _ => by simp
  | m + 1, y, hy, hmem => by
    obtain ⟨j, hj, hj_span⟩ := exists_interior_small_span_nat y hy
    let y' : ℕ → ℝ := fun i ↦ y (natSkip (j + 1) i)
    have hskip_le : ∀ i ≤ m + 1, natSkip (j + 1) i ≤ m + 2 := by
      intro i hi; simp only [natSkip]; split_ifs <;> omega
    have hy' : MonotoneOn y' (Set.Iic (m + 1)) := fun i hi k hk hik ↦
      hy (Set.mem_Iic.mpr (hskip_le i (Set.mem_Iic.mp hi)))
        (Set.mem_Iic.mpr (hskip_le k (Set.mem_Iic.mp hk))) (natSkip_mono (j + 1) hik)
    have hih := norm_sum_range_sub_germ_le_harmonic hA hK hθ m y' hy'
      (fun i hi ↦ hmem _ (hskip_le i hi))
    have hy'last : y' (m + 1) = y (m + 2) := by
      simp only [y', natSkip, show ¬ m + 1 < j + 1 by omega, ↓reduceIte]
    rw [show y' 0 = y 0 by simp [y', natSkip], hy'last] at hih
    have hle1 : j ≤ m + 2 := by omega
    have hle2 : j + 1 ≤ m + 2 := by omega
    have hstep : ‖(∑ i ∈ range (m + 2), A (y i) (y (i + 1))) -
        (∑ i ∈ range (m + 1), A (y' i) (y' (i + 1)))‖ ≤
        K * (y (m + 2) - y 0) ^ θ * (2 / ((m + 1 : ℕ) : ℝ)) ^ θ := by
      rw [sum_range_erase_interior A y hj, norm_neg]
      have hle3 : j + 2 ≤ m + 2 := by omega
      have hspan_nn : 0 ≤ y (j + 2) - y j :=
        sub_nonneg.mpr (hy (Set.mem_Iic.mpr hle1) (Set.mem_Iic.mpr hle3) (by omega))
      have htot_nn : 0 ≤ y (m + 2) - y 0 :=
        sub_nonneg.mpr (hy (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega))
      have hrpow := Real.rpow_le_rpow hspan_nn hj_span hθ
      rw [Real.mul_rpow (by positivity) htot_nn] at hrpow
      calc ‖sewingCoboundary A (y j) (y (j + 1)) (y (j + 2))‖
          ≤ K * (y (j + 2) - y j) ^ θ := hA (hmem j hle1).1
            (hy (Set.mem_Iic.mpr hle1) (Set.mem_Iic.mpr hle2) (by omega))
            (hy (Set.mem_Iic.mpr hle2) (Set.mem_Iic.mpr hle3) (by omega)) (hmem (j + 2) hle3).2
        _ ≤ K * ((2 / ((m + 1 : ℕ) : ℝ)) ^ θ * (y (m + 2) - y 0) ^ θ) :=
            mul_le_mul_of_nonneg_left hrpow hK
        _ = K * (y (m + 2) - y 0) ^ θ * (2 / ((m + 1 : ℕ) : ℝ)) ^ θ := by ring
    have hdecomp : (∑ i ∈ range (m + 2), A (y i) (y (i + 1))) - A (y 0) (y (m + 2)) =
        ((∑ i ∈ range (m + 1), A (y' i) (y' (i + 1))) - A (y 0) (y (m + 2))) +
        ((∑ i ∈ range (m + 2), A (y i) (y (i + 1))) -
          (∑ i ∈ range (m + 1), A (y' i) (y' (i + 1)))) := by abel
    calc ‖(∑ i ∈ range (m + 2), A (y i) (y (i + 1))) - A (y 0) (y (m + 2))‖
        ≤ ‖(∑ i ∈ range (m + 1), A (y' i) (y' (i + 1))) - A (y 0) (y (m + 2))‖ +
            ‖(∑ i ∈ range (m + 2), A (y i) (y (i + 1))) -
              (∑ i ∈ range (m + 1), A (y' i) (y' (i + 1)))‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ ≤ K * (y (m + 2) - y 0) ^ θ * (∑ r ∈ Finset.Icc 1 m, (2 / (r : ℝ)) ^ θ) +
          K * (y (m + 2) - y 0) ^ θ * (2 / ((m + 1 : ℕ) : ℝ)) ^ θ := add_le_add hih hstep
      _ = K * (y (m + 2) - y 0) ^ θ * ∑ r ∈ Finset.Icc 1 (m + 1), (2 / (r : ℝ)) ^ θ := by
            rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) (fun r ↦ (2 / (r : ℝ)) ^ θ)]; ring

private def listGermSum (A : ℝ → ℝ → E) : List ℝ → E
  | [] => 0
  | [_] => 0
  | x :: y :: rest => A x y + listGermSum A (y :: rest)

private lemma listGermSum_append_cons (A : ℝ → ℝ → E) (l₁ : List ℝ) (u : ℝ) (l₂ : List ℝ) :
    listGermSum A (l₁ ++ u :: l₂) = listGermSum A (l₁ ++ [u]) + listGermSum A (u :: l₂) := by
  induction l₁ with
  | nil => simp [listGermSum]
  | cons x rest ih =>
    cases rest with
    | nil => simp [listGermSum]
    | cons y tail => simp only [List.cons_append, listGermSum] at ih ⊢; rw [ih, add_assoc]

private lemma listGermSum_eq_sum_getD :
    ∀ (A : ℝ → ℝ → E) (l : List ℝ), 1 ≤ l.length →
      listGermSum A l = ∑ i ∈ range (l.length - 1), A (l.getD i 0) (l.getD (i + 1) 0)
  | _, [], h => by simp at h
  | _, [_], _ => by simp [listGermSum]
  | A, x :: y :: rest, _ => by
    have ih := listGermSum_eq_sum_getD A (y :: rest) (by simp)
    rw [show (x :: y :: rest).length - 1 = rest.length + 1 by simp, sum_range_succ']
    simp only [listGermSum, ih, List.length_cons, Nat.add_sub_cancel]
    have htail : ∑ k ∈ range rest.length,
        A ((x :: y :: rest).getD (k + 1) 0) ((x :: y :: rest).getD (k + 1 + 1) 0) =
        ∑ k ∈ range rest.length, A ((y :: rest).getD k 0) ((y :: rest).getD (k + 1) 0) :=
      sum_congr rfl fun _ _ ↦ rfl
    rw [htail, show A ((x :: y :: rest).getD 0 0) ((x :: y :: rest).getD 1 0) = A x y from rfl,
      add_comm]

private noncomputable def finsetGermSum (A : ℝ → ℝ → E) (Q : Finset ℝ) : E := listGermSum A Q.sort

private lemma sort_eq_of_nodup_pairwise (P : Finset ℝ) (l : List ℝ) (hnd : l.Nodup)
    (hpw : l.Pairwise (· ≤ ·)) (hmem : ∀ x, x ∈ l ↔ x ∈ P) : P.sort = l := by
  classical
  have htf : l.toFinset = P := by ext x; simp [hmem]
  rw [← htf]; exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpw

private lemma finsetGermSum_split_at (A : ℝ → ℝ → E) (Q : Finset ℝ) {u : ℝ} (hu : u ∈ Q) :
    finsetGermSum A Q =
      finsetGermSum A (Q.filter (· ≤ u)) + finsetGermSum A (Q.filter (u ≤ ·)) := by
  classical
  have hge : Q.filter (u ≤ ·) = insert u (Q.filter (u < ·)) := by
    ext x; simp only [mem_filter, mem_insert]
    exact ⟨fun ⟨hx, h⟩ ↦ (eq_or_lt_of_le h).imp Eq.symm (fun hlt ↦ ⟨hx, hlt⟩),
      fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hu, h1.ge⟩) (fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩)⟩
  have hsort_ge : (Q.filter (u ≤ ·)).sort = u :: (Q.filter (u < ·)).sort := by
    rw [hge, Finset.sort_insert (· ≤ ·) (fun _ hb ↦ (mem_filter.mp hb).2.le) (by simp)]
  have hsort_le : (Q.filter (· ≤ u)).sort = (Q.filter (· < u)).sort ++ [u] := by
    apply sort_eq_of_nodup_pairwise _ _
      (List.nodup_append.mpr ⟨Finset.sort_nodup _ _, List.nodup_singleton u, fun x hx y hy hxy ↦ by
        subst hxy; simp only [List.mem_singleton] at hy; subst hy
        exact (mem_filter.mp ((mem_sort _).mp hx)).2.false⟩)
      (List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ u,
        fun x hx y hy ↦ by
          simp only [List.mem_singleton] at hy; subst hy
          exact (mem_filter.mp ((mem_sort _).mp hx)).2.le⟩)
    intro x; simp only [List.mem_append, mem_sort, mem_filter, List.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩) (fun h1 ↦ ⟨h1 ▸ hu, h1.le⟩),
      fun ⟨hx, h⟩ ↦ h.lt_or_eq.imp_left (⟨hx, ·⟩)⟩
  have hsort_Q : Q.sort = (Q.filter (· < u)).sort ++ u :: (Q.filter (u < ·)).sort := by
    rw [← hsort_ge]
    apply sort_eq_of_nodup_pairwise _ _
      (List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun x hx y hy hxy ↦ by
        subst hxy; exact (not_lt_of_ge (mem_filter.mp ((mem_sort _).mp hy)).2)
          (mem_filter.mp ((mem_sort _).mp hx)).2⟩)
      (List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
        fun x hx y hy ↦ ((mem_filter.mp ((mem_sort _).mp hx)).2.trans_le
          (mem_filter.mp ((mem_sort _).mp hy)).2).le⟩)
    intro x; simp only [List.mem_append, mem_sort, mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (lt_or_ge x u).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
  simp only [finsetGermSum]; rw [hsort_Q, hsort_le, hsort_ge, listGermSum_append_cons]

private lemma finsetGermSum_eq_sum_range (A : ℝ → ℝ → E) {N : ℕ} {x : ℕ → ℝ}
    (hx : ∀ ⦃i j⦄, i ≤ j → j ≤ N → x i ≤ x j)
    (hstrict : ∀ ⦃i j⦄, i < j → j ≤ N → x i < x j) (Q : Finset ℝ)
    (hxQ : ∀ i ≤ N, x i ∈ Q) (hmin : ∀ w ∈ Q, x 0 ≤ w) (hmax : ∀ w ∈ Q, w ≤ x N) :
    finsetGermSum A Q =
      ∑ i ∈ range N, finsetGermSum A (Q.filter (fun w ↦ x i ≤ w ∧ w ≤ x (i + 1))) := by
  induction N generalizing Q with
  | zero =>
    have hQ : Q = {x 0} := by
      ext w; simp only [mem_singleton]
      exact ⟨fun hw ↦ le_antisymm (hmax w hw) (hmin w hw), fun hw ↦ hw ▸ hxQ 0 le_rfl⟩
    simp [hQ, finsetGermSum, listGermSum]
  | succ k ih =>
    have hleft := ih (fun i j hij hj ↦ hx hij (Nat.le_succ_of_le hj))
      (fun i j hij hj ↦ hstrict hij (Nat.le_succ_of_le hj)) (Q.filter (· ≤ x k))
      (fun i hi ↦ mem_filter.mpr ⟨hxQ i (Nat.le_succ_of_le hi), hx hi (Nat.le_succ k)⟩)
      (fun w hw ↦ hmin w (mem_filter.mp hw).1) (fun w hw ↦ (mem_filter.mp hw).2)
    have hfilter_eq : ∀ i < k,
        (Q.filter (· ≤ x k)).filter (fun w ↦ x i ≤ w ∧ w ≤ x (i + 1)) =
          Q.filter (fun w ↦ x i ≤ w ∧ w ≤ x (i + 1)) := fun i hi ↦ by
      ext w; simp only [mem_filter]
      exact ⟨fun ⟨⟨hw, _⟩, h1, h2⟩ ↦ ⟨hw, h1, h2⟩,
        fun ⟨hw, h1, h2⟩ ↦ ⟨⟨hw, h2.trans (hx (Nat.succ_le_of_lt hi) (Nat.le_succ k))⟩, h1, h2⟩⟩
    have hright_eq : Q.filter (x k ≤ ·) = Q.filter (fun w ↦ x k ≤ w ∧ w ≤ x (k + 1)) := by
      ext w; simp only [mem_filter]
      exact ⟨fun ⟨hw, h1⟩ ↦ ⟨hw, h1, hmax w hw⟩, fun ⟨hw, h1, _⟩ ↦ ⟨hw, h1⟩⟩
    rw [finsetGermSum_split_at A Q (hxQ k (Nat.le_succ k)), hleft, sum_range_succ, hright_eq]
    congr 1
    exact sum_congr rfl fun i hi ↦ congrArg (finsetGermSum A) (hfilter_eq i (mem_range.mp hi))

private lemma summable_two_div_rpow {θ : ℝ} (hθ : 1 < θ) :
    Summable (fun r : ℕ ↦ (2 / (r : ℝ)) ^ θ) := by
  have h_eq : (fun r : ℕ ↦ (2 / (r : ℝ)) ^ θ) = fun r : ℕ ↦ (2 : ℝ) ^ θ * ((r : ℝ) ^ θ)⁻¹ := by
    ext r; rw [div_eq_mul_inv, Real.mul_rpow two_pos.le (inv_nonneg.mpr (Nat.cast_nonneg r)),
      Real.inv_rpow (Nat.cast_nonneg r)]
  rw [h_eq]; exact (Real.summable_nat_rpow_inv.mpr hθ).mul_left ((2 : ℝ) ^ θ)

private lemma norm_finsetGermSum_sub_le {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hK : 0 ≤ K) (hθ : 1 < θ)
    {x z : ℝ} (hxz : x < z) (Q : Finset ℝ) (hxQ : x ∈ Q) (hzQ : z ∈ Q)
    (hmemQ : ∀ w ∈ Q, w ∈ Set.Icc x z) (hxz_ab : Set.Icc x z ⊆ Set.Icc a b) :
    ‖finsetGermSum A Q - A x z‖ ≤ K * (∑' r : ℕ, (2 / (r : ℝ)) ^ θ) * (z - x) ^ θ := by
  set l := Q.sort
  have hlen : 2 ≤ l.length := by
    classical
    have hsub : ({x, z} : Finset ℝ) ⊆ Q := fun w hw ↦ by
      simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    simpa [l, hxz.ne] using Finset.card_le_card hsub
  set m := l.length - 2
  have hm_len : l.length = m + 2 := by omega
  let y : ℕ → ℝ := fun i ↦ l.getD i 0
  have hy_get : ∀ (i : ℕ) (hi : i < l.length), y i = l[i]'hi := fun i hi ↦ by
    simp [y, List.getElem?_eq_getElem hi]
  have hy_mono : MonotoneOn y (Set.Iic (m + 1)) := fun i hi j hj hij ↦ by
    have hi_lt : i < l.length := by have := Set.mem_Iic.mp hi; omega
    have hj_lt : j < l.length := by have := Set.mem_Iic.mp hj; omega
    rw [hy_get i hi_lt, hy_get j hj_lt]
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort Q (· ≤ ·)) i j hi_lt hj_lt hlt
  have hy_mem : ∀ i ≤ m + 1, y i ∈ Set.Icc a b := fun i hi ↦ by
    have hi_lt : i < l.length := by omega
    rw [hy_get i hi_lt]
    exact hxz_ab (hmemQ _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi_lt)))
  have hy0 : y 0 = x := by
    have h0_lt : 0 < l.length := by omega
    rw [hy_get 0 h0_lt]
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hxQ)
    have hle2 : l[0]'h0_lt ≤ x := by
      rw [← hidx_eq]; rcases Nat.eq_zero_or_pos idx with rfl | hpos
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort Q (· ≤ ·)) 0 idx h0_lt hidx_lt hpos
    exact le_antisymm hle2 (hmemQ _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_lt))).1
  have hylast : y (m + 1) = z := by
    have hlast_lt : m + 1 < l.length := by omega
    rw [hy_get (m + 1) hlast_lt]
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hzQ)
    have hidx_le : idx ≤ m + 1 := by have : idx < l.length := hidx_lt; omega
    have hle2 : z ≤ l[m + 1]'hlast_lt := by
      rw [← hidx_eq]; rcases hidx_le.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp (Finset.pairwise_sort Q (· ≤ ·)) idx (m + 1)
          hidx_lt hlast_lt hlt
    exact le_antisymm (hmemQ _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast_lt))).2 hle2
  have hsum_eq : finsetGermSum A Q = ∑ i ∈ range (m + 1), A (y i) (y (i + 1)) := by
    rw [finsetGermSum, listGermSum_eq_sum_getD A l (by omega), show l.length - 1 = m + 1 by omega]
  have hcoarsen :=
    norm_sum_range_sub_germ_le_harmonic hA hK (zero_le_one.trans hθ.le) m y hy_mono hy_mem
  rw [← hsum_eq, hy0, hylast] at hcoarsen
  have htsum := (summable_two_div_rpow hθ).sum_le_tsum (Finset.Icc 1 m) (fun _ _ ↦ by positivity)
  calc ‖finsetGermSum A Q - A x z‖
      ≤ K * (z - x) ^ θ * ∑ r ∈ Finset.Icc 1 m, (2 / (r : ℝ)) ^ θ := hcoarsen
    _ ≤ K * (z - x) ^ θ * (∑' r : ℕ, (2 / (r : ℝ)) ^ θ) :=
        mul_le_mul_of_nonneg_left htsum (mul_nonneg hK (Real.rpow_nonneg (sub_pos.mpr hxz).le θ))
    _ = K * (∑' r : ℕ, (2 / (r : ℝ)) ^ θ) * (z - x) ^ θ := by ring

private lemma norm_sum_strictMono_sub_finsetGermSum_le {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hK : 0 ≤ K) (hθ : 1 < θ)
    {N : ℕ} {x : ℕ → ℝ} (hstrict : ∀ ⦃i j⦄, i < j → j ≤ N → x i < x j)
    (hx_ab : ∀ i ≤ N, x i ∈ Set.Icc a b) {δ : ℝ} (hmesh : ∀ i < N, x (i + 1) - x i ≤ δ)
    (Q : Finset ℝ) (hxQ : ∀ i ≤ N, x i ∈ Q) (hboundsQ : ∀ w ∈ Q, x 0 ≤ w ∧ w ≤ x N) :
    ‖finsetGermSum A Q - ∑ i ∈ range N, A (x i) (x (i + 1))‖ ≤
      K * (∑' r : ℕ, (2 / (r : ℝ)) ^ θ) * δ ^ (θ - 1) * (x N - x 0) := by
  set Cθ := ∑' r : ℕ, (2 / (r : ℝ)) ^ θ
  have hCθ_nn : 0 ≤ Cθ := tsum_nonneg (fun _ ↦ by positivity)
  have hx_mono : ∀ ⦃i j⦄, i ≤ j → j ≤ N → x i ≤ x j := fun i j hij hj ↦
    hij.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hstrict h hj).le)
  rw [finsetGermSum_eq_sum_range A hx_mono hstrict Q hxQ
    (fun w hw ↦ (hboundsQ w hw).1) (fun w hw ↦ (hboundsQ w hw).2), ← sum_sub_distrib]
  calc ‖∑ i ∈ range N, (finsetGermSum A (Q.filter (fun w ↦ x i ≤ w ∧ w ≤ x (i + 1))) -
          A (x i) (x (i + 1)))‖
      ≤ ∑ i ∈ range N, ‖finsetGermSum A (Q.filter (fun w ↦ x i ≤ w ∧ w ≤ x (i + 1))) -
          A (x i) (x (i + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range N, K * Cθ * (x (i + 1) - x i) ^ θ := sum_le_sum fun i hi ↦ by
        have hi_lt : i < N := mem_range.mp hi
        have hxi_lt : x i < x (i + 1) := hstrict (Nat.lt_succ_self i) (by omega)
        exact norm_finsetGermSum_sub_le hA hK hθ hxi_lt _
          (mem_filter.mpr ⟨hxQ i (by omega), le_rfl, hxi_lt.le⟩)
          (mem_filter.mpr ⟨hxQ (i + 1) (by omega), hxi_lt.le, le_rfl⟩)
          (fun _ hw ↦ (mem_filter.mp hw).2)
          (Set.Icc_subset_Icc (hx_ab i (by omega)).1 (hx_ab (i + 1) (by omega)).2)
    _ ≤ ∑ i ∈ range N, K * Cθ * δ ^ (θ - 1) * (x (i + 1) - x i) := sum_le_sum fun i hi ↦ by
        have hi_lt : i < N := mem_range.mp hi
        have hstep_pos : 0 < x (i + 1) - x i :=
          sub_pos.mpr (hstrict (Nat.lt_succ_self i) (by omega))
        have hrpow_split : (x (i + 1) - x i) ^ θ =
            (x (i + 1) - x i) ^ (θ - 1) * (x (i + 1) - x i) := by
          rw [← Real.rpow_add_one hstep_pos.ne']; congr 1; ring
        rw [hrpow_split, mul_assoc (K * Cθ)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hstep_pos.le (hmesh i hi_lt) (by linarith)) hstep_pos.le)
          (mul_nonneg hK hCθ_nn)
    _ = K * Cθ * δ ^ (θ - 1) * (x N - x 0) := by rw [← mul_sum, sum_range_sub (fun i ↦ x i) N]

section CompleteAdditivity
variable [CompleteSpace E]

/-- **Chasles additivity of Gubinelli's sewing map (without continuity of $A$)**: for $\theta > 1$,
$\mathcal{I}(A)(s, t) = \mathcal{I}(A)(s, u) + \mathcal{I}(A)(u, t)$ across
$a \le s \le u \le t \le b$. -/
public theorem sewingMap_add_adjacent {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ)
    {s u t : ℝ} (hs : a ≤ s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t ≤ b) :
    sewingMap A s t = sewingMap A s u + sewingMap A u t := by
  rcases hsu.eq_or_lt with rfl | hsu_lt
  · rw [sewingMap_self hA hθ hs (hut.trans ht), zero_add]
  rcases hut.eq_or_lt with rfl | hut_lt
  · rw [sewingMap_self hA hθ (hs.trans hsu_lt.le) ht, add_zero]
  have hst_lt : s < t := hsu_lt.trans hut_lt
  have hK : 0 ≤ K := hA.nonneg_const_of_lt hs hst_lt ht
  set Cθ := ∑' r : ℕ, (2 / (r : ℝ)) ^ θ
  have h_diff_bound : ∀ n : ℕ,
      ‖dyadicSewingSum A n s t - (dyadicSewingSum A n s u + dyadicSewingSum A n u t)‖ ≤
        2 * K * Cθ * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := fun n ↦ by
    classical
    let x1 : ℕ → ℝ := dyadicNode s t n
    let x2 : ℕ → ℝ := fun i ↦
      if i ≤ 2 ^ n then dyadicNode s u n i else dyadicNode u t n (i - 2 ^ n)
    set Q := ((range (2 ^ n + 1)).image x1) ∪ ((range (2 * 2 ^ n + 1)).image x2)
    have hx1_strict : ∀ ⦃i j⦄, i < j → j ≤ 2 ^ n → x1 i < x1 j :=
      fun _ _ hij _ ↦ dyadicNode_strictMono hst_lt n hij
    have hx2_strict : ∀ ⦃i j⦄, i < j → j ≤ 2 * 2 ^ n → x2 i < x2 j := by
      intro i j hij _; simp only [x2]; split_ifs with hi hjl
      · exact dyadicNode_strictMono hsu_lt n hij
      · exact lt_of_le_of_lt
          (by simpa only [dyadicNode_two_pow] using dyadicNode_mono hsu_lt.le n hi)
          (by simpa only [dyadicNode_zero_right] using
            dyadicNode_strictMono hut_lt n (show 0 < j - 2 ^ n by omega))
      · omega
      · exact dyadicNode_strictMono hut_lt n (by omega)
    have hx2_end : x2 (2 * 2 ^ n) = t := by
      have hpos : 0 < 2 ^ n := pow_pos (by decide) n
      simp [x2, show ¬ 2 * 2 ^ n ≤ 2 ^ n by omega, show 2 * 2 ^ n - 2 ^ n = 2 ^ n by omega]
    have hx2_sum : ∑ i ∈ range (2 * 2 ^ n), A (x2 i) (x2 (i + 1)) =
        dyadicSewingSum A n s u + dyadicSewingSum A n u t := by
      rw [show 2 * 2 ^ n = 2 ^ n + 2 ^ n by ring, sum_range_add, dyadicSewingSum_def,
        dyadicSewingSum_def]
      congr 1
      · exact sum_congr rfl fun k hk ↦ by
          have hk_lt := mem_range.mp hk
          simp only [x2, hk_lt.le, Nat.succ_le_of_lt hk_lt, ↓reduceIte]
      · refine sum_congr rfl fun k _ ↦ ?_
        have h_k : x2 (2 ^ n + k) = dyadicNode u t n k := (Nat.eq_zero_or_pos k).elim
          (fun h0 ↦ by simp [x2, h0]) (fun _ ↦ by simp [x2, show ¬ 2 ^ n + k ≤ 2 ^ n by omega])
        have h_k1 : x2 (2 ^ n + k + 1) = dyadicNode u t n (k + 1) := by
          simp [x2, show ¬ 2 ^ n + k + 1 ≤ 2 ^ n by omega,
            show 2 ^ n + k + 1 - 2 ^ n = k + 1 by omega]
        rw [h_k, h_k1]
    have hQ_bounds : ∀ w ∈ Q, s ≤ w ∧ w ≤ t := fun w hw ↦ by
      rcases mem_union.mp hw with hw1 | hw2
      · rcases mem_image.mp hw1 with ⟨k, hk, rfl⟩
        exact dyadicNode_mem_Icc le_rfl hst_lt.le le_rfl (Nat.lt_succ_iff.mp (mem_range.mp hk))
      · rcases mem_image.mp hw2 with ⟨k, hk, rfl⟩
        have hk_le : k ≤ 2 * 2 ^ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        simp only [x2]; split_ifs with hkn
        · exact dyadicNode_mem_Icc le_rfl hsu_lt.le hut_lt.le hkn
        · exact dyadicNode_mem_Icc hsu_lt.le hut_lt.le le_rfl (by omega)
    set δ := (t - s) / (2 : ℝ) ^ n
    have h1 := norm_sum_strictMono_sub_finsetGermSum_le (δ := δ) hA hK hθ hx1_strict
      (fun i hi ↦ dyadicNode_mem_Icc hs hst_lt.le ht hi)
      (fun i _ ↦ (dyadicNode_succ_sub s t n i).le) Q
      (fun i hi ↦ mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩))
      (fun w hw ↦ by
        simpa only [dyadicNode_zero_right, dyadicNode_two_pow, x1] using hQ_bounds w hw)
    have h2 := norm_sum_strictMono_sub_finsetGermSum_le (δ := δ) hA hK hθ hx2_strict
      (fun i hi ↦ Set.Icc_subset_Icc hs ht
        (hQ_bounds (x2 i) (mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩))))
      (fun i _ ↦ by
        by_cases hik : i < 2 ^ n
        · simp only [x2, hik.le, Nat.succ_le_of_lt hik, ↓reduceIte, dyadicNode_succ_sub]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        · have h_k : x2 i = dyadicNode u t n (i - 2 ^ n) := ((not_lt.mp hik).eq_or_lt).elim
            (fun h_eq ↦ by simp [x2, ← h_eq]) (fun h_gt ↦ by simp [x2, not_le.mpr h_gt])
          have h_k1 : x2 (i + 1) = dyadicNode u t n (i - 2 ^ n + 1) := by
            simp [x2, show ¬ i + 1 ≤ 2 ^ n by omega, show i + 1 - 2 ^ n = i - 2 ^ n + 1 by omega]
          rw [h_k, h_k1, dyadicNode_succ_sub]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity))
      Q (fun i hi ↦ mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩))
      (fun w hw ↦ by simpa only [show x2 0 = s by simp [x2], hx2_end] using hQ_bounds w hw)
    dsimp only [x1] at h1
    rw [← dyadicSewingSum_def, dyadicNode_zero_right, dyadicNode_two_pow] at h1
    rw [hx2_sum, show x2 0 = s by simp [x2], hx2_end] at h2
    have hdelta_pow : δ ^ (θ - 1) * (t - s) = (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by
      have hts_pos : 0 < t - s := sub_pos.mpr hst_lt
      simp only [δ]
      rw [Real.div_rpow hts_pos.le (by positivity), div_mul_eq_mul_div,
        ← Real.rpow_add_one hts_pos.ne', show θ - 1 + 1 = θ by ring,
        ← Real.rpow_natCast 2 n, ← Real.rpow_natCast ((2 : ℝ) ^ (1 - θ)) n,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
        div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
      congr 2; ring
    have hdecomp : dyadicSewingSum A n s t - (dyadicSewingSum A n s u + dyadicSewingSum A n u t) =
        (finsetGermSum A Q - (dyadicSewingSum A n s u + dyadicSewingSum A n u t)) -
        (finsetGermSum A Q - dyadicSewingSum A n s t) := by abel
    calc ‖dyadicSewingSum A n s t - (dyadicSewingSum A n s u + dyadicSewingSum A n u t)‖
        ≤ ‖finsetGermSum A Q - (dyadicSewingSum A n s u + dyadicSewingSum A n u t)‖ +
            ‖finsetGermSum A Q - dyadicSewingSum A n s t‖ := by rw [hdecomp]; exact norm_sub_le _ _
      _ ≤ K * Cθ * δ ^ (θ - 1) * (t - s) + K * Cθ * δ ^ (θ - 1) * (t - s) := add_le_add h2 h1
      _ = 2 * K * Cθ * (δ ^ (θ - 1) * (t - s)) := by ring
      _ = 2 * K * Cθ * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by rw [hdelta_pow]; ring
  have hr_lt : (2 : ℝ) ^ (1 - θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have htend_zero : Tendsto (fun n ↦ 2 * K * Cθ * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt).const_mul
        (2 * K * Cθ * (t - s) ^ θ)
  have htend_diff_norm := squeeze_zero (fun _ ↦ norm_nonneg _) h_diff_bound htend_zero
  have htend_sub := (tendsto_dyadicSewingSum hA hθ hs hst_lt.le ht).sub
    ((tendsto_dyadicSewingSum hA hθ hs hsu_lt.le (hut_lt.le.trans ht)).add
      (tendsto_dyadicSewingSum hA hθ (hs.trans hsu_lt.le) hut_lt.le ht))
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique htend_sub.norm htend_diff_norm))

/-- **Unconditional Chasles additivity of `sewingMap` on $[a, b]$**: without any continuity
hypothesis on $A$, `sewingMap A` satisfies `IsAdditiveOn (sewingMap A) (Set.Icc a b)`. -/
public theorem isAdditiveOn_sewingMap {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ) : IsAdditiveOn (sewingMap A) (Set.Icc a b) :=
  fun _ _ _ hs _ ht hsu hut ↦ sewingMap_add_adjacent hA hθ hs.1 hsu hut ht.2

end CompleteAdditivity

/-! ### Uniqueness and $\alpha$-Hölder inheritance -/

private lemma dyadic_rpow_sum_identity (C d θ : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * (C * (d / (2 : ℝ) ^ n) ^ θ) = C * d ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.div_rpow hd (by positivity), div_eq_mul_inv]
  have h1 : (((2 : ℝ) ^ n) ^ θ)⁻¹ = (2 : ℝ) ^ (-(n : ℝ) * θ) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul two_pos.le, ← Real.rpow_neg two_pos.le]
    congr 1; ring
  have h2 : ((2 : ℝ) ^ (1 - θ)) ^ n = (2 : ℝ) ^ ((1 - θ) * (n : ℝ)) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - θ)) n, ← Real.rpow_mul two_pos.le]
  have h3 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * θ) = (2 : ℝ) ^ ((1 - θ) * (n : ℝ)) := by
    rw [← Real.rpow_natCast 2 n, ← Real.rpow_add two_pos]; congr 1; ring
  rw [h1, h2]
  calc (2 : ℝ) ^ n * (C * (d ^ θ * (2 : ℝ) ^ (-(n : ℝ) * θ)))
      = C * d ^ θ * ((2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ) * θ)) := by ring
    _ = C * d ^ θ * (2 : ℝ) ^ ((1 - θ) * (n : ℝ)) := by rw [h3]

/-- Any additive map $\Xi$ on $[a, b]$ satisfying a superlinear bound
$\|\Xi(s, t)\|_E \le C (t - s)^\theta$ ($\theta > 1$) vanishes on all ordered pairs in $[a, b]$. -/
public theorem eq_zero_of_isAdditiveOn_of_norm_le {Ξ : ℝ → ℝ → E} {a b C θ : ℝ}
    (hΞ_add : IsAdditiveOn Ξ (Set.Icc a b)) (hθ : 1 < θ)
    (hΞ_bound : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖Ξ s t‖ ≤ C * (t - s) ^ θ)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : Ξ s t = 0 := by
  rcases hst.eq_or_lt with rfl | hst_lt
  · exact hΞ_add.diag_eq_zero ⟨hs, ht⟩
  have hdyad_eq : ∀ n : ℕ, dyadicSewingSum Ξ n s t = Ξ s t := fun n ↦ by
    induction n generalizing s t with
    | zero => exact dyadicSewingSum_zero Ξ s t
    | succ _ ih =>
      have hm1 : s ≤ (s + t) / 2 := by linarith
      have hm2 : (s + t) / 2 ≤ t := by linarith
      rw [dyadicSewingSum_succ_eq_add_midpoint, ih hs hm1 (hm2.trans ht) (by linarith),
        ih (hs.trans hm1) hm2 ht (by linarith)]
      exact (hΞ_add ⟨hs, hst.trans ht⟩ ⟨hs.trans hm1, hm2.trans ht⟩ ⟨hs.trans hst, ht⟩ hm1 hm2).symm
  have hnorm_le : ∀ n : ℕ, ‖Ξ s t‖ ≤ C * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := fun n ↦ by
    rw [← hdyad_eq n, dyadicSewingSum_def]
    calc ‖∑ k ∈ range (2 ^ n), Ξ (dyadicNode s t n k) (dyadicNode s t n (k + 1))‖
        ≤ ∑ k ∈ range (2 ^ n), ‖Ξ (dyadicNode s t n k) (dyadicNode s t n (k + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ range (2 ^ n), C * ((t - s) / (2 : ℝ) ^ n) ^ θ := sum_le_sum fun k hk ↦ by
          have hk_lt : k < 2 ^ n := mem_range.mp hk
          simpa only [dyadicNode_succ_sub] using hΞ_bound
            (dyadicNode_mem_Icc hs hst ht hk_lt.le).1 (dyadicNode_mono hst n (Nat.le_succ k))
            (dyadicNode_mem_Icc hs hst ht (Nat.succ_le_of_lt hk_lt)).2
      _ = C * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n := by
          rw [sum_const, card_range, nsmul_eq_mul]
          exact dyadic_rpow_sum_identity C (t - s) θ (sub_pos.mpr hst_lt).le n
  have hr_lt : (2 : ℝ) ^ (1 - θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have htend : Tendsto (fun n ↦ C * (t - s) ^ θ * ((2 : ℝ) ^ (1 - θ)) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt).const_mul (C * (t - s) ^ θ)
  exact norm_le_zero_iff.mp (ge_of_tendsto' htend hnorm_le)

section CompleteUniqueness
variable [CompleteSpace E]

/-- **Uniqueness in Gubinelli's sewing lemma**: any additive map $\mathcal{J}$ on $[a, b]$
approximating $A$ at superlinear order $\theta' > 1$ coincides with `sewingMap A`. -/
public theorem eq_sewingMap_of_isAdditiveOn_of_sub_bound {A J : ℝ → ℝ → E} {a b K θ C' θ' : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ)
    (hJ_add : IsAdditiveOn J (Set.Icc a b)) (hθ' : 1 < θ')
    (hJ_bound : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖J s t - A s t‖ ≤ C' * (t - s) ^ θ')
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) : J s t = sewingMap A s t := by
  rcases (hs.trans (hst.trans ht)).eq_or_lt with hab_eq | hab_lt
  · obtain rfl : s = t := by linarith
    rw [hJ_add.diag_eq_zero ⟨hs, ht⟩, sewingMap_self hA hθ hs ht]
  · set θm := min θ θ'
    have hθm : 1 < θm := lt_min hθ hθ'
    have hK_nn : 0 ≤ K := hA.nonneg_const_of_lt le_rfl hab_lt le_rfl
    have hC'_nn : 0 ≤ C' := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hJ_bound le_rfl hab_lt.le le_rfl))
      (Real.rpow_pos_of_pos (sub_pos.mpr hab_lt) θ')
    set C1 := K / (1 - (2 : ℝ) ^ (1 - θ))
    have hC1_nn : 0 ≤ C1 := div_nonneg hK_nn
      (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).le
    set L := b - a
    let Ξ : ℝ → ℝ → E := fun x y ↦ J x y - sewingMap A x y
    have hΞ_add : IsAdditiveOn Ξ (Set.Icc a b) := fun x u y hx hu hy hxu huy ↦ by
      simp only [Ξ, hJ_add hx hu hy hxu huy, isAdditiveOn_sewingMap hA hθ hx hu hy hxu huy]; abel
    have h_scale : ∀ {x y γ : ℝ}, a ≤ x → x ≤ y → y ≤ b → θm ≤ γ →
        (y - x) ^ γ ≤ L ^ (γ - θm) * (y - x) ^ θm := fun {x y γ} hx hxy hy hγ ↦
      hxy.eq_or_lt.elim
        (fun h ↦ by subst h; simp [Real.zero_rpow (by linarith : γ ≠ 0),
          Real.zero_rpow (by linarith : θm ≠ 0)])
        fun hxy_lt ↦ by
          have hyx_pos : 0 < y - x := sub_pos.mpr hxy_lt
          calc (y - x) ^ γ = (y - x) ^ (γ - θm) * (y - x) ^ θm := by
                rw [← Real.rpow_add hyx_pos]; congr 1; ring
            _ ≤ L ^ (γ - θm) * (y - x) ^ θm := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hyx_pos.le (by simp only [L]; linarith) (sub_nonneg.mpr hγ))
                (Real.rpow_nonneg hyx_pos.le θm)
    have hΞ_bound : ∀ ⦃x y : ℝ⦄, a ≤ x → x ≤ y → y ≤ b →
        ‖Ξ x y‖ ≤ (C' * L ^ (θ' - θm) + C1 * L ^ (θ - θm)) * (y - x) ^ θm := fun x y hx hxy hy ↦ by
      have hdecomp : Ξ x y = (J x y - A x y) - (sewingMap A x y - A x y) := by simp only [Ξ]; abel
      calc ‖Ξ x y‖
          ≤ ‖J x y - A x y‖ + ‖sewingMap A x y - A x y‖ := by rw [hdecomp]; exact norm_sub_le _ _
        _ ≤ C' * (y - x) ^ θ' + C1 * (y - x) ^ θ :=
            add_le_add (hJ_bound hx hxy hy) (norm_sewingMap_sub_le hA hθ hx hxy hy)
        _ ≤ C' * (L ^ (θ' - θm) * (y - x) ^ θm) + C1 * (L ^ (θ - θm) * (y - x) ^ θm) :=
            add_le_add (mul_le_mul_of_nonneg_left (h_scale hx hxy hy (min_le_right θ θ')) hC'_nn)
              (mul_le_mul_of_nonneg_left (h_scale hx hxy hy (min_le_left θ θ')) hC1_nn)
        _ = (C' * L ^ (θ' - θm) + C1 * L ^ (θ - θm)) * (y - x) ^ θm := by ring
    exact sub_eq_zero.mp (eq_zero_of_isAdditiveOn_of_norm_le hΞ_add hθm hΞ_bound hs hst ht)

/-- **Existence and uniqueness of Gubinelli's sewing map** (normalized by $J(s, t) = 0$ outside
ordered pairs in $[a, b]$). -/
public theorem existsUnique_isAdditiveOn_and_sub_bound {A : ℝ → ℝ → E} {a b K θ : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ) :
    ∃! J : ℝ → ℝ → E,
      (∀ s t, ¬ (a ≤ s ∧ s ≤ t ∧ t ≤ b) → J s t = 0) ∧
      IsAdditiveOn J (Set.Icc a b) ∧
      ∃ C ≥ 0, ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖J s t - A s t‖ ≤ C * (t - s) ^ θ := by
  classical
  let J0 : ℝ → ℝ → E := fun s t ↦ if a ≤ s ∧ s ≤ t ∧ t ≤ b then sewingMap A s t else 0
  have hJ0_on : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → J0 s t = sewingMap A s t :=
    fun s t hs hst ht ↦ ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hs, hst, ht⟩).elim
  refine ⟨J0, ⟨fun s t hnot ↦ ite_eq_right_iff.mpr fun hp ↦ (hnot hp).elim, ?_, ?_⟩, ?_⟩
  · intro s u t hs _ ht hsu hut
    rw [hJ0_on hs.1 (hsu.trans hut) ht.2, hJ0_on hs.1 hsu (hut.trans ht.2),
      hJ0_on (hs.1.trans hsu) hut ht.2]
    exact sewingMap_add_adjacent hA hθ hs.1 hsu hut ht.2
  · refine ⟨max (K / (1 - (2 : ℝ) ^ (1 - θ))) 0, le_max_right _ _, fun s t hs hst ht ↦ ?_⟩
    rw [hJ0_on hs hst ht]
    exact (norm_sewingMap_sub_le hA hθ hs hst ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (sub_nonneg.mpr hst) θ))
  · rintro J ⟨hJ_out, hJ_add, C, _, hJ_bound⟩
    ext s t; by_cases h : a ≤ s ∧ s ≤ t ∧ t ≤ b
    · rw [hJ0_on h.1 h.2.1 h.2.2]
      exact eq_sewingMap_of_isAdditiveOn_of_sub_bound hA hθ hJ_add hθ hJ_bound h.1 h.2.1 h.2.2
    · rw [hJ_out s t h]; exact (ite_eq_right_iff.mpr fun hp ↦ (h hp).elim).symm

/-- **$\alpha$-Hölder inheritance**: if $\|A(s, t)\|_E \le C_0 (t - s)^\alpha$ on $[a, b]$, then
$\|\mathcal{I}(A)(s, t)\| \le C_0 (t - s)^\alpha + \frac{K}{1 - 2^{1 - \theta}} (t - s)^\theta$. -/
public theorem norm_sewingMap_le_of_holder {A : ℝ → ℝ → E} {a b K θ C₀ α : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ)
    (hA_holder : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖A s t‖ ≤ C₀ * (t - s) ^ α)
    {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    ‖sewingMap A s t‖ ≤ C₀ * (t - s) ^ α + K / (1 - (2 : ℝ) ^ (1 - θ)) * (t - s) ^ θ := by
  have hdecomp : sewingMap A s t = A s t + (sewingMap A s t - A s t) := by abel
  calc ‖sewingMap A s t‖
      = ‖A s t + (sewingMap A s t - A s t)‖ := congrArg norm hdecomp
    _ ≤ ‖A s t‖ + ‖sewingMap A s t - A s t‖ := norm_add_le (A s t) (sewingMap A s t - A s t)
    _ ≤ C₀ * (t - s) ^ α + K / (1 - (2 : ℝ) ^ (1 - θ)) * (t - s) ^ θ :=
        add_le_add (hA_holder hs hst ht) (norm_sewingMap_sub_le hA hθ hs hst ht)

/-- **Continuity of the sewn primitive $t \mapsto \mathcal{I}(A)(a, t)$ on $[a, b]$** under a
two-point $\alpha$-Hölder bound ($\alpha > 0$) on $A$. -/
public theorem continuousOn_sewingMap_right {A : ℝ → ℝ → E} {a b K θ C₀ α : ℝ}
    (hA : HasSewingBoundOn A a b K θ) (hθ : 1 < θ) (hα : 0 < α)
    (hA_holder : ∀ ⦃s t : ℝ⦄, a ≤ s → s ≤ t → t ≤ b → ‖A s t‖ ≤ C₀ * (t - s) ^ α) :
    ContinuousOn (fun t ↦ sewingMap A a t) (Set.Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Set.Icc_eq_empty_of_lt hba]; exact continuousOn_empty _
  rcases hab.eq_or_lt with rfl | hab_lt
  · rw [Set.Icc_self]; exact continuousOn_singleton _ _
  have hC₀_nn : 0 ≤ C₀ := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hA_holder le_rfl hab_lt.le le_rfl))
    (Real.rpow_pos_of_pos (sub_pos.mpr hab_lt) α)
  set C1 := K / (1 - (2 : ℝ) ^ (1 - θ))
  have hC1_nn : 0 ≤ C1 := div_nonneg (hA.nonneg_const_of_lt le_rfl hab_lt le_rfl)
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).le
  have hinc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      dist (sewingMap A a y) (sewingMap A a x) ≤ C₀ * |y - x| ^ α + C1 * |y - x| ^ θ := by
    intro x hx y hy; wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, abs_sub_comm]; exact this y hy x hx (le_of_not_ge hxy)
    rw [dist_eq_norm, sub_eq_of_eq_add' (sewingMap_add_adjacent hA hθ le_rfl hx.1 hxy hy.2),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact norm_sewingMap_le_of_holder hA hθ hA_holder hx.1 hxy hy.2
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  have hcont : Continuous (fun δ : ℝ ↦ C₀ * |δ| ^ α + C1 * |δ| ^ θ) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr hα.le)).const_mul C₀).add
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr (zero_le_one.trans hθ.le))).const_mul C1)
  have htend : Tendsto (fun δ : ℝ ↦ C₀ * |δ| ^ α + C1 * |δ| ^ θ) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne', Real.zero_rpow (zero_lt_one.trans hθ).ne'] using hcont.tendsto 0
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp htend ε hε
  refine ⟨δ, hδ_pos, fun y hy hxy ↦ lt_of_le_of_lt (hinc x hx y hy) ?_⟩
  have hd := hδ (by simpa [Real.dist_eq] using hxy)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd

end CompleteUniqueness

end SewingAdditivity

/-! ### Borderline $\theta = 1$ divergence counterexample -/

section CriticalLogGerm

/-- The critical $\theta = 1$ germ
$A_1(s, t) = -(t - s)\frac{\log(t - s)}{\log 2}$ ($s < t$), extended by $0$ for $s \ge t$. -/
@[expose]
public noncomputable def criticalLogGerm (s t : ℝ) : ℝ :=
  if s < t then -(t - s) * (Real.log (t - s) / Real.log 2) else 0

/-- Definitional unfolding of `criticalLogGerm`. -/
public lemma criticalLogGerm_def (s t : ℝ) :
    criticalLogGerm s t = if s < t then -(t - s) * (Real.log (t - s) / Real.log 2) else 0 := rfl

/-- `criticalLogGerm` vanishes whenever $t \le s$. -/
@[simp, grind =]
public theorem criticalLogGerm_of_le {s t : ℝ} (hst : t ≤ s) : criticalLogGerm s t = 0 :=
  ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hst hlt).elim

/-- `criticalLogGerm` vanishes on the diagonal. -/
@[grind =]
public theorem criticalLogGerm_self (s : ℝ) : criticalLogGerm s s = 0 :=
  criticalLogGerm_of_le le_rfl

/-- `criticalLogGerm` is continuous on $\mathbb{R} \times \mathbb{R}$. -/
public theorem continuous_criticalLogGerm :
    Continuous (fun p : ℝ × ℝ ↦ criticalLogGerm p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ criticalLogGerm p.1 p.2) =
      fun p : ℝ × ℝ ↦ -(max (p.2 - p.1) 0 * Real.log (max (p.2 - p.1) 0)) / Real.log 2 := by
    ext ⟨s, t⟩; rw [criticalLogGerm_def]; split_ifs with hst
    · rw [max_eq_left (sub_pos.mpr hst).le]; ring
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hst))]; simp
  rw [heq]
  exact (((continuous_snd.sub continuous_fst).max continuous_const).mul_log.neg).div_const
    (Real.log 2)

/-- **Borderline $\theta = 1$ coboundary estimate**: $|(\delta_2 A_1)(s, u, t)| \le t - s$ on all
ordered triples $s \le u \le t$. -/
public theorem norm_sewingCoboundary_criticalLogGerm_le {s u t : ℝ} (hsu : s ≤ u) (hut : u ≤ t) :
    ‖sewingCoboundary criticalLogGerm s u t‖ ≤ t - s := by
  rw [Real.norm_eq_abs, sewingCoboundary_apply]
  rcases hsu.eq_or_lt with rfl | hsu_lt
  · simp [sub_nonneg.mpr hut]
  rcases hut.eq_or_lt with rfl | hut_lt
  · simp [sub_nonneg.mpr hsu_lt.le]
  have hst_lt : s < t := hsu_lt.trans hut_lt
  set x := u - s; set y := t - u
  have hx : 0 < x := sub_pos.mpr hsu_lt
  have hy : 0 < y := sub_pos.mpr hut_lt
  have hxy : 0 < x + y := add_pos hx hy
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  simp only [criticalLogGerm_def, hst_lt, hsu_lt, hut_lt, ↓reduceIte]
  rw [show t - s = x + y by simp [x, y]]
  set num := (x + y) * Real.log (x + y) - x * Real.log x - y * Real.log y
  have hval : -(x + y) * (Real.log (x + y) / Real.log 2) -
      (-x * (Real.log x / Real.log 2)) - (-y * (Real.log y / Real.log 2)) =
      -(num / Real.log 2) := by simp only [num]; ring
  rw [hval, abs_neg, abs_of_nonneg]
  · rw [div_le_iff₀ hlog2]
    have hx1 : x * Real.log ((x + y) / (2 * x)) ≤ (y - x) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hxy (mul_pos two_pos hx))) hx.le
      have hrhs : x * ((x + y) / (2 * x) - 1) = (y - x) / 2 := by field_simp [hx.ne']; ring
      linarith
    have hy2 : y * Real.log ((x + y) / (2 * y)) ≤ (x - y) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hxy (mul_pos two_pos hy))) hy.le
      have hrhs : y * ((x + y) / (2 * y) - 1) = (x - y) / 2 := by field_simp [hy.ne']; ring
      linarith
    rw [Real.log_div hxy.ne' (by positivity), Real.log_mul two_ne_zero hx.ne'] at hx1
    rw [Real.log_div hxy.ne' (by positivity), Real.log_mul two_ne_zero hy.ne'] at hy2
    simp only [num]; linarith
  · apply div_nonneg _ hlog2.le
    have hx_le : x * Real.log x ≤ x * Real.log (x + y) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) hx.le
    have hy_le : y * Real.log y ≤ y * Real.log (x + y) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hy (by linarith)) hy.le
    simp only [num]; linarith

/-- `criticalLogGerm` satisfies `HasSewingBoundOn criticalLogGerm 0 1 1 1`. -/
public theorem hasSewingBoundOn_criticalLogGerm : HasSewingBoundOn criticalLogGerm 0 1 1 1 := by
  intro s u t _ hsu hut _; rw [one_mul, Real.rpow_one]
  exact norm_sewingCoboundary_criticalLogGerm_le hsu hut

/-- Exact linear divergence of dyadic sewing sums of `criticalLogGerm` on $[0, 1]$:
$S_n(A_1; 0, 1) = n$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
public theorem dyadicSewingSum_criticalLogGerm_zero_one (n : ℕ) :
    dyadicSewingSum criticalLogGerm n 0 1 = (n : ℝ) := by
  rw [dyadicSewingSum_def]
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hterm : ∀ k ∈ range (2 ^ n),
      criticalLogGerm (dyadicNode 0 1 n k) (dyadicNode 0 1 n (k + 1)) = (n : ℝ) / (2 : ℝ) ^ n := by
    intro k _
    have hlt := dyadicNode_strictMono zero_lt_one n (Nat.lt_succ_self k)
    have hdiff : dyadicNode 0 1 n (k + 1) - dyadicNode 0 1 n k = ((2 : ℝ) ^ n)⁻¹ := by
      simpa [one_div] using dyadicNode_succ_sub 0 1 n k
    have hite : criticalLogGerm (dyadicNode 0 1 n k) (dyadicNode 0 1 n (k + 1)) =
        -(dyadicNode 0 1 n (k + 1) - dyadicNode 0 1 n k) *
          (Real.log (dyadicNode 0 1 n (k + 1) - dyadicNode 0 1 n k) / Real.log 2) :=
      ite_eq_left_iff.mpr fun hn ↦ (hn hlt).elim
    rw [hite, hdiff, Real.log_inv, Real.log_pow]
    field_simp [hlog2_ne, pow_ne_zero n two_ne_zero]
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (pow_ne_zero n two_ne_zero)]

/-- The dyadic sewing sums of `criticalLogGerm` on $[0, 1]$ diverge to $+\infty$. -/
public theorem tendsto_dyadicSewingSum_criticalLogGerm_atTop :
    Tendsto (fun n ↦ dyadicSewingSum criticalLogGerm n 0 1) atTop atTop := by
  simpa only [dyadicSewingSum_criticalLogGerm_zero_one] using tendsto_natCast_atTop_atTop

end CriticalLogGerm

end ProbabilityTheory
