module

public import PaperLib.NumberTheory.Analytic.LargeSieve.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Discrete Riesz Rising-Sun Maximal Inequality and Periodic Cubic-Kernel Bounds

This module proves the weighted discrete Riesz rising-sun strong $(2, 2)$ maximal inequality,
the periodic cubic-kernel quadratic form bound on $\mathbb{R} / \mathbb{Z}$, and the
midpoint/grid moment estimates for the periodic cosecant kernel used in the Montgomery–Vaughan
weighted Farey Hilbert inequality. All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.weightedRightMax`: weighted discrete right-maximal
  function.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.sum_weightedRightMax_sq_le`: strong $(2, 2)$
  maximal bound with sharp constant $4$.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.periodicDistPlus`,
  `PaperLib.NumberTheory.LargeSieveSelbergPiltz.periodicDistMinus`, and
  `PaperLib.NumberTheory.LargeSieveSelbergPiltz.periodic_cubic_quad_bound`: periodic distance
  functions and quadratic cubic-kernel bound.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.csc_midpoint_bounds`,
  `PaperLib.NumberTheory.LargeSieveSelbergPiltz.sum_Icc_int_moments`,
  `PaperLib.NumberTheory.LargeSieveSelbergPiltz.grid_moment_bounds`, and
  `PaperLib.NumberTheory.LargeSieveSelbergPiltz.sq_div_sub_sq_bound`: periodic cosecant smoothing
  bounds.
- `PaperLib.NumberTheory.LargeSieveSelbergPiltz.risingSunMaximal_wit`: concrete non-vacuity witness.
-/

public section

open scoped Finset

namespace PaperLib.NumberTheory.LargeSieveSelbergPiltz

/-- Weighted discrete right-maximal function of $a : \mathrm{Fin}\, M \to \mathbb{R}$ with
nonnegative weights $w : \mathrm{Fin}\, M \to \mathbb{R}_{\ge 0}$. -/
noncomputable def weightedRightMax {M : ℕ} (w a : Fin M → ℝ) (k : Fin M) : ℝ :=
  if 0 < w k then
    ((Finset.univ.filter (k ≤ ·)).image
      (fun j : Fin M ↦ (∑ i ∈ Finset.Icc k j, w i * a i) / (∑ i ∈ Finset.Icc k j, w i))).max'
      (Finset.Nonempty.image ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ _)
  else 0

/-- Every right-interval weighted average is bounded above by `weightedRightMax`. -/
theorem weightedAvg_le_weightedRightMax {M : ℕ} {w a : Fin M → ℝ} {k j : Fin M}
    (hwk : 0 < w k) (hkj : k ≤ j) :
    (∑ i ∈ Finset.Icc k j, w i * a i) / (∑ i ∈ Finset.Icc k j, w i) ≤
      weightedRightMax w a k := by
  classical
  simp only [weightedRightMax, hwk, ↓reduceIte]
  let f : Fin M → ℝ :=
    fun j ↦ (∑ i ∈ Finset.Icc k j, w i * a i) / (∑ i ∈ Finset.Icc k j, w i)
  exact Finset.le_max' ((Finset.univ.filter (k ≤ ·)).image f) (f j)
    (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩, rfl⟩)

/-- The weighted right-maximal function is nonnegative for nonnegative data. -/
theorem weightedRightMax_nonneg {M : ℕ} {w a : Fin M → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) (k : Fin M) :
    0 ≤ weightedRightMax w a k := by
  by_cases hwk : 0 < w k
  · exact (div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (ha i))
      (Finset.sum_nonneg fun i _ ↦ hw i)).trans
      (weightedAvg_le_weightedRightMax (a := a) hwk le_rfl)
  · simp [weightedRightMax, hwk]

private lemma exists_ge_of_le_weightedRightMax {M : ℕ} {w a : Fin M → ℝ}
    (hw : ∀ i, 0 ≤ w i) {k : Fin M} (hwk : 0 < w k) (lam : ℝ)
    (h : lam ≤ weightedRightMax w a k) :
    ∃ j : Fin M, k ≤ j ∧ 0 ≤ ∑ i ∈ Finset.Icc k j, w i * (a i - lam) := by
  let S : Finset ℝ := (Finset.univ.filter (k ≤ ·)).image
    (fun j : Fin M ↦ (∑ i ∈ Finset.Icc k j, w i * a i) / (∑ i ∈ Finset.Icc k j, w i))
  have hSne : S.Nonempty :=
    Finset.Nonempty.image ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ _
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
  have hkj : k ≤ j := (Finset.mem_filter.mp hj_mem).2
  refine ⟨j, hkj, ?_⟩
  have hW_pos : 0 < ∑ i ∈ Finset.Icc k j, w i :=
    lt_of_lt_of_le hwk (Finset.single_le_sum (fun i _ ↦ hw i) (Finset.left_mem_Icc.mpr hkj))
  have hle : lam ≤ (∑ i ∈ Finset.Icc k j, w i * a i) / (∑ i ∈ Finset.Icc k j, w i) := by
    simp only [weightedRightMax, hwk, ↓reduceIte] at h
    exact h.trans_eq hj_eq.symm
  have hmul := (le_div_iff₀ hW_pos).mp hle
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

private lemma weighted_rising_sun_weak {M : ℕ} {w a : Fin M → ℝ}
    (hw : ∀ i, 0 ≤ w i) (lam : ℝ) :
    lam * ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ 0 < w k ∧ lam ≤ weightedRightMax w a k),
        w k ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ 0 < w k ∧ lam ≤ weightedRightMax w a k),
        w k * a k := by
  classical
  let E : Finset (Fin M) :=
    Finset.univ.filter fun k : Fin M ↦ 0 < w k ∧ lam ≤ weightedRightMax w a k
  suffices hsub : ∀ n : ℕ, 0 ≤ ∑ k ∈ E.filter (fun k : Fin M ↦ n ≤ k.val), w k * (a k - lam) by
    have h0 := hsub 0
    rw [show E.filter (fun k : Fin M ↦ 0 ≤ k.val) = E by ext k; simp] at h0
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h0; linarith
  intro n
  induction hd : M - n using Nat.strong_induction_on generalizing n with
  | ind d ih =>
    let En : Finset (Fin M) := E.filter fun k : Fin M ↦ n ≤ k.val
    rcases En.eq_empty_or_nonempty with hemp | hne
    · simp [En, hemp]
    · let k₀ : Fin M := En.min' hne
      have hk₀_mem := Finset.mem_filter.mp (Finset.min'_mem En hne)
      have hk₀_E := Finset.mem_filter.mp hk₀_mem.1
      obtain ⟨j₁, hj₁_ge, hj₁_sum⟩ :=
        exists_ge_of_le_weightedRightMax hw hk₀_E.2.1 lam hk₀_E.2.2
      let J : Finset (Fin M) :=
        Finset.univ.filter fun j : Fin M ↦ k₀ ≤ j ∧ 0 ≤ ∑ i ∈ Finset.Icc k₀ j, w i * (a i - lam)
      have hJ_ne : J.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁_ge, hj₁_sum⟩⟩
      let j₀ : Fin M := J.min' hJ_ne
      have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem J hJ_ne)
      have hIcc_sub : (Finset.Icc k₀ j₀).filter (fun k : Fin M ↦ 0 < w k) ⊆ En := fun k hk ↦ by
        obtain ⟨hkI, hwk⟩ := Finset.mem_filter.mp hk
        rw [Finset.mem_Icc] at hkI
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hwk, ?_⟩,
          hk₀_mem.2.trans hkI.1⟩
        have hsum_k : 0 ≤ ∑ i ∈ Finset.Icc k j₀, w i * (a i - lam) := by
          rcases eq_or_lt_of_le hkI.1 with rfl | hlt
          · exact hj₀_mem.2.2
          · let km1 : Fin M := ⟨k.val - 1, by omega⟩
            have hkm1_neg : ∑ i ∈ Finset.Icc k₀ km1, w i * (a i - lam) < 0 := by
              by_contra! hnn
              have hklt : k₀.val < k.val := hlt
              have hlt' : km1 < j₀ :=
                lt_of_lt_of_le (Fin.lt_def.mpr (by dsimp [km1]; omega)) hkI.2
              exact not_lt_of_ge (Finset.min'_le J km1 (Finset.mem_filter.mpr
                ⟨Finset.mem_univ km1, Fin.le_def.mpr (by dsimp [km1]; omega), hnn⟩)) hlt'
            have hpart : Finset.Icc k₀ j₀ = Finset.Icc k₀ km1 ∪ Finset.Icc k j₀ := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_union, Fin.le_def, km1]
              have : k₀.val < k.val := hlt; omega
            have hdisj : Disjoint (Finset.Icc k₀ km1) (Finset.Icc k j₀) := by
              rw [Finset.disjoint_left]; intro i hi1 hi2
              simp only [Finset.mem_Icc, Fin.le_def, km1] at hi1 hi2
              have : k₀.val < k.val := hlt; omega
            rw [hpart, Finset.sum_union hdisj] at hj₀_mem; linarith [hj₀_mem.2.2]
        have hW_pos : 0 < ∑ i ∈ Finset.Icc k j₀, w i :=
          lt_of_lt_of_le hwk (Finset.single_le_sum (fun i _ ↦ hw i) (Finset.left_mem_Icc.mpr hkI.2))
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum_k
        exact ((le_div_iff₀ hW_pos).mpr (by linarith)).trans
          (weightedAvg_le_weightedRightMax hwk hkI.2)
      have hEn_eq : En = (Finset.Icc k₀ j₀).filter (fun k : Fin M ↦ 0 < w k) ∪
          E.filter (fun k : Fin M ↦ j₀.val + 1 ≤ k.val) := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, En]
        constructor
        · intro hk
          have hk₀_le : k₀ ≤ k := Finset.min'_le En k (Finset.mem_filter.mpr hk)
          by_cases hkj : k ≤ j₀
          · exact Or.inl ⟨⟨hk₀_le, hkj⟩, (Finset.mem_filter.mp hk.1).2.1⟩
          · exact Or.inr ⟨hk.1, by have : j₀.val < k.val := not_le.mp hkj; omega⟩
        · rintro (hk | hk)
          · exact Finset.mem_filter.mp
              (hIcc_sub (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk.1, hk.2⟩))
          · exact ⟨hk.1, by have : k₀.val ≤ j₀.val := hj₀_mem.2.1; have := hk₀_mem.2; omega⟩
      have hdisj : Disjoint ((Finset.Icc k₀ j₀).filter fun k : Fin M ↦ 0 < w k)
          (E.filter fun k : Fin M ↦ j₀.val + 1 ≤ k.val) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        have h1 : k.val ≤ j₀.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk1).1).2
        have h2 : j₀.val + 1 ≤ k.val := (Finset.mem_filter.mp hk2).2; omega
      have hsum_pos_eq : ∑ k ∈ (Finset.Icc k₀ j₀).filter (fun k : Fin M ↦ 0 < w k),
            w k * (a k - lam) = ∑ k ∈ Finset.Icc k₀ j₀, w k * (a k - lam) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ by
          have hwk0 : w k = 0 := le_antisymm
            (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hk, hlt⟩)) (hw k)
          simp [hwk0]
      have htail := ih (M - (j₀.val + 1)) (by
        have : k₀.val ≤ j₀.val := hj₀_mem.2.1; have := hk₀_mem.2; have := j₀.isLt; omega)
        (j₀.val + 1) rfl
      change 0 ≤ ∑ k ∈ En, w k * (a k - lam)
      rw [hEn_eq, Finset.sum_union hdisj, hsum_pos_eq]
      linarith [hj₀_mem.2.2]

/-- **Weighted discrete Riesz rising-sun strong $(2, 2)$ maximal inequality**:
$\sum_k w_k (m^+_w(k))^2 \le 4 \sum_k w_k a_k^2$. -/
theorem sum_weightedRightMax_sq_le {M : ℕ} {w a : Fin M → ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) :
    ∑ k : Fin M, w k * weightedRightMax w a k ^ 2 ≤ 4 * ∑ k : Fin M, w k * a k ^ 2 := by
  classical
  let m : Fin M → ℝ := weightedRightMax w a
  let S : Finset ℝ := insert 0 (Finset.univ.image m)
  let r : ℕ := S.card
  let emb : Fin r ↪o ℝ := S.orderEmbOfFin rfl
  have hr_pos : 1 ≤ r := Finset.one_le_card.mpr ⟨0, Finset.mem_insert_self 0 _⟩
  have hmem_range : ∀ x ∈ S, ∃ j : Fin r, emb j = x := fun x hx ↦
    (Set.ext_iff.mp (Finset.range_orderEmbOfFin S rfl) x).mpr (Finset.mem_coe.mpr hx)
  have hemb0 : emb ⟨0, hr_pos⟩ = 0 := by
    have h0_le : ∀ x ∈ S, (0 : ℝ) ≤ x := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'; exact weightedRightMax_nonneg hw ha k
    obtain ⟨j, hj⟩ := hmem_range 0 (Finset.mem_insert_self 0 _)
    exact le_antisymm (hj ▸ emb.monotone (Fin.le_def.mpr (Nat.zero_le j.val)))
      (h0_le _ (Finset.orderEmbOfFin_mem S rfl _))
  let pred : Fin r → Fin r := fun t ↦ ⟨t.val - 1, by omega⟩
  let posIdx : Finset (Fin r) := Finset.univ.filter fun t : Fin r ↦ 1 ≤ t.val
  have hlevel : ∀ (f : ℝ → ℝ) (g : Fin M → ℝ), f 0 = 0 →
      ∑ k : Fin M, g k * f (m k) =
        ∑ t ∈ posIdx, (f (emb t) - f (emb (pred t))) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ 0 < w k ∧ emb t ≤ m k), g k := by
    intro f g hf0
    have htel : ∀ k : Fin M, f (m k) = ∑ t ∈ posIdx,
        if emb t ≤ m k then f (emb t) - f (emb (pred t)) else 0 := fun k ↦ by
      obtain ⟨j, hj⟩ := hmem_range (m k)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem m (Finset.mem_univ k)))
      rw [← Finset.sum_filter, show posIdx.filter (fun t : Fin r ↦ emb t ≤ m k) =
        Finset.univ.filter (fun t : Fin r ↦ 1 ≤ t.val ∧ t.val ≤ j.val) by
          ext t; simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hj, emb.le_iff_le, Fin.le_def]]
      have hrec : ∀ n : ℕ, (hn : n < r) →
          ∑ t ∈ Finset.univ.filter (fun t : Fin r ↦ 1 ≤ t.val ∧ t.val ≤ n),
            (f (emb t) - f (emb (pred t))) = f (emb ⟨n, hn⟩) - f (emb ⟨0, hr_pos⟩) := by
        intro n; induction n with
        | zero => intro _; rw [show Finset.univ.filter (fun t : Fin r ↦ 1 ≤ t.val ∧ t.val ≤ 0) = ∅
            by ext t; simp; omega]; simp
        | succ n ih =>
          intro hn; let top : Fin r := ⟨n + 1, hn⟩
          rw [show Finset.univ.filter (fun t : Fin r ↦ 1 ≤ t.val ∧ t.val ≤ n + 1) =
              insert top (Finset.univ.filter (fun t : Fin r ↦ 1 ≤ t.val ∧ t.val ≤ n)) by
                ext t; simp [Fin.ext_iff, top]; omega,
            Finset.sum_insert (by simp [top]), ih (by omega),
            show pred top = ⟨n, by omega⟩ from Fin.ext (by simp [pred, top])]; ring
      rw [hrec j.val j.isLt, hj, hemb0, hf0, sub_zero]
    have hfilt_pos : ∀ t ∈ posIdx,
        Finset.univ.filter (fun k : Fin M ↦ emb t ≤ m k) =
          Finset.univ.filter (fun k : Fin M ↦ 0 < w k ∧ emb t ≤ m k) := fun t ht ↦ by
      have ht_pos : 0 < emb t := hemb0 ▸ emb.strictMono (Fin.lt_def.mpr (Finset.mem_filter.mp ht).2)
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hle ↦ ⟨?_, hle⟩, fun h ↦ h.2⟩
      by_contra hnp; have hm0 : m k = 0 := by simp [m, weightedRightMax, hnp]
      linarith
    calc ∑ k : Fin M, g k * f (m k)
        = ∑ k : Fin M, ∑ t ∈ posIdx,
            if emb t ≤ m k then (f (emb t) - f (emb (pred t))) * g k else 0 :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [htel k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ = ∑ t ∈ posIdx, ∑ k : Fin M,
            if emb t ≤ m k then (f (emb t) - f (emb (pred t))) * g k else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun t ht ↦ by
            rw [← Finset.sum_filter, ← Finset.mul_sum, hfilt_pos t ht]
  have hsq_le : ∑ k : Fin M, w k * m k ^ 2 ≤ 2 * ∑ k : Fin M, w k * a k * m k := by
    rw [hlevel (fun x ↦ x ^ 2) w (by norm_num),
      show ∑ k : Fin M, w k * a k * m k = ∑ k : Fin M, (w k * a k) * m k from rfl,
      hlevel (fun x ↦ x) (fun k ↦ w k * a k) rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hle_emb : emb (pred t) ≤ emb t := emb.monotone (show pred t ≤ t from Nat.sub_le t.val 1)
    have hweak := weighted_rising_sun_weak (a := a) hw (emb t)
    have hW_nn : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ 0 < w k ∧ emb t ≤ m k), w k :=
      Finset.sum_nonneg fun k _ ↦ hw k
    have h1 : (emb t ^ 2 - emb (pred t) ^ 2) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ 0 < w k ∧ emb t ≤ m k), w k ≤
      2 * (emb t - emb (pred t)) *
        (emb t * ∑ k ∈ Finset.univ.filter (fun k : Fin M ↦ 0 < w k ∧ emb t ≤ m k), w k) := by
      have : emb t ^ 2 - emb (pred t) ^ 2 ≤ 2 * emb t * (emb t - emb (pred t)) := by nlinarith
      nlinarith
    exact h1.trans (by nlinarith)
  set S₂ : ℝ := ∑ k : Fin M, w k * m k ^ 2
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _) : 0 ≤ S₂)
    with hS0 | hS_pos
  · have hS0' : S₂ = 0 := hS0.symm
    change S₂ ≤ 4 * ∑ k : Fin M, w k * a k ^ 2
    rw [hS0']; exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _))
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k : Fin M ↦ Real.sqrt (w k) * a k) (fun k : Fin M ↦ Real.sqrt (w k) * m k)
    have hL : ∑ k : Fin M, (Real.sqrt (w k) * a k) * (Real.sqrt (w k) * m k) =
        ∑ k : Fin M, w k * a k * m k := Finset.sum_congr rfl fun k _ ↦ by
      rw [show (Real.sqrt (w k) * a k) * (Real.sqrt (w k) * m k) =
        (Real.sqrt (w k) * Real.sqrt (w k)) * a k * m k by ring, Real.mul_self_sqrt (hw k)]
    have hR1 : ∑ k : Fin M, (Real.sqrt (w k) * a k) ^ 2 = ∑ k : Fin M, w k * a k ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hw k)]
    have hR2 : ∑ k : Fin M, (Real.sqrt (w k) * m k) ^ 2 = S₂ :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hw k)]
    rw [hL, hR1, hR2] at hcs
    have hsq : S₂ ^ 2 ≤ 4 * (∑ k : Fin M, w k * a k ^ 2) * S₂ := by
      calc S₂ ^ 2 ≤ (2 * ∑ k : Fin M, w k * a k * m k) ^ 2 := pow_le_pow_left₀ hS_pos.le hsq_le 2
        _ = 4 * (∑ k : Fin M, w k * a k * m k) ^ 2 := by ring
        _ ≤ 4 * ((∑ k : Fin M, w k * a k ^ 2) * S₂) := mul_le_mul_of_nonneg_left hcs (by norm_num)
        _ = _ := by ring
    rw [sq] at hsq; exact le_of_mul_le_mul_right hsq hS_pos

/-- Right-going periodic distance $d^+(r, s) \in (0, 1)$ for $\beta_r, \beta_s \in (0, 1)$. -/
noncomputable def periodicDistPlus {ι : Type*} (β : ι → ℝ) (r s : ι) : ℝ :=
  if β r < β s then β s - β r else β s + 1 - β r

/-- Left-going periodic distance $d^-(r, s) \in (0, 1)$ for $\beta_r, \beta_s \in (0, 1)$. -/
noncomputable def periodicDistMinus {ι : Type*} (β : ι → ℝ) (r s : ι) : ℝ :=
  periodicDistPlus (fun i ↦ 1 - β i) r s

private lemma dPlus_ge_max_of_pos {ι : Type*} {β δ : ι → ℝ}
    (hδ : ∀ r, 0 < δ r) (hβ : ∀ r, 0 ≤ β r ∧ β r < 1)
    (hsep : ∀ ⦃r s : ι⦄, r ≠ s → max (δ r) (δ s) ≤ Real.distInt (β r - β s))
    {r s : ι} (hrs : r ≠ s) :
    max (δ r) (δ s) ≤ periodicDistPlus β r s ∧ periodicDistPlus β r s < 1 := by
  have h1 := hsep hrs; have hr := hβ r; have hs := hβ s
  unfold periodicDistPlus; split_ifs with hlt
  · refine ⟨h1.trans ?_, by linarith⟩
    exact (show |β r - β s - (0 : ℤ)| = β s - β r by
      rw [Int.cast_zero, sub_zero, abs_of_neg (by linarith)]; ring) ▸
      Real.distInt_le_abs_sub_int (β r - β s) 0
  · have hne : β r ≠ β s := fun heq ↦ by
      rw [heq, sub_self, Real.distInt_zero] at h1; linarith [hδ r, le_max_left (δ r) (δ s)]
    refine ⟨h1.trans ?_, by linarith [lt_of_le_of_ne (not_lt.mp hlt) hne.symm]⟩
    exact (show |β r - β s - (1 : ℤ)| = β s + 1 - β r by
      rw [Int.cast_one, abs_of_neg (by linarith)]; ring) ▸
      Real.distInt_le_abs_sub_int (β r - β s) 1

/-- Abel-summation inverse-cube prefix bound: if $d_0 < \dots < d_{m-1}$ with $d_j \ge \delta_0 > 0$
and $\sum_{i \le j} v_i \le (\frac{3}{2} d_j + \frac{1}{2} \delta_0) B$, then
$\sum_{j < m} v_j / d_j^3 \le \frac{11}{4} B / \delta_0^2$. -/
private lemma abel_inv_cube_prefix_bound {m : ℕ} {d v : Fin m → ℝ} {δ₀ B : ℝ}
    (hδ₀ : 0 < δ₀) (hB : 0 ≤ B) (hd_lo : ∀ j : Fin m, δ₀ ≤ d j) (hd_mono : StrictMono d)
    (hpref : ∀ j : Fin m, ∑ i ∈ Finset.univ.filter (· ≤ j), v i ≤ (3 / 2 * d j + δ₀ / 2) * B) :
    ∑ j : Fin m, v j / d j ^ 3 ≤ (11 / 4 : ℝ) * B / δ₀ ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  · have hstep : ∀ a b : ℝ, 0 < a → a < b →
        a * (a⁻¹ ^ 3 - b⁻¹ ^ 3) ≤ 3 / 2 * (a⁻¹ ^ 2 - b⁻¹ ^ 2) := fun a b ha hab ↦ by
      have hb : 0 < b := ha.trans hab
      have hdiff : 3 / 2 * (a⁻¹ ^ 2 - b⁻¹ ^ 2) - a * (a⁻¹ ^ 3 - b⁻¹ ^ 3) =
          (b - a) ^ 2 * (b + 2 * a) / (2 * a ^ 2 * b ^ 3) := by
        field_simp [ha.ne', hb.ne']; ring
      have hnn : 0 ≤ (b - a) ^ 2 * (b + 2 * a) / (2 * a ^ 2 * b ^ 3) := by positivity
      linarith
    have hrec : ∀ n : ℕ, (hn : n < m) →
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val ≤ n), v j / d j ^ 3 ≤
          (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ n), v i) / d ⟨n, hn⟩ ^ 3 +
            B * (9 / 4 * ((d ⟨0, hm_pos⟩)⁻¹ ^ 2 - (d ⟨n, hn⟩)⁻¹ ^ 2) +
              δ₀ / 2 * ((d ⟨0, hm_pos⟩)⁻¹ ^ 3 - (d ⟨n, hn⟩)⁻¹ ^ 3)) := by
      intro n; induction n with
      | zero =>
        intro _; rw [show Finset.univ.filter (fun j : Fin m ↦ j.val ≤ 0) = {⟨0, hm_pos⟩} by
          ext j; simp [Fin.ext_iff]]; simp
      | succ n ih =>
        intro hn
        let cur : Fin m := ⟨n + 1, hn⟩; let prv : Fin m := ⟨n, by omega⟩
        have hpart : Finset.univ.filter (fun j : Fin m ↦ j.val ≤ n + 1) =
            insert cur (Finset.univ.filter (fun j : Fin m ↦ j.val ≤ n)) := by
          ext j; simp [cur, Fin.ext_iff]; omega
        have hnot : cur ∉ Finset.univ.filter (fun j : Fin m ↦ j.val ≤ n) := by simp [cur]
        rw [hpart, Finset.sum_insert hnot, Finset.sum_insert hnot]
        have hih := ih (by omega)
        have hS_prv : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.val ≤ n), v i ≤
            (3 / 2 * d prv + δ₀ / 2) * B := by
          rw [show Finset.univ.filter (fun i : Fin m ↦ i.val ≤ n) = Finset.univ.filter (· ≤ prv) by
            ext i; simp [prv, Fin.le_def]]; exact hpref prv
        have hd_lt : d prv < d cur := hd_mono (Fin.lt_def.mpr (by dsimp [prv, cur]; omega))
        have hd_p : 0 < d prv := lt_of_lt_of_le hδ₀ (hd_lo prv)
        have hdiff_nn : 0 ≤ (d prv)⁻¹ ^ 3 - (d cur)⁻¹ ^ 3 :=
          sub_nonneg.mpr (pow_le_pow_left₀ (inv_nonneg.mpr (hd_p.trans hd_lt).le)
            (inv_anti₀ hd_p hd_lt.le) 3)
        have hmul := mul_le_mul_of_nonneg_right hS_prv hdiff_nn
        have hst' := mul_le_mul_of_nonneg_left (hstep (d prv) (d cur) hd_p hd_lt)
          (by positivity : 0 ≤ 3 / 2 * B)
        have hdiv : ∀ x y : ℝ, x / y ^ 3 = x * y⁻¹ ^ 3 := fun x y ↦ by rw [div_eq_mul_inv, inv_pow]
        simp only [hdiv] at hih ⊢; change _ at hih; nlinarith
    have hlast := hrec (m - 1) (by omega)
    rw [show Finset.univ.filter (fun j : Fin m ↦ j.val ≤ m - 1) = Finset.univ by
      ext j; simp; omega] at hlast
    let top : Fin m := ⟨m - 1, by omega⟩
    have hS_top : ∑ i : Fin m, v i ≤ (3 / 2 * d top + δ₀ / 2) * B := by
      rw [show (Finset.univ : Finset (Fin m)) = Finset.univ.filter (· ≤ top) by
        ext i; simp [top, Fin.le_def]; omega]; exact hpref top
    have hd_t : 0 < d top := lt_of_lt_of_le hδ₀ (hd_lo top)
    have hd0 : 0 < d ⟨0, hm_pos⟩ := lt_of_lt_of_le hδ₀ (hd_lo ⟨0, hm_pos⟩)
    have htop_div : (∑ i : Fin m, v i) / d top ^ 3 ≤
        B * (3 / 2 * (d top)⁻¹ ^ 2 + δ₀ / 2 * (d top)⁻¹ ^ 3) :=
      (div_le_div_of_nonneg_right hS_top (pow_nonneg hd_t.le 3)).trans_eq
        (by field_simp [hd_t.ne'])
    have h94 : 3 / 2 * (d top)⁻¹ ^ 2 ≤ 9 / 4 * (d top)⁻¹ ^ 2 := by nlinarith [sq_nonneg (d top)⁻¹]
    have hd0_2 : (d ⟨0, hm_pos⟩)⁻¹ ^ 2 ≤ δ₀⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr hd0.le) (inv_anti₀ hδ₀ (hd_lo ⟨0, hm_pos⟩)) 2
    have hd0_3 : δ₀ / 2 * (d ⟨0, hm_pos⟩)⁻¹ ^ 3 ≤ 1 / 2 * δ₀⁻¹ ^ 2 := by
      have h3 : (d ⟨0, hm_pos⟩)⁻¹ ^ 3 ≤ δ₀⁻¹ ^ 3 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hd0.le) (inv_anti₀ hδ₀ (hd_lo ⟨0, hm_pos⟩)) 3
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by field_simp [hδ₀.ne'])
    have hcomb : ∑ j : Fin m, v j / d j ^ 3 ≤
        B * (9 / 4 * (d ⟨0, hm_pos⟩)⁻¹ ^ 2 + δ₀ / 2 * (d ⟨0, hm_pos⟩)⁻¹ ^ 3) := by nlinarith
    have hfin : 9 / 4 * (d ⟨0, hm_pos⟩)⁻¹ ^ 2 + δ₀ / 2 * (d ⟨0, hm_pos⟩)⁻¹ ^ 3 ≤
        9 / 4 * δ₀⁻¹ ^ 2 + 1 / 2 * δ₀⁻¹ ^ 2 := by linarith
    exact (hcomb.trans (mul_le_mul_of_nonneg_left hfin hB)).trans_eq
      (by rw [inv_pow, div_eq_mul_inv]; ring)

/-- Periodic cubic-kernel $L^2$ bound for `periodicDistPlus` via the exact ordered-interval weighted
Riesz rising-sun maximal inequality ($K \to \infty$):
$\sum_r \delta_r (\delta_r^2 \sum_{s \ne r} v_s / d^+(r,
  s)^3)^2 \le (121 / 4) \sum_s \delta_s^{-1} v_s^2$. -/
private lemma periodic_dPlus_cubic_l2_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β δ : ι → ℝ} (hδ : ∀ r, 0 < δ r) (hβ : ∀ r, δ r / 2 ≤ β r ∧ β r ≤ 1 - δ r / 2)
    (hsep : ∀ ⦃r s : ι⦄, r ≠ s → max (δ r) (δ s) ≤ Real.distInt (β r - β s))
    {v : ι → ℝ} (hv : ∀ s, 0 ≤ v s) :
    ∑ r : ι, δ r * (δ r ^ 2 * ∑ s ∈ Finset.univ.erase r, v s / periodicDistPlus β r s ^ 3) ^ 2 ≤
      (121 / 4 : ℝ) * ∑ s : ι, (δ s)⁻¹ * v s ^ 2 := by
  rcases subsingleton_or_nontrivial ι with _ | _
  · have hemp : ∀ r : ι, Finset.univ.erase r = ∅ := fun r ↦ by ext s; simp [Subsingleton.elim s r]
    simp only [hemp, Finset.sum_empty, mul_zero, zero_pow two_ne_zero, Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ ↦
      mul_nonneg (inv_nonneg.mpr (hδ s).le) (sq_nonneg _))
  · have hβ01 : ∀ r, 0 ≤ β r ∧ β r < 1 := fun r ↦
      ⟨by linarith [hδ r, (hβ r).1], by linarith [hδ r, (hβ r).2]⟩
    have hβ_inj : Function.Injective β := fun r s heq ↦ by
      by_contra hne; have h1 := hsep hne; rw [heq, sub_self, Real.distInt_zero] at h1
      linarith [hδ r, le_max_left (δ r) (δ s)]
    let n : ℕ := Fintype.card ι
    have hn_pos : 0 < n := Fintype.card_pos
    let Bset : Finset ℝ := Finset.univ.image β
    have hBcard : Bset.card = n := Finset.card_image_of_injective Finset.univ hβ_inj
    let bEmb : Fin n ↪o ℝ := Bset.orderEmbOfFin hBcard
    have hmem_B : ∀ p : Fin n, ∃ r : ι, β r = bEmb p := fun p ↦ by
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem Bset hBcard p)
      exact ⟨r, hr⟩
    let σFun : Fin n → ι := fun p ↦ Classical.choose (hmem_B p)
    have hσ_β : ∀ p : Fin n, β (σFun p) = bEmb p := fun p ↦ Classical.choose_spec (hmem_B p)
    have hσ_inj : Function.Injective σFun := fun p q heq ↦
      bEmb.injective (by rw [← hσ_β p, ← hσ_β q, heq])
    let σ : Fin n ≃ ι := Equiv.ofBijective σFun
      ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, by simp [n]⟩)
    have hβ_strict : StrictMono (fun p : Fin n ↦ β (σ p)) := fun p q hpq ↦ by
      change β (σFun p) < β (σFun q); rw [hσ_β p, hσ_β q]; exact bEmb.strictMono hpq
    have hadj : ∀ p : Fin n, (hp : p.val + 1 < n) →
        β (σ p) + δ (σ p) / 2 ≤ β (σ ⟨p.val + 1, hp⟩) - δ (σ ⟨p.val + 1, hp⟩) / 2 := fun p hp ↦ by
      have hlt : β (σ p) < β (σ ⟨p.val + 1, hp⟩) :=
        hβ_strict (Fin.lt_def.mpr (Nat.lt_succ_self p.val))
      have hne : σ p ≠ σ ⟨p.val + 1, hp⟩ := fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt
      have h1 := (hsep hne).trans (Real.distInt_le_abs_sub_int _ 0)
      rw [Int.cast_zero, sub_zero, abs_of_neg (by linarith)] at h1
      linarith [le_max_left (δ (σ p)) (δ (σ ⟨p.val + 1, hp⟩)),
        le_max_right (δ (σ p)) (δ (σ ⟨p.val + 1, hp⟩))]
    have hdiv_s : ∀ (m : ℕ) (p : Fin n), (m * n + p.val) / n = m := fun m p ↦ by
      rw [mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt p.isLt, add_zero]
    have hmod_s : ∀ (m : ℕ) (p : Fin n), (m * n + p.val) % n = p.val := fun m p ↦ by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
    have hfin_s : ∀ (m : ℕ) (p : Fin n),
        (⟨(m * n + p.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = p := fun m p ↦ Fin.ext (hmod_s m p)
    let H : ι → ℝ := fun r ↦ δ r ^ 2 * ∑ s ∈ Finset.univ.erase r, v s / periodicDistPlus β r s ^ 3
    let LHS : ℝ := ∑ r : ι, δ r * H r ^ 2
    let V2 : ℝ := ∑ s : ι, (δ s)⁻¹ * v s ^ 2
    have hK_bound : ∀ K : ℕ, 2 ≤ K → ((K : ℝ) - 1) * LHS ≤ (121 / 4 : ℝ) * (K : ℝ) * V2 := by
      intro K hK
      let M : ℕ := 2 * (K * n)
      let pos : ℕ → ℝ := fun idx ↦
        let q := idx / 2; let p : Fin n := ⟨q % n, Nat.mod_lt q hn_pos⟩
        ((q / n : ℕ) : ℝ) + β (σ p) + if idx % 2 = 0 then -(δ (σ p) / 2) else δ (σ p) / 2
      let w : Fin M → ℝ := fun idx ↦ pos (idx.val + 1) - pos idx.val
      let a : Fin M → ℝ := fun idx ↦
        if idx.val % 2 = 0 then v (σ ⟨(idx.val / 2) % n, Nat.mod_lt _ hn_pos⟩) /
          δ (σ ⟨(idx.val / 2) % n, Nat.mod_lt _ hn_pos⟩) else 0
      have hpos_ev : ∀ (m : ℕ) (p : Fin n),
          pos (2 * (m * n + p.val)) = (m : ℝ) + β (σ p) - δ (σ p) / 2 := fun m p ↦ by
        dsimp [pos]; simp only [show 2 * (m * n + p.val) / 2 = m * n + p.val by omega,
          hdiv_s, hfin_s m p, Nat.mul_mod_right, ↓reduceIte]; ring
      have hpos_od : ∀ (m : ℕ) (p : Fin n),
          pos (2 * (m * n + p.val) + 1) = (m : ℝ) + β (σ p) + δ (σ p) / 2 := fun m p ↦ by
        dsimp [pos]; simp only [show (2 * (m * n + p.val) + 1) / 2 = m * n + p.val by omega,
          hdiv_s, hfin_s m p, show (2 * (m * n + p.val) + 1) % 2 = 1 by omega,
          Nat.one_ne_zero, ↓reduceIte]
      have hw_ev : ∀ (m : ℕ) (p : Fin n) (h : 2 * (m * n + p.val) < M),
          w ⟨2 * (m * n + p.val), h⟩ = δ (σ p) := fun m p h ↦ by
        dsimp [w]; rw [hpos_od, hpos_ev]; ring
      have ha_ev : ∀ (m : ℕ) (p : Fin n) (h : 2 * (m * n + p.val) < M),
          a ⟨2 * (m * n + p.val), h⟩ = v (σ p) / δ (σ p) := fun m p h ↦ by
        dsimp [a]; simp only [show 2 * (m * n + p.val) / 2 = m * n + p.val by omega,
          hfin_s m p, Nat.mul_mod_right, ↓reduceIte]
      have hw_nn : ∀ idx : Fin M, 0 ≤ w idx := fun idx ↦ by
        rcases Nat.even_or_odd' idx.val with ⟨q, hq | hq⟩
        · let m := q / n; let p : Fin n := ⟨q % n, Nat.mod_lt q hn_pos⟩
          have hqeq : q = m * n + p.val := by have := Nat.div_add_mod q n; dsimp [m, p]; linarith
          have hidx : idx = ⟨2 * (m * n + p.val), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx, hw_ev]; exact (hδ _).le
        · let m := q / n; let p : Fin n := ⟨q % n, Nat.mod_lt q hn_pos⟩
          have hqeq : q = m * n + p.val := by have := Nat.div_add_mod q n; dsimp [m, p]; linarith
          have h1 : idx.val = 2 * (m * n + p.val) + 1 := by omega
          dsimp [w]; rw [h1, hpos_od]
          by_cases hlast : p.val + 1 < n
          · rw [show 2 * (m * n + p.val) + 1 + 1 = 2 * (m * n + (⟨p.val + 1, hlast⟩ : Fin n).val)
              by dsimp; omega, hpos_ev]; linarith [hadj p hlast]
          · have hp1 : m * n + p.val + 1 = (m + 1) * n := by
              have : p.val + 1 = n := by omega
              nlinarith
            rw [show 2 * (m * n + p.val) + 1 + 1 = 2 * ((m + 1) * n + (⟨0, hn_pos⟩ : Fin n).val)
              by dsimp; omega, hpos_ev]
            push_cast; linarith [(hβ (σ p)).2, (hβ (σ ⟨0, hn_pos⟩)).1]
      have ha_nn : ∀ idx : Fin M, 0 ≤ a idx := fun idx ↦ by
        dsimp [a]; split_ifs
        · exact div_nonneg (hv _) (hδ _).le
        · exact le_rfl
      have hw_sum : ∀ u v : Fin M, u ≤ v →
          ∑ i ∈ Finset.Icc u v, w i = pos (v.val + 1) - pos u.val := fun u v huv ↦ by
        have hbij : ∑ i ∈ Finset.Icc u v, w i =
          ∑ i ∈ Finset.Icc u.val v.val, (pos (i + 1) - pos i) :=
          Finset.sum_bij (fun (i : Fin M) _ ↦ i.val)
            (fun _ hi ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun i hi ↦ ⟨⟨i, lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 v.isLt⟩,
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hbij]; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp huv)
        rw [hd]; clear hd huv
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show u.val + (d + 1) = (u.val + d) + 1 by omega,
            Finset.sum_Icc_succ_top (by omega), ih]; ring
      have hL2 : ∑ idx : Fin M, w idx * a idx ^ 2 = (K : ℝ) * V2 := by
        let g : ℕ × Fin n → Fin M := fun mp ↦
          if h : 2 * (mp.1 * n + mp.2.val) < M then ⟨2 * (mp.1 * n + mp.2.val), h⟩
          else ⟨0, Nat.mul_pos two_pos (Nat.mul_pos (by omega) hn_pos)⟩
        have hlt_K : ∀ mp ∈ Finset.range K ×ˢ (Finset.univ : Finset (Fin n)),
            2 * (mp.1 * n + mp.2.val) < M := fun mp hmp ↦ by
          have hm := Finset.mem_range.mp (Finset.mem_product.mp hmp).1
          have hp := mp.2.isLt; dsimp [M]
          have : mp.1 * n + mp.2.val < (mp.1 + 1) * n := by nlinarith
          have : (mp.1 + 1) * n ≤ K * n := Nat.mul_le_mul_right n hm; omega
        have heq_ev : ∑ idx : Fin M, w idx * a idx ^ 2 =
            ∑ idx ∈ Finset.univ.filter (fun idx : Fin M ↦ idx.val % 2 = 0), w idx * a idx ^ 2 :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot ↦ by
            have hodd : idx.val % 2 ≠ 0 :=
              fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [a, hodd]).symm
        rw [heq_ev]
        have hbij : ∑ idx ∈ Finset.univ.filter (fun idx : Fin M ↦ idx.val % 2 =
          0), w idx * a idx ^ 2 =
            ∑ mp ∈ Finset.range K ×ˢ (Finset.univ : Finset (Fin n)),
              (δ (σ mp.2))⁻¹ * v (σ mp.2) ^ 2 := by
          symm
          refine Finset.sum_bij (fun mp _ ↦ g mp)
            (fun mp hmp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [g, hlt_K mp hmp, ↓reduceDIte]; omega⟩)
            (fun mp₁ h₁ mp₂ h₂ heq ↦ by
              have hv' : mp₁.1 * n + mp₁.2.val = mp₂.1 * n + mp₂.2.val := by
                have := congrArg Fin.val heq
                simp only [g, hlt_K mp₁ h₁, hlt_K mp₂ h₂, ↓reduceDIte] at this; omega
              exact Prod.ext (by rw [← hdiv_s mp₁.1 mp₁.2, ← hdiv_s mp₂.1 mp₂.2, hv'])
                (Fin.ext (by rw [← hmod_s mp₁.1 mp₁.2, ← hmod_s mp₂.1 mp₂.2, hv'])))
            (fun idx hidx ↦ by
              have hev := (Finset.mem_filter.mp hidx).2
              let q := idx.val / 2; let m := q / n; let p : Fin n := ⟨q % n, Nat.mod_lt q hn_pos⟩
              have hqlt : q < K * n := by have := idx.isLt; dsimp [M] at this; omega
              have hqeq : q = m * n + p.val := by
                have := Nat.div_add_mod q n; dsimp [m, p]; linarith
              have hmem : (m, p) ∈ Finset.range K ×ˢ (Finset.univ : Finset (Fin n)) :=
                Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
                  Finset.mem_univ _⟩
              refine ⟨(m, p), hmem, Fin.ext ?_⟩
              simp only [g, hlt_K (m, p) hmem, ↓reduceDIte]; dsimp [q] at hqeq; omega)
            (fun mp hmp ↦ by
              simp only [g, hlt_K mp hmp, ↓reduceDIte, hw_ev, ha_ev]; field_simp [(hδ _).ne'])
        rw [hbij, Finset.sum_product]
        have hV : ∑ p : Fin n, (δ (σ p))⁻¹ * v (σ p) ^ 2 = V2 :=
          Equiv.sum_comp σ (fun s ↦ (δ s)⁻¹ * v s ^ 2)
        simp only [hV, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hH_le : ∀ m ∈ Finset.range (K - 1), ∀ p : Fin n,
          (hidx : 2 * (m * n + p.val) < M) →
          H (σ p) ≤ (11 / 4 : ℝ) * weightedRightMax w a ⟨2 * (m * n + p.val), hidx⟩ := by
        intro m hm p hidx
        have hm' : m + 1 < K := by have := Finset.mem_range.mp hm; omega
        let idx0 : Fin M := ⟨2 * (m * n + p.val), hidx⟩
        have hwk0 : 0 < w idx0 := by rw [hw_ev m p hidx]; exact hδ (σ p)
        let cyc : Fin (n - 1) → Fin n := fun j ↦ ⟨(p.val + 1 + j.val) % n, Nat.mod_lt _ hn_pos⟩
        let mp : Fin (n - 1) → ℕ := fun j ↦ if p.val + 1 + j.val < n then m else m + 1
        have hmod_c : ∀ j : Fin (n - 1), (cyc j).val =
            if p.val + 1 + j.val < n then p.val + 1 + j.val else p.val + 1 + j.val - n := fun j ↦ by
          dsimp [cyc]; split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · conv_lhs => rw [show p.val + 1 + j.val = (p.val + 1 + j.val - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hcyc_ne : ∀ j : Fin (n - 1), cyc j ≠ p := fun j heq ↦ by
          have hv' := congrArg Fin.val heq; rw [hmod_c j] at hv'; split_ifs at hv' <;> omega
        have hcyc_inj : Function.Injective cyc := fun j₁ j₂ heq ↦ by
          have hv' := congrArg Fin.val heq; rw [hmod_c j₁, hmod_c j₂] at hv'
          split_ifs at hv' <;> exact Fin.ext (by omega)
        have hslot_eq : ∀ j : Fin (n - 1), mp j * n + (cyc j).val = m * n + p.val + 1 + j.val :=
          fun j ↦ by
            rw [hmod_c j]; dsimp [mp]; split_ifs with hlt
            · ring
            · zify [show n ≤ p.val + 1 + j.val by omega]; ring
        have hd_eq : ∀ j : Fin (n - 1),
            periodicDistPlus β (σ p) (σ (cyc j)) =
              (mp j : ℝ) + β (σ (cyc j)) - ((m : ℝ) + β (σ p)) :=
              fun j ↦ by
          have hmc := hmod_c j
          dsimp [periodicDistPlus, mp]; split_ifs with hlt1 hlt2 hlt3
          · ring
          · exfalso; have hlt_f : p.val < (cyc j).val := (hβ_strict.lt_iff_lt).mp hlt1
            simp only [hlt2, ↓reduceIte] at hmc; omega
          · exfalso; simp only [hlt3, ↓reduceIte] at hmc
            exact hlt1 (hβ_strict (Fin.lt_def.mpr (by omega)))
          · push_cast; ring
        have hd_mono : StrictMono (fun j : Fin (n - 1) ↦ periodicDistPlus β (σ p) (σ (cyc j))) :=
          fun j₁ j₂ hj ↦ by
          dsimp only; rw [hd_eq j₁, hd_eq j₂]; have hm1 := hmod_c j₁; have hm2 := hmod_c j₂
          dsimp [mp]; split_ifs with h1 h2 h3
          · simp only [h1, h2, ↓reduceIte] at hm1 hm2
            have hlt : cyc j₁ < cyc j₂ := Fin.lt_def.mpr (by have : j₁.val < j₂.val := hj; omega)
            linarith [hβ_strict hlt]
          · push_cast; linarith [(hβ01 (σ (cyc j₁))).2, (hβ01 (σ (cyc j₂))).1]
          · exfalso; have : j₁.val < j₂.val := hj; omega
          · simp only [h1, h3, ↓reduceIte] at hm1 hm2
            have hlt : cyc j₁ < cyc j₂ := Fin.lt_def.mpr (by have : j₁.val < j₂.val := hj; omega)
            linarith [hβ_strict hlt]
        have hpref : ∀ j : Fin (n - 1),
            ∑ i ∈ Finset.univ.filter (· ≤ j), v (σ (cyc i)) ≤
              (3 / 2 * periodicDistPlus β (σ p) (σ (cyc j)) + δ (σ p) / 2) *
                weightedRightMax w a idx0 := fun j ↦ by
          have hj_lt : 2 * (mp j * n + (cyc j).val) < M := by
            rw [hslot_eq j]; dsimp [M]
            have : m * n + p.val + 1 + j.val < (m + 2) * n := by
              rw [show (m + 2) * n = m * n + 2 * n by ring]; omega
            have : (m + 2) * n ≤ K * n := Nat.mul_le_mul_right n hm'; omega
          let idxJ : Fin M := ⟨2 * (mp j * n + (cyc j).val), hj_lt⟩
          have h0leJ : idx0 ≤ idxJ := Fin.le_def.mpr (by dsimp [idx0, idxJ]; rw [hslot_eq j]; omega)
          have hW_eq : ∑ i ∈ Finset.Icc idx0 idxJ, w i =
              periodicDistPlus β (σ p) (σ (cyc j)) + δ (σ (cyc j)) / 2 + δ (σ p) / 2 := by
            rw [hw_sum idx0 idxJ h0leJ, hpos_ev, hpos_od, hd_eq j]; ring
          have hW_pos : 0 < ∑ i ∈ Finset.Icc idx0 idxJ, w i :=
            lt_of_lt_of_le hwk0
              (Finset.single_le_sum (fun i _ ↦ hw_nn i) (Finset.left_mem_Icc.mpr h0leJ))
          have hW_le : ∑ i ∈ Finset.Icc idx0 idxJ, w i ≤
              3 / 2 * periodicDistPlus β (σ p) (σ (cyc j)) + δ (σ p) / 2 := by
            have hd := dPlus_ge_max_of_pos hδ hβ01 hsep (σ.injective.ne (hcyc_ne j).symm)
            linarith [hW_eq, (le_max_right (δ (σ p)) (δ (σ (cyc j)))).trans hd.1]
          have hmass_le : ∑ i ∈ Finset.univ.filter (· ≤ j), v (σ (cyc i)) ≤
              ∑ t ∈ Finset.Icc idx0 idxJ, w t * a t := by
            let embI : Fin (n - 1) → Fin M := fun i ↦
              if hi : i ≤ j then ⟨2 * (mp i * n + (cyc i).val), by
                rw [hslot_eq i]; have : i.val ≤ j.val := hi
                calc 2 * (m * n + p.val + 1 + i.val) ≤ 2 * (m * n + p.val + 1 + j.val) := by omega
                  _ = 2 * (mp j * n + (cyc j).val) := by rw [hslot_eq j]
                  _ < M := hj_lt⟩
              else idx0
            have hinj : Set.InjOn embI (Finset.univ.filter (· ≤ j)) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
              have h1 : i₁ ≤ j := (Finset.mem_filter.mp hi₁).2
              have h2 : i₂ ≤ j := (Finset.mem_filter.mp hi₂).2
              have hv' : 2 * (mp i₁ * n + (cyc i₁).val) = 2 * (mp i₂ * n + (cyc i₂).val) := by
                have := congrArg Fin.val heq; simp only [embI, h1, h2,
                  ↓reduceDIte] at this; exact this
              rw [hslot_eq i₁, hslot_eq i₂] at hv'; exact Fin.ext (by omega)
            calc ∑ i ∈ Finset.univ.filter (· ≤ j), v (σ (cyc i))
                = ∑ i ∈ Finset.univ.filter (· ≤ j), w (embI i) * a (embI i) :=
                  Finset.sum_congr rfl fun i hi ↦ by
                    have h1 : i ≤ j := (Finset.mem_filter.mp hi).2
                    simp only [embI, h1, ↓reduceDIte, hw_ev, ha_ev, mul_div_cancel₀ _ (hδ _).ne']
              _ = ∑ t ∈ (Finset.univ.filter (· ≤ j)).image embI, w t * a t :=
                  (Finset.sum_image (f := fun t ↦ w t * a t) hinj).symm
              _ ≤ ∑ t ∈ Finset.Icc idx0 idxJ, w t * a t :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun i hi ↦ by
                    have h1 : i ≤ j := (Finset.mem_filter.mp hi).2
                    have hev : (embI i).val = 2 * (mp i * n + (cyc i).val) := by
                      simp only [embI, h1, ↓reduceDIte]
                    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def, hev]
                    dsimp [idx0, idxJ]; rw [hslot_eq i, hslot_eq j]; have : i.val ≤ j.val :=
                      h1; omega)
                    fun t _ _ ↦ mul_nonneg (hw_nn t) (ha_nn t)
          exact hmass_le.trans (((div_le_iff₀ hW_pos).mp
            (weightedAvg_le_weightedRightMax (a := a) hwk0 h0leJ)).trans
            ((mul_le_mul_of_nonneg_left hW_le (weightedRightMax_nonneg hw_nn ha_nn idx0)).trans_eq
              (mul_comm _ _)))
        have hsum_eq : ∑ s ∈ Finset.univ.erase (σ p), v s / periodicDistPlus β (σ p) s ^ 3 =
            ∑ j : Fin (n - 1), v (σ (cyc j)) / periodicDistPlus β (σ p) (σ (cyc j)) ^ 3 := by
          symm
          refine Finset.sum_bij (fun j _ ↦ σ (cyc j))
            (fun j _ ↦ Finset.mem_erase.mpr ⟨σ.injective.ne (hcyc_ne j), Finset.mem_univ _⟩)
            (fun _ _ _ _ heq ↦ hcyc_inj (σ.injective heq)) (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
          let q : Fin n := σ.symm s
          have hqp : q.val ≠ p.val := fun h ↦ by
            have hqs : σ q = s := Equiv.apply_symm_apply σ s
            exact (Finset.ne_of_mem_erase hs) (by rw [← hqs, Fin.ext h])
          let jv : ℕ := if p.val < q.val then q.val - p.val - 1 else q.val + n - p.val - 1
          have hj_lt : jv < n - 1 := by dsimp [jv]; split_ifs <;> omega
          refine ⟨⟨jv, hj_lt⟩, Finset.mem_univ _, ?_⟩
          rw [show cyc ⟨jv, hj_lt⟩ = q from Fin.ext (by
            rw [hmod_c]; dsimp [jv]; split_ifs <;> omega), Equiv.apply_symm_apply]
        have hab := abel_inv_cube_prefix_bound (hδ (σ p)) (weightedRightMax_nonneg hw_nn ha_nn idx0)
          (fun j ↦ (le_max_left _ _).trans
            (dPlus_ge_max_of_pos hδ hβ01 hsep (σ.injective.ne (hcyc_ne j).symm)).1)
          hd_mono hpref
        change H (σ p) ≤ (11 / 4 : ℝ) * weightedRightMax w a idx0
        dsimp [H]; rw [hsum_eq]
        exact (mul_le_mul_of_nonneg_left hab (sq_nonneg (δ (σ p)))).trans_eq
          (by field_simp [(hδ (σ p)).ne'])
      have htot : ((K : ℝ) - 1) * LHS ≤
          (121 / 16 : ℝ) * ∑ idx : Fin M, w idx * weightedRightMax w a idx ^ 2 := by
        have hL_eq : ((K : ℝ) - 1) * LHS =
            ∑ m ∈ Finset.range (K - 1), ∑ p : Fin n, δ (σ p) * H (σ p) ^ 2 := by
          have hinner : ∑ p : Fin n, δ (σ p) * H (σ p) ^ 2 = LHS :=
            Equiv.sum_comp σ (fun r ↦ δ r * H r ^ 2)
          simp only [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        rw [hL_eq]
        let Pset : Finset (ℕ × Fin n) := Finset.range (K - 1) ×ˢ (Finset.univ : Finset (Fin n))
        let fIdx : ℕ × Fin n → Fin M := fun mp ↦
          if h : 2 * (mp.1 * n + mp.2.val) < M then ⟨2 * (mp.1 * n + mp.2.val), h⟩
          else ⟨0, Nat.mul_pos two_pos (Nat.mul_pos (by omega) hn_pos)⟩
        have hlt_M : ∀ mp ∈ Pset, 2 * (mp.1 * n + mp.2.val) < M := fun mp hmp ↦ by
          have hm := Finset.mem_range.mp (Finset.mem_product.mp hmp).1
          dsimp [M]; have : mp.1 * n + mp.2.val < (mp.1 + 1) * n := by nlinarith [mp.2.isLt]
          have : (mp.1 + 1) * n ≤ K * n := Nat.mul_le_mul_right n (by omega); omega
        have hinj : Set.InjOn fIdx (Pset : Set (ℕ × Fin n)) := fun mp₁ h₁ mp₂ h₂ heq ↦ by
          have hv' : mp₁.1 * n + mp₁.2.val = mp₂.1 * n + mp₂.2.val := by
            have := congrArg Fin.val heq
            simp only [fIdx, hlt_M mp₁ h₁, hlt_M mp₂ h₂, ↓reduceDIte] at this; omega
          exact Prod.ext (by rw [← hdiv_s mp₁.1 mp₁.2, ← hdiv_s mp₂.1 mp₂.2, hv'])
            (Fin.ext (by rw [← hmod_s mp₁.1 mp₁.2, ← hmod_s mp₂.1 mp₂.2, hv']))
        calc ∑ m ∈ Finset.range (K - 1), ∑ p : Fin n, δ (σ p) * H (σ p) ^ 2
            ≤ ∑ mp ∈ Pset,
                (121 / 16 : ℝ) * (w (fIdx mp) * weightedRightMax w a (fIdx mp) ^ 2) := by
              rw [Finset.sum_product]
              refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun p _ ↦ ?_
              have hlt := hlt_M (m, p) (Finset.mem_product.mpr ⟨hm, Finset.mem_univ p⟩)
              have hH_nn : 0 ≤ H (σ p) := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun s hs ↦
                div_nonneg (hv s) (pow_nonneg (lt_of_lt_of_le (hδ _) ((le_max_left _ _).trans
                  (dPlus_ge_max_of_pos hδ hβ01 hsep (Finset.ne_of_mem_erase hs).symm).1)).le 3))
              simp only [fIdx, hlt, ↓reduceDIte, hw_ev m p hlt]
              have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH_nn (hH_le m hm p hlt) 2)
                (hδ (σ p)).le
              linarith [show δ (σ p) * ((11 / 4 : ℝ) * weightedRightMax w a ⟨2 * (m * n +
                p.val), hlt⟩) ^ 2 =
                (121 / 16 : ℝ) * (δ (σ p) * weightedRightMax w a ⟨2 * (m * n +
                  p.val), hlt⟩ ^ 2) by ring]
          _ = (121 / 16 : ℝ) * ∑ idx ∈ Pset.image fIdx,
                w idx * weightedRightMax w a idx ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_image (f :=
                fun idx ↦ w idx * weightedRightMax w a idx ^ 2) hinj]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) fun idx _ _ ↦ mul_nonneg (hw_nn idx) (sq_nonneg _))
                (by norm_num)
      have hmax := sum_weightedRightMax_sq_le hw_nn ha_nn
      rw [hL2] at hmax
      linarith [mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 121 / 16)]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (max 2 (LHS / ε))
    have hK2 : 2 ≤ K := Nat.le_of_lt (by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hK))
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have h1 := div_le_div_of_nonneg_right (hK_bound K hK2) hK_pos.le
    have hL_split : ((K : ℝ) - 1) * LHS / K = LHS - LHS / K := by field_simp [hK_pos.ne']
    have hR_simp : (121 / 4 : ℝ) * (K : ℝ) * V2 / K = (121 / 4 : ℝ) * V2 := by
      field_simp [hK_pos.ne']
    have herr : LHS / K ≤ ε := by
      rw [div_le_iff₀ hK_pos]
      exact ((div_le_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hK).le).trans_eq (mul_comm _ _)
    linarith

/-- Periodic cubic-kernel quadratic bound:
$\sum_{r \ne s} a_r a_s (\delta_r^2 + \delta_s^2) (d^+(r, s)^{-3} + d^-(r, s)^{-3}) \le
22 \sum_r \delta_r^{-1} a_r^2$. -/
theorem periodic_cubic_quad_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β δ : ι → ℝ} (hδ : ∀ r, 0 < δ r) (hβ : ∀ r, δ r / 2 ≤ β r ∧ β r ≤ 1 - δ r / 2)
    (hsep : ∀ ⦃r s : ι⦄, r ≠ s → max (δ r) (δ s) ≤ Real.distInt (β r - β s))
    {a : ι → ℝ} (ha : ∀ r, 0 ≤ a r) :
    ∑ r : ι, ∑ s ∈ Finset.univ.erase r,
        a r * a s * (δ r ^ 2 + δ s ^ 2) * ((periodicDistPlus β r s ^ 3)⁻¹ +
          (periodicDistMinus β r s ^ 3)⁻¹) ≤
      22 * ∑ r : ι, (δ r)⁻¹ * a r ^ 2 := by
  have hone : ∀ (β' : ι → ℝ), (∀ r, δ r / 2 ≤ β' r ∧ β' r ≤ 1 - δ r / 2) →
      (∀ ⦃r s : ι⦄, r ≠ s → max (δ r) (δ s) ≤ Real.distInt (β' r - β' s)) →
      ∑ r : ι, ∑ s ∈ Finset.univ.erase r, a r * a s * δ r ^ 2 / periodicDistPlus β' r s ^ 3 ≤
        (11 / 2 : ℝ) * ∑ r : ι, (δ r)⁻¹ * a r ^ 2 := fun β' hβ' hsep' ↦ by
    have hrw : ∑ r : ι, ∑ s ∈ Finset.univ.erase r,
      a r * a s * δ r ^ 2 / periodicDistPlus β' r s ^ 3 =
        ∑ r : ι, (Real.sqrt (δ r)⁻¹ * a r) *
          (Real.sqrt (δ r) * (δ r ^ 2 * ∑ s ∈ Finset.univ.erase r,
            a s / periodicDistPlus β' r s ^ 3)) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsq : Real.sqrt (δ r)⁻¹ * Real.sqrt (δ r) = 1 := by
          rw [← Real.sqrt_mul (inv_nonneg.mpr (hδ r).le), inv_mul_cancel₀ (hδ r).ne', Real.sqrt_one]
        calc a r * a s * δ r ^ 2 / periodicDistPlus β' r s ^ 3
            = (Real.sqrt (δ r)⁻¹ * Real.sqrt (δ r)) *
                (a r * a s * δ r ^ 2 / periodicDistPlus β' r s ^ 3) := by
                rw [hsq, one_mul]
          _ = _ := by ring
    rw [hrw]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun r ↦ Real.sqrt (δ r)⁻¹ * a r)
      (fun r ↦ Real.sqrt (δ r) * (δ r ^ 2 * ∑ s ∈ Finset.univ.erase r,
        a s / periodicDistPlus β' r s ^ 3))
    have hA : ∑ r : ι, (Real.sqrt (δ r)⁻¹ * a r) ^ 2 = ∑ r : ι, (δ r)⁻¹ * a r ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hδ r).le)]
    have hB : ∑ r : ι, (Real.sqrt (δ r) *
          (δ r ^ 2 * ∑ s ∈ Finset.univ.erase r, a s / periodicDistPlus β' r s ^ 3)) ^ 2 ≤
        (121 / 4 : ℝ) * ∑ r : ι, (δ r)⁻¹ * a r ^ 2 := by
      have heq : ∑ r : ι, (Real.sqrt (δ r) *
            (δ r ^ 2 * ∑ s ∈ Finset.univ.erase r, a s / periodicDistPlus β' r s ^ 3)) ^ 2 =
          ∑ r : ι, δ r * (δ r ^ 2 * ∑ s ∈ Finset.univ.erase r,
            a s / periodicDistPlus β' r s ^ 3) ^ 2 :=
        Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, Real.sq_sqrt (hδ r).le]
      rw [heq]; exact periodic_dPlus_cubic_l2_bound hδ hβ' hsep' ha
    have hS_nn : 0 ≤ ∑ r : ι, (δ r)⁻¹ * a r ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (inv_nonneg.mpr (hδ r).le) (sq_nonneg _)
    have hsq : (∑ r : ι, (Real.sqrt (δ r)⁻¹ * a r) *
          (Real.sqrt (δ r) * (δ r ^ 2 * ∑ s ∈ Finset.univ.erase r,
            a s / periodicDistPlus β' r s ^ 3))) ^ 2 ≤
        ((11 / 2 : ℝ) * ∑ r : ι, (δ r)⁻¹ * a r ^ 2) ^ 2 :=
      hcs.trans (by rw [hA]; exact (mul_le_mul_of_nonneg_left hB hS_nn).trans_eq (by ring))
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
  have h1 := hone β hβ hsep
  have h2 := hone (fun i ↦ 1 - β i) (fun r ↦ ⟨by linarith [(hβ r).2], by linarith [(hβ r).1]⟩)
    (fun r s hrs ↦ by rw [show (1 - β r) - (1 - β s) =
      -(β r - β s) by ring, Real.distInt_neg]; exact hsep hrs)
  have hswap : ∀ f : ι → ι → ℝ, ∑ r : ι, ∑ s ∈ Finset.univ.erase r, f r s =
      ∑ s : ι, ∑ r ∈ Finset.univ.erase s, f r s := fun f ↦ by
    trans ∑ r : ι, ∑ s : ι, if s ≠ r then f r s else 0
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_filter]; congr 1; ext s; simp [Finset.mem_erase]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_filter]; congr 1; ext r; simp [Finset.mem_erase, ne_comm]
  have hd_swap : ∀ {r s : ι}, r ≠ s →
    periodicDistPlus β s r = periodicDistMinus β r s ∧
      periodicDistMinus β s r = periodicDistPlus β r s := by
    intro r s hrs
    have hne : β r ≠ β s := fun heq ↦ by
      have h1' := hsep hrs; rw [heq, sub_self, Real.distInt_zero] at h1'
      linarith [hδ r, le_max_left (δ r) (δ s)]
    unfold periodicDistMinus periodicDistPlus; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨by simp [show ¬ (β s < β r) by linarith, show ¬ (1 - β r < 1 - β s) by linarith]; ring,
        by simp [hlt, show 1 - β s < 1 - β r by linarith]⟩
    · exact ⟨by simp [hgt, show 1 - β r < 1 - β s by linarith],
        by simp [show ¬ (β r < β s) by linarith, show ¬ (1 - β s < 1 - β r) by linarith]; ring⟩
  have hsym : ∑ r : ι, ∑ s ∈ Finset.univ.erase r,
        a r * a s * (δ r ^ 2 + δ s ^ 2) * ((periodicDistPlus β r s ^ 3)⁻¹ +
          (periodicDistMinus β r s ^ 3)⁻¹) =
      2 * (∑ r : ι, ∑ s ∈ Finset.univ.erase r, a r * a s * δ r ^ 2 / periodicDistPlus β r s ^ 3 +
        ∑ r : ι, ∑ s ∈ Finset.univ.erase r, a r * a s * δ r ^ 2 / periodicDistMinus β r s ^ 3) := by
    have hsp : ∑ r : ι, ∑ s ∈ Finset.univ.erase r,
          a r * a s * (δ r ^ 2 + δ s ^ 2) * ((periodicDistPlus β r s ^ 3)⁻¹ +
            (periodicDistMinus β r s ^ 3)⁻¹) =
        ∑ r : ι, ∑ s ∈ Finset.univ.erase r, a r * a s * δ r ^ 2 / periodicDistPlus β r s ^ 3 +
        ∑ r : ι, ∑ s ∈ Finset.univ.erase r, a r * a s * δ r ^ 2 / periodicDistMinus β r s ^ 3 +
        ∑ r : ι, ∑ s ∈ Finset.univ.erase r, a r * a s * δ s ^ 2 / periodicDistPlus β r s ^ 3 +
        ∑ r : ι, ∑ s ∈ Finset.univ.erase r, a r * a s * δ s ^ 2 / periodicDistMinus β r s ^ 3 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [div_eq_mul_inv]; ring
    have he3 : ∑ r : ι, ∑ s ∈ Finset.univ.erase r,
      a r * a s * δ s ^ 2 / periodicDistPlus β r s ^ 3 =
        ∑ s : ι, ∑ r ∈ Finset.univ.erase s, a s * a r * δ s ^ 2 / periodicDistMinus β s r ^ 3 := by
      rw [hswap]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r hr ↦ by
        rw [(hd_swap (Finset.ne_of_mem_erase hr)).2]; ring
    have he4 : ∑ r : ι, ∑ s ∈ Finset.univ.erase r,
      a r * a s * δ s ^ 2 / periodicDistMinus β r s ^ 3 =
        ∑ s : ι, ∑ r ∈ Finset.univ.erase s, a s * a r * δ s ^ 2 / periodicDistPlus β s r ^ 3 := by
      rw [hswap]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r hr ↦ by
        rw [(hd_swap (Finset.ne_of_mem_erase hr)).1]; ring
    rw [hsp, he3, he4]; ring
  rw [hsym]; change 2 * (_ + ∑ r : ι, ∑ s ∈ Finset.univ.erase r,
    a r * a s * δ r ^ 2 / periodicDistPlus (fun i ↦ 1 - β i) r s ^ 3) ≤ _; linarith

/-! ### 3. Weighted Farey Cosecant Hilbert Inequality and Weighted Farey Large Sieve -/

/-- Midpoint convexity and error bounds for $(\sin(\pi \Delta))^{-1}$ on $(0, 1)$. -/
theorem csc_midpoint_bounds {Δ η : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hp0 : 0 < Δ + η) (hp1 : Δ + η < 1) (hm0 : 0 < Δ - η) (hm1 : Δ - η < 1) :
    0 ≤ ((Real.sin (Real.pi * (Δ + η)))⁻¹ + (Real.sin (Real.pi * (Δ - η)))⁻¹) / 2 -
        (Real.sin (Real.pi * Δ))⁻¹ ∧
      ((Real.sin (Real.pi * (Δ + η)))⁻¹ + (Real.sin (Real.pi * (Δ - η)))⁻¹) / 2 -
        (Real.sin (Real.pi * Δ))⁻¹ ≤
      (Real.pi * Δ)⁻¹ * (η ^ 2 / (Δ ^ 2 - η ^ 2)) +
        (Real.pi * (1 - Δ))⁻¹ * (η ^ 2 / ((1 - Δ) ^ 2 - η ^ 2)) +
        Real.pi ^ 2 / 2 * η ^ 2 := by
  have hsin_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * x) := fun x hx ↦
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hlin : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.pi * t) Real.pi x := fun x ↦ by
    simpa using (hasDerivAt_id' x).const_mul Real.pi
  have hsin_d : ∀ x : ℝ,
      HasDerivAt (fun t ↦ Real.sin (Real.pi * t)) (Real.cos (Real.pi * x) * Real.pi) x :=
    fun x ↦ (Real.hasDerivAt_sin (Real.pi * x)).comp x (hlin x)
  have hcos_d : ∀ x : ℝ,
      HasDerivAt (fun t ↦ Real.cos (Real.pi * t)) (-Real.sin (Real.pi * x) * Real.pi) x :=
    fun x ↦ (Real.hasDerivAt_cos (Real.pi * x)).comp x (hlin x)
  have hcsc_d1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (Real.sin (Real.pi * t))⁻¹)
        (-Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 2) x := fun x hx ↦ by
    convert (hsin_d x).inv (hsin_pos x hx).ne' using 1; ring
  have hcsc_d2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ -Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2)
        (Real.pi ^ 2 * (1 + Real.cos (Real.pi * x) ^ 2) / Real.sin (Real.pi * x) ^ 3) x :=
    fun x hx ↦ by
      have hsn := (hsin_pos x hx).ne'
      have hc : HasDerivAt (fun t ↦ -Real.pi * Real.cos (Real.pi * t))
          (Real.pi ^ 2 * Real.sin (Real.pi * x)) x := by
        convert (hcos_d x).const_mul (-Real.pi) using 1; ring
      have hs2 : HasDerivAt (fun t ↦ Real.sin (Real.pi * t) ^ 2)
          (2 * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x)) x := by
        convert (hsin_d x).pow 2 using 1; ring
      convert hc.div hs2 (pow_ne_zero 2 hsn) using 1
      have hpy := Real.sin_sq_add_cos_sq (Real.pi * x); field_simp [hsn]; nlinarith
  have hconv1 : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (fun x ↦ (Real.sin (Real.pi * x))⁻¹) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioo 0 1)
      (fun x hx ↦ (hcsc_d1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hcsc_d1 x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioo]
    refine (monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun x hx ↦ (hcsc_d2 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hcsc_d2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_).congr (fun x hx ↦ (hcsc_d1 x hx).deriv.symm)
    rw [interior_Ioo] at hx; rw [(hcsc_d2 x hx).deriv]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (Real.cos (Real.pi * x))]))
      (pow_nonneg (hsin_pos x hx).le 3)
  have hineq_u : ∀ u : ℝ, 0 < u → u ≤ Real.pi / 2 →
      (1 + Real.cos u ^ 2) / Real.sin u ^ 3 - 2 / u ^ 3 ≤ 1 := fun u hu0 hu1 ↦ by
    have hu_hi : u ≤ 1.5708 := by linarith [Real.pi_lt_d4]
    have h1 : (0.588 : ℝ) ≤ 1 - u ^ 2 / 6 := by nlinarith
    have hs_pos : 0 < u - u ^ 3 / 6 := by
      have : u - u ^ 3 / 6 = u * (1 - u ^ 2 / 6) := by ring
      rw [this]; exact mul_pos hu0 (by linarith)
    have hsin_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu0
    have hsin_le : Real.sin u ≤ 1 := Real.sin_le_one u
    set s := u - u ^ 3 / 6
    have hdec : (1 + Real.cos u ^ 2) / Real.sin u ^ 3 ≤ 2 / s ^ 3 - 1 / s := by
      have hsn : 0 < Real.sin u := hs_pos.trans hsin_gt
      have hrw : (1 + Real.cos u ^ 2) / Real.sin u ^ 3 = 2 / Real.sin u ^ 3 - 1 / Real.sin u := by
        have := Real.sin_sq_add_cos_sq u; field_simp [hsn.ne']; linarith
      rw [hrw]
      have hdiff : (2 / s ^ 3 - 1 / s) - (2 / Real.sin u ^ 3 - 1 / Real.sin u) =
          (Real.sin u - s) * (2 * (Real.sin u ^ 2 + Real.sin u * s + s ^ 2) -
            s ^ 2 * Real.sin u ^ 2) / (s ^ 3 * Real.sin u ^ 3) := by
        field_simp [hs_pos.ne', hsn.ne']; ring
      have hsin_sq_le : Real.sin u ^ 2 ≤ 1 := by nlinarith
      have hnum : 0 ≤ (Real.sin u - s) * (2 * (Real.sin u ^ 2 + Real.sin u * s + s ^ 2) -
          s ^ 2 * Real.sin u ^ 2) := by
        have : s ^ 2 * Real.sin u ^ 2 ≤ s ^ 2 := mul_le_of_le_one_right (sq_nonneg s) hsin_sq_le
        exact mul_nonneg (by linarith) (by nlinarith)
      linarith [hdiff ▸ div_nonneg hnum (by positivity)]
    have hpoly : 2 / s ^ 3 - 1 / s - 2 / u ^ 3 ≤ 1 := by
      have h2 : s = u * (1 - u ^ 2 / 6) := by dsimp [s]; ring
      have hnz : 1 - u ^ 2 / 6 ≠ 0 := by linarith
      have hnz6 : 6 - u ^ 2 ≠ 0 := by linarith
      have h3 : 2 / s ^ 3 - 1 / s - 2 / u ^ 3 =
          u * (9 - u ^ 2) / (54 * (1 - u ^ 2 / 6) ^ 3) := by
        rw [h2]; field_simp [hu0.ne', hnz, hnz6]; ring
      rw [h3, div_le_iff₀ (by positivity)]
      have hc : (0.588 : ℝ) ^ 3 ≤ (1 - u ^ 2 / 6) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      have hcub : u * (9 - u ^ 2) ≤ 10.4 := by nlinarith [sq_nonneg (u - 1.5708)]
      nlinarith
    linarith
  let f₂ : ℝ → ℝ := fun x ↦
    (Real.pi * x)⁻¹ + (Real.pi * (1 - x))⁻¹ + Real.pi ^ 2 / 2 * x ^ 2 - (Real.sin (Real.pi * x))⁻¹
  let g₂ : ℝ → ℝ := fun x ↦
    -(Real.pi * x ^ 2)⁻¹ + (Real.pi * (1 - x) ^ 2)⁻¹ + Real.pi ^ 2 * x +
      Real.pi * Real.cos (Real.pi * x) / Real.sin (Real.pi * x) ^ 2
  have hf₂_d1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f₂ (g₂ x) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'; have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun t ↦ (Real.pi * t)⁻¹) (-(Real.pi * x ^ 2)⁻¹) x := by
      convert (hlin x).inv (mul_ne_zero Real.pi_ne_zero hx0) using 1
      field_simp [Real.pi_ne_zero, hx0]
    have h1m : HasDerivAt (fun t ↦ Real.pi * (1 - t)) (-Real.pi) x := by
      convert ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).const_mul Real.pi using 1; ring
    have h2 : HasDerivAt (fun t ↦ (Real.pi * (1 - t))⁻¹) ((Real.pi * (1 - x) ^ 2)⁻¹) x := by
      convert h1m.inv (mul_ne_zero Real.pi_ne_zero hx1) using 1
      field_simp [Real.pi_ne_zero, hx1]
    have h3 : HasDerivAt (fun t ↦ Real.pi ^ 2 / 2 * t ^ 2) (Real.pi ^ 2 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (Real.pi ^ 2 / 2)) using 1; ring
    convert ((h1.add h2).add h3).sub (hcsc_d1 x hx) using 1; dsimp [g₂]; ring
  have hf₂_d2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g₂
      (2 / (Real.pi * x ^ 3) + 2 / (Real.pi * (1 - x) ^ 3) + Real.pi ^ 2 -
        Real.pi ^ 2 * (1 + Real.cos (Real.pi * x) ^ 2) / Real.sin (Real.pi * x) ^ 3) x :=
    fun x hx ↦ by
      have hx0 : x ≠ 0 := hx.1.ne'; have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
      have h1 : HasDerivAt (fun t ↦ -(Real.pi * t ^ 2)⁻¹) (2 / (Real.pi * x ^ 3)) x := by
        convert (((hasDerivAt_pow 2 x).const_mul Real.pi).inv
          (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hx0))).neg using 1
        field_simp [Real.pi_ne_zero, hx0]; ring
      have h1m2 : HasDerivAt (fun t ↦ Real.pi * (1 - t) ^ 2) (-2 * Real.pi * (1 - x)) x := by
        convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).pow 2).const_mul
          Real.pi using 1
        simp only [Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
      have h2 : HasDerivAt (fun t ↦ (Real.pi * (1 - t) ^ 2)⁻¹)
          (2 / (Real.pi * (1 - x) ^ 3)) x := by
        convert h1m2.inv (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hx1)) using 1
        field_simp [Real.pi_ne_zero, hx1]
      have h3 : HasDerivAt (fun t ↦ Real.pi ^ 2 * t) (Real.pi ^ 2) x := by
        simpa using (hasDerivAt_id' x).const_mul (Real.pi ^ 2)
      have h4 : HasDerivAt (fun t ↦ Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2)
          (-(Real.pi ^ 2 * (1 + Real.cos (Real.pi * x) ^ 2) / Real.sin (Real.pi * x) ^ 3)) x := by
        convert (hcsc_d2 x hx).neg using 1; ext t; simp only [Pi.neg_apply]; ring
      convert ((h1.add h2).add h3).add h4 using 1
  have hconv2 : ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) f₂ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioo 0 1)
      (fun x hx ↦ (hf₂_d1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf₂_d1 x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    rw [interior_Ioo]
    refine (monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun x hx ↦ (hf₂_d2 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hf₂_d2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_).congr (fun x hx ↦ (hf₂_d1 x hx).deriv.symm)
    rw [interior_Ioo] at hx; rw [(hf₂_d2 x hx).deriv]
    have hpi_pos := Real.pi_pos
    rcases le_total x (1 / 2) with hle | hge
    · have h1 := hineq_u (Real.pi * x) (mul_pos hpi_pos hx.1) (by nlinarith)
      have hpos2 : 0 ≤ 2 / (Real.pi * (1 - x) ^ 3) :=
        div_nonneg (by norm_num) (mul_nonneg hpi_pos.le (pow_nonneg (by linarith [hx.2]) 3))
      have hscale : Real.pi ^ 2 * ((1 + Real.cos (Real.pi * x) ^ 2) / Real.sin (Real.pi * x) ^ 3 -
          2 / (Real.pi * x) ^ 3) ≤ Real.pi ^ 2 := by nlinarith
      have hrew : Real.pi ^ 2 * (2 / (Real.pi * x) ^ 3) = 2 / (Real.pi * x ^ 3) := by
        field_simp [hpi_pos.ne', hx.1.ne']
      linarith [show Real.pi ^ 2 * ((1 + Real.cos (Real.pi * x) ^ 2) / Real.sin (Real.pi * x) ^ 3 -
        2 / (Real.pi * x) ^ 3) = Real.pi ^ 2 * (1 + Real.cos (Real.pi * x) ^ 2) /
        Real.sin (Real.pi * x) ^ 3 - 2 / (Real.pi * x ^ 3) by rw [mul_sub, hrew]; ring]
    · have h1 := hineq_u (Real.pi * (1 - x)) (mul_pos hpi_pos (by linarith [hx.2])) (by nlinarith)
      have hsin_eq : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
        rw [mul_sub, mul_one, Real.sin_pi_sub]
      have hcos_eq : Real.cos (Real.pi * (1 - x)) ^ 2 = Real.cos (Real.pi * x) ^ 2 := by
        rw [mul_sub, mul_one, Real.cos_pi_sub, neg_sq]
      rw [hsin_eq, hcos_eq] at h1
      have hpos1 : 0 ≤ 2 / (Real.pi * x ^ 3) := by positivity
      have hrew : Real.pi ^ 2 * (2 / (Real.pi * (1 - x)) ^ 3) = 2 / (Real.pi * (1 - x) ^ 3) := by
        field_simp [hpi_pos.ne', (show 1 - x ≠ 0 by linarith [hx.2])]
      have hscale : Real.pi ^ 2 * ((1 + Real.cos (Real.pi * x) ^ 2) / Real.sin (Real.pi * x) ^ 3 -
          2 / (Real.pi * (1 - x)) ^ 3) ≤ Real.pi ^ 2 := by nlinarith
      linarith [show Real.pi ^ 2 * ((1 + Real.cos (Real.pi * x) ^ 2) / Real.sin (Real.pi * x) ^ 3 -
        2 / (Real.pi * (1 - x)) ^ 3) = Real.pi ^ 2 * (1 + Real.cos (Real.pi * x) ^ 2) /
        Real.sin (Real.pi * x) ^ 3 - 2 / (Real.pi * (1 - x) ^ 3) by rw [mul_sub, hrew]; ring]
  have hmid : (1 / 2 : ℝ) • (Δ + η) + (1 / 2 : ℝ) • (Δ - η) = Δ := by simp; ring
  have hc1 := hconv1.2 ⟨hp0, hp1⟩ ⟨hm0, hm1⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hc2 := hconv2.2 ⟨hp0, hp1⟩ ⟨hm0, hm1⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hc1 hc2; simp only [smul_eq_mul] at hc1 hc2
  refine ⟨by linarith, ?_⟩
  have halg1 : ((Real.pi * (Δ + η))⁻¹ + (Real.pi * (Δ - η))⁻¹) / 2 - (Real.pi * Δ)⁻¹ =
      (Real.pi * Δ)⁻¹ * (η ^ 2 / (Δ ^ 2 - η ^ 2)) := by
    have h1 : Δ ^ 2 - η ^ 2 ≠ 0 := by nlinarith
    field_simp [Real.pi_ne_zero, hΔ0.ne', hp0.ne', hm0.ne', h1]; ring
  have halg2 : ((Real.pi * (1 - (Δ + η)))⁻¹ + (Real.pi * (1 - (Δ - η)))⁻¹) / 2 -
      (Real.pi * (1 - Δ))⁻¹ = (Real.pi * (1 - Δ))⁻¹ * (η ^ 2 / ((1 - Δ) ^ 2 - η ^ 2)) := by
    have h1 : (1 - Δ) ^ 2 - η ^ 2 ≠ 0 := by nlinarith
    field_simp [Real.pi_ne_zero, (show 1 - Δ ≠ 0 by linarith),
      (show 1 - (Δ + η) ≠ 0 by linarith), (show 1 - (Δ - η) ≠ 0 by linarith), h1]; ring
  dsimp [f₂] at hc2; linarith

/-- Exact zeroth, second, and fourth moment identities on symmetric integer intervals $[-L, L]$. -/
theorem sum_Icc_int_moments (L : ℕ) :
    ((Finset.Icc (-(L : ℤ)) (L : ℤ)).card : ℝ) = 2 * (L : ℝ) + 1 ∧
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (k : ℝ)) = 0 ∧
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (k : ℝ) ^ 3) = 0 ∧
      (∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (k : ℝ) ^ 2) =
        (L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 3 := by
  have hcard : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
    rw [Int.card_Icc]; omega
  have hodd : ∀ d : ℕ, Odd d → ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (k : ℝ) ^ d = 0 := by
    intro d hd
    have hneg : ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (k : ℝ) ^ d =
        ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (-(k : ℝ)) ^ d :=
      Finset.sum_equiv (Equiv.neg ℤ)
        (fun k ↦ by simp only [Equiv.neg_apply, Finset.mem_Icc]; omega)
        (fun k _ ↦ by simp only [Equiv.neg_apply, Int.cast_neg, neg_neg])
    have h2 : ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (-(k : ℝ)) ^ d =
        -∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (k : ℝ) ^ d := by
      simp_rw [hd.neg_pow, Finset.sum_neg_distrib]
    linarith
  refine ⟨by exact_mod_cast hcard, by simpa using hodd 1 odd_one, hodd 3 ⟨1, rfl⟩, ?_⟩
  clear hcard hodd
  induction L with
  | zero => simp
  | succ L ih =>
    have hset : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
        insert (-((L + 1 : ℕ) : ℤ)) (insert ((L + 1 : ℕ) : ℤ) (Finset.Icc (-(L : ℤ)) (L : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    push_cast; ring

/-- Explicit second and fourth moment bounds for equispaced smoothing grids. -/
theorem grid_moment_bounds {η δ : ℝ} {L : ℕ} (hη : 0 < η) (hδ : 0 < δ)
    (hLge : 350 ≤ L) (hLhi : 2 * (L : ℝ) * η ≤ (7 / 10 : ℝ) * δ) :
    (2 * (L : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ((k : ℝ) * η / ((7 / 10 : ℝ) * δ)) ^ 2 ≤ 117 / 1400 ∧
      (2 * (L : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ((k : ℝ) * η / ((7 / 10 : ℝ) * δ)) ^ 4 ≤ 117 / 5600 := by
  have hM : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
  have hL : (350 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLge
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have h7δ : (0 : ℝ) < (7 / 10 : ℝ) * δ := by positivity
  have hm2 : (2 * (L : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      ((k : ℝ) * η / ((7 / 10 : ℝ) * δ)) ^ 2 ≤ 117 / 1400 := by
    have hfac : ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ((k : ℝ) * η / ((7 / 10 : ℝ) * δ)) ^ 2 =
        (η / ((7 / 10 : ℝ) * δ)) ^ 2 * ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (k : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, (sum_Icc_int_moments L).2.2.2]
    have hrat : η / ((7 / 10 : ℝ) * δ) ≤ (2 * (L : ℝ))⁻¹ := by
      rw [div_le_iff₀ h7δ, inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    have hsq : (η / ((7 / 10 : ℝ) * δ)) ^ 2 ≤ ((2 * (L : ℝ))⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hrat 2
    have hcan : (2 * (L : ℝ) + 1)⁻¹ * (((2 * (L : ℝ))⁻¹) ^ 2 *
        ((L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 3)) =
        ((L : ℝ) + 1) / (12 * (L : ℝ)) := by
      field_simp [hM.ne', hLpos.ne']; ring
    calc _ ≤ (2 * (L : ℝ) + 1)⁻¹ * (((2 * (L : ℝ))⁻¹) ^ 2 *
            ((L : ℝ) * ((L : ℝ) + 1) * (2 * (L : ℝ) + 1) / 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (by positivity))
            (inv_nonneg.mpr hM.le)
      _ = ((L : ℝ) + 1) / (12 * (L : ℝ)) := hcan
      _ ≤ 117 / 1400 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨hm2, ?_⟩
  have hle : ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ((k : ℝ) * η / ((7 / 10 : ℝ) * δ)) ^ 4 ≤
      (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ((k : ℝ) * η / ((7 / 10 : ℝ) * δ)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have habs : |(k : ℝ) * η / ((7 / 10 : ℝ) * δ)| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hη, abs_of_pos h7δ, div_le_iff₀ h7δ]
      have hk_abs : |(k : ℝ)| ≤ (L : ℝ) := by
        have : |k| ≤ (L : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
        exact_mod_cast this
      nlinarith
    have hsq : ((k : ℝ) * η / ((7 / 10 : ℝ) * δ)) ^ 2 ≤ 1 / 4 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at h2; linarith
    nlinarith [sq_nonneg ((k : ℝ) * η / ((7 / 10 : ℝ) * δ))]
  calc _ ≤ (1 / 4 : ℝ) * ((2 * (L : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ((k : ℝ) * η / ((7 / 10 : ℝ) * δ)) ^ 2) := by
        rw [← mul_assoc, mul_comm (1 / 4 : ℝ), mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM.le)
    _ ≤ (1 / 4 : ℝ) * (117 / 1400) := by linarith
    _ = 117 / 5600 := by norm_num

/-- Explicit quartic remainder bound for $e^2 / (D^2 - e^2)$ when $|e| \le \frac{7}{10} D$. -/
theorem sq_div_sub_sq_bound {D e : ℝ} (hD : 0 < D) (heD : |e| ≤ (7 / 10 : ℝ) * D) :
    (Real.pi * D)⁻¹ * (e ^ 2 / (D ^ 2 - e ^ 2)) ≤
      (Real.pi)⁻¹ * (D ^ 3)⁻¹ * e ^ 2 +
        (100 / 51 : ℝ) * (Real.pi)⁻¹ * (D ^ 3)⁻¹ * (e ^ 4 / D ^ 2) := by
  have he2 : e ^ 2 ≤ (49 / 100 : ℝ) * D ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg e) heD 2; rw [sq_abs] at this; linarith
  have hden : 0 < D ^ 2 - e ^ 2 := by nlinarith
  have h1 : e ^ 2 / (D ^ 2 - e ^ 2) ≤ e ^ 2 / D ^ 2 + (100 / 51 : ℝ) * (e ^ 4 / D ^ 4) := by
    rw [div_le_iff₀ hden]
    have hrw : (e ^ 2 / D ^ 2 + (100 / 51 : ℝ) * (e ^ 4 / D ^ 4)) * (D ^ 2 - e ^ 2) - e ^ 2 =
        e ^ 4 / (51 * D ^ 4) * (100 * (D ^ 2 - e ^ 2) - 51 * D ^ 2) := by
      field_simp [hD.ne']; ring
    have hnn : 0 ≤ e ^ 4 / (51 * D ^ 4) * (100 * (D ^ 2 - e ^ 2) - 51 * D ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le hD.le))
  refine h2.trans_eq ?_; field_simp [Real.pi_ne_zero, hD.ne']



/-- Definitional unfolding lemma for `weightedRightMax`. -/
theorem weightedRightMax_def {M : ℕ} (w a : Fin M → ℝ) (k : Fin M) :
    weightedRightMax w a k =
      if 0 < w k then
        ((Finset.univ.filter (k ≤ ·)).image
          (fun j : Fin M ↦ (∑ i ∈ Finset.Icc k j, w i * a i) / (∑ i ∈ Finset.Icc k j, w i))).max'
          (Finset.Nonempty.image ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩ _)
      else 0 := by
  rfl

/-- Definitional unfolding lemma for `periodicDistPlus`. -/
theorem periodicDistPlus_def {ι : Type*} (β : ι → ℝ) (r s : ι) :
    periodicDistPlus β r s = if β r < β s then β s - β r else β s + 1 - β r := by
  rfl

/-- Definitional unfolding lemma for `periodicDistMinus`. -/
theorem periodicDistMinus_def {ι : Type*} (β : ι → ℝ) (r s : ι) :
    periodicDistMinus β r s = periodicDistPlus (fun i ↦ 1 - β i) r s := by
  rfl

/-- At equal indices, `periodicDistPlus β r r = 1`. -/
@[simp]
theorem periodicDistPlus_self {ι : Type*} (β : ι → ℝ) (r : ι) :
    periodicDistPlus β r r = 1 := by
  rw [periodicDistPlus_def]; simp

/-- At equal indices, `periodicDistMinus β r r = 1`. -/
@[simp]
theorem periodicDistMinus_self {ι : Type*} (β : ι → ℝ) (r : ι) :
    periodicDistMinus β r r = 1 := by
  rw [periodicDistMinus_def, periodicDistPlus_self]

/-- The weighted right-maximal function vanishes at any index with nonpositive weight. -/
@[simp]
theorem weightedRightMax_of_nonpos {M : ℕ} {w a : Fin M → ℝ} {k : Fin M} (hw : w k ≤ 0) :
    weightedRightMax w a k = 0 := by
  rw [weightedRightMax_def]; simp [not_lt.mpr hw]

/-- Non-vacuity witness for `weightedRightMax`, `periodicDistPlus`, and `periodicDistMinus`. -/
theorem risingSunMaximal_wit :
    0 ≤ weightedRightMax (fun _ : Fin 2 ↦ (1 : ℝ)) (fun i ↦ (i.1 : ℝ) + 1) ⟨0, by omega⟩ ∧
      periodicDistPlus (fun i : Fin 2 ↦ if i.1 = 0 then (1 / 4 : ℝ) else 3 / 4)
        ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 / 2 ∧
      periodicDistMinus (fun i : Fin 2 ↦ if i.1 = 0 then (1 / 4 : ℝ) else 3 / 4)
        ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 / 2 := by
  refine ⟨weightedRightMax_nonneg (fun _ ↦ by norm_num) (fun _ ↦ by positivity) ⟨0, by omega⟩,
    ?_, ?_⟩ <;>
    norm_num [periodicDistMinus_def, periodicDistPlus_def]

end PaperLib.NumberTheory.LargeSieveSelbergPiltz

end
