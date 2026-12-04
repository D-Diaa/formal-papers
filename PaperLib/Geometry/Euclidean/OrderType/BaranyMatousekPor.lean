/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Euclidean.OrderType.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.Geometry.Euclidean.OrderType.SuperOrderType
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity

/-!
# The Bárány–Matoušek–Pór Stepping-Up Lower Bound for $\mathrm{OT}_d(n)$

This module proves (under standard Lean axioms) the stepping-up tower lower bound
`PaperLib.EuclideanSpace.barany_matousek_por_orderTypeNumber_lower_bound` of Bárány, Matoušek, and
Pór (SoCG 2014; *J. Comput. Geom.* 6 (2015), 1–18, Corollary 1.2) for the higher-dimensional
Erdős–Szekeres order-type number $\mathrm{OT}_d(n)$ on `EuclideanSpace ℝ (Fin d)` for every
dimension $d \ge 1$, together with its downstream consequences:

1. **Eventual filter formulation**:
   `PaperLib.EuclideanSpace.eventually_expTower_le_orderTypeNumber`.
2. **Unit-gap and strict tower lower bounds**:
   `PaperLib.EuclideanSpace.exists_pos_eventually_expTower_add_one_le_orderTypeNumber` and
   `PaperLib.EuclideanSpace.exists_pos_eventually_expTower_lt_orderTypeNumber`.
3. **Constructive geometric obstruction extraction**:
   `PaperLib.EuclideanSpace.exists_isInGeneralPositionSet_not_hasHomogeneousSubset`, producing
   finite general-position point sets $X \subseteq \mathbb{R}^d$ of cardinality at least
   $\mathrm{twr}_d(c n)$ avoiding any $n$-element order-type homogeneous subset.

The proof combines the exact $d = 1$ identity
`PaperLib.EuclideanSpace.orderTypeNumber_one_eq_expTower` from
`PaperLib.Geometry.Euclidean.OrderType.Basic` with the iterated discrete Bárány–Matoušek–Pór
super-reduction
`PaperLib.EuclideanSpace.exists_isSuperOrderTypeHomogeneous_of_isOrderTypeHomogeneous` and the
multi-scale lexicographic stepping-up point sets
`PaperLib.EuclideanSpace.exists_isSuperInGeneralPosition_not_superOrderTypeHomogeneous` from
`PaperLib.Geometry.Euclidean.OrderType.SuperOrderType`.

## Main declarations

* `PaperLib.EuclideanSpace.barany_matousek_por_orderTypeNumber_lower_bound`
* `PaperLib.EuclideanSpace.eventually_expTower_le_orderTypeNumber`
* `PaperLib.EuclideanSpace.exists_pos_eventually_expTower_add_one_le_orderTypeNumber`
* `PaperLib.EuclideanSpace.exists_pos_eventually_expTower_lt_orderTypeNumber`
* `PaperLib.EuclideanSpace.exists_isInGeneralPositionSet_not_hasHomogeneousSubset`
-/

public section

namespace PaperLib.EuclideanSpace

open Filter

/-- **Bárány–Matoušek–Pór (2014/2015) Stepping-Up Tower Lower Bound for $\mathrm{OT}_d(n)$**
(I. Bárány, J. Matoušek, and A. Pór, *Curves in $\mathbb{R}^d$ intersecting every hyperplane at
most $d + 1$ times*, Proc. 30th Annual Symposium on Computational Geometry, ACM, 565–571;
*Journal of Computational Geometry* **6** (2015), 1–18):
for every integer dimension `d ≥ 1`, there exist a constant `c > 0` and a threshold `N₀ : ℕ` such
that `expTower d (c * n) ≤ orderTypeNumber d n` for all `n ≥ N₀`. -/
theorem barany_matousek_por_orderTypeNumber_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      expTower d (c * (n : ℝ)) ≤ (orderTypeNumber d n : ℝ) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨1, one_pos, 0, fun n _ ↦ ?_⟩
    rw [one_mul, ← orderTypeNumber_one_eq_expTower n]
  · set B : ℕ := superReductionFactor d
    have hB_pos : 0 < B := superReductionFactor_pos d
    have hB_real_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
    let c : ℝ := 1 / (2 * (B : ℝ))
    have hc_pos : 0 < c := by positivity
    refine ⟨c, hc_pos, 2 * B * (d + 2), fun n hn ↦ ?_⟩
    set m : ℕ := n / B
    have hm_ge : 2 * (d + 2) ≤ m := by
      rw [Nat.le_div_iff_mul_le hB_pos]
      have hcomm : 2 * (d + 2) * B = 2 * B * (d + 2) := by ring
      omega
    have hm_d2 : d + 2 ≤ m := by omega
    have hcn_le : c * (n : ℝ) ≤ ((m - d : ℕ) : ℝ) := by
      have hn_lt : n < B * (m + 1) := by
        have hdiv := Nat.div_add_mod n B
        have hmod := Nat.mod_lt n hB_pos
        have hBm : B * m = B * (n / B) := rfl
        have hmul_add : B * (m + 1) = B * m + B := Nat.mul_add_one B m
        omega
      have hn_real : (n : ℝ) ≤ (B : ℝ) * ((m : ℝ) + 1) := by
        have hle : n ≤ B * (m + 1) := hn_lt.le
        exact_mod_cast hle
      have hm_sub : (m : ℝ) + 1 ≤ 2 * ((m - d : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : d ≤ m)]
        have hd_cast : (2 : ℝ) * ((d : ℝ) + 2) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        linarith
      have hBn : (n : ℝ) ≤ (2 * (B : ℝ)) * ((m - d : ℕ) : ℝ) := by
        calc (n : ℝ) ≤ (B : ℝ) * ((m : ℝ) + 1) := hn_real
          _ ≤ (B : ℝ) * (2 * ((m - d : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hm_sub hB_real_pos.le
          _ = (2 * (B : ℝ)) * ((m - d : ℕ) : ℝ) := by ring
      dsimp [c]
      have h2B_pos : (0 : ℝ) < 2 * (B : ℝ) := by positivity
      rw [one_div_mul_eq_div, div_le_iff₀' h2B_pos]
      exact hBn
    have h_step := exists_isSuperInGeneralPosition_not_superOrderTypeHomogeneous hd hm_d2
    have h_cast := cast_natExpTower d (m - d)
    generalize natExpTower d (m - d) = M at h_step h_cast
    obtain ⟨P, hP_sgp, hP_mono, hP_no⟩ := h_step
    have hP_gp : EuclideanSpace.InGeneralPosition P := hP_sgp.inGeneralPosition hd
    have hP_inj : Function.Injective P := hP_gp.injective hd
    let X : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.map ⟨P, hP_inj⟩
    have hX_card : X.card = M := by simp [X]
    have hP_mem : ∀ i : Fin M, P i ∈ X := fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    classical
    let eP : Fin M ≃ X :=
      { toFun := fun i ↦ ⟨P i, hP_mem i⟩
        invFun := fun x ↦ Classical.choose (Finset.mem_map.mp x.2)
        left_inv := fun i ↦ hP_inj (Classical.choose_spec (Finset.mem_map.mp (hP_mem i))).2
        right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Finset.mem_map.mp x.2)).2 }
    have hX_gp : IsInGeneralPositionSet X := by
      let eX : Fin X.card ≃ X := (Fin.castOrderIso hX_card).toEquiv.trans eP
      rw [isInGeneralPositionSet_iff_inGeneralPosition X eX]
      have hcomp : (fun i : Fin X.card ↦ (eX i : EuclideanSpace ℝ (Fin d))) =
          P ∘ (Fin.castOrderIso hX_card).toEquiv := rfl
      rw [hcomp]
      exact hP_gp.comp_injective (Fin.castOrderIso hX_card).toEquiv.injective
    have hnot_has : ¬ HasOrderTypeHomogeneousSubset d n M := by
      intro hHas
      obtain ⟨Y, hYX, hY_card, eY_raw, hY_oth⟩ := hHas X hX_gp (by omega)
      let eY : Fin n ≃ Y := (Fin.castOrderIso hY_card.symm).toEquiv.trans eY_raw
      let q : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (eY i : EuclideanSpace ℝ (Fin d))
      have hq_oth : IsOrderTypeHomogeneous q :=
        hY_oth.comp_orderEmb (Fin.castOrderIso hY_card.symm).toOrderEmbedding
      let idx_fn (i : Fin n) : Fin M := eP.symm ⟨(eY i).1, hYX (eY i).2⟩
      have hP_idx : P ∘ idx_fn = q := by
        funext i
        exact congr_arg Subtype.val (eP.apply_symm_apply ⟨(eY i).1, hYX (eY i).2⟩)
      have hidx_inj : Function.Injective idx_fn := by
        intro i j hij
        have hsub := eP.symm.injective hij
        exact eY.injective (Subtype.ext (Subtype.mk.inj hsub))
      have hq_sgp : IsSuperInGeneralPosition q := by
        rw [← hP_idx]
        exact hP_sgp.comp_injective hidx_inj
      have hn_pos : 1 ≤ n :=
        Nat.le_trans (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hB_pos) (by omega : 0 < d + 2))
          hn
      obtain ⟨n₁, g₁, _, hn₁_ge, h_super₁⟩ :=
        exists_isSuperOrderTypeHomogeneous_of_isOrderTypeHomogeneous hd hn_pos hq_sgp hq_oth
      have hm_le_n₁ : m ≤ n₁ := by
        have hBm : B * m ≤ n := Nat.mul_div_le n B
        have hle_mul : B * m ≤ B * n₁ := hBm.trans hn₁_ge
        exact Nat.le_of_mul_le_mul_left hle_mul hB_pos
      let sub_m : Fin m ↪o Fin n₁ :=
        OrderEmbedding.ofStrictMono (Fin.castLE hm_le_n₁) (fun _ _ h ↦ h)
      let g_m : Fin m ↪o Fin n := sub_m.trans g₁
      let u : Fin m → Fin M := idx_fn ∘ g_m
      have hq'_eq : P ∘ u = q ∘ g_m := by
        funext r
        exact congr_fun hP_idx (g_m r)
      have h_super_m : IsSuperOrderTypeHomogeneous (P ∘ u) := by
        rw [hq'_eq]
        exact h_super₁.comp_orderEmb sub_m
      have hj1_oth : IsOrderTypeHomogeneous (coordPrefixProj hd ∘ (P ∘ u)) :=
        h_super_m 1 le_rfl hd
      rcases hj1_oth with hj1_pos | hj1_neg
      · have hu_mono : StrictMono u := by
          intro a b hab
          let pair : Fin 2 ↪o Fin m :=
            OrderEmbedding.ofStrictMono ![a, b] (by
              refine Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_
              fin_cases r
              exact hab)
          have hdet := hj1_pos pair
          rw [orientationDet_fin_one] at hdet
          have h0 : ((coordPrefixProj hd ∘ (P ∘ u)) ∘ pair) 0 0 = P (u a) ⟨0, hd⟩ := rfl
          have h1 : ((coordPrefixProj hd ∘ (P ∘ u)) ∘ pair) 1 0 = P (u b) ⟨0, hd⟩ := rfl
          rw [h0, h1] at hdet
          by_contra hnot_lt
          have hle : P (u b) ⟨0, hd⟩ ≤ P (u a) ⟨0, hd⟩ := hP_mono.monotone (le_of_not_gt hnot_lt)
          linarith
        exact hP_no (OrderEmbedding.ofStrictMono u hu_mono) h_super_m
      · have hu_anti : StrictAnti u := by
          intro a b hab
          let pair : Fin 2 ↪o Fin m :=
            OrderEmbedding.ofStrictMono ![a, b] (by
              refine Fin.strictMono_iff_lt_succ.mpr fun r ↦ ?_
              fin_cases r
              exact hab)
          have hdet := hj1_neg pair
          rw [orientationDet_fin_one] at hdet
          have h0 : ((coordPrefixProj hd ∘ (P ∘ u)) ∘ pair) 0 0 = P (u a) ⟨0, hd⟩ := rfl
          have h1 : ((coordPrefixProj hd ∘ (P ∘ u)) ∘ pair) 1 0 = P (u b) ⟨0, hd⟩ := rfl
          rw [h0, h1] at hdet
          by_contra hnot_lt
          have hle : P (u a) ⟨0, hd⟩ ≤ P (u b) ⟨0, hd⟩ := hP_mono.monotone (le_of_not_gt hnot_lt)
          linarith
        have hu_rev_mono : StrictMono (u ∘ Fin.rev) :=
          fun a b hab ↦ hu_anti (Fin.rev_lt_rev.mpr hab)
        let g_rev : Fin m ↪o Fin M := OrderEmbedding.ofStrictMono (u ∘ Fin.rev) hu_rev_mono
        have hcomp_rev : P ∘ g_rev = (P ∘ u) ∘ Fin.rev := rfl
        have h_super_rev : IsSuperOrderTypeHomogeneous (P ∘ g_rev) := by
          rw [hcomp_rev, isSuperOrderTypeHomogeneous_comp_rev_iff]
          exact h_super_m
        exact hP_no g_rev h_super_rev
    have hM_lt : M < orderTypeNumber d n := by
      by_contra hge
      exact hnot_has (hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mpr (not_lt.mp hge))
    have hM_le_real : (M : ℝ) ≤ (orderTypeNumber d n : ℝ) := by exact_mod_cast hM_lt.le
    calc expTower d (c * (n : ℝ))
        ≤ expTower d ((m - d : ℕ) : ℝ) := expTower_mono d hcn_le
      _ = (M : ℝ) := h_cast.symm
      _ ≤ (orderTypeNumber d n : ℝ) := hM_le_real

/-- Eventual `Filter.atTop` formulation of the Bárány–Matoušek–Pór tower lower bound: for every
`d ≥ 1`, there exists `c > 0` such that `expTower d (c * n) ≤ orderTypeNumber d n` holds eventually
along `Filter.atTop` on `ℕ`. -/
theorem eventually_expTower_le_orderTypeNumber {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, expTower d (c * (n : ℝ)) ≤ (orderTypeNumber d n : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := barany_matousek_por_orderTypeNumber_lower_bound hd
  exact ⟨c, hc, eventually_atTop.mpr ⟨N₀, hN₀⟩⟩

/-- Strengthened unit-gap tower lower bound: for every `d ≥ 1`, there exist `c > 0` and `N₀ : ℕ`
such that `expTower d (c * n) + 1 ≤ orderTypeNumber d n` for all `n ≥ N₀`. -/
theorem exists_pos_eventually_expTower_add_one_le_orderTypeNumber {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      expTower d (c * (n : ℝ)) + 1 ≤ (orderTypeNumber d n : ℝ) := by
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := barany_matousek_por_orderTypeNumber_lower_bound hd
  refine ⟨c₀ / 2, half_pos hc₀, max N₀ ⌈2 / c₀⌉₊, fun n hn ↦ ?_⟩
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_ceil : (2 / c₀ : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil (2 / c₀)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have h1 : (1 : ℝ) ≤ (c₀ / 2) * (n : ℝ) := by
    have hc₀_mul : 2 ≤ c₀ * (n : ℝ) := (div_le_iff₀' hc₀).mp hn_ceil
    linarith
  have hnonneg : (0 : ℝ) ≤ (c₀ / 2) * (n : ℝ) := by positivity
  have hlin : (c₀ / 2) * (n : ℝ) + 1 ≤ c₀ * (n : ℝ) := by linarith
  calc expTower d ((c₀ / 2) * (n : ℝ)) + 1
      ≤ expTower d ((c₀ / 2) * (n : ℝ) + 1) := expTower_add_one_ge_add_one hd hnonneg
    _ ≤ expTower d (c₀ * (n : ℝ)) := expTower_mono d hlin
    _ ≤ (orderTypeNumber d n : ℝ) := hN₀ n hn_N₀

/-- Strict tower lower bound: for every `d ≥ 1`, there exist `c > 0` and `N₀ : ℕ` such that
`expTower d (c * n) < orderTypeNumber d n` for all `n ≥ N₀`. -/
theorem exists_pos_eventually_expTower_lt_orderTypeNumber {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      expTower d (c * (n : ℝ)) < (orderTypeNumber d n : ℝ) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := exists_pos_eventually_expTower_add_one_le_orderTypeNumber hd
  exact ⟨c, hc, N₀, fun n hn ↦ lt_of_lt_of_le (lt_add_one _) (hN₀ n hn)⟩

/-- **Geometric Obstruction Extraction** from the Bárány–Matoušek–Pór lower bound: for every
`d ≥ 1`, there exist `c > 0` and `N₀ : ℕ` such that for every `n ≥ N₀`, there exists a finite point
set `X : Finset (EuclideanSpace ℝ (Fin d))` in general position with `expTower d (c * n) ≤ X.card`
containing no `n`-element order-type homogeneous subset. -/
theorem exists_isInGeneralPositionSet_not_hasHomogeneousSubset {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ X : Finset (EuclideanSpace ℝ (Fin d)),
        IsInGeneralPositionSet X ∧ expTower d (c * (n : ℝ)) ≤ (X.card : ℝ) ∧
          ¬ ∃ Y ⊆ X, Y.card = n ∧ IsOrderTypeHomogeneousSet Y := by
  obtain ⟨c, hc, N₀, hN₀⟩ := exists_pos_eventually_expTower_add_one_le_orderTypeNumber hd
  refine ⟨c, hc, N₀, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ expTower d (c * (n : ℝ)) := expTower_nonneg (by positivity)
  set M : ℕ := ⌈expTower d (c * (n : ℝ))⌉₊
  have hM_lt_real : (M : ℝ) < (orderTypeNumber d n : ℝ) :=
    (Nat.ceil_lt_add_one hnonneg).trans_le (hN₀ n hn)
  have hM_lt : M < orderTypeNumber d n := Nat.cast_lt.mp hM_lt_real
  have hnot : ¬ HasOrderTypeHomogeneousSubset d n M :=
    fun h ↦ not_le_of_gt hM_lt (hasOrderTypeHomogeneousSubset_iff_orderTypeNumber_le.mp h)
  rw [hasOrderTypeHomogeneousSubset_iff] at hnot
  simp only [not_forall, exists_prop] at hnot
  obtain ⟨X, hXgp, hM_le, hnoY⟩ := hnot
  exact ⟨X, hXgp, (Nat.le_ceil _).trans (Nat.cast_le.mpr hM_le), hnoY⟩

end PaperLib.EuclideanSpace
