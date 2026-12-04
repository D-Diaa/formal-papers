/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.OneParamSpace

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences

/-!
# Lie–Trotter Normed Space Structure and Finite-Dimensionality of One-Parameter Subgroups

Given a locally compact Hausdorff topological group `G` equipped with a `GleasonLength` `L`, this
module equips `OneParamSubgroup L` with Lie–Trotter addition, the quadratic
Baker–Campbell–Hausdorff estimate, `NormedAddCommGroup` and `NormedSpace ℝ` instances, and proves
finite-dimensionality via Arzelà–Ascoli compactness of a small closed ball.

## Main Results

- `TopologicalGroup.OneParamSubgroup.tendsto_trotter_add`: Lie–Trotter product convergence
  `(X (t / n) * Y (t / n)) ^ n → (X + Y) t` for small `|t|`.
- `TopologicalGroup.OneParamSubgroup.len_mul_mul_inv_add_le`: quadratic BCH bound
  `L.len (X t * Y t * ((X + Y) t)⁻¹) ≤ L.bchConst * |t| ^ 2 * ‖X‖ * ‖Y‖`.
- `TopologicalGroup.OneParamSubgroup.instNormedAddCommGroup` and `instNormedSpace`: real normed
  vector space structure on `OneParamSubgroup L`.
- `TopologicalGroup.OneParamSubgroup.instFiniteDimensional`:
  `FiniteDimensional ℝ (OneParamSubgroup L)`.
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped Pointwise Topology

namespace TopologicalGroup

namespace OneParamSubgroup

section TrotterAddition

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {L : GleasonLength G}

/-- Safe radius `T` for Trotter products of `X` and `Y`. -/
noncomputable def trotterRadius (X Y : OneParamSubgroup L) : ℝ :=
  L.bchRadius / (‖X‖ + ‖Y‖ + 1)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem trotterRadius_def (X Y : OneParamSubgroup L) :
    trotterRadius X Y = L.bchRadius / (‖X‖ + ‖Y‖ + 1) := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem trotterRadius_pos (X Y : OneParamSubgroup L) : 0 < trotterRadius X Y :=
  div_pos L.bchRadius_pos (by linarith [X.norm_nonneg', Y.norm_nonneg'])

/-- `n`-th Trotter approximant `(X (t / n) * Y (t / n)) ^ n` (for `n ≥ 1`). -/
noncomputable def trotterApprox (X Y : OneParamSubgroup L) (n : ℕ) (t : ℝ) : G :=
  if n = 0 then 1 else (X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ n

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem trotterApprox_zero (X Y : OneParamSubgroup L) (t : ℝ) :
    trotterApprox X Y 0 t = 1 := by
  simp [trotterApprox]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem trotterApprox_of_ne_zero (X Y : OneParamSubgroup L) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    trotterApprox X Y n t = (X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ n := by
  simp [trotterApprox, hn]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private theorem trotterApprox_subdiv_le (X Y : OneParamSubgroup L) {t : ℝ}
    (ht : |t| ≤ trotterRadius X Y) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    L.len (trotterApprox X Y (m * n) t * (trotterApprox X Y n t)⁻¹) ≤
      L.bchConst * (1 / (n : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmn0 : m * n ≠ 0 := Nat.mul_ne_zero hm.ne' hn.ne'
  have hmnR : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hmn0
  set a : G := X (t / ((m * n : ℕ) : ℝ))
  set b : G := Y (t / ((m * n : ℕ) : ℝ))
  have ha_le : ((m * n : ℕ) : ℝ) * L.len a ≤ |t| * ‖X‖ := by
    calc ((m * n : ℕ) : ℝ) * L.len a
        ≤ ((m * n : ℕ) : ℝ) * (|t / ((m * n : ℕ) : ℝ)| * ‖X‖) :=
          mul_le_mul_of_nonneg_left (X.len_apply_le _) hmnR.le
      _ = |t| * ‖X‖ := by
          rw [abs_div, abs_of_pos hmnR]; field_simp [hmnR.ne']
  have hb_le : ((m * n : ℕ) : ℝ) * L.len b ≤ |t| * ‖Y‖ := by
    calc ((m * n : ℕ) : ℝ) * L.len b
        ≤ ((m * n : ℕ) : ℝ) * (|t / ((m * n : ℕ) : ℝ)| * ‖Y‖) :=
          mul_le_mul_of_nonneg_left (Y.len_apply_le _) hmnR.le
      _ = |t| * ‖Y‖ := by
          rw [abs_div, abs_of_pos hmnR]; field_simp [hmnR.ne']
  have ha_rad : ((m * n : ℕ) : ℝ) * L.len a ≤ L.bchRadius := by
    calc ((m * n : ℕ) : ℝ) * L.len a
        ≤ |t| * ‖X‖ := ha_le
      _ ≤ trotterRadius X Y * (‖X‖ + ‖Y‖ + 1) :=
          mul_le_mul ht (by linarith [Y.norm_nonneg']) X.norm_nonneg' (trotterRadius_pos X Y).le
      _ = L.bchRadius := div_mul_cancel₀ _ (by linarith [X.norm_nonneg', Y.norm_nonneg'])
  have hb_rad : ((m * n : ℕ) : ℝ) * L.len b ≤ L.bchRadius := by
    calc ((m * n : ℕ) : ℝ) * L.len b
        ≤ |t| * ‖Y‖ := hb_le
      _ ≤ trotterRadius X Y * (‖X‖ + ‖Y‖ + 1) :=
          mul_le_mul ht (by linarith [X.norm_nonneg']) Y.norm_nonneg' (trotterRadius_pos X Y).le
      _ = L.bchRadius := div_mul_cancel₀ _ (by linarith [X.norm_nonneg', Y.norm_nonneg'])
  have hsub := L.len_trotter_subdiv_le (a := a) (b := b) (m := m) (n := n) ha_rad hb_rad
  have ha_pow : a ^ m = X (t / (n : ℝ)) := by
    rw [← X.map_nsmul]
    congr 1
    rw [Nat.cast_mul]; field_simp [hmR.ne', hnR.ne']
  have hb_pow : b ^ m = Y (t / (n : ℝ)) := by
    rw [← Y.map_nsmul]
    congr 1
    rw [Nat.cast_mul]; field_simp [hmR.ne', hnR.ne']
  have happrox_eq : trotterApprox X Y (m * n) t * (trotterApprox X Y n t)⁻¹ =
      (a * b) ^ (m * n) * ((a ^ m * b ^ m) ^ n)⁻¹ := by
    simp only [trotterApprox, hmn0, hn.ne', ↓reduceIte, ha_pow, hb_pow, a, b]
  rw [happrox_eq]
  have hma : (m : ℝ) * L.len a ≤ (|t| * ‖X‖) / (n : ℝ) := by
    rw [le_div_iff₀ hnR]
    calc (m : ℝ) * L.len a * (n : ℝ) = ((m * n : ℕ) : ℝ) * L.len a := by
          rw [Nat.cast_mul]; ring
      _ ≤ |t| * ‖X‖ := ha_le
  have hmb : (m : ℝ) * L.len b ≤ (|t| * ‖Y‖) / (n : ℝ) := by
    rw [le_div_iff₀ hnR]
    calc (m : ℝ) * L.len b * (n : ℝ) = ((m * n : ℕ) : ℝ) * L.len b := by
          rw [Nat.cast_mul]; ring
      _ ≤ |t| * ‖Y‖ := hb_le
  calc L.len ((a * b) ^ (m * n) * ((a ^ m * b ^ m) ^ n)⁻¹)
      ≤ L.conjConst ^ 2 * L.C₀ * (n : ℝ) * ((m : ℝ) * L.len a) * ((m : ℝ) * L.len b) := hsub
    _ ≤ L.conjConst ^ 2 * L.C₀ * (n : ℝ) * ((|t| * ‖X‖) / (n : ℝ)) *
          ((|t| * ‖Y‖) / (n : ℝ)) := by
        have h1 : 0 ≤ L.conjConst ^ 2 * L.C₀ * (n : ℝ) := by
          have := L.bchConst_nonneg
          rw [GleasonLength.bchConst_def] at this
          exact mul_nonneg this hnR.le
        have h2 : L.conjConst ^ 2 * L.C₀ * (n : ℝ) * ((m : ℝ) * L.len a) ≤
            L.conjConst ^ 2 * L.C₀ * (n : ℝ) * ((|t| * ‖X‖) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hma h1
        exact mul_le_mul h2 hmb (mul_nonneg hmR.le (L.len_nonneg b))
          (mul_nonneg h1 (div_nonneg (mul_nonneg (abs_nonneg t) X.norm_nonneg') hnR.le))
    _ = L.bchConst * (1 / (n : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) := by
        rw [GleasonLength.bchConst_def]
        field_simp [hnR.ne']

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private theorem trotterApprox_cauchy_le (X Y : OneParamSubgroup L) {t : ℝ}
    (ht : |t| ≤ trotterRadius X Y) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    L.len (trotterApprox X Y m t * (trotterApprox X Y n t)⁻¹) ≤
      L.bchConst * (1 / (m : ℝ) + 1 / (n : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) := by
  have h1 := trotterApprox_subdiv_le X Y ht hm hn
  have h2 := trotterApprox_subdiv_le X Y ht hn hm
  rw [Nat.mul_comm n m] at h2
  have h2inv : L.len (trotterApprox X Y m t * (trotterApprox X Y (m * n) t)⁻¹) ≤
      L.bchConst * (1 / (m : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) := by
    have heq : trotterApprox X Y m t * (trotterApprox X Y (m * n) t)⁻¹ =
        (trotterApprox X Y (m * n) t * (trotterApprox X Y m t)⁻¹)⁻¹ := by group
    rw [heq, L.len_inv]
    exact h2
  have hsplit : trotterApprox X Y m t * (trotterApprox X Y n t)⁻¹ =
      (trotterApprox X Y m t * (trotterApprox X Y (m * n) t)⁻¹) *
        (trotterApprox X Y (m * n) t * (trotterApprox X Y n t)⁻¹) := by group
  rw [hsplit]
  calc L.len ((trotterApprox X Y m t * (trotterApprox X Y (m * n) t)⁻¹) *
          (trotterApprox X Y (m * n) t * (trotterApprox X Y n t)⁻¹))
      ≤ L.len (trotterApprox X Y m t * (trotterApprox X Y (m * n) t)⁻¹) +
          L.len (trotterApprox X Y (m * n) t * (trotterApprox X Y n t)⁻¹) := L.len_mul_le _ _
    _ ≤ L.bchConst * (1 / (m : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) +
          L.bchConst * (1 / (n : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) := add_le_add h2inv h1
    _ = L.bchConst * (1 / (m : ℝ) + 1 / (n : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) := by ring

omit [T2Space G] in
theorem exists_tendsto_trotterApprox (X Y : OneParamSubgroup L) {t : ℝ}
    (ht : |t| ≤ trotterRadius X Y) :
    ∃ a : G, Tendsto (fun n ↦ trotterApprox X Y n t) atTop (𝓝 a) := by
  refine L.exists_tendsto_of_cauchy fun ε hε ↦ ?_
  set M : ℝ := L.bchConst * (|t| * ‖X‖) * (|t| * ‖Y‖)
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg L.bchConst_nonneg
    (mul_nonneg (abs_nonneg t) X.norm_nonneg')) (mul_nonneg (abs_nonneg t) Y.norm_nonneg')
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (M + 1) / ε)
  refine ⟨max N 1, fun m hm n hn ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N 1) hm)
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right N 1) hn)
  have hm_gt : 2 * (M + 1) / ε < (m : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hm)
  have hn_gt : 2 * (M + 1) / ε < (n : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
  have h1m : 1 / (m : ℝ) < ε / (2 * (M + 1)) := by
    rw [div_lt_div_iff₀ (by exact_mod_cast hm_pos) (by positivity)]
    have := (div_lt_iff₀ hε).mp hm_gt
    linarith
  have h1n : 1 / (n : ℝ) < ε / (2 * (M + 1)) := by
    rw [div_lt_div_iff₀ (by exact_mod_cast hn_pos) (by positivity)]
    have := (div_lt_iff₀ hε).mp hn_gt
    linarith
  calc L.len (trotterApprox X Y m t * (trotterApprox X Y n t)⁻¹)
      ≤ L.bchConst * (1 / (m : ℝ) + 1 / (n : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) :=
        trotterApprox_cauchy_le X Y ht hm_pos hn_pos
    _ = M * (1 / (m : ℝ) + 1 / (n : ℝ)) := by simp only [M]; ring
    _ ≤ (M + 1) * (1 / (m : ℝ) + 1 / (n : ℝ)) := by gcongr; linarith
    _ < (M + 1) * (ε / (2 * (M + 1)) + ε / (2 * (M + 1))) := by
        have hpos : 0 < M + 1 := by linarith
        exact mul_lt_mul_of_pos_left (add_lt_add h1m h1n) hpos
    _ = ε := by field_simp [show M + 1 ≠ 0 by linarith]; ring

/-- Local Trotter limit on `[-trotterRadius X Y, trotterRadius X Y]`. -/
noncomputable def trotterLocal (X Y : OneParamSubgroup L) (t : ℝ) : G :=
  if h : |t| ≤ trotterRadius X Y then (exists_tendsto_trotterApprox X Y h).choose else 1

omit [T2Space G] in
private theorem tendsto_trotterLocal (X Y : OneParamSubgroup L) {t : ℝ}
    (ht : |t| ≤ trotterRadius X Y) :
    Tendsto (fun n ↦ trotterApprox X Y n t) atTop (𝓝 (trotterLocal X Y t)) := by
  simp only [trotterLocal, dite_eq_left ht]
  exact (exists_tendsto_trotterApprox X Y ht).choose_spec

omit [T2Space G] in
private theorem trotterLocal_err_le (X Y : OneParamSubgroup L) {t : ℝ}
    (ht : |t| ≤ trotterRadius X Y) {n : ℕ} (hn : 0 < n) :
    L.len (trotterLocal X Y t * (trotterApprox X Y n t)⁻¹) ≤
      L.bchConst * (1 / (n : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) := by
  have hsubseq : Tendsto (fun m : ℕ ↦ trotterApprox X Y (m * n) t) atTop
      (𝓝 (trotterLocal X Y t)) := by
    have hmul : Tendsto (fun m : ℕ ↦ m * n) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right m hn) tendsto_id
    exact (tendsto_trotterLocal X Y ht).comp hmul
  have hlen :
      Tendsto (fun m : ℕ ↦ L.len (trotterApprox X Y (m * n) t * (trotterApprox X Y n t)⁻¹))
        atTop (𝓝 (L.len (trotterLocal X Y t * (trotterApprox X Y n t)⁻¹))) :=
    (L.continuous_len.comp (continuous_id.mul continuous_const)).continuousAt.tendsto.comp hsubseq
  refine le_of_tendsto hlen ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
  exact trotterApprox_subdiv_le X Y ht hm hn

omit [T2Space G] in
private theorem trotterLocal_len_le (X Y : OneParamSubgroup L) {t : ℝ}
    (ht : |t| ≤ trotterRadius X Y) :
    L.len (trotterLocal X Y t) ≤ |t| * (‖X‖ + ‖Y‖) := by
  have hlen : Tendsto (fun n ↦ L.len (trotterApprox X Y n t)) atTop
      (𝓝 (L.len (trotterLocal X Y t))) :=
    L.continuous_len.continuousAt.tendsto.comp (tendsto_trotterLocal X Y ht)
  refine le_of_tendsto hlen ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : n ≠ 0 := by omega
  simp only [trotterApprox, hn0, ↓reduceIte]
  calc L.len ((X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ n)
      ≤ (n : ℝ) * L.len (X (t / (n : ℝ)) * Y (t / (n : ℝ))) := L.len_pow_le _ n
    _ ≤ (n : ℝ) * (L.len (X (t / (n : ℝ))) + L.len (Y (t / (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left (L.len_mul_le _ _) hnR.le
    _ ≤ (n : ℝ) * (|t / (n : ℝ)| * ‖X‖ + |t / (n : ℝ)| * ‖Y‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (X.len_apply_le _) (Y.len_apply_le _)) hnR.le
    _ = |t| * (‖X‖ + ‖Y‖) := by
        rw [abs_div, abs_of_pos hnR]; field_simp [hnR.ne']

private theorem trotterLocal_zero (X Y : OneParamSubgroup L) :
    trotterLocal X Y 0 = 1 := by
  have h0 : |(0 : ℝ)| ≤ trotterRadius X Y := by simp [(trotterRadius_pos X Y).le]
  have hconst : (fun n ↦ trotterApprox X Y n 0) = fun _ ↦ (1 : G) := by
    ext n
    by_cases hn : n = 0 <;> simp [trotterApprox, hn]
  have htend := tendsto_trotterLocal X Y h0
  rw [hconst] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private theorem trotterLocal_neg (X Y : OneParamSubgroup L) {t : ℝ}
    (ht : |t| ≤ trotterRadius X Y) :
    trotterLocal X Y (-t) = (trotterLocal X Y t)⁻¹ := by
  have hnt : |-t| ≤ trotterRadius X Y := by rwa [abs_neg]
  have hconj : ∀ n : ℕ, 0 < n →
      (trotterApprox X Y n (-t))⁻¹ =
        (X (t / (n : ℝ)))⁻¹ * trotterApprox X Y n t * X (t / (n : ℝ)) := fun n hn ↦ by
    have hn0 : n ≠ 0 := hn.ne'
    simp only [trotterApprox, hn0, ↓reduceIte, neg_div, X.map_neg, Y.map_neg]
    rw [← inv_pow, mul_inv_rev, inv_inv, inv_inv]
    have hpow : ∀ k : ℕ, (Y (t / (n : ℝ)) * X (t / (n : ℝ))) ^ k =
        (X (t / (n : ℝ)))⁻¹ * (X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ k * X (t / (n : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, pow_succ, ih]
          group
    exact hpow n
  have hX_tend : Tendsto (fun n : ℕ ↦ X (t / (n : ℝ))) atTop (𝓝 (1 : G)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ t / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, X.map_zero] using (X.continuous_toFun.tendsto 0).comp hdiv
  have hrhs : Tendsto
      (fun n : ℕ ↦ (X (t / (n : ℝ)))⁻¹ * trotterApprox X Y n t * X (t / (n : ℝ)))
      atTop (𝓝 (1⁻¹ * trotterLocal X Y t * 1)) :=
    ((hX_tend.inv.mul (tendsto_trotterLocal X Y ht)).mul hX_tend)
  simp only [inv_one, one_mul, mul_one] at hrhs
  have hlhs : Tendsto (fun n : ℕ ↦ (trotterApprox X Y n (-t))⁻¹) atTop
      (𝓝 (trotterLocal X Y (-t))⁻¹) :=
    (tendsto_trotterLocal X Y hnt).inv
  have hev : (fun n : ℕ ↦ (trotterApprox X Y n (-t))⁻¹) =ᶠ[atTop]
      fun n : ℕ ↦ (X (t / (n : ℝ)))⁻¹ * trotterApprox X Y n t * X (t / (n : ℝ)) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ hconj n hn⟩
  have hinv_eq : (trotterLocal X Y (-t))⁻¹ = trotterLocal X Y t :=
    tendsto_nhds_unique (hlhs.congr' hev) hrhs
  exact inv_injective (by simp [hinv_eq])

private theorem trotterLocal_nat_mul (X Y : OneParamSubgroup L) (k : ℕ) {t : ℝ}
    (hkt : |(k : ℝ) * t| ≤ trotterRadius X Y) :
    trotterLocal X Y ((k : ℝ) * t) = trotterLocal X Y t ^ k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [trotterLocal_zero]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have ht : |t| ≤ trotterRadius X Y := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at hkt
      nlinarith [abs_nonneg t]
    have hsubseq : Tendsto (fun n : ℕ ↦ trotterApprox X Y (k * n) ((k : ℝ) * t)) atTop
        (𝓝 (trotterLocal X Y ((k : ℝ) * t))) := by
      have hmul : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hk_pos) tendsto_id
      exact (tendsto_trotterLocal X Y hkt).comp hmul
    have hrhs : Tendsto (fun n : ℕ ↦ trotterApprox X Y n t ^ k) atTop
        (𝓝 (trotterLocal X Y t ^ k)) :=
      ((continuous_pow k).tendsto _).comp (tendsto_trotterLocal X Y ht)
    have hev : (fun n : ℕ ↦ trotterApprox X Y (k * n) ((k : ℝ) * t)) =ᶠ[atTop]
        fun n : ℕ ↦ trotterApprox X Y n t ^ k := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn0 : n ≠ 0 := by omega
      have hkn0 : k * n ≠ 0 := Nat.mul_ne_zero hk0 hn0
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      simp only [trotterApprox, hkn0, hn0, ↓reduceIte, Nat.cast_mul]
      have harg : (k : ℝ) * t / ((k : ℝ) * (n : ℝ)) = t / (n : ℝ) := by
        field_simp [hkR, hnR]
      rw [harg, mul_comm k n, pow_mul]
    exact tendsto_nhds_unique (hsubseq.congr' hev) hrhs

omit [T2Space G] in
private theorem continuousOn_trotterLocal (X Y : OneParamSubgroup L) :
    ContinuousOn (trotterLocal X Y) (Ioo (-trotterRadius X Y) (trotterRadius X Y)) := by
  set T := trotterRadius X Y
  intro t₀ ht₀
  have hmem_nhds : Ioo (-T) T ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, L.tendsto_iff, Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := L.bchConst * (T * ‖X‖) * (T * ‖Y‖)
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg L.bchConst_nonneg
    (mul_nonneg (trotterRadius_pos X Y).le X.norm_nonneg'))
    (mul_nonneg (trotterRadius_pos X Y).le Y.norm_nonneg')
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * (M + 1) / ε)
  set N : ℕ := max n 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right n 1)
  have hN_gt : 3 * (M + 1) / ε < (N : ℝ) :=
    lt_of_lt_of_le hn (by exact_mod_cast le_max_left n 1)
  have herr_N : ∀ t : ℝ, |t| ≤ T →
      L.len (trotterLocal X Y t * (trotterApprox X Y N t)⁻¹) < ε / 3 := fun t ht ↦ by
    have h1 := trotterLocal_err_le X Y ht hN_pos
    have hMT :
        L.bchConst * (1 / (N : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) ≤ M / (N : ℝ) := by
      have hprod : (|t| * ‖X‖) * (|t| * ‖Y‖) ≤ (T * ‖X‖) * (T * ‖Y‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht X.norm_nonneg')
          (mul_le_mul_of_nonneg_right ht Y.norm_nonneg')
          (mul_nonneg (abs_nonneg t) Y.norm_nonneg')
          (mul_nonneg (trotterRadius_pos X Y).le X.norm_nonneg')
      have h2 := mul_le_mul_of_nonneg_left hprod
        (mul_nonneg L.bchConst_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N)))
      have hrew1 : L.bchConst * (1 / (N : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) =
          L.bchConst * (1 / (N : ℝ)) * ((|t| * ‖X‖) * (|t| * ‖Y‖)) := by ring
      have hrew2 :
          L.bchConst * (1 / (N : ℝ)) * ((T * ‖X‖) * (T * ‖Y‖)) = M / (N : ℝ) := by
        simp only [M]; ring
      rw [hrew1, ← hrew2]; exact h2
    have hdiv : M / (N : ℝ) < ε / 3 := by
      have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
      rw [div_lt_div_iff₀ hNR (by norm_num)]
      have := (div_lt_iff₀ hε).mp hN_gt
      nlinarith
    exact lt_of_le_of_lt (h1.trans hMT) hdiv
  have hcontN : Continuous (trotterApprox X Y N) := by
    have hN0 : N ≠ 0 := hN_pos.ne'
    have heq : trotterApprox X Y N =
        fun t ↦ (X (t / (N : ℝ)) * Y (t / (N : ℝ))) ^ N := by
      ext t; simp [trotterApprox, hN0]
    rw [heq]
    exact ((X.continuous_toFun.comp (continuous_id.div_const _)).mul
      (Y.continuous_toFun.comp (continuous_id.div_const _))).pow N
  have hN_len : Tendsto (fun t ↦ L.len (trotterApprox X Y N t * (trotterApprox X Y N t₀)⁻¹))
      (𝓝 t₀) (𝓝 0) :=
    (L.tendsto_iff).mp (hcontN.continuousAt.tendsto)
  rw [Metric.tendsto_nhds] at hN_len
  filter_upwards [hmem_nhds, hN_len (ε / 3) (by positivity)] with t ht hNt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)] at hNt ⊢
  have ht_abs : |t| ≤ T := (abs_lt.mpr ht).le
  have ht₀_abs : |t₀| ≤ T := (abs_lt.mpr ht₀).le
  have hmul : trotterLocal X Y t * (trotterLocal X Y t₀)⁻¹ =
      (trotterLocal X Y t * (trotterApprox X Y N t)⁻¹) *
        ((trotterApprox X Y N t * (trotterApprox X Y N t₀)⁻¹) *
          (trotterLocal X Y t₀ * (trotterApprox X Y N t₀)⁻¹)⁻¹) := by group
  rw [hmul]
  have h1 := L.len_mul_le (trotterLocal X Y t * (trotterApprox X Y N t)⁻¹)
    ((trotterApprox X Y N t * (trotterApprox X Y N t₀)⁻¹) *
      (trotterLocal X Y t₀ * (trotterApprox X Y N t₀)⁻¹)⁻¹)
  have h2 := L.len_mul_le (trotterApprox X Y N t * (trotterApprox X Y N t₀)⁻¹)
    (trotterLocal X Y t₀ * (trotterApprox X Y N t₀)⁻¹)⁻¹
  rw [L.len_inv] at h2
  linarith [herr_N t ht_abs, herr_N t₀ ht₀_abs]

/-- Global Trotter addition function `t ↦ (trotterLocal X Y (t / k)) ^ k` where `k` scales `t`
into `(-trotterRadius X Y, trotterRadius X Y)`. -/
noncomputable def trotterFun (X Y : OneParamSubgroup L) (t : ℝ) : G :=
  let k : ℕ := Nat.floor (|t| / (trotterRadius X Y / 2)) + 1
  trotterLocal X Y (t / (k : ℝ)) ^ k

private theorem trotterFun_eq_pow (X Y : OneParamSubgroup L) (t : ℝ) {m : ℕ} (hm : 0 < m)
    (htm : |t| / (m : ℝ) ≤ trotterRadius X Y) :
    trotterFun X Y t = trotterLocal X Y (t / (m : ℝ)) ^ m := by
  set k : ℕ := Nat.floor (|t| / (trotterRadius X Y / 2)) + 1
  have hk : 0 < k := Nat.succ_pos _
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have htk : |t| / (k : ℝ) ≤ trotterRadius X Y := by
    have hlt : |t| / (trotterRadius X Y / 2) < (k : ℝ) := by
      simp only [k, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have h1 := (div_lt_iff₀ (half_pos (trotterRadius_pos X Y))).mp hlt
    have h2 : |t| / (k : ℝ) ≤ trotterRadius X Y / 2 := (div_le_iff₀ hkR).mpr (by linarith)
    linarith [trotterRadius_pos X Y]
  have harg1 : |(m : ℝ) * (t / ((k * m : ℕ) : ℝ))| ≤ trotterRadius X Y := by
    have heq : (m : ℝ) * (t / ((k * m : ℕ) : ℝ)) = t / (k : ℝ) := by
      rw [Nat.cast_mul]; field_simp [hkR.ne', hmR.ne']
    rw [heq, abs_div, abs_of_pos hkR]
    exact htk
  have harg2 : |(k : ℝ) * (t / ((k * m : ℕ) : ℝ))| ≤ trotterRadius X Y := by
    have heq : (k : ℝ) * (t / ((k * m : ℕ) : ℝ)) = t / (m : ℝ) := by
      rw [Nat.cast_mul]; field_simp [hkR.ne', hmR.ne']
    rw [heq, abs_div, abs_of_pos hmR]
    exact htm
  have h1 := trotterLocal_nat_mul X Y m harg1
  have h2 := trotterLocal_nat_mul X Y k harg2
  have heq1 : (m : ℝ) * (t / ((k * m : ℕ) : ℝ)) = t / (k : ℝ) := by
    rw [Nat.cast_mul]; field_simp [hkR.ne', hmR.ne']
  have heq2 : (k : ℝ) * (t / ((k * m : ℕ) : ℝ)) = t / (m : ℝ) := by
    rw [Nat.cast_mul]; field_simp [hkR.ne', hmR.ne']
  rw [heq1] at h1
  rw [heq2] at h2
  change trotterLocal X Y (t / (k : ℝ)) ^ k = trotterLocal X Y (t / (m : ℝ)) ^ m
  rw [h1, h2, ← pow_mul, ← pow_mul, mul_comm m k]

private theorem trotterFun_eq_local (X Y : OneParamSubgroup L) {t : ℝ}
    (ht : |t| ≤ trotterRadius X Y) :
    trotterFun X Y t = trotterLocal X Y t := by
  have h := trotterFun_eq_pow X Y t zero_lt_one (by simpa using ht)
  simpa using h

theorem continuous_trotterFun (X Y : OneParamSubgroup L) :
    Continuous (trotterFun X Y) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  set T := trotterRadius X Y
  have hT : 0 < T := trotterRadius_pos X Y
  obtain ⟨m, hm⟩ := exists_nat_gt ((|t₀| + 1) / T)
  set M : ℕ := max m 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right m 1)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_gt : (|t₀| + 1) / T < (M : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
  have hopen : Ioo (t₀ - 1) (t₀ + 1) ∈ 𝓝 t₀ :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  have hev : trotterFun X Y =ᶠ[𝓝 t₀] fun t ↦ trotterLocal X Y (t / (M : ℝ)) ^ M := by
    filter_upwards [hopen] with t ht
    have ht_abs : |t| < |t₀| + 1 := by
      have : |t - t₀| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htri := abs_sub_abs_le_abs_sub t t₀
      linarith
    have htm : |t| / (M : ℝ) ≤ T := by
      rw [div_le_iff₀ hMR]
      have h1 := (div_lt_iff₀ hT).mp hM_gt
      linarith
    exact trotterFun_eq_pow X Y t hM htm
  have ht₀_mem : t₀ / (M : ℝ) ∈ Ioo (-T) T := by
    rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos hMR, div_lt_iff₀ hMR]
    have h1 := (div_lt_iff₀ hT).mp hM_gt
    linarith
  have hcont_at : ContinuousAt (trotterLocal X Y) (t₀ / (M : ℝ)) :=
    (continuousOn_trotterLocal X Y).continuousAt (isOpen_Ioo.mem_nhds ht₀_mem)
  have hdiv_at : ContinuousAt (fun t : ℝ ↦ t / (M : ℝ)) t₀ :=
    (continuous_id.div_const (M : ℝ)).continuousAt
  have hcomp : ContinuousAt (fun t ↦ trotterLocal X Y (t / (M : ℝ)) ^ M) t₀ :=
    ((continuous_pow M).continuousAt).comp
      (hcont_at.comp (f := fun t : ℝ ↦ t / (M : ℝ)) hdiv_at)
  exact hcomp.congr hev.symm

private theorem trotterFun_zsmul (X Y : OneParamSubgroup L) (z : ℤ) (t : ℝ) :
    trotterFun X Y ((z : ℝ) * t) = trotterFun X Y t ^ z := by
  set T := trotterRadius X Y
  have hT : 0 < T := trotterRadius_pos X Y
  obtain ⟨m, hm⟩ := exists_nat_gt (((|(z : ℝ)| + 1) * |t|) / T)
  set M : ℕ := max m 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right m 1)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_gt : ((|(z : ℝ)| + 1) * |t|) / T < (M : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
  have hM_mul : (|(z : ℝ)| + 1) * |t| < T * (M : ℝ) := by
    have := (div_lt_iff₀ hT).mp hM_gt; linarith
  have htm : |t| / (M : ℝ) ≤ T := by
    rw [div_le_iff₀ hMR]
    nlinarith [abs_nonneg (z : ℝ), abs_nonneg t]
  have hztm : |(z : ℝ) * t| / (M : ℝ) ≤ T := by
    rw [abs_mul, div_le_iff₀ hMR]
    nlinarith [abs_nonneg t]
  rw [trotterFun_eq_pow X Y ((z : ℝ) * t) hM hztm, trotterFun_eq_pow X Y t hM htm]
  have hinner : trotterLocal X Y ((z : ℝ) * t / (M : ℝ)) =
      trotterLocal X Y (t / (M : ℝ)) ^ z := by
    cases z with
    | ofNat k =>
        rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, mul_div_assoc]
        have hkt : |(k : ℝ) * (t / (M : ℝ))| ≤ T := by
          rw [← mul_div_assoc, abs_div, abs_of_pos hMR]
          simpa using hztm
        exact trotterLocal_nat_mul X Y k hkt
    | negSucc k =>
        rw [zpow_negSucc]
        have hcast : ((Int.negSucc k : ℤ) : ℝ) * t / (M : ℝ) =
            -(((k + 1 : ℕ) : ℝ) * (t / (M : ℝ))) := by
          push_cast; ring
        have hkt : |((k + 1 : ℕ) : ℝ) * (t / (M : ℝ))| ≤ T := by
          have heq : |((k + 1 : ℕ) : ℝ) * (t / (M : ℝ))| =
              |((Int.negSucc k : ℤ) : ℝ) * t| / (M : ℝ) := by
            conv_rhs => rw [← abs_of_pos hMR, ← abs_div, hcast, abs_neg]
          rw [heq]; exact hztm
        rw [hcast, trotterLocal_neg X Y hkt, trotterLocal_nat_mul X Y (k + 1) hkt]
  set a := trotterLocal X Y (t / (M : ℝ))
  rw [hinner, ← zpow_natCast (a ^ z), ← zpow_natCast a, ← zpow_mul, ← zpow_mul,
    mul_comm z (M : ℤ)]

theorem trotterFun_map_add (X Y : OneParamSubgroup L) (s t : ℝ) :
    trotterFun X Y (s + t) = trotterFun X Y s * trotterFun X Y t := by
  have hrat : ∀ p q : ℚ,
      trotterFun X Y ((p : ℝ) + (q : ℝ)) =
        trotterFun X Y (p : ℝ) * trotterFun X Y (q : ℝ) := by
    intro p q
    set d : ℕ := p.den * q.den
    set a : ℤ := p.num * (q.den : ℤ)
    set b : ℤ := q.num * (p.den : ℤ)
    have hp : (p : ℝ) = (a : ℝ) * (1 / (d : ℝ)) := by
      rw [Rat.cast_def]
      simp only [a, d, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      have hp0 : (p.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.pos.ne'
      have hq0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      field_simp [hp0, hq0]
    have hq : (q : ℝ) = (b : ℝ) * (1 / (d : ℝ)) := by
      rw [Rat.cast_def]
      simp only [b, d, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      have hp0 : (p.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.pos.ne'
      have hq0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      field_simp [hp0, hq0]
    have hpq : (p : ℝ) + (q : ℝ) = ((a + b : ℤ) : ℝ) * (1 / (d : ℝ)) := by
      rw [hp, hq, Int.cast_add]; ring
    rw [hpq, hp, hq, trotterFun_zsmul, trotterFun_zsmul, trotterFun_zsmul, zpow_add]
  have hcont_lhs : Continuous (fun p : ℝ × ℝ ↦ trotterFun X Y (p.1 + p.2)) :=
    (continuous_trotterFun X Y).comp (continuous_fst.add continuous_snd)
  have hcont_rhs : Continuous (fun p : ℝ × ℝ ↦ trotterFun X Y p.1 * trotterFun X Y p.2) :=
    ((continuous_trotterFun X Y).comp continuous_fst).mul
      ((continuous_trotterFun X Y).comp continuous_snd)
  have hdense : DenseRange (fun pq : ℚ × ℚ ↦ ((pq.1 : ℝ), (pq.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have heq : (fun p : ℝ × ℝ ↦ trotterFun X Y (p.1 + p.2)) =
      fun p : ℝ × ℝ ↦ trotterFun X Y p.1 * trotterFun X Y p.2 :=
    hdense.equalizer hcont_lhs hcont_rhs (funext fun pq ↦ hrat pq.1 pq.2)
  exact congrFun heq (s, t)

/-- Lie–Trotter addition of two one-parameter subgroups. -/
noncomputable def add (X Y : OneParamSubgroup L) : OneParamSubgroup L where
  toFun := trotterFun X Y
  map_add' := trotterFun_map_add X Y
  continuous_toFun := continuous_trotterFun X Y

noncomputable instance : Add (OneParamSubgroup L) := ⟨OneParamSubgroup.add⟩

theorem add_apply_eq_trotterFun (X Y : OneParamSubgroup L) (t : ℝ) :
    (X + Y) t = trotterFun X Y t := rfl

/-- Pointwise convergence of the Lie–Trotter product for small `|t| ≤ trotterRadius X Y`. -/
theorem tendsto_trotter_add (X Y : OneParamSubgroup L) {t : ℝ} (ht : |t| ≤ trotterRadius X Y) :
    Tendsto (fun n : ℕ ↦ (X (t / (n : ℝ)) * Y (t / (n : ℝ))) ^ n)
      atTop (𝓝 ((X + Y) t)) := by
  rw [add_apply_eq_trotterFun, trotterFun_eq_local X Y ht]
  refine (tendsto_trotterLocal X Y ht).congr' ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  simp [trotterApprox, hn0]

/-- **Quadratic Baker–Campbell–Hausdorff estimate** for `OneParamSubgroup L`:
for `|t| ≤ trotterRadius X Y`,
`L.len (X t * Y t * ((X + Y) t)⁻¹) ≤ L.bchConst * |t|^2 * ‖X‖ * ‖Y‖`. -/
theorem len_mul_mul_inv_add_le (X Y : OneParamSubgroup L) {t : ℝ}
    (ht : |t| ≤ trotterRadius X Y) :
    L.len (X t * Y t * ((X + Y) t)⁻¹) ≤ L.bchConst * |t| ^ 2 * ‖X‖ * ‖Y‖ := by
  have h1 := trotterLocal_err_le X Y ht zero_lt_one
  have hinv : L.len (X t * Y t * ((X + Y) t)⁻¹) =
      L.len (trotterLocal X Y t * (trotterApprox X Y 1 t)⁻¹) := by
    rw [add_apply_eq_trotterFun, trotterFun_eq_local X Y ht, ← L.len_inv]
    congr 1
    simp only [trotterApprox, one_ne_zero, ↓reduceIte, Nat.cast_one, div_one, pow_one]
    group
  rw [hinv]
  calc L.len (trotterLocal X Y t * (trotterApprox X Y 1 t)⁻¹)
      ≤ L.bchConst * (1 / ((1 : ℕ) : ℝ)) * (|t| * ‖X‖) * (|t| * ‖Y‖) := h1
    _ = L.bchConst * |t| ^ 2 * ‖X‖ * ‖Y‖ := by
        simp only [Nat.cast_one, div_one]; ring

/-- Triangle inequality for the speed norm: `‖X + Y‖ ≤ ‖X‖ + ‖Y‖`. -/
theorem norm_add_le' (X Y : OneParamSubgroup L) : ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ := by
  refine norm_le_iff.mpr fun t ht ↦ ?_
  set T := trotterRadius X Y
  obtain ⟨m, hm⟩ := exists_nat_gt (t / T)
  set M : ℕ := max m 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right m 1)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM_gt : t / T < (M : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
  have htM : |t / (M : ℝ)| ≤ T := by
    rw [abs_of_pos (div_pos ht hMR), div_le_iff₀ hMR]
    have := (div_lt_iff₀ (trotterRadius_pos X Y)).mp hM_gt
    linarith
  have hsmall := trotterLocal_len_le X Y htM
  have heq : (X + Y) t = trotterLocal X Y (t / (M : ℝ)) ^ M := by
    rw [add_apply_eq_trotterFun]
    exact trotterFun_eq_pow X Y t hM (by rwa [abs_of_pos ht, ← abs_of_pos (div_pos ht hMR)])
  rw [heq]
  calc L.len (trotterLocal X Y (t / (M : ℝ)) ^ M)
      ≤ (M : ℝ) * L.len (trotterLocal X Y (t / (M : ℝ))) := L.len_pow_le _ M
    _ ≤ (M : ℝ) * (|t / (M : ℝ)| * (‖X‖ + ‖Y‖)) :=
        mul_le_mul_of_nonneg_left hsmall hMR.le
    _ = t * (‖X‖ + ‖Y‖) := by
        rw [abs_of_pos (div_pos ht hMR)]; field_simp [hMR.ne']

theorem zero_add' (X : OneParamSubgroup L) : 0 + X = X := by
  refine eq_of_len_mul_inv_o_t fun ε hε ↦
    ⟨trotterRadius 0 X, trotterRadius_pos 0 X, fun t ht hle ↦ ?_⟩
  have h := len_mul_mul_inv_add_le (0 : OneParamSubgroup L) X (by rwa [abs_of_pos ht])
  rw [zero_apply, one_mul, norm_zero', mul_zero, zero_mul] at h
  have hinv : L.len ((0 + X) t * (X t)⁻¹) = L.len (X t * ((0 + X) t)⁻¹) := by
    rw [← L.len_inv]; congr 1; group
  rw [hinv]
  exact h.trans (mul_nonneg hε.le ht.le)

theorem add_zero' (X : OneParamSubgroup L) : X + 0 = X := by
  refine eq_of_len_mul_inv_o_t fun ε hε ↦
    ⟨trotterRadius X 0, trotterRadius_pos X 0, fun t ht hle ↦ ?_⟩
  have h := len_mul_mul_inv_add_le X (0 : OneParamSubgroup L) (by rwa [abs_of_pos ht])
  rw [zero_apply, mul_one, norm_zero', mul_zero] at h
  have hinv : L.len ((X + 0) t * (X t)⁻¹) = L.len (X t * ((X + 0) t)⁻¹) := by
    rw [← L.len_inv]; congr 1; group
  rw [hinv]
  exact h.trans (mul_nonneg hε.le ht.le)

theorem add_comm' (X Y : OneParamSubgroup L) : X + Y = Y + X := by
  refine eq_of_len_mul_inv_o_t fun ε hε ↦ ?_
  set M : ℝ := (2 * L.bchConst + L.C₀) * ‖X‖ * ‖Y‖ + 1
  have hM_pos : 0 < M := by
    have := mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two L.bchConst_nonneg)
      L.hC₀_nonneg) X.norm_nonneg') Y.norm_nonneg'
    linarith
  set t₀ : ℝ := min (trotterRadius X Y) (min (trotterRadius Y X) (ε / M))
  refine ⟨t₀,
    lt_min (trotterRadius_pos X Y) (lt_min (trotterRadius_pos Y X) (div_pos hε hM_pos)),
    fun t ht hle ↦ ?_⟩
  have ht1 : |t| ≤ trotterRadius X Y := by
    rw [abs_of_pos ht]; exact hle.trans (min_le_left _ _)
  have ht2 : |t| ≤ trotterRadius Y X := by
    rw [abs_of_pos ht]; exact hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : t ≤ ε / M := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb1 := len_mul_mul_inv_add_le X Y ht1
  have hb2 := len_mul_mul_inv_add_le Y X ht2
  have hXt : L.len (X t) ≤ L.r₀ := by
    calc L.len (X t) ≤ |t| * ‖X‖ := X.len_apply_le t
      _ ≤ trotterRadius X Y * (‖X‖ + ‖Y‖ + 1) :=
          mul_le_mul ht1 (by linarith [Y.norm_nonneg']) X.norm_nonneg' (trotterRadius_pos X Y).le
      _ = L.bchRadius := div_mul_cancel₀ _ (by linarith [X.norm_nonneg', Y.norm_nonneg'])
      _ ≤ L.r₀ := L.bchRadius_le_r₀
  have hYt : L.len (Y t) ≤ L.r₀ := by
    calc L.len (Y t) ≤ |t| * ‖Y‖ := Y.len_apply_le t
      _ ≤ trotterRadius X Y * (‖X‖ + ‖Y‖ + 1) :=
          mul_le_mul ht1 (by linarith [X.norm_nonneg']) Y.norm_nonneg' (trotterRadius_pos X Y).le
      _ = L.bchRadius := div_mul_cancel₀ _ (by linarith [X.norm_nonneg', Y.norm_nonneg'])
      _ ≤ L.r₀ := L.bchRadius_le_r₀
  have hcomm : L.len ((X t * Y t) * (Y t * X t)⁻¹) ≤ L.C₀ * t ^ 2 * ‖X‖ * ‖Y‖ := by
    have hrew : (X t * Y t) * (Y t * X t)⁻¹ = X t * Y t * (X t)⁻¹ * (Y t)⁻¹ := by group
    rw [hrew]
    calc L.len (X t * Y t * (X t)⁻¹ * (Y t)⁻¹)
        ≤ L.C₀ * L.len (X t) * L.len (Y t) := L.commutator_le (X t) (Y t) hXt hYt
      _ ≤ L.C₀ * (t * ‖X‖) * (t * ‖Y‖) := by
          have h1 : L.len (X t) ≤ t * ‖X‖ := by simpa [abs_of_pos ht] using X.len_apply_le t
          have h2 : L.len (Y t) ≤ t * ‖Y‖ := by simpa [abs_of_pos ht] using Y.len_apply_le t
          have h3 := mul_le_mul_of_nonneg_left h1 L.hC₀_nonneg
          exact mul_le_mul h3 h2 (L.len_nonneg _)
            (mul_nonneg L.hC₀_nonneg (mul_nonneg ht.le X.norm_nonneg'))
      _ = L.C₀ * t ^ 2 * ‖X‖ * ‖Y‖ := by ring
  have hsplit : (X + Y) t * ((Y + X) t)⁻¹ =
      (X t * Y t * ((X + Y) t)⁻¹)⁻¹ *
        (((X t * Y t) * (Y t * X t)⁻¹) * (Y t * X t * ((Y + X) t)⁻¹)) := by group
  rw [hsplit]
  have htri1 := L.len_mul_le (X t * Y t * ((X + Y) t)⁻¹)⁻¹
    (((X t * Y t) * (Y t * X t)⁻¹) * (Y t * X t * ((Y + X) t)⁻¹))
  have htri2 := L.len_mul_le ((X t * Y t) * (Y t * X t)⁻¹) (Y t * X t * ((Y + X) t)⁻¹)
  rw [L.len_inv] at htri1
  rw [abs_of_pos ht] at hb1 hb2
  calc L.len ((X t * Y t * ((X + Y) t)⁻¹)⁻¹ *
          (((X t * Y t) * (Y t * X t)⁻¹) * (Y t * X t * ((Y + X) t)⁻¹)))
      ≤ L.len (X t * Y t * ((X + Y) t)⁻¹) +
          (L.len ((X t * Y t) * (Y t * X t)⁻¹) +
            L.len (Y t * X t * ((Y + X) t)⁻¹)) := by linarith
    _ ≤ L.bchConst * t ^ 2 * ‖X‖ * ‖Y‖ +
          (L.C₀ * t ^ 2 * ‖X‖ * ‖Y‖ +
            L.bchConst * t ^ 2 * ‖Y‖ * ‖X‖) := by linarith
    _ = ((2 * L.bchConst + L.C₀) * ‖X‖ * ‖Y‖) * t * t := by ring
    _ ≤ M * t * t := by
        have hleM : (2 * L.bchConst + L.C₀) * ‖X‖ * ‖Y‖ ≤ M := by
          simp only [M]; linarith
        nlinarith [ht]
    _ = (M * t) * t := by ring
    _ ≤ ε * t := by
        have hMt : M * t ≤ ε := by
          have := (le_div_iff₀' hM_pos).mp ht3
          linarith
        exact mul_le_mul_of_nonneg_right hMt ht.le

theorem add_assoc' (X Y Z : OneParamSubgroup L) : (X + Y) + Z = X + (Y + Z) := by
  refine eq_of_len_mul_inv_o_t fun ε hε ↦ ?_
  set S : ℝ := ‖X + Y‖ * ‖Z‖ + ‖X‖ * ‖Y‖ + L.conjConst * ‖Y‖ * ‖Z‖ + ‖X‖ * ‖Y + Z‖
  set M : ℝ := L.bchConst * S + 1
  have hS_nn : 0 ≤ S := by
    have h1 : 0 ≤ ‖X + Y‖ * ‖Z‖ := mul_nonneg (X + Y).norm_nonneg' Z.norm_nonneg'
    have h2 : 0 ≤ ‖X‖ * ‖Y‖ := mul_nonneg X.norm_nonneg' Y.norm_nonneg'
    have h3 : 0 ≤ L.conjConst * ‖Y‖ * ‖Z‖ :=
      mul_nonneg (mul_nonneg L.conjConst_pos.le Y.norm_nonneg') Z.norm_nonneg'
    have h4 : 0 ≤ ‖X‖ * ‖Y + Z‖ := mul_nonneg X.norm_nonneg' (Y + Z).norm_nonneg'
    simp only [S]; linarith
  have hM_pos : 0 < M := by
    have := mul_nonneg L.bchConst_nonneg hS_nn
    simp only [M]; linarith
  set T₀ : ℝ := min (min (trotterRadius (X + Y) Z) (trotterRadius X Y))
    (min (trotterRadius Y Z) (trotterRadius X (Y + Z)))
  have hT₀_pos : 0 < T₀ := lt_min (lt_min (trotterRadius_pos _ _) (trotterRadius_pos _ _))
    (lt_min (trotterRadius_pos _ _) (trotterRadius_pos _ _))
  set t₀ : ℝ := min T₀ (min 1 (min (L.r₀ / M) (ε / M)))
  refine ⟨t₀, lt_min hT₀_pos (lt_min zero_lt_one (lt_min (div_pos L.hr₀_pos hM_pos)
    (div_pos hε hM_pos))), fun t ht hle ↦ ?_⟩
  have htT₀ : |t| ≤ T₀ := by rw [abs_of_pos ht]; exact hle.trans (min_le_left _ _)
  have ht1 : |t| ≤ trotterRadius (X + Y) Z :=
    htT₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : |t| ≤ trotterRadius X Y :=
    htT₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : |t| ≤ trotterRadius Y Z :=
    htT₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : |t| ≤ trotterRadius X (Y + Z) :=
    htT₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht_le1 : t ≤ 1 := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_r₀ : t ≤ L.r₀ / M :=
    hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_eps : t ≤ ε / M :=
    hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hb1 := len_mul_mul_inv_add_le (X + Y) Z ht1
  have hb2 := len_mul_mul_inv_add_le X Y ht2
  have hb3 := len_mul_mul_inv_add_le Y Z ht3
  have hb4 := len_mul_mul_inv_add_le X (Y + Z) ht4
  rw [abs_of_pos ht] at hb1 hb2 hb3 hb4
  have hXt : L.len (X t) ≤ L.r₀ := by
    calc L.len (X t) ≤ |t| * ‖X‖ := X.len_apply_le t
      _ ≤ trotterRadius X Y * (‖X‖ + ‖Y‖ + 1) :=
          mul_le_mul ht2 (by linarith [Y.norm_nonneg']) X.norm_nonneg' (trotterRadius_pos X Y).le
      _ = L.bchRadius := div_mul_cancel₀ _ (by linarith [X.norm_nonneg', Y.norm_nonneg'])
      _ ≤ L.r₀ := L.bchRadius_le_r₀
  have hYZ_r₀ : L.len (Y t * Z t * ((Y + Z) t)⁻¹) ≤ L.r₀ := by
    have hcoeff : L.bchConst * ‖Y‖ * ‖Z‖ ≤ M := by
      have h1 : 0 ≤ ‖X + Y‖ * ‖Z‖ := mul_nonneg (X + Y).norm_nonneg' Z.norm_nonneg'
      have h2 : 0 ≤ ‖X‖ * ‖Y‖ := mul_nonneg X.norm_nonneg' Y.norm_nonneg'
      have h4 : 0 ≤ ‖X‖ * ‖Y + Z‖ := mul_nonneg X.norm_nonneg' (Y + Z).norm_nonneg'
      have h3 : ‖Y‖ * ‖Z‖ ≤ L.conjConst * ‖Y‖ * ‖Z‖ := by
        have := L.one_le_conjConst
        nlinarith [mul_nonneg Y.norm_nonneg' Z.norm_nonneg']
      have hsum : ‖Y‖ * ‖Z‖ ≤ S := by simp only [S]; linarith
      have := mul_le_mul_of_nonneg_left hsum L.bchConst_nonneg
      simp only [M]; linarith
    have ht2_le : t ^ 2 ≤ t := by nlinarith
    calc L.len (Y t * Z t * ((Y + Z) t)⁻¹)
        ≤ L.bchConst * t ^ 2 * ‖Y‖ * ‖Z‖ := hb3
      _ = (L.bchConst * ‖Y‖ * ‖Z‖) * t ^ 2 := by ring
      _ ≤ M * t := by nlinarith [ht, ht2_le, hM_pos]
      _ ≤ L.r₀ := by have := (le_div_iff₀' hM_pos).mp ht_r₀; linarith
  have hconj3 : L.len (X t * (Y t * Z t * ((Y + Z) t)⁻¹) * (X t)⁻¹) ≤
      L.conjConst * (L.bchConst * t ^ 2 * ‖Y‖ * ‖Z‖) :=
    (L.len_conj_le hXt hYZ_r₀).trans (mul_le_mul_of_nonneg_left hb3 L.conjConst_pos.le)
  have hsplit : ((X + Y) + Z) t * ((X + (Y + Z)) t)⁻¹ =
      ((X + Y) t * Z t * (((X + Y) + Z) t)⁻¹)⁻¹ *
        (((X t * Y t * ((X + Y) t)⁻¹)⁻¹ *
          (X t * (Y t * Z t * ((Y + Z) t)⁻¹) * (X t)⁻¹)) *
          (X t * (Y + Z) t * ((X + (Y + Z)) t)⁻¹)) := by group
  rw [hsplit]
  have e1 := L.len_mul_le ((X + Y) t * Z t * (((X + Y) + Z) t)⁻¹)⁻¹
    (((X t * Y t * ((X + Y) t)⁻¹)⁻¹ *
      (X t * (Y t * Z t * ((Y + Z) t)⁻¹) * (X t)⁻¹)) *
      (X t * (Y + Z) t * ((X + (Y + Z)) t)⁻¹))
  have e2 := L.len_mul_le ((X t * Y t * ((X + Y) t)⁻¹)⁻¹ *
      (X t * (Y t * Z t * ((Y + Z) t)⁻¹) * (X t)⁻¹))
      (X t * (Y + Z) t * ((X + (Y + Z)) t)⁻¹)
  have e3 := L.len_mul_le (X t * Y t * ((X + Y) t)⁻¹)⁻¹
      (X t * (Y t * Z t * ((Y + Z) t)⁻¹) * (X t)⁻¹)
  rw [L.len_inv] at e1 e3
  calc L.len (((X + Y) t * Z t * (((X + Y) + Z) t)⁻¹)⁻¹ *
          (((X t * Y t * ((X + Y) t)⁻¹)⁻¹ *
            (X t * (Y t * Z t * ((Y + Z) t)⁻¹) * (X t)⁻¹)) *
            (X t * (Y + Z) t * ((X + (Y + Z)) t)⁻¹)))
      ≤ L.len ((X + Y) t * Z t * (((X + Y) + Z) t)⁻¹) +
          L.len (X t * Y t * ((X + Y) t)⁻¹) +
          L.len (X t * (Y t * Z t * ((Y + Z) t)⁻¹) * (X t)⁻¹) +
          L.len (X t * (Y + Z) t * ((X + (Y + Z)) t)⁻¹) := by linarith
    _ ≤ L.bchConst * t ^ 2 * ‖X + Y‖ * ‖Z‖ +
          L.bchConst * t ^ 2 * ‖X‖ * ‖Y‖ +
          L.conjConst * (L.bchConst * t ^ 2 * ‖Y‖ * ‖Z‖) +
          L.bchConst * t ^ 2 * ‖X‖ * ‖Y + Z‖ := by linarith
    _ = (L.bchConst * S) * t * t := by simp only [S]; ring
    _ ≤ M * t * t := by
        have hleM : L.bchConst * S ≤ M := by simp only [M]; linarith
        nlinarith [ht]
    _ = (M * t) * t := by ring
    _ ≤ ε * t := by
        have hMt : M * t ≤ ε := by
          have := (le_div_iff₀' hM_pos).mp ht_eps; linarith
        exact mul_le_mul_of_nonneg_right hMt ht.le

theorem neg_add_cancel' (X : OneParamSubgroup L) : -X + X = 0 := by
  refine eq_of_len_mul_inv_o_t fun ε hε ↦ ?_
  set M : ℝ := L.bchConst * ‖X‖ ^ 2 + 1
  have hM_pos : 0 < M := by have := mul_nonneg L.bchConst_nonneg (sq_nonneg ‖X‖); linarith
  set t₀ : ℝ := min (trotterRadius (-X) X) (ε / M)
  refine ⟨t₀, lt_min (trotterRadius_pos _ _) (div_pos hε hM_pos), fun t ht hle ↦ ?_⟩
  have ht1 : |t| ≤ trotterRadius (-X) X := by
    rw [abs_of_pos ht]; exact hle.trans (min_le_left _ _)
  have ht2 : t ≤ ε / M := hle.trans (min_le_right _ _)
  have hb := len_mul_mul_inv_add_le (-X) X ht1
  simp only [neg_apply, X.map_neg, inv_mul_cancel, one_mul, L.len_inv, norm_neg',
    abs_of_pos ht] at hb
  simp only [zero_apply, inv_one, mul_one]
  calc L.len ((-X + X) t)
      ≤ L.bchConst * t ^ 2 * ‖X‖ * ‖X‖ := hb
    _ = (L.bchConst * ‖X‖ ^ 2) * t * t := by ring
    _ ≤ M * t * t := by
        have : L.bchConst * ‖X‖ ^ 2 ≤ M := by simp only [M]; linarith
        nlinarith [ht]
    _ = (M * t) * t := by ring
    _ ≤ ε * t := by
        have hMt : M * t ≤ ε := by
          have := (le_div_iff₀' hM_pos).mp ht2; linarith
        exact mul_le_mul_of_nonneg_right hMt ht.le

theorem smul_add' (a : ℝ) (X Y : OneParamSubgroup L) :
    a • (X + Y) = a • X + a • Y := by
  rcases eq_or_ne a 0 with rfl | ha
  · have h0 : ∀ Z : OneParamSubgroup L, (0 : ℝ) • Z = 0 := fun Z ↦ by ext t; simp
    rw [h0, h0, h0, zero_add']
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    refine eq_of_len_mul_inv_o_t fun ε hε ↦ ?_
    set M : ℝ := 2 * L.bchConst * |a| ^ 2 * ‖X‖ * ‖Y‖ + 1
    have hM_pos : 0 < M := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two L.bchConst_nonneg)
        (sq_nonneg |a|)) X.norm_nonneg') Y.norm_nonneg'
      linarith
    set t₀ : ℝ :=
      min (trotterRadius X Y / |a|) (min (trotterRadius (a • X) (a • Y)) (ε / M))
    refine ⟨t₀, lt_min (div_pos (trotterRadius_pos X Y) ha_pos)
      (lt_min (trotterRadius_pos _ _) (div_pos hε hM_pos)), fun t ht hle ↦ ?_⟩
    have hat : |a * t| ≤ trotterRadius X Y := by
      rw [abs_mul, abs_of_pos ht]
      have h1 : t ≤ trotterRadius X Y / |a| := hle.trans (min_le_left _ _)
      have := (le_div_iff₀' ha_pos).mp h1
      linarith
    have ht2 : |t| ≤ trotterRadius (a • X) (a • Y) := by
      rw [abs_of_pos ht]; exact hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : t ≤ ε / M := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hb1 := len_mul_mul_inv_add_le X Y hat
    have hb2 := len_mul_mul_inv_add_le (a • X) (a • Y) ht2
    rw [abs_mul, abs_of_pos ht] at hb1
    rw [abs_of_pos ht, norm_smul', norm_smul'] at hb2
    have hsplit : (a • (X + Y)) t * ((a • X + a • Y) t)⁻¹ =
        (X (a * t) * Y (a * t) * ((X + Y) (a * t))⁻¹)⁻¹ *
          ((a • X) t * (a • Y) t * ((a • X + a • Y) t)⁻¹) := by
      simp only [smul_apply]; group
    rw [hsplit]
    have htri := L.len_mul_le (X (a * t) * Y (a * t) * ((X + Y) (a * t))⁻¹)⁻¹
      ((a • X) t * (a • Y) t * ((a • X + a • Y) t)⁻¹)
    rw [L.len_inv] at htri
    calc L.len ((X (a * t) * Y (a * t) * ((X + Y) (a * t))⁻¹)⁻¹ *
            ((a • X) t * (a • Y) t * ((a • X + a • Y) t)⁻¹))
        ≤ L.len (X (a * t) * Y (a * t) * ((X + Y) (a * t))⁻¹) +
            L.len ((a • X) t * (a • Y) t * ((a • X + a • Y) t)⁻¹) := htri
      _ ≤ L.bchConst * (|a| * t) ^ 2 * ‖X‖ * ‖Y‖ +
            L.bchConst * t ^ 2 * (|a| * ‖X‖) * (|a| * ‖Y‖) := add_le_add hb1 hb2
      _ = (2 * L.bchConst * |a| ^ 2 * ‖X‖ * ‖Y‖) * t * t := by ring
      _ ≤ M * t * t := by
          have : 2 * L.bchConst * |a| ^ 2 * ‖X‖ * ‖Y‖ ≤ M := by simp only [M]; linarith
          nlinarith [ht]
      _ = (M * t) * t := by ring
      _ ≤ ε * t := by
          have hMt : M * t ≤ ε := by
            have := (le_div_iff₀' hM_pos).mp ht3; linarith
          exact mul_le_mul_of_nonneg_right hMt ht.le

theorem add_smul' (a b : ℝ) (X : OneParamSubgroup L) :
    (a + b) • X = a • X + b • X := by
  refine eq_of_len_mul_inv_o_t fun ε hε ↦ ?_
  set M : ℝ := L.bchConst * |a| * |b| * ‖X‖ ^ 2 + 1
  have hM_pos : 0 < M := by
    have := mul_nonneg (mul_nonneg (mul_nonneg L.bchConst_nonneg (abs_nonneg a)) (abs_nonneg b))
      (sq_nonneg ‖X‖)
    linarith
  set t₀ : ℝ := min (trotterRadius (a • X) (b • X)) (ε / M)
  refine ⟨t₀, lt_min (trotterRadius_pos _ _) (div_pos hε hM_pos), fun t ht hle ↦ ?_⟩
  have ht1 : |t| ≤ trotterRadius (a • X) (b • X) := by
    rw [abs_of_pos ht]; exact hle.trans (min_le_left _ _)
  have ht2 : t ≤ ε / M := hle.trans (min_le_right _ _)
  have hb := len_mul_mul_inv_add_le (a • X) (b • X) ht1
  rw [abs_of_pos ht, norm_smul', norm_smul'] at hb
  have heq : ((a + b) • X) t = (a • X) t * (b • X) t := by
    simp only [smul_apply, add_mul, X.map_add]
  rw [heq]
  calc L.len ((a • X) t * (b • X) t * ((a • X + b • X) t)⁻¹)
      ≤ L.bchConst * t ^ 2 * (|a| * ‖X‖) * (|b| * ‖X‖) := hb
    _ = (L.bchConst * |a| * |b| * ‖X‖ ^ 2) * t * t := by ring
    _ ≤ M * t * t := by
        have : L.bchConst * |a| * |b| * ‖X‖ ^ 2 ≤ M := by simp only [M]; linarith
        nlinarith [ht]
    _ = (M * t) * t := by ring
    _ ≤ ε * t := by
        have hMt : M * t ≤ ε := by
          have := (le_div_iff₀' hM_pos).mp ht2; linarith
        exact mul_le_mul_of_nonneg_right hMt ht.le

/-- `AddCommGroup` structure on `OneParamSubgroup L` via Lie–Trotter addition. -/
noncomputable instance instAddCommGroup : AddCommGroup (OneParamSubgroup L) where
  add := (· + ·)
  zero := 0
  neg := (-·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := add_assoc'
  zero_add := zero_add'
  add_zero := add_zero'
  add_comm := add_comm'
  neg_add_cancel := neg_add_cancel'

/-- `NormedAddCommGroup` structure on `OneParamSubgroup L` induced by the Fekete speed norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (OneParamSubgroup L) where
  dist X Y := ‖-X + Y‖
  dist_self X := by rw [neg_add_cancel, norm_zero']
  dist_comm X Y := by
    have h : -Y + X = -(-X + Y) := by abel
    rw [h, norm_neg']
  dist_triangle X Y Z := by
    have h : -X + Z = (-X + Y) + (-Y + Z) := by abel
    rw [h]
    exact norm_add_le' _ _
  eq_of_dist_eq_zero {X Y} h := by
    have h0 : -X + Y = 0 := eq_zero_of_norm_eq_zero h
    have := congrArg (X + ·) h0
    simpa [add_assoc] using this.symm
  dist_eq _ _ := rfl

/-- Real `NormedSpace` structure on `OneParamSubgroup L`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (OneParamSubgroup L) where
  one_smul X := by ext t; simp
  mul_smul a b X := by ext t; simp; congr 1; ring
  smul_zero a := by ext t; simp
  smul_add := smul_add'
  add_smul := add_smul'
  zero_smul X := by ext t; simp
  norm_smul_le a X := by rw [norm_smul', Real.norm_eq_abs]

end TrotterAddition

section FiniteDimensionality

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] {L : GleasonLength G}

/-- Compactness of a sufficiently small closed ball in `OneParamSubgroup L`, proved via
diagonal extraction on `ℚ`, equicontinuous extension to `ℝ`, and the quadratic BCH bound at
`t = 1 / m`. -/
theorem isCompact_closedBall_small :
    ∃ R > 0, IsCompact (Metric.closedBall (0 : OneParamSubgroup L) R) := by
  obtain ⟨r_c, hr_c_pos, _, hr_c_comp⟩ := L.exists_compact_closedBall
  set R : ℝ := min (r_c / 2) (min (L.r₀ / 4) (L.bchRadius / 2))
  have hR_pos : 0 < R := lt_min (half_pos hr_c_pos) (lt_min (by linarith [L.hr₀_pos])
    (half_pos L.bchRadius_pos))
  have hR_rc : R ≤ r_c := (min_le_left _ _).trans (half_le_self hr_c_pos.le)
  have hR_r₀ : 2 * R ≤ L.r₀ / 2 := by
    have h1 : R ≤ L.r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  refine ⟨R, hR_pos, isCompact_iff_isSeqCompact.mpr fun X hXR ↦ ?_⟩
  have hXnorm : ∀ n : ℕ, ‖X n‖ ≤ R := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hXR n
  obtain ⟨e, he_surj⟩ := exists_surjective_nat ℚ
  let k_seq (m : ℕ) : ℕ := Nat.ceil |(e m : ℝ)| + 1
  have hk_pos : ∀ m : ℕ, 0 < k_seq m := fun m ↦ Nat.succ_pos _
  let K (m : ℕ) : Set G := (fun g : G ↦ g ^ k_seq m) '' {g : G | L.len g ≤ r_c}
  have hK_comp : ∀ m : ℕ, IsCompact (K m) := fun m ↦
    hr_c_comp.image (continuous_pow (k_seq m))
  have hf_mem : ∀ m n : ℕ, X n (e m : ℝ) ∈ K m := fun m n ↦ by
    have hkR : (0 : ℝ) < (k_seq m : ℝ) := by exact_mod_cast hk_pos m
    have hdiv_le1 : |(e m : ℝ) / (k_seq m : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hkR, div_le_one hkR]
      have hceil : |(e m : ℝ)| ≤ (Nat.ceil |(e m : ℝ)| : ℝ) := Nat.le_ceil _
      have hcast : (k_seq m : ℝ) = (Nat.ceil |(e m : ℝ)| : ℝ) + 1 := by
        simp only [k_seq, Nat.cast_add, Nat.cast_one]
      linarith
    refine ⟨X n ((e m : ℝ) / (k_seq m : ℝ)), ?_, ?_⟩
    · change L.len (X n ((e m : ℝ) / (k_seq m : ℝ))) ≤ r_c
      calc L.len (X n ((e m : ℝ) / (k_seq m : ℝ)))
          ≤ |(e m : ℝ) / (k_seq m : ℝ)| * ‖X n‖ := (X n).len_apply_le _
        _ ≤ 1 * R := mul_le_mul hdiv_le1 (hXnorm n) (X n).norm_nonneg' zero_le_one
        _ ≤ r_c := by rw [one_mul]; exact hR_rc
    · dsimp only
      rw [← (X n).map_nsmul, mul_div_cancel₀ _ hkR.ne']
  obtain ⟨φ, hφ_mono, hφ_conv⟩ := L.exists_diag_subseq hK_comp hf_mem
  have hrat_lim : ∀ q : ℚ, ∃ a : G, Tendsto (fun n ↦ X (φ n) (q : ℝ)) atTop (𝓝 a) := by
    intro q
    obtain ⟨m, hm⟩ := he_surj q
    obtain ⟨a, _, ha⟩ := hφ_conv m
    exact ⟨a, by rwa [hm] at ha⟩
  let g : ℚ → G := fun q ↦ (hrat_lim q).choose
  have hg_tend : ∀ q : ℚ, Tendsto (fun n ↦ X (φ n) (q : ℝ)) atTop (𝓝 (g q)) := fun q ↦
    (hrat_lim q).choose_spec
  have hg_lip : ∀ q₁ q₂ : ℚ, L.len (g q₁ * (g q₂)⁻¹) ≤ |(q₁ : ℝ) - (q₂ : ℝ)| * R := by
    intro q₁ q₂
    have hlen_tend :
        Tendsto (fun n ↦ L.len (X (φ n) (q₁ : ℝ) * (X (φ n) (q₂ : ℝ))⁻¹)) atTop
          (𝓝 (L.len (g q₁ * (g q₂)⁻¹))) :=
      L.continuous_len.continuousAt.tendsto.comp ((hg_tend q₁).mul (hg_tend q₂).inv)
    refine le_of_tendsto hlen_tend (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [← (X (φ n)).map_sub]
    exact ((X (φ n)).len_apply_le _).trans
      (mul_le_mul_of_nonneg_left (hXnorm (φ n)) (abs_nonneg _))
  have hg_add : ∀ q₁ q₂ : ℚ, g (q₁ + q₂) = g q₁ * g q₂ := fun q₁ q₂ ↦ by
    have h1 := hg_tend (q₁ + q₂)
    have h2 :
        Tendsto (fun n ↦ X (φ n) (q₁ : ℝ) * X (φ n) (q₂ : ℝ)) atTop (𝓝 (g q₁ * g q₂)) :=
      (hg_tend q₁).mul (hg_tend q₂)
    have heq : (fun n ↦ X (φ n) (((q₁ + q₂ : ℚ) : ℝ))) =
        fun n ↦ X (φ n) (q₁ : ℝ) * X (φ n) (q₂ : ℝ) := by
      ext n; rw [Rat.cast_add, (X (φ n)).map_add]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hg_zero : g 0 = 1 := by
    have h := hg_tend 0
    simp only [Rat.cast_zero, map_zero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  -- Explicit rational approximation `qApprox t k = ⌊(k + 1) * t⌋ / (k + 1)`.
  let qApprox (t : ℝ) (k : ℕ) : ℚ :=
    (Int.floor (((k + 1 : ℕ) : ℝ) * t) : ℚ) / ((k + 1 : ℕ) : ℚ)
  have hqApprox_dist :
      ∀ (t : ℝ) (k : ℕ), |(qApprox t k : ℝ) - t| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    intro t k
    have hkR : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hcast :
        (qApprox t k : ℝ) = (Int.floor (((k + 1 : ℕ) : ℝ) * t) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      simp [qApprox]
    rw [hcast]
    have hfl1 : (Int.floor (((k + 1 : ℕ) : ℝ) * t) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * t :=
      Int.floor_le _
    have hfl2 : ((k + 1 : ℕ) : ℝ) * t < (Int.floor (((k + 1 : ℕ) : ℝ) * t) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hkR]
      have : (-1 / ((k + 1 : ℕ) : ℝ) + t) * ((k + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * t - 1 := by field_simp [hkR.ne']; ring
      have h1 : -(1 / ((k + 1 : ℕ) : ℝ)) + t = -1 / ((k + 1 : ℕ) : ℝ) + t := by ring
      rw [h1, this]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hkR]
      have : (1 / ((k + 1 : ℕ) : ℝ) + t) * ((k + 1 : ℕ) : ℝ) =
          1 + ((k + 1 : ℕ) : ℝ) * t := by field_simp [hkR.ne']
      rw [this]; linarith
  have hex_Y : ∀ t : ℝ, ∃ a : G, Tendsto (fun k ↦ g (qApprox t k)) atTop (𝓝 a) := by
    intro t
    refine L.exists_tendsto_of_cauchy fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_gt : 2 * R / ε < ((m + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast; linarith
    have hn_gt : 2 * R / ε < ((n + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    have h1m : 1 / ((m + 1 : ℕ) : ℝ) < ε / (2 * R) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have := (div_lt_iff₀ hε).mp hm_gt; linarith
    have h1n : 1 / ((n + 1 : ℕ) : ℝ) < ε / (2 * R) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have := (div_lt_iff₀ hε).mp hn_gt; linarith
    have hdist : |(qApprox t m : ℝ) - (qApprox t n : ℝ)| ≤
        1 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
      calc |(qApprox t m : ℝ) - (qApprox t n : ℝ)|
          = |((qApprox t m : ℝ) - t) + (t - (qApprox t n : ℝ))| := by ring_nf
        _ ≤ |(qApprox t m : ℝ) - t| + |t - (qApprox t n : ℝ)| := abs_add_le _ _
        _ = |(qApprox t m : ℝ) - t| + |(qApprox t n : ℝ) - t| := by
            rw [abs_sub_comm t (qApprox t n : ℝ)]
        _ ≤ 1 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) :=
            add_le_add (hqApprox_dist t m) (hqApprox_dist t n)
    calc L.len (g (qApprox t m) * (g (qApprox t n))⁻¹)
        ≤ |(qApprox t m : ℝ) - (qApprox t n : ℝ)| * R := hg_lip _ _
      _ ≤ (1 / ((m + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ)) * R :=
          mul_le_mul_of_nonneg_right hdist hR_pos.le
      _ < (ε / (2 * R) + ε / (2 * R)) * R :=
          mul_lt_mul_of_pos_right (add_lt_add h1m h1n) hR_pos
      _ = ε := by field_simp [hR_pos.ne']; ring
  let Yfun : ℝ → G := fun t ↦ (hex_Y t).choose
  have hYfun_tend : ∀ t : ℝ, Tendsto (fun k ↦ g (qApprox t k)) atTop (𝓝 (Yfun t)) := by
    intro t; exact (hex_Y t).choose_spec
  have hYfun_lip : ∀ s t : ℝ, L.len (Yfun s * (Yfun t)⁻¹) ≤ |s - t| * R := fun s t ↦ by
    have hlen_t : Tendsto (fun k ↦ L.len (g (qApprox s k) * (g (qApprox t k))⁻¹)) atTop
        (𝓝 (L.len (Yfun s * (Yfun t)⁻¹))) :=
      L.continuous_len.continuousAt.tendsto.comp ((hYfun_tend s).mul (hYfun_tend t).inv)
    have hq_tend : ∀ u : ℝ, Tendsto (fun k ↦ (qApprox u k : ℝ)) atTop (𝓝 u) := by
      intro u
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hk_gt : 1 / ε < ((k + 1 : ℕ) : ℝ) := by
        have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; linarith
      have hlt : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hk_gt; linarith
      exact lt_of_le_of_lt (hqApprox_dist u k) hlt
    have hrhs_t : Tendsto (fun k ↦ |(qApprox s k : ℝ) - (qApprox t k : ℝ)| * R) atTop
        (𝓝 (|s - t| * R)) :=
      (((hq_tend s).sub (hq_tend t)).abs).mul_const R
    exact le_of_tendsto_of_tendsto hlen_t hrhs_t (Filter.Eventually.of_forall fun k ↦ hg_lip _ _)
  have hYfun_cont : Continuous Yfun := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, L.tendsto_iff, Metric.tendsto_nhds]
    intro ε hε
    have hmem : Metric.ball t₀ (ε / R) ∈ 𝓝 t₀ :=
      Metric.ball_mem_nhds t₀ (div_pos hε hR_pos)
    filter_upwards [hmem] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)]
    calc L.len (Yfun t * (Yfun t₀)⁻¹)
        ≤ |t - t₀| * R := hYfun_lip t t₀
      _ < (ε / R) * R := mul_lt_mul_of_pos_right ht hR_pos
      _ = ε := div_mul_cancel₀ ε hR_pos.ne'
  have hYfun_rat : ∀ q : ℚ, Yfun (q : ℝ) = g q := fun q ↦ by
    have hlen0 : L.len (Yfun (q : ℝ) * (g q)⁻¹) = 0 := by
      have htend : Tendsto (fun k ↦ L.len (g (qApprox (q : ℝ) k) * (g q)⁻¹)) atTop
          (𝓝 (L.len (Yfun (q : ℝ) * (g q)⁻¹))) :=
        L.continuous_len.continuousAt.tendsto.comp ((hYfun_tend (q : ℝ)).mul_const _)
      refine le_antisymm (le_of_tendsto_of_tendsto htend
        (show Tendsto (fun k : ℕ ↦ (1 / ((k + 1 : ℕ) : ℝ)) * R) atTop (𝓝 0) by
          simpa [Function.comp_def] using
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).mul_const R)
        (Filter.Eventually.of_forall fun k ↦
          (hg_lip (qApprox (q : ℝ) k) q).trans
            (mul_le_mul_of_nonneg_right (hqApprox_dist (q : ℝ) k) hR_pos.le))) (L.len_nonneg _)
    exact mul_inv_eq_one.mp ((L.len_eq_zero_iff).mp hlen0)
  have hYfun_add : ∀ s t : ℝ, Yfun (s + t) = Yfun s * Yfun t := by
    have hdense : DenseRange (fun pq : ℚ × ℚ ↦ ((pq.1 : ℝ), (pq.2 : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have heq :
        (fun p : ℝ × ℝ ↦ Yfun (p.1 + p.2)) = fun p : ℝ × ℝ ↦ Yfun p.1 * Yfun p.2 :=
      hdense.equalizer (hYfun_cont.comp (continuous_fst.add continuous_snd))
        ((hYfun_cont.comp continuous_fst).mul (hYfun_cont.comp continuous_snd))
        (funext fun pq ↦ by
          dsimp only [Function.comp_apply]
          rw [← Rat.cast_add, hYfun_rat, hYfun_rat, hYfun_rat, hg_add])
    intro s t
    exact congrFun heq (s, t)
  let Y : OneParamSubgroup L := ⟨Yfun, hYfun_add, hYfun_cont⟩
  have hY_norm : ‖Y‖ ≤ R := by
    refine norm_le_iff.mpr fun t ht ↦ ?_
    have h0 : Yfun 0 = 1 := by simpa [hg_zero] using hYfun_rat 0
    have hlip := hYfun_lip t 0
    rw [h0, inv_one, mul_one, sub_zero, abs_of_pos ht] at hlip
    exact hlip
  refine ⟨Y, by simpa [Metric.mem_closedBall, dist_zero_right] using hY_norm, φ, hφ_mono, ?_⟩
  -- Norm convergence `X (φ n) → Y` via `biLipschitz_lower` and quadratic BCH at `t = 1 / m`.
  rw [Metric.tendsto_nhds]
  intro ε hε
  set c₁ := biLipConst L
  have hc₁ : 0 < c₁ := biLipConst_pos L
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((2 * R + 1) / L.bchRadius)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (2 * L.bchConst * R ^ 2 / (c₁ * ε))
  set m : ℕ := max (max m₁ m₂) 1
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_rad : (2 * R + 1) / L.bchRadius < (m : ℝ) :=
    lt_of_lt_of_le hm₁ (by exact_mod_cast le_trans (le_max_left m₁ m₂) (le_max_left _ 1))
  have hm_err : 2 * L.bchConst * R ^ 2 / (c₁ * ε) < (m : ℝ) :=
    lt_of_lt_of_le hm₂ (by exact_mod_cast le_trans (le_max_right m₁ m₂) (le_max_left _ 1))
  have hbch_small : L.bchConst * R ^ 2 / (m : ℝ) < c₁ * ε / 2 := by
    rw [div_lt_div_iff₀ hmR zero_lt_two]
    have := (div_lt_iff₀ (mul_pos hc₁ hε)).mp hm_err
    linarith
  set q : ℚ := (1 : ℚ) / (m : ℚ)
  have hqR : (q : ℝ) = 1 / (m : ℝ) := by simp [q]
  have hq_tend :
      Tendsto (fun n ↦ L.len (X (φ n) (1 / (m : ℝ)) * (Y (1 / (m : ℝ)))⁻¹)) atTop (𝓝 0) := by
    have h1 := (L.tendsto_iff).mp (hg_tend q)
    have hYq : Y (q : ℝ) = g q := hYfun_rat q
    rw [← hqR, hYq]
    exact h1
  rw [Metric.tendsto_nhds] at hq_tend
  filter_upwards [hq_tend (c₁ * ε / (2 * (m : ℝ))) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (L.len_nonneg _)] at hn
  set Z : OneParamSubgroup L := X (φ n) - Y
  have hdist_eq : dist ((X ∘ φ) n) Y = ‖Z‖ := dist_eq_norm (X (φ n)) Y
  rw [hdist_eq]
  have hZ_norm : ‖Z‖ ≤ L.r₀ / 2 := by
    calc ‖Z‖ = ‖X (φ n) + -Y‖ := rfl
      _ ≤ ‖X (φ n)‖ + ‖-Y‖ := norm_add_le' _ _
      _ = ‖X (φ n)‖ + ‖Y‖ := by rw [norm_neg']
      _ ≤ R + R := add_le_add (hXnorm (φ n)) hY_norm
      _ = 2 * R := by ring
      _ ≤ L.r₀ / 2 := hR_r₀
  have hscaled_norm : ‖(1 / (m : ℝ)) • Z‖ ≤ L.r₀ / 2 := by
    rw [norm_smul', abs_of_pos (one_div_pos.mpr hmR)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have h1m : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 hmR.le
    calc 1 / (m : ℝ) * ‖Z‖ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right h1m Z.norm_nonneg'
      _ = ‖Z‖ := one_mul _
      _ ≤ L.r₀ / 2 := hZ_norm
  have hbi := biLipschitz_lower hscaled_norm
  rw [norm_smul', abs_of_pos (one_div_pos.mpr hmR), smul_apply, mul_one] at hbi
  have ht_rad : |1 / (m : ℝ)| ≤ trotterRadius (X (φ n)) (-Y) := by
    rw [abs_of_pos (one_div_pos.mpr hmR), trotterRadius_def, norm_neg']
    rw [div_le_div_iff₀ hmR (by linarith [(X (φ n)).norm_nonneg', Y.norm_nonneg'])]
    have hsum : ‖X (φ n)‖ + ‖Y‖ + 1 ≤ 2 * R + 1 := by linarith [hXnorm (φ n), hY_norm]
    have hmul := (div_lt_iff₀ L.bchRadius_pos).mp hm_rad
    linarith
  have hbch := len_mul_mul_inv_add_le (X (φ n)) (-Y) ht_rad
  rw [abs_of_pos (one_div_pos.mpr hmR), norm_neg', neg_apply, Y.map_neg] at hbch
  have hZ_eq : (X (φ n) + -Y) (1 / (m : ℝ)) = Z (1 / (m : ℝ)) := rfl
  rw [hZ_eq] at hbch
  have htri : L.len (Z (1 / (m : ℝ))) ≤
      L.len (X (φ n) (1 / (m : ℝ)) * (Y (1 / (m : ℝ)))⁻¹) +
        L.len (X (φ n) (1 / (m : ℝ)) * (Y (1 / (m : ℝ)))⁻¹ * (Z (1 / (m : ℝ)))⁻¹) := by
    have hsplit : Z (1 / (m : ℝ)) =
        (X (φ n) (1 / (m : ℝ)) * (Y (1 / (m : ℝ)))⁻¹ * (Z (1 / (m : ℝ)))⁻¹)⁻¹ *
          (X (φ n) (1 / (m : ℝ)) * (Y (1 / (m : ℝ)))⁻¹) := by group
    conv_lhs => rw [hsplit]
    have h := L.len_mul_le
      (X (φ n) (1 / (m : ℝ)) * (Y (1 / (m : ℝ)))⁻¹ * (Z (1 / (m : ℝ)))⁻¹)⁻¹
      (X (φ n) (1 / (m : ℝ)) * (Y (1 / (m : ℝ)))⁻¹)
    rw [L.len_inv] at h
    linarith
  have hbch_R : L.bchConst * (1 / (m : ℝ)) ^ 2 * ‖X (φ n)‖ * ‖Y‖ ≤
      L.bchConst * R ^ 2 / (m : ℝ) ^ 2 := by
    have hprod : ‖X (φ n)‖ * ‖Y‖ ≤ R ^ 2 := by
      rw [sq]; exact mul_le_mul (hXnorm (φ n)) hY_norm Y.norm_nonneg' hR_pos.le
    have h1 := mul_le_mul_of_nonneg_left hprod
      (mul_nonneg L.bchConst_nonneg (sq_nonneg (1 / (m : ℝ))))
    have hrew1 : L.bchConst * (1 / (m : ℝ)) ^ 2 * ‖X (φ n)‖ * ‖Y‖ =
        L.bchConst * (1 / (m : ℝ)) ^ 2 * (‖X (φ n)‖ * ‖Y‖) := by ring
    have hrew2 : L.bchConst * (1 / (m : ℝ)) ^ 2 * R ^ 2 = L.bchConst * R ^ 2 / (m : ℝ) ^ 2 := by
      ring
    rw [hrew1, ← hrew2]; exact h1
  have hmul_m : c₁ * ‖Z‖ ≤ (m : ℝ) * L.len (Z (1 / (m : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hbi hmR.le
    have hrew : (m : ℝ) * (c₁ * (1 / (m : ℝ) * ‖Z‖)) = c₁ * ‖Z‖ := by
      field_simp [hmR.ne']
    linarith
  have hterm1 :
      (m : ℝ) * L.len (X (φ n) (1 / (m : ℝ)) * (Y (1 / (m : ℝ)))⁻¹) < c₁ * ε / 2 := by
    have := mul_lt_mul_of_pos_left hn hmR
    have hrew : (m : ℝ) * (c₁ * ε / (2 * (m : ℝ))) = c₁ * ε / 2 := by
      field_simp [hmR.ne']
    linarith
  have hterm2 : (m : ℝ) * (L.bchConst * R ^ 2 / (m : ℝ) ^ 2) < c₁ * ε / 2 := by
    have hrew :
        (m : ℝ) * (L.bchConst * R ^ 2 / (m : ℝ) ^ 2) = L.bchConst * R ^ 2 / (m : ℝ) := by
      field_simp [hmR.ne']
    rw [hrew]; exact hbch_small
  have hc1_lt : c₁ * ‖Z‖ < c₁ * ε := by
    have hle1 : L.len (Z (1 / (m : ℝ))) ≤
        L.len (X (φ n) (1 / (m : ℝ)) * (Y (1 / (m : ℝ)))⁻¹) +
          L.bchConst * R ^ 2 / (m : ℝ) ^ 2 := by linarith
    have hle2 := mul_le_mul_of_nonneg_left hle1 hmR.le
    linarith
  exact lt_of_mul_lt_mul_left hc1_lt hc₁.le

/-- **Finite-dimensionality of the Lie algebra**: `OneParamSubgroup L` is a finite-dimensional real
normed space. -/
instance instFiniteDimensional : FiniteDimensional ℝ (OneParamSubgroup L) := by
  obtain ⟨R, hR_pos, hcomp⟩ := isCompact_closedBall_small (L := L)
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ hR_pos hcomp

end FiniteDimensionality

end OneParamSubgroup

end TopologicalGroup
