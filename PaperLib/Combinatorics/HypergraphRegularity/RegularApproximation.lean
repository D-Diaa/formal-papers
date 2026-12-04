/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.RefiningRegularity
import PaperLib.Combinatorics.HypergraphRegularity.GlobalRebalancing
import PaperLib.Combinatorics.HypergraphRegularity.PolyadicTower
import PaperLib.Combinatorics.HypergraphRegularity.PolyadicGraphBase
import PaperLib.Combinatorics.HypergraphRegularity.AddressPartition
import PaperLib.Combinatorics.HypergraphRegularity.AddressSpace
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rödl–Schacht Regular Approximation Lemma

This module completes the unconditional proof under standard Lean axioms of the Rödl–Schacht
Regular Approximation
Lemma for `k`-uniform hypergraphs (`k ≥ 2`) by closing the mutual induction between
`RefiningRL k` and `PartitionRAL k`.

## Main declarations

* `TauCeti.partitionRAL_of_refiningRL`: derives `PartitionRAL k` from `RefiningRL k` via an
  energy-increment tower on `colorEnergy` and `exists_global_rebalance_of_stable_pair`.
* `TauCeti.rodl_schacht_partition_ral`: the Partition Regular Approximation Lemma, proved
  unconditionally for all `k ≥ 2` by induction using `refiningRL_two`,
  `refiningRL_of_partitionRAL`, and `partitionRAL_of_refiningRL`.
* `TauCeti.rodl_schacht_regular_approximation`: the Rödl–Schacht Regular Approximation Lemma
  for a single `k`-uniform hypergraph `H`.
* `TauCeti.exists_regular_approximation_witness`: concrete non-vacuity witness for `k = 2`.
-/

open Finset
open scoped symmDiff

namespace TauCeti

open PartitePartitionFamily

/-! ### `RefiningRL k → PartitionRAL k` via Energy-Increment Tower -/

section TowerImplication

private lemma tower_scalar_bounds {s : ℕ} {ν' ε_min εP δP ε_D : ℝ}
    (hν'0 : 0 < ν') (hεmin0 : 0 < ε_min) (hεP0 : 0 < εP) (hεP1 : εP ≤ 1)
    (hεP_ge : ε_min ≤ εP) (hεD_sq : ε_D ≤ ε_min ^ 2 / 36) (hεD_6 : ε_D ≤ 1 / 6)
    (hδ_ν : δP ≤ ν' / (24 * (s : ℝ) + 8))
    (hδ_ε : δP ≤ εP ^ 2 / (4 * (9 * (s : ℝ) + 3)))
    (hδ_1 : δP ≤ 1 / (6 * (s : ℝ) + 6)) :
    (6 * (s : ℝ) + 2) * δP ≤ ν' / 4 ∧
    3 * (s : ℝ) * δP + 2 * ε_D ≤ 1 ∧
    3 * ε_D ≤ 1 ∧
    ((9 * (s : ℝ) + 3) * δP + 9 * ε_D) * (1 + 1 / εP) ≤ εP := by
  have h1 : (6 * (s : ℝ) + 2) * δP ≤ ν' / 4 := by
    have hm := mul_le_mul_of_nonneg_left hδ_ν (by positivity : (0 : ℝ) ≤ 6 * (s : ℝ) + 2)
    have hq : (6 * (s : ℝ) + 2) * (ν' / (24 * (s : ℝ) + 8)) = ν' / 4 := by field_simp; ring
    linarith only [hm, hq]
  have h2 : 3 * (s : ℝ) * δP + 2 * ε_D ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hδ_1 (by positivity : (0 : ℝ) ≤ 3 * (s : ℝ))
    have hd : 3 * (s : ℝ) * (1 / (6 * (s : ℝ) + 6)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith only [hm, hd, hεD_6]
  have h3 : 3 * ε_D ≤ 1 := by linarith only [hεD_6]
  have h4 : ((9 * (s : ℝ) + 3) * δP + 9 * ε_D) * (1 + 1 / εP) ≤ εP := by
    have ha : (9 * (s : ℝ) + 3) * δP ≤ εP ^ 2 / 4 := by
      have hm := mul_le_mul_of_nonneg_left hδ_ε (by positivity : (0 : ℝ) ≤ 9 * (s : ℝ) + 3)
      have hq : (9 * (s : ℝ) + 3) * (εP ^ 2 / (4 * (9 * (s : ℝ) + 3))) = εP ^ 2 / 4 := by
        field_simp
      linarith only [hm, hq]
    have hb : 9 * ε_D ≤ εP ^ 2 / 4 := by
      have hsq : ε_min ^ 2 ≤ εP ^ 2 := pow_le_pow_left₀ hεmin0.le hεP_ge 2
      linarith only [hεD_sq, hsq]
    have hc : 1 + 1 / εP ≤ 2 / εP := by
      rw [show (1 : ℝ) + 1 / εP = (εP + 1) / εP by field_simp]
      exact div_le_div_of_nonneg_right (by linarith only [hεP1]) hεP0.le
    have hm := mul_le_mul
      (by linarith only [ha, hb] : (9 * (s : ℝ) + 3) * δP + 9 * ε_D ≤ εP ^ 2 / 2)
      hc (by positivity) (by positivity)
    have hq : (εP ^ 2 / 2) * (2 / εP) = εP := by field_simp
    linarith only [hm, hq]
  exact ⟨h1, h2, h3, h4⟩

private lemma tower_card_bounds {k s n : ℕ} {δ_min δP ε_D c_lo : ℝ}
    (hk : 2 ≤ k) (hn_pos : 0 < n) (hδmin0 : 0 < δ_min) (hδ'_ge : δ_min ≤ δP)
    (hεD0 : 0 < ε_D) (hc_lo : 0 < c_lo)
    (hn_card : Nat.ceil (((1 : ℝ) + ((s + 2 : ℕ) : ℝ) + 1) /
      ((3 / 2 : ℝ) * (min δ_min ε_D) ^ 3 * c_lo)) + 1 ≤ n) :
    (1 : ℝ) + ((s + 2 : ℕ) : ℝ) + (n : ℝ) ^ (k - 1) <
      (3 / 2 : ℝ) * δP ^ 3 * (c_lo * (n : ℝ) ^ k) ∧
    (1 : ℝ) + (s : ℝ) + (n : ℝ) ^ (k - 1) <
      (3 / 2 : ℝ) * ε_D ^ 3 * (c_lo * (n : ℝ) ^ k) := by
  set B_den : ℝ := (3 / 2 : ℝ) * (min δ_min ε_D) ^ 3 * c_lo
  have hmin0 : 0 < min δ_min ε_D := lt_min hδmin0 hεD0
  have hB_den0 : 0 < B_den := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (k - 1) := one_le_pow₀ hn_ge1
  have hceil : ((1 : ℝ) + ((s + 2 : ℕ) : ℝ) + 1) / B_den < (n : ℝ) := by
    have h1 : ((1 : ℝ) + ((s + 2 : ℕ) : ℝ) + 1) / B_den ≤
        (Nat.ceil (((1 : ℝ) + ((s + 2 : ℕ) : ℝ) + 1) / B_den) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (((1 : ℝ) + ((s + 2 : ℕ) : ℝ) + 1) / B_den) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn_card
    rw [Nat.cast_add, Nat.cast_one] at h2
    linarith only [h1, h2]
  have hlt_n : (1 : ℝ) + ((s + 2 : ℕ) : ℝ) + 1 < B_den * (n : ℝ) := by
    rwa [div_lt_iff₀ hB_den0, mul_comm] at hceil
  have hcard_base : (1 : ℝ) + ((s + 2 : ℕ) : ℝ) + (n : ℝ) ^ (k - 1) < B_den * (n : ℝ) ^ k := by
    have hmul := mul_lt_mul_of_pos_right hlt_n (by positivity : (0 : ℝ) < (n : ℝ) ^ (k - 1))
    have hpowk : (n : ℝ) * (n : ℝ) ^ (k - 1) = (n : ℝ) ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [mul_assoc, hpowk] at hmul
    nlinarith only [hmul, hpow1]
  have hB_eq : B_den * (n : ℝ) ^ k =
      (3 / 2 : ℝ) * (min δ_min ε_D) ^ 3 * (c_lo * (n : ℝ) ^ k) := by simp only [B_den]; ring
  refine ⟨?_, ?_⟩
  · have hpow : (min δ_min ε_D) ^ 3 ≤ δP ^ 3 :=
      pow_le_pow_left₀ hmin0.le ((min_le_left _ _).trans hδ'_ge) 3
    have hle : B_den * (n : ℝ) ^ k ≤ (3 / 2 : ℝ) * δP ^ 3 * (c_lo * (n : ℝ) ^ k) := by
      rw [hB_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    exact lt_of_lt_of_le hcard_base hle
  · have hpow : (min δ_min ε_D) ^ 3 ≤ ε_D ^ 3 :=
      pow_le_pow_left₀ hmin0.le (min_le_right _ _) 3
    have hle : B_den * (n : ℝ) ^ k ≤ (3 / 2 : ℝ) * ε_D ^ 3 * (c_lo * (n : ℝ) ^ k) := by
      rw [hB_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)
    have hs2 : (s : ℝ) ≤ ((s + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ s + 2)
    linarith only [hcard_base, hle, hs2]

/-- **Partition Regular Approximation Lemma from Refining Regularity**: for every `k ≥ 2`,
`RefiningRL k` implies `PartitionRAL k`. -/
public theorem partitionRAL_of_refiningRL.{u} {k : ℕ} (hk : 2 ≤ k) (hRL : RefiningRL.{u} k) :
    PartitionRAL.{u} k := by
  classical
  intro _ o s ho hs η ν hη hν ε hε
  -- Step 1: Global energy, non-crossing, and regularity parameters.
  set ν' : ℝ := min ν 1
  have hν'0 : 0 < ν' := lt_min hν zero_lt_one
  have hν'_le : ν' ≤ ν := min_le_left _ _
  set γ : ℝ := min (ν' / 16) ((ν' / 4) ^ 2 / (s : ℝ))
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  have hγ_ν : γ ≤ ν' / 16 := min_le_left _ _
  have hsγ : (s : ℝ) * γ ≤ (ν' / 4) ^ 2 := by
    have hle : γ ≤ (ν' / 4) ^ 2 / (s : ℝ) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left hle hsR.le
    rwa [mul_div_cancel₀ _ hsR.ne'] at this
  set η_step : ℝ := min η (γ / (8 * (k : ℝ) ^ 2))
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hηs0 : 0 < η_step := lt_min hη (by positivity)
  have hηs_le : η_step ≤ η := min_le_left _ _
  have hηs_γ : (k : ℝ) ^ 2 * η_step ≤ γ / 8 := by
    have hle : η_step ≤ γ / (8 * (k : ℝ) ^ 2) := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hle (sq_nonneg (k : ℝ))
    have h2 : (k : ℝ) ^ 2 * (γ / (8 * (k : ℝ) ^ 2)) = γ / 8 := by field_simp
    linarith
  set S : ℕ := Nat.ceil (2 / γ) + 1
  have hS_gt : 1 / (γ / 2) < (S : ℝ) := by
    have h1 : 2 / γ ≤ (Nat.ceil (2 / γ) : ℝ) := Nat.le_ceil _
    have h2 : 1 / (γ / 2) = 2 / γ := by field_simp
    have h3 : (S : ℝ) = (Nat.ceil (2 / γ) : ℝ) + 1 := by simp [S]
    linarith
  -- Step 2: Vector-dependent bound `o_of`, regularity `δ_of`, and card-bound threshold `ε_cb`.
  let o_of (a : ℕ → ℕ) : ℕ := max k ((Icc 1 (k - 1)).sup a)
  have ho_ge : ∀ a, k ≤ o_of a := fun a ↦ le_max_left _ _
  let δ_of (a : ℕ → ℕ) : ℝ :=
    min (min (ν' / (24 * (s : ℝ) + 8)) ((ε a) ^ 2 / (4 * (9 * (s : ℝ) + 3))))
      (1 / (6 * (s : ℝ) + 6))
  have hδ_of_pos : ∀ a, 0 < δ_of a := fun a ↦ by
    have hεa := (hε a).1
    exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδ_of_le1 : ∀ a, δ_of a ≤ 1 := fun a ↦
    (min_le_right _ _).trans (div_le_one_of_le₀ (by linarith) (by positivity))
  let ε_cb (a : ℕ → ℕ) : ℝ :=
    (exists_polyad_card_bounds.{u} (k := k) (t := o_of a) hk (ho_ge a)).choose
  have hε_cb_pos : ∀ a, 0 < ε_cb a := fun a ↦
    (exists_polyad_card_bounds.{u} (k := k) (t := o_of a) hk (ho_ge a)).choose_spec.1
  -- Step 3: Backward recursion `ε_rem : ℕ → { f // ∀ a, 0 < f a ∧ f a ≤ 1 }` via `Nat.rec`.
  let μ_of (f : { f : (ℕ → ℕ) → ℝ // ∀ a, 0 < f a ∧ f a ≤ 1 }) (a : ℕ → ℕ) : ℝ :=
    (hRL hk (ho_ge a) hs hηs0 (hδ_of_pos a) (hδ_of_le1 a) f.1 f.2).choose
  have hμ_of_pos : ∀ f a, 0 < μ_of f a := fun f a ↦
    (hRL hk (ho_ge a) hs hηs0 (hδ_of_pos a) (hδ_of_le1 a)
      f.1 f.2).choose_spec.choose_spec.choose_spec.1
  let ε_rem : ℕ → { f : (ℕ → ℕ) → ℝ // ∀ a, 0 < f a ∧ f a ≤ 1 } :=
    Nat.rec
      ⟨fun a ↦ min (ε a) (ε_cb a), fun a ↦
        ⟨lt_min (hε a).1 (hε_cb_pos a), (min_le_left _ _).trans (hε a).2⟩⟩
      fun _ next ↦
        ⟨fun a ↦ min (min (ε a) (ε_cb a)) (μ_of next a), fun a ↦
          ⟨lt_min (lt_min (hε a).1 (hε_cb_pos a)) (hμ_of_pos next a),
           (min_le_left _ _).trans ((min_le_left _ _).trans (hε a).2)⟩⟩
  have hε_rem_le_ε : ∀ r a, (ε_rem r).1 a ≤ ε a := fun r a ↦ by
    cases r with
    | zero => exact min_le_left _ _
    | succ r => exact (min_le_left _ _).trans (min_le_left _ _)
  have hε_rem_le_cb : ∀ r a, (ε_rem r).1 a ≤ ε_cb a := fun r a ↦ by
    cases r with
    | zero => exact min_le_right _ _
    | succ r => exact (min_le_left _ _).trans (min_le_right _ _)
  have hε_rem_le_μ : ∀ r a, (ε_rem (r + 1)).1 a ≤ μ_of (ε_rem r) a := fun _ _ ↦ min_le_right _ _
  -- Step 4: Forward tower `T_fwd, N_fwd : ℕ → ℕ` via `Nat.rec`.
  set L_init : ℕ := max 1 (Nat.ceil (1 / η_step))
  have hL_init1 : 1 ≤ L_init := le_max_left _ _
  have hL_init_η : 1 ≤ η_step * (L_init : ℝ) := by
    have h1 : 1 / η_step ≤ (L_init : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (1 / η_step)))
    have h2 := mul_le_mul_of_nonneg_left h1 hηs0.le
    rwa [mul_one_div_cancel hηs0.ne'] at h2
  let t_step (i : ℕ) (a : ℕ → ℕ) : ℕ :=
    (hRL hk (ho_ge a) hs hηs0 (hδ_of_pos a) (hδ_of_le1 a)
      (ε_rem (S - 1 - i)).1 (ε_rem (S - 1 - i)).2).choose_spec.choose
  let n_step (i : ℕ) (a : ℕ → ℕ) : ℕ :=
    (hRL hk (ho_ge a) hs hηs0 (hδ_of_pos a) (hδ_of_le1 a)
      (ε_rem (S - 1 - i)).1 (ε_rem (S - 1 - i)).2).choose_spec.choose_spec.choose
  let T_fwd : ℕ → ℕ := Nat.rec (o * L_init) fun i prev ↦
    max prev (exists_max_canonVec (k := k) (T := prev) (t_step i)).choose
  let N_fwd : ℕ → ℕ := Nat.rec (2 * k) fun i prev ↦
    max prev (exists_max_canonVec (k := k) (T := T_fwd i) (n_step i)).choose
  have hT_mono : Monotone T_fwd := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  have hN_mono : Monotone N_fwd := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  set T_S : ℕ := T_fwd S
  have ho_le_T0 : o ≤ T_fwd 0 := Nat.le_mul_of_pos_right o hL_init1
  have ho_le_TS : o ≤ T_S := ho_le_T0.trans (hT_mono (Nat.zero_le S))
  have hTS_pos : 1 ≤ T_S := by omega
  -- Step 5: Post-tower uniform constants over `IsCanonVec k T_S`.
  obtain ⟨ε_min, hεmin0, _, hεmin_le⟩ :=
    exists_min_canonVec (k := k) hTS_pos ε fun a _ ↦ (hε a).1
  obtain ⟨δ_min, hδmin0, _, hδmin_le⟩ :=
    exists_min_canonVec (k := k) hTS_pos δ_of fun a _ ↦ hδ_of_pos a
  obtain ⟨ε_remS_min, hεremS0, _, hεremS_le⟩ :=
    exists_min_canonVec (k := k) hTS_pos (ε_rem S).1 fun a _ ↦ ((ε_rem S).2 a).1
  set c_lo : ℝ := (1 / 2 : ℝ) * (1 / (2 * (T_S : ℝ))) ^ k * (1 / (T_S : ℝ)) ^ (2 ^ k)
  have hc_lo : 0 < c_lo := by positivity
  set C_hi : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ k
  have hC_hi : 0 < C_hi := by positivity
  set ε_D : ℝ := min (min (ν' / (16 * (o : ℝ))) (1 / (4 * (o : ℝ))))
    (min (ε_min ^ 2 / 36) (1 / 6))
  have hoR : (0 : ℝ) < (o : ℝ) := Nat.cast_pos.mpr (by omega)
  have hεD0 : 0 < ε_D := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by norm_num))
  have hεD_o : 2 * (o : ℝ) * ε_D < 1 := by
    have hle : ε_D ≤ 1 / (4 * (o : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * (o : ℝ))
    have h2 : 2 * (o : ℝ) * (1 / (4 * (o : ℝ))) = 1 / 2 := by field_simp; ring
    linarith
  have hεD_ν : 4 * (o : ℝ) * ε_D ≤ ν' / 4 := by
    have hle : ε_D ≤ ν' / (16 * (o : ℝ)) := (min_le_left _ _).trans (min_le_left _ _)
    have h1 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 * (o : ℝ))
    have h2 : 4 * (o : ℝ) * (ν' / (16 * (o : ℝ))) = ν' / 4 := by field_simp; ring
    linarith
  have hεD_sq : ε_D ≤ ε_min ^ 2 / 36 := (min_le_right _ _).trans (min_le_left _ _)
  have hεD_6 : ε_D ≤ 1 / 6 := (min_le_right _ _).trans (min_le_right _ _)
  -- Step 6: Input thresholds `μ` and `n₀` for `Q`.
  obtain ⟨ε_ref, hεref0, _, href_thm⟩ :=
    exists_exactEquitable_refinement.{u} (k := k) (t := T_fwd 0) hk (by omega)
  obtain ⟨ε_cbQ, hεcbQ0, _, hcbQ_thm⟩ :=
    exists_polyad_card_bounds.{u} (k := k + 1) (t := o) (by omega) ho
  set μ : ℝ := min (min (min ε_ref (ε_remS_min ^ 3)) ε_cbQ) (min ε_D (ε_D * (c_lo / C_hi)))
  have hμ0 : 0 < μ :=
    lt_min (lt_min (lt_min hεref0 (by positivity)) hεcbQ0) (lt_min hεD0 (by positivity))
  have hμ_ref : μ ≤ ε_ref := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ_remS : μ ≤ ε_remS_min ^ 3 :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμ_cbQ : μ ≤ ε_cbQ := (min_le_left _ _).trans (min_le_right _ _)
  have hμ_εD : μ ≤ ε_D := (min_le_right _ _).trans (min_le_left _ _)
  have hμ_ratio : μ * C_hi ≤ ε_D * c_lo := by
    have hle : μ ≤ ε_D * (c_lo / C_hi) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := mul_le_mul_of_nonneg_right hle hC_hi.le
    rwa [mul_assoc, div_mul_cancel₀ _ hC_hi.ne'] at h1
  have hμ1 : μ ≤ 1 := hμ_εD.trans (hεD_6.trans (by norm_num))
  obtain ⟨n_ref, href_spec⟩ := href_thm hμ0 hμ_ref
  set B_den : ℝ := (3 / 2 : ℝ) * (min δ_min ε_D) ^ 3 * c_lo
  have hB_den0 : 0 < B_den := by have : 0 < min δ_min ε_D := lt_min hδmin0 hεD0; positivity
  set n_card : ℕ := Nat.ceil (((1 : ℝ) + ((s + 2 : ℕ) : ℝ) + 1) / B_den) + 1
  set n₀ : ℕ := max (max (N_fwd S) n_ref) (max (4 * T_S) (max (2 * k) n_card))
  refine ⟨μ, T_S, n₀, hμ0, hμ1, ho_le_TS, ?_⟩
  intro V _ _ aQ Q H hn hQ_eq hQ_bd hH_disj hH_cov hH_ref
  have hn_pos : 0 < Fintype.card V := by
    have : 2 * k ≤ n₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    omega
  have hn_4TS : 4 * T_S ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_N : N_fwd S ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_ref : n_ref ≤ Fintype.card V :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn_card : n_card ≤ Fintype.card V :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
  set Ω := (univ : Finset V).powersetCard k
  have hχ_ex : ∀ e ∈ Ω, ∃ b : Fin s, e ∈ H b := fun e he ↦ by
    rw [← hH_cov] at he; rcases mem_biUnion.mp he with ⟨b, _, hb⟩; exact ⟨b, hb⟩
  let χ : Finset V → Fin s := fun e ↦ if h : e ∈ Ω then (hχ_ex e h).choose else ⟨0, hs⟩
  have hχ : ∀ e ∈ Ω, ∀ b : Fin s, e ∈ H b ↔ χ e = b := fun e he b ↦ by
    have hmem : e ∈ H (χ e) := by simp only [χ, he, ↓reduceDIte]; exact (hχ_ex e he).choose_spec
    exact ⟨fun hb ↦ by_contra fun hne ↦ Finset.disjoint_left.mp (hH_disj hne) hmem hb,
      fun hEq ↦ hEq ▸ hmem⟩
  -- Build initial family `P₀` refining `Q.truncate hk` via `exists_exactEquitable_refinement`.
  let b₀ : ℕ → ℕ := canonVec k (fun i ↦ if i = 1 then aQ 1 * L_init else aQ i)
  have haQ_pos : ∀ i ∈ Icc 1 (k - 1), 1 ≤ aQ i ∧ aQ i ≤ o := fun i hi ↦ by
    have hle : aQ i ≤ o := Q.isBounded_iff.mp hQ_bd i
      (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩)
    refine ⟨?_, hle⟩
    rcases eq_or_lt_of_le (mem_Icc.mp hi).1 with rfl | hi2
    · have := Q.k_le_a1; omega
    · by_contra h0; push Not at h0
      have hi_mem : i ∈ Icc 2 (k + 1 - 1) :=
        mem_Icc.mpr ⟨hi2, by have := (mem_Icc.mp hi).2; omega⟩
      obtain ⟨S₀, _, hS₀⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (aQ 1)))) (n := i)
        (by rw [card_univ, Fintype.card_fin]; have := Q.k_le_a1; have := (mem_Icc.mp hi).2; omega)
      obtain ⟨e, he, _⟩ := Q.exists_crossEdge_clusterSetOf S₀
      rw [hS₀, ← Q.parts_cover i hi_mem] at he; rcases mem_biUnion.mp he with ⟨C, hC, _⟩
      rcases Q.parts_refines i hi_mem C hC with ⟨Phat, hPhat, hsub⟩
      have hpos : 0 < #((Q.parts i).filter fun D ↦ D ⊆ crossCliquesOf Q.cluster (i - 1) i Phat) :=
        card_pos.mpr ⟨C, mem_filter.mpr ⟨hC, hsub⟩⟩
      rw [Q.parts_card_in_polyad i hi_mem Phat hPhat] at hpos; omega
  have hb₀_spec : ∀ i ∈ Icc 1 (k - 1), b₀ i ∈ Icc 1 (T_fwd 0) ∧ aQ i ∣ b₀ i := fun i hi ↦ by
    have h1 := haQ_pos i hi
    simp only [b₀, canonVec_of_mem _ hi]
    split_ifs with h1i
    · subst h1i
      exact ⟨mem_Icc.mpr ⟨Nat.mul_pos h1.1 hL_init1, Nat.mul_le_mul h1.2 le_rfl⟩, dvd_mul_right _ _⟩
    · exact ⟨mem_Icc.mpr ⟨h1.1, h1.2.trans ho_le_T0⟩, dvd_refl _⟩
  have hb₀_canon : IsCanonVec k (T_fwd 0) b₀ := isCanonVec_canonVec hk fun i hi ↦ by
    simpa only [b₀, canonVec_of_mem _ hi] using mem_Icc.mp (hb₀_spec i hi).1
  have hQtr_eq : (Q.truncate hk).IsExactEquitable (1 / (aQ 1 : ℝ)) μ := hQ_eq.truncate hk
  obtain ⟨P₀, hP₀_eq_raw, hP₀_ref⟩ := href_spec V (Q.truncate hk) hn_ref hQtr_eq hb₀_spec
  have hP₀_eq : P₀.IsExactEquitable η_step ((ε_rem S).1 b₀) := by
    have hraw := P₀.isExactEquitable_iff.mp hP₀_eq_raw
    have hηb : 1 ≤ η_step * (b₀ 1 : ℝ) := by
      have hb1_eq : b₀ 1 = aQ 1 * L_init := by simp [b₀]
      have ha1 : (1 : ℝ) ≤ (aQ 1 : ℝ) := by
        exact_mod_cast (haQ_pos 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).1
      rw [hb1_eq, Nat.cast_mul]; nlinarith [hL_init_η]
    have hμ_rpow : μ ^ (1 / 3 : ℝ) ≤ (ε_rem S).1 b₀ := by
      have h1 : μ ^ (1 / 3 : ℝ) ≤ (ε_remS_min ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow hμ0.le hμ_remS (by norm_num)
      have h2 : (ε_remS_min ^ 3) ^ (1 / 3 : ℝ) = ε_remS_min := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hεremS0.le]; norm_num
      exact (h1.trans h2.le).trans (hεremS_le b₀ (hb₀_canon.mono (hT_mono (Nat.zero_le S))))
    exact P₀.isExactEquitable_iff.mpr ⟨hηb, hraw.2.1, fun j hj Phat hPhat C hC hsub ↦
      (hraw.2.2 j hj Phat hPhat C hC hsub).mono_delta hμ_rpow⟩
  -- Step 7: Build the tower sequence `f : ℕ → Σ a, PartitePartitionFamily k a V`.
  let State := Σ a : ℕ → ℕ, PartitePartitionFamily k a V
  let Inv (i : ℕ) (st : State) : Prop :=
    st.2.IsExactEquitable η_step ((ε_rem (S - i)).1 st.1) ∧
    IsCanonVec k (T_fwd i) st.1 ∧
    st.2.Refines (Q.truncate hk) ∧
    (∀ j ∈ Icc 1 (k - 1), aQ j ∣ st.1 j)
  let StepRel (i : ℕ) (st₁ st₂ : State) : Prop :=
    st₂.2.Refines st₁.2 ∧
    (#(st₂.2.irregularPolyadEdges (δ_of st₁.1) χ) : ℝ) ≤
      (δ_of st₁.1) * ((Fintype.card V).choose k : ℝ)
  have hseq_step : ∀ i < S, ∀ st : State, Inv i st →
      ∃ st' : State, Inv (i + 1) st' ∧ StepRel i st st' := fun i hi st hinv ↦ by
    obtain ⟨h_eq, h_can, h_refQ, h_dvdQ⟩ := hinv
    have hbd_o : st.2.IsBounded (o_of st.1) := st.2.isBounded_iff.mpr fun j hj ↦
      (le_sup (f := st.1) hj).trans (le_max_right _ _)
    have hSsub : S - i = (S - 1 - i) + 1 := by omega
    have hμ_step_le : (ε_rem (S - i)).1 st.1 ≤ μ_of (ε_rem (S - 1 - i)) st.1 :=
      hSsub ▸ hε_rem_le_μ (S - 1 - i) st.1
    have h_eq_in : st.2.IsExactEquitable (1 / (st.1 1 : ℝ)) (μ_of (ε_rem (S - 1 - i)) st.1) :=
      h_eq.inv_a1.mono le_rfl hμ_step_le
    have hRL_spec := (hRL hk (ho_ge st.1) hs hηs0 (hδ_of_pos st.1) (hδ_of_le1 st.1)
      (ε_rem (S - 1 - i)).1 (ε_rem (S - 1 - i)).2).choose_spec.choose_spec.choose_spec
    have hn_step_le : n_step i st.1 ≤ Fintype.card V := by
      have h1 : n_step i st.1 ≤
          (exists_max_canonVec (k := k) (T := T_fwd i) (n_step i)).choose :=
        (exists_max_canonVec (k := k) (T := T_fwd i) (n_step i)).choose_spec.2 st.1 h_can
      have h2 : (exists_max_canonVec (k := k) (T := T_fwd i) (n_step i)).choose ≤ N_fwd (i + 1) :=
        le_max_right _ _
      exact (h1.trans (h2.trans (hN_mono (by omega : i + 1 ≤ S)))).trans hn_N
    obtain ⟨a', P', hP'_eq, _, hP'_can, hP'_ref, hP'_dvd, hP'_irreg⟩ :=
      hRL_spec.2.2.2 V st.2 χ hn_step_le h_eq_in hbd_o
    have hT_step_le : t_step i st.1 ≤ T_fwd (i + 1) :=
      ((exists_max_canonVec (k := k) (T := T_fwd i) (t_step i)).choose_spec.2 st.1 h_can).trans
        (le_max_right _ _)
    have hSsub' : S - (i + 1) = S - 1 - i := by omega
    refine ⟨⟨a', P'⟩, ⟨hSsub' ▸ hP'_eq, hP'_can.mono hT_step_le, hP'_ref.trans h_refQ,
      fun j hj ↦ (h_dvdQ j hj).trans (hP'_dvd j hj)⟩, hP'_ref, hP'_irreg⟩
  obtain ⟨f, hf_inv, hf_step⟩ := exists_seq_of_step S Inv StepRel
    ⟨⟨b₀, P₀⟩, hP₀_eq, hb₀_canon, hP₀_ref, fun j hj ↦ (hb₀_spec j hj).2⟩ hseq_step
  -- Step 8: Extract an energy-stable pair `(P, P') = ((f i).2, (f (i + 1)).2)`.
  let E : ℕ → ℝ := fun i ↦ colorEnergy Ω χ (f i).2.polyadBlocks
  obtain ⟨i, hi, hE_step⟩ := exists_small_step_of_bounded (S := S) (E := E) (γ := γ / 2)
    (by positivity) hS_gt (colorEnergy_nonneg Ω χ _)
    (colorEnergy_le_one χ (f S).2.polyadBlocks_pairwiseDisjoint (f S).2.polyadBlocks_subset)
  set aP := (f i).1; set P := (f i).2
  set aP' := (f (i + 1)).1; set P' := (f (i + 1)).2
  obtain ⟨hP_eq_s, hP_can_i, hPQ, hP_dvd⟩ := hf_inv i (Nat.le_of_lt hi)
  obtain ⟨hP'_eq_s, hP'_can_i, _, _⟩ := hf_inv (i + 1) (Nat.succ_le_of_lt hi)
  obtain ⟨hP'P, hP'_irreg⟩ := hf_step i hi
  have hP_can : IsCanonVec k T_S aP := hP_can_i.mono (hT_mono (Nat.le_of_lt hi))
  have hP'_can : IsCanonVec k T_S aP' := hP'_can_i.mono (hT_mono (Nat.succ_le_of_lt hi))
  have hP_bd : P.IsBounded T_S := P.isBounded_iff.mpr fun j hj ↦ (hP_can.1 j hj).2
  have hP_eq : P.IsExactEquitable η (ε aP) := by
    have h1 := P.isExactEquitable_iff.mp hP_eq_s
    refine P.isExactEquitable_iff.mpr ⟨by nlinarith [h1.1], h1.2.1, fun j hj Phat hPhat C hC hsub ↦
      (h1.2.2 j hj Phat hPhat C hC hsub).mono_delta (hε_rem_le_ε (S - i) aP)⟩
  -- Step 9: Polyad cardinality bounds for `Q`, `P`, and `P'`.
  obtain ⟨φQ⟩ := Q.exists_labelling
  obtain ⟨_, hQ_cnt⟩ := hcbQ_thm V Q φQ hμ0.le hμ_cbQ (by omega : 4 * o ≤ Fintype.card V)
    hQ_bd hQ_eq
  have hQ0_hi : ∀ Qhat₀ ∈ Q.polyads (k - 1),
      (#(crossCliquesOf Q.cluster (k - 1) k Qhat₀) : ℝ) ≤ C_hi * (Fintype.card V : ℝ) ^ k :=
    fun Qhat₀ hQhat₀ ↦ by
      have hk1Q : k - 1 ∈ Icc 1 (k + 1 - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨x₀, _, rfl⟩ := (φQ.polyadOfAddress_bijOn hk1Q).surjOn (mem_coe.mpr hQhat₀)
      have hup := (hQ_cnt (k - 1) hk1Q x₀).2
      have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      rw [hk_sub] at hup
      have haQ1 : (1 : ℝ) ≤ (aQ 1 : ℝ) := by exact_mod_cast (by have := Q.k_le_a1; omega : 1 ≤ aQ 1)
      have hdiv : 2 * (Fintype.card V : ℝ) / (aQ 1 : ℝ) ≤ 2 * (Fintype.card V : ℝ) :=
        div_le_self (by positivity) haQ1
      have hpow : (2 * (Fintype.card V : ℝ) / (aQ 1 : ℝ)) ^ k ≤ (2 * (Fintype.card V : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) hdiv k
      have hrw : (3 / 2 : ℝ) * (2 * (Fintype.card V : ℝ)) ^ k =
          C_hi * (Fintype.card V : ℝ) ^ k := by
        simp only [C_hi, mul_pow]; ring
      linarith
  have hpoly_lo : ∀ {a : ℕ → ℕ} (F : PartitePartitionFamily k a V) {r : ℕ},
      IsCanonVec k T_S a → F.IsExactEquitable η_step ((ε_rem r).1 a) →
      ∀ Phat ∈ F.polyads (k - 1),
        c_lo * (Fintype.card V : ℝ) ^ k ≤ (#(crossCliquesOf F.cluster (k - 1) k Phat) : ℝ) :=
    fun {a} F {r} hcan hFeq Phat hPhat ↦ by
      obtain ⟨φF⟩ := F.exists_labelling
      have ho_le_TS' : o_of a ≤ T_S := max_le (by omega) (Finset.sup_le fun j hj ↦ (hcan.1 j hj).2)
      have hF_bd : F.IsBounded (o_of a) := F.isBounded_iff.mpr fun j hj ↦
        (le_sup (f := a) hj).trans (le_max_right _ _)
      have hcb_spec := (exists_polyad_card_bounds.{u} (k := k) (t := o_of a) hk
        (ho_ge a)).choose_spec.2.2
      obtain ⟨_, hcnt⟩ := hcb_spec V F φF ((ε_rem r).2 a).1.le (hε_rem_le_cb r a)
        (by omega : 4 * o_of a ≤ Fintype.card V) hF_bd hFeq
      have hk1P : k - 1 ∈ Icc 1 (k - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
      obtain ⟨x, _, rfl⟩ := (φF.polyadOfAddress_bijOn hk1P).surjOn (mem_coe.mpr hPhat)
      have hlo := (hcnt (k - 1) hk1P x).1
      have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      rw [hk_sub] at hlo
      have hoR : (0 : ℝ) < (o_of a : ℝ) := Nat.cast_pos.mpr (by have := ho_ge a; omega)
      have ho_leR : (o_of a : ℝ) ≤ (T_S : ℝ) := by exact_mod_cast ho_le_TS'
      have h1 : (1 / (2 * (T_S : ℝ))) ^ k * (Fintype.card V : ℝ) ^ k ≤
          ((Fintype.card V : ℝ) / (2 * (o_of a : ℝ))) ^ k := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ k
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
      have h2 : (1 / (T_S : ℝ)) ^ (2 ^ k) ≤ (1 / (o_of a : ℝ)) ^ (2 ^ k) :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hoR ho_leR) _
      have h3 : c_lo * (Fintype.card V : ℝ) ^ k ≤
          (1 / 2 : ℝ) * ((Fintype.card V : ℝ) / (2 * (o_of a : ℝ))) ^ k *
            (1 / (o_of a : ℝ)) ^ (2 ^ k) := by
        have hEq : c_lo * (Fintype.card V : ℝ) ^ k =
            (1 / 2 : ℝ) * ((1 / (2 * (T_S : ℝ))) ^ k * (Fintype.card V : ℝ) ^ k) *
              (1 / (T_S : ℝ)) ^ (2 ^ k) := by simp only [c_lo]; ring
        rw [hEq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity)
          (by positivity)
      exact h3.trans hlo
  -- Step 10: Check scalar inequalities and invoke `exists_global_rebalance_of_stable_pair`.
  obtain ⟨hδ'_ν, hε_tot_rebal, hε_tot_dir, hglue⟩ := tower_scalar_bounds hν'0 hεmin0 (hε aP).1
    (hε aP).2 (hεmin_le aP hP_can) hεD_sq hεD_6
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _)
  obtain ⟨hcard_rebal, hcard_dir⟩ := tower_card_bounds hk hn_pos hδmin0 (hδmin_le aP hP_can)
    hεD0 hc_lo hn_card
  have hnoncross : (#(Ω \ crossEdgesOf P.cluster k) : ℝ) ≤
      (γ / 8) * ((Fintype.card V).choose k : ℝ) := by
    have haP1_le : aP 1 ≤ T_S := (hP_can.1 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).2
    have h1 := hP_eq_s.card_sdiff_crossEdgesOf_le (by omega : 3 * aP 1 ≤ Fintype.card V)
    exact h1.trans (mul_le_mul_of_nonneg_right hηs_γ (Nat.cast_nonneg _))
  obtain ⟨G, hG_disj, hG_cov, hG_reg, hG_ed, hG_pres⟩ :=
    exists_global_rebalance_of_stable_pair hk Q φQ P P' H χ hQ_eq hQ_bd hPQ hP'P hH_disj hH_cov
      hH_ref hχ hc_lo (hpoly_lo P hP_can hP_eq_s) (hpoly_lo P' hP'_can hP'_eq_s) hQ0_hi hn_pos
      (hε aP).1 hεD0 (hδ_of_pos aP) hν'0 hμ_εD hμ_ratio hεD_o hε_tot_rebal hε_tot_dir hglue
      hγ_ν hsγ hδ'_ν hεD_ν hcard_rebal hcard_dir hnoncross hE_step hP'_irreg
  exact ⟨aP, P, G, hP_eq, hP_bd, hP_can, hP_dvd, hPQ, hG_disj, hG_cov, hG_reg,
    hG_ed.trans (mul_le_mul_of_nonneg_right hν'_le (Nat.cast_nonneg _)), hG_pres⟩

end TowerImplication

/-! ### Unconditional Mutual Induction and Public Theorems -/

section PublicTheorems

/-- Mutual induction proving both `RefiningRL k` and `PartitionRAL k` for all `k ≥ 2`. -/
private theorem refiningRL_and_partitionRAL.{u} :
    ∀ k : ℕ, 2 ≤ k → RefiningRL.{u} k ∧ PartitionRAL.{u} k := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1
      have hR := refiningRL_two.{u}
      exact ⟨hR, partitionRAL_of_refiningRL.{u} le_rfl hR⟩
    · have hm2 : 2 ≤ m := by omega
      have hR : RefiningRL.{u} (m + 1) := refiningRL_of_partitionRAL.{u} hm2 (ih hm2).2
      exact ⟨hR, partitionRAL_of_refiningRL.{u} hm hR⟩

/-- **Rödl–Schacht Partition Regular Approximation Lemma**:
for every `k ≥ 2`, `o, s : ℕ`, `η, ν > 0`, and `ε : (ℕ → ℕ) → (0, 1]`, there exist `μ ∈ (0, 1]`
and `t, n₀ ∈ ℕ` (`o ≤ t`) such that every `o`-bounded `(1 / aQ 1, μ)`-exact-equitable family
`Q : PartitePartitionFamily (k + 1) aQ V` on `|V| ≥ n₀` vertices and `s`-partition `H` of
`univ.powersetCard k` refining `Q.parts k` admits a `t`-bounded `(η, ε aP)`-exact-equitable
refinement `P : PartitePartitionFamily k aP V` (with `aQ j ∣ aP j`) and `s`-partition `G` of
`univ.powersetCard k` such that every `G i` is perfectly `ε aP`-regular with respect to `P`,
`∑ i, |G i ∆ H i| ≤ ν * C(|V|, k)`, and `G` preserves exact `Q.parts k` and non-crossing
containment of every `H i`. -/
public theorem rodl_schacht_partition_ral.{u} {k o s : ℕ} (hk : 2 ≤ k) {η ν : ℝ}
    (hη : 0 < η) (hν : 0 < ν) (ε : (ℕ → ℕ) → ℝ) (hε : ∀ a, 0 < ε a ∧ ε a ≤ 1) :
    ∃ (μ : ℝ) (t n₀ : ℕ), 0 < μ ∧ μ ≤ 1 ∧ o ≤ t ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] {aQ : ℕ → ℕ}
        (Q : PartitePartitionFamily (k + 1) aQ V)
        (H : Fin s → Finset (Finset V)),
        n₀ ≤ Fintype.card V →
        Q.IsExactEquitable (1 / (aQ 1 : ℝ)) μ →
        Q.IsBounded o →
        (Pairwise fun i j ↦ Disjoint (H i) (H j)) →
        univ.biUnion H = (univ : Finset V).powersetCard k →
        (∀ i : Fin s, (∃ C ∈ Q.parts k, H i ⊆ C) ∨
          H i ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k) →
        ∃ (aP : ℕ → ℕ) (P : PartitePartitionFamily k aP V)
          (G : Fin s → Finset (Finset V)),
          P.IsExactEquitable η (ε aP) ∧
          P.IsBounded t ∧
          (∀ j ∈ Icc 1 (k - 1), aQ j ∣ aP j) ∧
          P.Refines (Q.truncate hk) ∧
          (Pairwise fun i j ↦ Disjoint (G i) (G j)) ∧
          univ.biUnion G = (univ : Finset V).powersetCard k ∧
          (∀ i : Fin s, P.IsPerfectlyRegular (ε aP) (G i)) ∧
          (∑ i : Fin s, (#(G i ∆ H i) : ℝ)) ≤ ν * ((Fintype.card V).choose k : ℝ) ∧
          (∀ i : Fin s, (∀ C ∈ Q.parts k, H i ⊆ C → G i ⊆ C) ∧
            (H i ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k →
              G i ⊆ (univ : Finset V).powersetCard k \ crossEdgesOf Q.cluster k)) := by
  by_cases ho : k + 1 ≤ o
  · by_cases hs : 1 ≤ s
    · obtain ⟨μ, t, n₀, hμ0, hμ1, hot, hspec⟩ :=
        (refiningRL_and_partitionRAL.{u} k hk).2 hk ho hs hη hν ε hε
      exact ⟨μ, t, n₀, hμ0, hμ1, hot, fun V _ _ aQ Q H hn hQeq hQbd hHdisj hHcov hHref ↦
        let ⟨aP, P, G, hPeq, hPbd, _, hPdvd, hPref, hGdisj, hGcov, hGreg, hGed, hGpres⟩ :=
          hspec V Q H hn hQeq hQbd hHdisj hHcov hHref
        ⟨aP, P, G, hPeq, hPbd, hPdvd, hPref, hGdisj, hGcov, hGreg, hGed, hGpres⟩⟩
    · refine ⟨1, o, k, one_pos, le_rfl, le_rfl, fun V _ _ _ _ H hn _ _ _ hHcov _ ↦ ?_⟩
      exfalso
      obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := k) (by simpa)
      have hmem : S ∈ univ.biUnion H := hHcov.symm ▸ mem_powersetCard.mpr ⟨hS, hSc⟩
      rcases mem_biUnion.mp hmem with ⟨i, _, _⟩
      exact absurd i.isLt (by omega)
  · refine ⟨1, o, 0, one_pos, le_rfl, le_rfl, fun V _ _ _ Q _ _ _ hQbd _ _ _ ↦ ?_⟩
    exfalso
    have h1 := Q.k_le_a1
    have h2 := Q.isBounded_iff.mp hQbd 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    omega

/-- Parameter vector `(t, 1, 1, ...)` for a trivial partition family. -/
private def trivVec (t : ℕ) : ℕ → ℕ
  | 1 => t
  | _ => 1

private lemma trivVec_one (t : ℕ) : trivVec t 1 = t := rfl

private lemma trivVec_of_ne_one (t : ℕ) {i : ℕ} (hi : i ≠ 1) : trivVec t i = 1 := by
  cases i with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => exact absurd rfl hi
    | succ r => rfl

/-- Every address of a trivial family with vector `trivVec t` is nonempty. -/
private lemma trivial_nonemptyAddresses {V : Type*} [Fintype V] [DecidableEq V]
    {d t : ℕ} (P : PartitePartitionFamily d (trivVec t) V)
    (φ : P.Labelling) {j : ℕ} (hj : j ∈ Icc 1 (d - 1)) :
    φ.nonemptyAddresses j (mem_Icc.mp hj).2 = univ := by
  have hjk := (mem_Icc.mp hj).2
  refine eq_univ_iff_forall.mpr fun x ↦ (φ.mem_nonemptyAddresses hjk).mpr ?_
  obtain ⟨J, hJ, hclJ⟩ := P.exists_crossEdge_clusterSetOf x.clusters
  rw [x.card_clusters] at hJ
  have hcl_eq : x.clusters = (φ.addressOfSet j hjk J hJ).clusters :=
    hclJ.symm.trans (φ.addressOfSet_clusters j hjk J hJ).symm
  refine ⟨J, hJ, AddressSpace.ext hcl_eq (funext fun r ↦ funext fun Λ ↦ ?_)⟩
  by_cases hmem : r ∈ Icc 2 j ∧ Λ ∈ x.clusters.powersetCard r
  · have hr_ne : r ≠ 1 := by have := (mem_Icc.mp hmem.1).1; omega
    have hlt1 : (φ.addressOfSet j hjk J hJ).label r Λ < 1 := by
      have := (φ.addressOfSet j hjk J hJ).label_lt r hmem.1 Λ (hcl_eq ▸ hmem.2)
      rwa [trivVec_of_ne_one t hr_ne] at this
    have hlt2 : x.label r Λ < 1 := by
      have := x.label_lt r hmem.1 Λ hmem.2
      rwa [trivVec_of_ne_one t hr_ne] at this
    omega
  · rw [x.label_eq_zero r Λ hmem,
      (φ.addressOfSet j hjk J hJ).label_eq_zero r Λ (by rwa [← hcl_eq])]

/-- Builds a trivial `(1 / t, 0)`-exact-equitable `t`-bounded family
`Q : PartitePartitionFamily d (trivVec t) V` whenever `2 ≤ d ≤ t ≤ |V|`. -/
private theorem exists_trivial_exactEquitable_family {V : Type*} [Fintype V] [DecidableEq V]
    {d t : ℕ} (hd : 2 ≤ d) (hdt : d ≤ t) (hn : t ≤ Fintype.card V) :
    ∃ Q : PartitePartitionFamily d (trivVec t) V,
      Q.IsExactEquitable (1 / (t : ℝ)) 0 ∧ Q.IsBounded t := by
  classical
  induction d with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨P₁, hP₁_eq, hP₁_card⟩ := exists_equipartition_of_card (V := V) (by omega : 1 ≤ t) hn
      let e : Fin t ≃ P₁.parts := (P₁.parts.equivFin.trans (finCongr hP₁_card)).symm
      let Q : PartitePartitionFamily 2 (trivVec t) V :=
        { two_le_k := le_rfl
          k_le_a1 := hdt
          cluster := fun s ↦ (e s).1
          cluster_disjoint := fun s₁ s₂ hne ↦ P₁.disjoint (e s₁).2 (e s₂).2 fun h ↦
            hne (e.injective (Subtype.ext h))
          cluster_nonempty := fun s ↦ P₁.nonempty_of_mem_parts (e s).2
          cluster_cover := by
            ext v; simp only [mem_biUnion, mem_univ, true_and, iff_true]
            obtain ⟨A, hA, hv⟩ := P₁.exists_mem (mem_univ v)
            exact ⟨e.symm ⟨A, hA⟩, by simpa only [Equiv.apply_symm_apply] using hv⟩
          parts := fun _ ↦ ∅
          parts_nonempty := fun j hj ↦ by
            have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
          parts_disjoint := fun j hj ↦ by
            have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
          parts_cover := fun j hj ↦ by
            have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
          parts_refines := fun j hj ↦ by
            have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega
          parts_card_in_polyad := fun j hj ↦ by
            have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega }
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨Q, Q.isExactEquitable_iff.mpr ⟨by
            rw [trivVec_one, one_div_mul_cancel ht_pos.ne'],
          fun s ↦ ?_, fun j hj ↦ by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega⟩,
        Q.isBounded_iff.mpr fun j hj ↦ by
          have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2
          obtain rfl : j = 1 := by omega
          exact le_rfl⟩
      have havg := (Finpartition.isEquipartition_iff_card_parts_eq_average P₁).mp hP₁_eq
        (e s).1 (e s).2
      simpa only [Q, card_univ, hP₁_card, trivVec_one] using havg
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨P, hP_eq, _⟩ := ih hm2 (by omega)
      obtain ⟨φ⟩ := P.exists_labelling
      have hne_all : ∀ j (hj : j ∈ Icc 1 (m - 1)), φ.nonemptyAddresses j (mem_Icc.mp hj).2 = univ :=
        fun j hj ↦ trivial_nonemptyAddresses P φ hj
      let topCell (x : AddressSpace (trivVec t) m (m - 1)) (_ : Fin (trivVec t m)) :
          Finset (Finset V) :=
        crossCliquesOf P.cluster (m - 1) m (φ.topPolyad x)
      have ha_m : trivVec t m = 1 := trivVec_of_ne_one t (by omega)
      have hm1_mem : m - 1 ∈ Icc 1 (m - 1) := mem_Icc.mpr ⟨by omega, le_rfl⟩
      have htop_ne : ∀ x c, (topCell x c).Nonempty := fun x _ ↦ by
        have hx_ne : x.castEll (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm ∈
            φ.nonemptyAddresses (m - 1) le_rfl := by
          rw [hne_all (m - 1) hm1_mem]; exact mem_univ _
        have hne := (φ.mem_nonemptyAddresses_iff_crossCliques_nonempty hm1_mem).mp hx_ne
        have hsub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        rwa [← φ.topPolyad_def x, hsub] at hne
      have htop_disj : ∀ x, Pairwise fun c₁ c₂ : Fin (trivVec t m) ↦
          Disjoint (topCell x c₁) (topCell x c₂) := fun _ c₁ c₂ hne ↦ by
        exfalso; exact hne (Fin.ext (by omega : c₁.1 = c₂.1))
      have htop_cov : ∀ x, univ.biUnion (topCell x) =
          crossCliquesOf P.cluster (m - 1) m (φ.topPolyad x) := fun x ↦ by
        ext e; simp only [mem_biUnion, mem_univ, true_and, topCell]
        exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨⟨0, by omega⟩, he⟩⟩
      obtain ⟨Q, hQ_cl, hQ_parts, hQ_polys, _, _, hQ_top⟩ :=
        P.extendTop φ hdt hne_all topCell htop_ne htop_disj htop_cov
      have hQ_fin : Q.finpartition = P.finpartition :=
        Finpartition.ext (by simp [PartitePartitionFamily.finpartition_parts, hQ_cl])
      have hP_eq' := P.isExactEquitable_iff.mp hP_eq
      refine ⟨Q, Q.isExactEquitable_iff.mpr ⟨hP_eq'.1, fun s ↦ by rw [hQ_cl]; exact hP_eq'.2.1 s,
          fun j hj Phat hPhat C hC hsub ↦ ?_⟩,
        Q.isBounded_iff.mpr fun j _ ↦ by
          by_cases h1 : j = 1
          · rw [h1, trivVec_one]
          · rw [trivVec_of_ne_one t h1]; omega⟩
      have hj2 := (mem_Icc.mp hj).1; have hjm := (mem_Icc.mp hj).2
      by_cases hlt : j ≤ m - 1
      · have hjP : j ∈ Icc 2 (m - 1) := mem_Icc.mpr ⟨hj2, hlt⟩
        have hj1 : j - 1 ∈ Icc 1 (m - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        rw [hQ_fin]
        exact hP_eq'.2.2 j hjP Phat (hQ_polys (j - 1) hj1 ▸ hPhat) C (hQ_parts j hjP ▸ hC)
          (hQ_cl ▸ hsub)
      · have hjm_eq : j = m := by omega
        subst j
        obtain ⟨x, c, hPhat_eq, hC_eq⟩ := hQ_top Phat hPhat C hC hsub
        rw [ha_m, Nat.cast_one, div_one, hC_eq]
        have hC_supp : topCell x c = polyadSupportedCliques Q.finpartition m Phat := by
          rw [Q.polyadSupportedCliques_finpartition m Phat, hQ_cl, hPhat_eq]
        exact (isPolyadRegular_congr_inter (by
          rw [hC_supp, inter_self, inter_eq_right.mpr fun e he ↦
            (mem_supportedCliques.mp (mem_polyadSupportedCliques.mp he).1).1])).mpr
          (isPolyadRegular_complete le_rfl Phat)

/-- **Rödl–Schacht Regular Approximation Lemma**:
for every `k ≥ 2`, `η, ν > 0`, and `ε : (ℕ → ℕ) → (0, 1]`, there exist `t₀, n₀ ∈ ℕ` (`k ≤ t₀`)
such that every `k`-uniform hypergraph `H` on `|V| ≥ n₀` vertices admits a `t₀`-bounded
`(η, ε a)`-exact-equitable family `P : PartitePartitionFamily k a V` and a `k`-uniform hypergraph
`G` on `V` that is perfectly `ε a`-regular with respect to `P` and satisfies
`|G ∆ H| ≤ ν * C(|V|, k)`. -/
public theorem rodl_schacht_regular_approximation.{u} {k : ℕ} (hk : 2 ≤ k) {η ν : ℝ}
    (hη : 0 < η) (hν : 0 < ν) (ε : (ℕ → ℕ) → ℝ) (hε : ∀ a, 0 < ε a ∧ ε a ≤ 1) :
    ∃ t₀ n₀ : ℕ, k ≤ t₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
        n₀ ≤ Fintype.card V →
        H ⊆ (univ : Finset V).powersetCard k →
        ∃ (a : ℕ → ℕ) (P : PartitePartitionFamily k a V) (G : Finset (Finset V)),
          G ⊆ (univ : Finset V).powersetCard k ∧
          P.IsExactEquitable η (ε a) ∧
          P.IsBounded t₀ ∧
          P.IsPerfectlyRegular (ε a) G ∧
          (#(G ∆ H) : ℝ) ≤ ν * ((Fintype.card V).choose k : ℝ) := by
  classical
  set M : ℕ := (k + 1) ^ (2 ^ k)
  set s : ℕ := 2 * (M + 1)
  obtain ⟨μ, t₀, n_ral, hμ0, _, hot, hral⟩ :=
    rodl_schacht_partition_ral.{u} (o := k + 1) (s := s) hk hη hν ε hε
  refine ⟨t₀, max n_ral (k + 1), by omega, fun V _ _ H hn hH ↦ ?_⟩
  obtain ⟨Q, hQ_eq0, hQ_bd⟩ := exists_trivial_exactEquitable_family (V := V) (d := k + 1)
    (t := k + 1) (by omega) le_rfl ((le_max_right _ _).trans hn)
  have hQ_eq : Q.IsExactEquitable (1 / (trivVec (k + 1) 1 : ℝ)) μ :=
    hQ_eq0.mono le_rfl hμ0.le
  set Ω := (univ : Finset V).powersetCard k
  set r : ℕ := #(Q.parts k)
  have hr_le : r ≤ M := Q.card_parts_le_of_bounded hQ_bd (mem_Icc.mpr ⟨hk, le_rfl⟩)
  let eC : Fin r ≃ Q.parts k := (Q.parts k).equivFin.symm
  -- Partition `Ω` into `C_i ∩ H`, `(Ω \ cross) ∩ H`, `C_i \ H`, `(Ω \ cross) \ H`, padded with `∅`.
  let H_part : Fin s → Finset (Finset V) := fun idx ↦
    if h1 : idx.1 < r then (eC ⟨idx.1, h1⟩).1 ∩ H
    else if idx.1 = M then (Ω \ crossEdgesOf Q.cluster k) ∩ H
    else if h2 : M + 1 ≤ idx.1 ∧ idx.1 < M + 1 + r then
      (eC ⟨idx.1 - (M + 1), by omega⟩).1 \ H
    else if idx.1 = 2 * M + 1 then (Ω \ crossEdgesOf Q.cluster k) \ H
    else ∅
  have hQ_parts_sub_cross : ∀ C ∈ Q.parts k, C ⊆ crossEdgesOf Q.cluster k := fun C hC ↦
    Q.parts_cover k (mem_Icc.mpr ⟨hk, le_rfl⟩) ▸ subset_biUnion_of_mem id hC
  have hH_part_lt : ∀ (idx : Fin s) (h : idx.1 < r), H_part idx = (eC ⟨idx.1, h⟩).1 ∩ H :=
    fun idx h ↦ by dsimp only [H_part]; split_ifs; rfl
  have hH_part_M : ∀ (idx : Fin s), idx.1 = M → H_part idx = (Ω \ crossEdgesOf Q.cluster k) ∩ H :=
    fun idx h ↦ by dsimp only [H_part]; split_ifs <;> first | rfl | omega
  have hH_part_mid : ∀ (idx : Fin s) (h : M + 1 ≤ idx.1 ∧ idx.1 < M + 1 + r),
      H_part idx = (eC ⟨idx.1 - (M + 1), by omega⟩).1 \ H := fun idx h ↦ by
    dsimp only [H_part]; split_ifs <;> first | rfl | omega
  have hH_part_last : ∀ (idx : Fin s), idx.1 = 2 * M + 1 →
      H_part idx = (Ω \ crossEdgesOf Q.cluster k) \ H := fun idx h ↦ by
    dsimp only [H_part]; split_ifs <;> first | rfl | omega
  have hH_part_empty : ∀ (idx : Fin s), ¬ idx.1 < r → idx.1 ≠ M →
      ¬ (M + 1 ≤ idx.1 ∧ idx.1 < M + 1 + r) → idx.1 ≠ 2 * M + 1 → H_part idx = ∅ :=
    fun idx h1 h2 h3 h4 ↦ by
      dsimp only [H_part]; split_ifs; rfl
  -- Membership classification helper for `H_part`.
  have hH_mem_class : ∀ (idx : Fin s) (e : Finset V), e ∈ H_part idx →
      (∃ h : idx.1 < r, e ∈ (eC ⟨idx.1, h⟩).1 ∧ e ∈ H) ∨
      (idx.1 = M ∧ e ∈ Ω \ crossEdgesOf Q.cluster k ∧ e ∈ H) ∨
      (∃ h : M + 1 ≤ idx.1 ∧ idx.1 < M + 1 + r,
        e ∈ (eC ⟨idx.1 - (M + 1), by omega⟩).1 ∧ e ∉ H) ∨
      (idx.1 = 2 * M + 1 ∧ e ∈ Ω \ crossEdgesOf Q.cluster k ∧ e ∉ H) := fun idx e he ↦ by
    by_cases h1 : idx.1 < r
    · rw [hH_part_lt idx h1] at he; exact Or.inl ⟨h1, mem_inter.mp he⟩
    · by_cases h2 : idx.1 = M
      · rw [hH_part_M idx h2] at he; exact Or.inr (Or.inl ⟨h2, mem_inter.mp he⟩)
      · by_cases h3 : M + 1 ≤ idx.1 ∧ idx.1 < M + 1 + r
        · rw [hH_part_mid idx h3] at he; exact Or.inr (Or.inr (Or.inl ⟨h3, mem_sdiff.mp he⟩))
        · by_cases h4 : idx.1 = 2 * M + 1
          · rw [hH_part_last idx h4] at he; exact Or.inr (Or.inr (Or.inr ⟨h4, mem_sdiff.mp he⟩))
          · rw [hH_part_empty idx h1 h2 h3 h4] at he; exact absurd he (notMem_empty e)
  have hH_disj : Pairwise fun i j : Fin s ↦ Disjoint (H_part i) (H_part j) := fun i j hne ↦ by
    refine Finset.disjoint_left.mpr fun e hei hej ↦ ?_
    have hdisj_C : ∀ (a b : Fin r), a ≠ b → Disjoint (eC a).1 (eC b).1 := fun a b hab ↦
      Q.parts_disjoint k (mem_Icc.mpr ⟨hk, le_rfl⟩) (eC a).2 (eC b).2 fun h ↦
        hab (eC.injective (Subtype.ext h))
    rcases hH_mem_class i e hei with ⟨h1i, heCi, heHi⟩ | ⟨h2i, heOi, heHi⟩ |
        ⟨h3i, heCi, heHi⟩ | ⟨h4i, heOi, heHi⟩ <;>
      rcases hH_mem_class j e hej with ⟨h1j, heCj, heHj⟩ | ⟨h2j, heOj, heHj⟩ |
        ⟨h3j, heCj, heHj⟩ | ⟨h4j, heOj, heHj⟩
    · exact Finset.disjoint_left.mp (hdisj_C ⟨i.1, h1i⟩ ⟨j.1, h1j⟩ fun h ↦
        hne (Fin.ext (Fin.mk.inj h))) heCi heCj
    · exact (mem_sdiff.mp heOj).2 (hQ_parts_sub_cross _ (eC _).2 heCi)
    · exact heHj heHi
    · exact heHj heHi
    · exact (mem_sdiff.mp heOi).2 (hQ_parts_sub_cross _ (eC _).2 heCj)
    · exact hne (Fin.ext (h2i.trans h2j.symm))
    · exact heHj heHi
    · exact heHj heHi
    · exact heHi heHj
    · exact heHi heHj
    · exact Finset.disjoint_left.mp (hdisj_C ⟨i.1 - (M + 1), by omega⟩ ⟨j.1 - (M + 1), by omega⟩
        fun h ↦ hne (Fin.ext (by have := Fin.mk.inj h; omega))) heCi heCj
    · exact (mem_sdiff.mp heOj).2 (hQ_parts_sub_cross _ (eC _).2 heCi)
    · exact heHi heHj
    · exact heHi heHj
    · exact (mem_sdiff.mp heOi).2 (hQ_parts_sub_cross _ (eC _).2 heCj)
    · exact hne (Fin.ext (h4i.trans h4j.symm))
  have hH_cov : univ.biUnion H_part = Ω := by
    ext e; simp only [mem_biUnion, mem_univ, true_and]
    refine ⟨fun ⟨idx, he⟩ ↦ ?_, fun heΩ ↦ ?_⟩
    · rcases hH_mem_class idx e he with ⟨_, _, heH⟩ | ⟨_, heO, _⟩ |
          ⟨_, heC, _⟩ | ⟨_, heO, _⟩
      · exact hH heH
      · exact (mem_sdiff.mp heO).1
      · exact mem_powersetCard.mpr ⟨subset_univ _,
          (mem_crossEdgesOf.mp (hQ_parts_sub_cross _ (eC _).2 heC)).1⟩
      · exact (mem_sdiff.mp heO).1
    · by_cases hcr : e ∈ crossEdgesOf Q.cluster k
      · rw [← Q.parts_cover k (mem_Icc.mpr ⟨hk, le_rfl⟩)] at hcr
        rcases mem_biUnion.mp hcr with ⟨C, hC, heC⟩
        let a : Fin r := eC.symm ⟨C, hC⟩
        have hCa : (eC a).1 = C := congrArg Subtype.val (eC.apply_symm_apply ⟨C, hC⟩)
        by_cases heH : e ∈ H
        · refine ⟨⟨a.1, by omega⟩, ?_⟩
          rw [hH_part_lt ⟨a.1, by omega⟩ a.2]; exact mem_inter.mpr ⟨hCa.symm ▸ heC, heH⟩
        · refine ⟨⟨M + 1 + a.1, by omega⟩, ?_⟩
          rw [hH_part_mid ⟨M + 1 + a.1, by omega⟩ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left a.2 _⟩]
          have ha_eq : (⟨M + 1 + a.1 - (M + 1), by omega⟩ : Fin r) = a :=
            Fin.ext (Nat.add_sub_cancel_left _ _)
          dsimp only; rw [ha_eq, hCa]; exact mem_sdiff.mpr ⟨heC, heH⟩
      · by_cases heH : e ∈ H
        · refine ⟨⟨M, by omega⟩, ?_⟩
          rw [hH_part_M ⟨M, by omega⟩ rfl]; exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨heΩ, hcr⟩, heH⟩
        · refine ⟨⟨2 * M + 1, by omega⟩, ?_⟩
          rw [hH_part_last ⟨2 * M + 1, by omega⟩ rfl]
          exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨heΩ, hcr⟩, heH⟩
  have hH_ref : ∀ idx : Fin s, (∃ C ∈ Q.parts k, H_part idx ⊆ C) ∨
      H_part idx ⊆ Ω \ crossEdgesOf Q.cluster k := fun idx ↦ by
    by_cases h1 : idx.1 < r
    · rw [hH_part_lt idx h1]
      exact Or.inl ⟨(eC ⟨idx.1, h1⟩).1, (eC ⟨idx.1, h1⟩).2, inter_subset_left⟩
    · by_cases h2 : idx.1 = M
      · rw [hH_part_M idx h2]; exact Or.inr inter_subset_left
      · by_cases h3 : M + 1 ≤ idx.1 ∧ idx.1 < M + 1 + r
        · rw [hH_part_mid idx h3]
          exact Or.inl ⟨(eC ⟨idx.1 - (M + 1), by omega⟩).1, (eC _).2, sdiff_subset⟩
        · by_cases h4 : idx.1 = 2 * M + 1
          · rw [hH_part_last idx h4]; exact Or.inr sdiff_subset
          · rw [hH_part_empty idx h1 h2 h3 h4]; exact Or.inr (empty_subset _)
  obtain ⟨aP, P, G_part, hP_eq, hP_bd, _, hPQ, _, hG_cov, hG_reg, hG_ed, hG_pres⟩ :=
    hral V Q H_part ((le_max_left _ _).trans hn) hQ_eq hQ_bd hH_disj hH_cov hH_ref
  let I_H : Finset (Fin s) := univ.filter fun idx : Fin s ↦ idx.1 < r ∨ idx.1 = M
  let G : Finset (Finset V) := I_H.biUnion G_part
  have hH_eq_bi : H = I_H.biUnion H_part := by
    ext e; simp only [mem_biUnion, I_H, mem_filter, mem_univ, true_and]
    refine ⟨fun heH ↦ ?_, fun ⟨idx, hidx, he⟩ ↦ ?_⟩
    · have heΩ : e ∈ Ω := hH heH
      by_cases hcr : e ∈ crossEdgesOf Q.cluster k
      · rw [← Q.parts_cover k (mem_Icc.mpr ⟨hk, le_rfl⟩)] at hcr
        rcases mem_biUnion.mp hcr with ⟨C, hC, heC⟩
        let a : Fin r := eC.symm ⟨C, hC⟩
        have hCa : (eC a).1 = C := congrArg Subtype.val (eC.apply_symm_apply ⟨C, hC⟩)
        refine ⟨⟨a.1, by omega⟩, Or.inl a.2, ?_⟩
        rw [hH_part_lt ⟨a.1, by omega⟩ a.2]; exact mem_inter.mpr ⟨hCa.symm ▸ heC, heH⟩
      · refine ⟨⟨M, by omega⟩, Or.inr rfl, ?_⟩
        rw [hH_part_M ⟨M, by omega⟩ rfl]; exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨heΩ, hcr⟩, heH⟩
    · rcases hidx with h1 | h2
      · rw [hH_part_lt idx h1] at he; exact (mem_inter.mp he).2
      · rw [hH_part_M idx h2] at he; exact (mem_inter.mp he).2
  have hG_sub_Ω : G ⊆ Ω := biUnion_subset.mpr fun idx _ ↦
    (subset_biUnion_of_mem G_part (mem_univ idx)).trans (le_of_eq hG_cov)
  refine ⟨aP, P, G, hG_sub_Ω, hP_eq, hP_bd, ?_, ?_⟩
  · -- Perfect `ε aP`-regularity of `G`: on each `P`-polyad, `G` agrees with a single `G_part i₀`.
    refine P.isPerfectlyRegular_iff.mpr fun Phat hPhat ↦ ?_
    set KP := crossCliquesOf P.cluster (k - 1) k Phat
    have hG_eq_single : ∃ i₀ : Fin s, G ∩ KP = G_part i₀ ∩ KP := by
      by_cases hhit : (KP ∩ crossEdgesOf Q.cluster k).Nonempty
      · have hhit_tr : (KP ∩ crossEdgesOf (Q.truncate hk).cluster k).Nonempty := by
          simpa only [Q.truncate_cluster hk] using hhit
        obtain ⟨B₀, hB₀, hKP_sub⟩ := P.polyadBlocks_refines_of_refines hPQ
          (P.polyadBlocks_def ▸ mem_image_of_mem _ hPhat) hhit_tr
        rw [(Q.truncate hk).polyadBlocks_def] at hB₀
        rcases mem_image.mp hB₀ with ⟨Qhat₀, hQhat₀_tr, rfl⟩
        have hQhat₀ : Qhat₀ ∈ Q.polyads (k - 1) := by
          rwa [Q.truncate_polyads hk (mem_Icc.mpr ⟨by omega, le_rfl⟩)] at hQhat₀_tr
        have hKP_sub_Q0 : KP ⊆ crossCliquesOf Q.cluster (k - 1) k Qhat₀ := by
          simpa only [Q.truncate_cluster hk] using hKP_sub
        obtain ⟨φQ⟩ := Q.exists_labelling
        have hk1Q : k - 1 ∈ Icc 1 (k + 1 - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨x₀, hx₀, hQhat₀_eq⟩ := (φQ.polyadOfAddress_bijOn hk1Q).surjOn (mem_coe.mpr hQhat₀)
        have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
        have hak1 : trivVec (k + 1) k = 1 := trivVec_of_ne_one (k + 1) (by omega)
        have hC₀_eq : φQ.cellOfAddress (k - 1) x₀ 0 = crossCliquesOf Q.cluster (k - 1) k Qhat₀ := by
          have hcov := φQ.cellOfAddress_refines_polyadOfAddress (by omega : 1 ≤ k - 1)
            (by omega : k - 1 + 1 ≤ k + 1 - 1) x₀
          rw [hk_sub, hak1, range_one, singleton_biUnion, hQhat₀_eq] at hcov
          exact hcov
        have hC₀_mem : crossCliquesOf Q.cluster (k - 1) k Qhat₀ ∈ Q.parts k := by
          rw [← hC₀_eq]
          have hbij := φQ.cellOfAddress_bijOn (by omega : 1 ≤ k - 1)
            (by omega : k - 1 + 1 ≤ k + 1 - 1)
          have h0_mem : (0 : ℕ) ∈ range (trivVec (k + 1) (k - 1 + 1)) := by
            rw [hk_sub, hak1, range_one]; exact mem_singleton_self 0
          have hmap := hbij.mapsTo (Set.mk_mem_prod hx₀ (mem_coe.mpr h0_mem))
          simpa only [hk_sub, mem_coe] using hmap
        let a₀ : Fin r := eC.symm ⟨crossCliquesOf Q.cluster (k - 1) k Qhat₀, hC₀_mem⟩
        have hCa₀ : (eC a₀).1 = crossCliquesOf Q.cluster (k - 1) k Qhat₀ :=
          congrArg Subtype.val (eC.apply_symm_apply _)
        let i₀ : Fin s := ⟨a₀.1, by omega⟩
        refine ⟨i₀, ?_⟩
        ext e; simp only [G, mem_inter, mem_biUnion, I_H, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨⟨idx, hidx, heG⟩, heKP⟩ ↦ ⟨?_, heKP⟩,
          fun ⟨heG, heKP⟩ ↦ ⟨⟨i₀, Or.inl a₀.2, heG⟩, heKP⟩⟩
        have heC₀ : e ∈ (eC a₀).1 := hCa₀ ▸ hKP_sub_Q0 heKP
        rcases hidx with h1 | h2
        · have hsubC : H_part idx ⊆ (eC ⟨idx.1, h1⟩).1 := by
            rw [hH_part_lt idx h1]; exact inter_subset_left
          have heCi : e ∈ (eC ⟨idx.1, h1⟩).1 :=
            (hG_pres idx).1 _ (eC ⟨idx.1, h1⟩).2 hsubC heG
          have ha_eq : (⟨idx.1, h1⟩ : Fin r) = a₀ := by_contra fun hne ↦
            Finset.disjoint_left.mp (Q.parts_disjoint k (mem_Icc.mpr ⟨hk, le_rfl⟩)
              (eC ⟨idx.1, h1⟩).2 (eC a₀).2 fun h ↦ hne (eC.injective (Subtype.ext h))) heCi heC₀
          exact (Fin.ext (Fin.mk.inj ha_eq) : idx = i₀) ▸ heG
        · have hsub_out : H_part idx ⊆ Ω \ crossEdgesOf Q.cluster k := by
            rw [hH_part_M idx h2]; exact inter_subset_left
          have he_out := (hG_pres idx).2 hsub_out heG
          exact absurd (hQ_parts_sub_cross _ (eC a₀).2 heC₀) (mem_sdiff.mp he_out).2
      · let i₀ : Fin s := ⟨M, by omega⟩
        refine ⟨i₀, ?_⟩
        ext e; simp only [G, mem_inter, mem_biUnion, I_H, mem_filter, mem_univ, true_and]
        refine ⟨fun ⟨⟨idx, hidx, heG⟩, heKP⟩ ↦ ⟨?_, heKP⟩,
          fun ⟨heG, heKP⟩ ↦ ⟨⟨i₀, Or.inr rfl, heG⟩, heKP⟩⟩
        rcases hidx with h1 | h2
        · have hsubC : H_part idx ⊆ (eC ⟨idx.1, h1⟩).1 := by
            rw [hH_part_lt idx h1]; exact inter_subset_left
          have heCi := (hG_pres idx).1 _ (eC ⟨idx.1, h1⟩).2 hsubC heG
          exact absurd ⟨e, mem_inter.mpr ⟨heKP, hQ_parts_sub_cross _ (eC _).2 heCi⟩⟩ hhit
        · exact (Fin.ext h2 : idx = i₀) ▸ heG
    obtain ⟨i₀, hi₀⟩ := hG_eq_single
    obtain ⟨d, hd, hreg⟩ := P.isPerfectlyRegular_iff.mp (hG_reg i₀) Phat hPhat
    exact ⟨d, hd, (isPolyadRegular_congr_inter (by
      rw [P.polyadSupportedCliques_finpartition k Phat]; exact hi₀)).mpr hreg⟩
  · -- Edit-distance bound `|G ∆ H| ≤ ∑ i, |G_part i ∆ H_part i| ≤ ν * C(|V|, k)`.
    have hsub_sd : G ∆ H ⊆ I_H.biUnion fun idx ↦ G_part idx ∆ H_part idx := by
      intro e he; simp only [mem_symmDiff, G, hH_eq_bi, mem_biUnion] at he ⊢
      rcases he with ⟨⟨idx, hidx, heG⟩, hnotH⟩ | ⟨⟨idx, hidx, heH⟩, hnotG⟩
      · exact ⟨idx, hidx, Or.inl ⟨heG, fun h ↦ hnotH ⟨idx, hidx, h⟩⟩⟩
      · exact ⟨idx, hidx, Or.inr ⟨heH, fun h ↦ hnotG ⟨idx, hidx, h⟩⟩⟩
    have hcard_le : (#(G ∆ H) : ℝ) ≤ ∑ idx : Fin s, (#(G_part idx ∆ H_part idx) : ℝ) := by
      have h1 : #(G ∆ H) ≤ ∑ idx ∈ I_H, #(G_part idx ∆ H_part idx) :=
        (card_le_card hsub_sd).trans card_biUnion_le
      have h2 : (∑ idx ∈ I_H, #(G_part idx ∆ H_part idx)) ≤
          ∑ idx : Fin s, #(G_part idx ∆ H_part idx) :=
        sum_le_sum_of_subset (subset_univ I_H)
      exact_mod_cast h1.trans h2
    exact hcard_le.trans hG_ed

/-- Concrete non-vacuity witness for `rodl_schacht_regular_approximation` at `k = 2`. -/
public theorem exists_regular_approximation_witness :
    ∃ t₀ n₀ : ℕ, 2 ≤ t₀ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
        n₀ ≤ Fintype.card V →
        H ⊆ (univ : Finset V).powersetCard 2 →
        ∃ (a : ℕ → ℕ) (P : PartitePartitionFamily 2 a V) (G : Finset (Finset V)),
          G ⊆ (univ : Finset V).powersetCard 2 ∧
          P.IsExactEquitable (1 / 2) (1 / 4) ∧
          P.IsBounded t₀ ∧
          P.IsPerfectlyRegular (1 / 4) G ∧
          (#(G ∆ H) : ℝ) ≤ (1 / 4) * ((Fintype.card V).choose 2 : ℝ) :=
  rodl_schacht_regular_approximation.{0} (k := 2) le_rfl (by norm_num) (by norm_num)
    (fun _ ↦ 1 / 4) (fun _ ↦ ⟨by norm_num, by norm_num⟩)

end PublicTheorems

end TauCeti
