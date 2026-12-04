/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ModularForms.GhostGouveaLayers
public import PaperLib.NumberTheory.ModularForms.GhostRankCompanion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.NumberTheory.ModularForms.GhostDualityPairing
import PaperLib.NumberTheory.ModularForms.GhostNearSteinberg
import TauCeti.Analysis.Convex.Sequence.Basic

/-!
# Discrete Laplacian and `p`-Scaling Duality for Ghost `Δ'` Polygons

This module establishes the lower-convex-hull contact representation of `ghostDelta` and the
`p`-scaling discrete second-difference lower bound for `ghostDeltaPrime` under standard Lean axioms.

## Main results

* `PaperLib.ModularForm.GhostSeries.ghostDeltaPrime_neg_eq`
* `PaperLib.ModularForm.GhostSeries.ghostDelta_neg_eq`
* `PaperLib.ModularForm.GhostSeries.ghostDelta_eq_convex_comb`
* `PaperLib.ModularForm.GhostSeries.ghostDeltaPrime_secondDiff_data`

## References

* R. Liu, N. X. Truong, L. Xiao, and B. Zhao, "A local analogue of the ghost conjecture of
  Bergdall–Pollack", *Peking Math. J.* **7** (2024), 247–344, Section 5.
-/

public section

open Filter Polynomial Topology
open scoped BigOperators

namespace PaperLib.ModularForm.GhostSeries

open _root_.ModularForm.GhostSeries

/-! ### 1. Duality reflection and lower convex hull representation -/

/-- **Ghost duality reflection for `Δ'`** (`Δ'_{k_bullet, -ℓ} = Δ'_{k_bullet, ℓ}` for
`2 |ℓ| ≤ d_{k_bullet}^new`). -/
theorem ghostDeltaPrime_neg_eq {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ : ℤ}
    (hℓ : 2 * |ℓ| ≤ newClassicalRank p a s k_bullet) :
    ghostDeltaPrime p a s k_bullet (-ℓ) = ghostDeltaPrime p a s k_bullet ℓ := by
  have hnonneg : ∀ m : ℕ, 2 * (m : ℤ) ≤ newClassicalRank p a s k_bullet →
      ghostDeltaPrime p a s k_bullet (-(m : ℤ)) = ghostDeltaPrime p a s k_bullet (m : ℤ) := by
    intro m hm
    set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    have hnew_def := newClassicalRank_eq p a s k_bullet
    have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
      dsimp [L_max]; omega
    set j : ℕ := L_max - m
    have hdual := ghostPuncturedDuality p hp ha1 ha2 hs k_bullet j (by omega)
    have hur_nn := unramifiedClassicalRank_nonneg_of_lt a (by omega) hs k_bullet
    have hidx_pos : (2 * (k_bullet : ℤ) + 2 - 2 * deltaShift p a s -
        unramifiedClassicalRank p a s k_bullet - (j : ℤ)).toNat =
        ((k_bullet : ℤ) + 1 - deltaShift p a s + (m : ℤ)).toNat := by dsimp [j]; omega
    have hidx_neg : (unramifiedClassicalRank p a s k_bullet + (j : ℤ)).toNat =
        ((k_bullet : ℤ) + 1 - deltaShift p a s + -(m : ℤ)).toNat := by dsimp [j]; omega
    rw [hidx_pos, hidx_neg] at hdual
    have hsdiff : ∀ idx : ℕ, ghostHatFactor p a s idx {k_bullet} =
        ∏ k' ∈ (Finset.range (ghostSupportBound p idx)).erase k_bullet,
          (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
            ghostExp p a s idx k' := fun idx ↦ by
      rw [ghostHatFactor_eq, Finset.sdiff_singleton_eq_erase]
    rw [hsdiff, hsdiff] at hdual
    have hrhs_eq : (newClassicalRank p a s k_bullet : ℝ) / 2 - (j : ℝ) = (m : ℝ) := by
      have hm_le : m ≤ L_max := by omega
      have hcast_new : (newClassicalRank p a s k_bullet : ℝ) = 2 * (L_max : ℝ) := by
        exact_mod_cast hnew_even
      have hcast_j : (j : ℝ) = (L_max : ℝ) - (m : ℝ) := by dsimp [j]; exact Nat.cast_sub hm_le
      rw [hcast_new, hcast_j]; ring
    rw [hrhs_eq] at hdual
    rw [ghostDeltaPrime_eq, ghostDeltaPrime_eq]
    push_cast; linarith
  rcases le_or_gt 0 ℓ with h0 | hneg
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [abs_of_nonneg (by positivity)] at hℓ
    exact hnonneg m hℓ
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, ℓ = -(m : ℤ) := ⟨(-ℓ).toNat, by omega⟩
    rw [hm, neg_neg]
    rw [hm, abs_neg, abs_of_nonneg (by positivity)] at hℓ
    exact (hnonneg m hℓ).symm

/-- **Ghost duality reflection for `Δ`** (`Δ_{k_bullet, -ℓ} = Δ_{k_bullet, ℓ}` for
`2 |ℓ| ≤ d_{k_bullet}^new`). -/
theorem ghostDelta_neg_eq {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ : ℤ}
    (hℓ : 2 * |ℓ| ≤ newClassicalRank p a s k_bullet) :
    ghostDelta p a s k_bullet (-ℓ) = ghostDelta p a s k_bullet ℓ := by
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have hnew_def := newClassicalRank_eq p a s k_bullet
    have := abs_nonneg ℓ
    dsimp [L_max]; omega
  have hrefl_in : (fun m : ℕ ↦
      if m ≤ 2 * L_max then ghostDeltaPrimeSeq p a s k_bullet (2 * L_max - m) else ⊤) =
      ghostDeltaPrimeSeq p a s k_bullet := by
    funext m
    by_cases hm : m ≤ 2 * L_max
    · have hsub_le : 2 * L_max - m ≤ 2 * L_max := Nat.sub_le _ _
      rw [ite_eq_left hm, ghostDeltaPrimeSeq_apply, ghostDeltaPrimeSeq_apply]
      dsimp only
      have hsub_le' : 2 * L_max - m ≤ 2 * (newClassicalRank p a s k_bullet / 2).toNat := hsub_le
      have hm' : m ≤ 2 * (newClassicalRank p a s k_bullet / 2).toNat := hm
      rw [ite_eq_left hsub_le', ite_eq_left hm', WithTop.coe_eq_coe]
      have hneg_idx :
          (((2 * L_max - m : ℕ) : ℤ) - (L_max : ℤ)) = -((m : ℤ) - (L_max : ℤ)) := by omega
      change ghostDeltaPrime p a s k_bullet (((2 * L_max - m : ℕ) : ℤ) - (L_max : ℤ)) =
        ghostDeltaPrime p a s k_bullet ((m : ℤ) - (L_max : ℤ))
      rw [hneg_idx]
      refine ghostDeltaPrime_neg_eq hp ha1 ha2 hs k_bullet ?_
      have : |(m : ℤ) - (L_max : ℤ)| ≤ (L_max : ℤ) := by rw [abs_le]; omega
      omega
    · rw [ite_eq_right hm, ghostDeltaPrimeSeq_apply]; dsimp only
      have hm' : ¬ m ≤ 2 * (newClassicalRank p a s k_bullet / 2).toNat := hm
      rw [ite_eq_right hm']
  have hgt : ∀ m, 2 * L_max < m → ghostDeltaPrimeSeq p a s k_bullet m = ⊤ := by
    intro m hm; rw [ghostDeltaPrimeSeq_apply]; dsimp only
    have hm' : ¬ m ≤ 2 * (newClassicalRank p a s k_bullet / 2).toNat := not_le.mpr hm
    rw [ite_eq_right hm']
  have hrefl_env := TauCeti.lowerConvexEnvelope_reflect hgt
  rw [hrefl_in] at hrefl_env
  rw [ghostDelta_eq, ghostDelta_eq, ghostDeltaSeq_eq]
  have habs_pair := abs_le.mp (show |ℓ| ≤ (L_max : ℤ) by omega)
  set m_pos : ℕ := ((L_max : ℤ) + ℓ).toNat
  have hm_pos_le : m_pos ≤ 2 * L_max := by dsimp [m_pos]; omega
  have hm_neg_eq : ((L_max : ℤ) + -ℓ).toNat = 2 * L_max - m_pos := by dsimp [m_pos]; omega
  change (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet)
      ((L_max : ℤ) + -ℓ).toNat).untop₀ =
    (TauCeti.lowerConvexEnvelope (ghostDeltaPrimeSeq p a s k_bullet) m_pos).untop₀
  rw [hm_neg_eq]
  have heval := congrFun hrefl_env m_pos
  simp only [hm_pos_le, ↓reduceIte] at heval
  rw [← heval]

private lemma deltaPrime_neg_eq {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ : ℤ}
    (hℓ : 2 * |ℓ| ≤ newClassicalRank p a s k_bullet) :
    ghostDeltaPrime p a s k_bullet (-ℓ) = ghostDeltaPrime p a s k_bullet ℓ :=
  ghostDeltaPrime_neg_eq hp ha1 ha2 hs k_bullet hℓ

private lemma delta_neg_eq {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ : ℤ}
    (hℓ : 2 * |ℓ| ≤ newClassicalRank p a s k_bullet) :
    ghostDelta p a s k_bullet (-ℓ) = ghostDelta p a s k_bullet ℓ :=
  ghostDelta_neg_eq hp ha1 ha2 hs k_bullet hℓ

/-- Every ordinate `ghostDelta p a s k_bullet ℓ''` (`1 ≤ ℓ'' ≤ L_max`) equals a convex combination
`α * Δ'_{a} + β * Δ'_{b}` with `0 ≤ a ≤ b ≤ L_max`, `ℓ'' ≤ b`, and `ℓ'' ≤ α * a + β * b`. -/
theorem ghostDelta_eq_convex_comb {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {ℓ'' : ℕ}
    (hℓ''_pos : 1 ≤ ℓ'') (hℓ''_le : 2 * (ℓ'' : ℤ) ≤ newClassicalRank p a s k_bullet) :
    let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    ∃ (u v : ℕ) (α β : ℝ), u ≤ v ∧ v ≤ L_max ∧ ℓ'' ≤ v ∧ 0 ≤ α ∧ 0 ≤ β ∧ α + β = 1 ∧
      (ℓ'' : ℝ) ≤ α * (u : ℝ) + β * (v : ℝ) ∧
      ghostDelta p a s k_bullet (ℓ'' : ℤ) =
        α * ghostDeltaPrime p a s k_bullet (u : ℤ) +
          β * ghostDeltaPrime p a s k_bullet (v : ℤ) := by
  classical
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet
    dsimp [L_max]; omega
  have hℓ''_L : ℓ'' ≤ L_max := by omega
  set g := ghostDeltaPrimeSeq p a s k_bullet
  set h := TauCeti.lowerConvexEnvelope g
  have hh_eq : ghostDeltaSeq p a s k_bullet = h := ghostDeltaSeq_eq p a s k_bullet
  have hadm : TauCeti.IsAdmissible g := isAdmissible_ghostDeltaPrimeSeq p a s k_bullet
  have hconv : TauCeti.IsConvexSeq h := TauCeti.isConvexSeq_lowerConvexEnvelope g
  have hfin : ∀ i ≤ 2 * L_max, h i ≠ ⊤ := fun i hi ↦ by
    rw [← hh_eq]; exact ghostDeltaSeq_ne_top hi
  have h0_eq : h 0 = g 0 :=
    TauCeti.lowerConvexEnvelope_eq_of_forall_lt hadm (p := 0) (fun i hi ↦ by omega)
  have h2L_eq : h (2 * L_max) = g (2 * L_max) := by
    have hgt : ∀ i, 2 * L_max < i → g i = ⊤ := fun i hi ↦ by
      dsimp [g]; rw [ghostDeltaPrimeSeq_apply]; dsimp only
      have : ¬ i ≤ 2 * L_max := not_le.mpr hi
      exact ite_eq_right this
    exact TauCeti.lowerConvexEnvelope_eq_of_forall_gt hgt
  set m : ℕ := L_max + ℓ''
  have hm_le : m ≤ 2 * L_max := by omega
  set S_lo : Finset ℕ := (Finset.Icc 0 m).filter (fun i ↦ h i = g i)
  have hS_lo_ne : S_lo.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, h0_eq⟩⟩
  set m₁ : ℕ := S_lo.max' hS_lo_ne
  have hm₁_mem := Finset.mem_filter.mp (Finset.max'_mem S_lo hS_lo_ne)
  have hm₁_le : m₁ ≤ m := (Finset.mem_Icc.mp hm₁_mem.1).2
  have hm₁_eq : h m₁ = g m₁ := hm₁_mem.2
  set S_hi : Finset ℕ := (Finset.Icc m (2 * L_max)).filter (fun i ↦ h i = g i)
  have hS_hi_ne : S_hi.Nonempty :=
    ⟨2 * L_max, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_le, le_rfl⟩, h2L_eq⟩⟩
  set m₂ : ℕ := S_hi.min' hS_hi_ne
  have hm₂_mem := Finset.mem_filter.mp (Finset.min'_mem S_hi hS_hi_ne)
  have hm₂_ge : m ≤ m₂ := (Finset.mem_Icc.mp hm₂_mem.1).1
  have hm₂_le : m₂ ≤ 2 * L_max := (Finset.mem_Icc.mp hm₂_mem.1).2
  have hm₂_eq : h m₂ = g m₂ := hm₂_mem.2
  have hslope_eq : ∀ i : ℕ, m₁ < i → i < m₂ →
      TauCeti.unitSlope h (i - 1) = TauCeti.unitSlope h i := by
    intro i hi1 hi2
    have hne : h i ≠ g i := by
      intro heq
      rcases le_or_gt i m with him | him
      · have hmem : i ∈ S_lo :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, him⟩, heq⟩
        exact absurd (Finset.le_max' S_lo i hmem) (not_le.mpr hi1)
      · have hmem : i ∈ S_hi :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨him.le, by omega⟩, heq⟩
        exact absurd (Finset.min'_le S_hi i hmem) (not_le.mpr hi2)
    have hle : TauCeti.unitSlope h (i - 1) ≤ TauCeti.unitSlope h i := by
      rw [TauCeti.unitSlope_def, TauCeti.unitSlope_def]
      have htwo := (TauCeti.isConvexSeq_iff_two_mul_le.mp hconv).2 (i - 1)
        (hfin (i - 1) (by omega)) (hfin (i - 1 + 2) (by omega))
      have h1 : i - 1 + 1 = i := by omega
      have h2 : i - 1 + 2 = i + 1 := by omega
      rw [h1, h2] at htwo
      rw [h1]
      linarith
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · exact absurd (PowerSeries.lowerConvexEnvelope_eq_of_unitSlope_lt hadm (by omega)
        (hfin (i - 1) (by omega)) (hfin (i + 1) (by omega)) hlt) hne
  have hval_eval : ∀ i ≤ 2 * L_max,
      (h i).untop₀ = ghostDelta p a s k_bullet ((i : ℤ) - (L_max : ℤ)) := by
    intro i _
    rw [ghostDelta_eq, hh_eq]
    have hidx : ((L_max : ℤ) + ((i : ℤ) - (L_max : ℤ))).toNat = i := by omega
    dsimp only
    rw [hidx]
  have hg_eval : ∀ i ≤ 2 * L_max,
      (g i).untop₀ = ghostDeltaPrime p a s k_bullet ((i : ℤ) - (L_max : ℤ)) := by
    intro i hi
    dsimp [g]; rw [ghostDeltaPrimeSeq_apply]; dsimp only
    rw [ite_eq_left hi, WithTop.untop₀_coe]
  by_cases hflat : m₁ = m₂
  · have hm_eq_m₂ : m = m₂ := by omega
    refine ⟨ℓ'', ℓ'', 0, 1, le_rfl, hℓ''_L, le_rfl, le_rfl, zero_le_one, by norm_num, by simp, ?_⟩
    have hdm : ghostDelta p a s k_bullet (ℓ'' : ℤ) = (h m).untop₀ := by
      have := hval_eval m hm_le
      have hsub : (m : ℤ) - (L_max : ℤ) = (ℓ'' : ℤ) := by dsimp [m]; omega
      rw [hsub] at this; exact this.symm
    rw [hdm, hm_eq_m₂, hm₂_eq, hg_eval m₂ hm₂_le, ← hm_eq_m₂]
    have hsub : (m : ℤ) - (L_max : ℤ) = (ℓ'' : ℤ) := by dsimp [m]; omega
    rw [hsub]; ring
  · have hm₁_lt_m₂ : m₁ < m₂ := by omega
    set sl : ℝ := TauCeti.unitSlope h m₁
    have hsl_const : ∀ i : ℕ, m₁ ≤ i → i < m₂ → TauCeti.unitSlope h i = sl := by
      intro i hi1 hi2
      induction i with
      | zero =>
        have h0 : m₁ = 0 := by omega
        dsimp only [sl]; rw [h0]
      | succ r ih =>
        by_cases hr : m₁ = r + 1
        · dsimp only [sl]; rw [hr]
        · rw [← hslope_eq (r + 1) (by omega) hi2]
          exact ih (by omega) (by omega)
    have haff : ∀ i : ℕ, m₁ ≤ i → i ≤ m₂ →
        (h i).untop₀ = (h m₁).untop₀ + ((i - m₁ : ℕ) : ℝ) * sl := by
      intro i hi1 hi2
      induction i with
      | zero =>
        have h0 : m₁ = 0 := by omega
        rw [h0]; simp
      | succ r ih =>
        by_cases hr : m₁ = r + 1
        · rw [hr]; simp
        · have ihr := ih (by omega) (by omega)
          have hstep := hsl_const r (by omega) (by omega)
          rw [TauCeti.unitSlope_def] at hstep
          have hsub : ((r + 1 - m₁ : ℕ) : ℝ) = ((r - m₁ : ℕ) : ℝ) + 1 := by
            exact_mod_cast (by omega : r + 1 - m₁ = (r - m₁) + 1)
          rw [hsub]; linarith
    by_cases hm₁_ge : L_max ≤ m₁
    · set u : ℕ := m₁ - L_max
      set v : ℕ := m₂ - L_max
      have hu_lt_v : u < v := by dsimp [u, v]; omega
      set α : ℝ := ((v - ℓ'' : ℕ) : ℝ) / ((v - u : ℕ) : ℝ)
      set β : ℝ := ((ℓ'' - u : ℕ) : ℝ) / ((v - u : ℕ) : ℝ)
      have hden_pos : (0 : ℝ) < ((v - u : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < v - u)
      have hαβ_sum : α + β = 1 := by
        dsimp [α, β]; rw [← add_div, div_eq_one_iff_eq hden_pos.ne']
        exact_mod_cast (by omega : (v - ℓ'') + (ℓ'' - u) = v - u)
      have hconv_idx : (ℓ'' : ℝ) = α * (u : ℝ) + β * (v : ℝ) := by
        dsimp [α, β]
        have h1 : ((v - ℓ'' : ℕ) : ℝ) = (v : ℝ) - (ℓ'' : ℝ) := Nat.cast_sub (by dsimp [v]; omega)
        have h2 : ((ℓ'' - u : ℕ) : ℝ) = (ℓ'' : ℝ) - (u : ℝ) := Nat.cast_sub (by dsimp [u]; omega)
        have h3 : ((v - u : ℕ) : ℝ) = (v : ℝ) - (u : ℝ) := Nat.cast_sub hu_lt_v.le
        rw [h1, h2, h3]; field_simp [show (v : ℝ) - (u : ℝ) ≠ 0 by linarith]; ring
      refine ⟨u, v, α, β, hu_lt_v.le, by dsimp [v]; omega, by dsimp [v]; omega,
        by dsimp [α]; positivity, by dsimp [β]; positivity, hαβ_sum, hconv_idx.le, ?_⟩
      have hdm : ghostDelta p a s k_bullet (ℓ'' : ℤ) = (h m).untop₀ := by
        have := hval_eval m hm_le
        have hsub : (m : ℤ) - (L_max : ℤ) = (ℓ'' : ℤ) := by dsimp [m]; omega
        rw [hsub] at this; exact this.symm
      have hm₁_val : (h m₁).untop₀ = ghostDeltaPrime p a s k_bullet (u : ℤ) := by
        rw [hm₁_eq, hg_eval m₁ (by omega)]
        congr 1; dsimp [u]; omega
      have hm₂_val : (h m₂).untop₀ = ghostDeltaPrime p a s k_bullet (v : ℤ) := by
        rw [hm₂_eq, hg_eval m₂ hm₂_le]
        congr 1; dsimp [v]; omega
      have haff_m := haff m hm₁_le hm₂_ge
      have haff_m₂ := haff m₂ hm₁_lt_m₂.le le_rfl
      have h1 : ((m - m₁ : ℕ) : ℝ) = ((ℓ'' - u : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [m, u]; omega : m - m₁ = ℓ'' - u)
      have h2 : ((m₂ - m₁ : ℕ) : ℝ) = ((v - u : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp [v, u]; omega : m₂ - m₁ = v - u)
      rw [h1] at haff_m; rw [h2] at haff_m₂
      have hsl_eq : sl = (ghostDeltaPrime p a s k_bullet (v : ℤ) -
          ghostDeltaPrime p a s k_bullet (u : ℤ)) / ((v - u : ℕ) : ℝ) := by
        rw [eq_div_iff hden_pos.ne']; linarith
      rw [hdm, haff_m, hm₁_val, hsl_eq]
      dsimp [α, β]
      have hsum_cast : ((v - ℓ'' : ℕ) : ℝ) + ((ℓ'' - u : ℕ) : ℝ) = ((v - u : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (v - ℓ'') + (ℓ'' - u) = v - u)
      field_simp [hden_pos.ne']
      rw [← hsum_cast]; ring
    · have hm₁_lt_L : m₁ < L_max := by omega
      have hL_lt_m₂ : L_max < m₂ := by omega
      have hsl_prev := hsl_const (L_max - 1) (by omega) (by omega)
      have hsl_next := hsl_const L_max (by omega) hL_lt_m₂
      rw [TauCeti.unitSlope_def] at hsl_prev hsl_next
      have h1_eq : L_max - 1 + 1 = L_max := by omega
      rw [h1_eq] at hsl_prev
      have hsym : (h (L_max - 1)).untop₀ = (h (L_max + 1)).untop₀ := by
        rw [hval_eval (L_max - 1) (by omega), hval_eval (L_max + 1) (by omega)]
        have ha1' : ((L_max - 1 : ℕ) : ℤ) - (L_max : ℤ) = -1 := by omega
        have ha2' : ((L_max + 1 : ℕ) : ℤ) - (L_max : ℤ) = 1 := by omega
        rw [ha1', ha2']
        exact delta_neg_eq hp ha1 ha2 hs k_bullet (by norm_num; omega)
      have hsl0 : sl = 0 := by linarith
      set v : ℕ := m₂ - L_max
      refine ⟨v, v, 0, 1, le_rfl, by dsimp [v]; omega, by dsimp [v]; omega, le_rfl, zero_le_one,
        by norm_num,
        by rw [zero_mul, zero_add, one_mul]; exact_mod_cast (by dsimp [v]; omega : ℓ'' ≤ v), ?_⟩
      have hdm : ghostDelta p a s k_bullet (ℓ'' : ℤ) = (h m).untop₀ := by
        have := hval_eval m hm_le
        have hsub : (m : ℤ) - (L_max : ℤ) = (ℓ'' : ℤ) := by dsimp [m]; omega
        rw [hsub] at this; exact this.symm
      have hm₂_val : (h m₂).untop₀ = ghostDeltaPrime p a s k_bullet (v : ℤ) := by
        rw [hm₂_eq, hg_eval m₂ hm₂_le]
        congr 1; dsimp [v]; omega
      have haff_m := haff m hm₁_le hm₂_ge
      have haff_m₂ := haff m₂ hm₁_lt_m₂.le le_rfl
      rw [hsl0, mul_zero, add_zero] at haff_m haff_m₂
      rw [hdm, haff_m, ← haff_m₂, hm₂_val]; ring

private lemma urShift1_add_urShift2 {p a s : ℕ} (hp : 7 ≤ p) (ha2 : a ≤ p - 4) (hs : s < p - 1) :
    urShift1 p a s + urShift2 p a s =
      (ghostBaseWeight p a s : ℤ) + ((p : ℤ) + 1) * deltaShift p a s := by
  have hp2 : 2 < p := by omega
  have hgb := ghostBaseWeight_eq p a s
  have hmod2s := coe_modSubOne_eq_emod hp2 ((a : ℤ) + 2 * (s : ℤ))
  have hdiv2s := Int.emod_def ((a : ℤ) + 2 * (s : ℤ)) ((p : ℤ) - 1)
  have hmod_as : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) =
      if a + s < p - 1 then (a : ℤ) + (s : ℤ) else (a : ℤ) + (s : ℤ) - ((p : ℤ) - 1) := by
    rw [coe_modSubOne_eq_emod hp2]
    split_ifs with h
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · have h1 : (a : ℤ) + (s : ℤ) = ((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1)) + ((p : ℤ) - 1) := by ring
      rw [h1, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; ring
  rw [urShift1_eq, urShift2_eq, deltaShift_eq, hgb]
  split_ifs with h
  · rw [hmod_as, ite_eq_left h]
    have heq : (s : ℤ) + ((a : ℤ) + (s : ℤ)) = (a : ℤ) + 2 * (s : ℤ) := by ring
    rw [heq]; push_cast; linarith
  · rw [hmod_as, ite_eq_right h]
    have hq_sub : ((s : ℤ) + ((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1))) / ((p : ℤ) - 1) =
        ((a : ℤ) + 2 * (s : ℤ)) / ((p : ℤ) - 1) - 1 := by
      have h1 : (s : ℤ) + ((a : ℤ) + (s : ℤ) - ((p : ℤ) - 1)) =
          ((a : ℤ) + 2 * (s : ℤ)) + (-1) * ((p : ℤ) - 1) := by ring
      rw [h1, Int.add_mul_ediv_right _ _ (by omega : ((p : ℤ) - 1) ≠ 0)]; ring
    rw [hq_sub]; push_cast; linarith

private lemma ghostUnramifiedKmax_add_symm {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (t₁ t₂ : ℤ) (ht : t₁ + t₂ = 1 - 2 * deltaShift p a s) :
    ghostUnramifiedKmax p a s t₁ + ghostUnramifiedKmax p a s t₂ =
      (ghostBaseWeight p a s : ℤ) - 2 := by
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega))
  have h2half : 2 * (((p : ℤ) + 1) / 2) = (p : ℤ) + 1 := by omega
  have hsum := urShift1_add_urShift2 hp ha2 hs
  by_cases ht1 : t₁ % 2 = 0
  · have ht2 : t₂ % 2 ≠ 0 := by omega
    rw [ghostUnramifiedKmax_even ht1, ghostUnramifiedKmax_odd ht2]
    linear_combination (((p : ℤ) + 1) / 2) * ht + (-deltaShift p a s) * h2half + hsum
  · have ht2 : t₂ % 2 = 0 := by omega
    rw [ghostUnramifiedKmax_odd ht1, ghostUnramifiedKmax_even ht2]
    linear_combination (((p : ℤ) + 1) / 2) * ht + (-deltaShift p a s) * h2half + hsum

private lemma ghostUnramifiedKmax_add_two_mul {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (t q : ℤ) :
    ghostUnramifiedKmax p a s (t + 2 * q) =
      ghostUnramifiedKmax p a s t + ((p : ℤ) + 1) * q := by
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega))
  have h2half : 2 * (((p : ℤ) + 1) / 2) = (p : ℤ) + 1 := by omega
  by_cases ht : t % 2 = 0
  · have ht' : (t + 2 * q) % 2 = 0 := by omega
    rw [ghostUnramifiedKmax_even ht, ghostUnramifiedKmax_even ht']
    linear_combination q * h2half
  · have ht' : (t + 2 * q) % 2 ≠ 0 := by omega
    rw [ghostUnramifiedKmax_odd ht, ghostUnramifiedKmax_odd ht']
    linear_combination q * h2half

private lemma ghostUnramifiedKmax_add_reflect {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) (t₁ t₂ : ℤ)
    (ht : t₁ + t₂ = 2 * ((k_bullet : ℤ) + 1 - deltaShift p a s) - 1) :
    ghostUnramifiedKmax p a s t₁ + ghostUnramifiedKmax p a s t₂ =
      ((p : ℤ) + 1) * (k_bullet : ℤ) + ((ghostBaseWeight p a s : ℤ) - 2) := by
  have hshift := ghostUnramifiedKmax_add_two_mul (p := p) (a := a) (s := s) hp
    (t₁ - 2 * (k_bullet : ℤ)) (k_bullet : ℤ)
  have h1 : t₁ - 2 * (k_bullet : ℤ) + 2 * (k_bullet : ℤ) = t₁ := by ring
  rw [h1] at hshift
  have hsym := ghostUnramifiedKmax_add_symm hp ha2 hs (t₁ - 2 * (k_bullet : ℤ)) t₂ (by omega)
  linarith

private lemma unramifiedClassicalRank_le_iff_kmax {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k : ℕ) (m : ℤ) :
    unramifiedClassicalRank p a s k ≤ m ↔ (k : ℤ) ≤ ghostUnramifiedKmax p a s m := by
  have hnn := unramifiedClassicalRank_nonneg_of_lt a (by omega) hs k
  set N : ℕ := (unramifiedClassicalRank p a s k).toNat
  have hN : unramifiedClassicalRank p a s k = (N : ℤ) := by dsimp [N]; omega
  obtain ⟨hgt, hle⟩ := ghostUnramifiedKmax_lt_of_rank_eq hp ha1 ha2 hs hN
  rw [hN]
  constructor
  · intro hNm
    rcases eq_or_lt_of_le hNm with rfl | hlt
    · exact hle
    · exact hle.trans (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs hlt).le
  · intro hk_le
    by_contra hlt
    have hm_le : m ≤ (N : ℤ) - 1 := by omega
    have hkm : ghostUnramifiedKmax p a s m ≤ ghostUnramifiedKmax p a s ((N : ℤ) - 1) := by
      rcases eq_or_lt_of_le hm_le with rfl | hlt'
      · exact le_rfl
      · exact (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs hlt').le
    omega

private lemma unramifiedClassicalRank_eq_iff_kmax {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k : ℕ) (m : ℤ) :
    unramifiedClassicalRank p a s k = m ↔
      ghostUnramifiedKmax p a s (m - 1) < (k : ℤ) ∧
        (k : ℤ) ≤ ghostUnramifiedKmax p a s m := by
  have h1 := unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k m
  have h2 := unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k (m - 1)
  omega

private lemma iwSubDur_gt_iff_mul_p {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (n : ℤ) (k'' : ℕ) :
    n < 2 * (k'' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'' ↔
      ghostUnramifiedKmax p a s n - ((ghostBaseWeight p a s : ℤ) - 2) ≤ (p : ℤ) * (k'' : ℤ) := by
  have hle_iff : n < 2 * (k'' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'' ↔
      unramifiedClassicalRank p a s k'' ≤ 2 * (k'' : ℤ) + 1 - 2 * deltaShift p a s - n := by omega
  rw [hle_iff, unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k'']
  have hshift := ghostUnramifiedKmax_add_two_mul (p := p) (a := a) (s := s) hp
    (1 - 2 * deltaShift p a s - n) (k'' : ℤ)
  have h1 : 1 - 2 * deltaShift p a s - n + 2 * (k'' : ℤ) =
      2 * (k'' : ℤ) + 1 - 2 * deltaShift p a s - n := by ring
  rw [h1] at hshift
  have hsym := ghostUnramifiedKmax_add_symm hp ha2 hs n (1 - 2 * deltaShift p a s - n) (by ring)
  have hmul : ((p : ℤ) + 1) * (k'' : ℤ) = (p : ℤ) * (k'' : ℤ) + (k'' : ℤ) := by ring
  omega

private lemma iwSubDur_eq_iff_mul_p {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet k'' : ℕ) (m : ℤ) :
    2 * (k'' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'' =
        ((k_bullet : ℤ) + 1 - deltaShift p a s) - m ↔
      ghostUnramifiedKmax p a s (((k_bullet : ℤ) + 1 - deltaShift p a s) + m - 1) - (k_bullet : ℤ) <
          (p : ℤ) * ((k_bullet : ℤ) - (k'' : ℤ)) ∧
        (p : ℤ) * ((k_bullet : ℤ) - (k'' : ℤ)) ≤
          ghostUnramifiedKmax p a s (((k_bullet : ℤ) + 1 - deltaShift p a s) + m) -
            (k_bullet : ℤ) := by
  set c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  have h1 := iwSubDur_gt_iff_mul_p hp ha1 ha2 hs (c_k - m - 1) k''
  have h2 := iwSubDur_gt_iff_mul_p hp ha1 ha2 hs (c_k - m) k''
  have hr1 := ghostUnramifiedKmax_add_reflect hp ha2 hs k_bullet (c_k + m) (c_k - m - 1) (by omega)
  have hr2 := ghostUnramifiedKmax_add_reflect hp ha2 hs k_bullet (c_k + m - 1) (c_k - m) (by omega)
  have hmul1 :
      ((p : ℤ) + 1) * (k_bullet : ℤ) = (p : ℤ) * (k_bullet : ℤ) + (k_bullet : ℤ) := by ring
  have hmul2 : (p : ℤ) * ((k_bullet : ℤ) - (k'' : ℤ)) =
      (p : ℤ) * (k_bullet : ℤ) - (p : ℤ) * (k'' : ℤ) := by ring
  omega

private lemma padicNormAddVal_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ_[p]) :
    padicNormAddVal p ℚ_[p] (∏ i ∈ s, f i) = ∑ i ∈ s, padicNormAddVal p ℚ_[p] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, AddValuation.map_mul, ih]

private lemma padicNormAddVal_pow {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (m : ℕ) :
    padicNormAddVal p ℚ_[p] (x ^ m) = m • padicNormAddVal p ℚ_[p] x := by
  induction m with
  | zero => simp
  | succ k ih => rw [pow_succ, AddValuation.map_mul, ih, succ_nsmul]

private lemma ghostDeltaPrime_eq_sum_val {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) (ℓ : ℤ) {M : ℕ}
    (hM : ghostSupportBound p ((k_bullet : ℤ) + 1 - deltaShift p a s + ℓ).toNat ≤ M) :
    let n : ℕ := ((k_bullet : ℤ) + 1 - deltaShift p a s + ℓ).toNat
    ghostDeltaPrime p a s k_bullet ℓ =
      (∑ k' ∈ (Finset.range M).erase k_bullet,
        (ghostExp p a s n k' : ℝ) *
          (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)) -
        ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (ℓ : ℝ) := by
  intro n
  rw [ghostDeltaPrime_eq]
  have hp2 : p ≠ 2 := by omega
  have hsub : (Finset.range (ghostSupportBound p n)).erase k_bullet ⊆
      (Finset.range M).erase k_bullet :=
    Finset.erase_subset_erase k_bullet (Finset.range_mono hM)
  have hval_prod :
      (padicNormAddVal p ℚ_[p]
        (((∏ k' ∈ (Finset.range (ghostSupportBound p n)).erase k_bullet,
            (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s n k').eval
          (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p])).untop₀ =
      ∑ k' ∈ (Finset.range (ghostSupportBound p n)).erase k_bullet,
        (ghostExp p a s n k' : ℝ) *
          (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) := by
    have hprod_eval :
        (((∏ k' ∈ (Finset.range (ghostSupportBound p n)).erase k_bullet,
            (Polynomial.X - Polynomial.C (weightPoint p (ghostWeight p a s k' : ℤ))) ^
              ghostExp p a s n k').eval
          (weightPoint p (ghostWeight p a s k_bullet : ℤ)) : ℤ_[p]) : ℚ_[p]) =
        ∏ k' ∈ (Finset.range (ghostSupportBound p n)).erase k_bullet,
          (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n k' := by
      change (algebraMap ℤ_[p] ℚ_[p]) _ = _
      rw [Polynomial.eval_prod, map_prod]
      refine Finset.prod_congr rfl fun k' _ ↦ ?_
      simp [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hprod_eval, padicNormAddVal_prod]
    have hterm : ∀ k' ∈ (Finset.range (ghostSupportBound p n)).erase k_bullet,
        padicNormAddVal p ℚ_[p]
          ((((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ^
            ghostExp p a s n k') =
        (((ghostExp p a s n k' : ℝ) *
          (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) : ℝ) :
          WithTop ℝ) := by
      intro k' hk'
      have hne : k_bullet ≠ k' := (Finset.mem_erase.mp hk').1.symm
      have hsub_ne :
          ((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        intro h0
        have heq : weightPoint p (ghostWeight p a s k_bullet : ℤ) =
            weightPoint p (ghostWeight p a s k' : ℤ) := Subtype.ext (sub_eq_zero.mp h0)
        have hgw := weightPoint_injective hp2 heq
        rw [ghostWeight_eq, ghostWeight_eq] at hgw
        have hmul : ((p - 1 : ℕ) : ℤ) * (k_bullet : ℤ) = ((p - 1 : ℕ) : ℤ) * (k' : ℤ) := by
          push_cast at hgw; linarith
        have hk_eq := mul_left_cancel₀ (by omega : ((p - 1 : ℕ) : ℤ) ≠ 0) hmul
        exact hne (by exact_mod_cast hk_eq)
      rw [padicNormAddVal_pow]
      have hv := padicNormAddVal_weight_sub_eq_factorization (p := p) (a := a) (s := s) hp2 hne
      have hne_top : padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p])) ≠ ⊤ := by
        rw [padicNormAddVal_apply_of_ne_zero hsub_ne]; exact WithTop.coe_ne_top
      rw [← WithTop.coe_untop₀_of_ne_top hne_top, hv]
      have hnsmul : ∀ (m : ℕ) (r : ℝ), m • (r : WithTop ℝ) = (((m : ℝ) * r : ℝ) : WithTop ℝ) := by
        intro m r
        induction m with
        | zero => simp
        | succ d ih =>
          rw [succ_nsmul, ih, ← WithTop.coe_add]
          congr 1; push_cast; ring
      exact hnsmul _ _
    rw [Finset.sum_congr rfl hterm, ← WithTop.coe_sum, WithTop.untop₀_coe]
  rw [hval_prod]
  congr 1
  refine Finset.sum_subset hsub fun k' hk' hk'_not ↦ ?_
  have hge : ghostSupportBound p n ≤ k' := by
    simp only [Finset.mem_erase, Finset.mem_range] at hk' hk'_not
    omega
  rw [ghostExp_eq_zero_of_ge_bound (by omega) (by omega) hs hge]
  simp

private lemma newClassicalRank_pos_of_pos {p a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < newClassicalRank p a s k := by
  have hdur : unramifiedClassicalRank p a s k < (k : ℤ) + 1 - deltaShift p a s := by
    have hd := ghostDeltaShift_bounds (a := a) hp hs
    have hu := ghostUrShift_relations hp ha1 ha2 hs
    rw [unramifiedClassicalRank_eq]
    by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.cast_one]
      have h1 : (1 - urShift2 p a s) / ((p : ℤ) + 1) < 0 :=
        Int.ediv_lt_of_lt_mul (by omega) (by omega)
      by_cases hd0 : deltaShift p a s = 0
      · have h2 : (1 - urShift1 p a s) / ((p : ℤ) + 1) < 1 :=
          Int.ediv_lt_of_lt_mul (by omega) (by omega)
        omega
      · have hd1 : deltaShift p a s = 1 := by omega
        have ht1_ge2 : 2 ≤ urShift1 p a s := by
          rw [urShift1_eq]
          split_ifs with h
          · rw [deltaShift_eq] at hd1
            have hmod : (modSubOne p ((a : ℤ) + (s : ℤ)) : ℤ) = (a : ℤ) + (s : ℤ) := by
              rw [coe_modSubOne_eq_emod (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
            rw [hmod] at hd1
            have hm := Int.ediv_mul_le ((s : ℤ) + ((a : ℤ) + (s : ℤ)))
              (by omega : ((p : ℤ) - 1) ≠ 0)
            rw [hd1, one_mul] at hm
            omega
          · omega
        have h2 : (1 - urShift1 p a s) / ((p : ℤ) + 1) < 0 :=
          Int.ediv_lt_of_lt_mul (by omega) (by omega)
        omega
    · have hk2 : 2 ≤ k := by omega
      have hq1_le : ((k : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) * ((p : ℤ) + 1) ≤
          (k : ℤ) - urShift1 p a s :=
        Int.ediv_mul_le _ (by omega)
      have hq2_le : ((k : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) * ((p : ℤ) + 1) ≤
          (k : ℤ) - urShift2 p a s :=
        Int.ediv_mul_le _ (by omega)
      have hq1_nn : -1 ≤ ((k : ℤ) - urShift1 p a s) / ((p : ℤ) + 1) :=
        Int.le_ediv_of_mul_le (by omega) (by omega)
      have hq2_nn : -1 ≤ ((k : ℤ) - urShift2 p a s) / ((p : ℤ) + 1) :=
        Int.le_ediv_of_mul_le (by omega) (by omega)
      nlinarith
  rw [newClassicalRank_eq]; omega

private lemma kmax_sub_base_lower {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) {m : ℤ} (hm : 0 ≤ m) :
    -((p : ℤ) - 1) ≤ ghostUnramifiedKmax p a s m - ((ghostBaseWeight p a s : ℤ) - 2) := by
  have hgb_le : (ghostBaseWeight p a s : ℤ) - 2 ≤ (p : ℤ) - 2 := by
    rw [ghostBaseWeight_eq]
    have := modSubOne_lt (by omega : 2 < p) ((a : ℤ) + 2 * (s : ℤ))
    omega
  have hd := ghostDeltaShift_bounds (a := a) hp hs
  have hu := ghostUrShift_relations hp ha1 ha2 hs
  have hk0 : -1 ≤ ghostUnramifiedKmax p a s 0 := by
    rw [ghostUnramifiedKmax_even (by decide)]; omega
  have hkm : ghostUnramifiedKmax p a s 0 ≤ ghostUnramifiedKmax p a s m := by
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact le_rfl
    · exact (ghostUnramifiedKmax_strictMono hp ha1 ha2 hs hlt).le
  omega

private lemma p_scaling_sum_identity {p : ℕ} [Fact p.Prime] {U V : Finset ℕ}
    (h0V : 0 ∉ V)
    (himg : V.image (p * ·) = U.filter (fun x ↦ p ∣ x)) :
    (∑ x ∈ U, ((x.factorization p + 1 : ℕ) : ℝ)) -
      (∑ y ∈ V, ((y.factorization p + 1 : ℕ) : ℝ)) = (U.card : ℝ) := by
  have hp_prime : p.Prime := Fact.out
  have hsplit : ∑ x ∈ U, ((x.factorization p + 1 : ℕ) : ℝ) =
      (∑ x ∈ U.filter (fun x ↦ p ∣ x), ((x.factorization p + 1 : ℕ) : ℝ)) +
      (∑ x ∈ U.filter (fun x ↦ ¬ p ∣ x), ((x.factorization p + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hndvd : ∑ x ∈ U.filter (fun x ↦ ¬ p ∣ x), ((x.factorization p + 1 : ℕ) : ℝ) =
      ((U.filter (fun x ↦ ¬ p ∣ x)).card : ℝ) := by
    calc
      ∑ x ∈ U.filter (fun x ↦ ¬ p ∣ x), ((x.factorization p + 1 : ℕ) : ℝ)
        = ∑ _x ∈ U.filter (fun x ↦ ¬ p ∣ x), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hnd : ¬ p ∣ x := (Finset.mem_filter.mp hx).2
            rw [Nat.factorization_eq_zero_of_not_dvd hnd]; norm_num
      _ = ((U.filter (fun x ↦ ¬ p ∣ x)).card : ℝ) := by simp
  have hdvd : ∑ x ∈ U.filter (fun x ↦ p ∣ x), ((x.factorization p + 1 : ℕ) : ℝ) =
      (∑ y ∈ V, ((y.factorization p + 1 : ℕ) : ℝ)) + (V.card : ℝ) := by
    rw [← himg, Finset.sum_image (fun y₁ _ y₂ _ h ↦ Nat.eq_of_mul_eq_mul_left hp_prime.pos h)]
    have hstep : ∀ y ∈ V, (((p * y).factorization p + 1 : ℕ) : ℝ) =
        ((y.factorization p + 1 : ℕ) : ℝ) + 1 := by
      intro y hy
      have hy0 : y ≠ 0 := fun h0 ↦ h0V (h0 ▸ hy)
      rw [Nat.factorization_mul hp_prime.ne_zero hy0, Finsupp.add_apply,
        Nat.Prime.factorization_self hp_prime]
      push_cast; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcardV : V.card = (U.filter (fun x ↦ p ∣ x)).card := by
    rw [← himg, Finset.card_image_of_injective V
      (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp_prime.pos h)]
  have hcardU : ((U.filter (fun x ↦ p ∣ x)).card : ℝ) +
      ((U.filter (fun x ↦ ¬ p ∣ x)).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := U) (p := fun x ↦ p ∣ x)
  rw [hsplit, hdvd, hndvd]
  have hcardV_r : (V.card : ℝ) = ((U.filter (fun x ↦ p ∣ x)).card : ℝ) := by exact_mod_cast hcardV
  linarith

private noncomputable def pScalingBound (p a s k_bullet : ℕ) : ℕ :=
  let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  ghostSupportBound p ((c_k + (L_max : ℤ)).toNat + 1) + k_bullet + 2

private noncomputable def pScalingP1 (p a s k_bullet : ℕ) (m : ℤ) : ℝ :=
  let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  ∑ k' ∈ ((Finset.range (pScalingBound p a s k_bullet)).erase k_bullet).filter
    (fun k' ↦ 0 < newClassicalRank p a s k' ∧ unramifiedClassicalRank p a s k' = c_k + m),
    (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)

private noncomputable def pScalingP2 (p a s k_bullet : ℕ) (m : ℤ) : ℝ :=
  let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  ∑ k' ∈ ((Finset.range (pScalingBound p a s k_bullet)).erase k_bullet).filter
    (fun k' ↦ 0 < newClassicalRank p a s k' ∧
      2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k' = c_k + m),
    (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)

private noncomputable def pScalingN (p a s k_bullet : ℕ) (m : ℤ) : ℝ :=
  let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
  2 * ∑ k' ∈ ((Finset.range (pScalingBound p a s k_bullet)).erase k_bullet).filter
    (fun k' ↦ 0 < newClassicalRank p a s k' ∧ (k' : ℤ) + 1 - deltaShift p a s = c_k + m),
    (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)

private lemma kmax_step_period {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) (m : ℤ) :
    let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
    let u₀ : ℕ := (ghostUnramifiedKmax p a s c_k - ghostUnramifiedKmax p a s (c_k - 1)).toNat
    let u₁ : ℕ := (ghostUnramifiedKmax p a s (c_k + 1) - ghostUnramifiedKmax p a s c_k).toNat
    ghostUnramifiedKmax p a s (c_k + m) - ghostUnramifiedKmax p a s (c_k + m - 1) =
      if m % 2 = 0 then (u₀ : ℤ) else (u₁ : ℤ) := by
  intro c_k u₀ u₁
  have hu0_b := ghostUnramifiedKmax_step_bounds hp ha1 ha2 hs (c_k - 1)
  have hu1_b := ghostUnramifiedKmax_step_bounds hp ha1 ha2 hs c_k
  have hu0_z : (u₀ : ℤ) = ghostUnramifiedKmax p a s c_k - ghostUnramifiedKmax p a s (c_k - 1) := by
    dsimp [u₀]; have : c_k - 1 + 1 = c_k := by ring
    rw [this] at hu0_b; omega
  have hu1_z : (u₁ : ℤ) = ghostUnramifiedKmax p a s (c_k + 1) - ghostUnramifiedKmax p a s c_k := by
    dsimp [u₁]; omega
  have hq := ghostUnramifiedKmax_add_two_mul (p := p) (a := a) (s := s) hp
  by_cases hm : m % 2 = 0
  · obtain ⟨q, hq_eq⟩ : ∃ q : ℤ, m = 2 * q := ⟨m / 2, by omega⟩
    rw [ite_eq_left hm, hq_eq]
    have h1 := hq c_k q
    have h2 := hq (c_k - 1) q
    have ha' : c_k - 1 + 2 * q = c_k + 2 * q - 1 := by ring
    rw [ha'] at h2; linarith
  · obtain ⟨q, hq_eq⟩ : ∃ q : ℤ, m = 1 + 2 * q := ⟨(m - 1) / 2, by omega⟩
    rw [ite_eq_right hm, hq_eq]
    have h1 := hq (c_k + 1) q
    have h2 := hq c_k q
    have ha1' : c_k + 1 + 2 * q = c_k + (1 + 2 * q) := by ring
    have ha2' : c_k + 2 * q = c_k + (1 + 2 * q) - 1 := by ring
    rw [ha1'] at h1; rw [ha2'] at h2; linarith

private lemma pScaling_P1_sub_P2 {p a s : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (ha1 : 1 ≤ a)
    (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) {m : ℤ}
    (hm : |m| < ((newClassicalRank p a s k_bullet / 2).toNat : ℤ)) :
    let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
    let u₀ : ℕ := (ghostUnramifiedKmax p a s c_k - ghostUnramifiedKmax p a s (c_k - 1)).toNat
    let u₁ : ℕ := (ghostUnramifiedKmax p a s (c_k + 1) - ghostUnramifiedKmax p a s c_k).toNat
    pScalingP1 p a s k_bullet m - pScalingP2 p a s k_bullet (-m) =
      ((if m % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) := by
  intro c_k u₀ u₁
  set L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
  have hnew_nn := newClassicalRank_nonneg (by omega) ha1 ha2 hs k_bullet
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet; dsimp [L_max]; omega
  have hck_sub_L : c_k - (L_max : ℤ) = unramifiedClassicalRank p a s k_bullet := by
    have := newClassicalRank_eq p a s k_bullet; dsimp [c_k, L_max]; omega
  have hur_nn := unramifiedClassicalRank_nonneg_of_lt a (by omega) hs k_bullet
  have hm_abs := abs_lt.mp hm
  have hcm_gt_dur : unramifiedClassicalRank p a s k_bullet < c_k + m := by omega
  have hcm_pos : 1 ≤ c_k + m := by omega
  have hA_ge : (k_bullet : ℤ) ≤ ghostUnramifiedKmax p a s (c_k + m - 1) := by
    rw [← unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k_bullet]; omega
  set A : ℕ := (ghostUnramifiedKmax p a s (c_k + m - 1) - (k_bullet : ℤ)).toNat
  set B : ℕ := (ghostUnramifiedKmax p a s (c_k + m) - (k_bullet : ℤ)).toNat
  have hA_z : (A : ℤ) = ghostUnramifiedKmax p a s (c_k + m - 1) - (k_bullet : ℤ) := by
    dsimp [A]; omega
  have hB_z : (B : ℤ) = ghostUnramifiedKmax p a s (c_k + m) - (k_bullet : ℤ) := by
    have hstep := ghostUnramifiedKmax_step_bounds hp ha1 ha2 hs (c_k + m - 1)
    have : c_k + m - 1 + 1 = c_k + m := by ring
    rw [this] at hstep; dsimp [B]; omega
  set U : Finset ℕ := Finset.Icc (A + 1) B
  set V : Finset ℕ := (Finset.Icc 1 k_bullet).filter (fun y ↦ A < p * y ∧ p * y ≤ B)
  have h0V : 0 ∉ V := by simp [V]
  have hB_le_pk : (B : ℤ) ≤ (p : ℤ) * (k_bullet : ℤ) + ((p : ℤ) - 1) := by
    have hr := ghostUnramifiedKmax_add_reflect hp ha2 hs k_bullet (c_k + m) (c_k - m - 1) (by omega)
    have hlb := kmax_sub_base_lower hp ha1 ha2 hs (m := c_k - m - 1) (by omega)
    linarith
  have himg : V.image (p * ·) = U.filter (fun x ↦ p ∣ x) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, U, V]
    constructor
    · rintro ⟨y, ⟨⟨hy1, _⟩, hyA, hyB⟩, rfl⟩
      exact ⟨⟨by omega, hyB⟩, dvd_mul_right p y⟩
    · rintro ⟨⟨hxA, hxB⟩, ⟨y, rfl⟩⟩
      refine ⟨y, ⟨⟨?_, ?_⟩, by omega, hxB⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (fun hy0 ↦ by rw [hy0, mul_zero] at hxA; omega)
      · by_contra hgt
        have hy_ge : (k_bullet : ℤ) + 1 ≤ (y : ℤ) := by omega
        have hpy_ge : (p : ℤ) * ((k_bullet : ℤ) + 1) ≤ (p : ℤ) * (y : ℤ) := by nlinarith
        have hxB_z : (p : ℤ) * (y : ℤ) ≤ (B : ℤ) := by exact_mod_cast hxB
        linarith
  have hcardU : (U.card : ℤ) = if m % 2 = 0 then (u₀ : ℤ) else (u₁ : ℤ) := by
    have hc : U.card = B - A := by dsimp [U]; rw [Nat.card_Icc]; omega
    have hstep := kmax_step_period hp ha1 ha2 hs k_bullet m
    have hBA : A ≤ B := by
      have := ghostUnramifiedKmax_step_bounds hp ha1 ha2 hs (c_k + m - 1)
      have h1 : c_k + m - 1 + 1 = c_k + m := by ring
      rw [h1] at this; omega
    have : (U.card : ℤ) = (B : ℤ) - (A : ℤ) := by rw [hc]; exact Nat.cast_sub hBA
    linarith
  have hP1_eq : pScalingP1 p a s k_bullet m = ∑ x ∈ U, ((x.factorization p + 1 : ℕ) : ℝ) := by
    dsimp only [pScalingP1]
    refine Finset.sum_bij (fun k' _ ↦ k' - k_bullet) ?_ ?_ ?_ ?_
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk'
      have hkm := (unramifiedClassicalRank_eq_iff_kmax hp ha1 ha2 hs k' (c_k + m)).mp hk'.2.2
      simp only [Finset.mem_Icc, U]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk₁ hk₂
      have hm1 := (unramifiedClassicalRank_eq_iff_kmax hp ha1 ha2 hs k₁ (c_k + m)).mp hk₁.2.2
      have hm2 := (unramifiedClassicalRank_eq_iff_kmax hp ha1 ha2 hs k₂ (c_k + m)).mp hk₂.2.2
      omega
    · intro x hx
      simp only [Finset.mem_Icc, U] at hx
      refine ⟨k_bullet + x, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      have hdur_eq : unramifiedClassicalRank p a s (k_bullet + x) = c_k + m :=
        (unramifiedClassicalRank_eq_iff_kmax hp ha1 ha2 hs (k_bullet + x) (c_k + m)).mpr
          ⟨by push_cast; omega, by push_cast; omega⟩
      have hlt_M : k_bullet + x < pScalingBound p a s k_bullet := by
        by_contra hge
        have hge_sb : ghostSupportBound p ((c_k + (L_max : ℤ)).toNat + 1) ≤ k_bullet + x := by
          dsimp [pScalingBound, c_k, L_max] at hge ⊢; omega
        have hlt := lt_unramifiedClassicalRank_of_supportBound_le (a := a) (s := s)
          (by omega) (by omega) hs hge_sb
        omega
      exact ⟨⟨by omega, hlt_M⟩, newClassicalRank_pos_of_pos hp ha1 ha2 hs (by omega), hdur_eq⟩
    · intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk'
      have hkm := (unramifiedClassicalRank_eq_iff_kmax hp ha1 ha2 hs k' (c_k + m)).mp hk'.2.2
      have hna : Int.natAbs ((k_bullet : ℤ) - (k' : ℤ)) = k' - k_bullet := by omega
      rw [hna]
  have hmp_AB : ∀ k'' : ℕ,
      2 * (k'' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k'' = c_k - m ↔
        (A : ℤ) < (p : ℤ) * ((k_bullet : ℤ) - (k'' : ℤ)) ∧
          (p : ℤ) * ((k_bullet : ℤ) - (k'' : ℤ)) ≤ (B : ℤ) := by
    intro k''
    have h1 := iwSubDur_eq_iff_mul_p hp ha1 ha2 hs k_bullet k'' m
    dsimp only [c_k] at hA_z hB_z ⊢
    rw [h1, hA_z, hB_z]
  have hP2_eq : pScalingP2 p a s k_bullet (-m) = ∑ y ∈ V, ((y.factorization p + 1 : ℕ) : ℝ) := by
    dsimp only [pScalingP2]
    refine Finset.sum_bij (fun k'' _ ↦ k_bullet - k'') ?_ ?_ ?_ ?_
    · intro k'' hk''
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk''
      have hmp := (hmp_AB k'').mp (by linarith [hk''.2.2])
      simp only [Finset.mem_filter, Finset.mem_Icc, V]
      have hlt_kb : k'' < k_bullet := by
        have hpos : (0 : ℤ) < (p : ℤ) * ((k_bullet : ℤ) - (k'' : ℤ)) :=
          lt_of_le_of_lt (Nat.cast_nonneg A) hmp.1
        have hsub_pos := pos_of_mul_pos_right hpos (by omega : (0 : ℤ) ≤ (p : ℤ))
        omega
      have hmul_c : (p : ℤ) * ((k_bullet - k'' : ℕ) : ℤ) =
          (p : ℤ) * ((k_bullet : ℤ) - (k'' : ℤ)) := by rw [Nat.cast_sub hlt_kb.le]
      refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
      · exact_mod_cast (show (A : ℤ) < (p : ℤ) * ((k_bullet - k'' : ℕ) : ℤ) by linarith)
      · exact_mod_cast (show (p : ℤ) * ((k_bullet - k'' : ℕ) : ℤ) ≤ (B : ℤ) by linarith)
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk₁ hk₂
      have h1 := (hmp_AB k₁).mp (by linarith [hk₁.2.2])
      have h2 := (hmp_AB k₂).mp (by linarith [hk₂.2.2])
      have hk1_lt : k₁ < k_bullet := by
        have hsub_pos := pos_of_mul_pos_right
          (lt_of_le_of_lt (Nat.cast_nonneg A) h1.1) (by omega : (0 : ℤ) ≤ (p : ℤ))
        omega
      have hk2_lt : k₂ < k_bullet := by
        have hsub_pos := pos_of_mul_pos_right
          (lt_of_le_of_lt (Nat.cast_nonneg A) h2.1) (by omega : (0 : ℤ) ≤ (p : ℤ))
        omega
      omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc, V] at hy
      refine ⟨k_bullet - y, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
      have heq_iw : 2 * ((k_bullet - y : ℕ) : ℤ) + 2 - 2 * deltaShift p a s -
          unramifiedClassicalRank p a s (k_bullet - y) = c_k + -m := by
        have heq_sub : c_k + -m = c_k - m := by ring
        rw [heq_sub, hmp_AB (k_bullet - y)]
        have hsub : (k_bullet : ℤ) - ((k_bullet - y : ℕ) : ℤ) = (y : ℤ) := by
          rw [Nat.cast_sub hy.1.2]; ring
        rw [hsub]
        exact ⟨by exact_mod_cast hy.2.1, by exact_mod_cast hy.2.2⟩
      have hnew_pos : 0 < newClassicalRank p a s (k_bullet - y) := by
        by_cases hk0 : k_bullet - y = 0
        · rw [hk0] at heq_iw ⊢
          have h0_nn := newClassicalRank_nonneg (by omega) ha1 ha2 hs 0
          by_contra hle0
          have hnew0 : newClassicalRank p a s 0 = 0 := by omega
          have hdur_le_k :
              unramifiedClassicalRank p a s 0 ≤ unramifiedClassicalRank p a s k_bullet := by
            rw [unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs 0]
            have := (unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k_bullet
              (unramifiedClassicalRank p a s k_bullet)).mp le_rfl
            omega
          rw [newClassicalRank_eq] at hnew0
          omega
        · exact newClassicalRank_pos_of_pos hp ha1 ha2 hs (by omega)
      have hlt_M : k_bullet - y < pScalingBound p a s k_bullet := by dsimp [pScalingBound]; omega
      exact ⟨⟨by omega, hlt_M⟩, hnew_pos, heq_iw⟩
    · intro k'' hk''
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range] at hk''
      have hmp := (hmp_AB k'').mp (by linarith [hk''.2.2])
      have hlt_kb : k'' < k_bullet := by
        have hsub_pos := pos_of_mul_pos_right
          (lt_of_le_of_lt (Nat.cast_nonneg A) hmp.1) (by omega : (0 : ℤ) ≤ (p : ℤ))
        omega
      have hna : Int.natAbs ((k_bullet : ℤ) - (k'' : ℤ)) = k_bullet - k'' := by omega
      rw [hna]
  rw [hP1_eq, hP2_eq, p_scaling_sum_identity h0V himg]
  have hcardU_r : (U.card : ℝ) = ((if m % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) := by
    split_ifs at hcardU ⊢ <;> exact_mod_cast hcardU
  exact hcardU_r

/-- Packaged second-difference lower bound on `Δ'` using `p`-scaling duality. -/
theorem ghostDeltaPrime_secondDiff_data {p : ℕ} [Fact p.Prime] {a s : ℕ} (hp : 7 ≤ p)
    (ha1 : 1 ≤ a) (ha2 : a ≤ p - 4) (hs : s < p - 1) (k_bullet : ℕ) :
    let L_max : ℕ := (newClassicalRank p a s k_bullet / 2).toNat
    let c_k : ℤ := (k_bullet : ℤ) + 1 - deltaShift p a s
    let u₀ : ℕ := (ghostUnramifiedKmax p a s c_k - ghostUnramifiedKmax p a s (c_k - 1)).toNat
    let u₁ : ℕ := (ghostUnramifiedKmax p a s (c_k + 1) - ghostUnramifiedKmax p a s c_k).toNat
    3 ≤ u₀ ∧ u₀ ≤ p - 2 ∧ 3 ≤ u₁ ∧ u₁ ≤ p - 2 ∧ u₀ + u₁ = p + 1 ∧
    ∃ E : ℕ → ℝ,
      (∀ j, 0 ≤ E j) ∧
      (1 ≤ L_max →
        ghostDeltaPrime p a s k_bullet 1 - 2 * ghostDeltaPrime p a s k_bullet 0 +
          ghostDeltaPrime p a s k_bullet (-1) = (u₀ : ℝ) + 2 * E 0) ∧
      (∀ j : ℕ, 1 ≤ j → j < L_max →
        (((if j % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) - 2) + E j -
          2 * ((j.factorization p : ℕ) : ℝ) ≤
        ghostDeltaPrime p a s k_bullet ((j : ℤ) + 1) -
          2 * ghostDeltaPrime p a s k_bullet (j : ℤ) +
          ghostDeltaPrime p a s k_bullet ((j : ℤ) - 1)) ∧
      (∀ (k' j : ℕ), k' ≠ k_bullet → j < L_max →
        (|unramifiedClassicalRank p a s k' - c_k| = (j : ℤ) ∨
          |(2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k') - c_k| =
            (j : ℤ)) →
        (padicNormAddVal p ℚ_[p]
          (((weightPoint p (ghostWeight p a s k_bullet : ℤ) : ℤ_[p]) : ℚ_[p]) -
            ((weightPoint p (ghostWeight p a s k' : ℤ) : ℤ_[p]) : ℚ_[p]))).untop₀ - 1 ≤ E j) := by
  intro L_max c_k u₀ u₁
  have hp2 : p ≠ 2 := by omega
  have hnew_nn := newClassicalRank_nonneg (by omega) ha1 ha2 hs k_bullet
  have hnew_even : newClassicalRank p a s k_bullet = 2 * (L_max : ℤ) := by
    have := newClassicalRank_eq p a s k_bullet; dsimp [L_max]; omega
  have hck_sub_L : c_k - (L_max : ℤ) = unramifiedClassicalRank p a s k_bullet := by
    have := newClassicalRank_eq p a s k_bullet; dsimp [c_k, L_max]; omega
  have hur_nn := unramifiedClassicalRank_nonneg_of_lt a (by omega) hs k_bullet
  have hu0_b := ghostUnramifiedKmax_step_bounds hp ha1 ha2 hs (c_k - 1)
  have hu1_b := ghostUnramifiedKmax_step_bounds hp ha1 ha2 hs c_k
  have hstep2 := ghostUnramifiedKmax_add_two (p := p) (a := a) (s := s) hp (c_k - 1)
  have hstep2' : c_k - 1 + 2 = c_k + 1 := by ring
  rw [hstep2'] at hstep2
  have hu0_z : (u₀ : ℤ) = ghostUnramifiedKmax p a s c_k - ghostUnramifiedKmax p a s (c_k - 1) := by
    dsimp [u₀]; have : c_k - 1 + 1 = c_k := by ring
    rw [this] at hu0_b; omega
  have hu1_z : (u₁ : ℤ) = ghostUnramifiedKmax p a s (c_k + 1) - ghostUnramifiedKmax p a s c_k := by
    dsimp [u₁]; omega
  have hu_bounds : 3 ≤ u₀ ∧ u₀ ≤ p - 2 ∧ 3 ≤ u₁ ∧ u₁ ≤ p - 2 ∧ u₀ + u₁ = p + 1 := by
    have : c_k - 1 + 1 = c_k := by ring
    rw [this] at hu0_b; omega
  refine ⟨hu_bounds.1, hu_bounds.2.1, hu_bounds.2.2.1, hu_bounds.2.2.2.1, hu_bounds.2.2.2.2, ?_⟩
  set M : ℕ := pScalingBound p a s k_bullet
  let P1 : ℤ → ℝ := pScalingP1 p a s k_bullet
  let P2 : ℤ → ℝ := pScalingP2 p a s k_bullet
  let Nterm : ℤ → ℝ := pScalingN p a s k_bullet
  let E : ℕ → ℝ := fun j ↦ if j = 0 then P2 0 else P2 (-(j : ℤ)) + P2 (j : ℤ)
  have hP2_nn : ∀ m : ℤ, 0 ≤ P2 m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hE_nn : ∀ j : ℕ, 0 ≤ E j := fun j ↦ by
    dsimp only [E]; split_ifs
    · exact hP2_nn 0
    · exact add_nonneg (hP2_nn _) (hP2_nn _)
  have hkmax_period : ∀ m : ℤ,
      ghostUnramifiedKmax p a s (c_k + m) - ghostUnramifiedKmax p a s (c_k + m - 1) =
        if m % 2 = 0 then (u₀ : ℤ) else (u₁ : ℤ) :=
    kmax_step_period hp ha1 ha2 hs k_bullet
  have hP1_sub_P2 : ∀ m : ℤ, |m| < (L_max : ℤ) →
      P1 m - P2 (-m) = ((if m % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) :=
    fun _ hm ↦ pScaling_P1_sub_P2 hp ha1 ha2 hs k_bullet hm
  have hd2_eq : ∀ m : ℤ, |m| < (L_max : ℤ) →
      ghostDeltaPrime p a s k_bullet (m + 1) - 2 * ghostDeltaPrime p a s k_bullet m +
        ghostDeltaPrime p a s k_bullet (m - 1) = P1 m + P2 m - Nterm m := by
    intro m hm
    have hm_abs := abs_lt.mp hm
    have hcm_ge1 : 1 ≤ c_k + m := by omega
    have hM_ge : ∀ r : ℤ, r ∈ ({m + 1, m, m - 1} : Finset ℤ) →
        ghostSupportBound p ((c_k + r).toNat) ≤ M := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      have hr_le : (c_k + r).toNat ≤ (c_k + (L_max : ℤ)).toNat + 1 := by
        rcases hr with rfl | rfl | rfl <;> omega
      dsimp only [M, pScalingBound]
      have hsb : ghostSupportBound p (c_k + r).toNat ≤
          ghostSupportBound p ((c_k + (L_max : ℤ)).toNat + 1) := by
        rw [ghostSupportBound_eq, ghostSupportBound_eq]; exact Nat.mul_le_mul_left _ (by omega)
      dsimp only [c_k, L_max] at hsb ⊢
      omega
    rw [ghostDeltaPrime_eq_sum_val hp ha2 hs k_bullet (m + 1) (hM_ge _ (by simp)),
        ghostDeltaPrime_eq_sum_val hp ha2 hs k_bullet m (hM_ge _ (by simp)),
        ghostDeltaPrime_eq_sum_val hp ha2 hs k_bullet (m - 1) (hM_ge _ (by simp))]
    set n : ℕ := (c_k + m).toNat
    have hn1 : 1 ≤ n := by dsimp [n]; omega
    have hn_succ : (c_k + (m + 1)).toNat = n + 1 := by dsimp [n]; omega
    have hn_pred : (c_k + (m - 1)).toNat = n - 1 := by dsimp [n]; omega
    have hn_z : (n : ℤ) = c_k + m := by dsimp [n]; omega
    rw [hn_succ, hn_pred]
    have hlin :
        (∑ k' ∈ (Finset.range M).erase k_bullet,
          (ghostExp p a s (n + 1) k' : ℝ) *
            (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)) -
          ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * ((m + 1 : ℤ) : ℝ) -
        2 * ((∑ k' ∈ (Finset.range M).erase k_bullet,
          (ghostExp p a s n k' : ℝ) *
            (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)) -
          ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (m : ℝ)) +
        ((∑ k' ∈ (Finset.range M).erase k_bullet,
          (ghostExp p a s (n - 1) k' : ℝ) *
            (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)) -
          ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * ((m - 1 : ℤ) : ℝ)) =
        ∑ k' ∈ (Finset.range M).erase k_bullet,
          (((ghostExp p a s (n + 1) k' : ℤ) - 2 * (ghostExp p a s n k' : ℤ) +
            (ghostExp p a s (n - 1) k' : ℤ) : ℤ) : ℝ) *
            (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) := by
      have hcast_lin :
          ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * ((m + 1 : ℤ) : ℝ) -
          2 * (((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * (m : ℝ)) +
          ((ghostWeight p a s k_bullet : ℝ) - 2) / 2 * ((m - 1 : ℤ) : ℝ) = 0 := by
        push_cast; ring
      have hcomb :
          (∑ k' ∈ (Finset.range M).erase k_bullet,
            (ghostExp p a s (n + 1) k' : ℝ) *
              (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)) -
          2 * (∑ k' ∈ (Finset.range M).erase k_bullet,
            (ghostExp p a s n k' : ℝ) *
              (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)) +
          (∑ k' ∈ (Finset.range M).erase k_bullet,
            (ghostExp p a s (n - 1) k' : ℝ) *
              (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ)) =
          ∑ k' ∈ (Finset.range M).erase k_bullet,
            (((ghostExp p a s (n + 1) k' : ℤ) - 2 * (ghostExp p a s n k' : ℤ) +
              (ghostExp p a s (n - 1) k' : ℤ) : ℤ) : ℝ) *
              (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        push_cast; ring
      linarith
    rw [hlin]
    have hsd : ∀ k' ∈ (Finset.range M).erase k_bullet,
        (((ghostExp p a s (n + 1) k' : ℤ) - 2 * (ghostExp p a s n k' : ℤ) +
          (ghostExp p a s (n - 1) k' : ℤ) : ℤ) : ℝ) *
          (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) =
        (if 0 < newClassicalRank p a s k' ∧ unramifiedClassicalRank p a s k' = c_k + m then
          (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) else 0) +
        (if 0 < newClassicalRank p a s k' ∧
            2 * (k' : ℤ) + 2 - 2 * deltaShift p a s -
              unramifiedClassicalRank p a s k' = c_k + m then
          (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) else 0) -
        2 * (if 0 < newClassicalRank p a s k' ∧ (k' : ℤ) + 1 - deltaShift p a s = c_k + m then
          (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) else 0) := by
      intro k' _
      rw [ghostExp_secondDiff_eq (by omega) ha1 ha2 hs hn1 k', hn_z]
      by_cases hpos : 0 < newClassicalRank p a s k'
      · simp only [hpos, ↓reduceIte, true_and]
        have h1 : (c_k + m = unramifiedClassicalRank p a s k') ↔
            (unramifiedClassicalRank p a s k' = c_k + m) := eq_comm
        have h2 : (c_k + m = 2 * (k' : ℤ) + 2 - 2 * deltaShift p a s -
            unramifiedClassicalRank p a s k') ↔
            (2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k' =
              c_k + m) := eq_comm
        have h3 : (c_k + m = (k' : ℤ) + 1 - deltaShift p a s) ↔
            ((k' : ℤ) + 1 - deltaShift p a s = c_k + m) := eq_comm
        simp only [h1, h2, h3]
        split_ifs <;> push_cast <;> ring
      · simp [hpos]
    rw [Finset.sum_congr rfl hsd, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [M, c_k, P1, P2, Nterm, pScalingP1, pScalingP2, pScalingN, Finset.sum_filter]
  have hN0 : Nterm 0 = 0 := by
    dsimp only [Nterm, pScalingN]
    have hemp : ((Finset.range M).erase k_bullet).filter
        (fun k' ↦ 0 < newClassicalRank p a s k' ∧
          (k' : ℤ) + 1 - deltaShift p a s = c_k + 0) = ∅ := by
      ext k'; simp only [Finset.mem_filter, Finset.mem_erase, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hne, _⟩, _, heq⟩; dsimp [c_k] at heq; omega
    rw [hemp, Finset.sum_empty, mul_zero]
  have hN_le : ∀ m : ℤ, m ≠ 0 → Nterm m ≤ 2 * (((Int.natAbs m).factorization p + 1 : ℕ) : ℝ) := by
    intro m hm0
    dsimp only [Nterm, pScalingN]
    set S := ((Finset.range M).erase k_bullet).filter
      (fun k' ↦ 0 < newClassicalRank p a s k' ∧ (k' : ℤ) + 1 - deltaShift p a s = c_k + m)
    have hsub : S ⊆ {(k_bullet + m).toNat} := by
      intro k' hk'
      simp only [Finset.mem_filter, Finset.mem_singleton, S] at hk' ⊢
      dsimp [c_k] at hk'; omega
    have hsum_le :
        ∑ k' ∈ S, (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) ≤
        (((Int.natAbs m).factorization p + 1 : ℕ) : ℝ) := by
      rcases Finset.subset_singleton_iff.mp hsub with hemp | hsing
      · rw [hemp, Finset.sum_empty]; positivity
      · rw [hsing, Finset.sum_singleton]
        have hmem : (k_bullet + m).toNat ∈ S := by rw [hsing]; simp
        have heq := (Finset.mem_filter.mp hmem).2.2
        have hna :
            Int.natAbs ((k_bullet : ℤ) - (((k_bullet + m).toNat : ℕ) : ℤ)) = Int.natAbs m := by
          dsimp [c_k] at heq; omega
        rw [hna]
    change 2 * ∑ k' ∈ S, _ ≤ _
    linarith
  refine ⟨E, hE_nn, ?_, ?_, ?_⟩
  · intro hL1
    have hd0 := hd2_eq 0 (by simp; omega)
    have hp0 := hP1_sub_P2 0 (by simp; omega)
    simp only [zero_add, zero_sub, neg_zero, Int.zero_emod, ↓reduceIte] at hd0 hp0
    rw [hN0, sub_zero] at hd0
    dsimp only [E]; simp only [↓reduceIte]; linarith
  · intro j hj1 hjL
    have hdp_pos := hd2_eq (j : ℤ) (by rw [abs_of_nonneg (by positivity)]; omega)
    have hdp_neg := hd2_eq (-(j : ℤ)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
    have hsym_eq :
        ghostDeltaPrime p a s k_bullet ((j : ℤ) + 1) - 2 * ghostDeltaPrime p a s k_bullet (j : ℤ) +
          ghostDeltaPrime p a s k_bullet ((j : ℤ) - 1) =
        ghostDeltaPrime p a s k_bullet (-(j : ℤ) + 1) -
          2 * ghostDeltaPrime p a s k_bullet (-(j : ℤ)) +
          ghostDeltaPrime p a s k_bullet (-(j : ℤ) - 1) := by
      have h1 := deltaPrime_neg_eq hp ha1 ha2 hs k_bullet (ℓ := (j : ℤ) + 1)
        (by rw [abs_of_nonneg (by positivity)]; omega)
      have h2 := deltaPrime_neg_eq hp ha1 ha2 hs k_bullet (ℓ := (j : ℤ))
        (by rw [abs_of_nonneg (by positivity)]; omega)
      have h3 := deltaPrime_neg_eq hp ha1 ha2 hs k_bullet (ℓ := (j : ℤ) - 1)
        (by rw [abs_of_nonneg (by omega)]; omega)
      have ha1' : -((j : ℤ) + 1) = -(j : ℤ) - 1 := by ring
      have ha3' : -((j : ℤ) - 1) = -(j : ℤ) + 1 := by ring
      rw [ha1'] at h1; rw [ha3'] at h3; linarith
    have hp_pos := hP1_sub_P2 (j : ℤ) (by rw [abs_of_nonneg (by positivity)]; omega)
    have hp_neg := hP1_sub_P2 (-(j : ℤ)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
    rw [neg_neg] at hp_neg
    have hmod_eq : ((j : ℤ) % 2 = 0) ↔ (j % 2 = 0) := by omega
    have hmod_neg : ((-(j : ℤ)) % 2 = 0) ↔ (j % 2 = 0) := by omega
    simp only [hmod_eq] at hp_pos
    simp only [hmod_neg] at hp_neg
    have hNp := hN_le (j : ℤ) (by omega)
    have hNn := hN_le (-(j : ℤ)) (by omega)
    simp only [Int.natAbs_natCast, Int.natAbs_neg] at hNp hNn
    dsimp only [E]
    rw [ite_eq_right (by omega : j ≠ 0)]
    push_cast at hNp hNn hp_pos hp_neg ⊢
    linarith
  · intro k' j hne hjL hcond
    rw [padicNormAddVal_weight_sub_eq_factorization hp2 hne.symm]
    have hP1_ge_elem : ∀ m : ℤ, |m| < (L_max : ℤ) →
        unramifiedClassicalRank p a s k' = c_k + m →
        (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) - 1 ≤ P2 (-m) := by
      intro m hm hdur'
      have hm_abs := abs_lt.mp hm
      have hsc := hP1_sub_P2 m hm
      have hk'_gt : k_bullet < k' := by
        by_contra hle
        have hle' : k' ≤ k_bullet := by omega
        have hkm := (unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k_bullet
          (unramifiedClassicalRank p a s k_bullet)).mp le_rfl
        have hk'_le := (unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k'
          (unramifiedClassicalRank p a s k_bullet)).mpr (by omega)
        omega
      have hk'_lt_M : k' < M := by
        by_contra hge
        have hge_sb : ghostSupportBound p ((c_k + (L_max : ℤ)).toNat + 1) ≤ k' := by
          dsimp [M, pScalingBound, c_k, L_max] at hge ⊢; omega
        have hlt := lt_unramifiedClassicalRank_of_supportBound_le (a := a) (s := s)
          (by omega) (by omega) hs hge_sb
        omega
      set S := ((Finset.range M).erase k_bullet).filter
        (fun x ↦ 0 < newClassicalRank p a s x ∧ unramifiedClassicalRank p a s x = c_k + m)
      have hk'_mem : k' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hk'_lt_M⟩,
         newClassicalRank_pos_of_pos hp ha1 ha2 hs (by omega), hdur'⟩
      have hcardS : (S.card : ℝ) = ((if m % 2 = 0 then u₀ else u₁ : ℕ) : ℝ) := by
        have hA_ge : (k_bullet : ℤ) ≤ ghostUnramifiedKmax p a s (c_k + m - 1) := by
          rw [← unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k_bullet]; omega
        have hstep := hkmax_period m
        have hS_eq : S = Finset.Icc
            ((ghostUnramifiedKmax p a s (c_k + m - 1)).toNat + 1)
            (ghostUnramifiedKmax p a s (c_k + m)).toNat := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.mem_Icc, S]
          constructor
          · rintro ⟨_, _, hdurx⟩
            have hkm := (unramifiedClassicalRank_eq_iff_kmax hp ha1 ha2 hs x (c_k + m)).mp hdurx
            omega
          · rintro ⟨hx1, hx2⟩
            have hdurx := (unramifiedClassicalRank_eq_iff_kmax hp ha1 ha2 hs x (c_k + m)).mpr
              ⟨by omega, by omega⟩
            have hx_lt_M : x < M := by
              by_contra hge
              have hge_sb : ghostSupportBound p ((c_k + (L_max : ℤ)).toNat + 1) ≤ x := by
                dsimp [M, pScalingBound, c_k, L_max] at hge ⊢; omega
              have hlt := lt_unramifiedClassicalRank_of_supportBound_le (a := a) (s := s)
                (by omega) (by omega) hs hge_sb
              omega
            exact ⟨⟨by omega, hx_lt_M⟩, newClassicalRank_pos_of_pos hp ha1 ha2 hs (by omega), hdurx⟩
        rw [hS_eq, Nat.card_Icc]
        split_ifs at hstep ⊢ <;> exact_mod_cast (by omega :
          (ghostUnramifiedKmax p a s (c_k + m)).toNat + 1 -
            ((ghostUnramifiedKmax p a s (c_k + m - 1)).toNat + 1) = _)
      have hsum_ge :
          (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) +
            ((S.card : ℝ) - 1) ≤ P1 m := by
        dsimp only [P1, pScalingP1]
        change _ ≤ ∑ x ∈ S, (((Int.natAbs ((k_bullet : ℤ) - (x : ℤ))).factorization p + 1 : ℕ) : ℝ)
        rw [← Finset.add_sum_erase _ _ hk'_mem]
        have herase_ge : ((S.erase k').card : ℝ) ≤
            ∑ x ∈ S.erase k',
              (((Int.natAbs ((k_bullet : ℤ) - (x : ℤ))).factorization p + 1 : ℕ) : ℝ) := by
          calc
            ((S.erase k').card : ℝ) = ∑ _x ∈ S.erase k', (1 : ℝ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun _ _ ↦ by norm_cast; omega
        have hcard_er : ((S.erase k').card : ℝ) = (S.card : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hk'_mem]
          have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨k', hk'_mem⟩
          simpa using Nat.cast_sub (R := ℝ) hpos
        linarith
      linarith
    have hP2_ge_elem : ∀ m : ℤ, |m| < (L_max : ℤ) →
        2 * (k' : ℤ) + 2 - 2 * deltaShift p a s - unramifiedClassicalRank p a s k' = c_k + m →
        (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) - 1 ≤ P2 m := by
      intro m hm hiw'
      have hm_abs := abs_lt.mp hm
      have hk'_lt_kb : k' < k_bullet := by
        have hmp := (iwSubDur_eq_iff_mul_p hp ha1 ha2 hs k_bullet k' (-m)).mp
          (by dsimp [c_k] at hiw'; linarith)
        have hA_ge : (k_bullet : ℤ) ≤ ghostUnramifiedKmax p a s (c_k + -m - 1) := by
          rw [← unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k_bullet]; omega
        dsimp only [c_k] at hA_ge
        have hpos : (0 : ℤ) < (p : ℤ) * ((k_bullet : ℤ) - (k' : ℤ)) := by linarith [hmp.1]
        have hsub_pos := pos_of_mul_pos_right hpos (by omega : (0 : ℤ) ≤ (p : ℤ))
        omega
      have hnew'_pos : 0 < newClassicalRank p a s k' := by
        by_cases hk0 : k' = 0
        · subst hk0
          have h0_nn := newClassicalRank_nonneg (by omega) ha1 ha2 hs 0
          by_contra hle0
          have hnew0 : newClassicalRank p a s 0 = 0 := by omega
          have hdur_le_k :
              unramifiedClassicalRank p a s 0 ≤ unramifiedClassicalRank p a s k_bullet := by
            rw [unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs 0]
            have := (unramifiedClassicalRank_le_iff_kmax hp ha1 ha2 hs k_bullet
              (unramifiedClassicalRank p a s k_bullet)).mp le_rfl
            omega
          rw [newClassicalRank_eq] at hnew0
          omega
        · exact newClassicalRank_pos_of_pos hp ha1 ha2 hs (by omega)
      have hsingle :
          (((Int.natAbs ((k_bullet : ℤ) - (k' : ℤ))).factorization p + 1 : ℕ) : ℝ) ≤ P2 m := by
        dsimp only [P2, pScalingP2]
        refine Finset.single_le_sum (f := fun x : ℕ ↦
          (((Int.natAbs ((k_bullet : ℤ) - (x : ℤ))).factorization p + 1 : ℕ) : ℝ))
          (fun _ _ ↦ by positivity) ?_
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr (by dsimp [pScalingBound]; omega)⟩,
           hnew'_pos, hiw'⟩
      linarith
    rcases hcond with h1 | h2
    · rcases abs_eq (Nat.cast_nonneg j) |>.mp h1 with hpos | hneg
      · have hge := hP1_ge_elem (j : ℤ) (by rw [abs_of_nonneg (by positivity)]; omega) (by linarith)
        dsimp only [E]; split_ifs with hj0
        · subst hj0; simpa using hge
        · linarith [hP2_nn (j : ℤ)]
      · have hge := hP1_ge_elem (-(j : ℤ)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
          (by linarith)
        rw [neg_neg] at hge
        dsimp only [E]; split_ifs with hj0
        · subst hj0; simpa using hge
        · linarith [hP2_nn (-(j : ℤ))]
    · rcases abs_eq (Nat.cast_nonneg j) |>.mp h2 with hpos | hneg
      · have hge := hP2_ge_elem (j : ℤ) (by rw [abs_of_nonneg (by positivity)]; omega) (by linarith)
        dsimp only [E]; split_ifs with hj0
        · subst hj0; simpa using hge
        · linarith [hP2_nn (-(j : ℤ))]
      · have hge := hP2_ge_elem (-(j : ℤ)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
          (by linarith)
        dsimp only [E]; split_ifs with hj0
        · subst hj0; simpa using hge
        · linarith [hP2_nn (j : ℤ)]


end PaperLib.ModularForm.GhostSeries
