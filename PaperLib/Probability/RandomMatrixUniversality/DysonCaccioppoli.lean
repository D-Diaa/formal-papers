/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonDeGiorgi

/-!
# Dyson Brownian Motion Weight-Operator-Drift and Gronwall Estimates

This file establishes the deterministic weight-operator-drift estimates driving the
De Giorgi--Nash--Moser parabolic regularity scheme for discrete Dyson Brownian motion:
universal bulk-and-edge weight-operator-drift bounds for `polyWeight` and `polyWeight^2`
(`polyWeight_sq_c21`, `polyWeight_operator_drift_ito_le`, `polyWeight_sq_drift_ito_le`),
with zero `log N` factors.
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate

@[expose] public section

noncomputable section

namespace ProbabilityTheory

/-! ### Section 1: Universal bulk+edge weight-operator-drift bounds -/

section PolyWeightOperatorDrift

private theorem idxDist_eq_natAbs {N : ℕ} (x y : Fin N) :
    idxDist x y = (Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) : ℝ) := by
  rw [idxDist_def, abs_sub_comm, ← Int.cast_natCast (R := ℝ) y.val,
    ← Int.cast_natCast (R := ℝ) x.val, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
  rfl

private theorem polyWeight_edge_dist_ge {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN16 : 16 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_mono : Monotone z)
    {δ : ℝ} (hδκ : δ ≤ κ' / 32)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i x : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    (hx : ¬ ((κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 ∧
      (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ))) :
    κ' / 8 ≤ |z x - semicircleClassicalLocation N i.rev| := by
  have hrig1 : ∀ a : Fin N, (κ' / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith [hκ'.1]) (by linarith [hκ'.1])
  have hedge_ix := abs_sub_ge_of_bulk_edge hκ' hκN16 hz_mono
    (by linarith [hκ'.1] : δ ≤ κ' / 8) hrig1 hi1 hi2 hx
  have hzi : |z i - semicircleClassicalLocation N i.rev| ≤ δ :=
    hrig1 i (by linarith [hκ'.1]) (by linarith [hκ'.1])
  have htri : |z i - z x| ≤ |z x - semicircleClassicalLocation N i.rev| +
      |z i - semicircleClassicalLocation N i.rev| := by
    have heq : z i - z x = (z i - semicircleClassicalLocation N i.rev) -
        (z x - semicircleClassicalLocation N i.rev) := by ring
    rw [heq]; linarith only [abs_sub (z i - semicircleClassicalLocation N i.rev)
      (z x - semicircleClassicalLocation N i.rev)]
  linarith only [hedge_ix, hzi, htri, hδκ, hκ'.1]

private theorem polyWeight_edge_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN16 : 16 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_mono : Monotone z)
    {δ d : ℝ} (hδκ : δ ≤ κ' / 32) (hd : 0 < d)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i x : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    (hx : ¬ ((κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 ∧
      (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ))) :
    polyWeight (semicircleClassicalLocation N i.rev) d (z x) ≤ (8 * d / κ') ^ 2 := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hxz0 := polyWeight_edge_dist_ge hκ' hκN16 hz_mono hδκ hrig hi1 hi2 hx
  have hsq : (κ' / (8 * d)) ^ 2 ≤ ((z x - semicircleClassicalLocation N i.rev) / d) ^ 2 := by
    rw [← sq_abs ((z x - semicircleClassicalLocation N i.rev) / d), abs_div, abs_of_pos hd]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_div_iff₀ (by positivity) hd]; nlinarith only [hxz0, hd]
  have hw_eq : polyWeight (semicircleClassicalLocation N i.rev) d (z x) =
      (1 + ((z x - semicircleClassicalLocation N i.rev) / d) ^ 2)⁻¹ := rfl
  rw [hw_eq]
  calc (1 + ((z x - semicircleClassicalLocation N i.rev) / d) ^ 2)⁻¹
      ≤ ((κ' / (8 * d)) ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith only [hsq])
    _ = (8 * d / κ') ^ 2 := by rw [← inv_pow, inv_div]

/-- Exact `C^{2,1}` regularity and derivative bounds for `(polyWeight z₀ d)^2`. -/
theorem polyWeight_sq_c21 {z₀ d : ℝ} (hd : 0 < d) :
    let w := polyWeight z₀ d
    let w' := polyWeightDeriv z₀ d
    let w'' := polyWeightDeriv2 z₀ d
    let f1 : ℝ → ℝ := fun z ↦ 2 * w z * w' z
    let f2 : ℝ → ℝ := fun z ↦ 2 * w' z ^ 2 + 2 * w z * w'' z
    (∀ z, HasDerivAt (fun x ↦ w x ^ 2) (f1 z) z) ∧
    (∀ z, HasDerivAt f1 (f2 z) z) ∧
    (∀ z, |f1 z| ≤ 2 * w z ^ 2 / d) ∧
    (∀ z, |f2 z| ≤ 14 * w z ^ 2 / d ^ 2) ∧
    (∀ a b, |f2 a - f2 b| ≤ 84 / d ^ 3 * |a - b|) := by
  intro w w' w'' f1 f2
  obtain ⟨hd1, hd2, hb1, hb2, hlip⟩ := polyWeight_c21 (z₀ := z₀) hd
  have hw_le1 : ∀ z, |w z| ≤ 1 := fun z ↦ by
    rw [abs_of_pos (polyWeight_pos z₀ d z)]; exact polyWeight_le_one z₀ d z
  have hw1_unif : ∀ z, |w' z| ≤ 1 / d := fun z ↦
    (hb1 z).trans (div_le_div_of_nonneg_right (polyWeight_le_one z₀ d z) hd.le)
  have hw2_unif : ∀ z, |w'' z| ≤ 6 / d ^ 2 := fun z ↦ by
    have h2 : 6 * w z / d ^ 2 ≤ 6 / d ^ 2 := by
      rw [div_le_div_iff_of_pos_right (sq_pos_of_pos hd)]; linarith [polyWeight_le_one z₀ d z]
    exact (hb2 z).trans h2
  have hmul := hasDerivAt_mul_c21 (M₀ := 1) (M₁ := 1 / d) (M₂ := 6 / d ^ 2)
    (L₂ := 24 / d ^ 3) (N₀ := 1) (N₁ := 1 / d) (N₂ := 6 / d ^ 2) (K₂ := 24 / d ^ 3)
    zero_le_one (by positivity) (by positivity) zero_le_one (by positivity) (by positivity)
    hd1 hd2 hd1 hd2 hw_le1 hw1_unif hw2_unif hlip hw_le1 hw1_unif hw2_unif hlip
  have hsq_eq : (fun x ↦ w x ^ 2) = fun x ↦ w x * w x := funext fun x ↦ sq (w x)
  have hf1_eq : (fun z ↦ w' z * w z + w z * w' z) = f1 :=
    funext fun z ↦ by dsimp only [f1]; ring
  have hf2_eq : (fun z ↦ w'' z * w z + 2 * w' z * w' z + w z * w'' z) = f2 :=
    funext fun z ↦ by dsimp only [f2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z; rw [hsq_eq, ← hf1_eq]; exact hmul.1 z
  · intro z; rw [← hf1_eq, ← hf2_eq]; exact hmul.2.1 z
  · intro z
    have hw_pos : 0 < w z := polyWeight_pos z₀ d z
    dsimp only [f1]; simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hw_pos]
    calc 2 * w z * |w' z| ≤ 2 * w z * (w z / d) :=
          mul_le_mul_of_nonneg_left (hb1 z) (by positivity)
      _ = 2 * w z ^ 2 / d := by ring
  · intro z
    have hw_pos : 0 < w z := polyWeight_pos z₀ d z
    dsimp only [f2]
    calc |2 * w' z ^ 2 + 2 * w z * w'' z|
        ≤ |2 * w' z ^ 2| + |2 * w z * w'' z| := abs_add_le _ _
      _ = 2 * |w' z| ^ 2 + 2 * w z * |w'' z| := by
          simp only [abs_mul, abs_pow, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hw_pos]
      _ ≤ 2 * (w z / d) ^ 2 + 2 * w z * (6 * w z / d ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hb1 z) 2)
            (by norm_num)) (mul_le_mul_of_nonneg_left (hb2 z) (by positivity))
      _ = 14 * w z ^ 2 / d ^ 2 := by ring
  · intro a b
    have h := hmul.2.2 a b
    rw [hf2_eq] at h
    have hc : 24 / d ^ 3 * 1 + 3 * (6 / d ^ 2) * (1 / d) +
        3 * (1 / d) * (6 / d ^ 2) + 1 * (24 / d ^ 3) = 84 / d ^ 3 := by
      field_simp [hd.ne']; ring
    rwa [hc] at h

private theorem polyWeight_bulk_near_bound {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_sm : StrictMono z)
    (hedge : ∀ a : Fin N, |z a| ≤ 5) {δ d : ℝ} (hd : 0 < d) (hNd : 1 ≤ (N : ℝ) * d)
    (hδd : 8 * δ ≤ d)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i x : Fin N} (hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1)
    (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)) :
    let z₀ := semicircleClassicalLocation N i.rev
    let w := polyWeight z₀ d
    let w' := polyWeightDeriv z₀ d
    let L : ℕ := Nat.floor ((N : ℝ) * d)
    let M_near : ℝ := max (1 / bulkMinDensity (κ' / 2) + 1 / 4) (40 / κ')
    |(N : ℝ)⁻¹ * ∑ y ∈ (Finset.univ.erase x).filter
        (fun y : Fin N ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L),
        (w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2| ≤
      3 * (3 + M_near) * w (z x) / d := by
  intro z₀ w w' L M_near
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  have hρ2_pos : 0 < bulkMinDensity (κ' / 2) := bulkMinDensity_pos hκ2_mem
  have hMnear_pos : 0 < M_near := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hκ2N4 : 4 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN32]
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  have hw_eq : ∀ u, w u = (1 + ((u - z₀) / d) ^ 2)⁻¹ := fun _ ↦ rfl
  have hw_pos : ∀ a, 0 < w (z a) := fun a ↦ polyWeight_pos z₀ d (z a)
  have hw_le1 : ∀ a, w (z a) ≤ 1 := fun a ↦ polyWeight_le_one z₀ d (z a)
  have hL_le : (L : ℝ) ≤ (N : ℝ) * d := Nat.floor_le (by linarith only [hNd])
  let S := Finset.univ.erase x
  let isNear : Fin N → Prop := fun y ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L
  set ux := (z x - z₀) / d
  have hpt : ∀ y ∈ S.filter isNear,
      |(w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2| ≤
        (1 / d ^ 2) * (3 + M_near) * w (z x) := by
    intro y hy
    have hyS : y ∈ S := (Finset.mem_filter.mp hy).1
    have hyN : Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L := (Finset.mem_filter.mp hy).2
    rw [polyWeight_second_diff_eq hd.ne' (hz_sm.injective.ne (Finset.ne_of_mem_erase hyS))]
    set uy := (z y - z₀) / d
    have hdist_xy : |z y - z x| ≤ M_near * d := by
      by_cases hd_sm : d ≤ κ' / 4
      · have hy_int : |(y.val : ℝ) - (x.val : ℝ)| ≤ (L : ℝ) := by
          have h1 : |(y.val : ℝ) - (x.val : ℝ)| = idxDist x y := by
            rw [idxDist_def, abs_sub_comm]
          rw [h1, idxDist_eq_natAbs]; exact_mod_cast hyN
        have hL_cap : (L : ℝ) ≤ (κ' / 4) * (N : ℝ) :=
          hL_le.trans (by nlinarith only [hd_sm, hN_pos])
        have hy1 : (κ' / 4) * (N : ℝ) ≤ (y.val : ℝ) + 1 := by
          have := (abs_le.mp hy_int).1; linarith only [hx1, hL_cap, this]
        have hy2 : (y.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) := by
          have := (abs_le.mp hy_int).2; linarith only [hx2, hL_cap, this]
        have hγ := (semicircleClassicalLocation_sub_bounds hκ2_mem hκ2N4
          (by rw [show (κ' / 2) / 2 = κ' / 4 by ring]; exact hy1)
          (by rw [show 1 - (κ' / 2) / 2 = 1 - κ' / 4 by ring]; exact hy2)
          (show ((κ' / 2) / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 by linarith [hx1, hκN32])
          (show (x.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) by linarith [hx2, hκN32])).2
        have hidx : idxDist y x ≤ (N : ℝ) * d := by rw [idxDist_def]; exact hy_int.trans hL_le
        have hγ_le : |semicircleClassicalLocation N y.rev -
            semicircleClassicalLocation N x.rev| ≤ (1 / bulkMinDensity (κ' / 2)) * d := by
          calc _ ≤ idxDist y x / ((N : ℝ) * bulkMinDensity (κ' / 2)) := hγ
            _ ≤ ((N : ℝ) * d) / ((N : ℝ) * bulkMinDensity (κ' / 2)) :=
                div_le_div_of_nonneg_right hidx (by positivity)
            _ = (1 / bulkMinDensity (κ' / 2)) * d := by field_simp [hN_pos.ne', hρ2_pos.ne']
        have htri : |z y - z x| ≤ |z y - semicircleClassicalLocation N y.rev| +
            |semicircleClassicalLocation N y.rev - semicircleClassicalLocation N x.rev| +
            |z x - semicircleClassicalLocation N x.rev| := by
          have heq : z y - z x = (z y - semicircleClassicalLocation N y.rev) +
              (semicircleClassicalLocation N y.rev - semicircleClassicalLocation N x.rev) -
              (z x - semicircleClassicalLocation N x.rev) := by ring
          rw [heq]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have h1 := hrig y hy1 hy2
        have h2 := hrig x (by linarith [hx1]) (by linarith [hx2])
        have hle : (1 / bulkMinDensity (κ' / 2) + 1 / 4) * d ≤ M_near * d :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le
        linarith only [htri, h1, h2, hγ_le, hδd, hle]
      · push Not at hd_sm
        have h10 : |z y - z x| ≤ 10 :=
          (abs_sub (z y) (z x)).trans (by linarith [hedge y, hedge x])
        have h40 : 10 ≤ (40 / κ') * d := by
          have h1 : 40 / κ' * (κ' / 4) = 10 := by field_simp [hκ'_pos.ne']; ring
          nlinarith [mul_le_mul_of_nonneg_left hd_sm.le (show (0 : ℝ) ≤ 40 / κ' by positivity)]
        exact h10.trans (h40.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le))
    have hu_diff : |uy - ux| ≤ M_near := by
      dsimp only [ux, uy]
      rw [← sub_div, show z y - z₀ - (z x - z₀) = z y - z x by ring,
        abs_div, abs_of_pos hd, div_le_iff₀ hd]
      exact hdist_xy
    have hden_pos : 0 < 1 + ux ^ 2 := by positivity
    have h3ux : |3 * ux ^ 2 - 1| * w (z x) ≤ 3 := by
      rw [hw_eq, mul_inv_le_iff₀ hden_pos]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg ux], by nlinarith [sq_nonneg ux]⟩
    have h2ux : 2 * |ux| * w (z x) ≤ 1 := by
      rw [hw_eq, mul_inv_le_iff₀ hden_pos, one_mul]
      have hsq : ux ^ 2 = |ux| ^ 2 := (sq_abs ux).symm
      nlinarith [sq_nonneg (|ux| - 1)]
    have hpoly : |2 * ux * uy + ux ^ 2 - 1| * w (z x) ≤ 3 + M_near := by
      have heq : 2 * ux * uy + ux ^ 2 - 1 = (3 * ux ^ 2 - 1) + 2 * ux * (uy - ux) := by ring
      rw [heq]
      calc |(3 * ux ^ 2 - 1) + 2 * ux * (uy - ux)| * w (z x)
          ≤ (|3 * ux ^ 2 - 1| + |2 * ux * (uy - ux)|) * w (z x) :=
            mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw_pos x).le
        _ = |3 * ux ^ 2 - 1| * w (z x) + (2 * |ux| * w (z x)) * |uy - ux| := by
            simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num]; ring
        _ ≤ 3 + 1 * M_near :=
            add_le_add h3ux (mul_le_mul h2ux hu_diff (abs_nonneg _) zero_le_one)
        _ = 3 + M_near := by ring
    simp only [abs_mul, abs_of_pos (by positivity : 0 < 1 / d ^ 2),
      abs_of_pos (pow_pos (polyWeight_pos z₀ d (z x)) 2),
      abs_of_pos (polyWeight_pos z₀ d (z y))]
    have hstep1 : 1 / d ^ 2 * (|2 * ux * uy + ux ^ 2 - 1| * w (z x)) * w (z x) ≤
        1 / d ^ 2 * (3 + M_near) * w (z x) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity)) (hw_pos x).le
    have hnn : 0 ≤ 1 / d ^ 2 * (3 + M_near) * w (z x) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hw_pos x).le
    calc 1 / d ^ 2 * |2 * ux * uy + ux ^ 2 - 1| * w (z x) ^ 2 * w (z y)
        = (1 / d ^ 2 * (|2 * ux * uy + ux ^ 2 - 1| * w (z x)) * w (z x)) * w (z y) := by ring
      _ ≤ (1 / d ^ 2 * (3 + M_near) * w (z x)) * 1 :=
          mul_le_mul hstep1 (hw_le1 y) (hw_pos y).le hnn
      _ = 1 / d ^ 2 * (3 + M_near) * w (z x) := mul_one _
  have hcard : ((S.filter isNear).card : ℝ) ≤ 3 * (N : ℝ) * d := by
    have hc1 : (S.filter isNear).card ≤ (Finset.univ.filter isNear).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    have hc3 : ((S.filter isNear).card : ℝ) ≤ 2 * (L : ℝ) + 1 := by
      exact_mod_cast hc1.trans (card_filter_natAbs_le x L)
    linarith only [hc3, hL_le, hNd]
  have hnn_term : 0 ≤ (1 / d ^ 2) * (3 + M_near) * w (z x) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (hw_pos x).le
  rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
  calc (N : ℝ)⁻¹ * |∑ y ∈ S.filter isNear,
          (w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2|
      ≤ (N : ℝ)⁻¹ * ∑ y ∈ S.filter isNear,
          |(w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ _y ∈ S.filter isNear, ((1 / d ^ 2) * (3 + M_near) * w (z x)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = (N : ℝ)⁻¹ * ((S.filter isNear).card : ℝ) *
          ((1 / d ^ 2) * (3 + M_near) * w (z x)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (N : ℝ)⁻¹ * (3 * (N : ℝ) * d) * ((1 / d ^ 2) * (3 + M_near) * w (z x)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcard (by positivity)) hnn_term
    _ = 3 * (3 + M_near) * w (z x) / d := by field_simp [hN_pos.ne', hd.ne']

private theorem polyWeight_bulk_far_bound {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_sm : StrictMono z)
    {δ d C_pv : ℝ} (hδκ : δ ≤ κ' / 32) (hd : 0 < d) (hd1 : d ≤ 1)
    (hNd : 1 ≤ (N : ℝ) * d) (hδd : 8 * δ ≤ d)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i x : Fin N} (hx1 : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1)
    (hx2 : (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ))
    (hsum_w : ∑ y : Fin N, polyWeight (semicircleClassicalLocation N i.rev) d (z y) ≤
      (7 + 256 / κ' ^ 2) * (N : ℝ) * d)
    (hpv_x : |(N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter
        (fun y : Fin N ↦ Nat.floor ((N : ℝ) * d) < Int.natAbs ((y.val : ℤ) - (x.val : ℤ))),
        (z x - z y)⁻¹| ≤ C_pv) :
    let z₀ := semicircleClassicalLocation N i.rev
    let w := polyWeight z₀ d
    let w' := polyWeightDeriv z₀ d
    let L : ℕ := Nat.floor ((N : ℝ) * d)
    let C_sum : ℝ := 7 + 256 / κ' ^ 2
    |(N : ℝ)⁻¹ * ∑ y ∈ (Finset.univ.erase x).filter
        (fun y : Fin N ↦ ¬ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L),
        (w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2| ≤
      (C_pv + 5 * (4 + 64 / κ' ^ 2) + (128 / κ' ^ 2) * C_sum) * w (z x) / d := by
  intro z₀ w w' L C_sum
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  have hκ2N16 : 16 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN32]
  have hκ2N4 : 4 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN32]
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  have hz_mono : Monotone z := hz_sm.monotone
  obtain ⟨_, _, hb1, _, _⟩ := polyWeight_c21 (z₀ := z₀) hd
  have hw_eq : ∀ u, w u = (1 + ((u - z₀) / d) ^ 2)⁻¹ := fun _ ↦ rfl
  have hw_pos : ∀ a, 0 < w (z a) := fun a ↦ polyWeight_pos z₀ d (z a)
  have hrig2 : ∀ a : Fin N, ((κ' / 2) / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith) (by linarith)
  have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast hNd)
  have hL_rpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hL_ge_half : (N : ℝ) * d / 2 ≤ (L : ℝ) := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL_pos
    linarith only [Nat.lt_floor_add_one ((N : ℝ) * d), h1]
  let Sfar := (Finset.univ.erase x).filter
    (fun y : Fin N ↦ ¬ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L)
  have hSfar_eq : Sfar = Finset.univ.filter
      (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ))) := by
    ext y; simp only [Sfar, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      true_and, not_le]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; simp at h, h⟩⟩
  have hfar_rate : ∑ y ∈ Sfar, dysonRate z x y ≤ (4 + 64 / κ' ^ 2) / d := by
    rw [hSfar_eq]
    have hr := sum_dysonRate_far_le_of_rigidity hκ2_mem hκ2N16 hz_mono
      (by linarith : δ ≤ (κ' / 2) / 8) hrig2 hx1 hx2 hL_pos
      (by nlinarith [hL_ge_half, hδd, hN_pos] : 2 * (N : ℝ) * δ ≤ (L : ℝ))
    have h1 : 2 * (N : ℝ) / (L : ℝ) ≤ 4 / d := by
      rw [div_le_div_iff₀ hL_rpos hd]; linarith only [hL_ge_half]
    have h2 : 16 / (κ' / 2) ^ 2 ≤ (64 / κ' ^ 2) / d := by
      have heq : 16 / (κ' / 2) ^ 2 = 64 / κ' ^ 2 := by field_simp [hκ'_pos.ne']; ring
      rw [heq, le_div_iff₀ hd]; nlinarith [show (0 : ℝ) ≤ 64 / κ' ^ 2 by positivity]
    linarith only [hr, h1, h2, add_div (4 : ℝ) (64 / κ' ^ 2) d]
  have hfar_drift : |w' (z x) * ((N : ℝ)⁻¹ * ∑ y ∈ Sfar, (z x - z y)⁻¹)| ≤
      C_pv * w (z x) / d := by
    rw [hSfar_eq, abs_mul]
    calc |w' (z x)| * |(N : ℝ)⁻¹ * ∑ y ∈ _, (z x - z y)⁻¹|
        ≤ (w (z x) / d) * C_pv :=
          mul_le_mul (hb1 (z x)) hpv_x (abs_nonneg _) (div_nonneg (hw_pos x).le hd.le)
      _ = C_pv * w (z x) / d := by ring
  have hfar_wy : ∑ y ∈ Sfar, dysonRate z x y * w (z y) ≤
      (4 * (4 + 64 / κ' ^ 2) + (128 / κ' ^ 2) * C_sum) * w (z x) / d := by
    let isSmall : Fin N → Prop := fun y ↦ |z y - z₀| ≤ |z x - z₀| / 2
    have hsp := (Finset.sum_filter_add_sum_filter_not Sfar isSmall
      (fun y ↦ dysonRate z x y * w (z y))).symm
    have hsm : ∑ y ∈ Sfar.filter isSmall, dysonRate z x y * w (z y) ≤
        (128 / κ' ^ 2) * C_sum * w (z x) / d := by
      have hpt : ∀ y ∈ Sfar.filter isSmall,
          dysonRate z x y ≤ (128 / κ' ^ 2) / ((N : ℝ) * d ^ 2) * w (z x) := by
        intro y hy
        have hySfar := (Finset.mem_filter.mp hy).1
        have hySm : |z y - z₀| ≤ |z x - z₀| / 2 := (Finset.mem_filter.mp hy).2
        rw [hSfar_eq, Finset.mem_filter] at hySfar
        have hgt : L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) := hySfar.2
        have hxy : x ≠ y := fun h ↦ by subst h; simp at hgt
        have hgap_z0 : |z x - z₀| / 2 ≤ |z x - z y| := by
          have heq : z x - z₀ = (z x - z y) + (z y - z₀) := by ring
          linarith only [heq ▸ abs_add_le (z x - z y) (z y - z₀), hySm]
        have hgap_d : (κ' / 8) * d ≤ |z x - z y| := by
          by_cases hyb : (κ' / 4) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧
              (y.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ)
          · have hdist_gt : (L : ℝ) < idxDist x y := by
              rw [idxDist_eq_natAbs]; exact_mod_cast hgt
            have hsep : 2 * (N : ℝ) * δ ≤ idxDist x y := by
              have h1 : 8 * (N : ℝ) * δ ≤ (N : ℝ) * d := by nlinarith
              linarith only [h1, hL_ge_half, hdist_gt]
            have hbg := abs_sub_ge_idxDist_div_N hκ2_mem hκ2N4 hrig2
              (by linarith [hx1, hκN32]) (by linarith [hx2, hκN32])
              (by rw [show (κ' / 2) / 2 = κ' / 4 by ring]; exact hyb.1)
              (by rw [show 1 - (κ' / 2) / 2 = 1 - κ' / 4 by ring]; exact hyb.2) hsep
            have h1 : d / 2 ≤ idxDist x y / (N : ℝ) := by
              rw [le_div_iff₀ hN_pos]; linarith only [hL_ge_half, hdist_gt]
            have h2 : (κ' / 8) * d ≤ d / 2 := by nlinarith [hκ'.2]
            linarith only [hbg, h1, h2]
          · have hedge_xy := abs_sub_ge_of_bulk_edge hκ2_mem hκ2N16 hz_mono
              (by linarith : δ ≤ (κ' / 2) / 8) hrig2 (y := y) hx1 hx2
              (fun h ↦ hyb ⟨by rw [show κ' / 4 = (κ' / 2) / 2 by ring]; exact h.1,
                by rw [show 1 - κ' / 4 = 1 - (κ' / 2) / 2 by ring]; exact h.2⟩)
            have h1 : (κ' / 8) * d ≤ (κ' / 2) / 4 := by nlinarith [hκ'_pos]
            linarith only [hedge_xy, h1]
        have hsq1 : (|z x - z₀| / 2) ^ 2 ≤ (z x - z y) ^ 2 := by
          rw [← sq_abs (z x - z y)]; exact pow_le_pow_left₀ (by positivity) hgap_z0 2
        have hsq2 : ((κ' / 8) * d) ^ 2 ≤ (z x - z y) ^ 2 := by
          rw [← sq_abs (z x - z y)]; exact pow_le_pow_left₀ (by positivity) hgap_d 2
        have hcomb_sq : (κ' ^ 2 / 128) * d ^ 2 * (1 + ((z x - z₀) / d) ^ 2) ≤
            (z x - z y) ^ 2 := by
          have hterm : (κ' ^ 2 / 128) * (z x - z₀) ^ 2 ≤ (1 / 8) * (z x - z₀) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith [hκ'.1, hκ'.2]) (sq_nonneg _)
          have hrew : (κ' ^ 2 / 128) * d ^ 2 * (1 + ((z x - z₀) / d) ^ 2) =
              (κ' ^ 2 / 128) * d ^ 2 + (κ' ^ 2 / 128) * (z x - z₀) ^ 2 := by
            field_simp [hd.ne']
          have hsq2' : (κ' ^ 2 / 64) * d ^ 2 ≤ (z x - z y) ^ 2 := by
            linarith only [hsq2, show ((κ' / 8) * d) ^ 2 = (κ' ^ 2 / 64) * d ^ 2 by ring]
          rw [hrew]; rw [div_pow, sq_abs] at hsq1; linarith only [hsq1, hsq2', hterm]
        rw [dysonRate_of_ne z hxy, hw_eq]
        have hpos_l : 0 < (N : ℝ) * ((κ' ^ 2 / 128) * d ^ 2 * (1 + ((z x - z₀) / d) ^ 2)) := by
          positivity
        calc ((N : ℝ) * (z x - z y) ^ 2)⁻¹
            ≤ ((N : ℝ) * ((κ' ^ 2 / 128) * d ^ 2 * (1 + ((z x - z₀) / d) ^ 2)))⁻¹ :=
              inv_anti₀ hpos_l (mul_le_mul_of_nonneg_left hcomb_sq hN_pos.le)
          _ = (128 / κ' ^ 2) / ((N : ℝ) * d ^ 2) * (1 + ((z x - z₀) / d) ^ 2)⁻¹ := by
              field_simp [hN_pos.ne', hκ'_pos.ne', hd.ne',
                (show 0 < 1 + ((z x - z₀) / d) ^ 2 by positivity).ne']
      calc ∑ y ∈ Sfar.filter isSmall, dysonRate z x y * w (z y)
          ≤ ∑ y ∈ Sfar.filter isSmall,
              ((128 / κ' ^ 2) / ((N : ℝ) * d ^ 2) * w (z x)) * w (z y) :=
            Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right (hpt y hy) (hw_pos y).le
        _ = ((128 / κ' ^ 2) / ((N : ℝ) * d ^ 2) * w (z x)) *
              ∑ y ∈ Sfar.filter isSmall, w (z y) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((128 / κ' ^ 2) / ((N : ℝ) * d ^ 2) * w (z x)) * (C_sum * (N : ℝ) * d) :=
            mul_le_mul_of_nonneg_left
              ((Finset.sum_le_univ_sum_of_nonneg fun y ↦ (hw_pos y).le).trans hsum_w)
              (mul_nonneg (by positivity) (hw_pos x).le)
        _ = (128 / κ' ^ 2) * C_sum * w (z x) / d := by field_simp [hN_pos.ne', hd.ne']
    have hlg : ∑ y ∈ Sfar.filter (fun y ↦ ¬ isSmall y), dysonRate z x y * w (z y) ≤
        4 * (4 + 64 / κ' ^ 2) * w (z x) / d := by
      have hpt : ∀ y ∈ Sfar.filter (fun y ↦ ¬ isSmall y), w (z y) ≤ 4 * w (z x) := by
        intro y hy
        have hgt : |z x - z₀| / 2 < |z y - z₀| := not_le.mp (Finset.mem_filter.mp hy).2
        have hsq : ((z x - z₀) / d) ^ 2 ≤ 4 * ((z y - z₀) / d) ^ 2 := by
          have h1 : (|z x - z₀| / 2) ^ 2 ≤ |z y - z₀| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hgt.le 2
          rw [div_pow, sq_abs, sq_abs] at h1
          rw [div_pow, div_pow, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos hd).le
        rw [hw_eq, hw_eq, show 4 * (1 + ((z x - z₀) / d) ^ 2)⁻¹ =
            4 / (1 + ((z x - z₀) / d) ^ 2) by ring, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hsq]
      calc ∑ y ∈ Sfar.filter (fun y ↦ ¬ isSmall y), dysonRate z x y * w (z y)
          ≤ ∑ y ∈ Sfar.filter (fun y ↦ ¬ isSmall y), dysonRate z x y * (4 * w (z x)) :=
            Finset.sum_le_sum fun y hy ↦
              mul_le_mul_of_nonneg_left (hpt y hy) (dysonRate_nonneg z x y)
        _ = (∑ y ∈ Sfar.filter (fun y ↦ ¬ isSmall y), dysonRate z x y) * (4 * w (z x)) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((4 + 64 / κ' ^ 2) / d) * (4 * w (z x)) :=
            mul_le_mul_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun y _ _ ↦ dysonRate_nonneg z x y)).trans hfar_rate)
              (mul_nonneg (by norm_num) (hw_pos x).le)
        _ = 4 * (4 + 64 / κ' ^ 2) * w (z x) / d := by ring
    rw [hsp]
    have hsplit : (4 * (4 + 64 / κ' ^ 2) + 128 / κ' ^ 2 * C_sum) * w (z x) / d =
        4 * (4 + 64 / κ' ^ 2) * w (z x) / d + 128 / κ' ^ 2 * C_sum * w (z x) / d := by ring
    linarith only [hsm, hlg, hsplit]
  have hrew : (N : ℝ)⁻¹ * ∑ y ∈ Sfar,
        (w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2 =
      (∑ y ∈ Sfar, dysonRate z x y * w (z y)) - (∑ y ∈ Sfar, dysonRate z x y) * w (z x) +
        w' (z x) * ((N : ℝ)⁻¹ * ∑ y ∈ Sfar, (z x - z y)⁻¹) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hne : x ≠ y := (Finset.ne_of_mem_erase (Finset.mem_filter.mp hy).1).symm
    have hzne : z y ≠ z x := hz_sm.injective.ne hne.symm
    rw [dysonRate_of_ne z hne]
    field_simp [hN_pos.ne', sub_ne_zero.mpr hzne, sub_ne_zero.mpr hzne.symm]; ring
  rw [hrew]
  have h1 : |∑ y ∈ Sfar, dysonRate z x y * w (z y)| =
      ∑ y ∈ Sfar, dysonRate z x y * w (z y) :=
    abs_of_nonneg (Finset.sum_nonneg fun y _ ↦ mul_nonneg (dysonRate_nonneg z x y) (hw_pos y).le)
  have h2 : |(∑ y ∈ Sfar, dysonRate z x y) * w (z x)| ≤ (4 + 64 / κ' ^ 2) * w (z x) / d := by
    rw [abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun y _ ↦ dysonRate_nonneg z x y)
      (hw_pos x).le)]
    calc _ ≤ ((4 + 64 / κ' ^ 2) / d) * w (z x) :=
          mul_le_mul_of_nonneg_right hfar_rate (hw_pos x).le
      _ = (4 + 64 / κ' ^ 2) * w (z x) / d := by ring
  calc |(∑ y ∈ Sfar, dysonRate z x y * w (z y)) - (∑ y ∈ Sfar, dysonRate z x y) * w (z x) +
        w' (z x) * ((N : ℝ)⁻¹ * ∑ y ∈ Sfar, (z x - z y)⁻¹)|
      ≤ |(∑ y ∈ Sfar, dysonRate z x y * w (z y)) -
            (∑ y ∈ Sfar, dysonRate z x y) * w (z x)| +
        |w' (z x) * ((N : ℝ)⁻¹ * ∑ y ∈ Sfar, (z x - z y)⁻¹)| := abs_add_le _ _
    _ ≤ |∑ y ∈ Sfar, dysonRate z x y * w (z y)| +
          |(∑ y ∈ Sfar, dysonRate z x y) * w (z x)| +
        |w' (z x) * ((N : ℝ)⁻¹ * ∑ y ∈ Sfar, (z x - z y)⁻¹)| :=
        add_le_add (abs_sub _ _) le_rfl
    _ ≤ (C_pv + 5 * (4 + 64 / κ' ^ 2) + (128 / κ' ^ 2) * C_sum) * w (z x) / d := by
        rw [h1]
        have hsp : (C_pv + 5 * (4 + 64 / κ' ^ 2) + (128 / κ' ^ 2) * C_sum) * w (z x) / d =
            C_pv * w (z x) / d + (4 + 64 / κ' ^ 2) * w (z x) / d +
            (4 * (4 + 64 / κ' ^ 2) + (128 / κ' ^ 2) * C_sum) * w (z x) / d := by ring
        linarith only [hfar_wy, h2, hfar_drift, hsp]

private theorem polyWeight_edge_bound {κ' : ℝ} (hκ'_pos : 0 < κ')
    {N : ℕ} (hN_pos : (0 : ℝ) < N) {z : Fin N → ℝ} (hz_sm : StrictMono z)
    {d z₀ : ℝ} (hd : 0 < d) {x : Fin N} (hxz0 : κ' / 8 ≤ |z x - z₀|)
    (hsum_w : ∑ y : Fin N, polyWeight z₀ d (z y) ≤ (7 + 256 / κ' ^ 2) * (N : ℝ) * d) :
    let w := polyWeight z₀ d
    let w' := polyWeightDeriv z₀ d
    |(N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x,
        (w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2| ≤
      (8 / κ' + (7 + 256 / κ' ^ 2)) * w (z x) / d := by
  intro w w'
  set C_sum : ℝ := 7 + 256 / κ' ^ 2
  have hw_eq : ∀ u, w u = (1 + ((u - z₀) / d) ^ 2)⁻¹ := fun _ ↦ rfl
  have hw_pos : ∀ a, 0 < w (z a) := fun a ↦ polyWeight_pos z₀ d (z a)
  set ux := (z x - z₀) / d
  have hux_ge : κ' / (8 * d) ≤ |ux| := by
    dsimp only [ux]; rw [abs_div, abs_of_pos hd, div_le_div_iff₀ (by positivity) hd]
    nlinarith only [hxz0, hd]
  have hux_pos : 0 < |ux| := lt_of_lt_of_le (by positivity) hux_ge
  have hux_w : |ux| * w (z x) ≤ 8 * d / κ' := by
    rw [hw_eq, mul_inv_le_iff₀ (by positivity : 0 < 1 + ux ^ 2)]
    have hsq : ux ^ 2 = |ux| ^ 2 := (sq_abs ux).symm
    have h2 : 1 ≤ (8 * d / κ') * |ux| := by
      have := mul_le_mul_of_nonneg_left hux_ge (show (0 : ℝ) ≤ 8 * d / κ' by positivity)
      rwa [show 8 * d / κ' * (κ' / (8 * d)) = 1 by field_simp [hκ'_pos.ne', hd.ne']] at this
    rw [hsq]; nlinarith [hux_pos, show (0 : ℝ) ≤ 8 * d / κ' by positivity]
  have hpt : ∀ y ∈ Finset.univ.erase x,
      |(w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2| ≤
        (1 / d ^ 2) * ((8 * d / κ') * w (z x) + w (z x) * w (z y)) := by
    intro y hy
    rw [polyWeight_second_diff_eq hd.ne' (hz_sm.injective.ne (Finset.ne_of_mem_erase hy))]
    set uy := (z y - z₀) / d
    have h2uy : 2 * |uy| * w (z y) ≤ 1 := by
      rw [hw_eq, mul_inv_le_iff₀ (by positivity : 0 < 1 + uy ^ 2), one_mul]
      have hsq : uy ^ 2 = |uy| ^ 2 := (sq_abs uy).symm
      nlinarith [sq_nonneg (|uy| - 1)]
    have hu1 : |ux ^ 2 - 1| * w (z x) ≤ 1 := by
      rw [hw_eq, mul_inv_le_iff₀ (by positivity : 0 < 1 + ux ^ 2), one_mul]
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg ux], by nlinarith [sq_nonneg ux]⟩
    simp only [abs_mul, abs_of_pos (by positivity : 0 < 1 / d ^ 2),
      abs_of_pos (pow_pos (polyWeight_pos z₀ d (z x)) 2),
      abs_of_pos (polyWeight_pos z₀ d (z y))]
    have htri : |2 * ux * uy + ux ^ 2 - 1| ≤ 2 * |ux| * |uy| + |ux ^ 2 - 1| := by
      have heq : 2 * ux * uy + ux ^ 2 - 1 = 2 * ux * uy + (ux ^ 2 - 1) := by ring
      rw [heq]; refine (abs_add_le _ _).trans ?_
      simp only [abs_mul, show |(2 : ℝ)| = 2 by norm_num, le_refl]
    have hnn_xy : 0 ≤ w (z x) * w (z y) := mul_nonneg (hw_pos x).le (hw_pos y).le
    calc 1 / d ^ 2 * |2 * ux * uy + ux ^ 2 - 1| * w (z x) ^ 2 * w (z y)
        ≤ 1 / d ^ 2 * (2 * |ux| * |uy| + |ux ^ 2 - 1|) * w (z x) ^ 2 * w (z y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htri (by positivity))
            (pow_pos (hw_pos x) 2).le) (hw_pos y).le
      _ = 1 / d ^ 2 * ((|ux| * w (z x)) * (2 * |uy| * w (z y)) * w (z x) +
            (|ux ^ 2 - 1| * w (z x)) * (w (z x) * w (z y))) := by ring
      _ ≤ 1 / d ^ 2 * ((8 * d / κ') * 1 * w (z x) + 1 * (w (z x) * w (z y))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_right hu1 hnn_xy))
            (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hux_w h2uy (mul_nonneg (by positivity) (hw_pos y).le) (by positivity))
            (hw_pos x).le
      _ = 1 / d ^ 2 * ((8 * d / κ') * w (z x) + w (z x) * w (z y)) := by ring
  rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
  calc (N : ℝ)⁻¹ * |∑ y ∈ Finset.univ.erase x,
          (w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2|
      ≤ (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x,
          |(w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x,
          (1 / d ^ 2) * ((8 * d / κ') * w (z x) + w (z x) * w (z y)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ y : Fin N,
          (1 / d ^ 2) * ((8 * d / κ') * w (z x) + w (z x) * w (z y)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun y ↦
          mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (hw_pos x).le)
            (mul_nonneg (hw_pos x).le (hw_pos y).le))) (by positivity)
    _ = (8 / κ') * w (z x) / d + (1 / ((N : ℝ) * d ^ 2)) * w (z x) * ∑ y : Fin N, w (z y) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp [hN_pos.ne', hd.ne', hκ'_pos.ne']
    _ ≤ (8 / κ') * w (z x) / d + (1 / ((N : ℝ) * d ^ 2)) * w (z x) * (C_sum * (N : ℝ) * d) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_w
          (mul_nonneg (by positivity) (hw_pos x).le))
    _ = (8 / κ' + C_sum) * w (z x) / d := by field_simp [hN_pos.ne', hd.ne', hκ'_pos.ne']

/-- Universal bulk-and-edge bound on the combined generator, singular Dyson drift, OU drift, and
Itô Laplacian acting on `polyWeight (γ_i) d` (zero `log N` factor). -/
theorem polyWeight_operator_drift_ito_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_w > (0 : ℝ), ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (z : Fin N → ℝ), StrictMono z → (∀ a : Fin N, |z a| ≤ 5) →
      ∀ (δ d : ℝ), 0 ≤ δ → δ ≤ κ' / 32 → 0 < d → d ≤ 1 →
      1 ≤ (N : ℝ) * d → 8 * δ ≤ d →
      (∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
        (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |z a - semicircleClassicalLocation N a.rev| ≤ δ) →
      ∀ (i : Fin N), κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 →
        (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
      ∀ (x : Fin N),
        let z₀ := semicircleClassicalLocation N i.rev
        let w := polyWeight z₀ d
        let w' := polyWeightDeriv z₀ d
        let w'' := polyWeightDeriv2 z₀ d
        |(dysonGenerator (dysonRate z) *ᵥ (fun a ↦ w (z a))) x +
          (-(1 / 2 : ℝ) * z x +
            (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * w' (z x) +
          (1 / (2 * (N : ℝ))) * w'' (z x)| ≤ C_w * w (z x) / d := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  obtain ⟨C_pv, hCpv_pos, N_pv, hNpv, hpv⟩ := abs_principal_value_sum_le_of_rigidity hκ2_mem
  set M_near : ℝ := max (1 / bulkMinDensity (κ' / 2) + 1 / 4) (40 / κ')
  set C_sum : ℝ := 7 + 256 / κ' ^ 2
  set C_edge : ℝ := 8 / κ' + C_sum
  set C_bulk : ℝ := 3 * (3 + M_near) + C_pv + 5 * (4 + 64 / κ' ^ 2) + (128 / κ' ^ 2) * C_sum
  set C_w : ℝ := 6 + max C_edge C_bulk
  have hCw_pos : 0 < C_w := by
    have h1 : 0 < C_edge := by dsimp only [C_edge, C_sum]; positivity
    dsimp only [C_w]; linarith [le_max_left C_edge C_bulk]
  refine ⟨C_w, hCw_pos, max N_pv (Nat.ceil (32 / κ') + 1),
    le_trans hNpv (le_max_left _ _), fun N hN z hz_sm hedge δ d hδ0 hδκ hd hd1 hNd hδd hrig
      i hi1 hi2 x ↦ ?_⟩
  dsimp only
  have hN_pv : N_pv ≤ N := le_trans (le_max_left _ _) hN
  have hκN32 : 32 ≤ κ' * (N : ℝ) := by
    have h1 : (Nat.ceil (32 / κ') : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le (le_trans (le_max_right _ _) hN)
    linarith only [(div_le_iff₀ hκ'_pos).mp (le_trans (Nat.le_ceil _) h1)]
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  set z₀ : ℝ := semicircleClassicalLocation N i.rev; set w := polyWeight z₀ d
  set w' := polyWeightDeriv z₀ d; set w'' := polyWeightDeriv2 z₀ d
  obtain ⟨_, _, hb1, hb2, _⟩ := polyWeight_c21 (z₀ := z₀) hd
  have hw_pos : ∀ a, 0 < w (z a) := fun a ↦ polyWeight_pos z₀ d (z a)
  have hrig2 : ∀ a : Fin N, ((κ' / 2) / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith) (by linarith)
  have hsum_w : ∑ y : Fin N, w (z y) ≤ C_sum * (N : ℝ) * d := by
    have hs := polyWeight_sum_le_of_rigidity hκ2_mem (by linarith : 16 ≤ (κ' / 2) * N)
      hz_sm.monotone (by linarith : δ ≤ (κ' / 2) / 8) hd hNd (by linarith : 2 * δ ≤ d) hrig2
      (by linarith : (κ' / 2) * N ≤ (i.val : ℝ) + 1)
      (by linarith : (i.val : ℝ) + 1 ≤ (1 - κ' / 2) * N)
    have hcoeff : 64 * (N : ℝ) * d ^ 2 / (κ' / 2) ^ 2 ≤ (256 / κ' ^ 2) * (N : ℝ) * d := by
      have heq : 64 * (N : ℝ) * d ^ 2 / (κ' / 2) ^ 2 = (256 / κ' ^ 2) * (N : ℝ) * d ^ 2 := by
        field_simp [hκ'_pos.ne']; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    dsimp only [w, z₀, C_sum] at hs ⊢; linarith only [hs, hcoeff]
  have hou_ito : |-(1 / 2 : ℝ) * z x * w' (z x) + (1 / (2 * (N : ℝ))) * w'' (z x)| ≤
      6 * w (z x) / d := by
    have h1 : |-(1 / 2 : ℝ) * z x * w' (z x)| ≤ 3 * w (z x) / d := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |z x| * |w' (z x)|
          ≤ (1 / 2 : ℝ) * 5 * (w (z x) / d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hedge x) (by norm_num)) (hb1 (z x))
              (abs_nonneg _) (by norm_num)
        _ ≤ 3 * w (z x) / d := by
            have hnn : 0 ≤ w (z x) / d := div_nonneg (hw_pos x).le hd.le
            linarith only [hnn, show (1 / 2 : ℝ) * 5 * (w (z x) / d) =
              (5 / 2 : ℝ) * (w (z x) / d) by ring,
              show 3 * w (z x) / d = 3 * (w (z x) / d) by ring]
    have h2 : |(1 / (2 * (N : ℝ))) * w'' (z x)| ≤ 3 * w (z x) / d := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (N : ℝ)))]
      calc 1 / (2 * (N : ℝ)) * |w'' (z x)|
          ≤ 1 / (2 * (N : ℝ)) * (6 * w (z x) / d ^ 2) :=
            mul_le_mul_of_nonneg_left (hb2 (z x)) (by positivity)
        _ = (3 * w (z x) / d) / ((N : ℝ) * d) := by field_simp [hN_pos.ne', hd.ne']; ring
        _ ≤ 3 * w (z x) / d := div_le_self (div_nonneg (mul_nonneg (by norm_num) (hw_pos x).le)
            hd.le) hNd
    calc |-(1 / 2 : ℝ) * z x * w' (z x) + (1 / (2 * (N : ℝ))) * w'' (z x)|
        ≤ |-(1 / 2 : ℝ) * z x * w' (z x)| +
            |(1 / (2 * (N : ℝ))) * w'' (z x)| := abs_add_le _ _
      _ ≤ 3 * w (z x) / d + 3 * w (z x) / d := add_le_add h1 h2
      _ = 6 * w (z x) / d := by ring
  have hcomb_eq : (dysonGenerator (dysonRate z) *ᵥ (fun a ↦ w (z a))) x +
      ((N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * w' (z x) =
      (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x,
        (w (z y) - w (z x) - w' (z x) * (z y - z x)) / (z y - z x) ^ 2 := by
    rw [dysonGenerator_mulVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      sub_self, mul_zero, zero_add, mul_comm _ (w' (z x)), ← mul_assoc, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hzne : z y ≠ z x := hz_sm.injective.ne hne.symm
    rw [dysonRate_of_ne z hne]
    field_simp [hN_pos.ne', sub_ne_zero.mpr hzne, sub_ne_zero.mpr hzne.symm]; ring
  have hmain : |(dysonGenerator (dysonRate z) *ᵥ (fun a ↦ w (z a))) x +
      ((N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * w' (z x)| ≤
      max C_edge C_bulk * w (z x) / d := by
    rw [hcomb_eq]
    by_cases hxbulk : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 ∧
        (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
    · let L : ℕ := Nat.floor ((N : ℝ) * d)
      have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast hNd)
      have hLδ : (N : ℝ) * δ ≤ (L : ℝ) / 4 := by
        have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL_pos
        nlinarith [Nat.lt_floor_add_one ((N : ℝ) * d), h1, hδd, hN_pos]
      have hpv_x := hpv N hN_pv z hz_sm.monotone δ hδ0 (by linarith : δ ≤ (κ' / 2) / 16)
        hrig2 L hL_pos hLδ x hxbulk.1 hxbulk.2
      have hnear := polyWeight_bulk_near_bound hκ' hκN32 hz_sm hedge hd hNd hδd hrig (i := i)
        hxbulk.1 hxbulk.2
      have hfar := polyWeight_bulk_far_bound hκ' hκN32 hz_sm hδκ hd hd1 hNd hδd hrig
        hxbulk.1 hxbulk.2 hsum_w hpv_x
      let isNear : Fin N → Prop := fun y ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase x) isNear, mul_add]
      calc |(N : ℝ)⁻¹ * ∑ y ∈ (Finset.univ.erase x).filter isNear, _ +
            (N : ℝ)⁻¹ * ∑ y ∈ (Finset.univ.erase x).filter (fun y ↦ ¬ isNear y), _|
          ≤ |(N : ℝ)⁻¹ * ∑ y ∈ (Finset.univ.erase x).filter isNear, _| +
            |(N : ℝ)⁻¹ * ∑ y ∈ (Finset.univ.erase x).filter (fun y ↦ ¬ isNear y), _| :=
            abs_add_le _ _
        _ ≤ C_bulk * w (z x) / d := by
            have hcb : C_bulk * w (z x) / d = 3 * (3 + M_near) * w (z x) / d +
                (C_pv + 5 * (4 + 64 / κ' ^ 2) + (128 / κ' ^ 2) * C_sum) * w (z x) / d := by
              dsimp only [C_bulk]; ring
            linarith only [hnear, hfar, hcb]
        _ ≤ max C_edge C_bulk * w (z x) / d :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw_pos x).le) hd.le
    · have hxz0 := polyWeight_edge_dist_ge hκ' (by linarith : 16 ≤ κ' * N) hz_sm.monotone hδκ
        hrig hi1 hi2 hxbulk
      exact (polyWeight_edge_bound hκ'_pos hN_pos hz_sm hd hxz0 hsum_w).trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw_pos x).le) hd.le)
  have hrew_tot : (dysonGenerator (dysonRate z) *ᵥ (fun a ↦ w (z a))) x +
      (-(1 / 2 : ℝ) * z x +
        (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * w' (z x) +
      (1 / (2 * (N : ℝ))) * w'' (z x) =
      ((dysonGenerator (dysonRate z) *ᵥ (fun a ↦ w (z a))) x +
        ((N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) * w' (z x)) +
      (-(1 / 2 : ℝ) * z x * w' (z x) + (1 / (2 * (N : ℝ))) * w'' (z x)) := by ring
  rw [hrew_tot]
  have hcw_eq : C_w * w (z x) / d = max C_edge C_bulk * w (z x) / d + 6 * w (z x) / d := by
    dsimp only [C_w]; ring
  exact (abs_add_le _ _).trans (by linarith only [hmain, hou_ito, hcw_eq])

private theorem polyWeight_sq_near_pair_le {N : ℕ} (hN_pos : (0 : ℝ) < N)
    {z : Fin N → ℝ} (hz_sm : StrictMono z) {z₀ d : ℝ} (hd : 0 < d)
    {v : Fin N → ℝ} (hv0 : ∀ a, 0 ≤ v a) {x y : Fin N} (hne : x ≠ y)
    (hdist : |z x - z y| ≤ d) :
    let w := polyWeight z₀ d
    let w' := polyWeightDeriv z₀ d
    (N : ℝ)⁻¹ * ((w (z x) * w' (z x) * v x ^ 2 -
      w (z y) * w' (z y) * v y ^ 2) / (z x - z y)) ≤
      (1 / 2 : ℝ) * (dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
        (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) := by
  intro w w'
  obtain ⟨hd1_w, hd2_w, hb1, hb2, _⟩ := polyWeight_c21 (z₀ := z₀) hd
  have hw_pos : ∀ a, 0 < w (z a) := fun a ↦ polyWeight_pos z₀ d (z a)
  have hzne : z x ≠ z y := hz_sm.injective.ne hne
  have hwy_le : w (z y) ≤ 3 * w (z x) := polyWeight_le_three_mul hd hdist
  have hwx_le : w (z x) ≤ 3 * w (z y) := polyWeight_le_three_mul hd (by rwa [abs_sub_comm])
  have havg : ∀ a : Fin N, w (z x) + w (z y) ≤ 4 * w (z a) →
      |(w' (z x) + w' (z y)) / 2| ≤ 2 * w (z a) / d := fun a ha ↦ by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, div_le_iff₀ two_pos]
    have h1 : |w' (z x) + w' (z y)| ≤ w (z x) / d + w (z y) / d :=
      (abs_add_le _ _).trans (add_le_add (hb1 (z x)) (hb1 (z y)))
    have h2 := div_le_div_of_nonneg_right ha hd.le
    rw [add_div] at h2; exact (h1.trans h2).trans_eq (by ring)
  have havg_x := havg x (by linarith only [hwy_le])
  have havg_y := havg y (by linarith only [hwx_le])
  have hmvt_w : |(w (z x) - w (z y)) / (z x - z y)| ≤ 3 * w (z x) / d := by
    let I := Set.Icc (min (z x) (z y)) (max (z x) (z y))
    have hbd : ∀ ξ ∈ I, ‖w' ξ‖ ≤ 3 * w (z x) / d := fun ξ hξ ↦ by
      rw [Real.norm_eq_abs]
      have h3 := abs_le.mp hdist
      have hmin : z x - d ≤ min (z x) (z y) := le_min (by linarith) (by linarith)
      have hmax : max (z x) (z y) ≤ z x + d := max_le (by linarith) (by linarith)
      have hξx : |z x - ξ| ≤ d :=
        abs_le.mpr ⟨by linarith [hξ.2, hmax], by linarith [hξ.1, hmin]⟩
      calc |w' ξ| ≤ w ξ / d := hb1 ξ
        _ ≤ 3 * w (z x) / d := div_le_div_of_nonneg_right (polyWeight_le_three_mul hd hξx) hd.le
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ _ ↦ (hd1_w ξ).hasDerivWithinAt) hbd (convex_Icc _ _)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    simp only [Real.norm_eq_abs] at hm
    rwa [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hzne))]
  have hmvt_w' : ∀ a : Fin N, |z x - z a| ≤ d → |z y - z a| ≤ d →
      |(w' (z x) - w' (z y)) / (2 * (z x - z y))| ≤ 9 * w (z a) / d ^ 2 := by
    intro a hxa hya
    let I := Set.Icc (min (z x) (z y)) (max (z x) (z y))
    have hbd : ∀ ξ ∈ I, ‖polyWeightDeriv2 z₀ d ξ‖ ≤ 18 * w (z a) / d ^ 2 :=
      fun ξ hξ ↦ by
      rw [Real.norm_eq_abs]
      have hx1 := abs_le.mp hxa
      have hy1 := abs_le.mp hya
      have hmin : z a - d ≤ min (z x) (z y) := le_min (by linarith) (by linarith)
      have hmax : max (z x) (z y) ≤ z a + d := max_le (by linarith) (by linarith)
      have hξa : |z a - ξ| ≤ d :=
        abs_le.mpr ⟨by linarith [hξ.2, hmax], by linarith [hξ.1, hmin]⟩
      have hwξ : w ξ ≤ 3 * w (z a) := polyWeight_le_three_mul hd hξa
      calc |polyWeightDeriv2 z₀ d ξ| ≤ 6 * w ξ / d ^ 2 := hb2 ξ
        _ ≤ 6 * (3 * w (z a)) / d ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_pos_of_pos hd).le
        _ = 18 * w (z a) / d ^ 2 := by ring
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ _ ↦ (hd2_w ξ).hasDerivWithinAt) hbd (convex_Icc _ _)
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
    simp only [Real.norm_eq_abs] at hm
    simp only [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    rw [div_le_iff₀ (mul_pos two_pos (abs_pos.mpr (sub_ne_zero.mpr hzne)))]
    calc |w' (z x) - w' (z y)| ≤ 18 * w (z a) / d ^ 2 * |z x - z y| := hm
      _ = 9 * w (z a) / d ^ 2 * (2 * |z x - z y|) := by ring
  have ht1 : (N : ℝ)⁻¹ * (((w' (z x) + w' (z y)) / 2) *
        ((w (z x) * v x - w (z y) * v y) * (v x + v y) / (z x - z y))) ≤
      (1 / 2 : ℝ) * (dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
        (4 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) := by
    set A := (w (z x) * v x - w (z y) * v y) / (z x - z y)
    set B := ((w' (z x) + w' (z y)) / 2) * (v x + v y)
    have hAB : (N : ℝ)⁻¹ * (((w' (z x) + w' (z y)) / 2) *
        ((w (z x) * v x - w (z y) * v y) * (v x + v y) / (z x - z y))) =
        (N : ℝ)⁻¹ * (A * B) := by dsimp only [A, B]; ring
    have hyoung : A * B ≤ (1 / 2 : ℝ) * A ^ 2 + (1 / 2 : ℝ) * B ^ 2 := by
      nlinarith [sq_nonneg (A - B)]
    have hA2 : (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * A ^ 2) =
        (1 / 2 : ℝ) * (dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) := by
      rw [dysonRate_of_ne z hne]; dsimp only [A]
      field_simp [hN_pos.ne', sub_ne_zero.mpr hzne]
    have hB2 : (1 / 2 : ℝ) * B ^ 2 ≤
        (4 / d ^ 2) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) := by
      have hv2 : (v x + v y) ^ 2 ≤ 2 * v x ^ 2 + 2 * v y ^ 2 := by
        nlinarith [sq_nonneg (v x - v y)]
      have hsqx : ((w' (z x) + w' (z y)) / 2) ^ 2 ≤ (2 * w (z x) / d) ^ 2 := by
        rw [← sq_abs ((w' (z x) + w' (z y)) / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) havg_x 2
      have hsqy : ((w' (z x) + w' (z y)) / 2) ^ 2 ≤ (2 * w (z y) / d) ^ 2 := by
        rw [← sq_abs ((w' (z x) + w' (z y)) / 2)]
        exact pow_le_pow_left₀ (abs_nonneg _) havg_y 2
      calc (1 / 2 : ℝ) * B ^ 2
          = (1 / 2 : ℝ) * (((w' (z x) + w' (z y)) / 2) ^ 2 * (v x + v y) ^ 2) := by
            dsimp only [B]; ring
        _ ≤ (1 / 2 : ℝ) * (((w' (z x) + w' (z y)) / 2) ^ 2 * (2 * v x ^ 2 + 2 * v y ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)) (by norm_num)
        _ = ((w' (z x) + w' (z y)) / 2) ^ 2 * v x ^ 2 +
              ((w' (z x) + w' (z y)) / 2) ^ 2 * v y ^ 2 := by ring
        _ ≤ (2 * w (z x) / d) ^ 2 * v x ^ 2 + (2 * w (z y) / d) ^ 2 * v y ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hsqx (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hsqy (sq_nonneg _))
        _ = (4 / d ^ 2) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) := by ring
    rw [hAB]
    calc (N : ℝ)⁻¹ * (A * B)
        ≤ (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * A ^ 2 + (1 / 2 : ℝ) * B ^ 2) :=
          mul_le_mul_of_nonneg_left hyoung (by positivity)
      _ = (1 / 2 : ℝ) * (dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
            (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * B ^ 2) := by rw [mul_add, hA2]
      _ ≤ (1 / 2 : ℝ) * (dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
            (N : ℝ)⁻¹ * ((4 / d ^ 2) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hB2 (by positivity))
      _ = (1 / 2 : ℝ) * (dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
            (4 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) := by
          field_simp [hN_pos.ne', hd.ne']
  have ht2 : -((N : ℝ)⁻¹ * (((w' (z x) + w' (z y)) / 2) *
        ((w (z x) - w (z y)) / (z x - z y)) * (v x * v y))) ≤
      (3 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) := by
    have ham : 2 * ((w (z x) * v x) * (w (z y) * v y)) ≤
        w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2 := by
      nlinarith [sq_nonneg (w (z x) * v x - w (z y) * v y)]
    calc -((N : ℝ)⁻¹ * (((w' (z x) + w' (z y)) / 2) *
          ((w (z x) - w (z y)) / (z x - z y)) * (v x * v y)))
        ≤ |(N : ℝ)⁻¹ * (((w' (z x) + w' (z y)) / 2) *
          ((w (z x) - w (z y)) / (z x - z y)) * (v x * v y))| := neg_le_abs _
      _ = (N : ℝ)⁻¹ * (|(w' (z x) + w' (z y)) / 2| *
          |(w (z x) - w (z y)) / (z x - z y)| * (v x * v y)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hN_pos),
            abs_of_nonneg (mul_nonneg (hv0 x) (hv0 y))]
      _ ≤ (N : ℝ)⁻¹ * ((2 * w (z y) / d) * (3 * w (z x) / d) * (v x * v y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul havg_y hmvt_w (abs_nonneg _)
              (div_nonneg (mul_nonneg (by norm_num) (hw_pos y).le) hd.le))
            (mul_nonneg (hv0 x) (hv0 y))) (by positivity)
      _ = (3 / ((N : ℝ) * d ^ 2)) * (2 * ((w (z x) * v x) * (w (z y) * v y))) := by
          field_simp [hN_pos.ne', hd.ne']
      _ ≤ (3 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) :=
          mul_le_mul_of_nonneg_left ham (by positivity)
  have ht3 : (N : ℝ)⁻¹ * (((w' (z x) - w' (z y)) / (2 * (z x - z y))) *
        (w (z x) * v x ^ 2 + w (z y) * v y ^ 2)) ≤
      (9 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) := by
    have hm_x := hmvt_w' x (by simp [hd.le]) (by rwa [abs_sub_comm])
    have hm_y := hmvt_w' y hdist (by simp [hd.le])
    have hpt : ∀ a : Fin N, |(w' (z x) - w' (z y)) / (2 * (z x - z y))| ≤ 9 * w (z a) / d ^ 2 →
        ((w' (z x) - w' (z y)) / (2 * (z x - z y))) * (w (z a) * v a ^ 2) ≤
          (9 / d ^ 2) * (w (z a) ^ 2 * v a ^ 2) := fun a hm ↦ by
      have hnn := mul_nonneg (hw_pos a).le (sq_nonneg (v a))
      calc _ ≤ (9 * w (z a) / d ^ 2) * (w (z a) * v a ^ 2) :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans hm) hnn
        _ = (9 / d ^ 2) * (w (z a) ^ 2 * v a ^ 2) := by ring
    have h1 := hpt x hm_x; have h2 := hpt y hm_y
    calc (N : ℝ)⁻¹ * (((w' (z x) - w' (z y)) / (2 * (z x - z y))) *
          (w (z x) * v x ^ 2 + w (z y) * v y ^ 2))
        = (N : ℝ)⁻¹ * (((w' (z x) - w' (z y)) / (2 * (z x - z y))) * (w (z x) * v x ^ 2) +
          ((w' (z x) - w' (z y)) / (2 * (z x - z y))) * (w (z y) * v y ^ 2)) := by ring
      _ ≤ (N : ℝ)⁻¹ * ((9 / d ^ 2) * (w (z x) ^ 2 * v x ^ 2) +
          (9 / d ^ 2) * (w (z y) ^ 2 * v y ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
      _ = (9 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) := by
          field_simp [hN_pos.ne', hd.ne']
  rw [drift_cutoff_pair_eq hzne]
  rw [mul_add, mul_sub]
  have h16 : (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) =
      (4 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) +
      (3 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) +
      (9 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) := by ring
  linarith only [ht1, ht2, ht3, h16]

private theorem polyWeight_sq_far_drift_x_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {N : ℕ} (hκN32 : 32 ≤ κ' * (N : ℝ)) {z : Fin N → ℝ} (hz_mono : Monotone z)
    {δ d C_pv : ℝ} (hCpv_pos : 0 < C_pv) (hδκ : δ ≤ κ' / 32) (hd : 0 < d)
    (hNd : 1 ≤ (N : ℝ) * d) (hδd : 8 * δ ≤ d)
    (hrig : ∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ)
    {i x : Fin N} (hi1 : κ' * (N : ℝ) ≤ (i.val : ℝ) + 1)
    (hi2 : (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ))
    (hpv_bulk : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 →
      (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ) →
      |(N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.filter
        (fun y : Fin N ↦ Nat.floor ((N : ℝ) * d) < Int.natAbs ((y.val : ℤ) - (x.val : ℤ))),
        (z x - z y)⁻¹| ≤ C_pv)
    {v : Fin N → ℝ} {M_v : ℝ} (hv0 : ∀ a, 0 ≤ v a) (hvM : ∀ a, v a ≤ M_v) :
    let z₀ := semicircleClassicalLocation N i.rev
    let w := polyWeight z₀ d
    let w' := polyWeightDeriv z₀ d
    (N : ℝ)⁻¹ * (∑ y ∈ Finset.univ.filter (fun y : Fin N ↦ x ≠ y ∧ d < |z x - z y|),
        (z x - z y)⁻¹) * (2 * w (z x) * w' (z x)) * v x ^ 2 ≤
      (2 * (C_pv + 3 + 8 / κ') / d) * (w (z x) ^ 2 * v x ^ 2) +
        2 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2 := by
  intro z₀ w w'
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  have hκ2N16 : 16 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN32]
  have hκ2N4 : 4 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN32]
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  obtain ⟨_, _, hf1_bd, _, _⟩ := polyWeight_sq_c21 (z₀ := z₀) hd
  have hw_pos : ∀ a, 0 < w (z a) := fun a ↦ polyWeight_pos z₀ d (z a)
  have hv_sq : v x ^ 2 ≤ M_v ^ 2 := pow_le_pow_left₀ (hv0 x) (hvM x) 2
  have hrig2 : ∀ a : Fin N, ((κ' / 2) / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith) (by linarith)
  let Ssp := Finset.univ.filter (fun y : Fin N ↦ x ≠ y ∧ d < |z x - z y|)
  by_cases hbx : (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 ∧
      (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
  · let L : ℕ := Nat.floor ((N : ℝ) * d)
    have hL_le : (L : ℝ) ≤ (N : ℝ) * d := Nat.floor_le (by linarith only [hNd])
    let Sidx := Finset.univ.filter
      (fun y : Fin N ↦ L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ)))
    have hpv_x : |(N : ℝ)⁻¹ * ∑ y ∈ Sidx, (z x - z y)⁻¹| ≤ C_pv :=
      hpv_bulk hbx.1 hbx.2
    have hdiff_1 : (N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, |(z x - z y)⁻¹| ≤ 3 := by
      have hsub : Ssp \ Sidx ⊆ Finset.univ.filter
          (fun y : Fin N ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L) := by
        intro y hy
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Ssp, Sidx, not_lt] at hy ⊢
        exact hy.2
      have hcard : ((Ssp \ Sidx).card : ℝ) ≤ 3 * (N : ℝ) * d := by
        have hc : ((Ssp \ Sidx).card : ℝ) ≤ 2 * (L : ℝ) + 1 := by
          exact_mod_cast (Finset.card_le_card hsub).trans (card_filter_natAbs_le x L)
        linarith only [hc, hL_le, hNd]
      have hpt : ∀ y ∈ Ssp \ Sidx, |(z x - z y)⁻¹| ≤ d⁻¹ := fun y hy ↦ by
        rw [abs_inv]; exact inv_anti₀ hd (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.2.le
      calc (N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, |(z x - z y)⁻¹|
          ≤ (N : ℝ)⁻¹ * ∑ _y ∈ Ssp \ Sidx, d⁻¹ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ = (N : ℝ)⁻¹ * ((Ssp \ Sidx).card : ℝ) * d⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (N : ℝ)⁻¹ * (3 * (N : ℝ) * d) * d⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
        _ = 3 := by field_simp [hN_pos.ne', hd.ne']
    have hdiff_2 : (N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, |(z x - z y)⁻¹| ≤ 8 / κ' := by
      have hpt : ∀ y ∈ Sidx \ Ssp, |(z x - z y)⁻¹| ≤ 8 / κ' := fun y hy ↦ by
        have hy1 : L < Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        have hy2 : ¬ (x ≠ y ∧ d < |z x - z y|) := fun h ↦
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
        have hne : x ≠ y := fun h ↦ by subst h; simp at hy1
        have hle_d : |z x - z y| ≤ d := by
          by_contra hgt; push Not at hgt; exact hy2 ⟨hne, hgt⟩
        have hdist_gt : (N : ℝ) * d < idxDist x y :=
          lt_of_lt_of_le (Nat.lt_floor_add_one _)
            (by rw [idxDist_eq_natAbs]; exact_mod_cast Nat.succ_le_of_lt hy1)
        have hnot_bulk : ¬ ((κ' / 4) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧
            (y.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ)) := by
          intro hyb
          have hsep : 2 * (N : ℝ) * δ ≤ idxDist x y := by
            nlinarith [hδd, hdist_gt, hN_pos, hd]
          have hbg := abs_sub_ge_idxDist_div_N hκ2_mem hκ2N4 hrig2
            (by linarith [hbx.1, hκN32]) (by linarith [hbx.2, hκN32])
            (by rw [show (κ' / 2) / 2 = κ' / 4 by ring]; exact hyb.1)
            (by rw [show 1 - (κ' / 2) / 2 = 1 - κ' / 4 by ring]; exact hyb.2) hsep
          have hgt_d : d < idxDist x y / (N : ℝ) :=
            (lt_div_iff₀ hN_pos).mpr (by linarith only [hdist_gt])
          linarith only [hbg, hgt_d, hle_d]
        have hedge_xy := abs_sub_ge_of_bulk_edge hκ2_mem hκ2N16 hz_mono
          (by linarith : δ ≤ (κ' / 2) / 8) hrig2 hbx.1 hbx.2
          (fun h ↦ hnot_bulk ⟨by rw [show κ' / 4 = (κ' / 2) / 2 by ring]; exact h.1,
            by rw [show 1 - κ' / 4 = 1 - (κ' / 2) / 2 by ring]; exact h.2⟩)
        rw [abs_inv]
        calc |z x - z y|⁻¹ ≤ ((κ' / 2) / 4)⁻¹ := inv_anti₀ (by positivity) hedge_xy
          _ = 8 / κ' := by field_simp [hκ'_pos.ne']; ring
      have hcard : ((Sidx \ Ssp).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (Sidx \ Ssp)).trans_eq (Fintype.card_fin N)
      calc (N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, |(z x - z y)⁻¹|
          ≤ (N : ℝ)⁻¹ * ∑ _y ∈ Sidx \ Ssp, (8 / κ') :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ = (N : ℝ)⁻¹ * ((Sidx \ Ssp).card : ℝ) * (8 / κ') := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (N : ℝ)⁻¹ * (N : ℝ) * (8 / κ') :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
        _ = 8 / κ' := by field_simp [hN_pos.ne']
    have hsp_eq : ∑ y ∈ Ssp, (z x - z y)⁻¹ =
        (∑ y ∈ Sidx, (z x - z y)⁻¹) + (∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹) -
        (∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹) := by
      have h1 := Finset.sum_sdiff (f := fun y ↦ (z x - z y)⁻¹)
        (Finset.inter_subset_left (s₁ := Ssp) (s₂ := Sidx))
      have h2 := Finset.sum_sdiff (f := fun y ↦ (z x - z y)⁻¹)
        (Finset.inter_subset_left (s₁ := Sidx) (s₂ := Ssp))
      rw [Finset.sdiff_inter_self_left] at h1 h2
      rw [Finset.inter_comm] at h2; linarith only [h1, h2]
    have hfar_pv : |(N : ℝ)⁻¹ * ∑ y ∈ Ssp, (z x - z y)⁻¹| ≤ C_pv + 3 + 8 / κ' := by
      rw [hsp_eq, mul_sub, mul_add]
      have h1 : |(N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹| ≤ 3 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
          hdiff_1
      have h2 : |(N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹| ≤ 8 / κ' := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
          hdiff_2
      calc |(N : ℝ)⁻¹ * ∑ y ∈ Sidx, (z x - z y)⁻¹ +
            (N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹ -
            (N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹|
          ≤ |(N : ℝ)⁻¹ * ∑ y ∈ Sidx, (z x - z y)⁻¹ +
              (N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹| +
            |(N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹| := abs_sub _ _
        _ ≤ |(N : ℝ)⁻¹ * ∑ y ∈ Sidx, (z x - z y)⁻¹| +
            |(N : ℝ)⁻¹ * ∑ y ∈ Ssp \ Sidx, (z x - z y)⁻¹| +
            |(N : ℝ)⁻¹ * ∑ y ∈ Sidx \ Ssp, (z x - z y)⁻¹| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ C_pv + 3 + 8 / κ' := by linarith only [hpv_x, h1, h2]
    have hmain_x : (N : ℝ)⁻¹ * (∑ y ∈ Ssp, (z x - z y)⁻¹) *
          (2 * w (z x) * w' (z x)) * v x ^ 2 ≤
        (2 * (C_pv + 3 + 8 / κ') / d) * (w (z x) ^ 2 * v x ^ 2) := by
      calc _ ≤ |(N : ℝ)⁻¹ * (∑ y ∈ Ssp, (z x - z y)⁻¹) *
            (2 * w (z x) * w' (z x)) * v x ^ 2| := le_abs_self _
        _ = |(N : ℝ)⁻¹ * ∑ y ∈ Ssp, (z x - z y)⁻¹| *
            |2 * w (z x) * w' (z x)| * v x ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (v x))]
        _ ≤ (C_pv + 3 + 8 / κ') * (2 * w (z x) ^ 2 / d) * v x ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hfar_pv (hf1_bd (z x)) (abs_nonneg _) (by positivity)) (sq_nonneg _)
        _ = (2 * (C_pv + 3 + 8 / κ') / d) * (w (z x) ^ 2 * v x ^ 2) := by ring
    linarith only [hmain_x, show (0 : ℝ) ≤ 2 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2 by positivity]
  · have hw2 : w (z x) ^ 2 ≤ (8 * d / κ') ^ 4 := by
      have hle := polyWeight_edge_le hκ' (by linarith : 16 ≤ κ' * N) hz_mono hδκ hd
        hrig hi1 hi2 hbx
      simpa only [← pow_mul] using pow_le_pow_left₀ (hw_pos x).le hle 2
    have hsum_inv : |(N : ℝ)⁻¹ * ∑ y ∈ Ssp, (z x - z y)⁻¹| ≤ d⁻¹ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      have hpt : ∀ y ∈ Ssp, |(z x - z y)⁻¹| ≤ d⁻¹ := fun y hy ↦ by
        rw [abs_inv]; exact inv_anti₀ hd (Finset.mem_filter.mp hy).2.2.le
      have hcard : (Ssp.card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ Ssp).trans_eq (Fintype.card_fin N)
      calc (N : ℝ)⁻¹ * |∑ y ∈ Ssp, (z x - z y)⁻¹|
          ≤ (N : ℝ)⁻¹ * ∑ y ∈ Ssp, |(z x - z y)⁻¹| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _y ∈ Ssp, d⁻¹ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ = (N : ℝ)⁻¹ * (Ssp.card : ℝ) * d⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (N : ℝ)⁻¹ * (N : ℝ) * d⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
        _ = d⁻¹ := by field_simp [hN_pos.ne']
    have hmain_x : (N : ℝ)⁻¹ * (∑ y ∈ Ssp, (z x - z y)⁻¹) *
          (2 * w (z x) * w' (z x)) * v x ^ 2 ≤
        2 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2 := by
      calc _ ≤ |(N : ℝ)⁻¹ * (∑ y ∈ Ssp, (z x - z y)⁻¹) *
            (2 * w (z x) * w' (z x)) * v x ^ 2| := le_abs_self _
        _ = |(N : ℝ)⁻¹ * ∑ y ∈ Ssp, (z x - z y)⁻¹| *
            |2 * w (z x) * w' (z x)| * v x ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (v x))]
        _ ≤ d⁻¹ * (2 * w (z x) ^ 2 / d) * v x ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsum_inv (hf1_bd (z x)) (abs_nonneg _) (by positivity)) (sq_nonneg _)
        _ = (2 / d ^ 2) * (w (z x) ^ 2 * v x ^ 2) := by field_simp [hd.ne']
        _ ≤ (2 / d ^ 2) * ((8 * d / κ') ^ 4 * M_v ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hw2 hv_sq (sq_nonneg _) (by positivity))
              (by positivity)
        _ = 2 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2 := by field_simp [hd.ne', hκ'_pos.ne']
    linarith only [hmain_x, show (0 : ℝ) ≤ (2 * (C_pv + 3 + 8 / κ') / d) *
      (w (z x) ^ 2 * v x ^ 2) by positivity]

/-- Universal weighted `L^2` operator-drift-Itô estimate for `w(z x)^2 * v x ^ 2`
(`w = polyWeight (γ_i) d`), absorbing the near singular drift into half the Dirichlet form
and bounding the nonlocal cutoff error by `(4 / (N * d^2)) * (∑ w * v)^2`. -/
theorem polyWeight_sq_drift_ito_le {κ' : ℝ} (hκ' : κ' ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ C_2 > (0 : ℝ), ∃ C_e > (0 : ℝ), ∃ N₀ : ℕ,
      1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ (z : Fin N → ℝ), StrictMono z → (∀ a : Fin N, |z a| ≤ 5) →
      ∀ (δ d : ℝ), 0 ≤ δ → δ ≤ κ' / 32 → 0 < d → d ≤ 1 →
      1 ≤ (N : ℝ) * d → 8 * δ ≤ d →
      (∀ a : Fin N, (κ' / 4) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
        (a.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ) →
        |z a - semicircleClassicalLocation N a.rev| ≤ δ) →
      ∀ (i : Fin N), κ' * (N : ℝ) ≤ (i.val : ℝ) + 1 →
        (i.val : ℝ) + 1 ≤ (1 - κ') * (N : ℝ) →
      ∀ (v : Fin N → ℝ) (M_v : ℝ), (∀ a, 0 ≤ v a) → (∀ a, v a ≤ M_v) →
        let z₀ := semicircleClassicalLocation N i.rev
        let w := polyWeight z₀ d
        let w' := polyWeightDeriv z₀ d
        let w'' := polyWeightDeriv2 z₀ d
        ∑ x : Fin N, (w (z x) ^ 2 * (2 * v x * (dysonGenerator (dysonRate z) *ᵥ v) x) +
          (-(1 / 2 : ℝ) * z x +
            (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) *
            (2 * w (z x) * w' (z x)) * v x ^ 2 +
          (1 / (2 * (N : ℝ))) * (2 * w' (z x) ^ 2 + 2 * w (z x) * w'' (z x)) * v x ^ 2) ≤
          -(1 / 2 : ℝ) * ∑ x : Fin N, ∑ y : Fin N,
              dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2 +
            (C_2 / d) * ∑ x : Fin N, w (z x) ^ 2 * v x ^ 2 +
            (4 / ((N : ℝ) * d ^ 2)) * (∑ x : Fin N, w (z x) * v x) ^ 2 +
            C_e * (N : ℝ) * d ^ 2 * M_v ^ 2 := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ2_mem : κ' / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith [hκ'.2]⟩
  obtain ⟨C_pv, hCpv_pos, N_pv, hNpv, hpv⟩ := abs_principal_value_sum_le_of_rigidity hκ2_mem
  set C_card : ℝ := 3 + 8 / κ'
  set C_2 : ℝ := 12 + 2 * (C_pv + 3 + 8 / κ') + 32 * C_card
  set C_e : ℝ := 34 * (8 / κ') ^ 4
  have hC2_pos : 0 < C_2 := by dsimp only [C_2, C_card]; positivity
  refine ⟨C_2, hC2_pos, C_e, by dsimp only [C_e]; positivity, max N_pv (Nat.ceil (32 / κ') + 1),
    le_trans hNpv (le_max_left _ _), fun N hN z hz_sm hedge δ d hδ0 hδκ hd hd1 hNd hδd hrig
      i hi1 hi2 v M_v hv0 hvM ↦ ?_⟩
  dsimp only
  have hN_pv : N_pv ≤ N := le_trans (le_max_left _ _) hN
  have hκN32 : 32 ≤ κ' * (N : ℝ) := by
    have h1 : (Nat.ceil (32 / κ') : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_succ_le (le_trans (le_max_right _ _) hN)
    linarith only [(div_le_iff₀ hκ'_pos).mp (le_trans (Nat.le_ceil _) h1)]
  have hκ2N16 : 16 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN32]
  have hκ2N4 : 4 ≤ (κ' / 2) * (N : ℝ) := by linarith only [hκN32]
  have hN_pos : (0 : ℝ) < N := by nlinarith [hκ'_pos, hκN32]
  set z₀ : ℝ := semicircleClassicalLocation N i.rev; set w := polyWeight z₀ d
  set w' := polyWeightDeriv z₀ d; set w'' := polyWeightDeriv2 z₀ d
  obtain ⟨_, _, hf1_bd, hf2_bd, _⟩ := polyWeight_sq_c21 (z₀ := z₀) hd
  have hw_pos : ∀ a, 0 < w (z a) := fun a ↦ polyWeight_pos z₀ d (z a)
  have hrig2 : ∀ a : Fin N, ((κ' / 2) / 2) * (N : ℝ) ≤ (a.val : ℝ) + 1 →
      (a.val : ℝ) + 1 ≤ (1 - (κ' / 2) / 2) * (N : ℝ) →
      |z a - semicircleClassicalLocation N a.rev| ≤ δ := fun a ha1 ha2 ↦
    hrig a (by linarith) (by linarith)
  have hdir : ∑ x : Fin N, w (z x) ^ 2 * (2 * v x * (dysonGenerator (dysonRate z) *ᵥ v) x) ≤
      -(∑ x : Fin N, ∑ y : Fin N, dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
        (4 / ((N : ℝ) * d ^ 2)) * (∑ x : Fin N, w (z x) * v x) ^ 2 := by
    have hneg := neg_sum_mul_dysonGenerator_mulVec (dysonRate_symm z)
      (fun x ↦ w (z x) ^ 2 * v x) v
    have heq : ∑ x : Fin N, w (z x) ^ 2 * (2 * v x * (dysonGenerator (dysonRate z) *ᵥ v) x) =
        -(∑ x : Fin N, ∑ y : Fin N,
          dysonRate z x y * ((w (z x) ^ 2 * v x - w (z y) ^ 2 * v y) * (v x - v y))) := by
      have h1 : ∑ x : Fin N, w (z x) ^ 2 * (2 * v x * (dysonGenerator (dysonRate z) *ᵥ v) x) =
          2 * ∑ x : Fin N, (w (z x) ^ 2 * v x) * (dysonGenerator (dysonRate z) *ᵥ v) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      have h2 : ∑ x : Fin N, ∑ y : Fin N,
            dysonRate z x y * (w (z x) ^ 2 * v x - w (z y) ^ 2 * v y) * (v x - v y) =
          ∑ x : Fin N, ∑ y : Fin N,
            dysonRate z x y * ((w (z x) ^ 2 * v x - w (z y) ^ 2 * v y) * (v x - v y)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      linarith only [h1, h2, hneg]
    rw [heq]
    have hpair : ∀ x y : Fin N,
        dysonRate z x y * ((w (z x) ^ 2 * v x - w (z y) ^ 2 * v y) * (v x - v y)) =
        dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2 -
        dysonRate z x y * (w (z x) - w (z y)) ^ 2 * (v x * v y) := fun x y ↦ by
      rw [weighted_l2_pair_eq]; ring
    simp_rw [hpair, Finset.sum_sub_distrib, neg_sub]
    have hnonloc : ∑ x : Fin N, ∑ y : Fin N,
          dysonRate z x y * (w (z x) - w (z y)) ^ 2 * (v x * v y) ≤
        (4 / ((N : ℝ) * d ^ 2)) * (∑ x : Fin N, w (z x) * v x) ^ 2 := by
      have hpt : ∀ x y : Fin N, dysonRate z x y * (w (z x) - w (z y)) ^ 2 * (v x * v y) ≤
          (4 / ((N : ℝ) * d ^ 2)) * ((w (z x) * v x) * (w (z y) * v y)) := fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy; simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
          exact mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (hw_pos x).le (hv0 x)) (mul_nonneg (hw_pos x).le (hv0 x)))
        · rw [dysonRate_of_ne z hxy]
          have hsub := polyWeight_sub_sq_div_le (z₀ := z₀) (z_x := z x) (z_y := z y) hd
          have h1 : ((N : ℝ) * (z x - z y) ^ 2)⁻¹ * (w (z x) - w (z y)) ^ 2 =
              (N : ℝ)⁻¹ * ((w (z x) - w (z y)) ^ 2 / (z x - z y) ^ 2) := by
            rw [mul_inv, div_eq_mul_inv]; ring
          rw [h1]
          calc (N : ℝ)⁻¹ * ((w (z x) - w (z y)) ^ 2 / (z x - z y) ^ 2) * (v x * v y)
              ≤ (N : ℝ)⁻¹ * ((4 / d ^ 2) * w (z x) * w (z y)) * (v x * v y) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsub (by positivity)) (mul_nonneg (hv0 x) (hv0 y))
            _ = (4 / ((N : ℝ) * d ^ 2)) * ((w (z x) * v x) * (w (z y) * v y)) := by ring
      calc ∑ x : Fin N, ∑ y : Fin N, dysonRate z x y * (w (z x) - w (z y)) ^ 2 * (v x * v y)
          ≤ ∑ x : Fin N, ∑ y : Fin N,
              (4 / ((N : ℝ) * d ^ 2)) * ((w (z x) * v x) * (w (z y) * v y)) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y
        _ = (4 / ((N : ℝ) * d ^ 2)) * (∑ x : Fin N, w (z x) * v x) ^ 2 := by
            simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
    linarith only [hnonloc]
  have hou_ito : ∑ x : Fin N, (-(1 / 2 : ℝ) * z x * (2 * w (z x) * w' (z x)) * v x ^ 2 +
        (1 / (2 * (N : ℝ))) * (2 * w' (z x) ^ 2 + 2 * w (z x) * w'' (z x)) * v x ^ 2) ≤
      (12 / d) * ∑ x : Fin N, w (z x) ^ 2 * v x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have h1 : |-(1 / 2 : ℝ) * z x * (2 * w (z x) * w' (z x))| ≤ 5 * w (z x) ^ 2 / d := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |z x| * |2 * w (z x) * w' (z x)|
          ≤ (1 / 2 : ℝ) * 5 * (2 * w (z x) ^ 2 / d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hedge x) (by norm_num)) (hf1_bd (z x))
              (abs_nonneg _) (by norm_num)
        _ = 5 * w (z x) ^ 2 / d := by ring
    have h2 : |(1 / (2 * (N : ℝ))) * (2 * w' (z x) ^ 2 + 2 * w (z x) * w'' (z x))| ≤
        7 * w (z x) ^ 2 / d := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * (N : ℝ)))]
      calc 1 / (2 * (N : ℝ)) * |2 * w' (z x) ^ 2 + 2 * w (z x) * w'' (z x)|
          ≤ 1 / (2 * (N : ℝ)) * (14 * w (z x) ^ 2 / d ^ 2) :=
            mul_le_mul_of_nonneg_left (hf2_bd (z x)) (by positivity)
        _ = (7 * w (z x) ^ 2 / d) / ((N : ℝ) * d) := by field_simp [hN_pos.ne', hd.ne']; ring
        _ ≤ 7 * w (z x) ^ 2 / d := div_le_self (by positivity) hNd
    have hsum_le : -(1 / 2 : ℝ) * z x * (2 * w (z x) * w' (z x)) +
        (1 / (2 * (N : ℝ))) * (2 * w' (z x) ^ 2 + 2 * w (z x) * w'' (z x)) ≤
        12 * w (z x) ^ 2 / d := by
      calc _ ≤ 5 * w (z x) ^ 2 / d + 7 * w (z x) ^ 2 / d :=
            add_le_add ((le_abs_self _).trans h1) ((le_abs_self _).trans h2)
        _ = 12 * w (z x) ^ 2 / d := by ring
    calc -(1 / 2 : ℝ) * z x * (2 * w (z x) * w' (z x)) * v x ^ 2 +
          (1 / (2 * (N : ℝ))) * (2 * w' (z x) ^ 2 + 2 * w (z x) * w'' (z x)) * v x ^ 2
        = (-(1 / 2 : ℝ) * z x * (2 * w (z x) * w' (z x)) +
            (1 / (2 * (N : ℝ))) * (2 * w' (z x) ^ 2 + 2 * w (z x) * w'' (z x))) * v x ^ 2 :=
          by ring
      _ ≤ (12 * w (z x) ^ 2 / d) * v x ^ 2 := mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)
      _ = 12 / d * (w (z x) ^ 2 * v x ^ 2) := by ring
  let isSpNear : Fin N → Fin N → Prop := fun x y ↦ x ≠ y ∧ |z x - z y| ≤ d
  let isSpFar : Fin N → Fin N → Prop := fun x y ↦ x ≠ y ∧ d < |z x - z y|
  let isBulk : Fin N → Prop := fun x ↦
    (κ' / 2) * (N : ℝ) ≤ (x.val : ℝ) + 1 ∧ (x.val : ℝ) + 1 ≤ (1 - κ' / 2) * (N : ℝ)
  have hbulk_card_near : ∀ x : Fin N, isBulk x →
      ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) ≤ C_card * (N : ℝ) * d := by
    intro x hx
    by_cases hd_sm : d < κ' / 8
    · let L : ℕ := Nat.floor ((N : ℝ) * d)
      have hL_le : (L : ℝ) ≤ (N : ℝ) * d := Nat.floor_le (by linarith only [hNd])
      have hsub : Finset.univ.filter (fun y ↦ isSpNear x y) ⊆
          Finset.univ.filter
            (fun y : Fin N ↦ Int.natAbs ((y.val : ℤ) - (x.val : ℤ)) ≤ L) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSpNear] at hy ⊢
        by_contra hgt; push Not at hgt
        have hdist_gt : (N : ℝ) * d < idxDist x y :=
          lt_of_lt_of_le (Nat.lt_floor_add_one _)
            (by rw [idxDist_eq_natAbs]; exact_mod_cast Nat.succ_le_of_lt hgt)
        by_cases hyb : (κ' / 4) * (N : ℝ) ≤ (y.val : ℝ) + 1 ∧
            (y.val : ℝ) + 1 ≤ (1 - κ' / 4) * (N : ℝ)
        · have hsep : 2 * (N : ℝ) * δ ≤ idxDist x y := by
            nlinarith [hδd, hdist_gt, hN_pos, hd]
          have hbg := abs_sub_ge_idxDist_div_N hκ2_mem hκ2N4 hrig2
            (by linarith [hx.1, hκN32]) (by linarith [hx.2, hκN32])
            (by rw [show (κ' / 2) / 2 = κ' / 4 by ring]; exact hyb.1)
            (by rw [show 1 - (κ' / 2) / 2 = 1 - κ' / 4 by ring]; exact hyb.2) hsep
          have hgt_d : d < idxDist x y / (N : ℝ) :=
            (lt_div_iff₀ hN_pos).mpr (by linarith only [hdist_gt])
          linarith only [hbg, hgt_d, hy.2]
        · have hedge_xy := abs_sub_ge_of_bulk_edge hκ2_mem hκ2N16 hz_sm.monotone
            (by linarith : δ ≤ (κ' / 2) / 8) hrig2 hx.1 hx.2
            (fun h ↦ hyb ⟨by rw [show κ' / 4 = (κ' / 2) / 2 by ring]; exact h.1,
              by rw [show 1 - κ' / 4 = 1 - (κ' / 2) / 2 by ring]; exact h.2⟩)
          linarith only [hedge_xy, hd_sm, hy.2]
      have hc3 : ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) ≤
          2 * (L : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (card_filter_natAbs_le x L)
      have hcc : 3 * (N : ℝ) * d ≤ C_card * (N : ℝ) * d := by
        dsimp only [C_card]; nlinarith [show (0 : ℝ) < 8 / κ' by positivity, hNd]
      linarith only [hc3, hL_le, hNd, hcc]
    · push Not at hd_sm
      have hle_N : ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      have h1 : (1 : ℝ) ≤ (8 / κ') * d := by
        have h := mul_le_mul_of_nonneg_left hd_sm (show (0 : ℝ) ≤ 8 / κ' by positivity)
        rwa [show 8 / κ' * (κ' / 8) = 1 by field_simp [hκ'_pos.ne']] at h
      exact hle_N.trans (by dsimp only [C_card]; nlinarith [hN_pos, hd])
  have hisNear_symm : ∀ x y : Fin N, isSpNear y x ↔ isSpNear x y := fun x y ↦ by
    dsimp only [isSpNear]; rw [ne_comm, abs_sub_comm]
  have hnear_drift : ∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
        (2 * w (z x) * w' (z x)) * v x ^ 2 ≤
      (1 / 2 : ℝ) * (∑ x : Fin N, ∑ y : Fin N,
          dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
        (32 * C_card / d) * (∑ x : Fin N, w (z x) ^ 2 * v x ^ 2) +
        32 * (8 / κ') ^ 4 * (N : ℝ) * d ^ 2 * M_v ^ 2 := by
    have hsymm_eq : ∑ x : Fin N, (N : ℝ)⁻¹ *
          (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
          (2 * w (z x) * w' (z x)) * v x ^ 2 =
        ∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
          (N : ℝ)⁻¹ * ((w (z x) * w' (z x) * v x ^ 2 -
            w (z y) * w' (z y) * v y ^ 2) / (z x - z y)) else 0 := by
      have hA : ∀ x : Fin N, (N : ℝ)⁻¹ *
            (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
            (2 * w (z x) * w' (z x)) * v x ^ 2 =
          2 * ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (w (z x) * w' (z x) * v x ^ 2 / (z x - z y)) else 0 := fun x ↦ by
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hswap : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
            (N : ℝ)⁻¹ * (w (z y) * w' (z y) * v y ^ 2 / (z x - z y)) else 0) =
          -(∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (w (z x) * w' (z x) * v x ^ 2 / (z x - z y)) else 0) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : isSpNear x y
        · simp only [hxy, (hisNear_symm x y).mpr hxy, ↓reduceIte]
          rw [show z y - z x = -(z x - z y) by ring, div_neg, mul_neg]
        · simp only [hxy, (hisNear_symm x y).not.mpr hxy, ↓reduceIte, neg_zero]
      have hsub : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
            (N : ℝ)⁻¹ * ((w (z x) * w' (z x) * v x ^ 2 -
              w (z y) * w' (z y) * v y ^ 2) / (z x - z y)) else 0) =
          (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (w (z x) * w' (z x) * v x ^ 2 / (z x - z y)) else 0) -
          (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
            (N : ℝ)⁻¹ * (w (z y) * w' (z y) * v y ^ 2 / (z x - z y)) else 0) := by
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hxy : isSpNear x y <;> simp only [hxy, ↓reduceIte, sub_self]; ring
      simp_rw [hA, ← Finset.mul_sum]; linarith only [hswap, hsub]
    rw [hsymm_eq]
    have hpt_pair : ∀ x y : Fin N,
        (if isSpNear x y then
          (N : ℝ)⁻¹ * ((w (z x) * w' (z x) * v x ^ 2 -
            w (z y) * w' (z y) * v y ^ 2) / (z x - z y)) else 0) ≤
        (1 / 2 : ℝ) * (dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
          (if isSpNear x y then
            (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2)
          else 0) := fun x y ↦ by
      by_cases hxy : isSpNear x y
      · simp only [hxy, ↓reduceIte]
        exact polyWeight_sq_near_pair_le hN_pos hz_sm hd hv0 hxy.1 hxy.2
      · simp only [hxy, ↓reduceIte, add_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg (dysonRate_nonneg z x y) (sq_nonneg _))
    have hsum_16 : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
          (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) else 0) ≤
        (32 * C_card / d) * (∑ x : Fin N, w (z x) ^ 2 * v x ^ 2) +
          32 * (8 / κ') ^ 4 * (N : ℝ) * d ^ 2 * M_v ^ 2 := by
      have hsymm_w : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
            (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) else 0) =
          ∑ x : Fin N, (32 / ((N : ℝ) * d ^ 2)) *
            ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) *
            (w (z x) ^ 2 * v x ^ 2) := by
        have h1 : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
              (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2) else 0) =
            (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
              (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2) else 0) +
            (∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
              (16 / ((N : ℝ) * d ^ 2)) * (w (z y) ^ 2 * v y ^ 2) else 0) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hxy : isSpNear x y <;> simp only [hxy, ↓reduceIte, add_zero]; ring
        have h2 : ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
              (16 / ((N : ℝ) * d ^ 2)) * (w (z y) ^ 2 * v y ^ 2) else 0) =
            ∑ x : Fin N, ∑ y : Fin N, if isSpNear x y then
              (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2) else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
            simp only [hisNear_symm x y]
        rw [h1, h2, ← two_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsymm_w]
      have hterm : ∀ x : Fin N, (32 / ((N : ℝ) * d ^ 2)) *
            ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) * (w (z x) ^ 2 * v x ^ 2) ≤
          (32 * C_card / d) * (w (z x) ^ 2 * v x ^ 2) +
            32 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2 := fun x ↦ by
        by_cases hbx : isBulk x
        · have hc := hbulk_card_near x hbx
          have h1 : (32 / ((N : ℝ) * d ^ 2)) *
                ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) *
                (w (z x) ^ 2 * v x ^ 2) ≤
              (32 * C_card / d) * (w (z x) ^ 2 * v x ^ 2) := by
            calc _ ≤ (32 / ((N : ℝ) * d ^ 2)) * (C_card * (N : ℝ) * d) *
                  (w (z x) ^ 2 * v x ^ 2) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity)
              _ = (32 * C_card / d) * (w (z x) ^ 2 * v x ^ 2) := by field_simp [hN_pos.ne', hd.ne']
          linarith only [h1, show (0 : ℝ) ≤ 32 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2 by positivity]
        · have hc : ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
          have hw2 : w (z x) ^ 2 ≤ (8 * d / κ') ^ 4 := by
            have hle := polyWeight_edge_le hκ' (by linarith : 16 ≤ κ' * N)
              hz_sm.monotone hδκ hd
              hrig hi1 hi2 hbx
            simpa only [← pow_mul] using pow_le_pow_left₀ (hw_pos x).le hle 2
          have h1 : (32 / ((N : ℝ) * d ^ 2)) *
                ((Finset.univ.filter (fun y ↦ isSpNear x y)).card : ℝ) *
                (w (z x) ^ 2 * v x ^ 2) ≤
              32 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2 := by
            calc _ ≤ (32 / ((N : ℝ) * d ^ 2)) * (N : ℝ) * ((8 * d / κ') ^ 4 * M_v ^ 2) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
                    (mul_le_mul hw2 (pow_le_pow_left₀ (hv0 x) (hvM x) 2) (sq_nonneg _)
                      (by positivity)) (by positivity) (by positivity)
              _ = 32 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2 := by
                  field_simp [hN_pos.ne', hd.ne', hκ'_pos.ne']
          linarith only [h1, show (0 : ℝ) ≤ (32 * C_card / d) * (w (z x) ^ 2 * v x ^ 2) by
            dsimp only [C_card]; positivity]
      calc ∑ x : Fin N, _ ≤ ∑ x : Fin N, ((32 * C_card / d) * (w (z x) ^ 2 * v x ^ 2) +
              32 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2) := Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (32 * C_card / d) * (∑ x : Fin N, w (z x) ^ 2 * v x ^ 2) +
              32 * (8 / κ') ^ 4 * (N : ℝ) * d ^ 2 * M_v ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
    calc ∑ x : Fin N, ∑ y : Fin N, _
        ≤ ∑ x : Fin N, ∑ y : Fin N,
            ((1 / 2 : ℝ) * (dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
              if isSpNear x y then
                (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2)
              else 0) := Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt_pair x y
      _ = (1 / 2 : ℝ) * (∑ x : Fin N, ∑ y : Fin N,
            dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
            ∑ x : Fin N, ∑ y : Fin N, (if isSpNear x y then
              (16 / ((N : ℝ) * d ^ 2)) * (w (z x) ^ 2 * v x ^ 2 + w (z y) ^ 2 * v y ^ 2)
            else 0) := by
          simp_rw [Finset.sum_add_distrib]; rw [Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 2 : ℝ) * (∑ x : Fin N, ∑ y : Fin N,
            dysonRate z x y * (w (z x) * v x - w (z y) * v y) ^ 2) +
            ((32 * C_card / d) * (∑ x : Fin N, w (z x) ^ 2 * v x ^ 2) +
              32 * (8 / κ') ^ 4 * (N : ℝ) * d ^ 2 * M_v ^ 2) := add_le_add le_rfl hsum_16
      _ = _ := by ring
  have hfar_drift : ∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
        (2 * w (z x) * w' (z x)) * v x ^ 2 ≤
      (2 * (C_pv + 3 + 8 / κ') / d) * (∑ x : Fin N, w (z x) ^ 2 * v x ^ 2) +
        2 * (8 / κ') ^ 4 * (N : ℝ) * d ^ 2 * M_v ^ 2 := by
    let L : ℕ := Nat.floor ((N : ℝ) * d)
    have hL_pos : 1 ≤ L := Nat.le_floor (by exact_mod_cast hNd)
    have hLδ : (N : ℝ) * δ ≤ (L : ℝ) / 4 := by
      have h1 : (1 : ℝ) ≤ L := by exact_mod_cast hL_pos
      nlinarith [Nat.lt_floor_add_one ((N : ℝ) * d), h1, hδd, hN_pos]
    calc ∑ x : Fin N, _ ≤ ∑ x : Fin N,
          ((2 * (C_pv + 3 + 8 / κ') / d) * (w (z x) ^ 2 * v x ^ 2) +
            2 * (8 / κ') ^ 4 * d ^ 2 * M_v ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ polyWeight_sq_far_drift_x_le hκ' hκN32 hz_sm.monotone
            hCpv_pos hδκ hd hNd hδd hrig hi1 hi2
            (fun hx1 hx2 ↦ hpv N hN_pv z hz_sm.monotone δ hδ0
              (by linarith : δ ≤ (κ' / 2) / 16)
              hrig2 L hL_pos hLδ x hx1 hx2) hv0 hvM
      _ = (2 * (C_pv + 3 + 8 / κ') / d) * (∑ x : Fin N, w (z x) ^ 2 * v x ^ 2) +
            2 * (8 / κ') ^ 4 * (N : ℝ) * d ^ 2 * M_v ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
  have hsplit_tot : ∑ x : Fin N,
      (w (z x) ^ 2 * (2 * v x * (dysonGenerator (dysonRate z) *ᵥ v) x) +
        (-(1 / 2 : ℝ) * z x +
          (N : ℝ)⁻¹ * ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹) *
          (2 * w (z x) * w' (z x)) * v x ^ 2 +
        (1 / (2 * (N : ℝ))) * (2 * w' (z x) ^ 2 + 2 * w (z x) * w'' (z x)) * v x ^ 2) =
      (∑ x : Fin N, w (z x) ^ 2 * (2 * v x * (dysonGenerator (dysonRate z) *ᵥ v) x)) +
      (∑ x : Fin N, (-(1 / 2 : ℝ) * z x * (2 * w (z x) * w' (z x)) * v x ^ 2 +
        (1 / (2 * (N : ℝ))) * (2 * w' (z x) ^ 2 + 2 * w (z x) * w'' (z x)) * v x ^ 2)) +
      (∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) *
        (2 * w (z x) * w' (z x)) * v x ^ 2) +
      (∑ x : Fin N, (N : ℝ)⁻¹ *
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) *
        (2 * w (z x) * w' (z x)) * v x ^ 2) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have herase : ∑ y ∈ Finset.univ.erase x, (z x - z y)⁻¹ =
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpNear x y), (z x - z y)⁻¹) +
        (∑ y ∈ Finset.univ.filter (fun y ↦ isSpFar x y), (z x - z y)⁻¹) := by
      have h1 : Finset.univ.filter (fun y ↦ isSpNear x y) =
          (Finset.univ.erase x).filter (fun y ↦ |z x - z y| ≤ d) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and,
          and_true, isSpNear]
        exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩, fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩⟩
      have h2 : Finset.univ.filter (fun y ↦ isSpFar x y) =
          (Finset.univ.erase x).filter (fun y ↦ ¬ |z x - z y| ≤ d) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and,
          and_true, isSpFar, not_le]
        exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩, fun ⟨hne, h⟩ ↦ ⟨hne.symm, h⟩⟩
      rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
    rw [herase]; ring
  rw [hsplit_tot]
  have hC2_split : C_2 / d = 12 / d + 32 * C_card / d + 2 * (C_pv + 3 + 8 / κ') / d := by
    dsimp only [C_2]; ring
  have hCe_split : C_e * (N : ℝ) * d ^ 2 * M_v ^ 2 =
      32 * (8 / κ') ^ 4 * (N : ℝ) * d ^ 2 * M_v ^ 2 +
      2 * (8 / κ') ^ 4 * (N : ℝ) * d ^ 2 * M_v ^ 2 := by dsimp only [C_e]; ring
  rw [hC2_split, hCe_split]
  linarith only [hdir, hou_ito, hnear_drift, hfar_drift]

end PolyWeightOperatorDrift

end ProbabilityTheory

end
