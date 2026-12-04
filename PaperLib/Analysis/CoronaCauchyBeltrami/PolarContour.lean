/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.PolarPacking
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Polar Contour Frontier Inclusion and Mixed-Box Carleson Bounds

This module completes the polar Carleson decomposition begun in `PolarPacking`:

1. **Topological frontier inclusion** (`Complex.frontier_biUnion_polarIn_subset_polarBdry`):
   the frontier of the union of `IN` polar boxes is covered by the union of combinatorial
   boundary boxes `IsPolarBdry`.
2. **Mixed-box Carleson bound** (`Complex.polar_mixed_carleson_sum`): combining the 1D mean value
   theorem, the holomorphic area mean value inequality (`Complex.holomorphic_area_mean_value`),
   bounded overlap (`≤ 9`), and `Complex.isDiskCarlesonWith_blaschke_deriv_sq` bounds the mixed
   `OUT` boxes where `inf |B| < ε₁ / 2` by `(320000000 / ε₁ ^ 2) * polarLen I₀.1`.
3. **Summary theorem** (`Complex.exists_polarContour_boxes`): packages the finite `IN`, boundary,
   and mixed polar box families for use in `CarlesonContour`.
-/

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology PaperLib.Analysis.CoronaCauchyBeltrami
open scoped NNReal ENNReal Real

namespace Complex

section PolarFrontier

private theorem mem_biUnion_three_polarBoxes {S_in : Finset (ℕ × ℕ)} {k j : ℕ}
    (hj : j < 2 ^ k) (h0 : (k, j) ∈ S_in) (hL : (k, polarLeftNbr k j) ∈ S_in)
    (hR : (k, polarRightNbr k j) ∈ S_in) {r' t t' : ℝ}
    (hr1 : 1 - polarLen k ≤ r') (hr2 : r' ≤ 1 - polarLen (k + 1))
    (ht1 : (j : ℝ) * polarLen k ≤ t) (ht2 : t ≤ ((j + 1 : ℕ) : ℝ) * polarLen k)
    (hdt : |t' - t| ≤ polarLen k) :
    (r' : ℂ) * Complex.exp (2 * Real.pi * t' * Complex.I) ∈
      ⋃ b ∈ S_in, polarBox b.1 b.2 := by
  have hLpos : 0 < polarLen k := polarLen_pos k
  have hpow : ((2 ^ k : ℕ) : ℝ) * polarLen k = 1 := by
    simp only [polarLen_def]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have h_add1 : ∀ s : ℝ,
      Complex.exp (2 * Real.pi * (s + 1 : ℝ) * Complex.I) =
        Complex.exp (2 * Real.pi * s * Complex.I) := fun s ↦ by
    have heq : (2 : ℂ) * Real.pi * ((s + 1 : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * s * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [heq, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h_sub1 : ∀ s : ℝ,
      Complex.exp (2 * Real.pi * (s - 1 : ℝ) * Complex.I) =
        Complex.exp (2 * Real.pi * s * Complex.I) := fun s ↦ by
    simpa using (h_add1 (s - 1)).symm
  by_cases hmid : (j : ℝ) * polarLen k ≤ t' ∧ t' ≤ ((j + 1 : ℕ) : ℝ) * polarLen k
  · exact Set.mem_biUnion h0 ⟨r', t', hr1, hr2, hmid.1, hmid.2, rfl⟩
  · by_cases hlt : t' < (j : ℝ) * polarLen k
    · refine Set.mem_biUnion hL ?_
      by_cases hj0 : j = 0
      · have hnbr : polarLeftNbr k j = 2 ^ k - 1 := by
          subst hj0; exact polarLeftNbr_zero k
        rw [hnbr]
        refine ⟨r', t' + 1, hr1, hr2, ?_, ?_, by rw [h_add1]⟩
        · have hcast : ((2 ^ k - 1 : ℕ) : ℝ) * polarLen k = 1 - polarLen k := by
            have h1 : ((2 ^ k - 1 : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.one_le_two_pow)]; simp
            rw [h1, sub_mul, one_mul, hpow]
          rw [hcast]
          have h1 := (abs_le.mp hdt).1
          rw [hj0] at ht1; simp only [Nat.cast_zero, zero_mul] at ht1
          linarith
        · have hcast : ((2 ^ k - 1 + 1 : ℕ) : ℝ) * polarLen k = 1 := by
            have h1 : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
            rw [h1, hpow]
          rw [hcast]
          rw [hj0] at hlt; simp only [Nat.cast_zero, zero_mul] at hlt
          linarith
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hnbr : polarLeftNbr k j = j - 1 := polarLeftNbr_of_pos hj1 hj
        rw [hnbr]
        refine ⟨r', t', hr1, hr2, ?_, ?_, rfl⟩
        · have hcast : ((j - 1 : ℕ) : ℝ) * polarLen k = (j : ℝ) * polarLen k - polarLen k := by
            rw [Nat.cast_sub hj1]; push_cast; ring
          rw [hcast]
          have h1 := (abs_le.mp hdt).1
          linarith
        · have h1 : j - 1 + 1 = j := by omega
          rw [h1]; exact hlt.le
    · have hgt : ((j + 1 : ℕ) : ℝ) * polarLen k < t' := by
        push Not at hlt; by_contra hle; exact hmid ⟨hlt, not_lt.mp hle⟩
      refine Set.mem_biUnion hR ?_
      by_cases hjtop : j + 1 = 2 ^ k
      · have hnbr : polarRightNbr k j = 0 := polarRightNbr_of_add_one_eq hjtop
        rw [hnbr]
        refine ⟨r', t' - 1, hr1, hr2, ?_, ?_, by rw [h_sub1]⟩
        · simp only [Nat.cast_zero, zero_mul]
          rw [hjtop, hpow] at hgt; linarith
        · simp only [zero_add, Nat.cast_one, one_mul]
          have h2 := (abs_le.mp hdt).2
          rw [hjtop, hpow] at ht2; linarith
      · have hnbr : polarRightNbr k j = j + 1 := polarRightNbr_of_add_one_lt (by omega)
        rw [hnbr]
        refine ⟨r', t', hr1, hr2, hgt.le, ?_, rfl⟩
        have h2 := (abs_le.mp hdt).2
        push_cast at ht2 ⊢; linarith

/-- **Topological Frontier Inclusion**: the frontier of the union of all `IN` polar boxes is
completely covered by the union of the combinatorial boundary boxes `IsPolarBdry`. -/
public theorem frontier_biUnion_polarIn_subset_polarBdry (B : ℂ → ℂ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {K_max : ℕ} (hK : 3 ≤ K_max)
    (hbig : ∀ z ∈ ball (0 : ℂ) 1, 1 - polarLen K_max ≤ ‖z‖ → ε ≤ ‖B z‖)
    {S_in S_bdry : Finset (ℕ × ℕ)}
    (hSin : ∀ b, b ∈ S_in ↔ b ∈ polarGrid K_max ∧ PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 b.2)
    (hSbdry : ∀ b, b ∈ S_bdry ↔ b ∈ polarGrid K_max ∧ IsPolarBdry B ε (ε ^ (200000 : ℕ)) b) :
    frontier (⋃ b ∈ S_in, polarBox b.1 b.2) ⊆ ⋃ b ∈ S_bdry, polarBox b.1 b.2 := by
  classical
  have heps_le : ε ^ (200000 : ℕ) ≤ ε := by
    have h1 : ε ^ (200000 : ℕ) = ε * ε ^ (199999 : ℕ) := by rw [← pow_succ']
    have h2 : ε ^ (199999 : ℕ) ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    nlinarith
  have hSin_eq :
      S_in = (polarGrid K_max).filter (fun b ↦ PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 b.2) := by
    ext b; rw [Finset.mem_filter, hSin]
  have hSbdry_eq :
      S_bdry = (polarGrid K_max).filter (fun b ↦ IsPolarBdry B ε (ε ^ (200000 : ℕ)) b) := by
    ext b; rw [Finset.mem_filter, hSbdry]
  subst hSin_eq hSbdry_eq
  set S_in := (polarGrid K_max).filter (fun b ↦ PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 b.2)
  set S_bdry := (polarGrid K_max).filter (fun b ↦ IsPolarBdry B ε (ε ^ (200000 : ℕ)) b)
  set K_in : Set ℂ := ⋃ b ∈ S_in, polarBox b.1 b.2
  have hK_closed : IsClosed K_in :=
    (S_in.isCompact_biUnion fun b _ ↦ isCompact_polarBox b.1 b.2).isClosed
  have hmem_Sin :
      ∀ {k j : ℕ}, j < 2 ^ k → PolarIsIn B ε (ε ^ (200000 : ℕ)) k j → (k, j) ∈ S_in := by
    intro k j hj hin
    have hk3 : 3 ≤ k := polarIsIn_imp_level_ge hin
    have hklt : k < K_max := by
      by_contra hge
      exact polarIsIn_false_of_ge_Kmax heps_le hK hbig (not_lt.mp hge) hin
    exact Finset.mem_filter.mpr ⟨mem_polarGrid_iff.mpr ⟨hk3, hklt, hj⟩, hin⟩
  intro z hz_fr
  by_contra hz_not_bdry
  have hz_K : z ∈ K_in := by rw [← hK_closed.closure_eq]; exact hz_fr.1
  -- Every `b ∈ S_in` containing `z` is NOT in `S_bdry`, so all its 6 neighbors lie in `S_in`.
  have hno_bdry : ∀ b ∈ S_in, z ∈ polarBox b.1 b.2 →
      4 ≤ b.1 ∧
        (b.1 - 1, b.2 / 2) ∈ S_in ∧
        (b.1 + 1, 2 * b.2) ∈ S_in ∧
        (b.1 + 1, 2 * b.2 + 1) ∈ S_in ∧
        (b.1, polarLeftNbr b.1 b.2) ∈ S_in ∧
        (b.1, polarRightNbr b.1 b.2) ∈ S_in := by
    intro b hb hzb
    have hbg := mem_polarGrid_iff.mp (Finset.mem_filter.mp hb).1
    have hbin : PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 b.2 := (Finset.mem_filter.mp hb).2
    have hnot : ¬ IsPolarBdry B ε (ε ^ (200000 : ℕ)) b := fun hbd ↦
      hz_not_bdry (Set.mem_biUnion (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, hbd⟩) hzb)
    have hdisj : ¬ (b.1 = 3 ∨
        (4 ≤ b.1 ∧ ¬ PolarIsIn B ε (ε ^ (200000 : ℕ)) (b.1 - 1) (b.2 / 2)) ∨
        ¬ PolarIsIn B ε (ε ^ (200000 : ℕ)) (b.1 + 1) (2 * b.2) ∨
        ¬ PolarIsIn B ε (ε ^ (200000 : ℕ)) (b.1 + 1) (2 * b.2 + 1) ∨
        ¬ PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 (polarLeftNbr b.1 b.2) ∨
        ¬ PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 (polarRightNbr b.1 b.2)) := fun h ↦ hnot ⟨hbin, h⟩
    push Not at hdisj
    have hb4 : 4 ≤ b.1 := by omega
    have hpar_in : PolarIsIn B ε (ε ^ (200000 : ℕ)) (b.1 - 1) (b.2 / 2) := hdisj.2.1 hb4
    have hc1_in : PolarIsIn B ε (ε ^ (200000 : ℕ)) (b.1 + 1) (2 * b.2) := hdisj.2.2.1
    have hc2_in : PolarIsIn B ε (ε ^ (200000 : ℕ)) (b.1 + 1) (2 * b.2 + 1) := hdisj.2.2.2.1
    have hL_in : PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 (polarLeftNbr b.1 b.2) := hdisj.2.2.2.2.1
    have hR_in : PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 (polarRightNbr b.1 b.2) := hdisj.2.2.2.2.2
    refine ⟨hb4, hmem_Sin ?_ hpar_in, hmem_Sin ?_ hc1_in, hmem_Sin ?_ hc2_in,
      hmem_Sin (polarLeftNbr_lt _ _) hL_in, hmem_Sin (polarRightNbr_lt _ _) hR_in⟩
    · have hpow : 2 ^ b.1 = 2 ^ (b.1 - 1) * 2 := by
        rw [← pow_succ]; congr 1; omega
      exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by rw [← hpow]; exact hbg.2.2)
    · rw [pow_succ]; omega
    · rw [pow_succ]; omega
  -- Pick `b ∈ S_in` with `z ∈ polarBox b.1 b.2` and show `z ∈ interior K_in`.
  rcases Set.mem_iUnion₂.mp hz_K with ⟨b, hb_in, hzb⟩
  have hbg := mem_polarGrid_iff.mp (Finset.mem_filter.mp hb_in).1
  have hnbr := hno_bdry b hb_in hzb
  rcases hzb with ⟨r, t, hr1, hr2, ht1, ht2, rfl⟩
  set L := polarLen b.1
  have hL_pos : 0 < L := polarLen_pos b.1
  have hL_le : L ≤ 1 / 8 := polarLen_le_one_eighth hbg.1
  have hr_ge : 7 / 8 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  -- Choose a small polar window `(r - δ, r + δ) × (t - δ, t + δ)` completely inside `K_in`.
  let δ₁ : ℝ := if r = 1 - L then polarLen (b.1 + 2) else min (polarLen (b.1 + 2)) (r - (1 - L))
  let δ₂ : ℝ := if r = 1 - polarLen (b.1 + 1) then polarLen (b.1 + 2)
    else min (polarLen (b.1 + 2)) ((1 - polarLen (b.1 + 1)) - r)
  set δ : ℝ := min δ₁ δ₂
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with h
    · exact polarLen_pos _
    · exact lt_min (polarLen_pos _) (sub_pos.mpr (lt_of_le_of_ne hr1 (Ne.symm h)))
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with h
    · exact polarLen_pos _
    · exact lt_min (polarLen_pos _) (sub_pos.mpr (lt_of_le_of_ne hr2 h))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hδ_le_Lk2 : δ ≤ polarLen (b.1 + 2) := by
    have h1 : δ₁ ≤ polarLen (b.1 + 2) := by
      dsimp [δ₁]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
    exact le_trans (min_le_left _ _) h1
  have hLk2_eq : polarLen (b.1 + 2) = L / 4 := by
    rw [polarLen_succ, polarLen_succ]; ring
  have hwin : ∀ r' t' : ℝ, |r' - r| < δ → |t' - t| < δ →
      (r' : ℂ) * Complex.exp (2 * Real.pi * t' * Complex.I) ∈ K_in := by
    intro r' t' hdr hdt
    by_cases hmid : 1 - L ≤ r' ∧ r' ≤ 1 - polarLen (b.1 + 1)
    · exact mem_biUnion_three_polarBoxes hbg.2.2 hb_in hnbr.2.2.2.2.1 hnbr.2.2.2.2.2
        hmid.1 hmid.2 ht1 ht2 (le_trans hdt.le (by linarith))
    · by_cases hlo : r' < 1 - L
      · have hr_eq : r = 1 - L := by
          by_contra hne
          have h1 : δ ≤ r - (1 - L) := by
            have : δ₁ ≤ r - (1 - L) := by dsimp [δ₁]; simp [hne]
            exact le_trans (min_le_left _ _) this
          linarith [(abs_lt.mp hdr).1]
        let p : ℕ × ℕ := (b.1 - 1, b.2 / 2)
        have hp_in : p ∈ S_in := hnbr.2.1
        have hpg := mem_polarGrid_iff.mp (Finset.mem_filter.mp hp_in).1
        have hdesc_bp : IsDesc b p := isDesc_parent (by omega)
        have hint_bp := isDesc_interval_subset hdesc_bp
        have hzp : (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) ∈ polarBox p.1 p.2 := by
          refine ⟨r, t, ?_, ?_, le_trans hint_bp.1 ht1, le_trans ht2 hint_bp.2, rfl⟩
          · have h1 : polarLen p.1 = 2 * L := by
              dsimp [p]; rw [polarLen_eq_pow_mul (a := b.1 - 1) (b := b.1) (by omega)]
              have : b.1 - (b.1 - 1) = 1 := by omega
              rw [this, pow_one]
            linarith
          · have h1 : p.1 + 1 = b.1 := by dsimp [p]; omega
            rw [h1]; exact hr_eq.le
        have hpnbr := hno_bdry p hp_in hzp
        have hr'_lo : 1 - polarLen p.1 ≤ r' := by
          have h1 : polarLen p.1 = 2 * L := by
            dsimp [p]; rw [polarLen_eq_pow_mul (a := b.1 - 1) (b := b.1) (by omega)]
            have : b.1 - (b.1 - 1) = 1 := by omega
            rw [this, pow_one]
          linarith [(abs_lt.mp hdr).1]
        have hr'_hi : r' ≤ 1 - polarLen (p.1 + 1) := by
          have h1 : p.1 + 1 = b.1 := by dsimp [p]; omega
          rw [h1]; exact hlo.le
        have hdt_p : |t' - t| ≤ polarLen p.1 := by
          have h1 : polarLen p.1 = 2 * L := by
            dsimp [p]; rw [polarLen_eq_pow_mul (a := b.1 - 1) (b := b.1) (by omega)]
            have : b.1 - (b.1 - 1) = 1 := by omega
            rw [this, pow_one]
          linarith
        exact mem_biUnion_three_polarBoxes hpg.2.2 hp_in hpnbr.2.2.2.2.1 hpnbr.2.2.2.2.2
          hr'_lo hr'_hi (le_trans hint_bp.1 ht1) (le_trans ht2 hint_bp.2) hdt_p
      · have hhi : 1 - polarLen (b.1 + 1) < r' := by
          push Not at hlo; by_contra hle; exact hmid ⟨hlo, not_lt.mp hle⟩
        have hr_eq : r = 1 - polarLen (b.1 + 1) := by
          by_contra hne
          have h1 : δ ≤ (1 - polarLen (b.1 + 1)) - r := by
            have : δ₂ ≤ (1 - polarLen (b.1 + 1)) - r := by
              dsimp [δ₂]; simp [hne]
            exact le_trans (min_le_right _ _) this
          linarith [(abs_lt.mp hdr).2]
        have hch_ex : ∃ c : ℕ × ℕ, c ∈ S_in ∧ c.1 = b.1 + 1 ∧
            (c.2 : ℝ) * polarLen c.1 ≤ t ∧ t ≤ ((c.2 + 1 : ℕ) : ℝ) * polarLen c.1 := by
          by_cases hhalf : t ≤ ((2 * b.2 + 1 : ℕ) : ℝ) * polarLen (b.1 + 1)
          · refine ⟨(b.1 + 1, 2 * b.2), hnbr.2.2.1, rfl, ?_, hhalf⟩
            rw [polarLen_succ]; push_cast at ht1 ⊢; linarith
          · push Not at hhalf
            refine ⟨(b.1 + 1, 2 * b.2 + 1), hnbr.2.2.2.1, rfl, hhalf.le, ?_⟩
            rw [polarLen_succ]; push_cast at ht2 ⊢; linarith
        rcases hch_ex with ⟨c, hc_in, hc1, hct1, hct2⟩
        have hcg := mem_polarGrid_iff.mp (Finset.mem_filter.mp hc_in).1
        have hzc : (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) ∈ polarBox c.1 c.2 := by
          refine ⟨r, t, ?_, ?_, hct1, hct2, rfl⟩
          · rw [hc1]; exact hr_eq.ge
          · rw [hc1, hr_eq, polarLen_succ]; linarith [polarLen_pos (b.1 + 1)]
        have hcnbr := hno_bdry c hc_in hzc
        have hr'_hi : r' ≤ 1 - polarLen (c.1 + 1) := by
          rw [hc1, polarLen_succ]; rw [hr_eq] at hdr
          linarith [(abs_lt.mp hdr).2, hδ_le_Lk2, hLk2_eq, polarLen_succ b.1]
        have hdt_c : |t' - t| ≤ polarLen c.1 := by
          rw [hc1, polarLen_succ]; linarith
        exact mem_biUnion_three_polarBoxes hcg.2.2 hc_in hcnbr.2.2.2.2.1 hcnbr.2.2.2.2.2
          (by rw [hc1]; exact hhi.le) hr'_hi hct1 hct2 hdt_c
  -- Convert the polar window into an open ball around `z` contained in `K_in`.
  have hball_sub : ball ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)) (δ / 2) ⊆ K_in := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    set z₀ : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)
    have hz₀_norm : ‖z₀‖ = r := norm_polarBox_eq hr_pos.le
    have hz₀_ne : z₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hz₀_norm; linarith
    have hdr : |‖w‖ - r| < δ := by
      have h1 : |‖w‖ - ‖z₀‖| ≤ ‖w - z₀‖ := abs_norm_sub_norm_le w z₀
      rw [hz₀_norm] at h1; linarith
    set u : ℂ := w / z₀
    have hu_sub : ‖u - 1‖ < δ / (7 / 4) := by
      have heq : u - 1 = (w - z₀) / z₀ := by dsimp [u]; field_simp [hz₀_ne]
      rw [heq, norm_div, hz₀_norm]
      calc ‖w - z₀‖ / r < (δ / 2) / r := div_lt_div_of_pos_right hw hr_pos
        _ ≤ (δ / 2) / (7 / 8) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hr_ge
        _ = δ / (7 / 4) := by ring
    have hδ_le_132 : δ ≤ 1 / 32 := by linarith
    have hu_re_pos : 0 < u.re := by
      have h1 : |u.re - 1| ≤ ‖u - 1‖ := by simpa using Complex.abs_re_le_norm (u - 1)
      linarith [(abs_le.mp h1).1]
    have hu_im : |u.im| < δ / (7 / 4) :=
      (by simpa using Complex.abs_im_le_norm (u - 1) : |u.im| ≤ ‖u - 1‖).trans_lt hu_sub
    have hu_norm_ge : 1 / 2 ≤ ‖u‖ := by
      have h1 : 1 - ‖u‖ ≤ ‖u - 1‖ := by
        calc 1 - ‖u‖ = ‖(1 : ℂ)‖ - ‖u‖ := by simp
          _ ≤ ‖(1 : ℂ) - u‖ := norm_sub_norm_le _ _
          _ = ‖u - 1‖ := norm_sub_rev _ _
      linarith
    have harg_lt : |Complex.arg u| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_re_pos)
    have hsin_le : |Real.sin (Complex.arg u)| ≤ δ / (7 / 8) := by
      rw [Complex.sin_arg, abs_div, abs_of_nonneg (norm_nonneg u)]
      calc |u.im| / ‖u‖ ≤ (δ / (7 / 4)) / (1 / 2) :=
            div_le_div₀ (by positivity) hu_im.le (by norm_num) hu_norm_ge
        _ = δ / (7 / 8) := by ring
    have hdt : |Complex.arg u / (2 * Real.pi)| < δ := by
      have hj := Real.mul_abs_le_abs_sin harg_lt.le
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have h1 : |Complex.arg u| ≤ (Real.pi / 2) * (δ / (7 / 8)) := by
        have hmul := mul_le_mul_of_nonneg_left (hj.trans hsin_le) (by positivity : 0 ≤ Real.pi / 2)
        have hcancel : Real.pi / 2 * (2 / Real.pi * |Complex.arg u|) = |Complex.arg u| := by
          field_simp [Real.pi_ne_zero]
        linarith
      rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    have hw_eq : w = (‖w‖ : ℂ) *
        Complex.exp (2 * Real.pi * ((t + Complex.arg u / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
      have h1 : w = u * z₀ := by dsimp [u]; field_simp [hz₀_ne]
      have h2 : u = (‖u‖ : ℂ) * Complex.exp (Complex.arg u * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I u).symm
      have h3 : ‖w‖ = ‖u‖ * r := by
        dsimp [u]; rw [norm_div, hz₀_norm, div_mul_cancel₀ _ hr_pos.ne']
      have hexp : Complex.exp (Complex.arg u * Complex.I) *
            Complex.exp (2 * Real.pi * t * Complex.I) =
          Complex.exp (2 * Real.pi *
            ((t + Complex.arg u / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        push_cast; field_simp [hpi]; ring
      calc w = u * z₀ := h1
        _ = ((‖u‖ : ℂ) * Complex.exp (Complex.arg u * Complex.I)) *
              ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)) := congrArg (· * z₀) h2
        _ = ((‖u‖ * r : ℝ) : ℂ) * (Complex.exp (Complex.arg u * Complex.I) *
              Complex.exp (2 * Real.pi * t * Complex.I)) := by push_cast; ring
        _ = (‖w‖ : ℂ) * Complex.exp (2 * Real.pi *
              ((t + Complex.arg u / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by rw [← h3, hexp]
    rw [hw_eq]
    exact hwin ‖w‖ (t + Complex.arg u / (2 * Real.pi)) hdr (by simpa using hdt)
  have hz_int : (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) ∈ interior K_in :=
    mem_interior.mpr ⟨ball _ (δ / 2), hball_sub, isOpen_ball, mem_ball_self (by positivity)⟩
  exact hz_fr.2 hz_int

end PolarFrontier

/-! ### 4. Holomorphic Area Mean Value and Mixed-Box Carleson Bound -/

section PolarMixed

/-- **Holomorphic Area Mean Value Inequality**: for `g` holomorphic on `ball w R'` (`0 < R < R'`),
`π R² ‖g w‖² ≤ ∫ z in ball w R, ‖g z‖²`. -/
public theorem holomorphic_area_mean_value {g : ℂ → ℂ} {w : ℂ} {R R' : ℝ}
    (hR : 0 < R) (hRR' : R < R') (hg : DifferentiableOn ℂ g (ball w R')) :
    Real.pi * R ^ 2 * ‖g w‖ ^ 2 ≤ ∫ z in ball w R, ‖g z‖ ^ 2 := by
  have hcircle_sq : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      2 * Real.pi * ‖g w‖ ^ 2 ≤ ∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap w ρ θ)‖ ^ 2 := by
    intro ρ hρ0 hρR
    have hdiff_cl : DiffContOnCl ℂ g (ball w |ρ|) := by
      rw [abs_of_pos hρ0]
      have hsub : closedBall w ρ ⊆ ball w R' := closedBall_subset_ball (hρR.trans hRR')
      exact ⟨hg.mono (ball_subset_closedBall.trans hsub),
        by rw [closure_ball w hρ0.ne']; exact hg.continuousOn.mono hsub⟩
    have havg : Real.circleAverage g w ρ = g w := hdiff_cl.circleAverage
    have hper : (fun θ : ℝ ↦ g (circleMap w ρ θ)).Periodic (2 * Real.pi) := by
      intro θ; dsimp only; congr 1
      simp only [circleMap, add_right_inj, mul_eq_mul_left_iff]
      left; push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hshift : ∫ θ in (-Real.pi)..Real.pi, g (circleMap w ρ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap w ρ θ) := by
      have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] using h1
    have hcont_g : Continuous (fun θ : ℝ ↦ g (circleMap w ρ θ)) := by
      refine hg.continuousOn.comp_continuous (continuous_circleMap w ρ) fun θ ↦ ?_
      exact closedBall_subset_ball (hρR.trans hRR')
        (sphere_subset_closedBall (circleMap_mem_sphere w hρ0.le θ))
    have hnorm_le : 2 * Real.pi * ‖g w‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap w ρ θ)‖ := by
      rw [← havg, Real.circleAverage_def, ← hshift, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)),
        ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_mul]
      exact intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
    have hquad : ∫ θ in (-Real.pi)..Real.pi,
          (2 * ‖g w‖ * ‖g (circleMap w ρ θ)‖ - ‖g w‖ ^ 2) ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap w ρ θ)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (((hcont_g.norm.const_mul (2 * ‖g w‖)).sub continuous_const).intervalIntegrable _ _)
        ((hcont_g.norm.pow 2).intervalIntegrable _ _) fun θ _ ↦ ?_
      nlinarith [sq_nonneg (‖g (circleMap w ρ θ)‖ - ‖g w‖)]
    rw [intervalIntegral.integral_sub
        ((hcont_g.norm.const_mul (2 * ‖g w‖)).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi - -Real.pi = 2 * Real.pi by ring] at hquad
    nlinarith [norm_nonneg (g w), Real.pi_pos]
  -- Translate to origin and apply `Complex.integral_comp_polarCoord_symm`.
  let F : ℂ → ℝ := (ball (0 : ℂ) R).indicator (fun z ↦ ‖g (w + z)‖ ^ 2)
  have hshift_ball : ∫ z in ball w R, ‖g z‖ ^ 2 = ∫ z, F z := by
    rw [← integral_indicator measurableSet_ball]
    symm
    have h1 := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun z : ℂ ↦ (ball w R).indicator (fun u ↦ ‖g u‖ ^ 2) z) w
    rw [← h1]
    congr 1; ext z; dsimp [F]
    by_cases hz : z ∈ ball (0 : ℂ) R
    · have hwz : w + z ∈ ball w R := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_mem hz, indicator_of_mem hwz]
    · have hwz : w + z ∉ ball w R := by simpa [mem_ball, dist_eq_norm] using hz
      rw [indicator_of_notMem hz, indicator_of_notMem hwz]
  rw [hshift_ball, ← Complex.integral_comp_polarCoord_symm F]
  set Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  have hQ_sub : Q ⊆ polarCoord.target := Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  have hQ_zero : ∀ p ∈ polarCoord.target, p ∉ Q → p.1 • F (Complex.polarCoord.symm p) = 0 := by
    intro p hp hpQ
    have hge : R ≤ p.1 := by
      by_contra hlt
      exact hpQ ⟨⟨hp.1, not_le.mp hlt⟩, hp.2⟩
    have hnot : Complex.polarCoord.symm p ∉ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      exact not_lt.mpr hge
    dsimp only [F]; rw [indicator_of_notMem hnot, smul_zero]
  have hQ_meas : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_Ioo
  have hT_meas : MeasurableSet polarCoord.target := measurableSet_Ioi.prod measurableSet_Ioo
  have heq_Q : ∫ p in polarCoord.target, p.1 • F (Complex.polarCoord.symm p) =
      ∫ p in Q, p.1 * ‖g (w + Complex.polarCoord.symm p)‖ ^ 2 := by
    rw [← integral_indicator hT_meas, ← integral_indicator hQ_meas]
    congr 1; ext p
    by_cases hpQ : p ∈ Q
    · have hpT : p ∈ polarCoord.target := hQ_sub hpQ
      have hmem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hpQ.1.1]; exact hpQ.1.2
      rw [indicator_of_mem hpT, indicator_of_mem hpQ]
      dsimp only [F]; rw [indicator_of_mem hmem, smul_eq_mul]
    · rw [indicator_of_notMem hpQ]
      by_cases hpT : p ∈ polarCoord.target
      · rw [indicator_of_mem hpT]; exact hQ_zero p hpT hpQ
      · rw [indicator_of_notMem hpT]
  rw [heq_Q]
  have hcont_Q : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * ‖g (w + Complex.polarCoord.symm p)‖ ^ 2)
      (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) := by
    have hg_comp : ContinuousOn (fun p : ℝ × ℝ ↦ g (w + Complex.polarCoord.symm p))
        (Icc (0 : ℝ) R ×ˢ Icc (-Real.pi) Real.pi) := by
      have hpc : Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
        have hEq : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) =
            fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
          funext Complex.polarCoord_symm_apply
        rw [hEq]; fun_prop
      refine hg.continuousOn.comp (continuousOn_const.add hpc.continuousOn) fun p hp ↦ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
        abs_of_nonneg hp.1.1]
      exact lt_of_le_of_lt hp.1.2 hRR'
    exact continuousOn_fst.mul (hg_comp.norm.pow 2)
  have hint_Q : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * ‖g (w + Complex.polarCoord.symm p)‖ ^ 2) Q :=
    (hcont_Q.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hmap_eq : ∀ ρ θ : ℝ, w + Complex.polarCoord.symm (ρ, θ) = circleMap w ρ θ := by
    intro ρ θ
    rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  have hprod_eq : ∫ p in Q, p.1 * ‖g (w + Complex.polarCoord.symm p)‖ ^ 2 =
      ∫ ρ in Ioo (0 : ℝ) R, ∫ θ in Ioo (-Real.pi) Real.pi,
        ρ * ‖g (circleMap w ρ θ)‖ ^ 2 := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
    rw [hvol, setIntegral_prod _ (by simpa [hvol] using hint_Q)]
    refine setIntegral_congr_fun measurableSet_Ioo fun ρ _ ↦ ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [hmap_eq]
  rw [hprod_eq]
  have hlhs : Real.pi * R ^ 2 * ‖g w‖ ^ 2 =
      ∫ ρ in Ioo (0 : ℝ) R, ρ * (2 * Real.pi * ‖g w‖ ^ 2) := by
    have hftc : ∫ ρ in (0 : ℝ)..R, ρ = R ^ 2 / 2 := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ x ^ 2 / 2)
        (f' := fun x ↦ x) (a := 0) (b := R)
        (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x).div_const 2)
        (continuous_id.intervalIntegrable _ _)
      simpa using h1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_mul_const, hftc]
    ring
  rw [hlhs]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun ρ hρ ↦ ?_
  · exact ((continuous_id.mul continuous_const).continuousOn.integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  · have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod _ _
    have h1 : IntegrableOn (fun ρ : ℝ ↦ ∫ θ in Ioo (-Real.pi) Real.pi,
        ρ * ‖g (w + Complex.polarCoord.symm (ρ, θ))‖ ^ 2) (Ioo (0 : ℝ) R) := by
      have hint' : Integrable (fun p : ℝ × ℝ ↦ p.1 * ‖g (w + Complex.polarCoord.symm p)‖ ^ 2)
          ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
        rw [Measure.prod_restrict, ← hvol]; exact hint_Q
      exact hint'.integral_prod_left
    refine h1.congr_fun (fun ρ _ ↦ ?_) measurableSet_Ioo
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [hmap_eq]
  · rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact mul_le_mul_of_nonneg_left (hcircle_sq ρ hρ.1 hρ.2) hρ.1.le

/-- Mixed `OUT` polar box: not `IN`, yet `‖B z‖ < ε ^ 200000 / 2` at some point of the box. -/
@[expose] public def IsPolarMixed (B : ℂ → ℂ) (ε : ℝ) (b : ℕ × ℕ) : Prop :=
  3 ≤ b.1 ∧ ¬ PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 b.2 ∧
    ∃ z ∈ polarBox b.1 b.2, ‖B z‖ < ε ^ (200000 : ℕ) / 2

/-- Derivative lower bound inside any mixed polar box via 1D radial + angular MVT. -/
private theorem exists_deriv_ge_on_polarMixed (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {b : ℕ × ℕ} (hmix : IsPolarMixed (blaschkeProduct u A) ε b) :
    ∃ w ∈ polarBox b.1 b.2,
      ε ^ (200000 : ℕ) / (32 * polarLen b.1) ≤ ‖deriv (blaschkeProduct u A) w‖ := by
  set B := blaschkeProduct u A
  set ε₁ := ε ^ (200000 : ℕ)
  set L := polarLen b.1
  have hL_pos : 0 < L := polarLen_pos b.1
  have hL_le : L ≤ 1 / 8 := polarLen_le_one_eighth hmix.1
  have heps_le : ε₁ ≤ ε := by
    have h1 : ε ^ (200000 : ℕ) = ε * ε ^ (199999 : ℕ) := by rw [← pow_succ']
    have h2 : ε ^ (199999 : ℕ) ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    nlinarith
  obtain ⟨z₁, hz₁_mem, hz₁_lt⟩ := hmix.2.2
  obtain ⟨z₂, hz₂_mem, hz₂_ge⟩ := not_polarIsIn_imp_exists_ge heps_le hmix.1 hmix.2.1
  obtain ⟨R₀, hR₀, hB_diff⟩ := exists_radius_differentiableOn_blaschkeProduct u A hA
  have hB_diff1 : DifferentiableOn ℂ B (ball (0 : ℂ) 1) :=
    hB_diff.mono (ball_subset_ball hR₀.le)
  have hdB_cont : ContinuousOn (fun z ↦ ‖deriv B z‖) (polarBox b.1 b.2) :=
    ((hB_diff1.deriv isOpen_ball).continuousOn.mono (polarBox_subset_ball hmix.1)).norm
  have hbox_ne : (polarBox b.1 b.2).Nonempty := ⟨z₁, hz₁_mem⟩
  obtain ⟨w, hw_mem, hw_max⟩ := (isCompact_polarBox b.1 b.2).exists_isMaxOn hbox_ne hdB_cont
  refine ⟨w, hw_mem, ?_⟩
  set M := ‖deriv B w‖
  rcases hz₁_mem with ⟨r₁, t₁, hr₁1, hr₁2, ht₁1, ht₁2, rfl⟩
  rcases hz₂_mem with ⟨r₂, t₂, hr₂1, hr₂2, ht₂1, ht₂2, rfl⟩
  set z_mid : ℂ := (r₁ : ℂ) * Complex.exp (2 * Real.pi * t₂ * Complex.I)
  have hdiff_ge : ε₁ / 2 ≤ ‖(B ((r₂ : ℂ) * Complex.exp (2 * Real.pi * t₂ * Complex.I)) -
      B z_mid)‖ + ‖B z_mid - B ((r₁ : ℂ) * Complex.exp (2 * Real.pi * t₁ * Complex.I))‖ := by
    have h1 : ε₁ / 2 ≤ ‖B ((r₂ : ℂ) * Complex.exp (2 * Real.pi * t₂ * Complex.I)) -
        B ((r₁ : ℂ) * Complex.exp (2 * Real.pi * t₁ * Complex.I))‖ := by
      have := norm_sub_norm_le
        (B ((r₂ : ℂ) * Complex.exp (2 * Real.pi * t₂ * Complex.I)))
        (B ((r₁ : ℂ) * Complex.exp (2 * Real.pi * t₁ * Complex.I)))
      linarith
    have h2 := norm_add_le
      (B ((r₂ : ℂ) * Complex.exp (2 * Real.pi * t₂ * Complex.I)) - B z_mid)
      (B z_mid - B ((r₁ : ℂ) * Complex.exp (2 * Real.pi * t₁ * Complex.I)))
    have h3 : (B ((r₂ : ℂ) * Complex.exp (2 * Real.pi * t₂ * Complex.I)) - B z_mid) +
        (B z_mid - B ((r₁ : ℂ) * Complex.exp (2 * Real.pi * t₁ * Complex.I))) =
        B ((r₂ : ℂ) * Complex.exp (2 * Real.pi * t₂ * Complex.I)) -
          B ((r₁ : ℂ) * Complex.exp (2 * Real.pi * t₁ * Complex.I)) := by ring
    rw [h3] at h2; linarith
  -- Radial MVT bound: `‖B(r₂ e^{2πit₂}) - B(r₁ e^{2πit₂})‖ ≤ M * L`.
  have hrad_le : ‖B ((r₂ : ℂ) * Complex.exp (2 * Real.pi * t₂ * Complex.I)) - B z_mid‖ ≤
      M * L := by
    let γ : ℝ → ℂ := fun s ↦ (s : ℂ) * Complex.exp (2 * Real.pi * t₂ * Complex.I)
    let I : Set ℝ := Icc (1 - L) (1 - polarLen (b.1 + 1))
    have hγ_mem : ∀ s ∈ I, γ s ∈ polarBox b.1 b.2 := fun s hs ↦
      ⟨s, t₂, hs.1, hs.2, ht₂1, ht₂2, rfl⟩
    have hderiv_le : ∀ s ∈ I, ‖deriv (B ∘ γ) s‖ ≤ M := by
      intro s hs
      have hγ_d : HasDerivAt γ (Complex.exp (2 * Real.pi * t₂ * Complex.I)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
          (Complex.exp (2 * Real.pi * t₂ * Complex.I))
      have hB_d : HasDerivAt B (deriv B (γ s)) (γ s) :=
        ((hB_diff1 (γ s) (polarBox_subset_ball hmix.1 (hγ_mem s hs))).differentiableAt
          (isOpen_ball.mem_nhds (polarBox_subset_ball hmix.1 (hγ_mem s hs)))).hasDerivAt
      have hcomp : HasDerivAt (B ∘ γ) (Complex.exp (2 * Real.pi * t₂ * Complex.I) *
          deriv B (γ s)) s := hB_d.scomp s hγ_d
      rw [hcomp.deriv, norm_mul,
        show (2 : ℂ) * Real.pi * t₂ * Complex.I = ((2 * Real.pi * t₂ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hw_max (hγ_mem s hs)
    have hdiff_at : ∀ s ∈ I, DifferentiableAt ℝ (B ∘ γ) s := by
      intro s hs
      have hγ_d : HasDerivAt γ (Complex.exp (2 * Real.pi * t₂ * Complex.I)) s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const _
      have hB_d : DifferentiableAt ℂ B (γ s) :=
        (hB_diff1 (γ s) (polarBox_subset_ball hmix.1 (hγ_mem s hs))).differentiableAt
          (isOpen_ball.mem_nhds (polarBox_subset_ball hmix.1 (hγ_mem s hs)))
      exact (hB_d.restrictScalars ℝ).comp s hγ_d.differentiableAt
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_at hderiv_le
      (convex_Icc _ _) ⟨hr₁1, hr₁2⟩ ⟨hr₂1, hr₂2⟩
    have hdist : ‖r₂ - r₁‖ ≤ L := by
      rw [Real.norm_eq_abs, abs_le]
      rw [polarLen_succ] at hr₁2 hr₂2
      constructor <;> linarith [hr₁1, hr₁2, hr₂1, hr₂2, hL_pos]
    exact hmvt.trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
  -- Angular MVT bound: `‖B(r₁ e^{2πit₂}) - B(r₁ e^{2πit₁})‖ ≤ 7 * M * L`.
  have hang_le : ‖B z_mid - B ((r₁ : ℂ) * Complex.exp (2 * Real.pi * t₁ * Complex.I))‖ ≤
      7 * M * L := by
    let γ : ℝ → ℂ := fun s ↦ (r₁ : ℂ) * Complex.exp (2 * Real.pi * s * Complex.I)
    let I : Set ℝ := Icc ((b.2 : ℝ) * L) (((b.2 + 1 : ℕ) : ℝ) * L)
    have hγ_mem : ∀ s ∈ I, γ s ∈ polarBox b.1 b.2 := fun s hs ↦
      ⟨r₁, s, hr₁1, hr₁2, hs.1, hs.2, rfl⟩
    have hγ_d : ∀ s : ℝ, HasDerivAt γ
        ((r₁ : ℂ) * (Complex.exp (2 * Real.pi * s * Complex.I) * (2 * Real.pi * Complex.I))) s :=
      fun s ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ (2 * Real.pi : ℂ) * (x : ℂ) * Complex.I)
            (2 * Real.pi * Complex.I) s := by
          have h1 : HasDerivAt (fun x : ℝ ↦ ((x : ℂ) * (2 * Real.pi * Complex.I)))
              (2 * Real.pi * Complex.I) s := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
              (2 * Real.pi * Complex.I)
          exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
        exact (hlin.cexp).const_mul (r₁ : ℂ)
    have hdiff_at : ∀ s ∈ I, DifferentiableAt ℝ (B ∘ γ) s := by
      intro s hs
      have hB_d : DifferentiableAt ℂ B (γ s) :=
        (hB_diff1 (γ s) (polarBox_subset_ball hmix.1 (hγ_mem s hs))).differentiableAt
          (isOpen_ball.mem_nhds (polarBox_subset_ball hmix.1 (hγ_mem s hs)))
      exact (hB_d.restrictScalars ℝ).comp s (hγ_d s).differentiableAt
    have hderiv_le : ∀ s ∈ I, ‖deriv (B ∘ γ) s‖ ≤ 7 * M := by
      intro s hs
      have hB_d : HasDerivAt B (deriv B (γ s)) (γ s) :=
        ((hB_diff1 (γ s) (polarBox_subset_ball hmix.1 (hγ_mem s hs))).differentiableAt
          (isOpen_ball.mem_nhds (polarBox_subset_ball hmix.1 (hγ_mem s hs)))).hasDerivAt
      have hcomp := hB_d.scomp s (hγ_d s)
      rw [hcomp.deriv, smul_eq_mul, norm_mul, norm_mul, norm_mul]
      have hr₁_nn : 0 ≤ r₁ := by linarith
      have hr₁_le1 : r₁ ≤ 1 := by linarith [polarLen_pos (b.1 + 1)]
      have hnr₁ : ‖(r₁ : ℂ)‖ = r₁ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₁_nn]
      have hnexp : ‖Complex.exp (2 * Real.pi * s * Complex.I)‖ = 1 := by
        rw [show (2 : ℂ) * Real.pi * s * Complex.I = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hn2pi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
      rw [hnr₁, hnexp, one_mul, hn2pi]; rw [mul_comm (r₁ * (2 * Real.pi))]
      have hpi : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d2]
      have hM_ge : ‖deriv B (γ s)‖ ≤ M := hw_max (hγ_mem s hs)
      have h1 : r₁ * (2 * Real.pi) ≤ 7 := by nlinarith [Real.pi_pos]
      nlinarith [norm_nonneg (deriv B (γ s))]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_at hderiv_le
      (convex_Icc _ _) ⟨ht₁1, ht₁2⟩ ⟨ht₂1, ht₂2⟩
    have hdist : ‖t₂ - t₁‖ ≤ L := by
      rw [Real.norm_eq_abs, abs_le]
      push_cast at ht₁2 ht₂2
      constructor <;> linarith
    exact hmvt.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hcomb : ε₁ / 2 ≤ 8 * M * L := by linarith
  rw [div_le_iff₀ (by positivity : 0 < 32 * L)]
  nlinarith [norm_nonneg (deriv B w), hL_pos]

/-- Distance between normalized angles is bounded by `(1 / 3) * ‖z - w‖` when `‖z‖, ‖w‖ ≥ 3 / 4`. -/
public theorem dist_diskAngle_le_of_norm_ge {z w : ℂ} (hz : 3 / 4 ≤ ‖z‖) (hw : 3 / 4 ≤ ‖w‖) :
    dist (diskAngle z) (diskAngle w) ≤ (1 / 3 : ℝ) * ‖z - w‖ := by
  let u₁ : ℂ := (AddCircle.toCircle (diskAngle z) : ℂ)
  let u₂ : ℂ := (AddCircle.toCircle (diskAngle w) : ℂ)
  have hu₁ : ‖u₁‖ = 1 := Circle.norm_coe _
  have hu₂ : ‖u₂‖ = 1 := Circle.norm_coe _
  have hz_eq : z = (‖z‖ : ℂ) * u₁ := (norm_mul_toCircle_diskAngle z).symm
  have hw_eq : w = (‖w‖ : ℂ) * u₂ := (norm_mul_toCircle_diskAngle w).symm
  have hsq_id : ‖z - w‖ ^ 2 = (‖z‖ - ‖w‖) ^ 2 + ‖z‖ * ‖w‖ * ‖u₁ - u₂‖ ^ 2 := by
    have hnsq : ∀ c : ℂ, ‖c‖ ^ 2 = Complex.normSq c := fun c ↦ (Complex.normSq_eq_norm_sq c).symm
    have hre1 : Complex.normSq u₁ = 1 := by rw [← hnsq, hu₁, one_pow]
    have hre2 : Complex.normSq u₂ = 1 := by rw [← hnsq, hu₂, one_pow]
    rw [hnsq, hnsq]; conv_lhs => rw [hz_eq, hw_eq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at hre1 hre2 ⊢
    linear_combination (‖z‖ ^ 2 - ‖z‖ * ‖w‖) * hre1 + (‖w‖ ^ 2 - ‖z‖ * ‖w‖) * hre2
  have hu_le : ‖u₁ - u₂‖ ≤ (4 / 3 : ℝ) * ‖z - w‖ := by
    have hsq : (3 / 4 * ‖u₁ - u₂‖) ^ 2 ≤ ‖z - w‖ ^ 2 := by
      have hprod : (9 / 16 : ℝ) ≤ ‖z‖ * ‖w‖ := by nlinarith only [hz, hw]
      nlinarith only [hsq_id, hprod, sq_nonneg (‖z‖ - ‖w‖), sq_nonneg ‖u₁ - u₂‖]
    nlinarith only [hsq, norm_nonneg (u₁ - u₂), norm_nonneg (z - w)]
  have h4dist : 4 * dist (diskAngle z) (diskAngle w) ≤ ‖u₁ - u₂‖ := by
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (diskAngle z - diskAngle w)
    set x : ℝ := v - round v
    have hx_abs : |x| ≤ 1 / 2 := by simpa [x, one_div] using abs_sub_round v
    have hdist_eq : dist (diskAngle z) (diskAngle w) = |x| := by
      rw [dist_eq_norm, ← hv, AddCircle.norm_eq]; simp [x]
    have hmk_x : (x : UnitAddCircle) = diskAngle z - diskAngle w := by
      rw [← hv]; dsimp [x]
      rw [sub_eq_self]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (by rw [AddSubgroup.mem_zmultiples_iff]; exact ⟨round v, by simp⟩)
    have hnorm_u : ‖u₁ - u₂‖ = ‖Complex.exp (2 * Real.pi * x * Complex.I) - 1‖ := by
      have hmul : u₁ - u₂ = u₂ * (u₁ * u₂⁻¹ - 1) := by
        have hne : u₂ ≠ 0 := Circle.coe_ne_zero _
        field_simp [hne]
      have hdiv : u₁ * u₂⁻¹ = (AddCircle.toCircle (diskAngle z - diskAngle w) : ℂ) := by
        rw [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul,
          Circle.coe_inv_eq_conj, ← Circle.coe_inv_eq_conj]; rfl
      rw [hmul, norm_mul, hu₂, one_mul, hdiv, ← hmk_x, AddCircle.toCircle_apply_mk, div_one,
        Circle.coe_exp]
      congr 2; push_cast; ring
    have hexp_norm : ‖Complex.exp (2 * Real.pi * x * Complex.I) - 1‖ =
        2 * |Real.sin (Real.pi * x)| := by
      have h1 : Complex.exp (2 * Real.pi * x * Complex.I) - 1 =
          Complex.exp (Real.pi * x * Complex.I) *
            (Complex.exp (Real.pi * x * Complex.I) - Complex.exp (-(Real.pi * x * Complex.I))) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        congr 2; ring
      have h2 : Complex.exp (Real.pi * x * Complex.I) - Complex.exp (-(Real.pi * x * Complex.I)) =
          2 * Complex.I * Complex.sin ((Real.pi * x : ℝ) : ℂ) := by
        rw [Complex.sin]; push_cast
        have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
        field_simp [Complex.I_ne_zero]
        linear_combination (Complex.exp (↑Real.pi * ↑x * Complex.I) -
          Complex.exp (-(↑Real.pi * ↑x * Complex.I))) * hI2
      rw [h1, h2, norm_mul,
        show (Real.pi : ℂ) * x * Complex.I = ((Real.pi * x : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    rw [hdist_eq, hnorm_u, hexp_norm]
    have harg : |Real.pi * x| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have hj := Real.mul_abs_le_abs_sin harg
    rw [abs_mul, abs_of_pos Real.pi_pos] at hj
    have hcancel : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp [Real.pi_ne_zero]
    linarith
  linarith

public theorem diskAngle_polarBox_eq {r t : ℝ} (hr : 0 < r) :
    diskAngle ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)) = (t : UnitAddCircle) := by
  have hcircle : AddCircle.toCircle
      (diskAngle ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))) =
      AddCircle.toCircle (t : UnitAddCircle) := by
    apply Subtype.ext
    have h1 := norm_mul_toCircle_diskAngle ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))
    rw [norm_polarBox_eq hr.le] at h1
    have h2 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have h3 : (AddCircle.toCircle
        (diskAngle ((r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I))) : ℂ) =
        Complex.exp (2 * Real.pi * t * Complex.I) := mul_left_cancel₀ h2 h1
    rw [h3, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    congr 1; push_cast; ring
  exact AddCircle.injective_toCircle one_ne_zero hcircle

public theorem dist_unitAddCircle_ge_of_not_nbr {k j₁ j₂ : ℕ} (hk : 3 ≤ k)
    (hj₁ : j₁ < 2 ^ k) (hj₂ : j₂ < 2 ^ k)
    (hne0 : j₂ ≠ j₁) (hneL : j₂ ≠ polarLeftNbr k j₁) (hneR : j₂ ≠ polarRightNbr k j₁)
    {t₁ t₂ : ℝ} (ht₁1 : (j₁ : ℝ) * polarLen k ≤ t₁)
    (ht₁2 : t₁ ≤ ((j₁ + 1 : ℕ) : ℝ) * polarLen k)
    (ht₂1 : (j₂ : ℝ) * polarLen k ≤ t₂)
    (ht₂2 : t₂ ≤ ((j₂ + 1 : ℕ) : ℝ) * polarLen k) :
    polarLen k ≤ dist (t₁ : UnitAddCircle) (t₂ : UnitAddCircle) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hinv : (2 : ℝ) ^ k * polarLen k = 1 := by
    simp only [polarLen_def]; rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  have hdist : dist (t₁ : UnitAddCircle) (t₂ : UnitAddCircle) =
      |(t₁ - t₂) - round (t₁ - t₂)| := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq]; simp
  rw [hdist]
  set n : ℤ := round (t₁ - t₂)
  set m : ℤ := (j₁ : ℤ) - (j₂ : ℤ) - n * (2 ^ k : ℕ)
  have hm_ge2 : 2 ≤ |m| := by
    by_contra hlt
    push Not at hlt
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by rw [abs_lt] at hlt; omega
    have hpow_ge : 8 ≤ 2 ^ k := by
      have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    rcases hcases with hm | hm | hm
    · -- `j₁ - j₂ - n * 2^k = -1`, so `j₂ = polarRightNbr k j₁`.
      apply hneR
      change j₂ = (j₁ + 1) % 2 ^ k
      have hmod : ((j₂ : ℤ)) % (2 ^ k : ℕ) = ((j₁ + 1 : ℕ) : ℤ) % (2 ^ k : ℕ) := by
        have heq : (j₂ : ℤ) = ((j₁ + 1 : ℕ) : ℤ) + (-n) * (2 ^ k : ℕ) := by
          dsimp [m] at hm; push_cast; linarith
        rw [heq, Int.add_mul_emod_self_right]
      have hnat : j₂ % 2 ^ k = (j₁ + 1) % 2 ^ k := by exact_mod_cast hmod
      rwa [Nat.mod_eq_of_lt hj₂] at hnat
    · -- `j₁ - j₂ - n * 2^k = 0`, so `j₂ = j₁`.
      apply hne0
      have hmod : ((j₂ : ℤ)) % (2 ^ k : ℕ) = (j₁ : ℤ) % (2 ^ k : ℕ) := by
        have heq : (j₂ : ℤ) = (j₁ : ℤ) + (-n) * (2 ^ k : ℕ) := by
          dsimp [m] at hm; push_cast at hm ⊢; linarith
        rw [heq, Int.add_mul_emod_self_right]
      have hnat : j₂ % 2 ^ k = j₁ % 2 ^ k := by exact_mod_cast hmod
      rw [Nat.mod_eq_of_lt hj₂, Nat.mod_eq_of_lt hj₁] at hnat
      exact hnat
    · -- `j₁ - j₂ - n * 2^k = 1`, so `j₂ = polarLeftNbr k j₁`.
      apply hneL
      change j₂ = (j₁ + 2 ^ k - 1) % 2 ^ k
      have hmod : ((j₂ : ℤ)) % (2 ^ k : ℕ) = ((j₁ + 2 ^ k - 1 : ℕ) : ℤ) % (2 ^ k : ℕ) := by
        have heq : (j₂ : ℤ) = ((j₁ + 2 ^ k - 1 : ℕ) : ℤ) + (-n - 1) * (2 ^ k : ℕ) := by
          have hsub : ((j₁ + 2 ^ k - 1 : ℕ) : ℤ) = (j₁ : ℤ) + (2 ^ k : ℕ) - 1 := by omega
          dsimp [m] at hm; rw [hsub]; push_cast at hm ⊢; linarith
        rw [heq, Int.add_mul_emod_self_right]
      have hnat : j₂ % 2 ^ k = (j₁ + 2 ^ k - 1) % 2 ^ k := by exact_mod_cast hmod
      rwa [Nat.mod_eq_of_lt hj₂] at hnat
  have hu₁ : (j₁ : ℝ) ≤ (2 : ℝ) ^ k * t₁ ∧ (2 : ℝ) ^ k * t₁ ≤ (j₁ : ℝ) + 1 := by
    have h1 := mul_le_mul_of_nonneg_left ht₁1 h2k_pos.le
    have h2 := mul_le_mul_of_nonneg_left ht₁2 h2k_pos.le
    rw [mul_left_comm, hinv, mul_one] at h1 h2
    push_cast at h2; exact ⟨h1, h2⟩
  have hu₂ : (j₂ : ℝ) ≤ (2 : ℝ) ^ k * t₂ ∧ (2 : ℝ) ^ k * t₂ ≤ (j₂ : ℝ) + 1 := by
    have h1 := mul_le_mul_of_nonneg_left ht₂1 h2k_pos.le
    have h2 := mul_le_mul_of_nonneg_left ht₂2 h2k_pos.le
    rw [mul_left_comm, hinv, mul_one] at h1 h2
    push_cast at h2; exact ⟨h1, h2⟩
  have hm_real : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm_ge2
  have hscaled : (1 : ℝ) ≤ (2 : ℝ) ^ k * |(t₁ - t₂) - (n : ℝ)| := by
    rw [← abs_of_pos h2k_pos, ← abs_mul]
    have hdecomp : (2 : ℝ) ^ k * ((t₁ - t₂) - (n : ℝ)) =
        (m : ℝ) + (((2 : ℝ) ^ k * t₁ - (j₁ : ℝ)) - ((2 : ℝ) ^ k * t₂ - (j₂ : ℝ))) := by
      dsimp [m]; push_cast; ring
    rw [hdecomp]
    have hdiff_le : |((2 : ℝ) ^ k * t₁ - (j₁ : ℝ)) - ((2 : ℝ) ^ k * t₂ - (j₂ : ℝ))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have htri := abs_sub_abs_le_abs_sub (m : ℝ)
      (-(((2 : ℝ) ^ k * t₁ - (j₁ : ℝ)) - ((2 : ℝ) ^ k * t₂ - (j₂ : ℝ))))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith
  have hmul := mul_le_mul_of_nonneg_right hscaled (polarLen_pos k).le
  rw [one_mul, mul_right_comm, hinv, one_mul] at hmul
  exact hmul

/-- **Mixed-Box Carleson Bound**: the sum of `polarLen b.1` over all mixed `OUT` polar boxes
`b ∈ polarGrid K_max` inside any `I₀` is at most `(320000000 / ε₁ ^ 2) * polarLen I₀.1`. -/
public theorem polar_mixed_carleson_sum (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (K_max : ℕ) {I₀ : ℕ × ℕ} (hk₀ : 3 ≤ I₀.1) (_hj₀ : I₀.2 < 2 ^ I₀.1)
    {G : Finset (ℕ × ℕ)}
    (hG : ∀ b ∈ G, b ∈ polarGrid K_max ∧ IsDesc b I₀ ∧
      IsPolarMixed (blaschkeProduct u A) ε b) :
    ∑ b ∈ G, polarLen b.1 ≤ (320000000 / (ε ^ (200000 : ℕ)) ^ 2) * polarLen I₀.1 := by
  classical
  set B := blaschkeProduct u A
  set ε₁ := ε ^ (200000 : ℕ)
  have hε₁_pos : 0 < ε₁ := pow_pos hε0 200000
  set S_mix := (polarGrid K_max).filter (fun b ↦ IsDesc b I₀ ∧ IsPolarMixed B ε b)
  obtain ⟨R₀, hR₀, hB_diff⟩ := exists_radius_differentiableOn_blaschkeProduct u A hA
  have hB_diff1 : DifferentiableOn ℂ B (ball (0 : ℂ) 1) :=
    hB_diff.mono (ball_subset_ball hR₀.le)
  have hdB_diff1 : DifferentiableOn ℂ (deriv B) (ball (0 : ℂ) 1) :=
    hB_diff1.deriv isOpen_ball
  -- Choose a witness `w_b ∈ polarBox b.1 b.2` with large derivative for each `b ∈ S_mix`.
  have hex_w : ∀ b : ℕ × ℕ, ∃ w : ℂ, b ∈ S_mix →
      w ∈ polarBox b.1 b.2 ∧ ε₁ / (32 * polarLen b.1) ≤ ‖deriv B w‖ := by
    intro b
    by_cases hb : b ∈ S_mix
    · obtain ⟨w, hw1, hw2⟩ := exists_deriv_ge_on_polarMixed u hA hε0 hε1
        (Finset.mem_filter.mp hb).2.2
      exact ⟨w, fun _ ↦ ⟨hw1, hw2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hb⟩
  choose wb hwb using hex_w
  -- Define the Carleson measure `ν = ‖B'‖² (1 - ‖z‖²) dA`.
  set ν : Measure ℂ := volume.withDensity fun z ↦
    ENNReal.ofReal (‖deriv B z‖ ^ 2 * (1 - ‖z‖ ^ 2))
  have hν_carl : IsDiskCarlesonWith 400 ν := isDiskCarlesonWith_blaschke_deriv_sq u A hA
  have hdens_meas : Measurable (fun z : ℂ ↦
      ENNReal.ofReal (‖deriv B z‖ ^ 2 * (1 - ‖z‖ ^ 2))) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_deriv B).norm.pow_const 2).mul
        (measurable_const.sub (measurable_norm.pow_const 2)))
  -- Each ball `U_b := ball (wb b) (polarLen b.1 / 4)` lies in `diskCarlesonBox t₀ (2 * L₀)` and
  -- carries `ν(U_b) ≥ (ε₁² / 22000) * polarLen b.1`.
  set t₀ : UnitAddCircle := ((((I₀.2 : ℝ) + 1 / 2) * polarLen I₀.1 : ℝ) : UnitAddCircle)
  set h₀ : ℝ := 2 * polarLen I₀.1
  have hh₀_pos : 0 < h₀ := by positivity [polarLen_pos I₀.1]
  have hU_sub_ball : ∀ b ∈ S_mix, ball (wb b) (polarLen b.1 / 4) ⊆ ball (0 : ℂ) 1 := by
    intro b hb z hz
    have hbg := mem_polarGrid_iff.mp (Finset.mem_filter.mp hb).1
    have hwn := polarBox_norm_bounds hbg.1 (hwb b hb).1
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    have htri : ‖z‖ ≤ ‖wb b‖ + ‖z - wb b‖ := by
      simpa [sub_add_cancel, add_comm] using norm_add_le (z - wb b) (wb b)
    rw [polarLen_succ] at hwn
    linarith [polarLen_pos b.1]
  have hU_sub_box : ∀ b ∈ S_mix,
      ball (wb b) (polarLen b.1 / 4) ⊆ diskCarlesonBox t₀ h₀ := by
    intro b hb z hz
    have hbg := mem_polarGrid_iff.mp (Finset.mem_filter.mp hb).1
    have hdesc := (Finset.mem_filter.mp hb).2.1
    have hwb_box := (hwb b hb).1
    have hwn := polarBox_norm_bounds hbg.1 hwb_box
    have hL_le_L0 : polarLen b.1 ≤ polarLen I₀.1 := by
      have heq := polarLen_eq_pow_mul hdesc.1
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (b.1 - I₀.1) := one_le_pow₀ (by norm_num)
      nlinarith [polarLen_pos b.1]
    have hL_le18 : polarLen b.1 ≤ 1 / 8 := polarLen_le_one_eighth hbg.1
    rw [mem_ball, dist_eq_norm] at hz
    have hz_ge : 3 / 4 ≤ ‖z‖ := by
      have h1 : ‖wb b‖ - ‖z‖ ≤ ‖z - wb b‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      linarith
    have hw_ge : 3 / 4 ≤ ‖wb b‖ := by linarith
    have h1sub : 1 - ‖z‖ < 2 * h₀ := by
      have h1 : ‖wb b‖ - ‖z‖ ≤ ‖z - wb b‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      dsimp [h₀]; linarith [polarLen_pos I₀.1]
    have hd_zw : dist (diskAngle z) (diskAngle (wb b)) ≤ polarLen I₀.1 / 12 := by
      have h1 := dist_diskAngle_le_of_norm_ge hz_ge hw_ge
      linarith
    have hd_wt0 : dist (diskAngle (wb b)) t₀ ≤ polarLen I₀.1 / 2 := by
      rcases hwb_box with ⟨r, t, hr1, _, ht1, ht2, hrfl⟩
      have hr_pos : 0 < r := by linarith
      rw [hrfl, diskAngle_polarBox_eq hr_pos]
      have hint := isDesc_interval_subset hdesc
      have ht_lo : (I₀.2 : ℝ) * polarLen I₀.1 ≤ t := le_trans hint.1 ht1
      have ht_hi : t ≤ ((I₀.2 + 1 : ℕ) : ℝ) * polarLen I₀.1 := le_trans ht2 hint.2
      dsimp [t₀]
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      set d : ℝ := t - ((I₀.2 : ℝ) + 1 / 2) * polarLen I₀.1
      have hd_le : |d| ≤ polarLen I₀.1 / 2 := by
        dsimp [d]; rw [abs_le]; push_cast at ht_hi; constructor <;> linarith
      have hd_lt : |d| < 1 / 2 := by
        have := polarLen_le_one_eighth hk₀; linarith
      have hr0 : round d = 0 := by
        rw [round_eq_zero_iff]
        exact ⟨by linarith [(abs_lt.mp hd_lt).1], (abs_lt.mp hd_lt).2⟩
      rw [AddCircle.norm_eq]; simp [hr0, hd_le]
    refine ⟨hU_sub_ball b hb (mem_ball.mpr (by rwa [dist_eq_norm])), ?_, h1sub⟩
    calc dist (diskAngle z) t₀
        ≤ dist (diskAngle z) (diskAngle (wb b)) + dist (diskAngle (wb b)) t₀ :=
          dist_triangle _ _ _
      _ ≤ polarLen I₀.1 / 12 + polarLen I₀.1 / 2 := add_le_add hd_zw hd_wt0
      _ < h₀ := by dsimp [h₀]; linarith [polarLen_pos I₀.1]
  have hterm_le : ∀ b ∈ S_mix,
      ENNReal.ofReal (ε₁ ^ 2 / 22000 * polarLen b.1) ≤
        ν (ball (wb b) (polarLen b.1 / 4)) := by
    intro b hb
    have hbg := mem_polarGrid_iff.mp (Finset.mem_filter.mp hb).1
    set L := polarLen b.1
    have hL_pos : 0 < L := polarLen_pos b.1
    have hwn := polarBox_norm_bounds hbg.1 (hwb b hb).1
    have hsub_R' : ball (wb b) (L / 3) ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have htri : ‖z‖ ≤ ‖wb b‖ + ‖z - wb b‖ := by
        simpa [sub_add_cancel, add_comm] using norm_add_le (z - wb b) (wb b)
      have hwn' := hwn
      rw [polarLen_succ] at hwn'
      change 1 - L ≤ ‖wb b‖ ∧ ‖wb b‖ ≤ 1 - L / 2 at hwn'
      linarith
    have hmv := holomorphic_area_mean_value (R := L / 4) (R' := L / 3) (by positivity)
      (by linarith) (hdB_diff1.mono hsub_R')
    have hderiv_sq : ε₁ ^ 2 / (1024 * L ^ 2) ≤ ‖deriv B (wb b)‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (hwb b hb).2 2
      have h2 : (ε₁ / (32 * L)) ^ 2 = ε₁ ^ 2 / (1024 * L ^ 2) := by ring
      linarith
    have hpi3 : (3 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_d2.le
    have harea_ge : ε₁ ^ 2 / 5500 ≤ ∫ z in ball (wb b) (L / 4), ‖deriv B z‖ ^ 2 := by
      have h1 : Real.pi * (L / 4) ^ 2 * ‖deriv B (wb b)‖ ^ 2 ≥
          3 * (L / 4) ^ 2 * (ε₁ ^ 2 / (1024 * L ^ 2)) := by
        have hp1 : 3 * (L / 4) ^ 2 ≤ Real.pi * (L / 4) ^ 2 := by nlinarith [sq_nonneg (L / 4)]
        exact mul_le_mul hp1 hderiv_sq (by positivity) (by positivity)
      have h2 : 3 * (L / 4) ^ 2 * (ε₁ ^ 2 / (1024 * L ^ 2)) = (3 / 16384 : ℝ) * ε₁ ^ 2 := by
        field_simp [hL_pos.ne']; ring
      have h3 : ε₁ ^ 2 / 5500 ≤ (3 / 16384 : ℝ) * ε₁ ^ 2 := by nlinarith [sq_nonneg ε₁]
      linarith
    have hint_sq : IntegrableOn (fun z : ℂ ↦ ‖deriv B z‖ ^ 2) (ball (wb b) (L / 4)) := by
      have hcl : closedBall (wb b) (L / 4) ⊆ ball (wb b) (L / 3) :=
        closedBall_subset_ball (by linarith)
      exact (((hdB_diff1.mono hsub_R').continuousOn.mono hcl).norm.pow 2).integrableOn_compact
        (isCompact_closedBall _ _) |>.mono_set ball_subset_closedBall
    have hint_w : IntegrableOn (fun z : ℂ ↦ ‖deriv B z‖ ^ 2 * (1 - ‖z‖ ^ 2))
        (ball (wb b) (L / 4)) := by
      have hcl : closedBall (wb b) (L / 4) ⊆ ball (wb b) (L / 3) :=
        closedBall_subset_ball (by linarith)
      have hcont : ContinuousOn (fun z : ℂ ↦ ‖deriv B z‖ ^ 2 * (1 - ‖z‖ ^ 2))
          (closedBall (wb b) (L / 4)) :=
        (((hdB_diff1.mono hsub_R').continuousOn.mono hcl).norm.pow 2).mul
          (continuousOn_const.sub (continuous_norm.continuousOn.pow 2))
      exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    have hweight_le : (L / 4) * ∫ z in ball (wb b) (L / 4), ‖deriv B z‖ ^ 2 ≤
        ∫ z in ball (wb b) (L / 4), ‖deriv B z‖ ^ 2 * (1 - ‖z‖ ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_sq.const_mul _) hint_w measurableSet_ball fun z hz ↦ ?_
      rw [mem_ball, dist_eq_norm] at hz
      have htri : ‖z‖ ≤ ‖wb b‖ + ‖z - wb b‖ := by
        simpa [sub_add_cancel, add_comm] using norm_add_le (z - wb b) (wb b)
      have hwn' := hwn
      rw [polarLen_succ] at hwn'
      change 1 - L ≤ ‖wb b‖ ∧ ‖wb b‖ ≤ 1 - L / 2 at hwn'
      have h1z : L / 4 ≤ 1 - ‖z‖ := by linarith
      have h1z2 : L / 4 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg ‖deriv B z‖]
    have hreal_ge : ε₁ ^ 2 / 22000 * L ≤
        ∫ z in ball (wb b) (L / 4), ‖deriv B z‖ ^ 2 * (1 - ‖z‖ ^ 2) := by
      calc ε₁ ^ 2 / 22000 * L = (L / 4) * (ε₁ ^ 2 / 5500) := by ring
        _ ≤ (L / 4) * ∫ z in ball (wb b) (L / 4), ‖deriv B z‖ ^ 2 :=
            mul_le_mul_of_nonneg_left harea_ge (by positivity)
        _ ≤ ∫ z in ball (wb b) (L / 4), ‖deriv B z‖ ^ 2 * (1 - ‖z‖ ^ 2) := hweight_le
    rw [withDensity_apply _ measurableSet_ball]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_w (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hU_sub_ball b hb hz)
      exact mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg z]))]
    exact ENNReal.ofReal_le_ofReal hreal_ge
  -- Pointwise overlap bound: every `z : ℂ` lies in at most `9` balls of radius `polarLen b.1 / 4`.
  have hoverlap : ∀ z : ℂ,
      (∑ b ∈ S_mix, (ball (wb b) (polarLen b.1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ≤
        9 * (diskCarlesonBox t₀ h₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
    intro z
    let Fz : Finset (ℕ × ℕ) := S_mix.filter fun b ↦ z ∈ ball (wb b) (polarLen b.1 / 4)
    have hsum_eq : (∑ b ∈ S_mix,
          (ball (wb b) (polarLen b.1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z) =
        (Fz.card : ℝ≥0∞) := by
      have hsub : Fz ⊆ S_mix := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub fun b hb hnot ↦ by
        have hnm : z ∉ ball (wb b) (polarLen b.1 / 4) := fun hm ↦
          hnot (Finset.mem_filter.mpr ⟨hb, hm⟩)
        exact indicator_of_notMem hnm _]
      have h1 : ∀ b ∈ Fz,
          (ball (wb b) (polarLen b.1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z = 1 :=
        fun b hb ↦ indicator_of_mem (Finset.mem_filter.mp hb).2 _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    by_cases hne : Fz.Nonempty
    · obtain ⟨b₀, hb₀⟩ := hne
      have hz_box : z ∈ diskCarlesonBox t₀ h₀ :=
        hU_sub_box b₀ (Finset.mem_filter.mp hb₀).1 (Finset.mem_filter.mp hb₀).2
      rw [indicator_of_mem hz_box, mul_one]
      have hcard : Fz.card ≤ 9 := by
        let kmin := (Fz.image Prod.fst).min' (Finset.Nonempty.image ⟨b₀, hb₀⟩ Prod.fst)
        have hkmin_mem : kmin ∈ Fz.image Prod.fst := Finset.min'_mem _ _
        rcases Finset.mem_image.mp hkmin_mem with ⟨bmin, hbmin, hkmin_eq⟩
        have hlvl_sub : Fz.image Prod.fst ⊆ Finset.Icc kmin (kmin + 2) := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨b, hb, rfl⟩
          have hk_ge : kmin ≤ b.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hb)
          have hnorm_bounds : ∀ c ∈ Fz,
              polarLen c.1 / 4 ≤ 1 - ‖z‖ ∧ 1 - ‖z‖ ≤ (5 / 4 : ℝ) * polarLen c.1 := by
            intro c hc
            have hcg := mem_polarGrid_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
            have hwn := polarBox_norm_bounds hcg.1 (hwb c (Finset.mem_filter.mp hc).1).1
            have hzB : ‖z - wb c‖ < polarLen c.1 / 4 := by
              simpa [mem_ball, dist_eq_norm] using (Finset.mem_filter.mp hc).2
            have hdiff := abs_norm_sub_norm_le z (wb c)
            rw [polarLen_succ] at hwn
            constructor <;> linarith [(abs_le.mp (hdiff.trans hzB.le)).1,
              (abs_le.mp (hdiff.trans hzB.le)).2]
          have hb_bd := hnorm_bounds b hb
          have hmin_bd := hnorm_bounds bmin hbmin
          have hpow_le : (2 : ℝ) ^ (b.1 - bmin.1) ≤ 5 := by
            have h1 : polarLen bmin.1 / 4 ≤ (5 / 4 : ℝ) * polarLen b.1 := by linarith
            rw [polarLen_eq_pow_mul (by omega : bmin.1 ≤ b.1)] at h1
            have hpos := polarLen_pos b.1
            nlinarith
          have hdiff_le : b.1 - bmin.1 ≤ 2 := by
            by_contra hgt
            have h3 : 3 ≤ b.1 - bmin.1 := by omega
            have h8 : (8 : ℝ) ≤ (2 : ℝ) ^ (b.1 - bmin.1) := by
              calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
                _ ≤ (2 : ℝ) ^ (b.1 - bmin.1) := pow_le_pow_right₀ (by norm_num) h3
            linarith
          exact Finset.mem_Icc.mpr ⟨hk_ge, by omega⟩
        have hfiber_le : ∀ k ∈ Fz.image Prod.fst, (Fz.filter fun b ↦ b.1 = k).card ≤ 3 := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨b₁, hb₁, rfl⟩
          have hb₁_g := mem_polarGrid_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
          have hsub3 : (Fz.filter fun b ↦ b.1 = b₁.1) ⊆
              {(b₁.1, b₁.2), (b₁.1, polarLeftNbr b₁.1 b₁.2), (b₁.1, polarRightNbr b₁.1 b₁.2)} := by
            intro b₂ hb₂
            rcases Finset.mem_filter.mp hb₂ with ⟨hb₂_F, hb₂_k⟩
            have hb₂_g :=
              mem_polarGrid_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂_F).1).1
            by_contra hnot3
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot3
            have hne0 : b₂.2 ≠ b₁.2 := fun h ↦ hnot3.1 (Prod.ext hb₂_k h)
            have hneL : b₂.2 ≠ polarLeftNbr b₁.1 b₁.2 := fun h ↦ hnot3.2.1 (Prod.ext hb₂_k h)
            have hneR : b₂.2 ≠ polarRightNbr b₁.1 b₁.2 := fun h ↦ hnot3.2.2 (Prod.ext hb₂_k h)
            have hw₁_box := (hwb b₁ (Finset.mem_filter.mp hb₁).1).1
            have hw₂_box := (hwb b₂ (Finset.mem_filter.mp hb₂_F).1).1
            rw [hb₂_k] at hw₂_box hb₂_g
            rcases hw₁_box with ⟨r₁, t₁, hr₁1, _, ht₁1, ht₁2, hrfl₁⟩
            rcases hw₂_box with ⟨r₂, t₂, hr₂1, _, ht₂1, ht₂2, hrfl₂⟩
            have hL18 := polarLen_le_one_eighth hb₁_g.1
            have hr₁_ge : 3 / 4 ≤ ‖wb b₁‖ := by
              rw [hrfl₁, norm_polarBox_eq (by linarith)]; linarith
            have hr₂_ge : 3 / 4 ≤ ‖wb b₂‖ := by
              rw [hrfl₂, norm_polarBox_eq (by linarith)]; linarith
            have hd_ge : polarLen b₁.1 ≤ dist (diskAngle (wb b₁)) (diskAngle (wb b₂)) := by
              rw [hrfl₁, hrfl₂, diskAngle_polarBox_eq (by linarith),
                diskAngle_polarBox_eq (by linarith)]
              exact dist_unitAddCircle_ge_of_not_nbr hb₁_g.1 hb₁_g.2.2 hb₂_g.2.2
                hne0 hneL hneR ht₁1 ht₁2 ht₂1 ht₂2
            have hz1 : ‖z - wb b₁‖ < polarLen b₁.1 / 4 := by
              simpa [mem_ball, dist_eq_norm] using (Finset.mem_filter.mp hb₁).2
            have hz2 : ‖z - wb b₂‖ < polarLen b₁.1 / 4 := by
              have := (Finset.mem_filter.mp hb₂_F).2
              rw [hb₂_k] at this; simpa [mem_ball, dist_eq_norm] using this
            have hw12 : ‖wb b₁ - wb b₂‖ < polarLen b₁.1 / 2 := by
              have htri : ‖wb b₁ - wb b₂‖ ≤ ‖z - wb b₁‖ + ‖z - wb b₂‖ := by
                have heq : wb b₁ - wb b₂ = -(z - wb b₁) + (z - wb b₂) := by ring
                rw [heq]; exact (norm_add_le _ _).trans (by rw [norm_neg])
              linarith
            have hd_lt := dist_diskAngle_le_of_norm_ge hr₁_ge hr₂_ge
            linarith [polarLen_pos b₁.1]
          calc (Fz.filter fun b ↦ b.1 = b₁.1).card
              ≤ ({(b₁.1, b₁.2), (b₁.1, polarLeftNbr b₁.1 b₁.2),
                  (b₁.1, polarRightNbr b₁.1 b₁.2)} : Finset (ℕ × ℕ)).card :=
                Finset.card_le_card hsub3
            _ ≤ 3 := Finset.card_le_three
        have hpart : Fz.card = ∑ k ∈ Fz.image Prod.fst, (Fz.filter fun b ↦ b.1 = k).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext b
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
            exact ⟨fun hb ↦ ⟨b.1, ⟨b, hb, rfl⟩, hb, rfl⟩, fun ⟨_, _, hb, _⟩ ↦ hb⟩
          · intro k₁ _ k₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro b h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        calc Fz.card = ∑ k ∈ Fz.image Prod.fst, (Fz.filter fun b ↦ b.1 = k).card := hpart
          _ ≤ ∑ _k ∈ Fz.image Prod.fst, 3 := Finset.sum_le_sum hfiber_le
          _ = (Fz.image Prod.fst).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Finset.Icc kmin (kmin + 2)).card * 3 :=
              Nat.mul_le_mul_right 3 (Finset.card_le_card hlvl_sub)
          _ = 9 := by rw [Nat.card_Icc]; omega
      exact_mod_cast hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact bot_le
  -- Integrate the overlap bound against `ν`.
  have hmeas_box : MeasurableSet (diskCarlesonBox t₀ h₀) := by
    rw [← preimage_carlesonTent_diskToUpper t₀ hh₀_pos]
    exact measurable_diskToUpper (measurableSet_carlesonTent t₀ h₀)
  have hsum_ν : ∑ b ∈ S_mix, ν (ball (wb b) (polarLen b.1 / 4)) ≤
      9 * ν (diskCarlesonBox t₀ h₀) := by
    have hlhs : ∑ b ∈ S_mix, ν (ball (wb b) (polarLen b.1 / 4)) =
        ∫⁻ z, ∑ b ∈ S_mix,
          (ball (wb b) (polarLen b.1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂ν := by
      have hadd : ∀ s : Finset (ℕ × ℕ),
          (∫⁻ z, ∑ b ∈ s,
            (ball (wb b) (polarLen b.1 / 4)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂ν) =
          ∑ b ∈ s, ν (ball (wb b) (polarLen b.1 / 4)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (measurable_const.indicator measurableSet_ball), ih,
            lintegral_indicator measurableSet_ball, lintegral_one, Measure.restrict_apply_univ]
      exact (hadd S_mix).symm
    have hrhs : 9 * ν (diskCarlesonBox t₀ h₀) =
        ∫⁻ z, 9 * (diskCarlesonBox t₀ h₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂ν := by
      rw [lintegral_const_mul _ (measurable_const.indicator hmeas_box),
        lintegral_indicator hmeas_box, lintegral_one, Measure.restrict_apply_univ]
    rw [hlhs, hrhs]
    exact lintegral_mono hoverlap
  have hbox_le : ν (diskCarlesonBox t₀ h₀) ≤ ENNReal.ofReal (1600 * polarLen I₀.1) := by
    calc ν (diskCarlesonBox t₀ h₀) ≤ (400 : ℝ≥0) * volume (ball t₀ h₀) := hν_carl t₀ hh₀_pos
      _ ≤ (400 : ℝ≥0) * ENNReal.ofReal (2 * h₀) :=
          mul_le_mul_right (volume_ball_unitAddCircle_le t₀) _
      _ = ENNReal.ofReal (1600 * polarLen I₀.1) := by
          rw [show ((400 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 400 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; dsimp [h₀]; ring
  have htotal_enn : ENNReal.ofReal (ε₁ ^ 2 / 22000 * ∑ b ∈ S_mix, polarLen b.1) ≤
      ENNReal.ofReal (14400 * polarLen I₀.1) := by
    calc ENNReal.ofReal (ε₁ ^ 2 / 22000 * ∑ b ∈ S_mix, polarLen b.1)
        = ENNReal.ofReal (∑ b ∈ S_mix, ε₁ ^ 2 / 22000 * polarLen b.1) := by
          rw [Finset.mul_sum]
      _ = ∑ b ∈ S_mix, ENNReal.ofReal (ε₁ ^ 2 / 22000 * polarLen b.1) :=
          ENNReal.ofReal_sum_of_nonneg fun b _ ↦ by positivity [polarLen_pos b.1]
      _ ≤ ∑ b ∈ S_mix, ν (ball (wb b) (polarLen b.1 / 4)) := Finset.sum_le_sum hterm_le
      _ ≤ 9 * ν (diskCarlesonBox t₀ h₀) := hsum_ν
      _ ≤ 9 * ENNReal.ofReal (1600 * polarLen I₀.1) := mul_le_mul_right hbox_le 9
      _ = ENNReal.ofReal (14400 * polarLen I₀.1) := by
          rw [show (9 : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
  have htotal_real : ε₁ ^ 2 / 22000 * ∑ b ∈ S_mix, polarLen b.1 ≤ 14400 * polarLen I₀.1 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity [polarLen_pos I₀.1])).mp htotal_enn
  have hbound : ∑ b ∈ S_mix, polarLen b.1 ≤ (316800000 / ε₁ ^ 2) * polarLen I₀.1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hε₁_pos)]
    linarith
  have h320 : (316800000 / ε₁ ^ 2) * polarLen I₀.1 ≤ (320000000 / ε₁ ^ 2) * polarLen I₀.1 :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)) (polarLen_pos _).le
  have hG_sub : G ⊆ S_mix := by
    intro b hb; rcases hG b hb with ⟨h1, h2, h3⟩; exact Finset.mem_filter.mpr ⟨h1, h2, h3⟩
  have hGle : ∑ b ∈ G, polarLen b.1 ≤ ∑ b ∈ S_mix, polarLen b.1 :=
    Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun b _ _ ↦ (polarLen_pos b.1).le
  exact hGle.trans (hbound.trans h320)

/-- **Packaged Polar Stopping-Time Contour**: for any finite Blaschke product `B` and `0 < ε ≤ 1/2`,
there exist `K_max ≥ 3` and finite polar box families `S_in, S_bdry, S_mix ⊆ polarGrid K_max`
satisfying the modulus, covering, frontier, and Carleson packing estimates. -/
public theorem exists_polarContour_boxes (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let B := blaschkeProduct u A
    ∃ K_max : ℕ, 3 ≤ K_max ∧
      (∀ z ∈ ball (0 : ℂ) 1, 1 - polarLen K_max ≤ ‖z‖ → ε ≤ ‖B z‖) ∧
      ∃ S_in S_bdry S_mix : Finset (ℕ × ℕ),
        (∀ b, b ∈ S_in ↔ b ∈ polarGrid K_max ∧ PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 b.2) ∧
        (∀ b, b ∈ S_bdry ↔ b ∈ polarGrid K_max ∧ IsPolarBdry B ε (ε ^ (200000 : ℕ)) b) ∧
        (∀ b, b ∈ S_mix ↔ b ∈ polarGrid K_max ∧ IsPolarMixed B ε b) ∧
        (∀ b ∈ S_in, ∀ z ∈ polarBox b.1 b.2, ‖B z‖ < ε) ∧
        (∀ z ∈ ball (0 : ℂ) 1, 7 / 8 ≤ ‖z‖ → ‖B z‖ < ε ^ (200000 : ℕ) / 2 →
          ∃ b ∈ S_in ∪ S_mix, z ∈ polarBox b.1 b.2) ∧
        frontier (⋃ b ∈ S_in, polarBox b.1 b.2) ⊆ ⋃ b ∈ S_bdry, polarBox b.1 b.2 ∧
        (∀ I₀ : ℕ × ℕ, 3 ≤ I₀.1 → I₀.2 < 2 ^ I₀.1 →
          ∑ b ∈ S_bdry.filter (fun b ↦ IsDesc b I₀), polarLen b.1 ≤ 28 * polarLen I₀.1) ∧
        (∀ I₀ : ℕ × ℕ, 3 ≤ I₀.1 → I₀.2 < 2 ^ I₀.1 →
          ∑ b ∈ S_mix.filter (fun b ↦ IsDesc b I₀), polarLen b.1 ≤
            (320000000 / (ε ^ (200000 : ℕ)) ^ 2) * polarLen I₀.1) := by
  classical
  set B := blaschkeProduct u A
  have heps_le : ε ^ (200000 : ℕ) ≤ ε := by
    have h1 : ε ^ (200000 : ℕ) = ε * ε ^ (199999 : ℕ) := by rw [← pow_succ']
    have h2 : ε ^ (199999 : ℕ) ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    nlinarith
  obtain ⟨r₀, _, hr₀_lt1, hr₀⟩ := exists_radius_norm_blaschkeProduct_ge u hA (ε := 1 - ε)
    (by linarith)
  have h1sub : 1 - (1 - ε) = ε := by ring
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hr₀_lt1) (by norm_num : (2 : ℝ)⁻¹ < 1)
  set K_max : ℕ := max 3 n₀
  have hK3 : 3 ≤ K_max := le_max_left _ _
  have hK_big : ∀ z ∈ ball (0 : ℂ) 1, 1 - polarLen K_max ≤ ‖z‖ → ε ≤ ‖B z‖ := by
    intro z hz hzr
    have hlen_lt : polarLen K_max < 1 - r₀ := by
      calc polarLen K_max ≤ polarLen n₀ := by
            simp only [polarLen_def]
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
        _ < 1 - r₀ := hn₀
    have hge := hr₀ z hz (by linarith)
    linarith
  set S_in := (polarGrid K_max).filter (fun b ↦ PolarIsIn B ε (ε ^ (200000 : ℕ)) b.1 b.2)
  set S_bdry := (polarGrid K_max).filter (fun b ↦ IsPolarBdry B ε (ε ^ (200000 : ℕ)) b)
  set S_mix := (polarGrid K_max).filter (fun b ↦ IsPolarMixed B ε b)
  refine ⟨K_max, hK3, hK_big, S_in, S_bdry, S_mix,
    fun b ↦ Finset.mem_filter, fun b ↦ Finset.mem_filter, fun b ↦ Finset.mem_filter,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb z hz
    exact polarIsIn_imp_norm_lt heps_le (Finset.mem_filter.mp hb).2 z hz
  · intro z hz h78 hsmall
    obtain ⟨k, j, hk3, hj, hz_box⟩ :=
      exists_mem_polarBox_of_ge_seven_eighths (mem_ball_zero_iff.mp hz) h78
    have hk_lt : k < K_max := by
      by_contra hge
      have hlen_le : polarLen k ≤ polarLen K_max := by
        rw [polarLen_eq_pow_mul (not_lt.mp hge)]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - K_max) := one_le_pow₀ (by norm_num)
        nlinarith [polarLen_pos k]
      have hz_ge : 1 - polarLen K_max ≤ ‖z‖ := by
        have := (polarBox_norm_bounds hk3 hz_box).1; linarith
      have hBge := hK_big z hz hz_ge
      linarith
    have hb_grid : (k, j) ∈ polarGrid K_max := mem_polarGrid_iff.mpr ⟨hk3, hk_lt, hj⟩
    by_cases hin : PolarIsIn B ε (ε ^ (200000 : ℕ)) k j
    · exact ⟨(k, j), Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb_grid, hin⟩), hz_box⟩
    · exact ⟨(k, j), Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hb_grid, hk3, hin, z, hz_box, hsmall⟩), hz_box⟩
  · exact frontier_biUnion_polarIn_subset_polarBdry B hε0 hε1 hK3 hK_big
      (fun b ↦ Finset.mem_filter) (fun b ↦ Finset.mem_filter)
  · intro I₀ hk₀ hj₀
    exact polar_bdry_carleson_sum u hA hε0 hε1 K_max hk₀ hj₀ fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hb1, hb2⟩
      rcases Finset.mem_filter.mp hb1 with ⟨hbg, hbdry⟩
      exact ⟨hbg, hb2, hbdry⟩
  · intro I₀ hk₀ hj₀
    exact polar_mixed_carleson_sum u hA hε0 hε1 K_max hk₀ hj₀ fun b hb ↦ by
      rcases Finset.mem_filter.mp hb with ⟨hb1, hb2⟩
      rcases Finset.mem_filter.mp hb1 with ⟨hbg, hmix⟩
      exact ⟨hbg, hb2, hmix⟩

end PolarMixed

end Complex
