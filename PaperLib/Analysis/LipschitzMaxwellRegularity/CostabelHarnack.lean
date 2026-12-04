module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelGeometry

import TauCeti.Analysis.PDE.Harnack.Basic

/-!
# Uniform Harnack Chains on Smooth Star Domains

This module proves quantitative Harnack chain inequalities on `SmoothStarDomain`, with all
structural constants depending solely on `(D.rMin, D.rMax, D.M)`:

1. `harnack_segment`: segment Harnack inequality for nonnegative harmonic functions.
2. `SmoothStarDomain.harnack_corkscrew_ball`, `harnack_corkscrew_scales`, and
   `harnack_corkscrew_zero`: Harnack comparability on corkscrew balls, across scales, and to `0`.
3. `exists_local_harnack_chain`: local polynomial Harnack chain inside
   `D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r)` connecting any `x ∈ D.openSet ∩ ball Q₀ r`
   to `D.corkscrew Q₀ r` via a radial dyadic chain and a spherical-geodesic polygonal chain.
-/

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MeasureTheory

public section

/-- **Segment Harnack inequality**: if `u ≥ 0` is harmonic on `U` and every point of the segment
`[a, b]` has `ball z (4 * ρ) ⊆ U`, then `u a ≤ 27 ^ (⌊‖b - a‖ / (ρ / 2)⌋₊ + 1) * u b`. -/
theorem harnack_segment {U : Set Euclid3} {u : Euclid3 → ℝ} {a b : Euclid3} {ρ : ℝ}
    (hu : HarmonicOnNhd u U) (hnn : ∀ z ∈ U, 0 ≤ u z) (hρ : 0 < ρ)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ball ((1 - t) • a + t • b) (4 * ρ) ⊆ U) :
    u a ≤ (27 : ℝ) ^ (Nat.floor (‖b - a‖ / (ρ / 2)) + 1) * u b := by
  set N : ℕ := Nat.floor (‖b - a‖ / (ρ / 2)) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_gt : ‖b - a‖ / (ρ / 2) < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  have hstep_dist : ‖b - a‖ / (N : ℝ) < ρ := by
    have h1 : ‖b - a‖ < (N : ℝ) * (ρ / 2) := (div_lt_iff₀ (by positivity)).mp hN_gt
    rw [div_lt_iff₀ hN_pos]
    have h2 : (N : ℝ) * (ρ / 2) < ρ * (N : ℝ) := by
      have := mul_pos hN_pos (half_pos hρ); linarith
    linarith
  let p : ℕ → Euclid3 := fun k ↦ (1 - (k : ℝ) / (N : ℝ)) • a + ((k : ℝ) / (N : ℝ)) • b
  have hstep : ∀ k : ℕ, k < N → u (p k) ≤ 27 * u (p (k + 1)) := fun k hk ↦ by
    have hk_mem : (k : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk.le)⟩
    have hball : ball (p k) (4 * ρ) ⊆ U := hseg ((k : ℝ) / (N : ℝ)) hk_mem
    have hp1 : p k ∈ ball (p k) ρ := mem_ball_self hρ
    have hp2 : p (k + 1) ∈ ball (p k) ρ := by
      rw [mem_ball, dist_eq_norm]
      have hdiff : p (k + 1) - p k = ((1 : ℝ) / (N : ℝ)) • (b - a) := by
        simp only [p, Nat.cast_add, Nat.cast_one]
        have h1 : (1 - ((k : ℝ) + 1) / (N : ℝ)) - (1 - (k : ℝ) / (N : ℝ)) =
            -((1 : ℝ) / (N : ℝ)) := by ring
        have h2 : ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = (1 : ℝ) / (N : ℝ) := by ring
        calc (1 - ((k : ℝ) + 1) / (N : ℝ)) • a + (((k : ℝ) + 1) / (N : ℝ)) • b -
              ((1 - (k : ℝ) / (N : ℝ)) • a + ((k : ℝ) / (N : ℝ)) • b)
            = ((1 - ((k : ℝ) + 1) / (N : ℝ)) - (1 - (k : ℝ) / (N : ℝ))) • a +
                (((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ)) • b := by module
          _ = (-((1 : ℝ) / (N : ℝ))) • a + ((1 : ℝ) / (N : ℝ)) • b := by rw [h1, h2]
          _ = ((1 : ℝ) / (N : ℝ)) • (b - a) := by rw [smul_sub, neg_smul]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
      exact hstep_dist
    have hhar := (hu.mono hball).le_three_pow_mul_of_nonneg
      (fun z hz ↦ hnn z (hball hz)) hp1 hp2
    rw [finrank_euclideanSpace_fin] at hhar
    norm_num at hhar; exact hhar
  have hind : ∀ k : ℕ, k ≤ N → u (p (N - k)) ≤ (27 : ℝ) ^ k * u (p N) := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm : m ≤ N := Nat.le_of_succ_le hk
      have hlt : N - (m + 1) < N := Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) (Nat.succ_pos m)
      have hsucc : N - (m + 1) + 1 = N - m := by omega
      calc u (p (N - (m + 1))) ≤ 27 * u (p (N - (m + 1) + 1)) := hstep (N - (m + 1)) hlt
        _ = 27 * u (p (N - m)) := by rw [hsucc]
        _ ≤ 27 * ((27 : ℝ) ^ m * u (p N)) := mul_le_mul_of_nonneg_left (ih hm) (by norm_num)
        _ = (27 : ℝ) ^ (m + 1) * u (p N) := by ring
  have h0 : p 0 = a := by simp [p]
  have hN : p N = b := by simp [p]
  simpa [h0, hN] using hind N le_rfl

/-- Structural magnification factor `κ_D = 4 * (1 + (2 * M + 2 * rMax) / rMin)` ensuring
spherical-geodesic Harnack chains stay inside `ball Q₀ (κ_D * r)`. -/
def SmoothStarDomain.harnackScaleFactor (D : SmoothStarDomain) : ℝ :=
  4 * (1 + (2 * D.M + 2 * D.rMax) / D.rMin)

@[simp]
lemma SmoothStarDomain.harnackScaleFactor_def (D : SmoothStarDomain) :
    D.harnackScaleFactor = 4 * (1 + (2 * D.M + 2 * D.rMax) / D.rMin) := by rfl

lemma SmoothStarDomain.harnackScaleFactor_ge_four (D : SmoothStarDomain) :
    4 ≤ D.harnackScaleFactor := by
  rw [harnackScaleFactor_def]
  have : 0 ≤ (2 * D.M + 2 * D.rMax) / D.rMin := by
    positivity [D.hM_nonneg, D.hrMax_pos, D.hrMin_pos]
  linarith

/-- One-step Harnack constant for points in `closedBall (D.corkscrew Q r) (c_cork * r / 8)`. -/
theorem SmoothStarDomain.harnack_corkscrew_ball (D : SmoothStarDomain) {U : Set Euclid3}
    {u : Euclid3 → ℝ} {Q : Euclid3} {r : ℝ} (hr : 0 < r)
    (hsub : ball (D.corkscrew Q r) (D.corkRadiusFactor * r) ⊆ U)
    (hu : HarmonicOnNhd u U) (hnn : ∀ z ∈ U, 0 ≤ u z)
    {z₁ z₂ : Euclid3}
    (hz₁ : z₁ ∈ closedBall (D.corkscrew Q r) (D.corkRadiusFactor * r / 8))
    (hz₂ : z₂ ∈ closedBall (D.corkscrew Q r) (D.corkRadiusFactor * r / 8)) :
    u z₁ ≤ 27 * u z₂ := by
  set ρ := D.corkRadiusFactor * r / 4
  have hρ : 0 < ρ := by positivity [D.corkRadiusFactor_pos]
  have hball : ball (D.corkscrew Q r) (4 * ρ) ⊆ U := by
    rwa [show 4 * ρ = D.corkRadiusFactor * r by dsimp only [ρ]; ring]
  have hlt : D.corkRadiusFactor * r / 8 < ρ := by
    dsimp only [ρ]; linarith [mul_pos D.corkRadiusFactor_pos hr]
  have h1 : z₁ ∈ ball (D.corkscrew Q r) ρ := (closedBall_subset_ball hlt) hz₁
  have h2 : z₂ ∈ ball (D.corkscrew Q r) ρ := (closedBall_subset_ball hlt) hz₂
  have hhar := (hu.mono hball).le_three_pow_mul_of_nonneg (fun w hw ↦ hnn w (hball hw)) h1 h2
  rw [finrank_euclideanSpace_fin] at hhar
  norm_num at hhar; exact hhar

/-- Uniform comparability between corkscrew points at scales `0 < s ≤ r ≤ 2 * D.rMax`. -/
theorem SmoothStarDomain.harnack_corkscrew_scales (D : SmoothStarDomain) {U : Set Euclid3}
    {u : Euclid3 → ℝ} {Q : Euclid3} (hQ : Q ∈ frontier D.openSet) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (hr_hi : r ≤ 2 * D.rMax)
    (hsub : D.openSet ∩ ball Q (r / 2) ⊆ U)
    (hu : HarmonicOnNhd u U) (hnn : ∀ z ∈ U, 0 ≤ u z) :
    u (D.corkscrew Q s) ≤
        (27 : ℝ) ^ (Nat.floor (2 * r / (D.corkRadiusFactor * s)) + 1) * u (D.corkscrew Q r) ∧
      u (D.corkscrew Q r) ≤
        (27 : ℝ) ^ (Nat.floor (2 * r / (D.corkRadiusFactor * s)) + 1) * u (D.corkscrew Q s) := by
  set ρ := D.corkRadiusFactor * s / 4
  have hρ : 0 < ρ := by positivity [D.corkRadiusFactor_pos]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      ball ((1 - t) • D.corkscrew Q s + t • D.corkscrew Q r) (4 * ρ) ⊆ U := by
    intro t ht
    have h4ρ : 4 * ρ = D.corkRadiusFactor * s := by dsimp only [ρ]; ring
    rw [h4ρ]
    set s_t : ℝ := (1 - t) * s + t * r
    have hs_lo : s ≤ s_t := by nlinarith [ht.1, ht.2]
    have hs_hi : s_t ≤ r := by nlinarith [ht.1, ht.2]
    have hcomb : (1 - t) • D.corkscrew Q s + t • D.corkscrew Q r = D.corkscrew Q s_t := by
      simp only [corkscrew_def, smul_smul, ← add_smul]
      congr 1; dsimp only [s_t]; field_simp [D.hrMax_pos.ne']; ring
    rw [hcomb]
    refine Subset.trans ?_ hsub
    refine (ball_subset_ball (mul_le_mul_of_nonneg_left hs_lo D.corkRadiusFactor_pos.le)).trans ?_
    exact (D.ball_corkscrew_subset hQ (hs.trans_le hs_lo) (hs_hi.trans hr_hi)).trans
      (inter_subset_inter_right _ (ball_subset_ball (by linarith)))
  have hdist : ‖D.corkscrew Q r - D.corkscrew Q s‖ ≤ r / 4 := by
    have hdiff : D.corkscrew Q r - D.corkscrew Q s = (-((r - s) / (4 * D.rMax))) • Q := by
      simp only [corkscrew_def, ← sub_smul]; congr 1; field_simp [D.hrMax_pos.ne']; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg (by linarith) (by positivity [D.hrMax_pos]))]
    calc (r - s) / (4 * D.rMax) * ‖Q‖ ≤ r / (4 * D.rMax) * D.rMax :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity [D.hrMax_pos]))
            (D.norm_le_rMax_of_mem_frontier hQ) (norm_nonneg _)
            (div_nonneg (by linarith) (by positivity [D.hrMax_pos]))
      _ = r / 4 := by field_simp [D.hrMax_pos.ne']
  have hfl : Nat.floor (‖D.corkscrew Q r - D.corkscrew Q s‖ / (ρ / 2)) ≤
      Nat.floor (2 * r / (D.corkRadiusFactor * s)) := by
    apply Nat.floor_mono
    have h1 : ‖D.corkscrew Q r - D.corkscrew Q s‖ / (ρ / 2) ≤ (r / 4) / (ρ / 2) :=
      div_le_div_of_nonneg_right hdist (by positivity)
    have h2 : (r / 4) / (ρ / 2) = 2 * r / (D.corkRadiusFactor * s) := by
      dsimp only [ρ]; field_simp [D.corkRadiusFactor_pos.ne', hs.ne']
    linarith
  have h1 := harnack_segment hu hnn hρ hseg
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1,
      ball ((1 - t) • D.corkscrew Q r + t • D.corkscrew Q s) (4 * ρ) ⊆ U := by
    intro t ht
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have heq : (1 - t) • D.corkscrew Q r + t • D.corkscrew Q s =
        (1 - (1 - t)) • D.corkscrew Q s + (1 - t) • D.corkscrew Q r := by
      simp [sub_sub_cancel, add_comm]
    rw [heq]; exact hseg (1 - t) h1t
  have h2 := harnack_segment hu hnn hρ hseg'
  have hnn_r : 0 ≤ u (D.corkscrew Q r) :=
    hnn _ (hsub ⟨D.corkscrew_mem_openSet hQ (hs.trans_le hsr) hr_hi,
      by rw [mem_ball, dist_eq_norm]; linarith [D.dist_corkscrew_le hQ (hs.trans_le hsr).le]⟩)
  have hnn_s : 0 ≤ u (D.corkscrew Q s) :=
    hnn _ (hsub ⟨D.corkscrew_mem_openSet hQ hs (hsr.trans hr_hi),
      by rw [mem_ball, dist_eq_norm]; linarith [D.dist_corkscrew_le hQ hs.le]⟩)
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hfl 1)) hnn_r), ?_⟩
  rw [norm_sub_rev] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hfl 1)) hnn_s)

/-- Global Harnack comparability between `D.corkscrew Q r` and the origin `0` for any nonnegative
harmonic function on all of `D.openSet`. -/
theorem SmoothStarDomain.harnack_corkscrew_zero (D : SmoothStarDomain) {u : Euclid3 → ℝ}
    {Q : Euclid3} (hQ : Q ∈ frontier D.openSet) {r : ℝ} (hr : 0 < r) (hr_hi : r ≤ 2 * D.rMax)
    (hu : HarmonicOnNhd u D.openSet) (hnn : ∀ z ∈ D.openSet, 0 ≤ u z) :
    u 0 ≤ (27 : ℝ) ^ (Nat.floor (8 * D.rMax / (D.corkRadiusFactor * r)) + 1) *
        u (D.corkscrew Q r) ∧
      u (D.corkscrew Q r) ≤
        (27 : ℝ) ^ (Nat.floor (8 * D.rMax / (D.corkRadiusFactor * r)) + 1) * u 0 := by
  set ρ := D.corkRadiusFactor * r / 4
  have hρ : 0 < ρ := by positivity [D.corkRadiusFactor_pos]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      ball ((1 - t) • (0 : Euclid3) + t • D.corkscrew Q r) (4 * ρ) ⊆ D.openSet := by
    intro t ht
    simp only [smul_zero, zero_add]
    have h4ρ : 4 * ρ = D.corkRadiusFactor * r := by dsimp only [ρ]; ring
    rw [h4ρ]
    have hgt : D.gauge (t • D.corkscrew Q r) ≤ 1 - r / (4 * D.rMax) := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [zero_smul]
        have : D.gauge 0 = 0 := by simp [D.gauge_apply]
        rw [this]
        have : r / (4 * D.rMax) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity [D.hrMax_pos]) (by norm_num)]; linarith
        linarith
      · rw [D.gauge_smul ht_pos, D.corkscrew_gauge hQ hr_hi]
        have hpos : 0 ≤ 1 - r / (4 * D.rMax) := by
          have : r / (4 * D.rMax) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity [D.hrMax_pos]) (by norm_num)]; linarith
          linarith
        nlinarith [ht.2]
    have hrad : D.corkRadiusFactor * r ≤
        (1 - D.gauge (t • D.corkscrew Q r)) / D.gaugeLipConst := by
      rw [corkRadiusFactor_def]
      have h1 : r / (4 * D.rMax) ≤ 1 - D.gauge (t • D.corkscrew Q r) := by linarith
      calc 1 / (4 * D.rMax * D.gaugeLipConst) * r
          = (r / (4 * D.rMax)) / D.gaugeLipConst := by
            field_simp [D.hrMax_pos.ne', D.gaugeLipConst_pos.ne']
        _ ≤ (1 - D.gauge (t • D.corkscrew Q r)) / D.gaugeLipConst :=
            div_le_div_of_nonneg_right h1 D.gaugeLipConst_pos.le
    exact (ball_subset_ball hrad).trans (D.ball_gauge_subset_openSet _)
  have hnorm_le : ‖D.corkscrew Q r - 0‖ ≤ D.rMax := by
    rw [sub_zero]
    exact (mem_ball_zero_iff.mp (D.openSet_subset_ball_rMax
      (D.corkscrew_mem_openSet hQ hr hr_hi))).le
  have hfl : Nat.floor (‖D.corkscrew Q r - 0‖ / (ρ / 2)) ≤
      Nat.floor (8 * D.rMax / (D.corkRadiusFactor * r)) := by
    apply Nat.floor_mono
    have h1 : ‖D.corkscrew Q r - 0‖ / (ρ / 2) ≤ D.rMax / (ρ / 2) :=
      div_le_div_of_nonneg_right hnorm_le (by positivity)
    have h2 : D.rMax / (ρ / 2) = 8 * D.rMax / (D.corkRadiusFactor * r) := by
      dsimp only [ρ]; field_simp [D.corkRadiusFactor_pos.ne', hr.ne']; ring
    linarith
  have h1 := harnack_segment hu hnn hρ hseg
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1,
      ball ((1 - t) • D.corkscrew Q r + t • (0 : Euclid3)) (4 * ρ) ⊆ D.openSet := by
    intro t ht
    have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [sub_sub_cancel, add_comm] using hseg (1 - t) h1t
  have h2 := harnack_segment hu hnn hρ hseg'
  rw [norm_sub_rev] at h2
  have hnn_A : 0 ≤ u (D.corkscrew Q r) := hnn _ (D.corkscrew_mem_openSet hQ hr hr_hi)
  have hnn_0 : 0 ≤ u 0 := hnn _ D.zero_mem_openSet
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hfl 1)) hnn_A),
    h2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hfl 1)) hnn_0)⟩

/-- **Dyadic radial Harnack step**: connects `x ∈ D.openSet` radially inward to
`((1 - δ_t) / D.gauge x) • x` along the ray through `x`, with a polynomial-in-`1/(1 - D.gauge x)`
bound depending ONLY on `(D.rMin, D.rMax, D.M)`. -/
private lemma harnack_radial_inward (D : SmoothStarDomain) {U : Set Euclid3} {u : Euclid3 → ℝ}
    {x : Euclid3} (hx : x ∈ D.openSet) {δ_t : ℝ} (hδ_pos : 0 < δ_t) (hδ_hi : δ_t ≤ 1 / 2)
    (hgx_gt : 1 - δ_t < D.gauge x)
    (hray : ∀ s ∈ Icc ((1 - δ_t) / D.gauge x) 1,
      ball (s • x) ((1 - s * D.gauge x) / D.gaugeLipConst) ⊆ U)
    (hu : HarmonicOnNhd u U) (hnn : ∀ z ∈ U, 0 ≤ u z) :
    let C_step : ℝ := (27 : ℝ) ^ (Nat.floor (16 * D.rMax * D.gaugeLipConst) + 1)
    let α_H : ℝ := Real.log C_step / Real.log 2
    u x ≤ C_step * (δ_t / (1 - D.gauge x)) ^ α_H * u (((1 - δ_t) / D.gauge x) • x) := by
  intro C_step α_H
  have hgx_lt : D.gauge x < 1 := D.mem_openSet_iff.mp hx
  have hgx_pos : 0 < D.gauge x := by linarith
  have hx_ne : x ≠ 0 := fun h ↦ by
    have : D.gauge 0 = 0 := by simp [D.gauge_apply]
    rw [h, this] at hgx_pos; exact lt_irrefl 0 hgx_pos
  have hδ0_pos : 0 < 1 - D.gauge x := by linarith
  have hδ0_lt : 1 - D.gauge x < δ_t := by linarith
  have hC_ge : (1 : ℝ) ≤ C_step := one_le_pow₀ (by norm_num)
  have hstep_lemma : ∀ {s₁ s₂ : ℝ}, (1 - δ_t) / D.gauge x ≤ s₂ → s₂ ≤ s₁ → s₁ ≤ 1 →
      1 - s₂ * D.gauge x ≤ 2 * (1 - s₁ * D.gauge x) →
      u (s₁ • x) ≤ C_step * u (s₂ • x) := by
    intro s₁ s₂ hs₂_lo hs₂₁ hs₁_hi hdoub
    set δ₁ := 1 - s₁ * D.gauge x
    have hδ₁_pos : 0 < δ₁ := by
      have : s₁ * D.gauge x < 1 := by nlinarith
      linarith
    set ρ := δ₁ / (4 * D.gaugeLipConst)
    have hρ : 0 < ρ := div_pos hδ₁_pos (by positivity [D.gaugeLipConst_pos])
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
        ball ((1 - t) • (s₁ • x) + t • (s₂ • x)) (4 * ρ) ⊆ U := by
      intro t ht
      set st := (1 - t) * s₁ + t * s₂
      have hst_lo : (1 - δ_t) / D.gauge x ≤ st := by nlinarith [ht.1, ht.2]
      have hst_le : st ≤ s₁ := by nlinarith [ht.1, ht.2]
      have hst_hi : st ≤ 1 := hst_le.trans hs₁_hi
      have hcomb : (1 - t) • (s₁ • x) + t • (s₂ • x) = st • x := by
        simp only [smul_smul, ← add_smul]; rfl
      rw [hcomb]
      have hrad : 4 * ρ ≤ (1 - st * D.gauge x) / D.gaugeLipConst := by
        have h4 : 4 * ρ = δ₁ / D.gaugeLipConst := by
          dsimp only [ρ]; field_simp [D.gaugeLipConst_pos.ne']
        rw [h4]
        exact div_le_div_of_nonneg_right (by dsimp only [δ₁]; nlinarith) D.gaugeLipConst_pos.le
      exact (ball_subset_ball hrad).trans (hray st ⟨hst_lo, hst_hi⟩)
    have hdist : ‖s₂ • x - s₁ • x‖ ≤ δ₁ * D.rMax := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have hnorm : ‖x‖ = D.gauge x * D.ρ x := by
        rw [D.gauge_apply, div_mul_cancel₀ _ (D.ρ_ne_zero hx_ne)]
      have hdiff_g : (s₁ - s₂) * D.gauge x ≤ δ₁ := by dsimp only [δ₁]; linarith
      calc -(s₂ - s₁) * ‖x‖ = (s₁ - s₂) * D.gauge x * D.ρ x := by rw [hnorm]; ring
        _ ≤ δ₁ * D.rMax :=
            mul_le_mul hdiff_g (D.hρ_hi x hx_ne) (D.ρ_pos hx_ne).le hδ₁_pos.le
    have hfl : Nat.floor (‖s₂ • x - s₁ • x‖ / (ρ / 2)) ≤
        Nat.floor (16 * D.rMax * D.gaugeLipConst) := by
      apply Nat.floor_mono
      have h1 : ‖s₂ • x - s₁ • x‖ / (ρ / 2) ≤ (δ₁ * D.rMax) / (ρ / 2) :=
        div_le_div_of_nonneg_right hdist (by positivity)
      have h2 : (δ₁ * D.rMax) / (ρ / 2) = 8 * D.rMax * D.gaugeLipConst := by
        dsimp only [ρ]; field_simp [D.gaugeLipConst_pos.ne', hδ₁_pos.ne']; ring
      have h3 : 0 ≤ D.rMax * D.gaugeLipConst := by
        positivity [D.hrMax_pos, D.gaugeLipConst_pos]
      linarith
    have hseg_h := harnack_segment hu hnn hρ hseg
    have hnn_s₂ : 0 ≤ u (s₂ • x) := by
      have hmem : s₂ • x ∈ ball (s₂ • x) ((1 - s₂ * D.gauge x) / D.gaugeLipConst) :=
        mem_ball_self (div_pos (by
          have : s₂ * D.gauge x ≤ s₁ * D.gauge x := mul_le_mul_of_nonneg_right hs₂₁ hgx_pos.le
          linarith) D.gaugeLipConst_pos)
      exact hnn _ (hray s₂ ⟨hs₂_lo, hs₂₁.trans hs₁_hi⟩ hmem)
    exact hseg_h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hfl 1)) hnn_s₂)
  set ratio := δ_t / (1 - D.gauge x)
  have hratio_gt : 1 < ratio := (one_lt_div hδ0_pos).mpr hδ0_lt
  set K : ℕ := Nat.floor (Real.log ratio / Real.log 2) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2K_ge : ratio ≤ (2 : ℝ) ^ K := by
    have h1 : Real.log ratio / Real.log 2 < (K : ℝ) := by
      dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
    have h2 : Real.log ratio < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp h1
    have h3 : Real.exp (Real.log ratio) ≤ Real.exp ((K : ℝ) * Real.log 2) :=
      Real.exp_le_exp.mpr h2.le
    rw [Real.exp_log (zero_lt_one.trans hratio_gt),
      show (K : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ K) by rw [Real.log_pow],
      Real.exp_log (by positivity)] at h3
    exact h3
  let sk : ℕ → ℝ := fun k ↦
    max ((1 - δ_t) / D.gauge x) ((1 - (2 : ℝ) ^ k * (1 - D.gauge x)) / D.gauge x)
  have hsk0 : sk 0 = 1 := by
    simp only [sk, pow_zero, one_mul, sub_sub_cancel, div_self hgx_pos.ne']
    exact max_eq_right ((div_le_one hgx_pos).mpr hgx_gt.le)
  have hskK : sk K = (1 - δ_t) / D.gauge x := by
    dsimp only [sk]
    apply max_eq_left
    apply div_le_div_of_nonneg_right _ hgx_pos.le
    have : δ_t ≤ (2 : ℝ) ^ K * (1 - D.gauge x) := (div_le_iff₀ hδ0_pos).mp h2K_ge
    linarith
  have hchain : ∀ k : ℕ, u (sk 0 • x) ≤ C_step ^ k * u (sk k • x) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hle_lo : (1 - δ_t) / D.gauge x ≤ sk (m + 1) := le_max_left _ _
      have hle_m : sk (m + 1) ≤ sk m := by
        apply max_le_max le_rfl
        apply div_le_div_of_nonneg_right _ hgx_pos.le
        have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
        nlinarith
      have hle_one : sk m ≤ 1 := by
        apply max_le ((div_le_one hgx_pos).mpr hgx_gt.le)
        rw [div_le_one hgx_pos]
        have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
        nlinarith
      have hdoub : 1 - sk (m + 1) * D.gauge x ≤ 2 * (1 - sk m * D.gauge x) := by
        have h1 : sk m * D.gauge x =
            max (1 - δ_t) (1 - (2 : ℝ) ^ m * (1 - D.gauge x)) := by
          dsimp only [sk]
          rw [max_mul_of_nonneg _ _ hgx_pos.le, div_mul_cancel₀ _ hgx_pos.ne',
            div_mul_cancel₀ _ hgx_pos.ne']
        have h2 : sk (m + 1) * D.gauge x =
            max (1 - δ_t) (1 - (2 : ℝ) ^ (m + 1) * (1 - D.gauge x)) := by
          dsimp only [sk]
          rw [max_mul_of_nonneg _ _ hgx_pos.le, div_mul_cancel₀ _ hgx_pos.ne',
            div_mul_cancel₀ _ hgx_pos.ne']
        rw [h1, h2]
        rcases le_total (1 - δ_t) (1 - (2 : ℝ) ^ m * (1 - D.gauge x)) with hcm | hcm
        · rw [max_eq_right hcm]
          have hlo2 : 1 - (2 : ℝ) ^ (m + 1) * (1 - D.gauge x) ≤
              max (1 - δ_t) (1 - (2 : ℝ) ^ (m + 1) * (1 - D.gauge x)) := le_max_right _ _
          have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
          rw [hpow] at hlo2 ⊢; linarith
        · rw [max_eq_left hcm]
          have hlo2 : 1 - δ_t ≤
              max (1 - δ_t) (1 - (2 : ℝ) ^ (m + 1) * (1 - D.gauge x)) := le_max_left _ _
          linarith
      have hstep_m := hstep_lemma hle_lo hle_m hle_one hdoub
      calc u (sk 0 • x) ≤ C_step ^ m * u (sk m • x) := ih
        _ ≤ C_step ^ m * (C_step * u (sk (m + 1) • x)) :=
            mul_le_mul_of_nonneg_left hstep_m (pow_nonneg (zero_le_one.trans hC_ge) m)
        _ = C_step ^ (m + 1) * u (sk (m + 1) • x) := by ring
  have hCK_le : C_step ^ K ≤ C_step * ratio ^ α_H := by
    have hK_le : (K : ℝ) - 1 ≤ Real.log ratio / Real.log 2 := by
      dsimp only [K]
      push_cast
      linarith [Nat.floor_le (div_nonneg (Real.log_nonneg hratio_gt.le) hlog2.le)]
    have hC_pos : 0 < C_step := zero_lt_one.trans_le hC_ge
    have hpow_eq : C_step ^ (K - 1) ≤ ratio ^ α_H := by
      rw [← Real.rpow_natCast C_step (K - 1), Real.rpow_def_of_pos hC_pos,
        Real.rpow_def_of_pos (zero_lt_one.trans hratio_gt)]
      apply Real.exp_le_exp.mpr
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        dsimp only [K]; rw [Nat.add_sub_cancel]; push_cast; ring
      rw [hcast]
      dsimp only [α_H]
      have h1 : ((K : ℝ) - 1) * Real.log C_step ≤
          (Real.log ratio / Real.log 2) * Real.log C_step :=
        mul_le_mul_of_nonneg_right hK_le (Real.log_nonneg hC_ge)
      linarith [show (Real.log ratio / Real.log 2) * Real.log C_step =
          Real.log ratio * (Real.log C_step / Real.log 2) by ring]
    have hK_split : C_step ^ K = C_step * C_step ^ (K - 1) := by
      dsimp only [K]; rw [Nat.add_sub_cancel, pow_succ, mul_comm]
    rw [hK_split]
    exact mul_le_mul_of_nonneg_left hpow_eq hC_pos.le
  have hnn_end : 0 ≤ u (((1 - δ_t) / D.gauge x) • x) := by
    have hmem : ((1 - δ_t) / D.gauge x) • x ∈
        ball (((1 - δ_t) / D.gauge x) • x)
          ((1 - ((1 - δ_t) / D.gauge x) * D.gauge x) / D.gaugeLipConst) :=
      mem_ball_self (by
        rw [div_mul_cancel₀ _ hgx_pos.ne', sub_sub_cancel]; positivity [D.gaugeLipConst_pos])
    exact hnn _ (hray _ ⟨le_rfl, (div_le_one hgx_pos).mpr hgx_gt.le⟩ hmem)
  have hmain := hchain K
  rw [hsk0, one_smul, hskK] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_right hCK_le hnn_end)

/-- **Spherical-geodesic polygonal Harnack chain**: connects the ray-corkscrew point
`((1 - r / (4 * D.rMax)) / D.gauge x) • x` to `D.corkscrew Q₀ r` inside
`D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r)`. -/
private lemma harnack_spherical_arc (D : SmoothStarDomain) {Q₀ : Euclid3}
    (hQ₀ : Q₀ ∈ frontier D.openSet) {r : ℝ} (hr : 0 < r)
    (hκr : D.harnackScaleFactor * r ≤ D.rMin / 2) {u : Euclid3 → ℝ}
    (hu : HarmonicOnNhd u (D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r)))
    (hnn : ∀ z ∈ D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r), 0 ≤ u z)
    {x : Euclid3} (hx : x ∈ D.openSet ∩ ball Q₀ r) :
    let P₀ : Euclid3 := ((1 - r / (4 * D.rMax)) / D.gauge x) • x
    let N_arc : ℕ :=
      Nat.floor (64 * (2 * D.M + 2 * D.rMax) / (D.rMin * D.corkRadiusFactor)) + 1
    0 < D.gauge x ∧
    P₀ ∈ D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r) ∧
    ‖P₀ - Q₀‖ < (D.harnackScaleFactor - 1) * r ∧
    u P₀ ≤ (27 : ℝ) ^ N_arc * u (D.corkscrew Q₀ r) ∧
    0 ≤ u (D.corkscrew Q₀ r) := by
  intro P₀ N_arc
  have hκ4 : 4 ≤ D.harnackScaleFactor := D.harnackScaleFactor_ge_four
  have hr_le_rMin8 : r ≤ D.rMin / 8 := by
    have h1 : 4 * r ≤ D.harnackScaleFactor * r := mul_le_mul_of_nonneg_right hκ4 hr.le
    linarith
  have hr_le_2rMax : r ≤ 2 * D.rMax := by linarith [D.hrMin_le_rMax]
  set U : Set Euclid3 := D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r)
  set δ_t : ℝ := r / (4 * D.rMax)
  have hδ_pos : 0 < δ_t := div_pos hr (by positivity [D.hrMax_pos])
  have hδ_hi : δ_t ≤ 1 / 2 := by
    dsimp only [δ_t]
    rw [div_le_div_iff₀ (by positivity [D.hrMax_pos]) (by norm_num)]
    linarith
  have hx_norm_ge : D.rMin / 2 ≤ ‖x‖ := by
    have h1 : D.rMin ≤ ‖Q₀‖ := D.norm_ge_rMin_of_mem_frontier hQ₀
    have h2 : ‖x - Q₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx.2
    have htri : ‖Q₀‖ ≤ ‖x‖ + ‖x - Q₀‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (Q₀ - x) x |>.trans_eq (by rw [norm_sub_rev, add_comm])
    linarith
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (by linarith [D.hrMin_pos])
  have hQ₀_ne : Q₀ ≠ 0 := D.frontier_subset_compl_zero hQ₀
  let θ_x : sphere (0 : Euclid3) 1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hx_ne).ne']⟩
  let θ₀ : sphere (0 : Euclid3) 1 := ⟨‖Q₀‖⁻¹ • Q₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_pos_iff.mpr hQ₀_ne).ne']⟩
  have hQ₀_eq : D.bdryMap θ₀ = Q₀ := by
    rw [D.bdryMap_apply]
    change D.ρ (‖Q₀‖⁻¹ • Q₀) • (‖Q₀‖⁻¹ • Q₀) = Q₀
    rw [D.hρ_hom ‖Q₀‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hQ₀_ne)) Q₀ hQ₀_ne,
      ← D.norm_eq_ρ_of_mem_frontier hQ₀, smul_smul,
      mul_inv_cancel₀ (norm_pos_iff.mpr hQ₀_ne).ne', one_smul]
  have hθ_dist : ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ≤ 4 * r / D.rMin := by
    have h1 : ‖x - Q₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx.2
    have hdiff : (θ_x : Euclid3) - (θ₀ : Euclid3) =
        ‖x‖⁻¹ • (x - Q₀) + (‖x‖⁻¹ - ‖Q₀‖⁻¹) • Q₀ := by
      simp only [θ_x, θ₀, smul_sub, sub_smul]; abel
    have hnorm_diff : |‖x‖⁻¹ - ‖Q₀‖⁻¹| * ‖Q₀‖ = |‖Q₀‖ - ‖x‖| / ‖x‖ := by
      have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hQn : 0 < ‖Q₀‖ := norm_pos_iff.mpr hQ₀_ne
      rw [show ‖x‖⁻¹ - ‖Q₀‖⁻¹ = (‖Q₀‖ - ‖x‖) / (‖x‖ * ‖Q₀‖) by field_simp [hxn.ne', hQn.ne'],
        abs_div, abs_of_pos (mul_pos hxn hQn)]
      field_simp [hxn.ne', hQn.ne']
    calc ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖
        ≤ ‖‖x‖⁻¹ • (x - Q₀)‖ + ‖(‖x‖⁻¹ - ‖Q₀‖⁻¹) • Q₀‖ := by rw [hdiff]; exact norm_add_le _ _
      _ = ‖x - Q₀‖ / ‖x‖ + |‖Q₀‖ - ‖x‖| / ‖x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            Real.norm_eq_abs, hnorm_diff, inv_mul_eq_div]
      _ ≤ 2 * ‖x - Q₀‖ / ‖x‖ := by
          have habs : |‖Q₀‖ - ‖x‖| ≤ ‖x - Q₀‖ := by
            rw [abs_sub_comm]; exact abs_norm_sub_norm_le x Q₀
          have hle := div_le_div_of_nonneg_right habs (norm_nonneg x)
          have h2 : 2 * ‖x - Q₀‖ / ‖x‖ = ‖x - Q₀‖ / ‖x‖ + ‖x - Q₀‖ / ‖x‖ := by ring
          linarith
      _ ≤ 2 * r / (D.rMin / 2) :=
          div_le_div₀ (by positivity) (by linarith) (half_pos D.hrMin_pos) hx_norm_ge
      _ = 4 * r / D.rMin := by ring
  have hθ_le_half : ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ≤ 1 / 2 := by
    calc ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ≤ 4 * r / D.rMin := hθ_dist
      _ ≤ 4 * (D.rMin / 8) / D.rMin := div_le_div_of_nonneg_right (by linarith) D.hrMin_pos.le
      _ = 1 / 2 := by field_simp [D.hrMin_pos.ne']; ring
  let w_arc : ℝ → Euclid3 := fun t ↦ (1 - t) • (θ_x : Euclid3) + t • (θ₀ : Euclid3)
  have hw_norm_ge : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖w_arc t‖ := fun t ht ↦ by
    have hdiff : w_arc t - (θ₀ : Euclid3) = (1 - t) • ((θ_x : Euclid3) - (θ₀ : Euclid3)) := by
      simp only [w_arc, sub_smul, smul_sub, one_smul]; abel
    have h1 : ‖w_arc t - (θ₀ : Euclid3)‖ ≤ 1 / 2 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      calc (1 - t) * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ≤ 1 * (1 / 2) :=
            mul_le_mul (by linarith [ht.1]) hθ_le_half (norm_nonneg _) zero_le_one
        _ = 1 / 2 := one_mul _
    have htri : ‖(θ₀ : Euclid3)‖ ≤ ‖w_arc t‖ + ‖w_arc t - (θ₀ : Euclid3)‖ := by
      simpa [sub_add_cancel] using
        (norm_add_le ((θ₀ : Euclid3) - w_arc t) (w_arc t)).trans_eq
          (by rw [norm_sub_rev, add_comm])
    rw [mem_sphere_zero_iff_norm.mp θ₀.2] at htri
    linarith
  let θ_arc : ℝ → sphere (0 : Euclid3) 1 := fun t ↦
    if ht : t ∈ Icc (0 : ℝ) 1 then
      ⟨‖w_arc t‖⁻¹ • w_arc t, by
        have hpos : 0 < ‖w_arc t‖ := by linarith [hw_norm_ge t ht]
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']⟩
    else θ₀
  have hθ_arc_0 : θ_arc 0 = θ_x := by
    ext1
    simp only [θ_arc, left_mem_Icc.mpr zero_le_one, ↓reduceDIte, w_arc, sub_zero, one_smul,
      zero_smul, add_zero, mem_sphere_zero_iff_norm.mp θ_x.2, inv_one]
  have hθ_arc_1 : θ_arc 1 = θ₀ := by
    ext1
    simp only [θ_arc, right_mem_Icc.mpr zero_le_one, ↓reduceDIte, w_arc, sub_self, zero_smul,
      one_smul, zero_add, mem_sphere_zero_iff_norm.mp θ₀.2, inv_one]
  have hθ_arc_lip : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ‖(θ_arc s : Euclid3) - (θ_arc t : Euclid3)‖ ≤
        4 * |s - t| * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ := by
    intro s t hs ht
    simp only [θ_arc, hs, ht, ↓reduceDIte]
    have hns : 1 / 2 ≤ ‖w_arc s‖ := hw_norm_ge s hs
    have hnt : 1 / 2 ≤ ‖w_arc t‖ := hw_norm_ge t ht
    have hw_diff : ‖w_arc s - w_arc t‖ = |s - t| * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ := by
      have heq : w_arc s - w_arc t = (t - s) • ((θ_x : Euclid3) - (θ₀ : Euclid3)) := by
        simp only [w_arc, sub_smul, smul_sub, one_smul]; abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have hsplit : ‖w_arc s‖⁻¹ • w_arc s - ‖w_arc t‖⁻¹ • w_arc t =
        ‖w_arc s‖⁻¹ • (w_arc s - w_arc t) + (‖w_arc s‖⁻¹ - ‖w_arc t‖⁻¹) • w_arc t := by
      simp [smul_sub, sub_smul]
    have hnorm2 : |‖w_arc s‖⁻¹ - ‖w_arc t‖⁻¹| * ‖w_arc t‖ =
        |‖w_arc t‖ - ‖w_arc s‖| / ‖w_arc s‖ := by
      have hsp : 0 < ‖w_arc s‖ := by linarith
      have htp : 0 < ‖w_arc t‖ := by linarith
      rw [show ‖w_arc s‖⁻¹ - ‖w_arc t‖⁻¹ = (‖w_arc t‖ - ‖w_arc s‖) / (‖w_arc s‖ * ‖w_arc t‖) by
          field_simp [hsp.ne', htp.ne'], abs_div, abs_of_pos (mul_pos hsp htp)]
      field_simp [hsp.ne', htp.ne']
    calc ‖‖w_arc s‖⁻¹ • w_arc s - ‖w_arc t‖⁻¹ • w_arc t‖
        ≤ ‖‖w_arc s‖⁻¹ • (w_arc s - w_arc t)‖ + ‖(‖w_arc s‖⁻¹ - ‖w_arc t‖⁻¹) • w_arc t‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = ‖w_arc s - w_arc t‖ / ‖w_arc s‖ + |‖w_arc t‖ - ‖w_arc s‖| / ‖w_arc s‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
            Real.norm_eq_abs, hnorm2, inv_mul_eq_div]
      _ ≤ 2 * ‖w_arc s - w_arc t‖ / ‖w_arc s‖ := by
          have := abs_norm_sub_norm_le (w_arc t) (w_arc s)
          rw [norm_sub_rev] at this
          have hle := div_le_div_of_nonneg_right this (by linarith : (0 : ℝ) ≤ ‖w_arc s‖)
          have h2 : 2 * ‖w_arc s - w_arc t‖ / ‖w_arc s‖ =
              ‖w_arc s - w_arc t‖ / ‖w_arc s‖ + ‖w_arc s - w_arc t‖ / ‖w_arc s‖ := by ring
          linarith
      _ ≤ 2 * ‖w_arc s - w_arc t‖ / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hns
      _ = 4 * |s - t| * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ := by rw [hw_diff]; ring
  let P_arc : ℝ → Euclid3 := fun t ↦ D.corkscrew (D.bdryMap (θ_arc t)) r
  have hθ_t0 : ∀ t ∈ Icc (0 : ℝ) 1, ‖(θ_arc t : Euclid3) - (θ₀ : Euclid3)‖ ≤ 4 * r / D.rMin := by
    intro t ht
    have h2 : ‖w_arc t - (θ₀ : Euclid3)‖ ≤ ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ := by
      have heq : w_arc t - (θ₀ : Euclid3) = (1 - t) • ((θ_x : Euclid3) - (θ₀ : Euclid3)) := by
        simp only [w_arc, sub_smul, smul_sub, one_smul]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
    have hnt : 1 / 2 ≤ ‖w_arc t‖ := hw_norm_ge t ht
    have hsq1 : ‖w_arc t‖ * ‖(θ_arc t : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 ≤
        ‖w_arc t - (θ₀ : Euclid3)‖ ^ 2 := by
      have htp : 0 < ‖w_arc t‖ := by linarith
      simp only [θ_arc, ht, ↓reduceDIte]
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr htp.le), inv_mul_cancel₀ htp.ne',
        mem_sphere_zero_iff_norm.mp θ₀.2, inner_smul_left, conj_trivial]
      have hmul : ‖w_arc t‖ *
          (1 ^ 2 - 2 * (‖w_arc t‖⁻¹ * ⟪w_arc t, (θ₀ : Euclid3)⟫_ℝ) + 1 ^ 2) =
          2 * ‖w_arc t‖ - 2 * ⟪w_arc t, (θ₀ : Euclid3)⟫_ℝ := by
        field_simp [htp.ne']; ring
      rw [hmul]
      nlinarith [sq_nonneg (‖w_arc t‖ - 1)]
    have hsq2 : ‖x‖ * ‖Q₀‖ * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 ≤ ‖x - Q₀‖ ^ 2 := by
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hQp : 0 < ‖Q₀‖ := norm_pos_iff.mpr hQ₀_ne
      rw [norm_sub_sq_real, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp θ_x.2,
        mem_sphere_zero_iff_norm.mp θ₀.2]
      have hin : ⟪(θ_x : Euclid3), (θ₀ : Euclid3)⟫_ℝ = (‖x‖ * ‖Q₀‖)⁻¹ * ⟪x, Q₀⟫_ℝ := by
        simp only [θ_x, θ₀, inner_smul_left, inner_smul_right, conj_trivial]; ring
      rw [hin]
      have hmul : ‖x‖ * ‖Q₀‖ * (1 ^ 2 - 2 * ((‖x‖ * ‖Q₀‖)⁻¹ * ⟪x, Q₀⟫_ℝ) + 1 ^ 2) =
          2 * ‖x‖ * ‖Q₀‖ - 2 * ⟪x, Q₀⟫_ℝ := by
        field_simp [hxp.ne', hQp.ne']; ring
      rw [hmul]
      nlinarith [sq_nonneg (‖x‖ - ‖Q₀‖)]
    have hxq_ge : D.rMin ^ 2 / 2 ≤ ‖x‖ * ‖Q₀‖ := by
      have hQge := D.norm_ge_rMin_of_mem_frontier hQ₀
      calc D.rMin ^ 2 / 2 = (D.rMin / 2) * D.rMin := by ring
        _ ≤ ‖x‖ * ‖Q₀‖ := mul_le_mul hx_norm_ge hQge D.hrMin_pos.le (norm_nonneg x)
    have h1x : ‖x - Q₀‖ ≤ r :=
      (show ‖x - Q₀‖ < r by simpa [mem_ball, dist_eq_norm] using hx.2).le
    have hsq_fin : ‖(θ_arc t : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 ≤ (4 * r / D.rMin) ^ 2 := by
      have hA : ‖(θ_arc t : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 ≤
          2 * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 := by
        have h2sq : ‖w_arc t - (θ₀ : Euclid3)‖ ^ 2 ≤ ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
        have hmul1 : (1 / 2 : ℝ) * ‖(θ_arc t : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 ≤
            ‖w_arc t‖ * ‖(θ_arc t : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hnt (sq_nonneg _)
        linarith [hmul1, hsq1, h2sq]
      have hB : ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 ≤ 2 * r ^ 2 / D.rMin ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos D.hrMin_pos)]
        have h1sq : ‖x - Q₀‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1x 2
        have hmul2 : (D.rMin ^ 2 / 2) * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 ≤
            ‖x‖ * ‖Q₀‖ * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hxq_ge (sq_nonneg _)
        linarith [hmul2, hsq2, h1sq]
      have hC : 4 * r ^ 2 / D.rMin ^ 2 ≤ (4 * r / D.rMin) ^ 2 := by
        rw [div_pow, mul_pow]; gcongr; norm_num
      have h2B : 2 * (2 * r ^ 2 / D.rMin ^ 2) = 4 * r ^ 2 / D.rMin ^ 2 := by ring
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity [D.hrMin_pos]) hsq_fin
  have hP_ball : ∀ t ∈ Icc (0 : ℝ) 1, ball (P_arc t) (D.corkRadiusFactor * r) ⊆ U := by
    intro t ht
    have hsub1 := D.ball_corkscrew_subset (D.bdryMap_mem_frontier (θ_arc t)) hr hr_le_2rMax
    refine hsub1.trans (inter_subset_inter_right _ ?_)
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hbd_dist : ‖D.bdryMap (θ_arc t) - Q₀‖ ≤ (2 * D.M + 2 * D.rMax) * (4 * r / D.rMin) := by
      rw [← hQ₀_eq]
      exact (D.bdryMap_dist_upper (θ_arc t) θ₀).trans
        (mul_le_mul_of_nonneg_left (hθ_t0 t ht) (by positivity [D.hM_nonneg, D.hrMax_pos]))
    have htri : ‖z - Q₀‖ ≤ ‖z - D.bdryMap (θ_arc t)‖ + ‖D.bdryMap (θ_arc t) - Q₀‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (z - D.bdryMap (θ_arc t)) (D.bdryMap (θ_arc t) - Q₀)
    have hκ_exp : D.harnackScaleFactor * r =
        4 * r + (2 * D.M + 2 * D.rMax) * (4 * r / D.rMin) := by
      rw [D.harnackScaleFactor_def]; ring
    linarith
  have harc_chain : u (P_arc 0) ≤ (27 : ℝ) ^ N_arc * u (D.corkscrew Q₀ r) := by
    have hN_pos : (0 : ℝ) < (N_arc : ℝ) := by positivity
    have hN_gt : 64 * (2 * D.M + 2 * D.rMax) / (D.rMin * D.corkRadiusFactor) < (N_arc : ℝ) := by
      dsimp only [N_arc]; push_cast; exact Nat.lt_floor_add_one _
    have hstep_arc : ∀ k : ℕ, k < N_arc →
        u (P_arc ((k : ℝ) / (N_arc : ℝ))) ≤
          27 * u (P_arc (((k + 1 : ℕ) : ℝ) / (N_arc : ℝ))) := by
      intro k hk
      set t₁ := (k : ℝ) / (N_arc : ℝ)
      set t₂ := ((k + 1 : ℕ) : ℝ) / (N_arc : ℝ)
      have ht₁ : t₁ ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk.le)⟩
      have ht₂ : t₂ ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩
      have hball : ball (P_arc t₁) (4 * (D.corkRadiusFactor * r / 4)) ⊆ U := by
        rw [show 4 * (D.corkRadiusFactor * r / 4) = D.corkRadiusFactor * r by ring]
        exact hP_ball t₁ ht₁
      have hdist_P : ‖P_arc t₂ - P_arc t₁‖ < D.corkRadiusFactor * r / 4 := by
        have ht_diff : |t₂ - t₁| = 1 / (N_arc : ℝ) := by
          dsimp only [t₁, t₂]
          rw [show ((k + 1 : ℕ) : ℝ) / (N_arc : ℝ) - (k : ℝ) / (N_arc : ℝ) = 1 / (N_arc : ℝ) by
            push_cast; ring, abs_of_pos (by positivity)]
        have hθ_step : ‖(θ_arc t₂ : Euclid3) - (θ_arc t₁ : Euclid3)‖ ≤
            16 * r / (D.rMin * (N_arc : ℝ)) := by
          calc ‖(θ_arc t₂ : Euclid3) - (θ_arc t₁ : Euclid3)‖
              ≤ 4 * |t₂ - t₁| * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ := hθ_arc_lip t₂ t₁ ht₂ ht₁
            _ = (4 / (N_arc : ℝ)) * ‖(θ_x : Euclid3) - (θ₀ : Euclid3)‖ := by rw [ht_diff]; ring
            _ ≤ (4 / (N_arc : ℝ)) * (4 * r / D.rMin) :=
                mul_le_mul_of_nonneg_left hθ_dist (by positivity)
            _ = 16 * r / (D.rMin * (N_arc : ℝ)) := by ring
        have hsc : |1 - r / (4 * D.rMax)| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [hδ_hi])]; linarith [hδ_pos]
        have hP_diff : P_arc t₂ - P_arc t₁ =
            (1 - r / (4 * D.rMax)) • (D.bdryMap (θ_arc t₂) - D.bdryMap (θ_arc t₁)) := by
          simp only [P_arc, SmoothStarDomain.corkscrew_def, smul_sub]
        have hbd_step : ‖D.bdryMap (θ_arc t₂) - D.bdryMap (θ_arc t₁)‖ ≤
            (2 * D.M + 2 * D.rMax) * (16 * r / (D.rMin * (N_arc : ℝ))) :=
          (D.bdryMap_dist_upper (θ_arc t₂) (θ_arc t₁)).trans
            (mul_le_mul_of_nonneg_left hθ_step (by positivity [D.hM_nonneg, D.hrMax_pos]))
        have hstrict : (2 * D.M + 2 * D.rMax) * (16 * r / (D.rMin * (N_arc : ℝ))) <
            D.corkRadiusFactor * r / 4 := by
          have hmul : 64 * (2 * D.M + 2 * D.rMax) <
              (N_arc : ℝ) * (D.rMin * D.corkRadiusFactor) :=
            (div_lt_iff₀ (mul_pos D.hrMin_pos D.corkRadiusFactor_pos)).mp hN_gt
          rw [mul_div_assoc', div_lt_div_iff₀ (mul_pos D.hrMin_pos hN_pos) (by norm_num)]
          have h1 : (2 * D.M + 2 * D.rMax) * (16 * r) * 4 =
              64 * (2 * D.M + 2 * D.rMax) * r := by ring
          have h2 : D.corkRadiusFactor * r * (D.rMin * (N_arc : ℝ)) =
              (N_arc : ℝ) * (D.rMin * D.corkRadiusFactor) * r := by ring
          rw [h1, h2]
          exact mul_lt_mul_of_pos_right hmul hr
        calc ‖P_arc t₂ - P_arc t₁‖
            = |1 - r / (4 * D.rMax)| * ‖D.bdryMap (θ_arc t₂) - D.bdryMap (θ_arc t₁)‖ := by
              rw [hP_diff, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 * ‖D.bdryMap (θ_arc t₂) - D.bdryMap (θ_arc t₁)‖ :=
              mul_le_mul_of_nonneg_right hsc (norm_nonneg _)
          _ = ‖D.bdryMap (θ_arc t₂) - D.bdryMap (θ_arc t₁)‖ := one_mul _
          _ ≤ (2 * D.M + 2 * D.rMax) * (16 * r / (D.rMin * (N_arc : ℝ))) := hbd_step
          _ < D.corkRadiusFactor * r / 4 := hstrict
      have hhar := (hu.mono hball).le_three_pow_mul_of_nonneg (fun z hz ↦ hnn z (hball hz))
        (mem_ball_self (by positivity [D.corkRadiusFactor_pos]))
        (by simpa [mem_ball, dist_eq_norm] using hdist_P)
      rw [finrank_euclideanSpace_fin] at hhar
      norm_num at hhar; exact hhar
    have hind : ∀ k : ℕ, k ≤ N_arc →
        u (P_arc (((N_arc - k : ℕ) : ℝ) / (N_arc : ℝ))) ≤ (27 : ℝ) ^ k * u (P_arc 1) := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        have hm : m ≤ N_arc := Nat.le_of_succ_le hk
        have hlt : N_arc - (m + 1) < N_arc :=
          Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) (Nat.succ_pos m)
        have hsucc : N_arc - (m + 1) + 1 = N_arc - m := by omega
        calc u (P_arc (((N_arc - (m + 1) : ℕ) : ℝ) / (N_arc : ℝ)))
            ≤ 27 * u (P_arc (((N_arc - (m + 1) + 1 : ℕ) : ℝ) / (N_arc : ℝ))) :=
              hstep_arc (N_arc - (m + 1)) hlt
          _ = 27 * u (P_arc (((N_arc - m : ℕ) : ℝ) / (N_arc : ℝ))) := by rw [hsucc]
          _ ≤ 27 * ((27 : ℝ) ^ m * u (P_arc 1)) :=
              mul_le_mul_of_nonneg_left (ih hm) (by norm_num)
          _ = (27 : ℝ) ^ (m + 1) * u (P_arc 1) := by ring
    have hP1 : P_arc 1 = D.corkscrew Q₀ r := by
      simp only [P_arc, hθ_arc_1, hQ₀_eq]
    simpa [Nat.sub_self, hP1] using hind N_arc le_rfl
  have hgx_pos : 0 < D.gauge x := by
    rw [D.gauge_apply]; exact div_pos (norm_pos_iff.mpr hx_ne) (D.ρ_pos hx_ne)
  have hP0_eq : P_arc 0 = P₀ := by
    have hbd0 : D.bdryMap θ_x = (D.gauge x)⁻¹ • x := by
      rw [D.bdryMap_apply]
      change D.ρ (‖x‖⁻¹ • x) • (‖x‖⁻¹ • x) = (D.gauge x)⁻¹ • x
      rw [D.hρ_hom ‖x‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hx_ne)) x hx_ne, smul_smul,
        D.gauge_apply, inv_div, div_eq_mul_inv]
    simp only [P_arc, P₀, hθ_arc_0, hbd0, SmoothStarDomain.corkscrew_def, smul_smul,
      div_eq_mul_inv]
  have hP0_mem : P₀ ∈ U := by
    rw [← hP0_eq]
    exact hP_ball 0 (left_mem_Icc.mpr zero_le_one)
      (mem_ball_self (by positivity [D.corkRadiusFactor_pos]))
  have hP0_dist : ‖P₀ - Q₀‖ < (D.harnackScaleFactor - 1) * r := by
    rw [← hP0_eq]
    have h1 : ‖P_arc 0 - D.bdryMap θ_x‖ ≤ r / 4 := by
      simpa [P_arc, hθ_arc_0] using D.dist_corkscrew_le (D.bdryMap_mem_frontier θ_x) hr.le
    have h2 : ‖D.bdryMap θ_x - Q₀‖ ≤ (2 * D.M + 2 * D.rMax) * (4 * r / D.rMin) := by
      rw [← hQ₀_eq]
      exact (D.bdryMap_dist_upper θ_x θ₀).trans
        (mul_le_mul_of_nonneg_left
          (by simpa [hθ_arc_0] using hθ_t0 0 (left_mem_Icc.mpr zero_le_one))
          (by positivity [D.hM_nonneg, D.hrMax_pos]))
    have htri : ‖P_arc 0 - Q₀‖ ≤ ‖P_arc 0 - D.bdryMap θ_x‖ + ‖D.bdryMap θ_x - Q₀‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (P_arc 0 - D.bdryMap θ_x) (D.bdryMap θ_x - Q₀)
    have hκ_exp : (D.harnackScaleFactor - 1) * r =
        3 * r + (2 * D.M + 2 * D.rMax) * (4 * r / D.rMin) := by
      rw [D.harnackScaleFactor_def]; ring
    linarith
  have hnn_cork : 0 ≤ u (D.corkscrew Q₀ r) := by
    have hsub1 := hP_ball 1 (right_mem_Icc.mpr zero_le_one)
    have hP1 : P_arc 1 = D.corkscrew Q₀ r := by simp only [P_arc, hθ_arc_1, hQ₀_eq]
    rw [hP1] at hsub1
    exact hnn _ (hsub1 (mem_ball_self (by positivity [D.corkRadiusFactor_pos])))
  rw [hP0_eq] at harc_chain
  exact ⟨hgx_pos, hP0_mem, hP0_dist, harc_chain, hnn_cork⟩

/-- **Local polynomial Harnack chain**: there exist constants `C_H > 0`, `α_H > 0` depending only on
`(rMin, rMax, M)` such that for any `SmoothStarDomain` with those parameters, any `Q₀ ∈ ∂D`, any
`r > 0` with `D.harnackScaleFactor * r ≤ rMin / 2`, any `u ≥ 0` harmonic on
`D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r)`, and any `x ∈ D.openSet ∩ ball Q₀ r`:
`u x ≤ C_H * (r / (1 - D.gauge x)) ^ α_H * u (D.corkscrew Q₀ r)`. -/
theorem exists_local_harnack_chain {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_H > 0, ∃ α_H > (0 : ℝ),
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → D.harnackScaleFactor * r ≤ rMin / 2 →
      ∀ {u : Euclid3 → ℝ},
        HarmonicOnNhd u (D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r)) →
        (∀ z ∈ D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r), 0 ≤ u z) →
        ∀ x ∈ D.openSet ∩ ball Q₀ r,
          u x ≤ C_H * (r / (1 - D.gauge x)) ^ α_H * u (D.corkscrew Q₀ r) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  set L_g : ℝ := Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hLg_pos : 0 < L_g :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos hrMin)
  set c_cork : ℝ := 1 / (4 * rMax * L_g)
  have hc_pos : 0 < c_cork := div_pos one_pos (by positivity)
  set κ : ℝ := 4 * (1 + (2 * M + 2 * rMax) / rMin)
  have hκ_ge4 : 4 ≤ κ := by
    have : 0 ≤ (2 * M + 2 * rMax) / rMin := by positivity
    linarith
  set C_step : ℝ := (27 : ℝ) ^ (Nat.floor (16 * rMax * L_g) + 1)
  have hC_step_gt1 : 1 < C_step :=
    one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  set α_H : ℝ := Real.log C_step / Real.log 2
  have hα_pos : 0 < α_H := div_pos (Real.log_pos hC_step_gt1) (Real.log_pos one_lt_two)
  set N_arc : ℕ := Nat.floor (64 * (2 * M + 2 * rMax) / (rMin * c_cork)) + 1
  set N_rad : ℕ := Nat.floor (8 * κ / c_cork) + 1
  set C_arc : ℝ := (27 : ℝ) ^ N_arc
  set C_rad : ℝ := (27 : ℝ) ^ N_rad
  set C_H : ℝ :=
    max (C_step * (1 / (4 * rMax)) ^ α_H * C_arc) (C_rad * C_arc * L_g ^ α_H)
  have hC_H_pos : 0 < C_H :=
    lt_max_of_lt_left (by positivity [zero_lt_one.trans hC_step_gt1])
  refine ⟨C_H, hC_H_pos, α_H, hα_pos,
    fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr hκr {u} hu hnn x hx ↦ ?_⟩
  have hκ_eq : D.harnackScaleFactor = κ := by rw [D.harnackScaleFactor_def, hDmin, hDmax, hDM]
  have hLg_eq : D.gaugeLipConst = L_g := by rw [D.gaugeLipConst_def, hDmin, hDM]
  have hc_eq : D.corkRadiusFactor = c_cork := by rw [D.corkRadiusFactor_def, hDmax, hLg_eq]
  have hr_le_2rMax : r ≤ 2 * D.rMax := by
    have h1 : 4 * r ≤ D.harnackScaleFactor * r :=
      mul_le_mul_of_nonneg_right D.harnackScaleFactor_ge_four hr.le
    rw [hDmax]; linarith
  set U : Set Euclid3 := D.openSet ∩ ball Q₀ (D.harnackScaleFactor * r)
  set δ_t : ℝ := r / (4 * D.rMax)
  have hδ_pos : 0 < δ_t := div_pos hr (by positivity [D.hrMax_pos])
  have hδ_hi : δ_t ≤ 1 / 2 := by
    dsimp only [δ_t]
    rw [div_le_div_iff₀ (by positivity [D.hrMax_pos]) (by norm_num)]
    linarith
  obtain ⟨hgx_pos, hP0_mem, hP0_dist, harc_chain_raw, hnn_cork⟩ :=
    harnack_spherical_arc D hQ₀ hr (hDmin.symm ▸ hκr) hu hnn hx
  set P₀ : Euclid3 := ((1 - δ_t) / D.gauge x) • x
  have harc_chain : u P₀ ≤ C_arc * u (D.corkscrew Q₀ r) := by
    have hNeq : Nat.floor (64 * (2 * D.M + 2 * D.rMax) / (D.rMin * D.corkRadiusFactor)) + 1 =
        N_arc := by rw [hDmin, hDmax, hDM, hc_eq]
    rw [hNeq] at harc_chain_raw
    exact harc_chain_raw
  have hgx_lt : D.gauge x < 1 := D.mem_openSet_iff.mp hx.1
  have hx_dist_big : ‖x - Q₀‖ < (D.harnackScaleFactor - 1) * r := by
    have h1 : ‖x - Q₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx.2
    exact h1.trans_le (le_mul_of_one_le_left hr.le (by linarith [D.harnackScaleFactor_ge_four]))
  have hseg_ball : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖((1 - τ) • P₀ + τ • x) - Q₀‖ < (D.harnackScaleFactor - 1) * r := by
    intro τ hτ
    have hdiff : ((1 - τ) • P₀ + τ • x) - Q₀ = (1 - τ) • (P₀ - Q₀) + τ • (x - Q₀) := by
      module
    rw [hdiff]
    calc ‖(1 - τ) • (P₀ - Q₀) + τ • (x - Q₀)‖
        ≤ ‖(1 - τ) • (P₀ - Q₀)‖ + ‖τ • (x - Q₀)‖ := norm_add_le _ _
      _ = (1 - τ) * ‖P₀ - Q₀‖ + τ * ‖x - Q₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hτ.2]),
            Real.norm_of_nonneg hτ.1]
      _ < (1 - τ) * ((D.harnackScaleFactor - 1) * r) + τ * ((D.harnackScaleFactor - 1) * r) := by
          rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
          · simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hP0_dist
          · rcases eq_or_lt_of_le hτ.2 with rfl | hτ_lt
            · simp only [sub_self, zero_mul, one_mul, zero_add]; exact hx_dist_big
            · exact add_lt_add (mul_lt_mul_of_pos_left hP0_dist (by linarith))
                (mul_lt_mul_of_pos_left hx_dist_big hτ_pos)
      _ = (D.harnackScaleFactor - 1) * r := by ring
  have hcork_r : D.corkRadiusFactor * r ≤ r / 4 := by
    calc D.corkRadiusFactor * r ≤ (1 / 4) * r :=
          mul_le_mul_of_nonneg_right D.corkRadiusFactor_le_quarter hr.le
      _ = r / 4 := by ring
  have hδ_div_Lg : δ_t / D.gaugeLipConst = D.corkRadiusFactor * r := by
    rw [D.corkRadiusFactor_def]; dsimp only [δ_t]
    field_simp [D.hrMax_pos.ne', D.gaugeLipConst_pos.ne']
  by_cases hnear : 1 - δ_t < D.gauge x
  · have hs₀_lt : (1 - δ_t) / D.gauge x < 1 := (div_lt_one hgx_pos).mpr hnear
    have hray : ∀ s ∈ Icc ((1 - δ_t) / D.gauge x) 1,
        ball (s • x) ((1 - s * D.gauge x) / D.gaugeLipConst) ⊆ U := by
      intro s hs
      have hs_pos : 0 < s := lt_of_lt_of_le (div_pos (by linarith [hδ_hi]) hgx_pos) hs.1
      refine subset_inter ?_ ?_
      · simpa [D.gauge_smul hs_pos] using D.ball_gauge_subset_openSet (s • x)
      · intro z hz
        rw [mem_ball, dist_eq_norm] at hz ⊢
        set s₀ := (1 - δ_t) / D.gauge x
        set τ := (s - s₀) / (1 - s₀)
        have hτ_mem : τ ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hs.1]) (by linarith),
            (div_le_one (by linarith)).mpr (by linarith [hs.2])⟩
        have hcomb : s • x = (1 - τ) • P₀ + τ • x := by
          simp only [P₀, smul_smul, ← add_smul]
          congr 1; dsimp only [τ, s₀]; field_simp [show 1 - (1 - δ_t) / D.gauge x ≠ 0 by linarith]
          ring
        have hcenter : ‖s • x - Q₀‖ < (D.harnackScaleFactor - 1) * r := by
          rw [hcomb]; exact hseg_ball τ hτ_mem
        have hrad_le : (1 - s * D.gauge x) / D.gaugeLipConst ≤ r := by
          have h1 : 1 - s * D.gauge x ≤ δ_t := by
            have := (div_le_iff₀ hgx_pos).mp hs.1; linarith
          calc (1 - s * D.gauge x) / D.gaugeLipConst ≤ δ_t / D.gaugeLipConst :=
                div_le_div_of_nonneg_right h1 D.gaugeLipConst_pos.le
            _ = D.corkRadiusFactor * r := hδ_div_Lg
            _ ≤ r := by linarith
        have htri : ‖z - Q₀‖ ≤ ‖z - s • x‖ + ‖s • x - Q₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (z - s • x) (s • x - Q₀)
        linarith
    have hrad_in := harnack_radial_inward D hx.1 hδ_pos hδ_hi hnear hray hu hnn
    have hCstep_eq : (27 : ℝ) ^ (Nat.floor (16 * D.rMax * D.gaugeLipConst) + 1) = C_step := by
      rw [hDmax, hLg_eq]
    rw [hCstep_eq] at hrad_in
    have hpow_split : (δ_t / (1 - D.gauge x)) ^ α_H =
        (1 / (4 * rMax)) ^ α_H * (r / (1 - D.gauge x)) ^ α_H := by
      rw [show δ_t / (1 - D.gauge x) = (1 / (4 * rMax)) * (r / (1 - D.gauge x)) by
        dsimp only [δ_t]; rw [hDmax]; ring,
        Real.mul_rpow (by positivity) (div_nonneg hr.le (by linarith))]
    have hCH_ge : C_step * (1 / (4 * rMax)) ^ α_H * C_arc ≤ C_H := le_max_left _ _
    have hmul_pos : 0 ≤ (r / (1 - D.gauge x)) ^ α_H :=
      Real.rpow_nonneg (div_nonneg hr.le (by linarith)) _
    calc u x ≤ C_step * (δ_t / (1 - D.gauge x)) ^ α_H * u P₀ := hrad_in
      _ ≤ C_step * (δ_t / (1 - D.gauge x)) ^ α_H * (C_arc * u (D.corkscrew Q₀ r)) :=
          mul_le_mul_of_nonneg_left harc_chain
            (mul_nonneg (by positivity [zero_lt_one.trans hC_step_gt1])
              (Real.rpow_nonneg (div_nonneg hδ_pos.le (by linarith)) _))
      _ = (C_step * (1 / (4 * rMax)) ^ α_H * C_arc) * (r / (1 - D.gauge x)) ^ α_H *
            u (D.corkscrew Q₀ r) := by rw [hpow_split]; ring
      _ ≤ C_H * (r / (1 - D.gauge x)) ^ α_H * u (D.corkscrew Q₀ r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCH_ge hmul_pos) hnn_cork
  · push Not at hnear
    set ρ := D.corkRadiusFactor * r / 4
    have hρ : 0 < ρ := by positivity [D.corkRadiusFactor_pos]
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ball ((1 - t) • x + t • P₀) (4 * ρ) ⊆ U := by
      intro t ht
      have h4ρ : 4 * ρ = D.corkRadiusFactor * r := by dsimp only [ρ]; ring
      rw [h4ρ]
      set s_t := (1 - t) + t * ((1 - δ_t) / D.gauge x)
      have hcomb : (1 - t) • x + t • P₀ = s_t • x := by
        simp only [P₀, smul_smul, ← add_smul]; rfl
      have hs_pos : 0 < s_t := by
        have h1 : 1 ≤ (1 - δ_t) / D.gauge x := (one_le_div hgx_pos).mpr hnear
        dsimp only [s_t]; nlinarith [ht.1, ht.2]
      have hgst : D.gauge (s_t • x) ≤ 1 - δ_t := by
        rw [D.gauge_smul hs_pos]
        have h1 : s_t * D.gauge x = (1 - t) * D.gauge x + t * (1 - δ_t) := by
          dsimp only [s_t]; field_simp [hgx_pos.ne']
        rw [h1]; nlinarith [ht.1, ht.2]
      refine subset_inter ?_ ?_
      · rw [hcomb]
        have hrad_le : D.corkRadiusFactor * r ≤
            (1 - D.gauge (s_t • x)) / D.gaugeLipConst := by
          rw [← hδ_div_Lg]
          exact div_le_div_of_nonneg_right (by linarith) D.gaugeLipConst_pos.le
        exact (ball_subset_ball hrad_le).trans (D.ball_gauge_subset_openSet (s_t • x))
      · intro z hz
        rw [mem_ball, dist_eq_norm] at hz ⊢
        have hrev : (1 - t) • x + t • P₀ = (1 - (1 - t)) • P₀ + (1 - t) • x := by
          simp [sub_sub_cancel, add_comm]
        have hcenter : ‖((1 - t) • x + t • P₀) - Q₀‖ < (D.harnackScaleFactor - 1) * r := by
          rw [hrev]; exact hseg_ball (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have htri : ‖z - Q₀‖ ≤
            ‖z - ((1 - t) • x + t • P₀)‖ + ‖((1 - t) • x + t • P₀) - Q₀‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (z - ((1 - t) • x + t • P₀)) (((1 - t) • x + t • P₀) - Q₀)
        linarith
    have hdist_seg : ‖P₀ - x‖ ≤ κ * r := by
      have h1 : ‖x - Q₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx.2
      have htri : ‖P₀ - x‖ ≤ ‖P₀ - Q₀‖ + ‖Q₀ - x‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (P₀ - Q₀) (Q₀ - x)
      rw [norm_sub_rev Q₀ x] at htri
      rw [← hκ_eq]; linarith
    have hfl : Nat.floor (‖P₀ - x‖ / (ρ / 2)) ≤ Nat.floor (8 * κ / c_cork) := by
      apply Nat.floor_mono
      have h1 : ‖P₀ - x‖ / (ρ / 2) ≤ (κ * r) / (ρ / 2) :=
        div_le_div_of_nonneg_right hdist_seg (by positivity)
      have h2 : (κ * r) / (ρ / 2) = 8 * κ / c_cork := by
        dsimp only [ρ]; rw [hc_eq]; field_simp [hc_pos.ne', hr.ne']; ring
      linarith
    have hseg_h := harnack_segment hu hnn hρ hseg
    have hnn_P0 : 0 ≤ u P₀ := hnn _ hP0_mem
    have hux_P0 : u x ≤ C_rad * u P₀ :=
      hseg_h.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hfl 1)) hnn_P0)
    have hone_le : 1 ≤ L_g ^ α_H * (r / (1 - D.gauge x)) ^ α_H := by
      have hlip : 1 - D.gauge x ≤ L_g * r := by
        have hQ1 : D.gauge Q₀ = 1 := by rwa [D.frontier_openSet_eq] at hQ₀
        have hsub_le := D.abs_gauge_sub_le Q₀ x
        rw [hQ1, hLg_eq, abs_sub_comm, norm_sub_rev] at hsub_le
        have h1 : ‖Q₀ - x‖ < r := by
          rw [norm_sub_rev]; simpa [mem_ball, dist_eq_norm] using hx.2
        calc 1 - D.gauge x ≤ |1 - D.gauge x| := le_abs_self _
          _ ≤ L_g * ‖Q₀ - x‖ := hsub_le
          _ ≤ L_g * r := mul_le_mul_of_nonneg_left h1.le hLg_pos.le
      have hprod_ge : 1 ≤ L_g * (r / (1 - D.gauge x)) := by
        rw [mul_div_assoc', one_le_div (by linarith)]; exact hlip
      calc (1 : ℝ) = (1 : ℝ) ^ α_H := (Real.one_rpow α_H).symm
        _ ≤ (L_g * (r / (1 - D.gauge x))) ^ α_H :=
            Real.rpow_le_rpow zero_le_one hprod_ge hα_pos.le
        _ = L_g ^ α_H * (r / (1 - D.gauge x)) ^ α_H :=
            Real.mul_rpow hLg_pos.le (div_nonneg hr.le (by linarith))
    have hCH_ge : C_rad * C_arc * L_g ^ α_H ≤ C_H := le_max_right _ _
    have hmul_pos : 0 ≤ (r / (1 - D.gauge x)) ^ α_H :=
      Real.rpow_nonneg (div_nonneg hr.le (by linarith)) _
    calc u x ≤ C_rad * u P₀ := hux_P0
      _ ≤ C_rad * (C_arc * u (D.corkscrew Q₀ r)) :=
          mul_le_mul_of_nonneg_left harc_chain (by positivity)
      _ = (C_rad * C_arc) * 1 * u (D.corkscrew Q₀ r) := by ring
      _ ≤ (C_rad * C_arc) * (L_g ^ α_H * (r / (1 - D.gauge x)) ^ α_H) *
            u (D.corkscrew Q₀ r) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hone_le (by positivity)) hnn_cork
      _ = (C_rad * C_arc * L_g ^ α_H) * (r / (1 - D.gauge x)) ^ α_H * u (D.corkscrew Q₀ r) := by
          ring
      _ ≤ C_H * (r / (1 - D.gauge x)) ^ α_H * u (D.corkscrew Q₀ r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCH_ge hmul_pos) hnn_cork

end

end MeasureTheory
