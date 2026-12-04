module

public import PaperLib.Analysis.PDE.BiharmonicVirialContinuity

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Regularization Error Bounds and Uniform Ball-Tail Smallness for Critical IBNLS

This module establishes quantitative `(ε, δ)`-regularization error bounds for the regularized
critical IBNLS power nonlinearities (`exists_delta_reg_power_bounds`), mean-value decay bounds for
`(1 + t)⁻ᵅ` (`one_sub_one_add_rpow_neg_le`), and uniform smallness of local weighted critical
integrals `∫_{B(0,r)} |x|⁻ᵇ |u(t, x)|ᵖ dx` over compact `H^2` solution trajectories
(`exists_ball_weightedRellich_lt_of_compact`) under standard Lean axioms.

## Main declarations

* `BiharmonicSchrodinger.exists_delta_reg_power_bounds`
* `BiharmonicSchrodinger.one_sub_one_add_rpow_neg_le`
* `BiharmonicSchrodinger.exists_ball_weightedRellich_lt_of_compact`
-/

public section

noncomputable section

namespace BiharmonicSchrodinger

open Filter Function InnerProductSpace MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set
  TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal Gradient Laplacian Real RealInnerProductSpace
  Topology

section RegularizedEstimates

private lemma abs_rpow_sub_rpow_le_sum_reg {p x y : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ p - y ^ p| ≤ p * (x + y) ^ (p - 1) * |x - y| := by
  suffices h : ∀ a c : ℝ, 0 ≤ a → a ≤ c → c ^ p - a ^ p ≤ p * (a + c) ^ (p - 1) * (c - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 hxy), abs_sub_comm (x ^ p) (y ^ p),
        abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hx hxy (zero_le_one.trans hp)))]
      exact h x y hx hxy
    · rw [abs_of_nonneg (sub_nonneg.2 hyx),
        abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hy hyx (zero_le_one.trans hp))), add_comm]
      exact h y x hy hyx
  intro a c ha hac
  rcases eq_or_lt_of_le hac with rfl | hlt
  · simp
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [Real.zero_rpow (zero_lt_one.trans_le hp).ne', sub_zero, zero_add, sub_zero]
      calc c ^ p = c ^ ((p - 1) + 1) := by ring_nf
        _ = 1 * (c ^ (p - 1) * c) := by rw [Real.rpow_add_one hlt.ne', one_mul]
        _ ≤ p * (c ^ (p - 1) * c) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg (Real.rpow_nonneg hlt.le _) hlt.le)
        _ = p * c ^ (p - 1) * c := by ring
    · obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ p) hlt
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ha_pos.trans_le ht.1).ne')
        fun t ht ↦ (Real.hasDerivAt_rpow_const
          (Or.inl (ha_pos.trans_le ht.1.le).ne')).differentiableAt.differentiableWithinAt
      rw [(Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans hξ.1).ne')).deriv,
        eq_div_iff (sub_pos.2 hlt).ne'] at hderiv
      rw [← hderiv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ha_pos.trans hξ.1).le (by linarith [hξ.2]) (sub_nonneg.2 hp))
        (zero_le_one.trans hp)) (sub_nonneg.2 hlt.le)

private lemma add_rpow_le_two_rpow_reg {p x y : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have hm : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  calc (x + y) ^ p
      ≤ (2 * max x y) ^ p := Real.rpow_le_rpow (add_nonneg hx hy) hm hp
    _ = 2 ^ p * (max x y) ^ p := Real.mul_rpow two_pos.le (le_trans hx (le_max_left _ _))
    _ ≤ 2 ^ p * (x ^ p + y ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg two_pos.le _)
        rcases le_total x y with hxy | hyx
        · rw [max_eq_right hxy]; exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
        · rw [max_eq_left hyx]; exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

private lemma add_rpow_le_of_le_one {q x y : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ q ≤ x ^ q + y ^ q := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, Real.zero_rpow hq0.ne']
  · have h1 : x / (x + y) ≤ (x / (x + y)) ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hx hpos.le) ((div_le_one hpos).2 (by linarith)) hq0.le hq1
    have h2 : y / (x + y) ≤ (y / (x + y)) ^ q := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (div_nonneg hy hpos.le) ((div_le_one hpos).2 (by linarith)) hq0.le hq1
    have hmul : ∀ a : ℝ, 0 ≤ a → (a / (x + y)) ^ q * (x + y) ^ q = a ^ q := fun a ha ↦ by
      rw [← Real.mul_rpow (div_nonneg ha hpos.le) hpos.le, div_mul_cancel₀ _ hpos.ne']
    rw [← hmul x hx, ← hmul y hy, ← add_mul]
    calc (x + y) ^ q = (x / (x + y) + y / (x + y)) * (x + y) ^ q := by
            rw [← add_div, div_self hpos.ne', one_mul]
      _ ≤ ((x / (x + y)) ^ q + (y / (x + y)) ^ q) * (x + y) ^ q :=
            mul_le_mul_of_nonneg_right (add_le_add h1 h2) (Real.rpow_nonneg hpos.le _)

private lemma split_rpow_sub_two_mul_sq {p δ s : ℝ} (hp : 2 < p) (hδ : 0 < δ) (hs : 0 ≤ s) :
    s ^ (p - 2) * δ ^ 2 ≤ δ ^ ((p + 2) / p) + δ ^ (2 + 2 / p) * s ^ p := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  rcases le_or_gt s (δ ^ (-1 / p)) with hle | hgt
  · have h1 : s ^ (p - 2) ≤ (δ ^ (-1 / p)) ^ (p - 2) := Real.rpow_le_rpow hs hle hp2
    have h2 : (δ ^ (-1 / p)) ^ (p - 2) * δ ^ 2 = δ ^ ((p + 2) / p) := by
      rw [← Real.rpow_mul hδ.le, ← Real.rpow_two δ, ← Real.rpow_add hδ]
      congr 1; field_simp [hp0.ne']; ring
    exact ((mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)).trans_eq h2).trans
      (le_add_of_nonneg_right (by positivity))
  · have h1 : 1 ≤ δ ^ (1 / p) * s := by
      have hm : δ ^ (-1 / p) * δ ^ (1 / p) = 1 := by
        rw [← Real.rpow_add hδ, show -1 / p + 1 / p = 0 by ring, Real.rpow_zero]
      calc 1 = δ ^ (1 / p) * δ ^ (-1 / p) := by linarith
        _ ≤ δ ^ (1 / p) * s := mul_le_mul_of_nonneg_left hgt.le (Real.rpow_nonneg hδ.le _)
    have h2 : 1 ≤ δ ^ (2 / p) * s ^ 2 := by
      calc (1 : ℝ) = 1 ^ 2 := by norm_num
        _ ≤ (δ ^ (1 / p) * s) ^ 2 := by gcongr
        _ = δ ^ (2 / p) * s ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (δ ^ (1 / p)), ← Real.rpow_mul hδ.le]
            congr 2; push_cast; ring
    have h3 : s ^ (p - 2) * δ ^ 2 ≤ (s ^ (p - 2) * δ ^ 2) * (δ ^ (2 / p) * s ^ 2) :=
      le_mul_of_one_le_right (by positivity) h2
    have h4 : (s ^ (p - 2) * δ ^ 2) * (δ ^ (2 / p) * s ^ 2) = δ ^ (2 + 2 / p) * s ^ p := by
      have hs_pos : 0 < s := lt_of_le_of_lt (Real.rpow_nonneg hδ.le _) hgt
      calc (s ^ (p - 2) * δ ^ 2) * (δ ^ (2 / p) * s ^ 2)
          = (δ ^ (2 : ℝ) * δ ^ (2 / p)) * (s ^ (p - 2) * s ^ (2 : ℝ)) := by
            rw [Real.rpow_two, Real.rpow_two]; ring
        _ = δ ^ (2 + 2 / p) * s ^ p := by
            rw [← Real.rpow_add hδ, ← Real.rpow_add hs_pos, show p - 2 + 2 = p by ring]
    exact (h3.trans_eq h4).trans (le_add_of_nonneg_left (by positivity))

private lemma split_rpow_delta_mul_sq {p q δ s : ℝ} (hp : 2 < p) (_hq : 0 < q)
    (hδ : 0 < δ) (hs : 0 ≤ s) :
    δ ^ (2 * q) * s ^ 2 ≤ δ ^ q + δ ^ (q * (p + 2) / 2) * s ^ p := by
  have hp2 : 0 < p - 2 := by linarith
  rcases le_or_gt s (δ ^ (-q / 2)) with hle | hgt
  · have h1 : s ^ 2 ≤ (δ ^ (-q / 2)) ^ 2 := by gcongr
    have h2 : δ ^ (2 * q) * (δ ^ (-q / 2)) ^ 2 = δ ^ q := by
      rw [← Real.rpow_natCast (δ ^ (-q / 2)), ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
      congr 1; push_cast; ring
    exact ((mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hδ.le _)).trans_eq h2).trans
      (le_add_of_nonneg_right (by positivity))
  · have h1 : 1 ≤ δ ^ (q / 2) * s := by
      have hm : δ ^ (-q / 2) * δ ^ (q / 2) = 1 := by
        rw [← Real.rpow_add hδ, show -q / 2 + q / 2 = 0 by ring, Real.rpow_zero]
      calc 1 = δ ^ (q / 2) * δ ^ (-q / 2) := by linarith
        _ ≤ δ ^ (q / 2) * s := mul_le_mul_of_nonneg_left hgt.le (Real.rpow_nonneg hδ.le _)
    have h2 : 1 ≤ (δ ^ (q / 2) * s) ^ (p - 2) := Real.one_le_rpow h1 hp2.le
    have h3 : (δ ^ (q / 2) * s) ^ (p - 2) = δ ^ (q * (p - 2) / 2) * s ^ (p - 2) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hδ.le _) hs, ← Real.rpow_mul hδ.le]
      congr 2; ring
    have hs_pos : 0 < s := lt_of_le_of_lt (Real.rpow_nonneg hδ.le _) hgt
    have h4 : δ ^ (2 * q) * s ^ 2 ≤
        (δ ^ (2 * q) * s ^ 2) * (δ ^ (q * (p - 2) / 2) * s ^ (p - 2)) :=
      le_mul_of_one_le_right (by positivity) (h3 ▸ h2)
    have h5 : (δ ^ (2 * q) * s ^ 2) * (δ ^ (q * (p - 2) / 2) * s ^ (p - 2)) =
        δ ^ (q * (p + 2) / 2) * s ^ p := by
      calc (δ ^ (2 * q) * s ^ 2) * (δ ^ (q * (p - 2) / 2) * s ^ (p - 2))
          = (δ ^ (2 * q) * δ ^ (q * (p - 2) / 2)) * (s ^ (2 : ℝ) * s ^ (p - 2)) := by
            rw [Real.rpow_two]; ring
        _ = δ ^ (q * (p + 2) / 2) * s ^ p := by
            rw [← Real.rpow_add hδ, ← Real.rpow_add hs_pos,
              show 2 * q + q * (p - 2) / 2 = q * (p + 2) / 2 by ring,
              show 2 + (p - 2) = p by ring]
    exact (h4.trans_eq h5).trans (le_add_of_nonneg_left (by positivity))

/-- Quantitative `δ`-regularization error estimate for both nonlinear power terms
`((s² + δ²)^{(N-b)/(N-4)} - (δ²)^{(N-b)/(N-4)})` and `(s² + δ²)^{(4-b)/(N-4)} s²` relative to
`s^p` (`p = 2(N-b)/(N-4)`), splitting into a small constant term `A₁ δ^α` and a homogeneous
critical term `A₂ δ^β s^p`. -/
theorem exists_delta_reg_power_bounds {N : ℕ} (hN : 5 ≤ N) {b : ℝ} (hb4 : b < 4) :
    ∃ A₁ A₂ α β : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 < α ∧ 0 < β ∧
      ∀ (δ s : ℝ), 0 < δ → δ ≤ 1 → 0 ≤ s →
        |((s ^ 2 + δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4)) -
            (δ ^ 2) ^ (((N : ℝ) - b) / ((N : ℝ) - 4))) -
            s ^ rellichSobolevExp N b| ≤
          A₁ * δ ^ α + A₂ * δ ^ β * s ^ rellichSobolevExp N b ∧
        |(s ^ 2 + δ ^ 2) ^ ((4 - b) / ((N : ℝ) - 4)) * s ^ 2 - s ^ rellichSobolevExp N b| ≤
          A₁ * δ ^ α + A₂ * δ ^ β * s ^ rellichSobolevExp N b := by
  let p : ℝ := rellichSobolevExp N b
  let q : ℝ := (4 - b) / ((N : ℝ) - 4)
  have hN_sub : 0 < (N : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hq_pos : 0 < q := div_pos (sub_pos.2 hb4) hN_sub
  have hp_gt2 : 2 < p := two_lt_rellichSobolevExp hN hb4
  have hp_eq : p = 2 * q + 2 := by
    dsimp [p, q]; rw [rellichSobolevExp_def]; field_simp [hN_sub.ne']; ring
  have hp2_eq : (((N : ℝ) - b) / ((N : ℝ) - 4)) = p / 2 := by
    dsimp [p]; rw [rellichSobolevExp_def]; field_simp [hN_sub.ne']
  have hp2_gt1 : 1 < p / 2 := by linarith
  let α : ℝ := min ((p + 2) / p) (min p (min q (q * (p + 2) / 2)))
  let β : ℝ := min (2 + 2 / p) (q * (p + 2) / 2)
  have hα_pos : 0 < α := by
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min hq_pos (by positivity)))
  have hβ_pos : 0 < β := lt_min (by positivity) (by positivity)
  let C₁ : ℝ := (p / 2) * 2 ^ (p / 2 - 1) * 2 ^ (p / 2 - 1)
  let C₂ : ℝ := (p / 2) * 2 ^ (p / 2 - 1) + 1
  let D₁ : ℝ := max 1 (q * 2 ^ (q - 1) * 2 ^ (q - 1))
  let D₂ : ℝ := max 1 (q * 2 ^ (q - 1))
  refine ⟨C₁ + C₂ + D₁ + D₂, C₁ + D₁ + D₂, α, β, by positivity, by positivity,
    hα_pos, hβ_pos, fun δ s hδ0 hδ1 hs ↦ ?_⟩
  have hδ_le : ∀ e : ℝ, α ≤ e → δ ^ e ≤ δ ^ α := fun e he ↦
    Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 he
  have hδ_le_β : ∀ e : ℝ, β ≤ e → δ ^ e ≤ δ ^ β := fun e he ↦
    Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 he
  have hsp_eq : (s ^ 2) ^ (p / 2) = s ^ p := by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [Real.zero_rpow (by linarith : p / 2 ≠ 0), Real.zero_rpow (by linarith : p ≠ 0)]
    · rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_mul hs]
      congr 1; push_cast; ring
  have hδp_eq : (δ ^ 2) ^ (p / 2) = δ ^ p := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le]; congr 1; push_cast; ring
  have hmain_s : s ^ (p - 2) * δ ^ 2 ≤ δ ^ α + δ ^ β * s ^ p := by
    have hsp := split_rpow_sub_two_mul_sq hp_gt2 hδ0 hs
    have ha1 : δ ^ ((p + 2) / p) ≤ δ ^ α :=
      hδ_le _ (min_le_left _ _)
    have hb1 : δ ^ (2 + 2 / p) ≤ δ ^ β :=
      hδ_le_β _ (min_le_left _ _)
    calc s ^ (p - 2) * δ ^ 2 ≤ δ ^ ((p + 2) / p) + δ ^ (2 + 2 / p) * s ^ p := hsp
      _ ≤ δ ^ α + δ ^ β * s ^ p := by gcongr
  have hmain_q : δ ^ (2 * q) * s ^ 2 ≤ δ ^ α + δ ^ β * s ^ p := by
    have hsq := split_rpow_delta_mul_sq hp_gt2 hq_pos hδ0 hs
    have ha1 : δ ^ q ≤ δ ^ α :=
      hδ_le _ (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hb1 : δ ^ (q * (p + 2) / 2) ≤ δ ^ β :=
      hδ_le_β _ (min_le_right _ _)
    calc δ ^ (2 * q) * s ^ 2 ≤ δ ^ q + δ ^ (q * (p + 2) / 2) * s ^ p := hsq
      _ ≤ δ ^ α + δ ^ β * s ^ p := by gcongr
  constructor
  · rw [hp2_eq]
    have hdiff := abs_rpow_sub_rpow_le_sum_reg hp2_gt1.le (add_nonneg (sq_nonneg s) (sq_nonneg δ))
      (sq_nonneg s)
    have hadd_le : (s ^ 2 + δ ^ 2 + s ^ 2) ^ (p / 2 - 1) ≤
        2 ^ (p / 2 - 1) * (2 ^ (p / 2 - 1) * s ^ (p - 2) + δ ^ (p - 2)) := by
      have hs2_sum : s ^ 2 + δ ^ 2 + s ^ 2 = 2 * s ^ 2 + δ ^ 2 := by ring
      rw [hs2_sum]
      calc (2 * s ^ 2 + δ ^ 2) ^ (p / 2 - 1)
          ≤ 2 ^ (p / 2 - 1) * ((2 * s ^ 2) ^ (p / 2 - 1) + (δ ^ 2) ^ (p / 2 - 1)) :=
            add_rpow_le_two_rpow_reg (by linarith) (by positivity) (sq_nonneg _)
        _ = 2 ^ (p / 2 - 1) * (2 ^ (p / 2 - 1) * (s ^ 2) ^ (p / 2 - 1) +
              (δ ^ 2) ^ (p / 2 - 1)) := by
            rw [Real.mul_rpow two_pos.le (sq_nonneg _)]
        _ = 2 ^ (p / 2 - 1) * (2 ^ (p / 2 - 1) * s ^ (p - 2) + δ ^ (p - 2)) := by
            have hs_eq : (s ^ 2) ^ (p / 2 - 1) = s ^ (p - 2) := by
              rcases eq_or_lt_of_le hs with rfl | hs_pos
              · simp [Real.zero_rpow (by linarith : p / 2 - 1 ≠ 0),
                  Real.zero_rpow (by linarith : p - 2 ≠ 0)]
              · rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs]; congr 1; push_cast; ring
            have hδ_eq : (δ ^ 2) ^ (p / 2 - 1) = δ ^ (p - 2) := by
              rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le]; congr 1; push_cast; ring
            rw [hs_eq, hδ_eq]
    have hδp_mul : δ ^ (p - 2) * δ ^ 2 = δ ^ p := by
      rw [← Real.rpow_two δ, ← Real.rpow_add hδ0]; congr 1; ring
    have hterm_a : |((s ^ 2 + δ ^ 2) ^ (p / 2) - (s ^ 2) ^ (p / 2))| ≤
        C₁ * (s ^ (p - 2) * δ ^ 2) + (p / 2) * 2 ^ (p / 2 - 1) * δ ^ p := by
      have habs : |s ^ 2 + δ ^ 2 - s ^ 2| = δ ^ 2 := by
        rw [show s ^ 2 + δ ^ 2 - s ^ 2 = δ ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
      calc |(s ^ 2 + δ ^ 2) ^ (p / 2) - (s ^ 2) ^ (p / 2)|
          ≤ (p / 2) * (s ^ 2 + δ ^ 2 + s ^ 2) ^ (p / 2 - 1) * δ ^ 2 :=
            hdiff.trans_eq (by rw [habs])
        _ ≤ (p / 2) * (2 ^ (p / 2 - 1) * (2 ^ (p / 2 - 1) * s ^ (p - 2) + δ ^ (p - 2))) *
              δ ^ 2 := by gcongr
        _ = C₁ * (s ^ (p - 2) * δ ^ 2) + (p / 2) * 2 ^ (p / 2 - 1) * (δ ^ (p - 2) * δ ^ 2) := by
            dsimp [C₁]; ring
        _ = C₁ * (s ^ (p - 2) * δ ^ 2) + (p / 2) * 2 ^ (p / 2 - 1) * δ ^ p := by rw [hδp_mul]
    have hδp_le : δ ^ p ≤ δ ^ α :=
      hδ_le _ (le_trans (min_le_right _ _) (min_le_left _ _))
    calc |((s ^ 2 + δ ^ 2) ^ (p / 2) - (δ ^ 2) ^ (p / 2)) - s ^ p|
        = |((s ^ 2 + δ ^ 2) ^ (p / 2) - (s ^ 2) ^ (p / 2)) - (δ ^ 2) ^ (p / 2)| := by
          rw [hsp_eq]; ring_nf
      _ ≤ |(s ^ 2 + δ ^ 2) ^ (p / 2) - (s ^ 2) ^ (p / 2)| + |(δ ^ 2) ^ (p / 2)| :=
          abs_sub _ _
      _ ≤ (C₁ * (s ^ (p - 2) * δ ^ 2) + (p / 2) * 2 ^ (p / 2 - 1) * δ ^ p) + δ ^ p := by
          rw [hδp_eq, abs_of_nonneg (Real.rpow_nonneg hδ0.le _)]; gcongr
      _ = C₁ * (s ^ (p - 2) * δ ^ 2) + C₂ * δ ^ p := by dsimp [C₂]; ring
      _ ≤ C₁ * (δ ^ α + δ ^ β * s ^ p) + C₂ * δ ^ α := by gcongr
      _ ≤ (C₁ + C₂ + D₁ + D₂) * δ ^ α + (C₁ + D₁ + D₂) * δ ^ β * s ^ p := by
          have hnn1 : 0 ≤ (D₁ + D₂) * δ ^ α := by positivity
          have hnn2 : 0 ≤ (D₁ + D₂) * δ ^ β * s ^ p := by positivity
          nlinarith
  · have hsp_q : (s ^ 2) ^ q * s ^ 2 = s ^ p := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp [Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs, ← Real.rpow_add hs_pos]
        congr 1; push_cast; linarith [hp_eq]
    have hδq_eq : (δ ^ 2) ^ q = δ ^ (2 * q) := by
      rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le]; congr 1
    have hmul_eq : |(s ^ 2 + δ ^ 2) ^ q * s ^ 2 - s ^ p| =
        |(s ^ 2 + δ ^ 2) ^ q - (s ^ 2) ^ q| * s ^ 2 := by
      rw [← hsp_q, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg s)]
    rw [hmul_eq]
    rcases le_or_gt q 1 with hq1 | hq1
    · have hsub_q : |(s ^ 2 + δ ^ 2) ^ q - (s ^ 2) ^ q| ≤ δ ^ (2 * q) := by
        have hle := Real.rpow_le_rpow (sq_nonneg s) (le_add_of_nonneg_right (sq_nonneg δ)) hq_pos.le
        rw [abs_of_nonneg (sub_nonneg.2 hle)]
        linarith [add_rpow_le_of_le_one hq_pos hq1 (sq_nonneg s) (sq_nonneg δ), hδq_eq]
      calc |(s ^ 2 + δ ^ 2) ^ q - (s ^ 2) ^ q| * s ^ 2
          ≤ δ ^ (2 * q) * s ^ 2 := mul_le_mul_of_nonneg_right hsub_q (sq_nonneg s)
        _ ≤ δ ^ α + δ ^ β * s ^ p := hmain_q
        _ ≤ (C₁ + C₂ + D₁ + D₂) * δ ^ α + (C₁ + D₁ + D₂) * δ ^ β * s ^ p := by
            have h1 : 1 ≤ C₁ + C₂ + D₁ + D₂ := by
              have hC1 : 0 ≤ C₁ := by positivity
              have hC2 : 0 ≤ C₂ := by positivity
              have hD1 : 1 ≤ D₁ := le_max_left _ _
              have hD2 : 0 ≤ D₂ := by positivity
              linarith
            have h2 : 1 ≤ C₁ + D₁ + D₂ := by
              have hC1 : 0 ≤ C₁ := by positivity
              have hD1 : 1 ≤ D₁ := le_max_left _ _
              have hD2 : 0 ≤ D₂ := by positivity
              linarith
            calc δ ^ α + δ ^ β * s ^ p
                ≤ (C₁ + C₂ + D₁ + D₂) * δ ^ α + (C₁ + D₁ + D₂) * (δ ^ β * s ^ p) :=
                  add_le_add (le_mul_of_one_le_left (Real.rpow_nonneg hδ0.le _) h1)
                    (le_mul_of_one_le_left (by positivity) h2)
              _ = (C₁ + C₂ + D₁ + D₂) * δ ^ α + (C₁ + D₁ + D₂) * δ ^ β * s ^ p := by ring
    · have hdiff_q := abs_rpow_sub_rpow_le_sum_reg hq1.le (add_nonneg (sq_nonneg s) (sq_nonneg δ))
        (sq_nonneg s)
      have habs : |s ^ 2 + δ ^ 2 - s ^ 2| = δ ^ 2 := by
        rw [show s ^ 2 + δ ^ 2 - s ^ 2 = δ ^ 2 by ring, abs_of_nonneg (sq_nonneg _)]
      have hadd_q : (s ^ 2 + δ ^ 2 + s ^ 2) ^ (q - 1) ≤
          2 ^ (q - 1) * (2 ^ (q - 1) * (s ^ 2) ^ (q - 1) + (δ ^ 2) ^ (q - 1)) := by
        have hs2_sum : s ^ 2 + δ ^ 2 + s ^ 2 = 2 * s ^ 2 + δ ^ 2 := by ring
        rw [hs2_sum]
        calc (2 * s ^ 2 + δ ^ 2) ^ (q - 1)
            ≤ 2 ^ (q - 1) * ((2 * s ^ 2) ^ (q - 1) + (δ ^ 2) ^ (q - 1)) :=
              add_rpow_le_two_rpow_reg (by linarith) (by positivity) (sq_nonneg _)
          _ = 2 ^ (q - 1) * (2 ^ (q - 1) * (s ^ 2) ^ (q - 1) + (δ ^ 2) ^ (q - 1)) := by
              rw [Real.mul_rpow two_pos.le (sq_nonneg _)]
      have hsq_p2 : (s ^ 2) ^ (q - 1) * s ^ 2 = s ^ (p - 2) := by
        rcases eq_or_lt_of_le hs with rfl | hs_pos
        · simp [Real.zero_rpow (by linarith : q - 1 ≠ 0),
            Real.zero_rpow (by linarith : p - 2 ≠ 0)]
        · rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs, ← Real.rpow_add hs_pos]
          congr 1; push_cast; linarith [hp_eq]
      have hδq_mul : (δ ^ 2) ^ (q - 1) * δ ^ 2 = δ ^ (2 * q) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le, ← Real.rpow_add hδ0]
        congr 1; push_cast; ring
      calc |(s ^ 2 + δ ^ 2) ^ q - (s ^ 2) ^ q| * s ^ 2
          ≤ (q * (s ^ 2 + δ ^ 2 + s ^ 2) ^ (q - 1) * δ ^ 2) * s ^ 2 := by
            rw [habs] at hdiff_q; gcongr
        _ ≤ (q * (2 ^ (q - 1) * (2 ^ (q - 1) * (s ^ 2) ^ (q - 1) + (δ ^ 2) ^ (q - 1))) *
              δ ^ 2) * s ^ 2 := by gcongr
        _ = (q * 2 ^ (q - 1) * 2 ^ (q - 1)) * (((s ^ 2) ^ (q - 1) * s ^ 2) * δ ^ 2) +
              (q * 2 ^ (q - 1)) * (((δ ^ 2) ^ (q - 1) * δ ^ 2) * s ^ 2) := by ring
        _ = (q * 2 ^ (q - 1) * 2 ^ (q - 1)) * (s ^ (p - 2) * δ ^ 2) +
              (q * 2 ^ (q - 1)) * (δ ^ (2 * q) * s ^ 2) := by rw [hsq_p2, hδq_mul]
        _ ≤ D₁ * (δ ^ α + δ ^ β * s ^ p) + D₂ * (δ ^ α + δ ^ β * s ^ p) := by
            have hD1 : q * 2 ^ (q - 1) * 2 ^ (q - 1) ≤ D₁ := le_max_right _ _
            have hD2 : q * 2 ^ (q - 1) ≤ D₂ := le_max_right _ _
            gcongr
        _ ≤ (C₁ + C₂ + D₁ + D₂) * δ ^ α + (C₁ + D₁ + D₂) * δ ^ β * s ^ p := by
            have hnn1 : 0 ≤ (C₁ + C₂) * δ ^ α := by positivity
            have hnn2 : 0 ≤ C₁ * δ ^ β * s ^ p := by positivity
            nlinarith

/-- Mean-value bound `0 ≤ 1 - (1 + t)⁻ᵅ ≤ α t` for `α ≥ 0` and `t ≥ 0`. -/
theorem one_sub_one_add_rpow_neg_le {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t) :
    0 ≤ 1 - (1 + t) ^ (-α) ∧ 1 - (1 + t) ^ (-α) ≤ α * t := by
  have h1t : 1 ≤ 1 + t := by linarith
  have hle1 : (1 + t) ^ (-α) ≤ 1 := by
    calc (1 + t) ^ (-α) ≤ 1 ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one h1t (neg_nonpos.2 hα)
      _ = 1 := Real.one_rpow _
  refine ⟨sub_nonneg.2 hle1, ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let f : ℝ → ℝ := fun s ↦ (1 + s) ^ (-α)
    have hadd_c : Continuous (fun s : ℝ ↦ 1 + s) := continuous_const.add continuous_id
    have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
      hadd_c.continuousOn.rpow_const fun s hs ↦ Or.inl (by linarith [hs.1])
    have hf_diff : DifferentiableOn ℝ f (Set.Ioo 0 t) := fun s hs ↦
      (((hasDerivAt_id s).const_add 1).rpow_const
        (Or.inl (by dsimp; linarith [hs.1]))).differentiableAt.differentiableWithinAt
    obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_slope f ht_pos hf_cont hf_diff
    have hξ_pos : 0 < 1 + ξ := by linarith [hξ.1]
    have hfd : deriv f ξ = (-α) * (1 + ξ) ^ (-α - 1) := by
      have hd : HasDerivAt f ((-α) * (1 + ξ) ^ (-α - 1)) ξ := by
        simpa only [one_mul, id] using
          ((hasDerivAt_id ξ).const_add 1).rpow_const (p := -α) (Or.inl hξ_pos.ne')
      exact hd.deriv
    have hm : (1 + ξ) ^ (-α - 1) ≤ 1 := by
      calc (1 + ξ) ^ (-α - 1) ≤ 1 ^ (-α - 1) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hξ.1]) (by linarith)
        _ = 1 := Real.one_rpow _
    have hslope : f t - f 0 = deriv f ξ * (t - 0) :=
      ((eq_div_iff (sub_pos.2 ht_pos).ne').1 hderiv).symm
    have heq : 1 - (1 + t) ^ (-α) = α * (1 + ξ) ^ (-α - 1) * t := by
      have : f 0 = 1 := by simp [f]
      have : f t = (1 + t) ^ (-α) := rfl
      rw [hfd] at hslope
      linarith
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα hm) ht_pos.le

/-- Uniform smallness of `∫_{B(0, r)} |x|⁻ᵇ |u(t, x)|ᵖ dx` over a compact time interval `[0, T]`
for any continuous curve `u : ℝ → H^{2}(ℝ^N, ℂ)`. -/
theorem exists_ball_weightedRellich_lt_of_compact {N : ℕ} (hN : 5 ≤ N) {b : ℝ}
    (hb0 : 0 ≤ b) (hb4 : b ≤ 4) {T : ℝ} {u : ℝ → H^{2}(EuclideanSpace ℝ (Fin N), ℂ)}
    (hu_cont : ContinuousOn u (Set.Icc 0 T)) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Icc 0 T,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
        ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ rellichSobolevExp N b < η := by
  have hfin_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp
  have hfin : 5 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by simpa [hfin_dim] using hN
  have hfin_eq : rellichSobolevExp (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b =
      rellichSobolevExp N b := by rw [hfin_dim]
  let p : ℝ := rellichSobolevExp N b
  have hp_fin : p = rellichSobolevExp (Module.finrank ℝ (EuclideanSpace ℝ (Fin N))) b :=
    hfin_eq.symm
  let K : ℝ := rellichSobolevOptimalConst (EuclideanSpace ℝ (Fin N)) b
  have hp_pos : 0 < p := rellichSobolevExp_pos hN hb4
  have hK_pos : 0 < K := rellichSobolevOptimalConst_pos hfin hb0 hb4
  let r₀ : ℝ := ((η / 2) / (2 ^ p * K * (4 * Real.pi ^ 2) ^ p + 1)) ^ (1 / p)
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos (div_pos (half_pos hη) (by positivity)) _
  have hcpt : IsCompact (u '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn hu_cont
  have hcov : u '' Set.Icc 0 T ⊆ ⋃ w ∈ u '' Set.Icc 0 T, Metric.ball w r₀ :=
    fun w hw ↦ Set.mem_biUnion hw (Metric.mem_ball_self hr₀_pos)
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ :=
    hcpt.elim_finite_subcover_image (fun _ _ ↦ Metric.isOpen_ball) hcov
  let Sfin : Finset (H^{2}(EuclideanSpace ℝ (Fin N), ℂ)) := hS_fin.toFinset
  have hsingle : ∀ w : H^{2}(EuclideanSpace ℝ (Fin N), ℂ), ∃ r : ℝ, 0 < r ∧
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
        ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p < η / (2 * 2 ^ p) := fun w ↦ by
    have hint_w : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦
        ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p) volume := by
      rw [hp_fin]; exact integrable_weightedRellichSobolev_of_h2 hfin hb0 hb4 w
    let F : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m ↦
      (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / ((m : ℝ) + 1))).indicator
        fun x ↦ ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p
    have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (F m) volume := fun m ↦
      hint_w.aestronglyMeasurable.indicator measurableSet_ball
    have hF_bd : ∀ m : ℕ, ∀ᵐ x ∂volume, ‖F m x‖ ≤
        ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p := fun m ↦ .of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) x)]
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / ((m : ℝ) + 1))
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; positivity
    have h_ae_ne : ∀ᵐ x : EuclideanSpace ℝ (Fin N) ∂volume, x ≠ 0 := by
      have hnt : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
        have h0 : 0 < N := by omega
        exact ⟨⟨0, EuclideanSpace.single ⟨0, h0⟩ 1, fun h ↦ by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v ⟨0, h0⟩) h
          simp at this⟩⟩
      exact ae_iff.2 (by simp [measure_singleton])
    have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun m : ℕ ↦ F m x) atTop (𝓝 0) := by
      filter_upwards [h_ae_ne] with x hx
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hx_pos
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨M, fun m hm ↦ ?_⟩)
      have hm1 : 1 / ((m : ℝ) + 1) < ‖x‖ :=
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)).trans_lt
          hM
      have hnot : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / ((m : ℝ) + 1)) := by
        simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact hm1.le
      dsimp only [F]
      rw [Set.indicator_of_notMem hnot]
    have hlim : Tendsto (fun m : ℕ ↦ ∫ x, F m x) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence _ hF_meas hint_w hF_bd hF_lim
    obtain ⟨M, hM⟩ :=
      eventually_atTop.1 ((tendsto_order.1 hlim).2 (η / (2 * 2 ^ p)) (by positivity))
    refine ⟨1 / ((M : ℝ) + 1), by positivity, ?_⟩
    have hM0 := hM M le_rfl
    simpa only [F, integral_indicator measurableSet_ball] using hM0
  classical
  have hrad_fin : ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Sfin,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
        ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p < η / (2 * 2 ^ p) := by
    induction Sfin using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun w hw ↦ absurd hw (Finset.notMem_empty w)⟩
    | @insert a s has ih =>
      obtain ⟨r₁, hr₁, hr₁_le⟩ := hsingle a
      obtain ⟨r₂, hr₂, hr₂_le⟩ := ih
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw ↦ ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hws
      · refine lt_of_le_of_lt (setIntegral_mono_set ?_ (.of_forall fun _ ↦ by positivity)
          (Metric.ball_subset_ball (min_le_left _ _)).eventuallySubset) hr₁_le
        rw [hp_fin]; exact (integrable_weightedRellichSobolev_of_h2 hfin hb0 hb4 w).integrableOn
      · refine lt_of_le_of_lt (setIntegral_mono_set ?_ (.of_forall fun _ ↦ by positivity)
          (Metric.ball_subset_ball (min_le_right _ _)).eventuallySubset) (hr₂_le w hws)
        rw [hp_fin]; exact (integrable_weightedRellichSobolev_of_h2 hfin hb0 hb4 w).integrableOn
  obtain ⟨r, hr_pos, hr_lt⟩ := hrad_fin
  refine ⟨r, hr_pos, fun t ht ↦ ?_⟩
  have hut : u t ∈ u '' Set.Icc 0 T := ⟨t, ht, rfl⟩
  have hcov_ut := hS_cov hut
  simp only [Set.mem_iUnion, exists_prop] at hcov_ut
  obtain ⟨w, hwS, hwu⟩ := hcov_ut
  have hwSfin : w ∈ Sfin := hS_fin.mem_toFinset.2 hwS
  rw [Metric.mem_ball, dist_eq_norm] at hwu
  have hint_w : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p) (Metric.ball 0 r) volume := by
    rw [hp_fin]; exact (integrable_weightedRellichSobolev_of_h2 hfin hb0 hb4 w).integrableOn
  have hint_uw : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p) (Metric.ball 0 r) volume := by
    rw [hp_fin]
    exact (integrable_weightedRellichSobolev_of_h2 hfin hb0 hb4 (u t - w)).integrableOn
  have hint_u : IntegrableOn (fun x : EuclideanSpace ℝ (Fin N) ↦
      ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p) (Metric.ball 0 r) volume := by
    rw [hp_fin]
    exact (integrable_weightedRellichSobolev_of_h2 hfin hb0 hb4 (u t)).integrableOn
  have hae_sub : (sobolevH2Value (u t - w) : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume]
      fun x ↦ sobolevH2Value (u t) x - sobolevH2Value w x := by
    rw [map_sub]; exact Lp.coeFn_sub _ _
  have hdom_pt : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r)),
      ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p ≤
        2 ^ p * (‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p +
          ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p) := by
    filter_upwards [ae_restrict_of_ae hae_sub] with x hx
    have hnorm : ‖sobolevH2Value (u t) x‖ ≤
        ‖sobolevH2Value (u t - w) x‖ + ‖sobolevH2Value w x‖ := by
      rw [hx]; exact norm_le_norm_sub_add _ _
    calc ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p
        ≤ ‖x‖ ^ (-b) * (‖sobolevH2Value (u t - w) x‖ + ‖sobolevH2Value w x‖) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnorm hp_pos.le)
            (Real.rpow_nonneg (norm_nonneg x) _)
      _ ≤ ‖x‖ ^ (-b) * (2 ^ p * (‖sobolevH2Value (u t - w) x‖ ^ p +
            ‖sobolevH2Value w x‖ ^ p)) :=
          mul_le_mul_of_nonneg_left
            (add_rpow_le_two_rpow_reg hp_pos.le (norm_nonneg _) (norm_nonneg _))
            (Real.rpow_nonneg (norm_nonneg x) _)
      _ = 2 ^ p * (‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p +
            ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p) := by ring
  have h1 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
      ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p) ≤
      2 ^ p * ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
          ‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p) +
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
          ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p)) := by
    calc (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
            ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p)
        ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
            2 ^ p * (‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p +
              ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p) :=
          integral_mono_ae hint_u ((hint_uw.add hint_w).const_mul (2 ^ p)) hdom_pt
      _ = 2 ^ p * ((∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
              ‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p) +
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
              ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p)) := by
          rw [integral_const_mul, integral_add hint_uw hint_w]
  have h2 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
      ‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p) ≤
      K * (4 * Real.pi ^ 2) ^ p * ‖u t - w‖ ^ p := by
    have hsub_int : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
        ‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p) ≤
        ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p :=
      setIntegral_le_integral (by
          rw [hp_fin]
          exact integrable_weightedRellichSobolev_of_h2 hfin hb0 hb4 (u t - w))
        (.of_forall fun _ ↦ by positivity)
    have hopt := integral_weightedRellichSobolev_le_optimal_of_h2 hfin hb0 hb4 (u t - w)
    have hlap := norm_sobolevH2Laplacian_le (u t - w)
    calc (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
            ‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p)
        ≤ ∫ x, ‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p := hsub_int
      _ ≤ K * ‖sobolevH2Laplacian (u t - w)‖ ^ p := by rw [hp_fin]; exact hopt
      _ ≤ K * (4 * Real.pi ^ 2 * ‖u t - w‖) ^ p := by gcongr
      _ = K * (4 * Real.pi ^ 2) ^ p * ‖u t - w‖ ^ p := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _)]; ring
  have h3 : 2 ^ p * (K * (4 * Real.pi ^ 2) ^ p * ‖u t - w‖ ^ p) < η / 2 := by
    have hpow_lt : ‖u t - w‖ ^ p < r₀ ^ p := Real.rpow_lt_rpow (norm_nonneg _) hwu hp_pos
    have hr0_pow : r₀ ^ p = (η / 2) / (2 ^ p * K * (4 * Real.pi ^ 2) ^ p + 1) := by
      dsimp [r₀]
      rw [← Real.rpow_mul (div_nonneg (half_pos hη).le (by positivity)),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    calc 2 ^ p * (K * (4 * Real.pi ^ 2) ^ p * ‖u t - w‖ ^ p)
        < 2 ^ p * (K * (4 * Real.pi ^ 2) ^ p * r₀ ^ p) := by gcongr
      _ = (2 ^ p * K * (4 * Real.pi ^ 2) ^ p) *
            ((η / 2) / (2 ^ p * K * (4 * Real.pi ^ 2) ^ p + 1)) := by rw [hr0_pow]; ring
      _ ≤ (2 ^ p * K * (4 * Real.pi ^ 2) ^ p + 1) *
            ((η / 2) / (2 ^ p * K * (4 * Real.pi ^ 2) ^ p + 1)) := by
          gcongr; linarith
      _ = η / 2 := mul_div_cancel₀ _ (by positivity)
  have h4 : 2 ^ p * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
      ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p) < η / 2 := by
    calc 2 ^ p * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
            ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p)
        < 2 ^ p * (η / (2 * 2 ^ p)) := mul_lt_mul_of_pos_left (hr_lt w hwSfin) (by positivity)
      _ = η / 2 := by field_simp [Real.rpow_pos_of_pos two_pos p |>.ne']
  calc (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
          ‖x‖ ^ (-b) * ‖sobolevH2Value (u t) x‖ ^ p)
      ≤ 2 ^ p * (K * (4 * Real.pi ^ 2) ^ p * ‖u t - w‖ ^ p) +
          2 ^ p * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) r,
            ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p) := by
          calc _ ≤ 2 ^ p * ((∫ x in Metric.ball 0 r,
                      ‖x‖ ^ (-b) * ‖sobolevH2Value (u t - w) x‖ ^ p) +
                    (∫ x in Metric.ball 0 r, ‖x‖ ^ (-b) * ‖sobolevH2Value w x‖ ^ p)) := h1
            _ ≤ _ := by rw [mul_add]; gcongr
    _ < η / 2 + η / 2 := add_lt_add h3 h4
    _ = η := add_halves η

end RegularizedEstimates

end BiharmonicSchrodinger
