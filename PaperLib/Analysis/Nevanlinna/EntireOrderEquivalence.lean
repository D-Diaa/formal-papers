module

public import PaperLib.Analysis.Nevanlinna.IteratedOrderAsymptotics

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Maximum-Modulus Equivalence and Exponential Witnesses for $(p, q)$-Growth

This module establishes the two-sided Poisson--Jensen maximum-modulus sandwich for entire
functions on `ℂ`, proves equality between the Nevanlinna and maximum-modulus $(p, q)$-orders and
lower orders for all `p, q ≥ 1`, proves equality of the $(p, q)$-types and $(p, q)$-lower types for
`p ≥ 2, q ≥ 1`, and gives exact `Complex.exp` witnesses separating `pqType 1 1` from
`entirePQType 1 1` (and `pqLowerType 1 1` from `entirePQLowerType 1 1`), alongside an index-pair
witness for `z ↦ Complex.exp (z ^ 2)`.

## Main declarations

* `ValueDistribution.characteristic_le_posLog_circleMaxNorm_le`: Poisson--Jensen sandwich
  `characteristic f ⊤ r ≤ posLog (circleMaxNorm f 0 r)` and
  `posLog (circleMaxNorm f 0 r) ≤ ((2 + δ) / δ) * characteristic f ⊤ ((1 + δ) * r)`.
* `ValueDistribution.pqOrder_eq_entirePQOrder`,
  `ValueDistribution.pqLowerOrder_eq_entirePQLowerOrder`: equality of Nevanlinna and
  maximum-modulus $(p, q)$-order and $(p, q)$-lower order for entire functions (`p, q ≥ 1`).
* `ValueDistribution.pqType_eq_entirePQType`,
  `ValueDistribution.pqLowerType_eq_entirePQLowerType`: equality of Nevanlinna and
  maximum-modulus $(p, q)$-type and $(p, q)$-lower type for entire functions (`p ≥ 2, q ≥ 1`).
* `ValueDistribution.characteristic_exp_top_eq`, `ValueDistribution.pqOrder_exp_one_one`,
  `ValueDistribution.pqLowerOrder_exp_one_one`, `ValueDistribution.pqType_exp_one_one`,
  `ValueDistribution.pqLowerType_exp_one_one`, `ValueDistribution.entirePQType_exp_one_one`,
  `ValueDistribution.entirePQLowerType_exp_one_one`,
  `ValueDistribution.pqType_exp_one_one_ne_entirePQType`,
  `ValueDistribution.pqLowerType_exp_one_one_ne_entirePQLowerType`,
  `ValueDistribution.hasIndexPair_exp_sq`:
  exact exponential calculations, separating witnesses, and an index-pair witness.
-/

public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace ValueDistribution

open Real

/-! ### Poisson--Jensen Sandwich and Entire Equivalence -/

section EntireEquivalence

/-- **Poisson--Jensen maximum-modulus sandwich for entire functions**: for every entire `f : ℂ → ℂ`,
`0 < r`, and `0 < δ`, `characteristic f ⊤ r ≤ posLog (circleMaxNorm f 0 r)` and
`posLog (circleMaxNorm f 0 r) ≤ ((2 + δ) / δ) * characteristic f ⊤ ((1 + δ) * r)`. -/
theorem characteristic_le_posLog_circleMaxNorm_le {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    characteristic f ⊤ r ≤ posLog (Complex.circleMaxNorm f 0 r) ∧
      posLog (Complex.circleMaxNorm f 0 r) ≤ ((2 + δ) / δ) * characteristic f ⊤ ((1 + δ) * r) := by
  have hf_mero : Meromorphic f :=
    fun z ↦ ((hf.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have hleft : characteristic f ⊤ r ≤ posLog (Complex.circleMaxNorm f 0 r) := by
    rw [characteristic_top_eq_proximity_of_differentiable hf r, proximity_top]
    refine circleAverage_mono_on_of_le_circle
      hf_mero.meromorphicOn.circleIntegrable_posLog_norm fun z hz ↦ ?_
    have hzr : z ∈ sphere (0 : ℂ) r := by simpa [abs_of_pos hr] using hz
    exact posLog_le_posLog (by linarith [norm_nonneg (f z)])
      (Complex.norm_le_circleMaxNorm hf.continuous.continuousOn hzr)
  have hright :
      posLog (Complex.circleMaxNorm f 0 r) ≤ ((2 + δ) / δ) * characteristic f ⊤ ((1 + δ) * r) := by
    obtain ⟨z₀, hz₀, hz₀_norm⟩ :=
      Complex.exists_mem_sphere_norm_eq_circleMaxNorm hr.le hf.continuous.continuousOn
    have hz₀_r : ‖z₀‖ = r := by rw [mem_sphere_zero_iff_norm] at hz₀; exact hz₀
    have hlt : ‖z₀‖ < (1 + δ) * r := by rw [hz₀_r]; nlinarith
    have hbound := posLog_norm_le_characteristic_of_differentiable hf z₀ hlt
    have hratio : ((1 + δ) * r + ‖z₀‖) / ((1 + δ) * r - ‖z₀‖) = (2 + δ) / δ := by
      rw [hz₀_r]; field_simp [hr.ne', hδ.ne']; ring
    rwa [hz₀_norm, hratio] at hbound
  exact ⟨hleft, hright⟩

private lemma le_mul_of_forall_pos_ofReal_mul {A B : ℝ≥0∞} (ρ : ℝ)
    (h : ∀ δ > 0, A ≤ ENNReal.ofReal ((1 + δ) ^ ρ) * B) :
    A ≤ B := by
  by_cases hBtop : B = ⊤
  · simp [hBtop]
  have hAtop : A ≠ ⊤ := fun htop ↦ by
    have h1 := h 1 zero_lt_one
    rw [htop, top_le_iff] at h1
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop h1
  lift A to NNReal using hAtop with a
  lift B to NNReal using hBtop with b
  have hr : ∀ δ > 0, (a : ℝ) ≤ (1 + δ) ^ ρ * (b : ℝ) := fun δ hδ ↦ by
    have hδ' := h δ hδ
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) ρ),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (by linarith) ρ) b.coe_nonneg)]
      at hδ'
    exact hδ'
  have hlim : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ ρ * (b : ℝ)) (𝓝[>] 0) (𝓝 (b : ℝ)) := by
    have ht : Tendsto (fun δ : ℝ ↦ (1 + δ) ^ ρ) (𝓝 0) (𝓝 ((1 + (0 : ℝ)) ^ ρ)) :=
      (tendsto_const_nhds.add tendsto_id).rpow tendsto_const_nhds (Or.inl (by norm_num))
    simpa using (ht.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
  exact_mod_cast ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hr)

/-- For an entire function `f : ℂ → ℂ` and `p ≥ 1, q ≥ 1`,
`pqOrder p q f = entirePQOrder p q f`. -/
theorem pqOrder_eq_entirePQOrder {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    pqOrder p q f = entirePQOrder p q f := by
  rw [pqOrder_def, entirePQOrder_def]
  have h1 :
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (characteristic f ⊤ r) /
        iteratedLog q r)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
        iteratedLog q r)) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0] with r hr1 hqr
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hqr.le)
    rw [iteratedPosLog_add p 1, iteratedPosLog_one]
    exact iteratedPosLog_le_iteratedPosLog (characteristic_nonneg hr1)
      (characteristic_le_posLog_circleMaxNorm_le hf hr0 zero_lt_one).1
  have h2 :
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
        iteratedLog q r)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (characteristic f ⊤ r) /
        iteratedLog q r)) atTop := by
    have hstep1 :
        limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
          iteratedLog q r)) atTop ≤
        limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (3 * characteristic f ⊤ (2 * r)) /
          iteratedLog q r)) atTop := by
      refine limsup_le_limsup ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0] with r hr0 hqr
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hqr.le)
      rw [iteratedPosLog_add p 1, iteratedPosLog_one]
      have hbound := (characteristic_le_posLog_circleMaxNorm_le hf hr0 zero_lt_one).2
      have hratio : (2 + (1 : ℝ)) / 1 = 3 := by norm_num
      have hmul : (1 + (1 : ℝ)) * r = 2 * r := by ring
      rw [hratio, hmul] at hbound
      exact iteratedPosLog_le_iteratedPosLog posLog_nonneg hbound
    have hstep2 := Real.limsup_iteratedPosLog_div_iteratedLog_const_mul_left_le
      (g := fun r ↦ characteristic f ⊤ (2 * r))
      ((tendsto_id.const_mul_atTop two_pos).eventually
        (characteristic_eventually_nonneg (f := f) (a := ⊤))) hp q (C := 3) (by norm_num)
    have hstep3 := Real.limsup_iteratedPosLog_div_iteratedLog_const_mul_le
      (g := fun r ↦ characteristic f ⊤ r)
      (characteristic_eventually_nonneg (f := f) (a := ⊤)) (p := p) hq (a := 2) two_pos
    exact hstep1.trans (hstep2.trans hstep3)
  exact le_antisymm h1 h2

/-- For an entire function `f : ℂ → ℂ` and `p ≥ 1, q ≥ 1`,
`pqLowerOrder p q f = entirePQLowerOrder p q f`. -/
theorem pqLowerOrder_eq_entirePQLowerOrder {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) :
    pqLowerOrder p q f = entirePQLowerOrder p q f := by
  rw [pqLowerOrder_def, entirePQLowerOrder_def]
  have h1 :
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (characteristic f ⊤ r) /
        iteratedLog q r)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
        iteratedLog q r)) atTop := by
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0] with r hr1 hqr
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hqr.le)
    rw [iteratedPosLog_add p 1, iteratedPosLog_one]
    exact iteratedPosLog_le_iteratedPosLog (characteristic_nonneg hr1)
      (characteristic_le_posLog_circleMaxNorm_le hf hr0 zero_lt_one).1
  have h2 :
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
        iteratedLog q r)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (characteristic f ⊤ r) /
        iteratedLog q r)) atTop := by
    have hstep1 :
        liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p + 1) (Complex.circleMaxNorm f 0 r) /
          iteratedLog q r)) atTop ≤
        liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (3 * characteristic f ⊤ (2 * r)) /
          iteratedLog q r)) atTop := by
      refine liminf_le_liminf ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_iteratedLog_atTop q).eventually_gt_atTop 0] with r hr0 hqr
      refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hqr.le)
      rw [iteratedPosLog_add p 1, iteratedPosLog_one]
      have hbound := (characteristic_le_posLog_circleMaxNorm_le hf hr0 zero_lt_one).2
      have hratio : (2 + (1 : ℝ)) / 1 = 3 := by norm_num
      have hmul : (1 + (1 : ℝ)) * r = 2 * r := by ring
      rw [hratio, hmul] at hbound
      exact iteratedPosLog_le_iteratedPosLog posLog_nonneg hbound
    have hstep2 := Real.liminf_iteratedPosLog_div_iteratedLog_const_mul_left_le
      (g := fun r ↦ characteristic f ⊤ (2 * r))
      ((tendsto_id.const_mul_atTop two_pos).eventually
        (characteristic_eventually_nonneg (f := f) (a := ⊤))) hp q (C := 3) (by norm_num)
    have hstep3 := Real.liminf_iteratedPosLog_div_iteratedLog_const_mul_le
      (g := fun r ↦ characteristic f ⊤ r)
      (characteristic_eventually_nonneg (f := f) (a := ⊤)) (p := p) hq (a := 2) two_pos
    exact hstep1.trans (hstep2.trans hstep3)
  exact le_antisymm h1 h2

/-- For an entire function `f : ℂ → ℂ` with `p ≥ 2`, `q ≥ 1`, and finite positive `(p, q)`-order
`0 < pqOrder p q f < ⊤`, the Nevanlinna `(p, q)`-type equals the maximum-modulus `(p, q)`-type. -/
theorem pqType_eq_entirePQType {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hpos : 0 < pqOrder p q f) (hfin : pqOrder p q f < ⊤) :
    pqType p q f = entirePQType p q f := by
  have heq_ord : entirePQOrder p q f = pqOrder p q f :=
    (pqOrder_eq_entirePQOrder (by omega) hq hf).symm
  set ρ : ℝ := (pqOrder p q f).toReal
  have hρ : 0 < ρ := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [pqType_def, entirePQType_def, heq_ord]
  have h1 :
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1) (characteristic f ⊤ r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop := by
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0] with r hr1 hqr
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    refine ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hqr ρ).le)
    have hpeq : p = (p - 1) + 1 := by omega
    conv_rhs => rw [hpeq, iteratedPosLog_add (p - 1) 1, iteratedPosLog_one]
    exact iteratedPosLog_le_iteratedPosLog (characteristic_nonneg hr1)
      (characteristic_le_posLog_circleMaxNorm_le hf hr0 zero_lt_one).1
  have h2 :
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
      limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1) (characteristic f ⊤ r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop := by
    refine le_mul_of_forall_pos_ofReal_mul ρ fun δ hδ ↦ ?_
    have hstep1 :
        limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
          (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
        limsup (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1)
          (((2 + δ) / δ) * characteristic f ⊤ ((1 + δ) * r)) /
            (iteratedLog (q - 1) r) ^ ρ)) atTop := by
      refine limsup_le_limsup ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0] with r hr0 hqr
      refine ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hqr ρ).le)
      have hpeq : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hpeq, iteratedPosLog_add (p - 1) 1, iteratedPosLog_one]
      exact iteratedPosLog_le_iteratedPosLog posLog_nonneg
        (characteristic_le_posLog_circleMaxNorm_le hf hr0 hδ).2
    have hC_ge1 : 1 ≤ (2 + δ) / δ := (one_le_div hδ).mpr (by linarith)
    have hstep2 := Real.limsup_iteratedPosLog_div_iteratedLog_rpow_const_mul_left_le
      (g := fun r ↦ characteristic f ⊤ ((1 + δ) * r))
      ((tendsto_id.const_mul_atTop (by linarith)).eventually
        (characteristic_eventually_nonneg (f := f) (a := ⊤)))
      (p := p - 1) (q := q) (by omega) hρ hC_ge1
    have hstep3 := Real.limsup_iteratedPosLog_div_iteratedLog_rpow_const_mul_le
      (g := fun r ↦ characteristic f ⊤ r)
      (characteristic_eventually_nonneg (f := f) (a := ⊤)) (p := p - 1) (q := q)
      (by omega) hρ hδ
    exact (hstep1.trans hstep2).trans hstep3
  exact le_antisymm h1 h2

/-- For an entire function `f : ℂ → ℂ` with `p ≥ 2`, `q ≥ 1`, and finite positive
`(p, q)`-lower order `0 < pqLowerOrder p q f < ⊤`, the Nevanlinna `(p, q)`-lower type equals
the maximum-modulus `(p, q)`-lower type. -/
theorem pqLowerType_eq_entirePQLowerType {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hpos : 0 < pqLowerOrder p q f) (hfin : pqLowerOrder p q f < ⊤) :
    pqLowerType p q f = entirePQLowerType p q f := by
  have heq_ord : entirePQLowerOrder p q f = pqLowerOrder p q f :=
    (pqLowerOrder_eq_entirePQLowerOrder (by omega) hq hf).symm
  set ρ : ℝ := (pqLowerOrder p q f).toReal
  have hρ : 0 < ρ := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [pqLowerType_def, entirePQLowerType_def, heq_ord]
  have h1 :
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1) (characteristic f ⊤ r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop := by
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0] with r hr1 hqr
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    refine ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hqr ρ).le)
    have hpeq : p = (p - 1) + 1 := by omega
    conv_rhs => rw [hpeq, iteratedPosLog_add (p - 1) 1, iteratedPosLog_one]
    exact iteratedPosLog_le_iteratedPosLog (characteristic_nonneg hr1)
      (characteristic_le_posLog_circleMaxNorm_le hf hr0 zero_lt_one).1
  have h2 :
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
      liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1) (characteristic f ⊤ r) /
        (iteratedLog (q - 1) r) ^ ρ)) atTop := by
    refine le_mul_of_forall_pos_ofReal_mul ρ fun δ hδ ↦ ?_
    have hstep1 :
        liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog p (Complex.circleMaxNorm f 0 r) /
          (iteratedLog (q - 1) r) ^ ρ)) atTop ≤
        liminf (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (p - 1)
          (((2 + δ) / δ) * characteristic f ⊤ ((1 + δ) * r)) /
            (iteratedLog (q - 1) r) ^ ρ)) atTop := by
      refine liminf_le_liminf ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        (tendsto_iteratedLog_atTop (q - 1)).eventually_gt_atTop 0] with r hr0 hqr
      refine ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hqr ρ).le)
      have hpeq : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hpeq, iteratedPosLog_add (p - 1) 1, iteratedPosLog_one]
      exact iteratedPosLog_le_iteratedPosLog posLog_nonneg
        (characteristic_le_posLog_circleMaxNorm_le hf hr0 hδ).2
    have hC_ge1 : 1 ≤ (2 + δ) / δ := (one_le_div hδ).mpr (by linarith)
    have hstep2 := Real.liminf_iteratedPosLog_div_iteratedLog_rpow_const_mul_left_le
      (g := fun r ↦ characteristic f ⊤ ((1 + δ) * r))
      ((tendsto_id.const_mul_atTop (by linarith)).eventually
        (characteristic_eventually_nonneg (f := f) (a := ⊤)))
      (p := p - 1) (q := q) (by omega) hρ hC_ge1
    have hstep3 := Real.liminf_iteratedPosLog_div_iteratedLog_rpow_const_mul_le
      (g := fun r ↦ characteristic f ⊤ r)
      (characteristic_eventually_nonneg (f := f) (a := ⊤)) (p := p - 1) (q := q)
      (by omega) hρ hδ
    exact (hstep1.trans hstep2).trans hstep3
  exact le_antisymm h1 h2

end EntireEquivalence

/-! ### Exact Exponential Characteristic and Separating Witnesses -/

section ExponentialWitnesses

/-- Exact Nevanlinna characteristic of `Complex.exp` at `⊤` for `r ≥ 0`:
`characteristic Complex.exp ⊤ r = r / Real.pi`. -/
theorem characteristic_exp_top_eq {r : ℝ} (hr : 0 ≤ r) :
    characteristic Complex.exp ⊤ r = r / Real.pi := by
  rw [characteristic_top_eq_proximity_of_differentiable Complex.differentiable_exp r, proximity_top]
  rw [circleAverage_eq_integral_add (-(π / 2))]
  have hfun : (fun θ : ℝ ↦ posLog ‖Complex.exp (circleMap 0 r (θ + -(π / 2)))‖) =
      fun θ : ℝ ↦ max 0 (r * cos (θ - π / 2)) := by
    ext θ
    rw [circleMap_zero, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero,
      posLog_apply, Real.log_exp]
    congr 2
  rw [hfun]
  have hshift :
      ∫ θ in (0 : ℝ)..2 * π, max 0 (r * cos (θ - π / 2)) =
        ∫ u in (-(π / 2))..(π + π / 2), max 0 (r * cos u) := by
    rw [intervalIntegral.integral_comp_sub_right (fun u ↦ max 0 (r * cos u))]
    ring_nf
  have hint_pos : IntervalIntegrable (fun u : ℝ ↦ max 0 (r * cos u)) volume (-(π / 2)) (π / 2) :=
    (continuous_const.max (continuous_const.mul continuous_cos)).intervalIntegrable _ _
  have hint_nonpos : IntervalIntegrable (fun u : ℝ ↦ max 0 (r * cos u)) volume (π / 2)
      (π + π / 2) :=
    (continuous_const.max (continuous_const.mul continuous_cos)).intervalIntegrable _ _
  have hsplit :
      ∫ u in (-(π / 2))..(π + π / 2), max 0 (r * cos u) =
        (∫ u in (-(π / 2))..(π / 2), max 0 (r * cos u)) +
          ∫ u in (π / 2)..(π + π / 2), max 0 (r * cos u) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_pos hint_nonpos).symm
  have h1 : ∫ u in (-(π / 2))..(π / 2), max 0 (r * cos u) = 2 * r := by
    have hcongr : EqOn (fun u : ℝ ↦ max 0 (r * cos u)) (fun u : ℝ ↦ r * cos u)
        (uIcc (-(π / 2)) (π / 2)) := fun u hu ↦ by
      have hu' : u ∈ Icc (-(π / 2)) (π / 2) := by
        rwa [uIcc_of_le (by linarith [pi_pos])] at hu
      exact max_eq_right (mul_nonneg hr (cos_nonneg_of_mem_Icc hu'))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, integral_cos,
      sin_pi_div_two, sin_neg, sin_pi_div_two]
    ring
  have h2 : ∫ u in (π / 2)..(π + π / 2), max 0 (r * cos u) = 0 := by
    have hcongr : EqOn (fun u : ℝ ↦ max 0 (r * cos u)) (fun _ : ℝ ↦ (0 : ℝ))
        (uIcc (π / 2) (π + π / 2)) := fun u hu ↦ by
      have hu' : u ∈ Icc (π / 2) (π + π / 2) := by
        rwa [uIcc_of_le (by linarith [pi_pos])] at hu
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hr (cos_nonpos_of_pi_div_two_le_of_le
        hu'.1 hu'.2))
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [hshift, hsplit, h1, h2, add_zero, smul_eq_mul]
  field_simp [pi_ne_zero]

/-- `Complex.exp` has `(1, 1)`-order `1`. -/
theorem pqOrder_exp_one_one : pqOrder 1 1 Complex.exp = 1 := by
  rw [pqOrder_one_one_eq_nevanlinnaOrder, nevanlinnaOrder_cexp]

/-- `Complex.exp` has `(1, 1)`-lower order `1`. -/
theorem pqLowerOrder_exp_one_one : pqLowerOrder 1 1 Complex.exp = 1 := by
  rw [pqLowerOrder_def]
  have hlim : Tendsto (fun r : ℝ ↦ posLog (r / π) / log r) atTop (𝓝 1) := by
    have hlim' : Tendsto (fun r : ℝ ↦ 1 + log (π⁻¹) / log r) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_log_atTop)
    refine hlim'.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 π)] with r hr
    have hr1 : 1 < r := (le_max_left 1 π).trans_lt hr
    have hrπ : π < r := (le_max_right 1 π).trans_lt hr
    have hge1 : 1 ≤ r / π := (one_le_div pi_pos).mpr hrπ.le
    have hlogr : log r ≠ 0 := (log_pos hr1).ne'
    rw [posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hge1)]; exact hge1),
      log_div (zero_lt_one.trans hr1).ne' pi_ne_zero, log_inv]
    field_simp [hlogr]; ring
  have hlim_en : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (posLog (r / π) / log r)) atTop (𝓝 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.tendsto_ofReal hlim
  have hev : (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog 1 (characteristic Complex.exp ⊤ r) /
      iteratedLog 1 r)) =ᶠ[atTop] fun r : ℝ ↦ ENNReal.ofReal (posLog (r / π) / log r) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    rw [characteristic_exp_top_eq hr, iteratedPosLog_one, iteratedLog_one]
  rw [liminf_congr hev]
  exact hlim_en.liminf_eq

private lemma pqType_exp_integrand_eventuallyEq :
    (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog (1 - 1) (characteristic Complex.exp ⊤ r) /
      (iteratedLog (1 - 1) r) ^ (1 : ℝ))) =ᶠ[atTop]
      fun _ : ℝ ↦ ENNReal.ofReal (Real.pi⁻¹) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Nat.sub_self, iteratedPosLog_zero, iteratedLog_zero, Real.rpow_one,
    characteristic_exp_top_eq hr.le]
  congr 1
  field_simp [hr.ne', pi_ne_zero]

/-- The Nevanlinna `(1, 1)`-type of `Complex.exp` equals `ENNReal.ofReal (Real.pi⁻¹)`. -/
theorem pqType_exp_one_one : pqType 1 1 Complex.exp = ENNReal.ofReal (Real.pi⁻¹) := by
  rw [pqType_def, pqOrder_exp_one_one, ENNReal.toReal_one,
    limsup_congr pqType_exp_integrand_eventuallyEq, limsup_const]

/-- The Nevanlinna `(1, 1)`-lower type of `Complex.exp` equals `ENNReal.ofReal (Real.pi⁻¹)`. -/
theorem pqLowerType_exp_one_one : pqLowerType 1 1 Complex.exp = ENNReal.ofReal (Real.pi⁻¹) := by
  rw [pqLowerType_def, pqLowerOrder_exp_one_one, ENNReal.toReal_one,
    liminf_congr pqType_exp_integrand_eventuallyEq, liminf_const]

private lemma circleMaxNorm_exp_eq {r : ℝ} (hr : 0 ≤ r) :
    Complex.circleMaxNorm Complex.exp 0 r = Real.exp r := by
  refine le_antisymm ?_ ?_
  · rw [Complex.circleMaxNorm_le_iff hr Complex.continuous_exp.continuousOn]
    intro z hz
    have hzr : ‖z‖ = r := by simpa using hz
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans_eq hzr)
  · have hmem : (r : ℂ) ∈ sphere (0 : ℂ) r := by
      simp [Real.norm_of_nonneg hr]
    have hle := Complex.norm_le_circleMaxNorm Complex.continuous_exp.continuousOn hmem
    simpa [Complex.norm_exp] using hle

private lemma entirePQType_exp_integrand_eventuallyEq :
    (fun r : ℝ ↦ ENNReal.ofReal (iteratedPosLog 1 (Complex.circleMaxNorm Complex.exp 0 r) /
      (iteratedLog (1 - 1) r) ^ (1 : ℝ))) =ᶠ[atTop] fun _ : ℝ ↦ (1 : ℝ≥0∞) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Nat.sub_self, iteratedPosLog_one, iteratedLog_zero, Real.rpow_one,
    circleMaxNorm_exp_eq hr.le, posLog_eq_log (by
      rw [abs_of_nonneg (Real.exp_pos r).le]; exact Real.one_le_exp hr.le),
    Real.log_exp, div_self hr.ne', ENNReal.ofReal_one]

/-- The maximum-modulus `(1, 1)`-type of `Complex.exp` equals `1`. -/
theorem entirePQType_exp_one_one : entirePQType 1 1 Complex.exp = 1 := by
  have hord : entirePQOrder 1 1 Complex.exp = 1 := by
    rw [← pqOrder_eq_entirePQOrder le_rfl le_rfl Complex.differentiable_exp]
    exact pqOrder_exp_one_one
  rw [entirePQType_def, hord, ENNReal.toReal_one,
    limsup_congr entirePQType_exp_integrand_eventuallyEq, limsup_const]

/-- The maximum-modulus `(1, 1)`-lower type of `Complex.exp` equals `1`. -/
theorem entirePQLowerType_exp_one_one : entirePQLowerType 1 1 Complex.exp = 1 := by
  have hord : entirePQLowerOrder 1 1 Complex.exp = 1 := by
    rw [← pqLowerOrder_eq_entirePQLowerOrder le_rfl le_rfl Complex.differentiable_exp]
    exact pqLowerOrder_exp_one_one
  rw [entirePQLowerType_def, hord, ENNReal.toReal_one,
    liminf_congr entirePQType_exp_integrand_eventuallyEq, liminf_const]

/-- At order `p = 1`, the Nevanlinna and maximum-modulus `(1, 1)`-types of `Complex.exp`
are distinct (`ENNReal.ofReal (Real.pi⁻¹) ≠ 1`). -/
theorem pqType_exp_one_one_ne_entirePQType :
    pqType 1 1 Complex.exp ≠ entirePQType 1 1 Complex.exp := by
  rw [pqType_exp_one_one, entirePQType_exp_one_one, ← ENNReal.ofReal_one, ne_eq,
    ENNReal.ofReal_eq_ofReal_iff (inv_pos.mpr pi_pos).le zero_le_one]
  have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
  exact (inv_lt_one_of_one_lt₀ hpi).ne

/-- At order `p = 1`, the Nevanlinna and maximum-modulus `(1, 1)`-lower types of `Complex.exp`
are distinct (`ENNReal.ofReal (Real.pi⁻¹) ≠ 1`). -/
theorem pqLowerType_exp_one_one_ne_entirePQLowerType :
    pqLowerType 1 1 Complex.exp ≠ entirePQLowerType 1 1 Complex.exp := by
  rw [pqLowerType_exp_one_one, entirePQLowerType_exp_one_one, ← ENNReal.ofReal_one, ne_eq,
    ENNReal.ofReal_eq_ofReal_iff (inv_pos.mpr pi_pos).le zero_le_one]
  have hpi : 1 < Real.pi := by linarith [Real.pi_gt_three]
  exact (inv_lt_one_of_one_lt₀ hpi).ne

/-- `(1, 1)` is an index pair for `z ↦ Complex.exp (z ^ 2)` (since `z ↦ Complex.exp (z ^ 2)` is
transcendental and `pqOrder 1 1 (fun z : ℂ ↦ Complex.exp (z ^ 2)) = 2 ∈ (0, ⊤)`). -/
theorem hasIndexPair_exp_sq : HasIndexPair 1 1 (fun z : ℂ ↦ Complex.exp (z ^ 2)) := by
  let g : ℂ → ℂ := fun z ↦ Complex.exp (z ^ 2)
  have hg_diff : Differentiable ℂ g := by fun_prop
  have hchar_low : ∀ {r : ℝ}, 0 < r → r ^ 2 / 12 ≤ characteristic g ⊤ r := by
    intro r hr
    let w : ℂ := ((r / 2 : ℝ) : ℂ)
    have hwnorm : ‖w‖ = r / 2 := by
      dsimp only [w]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hwR : ‖w‖ < r := by rw [hwnorm]; linarith
    have hbd := posLog_norm_le_characteristic_of_differentiable hg_diff w hwR
    have hratio : (r + ‖w‖) / (r - ‖w‖) = 3 := by
      rw [hwnorm]; field_simp [hr.ne']; ring
    have hgw : ‖g w‖ = Real.exp (r ^ 2 / 4) := by
      have hwsq : w ^ 2 = (((r ^ 2 / 4 : ℝ) : ℂ)) := by
        simp only [w]
        push_cast
        ring
      rw [show g w = Complex.exp (w ^ 2) from rfl, hwsq, Complex.norm_exp, Complex.ofReal_re]
    have hge1 : 1 ≤ Real.exp (r ^ 2 / 4) := Real.one_le_exp (by positivity)
    have hposlog : posLog ‖g w‖ = r ^ 2 / 4 := by
      rw [hgw, posLog_eq_log (by rw [abs_of_nonneg (zero_le_one.trans hge1)]; exact hge1),
        Real.log_exp]
    rw [hratio, hposlog] at hbd
    linarith
  have hg_mero : Meromorphic g :=
    fun z ↦ ((hg_diff.differentiableOn.analyticOnNhd isOpen_univ) z trivial).meromorphicAt
  have hg_pos : ∀ᶠ r : ℝ in atTop, 0 < characteristic g ⊤ r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact lt_of_lt_of_le (by positivity) (hchar_low hr)
  have hg_tend : Tendsto (fun r : ℝ ↦ Real.log r / characteristic g ⊤ r) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun r : ℝ ↦ 12 * (Real.log r / r) * r⁻¹) atTop (𝓝 0) := by
      have hlogr : Tendsto (fun r : ℝ ↦ Real.log r / r) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
      have h0 : Tendsto (fun r : ℝ ↦ 12 * (Real.log r / r) * r⁻¹) atTop (𝓝 (12 * 0 * 0)) :=
        (tendsto_const_nhds.mul hlogr).mul tendsto_inv_atTop_zero
      simpa using h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      have hr0 : 0 < r := zero_lt_one.trans_le hr1
      exact div_nonneg (Real.log_nonneg hr1)
        (le_of_lt (lt_of_lt_of_le (by positivity) (hchar_low hr0)))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      have hr0 : 0 < r := zero_lt_one.trans_le hr1
      have hch : r ^ 2 / 12 ≤ characteristic g ⊤ r := hchar_low hr0
      have h1 : Real.log r / characteristic g ⊤ r ≤ Real.log r / (r ^ 2 / 12) :=
        div_le_div_of_nonneg_left (Real.log_nonneg hr1) (by positivity) hch
      have h2 : Real.log r / (r ^ 2 / 12) = 12 * (Real.log r / r) * r⁻¹ := by
        field_simp [hr0.ne']
      exact h1.trans_eq h2
  have hg_trans : IsTranscendental g := by
    rw [isTranscendental_def]
    exact ⟨hg_mero, hg_pos, hg_tend⟩
  have hpq11 : pqOrder 1 1 (fun z : ℂ ↦ Complex.exp (z ^ 2)) = 2 :=
    (pqOrder_one_one_eq_nevanlinnaOrder _).trans
      (by simpa using nevanlinnaOrder_cexp_pow (n := 2) (by omega))
  rw [hasIndexPair_def]
  exact ⟨hg_trans, le_rfl, le_rfl, by rw [hpq11]; norm_num,
    by rw [hpq11]; exact ENNReal.ofNat_lt_top, fun h ↦ by omega⟩

end ExponentialWitnesses

end ValueDistribution
