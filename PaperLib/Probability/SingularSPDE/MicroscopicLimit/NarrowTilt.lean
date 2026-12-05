module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.NarrowWedgePairing

/-!
# Truncated Positive-Exponential Tilt Bounds for Microscopic Narrow-Wedge SHE

Establishes uniform-in-`N` and uniform-in-cutoff-`R` weighted $\ell^2$ bounds for the discrete heat
initial and Duhamel drift terms under the truncated Lipschitz weight
`phiTrunc γ β R (|x| / N) = γ * (|x| / N) - (γ + β) * max (|x| / N - R) 0`.

## Main definitions and results
- `phiTrunc`: piecewise-linear truncated weight exponent.
- `tsum_discreteHeatKernel_mul_exp_phiTrunc_le`,
  `tsum_discreteHeatKernel_sq_mul_exp_phiTrunc_le`: tilted heat kernel bounds.
- `narrowWedge_tilt_init_sum_le`: uniform-in-`(N, R)` truncated-tilt initial propagation $\ell^2$
  bound.
- `narrowWedge_tilt_drift_sum_le`: uniform-in-`(N, R)` truncated-tilt Duhamel drift $\ell^2$ bound.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff

namespace ProbabilityTheory.MicroscopicLimit

section TruncatedExponent

/-- Piecewise-linear truncated weight exponent `γ * u - (γ + β) * max (u - R) 0`.
On `[0, R]` it equals `+γ * u`, on `[R, ∞)` it has slope `-β`, uniformly Lipschitz. -/
@[simp]
def phiTrunc (γ β R u : ℝ) : ℝ :=
  γ * u - (γ + β) * max (u - R) 0

lemma phiTrunc_le_mul {γ β R u : ℝ} (hgb : 0 ≤ γ + β) :
    phiTrunc γ β R u ≤ γ * u := by
  dsimp only [phiTrunc]
  have h1 : 0 ≤ (γ + β) * max (u - R) 0 := mul_nonneg hgb (le_max_right _ _)
  linarith

lemma phiTrunc_le_neg {γ β R u : ℝ} (hgb : 0 ≤ γ + β) :
    phiTrunc γ β R u ≤ (γ + β) * R - β * u := by
  dsimp only [phiTrunc]
  cases le_total (u - R) 0 with
  | inl h =>
    rw [max_eq_right h, mul_zero, sub_zero]
    nlinarith
  | inr h =>
    rw [max_eq_left h]
    linarith

lemma phiTrunc_sub_le {γ β R u v : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    phiTrunc γ β R u - phiTrunc γ β R v ≤ max γ β * |u - v| := by
  dsimp only [phiTrunc]
  have hL1 : γ ≤ max γ β := le_max_left γ β
  have hL2 : β ≤ max γ β := le_max_right γ β
  have hL0 : 0 ≤ max γ β := le_trans hγ hL1
  have h1 : u - v ≤ |u - v| := le_abs_self (u - v)
  have h2 : v - u ≤ |u - v| := by
    simpa [abs_sub_comm] using le_abs_self (v - u)
  rcases le_total (u - R) 0 with hu | hu <;> rcases le_total (v - R) 0 with hv | hv
  · rw [max_eq_right hu, max_eq_right hv, mul_zero, sub_zero, sub_zero]
    calc γ * u - γ * v = γ * (u - v) := by ring
      _ ≤ γ * |u - v| := mul_le_mul_of_nonneg_left h1 hγ
      _ ≤ max γ β * |u - v| := mul_le_mul_of_nonneg_right hL1 (abs_nonneg _)
  · rw [max_eq_right hu, max_eq_left hv]
    have hdiff : γ * u - 0 - (γ * v - (γ + β) * (v - R)) =
        γ * (u - R) + β * (v - R) := by ring
    have hle1 : γ * (u - R) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hγ hu
    have hle2 : β * (v - R) ≤ max γ β * |u - v| :=
      (mul_le_mul_of_nonneg_left (by linarith) hβ).trans
        ((mul_le_mul_of_nonneg_left h2 hβ).trans
          (mul_le_mul_of_nonneg_right hL2 (abs_nonneg _)))
    linarith
  · rw [max_eq_left hu, max_eq_right hv]
    have hdiff : γ * u - (γ + β) * (u - R) - (γ * v - 0) =
        β * (R - u) + γ * (R - v) := by ring
    have hbd1 : β * (R - u) + γ * (R - v) ≤ 0 + max γ β * (u - v) := by
      have : β * (R - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)
      have : γ * (R - v) ≤ γ * (u - v) := mul_le_mul_of_nonneg_left (by linarith) hγ
      have : γ * (u - v) ≤ max γ β * (u - v) := mul_le_mul_of_nonneg_right hL1 (by linarith)
      linarith
    have : max γ β * (u - v) ≤ max γ β * |u - v| := mul_le_mul_of_nonneg_left h1 hL0
    linarith
  · rw [max_eq_left hu, max_eq_left hv]
    calc γ * u - (γ + β) * (u - R) - (γ * v - (γ + β) * (v - R))
        = β * (v - u) := by ring
      _ ≤ β * |u - v| := mul_le_mul_of_nonneg_left h2 hβ
      _ ≤ max γ β * |u - v| := mul_le_mul_of_nonneg_right hL2 (abs_nonneg _)

lemma phiTrunc_mono_R {γ β R₁ R₂ u : ℝ} (hgb : 0 ≤ γ + β) (hR : R₁ ≤ R₂) :
    phiTrunc γ β R₁ u ≤ phiTrunc γ β R₂ u := by
  dsimp only [phiTrunc]
  have hm : max (u - R₂) 0 ≤ max (u - R₁) 0 := max_le_max (sub_le_sub_left hR u) le_rfl
  linarith [mul_le_mul_of_nonneg_left hm hgb]

lemma phiTrunc_eq_mul_of_le {γ β R u : ℝ} (hu : u ≤ R) :
    phiTrunc γ β R u = γ * u := by
  dsimp only [phiTrunc]
  rw [max_eq_right (sub_nonpos.mpr hu), mul_zero, sub_zero]

lemma exp_phiTrunc_le_exp_R {γ β R u : ℝ} (hgb : 0 ≤ γ + β) :
    Real.exp (phiTrunc γ β R u) ≤ Real.exp ((γ + β) * R) * Real.exp (-β * u) := by
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr ((phiTrunc_le_neg hgb).trans_eq (by ring))

lemma tsum_discreteHeatKernel_mul_exp_phiTrunc_le {α r γ β R : ℝ}
    (hα : 0 < α) (hr : 0 ≤ r) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    {N : ℕ} (hN : 1 ≤ N) (y : ℤ) :
    (∑' x : ℤ, Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) ≤
      2 * Real.exp (α * (max γ β) ^ 2 * Real.cosh (max γ β) * r / 2) *
        Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let L : ℝ := max γ β
  have hL : 0 ≤ L := le_trans hγ (le_max_left _ _)
  have hbase := tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr hL hN 0
  rw [Int.cast_zero, abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at hbase
  have hterm : ∀ x : ℤ,
      Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ≤
        Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) *
            Real.exp (L * |((x - y : ℤ) : ℝ)| / (N : ℝ))) := fun x ↦ by
    have htri : |(x : ℝ)| - |(y : ℝ)| ≤ |((x - y : ℤ) : ℝ)| := by
      have h1 : |(x : ℝ)| = |((x - y : ℤ) : ℝ) + (y : ℝ)| := by congr 1; push_cast; ring
      rw [h1]
      linarith [abs_add_le ((x - y : ℤ) : ℝ) (y : ℝ)]
    have hneg : |(y : ℝ)| - |(x : ℝ)| ≤ |((x - y : ℤ) : ℝ)| := by
      have h1 : |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
      rw [h1]
      linarith [abs_sub (x : ℝ) ((x - y : ℤ) : ℝ)]
    have habs_div : abs (|(x : ℝ)| / (N : ℝ) - |(y : ℝ)| / (N : ℝ)) ≤
        |((x - y : ℤ) : ℝ)| / (N : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hN_pos.le
    have hphi : phiTrunc γ β R (|(x : ℝ)| / (N : ℝ)) ≤
        phiTrunc γ β R (|(y : ℝ)| / (N : ℝ)) + L * |((x - y : ℤ) : ℝ)| / (N : ℝ) := by
      have h1 := phiTrunc_sub_le (R := R) (u := |(x : ℝ)| / (N : ℝ))
        (v := |(y : ℝ)| / (N : ℝ)) hγ hβ
      have h2 : L * abs (|(x : ℝ)| / (N : ℝ) - |(y : ℝ)| / (N : ℝ)) ≤
          L * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left habs_div hL
      linarith [show L * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) =
        L * |((x - y : ℤ) : ℝ)| / (N : ℝ) by ring]
    have hsym : DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) =
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) := by
      rw [zero_sub, DiscreteHeat.discreteHeatKernel_neg_space]
    rw [hsym]
    calc Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y))
        ≤ (Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
              Real.exp (L * |((x - y : ℤ) : ℝ)| / (N : ℝ))) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) := by
          refine mul_le_mul_of_nonneg_right ?_ (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr hphi
      _ = _ := by ring
  have hsum_w : Summable fun w : ℤ ↦
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) *
        Real.exp (L * |(w : ℝ)| / (N : ℝ)) := by
    have hw : Summable fun w : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          Real.exp (L * |(w : ℝ)| / (N : ℝ)) := by
      simpa [mul_div_assoc, div_mul_eq_mul_div] using
        DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * r) (L / (N : ℝ))
    exact hw.congr fun w ↦ by rw [zero_sub, DiscreteHeat.discreteHeatKernel_neg_space]
  have hsum_r : Summable fun x : ℤ ↦
      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
        (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) *
          Real.exp (L * |((x - y : ℤ) : ℝ)| / (N : ℝ))) :=
    ((Equiv.subRight y).summable_iff.mpr hsum_w).mul_left _
  have hsum_l : Summable fun x : ℤ ↦
      Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
      (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)) hterm hsum_r
  have htsum := hsum_l.tsum_le_tsum hterm hsum_r
  rw [tsum_mul_left,
    show (∑' x : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) *
          Real.exp (L * |((x - y : ℤ) : ℝ)| / (N : ℝ))) =
        ∑' w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) *
          Real.exp (L * |(w : ℝ)| / (N : ℝ)) from
      (Equiv.subRight y).tsum_eq (fun w : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) *
          Real.exp (L * |(w : ℝ)| / (N : ℝ)))] at htsum
  exact (htsum.trans (mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le)).trans_eq (by ring)

lemma tsum_discreteHeatKernel_sq_mul_exp_phiTrunc_le {α r γ β R : ℝ}
    (hα : 0 < α) (hr : 0 < r) (hγ : 0 ≤ γ) (hβ : 0 ≤ β)
    {N : ℕ} (hN : 1 ≤ N) (y : ℤ) :
    (N : ℝ) * (∑' x : ℤ, Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ^ 2) ≤
      2 * √(2 / α) *
          Real.exp (α * (max γ β) ^ 2 * Real.cosh (2 * max γ β) * r) * (√r)⁻¹ *
        Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let L : ℝ := max γ β
  have hL : 0 ≤ L := le_trans hγ (le_max_left _ _)
  have hbase := tsum_discreteHeatKernel_sq_mul_exp_abs_rescaled_le hα hr hL hN 0
  rw [Int.cast_zero, abs_zero, mul_zero, zero_div, Real.exp_zero, mul_one] at hbase
  have hterm : ∀ x : ℤ,
      (N : ℝ) * (Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ^ 2) ≤
        Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
          ((N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) ^ 2 *
            Real.exp (L * |((x - y : ℤ) : ℝ)| / (N : ℝ)))) := fun x ↦ by
    have htri : |(x : ℝ)| - |(y : ℝ)| ≤ |((x - y : ℤ) : ℝ)| := by
      have h1 : |(x : ℝ)| = |((x - y : ℤ) : ℝ) + (y : ℝ)| := by congr 1; push_cast; ring
      rw [h1]
      linarith [abs_add_le ((x - y : ℤ) : ℝ) (y : ℝ)]
    have hneg : |(y : ℝ)| - |(x : ℝ)| ≤ |((x - y : ℤ) : ℝ)| := by
      have h1 : |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
      rw [h1]
      linarith [abs_sub (x : ℝ) ((x - y : ℤ) : ℝ)]
    have habs_div : abs (|(x : ℝ)| / (N : ℝ) - |(y : ℝ)| / (N : ℝ)) ≤
        |((x - y : ℤ) : ℝ)| / (N : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hN_pos]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hN_pos.le
    have hphi : phiTrunc γ β R (|(x : ℝ)| / (N : ℝ)) ≤
        phiTrunc γ β R (|(y : ℝ)| / (N : ℝ)) + L * |((x - y : ℤ) : ℝ)| / (N : ℝ) := by
      have h1 := phiTrunc_sub_le (R := R) (u := |(x : ℝ)| / (N : ℝ))
        (v := |(y : ℝ)| / (N : ℝ)) hγ hβ
      have h2 : L * abs (|(x : ℝ)| / (N : ℝ) - |(y : ℝ)| / (N : ℝ)) ≤
          L * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left habs_div hL
      linarith [show L * (|((x - y : ℤ) : ℝ)| / (N : ℝ)) =
        L * |((x - y : ℤ) : ℝ)| / (N : ℝ) by ring]
    have hsym : DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) =
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) := by
      rw [zero_sub, DiscreteHeat.discreteHeatKernel_neg_space]
    rw [hsym]
    calc (N : ℝ) * (Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) ^ 2)
        ≤ (N : ℝ) * (Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
            Real.exp (L * |((x - y : ℤ) : ℝ)| / (N : ℝ)) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) ^ 2) := by
          gcongr; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hphi
      _ = _ := by ring
  have hsum_w : Summable fun w : ℤ ↦
      (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) ^ 2 *
        Real.exp (L * |(w : ℝ)| / (N : ℝ))) := by
    have hk1 : ∀ w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) ^ 2 ≤
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) := fun w ↦ by
      have hnn := DiscreteHeat.discreteHeatKernel_nonneg α ((N : ℝ) ^ 2 * r) (0 - w)
      have hle := DiscreteHeat.discreteHeatKernel_le_one α ((N : ℝ) ^ 2 * r) (0 - w)
      nlinarith
    have hw : Summable fun w : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w *
          Real.exp (L * |(w : ℝ)| / (N : ℝ)) := by
      simpa [mul_div_assoc, div_mul_eq_mul_div] using
        DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α ((N : ℝ) ^ 2 * r) (L / (N : ℝ))
    have hw0 : Summable fun w : ℤ ↦
        (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) *
          Real.exp (L * |(w : ℝ)| / (N : ℝ))) :=
      (hw.congr fun w ↦ by
        simp [zero_sub, DiscreteHeat.discreteHeatKernel_neg_space]).mul_left (N : ℝ)
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun w ↦ by
      calc (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) ^ 2 *
            Real.exp (L * |(w : ℝ)| / (N : ℝ)))
          ≤ (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) *
            Real.exp (L * |(w : ℝ)| / (N : ℝ))) := by gcongr; exact hk1 w) hw0
  have hsum_r : Summable fun x : ℤ ↦
      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
        ((N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - (x - y)) ^ 2 *
          Real.exp (L * |((x - y : ℤ) : ℝ)| / (N : ℝ)))) :=
    ((Equiv.subRight y).summable_iff.mpr hsum_w).mul_left _
  have hsum_l : Summable fun x : ℤ ↦
      (N : ℝ) * (Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hsum_r
  have htsum := hsum_l.tsum_le_tsum hterm hsum_r
  have hsub_tsum := (Equiv.subRight y).tsum_eq fun w : ℤ ↦
    (N : ℝ) * (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (0 - w) ^ 2 *
      Real.exp (L * |(w : ℝ)| / (N : ℝ)))
  simp only [Equiv.subRight_apply] at hsub_tsum
  rw [tsum_mul_left, tsum_mul_left, hsub_tsum, tsum_mul_left] at htsum
  exact (htsum.trans (mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le)).trans_eq (by ring)

end TruncatedExponent

section NarrowWedgeTiltedL2

lemma isCadlag_restrict_Icc_nt {c d a b : ℝ} (hsub : Icc a b ⊆ Icc c d)
    (f : ℝ → ℝ) (hf : IsCadlag (fun t : Icc c d ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  let incl : Icc a b → Icc c d := fun t ↦ ⟨t.1, hsub t.2⟩
  have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact
    { isRightContinuous := fun u ↦
        (hf.isRightContinuous (incl u)).comp h_incl.continuousWithinAt fun _ hv ↦ hv
      tendsto_nhdsLT := fun u ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (incl u)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }

lemma isCadlag_const_mul_nt {a b : ℝ} (c : ℝ) {f : Icc a b → ℝ} (hf : IsCadlag f) :
    IsCadlag (fun t : Icc a b ↦ c * f t) :=
  hf.continuous_comp (continuous_const.mul continuous_id)

lemma isCadlag_finset_sum_nt {a b : ℝ} {ι : Type*} (S : Finset ι)
    {f : ι → Icc a b → ℝ} (hf : ∀ i ∈ S, IsCadlag (f i)) :
    IsCadlag (fun t : Icc a b ↦ ∑ i ∈ S, f i t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (IsCadlag.const : IsCadlag (fun _ : Icc a b ↦ (0 : ℝ)))
  | @insert i S hi ih =>
    have h1 := hf i (Finset.mem_insert_self i S)
    have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    convert h1.add h2 using 1
    ext t
    simp [Finset.sum_insert hi]

lemma intervalIntegrable_tsum_abs_nt {a τ : ℝ} (haτ : a ≤ τ)
    {F : ℤ → ℝ → ℝ} (hF_int : ∀ y : ℤ, IntervalIntegrable (F y) volume a τ)
    (hF_sum : Summable fun y : ℤ ↦ ∫ u in a..τ, |F y u|) :
    IntervalIntegrable (fun u ↦ ∑' y : ℤ, F y u) volume a τ := by
  let ν : Measure ℝ := volume.restrict (Ioc a τ)
  have hν_int : ∀ y : ℤ, Integrable (F y) ν := fun y ↦ (hF_int y).1
  have hν_norm_eq : (fun y : ℤ ↦ ∫ u, ‖F y u‖ ∂ν) =
      fun y : ℤ ↦ ∫ u in a..τ, |F y u| := by
    ext y; rw [intervalIntegral.integral_of_le haτ]
    exact integral_congr_ae (.of_forall fun _ ↦ Real.norm_eq_abs _)
  have hν_sum : Summable fun y : ℤ ↦ ∫ u, ‖F y u‖ ∂ν := hν_norm_eq.symm ▸ hF_sum
  have hlin : (∑' y : ℤ, ∫⁻ u, ‖F y u‖ₑ ∂ν) ≠ ⊤ := by
    have heq (y : ℤ) : ∫⁻ u, ‖F y u‖ₑ ∂ν =
        ENNReal.ofReal (∫ u, ‖F y u‖ ∂ν) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hν_int y)).symm
    simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg
      (fun y ↦ integral_nonneg fun _ ↦ norm_nonneg _) hν_sum]
    exact ENNReal.ofReal_ne_top
  have hlint : ∫⁻ u, (∑' y : ℤ, ‖F y u‖ₑ) ∂ν < ⊤ := by
    rw [lintegral_tsum fun y ↦ (hν_int y).1.eNorm]; exact hlin.lt_top
  have hint_tsum : Integrable (fun u ↦ ∑' y : ℤ, F y u) ν :=
    ⟨AEStronglyMeasurable.tsum fun y ↦ (hν_int y).1,
      lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) hlint⟩
  exact intervalIntegrable_iff_integrableOn_Ioc_of_le haτ |>.mpr hint_tsum

lemma integrable_of_bounded_cadlag_ker_nt {α τ C β : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ)
    (_hC : 0 ≤ C) (hβ : 0 ≤ β) (x : ℤ) {f : ℝ → ℤ → ℝ}
    (hf_int : ∀ y : ℤ,
      IntervalIntegrable (fun u ↦ DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * f u y)
        volume 0 τ)
    (hf_bd : ∀ u ∈ Icc (0 : ℝ) τ, ∀ y : ℤ, |f u y| ≤ C * Real.exp (β * |(y : ℝ)|)) :
    Summable fun y : ℤ ↦ ∫ u in (0 : ℝ)..τ,
      |DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * f u y| := by
  have hshift_sum : Summable fun y : ℤ ↦
      DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|) := by
    have h0 := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α τ β).comp_injective
      (show Function.Injective (fun y : ℤ ↦ x - y) from
        fun y₁ y₂ h ↦ by dsimp only at h; omega)
    refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le)
      (fun y ↦ ?_) (h0.mul_left (Real.exp (β * |(x : ℝ)|)))
    change DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|) ≤
      Real.exp (β * |(x : ℝ)|) *
        (DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |((x - y : ℤ) : ℝ)|))
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    have htri : |(y : ℝ)| ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := by
      calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
        _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
    nlinarith [hβ]
  let C₁ : ℝ := τ * (Real.exp (α * τ) * C)
  refine Summable.of_nonneg_of_le
    (fun y ↦ intervalIntegral.integral_nonneg hτ fun _ _ ↦ abs_nonneg _) (fun y ↦ ?_)
    (hshift_sum.mul_left C₁)
  have h_u_le : ∀ u ∈ Icc (0 : ℝ) τ,
      |DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * f u y| ≤
        Real.exp (α * τ) * C *
          (DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|)) :=
    fun u hu ↦ by
      have hexp_mono : Real.exp (α * (τ - (τ - u))) ≤ Real.exp (α * τ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hα.le)
      have hk := (discreteHeatKernel_le_exp_mul hα (sub_nonneg.mpr hu.2) (by linarith [hu.1])
        (x - y)).trans (mul_le_mul_of_nonneg_right hexp_mono
          (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
      rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      calc DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * |f u y|
          ≤ (Real.exp (α * τ) * DiscreteHeat.discreteHeatKernel α τ (x - y)) *
              (C * Real.exp (β * |(y : ℝ)|)) :=
            mul_le_mul hk (hf_bd u hu y) (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
        _ = _ := by ring
  calc ∫ u in (0 : ℝ)..τ, |DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * f u y|
      ≤ ∫ _u in (0 : ℝ)..τ, Real.exp (α * τ) * C *
          (DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|)) :=
        intervalIntegral.integral_mono_on hτ (hf_int y).abs intervalIntegrable_const h_u_le
    _ = C₁ * (DiscreteHeat.discreteHeatKernel α τ (x - y) * Real.exp (β * |(y : ℝ)|)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; dsimp only [C₁]; ring

/-- Uniform-in-`(N, R)` truncated-tilt initial propagation $\ell^2$ bound. -/
lemma narrowWedge_tilt_init_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T r γ β R C_init : ℝ} (hα : 0 < α) (hT : 0 < T) (hr : r ∈ Ioc (0 : ℝ) T)
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (_hC_init : 0 ≤ C_init) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R_m : ℕ}
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R_m)
    (hZ0_sum : ∀ᵐ om ∂μ,
      Summable (fun y : ℤ ↦ Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|))
    (hZ0_int : Integrable (fun om ↦ ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2) μ)
    (hZ0_bd : ∫ om, ((N : ℝ)⁻¹ *
      ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) ^ 2 ∂μ ≤ C_init) :
    let Init_N : ℤ → Ω → ℝ := fun x om ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om
    let A_init : ℝ := 4 * √(2 / α) * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) * C_init
    (∀ x : ℤ, AEMeasurable (Init_N x) μ) ∧
      ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
          Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ)))) *
          ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ ≤
        ENNReal.ofReal (A_init * (√r)⁻¹) := by
  intro Init_N A_init
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hTN_nn : 0 ≤ (N : ℝ) ^ 2 * T := mul_nonneg (sq_nonneg _) hT.le
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hInit_aem : ∀ x : ℤ, AEMeasurable (Init_N x) μ := fun x ↦ by
    let S_L : ℕ → Ω → ℝ := fun L om ↦ ∑ y ∈ DiscreteHeat.latticeBox L,
      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om
    have hS_m : ∀ L : ℕ, Measurable (S_L L) := fun L ↦
      Finset.measurable_sum _ fun y _ ↦ measurable_const.mul
        ((hU.Z'_sm 0 ⟨le_rfl, hTN_nn⟩ y).measurable.mono (𝒢.le 0) le_rfl)
    refine aemeasurable_of_tendsto_metrizable_ae' (fun L ↦ (hS_m L).aemeasurable) ?_
    filter_upwards [hZ0_sum] with om hom
    have hsum : Summable (fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om) := by
      refine Summable.of_norm_bounded hom fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (DiscreteHeat.discreteHeatKernel_le_one _ _ _)).trans
        (le_mul_of_one_le_left (abs_nonneg _)
          (Real.one_le_exp (div_nonneg (mul_nonneg hγ (abs_nonneg _)) hN_pos.le)))
    refine hsum.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun t ↦ ?_)
    refine ⟨t.sup Int.natAbs, fun L hL y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩
    have h1 : y.natAbs ≤ L := (Finset.le_sup hy).trans hL
    have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
    omega
  refine ⟨hInit_aem, ?_⟩
  let S0 : Ω → ℝ := fun om ↦ (N : ℝ)⁻¹ *
    ∑' y : ℤ, Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|
  have hS0_nn : ∀ om, 0 ≤ S0 om := fun om ↦
    mul_nonneg (inv_nonneg.mpr hN_pos.le)
      (tsum_nonneg fun y ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
  have hker0 : ∀ w : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w ≤
      (N : ℝ)⁻¹ * (2 * √(2 / α) * (√r)⁻¹) := fun w ↦ by
    have h := rescaled_discreteHeatKernel_mul_exp_abs_le hα hr.1 le_rfl hN w
    simp only [zero_mul, zero_div, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one] at h
    calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w
        = (N : ℝ)⁻¹ * ((N : ℝ) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) w) := by
            field_simp [hN_pos.ne']
      _ ≤ (N : ℝ)⁻¹ * (2 * √(2 / α) * (√r)⁻¹) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hN_pos.le)
  have hInit_pt : ∀ᵐ om ∂μ, ∀ x : ℤ, |Init_N x om| ^ 2 ≤
      (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
        ∑' y : ℤ,
          DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om| := by
    filter_upwards [hZ0_sum] with om hom x
    have hsum1 : Summable (fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om) := by
      refine Summable.of_norm_bounded hom fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (DiscreteHeat.discreteHeatKernel_le_one _ _ _)).trans
        (le_mul_of_one_le_left (abs_nonneg _)
          (Real.one_le_exp (div_nonneg (mul_nonneg hγ (abs_nonneg _)) hN_pos.le)))
    have hsum2 : Summable (fun y : ℤ ↦
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) :=
      hsum1.abs.congr fun y ↦ by
        rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
    have h_abs : |Init_N x om| ≤ ∑' y : ℤ,
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om| := by
      have hnt := norm_tsum_le_tsum_norm hsum1.norm
      simp only [Real.norm_eq_abs] at hnt
      refine hnt.trans_eq (tsum_congr fun y ↦ ?_)
      rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
    have h_unif : |Init_N x om| ≤ 2 * √(2 / α) * (√r)⁻¹ * S0 om := by
      refine h_abs.trans ?_
      have hterm : ∀ y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
          |Z' 0 y om| ≤ (2 * √(2 / α) * (√r)⁻¹ * (N : ℝ)⁻¹) *
            (Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) := fun y ↦ by
        calc DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|
            ≤ ((N : ℝ)⁻¹ * (2 * √(2 / α) * (√r)⁻¹)) * |Z' 0 y om| :=
              mul_le_mul_of_nonneg_right (hker0 (x - y)) (abs_nonneg _)
          _ ≤ ((N : ℝ)⁻¹ * (2 * √(2 / α) * (√r)⁻¹)) *
                (Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) :=
              mul_le_mul_of_nonneg_left
                (le_mul_of_one_le_left (abs_nonneg _)
                  (Real.one_le_exp (div_nonneg (mul_nonneg hγ (abs_nonneg _)) hN_pos.le)))
                (by positivity)
          _ = _ := by ring
      refine (hsum2.tsum_le_tsum hterm (hom.mul_left _)).trans_eq ?_
      rw [tsum_mul_left]; dsimp only [S0]; ring
    rw [sq]
    exact mul_le_mul h_unif h_abs (abs_nonneg _) (by positivity)
  let w : ℤ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))))
  have hsq_aem : ∀ x : ℤ,
      AEMeasurable (fun om ↦ ENNReal.ofReal (|Init_N x om| ^ 2)) μ := fun x ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuous_abs.measurable.comp_aemeasurable (hInit_aem x)).pow_const 2)
  have htsum_swap : ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ =
      ∫⁻ om, ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ := by
    have haem_w : ∀ x : ℤ,
        AEMeasurable (fun om ↦ w x * ENNReal.ofReal (|Init_N x om| ^ 2)) μ :=
      fun x ↦ (hsq_aem x).const_mul (w x)
    calc ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ
        = ∑' x : ℤ, ∫⁻ om, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ :=
          tsum_congr fun x ↦ (lintegral_const_mul'' (w x) (hsq_aem x)).symm
      _ = ∫⁻ om, ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ :=
          (lintegral_tsum haem_w).symm
  rw [htsum_swap]
  have hae_om : ∀ᵐ om ∂μ, ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ≤
      ENNReal.ofReal (4 * √(2 / α) * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
        (√r)⁻¹ * S0 om ^ 2) := by
    filter_upwards [hZ0_sum, hInit_pt] with om hsum_om hom
    have hx_le : ∀ x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ≤
        ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
          ∑' y : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
            Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) :=
      fun x ↦ by
        have hpt := hom x
        have hsum_xy : Summable (fun y : ℤ ↦
            DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) := by
          refine hsum_om.of_nonneg_of_le
            (fun y ↦ mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _))
            fun y ↦ ?_
          exact (mul_le_of_le_one_left (abs_nonneg _)
            (DiscreteHeat.discreteHeatKernel_le_one _ _ _)).trans (le_mul_of_one_le_left
              (abs_nonneg _) (Real.one_le_exp (div_nonneg (mul_nonneg hγ (abs_nonneg _))
                hN_pos.le)))
        calc w x * ENNReal.ofReal (|Init_N x om| ^ 2)
            ≤ w x * ENNReal.ofReal ((2 * √(2 / α) * (√r)⁻¹ * S0 om) *
                ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
                  |Z' 0 y om|) :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hpt) zero_le
          _ = ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
                (w x * ENNReal.ofReal (∑' y : ℤ,
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
                    |Z' 0 y om|)) := by
              rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (hS0_nn om))]; ring
          _ = ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
                ∑' y : ℤ, w x * ENNReal.ofReal
                  (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) *
                    |Z' 0 y om|) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _)) hsum_xy,
                ENNReal.tsum_mul_left]
          _ = _ := by
              congr 1; refine tsum_congr fun y ↦ ?_
              dsimp only [w]
              rw [← ENNReal.ofReal_mul
                (mul_nonneg (inv_nonneg.mpr hN_pos.le) (Real.exp_pos _).le)]
              congr 1; ring
    calc ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2)
        ≤ ∑' x : ℤ, ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
            ∑' y : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
              Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) :=
          tsum_le_tsum hx_le
      _ = ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
            ∑' y : ℤ, ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
              Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
              DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) := by
          rw [ENNReal.tsum_mul_left, tsum_comm]
      _ ≤ ENNReal.ofReal (2 * √(2 / α) * (√r)⁻¹ * S0 om) *
            ENNReal.ofReal (2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) * S0 om) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          have hy_le : ∀ y : ℤ, ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
                Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) ≤
              ENNReal.ofReal (2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
                ((N : ℝ)⁻¹ * Real.exp (γ * |(y : ℝ)| / (N : ℝ)) *
                  |Z' 0 y om|)) := fun y ↦ by
            have hrew : ∀ x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
                  Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * |Z' 0 y om|) =
                ENNReal.ofReal (Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
                  DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) *
                  ENNReal.ofReal ((N : ℝ)⁻¹ * |Z' 0 y om|) := fun x ↦ by
              rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))]
              congr 1; ring
            simp_rw [hrew, ENNReal.tsum_mul_right]
            have hgb : 0 ≤ γ + β := add_nonneg hγ hβ
            have hsum_k : Summable fun x : ℤ ↦
                Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) := by
              have hbase_sum := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α
                ((N : ℝ) ^ 2 * r) (γ / (N : ℝ))).comp_injective
                (show Function.Injective (fun x : ℤ ↦ x - y) from
                  fun x₁ x₂ h ↦ by dsimp only at h; omega)
              refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)) (fun x ↦ ?_)
                (hbase_sum.mul_left (Real.exp (γ * |(y : ℝ)| / (N : ℝ))))
              have hle1 : Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) ≤
                  Real.exp (γ * |(x : ℝ)| / (N : ℝ)) :=
                Real.exp_le_exp.mpr ((phiTrunc_le_mul hgb).trans_eq (by ring))
              have htri : |(x : ℝ)| ≤ |(y : ℝ)| + |((x - y : ℤ) : ℝ)| := by
                calc |(x : ℝ)| = |(y : ℝ) + ((x - y : ℤ) : ℝ)| := by
                      congr 1; push_cast; ring
                  _ ≤ |(y : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_add_le _ _
              have hle2 : Real.exp (γ * |(x : ℝ)| / (N : ℝ)) ≤
                  Real.exp (γ * |(y : ℝ)| / (N : ℝ)) *
                    Real.exp (γ / (N : ℝ) * |((x - y : ℤ) : ℝ)|) := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have hdiv : (γ * |(y : ℝ)| + γ * |((x - y : ℤ) : ℝ)|) / (N : ℝ) =
                    γ * |(y : ℝ)| / (N : ℝ) +
                      γ / (N : ℝ) * |((x - y : ℤ) : ℝ)| := by ring
                rw [← hdiv]
                exact div_le_div_of_nonneg_right (by nlinarith [hγ, htri]) hN_pos.le
              calc Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)
                  ≤ Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) :=
                    mul_le_mul_of_nonneg_right hle1 (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
                _ ≤ (Real.exp (γ * |(y : ℝ)| / (N : ℝ)) *
                      Real.exp (γ / (N : ℝ) * |((x - y : ℤ) : ℝ)|)) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) :=
                    mul_le_mul_of_nonneg_right hle2 (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
                _ = _ := by
                    dsimp only [Function.comp_apply]
                    ring
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (Real.exp_pos _).le
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)) hsum_k,
              ← ENNReal.ofReal_mul (tsum_nonneg fun x ↦ mul_nonneg (Real.exp_pos _).le
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))]
            refine ENNReal.ofReal_le_ofReal ?_
            have hk_tsum_base : Summable fun x : ℤ ↦ Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) := by
              have hbase_sum := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α
                ((N : ℝ) ^ 2 * r) (γ / (N : ℝ))).comp_injective
                (show Function.Injective (fun x : ℤ ↦ x - y) from
                  fun x₁ x₂ h ↦ by dsimp only at h; omega)
              refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)) (fun x ↦ ?_)
                (hbase_sum.mul_left (Real.exp (γ * |(y : ℝ)| / (N : ℝ))))
              have htri : |(x : ℝ)| ≤ |(y : ℝ)| + |((x - y : ℤ) : ℝ)| := by
                calc |(x : ℝ)| = |(y : ℝ) + ((x - y : ℤ) : ℝ)| := by
                      congr 1; push_cast; ring
                  _ ≤ |(y : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_add_le _ _
              have hle2 : Real.exp (γ * |(x : ℝ)| / (N : ℝ)) ≤
                  Real.exp (γ * |(y : ℝ)| / (N : ℝ)) *
                    Real.exp (γ / (N : ℝ) * |((x - y : ℤ) : ℝ)|) := by
                rw [← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_
                have hdiv : (γ * |(y : ℝ)| + γ * |((x - y : ℤ) : ℝ)|) / (N : ℝ) =
                    γ * |(y : ℝ)| / (N : ℝ) +
                      γ / (N : ℝ) * |((x - y : ℤ) : ℝ)| := by ring
                rw [← hdiv]
                exact div_le_div_of_nonneg_right (by nlinarith [hγ, htri]) hN_pos.le
              calc Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)
                  ≤ (Real.exp (γ * |(y : ℝ)| / (N : ℝ)) *
                      Real.exp (γ / (N : ℝ) * |((x - y : ℤ) : ℝ)|)) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) :=
                    mul_le_mul_of_nonneg_right hle2 (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
                _ = _ := by
                    dsimp only [Function.comp_apply]
                    ring
            have hk_tsum : ∑' x : ℤ, Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
                DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) ≤
                2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
                  Real.exp (γ * |(y : ℝ)| / (N : ℝ)) := by
              calc ∑' x : ℤ, Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)
                  ≤ ∑' x : ℤ, Real.exp (γ * |(x : ℝ)| / (N : ℝ)) *
                      DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) :=
                    hsum_k.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right
                      (Real.exp_le_exp.mpr ((phiTrunc_le_mul hgb).trans_eq (by ring)))
                      (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)) hk_tsum_base
                _ = ∑' x : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (y - x) *
                      Real.exp (γ * |(x : ℝ)| / (N : ℝ)) := tsum_congr fun x ↦ by
                    rw [mul_comm, show x - y = -(y - x) by ring,
                      DiscreteHeat.discreteHeatKernel_neg_space]
                _ ≤ 2 * Real.exp (α * γ ^ 2 * Real.cosh γ * r / 2) *
                      Real.exp (γ * |(y : ℝ)| / (N : ℝ)) :=
                    tsum_discreteHeatKernel_mul_exp_abs_rescaled_le hα hr.1.le hγ hN y
                _ ≤ 2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
                      Real.exp (γ * |(y : ℝ)| / (N : ℝ)) := by
                    have hrT : r ≤ T := hr.2
                    have hcb : 0 ≤ Real.cosh γ := (Real.cosh_pos γ).le
                    gcongr
            calc (∑' x : ℤ, Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) *
                    DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y)) *
                    ((N : ℝ)⁻¹ * |Z' 0 y om|)
                ≤ (2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
                    Real.exp (γ * |(y : ℝ)| / (N : ℝ))) * ((N : ℝ)⁻¹ * |Z' 0 y om|) :=
                  mul_le_mul_of_nonneg_right hk_tsum (by positivity)
              _ = _ := by ring
          refine (tsum_le_tsum hy_le).trans_eq ?_
          have heq_y : ∀ y : ℤ,
              2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
                ((N : ℝ)⁻¹ * Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) =
              (2 * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) * (N : ℝ)⁻¹) *
                (Real.exp (γ * |(y : ℝ)| / (N : ℝ)) * |Z' 0 y om|) := fun y ↦ by ring
          simp_rw [heq_y]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ by positivity)
              (hsum_om.mul_left _), tsum_mul_left]
          congr 1; dsimp only [S0]; ring
      _ = ENNReal.ofReal (4 * √(2 / α) * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
            (√r)⁻¹ * S0 om ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  calc ∫⁻ om, ∑' x : ℤ, w x * ENNReal.ofReal (|Init_N x om| ^ 2) ∂μ
      ≤ ∫⁻ om, ENNReal.ofReal
          (4 * √(2 / α) * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
            (√r)⁻¹ * S0 om ^ 2) ∂μ := lintegral_mono_ae hae_om
    _ = ENNReal.ofReal (4 * √(2 / α) * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
          (√r)⁻¹ * ∫ om, S0 om ^ 2 ∂μ) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hZ0_int.const_mul _)
          (.of_forall fun om ↦ by positivity), integral_const_mul]
    _ ≤ ENNReal.ofReal (A_init * (√r)⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc 4 * √(2 / α) * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
              (√r)⁻¹ * ∫ om, S0 om ^ 2 ∂μ
            ≤ 4 * √(2 / α) * Real.exp (α * γ ^ 2 * Real.cosh γ * T / 2) *
                (√r)⁻¹ * C_init := by gcongr
          _ = A_init * (√r)⁻¹ := by dsimp only [A_init]; ring

/-- Uniform-in-`(N, R)` truncated-tilt Duhamel drift $\ell^2$ bound. -/
lemma narrowWedge_tilt_drift_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T r γ β R : ℝ} (hα : 0 < α) (hT : 0 < T) (hr : r ∈ Ioc (0 : ℝ) T)
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R_m : ℕ} (_hCD : 0 ≤ C_D)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R_m)
    (hZ_int : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : ℤ,
      Integrable (fun om ↦ |Z' ((N : ℝ) ^ 2 * s) x om| ^ 2) μ)
    (hZ_bd_N : ∃ β₀ < β, ∃ B ≥ (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) T, ∀ y : ℤ,
      ∫ om, |Z' ((N : ℝ) ^ 2 * s) y om| ^ 2 ∂μ ≤
        B * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ)))
    (hae_duhamel : ∀ᵐ om ∂μ, ∃ Cω : ℝ, 0 ≤ Cω ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
        |Z' τ x om| ≤ Cω * Real.exp ((β / (N : ℝ) + 1) * |(x : ℝ)|) ∧
        |D' τ x om| ≤ Cω * Real.exp ((β / (N : ℝ) + 1) * |(x : ℝ)|) ∧
        |microscopicHeatMartingale α Z' D' τ x om| ≤
          Cω * Real.exp ((β / (N : ℝ) + 1) * |(x : ℝ)|)) ∧
      (∀ a b τ : ℝ, 0 ≤ a → a ≤ τ → τ ≤ b → b ≤ (N : ℝ) ^ 2 * T →
        ∀ x : ℤ, Z' τ x om =
          (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (τ - a) (x - y) * Z' a y om) +
          (∫ u in a..τ, ∑' y : ℤ,
            DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * D' u y om) +
          (microscopicHeatMartingale α Z' D' τ x om -
            microscopicHeatMartingale α Z' D' a x om) +
          ∫ u in a..τ, ∑' y : ℤ,
            (α / 2) * DiscreteHeat.discreteLaplacian
              (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) *
              (microscopicHeatMartingale α Z' D' u y om -
                microscopicHeatMartingale α Z' D' a y om)))
    (hInit_aem : ∀ x : ℤ, AEMeasurable (fun om ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r) (x - y) * Z' 0 y om) μ)
    (hNoise_aem : ∀ x : ℤ, AEMeasurable (fun om ↦
      (microscopicHeatMartingale α Z' D' ((N : ℝ) ^ 2 * r) x om -
        microscopicHeatMartingale α Z' D' 0 x om) +
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u)) (x - y) *
          (microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' 0 y om)) μ)
    (hQ_aesm : AEStronglyMeasurable (fun s : ℝ ↦ √s * ((N : ℝ)⁻¹ * ∑' y : ℤ,
      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
        ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ))
      (volume.restrict (Ioc 0 T))) :
    let Drift_N : ℤ → Ω → ℝ := fun x om ↦
      ∫ u in (0 : ℝ)..((N : ℝ) ^ 2 * r), ∑' y : ℤ,
        DiscreteHeat.discreteHeatKernel α ((N : ℝ) ^ 2 * r - u) (x - y) * D' u y om
    let L : ℝ := max γ β
    let A_drift : ℝ := 2 * C_D ^ 2 * T * √T * Real.exp (α * L ^ 2 * Real.cosh L * T / 2)
    let Q : ℝ → ℝ := fun s ↦ (N : ℝ)⁻¹ * ∑' y : ℤ,
      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
        ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ
    (∀ x : ℤ, AEMeasurable (Drift_N x) μ) ∧
      ∑' x : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
          Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ)))) *
          ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂μ ≤
        ENNReal.ofReal (A_drift * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
  intro Drift_N L A_drift Q
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let τ : ℝ := (N : ℝ) ^ 2 * r
  have hτ_nn : 0 ≤ τ := mul_nonneg (sq_nonneg _) hr.1.le
  have hτ_TN : τ ≤ (N : ℝ) ^ 2 * T := mul_le_mul_of_nonneg_left hr.2 (sq_nonneg _)
  let 𝒢 := (ℱ.ambientNullAugmentation μ).rightCont
  have hDrift_aem : ∀ x : ℤ, AEMeasurable (Drift_N x) μ := fun x ↦ by
    let Init_N : Ω → ℝ := fun om ↦
      ∑' y : ℤ, DiscreteHeat.discreteHeatKernel α τ (x - y) * Z' 0 y om
    let Noise_N : Ω → ℝ := fun om ↦
      (microscopicHeatMartingale α Z' D' τ x om -
        microscopicHeatMartingale α Z' D' 0 x om) +
      ∫ u in (0 : ℝ)..τ, ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) *
          (microscopicHeatMartingale α Z' D' u y om -
            microscopicHeatMartingale α Z' D' 0 y om)
    have hZτ_m : Measurable (Z' τ x) :=
      (hU.Z'_sm τ ⟨hτ_nn, hτ_TN⟩ x).measurable.mono (𝒢.le τ) le_rfl
    have haem_rhs : AEMeasurable (fun om ↦ Z' τ x om - Init_N om - Noise_N om) μ :=
      (hZτ_m.aemeasurable.sub (hInit_aem x)).sub (hNoise_aem x)
    refine haem_rhs.congr ?_
    filter_upwards [hae_duhamel] with om ⟨_, _, _, hduh⟩
    have hid := hduh 0 τ τ le_rfl hτ_nn le_rfl hτ_TN x
    simp only [sub_zero] at hid
    dsimp only [Drift_N, Init_N, Noise_N, τ] at hid ⊢
    linarith
  refine ⟨hDrift_aem, ?_⟩
  let K_x : ℤ → ℝ → ℤ → ℝ :=
    fun x u y ↦ DiscreteHeat.discreteHeatKernel α (τ - u) (x - y)
  have hK_cont : ∀ (x y : ℤ), ContinuousOn (fun u ↦ K_x x u y) (Icc 0 τ) := fun x y ↦ by
    refine (((DiscreteHeat.continuous_discreteHeatFourier α (x - y)).comp
      ((continuous_const (y := τ)).sub continuous_id)).continuousOn).congr fun u hu ↦ ?_
    simp only [Function.comp_apply, Pi.sub_apply, id_eq, K_x]
    exact DiscreteHeat.discreteHeatKernel_eq_discreteHeatFourier hα (sub_nonneg.mpr hu.2) (x - y)
  have hK_jm : ∀ (x y : ℤ), Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ K_x x p.1.1 y) :=
    fun x y ↦ (continuousOn_iff_continuous_domRestrict.mp (hK_cont x y)).measurable.comp
      measurable_fst
  have hZ_jm : ∀ y : ℤ,
      Measurable (fun p : Icc (0 : ℝ) τ × Ω ↦ Z' p.1.1 y p.2) := fun y ↦
    jointMeasurable_Z'_of_upgraded hU hτ_nn le_rfl hτ_TN y
  let clamp : ℝ → Icc (0 : ℝ) τ := fun u ↦
    ⟨min τ (max 0 u), le_min hτ_nn (le_max_left 0 u), min_le_left τ _⟩
  have hclamp_m : Measurable clamp :=
    ((continuous_const (y := τ)).min ((continuous_const (y := (0 : ℝ))).max
      continuous_id)).subtype_mk _ |>.measurable
  let F : ℤ → ℤ → ℝ × Ω → ℝ≥0∞ := fun x y p ↦
    if p.1 ∈ Ioo (0 : ℝ) τ then
      ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
        (K_x x (clamp p.1).1 y * Z' (clamp p.1).1 y p.2 ^ 2))
    else 0
  have hF_m : ∀ x y : ℤ, Measurable (F x y) := fun x y ↦ by
    refine Measurable.ite (measurableSet_Ioo.preimage measurable_fst) ?_ measurable_const
    have h1 : Measurable (fun p : ℝ × Ω ↦ K_x x (clamp p.1).1 y) :=
      (hK_jm x y).comp (hclamp_m.prodMap measurable_id)
    have h2 : Measurable (fun p : ℝ × Ω ↦ Z' (clamp p.1).1 y p.2 ^ 2) :=
      ((hZ_jm y).comp (hclamp_m.prodMap measurable_id)).pow_const 2
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (h1.mul h2))
  have hDrift_pt : ∀ x : ℤ, ∀ᵐ om ∂μ,
      ENNReal.ofReal (|Drift_N x om| ^ 2) ≤ ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume := by
    intro x
    filter_upwards [hae_duhamel] with om ⟨Cω, hCω, hbd_ω, _⟩
    let β' : ℝ := β / (N : ℝ) + 1
    have hβ' : 0 ≤ β' := by positivity
    have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) :=
      Icc_subset_Icc le_rfl hτ_TN
    have hD_int_y : ∀ y : ℤ,
        IntervalIntegrable (fun u ↦ K_x x u y * D' u y om) volume 0 τ := fun y ↦ by
      have hZ_cad_y : IsCadlag (fun t : Icc (0 : ℝ) τ ↦ Z' t.1 y om) :=
        isCadlag_restrict_Icc_nt hsub (fun t ↦ Z' t y om) (hU.Z'_cad om y)
      have hlap_cad : IsCadlag (fun t : Icc (0 : ℝ) τ ↦
          (α / 2) * DiscreteHeat.discreteLaplacian (Z' t.1 · om) y) := by
        have h1 :=
          isCadlag_restrict_Icc_nt hsub (fun t ↦ Z' t (y + 1) om) (hU.Z'_cad om (y + 1))
        have h2 :=
          isCadlag_restrict_Icc_nt hsub (fun t ↦ Z' t (y - 1) om) (hU.Z'_cad om (y - 1))
        have heq : (fun t : Icc (0 : ℝ) τ ↦
            (α / 2) * DiscreteHeat.discreteLaplacian (Z' t.1 · om) y) =
            fun t ↦ (α / 2) * (Z' t.1 (y + 1) om + Z' t.1 (y - 1) om - 2 * Z' t.1 y om) :=
          rfl
        rw [heq]
        exact ((h1.add h2).sub (hZ_cad_y.continuous_comp (continuous_const.mul continuous_id)))
          |>.continuous_comp (continuous_const.mul continuous_id)
      have hlap_int : IntervalIntegrable
          (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y) volume 0 τ :=
        DiscreteHeat.intervalIntegrable_of_isCadlag
          hlap_cad ⟨le_rfl, hτ_nn⟩ ⟨hτ_nn, le_rfl⟩
      have hsum_int := hU.drift_int om y τ ⟨hτ_nn, hτ_TN⟩
      have hD_int : IntervalIntegrable (fun u ↦ D' u y om) volume 0 τ :=
        (hsum_int.sub hlap_int).congr fun u _ ↦ by ring
      exact hD_int.continuousOn_mul (by rw [uIcc_of_le hτ_nn]; exact hK_cont x y)
    have hZ_int_y : ∀ y : ℤ,
        IntervalIntegrable (fun u ↦ K_x x u y * |Z' u y om|) volume 0 τ := fun y ↦ by
      have hZ_cad_y : IsCadlag (fun t : Icc (0 : ℝ) τ ↦ |Z' t.1 y om|) :=
        (isCadlag_restrict_Icc_nt hsub (fun t ↦ Z' t y om) (hU.Z'_cad om y)).continuous_comp
          continuous_abs
      exact (DiscreteHeat.intervalIntegrable_of_isCadlag hZ_cad_y ⟨le_rfl, hτ_nn⟩
        ⟨hτ_nn, le_rfl⟩).continuousOn_mul (by rw [uIcc_of_le hτ_nn]; exact hK_cont x y)
    have hD_sum : Summable fun y : ℤ ↦ ∫ u in (0 : ℝ)..τ, |K_x x u y * D' u y om| :=
      integrable_of_bounded_cadlag_ker_nt hα hτ_nn hCω hβ' x hD_int_y
        fun u hu y ↦ (hbd_ω u (hsub hu) y).2.1
    have hZ_sum : Summable fun y : ℤ ↦ ∫ u in (0 : ℝ)..τ, |K_x x u y * (|Z' u y om|)| :=
      integrable_of_bounded_cadlag_ker_nt hα hτ_nn hCω hβ' x hZ_int_y
        fun u hu y ↦ by simpa only [abs_abs] using (hbd_ω u (hsub hu) y).1
    have hD_tsum_int :
        IntervalIntegrable (fun u ↦ ∑' y : ℤ, K_x x u y * D' u y om) volume 0 τ :=
      intervalIntegrable_tsum_abs_nt hτ_nn hD_int_y hD_sum
    have hg_tsum_int :
        IntervalIntegrable (fun u ↦ ∑' y : ℤ, K_x x u y * |Z' u y om|) volume 0 τ :=
      intervalIntegrable_tsum_abs_nt hτ_nn hZ_int_y hZ_sum
    let g : ℝ → ℝ := fun u ↦ ∑' y : ℤ, K_x x u y * |Z' u y om|
    have hpt_u : ∀ u ∈ Icc (0 : ℝ) τ,
        |∑' y : ℤ, K_x x u y * D' u y om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * g u :=
      fun u hu ↦ by
      have huTN := hsub hu
      have hsum_Z : Summable fun y : ℤ ↦ K_x x u y * |Z' u y om| := by
        have hbase :=
          (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α (τ - u) β').comp_injective
            (show Function.Injective (fun y : ℤ ↦ x - y) from
              fun y₁ y₂ h ↦ by dsimp only at h; omega)
        refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg
          (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _)) (fun y ↦ ?_)
          (hbase.mul_left (Cω * Real.exp (β' * |(x : ℝ)|)))
        change K_x x u y * |Z' u y om| ≤
          Cω * Real.exp (β' * |(x : ℝ)|) *
            (DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) *
              Real.exp (β' * |((x - y : ℤ) : ℝ)|))
        have htri : |(y : ℝ)| ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := by
          calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
            _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
        calc K_x x u y * |Z' u y om|
            ≤ K_x x u y * (Cω * Real.exp (β' * |(y : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (hbd_ω u huTN y).1
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          _ ≤ K_x x u y * (Cω * (Real.exp (β' * |(x : ℝ)|) *
                Real.exp (β' * |((x - y : ℤ) : ℝ)|))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCω)
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [hβ'])
          _ = _ := by dsimp only [K_x]; ring
      have hsum_D : Summable fun y : ℤ ↦ K_x x u y * D' u y om := by
        refine Summable.of_norm_bounded (hsum_Z.mul_left (C_D * ((N : ℝ) ^ 2)⁻¹)) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
        calc K_x x u y * |D' u y om|
            ≤ K_x x u y * (C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' u y om|) :=
              mul_le_mul_of_nonneg_left (hU.D'_bd om y u huTN)
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          _ = _ := by ring
      have hnt := norm_tsum_le_tsum_norm hsum_D.norm
      simp only [Real.norm_eq_abs] at hnt
      refine hnt.trans ?_
      rw [← tsum_mul_left]
      refine hsum_D.abs.tsum_le_tsum (fun y ↦ ?_) (hsum_Z.mul_left _)
      rw [abs_mul, abs_of_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)]
      calc K_x x u y * |D' u y om|
          ≤ K_x x u y * (C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' u y om|) :=
            mul_le_mul_of_nonneg_left (hU.D'_bd om y u huTN)
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        _ = _ := by ring
    have hg_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) τ, |g u| ≤ M := by
      have hcosh : 0 ≤ Real.cosh β' - 1 := sub_nonneg.mpr (Real.one_le_cosh β')
      refine ⟨Cω * Real.exp (β' * |(x : ℝ)|) *
          (2 * Real.exp (α * (Real.cosh β' - 1) * τ)), by positivity, fun u hu ↦ ?_⟩
      rw [abs_of_nonneg (tsum_nonneg fun y ↦ mul_nonneg
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (abs_nonneg _))]
      have hbase :=
        (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs α (τ - u) β').comp_injective
          (show Function.Injective (fun y : ℤ ↦ x - y) from
            fun y₁ y₂ h ↦ by dsimp only at h; omega)
      have hterm : ∀ y : ℤ, K_x x u y * |Z' u y om| ≤
          Cω * Real.exp (β' * |(x : ℝ)|) *
            (DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) *
              Real.exp (β' * |((x - y : ℤ) : ℝ)|)) := fun y ↦ by
        have htri : |(y : ℝ)| ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := by
          calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
            _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
        calc K_x x u y * |Z' u y om|
            ≤ K_x x u y * (Cω * Real.exp (β' * |(y : ℝ)|)) :=
              mul_le_mul_of_nonneg_left (hbd_ω u (hsub hu) y).1
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          _ ≤ K_x x u y * (Cω * (Real.exp (β' * |(x : ℝ)|) *
                Real.exp (β' * |((x - y : ℤ) : ℝ)|))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCω)
                (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [hβ'])
          _ = _ := by dsimp only [K_x]; ring
      have hsum_Z : Summable fun y : ℤ ↦ K_x x u y * |Z' u y om| :=
        Summable.of_nonneg_of_le (fun y ↦
          mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
            (abs_nonneg _)) hterm (hbase.mul_left _)
      refine (hsum_Z.tsum_le_tsum hterm (hbase.mul_left _)).trans ?_
      rw [tsum_mul_left, show (∑' y : ℤ,
          DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) *
            Real.exp (β' * |((x - y : ℤ) : ℝ)|)) =
          ∑' z : ℤ,
            DiscreteHeat.discreteHeatKernel α (τ - u) z * Real.exp (β' * |(z : ℝ)|) from
        (Equiv.subLeft x).tsum_eq fun z ↦ DiscreteHeat.discreteHeatKernel α (τ - u) z *
          Real.exp (β' * |(z : ℝ)|)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (DiscreteHeat.tsum_discreteHeatKernel_mul_exp_abs_le
        hα (sub_nonneg.mpr hu.2) β').trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (by linarith [hu.1]) (mul_nonneg hα.le hcosh))) zero_le_two)
    obtain ⟨M_g, hM_g0, hM_g⟩ := hg_bd
    have hg_sq_int : IntervalIntegrable (fun u ↦ g u ^ 2) volume 0 τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_nn]
      have hIoc_fin : volume (Ioc (0 : ℝ) τ) ≠ ⊤ := measure_Ioc_lt_top.ne
      refine (integrableOn_const (C := M_g ^ 2) (hs := hIoc_fin)).mono'
        (hg_tsum_int.1.aestronglyMeasurable.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g u)]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hM_g0, abs_abs]; exact hM_g u ⟨hu.1.le, hu.2⟩)
    have hDrift_abs :
        |Drift_N x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * ∫ u in (0 : ℝ)..τ, g u := by
      refine (intervalIntegral.abs_integral_le_integral_abs hτ_nn).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hτ_nn hD_tsum_int.abs
        (hg_tsum_int.const_mul _) hpt_u
    have hDrift_sq : |Drift_N x om| ^ 2 ≤
        (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * ∫ u in (0 : ℝ)..τ, g u ^ 2 := by
      have hsq1 : |Drift_N x om| ^ 2 ≤
          (C_D * ((N : ℝ) ^ 2)⁻¹ * ∫ u in (0 : ℝ)..τ, g u) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hDrift_abs 2
      have hsq2 : (∫ u in (0 : ℝ)..τ, g u) ^ 2 ≤ τ * ∫ u in (0 : ℝ)..τ, g u ^ 2 := by
        simpa only [sub_zero] using
          sq_intervalIntegral_le_sub_mul_integral_sq hτ_nn hg_tsum_int hg_sq_int
      calc |Drift_N x om| ^ 2
          ≤ (C_D * ((N : ℝ) ^ 2)⁻¹) ^ 2 * (∫ u in (0 : ℝ)..τ, g u) ^ 2 := by
              rw [← mul_pow]; exact hsq1
        _ ≤ (C_D * ((N : ℝ) ^ 2)⁻¹) ^ 2 * (τ * ∫ u in (0 : ℝ)..τ, g u ^ 2) :=
              mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
        _ = (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * ∫ u in (0 : ℝ)..τ, g u ^ 2 := by
              dsimp only [τ]; field_simp [hN_ne]
    have hg_sq_pt : ∀ u ∈ Ioo (0 : ℝ) τ,
        ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * g u ^ 2) ≤
          ∑' y : ℤ, F x y (u, om) := fun u hu ↦ by
      have huIcc : u ∈ Icc (0 : ℝ) τ := ⟨hu.1.le, hu.2.le⟩
      have huTN := hsub huIcc
      have hK_nn : ∀ y : ℤ, 0 ≤ K_x x u y := fun y ↦
        DiscreteHeat.discreteHeatKernel_nonneg _ _ _
      have hK_sum : Summable fun y : ℤ ↦ K_x x u y :=
        ((Equiv.subLeft x).summable_iff).mpr
          (DiscreteHeat.summable_discreteHeatKernel α (τ - u))
      have hK_tsum : ∑' y : ℤ, K_x x u y ≤ 1 := by
        rw [show (∑' y : ℤ, K_x x u y) =
            ∑' z : ℤ, DiscreteHeat.discreteHeatKernel α (τ - u) z from
          (Equiv.subLeft x).tsum_eq fun z ↦ DiscreteHeat.discreteHeatKernel α (τ - u) z,
          DiscreteHeat.tsum_discreteHeatKernel hα (sub_nonneg.mpr hu.2.le)]
      have hsum2 : Summable fun y : ℤ ↦ K_x x u y * Z' u y om ^ 2 := by
        have hbase :=
          (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs
            α (τ - u) (2 * β')).comp_injective
            (show Function.Injective (fun y : ℤ ↦ x - y) from
              fun y₁ y₂ h ↦ by dsimp only at h; omega)
        refine Summable.of_nonneg_of_le
          (fun y ↦ mul_nonneg (hK_nn y) (sq_nonneg _)) (fun y ↦ ?_)
          (hbase.mul_left (Cω ^ 2 * Real.exp (2 * β' * |(x : ℝ)|)))
        change K_x x u y * Z' u y om ^ 2 ≤
          Cω ^ 2 * Real.exp (2 * β' * |(x : ℝ)|) *
            (DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) *
              Real.exp (2 * β' * |((x - y : ℤ) : ℝ)|))
        have htri : |(y : ℝ)| ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := by
          calc |(y : ℝ)| = |(x : ℝ) - ((x - y : ℤ) : ℝ)| := by congr 1; push_cast; ring
            _ ≤ |(x : ℝ)| + |((x - y : ℤ) : ℝ)| := abs_sub _ _
        have hZ2 : Z' u y om ^ 2 ≤ Cω ^ 2 * Real.exp (2 * β' * |(y : ℝ)|) := by
          rw [← sq_abs (Z' u y om)]
          refine (pow_le_pow_left₀ (abs_nonneg _) (hbd_ω u huTN y).1 2).trans_eq ?_
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        calc K_x x u y * Z' u y om ^ 2
            ≤ K_x x u y * (Cω ^ 2 * Real.exp (2 * β' * |(y : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hZ2 (hK_nn y)
          _ ≤ K_x x u y * (Cω ^ 2 * (Real.exp (2 * β' * |(x : ℝ)|) *
                Real.exp (2 * β' * |((x - y : ℤ) : ℝ)|))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
                (hK_nn y)
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [hβ'])
          _ = _ := by dsimp only [K_x]; ring
      have hsum1 : Summable fun y : ℤ ↦ K_x x u y * |Z' u y om| := by
        refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hK_nn y) (abs_nonneg _))
          (fun y ↦ ?_) (hK_sum.add hsum2)
        have h1 : |Z' u y om| ≤ 1 + Z' u y om ^ 2 := by
          nlinarith [sq_nonneg (|Z' u y om| - 1), sq_abs (Z' u y om)]
        calc K_x x u y * |Z' u y om|
            ≤ K_x x u y * (1 + Z' u y om ^ 2) := mul_le_mul_of_nonneg_left h1 (hK_nn y)
          _ = K_x x u y + K_x x u y * Z' u y om ^ 2 := by ring
      have hsq_u : g u ^ 2 ≤ ∑' y : ℤ, K_x x u y * Z' u y om ^ 2 :=
        tsum_mul_abs_sq_le_tsum_mul_sq hK_nn hK_sum hK_tsum hsum1 hsum2
      have hclamp_eq : (clamp u).1 = u := by
        simp [clamp, max_eq_right hu.1.le, min_eq_right hu.2.le]
      have hcoef_nn : 0 ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) (inv_nonneg.mpr (sq_nonneg _))
      calc ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * g u ^ 2)
          ≤ ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) *
              ∑' y : ℤ, K_x x u y * Z' u y om ^ 2) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq_u hcoef_nn)
        _ = ∑' y : ℤ, ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) *
              (K_x x u y * Z' u y om ^ 2)) := by
            rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
              (fun y ↦ mul_nonneg hcoef_nn (mul_nonneg (hK_nn y) (sq_nonneg _)))
              (hsum2.mul_left _)]
        _ = ∑' y : ℤ, F x y (u, om) := by
            refine tsum_congr fun y ↦ ?_
            have hu' : 0 < u ∧ u < τ := hu
            simp [F, hu', hclamp_eq]
    have hcoef_nn : 0 ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) (inv_nonneg.mpr (sq_nonneg _))
    calc ENNReal.ofReal (|Drift_N x om| ^ 2)
        ≤ ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) *
            ∫ u in (0 : ℝ)..τ, g u ^ 2) :=
          ENNReal.ofReal_le_ofReal hDrift_sq
      _ = ENNReal.ofReal (∫ u in (0 : ℝ)..τ,
            (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * g u ^ 2) := by
          rw [intervalIntegral.integral_const_mul]
      _ = ∫⁻ u in Ioo (0 : ℝ) τ,
            ENNReal.ofReal ((C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹) * g u ^ 2) ∂volume := by
          rw [intervalIntegral.integral_of_le hτ_nn, integral_Ioc_eq_integral_Ioo,
            ← ofReal_integral_eq_lintegral_ofReal
              ((hg_sq_int.const_mul _).1.mono_set Ioo_subset_Ioc_self)
              (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦
                mul_nonneg hcoef_nn (sq_nonneg _))]
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) τ, ∑' y : ℤ, F x y (u, om) ∂volume :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hg_sq_pt)
      _ ≤ ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume := setLIntegral_le_lintegral _ _
  let w : ℤ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((N : ℝ)⁻¹ * Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))))
  have hsum1 : ∑' x : ℤ, w x * ∫⁻ om, ENNReal.ofReal (|Drift_N x om| ^ 2) ∂μ ≤
      ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ :=
    tsum_le_tsum fun x ↦ mul_le_mul_of_nonneg_left (lintegral_mono_ae (hDrift_pt x)) zero_le
  have hswap :
      ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ =
      ∫⁻ u, ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ∂volume := by
    have hm_x : ∀ x : ℤ,
        Measurable (fun om ↦ ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume) :=
      fun x ↦ ((Measurable.tsum fun y ↦ hF_m x y).const_mul (w x)).lintegral_prod_left'
    have hm_tot :
        Measurable (fun p : Ω × ℝ ↦ ∑' x : ℤ, w x * ∑' y : ℤ, F x y (p.2, p.1)) :=
      Measurable.tsum fun x ↦
        (Measurable.tsum fun y ↦ (hF_m x y).comp measurable_swap).const_mul (w x)
    calc ∑' x : ℤ, w x * ∫⁻ om, ∫⁻ u, ∑' y : ℤ, F x y (u, om) ∂volume ∂μ
        = ∑' x : ℤ, ∫⁻ om, ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          refine tsum_congr fun x ↦ ?_
          rw [← lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun om ↦ ?_
          rw [← lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ om, ∑' x : ℤ, ∫⁻ u, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          rw [← lintegral_tsum fun x ↦ (hm_x x).aemeasurable]
      _ = ∫⁻ om, ∫⁻ u, ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om) ∂volume ∂μ := by
          refine lintegral_congr fun om ↦ ?_
          have hm_u : ∀ x : ℤ, Measurable (fun u ↦ w x * ∑' y : ℤ, F x y (u, om)) :=
            fun x ↦ measurable_const.mul (Measurable.tsum fun y ↦
              (hF_m x y).comp (measurable_id.prodMk measurable_const))
          rw [← lintegral_tsum fun x ↦ (hm_u x).aemeasurable]
      _ = ∫⁻ u, ∫⁻ om, ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om) ∂μ ∂volume :=
          lintegral_lintegral_swap hm_tot.aemeasurable
      _ = ∫⁻ u, ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ∂volume := by
          refine lintegral_congr fun u ↦ ?_
          have heq_om : (fun om ↦ ∑' x : ℤ, w x * ∑' y : ℤ, F x y (u, om)) =
              fun om ↦ ∑' y : ℤ, ∑' x : ℤ, w x * F x y (u, om) := by
            ext om
            simp_rw [← ENNReal.tsum_mul_left]
            exact tsum_comm
          have hm_yx : ∀ y x : ℤ, Measurable (fun om ↦ w x * F x y (u, om)) := fun y x ↦
            measurable_const.mul ((hF_m x y).comp (measurable_const.prodMk measurable_id))
          rw [heq_om, lintegral_tsum fun y ↦ (Measurable.tsum fun x ↦ hm_yx y x).aemeasurable]
          refine tsum_congr fun y ↦ ?_
          rw [lintegral_tsum fun x ↦ (hm_yx y x).aemeasurable]
          refine tsum_congr fun x ↦ ?_
          exact lintegral_const_mul' (w x) _ ENNReal.ofReal_ne_top
  obtain ⟨β₀, hβ₀_lt, B_N, hB_N_nn, hZ_bd_N'⟩ := hZ_bd_N
  have hgb : 0 ≤ γ + β := add_nonneg hγ hβ
  have hsum_diff : Summable fun y : ℤ ↦ Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
    have hc : 0 < (β - β₀) / (N : ℝ) := div_pos (sub_pos.mpr hβ₀_lt) hN_pos
    simpa [neg_div, mul_div_assoc, neg_mul] using
      (summable_exp_neg_abs_int' hc).congr fun y ↦ by congr 1; ring
  have hQ_summ : ∀ s ∈ Icc (0 : ℝ) T, Summable fun y : ℤ ↦
      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
        ∫ om, Z' ((N : ℝ) ^ 2 * s) y om ^ 2 ∂μ := fun s hs ↦ by
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun _ ↦ sq_nonneg _)) (fun y ↦ ?_)
      (hsum_diff.mul_left (Real.exp ((γ + β) * R) * B_N))
    have hbd := hZ_bd_N' s hs y
    simp_rw [sq_abs] at hbd
    have hphi :=
      exp_phiTrunc_le_exp_R (γ := γ) (β := β) (R := R) (u := |(y : ℝ)| / (N : ℝ)) hgb
    have hexp : Real.exp ((γ + β) * R) * Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
          (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
        Real.exp ((γ + β) * R) * B_N * Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
      rw [show Real.exp ((γ + β) * R) * Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
            (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
          Real.exp ((γ + β) * R) * B_N *
            (Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
              Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) by
          ring,
        ← Real.exp_add,
        show -β * (|(y : ℝ)| / (N : ℝ)) + β₀ * |(y : ℝ)| / (N : ℝ) =
          -(β - β₀) * |(y : ℝ)| / (N : ℝ) by ring]
    exact (mul_le_mul hphi hbd (integral_nonneg fun _ ↦ sq_nonneg _)
      (by positivity)).trans_eq hexp
  have hQ_ub : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ Q s ∧
      Q s ≤ Real.exp ((γ + β) * R) * B_N * (N : ℝ)⁻¹ *
        ∑' y : ℤ, Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := fun s hs ↦ by
    refine ⟨mul_nonneg (inv_nonneg.mpr hN_pos.le) (tsum_nonneg fun _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)), ?_⟩
    have hts := (hQ_summ s hs).tsum_le_tsum (fun y ↦ by
      have hbd := hZ_bd_N' s hs y
      simp_rw [sq_abs] at hbd
      have hphi := exp_phiTrunc_le_exp_R (γ := γ) (β := β) (R := R)
        (u := |(y : ℝ)| / (N : ℝ)) hgb
      have hexp : Real.exp ((γ + β) * R) * Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
            (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
          Real.exp ((γ + β) * R) * B_N * Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ)) := by
        rw [show Real.exp ((γ + β) * R) * Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
              (B_N * Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) =
            Real.exp ((γ + β) * R) * B_N *
              (Real.exp (-β * (|(y : ℝ)| / (N : ℝ))) *
                Real.exp (β₀ * |(y : ℝ)| / (N : ℝ))) by
            ring,
          ← Real.exp_add,
          show -β * (|(y : ℝ)| / (N : ℝ)) + β₀ * |(y : ℝ)| / (N : ℝ) =
            -(β - β₀) * |(y : ℝ)| / (N : ℝ) by ring]
      exact (mul_le_mul hphi hbd (integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity)).trans_eq hexp) (hsum_diff.mul_left _)
    rw [tsum_mul_left] at hts
    exact (mul_le_mul_of_nonneg_left hts (inv_nonneg.mpr hN_pos.le)).trans_eq (by ring)
  have h_u_bd : ∀ u : ℝ,
      ∑' y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ≤
        if u ∈ Ioo (0 : ℝ) τ then
          ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
            ENNReal.ofReal (A_drift * Q (u / (N : ℝ) ^ 2) * (√(r - u / (N : ℝ) ^ 2))⁻¹)
        else 0 := fun u ↦ by
    by_cases hu : u ∈ Ioo (0 : ℝ) τ
    · simp only [hu, ↓reduceIte]
      have hclamp_eq : (clamp u).1 = u := by
        simp [clamp, max_eq_right hu.1.le, min_eq_right hu.2.le]
      have hu_s : u / (N : ℝ) ^ 2 ∈ Icc (0 : ℝ) T :=
        ⟨div_nonneg hu.1.le (sq_nonneg _), (div_le_iff₀ (sq_pos_of_pos hN_pos)).mpr
          (hu.2.le.trans (hτ_TN.trans_eq (mul_comm _ _)))⟩
      have hr'_pos : 0 < r - u / (N : ℝ) ^ 2 := by
        rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hN_pos)]
        exact hu.2.trans_eq (mul_comm _ _)
      have hr'_le : r - u / (N : ℝ) ^ 2 ≤ T :=
        (sub_le_self r (div_nonneg hu.1.le (sq_nonneg _))).trans hr.2
      have h_om : ∀ x y : ℤ, ∫⁻ om, F x y (u, om) ∂μ =
          ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ * K_x x u y) *
            ENNReal.ofReal (∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) :=
        fun x y ↦ by
          have hint_Z :
              Integrable (fun om ↦ Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2) μ := by
            have hz := hZ_int (u / (N : ℝ) ^ 2) hu_s y
            simpa [sq_abs] using hz
          have hcoef_nn : 0 ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ :=
            mul_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) (inv_nonneg.mpr (sq_nonneg _))
          have heq_om : (fun om ↦ F x y (u, om)) = fun om ↦
              ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ * K_x x u y) *
                ENNReal.ofReal (Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2) := by
            ext om
            have hu_eq : (N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2) = u :=
              mul_div_cancel₀ _ (pow_ne_zero 2 hN_ne)
            simp only [F, hu, ↓reduceIte, hclamp_eq, hu_eq]
            rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hcoef_nn
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))]
          rw [heq_om, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← ofReal_integral_eq_lintegral_ofReal hint_Z (.of_forall fun _ ↦ sq_nonneg _)]
      have hK_tsum : ∀ y : ℤ,
          ∑' x : ℤ, Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y ≤
          2 * Real.exp (α * L ^ 2 * Real.cosh L * T / 2) *
            Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) := fun y ↦ by
        have hker := tsum_discreteHeatKernel_mul_exp_phiTrunc_le (R := R) hα hr'_pos.le
          hγ hβ hN y
        have heq_τ : (N : ℝ) ^ 2 * (r - u / (N : ℝ) ^ 2) = τ - u := by
          dsimp only [τ]; field_simp [hN_ne]
        simp_rw [K_x, heq_τ] at hker ⊢
        refine hker.trans ?_
        have hcb : 0 ≤ Real.cosh L := (Real.cosh_pos L).le
        gcongr
      have hK_summ : ∀ y : ℤ, Summable fun x : ℤ ↦
          Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y := fun y ↦ by
        have hker_sum : Summable fun x : ℤ ↦
            DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) :=
          ((Equiv.subRight y).summable_iff).mpr
            (DiscreteHeat.summable_discreteHeatKernel α (τ - u))
        refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
          (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)) (fun x ↦ ?_)
          (hker_sum.mul_left (Real.exp ((γ + β) * R)))
        have hphi : phiTrunc γ β R (|(x : ℝ)| / (N : ℝ)) ≤ (γ + β) * R := by
          have h1 :=
            phiTrunc_le_neg (γ := γ) (β := β) (R := R) (u := |(x : ℝ)| / (N : ℝ)) hgb
          have h2 : 0 ≤ β * (|(x : ℝ)| / (N : ℝ)) := by positivity
          linarith
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hphi)
          (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
      have h1_le_sqrt : 1 ≤ √T * (√(r - u / (N : ℝ) ^ 2))⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hr'_pos)]
        exact Real.sqrt_le_sqrt hr'_le
      have hx_le : ∀ y : ℤ, ∑' x : ℤ, w x * ∫⁻ om, F x y (u, om) ∂μ ≤
          ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
            ENNReal.ofReal (A_drift * (√(r - u / (N : ℝ) ^ 2))⁻¹) *
            ENNReal.ofReal ((N : ℝ)⁻¹ *
              Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) := fun y ↦ by
        simp_rw [h_om]
        have hcoef_nn : 0 ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ :=
          mul_nonneg (mul_nonneg (sq_nonneg _) hr.1.le) (inv_nonneg.mpr (sq_nonneg _))
        have hrew : ∀ x : ℤ, w x * (ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
              K_x x u y) *
              ENNReal.ofReal (∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ)) =
            ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
              (Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y)) *
              ENNReal.ofReal ((N : ℝ)⁻¹ *
                ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) := fun x ↦ by
          dsimp only [w]
          rw [← ENNReal.ofReal_mul (mul_nonneg hcoef_nn
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)),
            ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hN_pos.le) (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul (mul_nonneg hcoef_nn
              (mul_nonneg (Real.exp_pos _).le (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)))]
          congr 1; ring
        simp_rw [hrew, ENNReal.tsum_mul_right]
        have hts_x : ∑' x : ℤ, ENNReal.ofReal (C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
              (Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y)) ≤
            ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ *
              (A_drift * (√(r - u / (N : ℝ) ^ 2))⁻¹) *
              Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ)))) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun x ↦ mul_nonneg hcoef_nn (mul_nonneg (Real.exp_pos _).le
              (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)))
            ((hK_summ y).mul_left _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [tsum_mul_left]
          calc C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
                ∑' x : ℤ, Real.exp (phiTrunc γ β R (|(x : ℝ)| / (N : ℝ))) * K_x x u y
              ≤ C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
                  (2 * Real.exp (α * L ^ 2 * Real.cosh L * T / 2) *
                    Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ)))) :=
                mul_le_mul_of_nonneg_left (hK_tsum y) hcoef_nn
            _ ≤ C_D ^ 2 * T * ((N : ℝ) ^ 2)⁻¹ *
                  (2 * Real.exp (α * L ^ 2 * Real.cosh L * T / 2) *
                    Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ)))) *
                  (√T * (√(r - u / (N : ℝ) ^ 2))⁻¹) := by
                have h1 := mul_le_mul_of_nonneg_left h1_le_sqrt
                  (by positivity : 0 ≤ C_D ^ 2 * T * ((N : ℝ) ^ 2)⁻¹ *
                    (2 * Real.exp (α * L ^ 2 * Real.cosh L * T / 2) *
                      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ)))))
                rw [mul_one] at h1
                have hrT : r ≤ T := hr.2
                exact (by gcongr : C_D ^ 2 * r * ((N : ℝ) ^ 2)⁻¹ *
                    (2 * Real.exp (α * L ^ 2 * Real.cosh L * T / 2) *
                      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ)))) ≤
                  C_D ^ 2 * T * ((N : ℝ) ^ 2)⁻¹ *
                    (2 * Real.exp (α * L ^ 2 * Real.cosh L * T / 2) *
                      Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))))).trans h1
            _ = ((N : ℝ) ^ 2)⁻¹ * (A_drift * (√(r - u / (N : ℝ) ^ 2))⁻¹) *
                  Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) := by
                dsimp only [A_drift]; ring
        refine (mul_le_mul_of_nonneg_right hts_x zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      refine (tsum_le_tsum hx_le).trans_eq ?_
      rw [ENNReal.tsum_mul_left]
      have hts_y : ∑' y : ℤ, ENNReal.ofReal ((N : ℝ)⁻¹ *
            Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
            ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) =
          ENNReal.ofReal (Q (u / (N : ℝ) ^ 2)) := by
        have heq_y : ∀ y : ℤ, (N : ℝ)⁻¹ *
              Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ =
            (N : ℝ)⁻¹ * (Real.exp (phiTrunc γ β R (|(y : ℝ)| / (N : ℝ))) *
              ∫ om, Z' ((N : ℝ) ^ 2 * (u / (N : ℝ) ^ 2)) y om ^ 2 ∂μ) :=
          fun y ↦ mul_assoc _ _ _
        simp_rw [heq_y]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun y ↦ by positivity)
          ((hQ_summ (u / (N : ℝ) ^ 2) hu_s).mul_left _), tsum_mul_left]
      rw [hts_y, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; ring
    · simp only [hu, ↓reduceIte]
      have hnot : ¬(0 < u ∧ u < τ) := hu
      have hzero : ∀ (y x : ℤ), ∫⁻ om, F x y (u, om) ∂μ = 0 :=
        fun y x ↦ by simp [F, hnot]
      simp [hzero]
  refine hsum1.trans (hswap.le.trans ((lintegral_mono h_u_bd).trans ?_))
  have hQ_aesm_Ioo : AEStronglyMeasurable (fun s ↦ Q s * (√(r - s))⁻¹)
      (volume.restrict (Ioo 0 r)) := by
    have hsub : Ioo (0 : ℝ) r ⊆ Ioc 0 T := fun s hs ↦ ⟨hs.1, hs.2.le.trans hr.2⟩
    have h1 : AEStronglyMeasurable (fun s : ℝ ↦ √s * Q s) (volume.restrict (Ioo 0 r)) :=
      hQ_aesm.mono_set hsub
    have h2 : AEStronglyMeasurable (fun s : ℝ ↦ (√s)⁻¹ * (√s * Q s))
        (volume.restrict (Ioo 0 r)) :=
      (Real.continuous_sqrt.measurable.inv.aestronglyMeasurable).mul h1
    have h3 : AEStronglyMeasurable Q (volume.restrict (Ioo 0 r)) := by
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hsq : √s ≠ 0 := (Real.sqrt_pos.mpr hs.1).ne'
      field_simp [hsq]
    exact h3.mul ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).measurable.inv
      |>.aestronglyMeasurable)
  let M_Q_bound : ℝ := Real.exp ((γ + β) * R) * B_N * (N : ℝ)⁻¹ *
    ∑' y : ℤ, Real.exp (-(β - β₀) * |(y : ℝ)| / (N : ℝ))
  have hQ_int : IntegrableOn (fun s ↦ Q s * (√(r - s))⁻¹) (Ioo 0 r) volume := by
    refine ((integrableOn_inv_sqrt_sub hr.1.le).const_mul M_Q_bound).mono' hQ_aesm_Ioo ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans hr.2⟩
    have hQ_bd := hQ_ub s hsIcc
    rw [Real.norm_of_nonneg (mul_nonneg hQ_bd.1 (inv_nonneg.mpr (Real.sqrt_nonneg _)))]
    exact mul_le_mul_of_nonneg_right hQ_bd.2 (inv_nonneg.mpr (Real.sqrt_nonneg _))
  let φ : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) r).indicator fun s ↦
    ENNReal.ofReal (A_drift * (Q s * (√(r - s))⁻¹))
  have hφ_aem : AEMeasurable φ volume := by
    refine (aemeasurable_indicator_iff measurableSet_Ioo).mpr ?_
    exact (hQ_aesm_Ioo.const_mul A_drift).aemeasurable.ennreal_ofReal
  have heq_φ : (fun u : ℝ ↦ if u ∈ Ioo (0 : ℝ) τ then
        ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
          ENNReal.ofReal (A_drift * Q (u / (N : ℝ) ^ 2) * (√(r - u / (N : ℝ) ^ 2))⁻¹)
      else 0) = fun u ↦ ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * φ (u / (N : ℝ) ^ 2) := by
    ext u
    have hmem : u ∈ Ioo (0 : ℝ) τ ↔ u / (N : ℝ) ^ 2 ∈ Ioo (0 : ℝ) r := by
      simp only [mem_Ioo, τ, div_pos_iff_of_pos_right (sq_pos_of_pos hN_pos),
        div_lt_iff₀ (sq_pos_of_pos hN_pos), mul_comm r ((N : ℝ) ^ 2)]
    by_cases hu : u ∈ Ioo (0 : ℝ) τ
    · simp only [hu, ↓reduceIte, φ, Set.indicator_of_mem (hmem.mp hu), mul_assoc]
    · simp only [hu, ↓reduceIte, φ, Set.indicator_of_notMem (hmem.not.mp hu), mul_zero]
  rw [heq_φ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hc_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  have hsmul : volume = ENNReal.ofReal ((N : ℝ) ^ 2) •
      Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume := by
    simpa [abs_of_pos hc_pos] using (Real.smul_map_volume_mul_left hc_pos.ne').symm
  have hac_div : Measure.map (fun u : ℝ ↦ ((N : ℝ) ^ 2)⁻¹ * u) volume ≪ volume := by
    rw [Real.map_volume_mul_left (inv_ne_zero hc_pos.ne')]
    exact Measure.smul_absolutelyContinuous
  have hm_div : AEMeasurable (fun u ↦ φ (u / (N : ℝ) ^ 2)) volume := by
    have hqmp : MeasureTheory.QuasiMeasurePreserving
        (fun u : ℝ ↦ ((N : ℝ) ^ 2)⁻¹ * u) volume volume :=
      ⟨(measurable_const.mul measurable_id).aemeasurable, hac_div⟩
    convert hφ_aem.comp_quasiMeasurePreserving hqmp using 1
    ext u; simp [div_eq_inv_mul]
  have hmap_aem : AEMeasurable (fun u ↦ φ (u / (N : ℝ) ^ 2))
      (Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume) := by
    have hac_mul : Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume ≪ volume := by
      rw [Real.map_volume_mul_left hc_pos.ne']
      exact Measure.smul_absolutelyContinuous
    exact hm_div.mono_ac hac_mul
  refine le_of_eq ?_
  calc ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂volume
      = ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ *
          ∫⁻ u, φ (u / (N : ℝ) ^ 2) ∂(ENNReal.ofReal ((N : ℝ) ^ 2) •
            Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume) := by rw [← hsmul]
    _ = ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * (ENNReal.ofReal ((N : ℝ) ^ 2) *
          ∫⁻ u, φ (u / (N : ℝ) ^ 2)
            ∂(Measure.map (fun s : ℝ ↦ (N : ℝ) ^ 2 * s) volume)) := by
        rw [lintegral_smul_measure]; simp only [smul_eq_mul]
    _ = (ENNReal.ofReal ((N : ℝ) ^ 2)⁻¹ * ENNReal.ofReal ((N : ℝ) ^ 2)) *
          ∫⁻ s, φ (((N : ℝ) ^ 2 * s) / (N : ℝ) ^ 2) ∂volume := by
        rw [mul_assoc, lintegral_map' hmap_aem (measurable_const.mul measurable_id).aemeasurable]
    _ = ∫⁻ s, φ s ∂volume := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
          ENNReal.ofReal_one, one_mul]
        refine lintegral_congr fun s ↦ ?_
        rw [mul_div_cancel_left₀ _ hc_pos.ne']
    _ = ∫⁻ s in Ioo (0 : ℝ) r,
          ENNReal.ofReal (A_drift * (Q s * (√(r - s))⁻¹)) ∂volume :=
        lintegral_indicator measurableSet_Ioo _
    _ = ENNReal.ofReal (A_drift * ∫ s in Ioo (0 : ℝ) r, Q s * (√(r - s))⁻¹) := by
        have hA_nn : 0 ≤ A_drift := by dsimp only [A_drift]; positivity
        rw [← ofReal_integral_eq_lintegral_ofReal (hQ_int.const_mul A_drift) ?_,
          integral_const_mul]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact mul_nonneg hA_nn (mul_nonneg (hQ_ub s ⟨hs.1.le, hs.2.le.trans hr.2⟩).1
          (inv_nonneg.mpr (Real.sqrt_nonneg _)))

end NarrowWedgeTiltedL2

end ProbabilityTheory.MicroscopicLimit
