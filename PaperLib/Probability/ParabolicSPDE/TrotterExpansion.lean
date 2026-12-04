module

public import PaperLib.Probability.ParabolicSPDE.TrotterDual

/-!
# One-Step Exponential Expansions for the Single-Mode Rademacher Trotter Dual

This module proves the two complementary one-step exponential Taylor bounds for `dualStep`:
* `dualStep_exp_expansion_tail`: an `O(δ)` bound controlled by `δ (1 + C_g Y) ⟨v^2, ν⟩` used on
  the large-mass tail event `{Y > K}`;
* `dualStep_exp_expansion_precise`: an `O(δ^(3/2) + δ^2)` bound requiring only fourth spatial
  moments `⟨v^4, ν⟩`, used on the bounded-mass event `{Y ≤ K}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section OneStepExpansion

variable {d : ℕ}

/-- Linear-in-`δ` one-step dual expansion bound (used on the tail event `{Y > K}`):
`|finAvg (exp (-⟨dualStep ξ w, ν⟩)) - exp (-⟨v, ν⟩) - (δ/2) exp (-⟨v, ν⟩) q_N(v, ν)|
≤ δ (1 + C_g Y) ⟨v^2, ν⟩`. -/
theorem dualStep_exp_expansion_tail {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hh_cont : ∀ i, Continuous (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_bdd : ∃ M, ∀ x, |w x| ≤ M)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    |finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-measurePairing (heatSemigroupApply δ w) ν) -
      ((δ : ℝ) / 2) * Real.exp (-measurePairing (heatSemigroupApply δ w) ν) *
        (measurePairing (fun x ↦ (heatSemigroupApply δ w x) ^ 2) ν +
          ∑ i : Fin (N + 1),
            (measurePairing (fun x ↦ h i x * heatSemigroupApply δ w x) ν) ^ 2)| ≤
      (δ : ℝ) * (1 + C_g * ν.real Set.univ) *
        measurePairing (fun x ↦ (heatSemigroupApply δ w x) ^ 2) ν := by
  set v := heatSemigroupApply δ w
  set Y := ν.real Set.univ
  set qN := measurePairing (fun x ↦ (v x) ^ 2) ν +
    ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) ν) ^ 2
  obtain ⟨M, hM⟩ := hw_bdd
  have hM_nn : 0 ≤ M := (abs_nonneg (w 0)).trans (hM 0)
  have hCg_nn : 0 ≤ C_g := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i 0)).trans (hsum_sq 0)
  have hY_nn : 0 ≤ Y := by
    rw [show Y = ν.real Set.univ from rfl, Measure.real_def]; exact ENNReal.toReal_nonneg
  have hv_nn : ∀ x, 0 ≤ v x := heatSemigroupApply_nonneg hw_nn δ
  have hv_bdd : ∀ x, |v x| ≤ M := fun x ↦ abs_heatSemigroupApply_le hM δ x
  have hv_cont : Continuous v := by
    by_cases hδ : 0 < δ
    · exact (contDiff_heatSemigroupApply hδ hw_cont.measurable ⟨M, hM⟩).continuous
    · have hδ0 : δ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hδ)
      subst hδ0; simpa only [v, show heatSemigroupApply 0 w = w from by ext x; simp] using hw_cont
  set w₁ := fun x ↦ branchMap δ (v x)
  have hw₁_meas : Measurable w₁ :=
    (hv_cont.div (continuous_const.add (continuous_const.mul hv_cont))
      (fun x ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply]
        linarith [one_le_branchDenom δ (hv_nn x)])).measurable
  have hw₁_nn : ∀ x, 0 ≤ w₁ x := fun x ↦ (branchMap_nonneg_and_le δ (hv_nn x)).1
  have hw₁_le : ∀ x, w₁ x ≤ v x := fun x ↦ (branchMap_nonneg_and_le δ (hv_nn x)).2
  have hw₁_bdd : ∀ x, |w₁ x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hw₁_nn x)]; exact (hw₁_le x).trans ((le_abs_self _).trans (hv_bdd x))
  have hh_bdd : ∀ i x, |h i x| ≤ Real.sqrt C_g := fun i x ↦ by
    have hsq : |h i x| ^ 2 ≤ (Real.sqrt C_g) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hCg_nn]
      exact (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ (h j x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hsum_sq x)
    nlinarith [abs_nonneg (h i x), Real.sqrt_nonneg C_g]
  set A := measurePairing v ν
  set A₁ := measurePairing w₁ ν
  have hA_nn : 0 ≤ A := measurePairing_nonneg hv_nn
  have hA₁_nn : 0 ≤ A₁ := measurePairing_nonneg hw₁_nn
  have hV2_nn : 0 ≤ measurePairing (fun x ↦ (v x) ^ 2) ν :=
    measurePairing_nonneg fun _ ↦ sq_nonneg _
  have hsplit_pair : ∀ ξ : ModeStep N,
      measurePairing (dualStep N h δ ξ w) ν - A₁ =
        Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * rademacherSign ξ.2 *
          measurePairing (fun x ↦ h ξ.1 x * w₁ x) ν := fun ξ ↦ by
    have h1 : dualStep N h δ ξ w = fun x ↦ w₁ x +
        (Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * rademacherSign ξ.2) * (h ξ.1 x * w₁ x) := by
      ext x; rw [dualStep_def, modeFactor_def]; ring
    rw [h1, measurePairing_add hw₁_meas ⟨M, hw₁_bdd⟩
      (f₂ := fun x ↦ (Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * rademacherSign ξ.2) *
        (h ξ.1 x * w₁ x))
      (((hh_cont ξ.1).measurable.mul hw₁_meas).const_mul _)
      ⟨Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * (Real.sqrt C_g * M), fun x ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_rademacherSign,
          mul_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hh_bdd ξ.1 x) (hw₁_bdd x) (abs_nonneg _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)⟩,
      measurePairing_const_mul, add_sub_cancel_left]
  set Δm : ModeStep N → ℝ := fun ξ ↦ measurePairing (dualStep N h δ ξ w) ν - A₁
  have hΔm_avg : finAvg Δm = 0 := by
    rw [finAvg_prod]
    have hi : ∀ i : Fin (N + 1), finAvg (fun s : Bool ↦ Δm (i, s)) = 0 := fun i ↦ by
      rw [finAvg_bool]; simp only [Δm, hsplit_pair, rademacherSign_true, rademacherSign_false]; ring
    simp_rw [hi, finAvg_zero]
  have hΔm_sq : finAvg (fun ξ ↦ (Δm ξ) ^ 2) =
      (δ : ℝ) * ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 := by
    rw [finAvg_prod]
    have hKpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hKδ : 0 ≤ ((N + 1 : ℕ) : ℝ) * (δ : ℝ) := by positivity
    have hi : ∀ i : Fin (N + 1), finAvg (fun s : Bool ↦ (Δm (i, s)) ^ 2) =
        ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 := fun i ↦ by
      rw [finAvg_bool]; simp only [Δm, hsplit_pair, rademacherSign_true, rademacherSign_false]
      have hsq := Real.sq_sqrt hKδ
      have hcalc : (Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * 1 *
            measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 =
          ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 := by
        rw [mul_one, mul_pow, hsq]
      have hcalc2 : (Real.sqrt (((N + 1 : ℕ) : ℝ) * (δ : ℝ)) * -1 *
            measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 =
          ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 := by
        rw [mul_neg_one, neg_mul, neg_sq, mul_pow, hsq]
      rw [hcalc, hcalc2]; ring
    simp_rw [hi, finAvg_def, Fintype.card_fin, ← Finset.mul_sum]
    field_simp [hKpos.ne']
  have hsum_pair_le : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ v x) →
      ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * f x) ν) ^ 2 ≤
        C_g * Y * measurePairing (fun x ↦ (v x) ^ 2) ν := fun f hf_m hf_nn hf_le ↦ by
    have hf_bdd : ∀ x, |f x| ≤ M := fun x ↦ by
      rw [abs_of_nonneg (hf_nn x)]; exact (hf_le x).trans ((le_abs_self _).trans (hv_bdd x))
    have hcs : ∀ i : Fin (N + 1),
        (measurePairing (fun x ↦ h i x * f x) ν) ^ 2 ≤
          measurePairing (fun x ↦ (h i x) ^ 2) ν *
            measurePairing (fun x ↦ (v x) ^ 2) ν := fun i ↦ by
      refine (sq_measurePairing_mul_le (hh_cont i).measurable
        ⟨_, hh_bdd i⟩ hf_m ⟨M, hf_bdd⟩).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (measurePairing_nonneg fun _ ↦ sq_nonneg _)
      exact measurePairing_mono (hf_m.pow_const 2)
        ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bdd x) 2⟩
        (hv_cont.measurable.pow_const 2)
        ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd x) 2⟩
        (fun x ↦ pow_le_pow_left₀ (hf_nn x) (hf_le x) 2)
    refine (Finset.sum_le_sum fun i _ ↦ hcs i).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hV2_nn
    have hsum_int : ∑ i : Fin (N + 1), measurePairing (fun x ↦ (h i x) ^ 2) ν =
        measurePairing (fun x ↦ ∑ i : Fin (N + 1), (h i x) ^ 2) ν := by
      simp only [measurePairing_apply]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        (integrable_const ((Real.sqrt C_g) ^ 2)).mono'
          ((hh_cont i).measurable.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i x) 2)]
    rw [hsum_int]
    exact (measurePairing_mono
      (Finset.measurable_sum _ fun i _ ↦ (hh_cont i).measurable.pow_const 2)
      ⟨C_g, fun x ↦ by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_sq x⟩
      measurable_const ⟨C_g, fun _ ↦ by rw [abs_of_nonneg hCg_nn]⟩ hsum_sq).trans_eq
      (by rw [measurePairing_apply, integral_const, smul_eq_mul, mul_comm])
  have hmult : |finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-A₁)| ≤ ((δ : ℝ) / 2) * C_g * Y * measurePairing (fun x ↦ (v x) ^ 2) ν := by
    have heq : finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
        Real.exp (-A₁) = finAvg (fun ξ ↦
          Real.exp (-measurePairing (dualStep N h δ ξ w) ν) - Real.exp (-A₁) +
            Real.exp (-A₁) * Δm ξ) := by
      rw [finAvg_add, finAvg_sub, finAvg_const, finAvg_const_mul, hΔm_avg, mul_zero, add_zero]
    rw [heq]
    refine (abs_finAvg_le _).trans ?_
    have hpt : ∀ ξ : ModeStep N,
        |Real.exp (-measurePairing (dualStep N h δ ξ w) ν) - Real.exp (-A₁) +
          Real.exp (-A₁) * Δm ξ| ≤ (1 / 2 : ℝ) * (Δm ξ) ^ 2 := fun ξ ↦
      abs_exp_neg_sub_linear_le hA₁_nn (measurePairing_nonneg fun x ↦
        mul_nonneg (hw₁_nn x) (by linarith [(modeFactor_bounds hsum_sq hsmall ξ x).1]))
    refine (finAvg_mono hpt).trans ?_
    rw [finAvg_const_mul, hΔm_sq]
    have hle := hsum_pair_le w₁ hw₁_meas hw₁_nn hw₁_le
    nlinarith [δ.coe_nonneg]
  have hbr_bd : |Real.exp (-A₁) - Real.exp (-A) -
      ((δ : ℝ) / 2) * Real.exp (-A) * measurePairing (fun x ↦ (v x) ^ 2) ν| ≤
      (δ : ℝ) * measurePairing (fun x ↦ (v x) ^ 2) ν := by
    have hdiff : A - A₁ ≤ ((δ : ℝ) / 2) * measurePairing (fun x ↦ (v x) ^ 2) ν := by
      rw [← measurePairing_sub hv_cont.measurable ⟨M, hv_bdd⟩ hw₁_meas ⟨M, hw₁_bdd⟩,
        ← measurePairing_const_mul]
      exact measurePairing_mono (hv_cont.measurable.sub hw₁_meas)
        ⟨2 * M, fun x ↦ by linarith [abs_sub (v x) (w₁ x), hv_bdd x, hw₁_bdd x]⟩
        ((hv_cont.measurable.pow_const 2).const_mul _)
        ⟨((δ : ℝ) / 2) * M ^ 2, fun x ↦ by
          rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv_bdd x) 2)
            (by positivity)⟩
        (fun x ↦ (branchMap_sub_bounds δ (hv_nn x)).2.1)
    have hA1_le_A : A₁ ≤ A :=
      measurePairing_mono hw₁_meas ⟨M, hw₁_bdd⟩ hv_cont.measurable ⟨M, hv_bdd⟩ hw₁_le
    have h1 : |Real.exp (-A₁) - Real.exp (-A)| ≤
        ((δ : ℝ) / 2) * measurePairing (fun x ↦ (v x) ^ 2) ν := by
      refine (abs_exp_neg_sub_le hA₁_nn hA_nn).trans ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hA1_le_A), neg_sub]; exact hdiff
    have h2 : |((δ : ℝ) / 2) * Real.exp (-A) * measurePairing (fun x ↦ (v x) ^ 2) ν| ≤
        ((δ : ℝ) / 2) * measurePairing (fun x ↦ (v x) ^ 2) ν := by
      rw [abs_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA_nn)
      nlinarith [δ.coe_nonneg, hV2_nn]
    linarith [abs_sub (Real.exp (-A₁) - Real.exp (-A))
      (((δ : ℝ) / 2) * Real.exp (-A) * measurePairing (fun x ↦ (v x) ^ 2) ν)]
  have hcov_bd : |((δ : ℝ) / 2) * Real.exp (-A) *
      ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) ν) ^ 2| ≤
      ((δ : ℝ) / 2) * C_g * Y * measurePairing (fun x ↦ (v x) ^ 2) ν := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
    have hexp1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA_nn)
    have hle := hsum_pair_le v hv_cont.measurable hv_nn (fun _ ↦ le_rfl)
    have h1 := mul_le_mul_of_nonneg_left hle (show 0 ≤ ((δ : ℝ) / 2) * Real.exp (-A) by positivity)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ (δ : ℝ) / 2 by positivity))
      (show 0 ≤ C_g * Y * measurePairing (fun x ↦ (v x) ^ 2) ν by positivity)
    linarith
  have hdecomp : finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-A) - ((δ : ℝ) / 2) * Real.exp (-A) * qN =
      (finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
        Real.exp (-A₁)) +
      (Real.exp (-A₁) - Real.exp (-A) -
        ((δ : ℝ) / 2) * Real.exp (-A) * measurePairing (fun x ↦ (v x) ^ 2) ν) -
      ((δ : ℝ) / 2) * Real.exp (-A) *
        ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) ν) ^ 2 := by
    dsimp only [qN]; ring
  rw [hdecomp]
  have htri1 := abs_sub
    ((finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-A₁)) +
    (Real.exp (-A₁) - Real.exp (-A) -
      ((δ : ℝ) / 2) * Real.exp (-A) * measurePairing (fun x ↦ (v x) ^ 2) ν))
    (((δ : ℝ) / 2) * Real.exp (-A) *
      ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) ν) ^ 2)
  have htri2 := abs_add_le
    (finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-A₁))
    (Real.exp (-A₁) - Real.exp (-A) -
      ((δ : ℝ) / 2) * Real.exp (-A) * measurePairing (fun x ↦ (v x) ^ 2) ν)
  linarith

/-- Precise `O(δ^(3/2) + δ^2)` one-step dual expansion bound (used on the bounded-mass event
`{Y ≤ K}`), requiring only fourth moments `⟨v^4, ν⟩`. -/
theorem dualStep_exp_expansion_precise {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hh_cont : ∀ i, Continuous (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_bdd : ∃ M, ∀ x, |w x| ≤ M)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] :
    |finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-measurePairing (heatSemigroupApply δ w) ν) -
      ((δ : ℝ) / 2) * Real.exp (-measurePairing (heatSemigroupApply δ w) ν) *
        (measurePairing (fun x ↦ (heatSemigroupApply δ w x) ^ 2) ν +
          ∑ i : Fin (N + 1),
            (measurePairing (fun x ↦ h i x * heatSemigroupApply δ w x) ν) ^ 2)| ≤
      ((1 / 6 : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ) * C_g * Real.sqrt C_g *
          (δ : ℝ) * Real.sqrt (δ : ℝ) * (ν.real Set.univ) ^ 2 +
        ((δ : ℝ) ^ 2 / 4) *
          (1 + ν.real Set.univ / 2 + 2 * C_g * ν.real Set.univ +
            C_g * (ν.real Set.univ) ^ 2)) *
        (ν.real Set.univ + measurePairing (fun x ↦ (heatSemigroupApply δ w x) ^ 4) ν) := by
  set v := heatSemigroupApply δ w
  set Y := ν.real Set.univ
  set K : ℝ := ((N + 1 : ℕ) : ℝ)
  set qN := measurePairing (fun x ↦ (v x) ^ 2) ν +
    ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) ν) ^ 2
  obtain ⟨M, hM⟩ := hw_bdd
  have hM_nn : 0 ≤ M := (abs_nonneg (w 0)).trans (hM 0)
  have hCg_nn : 0 ≤ C_g := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i 0)).trans (hsum_sq 0)
  have hY_nn : 0 ≤ Y := by
    rw [show Y = ν.real Set.univ from rfl, Measure.real_def]; exact ENNReal.toReal_nonneg
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hKδ : 0 ≤ K * (δ : ℝ) := by positivity
  have hv_nn : ∀ x, 0 ≤ v x := heatSemigroupApply_nonneg hw_nn δ
  have hv_bdd : ∀ x, |v x| ≤ M := fun x ↦ abs_heatSemigroupApply_le hM δ x
  have hv_cont : Continuous v := by
    by_cases hδ : 0 < δ
    · exact (contDiff_heatSemigroupApply hδ hw_cont.measurable ⟨M, hM⟩).continuous
    · have hδ0 : δ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hδ)
      subst hδ0; simpa only [v, show heatSemigroupApply 0 w = w from by ext x; simp] using hw_cont
  set w₁ := fun x ↦ branchMap δ (v x)
  have hw₁_meas : Measurable w₁ :=
    (hv_cont.div (continuous_const.add (continuous_const.mul hv_cont))
      (fun x ↦ by
        dsimp only [Pi.add_apply, Pi.mul_apply]
        linarith [one_le_branchDenom δ (hv_nn x)])).measurable
  have hw₁_nn : ∀ x, 0 ≤ w₁ x := fun x ↦ (branchMap_nonneg_and_le δ (hv_nn x)).1
  have hw₁_le : ∀ x, w₁ x ≤ v x := fun x ↦ (branchMap_nonneg_and_le δ (hv_nn x)).2
  have hw₁_bdd : ∀ x, |w₁ x| ≤ M := fun x ↦ by
    rw [abs_of_nonneg (hw₁_nn x)]; exact (hw₁_le x).trans ((le_abs_self _).trans (hv_bdd x))
  have hh_bdd : ∀ i x, |h i x| ≤ Real.sqrt C_g := fun i x ↦ by
    have hsq : |h i x| ^ 2 ≤ (Real.sqrt C_g) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hCg_nn]
      exact (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ (h j x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hsum_sq x)
    nlinarith [abs_nonneg (h i x), Real.sqrt_nonneg C_g]
  set A := measurePairing v ν
  set A₁ := measurePairing w₁ ν
  set V2 := measurePairing (fun x ↦ (v x) ^ 2) ν
  set V4 := measurePairing (fun x ↦ (v x) ^ 4) ν
  have hA_nn : 0 ≤ A := measurePairing_nonneg hv_nn
  have hA₁_nn : 0 ≤ A₁ := measurePairing_nonneg hw₁_nn
  have hV2_nn : 0 ≤ V2 := measurePairing_nonneg fun _ ↦ sq_nonneg _
  have hV4_nn : 0 ≤ V4 := measurePairing_nonneg fun _ ↦ by positivity
  have hv4_bdd : ∀ x, |(v x) ^ 4| ≤ M ^ 4 := fun x ↦ by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd x) 4
  have hV2_sq : V2 ^ 2 ≤ Y * V4 := by
    have h := sq_measurePairing_le (ν := ν) (hv_cont.measurable.pow_const 2)
      ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd x) 2⟩
    simpa only [show (fun x ↦ ((v x) ^ 2) ^ 2) = fun x ↦ (v x) ^ 4 from by ext x; ring] using h
  have hV2_le : V2 ≤ Y + V4 := by
    have h1 := measurePairing_mono (ν := ν) (hv_cont.measurable.pow_const 2)
      ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd x) 2⟩
      (g := fun x ↦ 1 + (v x) ^ 4)
      (measurable_const.add (hv_cont.measurable.pow_const 4))
      ⟨1 + M ^ 4, fun x ↦ by
        rw [abs_of_nonneg (by positivity)]
        exact add_le_add le_rfl ((le_abs_self _).trans (hv4_bdd x))⟩
      (fun x ↦ by nlinarith [sq_nonneg ((v x) ^ 2 - 1)])
    rwa [measurePairing_add (f₁ := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
      (hv_cont.measurable.pow_const 4) ⟨M ^ 4, hv4_bdd⟩, measurePairing_const_one] at h1
  have hW2_le : measurePairing (fun x ↦ (w₁ x) ^ 2) ν ≤ V2 :=
    measurePairing_mono (hw₁_meas.pow_const 2)
      ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hw₁_bdd x) 2⟩
      (hv_cont.measurable.pow_const 2)
      ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd x) 2⟩
      (fun x ↦ pow_le_pow_left₀ (hw₁_nn x) (hw₁_le x) 2)
  have hsum_hi2 : ∑ i : Fin (N + 1), measurePairing (fun x ↦ (h i x) ^ 2) ν ≤ C_g * Y := by
    have hsum_int : ∑ i : Fin (N + 1), measurePairing (fun x ↦ (h i x) ^ 2) ν =
        measurePairing (fun x ↦ ∑ i : Fin (N + 1), (h i x) ^ 2) ν := by
      simp only [measurePairing_apply]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        (integrable_const ((Real.sqrt C_g) ^ 2)).mono'
          ((hh_cont i).measurable.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i x) 2)]
    rw [hsum_int]
    exact (measurePairing_mono
      (Finset.measurable_sum _ fun i _ ↦ (hh_cont i).measurable.pow_const 2)
      ⟨C_g, fun x ↦ by
        rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_sq x⟩
      measurable_const ⟨C_g, fun _ ↦ by rw [abs_of_nonneg hCg_nn]⟩ hsum_sq).trans_eq
      (by rw [measurePairing_apply, integral_const, smul_eq_mul, mul_comm])
  have hhi2_le : ∀ i : Fin (N + 1), measurePairing (fun x ↦ (h i x) ^ 2) ν ≤ C_g * Y := fun i ↦
    (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ measurePairing (fun x ↦ (h j x) ^ 2) ν)
      (fun _ _ ↦ measurePairing_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans hsum_hi2
  -- Part 1: Branching step error
  have hA_sub_A₁_le : A - A₁ ≤ ((δ : ℝ) / 2) * V2 := by
    rw [← measurePairing_sub hv_cont.measurable ⟨M, hv_bdd⟩ hw₁_meas ⟨M, hw₁_bdd⟩,
      ← measurePairing_const_mul]
    exact measurePairing_mono (hv_cont.measurable.sub hw₁_meas)
      ⟨2 * M, fun x ↦ by linarith [abs_sub (v x) (w₁ x), hv_bdd x, hw₁_bdd x]⟩
      ((hv_cont.measurable.pow_const 2).const_mul _)
      ⟨((δ : ℝ) / 2) * M ^ 2, fun x ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv_bdd x) 2)
          (by positivity)⟩
      (fun x ↦ (branchMap_sub_bounds δ (hv_nn x)).2.1)
  have hA₁_le_A : A₁ ≤ A :=
    measurePairing_mono hw₁_meas ⟨M, hw₁_bdd⟩ hv_cont.measurable ⟨M, hv_bdd⟩ hw₁_le
  have hbr_rem : |((δ : ℝ) / 2) * V2 - (A - A₁)| ≤ ((δ : ℝ) / 2) ^ 2 * (Y + V4) := by
    have hsub_meas : Measurable (fun x ↦ v x - w₁ x) := hv_cont.measurable.sub hw₁_meas
    have hsub_bdd : ∃ C, ∀ x, |v x - w₁ x| ≤ C :=
      ⟨2 * M, fun x ↦ by linarith [abs_sub (v x) (w₁ x), hv_bdd x, hw₁_bdd x]⟩
    have hv2c_meas : Measurable (fun x ↦ ((δ : ℝ) / 2) * (v x) ^ 2) :=
      (hv_cont.measurable.pow_const 2).const_mul _
    have hv2c_bdd : ∃ C, ∀ x, |((δ : ℝ) / 2) * (v x) ^ 2| ≤ C :=
      ⟨((δ : ℝ) / 2) * M ^ 2, fun x ↦ by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv_bdd x) 2)
          (by positivity)⟩
    have h1 : ((δ : ℝ) / 2) * V2 - (A - A₁) =
        measurePairing (fun x ↦ ((δ : ℝ) / 2) * (v x) ^ 2 - (v x - w₁ x)) ν := by
      rw [measurePairing_sub hv2c_meas hv2c_bdd hsub_meas hsub_bdd,
        measurePairing_const_mul,
        measurePairing_sub hv_cont.measurable ⟨M, hv_bdd⟩ hw₁_meas ⟨M, hw₁_bdd⟩]
    rw [h1, abs_of_nonneg (measurePairing_nonneg fun x ↦ (branchMap_sub_bounds δ (hv_nn x)).2.2.1)]
    have h2 := measurePairing_mono (ν := ν)
      (f := fun x ↦ ((δ : ℝ) / 2) * (v x) ^ 2 - (v x - w₁ x)) (hv2c_meas.sub hsub_meas)
      ⟨((δ : ℝ) / 2) ^ 2 * (1 + M ^ 4), fun x ↦ by
        rw [abs_of_nonneg (branchMap_sub_bounds δ (hv_nn x)).2.2.1]
        exact (branchMap_sub_bounds δ (hv_nn x)).2.2.2.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl ((le_abs_self _).trans (hv4_bdd x))) (sq_nonneg _))⟩
      (g := fun x ↦ ((δ : ℝ) / 2) ^ 2 * (1 + (v x) ^ 4))
      ((measurable_const.add (hv_cont.measurable.pow_const 4)).const_mul (((δ : ℝ) / 2) ^ 2))
      ⟨((δ : ℝ) / 2) ^ 2 * (1 + M ^ 4), fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl ((le_abs_self _).trans (hv4_bdd x))) (sq_nonneg _)⟩
      (fun x ↦ (branchMap_sub_bounds δ (hv_nn x)).2.2.2)
    rwa [measurePairing_const_mul,
      measurePairing_add (f₁ := fun _ ↦ (1 : ℝ)) measurable_const ⟨1, fun _ ↦ by norm_num⟩
        (hv_cont.measurable.pow_const 4) ⟨M ^ 4, hv4_bdd⟩,
      measurePairing_const_one] at h2
  have hbr_err : |Real.exp (-A₁) - Real.exp (-A) - ((δ : ℝ) / 2) * Real.exp (-A) * V2| ≤
      ((δ : ℝ) ^ 2 / 4) * (1 + Y / 2) * (Y + V4) := by
    have hlin := abs_exp_neg_sub_linear_le hA_nn hA₁_nn
    have hsq : (A₁ - A) ^ 2 ≤ ((δ : ℝ) / 2) ^ 2 * (Y * V4) := by
      have : (A₁ - A) ^ 2 = (A - A₁) ^ 2 := by ring
      rw [this]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr hA₁_le_A) hA_sub_A₁_le 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hV2_sq (sq_nonneg _))
    have hexp1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA_nn)
    have hdecomp : Real.exp (-A₁) - Real.exp (-A) - ((δ : ℝ) / 2) * Real.exp (-A) * V2 =
        (Real.exp (-A₁) - Real.exp (-A) + Real.exp (-A) * (A₁ - A)) -
          Real.exp (-A) * (((δ : ℝ) / 2) * V2 - (A - A₁)) := by ring
    rw [hdecomp]
    have htri := abs_sub (Real.exp (-A₁) - Real.exp (-A) + Real.exp (-A) * (A₁ - A))
      (Real.exp (-A) * (((δ : ℝ) / 2) * V2 - (A - A₁)))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at htri
    have h2 : Real.exp (-A) * |((δ : ℝ) / 2) * V2 - (A - A₁)| ≤ ((δ : ℝ) / 2) ^ 2 * (Y + V4) :=
      (mul_le_of_le_one_left (abs_nonneg _) hexp1).trans hbr_rem
    have hYV4 : Y * V4 ≤ Y * (Y + V4) := mul_le_mul_of_nonneg_left (by linarith) hY_nn
    nlinarith [sq_nonneg ((δ : ℝ) / 2)]
  -- Part 2: Multiplicative step cubic remainder
  set Δm : ModeStep N → ℝ := fun ξ ↦ measurePairing (dualStep N h δ ξ w) ν - A₁
  have hsplit_pair : ∀ ξ : ModeStep N,
      Δm ξ = Real.sqrt (K * (δ : ℝ)) * rademacherSign ξ.2 *
        measurePairing (fun x ↦ h ξ.1 x * w₁ x) ν := fun ξ ↦ by
    have h1 : dualStep N h δ ξ w = fun x ↦ w₁ x +
        (Real.sqrt (K * (δ : ℝ)) * rademacherSign ξ.2) * (h ξ.1 x * w₁ x) := by
      ext x; rw [dualStep_def, modeFactor_def]; dsimp only [w₁, v, K]; ring
    dsimp only [Δm]
    rw [h1, measurePairing_add hw₁_meas ⟨M, hw₁_bdd⟩
      (f₂ := fun x ↦ (Real.sqrt (K * (δ : ℝ)) * rademacherSign ξ.2) * (h ξ.1 x * w₁ x))
      (((hh_cont ξ.1).measurable.mul hw₁_meas).const_mul _)
      ⟨Real.sqrt (K * (δ : ℝ)) * (Real.sqrt C_g * M), fun x ↦ by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_rademacherSign,
          mul_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hh_bdd ξ.1 x) (hw₁_bdd x) (abs_nonneg _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)⟩,
      measurePairing_const_mul, add_sub_cancel_left]
  have hΔm_avg : finAvg Δm = 0 := by
    rw [finAvg_prod]
    have hi : ∀ i : Fin (N + 1), finAvg (fun s : Bool ↦ Δm (i, s)) = 0 := fun i ↦ by
      rw [finAvg_bool]; simp only [hsplit_pair, rademacherSign_true, rademacherSign_false]; ring
    simp_rw [hi, finAvg_zero]
  have hΔm_sq : finAvg (fun ξ ↦ (Δm ξ) ^ 2) =
      (δ : ℝ) * ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 := by
    rw [finAvg_prod]
    have hi : ∀ i : Fin (N + 1), finAvg (fun s : Bool ↦ (Δm (i, s)) ^ 2) =
        K * (δ : ℝ) * (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 := fun i ↦ by
      rw [finAvg_bool]; simp only [hsplit_pair, rademacherSign_true, rademacherSign_false]
      have hsq := Real.sq_sqrt hKδ
      have h1 : (Real.sqrt (K * (δ : ℝ)) * 1 *
            measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 =
          K * (δ : ℝ) * (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 := by
        rw [mul_one, mul_pow, hsq]
      have h2 : (Real.sqrt (K * (δ : ℝ)) * -1 *
            measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 =
          K * (δ : ℝ) * (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 := by
        rw [mul_neg_one, neg_mul, neg_sq, mul_pow, hsq]
      rw [h1, h2]; ring
    simp_rw [hi, finAvg_def, Fintype.card_fin, ← Finset.mul_sum]
    change K * (δ : ℝ) * (∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2) / K = _
    field_simp [hKpos.ne']
  have hΔm_sq_bd : finAvg (fun ξ ↦ (Δm ξ) ^ 2) ≤ (δ : ℝ) * C_g * Y * (Y + V4) := by
    rw [hΔm_sq]
    have hcs : ∀ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 ≤
        measurePairing (fun x ↦ (h i x) ^ 2) ν * V2 := fun i ↦
      (sq_measurePairing_mul_le (hh_cont i).measurable ⟨_, hh_bdd i⟩ hw₁_meas ⟨M, hw₁_bdd⟩).trans
        (mul_le_mul_of_nonneg_left hW2_le (measurePairing_nonneg fun _ ↦ sq_nonneg _))
    have hsum : ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 ≤
        C_g * Y * V2 := by
      refine (Finset.sum_le_sum fun i _ ↦ hcs i).trans ?_
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_hi2 hV2_nn
    have := mul_le_mul_of_nonneg_left
      (hsum.trans (mul_le_mul_of_nonneg_left hV2_le (by positivity))) δ.coe_nonneg
    linarith
  have hΔm_p4_bd : finAvg (fun ξ ↦ (Δm ξ) ^ 4) ≤ K * C_g ^ 2 * (δ : ℝ) ^ 2 * Y ^ 3 * V4 := by
    rw [finAvg_prod]
    have hi : ∀ i : Fin (N + 1), finAvg (fun s : Bool ↦ (Δm (i, s)) ^ 4) =
        K ^ 2 * (δ : ℝ) ^ 2 * (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 := fun i ↦ by
      rw [finAvg_bool]; simp only [hsplit_pair, rademacherSign_true, rademacherSign_false]
      have hsq := Real.sq_sqrt hKδ
      have h1 : (Real.sqrt (K * (δ : ℝ)) * 1 *
            measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 =
          K ^ 2 * (δ : ℝ) ^ 2 * (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 := by
        rw [mul_one, mul_pow,
          show (Real.sqrt (K * (δ : ℝ))) ^ 4 = ((Real.sqrt (K * (δ : ℝ))) ^ 2) ^ 2 by ring,
          hsq]; ring
      have h2 : (Real.sqrt (K * (δ : ℝ)) * -1 *
            measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 =
          K ^ 2 * (δ : ℝ) ^ 2 * (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 := by
        rw [mul_neg_one, neg_mul,
          show (-(Real.sqrt (K * (δ : ℝ)) * measurePairing (fun x ↦ h i x * w₁ x) ν)) ^ 4 =
            ((Real.sqrt (K * (δ : ℝ))) ^ 2) ^ 2 *
              (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 by ring,
          hsq]; ring
      rw [h1, h2]; ring
    simp_rw [hi, finAvg_def, Fintype.card_fin, ← Finset.mul_sum]
    have hdiv : K ^ 2 * (δ : ℝ) ^ 2 *
        (∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4) / K =
        K * (δ : ℝ) ^ 2 * ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 := by
      field_simp [hKpos.ne']
    rw [hdiv]
    have hp4_i : ∀ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 ≤
        C_g * Y ^ 2 * V4 * measurePairing (fun x ↦ (h i x) ^ 2) ν := fun i ↦ by
      have h2 : (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 ≤
          measurePairing (fun x ↦ (h i x) ^ 2) ν * V2 :=
        (sq_measurePairing_mul_le (hh_cont i).measurable ⟨_, hh_bdd i⟩ hw₁_meas ⟨M, hw₁_bdd⟩).trans
          (mul_le_mul_of_nonneg_left hW2_le (measurePairing_nonneg fun _ ↦ sq_nonneg _))
      have h4 : (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 ≤
          (measurePairing (fun x ↦ (h i x) ^ 2) ν) ^ 2 * V2 ^ 2 := by
        have := pow_le_pow_left₀ (sq_nonneg _) h2 2
        rwa [mul_pow, show ((measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2) ^ 2 =
          (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 by ring] at this
      have hhi_sq : (measurePairing (fun x ↦ (h i x) ^ 2) ν) ^ 2 ≤
          (C_g * Y) * measurePairing (fun x ↦ (h i x) ^ 2) ν := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hhi2_le i) (measurePairing_nonneg fun _ ↦ sq_nonneg _)
      exact (h4.trans (mul_le_mul hhi_sq hV2_sq (sq_nonneg _)
        (mul_nonneg (mul_nonneg hCg_nn hY_nn)
          (measurePairing_nonneg fun _ ↦ sq_nonneg _)))).trans_eq (by ring)
    have hsum4 : ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 4 ≤
        C_g ^ 2 * Y ^ 3 * V4 := by
      refine (Finset.sum_le_sum fun i _ ↦ hp4_i i).trans ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_hi2 (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hsum4 (by positivity)).trans_eq (by ring)
  have hΔm_cube_bd : finAvg (fun ξ ↦ |Δm ξ| ^ 3) ≤
      Real.sqrt K * C_g * Real.sqrt C_g * (δ : ℝ) * Real.sqrt (δ : ℝ) * Y ^ 2 * (Y + V4) := by
    refine (finAvg_abs_cube_le Δm).trans ?_
    have h1 := Real.sqrt_le_sqrt hΔm_sq_bd
    have h2 := Real.sqrt_le_sqrt hΔm_p4_bd
    refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    have harg : (δ : ℝ) * C_g * Y * (Y + V4) * (K * C_g ^ 2 * (δ : ℝ) ^ 2 * Y ^ 3 * V4) ≤
        (Real.sqrt K * C_g * Real.sqrt C_g * (δ : ℝ) *
          Real.sqrt (δ : ℝ) * Y ^ 2 * (Y + V4)) ^ 2 := by
      have hrhs : (Real.sqrt K * C_g * Real.sqrt C_g * (δ : ℝ) * Real.sqrt (δ : ℝ) *
          Y ^ 2 * (Y + V4)) ^ 2 =
          K * C_g ^ 3 * (δ : ℝ) ^ 3 * Y ^ 4 * (Y + V4) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hKpos.le,
          Real.sq_sqrt hCg_nn, Real.sq_sqrt δ.coe_nonneg]; ring
      rw [hrhs]
      have hV4_le : V4 ≤ Y + V4 := by linarith
      calc (δ : ℝ) * C_g * Y * (Y + V4) * (K * C_g ^ 2 * (δ : ℝ) ^ 2 * Y ^ 3 * V4)
          = K * C_g ^ 3 * (δ : ℝ) ^ 3 * Y ^ 4 * ((Y + V4) * V4) := by ring
        _ ≤ K * C_g ^ 3 * (δ : ℝ) ^ 3 * Y ^ 4 * ((Y + V4) * (Y + V4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV4_le (by positivity))
              (by positivity)
        _ = K * C_g ^ 3 * (δ : ℝ) ^ 3 * Y ^ 4 * (Y + V4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt harg).trans_eq (Real.sqrt_sq (by positivity))
  have hmult_err :
      |finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-A₁) - ((δ : ℝ) / 2) * Real.exp (-A₁) *
        ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2| ≤
      (1 / 6 : ℝ) * Real.sqrt K * C_g * Real.sqrt C_g * (δ : ℝ) * Real.sqrt (δ : ℝ) *
        Y ^ 2 * (Y + V4) := by
    have heq : finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
        Real.exp (-A₁) - ((δ : ℝ) / 2) * Real.exp (-A₁) *
          ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 =
        finAvg (fun ξ ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν) - Real.exp (-A₁) +
          Real.exp (-A₁) * Δm ξ - (1 / 2 : ℝ) * Real.exp (-A₁) * (Δm ξ) ^ 2) := by
      have h1 : finAvg (fun ξ ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν) - Real.exp (-A₁) +
            Real.exp (-A₁) * Δm ξ - (1 / 2 : ℝ) * Real.exp (-A₁) * (Δm ξ) ^ 2) =
          finAvg (fun ξ ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν) - Real.exp (-A₁) +
            Real.exp (-A₁) * Δm ξ) -
          finAvg (fun ξ ↦ ((1 / 2 : ℝ) * Real.exp (-A₁)) * (Δm ξ) ^ 2) := by
        rw [← finAvg_sub]
      rw [h1, finAvg_add, finAvg_sub, finAvg_const, finAvg_const_mul, hΔm_avg, mul_zero,
        add_zero, finAvg_const_mul, hΔm_sq]; ring
    rw [heq]
    refine (abs_finAvg_le _).trans ?_
    have hpt : ∀ ξ : ModeStep N,
        |Real.exp (-measurePairing (dualStep N h δ ξ w) ν) - Real.exp (-A₁) +
          Real.exp (-A₁) * Δm ξ - (1 / 2 : ℝ) * Real.exp (-A₁) * (Δm ξ) ^ 2| ≤
        (1 / 6 : ℝ) * |Δm ξ| ^ 3 := fun ξ ↦
      abs_exp_neg_sub_quad_le hA₁_nn (measurePairing_nonneg fun x ↦
        mul_nonneg (hw₁_nn x) (by linarith [(modeFactor_bounds hsum_sq hsmall ξ x).1]))
    refine (finAvg_mono hpt).trans ?_
    rw [finAvg_const_mul]
    exact (mul_le_mul_of_nonneg_left hΔm_cube_bd (by norm_num)).trans_eq (by ring)
  -- Part 3: Compare (δ/2) exp(-A₁) ∑ ⟨h_i w₁, ν⟩^2 vs (δ/2) exp(-A) ∑ ⟨h_i v, ν⟩^2
  have hcov_exp_err : |((δ : ℝ) / 2) * (Real.exp (-A₁) - Real.exp (-A)) *
      ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2| ≤
      ((δ : ℝ) ^ 2 / 4) * C_g * Y ^ 2 * (Y + V4) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (a := (δ : ℝ) / 2) (by positivity),
      abs_of_nonneg (a := ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hexp_diff : |Real.exp (-A₁) - Real.exp (-A)| ≤ ((δ : ℝ) / 2) * V2 := by
      refine (abs_exp_neg_sub_le hA₁_nn hA_nn).trans ?_
      rw [abs_of_nonpos (sub_nonpos.mpr hA₁_le_A), neg_sub]; exact hA_sub_A₁_le
    have hsum_w₁ : ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 ≤
        C_g * Y * V2 := by
      refine (Finset.sum_le_sum fun i _ ↦
        (sq_measurePairing_mul_le (hh_cont i).measurable ⟨_, hh_bdd i⟩ hw₁_meas ⟨M, hw₁_bdd⟩).trans
          (mul_le_mul_of_nonneg_left hW2_le (measurePairing_nonneg fun _ ↦ sq_nonneg _))).trans ?_
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_hi2 hV2_nn
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp_diff (a := (δ : ℝ) / 2) (by positivity))
      hsum_w₁ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    refine h1.trans ?_
    have : ((δ : ℝ) / 2) * (((δ : ℝ) / 2) * V2) * (C_g * Y * V2) =
        ((δ : ℝ) ^ 2 / 4) * C_g * Y * V2 ^ 2 := by ring
    rw [this]
    have h2 : V2 ^ 2 ≤ Y * (Y + V4) := hV2_sq.trans (mul_le_mul_of_nonneg_left (by linarith) hY_nn)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  have hcov_fun_err : |((δ : ℝ) / 2) * Real.exp (-A) *
      (∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 -
        ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) ν) ^ 2)| ≤
      ((δ : ℝ) ^ 2 / 2) * C_g * Y * (Y + V4) := by
    rw [abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    have hexp1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA_nn)
    have hterm : ∀ i : Fin (N + 1),
        |(measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 -
          (measurePairing (fun x ↦ h i x * v x) ν) ^ 2| ≤
        (δ : ℝ) * measurePairing (fun x ↦ (h i x) ^ 2) ν * (Y + V4) := fun i ↦ by
      have hfac : (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 -
          (measurePairing (fun x ↦ h i x * v x) ν) ^ 2 =
          measurePairing (fun x ↦ h i x * (w₁ x - v x)) ν *
            measurePairing (fun x ↦ h i x * (w₁ x + v x)) ν := by
        have hm1 : Measurable (fun x ↦ h i x * w₁ x) := (hh_cont i).measurable.mul hw₁_meas
        have hm2 : Measurable (fun x ↦ h i x * v x) := (hh_cont i).measurable.mul hv_cont.measurable
        have hb1 : ∃ C, ∀ x, |h i x * w₁ x| ≤ C :=
          ⟨Real.sqrt C_g * M, fun x ↦ by
            rw [abs_mul]; exact mul_le_mul (hh_bdd i x) (hw₁_bdd x) (abs_nonneg _)
              (Real.sqrt_nonneg _)⟩
        have hb2 : ∃ C, ∀ x, |h i x * v x| ≤ C :=
          ⟨Real.sqrt C_g * M, fun x ↦ by
            rw [abs_mul]; exact mul_le_mul (hh_bdd i x) (hv_bdd x) (abs_nonneg _)
              (Real.sqrt_nonneg _)⟩
        have hsub : measurePairing (fun x ↦ h i x * (w₁ x - v x)) ν =
            measurePairing (fun x ↦ h i x * w₁ x) ν - measurePairing (fun x ↦ h i x * v x) ν := by
          rw [← measurePairing_sub hm1 hb1 hm2 hb2]; congr 1; ext x; ring
        have hadd : measurePairing (fun x ↦ h i x * (w₁ x + v x)) ν =
            measurePairing (fun x ↦ h i x * w₁ x) ν + measurePairing (fun x ↦ h i x * v x) ν := by
          rw [← measurePairing_add hm1 hb1 hm2 hb2]; congr 1; ext x; ring
        rw [hsub, hadd]; ring
      rw [hfac, abs_mul]
      have hcs1 : (measurePairing (fun x ↦ h i x * (w₁ x - v x)) ν) ^ 2 ≤
          measurePairing (fun x ↦ (h i x) ^ 2) ν * (((δ : ℝ) / 2) ^ 2 * V4) := by
        refine (sq_measurePairing_mul_le (hh_cont i).measurable ⟨_, hh_bdd i⟩
          (hw₁_meas.sub hv_cont.measurable)
          ⟨2 * M, fun x ↦ by
            dsimp only [Pi.sub_apply]
            linarith [abs_sub (w₁ x) (v x), hw₁_bdd x, hv_bdd x]⟩).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (measurePairing_nonneg fun _ ↦ sq_nonneg _)
        rw [← measurePairing_const_mul]
        exact measurePairing_mono ((hw₁_meas.sub hv_cont.measurable).pow_const 2)
          ⟨4 * M ^ 2, fun x ↦ by
            dsimp only [Pi.sub_apply]
            rw [abs_pow]
            have : |w₁ x - v x| ≤ 2 * M := by linarith [abs_sub (w₁ x) (v x), hw₁_bdd x, hv_bdd x]
            exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans_eq (by ring)⟩
          ((hv_cont.measurable.pow_const 4).const_mul (((δ : ℝ) / 2) ^ 2))
          ⟨((δ : ℝ) / 2) ^ 2 * M ^ 4, fun x ↦ by
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
            exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hv4_bdd x)) (sq_nonneg _)⟩
          (fun x ↦ by
            dsimp only [Pi.sub_apply]
            have hb := branchMap_sub_bounds δ (hv_nn x)
            have : (w₁ x - v x) ^ 2 = (v x - w₁ x) ^ 2 := by ring
            rw [this]
            exact (pow_le_pow_left₀ hb.1 hb.2.1 2).trans_eq (by ring))
      have hcs2 : (measurePairing (fun x ↦ h i x * (w₁ x + v x)) ν) ^ 2 ≤
          measurePairing (fun x ↦ (h i x) ^ 2) ν * (4 * V2) := by
        refine (sq_measurePairing_mul_le (hh_cont i).measurable ⟨_, hh_bdd i⟩
          (hw₁_meas.add hv_cont.measurable)
          ⟨2 * M, fun x ↦ by
            dsimp only [Pi.add_apply]
            linarith [abs_add_le (w₁ x) (v x), hw₁_bdd x, hv_bdd x]⟩).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (measurePairing_nonneg fun _ ↦ sq_nonneg _)
        rw [← measurePairing_const_mul]
        exact measurePairing_mono ((hw₁_meas.add hv_cont.measurable).pow_const 2)
          ⟨4 * M ^ 2, fun x ↦ by
            dsimp only [Pi.add_apply]
            rw [abs_pow]
            have : |w₁ x + v x| ≤ 2 * M := by
              linarith [abs_add_le (w₁ x) (v x), hw₁_bdd x, hv_bdd x]
            exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans_eq (by ring)⟩
          ((hv_cont.measurable.pow_const 2).const_mul (4 : ℝ))
          ⟨4 * M ^ 2, fun x ↦ by
            rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bdd x) 2) (by norm_num)⟩
          (fun x ↦ by
            dsimp only [Pi.add_apply]
            have h1 : 0 ≤ w₁ x + v x := add_nonneg (hw₁_nn x) (hv_nn x)
            have h2 : w₁ x + v x ≤ 2 * v x := by linarith [hw₁_le x]
            exact (pow_le_pow_left₀ h1 h2 2).trans_eq (by ring))
      have hsq_prod : (|measurePairing (fun x ↦ h i x * (w₁ x - v x)) ν| *
          |measurePairing (fun x ↦ h i x * (w₁ x + v x)) ν|) ^ 2 ≤
          ((δ : ℝ) * measurePairing (fun x ↦ (h i x) ^ 2) ν * (Y + V4)) ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]
        have hhi_nn : 0 ≤ measurePairing (fun x ↦ (h i x) ^ 2) ν :=
          measurePairing_nonneg fun _ ↦ sq_nonneg _
        refine (mul_le_mul hcs1 hcs2 (sq_nonneg _)
          (mul_nonneg hhi_nn (mul_nonneg (sq_nonneg _) hV4_nn))).trans ?_
        have hV4_V2 : V4 * V2 ≤ (Y + V4) ^ 2 := by
          have : V4 ≤ Y + V4 := by linarith
          exact (mul_le_mul this hV2_le hV2_nn (by positivity)).trans_eq (by ring)
        calc measurePairing (fun x ↦ (h i x) ^ 2) ν * (((δ : ℝ) / 2) ^ 2 * V4) *
              (measurePairing (fun x ↦ (h i x) ^ 2) ν * (4 * V2))
            = (δ : ℝ) ^ 2 * (measurePairing (fun x ↦ (h i x) ^ 2) ν) ^ 2 * (V4 * V2) := by ring
          _ ≤ (δ : ℝ) ^ 2 * (measurePairing (fun x ↦ (h i x) ^ 2) ν) ^ 2 * (Y + V4) ^ 2 :=
              mul_le_mul_of_nonneg_left hV4_V2 (by positivity)
          _ = ((δ : ℝ) * measurePairing (fun x ↦ (h i x) ^ 2) ν * (Y + V4)) ^ 2 := by ring
      have hrhs_nn : 0 ≤ (δ : ℝ) * measurePairing (fun x ↦ (h i x) ^ 2) ν * (Y + V4) :=
        mul_nonneg (mul_nonneg δ.coe_nonneg (measurePairing_nonneg fun _ ↦ sq_nonneg _))
          (by positivity)
      rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg _) (abs_nonneg _)), ← Real.sqrt_sq hrhs_nn]
      exact Real.sqrt_le_sqrt hsq_prod
    have hsum_bd : |∑ i : Fin (N + 1),
        ((measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 -
          (measurePairing (fun x ↦ h i x * v x) ν) ^ 2)| ≤
        (δ : ℝ) * (C_g * Y) * (Y + V4) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_)
      have : ∑ i : Fin (N + 1), (δ : ℝ) * measurePairing (fun x ↦ (h i x) ^ 2) ν * (Y + V4) =
          (δ : ℝ) * (∑ i : Fin (N + 1), measurePairing (fun x ↦ (h i x) ^ 2) ν) * (Y + V4) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_hi2 δ.coe_nonneg)
        (by positivity)
    have h1 := mul_le_mul (mul_le_of_le_one_right (show 0 ≤ (δ : ℝ) / 2 by positivity) hexp1)
      hsum_bd (abs_nonneg _) (by positivity)
    exact h1.trans_eq (by ring)
  -- Combine all four pieces
  have hdecomp : finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-A) - ((δ : ℝ) / 2) * Real.exp (-A) * qN =
      (finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
        Real.exp (-A₁) - ((δ : ℝ) / 2) * Real.exp (-A₁) *
          ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2) +
      (Real.exp (-A₁) - Real.exp (-A) - ((δ : ℝ) / 2) * Real.exp (-A) * V2) +
      ((δ : ℝ) / 2) * (Real.exp (-A₁) - Real.exp (-A)) *
        ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 +
      ((δ : ℝ) / 2) * Real.exp (-A) *
        (∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 -
          ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) ν) ^ 2) := by
    dsimp only [qN, V2]; ring
  rw [hdecomp]
  have ha1 := abs_add_le
    ((finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-A₁) - ((δ : ℝ) / 2) * Real.exp (-A₁) *
        ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2) +
    (Real.exp (-A₁) - Real.exp (-A) - ((δ : ℝ) / 2) * Real.exp (-A) * V2) +
    ((δ : ℝ) / 2) * (Real.exp (-A₁) - Real.exp (-A)) *
      ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2)
    (((δ : ℝ) / 2) * Real.exp (-A) *
      (∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2 -
        ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) ν) ^ 2))
  have ha2 := abs_add_le
    ((finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-A₁) - ((δ : ℝ) / 2) * Real.exp (-A₁) *
        ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2) +
    (Real.exp (-A₁) - Real.exp (-A) - ((δ : ℝ) / 2) * Real.exp (-A) * V2))
    (((δ : ℝ) / 2) * (Real.exp (-A₁) - Real.exp (-A)) *
      ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2)
  have ha3 := abs_add_le
    (finAvg (fun ξ : ModeStep N ↦ Real.exp (-measurePairing (dualStep N h δ ξ w) ν)) -
      Real.exp (-A₁) - ((δ : ℝ) / 2) * Real.exp (-A₁) *
        ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * w₁ x) ν) ^ 2)
    (Real.exp (-A₁) - Real.exp (-A) - ((δ : ℝ) / 2) * Real.exp (-A) * V2)
  linarith

end OneStepExpansion

end ProbabilityTheory
