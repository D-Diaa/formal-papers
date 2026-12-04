module

public import PaperLib.Probability.ParabolicSPDE.TrotterDual
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Gradient `L⁴` and Laplacian `L²` Gronwall Bounds for the Trotter Dual

This module proves the discrete Gronwall inequalities for the spatial derivatives of `dualIterate`:
* `finAvg_norm_fderiv_dualStep_pow4_le` and `finAvg_norm_fderiv_dualIterate_pow4_le`:
  fourth-moment gradient bounds via the symmetric `u₀ ± v₀` inner-product identity;
* `finAvg_sq_laplacian_dualStep_le` and `finAvg_sq_laplacian_dualIterate_le`:
  second-moment Laplacian bounds via exact cross-term cancellation over Rademacher signs.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian Gradient TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section DerivativeGronwallBounds

variable {d : ℕ}

/-- Elementary symmetric-norm fourth-power inequality in an inner product space. -/
private lemma avg_norm_add_sub_pow4_le (u₀ v₀ : EuclideanSpace ℝ (Fin d)) :
    (‖u₀ + v₀‖ ^ 4 + ‖u₀ - v₀‖ ^ 4) / 2 ≤
      ‖u₀‖ ^ 4 + 6 * ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2 + ‖v₀‖ ^ 4 := by
  have h1 : ‖u₀ + v₀‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * ⟪u₀, v₀⟫_ℝ + ‖v₀‖ ^ 2 := norm_add_sq_real u₀ v₀
  have h2 : ‖u₀ - v₀‖ ^ 2 = ‖u₀‖ ^ 2 - 2 * ⟪u₀, v₀⟫_ℝ + ‖v₀‖ ^ 2 := norm_sub_sq_real u₀ v₀
  have hp1 : ‖u₀ + v₀‖ ^ 4 = (‖u₀ + v₀‖ ^ 2) ^ 2 := by ring
  have hp2 : ‖u₀ - v₀‖ ^ 4 = (‖u₀ - v₀‖ ^ 2) ^ 2 := by ring
  have hcs : ⟪u₀, v₀⟫_ℝ ^ 2 ≤ ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u₀ v₀) 2
    rwa [sq_abs, mul_pow] at h
  rw [hp1, hp2, h1, h2]
  nlinarith

/-- One-step `L⁴` gradient inequality for `dualStep`. -/
lemma finAvg_norm_fderiv_dualStep_pow4_le {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g B₁ T : ℝ} (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    (hB₁_nn : 0 ≤ B₁) (hB₁ : ∀ i x, ‖fderiv ℝ (h i) x‖ ≤ B₁)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    (hδT : (δ : ℝ) ≤ T)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsBoundedC2 w) (hw_nn : ∀ x, 0 ≤ w x)
    (x : EuclideanSpace ℝ (Fin d)) :
    finAvg (fun ξ : ModeStep N ↦ ‖fderiv ℝ (dualStep N h δ ξ w) x‖ ^ 4) ≤
      (1 + (20 * C_g + 6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2) * (δ : ℝ)) *
        heatSemigroupApply δ (fun y ↦ ‖fderiv ℝ w y‖ ^ 4) x +
      (6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2 + 8 * ((N + 1 : ℕ) : ℝ) ^ 2 * B₁ ^ 4 * T) * (δ : ℝ) *
        heatSemigroupApply δ (fun y ↦ (w y) ^ 4) x := by
  set K : ℝ := ((N + 1 : ℕ) : ℝ)
  set C₁ : ℝ := 20 * C_g + 6 * K * B₁ ^ 2
  set C₂ : ℝ := 6 * K * B₁ ^ 2 + 8 * K ^ 2 * B₁ ^ 4 * T
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hKδ : 0 ≤ K * (δ : ℝ) := by positivity
  have hCg_nn : 0 ≤ C_g := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i 0)).trans (hsum_sq 0)
  have hT_nn : 0 ≤ T := δ.coe_nonneg.trans hδT
  set v := heatSemigroupApply δ w
  have hv_c2 : IsBoundedC2 v := by
    by_cases hδ : 0 < δ
    · exact isBoundedC2_heatSemigroupApply hδ hw.measurable hw.2.1
    · have hδ0 : δ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hδ)
      subst hδ0; simpa only [v, show heatSemigroupApply 0 w = w from by ext y; simp] using hw
  have hv_nn : ∀ y, 0 ≤ v y := heatSemigroupApply_nonneg hw_nn δ
  set w₁ := fun y ↦ branchMap δ (v y)
  have hbr := branchMap_comp_props δ hv_c2 hv_nn
  have hw₁_le : 0 ≤ w₁ x ∧ w₁ x ≤ v x := branchMap_nonneg_and_le δ (hv_nn x)
  have hgrad_step : ∀ (i : Fin (N + 1)) (s : Bool),
      ‖fderiv ℝ (dualStep N h δ (i, s) w) x‖ =
        ‖(∇ w₁ x) + rademacherSign s •
          ((Real.sqrt (K * (δ : ℝ)) * h i x) • (∇ w₁ x) +
            (Real.sqrt (K * (δ : ℝ)) * w₁ x) • (∇ (h i) x))‖ := fun i s ↦ by
    have hfd : fderiv ℝ (dualStep N h δ (i, s) w) x =
        fderiv ℝ w₁ x + rademacherSign s •
          ((Real.sqrt (K * (δ : ℝ)) * h i x) • fderiv ℝ w₁ x +
            (Real.sqrt (K * (δ : ℝ)) * w₁ x) • fderiv ℝ (h i) x) := by
      have hm_diff : DifferentiableAt ℝ (modeFactor N h δ (i, s)) x :=
        (differentiableAt_const _).add
          (((hh_c2 i).1.differentiable (by norm_num) x).const_mul _)
      have hfm : fderiv ℝ (modeFactor N h δ (i, s)) x =
          (Real.sqrt (K * (δ : ℝ)) * rademacherSign s) • fderiv ℝ (h i) x := by
        change fderiv ℝ (fun y ↦ 1 + (Real.sqrt (K * (δ : ℝ)) * rademacherSign s) * h i y) x = _
        rw [fderiv_const_add, fderiv_const_mul ((hh_c2 i).1.differentiable (by norm_num) x)]
      have hmul := fderiv_mul (hbr.1.1.differentiable (by norm_num) x) hm_diff
      change fderiv ℝ ((fun y ↦ branchMap δ (v y)) * modeFactor N h δ (i, s)) x = _
      rw [hmul, hfm, modeFactor_def]
      dsimp only [w₁]
      ext z; simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hiso : ∀ L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
        ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L‖ = ‖L‖ := fun L ↦
      LinearIsometryEquiv.norm_map _ L
    rw [← hiso, hfd, map_add, map_smul, map_add, map_smul, map_smul]; rfl
  rw [finAvg_prod]
  have hinner : ∀ i : Fin (N + 1),
      finAvg (fun s : Bool ↦ ‖fderiv ℝ (dualStep N h δ (i, s) w) x‖ ^ 4) ≤
        (1 + 20 * (K * (δ : ℝ) * (h i x) ^ 2) + 6 * K * (δ : ℝ) * B₁ ^ 2) *
          ‖fderiv ℝ v x‖ ^ 4 +
        (6 * K * (δ : ℝ) * B₁ ^ 2 + 8 * K ^ 2 * B₁ ^ 4 * T * (δ : ℝ)) * (v x) ^ 4 := fun i ↦ by
    rw [finAvg_bool]
    simp_rw [hgrad_step, rademacherSign_true, rademacherSign_false, one_smul, neg_one_smul,
      ← sub_eq_add_neg]
    set u₀ := ∇ w₁ x
    set v₀ := (Real.sqrt (K * (δ : ℝ)) * h i x) • (∇ w₁ x) +
        (Real.sqrt (K * (δ : ℝ)) * w₁ x) • (∇ (h i) x)
    have h4 := avg_norm_add_sub_pow4_le u₀ v₀
    have hu₀_le : ‖u₀‖ ≤ ‖fderiv ℝ v x‖ := by
      have : ‖u₀‖ = ‖fderiv ℝ w₁ x‖ := LinearIsometryEquiv.norm_map _ _
      rw [this]; exact hbr.2.1 x
    have hg_hi : ‖∇ (h i) x‖ ≤ B₁ := by
      have : ‖∇ (h i) x‖ = ‖fderiv ℝ (h i) x‖ := LinearIsometryEquiv.norm_map _ _
      rw [this]; exact hB₁ i x
    set α := Real.sqrt (K * (δ : ℝ)) * |h i x|
    set β := Real.sqrt (K * (δ : ℝ)) * B₁ * v x
    have hα_nn : 0 ≤ α := by positivity
    have hβ_nn : 0 ≤ β := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB₁_nn) (hv_nn x)
    have hα_sq : α ^ 2 = K * (δ : ℝ) * (h i x) ^ 2 := by
      dsimp only [α]; rw [mul_pow, Real.sq_sqrt hKδ, sq_abs]
    have hα_le1 : α ^ 2 ≤ 1 := by
      rw [hα_sq]
      have hsq_i : (h i x) ^ 2 ≤ C_g :=
        (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ (h j x) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hsum_sq x)
      exact (mul_le_mul_of_nonneg_left hsq_i hKδ).trans (by linarith)
    have hβ_sq : β ^ 2 = K * (δ : ℝ) * B₁ ^ 2 * (v x) ^ 2 := by
      dsimp only [β]; rw [mul_pow, mul_pow, Real.sq_sqrt hKδ]
    have hv₀_le : ‖v₀‖ ≤ α * ‖u₀‖ + β := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg hw₁_le.1]
        have h1 : w₁ x * ‖∇ (h i) x‖ ≤ v x * B₁ :=
          mul_le_mul hw₁_le.2 hg_hi (norm_nonneg _) (hv_nn x)
        calc Real.sqrt (K * (δ : ℝ)) * w₁ x * ‖∇ (h i) x‖
            = Real.sqrt (K * (δ : ℝ)) * (w₁ x * ‖∇ (h i) x‖) := by ring
          _ ≤ Real.sqrt (K * (δ : ℝ)) * (v x * B₁) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = β := by dsimp only [β]; ring
    have hv₀_sq : ‖v₀‖ ^ 2 ≤ 2 * α ^ 2 * ‖u₀‖ ^ 2 + 2 * β ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hv₀_le 2
      nlinarith [sq_nonneg (α * ‖u₀‖ - β)]
    have hv₀_p4 : ‖v₀‖ ^ 4 ≤ 8 * α ^ 4 * ‖u₀‖ ^ 4 + 8 * β ^ 4 := by
      have hsq := pow_le_pow_left₀ (sq_nonneg ‖v₀‖) hv₀_sq 2
      have : ‖v₀‖ ^ 4 = (‖v₀‖ ^ 2) ^ 2 := by ring
      rw [this]
      nlinarith [sq_nonneg (2 * α ^ 2 * ‖u₀‖ ^ 2 - 2 * β ^ 2)]
    have hα4 : α ^ 4 ≤ α ^ 2 := by
      have : α ^ 4 = (α ^ 2) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg α]
    have hβ4 : β ^ 4 ≤ K ^ 2 * B₁ ^ 4 * T * (δ : ℝ) * (v x) ^ 4 := by
      have h1 : β ^ 4 = (β ^ 2) ^ 2 := by ring
      rw [h1, hβ_sq]
      have h2 : (K * (δ : ℝ) * B₁ ^ 2 * (v x) ^ 2) ^ 2 =
          K ^ 2 * B₁ ^ 4 * ((δ : ℝ) * (δ : ℝ)) * (v x) ^ 4 := by ring
      rw [h2]
      have hδ2 : (δ : ℝ) * (δ : ℝ) ≤ T * (δ : ℝ) := mul_le_mul_of_nonneg_right hδT δ.coe_nonneg
      have h3 : K ^ 2 * B₁ ^ 4 * ((δ : ℝ) * (δ : ℝ)) ≤ K ^ 2 * B₁ ^ 4 * (T * (δ : ℝ)) :=
        mul_le_mul_of_nonneg_left hδ2 (by positivity)
      exact (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_eq (by ring)
    have hcross : 6 * ‖u₀‖ ^ 2 * (2 * β ^ 2) ≤
        6 * K * (δ : ℝ) * B₁ ^ 2 * (‖u₀‖ ^ 4 + (v x) ^ 4) := by
      rw [hβ_sq]
      have h2uv : 2 * (‖u₀‖ ^ 2 * (v x) ^ 2) ≤ ‖u₀‖ ^ 4 + (v x) ^ 4 := by
        nlinarith [sq_nonneg (‖u₀‖ ^ 2 - (v x) ^ 2)]
      have hcoef : 0 ≤ 6 * K * (δ : ℝ) * B₁ ^ 2 := by positivity
      calc 6 * ‖u₀‖ ^ 2 * (2 * (K * (δ : ℝ) * B₁ ^ 2 * (v x) ^ 2))
          = 6 * K * (δ : ℝ) * B₁ ^ 2 * (2 * (‖u₀‖ ^ 2 * (v x) ^ 2)) := by ring
        _ ≤ 6 * K * (δ : ℝ) * B₁ ^ 2 * (‖u₀‖ ^ 4 + (v x) ^ 4) :=
            mul_le_mul_of_nonneg_left h2uv hcoef
    have hu4 : ‖u₀‖ ^ 4 ≤ ‖fderiv ℝ v x‖ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hu₀_le 4
    have hcomb : ‖u₀‖ ^ 4 + 6 * ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2 + ‖v₀‖ ^ 4 ≤
        (1 + 20 * α ^ 2 + 6 * K * (δ : ℝ) * B₁ ^ 2) * ‖u₀‖ ^ 4 +
          (6 * K * (δ : ℝ) * B₁ ^ 2 + 8 * K ^ 2 * B₁ ^ 4 * T * (δ : ℝ)) * (v x) ^ 4 := by
      have h6 : 6 * ‖u₀‖ ^ 2 * ‖v₀‖ ^ 2 ≤
          12 * α ^ 2 * ‖u₀‖ ^ 4 + 6 * ‖u₀‖ ^ 2 * (2 * β ^ 2) :=
        (mul_le_mul_of_nonneg_left hv₀_sq (show 0 ≤ 6 * ‖u₀‖ ^ 2 by positivity)).trans_eq (by ring)
      have h8α : 8 * α ^ 4 * ‖u₀‖ ^ 4 ≤ 8 * α ^ 2 * ‖u₀‖ ^ 4 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα4 (by norm_num))
          (show 0 ≤ ‖u₀‖ ^ 4 by positivity)).trans_eq (by ring)
      have h8β : 8 * β ^ 4 ≤ 8 * K ^ 2 * B₁ ^ 4 * T * (δ : ℝ) * (v x) ^ 4 :=
        (mul_le_mul_of_nonneg_left hβ4 (by norm_num)).trans_eq (by ring)
      linarith
    have hcoef_u : 0 ≤ 1 + 20 * α ^ 2 + 6 * K * (δ : ℝ) * B₁ ^ 2 := by positivity
    refine h4.trans (hcomb.trans ?_)
    rw [hα_sq] at hcoef_u ⊢
    linarith [mul_le_mul_of_nonneg_left hu4 hcoef_u]
  refine (finAvg_mono hinner).trans ?_
  rw [finAvg_add, finAvg_mul_const, finAvg_mul_const, finAvg_const, finAvg_add, finAvg_add,
    finAvg_const, finAvg_const]
  have havg_sq : finAvg (fun i : Fin (N + 1) ↦ 20 * (K * (δ : ℝ) * (h i x) ^ 2)) ≤
      20 * C_g * (δ : ℝ) := by
    rw [finAvg_def, Fintype.card_fin]
    have heq : ∑ i : Fin (N + 1), 20 * (K * (δ : ℝ) * (h i x) ^ 2) =
        K * (20 * (δ : ℝ) * ∑ i : Fin (N + 1), (h i x) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, mul_div_cancel_left₀ _ hKpos.ne']
    have := mul_le_mul_of_nonneg_left (hsum_sq x) (show 0 ≤ 20 * (δ : ℝ) by positivity)
    linarith
  have hv_grad := norm_fderiv_heatSemigroupApply_pow4_le hw δ x
  have hv_p4 := pow4_heatSemigroupApply_le hw.measurable hw.2.1 δ x
  have h1 : (1 + finAvg (fun i : Fin (N + 1) ↦ 20 * (K * (δ : ℝ) * (h i x) ^ 2)) +
      6 * K * (δ : ℝ) * B₁ ^ 2) * ‖fderiv ℝ v x‖ ^ 4 ≤
      (1 + C₁ * (δ : ℝ)) * heatSemigroupApply δ (fun y ↦ ‖fderiv ℝ w y‖ ^ 4) x := by
    have ha : 1 + finAvg (fun i : Fin (N + 1) ↦ 20 * (K * (δ : ℝ) * (h i x) ^ 2)) +
        6 * K * (δ : ℝ) * B₁ ^ 2 ≤ 1 + C₁ * (δ : ℝ) := by dsimp only [C₁]; linarith
    exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans
      (mul_le_mul_of_nonneg_left hv_grad (by dsimp only [C₁]; positivity))
  have h2 : (6 * K * (δ : ℝ) * B₁ ^ 2 + 8 * K ^ 2 * B₁ ^ 4 * T * (δ : ℝ)) * (v x) ^ 4 ≤
      C₂ * (δ : ℝ) * heatSemigroupApply δ (fun y ↦ (w y) ^ 4) x := by
    have hcoeff : 6 * K * (δ : ℝ) * B₁ ^ 2 + 8 * K ^ 2 * B₁ ^ 4 * T * (δ : ℝ) = C₂ * (δ : ℝ) := by
      dsimp only [C₂]; ring
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left hv_p4 (by dsimp only [C₂]; positivity)
  linarith

/-- One-step `L²` Laplacian inequality for `dualStep`. -/
lemma finAvg_sq_laplacian_dualStep_le {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g B₁ B₂ T : ℝ} (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    (hB₁ : ∀ i x, ‖fderiv ℝ (h i) x‖ ≤ B₁) (hB₂ : ∀ i x, |Δ (h i) x| ≤ B₂)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    (hδT : (δ : ℝ) ≤ T)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsBoundedC2 w) (hw_nn : ∀ x, 0 ≤ w x)
    (x : EuclideanSpace ℝ (Fin d)) :
    finAvg (fun ξ : ModeStep N ↦ (Δ (dualStep N h δ ξ w) x) ^ 2) ≤
      (1 + (1 + 3 * C_g * (1 + T)) * (δ : ℝ)) *
        heatSemigroupApply δ (fun y ↦ (Δ w y) ^ 2) x +
      ((1 + T) + 3 * C_g * T * (1 + T) +
        12 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2 + 3 * ((N + 1 : ℕ) : ℝ) * B₂ ^ 2) * (δ : ℝ) *
        (heatSemigroupApply δ (fun y ↦ ‖fderiv ℝ w y‖ ^ 4) x +
          heatSemigroupApply δ (fun y ↦ (w y) ^ 2) x + 1) := by
  set K : ℝ := ((N + 1 : ℕ) : ℝ)
  set L₁ : ℝ := 1 + 3 * C_g * (1 + T)
  set L₂ : ℝ := (1 + T) + 3 * C_g * T * (1 + T) + 12 * K * B₁ ^ 2 + 3 * K * B₂ ^ 2
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hKδ : 0 ≤ K * (δ : ℝ) := by positivity
  have hCg_nn : 0 ≤ C_g := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i 0)).trans (hsum_sq 0)
  have hT_nn : 0 ≤ T := δ.coe_nonneg.trans hδT
  set v := heatSemigroupApply δ w
  have hv_c2 : IsBoundedC2 v := by
    by_cases hδ : 0 < δ
    · exact isBoundedC2_heatSemigroupApply hδ hw.measurable hw.2.1
    · have hδ0 : δ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hδ)
      subst hδ0; simpa only [v, show heatSemigroupApply 0 w = w from by ext y; simp] using hw
  have hv_nn : ∀ y, 0 ≤ v y := heatSemigroupApply_nonneg hw_nn δ
  set w₁ := fun y ↦ branchMap δ (v y)
  have hbr := branchMap_comp_props δ hv_c2 hv_nn
  have hw₁_le : 0 ≤ w₁ x ∧ w₁ x ≤ v x := branchMap_nonneg_and_le δ (hv_nn x)
  have hc_sq : (Δ w₁ x) ^ 2 ≤ (1 + (δ : ℝ)) * (Δ v x) ^ 2 +
      (1 + T) * (δ : ℝ) * ‖fderiv ℝ v x‖ ^ 4 := by
    have habs := hbr.2.2 x
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    have hcross : 2 * |Δ v x| * ‖fderiv ℝ v x‖ ^ 2 ≤ (Δ v x) ^ 2 + ‖fderiv ℝ v x‖ ^ 4 := by
      have : (|Δ v x| - ‖fderiv ℝ v x‖ ^ 2) ^ 2 ≥ 0 := sq_nonneg _
      rw [sub_sq, sq_abs] at this; linarith
    have hδsq : (δ : ℝ) ^ 2 ≤ T * (δ : ℝ) := by nlinarith [δ.coe_nonneg]
    calc (Δ w₁ x) ^ 2
        ≤ (Δ v x) ^ 2 + (δ : ℝ) * (2 * |Δ v x| * ‖fderiv ℝ v x‖ ^ 2) +
            (δ : ℝ) ^ 2 * ‖fderiv ℝ v x‖ ^ 4 := by
          have : (|Δ v x| + (δ : ℝ) * ‖fderiv ℝ v x‖ ^ 2) ^ 2 =
              (Δ v x) ^ 2 + (δ : ℝ) * (2 * |Δ v x| * ‖fderiv ℝ v x‖ ^ 2) +
                (δ : ℝ) ^ 2 * ‖fderiv ℝ v x‖ ^ 4 := by rw [add_sq, sq_abs]; ring
          linarith
      _ ≤ (Δ v x) ^ 2 + (δ : ℝ) * ((Δ v x) ^ 2 + ‖fderiv ℝ v x‖ ^ 4) +
            (T * (δ : ℝ)) * ‖fderiv ℝ v x‖ ^ 4 := by
          have := mul_le_mul_of_nonneg_left hcross δ.coe_nonneg
          have := mul_le_mul_of_nonneg_right hδsq (show 0 ≤ ‖fderiv ℝ v x‖ ^ 4 by positivity)
          linarith
      _ = (1 + (δ : ℝ)) * (Δ v x) ^ 2 + (1 + T) * (δ : ℝ) * ‖fderiv ℝ v x‖ ^ 4 := by ring
  have hc_sq_T : (Δ w₁ x) ^ 2 ≤ (1 + T) * (Δ v x) ^ 2 + (1 + T) * T * ‖fderiv ℝ v x‖ ^ 4 := by
    have h1 : (1 + (δ : ℝ)) * (Δ v x) ^ 2 ≤ (1 + T) * (Δ v x) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : (1 + T) * (δ : ℝ) * ‖fderiv ℝ v x‖ ^ 4 ≤ (1 + T) * T * ‖fderiv ℝ v x‖ ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδT (by positivity)) (by positivity)
    linarith
  have hlap_step : ∀ (i : Fin (N + 1)) (s : Bool),
      Δ (dualStep N h δ (i, s) w) x = Δ w₁ x + rademacherSign s *
        (Real.sqrt (K * (δ : ℝ)) * h i x * Δ w₁ x +
          2 * Real.sqrt (K * (δ : ℝ)) * ⟪∇ w₁ x, ∇ (h i) x⟫_ℝ +
          Real.sqrt (K * (δ : ℝ)) * w₁ x * Δ (h i) x) := fun i s ↦ by
    set c := Real.sqrt (K * (δ : ℝ)) * rademacherSign s
    have hch_cd : ContDiffAt ℝ 2 (fun y ↦ c * h i y) x :=
      contDiffAt_const.mul (hh_c2 i).1.contDiffAt
    have hmf_cd : ContDiffAt ℝ 2 (modeFactor N h δ (i, s)) x := contDiffAt_const.add hch_cd
    have hmf_lap : Δ (modeFactor N h δ (i, s)) x = c * Δ (h i) x := by
      have h1 := (contDiffAt_const (x := x) (c := (1 : ℝ))).laplacian_add hch_cd
      have h2 : Δ (fun y ↦ c * h i y) x = c * Δ (h i) x := by
        change Δ (c • h i) x = c * Δ (h i) x
        exact laplacian_smul (x := x) c ((hh_c2 i).1.contDiffAt (x := x))
      have hfun : modeFactor N h δ (i, s) = (fun _ ↦ (1 : ℝ)) + fun y ↦ c * h i y := rfl
      rw [hfun, h1, laplacian_const, Pi.zero_apply, zero_add, h2]
    have hmf_grad : ∇ (modeFactor N h δ (i, s)) x = c • (∇ (h i) x) := by
      have hfd : fderiv ℝ (modeFactor N h δ (i, s)) x = c • fderiv ℝ (h i) x := by
        change fderiv ℝ (fun y ↦ 1 + c * h i y) x = _
        rw [fderiv_const_add, fderiv_const_mul ((hh_c2 i).1.differentiable (by norm_num) x)]
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (modeFactor N h δ (i, s)) x) = _
      rw [hfd, map_smul]; rfl
    change Δ (fun y ↦ w₁ y * modeFactor N h δ (i, s) y) x = _
    rw [hbr.1.1.contDiffAt.laplacian_fun_mul hmf_cd, hmf_lap, hmf_grad, inner_smul_right,
      modeFactor_def]
    dsimp only [c]; ring
  rw [finAvg_prod]
  have hinner : ∀ i : Fin (N + 1),
      finAvg (fun s : Bool ↦ (Δ (dualStep N h δ (i, s) w) x) ^ 2) ≤
        (1 + (δ : ℝ) + 3 * (1 + T) * (K * (δ : ℝ) * (h i x) ^ 2)) * (Δ v x) ^ 2 +
        ((1 + T) * (δ : ℝ) + 3 * T * (1 + T) * (K * (δ : ℝ) * (h i x) ^ 2) +
          12 * K * (δ : ℝ) * B₁ ^ 2) * ‖fderiv ℝ v x‖ ^ 4 +
        (3 * K * (δ : ℝ) * B₂ ^ 2) * (v x) ^ 2 + 12 * K * (δ : ℝ) * B₁ ^ 2 := fun i ↦ by
    rw [finAvg_bool]
    simp_rw [hlap_step, rademacherSign_true, rademacherSign_false]
    set d₁ := Real.sqrt (K * (δ : ℝ)) * h i x * Δ w₁ x
    set d₂ := 2 * Real.sqrt (K * (δ : ℝ)) * ⟪∇ w₁ x, ∇ (h i) x⟫_ℝ
    set d₃ := Real.sqrt (K * (δ : ℝ)) * w₁ x * Δ (h i) x
    have havg2 : ((Δ w₁ x + 1 * (d₁ + d₂ + d₃)) ^ 2 + (Δ w₁ x + -1 * (d₁ + d₂ + d₃)) ^ 2) / 2 =
        (Δ w₁ x) ^ 2 + (d₁ + d₂ + d₃) ^ 2 := by ring
    rw [havg2]
    have hd_sq : (d₁ + d₂ + d₃) ^ 2 ≤ 3 * d₁ ^ 2 + 3 * d₂ ^ 2 + 3 * d₃ ^ 2 := by
      nlinarith [sq_nonneg (d₁ - d₂), sq_nonneg (d₂ - d₃), sq_nonneg (d₃ - d₁)]
    have hd1 : d₁ ^ 2 = K * (δ : ℝ) * (h i x) ^ 2 * (Δ w₁ x) ^ 2 := by
      dsimp only [d₁]; rw [mul_pow, mul_pow, Real.sq_sqrt hKδ]
    have hd2 : d₂ ^ 2 ≤ 4 * K * (δ : ℝ) * B₁ ^ 2 * (1 + ‖fderiv ℝ v x‖ ^ 4) := by
      have hg1 : ‖∇ w₁ x‖ ≤ ‖fderiv ℝ v x‖ := by
        have : ‖∇ w₁ x‖ = ‖fderiv ℝ w₁ x‖ := LinearIsometryEquiv.norm_map _ _
        rw [this]; exact hbr.2.1 x
      have hg2 : ‖∇ (h i) x‖ ≤ B₁ := by
        have : ‖∇ (h i) x‖ = ‖fderiv ℝ (h i) x‖ := LinearIsometryEquiv.norm_map _ _
        rw [this]; exact hB₁ i x
      have hin : ⟪∇ w₁ x, ∇ (h i) x⟫_ℝ ^ 2 ≤ B₁ ^ 2 * ‖fderiv ℝ v x‖ ^ 2 := by
        have h1 := (abs_real_inner_le_norm (∇ w₁ x) (∇ (h i) x)).trans
          (mul_le_mul hg1 hg2 (norm_nonneg _) (norm_nonneg _))
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow] at h2; linarith
      have hsq_le : ‖fderiv ℝ v x‖ ^ 2 ≤ 1 + ‖fderiv ℝ v x‖ ^ 4 := by
        nlinarith [sq_nonneg (‖fderiv ℝ v x‖ ^ 2 - 1)]
      have hcalc : d₂ ^ 2 = 4 * K * (δ : ℝ) * ⟪∇ w₁ x, ∇ (h i) x⟫_ℝ ^ 2 := by
        dsimp only [d₂]; rw [mul_pow, mul_pow, Real.sq_sqrt hKδ]; ring
      rw [hcalc]
      exact (mul_le_mul_of_nonneg_left
        (hin.trans (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg B₁))) (by positivity)).trans_eq
        (by ring)
    have hd3 : d₃ ^ 2 ≤ K * (δ : ℝ) * B₂ ^ 2 * (v x) ^ 2 := by
      have h1 : d₃ ^ 2 = K * (δ : ℝ) * ((w₁ x) ^ 2 * (Δ (h i) x) ^ 2) := by
        dsimp only [d₃]; rw [mul_pow, mul_pow, Real.sq_sqrt hKδ]; ring
      have hw1sq : (w₁ x) ^ 2 ≤ (v x) ^ 2 := pow_le_pow_left₀ hw₁_le.1 hw₁_le.2 2
      have hΔsq : (Δ (h i) x) ^ 2 ≤ B₂ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB₂ i x) 2
      have hprod := mul_le_mul hw1sq hΔsq (sq_nonneg _) (sq_nonneg _)
      calc d₃ ^ 2 = K * (δ : ℝ) * ((w₁ x) ^ 2 * (Δ (h i) x) ^ 2) := h1
        _ ≤ K * (δ : ℝ) * ((v x) ^ 2 * B₂ ^ 2) := mul_le_mul_of_nonneg_left hprod hKδ
        _ = K * (δ : ℝ) * B₂ ^ 2 * (v x) ^ 2 := by ring
    have h3d1 : 3 * d₁ ^ 2 ≤
        3 * (1 + T) * (K * (δ : ℝ) * (h i x) ^ 2) * (Δ v x) ^ 2 +
        3 * T * (1 + T) * (K * (δ : ℝ) * (h i x) ^ 2) * ‖fderiv ℝ v x‖ ^ 4 := by
      calc 3 * d₁ ^ 2 = 3 * (K * (δ : ℝ) * (h i x) ^ 2) * (Δ w₁ x) ^ 2 := by rw [hd1]; ring
        _ ≤ 3 * (K * (δ : ℝ) * (h i x) ^ 2) *
              ((1 + T) * (Δ v x) ^ 2 + (1 + T) * T * ‖fderiv ℝ v x‖ ^ 4) :=
            mul_le_mul_of_nonneg_left hc_sq_T (by positivity)
        _ = 3 * (1 + T) * (K * (δ : ℝ) * (h i x) ^ 2) * (Δ v x) ^ 2 +
            3 * T * (1 + T) * (K * (δ : ℝ) * (h i x) ^ 2) * ‖fderiv ℝ v x‖ ^ 4 := by ring
    linarith
  refine (finAvg_mono hinner).trans ?_
  have havg_hi : finAvg (fun i : Fin (N + 1) ↦ K * (δ : ℝ) * (h i x) ^ 2) ≤ C_g * (δ : ℝ) := by
    rw [finAvg_def, Fintype.card_fin]
    have heq : ∑ i : Fin (N + 1), K * (δ : ℝ) * (h i x) ^ 2 =
        K * ((δ : ℝ) * ∑ i : Fin (N + 1), (h i x) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq, mul_div_cancel_left₀ _ hKpos.ne']
    have := mul_le_mul_of_nonneg_left (hsum_sq x) δ.coe_nonneg
    linarith
  have hlin : finAvg (fun i : Fin (N + 1) ↦
        (1 + (δ : ℝ) + 3 * (1 + T) * (K * (δ : ℝ) * (h i x) ^ 2)) * (Δ v x) ^ 2 +
        ((1 + T) * (δ : ℝ) + 3 * T * (1 + T) * (K * (δ : ℝ) * (h i x) ^ 2) +
          12 * K * (δ : ℝ) * B₁ ^ 2) * ‖fderiv ℝ v x‖ ^ 4 +
        (3 * K * (δ : ℝ) * B₂ ^ 2) * (v x) ^ 2 + 12 * K * (δ : ℝ) * B₁ ^ 2) =
      (1 + (δ : ℝ) + 3 * (1 + T) * finAvg (fun i ↦ K * (δ : ℝ) * (h i x) ^ 2)) * (Δ v x) ^ 2 +
      ((1 + T) * (δ : ℝ) + 3 * T * (1 + T) * finAvg (fun i ↦ K * (δ : ℝ) * (h i x) ^ 2) +
        12 * K * (δ : ℝ) * B₁ ^ 2) * ‖fderiv ℝ v x‖ ^ 4 +
      (3 * K * (δ : ℝ) * B₂ ^ 2) * (v x) ^ 2 + 12 * K * (δ : ℝ) * B₁ ^ 2 := by
    rw [finAvg_add, finAvg_add, finAvg_add, finAvg_const, finAvg_const,
      finAvg_mul_const, finAvg_mul_const,
      finAvg_add, finAvg_const, finAvg_const_mul (c := 3 * (1 + T)),
      finAvg_add, finAvg_add, finAvg_const, finAvg_const,
      finAvg_const_mul (c := 3 * T * (1 + T))]
  rw [hlin]
  have hΔv := sq_laplacian_heatSemigroupApply_le hw δ x
  have hgv := norm_fderiv_heatSemigroupApply_pow4_le hw δ x
  have hv2 := sq_heatSemigroupApply_le hw.measurable hw.2.1 δ x
  have hc1 : 1 + (δ : ℝ) + 3 * (1 + T) * finAvg (fun i : Fin (N + 1) ↦ K * (δ : ℝ) * (h i x) ^ 2) ≤
      1 + L₁ * (δ : ℝ) := by
    dsimp only [L₁]
    nlinarith [mul_le_mul_of_nonneg_left havg_hi (show 0 ≤ 3 * (1 + T) by positivity)]
  have hc2 : (1 + T) * (δ : ℝ) +
      3 * T * (1 + T) * finAvg (fun i : Fin (N + 1) ↦ K * (δ : ℝ) * (h i x) ^ 2) +
      12 * K * (δ : ℝ) * B₁ ^ 2 ≤ L₂ * (δ : ℝ) := by
    dsimp only [L₂]
    have hmul := mul_le_mul_of_nonneg_left havg_hi (show 0 ≤ 3 * T * (1 + T) by positivity)
    have hB2t : 0 ≤ 3 * K * B₂ ^ 2 * (δ : ℝ) := by positivity
    linarith
  have hc3 : 3 * K * (δ : ℝ) * B₂ ^ 2 ≤ L₂ * (δ : ℝ) := by
    dsimp only [L₂]
    have : 0 ≤ ((1 + T) + 3 * C_g * T * (1 + T) + 12 * K * B₁ ^ 2) * (δ : ℝ) := by positivity
    linarith
  have hc4 : 12 * K * (δ : ℝ) * B₁ ^ 2 ≤ L₂ * (δ : ℝ) := by
    dsimp only [L₂]
    have : 0 ≤ ((1 + T) + 3 * C_g * T * (1 + T) + 3 * K * B₂ ^ 2) * (δ : ℝ) := by positivity
    linarith
  have ht1 : (1 + (δ : ℝ) +
      3 * (1 + T) * finAvg (fun i : Fin (N + 1) ↦ K * (δ : ℝ) * (h i x) ^ 2)) * (Δ v x) ^ 2 ≤
      (1 + L₁ * (δ : ℝ)) * heatSemigroupApply δ (fun y ↦ (Δ w y) ^ 2) x :=
    (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hΔv (by dsimp only [L₁]; positivity))
  have ht2 : ((1 + T) * (δ : ℝ) +
      3 * T * (1 + T) * finAvg (fun i : Fin (N + 1) ↦ K * (δ : ℝ) * (h i x) ^ 2) +
      12 * K * (δ : ℝ) * B₁ ^ 2) * ‖fderiv ℝ v x‖ ^ 4 ≤
      L₂ * (δ : ℝ) * heatSemigroupApply δ (fun y ↦ ‖fderiv ℝ w y‖ ^ 4) x :=
    (mul_le_mul_of_nonneg_right hc2 (by positivity)).trans
      (mul_le_mul_of_nonneg_left hgv (by dsimp only [L₂]; positivity))
  have ht3 : 3 * K * (δ : ℝ) * B₂ ^ 2 * (v x) ^ 2 ≤
      L₂ * (δ : ℝ) * heatSemigroupApply δ (fun y ↦ (w y) ^ 2) x :=
    (mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hv2 (by dsimp only [L₂]; positivity))
  linarith

/-- Discrete Gronwall step helper: if `a_{k+1} ≤ (1 + α δ) a_k + B δ` with `α, B, δ ≥ 0`,
then `a_k ≤ (a_0 + B) exp((α + 1) k δ)`. -/
private lemma gronwall_step_exp {α B δ A₀ : ℝ} {k : ℕ}
    (hα : 0 ≤ α) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hA₀ : 0 ≤ A₀) :
    (1 + α * δ) * ((A₀ + B) * Real.exp ((α + 1) * (k : ℝ) * δ)) + B * δ ≤
      (A₀ + B) * Real.exp ((α + 1) * ((k + 1 : ℕ) : ℝ) * δ) := by
  have hexp_ge1 : 1 ≤ Real.exp ((α + 1) * (k : ℝ) * δ) :=
    Real.one_le_exp (by positivity)
  have hB_le : B ≤ (A₀ + B) * Real.exp ((α + 1) * (k : ℝ) * δ) := by nlinarith
  have h1 : (1 + α * δ) * ((A₀ + B) * Real.exp ((α + 1) * (k : ℝ) * δ)) + B * δ ≤
      (1 + (α + 1) * δ) * ((A₀ + B) * Real.exp ((α + 1) * (k : ℝ) * δ)) := by
    have := mul_le_mul_of_nonneg_right hB_le hδ
    linarith
  have h2 := Real.add_one_le_exp ((α + 1) * δ)
  refine h1.trans ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq ?_)
  rw [Nat.cast_add, Nat.cast_one]
  have : (α + 1) * ((k : ℝ) + 1) * δ = (α + 1) * δ + (α + 1) * (k : ℝ) * δ := by ring
  rw [this, Real.exp_add]; ring

/-- Uniform Gronwall `L⁴` gradient bound for `dualIterate` over `k * δ ≤ T`. -/
theorem finAvg_norm_fderiv_dualIterate_pow4_le {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g B₁ T M M₁ : ℝ} (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    (hB₁_nn : 0 ≤ B₁) (hB₁ : ∀ i x, ‖fderiv ℝ (h i) x‖ ≤ B₁)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    (hδT : (δ : ℝ) ≤ T)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedC2 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hM : ∀ x, |u x| ≤ M) (hM₁ : ∀ x, ‖fderiv ℝ u x‖ ≤ M₁) :
    ∀ (k : ℕ), (k : ℝ) * (δ : ℝ) ≤ T → ∀ x,
      finAvg (fun ξ : Fin k → ModeStep N ↦ ‖fderiv ℝ (dualIterate N h δ u k ξ) x‖ ^ 4) ≤
        (M₁ ^ 4 + (6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2 +
            8 * ((N + 1 : ℕ) : ℝ) ^ 2 * B₁ ^ 4 * T) *
          (M ^ 4 * Real.exp (7 * C_g * T))) *
          Real.exp (((20 * C_g + 6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2) + 1) * (k : ℝ) * (δ : ℝ)) := by
  set K : ℝ := ((N + 1 : ℕ) : ℝ)
  set C₁ : ℝ := 20 * C_g + 6 * K * B₁ ^ 2
  set C₂ : ℝ := 6 * K * B₁ ^ 2 + 8 * K ^ 2 * B₁ ^ 4 * T
  set A₄ : ℝ := M ^ 4 * Real.exp (7 * C_g * T)
  have hCg_nn : 0 ≤ C_g := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i 0)).trans (hsum_sq 0)
  have hT_nn : 0 ≤ T := δ.coe_nonneg.trans hδT
  have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁, K]; positivity
  have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂, K]; positivity
  have hA₄_nn : 0 ≤ A₄ := by dsimp only [A₄]; positivity
  intro k
  induction k with
  | zero =>
    intro _ x
    simp only [dualIterate_zero, finAvg_const, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
      mul_one]
    have : ‖fderiv ℝ u x‖ ^ 4 ≤ M₁ ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (hM₁ x) 4
    linarith [mul_nonneg hC₂_nn hA₄_nn]
  | succ k ih =>
    intro hkT x
    have hkT' : (k : ℝ) * (δ : ℝ) ≤ T := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith [δ.coe_nonneg]
    rw [finAvg_fin_succ]
    have hreg := dualIterate_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall hu hu_nn k
    have hcomm : finAvg (fun ξ₀ : ModeStep N ↦ finAvg (fun ξ' : Fin k → ModeStep N ↦
          ‖fderiv ℝ (dualIterate N h δ u (k + 1) (Fin.cons ξ₀ ξ')) x‖ ^ 4)) =
        finAvg (fun ξ' : Fin k → ModeStep N ↦ finAvg (fun ξ₀ : ModeStep N ↦
          ‖fderiv ℝ (dualStep N h δ ξ₀ (dualIterate N h δ u k ξ')) x‖ ^ 4)) := by
      simp_rw [dualIterate_succ, Fin.cons_zero, Fin.tail_cons]
      exact finAvg_comm _
    rw [hcomm]
    have hstep := fun ξ' : Fin k → ModeStep N ↦
      finAvg_norm_fderiv_dualStep_pow4_le hh_c2 hsum_sq hB₁_nn hB₁ hsmall hδT
        (hreg ξ').2 (hreg ξ').1 x
    refine (finAvg_mono hstep).trans ?_
    rw [finAvg_add, finAvg_const_mul, finAvg_const_mul]
    rw [finAvg_heatSemigroupApply (f := fun ξ' y ↦ ‖fderiv ℝ (dualIterate N h δ u k ξ') y‖ ^ 4)
      (fun ξ' ↦ ((hreg ξ').2.1.continuous_fderiv (by norm_num)).norm.measurable.pow_const 4)
      (fun ξ' ↦ by
        obtain ⟨B, hB⟩ := (hreg ξ').2.2.2.1
        exact ⟨B ^ 4, fun y ↦ by
          rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 4⟩)]
    rw [finAvg_heatSemigroupApply (f := fun ξ' y ↦ (dualIterate N h δ u k ξ' y) ^ 4)
      (fun ξ' ↦ (hreg ξ').2.measurable.pow_const 4)
      (fun ξ' ↦ by
        obtain ⟨B, hB⟩ := (hreg ξ').2.2.1
        exact ⟨B ^ 4, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 4⟩)]
    have h1 : heatSemigroupApply δ (fun y ↦
        finAvg (fun ξ' : Fin k → ModeStep N ↦ ‖fderiv ℝ (dualIterate N h δ u k ξ') y‖ ^ 4)) x ≤
        (M₁ ^ 4 + C₂ * A₄) * Real.exp ((C₁ + 1) * (k : ℝ) * (δ : ℝ)) := by
      have hm : Measurable (fun y ↦ finAvg (fun ξ' : Fin k → ModeStep N ↦
          ‖fderiv ℝ (dualIterate N h δ u k ξ') y‖ ^ 4)) :=
        measurable_finAvg fun ξ' ↦
          ((hreg ξ').2.1.continuous_fderiv (by norm_num)).norm.measurable.pow_const 4
      exact (heatSemigroupApply_mono hm
        ⟨_, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ by positivity)]; exact ih hkT' y⟩
        measurable_const ⟨_, fun _ ↦ le_abs_self _⟩ (ih hkT') δ x).trans_eq
        (heatSemigroupApply_const δ _ x)
    have hp4_k : ∀ y, finAvg (fun ξ' : Fin k → ModeStep N ↦
        (dualIterate N h δ u k ξ' y) ^ 4) ≤ A₄ := fun y ↦
      (finAvg_dualIterate_pow4_le hh_c2 hsum_sq hsmall hu hu_nn hM k y).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hCg_nn])) (by positivity))
    have h2 : heatSemigroupApply δ (fun y ↦
        finAvg (fun ξ' : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ' y) ^ 4)) x ≤ A₄ := by
      have hm : Measurable (fun y ↦ finAvg (fun ξ' : Fin k → ModeStep N ↦
          (dualIterate N h δ u k ξ' y) ^ 4)) :=
        measurable_finAvg fun ξ' ↦ (hreg ξ').2.measurable.pow_const 4
      exact (heatSemigroupApply_mono hm
        ⟨_, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ by positivity)]; exact hp4_k y⟩
        measurable_const ⟨_, fun _ ↦ le_abs_self _⟩ hp4_k δ x).trans_eq
        (heatSemigroupApply_const δ _ x)
    have h3 : (1 + C₁ * (δ : ℝ)) * heatSemigroupApply δ (fun y ↦
        finAvg (fun ξ' : Fin k → ModeStep N ↦ ‖fderiv ℝ (dualIterate N h δ u k ξ') y‖ ^ 4)) x +
        C₂ * (δ : ℝ) * heatSemigroupApply δ (fun y ↦
        finAvg (fun ξ' : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ' y) ^ 4)) x ≤
        (1 + C₁ * (δ : ℝ)) * ((M₁ ^ 4 + C₂ * A₄) * Real.exp ((C₁ + 1) * (k : ℝ) * (δ : ℝ))) +
          (C₂ * A₄) * (δ : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left h1 (a := 1 + C₁ * (δ : ℝ)) (by positivity)
      have hb := mul_le_mul_of_nonneg_left h2 (a := C₂ * (δ : ℝ)) (by positivity)
      linarith
    exact h3.trans (gronwall_step_exp hC₁_nn (mul_nonneg hC₂_nn hA₄_nn) δ.coe_nonneg
      (by positivity))

/-- Uniform Gronwall `L²` Laplacian bound for `dualIterate` over `k * δ ≤ T`. -/
theorem finAvg_sq_laplacian_dualIterate_le {N : ℕ}
    {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g B₁ B₂ T M M₁ M₂ : ℝ} (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    (hB₁_nn : 0 ≤ B₁) (hB₁ : ∀ i x, ‖fderiv ℝ (h i) x‖ ≤ B₁)
    (hB₂ : ∀ i x, |Δ (h i) x| ≤ B₂)
    {δ : ℝ≥0} (hsmall : ((N + 1 : ℕ) : ℝ) * (δ : ℝ) * C_g ≤ 1 / 4)
    (hδT : (δ : ℝ) ≤ T)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsBoundedC2 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hM : ∀ x, |u x| ≤ M) (hM₁ : ∀ x, ‖fderiv ℝ u x‖ ≤ M₁) (hM₂ : ∀ x, |Δ u x| ≤ M₂) :
    ∀ (k : ℕ), (k : ℝ) * (δ : ℝ) ≤ T → ∀ x,
      finAvg (fun ξ : Fin k → ModeStep N ↦ (Δ (dualIterate N h δ u k ξ) x) ^ 2) ≤
        (M₂ ^ 2 +
          ((1 + T) + 3 * C_g * T * (1 + T) +
            12 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2 + 3 * ((N + 1 : ℕ) : ℝ) * B₂ ^ 2) *
          ((M₁ ^ 4 + (6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2 +
              8 * ((N + 1 : ℕ) : ℝ) ^ 2 * B₁ ^ 4 * T) *
            (M ^ 4 * Real.exp (7 * C_g * T))) *
            Real.exp (((20 * C_g + 6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2) + 1) * T) +
            M ^ 2 * Real.exp (C_g * T) + 1)) *
          Real.exp (((1 + 3 * C_g * (1 + T)) + 1) * (k : ℝ) * (δ : ℝ)) := by
  set K : ℝ := ((N + 1 : ℕ) : ℝ)
  set C₁ : ℝ := 20 * C_g + 6 * K * B₁ ^ 2
  set C₂ : ℝ := 6 * K * B₁ ^ 2 + 8 * K ^ 2 * B₁ ^ 4 * T
  set A₂ : ℝ := M ^ 2 * Real.exp (C_g * T)
  set A₄ : ℝ := M ^ 4 * Real.exp (7 * C_g * T)
  set G₄ : ℝ := (M₁ ^ 4 + C₂ * A₄) * Real.exp ((C₁ + 1) * T)
  set L₁ : ℝ := 1 + 3 * C_g * (1 + T)
  set L₂ : ℝ := (1 + T) + 3 * C_g * T * (1 + T) + 12 * K * B₁ ^ 2 + 3 * K * B₂ ^ 2
  have hCg_nn : 0 ≤ C_g := (Finset.sum_nonneg fun i _ ↦ sq_nonneg (h i 0)).trans (hsum_sq 0)
  have hT_nn : 0 ≤ T := δ.coe_nonneg.trans hδT
  have hL₁_nn : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  have hL₂_nn : 0 ≤ L₂ := by dsimp only [L₂, K]; positivity
  have hG₄_nn : 0 ≤ G₄ := by dsimp only [G₄, C₂, A₄, K]; positivity
  have hA₂_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  intro k
  induction k with
  | zero =>
    intro _ x
    simp only [dualIterate_zero, finAvg_const, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
      mul_one]
    have : (Δ u x) ^ 2 ≤ M₂ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM₂ x) 2
    nlinarith [mul_nonneg hL₂_nn (show 0 ≤ G₄ + A₂ + 1 by positivity)]
  | succ k ih =>
    intro hkT x
    have hkT' : (k : ℝ) * (δ : ℝ) ≤ T := by
      have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      nlinarith [δ.coe_nonneg]
    rw [finAvg_fin_succ]
    have hreg := dualIterate_nonneg_and_isBoundedC2 hh_c2 hsum_sq hsmall hu hu_nn k
    have hcomm : finAvg (fun ξ₀ : ModeStep N ↦ finAvg (fun ξ' : Fin k → ModeStep N ↦
          (Δ (dualIterate N h δ u (k + 1) (Fin.cons ξ₀ ξ')) x) ^ 2)) =
        finAvg (fun ξ' : Fin k → ModeStep N ↦ finAvg (fun ξ₀ : ModeStep N ↦
          (Δ (dualStep N h δ ξ₀ (dualIterate N h δ u k ξ')) x) ^ 2)) := by
      simp_rw [dualIterate_succ, Fin.cons_zero, Fin.tail_cons]
      exact finAvg_comm _
    rw [hcomm]
    have hstep := fun ξ' : Fin k → ModeStep N ↦
      finAvg_sq_laplacian_dualStep_le hh_c2 hsum_sq hB₁ hB₂ hsmall hδT
        (hreg ξ').2 (hreg ξ').1 x
    refine (finAvg_mono hstep).trans ?_
    rw [finAvg_add, finAvg_const_mul, finAvg_const_mul, finAvg_add, finAvg_add, finAvg_const]
    rw [finAvg_heatSemigroupApply (f := fun ξ' y ↦ (Δ (dualIterate N h δ u k ξ') y) ^ 2)
      (fun ξ' ↦ (hreg ξ').2.1.continuous_laplacian.measurable.pow_const 2)
      (fun ξ' ↦ by
        obtain ⟨B, hB⟩ := (hreg ξ').2.2.2.2
        exact ⟨B ^ 2, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2⟩)]
    rw [finAvg_heatSemigroupApply (f := fun ξ' y ↦ ‖fderiv ℝ (dualIterate N h δ u k ξ') y‖ ^ 4)
      (fun ξ' ↦ ((hreg ξ').2.1.continuous_fderiv (by norm_num)).norm.measurable.pow_const 4)
      (fun ξ' ↦ by
        obtain ⟨B, hB⟩ := (hreg ξ').2.2.2.1
        exact ⟨B ^ 4, fun y ↦ by
          rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB y) 4⟩)]
    rw [finAvg_heatSemigroupApply (f := fun ξ' y ↦ (dualIterate N h δ u k ξ' y) ^ 2)
      (fun ξ' ↦ (hreg ξ').2.measurable.pow_const 2)
      (fun ξ' ↦ by
        obtain ⟨B, hB⟩ := (hreg ξ').2.2.1
        exact ⟨B ^ 2, fun y ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2⟩)]
    have h1 : heatSemigroupApply δ (fun y ↦
        finAvg (fun ξ' : Fin k → ModeStep N ↦ (Δ (dualIterate N h δ u k ξ') y) ^ 2)) x ≤
        (M₂ ^ 2 + L₂ * (G₄ + A₂ + 1)) * Real.exp ((L₁ + 1) * (k : ℝ) * (δ : ℝ)) := by
      have hm : Measurable (fun y ↦ finAvg (fun ξ' : Fin k → ModeStep N ↦
          (Δ (dualIterate N h δ u k ξ') y) ^ 2)) :=
        measurable_finAvg fun ξ' ↦ (hreg ξ').2.1.continuous_laplacian.measurable.pow_const 2
      exact (heatSemigroupApply_mono hm
        ⟨_, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact ih hkT' y⟩
        measurable_const ⟨_, fun _ ↦ le_abs_self _⟩ (ih hkT') δ x).trans_eq
        (heatSemigroupApply_const δ _ x)
    have hg_k : ∀ y, finAvg (fun ξ' : Fin k → ModeStep N ↦
        ‖fderiv ℝ (dualIterate N h δ u k ξ') y‖ ^ 4) ≤ G₄ := fun y ↦ by
      have hexp : ((20 * C_g + 6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2) + 1) * (k : ℝ) * (δ : ℝ) ≤
          ((20 * C_g + 6 * ((N + 1 : ℕ) : ℝ) * B₁ ^ 2) + 1) * T := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hkT' (by positivity)
      exact (finAvg_norm_fderiv_dualIterate_pow4_le hh_c2 hsum_sq hB₁_nn hB₁ hsmall hδT hu hu_nn
        hM hM₁ k hkT' y).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))
    have h2 : heatSemigroupApply δ (fun y ↦
        finAvg (fun ξ' : Fin k → ModeStep N ↦ ‖fderiv ℝ (dualIterate N h δ u k ξ') y‖ ^ 4)) x ≤
        G₄ := by
      have hm : Measurable (fun y ↦ finAvg (fun ξ' : Fin k → ModeStep N ↦
          ‖fderiv ℝ (dualIterate N h δ u k ξ') y‖ ^ 4)) :=
        measurable_finAvg fun ξ' ↦
          ((hreg ξ').2.1.continuous_fderiv (by norm_num)).norm.measurable.pow_const 4
      exact (heatSemigroupApply_mono hm
        ⟨_, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ by positivity)]; exact hg_k y⟩
        measurable_const ⟨_, fun _ ↦ le_abs_self _⟩ hg_k δ x).trans_eq
        (heatSemigroupApply_const δ _ x)
    have hv2_k : ∀ y, finAvg (fun ξ' : Fin k → ModeStep N ↦
        (dualIterate N h δ u k ξ' y) ^ 2) ≤ A₂ := fun y ↦
      (finAvg_dualIterate_sq_le hh_c2 hsum_sq hsmall hu hu_nn hM k y).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hCg_nn])) (sq_nonneg M))
    have h3 : heatSemigroupApply δ (fun y ↦
        finAvg (fun ξ' : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ' y) ^ 2)) x ≤ A₂ := by
      have hm : Measurable (fun y ↦ finAvg (fun ξ' : Fin k → ModeStep N ↦
          (dualIterate N h δ u k ξ' y) ^ 2)) :=
        measurable_finAvg fun ξ' ↦ (hreg ξ').2.measurable.pow_const 2
      exact (heatSemigroupApply_mono hm
        ⟨_, fun y ↦ by rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hv2_k y⟩
        measurable_const ⟨_, fun _ ↦ le_abs_self _⟩ hv2_k δ x).trans_eq
        (heatSemigroupApply_const δ _ x)
    have h4 : (1 + L₁ * (δ : ℝ)) * heatSemigroupApply δ (fun y ↦
          finAvg (fun ξ' : Fin k → ModeStep N ↦ (Δ (dualIterate N h δ u k ξ') y) ^ 2)) x +
        L₂ * (δ : ℝ) * (heatSemigroupApply δ (fun y ↦
          finAvg (fun ξ' : Fin k → ModeStep N ↦ ‖fderiv ℝ (dualIterate N h δ u k ξ') y‖ ^ 4)) x +
          heatSemigroupApply δ (fun y ↦
            finAvg (fun ξ' : Fin k → ModeStep N ↦ (dualIterate N h δ u k ξ' y) ^ 2)) x + 1) ≤
        (1 + L₁ * (δ : ℝ)) *
          ((M₂ ^ 2 + L₂ * (G₄ + A₂ + 1)) * Real.exp ((L₁ + 1) * (k : ℝ) * (δ : ℝ))) +
          (L₂ * (G₄ + A₂ + 1)) * (δ : ℝ) := by
      have ha := mul_le_mul_of_nonneg_left h1 (a := 1 + L₁ * (δ : ℝ)) (by positivity)
      have hb := mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add h2 h3) 1)
        (a := L₂ * (δ : ℝ)) (by positivity)
      linarith
    exact h4.trans (gronwall_step_exp hL₁_nn (mul_nonneg hL₂_nn (by positivity)) δ.coe_nonneg
      (sq_nonneg M₂))

end DerivativeGronwallBounds

end ProbabilityTheory
