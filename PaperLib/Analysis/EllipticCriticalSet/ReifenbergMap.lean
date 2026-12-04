module

public import PaperLib.Analysis.EllipticCriticalSet.PlaneTilt
public import PaperLib.Analysis.EllipticCriticalSet.ReifenbergPartition
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Single-Scale Reifenberg Gluing Map and Local Section Propagation

This file defines the single-scale Reifenberg gluing map `reifenbergStep` built from the
normal-frame affine projections in `PlaneTilt.lean` and the `C¹` partition of unity in
`ReifenbergPartition.lean`, and proves its four core estimates:

1. Displacement and normal-distance contraction on the interior plateau
   (`reifenbergStep_displacement_le`, `reifenbergStep_normal_dist_le`).
2. Unified **Pythagorean squashing** and one-scale **angle reset**
   (`reifenbergStep_pythagorean_bounds`, `reifenbergStep_bilip_step`).
3. Interior operator-norm and derivative-Lipschitz control
   (`reifenbergStep_fderiv_lip_on_interior`).
4. Local surjectivity / graph-section propagation via the Banach fixed-point theorem
   (`exists_section_of_approx_deriv`).
-/

open scoped InnerProductSpace BigOperators Topology
open Metric Set Filter PaperLib.Analysis.EllipticCriticalSet

public section

/-- Single-scale Reifenberg gluing map projecting onto affine `k`-planes `(p z, w z)` via the
partition of unity `pouWeight Z (5 * r) (6 * r)`. -/
noncomputable def reifenbergStep {d k : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y + ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y • (affinePlaneProj (p z) (w z) y - y)

private noncomputable def reifenbergStepDeriv {d k : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ _ +
    ∑ z ∈ Z, ((pouWeightDeriv Z (5 * r) (6 * r) z y).smulRight
        (affinePlaneProj (p z) (w z) y - y) -
      pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z))

theorem reifenbergStep_eq_self {d k : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hr : 0 < r) (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ∀ z ∈ Z, 6 * r ≤ ‖y - z‖) :
    reifenbergStep Z r p w y = y := by
  unfold reifenbergStep
  have h0 : ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y •
      (affinePlaneProj (p z) (w z) y - y) = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rw [pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) (hy z hz), zero_smul]
  rw [h0, add_zero]

private lemma hasFDerivAt_reifenbergStep {d k : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (_hr : 0 < r) (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (reifenbergStep Z r p w) (reifenbergStepDeriv Z r p w y) y := by
  unfold reifenbergStep reifenbergStepDeriv
  refine (hasFDerivAt_id y).add (HasFDerivAt.fun_sum fun z _ ↦ ?_)
  have hdisp : HasFDerivAt (fun x ↦ affinePlaneProj (p z) (w z) x - x)
      (-normalProjCLM (w z)) y := by
    have h1 : HasFDerivAt (fun x ↦ -(normalProjCLM (w z) (x - p z)))
        (-normalProjCLM (w z)) y := by
      have h := ((normalProjCLM (w z)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const (p z))).neg
      exact h.congr_fderiv (by ext v; simp)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [affinePlaneProj_apply]
    abel
  have hsmul := (hasFDerivAt_pouWeight Z (5 * r) (6 * r) z y).smul hdisp
  refine hsmul.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
    smul_neg]
  abel

theorem differentiableAt_reifenbergStep {d k : ℕ} (Z : Finset (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (reifenbergStep Z r p w) y :=
  (hasFDerivAt_reifenbergStep Z hr p w y).differentiableAt

theorem fderiv_reifenbergStep_eq_id {d k : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hr : 0 < r) (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ∀ z ∈ Z, 6 * r ≤ ‖y - z‖) :
    fderiv ℝ (reifenbergStep Z r p w) y = ContinuousLinearMap.id ℝ _ := by
  rw [(hasFDerivAt_reifenbergStep Z hr p w y).fderiv]
  unfold reifenbergStepDeriv
  have h0 : ∑ z ∈ Z, ((pouWeightDeriv Z (5 * r) (6 * r) z y).smulRight
        (affinePlaneProj (p z) (w z) y - y) -
      pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z)) = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rw [pouWeightDeriv_eq_zero_of_ge Z (by positivity) (by linarith) (hy z hz),
        pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) (hy z hz),
        zero_smul, ContinuousLinearMap.zero_smulRight, sub_self]
  rw [h0, add_zero]

theorem reifenbergStep_displacement_le {d k : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hr : 0 < r) {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    {z₀ y : EuclideanSpace ℝ (Fin d)} (hy : ‖y - z₀‖ < 6 * r)
    {η D : ℝ} (hη : 0 ≤ η) (hD : 0 ≤ D)
    (hplane : ∀ z ∈ Z, ‖z - z₀‖ < 12 * r →
      ‖affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y‖ ≤ η * r)
    (hdist : ‖normalProjCLM (w z₀) (y - p z₀)‖ ≤ D * r) :
    ‖reifenbergStep Z r p w y - y‖ ≤ (η + D) * r := by
  unfold reifenbergStep
  rw [add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z ∈ Z, ‖pouWeight Z (5 * r) (6 * r) z y • (affinePlaneProj (p z) (w z) y - y)‖
      ≤ ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y * ((η + D) * r) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        by_cases hfar : 6 * r ≤ ‖y - z‖
        · rw [pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) hfar,
            zero_smul, norm_zero, zero_mul]
        · push Not at hfar
          have hclose : ‖z - z₀‖ < 12 * r := by
            calc ‖z - z₀‖ = ‖(y - z₀) - (y - z)‖ := by congr 1; abel
              _ ≤ ‖y - z₀‖ + ‖y - z‖ := norm_sub_le _ _
              _ < 6 * r + 6 * r := add_lt_add hy hfar
              _ = 12 * r := by ring
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (pouWeight_nonneg Z (5 * r) (6 * r) z y)]
          refine mul_le_mul_of_nonneg_left ?_ (pouWeight_nonneg Z (5 * r) (6 * r) z y)
          have hrew : affinePlaneProj (p z) (w z) y - y =
              (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y) -
                normalProjCLM (w z₀) (y - p z₀) := by
            simp only [affinePlaneProj_apply]; abel
          rw [hrew]
          calc ‖(affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y) -
                  normalProjCLM (w z₀) (y - p z₀)‖
              ≤ ‖affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y‖ +
                  ‖normalProjCLM (w z₀) (y - p z₀)‖ := norm_sub_le _ _
            _ ≤ η * r + D * r := add_le_add (hplane z hz hclose) hdist
            _ = (η + D) * r := by ring
    _ = (∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y) * ((η + D) * r) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ((η + D) * r) :=
        mul_le_mul_of_nonneg_right (sum_pouWeight_le_one Z (5 * r) (6 * r) y) (by positivity)
    _ = (η + D) * r := one_mul _

theorem reifenbergStep_normal_dist_le {d k : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hr : 0 < r) {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    {z₀ y : EuclideanSpace ℝ (Fin d)} (hz₀ : z₀ ∈ Z) (hw₀ : Orthonormal ℝ (w z₀))
    (hy : ‖y - z₀‖ ≤ 5 * r) {η : ℝ} (_hη : 0 ≤ η)
    (hplane : ∀ z ∈ Z, ‖z - z₀‖ < 12 * r →
      ‖affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y‖ ≤ η * r) :
    ‖normalProjCLM (w z₀) (reifenbergStep Z r p w y - p z₀)‖ ≤ η * r := by
  have hsum1 : ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y = 1 :=
    sum_pouWeight_eq_one_of_mem (by positivity) (by linarith) hz₀ hy
  have hrew : reifenbergStep Z r p w y - affinePlaneProj (p z₀) (w z₀) y =
      ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y •
        (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y) := by
    unfold reifenbergStep
    have h1 : ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y •
          (affinePlaneProj (p z) (w z) y - y) =
        (∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y •
          (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)) +
        (∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y) •
          (affinePlaneProj (p z₀) (w z₀) y - y) := by
      rw [Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← smul_add]; congr 1; abel
    rw [h1, hsum1, one_smul]; abel
  have hnorm_eq : normalProjCLM (w z₀) (reifenbergStep Z r p w y - p z₀) =
      normalProjCLM (w z₀) (reifenbergStep Z r p w y - affinePlaneProj (p z₀) (w z₀) y) := by
    have : reifenbergStep Z r p w y - p z₀ =
        (reifenbergStep Z r p w y - affinePlaneProj (p z₀) (w z₀) y) +
          (affinePlaneProj (p z₀) (w z₀) y - p z₀) := by abel
    rw [this, map_add, normalProjCLM_affinePlaneProj_sub (p z₀) hw₀, add_zero]
  rw [hnorm_eq]
  refine (norm_normalProjCLM_le hw₀ _).trans ?_
  rw [hrew]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ z ∈ Z, ‖pouWeight Z (5 * r) (6 * r) z y •
          (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)‖
      ≤ ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y * (η * r) := by
        refine Finset.sum_le_sum fun z hz ↦ ?_
        by_cases hfar : 6 * r ≤ ‖y - z‖
        · rw [pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) hfar,
            zero_smul, norm_zero, zero_mul]
        · push Not at hfar
          have hclose : ‖z - z₀‖ < 12 * r := by
            calc ‖z - z₀‖ = ‖(y - z₀) - (y - z)‖ := by congr 1; abel
              _ ≤ ‖y - z₀‖ + ‖y - z‖ := norm_sub_le _ _
              _ < 5 * r + 6 * r := add_lt_add_of_le_of_lt hy hfar
              _ < 12 * r := by linarith
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (pouWeight_nonneg Z (5 * r) (6 * r) z y)]
          exact mul_le_mul_of_nonneg_left (hplane z hz hclose)
            (pouWeight_nonneg Z (5 * r) (6 * r) z y)
    _ = (∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y) * (η * r) := (Finset.sum_mul _ _ _).symm
    _ = η * r := by rw [hsum1, one_mul]

/-- Dimensional constant in the Pythagorean squashing and reset bounds. -/
noncomputable def reifenbergDerivConst (d : ℕ) : ℝ := 40 * (15 : ℝ) ^ (2 * d)

theorem reifenbergDerivConst_pos (d : ℕ) : 0 < reifenbergDerivConst d := by
  unfold reifenbergDerivConst; positivity

theorem reifenbergDerivConst_eq (d : ℕ) :
    reifenbergDerivConst d = 40 * (15 : ℝ) ^ (2 * d) := by rfl

private lemma five_six_deriv_coef_le (d : ℕ) {r : ℝ} (hr : 0 < r) :
    9 * (2 * (6 * r) / r + 1) ^ d * (6 * r) / ((6 * r) ^ 2 - (5 * r) ^ 2) ≤
      6 * (15 : ℝ) ^ d / r := by
  have h13 : 2 * (6 * r) / r + 1 = 13 := by field_simp [hr.ne']; ring
  have hpow : (13 : ℝ) ^ d ≤ (15 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have hpow_nn : (0 : ℝ) ≤ (13 : ℝ) ^ d := by positivity
  calc 9 * (2 * (6 * r) / r + 1) ^ d * (6 * r) / ((6 * r) ^ 2 - (5 * r) ^ 2)
      = (54 / 11 : ℝ) * (13 : ℝ) ^ d / r := by rw [h13]; field_simp [hr.ne']; ring
    _ ≤ 6 * (15 : ℝ) ^ d / r := by
        gcongr
        norm_num

private lemma norm_pouWeightDeriv_five_six_le {d : ℕ}
    {Z : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    (z y : EuclideanSpace ℝ (Fin d)) :
    ‖pouWeightDeriv Z (5 * r) (6 * r) z y‖ ≤ 6 * (15 : ℝ) ^ d / r :=
  (norm_pouWeightDeriv_le hr (by positivity : (0 : ℝ) ≤ 5 * r) (by linarith) hsep z y).trans
    (five_six_deriv_coef_le d hr)

private lemma pouWeight_five_six_lip {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hr : 0 < r) (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    (z y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    |pouWeight Z (5 * r) (6 * r) z y₁ - pouWeight Z (5 * r) (6 * r) z y₂| ≤
      6 * (15 : ℝ) ^ d / r * ‖y₁ - y₂‖ :=
  (pouWeight_lip hr (by positivity : (0 : ℝ) ≤ 5 * r) (by linarith) hsep z y₁ y₂).trans
    (mul_le_mul_of_nonneg_right (five_six_deriv_coef_le d hr) (norm_nonneg _))

private lemma pouWeightDeriv_five_six_lip {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} (hr : 0 < r) (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    (z y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖pouWeightDeriv Z (5 * r) (6 * r) z y₁ - pouWeightDeriv Z (5 * r) (6 * r) z y₂‖ ≤
      100 * (15 : ℝ) ^ (2 * d) / r ^ 2 * ‖y₁ - y₂‖ := by
  have h := pouWeightDeriv_lip hr (by positivity : (0 : ℝ) ≤ 5 * r) (by linarith : 5 * r < 6 * r)
    hsep z y₁ y₂
  have h13 : 2 * (6 * r) / r + 1 = 13 := by field_simp [hr.ne']; ring
  have hpow : (13 : ℝ) ^ (2 * d) ≤ (15 : ℝ) ^ (2 * d) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * d)
  have hpow_nn : (0 : ℝ) ≤ (13 : ℝ) ^ (2 * d) := by positivity
  have hcoef :
      279 * (2 * (6 * r) / r + 1) ^ (2 * d) * (6 * r) ^ 2 /
          ((6 * r) ^ 2 - (5 * r) ^ 2) ^ 2 ≤
        100 * (15 : ℝ) ^ (2 * d) / r ^ 2 := by
    calc 279 * (2 * (6 * r) / r + 1) ^ (2 * d) * (6 * r) ^ 2 /
            ((6 * r) ^ 2 - (5 * r) ^ 2) ^ 2
        = (10044 / 121 : ℝ) * (13 : ℝ) ^ (2 * d) / r ^ 2 := by
          rw [h13]; field_simp [hr.ne']; ring
      _ ≤ 100 * (15 : ℝ) ^ (2 * d) / r ^ 2 := by
          gcongr
          norm_num
  exact h.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

private lemma active_filter_card_le {d : ℕ} {Z : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hr : 0 < r) (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    (y : EuclideanSpace ℝ (Fin d)) :
    ((Z.filter (fun z ↦ ‖y - z‖ < 6 * r)).card : ℝ) ≤ (15 : ℝ) ^ d := by
  have h := card_separated_in_ball_le (y := y) hr (by positivity : (0 : ℝ) ≤ 6 * r)
    (fun z₁ hz₁ z₂ hz₂ hne ↦ hsep z₁ (Finset.mem_of_mem_filter _ hz₁)
      z₂ (Finset.mem_of_mem_filter _ hz₂) hne)
    (fun z hz ↦ (Finset.mem_filter.mp hz).2)
  have h13 : 2 * (6 * r) / r + 1 = 13 := by field_simp [hr.ne']; ring
  rw [h13] at h
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) d)

private lemma sum_pouWeightDeriv_eq_zero_of_lt {d : ℕ}
    {Z : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r)
    {z₀ y : EuclideanSpace ℝ (Fin d)} (hz₀ : z₀ ∈ Z) (hy : ‖y - z₀‖ < 5 * r) :
    ∑ z ∈ Z.filter (fun z ↦ ‖y - z‖ < 6 * r), pouWeightDeriv Z (5 * r) (6 * r) z y = 0 := by
  have hev : (fun x ↦ ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z x) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
    have hmem : ball z₀ (5 * r) ∈ 𝓝 y :=
      Metric.isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm])
    filter_upwards [hmem] with x hx
    rw [mem_ball, dist_eq_norm] at hx
    exact sum_pouWeight_eq_one_of_mem (by positivity) (by linarith) hz₀ hx.le
  have hfd : HasFDerivAt (fun x ↦ ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z x)
      (∑ z ∈ Z, pouWeightDeriv Z (5 * r) (6 * r) z y) y :=
    HasFDerivAt.fun_sum fun z _ ↦ hasFDerivAt_pouWeight Z (5 * r) (6 * r) z y
  have h0 : ∑ z ∈ Z, pouWeightDeriv Z (5 * r) (6 * r) z y = 0 := by
    rw [← hfd.fderiv, hev.fderiv_eq]; exact fderiv_const_apply (1 : ℝ)
  have hfilt : ∑ z ∈ Z.filter (fun z ↦ ‖y - z‖ < 6 * r), pouWeightDeriv Z (5 * r) (6 * r) z y =
      ∑ z ∈ Z, pouWeightDeriv Z (5 * r) (6 * r) z y := by
    refine Finset.sum_subset (Finset.filter_subset _ Z) fun z hzZ hzA ↦ ?_
    have hge : 6 * r ≤ ‖y - z‖ := by
      by_contra hlt; push Not at hlt; exact hzA (Finset.mem_filter.mpr ⟨hzZ, hlt⟩)
    exact pouWeightDeriv_eq_zero_of_ge Z (by positivity) (by linarith) hge
  rw [hfilt, h0]

/-- **Unified Pythagorean Squashing & Angle Reset**: at any point `y ∈ ball z₀ (6 r)`
(interior `‖y - z₀‖ < 5 r` or boundary `5 r ≤ ‖y - z₀‖ < 6 r`), the derivative of
`reifenbergStep` has quadratic parallel distortion, linear perpendicular control, and exact
angle reset on `ball z₀ (5 r)`. -/
theorem reifenbergStep_pythagorean_bounds {d k : ℕ}
    {Z : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hr : 0 < r) (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw : ∀ z ∈ Z, Orthonormal ℝ (w z))
    {z₀ y : EuclideanSpace ℝ (Fin d)} (hz₀ : z₀ ∈ Z) (hy : ‖y - z₀‖ < 6 * r)
    {β αd αv : ℝ} (hβ : 0 ≤ β) (hαd : 0 ≤ αd) (hαv : 0 ≤ αv)
    (hangle : ∀ z ∈ Z, ‖z - z₀‖ < 12 * r →
      ‖tangentProjCLM (w z) - tangentProjCLM (w z₀)‖ ≤ β)
    (hplane : ∀ z ∈ Z, ‖z - z₀‖ < 12 * r →
      ‖affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y‖ ≤ β * r)
    (hdist : ‖normalProjCLM (w z₀) (y - p z₀)‖ ≤ αd * r)
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖normalProjCLM (w z₀) v‖ ≤ αv * ‖v‖) :
    let v' := fderiv ℝ (reifenbergStep Z r p w) y v
    let C := reifenbergDerivConst d
    ‖tangentProjCLM (w z₀) (v' - v)‖ ≤ C * β * (β + αd + αv) * ‖v‖ ∧
    ‖normalProjCLM (w z₀) v'‖ ≤ C * (β + αd + αv) * ‖v‖ ∧
    (‖y - z₀‖ < 5 * r → ‖normalProjCLM (w z₀) v'‖ ≤ C * β * ‖v‖) := by
  have hw₀ : Orthonormal ℝ (w z₀) := hw z₀ hz₀
  let A := Z.filter (fun z ↦ ‖y - z‖ < 6 * r)
  have hA_card : (A.card : ℝ) ≤ (15 : ℝ) ^ d := active_filter_card_le hr hsep y
  have hA_close : ∀ z ∈ A, ‖z - z₀‖ < 12 * r := fun z hz ↦ by
    have hlt := (Finset.mem_filter.mp hz).2
    calc ‖z - z₀‖ = ‖(y - z₀) - (y - z)‖ := by congr 1; abel
      _ ≤ ‖y - z₀‖ + ‖y - z‖ := norm_sub_le _ _
      _ < 6 * r + 6 * r := add_lt_add hy hlt
      _ = 12 * r := by ring
  have hD_eq : fderiv ℝ (reifenbergStep Z r p w) y v - v =
      (∑ z ∈ A, (pouWeightDeriv Z (5 * r) (6 * r) z y v) •
        (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)) +
      (∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v) •
        (-normalProjCLM (w z₀) (y - p z₀)) -
      ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v := by
    rw [(hasFDerivAt_reifenbergStep Z hr p w y).fderiv]
    unfold reifenbergStepDeriv
    simp only [add_apply, ContinuousLinearMap.id_apply, add_sub_cancel_left,
      FunLike.coe_sum, Finset.sum_apply, sub_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply]
    have hsub : ∑ z ∈ Z, (pouWeightDeriv Z (5 * r) (6 * r) z y v •
            (affinePlaneProj (p z) (w z) y - y) -
          pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v) =
        ∑ z ∈ A, (pouWeightDeriv Z (5 * r) (6 * r) z y v •
            (affinePlaneProj (p z) (w z) y - y) -
          pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ Z) fun z hzZ hzA ↦ ?_
      have hge : 6 * r ≤ ‖y - z‖ := by
        by_contra hlt; push Not at hlt; exact hzA (Finset.mem_filter.mpr ⟨hzZ, hlt⟩)
      rw [pouWeightDeriv_eq_zero_of_ge Z (by positivity) (by linarith) hge,
        pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) hge]
      simp
    rw [hsub, Finset.sum_sub_distrib, Finset.sum_smul, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← smul_add]
    congr 1
    simp only [affinePlaneProj_apply]; abel
  have hnormal_wz_v :
      ∀ z ∈ A, ‖normalProjCLM (w z) v‖ ≤ (β + αv) * ‖v‖ := fun z hz ↦ by
    have hzZ := Finset.mem_of_mem_filter _ hz
    have hclose := hA_close z hz
    have hrew : normalProjCLM (w z) v =
        (normalProjCLM (w z) - normalProjCLM (w z₀)) v + normalProjCLM (w z₀) v := by
      simp
    rw [hrew]
    calc ‖(normalProjCLM (w z) - normalProjCLM (w z₀)) v + normalProjCLM (w z₀) v‖
        ≤ ‖(normalProjCLM (w z) - normalProjCLM (w z₀)) v‖ +
            ‖normalProjCLM (w z₀) v‖ := norm_add_le _ _
      _ ≤ ‖normalProjCLM (w z) - normalProjCLM (w z₀)‖ * ‖v‖ + αv * ‖v‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) hv
      _ = ‖tangentProjCLM (w z) - tangentProjCLM (w z₀)‖ * ‖v‖ + αv * ‖v‖ := by
          rw [norm_normalProjCLM_sub_eq]
      _ ≤ β * ‖v‖ + αv * ‖v‖ := by gcongr; exact hangle z hzZ hclose
      _ = (β + αv) * ‖v‖ := by ring
  have h15 : (1 : ℝ) ≤ (15 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hpow2 : (15 : ℝ) ^ d * (15 : ℝ) ^ d = (15 : ℝ) ^ (2 * d) := by rw [two_mul, pow_add]
  have hpow2_ge : (1 : ℝ) ≤ (15 : ℝ) ^ (2 * d) := by rw [← hpow2]; nlinarith
  have hpar : ‖tangentProjCLM (w z₀) (fderiv ℝ (reifenbergStep Z r p w) y v - v)‖ ≤
      reifenbergDerivConst d * β * (β + αd + αv) * ‖v‖ := by
    rw [hD_eq, map_sub, map_add, map_smul, map_neg, tangentProjCLM_normalProjCLM hw₀, neg_zero,
      smul_zero, add_zero, map_sum, map_sum]
    have hT1 : ‖∑ z ∈ A, tangentProjCLM (w z₀) (pouWeightDeriv Z (5 * r) (6 * r) z y v •
          (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y))‖ ≤
        6 * (15 : ℝ) ^ (2 * d) * β * (β + αd) * ‖v‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ z ∈ A, ‖tangentProjCLM (w z₀) (pouWeightDeriv Z (5 * r) (6 * r) z y v •
              (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y))‖
          ≤ ∑ _z ∈ A, (6 * (15 : ℝ) ^ d * β * (β + αd) * ‖v‖) := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            have hzZ := Finset.mem_of_mem_filter _ hz
            have hclose := hA_close z hz
            rw [map_smul, norm_smul, Real.norm_eq_abs]
            have htd : ‖tangentProjCLM (w z₀)
                (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)‖ ≤
                β * (β + αd) * r := by
              have hrew : affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y =
                  normalProjCLM (w z₀) (y - p z₀) - normalProjCLM (w z) (y - p z) := by
                simp only [affinePlaneProj_apply]; abel
              rw [hrew, map_sub, tangentProjCLM_normalProjCLM hw₀, zero_sub, norm_neg]
              have hdist_z : ‖normalProjCLM (w z) (y - p z)‖ ≤ (β + αd) * r := by
                have h2 : normalProjCLM (w z) (y - p z) =
                    normalProjCLM (w z₀) (y - p z₀) -
                      (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y) := by
                  simp only [affinePlaneProj_apply]; abel
                rw [h2]
                calc ‖normalProjCLM (w z₀) (y - p z₀) -
                        (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)‖
                    ≤ ‖normalProjCLM (w z₀) (y - p z₀)‖ +
                        ‖affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y‖ :=
                      norm_sub_le _ _
                  _ ≤ αd * r + β * r := add_le_add hdist (hplane z hzZ hclose)
                  _ = (β + αd) * r := by ring
              calc ‖tangentProjCLM (w z₀) (normalProjCLM (w z) (y - p z))‖
                  ≤ ‖tangentProjCLM (w z) - tangentProjCLM (w z₀)‖ *
                      ‖normalProjCLM (w z) (y - p z)‖ :=
                    norm_tangentProjCLM_normalProjCLM_le hw₀ (hw z hzZ) _
                _ ≤ β * ((β + αd) * r) :=
                    mul_le_mul (hangle z hzZ hclose) hdist_z (norm_nonneg _) hβ
                _ = β * (β + αd) * r := by ring
            have hdphi : |pouWeightDeriv Z (5 * r) (6 * r) z y v| ≤
                6 * (15 : ℝ) ^ d / r * ‖v‖ :=
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right
                  (norm_pouWeightDeriv_five_six_le hr hsep z y) (norm_nonneg v))
            calc |pouWeightDeriv Z (5 * r) (6 * r) z y v| * ‖tangentProjCLM (w z₀) _‖
                ≤ (6 * (15 : ℝ) ^ d / r * ‖v‖) * (β * (β + αd) * r) :=
                  mul_le_mul hdphi htd (norm_nonneg _) (by positivity)
              _ = 6 * (15 : ℝ) ^ d * β * (β + αd) * ‖v‖ := by field_simp [hr.ne']
        _ = (A.card : ℝ) * (6 * (15 : ℝ) ^ d * β * (β + αd) * ‖v‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (15 : ℝ) ^ d * (6 * (15 : ℝ) ^ d * β * (β + αd) * ‖v‖) := by gcongr
        _ = 6 * (15 : ℝ) ^ (2 * d) * β * (β + αd) * ‖v‖ := by rw [← hpow2]; ring
    have hT2 :
        ‖∑ z ∈ A, tangentProjCLM (w z₀)
          (pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v)‖ ≤
        β * (β + αv) * ‖v‖ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ z ∈ A, ‖tangentProjCLM (w z₀)
              (pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v)‖
          ≤ ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y * (β * (β + αv) * ‖v‖) := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            have hzZ := Finset.mem_of_mem_filter _ hz
            have hclose := hA_close z hz
            rw [map_smul, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (pouWeight_nonneg Z (5 * r) (6 * r) z y)]
            refine mul_le_mul_of_nonneg_left ?_ (pouWeight_nonneg Z (5 * r) (6 * r) z y)
            calc ‖tangentProjCLM (w z₀) (normalProjCLM (w z) v)‖
                ≤ ‖tangentProjCLM (w z) - tangentProjCLM (w z₀)‖ *
                    ‖normalProjCLM (w z) v‖ :=
                  norm_tangentProjCLM_normalProjCLM_le hw₀ (hw z hzZ) v
              _ ≤ β * ((β + αv) * ‖v‖) :=
                  mul_le_mul (hangle z hzZ hclose) (hnormal_wz_v z hz) (norm_nonneg _) hβ
              _ = β * (β + αv) * ‖v‖ := by ring
        _ = (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y) * (β * (β + αv) * ‖v‖) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (β * (β + αv) * ‖v‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Z)
              (fun z _ _ ↦ pouWeight_nonneg Z (5 * r) (6 * r) z y)).trans
              (sum_pouWeight_le_one Z (5 * r) (6 * r) y)
        _ = β * (β + αv) * ‖v‖ := one_mul _
    unfold reifenbergDerivConst
    have hT2_scale :
        β * (β + αv) * ‖v‖ ≤ (15 : ℝ) ^ (2 * d) * β * (β + αv) * ‖v‖ := by
      have hnn : 0 ≤ β * (β + αv) * ‖v‖ :=
        mul_nonneg (mul_nonneg hβ (add_nonneg hβ hαv)) (norm_nonneg v)
      nlinarith
    calc ‖(∑ z ∈ A, tangentProjCLM (w z₀) (pouWeightDeriv Z (5 * r) (6 * r) z y v •
            (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y))) -
          ∑ z ∈ A, tangentProjCLM (w z₀)
            (pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v)‖
        ≤ 6 * (15 : ℝ) ^ (2 * d) * β * (β + αd) * ‖v‖ + β * (β + αv) * ‖v‖ :=
          (norm_sub_le _ _).trans (add_le_add hT1 hT2)
      _ ≤ 6 * (15 : ℝ) ^ (2 * d) * β * (β + αd) * ‖v‖ +
            (15 : ℝ) ^ (2 * d) * β * (β + αv) * ‖v‖ := add_le_add le_rfl hT2_scale
      _ ≤ 40 * (15 : ℝ) ^ (2 * d) * β * (β + αd + αv) * ‖v‖ := by
          have h1 : 0 ≤ (15 : ℝ) ^ (2 * d) * β * β * ‖v‖ := by positivity
          have h2 : 0 ≤ (15 : ℝ) ^ (2 * d) * β * αd * ‖v‖ := by positivity
          have h3 : 0 ≤ (15 : ℝ) ^ (2 * d) * β * αv * ‖v‖ := by positivity
          linarith
  have hB1_norm : ‖∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v •
        (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)‖ ≤
      6 * (15 : ℝ) ^ (2 * d) * β * ‖v‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z ∈ A, ‖pouWeightDeriv Z (5 * r) (6 * r) z y v •
            (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)‖
        ≤ ∑ _z ∈ A, (6 * (15 : ℝ) ^ d * β * ‖v‖) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzZ := Finset.mem_of_mem_filter _ hz
          rw [norm_smul, Real.norm_eq_abs]
          have hdphi : |pouWeightDeriv Z (5 * r) (6 * r) z y v| ≤
              6 * (15 : ℝ) ^ d / r * ‖v‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right
                (norm_pouWeightDeriv_five_six_le hr hsep z y) (norm_nonneg v))
          calc |pouWeightDeriv Z (5 * r) (6 * r) z y v| *
                ‖affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y‖
              ≤ (6 * (15 : ℝ) ^ d / r * ‖v‖) * (β * r) :=
                mul_le_mul hdphi (hplane z hzZ (hA_close z hz)) (norm_nonneg _) (by positivity)
            _ = 6 * (15 : ℝ) ^ d * β * ‖v‖ := by field_simp [hr.ne']
      _ = (A.card : ℝ) * (6 * (15 : ℝ) ^ d * β * ‖v‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (15 : ℝ) ^ d * (6 * (15 : ℝ) ^ d * β * ‖v‖) := by gcongr
      _ = 6 * (15 : ℝ) ^ (2 * d) * β * ‖v‖ := by rw [← hpow2]; ring
  have hB2_norm :
      ‖(∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v) •
          (-normalProjCLM (w z₀) (y - p z₀))‖ ≤
      6 * (15 : ℝ) ^ (2 * d) * αd * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_neg]
    have hsum_d :
        |∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v| ≤
          6 * (15 : ℝ) ^ (2 * d) / r * ‖v‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ z ∈ A, |pouWeightDeriv Z (5 * r) (6 * r) z y v|
          ≤ ∑ _z ∈ A, (6 * (15 : ℝ) ^ d / r * ‖v‖) :=
            Finset.sum_le_sum fun z _ ↦
              (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right
                  (norm_pouWeightDeriv_five_six_le hr hsep z y) (norm_nonneg v))
        _ = (A.card : ℝ) * (6 * (15 : ℝ) ^ d / r * ‖v‖) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (15 : ℝ) ^ d * (6 * (15 : ℝ) ^ d / r * ‖v‖) := by gcongr
        _ = 6 * (15 : ℝ) ^ (2 * d) / r * ‖v‖ := by rw [← hpow2]; ring
    calc |∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v| *
          ‖normalProjCLM (w z₀) (y - p z₀)‖
        ≤ (6 * (15 : ℝ) ^ (2 * d) / r * ‖v‖) * (αd * r) :=
          mul_le_mul hsum_d hdist (norm_nonneg _) (by positivity)
      _ = 6 * (15 : ℝ) ^ (2 * d) * αd * ‖v‖ := by field_simp [hr.ne']
  have hperp : ‖normalProjCLM (w z₀) (fderiv ℝ (reifenbergStep Z r p w) y v)‖ ≤
      reifenbergDerivConst d * (β + αd + αv) * ‖v‖ := by
    have hv'_eq : fderiv ℝ (reifenbergStep Z r p w) y v =
        v + (fderiv ℝ (reifenbergStep Z r p w) y v - v) := by abel
    rw [hv'_eq, hD_eq, map_add, map_sub, map_add]
    have hN3 :
        ‖normalProjCLM (w z₀) (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y •
          normalProjCLM (w z) v)‖ ≤ (β + αv) * ‖v‖ := by
      refine (norm_normalProjCLM_le hw₀ _).trans ((norm_sum_le _ _).trans ?_)
      calc ∑ z ∈ A, ‖pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v‖
          ≤ ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y * ((β + αv) * ‖v‖) := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (pouWeight_nonneg Z (5 * r) (6 * r) z y)]
            exact mul_le_mul_of_nonneg_left (hnormal_wz_v z hz)
              (pouWeight_nonneg Z (5 * r) (6 * r) z y)
        _ = (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y) * ((β + αv) * ‖v‖) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * ((β + αv) * ‖v‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Z)
              (fun z _ _ ↦ pouWeight_nonneg Z (5 * r) (6 * r) z y)).trans
              (sum_pouWeight_le_one Z (5 * r) (6 * r) y)
        _ = (β + αv) * ‖v‖ := one_mul _
    unfold reifenbergDerivConst
    calc ‖normalProjCLM (w z₀) v + (normalProjCLM (w z₀) _ + normalProjCLM (w z₀) _ -
            normalProjCLM (w z₀) _)‖
        ≤ ‖normalProjCLM (w z₀) v‖ +
            ‖normalProjCLM (w z₀) _ + normalProjCLM (w z₀) _ -
              normalProjCLM (w z₀) _‖ := norm_add_le _ _
      _ ≤ αv * ‖v‖ + (‖normalProjCLM (w z₀) (∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v •
            (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y))‖ +
          ‖normalProjCLM (w z₀) ((∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v) •
            (-normalProjCLM (w z₀) (y - p z₀)))‖ +
          ‖normalProjCLM (w z₀)
            (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v)‖) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ αv * ‖v‖ +
            (6 * (15 : ℝ) ^ (2 * d) * β * ‖v‖ + 6 * (15 : ℝ) ^ (2 * d) * αd * ‖v‖ +
              (β + αv) * ‖v‖) := by
          gcongr
          · exact (norm_normalProjCLM_le hw₀ _).trans hB1_norm
          · exact (norm_normalProjCLM_le hw₀ _).trans hB2_norm
      _ ≤ 40 * (15 : ℝ) ^ (2 * d) * (β + αd + αv) * ‖v‖ := by
          nlinarith [mul_nonneg hβ (norm_nonneg v), mul_nonneg hαd (norm_nonneg v),
            mul_nonneg hαv (norm_nonneg v)]
  refine ⟨hpar, hperp, fun hy5 ↦ ?_⟩
  have hsum1 : ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y = 1 := by
    have hfilt : ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y =
        ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y := by
      refine Finset.sum_subset (Finset.filter_subset _ Z) fun z hzZ hzA ↦ ?_
      have hge : 6 * r ≤ ‖y - z‖ := by
        by_contra hlt; push Not at hlt; exact hzA (Finset.mem_filter.mpr ⟨hzZ, hlt⟩)
      exact pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) hge
    rw [hfilt]; exact sum_pouWeight_eq_one_of_mem (by positivity) (by linarith) hz₀ hy5.le
  have hsum_d0 : ∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v = 0 := by
    have h0 := sum_pouWeightDeriv_eq_zero_of_lt hr hz₀ hy5
    have h := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ f v) h0
    simpa only [FunLike.coe_sum, Finset.sum_apply, zero_apply]
      using h
  have hv'_int : fderiv ℝ (reifenbergStep Z r p w) y v =
      (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • tangentProjCLM (w z) v) +
        ∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v •
          (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y) := by
    have h1 : fderiv ℝ (reifenbergStep Z r p w) y v =
        v + (fderiv ℝ (reifenbergStep Z r p w) y v - v) := by abel
    rw [h1, hD_eq, hsum_d0, zero_smul, add_zero]
    have hv_sum : v = ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • v := by
      rw [← Finset.sum_smul, hsum1, one_smul]
    have hsub : (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • v) -
        ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v =
        ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • tangentProjCLM (w z) v := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← smul_sub, tangentProjCLM_apply]
    conv_lhs => arg 1; rw [hv_sum]
    calc (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • v) +
            ((∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v •
              (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)) -
              ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v)
        = ((∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • v) -
            ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v) +
            ∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v •
              (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y) := by abel
      _ = _ := by rw [hsub]
  rw [hv'_int, map_add]
  have hN_tan :
      ‖normalProjCLM (w z₀)
        (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • tangentProjCLM (w z) v)‖ ≤
      β * ‖v‖ := by
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z ∈ A, ‖normalProjCLM (w z₀)
            (pouWeight Z (5 * r) (6 * r) z y • tangentProjCLM (w z) v)‖
        ≤ ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y * (β * ‖v‖) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzZ := Finset.mem_of_mem_filter _ hz
          rw [map_smul, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (pouWeight_nonneg Z (5 * r) (6 * r) z y)]
          refine mul_le_mul_of_nonneg_left ?_ (pouWeight_nonneg Z (5 * r) (6 * r) z y)
          have hrew : normalProjCLM (w z₀) (tangentProjCLM (w z) v) =
              normalProjCLM (w z₀) ((tangentProjCLM (w z) - tangentProjCLM (w z₀)) v) := by
            rw [sub_apply, map_sub, normalProjCLM_tangentProjCLM hw₀, sub_zero]
          rw [hrew]
          calc ‖normalProjCLM (w z₀) ((tangentProjCLM (w z) - tangentProjCLM (w z₀)) v)‖
              ≤ ‖(tangentProjCLM (w z) - tangentProjCLM (w z₀)) v‖ :=
                norm_normalProjCLM_le hw₀ _
            _ ≤ ‖tangentProjCLM (w z) - tangentProjCLM (w z₀)‖ * ‖v‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ β * ‖v‖ :=
                mul_le_mul_of_nonneg_right (hangle z hzZ (hA_close z hz)) (norm_nonneg v)
      _ = (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y) * (β * ‖v‖) := (Finset.sum_mul _ _ _).symm
      _ = β * ‖v‖ := by rw [hsum1, one_mul]
  unfold reifenbergDerivConst
  calc ‖normalProjCLM (w z₀)
          (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • tangentProjCLM (w z) v) +
          normalProjCLM (w z₀) (∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v •
            (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y))‖
      ≤ β * ‖v‖ + 6 * (15 : ℝ) ^ (2 * d) * β * ‖v‖ :=
        (norm_add_le _ _).trans (add_le_add hN_tan ((norm_normalProjCLM_le hw₀ _).trans hB1_norm))
    _ ≤ 40 * (15 : ℝ) ^ (2 * d) * β * ‖v‖ := by nlinarith [mul_nonneg hβ (norm_nonneg v)]

/-- Quadratic bi-Lipschitz corollary of `reifenbergStep_pythagorean_bounds`. -/
theorem reifenbergStep_bilip_step {d k : ℕ} {w₀ : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw₀ : Orthonormal ℝ w₀) {v v' : EuclideanSpace ℝ (Fin d)} {η₁ η₂ αv : ℝ}
    (hη₁ : 0 ≤ η₁) (_hη₂ : 0 ≤ η₂) (hαv : 0 ≤ αv) (hαv1 : αv ≤ 1)
    (hv : ‖normalProjCLM w₀ v‖ ≤ αv * ‖v‖)
    (hpar : ‖tangentProjCLM w₀ (v' - v)‖ ≤ η₁ * ‖v‖)
    (hperp : ‖normalProjCLM w₀ v'‖ ≤ η₂ * ‖v‖) :
    (1 - (η₁ + αv ^ 2)) * ‖v‖ ≤ ‖v'‖ ∧
    ‖v'‖ ≤ (1 + (η₁ + η₂ ^ 2)) * ‖v‖ := by
  have htan_v_le : ‖tangentProjCLM w₀ v‖ ≤ ‖v‖ := norm_tangentProjCLM_le hw₀ v
  have htan_v_ge : (1 - αv ^ 2) * ‖v‖ ≤ ‖tangentProjCLM w₀ v‖ := by
    have hpyth := norm_sq_eq_tangent_add_normal hw₀ v
    have hnorm_sq : ‖normalProjCLM w₀ v‖ ^ 2 ≤ αv ^ 2 * ‖v‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hv 2
      rwa [mul_pow] at this
    have hge_sq : (1 - αv ^ 2) * ‖v‖ ^ 2 ≤ ‖tangentProjCLM w₀ v‖ ^ 2 := by linarith
    have h1m : 0 ≤ 1 - αv ^ 2 := by nlinarith
    have hsq_le : ((1 - αv ^ 2) * ‖v‖) ^ 2 ≤ (1 - αv ^ 2) * ‖v‖ ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg (tangentProjCLM w₀ v), mul_nonneg h1m (norm_nonneg v)]
  have htan_v'_ge :
      ‖tangentProjCLM w₀ v‖ - η₁ * ‖v‖ ≤ ‖tangentProjCLM w₀ v'‖ := by
    have htri : ‖tangentProjCLM w₀ v‖ ≤
        ‖tangentProjCLM w₀ v'‖ + ‖tangentProjCLM w₀ (v' - v)‖ := by
      have : tangentProjCLM w₀ v = tangentProjCLM w₀ v' - tangentProjCLM w₀ (v' - v) := by
        rw [map_sub]; abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    linarith
  have htan_v'_le : ‖tangentProjCLM w₀ v'‖ ≤ (1 + η₁) * ‖v‖ := by
    have htri : ‖tangentProjCLM w₀ v'‖ ≤
        ‖tangentProjCLM w₀ v‖ + ‖tangentProjCLM w₀ (v' - v)‖ := by
      have : tangentProjCLM w₀ v' = tangentProjCLM w₀ v + tangentProjCLM w₀ (v' - v) := by
        rw [map_sub]; abel
      conv_lhs => rw [this]
      exact norm_add_le _ _
    linarith
  constructor
  · calc (1 - (η₁ + αv ^ 2)) * ‖v‖
        = (1 - αv ^ 2) * ‖v‖ - η₁ * ‖v‖ := by ring
      _ ≤ ‖tangentProjCLM w₀ v‖ - η₁ * ‖v‖ := by linarith
      _ ≤ ‖tangentProjCLM w₀ v'‖ := htan_v'_ge
      _ ≤ ‖v'‖ := norm_tangentProjCLM_le hw₀ v'
  · have hpyth' := norm_sq_eq_tangent_add_normal hw₀ v'
    have hsq1 : ‖tangentProjCLM w₀ v'‖ ^ 2 ≤ ((1 + η₁) * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htan_v'_le 2
    have hsq2 : ‖normalProjCLM w₀ v'‖ ^ 2 ≤ (η₂ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hperp 2
    have hsq_tot : ‖v'‖ ^ 2 ≤ ((1 + (η₁ + η₂ ^ 2)) * ‖v‖) ^ 2 := by
      have h1 : (1 + η₁) ^ 2 + η₂ ^ 2 ≤ (1 + (η₁ + η₂ ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg η₂]
      rw [mul_pow] at hsq1 hsq2 ⊢
      nlinarith [sq_nonneg ‖v‖]
    have hnn : 0 ≤ (1 + (η₁ + η₂ ^ 2)) * ‖v‖ := by positivity
    nlinarith [norm_nonneg v']

/-- Operator-norm and derivative-Lipschitz bounds for `reifenbergStep` on the interior ball
`ball z₀ (5 r)` where `pouSum ≡ 1`. -/
theorem reifenbergStep_fderiv_lip_on_interior {d k : ℕ}
    {Z : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → r ≤ ‖z₁ - z₂‖)
    {p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d) → Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    {z₀ : EuclideanSpace ℝ (Fin d)} (hz₀ : z₀ ∈ Z) (hw₀ : Orthonormal ℝ (w z₀))
    {β : ℝ} (hβ : 0 ≤ β)
    (hangle : ∀ z ∈ Z, ‖z - z₀‖ < 12 * r →
      ‖tangentProjCLM (w z) - tangentProjCLM (w z₀)‖ ≤ β)
    (hplane : ∀ z ∈ Z, ‖z - z₀‖ < 12 * r → ∀ y ∈ ball z₀ (5 * r),
      ‖affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y‖ ≤ β * r) :
    (∀ y ∈ ball z₀ (5 * r),
      ‖fderiv ℝ (reifenbergStep Z r p w) y‖ ≤ 1 + 8 * (15 : ℝ) ^ (2 * d) * β) ∧
    (∀ y₁ ∈ ball z₀ (5 * r), ∀ y₂ ∈ ball z₀ (5 * r),
      ‖fderiv ℝ (reifenbergStep Z r p w) y₁ - fderiv ℝ (reifenbergStep Z r p w) y₂‖ ≤
        200 * (15 : ℝ) ^ (3 * d) * β / r * ‖y₁ - y₂‖) := by
  have h15 : (1 : ℝ) ≤ (15 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hpow2 : (15 : ℝ) ^ d * (15 : ℝ) ^ d = (15 : ℝ) ^ (2 * d) := by rw [two_mul, pow_add]
  have hpow3 : (15 : ℝ) ^ d * (15 : ℝ) ^ (2 * d) = (15 : ℝ) ^ (3 * d) := by
    rw [show 3 * d = d + 2 * d by omega, pow_add]
  have hfderiv_int : ∀ y ∈ ball z₀ (5 * r),
      fderiv ℝ (reifenbergStep Z r p w) y =
        tangentProjCLM (w z₀) +
        ∑ z ∈ Z.filter (fun z ↦ ‖y - z‖ < 6 * r),
          (pouWeight Z (5 * r) (6 * r) z y • (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
            (pouWeightDeriv Z (5 * r) (6 * r) z y).smulRight
              (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)) := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    let A := Z.filter (fun z ↦ ‖y - z‖ < 6 * r)
    have hsum1 : ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y = 1 := by
      have hfilt : ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y =
          ∑ z ∈ Z, pouWeight Z (5 * r) (6 * r) z y := by
        refine Finset.sum_subset (Finset.filter_subset _ Z) fun z hzZ hzA ↦ ?_
        have hge : 6 * r ≤ ‖y - z‖ := by
          by_contra hlt; push Not at hlt; exact hzA (Finset.mem_filter.mpr ⟨hzZ, hlt⟩)
        exact pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) hge
      rw [hfilt]; exact sum_pouWeight_eq_one_of_mem (by positivity) (by linarith) hz₀ hy.le
    have hsum_d0 : ∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y = 0 :=
      sum_pouWeightDeriv_eq_zero_of_lt hr hz₀ hy
    rw [(hasFDerivAt_reifenbergStep Z hr p w y).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    unfold reifenbergStepDeriv
    simp only [add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum,
      Finset.sum_apply, sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
    have hfilt : ∑ z ∈ Z, (pouWeightDeriv Z (5 * r) (6 * r) z y v •
            (affinePlaneProj (p z) (w z) y - y) -
          pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v) =
        ∑ z ∈ A, (pouWeightDeriv Z (5 * r) (6 * r) z y v •
            (affinePlaneProj (p z) (w z) y - y) -
          pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ Z) fun z hzZ hzA ↦ ?_
      have hge : 6 * r ≤ ‖y - z‖ := by
        by_contra hlt; push Not at hlt; exact hzA (Finset.mem_filter.mpr ⟨hzZ, hlt⟩)
      rw [pouWeightDeriv_eq_zero_of_ge Z (by positivity) (by linarith) hge,
        pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) hge]
      simp
    rw [hfilt]
    have hd0v : ∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v = 0 := by
      have h := congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ f v) hsum_d0
      simpa only [FunLike.coe_sum, Finset.sum_apply,
        zero_apply] using h
    have hv_eq : v = ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • v := by
      rw [← Finset.sum_smul, hsum1, one_smul]
    have htan0 : tangentProjCLM (w z₀) v =
        ∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • tangentProjCLM (w z₀) v := by
      rw [← Finset.sum_smul, hsum1, one_smul]
    have hzero : (∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v) •
        (affinePlaneProj (p z₀) (w z₀) y - y) = 0 := by
      rw [hd0v, zero_smul]
    calc v + ∑ z ∈ A, (pouWeightDeriv Z (5 * r) (6 * r) z y v •
            (affinePlaneProj (p z) (w z) y - y) -
          pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v)
        = (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • v) +
            ∑ z ∈ A, (pouWeightDeriv Z (5 * r) (6 * r) z y v •
                (affinePlaneProj (p z) (w z) y - y) -
              pouWeight Z (5 * r) (6 * r) z y • normalProjCLM (w z) v) -
            (∑ z ∈ A, pouWeightDeriv Z (5 * r) (6 * r) z y v) •
              (affinePlaneProj (p z₀) (w z₀) y - y) := by
          conv_lhs => arg 1; rw [hv_eq]
          rw [hzero, sub_zero]
      _ = ∑ z ∈ A, (pouWeight Z (5 * r) (6 * r) z y • tangentProjCLM (w z) v +
            pouWeightDeriv Z (5 * r) (6 * r) z y v •
              (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          simp only [tangentProjCLM_apply, smul_sub]
          abel
      _ = (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y • tangentProjCLM (w z₀) v) +
            ∑ z ∈ A, (pouWeight Z (5 * r) (6 * r) z y •
                (tangentProjCLM (w z) v - tangentProjCLM (w z₀) v) +
              pouWeightDeriv Z (5 * r) (6 * r) z y v •
                (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          simp only [smul_sub]
          abel
      _ = tangentProjCLM (w z₀) v + _ := by rw [← htan0]
  have hdiff : ∀ y ∈ ball z₀ (5 * r),
      ‖fderiv ℝ (reifenbergStep Z r p w) y - tangentProjCLM (w z₀)‖ ≤
        8 * (15 : ℝ) ^ (2 * d) * β := fun y hy ↦ by
    rw [hfderiv_int y hy, add_sub_cancel_left]
    let A := Z.filter (fun z ↦ ‖y - z‖ < 6 * r)
    have hA_card : (A.card : ℝ) ≤ (15 : ℝ) ^ d := active_filter_card_le hr hsep y
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z ∈ A, ‖pouWeight Z (5 * r) (6 * r) z y •
              (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
            (pouWeightDeriv Z (5 * r) (6 * r) z y).smulRight
              (affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y)‖
        ≤ ∑ z ∈ A, (pouWeight Z (5 * r) (6 * r) z y * β + 6 * (15 : ℝ) ^ d * β) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzZ := Finset.mem_of_mem_filter _ hz
          have hy5 : ‖y - z₀‖ < 5 * r := by rwa [mem_ball, dist_eq_norm] at hy
          have hclose : ‖z - z₀‖ < 12 * r := by
            calc ‖z - z₀‖ = ‖(y - z₀) - (y - z)‖ := by congr 1; abel
              _ ≤ ‖y - z₀‖ + ‖y - z‖ := norm_sub_le _ _
              _ < 5 * r + 6 * r := add_lt_add hy5 (Finset.mem_filter.mp hz).2
              _ < 12 * r := by linarith
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (pouWeight_nonneg Z (5 * r) (6 * r) z y)]
            exact mul_le_mul_of_nonneg_left (hangle z hzZ hclose)
              (pouWeight_nonneg Z (5 * r) (6 * r) z y)
          · rw [ContinuousLinearMap.norm_smulRight_apply]
            calc ‖pouWeightDeriv Z (5 * r) (6 * r) z y‖ *
                  ‖affinePlaneProj (p z) (w z) y - affinePlaneProj (p z₀) (w z₀) y‖
                ≤ (6 * (15 : ℝ) ^ d / r) * (β * r) :=
                  mul_le_mul (norm_pouWeightDeriv_five_six_le hr hsep z y)
                    (hplane z hzZ hclose y hy) (norm_nonneg _) (by positivity)
              _ = 6 * (15 : ℝ) ^ d * β := by field_simp [hr.ne']
      _ = (∑ z ∈ A, pouWeight Z (5 * r) (6 * r) z y) * β +
            (A.card : ℝ) * (6 * (15 : ℝ) ^ d * β) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * β + (15 : ℝ) ^ d * (6 * (15 : ℝ) ^ d * β) := by
          gcongr
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Z)
            (fun z _ _ ↦ pouWeight_nonneg Z (5 * r) (6 * r) z y)).trans
            (sum_pouWeight_le_one Z (5 * r) (6 * r) y)
      _ ≤ 8 * (15 : ℝ) ^ (2 * d) * β := by
          have h2ge : (1 : ℝ) ≤ (15 : ℝ) ^ (2 * d) := by rw [← hpow2]; nlinarith
          rw [← hpow2]; nlinarith
  have hop : ∀ y ∈ ball z₀ (5 * r),
      ‖fderiv ℝ (reifenbergStep Z r p w) y‖ ≤
        1 + 8 * (15 : ℝ) ^ (2 * d) * β := fun y hy ↦ by
    have htan_norm : ‖tangentProjCLM (w z₀)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul]; exact norm_tangentProjCLM_le hw₀ v
    have hrew : fderiv ℝ (reifenbergStep Z r p w) y =
        tangentProjCLM (w z₀) +
          (fderiv ℝ (reifenbergStep Z r p w) y - tangentProjCLM (w z₀)) := by
      abel
    rw [hrew]
    exact (norm_add_le _ _).trans (add_le_add htan_norm (hdiff y hy))
  refine ⟨hop, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  by_cases hgap : r ≤ ‖y₁ - y₂‖
  · have hpow_le : (15 : ℝ) ^ (2 * d) ≤ (15 : ℝ) ^ (3 * d) := by rw [← hpow3]; nlinarith
    have hrew :
        fderiv ℝ (reifenbergStep Z r p w) y₁ - fderiv ℝ (reifenbergStep Z r p w) y₂ =
        (fderiv ℝ (reifenbergStep Z r p w) y₁ - tangentProjCLM (w z₀)) -
          (fderiv ℝ (reifenbergStep Z r p w) y₂ - tangentProjCLM (w z₀)) := by abel
    rw [hrew]
    calc ‖(fderiv ℝ (reifenbergStep Z r p w) y₁ - tangentProjCLM (w z₀)) -
            (fderiv ℝ (reifenbergStep Z r p w) y₂ - tangentProjCLM (w z₀))‖
        ≤ 8 * (15 : ℝ) ^ (2 * d) * β + 8 * (15 : ℝ) ^ (2 * d) * β :=
          (norm_sub_le _ _).trans (add_le_add (hdiff y₁ hy₁) (hdiff y₂ hy₂))
      _ = 16 * (15 : ℝ) ^ (2 * d) * β / r * r := by field_simp [hr.ne']; ring
      _ ≤ 200 * (15 : ℝ) ^ (3 * d) * β / r * ‖y₁ - y₂‖ := by
          have h1 : 16 * (15 : ℝ) ^ (2 * d) * β / r ≤ 200 * (15 : ℝ) ^ (3 * d) * β / r := by
            gcongr; linarith
          exact mul_le_mul h1 hgap hr.le (by positivity)
  · push Not at hgap
    let A := Z.filter (fun z ↦ ‖y₁ - z‖ < 7 * r)
    have hA_card : (A.card : ℝ) ≤ (15 : ℝ) ^ d := by
      have h := card_separated_in_ball_le (y := y₁) hr (by positivity : (0 : ℝ) ≤ 7 * r)
        (fun z₁ hz₁ z₂ hz₂ hne ↦ hsep z₁ (Finset.mem_of_mem_filter _ hz₁)
          z₂ (Finset.mem_of_mem_filter _ hz₂) hne)
        (fun z hz ↦ (Finset.mem_filter.mp hz).2)
      have h15' : 2 * (7 * r) / r + 1 = 15 := by field_simp [hr.ne']; ring
      rwa [h15'] at h
    have hsub1 : Z.filter (fun z ↦ ‖y₁ - z‖ < 6 * r) ⊆ A := fun z hz ↦
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, by linarith [(Finset.mem_filter.mp hz).2]⟩
    have hsub2 : Z.filter (fun z ↦ ‖y₂ - z‖ < 6 * r) ⊆ A := fun z hz ↦ by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, ?_⟩
      calc ‖y₁ - z‖ = ‖(y₁ - y₂) + (y₂ - z)‖ := by congr 1; abel
        _ ≤ ‖y₁ - y₂‖ + ‖y₂ - z‖ := norm_add_le _ _
        _ < r + 6 * r := add_lt_add hgap (Finset.mem_filter.mp hz).2
        _ = 7 * r := by ring
    have hext1 : ∑ z ∈ Z.filter (fun z ↦ ‖y₁ - z‖ < 6 * r),
          (pouWeight Z (5 * r) (6 * r) z y₁ •
              (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
            (pouWeightDeriv Z (5 * r) (6 * r) z y₁).smulRight
              (affinePlaneProj (p z) (w z) y₁ - affinePlaneProj (p z₀) (w z₀) y₁)) =
        ∑ z ∈ A, (pouWeight Z (5 * r) (6 * r) z y₁ •
            (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
          (pouWeightDeriv Z (5 * r) (6 * r) z y₁).smulRight
            (affinePlaneProj (p z) (w z) y₁ - affinePlaneProj (p z₀) (w z₀) y₁)) := by
      refine Finset.sum_subset hsub1 fun z hzA hnot ↦ ?_
      have hge : 6 * r ≤ ‖y₁ - z‖ := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzA).1, hlt⟩)
      rw [pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) hge,
        pouWeightDeriv_eq_zero_of_ge Z (by positivity) (by linarith) hge]
      simp
    have hext2 : ∑ z ∈ Z.filter (fun z ↦ ‖y₂ - z‖ < 6 * r),
          (pouWeight Z (5 * r) (6 * r) z y₂ •
              (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
            (pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight
              (affinePlaneProj (p z) (w z) y₂ - affinePlaneProj (p z₀) (w z₀) y₂)) =
        ∑ z ∈ A, (pouWeight Z (5 * r) (6 * r) z y₂ •
            (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
          (pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight
            (affinePlaneProj (p z) (w z) y₂ - affinePlaneProj (p z₀) (w z₀) y₂)) := by
      refine Finset.sum_subset hsub2 fun z hzA hnot ↦ ?_
      have hge : 6 * r ≤ ‖y₂ - z‖ := by
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hzA).1, hlt⟩)
      rw [pouWeight_eq_zero_of_le_norm Z (by positivity) (by linarith) hge,
        pouWeightDeriv_eq_zero_of_ge Z (by positivity) (by linarith) hge]
      simp
    rw [hfderiv_int y₁ hy₁, hfderiv_int y₂ hy₂, add_sub_add_left_eq_sub, hext1, hext2,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ z ∈ A,
            ‖(pouWeight Z (5 * r) (6 * r) z y₁ •
                (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
              (pouWeightDeriv Z (5 * r) (6 * r) z y₁).smulRight
                (affinePlaneProj (p z) (w z) y₁ - affinePlaneProj (p z₀) (w z₀) y₁)) -
            (pouWeight Z (5 * r) (6 * r) z y₂ •
                (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
              (pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight
                (affinePlaneProj (p z) (w z) y₂ - affinePlaneProj (p z₀) (w z₀) y₂))‖
        ≤ ∑ _z ∈ A, (200 * (15 : ℝ) ^ (2 * d) * β / r * ‖y₁ - y₂‖) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hzZ := (Finset.mem_filter.mp hz).1
          have hy₁5 : ‖y₁ - z₀‖ < 5 * r := by rwa [mem_ball, dist_eq_norm] at hy₁
          have hclose : ‖z - z₀‖ < 12 * r := by
            calc ‖z - z₀‖ = ‖(y₁ - z₀) - (y₁ - z)‖ := by congr 1; abel
              _ ≤ ‖y₁ - z₀‖ + ‖y₁ - z‖ := norm_sub_le _ _
              _ < 5 * r + 7 * r := add_lt_add hy₁5 (Finset.mem_filter.mp hz).2
              _ = 12 * r := by ring
          let δ₁ := affinePlaneProj (p z) (w z) y₁ - affinePlaneProj (p z₀) (w z₀) y₁
          let δ₂ := affinePlaneProj (p z) (w z) y₂ - affinePlaneProj (p z₀) (w z₀) y₂
          have hδ_diff : ‖δ₁ - δ₂‖ ≤ β * ‖y₁ - y₂‖ := by
            have hrew :
                δ₁ - δ₂ = (tangentProjCLM (w z) - tangentProjCLM (w z₀)) (y₁ - y₂) := by
              dsimp only [δ₁, δ₂]
              rw [sub_apply, ← affinePlaneProj_sub_eq (p z), ← affinePlaneProj_sub_eq (p z₀)]
              abel
            rw [hrew]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hangle z hzZ hclose) (norm_nonneg _))
          have hsplit : (pouWeight Z (5 * r) (6 * r) z y₁ •
                  (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
                (pouWeightDeriv Z (5 * r) (6 * r) z y₁).smulRight δ₁) -
              (pouWeight Z (5 * r) (6 * r) z y₂ •
                  (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
                (pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight δ₂) =
              (pouWeight Z (5 * r) (6 * r) z y₁ - pouWeight Z (5 * r) (6 * r) z y₂) •
                (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
              ((pouWeightDeriv Z (5 * r) (6 * r) z y₁ -
                  pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight δ₁ +
                (pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight (δ₁ - δ₂)) := by
            apply ContinuousLinearMap.ext
            intro v
            simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
              sub_smul, smul_sub]
            abel
          change ‖(pouWeight Z (5 * r) (6 * r) z y₁ •
                  (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
                (pouWeightDeriv Z (5 * r) (6 * r) z y₁).smulRight δ₁) -
              (pouWeight Z (5 * r) (6 * r) z y₂ •
                  (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
                (pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight δ₂)‖ ≤ _
          rw [hsplit]
          have h1 : ‖(pouWeight Z (5 * r) (6 * r) z y₁ - pouWeight Z (5 * r) (6 * r) z y₂) •
              (tangentProjCLM (w z) - tangentProjCLM (w z₀))‖ ≤
              6 * (15 : ℝ) ^ d * β / r * ‖y₁ - y₂‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            calc |pouWeight Z (5 * r) (6 * r) z y₁ - pouWeight Z (5 * r) (6 * r) z y₂| *
                  ‖tangentProjCLM (w z) - tangentProjCLM (w z₀)‖
                ≤ (6 * (15 : ℝ) ^ d / r * ‖y₁ - y₂‖) * β :=
                  mul_le_mul (pouWeight_five_six_lip hr hsep z y₁ y₂)
                    (hangle z hzZ hclose) (norm_nonneg _) (by positivity)
              _ = 6 * (15 : ℝ) ^ d * β / r * ‖y₁ - y₂‖ := by ring
          have h2 :
              ‖(pouWeightDeriv Z (5 * r) (6 * r) z y₁ -
                  pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight δ₁‖ ≤
              100 * (15 : ℝ) ^ (2 * d) * β / r * ‖y₁ - y₂‖ := by
            rw [ContinuousLinearMap.norm_smulRight_apply]
            calc ‖pouWeightDeriv Z (5 * r) (6 * r) z y₁ -
                    pouWeightDeriv Z (5 * r) (6 * r) z y₂‖ * ‖δ₁‖
                ≤ (100 * (15 : ℝ) ^ (2 * d) / r ^ 2 * ‖y₁ - y₂‖) * (β * r) :=
                  mul_le_mul (pouWeightDeriv_five_six_lip hr hsep z y₁ y₂)
                    (hplane z hzZ hclose y₁ hy₁)
                    (norm_nonneg _) (by positivity)
              _ = 100 * (15 : ℝ) ^ (2 * d) * β / r * ‖y₁ - y₂‖ := by
                  field_simp [hr.ne']
          have h3 : ‖(pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight (δ₁ - δ₂)‖ ≤
              6 * (15 : ℝ) ^ d * β / r * ‖y₁ - y₂‖ := by
            rw [ContinuousLinearMap.norm_smulRight_apply]
            calc ‖pouWeightDeriv Z (5 * r) (6 * r) z y₂‖ * ‖δ₁ - δ₂‖
                ≤ (6 * (15 : ℝ) ^ d / r) * (β * ‖y₁ - y₂‖) :=
                  mul_le_mul (norm_pouWeightDeriv_five_six_le hr hsep z y₂) hδ_diff
                    (norm_nonneg _) (by positivity)
              _ = 6 * (15 : ℝ) ^ d * β / r * ‖y₁ - y₂‖ := by ring
          have h15_le : (15 : ℝ) ^ d ≤ (15 : ℝ) ^ (2 * d) := by rw [← hpow2]; nlinarith
          have hnn : 0 ≤ β / r * ‖y₁ - y₂‖ := by positivity
          have hcoef : 12 * (15 : ℝ) ^ d + 100 * (15 : ℝ) ^ (2 * d) ≤
              200 * (15 : ℝ) ^ (2 * d) := by linarith
          calc ‖(pouWeight Z (5 * r) (6 * r) z y₁ - pouWeight Z (5 * r) (6 * r) z y₂) •
                  (tangentProjCLM (w z) - tangentProjCLM (w z₀)) +
                ((pouWeightDeriv Z (5 * r) (6 * r) z y₁ -
                    pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight δ₁ +
                  (pouWeightDeriv Z (5 * r) (6 * r) z y₂).smulRight (δ₁ - δ₂))‖
              ≤ 6 * (15 : ℝ) ^ d * β / r * ‖y₁ - y₂‖ +
                  (100 * (15 : ℝ) ^ (2 * d) * β / r * ‖y₁ - y₂‖ +
                    6 * (15 : ℝ) ^ d * β / r * ‖y₁ - y₂‖) :=
                (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))
            _ = (12 * (15 : ℝ) ^ d + 100 * (15 : ℝ) ^ (2 * d)) *
                  (β / r * ‖y₁ - y₂‖) := by ring
            _ ≤ (200 * (15 : ℝ) ^ (2 * d)) * (β / r * ‖y₁ - y₂‖) :=
                mul_le_mul_of_nonneg_right hcoef hnn
            _ = 200 * (15 : ℝ) ^ (2 * d) * β / r * ‖y₁ - y₂‖ := by ring
      _ = (A.card : ℝ) * (200 * (15 : ℝ) ^ (2 * d) * β / r * ‖y₁ - y₂‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (15 : ℝ) ^ d * (200 * (15 : ℝ) ^ (2 * d) * β / r * ‖y₁ - y₂‖) := by gcongr
      _ = 200 * (15 : ℝ) ^ (3 * d) * β / r * ‖y₁ - y₂‖ := by rw [← hpow3]; ring

/-- **Local Surjectivity / Graph Section Lemma**: if `T : ℝ^k → ℝ^d` is differentiable on
`closedBall q₀ (3 r)` with derivative well-approximated by its value at `q₀`, and the tangential
projection of `DT(q₀)` onto the `k`-plane `(p₀, w₀)` is uniformly expansive, then every point
`u` in the `k`-plane within `3 r / 2` of `T q₀` has a preimage `q ∈ closedBall q₀ (3 r)` under
`affinePlaneProj p₀ w₀ ∘ T`. -/
theorem exists_section_of_approx_deriv {d k : ℕ} (hk : k ≤ d)
    {T : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d)}
    {q₀ : EuclideanSpace ℝ (Fin k)} {r : ℝ} (hr : 0 < r)
    {p₀ u : EuclideanSpace ℝ (Fin d)} {w₀ : Fin (d - k) → EuclideanSpace ℝ (Fin d)}
    (hw₀ : Orthonormal ℝ w₀) (hu : normalProjCLM w₀ (u - p₀) = 0)
    (hdiff : ∀ q ∈ closedBall q₀ (3 * r), DifferentiableAt ℝ T q)
    (hclose : ‖T q₀ - u‖ ≤ (3 / 2 : ℝ) * r)
    (hexp : ∀ h : EuclideanSpace ℝ (Fin k),
      (4 / 5 : ℝ) * ‖h‖ ≤ ‖tangentProjCLM w₀ (fderiv ℝ T q₀ h)‖)
    (hlip : ∀ q ∈ closedBall q₀ (3 * r),
      ‖fderiv ℝ T q - fderiv ℝ T q₀‖ ≤ (1 / 5 : ℝ)) :
    ∃ q ∈ closedBall q₀ (3 * r), affinePlaneProj p₀ w₀ (T q) = u := by
  obtain ⟨ι, hι_ker, hι_surj⟩ := exists_orthonormal_tangent_isometry hk hw₀
  let bk := EuclideanSpace.basisFun (Fin k) ℝ
  let ι_adj : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    ∑ i : Fin k, (innerSL ℝ (ι (bk i))).smulRight (bk i)
  have hι_adj_left : ∀ a : EuclideanSpace ℝ (Fin k), ι_adj (ι a) = a := fun a ↦ by
    have h1 : ι_adj (ι a) = ∑ i : Fin k, ⟪bk i, a⟫_ℝ • bk i := by
      simp only [ι_adj, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, ι.inner_map_map]
    rw [h1, bk.sum_repr']
  have hι_adj : ∀ v : EuclideanSpace ℝ (Fin d),
      normalProjCLM w₀ v = 0 → ι (ι_adj v) = v := fun v hv ↦ by
    obtain ⟨a, rfl⟩ := hι_surj v hv
    rw [hι_adj_left a]
  let L_lin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (ι_adj.comp ((tangentProjCLM w₀).comp (fderiv ℝ T q₀))).toLinearMap
  have hL_norm :
      ∀ h : EuclideanSpace ℝ (Fin k), (4 / 5 : ℝ) * ‖h‖ ≤ ‖L_lin h‖ := fun h ↦ by
    have hker : normalProjCLM w₀ (tangentProjCLM w₀ (fderiv ℝ T q₀ h)) = 0 :=
      normalProjCLM_tangentProjCLM hw₀ _
    have hmap : ι (L_lin h) = tangentProjCLM w₀ (fderiv ℝ T q₀ h) := hι_adj _ hker
    rw [← ι.norm_map (L_lin h), hmap]
    exact hexp h
  have hL_inj : Function.Injective L_lin := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    have h0 := hL_norm h
    rw [hh, norm_zero] at h0
    have : ‖h‖ ≤ 0 := by linarith
    exact norm_le_zero_iff.mp this
  let eL : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearEquiv.ofBijective L_lin ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let A_inv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (eL.symm.toContinuousLinearMap).comp (ι_adj.comp (tangentProjCLM w₀))
  have hA_inv_norm :
      ∀ v : EuclideanSpace ℝ (Fin d), ‖A_inv v‖ ≤ (5 / 4 : ℝ) * ‖v‖ := fun v ↦ by
    have h1 := hL_norm (A_inv v)
    have hLA : L_lin (A_inv v) = ι_adj (tangentProjCLM w₀ v) :=
      eL.apply_symm_apply _
    rw [hLA] at h1
    have hker : normalProjCLM w₀ (tangentProjCLM w₀ v) = 0 :=
      normalProjCLM_tangentProjCLM hw₀ v
    have hnorm_adj : ‖ι_adj (tangentProjCLM w₀ v)‖ ≤ ‖v‖ := by
      rw [← ι.norm_map (ι_adj (tangentProjCLM w₀ v)), hι_adj _ hker]
      exact norm_tangentProjCLM_le hw₀ v
    linarith
  have hA_inv_left : ∀ h : EuclideanSpace ℝ (Fin k),
      A_inv (fderiv ℝ T q₀ h) = h := fun h ↦ eL.symm_apply_apply h
  have hA_inv_eq_zero : ∀ v : EuclideanSpace ℝ (Fin d),
      normalProjCLM w₀ v = 0 → A_inv v = 0 → v = 0 := fun v hv h0 ↦ by
    have htan : tangentProjCLM w₀ v = v := by rw [tangentProjCLM_apply, hv, sub_zero]
    have h1 : ι_adj v = 0 := by
      have h0' : eL (eL.symm (ι_adj v)) = 0 := by
        have h := congrArg eL h0
        dsimp only [A_inv, ContinuousLinearMap.comp_apply] at h
        rw [htan, map_zero] at h
        exact h
      rwa [eL.apply_symm_apply] at h0'
    rw [← hι_adj v hv, h1, map_zero]
  let F : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun q ↦ q - A_inv (T q - u)
  have hF_deriv : ∀ q ∈ closedBall q₀ (3 * r),
      HasFDerivAt F (ContinuousLinearMap.id ℝ _ - A_inv.comp (fderiv ℝ T q)) q := fun q hq ↦
    (hasFDerivAt_id q).sub (A_inv.hasFDerivAt.comp q ((hdiff q hq).hasFDerivAt.sub_const u))
  have hF_deriv_le : ∀ q ∈ closedBall q₀ (3 * r),
      ‖fderiv ℝ F q‖ ≤ (1 / 4 : ℝ) := fun q hq ↦ by
    rw [(hF_deriv q hq).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
    have hrew : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) -
        A_inv.comp (fderiv ℝ T q)) h = A_inv ((fderiv ℝ T q₀ - fderiv ℝ T q) h) := by
      simp only [sub_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply, map_sub, hA_inv_left]
    rw [hrew]
    calc ‖A_inv ((fderiv ℝ T q₀ - fderiv ℝ T q) h)‖
        ≤ (5 / 4 : ℝ) * ‖(fderiv ℝ T q₀ - fderiv ℝ T q) h‖ := hA_inv_norm _
      _ ≤ (5 / 4 : ℝ) * (‖fderiv ℝ T q₀ - fderiv ℝ T q‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
      _ = (5 / 4 : ℝ) * ‖fderiv ℝ T q - fderiv ℝ T q₀‖ * ‖h‖ := by
          rw [norm_sub_rev]; ring
      _ ≤ (5 / 4 : ℝ) * (1 / 5 : ℝ) * ‖h‖ := by gcongr; exact hlip q hq
      _ = (1 / 4 : ℝ) * ‖h‖ := by ring
  have hF_lip : ∀ q₁ ∈ closedBall q₀ (3 * r), ∀ q₂ ∈ closedBall q₀ (3 * r),
      ‖F q₁ - F q₂‖ ≤ (1 / 4 : ℝ) * ‖q₁ - q₂‖ := fun q₁ hq₁ q₂ hq₂ ↦
    Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := F) (s := closedBall q₀ (3 * r))
      (fun q hq ↦ (hF_deriv q hq).differentiableAt) hF_deriv_le (convex_closedBall q₀ (3 * r))
      hq₂ hq₁
  have hF_maps : MapsTo F (closedBall q₀ (3 * r)) (closedBall q₀ (3 * r)) := fun q hq ↦ by
    rw [mem_closedBall, dist_eq_norm] at hq ⊢
    have hFq₀ : ‖F q₀ - q₀‖ ≤ (15 / 8 : ℝ) * r := by
      have : F q₀ - q₀ = -A_inv (T q₀ - u) := by dsimp only [F]; abel
      rw [this, norm_neg]
      calc ‖A_inv (T q₀ - u)‖ ≤ (5 / 4 : ℝ) * ‖T q₀ - u‖ := hA_inv_norm _
        _ ≤ (5 / 4 : ℝ) * ((3 / 2 : ℝ) * r) := by gcongr
        _ = (15 / 8 : ℝ) * r := by ring
    have hq0_mem : q₀ ∈ closedBall q₀ (3 * r) := mem_closedBall_self (by positivity)
    calc ‖F q - q₀‖ = ‖(F q - F q₀) + (F q₀ - q₀)‖ := by congr 1; abel
      _ ≤ ‖F q - F q₀‖ + ‖F q₀ - q₀‖ := norm_add_le _ _
      _ ≤ (1 / 4 : ℝ) * ‖q - q₀‖ + (15 / 8 : ℝ) * r :=
          add_le_add (hF_lip q hq q₀ hq0_mem) hFq₀
      _ ≤ (1 / 4 : ℝ) * (3 * r) + (15 / 8 : ℝ) * r := by gcongr
      _ ≤ 3 * r := by linarith
  let K : NNReal := ⟨1 / 4, by norm_num⟩
  have hcontract : ContractingWith K (hF_maps.restrict F _ _) := by
    refine ⟨by change (1 / 4 : ℝ) < 1; norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
    simp only [MapsTo.val_restrict_apply, Subtype.dist_eq, dist_eq_norm]
    exact hF_lip q₁ hq₁ q₂ hq₂
  obtain ⟨q, hq_mem, hfix, _, _⟩ := hcontract.exists_fixedPoint'
    isClosed_closedBall.isComplete hF_maps (mem_closedBall_self (by positivity))
    (edist_ne_top q₀ (F q₀))
  refine ⟨q, hq_mem, ?_⟩
  have hA0 : A_inv (T q - u) = 0 := by
    have : F q = q := hfix
    dsimp only [F] at this
    exact sub_eq_self.mp this
  have hA_proj : A_inv (affinePlaneProj p₀ w₀ (T q) - u) = 0 := by
    have hdiff_tan : tangentProjCLM w₀ (affinePlaneProj p₀ w₀ (T q) - u) =
        tangentProjCLM w₀ (T q - u) := by
      have : (affinePlaneProj p₀ w₀ (T q) - u) - (T q - u) =
          -normalProjCLM w₀ (T q - p₀) := by
        simp only [affinePlaneProj_apply]; abel
      rw [← sub_eq_zero, ← map_sub, this, map_neg, tangentProjCLM_normalProjCLM hw₀, neg_zero]
    simpa only [A_inv, ContinuousLinearMap.comp_apply, hdiff_tan] using hA0
  have hker_diff : normalProjCLM w₀ (affinePlaneProj p₀ w₀ (T q) - u) = 0 := by
    have : affinePlaneProj p₀ w₀ (T q) - u =
        (affinePlaneProj p₀ w₀ (T q) - p₀) - (u - p₀) := by abel
    rw [this, map_sub, normalProjCLM_affinePlaneProj_sub p₀ hw₀, hu, sub_zero]
  exact sub_eq_zero.mp (hA_inv_eq_zero _ hker_diff hA_proj)

end
