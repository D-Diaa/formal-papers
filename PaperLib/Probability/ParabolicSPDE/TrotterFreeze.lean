module

public import PaperLib.Probability.ParabolicSPDE.TrotterStep
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Single-Step Time-Freezing Slice Bound for Trotter Duality

This module proves `IsSuperprocessMartingaleSolution.trotter_freeze_slice_le`: the uniform-in-`r`
time-freezing bound comparing `exp(-⟨v_r, X_r⟩) * modeQuadForm h v_r (X_r)` with
`exp(-⟨v, X_{s₁}⟩) * modeQuadForm h v (X_{s₁})` on a bounded-mass event `{Y ≤ K}`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian Gradient TauCeti
open scoped NNReal ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section TimeFreezingSlice

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
variable {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
variable {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

private lemma trotter_freeze_pointwise_le
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    {vr v : EuclideanSpace ℝ (Fin d) → ℝ} (hvr : IsBoundedC2 vr) (hv : IsBoundedC2 v)
    (hvr_nn : ∀ x, 0 ≤ vr x) (hv_nn : ∀ x, 0 ≤ v x)
    {νr νs : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure νr]
    {K : ℝ} (hYr : νr.real Set.univ ≤ K) :
    |Real.exp (-measurePairing vr νr) * modeQuadForm h vr νr -
      Real.exp (-measurePairing v νs) * modeQuadForm h v νs| ≤
      (1 + C_g * K) * |(measurePairing vr νr - measurePairing v νs) *
          measurePairing (fun x ↦ (vr x) ^ 2) νr| +
      (1 + C_g * K) *
        Real.sqrt (measurePairing (fun x ↦ (vr x - v x) ^ 2) νr) *
        Real.sqrt (measurePairing (fun x ↦ (vr x + v x) ^ 2) νr) +
      |measurePairing (fun x ↦ (v x) ^ 2) νr - measurePairing (fun x ↦ (v x) ^ 2) νs| +
      ∑ i : Fin (N + 1),
        |(measurePairing (fun x ↦ h i x * v x) νr - measurePairing (fun x ↦ h i x * v x) νs) *
          (measurePairing (fun x ↦ h i x * v x) νr +
            measurePairing (fun x ↦ h i x * v x) νs)| := by
  have hh_bdd : ∀ i x, |h i x| ≤ Real.sqrt C_g := fun i x ↦ by
    have hsq : |h i x| ^ 2 ≤ (Real.sqrt C_g) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hCg_nn]
      exact (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ (h j x) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hsum_sq x)
    nlinarith [abs_nonneg (h i x), Real.sqrt_nonneg C_g]
  have hvr_sq_bdd : ∃ M, ∀ x, |(vr x) ^ 2| ≤ M := by
    obtain ⟨M, hM⟩ := hvr.2.1
    exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  have hv_sq_bdd : ∃ M, ∀ x, |(v x) ^ 2| ≤ M := by
    obtain ⟨M, hM⟩ := hv.2.1
    exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  have hdiff_meas : Measurable (fun x ↦ vr x - v x) := hvr.measurable.sub hv.measurable
  have hsum_meas : Measurable (fun x ↦ vr x + v x) := hvr.measurable.add hv.measurable
  have hdiff_bdd : ∃ M, ∀ x, |vr x - v x| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hvr.2.1; obtain ⟨M₂, hM₂⟩ := hv.2.1
    exact ⟨M₁ + M₂, fun x ↦ (abs_sub _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  have hsum_bdd : ∃ M, ∀ x, |vr x + v x| ≤ M := by
    obtain ⟨M₁, hM₁⟩ := hvr.2.1; obtain ⟨M₂, hM₂⟩ := hv.2.1
    exact ⟨M₁ + M₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  have hhi_vr_meas : ∀ i, Measurable (fun x ↦ h i x * vr x) := fun i ↦
    (hh_c2 i).measurable.mul hvr.measurable
  have hhi_v_meas : ∀ i, Measurable (fun x ↦ h i x * v x) := fun i ↦
    (hh_c2 i).measurable.mul hv.measurable
  have hhi_vr_bdd : ∀ i, ∃ M, ∀ x, |h i x * vr x| ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := hvr.2.1
    exact ⟨Real.sqrt C_g * max M 0, fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (hh_bdd i x) ((hM x).trans (le_max_left _ _))
        (abs_nonneg _) (Real.sqrt_nonneg _)⟩
  have hhi_v_bdd : ∀ i, ∃ M, ∀ x, |h i x * v x| ≤ M := fun i ↦ by
    obtain ⟨M, hM⟩ := hv.2.1
    exact ⟨Real.sqrt C_g * max M 0, fun x ↦ by
      rw [abs_mul]; exact mul_le_mul (hh_bdd i x) ((hM x).trans (le_max_left _ _))
        (abs_nonneg _) (Real.sqrt_nonneg _)⟩
  have hexp_le1 : Real.exp (-measurePairing v νs) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (measurePairing_nonneg hv_nn))
  have hexp_nn : 0 ≤ Real.exp (-measurePairing v νs) := (Real.exp_pos _).le
  have hdecomp : Real.exp (-measurePairing vr νr) * modeQuadForm h vr νr -
      Real.exp (-measurePairing v νs) * modeQuadForm h v νs =
      (Real.exp (-measurePairing vr νr) - Real.exp (-measurePairing v νs)) *
        modeQuadForm h vr νr +
      Real.exp (-measurePairing v νs) * (modeQuadForm h vr νr - modeQuadForm h v νr) +
      Real.exp (-measurePairing v νs) * (modeQuadForm h v νr - modeQuadForm h v νs) := by ring
  rw [hdecomp]
  have htri1 : |(Real.exp (-measurePairing vr νr) - Real.exp (-measurePairing v νs)) *
        modeQuadForm h vr νr| ≤
      (1 + C_g * K) * |(measurePairing vr νr - measurePairing v νs) *
        measurePairing (fun x ↦ (vr x) ^ 2) νr| := by
    rw [abs_mul, abs_of_nonneg (modeQuadForm_nonneg _ _ _)]
    have hlip := abs_exp_neg_sub_le (measurePairing_nonneg (ν := νr) hvr_nn)
      (measurePairing_nonneg (ν := νs) hv_nn)
    have hQ := (modeQuadForm_le (fun i ↦ (hh_c2 i).continuous) hsum_sq hvr.measurable hvr.2.1 νr
      ).trans (mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hYr hCg_nn))
        (measurePairing_nonneg fun _ ↦ sq_nonneg _))
    have hG_nn : 0 ≤ measurePairing (fun x ↦ (vr x) ^ 2) νr :=
      measurePairing_nonneg fun _ ↦ sq_nonneg _
    rw [abs_mul, abs_of_nonneg hG_nn]
    exact (mul_le_mul hlip hQ (modeQuadForm_nonneg _ _ _) (abs_nonneg _)).trans_eq (by ring)
  have htri2 : |modeQuadForm h vr νr - modeQuadForm h v νr| ≤
      (1 + C_g * K) *
        Real.sqrt (measurePairing (fun x ↦ (vr x - v x) ^ 2) νr) *
        Real.sqrt (measurePairing (fun x ↦ (vr x + v x) ^ 2) νr) := by
    simp only [modeQuadForm_def]
    have hsub_eq : (measurePairing (fun x ↦ (vr x) ^ 2) νr +
          ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * vr x) νr) ^ 2) -
        (measurePairing (fun x ↦ (v x) ^ 2) νr +
          ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) νr) ^ 2) =
        (measurePairing (fun x ↦ (vr x) ^ 2) νr - measurePairing (fun x ↦ (v x) ^ 2) νr) +
        ∑ i : Fin (N + 1), ((measurePairing (fun x ↦ h i x * vr x) νr) ^ 2 -
          (measurePairing (fun x ↦ h i x * v x) νr) ^ 2) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub_eq]
    have hsq_diff : |measurePairing (fun x ↦ (vr x) ^ 2) νr -
          measurePairing (fun x ↦ (v x) ^ 2) νr| ≤
        Real.sqrt (measurePairing (fun x ↦ (vr x - v x) ^ 2) νr) *
          Real.sqrt (measurePairing (fun x ↦ (vr x + v x) ^ 2) νr) := by
      rw [← measurePairing_sub (hvr.measurable.pow_const 2) hvr_sq_bdd
        (hv.measurable.pow_const 2) hv_sq_bdd]
      have hfac : (fun x ↦ (vr x) ^ 2 - (v x) ^ 2) = fun x ↦ (vr x - v x) * (vr x + v x) := by
        ext x; ring
      rw [hfac]
      have h1 := Real.sqrt_le_sqrt (sq_measurePairing_mul_le (ν := νr)
        hdiff_meas hdiff_bdd hsum_meas hsum_bdd)
      rwa [Real.sqrt_sq_eq_abs,
        Real.sqrt_mul (measurePairing_nonneg fun _ ↦ sq_nonneg _)] at h1
    have hsum_hi2 : ∑ i : Fin (N + 1), measurePairing (fun x ↦ (h i x) ^ 2) νr ≤ C_g * K := by
      have hsum_int : ∑ i : Fin (N + 1), measurePairing (fun x ↦ (h i x) ^ 2) νr =
          measurePairing (fun x ↦ ∑ i : Fin (N + 1), (h i x) ^ 2) νr := by
        simp only [measurePairing_apply]
        rw [← integral_finsetSum Finset.univ fun i _ ↦
          (integrable_const ((Real.sqrt C_g) ^ 2)).mono'
            ((hh_c2 i).measurable.pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hh_bdd i x) 2)]
      rw [hsum_int]
      have hle := measurePairing_mono (ν := νr)
        (Finset.measurable_sum _ fun i _ ↦ (hh_c2 i).measurable.pow_const 2)
        ⟨C_g, fun x ↦ by
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; exact hsum_sq x⟩
        measurable_const ⟨C_g, fun _ ↦ by rw [abs_of_nonneg hCg_nn]⟩ hsum_sq
      rw [measurePairing_apply (fun _ ↦ C_g), integral_const, smul_eq_mul, mul_comm] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left hYr hCg_nn)
    have hsum_diff : |∑ i : Fin (N + 1),
          ((measurePairing (fun x ↦ h i x * vr x) νr) ^ 2 -
            (measurePairing (fun x ↦ h i x * v x) νr) ^ 2)| ≤
        C_g * K * Real.sqrt (measurePairing (fun x ↦ (vr x - v x) ^ 2) νr) *
          Real.sqrt (measurePairing (fun x ↦ (vr x + v x) ^ 2) νr) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i : Fin (N + 1),
          |(measurePairing (fun x ↦ h i x * vr x) νr) ^ 2 -
            (measurePairing (fun x ↦ h i x * v x) νr) ^ 2| ≤
          measurePairing (fun x ↦ (h i x) ^ 2) νr *
            (Real.sqrt (measurePairing (fun x ↦ (vr x - v x) ^ 2) νr) *
              Real.sqrt (measurePairing (fun x ↦ (vr x + v x) ^ 2) νr)) := fun i ↦ by
        have hfac : (measurePairing (fun x ↦ h i x * vr x) νr) ^ 2 -
            (measurePairing (fun x ↦ h i x * v x) νr) ^ 2 =
            measurePairing (fun x ↦ h i x * (vr x - v x)) νr *
              measurePairing (fun x ↦ h i x * (vr x + v x)) νr := by
          have h1 := measurePairing_sub (ν := νr)
            (hhi_vr_meas i) (hhi_vr_bdd i) (hhi_v_meas i) (hhi_v_bdd i)
          have h2 := measurePairing_add (ν := νr)
            (hhi_vr_meas i) (hhi_vr_bdd i) (hhi_v_meas i) (hhi_v_bdd i)
          have he1 : (fun x ↦ h i x * vr x - h i x * v x) =
              fun x ↦ h i x * (vr x - v x) := by ext x; ring
          have he2 : (fun x ↦ h i x * vr x + h i x * v x) =
              fun x ↦ h i x * (vr x + v x) := by ext x; ring
          rw [he1] at h1; rw [he2] at h2; rw [h1, h2]; ring
        rw [hfac, abs_mul]
        have hc1 := Real.sqrt_le_sqrt (sq_measurePairing_mul_le (ν := νr)
          (hh_c2 i).measurable ⟨_, hh_bdd i⟩ hdiff_meas hdiff_bdd)
        rw [Real.sqrt_sq_eq_abs,
          Real.sqrt_mul (measurePairing_nonneg fun _ ↦ sq_nonneg _)] at hc1
        have hc2 := Real.sqrt_le_sqrt (sq_measurePairing_mul_le (ν := νr)
          (hh_c2 i).measurable ⟨_, hh_bdd i⟩ hsum_meas hsum_bdd)
        rw [Real.sqrt_sq_eq_abs,
          Real.sqrt_mul (measurePairing_nonneg fun _ ↦ sq_nonneg _)] at hc2
        have hmul := mul_le_mul hc1 hc2 (abs_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have hsq_hi : Real.sqrt (measurePairing (fun x ↦ (h i x) ^ 2) νr) *
            Real.sqrt (measurePairing (fun x ↦ (h i x) ^ 2) νr) =
            measurePairing (fun x ↦ (h i x) ^ 2) νr :=
          Real.mul_self_sqrt (measurePairing_nonneg fun _ ↦ sq_nonneg _)
        calc |measurePairing (fun x ↦ h i x * (vr x - v x)) νr| *
              |measurePairing (fun x ↦ h i x * (vr x + v x)) νr|
            ≤ _ := hmul
          _ = (Real.sqrt (measurePairing (fun x ↦ (h i x) ^ 2) νr) *
                Real.sqrt (measurePairing (fun x ↦ (h i x) ^ 2) νr)) *
              (Real.sqrt (measurePairing (fun x ↦ (vr x - v x) ^ 2) νr) *
                Real.sqrt (measurePairing (fun x ↦ (vr x + v x) ^ 2) νr)) := by ring
          _ = _ := by rw [hsq_hi]
      refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hsum_hi2
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by ring)
    refine (abs_add_le _ _).trans ?_
    linarith
  have htri3 : |modeQuadForm h v νr - modeQuadForm h v νs| ≤
      |measurePairing (fun x ↦ (v x) ^ 2) νr - measurePairing (fun x ↦ (v x) ^ 2) νs| +
      ∑ i : Fin (N + 1),
        |(measurePairing (fun x ↦ h i x * v x) νr - measurePairing (fun x ↦ h i x * v x) νs) *
          (measurePairing (fun x ↦ h i x * v x) νr +
            measurePairing (fun x ↦ h i x * v x) νs)| := by
    simp only [modeQuadForm_def]
    have hsub_eq : (measurePairing (fun x ↦ (v x) ^ 2) νr +
          ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) νr) ^ 2) -
        (measurePairing (fun x ↦ (v x) ^ 2) νs +
          ∑ i : Fin (N + 1), (measurePairing (fun x ↦ h i x * v x) νs) ^ 2) =
        (measurePairing (fun x ↦ (v x) ^ 2) νr - measurePairing (fun x ↦ (v x) ^ 2) νs) +
        ∑ i : Fin (N + 1),
          (measurePairing (fun x ↦ h i x * v x) νr - measurePairing (fun x ↦ h i x * v x) νs) *
          (measurePairing (fun x ↦ h i x * v x) νr + measurePairing (fun x ↦ h i x * v x) νs) := by
      rw [show ∑ i : Fin (N + 1),
          (measurePairing (fun x ↦ h i x * v x) νr - measurePairing (fun x ↦ h i x * v x) νs) *
          (measurePairing (fun x ↦ h i x * v x) νr + measurePairing (fun x ↦ h i x * v x) νs) =
          ∑ i : Fin (N + 1), ((measurePairing (fun x ↦ h i x * v x) νr) ^ 2 -
            (measurePairing (fun x ↦ h i x * v x) νs) ^ 2) from
          Finset.sum_congr rfl fun i _ ↦ by ring,
        Finset.sum_sub_distrib]
      ring
    rw [hsub_eq]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  have h2' : |Real.exp (-measurePairing v νs) * (modeQuadForm h vr νr - modeQuadForm h v νr)| ≤
      (1 + C_g * K) *
        Real.sqrt (measurePairing (fun x ↦ (vr x - v x) ^ 2) νr) *
        Real.sqrt (measurePairing (fun x ↦ (vr x + v x) ^ 2) νr) := by
    rw [abs_mul, abs_of_nonneg hexp_nn]
    exact (mul_le_mul_of_nonneg_right hexp_le1 (abs_nonneg _)).trans
      (by rw [one_mul]; exact htri2)
  have h3' : |Real.exp (-measurePairing v νs) * (modeQuadForm h v νr - modeQuadForm h v νs)| ≤
      |measurePairing (fun x ↦ (v x) ^ 2) νr - measurePairing (fun x ↦ (v x) ^ 2) νs| +
      ∑ i : Fin (N + 1),
        |(measurePairing (fun x ↦ h i x * v x) νr - measurePairing (fun x ↦ h i x * v x) νs) *
          (measurePairing (fun x ↦ h i x * v x) νr +
            measurePairing (fun x ↦ h i x * v x) νs)| := by
    rw [abs_mul, abs_of_nonneg hexp_nn]
    exact (mul_le_mul_of_nonneg_right hexp_le1 (abs_nonneg _)).trans
      (by rw [one_mul]; exact htri3)
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  linarith

private lemma trotter_freeze_B1
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {α : Type*} [Fintype α]
    {vr v : α → EuclideanSpace ℝ (Fin d) → ℝ}
    (hvr : ∀ a, IsBoundedC2 (vr a)) (hv : ∀ a, IsBoundedC2 (v a))
    {A₂ A₄ L₂ d₀ : ℝ}
    (hv_A₂ : ∀ x, finAvg (fun a ↦ (v a x) ^ 2) ≤ A₂)
    (hvr_A₄ : ∀ x, finAvg (fun a ↦ (vr a x) ^ 4) ≤ A₄)
    (hv_L₂ : ∀ x, finAvg (fun a ↦ (Δ (v a) x) ^ 2) ≤ L₂)
    (hdiff_sq : ∀ x, finAvg (fun a ↦ (vr a x - v a x) ^ 2) ≤ L₂ * d₀ ^ 2)
    {s₁ r b : ℝ≥0} (hs₁r : s₁ ≤ r) (hrb : r ≤ b) (hdt_le : (r : ℝ) - (s₁ : ℝ) ≤ d₀)
    {E : Set Ω} {K : ℝ} (hK_nn : 0 ≤ K)
    (hEK_ae : ∀ᵐ ω ∂(P.restrict E), (X r ω).real Set.univ ≤ K) :
    finAvg (fun a ↦ ∫ ω in E, (1 + C_g * K) *
        |(measurePairing (vr a) (X r ω) - measurePairing (v a) (X s₁ ω)) *
          measurePairing (fun x ↦ (vr a x) ^ 2) (X r ω)| ∂P) ≤
      (1 + C_g * K) * Real.sqrt (K ^ 2 * A₄) *
        Real.sqrt (2 * K ^ 2 * L₂ * d₀ ^ 2 +
          4 * A₂ * (μ.real Set.univ + C_g * ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P) * d₀ +
          4 * L₂ * (∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P) * d₀ ^ 2) := by
  have : IsProbabilityMeasure P := hX.1
  set E₂ := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
  set Y₀ := μ.real Set.univ
  have hdt_nn : 0 ≤ (r : ℝ) - (s₁ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs₁r)
  have hA₂_nn : 0 ≤ A₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hv_A₂ 0)
  have hA₄_nn : 0 ≤ A₄ := (finAvg_nonneg fun _ ↦ by positivity).trans (hvr_A₄ 0)
  have hL₂_nn : 0 ≤ L₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hv_L₂ 0)
  have hE₂_nn : 0 ≤ E₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hY₀_nn : 0 ≤ Y₀ := ENNReal.toReal_nonneg
  have hPE_le1 : (P.restrict E).real Set.univ ≤ 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := E))).trans_eq
      ENNReal.toReal_one
  have hmem_pair : ∀ (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      MemLp (fun ω ↦ measurePairing f (X t ω)) 2 (P.restrict E) := fun t f hf hb ↦
    ((hX.2.2.2.2.1 f hf hb).2 t).restrict E
  have hdiff_meas : ∀ a, Measurable (fun x ↦ vr a x - v a x) := fun a ↦
    (hvr a).measurable.sub (hv a).measurable
  have hdiff_bdd : ∀ a, ∃ M, ∀ x, |vr a x - v a x| ≤ M := fun a ↦ by
    obtain ⟨M₁, hM₁⟩ := (hvr a).2.1; obtain ⟨M₂, hM₂⟩ := (hv a).2.1
    exact ⟨M₁ + M₂, fun x ↦ (abs_sub _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  have hvr_sq_bdd : ∀ a, ∃ M, ∀ x, |(vr a x) ^ 2| ≤ M := fun a ↦ by
    obtain ⟨M, hM⟩ := (hvr a).2.1
    exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  have hvr_p4_bdd : ∀ a, ∃ M, ∀ x, |(vr a x) ^ 4| ≤ M := fun a ↦ by
    obtain ⟨M, hM⟩ := (hvr a).2.1
    exact ⟨M ^ 4, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 4⟩
  let F1 : α → Ω → ℝ := fun a ω ↦ measurePairing (vr a) (X r ω) - measurePairing (v a) (X s₁ ω)
  let G1 : α → Ω → ℝ := fun a ω ↦ measurePairing (fun x ↦ (vr a x) ^ 2) (X r ω)
  have hF1_L2 : ∀ a, MemLp (F1 a) 2 (P.restrict E) := fun a ↦
    (hmem_pair r (vr a) (hvr a).measurable (hvr a).2.1).sub
      (hmem_pair s₁ (v a) (hv a).measurable (hv a).2.1)
  have hG1_L2 : ∀ a, MemLp (G1 a) 2 (P.restrict E) := fun a ↦
    hmem_pair r _ ((hvr a).measurable.pow_const 2) (hvr_sq_bdd a)
  have hpull : finAvg (fun a ↦ ∫ ω in E, (1 + C_g * K) * |F1 a ω * G1 a ω| ∂P) =
      (1 + C_g * K) * finAvg (fun a ↦ ∫ ω in E, |F1 a ω * G1 a ω| ∂P) := by
    simp only [integral_const_mul, finAvg_const_mul]
  rw [hpull]
  refine (mul_le_mul_of_nonneg_left (finAvg_setIntegral_mul_le hF1_L2 hG1_L2)
    (by positivity)).trans ?_
  have hG1_bd : finAvg (fun a ↦ ∫ ω in E, (G1 a ω) ^ 2 ∂P) ≤ K ^ 2 * A₄ := by
    have hdom_G : ∀ a, Integrable (fun ω ↦ K * measurePairing (fun x ↦ (vr a x) ^ 4) (X r ω))
        (P.restrict E) := fun a ↦
      ((hmem_pair r _ ((hvr a).measurable.pow_const 4) (hvr_p4_bdd a)).integrable
        one_le_two).const_mul K
    have h1 : ∀ a, ∫ ω in E, (G1 a ω) ^ 2 ∂P ≤
        ∫ ω in E, K * measurePairing (fun x ↦ (vr a x) ^ 4) (X r ω) ∂P := fun a ↦ by
      refine integral_mono_ae (hG1_L2 a).integrable_sq (hdom_G a) ?_
      filter_upwards [hEK_ae] with ω hYr
      have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
      have hsq := sq_measurePairing_le (ν := X r ω) ((hvr a).measurable.pow_const 2) (hvr_sq_bdd a)
      have hp4 : (fun x ↦ ((vr a x) ^ 2) ^ 2) = fun x ↦ (vr a x) ^ 4 := by ext x; ring
      rw [hp4] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right hYr
        (measurePairing_nonneg fun _ ↦ by positivity))
    refine (finAvg_mono h1).trans ?_
    rw [finAvg_integral hdom_G]
    have hpt : ∀ᵐ ω ∂(P.restrict E),
        finAvg (fun a ↦ K * measurePairing (fun x ↦ (vr a x) ^ 4) (X r ω)) ≤ K ^ 2 * A₄ := by
      filter_upwards [hEK_ae] with ω hYr
      have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
      rw [finAvg_const_mul,
        finAvg_measurePairing (fun a ↦ (hvr a).measurable.pow_const 4) hvr_p4_bdd]
      have hle := measurePairing_mono (ν := X r ω)
        (measurable_finAvg fun a ↦ (hvr a).measurable.pow_const 4)
        ⟨A₄, fun x ↦ by
          rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ by positivity)]; exact hvr_A₄ x⟩
        measurable_const ⟨|A₄|, fun _ ↦ le_rfl⟩ hvr_A₄
      rw [measurePairing_apply (fun _ ↦ A₄), integral_const, smul_eq_mul] at hle
      calc K * measurePairing (fun x ↦ finAvg fun a ↦ (vr a x) ^ 4) (X r ω)
          ≤ K * ((X r ω).real Set.univ * A₄) := mul_le_mul_of_nonneg_left hle hK_nn
        _ ≤ K * (K * A₄) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hYr hA₄_nn) hK_nn
        _ = K ^ 2 * A₄ := by ring
    have hint_avg : Integrable (fun ω ↦ finAvg (fun a ↦
        K * measurePairing (fun x ↦ (vr a x) ^ 4) (X r ω))) (P.restrict E) := by
      simp only [finAvg_def]; exact (integrable_finsetSum _ fun a _ ↦ hdom_G a).div_const _
    have hle := integral_mono_ae hint_avg (integrable_const (K ^ 2 * A₄)) hpt
    rw [integral_const, smul_eq_mul] at hle
    exact hle.trans (by nlinarith [mul_nonneg (sq_nonneg K) hA₄_nn])
  have hF1_bd : finAvg (fun a ↦ ∫ ω in E, (F1 a ω) ^ 2 ∂P) ≤
      2 * K ^ 2 * L₂ * d₀ ^ 2 +
        4 * A₂ * (Y₀ + C_g * E₂) * d₀ + 4 * L₂ * E₂ * d₀ ^ 2 := by
    have hdom_d : ∀ a, Integrable (fun ω ↦
        K * measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) (P.restrict E) := fun a ↦
      ((hmem_pair r _ ((hdiff_meas a).pow_const 2)
        (by
          obtain ⟨M, hM⟩ := hdiff_bdd a
          exact ⟨M ^ 2, fun x ↦ by
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)).integrable
        one_le_two).const_mul K
    have hsplit_F1 : ∀ a, ∫ ω in E, (F1 a ω) ^ 2 ∂P ≤
        2 * ∫ ω in E, K * measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω) ∂P +
        2 * ∫ ω, (measurePairing (v a) (X r ω) - measurePairing (v a) (X s₁ ω)) ^ 2 ∂P :=
      fun a ↦ by
        have hv_inc_L2 : MemLp (fun ω ↦
            measurePairing (v a) (X r ω) - measurePairing (v a) (X s₁ ω)) 2 P :=
          ((hX.2.2.2.2.1 (v a) (hv a).measurable (hv a).2.1).2 r).sub
            ((hX.2.2.2.2.1 (v a) (hv a).measurable (hv a).2.1).2 s₁)
        have hpt : ∀ᵐ ω ∂(P.restrict E), (F1 a ω) ^ 2 ≤
            2 * (K * measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) +
            2 * (measurePairing (v a) (X r ω) - measurePairing (v a) (X s₁ ω)) ^ 2 := by
          filter_upwards [hEK_ae] with ω hYr
          have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
          have hdecomp : F1 a ω = measurePairing (fun x ↦ vr a x - v a x) (X r ω) +
              (measurePairing (v a) (X r ω) - measurePairing (v a) (X s₁ ω)) := by
            dsimp only [F1]
            rw [measurePairing_sub (hvr a).measurable (hvr a).2.1 (hv a).measurable (hv a).2.1]
            ring
          have hsq := (sq_measurePairing_le (ν := X r ω) (hdiff_meas a) (hdiff_bdd a)).trans
            (mul_le_mul_of_nonneg_right hYr (measurePairing_nonneg fun _ ↦ sq_nonneg _))
          rw [hdecomp]
          nlinarith [sq_nonneg (measurePairing (fun x ↦ vr a x - v a x) (X r ω) -
            (measurePairing (v a) (X r ω) - measurePairing (v a) (X s₁ ω)))]
        have hl_int : Integrable (fun ω ↦
            2 * (K * measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω))) (P.restrict E) :=
          (hdom_d a).const_mul 2
        have hr_int : Integrable (fun ω ↦
            2 * (measurePairing (v a) (X r ω) - measurePairing (v a) (X s₁ ω)) ^ 2)
            (P.restrict E) := (hv_inc_L2.restrict E).integrable_sq.const_mul 2
        have hsum_int : Integrable (fun ω ↦
            2 * (K * measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) +
            2 * (measurePairing (v a) (X r ω) - measurePairing (v a) (X s₁ ω)) ^ 2)
            (P.restrict E) := hl_int.add hr_int
        have h1 := integral_mono_ae (hF1_L2 a).integrable_sq hsum_int hpt
        rw [integral_add hl_int hr_int, integral_const_mul 2, integral_const_mul 2] at h1
        have h2 := setIntegral_le_integral (s := E) hv_inc_L2.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _)
        linarith
    refine (finAvg_mono hsplit_F1).trans ?_
    rw [finAvg_add, finAvg_const_mul, finAvg_const_mul, finAvg_integral hdom_d]
    have hpart1 : ∫ ω in E, finAvg (fun a ↦
        K * measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) ∂P ≤
        K ^ 2 * L₂ * d₀ ^ 2 := by
      have hpt : ∀ᵐ ω ∂(P.restrict E), finAvg (fun a ↦
          K * measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) ≤
          K ^ 2 * L₂ * d₀ ^ 2 := by
        filter_upwards [hEK_ae] with ω hYr
        have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
        rw [finAvg_const_mul, finAvg_measurePairing (fun a ↦ (hdiff_meas a).pow_const 2)
          (fun a ↦ by
            obtain ⟨M, hM⟩ := hdiff_bdd a
            exact ⟨M ^ 2, fun x ↦ by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)]
        have hle := measurePairing_mono (ν := X r ω)
          (measurable_finAvg fun a ↦ (hdiff_meas a).pow_const 2)
          ⟨L₂ * d₀ ^ 2, fun x ↦ by
            rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hdiff_sq x⟩
          measurable_const ⟨|L₂ * d₀ ^ 2|, fun _ ↦ le_rfl⟩ hdiff_sq
        rw [measurePairing_apply (fun _ ↦ L₂ * d₀ ^ 2), integral_const, smul_eq_mul] at hle
        calc K * measurePairing (fun x ↦ finAvg fun a ↦ (vr a x - v a x) ^ 2) (X r ω)
            ≤ K * ((X r ω).real Set.univ * (L₂ * d₀ ^ 2)) :=
              mul_le_mul_of_nonneg_left hle hK_nn
          _ ≤ K * (K * (L₂ * d₀ ^ 2)) := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hYr (by positivity)) hK_nn
          _ = K ^ 2 * L₂ * d₀ ^ 2 := by ring
      have hint_avg : Integrable (fun ω ↦ finAvg (fun a ↦
          K * measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω))) (P.restrict E) := by
        simp only [finAvg_def]; exact (integrable_finsetSum _ fun a _ ↦ hdom_d a).div_const _
      have hle := integral_mono_ae hint_avg (integrable_const (K ^ 2 * L₂ * d₀ ^ 2)) hpt
      rw [integral_const, smul_eq_mul] at hle
      exact hle.trans (by nlinarith [show 0 ≤ K ^ 2 * L₂ * d₀ ^ 2 by positivity])
    have hpart2 := (hX.finAvg_integral_sq_measurePairing_sub_le hg hCg_nn hCg
      hv hv_A₂ hv_L₂ hs₁r hrb).trans (add_le_add
      (mul_le_mul_of_nonneg_left hdt_le (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdt_nn hdt_le 2) (by positivity)))
    linarith
  have hprod := mul_le_mul (Real.sqrt_le_sqrt hF1_bd) (Real.sqrt_le_sqrt hG1_bd)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc (1 + C_g * K) *
        (Real.sqrt (finAvg fun a ↦ ∫ ω in E, (F1 a ω) ^ 2 ∂P) *
          Real.sqrt (finAvg fun a ↦ ∫ ω in E, (G1 a ω) ^ 2 ∂P))
      ≤ (1 + C_g * K) *
          (Real.sqrt (2 * K ^ 2 * L₂ * d₀ ^ 2 +
            4 * A₂ * (Y₀ + C_g * E₂) * d₀ + 4 * L₂ * E₂ * d₀ ^ 2) *
            Real.sqrt (K ^ 2 * A₄)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

private lemma trotter_freeze_B2
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {C_g : ℝ} (hCg_nn : 0 ≤ C_g)
    {α : Type*} [Fintype α]
    {vr v : α → EuclideanSpace ℝ (Fin d) → ℝ}
    (hvr : ∀ a, IsBoundedC2 (vr a)) (hv : ∀ a, IsBoundedC2 (v a))
    {A₂ L₂ d₀ : ℝ} (hL₂_nn : 0 ≤ L₂) (hd₀_nn : 0 ≤ d₀)
    (hvr_A₂ : ∀ x, finAvg (fun a ↦ (vr a x) ^ 2) ≤ A₂)
    (hv_A₂ : ∀ x, finAvg (fun a ↦ (v a x) ^ 2) ≤ A₂)
    (hdiff_sq : ∀ x, finAvg (fun a ↦ (vr a x - v a x) ^ 2) ≤ L₂ * d₀ ^ 2)
    {r : ℝ≥0} {E : Set Ω} {K : ℝ} (hK_nn : 0 ≤ K)
    (hEK_ae : ∀ᵐ ω ∂(P.restrict E), (X r ω).real Set.univ ≤ K) :
    finAvg (fun a ↦ ∫ ω in E, (1 + C_g * K) *
        Real.sqrt (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) *
        Real.sqrt (measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω)) ∂P) ≤
      2 * K * (1 + C_g * K) * Real.sqrt (L₂ * A₂) * d₀ := by
  have : IsProbabilityMeasure P := hX.1
  have hA₂_nn : 0 ≤ A₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hv_A₂ 0)
  have hPE_le1 : (P.restrict E).real Set.univ ≤ 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := E))).trans_eq
      ENNReal.toReal_one
  have hmem_pair : ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      MemLp (fun ω ↦ measurePairing f (X r ω)) 2 (P.restrict E) := fun f hf hb ↦
    ((hX.2.2.2.2.1 f hf hb).2 r).restrict E
  have hdiff_meas : ∀ a, Measurable (fun x ↦ vr a x - v a x) := fun a ↦
    (hvr a).measurable.sub (hv a).measurable
  have hsum_meas : ∀ a, Measurable (fun x ↦ vr a x + v a x) := fun a ↦
    (hvr a).measurable.add (hv a).measurable
  have hdiff_bdd : ∀ a, ∃ M, ∀ x, |vr a x - v a x| ≤ M := fun a ↦ by
    obtain ⟨M₁, hM₁⟩ := (hvr a).2.1; obtain ⟨M₂, hM₂⟩ := (hv a).2.1
    exact ⟨M₁ + M₂, fun x ↦ (abs_sub _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  have hsum_bdd : ∀ a, ∃ M, ∀ x, |vr a x + v a x| ≤ M := fun a ↦ by
    obtain ⟨M₁, hM₁⟩ := (hvr a).2.1; obtain ⟨M₂, hM₂⟩ := (hv a).2.1
    exact ⟨M₁ + M₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  let T2 : α → Ω → ℝ := fun a ω ↦ (1 + C_g * K) *
    Real.sqrt (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) *
    Real.sqrt (measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω))
  have hT2_int : ∀ a, Integrable (T2 a) (P.restrict E) := fun a ↦ by
    have hm1 := hmem_pair _ ((hdiff_meas a).pow_const 2) (by
      obtain ⟨M, hM⟩ := hdiff_bdd a
      exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)
    have hm2 := hmem_pair _ ((hsum_meas a).pow_const 2) (by
      obtain ⟨M, hM⟩ := hsum_bdd a
      exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)
    have ham : AEStronglyMeasurable (T2 a) (P.restrict E) :=
      (aestronglyMeasurable_const.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hm1.aestronglyMeasurable)).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hm2.aestronglyMeasurable)
    have hdom : Integrable (fun ω ↦ (1 + C_g * K) *
        (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω) +
          measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω))) (P.restrict E) :=
      ((hm1.integrable one_le_two).add (hm2.integrable one_le_two)).const_mul (1 + C_g * K)
    refine hdom.mono' ham (ae_of_all _ fun ω ↦ ?_)
    have h1 : 0 ≤ measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω) :=
      measurePairing_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω) :=
      measurePairing_nonneg fun _ ↦ sq_nonneg _
    have hnn : 0 ≤ T2 a ω := by dsimp only [T2]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [T2]
    have hsq := sq_nonneg (Real.sqrt (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) -
      Real.sqrt (measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω)))
    rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
    nlinarith [show 0 ≤ 1 + C_g * K by positivity]
  rw [finAvg_integral hT2_int]
  have hsum_sq_avg : ∀ x, finAvg (fun a ↦ (vr a x + v a x) ^ 2) ≤ 4 * A₂ := fun x ↦ by
    refine (finAvg_mono fun a ↦ show (vr a x + v a x) ^ 2 ≤ 2 * (vr a x) ^ 2 + 2 * (v a x) ^ 2
      from by nlinarith [sq_nonneg (vr a x - v a x)]).trans ?_
    rw [finAvg_add, finAvg_const_mul, finAvg_const_mul]
    linarith [hvr_A₂ x, hv_A₂ x]
  have hpt : ∀ᵐ ω ∂(P.restrict E),
      finAvg (fun a ↦ T2 a ω) ≤ 2 * K * (1 + C_g * K) * Real.sqrt (L₂ * A₂) * d₀ := by
    filter_upwards [hEK_ae] with ω hYr
    have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
    have hpull : finAvg (fun a ↦ T2 a ω) = (1 + C_g * K) *
        finAvg (fun a ↦
          |Real.sqrt (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω))| *
            |Real.sqrt (measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω))|) := by
      dsimp only [T2]
      simp_rw [mul_assoc, finAvg_const_mul]
      congr 1; congr 1; ext a
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hpull]
    have hcs := finAvg_mul_le_sqrt_mul_sqrt
      (fun a ↦ Real.sqrt (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)))
      (fun a ↦ Real.sqrt (measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω)))
    have hsq1 : (fun a ↦ (Real.sqrt (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω))) ^ 2)
        = fun a ↦ measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω) := by
      ext a; exact Real.sq_sqrt (measurePairing_nonneg fun _ ↦ sq_nonneg _)
    have hsq2 : (fun a ↦ (Real.sqrt (measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω))) ^ 2)
        = fun a ↦ measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω) := by
      ext a; exact Real.sq_sqrt (measurePairing_nonneg fun _ ↦ sq_nonneg _)
    rw [hsq1, hsq2] at hcs
    have hb1 : finAvg (fun a ↦ measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) ≤
        K * (L₂ * d₀ ^ 2) := by
      rw [finAvg_measurePairing (fun a ↦ (hdiff_meas a).pow_const 2) (fun a ↦ by
        obtain ⟨M, hM⟩ := hdiff_bdd a
        exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)]
      have hle := measurePairing_mono (ν := X r ω)
        (measurable_finAvg fun a ↦ (hdiff_meas a).pow_const 2)
        ⟨L₂ * d₀ ^ 2, fun x ↦ by
          rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hdiff_sq x⟩
        measurable_const ⟨|L₂ * d₀ ^ 2|, fun _ ↦ le_rfl⟩ hdiff_sq
      rw [measurePairing_apply (fun _ ↦ L₂ * d₀ ^ 2), integral_const, smul_eq_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hYr (by positivity))
    have hb2 : finAvg (fun a ↦ measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω)) ≤
        K * (4 * A₂) := by
      rw [finAvg_measurePairing (fun a ↦ (hsum_meas a).pow_const 2) (fun a ↦ by
        obtain ⟨M, hM⟩ := hsum_bdd a
        exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)]
      have hle := measurePairing_mono (ν := X r ω)
        (measurable_finAvg fun a ↦ (hsum_meas a).pow_const 2)
        ⟨4 * A₂, fun x ↦ by
          rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hsum_sq_avg x⟩
        measurable_const ⟨|4 * A₂|, fun _ ↦ le_rfl⟩ hsum_sq_avg
      rw [measurePairing_apply (fun _ ↦ 4 * A₂), integral_const, smul_eq_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hYr (by positivity))
    have hprod := (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hb1) (Real.sqrt_le_sqrt hb2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans_eq (by
        rw [← Real.sqrt_mul (by positivity),
          show K * (L₂ * d₀ ^ 2) * (K * (4 * A₂)) = (2 * K * d₀) ^ 2 * (L₂ * A₂) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
  have hint_avg : Integrable (fun ω ↦ finAvg (fun a ↦ T2 a ω)) (P.restrict E) := by
    simp only [finAvg_def]; exact (integrable_finsetSum _ fun a _ ↦ hT2_int a).div_const _
  have hle := integral_mono_ae hint_avg
    (integrable_const (2 * K * (1 + C_g * K) * Real.sqrt (L₂ * A₂) * d₀)) hpt
  rw [integral_const, smul_eq_mul] at hle
  exact hle.trans (by
    nlinarith [show 0 ≤ 2 * K * (1 + C_g * K) * Real.sqrt (L₂ * A₂) * d₀ by positivity])

private lemma trotter_freeze_B3b_mode
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {C_g B₁ B₂ : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    {hi : EuclideanSpace ℝ (Fin d) → ℝ} (hhi_c2 : IsBoundedC2 hi)
    (hhi_sq : ∀ x, (hi x) ^ 2 ≤ C_g)
    (hB₁ : ∀ x, ‖fderiv ℝ hi x‖ ≤ B₁) (hB₂ : ∀ x, |Δ hi x| ≤ B₂)
    {α : Type*} [Fintype α] [Nonempty α]
    {v : α → EuclideanSpace ℝ (Fin d) → ℝ} (hv : ∀ a, IsBoundedC2 (v a))
    {A₂ G₄ L₂ d₀ : ℝ}
    (hv_A₂ : ∀ x, finAvg (fun a ↦ (v a x) ^ 2) ≤ A₂)
    (hv_G₄ : ∀ x, finAvg (fun a ↦ ‖fderiv ℝ (v a) x‖ ^ 4) ≤ G₄)
    (hv_L₂ : ∀ x, finAvg (fun a ↦ (Δ (v a) x) ^ 2) ≤ L₂)
    {s₁ r b : ℝ≥0} (hs₁r : s₁ ≤ r) (hrb : r ≤ b) (hdt_le : (r : ℝ) - (s₁ : ℝ) ≤ d₀)
    {E : Set Ω} {K : ℝ} (hK_nn : 0 ≤ K)
    (hEK_ae : ∀ᵐ ω ∂(P.restrict E), (X r ω).real Set.univ ≤ K ∧ (X s₁ ω).real Set.univ ≤ K) :
    let E₂ := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
    let Y₀ := μ.real Set.univ
    finAvg (fun a ↦ ∫ ω in E,
        |(measurePairing (fun x ↦ hi x * v a x) (X r ω) -
            measurePairing (fun x ↦ hi x * v a x) (X s₁ ω)) *
          (measurePairing (fun x ↦ hi x * v a x) (X r ω) +
            measurePairing (fun x ↦ hi x * v a x) (X s₁ ω))| ∂P) ≤
      Real.sqrt (4 * C_g * K ^ 2 * A₂) *
        Real.sqrt (2 * (C_g * A₂) * (Y₀ + C_g * E₂) * d₀ +
          2 * (3 * C_g * L₂ + 12 * B₁ ^ 2 * (1 + G₄) + 3 * B₂ ^ 2 * A₂) * E₂ * d₀ ^ 2) := by
  have : IsProbabilityMeasure P := hX.1
  set E₂ := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
  set Y₀ := μ.real Set.univ
  have hdt_nn : 0 ≤ (r : ℝ) - (s₁ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs₁r)
  have hA₂_nn : 0 ≤ A₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hv_A₂ 0)
  have hG₄_nn : 0 ≤ G₄ := (finAvg_nonneg fun _ ↦ by positivity).trans (hv_G₄ 0)
  have hL₂_nn : 0 ≤ L₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hv_L₂ 0)
  have hE₂_nn : 0 ≤ E₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hY₀_nn : 0 ≤ Y₀ := ENNReal.toReal_nonneg
  have hPE_le1 : (P.restrict E).real Set.univ ≤ 1 := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (s := E))).trans_eq
      ENNReal.toReal_one
  have hmem_pair : ∀ (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      MemLp (fun ω ↦ measurePairing f (X t ω)) 2 (P.restrict E) := fun t f hf hb ↦
    ((hX.2.2.2.2.1 f hf hb).2 t).restrict E
  let fi : α → EuclideanSpace ℝ (Fin d) → ℝ := fun a x ↦ hi x * v a x
  have hfi_c2 : ∀ a, IsBoundedC2 (fi a) := fun a ↦ isBoundedC2_mul hhi_c2 (hv a)
  have hv_sq_bdd : ∀ a, ∃ M, ∀ x, |(v a x) ^ 2| ≤ M := fun a ↦ by
    obtain ⟨M, hM⟩ := (hv a).2.1
    exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  let F : α → Ω → ℝ := fun a ω ↦ measurePairing (fi a) (X r ω) - measurePairing (fi a) (X s₁ ω)
  let G : α → Ω → ℝ := fun a ω ↦ measurePairing (fi a) (X r ω) + measurePairing (fi a) (X s₁ ω)
  have hF_L2 : ∀ a, MemLp (F a) 2 (P.restrict E) := fun a ↦
    (hmem_pair r (fi a) (hfi_c2 a).measurable (hfi_c2 a).2.1).sub
      (hmem_pair s₁ (fi a) (hfi_c2 a).measurable (hfi_c2 a).2.1)
  have hG_L2 : ∀ a, MemLp (G a) 2 (P.restrict E) := fun a ↦
    (hmem_pair r (fi a) (hfi_c2 a).measurable (hfi_c2 a).2.1).add
      (hmem_pair s₁ (fi a) (hfi_c2 a).measurable (hfi_c2 a).2.1)
  refine (finAvg_setIntegral_mul_le hF_L2 hG_L2).trans ?_
  have hG_bd : finAvg (fun a ↦ ∫ ω in E, (G a ω) ^ 2 ∂P) ≤ 4 * C_g * K ^ 2 * A₂ := by
    have hdom : ∀ a, Integrable (fun ω ↦
        2 * (K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X r ω)) +
        2 * (K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω)))
        (P.restrict E) := fun a ↦
      (((hmem_pair r _ ((hv a).measurable.pow_const 2) (hv_sq_bdd a)).integrable
        one_le_two).const_mul _ |>.const_mul 2).add
      (((hmem_pair s₁ _ ((hv a).measurable.pow_const 2) (hv_sq_bdd a)).integrable
        one_le_two).const_mul _ |>.const_mul 2)
    have hsq_fi : ∀ (t : ℝ≥0) (ω : Ω) (a : α), (X t ω).real Set.univ ≤ K →
        (measurePairing (fi a) (X t ω)) ^ 2 ≤
        K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X t ω) := fun t ω a hYt ↦ by
      have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
      have h1 := sq_measurePairing_le (ν := X t ω) (hfi_c2 a).measurable (hfi_c2 a).2.1
      have hfi_sq_bdd : ∃ M, ∀ x, |(fi a x) ^ 2| ≤ M := by
        obtain ⟨M, hM⟩ := (hfi_c2 a).2.1
        exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
      have hcg_v2_meas : Measurable (fun x ↦ C_g * (v a x) ^ 2) :=
        measurable_const.mul ((hv a).measurable.pow_const 2)
      have hcg_v2_bdd : ∃ M, ∀ x, |C_g * (v a x) ^ 2| ≤ M := by
        obtain ⟨M, hM⟩ := hv_sq_bdd a
        exact ⟨C_g * max M 0, fun x ↦ by
          rw [abs_mul, abs_of_nonneg hCg_nn]
          exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left _ _)) hCg_nn⟩
      have h2 := measurePairing_mono (ν := X t ω)
        ((hfi_c2 a).measurable.pow_const 2) hfi_sq_bdd hcg_v2_meas hcg_v2_bdd
        (fun x ↦ by
          dsimp only [fi]; rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hhi_sq x) (sq_nonneg _))
      rw [measurePairing_const_mul] at h2
      calc (measurePairing (fi a) (X t ω)) ^ 2
          ≤ (X t ω).real Set.univ * measurePairing (fun x ↦ (fi a x) ^ 2) (X t ω) := h1
        _ ≤ K * (C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X t ω)) :=
            mul_le_mul hYt h2 (measurePairing_nonneg fun _ ↦ sq_nonneg _) hK_nn
        _ = K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X t ω) := by ring
    have h1 : ∀ a, ∫ ω in E, (G a ω) ^ 2 ∂P ≤
        ∫ ω in E, (2 * (K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X r ω)) +
          2 * (K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω))) ∂P := fun a ↦ by
      refine integral_mono_ae (hG_L2 a).integrable_sq (hdom a) ?_
      filter_upwards [hEK_ae] with ω ⟨hYr, hYs₁⟩
      have hsr := hsq_fi r ω a hYr
      have hss := hsq_fi s₁ ω a hYs₁
      dsimp only [G]
      nlinarith [sq_nonneg (measurePairing (fi a) (X r ω) - measurePairing (fi a) (X s₁ ω))]
    refine (finAvg_mono h1).trans ?_
    rw [finAvg_integral hdom]
    have hpt : ∀ᵐ ω ∂(P.restrict E),
        finAvg (fun a ↦ 2 * (K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X r ω)) +
          2 * (K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω))) ≤
        4 * C_g * K ^ 2 * A₂ := by
      filter_upwards [hEK_ae] with ω ⟨hYr, hYs₁⟩
      have hbd_t : ∀ (t : ℝ≥0), (X t ω).real Set.univ ≤ K →
          finAvg (fun a ↦ measurePairing (fun x ↦ (v a x) ^ 2) (X t ω)) ≤ K * A₂ :=
        fun t hYt ↦ by
          have : IsFiniteMeasure (X t ω) := hX.2.2.1 t ω
          rw [finAvg_measurePairing (fun a ↦ (hv a).measurable.pow_const 2) hv_sq_bdd]
          have hle := measurePairing_mono (ν := X t ω)
            (measurable_finAvg fun a ↦ (hv a).measurable.pow_const 2)
            ⟨A₂, fun x ↦ by
              rw [abs_of_nonneg (finAvg_nonneg fun _ ↦ sq_nonneg _)]; exact hv_A₂ x⟩
            measurable_const ⟨|A₂|, fun _ ↦ le_rfl⟩ hv_A₂
          rw [measurePairing_apply (fun _ ↦ A₂), integral_const, smul_eq_mul] at hle
          exact hle.trans (mul_le_mul_of_nonneg_right hYt hA₂_nn)
      rw [finAvg_add, finAvg_const_mul, finAvg_const_mul, finAvg_const_mul, finAvg_const_mul]
      have hr := hbd_t r hYr
      have hs := hbd_t s₁ hYs₁
      have hKC_nn : 0 ≤ K * C_g := mul_nonneg hK_nn hCg_nn
      nlinarith
    have hint_avg : Integrable (fun ω ↦ finAvg (fun a ↦
        2 * (K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X r ω)) +
        2 * (K * C_g * measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω))))
        (P.restrict E) := by
      simp only [finAvg_def]; exact (integrable_finsetSum _ fun a _ ↦ hdom a).div_const _
    have hle := integral_mono_ae hint_avg (integrable_const (4 * C_g * K ^ 2 * A₂)) hpt
    rw [integral_const, smul_eq_mul] at hle
    exact hle.trans (by nlinarith [show 0 ≤ 4 * C_g * K ^ 2 * A₂ by positivity])
  have hF_bd : finAvg (fun a ↦ ∫ ω in E, (F a ω) ^ 2 ∂P) ≤
      2 * (C_g * A₂) * (Y₀ + C_g * E₂) * d₀ +
        2 * (3 * C_g * L₂ + 12 * B₁ ^ 2 * (1 + G₄) + 3 * B₂ ^ 2 * A₂) * E₂ * d₀ ^ 2 := by
    have hfi_A2 : ∀ x, finAvg (fun a ↦ (fi a x) ^ 2) ≤ C_g * A₂ := fun x ↦ by
      have heq : (fun a ↦ (fi a x) ^ 2) = fun a ↦ (hi x) ^ 2 * (v a x) ^ 2 := by
        ext a; dsimp only [fi]; ring
      rw [heq, finAvg_const_mul]
      exact mul_le_mul (hhi_sq x) (hv_A₂ x) (finAvg_nonneg fun _ ↦ sq_nonneg _) hCg_nn
    have hfi_L2 : ∀ x, finAvg (fun a ↦ (Δ (fi a) x) ^ 2) ≤
        3 * C_g * L₂ + 12 * B₁ ^ 2 * (1 + G₄) + 3 * B₂ ^ 2 * A₂ := fun x ↦ by
      have hpt : ∀ a, (Δ (fi a) x) ^ 2 ≤
          3 * C_g * (Δ (v a) x) ^ 2 +
          12 * B₁ ^ 2 * (1 + ‖fderiv ℝ (v a) x‖ ^ 4) +
          3 * B₂ ^ 2 * (v a x) ^ 2 := fun a ↦ by
        have hlap : Δ (fi a) x = hi x * Δ (v a) x +
            2 * ⟪∇ hi x, ∇ (v a) x⟫_ℝ + Δ hi x * v a x := by
          rw [hhi_c2.1.contDiffAt.laplacian_fun_mul (hv a).1.contDiffAt]; ring
        rw [hlap]
        have h3 : (hi x * Δ (v a) x + 2 * ⟪∇ hi x, ∇ (v a) x⟫_ℝ + Δ hi x * v a x) ^ 2 ≤
            3 * (hi x * Δ (v a) x) ^ 2 + 3 * (2 * ⟪∇ hi x, ∇ (v a) x⟫_ℝ) ^ 2 +
            3 * (Δ hi x * v a x) ^ 2 := by
          nlinarith [sq_nonneg (hi x * Δ (v a) x - 2 * ⟪∇ hi x, ∇ (v a) x⟫_ℝ),
            sq_nonneg (2 * ⟪∇ hi x, ∇ (v a) x⟫_ℝ - Δ hi x * v a x),
            sq_nonneg (Δ hi x * v a x - hi x * Δ (v a) x)]
        have ht1 : (hi x * Δ (v a) x) ^ 2 ≤ C_g * (Δ (v a) x) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (hhi_sq x) (sq_nonneg _)
        have ht2 : (2 * ⟪∇ hi x, ∇ (v a) x⟫_ℝ) ^ 2 ≤
            4 * B₁ ^ 2 * (1 + ‖fderiv ℝ (v a) x‖ ^ 4) := by
          have hin : |⟪∇ hi x, ∇ (v a) x⟫_ℝ| ≤ B₁ * ‖fderiv ℝ (v a) x‖ := by
            refine (abs_real_inner_le_norm _ _).trans ?_
            dsimp only [gradient]
            rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
            exact mul_le_mul_of_nonneg_right (hB₁ x) (norm_nonneg _)
          have hsq_in : ⟪∇ hi x, ∇ (v a) x⟫_ℝ ^ 2 ≤ B₁ ^ 2 * ‖fderiv ℝ (v a) x‖ ^ 2 := by
            have h := pow_le_pow_left₀ (abs_nonneg _) hin 2
            rw [sq_abs, mul_pow] at h; exact h
          have hpow4 : ‖fderiv ℝ (v a) x‖ ^ 2 ≤ 1 + ‖fderiv ℝ (v a) x‖ ^ 4 := by
            nlinarith [sq_nonneg (‖fderiv ℝ (v a) x‖ ^ 2 - 1)]
          nlinarith [sq_nonneg B₁]
        have ht3 : (Δ hi x * v a x) ^ 2 ≤ B₂ ^ 2 * (v a x) ^ 2 := by
          rw [mul_pow]
          have hΔh : (Δ hi x) ^ 2 ≤ B₂ ^ 2 := by
            have h := pow_le_pow_left₀ (abs_nonneg _) (hB₂ x) 2
            rwa [sq_abs] at h
          exact mul_le_mul_of_nonneg_right hΔh (sq_nonneg _)
        linarith
      refine (finAvg_mono hpt).trans ?_
      rw [finAvg_add, finAvg_add, finAvg_const_mul, finAvg_const_mul, finAvg_const_mul,
        finAvg_add, finAvg_const]
      have h1 := hv_L₂ x
      have h2 := hv_G₄ x
      have h3 := hv_A₂ x
      nlinarith [sq_nonneg B₁, sq_nonneg B₂]
    have hsub_le : ∀ a, ∫ ω in E, (F a ω) ^ 2 ∂P ≤
        ∫ ω, (measurePairing (fi a) (X r ω) - measurePairing (fi a) (X s₁ ω)) ^ 2 ∂P :=
      fun a ↦ setIntegral_le_integral
        (((hX.2.2.2.2.1 (fi a) (hfi_c2 a).measurable (hfi_c2 a).2.1).2 r).sub
          ((hX.2.2.2.2.1 (fi a) (hfi_c2 a).measurable (hfi_c2 a).2.1).2 s₁)).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    refine (finAvg_mono hsub_le).trans ?_
    exact (hX.finAvg_integral_sq_measurePairing_sub_le hg hCg_nn hCg
      hfi_c2 hfi_A2 hfi_L2 hs₁r hrb).trans (add_le_add
      (mul_le_mul_of_nonneg_left hdt_le (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdt_nn hdt_le 2) (by positivity)))
  exact (mul_le_mul (Real.sqrt_le_sqrt hF_bd) (Real.sqrt_le_sqrt hG_bd)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

/-- Uniform-in-`r` time-freezing bound for `exp(-⟨v_r, X_r⟩) * modeQuadForm h v_r (X_r)` vs
`exp(-⟨v, X_{s₁}⟩) * modeQuadForm h v (X_{s₁})` on a bounded-mass event `{Y ≤ K}`. -/
theorem IsSuperprocessMartingaleSolution.trotter_freeze_slice_le
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {C_g B₁ B₂ : ℝ} (hCg_nn : 0 ≤ C_g) (hCg : ∀ p, |g p| ≤ C_g)
    (hh_c2 : ∀ i, IsBoundedC2 (h i))
    (hsum_sq : ∀ x, ∑ i : Fin (N + 1), (h i x) ^ 2 ≤ C_g)
    (hB₁ : ∀ i x, ‖fderiv ℝ (h i) x‖ ≤ B₁) (hB₂ : ∀ i x, |Δ (h i) x| ≤ B₂)
    {α : Type*} [Fintype α] [Nonempty α]
    {w : α → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ a, IsBoundedC2 (w a))
    (hw_nn : ∀ a x, 0 ≤ w a x)
    {A₂ A₄ G₄ L₂ : ℝ}
    (hA₂ : ∀ x, finAvg (fun a ↦ (w a x) ^ 2) ≤ A₂)
    (hA₄ : ∀ x, finAvg (fun a ↦ (w a x) ^ 4) ≤ A₄)
    (hG₄ : ∀ x, finAvg (fun a ↦ ‖fderiv ℝ (w a) x‖ ^ 4) ≤ G₄)
    (hL₂ : ∀ x, finAvg (fun a ↦ (Δ (w a) x) ^ 2) ≤ L₂)
    {s₁ r s₂ b : ℝ≥0} (hs₁r : s₁ ≤ r) (hrs₂ : r ≤ s₂) (hs₂b : s₂ ≤ b)
    {E : Set Ω} (hE : MeasurableSet E) {K : ℝ} (hK_nn : 0 ≤ K)
    (hEK : ∀ᵐ ω ∂P, ω ∈ E → (X r ω).real Set.univ ≤ K ∧ (X s₁ ω).real Set.univ ≤ K) :
    let vr := fun a ↦ heatSemigroupApply (s₂ - r) (w a)
    let v := fun a ↦ heatSemigroupApply (s₂ - s₁) (w a)
    let d₀ : ℝ := (s₂ : ℝ) - (s₁ : ℝ)
    let E₂ := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
    let Y₀ := μ.real Set.univ
    finAvg (fun a ↦ ∫ ω in E,
        |Real.exp (-measurePairing (vr a) (X r ω)) * modeQuadForm h (vr a) (X r ω) -
          Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ∂P) ≤
      (1 + C_g * K) * Real.sqrt (K ^ 2 * A₄) *
        Real.sqrt (2 * K ^ 2 * L₂ * d₀ ^ 2 +
          4 * A₂ * (Y₀ + C_g * E₂) * d₀ + 4 * L₂ * E₂ * d₀ ^ 2) +
      2 * K * (1 + C_g * K) * Real.sqrt (L₂ * A₂) * d₀ +
      Real.sqrt (A₄ * (Y₀ + C_g * E₂) * d₀) + (A₂ + L₂ + 1 + G₄) * Y₀ * d₀ +
      ((N + 1 : ℕ) : ℝ) * Real.sqrt (4 * C_g * K ^ 2 * A₂) *
        Real.sqrt (2 * (C_g * A₂) * (Y₀ + C_g * E₂) * d₀ +
          2 * (3 * C_g * L₂ + 12 * B₁ ^ 2 * (1 + G₄) + 3 * B₂ ^ 2 * A₂) * E₂ * d₀ ^ 2) := by
  have : IsProbabilityMeasure P := hX.1
  set vr := fun a ↦ heatSemigroupApply (s₂ - r) (w a)
  set v := fun a ↦ heatSemigroupApply (s₂ - s₁) (w a)
  set d₀ : ℝ := (s₂ : ℝ) - (s₁ : ℝ)
  set E₂ := ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P
  set Y₀ := μ.real Set.univ
  have hs₁s₂ : s₁ ≤ s₂ := hs₁r.trans hrs₂
  have hd₀_nn : 0 ≤ d₀ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs₁s₂)
  have hrb : r ≤ b := hrs₂.trans hs₂b
  have hdt_le : (r : ℝ) - (s₁ : ℝ) ≤ d₀ := by
    have : (r : ℝ) ≤ (s₂ : ℝ) := hrs₂
    dsimp only [d₀]; linarith
  have hdt_nn : 0 ≤ (r : ℝ) - (s₁ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs₁r)
  have hA₂_nn : 0 ≤ A₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hA₂ 0)
  have hA₄_nn : 0 ≤ A₄ := (finAvg_nonneg fun _ ↦ by positivity).trans (hA₄ 0)
  have hG₄_nn : 0 ≤ G₄ := (finAvg_nonneg fun _ ↦ by positivity).trans (hG₄ 0)
  have hL₂_nn : 0 ≤ L₂ := (finAvg_nonneg fun _ ↦ sq_nonneg _).trans (hL₂ 0)
  have hE₂_nn : 0 ≤ E₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hY₀_nn : 0 ≤ Y₀ := ENNReal.toReal_nonneg
  have hvr_bds := finAvg_heatSemigroupApply_bounds hw hA₂ hA₄ hG₄ hL₂ (s₂ - r)
  have hv_bds := finAvg_heatSemigroupApply_bounds hw hA₂ hA₄ hG₄ hL₂ (s₂ - s₁)
  have hvr_nn : ∀ a x, 0 ≤ vr a x := fun a x ↦ heatSemigroupApply_nonneg (hw_nn a) (s₂ - r) x
  have hv_nn : ∀ a x, 0 ≤ v a x := fun a x ↦ heatSemigroupApply_nonneg (hw_nn a) (s₂ - s₁) x
  have hh_sq : ∀ i x, (h i x) ^ 2 ≤ C_g := fun i x ↦
    (Finset.single_le_sum (f := fun j : Fin (N + 1) ↦ (h j x) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hsum_sq x)
  have hh_bdd : ∀ i x, |h i x| ≤ Real.sqrt C_g := fun i x ↦ by
    have hsq : |h i x| ^ 2 ≤ (Real.sqrt C_g) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hCg_nn]; exact hh_sq i x
    nlinarith [abs_nonneg (h i x), Real.sqrt_nonneg C_g]
  have hdiff_sq : ∀ x, finAvg (fun a ↦ (vr a x - v a x) ^ 2) ≤ L₂ * d₀ ^ 2 := fun x ↦ by
    have hτ : s₂ - r ≤ s₂ - s₁ := tsub_le_tsub_left hs₁r s₂
    have heq : (fun a ↦ (vr a x - v a x) ^ 2) =
        fun a ↦ (heatSemigroupApply (s₂ - s₁) (w a) x -
          heatSemigroupApply (s₂ - r) (w a) x) ^ 2 := by ext a; dsimp only [vr, v]; ring
    rw [heq]
    refine (finAvg_sq_heatSemigroupApply_sub_le hw hL₂ hτ x).trans ?_
    have hsub : ((s₂ - s₁ : ℝ≥0) : ℝ) - ((s₂ - r : ℝ≥0) : ℝ) = (r : ℝ) - (s₁ : ℝ) := by
      rw [NNReal.coe_sub hs₁s₂, NNReal.coe_sub hrs₂]; ring
    rw [hsub]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdt_nn hdt_le 2) hL₂_nn
  have hEK_ae : ∀ᵐ ω ∂(P.restrict E), (X r ω).real Set.univ ≤ K ∧ (X s₁ ω).real Set.univ ≤ K :=
    (ae_restrict_iff' hE).mpr hEK
  have hmem_pair : ∀ (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      Measurable f → (∃ M, ∀ x, |f x| ≤ M) →
      MemLp (fun ω ↦ measurePairing f (X t ω)) 2 (P.restrict E) := fun t f hf hb ↦
    ((hX.2.2.2.2.1 f hf hb).2 t).restrict E
  have hvr_sq_bdd : ∀ a, ∃ M, ∀ x, |(vr a x) ^ 2| ≤ M := fun a ↦ by
    obtain ⟨M, hM⟩ := (hvr_bds.1 a).2.1
    exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  have hv_sq_bdd : ∀ a, ∃ M, ∀ x, |(v a x) ^ 2| ≤ M := fun a ↦ by
    obtain ⟨M, hM⟩ := (hv_bds.1 a).2.1
    exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
  have hdiff_meas : ∀ a, Measurable (fun x ↦ vr a x - v a x) := fun a ↦
    (hvr_bds.1 a).measurable.sub (hv_bds.1 a).measurable
  have hsum_meas : ∀ a, Measurable (fun x ↦ vr a x + v a x) := fun a ↦
    (hvr_bds.1 a).measurable.add (hv_bds.1 a).measurable
  have hdiff_bdd : ∀ a, ∃ M, ∀ x, |vr a x - v a x| ≤ M := fun a ↦ by
    obtain ⟨M₁, hM₁⟩ := (hvr_bds.1 a).2.1; obtain ⟨M₂, hM₂⟩ := (hv_bds.1 a).2.1
    exact ⟨M₁ + M₂, fun x ↦ (abs_sub _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  have hsum_bdd : ∀ a, ∃ M, ∀ x, |vr a x + v a x| ≤ M := fun a ↦ by
    obtain ⟨M₁, hM₁⟩ := (hvr_bds.1 a).2.1; obtain ⟨M₂, hM₂⟩ := (hv_bds.1 a).2.1
    exact ⟨M₁ + M₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x) (hM₂ x))⟩
  have hhi_v_c2 : ∀ i a, IsBoundedC2 (fun x ↦ h i x * v a x) := fun i a ↦
    isBoundedC2_mul (hh_c2 i) (hv_bds.1 a)
  let T1 : α → Ω → ℝ := fun a ω ↦ (1 + C_g * K) *
    |(measurePairing (vr a) (X r ω) - measurePairing (v a) (X s₁ ω)) *
      measurePairing (fun x ↦ (vr a x) ^ 2) (X r ω)|
  let T2 : α → Ω → ℝ := fun a ω ↦ (1 + C_g * K) *
    Real.sqrt (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) *
    Real.sqrt (measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω))
  let T3a : α → Ω → ℝ := fun a ω ↦
    |measurePairing (fun x ↦ (v a x) ^ 2) (X r ω) -
      measurePairing (fun x ↦ (v a x) ^ 2) (X s₁ ω)|
  let T3b : α → Ω → ℝ := fun a ω ↦ ∑ i : Fin (N + 1),
    |(measurePairing (fun x ↦ h i x * v a x) (X r ω) -
        measurePairing (fun x ↦ h i x * v a x) (X s₁ ω)) *
      (measurePairing (fun x ↦ h i x * v a x) (X r ω) +
        measurePairing (fun x ↦ h i x * v a x) (X s₁ ω))|
  have hT1_int : ∀ a, Integrable (T1 a) (P.restrict E) := fun a ↦ by
    have hF : MemLp (fun ω ↦ measurePairing (vr a) (X r ω) - measurePairing (v a) (X s₁ ω))
        2 (P.restrict E) :=
      (hmem_pair r (vr a) (hvr_bds.1 a).measurable (hvr_bds.1 a).2.1).sub
        (hmem_pair s₁ (v a) (hv_bds.1 a).measurable (hv_bds.1 a).2.1)
    have hG : MemLp (fun ω ↦ measurePairing (fun x ↦ (vr a x) ^ 2) (X r ω)) 2 (P.restrict E) :=
      hmem_pair r _ ((hvr_bds.1 a).measurable.pow_const 2) (hvr_sq_bdd a)
    have hm : Integrable (fun ω ↦
        |(measurePairing (vr a) (X r ω) - measurePairing (v a) (X s₁ ω)) *
          measurePairing (fun x ↦ (vr a x) ^ 2) (X r ω)|) (P.restrict E) := by
      simpa only [Pi.mul_apply, Real.norm_eq_abs] using (hF.integrable_mul hG).norm
    exact hm.const_mul (1 + C_g * K)
  have hT2_int : ∀ a, Integrable (T2 a) (P.restrict E) := fun a ↦ by
    have hm1 := hmem_pair r _ ((hdiff_meas a).pow_const 2) (by
      obtain ⟨M, hM⟩ := hdiff_bdd a
      exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)
    have hm2 := hmem_pair r _ ((hsum_meas a).pow_const 2) (by
      obtain ⟨M, hM⟩ := hsum_bdd a
      exact ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩)
    have ham : AEStronglyMeasurable (T2 a) (P.restrict E) :=
      (aestronglyMeasurable_const.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hm1.aestronglyMeasurable)).mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hm2.aestronglyMeasurable)
    have hdom : Integrable (fun ω ↦ (1 + C_g * K) *
        (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω) +
          measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω))) (P.restrict E) :=
      ((hm1.integrable one_le_two).add (hm2.integrable one_le_two)).const_mul (1 + C_g * K)
    refine hdom.mono' ham (ae_of_all _ fun ω ↦ ?_)
    have h1 : 0 ≤ measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω) :=
      measurePairing_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω) :=
      measurePairing_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [T2]; positivity)]
    dsimp only [T2]
    have hsq := sq_nonneg (Real.sqrt (measurePairing (fun x ↦ (vr a x - v a x) ^ 2) (X r ω)) -
      Real.sqrt (measurePairing (fun x ↦ (vr a x + v a x) ^ 2) (X r ω)))
    rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
    nlinarith [show 0 ≤ 1 + C_g * K by positivity]
  have hT3a_int : ∀ a, Integrable (T3a a) (P.restrict E) := fun a ↦
    ((hmem_pair r _ ((hv_bds.1 a).measurable.pow_const 2) (hv_sq_bdd a)).sub
      (hmem_pair s₁ _ ((hv_bds.1 a).measurable.pow_const 2) (hv_sq_bdd a))).abs.integrable
      one_le_two
  have hT3b_term_int : ∀ a i, Integrable (fun ω ↦
      |(measurePairing (fun x ↦ h i x * v a x) (X r ω) -
          measurePairing (fun x ↦ h i x * v a x) (X s₁ ω)) *
        (measurePairing (fun x ↦ h i x * v a x) (X r ω) +
          measurePairing (fun x ↦ h i x * v a x) (X s₁ ω))|) (P.restrict E) := fun a i ↦ by
    have hF : MemLp (fun ω ↦ measurePairing (fun x ↦ h i x * v a x) (X r ω) -
        measurePairing (fun x ↦ h i x * v a x) (X s₁ ω)) 2 (P.restrict E) :=
      (hmem_pair r _ (hhi_v_c2 i a).measurable (hhi_v_c2 i a).2.1).sub
        (hmem_pair s₁ _ (hhi_v_c2 i a).measurable (hhi_v_c2 i a).2.1)
    have hG : MemLp (fun ω ↦ measurePairing (fun x ↦ h i x * v a x) (X r ω) +
        measurePairing (fun x ↦ h i x * v a x) (X s₁ ω)) 2 (P.restrict E) :=
      (hmem_pair r _ (hhi_v_c2 i a).measurable (hhi_v_c2 i a).2.1).add
        (hmem_pair s₁ _ (hhi_v_c2 i a).measurable (hhi_v_c2 i a).2.1)
    simpa only [Pi.mul_apply, Real.norm_eq_abs] using (hF.integrable_mul hG).norm
  have hT3b_int : ∀ a, Integrable (T3b a) (P.restrict E) := fun a ↦
    integrable_finsetSum _ fun i _ ↦ hT3b_term_int a i
  have hsplit_int : ∀ a, ∫ ω in E,
      |Real.exp (-measurePairing (vr a) (X r ω)) * modeQuadForm h (vr a) (X r ω) -
        Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ∂P ≤
      ∫ ω in E, T1 a ω ∂P + ∫ ω in E, T2 a ω ∂P +
        ∫ ω in E, T3a a ω ∂P + ∫ ω in E, T3b a ω ∂P := fun a ↦ by
    have hpt : ∀ᵐ ω ∂(P.restrict E),
        |Real.exp (-measurePairing (vr a) (X r ω)) * modeQuadForm h (vr a) (X r ω) -
          Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)| ≤
        T1 a ω + T2 a ω + T3a a ω + T3b a ω := by
      filter_upwards [hEK_ae] with ω ⟨hYr, _⟩
      have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
      have : IsFiniteMeasure (X s₁ ω) := hX.2.2.1 s₁ ω
      exact trotter_freeze_pointwise_le hCg_nn hh_c2 hsum_sq (hvr_bds.1 a) (hv_bds.1 a)
        (hvr_nn a) (hv_nn a) hYr
    have hQ_am : ∀ (t : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ), IsBoundedC2 f →
        AEStronglyMeasurable (fun ω ↦ modeQuadForm h f (X t ω)) (P.restrict E) := fun t f hf ↦ by
      simp only [modeQuadForm_def]
      obtain ⟨M, hM⟩ := hf.2.1
      refine (hmem_pair t _ (hf.measurable.pow_const 2)
        ⟨M ^ 2, fun x ↦ by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM x) 2⟩
        ).aestronglyMeasurable.add ?_
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
      have hm_hf : Measurable (fun x ↦ h i x * f x) := (hh_c2 i).measurable.mul hf.measurable
      exact (hmem_pair t _ hm_hf
        ⟨Real.sqrt C_g * max M 0, fun x ↦ by
          rw [abs_mul]; exact mul_le_mul (hh_bdd i x) ((hM x).trans (le_max_left _ _))
            (abs_nonneg _) (Real.sqrt_nonneg _)⟩).aestronglyMeasurable.pow 2
    have hLHS_am : AEStronglyMeasurable (fun ω ↦
        |Real.exp (-measurePairing (vr a) (X r ω)) * modeQuadForm h (vr a) (X r ω) -
          Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)|)
        (P.restrict E) := by
      have h1 := (Real.continuous_exp.comp_aestronglyMeasurable
        (hmem_pair r (vr a) (hvr_bds.1 a).measurable (hvr_bds.1 a).2.1
          ).aestronglyMeasurable.neg).mul (hQ_am r (vr a) (hvr_bds.1 a))
      have h2 := (Real.continuous_exp.comp_aestronglyMeasurable
        (hmem_pair s₁ (v a) (hv_bds.1 a).measurable (hv_bds.1 a).2.1
          ).aestronglyMeasurable.neg).mul (hQ_am s₁ (v a) (hv_bds.1 a))
      exact continuous_abs.comp_aestronglyMeasurable (h1.sub h2)
    have h12 : Integrable (fun ω ↦ T1 a ω + T2 a ω) (P.restrict E) := (hT1_int a).add (hT2_int a)
    have h123 : Integrable (fun ω ↦ T1 a ω + T2 a ω + T3a a ω) (P.restrict E) :=
      h12.add (hT3a_int a)
    have hRHS_int : Integrable (fun ω ↦ T1 a ω + T2 a ω + T3a a ω + T3b a ω) (P.restrict E) :=
      h123.add (hT3b_int a)
    have hLHS_int : Integrable (fun ω ↦
        |Real.exp (-measurePairing (vr a) (X r ω)) * modeQuadForm h (vr a) (X r ω) -
          Real.exp (-measurePairing (v a) (X s₁ ω)) * modeQuadForm h (v a) (X s₁ ω)|)
        (P.restrict E) :=
      hRHS_int.mono' hLHS_am (by
        filter_upwards [hpt] with ω hω; rw [Real.norm_eq_abs, abs_abs]; exact hω)
    have hle := integral_mono_ae hLHS_int hRHS_int hpt
    rw [integral_add h123 (hT3b_int a), integral_add h12 (hT3a_int a),
      integral_add (hT1_int a) (hT2_int a)] at hle
    exact hle
  have hB1 := trotter_freeze_B1 hX hg hCg_nn hCg hvr_bds.1 hv_bds.1 hv_bds.2.1
    hvr_bds.2.2.1 hv_bds.2.2.2.2 hdiff_sq hs₁r hrb hdt_le hK_nn
    (hEK_ae.mono fun _ h ↦ h.1)
  have hB2 := trotter_freeze_B2 hX hCg_nn hvr_bds.1 hv_bds.1 hL₂_nn hd₀_nn hvr_bds.2.1 hv_bds.2.1
    hdiff_sq hK_nn (hEK_ae.mono fun _ h ↦ h.1)
  have hB3a : finAvg (fun a ↦ ∫ ω in E, T3a a ω ∂P) ≤
      Real.sqrt (A₄ * (Y₀ + C_g * E₂) * d₀) + (A₂ + L₂ + 1 + G₄) * Y₀ * d₀ := by
    have h1 : ∀ a, ∫ ω in E, T3a a ω ∂P ≤ ∫ ω, T3a a ω ∂P := fun a ↦
      setIntegral_le_integral
        ((((hX.2.2.2.2.1 _ ((hv_bds.1 a).measurable.pow_const 2) (hv_sq_bdd a)).2 r).sub
          ((hX.2.2.2.2.1 _ ((hv_bds.1 a).measurable.pow_const 2) (hv_sq_bdd a)).2 s₁)
          ).abs.integrable one_le_two)
        (ae_of_all _ fun _ ↦ abs_nonneg _)
    refine (finAvg_mono h1).trans ?_
    refine (hX.finAvg_integral_abs_measurePairing_sq_sub_le hg hCg_nn hCg
      hv_bds.1 hv_bds.2.1 hv_bds.2.2.1 hv_bds.2.2.2.1 hv_bds.2.2.2.2 hs₁r hrb).trans ?_
    exact add_le_add
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdt_le (by positivity)))
      (mul_le_mul_of_nonneg_left hdt_le (by positivity))
  have hB3b : finAvg (fun a ↦ ∫ ω in E, T3b a ω ∂P) ≤
      ((N + 1 : ℕ) : ℝ) * Real.sqrt (4 * C_g * K ^ 2 * A₂) *
        Real.sqrt (2 * (C_g * A₂) * (Y₀ + C_g * E₂) * d₀ +
          2 * (3 * C_g * L₂ + 12 * B₁ ^ 2 * (1 + G₄) + 3 * B₂ ^ 2 * A₂) * E₂ * d₀ ^ 2) := by
    have hsum_eq : finAvg (fun a ↦ ∫ ω in E, T3b a ω ∂P) =
        ∑ i : Fin (N + 1), finAvg (fun a ↦ ∫ ω in E,
          |(measurePairing (fun x ↦ h i x * v a x) (X r ω) -
              measurePairing (fun x ↦ h i x * v a x) (X s₁ ω)) *
            (measurePairing (fun x ↦ h i x * v a x) (X r ω) +
              measurePairing (fun x ↦ h i x * v a x) (X s₁ ω))| ∂P) := by
      have h1 : (fun a ↦ ∫ ω in E, T3b a ω ∂P) = fun a ↦ ∑ i : Fin (N + 1), ∫ ω in E,
          |(measurePairing (fun x ↦ h i x * v a x) (X r ω) -
              measurePairing (fun x ↦ h i x * v a x) (X s₁ ω)) *
            (measurePairing (fun x ↦ h i x * v a x) (X r ω) +
              measurePairing (fun x ↦ h i x * v a x) (X s₁ ω))| ∂P := by
        ext a; exact integral_finsetSum _ fun i _ ↦ hT3b_term_int a i
      rw [h1, finAvg_sum]
    rw [hsum_eq]
    refine (Finset.sum_le_sum fun i _ ↦ trotter_freeze_B3b_mode hX hg hCg_nn hCg (hh_c2 i)
      (hh_sq i) (hB₁ i) (hB₂ i) hv_bds.1 hv_bds.2.1 hv_bds.2.2.2.1 hv_bds.2.2.2.2
      hs₁r hrb hdt_le hK_nn hEK_ae).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  refine (finAvg_mono hsplit_int).trans ?_
  rw [finAvg_add, finAvg_add, finAvg_add]
  linarith

end TimeFreezingSlice

end ProbabilityTheory
