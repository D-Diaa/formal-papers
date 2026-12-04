module

public import PaperLib.Probability.HypoellipticDiffusion.SobolevExtension

/-!
# Distributional Sobolev Bootstrap and Local Smooth Density under Hörmander's Condition

This module lifts the local subelliptic a priori estimates of `LocalSubelliptic` and the Sobolev
operator infrastructure of `SobolevExtension` to distributional solutions of `L^* μ = 0`, proving
the Sobolev regularity gain `H^s → H^{s + ε}` and extracting a local $C^\infty$ Lebesgue density
around every point `x₀ ∈ EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `ProbabilityTheory.LocallyInSobolev`: predicate asserting that a measure `μ` agrees locally on
  `Metric.ball x₀ r` with an element of the Bessel-potential space `H^s`.
- `ProbabilityTheory.exists_weak_actCLM_in_sobolev`: Step A energy gain showing that a local
  distributional solution `v ∈ H^s` of `P^* v = 0` cut off by `η` has every weak diffusion
  derivative `X_k (η v)` in `H^s`.
- `ProbabilityTheory.exists_sobolev_gain_of_weak_actCLM`: Step B subelliptic gain bootstrapping
  `w ∈ H^s` with `X_k w ∈ H^s` and `P^* w = 0` locally to `χ w ∈ H^{s + ε}`.
- `ProbabilityTheory.exists_local_smooth_density_hormander`: local smooth density theorem for any
  infinitesimally invariant probability measure of a smooth Hörmander diffusion on
  `EuclideanSpace ℝ (Fin n)`.
-/

@[expose] public section

noncomputable section

open scoped Real ContDiff SchwartzMap FourierTransform BesselPotentialSpace
open MeasureTheory Filter Topology Real Set

namespace ProbabilityTheory

variable {n : ℕ}

/-! ### Private Sobolev composition and inner-product helpers -/

private lemma exists_bound_comp
    {T₁ T₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {s r t : ℝ}
    (h₁ : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T₁ u)‖ ≤
        C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 u‖)
    (h₂ : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (T₂ u)‖ ≤
        C₂ * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 ((T₁ ∘L T₂) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂
  exact ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun u ↦ (hb₁ (T₂ u)).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb₂ u) hC₁⟩

private lemma exists_bound_mono_domain
    {T : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    {s₁ s₂ t : ℝ} (hs : s₁ ≤ s₂)
    (hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s₁ 2 u‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 (T u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s₂ 2 u‖ := by
  obtain ⟨C, hC, hb⟩ := hT
  exact ⟨C, hC, fun u ↦ (hb u).trans
    (mul_le_mul_of_nonneg_left (norm_toBesselPotentialSpaceCLM_mono hs u) hC)⟩

private lemma re_integral_inner_add_left (a b w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ ((a + b) x) (w x)).re =
      (∫ x, inner ℂ (a x) (w x)).re + (∫ x, inner ℂ (b x) (w x)).re := by
  have h : (fun x ↦ inner ℂ ((a + b) x) (w x)) =
      fun x ↦ inner ℂ (a x) (w x) + inner ℂ (b x) (w x) := by
    ext x; rw [add_apply, inner_add_left]
  rw [h, integral_add (integrable_inner_schwartz a w) (integrable_inner_schwartz b w),
    Complex.add_re]

private lemma re_integral_inner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    (∫ x, inner ℂ ((∑ i ∈ s, f i) x) (w x)).re =
      ∑ i ∈ s, (∫ x, inner ℂ (f i x) (w x)).re := by
  have h : (fun x ↦ inner ℂ ((∑ i ∈ s, f i) x) (w x)) =
      fun x ↦ ∑ i ∈ s, inner ℂ (f i x) (w x) := by
    ext x; rw [sum_apply, sum_inner]
  rw [h, integral_finsetSum _ fun i _ ↦ integrable_inner_schwartz (f i) w, Complex.re_sum]

/-! ### Step A: Uniform energy estimate and weak diffusion derivatives in `H^s` -/

private lemma exists_uniform_energy_stepA_aux {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    {η ψ₀ ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hη₀ : ∀ x, η x * ψ₀ x = η x) (hη₁ : ∀ x, η x * ψ₁ x = η x)
    (h₀₁ : ∀ x, ψ₀ x * ψ₁ x = ψ₀ x) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : κ, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
            ((X k).actCLM (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
              (regBesselOp s 4 δ u)))‖ ≤
          C * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
              (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
                (regBesselOp s 4 δ
                  (SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ)
                    (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
                      (driftOfStratonovich X X₀_raw).div u))))‖ +
            ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) := by
  let X₀ := driftOfStratonovich X X₀_raw
  let P := sumOfSquaresOp X X₀ X₀.div
  let Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  let Mψ₁ := SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ)
  have hη₀c : ∀ x, realToComplex η x * realToComplex ψ₀ x = realToComplex η x := fun x ↦ by
    simp only [realToComplex_apply, ← Complex.ofReal_mul, hη₀]
  have hη₁c : ∀ x, realToComplex η x * realToComplex ψ₁ x = realToComplex η x := fun x ↦ by
    simp only [realToComplex_apply, ← Complex.ofReal_mul, hη₁]
  have h₀₁c : ∀ x, realToComplex ψ₀ x * realToComplex ψ₁ x = realToComplex ψ₀ x := fun x ↦ by
    simp only [realToComplex_apply, ← Complex.ofReal_mul, h₀₁]
  obtain ⟨Cη0, hCη0_nn, hCη0⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le 0 (realToComplex η)
  obtain ⟨Cdisj, hCdisj_nn, hCdisj⟩ :=
    exists_norm_disjoint_regBesselOp_le hη₀c hη₁c h₀₁c s 4 (s - 2)
  obtain ⟨CP2, hCP2_nn, hCP2⟩ := exists_norm_sumOfSquaresOp_le X X₀ X₀.div s
  obtain ⟨Cdiv0, hCdiv0_nn, hCdiv0⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le 0 (realToComplex X₀.div)
  obtain ⟨CX0, hCX0_nn, hCX0⟩ := exists_norm_comm_actCLM_cutoff_regBesselOp_le X₀ η s 4 s
  obtain ⟨CM0, hCM0_nn, hCM0⟩ :=
    exists_norm_comm_smulLeftCLM_cutoff_regBesselOp_le (realToComplex X₀.div) η s 4 s
  choose C1k hC1k_nn hC1k using fun k : κ ↦
    exists_norm_comm_actCLM_cutoff_regBesselOp_le (X k) η s 4 s
  choose C2k hC2k_nn hC2k using fun k : κ ↦
    exists_norm_comm_adjCLM_cutoff_regBesselOp_le (X k) η s 4 s
  choose C3k hC3k_nn hC3k using fun k : κ ↦
    exists_norm_doubleComm_adjCLM_actCLM_cutoff_regBesselOp_le (X k) η s 4 s
  choose Cdivk hCdivk_nn hCdivk using fun k : κ ↦
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le 0 (realToComplex (X k).div)
  let A_coef : ℝ :=
    Cη0 * (1 + Cdisj * CP2 + CX0 + CM0 + (1 / 2) * Cdiv0 * Cη0 +
      ∑ k : κ, (C2k k * Cdivk k + C3k k))
  let B_coef : ℝ := ∑ k : κ, (C1k k + C2k k)
  let Cq : ℝ := √(2 * A_coef + B_coef ^ 2)
  have hA_nn : 0 ≤ A_coef := by
    dsimp only [A_coef]
    refine mul_nonneg hCη0_nn ?_
    have hsum_nn : 0 ≤ ∑ k : κ, (C2k k * Cdivk k + C3k k) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg (hC2k_nn k) (hCdivk_nn k)) (hC3k_nn k)
    linarith only [hsum_nn, mul_nonneg hCdisj_nn hCP2_nn, mul_nonneg hCdiv0_nn hCη0_nn,
      hCX0_nn, hCM0_nn]
  refine ⟨Cq, Real.sqrt_nonneg _, fun k δ hδ u ↦ ?_⟩
  set Q := regBesselOp (n := n) s 4 δ
  set A := Mη ∘L Q
  set v := A u
  set r : ℝ := ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Mη (Q (Mψ₁ (P u))))‖ +
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖
  have hr_nn : 0 ≤ r := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hu_le_r : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ≤ r :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hPu_le_r : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Mη (Q (Mψ₁ (P u))))‖ ≤ r :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hv_le : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 v‖ ≤ Cη0 * r := by
    have hQ0 := norm_regBesselOp_le s 4 δ 0 u
    rw [zero_add] at hQ0
    calc ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Mη (Q u))‖
        ≤ Cη0 * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Q u)‖ := hCη0 _
      _ ≤ Cη0 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ :=
          mul_le_mul_of_nonneg_left hQ0 hCη0_nn
      _ ≤ Cη0 * r := mul_le_mul_of_nonneg_left hu_le_r hCη0_nn
  set q : ℝ := √(∑ j : κ, ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X j).actCLM v)‖ ^ 2)
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q ^ 2 =
      ∑ j : κ, ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X j).actCLM v)‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  have hXj_le_q : ∀ j : κ,
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X j).actCLM v)‖ ≤ q := fun j ↦ by
    have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X j).actCLM v)‖ ^ 2 ≤ q ^ 2 := by
      rw [hq_sq]
      exact Finset.single_le_sum (f := fun i : κ ↦
        ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X i).actCLM v)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hq_nn] at hrt
  have hsum_eq : q ^ 2 =
      (∫ x, inner ℂ (P v x) (v x)).re -
        (1 / 2) * (∫ x, inner ℂ
          (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) v x) (v x)).re := by
    rw [hq_sq]
    have hre : (∫ x, inner ℂ (P v x) (v x)).re =
        (∑ j : κ, (∫ x, inner ℂ ((X j).adjCLM ((X j).actCLM v) x) (v x)).re) +
        (∫ x, inner ℂ (X₀.actCLM v x) (v x)).re +
        (∫ x, inner ℂ
          (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) v x) (v x)).re := by
      rw [sumOfSquaresOp_apply, re_integral_inner_add_left, re_integral_inner_add_left,
        re_integral_inner_sum_left]
    have hdiag : ∀ j : κ,
        (∫ x, inner ℂ ((X j).adjCLM ((X j).actCLM v) x) (v x)).re =
          ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X j).actCLM v)‖ ^ 2 := fun j ↦ by
      rw [(X j).integral_inner_adjCLM, integral_inner_self_eq_norm_sobolev_zero, Complex.ofReal_re]
    simp_rw [hdiag] at hre
    have hskew := X₀.two_mul_re_integral_inner_actCLM_self v
    linarith only [hre, hskew]
  have hPv_split : P v =
      Mη (Q (Mψ₁ (P u))) + Mη (Q (P u - Mψ₁ (P u))) +
      (∑ j : κ, (((X j).adjCLM ∘L (X j).actCLM) ∘L A - A ∘L ((X j).adjCLM ∘L (X j).actCLM)) u) +
      (X₀.actCLM ∘L A - A ∘L X₀.actCLM) u +
      (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) ∘L A -
        A ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ)) u := by
    have hA_Pu : A (P u) = Mη (Q (Mψ₁ (P u))) + Mη (Q (P u - Mψ₁ (P u))) := by
      simp only [A, ContinuousLinearMap.comp_apply, map_sub]
      abel
    have hP_comm : P v - A (P u) =
        (∑ j : κ, (((X j).adjCLM ∘L (X j).actCLM) ∘L A -
          A ∘L ((X j).adjCLM ∘L (X j).actCLM)) u) +
        (X₀.actCLM ∘L A - A ∘L X₀.actCLM) u +
        (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) ∘L A -
          A ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ)) u := by
      dsimp only [P, v]
      rw [sumOfSquaresOp_apply, sumOfSquaresOp_apply, map_add, map_add, map_sum]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, Finset.sum_sub_distrib]
      abel
    have hsplit0 : P v = A (P u) + (P v - A (P u)) := by abel
    rw [hsplit0, hP_comm, hA_Pu]
    abel
  have hb_main : (∫ x, inner ℂ (Mη (Q (Mψ₁ (P u))) x) (v x)).re ≤ Cη0 * r ^ 2 := by
    have h := re_integral_inner_le_sobolev 0 (Mη (Q (Mψ₁ (P u)))) v
    rw [neg_zero] at h
    calc _ ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Mη (Q (Mψ₁ (P u))))‖ *
            ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 v‖ := h
      _ ≤ r * (Cη0 * r) := mul_le_mul hPu_le_r hv_le (norm_nonneg _) hr_nn
      _ = Cη0 * r ^ 2 := by ring
  have hb_disj : (∫ x, inner ℂ (Mη (Q (P u - Mψ₁ (P u))) x) (v x)).re ≤
      Cη0 * (Cdisj * CP2) * r ^ 2 := by
    have h := re_integral_inner_le_sobolev 0 (Mη (Q (P u - Mψ₁ (P u)))) v
    rw [neg_zero] at h
    have hd : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Mη (Q (P u - Mψ₁ (P u))))‖ ≤
        Cdisj * CP2 * r := by
      have h1 := hCdisj δ hδ (P u)
      have h0 : s - 2 - (s - 2) = 0 := by ring
      rw [h0] at h1
      calc _ ≤ Cdisj * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 2) 2 (P u)‖ := h1
        _ ≤ Cdisj * (CP2 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :=
            mul_le_mul_of_nonneg_left (hCP2 u) hCdisj_nn
        _ ≤ Cdisj * (CP2 * r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le_r hCP2_nn) hCdisj_nn
        _ = Cdisj * CP2 * r := by ring
    calc _ ≤ (Cdisj * CP2 * r) * (Cη0 * r) :=
          h.trans (mul_le_mul hd hv_le (norm_nonneg _) (by positivity))
      _ = Cη0 * (Cdisj * CP2) * r ^ 2 := by ring
  have hb_X0 : (∫ x, inner ℂ ((X₀.actCLM ∘L A - A ∘L X₀.actCLM) u x) (v x)).re ≤
      Cη0 * CX0 * r ^ 2 := by
    have h := re_integral_inner_le_sobolev 0 ((X₀.actCLM ∘L A - A ∘L X₀.actCLM) u) v
    rw [neg_zero] at h
    have h1 := hCX0 δ hδ u
    rw [sub_self] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hu_le_r hCX0_nn)
    calc _ ≤ (CX0 * r) * (Cη0 * r) :=
          h.trans (mul_le_mul h2 hv_le (norm_nonneg _) (mul_nonneg hCX0_nn hr_nn))
      _ = Cη0 * CX0 * r ^ 2 := by ring
  have hb_M0 : (∫ x, inner ℂ ((SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) ∘L A -
      A ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ)) u x) (v x)).re ≤
      Cη0 * CM0 * r ^ 2 := by
    have h := re_integral_inner_le_sobolev 0
      ((SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) ∘L A -
        A ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ)) u) v
    rw [neg_zero] at h
    have h1 := hCM0 δ hδ u
    rw [sub_self] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hu_le_r hCM0_nn)
    calc _ ≤ (CM0 * r) * (Cη0 * r) :=
          h.trans (mul_le_mul h2 hv_le (norm_nonneg _) (mul_nonneg hCM0_nn hr_nn))
      _ = Cη0 * CM0 * r ^ 2 := by ring
  have hb_div0 : -(1 / 2) * (∫ x, inner ℂ
      (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) v x) (v x)).re ≤
      (1 / 2) * Cdiv0 * Cη0 ^ 2 * r ^ 2 := by
    have h := neg_re_integral_inner_le_sobolev 0
      (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) v) v
    rw [neg_zero] at h
    have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
        (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) v)‖ ≤ Cdiv0 * (Cη0 * r) :=
      (hCdiv0 v).trans (mul_le_mul_of_nonneg_left hv_le hCdiv0_nn)
    have h2 : -(∫ x, inner ℂ
        (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) v x) (v x)).re ≤
        Cdiv0 * Cη0 ^ 2 * r ^ 2 := by
      calc _ ≤ (Cdiv0 * (Cη0 * r)) * (Cη0 * r) :=
            h.trans (mul_le_mul h1 hv_le (norm_nonneg _) (by positivity))
        _ = Cdiv0 * Cη0 ^ 2 * r ^ 2 := by ring
    linarith only [h2]
  have hb_quad_k : ∀ j : κ,
      (∫ x, inner ℂ ((((X j).adjCLM ∘L (X j).actCLM) ∘L A -
          A ∘L ((X j).adjCLM ∘L (X j).actCLM)) u x) (v x)).re ≤
        (C1k j + C2k j) * q * r + Cη0 * (C2k j * Cdivk j + C3k j) * r ^ 2 := fun j ↦ by
    set L₁ := (X j).actCLM ∘L A - A ∘L (X j).actCLM
    set L₂ := (X j).adjCLM ∘L A - A ∘L (X j).adjCLM
    have hcomm_j : (((X j).adjCLM ∘L (X j).actCLM) ∘L A -
          A ∘L ((X j).adjCLM ∘L (X j).actCLM)) u =
        (X j).adjCLM (L₁ u) + (X j).actCLM (L₂ u) +
          (L₂ ∘L (X j).actCLM - (X j).actCLM ∘L L₂) u := by
      simp only [L₁, L₂, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [hcomm_j, re_integral_inner_add_left, re_integral_inner_add_left]
    have ht1 : (∫ x, inner ℂ ((X j).adjCLM (L₁ u) x) (v x)).re ≤ C1k j * q * r := by
      rw [(X j).integral_inner_adjCLM]
      have h := re_integral_inner_le_sobolev 0 (L₁ u) ((X j).actCLM v)
      rw [neg_zero] at h
      have hL1 := hC1k j δ hδ u
      rw [sub_self] at hL1
      have hL1r := hL1.trans (mul_le_mul_of_nonneg_left hu_le_r (hC1k_nn j))
      calc _ ≤ (C1k j * r) * q :=
            h.trans (mul_le_mul hL1r (hXj_le_q j) (norm_nonneg _) (mul_nonneg (hC1k_nn j) hr_nn))
        _ = C1k j * q * r := by ring
    have ht2 : (∫ x, inner ℂ ((X j).actCLM (L₂ u) x) (v x)).re ≤
        C2k j * q * r + Cη0 * (C2k j * Cdivk j) * r ^ 2 := by
      rw [(X j).integral_inner_actCLM]
      have h := re_integral_inner_le_sobolev 0 (L₂ u) ((X j).adjCLM v)
      rw [neg_zero] at h
      have hL2 := hC2k j δ hδ u
      rw [sub_self] at hL2
      have hL2r := hL2.trans (mul_le_mul_of_nonneg_left hu_le_r (hC2k_nn j))
      have hadjv : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X j).adjCLM v)‖ ≤
          q + Cdivk j * (Cη0 * r) := by
        rw [(X j).adjCLM_apply, map_sub, map_neg]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
        exact add_le_add (hXj_le_q j)
          ((hCdivk j v).trans (mul_le_mul_of_nonneg_left hv_le (hCdivk_nn j)))
      calc _ ≤ (C2k j * r) * (q + Cdivk j * (Cη0 * r)) :=
            h.trans (mul_le_mul hL2r hadjv (norm_nonneg _) (mul_nonneg (hC2k_nn j) hr_nn))
        _ = C2k j * q * r + Cη0 * (C2k j * Cdivk j) * r ^ 2 := by ring
    have ht3 : (∫ x, inner ℂ ((L₂ ∘L (X j).actCLM - (X j).actCLM ∘L L₂) u x) (v x)).re ≤
        Cη0 * C3k j * r ^ 2 := by
      have h := re_integral_inner_le_sobolev 0 ((L₂ ∘L (X j).actCLM - (X j).actCLM ∘L L₂) u) v
      rw [neg_zero] at h
      have hL3 := hC3k j δ hδ u
      rw [sub_self] at hL3
      have hL3r := hL3.trans (mul_le_mul_of_nonneg_left hu_le_r (hC3k_nn j))
      calc _ ≤ (C3k j * r) * (Cη0 * r) :=
            h.trans (mul_le_mul hL3r hv_le (norm_nonneg _) (mul_nonneg (hC3k_nn j) hr_nn))
        _ = Cη0 * C3k j * r ^ 2 := by ring
    linarith only [ht1, ht2, ht3]
  have hq_quad : q ^ 2 ≤ A_coef * r ^ 2 + B_coef * q * r := by
    rw [hsum_eq, hPv_split, re_integral_inner_add_left, re_integral_inner_add_left,
      re_integral_inner_add_left, re_integral_inner_add_left, re_integral_inner_sum_left]
    have hsum_k : (∑ j : κ, (∫ x, inner ℂ ((((X j).adjCLM ∘L (X j).actCLM) ∘L A -
          A ∘L ((X j).adjCLM ∘L (X j).actCLM)) u x) (v x)).re) ≤
        B_coef * q * r + Cη0 * (∑ j : κ, (C2k j * Cdivk j + C3k j)) * r ^ 2 := by
      calc _ ≤ ∑ j : κ, ((C1k j + C2k j) * q * r +
              Cη0 * (C2k j * Cdivk j + C3k j) * r ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hb_quad_k j
        _ = (∑ j : κ, (C1k j + C2k j)) * q * r +
              Cη0 * (∑ j : κ, (C2k j * Cdivk j + C3k j)) * r ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
    have hA_expand : A_coef * r ^ 2 =
        Cη0 * r ^ 2 + Cη0 * (Cdisj * CP2) * r ^ 2 + Cη0 * CX0 * r ^ 2 + Cη0 * CM0 * r ^ 2 +
        (1 / 2) * Cdiv0 * Cη0 ^ 2 * r ^ 2 +
        Cη0 * (∑ j : κ, (C2k j * Cdivk j + C3k j)) * r ^ 2 := by
      dsimp only [A_coef]; ring
    linarith only [hb_main, hb_disj, hb_X0, hb_M0, hb_div0, hsum_k, hA_expand]
  exact (hXj_le_q k).trans (real_quad_le hq_nn hr_nn hA_nn hq_quad)

private lemma exists_uniform_energy_stepA {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    {η ψ₀ ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hη₀ : ∀ x, η x * ψ₀ x = η x) (hη₁ : ∀ x, η x * ψ₁ x = η x)
    (h₀₁ : ∀ x, ψ₀ x * ψ₁ x = ψ₀ x) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : κ, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
            (regBesselOp s 4 δ ((X k).actCLM
              (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) u)))‖ ≤
          C * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
              (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
                (regBesselOp s 4 δ
                  (SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ)
                    (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
                      (driftOfStratonovich X X₀_raw).div u))))‖ +
            ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) := by
  obtain ⟨Cq, hCq_nn, hCq⟩ := exists_uniform_energy_stepA_aux X X₀_raw hη₀ hη₁ h₀₁ s
  obtain ⟨Cηs, hCηs_nn, hCηs⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s (realToComplex η)
  choose Ccommk hCcommk_nn hCcommk using fun k : κ ↦
    exists_norm_comm_actCLM_regBesselOp_le (X k) s 4 s
  choose CX1k hCX1k_nn hCX1k using fun k : κ ↦ (X k).exists_norm_actCLM_le 1
  obtain ⟨Citer, hCiter_nn, hCiter⟩ :=
    exists_norm_iterComm_regBesselOp_le [realToComplex η] s 4 s
  let K_comm : ℝ := ∑ k : κ, (Ccommk k * Cηs + CX1k k * Citer)
  have hK_nn : 0 ≤ K_comm :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg (hCcommk_nn k) hCηs_nn)
      (mul_nonneg (hCX1k_nn k) hCiter_nn)
  refine ⟨Cq + K_comm, add_nonneg hCq_nn hK_nn, fun k δ hδ u ↦ ?_⟩
  let Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  set Q := regBesselOp (n := n) s 4 δ
  set r : ℝ := ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
      (Mη (Q (SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ)
        (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
          (driftOfStratonovich X X₀_raw).div u))))‖ +
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖
  have hr_nn : 0 ≤ r := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hu_le_r : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ ≤ r :=
    le_add_of_nonneg_left (norm_nonneg _)
  have hcomm_out : Q ((X k).actCLM (Mη u)) =
      (X k).actCLM (Mη (Q u)) - ((X k).actCLM ∘L Q - Q ∘L (X k).actCLM) (Mη u) +
        (X k).actCLM (iterComm [realToComplex η] Q u) := by
    simp only [Mη, ContinuousLinearMap.comp_apply, iterComm_cons, iterComm_nil, sub_apply, map_sub]
    abel
  rw [hcomm_out, map_add, map_sub]
  have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 ((X k).actCLM (Mη (Q u)))‖ ≤ Cq * r :=
    hCq k δ hδ u
  have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
      (((X k).actCLM ∘L Q - Q ∘L (X k).actCLM) (Mη u))‖ ≤ Ccommk k * Cηs * r := by
    have h := hCcommk k δ hδ (Mη u)
    rw [sub_self] at h
    calc _ ≤ Ccommk k * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (Mη u)‖ := h
      _ ≤ Ccommk k * (Cηs * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :=
          mul_le_mul_of_nonneg_left (hCηs u) (hCcommk_nn k)
      _ ≤ Ccommk k * (Cηs * r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le_r hCηs_nn) (hCcommk_nn k)
      _ = Ccommk k * Cηs * r := by ring
  have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
      ((X k).actCLM (iterComm [realToComplex η] Q u))‖ ≤ CX1k k * Citer * r := by
    have hx := hCX1k k (iterComm [realToComplex η] Q u)
    rw [sub_self] at hx
    have hi := hCiter δ hδ u
    have h1eq : s - (s - (([realToComplex η] : List _).length : ℕ)) = 1 := by simp
    rw [h1eq] at hi
    calc _ ≤ CX1k k * ‖SchwartzMap.toBesselPotentialSpaceCLM 1 2
            (iterComm [realToComplex η] Q u)‖ := hx
      _ ≤ CX1k k * (Citer * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :=
          mul_le_mul_of_nonneg_left hi (hCX1k_nn k)
      _ ≤ CX1k k * (Citer * r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le_r hCiter_nn) (hCX1k_nn k)
      _ = CX1k k * Citer * r := by ring
  have hKk : (Ccommk k * Cηs + CX1k k * Citer) * r ≤ K_comm * r :=
    mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j : κ ↦ Ccommk j * Cηs + CX1k j * Citer)
        (fun j _ ↦ add_nonneg (mul_nonneg (hCcommk_nn j) hCηs_nn)
          (mul_nonneg (hCX1k_nn j) hCiter_nn)) (Finset.mem_univ k)) hr_nn
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
  linarith only [h1, h2, h3, hKk]

/-- Helper: fixed-`δ` Sobolev bound `H^s → H^0` for `M_η ∘ Q_{s, 4, δ} ∘ M_{ψ₁} ∘ P`. -/
private lemma exists_bound_T_delta {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    (η ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
          ((SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L regBesselOp s 4 δ ∘L
            SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ) ∘L
            sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
              (driftOfStratonovich X X₀_raw).div) u)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  have hP := exists_norm_sumOfSquaresOp_le X (driftOfStratonovich X X₀_raw)
    (driftOfStratonovich X X₀_raw).div s
  have hMψ₁ := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (s - 2) (realToComplex ψ₁)
  have hQ := exists_bound_mono_domain (by push_cast; linarith : 0 + s - (4 : ℕ) ≤ s - 2)
    (exists_norm_regBesselOp_le_order_sub (n := n) s 4 hδ 0)
  have hMη := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le 0 (realToComplex η)
  exact exists_bound_comp hMη (exists_bound_comp hQ (exists_bound_comp hMψ₁ hP))

/-- Helper: `T_δ v = 0` for any distributional solution `v ∈ H^s` of `P^* v = 0` on an open set
containing `tsupport ψ₁`. -/
private lemma extendSobolev_T_delta_eq_zero {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    {η ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hψ₁_supp : HasCompactSupport (ψ₁ : _ → ℝ))
    (hψ₁_sub : tsupport (ψ₁ : _ → ℝ) ⊆ U)
    {s δ : ℝ} (hδ : 0 < δ)
    {v : H^{s}(EuclideanSpace ℝ (Fin n), ℂ)}
    (hsol : ∀ w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      HasCompactSupport (w : _ → ℂ) → tsupport (w : _ → ℂ) ⊆ U →
      sobolevPairing s v (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2
        (stratonovichAdjCLM X X₀_raw w)) = 0) :
    extendSobolev
        (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L regBesselOp s 4 δ ∘L
          SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ) ∘L
          sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
            (driftOfStratonovich X X₀_raw).div) s 0 v = 0 := by
  obtain ⟨C, _, hC⟩ := exists_bound_T_delta X X₀_raw η ψ₁ s hδ
  refine sobolevPairing_ext fun φ ↦ ?_
  have hadj : ∀ u w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∫ x, (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) ∘L regBesselOp s 4 δ ∘L
          SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ) ∘L
          sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
            (driftOfStratonovich X X₀_raw).div) u x * w x =
        ∫ x, u x * (stratonovichAdjCLM X X₀_raw ∘L
          SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ) ∘L regBesselOp s 4 δ ∘L
          SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)) w x := fun u w ↦ by
    simp only [ContinuousLinearMap.comp_apply]
    rw [integral_mul_smulLeftCLM, integral_mul_regBesselOp, integral_mul_smulLeftCLM,
      integral_mul_sumOfSquaresOp_driftOfStratonovich]
  rw [sobolevPairing_extendSobolev_schwartz ⟨C, hC⟩ hadj v φ, map_zero, zero_apply]
  set w := SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ)
    (regBesselOp s 4 δ (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ) φ))
  exact hsol w (hasCompactSupport_smulLeftCLM_left (hasCompactSupport_realToComplex hψ₁_supp) _)
    ((tsupport_smulLeftCLM_subset_left _ _).trans
      ((tsupport_realToComplex_subset ψ₁).trans hψ₁_sub))

/-- **Step A (Energy gain)**: if `v ∈ H^s` satisfies `P^* v = 0` on an open set `U` containing the
nested cutoffs `η ≺ ψ₀ ≺ ψ₁`, then `w := M_η v ∈ H^s` has every weak diffusion derivative
`X_k w` in `H^s`. -/
theorem exists_weak_actCLM_in_sobolev {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    {η ψ₀ ψ₁ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hη₀ : ∀ x, η x * ψ₀ x = η x) (hη₁ : ∀ x, η x * ψ₁ x = η x)
    (h₀₁ : ∀ x, ψ₀ x * ψ₁ x = ψ₀ x)
    (hψ₁_supp : HasCompactSupport (ψ₁ : _ → ℝ)) (hψ₁_sub : tsupport (ψ₁ : _ → ℝ) ⊆ U)
    {s : ℝ} {v : H^{s}(EuclideanSpace ℝ (Fin n), ℂ)}
    (hsol : ∀ w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      HasCompactSupport (w : _ → ℂ) → tsupport (w : _ → ℂ) ⊆ U →
      sobolevPairing s v (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2
        (stratonovichAdjCLM X X₀_raw w)) = 0) :
    ∃ g : κ → H^{s}(EuclideanSpace ℝ (Fin n), ℂ), ∀ k : κ,
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        sobolevPairing s (g k) (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) =
          sobolevPairing s
            (extendSobolev (SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)) s s v)
            (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ((X k).adjCLM φ)) := by
  obtain ⟨CA, hCA_nn, hCA⟩ := exists_uniform_energy_stepA X X₀_raw hη₀ hη₁ h₀₁ s
  let Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  obtain ⟨CMη, _, hCMη⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s (realToComplex η)
  suffices hexists : ∀ k : κ, ∃ gk : H^{s}(EuclideanSpace ℝ (Fin n), ℂ),
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        sobolevPairing s gk (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) =
          sobolevPairing s (extendSobolev Mη s s v)
            (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ((X k).adjCLM φ)) by
    choose g hg using hexists
    exact ⟨g, hg⟩
  intro k
  let L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ sobolevPairing s (extendSobolev Mη s s v)
        (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ((X k).adjCLM φ))
      map_add' := fun φ₁ φ₂ ↦ by simp only [map_add]
      map_smul' := fun c φ ↦ by simp only [map_smul, RingHom.id_apply] }
  have hL_bd : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖L φ‖ ≤ (CA * ‖v‖) * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ := fun φ ↦ by
    let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hδ_mem : ∀ m : ℕ, δ m ∈ Set.Ioc (0 : ℝ) 1 := fun m ↦
      ⟨by dsimp only [δ]; positivity,
       div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
    let S_op : ℕ → 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
      fun m ↦ regBesselOp s 4 (δ m) ∘L (X k).actCLM ∘L Mη
    have hS_bd : ∀ m : ℕ, ∃ CS : ℝ, 0 ≤ CS ∧ ∀ u,
        ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (S_op m u)‖ ≤
          CS * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := fun m ↦ by
      have hQ := exists_bound_mono_domain (by push_cast; linarith : 0 + s - (4 : ℕ) ≤ s - 1)
        (exists_norm_regBesselOp_le_order_sub (n := n) s 4 (hδ_mem m).1 0)
      have hX := (X k).exists_norm_actCLM_le s
      have hM := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s (realToComplex η)
      exact exists_bound_comp hQ (exists_bound_comp hX hM)
    let a : ℕ → ℂ := fun m ↦
      sobolevPairing 0 (extendSobolev (S_op m) s 0 v)
        (SchwartzMap.toBesselPotentialSpaceCLM (-0) 2 (besselOp (-s) φ))
    have ha_norm : ∀ m : ℕ,
        ‖a m‖ ≤ (CA * ‖v‖) * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ := fun m ↦ by
      let T_op := Mη ∘L regBesselOp s 4 (δ m) ∘L
        SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁ : _ → ℂ) ∘L
        sumOfSquaresOp X (driftOfStratonovich X X₀_raw) (driftOfStratonovich X X₀_raw).div
      obtain ⟨CT, _, hCT⟩ := exists_bound_T_delta X X₀_raw η ψ₁ s (hδ_mem m).1
      obtain ⟨CS, _, hCS⟩ := hS_bd m
      have hSv_le : ‖extendSobolev (S_op m) s 0 v‖ ≤
          CA * (‖extendSobolev T_op s 0 v‖ + ‖v‖) := by
        have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
          (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (p := 2) s ENNReal.ofNat_ne_top
        have hclosed : IsClosed {w : H^{s}(EuclideanSpace ℝ (Fin n), ℂ) |
            ‖extendSobolev (S_op m) s 0 w‖ ≤ CA * (‖extendSobolev T_op s 0 w‖ + ‖w‖)} :=
          isClosed_le (extendSobolev (S_op m) s 0).continuous.norm
            (continuous_const.mul ((extendSobolev T_op s 0).continuous.norm.add continuous_norm))
        refine hdense.induction_on v hclosed fun u ↦ ?_
        change ‖extendSobolev (S_op m) s 0 (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)‖ ≤
          CA * (‖extendSobolev T_op s 0 (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)‖ +
            ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖)
        rw [extendSobolev_apply_schwartz ⟨CS, hCS⟩ u, extendSobolev_apply_schwartz ⟨CT, hCT⟩ u]
        exact hCA k (δ m) (hδ_mem m) u
      have hTv0 : extendSobolev T_op s 0 v = 0 :=
        extendSobolev_T_delta_eq_zero X X₀_raw hψ₁_supp hψ₁_sub (hδ_mem m).1 hsol
      rw [hTv0, norm_zero, zero_add] at hSv_le
      have hpair := norm_sobolevPairing_le 0 (extendSobolev (S_op m) s 0 v)
        (SchwartzMap.toBesselPotentialSpaceCLM (-0) 2 (besselOp (-s) φ))
      have hbess : ‖SchwartzMap.toBesselPotentialSpaceCLM (-0 : ℝ) 2 (besselOp (-s) φ)‖ =
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ‖ := by
        rw [neg_zero, norm_besselOp, zero_add]
      rw [hbess] at hpair
      exact hpair.trans (mul_le_mul_of_nonneg_right hSv_le (norm_nonneg _))
    have ha_tend : Tendsto a atTop (𝓝 (L φ)) := by
      let B_op := Mη ∘L (X k).adjCLM
      have hXadj_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ((X k).adjCLM u)‖ ≤
            C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s + 1) 2 u‖ := by
        obtain ⟨C, hC0, hC⟩ := (X k).exists_norm_adjCLM_le (-s + 1)
        refine ⟨C, hC0, fun u ↦ ?_⟩
        have h := hC u
        rw [add_sub_cancel_right] at h
        exact h
      obtain ⟨CB, _, hCB⟩ := exists_bound_comp
        (exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (-s) (realToComplex η)) hXadj_bd
      have ha_eq : ∀ m : ℕ, a m =
          sobolevPairing s v (extendSobolev B_op (-s + 1) (-s)
            (SchwartzMap.toBesselPotentialSpaceCLM (-s + 1) 2
              (regBesselOp s 4 (δ m) (besselOp (-s) φ)))) := fun m ↦ by
        obtain ⟨CS, _, hCS⟩ := hS_bd m
        have hadj : ∀ u w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
            ∫ x, S_op m u x * w x = ∫ x, u x * (B_op ∘L regBesselOp s 4 (δ m)) w x := fun u w ↦ by
          simp only [S_op, B_op, ContinuousLinearMap.comp_apply]
          rw [integral_mul_regBesselOp, (X k).integral_mul_actCLM, integral_mul_smulLeftCLM]
        change sobolevPairing 0 (extendSobolev (S_op m) s 0 v)
            (SchwartzMap.toBesselPotentialSpaceCLM (-0) 2 (besselOp (-s) φ)) = _
        rw [sobolevPairing_extendSobolev_schwartz ⟨CS, hCS⟩ hadj v (besselOp (-s) φ),
          extendSobolev_apply_schwartz ⟨CB, hCB⟩]
        rfl
      have hL_eq : L φ =
          sobolevPairing s v (extendSobolev B_op (-s + 1) (-s)
            (SchwartzMap.toBesselPotentialSpaceCLM (-s + 1) 2 φ)) := by
        change sobolevPairing s (extendSobolev Mη s s v)
            (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ((X k).adjCLM φ)) = _
        rw [sobolevPairing_extendSobolev_schwartz ⟨CMη, hCMη⟩
          (integral_mul_smulLeftCLM (realToComplex η)) v ((X k).adjCLM φ),
          extendSobolev_apply_schwartz ⟨CB, hCB⟩]
        rfl
      change Tendsto (fun m ↦ a m) atTop (𝓝 (L φ))
      rw [hL_eq]
      simp_rw [ha_eq]
      exact ((sobolevPairing s v).continuous.comp
        (extendSobolev B_op (-s + 1) (-s)).continuous).continuousAt.tendsto.comp
        (tendsto_regBesselOp_besselOp_neg s (-s + 1) 4 φ)
    exact le_of_tendsto ha_tend.norm (Eventually.of_forall ha_norm)
  obtain ⟨gk, _, hgk⟩ := exists_sobolev_of_bound s L (mul_nonneg hCA_nn (norm_nonneg _)) hL_bd
  exact ⟨gk, hgk⟩

/-! ### Step B: Uniform subelliptic estimate and Sobolev regularity gain `H^s → H^{s + ε}` -/

private lemma exists_uniform_subelliptic_stepB {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    {χ η' ψ₀' ψ₁' : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    (hχη' : ∀ x, χ x * η' x = χ x)
    (hη'₀ : ∀ x, η' x * ψ₀' x = η' x) (hη'₁ : ∀ x, η' x * ψ₁' x = η' x)
    (h₀₁' : ∀ x, ψ₀' x * ψ₁' x = ψ₀' x)
    {ε Csub : ℝ} (hCsub_nn : 0 ≤ Csub)
    (hsub : ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2
          (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ≤
        Csub * opEnergy (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
          (driftOfStratonovich X X₀_raw).div) u)
    (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2
          (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) (regBesselOp s 4 δ u))‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
            (SchwartzMap.smulLeftCLM ℂ (realToComplex η' : _ → ℂ)
              (regBesselOp s 4 δ
                (SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁' : _ → ℂ)
                  (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
                    (driftOfStratonovich X X₀_raw).div u))))‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ +
          ∑ k : κ, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖) := by
  let X₀ := driftOfStratonovich X X₀_raw
  let P := sumOfSquaresOp X X₀ X₀.div
  let Mχ := SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ)
  let Mη' := SchwartzMap.smulLeftCLM ℂ (realToComplex η' : _ → ℂ)
  let Mψ₁' := SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁' : _ → ℂ)
  have hη'₀c : ∀ x, realToComplex η' x * realToComplex ψ₀' x = realToComplex η' x := fun x ↦ by
    simp only [realToComplex_apply, ← Complex.ofReal_mul, hη'₀]
  have hη'₁c : ∀ x, realToComplex η' x * realToComplex ψ₁' x = realToComplex η' x := fun x ↦ by
    simp only [realToComplex_apply, ← Complex.ofReal_mul, hη'₁]
  have h₀₁'c : ∀ x, realToComplex ψ₀' x * realToComplex ψ₁' x = realToComplex ψ₀' x := fun x ↦ by
    simp only [realToComplex_apply, ← Complex.ofReal_mul, h₀₁']
  obtain ⟨Cη'0, hCη'0_nn, hCη'0⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le 0 (realToComplex η')
  obtain ⟨Cdisj, hCdisj_nn, hCdisj⟩ :=
    exists_norm_disjoint_regBesselOp_le hη'₀c hη'₁c h₀₁'c s 4 (s - 2)
  obtain ⟨CP2, hCP2_nn, hCP2⟩ := exists_norm_sumOfSquaresOp_le X X₀ X₀.div s
  obtain ⟨CX0, hCX0_nn, hCX0⟩ := exists_norm_comm_actCLM_cutoff_regBesselOp_le X₀ η' s 4 s
  obtain ⟨CM0, hCM0_nn, hCM0⟩ :=
    exists_norm_comm_smulLeftCLM_cutoff_regBesselOp_le (realToComplex X₀.div) η' s 4 s
  choose C1k hC1k_nn hC1k using fun k : κ ↦
    exists_norm_comm_actCLM_cutoff_regBesselOp_le (X k) η' s 4 s
  choose C2k hC2k_nn hC2k using fun k : κ ↦
    exists_norm_comm_adjCLM_cutoff_regBesselOp_le (X k) η' s 4 s
  choose C3k hC3k_nn hC3k using fun k : κ ↦
    exists_norm_doubleComm_actCLM_adjCLM_cutoff_regBesselOp_le (X k) η' s 4 s
  choose Cdivk hCdivk_nn hCdivk using fun k : κ ↦
    exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s (realToComplex (X k).div)
  let Cu : ℝ :=
    1 + Cη'0 + Cdisj * CP2 + CX0 + CM0 + ∑ k : κ, (C1k k * Cdivk k + C3k k)
  let Cgrad : ℝ := ∑ k : κ, (C1k k + C2k k)
  let K : ℝ := Csub * max Cu Cgrad
  have hCu_nn : 0 ≤ Cu := by
    dsimp only [Cu]
    have hsum_nn : 0 ≤ ∑ k : κ, (C1k k * Cdivk k + C3k k) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg (hC1k_nn k) (hCdivk_nn k)) (hC3k_nn k)
    linarith [mul_nonneg hCdisj_nn hCP2_nn]
  have hK_nn : 0 ≤ K := mul_nonneg hCsub_nn (le_trans hCu_nn (le_max_left _ _))
  refine ⟨K, hK_nn, fun δ hδ u ↦ ?_⟩
  set Q := regBesselOp (n := n) s 4 δ
  set A := Mη' ∘L Q
  have hχA : Mχ (A u) = Mχ (Q u) := by
    ext x
    simp only [Mχ, Mη', A, ContinuousLinearMap.comp_apply,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex χ).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (realToComplex η').hasTemperateGrowth,
      realToComplex_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, hχη']
  rw [← hχA]
  refine (hsub (A u)).trans ?_
  dsimp only [K]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCsub_nn
  rw [opEnergy_eq]
  have hAu_le : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (A u)‖ ≤
      Cη'0 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
    have hQ0 := norm_regBesselOp_le s 4 δ 0 u
    rw [zero_add] at hQ0
    exact (hCη'0 (Q u)).trans (mul_le_mul_of_nonneg_left hQ0 hCη'0_nn)
  have hPAu_split : P (A u) =
      Mη' (Q (Mψ₁' (P u))) + Mη' (Q (P u - Mψ₁' (P u))) +
      (∑ k : κ, (((X k).adjCLM ∘L (X k).actCLM) ∘L A - A ∘L ((X k).adjCLM ∘L (X k).actCLM)) u) +
      (X₀.actCLM ∘L A - A ∘L X₀.actCLM) u +
      (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) ∘L A -
        A ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ)) u := by
    have hA_Pu : A (P u) = Mη' (Q (Mψ₁' (P u))) + Mη' (Q (P u - Mψ₁' (P u))) := by
      simp only [A, ContinuousLinearMap.comp_apply, map_sub]
      abel
    have hcomm : P (A u) - A (P u) =
        (∑ k : κ, (((X k).adjCLM ∘L (X k).actCLM) ∘L A -
          A ∘L ((X k).adjCLM ∘L (X k).actCLM)) u) +
        (X₀.actCLM ∘L A - A ∘L X₀.actCLM) u +
        (SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) ∘L A -
          A ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ)) u := by
      dsimp only [P]
      rw [sumOfSquaresOp_apply, sumOfSquaresOp_apply, map_add, map_add, map_sum]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, Finset.sum_sub_distrib]
      abel
    have hsplit0 : P (A u) = A (P u) + (P (A u) - A (P u)) := by abel
    rw [hsplit0, hcomm, hA_Pu]
    abel
  have hb_disj : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Mη' (Q (P u - Mψ₁' (P u))))‖ ≤
      Cdisj * CP2 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
    have h1 := hCdisj δ hδ (P u)
    have h0 : s - 2 - (s - 2) = 0 := by ring
    rw [h0] at h1
    calc _ ≤ Cdisj * ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 2) 2 (P u)‖ := h1
      _ ≤ Cdisj * (CP2 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :=
          mul_le_mul_of_nonneg_left (hCP2 u) hCdisj_nn
      _ = Cdisj * CP2 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by ring
  have hb_X0 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
      ((X₀.actCLM ∘L A - A ∘L X₀.actCLM) u)‖ ≤
      CX0 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
    have h := hCX0 δ hδ u
    rw [sub_self] at h
    exact h
  have hb_M0 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
      ((SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ) ∘L A -
        A ∘L SchwartzMap.smulLeftCLM ℂ (realToComplex X₀.div : _ → ℂ)) u)‖ ≤
      CM0 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
    have h := hCM0 δ hδ u
    rw [sub_self] at h
    exact h
  have hb_k : ∀ k : κ,
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
          ((((X k).adjCLM ∘L (X k).actCLM) ∘L A - A ∘L ((X k).adjCLM ∘L (X k).actCLM)) u)‖ ≤
        (C1k k + C2k k) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖ +
          (C1k k * Cdivk k + C3k k) * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := fun k ↦ by
    set L₁ := (X k).actCLM ∘L A - A ∘L (X k).actCLM
    set L₂ := (X k).adjCLM ∘L A - A ∘L (X k).adjCLM
    have hsplit : (((X k).adjCLM ∘L (X k).actCLM) ∘L A -
          A ∘L ((X k).adjCLM ∘L (X k).actCLM)) u =
        L₁ ((X k).adjCLM u) - (L₁ ∘L (X k).adjCLM - (X k).adjCLM ∘L L₁) u +
          L₂ ((X k).actCLM u) := by
      simp only [L₁, L₂, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
      abel
    rw [hsplit, map_add, map_sub]
    have h1 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (L₁ ((X k).adjCLM u))‖ ≤
        C1k k * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖ +
          C1k k * Cdivk k * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
      have ha := hC1k k δ hδ ((X k).adjCLM u)
      rw [sub_self] at ha
      have hadj : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).adjCLM u)‖ ≤
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖ +
            Cdivk k * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
        rw [(X k).adjCLM_apply, map_sub, map_neg]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg]
        exact add_le_add le_rfl (hCdivk k u)
      calc _ ≤ C1k k * (‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖ +
              Cdivk k * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖) :=
            ha.trans (mul_le_mul_of_nonneg_left hadj (hC1k_nn k))
        _ = _ := by ring
    have h2 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2
        ((L₁ ∘L (X k).adjCLM - (X k).adjCLM ∘L L₁) u)‖ ≤
        C3k k * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
      have h := hC3k k δ hδ u
      rw [sub_self] at h
      exact h
    have h3 : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (L₂ ((X k).actCLM u))‖ ≤
        C2k k * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖ := by
      have h := hC2k k δ hδ ((X k).actCLM u)
      rw [sub_self] at h
      exact h
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    linarith
  have hPAu_le : ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (P (A u))‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Mη' (Q (Mψ₁' (P u))))‖ +
      (Cdisj * CP2 + CX0 + CM0 + ∑ k : κ, (C1k k * Cdivk k + C3k k)) *
        ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ +
      Cgrad * ∑ k : κ, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖ := by
    rw [hPAu_split, map_add, map_add, map_add, map_add, map_sum]
    have hsum_bd : ‖∑ k : κ, SchwartzMap.toBesselPotentialSpaceCLM 0 2
          ((((X k).adjCLM ∘L (X k).actCLM) ∘L A - A ∘L ((X k).adjCLM ∘L (X k).actCLM)) u)‖ ≤
        Cgrad * (∑ k : κ, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖) +
          (∑ k : κ, (C1k k * Cdivk k + C3k k)) *
            ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ hb_k k).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      refine add_le_add ?_ le_rfl
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Finset.single_le_sum (f := fun j : κ ↦ C1k j + C2k j)
        (fun j _ ↦ add_nonneg (hC1k_nn j) (hC2k_nn j)) (Finset.mem_univ k)
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add
      ((norm_add_le _ _).trans <| add_le_add
        ((norm_add_le _ _).trans <| add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
    linarith
  have h1_le : (1 : ℝ) ≤ max Cu Cgrad :=
    le_trans (by dsimp only [Cu]; linarith [hCη'0_nn, mul_nonneg hCdisj_nn hCP2_nn,
      hCX0_nn, hCM0_nn, Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
        add_nonneg (mul_nonneg (hC1k_nn k) (hCdivk_nn k)) (hC3k_nn k)]) (le_max_left _ _)
  have hCu_le : Cu ≤ max Cu Cgrad := le_max_left _ _
  have hCg_le : Cgrad ≤ max Cu Cgrad := le_max_right _ _
  have hnn_P : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 (Mη' (Q (Mψ₁' (P u))))‖ :=
    norm_nonneg _
  have hnn_u : 0 ≤ ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := norm_nonneg _
  have hnn_g : 0 ≤ ∑ k : κ, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hCu_eq : Cu = 1 + Cη'0 + (Cdisj * CP2 + CX0 + CM0 +
      ∑ k : κ, (C1k k * Cdivk k + C3k k)) := by dsimp only [Cu]; ring
  nlinarith

/-- **Step B (Subelliptic gain)**: if `w ∈ H^s` has weak diffusion derivatives `g k ∈ H^s` and
satisfies `P^* w = 0` on an open set `U` containing the nested cutoffs `χ ≺ η' ≺ ψ₀' ≺ ψ₁'`
where `χ` satisfies the subelliptic estimate at gain `ε ∈ (0, 1]`, then `χ w ∈ H^{s + ε}`. -/
theorem exists_sobolev_gain_of_weak_actCLM {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    {χ η' ψ₀' ψ₁' : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hχη' : ∀ x, χ x * η' x = χ x)
    (hη'₀ : ∀ x, η' x * ψ₀' x = η' x) (hη'₁ : ∀ x, η' x * ψ₁' x = η' x)
    (h₀₁' : ∀ x, ψ₀' x * ψ₁' x = ψ₀' x)
    (hψ₁'_supp : HasCompactSupport (ψ₁' : _ → ℝ))
    (hψ₁'_sub : tsupport (ψ₁' : _ → ℝ) ⊆ U)
    {ε Csub : ℝ} (hε1 : ε ≤ 1) (hCsub_nn : 0 ≤ Csub)
    (hsub : ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2
          (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ≤
        Csub * opEnergy (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
          (driftOfStratonovich X X₀_raw).div) u)
    {s : ℝ} {w : H^{s}(EuclideanSpace ℝ (Fin n), ℂ)}
    (g : κ → H^{s}(EuclideanSpace ℝ (Fin n), ℂ))
    (hg : ∀ k : κ, ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      sobolevPairing s (g k) (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) =
        sobolevPairing s w (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 ((X k).adjCLM φ)))
    (hsol : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      HasCompactSupport (φ : _ → ℂ) → tsupport (φ : _ → ℂ) ⊆ U →
      sobolevPairing s w (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2
        (stratonovichAdjCLM X X₀_raw φ)) = 0) :
    ∃ u' : H^{s + ε}(EuclideanSpace ℝ (Fin n), ℂ),
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        sobolevPairing (s + ε) u' (SchwartzMap.toBesselPotentialSpaceCLM (-(s + ε)) 2 φ) =
          sobolevPairing s w (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2
            (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) φ)) := by
  obtain ⟨CB, hCB_nn, hCB⟩ :=
    exists_uniform_subelliptic_stepB X X₀_raw hχη' hη'₀ hη'₁ h₀₁' hCsub_nn hsub s
  choose Ccomm_γ hCcomm_γ_nn hCcomm_γ using fun k : κ ↦
    exists_norm_comm_actCLM_regBesselOp_le (X k) 0 4 s
  obtain ⟨Citer_χ, hCiter_χ_nn, hCiter_χ⟩ :=
    exists_norm_iterComm_regBesselOp_le [realToComplex χ] s 4 s
  let Mχ := SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ)
  let Mη' := SchwartzMap.smulLeftCLM ℂ (realToComplex η' : _ → ℂ)
  let Mψ₁' := SchwartzMap.smulLeftCLM ℂ (realToComplex ψ₁' : _ → ℂ)
  let P := sumOfSquaresOp X (driftOfStratonovich X X₀_raw) (driftOfStratonovich X X₀_raw).div
  let K₁ : ℝ := CB * (‖w‖ + ∑ k : κ, (‖g k‖ + Ccomm_γ k * ‖w‖))
  let K : ℝ := K₁ + Citer_χ * ‖w‖
  have hK₁_nn : 0 ≤ K₁ := mul_nonneg hCB_nn <|
    add_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ add_nonneg (norm_nonneg _)
        (mul_nonneg (hCcomm_γ_nn k) (norm_nonneg _)))
  have hK_nn : 0 ≤ K := add_nonneg hK₁_nn (mul_nonneg hCiter_χ_nn (norm_nonneg _))
  have hQχ_unif : ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
      ‖extendSobolev (regBesselOp s 4 δ ∘L Mχ) s ε w‖ ≤ K := by
    intro δ hδ
    set Q := regBesselOp (n := n) s 4 δ
    have hMχQ_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
        ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2 ((Mχ ∘L Q) u)‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ :=
      exists_bound_comp (exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le ε (realToComplex χ))
        (exists_bound_mono_domain (by push_cast; linarith : ε + s - (4 : ℕ) ≤ s)
          (exists_norm_regBesselOp_le_order_sub (n := n) s 4 hδ.1 ε))
    have hT_bd := exists_bound_T_delta X X₀_raw η' ψ₁' s hδ.1
    set T_op := Mη' ∘L Q ∘L Mψ₁' ∘L P
    have hMχQ_le_K₁ : ‖extendSobolev (Mχ ∘L Q) s ε w‖ ≤ K₁ := by
      let γ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
      have hγ_mem : ∀ m : ℕ, γ m ∈ Set.Ioc (0 : ℝ) 1 := fun m ↦
        ⟨by dsimp only [γ]; positivity,
         div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
      let wm : ℕ → H^{s}(EuclideanSpace ℝ (Fin n), ℂ) :=
        fun m ↦ extendSobolev (regBesselOp 0 4 (γ m)) s s w
      have hwm_tend : Tendsto wm atTop (𝓝 w) := tendsto_extendSobolev_mollifier s 4 w
      have hTw0 : extendSobolev T_op s 0 w = 0 :=
        extendSobolev_T_delta_eq_zero X X₀_raw hψ₁'_supp hψ₁'_sub hδ.1 hsol
      have hstep_m : ∀ m : ℕ,
          ‖extendSobolev (Mχ ∘L Q) s ε (wm m)‖ ≤
            CB * (‖extendSobolev T_op s 0 (wm m)‖ + ‖w‖ +
              ∑ k : κ, (‖g k‖ + Ccomm_γ k * ‖w‖)) := fun m ↦ by
        set R := regBesselOp (n := n) 0 4 (γ m)
        have hR_s4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
            ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 4) 2 (R u)‖ ≤
              C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
          obtain ⟨M, hM0, hM⟩ :=
            exists_norm_regBesselOp_le_order_sub (n := n) 0 4 (hγ_mem m).1 (s + 4)
          refine ⟨M, hM0, fun u ↦ ?_⟩
          have h := hM u
          have hidx : s + 4 + 0 - (4 : ℕ) = s := by push_cast; ring
          rw [hidx] at h
          exact h
        have hR_ss_bd : ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
            ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (R u)‖ ≤
              1 * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := fun u ↦ by
          have h := norm_regBesselOp_le 0 4 (γ m) s u
          rw [add_zero] at h
          simpa only [one_mul] using h
        have hR_ss : ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
            ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (R u)‖ ≤
              C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := ⟨1, zero_le_one, hR_ss_bd⟩
        have hMχQ_s4 := exists_bound_mono_domain (by linarith : s ≤ s + 4) hMχQ_bd
        have hT_s4 := exists_bound_mono_domain (by linarith : s ≤ s + 4) hT_bd
        have hid_s4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
            ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (ContinuousLinearMap.id ℂ _ u)‖ ≤
              C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 4) 2 u‖ :=
          ⟨1, zero_le_one, fun u ↦ by
            rw [ContinuousLinearMap.id_apply, one_mul]
            exact norm_toBesselPotentialSpaceCLM_mono (by linarith) u⟩
        have hX_s4 : ∀ k : κ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
            ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 ((X k).actCLM u)‖ ≤
              C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s + 4) 2 u‖ := fun k ↦
          exists_bound_mono_domain (by linarith : s + 1 ≤ s + 4) <| by
            obtain ⟨C, hC0, hC⟩ := (X k).exists_norm_actCLM_le (s + 1)
            refine ⟨C, hC0, fun u ↦ ?_⟩
            have h := hC u
            rw [add_sub_cancel_right] at h
            exact h
        set w4 : H^{s + 4}(EuclideanSpace ℝ (Fin n), ℂ) := extendSobolev R s (s + 4) w
        have hlift : ‖extendSobolev (Mχ ∘L Q) (s + 4) ε w4‖ ≤
            CB * (‖extendSobolev T_op (s + 4) 0 w4‖ +
              ‖extendSobolev (ContinuousLinearMap.id ℂ _) (s + 4) s w4‖ +
              ∑ k : κ, ‖extendSobolev (X k).actCLM (s + 4) s w4‖) := by
          obtain ⟨C1, _, hC1⟩ := hMχQ_s4
          obtain ⟨C2, _, hC2⟩ := hT_s4
          obtain ⟨C3, _, hC3⟩ := hid_s4
          choose C4 _ hC4 using hX_s4
          have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
            (E := EuclideanSpace ℝ (Fin n)) (F := ℂ) (p := 2) (s + 4) ENNReal.ofNat_ne_top
          have hcont_sum : Continuous fun z : H^{s + 4}(EuclideanSpace ℝ (Fin n), ℂ) ↦
              ∑ k : κ, ‖extendSobolev (X k).actCLM (s + 4) s z‖ := by
            classical
            refine Finset.induction_on (Finset.univ : Finset κ)
              (by simpa using continuous_const) fun a t ha ih ↦ ?_
            have hpt : (fun z : H^{s + 4}(EuclideanSpace ℝ (Fin n), ℂ) ↦
                ∑ k ∈ insert a t, ‖extendSobolev (X k).actCLM (s + 4) s z‖) =
                fun z ↦ ‖extendSobolev (X a).actCLM (s + 4) s z‖ +
                  ∑ k ∈ t, ‖extendSobolev (X k).actCLM (s + 4) s z‖ := by
              ext z; exact Finset.sum_insert ha
            rw [hpt]
            exact (extendSobolev (X a).actCLM (s + 4) s).continuous.norm.add ih
          have hclosed : IsClosed {z : H^{s + 4}(EuclideanSpace ℝ (Fin n), ℂ) |
              ‖extendSobolev (Mχ ∘L Q) (s + 4) ε z‖ ≤
                CB * (‖extendSobolev T_op (s + 4) 0 z‖ +
                  ‖extendSobolev (ContinuousLinearMap.id ℂ _) (s + 4) s z‖ +
                  ∑ k : κ, ‖extendSobolev (X k).actCLM (s + 4) s z‖)} :=
            isClosed_le (extendSobolev (Mχ ∘L Q) (s + 4) ε).continuous.norm <|
              continuous_const.mul <|
                ((extendSobolev T_op (s + 4) 0).continuous.norm.add
                  (extendSobolev (ContinuousLinearMap.id ℂ _) (s + 4) s).continuous.norm).add
                  hcont_sum
          refine hdense.induction_on w4 hclosed fun u ↦ ?_
          change ‖extendSobolev (Mχ ∘L Q) (s + 4) ε
              (SchwartzMap.toBesselPotentialSpaceCLM (s + 4) 2 u)‖ ≤
            CB * (‖extendSobolev T_op (s + 4) 0
                (SchwartzMap.toBesselPotentialSpaceCLM (s + 4) 2 u)‖ +
              ‖extendSobolev (ContinuousLinearMap.id ℂ _) (s + 4) s
                (SchwartzMap.toBesselPotentialSpaceCLM (s + 4) 2 u)‖ +
              ∑ k : κ, ‖extendSobolev (X k).actCLM (s + 4) s
                (SchwartzMap.toBesselPotentialSpaceCLM (s + 4) 2 u)‖)
          rw [extendSobolev_apply_schwartz ⟨C1, hC1⟩ u, extendSobolev_apply_schwartz ⟨C2, hC2⟩ u,
            extendSobolev_apply_schwartz ⟨C3, hC3⟩ u, ContinuousLinearMap.id_apply]
          simp_rw [fun k ↦ extendSobolev_apply_schwartz ⟨C4 k, hC4 k⟩ u]
          exact hCB δ hδ u
        have hLHS : extendSobolev (Mχ ∘L Q) (s + 4) ε w4 = extendSobolev (Mχ ∘L Q) s ε (wm m) := by
          have h1 := extendSobolev_comp hMχQ_s4 hR_s4
          have h2 := extendSobolev_comp hMχQ_bd hR_ss
          exact congrArg (fun F : H^{s}(_, ℂ) →L[ℂ] H^{ε}(_, ℂ) ↦ F w) (h1.symm.trans h2)
        have hT_eq : extendSobolev T_op (s + 4) 0 w4 = extendSobolev T_op s 0 (wm m) := by
          have h1 := extendSobolev_comp hT_s4 hR_s4
          have h2 := extendSobolev_comp hT_bd hR_ss
          exact congrArg (fun F : H^{s}(_, ℂ) →L[ℂ] H^{0}(_, ℂ) ↦ F w) (h1.symm.trans h2)
        have hid_eq : extendSobolev (ContinuousLinearMap.id ℂ _) (s + 4) s w4 = wm m := by
          have h1 := extendSobolev_comp hid_s4 hR_s4
          have h2 := congrArg (fun F : H^{s}(_, ℂ) →L[ℂ] H^{s}(_, ℂ) ↦ F w) h1.symm
          rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply] at h2
          exact h2
        have hwm_le : ‖wm m‖ ≤ ‖w‖ := by
          simpa only [one_mul] using norm_extendSobolev_apply_le hR_ss_bd w
        have hXk_le : ∀ k : κ, ‖extendSobolev (X k).actCLM (s + 4) s w4‖ ≤
            ‖g k‖ + Ccomm_γ k * ‖w‖ := fun k ↦ by
          have hcomm_fn : ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
              ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
                  (((X k).actCLM ∘L R - R ∘L (X k).actCLM) u)‖ ≤
                Ccomm_γ k * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := fun u ↦ by
            have h := hCcomm_γ k (γ m) (hγ_mem m) u
            rw [sub_zero] at h
            exact h
          have hXkR_eq : extendSobolev (X k).actCLM (s + 4) s w4 =
              extendSobolev R s s (g k) +
                extendSobolev ((X k).actCLM ∘L R - R ∘L (X k).actCLM) s s w := by
            have hcomp : extendSobolev (X k).actCLM (s + 4) s w4 =
                extendSobolev ((X k).actCLM ∘L R) s s w :=
              congrArg (fun F : H^{s}(_, ℂ) →L[ℂ] H^{s}(_, ℂ) ↦ F w)
                (extendSobolev_comp (hX_s4 k) hR_s4).symm
            rw [hcomp]
            obtain ⟨CXR, _, hCXR⟩ := exists_bound_comp (hX_s4 k) hR_s4
            obtain ⟨CR, _, hCR⟩ := hR_ss
            refine sobolevPairing_ext fun φ ↦ ?_
            have hadj1 : ∀ u ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
                ∫ x, ((X k).actCLM ∘L R) u x * ψ x =
                  ∫ x, u x * (R ∘L (X k).adjCLM) ψ x := fun u ψ ↦ by
              simp only [ContinuousLinearMap.comp_apply]
              rw [(X k).integral_mul_actCLM, integral_mul_regBesselOp]
            have hadj_comm : ∀ u ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
                ∫ x, ((X k).actCLM ∘L R - R ∘L (X k).actCLM) u x * ψ x =
                  ∫ x, u x * (R ∘L (X k).adjCLM - (X k).adjCLM ∘L R) ψ x := fun u ψ ↦ by
              have h1 := hadj1 u ψ
              have h2 : ∫ x, (R ∘L (X k).actCLM) u x * ψ x =
                  ∫ x, u x * ((X k).adjCLM ∘L R) ψ x := by
                simp only [ContinuousLinearMap.comp_apply]
                rw [integral_mul_regBesselOp, (X k).integral_mul_actCLM]
              have hsubL : (fun x ↦ ((X k).actCLM ∘L R - R ∘L (X k).actCLM) u x * ψ x) =
                  fun x ↦ ((X k).actCLM ∘L R) u x * ψ x - (R ∘L (X k).actCLM) u x * ψ x := by
                ext x; simp only [sub_apply]; ring
              have hsubR : (fun x ↦ u x * (R ∘L (X k).adjCLM - (X k).adjCLM ∘L R) ψ x) =
                  fun x ↦ u x * (R ∘L (X k).adjCLM) ψ x - u x * ((X k).adjCLM ∘L R) ψ x := by
                ext x; simp only [sub_apply]; ring
              have hint_mul : ∀ a b : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
                  Integrable (fun x ↦ a x * b x) := fun a b ↦ by
                have hpt : (fun x ↦ a x * b x) = fun x ↦ inner ℂ (complexConj a x) (b x) := by
                  ext x; rw [RCLike.inner_apply, complexConj_apply, Complex.conj_conj, mul_comm]
                rw [hpt]; exact integrable_inner_schwartz _ _
              rw [hsubL, hsubR, integral_sub (hint_mul _ _) (hint_mul _ _),
                integral_sub (hint_mul _ _) (hint_mul _ _), h1, h2]
            rw [map_add, add_apply,
              sobolevPairing_extendSobolev_schwartz ⟨CXR, hCXR⟩ hadj1 w φ,
              sobolevPairing_extendSobolev_schwartz ⟨CR, hCR⟩
                (integral_mul_regBesselOp 0 4 (γ m)) (g k) φ,
              hg k (R φ),
              sobolevPairing_extendSobolev_schwartz ⟨Ccomm_γ k, hcomm_fn⟩ hadj_comm w φ,
              ← map_add, ← map_add]
            congr 2
            ext x
            simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply]
            ring
          rw [hXkR_eq]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · simpa only [one_mul] using norm_extendSobolev_apply_le hR_ss_bd (g k)
          · exact norm_extendSobolev_apply_le hcomm_fn w
        rw [hLHS, hT_eq, hid_eq] at hlift
        refine hlift.trans (mul_le_mul_of_nonneg_left ?_ hCB_nn)
        exact add_le_add (add_le_add le_rfl hwm_le) (Finset.sum_le_sum fun k _ ↦ hXk_le k)
      have hlim_L : Tendsto (fun m ↦ ‖extendSobolev (Mχ ∘L Q) s ε (wm m)‖) atTop
          (𝓝 ‖extendSobolev (Mχ ∘L Q) s ε w‖) :=
        ((extendSobolev (Mχ ∘L Q) s ε).continuous.norm.tendsto w).comp hwm_tend
      have hlim_R : Tendsto (fun m ↦ CB * (‖extendSobolev T_op s 0 (wm m)‖ + ‖w‖ +
            ∑ k : κ, (‖g k‖ + Ccomm_γ k * ‖w‖))) atTop (𝓝 K₁) := by
        have hTlim : Tendsto (fun m ↦ ‖extendSobolev T_op s 0 (wm m)‖) atTop (𝓝 0) := by
          have h := ((extendSobolev T_op s 0).continuous.norm.tendsto w).comp hwm_tend
          rw [hTw0, norm_zero] at h
          exact h
        have h1 : Tendsto (fun m ↦ CB * (‖extendSobolev T_op s 0 (wm m)‖ + ‖w‖ +
            ∑ k : κ, (‖g k‖ + Ccomm_γ k * ‖w‖))) atTop
            (𝓝 (CB * (0 + ‖w‖ + ∑ k : κ, (‖g k‖ + Ccomm_γ k * ‖w‖)))) :=
          tendsto_const_nhds.mul ((hTlim.add tendsto_const_nhds).add tendsto_const_nhds)
        simpa only [zero_add] using h1
      exact le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall hstep_m)
    have hiter_bd : ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2 (iterComm [realToComplex χ] Q u)‖ ≤
          Citer_χ * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := fun u ↦ by
      have h1 := hCiter_χ δ hδ u
      have h1eq : s - (s - (([realToComplex χ] : List _).length : ℕ)) = 1 := by simp
      rw [h1eq] at h1
      exact (norm_toBesselPotentialSpaceCLM_mono hε1 _).trans h1
    have hQχ_split : Q ∘L Mχ = Mχ ∘L Q + iterComm [realToComplex χ] Q := by
      ext u x
      simp only [add_apply, ContinuousLinearMap.comp_apply, iterComm_cons, iterComm_nil, sub_apply]
      ring
    obtain ⟨C1, _, hC1⟩ := hMχQ_bd
    rw [hQχ_split, extendSobolev_add ⟨C1, hC1⟩ ⟨Citer_χ, hiter_bd⟩, add_apply]
    exact (norm_add_le _ _).trans (add_le_add hMχQ_le_K₁ (norm_extendSobolev_apply_le hiter_bd w))
  let L : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ sobolevPairing s w (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 (Mχ φ))
      map_add' := fun φ₁ φ₂ ↦ by simp only [map_add]
      map_smul' := fun c φ ↦ by simp only [map_smul, RingHom.id_apply] }
  have hL_bd : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ‖L φ‖ ≤ K * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(s + ε)) 2 φ‖ := fun φ ↦ by
    let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
    have hδ_mem : ∀ m : ℕ, δ m ∈ Set.Ioc (0 : ℝ) 1 := fun m ↦
      ⟨by dsimp only [δ]; positivity,
       div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)⟩
    let b : ℕ → ℂ := fun m ↦
      sobolevPairing ε (extendSobolev (regBesselOp s 4 (δ m) ∘L Mχ) s ε w)
        (SchwartzMap.toBesselPotentialSpaceCLM (-ε) 2 (besselOp (-s) φ))
    have hb_norm : ∀ m : ℕ,
        ‖b m‖ ≤ K * ‖SchwartzMap.toBesselPotentialSpaceCLM (-(s + ε)) 2 φ‖ := fun m ↦ by
      have hpair := norm_sobolevPairing_le ε
        (extendSobolev (regBesselOp s 4 (δ m) ∘L Mχ) s ε w)
        (SchwartzMap.toBesselPotentialSpaceCLM (-ε) 2 (besselOp (-s) φ))
      have hbess : ‖SchwartzMap.toBesselPotentialSpaceCLM (-ε) 2 (besselOp (-s) φ)‖ =
          ‖SchwartzMap.toBesselPotentialSpaceCLM (-(s + ε)) 2 φ‖ := by
        rw [norm_besselOp, show -ε + -s = -(s + ε) by ring]
      rw [hbess] at hpair
      exact hpair.trans (mul_le_mul_of_nonneg_right (hQχ_unif (δ m) (hδ_mem m)) (norm_nonneg _))
    have hb_tend : Tendsto b atTop (𝓝 (L φ)) := by
      obtain ⟨CMχ, _, hCMχ⟩ :=
        exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le (-s) (realToComplex χ)
      have hb_eq : ∀ m : ℕ, b m =
          sobolevPairing s w (extendSobolev Mχ (-s) (-s)
            (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2
              (regBesselOp s 4 (δ m) (besselOp (-s) φ)))) := fun m ↦ by
        obtain ⟨CQχ, _, hCQχ⟩ := exists_bound_comp
          (exists_bound_mono_domain (by push_cast; linarith : ε + s - (4 : ℕ) ≤ s)
            (exists_norm_regBesselOp_le_order_sub (n := n) s 4 (hδ_mem m).1 ε))
          (exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s (realToComplex χ))
        have hadj : ∀ u ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
            ∫ x, (regBesselOp s 4 (δ m) ∘L Mχ) u x * ψ x =
              ∫ x, u x * (Mχ ∘L regBesselOp s 4 (δ m)) ψ x := fun u ψ ↦ by
          simp only [ContinuousLinearMap.comp_apply]
          rw [integral_mul_regBesselOp, integral_mul_smulLeftCLM]
        change sobolevPairing ε (extendSobolev (regBesselOp s 4 (δ m) ∘L Mχ) s ε w)
            (SchwartzMap.toBesselPotentialSpaceCLM (-ε) 2 (besselOp (-s) φ)) = _
        rw [sobolevPairing_extendSobolev_schwartz ⟨CQχ, hCQχ⟩ hadj w (besselOp (-s) φ),
          extendSobolev_apply_schwartz ⟨CMχ, hCMχ⟩]
        rfl
      have hL_eq : L φ =
          sobolevPairing s w (extendSobolev Mχ (-s) (-s)
            (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ)) := by
        change sobolevPairing s w (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 (Mχ φ)) = _
        rw [extendSobolev_apply_schwartz ⟨CMχ, hCMχ⟩]
      change Tendsto (fun m ↦ b m) atTop (𝓝 (L φ))
      rw [hL_eq]
      simp_rw [hb_eq]
      exact ((sobolevPairing s w).continuous.comp
        (extendSobolev Mχ (-s) (-s)).continuous).continuousAt.tendsto.comp
        (tendsto_regBesselOp_besselOp_neg s (-s) 4 φ)
    exact le_of_tendsto hb_tend.norm (Eventually.of_forall hb_norm)
  obtain ⟨u', _, hu'⟩ := exists_sobolev_of_bound (s + ε) L hK_nn hL_bd
  exact ⟨u', hu'⟩

/-! ### Local Sobolev regularity, bootstrap induction, and local smooth density -/

/-- A Borel measure `μ` on `EuclideanSpace ℝ (Fin n)` is locally in `H^s` on `Metric.ball x₀ r`
if there exists `u ∈ H^s` representing `μ` on all complex Schwartz test functions compactly
supported in `Metric.ball x₀ r`. -/
def LocallyInSobolev (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r s : ℝ) : Prop :=
  ∃ u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ),
    ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      HasCompactSupport (φ : _ → ℂ) → tsupport (φ : _ → ℂ) ⊆ Metric.ball x₀ r →
      sobolevPairing s u (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) = ∫ x, φ x ∂μ

@[simp]
lemma locallyInSobolev_iff (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r s : ℝ) :
    LocallyInSobolev μ x₀ r s ↔
      ∃ u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ),
        ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
          HasCompactSupport (φ : _ → ℂ) → tsupport (φ : _ → ℂ) ⊆ Metric.ball x₀ r →
          sobolevPairing s u (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) = ∫ x, φ x ∂μ :=
  Iff.rfl

private lemma locallyInSobolev_mono_radius {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} {r₁ r₂ s : ℝ} (hr : r₁ ≤ r₂)
    (h : LocallyInSobolev μ x₀ r₂ s) : LocallyInSobolev μ x₀ r₁ s := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, fun φ hsupp hsub ↦ hu φ hsupp (hsub.trans (Metric.ball_subset_ball hr))⟩

private lemma locallyInSobolev_step {κ : Type*} [Fintype κ]
    (X : κ → SchwartzVecField n) (X₀_raw : SchwartzVecField n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {R ε : ℝ} (hε1 : ε ≤ 1)
    (hinv : ∀ w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      HasCompactSupport (w : _ → ℂ) → tsupport (w : _ → ℂ) ⊆ Metric.ball x₀ R →
      ∫ x, stratonovichAdjCLM X X₀_raw w x ∂μ = 0)
    (hsub : ∀ χ : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      HasCompactSupport (χ : _ → ℝ) → tsupport (χ : _ → ℝ) ⊆ Metric.ball x₀ R →
      ∃ C, 0 ≤ C ∧ ∀ u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        ‖SchwartzMap.toBesselPotentialSpaceCLM ε 2
            (SchwartzMap.smulLeftCLM ℂ (realToComplex χ : _ → ℂ) u)‖ ≤
          C * opEnergy (sumOfSquaresOp X (driftOfStratonovich X X₀_raw)
            (driftOfStratonovich X X₀_raw).div) u)
    {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂R : r₂ ≤ R)
    (hloc : LocallyInSobolev μ x₀ r₂ s) :
    LocallyInSobolev μ x₀ r₁ (s + ε) := by
  obtain ⟨u, hu⟩ := hloc
  let d : ℝ := (r₂ - r₁) / 10
  have hd : 0 < d := by dsimp only [d]; linarith
  let a : ℕ → ℝ := fun j ↦ r₁ + (j : ℝ) * d
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦ by dsimp only [a]; positivity
  have ha_lt : ∀ {i j : ℕ}, i < j → a i < a j := fun {i j} hij ↦ by
    dsimp only [a]
    have hcast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
    nlinarith
  have ha9_lt : a 9 < r₂ := by dsimp only [a, d]; push_cast; linarith
  let η := ballCutoff x₀ (a 6) (a 7) (ha_pos 6) (ha_lt (by decide))
  let ψ₀ := ballCutoff x₀ (a 7) (a 8) (ha_pos 7) (ha_lt (by decide))
  let ψ₁ := ballCutoff x₀ (a 8) (a 9) (ha_pos 8) (ha_lt (by decide))
  have hη₀ : ∀ x, η x * ψ₀ x = η x := fun x ↦
    mul_ballCutoff_eq_of_tsupport_subset (ha_pos 7) (ha_lt (by decide))
      (by rw [tsupport_ballCutoff_eq]) x
  have hη₁ : ∀ x, η x * ψ₁ x = η x := fun x ↦
    mul_ballCutoff_eq_of_tsupport_subset (ha_pos 8) (ha_lt (by decide))
      (by rw [tsupport_ballCutoff_eq]
          exact Metric.closedBall_subset_closedBall (ha_lt (by decide)).le) x
  have h₀₁ : ∀ x, ψ₀ x * ψ₁ x = ψ₀ x := fun x ↦
    mul_ballCutoff_eq_of_tsupport_subset (ha_pos 8) (ha_lt (by decide))
      (by rw [tsupport_ballCutoff_eq]) x
  have hψ₁_supp : HasCompactSupport (ψ₁ : _ → ℝ) := hasCompactSupport_ballCutoff _ _
  have hψ₁_sub : tsupport (ψ₁ : _ → ℝ) ⊆ Metric.ball x₀ r₂ := by
    rw [tsupport_ballCutoff_eq]; exact Metric.closedBall_subset_ball ha9_lt
  have hu_sol : ∀ w : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      HasCompactSupport (w : _ → ℂ) → tsupport (w : _ → ℂ) ⊆ Metric.ball x₀ r₂ →
      sobolevPairing s u (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2
        (stratonovichAdjCLM X X₀_raw w)) = 0 := fun w hw_supp hw_sub ↦ by
    rw [hu _ (hasCompactSupport_stratonovichAdjCLM X X₀_raw hw_supp)
      ((tsupport_stratonovichAdjCLM_subset X X₀_raw w).trans hw_sub)]
    exact hinv w hw_supp (hw_sub.trans (Metric.ball_subset_ball hr₂R))
  obtain ⟨g, hg⟩ :=
    exists_weak_actCLM_in_sobolev X X₀_raw hη₀ hη₁ h₀₁ hψ₁_supp hψ₁_sub hu_sol
  let Mη := SchwartzMap.smulLeftCLM ℂ (realToComplex η : _ → ℂ)
  let w : H^{s}(EuclideanSpace ℝ (Fin n), ℂ) := extendSobolev Mη s s u
  obtain ⟨CMη, _, hCMη⟩ := exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s (realToComplex η)
  have hw_eq_μ : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      HasCompactSupport (φ : _ → ℂ) → tsupport (φ : _ → ℂ) ⊆ Metric.ball x₀ (a 6) →
      sobolevPairing s w (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) = ∫ x, φ x ∂μ := by
    intro φ hφ_supp hφ_sub
    rw [sobolevPairing_extendSobolev_schwartz ⟨CMη, hCMη⟩
      (integral_mul_smulLeftCLM (realToComplex η)) u φ,
      smulLeftCLM_eq_self_of_tsupport_subset
        (fun x hx ↦ ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hx))
        hφ_sub]
    exact hu φ hφ_supp (hφ_sub.trans (Metric.ball_subset_ball
      ((ha_lt (by decide : 6 < 9)).trans ha9_lt).le))
  have hw_sol : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      HasCompactSupport (φ : _ → ℂ) → tsupport (φ : _ → ℂ) ⊆ Metric.ball x₀ (a 6) →
      sobolevPairing s w (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2
        (stratonovichAdjCLM X X₀_raw φ)) = 0 := fun φ hφ_supp hφ_sub ↦ by
    rw [hw_eq_μ _ (hasCompactSupport_stratonovichAdjCLM X X₀_raw hφ_supp)
      ((tsupport_stratonovichAdjCLM_subset X X₀_raw φ).trans hφ_sub)]
    exact hinv φ hφ_supp (hφ_sub.trans (Metric.ball_subset_ball
      (((ha_lt (by decide : 6 < 9)).trans ha9_lt).le.trans hr₂R)))
  let χ := ballCutoff x₀ r₁ (a 1) hr₁ (by dsimp only [a]; push_cast; linarith)
  let η' := ballCutoff x₀ (a 1) (a 2) (ha_pos 1) (ha_lt (by decide))
  let ψ₀' := ballCutoff x₀ (a 2) (a 3) (ha_pos 2) (ha_lt (by decide))
  let ψ₁' := ballCutoff x₀ (a 3) (a 4) (ha_pos 3) (ha_lt (by decide))
  have hχη' : ∀ x, χ x * η' x = χ x := fun x ↦
    mul_ballCutoff_eq_of_tsupport_subset (ha_pos 1) (ha_lt (by decide))
      (by rw [tsupport_ballCutoff_eq]) x
  have hη'₀ : ∀ x, η' x * ψ₀' x = η' x := fun x ↦
    mul_ballCutoff_eq_of_tsupport_subset (ha_pos 2) (ha_lt (by decide))
      (by rw [tsupport_ballCutoff_eq]) x
  have hη'₁ : ∀ x, η' x * ψ₁' x = η' x := fun x ↦
    mul_ballCutoff_eq_of_tsupport_subset (ha_pos 3) (ha_lt (by decide))
      (by rw [tsupport_ballCutoff_eq]
          exact Metric.closedBall_subset_closedBall (ha_lt (by decide)).le) x
  have h₀₁' : ∀ x, ψ₀' x * ψ₁' x = ψ₀' x := fun x ↦
    mul_ballCutoff_eq_of_tsupport_subset (ha_pos 3) (ha_lt (by decide))
      (by rw [tsupport_ballCutoff_eq]) x
  have hχ_supp : HasCompactSupport (χ : _ → ℝ) := hasCompactSupport_ballCutoff _ _
  have hχ_sub : tsupport (χ : _ → ℝ) ⊆ Metric.ball x₀ R := by
    rw [tsupport_ballCutoff_eq]
    exact Metric.closedBall_subset_ball
      (((ha_lt (by decide : 1 < 9)).trans ha9_lt).trans_le hr₂R)
  have hψ₁'_supp : HasCompactSupport (ψ₁' : _ → ℝ) := hasCompactSupport_ballCutoff _ _
  have hψ₁'_sub : tsupport (ψ₁' : _ → ℝ) ⊆ Metric.ball x₀ (a 6) := by
    rw [tsupport_ballCutoff_eq]
    exact Metric.closedBall_subset_ball (ha_lt (by decide : 4 < 6))
  obtain ⟨Csub, hCsub_nn, hCsub⟩ := hsub χ hχ_supp hχ_sub
  obtain ⟨u', hu'⟩ := exists_sobolev_gain_of_weak_actCLM X X₀_raw hχη' hη'₀ hη'₁ h₀₁'
    hψ₁'_supp hψ₁'_sub hε1 hCsub_nn hCsub g hg hw_sol
  refine ⟨u', fun φ hφ_supp hφ_sub ↦ ?_⟩
  rw [hu' φ, smulLeftCLM_eq_self_of_tsupport_subset
    (fun x hx ↦ ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hx)) hφ_sub]
  exact hw_eq_μ φ hφ_supp
    (hφ_sub.trans (Metric.ball_subset_ball (by dsimp only [a]; push_cast; linarith)))

/-- **Local smooth Lebesgue density under Hörmander's condition on `EuclideanSpace ℝ (Fin n)`.**
Around every point `x₀`, an infinitesimally invariant probability measure `μ` of a smooth
Hörmander diffusion `(V₀, V)` coincides on some open ball `Metric.ball x₀ r` with a globally
$C^\infty$ function `ρ₀`. -/
theorem exists_local_smooth_density_hormander {κ : Type*} [Fintype κ]
    {V₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : κ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    [IsHormanderDiffusion V₀ V]
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsInfinitesimallyInvariantProbMeasure V₀ V μ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ r : ℝ, 0 < r ∧ ∃ ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ρ₀ ∧
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball x₀ r → ∫ x, φ x ∂μ = ∫ x, φ x * ρ₀ x := by
  have hprob : IsProbabilityMeasure μ := hμ.1
  obtain ⟨X, X₀_raw, R, ε, hR_pos, _, hε_pos, hε_le1, hinv, hsub⟩ :=
    exists_local_subelliptic_hormander hμ x₀
  let s₀ : ℝ := -((n : ℝ) / 2 + 1)
  let rad : ℕ → ℝ := fun m ↦ R / 2 + R / (2 * ((m : ℝ) + 1))
  have hrad_pos : ∀ m : ℕ, 0 < rad m := fun m ↦ by dsimp only [rad]; positivity
  have hrad_le_R : ∀ m : ℕ, rad m ≤ R := fun m ↦ by
    dsimp only [rad]
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : R / (2 * ((m : ℝ) + 1)) ≤ R / 2 :=
      div_le_div_of_nonneg_left hR_pos.le (by positivity) (by linarith)
    linarith
  have hrad_dec : ∀ m : ℕ, rad (m + 1) < rad m := fun m ↦ by
    dsimp only [rad]
    have hlt : 2 * ((m : ℝ) + 1) < 2 * (((m + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
    have hdiv := div_lt_div_of_pos_left hR_pos (by positivity) hlt
    linarith
  have hboot : ∀ m : ℕ, LocallyInSobolev μ x₀ (rad m) (s₀ + (m : ℝ) * ε) := by
    intro m
    induction m with
    | zero =>
      have h0 : s₀ + ((0 : ℕ) : ℝ) * ε = s₀ := by simp
      rw [h0]
      obtain ⟨u₀, hu₀⟩ := exists_sobolev_of_measure μ
      exact ⟨u₀, fun φ _ _ ↦ hu₀ φ⟩
    | succ m ih =>
      have hstep := locallyInSobolev_step X X₀_raw hε_le1 hinv hsub
        (hrad_pos (m + 1)) (hrad_dec m) (hrad_le_R m) ih
      have hidx : s₀ + (m : ℝ) * ε + ε = s₀ + ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
      rwa [hidx] at hstep
  have hboot_half : ∀ m : ℕ, LocallyInSobolev μ x₀ (R / 2) (s₀ + (m : ℝ) * ε) := fun m ↦ by
    have hpos : (0 : ℝ) < R / (2 * ((m : ℝ) + 1)) := by positivity
    exact locallyInSobolev_mono_radius (by dsimp only [rad]; linarith) (hboot m)
  let χ₀ := ballCutoff x₀ (R / 4) (R / 3) (by positivity) (by linarith)
  have hχ₀_one : ∀ x ∈ Metric.ball x₀ (R / 4), χ₀ x = 1 := fun x hx ↦
    ballCutoff_apply_of_mem_closedBall _ _ (Metric.ball_subset_closedBall hx)
  have hχ₀_supp : HasCompactSupport (χ₀ : _ → ℝ) := hasCompactSupport_ballCutoff _ _
  have hχ₀_sub : tsupport (χ₀ : _ → ℝ) ⊆ Metric.ball x₀ (R / 2) := by
    rw [tsupport_ballCutoff_eq]
    exact Metric.closedBall_subset_ball (by linarith)
  have hsob_all : ∀ s : ℝ, ∃ u : H^{s}(EuclideanSpace ℝ (Fin n), ℂ),
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        sobolevPairing s u (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 φ) =
          ∫ x, realToComplex χ₀ x * φ x ∂μ := fun s ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt ((s - s₀) / ε)
    have hsm : s ≤ s₀ + (m : ℝ) * ε := by
      have h1 := (div_lt_iff₀ hε_pos).mp hm
      linarith
    obtain ⟨um, hum⟩ := hboot_half m
    let Mχ₀ := SchwartzMap.smulLeftCLM ℂ (realToComplex χ₀ : _ → ℂ)
    obtain ⟨Cχ₀, _, hCχ₀⟩ := exists_bound_mono_domain hsm
      (exists_norm_toBesselPotentialSpaceCLM_smulLeftCLM_le s (realToComplex χ₀))
    refine ⟨extendSobolev Mχ₀ (s₀ + (m : ℝ) * ε) s um, fun φ ↦ ?_⟩
    rw [sobolevPairing_extendSobolev_schwartz ⟨Cχ₀, hCχ₀⟩
      (integral_mul_smulLeftCLM (realToComplex χ₀)) um φ]
    rw [hum (Mχ₀ φ)
      (hasCompactSupport_smulLeftCLM_left (hasCompactSupport_realToComplex hχ₀_supp) φ)
      ((tsupport_smulLeftCLM_subset_left _ _).trans
        ((tsupport_realToComplex_subset χ₀).trans hχ₀_sub))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [Mχ₀]
    rw [SchwartzMap.smulLeftCLM_apply_apply (realToComplex χ₀).hasTemperateGrowth, smul_eq_mul]
  obtain ⟨ρ₀, hρ₀_smooth, hρ₀_int⟩ :=
    exists_contDiff_of_forall_sobolev μ x₀ χ₀ hχ₀_one hsob_all
  exact ⟨R / 4, by positivity, ρ₀, hρ₀_smooth, hρ₀_int⟩

end ProbabilityTheory
