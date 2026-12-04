module

public import PaperLib.Probability.SingularSPDE.DistributionalReconstruction
import PaperLib.Probability.SingularSPDE.AnisotropicMollifier

import TauCeti.Analysis.Distribution.TestFunction.Convergence

/-!
# Proof of Hairer's Negative-Regularity Distributional Reconstruction Theorem

This module proves `ProbabilityTheory.hairer_distributional_reconstruction_neg` via the
Caravenna–Zambotti mollifier-series construction (without wavelets), using the vanishing-moment
mollifier and anisotropic Taylor remainder bounds from `AnisotropicMollifier`:

1. Local model-norm bounds and continuity for `x ↦ (P x (f x))(ρ_{m, x})`.
2. Construction of the reconstructed distribution `R ∈ 𝓓'(ℝ^d, ℝ)` via `TestFunction.mkCLM`.
3. Head/tail decomposition proving `HasReconstructionBound`.
-/

open Finset MeasureTheory TopologicalSpace Filter ContinuousLinearMap PaperLib.ProbabilityTheory
open scoped Distributions Topology ContDiff Pointwise

namespace ProbabilityTheory

/-! ### Section 4: Local model bounds, continuity, and construction of `R` -/

section ModelBoundsAndDistribution

variable {d : ℕ} {I : Type*} {T : I → Type*}
  [Finite I]
  [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
  {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ} {α₀ γ : ℝ}
  {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
  {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
  {f : (Fin d → ℝ) → ∀ a, T a}

omit [Finite I] in
private lemma model_diff_bound_on_compact [Fintype I]
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x ∈ K, ∀ z ∈ K, ∀ m : ℕ,
      |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos m) ρ)| ≤
        A * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          scaledDist s x z ^ (γ - deg b) * dyadScale m ^ deg b := by
  classical
  obtain ⟨Cm, hCm, hP, _⟩ := (isDistributionalModel_iff.mp hmod).2.2.2.2 K hK
  obtain ⟨Cf, hCf, _, hinc⟩ := (isDistModelledDistribution_iff.mp hf) K hK
  refine ⟨Cρ * Cm * Cf, by positivity, fun x hx z hz m ↦ ?_⟩
  have hscale : scaledTestFunction s x (dyadScale_pos m) ρ =
      Cρ • scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ) := by
    rw [scaledTestFunction_smul, smul_smul, mul_inv_cancel₀ hCρ.ne', one_smul]
  rw [hscale, map_smul, smul_eq_mul, abs_mul, abs_of_pos hCρ]
  let τ : ∀ a, T a := f x - Γ x z (f z)
  have hsum : P x τ (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ)) =
      ∑ b : I, P x (gradedSingle b (τ b))
        (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ)) := by
    conv_lhs => rw [← sum_gradedSingle_gradedProj τ, map_sum]
    simp [gradedProj_apply]
  have hzero_ge : ∀ b : I, γ ≤ deg b → τ b = 0 := fun b hb ↦ by
    have h1 : f x b = 0 := htrunc x (Set.mem_univ x) b hb
    have h2 : Γ x z (f z) b = 0 :=
      (isDistributionalModel_iff.mp hmod).2.2.1 x z |>.apply_eq_zero fun a hba ↦
        htrunc z (Set.mem_univ z) a (hb.trans hba)
    simp [τ, h1, h2]
  have hfilt : ∑ b : I, P x (gradedSingle b (τ b))
        (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ)) =
      ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
        P x (gradedSingle b (τ b)) (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun b : I ↦ deg b < γ)]
    suffices h0 : ∑ b ∈ univ.filter (fun b : I ↦ ¬deg b < γ),
        P x (gradedSingle b (τ b)) (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ)) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [hzero_ge b (not_lt.mp (mem_filter.mp hb).2), map_zero, map_zero]; rfl
  rw [hsum, hfilt]
  calc Cρ * |∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          P x (gradedSingle b (τ b)) (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ))|
      ≤ Cρ * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          |P x (gradedSingle b (τ b)) (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hCρ.le
    _ ≤ Cρ * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          Cm * Cf * (scaledDist s x z ^ (γ - deg b) * dyadScale m ^ deg b) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦ ?_) hCρ.le
        have hlt : deg b < γ := (mem_filter.mp hb).2
        have hbP := hP x hx (dyadScale m) (dyadScale_pos m) (dyadScale_le_one m)
          (Cρ⁻¹ • ρ) hρ_ub b (gradedSingle b (τ b))
          (fun c hc ↦ gradedSingle_apply_of_ne (τ b) hc)
        rw [gradedSingle_apply_same] at hbP
        have hτb : ‖τ b‖ ≤ Cf * scaledDist s x z ^ (γ - deg b) := hinc x hx z hz b hlt
        calc |P x (gradedSingle b (τ b)) (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ))|
            ≤ Cm * ‖τ b‖ * dyadScale m ^ deg b := hbP
          _ ≤ Cm * (Cf * scaledDist s x z ^ (γ - deg b)) * dyadScale m ^ deg b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτb hCm)
                (Real.rpow_nonneg (dyadScale_pos m).le _)
          _ = Cm * Cf * (scaledDist s x z ^ (γ - deg b) * dyadScale m ^ deg b) := by ring
    _ = Cρ * Cm * Cf * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          scaledDist s x z ^ (γ - deg b) * dyadScale m ^ deg b := by
        rw [← Finset.mul_sum]; ring

private lemma model_self_bound_on_compact
    (hα₀ : ∀ a : I, α₀ ≤ deg a)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ m : ℕ,
      |P x (f x) (scaledTestFunction s x (dyadScale_pos m) ρ)| ≤ B * dyadScale m ^ α₀ := by
  classical
  cases nonempty_fintype I
  obtain ⟨Cm, hCm, hP, _⟩ := (isDistributionalModel_iff.mp hmod).2.2.2.2 K hK
  obtain ⟨Cf, hCf, hfb, _⟩ := (isDistModelledDistribution_iff.mp hf) K hK
  refine ⟨Cρ * (Fintype.card I : ℝ) * (Cm * Cf), by positivity, fun x hx m ↦ ?_⟩
  have hscale : scaledTestFunction s x (dyadScale_pos m) ρ =
      Cρ • scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ) := by
    rw [scaledTestFunction_smul, smul_smul, mul_inv_cancel₀ hCρ.ne', one_smul]
  rw [hscale, map_smul, smul_eq_mul, abs_mul, abs_of_pos hCρ]
  have hsum : P x (f x) (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ)) =
      ∑ a : I, P x (gradedSingle a (f x a))
        (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ)) := by
    conv_lhs => rw [← sum_gradedSingle_gradedProj (f x), map_sum]
    simp [gradedProj_apply]
  rw [hsum]
  calc Cρ * |∑ a : I, P x (gradedSingle a (f x a))
          (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ))|
      ≤ Cρ * ∑ a : I, |P x (gradedSingle a (f x a))
          (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hCρ.le
    _ ≤ Cρ * ∑ _a : I, Cm * Cf * dyadScale m ^ α₀ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) hCρ.le
        have haP := hP x hx (dyadScale m) (dyadScale_pos m) (dyadScale_le_one m)
          (Cρ⁻¹ • ρ) hρ_ub a (gradedSingle a (f x a))
          (fun c hc ↦ gradedSingle_apply_of_ne (f x a) hc)
        rw [gradedSingle_apply_same] at haP
        have hfxa : ‖f x a‖ ≤ Cf := by
          by_cases hlt : deg a < γ
          · exact hfb x hx a hlt
          · rw [htrunc x (Set.mem_univ x) a (not_lt.mp hlt), norm_zero]; exact hCf
        have hpow : dyadScale m ^ deg a ≤ dyadScale m ^ α₀ :=
          Real.rpow_le_rpow_of_exponent_ge (dyadScale_pos m) (dyadScale_le_one m) (hα₀ a)
        calc |P x (gradedSingle a (f x a)) (scaledTestFunction s x (dyadScale_pos m) (Cρ⁻¹ • ρ))|
            ≤ Cm * ‖f x a‖ * dyadScale m ^ deg a := haP
          _ ≤ Cm * Cf * dyadScale m ^ deg a :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfxa hCm)
                (Real.rpow_nonneg (dyadScale_pos m).le _)
          _ ≤ Cm * Cf * dyadScale m ^ α₀ :=
              mul_le_mul_of_nonneg_left hpow (mul_nonneg hCm hCf)
    _ = Cρ * (Fintype.card I : ℝ) * (Cm * Cf) * dyadScale m ^ α₀ := by simp [mul_assoc]

private lemma model_fixed_bound_on_compact
    (hα₀ : ∀ a : I, α₀ ≤ deg a)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ))
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {z : Fin d → ℝ} (hz : z ∈ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ m : ℕ,
      |P z (f z) (scaledTestFunction s x (dyadScale_pos m) ρ)| ≤ B * dyadScale m ^ α₀ := by
  classical
  cases nonempty_fintype I
  obtain ⟨B₁, hB₁, hb₁⟩ := model_self_bound_on_compact hα₀ hmod hf htrunc hCρ hρ_ub hK
  obtain ⟨A, hA, hbA⟩ := model_diff_bound_on_compact hmod hf htrunc hCρ hρ_ub hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let R' : ℝ := max R 0
  have hK' : K ⊆ Metric.closedBall (0 : Fin d → ℝ) R' :=
    hKR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let D : ℝ := ∑ i : Fin d, max 1 ((2 * R') ^ ((s i : ℝ)⁻¹))
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)
  let S : ℝ := ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ), D ^ (γ - deg b)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg hD _
  refine ⟨B₁ + A * S, by positivity, fun x hx m ↦ ?_⟩
  have hre : P z (f z) (scaledTestFunction s x (dyadScale_pos m) ρ) =
      P x (f x) (scaledTestFunction s x (dyadScale_pos m) ρ) -
      P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos m) ρ) := by
    have hrec := (isDistributionalModel_iff.mp hmod).2.2.2.1 x z (f z)
    rw [map_sub, sub_apply, hrec]; ring
  rw [hre, add_mul]
  refine (abs_sub _ _).trans (add_le_add (hb₁ x hx m) ?_)
  refine (hbA x hx z hz m).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦ ?_) hA
  have hlt : deg b < γ := (mem_filter.mp hb).2
  have hsd : scaledDist s x z ≤ D := scaledDist_le_on_closedBall s (hK' hx) (hK' hz)
  have hpow1 : scaledDist s x z ^ (γ - deg b) ≤ D ^ (γ - deg b) :=
    Real.rpow_le_rpow (scaledDist_nonneg s x z) hsd (sub_nonneg.mpr hlt.le)
  have hpow2 : dyadScale m ^ deg b ≤ dyadScale m ^ α₀ :=
    Real.rpow_le_rpow_of_exponent_ge (dyadScale_pos m) (dyadScale_le_one m) (hα₀ b)
  exact mul_le_mul hpow1 hpow2 (Real.rpow_nonneg (dyadScale_pos m).le _) (Real.rpow_nonneg hD _)

private lemma continuous_model_self_scaled
    (hs : IsScaling s)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ)) (m : ℕ) :
    Continuous (fun x : Fin d → ℝ ↦ P x (f x) (scaledTestFunction s x (dyadScale_pos m) ρ)) := by
  classical
  cases nonempty_fintype I
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨A, hA, hbA⟩ := model_diff_bound_on_compact hmod hf htrunc hCρ hρ_ub
    (isCompact_closedBall x₀ 1)
  have hfixed_cont : ContinuousAt
      (fun x : Fin d → ℝ ↦ P x₀ (f x₀) (scaledTestFunction s x (dyadScale_pos m) ρ)) x₀ :=
    (continuous_dist_scaled s (dyadScale_pos m) (P x₀ (f x₀)) ρ).continuousAt
  have hbound_cont : ContinuousAt (fun x : Fin d → ℝ ↦
      A * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
        scaledDist s x x₀ ^ (γ - deg b) * dyadScale m ^ deg b) x₀ := by
    refine (continuous_const.mul (continuous_finsetSum _ fun b hb ↦ ?_)).continuousAt
    have hlt : deg b < γ := (mem_filter.mp hb).2
    exact ((continuous_scaledDist_left s x₀).rpow_const
      fun _ ↦ Or.inr (sub_nonneg.mpr hlt.le)).mul continuous_const
  have hbound_zero : A * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
      scaledDist s x₀ x₀ ^ (γ - deg b) * dyadScale m ^ deg b = 0 := by
    have hsum0 : ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
        scaledDist s x₀ x₀ ^ (γ - deg b) * dyadScale m ^ deg b = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hne : γ - deg b ≠ 0 := sub_ne_zero.mpr (mem_filter.mp hb).2.ne'
        rw [scaledDist_self hs x₀, Real.zero_rpow hne, zero_mul]
    rw [hsum0, mul_zero]
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hfixed_cont (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp hbound_cont (ε / 2) (half_pos hε)
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ hδ₂), fun x hx ↦ ?_⟩
  have hx1 : x ∈ Metric.closedBall x₀ 1 :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hx (min_le_left _ _)))
  have hsplit : P x (f x) (scaledTestFunction s x (dyadScale_pos m) ρ) -
      P x₀ (f x₀) (scaledTestFunction s x₀ (dyadScale_pos m) ρ) =
      P x (f x - Γ x x₀ (f x₀)) (scaledTestFunction s x (dyadScale_pos m) ρ) +
      (P x₀ (f x₀) (scaledTestFunction s x (dyadScale_pos m) ρ) -
        P x₀ (f x₀) (scaledTestFunction s x₀ (dyadScale_pos m) ρ)) := by
    have hrec := (isDistributionalModel_iff.mp hmod).2.2.2.1 x x₀ (f x₀)
    rw [map_sub, sub_apply, hrec]; ring
  rw [Real.dist_eq, hsplit]
  have ht1 : |P x (f x - Γ x x₀ (f x₀)) (scaledTestFunction s x (dyadScale_pos m) ρ)| < ε / 2 := by
    have hle := hbA x hx1 x₀ (Metric.mem_closedBall_self zero_le_one) m
    have hclose := h₂ (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _)))
    rw [hbound_zero, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hA
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (scaledDist_nonneg s x x₀) _)
        (Real.rpow_nonneg (dyadScale_pos m).le _)))] at hclose
    exact lt_of_le_of_lt hle hclose
  have ht2 : |P x₀ (f x₀) (scaledTestFunction s x (dyadScale_pos m) ρ) -
      P x₀ (f x₀) (scaledTestFunction s x₀ (dyadScale_pos m) ρ)| < ε / 2 := by
    simpa [Real.dist_eq] using
      h₁ (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _)))
  linarith [abs_add_le
    (P x (f x - Γ x x₀ (f x₀)) (scaledTestFunction s x (dyadScale_pos m) ρ))
    (P x₀ (f x₀) (scaledTestFunction s x (dyadScale_pos m) ρ) -
      P x₀ (f x₀) (scaledTestFunction s x₀ (dyadScale_pos m) ρ))]

private noncomputable def reconInitTerm (s : Fin d → ℕ)
    (P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)))
    (f : (Fin d → ℝ) → ∀ a, T a)
    (ρ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : ℝ :=
  ∫ x : Fin d → ℝ,
    (convTest (scaledTestFunction s 0 (dyadScale_pos 0) ρ) ψ : (Fin d → ℝ) → ℝ) x *
      P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ)

private noncomputable def reconStepTerm (s : Fin d → ℕ)
    (P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)))
    (f : (Fin d → ℝ) → ∀ a, T a)
    (ρ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (n : ℕ) : ℝ :=
  ∫ x : Fin d → ℝ,
    (convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ : (Fin d → ℝ) → ℝ) x *
      P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
        scaledTestFunction s x (dyadScale_pos n) ρ)

private noncomputable def fixedInitTerm (s : Fin d → ℕ)
    (P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)))
    (f : (Fin d → ℝ) → ∀ a, T a) (z : Fin d → ℝ)
    (ρ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : ℝ :=
  ∫ x : Fin d → ℝ,
    (convTest (scaledTestFunction s 0 (dyadScale_pos 0) ρ) ψ : (Fin d → ℝ) → ℝ) x *
      P z (f z) (scaledTestFunction s x (dyadScale_pos 0) ρ)

private noncomputable def fixedStepTerm (s : Fin d → ℕ)
    (P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)))
    (f : (Fin d → ℝ) → ∀ a, T a) (z : Fin d → ℝ)
    (ρ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (n : ℕ) : ℝ :=
  ∫ x : Fin d → ℝ,
    (convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ : (Fin d → ℝ) → ℝ) x *
      P z (f z) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
        scaledTestFunction s x (dyadScale_pos n) ρ)

private lemma tsupport_convTest_scaled_subset {s : Fin d → ℕ}
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    (m : ℕ) {K : Set (Fin d → ℝ)} (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (hψK : tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ K) :
    tsupport (convTest (scaledTestFunction s 0 (dyadScale_pos m) ρ) ψ : (Fin d → ℝ) → ℝ) ⊆
      Metric.closedBall (0 : Fin d → ℝ) 1 + K := by
  refine (tsupport_convTest_subset _ _).trans (Set.add_subset_add ?_ hψK)
  refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  have h1 := abs_coord_le_of_scaled_ne_zero hρ_supp hy i
  have h2 : dyadScale m ^ s i ≤ 1 := pow_le_one₀ (dyadScale_pos m).le (dyadScale_le_one m)
  simpa [Real.norm_eq_abs] using h1.trans h2

private lemma tsupport_convTest_diff_subset {s : Fin d → ℕ} (hs : IsScaling s)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    (n : ℕ) {K : Set (Fin d → ℝ)} (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ))
    (hψK : tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ K) :
    tsupport (convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ : (Fin d → ℝ) → ℝ) ⊆
      Metric.closedBall (0 : Fin d → ℝ) 1 + K := by
  refine (tsupport_convTest_subset _ _).trans (Set.add_subset_add ?_ hψK)
  refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_dyadScale_of_diff_ne_zero hs hρ_supp hy).trans (dyadScale_le_one n)

private lemma step_term_geometric_bound {M : ℕ}
    (hs : IsScaling s) (hM1 : 1 ≤ M)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    (hρ_int : ∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1)
    (hρ_mom : ∀ k : Fin d → ℕ, k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
      ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {G : ℕ → (Fin d → ℝ) → ℝ}
    {BG : ℝ} (hBG : 0 ≤ BG)
    (hG_bound : ∀ n, ∀ x ∈ Metric.closedBall (0 : Fin d → ℝ) 1 + K,
      |G n x| ≤ BG * dyadScale n ^ α₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)), tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ K →
        ∀ (Bψ : ℝ), 0 ≤ Bψ → (∀ w, ‖iteratedFDeriv ℝ M (ψ : (Fin d → ℝ) → ℝ) w‖ ≤ Bψ) →
        ∀ n : ℕ,
          |∫ x : Fin d → ℝ,
            (convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
              scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ : (Fin d → ℝ) → ℝ) x * G n x| ≤
            C * Bψ * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n := by
  let K₁ : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) 1 + K
  have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).add hK
  let V : ℝ := (volume K₁).toReal
  let Cρ_tay : ℝ := (Nat.factorial (M - 1) : ℝ)⁻¹ *
    (2 * ∫ z : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) z|)
  have hCρ_tay : 0 ≤ Cρ_tay := by
    have hint0 : 0 ≤ ∫ z : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) z| :=
      integral_nonneg fun _ ↦ abs_nonneg _
    positivity
  refine ⟨V * (Cρ_tay * BG), by positivity, fun ψ hψK Bψ hBψ hψB n ↦ ?_⟩
  let conv_n := convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
    scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ
  have hsupp : tsupport (conv_n : (Fin d → ℝ) → ℝ) ⊆ K₁ :=
    tsupport_convTest_diff_subset hs hρ_supp n ψ hψK
  have hcompl : ∀ x, x ∉ K₁ → (conv_n : (Fin d → ℝ) → ℝ) x * G n x = 0 := fun x hx ↦ by
    have h0 : (conv_n : (Fin d → ℝ) → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem)
    rw [h0, zero_mul]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hpt : ∀ x ∈ K₁, ‖(conv_n : (Fin d → ℝ) → ℝ) x * G n x‖ ≤
      Cρ_tay * BG * Bψ * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_convTest_diff_le_of_iteratedFDeriv_le hs hρ_supp hρ_int hρ_mom hM1 n ψ hBψ hψB x
    have h2 := hG_bound n x hx
    have hpow : dyadScale n ^ M * dyadScale n ^ α₀ = ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n := by
      rw [← Real.rpow_natCast (dyadScale n) M, ← Real.rpow_add (dyadScale_pos n), dyadScale_rpow]
    calc |(conv_n : (Fin d → ℝ) → ℝ) x| * |G n x|
        ≤ (Cρ_tay * dyadScale n ^ M * Bψ) * (BG * dyadScale n ^ α₀) :=
          mul_le_mul h1 h2 (abs_nonneg _)
            (mul_nonneg (mul_nonneg hCρ_tay (pow_nonneg (dyadScale_pos n).le M)) hBψ)
      _ = Cρ_tay * BG * Bψ * (dyadScale n ^ M * dyadScale n ^ α₀) := by ring
      _ = Cρ_tay * BG * Bψ * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n := by rw [hpow]
  have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (hs := hK₁.measure_lt_top (μ := volume)) hpt
  rw [Real.norm_eq_abs, Measure.real] at hbd
  calc |∫ x in K₁, (conv_n : (Fin d → ℝ) → ℝ) x * G n x|
      ≤ Cρ_tay * BG * Bψ * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n * V := hbd
    _ = V * (Cρ_tay * BG) * Bψ * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n := by ring

private lemma exists_recon_distribution {M : ℕ}
    (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hM1 : 1 ≤ M) (hMα : 0 < (M : ℝ) + α₀)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    (hρ_int : ∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1)
    (hρ_mom : ∀ k : Fin d → ℕ, k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
      ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0)
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ)) :
    ∃ R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ),
      (∀ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ), Summable (reconStepTerm s P f ρ ψ)) ∧
      (∀ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
        R ψ = reconInitTerm s P f ρ ψ + ∑' n : ℕ, reconStepTerm s P f ρ ψ n) := by
  have hcont_self : ∀ m : ℕ,
      Continuous (fun x : Fin d → ℝ ↦ P x (f x) (scaledTestFunction s x (dyadScale_pos m) ρ)) :=
    fun m ↦ continuous_model_self_scaled hs hmod hf htrunc hCρ hρ_ub m
  have hG_cont : ∀ n : ℕ, Continuous (fun x : Fin d → ℝ ↦
      P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
        scaledTestFunction s x (dyadScale_pos n) ρ)) := fun n ↦ by
    have hsum : (fun x : Fin d → ℝ ↦
        P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
          scaledTestFunction s x (dyadScale_pos n) ρ)) =
        fun x : Fin d → ℝ ↦
          P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ) +
          P x (f x) (scaledTestFunction s x (dyadScale_pos n) ρ) := by
      ext x; exact map_add _ _ _
    rw [hsum]; exact (hcont_self (n + 1)).add (hcont_self n)
  have hq_lt1 : (2 : ℝ) ^ (-((M : ℝ) + α₀)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_nn : 0 ≤ (2 : ℝ) ^ (-((M : ℝ) + α₀)) := Real.rpow_nonneg two_pos.le _
  have hcompact_bounds : ∀ K : Compacts (Fin d → ℝ),
      ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
        (∀ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ), tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ K →
          ∀ B₀ : ℝ, 0 ≤ B₀ → (∀ w, |(ψ : (Fin d → ℝ) → ℝ) w| ≤ B₀) →
            |reconInitTerm s P f ρ ψ| ≤ C₀ * B₀) ∧
        (∀ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ), tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ K →
          ∀ BM : ℝ, 0 ≤ BM → (∀ w, ‖iteratedFDeriv ℝ M (ψ : (Fin d → ℝ) → ℝ) w‖ ≤ BM) →
            ∀ n : ℕ, |reconStepTerm s P f ρ ψ n| ≤
              C₁ * BM * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n) := by
    intro K
    let K₁ : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) 1 + (K : Set (Fin d → ℝ))
    have hK₁ : IsCompact K₁ := (isCompact_closedBall _ _).add K.isCompact
    obtain ⟨Bself, hBself, hbself⟩ :=
      model_self_bound_on_compact hα₀ hmod hf htrunc hCρ hρ_ub hK₁
    have hG_bound : ∀ n : ℕ, ∀ x ∈ K₁,
        |P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
          scaledTestFunction s x (dyadScale_pos n) ρ)| ≤
          (Bself * ((2 : ℝ) ^ (-α₀) + 1)) * dyadScale n ^ α₀ := fun n x hx ↦ by
      rw [map_add]
      have h1 := hbself x hx (n + 1)
      have h2 := hbself x hx n
      have hpow : dyadScale (n + 1) ^ α₀ = (2 : ℝ) ^ (-α₀) * dyadScale n ^ α₀ := by
        rw [dyadScale_succ, Real.mul_rpow (by norm_num) (dyadScale_pos n).le,
          Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
      rw [hpow] at h1
      calc |P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ) +
              P x (f x) (scaledTestFunction s x (dyadScale_pos n) ρ)|
          ≤ |P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ)| +
              |P x (f x) (scaledTestFunction s x (dyadScale_pos n) ρ)| := abs_add_le _ _
        _ ≤ Bself * ((2 : ℝ) ^ (-α₀) * dyadScale n ^ α₀) + Bself * dyadScale n ^ α₀ :=
            add_le_add h1 h2
        _ = Bself * ((2 : ℝ) ^ (-α₀) + 1) * dyadScale n ^ α₀ := by ring
    obtain ⟨C₁, hC₁, hstep_bd⟩ := step_term_geometric_bound hs hM1 hρ_supp hρ_int hρ_mom
      K.isCompact (mul_nonneg hBself (by positivity)) hG_bound
    let Mρ : ℝ := ∫ z : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) z|
    have hMρ : 0 ≤ Mρ := integral_nonneg fun _ ↦ abs_nonneg _
    let C₀ : ℝ := (volume K₁).toReal * (Mρ * Bself)
    refine ⟨C₀, C₁, by positivity, hC₁, fun ψ hψK B₀ hB₀ hψ0 ↦ ?_,
      fun ψ hψK BM hBM hψM n ↦ hstep_bd ψ hψK BM hBM hψM n⟩
    let c0 := convTest (scaledTestFunction s 0 (dyadScale_pos 0) ρ) ψ
    have hsupp0 : tsupport (c0 : (Fin d → ℝ) → ℝ) ⊆ K₁ :=
      tsupport_convTest_scaled_subset hρ_supp 0 ψ hψK
    have hcompl0 : ∀ x, x ∉ K₁ →
        (c0 : (Fin d → ℝ) → ℝ) x * P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ) = 0 :=
      fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp0 hmem), zero_mul]
    rw [reconInitTerm, ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl0]
    have hpt0 : ∀ x ∈ K₁, ‖(c0 : (Fin d → ℝ) → ℝ) x *
        P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ)‖ ≤ Mρ * Bself * B₀ := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hc0_le : |(c0 : (Fin d → ℝ) → ℝ) x| ≤ Mρ * B₀ := by
        rw [convTest_apply]
        let ρ₀ := scaledTestFunction s 0 (dyadScale_pos 0) ρ
        have hi : Integrable (fun y : Fin d → ℝ ↦ |(ρ₀ : (Fin d → ℝ) → ℝ) y| * B₀) volume :=
          (ρ₀.continuous.abs.integrable_of_hasCompactSupport
            ρ₀.hasCompactSupport.abs).mul_const B₀
        have hi' : Integrable (fun y : Fin d → ℝ ↦
            |(ρ₀ : (Fin d → ℝ) → ℝ) y * ψ (x - y)|) volume :=
          ((ρ₀.continuous.mul (ψ.continuous.comp
            (continuous_const.sub continuous_id))).abs).integrable_of_hasCompactSupport
            ρ₀.hasCompactSupport.mul_right.abs
        calc |∫ y : Fin d → ℝ, (ρ₀ : (Fin d → ℝ) → ℝ) y * ψ (x - y)|
            ≤ ∫ y : Fin d → ℝ, |(ρ₀ : (Fin d → ℝ) → ℝ) y * ψ (x - y)| :=
              MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ y : Fin d → ℝ, |(ρ₀ : (Fin d → ℝ) → ℝ) y| * B₀ :=
              integral_mono hi' hi fun y ↦ by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hψ0 _) (abs_nonneg _)
          _ = Mρ * B₀ := by rw [integral_mul_const, integral_abs_scaledTestFunction]
      have hp0_le : |P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ)| ≤ Bself := by
        simpa [dyadScale_zero] using hbself x hx 0
      calc |(c0 : (Fin d → ℝ) → ℝ) x| * |P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ)|
          ≤ (Mρ * B₀) * Bself := mul_le_mul hc0_le hp0_le (abs_nonneg _) (by positivity)
        _ = Mρ * Bself * B₀ := by ring
    have hbd0 := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (hs := hK₁.measure_lt_top (μ := volume)) hpt0
    rw [Real.norm_eq_abs, Measure.real] at hbd0
    calc |∫ x in K₁, (c0 : (Fin d → ℝ) → ℝ) x *
            P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ)|
        ≤ Mρ * Bself * B₀ * (volume K₁).toReal := hbd0
      _ = C₀ * B₀ := by ring
  have hsumm : ∀ ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ), Summable (reconStepTerm s P f ρ ψ) := by
    intro ψ
    let K : Compacts (Fin d → ℝ) := ⟨tsupport (ψ : (Fin d → ℝ) → ℝ), ψ.hasCompactSupport.isCompact⟩
    obtain ⟨_, C₁, _, hC₁, _, hstep_bd⟩ := hcompact_bounds K
    obtain ⟨BM, hBM⟩ := ((ψ.contDiff.continuous_iteratedFDeriv (m := M)
      (by simp)).norm).bounded_above_of_compact_support (ψ.hasCompactSupport.iteratedFDeriv M).norm
    let BM' : ℝ := max BM 0
    have hψM : ∀ w, ‖iteratedFDeriv ℝ M (ψ : (Fin d → ℝ) → ℝ) w‖ ≤ BM' := fun w ↦ by
      have hw := hBM w
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hw
      exact hw.trans (le_max_left _ _)
    refine Summable.of_norm_bounded (g := fun n ↦ C₁ * BM' * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n)
      ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _) fun n ↦ ?_
    simpa [Real.norm_eq_abs] using hstep_bd ψ subset_rfl BM' (le_max_right _ _) hψM n
  let Rfun : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) → ℝ := fun ψ ↦
    reconInitTerm s P f ρ ψ + ∑' n : ℕ, reconStepTerm s P f ρ ψ n
  have hadd : ∀ ψ₁ ψ₂, Rfun (ψ₁ + ψ₂) = Rfun ψ₁ + Rfun ψ₂ := by
    intro ψ₁ ψ₂
    have hinit_add : reconInitTerm s P f ρ (ψ₁ + ψ₂) =
        reconInitTerm s P f ρ ψ₁ + reconInitTerm s P f ρ ψ₂ := by
      simp only [reconInitTerm, convTest_add_right]
      have hi1 : Integrable (fun x : Fin d → ℝ ↦
          (convTest (scaledTestFunction s 0 (dyadScale_pos 0) ρ) ψ₁ : (Fin d → ℝ) → ℝ) x *
            P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ)) volume :=
        ((convTest _ ψ₁).continuous.mul (hcont_self 0)).integrable_of_hasCompactSupport
          (convTest _ ψ₁).hasCompactSupport.mul_right
      have hi2 : Integrable (fun x : Fin d → ℝ ↦
          (convTest (scaledTestFunction s 0 (dyadScale_pos 0) ρ) ψ₂ : (Fin d → ℝ) → ℝ) x *
            P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ)) volume :=
        ((convTest _ ψ₂).continuous.mul (hcont_self 0)).integrable_of_hasCompactSupport
          (convTest _ ψ₂).hasCompactSupport.mul_right
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change ((_ : ℝ) + _) * _ = _ * _ + _ * _; ring
    have hstep_add : ∀ n : ℕ, reconStepTerm s P f ρ (ψ₁ + ψ₂) n =
        reconStepTerm s P f ρ ψ₁ n + reconStepTerm s P f ρ ψ₂ n := fun n ↦ by
      simp only [reconStepTerm, convTest_add_right]
      have hi1 : Integrable (fun x : Fin d → ℝ ↦
          (convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
            scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ₁ : (Fin d → ℝ) → ℝ) x *
            P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
              scaledTestFunction s x (dyadScale_pos n) ρ)) volume :=
        ((convTest _ ψ₁).continuous.mul (hG_cont n)).integrable_of_hasCompactSupport
          (convTest _ ψ₁).hasCompactSupport.mul_right
      have hi2 : Integrable (fun x : Fin d → ℝ ↦
          (convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
            scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ₂ : (Fin d → ℝ) → ℝ) x *
            P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
              scaledTestFunction s x (dyadScale_pos n) ρ)) volume :=
        ((convTest _ ψ₂).continuous.mul (hG_cont n)).integrable_of_hasCompactSupport
          (convTest _ ψ₂).hasCompactSupport.mul_right
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change ((_ : ℝ) + _) * _ = _ * _ + _ * _; ring
    simp only [Rfun, hinit_add]
    have hts : ∑' n : ℕ, reconStepTerm s P f ρ (ψ₁ + ψ₂) n =
        (∑' n : ℕ, reconStepTerm s P f ρ ψ₁ n) + ∑' n : ℕ, reconStepTerm s P f ρ ψ₂ n := by
      simp_rw [hstep_add]; exact (hsumm ψ₁).tsum_add (hsumm ψ₂)
    rw [hts]; ring
  have hsmul : ∀ (c : ℝ) ψ, Rfun (c • ψ) = c • Rfun ψ := by
    intro c ψ
    have hinit_smul : reconInitTerm s P f ρ (c • ψ) = c * reconInitTerm s P f ρ ψ := by
      simp only [reconInitTerm, convTest_smul_right, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change (c * _) * _ = c * (_ * _); ring
    have hstep_smul : ∀ n : ℕ, reconStepTerm s P f ρ (c • ψ) n = c * reconStepTerm s P f ρ ψ n :=
      fun n ↦ by
        simp only [reconStepTerm, convTest_smul_right, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        change (c * _) * _ = c * (_ * _); ring
    simp only [Rfun, hinit_smul, smul_eq_mul]
    simp_rw [hstep_smul, tsum_mul_left]; ring
  have hcont : ∀ (K : Compacts (Fin d → ℝ)) (hKΩ : (K : Set (Fin d → ℝ)) ⊆ (⊤ : Opens (Fin d → ℝ))),
      Continuous (Rfun ∘ TestFunction.ofSupportedIn hKΩ) := by
    intro K hKΩ
    obtain ⟨C₀, C₁, hC₀, hC₁, hinit_bd, hstep_bd⟩ := hcompact_bounds K
    let Ctot : ℝ := C₀ + C₁ * (1 - (2 : ℝ) ^ (-((M : ℝ) + α₀)))⁻¹
    have hCtot : 0 ≤ Ctot := by
      have hpos : 0 < 1 - (2 : ℝ) ^ (-((M : ℝ) + α₀)) := sub_pos.mpr hq_lt1
      positivity
    let Aclm := ContDiffMapSupportedIn.mkCLMtoNormedSpace (𝕜 := ℝ) (E := Fin d → ℝ) (F := ℝ)
      (n := (⊤ : ℕ∞)) (K := K) (G := ℝ)
      (fun g ↦ Rfun (TestFunction.ofSupportedIn hKΩ g))
      (fun g₁ g₂ ↦ hadd (TestFunction.ofSupportedIn hKΩ g₁) (TestFunction.ofSupportedIn hKΩ g₂))
      (fun c g ↦ hsmul c (TestFunction.ofSupportedIn hKΩ g))
      ⟨{0, M}, Ctot, hCtot, fun g ↦ by
        let ψ := TestFunction.ofSupportedIn hKΩ g
        have hψK : tsupport (ψ : (Fin d → ℝ) → ℝ) ⊆ K := g.tsupport_subset
        let p0 := ContDiffMapSupportedIn.seminorm ℝ (Fin d → ℝ) ℝ (⊤ : ℕ∞) K 0 g
        let pM := ContDiffMapSupportedIn.seminorm ℝ (Fin d → ℝ) ℝ (⊤ : ℕ∞) K M g
        let psup := (({0, M} : Finset ℕ).sup
          fun i ↦ ContDiffMapSupportedIn.seminorm ℝ (Fin d → ℝ) ℝ (⊤ : ℕ∞) K i) g
        have hp0_le : p0 ≤ psup :=
          Seminorm.le_def.mp (Finset.le_sup (f := fun i ↦
            ContDiffMapSupportedIn.seminorm ℝ (Fin d → ℝ) ℝ (⊤ : ℕ∞) K i) (by simp)) g
        have hpM_le : pM ≤ psup :=
          Seminorm.le_def.mp (Finset.le_sup (f := fun i ↦
            ContDiffMapSupportedIn.seminorm ℝ (Fin d → ℝ) ℝ (⊤ : ℕ∞) K i) (by simp)) g
        have hψ0 : ∀ w, |(ψ : (Fin d → ℝ) → ℝ) w| ≤ p0 := fun w ↦ by
          simpa [ψ, p0, Real.norm_eq_abs] using
            ContDiffMapSupportedIn.norm_apply_le_seminorm (𝕜 := ℝ) (f := g) (x := w)
        have hψM : ∀ w, ‖iteratedFDeriv ℝ M (ψ : (Fin d → ℝ) → ℝ) w‖ ≤ pM := fun w ↦ by
          simpa [ψ, pM] using
            ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top (𝕜 := ℝ) (i := M)
              (f := g) (x := w)
        have h0_bd : |reconInitTerm s P f ρ ψ| ≤ C₀ * psup :=
          (hinit_bd ψ hψK p0 (apply_nonneg _ _) hψ0).trans (mul_le_mul_of_nonneg_left hp0_le hC₀)
        have hstep_sum : |∑' n : ℕ, reconStepTerm s P f ρ ψ n| ≤
            (C₁ * (1 - (2 : ℝ) ^ (-((M : ℝ) + α₀)))⁻¹) * psup := by
          have habs_sum : Summable (fun n : ℕ ↦ |reconStepTerm s P f ρ ψ n|) :=
            Summable.of_nonneg_of_le (g := fun n ↦ |reconStepTerm s P f ρ ψ n|)
              (f := fun n ↦ C₁ * pM * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n)
              (fun _ ↦ abs_nonneg _)
              (fun n ↦ hstep_bd ψ hψK pM (apply_nonneg _ _) hψM n)
              ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _)
          have hnorm_sum : Summable (fun n : ℕ ↦ ‖reconStepTerm s P f ρ ψ n‖) := by
            simpa [Real.norm_eq_abs] using habs_sum
          calc |∑' n : ℕ, reconStepTerm s P f ρ ψ n|
              ≤ ∑' n : ℕ, |reconStepTerm s P f ρ ψ n| := by
                simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
            _ ≤ ∑' n : ℕ, C₁ * pM * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n :=
                habs_sum.tsum_le_tsum
                  (fun n ↦ hstep_bd ψ hψK pM (apply_nonneg _ _) hψM n)
                  ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _)
            _ = C₁ * pM * (1 - (2 : ℝ) ^ (-((M : ℝ) + α₀)))⁻¹ := by
                rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
            _ ≤ C₁ * psup * (1 - (2 : ℝ) ^ (-((M : ℝ) + α₀)))⁻¹ := by
                have hinv : 0 ≤ (1 - (2 : ℝ) ^ (-((M : ℝ) + α₀)))⁻¹ :=
                  inv_nonneg.mpr (sub_pos.mpr hq_lt1).le
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpM_le hC₁) hinv
            _ = (C₁ * (1 - (2 : ℝ) ^ (-((M : ℝ) + α₀)))⁻¹) * psup := by ring
        rw [Real.norm_eq_abs]
        calc |Rfun ψ| ≤ |reconInitTerm s P f ρ ψ| + |∑' n : ℕ, reconStepTerm s P f ρ ψ n| :=
              abs_add_le _ _
          _ ≤ C₀ * psup + (C₁ * (1 - (2 : ℝ) ^ (-((M : ℝ) + α₀)))⁻¹) * psup :=
              add_le_add h0_bd hstep_sum
          _ = Ctot * psup := by ring⟩
    exact Aclm.continuous
  exact ⟨TestFunction.mkCLM ℝ Rfun hadd hsmul hcont, hsumm, fun _ ↦ rfl⟩

end ModelBoundsAndDistribution

/-! ### Section 5: Head/tail reconstruction bounds and final proof -/

section ReconstructionBoundProof

private lemma support_convTest_scaled_box {d r : ℕ} {s : Fin d → ℕ} (hs : IsScaling s)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    {z x : Fin d → ℝ} {lam : ℝ} {hlam : 0 < lam} {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ : IsUnitBallTestFunction r φ) (m : ℕ)
    (hne : convTest (scaledTestFunction s 0 (dyadScale_pos m) ρ)
      (scaledTestFunction s z hlam φ) x ≠ 0) :
    (∀ i : Fin d, |x i - z i| ≤ lam ^ s i + dyadScale m ^ s i) ∧
    scaledDist s x z ≤ (d : ℝ) * (lam + dyadScale m) := by
  rw [convTest_apply] at hne
  obtain ⟨y, hy⟩ : ∃ y : Fin d → ℝ,
      scaledTestFunction s 0 (dyadScale_pos m) ρ y *
        scaledTestFunction s z hlam φ (x - y) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (integral_eq_zero_of_ae (ae_of_all _ hall))
  have hy1 : scaledTestFunction s 0 (dyadScale_pos m) ρ y ≠ 0 := left_ne_zero_of_mul hy
  have hy2 : scaledTestFunction s z hlam φ (x - y) ≠ 0 := right_ne_zero_of_mul hy
  have hcoord : ∀ i : Fin d, |x i - z i| ≤ lam ^ s i + dyadScale m ^ s i := fun i ↦ by
    have h1 := abs_coord_le_of_scaled_ne_zero hρ_supp hy1 i
    have h2 := abs_sub_le_of_scaledTestFunction_ne_zero hφ hy2 i
    have htri : |x i - z i| ≤ |(x i - y i) - z i| + |y i| := by
      have hrew : (x i - y i) - z i + y i = x i - z i := by ring
      rw [← hrew]; exact abs_add_le _ _
    exact htri.trans (add_le_add h2 h1)
  have hsd_y : scaledDist s x (x - y) ≤ (d : ℝ) * dyadScale m := by
    rw [scaledDist_def]
    calc ∑ i : Fin d, |x i - (x i - y i)| ^ ((s i : ℝ)⁻¹)
        ≤ ∑ _i : Fin d, dyadScale m := Finset.sum_le_sum fun i _ ↦ by
          have h1 := abs_coord_le_of_scaled_ne_zero hρ_supp hy1 i
          have hp : (0 : ℝ) < (s i : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (hs i))
          rw [sub_sub_cancel]
          calc |y i| ^ ((s i : ℝ)⁻¹)
              ≤ (dyadScale m ^ s i) ^ ((s i : ℝ)⁻¹) :=
                Real.rpow_le_rpow (abs_nonneg _) h1 hp.le
            _ = dyadScale m := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (dyadScale_pos m).le,
                  mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hs i).ne'), Real.rpow_one]
      _ = (d : ℝ) * dyadScale m := by simp
  have hsd_xy := scaledDist_le_of_scaledTestFunction_ne_zero hs hφ hy2
  refine ⟨hcoord, (scaledDist_triangle hs x (x - y) z).trans ?_⟩
  linarith

private lemma support_convTest_diff_scaled_box {d r : ℕ} {s : Fin d → ℕ} (hs : IsScaling s)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    {z x : Fin d → ℝ} {lam : ℝ} {hlam : 0 < lam} {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hφ : IsUnitBallTestFunction r φ) (n : ℕ)
    (hne : convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
        scaledTestFunction s 0 (dyadScale_pos n) ρ)
      (scaledTestFunction s z hlam φ) x ≠ 0) :
    (∀ i : Fin d, |x i - z i| ≤ lam ^ s i + dyadScale n ^ s i) ∧
    scaledDist s x z ≤ (d : ℝ) * (lam + dyadScale n) := by
  rw [convTest_sub_left] at hne
  by_cases h1 : convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ)
      (scaledTestFunction s z hlam φ) x ≠ 0
  · obtain ⟨hc, hd⟩ := support_convTest_scaled_box hs hρ_supp hφ (n + 1) h1
    have hdn : dyadScale (n + 1) ≤ dyadScale n := dyadScale_antitone (Nat.le_succ n)
    refine ⟨fun i ↦ (hc i).trans (add_le_add le_rfl
      (pow_le_pow_left₀ (dyadScale_pos (n + 1)).le hdn _)), hd.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hdn) (Nat.cast_nonneg d)
  · push Not at h1
    have h2 : convTest (scaledTestFunction s 0 (dyadScale_pos n) ρ)
        (scaledTestFunction s z hlam φ) x ≠ 0 := by
      intro hz; apply hne
      change convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ)
          (scaledTestFunction s z hlam φ) x -
        convTest (scaledTestFunction s 0 (dyadScale_pos n) ρ)
          (scaledTestFunction s z hlam φ) x = 0
      rw [h1, hz, sub_zero]
    exact support_convTest_scaled_box hs hρ_supp hφ n h2

private lemma sum_geom_le_of_one_lt {q : ℝ} (hq : 1 < q) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), q ^ n ≤ (q / (q - 1)) * q ^ N := by
  have hne : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hsum : ∑ n ∈ Finset.range (N + 1), q ^ n = (q ^ (N + 1) - 1) / (q - 1) := by
    have h := geom_sum_eq hq.ne' (N + 1)
    exact h
  rw [hsum, pow_succ', div_le_iff₀ (sub_pos.mpr hq)]
  have h1 : q * q ^ N - 1 ≤ q * q ^ N := by linarith
  calc q * q ^ N - 1 ≤ q * q ^ N := h1
    _ = q / (q - 1) * q ^ N * (q - 1) := by field_simp [hne]

private noncomputable def mollifierL1 {d : ℕ} (ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : ℝ :=
  ∫ u : Fin d → ℝ, |(ρ : (Fin d → ℝ) → ℝ) u|

private lemma mollifierL1_nonneg {d : ℕ} (ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    0 ≤ mollifierL1 ρ :=
  integral_nonneg fun _ ↦ abs_nonneg _

private noncomputable def negDegScaleSum (d : ℕ) {I : Type*} [Fintype I]
    (deg : I → ℝ) (γ : ℝ) : ℝ :=
  ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ), (2 * (d : ℝ)) ^ (γ - deg b)

private lemma negDegScaleSum_nonneg (d : ℕ) {I : Type*} [Fintype I]
    (deg : I → ℝ) (γ : ℝ) :
    0 ≤ negDegScaleSum d deg γ :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _

section ReconstructionModelHelpers

variable {d : ℕ} {I : Type*} {T : I → Type*}
  [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
  {s : Fin d → ℕ} {deg : I → ℝ} {γ : ℝ}
  {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
  {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
  {f : (Fin d → ℝ) → ∀ a, T a}

private lemma telescoping_fixed_model_eq [Finite I] {M r : ℕ} {α₀ : ℝ}
    (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hM1 : 1 ≤ M) (hMα : 0 < (M : ℝ) + α₀)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    (hρ_int : ∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1)
    (hρ_mom : ∀ k : Fin d → ℕ, k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
      ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0)
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ))
    (z : Fin d → ℝ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    Summable (fixedStepTerm s P f z ρ ψ) ∧
      P z (f z) ψ = fixedInitTerm s P f z ρ ψ + ∑' n : ℕ, fixedStepTerm s P f z ρ ψ n := by
  have hJn_summ : Summable (fixedStepTerm s P f z ρ ψ) := by
    let Kψ : Set (Fin d → ℝ) := tsupport (ψ : (Fin d → ℝ) → ℝ)
    have hKψ : IsCompact Kψ := ψ.hasCompactSupport.isCompact
    let Kψ₁ : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) 1 + Kψ
    have hKψ₁ : IsCompact Kψ₁ := (isCompact_closedBall _ _).add hKψ
    obtain ⟨Bz, hBz, hbz⟩ := model_fixed_bound_on_compact hα₀ hmod hf htrunc hCρ hρ_ub
      (hKψ₁.union isCompact_singleton) (Or.inr rfl)
    have hGz_bd : ∀ n : ℕ, ∀ x ∈ Kψ₁,
        |P z (f z) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
          scaledTestFunction s x (dyadScale_pos n) ρ)| ≤
          (Bz * ((2 : ℝ) ^ (-α₀) + 1)) * dyadScale n ^ α₀ := fun n x hx ↦ by
      rw [map_add]
      have h1 := hbz x (Or.inl hx) (n + 1)
      have h2 := hbz x (Or.inl hx) n
      have hpow : dyadScale (n + 1) ^ α₀ = (2 : ℝ) ^ (-α₀) * dyadScale n ^ α₀ := by
        rw [dyadScale_succ, Real.mul_rpow (by norm_num) (dyadScale_pos n).le,
          Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
      rw [hpow] at h1
      calc |P z (f z) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ) +
              P z (f z) (scaledTestFunction s x (dyadScale_pos n) ρ)|
          ≤ |P z (f z) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ)| +
              |P z (f z) (scaledTestFunction s x (dyadScale_pos n) ρ)| := abs_add_le _ _
        _ ≤ Bz * ((2 : ℝ) ^ (-α₀) * dyadScale n ^ α₀) + Bz * dyadScale n ^ α₀ :=
            add_le_add h1 h2
        _ = Bz * ((2 : ℝ) ^ (-α₀) + 1) * dyadScale n ^ α₀ := by ring
    obtain ⟨Cz, hCz, hJn_bd⟩ := step_term_geometric_bound hs hM1 hρ_supp hρ_int hρ_mom
      hKψ (mul_nonneg hBz (by positivity)) hGz_bd
    obtain ⟨BM, hBM⟩ := ((ψ.contDiff.continuous_iteratedFDeriv (m := M)
      (by simp)).norm).bounded_above_of_compact_support (ψ.hasCompactSupport.iteratedFDeriv M).norm
    let BM' : ℝ := max BM 0
    have hψM : ∀ w, ‖iteratedFDeriv ℝ M (ψ : (Fin d → ℝ) → ℝ) w‖ ≤ BM' := fun w ↦ by
      have hw := hBM w
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hw
      exact hw.trans (le_max_left _ _)
    have hqM_lt1 : (2 : ℝ) ^ (-((M : ℝ) + α₀)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    refine Summable.of_norm_bounded (g := fun n ↦ Cz * BM' * ((2 : ℝ) ^ (-((M : ℝ) + α₀))) ^ n)
      ((summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hqM_lt1).mul_left _)
      fun n ↦ ?_
    simpa [Real.norm_eq_abs, fixedStepTerm] using hJn_bd ψ subset_rfl BM' (le_max_right _ _) hψM n
  refine ⟨hJn_summ, ?_⟩
  have hlim_tf : Tendsto (fun N : ℕ ↦
      convTest (scaledTestFunction s 0 (dyadScale_pos N) (convTest ρ ρ)) ψ) atTop (𝓝 ψ) :=
    tendsto_convTest_scaled hs (convTest ρ ρ) (by rw [integral_convTest_self, hρ_int]; norm_num) ψ
  have hlim_dist : Tendsto (fun N : ℕ ↦
      P z (f z) (convTest (scaledTestFunction s 0 (dyadScale_pos N) (convTest ρ ρ)) ψ))
      atTop (𝓝 (P z (f z) ψ)) :=
    (P z (f z)).continuous.continuousAt.tendsto.comp hlim_tf
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, fixedStepTerm s P f z ρ ψ n)
      atTop (𝓝 (P z (f z) ψ - fixedInitTerm s P f z ρ ψ)) := by
    have hsub := hlim_dist.sub tendsto_const_nhds (b := fixedInitTerm s P f z ρ ψ)
    refine hsub.congr fun N ↦ ?_
    have ht := telescoping_dist_partial_sum s (P z (f z)) ρ ψ N
    change fixedInitTerm s P f z ρ ψ + ∑ n ∈ Finset.range N, fixedStepTerm s P f z ρ ψ n = _ at ht
    linarith
  have hhas : HasSum (fixedStepTerm s P f z ρ ψ) (P z (f z) ψ - fixedInitTerm s P f z ρ ψ) :=
    (hasSum_iff_tendsto_nat_of_summable_norm hJn_summ.norm).mpr hlim_sum
  linarith [hhas.tsum_eq]

private lemma recon_sub_fixed_init_eq [Finite I] {r : ℕ}
    (hs : IsScaling s) (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ))
    (z : Fin d → ℝ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    reconInitTerm s P f ρ ψ - fixedInitTerm s P f z ρ ψ = ∫ x : Fin d → ℝ,
      (convTest (scaledTestFunction s 0 (dyadScale_pos 0) ρ) ψ : (Fin d → ℝ) → ℝ) x *
        P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos 0) ρ) := by
  let c0 := convTest (scaledTestFunction s 0 (dyadScale_pos 0) ρ) ψ
  have hcont0 := continuous_model_self_scaled hs hmod hf htrunc hCρ hρ_ub 0
  have hi1 : Integrable (fun x : Fin d → ℝ ↦
      (c0 : (Fin d → ℝ) → ℝ) x * P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ)) volume :=
    (c0.continuous.mul hcont0).integrable_of_hasCompactSupport c0.hasCompactSupport.mul_right
  have hi2 : Integrable (fun x : Fin d → ℝ ↦
      (c0 : (Fin d → ℝ) → ℝ) x * P z (f z) (scaledTestFunction s x (dyadScale_pos 0) ρ)) volume :=
    (c0.continuous.mul
      (continuous_dist_scaled s (dyadScale_pos 0) (P z (f z)) ρ)).integrable_of_hasCompactSupport
      c0.hasCompactSupport.mul_right
  dsimp only [reconInitTerm, fixedInitTerm]
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hrec := (isDistributionalModel_iff.mp hmod).2.2.2.1 x z (f z)
  rw [map_sub, sub_apply, hrec, mul_sub]

private lemma recon_sub_fixed_step_eq [Finite I] {r : ℕ}
    (hs : IsScaling s) (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ))
    (z : Fin d → ℝ) (ψ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) (n : ℕ) :
    reconStepTerm s P f ρ ψ n - fixedStepTerm s P f z ρ ψ n = ∫ x : Fin d → ℝ,
      (convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
          scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ : (Fin d → ℝ) → ℝ) x *
        P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
          scaledTestFunction s x (dyadScale_pos n) ρ) := by
  let cn := convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
    scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ
  have hcont_self : ∀ m : ℕ,
      Continuous (fun x : Fin d → ℝ ↦ P x (f x) (scaledTestFunction s x (dyadScale_pos m) ρ)) :=
    fun m ↦ continuous_model_self_scaled hs hmod hf htrunc hCρ hρ_ub m
  have hcont1 : Continuous (fun x : Fin d → ℝ ↦
      P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
        scaledTestFunction s x (dyadScale_pos n) ρ)) := by
    have heq : (fun x : Fin d → ℝ ↦
        P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
          scaledTestFunction s x (dyadScale_pos n) ρ)) =
        fun x : Fin d → ℝ ↦
          P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ) +
          P x (f x) (scaledTestFunction s x (dyadScale_pos n) ρ) := by
      ext x; exact map_add _ _ _
    rw [heq]; exact (hcont_self (n + 1)).add (hcont_self n)
  have hcont2 : Continuous (fun x : Fin d → ℝ ↦
      P z (f z) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
        scaledTestFunction s x (dyadScale_pos n) ρ)) := by
    have heq : (fun x : Fin d → ℝ ↦
        P z (f z) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
          scaledTestFunction s x (dyadScale_pos n) ρ)) =
        fun x : Fin d → ℝ ↦
          P z (f z) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ) +
          P z (f z) (scaledTestFunction s x (dyadScale_pos n) ρ) := by
      ext x; exact map_add _ _ _
    rw [heq]
    exact (continuous_dist_scaled s (dyadScale_pos (n + 1)) (P z (f z)) ρ).add
      (continuous_dist_scaled s (dyadScale_pos n) (P z (f z)) ρ)
  have hi1 : Integrable (fun x : Fin d → ℝ ↦ (cn : (Fin d → ℝ) → ℝ) x *
      P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
        scaledTestFunction s x (dyadScale_pos n) ρ)) volume :=
    (cn.continuous.mul hcont1).integrable_of_hasCompactSupport cn.hasCompactSupport.mul_right
  have hi2 : Integrable (fun x : Fin d → ℝ ↦ (cn : (Fin d → ℝ) → ℝ) x *
      P z (f z) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
        scaledTestFunction s x (dyadScale_pos n) ρ)) volume :=
    (cn.continuous.mul hcont2).integrable_of_hasCompactSupport cn.hasCompactSupport.mul_right
  dsimp only [reconStepTerm, fixedStepTerm]
  rw [← integral_sub hi1 hi2]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hrec := (isDistributionalModel_iff.mp hmod).2.2.2.1 x z (f z)
  rw [map_sub, sub_apply, hrec, mul_sub]

private lemma model_diff_pair_bound [Fintype I] {α₀ : ℝ}
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    {K' : Set (Fin d → ℝ)} {A : ℝ} (hA : 0 ≤ A) (hα₀ : ∀ a : I, α₀ ≤ deg a)
    (hbA : ∀ x ∈ K', ∀ z ∈ K', ∀ m : ℕ,
      |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos m) ρ)| ≤
        A * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          scaledDist s x z ^ (γ - deg b) * dyadScale m ^ deg b)
    {x z : Fin d → ℝ} (hx : x ∈ K') (hz : z ∈ K') (n : ℕ) :
    |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
      scaledTestFunction s x (dyadScale_pos n) ρ)| ≤
      A * ((2 : ℝ) ^ (-α₀) + 1) * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
        scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b := by
  rw [map_add]
  have h1 := hbA x hx z hz (n + 1)
  have h2 := hbA x hx z hz n
  have h1' : A * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
        scaledDist s x z ^ (γ - deg b) * dyadScale (n + 1) ^ deg b ≤
      A * (2 : ℝ) ^ (-α₀) * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
        scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b := by
    rw [mul_assoc A]
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    have hpow : dyadScale (n + 1) ^ deg b = (2 : ℝ) ^ (-deg b) * dyadScale n ^ deg b := by
      rw [dyadScale_succ, Real.mul_rpow (by norm_num) (dyadScale_pos n).le,
        Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
    have h2le : (2 : ℝ) ^ (-deg b) ≤ (2 : ℝ) ^ (-α₀) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hα₀ b))
    rw [hpow]
    calc scaledDist s x z ^ (γ - deg b) * ((2 : ℝ) ^ (-deg b) * dyadScale n ^ deg b)
        ≤ scaledDist s x z ^ (γ - deg b) * ((2 : ℝ) ^ (-α₀) * dyadScale n ^ deg b) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (dyadScale_pos n).le _))
            (Real.rpow_nonneg (scaledDist_nonneg s x z) _)
      _ = (2 : ℝ) ^ (-α₀) * (scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b) := by ring
  calc |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ) +
          P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos n) ρ)|
      ≤ |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ)| +
          |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos n) ρ)| := abs_add_le _ _
    _ ≤ A * (2 : ℝ) ^ (-α₀) * (∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
            scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b) +
          A * (∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
            scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b) :=
        add_le_add (h1.trans h1') h2
    _ = A * ((2 : ℝ) ^ (-α₀) + 1) * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b := by ring

private lemma recon_diff_init_bound [Fintype I] {r : ℕ}
    (hs : IsScaling s) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ))
    {K' : Set (Fin d → ℝ)} {A : ℝ} (hA : 0 ≤ A)
    (hbA : ∀ x ∈ K', ∀ z ∈ K', ∀ m : ℕ,
      |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos m) ρ)| ≤
        A * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          scaledDist s x z ^ (γ - deg b) * dyadScale m ^ deg b)
    {z : Fin d → ℝ} (hzK' : z ∈ K')
    (hx_mem_K' : ∀ x : Fin d → ℝ, (∀ i : Fin d, |x i - z i| ≤ 2) → x ∈ K')
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hφ : IsUnitBallTestFunction r φ) :
    |reconInitTerm s P f ρ (scaledTestFunction s z hlam φ) -
      fixedInitTerm s P f z ρ (scaledTestFunction s z hlam φ)| ≤
      (A * negDegScaleSum d deg γ * mollifierL1 ρ *
        (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal) * lam ^ γ := by
  let ψ := scaledTestFunction s z hlam φ
  have hMρ : 0 ≤ mollifierL1 ρ := mollifierL1_nonneg ρ
  let Vunit : ℝ := (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal
  have hS2d : 0 ≤ negDegScaleSum d deg γ := negDegScaleSum_nonneg d deg γ
  let c0 := convTest (scaledTestFunction s 0 (dyadScale_pos 0) ρ) ψ
  have hpt0 : ∀ x : Fin d → ℝ,
      |(c0 : (Fin d → ℝ) → ℝ) x *
        P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos 0) ρ)| ≤
        |(c0 : (Fin d → ℝ) → ℝ) x| * (A * negDegScaleSum d deg γ) := fun x ↦ by
    by_cases hc0 : (c0 : (Fin d → ℝ) → ℝ) x = 0
    · simp [hc0]
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      obtain ⟨hcoord, hsd⟩ := support_convTest_scaled_box hs hρ_supp hφ 0 hc0
      have hxK' : x ∈ K' := hx_mem_K' x fun i ↦ by
        have h1 : lam ^ s i ≤ 1 := pow_le_one₀ hlam.le hlam1
        have h2 : dyadScale 0 ^ s i ≤ 1 := by simp [dyadScale_zero]
        linarith [hcoord i]
      have hsd2 : scaledDist s x z ≤ 2 * (d : ℝ) := by
        rw [dyadScale_zero] at hsd; nlinarith [Nat.cast_nonneg (α := ℝ) d]
      refine (hbA x hxK' z hzK' 0).trans (mul_le_mul_of_nonneg_left ?_ hA)
      dsimp only [negDegScaleSum]
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hlt : deg b < γ := (mem_filter.mp hb).2
      rw [dyadScale_zero, Real.one_rpow, mul_one]
      exact Real.rpow_le_rpow (scaledDist_nonneg s x z) hsd2 (sub_nonneg.mpr hlt.le)
  have hcont_d0 : Continuous (fun x : Fin d → ℝ ↦
      P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos 0) ρ)) := by
    have heq : (fun x : Fin d → ℝ ↦
        P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos 0) ρ)) =
        fun x : Fin d → ℝ ↦
          P x (f x) (scaledTestFunction s x (dyadScale_pos 0) ρ) -
          P z (f z) (scaledTestFunction s x (dyadScale_pos 0) ρ) := by
      ext x; have hrec := (isDistributionalModel_iff.mp hmod).2.2.2.1 x z (f z)
      rw [map_sub, sub_apply, hrec]
    rw [heq]
    exact (continuous_model_self_scaled hs hmod hf htrunc hCρ hρ_ub 0).sub
      (continuous_dist_scaled s (dyadScale_pos 0) (P z (f z)) ρ)
  have hI0_le : |reconInitTerm s P f ρ ψ - fixedInitTerm s P f z ρ ψ| ≤
      A * negDegScaleSum d deg γ * mollifierL1 ρ * Vunit := by
    rw [recon_sub_fixed_init_eq hs hmod hf htrunc hCρ hρ_ub z ψ]
    calc |∫ x : Fin d → ℝ, (c0 : (Fin d → ℝ) → ℝ) x *
            P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos 0) ρ)|
        ≤ ∫ x : Fin d → ℝ, |(c0 : (Fin d → ℝ) → ℝ) x *
            P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos 0) ρ)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ x : Fin d → ℝ, |(c0 : (Fin d → ℝ) → ℝ) x| * (A * negDegScaleSum d deg γ) :=
          integral_mono
            ((c0.continuous.mul hcont_d0).abs.integrable_of_hasCompactSupport
              c0.hasCompactSupport.mul_right.abs)
            ((c0.continuous.abs.integrable_of_hasCompactSupport
              c0.hasCompactSupport.abs).mul_const _) hpt0
      _ = (∫ x : Fin d → ℝ, |(c0 : (Fin d → ℝ) → ℝ) x|) * (A * negDegScaleSum d deg γ) :=
          integral_mul_const _ _
      _ ≤ (mollifierL1 ρ * Vunit) * (A * negDegScaleSum d deg γ) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA hS2d)
          calc ∫ x : Fin d → ℝ, |(c0 : (Fin d → ℝ) → ℝ) x|
              ≤ (∫ y : Fin d → ℝ, |(scaledTestFunction s 0 (dyadScale_pos 0) ρ :
                    (Fin d → ℝ) → ℝ) y|) *
                  (∫ u : Fin d → ℝ, |(ψ : (Fin d → ℝ) → ℝ) u|) := integral_abs_convTest_le _ _
            _ = mollifierL1 ρ * ∫ u : Fin d → ℝ, |(φ : (Fin d → ℝ) → ℝ) u| := by
                rw [integral_abs_scaledTestFunction, integral_abs_scaledTestFunction]; rfl
            _ ≤ mollifierL1 ρ * Vunit := mul_le_mul_of_nonneg_left
                (integral_abs_le_volume_closedBall_of_isUnitBallTestFunction hφ) hMρ
      _ = A * negDegScaleSum d deg γ * mollifierL1 ρ * Vunit := by ring
  have h1_le : (1 : ℝ) ≤ lam ^ γ := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hlam hlam1 hγ.le
  calc |reconInitTerm s P f ρ ψ - fixedInitTerm s P f z ρ ψ|
      ≤ A * negDegScaleSum d deg γ * mollifierL1 ρ * Vunit := hI0_le
    _ = (A * negDegScaleSum d deg γ * mollifierL1 ρ * Vunit) * 1 := (mul_one _).symm
    _ ≤ (A * negDegScaleSum d deg γ * mollifierL1 ρ * Vunit) * lam ^ γ :=
      mul_le_mul_of_nonneg_left h1_le (by positivity)

private lemma recon_diff_head_bound [Fintype I] {r : ℕ} {α₀ : ℝ}
    (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ))
    {K' : Set (Fin d → ℝ)} {A : ℝ} (hA : 0 ≤ A)
    (hbA : ∀ x ∈ K', ∀ z ∈ K', ∀ m : ℕ,
      |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos m) ρ)| ≤
        A * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          scaledDist s x z ^ (γ - deg b) * dyadScale m ^ deg b)
    {z : Fin d → ℝ} (hzK' : z ∈ K')
    (hx_mem_K' : ∀ x : Fin d → ℝ, (∀ i : Fin d, |x i - z i| ≤ 2) → x ∈ K')
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {n₀ : ℕ} (hlam_le : lam ≤ dyadScale n₀)
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hφ : IsUnitBallTestFunction r φ) :
    |∑ n ∈ Finset.range (n₀ + 1),
        (reconStepTerm s P f ρ (scaledTestFunction s z hlam φ) n -
          fixedStepTerm s P f z ρ (scaledTestFunction s z hlam φ) n)| ≤
      ((A * ((2 : ℝ) ^ (-α₀) + 1) * negDegScaleSum d deg γ *
          (2 * mollifierL1 ρ * (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal)) *
        ((2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) - 1))) * lam ^ γ := by
  let ψ := scaledTestFunction s z hlam φ
  have hMρ : 0 ≤ mollifierL1 ρ := mollifierL1_nonneg ρ
  let Vunit : ℝ := (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal
  have hS2d : 0 ≤ negDegScaleSum d deg γ := negDegScaleSum_nonneg d deg γ
  let C_head_step : ℝ := A * ((2 : ℝ) ^ (-α₀) + 1) * negDegScaleSum d deg γ *
    (2 * mollifierL1 ρ * Vunit)
  let q_head : ℝ := (2 : ℝ) ^ (-γ)
  have hq_head : 1 < q_head := Real.one_lt_rpow (by norm_num) (by linarith)
  have hC_head_nn : 0 ≤ C_head_step * (q_head / (q_head - 1)) := by
    have hsub : 0 < q_head - 1 := sub_pos.mpr hq_head
    positivity
  have hcont_self : ∀ m : ℕ,
      Continuous (fun x : Fin d → ℝ ↦ P x (f x) (scaledTestFunction s x (dyadScale_pos m) ρ)) :=
    fun m ↦ continuous_model_self_scaled hs hmod hf htrunc hCρ hρ_ub m
  have hstep_head : ∀ n ∈ Finset.range (n₀ + 1),
      |reconStepTerm s P f ρ ψ n - fixedStepTerm s P f z ρ ψ n| ≤
        C_head_step * q_head ^ n := fun n hn ↦ by
    have hn_le : n ≤ n₀ := Nat.lt_succ_iff.mp (mem_range.mp hn)
    have hlam_dn : lam ≤ dyadScale n := hlam_le.trans (dyadScale_antitone hn_le)
    let cn := convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
      scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ
    have hpt : ∀ x : Fin d → ℝ,
        |(cn : (Fin d → ℝ) → ℝ) x *
          P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
            scaledTestFunction s x (dyadScale_pos n) ρ)| ≤
          |(cn : (Fin d → ℝ) → ℝ) x| *
            (A * ((2 : ℝ) ^ (-α₀) + 1) * negDegScaleSum d deg γ * dyadScale n ^ γ) :=
      fun x ↦ by
        by_cases hcn : (cn : (Fin d → ℝ) → ℝ) x = 0
        · simp [hcn]
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          obtain ⟨hcoord, hsd⟩ := support_convTest_diff_scaled_box hs hρ_supp hφ n hcn
          have hxK' : x ∈ K' := hx_mem_K' x fun i ↦ by
            have h1 : lam ^ s i ≤ 1 := pow_le_one₀ hlam.le hlam1
            have h2 : dyadScale n ^ s i ≤ 1 :=
              pow_le_one₀ (dyadScale_pos n).le (dyadScale_le_one n)
            linarith [hcoord i]
          have hsd_le : scaledDist s x z ≤ 2 * (d : ℝ) * dyadScale n := by
            nlinarith [Nat.cast_nonneg (α := ℝ) d]
          refine (model_diff_pair_bound hA hα₀ hbA hxK' hzK' n).trans ?_
          dsimp only [negDegScaleSum]
          rw [mul_assoc (A * ((2 : ℝ) ^ (-α₀) + 1)), Finset.sum_mul]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb ↦ ?_) (by positivity)
          have hlt : deg b < γ := (mem_filter.mp hb).2
          have hrpow := Real.rpow_le_rpow (scaledDist_nonneg s x z) hsd_le (sub_nonneg.mpr hlt.le)
          calc scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b
              ≤ (2 * (d : ℝ) * dyadScale n) ^ (γ - deg b) * dyadScale n ^ deg b :=
                mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (dyadScale_pos n).le _)
            _ = (2 * (d : ℝ)) ^ (γ - deg b) *
                  (dyadScale n ^ (γ - deg b) * dyadScale n ^ deg b) := by
                rw [Real.mul_rpow (by positivity) (dyadScale_pos n).le]; ring
            _ = (2 * (d : ℝ)) ^ (γ - deg b) * dyadScale n ^ γ := by
                rw [← Real.rpow_add (dyadScale_pos n), sub_add_cancel]
    have hcont_dn : Continuous (fun x : Fin d → ℝ ↦
        P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
          scaledTestFunction s x (dyadScale_pos n) ρ)) := by
      have heq : (fun x : Fin d → ℝ ↦
          P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
            scaledTestFunction s x (dyadScale_pos n) ρ)) =
          fun x : Fin d → ℝ ↦
            (P x (f x) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ) +
              P x (f x) (scaledTestFunction s x (dyadScale_pos n) ρ)) -
            (P z (f z) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ) +
              P z (f z) (scaledTestFunction s x (dyadScale_pos n) ρ)) := by
        ext x
        have hrec := (isDistributionalModel_iff.mp hmod).2.2.2.1 x z (f z)
        rw [map_sub, sub_apply, hrec, map_add, map_add]
      rw [heq]
      exact ((hcont_self (n + 1)).add (hcont_self n)).sub
        ((continuous_dist_scaled s (dyadScale_pos (n + 1)) (P z (f z)) ρ).add
          (continuous_dist_scaled s (dyadScale_pos n) (P z (f z)) ρ))
    rw [recon_sub_fixed_step_eq hs hmod hf htrunc hCρ hρ_ub z ψ n]
    calc |∫ x : Fin d → ℝ, (cn : (Fin d → ℝ) → ℝ) x *
            P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
              scaledTestFunction s x (dyadScale_pos n) ρ)|
        ≤ ∫ x : Fin d → ℝ, |(cn : (Fin d → ℝ) → ℝ) x *
            P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
              scaledTestFunction s x (dyadScale_pos n) ρ)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ x : Fin d → ℝ, |(cn : (Fin d → ℝ) → ℝ) x| *
            (A * ((2 : ℝ) ^ (-α₀) + 1) * negDegScaleSum d deg γ * dyadScale n ^ γ) :=
          integral_mono
            ((cn.continuous.mul hcont_dn).abs.integrable_of_hasCompactSupport
              cn.hasCompactSupport.mul_right.abs)
            ((cn.continuous.abs.integrable_of_hasCompactSupport
              cn.hasCompactSupport.abs).mul_const _) hpt
      _ = (∫ x : Fin d → ℝ, |(cn : (Fin d → ℝ) → ℝ) x|) *
            (A * ((2 : ℝ) ^ (-α₀) + 1) * negDegScaleSum d deg γ * dyadScale n ^ γ) :=
          integral_mul_const _ _
      _ ≤ (2 * mollifierL1 ρ * Vunit) *
            (A * ((2 : ℝ) ^ (-α₀) + 1) * negDegScaleSum d deg γ * dyadScale n ^ γ) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (by positivity) (Real.rpow_nonneg (dyadScale_pos n).le _))
          calc ∫ x : Fin d → ℝ, |(cn : (Fin d → ℝ) → ℝ) x|
              ≤ (∫ y : Fin d → ℝ, |((scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
                    scaledTestFunction s 0 (dyadScale_pos n) ρ :
                      𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : (Fin d → ℝ) → ℝ) y|) *
                  (∫ u : Fin d → ℝ, |(ψ : (Fin d → ℝ) → ℝ) u|) := integral_abs_convTest_le _ _
            _ ≤ (2 * mollifierL1 ρ) * Vunit := by
                rw [integral_abs_scaledTestFunction]
                exact mul_le_mul (integral_abs_diff_le s ρ n)
                  (integral_abs_le_volume_closedBall_of_isUnitBallTestFunction hφ)
                  (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
            _ = 2 * mollifierL1 ρ * Vunit := by ring
      _ = C_head_step * q_head ^ n := by
          dsimp only [C_head_step, q_head]; rw [dyadScale_rpow]; ring
  have hpow_le : q_head ^ n₀ ≤ lam ^ γ := by
    dsimp only [q_head]; rw [← dyadScale_rpow]
    exact Real.rpow_le_rpow_of_nonpos hlam hlam_le hγ.le
  calc |∑ n ∈ Finset.range (n₀ + 1),
          (reconStepTerm s P f ρ ψ n - fixedStepTerm s P f z ρ ψ n)|
      ≤ ∑ n ∈ Finset.range (n₀ + 1),
          |reconStepTerm s P f ρ ψ n - fixedStepTerm s P f z ρ ψ n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range (n₀ + 1), C_head_step * q_head ^ n := Finset.sum_le_sum hstep_head
    _ = C_head_step * ∑ n ∈ Finset.range (n₀ + 1), q_head ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ C_head_step * ((q_head / (q_head - 1)) * q_head ^ n₀) :=
        mul_le_mul_of_nonneg_left (sum_geom_le_of_one_lt hq_head n₀) (by positivity)
    _ = (C_head_step * (q_head / (q_head - 1))) * q_head ^ n₀ := by ring
    _ ≤ (C_head_step * (q_head / (q_head - 1))) * lam ^ γ :=
        mul_le_mul_of_nonneg_left hpow_le hC_head_nn

private lemma recon_diff_tail_bound [Fintype I] {M r : ℕ} {α₀ : ℝ}
    (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ))
    (hr1 : 1 ≤ r) (hrM : r ≤ M)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f)
    {ρ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hρ_supp : tsupport (ρ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall (0 : Fin d → ℝ) 1)
    (hρ_int : ∫ z : Fin d → ℝ, (ρ : (Fin d → ℝ) → ℝ) z = 1)
    (hρ_mom : ∀ k : Fin d → ℕ, k ≠ 0 → (∀ i : Fin d, k i ≤ M) →
      ∫ z : Fin d → ℝ, (∏ i : Fin d, (z i) ^ (k i)) * (ρ : (Fin d → ℝ) → ℝ) z = 0)
    {Cρ : ℝ} (hCρ : 0 < Cρ) (hρ_ub : IsUnitBallTestFunction r (Cρ⁻¹ • ρ))
    {K' : Set (Fin d → ℝ)} {A : ℝ} (hA : 0 ≤ A)
    (hbA : ∀ x ∈ K', ∀ z ∈ K', ∀ m : ℕ,
      |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos m) ρ)| ≤
        A * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
          scaledDist s x z ^ (γ - deg b) * dyadScale m ^ deg b)
    {z : Fin d → ℝ} (hzK' : z ∈ K')
    (hx_mem_K' : ∀ x : Fin d → ℝ, (∀ i : Fin d, |x i - z i| ≤ 2) → x ∈ K')
    {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) {n₀ : ℕ} (hn₀_lt : dyadScale (n₀ + 1) < lam)
    {φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)} (hφ : IsUnitBallTestFunction r φ) :
    |∑' k : ℕ,
        (reconStepTerm s P f ρ (scaledTestFunction s z hlam φ) (k + (n₀ + 1)) -
          fixedStepTerm s P f z ρ (scaledTestFunction s z hlam φ) (k + (n₀ + 1)))| ≤
      ((4 : ℝ) ^ d *
        (A * ((2 : ℝ) ^ (-α₀) + 1) * negDegScaleSum d deg γ *
          ((Nat.factorial (r - 1) : ℝ)⁻¹ * (2 * mollifierL1 ρ))) *
        (1 - (2 : ℝ) ^ (-((r : ℝ) + α₀)))⁻¹) * lam ^ γ := by
  let ψ := scaledTestFunction s z hlam φ
  have hMρ : 0 ≤ mollifierL1 ρ := mollifierL1_nonneg ρ
  let S2d : ℝ := negDegScaleSum d deg γ
  have hS2d : 0 ≤ S2d := negDegScaleSum_nonneg d deg γ
  let C_tay : ℝ := (Nat.factorial (r - 1) : ℝ)⁻¹ * (2 * mollifierL1 ρ)
  have hC_tay : 0 ≤ C_tay := by positivity
  let q_tail : ℝ := (2 : ℝ) ^ (-((r : ℝ) + α₀))
  have hq_tail_nn : 0 ≤ q_tail := Real.rpow_nonneg two_pos.le _
  have hq_tail_lt1 : q_tail < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let aBox : Fin d → ℝ := fun i ↦ z i - 2 * lam ^ s i
  let bBox : Fin d → ℝ := fun i ↦ z i + 2 * lam ^ s i
  have hab : aBox ≤ bBox := fun i ↦ by dsimp [aBox, bBox]; linarith [pow_pos hlam (s i)]
  have hvol_box : (volume (Set.Icc aBox bBox)).toReal = (4 : ℝ) ^ d * lam ^ (scalingDim s) := by
    rw [Real.volume_Icc_pi_toReal hab]
    have hterm : ∀ i : Fin d, bBox i - aBox i = 4 * lam ^ s i := fun i ↦ by
      dsimp [aBox, bBox]; ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow_eq_pow_sum, scalingDim_eq_sum]
  have hstep_tail : ∀ k : ℕ,
      |reconStepTerm s P f ρ ψ (k + (n₀ + 1)) - fixedStepTerm s P f z ρ ψ (k + (n₀ + 1))| ≤
        (4 : ℝ) ^ d * (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) * lam ^ γ * q_tail ^ k := by
    intro k
    let n : ℕ := k + (n₀ + 1)
    have hdn_le_lam : dyadScale n ≤ lam :=
      (dyadScale_antitone (Nat.le_add_left (n₀ + 1) k)).trans hn₀_lt.le
    have hratio_le_dk : dyadScale n / lam ≤ dyadScale k := by
      rw [div_le_iff₀ hlam, show n = k + (n₀ + 1) from rfl, dyadScale_add]
      exact mul_le_mul_of_nonneg_left hn₀_lt.le (dyadScale_pos k).le
    have hratio_le1 : dyadScale n / lam ≤ 1 := (div_le_one hlam).mpr hdn_le_lam
    have hratio_pos : 0 < dyadScale n / lam := div_pos (dyadScale_pos n) hlam
    let cn := convTest (scaledTestFunction s 0 (dyadScale_pos (n + 1)) ρ -
      scaledTestFunction s 0 (dyadScale_pos n) ρ) ψ
    have hcompl_box : ∀ x, x ∉ Set.Icc aBox bBox →
        (cn : (Fin d → ℝ) → ℝ) x *
          P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
            scaledTestFunction s x (dyadScale_pos n) ρ) = 0 := fun x hx ↦ by
      by_cases hcn : (cn : (Fin d → ℝ) → ℝ) x = 0
      · rw [hcn, zero_mul]
      · exfalso; apply hx
        obtain ⟨hcoord, _⟩ := support_convTest_diff_scaled_box hs hρ_supp hφ n hcn
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · have hi := (abs_sub_le_iff.mp (hcoord i)).2
          have hpow : dyadScale n ^ s i ≤ lam ^ s i :=
            pow_le_pow_left₀ (dyadScale_pos n).le hdn_le_lam _
          dsimp [aBox]; linarith
        · have hi := (abs_sub_le_iff.mp (hcoord i)).1
          have hpow : dyadScale n ^ s i ≤ lam ^ s i :=
            pow_le_pow_left₀ (dyadScale_pos n).le hdn_le_lam _
          dsimp [bBox]; linarith
    rw [recon_sub_fixed_step_eq hs hmod hf htrunc hCρ hρ_ub z ψ n,
      ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_box]
    have hpt : ∀ x ∈ Set.Icc aBox bBox,
        ‖(cn : (Fin d → ℝ) → ℝ) x *
          P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
            scaledTestFunction s x (dyadScale_pos n) ρ)‖ ≤
          (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) * lam ^ (-(scalingDim s : ℤ)) *
            lam ^ γ * q_tail ^ k := fun x _ ↦ by
      by_cases hcn : (cn : (Fin d → ℝ) → ℝ) x = 0
      · simp only [hcn, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (zpow_pos hlam _).le)
          (Real.rpow_nonneg hlam.le _)) (pow_nonneg hq_tail_nn k)
      · rw [Real.norm_eq_abs, abs_mul]
        obtain ⟨hcoord, hsd⟩ := support_convTest_diff_scaled_box hs hρ_supp hφ n hcn
        have hxK' : x ∈ K' := hx_mem_K' x fun i ↦ by
          have h1 : lam ^ s i ≤ 1 := pow_le_one₀ hlam.le hlam1
          have h2 : dyadScale n ^ s i ≤ 1 :=
            pow_le_one₀ (dyadScale_pos n).le (dyadScale_le_one n)
          linarith [hcoord i]
        have hsd_le : scaledDist s x z ≤ 2 * (d : ℝ) * lam := by
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
        have htay := abs_convTest_diff_scaledTestFunction_le hs hρ_supp hρ_int hρ_mom hr1 hrM
          hlam hdn_le_lam z hφ x
        have hpair := model_diff_pair_bound hA hα₀ hbA hxK' hzK' n
        have hsum_le : ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
              scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b * (dyadScale n / lam) ^ r ≤
            S2d * lam ^ γ * q_tail ^ k := by
          dsimp only [S2d, negDegScaleSum]
          rw [mul_assoc, Finset.sum_mul]
          refine Finset.sum_le_sum fun b hb ↦ ?_
          have hlt : deg b < γ := (mem_filter.mp hb).2
          have hrpow := Real.rpow_le_rpow (scaledDist_nonneg s x z) hsd_le (sub_nonneg.mpr hlt.le)
          have hexp_pos : 0 < (r : ℝ) + α₀ := by linarith
          have hratio_exp : (dyadScale n / lam) ^ ((r : ℝ) + deg b) ≤ q_tail ^ k := by
            calc (dyadScale n / lam) ^ ((r : ℝ) + deg b)
                ≤ (dyadScale n / lam) ^ ((r : ℝ) + α₀) :=
                  Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio_le1 (by linarith [hα₀ b])
              _ ≤ dyadScale k ^ ((r : ℝ) + α₀) :=
                  Real.rpow_le_rpow hratio_pos.le hratio_le_dk hexp_pos.le
              _ = q_tail ^ k := dyadScale_rpow k ((r : ℝ) + α₀)
          have halg : (2 * (d : ℝ) * lam) ^ (γ - deg b) * dyadScale n ^ deg b *
                (dyadScale n / lam) ^ r =
              (2 * (d : ℝ)) ^ (γ - deg b) * lam ^ γ *
                (dyadScale n / lam) ^ ((r : ℝ) + deg b) := by
            rw [Real.mul_rpow (by positivity) hlam.le, Real.rpow_sub hlam,
              Real.rpow_add hratio_pos, Real.rpow_natCast,
              Real.div_rpow (dyadScale_pos n).le hlam.le]
            have hne : lam ^ deg b ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
            field_simp [hne, hlam.ne']
          calc scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b * (dyadScale n / lam) ^ r
              ≤ (2 * (d : ℝ) * lam) ^ (γ - deg b) * dyadScale n ^ deg b *
                  (dyadScale n / lam) ^ r :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (dyadScale_pos n).le _))
                  (pow_nonneg hratio_pos.le r)
            _ = (2 * (d : ℝ)) ^ (γ - deg b) * lam ^ γ *
                  (dyadScale n / lam) ^ ((r : ℝ) + deg b) := halg
            _ ≤ (2 * (d : ℝ)) ^ (γ - deg b) * lam ^ γ * q_tail ^ k :=
                mul_le_mul_of_nonneg_left hratio_exp
                  (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hlam.le _))
            _ = (2 * (d : ℝ)) ^ (γ - deg b) * (lam ^ γ * q_tail ^ k) := by ring
        calc |(cn : (Fin d → ℝ) → ℝ) x| *
              |P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
                scaledTestFunction s x (dyadScale_pos n) ρ)|
            ≤ (C_tay * lam ^ (-(scalingDim s : ℤ)) * (dyadScale n / lam) ^ r) *
                (A * ((2 : ℝ) ^ (-α₀) + 1) * ∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
                  scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b) :=
              mul_le_mul htay hpair (abs_nonneg _)
                (mul_nonneg (mul_nonneg hC_tay (zpow_pos hlam _).le) (pow_nonneg hratio_pos.le r))
          _ = A * ((2 : ℝ) ^ (-α₀) + 1) * C_tay * lam ^ (-(scalingDim s : ℤ)) *
                (∑ b ∈ univ.filter (fun b : I ↦ deg b < γ),
                  scaledDist s x z ^ (γ - deg b) * dyadScale n ^ deg b *
                    (dyadScale n / lam) ^ r) := by
              rw [← Finset.sum_mul]; ring
          _ ≤ A * ((2 : ℝ) ^ (-α₀) + 1) * C_tay * lam ^ (-(scalingDim s : ℤ)) *
                (S2d * lam ^ γ * q_tail ^ k) :=
              mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (by positivity) (zpow_pos hlam _).le)
          _ = (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) * lam ^ (-(scalingDim s : ℤ)) *
                lam ^ γ * q_tail ^ k := by ring
    have hbd := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (hs := isCompact_Icc.measure_lt_top (μ := volume)) hpt
    rw [Real.norm_eq_abs, Measure.real, hvol_box] at hbd
    have hcancel : lam ^ (-(scalingDim s : ℤ)) * lam ^ (scalingDim s) = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hlam _).ne']
    calc |∫ x in Set.Icc aBox bBox, (cn : (Fin d → ℝ) → ℝ) x *
            P x (f x - Γ x z (f z)) (scaledTestFunction s x (dyadScale_pos (n + 1)) ρ +
              scaledTestFunction s x (dyadScale_pos n) ρ)|
        ≤ (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) * lam ^ (-(scalingDim s : ℤ)) *
            lam ^ γ * q_tail ^ k * ((4 : ℝ) ^ d * lam ^ (scalingDim s)) := hbd
      _ = (4 : ℝ) ^ d * (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) * lam ^ γ * q_tail ^ k *
            (lam ^ (-(scalingDim s : ℤ)) * lam ^ (scalingDim s)) := by ring
      _ = (4 : ℝ) ^ d * (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) * lam ^ γ * q_tail ^ k := by
          rw [hcancel, mul_one]
  have htail_abs : Summable (fun k : ℕ ↦
      |reconStepTerm s P f ρ ψ (k + (n₀ + 1)) - fixedStepTerm s P f z ρ ψ (k + (n₀ + 1))|) :=
    Summable.of_nonneg_of_le
      (g := fun k ↦ |reconStepTerm s P f ρ ψ (k + (n₀ + 1)) -
        fixedStepTerm s P f z ρ ψ (k + (n₀ + 1))|)
      (f := fun k ↦ (4 : ℝ) ^ d * (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) *
        lam ^ γ * q_tail ^ k)
      (fun _ ↦ abs_nonneg _) hstep_tail
      ((summable_geometric_of_lt_one hq_tail_nn hq_tail_lt1).mul_left _)
  have htail_norm : Summable (fun k : ℕ ↦
      ‖reconStepTerm s P f ρ ψ (k + (n₀ + 1)) - fixedStepTerm s P f z ρ ψ (k + (n₀ + 1))‖) := by
    simpa [Real.norm_eq_abs] using htail_abs
  calc |∑' k : ℕ, (reconStepTerm s P f ρ ψ (k + (n₀ + 1)) -
          fixedStepTerm s P f z ρ ψ (k + (n₀ + 1)))|
      ≤ ∑' k : ℕ, |reconStepTerm s P f ρ ψ (k + (n₀ + 1)) -
          fixedStepTerm s P f z ρ ψ (k + (n₀ + 1))| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_norm
    _ ≤ ∑' k : ℕ, (4 : ℝ) ^ d * (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) *
          lam ^ γ * q_tail ^ k :=
        htail_abs.tsum_le_tsum hstep_tail
          ((summable_geometric_of_lt_one hq_tail_nn hq_tail_lt1).mul_left _)
    _ = (4 : ℝ) ^ d * (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) *
          lam ^ γ * (1 - q_tail)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq_tail_nn hq_tail_lt1]
    _ = ((4 : ℝ) ^ d * (A * ((2 : ℝ) ^ (-α₀) + 1) * S2d * C_tay) * (1 - q_tail)⁻¹) * lam ^ γ := by
        ring

end ReconstructionModelHelpers

/-- Complete proof under standard Lean axioms of
`ProbabilityTheory.hairer_distributional_reconstruction_neg`. -/
public theorem hairer_distributional_reconstruction_neg_proof {d : ℕ} {I : Type*} {T : I → Type*}
    [Finite I] [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ} {α₀ γ : ℝ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    {f : (Fin d → ℝ) → ∀ a, T a}
    (_hd : 0 < d) (hs : IsScaling s)
    (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) :
    ∃ R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ), HasReconstructionBound s r P γ f R := by
  classical
  cases nonempty_fintype I
  by_cases hr0 : r = 0
  · have hf0 : f = 0 := by
      ext x a
      exact htrunc x (Set.mem_univ x) a (by
        have hpos : 0 < α₀ := by rw [hr0, Nat.cast_zero] at hr; linarith
        linarith [hα₀ a])
    rw [hf0]
    exact ⟨0, hasReconstructionBound_zero s r P γ⟩
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
  let M : ℕ := max r (Nat.ceil (-α₀) + 1)
  have hrM : r ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := hr1.trans hrM
  have hMα : 0 < (M : ℝ) + α₀ := by
    have h1 : -α₀ ≤ (Nat.ceil (-α₀) : ℝ) := Nat.le_ceil (-α₀)
    have h2 : (Nat.ceil (-α₀) + 1 : ℕ) ≤ M := le_max_right _ _
    have h3 : (Nat.ceil (-α₀) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨ρ, hρ_supp, hρ_int, hρ_mom⟩ := exists_vanishing_moment_mollifier d M
  obtain ⟨Cρ, hCρ, hρ_ub⟩ := exists_unitBall_scale r ρ hρ_supp
  obtain ⟨R, hR_summ, hR_eq⟩ := exists_recon_distribution hs hα₀ hM1 hMα hmod hf htrunc
    hρ_supp hρ_int hρ_mom hCρ hρ_ub
  refine ⟨R, fun K hK ↦ ?_⟩
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let K' : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) (max R₀ 0 + 3)
  have hK' : IsCompact K' := isCompact_closedBall _ _
  have hK_sub : K ⊆ K' := fun x hx ↦ by
    have hxR := hKR₀ hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxR ⊢
    linarith [le_max_left R₀ 0]
  obtain ⟨A, hA, hbA⟩ := model_diff_bound_on_compact hmod hf htrunc hCρ hρ_ub hK'
  have hMρ : 0 ≤ mollifierL1 ρ := mollifierL1_nonneg ρ
  let Vunit : ℝ := (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal
  have hS2d : 0 ≤ negDegScaleSum d deg γ := negDegScaleSum_nonneg d deg γ
  let C_init : ℝ := A * negDegScaleSum d deg γ * mollifierL1 ρ * Vunit
  let C_head : ℝ := A * ((2 : ℝ) ^ (-α₀) + 1) * negDegScaleSum d deg γ *
    (2 * mollifierL1 ρ * Vunit) * ((2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) - 1))
  let C_tail : ℝ := (4 : ℝ) ^ d *
    (A * ((2 : ℝ) ^ (-α₀) + 1) * negDegScaleSum d deg γ *
      ((Nat.factorial (r - 1) : ℝ)⁻¹ * (2 * mollifierL1 ρ))) *
    (1 - (2 : ℝ) ^ (-((r : ℝ) + α₀)))⁻¹
  have hC_head : 0 ≤ C_head := by
    have hsub : 0 < (2 : ℝ) ^ (-γ) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))
    positivity
  have hC_tail : 0 ≤ C_tail := by
    have hsub : 0 < 1 - (2 : ℝ) ^ (-((r : ℝ) + α₀)) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    positivity
  refine ⟨C_init + C_head + C_tail, by positivity, fun z hz lam hlam hlam1 φ hφ ↦ ?_⟩
  let ψ := scaledTestFunction s z hlam φ
  have hzK' : z ∈ K' := hK_sub hz
  have hx_mem_K' : ∀ x : Fin d → ℝ, (∀ i : Fin d, |x i - z i| ≤ 2) → x ∈ K' := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hzR : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR₀ hz
    have hxz : ‖x - z‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs] using hx i
    have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by simpa using norm_add_le (x - z) z
    linarith [le_max_left R₀ 0]
  obtain ⟨hJn_summ, hPz_eq⟩ := telescoping_fixed_model_eq hs hα₀ hM1 hMα hmod hf htrunc
    hρ_supp hρ_int hρ_mom hCρ hρ_ub z ψ
  let D₀ : ℝ := reconInitTerm s P f ρ ψ - fixedInitTerm s P f z ρ ψ
  let Dn : ℕ → ℝ := fun n ↦ reconStepTerm s P f ρ ψ n - fixedStepTerm s P f z ρ ψ n
  have hDn_summ : Summable Dn := (hR_summ ψ).sub hJn_summ
  have hdiff_eq : (R - P z (f z)) ψ = D₀ + ∑' n : ℕ, Dn n := by
    rw [sub_apply, hR_eq ψ, hPz_eq, show ∑' n : ℕ, Dn n =
      (∑' n : ℕ, reconStepTerm s P f ρ ψ n) - ∑' n : ℕ, fixedStepTerm s P f z ρ ψ n from
        (hR_summ ψ).tsum_sub hJn_summ]
    dsimp only [D₀]; ring
  obtain ⟨n₀, hn₀_lt, hlam_le⟩ := exists_dyadScale_bracket hlam hlam1
  have hpiece1 : |D₀| ≤ C_init * lam ^ γ :=
    recon_diff_init_bound hs hγ hmod hf htrunc hρ_supp hCρ hρ_ub hA hbA hzK' hx_mem_K'
      hlam hlam1 hφ
  have hpiece2 : |∑ n ∈ Finset.range (n₀ + 1), Dn n| ≤ C_head * lam ^ γ :=
    recon_diff_head_bound hs hα₀ hγ hmod hf htrunc hρ_supp hCρ hρ_ub hA hbA hzK' hx_mem_K'
      hlam hlam1 hlam_le hφ
  have hpiece3 : |∑' k : ℕ, Dn (k + (n₀ + 1))| ≤ C_tail * lam ^ γ :=
    recon_diff_tail_bound hs hα₀ hr hr1 hrM hmod hf htrunc hρ_supp hρ_int hρ_mom hCρ hρ_ub
      hA hbA hzK' hx_mem_K' hlam hlam1 hn₀_lt hφ
  rw [hdiff_eq, ← hDn_summ.sum_add_tsum_nat_add (n₀ + 1)]
  calc |D₀ + ((∑ n ∈ Finset.range (n₀ + 1), Dn n) + ∑' k : ℕ, Dn (k + (n₀ + 1)))|
      ≤ |D₀| + |(∑ n ∈ Finset.range (n₀ + 1), Dn n) + ∑' k : ℕ, Dn (k + (n₀ + 1))| :=
        abs_add_le _ _
    _ ≤ |D₀| + (|∑ n ∈ Finset.range (n₀ + 1), Dn n| + |∑' k : ℕ, Dn (k + (n₀ + 1))|) :=
        add_le_add le_rfl (abs_add_le _ _)
    _ ≤ C_init * lam ^ γ + (C_head * lam ^ γ + C_tail * lam ^ γ) :=
        add_le_add hpiece1 (add_le_add hpiece2 hpiece3)
    _ = (C_init + C_head + C_tail) * lam ^ γ := by ring

end ReconstructionBoundProof

end ProbabilityTheory
