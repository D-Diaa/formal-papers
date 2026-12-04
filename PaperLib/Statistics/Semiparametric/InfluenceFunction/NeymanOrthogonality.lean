module

public import PaperLib.Statistics.Semiparametric.InfluenceFunction.AIPW
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Neyman Orthogonality, Quadratic Nuisance Drift, and Cross-Fitted Linear DML

This module develops pathwise Neyman orthogonality in normed vector spaces, quadratic nuisance
drift bounds and $o(n^{-1/4})$ rate corollaries, Neyman orthogonality of the $L^\infty$ AIPW
population drift functional under strict positivity, and the exact finite-sample linearization
for cross-fitted linear double/debiased machine learning (DML) estimators.

## Main declarations

- `MeasureTheory.IsNeymanOrthogonalAt`: pathwise Neyman orthogonality at $\eta_0$ across
  $\mathcal{T}$, with `IsNeymanOrthogonalAt.norm_le_half_mul_sq`,
  `tendsto_sqrt_mul_norm_zero_of_quarter_rate`, and
  `isNeymanOrthogonalAt_univ_iff_of_hasFDerivAt`.
- `MeasureTheory.aipwPositivitySet`, `MeasureTheory.aipwDrift`: $L^\infty$ strict positivity
  nuisance set and AIPW population drift functional (`isNeymanOrthogonalAt_aipwDrift`).
- `MeasureTheory.linearScore`, `MeasureTheory.crossFittedJacobian`,
  `MeasureTheory.crossFittedDMLEstimator`: cross-fitted linear DML score, Jacobian, and estimator
  (`crossFittedDMLEstimator_sub_eq`, `isUnit_crossFittedJacobian_const_one`).
-/

open Filter Matrix
open scoped Topology

namespace MeasureTheory

@[expose] public section

/-! ### Neyman orthogonality, quadratic nuisance drift, and cross-fitted linear DML -/

section NeymanOrthogonality

variable {ℬ E : Type*} [NormedAddCommGroup ℬ] [NormedSpace ℝ ℬ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pathwise Neyman orthogonality of $m : \mathcal{B} \to E$ at $\eta_0$ across $\mathcal{T}$. -/
def IsNeymanOrthogonalAt (m : ℬ → E) (𝒯 : Set ℬ) (η₀ : ℬ) : Prop :=
  m η₀ = 0 ∧ ∀ η ∈ 𝒯, HasDerivAt (fun r : ℝ ↦ m (η₀ + r • (η - η₀))) 0 0

/-- Definitional equality for `MeasureTheory.IsNeymanOrthogonalAt`. -/
theorem isNeymanOrthogonalAt_def (m : ℬ → E) (𝒯 : Set ℬ) (η₀ : ℬ) :
    IsNeymanOrthogonalAt m 𝒯 η₀ =
      (m η₀ = 0 ∧ ∀ η ∈ 𝒯, HasDerivAt (fun r : ℝ ↦ m (η₀ + r • (η - η₀))) 0 0) := rfl

/-- Unfolded characterization of `IsNeymanOrthogonalAt`. -/
@[simp, grind =]
theorem isNeymanOrthogonalAt_iff {m : ℬ → E} {𝒯 : Set ℬ} {η₀ : ℬ} :
    IsNeymanOrthogonalAt m 𝒯 η₀ ↔
      m η₀ = 0 ∧ ∀ η ∈ 𝒯, HasDerivAt (fun r : ℝ ↦ m (η₀ + r • (η - η₀))) 0 0 := Iff.rfl

/-- Quadratic nuisance-drift bound under Neyman orthogonality and Lipschitz Fréchet derivatives. -/
theorem IsNeymanOrthogonalAt.norm_le_half_mul_sq {m : ℬ → E} {𝒯 : Set ℬ} {η₀ η : ℬ}
    {L : ℝ → ℬ →L[ℝ] E} {M : ℝ} (horth : IsNeymanOrthogonalAt m 𝒯 η₀) (hη : η ∈ 𝒯)
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt m (L s) (η₀ + s • (η - η₀)) ∧
        ‖L s - L 0‖ ≤ M * ‖(η₀ + s • (η - η₀)) - η₀‖) :
    ‖m η‖ ≤ (M / 2) * ‖η - η₀‖ ^ 2 := by
  let Δ : ℬ := η - η₀
  let f : ℝ → E := fun s ↦ m (η₀ + s • Δ)
  let B : ℝ → ℝ := fun s ↦ (M / 2) * ‖Δ‖ ^ 2 * s ^ 2
  let B' : ℝ → ℝ := fun s ↦ M * ‖Δ‖ ^ 2 * s
  have hseg : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ η₀ + r • Δ) Δ s := fun s ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const Δ).const_add η₀
  have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (L s Δ) s := fun s hs ↦
    (hL s hs).1.comp_hasDerivAt s (hseg s)
  have hL₀_zero : L 0 Δ = 0 := (hf_deriv 0 ⟨le_rfl, zero_le_one⟩).unique (horth.2 η hη)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt
  have hf_right : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f (L s Δ) (Set.Ici s) s :=
    fun s hs ↦ (hf_deriv s (Set.Ico_subset_Icc_self hs)).hasDerivWithinAt
  have ha : ‖f 0‖ ≤ B 0 := by simp [f, B, horth.1]
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ (M / 2 * ‖Δ‖ ^ 2) * r ^ 2)
        ((M / 2 * ‖Δ‖ ^ 2) * (2 * s ^ (2 - 1))) s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul (M / 2 * ‖Δ‖ ^ 2))
    convert hd using 1; ring
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖L s Δ‖ ≤ B' s := by
    intro s hs
    have hsub_eq : ‖(L s - L 0) Δ‖ = ‖L s Δ‖ := by
      change ‖L s Δ - L 0 Δ‖ = ‖L s Δ‖; rw [hL₀_zero, sub_zero]
    calc ‖L s Δ‖ = ‖(L s - L 0) Δ‖ := hsub_eq.symm
      _ ≤ ‖L s - L 0‖ * ‖Δ‖ := (L s - L 0).le_opNorm Δ
      _ ≤ (M * ‖(η₀ + s • Δ) - η₀‖) * ‖Δ‖ :=
          mul_le_mul_of_nonneg_right (hL s (Set.Ico_subset_Icc_self hs)).2 (norm_nonneg Δ)
      _ = B' s := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
          dsimp [B']; ring
  simpa [f, B, Δ] using image_norm_le_of_norm_deriv_right_le_deriv_boundary hf_cont hf_right ha
    hB_deriv hbound (x := 1) ⟨zero_le_one, le_rfl⟩

/-- Under Fréchet differentiability at $\eta_0$, Neyman orthogonality across `Set.univ` is
equivalent to $m(\eta_0) = 0$ and $L_0 = 0$. -/
theorem isNeymanOrthogonalAt_univ_iff_of_hasFDerivAt {m : ℬ → E} {η₀ : ℬ} {L₀ : ℬ →L[ℝ] E}
    (hm : HasFDerivAt m L₀ η₀) :
    IsNeymanOrthogonalAt m Set.univ η₀ ↔ m η₀ = 0 ∧ L₀ = 0 := by
  have hdir : ∀ η : ℬ, HasDerivAt (fun r : ℝ ↦ m (η₀ + r • (η - η₀))) (L₀ (η - η₀)) 0 := by
    intro η
    have hseg : HasDerivAt (fun r : ℝ ↦ η₀ + r • (η - η₀)) (η - η₀) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (η - η₀)).const_add η₀
    have hm0 : HasFDerivAt m L₀ (η₀ + (0 : ℝ) • (η - η₀)) := by
      simpa only [zero_smul, add_zero] using hm
    exact hm0.comp_hasDerivAt 0 hseg
  constructor
  · rintro ⟨hm₀, hd⟩
    refine ⟨hm₀, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have h₁ := hdir (η₀ + v)
    rw [add_sub_cancel_left] at h₁
    have hd₀ : HasDerivAt (fun r : ℝ ↦ m (η₀ + r • v)) 0 0 := by
      simpa only [add_sub_cancel_left] using hd (η₀ + v) trivial
    simpa using h₁.unique hd₀
  · rintro ⟨hm₀, rfl⟩
    exact ⟨hm₀, fun η _ ↦ by simpa using hdir η⟩

/-- Positive nontrivial witness on `ℝ`: the quadratic map `x ↦ x ^ 2` is Neyman orthogonal at `0`
across `Set.univ`. -/
theorem isNeymanOrthogonalAt_sq_univ_zero :
    IsNeymanOrthogonalAt (fun x : ℝ ↦ x ^ 2) Set.univ 0 := by
  refine ⟨by norm_num, fun η _ ↦ ?_⟩
  have hd : HasDerivAt (fun r : ℝ ↦ (0 + r • (η - 0)) ^ 2) ((2 * (0 : ℝ) ^ (2 - 1)) * η) 0 := by
    have h1 : (fun r : ℝ ↦ (0 + r • (η - 0)) ^ 2) = fun r : ℝ ↦ r ^ 2 * η ^ 2 := by
      ext r; simp [smul_eq_mul]; ring
    rw [h1]
    convert (hasDerivAt_pow 2 (0 : ℝ)).mul_const (η ^ 2) using 1; ring
  simpa using hd

/-- Negative witness on `ℝ`: `id : ℝ → ℝ` is not Neyman orthogonal at `0` across `Set.univ`. -/
theorem not_isNeymanOrthogonalAt_id_univ_zero :
    ¬ IsNeymanOrthogonalAt (id : ℝ → ℝ) Set.univ 0 := by
  rw [isNeymanOrthogonalAt_univ_iff_of_hasFDerivAt (hasFDerivAt_id (0 : ℝ))]
  rintro ⟨-, hL⟩
  have h1 : (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = 0 := by rw [hL]; rfl
  norm_num at h1

end NeymanOrthogonality

section QuarterRate

variable {ℬ E : Type*} [NormedAddCommGroup ℬ] [NormedAddCommGroup E]

/-- Asymptotic $o(n^{-1/4})$ rate corollary: quadratic drift gives $\sqrt{n}\|m(\eta_n)\| \to 0$. -/
theorem tendsto_sqrt_mul_norm_zero_of_quarter_rate {m : ℬ → E} {η₀ : ℬ} {η_seq : ℕ → ℬ} {M : ℝ}
    (hquad : ∀ n : ℕ, ‖m (η_seq n)‖ ≤ (M / 2) * ‖η_seq n - η₀‖ ^ 2)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 4) * ‖η_seq n - η₀‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * ‖m (η_seq n)‖) atTop (𝓝 0) := by
  have hupper_lim :
      Tendsto (fun n : ℕ ↦ (M / 2) * ((n : ℝ) ^ ((1 : ℝ) / 4) * ‖η_seq n - η₀‖) ^ 2)
        atTop (𝓝 0) := by simpa using (hrate.pow 2).const_mul (M / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim
    (fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (fun n ↦ ?_)
  have hsqrt_eq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = √(n : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul (Nat.cast_nonneg n),
      Real.sqrt_eq_rpow]
    norm_num
  calc √(n : ℝ) * ‖m (η_seq n)‖
      ≤ √(n : ℝ) * ((M / 2) * ‖η_seq n - η₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hquad n) (Real.sqrt_nonneg _)
    _ = (M / 2) * ((n : ℝ) ^ ((1 : ℝ) / 4) * ‖η_seq n - η₀‖) ^ 2 := by rw [mul_pow, hsqrt_eq]; ring

end QuarterRate

section AIPWNeymanOrthogonality

variable {𝒲 : Type*} [MeasurableSpace 𝒲]

/-- The $L^\infty$ strict positivity nuisance set $\{\eta = (\pi, \mu_1) : \pi(W) \ge \delta\}$. -/
def aipwPositivitySet (P₀ : Measure (𝒲 × Bool × ℝ)) (δ : ℝ) :
    Set (Lp ℝ ⊤ (P₀.map Prod.fst) × Lp ℝ ⊤ (P₀.map Prod.fst)) :=
  {η | ∀ᵐ z ∂P₀, δ ≤ η.1 z.1}

/-- Definitional equality for `MeasureTheory.aipwPositivitySet`. -/
theorem aipwPositivitySet_def (P₀ : Measure (𝒲 × Bool × ℝ)) (δ : ℝ) :
    aipwPositivitySet P₀ δ = {η | ∀ᵐ z ∂P₀, δ ≤ η.1 z.1} := rfl

/-- Membership in `aipwPositivitySet P₀ δ`. -/
@[simp, grind =]
theorem mem_aipwPositivitySet_iff {P₀ : Measure (𝒲 × Bool × ℝ)} {δ : ℝ}
    {η : Lp ℝ ⊤ (P₀.map Prod.fst) × Lp ℝ ⊤ (P₀.map Prod.fst)} :
    η ∈ aipwPositivitySet P₀ δ ↔ ∀ᵐ z ∂P₀, δ ≤ η.1 z.1 := Iff.rfl

/-- The AIPW population drift functional $m_{\mathrm{AIPW}}(\pi, \mu_1) :=
\int \phi_{\mathrm{AIPW}}(\pi, \mu_1, \psi_0)\,\mathrm{d}P_0$. -/
noncomputable def aipwDrift (P₀ : Measure (𝒲 × Bool × ℝ)) (ψ₀ : ℝ)
    (η : Lp ℝ ⊤ (P₀.map Prod.fst) × Lp ℝ ⊤ (P₀.map Prod.fst)) : ℝ :=
  ∫ z, aipwScore η.1 η.2 ψ₀ z ∂P₀

/-- Definitional equality for `MeasureTheory.aipwDrift`. -/
theorem aipwDrift_def (P₀ : Measure (𝒲 × Bool × ℝ)) (ψ₀ : ℝ) :
    aipwDrift P₀ ψ₀ = fun η ↦ ∫ z, aipwScore η.1 η.2 ψ₀ z ∂P₀ := rfl

/-- Evaluation of `aipwDrift`. -/
@[simp, grind =]
theorem aipwDrift_apply (P₀ : Measure (𝒲 × Bool × ℝ)) (ψ₀ : ℝ)
    (η : Lp ℝ ⊤ (P₀.map Prod.fst) × Lp ℝ ⊤ (P₀.map Prod.fst)) :
    aipwDrift P₀ ψ₀ η = ∫ z, aipwScore η.1 η.2 ψ₀ z ∂P₀ := rfl

private theorem ae_norm_comp_fst_le_of_lp_top {P₀ : Measure (𝒲 × Bool × ℝ)}
    (f : Lp ℝ ⊤ (P₀.map Prod.fst)) : ∀ᵐ z ∂P₀, ‖f z.1‖ ≤ ‖f‖ := by
  have hmap : ∀ᵐ w ∂P₀.map Prod.fst, ‖f w‖ ≤ ‖f‖ := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := P₀.map Prod.fst)] with w hw
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    have hne : eLpNormEssSup f (P₀.map Prod.fst) ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]; exact Lp.eLpNorm_ne_top f
    rwa [← ENNReal.ofReal_le_iff_le_toReal hne, ofReal_norm]
  exact ae_of_ae_map measurable_fst.aemeasurable hmap

private theorem integrable_comp_fst_of_lp_top {P₀ : Measure (𝒲 × Bool × ℝ)} [IsFiniteMeasure P₀]
    (f : Lp ℝ ⊤ (P₀.map Prod.fst)) : Integrable (fun z : 𝒲 × Bool × ℝ ↦ f z.1) P₀ :=
  Integrable.of_bound
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).aestronglyMeasurable
    ‖f‖ (ae_norm_comp_fst_le_of_lp_top f)

/-- On $L^\infty(P_0 \circ W^{-1})^2$, `aipwDrift` is Neyman orthogonal at $\eta_0$ across
`aipwPositivitySet P₀ δ`. -/
theorem isNeymanOrthogonalAt_aipwDrift {P₀ : Measure (𝒲 × Bool × ℝ)} [IsProbabilityMeasure P₀]
    (hY : Integrable (fun z : 𝒲 × Bool × ℝ ↦ z.2.2) P₀)
    {η₀ : Lp ℝ ⊤ (P₀.map Prod.fst) × Lp ℝ ⊤ (P₀.map Prod.fst)} {δ : ℝ}
    (hδ_pos : 0 < δ) (hη₀_pos : η₀ ∈ aipwPositivitySet P₀ δ)
    (h_prop : P₀[trtInd | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ η₀.1 z.1)
    (h_out : P₀[fun z ↦ trtInd z * z.2.2 | covarSigma 𝒲] =ᵐ[P₀] fun z ↦ η₀.1 z.1 * η₀.2 z.1) :
    IsNeymanOrthogonalAt (aipwDrift P₀ (∫ z, η₀.2 z.1 ∂P₀)) (aipwPositivitySet P₀ δ) η₀ := by
  set ψ₀ := ∫ z, η₀.2 z.1 ∂P₀
  have hη₀_zero : aipwDrift P₀ ψ₀ η₀ = 0 :=
    integral_aipwScore_true_eq_zero hY (Lp.stronglyMeasurable η₀.1).measurable
      (Lp.stronglyMeasurable η₀.2).measurable (integrable_comp_fst_of_lp_top η₀.2) h_prop h_out
      hδ_pos hη₀_pos
  refine ⟨hη₀_zero, fun η _ ↦ ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, zero_smul, add_zero, hη₀_zero, sub_zero]
  let Δ₁ := η.1 - η₀.1
  let Δ₂ := η.2 - η₀.2
  have hΔ₁_bd := ae_norm_comp_fst_le_of_lp_top Δ₁
  have hΔ₂_bd := ae_norm_comp_fst_le_of_lp_top Δ₂
  let C : ℝ := (2 / δ) * ‖Δ₁‖ * ‖Δ₂‖
  have hU_nhds : {r : ℝ | |r| * ‖Δ₁‖ ≤ δ / 2} ∈ 𝓝[≠] (0 : ℝ) := by
    refine mem_nhdsWithin_of_mem_nhds ?_
    have hopen : IsOpen {r : ℝ | |r| * ‖Δ₁‖ < δ / 2} :=
      isOpen_lt (continuous_abs.mul continuous_const) continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds (by simp [half_pos hδ_pos]))
      (fun r (hr : |r| * ‖Δ₁‖ < δ / 2) ↦ le_of_lt hr)
  have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      ‖t⁻¹ • aipwDrift P₀ ψ₀ (η₀ + t • (η - η₀))‖ ≤ |t| * C := by
    filter_upwards [hU_nhds, self_mem_nhdsWithin] with r hr_small hr_ne
    let η_r := η₀ + r • (η - η₀)
    have hηr₁_ae : (fun z : 𝒲 × Bool × ℝ ↦ η_r.1 z.1) =ᵐ[P₀] fun z ↦ η₀.1 z.1 + r * Δ₁ z.1 := by
      have hm : (η₀.1 + r • Δ₁ : Lp ℝ ⊤ (P₀.map Prod.fst)) =ᵐ[P₀.map Prod.fst]
          fun w ↦ η₀.1 w + r * Δ₁ w := by
        filter_upwards [Lp.coeFn_add η₀.1 (r • Δ₁), Lp.coeFn_smul r Δ₁] with w hadd hsmul
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      exact ae_of_ae_map measurable_fst.aemeasurable hm
    have hηr₂_ae : (fun z : 𝒲 × Bool × ℝ ↦ η_r.2 z.1) =ᵐ[P₀] fun z ↦ η₀.2 z.1 + r * Δ₂ z.1 := by
      have hm : (η₀.2 + r • Δ₂ : Lp ℝ ⊤ (P₀.map Prod.fst)) =ᵐ[P₀.map Prod.fst]
          fun w ↦ η₀.2 w + r * Δ₂ w := by
        filter_upwards [Lp.coeFn_add η₀.2 (r • Δ₂), Lp.coeFn_smul r Δ₂] with w hadd hsmul
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      exact ae_of_ae_map measurable_fst.aemeasurable hm
    have hηr_pos : ∀ᵐ z ∂P₀, δ / 2 ≤ η_r.1 z.1 := by
      filter_upwards [hη₀_pos, hΔ₁_bd, hηr₁_ae] with z hz₀ hz_bd hz_eq
      have hmul_abs : |r * Δ₁ z.1| ≤ δ / 2 :=
        calc |r * Δ₁ z.1| = |r| * ‖Δ₁ z.1‖ := by rw [abs_mul, Real.norm_eq_abs]
          _ ≤ |r| * ‖Δ₁‖ := mul_le_mul_of_nonneg_left hz_bd (abs_nonneg r)
          _ ≤ δ / 2 := hr_small
      linarith [(abs_le.mp hmul_abs).1]
    set θ_r := ∫ z, η_r.2 z.1 ∂P₀
    have haipw_shift : aipwDrift P₀ ψ₀ η_r =
        θ_r - ψ₀ + ∫ z, aipwScore η_r.1 η_r.2 θ_r z ∂P₀ := by
      have hpt : aipwScore η_r.1 η_r.2 ψ₀ = fun z ↦ aipwScore η_r.1 η_r.2 θ_r z + (θ_r - ψ₀) := by
        ext z; simp [aipwScore_apply]
      rw [aipwDrift_apply, hpt,
        integral_add (integrable_aipwScore hY (Lp.stronglyMeasurable η_r.1).measurable
          (integrable_comp_fst_of_lp_top η_r.2) (half_pos hδ_pos) hηr_pos)
          (integrable_const (θ_r - ψ₀)),
        integral_const, probReal_univ, one_smul, add_comm]
    have hrem := aipw_vonMisesRemainder_eq hY (integrable_comp_fst_of_lp_top η₀.2) h_prop h_out
      (Lp.stronglyMeasurable η_r.1).measurable (Lp.stronglyMeasurable η_r.2).measurable
      (integrable_comp_fst_of_lp_top η_r.2) (half_pos hδ_pos) hηr_pos
    have hdrift_eq : aipwDrift P₀ ψ₀ η_r =
        r ^ 2 * ∫ z, (Δ₁ z.1 * Δ₂ z.1) / η_r.1 z.1 ∂P₀ := by
      rw [haipw_shift, hrem, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hηr₁_ae, hηr₂_ae] with z hz₁ hz₂; rw [hz₁, hz₂]; ring
    have hint_norm : ‖∫ z, (Δ₁ z.1 * Δ₂ z.1) / η_r.1 z.1 ∂P₀‖ ≤ C := by
      have hpt_bd : ∀ᵐ z ∂P₀, ‖(Δ₁ z.1 * Δ₂ z.1) / η_r.1 z.1‖ ≤ C := by
        filter_upwards [hΔ₁_bd, hΔ₂_bd, hηr_pos] with z h₁ h₂ hpos
        have hpos' : 0 < η_r.1 z.1 := (half_pos hδ_pos).trans_le hpos
        rw [norm_div, norm_mul, Real.norm_eq_abs (η_r.1 z.1), abs_of_pos hpos', div_eq_mul_inv]
        calc ‖Δ₁ z.1‖ * ‖Δ₂ z.1‖ * (η_r.1 z.1)⁻¹
            ≤ (‖Δ₁‖ * ‖Δ₂‖) * (δ / 2)⁻¹ :=
              mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _))
                (inv_anti₀ (half_pos hδ_pos) hpos) (inv_nonneg.mpr hpos'.le)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = C := by dsimp [C]; field_simp [hδ_pos.ne']
      simpa [probReal_univ] using norm_integral_le_of_norm_le_const hpt_bd
    change ‖r⁻¹ • aipwDrift P₀ ψ₀ η_r‖ ≤ |r| * C
    rw [hdrift_eq, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_pow]
    have hcancel : |r|⁻¹ * (|r| ^ 2 * |∫ z, Δ₁ z.1 * Δ₂ z.1 / η_r.1 z.1 ∂P₀|) =
        |r| * ‖∫ z, Δ₁ z.1 * Δ₂ z.1 / η_r.1 z.1 ∂P₀‖ := by
      rw [Real.norm_eq_abs]; field_simp [abs_ne_zero.mpr hr_ne]
    rw [hcancel]; exact mul_le_mul_of_nonneg_left hint_norm (abs_nonneg r)
  have hlim_rhs : Tendsto (fun t : ℝ ↦ |t| * C) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ |t| * C) (𝓝 0) (𝓝 (|(0 : ℝ)| * C)) :=
      (continuous_abs.mul continuous_const).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hlim_rhs

end AIPWNeymanOrthogonality

section CrossFittedDML

variable {𝒵 ℬ I : Type*}

/-- Linear score $\varphi(z; \theta, \eta) := \varphi_a(z; \eta)\theta + \varphi_b(z; \eta) \in
\mathbb{R}^I$ for double/debiased machine learning. -/
def linearScore [Fintype I] (φ_a : 𝒵 → ℬ → Matrix I I ℝ) (φ_b : 𝒵 → ℬ → I → ℝ)
    (z : 𝒵) (θ : I → ℝ) (η : ℬ) : I → ℝ := φ_a z η *ᵥ θ + φ_b z η

/-- Definitional equality for `MeasureTheory.linearScore`. -/
theorem linearScore_def [Fintype I] (φ_a : 𝒵 → ℬ → Matrix I I ℝ) (φ_b : 𝒵 → ℬ → I → ℝ)
    (z : 𝒵) (θ : I → ℝ) (η : ℬ) : linearScore φ_a φ_b z θ η = φ_a z η *ᵥ θ + φ_b z η := rfl

/-- Coordinate evaluation of `linearScore`. -/
@[simp, grind =]
theorem linearScore_apply [Fintype I] (φ_a : 𝒵 → ℬ → Matrix I I ℝ) (φ_b : 𝒵 → ℬ → I → ℝ)
    (z : 𝒵) (θ : I → ℝ) (η : ℬ) (i : I) :
    linearScore φ_a φ_b z θ η i = (φ_a z η *ᵥ θ) i + φ_b z η i := rfl

/-- Cross-fitted empirical Jacobian $\hat{J}_n := n^{-1} \sum_{i=0}^{n-1}
\varphi_a(Z_i; \hat{\eta}_{\kappa(i)})$. -/
noncomputable def crossFittedJacobian {n K : ℕ} (φ_a : 𝒵 → ℬ → Matrix I I ℝ)
    (Z : Fin n → 𝒵) (κ : Fin n → Fin K) (η_hat : Fin K → ℬ) : Matrix I I ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, φ_a (Z i) (η_hat (κ i))

/-- Definitional equality for `MeasureTheory.crossFittedJacobian`. -/
theorem crossFittedJacobian_def {n K : ℕ} (φ_a : 𝒵 → ℬ → Matrix I I ℝ)
    (Z : Fin n → 𝒵) (κ : Fin n → Fin K) (η_hat : Fin K → ℬ) :
    crossFittedJacobian φ_a Z κ η_hat = (n : ℝ)⁻¹ • ∑ i : Fin n, φ_a (Z i) (η_hat (κ i)) := rfl

/-- Cross-fitted linear DML estimator
$\hat{\theta}_n^{\mathrm{DML}} := -\hat{J}_n^{-1}(n^{-1} \sum_{i=0}^{n-1}
\varphi_b(Z_i; \hat{\eta}_{\kappa(i)}))$ when $\hat{J}_n$ is invertible, and $0$ otherwise. -/
noncomputable def crossFittedDMLEstimator [Fintype I] [DecidableEq I] {n K : ℕ}
    (φ_a : 𝒵 → ℬ → Matrix I I ℝ) (φ_b : 𝒵 → ℬ → I → ℝ)
    (Z : Fin n → 𝒵) (κ : Fin n → Fin K) (η_hat : Fin K → ℬ) : I → ℝ := by
  classical
  exact if IsUnit (crossFittedJacobian φ_a Z κ η_hat) then
    -((crossFittedJacobian φ_a Z κ η_hat)⁻¹ *ᵥ
      ((n : ℝ)⁻¹ • ∑ i : Fin n, φ_b (Z i) (η_hat (κ i))))
  else 0

/-- Definitional characterization of `MeasureTheory.crossFittedDMLEstimator`. -/
theorem crossFittedDMLEstimator_def [Fintype I] [DecidableEq I] {n K : ℕ}
    (φ_a : 𝒵 → ℬ → Matrix I I ℝ) (φ_b : 𝒵 → ℬ → I → ℝ)
    (Z : Fin n → 𝒵) (κ : Fin n → Fin K) (η_hat : Fin K → ℬ) :
    crossFittedDMLEstimator φ_a φ_b Z κ η_hat =
      have := Classical.propDecidable (IsUnit (crossFittedJacobian φ_a Z κ η_hat))
      if IsUnit (crossFittedJacobian φ_a Z κ η_hat) then
        -((crossFittedJacobian φ_a Z κ η_hat)⁻¹ *ᵥ
          ((n : ℝ)⁻¹ • ∑ i : Fin n, φ_b (Z i) (η_hat (κ i))))
      else 0 := rfl

/-- Evaluation of `crossFittedDMLEstimator` when the cross-fitted Jacobian is invertible. -/
theorem crossFittedDMLEstimator_of_isUnit [Fintype I] [DecidableEq I] {n K : ℕ}
    {φ_a : 𝒵 → ℬ → Matrix I I ℝ} {φ_b : 𝒵 → ℬ → I → ℝ}
    {Z : Fin n → 𝒵} {κ : Fin n → Fin K} {η_hat : Fin K → ℬ}
    (hJ : IsUnit (crossFittedJacobian φ_a Z κ η_hat)) :
    crossFittedDMLEstimator φ_a φ_b Z κ η_hat =
      -((crossFittedJacobian φ_a Z κ η_hat)⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i : Fin n, φ_b (Z i) (η_hat (κ i)))) := by
  classical
  simp [crossFittedDMLEstimator, hJ]

/-- Evaluation of `crossFittedDMLEstimator` when the cross-fitted Jacobian is singular. -/
theorem crossFittedDMLEstimator_of_not_isUnit [Fintype I] [DecidableEq I] {n K : ℕ}
    {φ_a : 𝒵 → ℬ → Matrix I I ℝ} {φ_b : 𝒵 → ℬ → I → ℝ}
    {Z : Fin n → 𝒵} {κ : Fin n → Fin K} {η_hat : Fin K → ℬ}
    (hJ : ¬ IsUnit (crossFittedJacobian φ_a Z κ η_hat)) :
    crossFittedDMLEstimator φ_a φ_b Z κ η_hat = 0 := by
  classical
  simp [crossFittedDMLEstimator, hJ]

/-- Exact finite-sample error linearization of the cross-fitted linear DML estimator whenever the
cross-fitted Jacobian $\hat{J}_n$ is invertible (valid for all $n \in \mathbb{N}$, in particular
every $n \ge 1$). -/
theorem crossFittedDMLEstimator_sub_eq [Fintype I] [DecidableEq I] {n K : ℕ}
    {φ_a : 𝒵 → ℬ → Matrix I I ℝ} {φ_b : 𝒵 → ℬ → I → ℝ}
    {Z : Fin n → 𝒵} {κ : Fin n → Fin K} {η_hat : Fin K → ℬ}
    (hJ : IsUnit (crossFittedJacobian φ_a Z κ η_hat)) (θ₀ : I → ℝ) :
    crossFittedDMLEstimator φ_a φ_b Z κ η_hat - θ₀ =
      -((crossFittedJacobian φ_a Z κ η_hat)⁻¹ *ᵥ
        ((n : ℝ)⁻¹ • ∑ i : Fin n, linearScore φ_a φ_b (Z i) θ₀ (η_hat (κ i)))) := by
  let J := crossFittedJacobian φ_a Z κ η_hat
  let b := (n : ℝ)⁻¹ • ∑ i : Fin n, φ_b (Z i) (η_hat (κ i))
  have hscore_sum :
      (n : ℝ)⁻¹ • ∑ i : Fin n, linearScore φ_a φ_b (Z i) θ₀ (η_hat (κ i)) = J *ᵥ θ₀ + b := by
    simp only [linearScore_def, Finset.sum_add_distrib, smul_add]
    dsimp only [J]; rw [crossFittedJacobian_def, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have hJ_inv : J⁻¹ *ᵥ (J *ᵥ θ₀) = θ₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp hJ),
      Matrix.one_mulVec]
  rw [crossFittedDMLEstimator_of_isUnit hJ, hscore_sum, Matrix.mulVec_add, hJ_inv]
  abel

/-- When $\varphi_a$ is identically the identity matrix and $n \ne 0$, the cross-fitted Jacobian
equals $1$. -/
@[simp]
theorem crossFittedJacobian_const_one [DecidableEq I] {n K : ℕ} (hn : n ≠ 0)
    (Z : Fin n → 𝒵) (κ : Fin n → Fin K) (η_hat : Fin K → ℬ) :
    crossFittedJacobian (fun _ _ ↦ (1 : Matrix I I ℝ)) Z κ η_hat = 1 := by
  rw [crossFittedJacobian_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ n (1 : Matrix I I ℝ), smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

/-- Active invertibility witness: when $\varphi_a \equiv 1$ and $n \ne 0$, `crossFittedJacobian`
is a unit in `Matrix I I ℝ`. -/
theorem isUnit_crossFittedJacobian_const_one [Fintype I] [DecidableEq I] {n K : ℕ} (hn : n ≠ 0)
    (Z : Fin n → 𝒵) (κ : Fin n → Fin K) (η_hat : Fin K → ℬ) :
    IsUnit (crossFittedJacobian (fun _ _ ↦ (1 : Matrix I I ℝ)) Z κ η_hat) := by
  rw [crossFittedJacobian_const_one hn]; exact isUnit_one

end CrossFittedDML

end

end MeasureTheory
