module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.TwoDimIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Algebra.BigOperators.Fin

/-!
# Global Finite-Dimensional Banach-Space $C^2$ Fréchet Itô Formulas

Basis-free multidimensional global $C^2$ Fréchet Itô calculus for continuous adapted
semimartingales valued in a finite-dimensional real normed space `E` and driven by a finite family
of independent filtered Brownian motions `hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`
on a raw filtration `ℱ` (with no right-continuity or null-completion hypotheses):

1. **Basis-free chain-rule local Brownian integrability and drift/pathwise integrability**:
   `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp_mul`,
   `ProbabilityTheory.integrableOn_frechet_ito_drift`, and
   `ProbabilityTheory.ae_continuousOn_frechet_ito_rhs`.
2. **Global `C²(E, ℝ)` Fréchet Itô formulas**:
   `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_frechet`,
   `ito_formula_contDiff_frechet_predictable`, and `ito_formula_contDiff_frechet_all_time`.

## Main declarations

* `ProbabilityTheory.locallyBrownianIntegrable_fderiv_comp_mul`,
  `ProbabilityTheory.integrableOn_frechet_ito_drift`,
  `ProbabilityTheory.ae_continuousOn_frechet_ito_rhs`.
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_frechet`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_frechet_predictable`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.ito_formula_contDiff_frechet_all_time`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Fréchet calculus, Taylor remainder, and local Brownian integrability -/

section FrechetCalculusAndLocalIntegrability

private lemma tendsto_finset_sum_real {ι κ : Type*} (s : Finset κ) {l : Filter ι}
    (f : κ → ι → ℝ) (g : κ → ℝ) (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun x ↦ ∑ k ∈ s, f k x) l (𝓝 (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private def coordCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (α : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  (e.coord α).toContinuousLinearMap

private lemma coordCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (α : Fin (Module.finrank ℝ E)) (x : E) :
    coordCLM e α x = e.coord α x := rfl

private lemma sum_coordCLM_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x : E) :
    ∑ α : Fin (Module.finrank ℝ E), coordCLM e α x • e α = x := by
  simpa only [coordCLM_apply, e.coord_apply] using e.sum_repr x

private lemma norm_sum_coordCLM_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (x : E) :
    ‖x‖ ^ 2 ≤ (∑ α : Fin (Module.finrank ℝ E), ‖e α‖ ^ 2) *
      ∑ α : Fin (Module.finrank ℝ E), (coordCLM e α x) ^ 2 := by
  have hx : x = ∑ α, coordCLM e α x • e α := (sum_coordCLM_smul e x).symm
  conv_lhs => rw [hx]
  have htri : ‖∑ α : Fin (Module.finrank ℝ E), coordCLM e α x • e α‖ ≤
      ∑ α : Fin (Module.finrank ℝ E), ‖e α‖ * |coordCLM e α x| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_comm])
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  simpa only [sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun α ↦ ‖e α‖) (fun α ↦ |coordCLM e α x|)

private lemma fderiv_two_basis_expand {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    A u v = ∑ α, ∑ β, A (e α) (e β) * (coordCLM e α u * coordCLM e β v) := by
  have hu : u = ∑ α, coordCLM e α u • e α := (sum_coordCLM_smul e u).symm
  have hv : v = ∑ β, coordCLM e β v • e β := (sum_coordCLM_smul e v).symm
  conv_lhs => rw [hu, hv]
  simp only [map_sum, map_smul, smul_eq_mul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

private lemma continuous_fderiv_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (fun x ↦ fderiv ℝ (fderiv ℝ F) x) :=
  ((hF.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous

private lemma second_order_lagrange_unit_local {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ∃ ξ ∈ Ioo (0 : ℝ) 1,
      f 1 - f 0 - deriv f 0 - (1 / 2) * deriv (deriv f) 0 =
        (1 / 2) * (deriv (deriv f) ξ - deriv (deriv f) 0) := by
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (zero_ne_one : (0 : ℝ) ≠ 1)
    (hf.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.uIcc 0 1))
  have htaylor : taylorWithinEval f 1 (Set.uIcc 0 1) 0 1 = f 0 + deriv f 0 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one,
      pow_one, one_smul, sub_zero, iteratedDerivWithin_one]
    rw [((hf.differentiable two_ne_zero) 0).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc zero_ne_one 0 left_mem_uIcc)]
  rw [htaylor] at hrem
  change f 1 - (f 0 + deriv f 0) =
    iteratedDeriv 2 f ξ * (1 - 0) ^ 2 / ↑(2 : ℕ).factorial at hrem
  rw [iteratedDeriv_succ, iteratedDeriv_one, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num,
    sub_zero, one_pow, mul_one] at hrem
  rw [uIoo_of_lt zero_lt_one] at hξ
  exact ⟨ξ, hξ, by linarith⟩

private lemma frechet_second_order_taylor_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {R ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ x' ∈ Metric.closedBall (0 : E) R,
      ‖x' - x‖ ≤ δ →
      |F x' - F x - fderiv ℝ F x (x' - x) -
        (1 / 2) * fderiv ℝ (fderiv ℝ F) x (x' - x) (x' - x)| ≤ ε * ‖x' - x‖ ^ 2 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcont2 := ((hF.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous
      hcont2.continuousOn) (2 * ε) (by positivity)
  refine ⟨δ, hδ, fun x hx x' hx' hdx ↦ ?_⟩
  rcases eq_or_ne x x' with rfl | hne
  · simp
  let v : E := x' - x
  let γ : ℝ → E := fun θ ↦ x + θ • v
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ_deriv (θ : ℝ) : HasDerivAt γ v θ := by
    simpa only [one_smul] using ((hasDerivAt_id' θ).smul_const v).const_add x
  let φ : ℝ → ℝ := fun θ ↦ F (γ θ)
  have hφ_cd : ContDiff ℝ 2 φ := hF.comp hγ_cd
  have hφ_d1 (θ : ℝ) : deriv φ θ = fderiv ℝ F (γ θ) v :=
    (((hF.differentiable two_ne_zero) (γ θ)).hasFDerivAt.comp_hasDerivAt θ
      (hγ_deriv θ)).deriv
  have hφ_d2 (θ : ℝ) : deriv (deriv φ) θ = fderiv ℝ (fderiv ℝ F) (γ θ) v v := by
    have heq : deriv φ = fun t ↦ ContinuousLinearMap.apply ℝ ℝ v (fderiv ℝ F (γ t)) := by
      ext t; exact hφ_d1 t
    rw [heq]
    have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ F) (γ θ) :=
      (hF.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero (γ θ)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt θ
      (hd_fderiv.hasFDerivAt.comp_hasDerivAt θ (hγ_deriv θ))).deriv
  obtain ⟨ξ, hξ, hrem⟩ := second_order_lagrange_unit_local hφ_cd
  rw [hφ_d1 0, hφ_d2 0, hφ_d2 ξ] at hrem
  have hγ1 : γ 1 = x' := by simp [γ, v]
  have hγ0 : γ 0 = x := by simp [γ]
  dsimp only [φ] at hrem
  rw [hγ1, hγ0] at hrem
  have hγξ_mem : γ ξ ∈ Metric.closedBall (0 : E) R := by
    have hconv := (convex_closedBall (0 : E) R) hx hx'
      (sub_nonneg.mpr hξ.2.le) hξ.1.le (sub_add_cancel 1 ξ)
    have heq : γ ξ = (1 - ξ) • x + ξ • x' := by dsimp [γ, v]; module
    rw [heq]; exact hconv
  have hdist : dist (γ ξ) x ≤ δ := by
    rw [dist_eq_norm]
    calc ‖γ ξ - x‖ = ‖ξ • v‖ := by simp [γ]
      _ = |ξ| * ‖v‖ := norm_smul ξ v
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [hξ.1], hξ.2.le⟩) (norm_nonneg v)
      _ = ‖x' - x‖ := one_mul _
      _ ≤ δ := hdx
  have hnorm_diff : ‖fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x‖ ≤ 2 * ε :=
    by simpa only [dist_eq_norm] using hosc (γ ξ) hγξ_mem x hx hdist
  have hbound : |fderiv ℝ (fderiv ℝ F) (γ ξ) v v - fderiv ℝ (fderiv ℝ F) x v v| ≤
      2 * ε * ‖v‖ ^ 2 := by
    change ‖(fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x) v v‖ ≤ _
    refine (ContinuousLinearMap.le_opNorm₂ _ v v).trans ?_
    calc ‖fderiv ℝ (fderiv ℝ F) (γ ξ) - fderiv ℝ (fderiv ℝ F) x‖ * ‖v‖ * ‖v‖
        ≤ (2 * ε) * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg v)) (norm_nonneg v)
      _ = 2 * ε * ‖v‖ ^ 2 := by ring
  rw [hrem, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  nlinarith

private lemma locallyBrownianIntegrable_finset_sum {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset ι) (H : ι → ℝ≥0 → Ω → ℝ)
    (hH : ∀ a ∈ s, LocallyBrownianIntegrable ℱ P (H a)) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ a ∈ s, H a t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun t ω ↦ ∑ a ∈ (∅ : Finset ι), H a t ω) = fun _ _ ↦ (0 : ℝ) by ext; simp]
    exact (locallyBrownianIntegrable_const_iff (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
      stronglyMeasurable_const
  | @insert a s ha ih =>
    have heq : (fun t ω ↦ ∑ b ∈ insert a s, H b t ω) =
        H a + fun t ω ↦ ∑ b ∈ s, H b t ω := by
      ext t ω; simp only [Pi.add_apply, Finset.sum_insert ha]
    rw [heq]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hH b (Finset.mem_insert_of_mem hb))

namespace ProbabilityTheory

/-- Basis-free chain-rule local Brownian integrability for `fderiv ℝ F` of a global
`C²(E, ℝ)` function `F` on a finite-dimensional real normed space `E` and raw filtration `ℱ`. -/
theorem locallyBrownianIntegrable_fderiv_comp_mul {Ω E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X σ : ℝ≥0 → Ω → E} {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ L : E →L[ℝ] ℝ, LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ s ω))) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := Module.finBasis ℝ E
  have hpredX := isStronglyPredictable_predictableLeftSample fun t ↦ (hX_ad t).stronglyMeasurable
  have heq : (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (σ s ω)) =
      fun s ω ↦ ∑ α : Fin (Module.finrank ℝ E),
        fderiv ℝ F (predictableLeftSample X s ω) (e α) * coordCLM e α (σ s ω) := by
    ext s ω
    conv_lhs => rw [← sum_coordCLM_smul e (σ s ω)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [heq]
  refine locallyBrownianIntegrable_finset_sum Finset.univ _ fun α _ ↦ ?_
  have hg_cont : Continuous (fun x : E ↦ fderiv ℝ F x (e α)) :=
    (hF.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hg_pred : IsStronglyPredictable ℱ
      (fun s ω ↦ fderiv ℝ F (predictableLeftSample X s ω) (e α)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hg_cont.stronglyMeasurable.comp_measurable hpredX.measurable
  refine (hσ (coordCLM e α)).mul_continuous_predictable hg_pred (hX_cont.mono fun ω hcX ↦ ?_)
  exact (hg_cont.comp hcX).congr fun s ↦ by
    dsimp only [Function.comp_apply]; rw [predictableLeftSample_eq_of_continuous hcX s]

/-- Pathwise Lebesgue integrability of the first- and second-order Fréchet Itô drift terms on
`Iic t` for a continuous finite-dimensional path `x`, integrable drift `b`, and $L^2((0, t])$
diffusion channels `σ`. -/
theorem integrableOn_frechet_ito_drift {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {x b : ℝ≥0 → E} {σ : ι → ℝ≥0 → E} {t : ℝ≥0}
    (hDF : ContinuousOn (fun s ↦ fderiv ℝ F (x s)) (Icc 0 t))
    (hD2F : ContinuousOn (fun s ↦ fderiv ℝ (fderiv ℝ F) (x s)) (Icc 0 t))
    (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ : ∀ (i : ι) (L : E →L[ℝ] ℝ), MemLp (fun s ↦ L (σ i s)) 2 (nnvolume.restrict (Ioc 0 t))) :
    IntegrableOn (fun s ↦ fderiv ℝ F (x s) (b s)) (Iic t) nnvolume ∧
      IntegrableOn (fun s ↦ (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (x s) (σ i s) (σ i s))
        (Iic t) nnvolume := by
  let e := Module.finBasis ℝ E
  have h1 : IntegrableOn (fun s ↦ fderiv ℝ F (x s) (b s)) (Iic t) nnvolume := by
    have heq : (fun s ↦ fderiv ℝ F (x s) (b s)) =
        fun s ↦ ∑ α : Fin (Module.finrank ℝ E),
          fderiv ℝ F (x s) (e α) * coordCLM e α (b s) := by
      ext s
      conv_lhs => rw [← sum_coordCLM_smul e (b s)]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [heq]
    refine integrable_finsetSum _ fun α _ ↦ ?_
    have hg : ContinuousOn (fun s ↦ fderiv ℝ F (x s) (e α)) (Icc 0 t) :=
      hDF.clm_apply continuousOn_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hL : IntegrableOn (fun s ↦ coordCLM e α (b s)) (Iic t) nnvolume :=
      (coordCLM e α).integrable_comp hb
    exact (hL.norm.const_mul C).mono'
      (((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic).mul
        hL.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  have h2 : IntegrableOn (fun s ↦ (1 / 2) * ∑ i, fderiv ℝ (fderiv ℝ F) (x s) (σ i s) (σ i s))
      (Iic t) nnvolume := by
    have heq : (fun s ↦ (1 / 2) * ∑ i, fderiv ℝ (fderiv ℝ F) (x s) (σ i s) (σ i s)) =
        fun s ↦ ∑ i, ∑ α, ∑ β, (1 / 2) *
          fderiv ℝ (fderiv ℝ F) (x s) (e α) (e β) *
          (coordCLM e α (σ i s) * coordCLM e β (σ i s)) := by
      ext s; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_two_basis_expand e (fderiv ℝ (fderiv ℝ F) (x s)) (σ i s) (σ i s), Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun β _ ↦ by ring
    rw [heq]
    refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun α _ ↦
      integrable_finsetSum _ fun β _ ↦ ?_
    have hg : ContinuousOn (fun s ↦ fderiv ℝ (fderiv ℝ F) (x s) (e α) (e β)) (Icc 0 t) :=
      (hD2F.clm_apply continuousOn_const).clm_apply continuousOn_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hmul_int : IntegrableOn (fun s ↦ coordCLM e α (σ i s) * coordCLM e β (σ i s))
        (Iic t) nnvolume :=
      (integrableOn_Iic_iff_Ioc t).mpr
        ((hσ i (coordCLM e α)).integrable_mul (hσ i (coordCLM e β)))
    exact (hmul_int.norm.const_mul ((1 / 2 : ℝ) * C)).mono'
      (((aestronglyMeasurable_const.mul
          ((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic))).mul
        hmul_int.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (by positivity))
          (abs_nonneg _))
  exact ⟨h1, h2⟩

/-- Almost-sure pathwise continuity on `Icc 0 T` of the sum of a continuous local martingale
term and an indefinite `Iic t` Lebesgue integral. -/
theorem ae_continuousOn_frechet_ito_rhs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ M t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [hMc, hd] with ω hcM hdω
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcM.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

end ProbabilityTheory

end FrechetCalculusAndLocalIntegrability

/-! ### Section 2: Global `C²(E, ℝ)` Fréchet Itô formulas -/

section GlobalFrechetIto

private lemma exists_joint_localizing_stopping_finset {κ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} (s : Finset κ)
    (H : κ → ℝ≥0 → Ω → ℝ) (hH : ∀ k ∈ s, LocallyBrownianIntegrable ℱ P (H k)) :
    ∃ ν : ℕ → Ω → WithTop ℝ≥0, (∀ R, IsStoppingTime ℱ (ν R)) ∧ Monotone ν ∧
      (∀ u : ℝ≥0, ∀ᵐ ω ∂P, ∃ R, (u : WithTop ℝ≥0) < ν R ω) ∧
      ∀ k ∈ s, ∀ R, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ ν R ω then H k t ω else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ ↦ (⊤ : WithTop ℝ≥0), fun _ i ↦ by simp,
      fun _ _ _ _ ↦ le_rfl, fun u ↦ .of_forall fun _ ↦ ⟨0, WithTop.coe_lt_top u⟩,
      fun _ hk ↦ absurd hk (notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨ν, hν_st, hν_mono, hν_ev, hν_bi⟩ :=
      ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)
    obtain ⟨τ, hτ_loc, hτ_mono, -, hτ_bi⟩ :=
      (hH a (Finset.mem_insert_self a s)).exists_isLocalizingSequence_brownianIntegrable
    refine ⟨fun R ↦ τ R ⊓ ν R, fun R ↦ (hτ_loc.isStoppingTime R).min (hν_st R),
      fun _ _ hle ω ↦ inf_le_inf (hτ_mono hle ω) (hν_mono hle ω), fun u ↦ ?_,
      fun k hk R ↦ ?_⟩
    · filter_upwards [hτ_loc.tendsto_top, hν_ev u] with _ htop ⟨R₁, hR₁⟩
      obtain ⟨R₂, hR₂⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top u))).exists
      refine ⟨max R₁ R₂, lt_inf_iff.mpr ⟨hR₂.trans_le (hτ_mono (le_max_right _ _) _),
        hR₁.trans_le (hν_mono (le_max_left _ _) _)⟩⟩
    · rcases Finset.mem_insert.mp hk with rfl | hks
      · rw [show (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (τ R ⊓ ν R) ω then H k t ω else 0) =
            fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ ν R ω then
              (if (t : WithTop ℝ≥0) ≤ τ R ω then H k t ω else 0) else 0 by
          ext t ω; dsimp only [Pi.inf_apply]; split_ifs <;> grind]
        exact (hτ_bi R).ite_le (hν_st R)
      · rw [show (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (τ R ⊓ ν R) ω then H k t ω else 0) =
            fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ R ω then
              (if (t : WithTop ℝ≥0) ≤ ν R ω then H k t ω else 0) else 0 by
          ext t ω; dsimp only [Pi.inf_apply]; split_ifs <;> grind]
        exact (hν_bi k hks R).ite_le (hτ_loc.isStoppingTime R)

private lemma localItoIntegral_finset_sum_indist {κ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset κ) (H : κ → ℝ≥0 → Ω → ℝ)
    (hH : ∀ k ∈ s, LocallyBrownianIntegrable ℱ P (H k)) :
    hW.localItoIntegral (fun t ω ↦ ∑ k ∈ s, H k t ω) ≡ᵐ[P]
      fun t ω ↦ ∑ k ∈ s, hW.localItoIntegral (H k) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun t ω ↦ ∑ k ∈ (∅ : Finset κ), H k t ω) = 0 by ext; simp]
    rw [show (fun t ω ↦ ∑ k ∈ (∅ : Finset κ), hW.localItoIntegral (H k) t ω) = 0 by ext; simp]
    exact hW.localItoIntegral_zero_indist hc
  | @insert a s ha ih =>
    have hsum : (fun t ω ↦ ∑ k ∈ insert a s, H k t ω) =
        H a + fun t ω ↦ ∑ k ∈ s, H k t ω := by
      ext t ω; simp only [Pi.add_apply, Finset.sum_insert ha]
    rw [hsum]
    have hrest : LocallyBrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) :=
      locallyBrownianIntegrable_finset_sum s H fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)
    filter_upwards [hW.localItoIntegral_add_indist hc (hH a (Finset.mem_insert_self a s)) hrest,
      ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)] with ω hadd hih t
    dsimp only [Pi.add_apply] at hadd
    rw [hadd, hih t, Finset.sum_insert ha]

private lemma indepMultiIto_add_indist {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {σ₁ σ₂ : ι → ℝ≥0 → Ω → ℝ}
    (hσ₁ : ∀ i, BrownianIntegrable ℱ P (σ₁ i)) (hσ₂ : ∀ i, BrownianIntegrable ℱ P (σ₂ i)) :
    indepMultiIto hB (fun i t ω ↦ σ₁ i t ω + σ₂ i t ω) ≡ᵐ[P]
      fun t ω ↦ indepMultiIto hB σ₁ t ω + indepMultiIto hB σ₂ t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_add_indist (hc i) (hσ₁ i) (hσ₂ i)]
    with ω hω t
  simp only [indepMultiIto_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

private lemma indepMultiIto_sub_indist {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {σ₁ σ₂ : ι → ℝ≥0 → Ω → ℝ}
    (hσ₁ : ∀ i, BrownianIntegrable ℱ P (σ₁ i)) (hσ₂ : ∀ i, BrownianIntegrable ℱ P (σ₂ i)) :
    indepMultiIto hB (fun i t ω ↦ σ₁ i t ω - σ₂ i t ω) ≡ᵐ[P]
      fun t ω ↦ indepMultiIto hB σ₁ t ω - indepMultiIto hB σ₂ t ω := by
  filter_upwards [ae_all_iff.mpr fun i ↦
    (hB.coord_isFilteredPreBrownianReal i).itoIntegral_sub_indist (hc i) (hσ₁ i) (hσ₂ i)]
    with ω hω t
  simp only [indepMultiIto_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hω i t

private lemma hasPathwiseQuadVarAlong_semimartingale_family {d : ℕ}
    {X M b : Fin d → ℝ≥0 → ℝ}
    {V : Fin d → StieltjesFunction ℝ} {Vp Vm : Fin d → Fin d → StieltjesFunction ℝ}
    {t : ℝ≥0} {N : ℕ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hb : ∀ α, IntegrableOn (b α) (Iic t) nnvolume)
    (hX_eq : ∀ α, ∀ s ≤ t, X α s = X α 0 + M α s + ∫ u in Iic s, b α u ∂nnvolume)
    (hqv : ∀ α, HasPathwiseQuadVarAlong (fun r ↦ M α r.toNNReal) (V α) 0 (t : ℝ) atTop τ)
    (hqvP : ∀ α β, HasPathwiseQuadVarAlong (fun r ↦ M α r.toNNReal + M β r.toNNReal)
      (Vp α β) 0 (t : ℝ) atTop τ)
    (hqvM : ∀ α β, HasPathwiseQuadVarAlong (fun r ↦ M α r.toNNReal - M β r.toNNReal)
      (Vm α β) 0 (t : ℝ) atTop τ) :
    (∀ α, HasPathwiseQuadVarAlong (fun r ↦ X α r.toNNReal) (V α) 0 (t : ℝ) atTop τ) ∧
      (∀ α β, HasPathwiseQuadVarAlong (fun r ↦ X α r.toNNReal + X β r.toNNReal)
        (Vp α β) 0 (t : ℝ) atTop τ) ∧
      (∀ α β, HasPathwiseQuadVarAlong (fun r ↦ X α r.toNNReal - X β r.toNNReal)
        (Vm α β) 0 (t : ℝ) atTop τ) := by
  have hb_ioc (α : Fin d) := (integrableOn_Iic_iff_Ioc t).mp (hb α)
  have hA (α : Fin d) := continuousOn_and_bv_real_integral (X α 0) (hb_ioc α)
  have hXr (α : Fin d) (r : ℝ) (hr : r ∈ Icc 0 (t : ℝ)) :
      X α r.toNNReal =
        M α r.toNNReal + (X α 0 + ∫ u in Ioc 0 (min r.toNNReal t), b α u ∂nnvolume) := by
    have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
    rw [hX_eq α r.toNNReal hr_le, min_eq_left hr_le, integral_Iic_eq_Ioc]; ring
  refine ⟨fun α ↦ hasPathwiseQuadVarAlong_congr_Icc
      ((hqv α).add_of_boundedVariationOn t.coe_nonneg (hA α).1 (hA α).2)
      fun r hr ↦ (hXr α r hr).symm,
    fun α β ↦ ?_, fun α β ↦ ?_⟩
  · have hA_add := continuousOn_and_bv_real_integral (X α 0 + X β 0) ((hb_ioc α).add (hb_ioc β))
    refine hasPathwiseQuadVarAlong_congr_Icc
      ((hqvP α β).add_of_boundedVariationOn t.coe_nonneg hA_add.1 hA_add.2) fun r hr ↦ ?_
    have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only [Pi.add_apply]
    rw [hXr α r hr, hXr β r hr, min_eq_left hr_le,
      integral_add ((hb_ioc α).mono_set (Ioc_subset_Ioc_right hr_le))
        ((hb_ioc β).mono_set (Ioc_subset_Ioc_right hr_le))]
    ring
  · have hA_sub := continuousOn_and_bv_real_integral (X α 0 - X β 0) ((hb_ioc α).sub (hb_ioc β))
    refine hasPathwiseQuadVarAlong_congr_Icc
      ((hqvM α β).add_of_boundedVariationOn t.coe_nonneg hA_sub.1 hA_sub.2) fun r hr ↦ ?_
    have hr_le := Real.toNNReal_le_iff_le_coe.mpr hr.2
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [hXr α r hr, hXr β r hr, min_eq_left hr_le,
      integral_sub ((hb_ioc α).mono_set (Ioc_subset_Ioc_right hr_le))
        ((hb_ioc β).mono_set (Ioc_subset_Ioc_right hr_le))]
    ring

private lemma exists_strictMono_ae_quadVar_family {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {d : ℕ} (σ : Fin d → ι → ℝ≥0 → Ω → ℝ)
    (hσ : ∀ α i, BrownianIntegrable ℱ P (σ α i))
    {T : ℝ≥0} {N : ℕ → ℕ} {grid : ∀ m : ℕ, Fin (N m + 1) → ℝ≥0}
    (hgrid : ∀ m, IsGridPartition T (grid m))
    (hmesh : Tendsto (fun m ↦ (partitionMesh (grid m) : ℝ)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P,
      ∃ (hg : ∀ (α : Fin d) (S : ℝ≥0),
          IntegrableOn (fun s ↦ ∑ i, (σ α i s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hgP : ∀ (α β : Fin d) (S : ℝ≥0),
          IntegrableOn (fun s ↦ ∑ i, (σ α i s ω + σ β i s ω) ^ 2) (Ioc 0 S) nnvolume)
        (hgM : ∀ (α β : Fin d) (S : ℝ≥0),
          IntegrableOn (fun s ↦ ∑ i, (σ α i s ω - σ β i s ω) ^ 2) (Ioc 0 S) nnvolume),
        (∀ α, HasPathwiseQuadVarAlong
          (fun r ↦ indepMultiIto hB (σ α) r.toNNReal ω)
          (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg α))
          0 T atTop (fun m k ↦ (grid (φ m) k : ℝ))) ∧
        (∀ α β, HasPathwiseQuadVarAlong
          (fun r ↦ indepMultiIto hB (σ α) r.toNNReal ω + indepMultiIto hB (σ β) r.toNNReal ω)
          (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hgP α β))
          0 T atTop (fun m k ↦ (grid (φ m) k : ℝ))) ∧
        (∀ α β, HasPathwiseQuadVarAlong
          (fun r ↦ indepMultiIto hB (σ α) r.toNNReal ω - indepMultiIto hB (σ β) r.toNNReal ω)
          (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hgM α β))
          0 T atTop (fun m k ↦ (grid (φ m) k : ℝ))) := by
  have := hB.isProbabilityMeasure
  let σP (α β : Fin d) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := σ α i s ω + σ β i s ω
  let σM (α β : Fin d) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ := σ α i s ω - σ β i s ω
  have hσP (α β : Fin d) (i : ι) : BrownianIntegrable ℱ P (σP α β i) :=
    (hσ α i).add (hσ β i)
  have hσM (α β : Fin d) (i : ι) : BrownianIntegrable ℱ P (σM α β i) :=
    (hσ α i).sub (hσ β i)
  let proc : Fin d ⊕ (Bool × Fin d × Fin d) → ι → ℝ≥0 → Ω → ℝ
    | Sum.inl α => σ α
    | Sum.inr (true, α, β) => σP α β
    | Sum.inr (false, α, β) => σM α β
  have hproc (k : Fin d ⊕ (Bool × Fin d × Fin d)) (i : ι) : BrownianIntegrable ℱ P (proc k i) := by
    rcases k with α | ⟨b, α, β⟩
    · exact hσ α i
    · cases b <;> [exact hσM α β i; exact hσP α β i]
  have hsq_proc (k : Fin d ⊕ (Bool × Fin d × Fin d)) :
      ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ ∑ i, (proc k i s ω) ^ 2) (Ioc 0 S) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hproc k i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω S
    exact integrable_finsetSum _ fun i _ ↦ hω i S
  have hQ_ae (k : Fin d ⊕ (Bool × Fin d × Fin d)) (u : ℝ≥0) :
      multiItoQuadVar (proc k) u =ᵐ[P]
        fun ω ↦ ∫ s in Ioc 0 u, (∑ i, (proc k i s ω) ^ 2) ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hproc k i).locallyBrownianIntegrable.ae_integrableOn_sq] with ω hω
    simp only [multiItoQuadVar_apply, itoQuadVar_apply]
    exact (integral_finsetSum _ fun i _ ↦ hω i u).symm
  let Q_rat := {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)}
  let f : (Fin d ⊕ (Bool × Fin d × Fin d)) × (Unit ⊕ Q_rat) → ℕ → Ω → ℝ := fun ⟨k, tq⟩ m ω ↦
    let u : ℝ≥0 := match tq with | Sum.inl () => T | Sum.inr q => ⟨q.1, q.2.1⟩
    covariationSum (fun s ↦ indepMultiIto hB (proc k) s ω)
      (fun s ↦ indepMultiIto hB (proc k) s ω) (fun i ↦ min (grid m i) u)
  let lim : (Fin d ⊕ (Bool × Fin d × Fin d)) × (Unit ⊕ Q_rat) → Ω → ℝ := fun ⟨k, tq⟩ ω ↦
    let u : ℝ≥0 := match tq with | Sum.inl () => T | Sum.inr q => ⟨q.1, q.2.1⟩
    ∫ s in Ioc 0 u, (∑ i, (proc k i s ω) ^ 2) ∂nnvolume
  have hmesh_min (u : ℝ≥0) :
      Tendsto (fun m ↦ (partitionMesh (fun i ↦ min (grid m i) u) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
      (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hgrid m).monotone u)) hmesh
  obtain ⟨φ, hφ, hae_cov⟩ := exists_strictMono_ae_forall_countable (f := f) (g := lim)
    fun ⟨k, tq⟩ ↦ by
      cases tq with
      | inl _ =>
        exact (hB.tendstoInMeasure_covariationSum_indepMultiIto hcB (hproc k)
          (fun m ↦ isGridPartition_min le_rfl (hgrid m)) (hmesh_min T)).congr_right (hQ_ae k T)
      | inr q =>
        have hqT : (⟨q.1, q.2.1⟩ : ℝ≥0) ≤ T := NNReal.coe_le_coe.mp q.2.2
        exact (hB.tendstoInMeasure_covariationSum_indepMultiIto hcB (hproc k)
          (fun m ↦ isGridPartition_min hqT (hgrid m))
          (hmesh_min ⟨q.1, q.2.1⟩)).congr_right (hQ_ae k ⟨q.1, q.2.1⟩)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [ae_all_iff.mpr fun k ↦ hB.ae_continuous_indepMultiIto hcB (hproc k),
    ae_all_iff.mpr hsq_proc, hae_cov,
    ae_all_iff.mpr fun α ↦ ae_all_iff.mpr fun β ↦ indepMultiIto_add_indist hB hcB (hσ α) (hσ β),
    ae_all_iff.mpr fun α ↦ ae_all_iff.mpr fun β ↦ indepMultiIto_sub_indist hB hcB (hσ α) (hσ β)]
    with ω hcont hsq hcov hadd hsub
  have hqv_k (k : Fin d ⊕ (Bool × Fin d × Fin d)) :
      HasPathwiseQuadVarAlong (fun r ↦ indepMultiIto hB (proc k) r.toNNReal ω)
        (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hsq k))
        0 T atTop (fun m l ↦ (grid (φ m) l : ℝ)) := by
    refine hasPathwiseQuadVarAlong_of_clipped_covariationSum (hcont k)
      (continuous_densityStieltjes _ (hsq k)) (by simp) (fun m ↦ hgrid (φ m))
      (hmesh.comp hφ.tendsto_atTop) ?_ ?_
    · simpa only [f, lim, densityStieltjes_apply, Real.toNNReal_coe] using hcov (k, Sum.inl ())
    · intro q hq
      have hq_nn : (⟨q, hq.1⟩ : ℝ≥0) = (q : ℝ).toNNReal := by ext; simp [hq.1]
      simpa only [f, lim, hq_nn, densityStieltjes_apply] using hcov (k, Sum.inr ⟨q, hq⟩)
  refine ⟨fun α ↦ hsq (Sum.inl α), fun α β ↦ hsq (Sum.inr (true, α, β)),
    fun α β ↦ hsq (Sum.inr (false, α, β)), fun α ↦ hqv_k (Sum.inl α),
    fun α β ↦ hasPathwiseQuadVarAlong_congr_Icc (hqv_k (Sum.inr (true, α, β)))
      (fun r _ ↦ hadd α β r.toNNReal),
    fun α β ↦ hasPathwiseQuadVarAlong_congr_Icc (hqv_k (Sum.inr (false, α, β)))
      (fun r _ ↦ hsub α β r.toNNReal)⟩

private lemma pathwise_ito_frechet_stopped_identity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) {t : ℝ≥0}
    {x b : ℝ≥0 → E} {σ σR : ι → ℝ≥0 → E} {m : Fin (Module.finrank ℝ E) → ℝ≥0 → ℝ}
    {I_sum : ℝ} (N : ℕ → ℕ)
    (hmesh : Tendsto (fun k ↦ (partitionMesh (uniformNNRealGrid t (N k)) : ℝ)) atTop (𝓝 0))
    (hcX : Continuous x) (hb : IntegrableOn b (Iic t) nnvolume)
    (hσ_mem : ∀ i α, MemLp (fun s ↦ coordCLM (Module.finBasis ℝ E) α (σ i s))
      2 (nnvolume.restrict (Ioc 0 t)))
    (hσ_eq : ∀ i, ∀ s ∈ Ioc 0 t, σR i s = σ i s)
    (hx_eq : ∀ α, ∀ s ≤ t, coordCLM (Module.finBasis ℝ E) α (x s) =
      coordCLM (Module.finBasis ℝ E) α (x 0) + m α s +
      ∫ u in Iic s, coordCLM (Module.finBasis ℝ E) α (b u) ∂nnvolume)
    (hg : ∀ α (S : ℝ≥0), IntegrableOn (fun s ↦ ∑ i, (coordCLM (Module.finBasis ℝ E) α
      (σR i s)) ^ 2) (Ioc 0 S) nnvolume)
    (hgP : ∀ α β (S : ℝ≥0), IntegrableOn (fun s ↦ ∑ i, (coordCLM (Module.finBasis ℝ E) α
      (σR i s) + coordCLM (Module.finBasis ℝ E) β (σR i s)) ^ 2) (Ioc 0 S) nnvolume)
    (hgM : ∀ α β (S : ℝ≥0), IntegrableOn (fun s ↦ ∑ i, (coordCLM (Module.finBasis ℝ E) α
      (σR i s) - coordCLM (Module.finBasis ℝ E) β (σR i s)) ^ 2) (Ioc 0 S) nnvolume)
    (hqv : ∀ α, HasPathwiseQuadVarAlong (fun r ↦ m α r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg α))
      0 (t : ℝ) atTop (fun k l ↦ (uniformNNRealGrid t (N k) l : ℝ)))
    (hqvP : ∀ α β, HasPathwiseQuadVarAlong (fun r ↦ m α r.toNNReal + m β r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hgP α β))
      0 (t : ℝ) atTop (fun k l ↦ (uniformNNRealGrid t (N k) l : ℝ)))
    (hqvM : ∀ α β, HasPathwiseQuadVarAlong (fun r ↦ m α r.toNNReal - m β r.toNNReal)
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hgM α β))
      0 (t : ℝ) atTop (fun k l ↦ (uniformNNRealGrid t (N k) l : ℝ)))
    (hS : Tendsto (fun k ↦ ∑ α : Fin (Module.finrank ℝ E),
      leftItoSum (fun r ↦ fderiv ℝ F (x r.toNNReal) (Module.finBasis ℝ E α))
        (fun r ↦ coordCLM (Module.finBasis ℝ E) α (x r.toNNReal))
        (fun l ↦ (uniformNNRealGrid t (N k) l : ℝ)))
      atTop (𝓝 (I_sum + ∫ s in Iic t, fderiv ℝ F (x s) (b s) ∂nnvolume))) :
    F (x t) - F (x 0) = I_sum + ∫ s in Iic t, (fderiv ℝ F (x s) (b s) +
      (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (x s) (σ i s) (σ i s)) ∂nnvolume := by
  classical
  let e := Module.finBasis ℝ E
  let τ (k : ℕ) (l : Fin (2 ^ (N k) + 1)) : ℝ := (uniformNNRealGrid t (N k) l : ℝ)
  have hπ (k : ℕ) := isGridPartition_uniformNNRealGrid t (N k)
  have hτ_mono (k : ℕ) : Monotone (τ k) := fun _ _ hij ↦ NNReal.coe_le_coe.mpr ((hπ k).monotone hij)
  have hτ_zero (k : ℕ) : τ k 0 = 0 := by simp [τ]
  have hτ_last (k : ℕ) : τ k (Fin.last (2 ^ (N k))) = (t : ℝ) := by simp [τ]
  have hτ_mem (k : ℕ) (j : Fin (2 ^ (N k) + 1)) : τ k j ∈ Icc 0 (t : ℝ) :=
    ⟨hτ_zero k ▸ hτ_mono k (Fin.zero_le j), hτ_last k ▸ hτ_mono k (Fin.le_last j)⟩
  let x_c (α : Fin (Module.finrank ℝ E)) (s : ℝ≥0) : ℝ := coordCLM e α (x s)
  obtain ⟨hqv_x, hqv_xP, hqv_xM⟩ := hasPathwiseQuadVarAlong_semimartingale_family
    (fun α ↦ (coordCLM e α).integrable_comp hb) hx_eq hqv hqvP hqvM
  have htot (α : Fin (Module.finrank ℝ E)) : Tendsto
      (fun k ↦ covariationSum (fun r ↦ x_c α r.toNNReal) (fun r ↦ x_c α r.toNNReal) (τ k))
      atTop
      (𝓝 (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg α) t)) := by
    have h := (hqv_x α).tendsto_covariationSum_self t.coe_nonneg
    simp only [densityStieltjes_apply, Real.toNNReal_zero, Set.Ioc_self, setIntegral_empty,
      sub_zero] at h
    simpa only [densityStieltjes_apply, Real.toNNReal_coe] using h
  have hcross (α β : Fin (Module.finrank ℝ E)) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 (t : ℝ))) :
      Tendsto (fun k ↦ ∑ l : Fin (2 ^ (N k)), h (τ k l.castSucc) *
        ((x_c α (τ k l.succ).toNNReal - x_c α (τ k l.castSucc).toNNReal) *
          (x_c β (τ k l.succ).toNNReal - x_c β (τ k l.castSucc).toNNReal))) atTop
      (𝓝 (∫ s in Iic t, h (s : ℝ) * ∑ i : ι,
        coordCLM e α (σ i s) * coordCLM e β (σ i s) ∂nnvolume)) := by
    have hP_lim := (hasPathwiseQuadVarAlong_iff.mp (hqv_xP α β)).2.2.2.2 h hh
    have hM_lim := (hasPathwiseQuadVarAlong_iff.mp (hqv_xM α β)).2.2.2.2 h hh
    rw [setIntegral_densityStieltjes_eq _ (hgP α β) t hh] at hP_lim
    rw [setIntegral_densityStieltjes_eq _ (hgM α β) t hh] at hM_lim
    have hdiff := (hP_lim.sub hM_lim).div_const 4
    have hlim_eq : ((∫ s in Ioc 0 t, h (s : ℝ) * ∑ i, (coordCLM e α (σR i s) +
        coordCLM e β (σR i s)) ^ 2 ∂nnvolume) -
        ∫ s in Ioc 0 t, h (s : ℝ) * ∑ i, (coordCLM e α (σR i s) -
          coordCLM e β (σR i s)) ^ 2 ∂nnvolume) / 4 =
        ∫ s in Iic t, h (s : ℝ) * ∑ i, coordCLM e α (σ i s) * coordCLM e β (σ i s) ∂nnvolume := by
      have hI_P : IntegrableOn (fun (s : ℝ≥0) ↦ h (s : ℝ) * ∑ i, (coordCLM e α (σR i s) +
          coordCLM e β (σR i s)) ^ 2) (Ioc 0 t) nnvolume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
        have hsq := hgP α β t
        refine (hsq.norm.const_mul C).mono'
          (((hh.comp NNReal.continuous_coe.continuousOn fun s (hs : s ∈ Ioc 0 t) ↦
            ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hs.2⟩).aestronglyMeasurable
              measurableSet_Ioc).mul hsq.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using
            hC (s : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hs.2⟩)
          (abs_nonneg _)
      have hI_M : IntegrableOn (fun (s : ℝ≥0) ↦ h (s : ℝ) * ∑ i, (coordCLM e α (σR i s) -
          coordCLM e β (σR i s)) ^ 2) (Ioc 0 t) nnvolume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
        have hsq := hgM α β t
        refine (hsq.norm.const_mul C).mono'
          (((hh.comp NNReal.continuous_coe.continuousOn fun s (hs : s ∈ Ioc 0 t) ↦
            ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hs.2⟩).aestronglyMeasurable
              measurableSet_Ioc).mul hsq.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using
            hC (s : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hs.2⟩)
          (abs_nonneg _)
      rw [← integral_sub hI_P hI_M, ← integral_div, integral_Iic_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp only [hσ_eq _ s hs, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlim_eq] at hdiff
    refine hdiff.congr fun k ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  let hD2F_cont := continuous_fderiv_two hF
  let x_real (r : ℝ) : E := x r.toNNReal
  have hx_real_cont : Continuous x_real := hcX.comp continuous_real_toNNReal
  let h_coef (α β : Fin (Module.finrank ℝ E)) (r : ℝ) : ℝ :=
    fderiv ℝ (fderiv ℝ F) (x_real r) (e α) (e β)
  have hh_cont (α β : Fin (Module.finrank ℝ E)) : ContinuousOn (h_coef α β) (Icc 0 (t : ℝ)) :=
    ((hD2F_cont.comp hx_real_cont).clm_apply continuous_const).clm_apply continuous_const
      |>.continuousOn
  have hsecond_lim : Tendsto (fun k ↦ ∑ l : Fin (2 ^ (N k)),
      fderiv ℝ (fderiv ℝ F) (x (τ k l.castSucc).toNNReal)
        (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal)
        (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal)) atTop
      (𝓝 (∫ s in Iic t, ∑ i : ι, fderiv ℝ (fderiv ℝ F) (x s) (σ i s) (σ i s) ∂nnvolume)) := by
    have hsum_eq (k : ℕ) : (∑ l : Fin (2 ^ (N k)),
        fderiv ℝ (fderiv ℝ F) (x (τ k l.castSucc).toNNReal)
          (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal)
          (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal)) =
        ∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E), ∑ l : Fin (2 ^ (N k)),
          h_coef α β (τ k l.castSucc) *
            ((x_c α (τ k l.succ).toNNReal - x_c α (τ k l.castSucc).toNNReal) *
              (x_c β (τ k l.succ).toNNReal - x_c β (τ k l.castSucc).toNNReal)) := by
      have heq_in : ∀ l : Fin (2 ^ (N k)),
          fderiv ℝ (fderiv ℝ F) (x (τ k l.castSucc).toNNReal)
            (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal)
            (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal) =
          ∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E),
            h_coef α β (τ k l.castSucc) *
              ((x_c α (τ k l.succ).toNNReal - x_c α (τ k l.castSucc).toNNReal) *
                (x_c β (τ k l.succ).toNNReal - x_c β (τ k l.castSucc).toNNReal)) := fun l ↦ by
        rw [fderiv_two_basis_expand e]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
          simp only [h_coef, x_real, x_c, map_sub]
      simp_rw [heq_in]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
    have hsum_lim : Tendsto (fun k ↦ ∑ α : Fin (Module.finrank ℝ E),
        ∑ β : Fin (Module.finrank ℝ E), ∑ l : Fin (2 ^ (N k)),
          h_coef α β (τ k l.castSucc) *
            ((x_c α (τ k l.succ).toNNReal - x_c α (τ k l.castSucc).toNNReal) *
              (x_c β (τ k l.succ).toNNReal - x_c β (τ k l.castSucc).toNNReal))) atTop
        (𝓝 (∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E),
          ∫ s in Iic t, h_coef α β (s : ℝ) *
            ∑ i : ι, coordCLM e α (σ i s) * coordCLM e β (σ i s) ∂nnvolume)) :=
      tendsto_finset_sum_real Finset.univ _ _ fun α _ ↦
        tendsto_finset_sum_real Finset.univ _ _ fun β _ ↦ hcross α β (hh_cont α β)
    have hI_int (α β : Fin (Module.finrank ℝ E)) : IntegrableOn (fun (s : ℝ≥0) ↦
        h_coef α β (s : ℝ) * ∑ i : ι, coordCLM e α (σ i s) * coordCLM e β (σ i s))
        (Iic t) nnvolume := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hh_cont α β)
      have hsum_s : IntegrableOn (fun (s : ℝ≥0) ↦ ∑ i : ι,
          coordCLM e α (σ i s) * coordCLM e β (σ i s)) (Iic t) nnvolume :=
        integrable_finsetSum _ fun i _ ↦
          (integrableOn_Iic_iff_Ioc t).mpr ((hσ_mem i α).integrable_mul (hσ_mem i β))
      exact (hsum_s.norm.const_mul C).mono'
        (((hh_cont α β).comp NNReal.continuous_coe.continuousOn fun s hs ↦
          ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hs⟩).aestronglyMeasurable
            measurableSet_Iic |>.mul hsum_s.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using
              hC (s : ℝ) ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hs⟩)
            (abs_nonneg _))
    have hrhs_eq : (∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E),
        ∫ s in Iic t, h_coef α β (s : ℝ) *
          ∑ i : ι, coordCLM e α (σ i s) * coordCLM e β (σ i s) ∂nnvolume) =
        ∫ s in Iic t, ∑ i : ι, fderiv ℝ (fderiv ℝ F) (x s) (σ i s) (σ i s) ∂nnvolume := by
      simp_rw [← integral_finsetSum _ fun _ _ ↦ hI_int _ _]
      rw [← integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ hI_int α β]
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      have hcomm : (∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E),
          h_coef α β (s : ℝ) * ∑ i : ι, coordCLM e α (σ i s) * coordCLM e β (σ i s)) =
          ∑ i : ι, ∑ α : Fin (Module.finrank ℝ E), ∑ β : Fin (Module.finrank ℝ E),
            h_coef α β (s : ℝ) * (coordCLM e α (σ i s) * coordCLM e β (σ i s)) := by
        simp_rw [Finset.mul_sum]
        trans ∑ α : Fin (Module.finrank ℝ E), ∑ i : ι, ∑ β : Fin (Module.finrank ℝ E),
            h_coef α β (s : ℝ) * (coordCLM e α (σ i s) * coordCLM e β (σ i s))
        · exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_two_basis_expand e (fderiv ℝ (fderiv ℝ F) (x s)) (σ i s) (σ i s)]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
      simp [h_coef, x_real]
    rw [hrhs_eq] at hsum_lim
    exact hsum_lim.congr fun k ↦ (hsum_eq k).symm
  let Ce : ℝ := ∑ α : Fin (Module.finrank ℝ E), ‖e α‖ ^ 2
  let Rem (k : ℕ) : ℝ := ∑ l : Fin (2 ^ (N k)),
    (F (x (τ k l.succ).toNNReal) - F (x (τ k l.castSucc).toNNReal) -
      fderiv ℝ F (x (τ k l.castSucc).toNNReal)
        (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal) -
      (1 / 2) * fderiv ℝ (fderiv ℝ F) (x (τ k l.castSucc).toNNReal)
        (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal)
        (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal))
  have hRem_zero : Tendsto Rem atTop (𝓝 0) := by
    obtain ⟨Cx, hCx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_real_cont.continuousOn
    let L : ℝ := Ce * ∑ α : Fin (Module.finrank ℝ E),
      (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg α) t + 1) + 1
    have hL_pos : 0 < L := by
      have hCe : 0 ≤ Ce := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hV : 0 ≤ ∑ α : Fin (Module.finrank ℝ E),
          (densityStieltjes (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg α) t + 1) :=
        Finset.sum_nonneg fun α _ ↦ by
          have : 0 ≤ densityStieltjes
              (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg α) t := by
            simp only [densityStieltjes_apply, Real.toNNReal_coe]
            exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          linarith
      linarith [mul_nonneg hCe hV]
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η_F, hη_F, hrem⟩ := frechet_second_order_taylor_bound hF
      (R := Cx) (ε := ε / (2 * L)) (div_pos hε (by positivity))
    obtain ⟨η_X, hη_X, hosc_X⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hx_real_cont.continuousOn) η_F hη_F
    filter_upwards [hmesh.eventually (Iio_mem_nhds hη_X),
      eventually_all.mpr fun α : Fin (Module.finrank ℝ E) ↦
        (htot α).eventually (Iio_mem_nhds (lt_add_one _))]
      with k hk_mesh htot_k
    rw [Real.dist_eq, sub_zero]
    calc |Rem k|
        ≤ ∑ l : Fin (2 ^ (N k)), (ε / (2 * L)) *
            ‖x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal‖ ^ 2 := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          have hd_τ : dist (τ k l.succ) (τ k l.castSucc) ≤
              (partitionMesh (uniformNNRealGrid t (N k)) : ℝ) := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hτ_mono k (Fin.castSucc_le_succ l)))]
            exact coe_sub_coe_le_partitionMesh (hπ k).monotone l
          have hx0 : x_real (τ k l.castSucc) ∈ Metric.closedBall (0 : E) Cx := by
            simpa only [Metric.mem_closedBall, dist_zero_right] using
              hCx _ (hτ_mem k l.castSucc)
          have hx1 : x_real (τ k l.succ) ∈ Metric.closedBall (0 : E) Cx := by
            simpa only [Metric.mem_closedBall, dist_zero_right] using hCx _ (hτ_mem k l.succ)
          have hdx : ‖x_real (τ k l.succ) - x_real (τ k l.castSucc)‖ ≤ η_F := by
            simpa only [dist_eq_norm] using
              hosc_X _ (hτ_mem k l.succ) _ (hτ_mem k l.castSucc) (hd_τ.trans hk_mesh.le)
          exact hrem _ hx0 _ hx1 hdx
      _ ≤ ∑ l : Fin (2 ^ (N k)), (ε / (2 * L)) * (Ce * ∑ α : Fin (Module.finrank ℝ E),
            (x_c α (τ k l.succ).toNNReal - x_c α (τ k l.castSucc).toNNReal) ^ 2) := by
          refine Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left ?_ (div_nonneg hε.le (by positivity))
          simpa only [x_c, map_sub] using
            norm_sum_coordCLM_sq_le e (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal)
      _ = (ε / (2 * L)) * (Ce * ∑ α : Fin (Module.finrank ℝ E),
            covariationSum (fun r ↦ x_c α r.toNNReal) (fun r ↦ x_c α r.toNNReal) (τ k)) := by
          rw [← Finset.mul_sum]; refine congrArg ((ε / (2 * L)) * ·) ?_
          rw [← Finset.mul_sum]; refine congrArg (Ce * ·) ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [covariationSum_self]
      _ ≤ (ε / (2 * L)) * L := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hε.le (by positivity))
          have hCe : 0 ≤ Ce := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hsum_le : ∑ α : Fin (Module.finrank ℝ E),
              covariationSum (fun r ↦ x_c α r.toNNReal) (fun r ↦ x_c α r.toNNReal) (τ k) ≤
              ∑ α : Fin (Module.finrank ℝ E), (densityStieltjes
                (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hg α) t + 1) :=
            Finset.sum_le_sum fun α _ ↦ (htot_k α).le
          linarith [mul_le_mul_of_nonneg_left hsum_le hCe]
      _ < ε := by rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε
  have htel (k : ℕ) :
      (∑ α : Fin (Module.finrank ℝ E), leftItoSum (fun r ↦ fderiv ℝ F (x r.toNNReal) (e α))
        (fun r ↦ x_c α r.toNNReal) (τ k)) =
      F (x t) - F (x 0) - (1 / 2) * ∑ l : Fin (2 ^ (N k)),
        fderiv ℝ (fderiv ℝ F) (x (τ k l.castSucc).toNNReal)
          (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal)
          (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal) - Rem k := by
    have hsum_F : ∑ l : Fin (2 ^ (N k)),
        (F (x (τ k l.succ).toNNReal) - F (x (τ k l.castSucc).toNNReal)) =
        F (x t) - F (x 0) := by
      simpa only [hτ_last k, hτ_zero k, Real.toNNReal_coe, Real.toNNReal_zero] using
        Fin.sum_univ_succ_sub_castSucc (fun j : Fin (2 ^ (N k) + 1) ↦ F (x (τ k j).toNNReal))
    have hfirst : (∑ α : Fin (Module.finrank ℝ E),
        leftItoSum (fun r ↦ fderiv ℝ F (x r.toNNReal) (e α))
          (fun r ↦ x_c α r.toNNReal) (τ k)) =
        ∑ l : Fin (2 ^ (N k)), fderiv ℝ F (x (τ k l.castSucc).toNNReal)
          (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal) := by
      simp_rw [leftItoSum_def]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hrep :=
        (sum_coordCLM_smul e (x (τ k l.succ).toNNReal - x (τ k l.castSucc).toNNReal)).symm
      conv_rhs => rw [hrep]
      simp only [map_sum, map_smul, smul_eq_mul, x_c, map_sub]
      exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
    rw [hfirst, ← hsum_F]
    dsimp only [Rem]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hS_lim : Tendsto (fun k ↦ ∑ α : Fin (Module.finrank ℝ E),
      leftItoSum (fun r ↦ fderiv ℝ F (x r.toNNReal) (e α)) (fun r ↦ x_c α r.toNNReal) (τ k))
      atTop
      (𝓝 (F (x t) - F (x 0) - (1 / 2) * ∫ s in Iic t,
        ∑ i : ι, fderiv ℝ (fderiv ℝ F) (x s) (σ i s) (σ i s) ∂nnvolume)) := by
    simp_rw [htel]
    simpa only [sub_zero] using
      (tendsto_const_nhds.sub (hsecond_lim.const_mul (1 / 2))).sub hRem_zero
  have heq := tendsto_nhds_unique hS hS_lim
  obtain ⟨hI1, hI2⟩ := integrableOn_frechet_ito_drift
    ((hF.continuous_fderiv (by norm_num)).comp hcX).continuousOn
    ((hD2F_cont.comp hcX).continuousOn) hb fun i L ↦ by
      have hL : L = ∑ α : Fin (Module.finrank ℝ E), L (e α) • coordCLM e α := by
        ext v; conv_lhs => rw [← sum_coordCLM_smul e v]
        simp only [map_sum, map_smul, smul_eq_mul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply]
        exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
      have heq_f : (fun s ↦ L (σ i s)) =
          fun s ↦ ∑ α : Fin (Module.finrank ℝ E), L (e α) * coordCLM e α (σ i s) := by
        ext s; conv_lhs => rw [hL]
        simp [smul_eq_mul]
      rw [heq_f]
      exact memLp_finsetSum _ fun α _ ↦ (hσ_mem i α).const_mul _
  rw [integral_add hI1 hI2, show ∫ s in Iic t, (1 / 2) *
      ∑ i : ι, fderiv ℝ (fderiv ℝ F) (x s) (σ i s) (σ i s) ∂nnvolume =
      (1 / 2) * ∫ s in Iic t, ∑ i : ι, fderiv ℝ (fderiv ℝ F) (x s) (σ i s) (σ i s) ∂nnvolume by
    exact integral_const_mul _ _]
  linarith

private lemma ito_formula_contDiff_frechet_fixed_time
    {ι Ω E : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0)
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ (i : ι) (L : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic t) nnvolume)
    (hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t, L (X s ω) = L (X 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun u ω' ↦ L (σ i u ω')) s ω +
      ∫ u in Iic s, L (b u ω) ∂nnvolume) :
    (fun ω ↦ F (X t ω) - F (X 0 ω)) =ᵐ[P] fun ω ↦
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let e := Module.finBasis ℝ E
  have hDF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hpredX := isStronglyPredictable_predictableLeftSample fun s ↦ (hX_ad s).stronglyMeasurable
  have hG_cont (α : Fin (Module.finrank ℝ E)) : Continuous (fun x : E ↦ fderiv ℝ F x (e α)) :=
    hDF_cont.clm_apply continuous_const
  have hS_α (α : Fin (Module.finrank ℝ E)) : TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        fderiv ℝ F (X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω) (e α) *
          (coordCLM e α (X ((((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω) -
            coordCLM e α (X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω)))
      atTop
      (fun ω ↦ multiLocalItoIntegral hB (fun i s ω' ↦
          predictableLeftSample (fun u ω'' ↦ fderiv ℝ F (X u ω'') (e α)) s ω' *
            coordCLM e α (σ i s ω')) t ω +
        ∫ s in Iic t, fderiv ℝ F (X s ω) (e α) * coordCLM e α (b s ω) ∂nnvolume) :=
    hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hcB
      (G := fun s ω ↦ fderiv ℝ F (X s ω) (e α))
      (fun s ↦ (hG_cont α).measurable.comp (hX_ad s))
      (hX_cont.mono fun _ hcω ↦ (hG_cont α).comp hcω)
      (fun s ↦ (coordCLM e α).continuous.measurable.comp (hX_ad s))
      (fun i ↦ hσ i (coordCLM e α))
      (hb.mono fun _ hbω ↦ (coordCLM e α).integrable_comp hbω)
      ((hX (coordCLM e α)).mono fun _ hω s hs ↦ by
        simpa only [Function.comp_apply, multiLocalItoIntegral_apply] using hω s hs)
  have hS_sum := tendstoInMeasure_finset_sum_real Finset.univ fun α _ ↦ hS_α α
  have hcongr_α (α : Fin (Module.finrank ℝ E)) (i : ι) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ predictableLeftSample (fun u ω'' ↦ fderiv ℝ F (X u ω'') (e α)) s ω' *
          coordCLM e α (σ i s ω')) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (e α) *
          coordCLM e α (σ i s ω')) := by
    have h1 := (hσ i (coordCLM e α)).mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample (X := fun u ω ↦ fderiv ℝ F (X u ω) (e α))
        fun u ↦ ((hG_cont α).measurable.comp (hX_ad u)).stronglyMeasurable)
      (hX_cont.mono fun _ hcω ↦ ((hG_cont α).comp hcω).congr fun s ↦ by
        dsimp only [Function.comp_apply]
        exact (predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ fderiv ℝ F (X u ω') (e α))
          ((hG_cont α).comp hcω) s).symm)
    have h2 : IsStronglyPredictable ℱ (fun s ω' ↦
        fderiv ℝ F (predictableLeftSample X s ω') (e α) * coordCLM e α (σ i s ω')) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((hG_cont α).stronglyMeasurable.comp_measurable hpredX.measurable).mul
        (hσ i (coordCLM e α)).isStronglyPredictable
    exact (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i) h1 h2
      fun _ ↦ hX_cont.mono fun _ hcω ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous (X := fun u ω' ↦ fderiv ℝ F (X u ω') (e α))
          ((hG_cont α).comp hcω) s, predictableLeftSample_eq_of_continuous hcω s]
  have hsum_i_ae (i : ι) :
      (∑ α : Fin (Module.finrank ℝ E), (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (e α) *
          coordCLM e α (σ i s ω')) t) =ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t := by
    have hloc_α (α : Fin (Module.finrank ℝ E)) : LocallyBrownianIntegrable ℱ P (fun s ω' ↦
        fderiv ℝ F (predictableLeftSample X s ω') (e α) * coordCLM e α (σ i s ω')) := by
      have hp : IsStronglyPredictable ℱ
          (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (e α)) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact (hG_cont α).stronglyMeasurable.comp_measurable hpredX.measurable
      exact (hσ i (coordCLM e α)).mul_continuous_predictable hp (hX_cont.mono fun _ hcω ↦
        ((hG_cont α).comp hcω).congr fun s ↦ by
          dsimp only [Function.comp_apply]; rw [predictableLeftSample_eq_of_continuous hcω s])
    have heq_sum := (localItoIntegral_finset_sum_indist (hB.coord_isFilteredPreBrownianReal i)
      (hcB i) Finset.univ (fun α s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (e α) *
        coordCLM e α (σ i s ω')) (fun α _ ↦ hloc_α α)).ae_eq_eval t
    have hfn_eq : (fun s ω' ↦ ∑ α : Fin (Module.finrank ℝ E),
        fderiv ℝ F (predictableLeftSample X s ω') (e α) * coordCLM e α (σ i s ω')) =
        fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω') := by
      ext s ω'
      conv_rhs => rw [← sum_coordCLM_smul e (σ i s ω')]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [hfn_eq] at heq_sum
    filter_upwards [heq_sum] with ω hω
    simpa only [Finset.sum_apply] using hω.symm
  have hS : TendstoInMeasure P
      (fun m ω ↦ ∑ α : Fin (Module.finrank ℝ E), ∑ k ∈ Finset.range (2 ^ m),
        fderiv ℝ F (X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω) (e α) *
          (coordCLM e α (X ((((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω) -
            coordCLM e α (X (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω)))
      atTop
      (fun ω ↦ (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω) +
        ∫ s in Iic t, fderiv ℝ F (X s ω) (b s ω) ∂nnvolume) := by
    refine hS_sum.congr_right ?_
    filter_upwards [hX_cont, hb, ae_all_iff.mpr fun i ↦ hsum_i_ae i,
      ae_all_iff.mpr fun α ↦ ae_all_iff.mpr fun i ↦ (hcongr_α α i).ae_eq_eval t]
      with ω hcX hbω hsum_i hcongr
    have hdrift_sum : (∑ α : Fin (Module.finrank ℝ E), ∫ s in Iic t,
        fderiv ℝ F (X s ω) (e α) * coordCLM e α (b s ω) ∂nnvolume) =
        ∫ s in Iic t, fderiv ℝ F (X s ω) (b s ω) ∂nnvolume := by
      have hint_α (α : Fin (Module.finrank ℝ E)) : IntegrableOn (fun s ↦
          fderiv ℝ F (X s ω) (e α) * coordCLM e α (b s ω)) (Iic t) nnvolume := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          ((hG_cont α).comp hcX).continuousOn
        have hL := (coordCLM e α).integrable_comp hbω
        exact (hL.norm.const_mul C).mono'
          (((hG_cont α).comp hcX).aestronglyMeasurable.mul hL.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
      rw [← integral_finsetSum _ fun α _ ↦ hint_α α]
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      conv_rhs => rw [← sum_coordCLM_smul e (b s ω)]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    simp only [Finset.sum_add_distrib, multiLocalItoIntegral_apply, hdrift_sum]
    rw [Finset.sum_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc ∑ α : Fin (Module.finrank ℝ E), (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ predictableLeftSample (fun u ω'' ↦ fderiv ℝ F (X u ω'') (e α)) s ω' *
              coordCLM e α (σ i s ω')) t ω
        = ∑ α : Fin (Module.finrank ℝ E), (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (e α) *
              coordCLM e α (σ i s ω')) t ω := Finset.sum_congr rfl fun α _ ↦ hcongr α i
      _ = (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
            (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω := by
          simpa only [Finset.sum_apply] using hsum_i i
  obtain ⟨ν, hν_st, -, hν_ev, hσ_bi⟩ := exists_joint_localizing_stopping_finset Finset.univ
    (fun (p : ι × Fin (Module.finrank ℝ E)) s ω ↦ coordCLM e p.2 (σ p.1 s ω))
    fun p _ ↦ hσ p.1 (coordCLM e p.2)
  have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) < ν R ω →
      F (X t ω) - F (X 0 ω) =
        ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
          (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω +
        ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
    let σR_vec (i : ι) (s : ℝ≥0) (ω : Ω) : E :=
      if (s : WithTop ℝ≥0) ≤ ν R ω then σ i s ω else 0
    let σR_coord (α : Fin (Module.finrank ℝ E)) (i : ι) (s : ℝ≥0) (ω : Ω) : ℝ :=
      coordCLM (Module.finBasis ℝ E) α (σR_vec i s ω)
    have hσR_eq_fn (α : Fin (Module.finrank ℝ E)) (i : ι) :
        (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ ν R ω then coordCLM e α (σ i s ω) else 0) =
        σR_coord α i := by
      ext s ω; dsimp only [σR_coord, σR_vec, e]; split_ifs <;> simp
    have hσR_bi (α : Fin (Module.finrank ℝ E)) (i : ι) : BrownianIntegrable ℱ P (σR_coord α i) :=
      hσR_eq_fn α i ▸ hσ_bi (i, α) (Finset.mem_univ _) R
    obtain ⟨φ, hφ, hqv⟩ := exists_strictMono_ae_quadVar_family hB hcB σR_coord hσR_bi hπ hmesh
    obtain ⟨ψ, hψ, hS_ae⟩ := (hS.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hX_cont, hb, hqv, hS_ae,
      ae_all_iff.mpr fun α ↦ hX (coordCLM e α),
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun α ↦
        (hσ i (coordCLM e α)).ae_memLp,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun α ↦
        (hB.coord_isFilteredPreBrownianReal i).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
          (hcB i) (hσ i (coordCLM e α)) (hν_st R) (hσ_bi (i, α) (Finset.mem_univ _) R)]
      with ω hcX hbω ⟨hgω, hgPω, hgMω, hqvω, hqvPω, hqvMω⟩ hSω hXω hσ_lp hstop htν
    have hσ_mem_ω (i : ι) (α : Fin (Module.finrank ℝ E)) :
        MemLp (fun s ↦ coordCLM (Module.finBasis ℝ E) α (σ i s ω)) 2
          (nnvolume.restrict (Ioc 0 t)) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσ_lp i α t
    have hx_eq_ω (α : Fin (Module.finrank ℝ E)) (s : ℝ≥0) (hs : s ≤ t) :
        coordCLM (Module.finBasis ℝ E) α (X s ω) =
          coordCLM (Module.finBasis ℝ E) α (X 0 ω) + indepMultiIto hB (σR_coord α) s ω +
          ∫ u in Iic s, coordCLM (Module.finBasis ℝ E) α (b u ω) ∂nnvolume := by
      have h1 := hXω α s hs
      rw [h1]; congr 1; congr 1
      rw [indepMultiIto_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hst := hstop i α s
      rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hs).trans htν.le)] at hst
      rw [hst]
      congr 1; exact hσR_eq_fn α i
    refine pathwise_ito_frechet_stopped_identity hF (fun k ↦ φ (ψ k))
      ((hmesh.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop) hcX hbω hσ_mem_ω
      (fun i s hs ↦ ite_eq_left ((WithTop.coe_le_coe.mpr hs.2).trans htν.le))
      hx_eq_ω hgω hgPω hgMω
      (fun α ↦ hasPathwiseQuadVarAlong_comp_nat (hqvω α) hψ)
      (fun α β ↦ hasPathwiseQuadVarAlong_comp_nat (hqvPω α β) hψ)
      (fun α β ↦ hasPathwiseQuadVarAlong_comp_nat (hqvMω α β) hψ) ?_
    refine hSω.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [leftItoSum_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Real.toNNReal_coe, uniformNNRealGrid_apply, Fin.val_castSucc, Fin.val_succ, e]
  filter_upwards [hν_ev t, ae_all_iff.mpr hon_R] with _ ⟨R, hR⟩ hon
  exact hon R hR

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section GlobalIto

variable {ι Ω E : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- **Global `C²(E, ℝ)` Fréchet Itô formula** on a finite-dimensional real normed space `E` and
raw filtration `ℱ`: simultaneous `P`-almost-sure identity for all `t ≤ T`. -/
theorem ito_formula_contDiff_frechet
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ (i : ι) (L : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, L (X t ω) = L (X 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σ i s ω')) t ω +
      ∫ s in Iic t, L (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  have hG_loc (i : ι) :=
    locallyBrownianIntegrable_fderiv_comp_mul hF hX_ad hX_cont (hσ i)
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t ↦
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω) := by
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).ae_continuous_localItoIntegral
        (hcB i) (hG_loc i)] with ω hω
    exact continuous_finsetSum Finset.univ fun i _ ↦ hω i
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ fderiv ℝ F (X s ω) (b s ω) +
      (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω))
      (Iic T) nnvolume := by
    let e := Module.finBasis ℝ E
    filter_upwards [hX_cont, hb, ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun α ↦
        (hσ i (coordCLM e α)).ae_memLp] with ω hcX hbω hσ_lp
    obtain ⟨h1, h2⟩ := integrableOn_frechet_ito_drift
      ((hF.continuous_fderiv (by norm_num)).comp hcX).continuousOn
      ((continuous_fderiv_two hF).comp hcX).continuousOn hbω fun i L ↦ by
        have hL : L = ∑ α : Fin (Module.finrank ℝ E), L (e α) • coordCLM e α := by
          ext v; conv_lhs => rw [← sum_coordCLM_smul e v]
          simp only [map_sum, map_smul, smul_eq_mul, FunLike.coe_sum, FunLike.coe_smul,
            Finset.sum_apply, Pi.smul_apply]
          exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
        have heq_f : (fun s ↦ L (σ i s ω)) =
            fun s ↦ ∑ α : Fin (Module.finrank ℝ E), L (e α) * coordCLM e α (σ i s ω) := by
          ext s; conv_lhs => rw [hL]
          simp [smul_eq_mul]
        rw [heq_f]
        refine memLp_finsetSum _ fun α _ ↦ ?_
        have hlp' : MemLp (fun s ↦ coordCLM e α (σ i s ω)) 2 (nnvolume.restrict (Ioc 0 T)) := by
          simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hσ_lp i α T
        exact hlp'.const_mul _
    exact h1.add h2
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_formula_contDiff_frechet_fixed_time hB hcB hF t
    hX_ad hX_cont hσ (hb.mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (fun L ↦ (hX L).mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    (hX_cont.mono fun _ hcX ↦ ((hF.continuous.comp hcX).sub continuous_const).continuousOn)
    (ae_continuousOn_frechet_ito_rhs hMc hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiff_frechet` where `X` appears
directly inside each local Itô integral. -/
theorem ito_formula_contDiff_frechet_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ (i : ι) (L : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T, L (X t ω) = L (X 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σ i s ω')) t ω +
      ∫ s in Iic t, L (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (X s ω') (σ i s ω')) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hX_ad : Adapted ℱ X := fun t ↦ (hX_pred.stronglyAdapted t).measurable
  let e := Module.finBasis ℝ E
  have hDF_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hcongr (i : ι) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (X s ω') (σ i s ω')) := by
    have hp : IsStronglyPredictable ℱ (fun s ω ↦ fderiv ℝ F (X s ω) (σ i s ω)) := by
      have heq : (fun s ω ↦ fderiv ℝ F (X s ω) (σ i s ω)) =
          fun s ω ↦ ∑ α : Fin (Module.finrank ℝ E),
            fderiv ℝ F (X s ω) (e α) * coordCLM e α (σ i s ω) := by
        ext s ω
        conv_lhs => rw [← sum_coordCLM_smul e (σ i s ω)]
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      rw [heq]
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun α _ ↦
        (((hDF_cont.clm_apply continuous_const).stronglyMeasurable.comp_measurable
          hX_pred.measurable).mul (hσ i (coordCLM e α)).isStronglyPredictable)
    exact (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i)
      (locallyBrownianIntegrable_fderiv_comp_mul hF hX_ad hX_cont (hσ i)) hp
      fun _ ↦ hX_cont.mono fun _ hcω ↦ .of_forall fun s ↦ by
        rw [predictableLeftSample_eq_of_continuous hcω s]
  filter_upwards [hB.ito_formula_contDiff_frechet hcB hF hX_ad hX_cont hσ hb hX,
    ae_all_iff.mpr hcongr] with ω hito heq t ht
  have heq_sum : (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
      (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (X s ω') (σ i s ω')) t ω :=
    Finset.sum_congr rfl fun i _ ↦ heq i t
  rw [← heq_sum]; exact hito t ht

/-- Global all-time `C²(E, ℝ)` Fréchet Itô formula (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`). -/
theorem ito_formula_contDiff_frechet_all_time
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ (i : ι) (L : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ L (σ i s ω)))
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ L : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, L (X t ω) = L (X 0 ω) +
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ L (σ i s ω')) t ω +
      ∫ s in Iic t, L (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F (X t ω) - F (X 0 ω) =
      ∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω +
      ∫ s in Iic t, (fderiv ℝ F (X s ω) (b s ω) +
        (1 / 2) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦ hB.ito_formula_contDiff_frechet hcB hF (T := N)
      hX_ad hX_cont hσ (hb (N : ℝ≥0)) fun L ↦ (hX L).mono fun _ h t _ ↦ h t] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

end GlobalIto

end ProbabilityTheory.IsFilteredIndepPreBrownian

end GlobalFrechetIto

end
end
