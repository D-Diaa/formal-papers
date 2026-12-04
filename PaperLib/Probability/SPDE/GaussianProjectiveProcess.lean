module

public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Projective-Limit Centered Gaussian Processes and $L^2$ Closure

This module constructs centered Gaussian probability measures on product spaces `α → ℝ` from
arbitrary symmetric positive-semidefinite covariance kernels via `MeasureTheory.projectiveLimit`
and `ProbabilityTheory.multivariateGaussian`, proves finite-dimensional Gaussian marginals,
coordinate mean, covariance, second cross-moment, and fourth increment-moment identities, and
proves `L²`-limit closure of Gaussian laws in second-countable real normed spaces under standard
Lean axioms.
-/

public section

open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Topology

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### `L²`-Limit Closure of Gaussian Laws -/

/-- `L²`-limits of Gaussian random variables in a second-countable real normed space are
Gaussian. -/
theorem GaussianProjective.hasGaussianLaw_of_tendsto_L2 {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {X : ℕ → Ω → E} {Y : Ω → E}
    (hX : ∀ n, HasGaussianLaw (X n) P)
    (hY_meas : AEMeasurable Y P)
    (hY_mem : MemLp Y 2 P)
    (htend : Tendsto (fun n ↦ eLpNorm (fun ω ↦ X n ω - Y ω) 2 P) atTop (𝓝 0)) :
    HasGaussianLaw Y P := by
  rw [hasGaussianLaw_iff_charFunDual_map_eq hY_meas]
  intro L
  have hLX_meas : ∀ n, AEStronglyMeasurable (L ∘ X n) P := fun n ↦
    L.continuous.comp_aestronglyMeasurable (hX n).aemeasurable.aestronglyMeasurable
  have hLY_meas : AEStronglyMeasurable (L ∘ Y) P :=
    L.continuous.comp_aestronglyMeasurable hY_meas.aestronglyMeasurable
  have hLX_mem : ∀ n, MemLp (L ∘ X n) 2 P := fun n ↦ ((hX n).map L).memLp_two
  have hLY_mem : MemLp (L ∘ Y) 2 P := by
    change eLpNorm (L ∘ Y) 2 P < ∞
    calc eLpNorm (L ∘ Y) 2 P
        ≤ eLpNorm (fun ω ↦ ‖L‖ * ‖Y ω‖) 2 P :=
          eLpNorm_mono_ae hLY_meas (Filter.Eventually.of_forall fun ω ↦
            (L.le_opNorm (Y ω)).trans (le_abs_self _))
      _ = ENNReal.ofReal ‖L‖ * eLpNorm Y 2 P := by
          rw [show (fun ω ↦ ‖L‖ * ‖Y ω‖) = ‖L‖ • (fun ω ↦ ‖Y ω‖) from rfl,
            eLpNorm_const_smul, eLpNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg L)]
          exact hY_meas.aestronglyMeasurable
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY_mem
  have hL_diff : Tendsto (fun n ↦ eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P) atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun n ↦ ENNReal.ofReal ‖L‖ * eLpNorm (fun ω ↦ X n ω - Y ω) 2 P)
        atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a :=
        ENNReal.ofReal ‖L‖) htend (Or.inr ENNReal.ofReal_ne_top)
      simpa only [mul_zero] using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0 (fun _ ↦ bot_le)
      fun n ↦ ?_
    have hmeas_diff : AEStronglyMeasurable (fun ω ↦ L (X n ω - Y ω)) P :=
      L.continuous.comp_aestronglyMeasurable
        ((hX n).aemeasurable.aestronglyMeasurable.sub hY_meas.aestronglyMeasurable)
    calc eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P
        = eLpNorm (fun ω ↦ L (X n ω - Y ω)) 2 P := by simp_rw [← map_sub]
      _ ≤ eLpNorm (fun ω ↦ ‖L‖ * ‖X n ω - Y ω‖) 2 P :=
          eLpNorm_mono_ae hmeas_diff
            (Filter.Eventually.of_forall fun ω ↦ (L.le_opNorm _).trans (le_abs_self _))
      _ = ENNReal.ofReal ‖L‖ * eLpNorm (fun ω ↦ X n ω - Y ω) 2 P := by
          rw [show (fun ω ↦ ‖L‖ * ‖X n ω - Y ω‖) = ‖L‖ • (fun ω ↦ ‖X n ω - Y ω‖) from rfl,
            eLpNorm_const_smul, eLpNorm_norm, Real.eNorm_eq_ofReal (norm_nonneg L)]
          exact (hX n).aemeasurable.aestronglyMeasurable.sub hY_meas.aestronglyMeasurable
  have hL_L1 : Tendsto (fun n ↦ ∫ ω, ‖L (X n ω) - L (Y ω)‖ ∂P) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL_diff)
    have h12 : eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 1 P ≤
        eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P :=
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have hint : Integrable (fun ω ↦ L (X n ω) - L (Y ω)) P :=
      (hLX_mem n).integrable one_le_two |>.sub (hLY_mem.integrable one_le_two)
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hne : eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P ≠ ∞ :=
      ((hLX_mem n).sub hLY_mem).ne
    refine ENNReal.toReal_mono hne ?_
    rw [ofReal_integral_norm_eq_lintegral_eNorm hint]
    have hmeas1 : AEStronglyMeasurable (fun ω ↦ L (X n ω) - L (Y ω)) P :=
      (hLX_meas n).sub hLY_meas
    rw [← eLpNorm_one_eq_lintegral_eNorm hmeas1]
    exact h12
  have hmean : Tendsto (fun n ↦ P[L ∘ X n]) atTop (𝓝 P[L ∘ Y]) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL_L1
    rw [← integral_sub ((hLX_mem n).integrable one_le_two) (hLY_mem.integrable one_le_two)]
    exact norm_integral_le_integral_norm _
  have hsq : Tendsto (fun n ↦ ∫ ω, (L (X n ω)) ^ 2 ∂P) atTop (𝓝 (∫ ω, (L (Y ω)) ^ 2 ∂P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : ∀ n, ‖(∫ ω, (L (X n ω)) ^ 2 ∂P) - (∫ ω, (L (Y ω)) ^ 2 ∂P)‖ ≤
        (eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P).toReal *
          ((eLpNorm (L ∘ X n) 2 P).toReal + (eLpNorm (L ∘ Y) 2 P).toReal) := by
      intro n
      have hint1 : Integrable (fun ω ↦ (L (X n ω)) ^ 2) P := (hLX_mem n).integrable_sq
      have hint2 : Integrable (fun ω ↦ (L (Y ω)) ^ 2) P := hLY_mem.integrable_sq
      rw [← integral_sub hint1 hint2]
      have h2eq : ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) := by norm_num
      have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (h2eq.symm ▸ (hLX_mem n).sub hLY_mem) (h2eq.symm ▸ (hLX_mem n).add hLY_mem)
      have hL2_eq : ∀ (f : Ω → ℝ), MemLp f 2 P →
          (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) = (eLpNorm f 2 P).toReal := by
        intro f hf
        have h1 := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
        rw [h1, ENNReal.toReal_ofReal (by positivity)]
        simp [one_div]
      calc ‖∫ ω, ((L (X n ω)) ^ 2 - (L (Y ω)) ^ 2) ∂P‖
          ≤ ∫ ω, ‖(L (X n ω)) ^ 2 - (L (Y ω)) ^ 2‖ ∂P := norm_integral_le_integral_norm _
        _ = ∫ ω, ‖L (X n ω) - L (Y ω)‖ * ‖L (X n ω) + L (Y ω)‖ ∂P := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            dsimp only
            rw [← norm_mul]; congr 1; ring
        _ ≤ (eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P).toReal *
              (eLpNorm (fun ω ↦ L (X n ω) + L (Y ω)) 2 P).toReal := by
            rwa [hL2_eq _ ((hLX_mem n).sub hLY_mem), hL2_eq _ ((hLX_mem n).add hLY_mem)] at hcs
        _ ≤ _ := by
            gcongr
            have htri : eLpNorm (L ∘ X n + L ∘ Y) 2 P ≤
                eLpNorm (L ∘ X n) 2 P + eLpNorm (L ∘ Y) 2 P := eLpNorm_add_le one_le_two
            exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hLX_mem n).ne, hLY_mem.ne⟩)
              htri).trans_eq (ENNReal.toReal_add (hLX_mem n).ne hLY_mem.ne)
    have hnormX : Tendsto (fun n ↦ (eLpNorm (L ∘ X n) 2 P).toReal) atTop
        (𝓝 (eLpNorm (L ∘ Y) 2 P).toReal) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL_diff)
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      have hneX := (hLX_mem n).ne
      have hneY := hLY_mem.ne
      have hneD : eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P ≠ ∞ := ((hLX_mem n).sub hLY_mem).ne
      dsimp only [Function.comp_apply]
      constructor
      · have h1 : eLpNorm ((fun ω ↦ L (X n ω) - L (Y ω)) + L ∘ Y) 2 P ≤
            eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P + eLpNorm (L ∘ Y) 2 P :=
          eLpNorm_add_le one_le_two
        have h1' : eLpNorm (L ∘ X n) 2 P ≤
            eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P + eLpNorm (L ∘ Y) 2 P := by
          simpa [Pi.add_def, Function.comp_def, sub_add_cancel] using h1
        have h2' := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hneD, hneY⟩) h1').trans_eq
          (ENNReal.toReal_add hneD hneY)
        linarith
      · have h1 : eLpNorm ((fun ω ↦ L (Y ω) - L (X n ω)) + L ∘ X n) 2 P ≤
            eLpNorm (fun ω ↦ L (Y ω) - L (X n ω)) 2 P + eLpNorm (L ∘ X n) 2 P :=
          eLpNorm_add_le one_le_two
        have hneg : eLpNorm (fun ω ↦ L (Y ω) - L (X n ω)) 2 P =
            eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P := by
          have hfun : (fun ω ↦ L (Y ω) - L (X n ω)) = -(fun ω ↦ L (X n ω) - L (Y ω)) := by
            ext ω; simp [neg_sub]
          rw [hfun, eLpNorm_neg]
        have h1' : eLpNorm (L ∘ Y) 2 P ≤
            eLpNorm (fun ω ↦ L (X n ω) - L (Y ω)) 2 P + eLpNorm (L ∘ X n) 2 P := by
          simpa [Pi.add_def, Function.comp_def, sub_add_cancel, hneg] using h1
        have h2' := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hneD, hneX⟩) h1').trans_eq
          (ENNReal.toReal_add hneD hneX)
        linarith
    refine squeeze_zero (fun _ ↦ norm_nonneg _) h2 ?_
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL_diff
    simpa using h0.mul (hnormX.add tendsto_const_nhds)
  have hvar : Tendsto (fun n ↦ Var[L ∘ X n; P]) atTop (𝓝 Var[L ∘ Y; P]) := by
    have hX_var : ∀ n, Var[L ∘ X n; P] = (∫ ω, (L (X n ω)) ^ 2 ∂P) - P[L ∘ X n] ^ 2 := fun n ↦
      variance_eq_sub (hLX_mem n)
    have hY_var : Var[L ∘ Y; P] = (∫ ω, (L (Y ω)) ^ 2 ∂P) - P[L ∘ Y] ^ 2 :=
      variance_eq_sub hLY_mem
    simp_rw [hX_var, hY_var]
    exact hsq.sub (hmean.pow 2)
  have hcf_tend : Tendsto (fun n ↦ charFunDual (P.map (X n)) L) atTop
      (𝓝 (charFunDual (P.map Y) L)) := by
    have hrew_X : ∀ n, charFunDual (P.map (X n)) L =
        ∫ ω, Complex.exp ((L (X n ω) : ℂ) * Complex.I) ∂P := fun n ↦ by
      rw [charFunDual_apply, integral_map (hX n).aemeasurable (by fun_prop)]
    have hrew_Y : charFunDual (P.map Y) L =
        ∫ ω, Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P := by
      rw [charFunDual_apply, integral_map hY_meas (by fun_prop)]
    simp_rw [hrew_X, hrew_Y]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hL_L1
    have hint_exp : ∀ (f : Ω → ℝ), AEMeasurable f P →
        Integrable (fun ω ↦ Complex.exp ((f ω : ℂ) * Complex.I)) P := fun f hf ↦
      Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Complex.norm_exp_ofReal_mul_I])
    have hsub_int : (∫ ω, Complex.exp ((L (X n ω) : ℂ) * Complex.I) ∂P) -
        (∫ ω, Complex.exp ((L (Y ω) : ℂ) * Complex.I) ∂P) =
        ∫ ω, (Complex.exp ((L (X n ω) : ℂ) * Complex.I) -
          Complex.exp ((L (Y ω) : ℂ) * Complex.I)) ∂P :=
      (integral_sub (hint_exp (fun ω ↦ L (X n ω)) (hLX_meas n).aemeasurable)
        (hint_exp (fun ω ↦ L (Y ω)) hLY_meas.aemeasurable)).symm
    rw [hsub_int]
    calc ‖∫ ω, (Complex.exp ((L (X n ω) : ℂ) * Complex.I) -
            Complex.exp ((L (Y ω) : ℂ) * Complex.I)) ∂P‖
        ≤ ∫ ω, ‖Complex.exp ((L (X n ω) : ℂ) * Complex.I) -
            Complex.exp ((L (Y ω) : ℂ) * Complex.I)‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ‖L (X n ω) - L (Y ω)‖ ∂P := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hLX_mem n).integrable one_le_two |>.sub (hLY_mem.integrable one_le_two) |>.norm)
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          have hexp_lip : ∀ a b : ℝ,
              ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤
                |a - b| := by
            intro a b
            have hsq_le : ‖Complex.exp ((a : ℂ) * Complex.I) -
                Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 ≤ (a - b) ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_ofReal_mul_I,
                Complex.exp_ofReal_mul_I]
              simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
                add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
              have htrig : (Real.cos a - Real.cos b) * (Real.cos a - Real.cos b) +
                  (Real.sin a - Real.sin b) * (Real.sin a - Real.sin b) =
                  4 * Real.sin ((a - b) / 2) ^ 2 := by
                have h1 := Real.sin_sq_add_cos_sq a
                have h2 := Real.sin_sq_add_cos_sq b
                have h3 := Real.cos_sub a b
                have h4 := Real.cos_two_mul ((a - b) / 2)
                rw [show 2 * ((a - b) / 2) = a - b by ring] at h4
                have h5 := Real.sin_sq_add_cos_sq ((a - b) / 2)
                nlinarith
              rw [htrig]
              have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
              have hsin2 : Real.sin ((a - b) / 2) ^ 2 ≤ ((a - b) / 2) ^ 2 := by
                rw [← sq_abs (Real.sin _), ← sq_abs ((a - b) / 2)]
                exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
              linarith
            nlinarith [sq_abs (a - b), norm_nonneg
              (Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)),
              abs_nonneg (a - b)]
          simpa [Real.norm_eq_abs] using hexp_lip (L (X n ω)) (L (Y ω))
  have hrhs_tend : Tendsto (fun n ↦ Complex.exp (((P[L ∘ X n] : ℝ) : ℂ) * Complex.I -
      (Var[L ∘ X n; P] : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (((P[L ∘ Y] : ℝ) : ℂ) * Complex.I - (Var[L ∘ Y; P] : ℂ) / 2))) := by
    refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hmean).mul tendsto_const_nhds).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hvar).div_const 2)
  have heq : ∀ n, charFunDual (P.map (X n)) L =
      Complex.exp (((P[L ∘ X n] : ℝ) : ℂ) * Complex.I - (Var[L ∘ X n; P] : ℂ) / 2) := fun n ↦
    (hX n).charFunDual_map_eq L
  exact tendsto_nhds_unique (by simpa only [heq] using hcf_tend) hrhs_tend

/-! ### Projective-Limit Centered Gaussian Measure on `α → ℝ` -/

section ProjectiveGaussian

variable {α : Type*}

private def covMatrix (K : α → α → ℝ) (I : Finset α) : Matrix I I ℝ :=
  fun a b ↦ K a.1 b.1

private lemma covMatrix_posSemidef {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    (I : Finset α) : (covMatrix K I).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c ↦ ?_⟩
  · ext a b
    simp [Matrix.conjTranspose_apply, covMatrix, hK_symm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, covMatrix, Finset.mul_sum]
    have hrew : ∑ a : I, ∑ b : I, c a * (K a.1 b.1 * c b) =
        ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1 :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hrew]
    exact hK_psd I c

private noncomputable def gaussianFinsetMeasure (K : α → α → ℝ) (I : Finset α) :
    Measure (I → ℝ) := by
  classical
  exact (multivariateGaussian 0 (covMatrix K I)).map (MeasurableEquiv.toLp 2 (I → ℝ)).symm

private lemma isProbabilityMeasure_gaussianFinsetMeasure (K : α → α → ℝ) (I : Finset α) :
    IsProbabilityMeasure (gaussianFinsetMeasure K I) := by
  classical
  unfold gaussianFinsetMeasure
  refine ⟨?_⟩
  rw [Measure.map_apply (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma isProjectiveMeasureFamily_gaussianFinsetMeasure {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1) :
    IsProjectiveMeasureFamily (α := fun _ : α ↦ ℝ) (gaussianFinsetMeasure K) := by
  classical
  intro I J hJI
  unfold gaussianFinsetMeasure
  have hcomp : (Finset.restrict₂ (π := fun _ : α ↦ ℝ) hJI) ∘
      (MeasurableEquiv.toLp 2 (I → ℝ)).symm =
      (MeasurableEquiv.toLp 2 (J → ℝ)).symm ∘ (EuclideanSpace.restrict₂ hJI) := by
    ext x j; rfl
  symm
  rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : α ↦ ℝ) hJI)
    (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable, hcomp,
    ← Measure.map_map (MeasurableEquiv.toLp 2 (J → ℝ)).symm.measurable
      (EuclideanSpace.restrict₂ hJI).continuous.measurable]
  have hmp := measurePreserving_restrict₂_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ I)) (S := covMatrix K I) (covMatrix_posSemidef hK_symm hK_psd I) hJI
  have h0 : (EuclideanSpace.restrict₂ hJI) (0 : EuclideanSpace ℝ I) = 0 := map_zero _
  have hsub : (covMatrix K I).submatrix (fun i : J ↦ ⟨i.1, hJI i.2⟩) (fun i : J ↦ ⟨i.1, hJI i.2⟩) =
      covMatrix K J := by
    ext a b; rfl
  rw [h0, hsub] at hmp
  rw [hmp.map_eq]

/-- Projective-limit centered Gaussian probability measure on `α → ℝ` with covariance kernel `K`. -/
noncomputable def centeredGaussianProcessMeasure (K : α → α → ℝ)
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1) :
    Measure (α → ℝ) :=
  have : ∀ I : Finset α, IsFiniteMeasure (gaussianFinsetMeasure K I) := fun I ↦
    have := isProbabilityMeasure_gaussianFinsetMeasure K I
    inferInstance
  MeasureTheory.projectiveLimit (gaussianFinsetMeasure K)
    (isProjectiveMeasureFamily_gaussianFinsetMeasure hK_symm hK_psd)

/-- `centeredGaussianProcessMeasure K` is a probability measure on `α → ℝ`. -/
theorem isProbabilityMeasure_centeredGaussianProcessMeasure {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1) :
    IsProbabilityMeasure (centeredGaussianProcessMeasure K hK_symm hK_psd) := by
  have : ∀ I : Finset α, IsProbabilityMeasure (gaussianFinsetMeasure K I) :=
    isProbabilityMeasure_gaussianFinsetMeasure K
  unfold centeredGaussianProcessMeasure
  exact MeasureTheory.isProbabilityMeasure_projectiveLimit _

private lemma map_restrict_centeredGaussianProcessMeasure {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    (I : Finset α) :
    (centeredGaussianProcessMeasure K hK_symm hK_psd).map (Finset.restrict I) =
      gaussianFinsetMeasure K I := by
  have : ∀ J : Finset α, IsFiniteMeasure (gaussianFinsetMeasure K J) := fun J ↦
    have := isProbabilityMeasure_gaussianFinsetMeasure K J
    inferInstance
  unfold centeredGaussianProcessMeasure
  exact MeasureTheory.isProjectiveLimit_projectiveLimit
    (isProjectiveMeasureFamily_gaussianFinsetMeasure hK_symm hK_psd) I

/-- Finite coordinate restrictions of `centeredGaussianProcessMeasure` have a Gaussian law. -/
theorem hasGaussianLaw_restrict_centeredGaussianProcessMeasure {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    (I : Finset α) :
    HasGaussianLaw (fun ω : α → ℝ ↦ I.restrict ω)
      (centeredGaussianProcessMeasure K hK_symm hK_psd) := by
  classical
  let L : EuclideanSpace ℝ I →L[ℝ] (I → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (I → ℝ)).toLinearMap.toContinuousLinearMap
  have hlaw : (centeredGaussianProcessMeasure K hK_symm hK_psd).map (fun ω ↦ I.restrict ω) =
      (multivariateGaussian 0 (covMatrix K I)).map L := by
    rw [map_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I]
    unfold gaussianFinsetMeasure
    rfl
  have hG_id : HasGaussianLaw (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
      (multivariateGaussian 0 (covMatrix K I)) :=
    { aemeasurable := measurable_id.aemeasurable
      isGaussian_map := by rw [Measure.map_id]; exact isGaussian_multivariateGaussian }
  have hG_L : HasGaussianLaw L (multivariateGaussian 0 (covMatrix K I)) := hG_id.map L
  exact {
    aemeasurable := (Finset.measurable_restrict (X := fun _ : α ↦ ℝ) I).aemeasurable
    isGaussian_map := by rw [hlaw]; exact hG_L.isGaussian_map
  }

/-- Every coordinate evaluation under `centeredGaussianProcessMeasure` has mean `0`. -/
theorem integral_eval_centeredGaussianProcessMeasure {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    (a : α) :
    ∫ ω : α → ℝ, ω a ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) = 0 := by
  classical
  let I : Finset α := {a}
  let aI : I := ⟨a, Finset.mem_singleton_self a⟩
  have h1 : ∫ ω : α → ℝ, (fun v : I → ℝ ↦ v aI) (I.restrict ω)
      ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) =
      ∫ v : I → ℝ, v aI ∂((centeredGaussianProcessMeasure K hK_symm hK_psd).map
        (Finset.restrict (π := fun _ : α ↦ ℝ) I)) :=
    (integral_map (Finset.measurable_restrict (X := fun _ : α ↦ ℝ) I).aemeasurable
      (continuous_apply aI).aestronglyMeasurable).symm
  change ∫ ω : α → ℝ, (fun v : I → ℝ ↦ v aI) (I.restrict ω)
    ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) = 0
  rw [h1, map_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I]
  unfold gaussianFinsetMeasure
  rw [integral_map (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable.aemeasurable
    (continuous_apply aI).aestronglyMeasurable]
  let L : EuclideanSpace ℝ I →L[ℝ] ℝ := EuclideanSpace.proj aI
  have hL : (fun x : EuclideanSpace ℝ I ↦ ((MeasurableEquiv.toLp 2 (I → ℝ)).symm x) aI) = L := rfl
  let μI := multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix K I)
  have hG_id : HasGaussianLaw (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) μI :=
    { aemeasurable := measurable_id.aemeasurable
      isGaussian_map := by rw [Measure.map_id]; exact isGaussian_multivariateGaussian }
  have hint_id : Integrable (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) μI :=
    hG_id.memLp_two.integrable one_le_two
  change ∫ x : EuclideanSpace ℝ I, L (id x) ∂μI = 0
  rw [L.integral_comp_comm hint_id, show ∫ x : EuclideanSpace ℝ I, id x ∂μI =
    ∫ x : EuclideanSpace ℝ I, x ∂μI from rfl, integral_id_multivariateGaussian, map_zero]

private lemma memLp_eval_centeredGaussianProcessMeasure {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    (a : α) :
    MemLp (fun ω : α → ℝ ↦ ω a) 2 (centeredGaussianProcessMeasure K hK_symm hK_psd) := by
  let I : Finset α := {a}
  exact ((hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ)
      ⟨a, Finset.mem_singleton_self a⟩)).memLp_two

/-- Coordinate covariance under `centeredGaussianProcessMeasure` equals `K a b`. -/
theorem cov_eval_centeredGaussianProcessMeasure {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    (a b : α) :
    cov[fun ω : α → ℝ ↦ ω a, fun ω : α → ℝ ↦ ω b;
      centeredGaussianProcessMeasure K hK_symm hK_psd] = K a b := by
  classical
  let P := centeredGaussianProcessMeasure K hK_symm hK_psd
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_centeredGaussianProcessMeasure hK_symm hK_psd
  let I : Finset α := {a, b}
  let aI : I := ⟨a, Finset.mem_insert_self a {b}⟩
  let bI : I := ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  have hrest := map_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I
  rw [covariance_eq_sub (memLp_eval_centeredGaussianProcessMeasure hK_symm hK_psd a)
      (memLp_eval_centeredGaussianProcessMeasure hK_symm hK_psd b),
    integral_eval_centeredGaussianProcessMeasure,
    integral_eval_centeredGaussianProcessMeasure, mul_zero, sub_zero]
  have hcont_mul : Continuous (fun v : I → ℝ ↦ v aI * v bI) :=
    (continuous_apply aI).mul (continuous_apply bI)
  have h1 : ∫ ω : α → ℝ, (fun v : I → ℝ ↦ v aI * v bI) (I.restrict ω) ∂P =
      ∫ v : I → ℝ, v aI * v bI ∂(P.map (Finset.restrict (π := fun _ : α ↦ ℝ) I)) :=
    (integral_map (Finset.measurable_restrict (X := fun _ : α ↦ ℝ) I).aemeasurable
      hcont_mul.aestronglyMeasurable).symm
  change ∫ ω : α → ℝ, (fun v : I → ℝ ↦ v aI * v bI) (I.restrict ω) ∂P = K a b
  rw [h1, hrest]
  unfold gaussianFinsetMeasure
  rw [integral_map (MeasurableEquiv.toLp 2 (I → ℝ)).symm.measurable.aemeasurable
    hcont_mul.aestronglyMeasurable]
  let μI := multivariateGaussian (0 : EuclideanSpace ℝ I) (covMatrix K I)
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ I))
    (covMatrix_posSemidef hK_symm hK_psd I) aI bI
  have hG_id : HasGaussianLaw (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) μI :=
    { aemeasurable := measurable_id.aemeasurable
      isGaussian_map := by rw [Measure.map_id]; exact isGaussian_multivariateGaussian }
  have hmem_aI : MemLp (fun x : EuclideanSpace ℝ I ↦ x.ofLp aI) 2 μI :=
    (hG_id.map (EuclideanSpace.proj aI)).memLp_two
  have hmem_bI : MemLp (fun x : EuclideanSpace ℝ I ↦ x.ofLp bI) 2 μI :=
    (hG_id.map (EuclideanSpace.proj bI)).memLp_two
  have hint_id : Integrable (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) μI :=
    hG_id.memLp_two.integrable one_le_two
  have hmean0 : ∀ cI : I, ∫ x : EuclideanSpace ℝ I, x.ofLp cI ∂μI = 0 := fun cI ↦ by
    change ∫ x : EuclideanSpace ℝ I, (EuclideanSpace.proj cI) (id x) ∂μI = 0
    rw [(EuclideanSpace.proj cI).integral_comp_comm hint_id,
      show ∫ x : EuclideanSpace ℝ I, id x ∂μI = ∫ x : EuclideanSpace ℝ I, x ∂μI from rfl,
      integral_id_multivariateGaussian, map_zero]
  rw [covariance_eq_sub hmem_aI hmem_bI, hmean0 aI, hmean0 bI, mul_zero, sub_zero] at hcov
  simpa [covMatrix] using hcov

/-- Second cross-moment of coordinate projections under `centeredGaussianProcessMeasure`. -/
theorem integral_mul_eval_centeredGaussianProcessMeasure {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    (a b : α) :
    ∫ ω : α → ℝ, ω a * ω b ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) = K a b := by
  have : IsProbabilityMeasure (centeredGaussianProcessMeasure K hK_symm hK_psd) :=
    isProbabilityMeasure_centeredGaussianProcessMeasure hK_symm hK_psd
  have hcov := cov_eval_centeredGaussianProcessMeasure hK_symm hK_psd a b
  rw [covariance_eq_sub (memLp_eval_centeredGaussianProcessMeasure hK_symm hK_psd a)
      (memLp_eval_centeredGaussianProcessMeasure hK_symm hK_psd b),
    integral_eval_centeredGaussianProcessMeasure,
    integral_eval_centeredGaussianProcessMeasure, mul_zero, sub_zero] at hcov
  exact hcov

/-- Fourth moment of a coordinate difference under `centeredGaussianProcessMeasure`. -/
theorem integral_sub_pow_four_centeredGaussianProcessMeasure {K : α → α → ℝ}
    (hK_symm : ∀ a b, K a b = K b a)
    (hK_psd : ∀ (I : Finset α) (c : I → ℝ), 0 ≤ ∑ a : I, ∑ b : I, c a * c b * K a.1 b.1)
    (a b : α) :
    ∫ ω : α → ℝ, (ω a - ω b) ^ 4 ∂(centeredGaussianProcessMeasure K hK_symm hK_psd) =
      3 * (K a a - 2 * K a b + K b b) ^ 2 := by
  classical
  let P := centeredGaussianProcessMeasure K hK_symm hK_psd
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_centeredGaussianProcessMeasure hK_symm hK_psd
  let I : Finset α := {a, b}
  let aI : I := ⟨a, Finset.mem_insert_self a {b}⟩
  let bI : I := ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
  let L : (I → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) aI -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) bI
  have hG : HasGaussianLaw (fun ω : α → ℝ ↦ ω a - ω b) P := by
    simpa [L, aI, bI] using
      (hasGaussianLaw_restrict_centeredGaussianProcessMeasure hK_symm hK_psd I).map_fun L
  have hmem_a : MemLp (fun ω : α → ℝ ↦ ω a) 2 P :=
    memLp_eval_centeredGaussianProcessMeasure hK_symm hK_psd a
  have hmem_b : MemLp (fun ω : α → ℝ ↦ ω b) 2 P :=
    memLp_eval_centeredGaussianProcessMeasure hK_symm hK_psd b
  have hmean : ∫ ω : α → ℝ, (ω a - ω b) ∂P = 0 := by
    rw [integral_sub (hmem_a.integrable one_le_two) (hmem_b.integrable one_le_two),
      integral_eval_centeredGaussianProcessMeasure,
      integral_eval_centeredGaussianProcessMeasure, sub_zero]
  have hvar : Var[fun ω : α → ℝ ↦ ω a - ω b; P] = K a a - 2 * K a b + K b b := by
    rw [variance_eq_sub hG.memLp_two, hmean, zero_pow two_ne_zero, sub_zero]
    have hexp : ∀ ω : α → ℝ, ((fun ω : α → ℝ ↦ ω a - ω b) ^ 2) ω =
        ω a * ω a - 2 * (ω a * ω b) + ω b * ω b := fun ω ↦ by
      simp only [Pi.pow_apply]; ring
    simp_rw [hexp]
    have haa : Integrable (fun ω : α → ℝ ↦ ω a * ω a) P := hmem_a.integrable_mul hmem_a
    have hab : Integrable (fun ω : α → ℝ ↦ ω a * ω b) P := hmem_a.integrable_mul hmem_b
    have hbb : Integrable (fun ω : α → ℝ ↦ ω b * ω b) P := hmem_b.integrable_mul hmem_b
    rw [integral_add (f := fun ω : α → ℝ ↦ ω a * ω a - 2 * (ω a * ω b))
        (g := fun ω : α → ℝ ↦ ω b * ω b)
        (haa.sub (hab.const_mul 2)) hbb,
      integral_sub (f := fun ω : α → ℝ ↦ ω a * ω a) (g := fun ω : α → ℝ ↦ 2 * (ω a * ω b))
        haa (hab.const_mul 2),
      integral_const_mul, integral_mul_eval_centeredGaussianProcessMeasure,
      integral_mul_eval_centeredGaussianProcessMeasure,
      integral_mul_eval_centeredGaussianProcessMeasure]
  have hvar_nn : 0 ≤ K a a - 2 * K a b + K b b := hvar ▸ variance_nonneg _ P
  have hlaw : P.map (fun ω : α → ℝ ↦ ω a - ω b) =
      gaussianReal 0 (K a a - 2 * K a b + K b b).toNNReal := by
    have h := hG.map_eq_gaussianReal
    rwa [hmean, hvar] at h
  have h4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 (K a a - 2 * K a b + K b b).toNNReal =
      3 * ((K a a - 2 * K a b + K b b).toNNReal : ℝ) ^ 2 := by
    simpa only [sub_zero] using
      TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 (K a a - 2 * K a b + K b b).toNNReal
  rw [← hlaw, integral_map hG.aemeasurable (by fun_prop), Real.coe_toNNReal _ hvar_nn] at h4
  exact h4

end ProjectiveGaussian

end PaperLib.ProbabilityTheory
