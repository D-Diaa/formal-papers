module

public import PaperLib.Analysis.BanachLocalTheory.StableMeasure
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Symmetric `p`-Stable Laws, Efron--Stein Inequality, and `L¹` Concentration

This module builds the probabilistic foundation for the interior Maurey--Pisier type theorem
(`1 < p < 2`) over `𝕜 = ℝ` or `ℂ`:

1. **Symmetric `p`-stable probability laws (`SymmetricStable`)**: built as Gaussian mixtures
   `√S · G` where `S ~ posStableMeasure (p / 2)` and `G` is a standard real/complex Gaussian.
   Using `Measure.ext_of_charFunDual`, `symStableMeasure_sum_eq` proves that any `𝕜`-linear
   combination `∑ i, a i * θ i` of i.i.d. `symStableMeasure 𝕜 p` random variables has the exact
   same law as `‖WithLp.toLp (ENNReal.ofReal p) a‖ * θ`.
2. **Efron--Stein variance inequality (`EfronStein`)**: `efron_stein_pi` gives an elementary
   Fubini induction on finite product probability spaces.
3. **Uniform `L¹` concentration (`StableConcentration`)**: truncating each `S_j` at `‖x_j‖^(-2)`
   yields a universal constant `stableConcConst p` with `𝔼[|‖Z‖ - 𝔼[‖Z‖]|] ≤ stableConcConst p`
   whenever `∑ j, ‖x j‖ ^ p = 1`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Symmetric `p`-stable probability measures over `ℝ` and `ℂ` -/

section SymmetricStable

/-- Standard real or isotropic complex Gaussian map `ℝ × ℝ → 𝕜`. -/
def gaussMap (𝕜 : Type*) [RCLike 𝕜] (g : ℝ × ℝ) : 𝕜 :=
  if (RCLike.I : 𝕜) = 0 then (g.1 : 𝕜) else (g.1 : 𝕜) + (g.2 : 𝕜) * RCLike.I

/-- Product of two independent standard normal laws `N(0, 1) ⊗ N(0, 1)`. -/
private def gaussProdMeasure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Gaussian-mixture map `(s, g) ↦ √s · gaussMap 𝕜 g` generating symmetric `p`-stable laws. -/
def stableSampleMap (𝕜 : Type*) [RCLike 𝕜] (u : ℝ × (ℝ × ℝ)) : 𝕜 :=
  (√u.1 : 𝕜) * gaussMap 𝕜 u.2

/-- Underlying product measure `posStableMeasure (p / 2) ⊗ N(0, 1) ⊗ N(0, 1)`. -/
def baseStableMeasure (p : ℝ) : Measure (ℝ × (ℝ × ℝ)) :=
  (posStableMeasure (p / 2)).prod gaussProdMeasure

/-- Symmetric `p`-stable probability measure on `𝕜` (`1 < p < 2`). -/
def symStableMeasure (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) : Measure 𝕜 :=
  (baseStableMeasure p).map (stableSampleMap 𝕜)

/-- Quadratic form `‖L‖²` on `StrongDual ℝ 𝕜` matching `gaussMap 𝕜`. -/
private def dualSq (𝕜 : Type*) [RCLike 𝕜] (L : StrongDual ℝ 𝕜) : ℝ :=
  if (RCLike.I : 𝕜) = 0 then (L 1) ^ 2 else (L 1) ^ 2 + (L RCLike.I) ^ 2

@[simp]
lemma gaussMap_zero (𝕜 : Type*) [RCLike 𝕜] : gaussMap 𝕜 (0, 0) = 0 := by
  unfold gaussMap; split_ifs <;> simp

@[simp]
lemma stableSampleMap_zero_fst (𝕜 : Type*) [RCLike 𝕜] (g : ℝ × ℝ) :
    stableSampleMap 𝕜 (0, g) = 0 := by
  simp [stableSampleMap]

lemma continuous_gaussMap (𝕜 : Type*) [RCLike 𝕜] : Continuous (gaussMap 𝕜) := by
  unfold gaussMap
  split_ifs
  · exact RCLike.continuous_ofReal.comp continuous_fst
  · exact (RCLike.continuous_ofReal.comp continuous_fst).add
      ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)

lemma continuous_stableSampleMap (𝕜 : Type*) [RCLike 𝕜] :
    Continuous (stableSampleMap 𝕜) :=
  (RCLike.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_fst)).mul
    ((continuous_gaussMap 𝕜).comp continuous_snd)

private instance isProbabilityMeasure_gaussProdMeasure : IsProbabilityMeasure gaussProdMeasure := by
  rw [gaussProdMeasure]; infer_instance

instance isProbabilityMeasure_baseStableMeasure (p : ℝ) :
    IsProbabilityMeasure (baseStableMeasure p) := by
  rw [baseStableMeasure]; infer_instance

instance isProbabilityMeasure_symStableMeasure (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) :
    IsProbabilityMeasure (symStableMeasure 𝕜 p) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_stableSampleMap 𝕜).measurable.aemeasurable).2 inferInstance

lemma baseStableMeasure_eq_prod (p : ℝ) :
    baseStableMeasure p =
      (posStableMeasure (p / 2)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rfl

lemma measurePreserving_stableSampleMap (𝕜 : Type*) [RCLike 𝕜] (p : ℝ) :
    MeasurePreserving (stableSampleMap 𝕜) (baseStableMeasure p) (symStableMeasure 𝕜 p) :=
  ⟨(continuous_stableSampleMap 𝕜).measurable, by rfl⟩

lemma stableSampleMap_add_neg_snd (𝕜 : Type*) [RCLike 𝕜] (s g₁ g₂ : ℝ) :
    stableSampleMap 𝕜 (s, (g₁, g₂)) + stableSampleMap 𝕜 (s, (g₁, -g₂)) =
      ((2 : ℝ) : 𝕜) * ((√s * g₁ : ℝ) : 𝕜) := by
  unfold stableSampleMap gaussMap
  split_ifs <;> push_cast <;> ring

private lemma dualSq_nonneg (𝕜 : Type*) [RCLike 𝕜] (L : StrongDual ℝ 𝕜) : 0 ≤ dualSq 𝕜 L := by
  unfold dualSq; split_ifs <;> positivity

private lemma dualSq_comp_mulLeft {𝕜 : Type*} [RCLike 𝕜] (L : StrongDual ℝ 𝕜) (c : 𝕜) :
    dualSq 𝕜 (L.comp (ContinuousLinearMap.mul ℝ 𝕜 c)) = ‖c‖ ^ 2 * dualSq 𝕜 L := by
  have hLsmul (r : ℝ) (z : 𝕜) : L ((r : 𝕜) * z) = r * L z := by
    rw [← RCLike.real_smul_eq_coe_mul, map_smul, smul_eq_mul]
  have happly (z : 𝕜) : (L.comp (ContinuousLinearMap.mul ℝ 𝕜 c)) z = L (c * z) := rfl
  unfold dualSq
  split_ifs with hI
  · have hc : c = (RCLike.re c : 𝕜) := by
      have h := (RCLike.re_add_im c).symm
      simpa [hI] using h
    have hnorm : ‖c‖ ^ 2 = (RCLike.re c) ^ 2 := by
      rw [RCLike.norm_sq_eq_def]
      have him : RCLike.im c = 0 := by rw [hc, RCLike.ofReal_im]
      rw [him]; ring
    have hc1 : L (c * 1) = RCLike.re c * L 1 := by
      rw [hc, hLsmul (RCLike.re c) 1, RCLike.ofReal_re]
    rw [happly, hc1, hnorm]; ring
  · have hI2 : (RCLike.I : 𝕜) * RCLike.I = -1 := RCLike.I_mul_I_of_ne_zero hI
    have hc : c = (RCLike.re c : 𝕜) + (RCLike.im c : 𝕜) * RCLike.I := (RCLike.re_add_im c).symm
    have hc1 : L (c * 1) = RCLike.re c * L 1 + RCLike.im c * L RCLike.I := by
      have h1 : c * 1 = (RCLike.re c : 𝕜) * 1 + (RCLike.im c : 𝕜) * RCLike.I := by
        rw [mul_one, mul_one]; exact hc
      rw [h1, map_add, hLsmul, hLsmul]
    have hcI : L (c * RCLike.I) = -(RCLike.im c) * L 1 + RCLike.re c * L RCLike.I := by
      have hmul : c * RCLike.I = ((-(RCLike.im c) : ℝ) : 𝕜) * 1 + (RCLike.re c : 𝕜) * RCLike.I := by
        rw [hc, add_mul, mul_assoc, hI2]; simp; ring
      rw [hmul, map_add, hLsmul, hLsmul]
    rw [happly, happly, hc1, hcI, RCLike.norm_sq_eq_def]; ring

private lemma integral_cexp_gaussianReal (t : ℝ) :
    ∫ x : ℝ, Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
      Complex.exp ((-(t ^ 2 / 2 : ℝ) : ℂ)) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) t
  rw [charFun_apply_real] at h
  have hsimp : (t : ℂ) * (0 : ℝ) * Complex.I - (1 : ℝ≥0) * (t : ℂ) ^ 2 / 2 =
      ((-(t ^ 2 / 2 : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsimp] at h
  simpa [mul_comm] using h

private lemma charFunDual_symStableMeasure (𝕜 : Type*) [RCLike 𝕜] {p : ℝ} (hp1 : 1 < p)
    (hp2 : p < 2) (L : StrongDual ℝ 𝕜) :
    charFunDual (symStableMeasure 𝕜 p) L =
      Complex.exp ((-(posStableConst (p / 2) * (dualSq 𝕜 L / 2) ^ (p / 2)) : ℝ) : ℂ) := by
  have hα0 : 0 < p / 2 := by linarith
  have hα1 : p / 2 < 1 := by linarith
  have hcont_exp : Continuous fun v : 𝕜 ↦ Complex.exp ((L v : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  rw [charFunDual_apply, symStableMeasure, integral_map
    (continuous_stableSampleMap 𝕜).measurable.aemeasurable hcont_exp.aestronglyMeasurable]
  have hint_prod : Integrable
      (fun u : ℝ × (ℝ × ℝ) ↦ Complex.exp ((L (stableSampleMap 𝕜 u) : ℂ) * Complex.I))
      (baseStableMeasure p) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (hcont_exp.comp (continuous_stableSampleMap 𝕜)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun u ↦ ?_
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [baseStableMeasure, integral_prod _ hint_prod]
  have hinner (s : ℝ) (hs : 0 ≤ s) :
      ∫ g : ℝ × ℝ, Complex.exp ((L (stableSampleMap 𝕜 (s, g)) : ℂ) * Complex.I) ∂gaussProdMeasure =
        ((rexp (-(dualSq 𝕜 L / 2) * s) : ℝ) : ℂ) := by
    have hLsmul (r : ℝ) (z : 𝕜) : L ((r : 𝕜) * z) = r * L z := by
      rw [← RCLike.real_smul_eq_coe_mul, map_smul, smul_eq_mul]
    unfold stableSampleMap gaussMap dualSq
    split_ifs with hI
    · have hrew : (fun g : ℝ × ℝ ↦
          Complex.exp ((L ((√s : 𝕜) * (g.1 : 𝕜)) : ℂ) * Complex.I)) =
          fun g : ℝ × ℝ ↦
            Complex.exp (((√s * L 1 * g.1 : ℝ) : ℂ) * Complex.I) * (1 : ℂ) := by
        ext ⟨g₁, g₂⟩
        have h1 : (√s : 𝕜) * (g₁ : 𝕜) = ((√s * g₁ : ℝ) : 𝕜) * 1 := by push_cast; ring
        rw [h1, hLsmul]; simp [mul_assoc, mul_comm]
      rw [hrew, gaussProdMeasure,
        integral_prod_mul (f := fun g₁ : ℝ ↦ Complex.exp (((√s * L 1 * g₁ : ℝ) : ℂ) * Complex.I))
          (g := fun _ : ℝ ↦ (1 : ℂ)),
        integral_const, probReal_univ, one_smul, mul_one, integral_cexp_gaussianReal,
        ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      congr 2
      rw [mul_pow, Real.sq_sqrt hs]; ring
    · have hrew : (fun g : ℝ × ℝ ↦
          Complex.exp ((L ((√s : 𝕜) * ((g.1 : 𝕜) + (g.2 : 𝕜) * RCLike.I)) : ℂ) * Complex.I)) =
          fun g : ℝ × ℝ ↦
            Complex.exp (((√s * L 1 * g.1 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((√s * L RCLike.I * g.2 : ℝ) : ℂ) * Complex.I) := by
        ext ⟨g₁, g₂⟩
        have h1 : (√s : 𝕜) * ((g₁ : 𝕜) + (g₂ : 𝕜) * RCLike.I) =
            ((√s * g₁ : ℝ) : 𝕜) * 1 + ((√s * g₂ : ℝ) : 𝕜) * RCLike.I := by
          push_cast; ring
        rw [h1, map_add, hLsmul, hLsmul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hrew, gaussProdMeasure,
        integral_prod_mul (f := fun g₁ : ℝ ↦ Complex.exp (((√s * L 1 * g₁ : ℝ) : ℂ) * Complex.I))
          (g := fun g₂ : ℝ ↦ Complex.exp (((√s * L RCLike.I * g₂ : ℝ) : ℂ) * Complex.I)),
        integral_cexp_gaussianReal, integral_cexp_gaussianReal, ← Complex.exp_add,
        ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_exp]
      congr 2
      rw [mul_pow, mul_pow, Real.sq_sqrt hs]; ring
  have hae : (fun s : ℝ ↦ ∫ g : ℝ × ℝ,
        Complex.exp ((L (stableSampleMap 𝕜 (s, g)) : ℂ) * Complex.I) ∂gaussProdMeasure) =ᵐ[
        posStableMeasure (p / 2)]
      fun s : ℝ ↦ ((rexp (-(dualSq 𝕜 L / 2) * s) : ℝ) : ℂ) := by
    filter_upwards [ae_nonneg_posStableMeasure (p / 2)] with s hs
    exact hinner s hs
  have hint_real : Integrable (fun s : ℝ ↦ rexp (-(dualSq 𝕜 L / 2) * s))
      (posStableMeasure (p / 2)) := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_posStableMeasure (p / 2)] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by nlinarith [dualSq_nonneg 𝕜 L])
  have hofReal : ∫ s, ((rexp (-(dualSq 𝕜 L / 2) * s) : ℝ) : ℂ) ∂(posStableMeasure (p / 2)) =
      ((∫ s, rexp (-(dualSq 𝕜 L / 2) * s) ∂(posStableMeasure (p / 2)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_real
  rw [integral_congr_ae hae, hofReal,
    laplace_posStableMeasure hα0 hα1 (div_nonneg (dualSq_nonneg 𝕜 L) zero_le_two),
    ← Complex.ofReal_exp]
  congr 2; ring

/-- Exact `ℓ_p`-stability of `symStableMeasure 𝕜 p` (`1 < p < 2`): a `𝕜`-linear combination
`∑ i, a i * θ i` of i.i.d. `symStableMeasure 𝕜 p` variables has the exact same law as
`‖WithLp.toLp (ENNReal.ofReal p) a‖ * θ`. -/
theorem symStableMeasure_sum_eq {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {n : ℕ} (a : Fin n → 𝕜) :
    (Measure.pi fun _ : Fin n ↦ symStableMeasure 𝕜 p).map (fun θ ↦ ∑ i : Fin n, a i * θ i) =
      (symStableMeasure 𝕜 p).map (fun z ↦ (‖WithLp.toLp (ENNReal.ofReal p) a‖ : 𝕜) * z) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.2 hp1.le⟩
  have hp0 : 0 < p := by linarith
  have hmeas_sum : Measurable fun θ : Fin n → 𝕜 ↦ ∑ i : Fin n, a i * θ i :=
    Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hmeas_scale : Measurable fun z : 𝕜 ↦ (‖WithLp.toLp (ENNReal.ofReal p) a‖ : 𝕜) * z :=
    measurable_const.mul measurable_id
  have : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin n ↦ symStableMeasure 𝕜 p).map (fun θ ↦ ∑ i : Fin n, a i * θ i)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_sum.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure
      ((symStableMeasure 𝕜 p).map (fun z ↦ (‖WithLp.toLp (ENNReal.ofReal p) a‖ : 𝕜) * z)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas_scale.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  have hcont_exp : Continuous fun v : 𝕜 ↦ Complex.exp ((L v : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)
  have hlhs : charFunDual ((Measure.pi fun _ : Fin n ↦ symStableMeasure 𝕜 p).map
        (fun θ ↦ ∑ i : Fin n, a i * θ i)) L =
      ∏ i : Fin n, charFunDual (symStableMeasure 𝕜 p)
        (L.comp (ContinuousLinearMap.mul ℝ 𝕜 (a i))) := by
    rw [charFunDual_apply,
      integral_map hmeas_sum.aemeasurable hcont_exp.aestronglyMeasurable]
    have hrew : (fun θ : Fin n → 𝕜 ↦
          Complex.exp ((L (∑ i : Fin n, a i * θ i) : ℂ) * Complex.I)) =
        fun θ : Fin n → 𝕜 ↦
          ∏ i : Fin n, Complex.exp ((L (a i * θ i) : ℂ) * Complex.I) := by
      ext θ
      rw [map_sum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [hrew, integral_fintype_prod_eq_prod
      (f := fun i z ↦ Complex.exp ((L (a i * z) : ℂ) * Complex.I))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [charFunDual_apply]
    rfl
  have hrhs : charFunDual ((symStableMeasure 𝕜 p).map
        (fun z ↦ (‖WithLp.toLp (ENNReal.ofReal p) a‖ : 𝕜) * z)) L =
      charFunDual (symStableMeasure 𝕜 p)
        (L.comp (ContinuousLinearMap.mul ℝ 𝕜 (‖WithLp.toLp (ENNReal.ofReal p) a‖ : 𝕜))) := by
    rw [charFunDual_apply, charFunDual_apply,
      integral_map hmeas_scale.aemeasurable hcont_exp.aestronglyMeasurable]
    rfl
  rw [hlhs, hrhs]
  simp_rw [charFunDual_symStableMeasure 𝕜 hp1 hp2, dualSq_comp_mulLeft]
  rw [← Complex.exp_sum]
  congr 1
  have hnorm_p : ∑ i : Fin n, ‖a i‖ ^ p = ‖WithLp.toLp (ENNReal.ofReal p) a‖ ^ p := by
    have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
    rw [PiLp.norm_eq_sum (by rw [hto]; exact hp0), hto,
      ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hnorm_coe : ‖(‖WithLp.toLp (ENNReal.ofReal p) a‖ : 𝕜)‖ =
      ‖WithLp.toLp (ENNReal.ofReal p) a‖ := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  rw [hnorm_coe]
  have hfac (r : ℝ) (hr : 0 ≤ r) :
      (r ^ 2 * dualSq 𝕜 L / 2) ^ (p / 2) = r ^ p * (dualSq 𝕜 L / 2) ^ (p / 2) := by
    rw [mul_div_assoc, Real.mul_rpow (sq_nonneg r) (div_nonneg (dualSq_nonneg 𝕜 L) zero_le_two),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
    congr 2; ring
  simp_rw [hfac _ (norm_nonneg _)]
  rw [← Complex.ofReal_sum]
  congr 1
  have hsum : ∑ i : Fin n, -(posStableConst (p / 2) * (‖a i‖ ^ p * (dualSq 𝕜 L / 2) ^ (p / 2))) =
      -(posStableConst (p / 2) * ((∑ i : Fin n, ‖a i‖ ^ p) * (dualSq 𝕜 L / 2) ^ (p / 2))) := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum, hnorm_p]

end SymmetricStable

/-! ### Section 2: Elementary Efron--Stein variance inequality -/

section EfronStein

private lemma integral_sq_sub_const_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    ∫ x, (f x - c) ^ 2 ∂μ =
      ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ + ((∫ y, f y ∂μ) - c) ^ 2 := by
  set m := ∫ y, f y ∂μ
  have hf1 : Integrable f μ := hf.integrable one_le_two
  have hfm : Integrable (fun x ↦ (f x - m) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using (hf.sub (memLp_const m)).integrable_sq
  have hcross : Integrable (fun x ↦ 2 * (f x - m) * (m - c)) μ :=
    ((hf1.sub (integrable_const m)).const_mul 2).mul_const (m - c)
  have hadd1 : Integrable (fun x ↦ (f x - m) ^ 2 + 2 * (f x - m) * (m - c)) μ :=
    hfm.add hcross
  have hexp : (fun x ↦ (f x - c) ^ 2) =
      fun x ↦ ((f x - m) ^ 2 + 2 * (f x - m) * (m - c)) + (m - c) ^ 2 := by
    ext x; ring
  rw [hexp, integral_add hadd1 (integrable_const _), integral_add hfm hcross,
    integral_const, probReal_univ, one_smul]
  have hzero : ∫ x, 2 * (f x - m) * (m - c) ∂μ = 0 := by
    rw [integral_mul_const, integral_const_mul, integral_sub hf1 (integrable_const m),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero, zero_mul]
  rw [hzero, add_zero]

private lemma integral_sq_sub_mean_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ ≤ ∫ x, (f x - c) ^ 2 ∂μ := by
  rw [integral_sq_sub_const_eq hf c]
  linarith [sq_nonneg ((∫ y, f y ∂μ) - c)]

private lemma sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have h := integral_sq_sub_const_eq hf 0
  simp only [sub_zero] at h
  have hnn : 0 ≤ ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, |f x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) := by
  have habs : MemLp (fun x ↦ |f x|) 2 μ := hf.abs
  have hsq := sq_integral_le_integral_sq habs
  simp_rw [sq_abs] at hsq
  have hnn : 0 ≤ ∫ x, |f x| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

/-- **Efron--Stein variance inequality on finite product probability spaces.** -/
theorem efron_stein_pi {α : Type*} [MeasurableSpace α] :
    ∀ {m : ℕ} (ν : Fin m → Measure α) [∀ i, IsProbabilityMeasure (ν i)]
      (F : (Fin m → α) → ℝ) (_ : MemLp F 2 (Measure.pi ν))
      (G : Fin m → (Fin m → α) → ℝ)
      (_ : ∀ j, MemLp (G j) 2 (Measure.pi ν))
      (_ : ∀ j ω y, G j (Function.update ω j y) = G j ω),
      ∫ ω, (F ω - ∫ ω', F ω' ∂(Measure.pi ν)) ^ 2 ∂(Measure.pi ν) ≤
        ∑ j : Fin m, ∫ ω, (F ω - G j ω) ^ 2 ∂(Measure.pi ν)
  | 0, ν, _, F, _, _, _, _ => by
    have hconst : ∀ ω : Fin 0 → α, F ω = F Fin.elim0 := fun ω ↦ by
      congr 1; ext i; exact i.elim0
    have hmean : ∫ ω', F ω' ∂(Measure.pi ν) = F Fin.elim0 := by
      simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
    have hzero (ω : Fin 0 → α) : (F ω - ∫ ω', F ω' ∂(Measure.pi ν)) ^ 2 = 0 := by
      rw [hconst ω, hmean, sub_self, zero_pow two_ne_zero]
    simp_rw [hzero, integral_zero]
    simp
  | m + 1, ν, _, F, hF, G, hG, hG_indep => by
    let μ := Measure.pi ν
    let ν₀ := ν 0
    let ν' : Fin m → Measure α := fun k ↦ ν k.succ
    let μ' := Measure.pi ν'
    let e : (Fin (m + 1) → α) ≃ᵐ α × (Fin m → α) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ α) 0
    have hmp : MeasurePreserving e μ (ν₀.prod μ') := measurePreserving_piFinSuccAbove ν 0
    have hmp_symm : MeasurePreserving e.symm (ν₀.prod μ') μ := hmp.symm
    let Φ : α × (Fin m → α) → ℝ := fun p ↦ F (e.symm p)
    have hΦ : MemLp Φ 2 (ν₀.prod μ') := hF.comp_measurePreserving hmp_symm
    have hΦ2 : Integrable (fun p ↦ Φ p ^ 2) (ν₀.prod μ') := by
      simpa [Real.norm_eq_abs, sq_abs] using hΦ.integrable_sq
    let H : (Fin m → α) → ℝ := fun y ↦ ∫ x, Φ (x, y) ∂ν₀
    have hΦ1 : Integrable Φ (ν₀.prod μ') := hΦ.integrable one_le_two
    have hmean_eq : ∫ ω', F ω' ∂μ = ∫ y, H y ∂μ' := by
      rw [← hmp_symm.integral_comp' (g := F), integral_prod_symm Φ hΦ1]
    have hH_memLp : MemLp H 2 μ' := by
      refine memLp_two_iff_integrable_sq (hΦ1.integral_prod_right.aestronglyMeasurable) |>.2 ?_
      have hdom : Integrable (fun y ↦ ∫ x, Φ (x, y) ^ 2 ∂ν₀) μ' := hΦ2.integral_prod_right
      refine Integrable.mono' hdom
        (hΦ1.integral_prod_right.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hΦ2.prod_left_ae, hΦ1.prod_left_ae] with y hy2 hy1
      have hslice : MemLp (fun x ↦ Φ (x, y)) 2 ν₀ :=
        (memLp_two_iff_integrable_sq hy1.aestronglyMeasurable).2 hy2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_integral_le_integral_sq hslice
    -- Orthogonal decomposition: `Var(F) = 𝔼[(F - H(y))²] + Var(H)`.
    have horth : ∫ ω, (F ω - ∫ ω', F ω' ∂μ) ^ 2 ∂μ =
        (∫ p, (Φ p - H p.2) ^ 2 ∂(ν₀.prod μ')) + ∫ y, (H y - ∫ y', H y' ∂μ') ^ 2 ∂μ' := by
      rw [hmean_eq]
      have hvar_eq : ∫ ω, (F ω - ∫ y', H y' ∂μ') ^ 2 ∂μ =
          ∫ p, (Φ p - ∫ y', H y' ∂μ') ^ 2 ∂(ν₀.prod μ') :=
        (hmp_symm.integral_comp' (g := fun ω ↦ (F ω - ∫ y', H y' ∂μ') ^ 2)).symm
      rw [hvar_eq]
      have hint_var : Integrable (fun p : α × (Fin m → α) ↦ (Φ p - ∫ y', H y' ∂μ') ^ 2)
          (ν₀.prod μ') := by
        simpa [Real.norm_eq_abs, sq_abs] using (hΦ.sub (memLp_const _)).integrable_sq
      have hH_lift : MemLp (fun p : α × (Fin m → α) ↦ H p.2) 2 (ν₀.prod μ') :=
        hH_memLp.comp_measurePreserving measurePreserving_snd
      have hint_diff : Integrable (fun p : α × (Fin m → α) ↦ (Φ p - H p.2) ^ 2) (ν₀.prod μ') := by
        simpa [Real.norm_eq_abs, sq_abs] using (hΦ.sub hH_lift).integrable_sq
      have hint_Hvar : Integrable (fun y ↦ (H y - ∫ y', H y' ∂μ') ^ 2) μ' := by
        simpa [Real.norm_eq_abs, sq_abs] using (hH_memLp.sub (memLp_const _)).integrable_sq
      rw [integral_prod_symm _ hint_var, integral_prod_symm _ hint_diff,
        ← integral_add hint_diff.integral_prod_right hint_Hvar]
      refine integral_congr_ae ?_
      filter_upwards [hΦ2.prod_left_ae, hΦ1.prod_left_ae] with y hy2 hy1
      have hslice : MemLp (fun x ↦ Φ (x, y)) 2 ν₀ :=
        (memLp_two_iff_integrable_sq hy1.aestronglyMeasurable).2 hy2
      exact integral_sq_sub_const_eq hslice (∫ y', H y' ∂μ')
    -- Bound term 0: `𝔼[(Φ(x, y) - H(y))²] ≤ 𝔼[(F - G 0)²]`.
    have hterm0 : ∫ p, (Φ p - H p.2) ^ 2 ∂(ν₀.prod μ') ≤ ∫ ω, (F ω - G 0 ω) ^ 2 ∂μ := by
      let Ψ₀ : α × (Fin m → α) → ℝ := fun p ↦ G 0 (e.symm p)
      have hΨ₀ : MemLp Ψ₀ 2 (ν₀.prod μ') := (hG 0).comp_measurePreserving hmp_symm
      have hΨ₀_ind (x x' : α) (y : Fin m → α) : Ψ₀ (x, y) = Ψ₀ (x', y) := by
        have hupd : e.symm (x, y) = Function.update (e.symm (x', y)) 0 x := by
          ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;>
            simp [e, MeasurableEquiv.piFinSuccAbove]
        change G 0 (e.symm (x, y)) = G 0 (e.symm (x', y))
        rw [hupd, hG_indep 0]
      have hH_lift : MemLp (fun p : α × (Fin m → α) ↦ H p.2) 2 (ν₀.prod μ') :=
        hH_memLp.comp_measurePreserving measurePreserving_snd
      have hint_L : Integrable (fun p : α × (Fin m → α) ↦ (Φ p - H p.2) ^ 2) (ν₀.prod μ') := by
        simpa [Real.norm_eq_abs, sq_abs] using (hΦ.sub hH_lift).integrable_sq
      have hint_R : Integrable (fun p : α × (Fin m → α) ↦ (Φ p - Ψ₀ p) ^ 2) (ν₀.prod μ') := by
        simpa [Real.norm_eq_abs, sq_abs] using (hΦ.sub hΨ₀).integrable_sq
      have hrhs_eq : ∫ ω, (F ω - G 0 ω) ^ 2 ∂μ = ∫ p, (Φ p - Ψ₀ p) ^ 2 ∂(ν₀.prod μ') :=
        (hmp_symm.integral_comp' (g := fun ω ↦ (F ω - G 0 ω) ^ 2)).symm
      rw [hrhs_eq, integral_prod_symm _ hint_L, integral_prod_symm _ hint_R]
      refine integral_mono_ae hint_L.integral_prod_right hint_R.integral_prod_right ?_
      filter_upwards [hΦ2.prod_left_ae, hΦ1.prod_left_ae] with y hy2 hy1
      have hslice : MemLp (fun x ↦ Φ (x, y)) 2 ν₀ :=
        (memLp_two_iff_integrable_sq hy1.aestronglyMeasurable).2 hy2
      obtain ⟨x₀⟩ : Nonempty α := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        have h0 : ν₀ Set.univ = 0 := by rw [Set.univ_eq_empty_iff.2 hne, measure_empty]
        have h1 : ν₀ Set.univ = 1 := measure_univ
        exact zero_ne_one (h0.symm.trans h1)
      have hconst : (fun x ↦ (Φ (x, y) - Ψ₀ (x, y)) ^ 2) = fun x ↦ (Φ (x, y) - Ψ₀ (x₀, y)) ^ 2 := by
        ext x; rw [hΨ₀_ind x x₀ y]
      rw [hconst]
      exact integral_sq_sub_mean_le hslice (Ψ₀ (x₀, y))
    -- Apply induction hypothesis to `H` with `G' k y := ∫ x, G k.succ (e.symm (x, y)) ∂ν₀`.
    let G' : Fin m → (Fin m → α) → ℝ := fun k y ↦ ∫ x, G k.succ (e.symm (x, y)) ∂ν₀
    have hG'_memLp (k : Fin m) : MemLp (G' k) 2 μ' := by
      have hGk : MemLp (fun p : α × (Fin m → α) ↦ G k.succ (e.symm p)) 2 (ν₀.prod μ') :=
        (hG k.succ).comp_measurePreserving hmp_symm
      have hGk1 := hGk.integrable one_le_two
      have hGk2 : Integrable (fun p : α × (Fin m → α) ↦ G k.succ (e.symm p) ^ 2) (ν₀.prod μ') := by
        simpa [Real.norm_eq_abs, sq_abs] using hGk.integrable_sq
      refine (memLp_two_iff_integrable_sq hGk1.integral_prod_right.aestronglyMeasurable).2 ?_
      refine Integrable.mono' hGk2.integral_prod_right
        (hGk1.integral_prod_right.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hGk2.prod_left_ae, hGk1.prod_left_ae] with y hy2 hy1
      have hslice : MemLp (fun x ↦ G k.succ (e.symm (x, y))) 2 ν₀ :=
        (memLp_two_iff_integrable_sq hy1.aestronglyMeasurable).2 hy2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_integral_le_integral_sq hslice
    have hG'_indep (k : Fin m) (y : Fin m → α) (z : α) : G' k (Function.update y k z) = G' k y := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hupd : e.symm (x, Function.update y k z) =
          Function.update (e.symm (x, y)) k.succ z := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [e, MeasurableEquiv.piFinSuccAbove, (Fin.succ_ne_zero k).symm]
        · by_cases hjk : j = k
          · subst hjk; simp [e, MeasurableEquiv.piFinSuccAbove]
          · simp [e, MeasurableEquiv.piFinSuccAbove, hjk]
      dsimp only
      rw [hupd, hG_indep k.succ]
    have hih := efron_stein_pi ν' H hH_memLp G' hG'_memLp hG'_indep
    have hterm_succ (k : Fin m) :
        ∫ y, (H y - G' k y) ^ 2 ∂μ' ≤ ∫ ω, (F ω - G k.succ ω) ^ 2 ∂μ := by
      let Ψk : α × (Fin m → α) → ℝ := fun p ↦ G k.succ (e.symm p)
      have hΨk : MemLp Ψk 2 (ν₀.prod μ') := (hG k.succ).comp_measurePreserving hmp_symm
      have hΨk1 := hΨk.integrable one_le_two
      have hdiff : MemLp (fun p ↦ Φ p - Ψk p) 2 (ν₀.prod μ') := hΦ.sub hΨk
      have hdiff1 := hdiff.integrable one_le_two
      have hdiff2 : Integrable (fun p ↦ (Φ p - Ψk p) ^ 2) (ν₀.prod μ') := by
        simpa [Real.norm_eq_abs, sq_abs] using hdiff.integrable_sq
      have hrhs_eq : ∫ ω, (F ω - G k.succ ω) ^ 2 ∂μ = ∫ p, (Φ p - Ψk p) ^ 2 ∂(ν₀.prod μ') :=
        (hmp_symm.integral_comp' (g := fun ω ↦ (F ω - G k.succ ω) ^ 2)).symm
      have hint_L : Integrable (fun y ↦ (H y - G' k y) ^ 2) μ' := by
        simpa [Real.norm_eq_abs, sq_abs] using (hH_memLp.sub (hG'_memLp k)).integrable_sq
      rw [hrhs_eq, integral_prod_symm _ hdiff2]
      refine integral_mono_ae hint_L hdiff2.integral_prod_right ?_
      filter_upwards [hΦ1.prod_left_ae, hΨk1.prod_left_ae, hdiff2.prod_left_ae,
        hdiff1.prod_left_ae] with y hyΦ hyΨ hyd2 hyd1
      have hsub : H y - G' k y = ∫ x, (Φ (x, y) - Ψk (x, y)) ∂ν₀ :=
        (integral_sub hyΦ hyΨ).symm
      rw [hsub]
      have hslice : MemLp (fun x ↦ Φ (x, y) - Ψk (x, y)) 2 ν₀ :=
        (memLp_two_iff_integrable_sq hyd1.aestronglyMeasurable).2 hyd2
      exact sq_integral_le_integral_sq hslice
    rw [horth, Fin.sum_univ_succ]
    exact add_le_add hterm0 (hih.trans (Finset.sum_le_sum fun k _ ↦ hterm_succ k))

end EfronStein

/-! ### Section 3: Uniform `L¹` concentration of `p`-stable random sums -/

section StableConcentration

private lemma integral_sq_gaussianReal_zero_one :
    ∫ g : ℝ, g ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  rw [variance_eq_sub hmem] at hvar
  simpa [Pi.pow_apply, integral_id_gaussianReal] using hvar

lemma integral_abs_gaussianReal_pos :
    0 < ∫ g : ℝ, |g| ∂(gaussianReal 0 1) := by
  have hint : Integrable (fun g : ℝ ↦ |g|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ ∫ g : ℝ, |g| ∂(gaussianReal 0 1) := integral_nonneg fun _ ↦ abs_nonneg _
  have hzero : ∫ g : ℝ, |g| ∂(gaussianReal 0 1) = 0 := le_antisymm hle hnn
  have hae : (fun g : ℝ ↦ |g|) =ᵐ[gaussianReal 0 1] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint).1 hzero
  have hae2 : (fun g : ℝ ↦ g ^ 2) =ᵐ[gaussianReal 0 1] 0 := by
    filter_upwards [hae] with g hg
    have hg0 : g = 0 := abs_eq_zero.1 hg
    simp [hg0]
  have hsq0 : ∫ g : ℝ, g ^ 2 ∂(gaussianReal 0 1) = 0 := by
    rw [integral_congr_ae hae2]; simp
  linarith [integral_sq_gaussianReal_zero_one]

private lemma norm_sq_gaussMap_le (𝕜 : Type*) [RCLike 𝕜] (g : ℝ × ℝ) :
    ‖gaussMap 𝕜 g‖ ^ 2 ≤ g.1 ^ 2 + g.2 ^ 2 := by
  unfold gaussMap
  split_ifs with hI
  · rw [RCLike.norm_ofReal, sq_abs]; linarith [sq_nonneg g.2]
  · rw [RCLike.norm_sq_eq_def]
    have himI : RCLike.im (RCLike.I : 𝕜) = 1 :=
      (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
    have hre : RCLike.re ((g.1 : 𝕜) + (g.2 : 𝕜) * RCLike.I) = g.1 := by
      simp [RCLike.I_re]
    have him : RCLike.im ((g.1 : 𝕜) + (g.2 : 𝕜) * RCLike.I) = g.2 := by
      simp [himI]
    rw [hre, him]; ring_nf; exact le_rfl

private lemma memLp_norm_gaussMap (𝕜 : Type*) [RCLike 𝕜] :
    MemLp (fun g : ℝ × ℝ ↦ ‖gaussMap 𝕜 g‖) 2 gaussProdMeasure := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h1 : Integrable (fun g : ℝ × ℝ ↦ g.1 ^ 2) gaussProdMeasure :=
    hsq.comp_fst (gaussianReal 0 1)
  have h2 : Integrable (fun g : ℝ × ℝ ↦ g.2 ^ 2) gaussProdMeasure :=
    hsq.comp_snd (gaussianReal 0 1)
  refine (memLp_two_iff_integrable_sq (continuous_gaussMap 𝕜).norm.aestronglyMeasurable).2 ?_
  refine Integrable.mono' (h1.add h2)
    ((continuous_gaussMap 𝕜).norm.pow 2).aestronglyMeasurable ?_
  refine Eventually.of_forall fun g ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sq_gaussMap_le 𝕜 g

private lemma integral_norm_sq_gaussMap_le (𝕜 : Type*) [RCLike 𝕜] :
    ∫ g : ℝ × ℝ, ‖gaussMap 𝕜 g‖ ^ 2 ∂gaussProdMeasure ≤ 2 := by
  have hmem := memLp_norm_gaussMap 𝕜
  have hintL : Integrable (fun g : ℝ × ℝ ↦ ‖gaussMap 𝕜 g‖ ^ 2) gaussProdMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h1 : Integrable (fun g : ℝ × ℝ ↦ g.1 ^ 2) gaussProdMeasure :=
    hsq.comp_fst (gaussianReal 0 1)
  have h2 : Integrable (fun g : ℝ × ℝ ↦ g.2 ^ 2) gaussProdMeasure :=
    hsq.comp_snd (gaussianReal 0 1)
  calc ∫ g : ℝ × ℝ, ‖gaussMap 𝕜 g‖ ^ 2 ∂gaussProdMeasure
      ≤ ∫ g : ℝ × ℝ, (g.1 ^ 2 + g.2 ^ 2) ∂gaussProdMeasure :=
        integral_mono hintL (h1.add h2) (norm_sq_gaussMap_le 𝕜)
    _ = (∫ g : ℝ × ℝ, g.1 ^ 2 ∂gaussProdMeasure) + ∫ g : ℝ × ℝ, g.2 ^ 2 ∂gaussProdMeasure :=
        integral_add h1 h2
    _ = 2 := by
        have hv1 : ∫ g : ℝ × ℝ, g.1 ^ 2 ∂gaussProdMeasure = 1 := by
          rw [gaussProdMeasure, integral_prod _ h1]
          simp [integral_sq_gaussianReal_zero_one]
        have hv2 : ∫ g : ℝ × ℝ, g.2 ^ 2 ∂gaussProdMeasure = 1 := by
          rw [gaussProdMeasure, integral_prod _ h2]
          simp [integral_sq_gaussianReal_zero_one]
        linarith

private lemma integral_norm_gaussMap_le (𝕜 : Type*) [RCLike 𝕜] :
    ∫ g : ℝ × ℝ, ‖gaussMap 𝕜 g‖ ∂gaussProdMeasure ≤ √2 := by
  have h := integral_abs_le_sqrt_integral_sq (memLp_norm_gaussMap 𝕜)
  have heq : (fun g : ℝ × ℝ ↦ |‖gaussMap 𝕜 g‖|) = fun g ↦ ‖gaussMap 𝕜 g‖ := by
    ext g; exact abs_of_nonneg (norm_nonneg _)
  rw [heq] at h
  exact h.trans (Real.sqrt_le_sqrt (integral_norm_sq_gaussMap_le 𝕜))

/-- Universal `L¹`-concentration constant `K_p` for `p`-stable sums (`1 < p < 2`). -/
def stableConcConst (p : ℝ) : ℝ :=
  2 * √2 * ((posStableConst (p / 2) / (1 - rexp (-1))) * (1 + 1 / (p - 1))) +
    √(2 * (posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2))))

lemma stableConcConst_pos {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    0 < stableConcConst p := by
  unfold stableConcConst
  have hc := posStableConst_pos (by linarith : 0 < p / 2) (by linarith : p / 2 < 1)
  have he1 : 0 < 1 - rexp (-1) := by
    have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith
  have hp1' : 0 < p - 1 := by linarith
  have hp2' : 0 < 1 - p / 2 := by linarith
  positivity

lemma integrable_norm_stableSampleMap (𝕜 : Type*) [RCLike 𝕜] {p : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) :
    Integrable (fun u : ℝ × (ℝ × ℝ) ↦ ‖stableSampleMap 𝕜 u‖) (baseStableMeasure p) := by
  have h1 : Integrable (fun s : ℝ ↦ √s) (posStableMeasure (p / 2)) :=
    integrable_sqrt_posStableMeasure (by linarith) (by linarith)
  have h2 : Integrable (fun g : ℝ × ℝ ↦ ‖gaussMap 𝕜 g‖) gaussProdMeasure :=
    (memLp_norm_gaussMap 𝕜).integrable one_le_two
  have hrew : (fun u : ℝ × (ℝ × ℝ) ↦ ‖stableSampleMap 𝕜 u‖) =
      fun u ↦ √u.1 * ‖gaussMap 𝕜 u.2‖ := by
    ext ⟨s, g⟩
    rw [stableSampleMap, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg s)]
  rw [hrew, baseStableMeasure]
  exact h1.mul_prod h2

/-- Integrability of `ω ↦ ‖∑ j, stableSampleMap 𝕜 (ω j) • x j‖` on the product space. -/
lemma integrable_norm_stableSum {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {m : ℕ} (x : Fin m → X) :
    Integrable (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ‖∑ j : Fin m, stableSampleMap 𝕜 (ω j) • x j‖)
      (Measure.pi fun _ : Fin m ↦ baseStableMeasure p) := by
  let μm := Measure.pi fun _ : Fin m ↦ baseStableMeasure p
  have hcont : Continuous fun ω : Fin m → ℝ × (ℝ × ℝ) ↦
      ‖∑ j : Fin m, stableSampleMap 𝕜 (ω j) • x j‖ := by
    have hsum : Continuous fun ω : Fin m → ℝ × (ℝ × ℝ) ↦
        ∑ j : Fin m, stableSampleMap 𝕜 (ω j) • x j :=
      continuous_finsetSum _ fun j _ ↦
        ((continuous_stableSampleMap 𝕜).comp (continuous_apply j)).smul continuous_const
    exact hsum.norm
  have hdom : Integrable (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦
      ∑ j : Fin m, ‖stableSampleMap 𝕜 (ω j)‖ * ‖x j‖) μm := by
    refine integrable_finsetSum _ fun j _ ↦ ?_
    have hmp : MeasurePreserving (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω j) μm (baseStableMeasure p) :=
      measurePreserving_eval (fun _ : Fin m ↦ baseStableMeasure p) j
    exact (hmp.integrable_comp_of_integrable
      (integrable_norm_stableSampleMap 𝕜 hp1 hp2)).mul_const _
  refine Integrable.mono' hdom hcont.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖∑ j : Fin m, stableSampleMap 𝕜 (ω j) • x j‖
      ≤ ∑ j : Fin m, ‖stableSampleMap 𝕜 (ω j) • x j‖ := norm_sum_le _ _
    _ = ∑ j : Fin m, ‖stableSampleMap 𝕜 (ω j)‖ * ‖x j‖ := by simp_rw [norm_smul]

/-- **Uniform `L¹` concentration for symmetric `p`-stable random sums (`1 < p < 2`)**:
whenever `∑ j, ‖x j‖ ^ p = 1`, the `L¹` deviation of `‖∑ j, θ_j • x_j‖` from its mean is bounded
by `stableConcConst p`, independent of `m`, `X`, and `x`. -/
theorem integral_abs_sub_mean_stableSum_le {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {m : ℕ} (x : Fin m → X)
    (hx : ∑ j : Fin m, ‖x j‖ ^ p = 1) :
    let μm := Measure.pi fun _ : Fin m ↦ baseStableMeasure p
    let Z : (Fin m → ℝ × (ℝ × ℝ)) → X := fun ω ↦ ∑ j : Fin m, stableSampleMap 𝕜 (ω j) • x j
    ∫ ω, |‖Z ω‖ - ∫ ω', ‖Z ω'‖ ∂μm| ∂μm ≤ stableConcConst p := by
  intro μm Z
  have hα0 : 0 < p / 2 := by linarith
  have hα_half : 1 / 2 < p / 2 := by linarith
  have hα1 : p / 2 < 1 := by linarith
  -- Per-coordinate truncation threshold `R j = ‖x j‖ ^ (-2)` (equals `0` when `x j = 0`).
  let R : Fin m → ℝ := fun j ↦ ‖x j‖ ^ (-2 : ℝ)
  let trunc : Fin m → (ℝ × (ℝ × ℝ)) → 𝕜 :=
    fun j u ↦ if u.1 ≤ R j then stableSampleMap 𝕜 u else 0
  let tail : Fin m → (ℝ × (ℝ × ℝ)) → 𝕜 :=
    fun j u ↦ if R j < u.1 then stableSampleMap 𝕜 u else 0
  have hsplit (j : Fin m) (u : ℝ × (ℝ × ℝ)) : stableSampleMap 𝕜 u = trunc j u + tail j u := by
    dsimp [trunc, tail]; split_ifs <;> first | linarith | simp
  let Ztr : (Fin m → ℝ × (ℝ × ℝ)) → X := fun ω ↦ ∑ j : Fin m, trunc j (ω j) • x j
  let Ztl : (Fin m → ℝ × (ℝ × ℝ)) → X := fun ω ↦ ∑ j : Fin m, tail j (ω j) • x j
  have hZ_eq (ω : Fin m → ℝ × (ℝ × ℝ)) : Z ω = Ztr ω + Ztl ω := by
    dsimp [Z, Ztr, Ztl]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← add_smul, ← hsplit j]
  have hmeas_trunc (j : Fin m) : Measurable (trunc j) :=
    Measurable.ite (measurableSet_Iic.preimage measurable_fst)
      (continuous_stableSampleMap 𝕜).measurable measurable_const
  have hmeas_tail (j : Fin m) : Measurable (tail j) :=
    Measurable.ite (measurableSet_Ioi.preimage measurable_fst)
      (continuous_stableSampleMap 𝕜).measurable measurable_const
  -- Step 1: `L²` bound on each truncated summand `trunc j (ω j) • x j`.
  have htrunc_memLp (j : Fin m) :
      MemLp (fun u : ℝ × (ℝ × ℝ) ↦ ‖trunc j u‖ * ‖x j‖) 2 (baseStableMeasure p) := by
    have hmeas : Measurable fun u : ℝ × (ℝ × ℝ) ↦ ‖trunc j u‖ * ‖x j‖ :=
      ((hmeas_trunc j).norm).mul measurable_const
    refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 ?_
    have hdom : Integrable (fun u : ℝ × (ℝ × ℝ) ↦
        (max (R j) 0 * ‖x j‖ ^ 2) * ‖gaussMap 𝕜 u.2‖ ^ 2) (baseStableMeasure p) := by
      have hg2 : Integrable (fun g : ℝ × ℝ ↦ ‖gaussMap 𝕜 g‖ ^ 2) gaussProdMeasure := by
        simpa [Real.norm_eq_abs, sq_abs] using (memLp_norm_gaussMap 𝕜).integrable_sq
      exact (hg2.comp_snd (posStableMeasure (p / 2))).const_mul _
    refine Integrable.mono' hdom (hmeas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ⟨s, g⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp [trunc]
    split_ifs with hs
    · rw [stableSampleMap, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg s)]
      have hsq : (√s * ‖gaussMap 𝕜 g‖ * ‖x j‖) ^ 2 = (√s) ^ 2 * ‖x j‖ ^ 2 * ‖gaussMap 𝕜 g‖ ^ 2 := by
        ring
      rw [hsq]
      have hsqrt_le : (√s) ^ 2 ≤ max (R j) 0 := by
        by_cases hs0 : 0 ≤ s
        · rw [Real.sq_sqrt hs0]; exact hs.trans (le_max_left _ _)
        · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hs0), zero_pow two_ne_zero]
          exact le_max_right _ _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsqrt_le (sq_nonneg _)) (sq_nonneg _)
    · simp only [norm_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have htrunc_sq_le (j : Fin m) :
      ∫ u, (‖trunc j u‖ * ‖x j‖) ^ 2 ∂(baseStableMeasure p) ≤
        2 * (posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2))) * ‖x j‖ ^ p := by
    by_cases hxj : x j = 0
    · simp [hxj, Real.zero_rpow (by linarith : p ≠ 0)]
    · have hxn : 0 < ‖x j‖ := norm_pos_iff.2 hxj
      have hRj : R j = ‖x j‖ ^ (-2 : ℝ) := rfl
      have hRj_pos : 0 < R j := by rw [hRj]; exact Real.rpow_pos_of_pos hxn _
      have hrew : (fun u : ℝ × (ℝ × ℝ) ↦ (‖trunc j u‖ * ‖x j‖) ^ 2) =ᵐ[baseStableMeasure p]
          fun u ↦ ((Iic (R j)).indicator (fun s ↦ s) u.1) * (‖x j‖ ^ 2 * ‖gaussMap 𝕜 u.2‖ ^ 2) := by
        have hae_s : ∀ᵐ u : ℝ × (ℝ × ℝ) ∂(baseStableMeasure p), 0 ≤ u.1 :=
          measurePreserving_fst.quasiMeasurePreserving.ae (ae_nonneg_posStableMeasure (p / 2))
        filter_upwards [hae_s] with ⟨s, g⟩ hs0
        by_cases hsR : s ≤ R j
        · simp only [trunc, hsR, ↓reduceIte, stableSampleMap, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.sqrt_nonneg s), Set.indicator_of_mem (Set.mem_Iic.2 hsR)]
          rw [mul_pow, mul_pow, Real.sq_sqrt hs0]; ring
        · simp [trunc, hsR]
      rw [integral_congr_ae hrew, baseStableMeasure,
        integral_prod_mul (f := fun s ↦ (Iic (R j)).indicator (fun s ↦ s) s)
          (g := fun g ↦ ‖x j‖ ^ 2 * ‖gaussMap 𝕜 g‖ ^ 2),
        integral_indicator measurableSet_Iic, integral_const_mul]
      have h1 := integral_posStableMeasure_Iic_le hα0 hα1 hRj_pos
      have h2 := integral_norm_sq_gaussMap_le 𝕜
      have h2_nn : 0 ≤ ∫ g : ℝ × ℝ, ‖gaussMap 𝕜 g‖ ^ 2 ∂gaussProdMeasure :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hpow : R j ^ (1 - p / 2) * ‖x j‖ ^ 2 = ‖x j‖ ^ p := by
        rw [hRj, ← Real.rpow_mul hxn.le, ← Real.rpow_natCast ‖x j‖ 2, ← Real.rpow_add hxn]
        congr 1; ring
      have hc_nn : 0 ≤ posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2)) := by
        have hc := posStableConst_pos hα0 hα1
        have he1 : 0 < 1 - rexp (-1) := by
          have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith
        have h1a : 0 < 1 - p / 2 := by linarith
        positivity
      calc (∫ s in Iic (R j), s ∂(posStableMeasure (p / 2))) *
              (‖x j‖ ^ 2 * ∫ g : ℝ × ℝ, ‖gaussMap 𝕜 g‖ ^ 2 ∂gaussProdMeasure)
          ≤ ((posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2))) * R j ^ (1 - p / 2)) *
              (‖x j‖ ^ 2 * 2) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
              (mul_nonneg (sq_nonneg _) h2_nn) (mul_nonneg hc_nn (Real.rpow_nonneg hRj_pos.le _))
        _ = 2 * (posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2))) *
              (R j ^ (1 - p / 2) * ‖x j‖ ^ 2) := by ring
        _ = 2 * (posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2))) * ‖x j‖ ^ p := by
            rw [hpow]
  -- Step 2: Efron--Stein `L²` concentration of `‖Ztr‖`.
  have hZtr_memLp : MemLp (fun ω ↦ ‖Ztr ω‖) 2 μm := by
    have hsm : StronglyMeasurable fun ω ↦ ‖Ztr ω‖ :=
      (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        ((hmeas_trunc j).comp (measurable_pi_apply j)).stronglyMeasurable.smul_const (x j)).norm
    have hsum_memLp : MemLp (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦
        ∑ j : Fin m, ‖trunc j (ω j)‖ * ‖x j‖) 2 μm := by
      refine memLp_finsetSum _ fun j _ ↦ ?_
      have hmp : MeasurePreserving (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω j) μm (baseStableMeasure p) :=
        measurePreserving_eval (fun _ : Fin m ↦ baseStableMeasure p) j
      exact (htrunc_memLp j).comp_measurePreserving hmp
    refine hsum_memLp.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖Ztr ω‖ ≤ ∑ j : Fin m, ‖trunc j (ω j) • x j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖trunc j (ω j)‖ * ‖x j‖ := by simp_rw [norm_smul]
  let G : Fin m → (Fin m → ℝ × (ℝ × ℝ)) → ℝ :=
    fun j ω ↦ ‖∑ i ∈ univ.erase j, trunc i (ω i) • x i‖
  have hG_memLp (j : Fin m) : MemLp (G j) 2 μm := by
    have hsm : StronglyMeasurable (G j) :=
      (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        ((hmeas_trunc i).comp (measurable_pi_apply i)).stronglyMeasurable.smul_const (x i)).norm
    have hsum_memLp : MemLp (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦
        ∑ i ∈ univ.erase j, ‖trunc i (ω i)‖ * ‖x i‖) 2 μm := by
      refine memLp_finsetSum _ fun i _ ↦ ?_
      have hmp : MeasurePreserving (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω i) μm (baseStableMeasure p) :=
        measurePreserving_eval (fun _ : Fin m ↦ baseStableMeasure p) i
      exact (htrunc_memLp i).comp_measurePreserving hmp
    refine hsum_memLp.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc G j ω ≤ ∑ i ∈ univ.erase j, ‖trunc i (ω i) • x i‖ := norm_sum_le _ _
      _ = ∑ i ∈ univ.erase j, ‖trunc i (ω i)‖ * ‖x i‖ := by simp_rw [norm_smul]
  have hG_indep (j : Fin m) (ω : Fin m → ℝ × (ℝ × ℝ)) (y : ℝ × (ℝ × ℝ)) :
      G j (Function.update ω j y) = G j ω := by
    dsimp [G]; congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := (mem_erase.1 hi).1
    simp [Function.update, hij]
  have hES := efron_stein_pi (fun _ : Fin m ↦ baseStableMeasure p)
    (fun ω ↦ ‖Ztr ω‖) hZtr_memLp G hG_memLp hG_indep
  have hES_bound : ∫ ω, (‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm) ^ 2 ∂μm ≤
      2 * (posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2))) := by
    calc ∫ ω, (‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm) ^ 2 ∂μm
        ≤ ∑ j : Fin m, ∫ ω, (‖Ztr ω‖ - G j ω) ^ 2 ∂μm := hES
      _ ≤ ∑ j : Fin m, ∫ ω, (‖trunc j (ω j)‖ * ‖x j‖) ^ 2 ∂μm := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmp : MeasurePreserving (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω j)
              μm (baseStableMeasure p) :=
            measurePreserving_eval (fun _ : Fin m ↦ baseStableMeasure p) j
          have hintL : Integrable (fun ω ↦ (‖Ztr ω‖ - G j ω) ^ 2) μm := by
            simpa [Real.norm_eq_abs, sq_abs] using (hZtr_memLp.sub (hG_memLp j)).integrable_sq
          have hintR : Integrable (fun ω ↦ (‖trunc j (ω j)‖ * ‖x j‖) ^ 2) μm := by
            simpa [Real.norm_eq_abs, sq_abs] using
              ((htrunc_memLp j).comp_measurePreserving hmp).integrable_sq
          refine integral_mono hintL hintR fun ω ↦ ?_
          have hdiff : |‖Ztr ω‖ - G j ω| ≤ ‖trunc j (ω j)‖ * ‖x j‖ := by
            have hadd : Ztr ω = (∑ i ∈ univ.erase j, trunc i (ω i) • x i) + trunc j (ω j) • x j :=
              by
                dsimp [Ztr]
                rw [add_comm, Finset.add_sum_erase _ (fun i ↦ trunc i (ω i) • x i) (mem_univ j)]
            calc |‖Ztr ω‖ - G j ω|
                ≤ ‖Ztr ω - ∑ i ∈ univ.erase j, trunc i (ω i) • x i‖ :=
                  abs_norm_sub_norm_le _ _
              _ = ‖trunc j (ω j) • x j‖ := by rw [hadd, add_sub_cancel_left]
              _ = ‖trunc j (ω j)‖ * ‖x j‖ := norm_smul _ _
          calc (‖Ztr ω‖ - G j ω) ^ 2 = |‖Ztr ω‖ - G j ω| ^ 2 := (sq_abs _).symm
            _ ≤ (‖trunc j (ω j)‖ * ‖x j‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      _ = ∑ j : Fin m, ∫ u, (‖trunc j u‖ * ‖x j‖) ^ 2 ∂(baseStableMeasure p) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmp : MeasurePreserving (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω j)
              μm (baseStableMeasure p) :=
            measurePreserving_eval (fun _ : Fin m ↦ baseStableMeasure p) j
          have hm : Measurable fun u : ℝ × (ℝ × ℝ) ↦ (‖trunc j u‖ * ‖x j‖) ^ 2 :=
            (((hmeas_trunc j).norm).mul measurable_const).pow_const 2
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
      _ ≤ ∑ j : Fin m,
            2 * (posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2))) * ‖x j‖ ^ p :=
          Finset.sum_le_sum fun j _ ↦ htrunc_sq_le j
      _ = 2 * (posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2))) := by
          rw [← Finset.mul_sum, hx, mul_one]
  have htr_L1 : ∫ ω, |‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm| ∂μm ≤
      √(2 * (posStableConst (p / 2) / ((1 - rexp (-1)) * (1 - p / 2)))) :=
    (integral_abs_le_sqrt_integral_sq (hZtr_memLp.sub (memLp_const _))).trans
      (Real.sqrt_le_sqrt hES_bound)
  -- Step 3: `L¹` bound on `‖Ztl‖`.
  have htail_L1 (j : Fin m) :
      ∫ u, ‖tail j u‖ * ‖x j‖ ∂(baseStableMeasure p) ≤
        √2 * ((posStableConst (p / 2) / (1 - rexp (-1))) * (1 + 1 / (p - 1))) * ‖x j‖ ^ p := by
    by_cases hxj : x j = 0
    · simp [hxj, Real.zero_rpow (by linarith : p ≠ 0)]
    · have hxn : 0 < ‖x j‖ := norm_pos_iff.2 hxj
      have hRj : R j = ‖x j‖ ^ (-2 : ℝ) := rfl
      have hRj_pos : 0 < R j := by rw [hRj]; exact Real.rpow_pos_of_pos hxn _
      have hrew : (fun u : ℝ × (ℝ × ℝ) ↦ ‖tail j u‖ * ‖x j‖) =
          fun u ↦ ((Ioi (R j)).indicator (fun s ↦ √s) u.1) * (‖x j‖ * ‖gaussMap 𝕜 u.2‖) := by
        ext ⟨s, g⟩
        by_cases hsR : R j < s
        · simp only [tail, hsR, ↓reduceIte, stableSampleMap, norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.sqrt_nonneg s), Set.indicator_of_mem (Set.mem_Ioi.2 hsR)]
          ring
        · simp [tail, hsR]
      rw [hrew, baseStableMeasure,
        integral_prod_mul (f := fun s ↦ (Ioi (R j)).indicator (fun s ↦ √s) s)
          (g := fun g ↦ ‖x j‖ * ‖gaussMap 𝕜 g‖),
        integral_indicator measurableSet_Ioi, integral_const_mul]
      have h1 := integral_sqrt_posStableMeasure_Ioi_le hα_half hα1 hRj_pos
      have h2 := integral_norm_gaussMap_le 𝕜
      have h2_nn : 0 ≤ ∫ g : ℝ × ℝ, ‖gaussMap 𝕜 g‖ ∂gaussProdMeasure :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have h2a : 2 * (p / 2) - 1 = p - 1 := by ring
      rw [h2a] at h1
      have hpow : R j ^ (1 / 2 - p / 2) * ‖x j‖ = ‖x j‖ ^ p := by
        rw [hRj, ← Real.rpow_mul hxn.le, ← Real.rpow_add_one hxn.ne']
        congr 1; ring
      have hc_nn : 0 ≤ (posStableConst (p / 2) / (1 - rexp (-1))) * (1 + 1 / (p - 1)) := by
        have hc := posStableConst_pos hα0 hα1
        have he1 : 0 < 1 - rexp (-1) := by
          have : rexp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num); linarith
        have hp1' : 0 < p - 1 := by linarith
        positivity
      calc (∫ s in Ioi (R j), √s ∂(posStableMeasure (p / 2))) *
              (‖x j‖ * ∫ g : ℝ × ℝ, ‖gaussMap 𝕜 g‖ ∂gaussProdMeasure)
          ≤ ((posStableConst (p / 2) / (1 - rexp (-1))) * (1 + 1 / (p - 1)) *
                R j ^ (1 / 2 - p / 2)) * (‖x j‖ * √2) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hxn.le)
              (mul_nonneg hxn.le h2_nn) (mul_nonneg hc_nn (Real.rpow_nonneg hRj_pos.le _))
        _ = √2 * ((posStableConst (p / 2) / (1 - rexp (-1))) * (1 + 1 / (p - 1))) *
              (R j ^ (1 / 2 - p / 2) * ‖x j‖) := by ring
        _ = √2 * ((posStableConst (p / 2) / (1 - rexp (-1))) * (1 + 1 / (p - 1))) * ‖x j‖ ^ p := by
            rw [hpow]
  have hZtl_int : Integrable (fun ω ↦ ‖Ztl ω‖) μm := by
    have hsm : StronglyMeasurable fun ω ↦ ‖Ztl ω‖ :=
      (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
        ((hmeas_tail j).comp (measurable_pi_apply j)).stronglyMeasurable.smul_const (x j)).norm
    have hdom : Integrable (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦
        ∑ j : Fin m, ‖stableSampleMap 𝕜 (ω j)‖ * ‖x j‖) μm := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hmp : MeasurePreserving (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω j) μm (baseStableMeasure p) :=
        measurePreserving_eval (fun _ : Fin m ↦ baseStableMeasure p) j
      exact (hmp.integrable_comp_of_integrable
        (integrable_norm_stableSampleMap 𝕜 hp1 hp2)).mul_const _
    refine Integrable.mono' hdom hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖Ztl ω‖ ≤ ∑ j : Fin m, ‖tail j (ω j) • x j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖tail j (ω j)‖ * ‖x j‖ := by simp_rw [norm_smul]
      _ ≤ ∑ j : Fin m, ‖stableSampleMap 𝕜 (ω j)‖ * ‖x j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          dsimp [tail]; split_ifs <;> simp
  have hZtl_le : ∫ ω, ‖Ztl ω‖ ∂μm ≤
      √2 * ((posStableConst (p / 2) / (1 - rexp (-1))) * (1 + 1 / (p - 1))) := by
    have hterm_int (j : Fin m) : Integrable (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦
        ‖tail j (ω j)‖ * ‖x j‖) μm := by
      have hmp : MeasurePreserving (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω j) μm (baseStableMeasure p) :=
        measurePreserving_eval (fun _ : Fin m ↦ baseStableMeasure p) j
      have hbase : Integrable (fun u : ℝ × (ℝ × ℝ) ↦ ‖tail j u‖ * ‖x j‖) (baseStableMeasure p) := by
        refine Integrable.mono' ((integrable_norm_stableSampleMap 𝕜 hp1 hp2).mul_const ‖x j‖)
          (((hmeas_tail j).norm).mul measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun u ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp [tail]; split_ifs <;> simp
      exact hmp.integrable_comp_of_integrable hbase
    calc ∫ ω, ‖Ztl ω‖ ∂μm
        ≤ ∫ ω, ∑ j : Fin m, ‖tail j (ω j)‖ * ‖x j‖ ∂μm := by
          refine integral_mono hZtl_int (integrable_finsetSum _ fun j _ ↦ hterm_int j) fun ω ↦ ?_
          calc ‖Ztl ω‖ ≤ ∑ j : Fin m, ‖tail j (ω j) • x j‖ := norm_sum_le _ _
            _ = ∑ j : Fin m, ‖tail j (ω j)‖ * ‖x j‖ := by simp_rw [norm_smul]
      _ = ∑ j : Fin m, ∫ ω, ‖tail j (ω j)‖ * ‖x j‖ ∂μm :=
          integral_finsetSum _ fun j _ ↦ hterm_int j
      _ = ∑ j : Fin m, ∫ u, ‖tail j u‖ * ‖x j‖ ∂(baseStableMeasure p) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmp : MeasurePreserving (fun ω : Fin m → ℝ × (ℝ × ℝ) ↦ ω j)
              μm (baseStableMeasure p) :=
            measurePreserving_eval (fun _ : Fin m ↦ baseStableMeasure p) j
          have hm : Measurable fun u : ℝ × (ℝ × ℝ) ↦ ‖tail j u‖ * ‖x j‖ :=
            ((hmeas_tail j).norm).mul measurable_const
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable]
      _ ≤ ∑ j : Fin m,
            √2 * ((posStableConst (p / 2) / (1 - rexp (-1))) * (1 + 1 / (p - 1))) * ‖x j‖ ^ p :=
          Finset.sum_le_sum fun j _ ↦ htail_L1 j
      _ = √2 * ((posStableConst (p / 2) / (1 - rexp (-1))) * (1 + 1 / (p - 1))) := by
          rw [← Finset.mul_sum, hx, mul_one]
  -- Step 4: Combine truncated `L¹` concentration and tail `L¹` norm.
  have hZ_int : Integrable (fun ω ↦ ‖Z ω‖) μm := integrable_norm_stableSum hp1 hp2 x
  have hZtr_int : Integrable (fun ω ↦ ‖Ztr ω‖) μm := hZtr_memLp.integrable one_le_two
  have hdiff_pt (ω : Fin m → ℝ × (ℝ × ℝ)) : |‖Z ω‖ - ‖Ztr ω‖| ≤ ‖Ztl ω‖ := by
    calc |‖Z ω‖ - ‖Ztr ω‖| ≤ ‖Z ω - Ztr ω‖ := abs_norm_sub_norm_le _ _
      _ = ‖Ztl ω‖ := by rw [hZ_eq ω, add_sub_cancel_left]
  have hmean_diff : |∫ ω', ‖Ztr ω'‖ ∂μm - ∫ ω', ‖Z ω'‖ ∂μm| ≤ ∫ ω, ‖Ztl ω‖ ∂μm := by
    rw [← integral_sub hZtr_int hZ_int]
    calc |∫ ω, (‖Ztr ω‖ - ‖Z ω‖) ∂μm|
        ≤ ∫ ω, |‖Ztr ω‖ - ‖Z ω‖| ∂μm := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ‖Ztl ω‖ ∂μm :=
          integral_mono (hZtr_int.sub hZ_int).abs hZtl_int fun ω ↦ by
            rw [abs_sub_comm]; exact hdiff_pt ω
  have hpt (ω : Fin m → ℝ × (ℝ × ℝ)) :
      |‖Z ω‖ - ∫ ω', ‖Z ω'‖ ∂μm| ≤
        (‖Ztl ω‖ + |‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm|) +
          |∫ ω', ‖Ztr ω'‖ ∂μm - ∫ ω', ‖Z ω'‖ ∂μm| := by
    have h1 := abs_add_le (‖Z ω‖ - ‖Ztr ω‖)
      ((‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm) + (∫ ω', ‖Ztr ω'‖ ∂μm - ∫ ω', ‖Z ω'‖ ∂μm))
    have h2 := abs_add_le (‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm)
      (∫ ω', ‖Ztr ω'‖ ∂μm - ∫ ω', ‖Z ω'‖ ∂μm)
    have h3 : ‖Z ω‖ - ∫ ω', ‖Z ω'‖ ∂μm =
        (‖Z ω‖ - ‖Ztr ω‖) +
          ((‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm) + (∫ ω', ‖Ztr ω'‖ ∂μm - ∫ ω', ‖Z ω'‖ ∂μm)) := by ring
    rw [h3]; linarith [hdiff_pt ω]
  have hbound : ∫ ω, |‖Z ω‖ - ∫ ω', ‖Z ω'‖ ∂μm| ∂μm ≤
      2 * ∫ ω, ‖Ztl ω‖ ∂μm + ∫ ω, |‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm| ∂μm := by
    have hZ_dev : Integrable (fun ω ↦ |‖Z ω‖ - ∫ ω', ‖Z ω'‖ ∂μm|) μm :=
      (hZ_int.sub (integrable_const _)).abs
    have htr_dev : Integrable (fun ω ↦ |‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm|) μm :=
      (hZtr_int.sub (integrable_const _)).abs
    have hadd1 : Integrable (fun ω ↦ ‖Ztl ω‖ + |‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm|) μm :=
      hZtl_int.add htr_dev
    have hadd2 : Integrable (fun ω ↦ (‖Ztl ω‖ + |‖Ztr ω‖ - ∫ ω', ‖Ztr ω'‖ ∂μm|) +
        |∫ ω', ‖Ztr ω'‖ ∂μm - ∫ ω', ‖Z ω'‖ ∂μm|) μm :=
      hadd1.add (integrable_const _)
    have h1 := integral_mono hZ_dev hadd2 hpt
    rw [integral_add hadd1 (integrable_const _), integral_add hZtl_int htr_dev,
      integral_const, probReal_univ, one_smul] at h1
    linarith
  unfold stableConcConst
  linarith

end StableConcentration

end TauCeti

end
