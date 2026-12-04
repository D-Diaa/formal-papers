module

public import PaperLib.MeasureTheory.Function.VariableExponent.LebesgueSpace
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Variable Exponent Fractional Sobolev Spaces $W^{s, q(\cdot), p(\cdot, \cdot)}(\Omega)$

For a metric measure space `(E, μ)`, a subset `Ω : Set E`, fractional order `s : ℝ` (typically
`0 < s < 1`), variable exponents `q : E → ℝ` and `p : E × E → ℝ` with `1 ≤ q(x)` and `1 ≤ p(x, y)`
almost everywhere, a singular volume/dimensional weight kernel `w : E × E → ℝ≥0∞` (with canonical
specializations `euclideanGagliardoWeight d` for `|x - y|^{-d}` on `ℝ^d` and
`metricMeasureGagliardoWeight μ` for `μ(B(x, d(x, y)))^{-1}` on metric measure spaces), and a
normed space `F`, this module develops the weighted variable exponent Gagliardo modular
`varExpGagliardoModular`, the extended and real-valued fractional Luxemburg seminorms
`eVarExpGagliardoSeminorm` and `varExpGagliardoSeminorm`, norm–modular sandwich inequalities,
constant-exponent recovery of classical `W^{s, r}(Ω)`, the membership predicate `MemVarExpWsp`,
the Banach quotient space `VarExpWsp`, and positive/negative non-vacuity witnesses on `ℝ`.

## Main declarations

* Canonical weights: `euclideanGagliardoWeight`, `measurable_euclideanGagliardoWeight`,
  `metricMeasureGagliardoWeight`, `metricMeasureGagliardoWeight_real_volume`.
* Core definitions: `varExpGagliardoModular`, `eVarExpGagliardoSeminorm`,
  `varExpGagliardoSeminorm`, `MemVarExpWsp`, `varExpWspSubmodule`, `VarExpWsp`,
  `MemVarExpWsp.toVarExpWsp`.
* Integral representations & seminorm properties: `varExpGagliardoModular_eq_lintegral_prod`,
  `varExpGagliardoModular_eq_lintegral_lintegral`,
  `varExpGagliardoModular_euclideanGagliardoWeight`, `eVarExpGagliardoSeminorm_le_coe_iff`,
  `eVarExpGagliardoSeminorm_le_one_iff`, `eVarExpGagliardoSeminorm_add_le`,
  `varExpGagliardoSeminorm_add_le`, `eVarExpGagliardoSeminorm_const_smul_of_pos`.
* Norm–modular sandwich & constant-exponent recovery:
  `min_rpow_varExpGagliardoModular_le_eVarExpGagliardoSeminorm`,
  `eVarExpGagliardoSeminorm_le_max_rpow_varExpGagliardoModular`,
  `min_rpow_varExpGagliardoModular_le_varExpGagliardoSeminorm`,
  `varExpGagliardoSeminorm_le_max_rpow_varExpGagliardoModular`,
  `eVarExpGagliardoSeminorm_lt_top_iff_varExpGagliardoModular_lt_top`,
  `eVarExpGagliardoSeminorm_const_exponent`, `varExpGagliardoSeminorm_const_exponent`,
  `eVarExpGagliardoSeminorm_const_exponent_euclidean`,
  `memVarExpWsp_iff_varExpGagliardoModular_lt_top`, `memVarExpWsp_const_exponent_iff`.
* Banach structure & witnesses on `ℝ`: `VarExpWsp.instNormedAddCommGroup`,
  `VarExpWsp.instNormedSpace`, `VarExpWsp.instCompleteSpace`, `memVarExpWsp_contDiffBump_real`,
  `memVarExpWsp_contDiffBump_real_Ioo`, `nontrivial_varExpWsp_real_Ioo`,
  `memVarExpWsp_contDiffBump_real_univ`, `nontrivial_varExpWsp_real`,
  `not_memVarExpWsp_const_one_real`, `not_memVarExpWsp_indicator_Ioo_real`.

## References

* L. Diening, P. Harjulehto, P. Hästö, M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011.
* E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573.
* U. Kaufmann, J. D. Rossi, R. E. Vidal, *Fractional Sobolev spaces with variable exponents and
  fractional $p(x)$-Laplacians*, Electron. J. Qual. Theory Differ. Equ. (2017), No. 76, 1–10.
-/

public noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

private lemma ae_withDensity_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} {P : α → Prop} (h : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂(μ.withDensity w), P x :=
  withDensity_absolutelyContinuous μ w h

section Weights

/-- The canonical `d`-dimensional Euclidean Gagliardo volume weight `dist x y ^ (-d)` in `ℝ≥0∞`. -/
def euclideanGagliardoWeight {E : Type*} [PseudoMetricSpace E] (d : ℝ) (z : E × E) : ℝ≥0∞ :=
  (ENNReal.ofReal (dist z.1 z.2 ^ d))⁻¹
/-- Definitional unfolding of `PaperLib.MeasureTheory.euclideanGagliardoWeight`. -/
theorem euclideanGagliardoWeight_def {E : Type*} [PseudoMetricSpace E] (d : ℝ) (z : E × E) :
    euclideanGagliardoWeight d z = (ENNReal.ofReal (dist z.1 z.2 ^ d))⁻¹ := (rfl)
/-- Borel measurability of `PaperLib.MeasureTheory.euclideanGagliardoWeight`. -/
theorem measurable_euclideanGagliardoWeight {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] (d : ℝ) :
    Measurable (euclideanGagliardoWeight (E := E) d) :=
  ((continuous_dist.measurable.pow_const d).ennreal_ofReal).inv
/-- The canonical metric-measure Gagliardo volume weight `μ(B(x, d(x, y)))⁻¹` in `ℝ≥0∞`. -/
def metricMeasureGagliardoWeight {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (z : E × E) : ℝ≥0∞ :=
  (μ (Metric.ball z.1 (dist z.1 z.2)))⁻¹
/-- Definitional unfolding of `PaperLib.MeasureTheory.metricMeasureGagliardoWeight`. -/
theorem metricMeasureGagliardoWeight_def {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : Measure E) (z : E × E) :
    metricMeasureGagliardoWeight μ z = (μ (Metric.ball z.1 (dist z.1 z.2)))⁻¹ := (rfl)
/-- On `(ℝ, volume)`, `metricMeasureGagliardoWeight volume` equals
`2⁻¹ * euclideanGagliardoWeight 1` off the diagonal. -/
theorem metricMeasureGagliardoWeight_real_volume {x y : ℝ} (hxy : x ≠ y) :
    metricMeasureGagliardoWeight (volume : Measure ℝ) (x, y) =
      (2 : ℝ≥0∞)⁻¹ * euclideanGagliardoWeight 1 (x, y) := by
  have hd : 0 < dist x y := dist_pos.2 hxy
  rw [metricMeasureGagliardoWeight_def, euclideanGagliardoWeight_def, Real.volume_ball,
    Real.rpow_one, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]

end Weights

section ModularAndSeminorm

variable {E 𝕜 F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [SeminormedAddCommGroup F]

/-- The weighted variable exponent Gagliardo modular integrated against
`((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w`. -/
def varExpGagliardoModular (s : ℝ) (p : E × E → ℝ) (w : E × E → ℝ≥0∞) (u : E → F) (Ω : Set E)
    (μ : Measure E) : ℝ≥0∞ :=
  ∫⁻ z, (‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z
    ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w)

/-- The extended weighted fractional Luxemburg seminorm
`[u]_{s, p(·,·), w} = inf { c > 0 : ρ_{s, p(·,·), w}(u / c; Ω, μ) ≤ 1 }`. -/
def eVarExpGagliardoSeminorm (s : ℝ) (p : E × E → ℝ) (w : E × E → ℝ≥0∞) (u : E → F) (Ω : Set E)
    (μ : Measure E) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c)
    (_ : ∫⁻ z, ((‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) / c) ^ p z
      ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) ≤ 1), (c : ℝ≥0∞)

/-- The real-valued weighted fractional Luxemburg seminorm. -/
def varExpGagliardoSeminorm (s : ℝ) (p : E × E → ℝ) (w : E × E → ℝ≥0∞) (u : E → F) (Ω : Set E)
    (μ : Measure E) : ℝ :=
  (eVarExpGagliardoSeminorm s p w u Ω μ).toReal

section Basic
variable (s : ℝ) (p : E × E → ℝ) (w : E × E → ℝ≥0∞) (u : E → F) (Ω : Set E) (μ : Measure E)

/-- Definitional unfolding of `PaperLib.MeasureTheory.varExpGagliardoModular`. -/
theorem varExpGagliardoModular_def :
    varExpGagliardoModular s p w u Ω μ =
      ∫⁻ z, (‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z
        ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) := (rfl)
/-- Definitional unfolding of `PaperLib.MeasureTheory.eVarExpGagliardoSeminorm`. -/
theorem eVarExpGagliardoSeminorm_def :
    eVarExpGagliardoSeminorm s p w u Ω μ =
      ⨅ (c : ℝ≥0) (_ : 0 < c)
        (_ : ∫⁻ z, ((‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) / c) ^ p z
          ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) ≤ 1), (c : ℝ≥0∞) := (rfl)
/-- Definitional unfolding of `PaperLib.MeasureTheory.varExpGagliardoSeminorm`. -/
theorem varExpGagliardoSeminorm_def :
    varExpGagliardoSeminorm s p w u Ω μ = (eVarExpGagliardoSeminorm s p w u Ω μ).toReal := (rfl)
/-- The variable exponent Gagliardo modular vanishes on the zero measure. -/
@[simp] theorem varExpGagliardoModular_zero_measure :
    varExpGagliardoModular s p w u Ω (0 : Measure E) = 0 := by simp [varExpGagliardoModular_def]
/-- The variable exponent Gagliardo modular vanishes on the empty domain. -/
@[simp] theorem varExpGagliardoModular_empty :
    varExpGagliardoModular s p w u ∅ μ = 0 := by simp [varExpGagliardoModular_def]
/-- Negation invariance of `PaperLib.MeasureTheory.varExpGagliardoModular`. -/
@[simp] theorem varExpGagliardoModular_neg :
    varExpGagliardoModular s p w (-u) Ω μ = varExpGagliardoModular s p w u Ω μ := by
  simp only [varExpGagliardoModular_def, Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]

private lemma eVarExpGagliardoSeminorm_eq_zero_of_le_one {s : ℝ} {p : E × E → ℝ}
    {w : E × E → ℝ≥0∞} {u : E → F} {Ω : Set E} {μ : Measure E}
    (h : ∀ c : ℝ≥0, 0 < c → ∫⁻ z,
      ((‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) / c) ^ p z
        ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) ≤ 1) :
    eVarExpGagliardoSeminorm s p w u Ω μ = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, eVarExpGagliardoSeminorm_def]; exact iInf₂_le_of_le c hc (iInf_le _ (h c hc))

/-- The extended fractional Gagliardo seminorm vanishes on the zero measure. -/
@[simp] theorem eVarExpGagliardoSeminorm_zero_measure :
    eVarExpGagliardoSeminorm s p w u Ω (0 : Measure E) = 0 :=
  eVarExpGagliardoSeminorm_eq_zero_of_le_one fun _ _ ↦ by simp
/-- The extended fractional Gagliardo seminorm vanishes on the empty domain. -/
@[simp] theorem eVarExpGagliardoSeminorm_empty :
    eVarExpGagliardoSeminorm s p w u ∅ μ = 0 :=
  eVarExpGagliardoSeminorm_eq_zero_of_le_one fun _ _ ↦ by simp
/-- Negation invariance of `PaperLib.MeasureTheory.eVarExpGagliardoSeminorm`. -/
@[simp, grind =] theorem eVarExpGagliardoSeminorm_neg :
    eVarExpGagliardoSeminorm s p w (-u) Ω μ = eVarExpGagliardoSeminorm s p w u Ω μ := by
  simp only [eVarExpGagliardoSeminorm_def, Pi.neg_apply, neg_sub_neg, eNorm_sub_rev]
/-- Nonnegativity of `PaperLib.MeasureTheory.varExpGagliardoSeminorm`. -/
@[simp] theorem varExpGagliardoSeminorm_nonneg :
    0 ≤ varExpGagliardoSeminorm s p w u Ω μ := ENNReal.toReal_nonneg
/-- Negation invariance of `PaperLib.MeasureTheory.varExpGagliardoSeminorm`. -/
@[simp] theorem varExpGagliardoSeminorm_neg :
    varExpGagliardoSeminorm s p w (-u) Ω μ = varExpGagliardoSeminorm s p w u Ω μ := by
  simp only [varExpGagliardoSeminorm_def, eVarExpGagliardoSeminorm_neg]
end Basic

variable {s : ℝ} {p : E × E → ℝ} {w : E × E → ℝ≥0∞} {u v : E → F} {Ω : Set E} {μ : Measure E}

/-- The variable exponent Gagliardo modular of any constant function vanishes when `0 < p` a.e. -/
theorem varExpGagliardoModular_const
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 < p z) (c : F) :
    varExpGagliardoModular s p w (fun _ ↦ c) Ω μ = 0 :=
  (lintegral_congr_ae ((ae_withDensity_of_ae hp).mono fun _ hpz ↦ by
    simp [ENNReal.zero_rpow_of_pos hpz])).trans lintegral_zero
/-- The variable exponent Gagliardo modular of `0` vanishes when `0 < p z` a.e. -/
theorem varExpGagliardoModular_zero_of_pos
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 < p z) :
    varExpGagliardoModular s p w (0 : E → F) Ω μ = 0 :=
  varExpGagliardoModular_const hp 0
/-- The variable exponent Gagliardo modular of `0` vanishes when `1 ≤ p z` a.e. -/
theorem varExpGagliardoModular_zero_of_one_le
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z) :
    varExpGagliardoModular s p w (0 : E → F) Ω μ = 0 :=
  varExpGagliardoModular_zero_of_pos (hp.mono fun _ hz ↦ zero_lt_one.trans_le hz)
/-- Almost-everywhere congruence invariance of `varExpGagliardoModular` on `Ω`. -/
theorem varExpGagliardoModular_congr_ae (huv : u =ᵐ[μ.restrict Ω] v) :
    varExpGagliardoModular s p w u Ω μ = varExpGagliardoModular s p w v Ω μ := by
  rw [varExpGagliardoModular_def, varExpGagliardoModular_def]
  refine lintegral_congr_ae (ae_withDensity_of_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae huv,
    Measure.quasiMeasurePreserving_snd.ae huv] with z hz1 hz2; rw [hz1, hz2]
/-- The extended fractional Gagliardo seminorm of any constant vanishes when `0 < p` a.e. -/
theorem eVarExpGagliardoSeminorm_const
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 < p z) (c : F) :
    eVarExpGagliardoSeminorm s p w (fun _ ↦ c) Ω μ = 0 :=
  eVarExpGagliardoSeminorm_eq_zero_of_le_one fun r _ ↦ by
    have h0 : ∫⁻ z, ((‖c - c‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) / r) ^ p z
        ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) = 0 :=
      (lintegral_congr_ae ((ae_withDensity_of_ae hp).mono fun _ hpz ↦ by
        simp [ENNReal.zero_rpow_of_pos hpz])).trans lintegral_zero
    rw [h0]; exact zero_le_one
/-- The extended fractional Gagliardo seminorm of `0` vanishes when `0 < p z` a.e. -/
theorem eVarExpGagliardoSeminorm_zero_of_pos
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 < p z) :
    eVarExpGagliardoSeminorm s p w (0 : E → F) Ω μ = 0 :=
  eVarExpGagliardoSeminorm_const hp 0
/-- The extended fractional Gagliardo seminorm of `0` vanishes when `1 ≤ p z` a.e. -/
theorem eVarExpGagliardoSeminorm_zero_of_one_le
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z) :
    eVarExpGagliardoSeminorm s p w (0 : E → F) Ω μ = 0 :=
  eVarExpGagliardoSeminorm_zero_of_pos (hp.mono fun _ hz ↦ zero_lt_one.trans_le hz)
/-- Almost-everywhere congruence invariance of `eVarExpGagliardoSeminorm` on `Ω`. -/
theorem eVarExpGagliardoSeminorm_congr_ae (huv : u =ᵐ[μ.restrict Ω] v) :
    eVarExpGagliardoSeminorm s p w u Ω μ = eVarExpGagliardoSeminorm s p w v Ω μ := by
  have hint : ∀ c : ℝ≥0,
      ∫⁻ z, ((‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) / c) ^ p z
        ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) =
      ∫⁻ z, ((‖v z.1 - v z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) / c) ^ p z
        ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) := fun c ↦ by
    refine lintegral_congr_ae (ae_withDensity_of_ae ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae huv,
      Measure.quasiMeasurePreserving_snd.ae huv] with z hz1 hz2; rw [hz1, hz2]
  simp_rw [eVarExpGagliardoSeminorm_def, hint]
/-- Scalar homogeneity of `eVarExpGagliardoSeminorm` when `0 < p z` a.e. -/
theorem eVarExpGagliardoSeminorm_const_smul_of_pos [NormedField 𝕜] [NormedSpace 𝕜 F]
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 < p z) (k : 𝕜) (u : E → F) :
    eVarExpGagliardoSeminorm s p w (k • u) Ω μ =
      ‖k‖ₑ * eVarExpGagliardoSeminorm s p w u Ω μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [eVarExpGagliardoSeminorm_zero_of_pos hp]
  · have hscale : ∀ (k' : 𝕜) (_ : k' ≠ 0) (v : E → F),
        eVarExpGagliardoSeminorm s p w (k' • v) Ω μ ≤
          ‖k'‖ₑ * eVarExpGagliardoSeminorm s p w v Ω μ := fun k' hk' v ↦ by
      have hk'0 : 0 < ‖k'‖₊ := nnNorm_pos.2 hk'
      have hke0 : ‖k'‖ₑ ≠ 0 := eNorm_ne_zero.2 hk'
      rw [← ENNReal.inv_mul_le_iff hke0 eNorm_ne_top,
        eVarExpGagliardoSeminorm_def, eVarExpGagliardoSeminorm_def]
      refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
      have hint' : ∫⁻ z,
          ((‖(k' • v) z.1 - (k' • v) z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) /
            (‖k'‖₊ * c : ℝ≥0)) ^ p z
          ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) ≤ 1 := by
        refine (lintegral_congr fun z ↦ ?_).trans_le hint
        rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, eNorm_smul, ENNReal.coe_mul,
          ← eNorm_eq_nnNorm, mul_div_assoc, ENNReal.mul_div_mul_left _ _ hke0 eNorm_ne_top]
      exact (mul_le_mul_of_nonneg_left
        (iInf₂_le_of_le (‖k'‖₊ * c) (mul_pos hk'0 hc) (iInf_le _ hint')) zero_le).trans_eq (by
          rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← mul_assoc,
            ENNReal.inv_mul_cancel hke0 eNorm_ne_top, one_mul])
    refine le_antisymm (hscale k hk u) ?_
    exact (inv_smul_smul₀ hk u ▸ mul_le_mul_of_nonneg_left
      (hscale k⁻¹ (inv_ne_zero hk) (k • u)) zero_le).trans_eq
      (by rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hk, eNorm_one, one_mul])
/-- Almost-everywhere congruence invariance of `varExpGagliardoSeminorm` on `Ω`. -/
theorem varExpGagliardoSeminorm_congr_ae (huv : u =ᵐ[μ.restrict Ω] v) :
    varExpGagliardoSeminorm s p w u Ω μ = varExpGagliardoSeminorm s p w v Ω μ := by
  simp only [varExpGagliardoSeminorm_def, eVarExpGagliardoSeminorm_congr_ae huv]
/-- Scalar homogeneity of `varExpGagliardoSeminorm` when `0 < p z` a.e. -/
theorem varExpGagliardoSeminorm_const_smul_of_pos [NormedField 𝕜] [NormedSpace 𝕜 F]
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 < p z) (k : 𝕜) (u : E → F) :
    varExpGagliardoSeminorm s p w (k • u) Ω μ =
      ‖k‖ * varExpGagliardoSeminorm s p w u Ω μ := by
  simp only [varExpGagliardoSeminorm_def, eVarExpGagliardoSeminorm_const_smul_of_pos hp,
    ENNReal.toReal_mul, toReal_eNorm]

end ModularAndSeminorm

section LuxemburgSeminormProperties

variable {E F : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : ℝ} {p : E × E → ℝ} {w : E × E → ℝ≥0∞} {u v : E → F} {Ω : Set E} {μ : Measure E}

private def fracDiffQuot (s : ℝ) (u : E → F) (z : E × E) : F :=
  (dist z.1 z.2 ^ s)⁻¹ • (u z.1 - u z.2)

omit [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] in
private lemma enorm_fracDiffQuot (hs : 0 < s) (u : E → F) (z : E × E) :
    ‖fracDiffQuot s u z‖ₑ = ‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s) := by
  dsimp [fracDiffQuot]
  rcases eq_or_ne z.1 z.2 with hxy | hxy
  · simp [hxy, Real.zero_rpow hs.ne']
  · have hds : 0 < dist z.1 z.2 ^ s := Real.rpow_pos_of_pos (dist_pos.2 hxy) s
    rw [eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hds),
      ENNReal.ofReal_inv_of_pos hds, div_eq_mul_inv, mul_comm]

private lemma aestronglyMeasurable_fracDiffQuot
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    AEStronglyMeasurable (fracDiffQuot s u) ((μ.restrict Ω).prod (μ.restrict Ω)) :=
  ((continuous_dist.measurable.pow_const s).inv.aemeasurable.aestronglyMeasurable).smul
    ((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))

private lemma aestronglyMeasurable_fracDiffQuot_withDensity
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    AEStronglyMeasurable (fracDiffQuot s u)
      (((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) :=
  (aestronglyMeasurable_fracDiffQuot hu).mono_ac (withDensity_absolutelyContinuous _ _)

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
private lemma varExpGagliardoModular_eq_varExpModular (hs : 0 < s) :
    varExpGagliardoModular s p w u Ω μ =
      varExpModular p (fracDiffQuot s u)
        (((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) := by
  rw [varExpGagliardoModular_def, varExpModular_def]; simp_rw [enorm_fracDiffQuot hs]

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
private lemma eVarExpGagliardoSeminorm_eq_eVarExpNorm (hs : 0 < s) :
    eVarExpGagliardoSeminorm s p w u Ω μ =
      eVarExpNorm p (fracDiffQuot s u)
        (((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) := by
  simp_rw [eVarExpGagliardoSeminorm_def, eVarExpNorm_def, enorm_fracDiffQuot hs]

/-- Weighted product-measure density representation of `varExpGagliardoModular`. -/
theorem varExpGagliardoModular_eq_lintegral_prod (hs : 0 < s)
    (hw_meas : AEMeasurable w ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    varExpGagliardoModular s p w u Ω μ =
      ∫⁻ z, w z * (‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z
        ∂((μ.restrict Ω).prod (μ.restrict Ω)) := by
  rw [varExpGagliardoModular_eq_varExpModular hs,
    varExpModular_withDensity hw_meas hp_meas (aestronglyMeasurable_fracDiffQuot hu)]
  simp_rw [enorm_fracDiffQuot hs]

private lemma aemeasurable_fracDiffQuot_enorm (hs : 0 < s)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    AEMeasurable (fun z : E × E ↦ ‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s))
      ((μ.restrict Ω).prod (μ.restrict Ω)) := by
  simp_rw [← enorm_fracDiffQuot hs]; exact (aestronglyMeasurable_fracDiffQuot hu).eNorm

/-- Tonelli iterated-integral representation of `varExpGagliardoModular`. -/
theorem varExpGagliardoModular_eq_lintegral_lintegral (hs : 0 < s) [SFinite μ]
    (hw_meas : AEMeasurable w ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    varExpGagliardoModular s p w u Ω μ =
      ∫⁻ x in Ω, ∫⁻ y in Ω,
        w (x, y) * (‖u x - u y‖ₑ / ENNReal.ofReal (dist x y ^ s)) ^ p (x, y) ∂μ ∂μ := by
  rw [varExpGagliardoModular_eq_lintegral_prod hs hw_meas hp_meas hu, Measure.prod_restrict,
    setLIntegral_prod _ (by
      rw [← Measure.prod_restrict]
      exact hw_meas.mul ((aemeasurable_fracDiffQuot_enorm hs hu).pow hp_meas))]

/-- **Euclidean Gagliardo modular formula**: with `euclideanGagliardoWeight d`,
`varExpGagliardoModular` equals the classical double integral
`∫⁻ x in Ω, ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ p (x, y) / ofReal (dist x y ^ (d + s * p (x, y)))`. -/
theorem varExpGagliardoModular_euclideanGagliardoWeight {d : ℝ} (hs : 0 < s) [SFinite μ]
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_pos : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 < p z)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    varExpGagliardoModular s p (euclideanGagliardoWeight d) u Ω μ =
      ∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖u x - u y‖ₑ ^ p (x, y) / ENNReal.ofReal (dist x y ^ (d + s * p (x, y))) ∂μ ∂μ := by
  have hw_meas : AEMeasurable (euclideanGagliardoWeight (E := E) d)
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    (measurable_euclideanGagliardoWeight d).aemeasurable
  rw [varExpGagliardoModular_eq_lintegral_prod hs hw_meas hp_meas hu]
  have hpt : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)),
      euclideanGagliardoWeight d z *
          (‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z =
        ‖u z.1 - u z.2‖ₑ ^ p z / ENNReal.ofReal (dist z.1 z.2 ^ (d + s * p z)) := by
    filter_upwards [hp_pos] with z hpz
    rcases eq_or_ne z.1 z.2 with hxy | hxy
    · simp [hxy, ENNReal.zero_rpow_of_pos hpz]
    · have hd0 : 0 < dist z.1 z.2 := dist_pos.2 hxy
      have hds0 : 0 < dist z.1 z.2 ^ s := Real.rpow_pos_of_pos hd0 s
      have hdd0 : 0 < dist z.1 z.2 ^ d := Real.rpow_pos_of_pos hd0 d
      rw [euclideanGagliardoWeight_def, ENNReal.div_rpow_of_nonneg _ _ hpz.le,
        ENNReal.ofReal_rpow_of_pos hds0, ← Real.rpow_mul hd0.le, div_eq_mul_inv, div_eq_mul_inv,
        mul_left_comm, ← ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hdd0).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hdd0.le, ← Real.rpow_add hd0]
  rw [lintegral_congr_ae hpt, Measure.prod_restrict, setLIntegral_prod _ (by
    rw [← Measure.prod_restrict]
    exact (hw_meas.mul ((aemeasurable_fracDiffQuot_enorm hs hu).pow hp_meas)).congr hpt)]

/-- **Threshold attainment for `eVarExpGagliardoSeminorm`**: for `0 < c`,
`eVarExpGagliardoSeminorm s p w u Ω μ ≤ c` iff the scaled weighted modular is at most `1`. -/
theorem eVarExpGagliardoSeminorm_le_coe_iff (hs : 0 < s)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_nn : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 ≤ p z)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) {c : ℝ≥0} (hc : 0 < c) :
    eVarExpGagliardoSeminorm s p w u Ω μ ≤ (c : ℝ≥0∞) ↔
      ∫⁻ z, ((‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) / c) ^ p z
        ∂(((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w) ≤ 1 := by
  rw [eVarExpGagliardoSeminorm_eq_eVarExpNorm hs,
    eVarExpNorm_le_coe_iff (hp_meas.mono_ac (withDensity_absolutelyContinuous _ _))
      (ae_withDensity_of_ae hp_nn) (aestronglyMeasurable_fracDiffQuot_withDensity hu) hc]
  simp_rw [enorm_fracDiffQuot hs]

/-- **Unit-ball characterization**:
`eVarExpGagliardoSeminorm s p w u Ω μ ≤ 1 ↔ varExpGagliardoModular s p w u Ω μ ≤ 1`. -/
theorem eVarExpGagliardoSeminorm_le_one_iff (hs : 0 < s)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_nn : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 ≤ p z)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    eVarExpGagliardoSeminorm s p w u Ω μ ≤ 1 ↔ varExpGagliardoModular s p w u Ω μ ≤ 1 := by
  simpa [varExpGagliardoModular_def] using
    eVarExpGagliardoSeminorm_le_coe_iff hs hp_meas hp_nn hu zero_lt_one

/-- **Triangle inequality for `eVarExpGagliardoSeminorm`** whenever `1 ≤ p z` a.e. on `Ω × Ω`. -/
theorem eVarExpGagliardoSeminorm_add_le (hs : 0 < s)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_one : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)
    (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hv : AEStronglyMeasurable v (μ.restrict Ω)) :
    eVarExpGagliardoSeminorm s p w (u + v) Ω μ ≤
      eVarExpGagliardoSeminorm s p w u Ω μ + eVarExpGagliardoSeminorm s p w v Ω μ := by
  have hlin : fracDiffQuot s (u + v) = fracDiffQuot s u + fracDiffQuot s v := by
    ext z; simp only [fracDiffQuot, Pi.add_apply]; rw [← smul_add]; congr 1; abel
  rw [eVarExpGagliardoSeminorm_eq_eVarExpNorm hs, eVarExpGagliardoSeminorm_eq_eVarExpNorm hs,
    eVarExpGagliardoSeminorm_eq_eVarExpNorm hs, hlin]
  exact eVarExpNorm_add_le (hp_meas.mono_ac (withDensity_absolutelyContinuous _ _))
    (ae_withDensity_of_ae hp_one)
    (aestronglyMeasurable_fracDiffQuot_withDensity hu)
    (aestronglyMeasurable_fracDiffQuot_withDensity hv)

/-- **Triangle inequality for `varExpGagliardoSeminorm`** whenever `1 ≤ p z` a.e. on `Ω × Ω`. -/
theorem varExpGagliardoSeminorm_add_le (hs : 0 < s)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_one : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) (hv : AEStronglyMeasurable v (μ.restrict Ω))
    (hu_top : eVarExpGagliardoSeminorm s p w u Ω μ ≠ ∞)
    (hv_top : eVarExpGagliardoSeminorm s p w v Ω μ ≠ ∞) :
    varExpGagliardoSeminorm s p w (u + v) Ω μ ≤
      varExpGagliardoSeminorm s p w u Ω μ + varExpGagliardoSeminorm s p w v Ω μ := by
  rw [varExpGagliardoSeminorm_def, varExpGagliardoSeminorm_def, varExpGagliardoSeminorm_def,
    ← ENNReal.toReal_add hu_top hv_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu_top, hv_top⟩)
    (eVarExpGagliardoSeminorm_add_le hs hp_meas hp_one hu hv)

end LuxemburgSeminormProperties

section SandwichAndConstantConsistency

variable {E F : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s pMinus pPlus : ℝ} {p : E × E → ℝ} {w : E × E → ℝ≥0∞} {u : E → F} {Ω : Set E} {μ : Measure E}

omit [OpensMeasurableSpace E] [SecondCountableTopology E] in
/-- **Finite fractional modular implies finite fractional Luxemburg seminorm**
when `1 ≤ p z` a.e. on `Ω × Ω`. -/
theorem eVarExpGagliardoSeminorm_lt_top_of_varExpGagliardoModular_lt_top (hs : 0 < s)
    (hp_one : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)
    (hmod : varExpGagliardoModular s p w u Ω μ < ∞) :
    eVarExpGagliardoSeminorm s p w u Ω μ < ∞ := by
  rw [eVarExpGagliardoSeminorm_eq_eVarExpNorm hs]
  rw [varExpGagliardoModular_eq_varExpModular hs] at hmod
  exact eVarExpNorm_lt_top_of_varExpModular_lt_top (ae_withDensity_of_ae hp_one) hmod

/-- **Norm–modular lower sandwich (extended)** for `[u]_{s, p(·,·), w}`. -/
theorem min_rpow_varExpGagliardoModular_le_eVarExpGagliardoSeminorm (hs : 0 < s)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω))) (hpm : 0 < pMinus)
    (hp_bounds : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), pMinus ≤ p z ∧ p z ≤ pPlus)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    min (varExpGagliardoModular s p w u Ω μ ^ pMinus⁻¹)
        (varExpGagliardoModular s p w u Ω μ ^ pPlus⁻¹) ≤
      eVarExpGagliardoSeminorm s p w u Ω μ := by
  rw [varExpGagliardoModular_eq_varExpModular hs, eVarExpGagliardoSeminorm_eq_eVarExpNorm hs]
  exact min_rpow_varExpModular_le_eVarExpNorm
    (hp_meas.mono_ac (withDensity_absolutelyContinuous _ _)) hpm
    (ae_withDensity_of_ae hp_bounds) (aestronglyMeasurable_fracDiffQuot_withDensity hu)
/-- **Norm–modular upper sandwich (extended)** for `[u]_{s, p(·,·), w}`. -/
theorem eVarExpGagliardoSeminorm_le_max_rpow_varExpGagliardoModular (hs : 0 < s)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω))) (hpm : 0 < pMinus)
    (hp_bounds : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), pMinus ≤ p z ∧ p z ≤ pPlus)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    eVarExpGagliardoSeminorm s p w u Ω μ ≤
      max (varExpGagliardoModular s p w u Ω μ ^ pMinus⁻¹)
          (varExpGagliardoModular s p w u Ω μ ^ pPlus⁻¹) := by
  rw [varExpGagliardoModular_eq_varExpModular hs, eVarExpGagliardoSeminorm_eq_eVarExpNorm hs]
  exact eVarExpNorm_le_max_rpow_varExpModular
    (hp_meas.mono_ac (withDensity_absolutelyContinuous _ _)) hpm
    (ae_withDensity_of_ae hp_bounds) (aestronglyMeasurable_fracDiffQuot_withDensity hu)
/-- **Real norm–modular lower sandwich** for `[u]_{s, p(·,·), w}`. -/
theorem min_rpow_varExpGagliardoModular_le_varExpGagliardoSeminorm (hs : 0 < s)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω))) (hpm : 0 < pMinus)
    (hp_bounds : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), pMinus ≤ p z ∧ p z ≤ pPlus)
    (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hmod : varExpGagliardoModular s p w u Ω μ < ∞) :
    min ((varExpGagliardoModular s p w u Ω μ).toReal ^ pMinus⁻¹)
        ((varExpGagliardoModular s p w u Ω μ).toReal ^ pPlus⁻¹) ≤
      varExpGagliardoSeminorm s p w u Ω μ := by
  rw [varExpGagliardoSeminorm_def, varExpGagliardoModular_eq_varExpModular hs,
    eVarExpGagliardoSeminorm_eq_eVarExpNorm hs, ← varExpNorm_def]
  rw [varExpGagliardoModular_eq_varExpModular hs] at hmod
  exact min_rpow_varExpModular_le_varExpNorm
    (hp_meas.mono_ac (withDensity_absolutelyContinuous _ _)) hpm
    (ae_withDensity_of_ae hp_bounds) (aestronglyMeasurable_fracDiffQuot_withDensity hu) hmod
/-- **Real norm–modular upper sandwich** for `[u]_{s, p(·,·), w}`. -/
theorem varExpGagliardoSeminorm_le_max_rpow_varExpGagliardoModular (hs : 0 < s)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω))) (hpm : 0 < pMinus)
    (hp_bounds : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), pMinus ≤ p z ∧ p z ≤ pPlus)
    (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hmod : varExpGagliardoModular s p w u Ω μ < ∞) :
    varExpGagliardoSeminorm s p w u Ω μ ≤
      max ((varExpGagliardoModular s p w u Ω μ).toReal ^ pMinus⁻¹)
          ((varExpGagliardoModular s p w u Ω μ).toReal ^ pPlus⁻¹) := by
  rw [varExpGagliardoSeminorm_def, varExpGagliardoModular_eq_varExpModular hs,
    eVarExpGagliardoSeminorm_eq_eVarExpNorm hs, ← varExpNorm_def]
  rw [varExpGagliardoModular_eq_varExpModular hs] at hmod
  exact varExpNorm_le_max_rpow_varExpModular
    (hp_meas.mono_ac (withDensity_absolutelyContinuous _ _)) hpm
    (ae_withDensity_of_ae hp_bounds) (aestronglyMeasurable_fracDiffQuot_withDensity hu) hmod
/-- **Equivalence of finite fractional seminorm and finite fractional modular**
under `1 ≤ pMinus ≤ p z ≤ pPlus` a.e. on `Ω × Ω`. -/
theorem eVarExpGagliardoSeminorm_lt_top_iff_varExpGagliardoModular_lt_top (hs : 0 < s)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω))) (hpm : 1 ≤ pMinus)
    (hp_bounds : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), pMinus ≤ p z ∧ p z ≤ pPlus)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    eVarExpGagliardoSeminorm s p w u Ω μ < ∞ ↔ varExpGagliardoModular s p w u Ω μ < ∞ := by
  rw [eVarExpGagliardoSeminorm_eq_eVarExpNorm hs, varExpGagliardoModular_eq_varExpModular hs]
  exact eVarExpNorm_lt_top_iff_varExpModular_lt_top
    (hp_meas.mono_ac (withDensity_absolutelyContinuous _ _)) hpm
    (ae_withDensity_of_ae hp_bounds) (aestronglyMeasurable_fracDiffQuot_withDensity hu)
/-- **Constant-exponent consistency (extended seminorm)**: when `p ≡ r` (`1 ≤ r`),
`eVarExpGagliardoSeminorm s (fun _ ↦ r) w u Ω μ` recovers `(varExpGagliardoModular ...) ^ r⁻¹`. -/
theorem eVarExpGagliardoSeminorm_const_exponent {r : ℝ} (hs : 0 < s) (hr : 1 ≤ r)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    eVarExpGagliardoSeminorm s (fun _ ↦ r) w u Ω μ =
      (varExpGagliardoModular s (fun _ ↦ r) w u Ω μ) ^ r⁻¹ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [eVarExpGagliardoSeminorm_eq_eVarExpNorm hs, varExpGagliardoModular_eq_varExpModular hs,
    eVarExpNorm_const hr (aestronglyMeasurable_fracDiffQuot_withDensity hu),
    eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
      (aestronglyMeasurable_fracDiffQuot_withDensity hu),
    ENNReal.toReal_ofReal hr0.le, eLpNorm'_eq_lintegral_eNorm, varExpModular_def, one_div]
/-- **Constant-exponent consistency (real seminorm)**: when `p ≡ r` (`1 ≤ r`),
`varExpGagliardoSeminorm s (fun _ ↦ r) w u Ω μ` equals
`(varExpGagliardoModular s (fun _ ↦ r) w u Ω μ).toReal ^ r⁻¹`. -/
theorem varExpGagliardoSeminorm_const_exponent {r : ℝ} (hs : 0 < s) (hr : 1 ≤ r)
    (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    varExpGagliardoSeminorm s (fun _ ↦ r) w u Ω μ =
      (varExpGagliardoModular s (fun _ ↦ r) w u Ω μ).toReal ^ r⁻¹ := by
  rw [varExpGagliardoSeminorm_def, eVarExpGagliardoSeminorm_const_exponent hs hr hu,
    ENNReal.toReal_rpow]
/-- **Classical Euclidean `W^{s, r}` Gagliardo seminorm recovery**: for constant `p ≡ r ≥ 1` and
`euclideanGagliardoWeight d`, `eVarExpGagliardoSeminorm` equals
`(∫⁻ x in Ω, ∫⁻ y in Ω, ‖u x - u y‖ₑ ^ r / ofReal (dist x y ^ (d + s * r)) ∂μ ∂μ) ^ r⁻¹`. -/
theorem eVarExpGagliardoSeminorm_const_exponent_euclidean {d r : ℝ} (hs : 0 < s) (hr : 1 ≤ r)
    [SFinite μ] (hu : AEStronglyMeasurable u (μ.restrict Ω)) :
    eVarExpGagliardoSeminorm s (fun _ ↦ r) (euclideanGagliardoWeight d) u Ω μ =
      (∫⁻ x in Ω, ∫⁻ y in Ω,
        ‖u x - u y‖ₑ ^ r / ENNReal.ofReal (dist x y ^ (d + s * r)) ∂μ ∂μ) ^ r⁻¹ := by
  rw [eVarExpGagliardoSeminorm_const_exponent hs hr hu,
    varExpGagliardoModular_euclideanGagliardoWeight hs aemeasurable_const
      (ae_of_all _ fun _ ↦ zero_lt_one.trans_le hr) hu]

end SandwichAndConstantConsistency

section MembershipAndQuotientSpace

section Membership

variable {E 𝕜 F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [SeminormedAddCommGroup F]

/-- Membership in the weighted variable exponent fractional Sobolev space
`W^{s, q(·), p(·,·), w}(Ω; μ)`. -/
def MemVarExpWsp (s : ℝ) (q : E → ℝ) (p : E × E → ℝ) (w : E × E → ℝ≥0∞) (u : E → F) (Ω : Set E)
    (μ : Measure E) : Prop :=
  MemVarExpLp q u (μ.restrict Ω) ∧ eVarExpGagliardoSeminorm s p w u Ω μ < ∞

variable {s : ℝ} {q : E → ℝ} {p : E × E → ℝ} {w : E × E → ℝ≥0∞} {u v : E → F} {Ω : Set E}
  {μ : Measure E}

/-- Equivalence characterization of `PaperLib.MeasureTheory.MemVarExpWsp`. -/
@[simp, grind =] theorem memVarExpWsp_iff :
    MemVarExpWsp s q p w u Ω μ ↔
      MemVarExpLp q u (μ.restrict Ω) ∧ eVarExpGagliardoSeminorm s p w u Ω μ < ∞ := Iff.rfl
/-- Every function in `MemVarExpWsp` belongs to `MemVarExpLp q u (μ.restrict Ω)`. -/
theorem MemVarExpWsp.memVarExpLp (hu : MemVarExpWsp s q p w u Ω μ) :
    MemVarExpLp q u (μ.restrict Ω) := hu.1
/-- Every function in `MemVarExpWsp` is `(μ.restrict Ω)`-a.e. strongly measurable. -/
theorem MemVarExpWsp.aestronglyMeasurable (hu : MemVarExpWsp s q p w u Ω μ) :
    AEStronglyMeasurable u (μ.restrict Ω) := hu.1.aestronglyMeasurable
/-- Every function in `MemVarExpWsp` has finite extended Lebesgue Luxemburg norm on `Ω`. -/
theorem MemVarExpWsp.eVarExpNorm_lt_top (hu : MemVarExpWsp s q p w u Ω μ) :
    eVarExpNorm q u (μ.restrict Ω) < ∞ := hu.1.eVarExpNorm_lt_top
/-- Every function in `MemVarExpWsp` has finite extended fractional Gagliardo seminorm. -/
theorem MemVarExpWsp.eVarExpGagliardoSeminorm_lt_top (hu : MemVarExpWsp s q p w u Ω μ) :
    eVarExpGagliardoSeminorm s p w u Ω μ < ∞ := hu.2
/-- Membership in `MemVarExpWsp` is invariant under `(μ.restrict Ω)`-a.e. equality. -/
theorem MemVarExpWsp.congr_ae (hu : MemVarExpWsp s q p w u Ω μ)
    (huv : u =ᵐ[μ.restrict Ω] v) : MemVarExpWsp s q p w v Ω μ :=
  ⟨hu.1.congr_ae huv, by rw [← eVarExpGagliardoSeminorm_congr_ae huv]; exact hu.2⟩
/-- The zero function belongs to `MemVarExpWsp` when `0 < q x` and `0 < p z` a.e. -/
theorem MemVarExpWsp.zero (hq : ∀ᵐ x ∂(μ.restrict Ω), 0 < q x)
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 < p z) :
    MemVarExpWsp s q p w (0 : E → F) Ω μ :=
  ⟨MemVarExpLp.zero hq, by simp [eVarExpGagliardoSeminorm_zero_of_pos hp]⟩
/-- Closure of `MemVarExpWsp` under negation. -/
theorem MemVarExpWsp.neg (hu : MemVarExpWsp s q p w u Ω μ) : MemVarExpWsp s q p w (-u) Ω μ :=
  ⟨hu.1.neg, by simpa using hu.2⟩
/-- Closure of `MemVarExpWsp` under scalar multiplication. -/
theorem MemVarExpWsp.const_smul [NormedField 𝕜] [NormedSpace 𝕜 F]
    (hq : ∀ᵐ x ∂(μ.restrict Ω), 0 < q x)
    (hp : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 0 < p z)
    (k : 𝕜) (hu : MemVarExpWsp s q p w u Ω μ) : MemVarExpWsp s q p w (k • u) Ω μ :=
  ⟨hu.1.const_smul hq k,
    (eVarExpGagliardoSeminorm_const_smul_of_pos hp k u).trans_lt
      (ENNReal.mul_lt_top eNorm_lt_top hu.2)⟩

end Membership

section MetricMembership

variable {E 𝕜 F : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : ℝ} {q : E → ℝ} {p : E × E → ℝ} {w : E × E → ℝ≥0∞} {u v : E → F} {Ω : Set E} {μ : Measure E}

/-- Closure of `MemVarExpWsp` under addition. -/
theorem MemVarExpWsp.add (hs : 0 < s)
    (hq_meas : AEMeasurable q (μ.restrict Ω)) (hq_one : ∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_one : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)
    (hu : MemVarExpWsp s q p w u Ω μ) (hv : MemVarExpWsp s q p w v Ω μ) :
    MemVarExpWsp s q p w (u + v) Ω μ :=
  ⟨hu.1.add hq_meas hq_one hv.1,
    (eVarExpGagliardoSeminorm_add_le hs hp_meas hp_one hu.aestronglyMeasurable
      hv.aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.2 ⟨hu.2, hv.2⟩)⟩

/-- Closure of `MemVarExpWsp` under subtraction. -/
theorem MemVarExpWsp.sub (hs : 0 < s)
    (hq_meas : AEMeasurable q (μ.restrict Ω)) (hq_one : ∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_one : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)
    (hu : MemVarExpWsp s q p w u Ω μ) (hv : MemVarExpWsp s q p w v Ω μ) :
    MemVarExpWsp s q p w (u - v) Ω μ := by
  simpa [sub_eq_add_neg] using hu.add hs hq_meas hq_one hp_meas hp_one hv.neg

/-- **Modular characterization of `MemVarExpWsp`** under two-sided essential bounds. -/
theorem memVarExpWsp_iff_varExpGagliardoModular_lt_top (hs : 0 < s)
    {qMinus qPlus pMinus pPlus : ℝ}
    (hq_meas : AEMeasurable q (μ.restrict Ω)) (hqm : 1 ≤ qMinus)
    (hq_bounds : ∀ᵐ x ∂(μ.restrict Ω), qMinus ≤ q x ∧ q x ≤ qPlus)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω))) (hpm : 1 ≤ pMinus)
    (hp_bounds : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), pMinus ≤ p z ∧ p z ≤ pPlus) :
    MemVarExpWsp s q p w u Ω μ ↔
      AEStronglyMeasurable u (μ.restrict Ω) ∧
        varExpModular q u (μ.restrict Ω) < ∞ ∧ varExpGagliardoModular s p w u Ω μ < ∞ := by
  rw [memVarExpWsp_iff, memVarExpLp_iff_varExpModular_lt_top hq_meas hqm hq_bounds]
  have hiff := fun (hu : AEStronglyMeasurable u (μ.restrict Ω)) ↦
    eVarExpGagliardoSeminorm_lt_top_iff_varExpGagliardoModular_lt_top
      (w := w) hs hp_meas hpm hp_bounds hu
  exact ⟨fun ⟨⟨hu, hqmod⟩, hpnorm⟩ ↦ ⟨hu, hqmod, (hiff hu).1 hpnorm⟩,
    fun ⟨hu, hqmod, hpmod⟩ ↦ ⟨⟨hu, hqmod⟩, (hiff hu).2 hpmod⟩⟩

/-- **Constant-exponent membership consistency**: for `p ≡ q ≡ r` (`1 ≤ r`) and `0 < s`,
`MemVarExpWsp s (fun _ ↦ r) (fun _ ↦ r) w u Ω μ` is equivalent to
`MemLp u (.ofReal r) (μ.restrict Ω)` together with finiteness of the weighted Gagliardo modular. -/
theorem memVarExpWsp_const_exponent_iff {r : ℝ} (hs : 0 < s) (hr : 1 ≤ r) :
    MemVarExpWsp s (fun _ ↦ r) (fun _ ↦ r) w u Ω μ ↔
      MemLp u (ENNReal.ofReal r) (μ.restrict Ω) ∧
        varExpGagliardoModular s (fun _ ↦ r) w u Ω μ < ∞ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [memVarExpWsp_iff, memVarExpLp_const_iff hr]
  refine ⟨fun ⟨hlp, hsem⟩ ↦ ⟨hlp, ?_⟩, fun ⟨hlp, hmod⟩ ↦ ⟨hlp, ?_⟩⟩
  · rw [eVarExpGagliardoSeminorm_const_exponent hs hr hlp.aestronglyMeasurable] at hsem
    exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.2 hr0)).1 hsem
  · rw [eVarExpGagliardoSeminorm_const_exponent hs hr hlp.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (inv_pos.2 hr0).le hmod.ne

variable (𝕜 F) in
/-- **Variable exponent fractional Sobolev space as a `𝕜`-linear submodule of `E → F`.** -/
def varExpWspSubmodule [NormedField 𝕜] [NormedSpace 𝕜 F] (hs : 0 < s)
    (hq_meas : AEMeasurable q (μ.restrict Ω)) (hq_one : ∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_one : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z) : Submodule 𝕜 (E → F) where
  carrier := {u | MemVarExpWsp s q p w u Ω μ}
  zero_mem' := MemVarExpWsp.zero (hq_one.mono fun _ hx ↦ zero_lt_one.trans_le hx)
    (hp_one.mono fun _ hz ↦ zero_lt_one.trans_le hz)
  add_mem' hu hv := hu.add hs hq_meas hq_one hp_meas hp_one hv
  smul_mem' k _ hu := hu.const_smul (hq_one.mono fun _ hx ↦ zero_lt_one.trans_le hx)
    (hp_one.mono fun _ hz ↦ zero_lt_one.trans_le hz) k

/-- Membership characterization for `PaperLib.MeasureTheory.varExpWspSubmodule`. -/
@[simp, grind =] theorem mem_varExpWspSubmodule_iff [NormedField 𝕜] [NormedSpace 𝕜 F]
    (hs : 0 < s) (hq_meas : AEMeasurable q (μ.restrict Ω))
    (hq_one : ∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)
    (hp_meas : AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))
    (hp_one : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z) :
    u ∈ varExpWspSubmodule 𝕜 F (w := w) hs hq_meas hq_one hp_meas hp_one ↔
      MemVarExpWsp s q p w u Ω μ := Iff.rfl

end MetricMembership

section Quotient

/-- The quotient variable exponent fractional Sobolev space `VarExpWsp F s q p w Ω μ` of
`(μ.restrict Ω)`-a.e. equivalence classes in `E →ₘ[μ.restrict Ω] F` having finite Lebesgue
Luxemburg norm and finite weighted fractional Gagliardo seminorm. -/
def VarExpWsp {E : Type*} (F : Type*) [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (s : ℝ) (q : E → ℝ) (p : E × E → ℝ) (w : E × E → ℝ≥0∞) (Ω : Set E)
    (μ : Measure E := by volume_tac)
    [hs : Fact (0 < s)]
    [hq_meas : Fact (AEMeasurable q (μ.restrict Ω))]
    [hq_one : Fact (∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)]
    [hp_meas : Fact (AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))]
    [hp_one : Fact (∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)] :
    AddSubgroup (E →ₘ[μ.restrict Ω] F) where
  carrier := {u | eVarExpNorm q u (μ.restrict Ω) < ∞ ∧ eVarExpGagliardoSeminorm s p w u Ω μ < ∞}
  zero_mem' := ⟨by
    simp [eVarExpNorm_congr_ae AEEqFun.coeFn_zero, eVarExpNorm_zero_of_one_le hq_one.out], by
    simp [eVarExpGagliardoSeminorm_congr_ae AEEqFun.coeFn_zero,
      eVarExpGagliardoSeminorm_zero_of_one_le hp_one.out]⟩
  add_mem' {u v} hu hv := ⟨by
    rw [eVarExpNorm_congr_ae (AEEqFun.coeFn_add u v)]
    exact (eVarExpNorm_add_le hq_meas.out hq_one.out u.aestronglyMeasurable
      v.aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.2 ⟨hu.1, hv.1⟩), by
    rw [eVarExpGagliardoSeminorm_congr_ae (AEEqFun.coeFn_add u v)]
    exact (eVarExpGagliardoSeminorm_add_le hs.out hp_meas.out hp_one.out
      u.aestronglyMeasurable v.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.2 ⟨hu.2, hv.2⟩)⟩
  neg_mem' {u} hu :=
    ⟨by simpa [eVarExpNorm_congr_ae (AEEqFun.coeFn_neg u)] using hu.1,
     by simpa [eVarExpGagliardoSeminorm_congr_ae (AEEqFun.coeFn_neg u)] using hu.2⟩

section Interface

section ToVarExpWsp

variable {E F : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : ℝ} {q : E → ℝ} {p : E × E → ℝ} {w : E × E → ℝ≥0∞} {Ω : Set E} {μ : Measure E}

/-- Construct an element of `VarExpWsp F s q p w Ω μ` from a `MemVarExpWsp` representative. -/
def MemVarExpWsp.toVarExpWsp (u : E → F) (hu : MemVarExpWsp s q p w u Ω μ) [hs : Fact (0 < s)]
    [hq_meas : Fact (AEMeasurable q (μ.restrict Ω))]
    [hq_one : Fact (∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)]
    [hp_meas : Fact (AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))]
    [hp_one : Fact (∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)] :
    VarExpWsp F s q p w Ω μ :=
  ⟨AEEqFun.mk u hu.aestronglyMeasurable, ⟨by
    simpa [eVarExpNorm_congr_ae (AEEqFun.coeFn_mk u hu.aestronglyMeasurable)]
      using hu.eVarExpNorm_lt_top, by
    simpa [eVarExpGagliardoSeminorm_congr_ae (AEEqFun.coeFn_mk u hu.aestronglyMeasurable)]
      using hu.eVarExpGagliardoSeminorm_lt_top⟩⟩

end ToVarExpWsp

variable {E 𝕜 F : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : ℝ} {q : E → ℝ} {p : E × E → ℝ} {w : E × E → ℝ≥0∞} {Ω : Set E} {μ : Measure E}
  {hs : Fact (0 < s)} {hq_meas : Fact (AEMeasurable q (μ.restrict Ω))}
  {hq_one : Fact (∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)}
  {hp_meas : Fact (AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))}
  {hp_one : Fact (∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)}

namespace VarExpWsp

/-- Coercion of `VarExpWsp F s q p w Ω μ` to its canonical `AEEqFun` representative. -/
instance instCoeFun : CoeFun (VarExpWsp F s q p w Ω μ) (fun _ ↦ E → F) :=
  ⟨fun u ↦ ((u : E →ₘ[μ.restrict Ω] F) : E → F)⟩
/-- Almost-everywhere extensionality on `VarExpWsp F s q p w Ω μ`. -/
@[ext high] theorem ext {u v : VarExpWsp F s q p w Ω μ} (h : (u : E → F) =ᵐ[μ.restrict Ω] v) :
    u = v := by ext; exact h
/-- Membership characterization for `VarExpWsp F s q p w Ω μ`. -/
@[simp, grind =] theorem mem_iff {u : E →ₘ[μ.restrict Ω] F} :
    u ∈ VarExpWsp F s q p w Ω μ ↔
      eVarExpNorm q u (μ.restrict Ω) < ∞ ∧ eVarExpGagliardoSeminorm s p w u Ω μ < ∞ := Iff.rfl
/-- Every element of `VarExpWsp F s q p w Ω μ` has finite extended Lebesgue Luxemburg norm. -/
theorem eVarExpNorm_lt_top (u : VarExpWsp F s q p w Ω μ) : eVarExpNorm q u (μ.restrict Ω) < ∞ :=
  u.prop.1
/-- Every element of `VarExpWsp F s q p w Ω μ` has non-top extended Lebesgue Luxemburg norm. -/
theorem eVarExpNorm_ne_top (u : VarExpWsp F s q p w Ω μ) : eVarExpNorm q u (μ.restrict Ω) ≠ ∞ :=
  (eVarExpNorm_lt_top u).ne
/-- Every element of `VarExpWsp F s q p w Ω μ` has finite extended Gagliardo seminorm. -/
theorem eVarExpGagliardoSeminorm_lt_top (u : VarExpWsp F s q p w Ω μ) :
    eVarExpGagliardoSeminorm s p w u Ω μ < ∞ := u.prop.2
/-- Every element of `VarExpWsp F s q p w Ω μ` has non-top extended Gagliardo seminorm. -/
theorem eVarExpGagliardoSeminorm_ne_top (u : VarExpWsp F s q p w Ω μ) :
    eVarExpGagliardoSeminorm s p w u Ω μ ≠ ∞ := (eVarExpGagliardoSeminorm_lt_top u).ne
/-- Representatives of `VarExpWsp F s q p w Ω μ` are strongly measurable. -/
@[fun_prop] protected theorem stronglyMeasurable (u : VarExpWsp F s q p w Ω μ) :
    StronglyMeasurable u := u.val.stronglyMeasurable
/-- Representatives of `VarExpWsp F s q p w Ω μ` are `(μ.restrict Ω)`-a.e. strongly measurable. -/
@[fun_prop] protected theorem aestronglyMeasurable (u : VarExpWsp F s q p w Ω μ) :
    AEStronglyMeasurable u (μ.restrict Ω) := u.val.aestronglyMeasurable
/-- Every element of `VarExpWsp F s q p w Ω μ` satisfies `MemVarExpWsp`. -/
protected theorem memVarExpWsp (u : VarExpWsp F s q p w Ω μ) : MemVarExpWsp s q p w u Ω μ :=
  memVarExpWsp_iff.2 ⟨memVarExpLp_iff.2 ⟨VarExpWsp.aestronglyMeasurable u, eVarExpNorm_lt_top u⟩,
    eVarExpGagliardoSeminorm_lt_top u⟩
/-- Canonical forgetful embedding of `VarExpWsp F s q p w Ω μ` into `VarExpLp`. -/
def toVarExpLp (u : VarExpWsp F s q p w Ω μ) :
    @VarExpLp E F _ _ q (μ.restrict Ω) hq_meas hq_one :=
  ⟨(u : E →ₘ[μ.restrict Ω] F), VarExpLp.mem_iff.2 u.prop.1⟩
/-- Representative of `0` in `VarExpWsp F s q p w Ω μ`. -/
theorem coeFn_zero : ⇑(0 : VarExpWsp F s q p w Ω μ) =ᵐ[μ.restrict Ω] 0 := AEEqFun.coeFn_zero
/-- Representative of `-u` in `VarExpWsp F s q p w Ω μ`. -/
theorem coeFn_neg (u : VarExpWsp F s q p w Ω μ) : ⇑(-u) =ᵐ[μ.restrict Ω] -u := AEEqFun.coeFn_neg _
/-- Representative of `u + v` in `VarExpWsp F s q p w Ω μ`. -/
theorem coeFn_add (u v : VarExpWsp F s q p w Ω μ) : ⇑(u + v) =ᵐ[μ.restrict Ω] u + v :=
  AEEqFun.coeFn_add _ _
/-- Representative of `u - v` in `VarExpWsp F s q p w Ω μ`. -/
theorem coeFn_sub (u v : VarExpWsp F s q p w Ω μ) : ⇑(u - v) =ᵐ[μ.restrict Ω] u - v :=
  AEEqFun.coeFn_sub _ _

section OfMem
variable [Fact (0 < s)] [Fact (AEMeasurable q (μ.restrict Ω))]
  [Fact (∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)]
  [Fact (AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))]
  [Fact (∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)]

/-- Representative of `hu.toVarExpWsp u`. -/
theorem coeFn_toVarExpWsp {u : E → F} (hu : MemVarExpWsp s q p w u Ω μ) :
    ⇑(hu.toVarExpWsp u) =ᵐ[μ.restrict Ω] u := AEEqFun.coeFn_mk u hu.aestronglyMeasurable
/-- Almost-everywhere equal functions yield equal elements in `VarExpWsp F s q p w Ω μ`. -/
theorem toVarExpWsp_congr {u v : E → F} (hu : MemVarExpWsp s q p w u Ω μ)
    (hv : MemVarExpWsp s q p w v Ω μ) (huv : u =ᵐ[μ.restrict Ω] v) :
    hu.toVarExpWsp u = hv.toVarExpWsp v :=
  ext <| (coeFn_toVarExpWsp hu).trans (huv.trans (coeFn_toVarExpWsp hv).symm)
/-- Equality criterion for `MemVarExpWsp.toVarExpWsp`. -/
@[simp] theorem toVarExpWsp_eq_iff {u v : E → F} (hu : MemVarExpWsp s q p w u Ω μ)
    (hv : MemVarExpWsp s q p w v Ω μ) :
    hu.toVarExpWsp u = hv.toVarExpWsp v ↔ u =ᵐ[μ.restrict Ω] v :=
  ⟨fun h ↦ (coeFn_toVarExpWsp hu).symm.trans ((VarExpWsp.ext_iff.1 h).trans (coeFn_toVarExpWsp hv)),
    toVarExpWsp_congr hu hv⟩
end OfMem

/-- Round-trip of `toVarExpWsp` on `u : VarExpWsp F s q p w Ω μ`. -/
@[simp] theorem toVarExpWsp_coeFn (u : VarExpWsp F s q p w Ω μ) :
    MemVarExpWsp.toVarExpWsp (hs := hs) (hq_meas := hq_meas) (hq_one := hq_one)
      (hp_meas := hp_meas) (hp_one := hp_one) u (VarExpWsp.memVarExpWsp u) = u := by
  let := hs; let := hq_meas; let := hq_one; let := hp_meas; let := hp_one
  exact ext (coeFn_toVarExpWsp _)
/-- Fractional Sobolev norm `‖u‖ = ‖u‖_{L^{q(·)}} + [u]_{s, p(·,·), w}`. -/
instance instNorm : Norm (VarExpWsp F s q p w Ω μ) where
  norm u := varExpNorm q u (μ.restrict Ω) + varExpGagliardoSeminorm s p w u Ω μ
/-- Nonnegative norm on `VarExpWsp F s q p w Ω μ`. -/
instance instNNNorm : NNNorm (VarExpWsp F s q p w Ω μ) where
  nnNorm u := ⟨‖u‖, add_nonneg (varExpNorm_nonneg q u (μ.restrict Ω))
    (varExpGagliardoSeminorm_nonneg s p w u Ω μ)⟩
/-- Metric distance on `VarExpWsp F s q p w Ω μ`. -/
instance instDist : Dist (VarExpWsp F s q p w Ω μ) where dist u v := ‖-u + v‖
/-- Extended metric distance on `VarExpWsp F s q p w Ω μ`. -/
instance instEDist : EDist (VarExpWsp F s q p w Ω μ) where edist u v := ENNReal.ofReal (dist u v)
/-- Definitional unfolding of the norm on `VarExpWsp F s q p w Ω μ`. -/
theorem norm_def (u : VarExpWsp F s q p w Ω μ) :
    ‖u‖ = varExpNorm q u (μ.restrict Ω) + varExpGagliardoSeminorm s p w u Ω μ := rfl
/-- Norm of `hu.toVarExpWsp u`. -/
@[simp] theorem norm_toVarExpWsp {u : E → F} (hu : MemVarExpWsp s q p w u Ω μ)
    [Fact (0 < s)] [Fact (AEMeasurable q (μ.restrict Ω))] [Fact (∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)]
    [Fact (AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))]
    [Fact (∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)] :
    ‖hu.toVarExpWsp u‖ = varExpNorm q u (μ.restrict Ω) + varExpGagliardoSeminorm s p w u Ω μ := by
  rw [norm_def, varExpNorm_def, varExpNorm_def, varExpGagliardoSeminorm_def,
    varExpGagliardoSeminorm_def, eVarExpNorm_congr_ae (coeFn_toVarExpWsp hu),
    eVarExpGagliardoSeminorm_congr_ae (coeFn_toVarExpWsp hu)]
/-- The forgetful map `toVarExpLp` is norm-nonincreasing. -/
theorem norm_toVarExpLp_le (u : VarExpWsp F s q p w Ω μ) : ‖toVarExpLp u‖ ≤ ‖u‖ := by
  rw [norm_def, VarExpLp.norm_def]
  exact le_add_of_nonneg_right (varExpGagliardoSeminorm_nonneg s p w u Ω μ)
/-- An element of `VarExpWsp F s q p w Ω μ` is zero iff its representative vanishes a.e. on `Ω`. -/
theorem eq_zero_iff_ae_eq_zero {u : VarExpWsp F s q p w Ω μ} :
    u = 0 ↔ (u : E → F) =ᵐ[μ.restrict Ω] 0 := by
  rw [VarExpWsp.ext_iff]; exact EventuallyEq.congr_right coeFn_zero

/-- `VarExpWsp F s q p w Ω μ` is a normed abelian group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (VarExpWsp F s q p w Ω μ) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : VarExpWsp F s q p w Ω μ → ℝ)
        map_zero' := by
          rw [norm_def, varExpNorm_def, varExpGagliardoSeminorm_def,
            eVarExpNorm_congr_ae coeFn_zero, eVarExpNorm_zero_of_one_le hq_one.out,
            eVarExpGagliardoSeminorm_congr_ae coeFn_zero,
            eVarExpGagliardoSeminorm_zero_of_one_le hp_one.out, ENNReal.toReal_zero, add_zero]
        neg' := fun u ↦ by
          rw [norm_def, norm_def, varExpNorm_def, varExpNorm_def, varExpGagliardoSeminorm_def,
            varExpGagliardoSeminorm_def, eVarExpNorm_congr_ae (coeFn_neg u), eVarExpNorm_neg,
            eVarExpGagliardoSeminorm_congr_ae (coeFn_neg u), eVarExpGagliardoSeminorm_neg]
        add_le' := fun u v ↦ by
          rw [norm_def, norm_def, norm_def, varExpNorm_def, varExpGagliardoSeminorm_def,
            eVarExpNorm_congr_ae (coeFn_add u v), ← varExpNorm_def,
            eVarExpGagliardoSeminorm_congr_ae (coeFn_add u v), ← varExpGagliardoSeminorm_def]
          linarith [varExpNorm_add_le hq_meas.out hq_one.out
              (VarExpWsp.aestronglyMeasurable u) (VarExpWsp.aestronglyMeasurable v)
              (eVarExpNorm_ne_top u) (eVarExpNorm_ne_top v),
            varExpGagliardoSeminorm_add_le hs.out hp_meas.out hp_one.out
              (VarExpWsp.aestronglyMeasurable u) (VarExpWsp.aestronglyMeasurable v)
              (eVarExpGagliardoSeminorm_ne_top u) (eVarExpGagliardoSeminorm_ne_top v)]
        eq_zero_of_map_eq_zero' := fun u hu ↦ eq_zero_iff_ae_eq_zero.2 <| by
          rw [norm_def] at hu
          have hq0 : varExpNorm q u (μ.restrict Ω) = 0 :=
            le_antisymm (by linarith [varExpGagliardoSeminorm_nonneg s p w u Ω μ])
              (varExpNorm_nonneg q u (μ.restrict Ω))
          refine (eVarExpNorm_eq_zero_iff_ae_eq_zero hq_meas.out hq_one.out
            (VarExpWsp.aestronglyMeasurable u)).1 ?_
          rw [varExpNorm_def] at hq0
          exact (ENNReal.toReal_eq_zero_iff _).1 hq0 |>.resolve_right (eVarExpNorm_ne_top u) } with
    edist := edist, edist_dist := fun _ _ ↦ rfl }

/-- Scalar multiplication on `VarExpWsp F s q p w Ω μ`. -/
instance instSMul [NormedField 𝕜] [NormedSpace 𝕜 F] : SMul 𝕜 (VarExpWsp F s q p w Ω μ) where
  smul k u := ⟨k • (u : E →ₘ[μ.restrict Ω] F), by
    rw [VarExpWsp.mem_iff]
    exact ⟨by
      rw [eVarExpNorm_congr_ae (AEEqFun.coeFn_smul k (u : E →ₘ[μ.restrict Ω] F)),
        eVarExpNorm_const_smul_of_pos (hq_one.out.mono fun _ hx ↦ zero_lt_one.trans_le hx)]
      exact ENNReal.mul_lt_top eNorm_lt_top (eVarExpNorm_lt_top u), by
      rw [eVarExpGagliardoSeminorm_congr_ae (AEEqFun.coeFn_smul k (u : E →ₘ[μ.restrict Ω] F)),
        eVarExpGagliardoSeminorm_const_smul_of_pos
          (hp_one.out.mono fun _ hz ↦ zero_lt_one.trans_le hz)]
      exact ENNReal.mul_lt_top eNorm_lt_top (eVarExpGagliardoSeminorm_lt_top u)⟩⟩

/-- `𝕜`-module structure on `VarExpWsp F s q p w Ω μ` inherited from `E →ₘ[μ.restrict Ω] F`. -/
instance instModule [NormedField 𝕜] [NormedSpace 𝕜 F] : Module 𝕜 (VarExpWsp F s q p w Ω μ) :=
  fast_instance% Function.Injective.module 𝕜 (VarExpWsp F s q p w Ω μ).subtype
    Subtype.coe_injective (fun _ _ ↦ rfl)

/-- Representative of `k • u` in `VarExpWsp F s q p w Ω μ`. -/
theorem coeFn_smul [NormedField 𝕜] [NormedSpace 𝕜 F] (k : 𝕜) (u : VarExpWsp F s q p w Ω μ) :
    ⇑(k • u) =ᵐ[μ.restrict Ω] k • ⇑u := AEEqFun.coeFn_smul k (u : E →ₘ[μ.restrict Ω] F)

/-- `VarExpWsp F s q p w Ω μ` is a normed `𝕜`-vector space for any normed field `𝕜`. -/
instance instNormedSpace [NormedField 𝕜] [NormedSpace 𝕜 F] :
    NormedSpace 𝕜 (VarExpWsp F s q p w Ω μ) where
  norm_smul_le k u := by
    rw [norm_def, norm_def, varExpNorm_def, varExpGagliardoSeminorm_def,
      eVarExpNorm_congr_ae (coeFn_smul k u), ← varExpNorm_def,
      varExpNorm_const_smul_of_pos (hq_one.out.mono fun _ hx ↦ zero_lt_one.trans_le hx),
      eVarExpGagliardoSeminorm_congr_ae (coeFn_smul k u), ← varExpGagliardoSeminorm_def,
      varExpGagliardoSeminorm_const_smul_of_pos
        (hp_one.out.mono fun _ hz ↦ zero_lt_one.trans_le hz), mul_add]

end VarExpWsp

end Interface

end Quotient

end MembershipAndQuotientSpace

private lemma exists_ae_tendsto_of_tendsto_varExpLp {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {r : α → ℝ} {ν : Measure α}
    {hr_meas : Fact (AEMeasurable r ν)} {hr_one : Fact (∀ᵐ x ∂ν, 1 ≤ r x)}
    {u : ℕ → VarExpLp G r ν} {v : VarExpLp G r ν} (hlim : Tendsto u atTop (𝓝 v)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ a ∂ν, Tendsto (fun k ↦ u (φ k) a) atTop (𝓝 (v a)) := by
  have hsub : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, dist (u m) v < (1 / 4 : ℝ) ^ (k + 1) := fun k ↦
    Metric.tendsto_atTop.1 hlim ((1 / 4 : ℝ) ^ (k + 1)) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hsub 0)) fun k prev ↦
    max (prev + 1) (Classical.choose (hsub (k + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_dist : ∀ k, dist (u (φ k)) v < (1 / 4 : ℝ) ^ (k + 1) := fun k ↦ by
    cases k with
    | zero => exact Classical.choose_spec (hsub 0) _ le_rfl
    | succ k => exact Classical.choose_spec (hsub (k + 1)) _ (le_max_right _ _)
  let bad : ℕ → Set α := fun k ↦ {a | (1 / 2 : ℝ≥0) ^ (k + 1) ≤ ‖v a - u (φ k) a‖₊}
  have hbad_meas : ∀ k, NullMeasurableSet (bad k) ν := fun k ↦
    nullMeasurableSet_le aemeasurable_const ((VarExpLp.aestronglyMeasurable v).sub
      (VarExpLp.aestronglyMeasurable (u (φ k)))).nnNorm.aemeasurable
  have hbad_le : ∀ k, ν (bad k) ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    let c : ℝ≥0 := (1 / 4 : ℝ≥0) ^ (k + 1)
    have hc0 : 0 < c := by positivity
    have hint : ∫⁻ a, (‖(v - u (φ k)) a‖ₑ / c) ^ r a ∂ν ≤ 1 := by
      refine (eVarExpNorm_le_coe_iff hr_meas.out (hr_one.out.mono fun _ hx ↦ zero_le_one.trans hx)
        (VarExpLp.aestronglyMeasurable (v - u (φ k))) hc0).1 ?_
      rw [← VarExpLp.enorm_def (v - u (φ k)), eNorm_eq_nnNorm, ENNReal.coe_le_coe]
      exact NNReal.coe_le_coe.1 (by simpa [c, ← dist_eq_norm, dist_comm] using (hφ_dist k).le)
    have hpt : ∀ᵐ a ∂ν,
        (bad k).indicator (fun _ ↦ ((2 : ℝ≥0∞) ^ (k + 1))) a ≤
          (‖(v - u (φ k)) a‖ₑ / c) ^ r a := by
      filter_upwards [hr_one.out, VarExpLp.coeFn_sub v (u (φ k))] with a hra hsub_a
      by_cases ha : a ∈ bad k
      · simp only [Set.indicator_of_mem ha]
        have hdiv : ((2 : ℝ≥0∞) ^ (k + 1)) ≤ ‖(v - u (φ k)) a‖ₑ / c := by
          rw [eNorm_eq_nnNorm, show (v - u (φ k)) a = v a - u (φ k) a from hsub_a,
            ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hc0.ne'))
              (Or.inl ENNReal.coe_ne_top)]
          have hmul : ((2 : ℝ≥0∞) ^ (k + 1)) * (c : ℝ≥0∞) =
              (((1 / 2 : ℝ≥0) ^ (k + 1) : ℝ≥0) : ℝ≥0∞) := by
            simp only [c, ENNReal.coe_pow, ← mul_pow]
            congr 1; rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_inj]; norm_num
          rw [hmul, ENNReal.coe_le_coe]; exact ha
        exact hdiv.trans (by
          simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le
            ((one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans hdiv) hra)
      · simp [ha]
    have hfin : ((2 : ℝ≥0∞) ^ (k + 1)) * ν (bad k) ≤ 1 := by
      rw [← setLIntegral_const (bad k), ← lintegral_indicator₀ (hbad_meas k)]
      exact (lintegral_mono_ae hpt).trans hint
    calc ν (bad k)
        = ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ * (((2 : ℝ≥0∞) ^ (k + 1)) * ν (bad k)) := by
            rw [ENNReal.inv_mul_cancel_left (pow_ne_zero _ two_ne_zero)
              (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)]
      _ ≤ ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ * 1 := mul_le_mul_of_nonneg_left hfin zero_le
      _ = (1 / 2 : ℝ≥0∞) ^ (k + 1) := by rw [mul_one, one_div, ENNReal.inv_pow]
  have hsum_bad : ∑' k, ν (bad k) ≠ ∞ := by
    have hgeom : ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1) < ∞ := by
      simp_rw [pow_succ']; rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      exact ENNReal.mul_lt_top (ENNReal.div_lt_top ENNReal.one_ne_top two_ne_zero) (by norm_num)
    exact ((tsum_le_tsum hbad_le).trans_lt hgeom).ne
  refine ⟨φ, hφ_mono, ?_⟩
  have hlimsup : ∀ᵐ a ∂ν, a ∉ limsup bad atTop := by
    rw [ae_iff]; simp only [not_not]; exact measure_limsup_atTop_eq_zero hsum_bad
  filter_upwards [hlimsup] with a ha
  simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
    Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at ha
  obtain ⟨N₁, hN₁⟩ := ha; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually (Iio_mem_nhds hε))
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have hlt : ‖v a - u (φ k) a‖ < (1 / 2 : ℝ) ^ (k + 1) := by
    have h' := NNReal.coe_lt_coe.2 (not_le.1 (hN₁ k (le_of_max_le_left hk)))
    push_cast at h'; exact h'
  rw [dist_comm, dist_eq_norm]
  exact hlt.trans ((pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
    (Nat.lt_succ_self k)).trans (hN₂ k (le_of_max_le_right hk)))

section Completeness

variable {E F : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {s : ℝ} {q : E → ℝ} {p : E × E → ℝ} {w : E × E → ℝ≥0∞} {Ω : Set E} {μ : Measure E}
  {hs : Fact (0 < s)} {hq_meas : Fact (AEMeasurable q (μ.restrict Ω))}
  {hq_one : Fact (∀ᵐ x ∂(μ.restrict Ω), 1 ≤ q x)}
  {hp_meas : Fact (AEMeasurable p ((μ.restrict Ω).prod (μ.restrict Ω)))}
  {hp_one : Fact (∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), 1 ≤ p z)}

/-- **Banach completeness of weighted variable exponent fractional Sobolev spaces** `VarExpWsp`. -/
instance VarExpWsp.instCompleteSpace : CompleteSpace (VarExpWsp F s q p w Ω μ) := by
  let := hs; let := hq_meas; let := hq_one; let := hp_meas; let := hp_one
  let ν : Measure (E × E) := ((μ.restrict Ω).prod (μ.restrict Ω)).withDensity w
  have hpw_meas : Fact (AEMeasurable p ν) :=
    ⟨hp_meas.out.mono_ac (withDensity_absolutelyContinuous _ _)⟩
  have hpw_one : Fact (∀ᵐ z ∂ν, 1 ≤ p z) := ⟨ae_withDensity_of_ae hp_one.out⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h_cauchy : ∀ {G : Type _} [NormedAddCommGroup G] (f : ℕ → G),
      (∀ m n, ‖f m - f n‖ ≤ ‖u m - u n‖) → CauchySeq f := fun f hf ↦
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      exact ⟨N, fun m hm n hn ↦ lt_of_le_of_lt (by simpa only [dist_eq_norm] using hf m n)
        (hN m hm n hn)⟩
  have hu_lp : CauchySeq (fun n ↦ VarExpWsp.toVarExpLp (u n)) :=
    h_cauchy (fun n ↦ VarExpWsp.toVarExpLp (u n)) fun m n ↦ by
      rw [show VarExpWsp.toVarExpLp (u m) - VarExpWsp.toVarExpLp (u n) =
        VarExpWsp.toVarExpLp (u m - u n) from Subtype.ext rfl]
      exact VarExpWsp.norm_toVarExpLp_le (u m - u n)
  let fq : ℕ → VarExpLp F p ν := fun n ↦
    ⟨AEEqFun.mk (fracDiffQuot s (u n))
        (aestronglyMeasurable_fracDiffQuot_withDensity (VarExpWsp.aestronglyMeasurable (u n))),
      VarExpLp.mem_iff.2 (by
        rw [eVarExpNorm_congr_ae (AEEqFun.coeFn_mk _ _),
          ← eVarExpGagliardoSeminorm_eq_eVarExpNorm hs.out]
        exact VarExpWsp.eVarExpGagliardoSeminorm_lt_top (u n))⟩
  have hu_fq : CauchySeq fq := h_cauchy fq fun m n ↦ by
    rw [VarExpLp.norm_def, varExpNorm_def,
      eVarExpNorm_congr_ae ((VarExpLp.coeFn_sub (fq m) (fq n)).trans
        ((AEEqFun.coeFn_mk _ _).sub (AEEqFun.coeFn_mk _ _))),
      show fracDiffQuot s (u m) - fracDiffQuot s (u n) = fracDiffQuot s (⇑(u m) - ⇑(u n)) by
        ext z; simp only [fracDiffQuot, Pi.sub_apply, smul_sub]; abel,
      ← eVarExpGagliardoSeminorm_eq_eVarExpNorm hs.out, ← varExpGagliardoSeminorm_def,
      varExpGagliardoSeminorm_congr_ae (VarExpWsp.coeFn_sub (u m) (u n)).symm, VarExpWsp.norm_def]
    exact le_add_of_nonneg_left (varExpNorm_nonneg q _ (μ.restrict Ω))
  obtain ⟨vLp, hvLp⟩ := cauchySeq_tendsto_of_complete hu_lp
  obtain ⟨wLp, hwLp⟩ := cauchySeq_tendsto_of_complete hu_fq
  obtain ⟨φ, hφ_mono, hφ_v⟩ := exists_ae_tendsto_of_tendsto_varExpLp hvLp
  obtain ⟨ψ, hψ_mono, hψ_w⟩ := exists_ae_tendsto_of_tendsto_varExpLp
    (r := p) (ν := ν) (hwLp.comp hφ_mono.tendsto_atTop)
  have hprod_ae : fracDiffQuot s vLp =ᵐ[ν] wLp := by
    have h1 := ae_withDensity_of_ae (w := w) <|
      (Measure.quasiMeasurePreserving_fst (μ := μ.restrict Ω) (ν := μ.restrict Ω)).ae
        (hφ_v.mono fun x hx ↦ hx.comp hψ_mono.tendsto_atTop)
    have h2 := ae_withDensity_of_ae (w := w) <|
      (Measure.quasiMeasurePreserving_snd (μ := μ.restrict Ω) (ν := μ.restrict Ω)).ae
        (hφ_v.mono fun y hy ↦ hy.comp hψ_mono.tendsto_atTop)
    have h3 : ∀ᵐ z ∂ν, ∀ k, (fq (φ (ψ k)) : E × E → F) z = fracDiffQuot s (u (φ (ψ k))) z :=
      ae_all_iff.2 fun k ↦ AEEqFun.coeFn_mk _ _
    filter_upwards [h1, h2, h3, hψ_w] with z hz1 hz2 hz3 hzw
    exact tendsto_nhds_unique (tendsto_const_nhds.smul (hz1.sub hz2)) (hzw.congr fun k ↦ hz3 k)
  have hv_mem : MemVarExpWsp s q p w vLp Ω μ := ⟨VarExpLp.memVarExpLp vLp, by
    rw [eVarExpGagliardoSeminorm_eq_eVarExpNorm hs.out, eVarExpNorm_congr_ae hprod_ae]
    exact VarExpLp.eVarExpNorm_lt_top wLp⟩
  refine ⟨hv_mem.toVarExpWsp vLp, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hvLp (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hwLp (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hsub_ae := (VarExpWsp.coeFn_sub (u n) (hv_mem.toVarExpWsp vLp)).trans
    (EventuallyEq.rfl.sub (VarExpWsp.coeFn_toVarExpWsp hv_mem))
  rw [dist_eq_norm, VarExpWsp.norm_def, varExpNorm_def, varExpGagliardoSeminorm_def,
    eVarExpNorm_congr_ae hsub_ae, ← varExpNorm_def,
    eVarExpGagliardoSeminorm_congr_ae hsub_ae, ← varExpGagliardoSeminorm_def]
  have h1 : varExpNorm q (⇑(u n) - ⇑vLp) (μ.restrict Ω) < ε / 2 := by
    have hd := hN₁ n (le_of_max_le_left hn)
    rwa [dist_eq_norm, VarExpLp.norm_def, varExpNorm_def,
      eVarExpNorm_congr_ae (VarExpLp.coeFn_sub (VarExpWsp.toVarExpLp (u n)) vLp),
      ← varExpNorm_def] at hd
  have h2 : varExpGagliardoSeminorm s p w (⇑(u n) - ⇑vLp) Ω μ < ε / 2 := by
    have hd := hN₂ n (le_of_max_le_right hn)
    rwa [dist_eq_norm, VarExpLp.norm_def, varExpNorm_def,
      eVarExpNorm_congr_ae ((VarExpLp.coeFn_sub (fq n) wLp).trans
        ((AEEqFun.coeFn_mk _ _).sub hprod_ae.symm)),
      show fracDiffQuot s (u n) - fracDiffQuot s vLp = fracDiffQuot s (⇑(u n) - ⇑vLp) by
        ext z; simp only [fracDiffQuot, Pi.sub_apply, smul_sub]; abel,
      ← eVarExpGagliardoSeminorm_eq_eVarExpNorm hs.out, ← varExpGagliardoSeminorm_def] at hd
  linarith

end Completeness

section Witnesses

private lemma contDiffBump_real_lipschitz {c : ℝ} (b : ContDiffBump c) :
    ∃ K : ℝ≥0, LipschitzWith K b := by
  have hdiff : Differentiable ℝ b := (b.contDiff (n := 1)).differentiable one_ne_zero
  obtain ⟨M, hM⟩ := isCompact_closedBall c b.rOut |>.exists_bound_of_continuousOn
    ((b.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  refine ⟨K, lipschitzWith_of_nnNorm_deriv_le hdiff fun x ↦ ?_⟩
  rw [← NNReal.coe_le_coe]
  by_cases hx : x ∈ Metric.closedBall c b.rOut
  · exact (hM x hx).trans (le_max_left M 0)
  · have hev : (b : ℝ → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 :=
      Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx) fun y hy ↦
        b.zero_of_le_dist (not_le.1 hy).le
    rw [hev.deriv_eq, deriv_const, nnNorm_zero, NNReal.coe_zero]; exact K.coe_nonneg

private lemma contDiffBump_ae_ne_zero_of_subset {c : ℝ} (b : ContDiffBump c) {Ω : Set ℝ}
    (hΩ_meas : MeasurableSet Ω) (hΩ : Set.Ioo (c - b.rIn) (c + b.rIn) ⊆ Ω) :
    ¬ (b : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict Ω] 0 := by
  intro hae
  have hvol0 : (volume : Measure ℝ) (Set.Ioo (c - b.rIn) (c + b.rIn)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.1 ((ae_restrict_iff' hΩ_meas).1 hae))
    simp only [Set.mem_ofPred_eq, not_imp]; refine ⟨hΩ hx, ?_⟩
    have hb1 : b x = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2])
    change ¬ b x = 0; simp [hb1]
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol0; linarith [b.rIn_pos]

/-- **General positive membership witness on `ℝ`**: for every subset `Ω : Set ℝ`, every
`0 < s < 1`, essentially bounded exponents `1 ≤ q x` and `1 ≤ p z ≤ pPlus`, and every smooth
compactly supported bump function `b : ContDiffBump c`, `b` belongs to
`MemVarExpWsp s q p (euclideanGagliardoWeight 1) b Ω volume`. -/
theorem memVarExpWsp_contDiffBump_real {c s pPlus : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {q : ℝ → ℝ} {p : ℝ × ℝ → ℝ} {Ω : Set ℝ}
    (hq_one : ∀ᵐ x ∂((volume : Measure ℝ).restrict Ω), 1 ≤ q x)
    (hp_meas : AEMeasurable p
      (((volume : Measure ℝ).restrict Ω).prod ((volume : Measure ℝ).restrict Ω)))
    (hp_bounds : ∀ᵐ z ∂(((volume : Measure ℝ).restrict Ω).prod
      ((volume : Measure ℝ).restrict Ω)), 1 ≤ p z ∧ p z ≤ pPlus)
    (b : ContDiffBump c) :
    MemVarExpWsp s q p (euclideanGagliardoWeight 1) b Ω (volume : Measure ℝ) := by
  let μ : Measure ℝ := volume
  let B : Set ℝ := Metric.closedBall c b.rOut
  have hlp : MemVarExpLp q b (μ.restrict Ω) := memVarExpLp_iff.2
    ⟨b.continuous.aestronglyMeasurable, eVarExpNorm_lt_top_of_varExpModular_lt_top hq_one <| by
      have hpt : ∀ᵐ x ∂(μ.restrict Ω), ‖b x‖ₑ ^ q x ≤ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x :=
        hq_one.mono fun x hqx ↦ by
          by_cases hx : x ∈ B
          · simpa [hx] using ENNReal.rpow_le_one (by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg b.nonneg]
              exact ENNReal.ofReal_le_one.2 b.le_one) (zero_le_one.trans hqx)
          · have hbx : b x = 0 := b.zero_of_le_dist (not_le.1 (Metric.mem_closedBall.not.1 hx)).le
            simp [hx, hbx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hqx)]
      rw [varExpModular_def]
      exact (lintegral_mono_ae hpt).trans_lt <| (lintegral_mono' Measure.restrict_le_self
        le_rfl).trans_lt (by
          rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul]
          exact measure_closedBall_lt_top)⟩
  obtain ⟨K, hK⟩ := contDiffBump_real_lipschitz b
  let Cnear : ℝ := max (K : ℝ) 1
  have hC1 : 1 ≤ Cnear := le_max_right _ 1
  have hC0 : 0 ≤ Cnear := zero_le_one.trans hC1
  let h : ℝ → ℝ≥0∞ := fun t ↦ if t ≤ 1 then ENNReal.ofReal (Cnear ^ pPlus) * ENNReal.ofReal
    (t ^ (-s)) else ENNReal.ofReal (t ^ (-(1 + s)))
  let g : ℝ × ℝ → ℝ≥0∞ := fun z ↦ h |z.1 - z.2|
  let k : ℝ → ℝ≥0∞ := fun t ↦ (Set.Ioc 0 1).indicator
    (fun t ↦ ENNReal.ofReal (Cnear ^ pPlus) * ENNReal.ofReal (t ^ (-s))) t +
    (Set.Ioi 1).indicator (fun t ↦ ENNReal.ofReal (t ^ (-(1 + s)))) t
  have hrad_fin : ∫⁻ t, h |t| ∂μ < ∞ := by
    have hk_pos : ∀ {t : ℝ}, 0 < t → h t ≤ k t := fun {t} ht ↦ by
      dsimp only [h, k]; split_ifs with hle
      · rw [Set.indicator_of_mem (Set.mem_Ioc.2 ⟨ht, hle⟩)]; exact le_self_add
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 (not_le.1 hle))]; exact le_add_self
    have hk_le : ∀ t : ℝ, h |t| ≤ k t + k (-t) := fun t ↦ by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [abs_of_neg ht]; exact (hk_pos (neg_pos.2 ht)).trans le_add_self
      · simp [h, Real.zero_rpow (neg_ne_zero.2 hs0.ne')]
      · rw [abs_of_pos ht]; exact (hk_pos ht).trans le_self_add
    have hms : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-s)) := by fun_prop
    have hmk1 : Measurable fun t : ℝ ↦ (Set.Ioc 0 1).indicator
        (fun t ↦ ENNReal.ofReal (Cnear ^ pPlus) * ENNReal.ofReal (t ^ (-s))) t :=
      (measurable_const.mul hms).indicator measurableSet_Ioc
    have hmk : Measurable k := hmk1.add
      ((by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(1 + s)))).indicator
        measurableSet_Ioi)
    have hnear_int : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-s)) ∂μ < ∞ :=
      (hasFiniteIntegral_iff_ofReal (ae_restrict_mem measurableSet_Ioc |>.mono fun t ht ↦
        Real.rpow_nonneg ht.1.le _)).1 ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))).hasFiniteIntegral
    have htail_int : ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-(1 + s))) ∂μ < ∞ :=
      (hasFiniteIntegral_iff_ofReal (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦
        Real.rpow_nonneg (zero_lt_one.trans ht).le _)).1
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).hasFiniteIntegral
    have hk_fin : ∫⁻ t, k t ∂μ < ∞ := by
      dsimp only [k]; rw [lintegral_add_left hmk1, lintegral_indicator measurableSet_Ioc,
        lintegral_const_mul _ hms, lintegral_indicator measurableSet_Ioi]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hnear_int, htail_int⟩
    exact (lintegral_mono hk_le).trans_lt <| by
      rw [lintegral_add_left hmk, lintegral_neg_eq_self]
      exact ENNReal.add_lt_top.2 ⟨hk_fin, hk_fin⟩
  have hg_meas : Measurable g := Measurable.ite
    (measurableSet_le (by fun_prop : Measurable fun z : ℝ × ℝ ↦ |z.1 - z.2|) measurable_const)
    (measurable_const.mul (by fun_prop : Measurable fun z : ℝ × ℝ ↦
      ENNReal.ofReal (|z.1 - z.2| ^ (-s))))
    (by fun_prop : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (|z.1 - z.2| ^ (-(1 + s))))
  have hmod : varExpGagliardoModular s p (euclideanGagliardoWeight 1) b Ω μ < ∞ := by
    rw [varExpGagliardoModular_eq_lintegral_prod hs0
      (measurable_euclideanGagliardoWeight 1).aemeasurable hp_meas
      b.continuous.aestronglyMeasurable]
    have hpt : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)), euclideanGagliardoWeight 1 z *
        (‖b z.1 - b z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z ≤
        (B ×ˢ Set.univ).indicator g z + (Set.univ ×ˢ B).indicator g z := by
      filter_upwards [hp_bounds] with z ⟨hp1, hpP⟩
      have hp_pos : 0 < p z := zero_lt_one.trans_le hp1
      by_cases hsupp : z.1 ∈ B ∨ z.2 ∈ B
      · have hle_g : euclideanGagliardoWeight 1 z *
            (‖b z.1 - b z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z ≤ g z := by
          rcases eq_or_ne z.1 z.2 with hxy | hxy
          · simp [hxy, ENNReal.zero_rpow_of_pos hp_pos]
          · have hd0 : 0 < |z.1 - z.2| := abs_sub_pos.2 hxy
            have hds0 : 0 < |z.1 - z.2| ^ s := Real.rpow_pos_of_pos hd0 s
            have hw_eq : euclideanGagliardoWeight 1 z = ENNReal.ofReal (|z.1 - z.2| ^ (-1 : ℝ)) :=
              by rw [euclideanGagliardoWeight_def, Real.dist_eq, Real.rpow_one,
                ← ENNReal.ofReal_inv_of_pos hd0, Real.rpow_neg_one]
            dsimp [g, h]; split_ifs with hnear
            · have hq_le : ‖b z.1 - b z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s) ≤
                  ENNReal.ofReal Cnear * ENNReal.ofReal (|z.1 - z.2| ^ (1 - s)) := by
                rw [Real.dist_eq, ← ofReal_norm, ← ENNReal.ofReal_div_of_pos hds0,
                  ← ENNReal.ofReal_mul hC0]; refine ENNReal.ofReal_le_ofReal ?_
                have hl : ‖b z.1 - b z.2‖ ≤ (K : ℝ) * |z.1 - z.2| := by
                  simpa [Real.dist_eq] using hK.dist_le_mul z.1 z.2
                calc ‖b z.1 - b z.2‖ / |z.1 - z.2| ^ s
                    ≤ ((K : ℝ) * |z.1 - z.2|) / |z.1 - z.2| ^ s :=
                      div_le_div_of_nonneg_right hl hds0.le
                  _ = (K : ℝ) * |z.1 - z.2| ^ (1 - s) := by
                      rw [mul_div_assoc, ← Real.rpow_one_sub' hd0.le (sub_ne_zero.2 hs1.ne')]
                  _ ≤ Cnear * |z.1 - z.2| ^ (1 - s) :=
                      mul_le_mul_of_nonneg_right (le_max_left _ 1) (Real.rpow_nonneg hd0.le _)
              have hbase1 : ENNReal.ofReal (|z.1 - z.2| ^ (1 - s)) ≤ 1 :=
                ENNReal.ofReal_le_one.2 (Real.rpow_le_one hd0.le hnear (by linarith))
              calc euclideanGagliardoWeight 1 z *
                    (‖b z.1 - b z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z
                  ≤ ENNReal.ofReal (|z.1 - z.2| ^ (-1 : ℝ)) *
                      ((ENNReal.ofReal Cnear) ^ p z *
                        (ENNReal.ofReal (|z.1 - z.2| ^ (1 - s))) ^ p z) := by
                    rw [hw_eq, ← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
                    exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hq_le hp_pos.le) zero_le
                _ ≤ ENNReal.ofReal (|z.1 - z.2| ^ (-1 : ℝ)) *
                      ((ENNReal.ofReal Cnear) ^ pPlus *
                        (ENNReal.ofReal (|z.1 - z.2| ^ (1 - s))) ^ (1 : ℝ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul'
                      (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 hC1) hpP)
                      (ENNReal.rpow_le_rpow_of_exponent_ge hbase1 hp1)) zero_le
                _ = ENNReal.ofReal (Cnear ^ pPlus) * ENNReal.ofReal (|z.1 - z.2| ^ (-s)) := by
                    rw [ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hC0 (hp_pos.le.trans hpP),
                      mul_left_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd0.le _),
                      ← Real.rpow_add hd0]; ring_nf
            · have hb_diff : ‖b z.1 - b z.2‖ ≤ 1 := by
                rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [b.nonneg' z.1,
                  b.le_one (x := z.1), b.nonneg' z.2, b.le_one (x := z.2)]
              have hquot : ‖b z.1 - b z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s) ≤
                  ENNReal.ofReal (|z.1 - z.2| ^ (-s)) := by
                rw [Real.dist_eq, ← ofReal_norm, ← ENNReal.ofReal_div_of_pos hds0]
                refine ENNReal.ofReal_le_ofReal ?_
                exact (div_le_div_of_nonneg_right hb_diff hds0.le).trans_eq
                  (by rw [one_div, ← Real.rpow_neg hd0.le])
              have hbase_le1 : ENNReal.ofReal (|z.1 - z.2| ^ (-s)) ≤ 1 := ENNReal.ofReal_le_one.2
                (Real.rpow_le_one_of_one_le_of_nonpos (not_le.1 hnear).le (by linarith))
              calc euclideanGagliardoWeight 1 z *
                    (‖b z.1 - b z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z
                  ≤ ENNReal.ofReal (|z.1 - z.2| ^ (-1 : ℝ)) *
                      (ENNReal.ofReal (|z.1 - z.2| ^ (-s))) ^ (1 : ℝ) := by
                    rw [hw_eq]
                    exact mul_le_mul_of_nonneg_left ((ENNReal.rpow_le_rpow hquot hp_pos.le).trans
                      (ENNReal.rpow_le_rpow_of_exponent_ge hbase_le1 hp1)) zero_le
                _ = ENNReal.ofReal (|z.1 - z.2| ^ (-(1 + s))) := by
                    rw [ENNReal.rpow_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd0.le _),
                      ← Real.rpow_add hd0]; ring_nf
        rcases hsupp with h1 | h2
        · exact hle_g.trans (by simp [show z ∈ B ×ˢ Set.univ from ⟨h1, trivial⟩])
        · exact hle_g.trans (by simp [show z ∈ Set.univ ×ˢ B from ⟨trivial, h2⟩])
      · push Not at hsupp
        have hz0 : ∀ u ∉ B, b u = 0 := fun u hu ↦ b.zero_of_le_dist
          (by simp only [B, Metric.mem_closedBall, not_le] at hu; exact hu.le)
        simp [hz0 z.1 hsupp.1, hz0 z.2 hsupp.2, ENNReal.zero_rpow_of_pos hp_pos]
    have hrow : ∀ x : ℝ, ∫⁻ y, g (x, y) ∂μ = ∫⁻ t, h |t| ∂μ := fun x ↦
      lintegral_sub_left_eq_self (fun t : ℝ ↦ h |t|) x
    have hI1 : ∫⁻ z, (B ×ˢ Set.univ).indicator g z ∂(μ.prod μ) < ∞ := by
      rw [lintegral_indicator (measurableSet_closedBall.prod MeasurableSet.univ),
        setLIntegral_prod _ hg_meas.aemeasurable]; simp_rw [Measure.restrict_univ, hrow,
        setLIntegral_const]; exact ENNReal.mul_lt_top hrad_fin measure_closedBall_lt_top
    have hI2 : ∫⁻ z, (Set.univ ×ˢ B).indicator g z ∂(μ.prod μ) < ∞ := by
      rw [lintegral_indicator (MeasurableSet.univ.prod measurableSet_closedBall),
        setLIntegral_prod_symm _ hg_meas.aemeasurable]
      simp_rw [show ∀ x y : ℝ, g (x, y) = g (y, x) from fun _ _ ↦ by simp [g, abs_sub_comm],
        Measure.restrict_univ, hrow, setLIntegral_const]
      exact ENNReal.mul_lt_top hrad_fin measure_closedBall_lt_top
    exact (lintegral_mono_ae hpt).trans_lt <| (lintegral_mono'
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) le_rfl).trans_lt (by
        rw [lintegral_add_left (hg_meas.indicator (measurableSet_closedBall.prod
          MeasurableSet.univ))]; exact ENNReal.add_lt_top.2 ⟨hI1, hI2⟩)
  exact ⟨hlp, eVarExpGagliardoSeminorm_lt_top_of_varExpGagliardoModular_lt_top
    hs0 (hp_bounds.mono fun _ h ↦ h.1) hmod⟩

/-- Positive membership witness on an arbitrary open interval `(a, b)`. -/
theorem memVarExpWsp_contDiffBump_real_Ioo {a b c s pPlus : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {q : ℝ → ℝ} {p : ℝ × ℝ → ℝ}
    (hq_one : ∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioo a b)), 1 ≤ q x)
    (hp_meas : AEMeasurable p
      (((volume : Measure ℝ).restrict (Set.Ioo a b)).prod
        ((volume : Measure ℝ).restrict (Set.Ioo a b))))
    (hp_bounds : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Set.Ioo a b)).prod
      ((volume : Measure ℝ).restrict (Set.Ioo a b))), 1 ≤ p z ∧ p z ≤ pPlus)
    (φ : ContDiffBump c) :
    MemVarExpWsp s q p (euclideanGagliardoWeight 1) φ (Set.Ioo a b) (volume : Measure ℝ) :=
  memVarExpWsp_contDiffBump_real hs0 hs1 hq_one hp_meas hp_bounds φ

/-- Nontriviality witness on any nonempty open interval `(a, b)` for any `a < b` and `0 < s < 1`. -/
theorem nontrivial_varExpWsp_real_Ioo {a b s pPlus : ℝ} (hab : a < b) (hs0 : 0 < s) (hs1 : s < 1)
    {q : ℝ → ℝ} {p : ℝ × ℝ → ℝ} [Fact (0 < s)]
    [hq_meas : Fact (AEMeasurable q ((volume : Measure ℝ).restrict (Set.Ioo a b)))]
    [hq_one : Fact (∀ᵐ x ∂((volume : Measure ℝ).restrict (Set.Ioo a b)), 1 ≤ q x)]
    [hp_meas : Fact (AEMeasurable p (((volume : Measure ℝ).restrict (Set.Ioo a b)).prod
      ((volume : Measure ℝ).restrict (Set.Ioo a b))))]
    [hp_one : Fact (∀ᵐ z ∂(((volume : Measure ℝ).restrict (Set.Ioo a b)).prod
      ((volume : Measure ℝ).restrict (Set.Ioo a b))), 1 ≤ p z)]
    (hp_le : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Set.Ioo a b)).prod
      ((volume : Measure ℝ).restrict (Set.Ioo a b))), p z ≤ pPlus) :
    Nontrivial (VarExpWsp ℝ s q p (euclideanGagliardoWeight 1) (Set.Ioo a b)
      (volume : Measure ℝ)) := by
  let φ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 4, (b - a) / 2, by linarith, by linarith⟩
  have hmem := memVarExpWsp_contDiffBump_real_Ioo hs0 hs1 hq_one.out hp_meas.out
    (hp_one.out.and hp_le) φ
  exact ⟨⟨hmem.toVarExpWsp φ, 0, fun h ↦ contDiffBump_ae_ne_zero_of_subset φ measurableSet_Ioo
    (Set.Ioo_subset_Ioo (by dsimp [φ]; linarith) (by dsimp [φ]; linarith))
    ((VarExpWsp.coeFn_toVarExpWsp hmem).symm.trans
      ((VarExpWsp.ext_iff.1 h).trans VarExpWsp.coeFn_zero))⟩⟩

/-- Positive membership witness on `ℝ` for every `0 < s < 1` and essentially bounded `q, p ≥ 1`. -/
theorem memVarExpWsp_contDiffBump_real_univ {c s pPlus : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {q : ℝ → ℝ} {p : ℝ × ℝ → ℝ}
    (hq_one : ∀ᵐ x ∂(volume : Measure ℝ), 1 ≤ q x)
    (hp_meas : AEMeasurable p ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    (hp_bounds : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      1 ≤ p z ∧ p z ≤ pPlus) (b : ContDiffBump c) :
    MemVarExpWsp s q p (euclideanGagliardoWeight 1) b Set.univ (volume : Measure ℝ) :=
  memVarExpWsp_contDiffBump_real hs0 hs1 (by simpa [Measure.restrict_univ] using hq_one)
    (by simpa [Measure.restrict_univ] using hp_meas)
    (by simpa [Measure.restrict_univ] using hp_bounds) b

/-- Positive non-vacuity witness on `ℝ` for every `0 < s < 1` and essentially bounded `q, p ≥ 1`. -/
theorem nontrivial_varExpWsp_real {s pPlus : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {q : ℝ → ℝ} {p : ℝ × ℝ → ℝ} [Fact (0 < s)]
    [hq_meas : Fact (AEMeasurable q ((volume : Measure ℝ).restrict Set.univ))]
    [hq_one : Fact (∀ᵐ x ∂((volume : Measure ℝ).restrict Set.univ), 1 ≤ q x)]
    [hp_meas : Fact (AEMeasurable p (((volume : Measure ℝ).restrict Set.univ).prod
      ((volume : Measure ℝ).restrict Set.univ)))]
    [hp_one : Fact (∀ᵐ z ∂(((volume : Measure ℝ).restrict Set.univ).prod
      ((volume : Measure ℝ).restrict Set.univ)), 1 ≤ p z)]
    (hp_le : ∀ᵐ z ∂(((volume : Measure ℝ).restrict Set.univ).prod
      ((volume : Measure ℝ).restrict Set.univ)), p z ≤ pPlus) :
    Nontrivial (VarExpWsp ℝ s q p (euclideanGagliardoWeight 1) Set.univ (volume : Measure ℝ)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hmem := memVarExpWsp_contDiffBump_real_univ hs0 hs1
    (by simpa [Measure.restrict_univ] using hq_one.out)
    (by simpa [Measure.restrict_univ] using hp_meas.out)
    (by simpa [Measure.restrict_univ] using hp_one.out.and hp_le) b
  exact ⟨⟨hmem.toVarExpWsp b, 0, fun h ↦ contDiffBump_ae_ne_zero_of_subset b MeasurableSet.univ
    (Set.subset_univ _) ((VarExpWsp.coeFn_toVarExpWsp hmem).symm.trans
      ((VarExpWsp.ext_iff.1 h).trans VarExpWsp.coeFn_zero))⟩⟩

/-- Negative non-vacuity witness on `ℝ`: the constant `1` fails `MemVarExpWsp` on `Set.univ`. -/
theorem not_memVarExpWsp_const_one_real {s qPlus : ℝ} {q : ℝ → ℝ} {p : ℝ × ℝ → ℝ}
    {w : ℝ × ℝ → ℝ≥0∞} (hq_meas : AEMeasurable q (volume : Measure ℝ))
    (hq_bounds : ∀ᵐ x ∂(volume : Measure ℝ), 1 ≤ q x ∧ q x ≤ qPlus) :
    ¬ MemVarExpWsp s q p w (fun _ : ℝ ↦ (1 : ℝ)) Set.univ (volume : Measure ℝ) :=
  fun ⟨hlp, _⟩ ↦ not_memVarExpLp_const_one_real hq_meas hq_bounds
    (by rwa [Measure.restrict_univ] at hlp)

/-- **Jump-discontinuity sharpness witness on `ℝ`**: with `euclideanGagliardoWeight 1`,
`1_{(0, 1)}` fails `MemVarExpWsp` on any `Ω ⊇ (-1/2, 1/2)` whenever `1 ≤ s * pMinus`. -/
theorem not_memVarExpWsp_indicator_Ioo_real {s pMinus pPlus : ℝ} (hs0 : 0 < s) (hpm : 1 ≤ pMinus)
    (hspm : 1 ≤ s * pMinus) {q : ℝ → ℝ} {p : ℝ × ℝ → ℝ} {Ω : Set ℝ}
    (hΩ : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ Ω)
    (hp_meas : AEMeasurable p
      (((volume : Measure ℝ).restrict Ω).prod ((volume : Measure ℝ).restrict Ω)))
    (hp_bounds : ∀ᵐ z ∂(((volume : Measure ℝ).restrict Ω).prod
      ((volume : Measure ℝ).restrict Ω)), pMinus ≤ p z ∧ p z ≤ pPlus) :
    ¬ MemVarExpWsp s q p (euclideanGagliardoWeight 1)
        ((Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) Ω (volume : Measure ℝ) := by
  let μ : Measure ℝ := volume
  let u : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  intro hu
  have hmod_lt : varExpGagliardoModular s p (euclideanGagliardoWeight 1) u Ω μ < ∞ :=
    (eVarExpGagliardoSeminorm_lt_top_iff_varExpGagliardoModular_lt_top hs0 hp_meas hpm hp_bounds
      hu.aestronglyMeasurable).1 hu.eVarExpGagliardoSeminorm_lt_top
  rw [varExpGagliardoModular_eq_lintegral_prod hs0
    (measurable_euclideanGagliardoWeight 1).aemeasurable hp_meas hu.aestronglyMeasurable] at hmod_lt
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (-(1 / 2 : ℝ)) 0
  have hS_sub : S ⊆ Ω ×ˢ Ω := fun z hz ↦
    ⟨hΩ ⟨by linarith [hz.1.1], hz.1.2⟩, hΩ ⟨hz.2.1, by linarith [hz.2.2]⟩⟩
  have hpt : ∀ᵐ z ∂((μ.restrict Ω).prod (μ.restrict Ω)),
      S.indicator (fun z ↦ ENNReal.ofReal ((z.1 - z.2) ^ (-2 : ℝ))) z ≤
        euclideanGagliardoWeight 1 z *
          (‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z := by
    filter_upwards [hp_bounds] with z ⟨hp_ge, _⟩
    by_cases hz : z ∈ S
    · simp only [Set.indicator_of_mem hz]
      have hpos : 0 < z.1 - z.2 := by linarith [hz.1.1, hz.2.2]
      have hlt1 : z.1 - z.2 < 1 := by linarith [hz.1.2, hz.2.1]
      have hd_eq : dist z.1 z.2 = z.1 - z.2 := by rw [Real.dist_eq, abs_of_pos hpos]
      have hds0 : 0 < (z.1 - z.2) ^ s := Real.rpow_pos_of_pos hpos s
      have hquot : ‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s) =
          ENNReal.ofReal ((z.1 - z.2) ^ (-s)) := by
        have hu1 : u z.1 = 1 := Set.indicator_of_mem
          (show z.1 ∈ Set.Ioo (0 : ℝ) 1 from ⟨hz.1.1, by linarith [hz.1.2]⟩) _
        have hu2 : u z.2 = 0 := Set.indicator_of_notMem (fun h ↦ by linarith [h.1, hz.2.2]) _
        rw [show ‖u z.1 - u z.2‖ₑ = 1 by simp [hu1, hu2], hd_eq, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_div_of_pos hds0, one_div, ← Real.rpow_neg hpos.le]
      have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((z.1 - z.2) ^ (-s)) := ENNReal.one_le_ofReal.2 <| by
        rw [Real.rpow_neg hpos.le, one_le_inv₀ hds0]; exact Real.rpow_le_one hpos.le hlt1.le hs0.le
      calc ENNReal.ofReal ((z.1 - z.2) ^ (-2 : ℝ))
          ≤ ENNReal.ofReal ((z.1 - z.2) ^ (-(1 + s * pMinus))) :=
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hpos hlt1.le (by linarith))
        _ = ENNReal.ofReal ((z.1 - z.2) ^ (-1 : ℝ)) *
              (ENNReal.ofReal ((z.1 - z.2) ^ (-s))) ^ pMinus := by
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpos.le _) (zero_le_one.trans hpm),
              ← Real.rpow_mul hpos.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos.le _),
              ← Real.rpow_add hpos]; ring_nf
        _ ≤ euclideanGagliardoWeight 1 z *
              (‖u z.1 - u z.2‖ₑ / ENNReal.ofReal (dist z.1 z.2 ^ s)) ^ p z := by
            rw [hquot, euclideanGagliardoWeight_def, hd_eq, Real.rpow_one,
              ← ENNReal.ofReal_inv_of_pos hpos, Real.rpow_neg_one]
            exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow_of_exponent_le hge1 hp_ge) zero_le
    · simp [hz]
  have hlower_lt : ∫⁻ z in S, ENNReal.ofReal ((z.1 - z.2) ^ (-2 : ℝ)) ∂(μ.prod μ) < ∞ := by
    have h1 := (lintegral_mono_ae hpt).trans_lt hmod_lt
    rwa [Measure.prod_restrict, lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.restrict_restrict_of_subset hS_sub] at h1
  rw [setLIntegral_prod _ (by fun_prop : Measurable fun z : ℝ × ℝ ↦
    ENNReal.ofReal ((z.1 - z.2) ^ (-2 : ℝ))).aemeasurable] at hlower_lt
  have hinner : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ENNReal.ofReal ((4 * x)⁻¹) ≤
        ∫⁻ y in Set.Ioo (-(1 / 2 : ℝ)) 0, ENNReal.ofReal ((x - y) ^ (-2 : ℝ)) ∂μ := fun x hx ↦ by
    calc ENNReal.ofReal ((4 * x)⁻¹)
        = ENNReal.ofReal ((2 * x) ^ (-2 : ℝ)) * ENNReal.ofReal x := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith [hx.1]) _)]
            congr 1; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg (by linarith [hx.1]), Real.rpow_natCast]; field_simp [hx.1.ne']; ring
      _ = ∫⁻ _ in Set.Ioo (-x) 0, ENNReal.ofReal ((2 * x) ^ (-2 : ℝ)) ∂μ := by
            rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, zero_add]
      _ ≤ ∫⁻ y in Set.Ioo (-x) 0, ENNReal.ofReal ((x - y) ^ (-2 : ℝ)) ∂μ :=
            setLIntegral_mono' measurableSet_Ioo fun y hy ↦ ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos (by linarith [hx.1, hy.2]) (by linarith [hy.1])
                (by norm_num))
      _ ≤ ∫⁻ y in Set.Ioo (-(1 / 2 : ℝ)) 0, ENNReal.ofReal ((x - y) ^ (-2 : ℝ)) ∂μ :=
            lintegral_mono_set (Set.Ioo_subset_Ioo (by linarith [hx.2]) le_rfl)
  have hint4 : IntegrableOn (fun x : ℝ ↦ (4 * x)⁻¹) (Set.Ioo 0 (1 / 2)) μ :=
    ⟨(by fun_prop : Measurable fun x : ℝ ↦ (4 * x)⁻¹).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_mem measurableSet_Ioo |>.mono fun x hx ↦
        inv_nonneg.2 (by linarith [hx.1]))).2
        ((setLIntegral_mono' measurableSet_Ioo hinner).trans_lt hlower_lt)⟩
  have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo 0 (1 / 2)) μ :=
    IntegrableOn.congr_fun (hint4.const_mul (4 : ℝ)) (fun x _ ↦ by
      rw [mul_inv, mul_inv_cancel_left₀ (by norm_num : (4 : ℝ) ≠ 0)]) measurableSet_Ioo
  rcases (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := 1 / 2)).1
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2 hint_inv) with heq | h0
  · norm_num at heq
  · exact h0 Set.left_mem_uIcc

end Witnesses

end PaperLib.MeasureTheory
