module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.MeasureTheory.Function.Basic
import PaperLib.MeasureTheory.Integral.IntegralKernelBound
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.OffDiagonal
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Weak-$L^p$ Quasi-Norms and the Weak-Young Integral Operator Inequality

This module develops the weak-$L^{p,\infty}$ quasi-norm and establishes the generalized Weak-Young
integral operator bound on $\sigma$-finite (and more generally $s$-finite) measure spaces:

1. **Weak-$L^{p,\infty}$ quasi-norm** (`MeasureTheory.weakLpQuasiNorm`): identified with
   `MeasureTheory.eLorentzNorm f (ENNReal.ofReal p) ∞ μ` for $p > 0$, with infimum and tail
   characterizations, homogeneity, a.e. congruence, monotonicity, Chebyshev embedding, and
   quasi-triangle inequalities.
2. **Weak-Young integral operator inequality**: for $1 < r < \infty$ and $1 < p < q < \infty$ with
   $1/p + 1/r = 1/q + 1$, kernel splitting combined with Schur's test yields weak-type $(1, r)$ and
   $(p_0, q_0)$ endpoint bounds, and off-diagonal Marcinkiewicz interpolation yields the strong-type
   $(p, q)$ bound with explicit constant `MeasureTheory.weakYoungConst`.
3. **Non-vacuity and sharpness witnesses**: evaluation on `MeasureTheory.weakLpPowerProfile` and on
   the one-dimensional Riesz kernel $(x, y) \mapsto |x - y|^{-1/r}$ on
   $(\mathbb{R}, \mathrm{volume})$.

## Main declarations

* `MeasureTheory.weakLpQuasiNorm`, `MeasureTheory.weakLpQuasiNorm_eq_eLorentzNorm`,
  `MeasureTheory.weakLpQuasiNorm_le_iff_meas_lt`, `MeasureTheory.weakLpQuasiNorm_eq_sInf`,
  `MeasureTheory.weakLpQuasiNorm_le_eLpNorm`, `MeasureTheory.weakLpQuasiNorm_add_le`.
* `MeasureTheory.weakLpQuasiNorm_lintegral_mul_le_one`,
  `MeasureTheory.weakLpQuasiNorm_lintegral_mul_le`, `MeasureTheory.weakYoungConst`,
  `MeasureTheory.weakYoungConst_pos`, `MeasureTheory.eLpNorm_lintegral_mul_le_weakYoung`,
  `MeasureTheory.ae_integrable_mul_of_weakLpQuasiNorm_le`,
  `MeasureTheory.eLpNorm_integral_mul_le_weakYoung`,
  `MeasureTheory.memLp_integral_mul_of_weakLpQuasiNorm_le`,
  `MeasureTheory.exists_weakYoung_integral_bound`.
* `MeasureTheory.weakLpQuasiNorm_weakLpPowerProfile`,
  `MeasureTheory.weakLpQuasiNorm_rieszKernel1D`, `MeasureTheory.eLpNorm_rieszKernel1D_eq_top`.

## References

* T. Tao, *Harmonic Analysis* (UCLA 247A Lecture Notes), Proposition 6.1.
* G. B. Folland, *Real Analysis*, 2nd ed., Chapter 6; L. Grafakos, *Classical Fourier Analysis*,
  3rd ed., Section 1.4.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Part 1: Weak-$L^{p,\infty}$ Quasi-Norm -/

section WeakLpQuasiNorm

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The **weak-$L^{p,\infty}$ quasi-norm** of `f : α → E` with respect to `μ`:
`⨆ t : ℝ≥0, (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ^ p⁻¹`. -/
def weakLpQuasiNorm {E : Type*} [ENorm E] (f : α → E) (p : ℝ) (μ : Measure α) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ^ p⁻¹

/-- Definitional unfolding of `MeasureTheory.weakLpQuasiNorm`. -/
theorem weakLpQuasiNorm_def {E : Type*} [ENorm E] (f : α → E) (p : ℝ) (μ : Measure α) :
    weakLpQuasiNorm f p μ = ⨆ t : ℝ≥0, (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ^ p⁻¹ := (rfl)

/-- Characterization of an upper bound on `weakLpQuasiNorm` via nonnegative thresholds. -/
theorem weakLpQuasiNorm_le_iff {E : Type*} [ENorm E] {f : α → E} {p : ℝ} {C : ℝ≥0∞} :
    weakLpQuasiNorm f p μ ≤ C ↔
      ∀ t : ℝ≥0, (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ^ p⁻¹ ≤ C :=
  iSup_le_iff

/-- For `0 < p`, `weakLpQuasiNorm f p μ` coincides with `eLorentzNorm f (ENNReal.ofReal p) ∞ μ`. -/
theorem weakLpQuasiNorm_eq_eLorentzNorm {E : Type*} [ENorm E] (f : α → E) {p : ℝ} (hp : 0 < p)
    (μ : Measure α) : weakLpQuasiNorm f p μ = eLorentzNorm f (ENNReal.ofReal p) ∞ μ := by
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt f (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top μ, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le]
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup₂_le fun t (ht : 0 < t) ↦ ?_)
  · rcases eq_or_ne t 0 with rfl | ht0; · simp
    exact le_iSup₂_of_le (t : ℝ) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0))
      (by rw [ENNReal.ofReal_coe_nnreal])
  · rw [ENNReal.ofReal_eq_coe_nnreal ht.le]
    exact le_iSup (fun s : ℝ≥0 ↦ (s : ℝ≥0∞) * μ {x | (s : ℝ≥0∞) < ‖f x‖ₑ} ^ p⁻¹) ⟨t, ht.le⟩

/-- Distribution-tail characterization of `weakLpQuasiNorm f p μ ≤ C` for `0 < p`. -/
theorem weakLpQuasiNorm_le_iff_meas_lt {E : Type*} [ENorm E] {f : α → E} {p : ℝ} (hp : 0 < p)
    {C : ℝ≥0∞} :
    weakLpQuasiNorm f p μ ≤ C ↔
      ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ≤ (C / ENNReal.ofReal t) ^ p := by
  rw [weakLpQuasiNorm_le_iff]; refine ⟨fun h t ht ↦ ?_, fun h t ↦ ?_⟩
  · let tnn : ℝ≥0 := ⟨t, ht.le⟩
    have h1 := h tnn
    rw [show (tnn : ℝ≥0∞) = ENNReal.ofReal t from (ENNReal.ofReal_eq_coe_nnreal ht.le).symm] at h1
    have hdiv : μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ^ p⁻¹ ≤ C / ENNReal.ofReal t :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht).ne')
        (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
    have hpow := ENNReal.rpow_le_rpow hdiv hp.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at hpow
  · rcases eq_or_ne t 0 with rfl | ht0; · simp
    have h1 := h (t : ℝ) (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0))
    rw [ENNReal.ofReal_coe_nnreal] at h1
    have hpow := ENNReal.rpow_le_rpow h1 (inv_nonneg.2 hp.le)
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one] at hpow
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 ht0))
      (Or.inl ENNReal.coe_ne_top)).1 hpow

/-- Weak-$L^p$ tail measure bound for `0 < p` and `0 < t`. -/
theorem meas_lt_le_div_weakLpQuasiNorm {E : Type*} [ENorm E] (f : α → E) {p t : ℝ}
    (hp : 0 < p) (ht : 0 < t) (μ : Measure α) :
    μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ≤ (weakLpQuasiNorm f p μ / ENNReal.ofReal t) ^ p :=
  (weakLpQuasiNorm_le_iff_meas_lt hp).1 le_rfl t ht

/-- Infimum characterization of `weakLpQuasiNorm` for `0 < p`. -/
theorem weakLpQuasiNorm_eq_sInf {E : Type*} [ENorm E] (f : α → E) {p : ℝ} (hp : 0 < p)
    (μ : Measure α) :
    weakLpQuasiNorm f p μ =
      sInf {C : ℝ≥0∞ | ∀ t : ℝ≥0, (t : ℝ≥0∞) ^ p * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ≤ C ^ p} := by
  rw [show {C : ℝ≥0∞ | ∀ t : ℝ≥0, (t : ℝ≥0∞) ^ p * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ≤ C ^ p} =
      Set.Ici (weakLpQuasiNorm f p μ) by
    ext C; simp only [mem_ofPred_eq, mem_Ici, weakLpQuasiNorm_le_iff]
    refine forall_congr' fun t ↦ ?_
    rw [← show ((t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} ^ p⁻¹) ^ p =
          (t : ℝ≥0∞) ^ p * μ {x | (t : ℝ≥0∞) < ‖f x‖ₑ} by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
          ENNReal.rpow_one], ENNReal.rpow_le_rpow_iff hp], csInf_Ici]

/-- `weakLpQuasiNorm` vanishes on the zero function when `0 < p`. -/
@[simp, grind =]
theorem weakLpQuasiNorm_zero {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    {p : ℝ} (hp : 0 < p) (μ : Measure α) : weakLpQuasiNorm (0 : α → E) p μ = 0 :=
  le_antisymm (weakLpQuasiNorm_le_iff.2 fun _ ↦ by
    simp [ENNReal.zero_rpow_of_pos (inv_pos.2 hp)]) zero_le

/-- `weakLpQuasiNorm` vanishes on the zero measure when `0 < p`. -/
@[simp, grind =]
theorem weakLpQuasiNorm_zero_measure {E : Type*} [ENorm E] (f : α → E) {p : ℝ} (hp : 0 < p) :
    weakLpQuasiNorm f p (0 : Measure α) = 0 :=
  le_antisymm (weakLpQuasiNorm_le_iff.2 fun _ ↦ by
    simp [ENNReal.zero_rpow_of_pos (inv_pos.2 hp)]) zero_le

/-- Negation invariance of `weakLpQuasiNorm`. -/
@[simp, grind =]
theorem weakLpQuasiNorm_neg {E : Type*} [SeminormedAddCommGroup E] (f : α → E) (p : ℝ)
    (μ : Measure α) : weakLpQuasiNorm (-f) p μ = weakLpQuasiNorm f p μ := by
  simp only [weakLpQuasiNorm_def, Pi.neg_apply, eNorm_neg]

/-- `weakLpQuasiNorm` depends only on the pointwise extended norm `‖f ·‖ₑ`. -/
@[simp]
theorem weakLpQuasiNorm_enorm {E : Type*} [ENorm E] (f : α → E) (p : ℝ) (μ : Measure α) :
    weakLpQuasiNorm (fun x ↦ ‖f x‖ₑ) p μ = weakLpQuasiNorm f p μ := by
  simp only [weakLpQuasiNorm_def, eNorm_eq_self]

/-- Almost-everywhere equal functions have identical `weakLpQuasiNorm`. -/
theorem weakLpQuasiNorm_congr_ae {E : Type*} [ENorm E] {f g : α → E} (h : f =ᵐ[μ] g) (p : ℝ) :
    weakLpQuasiNorm f p μ = weakLpQuasiNorm g p μ :=
  iSup_congr fun _ ↦ congrArg _ (congrArg (· ^ p⁻¹)
    (measure_congr (h.mono fun _ hx ↦ by simp [hx])))

/-- If `weakLpQuasiNorm f p μ = 0` for `0 < p`, then `‖f x‖ₑ = 0` for `μ`-almost every `x`. -/
theorem ae_enorm_eq_zero_of_weakLpQuasiNorm_eq_zero {E : Type*} [ENorm E] {f : α → E}
    {p : ℝ} (hp : 0 < p) (hf0 : weakLpQuasiNorm f p μ = 0) : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 := by
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ n : ℕ, {x | ENNReal.ofReal ((n + 1 : ℝ)⁻¹) < ‖f x‖ₑ})
    (fun x hx ↦ ?_) (measure_iUnion_null fun n : ℕ ↦ ?_)
  · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
    refine mem_iUnion.2 ⟨n, lt_of_le_of_lt ?_ hn⟩
    rw [ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
    exact ENNReal.inv_le_inv' le_self_add
  · have hb := meas_lt_le_div_weakLpQuasiNorm f hp
      (inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)) μ
    rw [hf0, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hp] at hb; exact nonpos_iff_eq_zero.1 hb

/-- Scalar homogeneity of `weakLpQuasiNorm` for `0 < p`. -/
theorem weakLpQuasiNorm_const_smul {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (c : 𝕜) (f : α → E) {p : ℝ} (hp : 0 < p) (μ : Measure α) :
    weakLpQuasiNorm (c • f) p μ = ‖c‖ₑ * weakLpQuasiNorm f p μ := by
  rw [weakLpQuasiNorm_eq_eLorentzNorm _ hp, weakLpQuasiNorm_eq_eLorentzNorm _ hp,
    eLorentzNorm_const_smul]

/-- Extended nonnegative scalar homogeneity of `weakLpQuasiNorm` for `0 < p`. -/
theorem weakLpQuasiNorm_const_mul_ennreal (a : ℝ≥0∞) (f : α → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (μ : Measure α) : weakLpQuasiNorm (fun x ↦ a * f x) p μ = a * weakLpQuasiNorm f p μ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa [Pi.zero_def] using weakLpQuasiNorm_zero (E := ℝ≥0∞) hp μ
  rcases eq_or_ne a ∞ with rfl | hatop
  · rcases eq_or_ne (weakLpQuasiNorm f p μ) 0 with hf0 | hf0
    · have hae0 : (fun x ↦ ∞ * f x) =ᵐ[μ] (0 : α → ℝ≥0∞) :=
        (ae_enorm_eq_zero_of_weakLpQuasiNorm_eq_zero hp hf0).mono fun _ hx ↦ by
          rw [eNorm_eq_self] at hx; simp [hx]
      rw [weakLpQuasiNorm_congr_ae hae0, weakLpQuasiNorm_zero hp, hf0, mul_zero]
    · have hpos : 0 < μ {x | (0 : ℝ≥0∞) < f x} := by
        by_contra hle; exact hf0 ((weakLpQuasiNorm_congr_ae (ae_iff.2 (measure_mono_null
          (fun _ hx ↦ pos_iff_ne_zero.2 hx) (nonpos_iff_eq_zero.1 (not_lt.1 hle)))) p).trans
          (weakLpQuasiNorm_zero hp μ))
      have hmeas_eq : ∀ t : ℝ≥0, {x | (t : ℝ≥0∞) < ‖∞ * f x‖ₑ} = {x | (0 : ℝ≥0∞) < f x} :=
        fun _ ↦ by
          ext x; simp only [mem_ofPred_eq, eNorm_eq_self]
          rcases eq_or_ne (f x) 0 with hx | hx
          · simp [hx]
          · simp [ENNReal.top_mul hx, pos_iff_ne_zero.2 hx, ENNReal.coe_lt_top]
      rw [ENNReal.top_mul hf0, weakLpQuasiNorm_def]; simp_rw [hmeas_eq]
      rw [← ENNReal.iSup_mul, iSup_eq_top.2 fun b hb ↦ by
        lift b to ℝ≥0 using hb.ne; exact ⟨b + 1, ENNReal.coe_lt_coe.2 (lt_add_one b)⟩,
        ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg hpos (inv_nonneg.2 hp.le)).ne']
  · lift a to ℝ≥0 using hatop
    rw [weakLpQuasiNorm_def, weakLpQuasiNorm_def, ENNReal.mul_iSup,
      ← (Equiv.mulLeft₀ a (ENNReal.coe_ne_zero.1 ha0)).iSup_comp]
    refine iSup_congr fun t ↦ ?_
    simp only [Equiv.mulLeft₀_apply, ENNReal.coe_mul, mul_assoc, eNorm_eq_self]
    rw [show {x | (a : ℝ≥0∞) * (t : ℝ≥0∞) < (a : ℝ≥0∞) * f x} = {x | (t : ℝ≥0∞) < f x} by
      ext x; exact ENNReal.mul_lt_mul_iff_right ha0 ENNReal.coe_ne_top]

/-- Pointwise a.e. monotonicity of `weakLpQuasiNorm` for `0 ≤ p`. -/
theorem weakLpQuasiNorm_mono_ae {E₁ E₂ : Type*} [ENorm E₁] [ENorm E₂] {f : α → E₁} {g : α → E₂}
    {p : ℝ} (hp : 0 ≤ p) (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    weakLpQuasiNorm f p μ ≤ weakLpQuasiNorm g p μ :=
  iSup_mono fun _ ↦ mul_le_mul_right (ENNReal.rpow_le_rpow
    (measure_mono_ae (h.mono fun _ hx hlt ↦ lt_of_lt_of_le hlt hx)) (inv_nonneg.2 hp)) _

/-- **Chebyshev / Markov embedding**: for `0 < p`,
`weakLpQuasiNorm f p μ ≤ eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem weakLpQuasiNorm_le_eLpNorm {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (f : α → E) {p : ℝ} (hp : 0 < p) (μ : Measure α) :
    weakLpQuasiNorm f p μ ≤ eLpNorm f (ENNReal.ofReal p) μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [weakLpQuasiNorm_eq_eLorentzNorm f hp μ, ← eLorentzNorm_same_eq_eLpNorm hf]
    exact eLorentzNorm_top_right_le_same f (ENNReal.ofReal p) μ
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top

/-- Sharp quasi-triangle inequality for `weakLpQuasiNorm` for `0 < p`, with factor `2 ^ p⁻¹`. -/
theorem weakLpQuasiNorm_add_le_rpow {E : Type*} [SeminormedAddCommGroup E] (f g : α → E)
    {p : ℝ} (hp : 0 < p) (μ : Measure α) :
    weakLpQuasiNorm (f + g) p μ ≤
      ENNReal.ofReal (2 ^ p⁻¹) * (weakLpQuasiNorm f p μ + weakLpQuasiNorm g p μ) := by
  rw [weakLpQuasiNorm_eq_eLorentzNorm _ hp, weakLpQuasiNorm_eq_eLorentzNorm _ hp,
    weakLpQuasiNorm_eq_eLorentzNorm _ hp]
  simpa [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le] using
    eLorentzNorm_add_le f g (ENNReal.ofReal_pos.2 hp).ne' ENNReal.top_ne_zero μ

/-- Quasi-triangle inequality for `weakLpQuasiNorm` for `1 ≤ p`, with factor `2`. -/
theorem weakLpQuasiNorm_add_le {E : Type*} [SeminormedAddCommGroup E] (f g : α → E)
    {p : ℝ} (hp : 1 ≤ p) (μ : Measure α) :
    weakLpQuasiNorm (f + g) p μ ≤ 2 * (weakLpQuasiNorm f p μ + weakLpQuasiNorm g p μ) :=
  (weakLpQuasiNorm_add_le_rpow f g (zero_lt_one.trans_le hp) μ).trans (mul_le_mul_left (by
    simpa using ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le one_le_two
      (inv_le_one_of_one_le₀ hp)).trans_eq (Real.rpow_one 2))) _)

/-- Evaluation of `weakLpQuasiNorm` on a constant indicator function for `0 < p`. -/
theorem weakLpQuasiNorm_indicator {E : Type*} [TopologicalSpace E] [ESeminormedAddMonoid E]
    (A : Set α) (v : E) {p : ℝ} (hp : 0 < p) (μ : Measure α) :
    weakLpQuasiNorm (A.indicator fun _ ↦ v) p μ = μ A ^ p⁻¹ * ‖v‖ₑ := by
  rw [weakLpQuasiNorm_eq_eLorentzNorm _ hp,
    eLorentzNorm_indicator_top_right A v (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top μ,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le]

end WeakLpQuasiNorm

/-! ### Part 2: Weak-Young Integral Operator Bound -/

section WeakYoung

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma aemeasurable_ite_le {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (c : ℝ≥0∞) :
    AEMeasurable (fun x ↦ if f x ≤ c then f x else 0) μ :=
  (show (fun x ↦ if f x ≤ c then f x else 0) = {x | f x ≤ c}.indicator f by
    ext x; simp [indicator_apply]) ▸ hf.indicator₀ (nullMeasurableSet_le hf aemeasurable_const)

private lemma aemeasurable_ite_lt {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (c : ℝ≥0∞) :
    AEMeasurable (fun x ↦ if c < f x then f x else 0) μ :=
  (show (fun x ↦ if c < f x then f x else 0) = {x | c < f x}.indicator f by
    ext x; simp [indicator_apply]) ▸ hf.indicator₀ (nullMeasurableSet_lt aemeasurable_const hf)

private lemma meas_lt_le_ofReal_rpow_neg {f : α → ℝ≥0∞} {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (hC : weakLpQuasiNorm f r μ ≤ 1) :
    μ {x | ENNReal.ofReal u < f x} ≤ ENNReal.ofReal (u ^ (-r)) :=
  ((by simpa only [eNorm_eq_self] using (weakLpQuasiNorm_le_iff_meas_lt hr).1 hC u hu :
    μ {x | ENNReal.ofReal u < f x} ≤ (1 / ENNReal.ofReal u) ^ r)).trans_eq (by
      rw [one_div, ← ENNReal.ofReal_inv_of_pos hu, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hu),
        Real.inv_rpow hu.le, ← Real.rpow_neg hu.le])

private lemma set_lt_lintegral_mul_eq_empty_of_ae_zero {β : Type*} {K : α → β → ℝ≥0∞}
    {g : α → ℝ≥0∞} (hg0 : ∀ᵐ z ∂μ, g z = 0) (t : ℝ≥0∞) :
    {y | t < ∫⁻ z, K z y * g z ∂μ} = ∅ := by
  ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
  rw [(lintegral_congr_ae (hg0.mono fun _ hz ↦ by simp [hz])).trans lintegral_zero]; exact zero_le

private lemma lt_half_of_lt_add_half {t : ℝ} (ht : 0 < t) {a b : ℝ≥0∞}
    (hlt : ENNReal.ofReal t < a) (hle : a ≤ ENNReal.ofReal (t / 2) + b) :
    ENNReal.ofReal (t / 2) < b := by
  by_contra h
  exact (lt_of_lt_of_le hlt (hle.trans ((add_le_add_right (not_lt.1 h) _).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves])))).false

private lemma ofReal_two_rpow_mul_half_rpow {t a b : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (2 ^ a * t ^ (b - a)) * ENNReal.ofReal (t / 2) ^ a = ENNReal.ofReal t ^ b := by
  rw [ENNReal.ofReal_rpow_of_pos (half_pos ht), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_pos ht]; congr 1
  rw [Real.div_rpow ht.le two_pos.le,
    show 2 ^ a * t ^ (b - a) * (t ^ a / 2 ^ a) = t ^ (b - a) * t ^ a by
      field_simp [(Real.rpow_pos_of_pos two_pos a).ne'], ← Real.rpow_add ht, sub_add_cancel]

private lemma lintegral_truncBelow_rpow_le {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {r s : ℝ} (hr : 0 < r) (hrs : r < s) {lam : ℝ} (hlam : 0 < lam)
    (hC : weakLpQuasiNorm f r μ ≤ 1) :
    ∫⁻ x, (if f x ≤ ENNReal.ofReal lam then f x else 0) ^ s ∂μ ≤
      ENNReal.ofReal (s / (s - r) * lam ^ (s - r)) := by
  have hs : 0 < s := hr.trans hrs
  set fLow : α → ℝ≥0∞ := fun x ↦ if f x ≤ ENNReal.ofReal lam then f x else 0
  have hunion : Ioi (0 : ℝ) = Ioo 0 lam ∪ Ici lam := by
    ext u; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun hu ↦ (lt_or_ge u lam).imp (⟨hu, ·⟩) id, fun h ↦ h.elim And.left hlam.trans_le⟩
  have hzero : ∫⁻ u in Ici lam,
      μ {x | ENNReal.ofReal u < fLow x} * ENNReal.ofReal (u ^ (s - 1)) = 0 :=
    (setLIntegral_congr_fun measurableSet_Ici (g := fun _ ↦ 0) fun u (hu : lam ≤ u) ↦ by
      rw [show {x | ENNReal.ofReal u < fLow x} = ∅ by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, fLow]
        split_ifs with h; exacts [h.trans (ENNReal.ofReal_le_ofReal hu), zero_le],
        measure_empty, zero_mul]).trans lintegral_zero
  rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ (aemeasurable_ite_le hf _) hs,
    hunion, lintegral_union measurableSet_Ici
      (disjoint_left.2 fun _ (h1 : _ ∈ Ioo _ _) (h2 : _ ∈ Ici _) ↦ h1.2.not_ge h2), hzero, add_zero]
  refine (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun u hu ↦
    (mul_le_mul_left ((measure_mono fun x hx ↦ by
      simp only [mem_ofPred_eq] at hx ⊢
      split_ifs at hx with h; exacts [hx, (not_lt_zero hx).elim]).trans
      (meas_lt_le_ofReal_rpow_neg hr hu.1 hC)) _).trans_eq (by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu.1.le _), ← Real.rpow_add hu.1])) _).trans_eq
    ?_
  rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hlam.le,
    show -r + (s - 1) + 1 = s - r by ring, ← ENNReal.ofReal_mul hs.le]
  congr 1; ring

private lemma lintegral_truncAbove_le {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {r : ℝ} (hr : 1 < r) {lam : ℝ} (hlam : 0 < lam) (hC : weakLpQuasiNorm f r μ ≤ 1) :
    ∫⁻ x, (if ENNReal.ofReal lam < f x then f x else 0) ∂μ ≤
      ENNReal.ofReal (r / (r - 1) * lam ^ (1 - r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hdiff : 0 < r - 1 := sub_pos.2 hr
  set fHi : α → ℝ≥0∞ := fun x ↦ if ENNReal.ofReal lam < f x then f x else 0
  have hlayer : ∫⁻ x, fHi x ∂μ = ∫⁻ u in Ioi (0 : ℝ), μ {x | ENNReal.ofReal u < fHi x} := by
    simpa using TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ
      (aemeasurable_ite_lt hf _) one_pos
  have hpart1 : ∫⁻ u in Ioc (0 : ℝ) lam, μ {x | ENNReal.ofReal u < fHi x} ≤
      ENNReal.ofReal (lam ^ (1 - r)) :=
    (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ (measure_mono fun x hx ↦ by
      simp only [mem_ofPred_eq, fHi] at hx; simp only [mem_ofPred_eq]
      split_ifs at hx with h; exacts [h, (not_lt_zero hx).elim]).trans
      (meas_lt_le_ofReal_rpow_neg hr0 hlam hC)).trans_eq (by
        simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), ← Real.rpow_add_one hlam.ne',
          show -r + 1 = 1 - r by ring])
  have hpart2 : ∫⁻ u in Ioi lam, μ {x | ENNReal.ofReal u < fHi x} ≤
      ENNReal.ofReal (1 / (r - 1) * lam ^ (1 - r)) :=
    (setLIntegral_mono' measurableSet_Ioi fun u (hu : lam < u) ↦ (measure_mono fun x hx ↦ by
      simp only [mem_ofPred_eq, fHi] at hx; simp only [mem_ofPred_eq]
      split_ifs at hx with h; exacts [hx, (not_lt_zero hx).elim]).trans
      (meas_lt_le_ofReal_rpow_neg hr0 (hlam.trans hu) hC)).trans_eq (by
        rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hlam]
        congr 1; rw [show (-r + 1 : ℝ) = 1 - r by ring]
        field_simp [show (1 - r : ℝ) ≠ 0 by linarith, hdiff.ne']; ring)
  rw [hlayer, ← Ioc_union_Ioi_eq_Ioi hlam.le,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  refine (add_le_add hpart1 hpart2).trans_eq ?_
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hlam.le _) (by positivity)]
  congr 1; field_simp [hdiff.ne']; ring

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

private lemma ae_aemeasurable_left [SFinite ν] {K : α → β → ℝ≥0∞}
    (hK : AEMeasurable (uncurry K) (μ.prod ν)) : ∀ᵐ z ∂μ, AEMeasurable (K z) ν :=
  (Measure.ae_ae_of_ae_prod hK.ae_eq_mk).mono fun _ h ↦
    (hK.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (h.mono fun _ h ↦ h.symm)

private lemma ae_aemeasurable_right [SFinite μ] [SFinite ν] {K : α → β → ℝ≥0∞}
    (hK : AEMeasurable (uncurry K) (μ.prod ν)) : ∀ᵐ y ∂ν, AEMeasurable (fun z ↦ K z y) μ :=
  (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν)
    (ν := μ)).quasiMeasurePreserving.ae hK.ae_eq_mk)).mono fun _ h ↦
      (hK.measurable_mk.comp measurable_prodMk_right).aemeasurable.congr (h.mono fun _ h ↦ h.symm)

private lemma ae_lintegral_mul_eq_zero_of_ae_weakLp_zero [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν)) {r : ℝ} (hr : 0 < r)
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ K z y) r ν ≤ 0) (g : α → ℝ≥0∞) :
    (fun y ↦ ∫⁻ z, K z y * g z ∂μ) =ᵐ[ν] 0 := by
  have hprod' : ∀ᵐ p ∂(μ.prod ν), hK.mk (uncurry K) p = 0 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hK.measurable_mk measurable_const)]
    filter_upwards [hrow, Measure.ae_ae_of_ae_prod hK.ae_eq_mk] with z hz hzeq
    filter_upwards [ae_enorm_eq_zero_of_weakLpQuasiNorm_eq_zero hr (nonpos_iff_eq_zero.1 hz), hzeq]
      with y hy1 hy2
    rw [← hy2]; simpa [eNorm_eq_self] using hy1
  have hswap : ∀ᵐ p ∂(ν.prod μ), K p.2 p.1 = 0 :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae
      ((hK.ae_eq_mk.and hprod').mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2)
  exact (Measure.ae_ae_of_ae_prod hswap).mono fun _ hy ↦
    (lintegral_congr_ae (hy.mono fun _ hz ↦ by simp [hz])).trans lintegral_zero

private lemma rpow_mul_meas_lt_lintegral_mul_le_one_unit [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {r : ℝ} (hr : 1 < r) (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ K z y) r ν ≤ 1)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) (t : ℝ≥0∞) :
    t ^ r * ν {y | t < ∫⁻ z, K z y * g z ∂μ} ≤
      ENNReal.ofReal (2 ^ r * r / (r - 1)) * (∫⁻ z, g z ∂μ) ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr; set N := ∫⁻ z, g z ∂μ
  rcases eq_or_ne t 0 with rfl | ht0; · simp [ENNReal.zero_rpow_of_pos hr0]
  rcases eq_or_ne t ∞ with rfl | httop; · simp
  rcases eq_or_ne N 0 with hN0 | hN0
  · simp [set_lt_lintegral_mul_eq_empty_of_ae_zero ((lintegral_eq_zero_iff' hg).1 hN0)]
  rcases eq_or_ne N ∞ with hNtop | hNtop
  · rw [hNtop, ENNReal.top_rpow_of_pos hr0, ENNReal.mul_top (ENNReal.ofReal_pos.2
      (div_pos (mul_pos (Real.rpow_pos_of_pos two_pos r) hr0) (sub_pos.2 hr))).ne']; exact le_top
  set tR : ℝ := t.toReal; set NR : ℝ := N.toReal
  have htR : 0 < tR := ENNReal.toReal_pos ht0 httop
  have hNR : 0 < NR := ENNReal.toReal_pos hN0 hNtop
  have ht_eq : ENNReal.ofReal tR = t := ENNReal.ofReal_toReal httop
  have hN_eq : ENNReal.ofReal NR = N := ENNReal.ofReal_toReal hNtop
  set lam : ℝ := tR / (2 * NR); have hlam : 0 < lam := div_pos htR (by positivity)
  set KHi : α → β → ℝ≥0∞ := fun z y ↦ if ENNReal.ofReal lam < K z y then K z y else 0
  have hKHi_meas : AEMeasurable (uncurry KHi) (μ.prod ν) := aemeasurable_ite_lt hK _
  have hsub : {y | t < ∫⁻ z, K z y * g z ∂μ} ⊆
      {y | ENNReal.ofReal (tR / 2) ≤ ∫⁻ z, KHi z y * g z ∂μ} := fun y hy ↦
    (lt_half_of_lt_add_half htR (ht_eq.symm ▸ hy) <|
      (lintegral_mono (g := fun z ↦ ENNReal.ofReal lam * g z + KHi z y * g z) fun z ↦ by
        by_cases h : ENNReal.ofReal lam < K z y
        · simp [KHi, h]
        · simp only [KHi, h, ↓reduceIte, zero_mul, add_zero]
          exact mul_le_mul_left (not_lt.1 h) _).trans_eq
        (by
          rw [lintegral_add_left' (hg.const_mul _), lintegral_const_mul'' _ hg]
          change ENNReal.ofReal lam * N + ∫⁻ z, KHi z y * g z ∂μ =
            ENNReal.ofReal (tR / 2) + ∫⁻ z, KHi z y * g z ∂μ
          rw [← hN_eq, ← ENNReal.ofReal_mul hlam.le]; congr 2
          dsimp [lam]; field_simp [hNR.ne'])).le
  have hswap_prod : AEMeasurable (uncurry fun y z ↦ KHi z y * g z) (ν.prod μ) :=
    (hKHi_meas.mul hg.comp_fst).comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving
  have hmarkov : ENNReal.ofReal (tR / 2) * ν {y | t < ∫⁻ z, K z y * g z ∂μ} ≤
      ENNReal.ofReal (r / (r - 1) * lam ^ (1 - r)) * N :=
    ((mul_le_mul_right (measure_mono hsub) _).trans
      (mul_meas_ge_le_lintegral₀ (hKHi_meas.mul hg.comp_fst).lintegral_prod_left' _)).trans <|
      (lintegral_lintegral_swap hswap_prod).trans_le <|
        (lintegral_mono_ae ((hrow.and (ae_aemeasurable_left hK)).mono fun z ⟨hz, hKz⟩ ↦ by
          change ∫⁻ y, KHi z y * g z ∂ν ≤ ENNReal.ofReal (r / (r - 1) * lam ^ (1 - r)) * g z
          rw [lintegral_mul_const'' _ (aemeasurable_ite_lt hKz _)]
          exact mul_le_mul_left (lintegral_truncAbove_le hKz hr hlam hz) _)).trans_eq
          (lintegral_const_mul'' _ hg)
  have hmul := mul_le_mul_right hmarkov (ENNReal.ofReal (2 ^ (1 : ℝ) * tR ^ (r - 1)))
  rw [← mul_assoc, ← ENNReal.rpow_one (ENNReal.ofReal (tR / 2)),
    ofReal_two_rpow_mul_half_rpow htR, ht_eq] at hmul
  refine hmul.trans_eq ?_
  rw [Real.rpow_one, ← hN_eq, ENNReal.ofReal_rpow_of_pos hNR, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]; congr 1
  rw [show lam ^ (1 - r) = tR ^ (1 - r) * (2 ^ (r - 1) * NR ^ (r - 1)) by
    dsimp [lam]; rw [Real.div_rpow htR.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), show -(1 - r) = r - 1 by ring,
      Real.mul_rpow two_pos.le hNR.le]]
  calc 2 * tR ^ (r - 1) * (r / (r - 1) * (tR ^ (1 - r) * (2 ^ (r - 1) * NR ^ (r - 1)))) * NR
      = (2 ^ (r - 1) * 2) * (r / (r - 1)) * (tR ^ (r - 1) * tR ^ (1 - r)) *
          (NR ^ (r - 1) * NR) := by ring
    _ = 2 ^ r * r / (r - 1) * NR ^ r := by
        rw [← Real.rpow_add_one two_pos.ne', ← Real.rpow_add_one hNR.ne', sub_add_cancel,
          ← Real.rpow_add htR, show r - 1 + (1 - r) = 0 by ring, Real.rpow_zero]; ring

private lemma rpow_mul_meas_lt_lintegral_mul_le_unit [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p₀ q₀ r : ℝ} (hp₀ : 1 < p₀) (hr : 1 < r) (hq₀ : 0 < q₀) (hpqr : 1 / p₀ + 1 / r = 1 / q₀ + 1)
    (hcol : ∀ᵐ y ∂ν, weakLpQuasiNorm (fun z ↦ K z y) r μ ≤ 1)
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ K z y) r ν ≤ 1)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) (t : ℝ≥0∞) :
    let p₀' : ℝ := p₀ / (p₀ - 1); let b₂ : ℝ := (p₀' / (p₀' - r)) ^ p₀'⁻¹
    t ^ q₀ * ν {y | t < ∫⁻ z, K z y * g z ∂μ} ≤
      ENNReal.ofReal (2 ^ p₀ * (r / (r - 1)) ^ p₀ * (2 * b₂) ^ (q₀ - p₀)) *
        (∫⁻ z, g z ^ p₀ ∂μ) ^ (q₀ / p₀) := by
  intro p₀' b₂
  have hp₀0 : 0 < p₀ := zero_lt_one.trans hp₀; have hr0 : 0 < r := zero_lt_one.trans hr
  have hp₀_conj : p₀.HolderConjugate p₀' := .conjExponent hp₀
  have hp₀'_pos : 0 < p₀' := hp₀_conj.symm.pos
  have hq₀_inv : q₀⁻¹ = p₀⁻¹ + r⁻¹ - 1 := by simp only [one_div] at hpqr; linarith
  have hp₀'_inv : p₀'⁻¹ = 1 - p₀⁻¹ := by linarith [hp₀_conj.inv_add_inv_eq_one]
  have hr_lt_p₀' : r < p₀' := (inv_lt_inv₀ hp₀'_pos hr0).1 (by linarith [inv_pos.2 hq₀])
  have hb₂_pos : 0 < b₂ := Real.rpow_pos_of_pos (div_pos hp₀'_pos (sub_pos.2 hr_lt_p₀')) _
  have hK₁_pos : 0 < 2 ^ p₀ * (r / (r - 1)) ^ p₀ * (2 * b₂) ^ (q₀ - p₀) := by
    have : 0 < r / (r - 1) := div_pos hr0 (sub_pos.2 hr); positivity
  set I := ∫⁻ z, g z ^ p₀ ∂μ
  rcases eq_or_ne t 0 with rfl | ht0; · simp [ENNReal.zero_rpow_of_pos hq₀]
  rcases eq_or_ne t ∞ with rfl | httop; · simp
  rcases eq_or_ne I 0 with hI0 | hI0
  · simp [set_lt_lintegral_mul_eq_empty_of_ae_zero (((lintegral_eq_zero_iff' (hg.pow_const p₀)).1
      hI0).mono fun _ hz ↦ by
        by_contra hgz; exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hgz) hp₀0.le).ne' hz)]
  rcases eq_or_ne I ∞ with hItop | hItop
  · rw [hItop, ENNReal.top_rpow_of_pos (div_pos hq₀ hp₀0),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hK₁_pos).ne']; exact le_top
  set tR : ℝ := t.toReal; set NR : ℝ := I.toReal ^ p₀⁻¹
  have htR : 0 < tR := ENNReal.toReal_pos ht0 httop
  have hIR : 0 < I.toReal := ENNReal.toReal_pos hI0 hItop
  have hNR : 0 < NR := Real.rpow_pos_of_pos hIR _
  have ht_eq : ENNReal.ofReal tR = t := ENNReal.ofReal_toReal httop
  have hI_eq : ENNReal.ofReal (NR ^ p₀) = I := by
    rw [← Real.rpow_mul hIR.le, inv_mul_cancel₀ hp₀0.ne', Real.rpow_one]
    exact ENNReal.ofReal_toReal hItop
  set lam : ℝ := (tR / (2 * b₂ * NR)) ^ (q₀ / r)
  have hlam : 0 < lam := Real.rpow_pos_of_pos (div_pos htR (by positivity)) _
  set KLow : α → β → ℝ≥0∞ := fun z y ↦ if K z y ≤ ENNReal.ofReal lam then K z y else 0
  set KHi : α → β → ℝ≥0∞ := fun z y ↦ if ENNReal.ofReal lam < K z y then K z y else 0
  have hKHi_meas : AEMeasurable (uncurry KHi) (μ.prod ν) := aemeasurable_ite_lt hK _
  have hLow_ae : ∀ᵐ y ∂ν, ∫⁻ z, KLow z y * g z ∂μ ≤ ENNReal.ofReal (tR / 2) := by
    filter_upwards [hcol, ae_aemeasurable_right hK] with y hy hKy
    have hpow := ENNReal.rpow_le_rpow (lintegral_truncBelow_rpow_le hKy hr0 hr_lt_p₀' hlam hy)
      (one_div_nonneg.2 hp₀'_pos.le)
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp₀_conj.symm
      (aemeasurable_ite_le hKy _) hg).trans ((mul_le_mul_left hpow _).trans_eq ?_)
    have hI_eq' : ENNReal.ofReal (NR ^ p₀) = ∫⁻ a, g a ^ p₀ ∂μ := hI_eq
    rw [← hI_eq', ENNReal.ofReal_rpow_of_pos (by positivity),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hNR _), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.mul_rpow (div_nonneg hp₀'_pos.le (sub_pos.2 hr_lt_p₀').le) (by positivity),
      ← Real.rpow_mul hlam.le, ← Real.rpow_mul hNR.le]; simp_rw [one_div]
    rw [mul_inv_cancel₀ hp₀0.ne', Real.rpow_one,
      show (p₀' - r) * p₀'⁻¹ = r / q₀ by
        rw [show (p₀' - r) * p₀'⁻¹ = 1 - r * p₀'⁻¹ by field_simp [hp₀'_pos.ne'], hp₀'_inv,
          show 1 - r * (1 - p₀⁻¹) = r * (p₀⁻¹ + r⁻¹ - 1) by field_simp [hr0.ne']; ring,
          ← hq₀_inv, div_eq_mul_inv],
      show lam ^ (r / q₀) = tR / (2 * b₂ * NR) by
        dsimp [lam]; rw [← Real.rpow_mul (div_pos htR (by positivity)).le,
          show q₀ / r * (r / q₀) = 1 by field_simp [hr0.ne', hq₀.ne'], Real.rpow_one]]
    change b₂ * (tR / (2 * b₂ * NR)) * NR = tR / 2; field_simp [hb₂_pos.ne', hNR.ne']
  set AHi : ℝ≥0∞ := ENNReal.ofReal (r / (r - 1) * lam ^ (1 - r))
  have hswap_KHi : AEMeasurable (uncurry fun y z ↦ KHi z y) (ν.prod μ) :=
    hKHi_meas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving
  have hschur : ∫⁻ y, (∫⁻ z, KHi z y * g z ∂μ) ^ p₀ ∂ν ≤ AHi ^ p₀ * I :=
    (TauCeti.lintegral_rpow_lintegral_mul_le (μ := ν) (ν := μ) hswap_KHi hg hp₀.le
      ((hcol.and (ae_aemeasurable_right hK)).mono fun _ ⟨hy, hKy⟩ ↦
        lintegral_truncAbove_le hKy hr hlam hy)
      ((hrow.and (ae_aemeasurable_left hK)).mono fun _ ⟨hz, hKz⟩ ↦
        lintegral_truncAbove_le hKz hr hlam hz)).trans_eq (by
          congr 1
          calc AHi ^ (p₀ - 1) * AHi = AHi ^ (p₀ - 1) * AHi ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
            _ = AHi ^ p₀ := by rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hp₀.le)
                zero_le_one, sub_add_cancel])
  have hsub_ae : ∀ᵐ y ∂ν, t < ∫⁻ z, K z y * g z ∂μ →
      ENNReal.ofReal (tR / 2) < ∫⁻ z, KHi z y * g z ∂μ := by
    filter_upwards [hLow_ae, ae_aemeasurable_right hK] with y hyLow hKy hy
    exact lt_half_of_lt_add_half htR (ht_eq.symm ▸ hy) <|
      (lintegral_congr (g := fun z ↦ KLow z y * g z + KHi z y * g z) fun z ↦ by
        by_cases h : ENNReal.ofReal lam < K z y
        · simp [KLow, KHi, h, not_le.2 h]
        · simp [KLow, KHi, h, not_lt.1 h]).trans_le <|
        (lintegral_add_left' ((aemeasurable_ite_le hKy _).mul hg) _).trans_le
          (add_le_add_left hyLow _)
  have h1 : ν {y | t < ∫⁻ z, K z y * g z ∂μ} ≤
      ν {y | ENNReal.ofReal (tR / 2) < ∫⁻ z, KHi z y * g z ∂μ} := measure_mono_ae hsub_ae
  have hmul := mul_le_mul_right ((mul_le_mul_right (h1.trans (measure_mono fun _ (h : _ < _) ↦
    ENNReal.rpow_le_rpow h.le hp₀0.le)) _).trans ((mul_meas_ge_le_lintegral₀
      ((hKHi_meas.mul hg.comp_fst).lintegral_prod_left'.pow_const p₀) _).trans hschur))
    (ENNReal.ofReal (2 ^ p₀ * tR ^ (q₀ - p₀)))
  rw [← mul_assoc, ofReal_two_rpow_mul_half_rpow htR, ht_eq] at hmul
  refine hmul.trans_eq ?_
  rw [← hI_eq]; simp only [AHi]
  rw [ENNReal.ofReal_rpow_of_pos (by positivity),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hNR _), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]; congr 1
  rw [Real.mul_rpow (div_nonneg hr0.le (sub_pos.2 hr).le) (by positivity),
    ← Real.rpow_mul hlam.le, ← Real.rpow_mul hNR.le]
  have hexp : q₀ / r * ((1 - r) * p₀) = p₀ - q₀ := by
    rw [show 1 - r = r * (q₀⁻¹ - p₀⁻¹) by
      rw [show q₀⁻¹ - p₀⁻¹ = r⁻¹ - 1 by linarith]; field_simp [hr0.ne']]
    field_simp [hr0.ne', hq₀.ne', hp₀0.ne']
  rw [show lam ^ ((1 - r) * p₀) = tR ^ (p₀ - q₀) * ((2 * b₂) ^ (q₀ - p₀) * NR ^ (q₀ - p₀)) by
    dsimp [lam]; rw [← Real.rpow_mul (div_pos htR (by positivity)).le, hexp,
      Real.div_rpow htR.le (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity),
      show -(p₀ - q₀) = q₀ - p₀ by ring, Real.mul_rpow (by positivity) hNR.le]]
  calc 2 ^ p₀ * tR ^ (q₀ - p₀) *
        ((r / (r - 1)) ^ p₀ * (tR ^ (p₀ - q₀) * ((2 * b₂) ^ (q₀ - p₀) * NR ^ (q₀ - p₀)))) *
        NR ^ p₀
      = 2 ^ p₀ * (r / (r - 1)) ^ p₀ * (2 * b₂) ^ (q₀ - p₀) *
          (tR ^ (q₀ - p₀) * tR ^ (p₀ - q₀)) * (NR ^ (q₀ - p₀) * NR ^ p₀) := by ring
    _ = 2 ^ p₀ * (r / (r - 1)) ^ p₀ * (2 * b₂) ^ (q₀ - p₀) * NR ^ (p₀ * (q₀ / p₀)) := by
        rw [← Real.rpow_add htR, show q₀ - p₀ + (p₀ - q₀) = 0 by ring, Real.rpow_zero, mul_one,
          ← Real.rpow_add hNR, show q₀ - p₀ + p₀ = q₀ by ring, mul_div_cancel₀ _ hp₀0.ne']

private lemma scale_lintegral_mul_bound [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p r : ℝ} (hp : 0 < p) (hr : 0 < r) {C M : ℝ≥0∞} (hM_pos : M ≠ 0)
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ K z y) r ν ≤ C) {g : α → ℝ≥0∞} (hg : AEMeasurable g μ)
    {Φ : (β → ℝ≥0∞) → ℝ≥0∞} (hΦ_zero : Φ 0 = 0)
    (hΦ_congr : ∀ {u v : β → ℝ≥0∞}, u =ᵐ[ν] v → Φ u = Φ v)
    (hΦ_smul : ∀ (a : ℝ≥0∞) (u : β → ℝ≥0∞), AEMeasurable u ν → Φ (fun y ↦ a * u y) = a * Φ u)
    (hunit : C ≠ 0 → C ≠ ∞ → (∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ C⁻¹ * K z y) r ν ≤ 1) →
      Φ (fun y ↦ ∫⁻ z, (C⁻¹ * K z y) * g z ∂μ) ≤ M * eLpNorm g (ENNReal.ofReal p) μ) :
    Φ (fun y ↦ ∫⁻ z, K z y * g z ∂μ) ≤ M * C * eLpNorm g (ENNReal.ofReal p) μ := by
  rcases eq_or_ne C 0 with rfl | hC0
  · rw [hΦ_congr (ae_lintegral_mul_eq_zero_of_ae_weakLp_zero hK hr hrow g), hΦ_zero]; exact zero_le
  rcases eq_or_ne C ∞ with rfl | hCtop
  · rcases eq_or_ne (eLpNorm g (ENNReal.ofReal p) μ) 0 with hg0 | hg0
    · have hTg0 : (fun y ↦ ∫⁻ z, K z y * g z ∂μ) =ᵐ[ν] (0 : β → ℝ≥0∞) := Eventually.of_forall
        fun _ ↦ (lintegral_congr_ae (((eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.2 hp).ne').1
          hg0).mono fun _ hz ↦ by simp [hz])).trans lintegral_zero
      rw [hΦ_congr hTg0, hΦ_zero]; exact zero_le
    · rw [ENNReal.mul_top hM_pos, ENNReal.top_mul hg0]; exact le_top
  set K' : α → β → ℝ≥0∞ := fun z y ↦ C⁻¹ * K z y
  have hK' : AEMeasurable (uncurry K') (μ.prod ν) := hK.const_mul C⁻¹
  have hrow' : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ K' z y) r ν ≤ 1 := hrow.mono fun _ hz ↦ by
    rw [weakLpQuasiNorm_const_mul_ennreal C⁻¹ _ hr]
    exact (mul_le_mul_right hz _).trans_eq (ENNReal.inv_mul_cancel hC0 hCtop)
  have hTK_eq : (fun y ↦ ∫⁻ z, K z y * g z ∂μ) =ᵐ[ν] fun y ↦ C * ∫⁻ z, K' z y * g z ∂μ :=
    (ae_aemeasurable_right hK').mono fun y hK'y ↦ by
      dsimp only
      rw [show (fun z ↦ K z y * g z) = fun z ↦ C * (K' z y * g z) by
        ext z; dsimp [K']; rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hC0 hCtop, one_mul]]
      exact lintegral_const_mul'' C (hK'y.mul hg)
  have hTK'_meas : AEMeasurable (fun y ↦ ∫⁻ z, K' z y * g z ∂μ) ν :=
    (hK'.mul hg.comp_fst).lintegral_prod_left'
  rw [hΦ_congr hTK_eq, hΦ_smul C (fun y ↦ ∫⁻ z, K' z y * g z ∂μ) hTK'_meas]
  exact (mul_le_mul_right (hunit hC0 hCtop hrow') _).trans_eq (by ring)

private lemma weakLpQuasiNorm_le_of_rpow_mul_meas_lt {f : β → ℝ≥0∞} {q K : ℝ} (hq : 0 < q)
    (hK : 0 < K) {B : ℝ≥0∞}
    (h : ∀ t : ℝ≥0∞, t ^ q * ν {y | t < f y} ≤ ENNReal.ofReal K * B ^ q) :
    weakLpQuasiNorm f q ν ≤ ENNReal.ofReal (K ^ q⁻¹) * B :=
  weakLpQuasiNorm_le_iff.2 fun t ↦ by
    have h2 := ENNReal.rpow_le_rpow (h (t : ℝ≥0∞)) (inv_nonneg.2 hq.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le),
      ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ENNReal.rpow_rpow_inv hq.ne',
      ENNReal.rpow_rpow_inv hq.ne', ENNReal.ofReal_rpow_of_pos hK] at h2
    simpa only [eNorm_eq_self] using h2

/-- **Weak-type `(1, r)` endpoint bound** for a nonnegative kernel with rows uniformly in
weak $L^{r,\infty}$ (`1 < r`, arbitrary `C : ℝ≥0∞`). -/
theorem weakLpQuasiNorm_lintegral_mul_le_one [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν)) {r : ℝ} (hr : 1 < r)
    {C : ℝ≥0∞} (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ K z y) r ν ≤ C)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    weakLpQuasiNorm (fun y ↦ ∫⁻ z, K z y * g z ∂μ) r ν ≤
      ENNReal.ofReal ((2 ^ r * r / (r - 1)) ^ r⁻¹) * C * eLpNorm g 1 μ := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hk0 : 0 < 2 ^ r * r / (r - 1) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos two_pos r) hr0) (sub_pos.2 hr)
  rw [← ENNReal.ofReal_one]
  refine scale_lintegral_mul_bound hK one_pos hr0
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hk0 _)).ne' hrow hg (weakLpQuasiNorm_zero hr0 ν)
    (fun h ↦ weakLpQuasiNorm_congr_ae h r) (fun a u _ ↦ weakLpQuasiNorm_const_mul_ennreal a u hr0 ν)
    fun _ _ hrow' ↦ ?_
  rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  exact weakLpQuasiNorm_le_of_rpow_mul_meas_lt hr0 hk0
    (rpow_mul_meas_lt_lintegral_mul_le_one_unit (hK.const_mul C⁻¹) hr hrow' hg)

/-- **Weak-type `(p₀, q₀)` endpoint bound** for a nonnegative kernel with rows and columns
uniformly in weak $L^{r,\infty}$ (`1 < p₀`, `1 < r`, `0 < q₀`, `1 / p₀ + 1 / r = 1 / q₀ + 1`). -/
theorem weakLpQuasiNorm_lintegral_mul_le [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p₀ q₀ r : ℝ} (hp₀ : 1 < p₀) (hr : 1 < r) (hq₀ : 0 < q₀) (hpqr : 1 / p₀ + 1 / r = 1 / q₀ + 1)
    {C : ℝ≥0∞} (hcol : ∀ᵐ y ∂ν, weakLpQuasiNorm (fun z ↦ K z y) r μ ≤ C)
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ K z y) r ν ≤ C)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    let p₀' : ℝ := p₀ / (p₀ - 1); let b₂ : ℝ := (p₀' / (p₀' - r)) ^ p₀'⁻¹
    weakLpQuasiNorm (fun y ↦ ∫⁻ z, K z y * g z ∂μ) q₀ ν ≤
      ENNReal.ofReal ((2 ^ p₀ * (r / (r - 1)) ^ p₀ * (2 * b₂) ^ (q₀ - p₀)) ^ q₀⁻¹) *
        C * eLpNorm g (ENNReal.ofReal p₀) μ := by
  intro p₀' b₂
  have hp₀0 : 0 < p₀ := zero_lt_one.trans hp₀; have hr0 : 0 < r := zero_lt_one.trans hr
  have hp₀_conj : p₀.HolderConjugate p₀' := .conjExponent hp₀
  have hr_lt_p₀' : r < p₀' := (inv_lt_inv₀ hp₀_conj.symm.pos hr0).1 (by
    have := hp₀_conj.inv_add_inv_eq_one; simp only [one_div] at hpqr; linarith [inv_pos.2 hq₀])
  have hK₁_pos : 0 < 2 ^ p₀ * (r / (r - 1)) ^ p₀ * (2 * b₂) ^ (q₀ - p₀) := by
    have : 0 < b₂ := Real.rpow_pos_of_pos (div_pos hp₀_conj.symm.pos (sub_pos.2 hr_lt_p₀')) _
    have : 0 < r / (r - 1) := div_pos hr0 (sub_pos.2 hr); positivity
  refine scale_lintegral_mul_bound hK hp₀0 hr0
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hK₁_pos _)).ne' hrow hg (weakLpQuasiNorm_zero hq₀ ν)
    (fun h ↦ weakLpQuasiNorm_congr_ae h q₀)
    (fun a u _ ↦ weakLpQuasiNorm_const_mul_ennreal a u hq₀ ν) fun hC0 hCtop hrow' ↦ ?_
  have hcol' : ∀ᵐ y ∂ν, weakLpQuasiNorm (fun z ↦ C⁻¹ * K z y) r μ ≤ 1 := hcol.mono fun _ hy ↦ by
    rw [weakLpQuasiNorm_const_mul_ennreal C⁻¹ _ hr0]
    exact (mul_le_mul_right hy _).trans_eq (ENNReal.inv_mul_cancel hC0 hCtop)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp₀0).ne' ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp₀0.le]
  simp only [eNorm_eq_self]
  refine weakLpQuasiNorm_le_of_rpow_mul_meas_lt hq₀ hK₁_pos fun t ↦ ?_
  rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
  exact rpow_mul_meas_lt_lintegral_mul_le_unit (hK.const_mul C⁻¹) hp₀ hr hq₀ hpqr hcol' hrow' hg t

/-- Explicit universal constant for the Weak-Young integral operator inequality, obtained by
off-diagonal Marcinkiewicz interpolation between `(1, r)` and `(p₁, q₁)` at `p₁ = (p + r') / 2`. -/
def weakYoungConst (p q r : ℝ) : ℝ :=
  let r' : ℝ := r / (r - 1); let p₁ : ℝ := (p + r') / 2
  let p₁' : ℝ := p₁ / (p₁ - 1); let q₁ : ℝ := (p₁⁻¹ + r⁻¹ - 1)⁻¹
  let k₀ : ℝ := 2 ^ r * r / (r - 1); let b₂ : ℝ := (p₁' / (p₁' - r)) ^ p₁'⁻¹
  let k₁ : ℝ := 2 ^ p₁ * (r / (r - 1)) ^ p₁ * (2 * b₂) ^ (q₁ - p₁)
  (q / |q - r| * (k₀ * 2 ^ r) + q / |q - q₁| * (k₁ * 2 ^ q₁)) ^ q⁻¹

/-- Definitional unfolding of `MeasureTheory.weakYoungConst`. -/
theorem weakYoungConst_def (p q r : ℝ) :
    weakYoungConst p q r =
      let r' : ℝ := r / (r - 1); let p₁ : ℝ := (p + r') / 2
      let p₁' : ℝ := p₁ / (p₁ - 1); let q₁ : ℝ := (p₁⁻¹ + r⁻¹ - 1)⁻¹
      let k₀ : ℝ := 2 ^ r * r / (r - 1); let b₂ : ℝ := (p₁' / (p₁' - r)) ^ p₁'⁻¹
      let k₁ : ℝ := 2 ^ p₁ * (r / (r - 1)) ^ p₁ * (2 * b₂) ^ (q₁ - p₁)
      (q / |q - r| * (k₀ * 2 ^ r) + q / |q - q₁| * (k₁ * 2 ^ q₁)) ^ q⁻¹ := (rfl)

private lemma weakYoung_exponents {p q r : ℝ} (hp : 1 < p) (hr : 1 < r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 / q + 1) :
    let r' : ℝ := r / (r - 1); let p₁ : ℝ := (p + r') / 2
    let p₁' : ℝ := p₁ / (p₁ - 1); let q₁ : ℝ := (p₁⁻¹ + r⁻¹ - 1)⁻¹
    p < p₁ ∧ 1 < p₁ ∧ r < p₁' ∧ 0 < q₁ ∧ p₁ ≤ q₁ ∧ r ≠ q₁ ∧ q ≠ r ∧ q ≠ q₁ := by
  intro r' p₁ p₁' q₁
  have hp0 : 0 < p := zero_lt_one.trans hp; have hr0 : 0 < r := zero_lt_one.trans hr
  have hr_conj : r.HolderConjugate r' := .conjExponent hr
  have hr'_inv : r'⁻¹ = 1 - r⁻¹ := by linarith [hr_conj.inv_add_inv_eq_one]
  have hq_inv : q⁻¹ = p⁻¹ + r⁻¹ - 1 := by simp only [one_div] at hpqr; linarith
  have hp_lt_r' : p < r' := (inv_lt_inv₀ hr_conj.symm.pos hp0).1 (by linarith [inv_pos.2 hq])
  have hp₁_gt_p : p < p₁ := by dsimp [p₁]; linarith
  have hp₁_lt_r' : p₁ < r' := by dsimp [p₁]; linarith
  have hp₁_gt_1 : 1 < p₁ := hp.trans hp₁_gt_p; have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁_gt_1
  have hp₁_conj : p₁.HolderConjugate p₁' := .conjExponent hp₁_gt_1
  have hq₁_inv_pos : 0 < p₁⁻¹ + r⁻¹ - 1 := by
    linarith [(inv_lt_inv₀ hr_conj.symm.pos hp₁0).2 hp₁_lt_r']
  have hq₁_pos : 0 < q₁ := inv_pos.2 hq₁_inv_pos
  have hq₁_inv : q₁⁻¹ = p₁⁻¹ + r⁻¹ - 1 := inv_inv _
  refine ⟨hp₁_gt_p, hp₁_gt_1, (inv_lt_inv₀ hp₁_conj.symm.pos hr0).1 (by
    linarith [hp₁_conj.inv_add_inv_eq_one]), hq₁_pos,
    (inv_le_inv₀ hq₁_pos hp₁0).1 (by linarith [inv_lt_one_of_one_lt₀ hr]),
    fun h ↦ hp₁_gt_1.ne' (inv_injective (by rw [inv_one]; linarith [congrArg Inv.inv h])),
    fun h ↦ hp.ne' (inv_injective (by rw [inv_one]; linarith [h ▸ hq_inv])),
    fun h ↦ hp₁_gt_p.ne (inv_injective (by linarith [congrArg Inv.inv h]))⟩

/-- Positivity of `MeasureTheory.weakYoungConst` for valid Weak-Young exponents. -/
theorem weakYoungConst_pos {p q r : ℝ} (hp : 1 < p) (hr : 1 < r) (hq : 0 < q)
    (hpqr : 1 / p + 1 / r = 1 / q + 1) : 0 < weakYoungConst p q r := by
  obtain ⟨-, hp₁_gt_1, hr_lt_p₁', -, -, -, hq_ne_r, hq_ne_q₁⟩ := weakYoung_exponents hp hr hq hpqr
  rw [weakYoungConst_def]
  set r' : ℝ := r / (r - 1); set p₁ : ℝ := (p + r') / 2
  set p₁' : ℝ := p₁ / (p₁ - 1); set q₁ : ℝ := (p₁⁻¹ + r⁻¹ - 1)⁻¹
  have h1 : 0 < r / (r - 1) := div_pos (zero_lt_one.trans hr) (sub_pos.2 hr)
  have h2 : 0 < (p₁' / (p₁' - r)) ^ p₁'⁻¹ := Real.rpow_pos_of_pos
    (div_pos (div_pos (zero_lt_one.trans hp₁_gt_1) (sub_pos.2 hp₁_gt_1)) (sub_pos.2 hr_lt_p₁')) _
  have h3 : 0 < |q - r| := abs_pos.2 (sub_ne_zero.2 hq_ne_r)
  have h4 : 0 < |q - q₁| := abs_pos.2 (sub_ne_zero.2 hq_ne_q₁)
  positivity

private lemma eLpNorm_lintegral_mul_le_weakYoung_unit [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p q r : ℝ} (hp : 1 < p) (hr : 1 < r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 / q + 1)
    (hcol : ∀ᵐ y ∂ν, weakLpQuasiNorm (fun z ↦ K z y) r μ ≤ 1)
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ K z y) r ν ≤ 1)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    eLpNorm (fun y ↦ ∫⁻ z, K z y * g z ∂μ) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (weakYoungConst p q r) * eLpNorm g (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨hp₁_gt_p, hp₁_gt_1, hr_lt_p₁', hq₁_pos, hp₁_le_q₁, hr_ne_q₁, -, -⟩ :=
    weakYoung_exponents hp hr hq hpqr
  set r' : ℝ := r / (r - 1); set p₁ : ℝ := (p + r') / 2
  set p₁' : ℝ := p₁ / (p₁ - 1); set q₁ : ℝ := (p₁⁻¹ + r⁻¹ - 1)⁻¹
  have hp₁0 : 0 < p₁ := zero_lt_one.trans hp₁_gt_1
  have hq₁_eq : 1 / p₁ + 1 / r = 1 / q₁ + 1 := by simp only [one_div, q₁, inv_inv]; ring
  set θ : ℝ := (1 - p⁻¹) / (1 - p₁⁻¹)
  have h1mp₁ : 0 < 1 - p₁⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hp₁_gt_1)
  have hθ₀ : 0 < θ := div_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hp)) h1mp₁
  have hθ₁ : θ < 1 := (div_lt_one h1mp₁).2 (sub_lt_sub_left ((inv_lt_inv₀ hp₁0 hp0).2 hp₁_gt_p) 1)
  have hp_interp : p⁻¹ = (1 - θ) / 1 + θ / p₁ := by
    dsimp [θ]; field_simp [h1mp₁.ne', hp₁0.ne']; ring
  have hq_interp : q⁻¹ = (1 - θ) / r + θ / q₁ := by
    simp only [one_div] at hpqr
    rw [show q⁻¹ = p⁻¹ + r⁻¹ - 1 by linarith, div_eq_mul_inv (1 - θ), div_eq_mul_inv θ,
      show q₁⁻¹ = p₁⁻¹ + r⁻¹ - 1 from inv_inv _]; dsimp [θ]; field_simp [h1mp₁.ne']; ring
  set T : (α → ℝ≥0∞) → β → ℝ≥0∞ := fun u y ↦ ∫⁻ z, K z y * u z ∂μ
  have hTg : AEMeasurable (T g) ν := (hK.mul hg.comp_fst).lintegral_prod_left'
  set k₀ : ℝ := 2 ^ r * r / (r - 1); set b₂ : ℝ := (p₁' / (p₁' - r)) ^ p₁'⁻¹
  set k₁ : ℝ := 2 ^ p₁ * (r / (r - 1)) ^ p₁ * (2 * b₂) ^ (q₁ - p₁)
  have hpow := ENNReal.rpow_le_rpow (TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le_rpow
    (T := T) (p₀ := 1) (p₁ := p₁) (q₀ := r) (q₁ := q₁) (p := p) (q := q)
    (d := 1 / 2) (e := 1 / 2) hg hTg hp₁_gt_1.ne one_pos hp₁0 hr.le hp₁_le_q₁ hr_ne_q₁ hθ₀ hθ₁
    hp_interp hq_interp (by positivity) (by positivity) (by norm_num)
    (fun _ _ hu₁ _ ↦ (ae_aemeasurable_right hK).mono fun _ hKy ↦ by
      simp only [T, Pi.add_apply, mul_add]; exact (lintegral_add_left' (hKy.mul hu₁) _).le)
    (fun u hu t ↦ by
      simpa only [T, eNorm_eq_self, ENNReal.rpow_one, div_one] using
        (rpow_mul_meas_lt_lintegral_mul_le_one_unit hK hr hrow hu t :
          t ^ r * ν {y | t < T u y} ≤ ENNReal.ofReal k₀ * (∫⁻ z, u z ∂μ) ^ r))
    (fun u hu t ↦ by
      simpa only [T, eNorm_eq_self] using
        (rpow_mul_meas_lt_lintegral_mul_le_unit hK hp₁_gt_1 hr hq₁_pos hq₁_eq hcol hrow hu t :
          t ^ q₁ * ν {y | t < T u y} ≤ ENNReal.ofReal k₁ * (∫⁻ z, u z ^ p₁ ∂μ) ^ (q₁ / p₁))))
    (inv_nonneg.2 hq.le)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    hTg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp0.le, one_div,
    one_div]
  simp only [eNorm_eq_self] at hpow ⊢; refine hpow.trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hq.le), ← ENNReal.rpow_mul,
    show q / p * q⁻¹ = p⁻¹ by field_simp [hq.ne'], weakYoungConst_def]; congr 1
  have hinv2 : ∀ a : ℝ, (1 / 2 : ℝ) ^ (-a) = 2 ^ a := fun a ↦ by
    rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_neg]
  have hrr : 0 < r / (r - 1) := div_pos hr0 (sub_pos.2 hr)
  have hb₂ : 0 < b₂ := Real.rpow_pos_of_pos
    (div_pos (div_pos hp₁0 (sub_pos.2 hp₁_gt_1)) (sub_pos.2 hr_lt_p₁')) _
  have hk₀_nn : 0 ≤ k₀ := by dsimp [k₀]; positivity
  have hk₁_nn : 0 ≤ k₁ := by dsimp [k₁]; positivity
  rw [hinv2 r, hinv2 q₁, ← ENNReal.ofReal_mul hk₀_nn, ← ENNReal.ofReal_mul hk₁_nn,
    ← ENNReal.ofReal_mul (div_nonneg hq.le (abs_nonneg _)),
    ← ENNReal.ofReal_mul (div_nonneg hq.le (abs_nonneg _)),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hq.le)]

/-- **Scale-invariant nonnegative Weak-Young integral operator bound.** -/
theorem eLpNorm_lintegral_mul_le_weakYoung [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {p q r : ℝ} (hp : 1 < p) (hr : 1 < r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 / q + 1)
    {C : ℝ≥0∞} (hcol : ∀ᵐ y ∂ν, weakLpQuasiNorm (fun z ↦ K z y) r μ ≤ C)
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ K z y) r ν ≤ C)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    eLpNorm (fun y ↦ ∫⁻ z, K z y * g z ∂μ) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (weakYoungConst p q r) * C * eLpNorm g (ENNReal.ofReal p) μ :=
  scale_lintegral_mul_bound hK (zero_lt_one.trans hp) (zero_lt_one.trans hr)
    (ENNReal.ofReal_pos.2 (weakYoungConst_pos hp hr hq hpqr)).ne' hrow hg
    eLpNorm_zero (fun h ↦ eLpNorm_congr_ae h)
    (fun _ _ hu ↦ eLpNorm_const_mul_ennreal hu.aestronglyMeasurable) fun hC0 hCtop hrow' ↦
    eLpNorm_lintegral_mul_le_weakYoung_unit (hK.const_mul C⁻¹) hp hr hq hpqr
      (hcol.mono fun _ hy ↦ by
        rw [weakLpQuasiNorm_const_mul_ennreal C⁻¹ _ (zero_lt_one.trans hr)]
        exact (mul_le_mul_right hy _).trans_eq (ENNReal.inv_mul_cancel hC0 hCtop)) hrow' hg

/-- **Almost-everywhere integrability under Weak-Young kernel hypotheses.** -/
theorem ae_integrable_mul_of_weakLpQuasiNorm_le {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν))
    {p q r : ℝ} (hp : 1 < p) (hr : 1 < r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 / q + 1)
    {C : ℝ≥0∞} (hC_top : C ≠ ∞) (hcol : ∀ᵐ y ∂ν, weakLpQuasiNorm (fun z ↦ k z y) r μ ≤ C)
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ k z y) r ν ≤ C)
    {f : α → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∀ᵐ y ∂ν, Integrable (fun z ↦ k z y * f z) μ :=
  ae_integrable_mul_of_eLpNorm_lintegral_lt_top hk (ENNReal.ofReal_pos.2 hq).ne' hf <|
    (eLpNorm_lintegral_mul_le_weakYoung hk.eNorm hp hr hq hpqr
      (hcol.mono fun _ h ↦ by rwa [weakLpQuasiNorm_enorm])
      (hrow.mono fun _ h ↦ by rwa [weakLpQuasiNorm_enorm])
      hf.aestronglyMeasurable.eNorm).trans_lt (by
        rw [eLpNorm_eNorm f hf.aestronglyMeasurable]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_top.lt_top)
          hf.eLpNorm_lt_top)

/-- **Bochner Weak-Young integral operator bound** with explicit constant `weakYoungConst p q r`. -/
theorem eLpNorm_integral_mul_le_weakYoung {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν))
    {p q r : ℝ} (hp : 1 < p) (hr : 1 < r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 / q + 1)
    {C : ℝ≥0∞} (hcol : ∀ᵐ y ∂ν, weakLpQuasiNorm (fun z ↦ k z y) r μ ≤ C)
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ k z y) r ν ≤ C)
    {f : α → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) (ENNReal.ofReal q) ν ≤
      ENNReal.ofReal (weakYoungConst p q r) * C * eLpNorm f (ENNReal.ofReal p) μ :=
  (eLpNorm_integral_mul_le_lintegral hk hf).trans <|
    (eLpNorm_lintegral_mul_le_weakYoung hk.eNorm hp hr hq hpqr
      (hcol.mono fun _ h ↦ by rwa [weakLpQuasiNorm_enorm])
      (hrow.mono fun _ h ↦ by rwa [weakLpQuasiNorm_enorm])
      hf.aestronglyMeasurable.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf.aestronglyMeasurable])

/-- Membership in $L^q(\nu)$ under Weak-Young kernel hypotheses. -/
theorem memLp_integral_mul_of_weakLpQuasiNorm_le {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν))
    {p q r : ℝ} (hp : 1 < p) (hr : 1 < r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 / q + 1)
    {C : ℝ≥0∞} (hC_top : C ≠ ∞) (hcol : ∀ᵐ y ∂ν, weakLpQuasiNorm (fun z ↦ k z y) r μ ≤ C)
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ k z y) r ν ≤ C)
    {f : α → 𝕜} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fun y ↦ ∫ z, k z y * f z ∂μ) (ENNReal.ofReal q) ν :=
  memLp_iff.2 ((eLpNorm_integral_mul_le_weakYoung hk hp hr hq hpqr hcol hrow hf).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC_top.lt_top) hf.eLpNorm_lt_top))

/-- **Generalized Weak-Young integral operator bound.** -/
theorem exists_weakYoung_integral_bound {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν))
    {p q r : ℝ} (hp : 1 < p) (hr : 1 < r) (hq : 0 < q) (hpqr : 1 / p + 1 / r = 1 / q + 1)
    {C : ℝ≥0} (hcol : ∀ᵐ y ∂ν, weakLpQuasiNorm (fun z ↦ k z y) r μ ≤ (C : ℝ≥0∞))
    (hrow : ∀ᵐ z ∂μ, weakLpQuasiNorm (fun y ↦ k z y) r ν ≤ (C : ℝ≥0∞)) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : α → 𝕜, MemLp f (ENNReal.ofReal p) μ →
      (∀ᵐ y ∂ν, Integrable (fun z ↦ k z y * f z) μ) ∧
        eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) (ENNReal.ofReal q) ν ≤
          ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) μ :=
  ⟨weakYoungConst p q r * max (C : ℝ) 1,
    mul_pos (weakYoungConst_pos hp hr hq hpqr) (zero_lt_one.trans_le (le_max_right _ _)),
    fun f hf ↦ ⟨ae_integrable_mul_of_weakLpQuasiNorm_le hk hp hr hq hpqr ENNReal.coe_ne_top
      hcol hrow hf, (eLpNorm_integral_mul_le_weakYoung hk hp hr hq hpqr hcol hrow hf).trans
      (mul_le_mul_left (by
        rw [ENNReal.ofReal_mul (weakYoungConst_pos hp hr hq hpqr).le]
        exact mul_le_mul_right (ENNReal.ofReal_coe_nnreal ▸
          ENNReal.ofReal_le_ofReal (le_max_left _ _)) _) _)⟩⟩

end WeakYoung

/-! ### Part 3: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On `(Ioi 0, volume)`, `weakLpPowerProfile (ENNReal.ofReal p)` has `weakLpQuasiNorm` equal to
`1` while lying outside strong $L^p$. -/
theorem weakLpQuasiNorm_weakLpPowerProfile {p : ℝ} (hp : 0 < p) :
    weakLpQuasiNorm (weakLpPowerProfile (ENNReal.ofReal p)) p (volume.restrict (Ioi (0 : ℝ))) =
      1 := by
  rw [weakLpQuasiNorm_eq_eLorentzNorm _ hp,
    eLorentzNorm_weakLpPowerProfile_top (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top]

/-- The one-dimensional Riesz kernel `y ↦ |x - y| ^ (-r⁻¹)` on `(ℝ, volume)` has finite
weak-$L^{r,\infty}$ quasi-norm equal to `ENNReal.ofReal (2 ^ r⁻¹)` for every `x : ℝ` and `0 < r`. -/
theorem weakLpQuasiNorm_rieszKernel1D {r : ℝ} (hr : 0 < r) (x : ℝ) :
    weakLpQuasiNorm (fun y : ℝ ↦ |x - y| ^ (-r⁻¹)) r volume = ENNReal.ofReal (2 ^ r⁻¹) := by
  have hmeas_eq : ∀ t : ℝ, 0 < t →
      volume {y : ℝ | ENNReal.ofReal t < ‖|x - y| ^ (-r⁻¹)‖ₑ} = ENNReal.ofReal (2 * t ^ (-r)) := by
    intro t ht
    have hset : {y : ℝ | ENNReal.ofReal t < ‖|x - y| ^ (-r⁻¹)‖ₑ} =
        Ioo (x - t ^ (-r)) (x + t ^ (-r)) \ {x} := by
      ext y; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_Ioo, mem_singleton_iff, ← ofReal_norm,
        Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
      by_cases hyx : y = x
      · subst hyx; simp [Real.zero_rpow (neg_ne_zero.2 (inv_ne_zero hr.ne')), ht.not_gt]
      · have habs : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hyx))
        rw [← Real.rpow_lt_rpow_iff ht.le (Real.rpow_nonneg habs.le _) hr,
          ← Real.rpow_mul habs.le, neg_mul, inv_mul_cancel₀ hr.ne', Real.rpow_neg_one,
          lt_inv_comm₀ (Real.rpow_pos_of_pos ht r) habs, ← Real.rpow_neg ht.le, abs_lt]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, by linarith⟩, hyx⟩,
          fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨by linarith, by linarith⟩⟩
    rw [hset, measure_sdiff_null (measure_singleton x), Real.volume_Ioo]; congr 1; ring
  refine le_antisymm (weakLpQuasiNorm_le_iff.2 fun t ↦ ?_) ?_
  · rcases eq_or_ne t 0 with rfl | ht0; · simp
    have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht0)
    rw [← ENNReal.ofReal_coe_nnreal, hmeas_eq (t : ℝ) htpos,
      ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul htpos.le]
    apply le_of_eq; congr 1
    rw [Real.mul_rpow two_pos.le (Real.rpow_nonneg htpos.le _), ← Real.rpow_mul htpos.le,
      neg_mul, mul_inv_cancel₀ hr.ne', Real.rpow_neg_one, ← mul_assoc, mul_comm (t : ℝ),
      mul_assoc, mul_inv_cancel₀ htpos.ne', mul_one]
  · rw [weakLpQuasiNorm_def]; refine le_iSup_of_le (1 : ℝ≥0) ?_
    have h1 := hmeas_eq 1 one_pos; simp only [ENNReal.ofReal_one, Real.one_rpow, mul_one] at h1
    rw [ENNReal.coe_one, one_mul, h1, ENNReal.ofReal_rpow_of_pos two_pos]

/-- The one-dimensional Riesz kernel `y ↦ |x - y| ^ (-r⁻¹)` on `(ℝ, volume)` has infinite strong
$L^r$ norm for every `x : ℝ` and `0 < r`, witnessing that Weak-Young strictly extends strong
Young bounds. -/
theorem eLpNorm_rieszKernel1D_eq_top {r : ℝ} (hr : 0 < r) (x : ℝ) :
    eLpNorm (fun y : ℝ ↦ |x - y| ^ (-r⁻¹)) (ENNReal.ofReal r) volume = ∞ := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ |x - y| ^ (-r⁻¹)) volume :=
    ((continuous_const.sub continuous_id).abs.measurable.pow_const (-r⁻¹)).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top
    hmeas, ENNReal.toReal_ofReal hr.le]
  have hdiv : ∫⁻ y : ℝ, ‖|x - y| ^ (-r⁻¹)‖ₑ ^ r = ∞ := by
    refine top_unique ((?_ : ∫⁻ y in Ioo x (x + 1), ‖|x - y| ^ (-r⁻¹)‖ₑ ^ r = ∞) ▸
      setLIntegral_le_lintegral _ _)
    rw [setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
      have hpos : 0 < y - x := sub_pos.2 hy.1
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_sub_comm,
        abs_of_pos hpos, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hpos _),
        ← Real.rpow_mul hpos.le, neg_mul, inv_mul_cancel₀ hr.ne', Real.rpow_neg_one,
        ENNReal.ofReal_inv_of_pos hpos]]
    have h := lintegral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ (Ioo (0 : ℝ) 1).indicator (fun t ↦ (ENNReal.ofReal t)⁻¹) u) (-x)
    rw [lintegral_indicator measurableSet_Ioo,
      show (fun u ↦ (Ioo (0 : ℝ) 1).indicator (fun t ↦ (ENNReal.ofReal t)⁻¹) (u + -x)) =
        (Ioo x (x + 1)).indicator (fun y ↦ (ENNReal.ofReal (y - x))⁻¹) by
          ext y; by_cases hy : y ∈ Ioo x (x + 1)
          · rw [indicator_of_mem (by simp only [mem_Ioo] at hy ⊢; constructor <;> linarith),
              indicator_of_mem hy, ← sub_eq_add_neg]
          · rw [indicator_of_notMem fun h ↦ hy (by simp only [mem_Ioo] at h ⊢; constructor <;>
              linarith), indicator_of_notMem hy],
      lintegral_indicator measurableSet_Ioo] at h
    rw [h]; exact lintegral_Ioo_ofReal_inv_eq_top one_pos
  rw [hdiv, ENNReal.top_rpow_of_pos (one_div_pos.2 hr)]

end Witnesses

end MeasureTheory
