module

public import PaperLib.Probability.BrownianMotion.Bridge
public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration

/-!
# Reflected Brownian Heat Kernel, Continuous Modification, and Endpoint-Mixture Bridge

Develops the one-dimensional reflected Brownian heat kernel on `(0, ∞)`, the pathwise continuous
rational-dyadic modification `reflectedContMod` (together with
`IsBrownianReal.exists_measurable_modification`), the endpoint-sign mixture construction of
reflected Brownian bridges, and spatial unconditioning against the reflected heat kernel.

## Main declarations

* `ProbabilityTheory.reflectedHeatKernel`, `ProbabilityTheory.reflectedHeatKernel_def`,
  `ProbabilityTheory.reflectedHeatKernel_eq_div_sqrt_of_pos`,
  `ProbabilityTheory.reflectedHeatKernel_of_nonpos`,
  `ProbabilityTheory.reflectedHeatKernel_pos`,
  `ProbabilityTheory.reflectedHeatKernel_symm`,
  `ProbabilityTheory.reflectedHeatKernel_diag`,
  `ProbabilityTheory.integral_Ioi_reflectedHeatKernel_eq_one`,
  `ProbabilityTheory.inv_sqrt_le_reflectedHeatKernel_diag`,
  `ProbabilityTheory.reflectedHeatKernel_le`,
  `ProbabilityTheory.reflectedHeatKernel_half_div_diag_le`.
* `ProbabilityTheory.reflectedContMod`, `ProbabilityTheory.reflectedContMod_zero`,
  `ProbabilityTheory.continuous_reflectedContMod`,
  `ProbabilityTheory.measurable_reflectedContMod`,
  `ProbabilityTheory.measurable_uncurry_reflectedContMod`,
  `ProbabilityTheory.ae_forall_reflectedContMod_eq`,
  `ProbabilityTheory.IsBrownianReal.reflectedContMod`,
  `ProbabilityTheory.IsBrownianReal.exists_measurable_modification`.
* `ProbabilityTheory.reflectedBridgeMeasure`,
  `ProbabilityTheory.unreflectedMixedBridge`,
  `ProbabilityTheory.reflectedBrownianBridgeEndpoints`,
  `ProbabilityTheory.reflectedBrownianBridge`,
  `ProbabilityTheory.reflectedBrownianBridge_nonneg`,
  `ProbabilityTheory.continuous_reflectedBrownianBridge`,
  `ProbabilityTheory.measurable_uncurry_reflectedBrownianBridge`,
  `ProbabilityTheory.measurable_path_reflectedBrownianBridge`.
* `ProbabilityTheory.lintegral_Ioi_reflectedHeatKernel_mul_reflectedBrownianBridgeEndpoints`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Reflected Brownian Heat Kernel -/

section ReflectedHeatKernel

/-- **Reflected Brownian heat kernel** `p_R(t; x, y) = p(t, x - y) + p(t, x + y)` on `(0, ∞)` with
Neumann reflection at `0`, defined via `brownianHeatKernel`. -/
def reflectedHeatKernel (t x y : ℝ) : ℝ :=
  brownianHeatKernel t (x - y) + brownianHeatKernel t (x + y)

/-- Definitional expansion of `reflectedHeatKernel`. -/
theorem reflectedHeatKernel_def (t x y : ℝ) :
    reflectedHeatKernel t x y = brownianHeatKernel t (x - y) + brownianHeatKernel t (x + y) := by
  rfl

/-- Closed-form Gaussian expression for `reflectedHeatKernel t x y` when `0 < t`. -/
theorem reflectedHeatKernel_eq_div_sqrt_of_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    reflectedHeatKernel t x y =
      (Real.exp (-(x - y) ^ 2 / (2 * t)) + Real.exp (-(x + y) ^ 2 / (2 * t))) /
        Real.sqrt (2 * Real.pi * t) := by
  rw [reflectedHeatKernel_def, brownianHeatKernel_eq_of_pos ht, brownianHeatKernel_eq_of_pos ht]
  ring

/-- For `t ≤ 0`, `reflectedHeatKernel t x y` vanishes identically. -/
theorem reflectedHeatKernel_of_nonpos {t : ℝ} (ht : t ≤ 0) (x y : ℝ) :
    reflectedHeatKernel t x y = 0 := by
  rw [reflectedHeatKernel_def, brownianHeatKernel_of_nonpos ht, brownianHeatKernel_of_nonpos ht,
    add_zero]

@[simp, grind =]
theorem reflectedHeatKernel_zero_left (x y : ℝ) : reflectedHeatKernel 0 x y = 0 :=
  reflectedHeatKernel_of_nonpos le_rfl x y

/-- Nonnegativity of `reflectedHeatKernel` for all `t, x, y : ℝ`. -/
theorem reflectedHeatKernel_nonneg (t x y : ℝ) : 0 ≤ reflectedHeatKernel t x y :=
  add_nonneg (brownianHeatKernel_nonneg t _) (brownianHeatKernel_nonneg t _)

/-- Strict positivity of `reflectedHeatKernel t x y` for `0 < t`. -/
theorem reflectedHeatKernel_pos {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    0 < reflectedHeatKernel t x y :=
  add_pos (brownianHeatKernel_pos ht _) (brownianHeatKernel_pos ht _)

/-- Symmetry `reflectedHeatKernel t x y = reflectedHeatKernel t y x`. -/
theorem reflectedHeatKernel_symm (t x y : ℝ) :
    reflectedHeatKernel t x y = reflectedHeatKernel t y x := by
  rw [reflectedHeatKernel_def, reflectedHeatKernel_def, show x - y = -(y - x) by ring,
    brownianHeatKernel_neg, add_comm x y]

@[simp, grind =]
theorem reflectedHeatKernel_neg_right (t x y : ℝ) :
    reflectedHeatKernel t x (-y) = reflectedHeatKernel t x y := by
  rw [reflectedHeatKernel_def, reflectedHeatKernel_def, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

@[simp, grind =]
theorem reflectedHeatKernel_neg_left (t x y : ℝ) :
    reflectedHeatKernel t (-x) y = reflectedHeatKernel t x y := by
  rw [reflectedHeatKernel_symm, reflectedHeatKernel_neg_right, reflectedHeatKernel_symm]

/-- Joint Borel measurability of `reflectedHeatKernel`. -/
@[fun_prop]
theorem measurable_uncurry_reflectedHeatKernel :
    Measurable (fun q : ℝ × ℝ × ℝ ↦ reflectedHeatKernel q.1 q.2.1 q.2.2) := by
  simp_rw [reflectedHeatKernel_def]
  exact (measurable_uncurry_brownianHeatKernel.comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).sub
      (measurable_snd.comp measurable_snd)))).add
    (measurable_uncurry_brownianHeatKernel.comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).add
        (measurable_snd.comp measurable_snd))))

/-- Diagonal closed form `p_R(t; x, x) = (1 + exp(-2 x^2 / t)) / √(2 π t)` for `0 < t`. -/
theorem reflectedHeatKernel_diag {t : ℝ} (ht : 0 < t) (x : ℝ) :
    reflectedHeatKernel t x x =
      (1 + Real.exp (-2 * x ^ 2 / t)) / Real.sqrt (2 * Real.pi * t) := by
  rw [reflectedHeatKernel_eq_div_sqrt_of_pos ht]
  congr 1
  have h1 : -(x - x) ^ 2 / (2 * t) = 0 := by ring
  have h2 : -(x + x) ^ 2 / (2 * t) = -2 * x ^ 2 / t := by
    field_simp [ht.ne']
    ring
  rw [h1, Real.exp_zero, h2]

/-- Integrability of `y ↦ reflectedHeatKernel t x y` on `ℝ` for `0 < t`. -/
theorem integrable_reflectedHeatKernel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (reflectedHeatKernel t x) := by
  have h1 : Integrable (fun y : ℝ ↦ brownianHeatKernel t (x - y)) :=
    (integrable_brownianHeatKernel ht).comp_sub_left x
  have h2 : Integrable (fun y : ℝ ↦ brownianHeatKernel t (x + y)) :=
    (integrable_brownianHeatKernel ht).comp_add_left x
  exact (h1.add h2).congr (Eventually.of_forall fun y ↦ (reflectedHeatKernel_def t x y).symm)

/-- Unit mass of the reflected Brownian transition density on `(0, ∞)` for `0 < t`. -/
theorem integral_Ioi_reflectedHeatKernel_eq_one {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), reflectedHeatKernel t x y = 1 := by
  have h1 : Integrable (fun y : ℝ ↦ brownianHeatKernel t (x - y)) :=
    (integrable_brownianHeatKernel ht).comp_sub_left x
  have h2 : Integrable (fun y : ℝ ↦ brownianHeatKernel t (x + y)) :=
    (integrable_brownianHeatKernel ht).comp_add_left x
  have hsplit : ∫ y in Ioi (0 : ℝ), reflectedHeatKernel t x y =
      (∫ y in Ioi (0 : ℝ), brownianHeatKernel t (x - y)) +
        ∫ y in Ioi (0 : ℝ), brownianHeatKernel t (x + y) := by
    simp_rw [reflectedHeatKernel_def]
    exact integral_add h1.integrableOn h2.integrableOn
  have hneg : ∫ y in Ioi (0 : ℝ), brownianHeatKernel t (x + y) =
       ∫ y in Iio (0 : ℝ), brownianHeatKernel t (x - y) := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Ioi (0 : ℝ)))
        (volume.restrict (Iio (0 : ℝ))) := by
      refine ⟨measurable_neg, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have hpre : Neg.neg ⁻¹' s ∩ Ioi (0 : ℝ) = Neg.neg ⁻¹' (s ∩ Iio (0 : ℝ)) := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
        exact and_congr_right' neg_lt_zero.symm
      rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Iio),
        Measure.map_neg_eq_self]
    rw [← hmp.integral_comp (measurable_neg.measurableEmbedding neg_involutive.injective)]
    congr 1; ext y; simp [sub_eq_add_neg]
  have hunion : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
      ext z
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm (not_lt.mp fun hp ↦ h (Or.inr hp))
        (not_lt.mp fun hn ↦ h (Or.inl hn)), fun h ↦ by subst h; simp⟩
    rw [ae_eq_univ, hcompl, Real.volume_singleton]
  rw [hsplit, hneg, add_comm,
    ← setIntegral_union (disjoint_left.mpr fun z (hz1 : z < 0) (hz2 : 0 < z) ↦ hz1.not_gt hz2)
      measurableSet_Ioi h1.integrableOn h1.integrableOn,
    setIntegral_congr_set hunion, setIntegral_univ,
    integral_sub_left_eq_self (fun z ↦ brownianHeatKernel t z) volume x,
    integral_brownianHeatKernel ht]

/-- Diagonal lower bound `(Real.sqrt (2 * Real.pi * t))⁻¹ ≤ reflectedHeatKernel t x x`
for `0 < t`. -/
theorem inv_sqrt_le_reflectedHeatKernel_diag {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ reflectedHeatKernel t x x := by
  rw [reflectedHeatKernel_diag ht, div_eq_mul_inv]
  exact le_mul_of_one_le_left (by positivity) (by linarith [Real.exp_pos (-2 * x ^ 2 / t)])

/-- Global upper bound `reflectedHeatKernel t x y ≤ 2 / Real.sqrt (2 * Real.pi * t)` for `0 < t`. -/
theorem reflectedHeatKernel_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    reflectedHeatKernel t x y ≤ 2 / Real.sqrt (2 * Real.pi * t) := by
  rw [reflectedHeatKernel_def, div_eq_mul_inv]
  linarith [brownianHeatKernel_le_of_pos ht (x - y), brownianHeatKernel_le_of_pos ht (x + y)]

/-- Uniform midpoint-to-diagonal ratio bound
`reflectedHeatKernel (t / 2) y x / reflectedHeatKernel t x x ≤ 2 * Real.sqrt 2` for `0 < t`. -/
theorem reflectedHeatKernel_half_div_diag_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    reflectedHeatKernel (t / 2) y x / reflectedHeatKernel t x x ≤ 2 * Real.sqrt 2 := by
  have hdiag_pos : 0 < reflectedHeatKernel t x x := reflectedHeatKernel_pos ht x x
  have hsqrt_pos : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have h2sqrt : Real.sqrt (2 * Real.pi * t) = Real.sqrt 2 * Real.sqrt (Real.pi * t) := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sqrt_mul two_pos.le]
  have hhalf : Real.sqrt (2 * Real.pi * (t / 2)) = Real.sqrt (Real.pi * t) := by
    congr 1; ring
  have hnum : reflectedHeatKernel (t / 2) y x ≤ 2 / Real.sqrt (Real.pi * t) := by
    simpa only [hhalf] using reflectedHeatKernel_le (half_pos ht) y x
  have hden : (Real.sqrt 2 * Real.sqrt (Real.pi * t))⁻¹ ≤ reflectedHeatKernel t x x := by
    simpa only [h2sqrt] using inv_sqrt_le_reflectedHeatKernel_diag ht x
  calc reflectedHeatKernel (t / 2) y x / reflectedHeatKernel t x x
      ≤ (2 / Real.sqrt (Real.pi * t)) / (Real.sqrt 2 * Real.sqrt (Real.pi * t))⁻¹ := by
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 2 * Real.sqrt 2 := by
        field_simp [hsqrt_pos.ne', (Real.sqrt_pos.mpr two_pos).ne']

end ReflectedHeatKernel

/-! ### 2. Countable-Rational Continuous Modification (`reflectedContMod`) -/

section ContinuousModification

private def dyadicRatFloor (n : ℕ) (s : ℝ≥0) : ℚ :=
  (⌊(s : ℝ) * (2 : ℝ) ^ n⌋₊ : ℚ) / (2 : ℚ) ^ n

private lemma dyadicRatFloor_zero (n : ℕ) : dyadicRatFloor n 0 = 0 := by
  simp [dyadicRatFloor]

private lemma dyadicRatFloor_nonneg (n : ℕ) (s : ℝ≥0) : 0 ≤ dyadicRatFloor n s := by
  dsimp [dyadicRatFloor]
  positivity

private lemma coe_dyadicRatFloor_le (n : ℕ) (s : ℝ≥0) :
    ((dyadicRatFloor n s : ℚ) : ℝ) ≤ (s : ℝ) := by
  dsimp [dyadicRatFloor]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

private lemma sub_lt_coe_dyadicRatFloor (n : ℕ) (s : ℝ≥0) :
    (s : ℝ) - (1 / 2 : ℝ) ^ n < ((dyadicRatFloor n s : ℚ) : ℝ) := by
  dsimp [dyadicRatFloor]
  push_cast
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [one_div, inv_pow, sub_lt_iff_lt_add,
    show (⌊(s : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ n)⁻¹ =
      ((⌊(s : ℝ) * (2 : ℝ) ^ n⌋₊ : ℝ) + 1) / (2 : ℝ) ^ n by field_simp [h2.ne'],
    lt_div_iff₀ h2]
  exact Nat.lt_floor_add_one _

private lemma tendsto_dyadicRatFloor_toNNReal (s : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal) atTop (𝓝 s) := by
  rw [← NNReal.tendsto_coe]
  change Tendsto (fun n : ℕ ↦ (((dyadicRatFloor n s : ℚ) : ℝ).toNNReal : ℝ)) atTop (𝓝 (s : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ (s : ℝ) - (1 / 2 : ℝ) ^ n) ?_ tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  · rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (dyadicRatFloor_nonneg n s))]
    exact (sub_lt_coe_dyadicRatFloor n s).le
  · rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr (dyadicRatFloor_nonneg n s))]
    exact coe_dyadicRatFloor_le n s

private def IsGoodRatBrownianPath {Ω_B : Type*} (W : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B) : Prop :=
  W 0 ω = 0 ∧
    ∀ N k : ℕ, ∃ m : ℕ, ∀ q₁ q₂ : ℚ,
      0 ≤ q₁ → q₁ ≤ N → 0 ≤ q₂ → q₂ ≤ N → |q₁ - q₂| ≤ 1 / ((m : ℚ) + 1) →
        |W (q₁ : ℝ).toNNReal ω - W (q₂ : ℝ).toNNReal ω| ≤ 1 / ((k : ℝ) + 1)

private lemma measurableSet_isGoodRatBrownianPath {Ω_B : Type*} [MeasurableSpace Ω_B]
    {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ t : ℝ≥0, Measurable (W t)) :
    MeasurableSet {ω | IsGoodRatBrownianPath W ω} := by
  have h0 : MeasurableSet {ω | W 0 ω = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage (hW 0)
  have hcond (q₁ q₂ : ℚ) (N m k : ℕ) :
      MeasurableSet {ω | 0 ≤ q₁ → q₁ ≤ N → 0 ≤ q₂ → q₂ ≤ N →
        |q₁ - q₂| ≤ 1 / ((m : ℚ) + 1) →
          |W (q₁ : ℝ).toNNReal ω - W (q₂ : ℝ).toNNReal ω| ≤ 1 / ((k : ℝ) + 1)} := by
    by_cases hq : 0 ≤ q₁ ∧ q₁ ≤ N ∧ 0 ≤ q₂ ∧ q₂ ≤ N ∧ |q₁ - q₂| ≤ 1 / ((m : ℚ) + 1)
    · rcases hq with ⟨h1, h2, h3, h4, h5⟩
      have heq : {ω | 0 ≤ q₁ → q₁ ≤ N → 0 ≤ q₂ → q₂ ≤ N →
          |q₁ - q₂| ≤ 1 / ((m : ℚ) + 1) →
            |W (q₁ : ℝ).toNNReal ω - W (q₂ : ℝ).toNNReal ω| ≤ 1 / ((k : ℝ) + 1)} =
          {ω | |W (q₁ : ℝ).toNNReal ω - W (q₂ : ℝ).toNNReal ω| ≤ 1 / ((k : ℝ) + 1)} := by
        ext ω
        exact ⟨fun H ↦ H h1 h2 h3 h4 h5, fun H _ _ _ _ _ ↦ H⟩
      rw [heq]
      exact measurableSet_le (continuous_abs.measurable.comp ((hW _).sub (hW _))) measurable_const
    · have heq : {ω : Ω_B | 0 ≤ q₁ → q₁ ≤ N → 0 ≤ q₂ → q₂ ≤ N →
          |q₁ - q₂| ≤ 1 / ((m : ℚ) + 1) →
            |W (q₁ : ℝ).toNNReal ω - W (q₂ : ℝ).toNNReal ω| ≤ 1 / ((k : ℝ) + 1)} = univ := by
        ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
        intro h1 h2 h3 h4 h5
        exact absurd ⟨h1, h2, h3, h4, h5⟩ hq
      rw [heq]; exact MeasurableSet.univ
  have heq_good : {ω | IsGoodRatBrownianPath W ω} =
      {ω | W 0 ω = 0} ∩ ⋂ (N : ℕ) (k : ℕ), ⋃ (m : ℕ), ⋂ (q₁ : ℚ) (q₂ : ℚ),
        {ω | 0 ≤ q₁ → q₁ ≤ N → 0 ≤ q₂ → q₂ ≤ N → |q₁ - q₂| ≤ 1 / ((m : ℚ) + 1) →
          |W (q₁ : ℝ).toNNReal ω - W (q₂ : ℝ).toNNReal ω| ≤ 1 / ((k : ℝ) + 1)} := by
    ext ω; simp [IsGoodRatBrownianPath]
  rw [heq_good]
  exact h0.inter (.iInter fun N ↦ .iInter fun k ↦ .iUnion fun m ↦ .iInter fun q₁ ↦
    .iInter fun q₂ ↦ hcond q₁ q₂ N m k)

private lemma cauchySeq_dyadicRatFloor_of_good {Ω_B : Type*} {W : ℝ≥0 → Ω_B → ℝ} {ω : Ω_B}
    (hgood : IsGoodRatBrownianPath W ω) (s : ℝ≥0) :
    CauchySeq (fun n : ℕ ↦ W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let N : ℕ := ⌊(s : ℝ)⌋₊ + 1
  have hsN : (s : ℝ) ≤ ((N : ℚ) : ℝ) := by
    dsimp [N]; push_cast; exact (Nat.lt_floor_add_one (s : ℝ)).le
  obtain ⟨m, hm⟩ := hgood.2 N k
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, (1 / 2 : ℝ) ^ n₀ ≤ 1 / ((m : ℝ) + 1) := by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact (htend.eventually (ge_mem_nhds (by positivity))).exists
  refine ⟨n₀, fun i hi j hj ↦ ?_⟩
  have hqi_nn : 0 ≤ dyadicRatFloor i s := dyadicRatFloor_nonneg i s
  have hqj_nn : 0 ≤ dyadicRatFloor j s := dyadicRatFloor_nonneg j s
  have hqi_le : dyadicRatFloor i s ≤ N :=
    Rat.cast_le (K := ℝ).mp ((coe_dyadicRatFloor_le i s).trans hsN)
  have hqj_le : dyadicRatFloor j s ≤ N :=
    Rat.cast_le (K := ℝ).mp ((coe_dyadicRatFloor_le j s).trans hsN)
  have hdiff : |dyadicRatFloor i s - dyadicRatFloor j s| ≤ 1 / ((m : ℚ) + 1) := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    have hi1 := coe_dyadicRatFloor_le i s
    have hi2 := sub_lt_coe_dyadicRatFloor i s
    have hj1 := coe_dyadicRatFloor_le j s
    have hj2 := sub_lt_coe_dyadicRatFloor j s
    have hpow_i : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ n₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
    have hpow_j : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ n₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    rw [abs_le]
    constructor <;> linarith
  rw [Real.dist_eq]
  exact (hm _ _ hqi_nn hqi_le hqj_nn hqj_le hdiff).trans_lt hk

/-- **Countable-rational continuous modification** of a real process `W : ℝ≥0 → Ω_B → ℝ`:
on sample points `ω` where `W 0 ω = 0` and `W` is uniformly continuous on `ℚ ∩ [0, N]` for every
`N : ℕ`, `reflectedContMod W s ω` is the dyadic-rational limit at `s`, and `0` otherwise. -/
def reflectedContMod {Ω_B : Type*} (W : ℝ≥0 → Ω_B → ℝ) (s : ℝ≥0) (ω : Ω_B) : ℝ :=
  @ite ℝ (IsGoodRatBrownianPath W ω) (Classical.propDecidable _)
    (limUnder atTop (fun n : ℕ ↦ W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω)) 0

/-- Definitional unfolding of `reflectedContMod` via its dyadic-rational limit representation. -/
private lemma tendsto_dyadic_reflectedContMod {Ω_B : Type*} (W : ℝ≥0 → Ω_B → ℝ) (s : ℝ≥0)
    (ω : Ω_B) :
    Tendsto
      (fun n : ℕ ↦ @ite ℝ (IsGoodRatBrownianPath W ω) (Classical.propDecidable _)
        (W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω) 0)
      atTop (𝓝 (reflectedContMod W s ω)) := by
  classical
  dsimp only [reflectedContMod]
  split_ifs with hgood
  · exact (cauchySeq_dyadicRatFloor_of_good hgood s).tendsto_limUnder
  · exact tendsto_const_nhds

/-- At `s = 0`, `reflectedContMod W 0 ω = 0` for **every** `ω : Ω_B`. -/
@[simp, grind =]
theorem reflectedContMod_zero {Ω_B : Type*} (W : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B) :
    reflectedContMod W 0 ω = 0 := by
  have htend := tendsto_dyadic_reflectedContMod W 0 ω
  have hzero : (fun n : ℕ ↦ @ite ℝ (IsGoodRatBrownianPath W ω) (Classical.propDecidable _)
      (W ((dyadicRatFloor n 0 : ℚ) : ℝ).toNNReal ω) 0) = fun _ ↦ 0 := by
    ext n
    classical
    split_ifs with hgood
    · simp [dyadicRatFloor_zero, hgood.1]
    · rfl
  rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Every sample path `s ↦ reflectedContMod W s ω` is continuous on `ℝ≥0` (for **all** `ω`). -/
theorem continuous_reflectedContMod {Ω_B : Type*} (W : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B) :
    Continuous (fun s : ℝ≥0 ↦ reflectedContMod W s ω) := by
  classical
  by_cases hgood : IsGoodRatBrownianPath W ω
  · rw [Metric.continuous_iff]
    intro s₀ ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let N : ℕ := ⌊(s₀ : ℝ)⌋₊ + 2
    obtain ⟨m, hm⟩ := hgood.2 N k
    let δ : ℝ := min 1 (1 / (2 * ((m : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
    refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
    have hs_real : |(s : ℝ) - (s₀ : ℝ)| < δ := by
      simpa only [NNReal.dist_eq, Real.dist_eq] using hs
    have hs_lt1 : |(s : ℝ) - (s₀ : ℝ)| < 1 := hs_real.trans_le (min_le_left _ _)
    have hs_lt_m : |(s : ℝ) - (s₀ : ℝ)| < 1 / (2 * ((m : ℝ) + 1)) :=
      hs_real.trans_le (min_le_right _ _)
    have hs_N : (s : ℝ) ≤ ((N : ℚ) : ℝ) := by
      dsimp [N]; push_cast
      have h1 : (s : ℝ) - (s₀ : ℝ) < 1 := (le_abs_self _).trans_lt hs_lt1
      linarith [Nat.lt_floor_add_one (s₀ : ℝ)]
    have hs₀_N : (s₀ : ℝ) ≤ ((N : ℚ) : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.lt_floor_add_one (s₀ : ℝ)]
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, (1 / 2 : ℝ) ^ n₀ ≤ 1 / (2 * ((m : ℝ) + 1)) := by
      have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact (htend.eventually (ge_mem_nhds (by positivity))).exists
    have hstep : ∀ᶠ n : ℕ in atTop,
        |W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω -
          W ((dyadicRatFloor n s₀ : ℚ) : ℝ).toNNReal ω| ≤ 1 / ((k : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop n₀] with n hn
      refine hm _ _ (dyadicRatFloor_nonneg n s)
        (Rat.cast_le (K := ℝ).mp ((coe_dyadicRatFloor_le n s).trans hs_N))
        (dyadicRatFloor_nonneg n s₀)
        (Rat.cast_le (K := ℝ).mp ((coe_dyadicRatFloor_le n s₀).trans hs₀_N)) ?_
      rw [← Rat.cast_le (K := ℝ)]; push_cast
      have hpow : (1 / 2 : ℝ) ^ n ≤ 1 / (2 * ((m : ℝ) + 1)) :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans hn₀
      have hhalf_sum :
          1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
        field_simp
        ring
      have h1 := coe_dyadicRatFloor_le n s
      have h2 := sub_lt_coe_dyadicRatFloor n s
      have h3 := coe_dyadicRatFloor_le n s₀
      have h4 := sub_lt_coe_dyadicRatFloor n s₀
      rw [abs_lt] at hs_lt_m
      rw [abs_le]
      constructor <;> linarith
    have ht1 := tendsto_dyadic_reflectedContMod W s ω
    have ht2 := tendsto_dyadic_reflectedContMod W s₀ ω
    have hite1 (n : ℕ) :
        @ite ℝ (IsGoodRatBrownianPath W ω) (Classical.propDecidable _)
          (W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω) 0 =
        W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω :=
      ite_eq_left_iff.mpr fun h ↦ absurd hgood h
    have hite2 (n : ℕ) :
        @ite ℝ (IsGoodRatBrownianPath W ω) (Classical.propDecidable _)
          (W ((dyadicRatFloor n s₀ : ℚ) : ℝ).toNNReal ω) 0 =
        W ((dyadicRatFloor n s₀ : ℚ) : ℝ).toNNReal ω :=
      ite_eq_left_iff.mpr fun h ↦ absurd hgood h
    simp_rw [hite1] at ht1
    simp_rw [hite2] at ht2
    have hlim_le : |reflectedContMod W s ω - reflectedContMod W s₀ ω| ≤ 1 / ((k : ℝ) + 1) :=
      le_of_tendsto ((ht1.sub ht2).abs) hstep
    rw [Real.dist_eq]
    exact hlim_le.trans_lt hk
  · have hzero : (fun s : ℝ≥0 ↦ reflectedContMod W s ω) = fun _ ↦ 0 := by
      ext s
      dsimp only [reflectedContMod]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hgood
    rw [hzero]; exact continuous_const

/-- Joint Borel measurability of `(s, ω) ↦ reflectedContMod W s ω` whenever every coordinate `W t`
is measurable. -/
theorem measurable_uncurry_reflectedContMod {Ω_B : Type*} [MeasurableSpace Ω_B]
    {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ t : ℝ≥0, Measurable (W t)) :
    Measurable (Function.uncurry (reflectedContMod W)) := by
  classical
  have hgood_meas : MeasurableSet {ω | IsGoodRatBrownianPath W ω} :=
    measurableSet_isGoodRatBrownianPath hW
  let fn : ℕ → ℝ≥0 × Ω_B → ℝ := fun n p ↦
    @ite ℝ (IsGoodRatBrownianPath W p.2) (Classical.propDecidable _)
      (W ((dyadicRatFloor n p.1 : ℚ) : ℝ).toNNReal p.2) 0
  have hfn_meas (n : ℕ) : Measurable (fn n) := by
    let E : ℕ → Set (ℝ≥0 × Ω_B) := fun j ↦ {p | ⌊(p.1 : ℝ) * (2 : ℝ) ^ n⌋₊ = j}
    have hE_meas (j : ℕ) : MeasurableSet (E j) := by
      have hm_val : Measurable (fun p : ℝ≥0 × Ω_B ↦ (p.1 : ℝ) * (2 : ℝ) ^ n) :=
        (NNReal.continuous_coe.measurable.comp measurable_fst).mul measurable_const
      have hset : E j = {p : ℝ≥0 × Ω_B | (j : ℝ) ≤ (p.1 : ℝ) * (2 : ℝ) ^ n ∧
          (p.1 : ℝ) * (2 : ℝ) ^ n < (j : ℝ) + 1} := by
        ext p; dsimp [E]
        exact Nat.floor_eq_iff (mul_nonneg p.1.coe_nonneg (by positivity))
      rw [hset]
      exact (measurableSet_le measurable_const hm_val).inter
        (measurableSet_lt hm_val measurable_const)
    intro s hs
    have hpre : fn n ⁻¹' s = ⋃ j : ℕ, E j ∩
        ({p : ℝ≥0 × Ω_B | IsGoodRatBrownianPath W p.2} ∩
          (fun p : ℝ≥0 × Ω_B ↦ W ((((j : ℚ) / (2 : ℚ) ^ n : ℚ) : ℝ).toNNReal) p.2) ⁻¹' s ∪
        {p : ℝ≥0 × Ω_B | IsGoodRatBrownianPath W p.2}ᶜ ∩
          (fun _ : ℝ≥0 × Ω_B ↦ (0 : ℝ)) ⁻¹' s) := by
      ext p
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq]
      constructor
      · intro hp
        refine ⟨⌊(p.1 : ℝ) * (2 : ℝ) ^ n⌋₊, rfl, ?_⟩
        by_cases hg : IsGoodRatBrownianPath W p.2
        · left; refine ⟨hg, ?_⟩
          dsimp [fn] at hp
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h] at hp
          simpa [dyadicRatFloor] using hp
        · right; refine ⟨hg, ?_⟩
          dsimp [fn] at hp
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg] at hp
          exact hp
      · rintro ⟨j, hj, ⟨hg, hw⟩ | ⟨hng, hz⟩⟩
        · dsimp [fn]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h]
          dsimp [dyadicRatFloor]; rw [hj]; exact hw
        · dsimp [fn]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hng]; exact hz
    rw [hpre]
    refine .iUnion fun j ↦ (hE_meas j).inter (.union ?_ ?_)
    · exact (hgood_meas.preimage measurable_snd).inter ((hW _).comp measurable_snd hs)
    · exact (hgood_meas.preimage measurable_snd).compl.inter (measurable_const hs)
  refine measurable_of_tendsto_metrizable hfn_meas ?_
  rw [tendsto_pi_nhds]
  intro p
  exact tendsto_dyadic_reflectedContMod W p.1 p.2

/-- Coordinate measurability `Measurable (reflectedContMod W s)` when `∀ t, Measurable (W t)`. -/
@[fun_prop]
theorem measurable_reflectedContMod {Ω_B : Type*} [MeasurableSpace Ω_B]
    {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ t : ℝ≥0, Measurable (W t)) (s : ℝ≥0) :
    Measurable (reflectedContMod W s) :=
  (measurable_uncurry_reflectedContMod hW).comp (measurable_const.prodMk measurable_id)

/-- On any continuous sample path starting at `W 0 ω = 0`, `reflectedContMod W s ω = W s ω` holds
identically for all `s : ℝ≥0`. -/
theorem reflectedContMod_eq_of_continuous {Ω_B : Type*} {W : ℝ≥0 → Ω_B → ℝ} {ω : Ω_B}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (s : ℝ≥0) :
    reflectedContMod W s ω = W s ω := by
  classical
  have hgood : IsGoodRatBrownianPath W ω := by
    refine ⟨h0, fun N k ↦ ?_⟩
    have huc : UniformContinuousOn (W · ω) (Icc (0 : ℝ≥0) N) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨m, fun q₁ q₂ hq₁0 hq₁N hq₂0 hq₂N hq_diff ↦ ?_⟩
    have hm1 : (q₁ : ℝ).toNNReal ∈ Icc (0 : ℝ≥0) N := by
      refine ⟨bot_le, ?_⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq₁0)]
      simpa only [NNReal.coe_natCast, Rat.cast_natCast] using Rat.cast_le (K := ℝ).mpr hq₁N
    have hm2 : (q₂ : ℝ).toNNReal ∈ Icc (0 : ℝ≥0) N := by
      refine ⟨bot_le, ?_⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq₂0)]
      simpa only [NNReal.coe_natCast, Rat.cast_natCast] using Rat.cast_le (K := ℝ).mpr hq₂N
    have hdist : dist (q₁ : ℝ).toNNReal (q₂ : ℝ).toNNReal < δ := by
      change |((q₁ : ℝ).toNNReal : ℝ) - ((q₂ : ℝ).toNNReal : ℝ)| < δ
      rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq₁0),
        Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq₂0)]
      have hle := Rat.cast_le (K := ℝ).mpr hq_diff
      push_cast at hle
      exact hle.trans_lt hm
    exact (Real.dist_eq _ _ ▸ hδ _ hm1 _ hm2 hdist).le
  have htend1 := tendsto_dyadic_reflectedContMod W s ω
  have hite (n : ℕ) :
      @ite ℝ (IsGoodRatBrownianPath W ω) (Classical.propDecidable _)
        (W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω) 0 =
      W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω :=
    ite_eq_left_iff.mpr fun h ↦ absurd hgood h
  simp_rw [hite] at htend1
  have htend2 : Tendsto (fun n : ℕ ↦ W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω) atTop
      (𝓝 (W s ω)) :=
    (hcont.tendsto s).comp (tendsto_dyadicRatFloor_toNNReal s)
  exact tendsto_nhds_unique htend1 htend2

/-- Under `IsBrownianReal W P_B`, `reflectedContMod W` is `P_B`-indistinguishable from `W`. -/
theorem ae_forall_reflectedContMod_eq {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B}
    {W : ℝ≥0 → Ω_B → ℝ} (hW : IsBrownianReal W P_B) :
    ∀ᵐ ω ∂P_B, ∀ s : ℝ≥0, reflectedContMod W s ω = W s ω := by
  filter_upwards [hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hcont h0 s
  exact reflectedContMod_eq_of_continuous hcont h0 s

/-- Under `IsBrownianReal W P_B`, `reflectedContMod W` is itself a standard Brownian motion
(`IsBrownianReal`) under `P_B`. -/
theorem IsBrownianReal.reflectedContMod {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B}
    {W : ℝ≥0 → Ω_B → ℝ} (hW : IsBrownianReal W P_B) :
    IsBrownianReal (ProbabilityTheory.reflectedContMod W) P_B where
  toIsPreBrownianReal :=
    hW.toIsPreBrownianReal.congr fun t ↦ (ae_forall_reflectedContMod_eq hW).mono fun _ hω ↦
      (hω t).symm
  cont := Eventually.of_forall (continuous_reflectedContMod W)

/-- Every `IsBrownianReal W P_B` admits a Borel-measurable modification `W'`
(`∀ s, Measurable (W' s)`) with everywhere continuous sample paths that is `P_B`-indistinguishable
from `W` (`∀ᵐ ω ∂P_B, ∀ s : ℝ≥0, W' s ω = W s ω`) and hence satisfies `IsBrownianReal W' P_B`. -/
theorem IsBrownianReal.exists_measurable_modification {Ω_B : Type*} [MeasurableSpace Ω_B]
    {P_B : Measure Ω_B} {W : ℝ≥0 → Ω_B → ℝ} (hW : IsBrownianReal W P_B) :
    ∃ W' : ℝ≥0 → Ω_B → ℝ, IsBrownianReal W' P_B ∧
      (∀ s : ℝ≥0, Measurable (W' s)) ∧ (∀ ω, Continuous (W' · ω)) ∧
      (∀ᵐ ω ∂P_B, ∀ s : ℝ≥0, W' s ω = W s ω) := by
  classical
  let W₀ : ℝ≥0 → Ω_B → ℝ := fun s ↦ (hW.toIsPreBrownianReal.aemeasurable s).mk (W s)
  have hW₀_meas (s : ℝ≥0) : Measurable (W₀ s) :=
    (hW.toIsPreBrownianReal.aemeasurable s).measurable_mk
  let W' : ℝ≥0 → Ω_B → ℝ := ProbabilityTheory.reflectedContMod W₀
  have hrat : ∀ᵐ ω ∂P_B, ∀ q : ℚ, 0 ≤ q → W₀ (q : ℝ).toNNReal ω = W (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦
      if hq : 0 ≤ q then
        ((hW.toIsPreBrownianReal.aemeasurable (q : ℝ).toNNReal).ae_eq_mk).symm.mono fun _ h _ ↦ h
      else Eventually.of_forall fun _ h ↦ absurd h hq
  have hae : ∀ᵐ ω ∂P_B, ∀ s : ℝ≥0, W' s ω = W s ω := by
    filter_upwards [hW.cont, hW.toIsPreBrownianReal.eval_zero_ae_eq_zero, hrat]
      with ω hcont h0 hq s
    have hgoodW : IsGoodRatBrownianPath W ω := by
      refine ⟨h0, fun N k ↦ ?_⟩
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous
        (s := Icc (0 : ℝ≥0) N) hcont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ_pos, hδ⟩ := huc (1 / ((k : ℝ) + 1)) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
      refine ⟨m, fun q₁ q₂ h1 h2 h3 h4 hd ↦ ?_⟩
      have hm1 : (q₁ : ℝ).toNNReal ∈ Icc (0 : ℝ≥0) N := ⟨bot_le, by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Rat.cast_nonneg.mpr h1)]
        simpa only [NNReal.coe_natCast, Rat.cast_natCast] using Rat.cast_le (K := ℝ).mpr h2⟩
      have hm2 : (q₂ : ℝ).toNNReal ∈ Icc (0 : ℝ≥0) N := ⟨bot_le, by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Rat.cast_nonneg.mpr h3)]
        simpa only [NNReal.coe_natCast, Rat.cast_natCast] using Rat.cast_le (K := ℝ).mpr h4⟩
      have hdist : dist (q₁ : ℝ).toNNReal (q₂ : ℝ).toNNReal < δ := by
        change |((q₁ : ℝ).toNNReal : ℝ) - ((q₂ : ℝ).toNNReal : ℝ)| < δ
        rw [Real.coe_toNNReal _ (Rat.cast_nonneg.mpr h1),
          Real.coe_toNNReal _ (Rat.cast_nonneg.mpr h3)]
        have hle := Rat.cast_le (K := ℝ).mpr hd
        push_cast at hle
        exact hle.trans_lt hm
      exact (Real.dist_eq _ _ ▸ hδ _ hm1 _ hm2 hdist).le
    have h00 : W₀ 0 ω = 0 := by
      have hq0 := hq 0 le_rfl
      simp only [Rat.cast_zero, Real.toNNReal_zero] at hq0
      exact hq0.trans hgoodW.1
    have hgoodW₀ : IsGoodRatBrownianPath W₀ ω := by
      refine ⟨h00, fun N k ↦ ?_⟩
      obtain ⟨m, hm⟩ := hgoodW.2 N k
      refine ⟨m, fun q₁ q₂ h1 h2 h3 h4 hd ↦ ?_⟩
      rw [hq q₁ h1, hq q₂ h3]
      exact hm q₁ q₂ h1 h2 h3 h4 hd
    have ht1 := tendsto_dyadic_reflectedContMod W₀ s ω
    have hite (n : ℕ) : @ite ℝ (IsGoodRatBrownianPath W₀ ω) (Classical.propDecidable _)
        (W₀ ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω) 0 =
        W ((dyadicRatFloor n s : ℚ) : ℝ).toNNReal ω :=
      (ite_eq_left_iff.mpr fun h ↦ absurd hgoodW₀ h).trans (hq _ (dyadicRatFloor_nonneg n s))
    simp_rw [hite] at ht1
    exact tendsto_nhds_unique ht1 ((hcont.tendsto s).comp (tendsto_dyadicRatFloor_toNNReal s))
  refine ⟨W', ⟨hW.toIsPreBrownianReal.congr fun t ↦ hae.mono fun _ hω ↦ (hω t).symm,
    Eventually.of_forall (continuous_reflectedContMod W₀)⟩,
    measurable_reflectedContMod hW₀_meas, continuous_reflectedContMod W₀, hae⟩

end ContinuousModification

/-! ### 3. Explicit Mixture Reflected Brownian Bridge -/

section BridgeMixture

/-- Product probability space `P_B × Leb((0, 1])` carrying the endpoint-sign randomization for
reflected Brownian bridges. -/
def reflectedBridgeMeasure {Ω_B : Type*} [MeasurableSpace Ω_B] (P_B : Measure Ω_B) :
    Measure (Ω_B × ℝ) :=
  P_B.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))

/-- Definitional expansion of `reflectedBridgeMeasure`. -/
theorem reflectedBridgeMeasure_def {Ω_B : Type*} [MeasurableSpace Ω_B] (P_B : Measure Ω_B) :
    reflectedBridgeMeasure P_B = P_B.prod (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by rfl

private instance isProbabilityMeasure_restrict_Ioc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) where
  measure_univ := by simp [Real.volume_Ioc]

/-- `reflectedBridgeMeasure P_B` is a probability measure when `P_B` is a probability measure. -/
instance isProbabilityMeasure_reflectedBridgeMeasure {Ω_B : Type*} [MeasurableSpace Ω_B]
    (P_B : Measure Ω_B) [IsProbabilityMeasure P_B] :
    IsProbabilityMeasure (reflectedBridgeMeasure P_B) := by
  rw [reflectedBridgeMeasure_def]
  infer_instance

/-- `reflectedBridgeMeasure P_B` is `SigmaFinite` whenever `P_B` is `SigmaFinite`. -/
instance sigmaFinite_reflectedBridgeMeasure {Ω_B : Type*} [MeasurableSpace Ω_B]
    (P_B : Measure Ω_B) [SigmaFinite P_B] :
    SigmaFinite (reflectedBridgeMeasure P_B) := by
  rw [reflectedBridgeMeasure_def]
  infer_instance

/-- **Unreflected endpoint-sign mixture Brownian bridge** on horizon `t` from `x` to `±y`, selecting
`+y` with probability `brownianHeatKernel t (x - y) / reflectedHeatKernel t x y` and `-y` otherwise
(clamped to `max x 0` when `t ≤ 0`). -/
def unreflectedMixedBridge {Ω_B : Type*} (t x y : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (s : ℝ≥0) (ω : Ω_B × ℝ) : ℝ :=
  if 0 < t then
    if ω.2 ≤ brownianHeatKernel t (x - y) / reflectedHeatKernel t x y then
      pinnedBrownianBridge t.toNNReal x y (reflectedContMod W) s ω.1
    else
      pinnedBrownianBridge t.toNNReal x (-y) (reflectedContMod W) s ω.1
  else
    max x 0

/-- Definitional expansion of `unreflectedMixedBridge`. -/
theorem unreflectedMixedBridge_def {Ω_B : Type*} (t x y : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (s : ℝ≥0) (ω : Ω_B × ℝ) :
    unreflectedMixedBridge t x y W s ω =
      if 0 < t then
        if ω.2 ≤ brownianHeatKernel t (x - y) / reflectedHeatKernel t x y then
          pinnedBrownianBridge t.toNNReal x y (reflectedContMod W) s ω.1
        else
          pinnedBrownianBridge t.toNNReal x (-y) (reflectedContMod W) s ω.1
      else
        max x 0 := by rfl

/-- **General-endpoint reflected Brownian bridge** `|unreflectedMixedBridge t x y W s ω|`. -/
def reflectedBrownianBridgeEndpoints {Ω_B : Type*} (t x y : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (s : ℝ≥0) (ω : Ω_B × ℝ) : ℝ :=
  |unreflectedMixedBridge t x y W s ω|

/-- Definitional expansion of `reflectedBrownianBridgeEndpoints`. -/
theorem reflectedBrownianBridgeEndpoints_def {Ω_B : Type*} (t x y : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (s : ℝ≥0) (ω : Ω_B × ℝ) :
    reflectedBrownianBridgeEndpoints t x y W s ω = |unreflectedMixedBridge t x y W s ω| := by rfl

/-- **Diagonal reflected Brownian bridge** `X^{x,x}_t(s)` from `x` to `x` on `[0, t]`. -/
def reflectedBrownianBridge {Ω_B : Type*} (t x : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (s : ℝ≥0) (ω : Ω_B × ℝ) : ℝ :=
  reflectedBrownianBridgeEndpoints t x x W s ω

/-- Definitional expansion of `reflectedBrownianBridge`. -/
theorem reflectedBrownianBridge_def {Ω_B : Type*} (t x : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (s : ℝ≥0) (ω : Ω_B × ℝ) :
    reflectedBrownianBridge t x W s ω = reflectedBrownianBridgeEndpoints t x x W s ω := by rfl

/-- Nonnegativity of `reflectedBrownianBridgeEndpoints` for all parameters and sample points. -/
theorem reflectedBrownianBridgeEndpoints_nonneg {Ω_B : Type*} (t x y : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (s : ℝ≥0) (ω : Ω_B × ℝ) :
    0 ≤ reflectedBrownianBridgeEndpoints t x y W s ω :=
  abs_nonneg _

/-- Nonnegativity `0 ≤ reflectedBrownianBridge t x W s ω` for all `ω : Ω_B × ℝ`. -/
theorem reflectedBrownianBridge_nonneg {Ω_B : Type*} (t x : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (s : ℝ≥0) (ω : Ω_B × ℝ) :
    0 ≤ reflectedBrownianBridge t x W s ω :=
  abs_nonneg _

/-- For `t ≤ 0`, `reflectedBrownianBridge t x W s ω` evaluates to `max x 0`. -/
theorem reflectedBrownianBridge_of_nonpos {Ω_B : Type*} {t : ℝ} (ht : t ≤ 0) (x : ℝ)
    (W : ℝ≥0 → Ω_B → ℝ) (s : ℝ≥0) (ω : Ω_B × ℝ) :
    reflectedBrownianBridge t x W s ω = max x 0 := by
  rw [reflectedBrownianBridge_def, reflectedBrownianBridgeEndpoints_def, unreflectedMixedBridge_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht), abs_of_nonneg (le_max_right x 0)]

@[simp, grind =]
theorem reflectedBrownianBridge_zero_time {Ω_B : Type*} (x : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (s : ℝ≥0) (ω : Ω_B × ℝ) :
    reflectedBrownianBridge 0 x W s ω = max x 0 :=
  reflectedBrownianBridge_of_nonpos le_rfl x W s ω

/-- For `0 < t` and `t.toNNReal ≤ s`, `reflectedBrownianBridgeEndpoints t x y W s ω = |y|`. -/
theorem reflectedBrownianBridgeEndpoints_of_ge {Ω_B : Type*} {t : ℝ} (ht : 0 < t)
    (x y : ℝ) (W : ℝ≥0 → Ω_B → ℝ) {s : ℝ≥0} (hs : t.toNNReal ≤ s) (ω : Ω_B × ℝ) :
    reflectedBrownianBridgeEndpoints t x y W s ω = |y| := by
  rw [reflectedBrownianBridgeEndpoints_def, unreflectedMixedBridge_def,
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  split_ifs
  · rw [pinnedBrownianBridge_of_ge hs]
  · rw [pinnedBrownianBridge_of_ge hs, abs_neg]

private lemma continuous_pinnedBrownianBridge_of_continuous {Ω_B : Type*}
    {X : ℝ≥0 → Ω_B → ℝ} {ω₁ : Ω_B} (hcont : Continuous (X · ω₁)) (T : ℝ≥0) (a b : ℝ) :
    Continuous (fun s : ℝ≥0 ↦ pinnedBrownianBridge T a b X s ω₁) := by
  rcases eq_or_lt_of_le (zero_le (a := T)) with rfl | hT
  · simp_rw [pinnedBrownianBridge_zero_horizon]
    exact continuous_const
  · simp_rw [pinnedBrownianBridge_of_pos hT, brownianBridge_eq_min hT]
    have hmin : Continuous (fun s : ℝ≥0 ↦ min s T) := continuous_id.min continuous_const
    have hsec : Continuous (fun s : ℝ≥0 ↦ ((min s T : ℝ≥0) : ℝ) / (T : ℝ)) :=
      (NNReal.continuous_coe.comp hmin).div_const (T : ℝ)
    exact (((continuous_const.sub hsec).mul continuous_const).add
      (hsec.mul continuous_const)).add
      ((hcont.comp hmin).sub (hsec.mul continuous_const))

/-- Sample-path continuity of `s ↦ unreflectedMixedBridge t x y W s ω` for **every** `ω`. -/
theorem continuous_unreflectedMixedBridge {Ω_B : Type*} (t x y : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) :
    Continuous (fun s : ℝ≥0 ↦ unreflectedMixedBridge t x y W s ω) := by
  by_cases ht : 0 < t
  · by_cases hcond : ω.2 ≤ brownianHeatKernel t (x - y) / reflectedHeatKernel t x y
    · simp_rw [unreflectedMixedBridge_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      exact continuous_pinnedBrownianBridge_of_continuous (continuous_reflectedContMod W ω.1) _ _ _
    · simp_rw [unreflectedMixedBridge_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      exact continuous_pinnedBrownianBridge_of_continuous (continuous_reflectedContMod W ω.1) _ _ _
  · simp_rw [unreflectedMixedBridge_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    exact continuous_const

/-- Sample-path continuity of `s ↦ reflectedBrownianBridgeEndpoints t x y W s ω`
for **every** `ω`. -/
theorem continuous_reflectedBrownianBridgeEndpoints {Ω_B : Type*} (t x y : ℝ)
    (W : ℝ≥0 → Ω_B → ℝ) (ω : Ω_B × ℝ) :
    Continuous (fun s : ℝ≥0 ↦ reflectedBrownianBridgeEndpoints t x y W s ω) :=
  (continuous_unreflectedMixedBridge t x y W ω).abs

/-- Sample-path continuity `Continuous (fun s : ℝ≥0 ↦ reflectedBrownianBridge t x W s ω)` for
**every** `ω : Ω_B × ℝ`. -/
theorem continuous_reflectedBrownianBridge {Ω_B : Type*} (t x : ℝ) (W : ℝ≥0 → Ω_B → ℝ)
    (ω : Ω_B × ℝ) :
    Continuous (fun s : ℝ≥0 ↦ reflectedBrownianBridge t x W s ω) :=
  continuous_reflectedBrownianBridgeEndpoints t x x W ω

private lemma measurable_uncurry_pinnedBrownianBridge_reflectedContMod {Ω_B : Type*}
    [MeasurableSpace Ω_B] {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) :
    Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦
      pinnedBrownianBridge q.1 q.2.1 q.2.2.1 (reflectedContMod W) q.2.2.2.1 q.2.2.2.2) := by
  have hm_cont := measurable_uncurry_reflectedContMod hW
  have hT : Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦ q.1) := measurable_fst
  have ha : Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hb : Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hs : Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hω : Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦ q.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hWs : Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦
      reflectedContMod W q.2.2.2.1 q.2.2.2.2) := hm_cont.comp (hs.prodMk hω)
  have hWT : Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦
      reflectedContMod W q.1 q.2.2.2.2) := hm_cont.comp (hT.prodMk hω)
  have hbr : Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦
      brownianBridge q.1 (reflectedContMod W) q.2.2.2.1 q.2.2.2.2) := by
    simp_rw [brownianBridge_def]
    exact Measurable.ite (measurableSet_lt hs hT)
      (hWs.sub (((NNReal.continuous_coe.measurable.comp hs).div
        (NNReal.continuous_coe.measurable.comp hT)).mul hWT))
      measurable_const
  simp_rw [pinnedBrownianBridge_def]
  have hmin_div : Measurable (fun q : ℝ≥0 × ℝ × ℝ × ℝ≥0 × Ω_B ↦
      ((min q.2.2.2.1 q.1 : ℝ≥0) : ℝ) / (q.1 : ℝ)) :=
    (NNReal.continuous_coe.measurable.comp (hs.min hT)).div
      (NNReal.continuous_coe.measurable.comp hT)
  exact Measurable.ite ((measurableSet_singleton (0 : ℝ≥0)).preimage hT) hb
    ((((measurable_const.sub hmin_div).mul ha).add (hmin_div.mul hb)).add hbr)

/-- Joint Borel measurability of `reflectedBrownianBridgeEndpoints` in `(t, x, y, s, ω)`. -/
theorem measurable_uncurry_reflectedBrownianBridgeEndpoints {Ω_B : Type*}
    [MeasurableSpace Ω_B] {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) :
    Measurable (fun q : ℝ × ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦
      reflectedBrownianBridgeEndpoints q.1 q.2.1 q.2.2.1 W q.2.2.2.1 q.2.2.2.2) := by
  have hmp := measurable_uncurry_pinnedBrownianBridge_reflectedContMod hW
  have ht : Measurable (fun q : ℝ × ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦ q.1) := measurable_fst
  have hx : Measurable (fun q : ℝ × ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hy : Measurable (fun q : ℝ × ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦ q.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hs : Measurable (fun q : ℝ × ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦ q.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hω : Measurable (fun q : ℝ × ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦ q.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hthr : Measurable (fun q : ℝ × ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦
      brownianHeatKernel q.1 (q.2.1 - q.2.2.1) / reflectedHeatKernel q.1 q.2.1 q.2.2.1) :=
    (measurable_uncurry_brownianHeatKernel.comp (ht.prodMk (hx.sub hy))).div
      (measurable_uncurry_reflectedHeatKernel.comp (ht.prodMk (hx.prodMk hy)))
  have hpos_br : Measurable (fun q : ℝ × ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦
      pinnedBrownianBridge q.1.toNNReal q.2.1 q.2.2.1 (reflectedContMod W)
        q.2.2.2.1 q.2.2.2.2.1) :=
    hmp.comp ((measurable_real_toNNReal.comp ht).prodMk
      (hx.prodMk (hy.prodMk (hs.prodMk (measurable_fst.comp hω)))))
  have hneg_br : Measurable (fun q : ℝ × ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦
      pinnedBrownianBridge q.1.toNNReal q.2.1 (-q.2.2.1) (reflectedContMod W)
        q.2.2.2.1 q.2.2.2.2.1) :=
    hmp.comp ((measurable_real_toNNReal.comp ht).prodMk
      (hx.prodMk (hy.neg.prodMk (hs.prodMk (measurable_fst.comp hω)))))
  simp_rw [reflectedBrownianBridgeEndpoints_def, unreflectedMixedBridge_def]
  exact (Measurable.ite (measurableSet_lt measurable_const ht)
    (Measurable.ite (measurableSet_le (measurable_snd.comp hω) hthr) hpos_br hneg_br)
    (hx.max measurable_const)) |> continuous_abs.measurable.comp

/-- Joint Borel measurability of `reflectedBrownianBridge` in `(t, x, s, ω)`. -/
theorem measurable_uncurry_reflectedBrownianBridge {Ω_B : Type*}
    [MeasurableSpace Ω_B] {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) :
    Measurable (fun q : ℝ × ℝ × ℝ≥0 × (Ω_B × ℝ) ↦
      reflectedBrownianBridge q.1 q.2.1 W q.2.2.1 q.2.2.2) := by
  simp_rw [reflectedBrownianBridge_def]
  exact (measurable_uncurry_reflectedBrownianBridgeEndpoints hW).comp
    (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd))))

/-- Coordinate measurability of `reflectedBrownianBridgeEndpoints t x y W s` in `ω`. -/
@[fun_prop]
theorem measurable_reflectedBrownianBridgeEndpoints {Ω_B : Type*} [MeasurableSpace Ω_B]
    {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) (t x y : ℝ) (s : ℝ≥0) :
    Measurable (reflectedBrownianBridgeEndpoints t x y W s) :=
  (measurable_uncurry_reflectedBrownianBridgeEndpoints hW).comp
    (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))))

/-- Coordinate measurability of `reflectedBrownianBridge t x W s` in `ω`. -/
@[fun_prop]
theorem measurable_reflectedBrownianBridge {Ω_B : Type*} [MeasurableSpace Ω_B]
    {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) (t x : ℝ) (s : ℝ≥0) :
    Measurable (reflectedBrownianBridge t x W s) :=
  measurable_reflectedBrownianBridgeEndpoints hW t x x s

/-- Path-space measurability `Measurable (fun ω s ↦ reflectedBrownianBridgeEndpoints t x y W s ω)`
into `ℝ≥0 → ℝ`. -/
theorem measurable_path_reflectedBrownianBridgeEndpoints {Ω_B : Type*} [MeasurableSpace Ω_B]
    {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) (t x y : ℝ) :
    Measurable (fun (ω : Ω_B × ℝ) (s : ℝ≥0) ↦ reflectedBrownianBridgeEndpoints t x y W s ω) :=
  measurable_pi_iff.mpr fun s ↦ measurable_reflectedBrownianBridgeEndpoints hW t x y s

/-- Path-space measurability `Measurable (fun ω s ↦ reflectedBrownianBridge t x W s ω)` into
`ℝ≥0 → ℝ`. -/
theorem measurable_path_reflectedBrownianBridge {Ω_B : Type*} [MeasurableSpace Ω_B]
    {W : ℝ≥0 → Ω_B → ℝ} (hW : ∀ s : ℝ≥0, Measurable (W s)) (t x : ℝ) :
    Measurable (fun (ω : Ω_B × ℝ) (s : ℝ≥0) ↦ reflectedBrownianBridge t x W s ω) :=
  measurable_pi_iff.mpr fun s ↦ measurable_reflectedBrownianBridge hW t x s

end BridgeMixture

/-! ### 4. Spatial Unconditioning of Reflected Brownian Bridges -/

section SpatialUnconditioning

private lemma lintegral_reflectedBridgeMeasure_endpoints {Ω_B : Type*} [MeasurableSpace Ω_B]
    (P_B : Measure Ω_B) {W : ℝ≥0 → Ω_B → ℝ}
    (hW_meas : ∀ s : ℝ≥0, Measurable (W s)) {τ : ℝ} (hτ : 0 < τ) (x y : ℝ)
    {F : (ℝ≥0 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (reflectedHeatKernel τ x y) *
        ∫⁻ ω, F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s ω)
          ∂(reflectedBridgeMeasure P_B) =
      ENNReal.ofReal (brownianHeatKernel τ (x - y)) *
          (∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x y (reflectedContMod W) s ω_B|)
            ∂P_B) +
        ENNReal.ofReal (brownianHeatKernel τ (x + y)) *
          (∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x (-y) (reflectedContMod W) s ω_B|)
            ∂P_B) := by
  let θ : ℝ := brownianHeatKernel τ (x - y) / reflectedHeatKernel τ x y
  have hpR : 0 < reflectedHeatKernel τ x y := reflectedHeatKernel_pos hτ x y
  have hθ_pos : 0 < θ := div_pos (brownianHeatKernel_pos hτ _) hpR
  have hθ_lt : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one hpR, reflectedHeatKernel_def]
    linarith [brownianHeatKernel_pos hτ (x + y)]
  have h1mθ : 1 - θ = brownianHeatKernel τ (x + y) / reflectedHeatKernel τ x y := by
    dsimp [θ]
    rw [eq_div_iff hpR.ne', sub_mul, one_mul, div_mul_cancel₀ _ hpR.ne', reflectedHeatKernel_def]
    ring
  have hm_prod : Measurable (fun ω : Ω_B × ℝ ↦
      F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s ω)) :=
    hF.comp (measurable_path_reflectedBrownianBridgeEndpoints hW_meas τ x y)
  rw [reflectedBridgeMeasure_def, lintegral_prod _ hm_prod.aemeasurable]
  have Dinner (ω_B : Ω_B) :
      (∫⁻ u in Ioc (0 : ℝ) 1,
          F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s (ω_B, u))) =
        ENNReal.ofReal θ *
            F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x y (reflectedContMod W) s ω_B|) +
          ENNReal.ofReal (1 - θ) *
            F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x (-y) (reflectedContMod W) s ω_B|) := by
    have hsplit_set : Ioc (0 : ℝ) 1 = Ioc 0 θ ∪ Ioc θ 1 :=
      (Ioc_union_Ioc_eq_Ioc hθ_pos.le hθ_lt.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) θ) (Ioc θ 1) :=
      disjoint_left.mpr fun u hu1 hu2 ↦ hu1.2.not_gt hu2.1
    rw [hsplit_set, lintegral_union measurableSet_Ioc hdisj]
    have hcongr1 : ∀ u ∈ Ioc (0 : ℝ) θ,
        F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s (ω_B, u)) =
          F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x y (reflectedContMod W) s ω_B|) := by
      intro u hu
      congr 1; ext s
      rw [reflectedBrownianBridgeEndpoints_def, unreflectedMixedBridge_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hτ h, ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h]
    have hcongr2 : ∀ u ∈ Ioc θ 1,
        F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s (ω_B, u)) =
          F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x (-y) (reflectedContMod W) s ω_B|) := by
      intro u hu
      congr 1; ext s
      rw [reflectedBrownianBridgeEndpoints_def, unreflectedMixedBridge_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hτ h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hu.1.not_ge]
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr1,
      setLIntegral_congr_fun measurableSet_Ioc hcongr2,
      setLIntegral_const, setLIntegral_const, Real.volume_Ioc, Real.volume_Ioc, sub_zero,
      mul_comm _ (ENNReal.ofReal θ), mul_comm _ (ENNReal.ofReal (1 - θ))]
  simp_rw [Dinner]
  have hm_pos : Measurable (fun ω_B : Ω_B ↦
      F (fun s ↦ |pinnedBrownianBridge τ.toNNReal x y (reflectedContMod W) s ω_B|)) := by
    refine hF.comp (measurable_pi_iff.mpr fun s ↦ ?_)
    exact ((measurable_uncurry_pinnedBrownianBridge_reflectedContMod hW_meas).comp
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))) |>
      continuous_abs.measurable.comp
  rw [lintegral_add_left (hm_pos.const_mul _), lintegral_const_mul _ hm_pos,
    lintegral_const_mul']
  · rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hpR.le,
      ← ENNReal.ofReal_mul hpR.le, h1mθ]
    have hc1 : reflectedHeatKernel τ x y * θ = brownianHeatKernel τ (x - y) := by
      dsimp [θ]; exact mul_div_cancel₀ _ hpR.ne'
    have hc2 : reflectedHeatKernel τ x y *
        (brownianHeatKernel τ (x + y) / reflectedHeatKernel τ x y) =
        brownianHeatKernel τ (x + y) := mul_div_cancel₀ _ hpR.ne'
    rw [hc1, hc2]
  · exact ENNReal.ofReal_ne_top

private lemma pinnedBrownianBridge_endpoint_eq_add_min {Ω_B : Type*} {T : ℝ≥0} (hT : 0 < T)
    (x : ℝ) (X : ℝ≥0 → Ω_B → ℝ) (s : ℝ≥0) (ω_B : Ω_B) :
    pinnedBrownianBridge T x (x + X T ω_B) X s ω_B = x + X (min s T) ω_B := by
  rw [pinnedBrownianBridge_of_pos hT, brownianBridge_eq_min hT]
  ring

/-- **Spatial unconditioning of reflected Brownian bridges**: for `0 < τ` and any `x : ℝ`,
integrating `y ∈ (0, ∞)` against `ENNReal.ofReal (reflectedHeatKernel τ x y)` of the
`reflectedBridgeMeasure P_B` expectation of a measurable path functional `F` equals the `P_B`
expectation of `F` on `s ↦ if s ≤ τ.toNNReal then |x + W s ω_B| else |x + W τ.toNNReal ω_B|`. -/
theorem lintegral_Ioi_reflectedHeatKernel_mul_reflectedBrownianBridgeEndpoints
    {Ω_B : Type*} [MeasurableSpace Ω_B] {P_B : Measure Ω_B} {W : ℝ≥0 → Ω_B → ℝ}
    (hW : IsBrownianReal W P_B) (hW_meas : ∀ s : ℝ≥0, Measurable (W s))
    {τ : ℝ} (hτ : 0 < τ) (x : ℝ) {F : (ℝ≥0 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (reflectedHeatKernel τ x y) *
          ∫⁻ ω, F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s ω)
            ∂(reflectedBridgeMeasure P_B)) =
      ∫⁻ ω_B,
        F (fun s ↦ if s ≤ τ.toNNReal then |x + W s ω_B| else |x + W τ.toNNReal ω_B|) ∂P_B := by
  have := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let T : ℝ≥0 := τ.toNNReal
  have hT_coe : (T : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  have hT_pos : 0 < T := Real.toNNReal_pos.mpr hτ
  let W' := reflectedContMod W
  have hW' : IsBrownianReal W' P_B := hW.reflectedContMod
  have hW'_meas : ∀ s : ℝ≥0, Measurable (W' s) := measurable_reflectedContMod hW_meas
  let g : ℝ → ℝ≥0∞ := fun z ↦
    ∫⁻ ω_B, F (fun s ↦ |pinnedBrownianBridge T x z W' s ω_B|) ∂P_B
  have hg_meas : Measurable g := by
    have hm : Measurable (fun p : ℝ × Ω_B ↦
        F (fun s ↦ |pinnedBrownianBridge T x p.1 W' s p.2|)) := by
      refine hF.comp (measurable_pi_iff.mpr fun s ↦ ?_)
      exact ((measurable_uncurry_pinnedBrownianBridge_reflectedContMod hW_meas).comp
        (measurable_const.prodMk (measurable_const.prodMk
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))))) |>
        continuous_abs.measurable.comp
    exact hm.lintegral_prod_right'
  have hm_int : Measurable (fun y : ℝ ↦ ENNReal.ofReal (brownianHeatKernel τ (x - y)) * g y) :=
    ((measurable_uncurry_brownianHeatKernel.comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).ennreal_ofReal).mul hg_meas
  have hstep1 :
      (∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal (reflectedHeatKernel τ x y) *
            ∫⁻ ω, F (fun s ↦ reflectedBrownianBridgeEndpoints τ x y W s ω)
              ∂(reflectedBridgeMeasure P_B)) =
        (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (brownianHeatKernel τ (x - y)) * g y) +
          ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (brownianHeatKernel τ (x + y)) * g (-y) := by
    simp_rw [lintegral_reflectedBridgeMeasure_endpoints P_B hW_meas hτ x _ hF]
    exact lintegral_add_left hm_int _
  have hneg :
      (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (brownianHeatKernel τ (x + y)) * g (-y)) =
        ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (brownianHeatKernel τ (x - y)) * g y := by
    have hmp : MeasurePreserving Neg.neg (volume.restrict (Ioi (0 : ℝ)))
        (volume.restrict (Iio (0 : ℝ))) := by
      refine ⟨measurable_neg, ?_⟩
      ext s hs
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have hpre : Neg.neg ⁻¹' s ∩ Ioi (0 : ℝ) = Neg.neg ⁻¹' (s ∩ Iio (0 : ℝ)) := by
        ext z
        simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Iio]
        exact and_congr_right' neg_lt_zero.symm
      rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Iio),
        Measure.map_neg_eq_self]
    rw [← hmp.lintegral_comp hm_int]
    congr 1; ext y; simp [sub_eq_add_neg]
  have hunion : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ))ᶜ = ({0} : Set ℝ) := by
      ext z
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm (not_lt.mp fun hp ↦ h (Or.inr hp))
        (not_lt.mp fun hn ↦ h (Or.inl hn)), fun h ↦ by subst h; simp⟩
    rw [ae_eq_univ, hcompl, Real.volume_singleton]
  have hfull :
      (∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (brownianHeatKernel τ (x - y)) * g y) +
        (∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal (brownianHeatKernel τ (x - y)) * g y) =
        ∫⁻ z : ℝ, ENNReal.ofReal (brownianHeatKernel τ (x - z)) * g z := by
    rw [add_comm, ← lintegral_union measurableSet_Ioi
      (disjoint_left.mpr fun z (hz1 : z < 0) (hz2 : 0 < z) ↦ hz1.not_gt hz2),
      setLIntegral_congr hunion, Measure.restrict_univ]
  rw [hstep1, hneg, hfull]
  have hshift :
      (∫⁻ z : ℝ, ENNReal.ofReal (brownianHeatKernel τ (x - z)) * g z) =
        ∫⁻ w : ℝ, ENNReal.ofReal (gaussianPDFReal 0 T w) * g (x + w) := by
    rw [← (measurePreserving_add_left volume x).lintegral_comp_emb
      (measurableEmbedding_addLeft x)]
    refine lintegral_congr fun w ↦ ?_
    rw [show x - (x + w) = -w by ring, brownianHeatKernel_neg, ← hT_coe,
      brownianHeatKernel_eq_gaussianPDFReal hT_pos]
  rw [hshift]
  have hgauss :
      (∫⁻ w : ℝ, ENNReal.ofReal (gaussianPDFReal 0 T w) * g (x + w)) =
        ∫⁻ w : ℝ, g (x + w) ∂(gaussianReal 0 T) := by
    rw [gaussianReal_of_var_ne_zero 0 hT_pos.ne']
    exact (lintegral_withDensity_eq_lintegral_mul₀ (μ := volume)
      (measurable_gaussianPDF 0 T).aemeasurable
      (hg_meas.comp (measurable_const_add x)).aemeasurable).symm
  rw [hgauss]
  let Bpath : Ω_B → (ℝ≥0 → ℝ) := fun ω_B s ↦ brownianBridge T W' s ω_B
  have hBpath_meas : Measurable Bpath := by
    refine measurable_pi_iff.mpr fun s ↦ ?_
    simp_rw [Bpath, brownianBridge_def]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_const)
      ((hW'_meas s).sub (((hW'_meas T).const_mul _))) measurable_const
  let Φ : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞ := fun p ↦
    F (fun s ↦ |(1 - ((min s T : ℝ≥0) : ℝ) / (T : ℝ)) * x +
      (((min s T : ℝ≥0) : ℝ) / (T : ℝ)) * (x + p.2) + p.1 s|)
  have hΦ_meas : Measurable Φ := by
    refine hF.comp (measurable_pi_iff.mpr fun s ↦ ?_)
    exact (((measurable_const.add (measurable_const.mul (measurable_const.add measurable_snd))).add
      ((measurable_pi_apply s).comp measurable_fst))) |> continuous_abs.measurable.comp
  have hg_eq (w : ℝ) : g (x + w) = ∫⁻ ω_B, Φ (Bpath ω_B, w) ∂P_B := by
    dsimp [g, Φ, Bpath]
    refine lintegral_congr fun ω_B ↦ ?_
    congr 1; ext s
    rw [pinnedBrownianBridge_of_pos hT_pos]
  simp_rw [hg_eq]
  have hind := indepFun_brownianBridge_eval hW'.toIsPreBrownianReal hT_pos
  have hlaw_WT := hW'.toIsPreBrownianReal.hasLaw_eval T
  have hprod_eq : (P_B.map fun ω_B ↦ (Bpath ω_B, W' T ω_B)) =
      (P_B.map Bpath).prod (gaussianReal 0 T) := by
    rw [hind.map_prod_eq_prod_map_map hBpath_meas.aemeasurable (hW'_meas T).aemeasurable,
      hlaw_WT.map_eq]
  calc (∫⁻ w : ℝ, (∫⁻ ω_B, Φ (Bpath ω_B, w) ∂P_B) ∂(gaussianReal 0 T))
      = ∫⁻ w : ℝ, (∫⁻ γ, Φ (γ, w) ∂(P_B.map Bpath)) ∂(gaussianReal 0 T) := by
        refine lintegral_congr fun w ↦ ?_
        exact (lintegral_map (hΦ_meas.comp (measurable_id.prodMk measurable_const))
          hBpath_meas).symm
    _ = ∫⁻ p, Φ p ∂((P_B.map Bpath).prod (gaussianReal 0 T)) :=
        (lintegral_prod_symm Φ hΦ_meas.aemeasurable).symm
    _ = ∫⁻ ω_B, Φ (Bpath ω_B, W' T ω_B) ∂P_B := by
        rw [← hprod_eq, lintegral_map hΦ_meas (hBpath_meas.prodMk (hW'_meas T))]
    _ = ∫⁻ ω_B, F (fun s ↦ |x + W' (min s T) ω_B|) ∂P_B := by
        refine lintegral_congr fun ω_B ↦ ?_
        dsimp [Φ, Bpath]
        congr 1; ext s
        rw [← pinnedBrownianBridge_of_pos hT_pos, pinnedBrownianBridge_endpoint_eq_add_min hT_pos]
    _ = ∫⁻ ω_B, F (fun s ↦ if s ≤ T then |x + W s ω_B| else |x + W T ω_B|) ∂P_B := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_forall_reflectedContMod_eq hW] with ω_B hω
        congr 1; ext s
        dsimp only [W']
        by_cases hs : s ≤ T
        · rw [min_eq_left hs, ite_eq_left_iff.mpr fun h ↦ absurd hs h, hω s]
        · rw [min_eq_right (le_of_not_ge hs), ite_eq_right_iff.mpr fun h ↦ absurd h hs, hω T]

end SpatialUnconditioning

end ProbabilityTheory
