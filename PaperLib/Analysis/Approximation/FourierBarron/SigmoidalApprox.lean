module

public import PaperLib.Analysis.Approximation.FourierBarron.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import PaperLib.Analysis.Approximation.BarronRidge
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Sigmoidal Two-Layer Networks and Barron's $O(k^{-1})$ Approximation Theorem

Develops symmetric sigmoidal activations, two-layer neural networks, and Barron's
dimension-free $L^2(P)$ superposition approximation theorem on bounded sets $B \subset V$
containing $0$ in a finite-dimensional real inner product space $V$.

## Main declarations

* `FourierBarron.IsSigmoidal`, `FourierBarron.isSigmoidal_def`, `FourierBarron.isSigmoidal_iff`,
  `FourierBarron.isSigmoidal_tanh`.
* `FourierBarron.twoLayerNet`, `FourierBarron.twoLayerNet_def`, `FourierBarron.twoLayerNet_apply`,
  `FourierBarron.twoLayerNet_zero`, `FourierBarron.measurable_twoLayerNet`,
  `FourierBarron.continuous_twoLayerNet`, `FourierBarron.abs_twoLayerNet_le`.
* `FourierBarron.TwoLayerClass`, `FourierBarron.twoLayerClass_def`,
  `FourierBarron.mem_twoLayerClass_iff`, `FourierBarron.twoLayerClass_mono`.
* `FourierBarron.barron_sigmoidal_approx`,
  `FourierBarron.barron_sigmoidal_approx_mem_twoLayerClass`.
-/

noncomputable section

open MeasureTheory Set
open Filter (Tendsto atTop atBot)
open scoped Real RealInnerProductSpace Topology

namespace FourierBarron

section SigmoidalAndTwoLayer

/-- A measurable activation `φ : ℝ → ℝ` is symmetric sigmoidal if `|φ z| ≤ 1` for all `z`,
`φ(z) → -1` as `z → -∞`, and `φ(z) → 1` as `z → +∞`. -/
@[expose]
public def IsSigmoidal (φ : ℝ → ℝ) : Prop :=
  Measurable φ ∧ (∀ z : ℝ, |φ z| ≤ 1) ∧ Tendsto φ atBot (𝓝 (-1)) ∧ Tendsto φ atTop (𝓝 1)

/-- Definitional equation for `FourierBarron.IsSigmoidal`. -/
public theorem isSigmoidal_def (φ : ℝ → ℝ) : IsSigmoidal φ =
    (Measurable φ ∧ (∀ z : ℝ, |φ z| ≤ 1) ∧
      Tendsto φ atBot (𝓝 (-1)) ∧ Tendsto φ atTop (𝓝 1)) := rfl

/-- Equational characterization of `FourierBarron.IsSigmoidal`. -/
public theorem isSigmoidal_iff (φ : ℝ → ℝ) : IsSigmoidal φ ↔
    Measurable φ ∧ (∀ z : ℝ, |φ z| ≤ 1) ∧
      Tendsto φ atBot (𝓝 (-1)) ∧ Tendsto φ atTop (𝓝 1) := Iff.rfl

/-- The hyperbolic tangent `Real.tanh` is symmetric sigmoidal. -/
public theorem isSigmoidal_tanh : IsSigmoidal Real.tanh := by
  have hcont : Continuous Real.tanh := by
    rw [show Real.tanh = fun x : ℝ ↦ Real.sinh x / Real.cosh x from
      funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  have htop : Tendsto Real.tanh atTop (𝓝 1) := by
    have hEq : Real.tanh = fun x : ℝ ↦ (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
      ext x; rw [Real.tanh_eq]
      have hmul : Real.exp (-(2 * x)) = Real.exp (-x) * (Real.exp x)⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [hmul]; field_simp [(Real.exp_pos x).ne']
    rw [hEq]
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp <|
        Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
    simpa [Pi.div_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num)
  have hbot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
    rw [show Real.tanh = fun x : ℝ ↦ -Real.tanh (-x) by ext x; rw [Real.tanh_neg, neg_neg]]
    exact (htop.comp Filter.tendsto_neg_atBot_atTop).neg
  refine ⟨hcont.measurable, fun z ↦ abs_le.mpr ⟨?_, (Real.tanh_lt_one z).le⟩, hbot, htop⟩
  have h1 := Real.tanh_lt_one (-z); rw [Real.tanh_neg] at h1; linarith

variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A width-`k` two-layer neural network with activation `φ`, output bias `c₀`, output weights
`c`, input weight vectors `a`, and input biases `b`:
`twoLayerNet c₀ c a b φ x = c₀ + ∑ l : Fin k, c l * φ (⟪a l, x⟫ + b l)`. -/
def twoLayerNet {k : ℕ} (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ)
    (φ : ℝ → ℝ) (x : V) : ℝ :=
  c₀ + ∑ l : Fin k, c l * φ (⟪a l, x⟫ + b l)

/-- Definitional function equality for `FourierBarron.twoLayerNet`. -/
theorem twoLayerNet_def {k : ℕ} (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ)
    (φ : ℝ → ℝ) :
    twoLayerNet c₀ c a b φ = fun x : V ↦ c₀ + ∑ l : Fin k, c l * φ (⟪a l, x⟫ + b l) := rfl

/-- Pointwise evaluation formula for `FourierBarron.twoLayerNet`. -/
@[simp, grind =]
theorem twoLayerNet_apply {k : ℕ} (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ)
    (φ : ℝ → ℝ) (x : V) :
    twoLayerNet c₀ c a b φ x = c₀ + ∑ l : Fin k, c l * φ (⟪a l, x⟫ + b l) := rfl

/-- A width-`0` two-layer network is identically equal to its bias `c₀`. -/
theorem twoLayerNet_zero (c₀ : ℝ) (c : Fin 0 → ℝ) (a : Fin 0 → V) (b : Fin 0 → ℝ)
    (φ : ℝ → ℝ) (x : V) :
    twoLayerNet c₀ c a b φ x = c₀ := by
  simp [twoLayerNet_apply]

/-- Measurability of a two-layer network with measurable activation `φ`. -/
theorem measurable_twoLayerNet [MeasurableSpace V] [OpensMeasurableSpace V] {k : ℕ}
    (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ) {φ : ℝ → ℝ}
    (hφ : Measurable φ) :
    Measurable (twoLayerNet c₀ c a b φ) := by
  rw [twoLayerNet_def]
  exact measurable_const.add (Finset.measurable_sum Finset.univ fun l _ ↦
    measurable_const.mul
      (hφ.comp ((continuous_const.inner continuous_id).add continuous_const).measurable))

/-- Continuity of a two-layer network with continuous activation `φ`. -/
theorem continuous_twoLayerNet {k : ℕ} (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Continuous (twoLayerNet c₀ c a b φ) := by
  rw [twoLayerNet_def]; fun_prop

/-- Uniform amplitude bound for a two-layer network with unit-bounded activation `φ`. -/
theorem abs_twoLayerNet_le {k : ℕ} (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ)
    {φ : ℝ → ℝ} (hφ : ∀ z : ℝ, |φ z| ≤ 1) (x : V) :
    |twoLayerNet c₀ c a b φ x| ≤ |c₀| + ∑ l : Fin k, |c l| := by
  rw [twoLayerNet_apply]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hφ _) (abs_nonneg _)).trans_eq (mul_one _)

/-- The class of all width-`k` two-layer networks with activation `φ` on `V`. -/
def TwoLayerClass (φ : ℝ → ℝ) (k : ℕ) : Set (V → ℝ) :=
  {h | ∃ (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ), h = twoLayerNet c₀ c a b φ}

/-- Definitional equation for `FourierBarron.TwoLayerClass`. -/
theorem twoLayerClass_def (φ : ℝ → ℝ) (k : ℕ) :
    TwoLayerClass (V := V) φ k =
      {h | ∃ (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ),
        h = twoLayerNet c₀ c a b φ} := rfl

/-- Membership characterization for `FourierBarron.TwoLayerClass`. -/
@[simp, grind =]
theorem mem_twoLayerClass_iff (φ : ℝ → ℝ) (k : ℕ) (h : V → ℝ) :
    h ∈ TwoLayerClass (V := V) φ k ↔
      ∃ (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ),
        h = twoLayerNet c₀ c a b φ := Iff.rfl

/-- Monotonicity of `TwoLayerClass φ k` in the width parameter `k`. -/
theorem twoLayerClass_mono (φ : ℝ → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    TwoLayerClass (V := V) φ k₁ ⊆ TwoLayerClass (V := V) φ k₂ := by
  rintro h ⟨c₀, c, a, b, rfl⟩
  let c' : Fin k₂ → ℝ := fun l ↦ if hl : l.val < k₁ then c ⟨l.val, hl⟩ else 0
  let a' : Fin k₂ → V := fun l ↦ if hl : l.val < k₁ then a ⟨l.val, hl⟩ else 0
  let b' : Fin k₂ → ℝ := fun l ↦ if hl : l.val < k₁ then b ⟨l.val, hl⟩ else 0
  refine ⟨c₀, c', a', b', ?_⟩
  ext x; simp only [twoLayerNet_apply]; congr 1; symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin k₂ ↦ l.val < k₁)]
  have hzero : ∑ l ∈ Finset.univ.filter (fun l : Fin k₂ ↦ ¬ l.val < k₁),
      c' l * φ (⟪a' l, x⟫ + b' l) = 0 :=
    Finset.sum_eq_zero fun l hl ↦ by simp [c', (Finset.mem_filter.mp hl).2]
  rw [hzero, add_zero]; symm
  exact Finset.sum_nbij (Fin.castLE hk) (fun l _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
    (fun l hl ↦ ⟨⟨l.val, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
    (fun l _ ↦ by simp [c', a', b'])

end SigmoidalAndTwoLayer

section BarronSigmoidalProof

private abbrev unitHalfMeasure : Measure ℝ :=
  ((2 : ENNReal)⁻¹) • volume.restrict (Set.Ioc (-1 : ℝ) 1)

private lemma isProbabilityMeasure_unitHalfMeasure : IsProbabilityMeasure unitHalfMeasure := by
  refine ⟨?_⟩
  simp only [unitHalfMeasure, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc]
  norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma abs_integral_le_of_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ}
    (hm : AEStronglyMeasurable f μ) (hbd : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ| ≤ C := by
  have hint : Integrable (fun x ↦ ‖f x‖) μ :=
    (integrable_const C).mono' hm.norm (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]; exact hbd x)
  calc |∫ x, f x ∂μ| = ‖∫ x, f x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : α, C ∂μ := integral_mono hint (integrable_const C) fun x ↦ by
        rw [Real.norm_eq_abs]; exact hbd x
    _ = C := by simp [measureReal_def]

private lemma L2_norm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : Lp ℝ 2 μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [sq])

/-- Sharp elementary bound `1 - cos a ≤ (3 / 4) * a` for all `a ≥ 0`. -/
private lemma one_sub_cos_le_three_quarters_mul {a : ℝ} (ha : 0 ≤ a) :
    1 - Real.cos a ≤ (3 / 4 : ℝ) * a := by
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have hpi314 : (3.14 : ℝ) < π := Real.pi_gt_d2
  by_cases h1 : a ≤ 3 / 2
  · nlinarith [Real.one_sub_sq_div_two_le_cos (x := a)]
  push Not at h1
  by_cases h2 : a ≤ π / 2
  · linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩]
  push Not at h2
  by_cases h3 : a ≤ 2 * π / 3
  · have hlip := Real.abs_cos_sub_cos_le (π / 2) a
    rw [Real.cos_pi_div_two, zero_sub, abs_neg, abs_sub_comm] at hlip
    rw [abs_of_nonneg (by linarith : 0 ≤ a - π / 2)] at hlip
    linarith [(abs_le.mp hlip).1]
  push Not at h3
  by_cases h4 : a ≤ 8 / 3
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ -Real.cos s)
      (fun t _ ↦ by convert (Real.hasDerivAt_cos t).neg using 1; ring)
      (Real.continuous_sin.intervalIntegrable (2 * π / 3) a)
    have hsin_le : ∀ t ∈ Set.Icc (2 * π / 3) a, Real.sin t ≤ Real.sqrt 3 / 2 := fun t ht ↦ by
      rw [← Real.sin_pi_sub t, ← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [ht.2]) (by linarith [ht.1]) (by linarith [ht.1])
    have hint_le : ∫ t in (2 * π / 3)..a, Real.sin t ≤ (Real.sqrt 3 / 2) * (a - 2 * π / 3) :=
      (intervalIntegral.integral_mono_on h3.le (Real.continuous_sin.intervalIntegrable _ _)
        intervalIntegrable_const hsin_le).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    have hcos_val : Real.cos (2 * π / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrt3_ge : (1.72 : ℝ) ≤ Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
    nlinarith [hftc, hint_le, hcos_val]
  · push Not at h4; linarith [Real.neg_one_le_cos a]

/-- Exact one-dimensional sign-integral representation on `[-1, 1]`. -/
private lemma trig_sign_integral_identity {C a u v z : ℝ} (ha : 0 < a)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    (C / a) * (u * (Real.cos (a * z) - 1) - v * Real.sin (a * z)) -
      (C / a) * u * (Real.cos a - 1) =
    ∫ t : ℝ, C * (-u * Real.sin (a * t) - v * Real.cos (a * t)) *
      (if t < z then (1 : ℝ) else -1) ∂unitHalfMeasure := by
  let f : ℝ → ℝ := fun t ↦ (C / a) * (u * (Real.cos (a * t) - 1) - v * Real.sin (a * t))
  let df : ℝ → ℝ := fun t ↦ C * (-u * Real.sin (a * t) - v * Real.cos (a * t))
  have hderiv : ∀ t : ℝ, HasDerivAt f (df t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    have hcos := ((Real.hasDerivAt_cos (a * t)).comp t hlin).sub_const 1
    have hsin := (Real.hasDerivAt_sin (a * t)).comp t hlin
    have hcomb := ((hcos.const_mul u).sub (hsin.const_mul v)).const_mul (C / a)
    exact (show (C / a) * (u * (-Real.sin (a * t) * a) - v * (Real.cos (a * t) * a)) = df t by
      dsimp [df]; field_simp [ha.ne']) ▸ hcomb
  have hcont_df : Continuous df := by fun_prop
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := z)
    (fun t _ ↦ hderiv t) (hcont_df.intervalIntegrable _ _)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z) (b := (1 : ℝ))
    (fun t _ ↦ hderiv t) (hcont_df.intervalIntegrable _ _)
  have hmid : (f 1 + f (-1)) / 2 = (C / a) * u * (Real.cos a - 1) := by
    dsimp [f]; rw [mul_one, mul_neg, mul_one, Real.cos_neg, Real.sin_neg]; ring
  let g : ℝ → ℝ := fun t ↦ df t * (if t < z then (1 : ℝ) else -1)
  have hmeas_g : Measurable g :=
    hcont_df.measurable.mul (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)
  have hint_on : ∀ s : Set ℝ, volume s < ⊤ → IntegrableOn g s volume := fun s hs ↦ by
    have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
    refine (integrable_const (|C| * (|u| + |v|))).mono' hmeas_g.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [g, df]; rw [abs_mul, abs_mul]
    rw [show |(if t < z then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
    have h1 : |-u * Real.sin (a * t)| ≤ |u| := by
      rw [abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)).trans_eq
        (mul_one _)
    have h2 : |v * Real.cos (a * t)| ≤ |v| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq
        (mul_one _)
    linarith [abs_sub (-u * Real.sin (a * t)) (v * Real.cos (a * t))]
  have hleft : ∫ t in Set.Ioc (-1 : ℝ) z, g t = ∫ t in (-1 : ℝ)..z, df t := by
    rw [intervalIntegral.integral_of_le hz.1]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ z := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht hmem; simp [g, lt_of_le_of_ne hmem.2 ht]
  have hright : ∫ t in Set.Ioc z 1, g t = -∫ t in z..(1 : ℝ), df t := by
    rw [intervalIntegral.integral_of_le hz.2, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc fun t hmem ↦ by simp [g, not_lt.mpr hmem.1.le]
  have hset : ∫ t in Set.Ioc (-1 : ℝ) 1, g t =
      (∫ t in (-1 : ℝ)..z, df t) - ∫ t in z..(1 : ℝ), df t := by
    rw [(Set.Ioc_union_Ioc_eq_Ioc hz.1 hz.2).symm,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_on _ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
        (hint_on _ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)),
      hleft, hright, sub_eq_add_neg]
  change f z - (C / a) * u * (Real.cos a - 1) = ∫ t : ℝ, g t ∂unitHalfMeasure
  rw [unitHalfMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, hset, hftc1, hftc2]
  linarith [hmid]

/-- Polar decomposition of a complex Barron representing measure into unit-bounded real
trigonometric densities `u, v : V → ℝ` with `u ω ^ 2 + v ω ^ 2 ≤ 1`. -/
private lemma polar_barron_rep
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    {B : Set V} (h0 : (0 : V) ∈ B) (hBdd : Bornology.IsBounded B)
    {h : V → ℝ} {μ : ComplexMeasure V} (hμ : IsBarronMeasure B h μ) :
    ∃ (u v : V → ℝ), Measurable u ∧ Measurable v ∧
      (∀ ω : V, u ω ^ 2 + v ω ^ 2 ≤ 1) ∧
      ∀ x ∈ B, h x - h 0 =
        ∫ ω : V, (u ω * (Real.cos ⟪ω, x⟫ - 1) - v ω * Real.sin ⟪ω, x⟫) ∂μ.variation := by
  let θ₀ : V → ℂ := VectorMeasure.scalarRNDeriv μ μ.variation
  have hθ₀_meas := VectorMeasure.measurable_scalarRNDeriv μ μ.variation
  have hθ₀_int := VectorMeasure.integrable_scalarRNDeriv μ μ.variation
  have hθ₀_eq := VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation
    Measure.AbsolutelyContinuous.rfl
  let θ : V → ℂ := fun ω ↦ if ‖θ₀ ω‖ ≤ 1 then θ₀ ω else 0
  have hθ_meas : Measurable θ :=
    Measurable.ite (measurableSet_le hθ₀_meas.norm measurable_const) hθ₀_meas measurable_const
  have hθ_bound : ∀ ω : V, ‖θ ω‖ ≤ 1 := fun ω ↦ by
    dsimp [θ]; split_ifs with hle
    · exact hle
    · simp
  have hθ_ae : θ =ᵐ[μ.variation] θ₀ := by
    filter_upwards [VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with ω hω
    dsimp [θ]; rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hω.le)]
  refine ⟨fun ω ↦ (θ ω).re, fun ω ↦ (θ ω).im,
    Complex.continuous_re.measurable.comp hθ_meas,
    Complex.continuous_im.measurable.comp hθ_meas, fun ω ↦ ?_, fun x hx ↦ ?_⟩
  · have hsq : (θ ω).re ^ 2 + (θ ω).im ^ 2 = ‖θ ω‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hsq]; exact (pow_le_pow_left₀ (norm_nonneg _) (hθ_bound ω) 2).trans (by norm_num)
  · have hrep := hμ.2 x hx
    rw [← hθ₀_eq, VectorMeasure.integral_mul_withDensityᵥ hθ₀_int] at hrep
    have hae_int : (fun ω : V ↦ (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * θ₀ ω)
        =ᵐ[μ.variation] fun ω : V ↦ (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * θ ω := by
      filter_upwards [hθ_ae] with ω hω; rw [hω]
    rw [integral_congr_ae hae_int] at hrep
    have hint_prod : Integrable
        (fun ω : V ↦ (Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * θ ω) μ.variation := by
      have hm_exp : Measurable fun ω : V ↦ Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1 :=
        (by fun_prop : Continuous fun ω : V ↦
          Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1).measurable
      refine (integrable_domainNorm_of_isBarronMeasure ⟨0, h0⟩ hBdd hμ).mono'
        (hm_exp.mul hθ_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      exact (mul_le_mul (norm_cexp_mul_I_sub_one_le _) (hθ_bound ω) (norm_nonneg _)
        (abs_nonneg _)).trans <| (mul_one _).trans_le (abs_inner_le_domainNorm hBdd ω hx)
    have hre := congrArg Complex.re hrep
    rw [Complex.ofReal_re, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint_prod] at hre
    rw [hre]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring

private def ridgeFun {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : ℝ) (φ : ℝ → ℝ) (γ : ℝ) (a' : V) (b' : ℝ) (x : V) : ℝ :=
  γ * C * φ (⟪a', x⟫ + b')

private lemma abs_ridgeFun_le {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {C : ℝ} (hC : 0 < C) {φ : ℝ → ℝ} (hφ : IsSigmoidal φ) {γ : ℝ} (hγ : |γ| ≤ 1)
    (a' : V) (b' : ℝ) (x : V) :
    |ridgeFun C φ γ a' b' x| ≤ C := by
  dsimp [ridgeFun]; rw [abs_mul, abs_mul, abs_of_pos hC]
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hγ hC.le) (hφ.2.1 _) (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma memLp_ridgeFun {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure V) [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : IsSigmoidal φ) {C : ℝ} (hC : 0 < C) (γ : ℝ) (hγ : |γ| ≤ 1)
    (a' : V) (b' : ℝ) : MemLp (ridgeFun C φ γ a' b') 2 P :=
  MemLp.of_bound (Measurable.aestronglyMeasurable <| measurable_const.mul <|
    hφ.1.comp ((continuous_const.inner continuous_id).add continuous_const).measurable) C
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_ridgeFun_le hC hφ hγ a' b' x)

private def ridgeDict {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (P : Measure V) [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : IsSigmoidal φ) {C : ℝ} (hC : 0 < C) : Set (Lp ℝ 2 P) :=
  {g | ∃ (γ : ℝ) (a' : V) (b' : ℝ) (hγ : γ = 1 ∨ γ = -1),
    g = (memLp_ridgeFun P hφ hC γ (by rcases hγ with rfl | rfl <;> norm_num) a' b').toLp
      (ridgeFun C φ γ a' b')}

private lemma norm_le_of_mem_ridgeDict {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {P : Measure V} [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : IsSigmoidal φ) {C : ℝ} (hC : 0 < C) {g : Lp ℝ 2 P}
    (hg : g ∈ ridgeDict P hφ hC) :
    ‖g‖ ≤ C := by
  obtain ⟨γ, a', b', hγ, rfl⟩ := hg
  have hγ1 : |γ| ≤ 1 := by rcases hγ with rfl | rfl <;> norm_num
  set rLp := (memLp_ridgeFun P hφ hC γ hγ1 a' b').toLp (ridgeFun C φ γ a' b')
  have hsq : ‖rLp‖ ^ 2 ≤ C ^ 2 := by
    rw [L2_norm_sq_eq, integral_congr_ae (by
      filter_upwards [(memLp_ridgeFun P hφ hC γ hγ1 a' b').coeFn_toLp] with x hx; rw [hx])]
    exact (integral_mono (memLp_ridgeFun P hφ hC γ hγ1 a' b').integrable_sq
      (integrable_const (C ^ 2)) fun x ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_ridgeFun_le hC hφ hγ1 a' b' x) 2).trans_eq
      (by simp [measureReal_def])
  nlinarith [norm_nonneg rLp]

/-- Hahn–Banach + scalar Fubini closure membership: any probability mixture of bounded
sigmoidal ridge units lies in the `L²(P)` closure of the convex hull of `ridgeDict P hφ hC`. -/
private lemma mem_closure_convexHull_ridge_of_mix
    {V Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
    {P : Measure V} [IsProbabilityMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {φ : ℝ → ℝ} (hφ : IsSigmoidal φ) {C : ℝ} (hC : 0 < C)
    {a_fn : Ω → V} {b_fn w_fn : Ω → ℝ}
    (ha_meas : Measurable a_fn) (hb_meas : Measurable b_fn) (hw_meas : Measurable w_fn)
    (hw_bd : ∀ p : Ω, |w_fn p| ≤ C) :
    let u_fn : V → ℝ := fun x ↦ ∫ p : Ω, w_fn p * φ (⟪a_fn p, x⟫ + b_fn p) ∂Q
    ∃ hu : MemLp u_fn 2 P, hu.toLp u_fn ∈ closure (convexHull ℝ (ridgeDict P hφ hC)) := by
  intro u_fn
  let K : V × Ω → ℝ := fun xp ↦ w_fn xp.2 * φ (⟪a_fn xp.2, xp.1⟫ + b_fn xp.2)
  have hK_meas : Measurable K :=
    (hw_meas.comp measurable_snd).mul (hφ.1.comp
      ((continuous_inner.measurable.comp
        ((ha_meas.comp measurable_snd).prodMk measurable_fst)).add (hb_meas.comp measurable_snd)))
  have hK_bd : ∀ xp : V × Ω, |K xp| ≤ C := fun xp ↦ by
    dsimp [K]; rw [abs_mul]
    exact (mul_le_mul (hw_bd xp.2) (hφ.2.1 _) (abs_nonneg _) hC.le).trans_eq (mul_one C)
  have hu : MemLp u_fn 2 P :=
    MemLp.of_bound hK_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_integral_le_of_bound Q
          (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          fun p ↦ hK_bd (x, p))
  refine ⟨hu, ?_⟩
  by_contra hnot
  obtain ⟨ℓ, u_sep, hlt_x, hgt_t⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (ridgeDict P hφ hC)).closure isClosed_closure hnot
  let v : Lp ℝ 2 P := -((InnerProductSpace.toDual ℝ (Lp ℝ 2 P)).symm ℓ)
  let r : ℝ := -u_sep
  have hv_apply : ∀ w : Lp ℝ 2 P, ⟪v, w⟫ = -ℓ w := fun w ↦ by
    dsimp [v]; rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
  have hr_lt : r < ⟪v, hu.toLp u_fn⟫ := by rw [hv_apply]; dsimp [r]; linarith
  have hG_lt : ∀ g ∈ ridgeDict P hφ hC, ⟪v, g⟫ < r := fun g hg ↦ by
    rw [hv_apply]; dsimp [r]
    linarith [hgt_t g (subset_closure (subset_convexHull ℝ (ridgeDict P hφ hC) hg))]
  have hv_int : Integrable (fun x : V ↦ v x) P := (Lp.memLp v).integrable one_le_two
  have hprod_int : Integrable (Function.uncurry fun x p ↦ K (x, p) * v x) (P.prod Q) := by
    refine (by simpa [mul_one] using
      (hv_int.norm.const_mul C).mul_prod (integrable_const (1 : ℝ) (μ := Q)) :
        Integrable (fun xp : V × Ω ↦ C * ‖v xp.1‖) (P.prod Q)).mono'
      (hK_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v).comp_fst)
      (Filter.Eventually.of_forall fun xp ↦ ?_)
    change ‖K xp * v xp.1‖ ≤ C * ‖v xp.1‖
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK_bd xp) (norm_nonneg _)
  have hinner_eq : ⟪v, hu.toLp u_fn⟫ = ∫ p : Ω, (∫ x : V, K (x, p) * v x ∂P) ∂Q := by
    rw [L2.inner_def]
    have hae : (fun x : V ↦ ⟪v x, (hu.toLp u_fn) x⟫) =ᵐ[P] fun x : V ↦ u_fn x * v x := by
      filter_upwards [hu.coeFn_toLp] with x hx; rw [hx]; simp
    rw [integral_congr_ae hae,
      show (fun x : V ↦ u_fn x * v x) = fun x : V ↦ ∫ p : Ω, K (x, p) * v x ∂Q by
        ext x; dsimp [u_fn]; rw [integral_mul_const]]
    exact integral_integral_swap hprod_int
  have hridge_int : ∀ (γ : ℝ), |γ| ≤ 1 → ∀ p : Ω,
      Integrable (fun x : V ↦ ridgeFun C φ γ (a_fn p) (b_fn p) x * v x) P := fun γ hγ p ↦ by
    refine (hv_int.norm.const_mul C).mono'
      ((measurable_const.mul (hφ.1.comp
        ((continuous_const.inner continuous_id).add continuous_const).measurable))
        |>.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (abs_ridgeFun_le hC hφ hγ (a_fn p) (b_fn p) x) (norm_nonneg _)
  have hridge_inner : ∀ (γ : ℝ) (hγ : |γ| ≤ 1) (p : Ω),
      ∫ x : V, ridgeFun C φ γ (a_fn p) (b_fn p) x * v x ∂P =
        ⟪v, (memLp_ridgeFun P hφ hC γ hγ (a_fn p) (b_fn p)).toLp
          (ridgeFun C φ γ (a_fn p) (b_fn p))⟫ := fun γ hγ p ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_ridgeFun P hφ hC γ hγ (a_fn p) (b_fn p)).coeFn_toLp] with x hx
    rw [hx]; simp
  have hpt_le : ∀ p : Ω, ∫ x : V, K (x, p) * v x ∂P ≤ r := fun p ↦ by
    let wp : ℝ := (C + w_fn p) / (2 * C)
    let wm : ℝ := (C - w_fn p) / (2 * C)
    have hwp_nn : 0 ≤ wp := div_nonneg (by linarith [(abs_le.mp (hw_bd p)).1]) (by positivity)
    have hwm_nn : 0 ≤ wm := div_nonneg (by linarith [(abs_le.mp (hw_bd p)).2]) (by positivity)
    have hsum_w : wp + wm = 1 := by dsimp [wp, wm]; field_simp [hC.ne']; ring
    have hw_comb : w_fn p = wp * C + wm * (-C) := by dsimp [wp, wm]; field_simp [hC.ne']; ring
    have hK_eq : (fun x : V ↦ K (x, p) * v x) = fun x : V ↦
        wp * (ridgeFun C φ 1 (a_fn p) (b_fn p) x * v x) +
          wm * (ridgeFun C φ (-1) (a_fn p) (b_fn p) x * v x) := by
      ext x; dsimp [K, ridgeFun]; rw [hw_comb]; ring
    rw [hK_eq,
      integral_add ((hridge_int 1 (by norm_num) p).const_mul wp)
        ((hridge_int (-1) (by norm_num) p).const_mul wm),
      integral_const_mul, integral_const_mul,
      hridge_inner 1 (by norm_num) p, hridge_inner (-1) (by norm_num) p]
    have h1 := (hG_lt _ ⟨1, a_fn p, b_fn p, Or.inl rfl, rfl⟩).le
    have h2 := (hG_lt _ ⟨-1, a_fn p, b_fn p, Or.inr rfl, rfl⟩).le
    calc wp * _ + wm * _ ≤ wp * r + wm * r :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hwp_nn) (mul_le_mul_of_nonneg_left h2 hwm_nn)
      _ = r := by rw [← add_mul, hsum_w, one_mul]
  have hle_r : ⟪v, hu.toLp u_fn⟫ ≤ r := by
    rw [hinner_eq]
    exact (integral_mono hprod_int.integral_prod_right (integrable_const r) hpt_le).trans_eq
      (by simp [measureReal_def])
  linarith

private lemma coeFn_finset_sum_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (g : ι → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, g i) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx; simpa using hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hadd hsum
    simp only [Pi.add_apply] at hadd; rw [hadd, hsum, Finset.sum_insert ha]

/-- **Barron's $O(k^{-1})$ sigmoidal superposition approximation theorem**: for any function
`h ∈ Γ_B` on a bounded set `B ⊆ V` containing `0`, any Borel probability measure `P` supported
on `B`, any symmetric sigmoidal activation `φ`, and any width `k > 0`, there exists a width-`k`
two-layer network approximating `h` in `L²(P)` with error at most `(2 * barronConst B h)^2 / k`
and coefficient bounds `|c₀| ≤ |h 0| + barronConst B h` and `∑ l, |c l| ≤ barronConst B h`. -/
theorem barron_sigmoidal_approx
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {B : Set V} (h0 : (0 : V) ∈ B) (hBdd : Bornology.IsBounded B)
    {h : V → ℝ} (hm : MemBarronOn B h)
    {P : Measure V} [IsProbabilityMeasure P] (hP : P Bᶜ = 0)
    {φ : ℝ → ℝ} (hφ : IsSigmoidal φ)
    {k : ℕ} (hk : 0 < k) :
    ∃ (c₀ : ℝ) (c : Fin k → ℝ) (a : Fin k → V) (b : Fin k → ℝ),
      ∫ x : V, (twoLayerNet c₀ c a b φ x - h x) ^ 2 ∂P ≤
        (2 * barronConst B h) ^ 2 / (k : ℝ) ∧
      |c₀| ≤ |h 0| + barronConst B h ∧
      ∑ l : Fin k, |c l| ≤ barronConst B h := by
  have hB : B.Nonempty := ⟨0, h0⟩
  have hP_mem : ∀ᵐ x ∂P, x ∈ B := ae_iff.mpr hP
  rcases eq_or_lt_of_le (barronConst_nonneg hB hBdd h) with hCh0 | hCh_pos
  · have hCh0' : barronConst B h = 0 := hCh0.symm
    refine ⟨h 0, 0, 0, 0, ?_, by rw [hCh0', add_zero], by simp [hCh0']⟩
    have hae : (fun x : V ↦ (twoLayerNet (h 0) (0 : Fin k → ℝ) 0 0 φ x - h x) ^ 2)
        =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hP_mem] with x hx
      simp [twoLayerNet_apply, eq_at_zero_of_barronConst_eq_zero hB hBdd hm hCh0' hx]
    rw [integral_congr_ae hae, integral_zero, hCh0']; norm_num
  · set C_h : ℝ := barronConst B h
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hsqrt_k_ge_one : 1 ≤ Real.sqrt (k : ℝ) := by
      simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hk : (1 : ℝ) ≤ (k : ℝ))
    let ε : ℝ := C_h / (3 * Real.sqrt (k : ℝ))
    have hε_pos : 0 < ε := by positivity
    -- Step 1: Choose a near-optimal representing measure `μ` and polar-decompose it.
    obtain ⟨C, ⟨μ, hμ, rfl⟩, hC_lt⟩ := exists_lt_of_csInf_lt
      (by obtain ⟨μ₀, hμ₀⟩ := hm; exact ⟨_, μ₀, hμ₀, rfl⟩)
      (show barronConst B h < C_h + ε by dsimp [C_h]; linarith)
    set C : ℝ := ∫ ω : V, domainNorm B ω ∂μ.variation
    have hCh_le_C : C_h ≤ C := barronConst_le_of_isBarronMeasure hB hBdd hμ
    have hC_pos : 0 < C := lt_of_lt_of_le hCh_pos hCh_le_C
    have hC_sub_le : C - C_h ≤ ε := by linarith
    have hC_le_four_thirds : C ≤ (4 / 3 : ℝ) * C_h := by
      linarith [div_le_div_of_nonneg_left hCh_pos.le (by norm_num : (0 : ℝ) < 3)
        (by linarith : (3 : ℝ) ≤ 3 * Real.sqrt (k : ℝ))]
    obtain ⟨u, v, hu_meas, hv_meas, huv_sq, hpol⟩ := polar_barron_rep h0 hBdd hμ
    -- Step 2: Probability measure `Λ` with density `domainNorm B / C` and shift `c₀`.
    have hdom_int := integrable_domainNorm_of_isBarronMeasure hB hBdd hμ
    have hdom_meas : Measurable (domainNorm B) := (continuous_domainNorm hBdd).measurable
    let ρ : V → ENNReal := fun ω ↦ ENNReal.ofReal (domainNorm B ω / C)
    have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp (hdom_meas.div_const C)
    let Λ : Measure V := μ.variation.withDensity ρ
    have hΛ_prob : IsProbabilityMeasure Λ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hdom_int.div_const C)
          (Filter.Eventually.of_forall fun ω ↦
            div_nonneg (domainNorm_nonneg hB hBdd ω) hC_pos.le),
        integral_div, div_self hC_pos.ne', ENNReal.ofReal_one]⟩
    have hΛ_pos_ae : ∀ᵐ ω ∂Λ, 0 < domainNorm B ω := by
      rw [ae_iff, show {ω : V | ¬ 0 < domainNorm B ω} = {ω : V | domainNorm B ω = 0} by
        ext ω; simp only [Set.mem_ofPred_eq, not_lt]
        exact ⟨fun hle ↦ le_antisymm hle (domainNorm_nonneg hB hBdd ω), le_of_eq⟩]
      have hms : MeasurableSet {ω : V | domainNorm B ω = 0} :=
        measurableSet_eq_fun hdom_meas measurable_const
      rw [withDensity_apply _ hms, setLIntegral_congr_fun hms (g := fun _ ↦ (0 : ENNReal))
        fun ω hω ↦ by simp [ρ, Set.mem_ofPred_eq.mp hω], lintegral_zero]
    have hΛ_integral : ∀ F : V → ℝ,
        ∫ ω : V, F ω ∂Λ = ∫ ω : V, (domainNorm B ω / C) * F ω ∂μ.variation := fun F ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp [ρ, ENNReal.toReal_ofReal (div_nonneg (domainNorm_nonneg hB hBdd ω) hC_pos.le)]
    let c0_fn : V → ℝ := fun ω ↦ (C / domainNorm B ω) * u ω * (Real.cos (domainNorm B ω) - 1)
    have hc0_meas : Measurable c0_fn :=
      ((measurable_const.div hdom_meas).mul hu_meas).mul
        ((Real.continuous_cos.measurable.comp hdom_meas).sub measurable_const)
    have hc0_bd : ∀ ω : V, |c0_fn ω| ≤ (3 / 4 : ℝ) * C := fun ω ↦ by
      dsimp [c0_fn]; have ha_nn := domainNorm_nonneg hB hBdd ω
      rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
      · rw [← ha0, div_zero, zero_mul, zero_mul, abs_zero]; positivity
      · have hu_le : |u ω| ≤ 1 := by
          nlinarith [huv_sq ω, sq_nonneg (v ω), sq_abs (u ω), abs_nonneg (u ω)]
        have hcos_le : |Real.cos (domainNorm B ω) - 1| ≤ (3 / 4 : ℝ) * domainNorm B ω := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.cos_le_one (domainNorm B ω)])]
          exact one_sub_cos_le_three_quarters_mul ha_nn
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hC_pos ha_pos)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hu_le (div_pos hC_pos ha_pos).le)
          hcos_le (abs_nonneg _) (by positivity)).trans_eq (by field_simp [ha_pos.ne'])
    have hc0_int : Integrable c0_fn Λ :=
      (integrable_const ((3 / 4 : ℝ) * C)).mono' hc0_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hc0_bd ω)
    let c₀ : ℝ := h 0 + ∫ ω : V, c0_fn ω ∂Λ
    have hc₀_bound : |c₀| ≤ |h 0| + C_h := by
      have hint_abs := abs_integral_le_of_bound Λ hc0_meas.aestronglyMeasurable hc0_bd
      linarith [abs_add_le (h 0) (∫ ω : V, c0_fn ω ∂Λ), hC_le_four_thirds]
    -- Step 3: Product probability measure `Q` and exact sign-kernel representation of `h - c₀`.
    have hν_prob : IsProbabilityMeasure unitHalfMeasure := isProbabilityMeasure_unitHalfMeasure
    let Q : Measure (V × ℝ) := Λ.prod unitHalfMeasure
    have hQ_prob : IsProbabilityMeasure Q := inferInstance
    let df : V × ℝ → ℝ := fun p ↦
      C * (-u p.1 * Real.sin (domainNorm B p.1 * p.2) - v p.1 * Real.cos (domainNorm B p.1 * p.2))
    have hdf_meas : Measurable df := by
      have harg := (hdom_meas.comp measurable_fst).mul measurable_snd
      exact measurable_const.mul
        (((hu_meas.comp measurable_fst).neg.mul (Real.continuous_sin.measurable.comp harg)).sub
          ((hv_meas.comp measurable_fst).mul (Real.continuous_cos.measurable.comp harg)))
    have hdf_bd : ∀ p : V × ℝ, |df p| ≤ C := fun p ↦ by
      dsimp [df]; rw [abs_mul, abs_of_pos hC_pos]
      set s := -u p.1 * Real.sin (domainNorm B p.1 * p.2) -
        v p.1 * Real.cos (domainNorm B p.1 * p.2)
      have habs : |s| ≤ 1 := by
        have hcs : s ^ 2 ≤ 1 := by
          nlinarith [huv_sq p.1, Real.sin_sq_add_cos_sq (domainNorm B p.1 * p.2),
            sq_nonneg (u p.1 * Real.cos (domainNorm B p.1 * p.2) -
              v p.1 * Real.sin (domainNorm B p.1 * p.2))]
        nlinarith [sq_abs s, abs_nonneg s]
      exact (mul_le_mul_of_nonneg_left habs hC_pos.le).trans_eq (mul_one C)
    let sgnKernel : V × (V × ℝ) → ℝ := fun xp ↦
      df xp.2 * (if xp.2.2 < ⟪xp.2.1, xp.1⟫ / domainNorm B xp.2.1 then (1 : ℝ) else -1)
    have hsgn_meas : Measurable sgnKernel :=
      (hdf_meas.comp measurable_snd).mul (Measurable.ite
        (measurableSet_lt (measurable_snd.comp measurable_snd)
          ((continuous_inner.measurable.comp
            ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).div
            (hdom_meas.comp (measurable_fst.comp measurable_snd))))
        measurable_const measurable_const)
    have hsgn_bd : ∀ xp : V × (V × ℝ), |sgnKernel xp| ≤ C := fun xp ↦ by
      dsimp [sgnKernel]; rw [abs_mul]
      rw [show |(if xp.2.2 < ⟪xp.2.1, xp.1⟫ / domainNorm B xp.2.1 then (1 : ℝ) else -1)| = 1 by
        split_ifs <;> norm_num, mul_one]
      exact hdf_bd xp.2
    let h_rep : V → ℝ := fun x ↦ ∫ p : V × ℝ, sgnKernel (x, p) ∂Q
    have hh_rep_sm : StronglyMeasurable h_rep := hsgn_meas.stronglyMeasurable.integral_prod_right'
    have hh_rep_bd : ∀ x : V, |h_rep x| ≤ C := fun x ↦
      abs_integral_le_of_bound Q
        (hsgn_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        fun p ↦ hsgn_bd (x, p)
    have hh_eq_rep : ∀ x ∈ B, h x - c₀ = h_rep x := fun x hx ↦ by
      have hint_x : Integrable (fun p : V × ℝ ↦ sgnKernel (x, p)) Q :=
        (integrable_const C).mono'
          (hsgn_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hsgn_bd (x, p))
      let f_x : V → ℝ := fun ω ↦
        (C / domainNorm B ω) * (u ω * (Real.cos ⟪ω, x⟫ - 1) - v ω * Real.sin ⟪ω, x⟫)
      have hf_x_meas : Measurable f_x :=
        (measurable_const.div hdom_meas).mul
          ((hu_meas.mul ((Real.continuous_cos.measurable.comp
              (continuous_id.inner continuous_const).measurable).sub measurable_const)).sub
            (hv_meas.mul (Real.continuous_sin.measurable.comp
              (continuous_id.inner continuous_const).measurable)))
      have hf_x_bd : ∀ ω : V, |f_x ω| ≤ C := fun ω ↦ by
        dsimp [f_x]
        rcases eq_or_lt_of_le (domainNorm_nonneg hB hBdd ω) with ha0 | ha_pos
        · rw [← ha0, div_zero, zero_mul, abs_zero]; exact hC_pos.le
        · let z : ℂ := ⟨u ω, v ω⟩
          have hz_norm : ‖z‖ ≤ 1 := by
            have hsq : ‖z‖ ^ 2 = u ω ^ 2 + v ω ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            nlinarith [huv_sq ω, norm_nonneg z]
          have htrig_le : |u ω * (Real.cos ⟪ω, x⟫ - 1) - v ω * Real.sin ⟪ω, x⟫| ≤
              domainNorm B ω := by
            rw [show u ω * (Real.cos ⟪ω, x⟫ - 1) - v ω * Real.sin ⟪ω, x⟫ =
                ((Complex.exp ((⟪ω, x⟫ : ℂ) * Complex.I) - 1) * z).re by
              simp only [z, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
                Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_re,
                Complex.exp_ofReal_mul_I_im]
              ring]
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul]
            exact (mul_le_mul (norm_cexp_mul_I_sub_one_le _) hz_norm (norm_nonneg _)
              (abs_nonneg _)).trans <| (mul_one _).trans_le (abs_inner_le_domainNorm hBdd ω hx)
          rw [abs_mul, abs_of_pos (div_pos hC_pos ha_pos)]
          exact (mul_le_mul_of_nonneg_left htrig_le (div_pos hC_pos ha_pos).le).trans_eq
            (div_mul_cancel₀ C ha_pos.ne')
      have hf_x_int : Integrable f_x Λ :=
        (integrable_const C).mono' hf_x_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_x_bd ω)
      have hae_inner : (fun ω : V ↦ ∫ t : ℝ, sgnKernel (x, (ω, t)) ∂unitHalfMeasure) =ᵐ[Λ]
          fun ω : V ↦ f_x ω - c0_fn ω := by
        filter_upwards [hΛ_pos_ae] with ω ha_pos
        have hz : ⟪ω, x⟫ / domainNorm B ω ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos ha_pos, div_le_one ha_pos]
          exact abs_inner_le_domainNorm hBdd ω hx
        have hid := trig_sign_integral_identity (C := C) (a := domainNorm B ω)
          (u := u ω) (v := v ω) ha_pos hz
        rw [mul_div_cancel₀ _ ha_pos.ne'] at hid; exact hid.symm
      rw [show h_rep x = ∫ p : V × ℝ, sgnKernel (x, p) ∂Q from rfl,
        integral_prod (fun p : V × ℝ ↦ sgnKernel (x, p)) hint_x,
        integral_congr_ae hae_inner, integral_sub hf_x_int hc0_int]
      have hfx_eq : ∫ ω : V, f_x ω ∂Λ = h x - h 0 := by
        rw [hΛ_integral f_x, hpol x hx]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp [f_x]
        rcases eq_or_lt_of_le (domainNorm_nonneg hB hBdd ω) with ha0 | ha_pos
        · have hzero_in : ⟪ω, x⟫ = 0 :=
            abs_eq_zero.mp (le_antisymm (ha0 ▸ abs_inner_le_domainNorm hBdd ω hx) (abs_nonneg _))
          rw [← ha0, hzero_in, Real.cos_zero, Real.sin_zero]; ring
        · field_simp [ha_pos.ne', hC_pos.ne']
      rw [hfx_eq]; dsimp [c₀]; ring
    -- Step 4: Approximate `h - c₀` in `L²(P)` by smoothed mixtures in `closure (convexHull)`.
    have hh_ae : (fun x : V ↦ h x - c₀) =ᵐ[P] h_rep := by
      filter_upwards [hP_mem] with x hx; exact hh_eq_rep x hx
    have hh_memLp : MemLp (fun x : V ↦ h x - c₀) 2 P :=
      (MemLp.of_bound hh_rep_sm.aestronglyMeasurable C (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hh_rep_bd x)).ae_eq hh_ae.symm
    let h_Lp : Lp ℝ 2 P := hh_memLp.toLp (fun x : V ↦ h x - c₀)
    let a_seq : ℕ → V × ℝ → V := fun n p ↦ ((n : ℝ) / domainNorm B p.1) • p.1
    let b_seq : ℕ → V × ℝ → ℝ := fun n p ↦ -(n : ℝ) * p.2
    let u_seq : ℕ → V → ℝ := fun n x ↦ ∫ p : V × ℝ, df p * φ (⟪a_seq n p, x⟫ + b_seq n p) ∂Q
    have ha_seq_meas : ∀ n : ℕ, Measurable (a_seq n) := fun n ↦
      (measurable_const.div (hdom_meas.comp measurable_fst)).smul measurable_fst
    have hb_seq_meas : ∀ n : ℕ, Measurable (b_seq n) :=
      fun n ↦ measurable_const.mul measurable_snd
    have hu_ker_meas : ∀ (n : ℕ) (x : V),
        Measurable fun p : V × ℝ ↦ df p * φ (⟪a_seq n p, x⟫ + b_seq n p) := fun n x ↦
      hdf_meas.mul (hφ.1.comp ((continuous_inner.measurable.comp
        ((ha_seq_meas n).prodMk measurable_const)).add (hb_seq_meas n)))
    have hu_ker_bd : ∀ (n : ℕ) (x : V) (p : V × ℝ),
        |df p * φ (⟪a_seq n p, x⟫ + b_seq n p)| ≤ C := fun n x p ↦ by
      rw [abs_mul]
      exact (mul_le_mul (hdf_bd p) (hφ.2.1 _) (abs_nonneg _) hC_pos.le).trans_eq (mul_one C)
    choose hu_seq_mem hu_seq_in using fun n : ℕ ↦
      mem_closure_convexHull_ridge_of_mix (P := P) (Q := Q) hφ hC_pos
        (ha_seq_meas n) (hb_seq_meas n) hdf_meas hdf_bd
    let u_seq_Lp : ℕ → Lp ℝ 2 P := fun n ↦ (hu_seq_mem n).toLp (u_seq n)
    have hu_seq_bd : ∀ n : ℕ, ∀ x : V, |u_seq n x| ≤ C := fun n x ↦
      abs_integral_le_of_bound Q (hu_ker_meas n x).aestronglyMeasurable (hu_ker_bd n x)
    have hu_pt : ∀ x : V, Tendsto (fun n : ℕ ↦ u_seq n x) atTop (𝓝 (h_rep x)) := fun x ↦ by
      have hae_ne : ∀ᵐ p : V × ℝ ∂Q, p.2 ≠ ⟪p.1, x⟫ / domainNorm B p.1 := by
        rw [ae_iff]
        have hms : MeasurableSet {p : V × ℝ | p.2 = ⟪p.1, x⟫ / domainNorm B p.1} :=
          measurableSet_eq_fun measurable_snd
            (((continuous_id.inner continuous_const).measurable.comp measurable_fst).div
              (hdom_meas.comp measurable_fst))
        simpa [Measure.prod_apply hms, unitHalfMeasure] using
          (by rw [Measure.prod_apply hms]; simp [Set.preimage, unitHalfMeasure] :
            Q {p : V × ℝ | p.2 = ⟪p.1, x⟫ / domainNorm B p.1} = 0)
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ (hu_ker_meas n x).aestronglyMeasurable) (integrable_const C)
        (fun n ↦ Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact hu_ker_bd n x p) ?_
      filter_upwards [hae_ne] with p hp
      simp_rw [show ∀ n : ℕ, ⟪a_seq n p, x⟫ + b_seq n p =
          (n : ℝ) * (⟪p.1, x⟫ / domainNorm B p.1 - p.2) from fun n ↦ by
        dsimp [a_seq, b_seq]; rw [real_inner_smul_left]; ring]
      dsimp [sgnKernel]; refine tendsto_const_nhds.mul ?_
      split_ifs with hlt
      · exact hφ.2.2.2.comp
          (Filter.Tendsto.atTop_mul_const (sub_pos.mpr hlt) tendsto_natCast_atTop_atTop)
      · exact hφ.2.2.1.comp (Filter.Tendsto.atTop_mul_const_of_neg
          (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hlt) hp.symm)) tendsto_natCast_atTop_atTop)
    have hu_L2_sq : Tendsto (fun n : ℕ ↦ ∫ x : V, (u_seq n x - h_rep x) ^ 2 ∂P) atTop (𝓝 0) := by
      rw [← integral_zero V ℝ (μ := P)]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * C) ^ 2)
        (fun n ↦ ((hu_seq_mem n).aestronglyMeasurable.sub hh_rep_sm.aestronglyMeasurable).pow 2)
        (integrable_const ((2 * C) ^ 2))
        (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by linarith [abs_sub (u_seq n x) (h_rep x), hu_seq_bd n x, hh_rep_bd x]) 2)
        (Filter.Eventually.of_forall fun x ↦ by
          simpa [sub_self] using ((hu_pt x).sub (tendsto_const_nhds (x := h_rep x))).pow 2)
    have hu_tendsto : Tendsto u_seq_Lp atTop (𝓝 h_Lp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp_rw [show ∀ n : ℕ, ‖u_seq_Lp n - h_Lp‖ =
          Real.sqrt (∫ x : V, (u_seq n x - h_rep x) ^ 2 ∂P) from fun n ↦ by
        rw [← Real.sqrt_sq (norm_nonneg _), L2_norm_sq_eq]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (u_seq_Lp n) h_Lp, (hu_seq_mem n).coeFn_toLp,
          hh_memLp.coeFn_toLp, hh_ae] with x hsub hu_x hh_x hae_x
        simp only [Pi.sub_apply] at hsub; rw [hsub, hu_x, hh_x, hae_x]]
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hu_L2_sq
    have hh_cl : h_Lp ∈ closure (convexHull ℝ (ridgeDict P hφ hC_pos)) :=
      isClosed_closure.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_seq_in)
    -- Step 5: Maurey–Jones–Barron + amplitude rescaling by `α = C_h / C`.
    obtain ⟨g, hgG, hMJB⟩ :=
      MeasureTheory.exists_avg_dist_le_div_sqrt_add_of_mem_closure_convexHull_L2
        (fun g hg ↦ norm_le_of_mem_ridgeDict hφ hC_pos hg) hh_cl hk hε_pos
    have hparam : ∀ l : Fin k, ∃ (γ : ℝ) (a' : V) (b' : ℝ),
        (γ = 1 ∨ γ = -1) ∧ (g l : V → ℝ) =ᵐ[P] ridgeFun C φ γ a' b' := fun l ↦ by
      obtain ⟨γ, a', b', hγ, heq⟩ := hgG l
      exact ⟨γ, a', b', hγ, heq ▸ (memLp_ridgeFun P hφ hC_pos γ
        (by rcases hγ with rfl | rfl <;> norm_num) a' b').coeFn_toLp⟩
    choose γ a b hγ_pm hg_ae using hparam
    let α : ℝ := C_h / C
    have hα_le_one : α ≤ 1 := (div_le_one hC_pos).mpr hCh_le_C
    let avg : Lp ℝ 2 P := (k : ℝ)⁻¹ • ∑ l : Fin k, g l
    have havg_norm : ‖avg‖ ≤ C := by
      dsimp [avg]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
      calc (k : ℝ)⁻¹ * ‖∑ l : Fin k, g l‖
          ≤ (k : ℝ)⁻¹ * ∑ _ : Fin k, C := mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans <|
              Finset.sum_le_sum fun l _ ↦ norm_le_of_mem_ridgeDict hφ hC_pos (hgG l))
            (inv_nonneg.mpr hk_pos.le)
        _ = C := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hk_pos.ne']
    have hrescale_norm : ‖h_Lp - α • avg‖ ≤ 2 * C_h / Real.sqrt (k : ℝ) := by
      have hdecomp : h_Lp - α • avg = (h_Lp - avg) + (1 - α) • avg := by
        rw [sub_smul, one_smul]; abel
      have h1sub : 1 - α = (C - C_h) / C := by dsimp [α]; field_simp [hC_pos.ne']
      have hstep : ‖h_Lp - α • avg‖ ≤ C / Real.sqrt (k : ℝ) + ε + (C - C_h) := by
        calc ‖h_Lp - α • avg‖ ≤ ‖h_Lp - avg‖ + (1 - α) * ‖avg‖ := by
              rw [hdecomp]
              exact (norm_add_le _ _).trans_eq
                (by rw [norm_smul, Real.norm_of_nonneg (by linarith)])
          _ ≤ (C / Real.sqrt (k : ℝ) + ε) + (1 - α) * C :=
              add_le_add hMJB (mul_le_mul_of_nonneg_left havg_norm (by linarith))
          _ = C / Real.sqrt (k : ℝ) + ε + (C - C_h) := by rw [h1sub, div_mul_cancel₀ _ hC_pos.ne']
      have hdiv_le := div_le_self (by linarith : 0 ≤ C - C_h) hsqrt_k_ge_one
      have hsplitC : C / Real.sqrt (k : ℝ) =
          C_h / Real.sqrt (k : ℝ) + (C - C_h) / Real.sqrt (k : ℝ) := by ring
      have h3ε : 3 * ε = C_h / Real.sqrt (k : ℝ) := by dsimp [ε]; field_simp [hsqrt_k_pos.ne']
      have h2 : 2 * C_h / Real.sqrt (k : ℝ) =
          C_h / Real.sqrt (k : ℝ) + C_h / Real.sqrt (k : ℝ) := by ring
      linarith [hstep, hdiv_le, hsplitC, h3ε, hC_sub_le, h2]
    let c : Fin k → ℝ := fun l ↦ γ l * C_h / (k : ℝ)
    refine ⟨c₀, c, a, b, ?_, hc₀_bound, ?_⟩
    · have hae_diff : (⇑(h_Lp - α • avg) : V → ℝ) =ᵐ[P]
          fun x : V ↦ h x - twoLayerNet c₀ c a b φ x := by
        filter_upwards [Lp.coeFn_sub h_Lp (α • avg), hh_memLp.coeFn_toLp,
          Lp.coeFn_smul α avg, Lp.coeFn_smul (k : ℝ)⁻¹ (∑ l : Fin k, g l),
          coeFn_finset_sum_Lp Finset.univ g, ae_all_iff.mpr hg_ae] with
            x hsub hh_x hsm1 hsm2 hsum hg_x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm1 hsm2
        rw [hsub, hh_x, hsm1, hsm2, hsum, twoLayerNet_apply]
        have hterm : α * ((k : ℝ)⁻¹ * ∑ l : Fin k, (g l) x) =
            ∑ l : Fin k, c l * φ (⟪a l, x⟫ + b l) := by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hg_x l]; dsimp [ridgeFun, α, c]; field_simp [hC_pos.ne', hk_pos.ne']
        rw [hterm]; ring
      have hint_eq : ∫ x : V, (twoLayerNet c₀ c a b φ x - h x) ^ 2 ∂P = ‖h_Lp - α • avg‖ ^ 2 := by
        rw [L2_norm_sq_eq]; refine integral_congr_ae ?_
        filter_upwards [hae_diff] with x hx; rw [hx]; ring
      rw [hint_eq]
      exact (pow_le_pow_left₀ (norm_nonneg _) hrescale_norm 2).trans_eq
        (by rw [div_pow, Real.sq_sqrt hk_pos.le])
    · have hsum_c : ∑ l : Fin k, |c l| = ∑ _ : Fin k, C_h / (k : ℝ) :=
        Finset.sum_congr rfl fun l _ ↦ by
          have hγ1 : |γ l| = 1 := by rcases hγ_pm l with h1 | h1 <;> simp [h1]
          dsimp [c]; rw [abs_div, abs_mul, hγ1, one_mul, abs_of_pos hCh_pos, abs_of_pos hk_pos]
      rw [hsum_c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp [hk_pos.ne'])

/-- `TwoLayerClass`-form corollary of Barron's $O(k^{-1})$ sigmoidal superposition theorem. -/
theorem barron_sigmoidal_approx_mem_twoLayerClass {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {B : Set V} (h0 : (0 : V) ∈ B) (hBdd : Bornology.IsBounded B) {h : V → ℝ}
    (hm : MemBarronOn B h) {P : Measure V} [IsProbabilityMeasure P] (hP : P Bᶜ = 0)
    {φ : ℝ → ℝ} (hφ : IsSigmoidal φ) {k : ℕ} (hk : 0 < k) :
    ∃ g ∈ TwoLayerClass (V := V) φ k,
      ∫ x : V, (g x - h x) ^ 2 ∂P ≤ (2 * barronConst B h) ^ 2 / (k : ℝ) := by
  obtain ⟨c₀, c, a, b, herr, _, _⟩ := barron_sigmoidal_approx h0 hBdd hm hP hφ hk
  exact ⟨twoLayerNet c₀ c a b φ, ⟨c₀, c, a, b, rfl⟩, herr⟩

end BarronSigmoidalProof

end FourierBarron
