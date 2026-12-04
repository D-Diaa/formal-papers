module

public import PaperLib.Probability.ConvexOrder.CallOption
public import PaperLib.Statistics.Dependence.Copula.Sklar

import PaperLib.Statistics.Dependence.Quadrant.Hoeffding

/-!
# Bivariate Supermodular Order, Quadratic Cost Rigidity, and Conditional Convex Order

This module develops bivariate supermodular functions, the bivariate supermodular stochastic
order, its Müller–Scarsini concordance characterization via bivariate CDFs on `[0, 1]²`,
quadratic cost comparison and equality rigidity via Hoeffding's covariance identity, stop-loss
minimum characterizations and law uniqueness for one-dimensional convex order, and the
conditional convex order together with its supermodular/concordance characterization.

## Main declarations

* `ProbabilityTheory.IsSupermodular2D`: bivariate supermodularity
  `f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂` for `x₁ ≤ x₂`, `y₁ ≤ y₂`, with closure rules.
* `ProbabilityTheory.SupermodularOrder`: bivariate supermodular stochastic order tested against
  continuous supermodular integrable functions, with `SupermodularOrder.refl`,
  `SupermodularOrder.trans`, `SupermodularOrder.jointCdf_le`, and the Müller–Scarsini equivalence
  `ProbabilityTheory.supermodularOrder_iff_jointCdf_le` on `[0, 1]²`.
* `ProbabilityTheory.integral_sub_sq_le_of_jointCdf_le`,
  `ProbabilityTheory.integral_sub_sq_eq_iff_eq_of_jointCdf_le`,
  `ProbabilityTheory.integral_sub_sq_le_of_supermodularOrder`,
  `ProbabilityTheory.integral_sub_sq_eq_iff_eq_of_supermodularOrder`: quadratic cost comparison
  and equality rigidity under equal marginals and bivariate CDF / supermodular ordering.
* `ProbabilityTheory.convexOrder_iff_forall_integral_min_ge`,
  `ProbabilityTheory.callPriceMeasure_sub_eq_intervalIntegral`,
  `ProbabilityTheory.eq_of_forall_callPriceMeasure_eq`,
  `ProbabilityTheory.eq_of_forall_integral_min_eq`: stop-loss minimum characterization of
  `ProbabilityTheory.ConvexOrder`, interval-integral survival representation of call prices, and
  law uniqueness from call-price or stop-loss minimum transforms.
* `ProbabilityTheory.CondConvexOrder`,
  `ProbabilityTheory.condConvexOrder_iff_forall_integral_min_ge`,
  `ProbabilityTheory.condConvexOrder_iff_jointCdf_le`,
  `ProbabilityTheory.condConvexOrder_iff_supermodularOrder`,
  `ProbabilityTheory.map_condKernel_eq_of_jointCdf_eq`: conditional convex order and its
  characterization via stop-loss minima, bivariate CDFs, and supermodular order, plus law
  uniqueness for conditional kernels.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Supermodular Functions and Bivariate Supermodular Stochastic Order -/

section Supermodular2D

/-- A real-valued bivariate function `f : ℝ → ℝ → ℝ` is **supermodular** (`IsSupermodular2D f`) if
`f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂` whenever `x₁ ≤ x₂` and `y₁ ≤ y₂`. -/
def IsSupermodular2D (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂

/-- Definitional unfolding of `ProbabilityTheory.IsSupermodular2D`. -/
lemma isSupermodular2D_def (f : ℝ → ℝ → ℝ) :
    IsSupermodular2D f =
      (∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsSupermodular2D`. -/
@[simp, grind =]
lemma isSupermodular2D_iff {f : ℝ → ℝ → ℝ} :
    IsSupermodular2D f ↔
      ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, x₁ ≤ x₂ → y₁ ≤ y₂ → f x₁ y₂ + f x₂ y₁ ≤ f x₁ y₁ + f x₂ y₂ := by
  rfl

/-- Sum of two supermodular bivariate functions is supermodular. -/
lemma IsSupermodular2D.add {f g : ℝ → ℝ → ℝ} (hf : IsSupermodular2D f) (hg : IsSupermodular2D g) :
    IsSupermodular2D (fun x y ↦ f x y + g x y) := fun _ _ _ _ hx hy ↦ by
  linarith [hf hx hy, hg hx hy]

/-- Scaling a supermodular bivariate function by a nonnegative constant preserves supermodularity.
-/
lemma IsSupermodular2D.const_smul {f : ℝ → ℝ → ℝ} (hf : IsSupermodular2D f) {c : ℝ} (hc : 0 ≤ c) :
    IsSupermodular2D (fun x y ↦ c * f x y) := fun _ _ _ _ hx hy ↦ by
  linarith [mul_le_mul_of_nonneg_left (hf hx hy) hc]

/-- Every constant bivariate function is supermodular. -/
lemma isSupermodular2D_const (c : ℝ) : IsSupermodular2D (fun _ _ ↦ c) :=
  fun _ _ _ _ _ _ ↦ le_rfl

/-- Every bivariate function depending only on the first variable is supermodular. -/
lemma isSupermodular2D_unary_left (g : ℝ → ℝ) : IsSupermodular2D (fun x _ ↦ g x) :=
  fun _ _ _ _ _ _ ↦ le_rfl

/-- Every bivariate function depending only on the second variable is supermodular. -/
lemma isSupermodular2D_unary_right (h : ℝ → ℝ) : IsSupermodular2D (fun _ y ↦ h y) :=
  fun _ _ _ _ _ _ ↦ by linarith

/-- The product `(x, y) ↦ g x * h y` of two monotone functions is supermodular. -/
lemma isSupermodular2D_mul_of_monotone {g h : ℝ → ℝ} (hg : Monotone g) (hh : Monotone h) :
    IsSupermodular2D (fun x y ↦ g x * h y) := fun x₁ x₂ y₁ y₂ hx hy ↦ by
  have hprod : 0 ≤ (g x₂ - g x₁) * (h y₂ - h y₁) :=
    mul_nonneg (sub_nonneg.mpr (hg hx)) (sub_nonneg.mpr (hh hy))
  linarith

/-- The product `(x, y) ↦ g x * h y` of two antitone functions is supermodular. -/
lemma isSupermodular2D_mul_of_antitone {g h : ℝ → ℝ} (hg : Antitone g) (hh : Antitone h) :
    IsSupermodular2D (fun x y ↦ g x * h y) := fun x₁ x₂ y₁ y₂ hx hy ↦ by
  have hprod : 0 ≤ (g x₁ - g x₂) * (h y₁ - h y₂) :=
    mul_nonneg (sub_nonneg.mpr (hg hx)) (sub_nonneg.mpr (hh hy))
  linarith

/-- Multiplication `(x, y) ↦ x * y` on `ℝ × ℝ` is supermodular. -/
lemma isSupermodular2D_mul : IsSupermodular2D (fun x y : ℝ ↦ x * y) :=
  isSupermodular2D_mul_of_monotone monotone_id monotone_id

/-- The negative squared difference `(x, y) ↦ -((x - y) ^ 2)` on `ℝ × ℝ` is supermodular. -/
lemma isSupermodular2D_neg_sub_sq : IsSupermodular2D (fun x y : ℝ ↦ -((x - y) ^ 2)) :=
  fun x₁ x₂ y₁ y₂ hx hy ↦ by
    have hprod : 0 ≤ (x₂ - x₁) * (y₂ - y₁) :=
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    linarith

/-- The indicator product `(x, y) ↦ (Iic a).indicator 1 x * (Iic b).indicator 1 y` is supermodular.
-/
lemma isSupermodular2D_indicator_Iic (a b : ℝ) :
    IsSupermodular2D (fun x y : ℝ ↦
      (Set.Iic a).indicator (1 : ℝ → ℝ) x * (Set.Iic b).indicator (1 : ℝ → ℝ) y) := by
  have hanti (c : ℝ) : Antitone ((Set.Iic c).indicator (1 : ℝ → ℝ)) := fun u v huv ↦ by
    by_cases hv : v ≤ c
    · simp [hv, huv.trans hv]
    · by_cases hu : u ≤ c <;> simp [hu, hv]
  exact isSupermodular2D_mul_of_antitone (hanti a) (hanti b)

/-- Two measures `π₁` and `π₂` on `ℝ × ℝ` stand in the **bivariate supermodular stochastic order**
(`SupermodularOrder π₁ π₂`) if `∫ p, f p.1 p.2 ∂π₁ ≤ ∫ p, f p.1 p.2 ∂π₂` holds for every
continuous supermodular function `f : ℝ → ℝ → ℝ` whose uncurried form is integrable under both
`π₁` and `π₂`. -/
def SupermodularOrder (π₁ π₂ : Measure (ℝ × ℝ)) : Prop :=
  ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) → IsSupermodular2D f →
    Integrable (Function.uncurry f) π₁ → Integrable (Function.uncurry f) π₂ →
      (∫ p, f p.1 p.2 ∂π₁) ≤ ∫ p, f p.1 p.2 ∂π₂

/-- Definitional unfolding of `ProbabilityTheory.SupermodularOrder`. -/
lemma supermodularOrder_def (π₁ π₂ : Measure (ℝ × ℝ)) :
    SupermodularOrder π₁ π₂ =
      (∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) → IsSupermodular2D f →
        Integrable (Function.uncurry f) π₁ → Integrable (Function.uncurry f) π₂ →
          (∫ p, f p.1 p.2 ∂π₁) ≤ ∫ p, f p.1 p.2 ∂π₂) := by
  rfl

/-- Characterization of `ProbabilityTheory.SupermodularOrder`. -/
@[simp, grind =]
lemma supermodularOrder_iff {π₁ π₂ : Measure (ℝ × ℝ)} :
    SupermodularOrder π₁ π₂ ↔
      ∀ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) → IsSupermodular2D f →
        Integrable (Function.uncurry f) π₁ → Integrable (Function.uncurry f) π₂ →
          (∫ p, f p.1 p.2 ∂π₁) ≤ ∫ p, f p.1 p.2 ∂π₂ := by
  rfl

/-- Reflexivity of `ProbabilityTheory.SupermodularOrder`. -/
lemma SupermodularOrder.refl (π : Measure (ℝ × ℝ)) : SupermodularOrder π π :=
  fun _ _ _ _ _ ↦ le_rfl

/-- Transitivity of `ProbabilityTheory.SupermodularOrder` when the intermediate measure `π₂` is
finite and concentrated almost everywhere on a compact subset `K ⊆ ℝ × ℝ`. -/
theorem SupermodularOrder.trans {π₁ π₂ π₃ : Measure (ℝ × ℝ)} [IsFiniteMeasure π₂]
    (hsupp₂ : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ᵐ p ∂π₂, p ∈ K)
    (h₁₂ : SupermodularOrder π₁ π₂) (h₂₃ : SupermodularOrder π₂ π₃) :
    SupermodularOrder π₁ π₃ := by
  intro f hfc hfsm hf₁ hf₃
  obtain ⟨K, hK, hK_ae⟩ := hsupp₂
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
  have hf₂ : Integrable (Function.uncurry f) π₂ :=
    Integrable.of_bound hfc.aestronglyMeasurable C (hK_ae.mono fun p hp ↦ hC p hp)
  exact (h₁₂ f hfc hfsm hf₁ hf₂).trans (h₂₃ f hfc hfsm hf₂ hf₃)

private def upperRamp (x : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 (1 - ((n : ℝ) + 1) * (t - x)))

private lemma upperRamp_mem_Icc (x : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ upperRamp x n t ∧ upperRamp x n t ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma tendsto_upperRamp (x t : ℝ) :
    Tendsto (fun n ↦ upperRamp x n t) atTop (𝓝 ((Set.Iic x).indicator (1 : ℝ → ℝ) t)) := by
  by_cases htx : t ≤ x
  · have hconst (n : ℕ) : upperRamp x n t = (Set.Iic x).indicator (1 : ℝ → ℝ) t := by
      rw [upperRamp, Set.indicator_of_mem htx, Pi.one_apply,
        min_eq_left (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]),
        max_eq_right zero_le_one]
    simp_rw [hconst]; exact tendsto_const_nhds
  · push Not at htx
    have hpos : 0 < t - x := sub_pos.mpr htx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - x))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [upperRamp, Set.indicator_of_notMem (not_le.mpr htx)]
    have hn' : 1 / (t - x) < (n : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
    have h0 : 1 - ((n : ℝ) + 1) * (t - x) ≤ 0 := by linarith [(div_lt_iff₀ hpos).mp hn']
    rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

/-- Forward implication of supermodular dominance: for any probability measures `π₁, π₂` on `ℝ × ℝ`,
`SupermodularOrder π₁ π₂` implies `jointCdf π₁ x y ≤ jointCdf π₂ x y` for all `x, y : ℝ`. -/
theorem SupermodularOrder.jointCdf_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h : SupermodularOrder π₁ π₂) (x y : ℝ) :
    jointCdf π₁ x y ≤ jointCdf π₂ x y := by
  let f : ℕ → ℝ → ℝ → ℝ := fun n a b ↦ upperRamp x n a * upperRamp y n b
  have hcont (z : ℝ) (n : ℕ) : Continuous (upperRamp z n) := by unfold upperRamp; fun_prop
  have hanti (z : ℝ) (n : ℕ) : Antitone (upperRamp z n) := fun t₁ t₂ hle ↦ by
    unfold upperRamp
    exact max_le_max_left 0 (min_le_min_left 1
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub_right hle z) (by positivity)) 1))
  have hf_cont (n : ℕ) : Continuous (Function.uncurry (f n)) :=
    ((hcont x n).comp continuous_fst).mul ((hcont y n).comp continuous_snd)
  have hf_sm (n : ℕ) : IsSupermodular2D (f n) :=
    isSupermodular2D_mul_of_antitone (hanti x n) (hanti y n)
  have hf_bound (n : ℕ) (p : ℝ × ℝ) : ‖f n p.1 p.2‖ ≤ 1 := by
    have ha := upperRamp_mem_Icc x n p.1; have hb := upperRamp_mem_Icc y n p.2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha.1 hb.1)]; nlinarith
  have hf_tend (p : ℝ × ℝ) :
      Tendsto (fun n ↦ f n p.1 p.2) atTop
        (𝓝 ((Set.Iic x ×ˢ Set.Iic y).indicator (1 : ℝ × ℝ → ℝ) p)) := by
    have hind : (Set.Iic x).indicator (1 : ℝ → ℝ) p.1 * (Set.Iic y).indicator (1 : ℝ → ℝ) p.2 =
        (Set.Iic x ×ˢ Set.Iic y).indicator (1 : ℝ × ℝ → ℝ) p := by
      by_cases h1 : p.1 ≤ x <;> by_cases h2 : p.2 ≤ y <;> simp [Prod.le_def, h1, h2]
    rw [← hind]; exact (tendsto_upperRamp x p.1).mul (tendsto_upperRamp y p.2)
  have hlim {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π] :
      Tendsto (fun n ↦ ∫ p, f n p.1 p.2 ∂π) atTop (𝓝 (jointCdf π x y)) := by
    rw [← show ∫ p, (Set.Iic x ×ˢ Set.Iic y).indicator (1 : ℝ × ℝ → ℝ) p ∂π = jointCdf π x y by
      rw [integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic), jointCdf_def]]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hf_cont n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all π (hf_bound n)) (ae_of_all π hf_tend)
  refine le_of_tendsto_of_tendsto hlim hlim (Eventually.of_forall fun n ↦
    h (f n) (hf_cont n) (hf_sm n)
      (Integrable.of_bound (hf_cont n).aestronglyMeasurable 1 (ae_of_all π₁ (hf_bound n)))
      (Integrable.of_bound (hf_cont n).aestronglyMeasurable 1 (ae_of_all π₂ (hf_bound n))))

private lemma volume_real_Ioc_inter_Iio {a b x : ℝ} (hab : a ≤ b) :
    (volume (Set.Ioc a b ∩ Set.Iio x)).toReal = min (max (x - a) 0) (b - a) := by
  rcases le_or_gt x a with hxa | hax
  · have hemp : Set.Ioc a b ∩ Set.Iio x = ∅ := by
      ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_empty_iff_false, iff_false, not_and]
      intro hs; linarith
    rw [hemp, measure_empty, ENNReal.toReal_zero, max_eq_right (sub_nonpos.mpr hxa),
      min_eq_left (sub_nonneg.mpr hab)]
  · rcases le_or_gt x b with hxb | hbx
    · have heq : Set.Ioc a b ∩ Set.Iio x = Set.Ioo a x := by
        ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans hxb⟩, h2⟩⟩
      rw [heq, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hax.le),
        max_eq_left (sub_nonneg.mpr hax.le), min_eq_left (by linarith)]
    · have heq : Set.Ioc a b ∩ Set.Iio x = Set.Ioc a b :=
        Set.inter_eq_left.mpr fun s hs ↦ hs.2.trans_lt hbx
      rw [heq, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        max_eq_left (sub_nonneg.mpr (hab.trans hbx.le)), min_eq_right (by linarith)]

private def cellRamp (n i : ℕ) (x : ℝ) : ℝ :=
  min (max (x - (i : ℝ) / (n : ℝ)) 0) (1 / (n : ℝ))

private def unitRamp (n i : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * cellRamp n i x

private lemma continuous_unitRamp (n i : ℕ) : Continuous (unitRamp n i) := by
  unfold unitRamp cellRamp; fun_prop

private lemma unitRamp_mem_Icc {n : ℕ} (hn : 0 < n) (i : ℕ) (x : ℝ) :
    0 ≤ unitRamp n i x ∧ unitRamp n i x ≤ 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [unitRamp, cellRamp]
  refine ⟨mul_nonneg hn'.le (le_min (le_max_right _ _) (by positivity)), ?_⟩
  calc (n : ℝ) * min (max (x - (i : ℝ) / n) 0) (1 / n)
      ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hn'.le
    _ = 1 := by field_simp

private lemma cellRamp_eq_setIntegral {n : ℕ} (hn : 0 < n) (i : ℕ) (x : ℝ) :
    cellRamp n i x =
      ∫ s in Set.Ioc ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ)),
        (Set.Ioi s).indicator (1 : ℝ → ℝ) x := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hba : ((i : ℝ) + 1) / n - (i : ℝ) / n = 1 / (n : ℝ) := by ring
  have hab : (i : ℝ) / n ≤ ((i : ℝ) + 1) / n := by linarith [show (0 : ℝ) < 1 / n by positivity]
  have hind : (fun s : ℝ ↦ (Set.Ioi s).indicator (1 : ℝ → ℝ) x) =
      (Set.Iio x).indicator (1 : ℝ → ℝ) := by
    ext s; by_cases h : s < x <;> simp [h]
  rw [hind, integral_indicator_one measurableSet_Iio, measureReal_def,
    Measure.restrict_apply measurableSet_Iio, Set.inter_comm, volume_real_Ioc_inter_Iio hab, hba]
  rfl

private lemma isFiniteMeasure_restrict_Ioc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma integral_cellRamp_mul_eq {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    Integrable (fun q : ℝ × ℝ ↦ jointSurvival π q.1 q.2)
      ((volume.restrict (Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n))).prod
        (volume.restrict (Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n)))) ∧
    (∫ p, cellRamp n i p.1 * cellRamp n j p.2 ∂π) =
      ∫ q, jointSurvival π q.1 q.2
        ∂((volume.restrict (Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n))).prod
          (volume.restrict (Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n)))) := by
  let I : Set ℝ := Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n)
  let J : Set ℝ := Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n)
  let ν : Measure (ℝ × ℝ) := (volume.restrict I).prod (volume.restrict J)
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict_Ioc _ _
  have : IsFiniteMeasure (volume.restrict J) := isFiniteMeasure_restrict_Ioc _ _
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | z.2.1 < z.1.1 ∧ z.2.2 < z.1.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_fst)).inter
      (measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_snd.comp measurable_fst))
  let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := S.indicator (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
  have hH : Integrable H (π.prod ν) :=
    Integrable.of_bound (measurable_const.indicator hS).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by by_cases hz : z ∈ S <;> simp [H, hz])
  have hfiber (q : ℝ × ℝ) : (∫ p, H (p, q) ∂π) = jointSurvival π q.1 q.2 := by
    have hset : (fun p : ℝ × ℝ ↦ H (p, q)) = (Set.Ioi q.1 ×ˢ Set.Ioi q.2).indicator 1 := by
      ext p; by_cases h1 : q.1 < p.1 <;> by_cases h2 : q.2 < p.2 <;> simp [H, S, h1, h2]
    rw [hset, integral_indicator_one (measurableSet_Ioi.prod measurableSet_Ioi), jointSurvival_def]
  have hsurv_int : Integrable (fun q : ℝ × ℝ ↦ jointSurvival π q.1 q.2) ν := by
    simpa only [hfiber] using hH.integral_prod_right
  refine ⟨hsurv_int, ?_⟩
  have hfub := (integral_prod H hH).symm.trans (integral_prod_symm H hH)
  have hlhs : (∫ p, (∫ q, H (p, q) ∂ν) ∂π) = ∫ p, cellRamp n i p.1 * cellRamp n j p.2 ∂π := by
    refine integral_congr_ae (ae_of_all π fun p ↦ ?_)
    dsimp only
    have hprod : (fun q : ℝ × ℝ ↦ H (p, q)) =
        fun q ↦ (Set.Ioi q.1).indicator (1 : ℝ → ℝ) p.1 *
          (Set.Ioi q.2).indicator (1 : ℝ → ℝ) p.2 := by
      ext q; by_cases h1 : q.1 < p.1 <;> by_cases h2 : q.2 < p.2 <;> simp [H, S, h1, h2]
    rw [hprod]; dsimp only [ν]
    rw [integral_prod_mul (fun s ↦ (Set.Ioi s).indicator (1 : ℝ → ℝ) p.1)
        (fun t ↦ (Set.Ioi t).indicator (1 : ℝ → ℝ) p.2),
      cellRamp_eq_setIntegral hn i p.1, cellRamp_eq_setIntegral hn j p.2]
  simp_rw [hfiber] at hfub
  exact hlhs.symm.trans hfub

private lemma integral_unitRamp_mul_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y)
    {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    (∫ p, unitRamp n i p.1 * unitRamp n j p.2 ∂π₁) ≤
      ∫ p, unitRamp n i p.1 * unitRamp n j p.2 ∂π₂ := by
  have hfactor (π : Measure (ℝ × ℝ)) :
      (∫ p, unitRamp n i p.1 * unitRamp n j p.2 ∂π) =
        ((n : ℝ) * (n : ℝ)) * ∫ p, cellRamp n i p.1 * cellRamp n j p.2 ∂π := by
    rw [← integral_const_mul]; congr 1; ext p; simp [unitRamp]; ring
  obtain ⟨hint₁, heq₁⟩ := integral_cellRamp_mul_eq (π := π₁) hn i j
  obtain ⟨hint₂, heq₂⟩ := integral_cellRamp_mul_eq (π := π₂) hn i j
  rw [hfactor π₁, hfactor π₂, heq₁, heq₂]
  refine mul_le_mul_of_nonneg_left (integral_mono hint₁ hint₂ fun q ↦ ?_) (by positivity)
  rw [jointSurvival_eq π₁ q.1 q.2, jointSurvival_eq π₂ q.1 q.2, hfst, hsnd]
  linarith [hcdf q.1 q.2]

private lemma telescope_unitRamp {n k : ℕ} (hn : 0 < n) (hkn : k < n) (u : ℕ → ℝ) {x : ℝ}
    (hlo : (k : ℝ) / n ≤ x) (hhi : x ≤ ((k : ℝ) + 1) / n) :
    u 0 + ∑ i ∈ Finset.range n, (u (i + 1) - u i) * unitRamp n i x =
      (1 - (n : ℝ) * (x - (k : ℝ) / n)) * u k +
        ((n : ℝ) * (x - (k : ℝ) / n)) * u (k + 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hone {i : ℕ} (hik : i < k) : unitRamp n i x = 1 := by
    have h1 : ((i : ℝ) + 1) / n ≤ (k : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hik) hn'.le
    have hsub : 1 / (n : ℝ) ≤ x - (i : ℝ) / n := by
      have : 1 / (n : ℝ) = ((i : ℝ) + 1) / n - (i : ℝ) / n := by ring
      linarith
    rw [unitRamp, cellRamp, max_eq_left (le_trans (by positivity) hsub), min_eq_right hsub]
    field_simp
  have hzero {i : ℕ} (hki : k < i) : unitRamp n i x = 0 := by
    have h1 : ((k : ℝ) + 1) / n ≤ (i : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hki) hn'.le
    rw [unitRamp, cellRamp, max_eq_right (by linarith), min_eq_left (by positivity), mul_zero]
  have hself : unitRamp n k x = (n : ℝ) * (x - (k : ℝ) / n) := by
    have hsub : x - (k : ℝ) / n ≤ 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) = ((k : ℝ) + 1) / n - (k : ℝ) / n := by ring
      linarith
    rw [unitRamp, cellRamp, max_eq_left (sub_nonneg.mpr hlo), min_eq_left hsub]
  have hsplit : Finset.range n =
      Finset.range (k + 1) ∪ (Finset.range n \ Finset.range (k + 1)) :=
    (Finset.union_sdiff_of_subset (Finset.range_mono hkn)).symm
  have hsum : ∑ i ∈ Finset.range n, (u (i + 1) - u i) * unitRamp n i x =
      (∑ i ∈ Finset.range k, (u (i + 1) - u i)) +
        (u (k + 1) - u k) * ((n : ℝ) * (x - (k : ℝ) / n)) := by
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have htail : ∑ i ∈ Finset.range n \ Finset.range (k + 1),
        (u (i + 1) - u i) * unitRamp n i x = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hi
        rw [hzero (Nat.lt_of_succ_le hi.2), mul_zero]
    rw [htail, add_zero, Finset.sum_range_succ, hself]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hone (Finset.mem_range.mp hi), mul_one]
  rw [hsum, Finset.sum_range_sub u k]; ring

private def bilinearInterp (f : ℝ → ℝ → ℝ) (n : ℕ) (x y : ℝ) : ℝ :=
  f 0 0
    + ∑ i ∈ Finset.range n,
        (f (((i : ℝ) + 1) / n) 0 - f ((i : ℝ) / n) 0) * unitRamp n i x
    + ∑ j ∈ Finset.range n,
        (f 0 (((j : ℝ) + 1) / n) - f 0 ((j : ℝ) / n)) * unitRamp n j y
    + ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (f (((i : ℝ) + 1) / n) (((j : ℝ) + 1) / n) - f (((i : ℝ) + 1) / n) ((j : ℝ) / n)
          - f ((i : ℝ) / n) (((j : ℝ) + 1) / n) + f ((i : ℝ) / n) ((j : ℝ) / n))
        * (unitRamp n i x * unitRamp n j y)

private lemma bilinearInterp_eq_convexComb (f : ℝ → ℝ → ℝ) {n k l : ℕ} (hn : 0 < n)
    (hkn : k < n) (hln : l < n) {x y : ℝ}
    (hx_lo : (k : ℝ) / n ≤ x) (hx_hi : x ≤ ((k : ℝ) + 1) / n)
    (hy_lo : (l : ℝ) / n ≤ y) (hy_hi : y ≤ ((l : ℝ) + 1) / n) :
    let α := (n : ℝ) * (x - (k : ℝ) / n)
    let β := (n : ℝ) * (y - (l : ℝ) / n)
    bilinearInterp f n x y =
      (1 - α) * (1 - β) * f ((k : ℝ) / n) ((l : ℝ) / n)
      + (1 - α) * β * f ((k : ℝ) / n) (((l : ℝ) + 1) / n)
      + α * (1 - β) * f (((k : ℝ) + 1) / n) ((l : ℝ) / n)
      + α * β * f (((k : ℝ) + 1) / n) (((l : ℝ) + 1) / n) := by
  intro α β
  let A : ℕ → ℝ := fun i ↦ f ((i : ℝ) / n) 0 + ∑ j ∈ Finset.range n,
    (f ((i : ℝ) / n) (((j : ℝ) + 1) / n) - f ((i : ℝ) / n) ((j : ℝ) / n)) * unitRamp n j y
  have hrewrite : bilinearInterp f n x y =
      A 0 + ∑ i ∈ Finset.range n, (A (i + 1) - A i) * unitRamp n i x := by
    have hdiff (i : ℕ) : (A (i + 1) - A i) * unitRamp n i x =
        (f (((i : ℝ) + 1) / n) 0 - f ((i : ℝ) / n) 0) * unitRamp n i x +
        ∑ j ∈ Finset.range n,
          (f (((i : ℝ) + 1) / n) (((j : ℝ) + 1) / n) - f (((i : ℝ) + 1) / n) ((j : ℝ) / n)
            - f ((i : ℝ) / n) (((j : ℝ) + 1) / n) + f ((i : ℝ) / n) ((j : ℝ) / n))
          * (unitRamp n i x * unitRamp n j y) := by
      simp only [A, Nat.cast_add, Nat.cast_one]
      rw [add_sub_add_comm, ← Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hdiff]
    rw [Finset.sum_add_distrib]; simp only [A, Nat.cast_zero, zero_div, bilinearInterp]; ring
  have hA (i : ℕ) : A i = (1 - β) * f ((i : ℝ) / n) ((l : ℝ) / n) +
      β * f ((i : ℝ) / n) (((l : ℝ) + 1) / n) := by
    simpa [A, β] using telescope_unitRamp hn hln (fun j ↦ f ((i : ℝ) / n) ((j : ℝ) / n)) hy_lo hy_hi
  rw [hrewrite, telescope_unitRamp hn hkn A hx_lo hx_hi, hA k, hA (k + 1)]
  simp only [Nat.cast_add, Nat.cast_one]; ring

private lemma abs_bilinear_comb_le {α β a b c d v ε : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (ha : |a - v| ≤ ε) (hb : |b - v| ≤ ε) (hc : |c - v| ≤ ε) (hd : |d - v| ≤ ε) :
    |((1 - α) * (1 - β) * a + (1 - α) * β * b + α * (1 - β) * c + α * β * d) - v| ≤ ε := by
  have h1 : ((1 - α) * (1 - β) * a + (1 - α) * β * b + α * (1 - β) * c + α * β * d) - v =
      (1 - α) * (1 - β) * (a - v) + (1 - α) * β * (b - v) +
        α * (1 - β) * (c - v) + α * β * (d - v) := by ring
  rw [h1]
  have hα' : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hβ' : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have hw {w x : ℝ} (hw0 : 0 ≤ w) (hx : |x| ≤ ε) : |w * x| ≤ w * ε := by
    rw [abs_mul, abs_of_nonneg hw0]; exact mul_le_mul_of_nonneg_left hx hw0
  have htri : ∀ p q r s : ℝ, |p + q + r + s| ≤ |p| + |q| + |r| + |s| := fun p q r s ↦ by
    linarith [abs_add_le (p + q + r) s, abs_add_le (p + q) r, abs_add_le p q]
  calc _ ≤ |(1 - α) * (1 - β) * (a - v)| + |(1 - α) * β * (b - v)| +
          |α * (1 - β) * (c - v)| + |α * β * (d - v)| := htri _ _ _ _
    _ ≤ (1 - α) * (1 - β) * ε + (1 - α) * β * ε + α * (1 - β) * ε + α * β * ε := by
        linarith [hw (mul_nonneg hα' hβ') ha, hw (mul_nonneg hα' hβ0) hb,
          hw (mul_nonneg hα0 hβ') hc, hw (mul_nonneg hα0 hβ0) hd]
    _ = ε := by ring

private lemma exists_cell_of_mem_Icc {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k < n, (k : ℝ) / n ≤ x ∧ x ≤ ((k : ℝ) + 1) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let k : ℕ := min (n - 1) ⌊x * n⌋₊
  refine ⟨k, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn Nat.one_pos), ?_, ?_⟩
  · exact (div_le_iff₀ hn').mpr ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (mul_nonneg hx.1 hn'.le)))
  · rcases le_or_gt (n - 1) ⌊x * n⌋₊ with hle | hlt
    · rw [show k = n - 1 from min_eq_left hle, Nat.cast_sub hn, Nat.cast_one,
        sub_add_cancel, div_self hn'.ne']
      exact hx.2
    · rw [show k = ⌊x * n⌋₊ from min_eq_right hlt.le, le_div_iff₀ hn']
      linarith [Nat.lt_floor_add_one (x * n)]

private lemma exists_bilinearInterp_approx {f : ℝ → ℝ → ℝ} (hfc : Continuous (Function.uncurry f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 →
      |bilinearInterp f n p.1 p.2 - f p.1 p.2| ≤ ε := by
  have huc : UniformContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hfc.continuousOn
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  let n : ℕ := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv_lt : 1 / (n : ℝ) < δ :=
    (div_lt_iff₀ hn').mpr (by
      rw [mul_comm]; exact (div_lt_iff₀ hδ).mp (hm.trans (by exact_mod_cast Nat.lt_succ_self m)))
  refine ⟨n, hn, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
  obtain ⟨k, hkn, hx_lo, hx_hi⟩ := exists_cell_of_mem_Icc hn hx
  obtain ⟨l, hln, hy_lo, hy_hi⟩ := exists_cell_of_mem_Icc hn hy
  have hfrac {j : ℕ} {z : ℝ} (hlo : (j : ℝ) / n ≤ z) (hhi : z ≤ ((j : ℝ) + 1) / n) :
      0 ≤ (n : ℝ) * (z - (j : ℝ) / n) ∧ (n : ℝ) * (z - (j : ℝ) / n) ≤ 1 ∧
      |(j : ℝ) / n - z| ≤ 1 / (n : ℝ) ∧ |((j : ℝ) + 1) / n - z| ≤ 1 / (n : ℝ) := by
    have hstep : 1 / (n : ℝ) = ((j : ℝ) + 1) / n - (j : ℝ) / n := by ring
    refine ⟨mul_nonneg hn'.le (sub_nonneg.mpr hlo), ?_,
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    calc (n : ℝ) * (z - (j : ℝ) / n) ≤ (n : ℝ) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hn'.le
      _ = 1 := by field_simp
  have hfx := hfrac hx_lo hx_hi; have hfy := hfrac hy_lo hy_hi
  have hcorner {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
      (hax : |a - x| ≤ 1 / (n : ℝ)) (hby : |b - y| ≤ 1 / (n : ℝ)) : |f a b - f x y| ≤ ε := by
    have hd : dist (a, b) (x, y) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact (max_le hax hby).trans_lt hinv_lt
    simpa [Real.dist_eq] using (hδ_spec (a, b) ⟨ha, hb⟩ (x, y) ⟨hx, hy⟩ hd).le
  have hmem {j : ℕ} (hj : j ≤ n) : (j : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn').mpr (by exact_mod_cast hj)⟩
  have hmem' {j : ℕ} (hj : j < n) : ((j : ℝ) + 1) / n ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using hmem (Nat.succ_le_of_lt hj)
  rw [bilinearInterp_eq_convexComb f hn hkn hln hx_lo hx_hi hy_lo hy_hi]
  exact abs_bilinear_comb_le hfx.1 hfx.2.1 hfy.1 hfy.2.1
    (hcorner (hmem hkn.le) (hmem hln.le) hfx.2.2.1 hfy.2.2.1)
    (hcorner (hmem hkn.le) (hmem' hln) hfx.2.2.1 hfy.2.2.2)
    (hcorner (hmem' hkn) (hmem hln.le) hfx.2.2.2 hfy.2.2.1)
    (hcorner (hmem' hkn) (hmem' hln) hfx.2.2.2 hfy.2.2.2)

private lemma integrable_unitRamp_comp {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    {n : ℕ} (hn : 0 < n) (i : ℕ) {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun p : ℝ × ℝ ↦ unitRamp n i (φ p)) π :=
  Integrable.of_bound ((continuous_unitRamp n i).comp hφ).aestronglyMeasurable 1
    (ae_of_all π fun p ↦ by
      have h := unitRamp_mem_Icc hn i (φ p); rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)

private lemma integrable_unitRamp_mul {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ unitRamp n i p.1 * unitRamp n j p.2) π :=
  Integrable.of_bound
    (((continuous_unitRamp n i).comp continuous_fst).mul
      ((continuous_unitRamp n j).comp continuous_snd)).aestronglyMeasurable 1
    (ae_of_all π fun p ↦ by
      have hi := unitRamp_mem_Icc hn i p.1; have hj := unitRamp_mem_Icc hn j p.2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hi.1 hj.1)]; nlinarith)

private lemma integral_bilinearInterp_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y)
    {f : ℝ → ℝ → ℝ} (hfsm : IsSupermodular2D f) {n : ℕ} (hn : 0 < n) :
    (∫ p, bilinearInterp f n p.1 p.2 ∂π₁) ≤ ∫ p, bilinearInterp f n p.1 p.2 ∂π₂ := by
  let S₁ : ℝ × ℝ → ℝ := fun p ↦ ∑ i ∈ Finset.range n,
    (f (((i : ℝ) + 1) / n) 0 - f ((i : ℝ) / n) 0) * unitRamp n i p.1
  let S₂ : ℝ × ℝ → ℝ := fun p ↦ ∑ j ∈ Finset.range n,
    (f 0 (((j : ℝ) + 1) / n) - f 0 ((j : ℝ) / n)) * unitRamp n j p.2
  let Δ (i j : ℕ) : ℝ :=
    f (((i : ℝ) + 1) / n) (((j : ℝ) + 1) / n) - f (((i : ℝ) + 1) / n) ((j : ℝ) / n)
      - f ((i : ℝ) / n) (((j : ℝ) + 1) / n) + f ((i : ℝ) / n) ((j : ℝ) / n)
  let S₃ : ℝ × ℝ → ℝ := fun p ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    Δ i j * (unitRamp n i p.1 * unitRamp n j p.2)
  have hS₁ (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] : Integrable S₁ π :=
    integrable_finsetSum _ fun i _ ↦ (integrable_unitRamp_comp hn i continuous_fst).const_mul _
  have hS₂ (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] : Integrable S₂ π :=
    integrable_finsetSum _ fun j _ ↦ (integrable_unitRamp_comp hn j continuous_snd).const_mul _
  have hS₃ (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] : Integrable S₃ π :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_unitRamp_mul hn i j).const_mul _
  have hexpand (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] :
      (∫ p, bilinearInterp f n p.1 p.2 ∂π) =
        f 0 0 + (∫ p, S₁ p ∂π) + (∫ p, S₂ p ∂π) + ∫ p, S₃ p ∂π := by
    have h12 : Integrable (fun p : ℝ × ℝ ↦ f 0 0 + S₁ p) π := (integrable_const _).add (hS₁ π)
    have h123 : Integrable (fun p : ℝ × ℝ ↦ f 0 0 + S₁ p + S₂ p) π := h12.add (hS₂ π)
    change (∫ p, (f 0 0 + S₁ p + S₂ p) + S₃ p ∂π) = _
    rw [integral_add h123 (hS₃ π), integral_add h12 (hS₂ π),
      integral_add (f := fun _ ↦ f 0 0) (g := S₁) (integrable_const _) (hS₁ π),
      integral_const, probReal_univ, one_smul]
  rw [hexpand π₁, hexpand π₂]
  have h1_eq : (∫ p, S₁ p ∂π₁) = ∫ p, S₁ p ∂π₂ := by
    let g₁ : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range n,
      (f (((i : ℝ) + 1) / n) 0 - f ((i : ℝ) / n) 0) * unitRamp n i x
    have hg₁ : Continuous g₁ := continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (continuous_unitRamp n i)
    have hcomp (π : Measure (ℝ × ℝ)) : (∫ p, S₁ p ∂π) = ∫ x, g₁ x ∂π.fst := by
      rw [Measure.fst, integral_map measurable_fst.aemeasurable hg₁.aestronglyMeasurable]
    rw [hcomp π₁, hcomp π₂, hfst]
  have h2_eq : (∫ p, S₂ p ∂π₁) = ∫ p, S₂ p ∂π₂ := by
    let g₂ : ℝ → ℝ := fun y ↦ ∑ j ∈ Finset.range n,
      (f 0 (((j : ℝ) + 1) / n) - f 0 ((j : ℝ) / n)) * unitRamp n j y
    have hg₂ : Continuous g₂ := continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_unitRamp n j)
    have hcomp (π : Measure (ℝ × ℝ)) : (∫ p, S₂ p ∂π) = ∫ y, g₂ y ∂π.snd := by
      rw [Measure.snd, integral_map measurable_snd.aemeasurable hg₂.aestronglyMeasurable]
    rw [hcomp π₁, hcomp π₂, hsnd]
  have h3_le : (∫ p, S₃ p ∂π₁) ≤ ∫ p, S₃ p ∂π₂ := by
    have hsum_int (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
        (∫ p, S₃ p ∂π) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          Δ i j * ∫ p, unitRamp n i p.1 * unitRamp n j p.2 ∂π := by
      dsimp only [S₃]
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (integrable_unitRamp_mul hn i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (integrable_unitRamp_mul hn i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [hsum_int π₁, hsum_int π₂]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hΔ : 0 ≤ Δ i j := by
      linarith [hfsm (div_le_div_of_nonneg_right (by linarith : (i : ℝ) ≤ (i : ℝ) + 1) hn'.le)
        (div_le_div_of_nonneg_right (by linarith : (j : ℝ) ≤ (j : ℝ) + 1) hn'.le)]
    exact mul_le_mul_of_nonneg_left (integral_unitRamp_mul_le hfst hsnd hcdf hn i j) hΔ
  linarith

private lemma integrable_bilinearInterp (f : ℝ → ℝ → ℝ) {n : ℕ} (hn : 0 < n)
    (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    Integrable (fun p : ℝ × ℝ ↦ bilinearInterp f n p.1 p.2) π := by
  unfold bilinearInterp
  exact (((integrable_const _).add
    (integrable_finsetSum _ fun i _ ↦
      (integrable_unitRamp_comp hn i continuous_fst).const_mul _)).add
    (integrable_finsetSum _ fun j _ ↦
      (integrable_unitRamp_comp hn j continuous_snd).const_mul _)).add
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_unitRamp_mul hn i j).const_mul _)

/-- **Müller–Scarsini characterization** of the bivariate supermodular stochastic order on
`[0, 1]²`: two probability measures `π₁, π₂` supported almost everywhere on `[0, 1]²` with equal
marginals satisfy `SupermodularOrder π₁ π₂` if and only if `jointCdf π₁ x y ≤ jointCdf π₂ x y` for
all `x, y : ℝ`. -/
theorem supermodularOrder_iff_jointCdf_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hsupp₁ : ∀ᵐ p ∂π₁, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hsupp₂ : ∀ᵐ p ∂π₂, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd) :
    SupermodularOrder π₁ π₂ ↔ ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y := by
  refine ⟨fun h x y ↦ h.jointCdf_le x y, fun hcdf f hfc hfsm hf₁ hf₂ ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn, happrox⟩ := exists_bilinearInterp_approx hfc (half_pos hε)
  have hf₁' : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) π₁ := hf₁
  have hf₂' : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) π₂ := hf₂
  have hbi₁ : Integrable (fun p : ℝ × ℝ ↦ bilinearInterp f n p.1 p.2) π₁ :=
    integrable_bilinearInterp f hn π₁
  have hbi₂ : Integrable (fun p : ℝ × ℝ ↦ bilinearInterp f n p.1 p.2) π₂ :=
    integrable_bilinearInterp f hn π₂
  have hbi₁_add : Integrable (fun p : ℝ × ℝ ↦ bilinearInterp f n p.1 p.2 + ε / 2) π₁ :=
    hbi₁.add (integrable_const (ε / 2))
  have hf₂_add : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2 + ε / 2) π₂ :=
    hf₂'.add (integrable_const (ε / 2))
  have h1 : (∫ p, f p.1 p.2 ∂π₁) ≤ (∫ p, bilinearInterp f n p.1 p.2 ∂π₁) + ε / 2 := by
    have hle : (fun p : ℝ × ℝ ↦ f p.1 p.2) ≤ᵐ[π₁] fun p ↦ bilinearInterp f n p.1 p.2 + ε / 2 :=
      hsupp₁.mono fun p hp ↦ by linarith [(abs_le.mp (happrox p hp)).1]
    have hint := integral_mono_ae hf₁' hbi₁_add hle
    rwa [integral_add hbi₁ (integrable_const (ε / 2)), integral_const, probReal_univ,
      one_smul] at hint
  have h2 : (∫ p, bilinearInterp f n p.1 p.2 ∂π₂) ≤ (∫ p, f p.1 p.2 ∂π₂) + ε / 2 := by
    have hle : (fun p : ℝ × ℝ ↦ bilinearInterp f n p.1 p.2) ≤ᵐ[π₂] fun p ↦ f p.1 p.2 + ε / 2 :=
      hsupp₂.mono fun p hp ↦ by linarith [(abs_le.mp (happrox p hp)).2]
    have hint := integral_mono_ae hbi₂ hf₂_add hle
    rwa [integral_add hf₂' (integrable_const (ε / 2)), integral_const, probReal_univ,
      one_smul] at hint
  linarith [integral_bilinearInterp_le hfst hsnd hcdf hfsm hn]

end Supermodular2D

/-! ### 2. Quadratic Cost Comparison and Equality Rigidity -/

section QuadraticCostRigidity

private lemma memLp_of_map_eq {π₁ π₂ : Measure (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ)
    (heq : π₁.map φ = π₂.map φ) (hL2 : MemLp φ 2 π₁) : MemLp φ 2 π₂ := by
  have hid : MemLp (id : ℝ → ℝ) 2 (π₁.map φ) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hφ.aemeasurable).mpr hL2
  rw [heq] at hid
  exact (memLp_map_measure_iff aestronglyMeasurable_id hφ.aemeasurable).mp hid

private lemma integral_sub_sq_sub_eq_two_mul_integral_jointCdf_sub
    {π₁ π₂ : Measure (ℝ × ℝ)} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hL2_fst : MemLp Prod.fst 2 π₁) (hL2_snd : MemLp Prod.snd 2 π₁) :
    (∫ p, (p.1 - p.2) ^ 2 ∂π₁) - (∫ p, (p.1 - p.2) ^ 2 ∂π₂) =
      2 * ∫ p : ℝ × ℝ, (jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2) := by
  have hL2_fst₂ : MemLp Prod.fst 2 π₂ := memLp_of_map_eq measurable_fst hfst hL2_fst
  have hL2_snd₂ : MemLp Prod.snd 2 π₂ := memLp_of_map_eq measurable_snd hsnd hL2_snd
  have hexpand (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
      (hf : MemLp Prod.fst 2 π) (hs : MemLp Prod.snd 2 π) :
      (∫ p, (p.1 - p.2) ^ 2 ∂π) =
        (∫ x, x ^ 2 ∂π.fst) + (∫ y, y ^ 2 ∂π.snd) -
          2 * (cov[Prod.fst, Prod.snd; π] + (∫ x, x ∂π.fst) * (∫ y, y ∂π.snd)) := by
    have hfun : (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) =
        fun p ↦ (p.1 ^ 2 + p.2 ^ 2) - 2 * (p.1 * p.2) := funext fun p ↦ by ring
    rw [hfun, integral_sub (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
        (g := fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2))
        (hf.integrable_sq.add hs.integrable_sq) ((hf.integrable_mul hs).const_mul 2),
      integral_add hf.integrable_sq hs.integrable_sq, integral_const_mul]
    have hcov := covariance_eq_sub hf hs
    dsimp only [Pi.mul_apply] at hcov
    have hm1 : (∫ p, p.1 ^ 2 ∂π) = ∫ x, x ^ 2 ∂π.fst := by
      rw [Measure.fst, integral_map measurable_fst.aemeasurable (by fun_prop)]
    have hm2 : (∫ p, p.2 ^ 2 ∂π) = ∫ y, y ^ 2 ∂π.snd := by
      rw [Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop)]
    have hf1 : (∫ p, p.1 ∂π) = ∫ x, x ∂π.fst := by
      rw [Measure.fst,
        integral_map measurable_fst.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
    have hf2 : (∫ p, p.2 ∂π) = ∫ y, y ∂π.snd := by
      rw [Measure.snd,
        integral_map measurable_snd.aemeasurable (f := fun y : ℝ ↦ y) aestronglyMeasurable_id]
    rw [hm1, hm2, ← hf1, ← hf2]; linarith
  rw [hexpand π₁ hL2_fst hL2_snd, hexpand π₂ hL2_fst₂ hL2_snd₂, hfst, hsnd,
    covariance_fst_snd_eq_integral_jointCdf_sub hL2_fst hL2_snd,
    covariance_fst_snd_eq_integral_jointCdf_sub hL2_fst₂ hL2_snd₂]
  have hsub_int :
      (∫ p : ℝ × ℝ, (jointCdf π₂ p.1 p.2 - cdf π₂.fst p.1 * cdf π₂.snd p.2)) -
      (∫ p : ℝ × ℝ, (jointCdf π₁ p.1 p.2 - cdf π₁.fst p.1 * cdf π₁.snd p.2)) =
      ∫ p : ℝ × ℝ, (jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2) := by
    rw [← integral_sub (integrable_jointCdf_sub hL2_fst₂ hL2_snd₂)
      (integrable_jointCdf_sub hL2_fst hL2_snd)]
    congr 1; ext p; rw [hfst, hsnd]; ring
  linarith

private lemma eq_of_jointCdf_ae_eq {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (h_ae : ∀ᵐ p : ℝ × ℝ ∂volume, jointCdf π₂ p.1 p.2 = jointCdf π₁ p.1 p.2) :
    π₁ = π₂ := by
  refine eq_of_jointCdf_eq fun x₀ y₀ ↦ ?_
  have hex (n : ℕ) : ∃ p ∈ Set.Ioo (x₀ + 1 / (2 : ℝ) ^ (n + 1)) (x₀ + 1 / (2 : ℝ) ^ n) ×ˢ
      Set.Ioo (y₀ + 1 / (2 : ℝ) ^ (n + 1)) (y₀ + 1 / (2 : ℝ) ^ n),
      jointCdf π₂ p.1 p.2 = jointCdf π₁ p.1 p.2 := by
    have hlt : (1 : ℝ) / (2 : ℝ) ^ (n + 1) < 1 / (2 : ℝ) ^ n := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [pow_succ]; exact one_div_lt_one_div_of_lt hpos (by linarith)
    by_contra hnone; push Not at hnone
    have hvol_zero : volume (Set.Ioo (x₀ + 1 / (2 : ℝ) ^ (n + 1)) (x₀ + 1 / (2 : ℝ) ^ n) ×ˢ
        Set.Ioo (y₀ + 1 / (2 : ℝ) ^ (n + 1)) (y₀ + 1 / (2 : ℝ) ^ n)) = 0 :=
      measure_mono_null (fun p hp ↦ hnone p hp) (ae_iff.mp h_ae)
    have hvol_pos : 0 < volume (Set.Ioo (x₀ + 1 / (2 : ℝ) ^ (n + 1)) (x₀ + 1 / (2 : ℝ) ^ n) ×ˢ
        Set.Ioo (y₀ + 1 / (2 : ℝ) ^ (n + 1)) (y₀ + 1 / (2 : ℝ) ^ n)) := by
      change 0 < (volume : Measure ℝ).prod (volume : Measure ℝ) _
      rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
        (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact hvol_pos.ne' hvol_zero
  choose p hp_mem hp_eq using hex
  let u : ℕ → ℝ := fun n ↦ (p n).1; let v : ℕ → ℝ := fun n ↦ (p n).2
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun n ↦
    ((hp_mem (n + 1)).1.2.trans (hp_mem n).1.1).le
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun n ↦
    ((hp_mem (n + 1)).2.2.trans (hp_mem n).2.1).le
  have hpow : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hu_lim : Tendsto u atTop (𝓝 x₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := x₀)).add hpow)
      (fun n ↦ by linarith [(hp_mem n).1.1, show (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1) by positivity])
      (fun n ↦ (hp_mem n).1.2.le)
  have hv_lim : Tendsto v atTop (𝓝 y₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using (tendsto_const_nhds (x := y₀)).add hpow)
      (fun n ↦ by linarith [(hp_mem n).2.1, show (0 : ℝ) < 1 / (2 : ℝ) ^ (n + 1) by positivity])
      (fun n ↦ (hp_mem n).2.2.le)
  have hlim₁ := tendsto_jointCdf_of_antitone π₁ hu_anti hv_anti hu_lim hv_lim
  have hlim₂ := tendsto_jointCdf_of_antitone π₂ hu_anti hv_anti hu_lim hv_lim
  rw [show (fun n ↦ jointCdf π₂ (u n) (v n)) = fun n ↦ jointCdf π₁ (u n) (v n) from
    funext hp_eq] at hlim₂
  exact tendsto_nhds_unique hlim₁ hlim₂

/-- **Quadratic cost comparison under bivariate CDF dominance**: if probability measures `π₁, π₂`
on `ℝ × ℝ` have equal marginals, finite second moments, and `jointCdf π₁ x y ≤ jointCdf π₂ x y` for
all `x, y : ℝ`, then `∫ p, (p.1 - p.2) ^ 2 ∂π₂ ≤ ∫ p, (p.1 - p.2) ^ 2 ∂π₁`. -/
theorem integral_sub_sq_le_of_jointCdf_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hL2_fst : MemLp Prod.fst 2 π₁) (hL2_snd : MemLp Prod.snd 2 π₁)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y) :
    (∫ p, (p.1 - p.2) ^ 2 ∂π₂) ≤ ∫ p, (p.1 - p.2) ^ 2 ∂π₁ := by
  have hdiff := integral_sub_sq_sub_eq_two_mul_integral_jointCdf_sub hfst hsnd hL2_fst hL2_snd
  have hnn : 0 ≤ ∫ p : ℝ × ℝ, (jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2) :=
    integral_nonneg fun p ↦ sub_nonneg.mpr (hcdf p.1 p.2)
  linarith

/-- **Quadratic cost equality rigidity under bivariate CDF dominance**: if probability measures
`π₁, π₂` on `ℝ × ℝ` have equal marginals, finite second moments, and
`jointCdf π₁ x y ≤ jointCdf π₂ x y` for all `x, y : ℝ`, then
`∫ p, (p.1 - p.2) ^ 2 ∂π₂ = ∫ p, (p.1 - p.2) ^ 2 ∂π₁` holds if and only if `π₁ = π₂`. -/
theorem integral_sub_sq_eq_iff_eq_of_jointCdf_le {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hL2_fst : MemLp Prod.fst 2 π₁) (hL2_snd : MemLp Prod.snd 2 π₁)
    (hcdf : ∀ x y, jointCdf π₁ x y ≤ jointCdf π₂ x y) :
    (∫ p, (p.1 - p.2) ^ 2 ∂π₂) = ∫ p, (p.1 - p.2) ^ 2 ∂π₁ ↔ π₁ = π₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hL2_fst₂ : MemLp Prod.fst 2 π₂ := memLp_of_map_eq measurable_fst hfst hL2_fst
  have hL2_snd₂ : MemLp Prod.snd 2 π₂ := memLp_of_map_eq measurable_snd hsnd hL2_snd
  have hdiff := integral_sub_sq_sub_eq_two_mul_integral_jointCdf_sub hfst hsnd hL2_fst hL2_snd
  have hint_zero : ∫ p : ℝ × ℝ, (jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2) = 0 := by linarith
  have hint : Integrable (fun p : ℝ × ℝ ↦ jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2) volume :=
    ((integrable_jointCdf_sub hL2_fst₂ hL2_snd₂).sub
      (integrable_jointCdf_sub hL2_fst hL2_snd)).congr (ae_of_all _ fun p ↦ by
        dsimp only [Pi.sub_apply]; rw [hfst, hsnd]; ring)
  have hnn : 0 ≤ fun p : ℝ × ℝ ↦ jointCdf π₂ p.1 p.2 - jointCdf π₁ p.1 p.2 :=
    fun p ↦ sub_nonneg.mpr (hcdf p.1 p.2)
  exact eq_of_jointCdf_ae_eq
    (((integral_eq_zero_iff_of_nonneg hnn hint).mp hint_zero).mono fun _ hp ↦ sub_eq_zero.mp hp)

private lemma memLp_coords_of_ae_mem_Icc {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (hsupp : ∀ᵐ p ∂π, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1) :
    MemLp Prod.fst 2 π ∧ MemLp Prod.snd 2 π :=
  ⟨MemLp.of_bound measurable_fst.aestronglyMeasurable 1 (hsupp.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.1.1]; exact hp.1.2),
   MemLp.of_bound measurable_snd.aestronglyMeasurable 1 (hsupp.mono fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hp.2.1]; exact hp.2.2)⟩

/-- Quadratic cost comparison for probability measures on `[0, 1]²` with equal marginals ordered
by `ProbabilityTheory.SupermodularOrder`. -/
theorem integral_sub_sq_le_of_supermodularOrder {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hsupp₁ : ∀ᵐ p ∂π₁, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hsm : SupermodularOrder π₁ π₂) :
    (∫ p, (p.1 - p.2) ^ 2 ∂π₂) ≤ ∫ p, (p.1 - p.2) ^ 2 ∂π₁ :=
  integral_sub_sq_le_of_jointCdf_le hfst hsnd (memLp_coords_of_ae_mem_Icc hsupp₁).1
    (memLp_coords_of_ae_mem_Icc hsupp₁).2 (fun x y ↦ hsm.jointCdf_le x y)

/-- Quadratic cost equality rigidity for probability measures on `[0, 1]²` with equal marginals
ordered by `ProbabilityTheory.SupermodularOrder`. -/
theorem integral_sub_sq_eq_iff_eq_of_supermodularOrder {π₁ π₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hsupp₁ : ∀ᵐ p ∂π₁, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hsm : SupermodularOrder π₁ π₂) :
    (∫ p, (p.1 - p.2) ^ 2 ∂π₂) = ∫ p, (p.1 - p.2) ^ 2 ∂π₁ ↔ π₁ = π₂ :=
  integral_sub_sq_eq_iff_eq_of_jointCdf_le hfst hsnd (memLp_coords_of_ae_mem_Icc hsupp₁).1
    (memLp_coords_of_ae_mem_Icc hsupp₁).2 (fun x y ↦ hsm.jointCdf_le x y)

end QuadraticCostRigidity

/-! ### 3. Stop-Loss Minimum Characterization and Law Uniqueness for Convex Order -/

section StopLossMinAndUniqueness

/-- For any probability measure `μ` on `ℝ` with finite first moment and any `w : ℝ`,
`∫ y, min y w ∂μ = (∫ y, y ∂μ) - callPriceMeasure μ w`. -/
theorem integral_min_eq_sub_callPriceMeasure {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ) (w : ℝ) :
    (∫ y, min y w ∂μ) = (∫ y, y ∂μ) - callPriceMeasure μ w := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hmin : (fun y : ℝ ↦ min y w) = fun y ↦ y - callPayoff w y := funext fun y ↦ by
    rw [callPayoff_apply]
    rcases le_total y w with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
  rw [hmin, integral_sub (f := fun y : ℝ ↦ y) (g := callPayoff w) hμ.integrable_id
      (integrable_callPayoff_of_integrable_id hμ.integrable_id w), callPriceMeasure_apply]

/-- **Stop-loss minimum characterization of convex order**: for probability measures `μ, ν` on `ℝ`
with finite first moments and equal means `∫ y, y ∂μ = ∫ y, y ∂ν`, `ConvexOrder μ ν` holds if and
only if `∫ y, min y w ∂ν ≤ ∫ y, min y w ∂μ` for all `w : ℝ`. -/
theorem convexOrder_iff_forall_integral_min_ge {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν) :
    ConvexOrder μ ν ↔ ∀ w : ℝ, (∫ y, min y w ∂ν) ≤ ∫ y, min y w ∂μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [convexOrder_iff_isCallConvexOrder, isCallConvexOrder_iff]
  simp only [hμ.integrable_id, hν.integrable_id, hmean, true_and]
  refine forall_congr' fun w ↦ ?_
  rw [integral_min_eq_sub_callPriceMeasure hμ w, integral_min_eq_sub_callPriceMeasure hν w, hmean]
  constructor <;> intro h <;> linarith

/-- **Interval-integral survival representation of call prices**: for a probability measure `μ` on
`ℝ` with finite first moment and `a ≤ b`,
`callPriceMeasure μ a - callPriceMeasure μ b = ∫ t in a..b, (1 - cdf μ t)`. -/
theorem callPriceMeasure_sub_eq_intervalIntegral {μ : Measure ℝ} (hμ : HasFiniteFirstMoment μ)
    {a b : ℝ} (hab : a ≤ b) :
    callPriceMeasure μ a - callPriceMeasure μ b = ∫ t in a..b, (1 - cdf μ t) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  rw [intervalIntegral.integral_of_le hab]
  let ν : Measure ℝ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict_Ioc a b
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  let H : ℝ × ℝ → ℝ := S.indicator (1 : ℝ × ℝ → ℝ)
  have hH : Integrable H (ν.prod μ) :=
    Integrable.of_bound (measurable_const.indicator hS).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by by_cases hp : p ∈ S <;> simp [H, hp])
  have hfub := (integral_prod H hH).symm.trans (integral_prod_symm H hH)
  have hlhs : (∫ t, (∫ y, H (t, y) ∂μ) ∂ν) = ∫ t in Set.Ioc a b, (1 - cdf μ t) := by
    refine integral_congr_ae (ae_of_all ν fun t ↦ ?_)
    dsimp only
    have hset : (fun y : ℝ ↦ H (t, y)) = (Set.Ioi t).indicator (1 : ℝ → ℝ) := by
      ext y; by_cases hty : t < y <;> simp [H, S, hty]
    rw [hset, integral_indicator_one measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hrhs : (∫ y, (∫ t, H (t, y) ∂ν) ∂μ) = callPriceMeasure μ a - callPriceMeasure μ b := by
    rw [callPriceMeasure_apply, callPriceMeasure_apply,
      ← integral_sub (integrable_callPayoff_of_integrable_id hμ.integrable_id a)
        (integrable_callPayoff_of_integrable_id hμ.integrable_id b)]
    refine integral_congr_ae (ae_of_all μ fun y ↦ ?_)
    dsimp only
    have hset : (fun t : ℝ ↦ H (t, y)) = (Set.Iio y).indicator (1 : ℝ → ℝ) := by
      ext t; by_cases hty : t < y <;> simp [H, S, hty]
    rw [hset, integral_indicator_one measurableSet_Iio, measureReal_def,
      Measure.restrict_apply measurableSet_Iio, Set.inter_comm, volume_real_Ioc_inter_Iio hab]
    rcases le_or_gt y a with hya | hay
    · rw [max_eq_right (sub_nonpos.mpr hya), min_eq_left (sub_nonneg.mpr hab),
        callPayoff_of_le hya, callPayoff_of_le (hya.trans hab), sub_self]
    · rcases le_or_gt y b with hyb | hby
      · rw [max_eq_left (sub_nonneg.mpr hay.le), min_eq_left (by linarith),
          callPayoff_of_ge hay.le, callPayoff_of_le hyb, sub_zero]
      · rw [max_eq_left (sub_nonneg.mpr (hab.trans hby.le)), min_eq_right (by linarith),
          callPayoff_of_ge (hab.trans hby.le), callPayoff_of_ge hby.le]; ring
  exact hrhs.symm.trans (hfub.symm.trans hlhs)

/-- **Law uniqueness from call-price transforms**: two probability measures on `ℝ` with finite first
moments and identical call-price transforms `callPriceMeasure μ x = callPriceMeasure ν x` for all
`x : ℝ` are equal. -/
theorem eq_of_forall_callPriceMeasure_eq {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (h : ∀ x : ℝ, callPriceMeasure μ x = callPriceMeasure ν x) : μ = ν := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine Measure.eq_of_cdf μ ν (StieltjesFunction.ext fun x ↦ ?_)
  have hlim (ξ : Measure ℝ) (hξ : HasFiniteFirstMoment ξ) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
          (callPriceMeasure ξ x - callPriceMeasure ξ (x + 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (1 - cdf ξ x)) := by
    have : IsProbabilityMeasure ξ := hξ.isProbabilityMeasure
    let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hδ_pos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hbounds (n : ℕ) :
        1 - cdf ξ (x + δ n) ≤
          ((n : ℝ) + 1) * (callPriceMeasure ξ x - callPriceMeasure ξ (x + δ n)) ∧
        ((n : ℝ) + 1) * (callPriceMeasure ξ x - callPriceMeasure ξ (x + δ n)) ≤
          1 - cdf ξ x := by
      have hab : x ≤ x + δ n := by linarith [hδ_pos n]
      rw [callPriceMeasure_sub_eq_intervalIntegral hξ hab, intervalIntegral.integral_of_le hab]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc x (x + δ n))) :=
        isFiniteMeasure_restrict_Ioc _ _
      have hint : Integrable (fun t ↦ 1 - cdf ξ t) (volume.restrict (Set.Ioc x (x + δ n))) :=
        Integrable.of_bound (measurable_const.sub (monotone_cdf ξ).measurable).aestronglyMeasurable
          1 (ae_of_all _ fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (cdf_le_one ξ t))]
            linarith [cdf_nonneg ξ t])
      have hfin_Ioc : volume (Set.Ioc x (x + δ n)) ≠ ⊤ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      have hlo : δ n * (1 - cdf ξ (x + δ n)) ≤ ∫ t in Set.Ioc x (x + δ n), (1 - cdf ξ t) := by
        simpa only [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          add_sub_cancel_left, ENNReal.toReal_ofReal (hδ_pos n).le] using
          setIntegral_mono_on (integrableOn_const (hs := hfin_Ioc)) hint measurableSet_Ioc
            fun t ht ↦ sub_le_sub_left (monotone_cdf ξ ht.2) 1
      have hhi : (∫ t in Set.Ioc x (x + δ n), (1 - cdf ξ t)) ≤ δ n * (1 - cdf ξ x) := by
        simpa only [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
          add_sub_cancel_left, ENNReal.toReal_ofReal (hδ_pos n).le] using
          setIntegral_mono_on hint (integrableOn_const (hs := hfin_Ioc)) measurableSet_Ioc
            fun t ht ↦ sub_le_sub_left (monotone_cdf ξ ht.1.le) 1
      have hmul : ((n : ℝ) + 1) * δ n = 1 := by dsimp [δ]; field_simp
      have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      exact ⟨by have := mul_le_mul_of_nonneg_left hlo hn1; rwa [← mul_assoc, hmul, one_mul] at this,
        by have := mul_le_mul_of_nonneg_left hhi hn1; rwa [← mul_assoc, hmul, one_mul] at this⟩
    have hx_tend : Tendsto (fun n : ℕ ↦ x + δ n) atTop (𝓝[≥] x) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [add_zero] using
            (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun n ↦ show x ≤ x + δ n by linarith [hδ_pos n]⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds.sub (((cdf ξ).right_continuous x).tendsto.comp hx_tend))
      tendsto_const_nhds (fun n ↦ (hbounds n).1) (fun n ↦ (hbounds n).2)
  have hlim_μ := hlim μ hμ
  simp_rw [h] at hlim_μ
  linarith [tendsto_nhds_unique hlim_μ (hlim ν hν)]

/-- **Law uniqueness from stop-loss minimum transforms**: two probability measures on `ℝ` with
finite first moments, equal means, and `∫ y, min y w ∂μ = ∫ y, min y w ∂ν` for all `w : ℝ` are
equal. -/
theorem eq_of_forall_integral_min_eq {μ ν : Measure ℝ}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hmean : ∫ y, y ∂μ = ∫ y, y ∂ν)
    (hmin : ∀ w : ℝ, ∫ y, min y w ∂μ = ∫ y, min y w ∂ν) : μ = ν := by
  refine eq_of_forall_callPriceMeasure_eq hμ hν fun w ↦ ?_
  have hw := hmin w
  rw [integral_min_eq_sub_callPriceMeasure hμ w, integral_min_eq_sub_callPriceMeasure hν w,
    hmean] at hw
  linarith

end StopLossMinAndUniqueness

/-! ### 4. Conditional Convex Order and Supermodular Characterization -/

section ConditionalConvexOrder

/-- Two measures `μ₁, μ₂` on `ℝ` together with bivariate kernels `K₁, K₂ : ℝ → ℝ → ℝ` stand in the
**conditional convex order** (`CondConvexOrder μ₁ μ₂ K₁ K₂`) if for every `y : ℝ`, the pushforward
laws satisfy `ConvexOrder (μ₁.map fun u ↦ K₁ u y) (μ₂.map fun u ↦ K₂ u y)`. -/
def CondConvexOrder (μ₁ μ₂ : Measure ℝ) (K₁ K₂ : ℝ → ℝ → ℝ) : Prop :=
  ∀ y : ℝ, ConvexOrder (μ₁.map fun u ↦ K₁ u y) (μ₂.map fun u ↦ K₂ u y)

/-- Definitional unfolding of `ProbabilityTheory.CondConvexOrder`. -/
lemma condConvexOrder_def (μ₁ μ₂ : Measure ℝ) (K₁ K₂ : ℝ → ℝ → ℝ) :
    CondConvexOrder μ₁ μ₂ K₁ K₂ =
      (∀ y : ℝ, ConvexOrder (μ₁.map fun u ↦ K₁ u y) (μ₂.map fun u ↦ K₂ u y)) := by
  rfl

/-- Characterization of `ProbabilityTheory.CondConvexOrder`. -/
@[simp, grind =]
lemma condConvexOrder_iff {μ₁ μ₂ : Measure ℝ} {K₁ K₂ : ℝ → ℝ → ℝ} :
    CondConvexOrder μ₁ μ₂ K₁ K₂ ↔
      ∀ y : ℝ, ConvexOrder (μ₁.map fun u ↦ K₁ u y) (μ₂.map fun u ↦ K₂ u y) := by
  rfl

/-- Reflexivity of `ProbabilityTheory.CondConvexOrder` when every conditional law has a finite
first moment. -/
lemma CondConvexOrder.refl {μ : Measure ℝ} {K : ℝ → ℝ → ℝ}
    (h : ∀ y : ℝ, HasFiniteFirstMoment (μ.map fun u ↦ K u y)) :
    CondConvexOrder μ μ K K :=
  fun y ↦ ConvexOrder.refl (h y)

/-- Transitivity of `ProbabilityTheory.CondConvexOrder`. -/
theorem CondConvexOrder.trans {μ₁ μ₂ μ₃ : Measure ℝ} {K₁ K₂ K₃ : ℝ → ℝ → ℝ}
    (h₁₂ : CondConvexOrder μ₁ μ₂ K₁ K₂) (h₂₃ : CondConvexOrder μ₂ μ₃ K₂ K₃) :
    CondConvexOrder μ₁ μ₃ K₁ K₃ :=
  fun y ↦ (h₁₂ y).trans (h₂₃ y)

private lemma hasFiniteFirstMoment_map_of_mem_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hgm : Measurable g) (hg01 : ∀ u, g u ∈ Set.Icc (0 : ℝ) 1) :
    HasFiniteFirstMoment (μ.map g) := by
  rw [hasFiniteFirstMoment_iff]
  refine ⟨inferInstance, ?_⟩
  rw [integrable_map_measure aestronglyMeasurable_id hgm.aemeasurable]
  exact Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all μ fun u ↦ by
    rw [Function.id_comp, Real.norm_eq_abs, abs_of_nonneg (hg01 u).1]; exact (hg01 u).2)

private lemma integral_min_map_eq {μ : Measure ℝ} {g : ℝ → ℝ} (hgm : Measurable g) (w : ℝ) :
    (∫ x, min x w ∂(μ.map g)) = ∫ u, min (g u) w ∂μ :=
  integral_map hgm.aemeasurable (continuous_id.min continuous_const).aestronglyMeasurable

private lemma integral_min_eq_const_of_le_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hg01 : ∀ u, g u ∈ Set.Icc (0 : ℝ) 1) {w : ℝ} (hw : w ≤ 0) :
    (∫ u, min (g u) w ∂μ) = w := by
  rw [show (fun u ↦ min (g u) w) = fun _ ↦ w from funext fun u ↦ min_eq_right (hw.trans (hg01 u).1),
    integral_const, probReal_univ, one_smul]

private lemma integral_min_eq_integral_of_one_le {μ : Measure ℝ}
    {g : ℝ → ℝ} (hg01 : ∀ u, g u ∈ Set.Icc (0 : ℝ) 1) {w : ℝ} (hw : 1 ≤ w) :
    (∫ u, min (g u) w ∂μ) = ∫ u, g u ∂μ := by
  rw [show (fun u ↦ min (g u) w) = g from funext fun u ↦ min_eq_left ((hg01 u).2.trans hw)]

/-- **Stop-loss minimum characterization of conditional convex order**: for probability measures
`μ₁, μ₂` on `ℝ` and measurable `[0, 1]`-valued kernels `K₁, K₂` with equal conditional expectations
`∀ y, ∫ u, K₁ u y ∂μ₁ = ∫ u, K₂ u y ∂μ₂`, `CondConvexOrder μ₁ μ₂ K₁ K₂` holds if and only if
`∫ u, min (K₂ u y) v ∂μ₂ ≤ ∫ u, min (K₁ u y) v ∂μ₁` for all `y : ℝ` and `v ∈ [0, 1]`. -/
theorem condConvexOrder_iff_forall_integral_min_ge {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : ∀ y, Measurable fun u ↦ K₁ u y) (hK₂m : ∀ y, Measurable fun u ↦ K₂ u y)
    (hK₁01 : ∀ y u, K₁ u y ∈ Set.Icc (0 : ℝ) 1) (hK₂01 : ∀ y u, K₂ u y ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ y : ℝ, ∫ u, K₁ u y ∂μ₁ = ∫ u, K₂ u y ∂μ₂) :
    CondConvexOrder μ₁ μ₂ K₁ K₂ ↔
      ∀ y : ℝ, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        (∫ u, min (K₂ u y) v ∂μ₂) ≤ ∫ u, min (K₁ u y) v ∂μ₁ := by
  rw [condConvexOrder_iff]
  refine forall_congr' fun y ↦ ?_
  have h1 := hasFiniteFirstMoment_map_of_mem_Icc (μ := μ₁) (hK₁m y) (hK₁01 y)
  have h2 := hasFiniteFirstMoment_map_of_mem_Icc (μ := μ₂) (hK₂m y) (hK₂01 y)
  have hm : ∫ x, x ∂(μ₁.map fun u ↦ K₁ u y) = ∫ x, x ∂(μ₂.map fun u ↦ K₂ u y) := by
    rw [integral_map (hK₁m y).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
      integral_map (hK₂m y).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id, hmean y]
  rw [convexOrder_iff_forall_integral_min_ge h1 h2 hm]
  simp_rw [integral_min_map_eq (hK₁m y), integral_min_map_eq (hK₂m y)]
  refine ⟨fun h v _ ↦ h v, fun h w ↦ ?_⟩
  rcases le_or_gt w 0 with hw0 | hw0
  · rw [integral_min_eq_const_of_le_zero (hK₁01 y) hw0,
      integral_min_eq_const_of_le_zero (hK₂01 y) hw0]
  · rcases le_or_gt w 1 with hw1 | hw1
    · exact h w ⟨hw0.le, hw1⟩
    · rw [integral_min_eq_integral_of_one_le (hK₁01 y) hw1.le,
        integral_min_eq_integral_of_one_le (hK₂01 y) hw1.le, hmean y]

/-- **Bivariate CDF characterization of conditional convex order**: when bivariate measures `π₁, π₂`
satisfy `jointCdf πᵢ y v = ∫ u, min (Kᵢ u y) v ∂μᵢ` for all `y : ℝ` and `v ∈ [0, 1]`,
`CondConvexOrder μ₁ μ₂ K₁ K₂` holds if and only if `jointCdf π₂ y v ≤ jointCdf π₁ y v` on
`ℝ × [0, 1]`. -/
theorem condConvexOrder_iff_jointCdf_le {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : ∀ y, Measurable fun u ↦ K₁ u y) (hK₂m : ∀ y, Measurable fun u ↦ K₂ u y)
    (hK₁01 : ∀ y u, K₁ u y ∈ Set.Icc (0 : ℝ) 1) (hK₂01 : ∀ y u, K₂ u y ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ y : ℝ, ∫ u, K₁ u y ∂μ₁ = ∫ u, K₂ u y ∂μ₂)
    {π₁ π₂ : Measure (ℝ × ℝ)}
    (hπ₁ : ∀ y : ℝ, ∀ v ∈ Set.Icc (0 : ℝ) 1, jointCdf π₁ y v = ∫ u, min (K₁ u y) v ∂μ₁)
    (hπ₂ : ∀ y : ℝ, ∀ v ∈ Set.Icc (0 : ℝ) 1, jointCdf π₂ y v = ∫ u, min (K₂ u y) v ∂μ₂) :
    CondConvexOrder μ₁ μ₂ K₁ K₂ ↔
      ∀ y : ℝ, ∀ v ∈ Set.Icc (0 : ℝ) 1, jointCdf π₂ y v ≤ jointCdf π₁ y v := by
  rw [condConvexOrder_iff_forall_integral_min_ge hK₁m hK₂m hK₁01 hK₂01 hmean]
  exact forall_congr' fun y ↦ forall_congr' fun v ↦ imp_congr_right fun hv ↦ by
    rw [hπ₁ y v hv, hπ₂ y v hv]

private lemma jointCdf_eq_zero_of_snd_lt_zero {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (hsupp : ∀ᵐ p ∂π, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    {y v : ℝ} (hv : v < 0) : jointCdf π y v = 0 := by
  rw [jointCdf_def, measureReal_eq_zero_iff]
  refine measure_mono_null (s := Set.Iic y ×ˢ Set.Iic v)
    (t := {p : ℝ × ℝ | ¬ (p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)}) ?_ (ae_iff.mp hsupp)
  rintro ⟨a, b⟩ ⟨_, hbv⟩ ⟨_, hb01⟩
  have hbv' : b ≤ v := hbv
  linarith [hb01.1]

private lemma jointCdf_eq_cdf_fst_of_one_le_snd {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (hsupp : ∀ᵐ p ∂π, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    {y v : ℝ} (hv : 1 ≤ v) : jointCdf π y v = cdf π.fst y := by
  rw [jointCdf_def, cdf_eq_real, Measure.fst,
    map_measureReal_apply measurable_fst measurableSet_Iic, ← Set.prod_univ]
  refine measureReal_congr ?_
  filter_upwards [hsupp] with p hp
  exact ⟨fun h ↦ ⟨h.1, trivial⟩, fun h ↦ ⟨h.1, hp.2.2.trans hv⟩⟩

/-- **Supermodular characterization of conditional convex order**: when `π₁, π₂` are probability
measures supported almost everywhere on `[0, 1]²` with equal marginals satisfying
`jointCdf πᵢ y v = ∫ u, min (Kᵢ u y) v ∂μᵢ` on `ℝ × [0, 1]`, `CondConvexOrder μ₁ μ₂ K₁ K₂` holds
if and only if `SupermodularOrder π₂ π₁`. -/
theorem condConvexOrder_iff_supermodularOrder {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : ∀ y, Measurable fun u ↦ K₁ u y) (hK₂m : ∀ y, Measurable fun u ↦ K₂ u y)
    (hK₁01 : ∀ y u, K₁ u y ∈ Set.Icc (0 : ℝ) 1) (hK₂01 : ∀ y u, K₂ u y ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ y : ℝ, ∫ u, K₁ u y ∂μ₁ = ∫ u, K₂ u y ∂μ₂)
    {π₁ π₂ : Measure (ℝ × ℝ)} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂]
    (hsupp₁ : ∀ᵐ p ∂π₁, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hsupp₂ : ∀ᵐ p ∂π₂, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1)
    (hfst : π₁.fst = π₂.fst) (hsnd : π₁.snd = π₂.snd)
    (hπ₁ : ∀ y : ℝ, ∀ v ∈ Set.Icc (0 : ℝ) 1, jointCdf π₁ y v = ∫ u, min (K₁ u y) v ∂μ₁)
    (hπ₂ : ∀ y : ℝ, ∀ v ∈ Set.Icc (0 : ℝ) 1, jointCdf π₂ y v = ∫ u, min (K₂ u y) v ∂μ₂) :
    CondConvexOrder μ₁ μ₂ K₁ K₂ ↔ SupermodularOrder π₂ π₁ := by
  rw [condConvexOrder_iff_jointCdf_le hK₁m hK₂m hK₁01 hK₂01 hmean hπ₁ hπ₂,
    supermodularOrder_iff_jointCdf_le hsupp₂ hsupp₁ hfst.symm hsnd.symm]
  refine ⟨fun h y v ↦ ?_, fun h y v _ ↦ h y v⟩
  rcases lt_or_ge v 0 with hv0 | hv0
  · rw [jointCdf_eq_zero_of_snd_lt_zero hsupp₁ hv0, jointCdf_eq_zero_of_snd_lt_zero hsupp₂ hv0]
  · rcases le_or_gt v 1 with hv1 | hv1
    · exact h y v ⟨hv0, hv1⟩
    · rw [jointCdf_eq_cdf_fst_of_one_le_snd hsupp₁ hv1.le,
        jointCdf_eq_cdf_fst_of_one_le_snd hsupp₂ hv1.le, hfst]

/-- **Law uniqueness for conditional kernels**: if `[0, 1]`-valued measurable kernels `K₁, K₂`
under probability measures `μ₁, μ₂` have equal expectations and equal stop-loss minimum transforms
`∫ u, min (K₁ u y) v ∂μ₁ = ∫ u, min (K₂ u y) v ∂μ₂` for all `y : ℝ` and `v ∈ [0, 1]`, then the
pushforward laws `μ₁.map (fun u ↦ K₁ u y)` and `μ₂.map (fun u ↦ K₂ u y)` coincide for every
`y : ℝ`. -/
theorem map_condKernel_eq_of_jointCdf_eq {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {K₁ K₂ : ℝ → ℝ → ℝ}
    (hK₁m : ∀ y, Measurable fun u ↦ K₁ u y) (hK₂m : ∀ y, Measurable fun u ↦ K₂ u y)
    (hK₁01 : ∀ y u, K₁ u y ∈ Set.Icc (0 : ℝ) 1) (hK₂01 : ∀ y u, K₂ u y ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ y : ℝ, ∫ u, K₁ u y ∂μ₁ = ∫ u, K₂ u y ∂μ₂)
    (hmin : ∀ y : ℝ, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (∫ u, min (K₁ u y) v ∂μ₁) = ∫ u, min (K₂ u y) v ∂μ₂) (y : ℝ) :
    μ₁.map (fun u ↦ K₁ u y) = μ₂.map (fun u ↦ K₂ u y) := by
  have h1 := hasFiniteFirstMoment_map_of_mem_Icc (μ := μ₁) (hK₁m y) (hK₁01 y)
  have h2 := hasFiniteFirstMoment_map_of_mem_Icc (μ := μ₂) (hK₂m y) (hK₂01 y)
  have hm : ∫ x, x ∂(μ₁.map fun u ↦ K₁ u y) = ∫ x, x ∂(μ₂.map fun u ↦ K₂ u y) := by
    rw [integral_map (hK₁m y).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id,
      integral_map (hK₂m y).aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id, hmean y]
  refine eq_of_forall_integral_min_eq h1 h2 hm fun w ↦ ?_
  rw [integral_min_map_eq (hK₁m y), integral_min_map_eq (hK₂m y)]
  rcases le_or_gt w 0 with hw0 | hw0
  · rw [integral_min_eq_const_of_le_zero (hK₁01 y) hw0,
      integral_min_eq_const_of_le_zero (hK₂01 y) hw0]
  · rcases le_or_gt w 1 with hw1 | hw1
    · exact hmin y w ⟨hw0.le, hw1⟩
    · rw [integral_min_eq_integral_of_one_le (hK₁01 y) hw1.le,
        integral_min_eq_integral_of_one_le (hK₂01 y) hw1.le, hmean y]

end ConditionalConvexOrder

/-! ### 5. Non-Vacuity and Negative Witnesses -/

section Witnesses

/-- Negative witness for `ProbabilityTheory.IsSupermodular2D`: `(x, y) ↦ -(x * y)` is not
supermodular. -/
theorem not_isSupermodular2D_neg_mul : ¬ IsSupermodular2D (fun x y : ℝ ↦ -(x * y)) := fun h ↦ by
  have h01 := h (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one : (0 : ℝ) ≤ 1)
  norm_num at h01

/-- Non-vacuity witness for `ProbabilityTheory.IsSupermodular2D`. -/
theorem exists_isSupermodular2D : ∃ f : ℝ → ℝ → ℝ, IsSupermodular2D f ∧ f 1 1 ≠ f 0 0 :=
  ⟨fun x y ↦ x * y, isSupermodular2D_mul, by norm_num⟩

/-- Non-tautology witness for `ProbabilityTheory.IsSupermodular2D`. -/
theorem exists_not_isSupermodular2D : ∃ f : ℝ → ℝ → ℝ, ¬ IsSupermodular2D f :=
  ⟨fun x y ↦ -(x * y), not_isSupermodular2D_neg_mul⟩

private def twoPointMix (p q : ℝ × ℝ) : Measure (ℝ × ℝ) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac p + (1 / 2 : ℝ≥0∞) • Measure.dirac q

private lemma isProbabilityMeasure_twoPointMix (p q : ℝ × ℝ) :
    IsProbabilityMeasure (twoPointMix p q) :=
  ⟨by simp [twoPointMix, ENNReal.inv_two_add_inv_two]⟩

private lemma integrable_twoPointMix (p q : ℝ × ℝ) (g : ℝ × ℝ → ℝ) :
    Integrable g (twoPointMix p q) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma integral_twoPointMix (p q : ℝ × ℝ) (g : ℝ × ℝ → ℝ) :
    (∫ z, g z ∂(twoPointMix p q)) = (1 / 2 : ℝ) * g p + (1 / 2 : ℝ) * g q := by
  rw [twoPointMix, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
      ((integrable_dirac (by simp)).smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]
  simp

/-- Strict positive witness for `ProbabilityTheory.SupermodularOrder`: the countermonotone and
comonotone two-point couplings on `{0, 1}²` are distinct probability measures satisfying
`SupermodularOrder`. -/
theorem exists_ne_supermodularOrder :
    ∃ π₁ π₂ : Measure (ℝ × ℝ), IsProbabilityMeasure π₁ ∧ IsProbabilityMeasure π₂ ∧
      π₁ ≠ π₂ ∧ SupermodularOrder π₁ π₂ := by
  refine ⟨twoPointMix (0, 1) (1, 0), twoPointMix (0, 0) (1, 1),
    isProbabilityMeasure_twoPointMix _ _, isProbabilityMeasure_twoPointMix _ _, ?_, ?_⟩
  · intro heq
    have hval := congrArg (fun m : Measure (ℝ × ℝ) ↦ m {((0 : ℝ), (0 : ℝ))}) heq
    simp [twoPointMix] at hval
    exact ENNReal.inv_ne_zero.mpr (by norm_num) hval.symm
  · intro f _ hfsm _ _
    rw [integral_twoPointMix _ _ (fun p ↦ f p.1 p.2), integral_twoPointMix _ _ (fun p ↦ f p.1 p.2)]
    linarith [hfsm (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one : (0 : ℝ) ≤ 1)]

/-- Non-tautology witness for `ProbabilityTheory.SupermodularOrder`: reversing the comonotone and
countermonotone two-point couplings on `{0, 1}²` violates `SupermodularOrder`. -/
theorem exists_not_supermodularOrder :
    ∃ π₁ π₂ : Measure (ℝ × ℝ), IsProbabilityMeasure π₁ ∧ IsProbabilityMeasure π₂ ∧
      ¬ SupermodularOrder π₁ π₂ := by
  refine ⟨twoPointMix (0, 0) (1, 1), twoPointMix (0, 1) (1, 0),
    isProbabilityMeasure_twoPointMix _ _, isProbabilityMeasure_twoPointMix _ _, fun h ↦ ?_⟩
  have hle := h (fun x y : ℝ ↦ x * y) (continuous_fst.mul continuous_snd) isSupermodular2D_mul
    (integrable_twoPointMix _ _ _) (integrable_twoPointMix _ _ _)
  rw [integral_twoPointMix, integral_twoPointMix] at hle
  norm_num at hle

/-- Strict positive witness for `ProbabilityTheory.CondConvexOrder`: comparing a constant kernel
with the identity kernel under a symmetric two-point probability law yields a strict
`CondConvexOrder`. -/
theorem exists_ne_condConvexOrder :
    ∃ (μ : Measure ℝ) (K₁ K₂ : ℝ → ℝ → ℝ), IsProbabilityMeasure μ ∧
      (∀ y, μ.map (fun u ↦ K₁ u y) ≠ μ.map (fun u ↦ K₂ u y)) ∧ CondConvexOrder μ μ K₁ K₂ := by
  let μ : Measure ℝ := barycentricBalayageMeasure (-1) 0 1
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  refine ⟨μ, fun _ _ ↦ 0, fun u _ ↦ u, hμ, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · change μ.map (fun _ ↦ (0 : ℝ)) ≠ μ.map id
    rw [Measure.map_const, measure_univ, one_smul, Measure.map_id]
    intro heq
    have hval := congrArg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) heq
    rw [Measure.dirac_apply' 0 (measurableSet_singleton (0 : ℝ)),
      Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply,
      barycentricBalayageMeasure_zero_singleton] at hval
    exact one_ne_zero hval
  · change ConvexOrder (μ.map fun _ ↦ (0 : ℝ)) (μ.map id)
    rw [Measure.map_const, measure_univ, one_smul, Measure.map_id]
    exact convexOrder_dirac_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)

/-- Negative witness for `ProbabilityTheory.CondConvexOrder`: distinct constant kernels `0` and `1`
under `Measure.dirac 0` fail `CondConvexOrder`. -/
theorem exists_not_condConvexOrder :
    ∃ (μ : Measure ℝ) (K₁ K₂ : ℝ → ℝ → ℝ), IsProbabilityMeasure μ ∧
      ¬ CondConvexOrder μ μ K₁ K₂ := by
  refine ⟨Measure.dirac 0, fun _ _ ↦ 0, fun _ _ ↦ 1, inferInstance, fun h ↦ ?_⟩
  have h0 := h 0
  rw [Measure.map_const, Measure.map_const, measure_univ, one_smul, one_smul] at h0
  exact not_convexOrder_dirac_of_ne zero_ne_one h0

end Witnesses

end ProbabilityTheory

end

end
