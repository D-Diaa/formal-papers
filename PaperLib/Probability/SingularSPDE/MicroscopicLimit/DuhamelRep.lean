module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.CadlagUpgrade
public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.CadlagRosenthal
public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.CadlagStopping
public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.DiscreteRosenthal
public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.FourierKernel
public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.HolderLocalLimit
public import PaperLib.Probability.SingularSPDE.DiscreteHeatRosenthal.LatticeDuhamel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Pathwise Exponential Growth, Lattice Duhamel Representation, and Martingale Bounds

This module bridges `intDiscreteLaplacian` with `DiscreteHeat.discreteLaplacian`, packages
the upgraded càdlàg microscopic SHE semimartingale on
`𝒢 = (ℱ.ambientNullAugmentation μ).rightCont`, establishes a.s. spatial exponential growth and the
Fubini–Duhamel decomposition at fixed $N$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section BridgeAndUpgrade

/-- `intDiscreteLaplacian` coincides identically with `DiscreteHeat.discreteLaplacian`. -/
@[simp] lemma intDiscreteLaplacian_eq_discreteLaplacian (u : ℤ → ℝ) (x : ℤ) :
    intDiscreteLaplacian u x = DiscreteHeat.discreteLaplacian u x := rfl

/-- Bundled `Prop` predicate capturing the everywhere-càdlàg, right-continuous null-augmented
upgrade of `HasMicroscopicHeatSemimartingale` at scale `N`. -/
structure IsUpgradedMicroscopicHeat {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (α lam T : ℝ) (N : ℕ) (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (Z D : ℝ → ℤ → Ω → ℝ) (E : ℝ → ℤ → ℤ → Ω → ℝ)
    (Good : Set Ω) (Z' D' : ℝ → ℤ → Ω → ℝ) (E' : ℝ → ℤ → ℤ → Ω → ℝ)
    (C_D C_xi C_E : ℝ) (R : ℕ) : Prop where
  good_meas : MeasurableSet Good
  good_null : μ Goodᶜ = 0
  Z'_eq : ∀ τ x, ∀ om ∈ Good, Z' τ x om = Z τ x om
  Z'_zero : ∀ τ x, ∀ om ∉ Good, Z' τ x om = 0
  D'_eq : ∀ τ x, ∀ om ∈ Good, D' τ x om = D τ x om
  D'_zero : ∀ τ x, ∀ om ∉ Good, D' τ x om = 0
  E'_eq : ∀ τ x y, ∀ om ∈ Good, E' τ x y om = E τ x y om
  E'_zero : ∀ τ x y, ∀ om ∉ Good, E' τ x y om = 0
  Z'_cad : ∀ om, ∀ x : ℤ,
    IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z' τ.1 x om)
  M'_cad : ∀ om, ∀ x : ℤ,
    IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦
      microscopicHeatMartingale α Z' D' τ.1 x om)
  D'_bd : ∀ om, ∀ x : ℤ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
    |D' τ x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' τ x om|
  drift_int : ∀ om, ∀ x : ℤ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
    IntervalIntegrable
      (fun u ↦ (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om) volume 0 τ
  jump_bd : ∀ om, ∀ x : ℤ, ∀ τ ∈ Ioc (0 : ℝ) ((N : ℝ) ^ 2 * T),
    ∀ mLeft zLeft : ℝ,
    Tendsto (fun u ↦ microscopicHeatMartingale α Z' D' u x om)
      (𝓝[Iio τ ∩ Icc 0 ((N : ℝ) ^ 2 * T)] τ) (𝓝 mLeft) →
    Tendsto (fun u ↦ Z' u x om) (𝓝[Iio τ ∩ Icc 0 ((N : ℝ) ^ 2 * T)] τ) (𝓝 zLeft) →
    |microscopicHeatMartingale α Z' D' τ x om - mLeft| ≤
      C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ)) * |zLeft|
  E'_range : ∀ om, ∀ x y : ℤ, (R : ℤ) < |x - y| →
    ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), E' τ x y om = 0
  E'_bd : ∀ om, ∀ x y : ℤ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
    |E' τ x y om| ≤ C_E * (N : ℝ)⁻¹ * |Z' τ x om| * |Z' τ y om|
  cov_int : ∀ om, ∀ x y : ℤ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
    IntervalIntegrable (fun u ↦ microscopicCovDensity lam N Z' E' u x y om) volume 0 τ
  B'_cad : ∀ om, ∀ x y : ℤ,
    IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦
      microscopicBracketMartingale α lam N Z' D' E' x y τ.1 om)
  Z'_sm : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
    StronglyMeasurable[(ℱ.ambientNullAugmentation μ).rightCont τ] (Z' τ x)
  M'_sm : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
    StronglyMeasurable[(ℱ.ambientNullAugmentation μ).rightCont τ]
      (microscopicHeatMartingale α Z' D' τ x)
  M'_lp2 : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
    MemLp (microscopicHeatMartingale α Z' D' τ x) 2 μ
  M'_mg : ∀ s ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
    ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), s ≤ t → ∀ x : ℤ,
    μ[microscopicHeatMartingale α Z' D' t x |
      (ℱ.ambientNullAugmentation μ).rightCont s] =ᵐ[μ]
        microscopicHeatMartingale α Z' D' s x
  B'_sm : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x y : ℤ,
    StronglyMeasurable[(ℱ.ambientNullAugmentation μ).rightCont τ]
      (microscopicBracketMartingale α lam N Z' D' E' x y τ)
  B'_int : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x y : ℤ,
    Integrable (microscopicBracketMartingale α lam N Z' D' E' x y τ) μ
  B'_mg : ∀ s ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
    ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), s ≤ t → ∀ x y : ℤ,
    μ[microscopicBracketMartingale α lam N Z' D' E' x y t |
      (ℱ.ambientNullAugmentation μ).rightCont s] =ᵐ[μ]
        microscopicBracketMartingale α lam N Z' D' E' x y s

/-- Packages `exists_cadlag_upgraded_microscopicHeat` into `IsUpgradedMicroscopicHeat`. -/
theorem exists_upgraded_microscopicHeat {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {α lam T : ℝ} (hT : 0 < T) (N : ℕ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ mΩ) {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCxi_nn : 0 ≤ C_xi)
    (h_fd : ∀ x : ℤ,
      (∀ᵐ om ∂μ, IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ Z τ.1 x om)) ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        (∃ U, Measurable[ℱ τ] U ∧ Z τ x =ᵐ[μ] U) ∧
        (∃ U, Measurable[ℱ τ] U ∧ D τ x =ᵐ[μ] U)) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        |D τ x om| ≤ C_D * ((N : ℝ) ^ 2)⁻¹ * |Z τ x om|) ∧
      ∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), IntervalIntegrable
        (fun u ↦ (α / 2) * intDiscreteLaplacian (Z u · om) x + D u x om) volume 0 τ)
    (h_mg : let M := microscopicHeatMartingale α Z D
      ∀ x : ℤ,
      (∀ᵐ om ∂μ, IsCadlag (fun τ : Icc (0 : ℝ) ((N : ℝ) ^ 2 * T) ↦ M τ.1 x om)) ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), MemLp (M τ x) 2 μ) ∧
      IsAeMartingaleOn μ ℱ 0 ((N : ℝ) ^ 2 * T) (fun τ om ↦ M τ x om) ∧
      ∀ᵐ om ∂μ, ∀ τ ∈ Ioc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ mLeft zLeft : ℝ,
        Tendsto (fun u ↦ M u x om)
          (𝓝[Iio τ ∩ Icc 0 ((N : ℝ) ^ 2 * T)] τ) (𝓝 mLeft) →
        Tendsto (fun u ↦ Z u x om)
          (𝓝[Iio τ ∩ Icc 0 ((N : ℝ) ^ 2 * T)] τ) (𝓝 zLeft) →
        |M τ x om - mLeft| ≤ C_xi * (N : ℝ) ^ (-(1 / 2 : ℝ)) * |zLeft|)
    (h_br : ∀ x y : ℤ,
      ((R : ℤ) < |x - y| →
        ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ om, E τ x y om = 0) ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        ∃ U, Measurable[ℱ τ] U ∧ E τ x y =ᵐ[μ] U) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T),
        |E τ x y om| ≤ C_E * (N : ℝ)⁻¹ * |Z τ x om| * |Z τ y om|) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), IntervalIntegrable
        (fun u ↦ microscopicCovDensity lam N Z E u x y om) volume 0 τ) ∧
      IsAeMartingaleOn μ ℱ 0 ((N : ℝ) ^ 2 * T)
        (microscopicBracketMartingale α lam N Z D E x y)) :
    ∃ (Good : Set Ω) (Z' D' : ℝ → ℤ → Ω → ℝ)
      (E' : ℝ → ℤ → ℤ → Ω → ℝ),
      IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R := by
  obtain ⟨Good, Z', D', E', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
    exists_cadlag_upgraded_microscopicHeat hT N ℱ hCxi_nn h_fd h_mg h_br
  refine ⟨Good, Z', D', E', h1, h2, h3, h4, h5, h6, h7, h8,
    fun om x ↦ (h9 om x).1, fun om x ↦ (h9 om x).2.1,
    fun om x τ hτ ↦ (h9 om x).2.2.1 τ hτ,
    fun om x τ hτ ↦ (h9 om x).2.2.2.1 τ hτ,
    fun om x τ hτ mL zL hm hz ↦ (h9 om x).2.2.2.2 τ hτ mL zL hm hz,
    fun om x y hR τ hτ ↦ (h10 om x y).1 hR τ hτ,
    fun om x y τ hτ ↦ (h10 om x y).2.1 τ hτ,
    fun om x y τ hτ ↦ (h10 om x y).2.2.1 τ hτ, fun om x y ↦ (h10 om x y).2.2.2,
    fun τ hτ x ↦ (h11 τ hτ x).1, fun τ hτ x ↦ (h11 τ hτ x).2.1,
    fun τ hτ x ↦ (h11 τ hτ x).2.2,
    h12, fun τ hτ x y ↦ (h13 τ hτ x y).1, fun τ hτ x y ↦ (h13 τ hτ x y).2, h14⟩

/-- Eventual scale extraction of `IsUpgradedMicroscopicHeat` from
`HasMicroscopicHeatSemimartingale`. -/
theorem eventually_exists_upgraded_microscopicHeat
    {Ω : ℕ → Type*} [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {α lam T : ℝ} (hT : 0 < T)
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {ℱ : ∀ N : ℕ, Filtration ℝ (mΩ N)} {Z D : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ}
    {E : ∀ N : ℕ, ℝ → ℤ → ℤ → Ω N → ℝ}
    (hSemi : HasMicroscopicHeatSemimartingale α lam T P ℱ Z D E) :
    ∃ (C_D C_xi C_E : ℝ) (R : ℕ), 0 ≤ C_D ∧ 0 ≤ C_xi ∧ 0 ≤ C_E ∧ ∀ᶠ N : ℕ in atTop,
      1 ≤ N ∧ ∃ (Good : Set (Ω N)) (Z' D' : ℝ → ℤ → Ω N → ℝ)
        (E' : ℝ → ℤ → ℤ → Ω N → ℝ),
        IsUpgradedMicroscopicHeat α lam T N (P N) (ℱ N) (Z N) (D N) (E N)
          Good Z' D' E' C_D C_xi C_E R := by
  obtain ⟨C_D, hCD, h1⟩ := hSemi.field_drift
  obtain ⟨C_xi, hCxi, h2⟩ := hSemi.martingale
  obtain ⟨R, C_E, hCE, h3⟩ := hSemi.bracket
  refine ⟨C_D, C_xi, C_E, R, hCD, hCxi, hCE, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h1, h2, h3] with N hN hfdN hmgN hbrN
  exact ⟨hN, exists_upgraded_microscopicHeat hT N (ℱ N) hCxi hfdN hmgN hbrN⟩

end BridgeAndUpgrade

section JointIntervalMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Measurability and Fubini/Tonelli `L^q` moment bound for interval integrals of nonnegative
jointly measurable càdlàg space-time integrands on `[a, b]`. -/
theorem measurable_and_integral_intervalIntegral_abs_pow_le {a b : ℝ} (hab : a ≤ b)
    {q : ℕ} (hq : 1 ≤ q) {f : ℝ → Ω → ℝ} [IsFiniteMeasure μ]
    (hf_m : Measurable (fun p : Icc a b × Ω ↦ f p.1.1 p.2))
    (hf_cad : ∀ om, IsCadlag (fun u : Icc a b ↦ f u.1 om))
    (hf_int : ∀ u ∈ Icc a b, Integrable (fun om ↦ |f u om| ^ q) μ)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hf_bd : ∀ u ∈ Icc a b, ∫ om, |f u om| ^ q ∂μ ≤ B) :
    Measurable (fun om ↦ ∫ u in a..b, |f u om|) ∧
      Integrable (fun om ↦ (∫ u in a..b, |f u om|) ^ q) μ ∧
      ∫ om, (∫ u in a..b, |f u om|) ^ q ∂μ ≤ (b - a) ^ (q - 1) * (b - a) * B := by
  let clamp : ℝ × Ω → Icc a b × Ω := fun p ↦
    (⟨min b (max a p.1), le_min hab (le_max_left a p.1), min_le_left b _⟩, p.2)
  have hclamp : Measurable clamp := by
    have hg : Continuous (fun x : ℝ ↦ (⟨min b (max a x),
        le_min hab (le_max_left a x), min_le_left b _⟩ : Icc a b)) :=
      ((continuous_const (y := b)).min ((continuous_const (y := a)).max continuous_id)).subtype_mk
        _
    exact (hg.measurable.comp measurable_fst).prodMk measurable_snd
  have hg_m : Measurable (fun p : ℝ × Ω ↦ if p.1 ∈ Icc a b then |f p.1 p.2| else 0) := by
    have heq : (fun p : ℝ × Ω ↦ if p.1 ∈ Icc a b then |f p.1 p.2| else 0) =
        (Icc a b ×ˢ univ).indicator (fun p : ℝ × Ω ↦ |f (clamp p).1.1 (clamp p).2|) := by
      ext ⟨u, om⟩
      by_cases hu : u ∈ Icc a b
      · simp [hu, Set.indicator_of_mem, clamp, max_eq_right hu.1, min_eq_right hu.2]
      · simp [hu, Set.indicator_of_notMem]
    rw [heq]
    exact ((continuous_abs.measurable.comp hf_m).comp hclamp).indicator
      (measurableSet_Icc.prod MeasurableSet.univ)
  have hprod_m : Measurable (fun p : ℝ × Ω ↦
      (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) p.1 *
        if p.1 ∈ Icc a b then |f p.1 p.2| else 0) :=
    ((measurable_one.indicator measurableSet_Ioc).comp measurable_fst).mul hg_m
  have hmeas_int : Measurable (fun om ↦ ∫ u in a..b, |f u om|) := by
    have heq : (fun om ↦ ∫ u in a..b, |f u om|) =
        fun om ↦ ∫ u in Ioc a b, (if u ∈ Icc a b then |f u om| else 0) := by
      ext om; rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        simp only [Ioc_subset_Icc_self hu, ↓reduceIte]
    rw [heq]
    have hmeas_prod : Measurable (Function.uncurry fun om u ↦
        (Ioc a b).indicator (fun x ↦ if x ∈ Icc a b then |f x om| else 0) u) := by
      have heq2 : (Function.uncurry fun om u ↦
          (Ioc a b).indicator (fun x ↦ if x ∈ Icc a b then |f x om| else 0) u) =
          fun p : Ω × ℝ ↦ (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) p.2 *
            if p.2 ∈ Icc a b then |f p.2 p.1| else 0 := by
        ext ⟨om, u⟩
        simp only [Function.uncurry_apply_pair]
        by_cases hu1 : u ∈ Ioc a b
        · simp only [Set.indicator_of_mem hu1, one_mul, Ioc_subset_Icc_self hu1, ↓reduceIte]
        · simp only [Set.indicator_of_notMem hu1, zero_mul]
      rw [heq2]
      exact hprod_m.comp measurable_swap
    have h_int_eq : (fun om ↦ ∫ u in Ioc a b, if u ∈ Icc a b then |f u om| else 0) =
        fun om ↦ ∫ u, Function.uncurry (fun om u ↦
          (Ioc a b).indicator (fun x ↦ if x ∈ Icc a b then |f x om| else 0) u) (om, u) := by
      ext om; rw [← integral_indicator measurableSet_Ioc]; rfl
    rw [h_int_eq]
    exact (hmeas_prod.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hpt_le : ∀ om, (∫ u in a..b, |f u om|) ^ q ≤
      (b - a) ^ (q - 1) * ∫ u in a..b, |f u om| ^ q := fun om ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp only [intervalIntegral.integral_same, sub_self]
      rw [zero_pow (by omega : q ≠ 0)]
      positivity
    · rcases eq_or_lt_of_le hq with rfl | hq_gt
      · simp only [Nat.sub_self, pow_zero, pow_one, one_mul, le_refl]
      · have hμIoc : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        obtain ⟨M, _, hM⟩ :=
          DiscreteHeat.exists_abs_le_of_isCadlag (f := fun u ↦ f u om) (hf_cad om)
        have hf_aem : AEStronglyMeasurable (fun u ↦ |f u om|) (volume.restrict (Ioc a b)) :=
          ((DiscreteHeat.intervalIntegrable_of_isCadlag (f := fun u ↦ f u om) (hf_cad om)
            ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩).abs).1.aestronglyMeasurable
        let q' : ℝ := (q : ℝ) / ((q : ℝ) - 1)
        have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq_gt
        have hpq : Real.HolderConjugate (q : ℝ) q' := by
          rw [Real.holderConjugate_iff]
          exact ⟨hq_real, by dsimp only [q']; field_simp [sub_ne_zero.mpr hq_real.ne']; ring⟩
        have hflp : MemLp (fun u ↦ |f u om|)
            (ENNReal.ofReal (q : ℝ)) (volume.restrict (Ioc a b)) :=
          MemLp.of_bound hf_aem M (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
            rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hM u (Ioc_subset_Icc_self hu))
        have hglp : MemLp (fun _ : ℝ ↦ (1 : ℝ))
            (ENNReal.ofReal q') (volume.restrict (Ioc a b)) :=
          memLp_const 1
        have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc a b)) hpq
          (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ zero_le_one) hflp hglp
        have hg_val : (∫ u in Ioc a b, (1 : ℝ) ^ q') = b - a := by
          simp_rw [Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
            Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        have hpow_le : (∫ u in a..b, |f u om|) ^ (q : ℝ) ≤
            ((∫ u in a..b, |f u om| ^ q) ^ (1 / (q : ℝ)) * (b - a) ^ (1 / q')) ^ (q : ℝ) := by
          refine Real.rpow_le_rpow
            (intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _) ?_ (by positivity)
          simpa only [intervalIntegral.integral_of_le hab, mul_one, Real.rpow_natCast, hg_val] using
            hholder
        have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
        have hint_nn : 0 ≤ ∫ u in a..b, |f u om| ^ q :=
          intervalIntegral.integral_nonneg hab fun _ _ ↦ pow_nonneg (abs_nonneg _) q
        rw [Real.rpow_natCast] at hpow_le
        refine hpow_le.trans_eq ?_
        rw [Real.mul_rpow (Real.rpow_nonneg hint_nn _) (Real.rpow_nonneg (sub_nonneg.mpr hab) _),
          ← Real.rpow_mul hint_nn, ← Real.rpow_mul (sub_nonneg.mpr hab),
          one_div_mul_cancel hq_pos.ne', Real.rpow_one,
          show (1 / q') * (q : ℝ) = ((q - 1 : ℕ) : ℝ) by
            dsimp only [q']; rw [Nat.cast_sub hq, Nat.cast_one]
            field_simp [hq_pos.ne'],
          Real.rpow_natCast, mul_comm]
  let F : Ω × ℝ → ℝ≥0∞ := fun p ↦
    (Ioc a b).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 *
      ENNReal.ofReal ((if p.2 ∈ Icc a b then |f p.2 p.1| else 0) ^ q)
  have hF_m : Measurable F :=
    ((measurable_const.indicator measurableSet_Ioc).comp measurable_snd).mul
      ((ENNReal.measurable_ofReal.comp (Measurable.pow_const hg_m q)).comp measurable_swap)
  have hF_om : ∀ om, ∫⁻ u in Ioc a b, ENNReal.ofReal (|f u om| ^ q) = ∫⁻ u, F (om, u) :=
    fun om ↦ by
      rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ioc a b
      · simp only [F, Set.indicator_of_mem hu, one_mul, Ioc_subset_Icc_self hu, ↓reduceIte]
      · simp only [F, Set.indicator_of_notMem hu, zero_mul]
  have hlint_F : ∫⁻ om, (∫⁻ u, F (om, u)) ∂μ ≤ ENNReal.ofReal ((b - a) * B) := by
    rw [MeasureTheory.lintegral_lintegral_swap (f := fun om u ↦ F (om, u)) hF_m.aemeasurable]
    have hslice : ∀ u, ∫⁻ om, F (om, u) ∂μ ≤
        (Ioc a b).indicator (fun _ ↦ ENNReal.ofReal B) u := fun u ↦ by
      by_cases hu : u ∈ Ioc a b
      · rw [indicator_of_mem hu]
        have huIcc : u ∈ Icc a b := Ioc_subset_Icc_self hu
        have heq : (fun om ↦ F (om, u)) = fun om ↦ ENNReal.ofReal (|f u om| ^ q) := by
          ext om; simp [F, Set.indicator_of_mem hu, huIcc.1, huIcc.2]
        rw [heq, ← ofReal_integral_eq_lintegral_ofReal (hf_int u huIcc)
          (.of_forall fun om ↦ pow_nonneg (abs_nonneg _) q)]
        exact ENNReal.ofReal_le_ofReal (hf_bd u huIcc)
      · rw [indicator_of_notMem hu]
        have heq : (fun om ↦ F (om, u)) = fun _ ↦ 0 := by
          ext om; simp [F, Set.indicator_of_notMem hu]
        rw [heq]; simp only [lintegral_const, zero_mul, le_refl]
    refine (lintegral_mono hslice).trans_eq ?_
    rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc,
      ← ENNReal.ofReal_mul hB_nn, mul_comm]
  have hlint_swap : ∫⁻ om, ENNReal.ofReal ((∫ u in a..b, |f u om|) ^ q) ∂μ ≤
      ENNReal.ofReal ((b - a) ^ (q - 1) * (b - a) * B) := by
    have hmono1 : ∀ om, ENNReal.ofReal ((∫ u in a..b, |f u om|) ^ q) ≤
        ENNReal.ofReal ((b - a) ^ (q - 1)) * ∫⁻ u, F (om, u) := fun om ↦ by
      refine (ENNReal.ofReal_le_ofReal (hpt_le om)).trans_eq ?_
      rw [ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hab) _)]
      congr 1
      have h_int_u : IntervalIntegrable (fun u ↦ |f u om| ^ q) volume a b :=
        DiscreteHeat.intervalIntegrable_of_isCadlag (f := fun u ↦ |f u om| ^ q)
          ((hf_cad om).continuous_comp (continuous_abs.pow q)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
      rw [intervalIntegral.integral_of_le hab,
        ofReal_integral_eq_lintegral_ofReal h_int_u.1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ pow_nonneg (abs_nonneg _) q),
        hF_om om]
    refine (lintegral_mono hmono1).trans ?_
    rw [lintegral_const_mul _ (Measurable.lintegral_prod_right' hF_m)]
    refine (mul_le_mul_of_nonneg_left hlint_F bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hab) _), mul_assoc]
  have hint_q : Integrable (fun om ↦ (∫ u in a..b, |f u om|) ^ q) μ := by
    refine ⟨(Measurable.pow_const hmeas_int q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun om ↦
      pow_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _) q)]
    exact hlint_swap.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hmeas_int, hint_q, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hab) _)
      (sub_nonneg.mpr hab)) hB_nn),
    ofReal_integral_eq_lintegral_ofReal hint_q (.of_forall fun om ↦
      pow_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ abs_nonneg _) q)]
  exact hlint_swap

end JointIntervalMoments

section AeExpGrowthAndDuhamel

private lemma isCadlag_restrict_Icc {c d a b : ℝ} (hsub : Icc a b ⊆ Icc c d) {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : Icc c d ↦ f t.1)) :
    IsCadlag (fun t : Icc a b ↦ f t.1) := by
  let incl : Icc a b → Icc c d := fun t ↦ ⟨t.1, hsub t.2⟩
  have h_incl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact
    { isRightContinuous := fun u ↦
        (hf.isRightContinuous (incl u)).comp h_incl.continuousWithinAt fun _ hv ↦ hv
      tendsto_nhdsLT := fun u ↦ by
        obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT (incl u)
        exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.mpr
          ⟨h_incl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ hv ↦ hv⟩)⟩ }

private lemma summable_exp_neg_abs_int {c : ℝ} (hc : 0 < c) :
    Summable fun x : ℤ ↦ Real.exp (-c * |(x : ℝ)|) := by
  let r : ℝ := Real.exp (-c)
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hr_sum : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr_nn hr_lt
  have hterm : ∀ x : ℤ, Real.exp (-c * |(x : ℝ)|) = r ^ x.natAbs := fun x ↦ by
    have hnat : |(x : ℝ)| = (x.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hnat, mul_comm, Real.exp_nat_mul]
  simp_rw [hterm]
  refine summable_of_sum_le (fun _ ↦ pow_nonneg hr_nn _)
    (c := 2 * ∑' n : ℕ, r ^ n) fun s ↦ ?_
  let S : Finset ℕ := s.image Int.natAbs
  have hsub : s ⊆ S.biUnion fun n ↦ {(n : ℤ), -(n : ℤ)} := fun x hx ↦
    Finset.mem_biUnion.mpr ⟨x.natAbs, Finset.mem_image_of_mem _ hx, by
      rcases Int.natAbs_eq x with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by omega))⟩
  have hbi : ∀ T : Finset ℕ,
      ∑ x ∈ T.biUnion (fun n ↦ ({(n : ℤ), -(n : ℤ)} : Finset ℤ)), r ^ x.natAbs ≤
        ∑ n ∈ T, (2 * r ^ n) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert n T hn ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hn]
        have hsplit := Finset.sum_union_inter (f := fun x : ℤ ↦ r ^ x.natAbs)
          (s₁ := {(n : ℤ), -(n : ℤ)})
          (s₂ := T.biUnion fun m ↦ ({(m : ℤ), -(m : ℤ)} : Finset ℤ))
        have hinter : 0 ≤ ∑ x ∈ ({(n : ℤ), -(n : ℤ)} : Finset ℤ) ∩
            (T.biUnion fun m ↦ ({(m : ℤ), -(m : ℤ)} : Finset ℤ)), r ^ x.natAbs :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_nn _
        have hpair : ∑ x ∈ ({(n : ℤ), -(n : ℤ)} : Finset ℤ), r ^ x.natAbs ≤ 2 * r ^ n := by
          rcases eq_or_ne n 0 with rfl | hne
          · simp
          · rw [Finset.sum_pair (by omega : (n : ℤ) ≠ -(n : ℤ)), Int.natAbs_natCast,
              Int.natAbs_neg, Int.natAbs_natCast, two_mul]
        linarith
  calc ∑ x ∈ s, r ^ x.natAbs
      ≤ ∑ x ∈ S.biUnion fun n ↦ {(n : ℤ), -(n : ℤ)}, r ^ x.natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr_nn _
    _ ≤ ∑ n ∈ S, (2 * r ^ n) := hbi S
    _ = 2 * ∑ n ∈ S, r ^ n := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' n : ℕ, r ^ n :=
        mul_le_mul_of_nonneg_left (hr_sum.sum_le_tsum S fun _ _ ↦ pow_nonneg hr_nn _) zero_le_two

/-- Establishes a.s. spatial exponential growth for `Z'`, `D'`, `M'` on `[0, N^2 T]` and the
Fubini–Duhamel decomposition on every subinterval `[a, b] ⊆ [0, N^2 T]` at fixed scale `N ≥ 1`. -/
theorem exists_ae_exp_growth_and_duhamel_of_upgraded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {α lam T : ℝ} (hα : 0 < α) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ mΩ}
    {Z D : ℝ → ℤ → Ω → ℝ} {E : ℝ → ℤ → ℤ → Ω → ℝ}
    {Good : Set Ω} {Z' D' : ℝ → ℤ → Ω → ℝ} {E' : ℝ → ℤ → ℤ → Ω → ℝ}
    {C_D C_xi C_E : ℝ} {R : ℕ} (hCD : 0 ≤ C_D) (hCE : 0 ≤ C_E)
    (hU : IsUpgradedMicroscopicHeat α lam T N μ ℱ Z D E Good Z' D' E' C_D C_xi C_E R)
    {C₂ β₀ : ℝ} (hC₂ : 0 ≤ C₂) (hβ₀ : 0 ≤ β₀)
    (hZ_int2 : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
      Integrable (fun om ↦ |Z' τ x om| ^ 2) μ)
    (hZ_bd2 : ∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
      ∫ om, |Z' τ x om| ^ 2 ∂μ ≤ C₂ * Real.exp (2 * β₀ * |(x : ℝ)|)) :
    let M' := microscopicHeatMartingale α Z' D'
    ∀ᵐ om ∂μ, ∃ Cω : ℝ, 0 ≤ Cω ∧
      (∀ τ ∈ Icc (0 : ℝ) ((N : ℝ) ^ 2 * T), ∀ x : ℤ,
        |Z' τ x om| ≤ Cω * Real.exp ((β₀ + 1) * |(x : ℝ)|) ∧
        |D' τ x om| ≤ Cω * Real.exp ((β₀ + 1) * |(x : ℝ)|) ∧
        |M' τ x om| ≤ Cω * Real.exp ((β₀ + 1) * |(x : ℝ)|)) ∧
      (∀ a b τ : ℝ, 0 ≤ a → a ≤ τ → τ ≤ b → b ≤ (N : ℝ) ^ 2 * T → ∀ x : ℤ,
        Z' τ x om =
          (∑' y : ℤ, DiscreteHeat.discreteHeatKernel α (τ - a) (x - y) * Z' a y om) +
          (∫ u in a..τ, ∑' y : ℤ,
            DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) * D' u y om) +
          (M' τ x om - M' a x om) +
          ∫ u in a..τ, ∑' y : ℤ,
            (α / 2) * DiscreteHeat.discreteLaplacian
              (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) *
              (M' u y om - M' a y om)) := by
  intro M'
  let T_N : ℝ := (N : ℝ) ^ 2 * T
  have hTN_nn : 0 ≤ T_N := mul_nonneg (sq_nonneg _) hT.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let 𝒢 : Filtration ℝ mΩ := (ℱ.ambientNullAugmentation μ).rightCont
  have hZ'_jm : ∀ x : ℤ, Measurable (fun p : Icc 0 T_N × Ω ↦ Z' p.1.1 x p.2) := fun x ↦
    jointMeasurable_of_isCadlag_adapted (𝒢 := 𝒢) hTN_nn
      (fun τ hτ ↦ (hU.Z'_sm τ hτ x).measurable) (fun om ↦ hU.Z'_cad om x)
  have hZ'_sq_jm : ∀ x : ℤ, Measurable (fun p : Icc 0 T_N × Ω ↦ (Z' p.1.1 x p.2) ^ 2) :=
    fun x ↦ (hZ'_jm x).pow_const 2
  have hZ'_sq_cad : ∀ om, ∀ x : ℤ,
      IsCadlag (fun u : Icc 0 T_N ↦ (Z' u.1 x om) ^ 2) := fun om x ↦
    (hU.Z'_cad om x).continuous_comp (continuous_pow 2)
  have hW : ∀ x : ℤ, Measurable (fun om ↦ ∫ u in (0 : ℝ)..T_N, |Z' u x om| ^ 2) ∧
      Integrable (fun om ↦ ∫ u in (0 : ℝ)..T_N, |Z' u x om| ^ 2) μ ∧
      ∫ om, (∫ u in (0 : ℝ)..T_N, |Z' u x om| ^ 2) ∂μ ≤
        T_N * (C₂ * Real.exp (2 * β₀ * |(x : ℝ)|)) := fun x ↦ by
    have hsq_eq : ∀ u om, |(Z' u x om) ^ 2| ^ 1 = |Z' u x om| ^ 2 := fun u om ↦ by
      rw [pow_one, abs_of_nonneg (sq_nonneg _), sq_abs]
    have hres := measurable_and_integral_intervalIntegral_abs_pow_le hTN_nn (q := 1) le_rfl
      (f := fun u om ↦ (Z' u x om) ^ 2) (hZ'_sq_jm x) (fun om ↦ hZ'_sq_cad om x)
      (fun u hu ↦ by simpa only [hsq_eq] using hZ_int2 u hu x)
      (mul_nonneg hC₂ (Real.exp_pos _).le)
      (fun u hu ↦ by simpa only [hsq_eq] using hZ_bd2 u hu x)
    have hsq_eq' : ∀ u om, |Z' u x om ^ 2| = |Z' u x om| ^ 2 := fun u om ↦ by
      rw [abs_of_nonneg (sq_nonneg _), sq_abs]
    simp only [Nat.sub_self, pow_zero, pow_one, one_mul, sub_zero, hsq_eq'] at hres
    exact hres
  let W : ℤ → Ω → ℝ := fun x om ↦ ∫ u in (0 : ℝ)..T_N, |Z' u x om| ^ 2
  have hM0 : ∀ x om, M' 0 x om = 0 := fun x om ↦ by
    dsimp only [M']; simp [microscopicHeatMartingale_def]
  let cCov : ℝ := (lam ^ 2 + C_E) * (N : ℝ)⁻¹
  have hcCov_nn : 0 ≤ cCov := by positivity
  have hM_L2 : ∀ x : ℤ, ∫ om, |M' T_N x om| ^ 2 ∂μ ≤
      cCov * (T_N * (C₂ * Real.exp (2 * β₀ * |(x : ℝ)|))) := fun x ↦ by
    let Bxx : ℝ → Ω → ℝ := microscopicBracketMartingale α lam N Z' D' E' x x
    have hB0 : ∀ om, Bxx 0 om = 0 := fun om ↦ by
      dsimp only [Bxx]
      rw [microscopicBracketMartingale_def, intervalIntegral.integral_same, sub_zero]
      have hm0 : microscopicHeatMartingale α Z' D' 0 x om = 0 := hM0 x om
      rw [hm0, mul_zero]
    have hB_int_TN : Integrable (Bxx T_N) μ := hU.B'_int T_N ⟨hTN_nn, le_rfl⟩ x x
    have hB_ce := hU.B'_mg 0 ⟨le_rfl, hTN_nn⟩ T_N ⟨hTN_nn, le_rfl⟩ hTN_nn x x
    have hB_int_zero : ∫ om, Bxx T_N om ∂μ = 0 := by
      rw [← integral_condExp (𝒢.le 0), integral_congr_ae hB_ce]
      simp [Bxx, hB0]
    have hcov_le : ∀ om, |∫ u in (0 : ℝ)..T_N, microscopicCovDensity lam N Z' E' u x x om| ≤
        cCov * W x om := fun om ↦ by
      have hint_cov := hU.cov_int om x x T_N ⟨hTN_nn, le_rfl⟩
      have hint_W : IntervalIntegrable (fun u ↦ cCov * |Z' u x om| ^ 2) volume 0 T_N := by
        simp_rw [sq_abs]
        exact (DiscreteHeat.intervalIntegrable_of_isCadlag (hZ'_sq_cad om x) ⟨le_rfl, hTN_nn⟩
          ⟨hTN_nn, le_rfl⟩).const_mul cCov
      have hpt : ∀ u ∈ Icc (0 : ℝ) T_N,
          |microscopicCovDensity lam N Z' E' u x x om| ≤ cCov * |Z' u x om| ^ 2 := fun u hu ↦ by
        simp only [microscopicCovDensity_def, ↓reduceIte]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity)]
        have hE := hU.E'_bd om x x u hu
        calc lam ^ 2 * (N : ℝ)⁻¹ * Z' u x om ^ 2 + |E' u x x om|
            ≤ lam ^ 2 * (N : ℝ)⁻¹ * Z' u x om ^ 2 +
                C_E * (N : ℝ)⁻¹ * |Z' u x om| * |Z' u x om| := add_le_add le_rfl hE
          _ = cCov * |Z' u x om| ^ 2 := by rw [← sq_abs (Z' u x om)]; dsimp only [cCov]; ring
      refine (intervalIntegral.abs_integral_le_integral_abs hTN_nn).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hTN_nn hint_cov.abs hint_W fun u hu ↦ hpt u hu
    have hM_sq_int : Integrable (fun om ↦ (M' T_N x om) ^ 2) μ := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (hU.M'_lp2 T_N ⟨hTN_nn, le_rfl⟩ x).integrable_norm_pow (by norm_num : 2 ≠ 0)
    have hcov_int : Integrable (fun om ↦
        ∫ u in (0 : ℝ)..T_N, microscopicCovDensity lam N Z' E' u x x om) μ := by
      have heq : (fun om ↦ ∫ u in (0 : ℝ)..T_N, microscopicCovDensity lam N Z' E' u x x om) =
          fun om ↦ (M' T_N x om) ^ 2 - Bxx T_N om := by
        ext om; dsimp only [Bxx]; rw [microscopicBracketMartingale_def]; ring
      rw [heq]
      exact hM_sq_int.sub hB_int_TN
    have hM_eq_cov : ∫ om, |M' T_N x om| ^ 2 ∂μ =
        ∫ om, (∫ u in (0 : ℝ)..T_N, microscopicCovDensity lam N Z' E' u x x om) ∂μ := by
      have hsub : (fun om ↦ |M' T_N x om| ^ 2) = fun om ↦
          Bxx T_N om + ∫ u in (0 : ℝ)..T_N, microscopicCovDensity lam N Z' E' u x x om := by
        ext om; rw [sq_abs]; dsimp only [Bxx]; rw [microscopicBracketMartingale_def]; ring
      rw [hsub, integral_add hB_int_TN hcov_int, hB_int_zero, zero_add]
    rw [hM_eq_cov]
    calc ∫ om, (∫ u in (0 : ℝ)..T_N, microscopicCovDensity lam N Z' E' u x x om) ∂μ
        ≤ ∫ om, |∫ u in (0 : ℝ)..T_N, microscopicCovDensity lam N Z' E' u x x om| ∂μ :=
          integral_mono hcov_int hcov_int.abs fun om ↦ le_abs_self _
      _ ≤ ∫ om, cCov * W x om ∂μ :=
          integral_mono hcov_int.abs ((hW x).2.1.const_mul cCov) hcov_le
      _ = cCov * ∫ om, W x om ∂μ := integral_const_mul _ _
      _ ≤ cCov * (T_N * (C₂ * Real.exp (2 * β₀ * |(x : ℝ)|))) :=
          mul_le_mul_of_nonneg_left (hW x).2.2 hcCov_nn
  have hsupM : ∀ x : ℤ, ∃ supM : Ω → ℝ, Measurable supM ∧ (0 ≤ supM) ∧
      (∀ᵐ om ∂μ, ∀ τ ∈ Icc (0 : ℝ) T_N, |M' τ x om| ≤ supM om) ∧
      Integrable (fun om ↦ supM om ^ 2) μ ∧
      ∫ om, supM om ^ 2 ∂μ ≤
        4 * (cCov * (T_N * (C₂ * Real.exp (2 * β₀ * |(x : ℝ)|)))) :=
    fun x ↦ by
      obtain ⟨supM, hm, hnn, hae, hint, hbd⟩ :=
        exists_doob_cadlag_sup_bound (ℱ := 𝒢) hTN_nn (m := 2) le_rfl
          (fun τ hτ ↦ hU.M'_sm τ hτ x) (hU.M'_lp2 T_N ⟨hTN_nn, le_rfl⟩ x)
          (fun s hs t ht hst ↦ hU.M'_mg s hs t ht hst x) (.of_forall fun om ↦ hU.M'_cad om x)
      have h4 : (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) ^ 2 = 4 := by norm_num
      rw [h4] at hbd
      exact ⟨supM, hm, hnn, hae, hint,
        hbd.trans (mul_le_mul_of_nonneg_left (hM_L2 x) (by norm_num))⟩
  choose supM hsupM_m hsupM_nn hsupM_ae hsupM_int hsupM_bd using hsupM
  let G : ℤ → Ω → ℝ := fun x om ↦
    Real.exp (-2 * (β₀ + 1) * |(x : ℝ)|) * (|Z' 0 x om| ^ 2 + supM x om ^ 2 + W x om)
  have hG_m : ∀ x : ℤ, Measurable (G x) := fun x ↦
    measurable_const.mul
      ((Measurable.pow_const (continuous_abs.measurable.comp
        ((hU.Z'_sm 0 ⟨le_rfl, hTN_nn⟩ x).measurable.mono (𝒢.le 0) le_rfl)) 2).add
        ((hsupM_m x).pow_const 2) |>.add (hW x).1)
  have hG_nn : ∀ x om, 0 ≤ G x om := fun x om ↦
    mul_nonneg (Real.exp_pos _).le (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (intervalIntegral.integral_nonneg hTN_nn fun _ _ ↦ sq_nonneg _))
  have hG_int : ∀ x : ℤ, Integrable (G x) μ := fun x ↦
    (((hZ_int2 0 ⟨le_rfl, hTN_nn⟩ x).add (hsupM_int x)).add (hW x).2.1).const_mul _
  let C_tot : ℝ := C₂ + 4 * cCov * T_N * C₂ + T_N * C₂
  have hG_bd : ∀ x : ℤ,
      ∫ om, G x om ∂μ ≤ C_tot * Real.exp (-2 * |(x : ℝ)|) := fun x ↦ by
    have hsum_bd : ∫ om, (|Z' 0 x om| ^ 2 + supM x om ^ 2 + W x om) ∂μ ≤
        C_tot * Real.exp (2 * β₀ * |(x : ℝ)|) := by
      rw [integral_add (f := fun om ↦ |Z' 0 x om| ^ 2 + supM x om ^ 2) (g := fun om ↦ W x om)
          ((hZ_int2 0 ⟨le_rfl, hTN_nn⟩ x).add (hsupM_int x)) (hW x).2.1,
        integral_add (f := fun om ↦ |Z' 0 x om| ^ 2) (g := fun om ↦ supM x om ^ 2)
          (hZ_int2 0 ⟨le_rfl, hTN_nn⟩ x) (hsupM_int x)]
      have h1 := hZ_bd2 0 ⟨le_rfl, hTN_nn⟩ x
      have h2 := hsupM_bd x
      have h3 := (hW x).2.2
      dsimp only [C_tot]; linarith
    rw [integral_const_mul]
    calc Real.exp (-2 * (β₀ + 1) * |(x : ℝ)|) *
          ∫ om, (|Z' 0 x om| ^ 2 + supM x om ^ 2 + W x om) ∂μ
        ≤ Real.exp (-2 * (β₀ + 1) * |(x : ℝ)|) *
            (C_tot * Real.exp (2 * β₀ * |(x : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos _).le
      _ = C_tot * Real.exp (-2 * |(x : ℝ)|) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hsum_enn : ∫⁻ om, ∑' x : ℤ, ENNReal.ofReal (G x om) ∂μ < ⊤ := by
    rw [lintegral_tsum (f := fun x om ↦ ENNReal.ofReal (G x om))
      fun x ↦ (ENNReal.measurable_ofReal.comp (hG_m x)).aemeasurable]
    have hterm_le : ∀ x : ℤ, ∫⁻ om, ENNReal.ofReal (G x om) ∂μ ≤
        ENNReal.ofReal (C_tot * Real.exp (-2 * |(x : ℝ)|)) := fun x ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hG_int x) (.of_forall fun om ↦ hG_nn x om)]
      exact ENNReal.ofReal_le_ofReal (hG_bd x)
    have htsum_fin : ∑' x : ℤ, ENNReal.ofReal (C_tot * Real.exp (-2 * |(x : ℝ)|)) =
        ENNReal.ofReal (C_tot * ∑' x : ℤ, Real.exp (-2 * |(x : ℝ)|)) := by
      have hsum := (summable_exp_neg_abs_int (c := 2) zero_lt_two).mul_left C_tot
      rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
        (fun x ↦ mul_nonneg (by dsimp only [C_tot]; positivity) (Real.exp_pos _).le) hsum]
    exact (tsum_le_tsum hterm_le).trans_lt (htsum_fin ▸ ENNReal.ofReal_lt_top)
  have hm_sum : Measurable (fun om ↦ ∑' x : ℤ, ENNReal.ofReal (G x om)) := by
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s ↦ Finset.measurable_sum s fun x _ ↦
      ENNReal.measurable_ofReal.comp (hG_m x)
  have hae_fin : ∀ᵐ om ∂μ, (∑' x : ℤ, ENNReal.ofReal (G x om)) < ⊤ :=
    ae_lt_top hm_sum hsum_enn.ne
  have hae_supM : ∀ᵐ om ∂μ,
      ∀ x : ℤ, ∀ τ ∈ Icc (0 : ℝ) T_N, |M' τ x om| ≤ supM x om :=
    ae_all_iff.mpr hsupM_ae
  filter_upwards [hae_fin, hae_supM] with om hfin hM_le_sup
  let Sω : ℝ := (∑' x : ℤ, ENNReal.ofReal (G x om)).toReal
  have hSω_nn : 0 ≤ Sω := ENNReal.toReal_nonneg
  have hG_le_Sω : ∀ x : ℤ, G x om ≤ Sω := fun x ↦ by
    have hle : ENNReal.ofReal (G x om) ≤ ∑' y : ℤ, ENNReal.ofReal (G y om) := by
      simpa only [tsum_eq_iSup_sum, Finset.sum_singleton] using
        le_iSup (fun s : Finset ℤ ↦ ∑ y ∈ s, ENNReal.ofReal (G y om)) {x}
    exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp hle
  have h_three : ∀ x : ℤ,
      |Z' 0 x om| ≤ Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|) ∧
      (∀ τ ∈ Icc (0 : ℝ) T_N,
        |M' τ x om| ≤ Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|)) ∧
      W x om ≤ Sω * Real.exp (2 * (β₀ + 1) * |(x : ℝ)|) := fun x ↦ by
    have hGx := hG_le_Sω x
    have hmul : |Z' 0 x om| ^ 2 + supM x om ^ 2 + W x om ≤
        Sω * Real.exp (2 * (β₀ + 1) * |(x : ℝ)|) := by
      have h1 := mul_le_mul_of_nonneg_left hGx (Real.exp_pos (2 * (β₀ + 1) * |(x : ℝ)|)).le
      dsimp only [G] at h1
      rw [← mul_assoc, ← Real.exp_add,
        show 2 * (β₀ + 1) * |(x : ℝ)| + -2 * (β₀ + 1) * |(x : ℝ)| = 0 by ring,
        Real.exp_zero, one_mul, mul_comm (Real.exp _)] at h1
      exact h1
    have hW_nn : 0 ≤ W x om := intervalIntegral.integral_nonneg hTN_nn fun _ _ ↦ sq_nonneg _
    have hexp2 : Real.exp ((β₀ + 1) * |(x : ℝ)|) ^ 2 =
        Real.exp (2 * (β₀ + 1) * |(x : ℝ)|) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hZ0_sq :
        |Z' 0 x om| ^ 2 ≤ (Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hSω_nn, hexp2]
      linarith [sq_nonneg (supM x om)]
    have hM_sq : ∀ τ ∈ Icc (0 : ℝ) T_N,
        |M' τ x om| ^ 2 ≤
          (Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|)) ^ 2 := fun τ hτ ↦ by
      have hm1 : |M' τ x om| ^ 2 ≤ supM x om ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hM_le_sup x τ hτ) 2
      rw [mul_pow, Real.sq_sqrt hSω_nn, hexp2]
      linarith [sq_nonneg |Z' 0 x om|]
    refine ⟨(abs_le_of_sq_le_sq' hZ0_sq (by positivity)).2,
      fun τ hτ ↦ (abs_le_of_sq_le_sq' (hM_sq τ hτ) (by positivity)).2,
      by linarith [sq_nonneg |Z' 0 x om|, sq_nonneg (supM x om)]⟩
  have hCS_int : ∀ x : ℤ, ∫ u in (0 : ℝ)..T_N, |Z' u x om| ≤
      Real.sqrt T_N * Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|) := fun x ↦ by
    have hcad_abs : IsCadlag (fun u : Icc 0 T_N ↦ |Z' u.1 x om|) :=
      (hU.Z'_cad om x).continuous_comp continuous_abs
    have hi_abs := DiscreteHeat.intervalIntegrable_of_isCadlag
      (f := fun u ↦ |Z' u x om|) hcad_abs ⟨le_rfl, hTN_nn⟩ ⟨hTN_nn, le_rfl⟩
    have hpt : (∫ u in (0 : ℝ)..T_N, |Z' u x om|) ^ 2 ≤ T_N * W x om := by
      rcases eq_or_lt_of_le hTN_nn with h0 | hpos
      · rw [← h0]; simp
      · have hμIoc : IsFiniteMeasure (volume.restrict (Ioc 0 T_N)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        obtain ⟨M, _, hM⟩ := DiscreteHeat.exists_abs_le_of_isCadlag
          (f := fun u ↦ Z' u x om) (hU.Z'_cad om x)
        have hflp : MemLp (fun u ↦ |Z' u x om|) (ENNReal.ofReal 2)
            (volume.restrict (Ioc 0 T_N)) :=
          MemLp.of_bound hi_abs.1.aestronglyMeasurable M
            (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hM u (Ioc_subset_Icc_self hu))
        have hglp : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
            (volume.restrict (Ioc 0 T_N)) := memLp_const 1
        have hpq : Real.HolderConjugate (2 : ℝ) 2 := by
          rw [Real.holderConjugate_iff]; norm_num
        have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioc 0 T_N)) hpq
          (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ ↦ zero_le_one) hflp hglp
        have hg_val : (∫ u in Ioc 0 T_N, (1 : ℝ) ^ (2 : ℝ)) = T_N := by
          simp_rw [Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
            Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hTN_nn]
        rw [hg_val] at hh
        simp only [mul_one, ← intervalIntegral.integral_of_le hTN_nn, Real.rpow_two] at hh
        have hsq := pow_le_pow_left₀
          (intervalIntegral.integral_nonneg hTN_nn fun _ _ ↦ abs_nonneg _) hh 2
        rw [mul_pow,
          ← Real.rpow_natCast ((∫ a in (0 : ℝ)..T_N, |Z' a x om| ^ 2) ^ (1 / (2 : ℝ))) 2,
          ← Real.rpow_natCast (T_N ^ (1 / (2 : ℝ))) 2,
          ← Real.rpow_mul (intervalIntegral.integral_nonneg hTN_nn fun _ _ ↦ sq_nonneg _),
          ← Real.rpow_mul hTN_nn] at hsq
        norm_num at hsq
        simpa only [W, Real.rpow_one, sq_abs, mul_comm T_N] using hsq
    have hsq_le : (∫ u in (0 : ℝ)..T_N, |Z' u x om|) ^ 2 ≤
        (Real.sqrt T_N * Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|)) ^ 2 := by
      refine hpt.trans ?_
      refine (mul_le_mul_of_nonneg_left (h_three x).2.2 hTN_nn).trans_eq ?_
      have hexp2 : Real.exp ((β₀ + 1) * |(x : ℝ)|) ^ 2 =
          Real.exp (2 * (β₀ + 1) * |(x : ℝ)|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt hTN_nn, Real.sq_sqrt hSω_nn, hexp2]; ring
    exact (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
  let C_Z : ℝ := Real.sqrt Sω * (2 + Real.sqrt T_N * (α * Real.exp (β₀ + 1) + α +
      C_D * ((N : ℝ) ^ 2)⁻¹))
  have hC_Z_nn : 0 ≤ C_Z := by positivity
  have hZ_exp : ∀ τ ∈ Icc (0 : ℝ) T_N, ∀ x : ℤ,
      |Z' τ x om| ≤ C_Z * Real.exp ((β₀ + 1) * |(x : ℝ)|) := fun τ hτ x ↦ by
    have heq : Z' τ x om = Z' 0 x om +
        (∫ u in (0 : ℝ)..τ, ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x +
          D' u x om)) + M' τ x om := by
      dsimp only [M']
      rw [microscopicHeatMartingale_def]
      simp_rw [intDiscreteLaplacian_eq_discreteLaplacian]
      ring
    have hint_g : IntervalIntegrable (fun u ↦
        (α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om) volume 0 τ :=
      hU.drift_int om x τ hτ
    have hint_bd : IntervalIntegrable (fun u ↦ (α / 2) * (|Z' u (x + 1) om| + |Z' u (x - 1) om| +
        2 * |Z' u x om|) + C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' u x om|) volume 0 T_N := by
      have hi : ∀ y : ℤ, IntervalIntegrable (fun u ↦ |Z' u y om|) volume 0 T_N := fun y ↦
        DiscreteHeat.intervalIntegrable_of_isCadlag
          (f := fun u ↦ |Z' u y om|) ((hU.Z'_cad om y).continuous_comp continuous_abs)
          ⟨le_rfl, hTN_nn⟩ ⟨hTN_nn, le_rfl⟩
      exact (((((hi (x + 1)).add (hi (x - 1))).add ((hi x).const_mul 2)).const_mul (α / 2)).add
        ((hi x).const_mul (C_D * ((N : ℝ) ^ 2)⁻¹)))
    have hpt_g : ∀ u ∈ Icc (0 : ℝ) τ,
        |(α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om| ≤
          (α / 2) * (|Z' u (x + 1) om| + |Z' u (x - 1) om| + 2 * |Z' u x om|) +
            C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' u x om| := fun u hu ↦ by
      have hu_TN : u ∈ Icc (0 : ℝ) T_N := ⟨hu.1, hu.2.trans hτ.2⟩
      refine (abs_add_le _ _).trans (add_le_add ?_ (hU.D'_bd om x u hu_TN))
      rw [abs_mul, abs_of_pos (half_pos hα)]
      refine mul_le_mul_of_nonneg_left ?_ (half_pos hα).le
      rw [DiscreteHeat.discreteLaplacian_def]
      calc |Z' u (x + 1) om + Z' u (x - 1) om - 2 * Z' u x om|
          ≤ |Z' u (x + 1) om + Z' u (x - 1) om| + |2 * Z' u x om| := abs_sub _ _
        _ ≤ |Z' u (x + 1) om| + |Z' u (x - 1) om| + 2 * |Z' u x om| := by
            rw [abs_mul, abs_two]; exact add_le_add (abs_add_le _ _) le_rfl
    have hint_le : |∫ u in (0 : ℝ)..τ,
        ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om)| ≤
        ∫ u in (0 : ℝ)..T_N, ((α / 2) * (|Z' u (x + 1) om| + |Z' u (x - 1) om| +
          2 * |Z' u x om|) + C_D * ((N : ℝ) ^ 2)⁻¹ * |Z' u x om|) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hτ.1).trans ?_
      refine (intervalIntegral.integral_mono_on hτ.1 hint_g.abs (hint_bd.mono_set (by
        rw [uIcc_of_le hτ.1, uIcc_of_le hTN_nn]; exact Icc_subset_Icc_right hτ.2)) hpt_g).trans ?_
      exact intervalIntegral.integral_mono_interval le_rfl hτ.1 hτ.2
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦ by positivity) hint_bd
    have hi : ∀ y : ℤ, IntervalIntegrable (fun u ↦ |Z' u y om|) volume 0 T_N := fun y ↦
      DiscreteHeat.intervalIntegrable_of_isCadlag
        (f := fun u ↦ |Z' u y om|) ((hU.Z'_cad om y).continuous_comp continuous_abs)
        ⟨le_rfl, hTN_nn⟩ ⟨hTN_nn, le_rfl⟩
    rw [intervalIntegral.integral_add
      ((((hi (x + 1)).add (hi (x - 1))).add ((hi x).const_mul 2)).const_mul (α / 2))
      ((hi x).const_mul _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hi (x + 1)).add (hi (x - 1))) ((hi x).const_mul 2),
      intervalIntegral.integral_add (hi (x + 1)) (hi (x - 1)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
    have hshift : ∀ k : ℤ, |((x + k : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(k : ℝ)| := fun k ↦ by
      push_cast; exact abs_add_le _ _
    have hexp_pm : ∀ k : ℤ, |(k : ℝ)| ≤ 1 →
        Real.exp ((β₀ + 1) * |((x + k : ℤ) : ℝ)|) ≤
          Real.exp (β₀ + 1) * Real.exp ((β₀ + 1) * |(x : ℝ)|) := fun k hk ↦ by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hshift k, hβ₀]
    have hx1 : ∫ u in (0 : ℝ)..T_N, |Z' u (x + 1) om| ≤
        Real.sqrt T_N * Real.sqrt Sω *
          (Real.exp (β₀ + 1) * Real.exp ((β₀ + 1) * |(x : ℝ)|)) :=
      (hCS_int (x + 1)).trans (mul_le_mul_of_nonneg_left
        (hexp_pm 1 (by norm_num)) (by positivity))
    have hx2 : ∫ u in (0 : ℝ)..T_N, |Z' u (x - 1) om| ≤
        Real.sqrt T_N * Real.sqrt Sω *
          (Real.exp (β₀ + 1) * Real.exp ((β₀ + 1) * |(x : ℝ)|)) :=
      (hCS_int (x - 1)).trans (mul_le_mul_of_nonneg_left
        (hexp_pm (-1) (by norm_num)) (by positivity))
    have hx0 := hCS_int x
    rw [heq]
    have h0 := (h_three x).1
    have hm := (h_three x).2.1 τ hτ
    have htri : |Z' 0 x om + (∫ u in (0 : ℝ)..τ,
          ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om)) + M' τ x om| ≤
        |Z' 0 x om| + |∫ u in (0 : ℝ)..τ,
          ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) x + D' u x om)| + |M' τ x om| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hlap_int : (α / 2) * ((∫ u in (0 : ℝ)..T_N, |Z' u (x + 1) om|) +
          (∫ u in (0 : ℝ)..T_N, |Z' u (x - 1) om|) + 2 * ∫ u in (0 : ℝ)..T_N, |Z' u x om|) +
        C_D * ((N : ℝ) ^ 2)⁻¹ * ∫ u in (0 : ℝ)..T_N, |Z' u x om| ≤
        (α / 2) * (Real.sqrt T_N * Real.sqrt Sω *
            (Real.exp (β₀ + 1) * Real.exp ((β₀ + 1) * |(x : ℝ)|)) +
          Real.sqrt T_N * Real.sqrt Sω *
            (Real.exp (β₀ + 1) * Real.exp ((β₀ + 1) * |(x : ℝ)|)) +
          2 * (Real.sqrt T_N * Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|))) +
        C_D * ((N : ℝ) ^ 2)⁻¹ * (Real.sqrt T_N * Real.sqrt Sω *
          Real.exp ((β₀ + 1) * |(x : ℝ)|)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx1 hx2)
          (mul_le_mul_of_nonneg_left hx0 zero_le_two)) (half_pos hα).le)
        (mul_le_mul_of_nonneg_left hx0 (by positivity))
    have hrhs : (Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|)) +
        ((α / 2) * (Real.sqrt T_N * Real.sqrt Sω * (Real.exp (β₀ + 1) *
            Real.exp ((β₀ + 1) * |(x : ℝ)|)) +
          Real.sqrt T_N * Real.sqrt Sω * (Real.exp (β₀ + 1) * Real.exp ((β₀ + 1) * |(x : ℝ)|)) +
          2 * (Real.sqrt T_N * Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|))) +
          C_D * ((N : ℝ) ^ 2)⁻¹ * (Real.sqrt T_N * Real.sqrt Sω *
            Real.exp ((β₀ + 1) * |(x : ℝ)|))) +
        (Real.sqrt Sω * Real.exp ((β₀ + 1) * |(x : ℝ)|)) =
        C_Z * Real.exp ((β₀ + 1) * |(x : ℝ)|) := by
      dsimp only [C_Z]; ring
    linarith [htri, h0, hm, hint_le, hlap_int, hrhs]
  let Cω : ℝ := max (max C_Z (C_D * ((N : ℝ) ^ 2)⁻¹ * C_Z)) (Real.sqrt Sω)
  refine ⟨Cω, le_max_of_le_right (Real.sqrt_nonneg Sω), fun τ hτ x ↦ ?_, ?_⟩
  · refine ⟨(hZ_exp τ hτ x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le),
      (hU.D'_bd om x τ hτ).trans ((mul_le_mul_of_nonneg_left (hZ_exp τ hτ x)
        (by positivity)).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            (Real.exp_pos _).le)),
      ((h_three x).2.1 τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_pos _).le)⟩
  · intro a b τ ha hat htb hb x
    have hsub : Icc a b ⊆ Icc (0 : ℝ) T_N := Icc_subset_Icc ha hb
    have hτ_ab : τ ∈ Icc a b := ⟨hat, htb⟩
    refine DiscreteHeat.discreteHeat_duhamel_fubini (C := Cω) (m := fun t y ↦ M' t y om)
      hα hτ_ab (le_max_of_le_right (Real.sqrt_nonneg Sω)) (by positivity)
      (fun y ↦ isCadlag_restrict_Icc (f := fun t ↦ Z' t y om) hsub (hU.Z'_cad om y))
      (fun y ↦ isCadlag_restrict_Icc (f := fun t ↦ M' t y om) hsub (hU.M'_cad om y))
      (fun s hs y ↦ ?_) (fun s hs y ↦ ?_)
      (fun u hu y ↦ (hZ_exp u (hsub hu) y).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_pos _).le))
      (fun u hu y ↦ (hU.D'_bd om y u (hsub hu)).trans ((mul_le_mul_of_nonneg_left
        (hZ_exp u (hsub hu) y) (by positivity)).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
            (Real.exp_pos _).le))) x
    · exact ((hU.drift_int om y s (hsub hs)).mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le (ha.trans hs.1)]
        exact Icc_subset_Icc_left ha))
    · have hs_TN := hsub hs
      have ha_TN : a ∈ Icc 0 T_N := hsub ⟨le_rfl, hat.trans htb⟩
      have hsub_int : (∫ u in a..s,
          ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y + D' u y om)) =
          (∫ u in (0 : ℝ)..s,
            ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y + D' u y om)) -
          ∫ u in (0 : ℝ)..a,
            ((α / 2) * DiscreteHeat.discreteLaplacian (Z' u · om) y + D' u y om) := by
        symm
        exact intervalIntegral.integral_interval_sub_left
          (hU.drift_int om y s hs_TN) (hU.drift_int om y a ha_TN)
      rw [hsub_int]
      dsimp only [M']
      simp only [microscopicHeatMartingale_def, intDiscreteLaplacian_eq_discreteLaplacian]
      ring

/-- Exponential monotonicity of the discrete heat kernel in time: for $\alpha > 0$ and
$0 \le s_1 \le s_2$, $p_{s_1}(z) \le \exp(\alpha (s_2 - s_1))\,p_{s_2}(z)$. -/
theorem discreteHeatKernel_le_exp_mul {α s₁ s₂ : ℝ} (hα : 0 < α) (hs₁ : 0 ≤ s₁)
    (hs₁₂ : s₁ ≤ s₂) (z : ℤ) :
    DiscreteHeat.discreteHeatKernel α s₁ z ≤
      Real.exp (α * (s₂ - s₁)) * DiscreteHeat.discreteHeatKernel α s₂ z := by
  let δ : ℝ := s₂ - s₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hs₁₂
  have hp0 : Real.exp (-α * δ) ≤ DiscreteHeat.discreteHeatKernel α δ 0 := by
    rw [DiscreteHeat.discreteHeatKernel_eq_poisson_tsum hα hδ 0]
    have hsum : Summable fun n : ℕ ↦ ((α * δ) ^ n / (n.factorial : ℝ)) *
        DiscreteHeat.ssrwProb n 0 := by
      refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (α * δ)) fun n ↦ ?_
      have hss_nn : 0 ≤ DiscreteHeat.ssrwProb n 0 := DiscreteHeat.ssrwProb_nonneg n 0
      have hss_le : DiscreteHeat.ssrwProb n 0 ≤ 1 := by
        rw [← DiscreteHeat.tsum_ssrwProb n]
        exact (DiscreteHeat.summable_ssrwProb n).le_tsum 0 fun y _ ↦
          DiscreteHeat.ssrwProb_nonneg n y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hss_nn]
      exact mul_le_of_le_one_right (by positivity) hss_le
    have hle := hsum.le_tsum 0 fun n _ ↦
      mul_nonneg (by positivity) (DiscreteHeat.ssrwProb_nonneg n 0)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      DiscreteHeat.ssrwProb_zero, ite_true, mul_one] at hle
    calc Real.exp (-α * δ) = Real.exp (-α * δ) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-α * δ) * ∑' n : ℕ, ((α * δ) ^ n / (n.factorial : ℝ)) *
            DiscreteHeat.ssrwProb n 0 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  have hconv := DiscreteHeat.tsum_discreteHeatKernel_conv hα hs₁ hδ z
  rw [show s₁ + δ = s₂ by dsimp only [δ]; ring] at hconv
  have hterm :
      DiscreteHeat.discreteHeatKernel α s₁ z * DiscreteHeat.discreteHeatKernel α δ 0 ≤
      DiscreteHeat.discreteHeatKernel α s₂ z := by
    rw [← hconv]
    have hle := (DiscreteHeat.summable_discreteHeatKernel_mul α s₁ δ z).le_tsum 0 fun y _ ↦
      mul_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
    simpa only [sub_zero] using hle
  have h1 : DiscreteHeat.discreteHeatKernel α s₁ z * Real.exp (-α * δ) ≤
      DiscreteHeat.discreteHeatKernel α s₂ z :=
    (mul_le_mul_of_nonneg_left hp0 (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)).trans hterm
  calc DiscreteHeat.discreteHeatKernel α s₁ z
      = Real.exp (α * δ) * (DiscreteHeat.discreteHeatKernel α s₁ z * Real.exp (-α * δ)) := by
          rw [mul_left_comm, ← Real.exp_add,
            show α * δ + -α * δ = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ Real.exp (α * δ) * DiscreteHeat.discreteHeatKernel α s₂ z :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

/-- Box exhaustion `L → ∞` of `pathwiseKernelIntegral` against the backward discrete heat kernel
reproduces the Fubini-swapped Duhamel noise integral under exponential spatial growth of `m`. -/
theorem pathwiseKernelIntegral_tendsto_duhamel_noise
    {α a τ C_m β : ℝ} (hα : 0 < α) (haτ : a ≤ τ)
    (hC_m : 0 ≤ C_m) (hβ : 0 ≤ β) {m : ℝ → ℤ → ℝ}
    (hm_cad : ∀ y : ℤ, IsCadlag (fun t : Icc a τ ↦ m t.1 y))
    (hm_bd : ∀ u ∈ Icc a τ, ∀ y : ℤ, |m u y - m a y| ≤ C_m * Real.exp (β * |(y : ℝ)|))
    (x : ℤ) :
    let K : ℝ → ℤ → ℝ := fun u y ↦ DiscreteHeat.discreteHeatKernel α (τ - u) (x - y)
    let K' : ℝ → ℤ → ℝ := fun u y ↦
      -((α / 2) * DiscreteHeat.discreteLaplacian
        (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y))
    Tendsto (fun L : ℕ ↦
        DiscreteHeat.pathwiseKernelIntegral a τ (DiscreteHeat.latticeBox L) K K' m)
      atTop
      (𝓝 ((m τ x - m a x) + ∫ u in a..τ, ∑' y : ℤ,
        (α / 2) * DiscreteHeat.discreteLaplacian (DiscreteHeat.discreteHeatKernel α (τ - u))
          (x - y) * (m u y - m a y))) := by
  intro K K'
  let F : ℤ → ℝ := fun y ↦ DiscreteHeat.discreteHeatKernel α 0 (x - y) * (m τ y - m a y) +
    ∫ u in a..τ, (α / 2) *
      DiscreteHeat.discreteLaplacian (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) *
      (m u y - m a y)
  have hF_sum : Summable F := by
    refine Summable.add ?_ ?_
    · refine summable_of_ne_finset_zero (s := {x}) fun y hy ↦ ?_
      rw [Finset.mem_singleton] at hy
      rw [DiscreteHeat.discreteHeatKernel_zero_time hα,
        ite_eq_right (sub_ne_zero.mpr (Ne.symm hy)), zero_mul]
    · have h_cad_diff : ∀ y : ℤ, IsCadlag (fun t : Icc a τ ↦ m t.1 y - m a y) :=
        fun y ↦ (hm_cad y).sub IsCadlag.const
      have h_int : ∀ y : ℤ, IntervalIntegrable (fun u ↦ (α / 2) *
          DiscreteHeat.discreteLaplacian (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) *
          (m u y - m a y)) volume a τ := fun y ↦ by
        refine (DiscreteHeat.intervalIntegrable_of_isCadlag (h_cad_diff y)
          ⟨le_rfl, haτ⟩ ⟨haτ, le_rfl⟩).continuousOn_mul ?_
        rw [uIcc_of_le haτ]
        refine ContinuousOn.const_mul ?_ (α / 2)
        refine (((DiscreteHeat.continuous_discreteLaplacian_discreteHeatFourier α
          (x - y)).comp ((continuous_const (y := τ)).sub continuous_id)).continuousOn).congr
            fun u hu ↦ ?_
        simp only [Function.comp_apply, Pi.sub_apply, id_eq]
        rw [show DiscreteHeat.discreteHeatKernel α (τ - u) =
            DiscreteHeat.discreteHeatFourier α (τ - u) from
          funext (DiscreteHeat.discreteHeatKernel_eq_discreteHeatFourier
            hα (sub_nonneg.mpr hu.2))]
      have hshift_sum : ∀ k : ℤ,
          Summable fun y : ℤ ↦
            DiscreteHeat.discreteHeatKernel α (τ - a) (x - y + k) * Real.exp (β * |(y : ℝ)|) :=
        fun k ↦ by
          have h0 := (DiscreteHeat.summable_discreteHeatKernel_mul_exp_abs
            α (τ - a) β).comp_injective
              (show Function.Injective (fun y : ℤ ↦ x + k - y) from
                fun y₁ y₂ h ↦ by dsimp only at h; omega)
          refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg
            (DiscreteHeat.discreteHeatKernel_nonneg _ _ _) (Real.exp_pos _).le) (fun y ↦ ?_)
            (h0.mul_left (Real.exp (β * |((x + k : ℤ) : ℝ)|)))
          change DiscreteHeat.discreteHeatKernel α (τ - a) (x - y + k) *
              Real.exp (β * |(y : ℝ)|) ≤
            Real.exp (β * |((x + k : ℤ) : ℝ)|) *
              (DiscreteHeat.discreteHeatKernel α (τ - a) (x + k - y) *
                Real.exp (β * |((x + k - y : ℤ) : ℝ)|))
          rw [show x - y + k = x + k - y by omega, mul_left_comm, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
            (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
          have htri : |(y : ℝ)| ≤ |((x + k : ℤ) : ℝ)| + |((x + k - y : ℤ) : ℝ)| := by
            calc |(y : ℝ)| = |((x + k : ℤ) : ℝ) - ((x + k - y : ℤ) : ℝ)| := by
                  congr 1; push_cast; ring
              _ ≤ |((x + k : ℤ) : ℝ)| + |((x + k - y : ℤ) : ℝ)| := abs_sub _ _
          nlinarith [hβ]
      let C₁ : ℝ := (τ - a) * ((α / 2) * Real.exp (α * (τ - a)) * C_m)
      have h_abs_sum : Summable fun y : ℤ ↦ ∫ u in a..τ, |(α / 2) *
          DiscreteHeat.discreteLaplacian (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) *
          (m u y - m a y)| := by
        let G : ℤ → ℝ := fun y ↦ C₁ *
          ((DiscreteHeat.discreteHeatKernel α (τ - a) (x - y + 1) +
            DiscreteHeat.discreteHeatKernel α (τ - a) (x - y - 1) +
            2 * DiscreteHeat.discreteHeatKernel α (τ - a) (x - y)) * Real.exp (β * |(y : ℝ)|))
        have hG_sum : Summable G :=
          (((hshift_sum 1).add (hshift_sum (-1))).add ((hshift_sum 0).mul_left 2)).congr
            (fun y ↦ by simp [sub_eq_add_neg]; ring) |>.mul_left C₁
        refine Summable.of_nonneg_of_le (fun y ↦ intervalIntegral.integral_nonneg haτ fun _ _ ↦
          abs_nonneg _) (fun y ↦ ?_) hG_sum
        have h_u_le : ∀ u ∈ Icc a τ, |(α / 2) *
            DiscreteHeat.discreteLaplacian (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) *
            (m u y - m a y)| ≤
            (α / 2) * Real.exp (α * (τ - a)) * C_m *
              ((DiscreteHeat.discreteHeatKernel α (τ - a) (x - y + 1) +
                DiscreteHeat.discreteHeatKernel α (τ - a) (x - y - 1) +
                2 * DiscreteHeat.discreteHeatKernel α (τ - a) (x - y)) *
                Real.exp (β * |(y : ℝ)|)) := fun u hu ↦ by
          have hexp_mono : Real.exp (α * ((τ - a) - (τ - u))) ≤ Real.exp (α * (τ - a)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hα.le)
          have hlap : |DiscreteHeat.discreteLaplacian (DiscreteHeat.discreteHeatKernel α (τ - u))
              (x - y)| ≤ Real.exp (α * (τ - a)) *
                (DiscreteHeat.discreteHeatKernel α (τ - a) (x - y + 1) +
                  DiscreteHeat.discreteHeatKernel α (τ - a) (x - y - 1) +
                  2 * DiscreteHeat.discreteHeatKernel α (τ - a) (x - y)) := by
            rw [DiscreteHeat.discreteLaplacian_def]
            have hnn1 := DiscreteHeat.discreteHeatKernel_nonneg α (τ - u) (x - y + 1)
            have hnn2 := DiscreteHeat.discreteHeatKernel_nonneg α (τ - u) (x - y - 1)
            have hnn0 := DiscreteHeat.discreteHeatKernel_nonneg α (τ - u) (x - y)
            calc |DiscreteHeat.discreteHeatKernel α (τ - u) (x - y + 1) +
                    DiscreteHeat.discreteHeatKernel α (τ - u) (x - y - 1) -
                    2 * DiscreteHeat.discreteHeatKernel α (τ - u) (x - y)|
                ≤ DiscreteHeat.discreteHeatKernel α (τ - u) (x - y + 1) +
                    DiscreteHeat.discreteHeatKernel α (τ - u) (x - y - 1) +
                    2 * DiscreteHeat.discreteHeatKernel α (τ - u) (x - y) := by
                  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
                  · rw [abs_of_nonneg (add_nonneg hnn1 hnn2)]
                  · rw [abs_of_nonneg (mul_nonneg zero_le_two hnn0)]
              _ ≤ Real.exp (α * (τ - a)) *
                    DiscreteHeat.discreteHeatKernel α (τ - a) (x - y + 1) +
                    Real.exp (α * (τ - a)) *
                    DiscreteHeat.discreteHeatKernel α (τ - a) (x - y - 1) +
                    2 * (Real.exp (α * (τ - a)) *
                      DiscreteHeat.discreteHeatKernel α (τ - a) (x - y)) := by
                  have hd : ∀ z, DiscreteHeat.discreteHeatKernel α (τ - u) z ≤
                      Real.exp (α * (τ - a)) * DiscreteHeat.discreteHeatKernel α (τ - a) z :=
                    fun z ↦ (discreteHeatKernel_le_exp_mul hα (sub_nonneg.mpr hu.2)
                      (by linarith [hu.1]) z).trans (mul_le_mul_of_nonneg_right hexp_mono
                        (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
                  linarith [hd (x - y + 1), hd (x - y - 1), hd (x - y)]
              _ = _ := by ring
          rw [abs_mul, abs_mul, abs_of_pos (half_pos hα)]
          calc (α / 2) * |DiscreteHeat.discreteLaplacian
                (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y)| * |m u y - m a y|
              ≤ (α / 2) * (Real.exp (α * (τ - a)) *
                  (DiscreteHeat.discreteHeatKernel α (τ - a) (x - y + 1) +
                    DiscreteHeat.discreteHeatKernel α (τ - a) (x - y - 1) +
                    2 * DiscreteHeat.discreteHeatKernel α (τ - a) (x - y))) *
                  (C_m * Real.exp (β * |(y : ℝ)|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hlap (half_pos hα).le) (hm_bd u hu y)
                  (abs_nonneg _) (mul_nonneg (half_pos hα).le (mul_nonneg (Real.exp_pos _).le
                    (add_nonneg (add_nonneg (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)
                      (DiscreteHeat.discreteHeatKernel_nonneg _ _ _))
                      (mul_nonneg zero_le_two (DiscreteHeat.discreteHeatKernel_nonneg _ _ _)))))
            _ = _ := by ring
        calc ∫ u in a..τ, |(α / 2) * DiscreteHeat.discreteLaplacian
                (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) * (m u y - m a y)|
            ≤ ∫ _u in a..τ, (α / 2) * Real.exp (α * (τ - a)) * C_m *
                ((DiscreteHeat.discreteHeatKernel α (τ - a) (x - y + 1) +
                  DiscreteHeat.discreteHeatKernel α (τ - a) (x - y - 1) +
                  2 * DiscreteHeat.discreteHeatKernel α (τ - a) (x - y)) *
                  Real.exp (β * |(y : ℝ)|)) :=
              intervalIntegral.integral_mono_on haτ (h_int y).abs intervalIntegrable_const h_u_le
          _ = G y := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [G, C₁]; ring
      exact Summable.of_norm_bounded h_abs_sum fun y ↦
        (Real.norm_eq_abs _).trans_le (intervalIntegral.abs_integral_le_integral_abs haτ)
  have hpk_eq : ∀ L : ℕ,
      DiscreteHeat.pathwiseKernelIntegral a τ (DiscreteHeat.latticeBox L) K K' m =
        ∑ y ∈ DiscreteHeat.latticeBox L, F y := fun L ↦ by
    rw [DiscreteHeat.pathwiseKernelIntegral_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [K, K', F]
    rw [sub_self, show (fun u ↦ -((α / 2) * DiscreteHeat.discreteLaplacian
        (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y)) * (m u y - m a y)) =
        fun u ↦ -((α / 2) * DiscreteHeat.discreteLaplacian
          (DiscreteHeat.discreteHeatKernel α (τ - u)) (x - y) * (m u y - m a y)) by ext; ring,
      intervalIntegral.integral_neg, sub_neg_eq_add]
  simp_rw [hpk_eq]
  rw [← DiscreteHeat.discreteHeat_duhamel_noise_tsum_eq_integral hα ⟨haτ, le_rfl⟩ hC_m hβ
    hm_cad hm_bd x]
  refine hF_sum.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ?_)
  refine ⟨s.sup Int.natAbs, fun L hL y hy ↦ DiscreteHeat.mem_latticeBox_of_le ?_⟩
  have h1 : y.natAbs ≤ L := (Finset.le_sup hy).trans hL
  have h2 : (|y| : ℤ) = (y.natAbs : ℤ) := Int.abs_eq_natAbs y
  omega

end AeExpGrowthAndDuhamel

end ProbabilityTheory.MicroscopicLimit
