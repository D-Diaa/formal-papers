module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Distribution.Sobolev

import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Zero-Trace Vector-Valued Bessel Potential Spaces and Riemann–Liouville $L^p$ Theory

Develops the zero-trace vector-valued Bessel potential predicate
`MeasureTheory.MemZeroTraceBesselPotential` modelling ${}_0 H_p^s((0, T); X)$ via whole-line
Bessel potential extensions in $H_p^s(\mathbb{R}; X)$ vanishing almost everywhere on $(-\infty, 0)$,
together with the $L^1((0, T); X)$ Riemann–Liouville fractional inversion theory and the
supercritical $L^p((0, T); X) \to C([0, T]; X)$ Hölder continuity and quantitative norm bounds for
the left-sided Riemann–Liouville fractional integral $I_{0^+}^\gamma$.

## Main declarations

- `MeasureTheory.MemZeroTraceBesselPotential`, `MeasureTheory.memZeroTraceBesselPotential_def`,
  `MeasureTheory.memZeroTraceBesselPotential_iff`,
  `MeasureTheory.zeroTraceBesselPotentialSubmodule`:
  zero-trace Bessel potential membership predicate on $(0, T)$ and bundled $\mathbb{C}$-submodule.
- `MeasureTheory.memZeroTraceBesselPotential_zero`, `MeasureTheory.MemZeroTraceBesselPotential.add`,
  `MeasureTheory.MemZeroTraceBesselPotential.neg`, `MeasureTheory.MemZeroTraceBesselPotential.sub`,
  `MeasureTheory.MemZeroTraceBesselPotential.smul`,
  `MeasureTheory.MemZeroTraceBesselPotential.congr_ae`,
  `MeasureTheory.MemZeroTraceBesselPotential.mono_right`,
  `MeasureTheory.MemZeroTraceBesselPotential.of_nonpos`,
  `MeasureTheory.MemZeroTraceBesselPotential.memLp_restrict`,
  `MeasureTheory.MemZeroTraceBesselPotential.mono_order_two`: algebraic closure, invariance under
  almost-everywhere equality and interval restriction, and $L^p((0, T); X)$ integrability.
- `MeasureTheory.riemannLiouvilleIntegral_congr_ae_Ioo_of_le`,
  `MeasureTheory.riemannLiouvilleDeriv_congr_ae_Ioo`,
  `MeasureTheory.riemannLiouvilleIntegral_one_sub_riemannLiouvilleIntegral`,
  `MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral_ae`,
  `MeasureTheory.riemannLiouvilleIntegral_ae_injOn`: almost-everywhere congruence on $(0, T)$,
  $L^1((0, T); X)$ complementary semigroup identity $I_{0^+}^{1 - \gamma} I_{0^+}^\gamma g(t) =
  \int_{(0, t)} g$, almost-everywhere Abel left-inversion $D_{0^+}^\gamma I_{0^+}^\gamma g = g$,
  and almost-everywhere injectivity of $I_{0^+}^\gamma$.
- `MeasureTheory.norm_riemannLiouvilleIntegral_sub_le_of_memLp`,
  `MeasureTheory.norm_riemannLiouvilleIntegral_le_of_memLp`,
  `MeasureTheory.exists_norm_riemannLiouvilleIntegral_le_of_memLp`,
  `MeasureTheory.continuousOn_riemannLiouvilleIntegral_of_inv_lt_memLp`: supercritical
  $(\gamma - 1 / p)$ Hölder difference estimate, uniform $L^\infty([0, T]; X)$ bound, and
  continuity on $[0, T]$ for $0 < \gamma < 1$ and $p > 1 / \gamma$.
- `MeasureTheory.not_bddAbove_norm_riemannLiouvilleIntegral_subcritical`,
  `MeasureTheory.not_continuousOn_riemannLiouvilleIntegral_subcritical`: subcritical counterexample
  at $\gamma = 1 / 2$ and $p = 3 / 2 < 1 / \gamma$ via $g(t) = t^{-3/5}$.
-/

public section

open Filter Set
open scoped ENNReal SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Zero-Trace Vector-Valued Bessel Potential Spaces -/

section ZeroTraceDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Membership in the zero-trace vector-valued Bessel potential space ${}_0 H_p^s((0, T); X)$:
a function $w : \mathbb{R} \to X$ belongs to ${}_0 H_p^s((0, T); X)$ if it admits a whole-line
extension $W \in L^p(\mathbb{R}; X) \cap H_p^s(\mathbb{R}; X)$ vanishing almost everywhere on
$(-\infty, 0)$ and agreeing almost everywhere with $w$ on $(0, T)$. -/
def MemZeroTraceBesselPotential (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℝ) (w : ℝ → X) : Prop :=
  ∃ W : Lp X p (volume : Measure ℝ),
    TemperedDistribution.MemSobolev s p (W : 𝓢'(ℝ, X)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Iio 0), W t = 0) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), W t = w t)

/-- Definitional unfolding of `MeasureTheory.MemZeroTraceBesselPotential`. -/
lemma memZeroTraceBesselPotential_def (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℝ) (w : ℝ → X) :
    MemZeroTraceBesselPotential s p T w ↔
      ∃ W : Lp X p (volume : Measure ℝ),
        TemperedDistribution.MemSobolev s p (W : 𝓢'(ℝ, X)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Iio 0), W t = 0) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), W t = w t) := Iff.rfl

/-- Unfolding equivalence for `MeasureTheory.MemZeroTraceBesselPotential`. -/
@[grind =]
theorem memZeroTraceBesselPotential_iff {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ} {w : ℝ → X} :
    MemZeroTraceBesselPotential s p T w ↔
      ∃ W : Lp X p (volume : Measure ℝ),
        TemperedDistribution.MemSobolev s p (W : 𝓢'(ℝ, X)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Iio 0), W t = 0) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), W t = w t) := Iff.rfl

/-- The zero function belongs to `MemZeroTraceBesselPotential s p T` for every `s`, `p`, and `T`. -/
@[simp]
theorem memZeroTraceBesselPotential_zero (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℝ) :
    MemZeroTraceBesselPotential s p T (0 : ℝ → X) := by
  refine ⟨0, ?_, ?_, ?_⟩
  · rw [← Lp.toTemperedDistributionCLM_apply, map_zero]
    exact TemperedDistribution.memSobolev_fun_zero ℝ X s p
  · exact ae_restrict_of_ae (Lp.coeFn_zero X p volume)
  · exact ae_restrict_of_ae (Lp.coeFn_zero X p volume)

/-- `MemZeroTraceBesselPotential` is closed under addition. -/
theorem MemZeroTraceBesselPotential.add {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    {w₁ w₂ : ℝ → X} (hw₁ : MemZeroTraceBesselPotential s p T w₁)
    (hw₂ : MemZeroTraceBesselPotential s p T w₂) :
    MemZeroTraceBesselPotential s p T (w₁ + w₂) := by
  rcases hw₁ with ⟨W₁, hS₁, h0₁, hI₁⟩
  rcases hw₂ with ⟨W₂, hS₂, h0₂, hI₂⟩
  refine ⟨W₁ + W₂, ?_, ?_, ?_⟩
  · rw [← Lp.toTemperedDistributionCLM_apply, map_add]
    exact hS₁.add hS₂
  · filter_upwards [ae_restrict_of_ae (Lp.coeFn_add W₁ W₂), h0₁, h0₂] with t ht h₁ h₂
    rw [ht, Pi.add_apply, h₁, h₂, add_zero]
  · filter_upwards [ae_restrict_of_ae (Lp.coeFn_add W₁ W₂), hI₁, hI₂] with t ht h₁ h₂
    rw [ht, Pi.add_apply, h₁, h₂, Pi.add_apply]

/-- `MemZeroTraceBesselPotential` is closed under negation. -/
theorem MemZeroTraceBesselPotential.neg {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    {w : ℝ → X} (hw : MemZeroTraceBesselPotential s p T w) :
    MemZeroTraceBesselPotential s p T (-w) := by
  rcases hw with ⟨W, hS, h0, hI⟩
  refine ⟨-W, ?_, ?_, ?_⟩
  · rw [← Lp.toTemperedDistributionCLM_apply, map_neg]
    exact hS.neg
  · filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg W), h0] with t ht h₁
    rw [ht, Pi.neg_apply, h₁, neg_zero]
  · filter_upwards [ae_restrict_of_ae (Lp.coeFn_neg W), hI] with t ht h₁
    rw [ht, Pi.neg_apply, h₁, Pi.neg_apply]

/-- `MemZeroTraceBesselPotential` is closed under subtraction. -/
theorem MemZeroTraceBesselPotential.sub {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    {w₁ w₂ : ℝ → X} (hw₁ : MemZeroTraceBesselPotential s p T w₁)
    (hw₂ : MemZeroTraceBesselPotential s p T w₂) :
    MemZeroTraceBesselPotential s p T (w₁ - w₂) := by
  rcases hw₁ with ⟨W₁, hS₁, h0₁, hI₁⟩
  rcases hw₂ with ⟨W₂, hS₂, h0₂, hI₂⟩
  refine ⟨W₁ - W₂, ?_, ?_, ?_⟩
  · rw [← Lp.toTemperedDistributionCLM_apply, map_sub]
    exact hS₁.sub hS₂
  · filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub W₁ W₂), h0₁, h0₂] with t ht h₁ h₂
    rw [ht, Pi.sub_apply, h₁, h₂, sub_zero]
  · filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub W₁ W₂), hI₁, hI₂] with t ht h₁ h₂
    rw [ht, Pi.sub_apply, h₁, h₂, Pi.sub_apply]

/-- `MemZeroTraceBesselPotential` is closed under complex scalar multiplication. -/
theorem MemZeroTraceBesselPotential.smul {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    (c : ℂ) {w : ℝ → X} (hw : MemZeroTraceBesselPotential s p T w) :
    MemZeroTraceBesselPotential s p T (c • w) := by
  rcases hw with ⟨W, hS, h0, hI⟩
  refine ⟨c • W, ?_, ?_, ?_⟩
  · rw [← Lp.toTemperedDistributionCLM_apply, map_smul]
    exact hS.smul c
  · filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c W), h0] with t ht h₁
    rw [ht, Pi.smul_apply, h₁, smul_zero]
  · filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c W), hI] with t ht h₁
    rw [ht, Pi.smul_apply, h₁, Pi.smul_apply]

/-- `MemZeroTraceBesselPotential` respects almost-everywhere equality on `(0, T)`. -/
theorem MemZeroTraceBesselPotential.congr_ae {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    {w₁ w₂ : ℝ → X} (hw₁ : MemZeroTraceBesselPotential s p T w₁)
    (h : w₁ =ᵐ[volume.restrict (Ioo 0 T)] w₂) :
    MemZeroTraceBesselPotential s p T w₂ := by
  rcases hw₁ with ⟨W, hS, h0, hI⟩
  exact ⟨W, hS, h0, EventuallyEq.trans hI h⟩

/-- Restriction monotonicity: if $T_1 \le T_2$, membership on $(0, T_2)$ implies membership on
$(0, T_1)$. -/
theorem MemZeroTraceBesselPotential.mono_right {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T₁ T₂ : ℝ}
    {w : ℝ → X} (hT : T₁ ≤ T₂) (hw : MemZeroTraceBesselPotential s p T₂ w) :
    MemZeroTraceBesselPotential s p T₁ w := by
  rcases hw with ⟨W, hS, h0, hI⟩
  exact ⟨W, hS, h0, ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl) hI⟩

/-- Whenever $T \le 0$, `(0, T)` is empty and every function vacuously satisfies
`MemZeroTraceBesselPotential s p T w`. -/
theorem MemZeroTraceBesselPotential.of_nonpos {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    (hT : T ≤ 0) (w : ℝ → X) : MemZeroTraceBesselPotential s p T w := by
  refine ⟨0, ?_, ae_restrict_of_ae (Lp.coeFn_zero X p volume), ?_⟩
  · rw [← Lp.toTemperedDistributionCLM_apply, map_zero]
    exact TemperedDistribution.memSobolev_fun_zero ℝ X s p
  · rw [Ioo_eq_empty_of_le hT, Measure.restrict_empty]
    simp

/-- Every function in `MemZeroTraceBesselPotential s p T` belongs to $L^p((0, T); X)$. -/
theorem MemZeroTraceBesselPotential.memLp_restrict {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}
    {w : ℝ → X} (hw : MemZeroTraceBesselPotential s p T w) :
    MemLp w p (volume.restrict (Ioo 0 T)) := by
  rcases hw with ⟨W, -, -, hI⟩
  exact ((Lp.memLp W).restrict (Ioo 0 T)).ae_eq hI

end ZeroTraceDefs

/-- Bundled $\mathbb{C}$-submodule of functions satisfying `MemZeroTraceBesselPotential s p T`. -/
def zeroTraceBesselPotentialSubmodule (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : ℝ) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] : Submodule ℂ (ℝ → X) where
  carrier := {w | MemZeroTraceBesselPotential s p T w}
  add_mem' hw₁ hw₂ := hw₁.add hw₂
  zero_mem' := memZeroTraceBesselPotential_zero s p T
  smul_mem' c _ hw := hw.smul c

/-- Membership characterization for `MeasureTheory.zeroTraceBesselPotentialSubmodule`. -/
@[simp, grind =]
theorem mem_zeroTraceBesselPotentialSubmodule_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ} {w : ℝ → X} :
    w ∈ zeroTraceBesselPotentialSubmodule s p T X ↔ MemZeroTraceBesselPotential s p T w :=
  Iff.rfl

section ZeroTraceHilbert

/-- On a complex Hilbert space, `MemZeroTraceBesselPotential s 2 T` is monotone in the smoothness
order $s$. -/
theorem MemZeroTraceBesselPotential.mono_order_two
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {s' s T : ℝ} {w : ℝ → X} (hs : s' ≤ s) (hw : MemZeroTraceBesselPotential s 2 T w) :
    MemZeroTraceBesselPotential s' 2 T w := by
  rcases hw with ⟨W, hS, h0, hI⟩
  exact ⟨W, hS.mono hs, h0, hI⟩

end ZeroTraceHilbert

/-! ### 2. Riemann–Liouville Semigroup and Almost-Everywhere Left-Inverse on $L^1((0, T); X)$ -/

section RiemannLiouvilleL1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- If $w_1 = w_2$ almost everywhere on $(0, T)$, then $(I_{0^+}^\alpha w_1)(t) =
(I_{0^+}^\alpha w_2)(t)$ at every point $t \le T$. -/
theorem riemannLiouvilleIntegral_congr_ae_Ioo_of_le {α T t : ℝ} {w₁ w₂ : ℝ → X}
    (h : w₁ =ᵐ[volume.restrict (Ioo 0 T)] w₂) (ht : t ≤ T) :
    riemannLiouvilleIntegral α 0 w₁ t = riemannLiouvilleIntegral α 0 w₂ t := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [riemannLiouvilleIntegral_of_le ht0, riemannLiouvilleIntegral_of_le ht0]
  · rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
    have hsub : w₁ =ᵐ[volume.restrict (Ioo 0 t)] w₂ :=
      ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht) le_rfl) h
    refine integral_congr_ae ?_
    filter_upwards [hsub] with τ hτ
    rw [hτ]

/-- If $w_1 = w_2$ almost everywhere on $(0, T)$, then $(D_{0^+}^\gamma w_1)(t) =
(D_{0^+}^\gamma w_2)(t)$ at every point $t \in (0, T)$. -/
theorem riemannLiouvilleDeriv_congr_ae_Ioo {γ T t : ℝ} {w₁ w₂ : ℝ → X}
    (h : w₁ =ᵐ[volume.restrict (Ioo 0 T)] w₂) (ht : t ∈ Ioo 0 T) :
    riemannLiouvilleDeriv γ 0 w₁ t = riemannLiouvilleDeriv γ 0 w₂ t := by
  rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  exact riemannLiouvilleIntegral_congr_ae_Ioo_of_le h hy.2.le

private lemma integrableOn_beta_kernel_slice {γ τ t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hτt : τ < t) :
    IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
        ((s - τ) ^ (γ - 1) / Real.Gamma γ))
      (Ioo τ t) volume ∧
    (∫ s in Ioo τ t,
      ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
        ((s - τ) ^ (γ - 1) / Real.Gamma γ)) = 1 := by
  have h1γ : 0 < 1 - γ := by linarith
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  have hrl : RiemannLiouvilleIntegrable (1 - γ) τ (fun s : ℝ ↦ (s - τ) ^ (γ - 1)) t :=
    riemannLiouvilleIntegrable_sub_rpow h1γ (by linarith) τ t
  rw [riemannLiouvilleIntegrable_iff] at hrl
  refine ⟨?_, ?_⟩
  · refine Integrable.congr (hrl.smul (Real.Gamma γ)⁻¹) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · have hpull : (∫ s in Ioo τ t,
        ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) * ((s - τ) ^ (γ - 1) / Real.Gamma γ)) =
        (Real.Gamma γ)⁻¹ * riemannLiouvilleIntegral (1 - γ) τ (fun s ↦ (s - τ) ^ (γ - 1)) t := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      rw [smul_eq_mul]
      ring
    rw [hpull, riemannLiouvilleIntegral_sub_rpow h1γ (by linarith) hτt,
      show γ - 1 + 1 = γ by ring, show 1 - γ + (γ - 1) + 1 = 1 by ring,
      show 1 - γ + (γ - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
      inv_mul_cancel₀ hGγ.ne']

variable [CompleteSpace X]

/-- **Complementary Riemann–Liouville semigroup identity on $L^1((0, T); X)$**: for
$0 < \gamma < 1$, $g \in L^1((0, T); X)$, and every $t \in [0, T]$,
$(I_{0^+}^{1 - \gamma} (I_{0^+}^\gamma g))(t) = \int_{(0, t)} g(\tau)\,\mathrm{d}\tau$. -/
theorem riemannLiouvilleIntegral_one_sub_riemannLiouvilleIntegral
    {γ T t : ℝ} {g : ℝ → X} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hg : IntegrableOn g (Ioo 0 T) volume) (ht : t ∈ Icc 0 T) :
    riemannLiouvilleIntegral (1 - γ) 0 (riemannLiouvilleIntegral γ 0 g) t =
      ∫ τ in Ioo 0 t, g τ := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp
  · have hgt : IntegrableOn g (Ioo 0 t) volume := hg.mono_set (Ioo_subset_Ioo_right ht.2)
    let μ : Measure ℝ := volume.restrict (Ioo 0 t)
    let g₀ : ℝ → X := hgt.aestronglyMeasurable.mk g
    have hg₀_meas : StronglyMeasurable g₀ := hgt.aestronglyMeasurable.stronglyMeasurable_mk
    have hg₀_ae : g =ᵐ[μ] g₀ := hgt.aestronglyMeasurable.ae_eq_mk
    have hg₀_int : Integrable g₀ μ := hgt.congr hg₀_ae
    have hcongr_lhs : riemannLiouvilleIntegral (1 - γ) 0 (riemannLiouvilleIntegral γ 0 g) t =
        riemannLiouvilleIntegral (1 - γ) 0 (riemannLiouvilleIntegral γ 0 g₀) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦
        riemannLiouvilleIntegral_congr_ae_Ioo_of_le hg₀_ae hs.2.le
    have hcongr_rhs : (∫ τ in Ioo 0 t, g τ) = ∫ τ in Ioo 0 t, g₀ τ := integral_congr_ae hg₀_ae
    rw [hcongr_lhs, hcongr_rhs]
    have h1γ : 0 < 1 - γ := by linarith
    have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
    have hG1γ : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos h1γ
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    have hS : MeasurableSet S := (isOpen_lt continuous_snd continuous_fst).measurableSet
    let K : ℝ × ℝ → X := S.indicator fun p ↦
      (((t - p.1) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
        ((p.1 - p.2) ^ (γ - 1) / Real.Gamma γ)) • g₀ p.2
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
      refine AEStronglyMeasurable.indicator ?_ hS
      have hm1 : Measurable fun p : ℝ × ℝ ↦ (t - p.1) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ) :=
        ((measurable_const.sub measurable_fst).pow_const _).div_const _
      have hm2 : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (γ - 1) / Real.Gamma γ :=
        ((measurable_fst.sub measurable_snd).pow_const _).div_const _
      exact (hm1.mul hm2).aestronglyMeasurable.smul
        (hg₀_meas.comp_measurable measurable_snd).aestronglyMeasurable
    have hK_int : Integrable K (μ.prod μ) := by
      rw [integrable_prod_iff' hK_meas]
      refine ⟨?_, ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hsub : Ioo τ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
        obtain ⟨hker_int, -⟩ := integrableOn_beta_kernel_slice hγ0 hγ1 hτ.2
        have hint : Integrable ((Ioo τ t).indicator fun s ↦
            (((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
              ((s - τ) ^ (γ - 1) / Real.Gamma γ)) • g₀ τ) μ := by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
            Measure.restrict_restrict_of_subset hsub]
          exact hker_int.smul_const (g₀ τ)
        refine hint.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hτs : τ < s
        · have hmem : s ∈ Ioo τ t := ⟨hτs, hs.2⟩
          simp [K, S, hτs, indicator_of_mem hmem]
        · simp [K, S, hτs]
      · refine hg₀_int.norm.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        have hsub : Ioo τ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
        obtain ⟨-, hker_val⟩ := integrableOn_beta_kernel_slice hγ0 hγ1 hτ.2
        have heq : (∫ s, ‖K (s, τ)‖ ∂μ) = ∫ s, (Ioo τ t).indicator (fun s ↦
            (((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
              ((s - τ) ^ (γ - 1) / Real.Gamma γ)) * ‖g₀ τ‖) s ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          by_cases hτs : τ < s
          · have hmem : s ∈ Ioo τ t := ⟨hτs, hs.2⟩
            have hts : 0 < t - s := sub_pos.mpr hs.2
            have hsτ : 0 < s - τ := sub_pos.mpr hτs
            simp [K, S, hτs, indicator_of_mem hmem, norm_smul,
              abs_of_pos (Real.rpow_pos_of_pos hts _),
              abs_of_pos (Real.rpow_pos_of_pos hsτ _), abs_of_pos hG1γ, abs_of_pos hGγ]
          · simp [K, S, hτs]
        rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
          integral_mul_const, hker_val, one_mul]
    have hlhs : riemannLiouvilleIntegral (1 - γ) 0 (riemannLiouvilleIntegral γ 0 g₀) t =
        ∫ s, (∫ τ, K (s, τ) ∂μ) ∂μ := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo 0 s ⊆ Ioo 0 t := Ioo_subset_Ioo_right hs.2.le
      have hslice : (∫ τ, K (s, τ) ∂μ) = ∫ τ, (Ioo 0 s).indicator (fun τ ↦
          ((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) •
            (((s - τ) ^ (γ - 1) / Real.Gamma γ) • g₀ τ)) τ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        by_cases hτs : τ < s
        · have hmem : τ ∈ Ioo 0 s := ⟨hτ.1, hτs⟩
          simp [K, S, hτs, indicator_of_mem hmem, smul_smul]
        · simp [K, S, hτs]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul, riemannLiouvilleIntegral_def]
    have hrhs : (∫ τ, (∫ s, K (s, τ) ∂μ) ∂μ) = ∫ τ in Ioo 0 t, g₀ τ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hsub : Ioo τ t ⊆ Ioo 0 t := Ioo_subset_Ioo_left hτ.1.le
      obtain ⟨-, hker_val⟩ := integrableOn_beta_kernel_slice hγ0 hγ1 hτ.2
      have hslice : (∫ s, K (s, τ) ∂μ) = ∫ s, (Ioo τ t).indicator (fun s ↦
          (((t - s) ^ ((1 - γ) - 1) / Real.Gamma (1 - γ)) *
            ((s - τ) ^ (γ - 1) / Real.Gamma γ)) • g₀ τ) s ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        by_cases hτs : τ < s
        · have hmem : s ∈ Ioo τ t := ⟨hτs, hs.2⟩
          simp [K, S, hτs, indicator_of_mem hmem]
        · simp [K, S, hτs]
      rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_smul_const, hker_val, one_smul]
    rw [hlhs, ← integral_prod K hK_int, integral_prod_symm K hK_int, hrhs]

/-- **Almost-everywhere Abel left-inversion on $L^1((0, T); X)$**: for $0 < \gamma < 1$ and
$g \in L^1((0, T); X)$, $(D_{0^+}^\gamma (I_{0^+}^\gamma g))(t) = g(t)$ for almost every
$t \in (0, T)$. -/
theorem riemannLiouvilleDeriv_riemannLiouvilleIntegral_ae
    {γ T : ℝ} {g : ℝ → X} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hg : IntegrableOn g (Ioo 0 T) volume) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      riemannLiouvilleDeriv γ 0 (riemannLiouvilleIntegral γ 0 g) t = g t := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Ioo_eq_empty_of_le hT, Measure.restrict_empty]
    simp
  · have hI : IntervalIntegrable g volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hg
    filter_upwards [ae_restrict_of_ae hI.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with t hderiv ht
    have ht_uIcc : t ∈ uIcc 0 T := by
      rw [uIcc_of_le hT.le]
      exact ⟨ht.1.le, ht.2.le⟩
    have h0_uIcc : (0 : ℝ) ∈ uIcc 0 T := by
      rw [uIcc_of_le hT.le]
      exact ⟨le_rfl, hT.le⟩
    have hd0 : HasDerivAt (fun y ↦ ∫ τ in (0 : ℝ)..y, g τ) (g t) t := hderiv ht_uIcc 0 h0_uIcc
    have hev : riemannLiouvilleIntegral (1 - γ) 0 (riemannLiouvilleIntegral γ 0 g) =ᶠ[𝓝 t]
        fun y ↦ ∫ τ in (0 : ℝ)..y, g τ := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      rw [riemannLiouvilleIntegral_one_sub_riemannLiouvilleIntegral hγ0 hγ1 hg
        (Ioo_subset_Icc_self hy), intervalIntegral.integral_of_le hy.1.le,
        integral_Ioc_eq_integral_Ioo]
    rw [riemannLiouvilleDeriv_def]
    exact (hd0.congr_of_eventuallyEq hev).deriv

/-- **Almost-everywhere injectivity of $I_{0^+}^\gamma$ on $L^1((0, T); X)$**: if
$0 < \gamma < 1$, $g_1, g_2 \in L^1((0, T); X)$, and $I_{0^+}^\gamma g_1 = I_{0^+}^\gamma g_2$
almost everywhere on $(0, T)$, then $g_1 = g_2$ almost everywhere on $(0, T)$. -/
theorem riemannLiouvilleIntegral_ae_injOn {γ T : ℝ} {g₁ g₂ : ℝ → X}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hg₁ : IntegrableOn g₁ (Ioo 0 T) volume) (hg₂ : IntegrableOn g₂ (Ioo 0 T) volume)
    (h : riemannLiouvilleIntegral γ 0 g₁ =ᵐ[volume.restrict (Ioo 0 T)]
      riemannLiouvilleIntegral γ 0 g₂) :
    g₁ =ᵐ[volume.restrict (Ioo 0 T)] g₂ := by
  filter_upwards [riemannLiouvilleDeriv_riemannLiouvilleIntegral_ae hγ0 hγ1 hg₁,
    riemannLiouvilleDeriv_riemannLiouvilleIntegral_ae hγ0 hγ1 hg₂,
    ae_restrict_mem measurableSet_Ioo] with t h₁ h₂ ht
  rw [← h₁, ← h₂]
  exact riemannLiouvilleDeriv_congr_ae_Ioo h ht

end RiemannLiouvilleL1

/-! ### 3. Supercritical $L^p((0, T); X) \to C([0, T]; X)$ Continuity and Quantitative Bounds -/

section SupercriticalLp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma holderConjugate_ofReal_conj {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) := by
  rw [ENNReal.holderConjugate_iff]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hp0.le)]
  have hsum : (p / (p - 1))⁻¹ + p⁻¹ = 1 := by
    rw [inv_div]
    field_simp [hp0.ne']
    ring
  rw [hsum, ENNReal.ofReal_one]

private lemma integral_sub_rpow_Ioo_general {α a b c : ℝ} (hα : -1 < α) (hab : a ≤ b) :
    (∫ τ in Ioo a b, (c - τ) ^ α) = ((c - a) ^ (α + 1) - (c - b) ^ (α + 1)) / (α + 1) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ α) c,
      integral_rpow (Or.inl (by linarith))]

private noncomputable def rlTruncKernel (γ t : ℝ) : ℝ → ℝ :=
  (Ioo 0 t).indicator fun τ ↦ (t - τ) ^ (γ - 1) / Real.Gamma γ

private lemma norm_smul_integral_le_eLpNorm_mul
    {p q T : ℝ} {k : ℝ → ℝ} {g : ℝ → X}
    (hp : 1 < p) (hq : q = p / (p - 1))
    (hk : MemLp k (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) :
    Integrable (fun τ ↦ k τ • g τ) (volume.restrict (Ioo 0 T)) ∧
      ‖∫ τ, k τ • g τ ∂volume.restrict (Ioo 0 T)‖ ≤
        (eLpNorm k (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal *
          (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal := by
  let μ := volume.restrict (Ioo 0 T)
  have : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    hq ▸ holderConjugate_ofReal_conj hp
  have hsmul : MemLp (fun τ ↦ k τ • g τ) 1 μ := hk.smul (r := 1) hg
  have hint : Integrable (fun τ ↦ k τ • g τ) μ := memLp_one_iff_integrable.mp hsmul
  refine ⟨hint, ?_⟩
  have hle1 : ‖∫ τ, k τ • g τ ∂μ‖ ≤ ∫ τ, ‖k τ • g τ‖ ∂μ := norm_integral_le_integral_norm _
  have heq1 : (∫ τ, ‖k τ • g τ‖ ∂μ) = (eLpNorm (fun τ ↦ k τ • g τ) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm, integral_norm_eq_lintegral_eNorm] <;>
      exact hint.aestronglyMeasurable
  have hle2 : eLpNorm (fun τ ↦ k τ • g τ) 1 μ ≤
      eLpNorm k (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal p) μ :=
    eLpNorm_smul_le_mul_eLpNorm hk.aestronglyMeasurable hg.aestronglyMeasurable
  have hfin : eLpNorm k (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal p) μ ≠ ⊤ :=
    ENNReal.mul_ne_top hk.eLpNorm_ne_top hg.eLpNorm_ne_top
  exact hle1.trans (heq1.trans_le ((ENNReal.toReal_mono hfin hle2).trans_eq
    (ENNReal.toReal_mul)))

private lemma supercritical_exponents {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 / γ < p) :
    1 < p ∧ 0 < p ∧ 1 < p / (p - 1) ∧ 0 < p / (p - 1) ∧
      0 < (γ - 1) * (p / (p - 1)) + 1 ∧ 0 < γ - 1 / p := by
  have hp1 : 1 < p := (one_lt_one_div hγ0 hγ1).trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq1 : 1 < p / (p - 1) := by rw [one_lt_div (sub_pos.mpr hp1)]; linarith
  have hq0 : 0 < p / (p - 1) := zero_lt_one.trans hq1
  have hα : 0 < (γ - 1) * (p / (p - 1)) + 1 := by
    have hpγ : 1 < p * γ := (div_lt_iff₀ hγ0).mp hp
    have : (γ - 1) * (p / (p - 1)) + 1 = (p * γ - 1) / (p - 1) := by
      field_simp [(sub_pos.mpr hp1).ne']; ring
    rw [this]; exact div_pos (by linarith) (sub_pos.mpr hp1)
  have hθ : 0 < γ - 1 / p := by
    have : 1 / p < γ :=
      (div_lt_iff₀ hp0).mpr ((div_lt_iff₀ hγ0).mp hp |>.trans_eq (mul_comm _ _))
    linarith
  exact ⟨hp1, hp0, hq1, hq0, hα, hθ⟩

private lemma rlTruncKernel_memLp_and_bound {γ p T t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp : 1 / γ < p) (ht : t ∈ Icc 0 T) :
    let q := p / (p - 1)
    let α := (γ - 1) * q + 1
    MemLp (rlTruncKernel γ t) (ENNReal.ofReal q) (volume.restrict (Ioo 0 T)) ∧
      (eLpNorm (rlTruncKernel γ t) (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal ≤
        t ^ (γ - 1 / p) / (Real.Gamma γ * α ^ (1 / q)) := by
  intro q α
  obtain ⟨hp1, hp0, _, hq0, hα, hθ⟩ := supercritical_exponents hγ0 hγ1 hp
  change 0 < q at hq0; change 0 < α at hα
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  let μ := volume.restrict (Ioo 0 T)
  have hmeas : AEStronglyMeasurable (rlTruncKernel γ t) μ := by
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioo
    exact (((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hzero : rlTruncKernel γ 0 = 0 := by ext τ; simp [rlTruncKernel]
    rw [hzero]
    exact ⟨MemLp.zero, by rw [eLpNorm_zero, ENNReal.toReal_zero, Real.zero_rpow hθ.ne', zero_div]⟩
  · have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have hrpow_int : Integrable (fun τ : ℝ ↦ ‖rlTruncKernel γ t τ‖ ^ q) μ := by
      have hbase : IntegrableOn
          (fun τ : ℝ ↦ (Real.Gamma γ)⁻¹ ^ q * (t - τ) ^ ((γ - 1) * q)) (Ioo 0 t) volume := by
        have hI : IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ ((γ - 1) * q)) volume 0 t := by
          simpa [sub_self] using
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < (γ - 1) * q)
              (a := 0) (b := t)).comp_sub_left t).symm
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp hI).const_mul _
      have hind : Integrable
          ((Ioo 0 t).indicator fun τ ↦ (Real.Gamma γ)⁻¹ ^ q * (t - τ) ^ ((γ - 1) * q)) μ := by
        rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
          Measure.restrict_restrict_of_subset hsub]
        exact hbase
      refine hind.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      by_cases hτt : τ ∈ Ioo 0 t
      · have hpos : 0 < t - τ := sub_pos.mpr hτt.2
        simp only [rlTruncKernel, indicator_of_mem hτt, Real.norm_eq_abs]
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_pos hGγ,
          Real.div_rpow (by positivity) hGγ.le, ← Real.rpow_mul hpos.le,
          Real.inv_rpow hGγ.le, div_eq_mul_inv]
        ring
      · simp [rlTruncKernel, indicator_of_notMem hτt, Real.zero_rpow hq0.ne']
    have hmem : MemLp (rlTruncKernel γ t) (ENNReal.ofReal q) μ := by
      refine (integrable_norm_rpow_iff hmeas (by simp [hq0]) ENNReal.ofReal_ne_top).mp ?_
      simpa [ENNReal.toReal_ofReal hq0.le] using hrpow_int
    refine ⟨hmem, ?_⟩
    have heq_norm : (eLpNorm (rlTruncKernel γ t) (ENNReal.ofReal q) μ).toReal =
        (∫ τ, ‖rlTruncKernel γ t τ‖ ^ q ∂μ) ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hq0]) ENNReal.ofReal_ne_top hmeas,
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.toReal_rpow,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun τ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hrpow_int.aestronglyMeasurable]
      congr 2
      refine lintegral_congr fun τ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    have hint_val : (∫ τ, ‖rlTruncKernel γ t τ‖ ^ q ∂μ) =
        (Real.Gamma γ)⁻¹ ^ q * (t ^ α / α) := by
      have hcongr : (∫ τ, ‖rlTruncKernel γ t τ‖ ^ q ∂μ) =
          ∫ τ, (Ioo 0 t).indicator
            (fun τ ↦ (Real.Gamma γ)⁻¹ ^ q * (t - τ) ^ ((γ - 1) * q)) τ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        by_cases hτt : τ ∈ Ioo 0 t
        · have hpos : 0 < t - τ := sub_pos.mpr hτt.2
          simp only [rlTruncKernel, indicator_of_mem hτt, Real.norm_eq_abs]
          rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_pos hGγ,
            Real.div_rpow (by positivity) hGγ.le, ← Real.rpow_mul hpos.le,
            Real.inv_rpow hGγ.le, div_eq_mul_inv]
          ring
        · simp [rlTruncKernel, indicator_of_notMem hτt, Real.zero_rpow hq0.ne']
      rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
        integral_const_mul, integral_sub_rpow_Ioo_general (by linarith : -1 < (γ - 1) * q) ht0.le]
      simp [α, Real.zero_rpow hα.ne']
    rw [heq_norm, hint_val, Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (Real.rpow_nonneg ht0.le α) hα.le,
      ← Real.rpow_mul (inv_nonneg.mpr hGγ.le),
      mul_one_div_cancel hq0.ne', Real.rpow_one, ← Real.rpow_mul ht0.le]
    have hexp : α * (1 / q) = γ - 1 / p := by
      dsimp only [α, q]
      field_simp [hp0.ne', (sub_pos.mpr hp1).ne', hq0.ne']
      ring
    rw [hexp]
    field_simp [hGγ.ne', (Real.rpow_pos_of_pos hα (1 / q)).ne']
    exact le_rfl

private lemma rlTruncKernel_sub_eLpNorm_le {γ p T t₁ t₂ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp : 1 / γ < p) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (hle : t₁ ≤ t₂) :
    let q := p / (p - 1)
    let α := (γ - 1) * q + 1
    (eLpNorm (fun τ ↦ rlTruncKernel γ t₂ τ - rlTruncKernel γ t₁ τ)
      (ENNReal.ofReal q) (volume.restrict (Ioo 0 T))).toReal ≤
        2 ^ (1 / q) / (Real.Gamma γ * α ^ (1 / q)) * (t₂ - t₁) ^ (γ - 1 / p) := by
  intro q α
  obtain ⟨hp1, hp0, hq1, hq0, hα, hθ⟩ := supercritical_exponents hγ0 hγ1 hp
  change 1 < q at hq1; change 0 < q at hq0; change 0 < α at hα
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  let μ := volume.restrict (Ioo 0 T)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hz : (fun τ ↦ rlTruncKernel γ t₁ τ - rlTruncKernel γ t₁ τ) = 0 := sub_self _
    rw [hz, eLpNorm_zero, ENNReal.toReal_zero, sub_self, Real.zero_rpow hθ.ne', mul_zero]
  · obtain ⟨hm₁, -⟩ := rlTruncKernel_memLp_and_bound hγ0 hγ1 hp ht₁
    obtain ⟨hm₂, -⟩ := rlTruncKernel_memLp_and_bound hγ0 hγ1 hp ht₂
    have hmem : MemLp (fun τ ↦ rlTruncKernel γ t₂ τ - rlTruncKernel γ t₁ τ)
        (ENNReal.ofReal q) μ := hm₂.sub hm₁
    have hrpow_int : Integrable (fun τ ↦ ‖rlTruncKernel γ t₂ τ - rlTruncKernel γ t₁ τ‖ ^ q) μ := by
      simpa [ENNReal.toReal_ofReal hq0.le] using
        hmem.integrable_norm_rpow (by simp [hq0]) ENNReal.ofReal_ne_top
    have heq_norm : (eLpNorm (fun τ ↦ rlTruncKernel γ t₂ τ - rlTruncKernel γ t₁ τ)
        (ENNReal.ofReal q) μ).toReal =
        (∫ τ, ‖rlTruncKernel γ t₂ τ - rlTruncKernel γ t₁ τ‖ ^ q ∂μ) ^ (1 / q) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hq0]) ENNReal.ofReal_ne_top
          hmem.aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le, ← ENNReal.toReal_rpow,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun τ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hrpow_int.aestronglyMeasurable]
      congr 2
      refine lintegral_congr fun τ ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
    let dom : ℝ → ℝ :=
      (Ioo 0 t₁).indicator
        (fun τ ↦ (Real.Gamma γ)⁻¹ ^ q * ((t₁ - τ) ^ ((γ - 1) * q) - (t₂ - τ) ^ ((γ - 1) * q))) +
      (Ioo t₁ t₂).indicator
        (fun τ ↦ (Real.Gamma γ)⁻¹ ^ q * (t₂ - τ) ^ ((γ - 1) * q))
    have hdom_int1 : Integrable ((Ioo 0 t₁).indicator
        fun τ ↦ (Real.Gamma γ)⁻¹ ^ q * ((t₁ - τ) ^ ((γ - 1) * q) - (t₂ - τ) ^ ((γ - 1) * q)))
        μ := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (hle.trans ht₂.2))]
      rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
      · simp
      · have hI1 : IntervalIntegrable (fun τ : ℝ ↦ (t₁ - τ) ^ ((γ - 1) * q)) volume 0 t₁ := by
          simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < (γ - 1) * q) (a := 0) (b := t₁)).comp_sub_left t₁).symm
        have hI2 : IntervalIntegrable (fun τ : ℝ ↦ (t₂ - τ) ^ ((γ - 1) * q)) volume 0 t₁ := by
          simpa using ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith : -1 < (γ - 1) * q) (a := t₂ - t₁) (b := t₂)).comp_sub_left t₂).symm
        exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁_pos.le).mp hI1).sub
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁_pos.le).mp hI2)).const_mul _
    have hdom_int2 : Integrable ((Ioo t₁ t₂).indicator
        fun τ ↦ (Real.Gamma γ)⁻¹ ^ q * (t₂ - τ) ^ ((γ - 1) * q)) μ := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ht₁.1 ht₂.2)]
      have hI : IntervalIntegrable (fun τ : ℝ ↦ (t₂ - τ) ^ ((γ - 1) * q)) volume t₁ t₂ := by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
          (by linarith : -1 < (γ - 1) * q) (a := 0) (b := t₂ - t₁)).comp_sub_left t₂).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hI).const_mul _
    have hpt_ae : (fun τ ↦ ‖rlTruncKernel γ t₂ τ - rlTruncKernel γ t₁ τ‖ ^ q) ≤ᵐ[μ] dom := by
      have hne1 : ∀ᵐ τ ∂μ, τ ≠ t₁ := ae_restrict_of_ae (by simp [ae_iff])
      have hne2 : ∀ᵐ τ ∂μ, τ ≠ t₂ := ae_restrict_of_ae (by simp [ae_iff])
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hne1, hne2] with τ hτ hτ₁ hτ₂
      rcases lt_or_gt_of_ne hτ₁ with hlt₁ | hgt₁
      · have hmA : τ ∈ Ioo 0 t₁ := ⟨hτ.1, hlt₁⟩
        have hmB : τ ∈ Ioo 0 t₂ := ⟨hτ.1, hlt₁.trans hlt⟩
        have hnC : τ ∉ Ioo t₁ t₂ := fun h ↦ hlt₁.not_gt h.1
        simp only [rlTruncKernel, dom, Pi.add_apply, indicator_of_mem hmA, indicator_of_mem hmB,
          indicator_of_notMem hnC, add_zero]
        have hpos1 : 0 < t₁ - τ := sub_pos.mpr hlt₁
        have hpos2 : 0 < t₂ - τ := sub_pos.mpr (hlt₁.trans hlt)
        have hA_le_B : (t₂ - τ) ^ (γ - 1) ≤ (t₁ - τ) ^ (γ - 1) :=
          Real.rpow_le_rpow_of_nonpos hpos1 (by linarith) (by linarith)
        have hdiff : (t₂ - τ) ^ (γ - 1) / Real.Gamma γ - (t₁ - τ) ^ (γ - 1) / Real.Gamma γ =
            -((t₁ - τ) ^ (γ - 1) - (t₂ - τ) ^ (γ - 1)) / Real.Gamma γ := by ring
        rw [hdiff, Real.norm_eq_abs, neg_div, abs_neg, abs_div,
          abs_of_nonneg (sub_nonneg.mpr hA_le_B), abs_of_pos hGγ, div_eq_mul_inv,
          Real.mul_rpow (sub_nonneg.mpr hA_le_B) (inv_nonneg.mpr hGγ.le), mul_comm]
        gcongr
        have hpow_le := Real.add_rpow_le_rpow_add (Real.rpow_nonneg hpos2.le (γ - 1))
          (sub_nonneg.mpr hA_le_B) hq1.le
        rw [add_sub_cancel, ← Real.rpow_mul hpos2.le, ← Real.rpow_mul hpos1.le] at hpow_le
        linarith
      · rcases lt_or_gt_of_ne hτ₂ with hlt₂ | hgt₂
        · have hnA : τ ∉ Ioo 0 t₁ := fun h ↦ hgt₁.not_gt h.2
          have hmB : τ ∈ Ioo 0 t₂ := ⟨hτ.1, hlt₂⟩
          have hmC : τ ∈ Ioo t₁ t₂ := ⟨hgt₁, hlt₂⟩
          have hpos2 : 0 < t₂ - τ := sub_pos.mpr hlt₂
          simp only [rlTruncKernel, dom, Pi.add_apply, indicator_of_notMem hnA,
            indicator_of_mem hmB, indicator_of_mem hmC, zero_add, sub_zero, Real.norm_eq_abs]
          rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos2 _), abs_of_pos hGγ,
            Real.div_rpow (by positivity) hGγ.le, ← Real.rpow_mul hpos2.le,
            Real.inv_rpow hGγ.le, div_eq_mul_inv, mul_comm]
        · have hnA : τ ∉ Ioo 0 t₁ := fun h ↦ (hlt.trans hgt₂).not_gt h.2
          have hnB : τ ∉ Ioo 0 t₂ := fun h ↦ hgt₂.not_gt h.2
          have hnC : τ ∉ Ioo t₁ t₂ := fun h ↦ hgt₂.not_gt h.2
          simp [rlTruncKernel, dom, indicator_of_notMem hnA, indicator_of_notMem hnB,
            indicator_of_notMem hnC, Real.zero_rpow hq0.ne']
    have hint_le : (∫ τ, ‖rlTruncKernel γ t₂ τ - rlTruncKernel γ t₁ τ‖ ^ q ∂μ) ≤
        2 * (Real.Gamma γ)⁻¹ ^ q * ((t₂ - t₁) ^ α / α) := by
      have hmono := integral_mono_ae hrpow_int (hdom_int1.add hdom_int2) hpt_ae
      refine hmono.trans ?_
      simp only [Pi.add_apply]
      rw [integral_add hdom_int1 hdom_int2,
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right (hle.trans ht₂.2)),
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo ht₁.1 ht₂.2)]
      have hpart2 : (∫ τ in Ioo t₁ t₂, (Real.Gamma γ)⁻¹ ^ q * (t₂ - τ) ^ ((γ - 1) * q)) =
          (Real.Gamma γ)⁻¹ ^ q * ((t₂ - t₁) ^ α / α) := by
        rw [integral_const_mul, integral_sub_rpow_Ioo_general (by linarith : -1 < (γ - 1) * q) hle]
        simp [α, Real.zero_rpow hα.ne']
      have hpart1 : (∫ τ in Ioo 0 t₁,
          (Real.Gamma γ)⁻¹ ^ q * ((t₁ - τ) ^ ((γ - 1) * q) - (t₂ - τ) ^ ((γ - 1) * q))) ≤
          (Real.Gamma γ)⁻¹ ^ q * ((t₂ - t₁) ^ α / α) := by
        rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
        · rw [Ioo_self, Measure.restrict_empty, integral_zero_measure]
          positivity
        · have h1 : IntervalIntegrable (fun τ : ℝ ↦ (t₁ - τ) ^ ((γ - 1) * q)) volume 0 t₁ := by
            simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
              (by linarith : -1 < (γ - 1) * q) (a := 0) (b := t₁)).comp_sub_left t₁).symm
          have h2 : IntervalIntegrable (fun τ : ℝ ↦ (t₂ - τ) ^ ((γ - 1) * q)) volume 0 t₁ := by
            simpa using ((intervalIntegral.intervalIntegrable_rpow'
              (by linarith : -1 < (γ - 1) * q) (a := t₂ - t₁) (b := t₂)).comp_sub_left t₂).symm
          have hI1 : IntegrableOn (fun τ : ℝ ↦ (t₁ - τ) ^ ((γ - 1) * q)) (Ioo 0 t₁) volume :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁_pos.le).mp h1
          have hI2 : IntegrableOn (fun τ : ℝ ↦ (t₂ - τ) ^ ((γ - 1) * q)) (Ioo 0 t₁) volume :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₁_pos.le).mp h2
          rw [integral_const_mul, integral_sub hI1 hI2,
            integral_sub_rpow_Ioo_general (by linarith) ht₁_pos.le,
            integral_sub_rpow_Ioo_general (by linarith) ht₁_pos.le]
          simp only [α, sub_zero, sub_self, Real.zero_rpow hα.ne']
          have ht_le : t₁ ^ α ≤ t₂ ^ α := Real.rpow_le_rpow ht₁.1 hle hα.le
          have hnum : (t₁ ^ α / α - (t₂ ^ α - (t₂ - t₁) ^ α) / α) ≤ (t₂ - t₁) ^ α / α := by
            rw [← sub_div]
            exact div_le_div_of_nonneg_right (by linarith) hα.le
          exact mul_le_mul_of_nonneg_left hnum (by positivity)
      linarith [hpart1, hpart2]
    rw [heq_norm]
    have hrpow_le := Real.rpow_le_rpow (integral_nonneg fun τ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hint_le (by positivity : 0 ≤ 1 / q)
    refine hrpow_le.trans_eq ?_
    have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow (Real.rpow_nonneg hsub_pos.le α) hα.le,
      ← Real.rpow_mul (inv_nonneg.mpr hGγ.le), mul_one_div_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul hsub_pos.le]
    have hexp : α * (1 / q) = γ - 1 / p := by
      dsimp only [α, q]
      field_simp [hp0.ne', (sub_pos.mpr hp1).ne', hq0.ne']
      ring
    rw [hexp]
    field_simp [hGγ.ne', (Real.rpow_pos_of_pos hα (1 / q)).ne']

private lemma riemannLiouvilleIntegral_eq_integral_rlTruncKernel
    {γ T t : ℝ} {g : ℝ → X} (ht : t ∈ Icc 0 T) :
    riemannLiouvilleIntegral γ 0 g t =
      ∫ τ, rlTruncKernel γ t τ • g τ ∂volume.restrict (Ioo 0 T) := by
  have hsub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have heq : (fun τ ↦ rlTruncKernel γ t τ • g τ) =
      (Ioo 0 t).indicator fun τ ↦ ((t - τ) ^ (γ - 1) / Real.Gamma γ) • g τ := by
    ext τ
    by_cases hτ : τ ∈ Ioo 0 t <;> simp [rlTruncKernel, hτ]
  rw [heq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub,
    riemannLiouvilleIntegral_def]

/-- **Quantitative $(\gamma - 1 / p)$-Hölder difference estimate for $I_{0^+}^\gamma$ on
$L^p((0, T); X)$**: for $0 < \gamma < 1$, $p > 1 / \gamma$, $g \in L^p((0, T); X)$, and
$t_1, t_2 \in [0, T]$ with $q = p / (p - 1)$ and $\alpha = (\gamma - 1) q + 1$,
$\|(I_{0^+}^\gamma g)(t_2) - (I_{0^+}^\gamma g)(t_1)\| \le
\frac{2^{1/q}}{\Gamma(\gamma)\,\alpha^{1/q}} |t_2 - t_1|^{\gamma - 1/p} \|g\|_{L^p(0, T)}$. -/
theorem norm_riemannLiouvilleIntegral_sub_le_of_memLp
    {γ p T t₁ t₂ : ℝ} {g : ℝ → X} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 / γ < p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)))
    (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ‖riemannLiouvilleIntegral γ 0 g t₂ - riemannLiouvilleIntegral γ 0 g t₁‖ ≤
      (2 ^ (1 / (p / (p - 1))) /
        (Real.Gamma γ * ((γ - 1) * (p / (p - 1)) + 1) ^ (1 / (p / (p - 1))))) *
        |t₂ - t₁| ^ (γ - 1 / p) *
        (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal := by
  have hp1 : 1 < p := (one_lt_one_div hγ0 hγ1).trans hp
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [norm_sub_rev, abs_sub_comm]
    exact this ht₂ ht₁ (le_of_not_ge hle)
  let μ := volume.restrict (Ioo 0 T)
  let q := p / (p - 1)
  obtain ⟨hk₁, -⟩ := rlTruncKernel_memLp_and_bound hγ0 hγ1 hp ht₁
  obtain ⟨hk₂, -⟩ := rlTruncKernel_memLp_and_bound hγ0 hγ1 hp ht₂
  obtain ⟨hint₁, -⟩ := norm_smul_integral_le_eLpNorm_mul hp1 rfl hk₁ hg
  obtain ⟨hint₂, -⟩ := norm_smul_integral_le_eLpNorm_mul hp1 rfl hk₂ hg
  obtain ⟨-, hbd_diff⟩ := norm_smul_integral_le_eLpNorm_mul hp1 rfl (hk₂.sub hk₁) hg
  rw [riemannLiouvilleIntegral_eq_integral_rlTruncKernel ht₂,
    riemannLiouvilleIntegral_eq_integral_rlTruncKernel ht₁,
    ← integral_sub hint₂ hint₁]
  have hsub_smul : (∫ τ, (rlTruncKernel γ t₂ τ • g τ - rlTruncKernel γ t₁ τ • g τ) ∂μ) =
      ∫ τ, (rlTruncKernel γ t₂ τ - rlTruncKernel γ t₁ τ) • g τ ∂μ := by
    refine integral_congr_ae (.of_forall fun τ ↦ ?_)
    exact (sub_smul (rlTruncKernel γ t₂ τ) (rlTruncKernel γ t₁ τ) (g τ)).symm
  rw [hsub_smul, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact hbd_diff.trans (mul_le_mul_of_nonneg_right
    (rlTruncKernel_sub_eLpNorm_le hγ0 hγ1 hp ht₁ ht₂ hle) ENNReal.toReal_nonneg)

/-- **Pointwise supercritical $L^p((0, T); X)$ bound for $I_{0^+}^\gamma$**: for $0 < \gamma < 1$,
$p > 1 / \gamma$, $g \in L^p((0, T); X)$, and $t \in [0, T]$ with $q = p / (p - 1)$,
$\|(I_{0^+}^\gamma g)(t)\| \le \frac{t^{\gamma - 1/p}}{\Gamma(\gamma)
((\gamma - 1) q + 1)^{1/q}} \|g\|_{L^p(0, T)}$. -/
theorem norm_riemannLiouvilleIntegral_le_of_memLp
    {γ p T t : ℝ} {g : ℝ → X} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 / γ < p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) (ht : t ∈ Icc 0 T) :
    ‖riemannLiouvilleIntegral γ 0 g t‖ ≤
      (t ^ (γ - 1 / p) /
        (Real.Gamma γ * ((γ - 1) * (p / (p - 1)) + 1) ^ (1 / (p / (p - 1))))) *
        (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal := by
  have hp1 : 1 < p := (one_lt_one_div hγ0 hγ1).trans hp
  obtain ⟨hk, hkbd⟩ := rlTruncKernel_memLp_and_bound hγ0 hγ1 hp ht
  obtain ⟨-, hbd⟩ := norm_smul_integral_le_eLpNorm_mul hp1 rfl hk hg
  rw [riemannLiouvilleIntegral_eq_integral_rlTruncKernel ht]
  exact hbd.trans (mul_le_mul_of_nonneg_right hkbd ENNReal.toReal_nonneg)

/-- **Uniform $L^p((0, T); X) \to L^\infty([0, T]; X)$ operator bound for $I_{0^+}^\gamma$** in
the supercritical regime $0 < \gamma < 1$, $p > 1 / \gamma$, $T > 0$. -/
theorem exists_norm_riemannLiouvilleIntegral_le_of_memLp
    {γ p T : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 / γ < p) (hT : 0 < T) :
    ∃ C > 0, ∀ g : ℝ → X, MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T)) →
      ∀ t ∈ Icc 0 T,
        ‖riemannLiouvilleIntegral γ 0 g t‖ ≤
          C * (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal := by
  obtain ⟨_, _, _, _, hα, hθ⟩ := supercritical_exponents hγ0 hγ1 hp
  let q := p / (p - 1)
  let α := (γ - 1) * q + 1
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  refine ⟨T ^ (γ - 1 / p) / (Real.Gamma γ * α ^ (1 / q)),
    div_pos (Real.rpow_pos_of_pos hT _) (mul_pos hGγ (Real.rpow_pos_of_pos hα _)),
    fun g hg t ht ↦ ?_⟩
  refine (norm_riemannLiouvilleIntegral_le_of_memLp hγ0 hγ1 hp hg ht).trans ?_
  have hpow : t ^ (γ - 1 / p) ≤ T ^ (γ - 1 / p) := Real.rpow_le_rpow ht.1 ht.2 hθ.le
  gcongr

/-- **Supercritical continuity of $I_{0^+}^\gamma$ on $[0, T]$**: for $0 < \gamma < 1$,
$p > 1 / \gamma$, and $g \in L^p((0, T); X)$, the fractional integral $I_{0^+}^\gamma g$ vanishes
at $0$ and is continuous on $[0, T]$. -/
theorem continuousOn_riemannLiouvilleIntegral_of_inv_lt_memLp
    {γ p T : ℝ} {g : ℝ → X} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 1 / γ < p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))) :
    riemannLiouvilleIntegral γ 0 g 0 = 0 ∧
      ContinuousOn (riemannLiouvilleIntegral γ 0 g) (Icc 0 T) := by
  refine ⟨riemannLiouvilleIntegral_same γ 0 g, ?_⟩
  obtain ⟨_, _, _, _, _, hθ⟩ := supercritical_exponents hγ0 hγ1 hp
  let K : ℝ := (2 ^ (1 / (p / (p - 1))) /
    (Real.Gamma γ * ((γ - 1) * (p / (p - 1)) + 1) ^ (1 / (p / (p - 1))))) *
    (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal
  rw [Metric.continuousOn_iff]
  intro t₁ ht₁ ε hε
  have htend : Tendsto (fun d : ℝ ↦ K * |d| ^ (γ - 1 / p)) (𝓝 0) (𝓝 0) := by
    have h0 : ContinuousAt (fun d : ℝ ↦ |d| ^ (γ - 1 / p)) 0 :=
      continuous_abs.continuousAt.rpow_const (Or.inr hθ.le)
    have hz : K * |(0 : ℝ)| ^ (γ - 1 / p) = 0 := by
      rw [abs_zero, Real.zero_rpow hθ.ne', mul_zero]
    have h1 := h0.tendsto.const_mul K
    rwa [hz] at h1
  have hev := htend.eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ, hδ, fun t₂ ht₂ hdist ↦ ?_⟩
  have hbd := norm_riemannLiouvilleIntegral_sub_le_of_memLp hγ0 hγ1 hp hg ht₁ ht₂
  have hlt : K * |t₂ - t₁| ^ (γ - 1 / p) < ε := by
    have hm : t₂ - t₁ ∈ Metric.ball (0 : ℝ) δ := by
      simpa [Real.dist_eq] using hdist
    have hb : dist (K * |t₂ - t₁| ^ (γ - 1 / p)) 0 < ε := hδ_ball hm
    rw [Real.dist_eq, sub_zero] at hb
    exact (le_abs_self _).trans_lt hb
  rw [dist_eq_norm]
  have heqK : (2 ^ (1 / (p / (p - 1))) /
      (Real.Gamma γ * ((γ - 1) * (p / (p - 1)) + 1) ^ (1 / (p / (p - 1))))) *
      |t₂ - t₁| ^ (γ - 1 / p) *
      (eLpNorm g (ENNReal.ofReal p) (volume.restrict (Ioo 0 T))).toReal =
      K * |t₂ - t₁| ^ (γ - 1 / p) := by
    dsimp only [K]
    ring
  exact (hbd.trans_eq heqK).trans_lt hlt

end SupercriticalLp

/-! ### 4. Subcritical Sharpness Counterexample ($p < 1 / \gamma$) -/

section SubcriticalCounterexample

/-- **Subcritical unboundedness counterexample ($p < 1 / \gamma$)**: at $\gamma = 1 / 2$ and
$p = 3 / 2 < 2 = 1 / \gamma$, the power function $g(t) = t^{-3/5}$ belongs to $L^{3/2}(0, 1)$, yet
$\|I_{0^+}^{1/2} g\|$ is unbounded on $(0, 1)$. -/
theorem not_bddAbove_norm_riemannLiouvilleIntegral_subcritical :
    MemLp (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 5)) (ENNReal.ofReal (3 / 2))
      (volume.restrict (Ioo 0 1)) ∧
    ¬ BddAbove ((fun t ↦ ‖riemannLiouvilleIntegral (1 / 2) 0
      (fun τ : ℝ ↦ τ ^ (-(3 : ℝ) / 5)) t‖) '' Ioo 0 1) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (-(3 : ℝ) / 5)
  refine ⟨?_, ?_⟩
  · have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo 0 1)) :=
      (measurable_id.pow_const _).aestronglyMeasurable
    refine (integrable_norm_rpow_iff hmeas (by norm_num) ENNReal.ofReal_ne_top).mp ?_
    have hI : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(9 : ℝ) / 10)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(9 : ℝ) / 10)) (Ioo 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hI
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    simp only [g, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht.1 _), ← Real.rpow_mul ht.1.le]
    congr 1
    norm_num
  · rintro ⟨M, hM⟩
    let c : ℝ := Real.Gamma (2 / 5) / Real.Gamma (9 / 10)
    have hc : 0 < c := div_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))
    let B : ℝ := max 2 (|M| / c + 1)
    have hB2 : 2 ≤ B := le_max_left _ _
    have hBpos : 0 < B := by linarith
    let t₀ : ℝ := B ^ (-(10 : ℝ))
    have ht₀_mem : t₀ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨Real.rpow_pos_of_pos hBpos _, ?_⟩
      have h1 : B ^ (-(10 : ℝ)) < (1 : ℝ) ^ (-(10 : ℝ)) :=
        Real.rpow_lt_rpow_of_neg zero_lt_one (by linarith) (by norm_num)
      rwa [Real.one_rpow] at h1
    have hval : riemannLiouvilleIntegral (1 / 2) 0 g t₀ = c * B := by
      have heq : g = fun τ : ℝ ↦ (τ - 0) ^ (-(3 : ℝ) / 5) := by ext τ; simp [g]
      rw [heq, riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) ht₀_mem.1,
        show (-(3 : ℝ) / 5) + 1 = 2 / 5 by norm_num,
        show (1 : ℝ) / 2 + (-(3 : ℝ) / 5) + 1 = 9 / 10 by norm_num,
        show (1 : ℝ) / 2 + (-(3 : ℝ) / 5) = -(1 / 10) by norm_num, sub_zero]
      dsimp only [c, t₀]
      rw [← Real.rpow_mul hBpos.le, show (-(10 : ℝ)) * -(1 / 10) = 1 by norm_num, Real.rpow_one]
    have hle : ‖riemannLiouvilleIntegral (1 / 2) 0 g t₀‖ ≤ M :=
      hM ⟨t₀, ht₀_mem, rfl⟩
    rw [hval, Real.norm_of_nonneg (mul_nonneg hc.le hBpos.le)] at hle
    have hgt : M < c * B := by
      have hBM : |M| / c + 1 ≤ B := le_max_right _ _
      have h1 : |M| + c ≤ c * B := by
        have := mul_le_mul_of_nonneg_left hBM hc.le
        field_simp [hc.ne'] at this
        linarith
      linarith [le_abs_self M]
    exact hgt.not_ge hle

/-- **Subcritical discontinuity counterexample ($p < 1 / \gamma$)**: at $\gamma = 1 / 2$ and
$p = 3 / 2 < 1 / \gamma$, $g(t) = t^{-3/5} \in L^{3/2}(0, 1)$ fails to have a continuous
Riemann–Liouville half-integral on $[0, 1]$. -/
theorem not_continuousOn_riemannLiouvilleIntegral_subcritical :
    MemLp (fun t : ℝ ↦ t ^ (-(3 : ℝ) / 5)) (ENNReal.ofReal (3 / 2))
      (volume.restrict (Ioo 0 1)) ∧
    ¬ ContinuousOn (riemannLiouvilleIntegral (1 / 2) 0 (fun τ : ℝ ↦ τ ^ (-(3 : ℝ) / 5)))
      (Icc 0 1) := by
  obtain ⟨hmem, hnbdd⟩ := not_bddAbove_norm_riemannLiouvilleIntegral_subcritical
  refine ⟨hmem, fun hcont ↦ hnbdd ?_⟩
  exact (isCompact_Icc.bddAbove_image hcont.norm).mono (image_mono Ioo_subset_Icc_self)

end SubcriticalCounterexample

end MeasureTheory
