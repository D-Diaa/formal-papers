module

public import PaperLib.Probability.GaussianCorrelation.Anderson
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.Support

/-!
# Gaussian Log-Concavity and Its Equality Characterization

This module proves the Gaussian log-concavity (Brunn--Minkowski) inequality for the standard
Gaussian measure $\gamma_E$ on an arbitrary finite-dimensional real inner product space $E$ and
establishes its complete equality characterization for closed convex sets of positive measure.

Specifically, for any nonempty convex sets $K, L \subseteq E$ and any weight $t \in [0, 1]$,
$$
  \gamma_E(K)^{1 - t}\,\gamma_E(L)^t \le \gamma_E\bigl((1 - t) K + t L\bigr).
$$
When $t \in (0, 1)$ and $K, L \subseteq E$ are closed convex sets with $\gamma_E(K) > 0$ and
$\gamma_E(L) > 0$ (equivalently, nonempty interior), equality holds if and only if $K = L$.
More generally, for arbitrary convex sets of positive $\gamma_E$-measure, equality holds if and
only if $\overline{K} = \overline{L}$.

The equality proof proceeds by:
1. **One-dimensional Gaussian transport equality**: normalizing the marginals along the real line
   via their cumulative distribution functions yields a strictly increasing transport map $T$
   between the open convex supports $U_K, U_L \subseteq \mathbb{R}$. Applying the one-dimensional
   change-of-variables formula together with the strict quadratic log-concavity of the Gaussian
   density and weighted AM--GM forces $T(x) = x$ everywhere on $U_K$, hence $U_K = U_L$ and
   equality in the slice condition.
2. **Dimension induction on $\mathbb{R}^n$**: decomposing $\gamma_{m + 1}$ as the product of a
   one-dimensional standard Gaussian and $\gamma_m$, establishing concavity and continuity of the
   logarithms of the slice measures on the open projection, invoking the one-dimensional transport
   engine, and closing the induction on the open slices before recovering $K = L$ from
   $\overline{\mathrm{int}(K)} = K$.

## Main declarations

- `ProbabilityTheory.stdGaussian_real_pos_iff_interior_nonempty_of_convex`: a convex set has
  positive `stdGaussian E`-measure if and only if its interior is nonempty.
- `ProbabilityTheory.stdGaussian_convex_combo_rpow_le`: Gaussian log-concavity for nonempty
  convex sets in $E$.
- `ProbabilityTheory.gaussian_transport_eq_of_convex_combo_rpow_eq`: one-dimensional Gaussian
  transport equality theorem.
- `ProbabilityTheory.stdGaussian_convex_combo_rpow_eq_iff`: equality holds for closed convex sets
  of positive measure at $t \in (0, 1)$ if and only if $K = L$.
- `ProbabilityTheory.stdGaussian_convex_combo_rpow_closure_eq_iff`: general convex-set form
  characterizing equality by $\overline{K} = \overline{L}$.
- `ProbabilityTheory.stdGaussian_convex_combo_rpow_strict_witness` and
  `ProbabilityTheory.stdGaussian_convex_combo_rpow_eq_zero_witness`: non-vacuity and sharpness
  witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Pointwise Topology

namespace ProbabilityTheory

/-! ### Gaussian Log-Concavity for Convex Sets -/

section GaussianLogConcavity

private lemma stdGaussian_frontier_eq_zero_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex ℝ K) : stdGaussian E (frontier K) = 0 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm]
  exact withDensity_absolutelyContinuous _ _ (hK.addHaar_frontier volume)

private lemma stdGaussian_interior_eq_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex ℝ K) : stdGaussian E (interior K) = stdGaussian E K := by
  refine le_antisymm (measure_mono interior_subset) ?_
  have hsub : K ⊆ interior K ∪ frontier K := fun x hx ↦ by
    by_cases hxi : x ∈ interior K
    · exact Or.inl hxi
    · exact Or.inr ⟨subset_closure hx, hxi⟩
  calc
    stdGaussian E K ≤ stdGaussian E (interior K ∪ frontier K) := measure_mono hsub
    _ ≤ stdGaussian E (interior K) + stdGaussian E (frontier K) := measure_union_le _ _
    _ = stdGaussian E (interior K) := by rw [stdGaussian_frontier_eq_zero_of_convex hK, add_zero]

private lemma stdGaussian_closure_eq_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex ℝ K) : stdGaussian E (closure K) = stdGaussian E K := by
  refine le_antisymm ?_ (measure_mono subset_closure)
  have hsub : closure K ⊆ K ∪ frontier K := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr ⟨hx, fun hxi ↦ hxK (interior_subset hxi)⟩
  calc
    stdGaussian E (closure K) ≤ stdGaussian E (K ∪ frontier K) := measure_mono hsub
    _ ≤ stdGaussian E K + stdGaussian E (frontier K) := measure_union_le _ _
    _ = stdGaussian E K := by rw [stdGaussian_frontier_eq_zero_of_convex hK, add_zero]

private lemma stdGaussian_real_interior_eq_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex ℝ K) :
    (stdGaussian E).real (interior K) = (stdGaussian E).real K := by
  simp only [Measure.real, stdGaussian_interior_eq_of_convex hK]

private lemma stdGaussian_real_closure_eq_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex ℝ K) :
    (stdGaussian E).real (closure K) = (stdGaussian E).real K := by
  simp only [Measure.real, stdGaussian_closure_eq_of_convex hK]

/-- A convex set in a finite-dimensional real inner product space has positive standard Gaussian
measure if and only if its interior is nonempty. -/
theorem stdGaussian_real_pos_iff_interior_nonempty_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} (hK : Convex ℝ K) :
    0 < (stdGaussian E).real K ↔ (interior K).Nonempty := by
  rw [← stdGaussian_real_interior_eq_of_convex hK, Measure.real, ENNReal.toReal_pos_iff]
  constructor
  · rintro ⟨hpos, -⟩
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hpos
    exact lt_irrefl _ hpos
  · rintro ⟨x, hx⟩
    refine ⟨?_, measure_lt_top _ _⟩
    have hsupp := Measure.support_eq_forall_isOpen (μ := stdGaussian E)
    rw [TauCeti.Probability.support_stdGaussian E] at hsupp
    have hx_univ : x ∈ Set.univ := Set.mem_univ x
    rw [hsupp] at hx_univ
    exact hx_univ (interior K) hx isOpen_interior

private lemma smul_set_zero_eq_singleton {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : S.Nonempty) : (0 : ℝ) • S = {0} := by
  ext x
  simp only [Set.mem_smul_set, zero_smul, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun h ↦ by rcases hS with ⟨s, hs⟩; exact ⟨s, hs, h.symm⟩⟩

private lemma one_smul_add_zero_singleton {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (K : Set E) : (1 : ℝ) • K + ({0} : Set E) = K := by ext x; simp

private lemma zero_singleton_add_one_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : Set E) : ({0} : Set E) + (1 : ℝ) • L = L := by ext x; simp

/-- **Gaussian log-concavity (Brunn--Minkowski) inequality**: for any nonempty convex sets
`K, L` in a finite-dimensional real inner product space `E` and any weight `t ∈ [0, 1]`,
`(stdGaussian E).real K ^ (1 - t) * (stdGaussian E).real L ^ t ≤
  (stdGaussian E).real ((1 - t) • K + t • L)`. -/
theorem stdGaussian_convex_combo_rpow_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hL_conv : Convex ℝ L) (hL_ne : L.Nonempty)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (stdGaussian E).real K ^ (1 - t) * (stdGaussian E).real L ^ t ≤
      (stdGaussian E).real ((1 - t) • K + t • L) := by
  rcases ht0.eq_or_lt with rfl | ht0_lt
  · rw [sub_zero, Real.rpow_one, Real.rpow_zero, mul_one,
      smul_set_zero_eq_singleton hL_ne, one_smul_add_zero_singleton]
  rcases ht1.eq_or_lt with rfl | ht1_lt
  · rw [sub_self, Real.rpow_zero, Real.rpow_one, one_mul,
      smul_set_zero_eq_singleton hK_ne, zero_singleton_add_one_smul]
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1_lt
  let M : Set E := (1 - t) • interior K + t • interior L
  have hM_open : IsOpen M := (isOpen_interior.smul₀ h1t_pos.ne').add_right
  have hM_sub : M ⊆ (1 - t) • K + t • L :=
    Set.add_subset_add (Set.smul_set_mono interior_subset) (Set.smul_set_mono interior_subset)
  have hK_int_meas : MeasurableSet (interior K) := (isOpen_interior (s := K)).measurableSet
  have hL_int_meas : MeasurableSet (interior L) := (isOpen_interior (s := L)).measurableSet
  have hPL := (Measure.hasPrekopaLeindler_def (stdGaussian E) t).mp
    (hasPrekopaLeindler_stdGaussian E ht0 ht1)
    (measurable_one.indicator hK_int_meas) (measurable_one.indicator hL_int_meas)
    (measurable_one.indicator hM_open.measurableSet) fun x y ↦ ?_
  · simp only [lintegral_indicator_one hK_int_meas, lintegral_indicator_one hL_int_meas,
      lintegral_indicator_one hM_open.measurableSet, stdGaussian_interior_eq_of_convex hK_conv,
      stdGaussian_interior_eq_of_convex hL_conv] at hPL
    have hreal : (stdGaussian E).real K ^ (1 - t) * (stdGaussian E).real L ^ t ≤
        (stdGaussian E).real M := by
      rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]
      have hLHS : ENNReal.ofReal ((stdGaussian E).real K ^ (1 - t) * (stdGaussian E).real L ^ t) =
          (stdGaussian E K) ^ (1 - t) * (stdGaussian E L) ^ t := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
          ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg h1t_pos.le,
          ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg ht0,
          Measure.real, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hLHS, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact hPL
    exact hreal.trans (measureReal_mono hM_sub)
  · by_cases hx : x ∈ interior K
    · by_cases hy : y ∈ interior L
      · have hxy : (1 - t) • x + t • y ∈ M :=
          ⟨(1 - t) • x, Set.smul_mem_smul_set hx, t • y, Set.smul_mem_smul_set hy, rfl⟩
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
        simp
      · rw [Set.indicator_of_notMem hy]
        change (interior K).indicator 1 x ^ (1 - t) * (0 : ℝ≥0∞) ^ t ≤
          M.indicator 1 ((1 - t) • x + t • y)
        rw [ENNReal.zero_rpow_of_pos ht0_lt, mul_zero]
        exact bot_le
    · rw [Set.indicator_of_notMem hx]
      change (0 : ℝ≥0∞) ^ (1 - t) * (interior L).indicator 1 y ^ t ≤
        M.indicator 1 ((1 - t) • x + t • y)
      rw [ENNReal.zero_rpow_of_pos h1t_pos, zero_mul]
      exact bot_le

end GaussianLogConcavity

/-! ### One-Dimensional Gaussian Transport Equality -/

section TransportEquality

private lemma continuous_stdGaussianPDFReal : Continuous (gaussianPDFReal 0 1) := by
  have heq : gaussianPDFReal 0 1 =
      fun x ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
    funext TauCeti.Probability.gaussianPDFReal_zero_one
  rw [heq]
  fun_prop

private lemma indicator_measurable_of_continuousOn {U : Set ℝ} (hU_open : IsOpen U)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f U) : Measurable (U.indicator f) := by
  classical
  have hpiece : U.indicator f = U.piecewise f 0 := by
    ext x; by_cases hx : x ∈ U <;> simp [Set.piecewise, hx]
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise hf_cont continuous_zero.continuousOn
    hU_open.measurableSet

private lemma indicator_integrable_gaussian {U : Set ℝ} (hU_open : IsOpen U) {f₀ : ℝ → ℝ}
    {M : ℝ} (hf₀_pos : ∀ x ∈ U, 0 < f₀ x) (hf₀_le : ∀ x ∈ U, f₀ x ≤ M)
    (hf₀_cont : ContinuousOn f₀ U) :
    Integrable (U.indicator fun x ↦ gaussianPDFReal 0 1 x * f₀ x) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · simp
  have hM : 0 ≤ M := (hf₀_pos u hu).le.trans (hf₀_le u hu)
  have hmeas := indicator_measurable_of_continuousOn hU_open
    (continuous_stdGaussianPDFReal.continuousOn.mul hf₀_cont)
  refine ((integrable_gaussianPDFReal 0 1).const_mul M).mono' hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg
      (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (hf₀_pos x hx).le), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hf₀_le x hx) (gaussianPDFReal_nonneg 0 1 x)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact mul_nonneg hM (gaussianPDFReal_nonneg 0 1 x)

private lemma setIntegral_gaussian_pos {U : Set ℝ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {f₀ : ℝ → ℝ} {M : ℝ} (hf₀_pos : ∀ x ∈ U, 0 < f₀ x) (hf₀_le : ∀ x ∈ U, f₀ x ≤ M)
    (hf₀_cont : ContinuousOn f₀ U) :
    0 < ∫ x in U, gaussianPDFReal 0 1 x * f₀ x := by
  have hint : IntegrableOn (fun x ↦ gaussianPDFReal 0 1 x * f₀ x) U :=
    (integrable_indicator_iff hU_open.measurableSet).mp
      (indicator_integrable_gaussian hU_open hf₀_pos hf₀_le hf₀_cont)
  have hnonneg : 0 ≤ᵐ[volume.restrict U] fun x ↦ gaussianPDFReal 0 1 x * f₀ x := by
    rw [EventuallyLE, ae_restrict_iff' hU_open.measurableSet]
    exact ae_of_all _ fun x hx ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (hf₀_pos x hx).le
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint).mpr ?_
  have hsub : U ⊆ Function.support (fun x ↦ gaussianPDFReal 0 1 x * f₀ x) ∩ U := fun x hx ↦
    ⟨Function.mem_support.mpr (mul_pos (gaussianPDFReal_pos 0 1 x one_ne_zero)
      (hf₀_pos x hx)).ne', hx⟩
  exact (hU_open.measure_pos volume hU_ne).trans_le (measure_mono hsub)

private lemma cdf_sub_cdf_eq_intervalIntegral {F : ℝ → ℝ} (hF_int : Integrable F) (a b : ℝ) :
    (∫ u in Iic b, F u) - ∫ u in Iic a, F u = ∫ u in a..b, F u := by
  rcases le_total a b with hab | hba
  · rw [intervalIntegral.integral_of_le hab, ← Iic_union_Ioc_eq_Iic hab, setIntegral_union]
    · ring
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    · exact measurableSet_Ioc
    · exact hF_int.integrableOn
    · exact hF_int.integrableOn
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba,
      ← Iic_union_Ioc_eq_Iic hba, setIntegral_union]
    · ring
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
    · exact measurableSet_Ioc
    · exact hF_int.integrableOn
    · exact hF_int.integrableOn

private lemma cdf_strictMonoOn {U : Set ℝ} (hU_conv : Convex ℝ U) {F : ℝ → ℝ}
    (hF_int : Integrable F) (hF_pos : ∀ x ∈ U, 0 < F x) :
    StrictMonoOn (fun x ↦ ∫ u in Iic x, F u) U := by
  intro a ha b hb hab
  rw [← sub_pos, cdf_sub_cdf_eq_intervalIntegral hF_int]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on hF_int.intervalIntegrable ?_ hab
  exact fun x hx ↦ hF_pos x (hU_conv.ordConnected.out ha hb ⟨hx.1.le, hx.2.le⟩)

private lemma cdf_hasStrictDerivAt {U : Set ℝ} (hU_open : IsOpen U) {F : ℝ → ℝ}
    (hF_meas : Measurable F) (hF_int : Integrable F) (hF_cont : ContinuousOn F U)
    {x₀ : ℝ} (hx₀ : x₀ ∈ U) :
    HasStrictDerivAt (fun x ↦ ∫ u in Iic x, F u) (F x₀) x₀ := by
  have hcontAt : ContinuousAt F x₀ := hF_cont.continuousAt (hU_open.mem_nhds hx₀)
  have hderiv := intervalIntegral.integral_hasStrictDerivAt_right
    (hF_int.intervalIntegrable (a := x₀) (b := x₀))
    hF_meas.stronglyMeasurable.stronglyMeasurableAtFilter hcontAt
  refine (hderiv.const_add (∫ u in Iic x₀, F u)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← cdf_sub_cdf_eq_intervalIntegral hF_int x₀ x]
  ring

private lemma cdf_continuous {F : ℝ → ℝ} (hF_int : Integrable F) :
    Continuous (fun x ↦ ∫ u in Iic x, F u) := by
  have heq : (fun x ↦ ∫ u in Iic x, F u) = fun x ↦ (∫ u in Iic 0, F u) + ∫ u in 0..x, F u := by
    ext x; rw [← cdf_sub_cdf_eq_intervalIntegral hF_int 0 x]; ring
  rw [heq]
  exact continuous_const.add (hF_int.continuous_primitive 0)

private lemma cdf_tendsto_atBot {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_int : Integrable F) :
    Tendsto (fun n : ℕ ↦ ∫ u in Iic (-(n : ℝ)), F u) atTop (𝓝 0) := by
  have h_eq : (fun n : ℕ ↦ ∫ u in Iic (-(n : ℝ)), F u) =
      fun n : ℕ ↦ ∫ u, (Iic (-(n : ℝ))).indicator F u := funext fun n ↦
    (integral_indicator measurableSet_Iic).symm
  rw [h_eq, ← integral_zero ℝ ℝ]
  refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖F u‖)
    (fun n ↦ (hF_meas.indicator measurableSet_Iic).aestronglyMeasurable) hF_int.norm
    (fun _ ↦ ae_of_all _ fun u ↦ by
      rw [norm_indicator_eq_indicator_norm]
      exact Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) u) ?_
  refine ae_of_all _ fun u ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (-u)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  dsimp only
  have hnot : u ∉ Iic (-(n : ℝ)) := by
    simp only [Set.mem_Iic, not_le]; have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  simp [hnot]

private lemma cdf_tendsto_atTop {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_int : Integrable F) :
    Tendsto (fun n : ℕ ↦ ∫ u in Iic (n : ℝ), F u) atTop (𝓝 (∫ u, F u)) := by
  have h_eq : (fun n : ℕ ↦ ∫ u in Iic (n : ℝ), F u) =
      fun n : ℕ ↦ ∫ u, (Iic (n : ℝ)).indicator F u := funext fun n ↦
    (integral_indicator measurableSet_Iic).symm
  rw [h_eq]
  refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖F u‖)
    (fun n ↦ (hF_meas.indicator measurableSet_Iic).aestronglyMeasurable) hF_int.norm
    (fun _ ↦ ae_of_all _ fun u ↦ by
      rw [norm_indicator_eq_indicator_norm]
      exact Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) u) ?_
  refine ae_of_all _ fun u ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_ge u
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  dsimp only
  have hmem : u ∈ Iic (n : ℝ) := by simp only [Set.mem_Iic]; exact hN.trans (Nat.cast_le.mpr hn)
  simp [hmem]

private lemma cdf_image_eq_Ioo {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hU_ne : U.Nonempty) {F : ℝ → ℝ} (hF_meas : Measurable F) (hF_int : Integrable F)
    (hF_nonneg : ∀ x, 0 ≤ F x) (hF_pos : ∀ x ∈ U, 0 < F x)
    (hF_zero : ∀ x ∉ U, F x = 0) (hF_one : ∫ u, F u = 1) :
    (fun x ↦ ∫ u in Iic x, F u) '' U = Set.Ioo 0 1 := by
  let Φ : ℝ → ℝ := fun x ↦ ∫ u in Iic x, F u
  have hΦ_mono : StrictMonoOn Φ U := cdf_strictMonoOn hU_conv hF_int hF_pos
  have hΦ_cont : Continuous Φ := cdf_continuous hF_int
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
    have hxm : x - δ / 2 ∈ U := hball
      (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hxp : x + δ / 2 ∈ U := hball
      (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h0 : 0 ≤ Φ (x - δ / 2) := setIntegral_nonneg measurableSet_Iic fun u _ ↦ hF_nonneg u
    have h1 : Φ (x + δ / 2) ≤ 1 := by
      rw [← hF_one]; exact setIntegral_le_integral hF_int (ae_of_all _ hF_nonneg)
    exact ⟨h0.trans_lt (hΦ_mono hxm hx (by linarith)),
      (hΦ_mono hx hxp (by linarith)).trans_le h1⟩
  · intro v ⟨hv0, hv1⟩
    obtain ⟨x₀, hx₀⟩ := hU_ne
    have ha_exists : ∃ a ∈ U, Φ a < v := by
      by_cases hbdd : BddBelow U
      · set c := sInf U
        have hc_le : ∀ x ∈ U, c < x := fun x hx ↦ by
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
          have hxm : x - δ / 2 ∈ U := hball
            (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          exact (csInf_le hbdd hxm).trans_lt (by linarith)
        have hΦc : Φ c = 0 := setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
          hF_zero u (fun huU ↦ not_lt_of_ge hu (hc_le u huU))
        have hc_lt : c < x₀ := hc_le x₀ hx₀
        have htend : Tendsto Φ (𝓝 c) (𝓝 0) := hΦc ▸ hΦ_cont.continuousAt
        obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp htend v hv0)
        set a' := min (c + η / 2) ((c + x₀) / 2)
        have hca' : c < a' := lt_min (by linarith) (by linarith)
        have ha'x₀ : a' < x₀ := (min_le_right _ _).trans_lt (by linarith)
        have ha'_dist : a' ∈ Metric.ball c η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hca')]
          have : a' ≤ c + η / 2 := min_le_left _ _
          linarith
        have hΦa' : Φ a' < v := by
          have := hball ha'_dist
          rw [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg
            (setIntegral_nonneg measurableSet_Iic fun u _ ↦ hF_nonneg u)] at this
          exact this
        obtain ⟨z, hzU, hza'⟩ := (csInf_lt_iff hbdd ⟨x₀, hx₀⟩).mp hca'
        exact ⟨a', hU_conv.ordConnected.out hzU hx₀ ⟨hza'.le, ha'x₀.le⟩, hΦa'⟩
      · obtain ⟨n, hn⟩ := ((tendsto_order.mp (cdf_tendsto_atBot hF_meas hF_int)).2 v hv0).exists
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨a, haU, ha_le⟩ := hbdd (-(n : ℝ))
        have hΦ_le : Φ a ≤ Φ (-(n : ℝ)) :=
          setIntegral_mono_set hF_int.integrableOn (ae_of_all _ hF_nonneg)
            (Eventually.of_forall (Set.Iic_subset_Iic.mpr ha_le.le))
        exact ⟨a, haU, hΦ_le.trans_lt hn⟩
    have hb_exists : ∃ b ∈ U, v < Φ b := by
      by_cases hbdd : BddAbove U
      · set d := sSup U
        have h_lt_d : ∀ x ∈ U, x < d := fun x hx ↦ by
          obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x hx
          have hxp : x + δ / 2 ∈ U := hball
            (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          exact (by linarith : x < x + δ / 2).trans_le (le_csSup hbdd hxp)
        have hΦd : Φ d = 1 := by
          rw [← hF_one]
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
            hF_zero u (fun huU ↦ hu (h_lt_d u huU).le)
        have hx₀_lt : x₀ < d := h_lt_d x₀ hx₀
        have htend : Tendsto Φ (𝓝 d) (𝓝 1) := hΦd ▸ hΦ_cont.continuousAt
        obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp
          (Metric.tendsto_nhds.mp htend (1 - v) (sub_pos.mpr hv1))
        set b := max (d - η / 2) ((x₀ + d) / 2)
        have hbd : b < d := max_lt (by linarith) (by linarith)
        have hx₀b : x₀ < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hb_dist : b ∈ Metric.ball d η := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hbd)]
          have : d - η / 2 ≤ b := le_max_left _ _
          linarith
        have hΦb : v < Φ b := by
          have := hball hb_dist
          rw [Set.mem_ofPred_eq, Real.dist_eq] at this
          linarith [abs_lt.mp this]
        obtain ⟨z, hzU, hbz⟩ := (lt_csSup_iff hbdd ⟨x₀, hx₀⟩).mp hbd
        exact ⟨b, hU_conv.ordConnected.out hx₀ hzU ⟨hx₀b.le, hbz.le⟩, hΦb⟩
      · have htend := cdf_tendsto_atTop hF_meas hF_int
        rw [hF_one] at htend
        obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).1 v hv1).exists
        rw [not_bddAbove_iff] at hbdd
        obtain ⟨b, hbU, hb_ge⟩ := hbdd (n : ℝ)
        have hΦ_ge : Φ (n : ℝ) ≤ Φ b :=
          setIntegral_mono_set hF_int.integrableOn (ae_of_all _ hF_nonneg)
            (Eventually.of_forall (Set.Iic_subset_Iic.mpr hb_ge.le))
        exact ⟨b, hbU, hn.trans_le hΦ_ge⟩
    obtain ⟨a, haU, hΦa⟩ := ha_exists
    obtain ⟨b, hbU, hΦb⟩ := hb_exists
    exact hU_conv.isPreconnected.intermediate_value haU hbU hΦ_cont.continuousOn ⟨hΦa.le, hΦb.le⟩

private lemma gaussianPDFReal_convex_combo_eq (x y t : ℝ) :
    gaussianPDFReal 0 1 ((1 - t) * x + t * y) =
      gaussianPDFReal 0 1 x ^ (1 - t) * gaussianPDFReal 0 1 y ^ t *
        Real.exp (t * (1 - t) * (x - y) ^ 2 / 2) := by
  have hpi : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpi_inv : (0 : ℝ) < (√(2 * Real.pi))⁻¹ := inv_pos.mpr hpi
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one,
    Real.mul_rpow hpi_inv.le (Real.exp_pos _).le,
    Real.mul_rpow hpi_inv.le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
  have hpow : ((√(2 * Real.pi))⁻¹) ^ (1 - t) * ((√(2 * Real.pi))⁻¹) ^ t =
      (√(2 * Real.pi))⁻¹ := by rw [← Real.rpow_add hpi_inv]; simp
  have hexp : -(((1 - t) * x + t * y) ^ 2 / 2) =
      -(x ^ 2 / 2) * (1 - t) + -(y ^ 2 / 2) * t + t * (1 - t) * (x - y) ^ 2 / 2 := by ring
  rw [hexp, Real.exp_add, Real.exp_add]
  nth_rw 1 [← hpow]
  ring

/-- **One-dimensional Gaussian transport equality**: let `U_K, U_L ⊆ ℝ` be nonempty open convex
sets, `0 < t < 1`, and `U_H = (1 - t) • U_K + t • U_L`. Let `f₀, g₀, h₀ : ℝ → ℝ` be bounded
above on `U_K, U_L, U_H`, positive on `U_K, U_L`, continuous on `U_K, U_L, U_H`, and satisfy
`f₀ x ^ (1 - t) * g₀ y ^ t ≤ h₀ ((1 - t) * x + t * y)` for all `x ∈ U_K` and `y ∈ U_L`. If the
standard Gaussian weighted integrals satisfy
`∫ z in U_H, gaussianPDFReal 0 1 z * h₀ z =
  (∫ x in U_K, gaussianPDFReal 0 1 x * f₀ x) ^ (1 - t) *
    (∫ y in U_L, gaussianPDFReal 0 1 y * g₀ y) ^ t`,
then `U_K = U_L` and `f₀ x ^ (1 - t) * g₀ x ^ t = h₀ x` for all `x ∈ U_K`. -/
theorem gaussian_transport_eq_of_convex_combo_rpow_eq
    {U_K U_L : Set ℝ} (hUK_open : IsOpen U_K) (hUK_conv : Convex ℝ U_K) (hUK_ne : U_K.Nonempty)
    (hUL_open : IsOpen U_L) (hUL_conv : Convex ℝ U_L) (hUL_ne : U_L.Nonempty)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {M : ℝ}
    {f₀ g₀ h₀ : ℝ → ℝ}
    (hf₀_pos : ∀ x ∈ U_K, 0 < f₀ x) (hf₀_le : ∀ x ∈ U_K, f₀ x ≤ M)
    (hf₀_cont : ContinuousOn f₀ U_K)
    (hg₀_pos : ∀ y ∈ U_L, 0 < g₀ y) (hg₀_le : ∀ y ∈ U_L, g₀ y ≤ M)
    (hg₀_cont : ContinuousOn g₀ U_L)
    (hh₀_le : ∀ z ∈ (1 - t) • U_K + t • U_L, h₀ z ≤ M)
    (hh₀_cont : ContinuousOn h₀ ((1 - t) • U_K + t • U_L))
    (h_cond : ∀ x ∈ U_K, ∀ y ∈ U_L, f₀ x ^ (1 - t) * g₀ y ^ t ≤ h₀ ((1 - t) * x + t * y))
    (h_eq : ∫ z in (1 - t) • U_K + t • U_L, gaussianPDFReal 0 1 z * h₀ z =
      (∫ x in U_K, gaussianPDFReal 0 1 x * f₀ x) ^ (1 - t) *
        (∫ y in U_L, gaussianPDFReal 0 1 y * g₀ y) ^ t) :
    U_K = U_L ∧ ∀ x ∈ U_K, f₀ x ^ (1 - t) * g₀ x ^ t = h₀ x := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  set U_H : Set ℝ := (1 - t) • U_K + t • U_L
  have hUH_open : IsOpen U_H := (hUK_open.smul₀ h1t_pos.ne').add_right
  have hh₀_pos : ∀ z ∈ U_H, 0 < h₀ z := by
    rintro z ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    simp only [smul_eq_mul]
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos (hf₀_pos x hx) _)
      (Real.rpow_pos_of_pos (hg₀_pos y hy) _)) (h_cond x hx y hy)
  set A : ℝ := ∫ x in U_K, gaussianPDFReal 0 1 x * f₀ x
  set B : ℝ := ∫ y in U_L, gaussianPDFReal 0 1 y * g₀ y
  have hA_pos : 0 < A := setIntegral_gaussian_pos hUK_open hUK_ne hf₀_pos hf₀_le hf₀_cont
  have hB_pos : 0 < B := setIntegral_gaussian_pos hUL_open hUL_ne hg₀_pos hg₀_le hg₀_cont
  have hAB_pos : 0 < A ^ (1 - t) * B ^ t :=
    mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
  let F : ℝ → ℝ := U_K.indicator fun x ↦ gaussianPDFReal 0 1 x * f₀ x / A
  let G : ℝ → ℝ := U_L.indicator fun y ↦ gaussianPDFReal 0 1 y * g₀ y / B
  let H : ℝ → ℝ := U_H.indicator fun z ↦ gaussianPDFReal 0 1 z * h₀ z / (A ^ (1 - t) * B ^ t)
  have hF_eq_div : F = fun x ↦ (U_K.indicator (fun u ↦ gaussianPDFReal 0 1 u * f₀ u) x) / A := by
    ext x; by_cases hx : x ∈ U_K <;> simp [F, hx]
  have hG_eq_div : G = fun y ↦ (U_L.indicator (fun v ↦ gaussianPDFReal 0 1 v * g₀ v) y) / B := by
    ext y; by_cases hy : y ∈ U_L <;> simp [G, hy]
  have hH_eq_div : H = fun z ↦
      (U_H.indicator (fun w ↦ gaussianPDFReal 0 1 w * h₀ w) z) / (A ^ (1 - t) * B ^ t) := by
    ext z; by_cases hz : z ∈ U_H <;> simp [H, hz]
  have hF_int : Integrable F := by
    rw [hF_eq_div]
    exact (indicator_integrable_gaussian hUK_open hf₀_pos hf₀_le hf₀_cont).div_const A
  have hG_int : Integrable G := by
    rw [hG_eq_div]
    exact (indicator_integrable_gaussian hUL_open hg₀_pos hg₀_le hg₀_cont).div_const B
  have hH_int : Integrable H := by
    rw [hH_eq_div]
    exact (indicator_integrable_gaussian hUH_open hh₀_pos hh₀_le hh₀_cont).div_const _
  have hF_meas : Measurable F := indicator_measurable_of_continuousOn hUK_open
    ((continuous_stdGaussianPDFReal.continuousOn.mul hf₀_cont).div_const A)
  have hG_meas : Measurable G := indicator_measurable_of_continuousOn hUL_open
    ((continuous_stdGaussianPDFReal.continuousOn.mul hg₀_cont).div_const B)
  have hF_pos : ∀ x ∈ U_K, 0 < F x := fun x hx ↦ by
    rw [show F x = gaussianPDFReal 0 1 x * f₀ x / A from Set.indicator_of_mem hx _]
    exact div_pos (mul_pos (gaussianPDFReal_pos 0 1 x one_ne_zero) (hf₀_pos x hx)) hA_pos
  have hG_pos : ∀ y ∈ U_L, 0 < G y := fun y hy ↦ by
    rw [show G y = gaussianPDFReal 0 1 y * g₀ y / B from Set.indicator_of_mem hy _]
    exact div_pos (mul_pos (gaussianPDFReal_pos 0 1 y one_ne_zero) (hg₀_pos y hy)) hB_pos
  have hF_nonneg : ∀ x, 0 ≤ F x := fun x ↦ by
    by_cases hx : x ∈ U_K
    · exact (hF_pos x hx).le
    · simp [F, hx]
  have hG_nonneg : ∀ y, 0 ≤ G y := fun y ↦ by
    by_cases hy : y ∈ U_L
    · exact (hG_pos y hy).le
    · simp [G, hy]
  have hH_nonneg : ∀ z, 0 ≤ H z := fun z ↦ by
    by_cases hz : z ∈ U_H
    · rw [show H z = gaussianPDFReal 0 1 z * h₀ z / (A ^ (1 - t) * B ^ t)
        from Set.indicator_of_mem hz _]
      exact div_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 z) (hh₀_pos z hz).le) hAB_pos.le
    · simp [H, hz]
  have hF_cont : ContinuousOn F U_K :=
    ((continuous_stdGaussianPDFReal.continuousOn.mul hf₀_cont).div_const A).congr
      fun x hx ↦ Set.indicator_of_mem hx _
  have hG_cont : ContinuousOn G U_L :=
    ((continuous_stdGaussianPDFReal.continuousOn.mul hg₀_cont).div_const B).congr
      fun y hy ↦ Set.indicator_of_mem hy _
  have hH_cont : ContinuousOn H U_H :=
    ((continuous_stdGaussianPDFReal.continuousOn.mul hh₀_cont).div_const
      (A ^ (1 - t) * B ^ t)).congr fun z hz ↦ Set.indicator_of_mem hz _
  have hF_one : ∫ x, F x = 1 := by
    rw [hF_eq_div, integral_div, integral_indicator hUK_open.measurableSet]
    exact div_self hA_pos.ne'
  have hG_one : ∫ y, G y = 1 := by
    rw [hG_eq_div, integral_div, integral_indicator hUL_open.measurableSet]
    exact div_self hB_pos.ne'
  have hH_one : ∫ z, H z = 1 := by
    rw [hH_eq_div, integral_div, integral_indicator hUH_open.measurableSet]
    change (∫ z in U_H, gaussianPDFReal 0 1 z * h₀ z) / (A ^ (1 - t) * B ^ t) = 1
    rw [h_eq]; exact div_self hAB_pos.ne'
  let Φ_F : ℝ → ℝ := fun x ↦ ∫ u in Iic x, F u
  let Φ_G : ℝ → ℝ := fun y ↦ ∫ v in Iic y, G v
  have hΦ_F_img : Φ_F '' U_K = Set.Ioo 0 1 :=
    cdf_image_eq_Ioo hUK_open hUK_conv hUK_ne hF_meas hF_int hF_nonneg hF_pos
      (fun x hx ↦ Set.indicator_of_notMem hx _) hF_one
  have hΦ_G_img : Φ_G '' U_L = Set.Ioo 0 1 :=
    cdf_image_eq_Ioo hUL_open hUL_conv hUL_ne hG_meas hG_int hG_nonneg hG_pos
      (fun y hy ↦ Set.indicator_of_notMem hy _) hG_one
  have hΦ_G_mono : StrictMonoOn Φ_G U_L := cdf_strictMonoOn hUL_conv hG_int hG_pos
  have hT_ex : ∀ x ∈ U_K, ∃ y ∈ U_L, Φ_G y = Φ_F x := fun x hx ↦ by
    have hmem : Φ_F x ∈ Set.Ioo 0 1 := hΦ_F_img ▸ ⟨x, hx, rfl⟩
    rw [← hΦ_G_img] at hmem; exact hmem
  classical
  let T : ℝ → ℝ := fun x ↦ if hx : x ∈ U_K then (hT_ex x hx).choose else 0
  have hT_mem : ∀ x ∈ U_K, T x ∈ U_L := fun x hx ↦ by
    dsimp only [T]; split_ifs; exact (hT_ex x hx).choose_spec.1
  have hT_eq : ∀ x ∈ U_K, Φ_G (T x) = Φ_F x := fun x hx ↦ by
    dsimp only [T]; split_ifs; exact (hT_ex x hx).choose_spec.2
  have hT_img : T '' U_K = U_L := by
    refine Set.Subset.antisymm (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hT_mem x hx) fun y hy ↦ ?_
    have hmem : Φ_G y ∈ Set.Ioo 0 1 := hΦ_G_img ▸ ⟨y, hy, rfl⟩
    rw [← hΦ_F_img] at hmem
    obtain ⟨x, hx, hx_eq⟩ := hmem
    exact ⟨x, hx, hΦ_G_mono.injOn (hT_mem x hx) hy ((hT_eq x hx).trans hx_eq)⟩
  have hT_mono : StrictMonoOn T U_K := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hΦ_lt : Φ_F x₁ < Φ_F x₂ := cdf_strictMonoOn hUK_conv hF_int hF_pos hx₁ hx₂ hlt
    rw [← hT_eq x₁ hx₁, ← hT_eq x₂ hx₂] at hΦ_lt
    by_contra hnot; rw [not_lt] at hnot
    exact not_lt_of_ge (hΦ_G_mono.monotoneOn (hT_mem x₂ hx₂) (hT_mem x₁ hx₁) hnot) hΦ_lt
  have hT_deriv : ∀ x ∈ U_K, HasDerivAt T (F x / G (T x)) x := by
    intro x₀ hx₀
    have hΦF_deriv : HasStrictDerivAt Φ_F (F x₀) x₀ :=
      cdf_hasStrictDerivAt hUK_open hF_meas hF_int hF_cont hx₀
    have hΦG_deriv : HasStrictDerivAt Φ_G (G (T x₀)) (T x₀) :=
      cdf_hasStrictDerivAt hUL_open hG_meas hG_int hG_cont (hT_mem x₀ hx₀)
    have hGy₀_ne : G (T x₀) ≠ 0 := (hG_pos (T x₀) (hT_mem x₀ hx₀)).ne'
    let ψ := hΦG_deriv.localInverse Φ_G (G (T x₀)) (T x₀) hGy₀_ne
    have hψ_deriv : HasStrictDerivAt ψ (G (T x₀))⁻¹ (Φ_G (T x₀)) :=
      hΦG_deriv.to_localInverse hGy₀_ne
    have hψ_apply : ψ (Φ_G (T x₀)) = T x₀ :=
      (hΦG_deriv.hasStrictFDerivAt_equiv hGy₀_ne).localInverse_apply_image
    have hψ_mem : ∀ᶠ u in 𝓝 (Φ_G (T x₀)), ψ u ∈ U_L :=
      hψ_deriv.hasDerivAt.continuousAt
        (by rw [hψ_apply]; exact hUL_open.mem_nhds (hT_mem x₀ hx₀))
    have hΦF_nhds : Tendsto Φ_F (𝓝 x₀) (𝓝 (Φ_G (T x₀))) := by
      rw [hT_eq x₀ hx₀]; exact hΦF_deriv.hasDerivAt.continuousAt
    have hT_ev : T =ᶠ[𝓝 x₀] ψ ∘ Φ_F := by
      filter_upwards [hUK_open.mem_nhds hx₀, hΦF_nhds hψ_mem,
        hΦF_nhds (hΦG_deriv.eventually_right_inverse hGy₀_ne)] with x hxK hψL hinv
      exact hΦ_G_mono.injOn (hT_mem x hxK) hψL ((hT_eq x hxK).trans hinv.symm)
    have hcomp : HasStrictDerivAt (ψ ∘ Φ_F) ((G (T x₀))⁻¹ * F x₀) x₀ :=
      (hT_eq x₀ hx₀ ▸ hψ_deriv).comp x₀ hΦF_deriv
    rw [mul_comm, ← div_eq_mul_inv] at hcomp
    exact (hcomp.congr_of_eventuallyEq hT_ev.symm).hasDerivAt
  let z : ℝ → ℝ := fun x ↦ (1 - t) * x + t * T x
  let z' : ℝ → ℝ := fun x ↦ (1 - t) + t * (F x / G (T x))
  have hz_mem : ∀ x ∈ U_K, z x ∈ U_H := fun x hx ↦
    ⟨(1 - t) * x, Set.smul_mem_smul_set hx, t * T x, Set.smul_mem_smul_set (hT_mem x hx), rfl⟩
  have hz_mono : StrictMonoOn z U_K := fun x₁ hx₁ x₂ hx₂ hlt ↦ by
    have hTlt := hT_mono hx₁ hx₂ hlt; dsimp only [z]; nlinarith
  have hz_deriv : ∀ x ∈ U_K, HasDerivAt z (z' x) x := fun x hx ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 - t) * y) (1 - t) x := by
      simpa using (hasDerivAt_id x).const_mul (1 - t)
    exact h1.add ((hT_deriv x hx).const_mul t)
  have hz_int_eq : ∫ w in z '' U_K, H w = ∫ x in U_K, z' x * H (z x) := by
    simpa [smul_eq_mul] using integral_image_eq_integral_deriv_smul_of_monotoneOn
      hUK_open.measurableSet (fun x hx ↦ (hz_deriv x hx).hasDerivWithinAt) hz_mono.monotoneOn H
  have hz_int_le : ∫ x in U_K, z' x * H (z x) ≤ 1 := by
    rw [← hz_int_eq, ← hH_one]
    exact setIntegral_le_integral hH_int (ae_of_all _ hH_nonneg)
  have hpointwise : ∀ x ∈ U_K,
      F x ≤ F x * Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2) ∧
        F x * Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2) ≤ z' x * H (z x) := by
    intro x hx
    have hy : T x ∈ U_L := hT_mem x hx
    have hz_in : z x ∈ U_H := hz_mem x hx
    have hFx_pos : 0 < F x := hF_pos x hx
    have hGy_pos : 0 < G (T x) := hG_pos (T x) hy
    refine ⟨le_mul_of_one_le_right hFx_pos.le (Real.one_le_exp (by positivity)), ?_⟩
    have hamgm : (F x / G (T x)) ^ t ≤ z' x := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted h1t_pos.le ht0.le zero_le_one
        (div_pos hFx_pos hGy_pos).le (by ring : (1 - t) + t = 1)
      simpa [Real.one_rpow, z'] using hgm
    have hH_ge : (F x ^ (1 - t) * G (T x) ^ t) *
        Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2) ≤ H (z x) := by
      rw [show H (z x) = gaussianPDFReal 0 1 (z x) * h₀ (z x) / (A ^ (1 - t) * B ^ t)
        from Set.indicator_of_mem hz_in _,
        show F x = gaussianPDFReal 0 1 x * f₀ x / A from Set.indicator_of_mem hx _,
        show G (T x) = gaussianPDFReal 0 1 (T x) * g₀ (T x) / B from Set.indicator_of_mem hy _,
        Real.div_rpow (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (hf₀_pos x hx).le) hA_pos.le,
        Real.div_rpow (mul_nonneg (gaussianPDFReal_nonneg 0 1 (T x)) (hg₀_pos _ hy).le) hB_pos.le,
        Real.mul_rpow (gaussianPDFReal_nonneg 0 1 x) (hf₀_pos x hx).le,
        Real.mul_rpow (gaussianPDFReal_nonneg 0 1 (T x)) (hg₀_pos _ hy).le]
      have hdiv_eq :
          (gaussianPDFReal 0 1 x ^ (1 - t) * f₀ x ^ (1 - t)) / A ^ (1 - t) *
            ((gaussianPDFReal 0 1 (T x) ^ t * g₀ (T x) ^ t) / B ^ t) *
            Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2) =
          (gaussianPDFReal 0 1 x ^ (1 - t) * gaussianPDFReal 0 1 (T x) ^ t *
            Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2)) *
            (f₀ x ^ (1 - t) * g₀ (T x) ^ t) / (A ^ (1 - t) * B ^ t) := by ring
      rw [hdiv_eq, ← gaussianPDFReal_convex_combo_eq x (T x) t]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h_cond x hx (T x) hy) (gaussianPDFReal_nonneg 0 1 _))
        hAB_pos.le
    have hprod_eq : (F x / G (T x)) ^ t * (F x ^ (1 - t) * G (T x) ^ t) = F x := by
      rw [Real.div_rpow hFx_pos.le hGy_pos.le]
      have h1 : F x ^ t * F x ^ (1 - t) = F x := by rw [← Real.rpow_add hFx_pos]; simp
      have h2 : G (T x) ^ t / G (T x) ^ t = 1 :=
        div_self (Real.rpow_pos_of_pos hGy_pos t).ne'
      calc
        F x ^ t / G (T x) ^ t * (F x ^ (1 - t) * G (T x) ^ t)
            = (F x ^ t * F x ^ (1 - t)) * (G (T x) ^ t / G (T x) ^ t) := by ring
        _ = F x * 1 := by rw [h1, h2]
        _ = F x := mul_one _
    calc
      F x * Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2)
          = (F x / G (T x)) ^ t * (F x ^ (1 - t) * G (T x) ^ t) *
              Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2) := by rw [hprod_eq]
      _ = (F x / G (T x)) ^ t *
            ((F x ^ (1 - t) * G (T x) ^ t) * Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2)) := by
          ring
      _ ≤ z' x * H (z x) := mul_le_mul hamgm hH_ge (by positivity) (by positivity)
  let D : ℝ → ℝ := fun x ↦ z' x * H (z x) - F x
  have hD_nonneg : ∀ x ∈ U_K, 0 ≤ D x := fun x hx ↦
    sub_nonneg.mpr ((hpointwise x hx).1.trans (hpointwise x hx).2)
  have hzH_int : IntegrableOn (fun x ↦ z' x * H (z x)) U_K :=
    (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
      hUK_open.measurableSet (fun x hx ↦ (hz_deriv x hx).hasDerivWithinAt)
      hz_mono.monotoneOn H).mp hH_int.integrableOn
  have hF_int_UK : IntegrableOn F U_K := hF_int.integrableOn
  have hF_int_UK_eq : ∫ x in U_K, F x = 1 := by
    have hF_ind : U_K.indicator F = F := by
      ext x; by_cases hx : x ∈ U_K <;> simp [F, hx]
    calc
      ∫ x in U_K, F x = ∫ x, U_K.indicator F x := (integral_indicator hUK_open.measurableSet).symm
      _ = ∫ x, F x := by rw [hF_ind]
      _ = 1 := hF_one
  have hD_int_eq_zero : ∫ x in U_K, D x = 0 := by
    have hD_le : ∫ x in U_K, D x ≤ 0 := by
      rw [integral_sub hzH_int hF_int_UK, hF_int_UK_eq]; linarith
    exact le_antisymm hD_le (setIntegral_nonneg hUK_open.measurableSet hD_nonneg)
  have hD_ae : D =ᵐ[volume.restrict U_K] 0 := by
    refine (setIntegral_eq_zero_iff_of_nonneg_ae ?_ (hzH_int.sub hF_int_UK)).mp hD_int_eq_zero
    rw [EventuallyLE, ae_restrict_iff' hUK_open.measurableSet]
    exact ae_of_all _ hD_nonneg
  have hT_cont : ContinuousOn T U_K := fun x hx ↦ (hT_deriv x hx).continuousAt.continuousWithinAt
  have hz_cont : ContinuousOn z U_K :=
    (continuous_const.mul continuous_id).continuousOn.add (continuousOn_const.mul hT_cont)
  have hz'_cont : ContinuousOn z' U_K :=
    continuousOn_const.add (continuousOn_const.mul
      (hF_cont.div (hG_cont.comp hT_cont hT_mem) fun x hx ↦ (hG_pos (T x) (hT_mem x hx)).ne'))
  have hD_cont : ContinuousOn D U_K := (hz'_cont.mul (hH_cont.comp hz_cont hz_mem)).sub hF_cont
  have hD_zero : ∀ x ∈ U_K, D x = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < D x := lt_of_le_of_ne (hD_nonneg x hx) (Ne.symm hne)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hUK_open x hx
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp
      (hD_cont.continuousAt (hUK_open.mem_nhds hx)) (D x / 2) (half_pos hpos)
    set δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hball_UK : Metric.ball x δ ⊆ U_K :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
    have hball_D : Metric.ball x δ ⊆ {u | D u ≠ 0} := fun u hu h0 ↦ by
      have hDu := hball₂ (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _))
      rw [Real.dist_eq, h0, zero_sub, abs_neg, abs_of_pos hpos] at hDu
      linarith
    have hzero_ball : volume (Metric.ball x δ) = 0 := by
      rw [show volume (Metric.ball x δ) = (volume.restrict U_K) (Metric.ball x δ) from by
        rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hball_UK]]
      exact measure_mono_null hball_D (ae_iff.mp hD_ae)
    have hpos_meas : 0 < volume (Metric.ball x δ) := Real.volume_ball x δ ▸
      ENNReal.ofReal_pos.mpr (by positivity)
    exact hpos_meas.ne' hzero_ball
  have hT_id : ∀ x ∈ U_K, T x = x := by
    intro x hx
    have h_eq1 : z' x * H (z x) = F x := sub_eq_zero.mp (hD_zero x hx)
    have h_exp : F x * Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2) = F x :=
      le_antisymm ((hpointwise x hx).2.trans h_eq1.le) (hpointwise x hx).1
    have h_exp1 : Real.exp (t * (1 - t) * (x - T x) ^ 2 / 2) = 1 :=
      mul_left_cancel₀ (hF_pos x hx).ne' (h_exp.trans (mul_one _).symm)
    have h_arg0 : t * (1 - t) * (x - T x) ^ 2 / 2 = 0 :=
      Real.exp_injective (h_exp1.trans Real.exp_zero.symm)
    have h_sq0 : (x - T x) ^ 2 = 0 :=
      mul_left_cancel₀ (by positivity : t * (1 - t) / 2 ≠ 0) (by linarith)
    linarith [sq_eq_zero_iff.mp h_sq0]
  have hUK_eq_UL : U_K = U_L := by
    rw [← hT_img]
    ext y
    simp only [Set.mem_image]
    exact ⟨fun hy ↦ ⟨y, hy, hT_id y hy⟩, by rintro ⟨x, hx, rfl⟩; rwa [hT_id x hx]⟩
  refine ⟨hUK_eq_UL, fun x hx ↦ ?_⟩
  have hTx : T x = x := hT_id x hx
  have hT_deriv1 : HasDerivAt T 1 x := (hasDerivAt_id x).congr_of_eventuallyEq
    (Eventually.mono (hUK_open.mem_nhds hx) fun u hu ↦ hT_id u hu)
  have hFG : F x / G (T x) = 1 := (hT_deriv x hx).unique hT_deriv1
  rw [hTx] at hFG
  have hGx_pos : 0 < G x := hG_pos x (hUK_eq_UL ▸ hx)
  have hFx_eq_Gx : F x = G x := (div_eq_one_iff_eq hGx_pos.ne').mp hFG
  have hzx : z x = x := by simp only [z, hTx]; ring
  have hz'x : z' x = 1 := by simp [z', hTx, hFG]
  have hHx_eq_Fx : H x = F x := by
    have hDx := sub_eq_zero.mp (hD_zero x hx)
    simpa [hzx, hz'x] using hDx
  have hxL : x ∈ U_L := hUK_eq_UL ▸ hx
  have hxH : x ∈ U_H := hzx ▸ hz_mem x hx
  have hF_rpow : F x ^ (1 - t) * G x ^ t = H x := by
    rw [← hFx_eq_Gx, hHx_eq_Fx, ← Real.rpow_add (hF_pos x hx), sub_add_cancel, Real.rpow_one]
  rw [show F x = gaussianPDFReal 0 1 x * f₀ x / A from Set.indicator_of_mem hx _,
    show G x = gaussianPDFReal 0 1 x * g₀ x / B from Set.indicator_of_mem hxL _,
    show H x = gaussianPDFReal 0 1 x * h₀ x / (A ^ (1 - t) * B ^ t)
      from Set.indicator_of_mem hxH _,
    Real.div_rpow (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (hf₀_pos x hx).le) hA_pos.le,
    Real.div_rpow (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (hg₀_pos x hxL).le) hB_pos.le,
    Real.mul_rpow (gaussianPDFReal_nonneg 0 1 x) (hf₀_pos x hx).le,
    Real.mul_rpow (gaussianPDFReal_nonneg 0 1 x) (hg₀_pos x hxL).le] at hF_rpow
  have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hφ_pow : gaussianPDFReal 0 1 x ^ (1 - t) * gaussianPDFReal 0 1 x ^ t =
      gaussianPDFReal 0 1 x := by
    rw [← Real.rpow_add hφ_pos, sub_add_cancel, Real.rpow_one]
  have hnum := congrArg (· * (A ^ (1 - t) * B ^ t)) hF_rpow
  have hmul : gaussianPDFReal 0 1 x * (f₀ x ^ (1 - t) * g₀ x ^ t) =
      gaussianPDFReal 0 1 x * h₀ x := by
    calc
      gaussianPDFReal 0 1 x * (f₀ x ^ (1 - t) * g₀ x ^ t)
          = (gaussianPDFReal 0 1 x ^ (1 - t) * gaussianPDFReal 0 1 x ^ t) *
              (f₀ x ^ (1 - t) * g₀ x ^ t) := by rw [hφ_pow]
      _ = (gaussianPDFReal 0 1 x ^ (1 - t) * f₀ x ^ (1 - t) / A ^ (1 - t) *
            (gaussianPDFReal 0 1 x ^ t * g₀ x ^ t / B ^ t)) * (A ^ (1 - t) * B ^ t) := by
          field_simp [hA_pos.ne', hB_pos.ne']
      _ = (gaussianPDFReal 0 1 x * h₀ x / (A ^ (1 - t) * B ^ t)) * (A ^ (1 - t) * B ^ t) := hnum
      _ = gaussianPDFReal 0 1 x * h₀ x := by field_simp [hAB_pos.ne']
  exact mul_left_cancel₀ hφ_pos.ne' hmul

end TransportEquality

/-! ### Dimension Induction and Equality Characterization -/

section EqualityCharacterization

private noncomputable def piGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1 : Measure ℝ)

private instance isProbabilityMeasure_piGaussian (n : ℕ) :
    IsProbabilityMeasure (piGaussian n) := by
  dsimp [piGaussian]; infer_instance

private lemma continuousLinearEquiv_image_convex_combo {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃L[ℝ] F) (K L : Set E) (t : ℝ) :
    e '' ((1 - t) • K + t • L) = (1 - t) • (e '' K) + t • (e '' L) := by
  ext z
  simp only [Set.mem_image, Set.mem_add, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(1 - t) • e x, ⟨e x, ⟨x, hx, rfl⟩, rfl⟩,
      t • e y, ⟨e y, ⟨y, hy, rfl⟩, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(1 - t) • x + t • y, ⟨(1 - t) • x, ⟨x, hx, rfl⟩, t • y, ⟨y, hy, rfl⟩, rfl⟩, by simp⟩

private lemma continuousLinearEquiv_measure_real_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {μ : Measure E} {ν : Measure F} (e : E ≃L[ℝ] F) (hmap : μ.map e = ν) (S : Set E) :
    μ.real S = ν.real (e '' S) := by
  rw [← hmap, Measure.real, Measure.real]
  congr 1
  change μ S = (μ.map e.toHomeomorph.toMeasurableEquiv) (e '' S)
  rw [e.toHomeomorph.toMeasurableEquiv.map_apply]
  change μ S = μ (e ⁻¹' (e '' S))
  rw [Set.preimage_image_eq S e.injective]

private lemma combo_closure_subset_closure_combo {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E]
    (A B : Set E) (t : ℝ) :
    (1 - t) • closure A + t • closure B ⊆ closure ((1 - t) • A + t • B) := by
  rintro w ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  have hpair : (a, b) ∈ closure (A ×ˢ B) := by rw [closure_prod_eq]; exact ⟨ha, hb⟩
  have hcont : Continuous fun p : E × E ↦ (1 - t) • p.1 + t • p.2 := by fun_prop
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨(a, b), hpair, rfl⟩)
  rintro z ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, rfl⟩
  exact ⟨(1 - t) • p₁, Set.smul_mem_smul_set hp₁, t • p₂, Set.smul_mem_smul_set hp₂, rfl⟩

private lemma piGaussian_eq_withDensity (n : ℕ) :
    piGaussian n = (volume : Measure (Fin n → ℝ)).withDensity
      fun x ↦ ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  simpa [piGaussian, volume_pi] using
    TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin n)

private lemma piGaussian_frontier_eq_zero {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K) :
    piGaussian n (frontier K) = 0 := by
  rw [piGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (hK.addHaar_frontier volume)

private lemma piGaussian_interior_eq {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K) :
    piGaussian n (interior K) = piGaussian n K := by
  refine le_antisymm (measure_mono interior_subset) ?_
  have hsub : K ⊆ interior K ∪ frontier K := fun x hx ↦ by
    by_cases hxi : x ∈ interior K
    · exact Or.inl hxi
    · exact Or.inr ⟨subset_closure hx, hxi⟩
  calc
    piGaussian n K ≤ piGaussian n (interior K ∪ frontier K) := measure_mono hsub
    _ ≤ piGaussian n (interior K) + piGaussian n (frontier K) := measure_union_le _ _
    _ = piGaussian n (interior K) := by rw [piGaussian_frontier_eq_zero hK, add_zero]

private lemma piGaussian_real_interior_eq {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K) :
    (piGaussian n).real (interior K) = (piGaussian n).real K := by
  simp only [Measure.real, piGaussian_interior_eq hK]

private lemma piGaussian_real_closure_eq {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K) :
    (piGaussian n).real (closure K) = (piGaussian n).real K := by
  refine le_antisymm ?_ (measureReal_mono subset_closure)
  have hsub : closure K ⊆ K ∪ frontier K := fun x hx ↦ by
    by_cases hxK : x ∈ K
    · exact Or.inl hxK
    · exact Or.inr ⟨hx, fun hxi ↦ hxK (interior_subset hxi)⟩
  have hm : piGaussian n (closure K) ≤ piGaussian n K := by
    calc
      piGaussian n (closure K) ≤ piGaussian n (K ∪ frontier K) := measure_mono hsub
      _ ≤ piGaussian n K + piGaussian n (frontier K) := measure_union_le _ _
      _ = piGaussian n K := by rw [piGaussian_frontier_eq_zero hK, add_zero]
  simpa only [Measure.real] using ENNReal.toReal_mono (measure_ne_top _ _) hm

private lemma piGaussian_support (n : ℕ) : (piGaussian n).support = Set.univ := by
  rw [piGaussian, Measure.support_pi]
  ext x
  simp [TauCeti.Probability.support_gaussianReal]

private lemma piGaussian_real_pos_of_isOpen_nonempty {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) : 0 < (piGaussian n).real U := by
  rw [Measure.real, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  obtain ⟨x, hx⟩ := hU_ne
  have hsupp := Measure.support_eq_forall_isOpen (μ := piGaussian n)
  rw [piGaussian_support n] at hsupp
  have hx_univ : x ∈ Set.univ := Set.mem_univ x
  rw [hsupp] at hx_univ
  exact hx_univ U hx hU_open

private lemma piGaussian_map_toLp (n : ℕ) :
    (piGaussian n).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  map_pi_eq_stdGaussian

private lemma piGaussian_convex_combo_rpow_le {n : ℕ} {K L : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty) (hL_conv : Convex ℝ L) (hL_ne : L.Nonempty)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (piGaussian n).real K ^ (1 - t) * (piGaussian n).real L ^ t ≤
      (piGaussian n).real ((1 - t) • K + t • L) := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n ↦ ℝ).symm
  have hmap : (piGaussian n).map e = stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    piGaussian_map_toLp n
  rw [continuousLinearEquiv_measure_real_image e hmap K,
    continuousLinearEquiv_measure_real_image e hmap L,
    continuousLinearEquiv_measure_real_image e hmap ((1 - t) • K + t • L),
    continuousLinearEquiv_image_convex_combo e K L t]
  exact stdGaussian_convex_combo_rpow_le (hK_conv.linear_image e.toLinearMap) (hK_ne.image e)
    (hL_conv.linear_image e.toLinearMap) (hL_ne.image e) ht0 ht1

private def piSuccEquiv (m : ℕ) : (Fin (m + 1) → ℝ) ≃L[ℝ] ℝ × (Fin m → ℝ) where
  toFun v := (v 0, fun j ↦ v j.succ)
  invFun p := Fin.cons p.1 p.2
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv v := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    induction i using Fin.cases with
    | zero => simpa using continuous_fst
    | succ j =>
      simp only [Fin.cons_succ]
      exact (continuous_apply j).comp continuous_snd

private lemma measurePreserving_piSuccEquiv (m : ℕ) :
    MeasurePreserving (piSuccEquiv m) (piGaussian (m + 1))
      ((gaussianReal 0 1 : Measure ℝ).prod (piGaussian m)) := by
  have h := measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ (gaussianReal 0 1 : Measure ℝ)) 0
  have heq : ⇑(piSuccEquiv m) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0) := by
    ext v <;> rfl
  refine ⟨(piSuccEquiv m).continuous.measurable, ?_⟩
  rw [heq]
  exact h.map_eq

private lemma prod_gaussian_real_of_isOpen {m : ℕ} {S : Set (ℝ × (Fin m → ℝ))}
    (hS_open : IsOpen S) :
    ((gaussianReal 0 1 : Measure ℝ).prod (piGaussian m)).real S =
      ∫ x in Prod.fst '' S,
        gaussianPDFReal 0 1 x * (piGaussian m).real (Prod.mk x ⁻¹' S) := by
  let μ₁ : Measure ℝ := gaussianReal 0 1
  let γm : Measure (Fin m → ℝ) := piGaussian m
  let U : Set ℝ := Prod.fst '' S
  have hU_open : IsOpen U := isOpenMap_fst S hS_open
  have hmeas_sec : Measurable fun x : ℝ ↦ γm (Prod.mk x ⁻¹' S) :=
    measurable_measure_prodMk_left hS_open.measurableSet
  have hprod : (μ₁.prod γm) S = ∫⁻ x, gaussianPDF 0 1 x * γm (Prod.mk x ⁻¹' S) := by
    rw [Measure.prod_apply hS_open.measurableSet]
    have hμ₁ : μ₁ = volume.withDensity (gaussianPDF 0 1) :=
      gaussianReal_of_var_ne_zero 0 one_ne_zero
    rw [hμ₁, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hmeas_sec]
    rfl
  have hset_lint : ∫⁻ x, gaussianPDF 0 1 x * γm (Prod.mk x ⁻¹' S) =
      ∫⁻ x in U, ENNReal.ofReal
        (gaussianPDFReal 0 1 x * γm.real (Prod.mk x ⁻¹' S)) := by
    have hcomp : (fun x ↦ gaussianPDF 0 1 x * γm (Prod.mk x ⁻¹' S)) =
        U.indicator fun x ↦ ENNReal.ofReal
          (gaussianPDFReal 0 1 x * γm.real (Prod.mk x ⁻¹' S)) := by
      ext x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx, gaussianPDF_def,
          ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
        congr 1
        change γm (Prod.mk x ⁻¹' S) = ENNReal.ofReal ((γm (Prod.mk x ⁻¹' S)).toReal)
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      · have hempty : Prod.mk x ⁻¹' S = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          exact fun hxy ↦ hx ⟨(x, y), hxy, rfl⟩
        rw [Set.indicator_of_notMem hx, hempty, measure_empty, mul_zero]
    rw [hcomp, lintegral_indicator hU_open.measurableSet]
  have hint_fn : IntegrableOn (fun x ↦ gaussianPDFReal 0 1 x * γm.real (Prod.mk x ⁻¹' S)) U := by
    refine ((integrable_gaussianPDFReal 0 1).integrableOn).mono' ?_ ?_
    · exact ((measurable_gaussianPDFReal 0 1).mul hmeas_sec.ennreal_toReal).aestronglyMeasurable
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) measureReal_nonneg)]
      have hle1 : γm.real (Prod.mk x ⁻¹' S) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [Measure.real])
      calc
        gaussianPDFReal 0 1 x * γm.real (Prod.mk x ⁻¹' S) ≤ gaussianPDFReal 0 1 x * 1 :=
          mul_le_mul_of_nonneg_left hle1 (gaussianPDFReal_nonneg 0 1 x)
        _ = gaussianPDFReal 0 1 x := mul_one _
  have hnonneg : 0 ≤ᵐ[volume.restrict U]
      fun x ↦ gaussianPDFReal 0 1 x * γm.real (Prod.mk x ⁻¹' S) :=
    ae_of_all _ fun x ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) measureReal_nonneg
  rw [Measure.real, hprod, hset_lint, ← ofReal_integral_eq_lintegral_ofReal hint_fn hnonneg,
    ENNReal.toReal_ofReal (setIntegral_nonneg hU_open.measurableSet fun x _ ↦
      mul_nonneg (gaussianPDFReal_nonneg 0 1 x) measureReal_nonneg)]

private lemma slice_convex {m : ℕ} {S : Set (ℝ × (Fin m → ℝ))} (hS_conv : Convex ℝ S)
    (x : ℝ) : Convex ℝ (Prod.mk x ⁻¹' S) := by
  intro u hu v hv a b ha hb hab
  change (x, a • u + b • v) ∈ S
  have heq' : (x, a • u + b • v) = a • (x, u) + b • (x, v) := by
    ext <;> simp [smul_eq_mul, ← add_mul, hab]
  rw [heq']
  exact hS_conv hu hv ha hb hab

private lemma slice_combo_subset {m : ℕ} {A B : Set (ℝ × (Fin m → ℝ))} {x y a b : ℝ} :
    a • (Prod.mk x ⁻¹' A) + b • (Prod.mk y ⁻¹' B) ⊆
      Prod.mk (a * x + b * y) ⁻¹' (a • A + b • B) := by
  rintro w ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨a • (x, u), Set.smul_mem_smul_set hu, b • (y, v), Set.smul_mem_smul_set hv,
    Prod.ext rfl rfl⟩

private lemma continuousOn_logConcave_slice {m : ℕ} {S : Set (ℝ × (Fin m → ℝ))}
    (hS_open : IsOpen S) (hS_conv : Convex ℝ S) :
    ContinuousOn (fun x ↦ (piGaussian m).real (Prod.mk x ⁻¹' S)) (Prod.fst '' S) := by
  let U := Prod.fst '' S
  let f : ℝ → ℝ := fun x ↦ (piGaussian m).real (Prod.mk x ⁻¹' S)
  have hU_open : IsOpen U := isOpenMap_fst _ hS_open
  have hU_conv : Convex ℝ U := hS_conv.linear_image (LinearMap.fst ℝ ℝ (Fin m → ℝ))
  have hf_pos : ∀ x ∈ U, 0 < f x := by
    rintro x ⟨⟨x', u⟩, hxS, rfl⟩
    exact piGaussian_real_pos_of_isOpen_nonempty
      (hS_open.preimage (continuous_const.prodMk continuous_id)) ⟨u, hxS⟩
  have hconc : ConcaveOn ℝ U (fun x ↦ Real.log (f x)) := by
    refine ⟨hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    obtain ⟨⟨x', u⟩, hxS, rfl⟩ := hx
    obtain ⟨⟨y', v⟩, hyS, rfl⟩ := hy
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq
    have hsub : (1 - b) • (Prod.mk x' ⁻¹' S) + b • (Prod.mk y' ⁻¹' S) ⊆
        Prod.mk ((1 - b) * x' + b * y') ⁻¹' S :=
      slice_combo_subset.trans (Set.preimage_mono (hS_conv.set_combo_subset ha hb hab))
    have hineq := (piGaussian_convex_combo_rpow_le (slice_convex hS_conv x') ⟨u, hxS⟩
      (slice_convex hS_conv y') ⟨v, hyS⟩ hb (by linarith)).trans
      (measureReal_mono hsub (measure_ne_top _ _))
    have hx' : 0 < f x' := hf_pos x' ⟨(x', u), hxS, rfl⟩
    have hy' : 0 < f y' := hf_pos y' ⟨(y', v), hyS, rfl⟩
    have hxy' : 0 < f ((1 - b) * x' + b * y') :=
      lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _)) hineq
    have hlog := (Real.log_le_log_iff
      (mul_pos (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _)) hxy').mpr hineq
    rw [Real.log_mul (Real.rpow_pos_of_pos hx' _).ne' (Real.rpow_pos_of_pos hy' _).ne',
      Real.log_rpow hx', Real.log_rpow hy'] at hlog
    simpa [smul_eq_mul, f] using hlog
  have hlog_cont : ContinuousOn (fun x ↦ Real.log (f x)) U := hconc.continuousOn hU_open
  exact (Real.continuous_exp.comp_continuousOn hlog_cont).congr fun x hx ↦
    (Real.exp_log (hf_pos x hx)).symm

private lemma piGaussian_convex_combo_rpow_eq_imp_aux :
    ∀ n : ℕ, ∀ {K L : Set (Fin n → ℝ)}, IsClosed K → Convex ℝ K → (interior K).Nonempty →
      IsClosed L → Convex ℝ L → (interior L).Nonempty →
      ∀ {t : ℝ}, 0 < t → t < 1 →
      (piGaussian n).real ((1 - t) • K + t • L) =
        (piGaussian n).real K ^ (1 - t) * (piGaussian n).real L ^ t →
      K = L := by
  intro n
  induction n with
  | zero =>
    intro K L _ _ hK_int _ _ hL_int _ _ _ _
    rcases hK_int with ⟨x, hx⟩; rcases hL_int with ⟨y, hy⟩
    ext z
    exact ⟨fun _ ↦ (Subsingleton.elim z y).symm ▸ interior_subset hy,
      fun _ ↦ (Subsingleton.elim z x).symm ▸ interior_subset hx⟩
  | succ m ih =>
    intro K L hK_closed hK_conv hK_int hL_closed hL_conv hL_int t ht0 ht1 heq
    let e := piSuccEquiv m
    have hmp := measurePreserving_piSuccEquiv m
    let μ : Measure (ℝ × (Fin m → ℝ)) := (gaussianReal 0 1 : Measure ℝ).prod (piGaussian m)
    have he_real : ∀ S : Set (Fin (m + 1) → ℝ),
        (piGaussian (m + 1)).real S = μ.real (e '' S) :=
      continuousLinearEquiv_measure_real_image e hmp.map_eq
    let K₁ : Set (ℝ × (Fin m → ℝ)) := e '' interior K
    let L₁ : Set (ℝ × (Fin m → ℝ)) := e '' interior L
    let M : Set (ℝ × (Fin m → ℝ)) := (1 - t) • K₁ + t • L₁
    have hK₁_open : IsOpen K₁ := e.toHomeomorph.isOpenMap _ isOpen_interior
    have hL₁_open : IsOpen L₁ := e.toHomeomorph.isOpenMap _ isOpen_interior
    have hK₁_conv : Convex ℝ K₁ := hK_conv.interior.linear_image e.toLinearMap
    have hL₁_conv : Convex ℝ L₁ := hL_conv.interior.linear_image e.toLinearMap
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
    have hM_open : IsOpen M := (hK₁_open.smul₀ h1t_pos.ne').add_right
    have hM_conv : Convex ℝ M := (hK₁_conv.smul _).add (hL₁_conv.smul _)
    have hK₁_real : μ.real K₁ = (piGaussian (m + 1)).real K := by
      rw [← piGaussian_real_interior_eq hK_conv, he_real (interior K)]
    have hL₁_real : μ.real L₁ = (piGaussian (m + 1)).real L := by
      rw [← piGaussian_real_interior_eq hL_conv, he_real (interior L)]
    have hM_sub : M ⊆ e '' ((1 - t) • K + t • L) := by
      rw [continuousLinearEquiv_image_convex_combo e K L t]
      exact Set.add_subset_add
        (Set.smul_set_mono (Set.image_mono interior_subset))
        (Set.smul_set_mono (Set.image_mono interior_subset))
    have hM_le : μ.real M ≤ μ.real K₁ ^ (1 - t) * μ.real L₁ ^ t := by
      calc
        μ.real M ≤ μ.real (e '' ((1 - t) • K + t • L)) := measureReal_mono hM_sub
        _ = (piGaussian (m + 1)).real ((1 - t) • K + t • L) := (he_real _).symm
        _ = (piGaussian (m + 1)).real K ^ (1 - t) * (piGaussian (m + 1)).real L ^ t := heq
        _ = μ.real K₁ ^ (1 - t) * μ.real L₁ ^ t := by rw [hK₁_real, hL₁_real]
    let U_K : Set ℝ := Prod.fst '' K₁
    let U_L : Set ℝ := Prod.fst '' L₁
    let U_H : Set ℝ := Prod.fst '' M
    have hUH_eq : U_H = (1 - t) • U_K + t • U_L := by
      ext z
      simp only [U_H, U_K, U_L, M, Set.mem_image, Set.mem_add, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨w, ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(1 - t) * u.1, ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩,
          t * v.1, ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, _, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(1 - t) • u + t • v, ⟨(1 - t) • u, ⟨u, hu, rfl⟩, t • v, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    let f₀ : ℝ → ℝ := fun x ↦ (piGaussian m).real (Prod.mk x ⁻¹' K₁)
    let g₀ : ℝ → ℝ := fun y ↦ (piGaussian m).real (Prod.mk y ⁻¹' L₁)
    let h₀ : ℝ → ℝ := fun z ↦ (piGaussian m).real (Prod.mk z ⁻¹' M)
    have hf₀_pos : ∀ x ∈ U_K, 0 < f₀ x := by
      rintro x ⟨⟨x', u⟩, hxK₁, rfl⟩
      exact piGaussian_real_pos_of_isOpen_nonempty
        (hK₁_open.preimage (continuous_const.prodMk continuous_id)) ⟨u, hxK₁⟩
    have hg₀_pos : ∀ y ∈ U_L, 0 < g₀ y := by
      rintro y ⟨⟨y', v⟩, hyL₁, rfl⟩
      exact piGaussian_real_pos_of_isOpen_nonempty
        (hL₁_open.preimage (continuous_const.prodMk continuous_id)) ⟨v, hyL₁⟩
    have hle_one : ∀ S : Set (Fin m → ℝ), (piGaussian m).real S ≤ 1 := fun S ↦
      (measureReal_mono (Set.subset_univ S)).trans_eq (by simp [Measure.real])
    have h_cond : ∀ x ∈ U_K, ∀ y ∈ U_L,
        f₀ x ^ (1 - t) * g₀ y ^ t ≤ h₀ ((1 - t) * x + t * y) := by
      rintro x ⟨⟨x', u⟩, hxK₁, rfl⟩ y ⟨⟨y', v⟩, hyL₁, rfl⟩
      exact (piGaussian_convex_combo_rpow_le (slice_convex hK₁_conv x') ⟨u, hxK₁⟩
        (slice_convex hL₁_conv y') ⟨v, hyL₁⟩ ht0.le ht1.le).trans
        (measureReal_mono slice_combo_subset (measure_ne_top _ _))
    have hM_ge : μ.real K₁ ^ (1 - t) * μ.real L₁ ^ t ≤ μ.real M := by
      have he_M : μ.real M =
          (piGaussian (m + 1)).real ((1 - t) • interior K + t • interior L) := by
        rw [he_real, continuousLinearEquiv_image_convex_combo e]
      rw [he_M, hK₁_real, hL₁_real, ← piGaussian_real_interior_eq hK_conv,
        ← piGaussian_real_interior_eq hL_conv]
      exact piGaussian_convex_combo_rpow_le hK_conv.interior hK_int
        hL_conv.interior hL_int ht0.le ht1.le
    have hM_eq_int :
        ∫ z in (1 - t) • U_K + t • U_L, gaussianPDFReal 0 1 z * h₀ z =
          (∫ x in U_K, gaussianPDFReal 0 1 x * f₀ x) ^ (1 - t) *
            (∫ y in U_L, gaussianPDFReal 0 1 y * g₀ y) ^ t := by
      rw [← hUH_eq, ← prod_gaussian_real_of_isOpen hM_open,
        ← prod_gaussian_real_of_isOpen hK₁_open, ← prod_gaussian_real_of_isOpen hL₁_open]
      exact le_antisymm hM_le hM_ge
    obtain ⟨hU_eq, hslice_eq⟩ := gaussian_transport_eq_of_convex_combo_rpow_eq
      (isOpenMap_fst _ hK₁_open) (hK₁_conv.linear_image (LinearMap.fst ℝ ℝ (Fin m → ℝ)))
      ((hK_int.image e).image Prod.fst)
      (isOpenMap_fst _ hL₁_open) (hL₁_conv.linear_image (LinearMap.fst ℝ ℝ (Fin m → ℝ)))
      ((hL_int.image e).image Prod.fst) ht0 ht1
      hf₀_pos (fun _ _ ↦ hle_one _) (continuousOn_logConcave_slice hK₁_open hK₁_conv)
      hg₀_pos (fun _ _ ↦ hle_one _) (continuousOn_logConcave_slice hL₁_open hL₁_conv)
      (fun _ _ ↦ hle_one _) (hUH_eq ▸ continuousOn_logConcave_slice hM_open hM_conv)
      h_cond hM_eq_int
    have hK₁_eq_L₁ : K₁ = L₁ := by
      ext ⟨x, u⟩
      by_cases hx : x ∈ U_K
      · have hxL : x ∈ U_L := by dsimp [U_L]; rw [← hU_eq]; exact hx
        obtain ⟨⟨x₁, u₀⟩, hx₁, hx₁_eq⟩ := hx
        dsimp only at hx₁_eq; subst hx₁_eq
        obtain ⟨⟨y₁, v₀⟩, hy₁, hy₁_eq⟩ := hxL
        dsimp only at hy₁_eq
        have hy₁' : (x₁, v₀) ∈ L₁ := hy₁_eq ▸ hy₁
        have hx₁_mem : x₁ ∈ U_K := ⟨(x₁, u₀), hx₁, rfl⟩
        let K_x : Set (Fin m → ℝ) := Prod.mk x₁ ⁻¹' K₁
        let L_x : Set (Fin m → ℝ) := Prod.mk x₁ ⁻¹' L₁
        have hKx_open : IsOpen K_x := hK₁_open.preimage (continuous_const.prodMk continuous_id)
        have hLx_open : IsOpen L_x := hL₁_open.preimage (continuous_const.prodMk continuous_id)
        have hKx_conv : Convex ℝ K_x := slice_convex hK₁_conv x₁
        have hLx_conv : Convex ℝ L_x := slice_convex hL₁_conv x₁
        let P : Set (Fin m → ℝ) := (1 - t) • K_x + t • L_x
        let Q : Set (Fin m → ℝ) := (1 - t) • closure K_x + t • closure L_x
        have hQ_real_eq : (piGaussian m).real Q = (piGaussian m).real P := by
          refine le_antisymm ?_ (measureReal_mono (Set.add_subset_add
            (Set.smul_set_mono subset_closure) (Set.smul_set_mono subset_closure)))
          calc
            (piGaussian m).real Q ≤ (piGaussian m).real (closure P) :=
              measureReal_mono (combo_closure_subset_closure_combo K_x L_x t)
            _ = (piGaussian m).real P :=
              piGaussian_real_closure_eq ((hKx_conv.smul _).add (hLx_conv.smul _))
        have hP_sub_M : P ⊆ Prod.mk x₁ ⁻¹' M := by
          simpa [show (1 - t) * x₁ + t * x₁ = x₁ by ring] using
            (slice_combo_subset (A := K₁) (B := L₁) (x := x₁) (y := x₁) (a := 1 - t) (b := t))
        have h_combo_eq : (piGaussian m).real Q =
            (piGaussian m).real (closure K_x) ^ (1 - t) *
              (piGaussian m).real (closure L_x) ^ t := by
          rw [hQ_real_eq, piGaussian_real_closure_eq hKx_conv, piGaussian_real_closure_eq hLx_conv]
          exact le_antisymm
            ((measureReal_mono hP_sub_M (measure_ne_top _ _)).trans (hslice_eq x₁ hx₁_mem).symm.le)
            (piGaussian_convex_combo_rpow_le hKx_conv ⟨u₀, hx₁⟩ hLx_conv ⟨v₀, hy₁'⟩ ht0.le ht1.le)
        have hu₀_Kx : u₀ ∈ interior K_x := by rw [hKx_open.interior_eq]; exact hx₁
        have hv₀_Lx : v₀ ∈ interior L_x := by rw [hLx_open.interior_eq]; exact hy₁'
        have hKx_int : (interior (closure K_x)).Nonempty :=
          ⟨u₀, interior_mono subset_closure hu₀_Kx⟩
        have hLx_int : (interior (closure L_x)).Nonempty :=
          ⟨v₀, interior_mono subset_closure hv₀_Lx⟩
        have hcl_eq : closure K_x = closure L_x := ih isClosed_closure hKx_conv.closure hKx_int
          isClosed_closure hLx_conv.closure hLx_int ht0 ht1 h_combo_eq
        have hKx_eq_Lx : K_x = L_x := by
          rw [← hKx_open.interior_eq, ← hLx_open.interior_eq,
            ← hKx_conv.interior_closure_eq_interior_of_nonempty_interior ⟨u₀, hu₀_Kx⟩,
            ← hLx_conv.interior_closure_eq_interior_of_nonempty_interior ⟨v₀, hv₀_Lx⟩, hcl_eq]
        exact Set.ext_iff.mp hKx_eq_Lx u
      · have hxL : x ∉ U_L := fun h ↦ hx (by dsimp [U_K]; rw [hU_eq]; exact h)
        have h1 : (x, u) ∉ K₁ := fun h ↦ hx ⟨(x, u), h, rfl⟩
        have h2 : (x, u) ∉ L₁ := fun h ↦ hxL ⟨(x, u), h, rfl⟩
        simp [h1, h2]
    have hint_eq : interior K = interior L := e.injective.image_injective hK₁_eq_L₁
    rw [← hK_closed.closure_eq, ← hL_closed.closure_eq,
      ← hK_conv.closure_interior_eq_closure_of_nonempty_interior hK_int,
      ← hL_conv.closure_interior_eq_closure_of_nonempty_interior hL_int, hint_eq]

/-- **Equality case in Gaussian log-concavity for closed convex sets**: for closed convex sets
`K, L` of positive `stdGaussian E`-measure in a finite-dimensional real inner product space `E` and
any weight `t ∈ (0, 1)`, equality
`(stdGaussian E).real ((1 - t) • K + t • L) =
  (stdGaussian E).real K ^ (1 - t) * (stdGaussian E).real L ^ t`
holds if and only if `K = L`. -/
theorem stdGaussian_convex_combo_rpow_eq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_pos : 0 < (stdGaussian E).real K)
    (hL_closed : IsClosed L) (hL_conv : Convex ℝ L)
    (hL_pos : 0 < (stdGaussian E).real L)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (stdGaussian E).real ((1 - t) • K + t • L) =
        (stdGaussian E).real K ^ (1 - t) * (stdGaussian E).real L ^ t ↔
      K = L := by
  constructor
  · intro heq
    have hK_int : (interior K).Nonempty :=
      (stdGaussian_real_pos_iff_interior_nonempty_of_convex hK_conv).mp hK_pos
    have hL_int : (interior L).Nonempty :=
      (stdGaussian_real_pos_iff_interior_nonempty_of_convex hL_conv).mp hL_pos
    let d := Module.finrank ℝ E
    let e₁ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
    let e₂ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ
    let e : E ≃L[ℝ] (Fin d → ℝ) := e₁.toContinuousLinearEquiv.trans e₂
    have hmap : (stdGaussian E).map e = piGaussian d := by
      have h1 : (stdGaussian E).map e₁ = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        stdGaussian_map e₁
      have h2 : (stdGaussian (EuclideanSpace ℝ (Fin d))).map e₂ = piGaussian d := by
        rw [← piGaussian_map_toLp d, Measure.map_map e₂.continuous.measurable (by fun_prop)]
        have hid : ⇑e₂ ∘ WithLp.toLp 2 = id := rfl
        rw [hid, Measure.map_id]
      rw [← h2, ← h1, Measure.map_map e₂.continuous.measurable e₁.continuous.measurable]
      rfl
    have he_real : ∀ S : Set E, (stdGaussian E).real S = (piGaussian d).real (e '' S) :=
      continuousLinearEquiv_measure_real_image e hmap
    have heq' : (piGaussian d).real ((1 - t) • (e '' K) + t • (e '' L)) =
        (piGaussian d).real (e '' K) ^ (1 - t) * (piGaussian d).real (e '' L) ^ t := by
      rw [← continuousLinearEquiv_image_convex_combo e K L t, ← he_real, ← he_real, ← he_real]
      exact heq
    have hK_eq_im := piGaussian_convex_combo_rpow_eq_imp_aux d
      (e.toHomeomorph.isClosedMap _ hK_closed) (hK_conv.linear_image e.toLinearMap)
      (by rw [← e.toHomeomorph.image_interior]; exact hK_int.image e)
      (e.toHomeomorph.isClosedMap _ hL_closed) (hL_conv.linear_image e.toLinearMap)
      (by rw [← e.toHomeomorph.image_interior]; exact hL_int.image e)
      ht0 ht1 heq'
    exact e.injective.image_injective hK_eq_im
  · rintro rfl
    have hK_combo : (1 - t) • K + t • K = K := by
      refine Set.Subset.antisymm (hK_conv.set_combo_subset (sub_pos.mpr ht1).le ht0.le (by ring))
        fun x hx ↦ ?_
      refine ⟨(1 - t) • x, Set.smul_mem_smul_set hx, t • x, Set.smul_mem_smul_set hx, ?_⟩
      module
    rw [hK_combo, ← Real.rpow_add hK_pos]
    simp

/-- **Equality case in Gaussian log-concavity for arbitrary convex sets**: for convex sets `K, L`
of positive `stdGaussian E`-measure in a finite-dimensional real inner product space `E` and any
weight `t ∈ (0, 1)`, equality holds if and only if `closure K = closure L`. -/
theorem stdGaussian_convex_combo_rpow_closure_eq_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK_conv : Convex ℝ K) (hK_pos : 0 < (stdGaussian E).real K)
    (hL_conv : Convex ℝ L) (hL_pos : 0 < (stdGaussian E).real L)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (stdGaussian E).real ((1 - t) • K + t • L) =
        (stdGaussian E).real K ^ (1 - t) * (stdGaussian E).real L ^ t ↔
      closure K = closure L := by
  have hK_int : (interior K).Nonempty :=
    (stdGaussian_real_pos_iff_interior_nonempty_of_convex hK_conv).mp hK_pos
  have hL_int : (interior L).Nonempty :=
    (stdGaussian_real_pos_iff_interior_nonempty_of_convex hL_conv).mp hL_pos
  have hcombo_eq : (stdGaussian E).real ((1 - t) • closure K + t • closure L) =
      (stdGaussian E).real ((1 - t) • K + t • L) := by
    let P : Set E := (1 - t) • interior K + t • interior L
    let Q : Set E := (1 - t) • K + t • L
    let R : Set E := (1 - t) • closure K + t • closure L
    have hP_conv : Convex ℝ P := (hK_conv.interior.smul _).add (hL_conv.interior.smul _)
    have hP_sub_Q : P ⊆ Q :=
      Set.add_subset_add (Set.smul_set_mono interior_subset) (Set.smul_set_mono interior_subset)
    have hQ_sub_R : Q ⊆ R :=
      Set.add_subset_add (Set.smul_set_mono subset_closure) (Set.smul_set_mono subset_closure)
    have hR_sub_clP : R ⊆ closure P := by
      dsimp only [R]
      rw [← hK_conv.closure_interior_eq_closure_of_nonempty_interior hK_int,
        ← hL_conv.closure_interior_eq_closure_of_nonempty_interior hL_int]
      exact combo_closure_subset_closure_combo (interior K) (interior L) t
    have hR_le : (stdGaussian E).real R ≤ (stdGaussian E).real P := by
      calc
        (stdGaussian E).real R ≤ (stdGaussian E).real (closure P) := measureReal_mono hR_sub_clP
        _ = (stdGaussian E).real P := stdGaussian_real_closure_eq_of_convex hP_conv
    exact le_antisymm (hR_le.trans (measureReal_mono hP_sub_Q)) (measureReal_mono hQ_sub_R)
  rw [← hcombo_eq, ← stdGaussian_real_closure_eq_of_convex hK_conv,
    ← stdGaussian_real_closure_eq_of_convex hL_conv]
  exact stdGaussian_convex_combo_rpow_eq_iff isClosed_closure hK_conv.closure
    ((stdGaussian_real_closure_eq_of_convex hK_conv).symm ▸ hK_pos)
    isClosed_closure hL_conv.closure
    ((stdGaussian_real_closure_eq_of_convex hL_conv).symm ▸ hL_pos) ht0 ht1

end EqualityCharacterization

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity and strict inequality witness on `EuclideanSpace ℝ (Fin 2)`: the closed convex
quadrants `K = [1, ∞) × [0, ∞)` and `L = [2, ∞) × [0, ∞)` are distinct and have positive
standard Gaussian measure, so Gaussian log-concavity holds strictly at `t = 1 / 2`. -/
theorem stdGaussian_convex_combo_rpow_strict_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let K : Set E := {x | 1 ≤ x 0 ∧ 0 ≤ x 1}
    let L : Set E := {x | 2 ≤ x 0 ∧ 0 ≤ x 1}
    IsClosed K ∧ Convex ℝ K ∧ 0 < (stdGaussian E).real K ∧
      IsClosed L ∧ Convex ℝ L ∧ 0 < (stdGaussian E).real L ∧ K ≠ L ∧
      (stdGaussian E).real K ^ (1 - (1 / 2 : ℝ)) * (stdGaussian E).real L ^ (1 / 2 : ℝ) <
        (stdGaussian E).real ((1 - (1 / 2 : ℝ)) • K + (1 / 2 : ℝ) • L) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let K : Set E := {x | 1 ≤ x 0 ∧ 0 ≤ x 1}
  let L : Set E := {x | 2 ≤ x 0 ∧ 0 ≤ x 1}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hL_closed : IsClosed L :=
    (isClosed_le continuous_const (EuclideanSpace.proj 0).continuous).inter
      (isClosed_le continuous_const (EuclideanSpace.proj 1).continuous)
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb _ ↦
    ⟨by change 1 ≤ a * x 0 + b * y 0; nlinarith [hx.1, hy.1],
      by change 0 ≤ a * x 1 + b * y 1; nlinarith [hx.2, hy.2]⟩
  have hL_conv : Convex ℝ L := fun x hx y hy a b ha hb _ ↦
    ⟨by change 2 ≤ a * x 0 + b * y 0; nlinarith [hx.1, hy.1],
      by change 0 ≤ a * x 1 + b * y 1; nlinarith [hx.2, hy.2]⟩
  have hK_pos : 0 < (stdGaussian E).real K := by
    refine (stdGaussian_real_pos_iff_interior_nonempty_of_convex hK_conv).mpr ?_
    let U : Set E := {x | 1 < x 0 ∧ 0 < x 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
    let p : E := WithLp.toLp 2 ![2, 1]
    have hp : p ∈ U := by dsimp [U, p]; norm_num
    have hU_sub : U ⊆ K := fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
    exact ⟨p, interior_mono hU_sub (hU_open.interior_eq.symm ▸ hp)⟩
  have hL_pos : 0 < (stdGaussian E).real L := by
    refine (stdGaussian_real_pos_iff_interior_nonempty_of_convex hL_conv).mpr ?_
    let U : Set E := {x | 2 < x 0 ∧ 0 < x 1}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous)
    let p : E := WithLp.toLp 2 ![3, 1]
    have hp : p ∈ U := by dsimp [U, p]; norm_num
    have hU_sub : U ⊆ L := fun x hx ↦ ⟨hx.1.le, hx.2.le⟩
    exact ⟨p, interior_mono hU_sub (hU_open.interior_eq.symm ▸ hp)⟩
  have hKL_ne : K ≠ L := by
    intro heq
    let q : E := WithLp.toLp 2 ![1, 0]
    have hqK : q ∈ K := by simp [K, q]
    have hqL : q ∈ L := heq ▸ hqK
    have h1 : (2 : ℝ) ≤ q 0 := hqL.1
    dsimp [q] at h1
    norm_num at h1
  have hK_ne : K.Nonempty := ⟨WithLp.toLp 2 ![1, 0], by simp [K]⟩
  have hL_ne : L.Nonempty := ⟨WithLp.toLp 2 ![2, 0], by simp [L]⟩
  have hle := stdGaussian_convex_combo_rpow_le hK_conv hK_ne hL_conv hL_ne
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hne : (stdGaussian E).real ((1 - (1 / 2 : ℝ)) • K + (1 / 2 : ℝ) • L) ≠
      (stdGaussian E).real K ^ (1 - (1 / 2 : ℝ)) * (stdGaussian E).real L ^ (1 / 2 : ℝ) := by
    intro h
    exact hKL_ne ((stdGaussian_convex_combo_rpow_eq_iff hK_closed hK_conv hK_pos
      hL_closed hL_conv hL_pos (by norm_num) (by norm_num)).mp h)
  exact ⟨hK_closed, hK_conv, hK_pos, hL_closed, hL_conv, hL_pos, hKL_ne,
    lt_of_le_of_ne hle hne.symm⟩

/-- Sharpness witness for the positive-measure hypothesis in
`ProbabilityTheory.stdGaussian_convex_combo_rpow_eq_iff`: on `EuclideanSpace ℝ (Fin 2)`, the
distinct singletons `K = {0}` and `L = {e₀}` are nonempty closed convex sets that attain equality
at `t = 1 / 2` because both have zero standard Gaussian measure. -/
theorem stdGaussian_convex_combo_rpow_eq_zero_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let K : Set E := {0}
    let L : Set E := {EuclideanSpace.single 0 (1 : ℝ)}
    IsClosed K ∧ Convex ℝ K ∧ K.Nonempty ∧
      IsClosed L ∧ Convex ℝ L ∧ L.Nonempty ∧ K ≠ L ∧
      (stdGaussian E).real K = 0 ∧ (stdGaussian E).real L = 0 ∧
      (stdGaussian E).real ((1 - (1 / 2 : ℝ)) • K + (1 / 2 : ℝ) • L) =
        (stdGaussian E).real K ^ (1 - (1 / 2 : ℝ)) * (stdGaussian E).real L ^ (1 / 2 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  let K : Set E := {0}
  let L : Set E := {e₀}
  have h_sing_zero : ∀ p : E, (stdGaussian E).real ({p} : Set E) = 0 := fun p ↦ by
    by_contra hne
    have hpos : 0 < (stdGaussian E).real ({p} : Set E) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨x, hx⟩ := (stdGaussian_real_pos_iff_interior_nonempty_of_convex
      (convex_singleton p)).mp hpos
    have hne_int : (interior ({p} : Set E)).Nonempty := ⟨x, hx⟩
    simp [interior_singleton] at hne_int
  have hK_zero : (stdGaussian E).real K = 0 := h_sing_zero 0
  have hL_zero : (stdGaussian E).real L = 0 := h_sing_zero e₀
  have hcombo : (1 - (1 / 2 : ℝ)) • K + (1 / 2 : ℝ) • L = {(1 / 2 : ℝ) • e₀} := by
    ext x; simp [K, L]
  have hcombo_zero : (stdGaussian E).real ((1 - (1 / 2 : ℝ)) • K + (1 / 2 : ℝ) • L) = 0 := by
    rw [hcombo]; exact h_sing_zero ((1 / 2 : ℝ) • e₀)
  have hKL_ne : K ≠ L := by
    intro heq
    have h0 : (0 : E) ∈ L := heq ▸ Set.mem_singleton (0 : E)
    have h0' : (0 : ℝ) = 1 := by
      have := congrArg (fun v : E ↦ v 0) (Set.mem_singleton_iff.mp h0)
      simpa [e₀] using this.symm
    norm_num at h0'
  refine ⟨isClosed_singleton, convex_singleton 0, Set.singleton_nonempty 0,
    isClosed_singleton, convex_singleton e₀, Set.singleton_nonempty e₀, hKL_ne,
    hK_zero, hL_zero, ?_⟩
  rw [hcombo_zero, hK_zero, hL_zero, Real.zero_rpow (by norm_num), zero_mul]

end Witnesses

end ProbabilityTheory
