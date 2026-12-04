module

public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import PaperLib.MeasureTheory.VectorMeasure.UhlLyapunov
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.AdjointRangeRepresenter
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact

/-!
# Lyapunov's Convexity Theorem for Finite-Dimensional Vector Measures

This module establishes Lyapunov's classical compactness and convexity theorem for nonatomic
countably additive vector measures taking values in finite-dimensional real normed spaces, proved
under standard Lean axioms via the Hilbert-space weak-$L^2$ Lindenstrauss–Krein–Milman method
together with Halmos's monotone range-chain theorem and Johnson's atomic–atomless decomposition.

## Main declarations

- `MeasureTheory.VectorMeasure.hasBoundedVariation_of_finiteDimensional`: every countably additive
  vector measure into a finite-dimensional real normed space has bounded total variation.
- `MeasureTheory.VectorMeasure.exists_integrable_eq_withDensityᵥ_of_finiteDimensional`:
  Radon–Nikodym representation of finite-dimensional vector measures whose total variation is
  absolutely continuous with respect to a $\sigma$-finite measure.
- `MeasureTheory.VectorMeasure.range_setIntegral_eq_image_Icc_of_isAtomless`: Lindenstrauss's
  bang–bang characterization equating the set-integral range over measurable sets with the image
  of measurable $[0, 1]$-valued densities.
- `MeasureTheory.VectorMeasure.isCompact_range_of_isNonatomic`,
  `MeasureTheory.VectorMeasure.convex_range_of_isNonatomic`: Lyapunov's convexity theorem — the
  range of any nonatomic finite-dimensional vector measure is compact and convex.
- `MeasureTheory.VectorMeasure.sub_mem_range_of_mem_range`: central symmetry of the range of any
  vector measure about $\frac{1}{2} G(X)$.
- `MeasureTheory.VectorMeasure.isCompact_range_of_finiteDimensional`: unconditional norm-compactness
  of the range of an arbitrary (possibly atomic) finite-dimensional vector measure.
- `MeasureTheory.VectorMeasure.exists_monotone_range_chain_of_isNonatomic`: Halmos's monotone
  measurable chain $t \mapsto \varphi(t) \subseteq A$ realizing $G(\varphi(t)) = t \cdot G(A)$
  simultaneously for all $t \in [0, 1]$.
- `MeasureTheory.VectorMeasure.exists_isNonatomic_compact_convex_range_euclidean`,
  `MeasureTheory.VectorMeasure.not_isNonatomic_dirac_euclidean`,
  `MeasureTheory.VectorMeasure.not_convex_range_dirac_euclidean`: non-vacuity and sharpness
  witnesses in $\mathbb{R}^2$.
-/

public section

open Set Filter Function
open scoped ENNReal NNReal Topology InnerProductSpace

namespace MeasureTheory.VectorMeasure

section FiniteDimensionalVariation

private lemma finset_sum_apply_vectorMeasure {X E ι : Type*} [MeasurableSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] (I : Finset ι)
    (μ : ι → VectorMeasure X E) (s : Set X) : (∑ i ∈ I, μ i) s = ∑ i ∈ I, μ i s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private noncomputable def coordCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  ⟨(Module.finBasis ℝ E).coord i, LinearMap.continuous_of_finiteDimensional _⟩

private lemma eq_sum_mapRangeL_coord {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E) :
    G = ∑ i : Fin (Module.finrank ℝ E),
      mapRangeL (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Module.finBasis ℝ E i))
        (mapRangeL (coordCLM i) G) := by
  ext s _
  rw [finset_sum_apply_vectorMeasure]
  simp only [mapRangeL_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, coordCLM, ContinuousLinearMap.coe_mk', Module.Basis.coord_apply]
  exact ((Module.finBasis ℝ E).sum_repr (G s)).symm

/-- Every countably additive vector measure taking values in a finite-dimensional real normed
space has bounded total variation. -/
theorem hasBoundedVariation_of_finiteDimensional {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E) :
    HasBoundedVariation G := by
  rw [eq_sum_mapRangeL_coord G]
  refine hasBoundedVariation_finset_sum Finset.univ _ fun i _ ↦ ?_
  have : HasBoundedVariation (mapRangeL (coordCLM i) G) := instHasBoundedVariationRCLike _
  exact instHasBoundedVariationMapRangeL _ _

/-- **Finite-dimensional Radon–Nikodym theorem**: if $G : \Sigma \to E$ is a countably additive
vector measure into a finite-dimensional real normed space whose total variation is absolutely
continuous with respect to a $\sigma$-finite measure $\mu$, then $G = \mu.\mathrm{withDensity}_v\,f$
for some $\mu$-integrable function $f : X \to E$. -/
theorem exists_integrable_eq_withDensityᵥ_of_finiteDimensional {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E)
    {μ : Measure X} [SigmaFinite μ] (hGμ : G.variation ≪ μ) :
    ∃ f : X → E, Integrable f μ ∧ G = μ.withDensityᵥ f := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b := Module.finBasis ℝ E
  let Gc : Fin (Module.finrank ℝ E) → SignedMeasure X := fun i ↦ mapRangeL (coordCLM i) G
  have hGc_ac : ∀ i, Gc i ≪ᵥ μ.toENNRealVectorMeasure := fun i ↦
    AbsolutelyContinuous.mk fun s hs hμs ↦ by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hμs
      have hvar : G.variation s = 0 := hGμ hμs
      have hGs : G s = 0 := by
        rw [← eNorm_eq_zero]
        exact le_antisymm ((eNorm_measure_le_variation G s).trans_eq hvar) zero_le
      simp [Gc, mapRangeL_apply, hGs]
  let f : X → E := fun x ↦ ∑ i, (Gc i).rnDeriv μ x • b i
  have hf : Integrable f μ :=
    integrable_finsetSum _ fun i _ ↦ (SignedMeasure.integrable_rnDeriv (Gc i) μ).smul_const (b i)
  refine ⟨f, hf, ?_⟩
  ext s hs
  rw [withDensityᵥ_apply hf hs]
  simp only [f]
  rw [integral_finsetSum _ fun i _ ↦
    ((SignedMeasure.integrable_rnDeriv (Gc i) μ).integrableOn).smul_const (b i)]
  have hterm : ∀ i, (∫ x in s, (Gc i).rnDeriv μ x • b i ∂μ) = (Gc i s) • b i := fun i ↦ by
    rw [integral_smul_const, ← withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv (Gc i) μ) hs,
      SignedMeasure.withDensityᵥ_rnDeriv_eq (Gc i) μ (hGc_ac i)]
  simp_rw [hterm]
  simp only [Gc, mapRangeL_apply, coordCLM, ContinuousLinearMap.coe_mk',
    Module.Basis.coord_apply]
  exact (b.sum_repr (G s)).symm

end FiniteDimensionalVariation

section LindenstraussRange

private lemma setIntegral_sq_norm_ge_of_ae_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] (u : Lp ℝ 2 ν) {S : Set X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : ∀ᵐ x ∂ν.restrict S, δ ≤ ‖u x‖) :
    δ ^ 2 * ν.real S ≤ ‖u‖ ^ 2 := by
  have hint_sq : Integrable (fun x ↦ ‖u x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have h1 : δ ^ 2 * ν.real S = ∫ _ in S, δ ^ 2 ∂ν := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ _ in S, δ ^ 2 ∂ν ≤ ∫ x in S, ‖u x‖ ^ 2 ∂ν := by
    refine setIntegral_mono_ae_restrict (integrableOn_const (measure_ne_top ν S))
      hint_sq.integrableOn ?_
    filter_upwards [hle] with x hx
    exact pow_le_pow_left₀ hδ hx 2
  have h3 : ∫ x in S, ‖u x‖ ^ 2 ∂ν ≤ ∫ x, ‖u x‖ ^ 2 ∂ν :=
    setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have h4 : ∫ x, ‖u x‖ ^ 2 ∂ν = ‖u‖ ^ 2 := by
    have hnn : ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
    rw [hnn, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp
  exact (h1.trans_le h2).trans (h3.trans_eq h4)

private lemma isClosed_ae_mem_Icc_Lp {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] :
    IsClosed ({u : Lp ℝ 2 ν | ∀ᵐ x ∂ν, u x ∈ Icc (0 : ℝ) 1}) := by
  let W : Set (Lp ℝ 2 ν) := {u | ∀ᵐ x ∂ν, u x ∈ Icc (0 : ℝ) 1}
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro u hu
  change ¬ ∀ᵐ x ∂ν, 0 ≤ u x ∧ u x ≤ 1 at hu
  rw [eventually_and, not_and_or] at hu
  rcases hu with hneg | hgt
  · have hpos_lt : 0 < ν {x | u x < 0} := by
      rw [pos_iff_ne_zero]
      intro h0
      apply hneg
      have hcompl : {x | ¬ (0 ≤ u x)} = {x | u x < 0} := by ext x; simp [not_le]
      rw [ae_iff, hcompl]
      exact h0
    have hunion : {x | u x < 0} = ⋃ n : ℕ, {x | u x ≤ -(1 / (n + 1 : ℝ))} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
    have hex : ∃ n : ℕ, 0 < ν {x | u x ≤ -(1 / (n + 1 : ℝ))} := by
      by_contra hall
      push Not at hall
      have h0 : ν {x | u x < 0} = 0 := by
        rw [hunion]
        exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n)
      exact hpos_lt.ne' h0
    obtain ⟨n, hn_pos⟩ := hex
    let δ : ℝ := 1 / (n + 1 : ℝ)
    let S : Set X := {x | u x ≤ -δ}
    have hδ : 0 < δ := by positivity
    have hS : MeasurableSet S := (Lp.stronglyMeasurable u).measurable measurableSet_Iic
    have hνS_pos : 0 < ν.real S := ENNReal.toReal_pos hn_pos.ne' (measure_ne_top ν S)
    let r : ℝ := δ * Real.sqrt (ν.real S)
    have hr : 0 < r := mul_pos hδ (Real.sqrt_pos.mpr hνS_pos)
    refine ⟨r, hr, fun v hv hmem ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hv
    have hsub_ae : ∀ᵐ x ∂ν.restrict S, δ ≤ ‖(u - v) x‖ := by
      have hsub : (u - v : Lp ℝ 2 ν) =ᵐ[ν] u - v := Lp.coeFn_sub u v
      have hv_ge : ∀ᵐ x ∂ν, 0 ≤ v x := hmem.mono fun _ hx ↦ hx.1
      filter_upwards [ae_restrict_of_ae hsub, ae_restrict_of_ae hv_ge, ae_restrict_mem hS] with
        x h1 h2 hxS
      have hx_le : δ ≤ v x - u x := by
        change u x ≤ -δ at hxS
        linarith
      rw [h1, Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      exact hx_le.trans (le_abs_self _)
    have hsq := setIntegral_sq_norm_ge_of_ae_le (u - v) hδ.le hsub_ae
    have hlt : ‖u - v‖ ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ hv (norm_nonneg _) two_ne_zero
    have hr_sq : r ^ 2 = δ ^ 2 * ν.real S := by
      simp [r, mul_pow, Real.sq_sqrt hνS_pos.le]
    linarith
  · have hpos_gt : 0 < ν {x | 1 < u x} := by
      rw [pos_iff_ne_zero]
      intro h0
      apply hgt
      have hcompl : {x | ¬ (u x ≤ 1)} = {x | 1 < u x} := by ext x; simp [not_le]
      rw [ae_iff, hcompl]
      exact h0
    have hunion : {x | 1 < u x} = ⋃ n : ℕ, {x | 1 + 1 / (n + 1 : ℝ) ≤ u x} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
    have hex : ∃ n : ℕ, 0 < ν {x | 1 + 1 / (n + 1 : ℝ) ≤ u x} := by
      by_contra hall
      push Not at hall
      have h0 : ν {x | 1 < u x} = 0 := by
        rw [hunion]
        exact measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n)
      exact hpos_gt.ne' h0
    obtain ⟨n, hn_pos⟩ := hex
    let δ : ℝ := 1 / (n + 1 : ℝ)
    let S : Set X := {x | 1 + δ ≤ u x}
    have hδ : 0 < δ := by positivity
    have hS : MeasurableSet S := (Lp.stronglyMeasurable u).measurable measurableSet_Ici
    have hνS_pos : 0 < ν.real S := ENNReal.toReal_pos hn_pos.ne' (measure_ne_top ν S)
    let r : ℝ := δ * Real.sqrt (ν.real S)
    have hr : 0 < r := mul_pos hδ (Real.sqrt_pos.mpr hνS_pos)
    refine ⟨r, hr, fun v hv hmem ↦ ?_⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hv
    have hsub_ae : ∀ᵐ x ∂ν.restrict S, δ ≤ ‖(u - v) x‖ := by
      have hsub : (u - v : Lp ℝ 2 ν) =ᵐ[ν] u - v := Lp.coeFn_sub u v
      have hv_le : ∀ᵐ x ∂ν, v x ≤ 1 := hmem.mono fun _ hx ↦ hx.2
      filter_upwards [ae_restrict_of_ae hsub, ae_restrict_of_ae hv_le, ae_restrict_mem hS] with
        x h1 h2 hxS
      have hx_le : δ ≤ u x - v x := by
        change 1 + δ ≤ u x at hxS
        linarith
      rw [h1, Pi.sub_apply, Real.norm_eq_abs]
      exact hx_le.trans (le_abs_self _)
    have hsq := setIntegral_sq_norm_ge_of_ae_le (u - v) hδ.le hsub_ae
    have hlt : ‖u - v‖ ^ 2 < r ^ 2 :=
      pow_lt_pow_left₀ hv (norm_nonneg _) two_ne_zero
    have hr_sq : r ^ 2 = δ ^ 2 * ν.real S := by
      simp [r, mul_pow, Real.sq_sqrt hνS_pos.le]
    linarith

private lemma convex_ae_mem_Icc_Lp {X : Type*} [MeasurableSpace X] (ν : Measure X) :
    Convex ℝ ({u : Lp ℝ 2 ν | ∀ᵐ x ∂ν, u x ∈ Icc (0 : ℝ) 1}) := by
  intro u hu v hv a b ha hb hab
  filter_upwards [hu, hv, Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v]
    with x hxu hxv hadd hau hbv
  rw [hadd, Pi.add_apply, hau, hbv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact convex_Icc (0 : ℝ) 1 hxu hxv ha hb hab

private lemma isBounded_ae_mem_Icc_Lp {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] :
    Bornology.IsBounded ({u : Lp ℝ 2 ν | ∀ᵐ x ∂ν, u x ∈ Icc (0 : ℝ) 1}) := by
  refine isBounded_iff_forall_norm_le.mpr
    ⟨(measureUnivNNReal ν : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ * 1, fun u hu ↦ ?_⟩
  refine Lp.norm_le_of_ae_bound (by norm_num : (0 : ℝ) ≤ 1) ?_
  filter_upwards [hu] with x hx
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1], hx.2⟩

private lemma integrable_smul_of_mem_Lp2_of_bound {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] [NormedAddCommGroup E] [NormedSpace ℝ E] {h : X → E}
    (hh_sm : StronglyMeasurable h) (hh_bd : ∀ x, ‖h x‖ ≤ 1) (u : Lp ℝ 2 ν) :
    Integrable (fun x ↦ u x • h x) ν := by
  have hu1 : MemLp (u : X → ℝ) 1 ν := (Lp.memLp u).mono_exponent (by norm_num)
  have hu_int : Integrable (u : X → ℝ) ν := memLp_one_iff_integrable.mp hu1
  refine hu_int.norm.mono' ((Lp.aestronglyMeasurable u).smul hh_sm.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg (u x)) (hh_bd x)

private lemma norm_integral_smul_le_of_Lp2 {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsFiniteMeasure ν] [NormedAddCommGroup E] [NormedSpace ℝ E] {h : X → E}
    (hh_bd : ∀ x, ‖h x‖ ≤ 1) (u : Lp ℝ 2 ν) :
    ‖∫ x, u x • h x ∂ν‖ ≤ ‖Lp.const 2 ν (1 : ℝ)‖ * ‖u‖ := by
  let c₁ : Lp ℝ 2 ν := Lp.const 2 ν (1 : ℝ)
  let u_abs : Lp ℝ 2 ν := (Lp.memLp (u : Lp ℝ 2 ν)).norm.toLp _
  have hu_abs_norm : ‖u_abs‖ = ‖u‖ := by
    rw [Lp.norm_toLp _ (Lp.memLp (u : Lp ℝ 2 ν)).norm,
      eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]
  have hinner : ⟪c₁, u_abs⟫_ℝ = ∫ x, ‖u x‖ ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 ν (1 : ℝ),
      (Lp.memLp (u : Lp ℝ 2 ν)).norm.coeFn_toLp] with x hc hna
    dsimp only [c₁, u_abs]
    rw [hc, hna]
    simp
  have hle_abs : ∫ x, ‖u x‖ ∂ν ≤ ‖c₁‖ * ‖u‖ := by
    rw [← hinner, ← hu_abs_norm]
    exact (le_abs_self _).trans (abs_real_inner_le_norm c₁ u_abs)
  calc ‖∫ x, u x • h x ∂ν‖
      ≤ ∫ x, ‖u x • h x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖u x‖ ∂ν := by
        by_cases hint : Integrable (fun x ↦ ‖u x‖) ν
        · refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint
            (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [norm_smul]
          exact mul_le_of_le_one_right (norm_nonneg (u x)) (hh_bd x)
        · have hu1 : MemLp (u : X → ℝ) 1 ν := (Lp.memLp u).mono_exponent (by norm_num)
          exact (hint (memLp_one_iff_integrable.mp hu1).norm).elim
    _ ≤ ‖c₁‖ * ‖u‖ := hle_abs

private noncomputable def weightedIntegralCLM {X E : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] [NormedAddCommGroup E] [NormedSpace ℝ E] {h : X → E}
    (hh_sm : StronglyMeasurable h) (hh_bd : ∀ x, ‖h x‖ ≤ 1) : Lp ℝ 2 ν →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x, u x • h x ∂ν
      map_add' := fun u v ↦ by
        have hcongr : (fun x ↦ (u + v) x • h x) =ᵐ[ν] fun x ↦ u x • h x + v x • h x := by
          filter_upwards [Lp.coeFn_add u v] with x hx
          rw [hx, Pi.add_apply, add_smul]
        rw [integral_congr_ae hcongr,
          integral_add (integrable_smul_of_mem_Lp2_of_bound hh_sm hh_bd u)
            (integrable_smul_of_mem_Lp2_of_bound hh_sm hh_bd v)]
      map_smul' := fun c u ↦ by
        have hcongr : (fun x ↦ (c • u) x • h x) =ᵐ[ν] fun x ↦ c • (u x • h x) := by
          filter_upwards [Lp.coeFn_smul c u] with x hx
          rw [hx, Pi.smul_apply, smul_eq_mul, mul_smul]
        rw [RingHom.id_apply, integral_congr_ae hcongr, integral_smul] }
    ‖Lp.const 2 ν (1 : ℝ)‖
    (fun u ↦ norm_integral_smul_le_of_Lp2 hh_bd u)

private lemma continuous_comp_toWeakSpace_symm {H E : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : H →L[ℝ] E) : Continuous (fun w : WeakSpace ℝ H ↦ T ((toWeakSpace ℝ H).symm w)) := by
  let b := Module.finBasis ℝ E
  have hrep : (fun w : WeakSpace ℝ H ↦ T ((toWeakSpace ℝ H).symm w)) =
      fun w ↦ ∑ i : Fin (Module.finrank ℝ E),
        ((coordCLM i).comp T ((toWeakSpace ℝ H).symm w)) • b i := by
    ext w
    simp only [coordCLM, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_mk',
      Function.comp_apply, Module.Basis.coord_apply]
    exact (b.sum_repr (T ((toWeakSpace ℝ H).symm w))).symm
  rw [hrep]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have heval :
      Continuous (fun w : WeakSpace ℝ H ↦ (coordCLM i).comp T ((toWeakSpace ℝ H).symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip ((coordCLM i).comp T)
  exact heval.smul continuous_const

private lemma isCompact_toWeakSpace_ae_mem_Icc {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] :
    IsCompact (toWeakSpace ℝ (Lp ℝ 2 ν) '' {u : Lp ℝ 2 ν | ∀ᵐ x ∂ν, u x ∈ Icc (0 : ℝ) 1}) := by
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 2 ν)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_isCompact_toWeakSpace_closedBall
      (InnerProductSpace.isCompact_toWeakSpace_closedBall 0 1)
  exact TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hsurj
    (isClosed_ae_mem_Icc_Lp ν) (convex_ae_mem_Icc_Lp ν) (isBounded_ae_mem_Icc_Lp ν)

private lemma locallyConvexSpace_weakSpace {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    LocallyConvexSpace ℝ (WeakSpace ℝ H) := by
  let B := (topDualPairing ℝ H).flip
  have hB_inj : Function.Injective B := fun x y hxy ↦ by
    apply (toWeakSpace ℝ H).symm.injective
    exact SeparatingDual.eq_iff_forall_dual_eq.mpr fun ℓ ↦ DFunLike.congr_fun hxy ℓ
  let L : WeakSpace ℝ H →ₗ[ℝ] (StrongDual ℝ H → ℝ) :=
    { toFun := fun x y ↦ B x y
      map_add' := fun x₁ x₂ ↦ by
        ext y
        have h12 : (toWeakSpace ℝ H).symm (x₁ + x₂) =
            (toWeakSpace ℝ H).symm x₁ + (toWeakSpace ℝ H).symm x₂ := _root_.map_add _ x₁ x₂
        change B ((toWeakSpace ℝ H).symm (x₁ + x₂)) y =
          B ((toWeakSpace ℝ H).symm x₁) y + B ((toWeakSpace ℝ H).symm x₂) y
        rw [h12, _root_.map_add, LinearMap.add_apply]
      map_smul' := fun r x ↦ by
        ext y
        have hsm : (toWeakSpace ℝ H).symm (r • x) = r • (toWeakSpace ℝ H).symm x :=
          _root_.map_smul _ r x
        change B ((toWeakSpace ℝ H).symm (r • x)) y =
          r • B ((toWeakSpace ℝ H).symm x) y
        rw [hsm, _root_.map_smul, LinearMap.smul_apply] }
  exact (WeakBilin.isEmbedding hB_inj).isInducing.locallyConvexSpace (f := L)

private lemma exists_extreme_point_fiber {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ν : Measure X)
    [IsAtomless ν] [IsFiniteMeasure ν] {h : X → E} (hh_sm : StronglyMeasurable h)
    (hh_bd : ∀ x, ‖h x‖ ≤ 1) {g : X → ℝ} (hg_meas : Measurable g)
    (hg_Icc : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    ∃ A : Set X, MeasurableSet A ∧
      ∫ x in A, h x ∂ν = ∫ x, g x • h x ∂ν := by
  let T : Lp ℝ 2 ν →L[ℝ] E := weightedIntegralCLM ν hh_sm hh_bd
  let Tweak : WeakSpace ℝ (Lp ℝ 2 ν) → E := fun w ↦ T ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm w)
  have hTweak_cont : Continuous Tweak := continuous_comp_toWeakSpace_symm T
  let W : Set (Lp ℝ 2 ν) := {u | ∀ᵐ x ∂ν, u x ∈ Icc (0 : ℝ) 1}
  let K : Set (WeakSpace ℝ (Lp ℝ 2 ν)) := toWeakSpace ℝ (Lp ℝ 2 ν) '' W
  have hK_comp : IsCompact K := isCompact_toWeakSpace_ae_mem_Icc ν
  have hg_memLp : MemLp g 2 ν :=
    MemLp.of_bound hg_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hg_Icc x).1], (hg_Icc x).2⟩)
  let g_Lp : Lp ℝ 2 ν := hg_memLp.toLp g
  have hg_W : g_Lp ∈ W := by
    filter_upwards [hg_memLp.coeFn_toLp] with x hx
    rw [hx]
    exact hg_Icc x
  let c : E := ∫ x, g x • h x ∂ν
  have hg_Tc : T g_Lp = c := by
    change ∫ x, g_Lp x • h x ∂ν = ∫ x, g x • h x ∂ν
    refine integral_congr_ae ?_
    filter_upwards [hg_memLp.coeFn_toLp] with x hx
    rw [hx]
  let F : Set (WeakSpace ℝ (Lp ℝ 2 ν)) := K ∩ Tweak ⁻¹' {c}
  have hF_comp : IsCompact F :=
    hK_comp.inter_right (isClosed_singleton.preimage hTweak_cont)
  have hF_ne : F.Nonempty := ⟨toWeakSpace ℝ (Lp ℝ 2 ν) g_Lp, ⟨g_Lp, hg_W, rfl⟩, by
    simpa [Tweak] using hg_Tc⟩
  have _ : LocallyConvexSpace ℝ (WeakSpace ℝ (Lp ℝ 2 ν)) := locallyConvexSpace_weakSpace
  obtain ⟨w₀, hw₀_ext⟩ := hF_comp.extremePoints_nonempty hF_ne
  let u₀ : Lp ℝ 2 ν := (toWeakSpace ℝ (Lp ℝ 2 ν)).symm w₀
  have hw₀F : w₀ ∈ F := extremePoints_subset hw₀_ext
  obtain ⟨⟨u₀', hu₀'W, hu₀'eq⟩, hTu₀⟩ := hw₀F
  have hu₀W : u₀ ∈ W := by
    have : u₀ = u₀' := by simp [u₀, ← hu₀'eq]
    rwa [this]
  have hTu₀_eq : T u₀ = c := hTu₀
  have hu₀_bin : ∀ᵐ x ∂ν, u₀ x = 0 ∨ u₀ x = 1 := by
    by_contra hnot
    have hpos : 0 < ν {x | 0 < u₀ x ∧ u₀ x < 1} := by
      rw [pos_iff_ne_zero]
      intro h0
      apply hnot
      have hnot_open : ∀ᵐ x ∂ν, ¬ (0 < u₀ x ∧ u₀ x < 1) := by
        rw [ae_iff]
        simpa using h0
      filter_upwards [hu₀W, hnot_open] with x hxW hno
      rcases eq_or_lt_of_le hxW.1 with h0' | hlt0
      · exact Or.inl h0'.symm
      · rcases eq_or_lt_of_le hxW.2 with h1' | hlt1
        · exact Or.inr h1'
        · exact (hno ⟨hlt0, hlt1⟩).elim
    have hunion : {x | 0 < u₀ x ∧ u₀ x < 1} =
        ⋃ k : ℕ, {x | 1 / (k + 1 : ℝ) ≤ u₀ x ∧ u₀ x ≤ 1 - 1 / (k + 1 : ℝ)} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hx0, hx1⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hx0 (sub_pos.mpr hx1))
        refine ⟨k, ?_, ?_⟩
        · exact (hk.trans_le (min_le_left _ _)).le
        · have hk2 : 1 / (k + 1 : ℝ) < 1 - u₀ x := hk.trans_le (min_le_right _ _)
          linarith
      · rintro ⟨k, hk1, hk2⟩
        have hkp : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
        exact ⟨hkp.trans_le hk1, by linarith⟩
    have hex_k : ∃ k : ℕ, 0 < ν {x | 1 / (k + 1 : ℝ) ≤ u₀ x ∧ u₀ x ≤ 1 - 1 / (k + 1 : ℝ)} := by
      by_contra hall
      push Not at hall
      have h0 : ν {x | 0 < u₀ x ∧ u₀ x < 1} = 0 := by
        rw [hunion]
        exact measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hall k)
      exact hpos.ne' h0
    obtain ⟨k, hk_pos⟩ := hex_k
    let δ : ℝ := 1 / (k + 1 : ℝ)
    let S : Set X := {x | δ ≤ u₀ x ∧ u₀ x ≤ 1 - δ}
    have hδ : 0 < δ := by positivity
    have hS : MeasurableSet S := (Lp.stronglyMeasurable u₀).measurable measurableSet_Icc
    let m : ℕ := Module.finrank ℝ E + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hsum : ∑ _i : Fin m, ν S / m = ν S := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hm_pos.ne') (ENNReal.natCast_ne_top m)]
    obtain ⟨B, hBm, hB_disj, hB_union, hB_eq⟩ :=
      IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hS (measure_lt_top ν S)
        Finset.univ_nonempty hsum
    have hB_pos : ∀ i : Fin m, 0 < ν (B i) := fun i ↦ by
      rw [hB_eq i (Finset.mem_univ i)]
      exact ENNReal.div_pos hk_pos.ne' (ENNReal.natCast_ne_top m)
    let vp : Fin m → Lp ℝ 2 ν :=
      fun i ↦ indicatorConstLp 2 (hBm i (Finset.mem_univ i)) (measure_ne_top ν (B i)) (1 : ℝ)
    have hdep : ¬ LinearIndependent ℝ (fun i : Fin m ↦ T (vp i)) := fun hli ↦ by
      have hle := Module.Basis.card_le_card_of_linearIndependent (Module.finBasis ℝ E) hli
      simp only [Fintype.card_fin, m] at hle
      omega
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    obtain ⟨a, ha_sum, i₀, ha_ne⟩ := hdep
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|)
    have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr ha_ne)
      (Finset.le_sup' (fun i ↦ |a i|) (Finset.mem_univ i₀))
    let cv : Fin m → ℝ := fun i ↦ a i / M
    have hcv_bd : ∀ i, |cv i| ≤ 1 := fun i ↦ by
      rw [abs_div, abs_of_pos hM_pos]
      exact div_le_one_of_le₀ (Finset.le_sup' (fun j ↦ |a j|) (Finset.mem_univ i)) hM_pos.le
    have hcv_ne : cv i₀ ≠ 0 := div_ne_zero ha_ne hM_pos.ne'
    let v : Lp ℝ 2 ν := ∑ i : Fin m, cv i • vp i
    have hTv : T v = 0 := by
      have hv_eq : v = M⁻¹ • ∑ i : Fin m, a i • vp i := by
        simp only [v, cv, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
      rw [hv_eq]
      simp [ha_sum]
    have hv_ae : v =ᵐ[ν] fun x ↦ ∑ i : Fin m, cv i * (B i).indicator (fun _ ↦ (1 : ℝ)) x := by
      have hsum_ae := Lp.coeFn_finsetSum Finset.univ (fun i ↦ cv i • vp i)
      have hterm_ae : ∀ i : Fin m, (cv i • vp i : Lp ℝ 2 ν) =ᵐ[ν]
          fun x ↦ cv i * (B i).indicator (fun _ ↦ (1 : ℝ)) x := fun i ↦ by
        filter_upwards [Lp.coeFn_smul (cv i) (vp i),
          indicatorConstLp_coeFn (μ := ν) (p := 2) (hs := hBm i (Finset.mem_univ i))
            (hμs := measure_ne_top ν (B i)) (c := (1 : ℝ))] with x h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      have hall_ae : ∀ᵐ x ∂ν, ∀ i : Fin m,
          (cv i • vp i : Lp ℝ 2 ν) x = cv i * (B i).indicator (fun _ ↦ (1 : ℝ)) x :=
        ae_all_iff.mpr hterm_ae
      filter_upwards [hsum_ae, hall_ae] with x hsum' hterm'
      rw [hsum']
      simp only [Finset.sum_apply, hterm']
    have hv_ne0 : v ≠ 0 := by
      intro hv0
      have hv0_ae : v =ᵐ[ν] (0 : Lp ℝ 2 ν) := by rw [hv0]
      have hB0_null : ν (B i₀) = 0 := by
        have hinter : ∀ᵐ x ∂ν, x ∉ B i₀ := by
          filter_upwards [hv_ae, hv0_ae, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := ν)] with
            x hx1 hx2 hx3 hxi₀
          have hzero : (∑ i : Fin m, cv i * (B i).indicator (fun _ ↦ (1 : ℝ)) x) = 0 := by
            rw [← hx1, hx2, hx3]; rfl
          have hsingle : (∑ i : Fin m, cv i * (B i).indicator (fun _ ↦ (1 : ℝ)) x) = cv i₀ := by
            rw [Finset.sum_eq_single i₀]
            · simp [hxi₀]
            · intro j _ hji₀
              have hnot_j : x ∉ B j :=
                (hB_disj (Finset.mem_univ j) (Finset.mem_univ i₀) hji₀).notMem_of_mem_right hxi₀
              simp [hnot_j]
            · simp
          exact hcv_ne (hsingle.symm.trans hzero)
        simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hinter
      exact (hB_pos i₀).ne' hB0_null
    have hv_bd_pt : ∀ x, (x ∈ S ∧ |∑ i : Fin m, cv i * (B i).indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1) ∨
        (x ∉ S ∧ ∑ i : Fin m, cv i * (B i).indicator (fun _ ↦ (1 : ℝ)) x = 0) := fun x ↦ by
      by_cases hxS : x ∈ S
      · left
        refine ⟨hxS, ?_⟩
        rw [← hB_union] at hxS
        simp only [mem_iUnion, exists_prop, Finset.mem_univ, true_and] at hxS
        obtain ⟨j, hxj⟩ := hxS
        have hsum_j : (∑ i : Fin m, cv i * (B i).indicator (fun _ ↦ (1 : ℝ)) x) = cv j := by
          rw [Finset.sum_eq_single j]
          · simp [hxj]
          · intro i _ hij
            have hnot_i : x ∉ B i :=
              (hB_disj (Finset.mem_univ i) (Finset.mem_univ j) hij).notMem_of_mem_right hxj
            simp [hnot_i]
          · simp
        rw [hsum_j]
        exact hcv_bd j
      · right
        refine ⟨hxS, Finset.sum_eq_zero fun i _ ↦ ?_⟩
        have hnot_i : x ∉ B i := fun hxi ↦
          hxS <| hB_union ▸ mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hxi⟩
        simp [hnot_i]
    let u₁ : Lp ℝ 2 ν := u₀ + δ • v
    let u₂ : Lp ℝ 2 ν := u₀ - δ • v
    have hu₁W : u₁ ∈ W := by
      filter_upwards [hu₀W, hv_ae, Lp.coeFn_add u₀ (δ • v), Lp.coeFn_smul δ v] with
        x hxu hxv hadd hsm
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hxv]
      rcases hv_bd_pt x with ⟨hxS, hbd⟩ | ⟨_, hz⟩
      · rw [abs_le] at hbd
        exact ⟨by nlinarith [hxS.1, hbd.1], by nlinarith [hxS.2, hbd.2]⟩
      · simpa [hz] using hxu
    have hu₂W : u₂ ∈ W := by
      filter_upwards [hu₀W, hv_ae, Lp.coeFn_sub u₀ (δ • v), Lp.coeFn_smul δ v] with
        x hxu hxv hsub hsm
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul, hxv]
      rcases hv_bd_pt x with ⟨hxS, hbd⟩ | ⟨_, hz⟩
      · rw [abs_le] at hbd
        exact ⟨by nlinarith [hxS.1, hbd.2, hδ], by nlinarith [hxS.2, hbd.1, hδ]⟩
      · simpa [hz] using hxu
    have hw₁F : toWeakSpace ℝ (Lp ℝ 2 ν) u₁ ∈ F := ⟨⟨u₁, hu₁W, rfl⟩, by
      change T u₁ = c
      simp [u₁, hTv, hTu₀_eq]⟩
    have hw₂F : toWeakSpace ℝ (Lp ℝ 2 ν) u₂ ∈ F := ⟨⟨u₂, hu₂W, rfl⟩, by
      change T u₂ = c
      simp [u₂, map_sub, hTv, hTu₀_eq]⟩
    have hmid : w₀ ∈ openSegment ℝ (toWeakSpace ℝ (Lp ℝ 2 ν) u₁) (toWeakSpace ℝ (Lp ℝ 2 ν) u₂) := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      apply (toWeakSpace ℝ (Lp ℝ 2 ν)).symm.injective
      change (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ = u₀
      simp only [u₁, u₂]
      module
    have heq := ((mem_extremePoints.mp hw₀_ext).2 _ hw₁F _ hw₂F hmid).1
    have hu₁_eq : u₁ = u₀ := (toWeakSpace ℝ (Lp ℝ 2 ν)).injective heq
    have hδv : δ • v = 0 := by
      have : u₀ + δ • v = u₀ + 0 := by simpa [u₁] using hu₁_eq
      exact add_left_cancel this
    exact hv_ne0 ((smul_eq_zero.mp hδv).resolve_left hδ.ne')
  let A : Set X := {x | (u₀ : X → ℝ) x = 1}
  have hA : MeasurableSet A := (Lp.stronglyMeasurable u₀).measurable (measurableSet_singleton 1)
  refine ⟨A, hA, ?_⟩
  have hind : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[ν] u₀ := by
    filter_upwards [hu₀_bin] with x hx
    by_cases hxA : x ∈ A
    · have hu1 : u₀ x = 1 := hxA
      simp [hxA, hu1]
    · have hu0 : u₀ x = 0 := hx.resolve_right hxA
      simp [hxA, hu0]
  calc ∫ x in A, h x ∂ν
      = ∫ x, A.indicator h x ∂ν := (integral_indicator hA).symm
    _ = ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x • h x ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxA : x ∈ A <;> simp [hxA]
    _ = ∫ x, u₀ x • h x ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hind] with x hx
        rw [hx]
    _ = c := hTu₀_eq

/-- **Lindenstrauss bang–bang characterization**: for a finite atomless measure $\mu$ and a Bochner
integrable function $f \in L^1(\mu, E)$ into a finite-dimensional real normed space $E$, the range
of the set integrals $\int_A f\,d\mu$ over measurable sets $A \in \Sigma$ equals the set of
integrals $\int g \cdot f\,d\mu$ over all measurable functions $g : X \to [0, 1]$. -/
theorem range_setIntegral_eq_image_Icc_of_isAtomless {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure X}
    [IsAtomless μ] [IsFiniteMeasure μ] {f : X → E} (hf : Integrable f μ) :
    (fun A ↦ ∫ x in A, f x ∂μ) '' {A | MeasurableSet A} =
      {v | ∃ g : X → ℝ, Measurable g ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
        v = ∫ x, g x • f x ∂μ} := by
  ext v
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨A.indicator (fun _ ↦ (1 : ℝ)), measurable_const.indicator hA, fun x ↦ ?_, ?_⟩
    · by_cases hx : x ∈ A <;> simp [hx]
    · rw [← integral_indicator hA]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ A <;> simp [hx]
  · rintro ⟨g, hg_meas, hg_Icc, rfl⟩
    let f' : X → E := hf.aestronglyMeasurable.mk f
    have hfm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hae : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
    have hf' : Integrable f' μ := hf.congr hae
    let w : X → ℝ := fun x ↦ 1 + ‖f' x‖
    have hw_meas : Measurable w := measurable_const.add hfm.norm.measurable
    have hw_ge1 : ∀ x, 1 ≤ w x := fun x ↦ le_add_of_nonneg_right (norm_nonneg _)
    have hw_int : Integrable w μ := (integrable_const (1 : ℝ)).add hf'.norm
    let ν : Measure X := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
    have hν_lt_top : (∫⁻ x, ENNReal.ofReal (w x) ∂μ) ≠ ∞ := by
      have heq : (fun x ↦ ENNReal.ofReal (w x)) = fun x ↦ ‖w x‖ₑ := by
        ext x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith [hw_ge1 x])]
      rw [heq]
      exact hw_int.2.ne
    have _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity hν_lt_top
    have _ : IsAtomless ν :=
      IsAtomless.of_absolutelyContinuous (withDensity_absolutelyContinuous _ _)
    let h : X → E := fun x ↦ (w x)⁻¹ • f' x
    have hh_sm : StronglyMeasurable h :=
      (measurable_inv.comp hw_meas).stronglyMeasurable.smul hfm
    have hh_bd : ∀ x, ‖h x‖ ≤ 1 := fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by linarith [hw_ge1 x]),
        inv_mul_eq_div]
      exact div_le_one_of_le₀ (by linarith [norm_nonneg (f' x)]) (by linarith [hw_ge1 x])
    obtain ⟨A, hA, hA_eq⟩ := exists_extreme_point_fiber ν hh_sm hh_bd hg_meas hg_Icc
    have hbridge : ∀ (φ : X → ℝ), ∫ x, φ x • h x ∂ν = ∫ x, φ x • f' x ∂μ := fun φ ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul (hw_meas.ennreal_ofReal)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      have hw_pos : w x ≠ 0 := by linarith [hw_ge1 x]
      dsimp only
      rw [ENNReal.toReal_ofReal (by linarith [hw_ge1 x]), smul_smul, smul_smul,
        mul_comm (w x) (φ x), mul_assoc, mul_inv_cancel₀ hw_pos, mul_one]
    have hA_bridge : ∫ x in A, h x ∂ν = ∫ x in A, f' x ∂μ := by
      calc ∫ x in A, h x ∂ν
          = ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x • h x ∂ν := by
              rw [← integral_indicator hA]
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              by_cases hx : x ∈ A <;> simp [hx]
        _ = ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x • f' x ∂μ := hbridge _
        _ = ∫ x in A, f' x ∂μ := by
              rw [← integral_indicator hA]
              refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
              by_cases hx : x ∈ A <;> simp [hx]
    refine ⟨A, hA, ?_⟩
    rw [setIntegral_congr_ae hA (hae.mono fun _ hx _ ↦ hx), ← hA_bridge, hA_eq, hbridge]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]

private lemma range_withDensityᵥ_eq_setIntegral_support {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {f : X → E} (hf : Integrable f μ) :
    let f' : X → E := hf.aestronglyMeasurable.mk f
    let μ₀ : Measure X := μ.restrict {x | f' x ≠ 0}
    (fun A ↦ μ.withDensityᵥ f A) '' {A | MeasurableSet A} =
      (fun A ↦ ∫ x in A, f' x ∂μ₀) '' {A | MeasurableSet A} := by
  intro f' μ₀
  have hfm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hS : MeasurableSet {x | f' x ≠ 0} := by
    rw [show {x | f' x ≠ 0} = ((fun x ↦ ‖f' x‖) ⁻¹' {0})ᶜ by ext x; simp]
    exact (hfm.norm.measurable isClosed_singleton.measurableSet).compl
  have heq : ∀ {A : Set X}, MeasurableSet A → μ.withDensityᵥ f A = ∫ x in A, f' x ∂μ₀ := by
    intro A hA
    rw [withDensityᵥ_apply hf hA, setIntegral_congr_ae hA (hae.mono fun _ hx _ ↦ hx),
      Measure.restrict_restrict hA]
    have hsplit : ∫ x in A, f' x ∂μ =
        (∫ x in A ∩ {x | f' x ≠ 0}, f' x ∂μ) + ∫ x in A \ {x | f' x ≠ 0}, f' x ∂μ := by
      rw [← setIntegral_union (disjoint_sdiff_right.mono_left inter_subset_right) (hA.diff hS)
        (hf.congr hae).integrableOn (hf.congr hae).integrableOn, inter_union_sdiff]
    have hzero : ∫ x in A \ {x | f' x ≠ 0}, f' x ∂μ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      simpa using hx.2
    rw [hsplit, hzero, add_zero]
  ext v
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨A, hA, (heq hA).symm.trans h⟩,
    fun ⟨A, hA, h⟩ ↦ ⟨A, hA, (heq hA).trans h⟩⟩

/-- **Lyapunov's compactness theorem**: the range of every nonatomic countably additive vector
measure taking values in a finite-dimensional real normed space is norm-compact. -/
theorem isCompact_range_of_isNonatomic {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E) [IsNonatomic G] :
    IsCompact ((fun A ↦ G A) '' {A | MeasurableSet A}) := by
  have _ : HasBoundedVariation G := hasBoundedVariation_of_finiteDimensional G
  obtain ⟨f, hf, hGeq⟩ :=
    exists_integrable_eq_withDensityᵥ_of_finiteDimensional G (μ := G.variation)
      Measure.AbsolutelyContinuous.rfl
  let f' : X → E := hf.aestronglyMeasurable.mk f
  have hfm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[G.variation] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf' : Integrable f' G.variation := hf.congr hae
  have hGeq' : G = G.variation.withDensityᵥ f' := hGeq.trans (WithDensityᵥEq.congr_ae hae)
  have _ : IsNonatomic (G.variation.withDensityᵥ f') := by rwa [← hGeq']
  let μ₀ : Measure X := G.variation.restrict {x | f' x ≠ 0}
  have _ : IsAtomless μ₀ :=
    isAtomless_restrict_support_of_isNonatomic_withDensityᵥ hfm hf'
  have hf'₀ : Integrable f' μ₀ := hf'.integrableOn
  rw [hGeq, range_withDensityᵥ_eq_setIntegral_support hf,
    range_setIntegral_eq_image_Icc_of_isAtomless hf'₀]
  let w : X → ℝ := fun x ↦ 1 + ‖f' x‖
  have hw_meas : Measurable w := measurable_const.add hfm.norm.measurable
  have hw_ge1 : ∀ x, 1 ≤ w x := fun x ↦ le_add_of_nonneg_right (norm_nonneg _)
  have hw_int : Integrable w μ₀ := (integrable_const (1 : ℝ)).add hf'₀.norm
  let ν : Measure X := μ₀.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hν_lt_top : (∫⁻ x, ENNReal.ofReal (w x) ∂μ₀) ≠ ∞ := by
    have heq : (fun x ↦ ENNReal.ofReal (w x)) = fun x ↦ ‖w x‖ₑ := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by linarith [hw_ge1 x])]
    rw [heq]
    exact hw_int.2.ne
  have _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity hν_lt_top
  let h : X → E := fun x ↦ (w x)⁻¹ • f' x
  have hh_sm : StronglyMeasurable h :=
    (measurable_inv.comp hw_meas).stronglyMeasurable.smul hfm
  have hh_bd : ∀ x, ‖h x‖ ≤ 1 := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by linarith [hw_ge1 x]),
      inv_mul_eq_div]
    exact div_le_one_of_le₀ (by linarith [norm_nonneg (f' x)]) (by linarith [hw_ge1 x])
  let T : Lp ℝ 2 ν →L[ℝ] E := weightedIntegralCLM ν hh_sm hh_bd
  let Tweak : WeakSpace ℝ (Lp ℝ 2 ν) → E := fun w ↦ T ((toWeakSpace ℝ (Lp ℝ 2 ν)).symm w)
  let K : Set (WeakSpace ℝ (Lp ℝ 2 ν)) :=
    toWeakSpace ℝ (Lp ℝ 2 ν) '' {u : Lp ℝ 2 ν | ∀ᵐ x ∂ν, u x ∈ Icc (0 : ℝ) 1}
  have hbridge : ∀ (φ : X → ℝ), ∫ x, φ x • h x ∂ν = ∫ x, φ x • f' x ∂μ₀ := fun φ ↦ by
    rw [integral_withDensity_eq_integral_toReal_smul (hw_meas.ennreal_ofReal)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hw_pos : w x ≠ 0 := by linarith [hw_ge1 x]
    dsimp only
    rw [ENNReal.toReal_ofReal (by linarith [hw_ge1 x]), smul_smul, smul_smul,
      mul_comm (w x) (φ x), mul_assoc, mul_inv_cancel₀ hw_pos, mul_one]
  have himg : {v | ∃ g : X → ℝ, Measurable g ∧ (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      v = ∫ x, g x • f' x ∂μ₀} = Tweak '' K := by
    ext v
    simp only [mem_ofPred_eq, mem_image, K]
    constructor
    · rintro ⟨g, hg_meas, hg_Icc, rfl⟩
      have hg_memLp : MemLp g 2 ν :=
        MemLp.of_bound hg_meas.aestronglyMeasurable 1
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [(hg_Icc x).1], (hg_Icc x).2⟩)
      refine ⟨toWeakSpace ℝ (Lp ℝ 2 ν) (hg_memLp.toLp g),
        ⟨hg_memLp.toLp g, ?_, rfl⟩, ?_⟩
      · filter_upwards [hg_memLp.coeFn_toLp] with x hx
        rw [hx]; exact hg_Icc x
      · simp only [Tweak, LinearEquiv.symm_apply_apply]
        change ∫ x, (hg_memLp.toLp g) x • h x ∂ν = ∫ x, g x • f' x ∂μ₀
        rw [← hbridge g]
        refine integral_congr_ae ?_
        filter_upwards [hg_memLp.coeFn_toLp] with x hx
        rw [hx]
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      let g : X → ℝ := fun x ↦ max 0 (min 1 (u x))
      have hg_meas : Measurable g :=
        measurable_const.max (measurable_const.min (Lp.stronglyMeasurable u).measurable)
      have hg_Icc : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x ↦
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have hgu : g =ᵐ[ν] u := by
        filter_upwards [hu] with x hx
        simp [g, min_eq_right hx.2, max_eq_right hx.1]
      refine ⟨g, hg_meas, hg_Icc, ?_⟩
      simp only [Tweak, LinearEquiv.symm_apply_apply]
      change ∫ x, u x • h x ∂ν = ∫ x, g x • f' x ∂μ₀
      rw [← hbridge g]
      refine integral_congr_ae ?_
      filter_upwards [hgu] with x hx
      rw [hx]
  rw [himg]
  exact (isCompact_toWeakSpace_ae_mem_Icc ν).image (continuous_comp_toWeakSpace_symm T)

/-- **Lyapunov's convexity theorem**: the range of every nonatomic countably additive vector
measure taking values in a finite-dimensional real normed space is convex. -/
theorem convex_range_of_isNonatomic {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E) [IsNonatomic G] :
    Convex ℝ ((fun A ↦ G A) '' {A | MeasurableSet A}) := by
  have _ : HasBoundedVariation G := hasBoundedVariation_of_finiteDimensional G
  obtain ⟨f, hf, hGeq⟩ :=
    exists_integrable_eq_withDensityᵥ_of_finiteDimensional G (μ := G.variation)
      Measure.AbsolutelyContinuous.rfl
  let f' : X → E := hf.aestronglyMeasurable.mk f
  have hfm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[G.variation] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf' : Integrable f' G.variation := hf.congr hae
  have hGeq' : G = G.variation.withDensityᵥ f' := hGeq.trans (WithDensityᵥEq.congr_ae hae)
  have _ : IsNonatomic (G.variation.withDensityᵥ f') := by rwa [← hGeq']
  let μ₀ : Measure X := G.variation.restrict {x | f' x ≠ 0}
  have _ : IsAtomless μ₀ :=
    isAtomless_restrict_support_of_isNonatomic_withDensityᵥ hfm hf'
  have hf'₀ : Integrable f' μ₀ := hf'.integrableOn
  rw [hGeq, range_withDensityᵥ_eq_setIntegral_support hf,
    range_setIntegral_eq_image_Icc_of_isAtomless hf'₀]
  rintro _ ⟨g₁, hg₁m, hg₁I, rfl⟩ _ ⟨g₂, hg₂m, hg₂I, rfl⟩ a b ha hb hab
  let g₃ : X → ℝ := fun x ↦ a * g₁ x + b * g₂ x
  have hg₃m : Measurable g₃ := (hg₁m.const_mul a).add (hg₂m.const_mul b)
  have hg₃I : ∀ x, g₃ x ∈ Icc (0 : ℝ) 1 := fun x ↦
    convex_Icc (0 : ℝ) 1 (hg₁I x) (hg₂I x) ha hb hab
  have hint_bdd : ∀ {g : X → ℝ}, Measurable g → (∀ x, g x ∈ Icc (0 : ℝ) 1) →
      Integrable (fun x ↦ g x • f' x) μ₀ := fun hgm hgI ↦
    hf'₀.norm.mono' (hgm.stronglyMeasurable.smul hfm).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hgI x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hgI x).2)
  refine ⟨g₃, hg₃m, hg₃I, ?_⟩
  simp only [g₃]
  have hsplit : (fun x ↦ (a * g₁ x + b * g₂ x) • f' x) =
      fun x ↦ a • (g₁ x • f' x) + b • (g₂ x • f' x) := by
    ext x; rw [add_smul, smul_smul, smul_smul]
  have ha_int : Integrable (fun x ↦ a • (g₁ x • f' x)) μ₀ := (hint_bdd hg₁m hg₁I).smul a
  have hb_int : Integrable (fun x ↦ b • (g₂ x • f' x)) μ₀ := (hint_bdd hg₂m hg₂I).smul b
  rw [hsplit, integral_add ha_int hb_int, integral_smul, integral_smul]

end LindenstraussRange

section SymmetryCompactnessAndHalmosChain

/-- **Range complement symmetry**: for any countably additive vector measure $G : \Sigma \to E$
into a Hausdorff topological additive group, the range $G(\Sigma)$ is invariant under
$x \mapsto G(X) - x$. -/
theorem sub_mem_range_of_mem_range {X E : Type*} [MeasurableSpace X] [AddCommGroup E]
    [TopologicalSpace E] [T2Space E] {G : VectorMeasure X E} {x : E}
    (hx : x ∈ (fun A ↦ G A) '' {A | MeasurableSet A}) :
    G Set.univ - x ∈ (fun A ↦ G A) '' {A | MeasurableSet A} := by
  rcases hx with ⟨A, hA, rfl⟩
  exact ⟨Aᶜ, hA.compl, of_compl hA⟩

/-- **Unconditional compactness of finite-dimensional ranges**: for every countably additive vector
measure $G : \Sigma \to E$ into a finite-dimensional real normed space (even with atoms), the range
$G(\Sigma)$ is norm-compact. -/
theorem isCompact_range_of_finiteDimensional {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E) :
    IsCompact ((fun A ↦ G A) '' {A | MeasurableSet A}) := by
  classical
  have _ : HasBoundedVariation G := hasBoundedVariation_of_finiteDimensional G
  let U : Set X := G.variation.purelyAtomicSupport
  have hU : MeasurableSet U := Measure.measurableSet_purelyAtomicSupport G.variation
  let R_atom : Set E := (fun A ↦ G.restrict U A) '' {A | MeasurableSet A}
  let R_nonatom : Set E := (fun A ↦ G.restrict Uᶜ A) '' {A | MeasurableSet A}
  have hdecomp : (fun A ↦ G A) '' {A | MeasurableSet A} =
      (fun p : E × E ↦ p.1 + p.2) '' (R_atom ×ˢ R_nonatom) := by
    ext v
    simp only [mem_image, mem_ofPred_eq, mem_prod, Prod.exists, R_atom, R_nonatom]
    constructor
    · rintro ⟨A, hA, rfl⟩
      refine ⟨G (A ∩ U), G (A ∩ Uᶜ),
        ⟨⟨A, hA, G.restrict_apply hU hA⟩, ⟨A, hA, G.restrict_apply hU.compl hA⟩⟩, ?_⟩
      rw [← of_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
        (hA.inter hU) (hA.inter hU.compl), ← inter_union_distrib_left, union_compl_self,
        inter_univ]
    · rintro ⟨_, _, ⟨⟨A₁, hA₁, rfl⟩, ⟨A₂, hA₂, rfl⟩⟩, rfl⟩
      let A : Set X := (A₁ ∩ U) ∪ (A₂ ∩ Uᶜ)
      have hA : MeasurableSet A := (hA₁.inter hU).union (hA₂.inter hU.compl)
      have hdisj : Disjoint (A₁ ∩ U) (A₂ ∩ Uᶜ) :=
        disjoint_compl_right.mono inter_subset_right inter_subset_right
      refine ⟨A, hA, ?_⟩
      rw [G.restrict_apply hU hA₁, G.restrict_apply hU.compl hA₂, ← of_union hdisj
        (hA₁.inter hU) (hA₂.inter hU.compl)]
  have hnonatom_isNonatomic : IsNonatomic (G.restrict Uᶜ) := by
    have hvar : (G.restrict Uᶜ).variation = G.variation.atomlessPart := by
      rw [variation_restrict hU.compl, Measure.atomlessPart_def]
    have _ : IsFiniteMeasure G.variation.atomlessPart := by
      rw [Measure.atomlessPart_def]; infer_instance
    have _ : IsFiniteMeasure (G.restrict Uᶜ).variation := by
      rw [hvar]; infer_instance
    obtain ⟨f, hf, hGeq⟩ :=
      exists_integrable_eq_withDensityᵥ_of_finiteDimensional (G.restrict Uᶜ)
        (μ := (G.restrict Uᶜ).variation) Measure.AbsolutelyContinuous.rfl
    rw [hGeq, hvar]
    rw [hvar] at hf
    exact IsAtomless.isNonatomic_withDensityᵥ hf
  have hR_nonatom : IsCompact R_nonatom := isCompact_range_of_isNonatomic (G.restrict Uᶜ)
  obtain ⟨B, hB_disj, hB_atom, hU_eq⟩ := Measure.exists_seq_atoms_purelyAtomicSupport G.variation
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦
    (hB_atom n).elim (fun h0 ↦ h0 ▸ MeasurableSet.empty) fun h ↦
      ((Measure.isAtom_iff _ _).mp h.1).1
  have hsum_norm : Summable (fun n ↦ ‖G (B n)‖) := by
    refine summable_of_sum_range_norm_le (c := G.variation.real Set.univ) fun N ↦ ?_
    have hle_enn : ENNReal.ofReal (∑ n ∈ Finset.range N, ‖‖G (B n)‖‖) ≤ G.variation Set.univ := by
      calc ENNReal.ofReal (∑ n ∈ Finset.range N, ‖‖G (B n)‖‖)
          = ENNReal.ofReal (∑ n ∈ Finset.range N, ‖G (B n)‖) :=
            congr_arg ENNReal.ofReal
              (Finset.sum_congr rfl fun n _ ↦ Real.norm_of_nonneg (norm_nonneg (G (B n))))
        _ = ∑ n ∈ Finset.range N, ENNReal.ofReal ‖G (B n)‖ :=
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
        _ = ∑ n ∈ Finset.range N, ‖G (B n)‖ₑ := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_; exact ofReal_norm (G (B n))
        _ ≤ ∑ n ∈ Finset.range N, G.variation (B n) :=
            Finset.sum_le_sum fun n _ ↦ eNorm_measure_le_variation G (B n)
        _ = G.variation (⋃ n ∈ Finset.range N, B n) :=
            (measure_biUnion_finset (fun i _ j _ hij ↦ hB_disj hij) fun n _ ↦ hBm n).symm
        _ ≤ G.variation Set.univ := measure_mono (subset_univ _)
    have hfin := measure_ne_top G.variation Set.univ
    rw [← ENNReal.ofReal_toReal hfin] at hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn
  let Φ : (ℕ → Bool) → E := fun c ↦ ∑' n, if c n then G (B n) else 0
  have hΦ_cont : Continuous Φ := by
    refine continuous_tsum (fun n ↦ ?_) hsum_norm fun n c ↦ by
      cases c n <;> simp
    have hbool : Continuous (fun b : Bool ↦ if b then G (B n) else 0) :=
      continuous_of_discreteTopology
    exact hbool.comp (continuous_apply n)
  have hR_atom_eq : R_atom = Φ '' Set.univ := by
    ext v
    simp only [R_atom, mem_image, mem_ofPred_eq, mem_univ, true_and]
    constructor
    · rintro ⟨A, hA, rfl⟩
      let c : ℕ → Bool := fun n ↦ decide (G.variation (A ∩ B n) ≠ 0)
      refine ⟨c, ?_⟩
      have hterm : ∀ n : ℕ, G (A ∩ B n) = if c n then G (B n) else 0 := fun n ↦ by
        rcases hB_atom n with h0 | ⟨hatom, hBfin⟩
        · have hc : c n = false := decide_eq_false (by simp [h0])
          rw [hc]
          simp [h0]
        · have hat := ((Measure.isAtom_iff _ _).mp hatom).2.2 _ inter_subset_right
            (hA.inter (hBm n))
          rcases hat with hvar0 | hvar_eq
          · have hc : c n = false := decide_eq_false (not_not.mpr hvar0)
            rw [hc]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← eNorm_eq_zero]
            exact le_antisymm ((eNorm_measure_le_variation G _).trans_eq hvar0) zero_le
          · by_cases hB0 : G.variation (B n) = 0
            · have hc : c n = false := decide_eq_false (not_not.mpr (hvar_eq.trans hB0))
              rw [hc]
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← eNorm_eq_zero]
              exact le_antisymm ((eNorm_measure_le_variation G _).trans_eq (hvar_eq.trans hB0))
                zero_le
            · have hc : c n = true := decide_eq_true (by rwa [hvar_eq])
              rw [hc]
              simp only [↓reduceIte]
              have hdiff0 : G.variation (B n \ (A ∩ B n)) = 0 := by
                rw [measure_sdiff inter_subset_right (hA.inter (hBm n)).nullMeasurableSet
                  (hvar_eq ▸ hBfin.ne), hvar_eq, tsub_self]
              have hGdiff0 : G (B n \ (A ∩ B n)) = 0 := by
                rw [← eNorm_eq_zero]
                exact le_antisymm ((eNorm_measure_le_variation G _).trans_eq hdiff0) zero_le
              have hadd := of_add_of_sdiff (v := G) (hA.inter (hBm n)) (hBm n) inter_subset_right
              rw [hGdiff0, add_zero] at hadd
              exact hadd
      rw [G.restrict_apply hU hA]
      dsimp only [U]
      rw [hU_eq, inter_iUnion]
      rw [of_disjoint_iUnion (fun n ↦ hA.inter (hBm n))
        (hB_disj.mono fun _ _ h ↦ h.mono inter_subset_right inter_subset_right)]
      exact (tsum_congr hterm).symm
    · rintro ⟨c, rfl⟩
      let A : Set X := ⋃ n, if c n then B n else ∅
      have hAm : MeasurableSet A := MeasurableSet.iUnion fun n ↦ by
        cases c n <;> simp [hBm n]
      have hAU : A ⊆ U := iUnion_subset fun n ↦ by
        cases c n
        · simp
        · change B n ⊆ G.variation.purelyAtomicSupport
          rw [hU_eq]
          exact subset_iUnion B n
      have hsub_B : ∀ k, (if c k then B k else ∅) ⊆ B k := fun k ↦ by cases c k <;> simp
      have hdisjA : Pairwise (Disjoint on fun n ↦ if c n then B n else ∅) :=
        fun _ _ hmn ↦ (hB_disj hmn).mono (hsub_B _) (hsub_B _)
      have hAm_piece : ∀ n, MeasurableSet (if c n then B n else ∅) := fun n ↦ by
        cases c n <;> simp [hBm n]
      refine ⟨A, hAm, ?_⟩
      rw [G.restrict_apply hU hAm, inter_eq_left.mpr hAU]
      rw [of_disjoint_iUnion hAm_piece hdisjA]
      refine tsum_congr fun n ↦ ?_
      cases c n <;> simp
  have hR_atom : IsCompact R_atom := by
    rw [hR_atom_eq]
    exact isCompact_univ.image hΦ_cont
  rw [hdecomp]
  exact (hR_atom.prod hR_nonatom).image continuous_add

private lemma exists_subset_half_of_isNonatomic {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E)
    [IsNonatomic G] {S : Set X} (hS : MeasurableSet S) :
    ∃ B, MeasurableSet B ∧ B ⊆ S ∧ G B = (1 / 2 : ℝ) • G S := by
  have _ : IsNonatomic (G.restrict S) := IsNonatomic.restrict hS
  have hconv := convex_range_of_isNonatomic (G.restrict S)
  have h0 : (0 : E) ∈ (fun C ↦ G.restrict S C) '' {C | MeasurableSet C} :=
    ⟨∅, MeasurableSet.empty, by simp⟩
  have h1 : G S ∈ (fun C ↦ G.restrict S C) '' {C | MeasurableSet C} :=
    ⟨S, hS, by simp [G.restrict_apply hS hS]⟩
  obtain ⟨C, hC, hCeq⟩ :=
    hconv h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_zero, zero_add] at hCeq
  refine ⟨C ∩ S, hC.inter hS, inter_subset_right, ?_⟩
  rw [← G.restrict_apply hS hC]
  exact hCeq

private structure DyadicPartition {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : VectorMeasure X E) (A : Set X) (n : ℕ) where
  parts : ℕ → Set X
  meas : ∀ k, MeasurableSet (parts k)
  sub : ∀ k, parts k ⊆ A
  zero_ge : ∀ k, 2 ^ n ≤ k → parts k = ∅
  disj : Pairwise (Disjoint on parts)
  cover : (⋃ k ∈ Finset.range (2 ^ n), parts k) = A
  val : ∀ k < 2 ^ n, G (parts k) = ((1 / 2 : ℝ) ^ n) • G A

private noncomputable def dyadicPartitionSucc {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E)
    [IsNonatomic G] {A : Set X} {n : ℕ} (P : DyadicPartition G A n) :
    { Q : DyadicPartition G A (n + 1) //
      ∀ k, P.parts k = Q.parts (2 * k) ∪ Q.parts (2 * k + 1) } := by
  let hsplit := fun k ↦ exists_subset_half_of_isNonatomic G (P.meas k)
  let B₀ : ℕ → Set X := fun k ↦ Classical.choose (hsplit k)
  have hB₀ : ∀ k, MeasurableSet (B₀ k) ∧ B₀ k ⊆ P.parts k ∧
      G (B₀ k) = (1 / 2 : ℝ) • G (P.parts k) :=
    fun k ↦ Classical.choose_spec (hsplit k)
  let B₁ : ℕ → Set X := fun k ↦ P.parts k \ B₀ k
  let q : ℕ → Set X := fun m ↦ if m % 2 = 0 then B₀ (m / 2) else B₁ (m / 2)
  have hq_link : ∀ k, P.parts k = q (2 * k) ∪ q (2 * k + 1) := fun k ↦ by
    have heven : (2 * k) % 2 = 0 := by omega
    have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [q, heven, ↓reduceIte, Nat.mul_div_right k two_pos, hodd, B₁]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    exact (union_sdiff_cancel (hB₀ k).2.1).symm
  have hq_meas : ∀ m, MeasurableSet (q m) := fun m ↦ by
    by_cases hm : m % 2 = 0
    · simp only [q, hm, ↓reduceIte]; exact (hB₀ (m / 2)).1
    · simp only [q, hm, ↓reduceIte, B₁]; exact (P.meas (m / 2)).diff (hB₀ (m / 2)).1
  have hq_sub_P : ∀ m, q m ⊆ P.parts (m / 2) := fun m ↦ by
    by_cases hm : m % 2 = 0
    · simp only [q, hm, ↓reduceIte]; exact (hB₀ (m / 2)).2.1
    · simp only [q, hm, ↓reduceIte, B₁]; exact sdiff_subset
  have hq_sub : ∀ m, q m ⊆ A := fun m ↦ (hq_sub_P m).trans (P.sub (m / 2))
  have hq_zero : ∀ m, 2 ^ (n + 1) ≤ m → q m = ∅ := fun m hm ↦ by
    have hdiv : 2 ^ n ≤ m / 2 := by rw [pow_succ'] at hm; omega
    exact subset_empty_iff.mp ((hq_sub_P m).trans (P.zero_ge (m / 2) hdiv).subset)
  have hq_disj : Pairwise (Disjoint on q) := fun m₁ m₂ hm ↦ by
    rcases eq_or_ne (m₁ / 2) (m₂ / 2) with hdiv | hdiv
    · have hmod : m₁ % 2 ≠ m₂ % 2 := by omega
      by_cases hm₁ : m₁ % 2 = 0
      · have hm₂ : m₂ % 2 ≠ 0 := hm₁ ▸ hmod.symm
        change Disjoint (q m₁) (q m₂)
        simp only [q, hm₁, ↓reduceIte, hm₂, B₁, hdiv]
        exact disjoint_sdiff_self_right
      · have hm₂ : m₂ % 2 = 0 := by omega
        change Disjoint (q m₁) (q m₂)
        simp only [q, hm₁, ↓reduceIte, hm₂, B₁, hdiv]
        exact disjoint_sdiff_self_left
    · exact (P.disj hdiv).mono (hq_sub_P m₁) (hq_sub_P m₂)
  have hq_cov_aux : ∀ m : ℕ,
      (⋃ j ∈ Finset.range (2 * m), q j) = ⋃ k ∈ Finset.range m, P.parts k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [mul_add, mul_one, Finset.range_add_one, Finset.range_add_one,
        Finset.set_biUnion_insert, Finset.set_biUnion_insert, Finset.range_add_one,
        Finset.set_biUnion_insert, ih, hq_link m]
      ext x
      simp only [mem_union]
      tauto
  have hq_cov : (⋃ m ∈ Finset.range (2 ^ (n + 1)), q m) = A := by
    rw [pow_succ', hq_cov_aux (2 ^ n), P.cover]
  have hq_val : ∀ m < 2 ^ (n + 1), G (q m) = ((1 / 2 : ℝ) ^ (n + 1)) • G A := fun m hm ↦ by
    have hdiv_lt : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
    by_cases hmod : m % 2 = 0
    · simp only [q, hmod, ↓reduceIte]
      rw [(hB₀ (m / 2)).2.2, P.val (m / 2) hdiv_lt, smul_smul, pow_succ']
    · simp only [q, hmod, ↓reduceIte, B₁]
      rw [of_sdiff (hB₀ (m / 2)).1 (P.meas (m / 2)) (hB₀ (m / 2)).2.1,
        (hB₀ (m / 2)).2.2, P.val (m / 2) hdiv_lt]
      rw [pow_succ', mul_smul]
      module
  exact ⟨⟨q, hq_meas, hq_sub, hq_zero, hq_disj, hq_cov, hq_val⟩, hq_link⟩

private noncomputable def dyadicChain {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E) [IsNonatomic G]
    {A : Set X} (hA : MeasurableSet A) : (n : ℕ) → DyadicPartition G A n
  | 0 =>
    { parts := fun k ↦ if k = 0 then A else ∅
      meas := fun k ↦ by by_cases hk : k = 0 <;> simp [hk, hA]
      sub := fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
      zero_ge := fun k hk ↦ by simp only [pow_zero] at hk; simp [Nat.ne_of_gt hk]
      disj := fun m n hmn ↦ by
        change Disjoint (if m = 0 then A else ∅) (if n = 0 then A else ∅)
        by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn] at hmn ⊢
      cover := by simp
      val := fun k hk ↦ by simp only [pow_zero, Nat.lt_one_iff] at hk; simp [hk] }
  | n + 1 => (dyadicPartitionSucc G (dyadicChain G hA n)).1

private lemma dyadicChain_link {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E) [IsNonatomic G]
    {A : Set X} (hA : MeasurableSet A) (n k : ℕ) :
    (dyadicChain G hA n).parts k =
      (dyadicChain G hA (n + 1)).parts (2 * k) ∪ (dyadicChain G hA (n + 1)).parts (2 * k + 1) :=
  (dyadicPartitionSucc G (dyadicChain G hA n)).2 k

private lemma dyadicChain_prefix_succ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E) [IsNonatomic G]
    {A : Set X} (hA : MeasurableSet A) (n m : ℕ) :
    (⋃ k ∈ Finset.range m, (dyadicChain G hA n).parts k) =
      ⋃ j ∈ Finset.range (2 * m), (dyadicChain G hA (n + 1)).parts j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [Finset.range_add_one, Finset.set_biUnion_insert, h2, Finset.range_add_one,
      Finset.set_biUnion_insert, Finset.range_add_one, Finset.set_biUnion_insert, ih,
      dyadicChain_link G hA n m]
    ext x
    simp only [mem_union]
    tauto

/-- **Halmos's monotone range chain theorem**: if $G : \Sigma \to E$ is a nonatomic countably
additive vector measure into a finite-dimensional real normed space and $A \in \Sigma$, then there
exists a monotone family $t \mapsto \varphi(t) \subseteq A$ ($t \in [0, 1]$) of measurable sets
with $\varphi(0) = \emptyset$, $\varphi(1) = A$, and $G(\varphi(t)) = t \cdot G(A)$ for every
$t \in [0, 1]$. -/
theorem exists_monotone_range_chain_of_isNonatomic {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : VectorMeasure X E)
    [IsNonatomic G] {A : Set X} (hA : MeasurableSet A) :
    ∃ φ : ℝ → Set X, φ 0 = ∅ ∧ φ 1 = A ∧
      (∀ ⦃t⦄, t ∈ Set.Icc (0 : ℝ) 1 → MeasurableSet (φ t) ∧ φ t ⊆ A ∧ G (φ t) = t • G A) ∧
      ∀ ⦃a b⦄, 0 ≤ a → a < b → b ≤ 1 → φ a ⊆ φ b := by
  let P := dyadicChain G hA
  let ψ : ℕ → ℕ → Set X := fun n m ↦ ⋃ k ∈ Finset.range m, (P n).parts k
  have hψ_meas : ∀ n m, MeasurableSet (ψ n m) := fun n m ↦
    Finset.measurableSet_biUnion _ fun k _ ↦ (P n).meas k
  have hψ_sub : ∀ n m, ψ n m ⊆ A := fun n m ↦
    iUnion₂_subset fun k _ ↦ (P n).sub k
  have hψ_mono : ∀ n, Monotone (ψ n) := fun n m₁ m₂ hm ↦
    biUnion_subset_biUnion_left (Finset.range_mono hm)
  let φ : ℝ → Set X := fun t ↦ ⋃ n : ℕ, ψ n (Nat.floor (t * (2 : ℝ) ^ n))
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · simp [φ, ψ]
  · have h1 : ∀ n : ℕ, ψ n (Nat.floor ((2 : ℝ) ^ n)) = A := fun n ↦ by
      have hfl : Nat.floor ((2 : ℝ) ^ n) = 2 ^ n := by
        rw [show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
      rw [hfl]
      exact (P n).cover
    simp [φ, h1, iUnion_const]
  · intro t ht
    have hchain_mono : Monotone (fun n ↦ ψ n (Nat.floor (t * (2 : ℝ) ^ n))) :=
      monotone_nat_of_le_succ fun n ↦ by
        change ψ n ⌊t * (2 : ℝ) ^ n⌋₊ ⊆ ψ (n + 1) ⌊t * (2 : ℝ) ^ (n + 1)⌋₊
        have hstep : ψ n ⌊t * (2 : ℝ) ^ n⌋₊ = ψ (n + 1) (2 * ⌊t * (2 : ℝ) ^ n⌋₊) :=
          dyadicChain_prefix_succ G hA n ⌊t * (2 : ℝ) ^ n⌋₊
        rw [hstep]
        refine hψ_mono (n + 1) (Nat.le_floor ?_)
        have hfl_le : (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) ≤ t * (2 : ℝ) ^ n :=
          Nat.floor_le (mul_nonneg ht.1 (by positivity))
        calc ((2 * Nat.floor (t * (2 : ℝ) ^ n) : ℕ) : ℝ)
            = 2 * (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) := by push_cast; ring
          _ ≤ 2 * (t * (2 : ℝ) ^ n) := by gcongr
          _ = t * (2 : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
    refine ⟨MeasurableSet.iUnion fun n ↦ hψ_meas n _, iUnion_subset fun n ↦ hψ_sub n _, ?_⟩
    have htend_G : Tendsto (fun n ↦ G (ψ n (Nat.floor (t * (2 : ℝ) ^ n)))) atTop (𝓝 (G (φ t))) :=
      tendsto_vectorMeasure_iUnion_atTop_nat hchain_mono fun n ↦ hψ_meas n _
    have hG_eval : ∀ n : ℕ,
        G (ψ n (Nat.floor (t * (2 : ℝ) ^ n))) =
          ((Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n) • G A := fun n ↦ by
      have hm_le : Nat.floor (t * (2 : ℝ) ^ n) ≤ 2 ^ n := by
        calc Nat.floor (t * (2 : ℝ) ^ n)
            ≤ Nat.floor ((2 : ℝ) ^ n) :=
              Nat.floor_mono (mul_le_of_le_one_left (by positivity) ht.2)
          _ = 2 ^ n := by
              rw [show (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
      rw [of_biUnion_finset (fun i _ j _ hij ↦ (P n).disj hij) fun k _ ↦ (P n).meas k]
      have hsum_val :
          ∑ k ∈ Finset.range (Nat.floor (t * (2 : ℝ) ^ n)), G ((P n).parts k) =
            ∑ _k ∈ Finset.range (Nat.floor (t * (2 : ℝ) ^ n)), ((1 / 2 : ℝ) ^ n) • G A :=
        Finset.sum_congr rfl fun k hk ↦
          (P n).val k (lt_of_lt_of_le (Finset.mem_range.mp hk) hm_le)
      rw [hsum_val, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        one_div, inv_pow, ← div_eq_mul_inv]
    have htend_coef :
        Tendsto (fun n : ℕ ↦ (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 t) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlo : Tendsto (fun n : ℕ ↦ t - (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_)
        fun n ↦ ?_
      · have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have hlt : t * (2 : ℝ) ^ n < (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hdiv : t < (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n := by
          rw [one_div, inv_pow, ← one_div, ← add_div, lt_div_iff₀ h2p]
          exact hlt
        linarith
      · have h2p : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [div_le_iff₀ h2p]
        exact Nat.floor_le (mul_nonneg ht.1 h2p.le)
    have htend_smul :
        Tendsto (fun n ↦ ((Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n) • G A)
          atTop (𝓝 (t • G A)) :=
      htend_coef.smul tendsto_const_nhds
    exact tendsto_nhds_unique htend_G (htend_smul.congr fun n ↦ (hG_eval n).symm)
  · intro a b ha hab _
    refine iUnion_mono fun n ↦ hψ_mono n (Nat.floor_mono ?_)
    exact mul_le_mul_of_nonneg_right hab.le (by positivity)

end SymmetryCompactnessAndHalmosChain

section NonVacuityAndSharpness

private noncomputable def planarLebesgueMeasure : VectorMeasure ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ((volume : Measure ℝ).restrict (Icc 0 1)).withDensityᵥ
    (fun t ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private lemma integrable_planarLebesgue :
    Integrable (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((volume : Measure ℝ).restrict (Icc 0 1)) := by
  have _ : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine (integrable_const _).add ?_
  have hcont : Continuous (fun t : ℝ ↦ t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) :=
    continuous_id.smul continuous_const
  exact hcont.integrableOn_Icc

/-- Non-vacuity witness in $\mathbb{R}^2$: the indefinite integral of $t \mapsto (1, t)$ against
Lebesgue measure on $[0, 1]$ is a nonzero nonatomic vector measure into `EuclideanSpace ℝ (Fin 2)`
whose range is compact and convex. -/
theorem exists_isNonatomic_compact_convex_range_euclidean :
    ∃ G : VectorMeasure ℝ (EuclideanSpace ℝ (Fin 2)), IsNonatomic G ∧ G Set.univ ≠ 0 ∧
      IsCompact ((fun A ↦ G A) '' {A | MeasurableSet A}) ∧
      Convex ℝ ((fun A ↦ G A) '' {A | MeasurableSet A}) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc 0 1)
  have _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have _ : IsAtomless μ := IsAtomless.restrict measurableSet_Icc
  have _ : IsNonatomic planarLebesgueMeasure :=
    IsAtomless.isNonatomic_withDensityᵥ integrable_planarLebesgue
  refine ⟨planarLebesgueMeasure, inferInstance, ?_,
    isCompact_range_of_isNonatomic planarLebesgueMeasure,
    convex_range_of_isNonatomic planarLebesgueMeasure⟩
  intro h0
  have h0_eval : (planarLebesgueMeasure Set.univ) 0 = 0 := by simp [h0]
  have happly : planarLebesgueMeasure Set.univ =
      ∫ t in Icc (0 : ℝ) 1,
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [planarLebesgueMeasure, withDensityᵥ_apply integrable_planarLebesgue MeasurableSet.univ,
      Measure.restrict_univ]
  have hproj0 : (planarLebesgueMeasure Set.univ) 0 = 1 := by
    let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hint : Integrable (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) μ := integrable_planarLebesgue
    have hp := (ContinuousLinearMap.integral_comp_comm p₀ hint).symm
    change p₀ (∫ t in Icc (0 : ℝ) 1,
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      ∫ t in Icc (0 : ℝ) 1, p₀ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) at hp
    rw [← happly] at hp
    change (planarLebesgueMeasure Set.univ) 0 = ∫ t in Icc (0 : ℝ) 1,
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 at hp
    rw [hp]
    have hfun : (fun t : ℝ ↦ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0) = fun _ ↦ (1 : ℝ) := by
      ext t
      simp [EuclideanSpace.single]
    rw [hfun, setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  linarith

/-- Sharpness witness: the $\mathbb{R}^2$-valued Dirac measure
`dirac (0 : ℝ) (EuclideanSpace.single 0 1)` is not nonatomic. -/
theorem not_isNonatomic_dirac_euclidean :
    ¬ IsNonatomic (dirac (0 : ℝ) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) := by
  let v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let G := dirac (0 : ℝ) v
  intro _
  have hv0 : v ≠ 0 := by
    intro hv
    have h0 : v 0 = 0 := by simp [hv]
    simp [v] at h0
  have hne : G Set.univ ≠ 0 := by
    rw [dirac_apply_of_mem MeasurableSet.univ (mem_univ (0 : ℝ))]
    exact hv0
  obtain ⟨B, hBm, _, hB1, hB2⟩ := IsNonatomic.exists_split MeasurableSet.univ hne
  by_cases h0 : (0 : ℝ) ∈ B
  · exact hB2 (dirac_apply_of_notMem fun hmem ↦ hmem.2 h0)
  · exact hB1 (dirac_apply_of_notMem h0)

/-- Sharpness witness: nonatomicity cannot be omitted from Lyapunov's convexity theorem, as the
Dirac measure `dirac (0 : ℝ) (EuclideanSpace.single 0 1)` has compact range `{0, e₀}` that fails
to be convex. -/
theorem not_convex_range_dirac_euclidean :
    let G := dirac (0 : ℝ) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    IsCompact ((fun A ↦ G A) '' {A | MeasurableSet A}) ∧
      ¬ Convex ℝ ((fun A ↦ G A) '' {A | MeasurableSet A}) := by
  let v := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let G := dirac (0 : ℝ) v
  refine ⟨isCompact_range_of_finiteDimensional G, fun hconv ↦ ?_⟩
  have hrange : (fun A ↦ G A) '' {A | MeasurableSet A} =
      ({0, v} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨A, hA, rfl⟩
      by_cases h0 : (0 : ℝ) ∈ A
      · exact Or.inr (dirac_apply_of_mem (x := (0 : ℝ)) (v := v) hA h0)
      · exact Or.inl (dirac_apply_of_notMem (x := (0 : ℝ)) (v := v) h0)
    · rintro (rfl | rfl)
      · exact ⟨∅, MeasurableSet.empty, by simp [G]⟩
      · exact ⟨Set.univ, MeasurableSet.univ,
          dirac_apply_of_mem MeasurableSet.univ (mem_univ (0 : ℝ))⟩
  rw [hrange] at hconv
  have hmem := hconv (by simp : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ({0, v} : Set _))
    (by simp : v ∈ ({0, v} : Set _)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_zero, zero_add, mem_insert_iff, mem_singleton_iff] at hmem
  have hv0 : (v 0 : ℝ) = 1 := by simp [v]
  rcases hmem with h0 | h1
  · have hcoord : ((1 / 2 : ℝ) • v) 0 = 0 := by rw [h0]; simp
    simp [hv0] at hcoord
  · have hcoord : ((1 / 2 : ℝ) • v) 0 = v 0 := by rw [h1]
    simp [hv0] at hcoord

end NonVacuityAndSharpness

end MeasureTheory.VectorMeasure
