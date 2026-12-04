module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Concentration.BoundedLil
import PaperLib.Probability.Concentration.HartmanWintnerLower
import PaperLib.Probability.Concentration.HartmanWintnerUpper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi

/-!
# Hartman–Wintner Law of the Iterated Logarithm (under standard Lean axioms)

This module proves the full Hartman–Wintner law of the iterated logarithm (1941) for
independent identically distributed centered real-valued random variables with finite second
moment, entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Unbounded `L^2` lower bound**: fixed-level truncation at level `M`, dominated convergence
   for the truncated and remainder variances, the bounded lower LIL
   (`PaperLib.Probability.Concentration.HartmanWintnerLower`) on the truncated part,
   and the upper Hartman–Wintner LIL (`PaperLib.Probability.Concentration.HartmanWintnerUpper`)
   on the remainder.
2. **Exact `Filter.limsup` Hartman–Wintner LIL**: combining the upper and lower bounds along a
   countable sequence `ε_m = 1 / (m + 1)` to prove exact almost-sure `Filter.limsup` identities
   for both `S_n / √(2 n log log n)` and `|S_n / √(2 n log log n)|`.
3. **Nontrivial positive and sharpness witnesses**: i.i.d. symmetric Rademacher variables
   achieving `limsup = 1` with `√(2 n log log n)` and `limsup = √2 ≠ 1` with `√(n log log n)`.

## Main declarations

- `ProbabilityTheory.iIndepFun.ae_frequently_ge_sum_range_of_memLp_two`:
  sharp frequent lower LIL bound for i.i.d. centered `L^2` sequences.
- `ProbabilityTheory.iIndepFun.ae_limsup_sum_range_div_sqrt_two_mul_log_log_eq`:
  exact almost-sure `Filter.limsup` of `S_n / √(2 n log log n)` equals `√(E[X_0^2])`.
- `ProbabilityTheory.iIndepFun.ae_limsup_abs_sum_range_div_sqrt_two_mul_log_log_eq`:
  exact almost-sure `Filter.limsup` of `|S_n / √(2 n log log n)|` equals `√(E[X_0^2])`.
- `ProbabilityTheory.ae_limsup_sum_range_rademacher_eq_one`,
  `ProbabilityTheory.ae_limsup_abs_sum_range_rademacher_eq_one`,
  `ProbabilityTheory.ae_limsup_sum_range_div_sqrt_mul_log_log_rademacher_eq_sqrt_two`,
  `ProbabilityTheory.exists_nontrivial_hartman_wintner_lil_witness`:
  positive Rademacher witnesses and sharpness of the `√2` constant.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Unbounded `L^2` lower bound and full Hartman–Wintner LIL -/

section FullLIL

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Lower Hartman–Wintner law of the iterated logarithm**: for i.i.d. centered real-valued
random variables `(X i)` with finite second moment (`MemLp (X 0) 2 μ`), for every `ε > 0`,
almost surely frequently
`(1 - ε) * √(E[X_0^2]) * √(2 * n * log (log n)) ≤ ∑ i ∈ Finset.range n, X i ω`. -/
theorem ae_frequently_ge_sum_range_of_memLp_two
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmem : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop,
      (1 - ε) * Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) *
        Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
          ∑ i ∈ Finset.range n, X i ω := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let v : ℝ := ∫ ω', X 0 ω' ^ 2 ∂μ
  have hv_nn : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hmem_all : ∀ i, MemLp (X i) 2 μ := fun i ↦ (hident i).memLp_iff.mpr hmem
    have h0 : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 := fun i ↦ by
      have hid := ((hident i).comp (measurable_id.pow_const 2)).integral_eq
      simp only [Function.comp_apply, id_eq] at hid
      have hsq : ∫ ω, X i ω ^ 2 ∂μ = 0 := hid.trans hv0.symm
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hmem_all i).integrable_sq).1 hsq
      filter_upwards [hae] with ω hω
      simpa using hω
    filter_upwards [ae_all_iff.mpr h0] with ω hω
    exact Filter.Frequently.of_forall fun n ↦ by
      rw [show ∫ ω', X 0 ω' ^ 2 ∂μ = 0 from hv0.symm, Real.sqrt_zero, mul_zero, zero_mul,
        Finset.sum_eq_zero fun i _ ↦ hω i]
  -- Replace X i with measurable version X' i =ᵐ X i
  let X' : ℕ → Ω → ℝ := fun i ↦ (hident i).aemeasurable_fst.mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hident i).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ i, X i =ᵐ[μ] X' i := fun i ↦ (hident i).aemeasurable_fst.ae_eq_mk
  have hind' : iIndepFun X' μ := hind.congr hX'_ae
  have hident' : ∀ i, IdentDistrib (X' i) (X' 0) μ μ := fun i ↦
    ((IdentDistrib.of_ae_eq (hident i).aemeasurable_fst (hX'_ae i)).symm.trans (hident i)).trans
      (IdentDistrib.of_ae_eq (hident 0).aemeasurable_fst (hX'_ae 0))
  have hmem' : MemLp (X' 0) 2 μ := hmem.ae_eq (hX'_ae 0)
  have hmean' : ∫ ω, X' 0 ω ∂μ = 0 := (integral_congr_ae (hX'_ae 0)).symm.trans hmean
  have hv_eq' : ∫ ω, X' 0 ω ^ 2 ∂μ = v :=
    (integral_congr_ae ((hX'_ae 0).mono fun ω hω ↦ by rw [hω])).symm
  -- Fixed truncation at level M : ℕ, letting M → ∞ by DCT
  let fU : ℕ → ℝ → ℝ := fun M x ↦ if |x| ≤ (M : ℝ) then x else 0
  let fR : ℕ → ℝ → ℝ := fun M x ↦ if (M : ℝ) < |x| then x else 0
  have hfU_meas : ∀ M, Measurable (fU M) := fun M ↦
    measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const
  have hfR_meas : ∀ M, Measurable (fR M) := fun M ↦
    measurable_id.ite (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
  have h_fU_mean : Tendsto (fun M : ℕ ↦ ∫ ω, fU M (X' 0 ω) ∂μ) atTop (𝓝 0) := by
    rw [← hmean']
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |X' 0 ω|)
      (fun M ↦ ((hfU_meas M).comp (hX'_meas 0)).aestronglyMeasurable)
      (hmem'.integrable one_le_two).abs (fun M ↦ ae_of_all _ fun ω ↦ by
        dsimp only [fU, Real.norm_eq_abs]; split_ifs <;> simp) (ae_of_all _ fun ω ↦ ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |X' 0 ω|) fun M hM ↦ ?_
    have hle : |X' 0 ω| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
    simp only [fU, hle, ↓reduceIte]
  have h_fU_sq : Tendsto (fun M : ℕ ↦ ∫ ω, (fU M (X' 0 ω)) ^ 2 ∂μ) atTop (𝓝 v) := by
    rw [← hv_eq']
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ X' 0 ω ^ 2)
      (fun M ↦ (((hfU_meas M).comp (hX'_meas 0)).pow_const 2).aestronglyMeasurable)
      hmem'.integrable_sq (fun M ↦ ae_of_all _ fun ω ↦ by
        dsimp only [fU, Real.norm_eq_abs]; rw [abs_of_nonneg (sq_nonneg _)]
        split_ifs <;> simp [sq_nonneg]) (ae_of_all _ fun ω ↦ ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |X' 0 ω|) fun M hM ↦ ?_
    have hle : |X' 0 ω| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
    simp only [fU, hle, ↓reduceIte]
  have h_fR_sq : Tendsto (fun M : ℕ ↦ ∫ ω, (fR M (X' 0 ω)) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hzero : ∫ _ω : Ω, (0 : ℝ) ∂μ = 0 := integral_zero _ _
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ X' 0 ω ^ 2)
      (fun M ↦ (((hfR_meas M).comp (hX'_meas 0)).pow_const 2).aestronglyMeasurable)
      hmem'.integrable_sq (fun M ↦ ae_of_all _ fun ω ↦ by
        dsimp only [fR, Real.norm_eq_abs]; rw [abs_of_nonneg (sq_nonneg _)]
        split_ifs <;> simp [sq_nonneg]) (ae_of_all _ fun ω ↦ ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |X' 0 ω|) fun M hM ↦ ?_
    have hnot : ¬ (M : ℝ) < |X' 0 ω| := not_lt.mpr ((Nat.le_ceil _).trans (by exact_mod_cast hM))
    simp only [fR, hnot, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  let cU : ℕ → ℝ := fun M ↦ ∫ ω, fU M (X' 0 ω) ∂μ
  let cR : ℕ → ℝ := fun M ↦ ∫ ω, fR M (X' 0 ω) ∂μ
  let vU : ℕ → ℝ := fun M ↦ (∫ ω, (fU M (X' 0 ω)) ^ 2 ∂μ) - (cU M) ^ 2
  have h_vU_lim : Tendsto vU atTop (𝓝 v) := by
    simpa only [zero_pow (by norm_num : 2 ≠ 0), sub_zero] using h_fU_sq.sub (h_fU_mean.pow 2)
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h_sqrt_vU : Tendsto (fun M ↦ Real.sqrt (vU M)) atTop (𝓝 (Real.sqrt v)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp h_vU_lim
  have h_ev_M : ∀ᶠ M : ℕ in atTop,
      1 ≤ M ∧ 0 < vU M ∧
      (1 - δ) * Real.sqrt v < Real.sqrt (vU M) ∧
      ∫ ω, (fR M (X' 0 ω)) ^ 2 ∂μ < (δ / 2) ^ 2 * v := by
    refine (eventually_ge_atTop 1).and <|
      (h_vU_lim.eventually (Ioi_mem_nhds hv_pos)).and <|
      (h_sqrt_vU.eventually (Ioi_mem_nhds (by nlinarith [Real.sqrt_pos.mpr hv_pos]))) |>.and
      (h_fR_sq.eventually (Iio_mem_nhds (by positivity)))
  obtain ⟨M, hM1, hvU_pos, hsqrt_vU_gt, hvR_lt⟩ := h_ev_M.exists
  let U : ℕ → Ω → ℝ := fun i ω ↦ fU M (X' i ω) - cU M
  let R : ℕ → Ω → ℝ := fun i ω ↦ fR M (X' i ω) - cR M
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦
    ((hfU_meas M).comp (hX'_meas i)).sub measurable_const
  have hR_meas : ∀ i, Measurable (R i) := fun i ↦
    ((hfR_meas M).comp (hX'_meas i)).sub measurable_const
  have hindU : iIndepFun U μ :=
    hind'.comp (fun _ x ↦ fU M x - cU M) (fun _ ↦ (hfU_meas M).sub measurable_const)
  have hindR : iIndepFun R μ :=
    hind'.comp (fun _ x ↦ fR M x - cR M) (fun _ ↦ (hfR_meas M).sub measurable_const)
  have hidentU : ∀ i, IdentDistrib (U i) (U 0) μ μ := fun i ↦
    (hident' i).comp ((hfU_meas M).sub measurable_const)
  have hidentR : ∀ i, IdentDistrib (R i) (R 0) μ μ := fun i ↦
    (hident' i).comp ((hfR_meas M).sub measurable_const)
  have hU_int0 : Integrable (fun ω ↦ fU M (X' 0 ω)) μ :=
    (hmem'.integrable one_le_two).mono ((hfU_meas M).comp (hX'_meas 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [fU, Real.norm_eq_abs]; split_ifs <;> simp)
  have hR_int0 : Integrable (fun ω ↦ fR M (X' 0 ω)) μ :=
    (hmem'.integrable one_le_two).mono ((hfR_meas M).comp (hX'_meas 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [fR, Real.norm_eq_abs]; split_ifs <;> simp)
  have hU_mem0 : MemLp (fun ω ↦ fU M (X' 0 ω)) 2 μ :=
    hmem'.mono ((hfU_meas M).comp (hX'_meas 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [fU, Real.norm_eq_abs]; split_ifs <;> simp)
  have hR_mem0 : MemLp (fun ω ↦ fR M (X' 0 ω)) 2 μ :=
    hmem'.mono ((hfR_meas M).comp (hX'_meas 0)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by dsimp only [fR, Real.norm_eq_abs]; split_ifs <;> simp)
  have hU_mean : ∫ ω, U 0 ω ∂μ = 0 := by
    dsimp only [U, cU]; rw [integral_sub hU_int0 (integrable_const _), integral_const]; simp
  have hR_mean : ∫ ω, R 0 ω ∂μ = 0 := by
    dsimp only [R, cR]; rw [integral_sub hR_int0 (integrable_const _), integral_const]; simp
  have hU_var : ∫ ω, U 0 ω ^ 2 ∂μ = vU M := by
    have h_sub_int : Integrable (fun ω ↦ fU M (X' 0 ω) ^ 2 - 2 * cU M * fU M (X' 0 ω)) μ :=
      hU_mem0.integrable_sq.sub (hU_int0.const_mul (2 * cU M))
    have h_exp : (fun ω ↦ U 0 ω ^ 2) =
        fun ω ↦ (fU M (X' 0 ω) ^ 2 - 2 * cU M * fU M (X' 0 ω)) + (cU M) ^ 2 := by
      ext ω; dsimp only [U]; ring
    rw [h_exp, integral_add h_sub_int (integrable_const _),
      integral_sub hU_mem0.integrable_sq (hU_int0.const_mul _),
      integral_const_mul, integral_const]
    simp only [smul_eq_mul, probReal_univ, one_mul]
    dsimp only [vU, cU]; ring
  have hR_var_le : ∫ ω, R 0 ω ^ 2 ∂μ ≤ ∫ ω, (fR M (X' 0 ω)) ^ 2 ∂μ := by
    have h_sub_int : Integrable (fun ω ↦ fR M (X' 0 ω) ^ 2 - 2 * cR M * fR M (X' 0 ω)) μ :=
      hR_mem0.integrable_sq.sub (hR_int0.const_mul (2 * cR M))
    have h_exp : (fun ω ↦ R 0 ω ^ 2) =
        fun ω ↦ (fR M (X' 0 ω) ^ 2 - 2 * cR M * fR M (X' 0 ω)) + (cR M) ^ 2 := by
      ext ω; dsimp only [R]; ring
    rw [h_exp, integral_add h_sub_int (integrable_const _),
      integral_sub hR_mem0.integrable_sq (hR_int0.const_mul _),
      integral_const_mul, integral_const]
    simp only [smul_eq_mul, probReal_univ, one_mul]
    dsimp only [cR]; nlinarith [sq_nonneg (∫ ω, fR M (X' 0 ω) ∂μ)]
  have hU_bd : ∀ i ω, |U i ω| ≤ 2 * (M : ℝ) := fun i ω ↦ by
    have hfU_le : ∀ ω', |fU M (X' i ω')| ≤ (M : ℝ) := fun ω' ↦ by
      dsimp only [fU]; split_ifs with h1
      · exact h1
      · simp
    have hc_le : |cU M| ≤ (M : ℝ) := by
      dsimp only [cU]
      calc
        |∫ ω', fU M (X' 0 ω') ∂μ| ≤ ∫ ω', |fU M (X' 0 ω')| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω', (M : ℝ) ∂μ := integral_mono hU_int0.abs (integrable_const _) fun ω' ↦ by
            dsimp only [fU]; split_ifs with h1
            · exact h1
            · simp
        _ = (M : ℝ) := by simp
    calc
      |U i ω| ≤ |fU M (X' i ω)| + |cU M| := abs_sub _ _
      _ ≤ (M : ℝ) + (M : ℝ) := add_le_add (hfU_le ω) hc_le
      _ = 2 * (M : ℝ) := by ring
  have h_U_lower := hindU.ae_frequently_ge_sum_range_of_abs_le hidentU hU_meas hU_mean
    (by positivity : 0 < 2 * (M : ℝ)) hU_bd hδ0
  have h_R_upper := hindR.ae_eventually_abs_sum_range_le_of_memLp_two hidentR
    (hR_mem0.sub (memLp_const _)) hR_mean zero_lt_one
  have hc_sum : cU M + cR M = 0 := by
    dsimp only [cU, cR]
    rw [← integral_add hU_int0 hR_int0]
    have hpt : (fun ω ↦ fU M (X' 0 ω) + fR M (X' 0 ω)) = X' 0 := by
      ext ω; dsimp only [fU, fR]
      by_cases h1 : |X' 0 ω| ≤ (M : ℝ)
      · have h2 : ¬ (M : ℝ) < |X' 0 ω| := not_lt.mpr h1
        simp [h1, h2]
      · have h2 : (M : ℝ) < |X' 0 ω| := lt_of_not_ge h1
        simp [h1, h2]
    rw [hpt, hmean']
  have h_decomp_X' : ∀ i ω, X' i ω = U i ω + R i ω := fun i ω ↦ by
    have hpt : X' i ω = fU M (X' i ω) + fR M (X' i ω) := by
      dsimp only [fU, fR]
      by_cases h1 : |X' i ω| ≤ (M : ℝ)
      · have h2 : ¬ (M : ℝ) < |X' i ω| := not_lt.mpr h1
        simp [h1, h2]
      · have h2 : (M : ℝ) < |X' i ω| := lt_of_not_ge h1
        simp [h1, h2]
    dsimp only [U, R]; linarith
  have h_ae_all : ∀ᵐ ω ∂μ, ∀ i, X i ω = X' i ω := ae_all_iff.mpr hX'_ae
  filter_upwards [h_U_lower, h_R_upper, h_ae_all] with ω hU_freq hR_ev hX_eq
  refine (hU_freq.and_eventually hR_ev).mono fun n hn ↦ ?_
  obtain ⟨hUn, hRn⟩ := hn
  have hsum_eq : ∑ i ∈ Finset.range n, X i ω =
      (∑ i ∈ Finset.range n, U i ω) + ∑ i ∈ Finset.range n, R i ω := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hX_eq i).trans (h_decomp_X' i ω)
  have h_Rn_le : |∑ i ∈ Finset.range n, R i ω| ≤
      δ * Real.sqrt v * Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have hsqrt_R : 2 * Real.sqrt (∫ ω', R 0 ω' ^ 2 ∂μ) ≤ δ * Real.sqrt v := by
      have hsq : Real.sqrt (∫ ω', R 0 ω' ^ 2 ∂μ) ≤ (δ / 2) * Real.sqrt v := by
        calc
          Real.sqrt (∫ ω', R 0 ω' ^ 2 ∂μ)
            ≤ Real.sqrt ((δ / 2) ^ 2 * v) := Real.sqrt_le_sqrt (hR_var_le.trans hvR_lt.le)
          _ = (δ / 2) * Real.sqrt v := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      linarith
    have h_rew : Real.sqrt (2 * (∫ ω', R 0 ω' ^ 2 ∂μ) * (n : ℝ) * Real.log (Real.log (n : ℝ))) =
        Real.sqrt (∫ ω', R 0 ω' ^ 2 ∂μ) *
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
      have heq : 2 * (∫ ω', R 0 ω' ^ 2 ∂μ) * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
          (∫ ω', R 0 ω' ^ 2 ∂μ) * (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
      rw [heq, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [h_rew] at hRn
    calc
      |∑ i ∈ Finset.range n, R i ω|
        ≤ (1 + 1) * (Real.sqrt (∫ ω', R 0 ω' ^ 2 ∂μ) *
            Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) := hRn
      _ = (2 * Real.sqrt (∫ ω', R 0 ω' ^ 2 ∂μ)) *
            Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
      _ ≤ (δ * Real.sqrt v) * Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hsqrt_R (Real.sqrt_nonneg _)
  have h_Un_ge : (1 - δ) ^ 2 * Real.sqrt v *
      Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ ∑ i ∈ Finset.range n, U i ω := by
    rw [hU_var] at hUn
    have h1 := mul_le_mul_of_nonneg_left hsqrt_vU_gt.le (show 0 ≤ 1 - δ by linarith)
    have h2 := mul_le_mul_of_nonneg_right h1
      (Real.sqrt_nonneg (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))))
    calc
      (1 - δ) ^ 2 * Real.sqrt v * Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))
        = (1 - δ) * ((1 - δ) * Real.sqrt v) *
            Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
      _ ≤ (1 - δ) * Real.sqrt (vU M) *
            Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := h2
      _ ≤ ∑ i ∈ Finset.range n, U i ω := hUn
  have h_coef : 1 - ε ≤ (1 - δ) ^ 2 - δ := by
    have : δ ≤ ε / 4 := min_le_left _ _
    nlinarith
  have h_neg : -|∑ i ∈ Finset.range n, R i ω| ≤ ∑ i ∈ Finset.range n, R i ω := neg_abs_le _
  have h_nn : 0 ≤ Real.sqrt v * Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    positivity
  rw [hsum_eq, show ∫ ω', X 0 ω' ^ 2 ∂μ = v from rfl]
  nlinarith

/-- **Hartman–Wintner law of the iterated logarithm (`Filter.limsup` form)**: for i.i.d. centered
real-valued random variables `(X i)` with finite second moment (`MemLp (X 0) 2 μ`), almost surely
`Filter.limsup (fun n ↦ (∑ i ∈ Finset.range n, X i ω) / √(2 * n * log (log n))) atTop =
  √(∫ ω', X 0 ω' ^ 2 ∂μ)`. -/
theorem ae_limsup_sum_range_div_sqrt_two_mul_log_log_eq
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmem : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ,
      Filter.limsup
        (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop =
        Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) := by
  let v : ℝ := ∫ ω', X 0 ω' ^ 2 ∂μ
  have hv_nn : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have h_up : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v *
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [ae_all_iff]
    intro m
    filter_upwards [hind.ae_eventually_abs_sum_range_le_of_memLp_two hident hmem hmean
      (inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos m)))] with ω hω
    refine hω.mono fun n hn ↦ hn.trans_eq ?_
    have heq : 2 * v * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
        v * (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
    rw [show ∫ ω', X 0 ω' ^ 2 ∂μ = v from rfl, heq, Real.sqrt_mul hv_nn, ← mul_assoc]
  have h_lo : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∃ᶠ n : ℕ in atTop,
      (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v *
        Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
          ∑ i ∈ Finset.range n, X i ω := by
    rw [ae_all_iff]
    intro m
    exact hind.ae_frequently_ge_sum_range_of_memLp_two hident hmem hmean
      (inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos m)))
  filter_upwards [h_up, h_lo] with ω hω_up hω_lo
  let a : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
    Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hden_pos : ∀ n : ℕ, 16 ≤ n →
      0 < Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    fun n hn ↦ Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega)))
      (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hn)))
  have h_ev_abs : ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      |a n| ≤ (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v := by
    intro m
    filter_upwards [hω_up m, eventually_ge_atTop 16] with n hn hn16
    have hd : 0 < Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := hden_pos n hn16
    dsimp only [a]
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact hn
  have h_bdd : atTop.IsBoundedUnder (· ≤ ·) a :=
    ⟨(1 + (1 : ℝ)⁻¹) * Real.sqrt v, Filter.eventually_map.mpr
      ((h_ev_abs 0).mono fun _ hn ↦ (le_abs_self _).trans (by simpa using hn))⟩
  have h_cobdd : atTop.IsCoboundedUnder (· ≤ ·) a := by
    refine ⟨-((1 + (1 : ℝ)⁻¹) * Real.sqrt v), fun b hb ↦ ?_⟩
    obtain ⟨n, h1, h2⟩ := ((h_ev_abs 0).and (Filter.eventually_map.mp hb)).exists
    exact (abs_le.mp (by simpa using h1)).1.trans h2
  have h_le : Filter.limsup a atTop ≤ Real.sqrt v := by
    have h_m : ∀ m : ℕ,
        Filter.limsup a atTop ≤ (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v := fun m ↦
      Filter.limsup_le_of_le h_cobdd ((h_ev_abs m).mono fun n hn ↦ (le_abs_self _).trans hn)
    have hlim : Tendsto (fun m : ℕ ↦ (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v)
        atTop (𝓝 (Real.sqrt v)) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [add_zero, one_mul] using
        (tendsto_const_nhds (x := (1 : ℝ)).add h0).mul_const (Real.sqrt v)
    exact ge_of_tendsto hlim (Eventually.of_forall h_m)
  have h_ge : Real.sqrt v ≤ Filter.limsup a atTop := by
    have h_m : ∀ m : ℕ,
        (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v ≤ Filter.limsup a atTop := fun m ↦ by
      refine Filter.le_limsup_of_frequently_le ?_ h_bdd
      refine ((hω_lo m).and_eventually (eventually_ge_atTop 16)).mono fun n hn ↦ ?_
      have hd : 0 < Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := hden_pos n hn.2
      dsimp only [a]
      exact (le_div_iff₀ hd).mpr hn.1
    have hlim : Tendsto (fun m : ℕ ↦ (1 - ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v)
        atTop (𝓝 (Real.sqrt v)) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [sub_zero, one_mul] using
        (tendsto_const_nhds (x := (1 : ℝ)).sub h0).mul_const (Real.sqrt v)
    exact le_of_tendsto hlim (Eventually.of_forall h_m)
  exact le_antisymm h_le h_ge

/-- **Absolute-value Hartman–Wintner law of the iterated logarithm**: for i.i.d. centered
real-valued random variables `(X i)` with finite second moment (`MemLp (X 0) 2 μ`), almost surely
`Filter.limsup (fun n ↦ |(∑ i ∈ Finset.range n, X i ω) / √(2 * n * log (log n))|) atTop =
  √(∫ ω', X 0 ω' ^ 2 ∂μ)`. -/
theorem ae_limsup_abs_sum_range_div_sqrt_two_mul_log_log_eq
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hmem : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ,
      Filter.limsup
        (fun n : ℕ ↦ |(∑ i ∈ Finset.range n, X i ω) /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))|) atTop =
        Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) := by
  let v : ℝ := ∫ ω', X 0 ω' ^ 2 ∂μ
  have hv_nn : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have h_up : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v *
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    rw [ae_all_iff]
    intro m
    filter_upwards [hind.ae_eventually_abs_sum_range_le_of_memLp_two hident hmem hmean
      (inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos m)))] with ω hω
    refine hω.mono fun n hn ↦ hn.trans_eq ?_
    have heq : 2 * v * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
        v * (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by ring
    rw [show ∫ ω', X 0 ω' ^ 2 ∂μ = v from rfl, heq, Real.sqrt_mul hv_nn, ← mul_assoc]
  filter_upwards [h_up,
    hind.ae_limsup_sum_range_div_sqrt_two_mul_log_log_eq hident hmem hmean] with ω hω_up hω_eq
  let a : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.range n, X i ω) /
    Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hden_pos : ∀ n : ℕ, 16 ≤ n →
      0 < Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    fun n hn ↦ Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega)))
      (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hn)))
  have h_ev_abs : ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      |a n| ≤ (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v := by
    intro m
    filter_upwards [hω_up m, eventually_ge_atTop 16] with n hn hn16
    have hd : 0 < Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := hden_pos n hn16
    dsimp only [a]
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    exact hn
  have h_bdd_abs : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ |a n|) :=
    ⟨(1 + (1 : ℝ)⁻¹) * Real.sqrt v, Filter.eventually_map.mpr (by simpa using h_ev_abs 0)⟩
  have h_cobdd_abs : atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ |a n|) :=
    ⟨0, fun b hb ↦ by
      obtain ⟨n, hn⟩ := (Filter.eventually_map.mp hb).exists
      exact (abs_nonneg (a n)).trans hn⟩
  have h_cobdd_a : atTop.IsCoboundedUnder (· ≤ ·) a := by
    refine ⟨-((1 + (1 : ℝ)⁻¹) * Real.sqrt v), fun b hb ↦ ?_⟩
    obtain ⟨n, h1, h2⟩ := ((h_ev_abs 0).and (Filter.eventually_map.mp hb)).exists
    exact (abs_le.mp (by simpa using h1)).1.trans h2
  have h_le : Filter.limsup (fun n ↦ |a n|) atTop ≤ Real.sqrt v := by
    have h_m : ∀ m : ℕ, Filter.limsup (fun n ↦ |a n|) atTop ≤
        (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v := fun m ↦
      Filter.limsup_le_of_le h_cobdd_abs (h_ev_abs m)
    have hlim : Tendsto (fun m : ℕ ↦ (1 + ((m + 1 : ℕ) : ℝ)⁻¹) * Real.sqrt v)
        atTop (𝓝 (Real.sqrt v)) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [add_zero, one_mul] using
        (tendsto_const_nhds (x := (1 : ℝ)).add h0).mul_const (Real.sqrt v)
    exact ge_of_tendsto hlim (Eventually.of_forall h_m)
  have h_ge : Real.sqrt v ≤ Filter.limsup (fun n ↦ |a n|) atTop := by
    rw [← hω_eq]
    exact Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ le_abs_self (a n)) h_cobdd_a
      h_bdd_abs
  exact le_antisymm h_le h_ge

end iIndepFun

end FullLIL

/-! ### 2. Nontrivial positive and sharpness witnesses (i.i.d. Rademacher) -/

section Witnesses

private lemma identDistrib_eval_rademacher (k : ℕ) :
    IdentDistrib (fun ω : ℕ → ℝ ↦ ω k) (fun ω : ℕ → ℝ ↦ ω 0)
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  refine ⟨(measurable_pi_apply k).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
  rw [(measurePreserving_eval_infinitePi _ k).map_eq,
    (measurePreserving_eval_infinitePi _ 0).map_eq]

private lemma ae_abs_eval_rademacher (k : ℕ) :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      |ω k| = 1 := by
  have h1 := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k).map_eq
  filter_upwards [h1] with ω hω
  rcases hω with h | h <;> simp [h]

private lemma integral_eval_rademacher_zero :
    ∫ ω : ℕ → ℝ, ω 0 ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) =
      0 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have hev : MeasurePreserving (fun ω : ℕ → ℝ ↦ ω 0) P TauCeti.Probability.rademacherMeasure :=
    measurePreserving_eval_infinitePi _ 0
  have hint : ∫ ω : ℕ → ℝ, ω 0 ∂P = ∫ x : ℝ, x ∂P.map (fun ω : ℕ → ℝ ↦ ω 0) :=
    (integral_map hev.measurable.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [hint, hev.map_eq, TauCeti.Probability.integral_id_rademacherMeasure]

private lemma integral_sq_eval_rademacher_zero :
    ∫ ω : ℕ → ℝ, (ω 0) ^ 2
      ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) = 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have hae : (fun ω : ℕ → ℝ ↦ (ω 0) ^ 2) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_abs_eval_rademacher 0] with ω hω
    have hsq : |ω 0| ^ 2 = (1 : ℝ) ^ 2 := by rw [hω]
    simpa [sq_abs] using hsq
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma iIndepFun_eval_rademacher :
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i)
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
    (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

private lemma memLp_eval_rademacher_zero :
    MemLp (fun ω : ℕ → ℝ ↦ ω 0) 2
      (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) :=
  MemLp.of_bound (measurable_pi_apply 0).aestronglyMeasurable 1
    ((ae_abs_eval_rademacher 0).mono fun ω hω ↦ by simp [Real.norm_eq_abs, hω])

/-- **Positive Rademacher witness**: for i.i.d. symmetric Rademacher random variables
`X_i(ω) = ω_i`, almost surely
`Filter.limsup (fun n ↦ (∑ i ∈ Finset.range n, ω i) / √(2 * n * log (log n))) atTop = 1`. -/
theorem ae_limsup_sum_range_rademacher_eq_one :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      Filter.limsup
        (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 := by
  simpa only [integral_sq_eval_rademacher_zero, Real.sqrt_one] using
    iIndepFun_eval_rademacher.ae_limsup_sum_range_div_sqrt_two_mul_log_log_eq
      identDistrib_eval_rademacher memLp_eval_rademacher_zero integral_eval_rademacher_zero

/-- **Absolute-value Rademacher witness**: for i.i.d. symmetric Rademacher random variables
`X_i(ω) = ω_i`, almost surely
`Filter.limsup (fun n ↦ |(∑ i ∈ Finset.range n, ω i) / √(2 * n * log (log n))|) atTop = 1`. -/
theorem ae_limsup_abs_sum_range_rademacher_eq_one :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      Filter.limsup
        (fun n : ℕ ↦ |(∑ i ∈ Finset.range n, ω i) /
          Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))|) atTop = 1 := by
  simpa only [integral_sq_eval_rademacher_zero, Real.sqrt_one] using
    iIndepFun_eval_rademacher.ae_limsup_abs_sum_range_div_sqrt_two_mul_log_log_eq
      identDistrib_eval_rademacher memLp_eval_rademacher_zero integral_eval_rademacher_zero

/-- **Sharpness witness for the `√2` constant**: dividing the i.i.d. symmetric Rademacher walk
by `√(n * log (log n))` instead of `√(2 * n * log (log n))` yields almost-sure `Filter.limsup`
equal to `√2` (which differs from `1`). -/
theorem ae_limsup_sum_range_div_sqrt_mul_log_log_rademacher_eq_sqrt_two :
    ∀ᵐ ω : ℕ → ℝ ∂(Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure),
      Filter.limsup
        (fun n : ℕ ↦ (∑ i ∈ Finset.range n, ω i) /
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = Real.sqrt 2 := by
  have h_up := iIndepFun_eval_rademacher.ae_eventually_abs_sum_range_le_of_memLp_two
    identDistrib_eval_rademacher memLp_eval_rademacher_zero
    integral_eval_rademacher_zero zero_lt_one
  filter_upwards [ae_limsup_sum_range_rademacher_eq_one, h_up] with ω hω_eq hω_up
  let f : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.range n, ω i) /
    Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))
  let g : ℕ → ℝ := fun n ↦ (∑ i ∈ Finset.range n, ω i) /
    Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have h_fg : ∀ n : ℕ, g n = Real.sqrt 2 * f n := fun n ↦ by
    dsimp only [f, g]
    rw [mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_assoc',
      mul_div_mul_left _ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  have h_ev_f : ∀ᶠ n : ℕ in atTop, |f n| ≤ 2 := by
    filter_upwards [hω_up, eventually_ge_atTop 16] with n hn hn16
    have hd : 0 < Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr (by omega)))
        (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hn16)))
    rw [integral_sq_eval_rademacher_zero, mul_one] at hn
    dsimp only [f]
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    linarith
  have h_bdd_f : atTop.IsBoundedUnder (· ≤ ·) f :=
    ⟨2, h_ev_f.mono fun _ hn ↦ (le_abs_self _).trans hn⟩
  have h_cobdd_f : atTop.IsCoboundedUnder (· ≤ ·) f :=
    ⟨-2, fun b hb ↦ by
      obtain ⟨n, h1, h2⟩ := (h_ev_f.and hb).exists
      exact (abs_le.mp h1).1.trans h2⟩
  have h_bdd_g : atTop.IsBoundedUnder (· ≤ ·) g :=
    ⟨Real.sqrt 2 * 2, h_ev_f.mono fun n hn ↦ by
      rw [h_fg n]; exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (Real.sqrt_nonneg _)⟩
  have h_cobdd_g : atTop.IsCoboundedUnder (· ≤ ·) g :=
    ⟨-(Real.sqrt 2 * 2), fun b hb ↦ by
      obtain ⟨n, h1, h2⟩ := (h_ev_f.and hb).exists
      have h3 : -2 ≤ f n := (abs_le.mp h1).1
      have h4 : -(Real.sqrt 2 * 2) ≤ g n := by
        rw [h_fg n]; nlinarith [Real.sqrt_nonneg (2 : ℝ)]
      exact h4.trans h2⟩
  have h_le : Filter.limsup g atTop ≤ Real.sqrt 2 := by
    have h_m : ∀ m : ℕ,
        Filter.limsup g atTop ≤ Real.sqrt 2 * (1 + ((m + 1 : ℕ) : ℝ)⁻¹) := fun m ↦ by
      have hlt : Filter.limsup f atTop < 1 + ((m + 1 : ℕ) : ℝ)⁻¹ := by
        rw [hω_eq]; linarith [inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos m))]
      refine Filter.limsup_le_of_le h_cobdd_g
        ((Filter.eventually_lt_of_limsup_lt hlt h_bdd_f).mono fun n hn ↦ ?_)
      rw [h_fg n]
      exact mul_le_mul_of_nonneg_left hn.le (Real.sqrt_nonneg _)
    have hlim : Tendsto (fun m : ℕ ↦ Real.sqrt 2 * (1 + ((m + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (Real.sqrt 2)) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [add_zero, mul_one] using
        (tendsto_const_nhds (x := (1 : ℝ)).add h0).const_mul (Real.sqrt 2)
    exact ge_of_tendsto hlim (Eventually.of_forall h_m)
  have h_ge : Real.sqrt 2 ≤ Filter.limsup g atTop := by
    have h_m : ∀ m : ℕ,
        Real.sqrt 2 * (1 - ((m + 1 : ℕ) : ℝ)⁻¹) ≤ Filter.limsup g atTop := fun m ↦ by
      have hlt : 1 - ((m + 1 : ℕ) : ℝ)⁻¹ < Filter.limsup f atTop := by
        rw [hω_eq]; linarith [inv_pos.mpr (Nat.cast_pos (α := ℝ).mpr (Nat.succ_pos m))]
      refine Filter.le_limsup_of_frequently_le
        ((Filter.frequently_lt_of_lt_limsup h_cobdd_f hlt).mono fun n hn ↦ ?_) h_bdd_g
      rw [h_fg n]
      exact mul_le_mul_of_nonneg_left hn.le (Real.sqrt_nonneg _)
    have hlim : Tendsto (fun m : ℕ ↦ Real.sqrt 2 * (1 - ((m + 1 : ℕ) : ℝ)⁻¹))
        atTop (𝓝 (Real.sqrt 2)) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [sub_zero, mul_one] using
        (tendsto_const_nhds (x := (1 : ℝ)).sub h0).const_mul (Real.sqrt 2)
    exact le_of_tendsto hlim (Eventually.of_forall h_m)
  exact le_antisymm h_le h_ge

/-- **Non-vacuity and sharpness witness**: there exists a probability measure on `ℕ → ℝ`
supporting i.i.d. centered `L^2` random variables with unit variance for which almost surely the
`√(2 n log log n)` normalized `limsup` equals `1`, the `√(n log log n)` normalized `limsup`
equals `√2`, and `√2 ≠ 1`. -/
theorem exists_nontrivial_hartman_wintner_lil_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧
      (∀ i, IdentDistrib (X i) (X 0) P P) ∧ MemLp (X 0) 2 P ∧
      (∫ ω, X 0 ω ∂P = 0) ∧ (∫ ω, X 0 ω ^ 2 ∂P = 1) ∧
      (∀ᵐ ω ∂P,
        Filter.limsup
          (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
            Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = 1 ∧
        Filter.limsup
          (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) /
            Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop = Real.sqrt 2) ∧
      Real.sqrt 2 ≠ 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  refine ⟨P, X, inferInstance, ?_, identDistrib_eval_rademacher, ?_,
    integral_eval_rademacher_zero, integral_sq_eval_rademacher_zero, ?_, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  · exact MemLp.of_bound (measurable_pi_apply 0).aestronglyMeasurable 1
      ((ae_abs_eval_rademacher 0).mono fun ω hω ↦ by dsimp only [X]; simp [Real.norm_eq_abs, hω])
  · filter_upwards [ae_limsup_sum_range_rademacher_eq_one,
      ae_limsup_sum_range_div_sqrt_mul_log_log_rademacher_eq_sqrt_two] with ω h1 h2
    exact ⟨h1, h2⟩
  · intro h
    have hsq : (Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 := by rw [h]
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

end Witnesses

end ProbabilityTheory
