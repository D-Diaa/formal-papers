module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Total-Variation Regularity and Csiszár's $I$-Projection Theorem

This module develops total-variation regularity of Kullback–Leibler divergence `klDiv`,
completeness of probability measures in total variation, the Kullback–Leibler midpoint
parallelogram identity, and Csiszár's $I$-projection existence, uniqueness, and
minimizing-sequence convergence theorem on general measurable spaces:

1. **Bounded-measurable integral Lipschitz bound**: for finite measures `μ` and `ν` and a
   bounded measurable function `f` with `∀ x, |f x| ≤ C`,
   `|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ C * tvDist μ ν`.
2. **Total-variation lower semicontinuity of `klDiv`**: `(μ, ν) ↦ klDiv μ ν` is sequentially
   lower semicontinuous with respect to `tvDist` convergence of finite measures.
3. **Total-variation completeness**: total-variation convergence preserves absolute continuity,
   and every total-variation Cauchy sequence of probability measures converges in `tvDist` to a
   probability measure.
4. **Kullback–Leibler midpoint parallelogram identity**: for finite measures `μ₁`, `μ₂`, `ν` and
   midpoint `m = 2⁻¹ • μ₁ + 2⁻¹ • μ₂`,
   `klDiv μ₁ ν + klDiv μ₂ ν = 2 * klDiv m ν + klDiv μ₁ m + klDiv μ₂ m`.
5. **Csiszár's $I$-projection theorem**: every convex, total-variation-closed set `A` of
   probability measures containing at least one measure with finite divergence to a probability
   measure `ν` admits a unique `klDiv · ν`-minimizer `μ_star ∈ A`, and every minimizing sequence
   in `A` converges to `μ_star` in total variation.
6. **Non-vacuity witness**: explicit instantiation on `Measure Bool` for biased coin
   distributions against the uniform Bernoulli distribution.

## Main declarations

- `InformationTheory.abs_integral_sub_le_mul_tvDist`
- `InformationTheory.klDiv_le_liminf_of_tendsto_tvDist`
- `InformationTheory.klDiv_le_liminf_left_of_tendsto_tvDist`
- `InformationTheory.absolutelyContinuous_of_tendsto_tvDist`
- `InformationTheory.exists_probabilityMeasure_tendsto_tvDist_of_cauchy`
- `InformationTheory.klDiv_add_klDiv_eq_two_mul_midpoint_add`
- `InformationTheory.existsUnique_klDiv_minimizer_of_convex_tvClosed`
- `InformationTheory.exists_klDiv_minimizer_bool_witness`
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

variable {α : Type*} [MeasurableSpace α]

/-! ### 1. Total-variation integral Lipschitz bound -/

section TVIntegral

private lemma tvDist_eq_integral_abs_sub_rnDeriv {μ ν ξ : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ξ]
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    tvDist μ ν = ∫ x, |(μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal| ∂ξ := by
  set s := {x | μ.rnDeriv ξ x ≤ ν.rnDeriv ξ x}
  have hs : MeasurableSet s :=
    measurableSet_le (μ.measurable_rnDeriv ξ) (ν.measurable_rnDeriv ξ)
  have h_hahn : IsHahnDecomposition μ ν s := by
    refine ⟨hs, Measure.le_iff.mpr fun t ht ↦ ?_, Measure.le_iff.mpr fun t ht ↦ ?_⟩
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hμ (ht.inter hs),
        ← Measure.setLIntegral_rnDeriv' hν (ht.inter hs)]
      exact setLIntegral_mono (ν.measurable_rnDeriv ξ) fun _ hx ↦ hx.2
    · rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        ← Measure.setLIntegral_rnDeriv' hν (ht.inter hs.compl),
        ← Measure.setLIntegral_rnDeriv' hμ (ht.inter hs.compl)]
      exact setLIntegral_mono (μ.measurable_rnDeriv ξ) fun _ hx ↦ le_of_not_ge hx.2
  have hμ_int : Integrable (fun x ↦ (μ.rnDeriv ξ x).toReal) ξ :=
    Measure.integrable_toReal_rnDeriv
  have hν_int : Integrable (fun x ↦ (ν.rnDeriv ξ x).toReal) ξ :=
    Measure.integrable_toReal_rnDeriv
  rw [h_hahn.tvDist_eq, ← Measure.setIntegral_toReal_rnDeriv hν s,
    ← Measure.setIntegral_toReal_rnDeriv hμ s, ← Measure.setIntegral_toReal_rnDeriv hμ sᶜ,
    ← Measure.setIntegral_toReal_rnDeriv hν sᶜ,
    ← integral_sub hν_int.integrableOn hμ_int.integrableOn,
    ← integral_sub hμ_int.integrableOn hν_int.integrableOn]
  have hs_eq : ∫ x in s, ((ν.rnDeriv ξ x).toReal - (μ.rnDeriv ξ x).toReal) ∂ξ =
      ∫ x in s, |(μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal| ∂ξ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae (ν.rnDeriv_ne_top ξ)]
      with x hxs hνtop
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hνtop hxs))]
  have hsc_eq : ∫ x in sᶜ, ((μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal) ∂ξ =
      ∫ x in sᶜ, |(μ.rnDeriv ξ x).toReal - (ν.rnDeriv ξ x).toReal| ∂ξ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae (μ.rnDeriv_ne_top ξ)]
      with x hxsc hμtop
    rw [abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hμtop (le_of_not_ge hxsc)))]
  rw [hs_eq, hsc_eq]
  exact integral_add_compl hs (hμ_int.sub hν_int).abs

/-- **Bounded-measurable integral Lipschitz bound under total variation**: for finite measures
`μ` and `ν` and a bounded measurable function `f : α → ℝ` with `∀ x, |f x| ≤ C`,
`|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ C * tvDist μ ν`. -/
theorem abs_integral_sub_le_mul_tvDist {μ ν : Measure α} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {f : α → ℝ} {C : ℝ} (hf : Measurable f)
    (hf_bdd : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ C * tvDist μ ν := by
  rcases isEmpty_or_nonempty α with hEmpty | ⟨⟨x₀⟩⟩
  · have hμ0 : μ = 0 := Measure.eq_zero_of_isEmpty μ
    have hν0 : ν = 0 := Measure.eq_zero_of_isEmpty ν
    simp [hμ0, hν0]
  have hC : 0 ≤ C := (abs_nonneg (f x₀)).trans (hf_bdd x₀)
  set lam : Measure α := μ + ν
  have hμlam : μ ≪ lam := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνlam : ν ≪ lam := Measure.AbsolutelyContinuous.rfl.add_right' μ
  set u : α → ℝ := fun x ↦ (μ.rnDeriv lam x).toReal
  set v : α → ℝ := fun x ↦ (ν.rnDeriv lam x).toReal
  have hu_int : Integrable (fun x ↦ u x * f x) lam := by
    have h_bdd : Integrable (fun x ↦ |u x| * C) lam :=
      (Measure.integrable_toReal_rnDeriv.abs).mul_const C
    refine Integrable.mono' h_bdd ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((μ.measurable_rnDeriv lam).ennreal_toReal.mul hf).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf_bdd x) (abs_nonneg _)
  have hv_int : Integrable (fun x ↦ v x * f x) lam := by
    have h_bdd : Integrable (fun x ↦ |v x| * C) lam :=
      (Measure.integrable_toReal_rnDeriv.abs).mul_const C
    refine Integrable.mono' h_bdd ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact ((ν.measurable_rnDeriv lam).ennreal_toReal.mul hf).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hf_bdd x) (abs_nonneg _)
  have h_abs_int : Integrable (fun x ↦ |u x - v x| * C) lam :=
    (Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv).abs.mul_const C
  rw [← integral_rnDeriv_smul hμlam, ← integral_rnDeriv_smul hνlam]
  simp only [smul_eq_mul]
  rw [← integral_sub hu_int hv_int,
    tvDist_eq_integral_abs_sub_rnDeriv hμlam hνlam, mul_comm C, ← integral_mul_const]
  calc |∫ x, (u x * f x - v x * f x) ∂lam|
      ≤ ∫ x, |u x * f x - v x * f x| ∂lam := abs_integral_le_integral_abs
    _ ≤ ∫ x, |u x - v x| * C ∂lam := by
        refine integral_mono (hu_int.sub hv_int).abs h_abs_int fun x ↦ ?_
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hf_bdd x) (abs_nonneg _)

end TVIntegral

/-! ### 2. Total-variation lower semicontinuity of `klDiv` -/

section TVLowerSemicontinuous

private lemma integrable_and_integrable_exp_of_bound {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {C : ℝ} (hf : Measurable f) (hf_bdd : ∀ x, |f x| ≤ C) :
    Integrable f μ ∧ Integrable (fun x ↦ Real.exp (f x)) μ :=
  ⟨Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hf_bdd x),
    Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp C)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_of_abs_le (hf_bdd x)))⟩

/-- **Joint total-variation lower semicontinuity of relative entropy**: if `μs n → μ` and
`νs n → ν` in total variation among finite measures, then
`klDiv μ ν ≤ liminf n, klDiv (μs n) (νs n)`. -/
theorem klDiv_le_liminf_of_tendsto_tvDist {μs νs : ℕ → Measure α} {μ ν : Measure α}
    [∀ n, IsFiniteMeasure (μs n)] [∀ n, IsFiniteMeasure (νs n)]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0))
    (hν : Tendsto (fun n ↦ tvDist (νs n) ν) atTop (𝓝 0)) :
    klDiv μ ν ≤ liminf (fun n ↦ klDiv (μs n) (νs n)) atTop := by
  rw [TauCeti.klDiv_eq_iSup_integral_sub_integral_exp_sub_one]
  refine iSup₂_le fun f hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  have hf_exp_meas : Measurable (fun x ↦ Real.exp (f x) - 1) := hf.exp.sub_const 1
  have hf_exp_bdd : ∀ x, |Real.exp (f x) - 1| ≤ Real.exp C + 1 := fun x ↦ by
    have hexp : Real.exp (f x) ≤ Real.exp C := Real.exp_le_exp.mpr (le_of_abs_le (hC x))
    calc |Real.exp (f x) - 1|
        ≤ |Real.exp (f x)| + |(1 : ℝ)| := abs_sub _ _
      _ = Real.exp (f x) + 1 := by rw [abs_of_pos (Real.exp_pos _), abs_one]
      _ ≤ Real.exp C + 1 := by linarith
  have h_lim1 : Tendsto (fun n ↦ ∫ x, f x ∂(μs n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [Real.norm_eq_abs] using abs_integral_sub_le_mul_tvDist hf hC)
      (by simpa only [mul_zero] using hμ.const_mul C)
  have h_lim2 : Tendsto (fun n ↦ ∫ x, (Real.exp (f x) - 1) ∂(νs n)) atTop
      (𝓝 (∫ x, (Real.exp (f x) - 1) ∂ν)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa only [Real.norm_eq_abs] using
        abs_integral_sub_le_mul_tvDist hf_exp_meas hf_exp_bdd)
      (by simpa only [mul_zero] using hν.const_mul (Real.exp C + 1))
  have h_lim : Tendsto
      (fun n ↦ ENNReal.ofReal (∫ x, f x ∂(μs n) - ∫ x, (Real.exp (f x) - 1) ∂(νs n)))
      atTop (𝓝 (ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, (Real.exp (f x) - 1) ∂ν))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (h_lim1.sub h_lim2)
  rw [← h_lim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
  exact TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv
    (integrable_and_integrable_exp_of_bound hf hC).1
    (integrable_and_integrable_exp_of_bound hf hC).2

/-- **Left total-variation lower semicontinuity of relative entropy**: if `μs n → μ` in
total variation among finite measures and `ν` is a fixed finite reference measure, then
`klDiv μ ν ≤ liminf n, klDiv (μs n) ν`. -/
theorem klDiv_le_liminf_left_of_tendsto_tvDist {μs : ℕ → Measure α} {μ ν : Measure α}
    [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0)) :
    klDiv μ ν ≤ liminf (fun n ↦ klDiv (μs n) ν) atTop :=
  klDiv_le_liminf_of_tendsto_tvDist hμ (by simpa only [tvDist_self] using tendsto_const_nhds)

end TVLowerSemicontinuous

/-! ### 3. Total-variation completeness and preservation of absolute continuity -/

section TVCompleteness

/-- **Preservation of absolute continuity under total-variation convergence**: if finite
measures `μs n` satisfy `μs n ≪ ν` for all `n` and converge to a finite measure `μ` in total
variation, then `μ ≪ ν`. -/
theorem absolutelyContinuous_of_tendsto_tvDist {μs : ℕ → Measure α} {μ ν : Measure α}
    [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ] (hac : ∀ n, μs n ≪ ν)
    (hμ : Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0)) :
    μ ≪ ν := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ ?_
  set t := toMeasurable ν s
  have ht : MeasurableSet t := measurableSet_toMeasurable ν s
  have hνt : ν t = 0 := by rwa [measure_toMeasurable]
  have hμ_le : ∀ n, μ.real t ≤ tvDist (μs n) μ := fun n ↦ by
    have hμnt : (μs n).real t = 0 := by
      simp [Measure.real, hac n hνt]
    have h := abs_measureReal_sub_le_tvDist (μ := μs n) (ν := μ) ht
    rwa [hμnt, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at h
  have hμt_real : μ.real t = 0 :=
    le_antisymm (ge_of_tendsto hμ (Eventually.of_forall hμ_le)) measureReal_nonneg
  have hμt : μ t = 0 := (measureReal_eq_zero_iff (μ := μ) (s := t)).mp hμt_real
  exact measure_mono_null (subset_toMeasurable ν s) hμt

/-- **Total-variation completeness of probability measures**: every sequence of probability
measures that is Cauchy with respect to `tvDist` converges in `tvDist` to a probability
measure. -/
theorem exists_probabilityMeasure_tendsto_tvDist_of_cauchy {μs : ℕ → Measure α}
    [∀ n, IsProbabilityMeasure (μs n)]
    (hcau : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, tvDist (μs m) (μs n) < ε) :
    ∃ μ : Measure α, IsProbabilityMeasure μ ∧
      Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0) := by
  let w : ℕ → ℝ≥0∞ := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)
  let lam : Measure α := Measure.sum fun k : ℕ ↦ w k • μs k
  have hlam_univ : lam univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, w, pow_succ',
      ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hlam_prob : IsProbabilityMeasure lam := ⟨hlam_univ⟩
  have h_ac : ∀ n, μs n ≪ lam := fun n ↦ Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hle : w n • μs n ≤ lam := Measure.le_sum (fun k ↦ w k • μs k) n
    have hmul : w n * μs n s = 0 := le_antisymm ((hle s).trans_eq hs) zero_le
    have hwn : w n ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hmul).resolve_left hwn
  let f : ℕ → α → ℝ := fun n x ↦ ((μs n).rnDeriv lam x).toReal
  have hf_mem : ∀ n, MemLp (f n) 1 lam := fun n ↦
    memLp_one_iff_integrable.mpr (Measure.integrable_toReal_rnDeriv)
  let g : ℕ → Lp ℝ 1 lam := fun n ↦ (hf_mem n).toLp (f n)
  have h_norm_eq : ∀ m n, ‖g m - g n‖ = tvDist (μs m) (μs n) := fun m n ↦ by
    rw [L1.norm_eq_integral_norm, tvDist_eq_integral_abs_sub_rnDeriv (h_ac m) (h_ac n)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g m) (g n), (hf_mem m).coeFn_toLp,
      (hf_mem n).coeFn_toLp] with x hsub hm hn
    rw [hsub, Pi.sub_apply, hm, hn, Real.norm_eq_abs]
  have hg_cau : CauchySeq g := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcau ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, h_norm_eq m n]
    exact hN m hm n hn
  obtain ⟨g_star, hg_lim⟩ := cauchySeq_tendsto_of_complete hg_cau
  have hg_star_int : Integrable (fun x ↦ g_star x) lam := L1.integrable_coeFn g_star
  have hg_star_nonneg : 0 ≤ᵐ[lam] fun x ↦ g_star x := by
    let negPart : α → ℝ := fun x ↦ max (-g_star x) 0
    have hneg_int : Integrable negPart lam := (hg_star_int.neg.sup (integrable_const 0))
    have hneg_le : ∀ n, ∫ x, negPart x ∂lam ≤ ‖g n - g_star‖ := fun n ↦ by
      rw [L1.norm_eq_integral_norm]
      refine integral_mono_ae hneg_int (L1.integrable_coeFn (g n - g_star)).norm ?_
      filter_upwards [Lp.coeFn_sub (g n) g_star, (hf_mem n).coeFn_toLp] with x hsub hn
      have hfn0 : 0 ≤ f n x := ENNReal.toReal_nonneg
      rw [hsub, Pi.sub_apply, hn, Real.norm_eq_abs]
      dsimp only [negPart]
      rcases le_or_gt 0 (g_star x) with hpos | hneg
      · rw [max_eq_right (by linarith)]
        exact abs_nonneg _
      · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]
        linarith
    have hnorm_lim : Tendsto (fun n ↦ ‖g n - g_star‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hg_lim
    have hneg_zero : ∫ x, negPart x ∂lam = 0 :=
      le_antisymm (ge_of_tendsto hnorm_lim (Eventually.of_forall hneg_le))
        (integral_nonneg fun _ ↦ le_max_right _ _)
    have hneg_ae : negPart =ᵐ[lam] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ le_max_right _ _)
        hneg_int).mp hneg_zero
    filter_upwards [hneg_ae] with x hx
    change 0 ≤ g_star x
    have hle : -g_star x ≤ 0 := (le_max_left (-g_star x) 0).trans_eq hx
    linarith
  have hg_star_integral : ∫ x, g_star x ∂lam = 1 := by
    have hgn_int : ∀ n, ∫ x, g n x ∂lam = 1 := fun n ↦ by
      have hcongr : (fun x ↦ g n x) =ᵐ[lam] f n := (hf_mem n).coeFn_toLp
      rw [integral_congr_ae hcongr, Measure.integral_toReal_rnDeriv (h_ac n), probReal_univ]
    have h_diff_lim : Tendsto (fun n ↦ ∫ x, g n x ∂lam - ∫ x, g_star x ∂lam) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hg_lim)
      have hsub : ∫ x, g n x ∂lam - ∫ x, g_star x ∂lam = ∫ x, (g n - g_star) x ∂lam := by
        rw [← integral_sub (L1.integrable_coeFn (g n)) hg_star_int]
        exact integral_congr_ae (Lp.coeFn_sub (g n) g_star).symm
      rw [hsub, Real.norm_eq_abs]
      calc |∫ x, (g n - g_star) x ∂lam|
          ≤ ∫ x, |(g n - g_star) x| ∂lam := abs_integral_le_integral_abs
        _ = ‖g n - g_star‖ := by
            rw [L1.norm_eq_integral_norm]
            simp only [Real.norm_eq_abs]
    have hconst : Tendsto (fun _ : ℕ ↦ 1 - ∫ x, g_star x ∂lam) atTop (𝓝 0) := by
      simpa only [hgn_int] using h_diff_lim
    have h0 : 1 - ∫ x, g_star x ∂lam = 0 := tendsto_const_nhds_iff.mp hconst
    linarith
  let μ : Measure α := lam.withDensity (fun x ↦ ENNReal.ofReal (g_star x))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_star_int hg_star_nonneg, hg_star_integral,
      ENNReal.ofReal_one]
  have hμ_ac : μ ≪ lam := withDensity_absolutelyContinuous _ _
  have hμ_rn : (fun x ↦ (μ.rnDeriv lam x).toReal) =ᵐ[lam] fun x ↦ g_star x := by
    have hae := Measure.rnDeriv_withDensity₀ lam
      hg_star_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    filter_upwards [hae, hg_star_nonneg] with x hx hx0
    rw [hx, ENNReal.toReal_ofReal hx0]
  have htv_eq : ∀ n, tvDist (μs n) μ = ‖g n - g_star‖ := fun n ↦ by
    rw [tvDist_eq_integral_abs_sub_rnDeriv (h_ac n) hμ_ac, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g n) g_star, (hf_mem n).coeFn_toLp, hμ_rn]
      with x hsub hn hμx
    rw [hsub, Pi.sub_apply, hn, hμx, Real.norm_eq_abs]
  refine ⟨μ, hμ_prob, ?_⟩
  simp_rw [htv_eq]
  exact tendsto_iff_norm_sub_tendsto_zero.mp hg_lim

end TVCompleteness

/-! ### 4. Kullback–Leibler midpoint parallelogram identity -/

section Parallelogram

private lemma klFun_add_klFun_eq_two_mul_midpoint {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    klFun u₁ + klFun u₂ =
      2 * klFun (2⁻¹ * u₁ + 2⁻¹ * u₂) +
        (2⁻¹ * u₁ + 2⁻¹ * u₂) * klFun (u₁ / (2⁻¹ * u₁ + 2⁻¹ * u₂)) +
        (2⁻¹ * u₁ + 2⁻¹ * u₂) * klFun (u₂ / (2⁻¹ * u₁ + 2⁻¹ * u₂)) := by
  set m := 2⁻¹ * u₁ + 2⁻¹ * u₂
  rcases (show 0 ≤ m by positivity).eq_or_lt with hm0 | hm_pos
  · dsimp only [m] at hm0
    have h₁ : u₁ = 0 := by linarith
    have h₂ : u₂ = 0 := by linarith
    simp [m, h₁, h₂, klFun_zero]
    norm_num
  have hmul : ∀ u, 0 ≤ u →
      m * klFun (u / m) = u * Real.log u - u * Real.log m + m - u := fun u hu ↦ by
    rcases hu.eq_or_lt with rfl | hu_pos
    · simp [klFun_zero]
    · rw [klFun_apply, Real.log_div hu_pos.ne' hm_pos.ne']
      field_simp [hm_pos.ne']
  rw [hmul u₁ hu₁, hmul u₂ hu₂, klFun_apply, klFun_apply, klFun_apply]
  have h2m : 2 * m = u₁ + u₂ := by dsimp only [m]; ring
  have hm_log : 2 * (m * Real.log m) = (u₁ + u₂) * Real.log m := by rw [← mul_assoc, h2m]
  linarith

/-- **Kullback–Leibler midpoint parallelogram identity**: for any finite measures `μ₁`,
`μ₂`, and `ν` on a measurable space and midpoint `m = (2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂`,
`klDiv μ₁ ν + klDiv μ₂ ν = 2 * klDiv m ν + klDiv μ₁ m + klDiv μ₂ m`. -/
theorem klDiv_add_klDiv_eq_two_mul_midpoint_add (μ₁ μ₂ ν : Measure α)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν] :
    klDiv μ₁ ν + klDiv μ₂ ν =
      2 * klDiv ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) ν +
        klDiv μ₁ ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) +
        klDiv μ₂ ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) := by
  set m : Measure α := (2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂
  have hhalf_ne : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) ≠ 0 := by norm_num
  have hμ₁m : μ₁ ≪ m := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hle : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ₁ s ≤ m s := le_self_add
    exact (mul_eq_zero.mp (le_antisymm (hle.trans_eq hs) zero_le)).resolve_left hhalf_ne
  have hμ₂m : μ₂ ≪ m := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    have hle : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ₂ s ≤ m s := le_add_self
    exact (mul_eq_zero.mp (le_antisymm (hle.trans_eq hs) zero_le)).resolve_left hhalf_ne
  by_cases hac : μ₁ ≪ ν ∧ μ₂ ≪ ν
  swap
  · have hm_not_ac : ¬ m ≪ ν := fun hmν ↦ hac ⟨hμ₁m.trans hmν, hμ₂m.trans hmν⟩
    rw [klDiv_of_not_ac hm_not_ac]
    have hLHS : klDiv μ₁ ν + klDiv μ₂ ν = ∞ := by
      by_cases h₁ : μ₁ ≪ ν
      · have h₂ : ¬ μ₂ ≪ ν := fun h₂ ↦ hac ⟨h₁, h₂⟩
        simp [klDiv_of_not_ac h₂]
      · simp [klDiv_of_not_ac h₁]
    simp [hLHS]
  obtain ⟨h₁ν, h₂ν⟩ := hac
  have hmν : m ≪ ν := (h₁ν.smul_left _).add_left (h₂ν.smul_left _)
  have hwd : m = ν.withDensity (m.rnDeriv ν) := (Measure.withDensity_rnDeriv_eq m ν hmν).symm
  have h_kl₁ : klDiv μ₁ m =
      ∫⁻ x, m.rnDeriv ν x * ENNReal.ofReal (klFun (μ₁.rnDeriv m x).toReal) ∂ν := by
    let F : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (klFun (μ₁.rnDeriv m x).toReal)
    calc klDiv μ₁ m = ∫⁻ x, F x ∂m := klDiv_eq_lintegral_klFun_of_ac hμ₁m
      _ = ∫⁻ x, F x ∂(ν.withDensity (m.rnDeriv ν)) := congrArg (fun ξ ↦ ∫⁻ x, F x ∂ξ) hwd
      _ = ∫⁻ x, m.rnDeriv ν x * F x ∂ν :=
          lintegral_withDensity_eq_lintegral_mul ν (m.measurable_rnDeriv ν)
            (ENNReal.measurable_ofReal.comp (measurable_klFun.comp
              (μ₁.measurable_rnDeriv m).ennreal_toReal))
  have h_kl₂ : klDiv μ₂ m =
      ∫⁻ x, m.rnDeriv ν x * ENNReal.ofReal (klFun (μ₂.rnDeriv m x).toReal) ∂ν := by
    let F : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (klFun (μ₂.rnDeriv m x).toReal)
    calc klDiv μ₂ m = ∫⁻ x, F x ∂m := klDiv_eq_lintegral_klFun_of_ac hμ₂m
      _ = ∫⁻ x, F x ∂(ν.withDensity (m.rnDeriv ν)) := congrArg (fun ξ ↦ ∫⁻ x, F x ∂ξ) hwd
      _ = ∫⁻ x, m.rnDeriv ν x * F x ∂ν :=
          lintegral_withDensity_eq_lintegral_mul ν (m.measurable_rnDeriv ν)
            (ENNReal.measurable_ofReal.comp (measurable_klFun.comp
              (μ₂.measurable_rnDeriv m).ennreal_toReal))
  rw [klDiv_eq_lintegral_klFun_of_ac h₁ν, klDiv_eq_lintegral_klFun_of_ac h₂ν,
    klDiv_eq_lintegral_klFun_of_ac hmν, h_kl₁, h_kl₂,
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop),
    ← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • μ₁) ((2⁻¹ : ℝ≥0) • μ₂) ν,
    Measure.rnDeriv_smul_left' μ₁ ν (2⁻¹ : ℝ≥0),
    Measure.rnDeriv_smul_left' μ₂ ν (2⁻¹ : ℝ≥0),
    Measure.rnDeriv_mul_rnDeriv (κ := ν) hμ₁m,
    Measure.rnDeriv_mul_rnDeriv (κ := ν) hμ₂m,
    Measure.rnDeriv_lt_top μ₁ ν, Measure.rnDeriv_lt_top μ₂ ν,
    Measure.rnDeriv_lt_top m ν]
    with x hadd hsm₁ hsm₂ hchain₁ hchain₂ hfin₁ hfin₂ hfinm
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
    at hadd hsm₁ hsm₂ hchain₁ hchain₂
  simp only [Measure.coe_nnreal_smul] at hadd hsm₁ hsm₂ hchain₁ hchain₂
  set u₁ := (μ₁.rnDeriv ν x).toReal
  set u₂ := (μ₂.rnDeriv ν x).toReal
  set um := (m.rnDeriv ν x).toReal
  have hum_eq : um = 2⁻¹ * u₁ + 2⁻¹ * u₂ := by
    have h1 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ₁.rnDeriv ν x ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₁.ne
    have h2 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μ₂.rnDeriv ν x ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hfin₂.ne
    dsimp only [um, u₁, u₂]
    rw [hadd, hsm₁, hsm₂, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp
  rcases eq_or_ne (m.rnDeriv ν x) 0 with hm0 | hm_ne0
  · have hum0 : um = 0 := by simp [um, hm0]
    have h0₁ : 0 ≤ u₁ := ENNReal.toReal_nonneg
    have h0₂ : 0 ≤ u₂ := ENNReal.toReal_nonneg
    have hu₁0 : u₁ = 0 := by linarith
    have hu₂0 : u₂ = 0 := by linarith
    simp [hm0, hum0, hu₁0, hu₂0, klFun_zero]
    norm_num
  · have hum_pos : 0 < um := ENNReal.toReal_pos hm_ne0 hfinm.ne
    have hr1 : (μ₁.rnDeriv m x).toReal = u₁ / um := by
      have h := congrArg ENNReal.toReal hchain₁
      rw [ENNReal.toReal_mul] at h
      exact eq_div_of_mul_eq hum_pos.ne' h
    have hr2 : (μ₂.rnDeriv m x).toReal = u₂ / um := by
      have h := congrArg ENNReal.toReal hchain₂
      rw [ENNReal.toReal_mul] at h
      exact eq_div_of_mul_eq hum_pos.ne' h
    have hm_ofReal : m.rnDeriv ν x = ENNReal.ofReal um :=
      (ENNReal.ofReal_toReal hfinm.ne).symm
    have h_id := klFun_add_klFun_eq_two_mul_midpoint
      (ENNReal.toReal_nonneg (a := μ₁.rnDeriv ν x))
      (ENNReal.toReal_nonneg (a := μ₂.rnDeriv ν x))
    rw [← hum_eq] at h_id
    rw [hr1, hr2, hm_ofReal]
    have hkl₁ : 0 ≤ klFun u₁ := klFun_nonneg ENNReal.toReal_nonneg
    have hkl₂ : 0 ≤ klFun u₂ := klFun_nonneg ENNReal.toReal_nonneg
    have hklm : 0 ≤ klFun um := klFun_nonneg hum_pos.le
    have hklr₁ : 0 ≤ klFun (u₁ / um) :=
      klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hum_pos.le)
    have hklr₂ : 0 ≤ klFun (u₂ / um) :=
      klFun_nonneg (div_nonneg ENNReal.toReal_nonneg hum_pos.le)
    rw [← ENNReal.ofReal_add hkl₁ hkl₂, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hum_pos.le,
      ← ENNReal.ofReal_mul hum_pos.le,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two hklm) (mul_nonneg hum_pos.le hklr₁),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg zero_le_two hklm)
        (mul_nonneg hum_pos.le hklr₁)) (mul_nonneg hum_pos.le hklr₂),
      h_id]

end Parallelogram

/-! ### 5. Csiszár's $I$-projection theorem -/

section IProjection

private lemma tvDist_sq_le_four_mul_klDiv_midpoint_defect {μ₁ μ₂ ν : Measure α}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν]
    (h₁ : klDiv μ₁ ν ≠ ∞) (h₂ : klDiv μ₂ ν ≠ ∞) :
    let m : Measure α := (2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂
    tvDist μ₁ μ₂ ^ 2 ≤
      4 * ((klDiv μ₁ ν).toReal + (klDiv μ₂ ν).toReal - 2 * (klDiv m ν).toReal) := by
  intro m
  have hm_prob : IsProbabilityMeasure m := ⟨by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ring
    simp only [m, add_apply, smul_apply, measure_univ, ← add_smul, hhalf, one_smul]⟩
  have h_id := klDiv_add_klDiv_eq_two_mul_midpoint_add μ₁ μ₂ ν
  have hm_ne_top : klDiv m ν ≠ ∞ := fun htop ↦ by
    rw [htop] at h_id
    simp [h₁, h₂] at h_id
  have h1m_ne_top : klDiv μ₁ m ≠ ∞ := fun htop ↦ by
    rw [htop] at h_id
    simp [h₁, h₂] at h_id
  have h2m_ne_top : klDiv μ₂ m ≠ ∞ := fun htop ↦ by
    rw [htop] at h_id
    simp [h₁, h₂] at h_id
  have h_id_real : (klDiv μ₁ ν).toReal + (klDiv μ₂ ν).toReal =
      2 * (klDiv m ν).toReal + (klDiv μ₁ m).toReal + (klDiv μ₂ m).toReal := by
    have h := congrArg ENNReal.toReal h_id
    rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_add _ h2m_ne_top,
      ENNReal.toReal_add _ h1m_ne_top, ENNReal.toReal_mul] at h
    · simpa using h
    · exact ENNReal.mul_ne_top (by simp) hm_ne_top
    · exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hm_ne_top, h1m_ne_top⟩
  have h_pinsker₁ : tvDist μ₁ m ^ 2 ≤ 2 * (klDiv μ₁ m).toReal := by
    have h := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ₁) (ν := m)
    rw [← ofReal_tvDist, ← ENNReal.ofReal_pow tvDist_nonneg] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) h1m_ne_top) h
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul] at h'
    simpa using h'
  have h_pinsker₂ : tvDist μ₂ m ^ 2 ≤ 2 * (klDiv μ₂ m).toReal := by
    have h := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ₂) (ν := m)
    rw [← ofReal_tvDist, ← ENNReal.ofReal_pow tvDist_nonneg] at h
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) h2m_ne_top) h
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul] at h'
    simpa using h'
  have htri : tvDist μ₁ μ₂ ≤ tvDist μ₁ m + tvDist μ₂ m := by
    calc tvDist μ₁ μ₂ ≤ tvDist μ₁ m + tvDist m μ₂ := tvDist_triangle μ₁ m μ₂
      _ = tvDist μ₁ m + tvDist μ₂ m := by rw [tvDist_comm m μ₂]
  have hsq : tvDist μ₁ μ₂ ^ 2 ≤ 2 * (tvDist μ₁ m ^ 2 + tvDist μ₂ m ^ 2) := by
    calc tvDist μ₁ μ₂ ^ 2 ≤ (tvDist μ₁ m + tvDist μ₂ m) ^ 2 :=
          pow_le_pow_left₀ tvDist_nonneg htri 2
      _ ≤ 2 * (tvDist μ₁ m ^ 2 + tvDist μ₂ m ^ 2) := by
          nlinarith [sq_nonneg (tvDist μ₁ m - tvDist μ₂ m)]
  nlinarith [h_id_real, h_pinsker₁, h_pinsker₂]

private lemma tendsto_tvDist_of_klDiv_tendsto_iInf {ν : Measure α} [IsProbabilityMeasure ν]
    {A : Set (Measure α)} (hA_prob : ∀ μ ∈ A, IsProbabilityMeasure μ)
    (hA_conv : ∀ μ₁ ∈ A, ∀ μ₂ ∈ A, ∀ a b : ℝ≥0, a + b = 1 → a • μ₁ + b • μ₂ ∈ A)
    {μ_star : Measure α} (hμ_star : μ_star ∈ A)
    (h_min : ∀ μ ∈ A, klDiv μ_star ν ≤ klDiv μ ν) (h_fin : klDiv μ_star ν ≠ ∞)
    {μs : ℕ → Measure α} (hμs : ∀ n, μs n ∈ A)
    (h_lim : Tendsto (fun n ↦ klDiv (μs n) ν) atTop (𝓝 (⨅ μ ∈ A, klDiv μ ν))) :
    Tendsto (fun n ↦ tvDist (μs n) μ_star) atTop (𝓝 0) := by
  have hiInf_eq : (⨅ μ ∈ A, klDiv μ ν) = klDiv μ_star ν :=
    le_antisymm (iInf₂_le μ_star hμ_star) (le_iInf₂ h_min)
  rw [hiInf_eq] at h_lim
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2 / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  have hlt : klDiv μ_star ν < klDiv μ_star ν + ENNReal.ofReal (ε ^ 2 / 4) :=
    ENNReal.lt_add_right h_fin hδ.ne'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h_lim.eventually (Iio_mem_nhds hlt))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_lt : klDiv (μs n) ν < klDiv μ_star ν + ENNReal.ofReal (ε ^ 2 / 4) := hN n hn
  have hn_ne_top : klDiv (μs n) ν ≠ ∞ :=
    ne_top_of_lt (lt_of_lt_of_le hn_lt (le_top))
  have h_prob_n : IsProbabilityMeasure (μs n) := hA_prob (μs n) (hμs n)
  have h_prob_star : IsProbabilityMeasure μ_star := hA_prob μ_star hμ_star
  set m : Measure α := (2⁻¹ : ℝ≥0) • μs n + (2⁻¹ : ℝ≥0) • μ_star
  have hmA : m ∈ A := hA_conv (μs n) (hμs n) μ_star hμ_star 2⁻¹ 2⁻¹ (by ring)
  have hm_ge : klDiv μ_star ν ≤ klDiv m ν := h_min m hmA
  have hm_ne_top : klDiv m ν ≠ ∞ := by
    have hm_le := TauCeti.klDiv_smul_add_smul_le (μ := μs n) (ν := μ_star) (ρ := ν)
      (a := 2⁻¹) (b := 2⁻¹) (by ring)
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hn_ne_top,
        ENNReal.mul_ne_top (by simp) h_fin⟩) hm_le
  have hm_ge_real : (klDiv μ_star ν).toReal ≤ (klDiv m ν).toReal :=
    ENNReal.toReal_mono hm_ne_top hm_ge
  dsimp only [m] at hm_ge_real
  have hn_lt_real : (klDiv (μs n) ν).toReal < (klDiv μ_star ν).toReal + ε ^ 2 / 4 := by
    have h_real := ENNReal.toReal_strict_mono
      (ENNReal.add_ne_top.mpr ⟨h_fin, ENNReal.ofReal_ne_top⟩) hn_lt
    rwa [ENNReal.toReal_add h_fin ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h_real
  have hsq : tvDist (μs n) μ_star ^ 2 < ε ^ 2 := by
    have hdef := tvDist_sq_le_four_mul_klDiv_midpoint_defect (ν := ν) hn_ne_top h_fin
    dsimp only at hdef
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

/-- **Csiszár's $I$-projection theorem**: let `ν` be a probability measure on `α` and let
`A : Set (Measure α)` be a convex, total-variation-closed set of probability measures containing
at least one measure `μ₀` with `klDiv μ₀ ν ≠ ∞`. Then there exists a unique `μ_star ∈ A`
minimizing `μ ↦ klDiv μ ν` over `A`, and every minimizing sequence `μs` in `A` converges to
`μ_star` in total variation. -/
theorem existsUnique_klDiv_minimizer_of_convex_tvClosed {ν : Measure α}
    [IsProbabilityMeasure ν] {A : Set (Measure α)}
    (hA_prob : ∀ μ ∈ A, IsProbabilityMeasure μ)
    (hA_conv : ∀ μ₁ ∈ A, ∀ μ₂ ∈ A, ∀ a b : ℝ≥0, a + b = 1 → a • μ₁ + b • μ₂ ∈ A)
    (hA_closed : ∀ (μs : ℕ → Measure α) (μ : Measure α),
      (∀ n, μs n ∈ A) → IsProbabilityMeasure μ →
      Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0) → μ ∈ A)
    (hA_fin : ∃ μ₀ ∈ A, klDiv μ₀ ν ≠ ∞) :
    ∃ μ_star : Measure α,
      μ_star ∈ A ∧
      (∀ μ ∈ A, klDiv μ_star ν ≤ klDiv μ ν) ∧
      (∀ μ' ∈ A, (∀ μ ∈ A, klDiv μ' ν ≤ klDiv μ ν) → μ' = μ_star) ∧
      (∀ μs : ℕ → Measure α, (∀ n, μs n ∈ A) →
        Tendsto (fun n ↦ klDiv (μs n) ν) atTop (𝓝 (⨅ μ ∈ A, klDiv μ ν)) →
        Tendsto (fun n ↦ tvDist (μs n) μ_star) atTop (𝓝 0)) := by
  obtain ⟨μ₀, hμ₀, hμ₀_fin⟩ := hA_fin
  set d : ℝ≥0∞ := ⨅ μ ∈ A, klDiv μ ν
  have hd_ne_top : d ≠ ∞ := ne_top_of_le_ne_top hμ₀_fin (iInf₂_le μ₀ hμ₀)
  have hex_seq : ∀ n : ℕ, ∃ μ ∈ A, klDiv μ ν < d + ENNReal.ofReal (1 / (n + 1 : ℝ)) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : d < d + ENNReal.ofReal (1 / (n + 1 : ℝ)) :=
      ENNReal.lt_add_right hd_ne_top hpos.ne'
    simpa only [d, iInf_lt_iff, exists_prop] using hlt
  choose μs hμs_mem hμs_lt using hex_seq
  have hμs_prob : ∀ n, IsProbabilityMeasure (μs n) := fun n ↦ hA_prob (μs n) (hμs_mem n)
  have hμs_lim : Tendsto (fun n ↦ klDiv (μs n) ν) atTop (𝓝 d) := by
    have h_upper : Tendsto (fun n : ℕ ↦ d + ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 d) := by
      have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h_ofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h_inv
      simpa only [add_zero] using tendsto_const_nhds.add h_ofReal
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun n ↦ iInf₂_le (μs n) (hμs_mem n)) (fun n ↦ (hμs_lt n).le)
  have hcau : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, tvDist (μs m) (μs n) < ε := by
    intro ε hε
    have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2 / 8) := ENNReal.ofReal_pos.mpr (by positivity)
    have hlt : d < d + ENNReal.ofReal (ε ^ 2 / 8) := ENNReal.lt_add_right hd_ne_top hδ.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hμs_lim.eventually (Iio_mem_nhds hlt))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm_lt : klDiv (μs m) ν < d + ENNReal.ofReal (ε ^ 2 / 8) := hN m hm
    have hn_lt : klDiv (μs n) ν < d + ENNReal.ofReal (ε ^ 2 / 8) := hN n hn
    have hm_ne_top : klDiv (μs m) ν ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hm_lt le_top)
    have hn_ne_top : klDiv (μs n) ν ≠ ∞ := ne_top_of_lt (lt_of_lt_of_le hn_lt le_top)
    set mid : Measure α := (2⁻¹ : ℝ≥0) • μs m + (2⁻¹ : ℝ≥0) • μs n
    have hmidA : mid ∈ A := hA_conv (μs m) (hμs_mem m) (μs n) (hμs_mem n) 2⁻¹ 2⁻¹ (by ring)
    have hd_le_mid : d ≤ klDiv mid ν := iInf₂_le mid hmidA
    have hmid_ne_top : klDiv mid ν ≠ ∞ := by
      have hm_le := TauCeti.klDiv_smul_add_smul_le (μ := μs m) (ν := μs n) (ρ := ν)
        (a := 2⁻¹) (b := 2⁻¹) (by ring)
      exact ne_top_of_le_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) hm_ne_top,
          ENNReal.mul_ne_top (by simp) hn_ne_top⟩) hm_le
    have hd_real : d.toReal ≤ (klDiv mid ν).toReal := ENNReal.toReal_mono hmid_ne_top hd_le_mid
    dsimp only [mid] at hd_real
    have hm_real : (klDiv (μs m) ν).toReal < d.toReal + ε ^ 2 / 8 := by
      have h := ENNReal.toReal_strict_mono
        (ENNReal.add_ne_top.mpr ⟨hd_ne_top, ENNReal.ofReal_ne_top⟩) hm_lt
      rwa [ENNReal.toReal_add hd_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h
    have hn_real : (klDiv (μs n) ν).toReal < d.toReal + ε ^ 2 / 8 := by
      have h := ENNReal.toReal_strict_mono
        (ENNReal.add_ne_top.mpr ⟨hd_ne_top, ENNReal.ofReal_ne_top⟩) hn_lt
      rwa [ENNReal.toReal_add hd_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h
    have hsq : tvDist (μs m) (μs n) ^ 2 < ε ^ 2 := by
      have hdef := tvDist_sq_le_four_mul_klDiv_midpoint_defect (ν := ν) hm_ne_top hn_ne_top
      dsimp only at hdef
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨μ_star, hμ_star_prob, hμ_star_tendsto⟩ :=
    exists_probabilityMeasure_tendsto_tvDist_of_cauchy hcau
  have hμ_star_mem : μ_star ∈ A := hA_closed μs μ_star hμs_mem hμ_star_prob hμ_star_tendsto
  have hμ_star_le_d : klDiv μ_star ν ≤ d := by
    have hlsc := klDiv_le_liminf_left_of_tendsto_tvDist (ν := ν) hμ_star_tendsto
    rwa [hμs_lim.liminf_eq] at hlsc
  have h_min : ∀ μ ∈ A, klDiv μ_star ν ≤ klDiv μ ν := fun μ hμ ↦
    hμ_star_le_d.trans (iInf₂_le μ hμ)
  have hμ_star_fin : klDiv μ_star ν ≠ ∞ := ne_top_of_le_ne_top hd_ne_top hμ_star_le_d
  have h_uniq : ∀ μ' ∈ A, (∀ μ ∈ A, klDiv μ' ν ≤ klDiv μ ν) → μ' = μ_star :=
    fun μ' hμ' hμ'_min ↦ by
      have h_prob' : IsProbabilityMeasure μ' := hA_prob μ' hμ'
      have h_eq_d : klDiv μ' ν = klDiv μ_star ν :=
        le_antisymm (hμ'_min μ_star hμ_star_mem) (h_min μ' hμ')
      have h_fin' : klDiv μ' ν ≠ ∞ := h_eq_d ▸ hμ_star_fin
      set mid : Measure α := (2⁻¹ : ℝ≥0) • μ' + (2⁻¹ : ℝ≥0) • μ_star
      have hmid_mem : mid ∈ A := hA_conv μ' hμ' μ_star hμ_star_mem 2⁻¹ 2⁻¹ (by ring)
      have hmid_eq : klDiv mid ν =
          (2⁻¹ : ℝ≥0) * klDiv μ' ν + (2⁻¹ : ℝ≥0) * klDiv μ_star ν := by
        refine le_antisymm
          (TauCeti.klDiv_smul_add_smul_le (a := 2⁻¹) (b := 2⁻¹) (by ring)) ?_
        have h1 : (2⁻¹ : ℝ≥0) * klDiv μ' ν + (2⁻¹ : ℝ≥0) * klDiv μ_star ν = klDiv μ_star ν := by
          rw [h_eq_d, ← add_mul, ← ENNReal.coe_add]
          have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ring
          rw [hhalf, ENNReal.coe_one, one_mul]
        rw [h1]
        exact h_min mid hmid_mem
      exact (TauCeti.klDiv_smul_add_smul_eq_iff (by norm_num) (by norm_num) (by ring)
        h_fin' hμ_star_fin).mp hmid_eq
  refine ⟨μ_star, hμ_star_mem, h_min, h_uniq, fun μs' hμs' hlim' ↦ ?_⟩
  exact tendsto_tvDist_of_klDiv_tendsto_iInf hA_prob hA_conv hμ_star_mem h_min hμ_star_fin
    hμs' hlim'

end IProjection

/-! ### 6. Domain-authentic non-vacuity witness on `Bool` -/

section Witnesses

/-- **Biased coin $I$-projection witness**: on `Bool`, the uniform Bernoulli reference
distribution `ν = 2⁻¹ • δ_false + 2⁻¹ • δ_true` and the convex total-variation-closed constraint
set `A = {μ | IsProbabilityMeasure μ ∧ 3 / 4 ≤ μ.real {true}}` satisfy all hypotheses of
`existsUnique_klDiv_minimizer_of_convex_tvClosed`, yielding a unique $I$-projection `μ_star ∈ A`
with `0 < klDiv μ_star ν < ∞`. -/
theorem exists_klDiv_minimizer_bool_witness :
    let ν : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true
    let A : Set (Measure Bool) :=
      {μ : Measure Bool | IsProbabilityMeasure μ ∧ (3 / 4 : ℝ) ≤ μ.real {true}}
    ∃ μ_star : Measure Bool,
      μ_star ∈ A ∧
      (∀ μ ∈ A, klDiv μ_star ν ≤ klDiv μ ν) ∧
      (∀ μ' ∈ A, (∀ μ ∈ A, klDiv μ' ν ≤ klDiv μ ν) → μ' = μ_star) ∧
      0 < klDiv μ_star ν ∧
      klDiv μ_star ν < ∞ := by
  intro ν A
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ring
    simp only [ν, add_apply, smul_apply, measure_univ, ← add_smul, hhalf, one_smul]⟩
  have hA_prob : ∀ μ ∈ A, IsProbabilityMeasure μ := fun _ h ↦ h.1
  have hA_conv : ∀ μ₁ ∈ A, ∀ μ₂ ∈ A, ∀ a b : ℝ≥0, a + b = 1 → a • μ₁ + b • μ₂ ∈ A := by
    rintro μ₁ ⟨hμ₁, h1⟩ μ₂ ⟨hμ₂, h2⟩ a b hab
    refine ⟨⟨?_⟩, ?_⟩
    · simp only [add_apply, smul_apply, measure_univ, ← add_smul, hab, one_smul]
    · have hab_real : (a : ℝ) + b = 1 := by exact_mod_cast hab
      have h_eq : (a • μ₁ + b • μ₂).real {true} =
          (a : ℝ) * μ₁.real {true} + (b : ℝ) * μ₂.real {true} := by
        simp only [Measure.real, add_apply]
        rw [ENNReal.toReal_add (measure_ne_top (a • μ₁) _) (measure_ne_top (b • μ₂) _),
          smul_apply, smul_apply, ENNReal.toReal_smul, ENNReal.toReal_smul,
          NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
      rw [h_eq]
      nlinarith [a.coe_nonneg, b.coe_nonneg]
  have hA_closed : ∀ (μs : ℕ → Measure Bool) (μ : Measure Bool),
      (∀ n, μs n ∈ A) → IsProbabilityMeasure μ →
      Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0) → μ ∈ A := by
    intro μs μ hμs hμ_prob hlim
    refine ⟨hμ_prob, ?_⟩
    have hle : ∀ n, (3 / 4 : ℝ) - tvDist (μs n) μ ≤ μ.real {true} := fun n ↦ by
      have h_prob_n := (hμs n).1
      have h_tv := abs_measureReal_sub_le_tvDist (μ := μs n) (ν := μ)
        (measurableSet_singleton true)
      have h1 := (abs_le.mp h_tv).2
      linarith [(hμs n).2]
    have h_lim_l : Tendsto (fun n ↦ (3 / 4 : ℝ) - tvDist (μs n) μ) atTop (𝓝 (3 / 4 : ℝ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim
    exact le_of_tendsto h_lim_l (Eventually.of_forall hle)
  have hA_fin : ∃ μ₀ ∈ A, klDiv μ₀ ν ≠ ∞ := by
    let μ₀ : Measure Bool := Measure.dirac true
    have hμ₀_mem : μ₀ ∈ A := ⟨inferInstance, by
      simp [μ₀, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton true)]
      norm_num⟩
    have hμ₀_ac : μ₀ ≪ ν := Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ by
      by_cases htrue : true ∈ s
      · have hle : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s ≤ ν s := le_add_self
        rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem htrue, Pi.one_apply, mul_one] at hle
        simp [hνs] at hle
      · simp [μ₀, Measure.dirac_apply' _ hs, htrue]
    have hμ₀_fin : klDiv μ₀ ν ≠ ∞ := klDiv_ne_top hμ₀_ac Integrable.of_finite
    exact ⟨μ₀, hμ₀_mem, hμ₀_fin⟩
  obtain ⟨μ_star, hμ_star_mem, hμ_star_min, hμ_star_uniq, -⟩ :=
    existsUnique_klDiv_minimizer_of_convex_tvClosed hA_prob hA_conv hA_closed hA_fin
  obtain ⟨μ₀, hμ₀_mem, hμ₀_fin⟩ := hA_fin
  have h_prob_star : IsProbabilityMeasure μ_star := hμ_star_mem.1
  have h_pos : 0 < klDiv μ_star ν := by
    rw [pos_iff_ne_zero, ne_eq, klDiv_eq_zero_iff]
    intro heq
    have hreal : μ_star.real {true} = ν.real {true} := by rw [heq]
    have hν_true : ν.real {true} = 2⁻¹ := by
      simp [ν, Measure.real, Measure.dirac_apply' _ (measurableSet_singleton true)]
    linarith [hμ_star_mem.2]
  have h_lt_top : klDiv μ_star ν < ∞ :=
    (lt_of_le_of_lt (hμ_star_min μ₀ hμ₀_mem) hμ₀_fin.lt_top)
  exact ⟨μ_star, hμ_star_mem, hμ_star_min, hμ_star_uniq, h_pos, h_lt_top⟩

end Witnesses

end InformationTheory
