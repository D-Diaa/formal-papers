module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Group.Convolution

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.UrysohnsLemma
import PaperLib.Analysis.Fourier.RieszProduct

/-!
# Rajchman Measures and Sets of Multiplicity on the Additive Circle

Theory of Rajchman measures, iterated self-convolutions, $M_0$-sets, and trigonometric sets of
multiplicity and uniqueness on the compact additive circle `AddCircle T = ℝ / ℤ • T` (`0 < T`).

A finite Borel measure `μ` on `AddCircle T` is *Rajchman* if its Fourier–Stieltjes coefficients
$\widehat{\mu}(n) = \int_{\mathbb{T}} e^{-2\pi i n t / T}\,d\mu(t)$ vanish as $|n| \to \infty$.
By the Riemann–Lebesgue lemma and the Radon–Nikodym theorem, every finite measure absolutely
continuous with respect to normalized Haar measure `haarAddCircle` is Rajchman; more generally,
any finite measure admitting a Rajchman convolution power is itself Rajchman. Finally, every
closed $M_0$-set (supporting a nonzero Rajchman measure) is a set of multiplicity for trigonometric
series.

## Main declarations

* `AddCircle.iteratedConv`, `AddCircle.isFiniteMeasure_iteratedConv`,
  `AddCircle.isProbabilityMeasure_iteratedConv`, `AddCircle.fourierCoeff_conv`,
  `AddCircle.fourierCoeff_iteratedConv`: $(d + 1)$-fold iterated self-convolution of Borel
  measures on `AddCircle T` and multiplicativity of Fourier–Stieltjes coefficients.
* `AddCircle.IsRajchmanMeasure`, `AddCircle.isRajchmanMeasure_iff`,
  `AddCircle.IsRajchmanMeasure.tendsto_fourier`,
  `AddCircle.IsRajchmanMeasure.tendsto_integral_mul_fourier`: Rajchman measures on `AddCircle T`
  and stability under multiplication by continuous functions.
* `AddCircle.tendsto_fourierCoeff_cofinite`, `AddCircle.isRajchmanMeasure_of_ac_haarAddCircle`,
  `AddCircle.isRajchmanMeasure_of_ac_volume`, `AddCircle.isRajchmanMeasure_of_iteratedConv`:
  Riemann–Lebesgue lemma on `AddCircle T`, Rajchman property for absolutely continuous measures,
  and inheritance from iterated self-convolutions.
* `AddCircle.IsSetOfMultiplicity`, `AddCircle.IsSetOfUniqueness`, `AddCircle.isSetOfUniqueness_iff`,
  `AddCircle.IsM0Set`, `AddCircle.IsM0Set.isSetOfMultiplicity`,
  `AddCircle.IsSetOfUniqueness.not_isM0Set_of_isClosed`: trigonometric sets of multiplicity and
  uniqueness, $M_0$-sets, and the theorem that every closed $M_0$-set is a set of multiplicity.
* `AddCircle.isRajchmanMeasure_haarAddCircle`, `AddCircle.isRajchmanMeasure_volume`,
  `AddCircle.isM0Set_univ`, `AddCircle.not_isRajchmanMeasure_dirac`: basic examples and
  non-examples.
-/

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

namespace AddCircle

section IteratedConv

variable {T : ℝ} [Fact (0 < T)]

/-- The `(d + 1)`-fold convolution product of a Borel measure `μ` on `AddCircle T` with itself,
defined recursively by `iteratedConv 0 μ = μ` and `iteratedConv (d + 1) μ = (iteratedConv d μ) ∗ μ`.
Here `d` counts the number of convolution signs `∗`. -/
@[expose] public noncomputable def iteratedConv :
    ℕ → Measure (AddCircle T) → Measure (AddCircle T)
  | 0, μ => μ
  | d + 1, μ => (iteratedConv d μ) ∗ μ

omit [Fact (0 < T)] in
@[simp]
public theorem iteratedConv_zero (μ : Measure (AddCircle T)) : iteratedConv 0 μ = μ := rfl

omit [Fact (0 < T)] in
@[simp]
public theorem iteratedConv_succ (d : ℕ) (μ : Measure (AddCircle T)) :
    iteratedConv (d + 1) μ = (iteratedConv d μ) ∗ μ := rfl

omit [Fact (0 < T)] in
/-- Every iterated self-convolution of a finite Borel measure on `AddCircle T` is finite. -/
public instance isFiniteMeasure_iteratedConv (d : ℕ) (μ : Measure (AddCircle T))
    [IsFiniteMeasure μ] : IsFiniteMeasure (iteratedConv d μ) := by
  induction d with
  | zero => exact ‹IsFiniteMeasure μ›
  | succ d ih =>
    rw [iteratedConv_succ]
    infer_instance

omit [Fact (0 < T)] in
/-- Every iterated self-convolution of a Borel probability measure on `AddCircle T` is a
probability measure. -/
public instance isProbabilityMeasure_iteratedConv (d : ℕ) (μ : Measure (AddCircle T))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (iteratedConv d μ) := by
  induction d with
  | zero => exact ‹IsProbabilityMeasure μ›
  | succ d ih =>
    rw [iteratedConv_succ]
    infer_instance

omit [Fact (0 < T)] in
private lemma fourier_apply_add (n : ℤ) (x y : AddCircle T) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp_rw [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

/-- The Fourier–Stieltjes coefficients of an additive convolution of two finite Borel measures on
`AddCircle T` factor as the product of their individual Fourier–Stieltjes coefficients. -/
public theorem fourierCoeff_conv (μ ν : Measure (AddCircle T))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℤ) :
    ∫ t : AddCircle T, fourier (-n) t ∂(μ ∗ ν) =
      (∫ t : AddCircle T, fourier (-n) t ∂μ) * (∫ t : AddCircle T, fourier (-n) t ∂ν) := by
  rw [Measure.conv, integral_map (by fun_prop) (map_continuous (fourier (-n))).aestronglyMeasurable]
  simp_rw [fourier_apply_add]
  have hint : Integrable (fun p : AddCircle T × AddCircle T ↦ fourier (-n) p.1 * fourier (-n) p.2)
      (μ.prod ν) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [integral_prod _ hint]
  simp_rw [integral_const_mul, integral_mul_const]

/-- The `n`-th Fourier–Stieltjes coefficient of the `(d + 1)`-fold self-convolution
`iteratedConv d μ` is the `(d + 1)`-st power of the `n`-th Fourier–Stieltjes coefficient of `μ`. -/
public theorem fourierCoeff_iteratedConv (d : ℕ) (μ : Measure (AddCircle T)) [IsFiniteMeasure μ]
    (n : ℤ) :
    ∫ t : AddCircle T, fourier (-n) t ∂(iteratedConv d μ) =
      (∫ t : AddCircle T, fourier (-n) t ∂μ) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [iteratedConv_succ, fourierCoeff_conv, ih, ← pow_succ]

end IteratedConv

section Rajchman

variable {T : ℝ} [Fact (0 < T)]

/-- A finite Borel measure `μ` on `AddCircle T` is a *Rajchman measure* if its Fourier–Stieltjes
coefficients `n ↦ ∫ t, fourier (-n) t ∂μ` tend to `0` along the cofinite filter on `ℤ`. -/
@[expose] public def IsRajchmanMeasure (μ : Measure (AddCircle T)) : Prop :=
  IsFiniteMeasure μ ∧ Tendsto (fun n : ℤ ↦ ∫ t : AddCircle T, fourier (-n) t ∂μ) cofinite (𝓝 0)

omit [Fact (0 < T)] in
public theorem isRajchmanMeasure_iff {μ : Measure (AddCircle T)} :
    IsRajchmanMeasure μ ↔
      IsFiniteMeasure μ ∧
        Tendsto (fun n : ℤ ↦ ∫ t : AddCircle T, fourier (-n) t ∂μ) cofinite (𝓝 0) :=
  Iff.rfl

omit [Fact (0 < T)] in
public theorem IsRajchmanMeasure.isFiniteMeasure {μ : Measure (AddCircle T)}
    (hμ : IsRajchmanMeasure μ) : IsFiniteMeasure μ :=
  hμ.1

omit [Fact (0 < T)] in
public theorem IsRajchmanMeasure.tendsto_fourier {μ : Measure (AddCircle T)}
    (hμ : IsRajchmanMeasure μ) :
    Tendsto (fun n : ℤ ↦ ∫ t : AddCircle T, fourier (-n) t ∂μ) cofinite (𝓝 0) :=
  hμ.2

omit [Fact (0 < T)] in
private lemma fourier_norm_apply (n : ℤ) (t : AddCircle T) : ‖fourier n t‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private lemma integrable_of_cont {μ : Measure (AddCircle T)} [IsFiniteMeasure μ]
    {f : AddCircle T → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma tendsto_fourierCoeff_fourier (m : ℤ) :
    Tendsto (fun n : ℤ ↦ fourierCoeff (T := T) (fourier m) n) cofinite (𝓝 0) := by
  rw [tendsto_nhds]
  intro U hU h0U
  rw [mem_cofinite]
  refine (Set.finite_singleton m).subset fun n hn ↦ ?_
  by_contra hnm
  have hne : n ≠ m := hnm
  rw [Set.mem_compl_iff, Set.mem_preimage, fourierCoeff_fourier, Pi.single_apply,
    ite_eq_right (fun h : n = m ↦ absurd h hne)] at hn
  exact hn h0U

private lemma tendsto_fourierCoeff_of_mem_span
    {g : C(AddCircle T, ℂ)} (hg : g ∈ Submodule.span ℂ (Set.range (fourier (T := T)))) :
    Tendsto (fun n : ℤ ↦ fourierCoeff g n) cofinite (𝓝 0) := by
  induction hg using Submodule.span_induction with
  | mem _ hx =>
    rcases hx with ⟨m, rfl⟩
    exact tendsto_fourierCoeff_fourier m
  | zero =>
    have hzero : (fun n : ℤ ↦ fourierCoeff (⇑(0 : C(AddCircle T, ℂ))) n) = fun _ ↦ 0 := by
      ext n
      simp [fourierCoeff]
    rw [hzero]
    exact tendsto_const_nhds
  | add x y _ _ ihx ihy =>
    have hadd : (fun n : ℤ ↦ fourierCoeff (⇑(x + y)) n) =
        fun n ↦ fourierCoeff x n + fourierCoeff y n := by
      ext n
      exact congr_fun (fourierCoeff.add (integrable_of_cont x.continuous)
        (integrable_of_cont y.continuous)) n
    rw [hadd]
    simpa only [add_zero] using ihx.add ihy
  | smul c x _ ihx =>
    have hsmul : (fun n : ℤ ↦ fourierCoeff (⇑(c • x)) n) = fun n ↦ c * fourierCoeff x n := by
      ext n
      exact fourierCoeff.const_smul x c n
    rw [hsmul]
    simpa only [mul_zero] using tendsto_const_nhds.mul ihx

/-- **Riemann–Lebesgue lemma on `AddCircle T`**: for any `haarAddCircle`-integrable function
`f : AddCircle T → ℂ`, its Fourier coefficients `fourierCoeff f n` tend to `0` along `cofinite`. -/
public theorem tendsto_fourierCoeff_cofinite {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) :
    Tendsto (fun n : ℤ ↦ fourierCoeff f n) cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hmemLp : MemLp f 1 haarAddCircle := memLp_one_iff_integrable.mpr hf
  let F : Lp ℂ 1 haarAddCircle := hmemLp.toLp f
  have hF_mem : F ∈ (Submodule.span ℂ (Set.range (@fourierLp T _ 1 _))).topologicalClosure := by
    rw [span_fourierLp_closure_eq_top (by norm_num)]
    exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hF_mem
  obtain ⟨G, hG_span, hFG⟩ := hF_mem (ε / 2) (half_pos hε)
  have hmap : Submodule.map (ContinuousMap.toLp 1 haarAddCircle ℂ :
      C(AddCircle T, ℂ) →L[ℂ] Lp ℂ 1 haarAddCircle).toLinearMap
      (Submodule.span ℂ (Set.range (@fourier T))) =
      Submodule.span ℂ (Set.range (@fourierLp T _ 1 _)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [← hmap, SetLike.mem_coe, Submodule.mem_map] at hG_span
  obtain ⟨g, hg_span, rfl⟩ := hG_span
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.mp
    (tendsto_fourierCoeff_of_mem_span hg_span) (ε / 2) (half_pos hε)] with n hn
  have hF_coeff : fourierCoeff f n = fourierCoeff F n :=
    congr_fun (fourierCoeff_congr_ae hmemLp.coeFn_toLp).symm n
  have hG_coeff : fourierCoeff (ContinuousMap.toLp 1 haarAddCircle ℂ g) n = fourierCoeff g n :=
    congr_fun (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp haarAddCircle g)) n
  have hbound : ‖fourierCoeff F n - fourierCoeff (ContinuousMap.toLp 1 haarAddCircle ℂ g) n‖ ≤
      dist F (ContinuousMap.toLp 1 haarAddCircle ℂ g) := by
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    have hsub :
        (fun t : AddCircle T ↦
          fourier (-n) t * ((F - ContinuousMap.toLp 1 haarAddCircle ℂ g) t)) =ᵐ[haarAddCircle]
        fun t : AddCircle T ↦
          fourier (-n) t * F t - fourier (-n) t * (ContinuousMap.toLp 1 haarAddCircle ℂ g) t := by
      filter_upwards [Lp.coeFn_sub F (ContinuousMap.toLp 1 haarAddCircle ℂ g)] with t ht
      rw [ht, Pi.sub_apply, mul_sub]
    have hdiff : fourierCoeff F n - fourierCoeff (ContinuousMap.toLp 1 haarAddCircle ℂ g) n =
        ∫ t : AddCircle T,
          fourier (-n) t * ((F - ContinuousMap.toLp 1 haarAddCircle ℂ g) t) ∂haarAddCircle := by
      rw [integral_congr_ae hsub]
      simp_rw [fourierCoeff, smul_eq_mul]
      exact (integral_sub
        (by simpa [smul_eq_mul] using ((Lp.memLp F).integrable le_rfl).fourier_smul (-n))
        (by simpa [smul_eq_mul] using
          ((Lp.memLp (ContinuousMap.toLp 1 haarAddCircle ℂ g)).integrable le_rfl).fourier_smul (-n))
        ).symm
    rw [hdiff]
    calc ‖∫ t : AddCircle T,
            fourier (-n) t * ((F - ContinuousMap.toLp 1 haarAddCircle ℂ g) t) ∂haarAddCircle‖
        ≤ ∫ t : AddCircle T,
            ‖fourier (-n) t * ((F - ContinuousMap.toLp 1 haarAddCircle ℂ g) t)‖ ∂haarAddCircle :=
          norm_integral_le_integral_norm _
      _ = ∫ t : AddCircle T,
            ‖(F - ContinuousMap.toLp 1 haarAddCircle ℂ g) t‖ ∂haarAddCircle := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [norm_mul, fourier_norm_apply, one_mul]
  calc ‖fourierCoeff f n‖
      = ‖(fourierCoeff F n - fourierCoeff (ContinuousMap.toLp 1 haarAddCircle ℂ g) n) +
          fourierCoeff g n‖ := by rw [hF_coeff, hG_coeff, sub_add_cancel]
    _ ≤ ‖fourierCoeff F n - fourierCoeff (ContinuousMap.toLp 1 haarAddCircle ℂ g) n‖ +
          ‖fourierCoeff g n‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hbound.trans_lt hFG) hn
    _ = ε := add_halves ε

/-- Every finite Borel measure on `AddCircle T` that is absolutely continuous with respect to
normalized Haar measure `haarAddCircle` is a Rajchman measure. -/
public theorem isRajchmanMeasure_of_ac_haarAddCircle {μ : Measure (AddCircle T)}
    [IsFiniteMeasure μ] (hμ : μ ≪ haarAddCircle) : IsRajchmanMeasure μ := by
  refine ⟨‹IsFiniteMeasure μ›, ?_⟩
  let f : AddCircle T → ℂ := fun t ↦ ((μ.rnDeriv haarAddCircle t).toReal : ℂ)
  have hf_int : Integrable f haarAddCircle :=
    (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := haarAddCircle)).ofReal
  have heq : (fun n : ℤ ↦ ∫ t : AddCircle T, fourier (-n) t ∂μ) =
      fun n : ℤ ↦ fourierCoeff f n := by
    ext n
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ haarAddCircle hμ]
    rw [integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv μ haarAddCircle) (Measure.rnDeriv_lt_top μ haarAddCircle)]
    simp [fourierCoeff, f, Complex.real_smul, mul_comm]
  rw [heq]
  exact tendsto_fourierCoeff_cofinite hf_int

/-- Every finite Borel measure on `AddCircle T` that is absolutely continuous with respect to
`volume` is a Rajchman measure. -/
public theorem isRajchmanMeasure_of_ac_volume {μ : Measure (AddCircle T)} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) : IsRajchmanMeasure μ := by
  refine isRajchmanMeasure_of_ac_haarAddCircle (hμ.trans ?_)
  rw [volume_eq_smul_haarAddCircle]
  exact Measure.AbsolutelyContinuous.rfl.smul_left _

/-- If some `(d + 1)`-fold self-convolution `iteratedConv d μ` of a finite Borel measure `μ` is
Rajchman, then `μ` itself is a Rajchman measure. -/
public theorem isRajchmanMeasure_of_iteratedConv {d : ℕ} {μ : Measure (AddCircle T)}
    [IsFiniteMeasure μ] (h : IsRajchmanMeasure (iteratedConv d μ)) : IsRajchmanMeasure μ := by
  refine ⟨‹IsFiniteMeasure μ›, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpow : Tendsto (fun n : ℤ ↦ ‖∫ t : AddCircle T, fourier (-n) t ∂μ‖ ^ (d + 1))
      cofinite (𝓝 0) := by
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp h.tendsto_fourier
    convert hnorm using 2
    rw [fourierCoeff_iteratedConv, norm_pow]
  rw [NormedAddGroup.tendsto_nhds_zero] at hpow ⊢
  intro ε hε
  filter_upwards [hpow (ε ^ (d + 1)) (pow_pos hε (d + 1))] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  by_contra hle
  push Not at hle
  exact not_lt_of_ge (pow_le_pow_left₀ hε.le hle (d + 1)) hn

/-- Multiplying a Rajchman measure `μ` by any continuous complex-valued function `φ` preserves
decay of Fourier–Stieltjes coefficients along `cofinite`. -/
public theorem IsRajchmanMeasure.tendsto_integral_mul_fourier {μ : Measure (AddCircle T)}
    (hμ : IsRajchmanMeasure μ) (φ : C(AddCircle T, ℂ)) :
    Tendsto (fun n : ℤ ↦ ∫ s : AddCircle T, φ s * fourier (-n) s ∂μ) cofinite (𝓝 0) := by
  have : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hspan : ∀ ψ ∈ Submodule.span ℂ (Set.range (fourier (T := T))),
      Tendsto (fun n : ℤ ↦ ∫ s : AddCircle T, ψ s * fourier (-n) s ∂μ) cofinite (𝓝 0) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨m, rfl⟩
      have heq : (fun n : ℤ ↦ ∫ s : AddCircle T, fourier m s * fourier (-n) s ∂μ) =
          fun n : ℤ ↦ ∫ s : AddCircle T, fourier (-(n - m)) s ∂μ := by
        ext n
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [← fourier_add]
        congr 2
        ring
      rw [heq]
      exact hμ.tendsto_fourier.comp (sub_left_injective.tendsto_cofinite)
    | zero =>
      have hzero : (fun n : ℤ ↦ ∫ s : AddCircle T, (0 : C(AddCircle T, ℂ)) s * fourier (-n) s ∂μ) =
          fun _ ↦ 0 := by
        ext n
        simp
      rw [hzero]
      exact tendsto_const_nhds
    | add x y _ _ ihx ihy =>
      have hadd : (fun n : ℤ ↦ ∫ s : AddCircle T, (x + y) s * fourier (-n) s ∂μ) =
          fun n ↦ (∫ s, x s * fourier (-n) s ∂μ) + (∫ s, y s * fourier (-n) s ∂μ) := by
        ext n
        simp_rw [ContinuousMap.coe_add, Pi.add_apply, add_mul]
        exact integral_add (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop))
      rw [hadd]
      simpa only [add_zero] using ihx.add ihy
    | smul c x _ ihx =>
      have hsmul : (fun n : ℤ ↦ ∫ s : AddCircle T, (c • x) s * fourier (-n) s ∂μ) =
          fun n ↦ c * ∫ s, x s * fourier (-n) s ∂μ := by
        ext n
        simp_rw [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _
      rw [hsmul]
      simpa only [mul_zero] using tendsto_const_nhds.mul ihx
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hcl : φ ∈ (Submodule.span ℂ (Set.range (fourier (T := T)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hcl
  have hpos : 0 < ε / (2 * (μ.real Set.univ + 1)) := by positivity
  obtain ⟨ψ, hψ_span, hφψ⟩ := hcl (ε / (2 * (μ.real Set.univ + 1))) hpos
  filter_upwards [NormedAddGroup.tendsto_nhds_zero.mp (hspan ψ hψ_span) (ε / 2) (half_pos hε)]
    with n hn
  have hdiff : ‖(∫ s : AddCircle T, φ s * fourier (-n) s ∂μ) -
      (∫ s : AddCircle T, ψ s * fourier (-n) s ∂μ)‖ < ε / 2 := by
    rw [← integral_sub (integrable_of_cont (by fun_prop)) (integrable_of_cont (by fun_prop))]
    calc ‖∫ s : AddCircle T, (φ s * fourier (-n) s - ψ s * fourier (-n) s) ∂μ‖
        ≤ ∫ s : AddCircle T, ‖φ s * fourier (-n) s - ψ s * fourier (-n) s‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : AddCircle T, ‖φ - ψ‖ ∂μ := by
          refine integral_mono
            (integrable_of_cont (by fun_prop :
              Continuous fun s : AddCircle T ↦ φ s * fourier (-n) s - ψ s * fourier (-n) s)).norm
            (integrable_const (μ := μ) ‖φ - ψ‖) fun s ↦ ?_
          rw [← sub_mul, norm_mul, fourier_norm_apply, mul_one]
          exact (φ - ψ).norm_coe_le_norm s
      _ = μ.real Set.univ * ‖φ - ψ‖ := by simp [integral_const]
      _ < (μ.real Set.univ + 1) * (ε / (2 * (μ.real Set.univ + 1))) := by
          rw [dist_eq_norm] at hφψ
          have h1 : μ.real Set.univ < μ.real Set.univ + 1 := lt_add_one _
          have hμ_nonneg : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
          nlinarith [norm_nonneg (φ - ψ)]
      _ = ε / 2 := by
          have hne : μ.real Set.univ + 1 ≠ 0 := by positivity
          field_simp [hne]
  calc ‖∫ s : AddCircle T, φ s * fourier (-n) s ∂μ‖
      = ‖((∫ s, φ s * fourier (-n) s ∂μ) - (∫ s, ψ s * fourier (-n) s ∂μ)) +
          (∫ s, ψ s * fourier (-n) s ∂μ)‖ := by rw [sub_add_cancel]
    _ ≤ ‖(∫ s, φ s * fourier (-n) s ∂μ) - (∫ s, ψ s * fourier (-n) s ∂μ)‖ +
          ‖∫ s, ψ s * fourier (-n) s ∂μ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff hn
    _ = ε := add_halves ε

/-- Normalized Haar measure `haarAddCircle` is a Rajchman measure. -/
public theorem isRajchmanMeasure_haarAddCircle : IsRajchmanMeasure (haarAddCircle (T := T)) :=
  isRajchmanMeasure_of_ac_haarAddCircle Measure.AbsolutelyContinuous.rfl

/-- Lebesgue `volume` on `AddCircle T` is a Rajchman measure. -/
public theorem isRajchmanMeasure_volume : IsRajchmanMeasure (volume : Measure (AddCircle T)) :=
  isRajchmanMeasure_of_ac_volume Measure.AbsolutelyContinuous.rfl

omit [Fact (0 < T)] in
/-- No Dirac point mass on `AddCircle T` is a Rajchman measure. -/
public theorem not_isRajchmanMeasure_dirac (x : AddCircle T) :
    ¬ IsRajchmanMeasure (Measure.dirac x) := by
  intro h
  have hnorm : Tendsto (fun n : ℤ ↦ ‖∫ t : AddCircle T, fourier (-n) t ∂(Measure.dirac x)‖)
      cofinite (𝓝 0) := by
    simpa only [norm_zero] using h.tendsto_fourier.norm
  have hconst : (fun n : ℤ ↦ ‖∫ t : AddCircle T, fourier (-n) t ∂(Measure.dirac x)‖) =
      fun _ ↦ (1 : ℝ) := by
    ext n
    rw [integral_dirac, fourier_norm_apply]
  rw [hconst] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end Rajchman

section MultiplicityAndM0

variable {T : ℝ} [Fact (0 < T)]

/-- A subset `S ⊆ AddCircle T` is a *set of multiplicity* (or $M$-set) if there exists a nonzero
two-sided sequence `c : ℤ → ℂ` whose symmetric trigonometric partial sums
$\sum_{k=-N}^{N} c_k e^{2\pi i k t / T}$ converge to `0` at every point `t ∈ Sᶜ`. -/
def IsSetOfMultiplicity (S : Set (AddCircle T)) : Prop :=
  ∃ c : ℤ → ℂ, c ≠ 0 ∧
    ∀ t ∈ Sᶜ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * fourier k t)
      atTop (𝓝 0)

omit [Fact (0 < T)] in
theorem isSetOfMultiplicity_iff {S : Set (AddCircle T)} :
    IsSetOfMultiplicity S ↔
      ∃ c : ℤ → ℂ, c ≠ 0 ∧
        ∀ t ∈ Sᶜ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * fourier k t)
          atTop (𝓝 0) :=
  Iff.rfl

omit [Fact (0 < T)] in
/-- Every superset of a set of multiplicity is a set of multiplicity. -/
theorem IsSetOfMultiplicity.mono {S S' : Set (AddCircle T)} (hS : IsSetOfMultiplicity S)
    (hSS' : S ⊆ S') : IsSetOfMultiplicity S' := by
  rcases hS with ⟨c, hc0, hc⟩
  exact ⟨c, hc0, fun t ht ↦ hc t (Set.compl_subset_compl.mpr hSS' ht)⟩

/-- A subset `S ⊆ AddCircle T` is a *set of uniqueness* (or $U$-set) if it is not a set of
multiplicity: every trigonometric series whose symmetric partial sums converge to `0` on `Sᶜ`
has identically zero coefficients. -/
def IsSetOfUniqueness (S : Set (AddCircle T)) : Prop :=
  ¬ IsSetOfMultiplicity S

omit [Fact (0 < T)] in
theorem isSetOfUniqueness_iff {S : Set (AddCircle T)} :
    IsSetOfUniqueness S ↔
      ∀ c : ℤ → ℂ,
        (∀ t ∈ Sᶜ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * fourier k t)
          atTop (𝓝 0)) →
        c = 0 := by
  unfold IsSetOfUniqueness IsSetOfMultiplicity
  push Not
  refine ⟨fun h c hc ↦ by_contra fun hc0 ↦ ?_,
    fun h c hc0 ↦ by_contra fun hall ↦ hc0 (h c fun t ht ↦ by_contra fun hnt ↦ hall ⟨t, ht, hnt⟩)⟩
  rcases h c hc0 with ⟨t, ht, hnt⟩
  exact hnt (hc t ht)

/-- A subset `S ⊆ AddCircle T` is an *$M_0$-set* if it supports a nonzero Rajchman measure `μ`,
in the sense that `μ Sᶜ = 0`. -/
def IsM0Set (S : Set (AddCircle T)) : Prop :=
  ∃ μ : Measure (AddCircle T), IsRajchmanMeasure μ ∧ μ ≠ 0 ∧ μ Sᶜ = 0

omit [Fact (0 < T)] in
theorem isM0Set_iff {S : Set (AddCircle T)} :
    IsM0Set S ↔ ∃ μ : Measure (AddCircle T), IsRajchmanMeasure μ ∧ μ ≠ 0 ∧ μ Sᶜ = 0 :=
  Iff.rfl

/-- Positive witness: the full circle `Set.univ` is an $M_0$-set. -/
theorem isM0Set_univ : IsM0Set (Set.univ : Set (AddCircle T)) :=
  ⟨haarAddCircle, isRajchmanMeasure_haarAddCircle, IsProbabilityMeasure.ne_zero _, by simp⟩

omit [Fact (0 < T)] in
private lemma fourier_sub_eq_mul (k : ℤ) (t s : AddCircle T) :
    fourier k (t - s) = fourier (-k) s * fourier k t := by
  have hneg : fourier (-k) s = fourier k (-s) := by
    simp only [fourier_apply, neg_smul, smul_neg]
  rw [sub_eq_add_neg, fourier_apply_add, hneg, mul_comm]

omit [Fact (0 < T)] in
private lemma dirichlet_geometric_identity (N : ℕ) (x : AddCircle T) :
    (fourier 1 x - 1) * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourier k x =
      fourier ((N : ℤ) + 1) x - fourier (-(N : ℤ)) x := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hIcc_bot :
        Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) ((N + 1 : ℕ) : ℤ)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem_bot : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) ((N + 1 : ℕ) : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    have hIcc_top :
        Finset.Icc (-(N : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem_top : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc_bot, Finset.sum_insert hnotmem_bot, hIcc_top, Finset.sum_insert hnotmem_top,
      mul_add, mul_add, ih]
    have hstep (k : ℤ) : (fourier 1 x - 1) * fourier k x = fourier (k + 1) x - fourier k x := by
      rw [sub_mul, one_mul, ← fourier_add, add_comm 1 k]
    rw [hstep (-((N + 1 : ℕ) : ℤ)), hstep ((N + 1 : ℕ) : ℤ)]
    have hbot : -((N + 1 : ℕ) : ℤ) + 1 = -(N : ℤ) := by omega
    have htop : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by omega
    rw [hbot, htop]
    ring

private lemma fourier_one_sub_ne_zero_of_ne {t s : AddCircle T} (hst : s ≠ t) :
    fourier 1 (t - s) - 1 ≠ 0 := by
  intro h
  have h1 : fourier 1 (t - s) = 1 := sub_eq_zero.mp h
  rw [fourier_one, ← fourier_zero', Circle.coe_inj] at h1
  have h0 : t - s = (0 : AddCircle T) := injective_toCircle (Fact.out : 0 < T).ne' h1
  exact hst (sub_eq_zero.mp h0).symm

private lemma exists_cutoff_inv_fourier {S : Set (AddCircle T)} (hS : IsClosed S)
    {t : AddCircle T} (ht : t ∈ Sᶜ) :
    ∃ φ : C(AddCircle T, ℂ), ∀ s ∈ S, φ s = 1 / (fourier 1 (t - s) - 1) := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl t ht
  have hdisj : Disjoint (Metric.closedBall t (r / 2)) S := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    have hs_ball : s ∈ Metric.ball t r :=
      Metric.closedBall_subset_ball (by linarith) hs1
    exact hball hs_ball hs2
  obtain ⟨χ, hχ0, hχ1, -⟩ :=
    exists_continuous_zero_one_of_isClosed Metric.isClosed_closedBall hS hdisj
  let g : AddCircle T → ℂ := fun s ↦
    if s ∈ Metric.ball t (r / 2) then 0 else (χ s : ℂ) / (fourier 1 (t - s) - 1)
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : dist s t < r / 2
    · have hev : g =ᶠ[𝓝 s] 0 := by
        filter_upwards [(Metric.isOpen_ball (x := t) (ε := r / 2)).mem_nhds hs] with u hu
        simp only [g, hu, ↓reduceIte, Pi.zero_apply]
      exact continuousAt_const.congr hev.symm
    · push Not at hs
      have hne_t : s ≠ t := by
        rintro rfl
        rw [dist_self] at hs
        linarith
      have hopen : IsOpen ({u : AddCircle T | r / 4 < dist u t}) :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hs_mem : r / 4 < dist s t := by linarith
      have hev : g =ᶠ[𝓝 s] fun u ↦ (χ u : ℂ) / (fourier 1 (t - u) - 1) := by
        filter_upwards [hopen.mem_nhds hs_mem] with u hu
        dsimp only [g]
        split_ifs with hub
        · have hcb : u ∈ Metric.closedBall t (r / 2) := Metric.ball_subset_closedBall hub
          simp [hχ0 hcb]
        · rfl
      have hden : fourier 1 (t - s) - 1 ≠ 0 := fourier_one_sub_ne_zero_of_ne hne_t
      have hcont_quot : ContinuousAt (fun u ↦ (χ u : ℂ) / (fourier 1 (t - u) - 1)) s :=
        (Complex.continuous_ofReal.comp χ.continuous).continuousAt.div
          (((map_continuous (fourier 1)).continuousAt.comp
            (continuousAt_const.sub continuousAt_id)).sub continuousAt_const) hden
      exact hcont_quot.congr hev.symm
  refine ⟨⟨g, hg_cont⟩, fun s hs ↦ ?_⟩
  have hnot_ball : s ∉ Metric.ball t (r / 2) := fun hsb ↦
    hball (Metric.ball_subset_ball (by linarith) hsb) hs
  simp only [ContinuousMap.coe_mk, g, hnot_ball, ↓reduceIte, hχ1 hs, Pi.one_apply,
    Complex.ofReal_one]

private lemma integral_finset_sum_circle {μ : Measure (AddCircle T)} [IsFiniteMeasure μ]
    {ι : Type*} (I : Finset ι) (f : ι → AddCircle T → ℂ) (hf : ∀ i ∈ I, Continuous (f i)) :
    ∫ s : AddCircle T, ∑ i ∈ I, f i s ∂μ = ∑ i ∈ I, ∫ s : AddCircle T, f i s ∂μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hcont_sum : Continuous (fun s : AddCircle T ↦ ∑ i ∈ I, f i s) := by
      have hi : ∀ i ∈ I, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      fun_prop
    rw [integral_add (integrable_of_cont (hf a (Finset.mem_insert_self a I)))
        (integrable_of_cont hcont_sum),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [Fact (0 < T)] in
private lemma tendsto_atTop_cofinite_of_injective {f : ℕ → ℤ} (hf : Function.Injective f) :
    Tendsto f atTop cofinite := by
  classical
  rw [Filter.tendsto_def]
  intro U hU
  rw [mem_cofinite] at hU
  have hfin : (f ⁻¹' Uᶜ).Finite := hU.preimage hf.injOn
  change ∀ᶠ N in atTop, f N ∈ U
  rw [Filter.eventually_atTop]
  refine ⟨hfin.toFinset.sup id + 1, fun N hN ↦ by_contra fun hNU ↦ ?_⟩
  have hmem : N ∈ hfin.toFinset := hfin.mem_toFinset.mpr hNU
  have hle : N ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

/-- **Every closed $M_0$-set is a set of multiplicity**: if `S ⊆ AddCircle T` is closed and
supports a nonzero Rajchman measure `μ`, then the Fourier–Stieltjes coefficients of `μ` form a
nonzero sequence whose symmetric trigonometric partial sums vanish everywhere on `Sᶜ`. -/
theorem IsM0Set.isSetOfMultiplicity {S : Set (AddCircle T)} (hS : IsClosed S)
    (hM0 : IsM0Set S) : IsSetOfMultiplicity S := by
  rcases hM0 with ⟨μ, hμR, hμ0, hμS⟩
  have : IsFiniteMeasure μ := hμR.isFiniteMeasure
  refine ⟨fun n : ℤ ↦ ∫ s : AddCircle T, fourier (-n) s ∂μ, ?_, ?_⟩
  · intro hc0
    apply hμ0
    refine Measure.ext_of_fourierCoeff_eq fun q ↦ ?_
    have hq := congr_fun hc0 q
    simpa using hq
  · intro t ht
    obtain ⟨φ, hφ⟩ := exists_cutoff_inv_fourier hS ht
    have hφ_int : ∀ N : ℕ,
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (∫ s : AddCircle T, fourier (-k) s ∂μ) * fourier k t =
        fourier ((N : ℤ) + 1) t * (∫ s : AddCircle T, φ s * fourier (-((N : ℤ) + 1)) s ∂μ) -
          fourier (-(N : ℤ)) t * (∫ s : AddCircle T, φ s * fourier (-(-(N : ℤ))) s ∂μ) := by
      intro N
      have hsum :
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            (∫ s : AddCircle T, fourier (-k) s ∂μ) * fourier k t =
          ∫ s : AddCircle T, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourier k (t - s) ∂μ := by
        simp_rw [← integral_mul_const, ← fourier_sub_eq_mul]
        exact (integral_finset_sum_circle _ _ fun k _ ↦ by fun_prop).symm
      have hae :
          (fun s : AddCircle T ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourier k (t - s)) =ᵐ[μ]
          fun s : AddCircle T ↦
            φ s * (fourier ((N : ℤ) + 1) (t - s) - fourier (-(N : ℤ)) (t - s)) := by
        have hmem : ∀ᵐ s ∂μ, s ∈ S := ae_iff.mpr hμS
        filter_upwards [hmem] with s hs
        have hne : fourier 1 (t - s) - 1 ≠ 0 :=
          fourier_one_sub_ne_zero_of_ne (fun hst ↦ ht (hst ▸ hs))
        rw [hφ s hs, one_div, inv_mul_eq_div, eq_div_iff hne, mul_comm,
          dirichlet_geometric_identity]
      rw [hsum, integral_congr_ae hae]
      have hsplit :
          (fun s : AddCircle T ↦
            φ s * (fourier ((N : ℤ) + 1) (t - s) - fourier (-(N : ℤ)) (t - s))) =
          fun s : AddCircle T ↦
            fourier ((N : ℤ) + 1) t * (φ s * fourier (-((N : ℤ) + 1)) s) -
              fourier (-(N : ℤ)) t * (φ s * fourier (-(-(N : ℤ))) s) := by
        ext s
        rw [fourier_sub_eq_mul, fourier_sub_eq_mul]
        ring
      rw [hsplit, integral_sub (integrable_of_cont (by fun_prop))
        (integrable_of_cont (by fun_prop)), integral_const_mul, integral_const_mul]
    simp_rw [hφ_int]
    have hlim1 : Tendsto
        (fun N : ℕ ↦
          fourier ((N : ℤ) + 1) t * (∫ s : AddCircle T, φ s * fourier (-((N : ℤ) + 1)) s ∂μ))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun N : ℕ ↦ (N : ℤ) + 1) atTop cofinite :=
        tendsto_atTop_cofinite_of_injective fun a b (hab : (a : ℤ) + 1 = (b : ℤ) + 1) ↦ by omega
      have h2 := tendsto_zero_iff_norm_tendsto_zero.mp
        ((hμR.tendsto_integral_mul_fourier φ).comp h1)
      simpa only [Function.comp_def, norm_mul, fourier_norm_apply, one_mul] using h2
    have hlim2 : Tendsto
        (fun N : ℕ ↦
          fourier (-(N : ℤ)) t * (∫ s : AddCircle T, φ s * fourier (-(-(N : ℤ))) s ∂μ))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h1 : Tendsto (fun N : ℕ ↦ -(N : ℤ)) atTop cofinite :=
        tendsto_atTop_cofinite_of_injective fun a b (hab : -(a : ℤ) = -(b : ℤ)) ↦ by omega
      have h2 := tendsto_zero_iff_norm_tendsto_zero.mp
        ((hμR.tendsto_integral_mul_fourier φ).comp h1)
      simpa only [Function.comp_def, norm_mul, fourier_norm_apply, one_mul] using h2
    simpa only [sub_zero] using hlim1.sub hlim2

/-- Every closed set of uniqueness on `AddCircle T` supports no nonzero Rajchman measure. -/
theorem IsSetOfUniqueness.not_isM0Set_of_isClosed {S : Set (AddCircle T)} (hS : IsClosed S)
    (hU : IsSetOfUniqueness S) : ¬ IsM0Set S :=
  fun hM0 ↦ hU (hM0.isSetOfMultiplicity hS)

end MultiplicityAndM0

end AddCircle
