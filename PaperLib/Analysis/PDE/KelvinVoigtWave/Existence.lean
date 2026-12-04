/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.KelvinVoigtWave.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import PaperLib.Analysis.Bochner.TemporalPoincare
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.InnerProductSpace.GelfandTriple
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Kelvin–Voigt Wave Well-Posedness and $L^\infty(0, T; V)$ Velocity Regularity

Galerkin weak-limit existence with $v \in L^\infty((0, T]; V)$ velocity regularity, bounded linear
constant-mass acceleration solver, Banach contraction well-posedness and full trajectory uniqueness
for forward and backward variable-mass Kelvin–Voigt evolutions with general time-dependent mass
operators $M : \mathbb{R} \to \mathcal{L}(H)$, and automatic $L^\infty$ velocity regularity,
formalized unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.PDE.KelvinVoigtWave.constMassKVAccelMap`: bounded linear constant-mass
  acceleration solution operator on $L^2((0, T]; H)$.

## Main results

* `PaperLib.Analysis.PDE.KelvinVoigtWave.exists_isKelvinVoigtWeakSol_constMass`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.existsUnique_isKelvinVoigtWeakSol_constMass`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.norm_constMassKVAccelMap_le`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.constMassKVAccelMap_spec`: constant-mass existence,
  uniqueness, sharp $L^2$ acceleration estimate, and operator specification.
* `PaperLib.Analysis.PDE.KelvinVoigtWave.unique_isKelvinVoigtWeakSol_variableMass`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.existsUnique_isKelvinVoigtWeakSol_variableMass`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.memLp_top_of_isKelvinVoigtWeakSol_variableMass`:
  forward variable-mass trajectory uniqueness (for arbitrary initial data), contraction
  well-posedness, and automatic $L^\infty$ velocity regularity.
* `PaperLib.Analysis.PDE.KelvinVoigtWave.unique_isBackwardKelvinVoigtWeakSol_variableMass`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.existsUnique_isBackwardKelvinVoigtWeakSol_variableMass`,
  `PaperLib.Analysis.PDE.KelvinVoigtWave.memLp_top_of_isBackwardKelvinVoigtWeakSol_variableMass`:
  backward-in-time adjoint variable-mass trajectory uniqueness (for arbitrary terminal data),
  contraction well-posedness, and automatic $L^\infty$ velocity regularity.

## References

* G. Chen and R. Triggiani, *Proof of extensions of two conjectures on structural damping for
  elastic systems*, Pacific J. Math. 136 (1989), 15–55, DOI `10.2140/pjm.1989.136.15`.
* S. Chen, K. Liu, and Z. Liu, *Spectrum and stability for elastic systems with global or local
  Kelvin–Voigt damping*, SIAM J. Appl. Math. 59 (1998), 651–668,
  DOI `10.1137/s0036139996292015`.
* J.-L. Lions and E. Magenes, *Non-Homogeneous Boundary Value Problems and Applications*,
  Vol. I, Springer, 1973, DOI `10.1007/978-3-642-65393-3`.
* V. Pata and S. Zelik, *Smooth attractors for strongly damped wave equations*, Nonlinearity 19
  (2006), 1495–1526, DOI `10.1088/0951-7715/19/7/001`.
* R. Temam, *Infinite-Dimensional Dynamical Systems in Mechanics and Physics*, Springer, 1997,
  DOI `10.1007/978-1-4612-0645-3`.
* G. F. Webb, *Existence and asymptotic behavior for a strongly damped nonlinear wave equation*,
  Canad. J. Math. 32 (1980), 631–643, DOI `10.4153/cjm-1980-049-5`.
-/

public section
noncomputable section
open MeasureTheory Set Filter Topology PaperLib.Analysis.Bochner PaperLib.MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace PaperLib.Analysis.PDE.KelvinVoigtWave

/-! ### Part 1: Private Bochner and weak-solution congruence helpers -/

section PrivateHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma intervalIntegral_congr_ae_Ioc' [NormedSpace ℝ E] {T t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) {f g : ℝ → E} (hae : f =ᵐ[volume.restrict (Ioc 0 T)] g) :
    ∫ s in (0 : ℝ)..t, f s = ∫ s in (0 : ℝ)..t, g s := by
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht.2) hae)

private lemma continuousOn_primitive_of_memLp_Ioc' [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
    {w : ℝ → E} (hw : MemLp w 2 (volume.restrict (Ioc 0 T))) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, w s) (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hint : IntegrableOn w (Ioo 0 T) := by
    change Integrable w (volume.restrict (Ioo 0 T))
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact hw.integrable one_le_two
  exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    hint (left_mem_Icc.mpr hT)

private lemma norm_intervalIntegral_Lp_le [NormedSpace ℝ E] {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (z : Lp E 2 (volume.restrict (Ioc 0 T))) :
    ‖∫ s in (0 : ℝ)..t, z s‖ ≤ Real.sqrt T * ‖z‖ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h := norm_integral_le_sqrt_mul_sqrt_integral_sq ht.1 ht.2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)))
  rwa [intervalIntegral.integral_of_le hT, Lp.integral_norm_sq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg z)] at h

private lemma integral_four_terms {μ : Measure ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    ∫ t, (f₁ t + f₂ t + f₃ t - f₄ t) ∂μ =
      (∫ t, f₁ t ∂μ) + (∫ t, f₂ t ∂μ) + (∫ t, f₃ t ∂μ) - ∫ t, f₄ t ∂μ := by
  have h12 : Integrable (fun t ↦ f₁ t + f₂ t) μ := h₁.add h₂
  have h123 : Integrable (fun t ↦ f₁ t + f₂ t + f₃ t) μ := h12.add h₃
  rw [integral_sub h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma integrable_inner_right [InnerProductSpace ℝ E] {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → E} (hf : MemLp f 2 μ) (c : E) : Integrable (fun t ↦ ⟪f t, c⟫_ℝ) μ :=
  ((innerSL ℝ c).integrable_comp (hf.integrable one_le_two)).congr
    (Eventually.of_forall fun _ ↦ real_inner_comm _ _)

private lemma isKelvinVoigtWeakSol_congr_ae {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ} {T : ℝ}
    {M M' : ℝ → H →L[ℝ] H} {f f' : ℝ → H} {u₀ v₀ : V} {u v : ℝ → V} {a a' : ℝ → H}
    (h : IsKelvinVoigtWeakSol ι cForm kForm T M f u₀ v₀ u v a)
    (hM : M =ᵐ[volume.restrict (Ioc 0 T)] M') (hf : f =ᵐ[volume.restrict (Ioc 0 T)] f')
    (ha : a =ᵐ[volume.restrict (Ioc 0 T)] a') :
    IsKelvinVoigtWeakSol ι cForm kForm T M' f' u₀ v₀ u v a' := by
  obtain ⟨hv_mem, ha_mem, hu_int, hv_int, hpde⟩ := (isKelvinVoigtWeakSol_iff ..).mp h
  refine (isKelvinVoigtWeakSol_iff ..).mpr ⟨hv_mem, ha_mem.ae_eq ha, hu_int,
    fun t ht ↦ by rw [hv_int t ht, intervalIntegral_congr_ae_Ioc' ht ha], ?_⟩
  filter_upwards [hpde, hM, hf, ha] with t hpt hMt hft hat φ
  rw [← hMt, ← hft, ← hat]; exact hpt φ

end PrivateHelpers

/-! ### Part 2: Galerkin limit passage with $L^\infty$ velocity and constant-mass solver -/

section ConstantMassExistence

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_weak_subseq_Lp_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure ℝ} {u : ℕ → Lp E 2 μ} {R : ℝ} (hbound : ∀ n, ‖u n‖ ≤ R) :
    ∃ (x : Lp E 2 μ) (φ : ℕ → ℕ), StrictMono φ ∧ ‖x‖ ≤ R ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 2 μ) (u (φ n))) atTop
        (𝓝 (toWeakSpace ℝ (Lp E 2 μ) x)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨-, ⟨x, hx, rfl⟩, φ, hφ, hlim⟩ :=
    (TauCeti.isSeqCompact_toWeakSpace_of_isCompact (TauCeti.isCompact_toWeakSpace_closedBall
      (Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := E) (p := 2) (μ := μ)
        (by norm_num) (by norm_num)) 0 R))
      (x := fun n ↦ toWeakSpace ℝ (Lp E 2 μ) (u n))
      (fun n ↦ mem_image_of_mem _
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hbound n))
  exact ⟨x, φ, hφ, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, hlim⟩

private lemma tendsto_inner_intervalIntegral_of_weak_Lp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {u : ℕ → Lp E 2 (volume.restrict (Ioc 0 T))}
    {x : Lp E 2 (volume.restrict (Ioc 0 T))}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ x)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (c : E) :
    Tendsto (fun n ↦ ⟪c, ∫ s in (0 : ℝ)..t, u n s⟫_ℝ) atTop
      (𝓝 ⟪c, ∫ s in (0 : ℝ)..t, x s⟫_ℝ) := by
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  have hfin : μ (Ioc (0 : ℝ) t) ≠ ∞ := by
    rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, max_self, min_eq_left ht.2]
    exact measure_Ioc_lt_top.ne
  let ind : Lp E 2 μ := indicatorConstLp 2 measurableSet_Ioc hfin c
  have hinner_eq (z : Lp E 2 μ) : innerSL ℝ ind z = ⟪c, ∫ s in (0 : ℝ)..t, z s⟫_ℝ := by
    change ⟪indicatorConstLp 2 measurableSet_Ioc hfin c, z⟫_ℝ = _
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ measurableSet_Ioc hfin c z,
      intervalIntegral.integral_of_le ht.1, Measure.restrict_restrict measurableSet_Ioc,
      Ioc_inter_Ioc, max_self, min_eq_left ht.2]
  simpa only [hinner_eq] using
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (innerSL ℝ ind)

private lemma tendsto_setIntegral_inner_of_weak_Lp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℕ → Lp E 2 μ} {x : Lp E 2 μ}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) atTop (𝓝 (toWeakSpace ℝ _ x)))
    {S : Set ℝ} (hS : MeasurableSet S) (c : E) :
    Tendsto (fun n ↦ ∫ t in S, ⟪c, u n t⟫_ℝ ∂μ) atTop (𝓝 (∫ t in S, ⟪c, x t⟫_ℝ ∂μ)) := by
  let ind : Lp E 2 μ := indicatorConstLp 2 hS (measure_ne_top μ S) c
  have heq (z : Lp E 2 μ) : innerSL ℝ ind z = ∫ t in S, ⟪c, z t⟫_ℝ ∂μ :=
    L2.inner_indicatorConstLp_eq_setIntegral_inner (𝕜 := ℝ) z hS c (measure_ne_top μ S)
  simpa only [heq] using
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) (innerSL ℝ ind)

/-- **Existence, $L^\infty(0, T; V)$ velocity regularity, and sharp $L^2$ acceleration estimate for
the constant-mass Kelvin–Voigt wave evolution** on a separable real Hilbert space `V` under
`4 * Λ * T < 1`. -/
theorem exists_isKelvinVoigtWeakSol_constMass [TopologicalSpace.SeparableSpace V]
    {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ} {T α Λ : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hΛ : 0 ≤ Λ) (hsmall : 4 * Λ * T < 1)
    (hι_inj : Function.Injective ι)
    (hc_symm : ∀ x y, cForm x y = cForm y x) (hc_nn : ∀ x, 0 ≤ cForm x x)
    (hk_symm : ∀ x y, kForm x y = kForm y x) (hk_nn : ∀ x, 0 ≤ kForm x x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ ‖ι x‖ ^ 2 + cForm x x)
    (hdom : ∀ x, kForm x x ≤ Λ * cForm x x)
    {g : ℝ → H} (hg : MemLp g 2 (volume.restrict (Ioc 0 T))) :
    ∃ u v : ℝ → V, ∃ a : ℝ → H,
      IsKelvinVoigtWeakSol ι cForm kForm T (fun _ ↦ ContinuousLinearMap.id ℝ H) g 0 0 u v a ∧
      MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
      ∫ t in (0 : ℝ)..T, ‖a t‖ ^ 2 ≤ (1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 := by
  set μ := volume.restrict (Ioc (0 : ℝ) T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have : μ.WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top measure_Ioc_lt_top.ne
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq V
  let W : ℕ → Submodule ℝ V := fun n ↦ Submodule.span ℝ (d '' Set.Iic n)
  have hW_fin : ∀ n, FiniteDimensional ℝ (W n) := fun n ↦
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).image d)
  choose gn hgn_dist hgn_mem using fun n : ℕ ↦
    hg.exists_boundedContinuous_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))).ne'
  choose wn wn' wn'' hwn0 hwn'0 hwn_mem hwn_d hwn'_d hwn''_cont hwn_eq using fun n ↦
    let _ := hW_fin n; exists_galerkin_constMass ι hι_inj cForm kForm (W n) (gn n).continuous
  have hpos : 0 < 1 - 4 * Λ * T := sub_pos.mpr hsmall
  have hapriori : ∀ n,
      (∀ s ∈ Icc (0 : ℝ) T,
        cForm (wn' n s) (wn' n s) ≤ (1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖gn n t‖ ^ 2) ∧
      (∫ t in (0 : ℝ)..T, ‖ι (wn'' n t)‖ ^ 2 ≤
        (1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖gn n t‖ ^ 2) := fun n ↦
    kv_apriori_acceleration_estimate hT.le hΛ hsmall hc_symm hc_nn hk_symm hk_nn hdom
      (hwn0 n) (hwn'0 n) (fun t _ ↦ hwn_d n t) (fun t _ ↦ hwn'_d n t)
      (hwn''_cont n).continuousOn (((gn n).continuous.norm.pow 2).intervalIntegrable 0 T)
      (fun t _ ↦ hwn_eq n t (wn'' n t) (hwn_mem n t).2.2)
  have hgn_sub_le : ∀ n, ‖(hgn_mem n).toLp (gn n) - hg.toLp g‖ ≤ 1 / (n + 1 : ℝ) := fun n ↦ by
    rw [norm_sub_rev, Lp.norm_def, ← MemLp.toLp_sub hg (hgn_mem n),
      eLpNorm_congr_ae ((hg.sub (hgn_mem n)).coeFn_toLp)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hgn_dist n)
  have hgn_Lp_tendsto : Tendsto (fun n ↦ (hgn_mem n).toLp (gn n)) atTop (𝓝 (hg.toLp g)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hgn_sub_le tendsto_one_div_add_atTop_nhds_zero_nat)
  have hgn_sq_tendsto : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ‖gn n t‖ ^ 2) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2)) := by
    simpa only [MemLp.norm_toLp_sq, intervalIntegral.integral_of_le hT.le] using
      hgn_Lp_tendsto.norm.pow 2
  have hcont_vn : ∀ n, Continuous (wn' n) := fun n ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hwn'_d n t).continuousAt
  have han_mem : ∀ n, MemLp (fun t ↦ ι (wn'' n t)) 2 μ := fun n ↦
    ((ι.continuous.comp (hwn''_cont n)).continuousOn.memLp_top_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).mono_exponent le_top
  have hvn_mem : ∀ n, MemLp (wn' n) 2 μ := fun n ↦
    ((hcont_vn n).continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self).mono_exponent le_top
  let an : ℕ → Lp H 2 μ := fun n ↦ (han_mem n).toLp (fun t ↦ ι (wn'' n t))
  let vn : ℕ → Lp V 2 μ := fun n ↦ (hvn_mem n).toLp (wn' n)
  set Ra : ℝ := Real.sqrt (1 - 4 * Λ * T)⁻¹ * (‖hg.toLp g‖ + 1)
  have hgn_sq_le : ∀ n, (1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖gn n t‖ ^ 2 ≤ Ra ^ 2 := fun n ↦ by
    have h1 : ‖(hgn_mem n).toLp (gn n)‖ ≤ ‖hg.toLp g‖ + 1 := by
      have hle : ‖(hgn_mem n).toLp (gn n) - hg.toLp g‖ ≤ 1 := (hgn_sub_le n).trans
        ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      have := norm_add_le ((hgn_mem n).toLp (gn n) - hg.toLp g) (hg.toLp g)
      rw [sub_add_cancel] at this; linarith
    rw [intervalIntegral.integral_of_le hT.le, ← MemLp.norm_toLp_sq (hgn_mem n),
      mul_pow, Real.sq_sqrt (inv_nonneg.mpr hpos.le)]; gcongr
  have han_norm_le : ∀ n, ‖an n‖ ≤ Ra := fun n ↦ le_of_sq_le_sq (by
    rw [MemLp.norm_toLp_sq, ← intervalIntegral.integral_of_le hT.le]
    exact (hapriori n).2.trans (hgn_sq_le n)) (by positivity)
  set Rv : ℝ := Real.sqrt (α⁻¹ * ((T ^ 2 / 2 + T) * Ra ^ 2))
  have hvn_norm_le : ∀ n, ‖vn n‖ ≤ Rv := fun n ↦ by
    have hI1 : IntervalIntegrable (fun t ↦ ‖ι (wn' n t)‖ ^ 2) volume 0 T :=
      ((ι.continuous.comp (hcont_vn n)).norm.pow 2).intervalIntegrable 0 T
    have hI2 : IntervalIntegrable (fun t ↦ cForm (wn' n t) (wn' n t)) volume 0 T :=
      (cForm.continuous₂.comp ((hcont_vn n).prodMk (hcont_vn n))).intervalIntegrable 0 T
    have hι_poinc : ∫ t in (0 : ℝ)..T, ‖ι (wn' n t)‖ ^ 2 ≤ (T ^ 2 / 2) * Ra ^ 2 :=
      (integral_norm_sq_le_half_sq_mul_integral_deriv_sq hT.le (by simp [hwn'0 n])
        (fun t _ ↦ ι.hasFDerivAt.comp_hasDerivAt t (hwn'_d n t))
        (ι.continuous.comp (hwn''_cont n)).continuousOn).trans (mul_le_mul_of_nonneg_left (by
          rw [intervalIntegral.integral_of_le hT.le, ← MemLp.norm_toLp_sq (han_mem n)]
          exact pow_le_pow_left₀ (norm_nonneg _) (han_norm_le n) 2) (by positivity))
    have hcw_int : ∫ t in (0 : ℝ)..T, cForm (wn' n t) (wn' n t) ≤ T * Ra ^ 2 := by
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
        intervalIntegral.integral_mono_on hT.le hI2 intervalIntegrable_const
          fun t ht ↦ ((hapriori n).1 t ht).trans (hgn_sq_le n)
    have hcoer_int : α * ∫ t in (0 : ℝ)..T, ‖wn' n t‖ ^ 2 ≤
        (∫ t in (0 : ℝ)..T, ‖ι (wn' n t)‖ ^ 2) + ∫ t in (0 : ℝ)..T, cForm (wn' n t) (wn' n t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI1 hI2]
      exact intervalIntegral.integral_mono_on hT.le
        ((continuous_const.mul ((hcont_vn n).norm.pow 2)).intervalIntegrable 0 T) (hI1.add hI2)
        fun t _ ↦ hcoer (wn' n t)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [MemLp.norm_toLp_sq, ← intervalIntegral.integral_of_le hT.le,
      Real.sq_sqrt (by positivity), ← div_eq_inv_mul, le_div_iff₀' hα]; linarith
  obtain ⟨aLp, φ₁, hφ₁, -, ha_weak₁⟩ := exists_weak_subseq_Lp_two han_norm_le
  obtain ⟨vLp, φ₂, hφ₂, -, hv_weak'⟩ := exists_weak_subseq_Lp_two (fun k ↦ hvn_norm_le (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂; have hφ : StrictMono φ := hφ₁.comp hφ₂
  have ha_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (an (φ k))) atTop
      (𝓝 (toWeakSpace ℝ _ aLp)) := ha_weak₁.comp hφ₂.tendsto_atTop
  have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (vn (φ k))) atTop
      (𝓝 (toWeakSpace ℝ _ vLp)) := hv_weak'
  let u : ℝ → V := fun t ↦ ∫ s in (0 : ℝ)..t, vLp s
  have hι_prim_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ k,
      ∫ s in (0 : ℝ)..t, an (φ k) s = ι (wn' (φ k) t) := by
    intro t ht k; rw [intervalIntegral_congr_ae_Ioc' ht (han_mem (φ k)).coeFn_toLp]
    simpa [hwn'0 (φ k)] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ ι.hasFDerivAt.comp_hasDerivAt s (hwn'_d (φ k) s))
      ((ι.continuous.comp (hwn''_cont (φ k))).intervalIntegrable 0 t)
  have hw_prim_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ k, ∫ s in (0 : ℝ)..t, vn (φ k) s = wn (φ k) t := by
    intro t ht k; rw [intervalIntegral_congr_ae_Ioc' ht (hvn_mem (φ k)).coeFn_toLp]
    simpa [hwn0 (φ k)] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hwn_d (φ k) s) ((hcont_vn (φ k)).intervalIntegrable 0 t)
  have hιvLp_ae : ∀ᵐ t ∂μ, ι (vLp t) = ∫ s in (0 : ℝ)..t, aLp s := by
    have hprim_int : Integrable (fun t ↦ ∫ s in (0 : ℝ)..t, aLp s) μ :=
      (continuousOn_primitive_of_memLp_Ioc' hT.le (Lp.memLp aLp)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hιv_int := ι.integrable_comp ((Lp.memLp vLp).integrable one_le_two)
    suffices hdiff : (fun t ↦ ι (vLp t) - ∫ s in (0 : ℝ)..t, aLp s) =ᵐ[μ] 0 from
      hdiff.mono fun _ ht ↦ sub_eq_zero.mp ht
    refine (hιv_int.sub hprim_int).ae_eq_zero_of_forall_setIntegral_eq_zero fun S hS _ ↦
      ext_inner_left ℝ fun h ↦ ?_
    rw [inner_zero_right, ← integral_inner ((hιv_int.sub hprim_int).restrict)]
    have hLHS : Tendsto (fun k ↦ ∫ t in S, ⟪h, ι (vn (φ k) t)⟫_ℝ ∂μ) atTop
        (𝓝 (∫ t in S, ⟪h, ι (vLp t)⟫_ℝ ∂μ)) := by
      simpa only [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.gelfandDual_apply] using
        tendsto_setIntegral_inner_of_weak_Lp hv_weak hS
          ((InnerProductSpace.toDual ℝ V).symm (ι.gelfandDual h))
    have hRHS : Tendsto (fun k ↦ ∫ t in S, ⟪h, ∫ s in (0 : ℝ)..t, an (φ k) s⟫_ℝ ∂μ) atTop
        (𝓝 (∫ t in S, ⟪h, ∫ s in (0 : ℝ)..t, aLp s⟫_ℝ ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖h‖ * (Real.sqrt T * Ra))
        (fun k ↦ (((innerSL ℝ h).continuous.comp_continuousOn
          (continuousOn_primitive_of_memLp_Ioc' hT.le (Lp.memLp (an (φ k))))).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.restrict)
        (integrable_const _) (fun k ↦ ?_) ?_
      · filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)] with t ht
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((norm_intervalIntegral_Lp_le (Ioc_subset_Icc_self ht) (an (φ k))).trans
            (mul_le_mul_of_nonneg_left (han_norm_le (φ k)) (Real.sqrt_nonneg _))) (norm_nonneg _))
      · filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)] with t ht
        exact tendsto_inner_intervalIntegral_of_weak_Lp ha_weak (Ioc_subset_Icc_self ht) h
    have hsame : ∀ k, ∫ t in S, ⟪h, ι (vn (φ k) t)⟫_ℝ ∂μ =
        ∫ t in S, ⟪h, ∫ s in (0 : ℝ)..t, an (φ k) s⟫_ℝ ∂μ := fun k ↦ integral_congr_ae <| by
      filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc),
        ae_restrict_of_ae (hvn_mem (φ k)).coeFn_toLp] with t ht hvt
      rw [hvt, hι_prim_eq t (Ioc_subset_Icc_self ht) k]
    have heq_int := tendsto_nhds_unique hLHS (by simpa only [hsame] using hRHS)
    rw [show (fun x ↦ ⟪h, ((fun t ↦ ι (vLp t)) - fun t ↦ ∫ s in (0 : ℝ)..t, aLp s) x⟫_ℝ) =
          fun x ↦ ⟪h, ι (vLp x)⟫_ℝ - ⟪h, ∫ s in (0 : ℝ)..x, aLp s⟫_ℝ from
        funext fun _ ↦ inner_sub_right ..,
      integral_sub (f := fun x ↦ ⟪h, ι (vLp x)⟫_ℝ) (g := fun x ↦ ⟪h, ∫ s in (0 : ℝ)..x, aLp s⟫_ℝ)
        ((innerSL ℝ h).integrable_comp hιv_int.restrict)
        ((innerSL ℝ h).integrable_comp hprim_int.restrict), heq_int, sub_self]
  set Rv0 := Real.sqrt (α⁻¹ * (T * Ra ^ 2 + Ra ^ 2))
  have hv_exists_pt : ∀ t ∈ Icc (0 : ℝ) T,
      ∃ x : V, ‖x‖ ≤ Rv0 ∧ ι x = ∫ s in (0 : ℝ)..t, aLp s := by
    intro t ht
    have hbd : ∀ k, ‖wn' (φ k) t‖ ≤ Rv0 := fun k ↦ by
      have hι_le : ‖ι (wn' (φ k) t)‖ ^ 2 ≤ T * Ra ^ 2 := by
        rw [← hι_prim_eq t ht k]
        exact (pow_le_pow_left₀ (norm_nonneg _) ((norm_intervalIntegral_Lp_le ht (an (φ k))).trans
          (mul_le_mul_of_nonneg_left (han_norm_le (φ k)) (Real.sqrt_nonneg _))) 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt hT.le])
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity : 0 ≤ α⁻¹ * (T * Ra ^ 2 + Ra ^ 2)),
        ← div_eq_inv_mul, le_div_iff₀' hα]
      linarith [hcoer (wn' (φ k) t), ((hapriori (φ k)).1 t ht).trans (hgn_sq_le (φ k))]
    obtain ⟨-, ⟨x, hx_ball, rfl⟩, ψ, hψ, hxlim⟩ :=
      (TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall
          TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 Rv0))
        (x := fun k ↦ toWeakSpace ℝ V (wn' (φ k) t))
        (fun k ↦ mem_image_of_mem _
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hbd k))
    refine ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball,
      ext_inner_left ℝ fun h ↦ tendsto_nhds_unique
        (?_ : Tendsto (fun k ↦ ⟪h, ι (wn' (φ (ψ k)) t)⟫_ℝ) atTop (𝓝 ⟪h, ι x⟫_ℝ)) ?_⟩
    · simpa only [ContinuousLinearMap.gelfandDual_apply] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxlim) (ι.gelfandDual h)
    · exact ((tendsto_inner_intervalIntegral_of_weak_Lp ha_weak ht h).comp
        hψ.tendsto_atTop).congr fun k ↦ by simp only [Function.comp_apply, hι_prim_eq t ht]
  classical
  let v : ℝ → V := fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then (hv_exists_pt t ht).choose else vLp t
  have hv_norm_le : ∀ t ∈ Icc (0 : ℝ) T, ‖v t‖ ≤ Rv0 := fun t ht ↦ by
    simp only [v, ht, ↓reduceDIte]; exact (hv_exists_pt t ht).choose_spec.1
  have hv_ι : ∀ t ∈ Icc (0 : ℝ) T, ι (v t) = ∫ s in (0 : ℝ)..t, aLp s := fun t ht ↦ by
    simp only [v, ht, ↓reduceDIte]; exact (hv_exists_pt t ht).choose_spec.2
  have hv_ae_eq : v =ᵐ[μ] vLp := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hιvLp_ae] with t ht hιt
    exact hι_inj ((hv_ι t (Ioc_subset_Icc_self ht)).trans hιt.symm)
  have hv_mem : MemLp v 2 μ := (Lp.memLp vLp).ae_eq hv_ae_eq.symm
  have hv_mem_top : MemLp v ∞ μ :=
    memLp_top_of_bound hv_mem.aestronglyMeasurable Rv0
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hv_norm_le t (Ioc_subset_Icc_self ht))
  have hpde_dense : ∀ m : ℕ, ∀ᵐ t ∂μ,
      ⟪aLp t, ι (d m)⟫_ℝ + cForm (v t) (d m) + kForm (u t) (d m) = ⟪g t, ι (d m)⟫_ℝ := by
    intro m; let φm : V := d m
    have hint1 := integrable_inner_right (Lp.memLp aLp) (ι φm)
    have hint2 : Integrable (fun t ↦ cForm (v t) φm) μ :=
      (cForm.flip φm).integrable_comp (hv_mem.integrable one_le_two)
    have hint3 : Integrable (fun t ↦ kForm (u t) φm) μ :=
      ((kForm.flip φm).continuous.comp_continuousOn
        (continuousOn_primitive_of_memLp_Ioc' hT.le (Lp.memLp vLp))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hint4 := integrable_inner_right hg (ι φm)
    suffices hr0 : (fun t ↦ ⟪aLp t, ι φm⟫_ℝ + cForm (v t) φm + kForm (u t) φm - ⟪g t, ι φm⟫_ℝ)
        =ᵐ[μ] 0 from hr0.mono fun _ ht ↦ sub_eq_zero.mp ht
    refine (((hint1.add hint2).add hint3).sub hint4).ae_eq_zero_of_forall_setIntegral_eq_zero
      fun S hS _ ↦ ?_
    have h1 : Tendsto (fun k ↦ ∫ t in S, ⟪an (φ k) t, ι φm⟫_ℝ ∂μ) atTop
        (𝓝 (∫ t in S, ⟪aLp t, ι φm⟫_ℝ ∂μ)) := by
      simpa only [real_inner_comm (ι φm)] using
        tendsto_setIntegral_inner_of_weak_Lp ha_weak hS (ι φm)
    have h2 : Tendsto (fun k ↦ ∫ t in S, cForm (vn (φ k) t) φm ∂μ) atTop
        (𝓝 (∫ t in S, cForm (v t) φm ∂μ)) := by
      rw [integral_congr_ae ((ae_restrict_of_ae hv_ae_eq).mono fun _ h ↦ congrArg (cForm · φm) h)]
      simpa only [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply] using
        tendsto_setIntegral_inner_of_weak_Lp hv_weak hS
          ((InnerProductSpace.toDual ℝ V).symm (cForm.flip φm))
    have h3 : Tendsto (fun k ↦ ∫ t in S, kForm (wn (φ k) t) φm ∂μ) atTop
        (𝓝 (∫ t in S, kForm (u t) φm ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖kForm‖ * (Real.sqrt T * Rv) * ‖φm‖)
        (fun k ↦ ((kForm.flip φm).continuous.comp (continuous_iff_continuousAt.mpr
          fun t ↦ (hwn_d (φ k) t).continuousAt)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ ?_) ?_
      · filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)] with t ht
        have hwn_norm : ‖wn (φ k) t‖ ≤ Real.sqrt T * Rv := by
          rw [← hw_prim_eq t (Ioc_subset_Icc_self ht) k]
          exact (norm_intervalIntegral_Lp_le (Ioc_subset_Icc_self ht) (vn (φ k))).trans
            (mul_le_mul_of_nonneg_left (hvn_norm_le (φ k)) (Real.sqrt_nonneg _))
        exact (kForm.le_opNorm₂ _ _).trans (by gcongr)
      · filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)] with t ht
        let wV : V := (InnerProductSpace.toDual ℝ V).symm (kForm.flip φm)
        simpa only [hw_prim_eq t (Ioc_subset_Icc_self ht), wV,
          InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.flip_apply] using
          tendsto_inner_intervalIntegral_of_weak_Lp hv_weak (Ioc_subset_Icc_self ht) wV
    have h4 : Tendsto (fun k ↦ ∫ t in S, ⟪gn (φ k) t, ι φm⟫_ℝ ∂μ) atTop
        (𝓝 (∫ t in S, ⟪g t, ι φm⟫_ℝ ∂μ)) := by
      let ind : Lp H 2 μ := indicatorConstLp 2 hS (measure_ne_top μ S) (ι φm)
      have heq {f' : ℝ → H} (hf' : MemLp f' 2 μ) :
          innerSL ℝ ind (hf'.toLp f') = ∫ t in S, ⟪f' t, ι φm⟫_ℝ ∂μ := by
        rw [innerSL_apply_apply, L2.inner_indicatorConstLp_eq_setIntegral_inner (𝕜 := ℝ)
          (hf'.toLp f') hS (ι φm) (measure_ne_top μ S)]
        exact integral_congr_ae ((ae_restrict_of_ae hf'.coeFn_toLp).mono fun _ ht ↦ by
          dsimp only; rw [ht, real_inner_comm])
      exact ((((innerSL ℝ ind).continuous.tendsto _).comp hgn_Lp_tendsto).comp
        hφ.tendsto_atTop).congr (fun k ↦ heq (hgn_mem (φ k))) |> fun h ↦ by rwa [heq hg] at h
    have hev_zero : ∀ᶠ k in atTop,
        (∫ t in S, ⟪an (φ k) t, ι φm⟫_ℝ ∂μ) + (∫ t in S, cForm (vn (φ k) t) φm ∂μ) +
          (∫ t in S, kForm (wn (φ k) t) φm ∂μ) - (∫ t in S, ⟪gn (φ k) t, ι φm⟫_ℝ ∂μ) = 0 := by
      filter_upwards [eventually_ge_atTop m] with k hk
      have hint_c : Integrable (fun t ↦ cForm (vn (φ k) t) φm) μ :=
        (cForm.flip φm).integrable_comp ((Lp.memLp (vn (φ k))).integrable one_le_two)
      have hint_k : Integrable (fun t ↦ kForm (wn (φ k) t) φm) μ :=
        ((kForm.flip φm).continuous.comp (continuous_iff_continuousAt.mpr
          fun t ↦ (hwn_d (φ k) t).continuousAt)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← integral_four_terms (integrable_inner_right (Lp.memLp (an (φ k))) (ι φm)).restrict
        hint_c.restrict hint_k.restrict (integrable_inner_right (hgn_mem (φ k)) (ι φm)).restrict]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae (han_mem (φ k)).coeFn_toLp,
        ae_restrict_of_ae (hvn_mem (φ k)).coeFn_toLp] with t hat hvt
      rw [hat, hvt]
      exact sub_eq_zero.mpr (hwn_eq (φ k) t φm
        (Submodule.subset_span ⟨m, hk.trans (hφ.id_le k), rfl⟩))
    exact (integral_four_terms hint1.restrict hint2.restrict hint3.restrict hint4.restrict).trans
      (tendsto_nhds_unique (((h1.add h2).add h3).sub h4)
        (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)))
  have hpde_all : ∀ᵐ t ∂μ, ∀ φ : V,
      ⟪(ContinuousLinearMap.id ℝ H) (aLp t), ι φ⟫_ℝ + cForm (v t) φ + kForm (u t) φ =
        ⟪g t, ι φ⟫_ℝ := by
    filter_upwards [ae_all_iff.mpr hpde_dense] with t ht φ
    simp only [ContinuousLinearMap.id_apply]
    exact congrFun (hd_dense.equalizer
      ((((innerSL ℝ (aLp t)).continuous.comp ι.continuous).add (cForm (v t)).continuous).add
        (kForm (u t)).continuous)
      ((innerSL ℝ (g t)).continuous.comp ι.continuous) (funext ht)) φ
  have ha_sharp : ∫ t in (0 : ℝ)..T, ‖aLp t‖ ^ 2 ≤
      (1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2 := by
    have hlim_inner : Tendsto (fun k ↦ ⟪aLp, an (φ k)⟫_ℝ) atTop (𝓝 ⟪aLp, aLp⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp ha_weak) (innerSL ℝ aLp)
    have hle := le_of_tendsto_of_tendsto hlim_inner
      (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp
        (tendsto_const_nhds.mul (hgn_sq_tendsto.comp hφ.tendsto_atTop))))
      (Eventually.of_forall fun k ↦
        ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_left
          (by rw [← Real.sqrt_sq (norm_nonneg (an (φ k)))]
              exact Real.sqrt_le_sqrt (by
                rw [MemLp.norm_toLp_sq, ← intervalIntegral.integral_of_le hT.le]
                exact (hapriori (φ k)).2)) (norm_nonneg _)))
    rw [real_inner_self_eq_norm_sq, sq] at hle
    have hnorm_le : ‖aLp‖ ≤ Real.sqrt ((1 - 4 * Λ * T)⁻¹ * ∫ t in (0 : ℝ)..T, ‖g t‖ ^ 2) :=
      if h0 : ‖aLp‖ = 0 then by rw [h0]; exact Real.sqrt_nonneg _
      else le_of_mul_le_mul_left hle (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    rw [intervalIntegral.integral_of_le hT.le, Lp.integral_norm_sq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (Real.sq_sqrt (mul_nonneg
      (inv_nonneg.mpr hpos.le) (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)))
  refine ⟨u, v, aLp, (isKelvinVoigtWeakSol_iff ..).mpr
    ⟨hv_mem, Lp.memLp aLp,
      fun t ht ↦ by rw [zero_add]; exact intervalIntegral_congr_ae_Ioc' ht hv_ae_eq.symm,
      fun t ht ↦ by rw [map_zero, zero_add]; exact hv_ι t ht,
      hpde_all⟩,
    hv_mem_top, ha_sharp⟩

section Operator

variable [TopologicalSpace.SeparableSpace V]
  {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ} {T α Λ : ℝ}
  (hT : 0 < T) (hα : 0 < α) (hΛ : 0 ≤ Λ) (hsmall : 4 * Λ * T < 1)
  (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
  (hc_symm : ∀ x y, cForm x y = cForm y x) (hc_nn : ∀ x, 0 ≤ cForm x x)
  (hk_symm : ∀ x y, kForm x y = kForm y x) (hk_nn : ∀ x, 0 ≤ kForm x x)
  (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ ‖ι x‖ ^ 2 + cForm x x) (hdom : ∀ x, kForm x x ≤ Λ * cForm x x)

include hT hα hΛ hsmall hι_inj hι_dense hc_symm hc_nn hk_symm hk_nn hcoer hdom

/-- **Existence and uniqueness of the constant-mass Kelvin–Voigt acceleration in `L²(0, T; H)`**
with $L^\infty(0, T; V)$ velocity regularity. -/
theorem existsUnique_isKelvinVoigtWeakSol_constMass
    (g : Lp H 2 (volume.restrict (Ioc 0 T))) :
    ∃! a : Lp H 2 (volume.restrict (Ioc 0 T)),
      ∃ u v : ℝ → V,
        IsKelvinVoigtWeakSol ι cForm kForm T (fun _ ↦ ContinuousLinearMap.id ℝ H) g 0 0 u v a ∧
        MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
        ‖a‖ ≤ (Real.sqrt (1 - 4 * Λ * T))⁻¹ * ‖g‖ := by
  obtain ⟨u, v, a, hsol, hv_top, hbound⟩ := exists_isKelvinVoigtWeakSol_constMass hT hα hΛ hsmall
    hι_inj hc_symm hc_nn hk_symm hk_nn hcoer hdom (Lp.memLp g)
  have ha_mem : MemLp a 2 (volume.restrict (Ioc 0 T)) :=
    ((isKelvinVoigtWeakSol_iff ..).mp hsol).2.1
  let aLp : Lp H 2 (volume.restrict (Ioc 0 T)) := ha_mem.toLp a
  have hsol_Lp :
      IsKelvinVoigtWeakSol ι cForm kForm T (fun _ ↦ ContinuousLinearMap.id ℝ H) g 0 0 u v aLp :=
    isKelvinVoigtWeakSol_congr_ae hsol EventuallyEq.rfl EventuallyEq.rfl ha_mem.coeFn_toLp.symm
  have hnorm : ‖aLp‖ ≤ (Real.sqrt (1 - 4 * Λ * T))⁻¹ * ‖g‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [MemLp.norm_toLp_sq, ← intervalIntegral.integral_of_le hT.le, mul_pow, inv_pow,
      Real.sq_sqrt (sub_pos.mpr hsmall).le, ← Lp.integral_norm_sq_eq_norm_sq g,
      ← intervalIntegral.integral_of_le hT.le]
    exact hbound
  refine ⟨aLp, ⟨u, v, hsol_Lp, hv_top, hnorm⟩, ?_⟩
  rintro b ⟨_, _, hsol', -, -⟩
  exact Lp.ext (unique_isKelvinVoigtWeakSol_constMass hT hα hι_dense hc_nn hk_symm hk_nn hcoer
    hsol' hsol_Lp).2.2

/-- **Constant-mass Kelvin–Voigt acceleration solution operator**
`S : L²(0, T; H) →L[ℝ] L²(0, T; H)` of operator norm at most `(1 - 4 Λ T)^{-1/2}`. -/
def constMassKVAccelMap (ι : V →L[ℝ] H) (cForm kForm : V →L[ℝ] V →L[ℝ] ℝ) {T α Λ : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hΛ : 0 ≤ Λ) (hsmall : 4 * Λ * T < 1)
    (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
    (hc_symm : ∀ x y, cForm x y = cForm y x) (hc_nn : ∀ x, 0 ≤ cForm x x)
    (hk_symm : ∀ x y, kForm x y = kForm y x) (hk_nn : ∀ x, 0 ≤ kForm x x)
    (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ ‖ι x‖ ^ 2 + cForm x x) (hdom : ∀ x, kForm x x ≤ Λ * cForm x x) :
    Lp H 2 (volume.restrict (Ioc 0 T)) →L[ℝ] Lp H 2 (volume.restrict (Ioc 0 T)) :=
  let Sfun : Lp H 2 (volume.restrict (Ioc 0 T)) → Lp H 2 (volume.restrict (Ioc 0 T)) :=
    fun g ↦ (existsUnique_isKelvinVoigtWeakSol_constMass hT hα hΛ hsmall hι_inj hι_dense
      hc_symm hc_nn hk_symm hk_nn hcoer hdom g).choose
  have hSpec : ∀ g : Lp H 2 (volume.restrict (Ioc 0 T)), ∃ u v : ℝ → V,
      IsKelvinVoigtWeakSol ι cForm kForm T (fun _ ↦ ContinuousLinearMap.id ℝ H) g 0 0 u v (Sfun g) ∧
      MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
      ‖Sfun g‖ ≤ (Real.sqrt (1 - 4 * Λ * T))⁻¹ * ‖g‖ := fun g ↦
    (existsUnique_isKelvinVoigtWeakSol_constMass hT hα hΛ hsmall hι_inj hι_dense
      hc_symm hc_nn hk_symm hk_nn hcoer hdom g).choose_spec.1
  have hUniq : ∀ (g a : Lp H 2 (volume.restrict (Ioc 0 T))),
      (∃ u v : ℝ → V,
        IsKelvinVoigtWeakSol ι cForm kForm T (fun _ ↦ ContinuousLinearMap.id ℝ H) g 0 0 u v a) →
      a = Sfun g := by
    intro g a ⟨_, _, hsol⟩; obtain ⟨_, _, hsol0, -, -⟩ := hSpec g
    exact Lp.ext (unique_isKelvinVoigtWeakSol_constMass hT hα hι_dense hc_nn hk_symm hk_nn
      hcoer hsol hsol0).2.2
  LinearMap.mkContinuous
    { toFun := Sfun
      map_add' := fun g₁ g₂ ↦ by
        obtain ⟨u₁, v₁, h₁, -, -⟩ := hSpec g₁; obtain ⟨u₂, v₂, h₂, -, -⟩ := hSpec g₂
        refine (hUniq (g₁ + g₂) (Sfun g₁ + Sfun g₂) ⟨u₁ + u₂, v₁ + v₂, ?_⟩).symm
        exact isKelvinVoigtWeakSol_congr_ae (by simpa only [add_zero] using h₁.add h₂)
          EventuallyEq.rfl (Lp.coeFn_add g₁ g₂).symm (Lp.coeFn_add (Sfun g₁) (Sfun g₂)).symm
      map_smul' := fun c g ↦ by
        obtain ⟨u, v, h, -, -⟩ := hSpec g; rw [RingHom.id_apply]
        refine (hUniq (c • g) (c • Sfun g) ⟨c • u, c • v, ?_⟩).symm
        exact isKelvinVoigtWeakSol_congr_ae (by simpa only [smul_zero] using h.smul c)
          EventuallyEq.rfl (Lp.coeFn_smul c g).symm (Lp.coeFn_smul c (Sfun g)).symm }
    (Real.sqrt (1 - 4 * Λ * T))⁻¹ (fun g ↦ by rcases hSpec g with ⟨_, _, _, _, hbd⟩; exact hbd)

/-- The operator norm of `constMassKVAccelMap` is bounded by `(1 - 4 * Λ * T)^(-1/2)`. -/
theorem norm_constMassKVAccelMap_le :
    ‖constMassKVAccelMap ι cForm kForm hT hα hΛ hsmall hι_inj hι_dense
        hc_symm hc_nn hk_symm hk_nn hcoer hdom‖ ≤ (Real.sqrt (1 - 4 * Λ * T))⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) fun g ↦
    (existsUnique_isKelvinVoigtWeakSol_constMass hT hα hΛ hsmall hι_inj hι_dense
      hc_symm hc_nn hk_symm hk_nn hcoer hdom g).choose_spec.1.choose_spec.choose_spec.2.2

/-- `constMassKVAccelMap` solves the constant-mass Kelvin–Voigt weak equation with
$L^\infty(0, T; V)$ velocity regularity. -/
theorem constMassKVAccelMap_spec (g : Lp H 2 (volume.restrict (Ioc 0 T))) :
    ∃ u v : ℝ → V,
      IsKelvinVoigtWeakSol ι cForm kForm T (fun _ ↦ ContinuousLinearMap.id ℝ H) g 0 0 u v
        (constMassKVAccelMap ι cForm kForm hT hα hΛ hsmall hι_inj hι_dense
          hc_symm hc_nn hk_symm hk_nn hcoer hdom g) ∧
      MemLp v ∞ (volume.restrict (Ioc 0 T)) :=
  let ⟨u, v, hsol, hv_top, _⟩ := (existsUnique_isKelvinVoigtWeakSol_constMass hT hα hΛ hsmall
    hι_inj hι_dense hc_symm hc_nn hk_symm hk_nn hcoer hdom g).choose_spec.1
  ⟨u, v, hsol, hv_top⟩

end Operator
end ConstantMassExistence

/-! ### Part 3: Variable-mass contraction fixed point and backward adjoint well-posedness -/

section VariableMassAndAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section PerturbationHelpers

variable {T θ : ℝ} (hθ : 0 ≤ θ) (P : ℝ → H →L[ℝ] H)
  (hP_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ P t x) (volume.restrict (Ioc 0 T)))
  (hP_bd : ∀ t ∈ Ioc (0 : ℝ) T, ‖P t‖ ≤ θ)
include hθ P hP_meas hP_bd

private lemma memLp_mulPerturbation (a : Lp H 2 (volume.restrict (Ioc 0 T))) :
    MemLp (fun t ↦ P t (a t)) 2 (volume.restrict (Ioc 0 T)) :=
  ((Lp.memLp a).const_smul θ).mono
    ((Lp.aestronglyMeasurable a).apply_of_forall_of_continuousAt hP_meas
      (Eventually.of_forall fun t ↦ (P t).continuous.continuousAt))
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hθ]
      exact ((P t).le_opNorm (a t)).trans (mul_le_mul_of_nonneg_right (hP_bd t ht) (norm_nonneg _)))

private lemma norm_mulPerturbation_toLp_le (a : Lp H 2 (volume.restrict (Ioc 0 T))) :
    ‖(memLp_mulPerturbation hθ P hP_meas hP_bd a).toLp (fun t ↦ P t (a t))‖ ≤ θ * ‖a‖ :=
  (Lp.norm_le_norm_of_ae_le (g := θ • a) (by
    filter_upwards [(memLp_mulPerturbation hθ P hP_meas hP_bd a).coeFn_toLp,
      Lp.coeFn_smul θ a, ae_restrict_mem measurableSet_Ioc] with t h1 h2 ht
    rw [h1, h2, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hθ]
    exact ((P t).le_opNorm (a t)).trans
      (mul_le_mul_of_nonneg_right (hP_bd t ht) (norm_nonneg _)))).trans_eq
    (by rw [norm_smul, Real.norm_of_nonneg hθ])

private def mulPerturbationLp :
    Lp H 2 (volume.restrict (Ioc 0 T)) →L[ℝ] Lp H 2 (volume.restrict (Ioc 0 T)) :=
  let hM := memLp_mulPerturbation hθ P hP_meas hP_bd
  LinearMap.mkContinuous
    { toFun := fun a ↦ (hM a).toLp (fun t ↦ P t (a t))
      map_add' := fun a₁ a₂ ↦ Lp.ext (by
        filter_upwards [(hM (a₁ + a₂)).coeFn_toLp, Lp.coeFn_add ((hM a₁).toLp _) ((hM a₂).toLp _),
          (hM a₁).coeFn_toLp, (hM a₂).coeFn_toLp, Lp.coeFn_add a₁ a₂] with t h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add])
      map_smul' := fun c a ↦ Lp.ext (by
        rw [RingHom.id_apply]
        filter_upwards [(hM (c • a)).coeFn_toLp, Lp.coeFn_smul c ((hM a).toLp _),
          (hM a).coeFn_toLp, Lp.coeFn_smul c a] with t h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, map_smul]) }
    θ (norm_mulPerturbation_toLp_le hθ P hP_meas hP_bd)

private lemma coeFn_mulPerturbationLp (a : Lp H 2 (volume.restrict (Ioc 0 T))) :
    (mulPerturbationLp hθ P hP_meas hP_bd a : ℝ → H) =ᵐ[volume.restrict (Ioc 0 T)]
      fun t ↦ P t (a t) := (memLp_mulPerturbation hθ P hP_meas hP_bd a).coeFn_toLp

end PerturbationHelpers

private def revMass (T : ℝ) (M : ℝ → H →L[ℝ] H) (t : ℝ) : H →L[ℝ] H :=
  if t ∈ Ioo (0 : ℝ) T then M (T - t) else ContinuousLinearMap.id ℝ H

private lemma revMass_props {T θ : ℝ} (hθ0 : 0 ≤ θ) (M : ℝ → H →L[ℝ] H)
    (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) (volume.restrict (Ioc 0 T)))
    (hM_bd : ∀ t ∈ Ioc (0 : ℝ) T, ‖ContinuousLinearMap.id ℝ H - M t‖ ≤ θ) :
    (revMass T M =ᵐ[volume.restrict (Ioc 0 T)] timeReverse T M) ∧
    (∀ x : H, AEStronglyMeasurable (fun t ↦ revMass T M t x) (volume.restrict (Ioc 0 T))) ∧
    (∀ t ∈ Ioc (0 : ℝ) T, ‖ContinuousLinearMap.id ℝ H - revMass T M t‖ ≤ θ) := by
  have hae : revMass T M =ᵐ[volume.restrict (Ioc 0 T)] timeReverse T M := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      simp only [revMass, ht, ↓reduceIte, timeReverse_apply]
  refine ⟨hae, fun x ↦ ((hM_meas x).comp_measurePreserving (measurePreserving_sub_left_Ioc T)).congr
      (hae.symm.mono fun _ ht ↦ congrArg (fun L : H →L[ℝ] H ↦ L x) ht), fun t _ ↦ ?_⟩
  by_cases ht : t ∈ Ioo (0 : ℝ) T
  · simp only [revMass, ht, ↓reduceIte]
    exact hM_bd (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simp only [revMass, ht, ↓reduceIte, sub_self, norm_zero]; exact hθ0

private lemma kv_small_params {T Λ θ : ℝ} (hθ0 : 0 ≤ θ) (hsmall : 4 * Λ * T < 1 - θ ^ 2) :
    4 * Λ * T < 1 ∧ θ < Real.sqrt (1 - 4 * Λ * T) :=
  ⟨by nlinarith [sq_nonneg θ], Real.sqrt_sq hθ0 ▸ Real.sqrt_lt_sqrt (sq_nonneg θ) (by linarith)⟩

section VariableMassTheorems

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace.SeparableSpace V] [CompleteSpace H]
  {ι : V →L[ℝ] H} {cForm kForm : V →L[ℝ] V →L[ℝ] ℝ} {T α Λ θ : ℝ}
  (hT : 0 < T) (hα : 0 < α) (hΛ : 0 ≤ Λ) (hθ0 : 0 ≤ θ) (hsmall : 4 * Λ * T < 1 - θ ^ 2)
  (hι_inj : Function.Injective ι) (hι_dense : DenseRange ι)
  (hc_symm : ∀ x y, cForm x y = cForm y x) (hc_nn : ∀ x, 0 ≤ cForm x x)
  (hk_symm : ∀ x y, kForm x y = kForm y x) (hk_nn : ∀ x, 0 ≤ kForm x x)
  (hcoer : ∀ x, α * ‖x‖ ^ 2 ≤ ‖ι x‖ ^ 2 + cForm x x) (hdom : ∀ x, kForm x x ≤ Λ * cForm x x)
  {M : ℝ → H →L[ℝ] H}
  (hM_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ M t x) (volume.restrict (Ioc 0 T)))
  (hM_bd : ∀ t ∈ Ioc (0 : ℝ) T, ‖ContinuousLinearMap.id ℝ H - M t‖ ≤ θ)

include hT hα hΛ hθ0 hsmall hι_inj hι_dense hc_symm hc_nn hk_symm hk_nn hcoer hdom hM_meas hM_bd

/-- **Full trajectory uniqueness for variable-mass forward Kelvin–Voigt weak solutions** with
arbitrary initial data `(u₀, v₀)` under `4 * Λ * T < 1 - θ ^ 2`. -/
theorem unique_isKelvinVoigtWeakSol_variableMass
    {f : ℝ → H} {u₀ v₀ : V} {u₁ v₁ u₂ v₂ : ℝ → V} {a₁ a₂ : ℝ → H}
    (h₁ : IsKelvinVoigtWeakSol ι cForm kForm T M f u₀ v₀ u₁ v₁ a₁)
    (h₂ : IsKelvinVoigtWeakSol ι cForm kForm T M f u₀ v₀ u₂ v₂ a₂) :
    (∀ t ∈ Icc (0 : ℝ) T, u₁ t = u₂ t) ∧ (∀ t ∈ Icc (0 : ℝ) T, v₁ t = v₂ t) ∧
    (a₁ =ᵐ[volume.restrict (Ioc 0 T)] a₂) := by
  obtain ⟨hsmall0, hsqrt_gt⟩ := kv_small_params hθ0 hsmall
  let P : ℝ → H →L[ℝ] H := fun t ↦ ContinuousLinearMap.id ℝ H - M t
  have hP_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ P t x) (volume.restrict (Ioc 0 T)) :=
    fun x ↦ aestronglyMeasurable_const.sub (hM_meas x)
  set S := constMassKVAccelMap ι cForm kForm hT hα hΛ hsmall0 hι_inj hι_dense
    hc_symm hc_nn hk_symm hk_nn hcoer hdom
  set Pop := mulPerturbationLp hθ0 P hP_meas hM_bd
  have hS_norm := norm_constMassKVAccelMap_le hT hα hΛ hsmall0 hι_inj hι_dense
    hc_symm hc_nn hk_symm hk_nn hcoer hdom
  have hPop_norm : ‖Pop‖ ≤ θ :=
    LinearMap.mkContinuous_norm_le _ hθ0 (norm_mulPerturbation_toLp_le hθ0 P hP_meas hM_bd)
  have hsub : IsKelvinVoigtWeakSol ι cForm kForm T M 0 0 0 (u₁ - u₂) (v₁ - v₂) (a₁ - a₂) := by
    simpa only [sub_self] using h₁.sub h₂
  obtain ⟨hv_sub, ha_sub, hu_sub, hv_sub_int, hpde_sub⟩ := (isKelvinVoigtWeakSol_iff ..).mp hsub
  let dLp : Lp H 2 (volume.restrict (Ioc 0 T)) := ha_sub.toLp (a₁ - a₂)
  have hd_ae : (dLp : ℝ → H) =ᵐ[volume.restrict (Ioc 0 T)] a₁ - a₂ := ha_sub.coeFn_toLp
  have hdiff_const : IsKelvinVoigtWeakSol ι cForm kForm T (fun _ ↦ ContinuousLinearMap.id ℝ H)
      (Pop dLp) 0 0 (u₁ - u₂) (v₁ - v₂) dLp := by
    refine (isKelvinVoigtWeakSol_iff ..).mpr ⟨hv_sub, Lp.memLp dLp, hu_sub,
      fun t ht ↦ by rw [hv_sub_int t ht, intervalIntegral_congr_ae_Ioc' ht hd_ae.symm], ?_⟩
    filter_upwards [hpde_sub, hd_ae, coeFn_mulPerturbationLp hθ0 P hP_meas hM_bd dLp]
      with t hpt hdt hPd φ
    have e := hpt φ
    simp only [Pi.zero_apply, inner_zero_left] at e
    simp only [ContinuousLinearMap.id_apply]
    rw [hPd, hdt]
    simp only [P, sub_apply, ContinuousLinearMap.id_apply, inner_sub_left]
    linarith
  obtain ⟨_, _, hsol0, -⟩ := constMassKVAccelMap_spec hT hα hΛ hsmall0 hι_inj hι_dense
    hc_symm hc_nn hk_symm hk_nn hcoer hdom (Pop dLp)
  have hd_eq : dLp = S (Pop dLp) :=
    Lp.ext (unique_isKelvinVoigtWeakSol_constMass hT hα hι_dense hc_nn hk_symm hk_nn hcoer
      hdiff_const hsol0).2.2
  have hd_le : ‖dLp‖ ≤ (Real.sqrt (1 - 4 * Λ * T))⁻¹ * (θ * ‖dLp‖) :=
    (congrArg norm hd_eq).le.trans <| (S.le_opNorm _).trans <|
      (mul_le_mul_of_nonneg_left (Pop.le_opNorm _) (norm_nonneg _)).trans (by gcongr)
  have hd_zero : dLp = 0 := norm_eq_zero.mp (le_antisymm (by
    have hs : 0 < Real.sqrt (1 - 4 * Λ * T) := Real.sqrt_pos.mpr (sub_pos.mpr hsmall0)
    have hmul := mul_le_mul_of_nonneg_left hd_le hs.le
    rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hmul; nlinarith) (norm_nonneg _))
  have ha_sub_zero : a₁ - a₂ =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
    filter_upwards [hd_ae, Lp.coeFn_zero H 2 (volume.restrict (Ioc 0 T))] with t hdt h0
    rw [hd_zero] at hdt; exact hdt.symm.trans h0
  have ha_ae : a₁ =ᵐ[volume.restrict (Ioc 0 T)] a₂ :=
    ha_sub_zero.mono fun _ ht ↦ sub_eq_zero.mp ht
  have hv_eq : ∀ t ∈ Icc (0 : ℝ) T, v₁ t = v₂ t := fun t ht ↦ by
    have h0 := hv_sub_int t ht
    rw [map_zero, zero_add, intervalIntegral_congr_ae_Ioc' ht ha_sub_zero] at h0
    simp only [Pi.zero_apply, intervalIntegral.integral_zero, Pi.sub_apply, map_sub] at h0
    exact hι_inj (sub_eq_zero.mp h0)
  have hv_sub_zero : v₁ - v₂ =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      sub_eq_zero.mpr (hv_eq t (Ioc_subset_Icc_self ht))
  refine ⟨fun t ht ↦ ?_, hv_eq, ha_ae⟩
  have h0 := hu_sub t ht
  rw [zero_add, intervalIntegral_congr_ae_Ioc' ht hv_sub_zero] at h0
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, Pi.sub_apply] at h0
  exact sub_eq_zero.mp h0

/-- **Variable-mass Kelvin–Voigt well-posedness, $L^\infty(0, T; V)$ velocity regularity, and
stability via Banach contraction.** Note `4 * Λ * T < 1 - θ ^ 2` with `0 ≤ Λ`, `0 < T`, `0 ≤ θ`
automatically forces `θ < 1`. -/
theorem existsUnique_isKelvinVoigtWeakSol_variableMass
    (f : Lp H 2 (volume.restrict (Ioc 0 T))) :
    ∃! a : Lp H 2 (volume.restrict (Ioc 0 T)),
      ∃ u v : ℝ → V, IsKelvinVoigtWeakSol ι cForm kForm T M f 0 0 u v a ∧
        MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
        ‖a‖ ≤ (Real.sqrt (1 - 4 * Λ * T) - θ)⁻¹ * ‖f‖ := by
  obtain ⟨hsmall0, hsqrt_gt⟩ := kv_small_params hθ0 hsmall
  have hpos : 0 < 1 - 4 * Λ * T := sub_pos.mpr hsmall0
  have hdenom_pos : 0 < Real.sqrt (1 - 4 * Λ * T) - θ := sub_pos.mpr hsqrt_gt
  let P : ℝ → H →L[ℝ] H := fun t ↦ ContinuousLinearMap.id ℝ H - M t
  have hP_meas : ∀ x : H, AEStronglyMeasurable (fun t ↦ P t x) (volume.restrict (Ioc 0 T)) :=
    fun x ↦ aestronglyMeasurable_const.sub (hM_meas x)
  set S := constMassKVAccelMap ι cForm kForm hT hα hΛ hsmall0 hι_inj hι_dense
    hc_symm hc_nn hk_symm hk_nn hcoer hdom
  set Pop := mulPerturbationLp hθ0 P hP_meas hM_bd
  have hS_norm := norm_constMassKVAccelMap_le hT hα hΛ hsmall0 hι_inj hι_dense
    hc_symm hc_nn hk_symm hk_nn hcoer hdom
  have hPop_norm : ‖Pop‖ ≤ θ :=
    LinearMap.mkContinuous_norm_le _ hθ0 (norm_mulPerturbation_toLp_le hθ0 P hP_meas hM_bd)
  let K : ℝ≥0 := ⟨θ / Real.sqrt (1 - 4 * Λ * T), by positivity⟩
  let Φ : Lp H 2 (volume.restrict (Ioc 0 T)) → Lp H 2 (volume.restrict (Ioc 0 T)) :=
    fun a ↦ S (f + Pop a)
  have hcontr : ContractingWith K Φ :=
    ⟨(div_lt_one (Real.sqrt_pos.mpr hpos)).mpr hsqrt_gt,
      LipschitzWith.of_dist_le_mul fun a₁ a₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, show Φ a₁ - Φ a₂ = S (Pop (a₁ - a₂)) by
          simp [Φ, map_add, map_sub]]
        calc ‖S (Pop (a₁ - a₂))‖
            ≤ ‖S‖ * (‖Pop‖ * ‖a₁ - a₂‖) :=
              (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Pop.le_opNorm _) (norm_nonneg _))
          _ ≤ (Real.sqrt (1 - 4 * Λ * T))⁻¹ * (θ * ‖a₁ - a₂‖) := by gcongr
          _ = (K : ℝ) * ‖a₁ - a₂‖ := by change _ = (θ / _) * _; rw [div_eq_inv_mul]; ring⟩
  set astar := hcontr.fixedPoint Φ
  obtain ⟨u, v, hsol0, hv_top⟩ := constMassKVAccelMap_spec hT hα hΛ hsmall0 hι_inj hι_dense
    hc_symm hc_nn hk_symm hk_nn hcoer hdom (f + Pop astar)
  rw [show S (f + Pop astar) = astar from hcontr.fixedPoint_isFixedPt] at hsol0
  obtain ⟨hv_mem, ha_mem, hu_int, hv_int, hpde0⟩ := (isKelvinVoigtWeakSol_iff ..).mp hsol0
  have hsol : IsKelvinVoigtWeakSol ι cForm kForm T M f 0 0 u v astar := by
    refine (isKelvinVoigtWeakSol_iff ..).mpr ⟨hv_mem, ha_mem, hu_int, hv_int, ?_⟩
    filter_upwards [hpde0, Lp.coeFn_add f (Pop astar),
      coeFn_mulPerturbationLp hθ0 P hP_meas hM_bd astar] with t hpt hadd hPa φ
    have h := hpt φ
    simp only [ContinuousLinearMap.id_apply] at h
    rw [hadd, Pi.add_apply, hPa] at h
    simp only [P, sub_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_sub_left] at h
    linarith
  have hstab : ‖astar‖ ≤ (Real.sqrt (1 - 4 * Λ * T) - θ)⁻¹ * ‖f‖ := by
    have hd := hcontr.dist_fixedPoint_le (0 : Lp H 2 (volume.restrict (Ioc 0 T)))
    rw [dist_zero_left, dist_zero_left] at hd
    have hΦ0 : ‖Φ 0‖ ≤ (Real.sqrt (1 - 4 * Λ * T))⁻¹ * ‖f‖ := by
      simp only [Φ, map_zero, add_zero]
      exact (S.le_opNorm f).trans (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg f))
    have h1K : 1 - (K : ℝ) = (Real.sqrt (1 - 4 * Λ * T) - θ) / Real.sqrt (1 - 4 * Λ * T) := by
      change 1 - θ / _ = _; field_simp [(Real.sqrt_pos.mpr hpos).ne']
    exact (hd.trans (div_le_div_of_nonneg_right hΦ0 hcontr.one_sub_K_pos.le)).trans_eq
      (by rw [h1K]; field_simp [(Real.sqrt_pos.mpr hpos).ne', hdenom_pos.ne'])
  refine ⟨astar, ⟨u, v, hsol, hv_top, hstab⟩, fun b ⟨_, _, hsol', _, _⟩ ↦
    Lp.ext (unique_isKelvinVoigtWeakSol_variableMass hT hα hΛ hθ0 hsmall hι_inj hι_dense
      hc_symm hc_nn hk_symm hk_nn hcoer hdom hM_meas hM_bd hsol' hsol).2.2⟩

/-- **Automatic $L^\infty(0, T; V)$ velocity regularity** for any forward variable-mass
Kelvin–Voigt weak solution under `4 * Λ * T < 1 - θ ^ 2`. -/
theorem memLp_top_of_isKelvinVoigtWeakSol_variableMass
    {f : Lp H 2 (volume.restrict (Ioc 0 T))} {u v : ℝ → V} {a : ℝ → H}
    (hsol : IsKelvinVoigtWeakSol ι cForm kForm T M f 0 0 u v a) :
    MemLp v ∞ (volume.restrict (Ioc 0 T)) := by
  obtain ⟨_, ⟨_, _, hsol₀, hv₀_top, -⟩, -⟩ := existsUnique_isKelvinVoigtWeakSol_variableMass
    hT hα hΛ hθ0 hsmall hι_inj hι_dense hc_symm hc_nn hk_symm hk_nn hcoer hdom hM_meas hM_bd f
  have hv_eq := (unique_isKelvinVoigtWeakSol_variableMass hT hα hΛ hθ0 hsmall hι_inj hι_dense
    hc_symm hc_nn hk_symm hk_nn hcoer hdom hM_meas hM_bd hsol hsol₀).2.1
  exact hv₀_top.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
    (hv_eq t (Ioc_subset_Icc_self ht)).symm)

/-- **Full trajectory uniqueness for variable-mass backward adjoint Kelvin–Voigt weak solutions**
with arbitrary terminal data `(uT, vT)` under `4 * Λ * T < 1 - θ ^ 2`. -/
theorem unique_isBackwardKelvinVoigtWeakSol_variableMass
    {f : ℝ → H} {uT vT : V} {u₁ v₁ u₂ v₂ : ℝ → V} {a₁ a₂ : ℝ → H}
    (h₁ : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f uT vT u₁ v₁ a₁)
    (h₂ : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f uT vT u₂ v₂ a₂) :
    (∀ t ∈ Icc (0 : ℝ) T, u₁ t = u₂ t) ∧ (∀ t ∈ Icc (0 : ℝ) T, v₁ t = v₂ t) ∧
    (a₁ =ᵐ[volume.restrict (Ioc 0 T)] a₂) := by
  obtain ⟨hMrev_ae, hMrev_meas, hMrev_bd⟩ := revMass_props hθ0 M hM_meas hM_bd
  have hfwd_of : ∀ {u v : ℝ → V} {a : ℝ → H},
      IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f uT vT u v a →
      IsKelvinVoigtWeakSol ι cForm kForm T (revMass T M) (timeReverse T f) uT (-vT)
        (timeReverse T u) (-timeReverse T v) (timeReverse T a) := fun h ↦
    isKelvinVoigtWeakSol_congr_ae (isBackwardKelvinVoigtWeakSol_iff_timeReverse.mp h)
      hMrev_ae.symm EventuallyEq.rfl EventuallyEq.rfl
  obtain ⟨hu_rev, hv_rev, ha_rev⟩ := unique_isKelvinVoigtWeakSol_variableMass hT hα hΛ hθ0 hsmall
    hι_inj hι_dense hc_symm hc_nn hk_symm hk_nn hcoer hdom hMrev_meas hMrev_bd
    (hfwd_of h₁) (hfwd_of h₂)
  refine ⟨fun t ht ↦ by
      simpa only [timeReverse_apply, sub_sub_cancel] using
        hu_rev (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    fun t ht ↦ neg_injective <| by
      simpa only [Pi.neg_apply, timeReverse_apply, sub_sub_cancel] using
        hv_rev (T - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  filter_upwards [(measurePreserving_sub_left_Ioc T).quasiMeasurePreserving.ae ha_rev] with t ht
  simpa only [timeReverse_apply, sub_sub_cancel] using ht

/-- **Backward-in-time adjoint variable-mass Kelvin–Voigt well-posedness, $L^\infty(0, T; V)$
velocity regularity, and stability.** -/
theorem existsUnique_isBackwardKelvinVoigtWeakSol_variableMass
    (f : Lp H 2 (volume.restrict (Ioc 0 T))) :
    ∃! a : Lp H 2 (volume.restrict (Ioc 0 T)),
      ∃ u v : ℝ → V, IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f 0 0 u v a ∧
        MemLp v ∞ (volume.restrict (Ioc 0 T)) ∧
        ‖a‖ ≤ (Real.sqrt (1 - 4 * Λ * T) - θ)⁻¹ * ‖f‖ := by
  obtain ⟨hMrev_ae, hMrev_meas, hMrev_bd⟩ := revMass_props hθ0 M hM_meas hM_bd
  let fRev := timeReverseLp T f
  obtain ⟨aRev, ⟨uRev, vRev, hsolRev, hvRev_top, hnormRev⟩, -⟩ :=
    existsUnique_isKelvinVoigtWeakSol_variableMass hT hα hΛ hθ0 hsmall hι_inj hι_dense
      hc_symm hc_nn hk_symm hk_nn hcoer hdom hMrev_meas hMrev_bd fRev
  let a := timeReverseLp T aRev
  have ha_rev : (aRev : ℝ → H) =ᵐ[volume.restrict (Ioc 0 T)] timeReverse T a := by
    simpa [a] using coeFn_timeReverseLp T a
  have hsol : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f 0 0
      (timeReverse T uRev) (-timeReverse T vRev) a := by
    rw [isBackwardKelvinVoigtWeakSol_iff_timeReverse, timeReverse_timeReverse, neg_zero,
      show -timeReverse T (-timeReverse T vRev) = vRev by
        ext t; simp only [Pi.neg_apply, timeReverse_apply, sub_sub_cancel, neg_neg]]
    exact isKelvinVoigtWeakSol_congr_ae hsolRev hMrev_ae (coeFn_timeReverseLp T f) ha_rev
  have ha_norm : ‖a‖ ≤ (Real.sqrt (1 - 4 * Λ * T) - θ)⁻¹ * ‖f‖ := by
    rw [show ‖a‖ = ‖aRev‖ from (timeReverseLp T).norm_map aRev,
      ← show ‖fRev‖ = ‖f‖ from (timeReverseLp T).norm_map f]; exact hnormRev
  refine ⟨a, ⟨timeReverse T uRev, -timeReverse T vRev, hsol,
      (memLp_timeReverse_Ioc_iff.mpr hvRev_top).neg, ha_norm⟩, fun b ⟨_, _, hsolb, _, _⟩ ↦
    Lp.ext (unique_isBackwardKelvinVoigtWeakSol_variableMass hT hα hΛ hθ0 hsmall hι_inj hι_dense
      hc_symm hc_nn hk_symm hk_nn hcoer hdom hM_meas hM_bd hsolb hsol).2.2⟩

/-- **Automatic $L^\infty(0, T; V)$ velocity regularity** for any backward adjoint variable-mass
Kelvin–Voigt weak solution under `4 * Λ * T < 1 - θ ^ 2`. -/
theorem memLp_top_of_isBackwardKelvinVoigtWeakSol_variableMass
    {f : Lp H 2 (volume.restrict (Ioc 0 T))} {u v : ℝ → V} {a : ℝ → H}
    (hsol : IsBackwardKelvinVoigtWeakSol ι cForm kForm T M f 0 0 u v a) :
    MemLp v ∞ (volume.restrict (Ioc 0 T)) := by
  obtain ⟨_, ⟨_, _, hsol₀, hv₀_top, -⟩, -⟩ :=
    existsUnique_isBackwardKelvinVoigtWeakSol_variableMass hT hα hΛ hθ0 hsmall hι_inj hι_dense
      hc_symm hc_nn hk_symm hk_nn hcoer hdom hM_meas hM_bd f
  have hv_eq := (unique_isBackwardKelvinVoigtWeakSol_variableMass hT hα hΛ hθ0 hsmall hι_inj
    hι_dense hc_symm hc_nn hk_symm hk_nn hcoer hdom hM_meas hM_bd hsol hsol₀).2.1
  exact hv₀_top.ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
    (hv_eq t (Ioc_subset_Icc_self ht)).symm)

end VariableMassTheorems
end VariableMassAndAdjoint

/-! ### Part 4: Joint-hypothesis non-vacuity checks -/

section Witnesses

private lemma witness_1d_M_bd :
    ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
      ‖ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ (1 / 2 : ℝ) :=
  fun _ _ ↦ by
    rw [show ContinuousLinearMap.id ℝ ℝ - (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ =
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ by ext; norm_num,
      norm_smul, Real.norm_of_nonneg (by norm_num), ContinuousLinearMap.norm_id]
    simp

-- Explicit 1D non-vacuity check for forward variable-mass Kelvin–Voigt well-posedness.
example :
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    let f : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    ∃ a : Lp ℝ 2 μ, ∃ u v : ℝ → ℝ,
      IsKelvinVoigtWeakSol (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        ((1 / 4 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) (1 / 2)
        (fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) f 0 0 u v a ∧
      MemLp v ∞ μ ∧ ‖a‖ ≤ (Real.sqrt (1 - 4 * (1 / 4 : ℝ) * (1 / 2)) - (1 / 2 : ℝ))⁻¹ * ‖f‖ := by
  intro μ _ f
  exact (existsUnique_isKelvinVoigtWeakSol_variableMass
    (ι := ContinuousLinearMap.id ℝ ℝ) (cForm := ContinuousLinearMap.mul ℝ ℝ)
    (kForm := (1 / 4 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) (T := 1 / 2) (α := 1) (Λ := 1 / 4)
    (θ := 1 / 2) (M := fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Function.injective_id denseRange_id
    mul_comm mul_self_nonneg (fun _ _ ↦ by simp [mul_comm]) (fun x ↦ by simp [mul_self_nonneg x])
    (fun x ↦ by simp [sq, mul_self_nonneg x]) (fun _ ↦ by simp) (fun _ ↦ aestronglyMeasurable_const)
    witness_1d_M_bd f).exists

-- Explicit 1D non-vacuity check for backward variable-mass Kelvin–Voigt well-posedness.
example :
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    let f : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    ∃ a : Lp ℝ 2 μ, ∃ u v : ℝ → ℝ,
      IsBackwardKelvinVoigtWeakSol (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
        ((1 / 4 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) (1 / 2)
        (fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) f 0 0 u v a ∧
      MemLp v ∞ μ ∧ ‖a‖ ≤ (Real.sqrt (1 - 4 * (1 / 4 : ℝ) * (1 / 2)) - (1 / 2 : ℝ))⁻¹ * ‖f‖ := by
  intro μ _ f
  exact (existsUnique_isBackwardKelvinVoigtWeakSol_variableMass
    (ι := ContinuousLinearMap.id ℝ ℝ) (cForm := ContinuousLinearMap.mul ℝ ℝ)
    (kForm := (1 / 4 : ℝ) • ContinuousLinearMap.mul ℝ ℝ) (T := 1 / 2) (α := 1) (Λ := 1 / 4)
    (θ := 1 / 2) (M := fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) Function.injective_id denseRange_id
    mul_comm mul_self_nonneg (fun _ _ ↦ by simp [mul_comm]) (fun x ↦ by simp [mul_self_nonneg x])
    (fun x ↦ by simp [sq, mul_self_nonneg x]) (fun _ ↦ by simp) (fun _ ↦ aestronglyMeasurable_const)
    witness_1d_M_bd f).exists

end Witnesses
end PaperLib.Analysis.PDE.KelvinVoigtWave
