module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannHeatBounds
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Continuous-Kernel `L^q → L^p` Integral Operators and Scalar Neumann Heat Operators

Constructs general continuous-kernel integral operators
`(T_K f)(x) = ∫ y in Ω, K x y (f y)` as bounded linear maps `Lp E q (volume.restrict Ω) →L[ℝ]
Lp F p (volume.restrict Ω)`, proves the uniform Young–Schur interpolation bound
`‖T_K f‖_p ≤ M_∞^{1/q - 1/p} M_1^{1 - (1/q - 1/p)} ‖f‖_q` for all `1 ≤ q ≤ p ≤ ∞` with constant
`1`, defines the scalar Neumann heat operator family `neumannHeatOp`, and proves both general
`L^q → L^p` smoothing bounds and mean-zero exponential dispersive estimates at rate `S.gap`.
-/

open MeasureTheory Set Filter TopologicalSpace Topology Real
open scoped ENNReal NNReal ContDiff InnerProductSpace BigOperators
open TauCeti.PDE

namespace PaperLib.Analysis.NonlinearParabolicRegularity

public section

noncomputable section

/-! ### Section 1: Continuous-Kernel Integral Operators on `Lp` -/

section ContinuousKernelOperators

variable {n : ℕ}

private lemma enorm_eq_ofReal_norm {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖v‖ₑ = ENNReal.ofReal ‖v‖ := by
  rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl

private lemma enorm_clm_apply_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (v : E) :
    ‖L v‖ₑ ≤ ‖L‖ₑ * ‖v‖ₑ := by
  rw [enorm_eq_ofReal_norm, enorm_eq_ofReal_norm, enorm_eq_ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (L.le_opNorm v)

private lemma rpow_le_max_one {a s : ℝ} (ha : 0 ≤ a) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    a ^ s ≤ max 1 a := by
  rcases le_or_gt a 1 with ha1 | ha1
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp
      · rw [Real.zero_rpow hs_pos.ne']; exact le_max_of_le_left zero_le_one
    · exact (Real.rpow_le_one ha ha1 hs0).trans (le_max_left 1 a)
  · exact (Real.rpow_le_rpow_of_exponent_le ha1.le hs1).trans
      (by rw [Real.rpow_one]; exact le_max_right 1 a)

/-- Pointwise Bochner integral `(T_K f)(x) = ∫ y in Ω, K x y (f y)` for an `L^q(Ω)` function `f`
and an operator-valued kernel `K : ℝⁿ → ℝⁿ → (E →L[ℝ] F)`. -/
def continuousKernelEval (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ≥0∞} (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F))
    (f : Lp E q (volume.restrict Ω)) (x : EuclideanSpace ℝ (Fin n)) : F :=
  ∫ y in Ω, K x y (f y)

theorem continuousKernelEval_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ≥0∞} (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F))
    (f : Lp E q (volume.restrict Ω)) (x : EuclideanSpace ℝ (Fin n)) :
    continuousKernelEval Ω K f x = ∫ y in Ω, K x y (f y) := by
  rw [continuousKernelEval]

@[simp]
theorem continuousKernelEval_zero (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ≥0∞} (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F))
    (x : EuclideanSpace ℝ (Fin n)) :
    continuousKernelEval Ω K (0 : Lp E q (volume.restrict Ω)) x = 0 := by
  rw [continuousKernelEval_def]
  have h0 : (fun y ↦ K x y ((0 : Lp E q (volume.restrict Ω)) y)) =ᵐ[volume.restrict Ω]
      fun _ ↦ (0 : F) := by
    filter_upwards [Lp.coeFn_zero E q (volume.restrict Ω)] with y hy
    rw [hy, Pi.zero_apply, map_zero]
  rw [integral_congr_ae h0, integral_zero]

/-- For a kernel `K` continuous on `closure Ω ×ˢ closure Ω` and `f ∈ L^q(Ω)` (`q ≥ 1`), the
integrand `y ↦ K x y (f y)` is integrable on `Ω` for every `x ∈ closure Ω`. -/
theorem integrable_continuousKernel_apply {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F)}
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (f : Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun y ↦ K x y (f y))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hf_int : Integrable (f : EuclideanSpace ℝ (Fin n) → E) μ :=
    (Lp.memLp f).integrable Fact.out
  have hKprod : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isCompact_closure.prod hΩ.isCompact_closure
  obtain ⟨M, hM⟩ := hKprod.exists_bound_of_continuousOn hK
  have hKx : ContinuousOn (K x) (closure (Ω : Set _)) :=
    hK.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
  have hmeas : AEStronglyMeasurable (fun y ↦ K x y (f y)) μ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.comp_aestronglyMeasurable
      (((hKx.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet).prodMk
        (Lp.aestronglyMeasurable f))
  refine (hf_int.norm.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  exact (ContinuousLinearMap.le_opNorm (K x y) (f y)).trans
    (mul_le_mul_of_nonneg_right (hM (x, y) ⟨hx, subset_closure hy⟩) (norm_nonneg _))

/-- Pointwise evaluation `x ↦ ∫ y in Ω, K x y (f y)` is continuous on `closure Ω`. -/
theorem continuousOn_continuousKernelEval {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F)}
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (f : Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ContinuousOn (continuousKernelEval (Ω : Set (EuclideanSpace ℝ (Fin n))) K f)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hf_int : Integrable (f : EuclideanSpace ℝ (Fin n) → E) μ :=
    (Lp.memLp f).integrable Fact.out
  have hKprod : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
      closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    hΩ.isCompact_closure.prod hΩ.isCompact_closure
  obtain ⟨M, hM⟩ := hKprod.exists_bound_of_continuousOn hK
  refine continuousOn_of_dominated (μ := μ) (bound := fun y ↦ M * ‖f y‖) ?_ ?_
    (hf_int.norm.const_mul M) ?_
  · intro x hx
    have hKx : ContinuousOn (K x) (closure (Ω : Set _)) :=
      hK.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous
      |>.comp_aestronglyMeasurable
        (((hKx.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet).prodMk
          (Lp.aestronglyMeasurable f))
  · intro x hx
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    exact (ContinuousLinearMap.le_opNorm (K x y) (f y)).trans
      (mul_le_mul_of_nonneg_right (hM (x, y) ⟨hx, subset_closure hy⟩) (norm_nonneg _))
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have hKy : ContinuousOn (fun x ↦ K x y) (closure (Ω : Set _)) :=
      hK.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, subset_closure hy⟩
    exact (ContinuousLinearMap.apply ℝ F (f y)).continuous.comp_continuousOn hKy

private lemma integral_norm_Lp_le {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E : Type*} [NormedAddCommGroup E]
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖f y‖ ≤
      ‖f‖ * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - q.toReal⁻¹) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hf_int : Integrable (f : EuclideanSpace ℝ (Fin n) → E) μ :=
    (Lp.memLp f).integrable Fact.out
  have h1 : eLpNorm f 1 μ = ENNReal.ofReal (∫ y in (Ω : Set _), ‖f y‖) := by
    rw [eLpNorm_one_eq_lintegral_eNorm, ofReal_integral_norm_eq_lintegral_eNorm hf_int]
    exact Lp.aestronglyMeasurable f
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ q)
    (Lp.aestronglyMeasurable f) (μ := μ)
  have hμ_univ : μ Set.univ = volume (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    simp [μ]
  have hμ_ne : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) ≠ ⊤ :=
    hΩ.measure_lt_top.ne
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal = 1 - q.toReal⁻¹ := by
    simp [one_div]
  have hnn : 0 ≤ 1 - q.toReal⁻¹ := by
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp
    · have hq1 : (1 : ℝ) ≤ q.toReal := by
        simpa using ENNReal.toReal_mono hq_top (Fact.out : (1 : ℝ≥0∞) ≤ q)
      have hinv : q.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
      linarith
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f)
    (ENNReal.rpow_ne_top_of_nonneg (by rw [hexp]; exact hnn) (by rw [hμ_univ]; exact hμ_ne))) hle
  rw [h1, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
    ← Lp.norm_def, hexp, hμ_univ, ← ENNReal.toReal_rpow] at htr
  exact htr

private lemma memLp_continuousKernelEval {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F)}
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (f : Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemLp (continuousKernelEval (Ω : Set (EuclideanSpace ℝ (Fin n))) K f) p
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (continuousOn_continuousKernelEval hΩ hK f)
  exact MemLp.of_bound
    (((continuousOn_continuousKernelEval hΩ hK f).mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet) B
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hB x (subset_closure hx))

private noncomputable def kernelSupBound {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F)}
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) : ℝ :=
  max 0 (Classical.choose ((hΩ.isCompact_closure.prod
    hΩ.isCompact_closure).exists_bound_of_continuousOn hK))

private lemma norm_toLp_continuousKernelEval_le {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : ℝ≥0∞)
    {K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F)}
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (f : Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖(memLp_continuousKernelEval hΩ p hK f).toLp
      (continuousKernelEval (Ω : Set (EuclideanSpace ℝ (Fin n))) K f)‖ ≤
    (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ p.toReal⁻¹ *
      (kernelSupBound hΩ hK *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - q.toReal⁻¹)) * ‖f‖ := by
  let Ωs : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict Ωs
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hKprod : IsCompact (closure Ωs ×ˢ closure Ωs) :=
    hΩ.isCompact_closure.prod hΩ.isCompact_closure
  have hM_nn : 0 ≤ kernelSupBound hΩ hK := le_max_left _ _
  have hM : ∀ z ∈ closure Ωs ×ˢ closure Ωs, ‖Function.uncurry K z‖ ≤ kernelSupBound hΩ hK :=
    fun z hz ↦ (Classical.choose_spec (hKprod.exists_bound_of_continuousOn hK) z hz).trans
      (le_max_right _ _)
  have hpt : ∀ᵐ x ∂μ, ‖continuousKernelEval Ωs K f x‖ ≤
      kernelSupBound hΩ hK * (‖f‖ * (volume.real Ωs) ^ (1 - q.toReal⁻¹)) := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [continuousKernelEval_def]
    have hkf : Integrable (fun y ↦ K x y (f y)) μ :=
      integrable_continuousKernel_apply hΩ hK f (subset_closure hx)
    have h1 : ‖∫ y, K x y (f y) ∂μ‖ ≤ ∫ y, ‖K x y (f y)‖ ∂μ :=
      norm_integral_le_integral_norm _
    have h2 : ∫ y, ‖K x y (f y)‖ ∂μ ≤ ∫ y, kernelSupBound hΩ hK * ‖f y‖ ∂μ := by
      refine integral_mono_ae hkf.norm
        (((Lp.memLp f).integrable Fact.out).norm.const_mul (kernelSupBound hΩ hK)) ?_
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
      exact (ContinuousLinearMap.le_opNorm (K x y) (f y)).trans
        (mul_le_mul_of_nonneg_right (hM (x, y) ⟨subset_closure hx, subset_closure hy⟩)
          (norm_nonneg _))
    have h3 : ∫ y, kernelSupBound hΩ hK * ‖f y‖ ∂μ =
        kernelSupBound hΩ hK * ∫ y, ‖f y‖ ∂μ := integral_const_mul _ _
    have h4 : kernelSupBound hΩ hK * ∫ y, ‖f y‖ ∂μ ≤
        kernelSupBound hΩ hK * (‖f‖ * (volume.real Ωs) ^ (1 - q.toReal⁻¹)) :=
      mul_le_mul_of_nonneg_left (integral_norm_Lp_le hΩ f) hM_nn
    exact h1.trans (h2.trans (h3.trans_le h4))
  have hbound := eLpNorm_le_of_ae_bound (p := p)
    (memLp_continuousKernelEval hΩ p hK f).aestronglyMeasurable hpt
  have hμ_univ : μ Set.univ = volume Ωs := by simp [μ]
  have hμ_ne : volume Ωs ≠ ⊤ := hΩ.measure_lt_top.ne
  rw [Lp.norm_def,
    show eLpNorm ((memLp_continuousKernelEval hΩ p hK f).toLp
      (continuousKernelEval Ωs K f)) p μ =
      eLpNorm (continuousKernelEval Ωs K f) p μ from
    eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by rw [hμ_univ]; exact hμ_ne))
    ENNReal.ofReal_ne_top) hbound
  rw [ENNReal.toReal_mul, hμ_univ, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (by positivity)] at htr
  exact htr.trans_eq (by dsimp only [Ωs, Measure.real]; ring)

/-- The continuous-kernel integral operator `T_K : L^q(Ω; E) →L[ℝ] L^p(Ω; F)` associated with
a kernel `K : ℝⁿ → ℝⁿ → (E →L[ℝ] F)` continuous on `closure Ω ×ˢ closure Ω`. -/
def continuousKernelOpLp {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)]
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F))
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp F p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (memLp_continuousKernelEval hΩ p hK f).toLp (continuousKernelEval (Ω : Set _) K f)
      map_add' := fun f g ↦ by
        let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
        rw [Lp.ext_iff]
        refine (MemLp.coeFn_toLp _).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
        filter_upwards [MemLp.coeFn_toLp (memLp_continuousKernelEval hΩ p hK f),
          MemLp.coeFn_toLp (memLp_continuousKernelEval hΩ p hK g),
          ae_restrict_mem Ω.isOpen.measurableSet] with x hfx hgx hx
        rw [Pi.add_apply, hfx, hgx, continuousKernelEval_def, continuousKernelEval_def,
          continuousKernelEval_def]
        have hfg : (fun y ↦ K x y ((f + g) y)) =ᵐ[μ] fun y ↦ K x y (f y) + K x y (g y) := by
          filter_upwards [Lp.coeFn_add f g] with y hy
          rw [hy, Pi.add_apply, map_add]
        rw [integral_congr_ae hfg,
          integral_add (integrable_continuousKernel_apply hΩ hK f (subset_closure hx))
            (integrable_continuousKernel_apply hΩ hK g (subset_closure hx))]
      map_smul' := fun c f ↦ by
        let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
        rw [Lp.ext_iff]
        refine (MemLp.coeFn_toLp _).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
        filter_upwards [MemLp.coeFn_toLp (memLp_continuousKernelEval hΩ p hK f),
          ae_restrict_mem Ω.isOpen.measurableSet] with x hfx _
        rw [RingHom.id_apply, Pi.smul_apply, hfx, continuousKernelEval_def,
          continuousKernelEval_def]
        have hcf : (fun y ↦ K x y ((c • f) y)) =ᵐ[μ] fun y ↦ c • K x y (f y) := by
          filter_upwards [Lp.coeFn_smul c f] with y hy
          rw [hy, Pi.smul_apply, map_smul]
        rw [integral_congr_ae hcf, integral_smul] }
    ((volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ p.toReal⁻¹ *
      (kernelSupBound hΩ hK *
        (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - q.toReal⁻¹)))
    (fun f ↦ norm_toLp_continuousKernelEval_le hΩ p hK f)

/-- Almost-everywhere pointwise representation of `continuousKernelOpLp`. -/
theorem continuousKernelOpLp_ae_eq {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)]
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F))
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (f : Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (continuousKernelOpLp hΩ q p K hK f : EuclideanSpace ℝ (Fin n) → F)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      continuousKernelEval (Ω : Set (EuclideanSpace ℝ (Fin n))) K f := by
  unfold continuousKernelOpLp
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

/-- **Uniform Young–Schur `L^q → L^p` bound** (`1 ≤ q ≤ p ≤ ∞`, constant `1`):
if `‖K x y‖ ≤ M_∞` pointwise and both row and column `L¹` integrals of `‖K‖` are `≤ M₁`, then
`‖T_K f‖_p ≤ M_∞^{1/q - 1/p} * M₁^{1 - (1/q - 1/p)} * ‖f‖_q`. -/
theorem norm_continuousKernelOpLp_le {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hqp : q ≤ p)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F))
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {M_inf M₁ : ℝ} (hMinf_nn : 0 ≤ M_inf) (hM1_nn : 0 ≤ M₁)
    (hMinf : ∀ x ∈ (Ω : Set _), ∀ y ∈ (Ω : Set _), ‖K x y‖ ≤ M_inf)
    (hrow : ∀ x ∈ (Ω : Set _), ∫ y in (Ω : Set _), ‖K x y‖ ≤ M₁)
    (hcol : ∀ y ∈ (Ω : Set _), ∫ x in (Ω : Set _), ‖K x y‖ ≤ M₁)
    (f : Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖continuousKernelOpLp hΩ q p K hK f‖ ≤
      M_inf ^ (q.toReal⁻¹ - p.toReal⁻¹) *
        M₁ ^ (1 - (q.toReal⁻¹ - p.toReal⁻¹)) * ‖f‖ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  -- Handle degenerate cases `M_inf = 0` or `M₁ = 0` first.
  have hzero_op : (∀ x ∈ (Ω : Set _), ∀ y ∈ (Ω : Set _), K x y = 0) →
      ‖continuousKernelOpLp hΩ q p K hK f‖ ≤
        M_inf ^ (q.toReal⁻¹ - p.toReal⁻¹) *
          M₁ ^ (1 - (q.toReal⁻¹ - p.toReal⁻¹)) * ‖f‖ := fun hKz ↦ by
    have h0 : continuousKernelOpLp hΩ q p K hK f = 0 := by
      rw [Lp.ext_iff]
      refine (continuousKernelOpLp_ae_eq hΩ q p K hK f).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_zero F p μ).symm
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [continuousKernelEval_def, Pi.zero_apply]
      have hiy : (fun y ↦ K x y (f y)) =ᵐ[μ] fun _ ↦ (0 : F) := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
        simp [hKz x hx y hy]
      rw [integral_congr_ae hiy, integral_zero]
    rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hMinf_nn _) (Real.rpow_nonneg hM1_nn _))
      (norm_nonneg _)
  rcases eq_or_lt_of_le hMinf_nn with rfl | hMinf_pos
  · exact hzero_op fun x hx y hy ↦ norm_le_zero_iff.mp (hMinf x hx y hy)
  rcases eq_or_lt_of_le hM1_nn with rfl | hM1_pos
  · refine hzero_op fun x hx y hy ↦ norm_le_zero_iff.mp ?_
    have hKx : ContinuousOn (fun z ↦ ‖K x z‖) (Ω : Set _) :=
      (hK.comp (continuousOn_const.prodMk continuousOn_id)
        fun z hz ↦ ⟨subset_closure hx, subset_closure hz⟩).norm
    have hint0 : ∫ z in (Ω : Set _), ‖K x z‖ = 0 :=
      le_antisymm (hrow x hx) (integral_nonneg fun _ ↦ norm_nonneg _)
    have hae0 : (fun z ↦ ‖K x z‖) =ᵐ[μ] 0 := by
      have hint : IntegrableOn (fun z ↦ ‖K x z‖) (Ω : Set _) volume :=
        ((hK.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz ↦ ⟨subset_closure hx, hz⟩).norm.integrableOn_compact
            hΩ.isCompact_closure).mono_set subset_closure
      exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hint).mp hint0
    by_contra hpos
    push Not at hpos
    have hopen : IsOpen ((Ω : Set _) ∩ {z | 0 < ‖K x z‖}) :=
      hKx.isOpen_inter_preimage Ω.isOpen isOpen_Ioi
    have hne : ((Ω : Set _) ∩ {z | 0 < ‖K x z‖}).Nonempty := ⟨y, hy, hpos⟩
    have hvol : 0 < volume ((Ω : Set _) ∩ {z | 0 < ‖K x z‖}) :=
      hopen.measure_pos volume hne
    have hμ0 : μ {z | ‖K x z‖ ≠ 0} = 0 := by
      rw [← ae_iff]
      filter_upwards [hae0] with z hz
      exact hz
    have hvol0 : volume ((Ω : Set _) ∩ {z | 0 < ‖K x z‖}) = 0 := by
      have hsub_Ω : (Ω : Set _) ∩ {z | 0 < ‖K x z‖} ⊆ (Ω : Set _) := Set.inter_subset_left
      have heq_μ : μ ((Ω : Set _) ∩ {z | 0 < ‖K x z‖}) =
          volume ((Ω : Set _) ∩ {z | 0 < ‖K x z‖}) := by
        dsimp only [μ]
        rw [Measure.restrict_apply hopen.measurableSet, Set.inter_eq_left.mpr hsub_Ω]
      rw [← heq_μ]
      exact measure_mono_null (fun z hz ↦ ne_of_gt hz.2) hμ0
    exact hvol.ne' hvol0
  -- Main non-degenerate case: `0 < M_inf` and `0 < M₁`.
  let θ : ℝ := q.toReal⁻¹ - p.toReal⁻¹
  let k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x y ↦ ‖K x y‖ₑ
  let g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y ↦ ‖f y‖ₑ
  have hprod_eq : μ.prod μ = (volume.prod volume).restrict
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    Measure.prod_restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hk_meas : AEMeasurable (Function.uncurry k) (μ.prod μ) := by
    rw [hprod_eq]
    have hkc : ContinuousOn (Function.uncurry k)
        ((Ω : Set _) ×ˢ (Ω : Set _)) :=
      (continuous_eNorm.comp_continuousOn hK).mono (Set.prod_mono subset_closure subset_closure)
    exact hkc.aemeasurable (Ω.isOpen.measurableSet.prod Ω.isOpen.measurableSet)
  have hg_meas : AEMeasurable g μ := (Lp.aestronglyMeasurable f).eNorm
  have hrow_e : ∀ᵐ x ∂μ, (∫⁻ y, k x y ∂μ) ≤ ENNReal.ofReal M₁ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hint : Integrable (fun y ↦ ‖K x y‖) μ :=
      ((hK.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨subset_closure hx, hy⟩).norm.integrableOn_compact
          hΩ.isCompact_closure).mono_set subset_closure
    have heq : ∫⁻ y, k x y ∂μ = ENNReal.ofReal (∫ y in (Ω : Set _), ‖K x y‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]
      congr 1; funext y; exact enorm_eq_ofReal_norm (K x y)
    rw [heq]; exact ENNReal.ofReal_le_ofReal (hrow x hx)
  have hcol_e : ∀ᵐ y ∂μ, (∫⁻ x, k x y ∂μ) ≤ ENNReal.ofReal M₁ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    have hint : Integrable (fun x ↦ ‖K x y‖) μ :=
      ((hK.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, subset_closure hy⟩).norm.integrableOn_compact
          hΩ.isCompact_closure).mono_set subset_closure
    have heq : ∫⁻ x, k x y ∂μ = ENNReal.ofReal (∫ x in (Ω : Set _), ‖K x y‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]
      congr 1; funext x; exact enorm_eq_ofReal_norm (K x y)
    rw [heq]; exact ENNReal.ofReal_le_ofReal (hcol y hy)
  have hT_le_lint : eLpNorm (continuousKernelOpLp hΩ q p K hK f) p μ ≤
      eLpNorm (fun x ↦ ∫⁻ y, k x y * g y ∂μ) p μ := by
    refine eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [continuousKernelOpLp_ae_eq hΩ q p K hK f,
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx _
    rw [hx, continuousKernelEval_def, eNorm_eq_self]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    exact lintegral_mono fun y ↦ enorm_clm_apply_le (K x y) (f y)
  have hge_enorm : eLpNorm g q μ = eLpNorm f q μ :=
    eLpNorm_congr_eNorm_ae hg_meas.aestronglyMeasurable (Lp.aestronglyMeasurable f)
      (ae_of_all _ fun _ ↦ eNorm_eq_self _)
  -- Core `ENNReal` estimate for the `L^q → L^p` lintegral operator.
  have hcore : eLpNorm (fun x ↦ ∫⁻ y, k x y * g y ∂μ) p μ ≤
      ENNReal.ofReal (M_inf ^ θ * M₁ ^ (1 - θ)) * eLpNorm f q μ := by
    have hkg_meas : AEMeasurable (fun x ↦ ∫⁻ y, k x y * g y ∂μ) μ :=
      (hk_meas.mul hg_meas.comp_snd).lintegral_prod_right'
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · -- Case `p = ⊤`.
      rcases eq_or_ne q ⊤ with rfl | hq_top
      · -- Subcase `q = p = ⊤`: Schur's test at `⊤`.
        have hθ : θ = 0 := by simp [θ]
        rw [hθ, Real.rpow_zero, one_mul, sub_zero, Real.rpow_one]
        have hs := TauCeti.eLpNorm_lintegral_mul_le hk_meas hg_meas (p := ⊤) le_top hrow_e hcol_e
        simpa [ENNReal.toReal_top, hge_enorm] using hs
      · -- Subcase `1 ≤ q < ⊤, p = ⊤`.
        have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
        have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
        have hq_ge : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
        have hq_pos : 0 < q.toReal := by linarith
        have hθ : θ = q.toReal⁻¹ := by simp [θ]
        rw [eLpNorm_exponent_top hkg_meas.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        filter_upwards [hrow_e, ae_restrict_mem Ω.isOpen.measurableSet] with x hx_row hx
        rw [eNorm_eq_self]
        rcases eq_or_lt_of_le hq_ge with hq_eq1 | hq_gt1
        · -- `q = 1`
          have hq1_eq : q = 1 := by
            rw [← ENNReal.ofReal_toReal hq_top, ← hq_eq1]; simp
          rw [hθ, ← hq_eq1, inv_one, Real.rpow_one, sub_self, Real.rpow_zero, mul_one,
            ← hge_enorm, hq1_eq, eLpNorm_one_eq_lintegral_eNorm hg_meas.aestronglyMeasurable]
          simp only [eNorm_eq_self]
          calc ∫⁻ y, k x y * g y ∂μ
              ≤ ∫⁻ y, ENNReal.ofReal M_inf * g y ∂μ := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
                gcongr
                dsimp only [k]
                rw [enorm_eq_ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hMinf x hx y hy)
            _ = ENNReal.ofReal M_inf * ∫⁻ y, g y ∂μ := lintegral_const_mul'' _ hg_meas
        · -- `1 < q < ⊤`: Hölder with `q' = q / (q - 1)`.
          let q' : ℝ := q.toReal / (q.toReal - 1)
          have hqm1 : 0 < q.toReal - 1 := by linarith
          have hq'_pos : 0 < q' := div_pos hq_pos hqm1
          have hq'_ge1 : 1 ≤ q' := by
            dsimp only [q']; rw [le_div_iff₀ hqm1]; linarith
          have hconj : q'.HolderConjugate q.toReal := by
            refine ⟨?_, hq'_pos, hq_pos⟩
            dsimp only [q']; field_simp [hq_pos.ne', hqm1.ne']; ring
          have hkx_meas : AEMeasurable (k x) μ := by
            have hkc : ContinuousOn (k x) (Ω : Set _) :=
              (continuous_eNorm.comp_continuousOn
                (hK.comp (continuousOn_const.prodMk continuousOn_id)
                  fun y hy ↦ ⟨subset_closure hx, subset_closure hy⟩))
            exact hkc.aemeasurable Ω.isOpen.measurableSet
          have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hkx_meas hg_meas
          have hk_pow : ∫⁻ y, k x y ^ q' ∂μ ≤
              ENNReal.ofReal M_inf ^ (q' - 1) * ENNReal.ofReal M₁ := by
            calc ∫⁻ y, k x y ^ q' ∂μ
                ≤ ∫⁻ y, ENNReal.ofReal M_inf ^ (q' - 1) * k x y ∂μ := by
                  refine lintegral_mono_ae ?_
                  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
                  have hsplit : k x y ^ q' = k x y ^ (q' - 1) * k x y := by
                    have hadd := ENNReal.rpow_add_of_nonneg (x := k x y) (y := q' - 1) (z := 1)
                      (by linarith) zero_le_one
                    simpa only [sub_add_cancel, ENNReal.rpow_one] using hadd
                  rw [hsplit]
                  have hle : k x y ≤ ENNReal.ofReal M_inf := by
                    dsimp only [k]; rw [enorm_eq_ofReal_norm]
                    exact ENNReal.ofReal_le_ofReal (hMinf x hx y hy)
                  gcongr
              _ = ENNReal.ofReal M_inf ^ (q' - 1) * ∫⁻ y, k x y ∂μ :=
                  lintegral_const_mul'' _ hkx_meas
              _ ≤ ENNReal.ofReal M_inf ^ (q' - 1) * ENNReal.ofReal M₁ := by gcongr
          have hfac : (∫⁻ y, k x y ^ q' ∂μ) ^ (1 / q') ≤
              ENNReal.ofReal (M_inf ^ θ * M₁ ^ (1 - θ)) := by
            refine (ENNReal.rpow_le_rpow hk_pow (by positivity)).trans_eq ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              ENNReal.ofReal_rpow_of_nonneg hMinf_pos.le (by positivity),
              ENNReal.ofReal_rpow_of_nonneg hM1_pos.le (by positivity),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg hMinf_pos.le _)]
            congr 1
            have he1 : (q' - 1) * (1 / q') = θ := by
              rw [hθ]; dsimp only [q']; field_simp [hq_pos.ne', hqm1.ne']; ring
            have he2 : 1 / q' = 1 - θ := by
              rw [hθ]; dsimp only [q']; field_simp [hq_pos.ne', hqm1.ne']
            rw [he1, he2]
          have hf_eq : (∫⁻ y, g y ^ q.toReal ∂μ) ^ (1 / q.toReal) = eLpNorm f q μ := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (Lp.aestronglyMeasurable f)]
          exact hhold.trans (by rw [hf_eq]; gcongr)
    · -- Case `1 ≤ q ≤ p < ⊤`: Young's inequality for integral kernels.
      have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
      have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
      have hq_top : q ≠ ⊤ := (lt_of_le_of_lt hqp (lt_top_iff_ne_top.mpr hp_top)).ne
      have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
      have hq_ge : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq1
      have hp_ge : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
      have hqp_r : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hqp
      have hq_pos : 0 < q.toReal := by linarith
      have hp_pos : 0 < p.toReal := by linarith
      have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (inv_anti₀ hq_pos hqp_r)
      have h1mθ_pos : 0 < 1 - θ := by
        dsimp only [θ]
        have hqinv : q.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_ge
        have hpinv : 0 < p.toReal⁻¹ := inv_pos.mpr hp_pos
        linarith
      let r : ℝ := (1 - θ)⁻¹
      have hr_ge1 : 1 ≤ r := one_le_inv₀ h1mθ_pos |>.mpr (by linarith)
      have hr_eq : q.toReal⁻¹ + r⁻¹ = 1 + p.toReal⁻¹ := by
        dsimp only [r, θ]; rw [inv_inv]; ring
      let A : ℝ≥0∞ := ENNReal.ofReal M_inf ^ (r - 1) * ENNReal.ofReal M₁
      have hrow_r : ∀ᵐ x ∂μ, (∫⁻ y, k x y ^ r ∂μ) ≤ A := by
        filter_upwards [hrow_e, ae_restrict_mem Ω.isOpen.measurableSet] with x hx_row hx
        have hkx_meas : AEMeasurable (k x) μ :=
          (continuous_eNorm.comp_continuousOn
            (hK.comp (continuousOn_const.prodMk continuousOn_id)
              fun y hy ↦ ⟨subset_closure hx, subset_closure hy⟩)).aemeasurable
            Ω.isOpen.measurableSet
        calc ∫⁻ y, k x y ^ r ∂μ
            ≤ ∫⁻ y, ENNReal.ofReal M_inf ^ (r - 1) * k x y ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
              have hsplit : k x y ^ r = k x y ^ (r - 1) * k x y := by
                have hadd := ENNReal.rpow_add_of_nonneg (x := k x y) (y := r - 1) (z := 1)
                  (by linarith) zero_le_one
                simpa only [sub_add_cancel, ENNReal.rpow_one] using hadd
              rw [hsplit]
              have hle : k x y ≤ ENNReal.ofReal M_inf := by
                dsimp only [k]; rw [enorm_eq_ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hMinf x hx y hy)
              gcongr
          _ = ENNReal.ofReal M_inf ^ (r - 1) * ∫⁻ y, k x y ∂μ := lintegral_const_mul'' _ hkx_meas
          _ ≤ A := by dsimp only [A]; gcongr
      have hcol_r : ∀ᵐ y ∂μ, (∫⁻ x, k x y ^ r ∂μ) ≤ A := by
        filter_upwards [hcol_e, ae_restrict_mem Ω.isOpen.measurableSet] with y hy_col hy
        have hky_meas : AEMeasurable (fun x ↦ k x y) μ :=
          (continuous_eNorm.comp_continuousOn
            (hK.comp (continuousOn_id.prodMk continuousOn_const)
              fun x hx ↦ ⟨subset_closure hx, subset_closure hy⟩)).aemeasurable
            Ω.isOpen.measurableSet
        calc ∫⁻ x, k x y ^ r ∂μ
            ≤ ∫⁻ x, ENNReal.ofReal M_inf ^ (r - 1) * k x y ∂μ := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
              have hsplit : k x y ^ r = k x y ^ (r - 1) * k x y := by
                have hadd := ENNReal.rpow_add_of_nonneg (x := k x y) (y := r - 1) (z := 1)
                  (by linarith) zero_le_one
                simpa only [sub_add_cancel, ENNReal.rpow_one] using hadd
              rw [hsplit]
              have hle : k x y ≤ ENNReal.ofReal M_inf := by
                dsimp only [k]; rw [enorm_eq_ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hMinf x hx y hy)
              gcongr
          _ = ENNReal.ofReal M_inf ^ (r - 1) * ∫⁻ x, k x y ∂μ := lintegral_const_mul'' _ hky_meas
          _ ≤ A := by dsimp only [A]; gcongr
      have hyoung := TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq
        hk_meas hg_meas hq_ge hqp_r hr_eq hrow_r hcol_r
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hkg_meas.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top (Lp.aestronglyMeasurable f)]
      simp only [eNorm_eq_self]
      have hpow := ENNReal.rpow_le_rpow hyoung (show 0 ≤ 1 / p.toReal by positivity)
      refine hpow.trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      have hAp : A ^ (p.toReal * (1 - q.toReal⁻¹) * (1 / p.toReal)) * A ^ (1 / p.toReal) =
          A ^ (1 - θ) := by
        have ha1 : 0 ≤ p.toReal * (1 - q.toReal⁻¹) * (1 / p.toReal) := by
          have : 0 ≤ 1 - q.toReal⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hq_ge)
          positivity
        rw [← ENNReal.rpow_add_of_nonneg (x := A)
          (y := p.toReal * (1 - q.toReal⁻¹) * (1 / p.toReal)) (z := 1 / p.toReal)
          ha1 (by positivity)]
        congr 1; dsimp only [θ]; field_simp [hp_pos.ne']; ring
      have hA_val : A ^ (1 - θ) = ENNReal.ofReal (M_inf ^ θ * M₁ ^ (1 - θ)) := by
        dsimp only [A]
        rw [ENNReal.mul_rpow_of_nonneg _ _ h1mθ_pos.le, ← ENNReal.rpow_mul,
          ENNReal.ofReal_rpow_of_nonneg hMinf_pos.le (by nlinarith [hr_ge1, h1mθ_pos]),
          ENNReal.ofReal_rpow_of_nonneg hM1_pos.le h1mθ_pos.le,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hMinf_pos.le _)]
        have hexp : (r - 1) * (1 - θ) = θ := by
          dsimp only [r]; field_simp [h1mθ_pos.ne']; ring
        rw [hexp]
      have hfq : p.toReal / q.toReal * (1 / p.toReal) = 1 / q.toReal := by
        field_simp [hp_pos.ne', hq_pos.ne']
      rw [hAp, hA_val, hfq]
  -- Take `.toReal` on both sides.
  rw [Lp.norm_def, Lp.norm_def]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f))
    (hT_le_lint.trans hcore)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  exact htr

/-- Pointwise-only `L^q → L^p` bound (`1 ≤ q ≤ p ≤ ∞`) for a continuous kernel with `‖K x y‖ ≤ M`
on `Ω × Ω`: `‖T_K f‖_p ≤ max 1 (volume.real Ω) * M * ‖f‖_q`. -/
theorem norm_continuousKernelOpLp_le_of_pointwise {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hqp : q ≤ p)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F))
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ x ∈ (Ω : Set _), ∀ y ∈ (Ω : Set _), ‖K x y‖ ≤ M)
    (f : Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖continuousKernelOpLp hΩ q p K hK f‖ ≤
      max 1 (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) * M * ‖f‖ := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hrow : ∀ x ∈ (Ω : Set _), ∫ y in (Ω : Set _), ‖K x y‖ ≤ V * M := fun x hx ↦ by
    have hint : Integrable (fun y ↦ ‖K x y‖) μ :=
      ((hK.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨subset_closure hx, hy⟩).norm.integrableOn_compact
          hΩ.isCompact_closure).mono_set subset_closure
    calc ∫ y in (Ω : Set _), ‖K x y‖
        ≤ ∫ _ : EuclideanSpace ℝ (Fin n) in (Ω : Set _), M :=
          setIntegral_mono_on hint (integrable_const M) Ω.isOpen.measurableSet
            fun y hy ↦ hM x hx y hy
      _ = V * M := by simp [V, Measure.real]
  have hcol : ∀ y ∈ (Ω : Set _), ∫ x in (Ω : Set _), ‖K x y‖ ≤ V * M := fun y hy ↦ by
    have hint : Integrable (fun x ↦ ‖K x y‖) μ :=
      ((hK.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, subset_closure hy⟩).norm.integrableOn_compact
          hΩ.isCompact_closure).mono_set subset_closure
    calc ∫ x in (Ω : Set _), ‖K x y‖
        ≤ ∫ _ : EuclideanSpace ℝ (Fin n) in (Ω : Set _), M :=
          setIntegral_mono_on hint (integrable_const M) Ω.isOpen.measurableSet
            fun x hx ↦ hM x hx y hy
      _ = V * M := by simp [V, Measure.real]
  have hbd := norm_continuousKernelOpLp_le hΩ hqp K hK hM_nn (mul_nonneg hV_nn hM_nn) hM hrow hcol f
  let θ : ℝ := q.toReal⁻¹ - p.toReal⁻¹
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    · have hq_top : q ≠ ⊤ := (lt_of_le_of_lt hqp (lt_top_iff_ne_top.mpr hp_top)).ne
      have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
      have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
      exact sub_nonneg.mpr (inv_anti₀ hq_pos (ENNReal.toReal_mono hp_top hqp))
  have h1mθ_nn : 0 ≤ 1 - θ := by
    dsimp only [θ]
    have hqinv : q.toReal⁻¹ ≤ 1 := by
      rcases eq_or_ne q ⊤ with rfl | hq_top
      · simp
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q))
    have hpinv : 0 ≤ p.toReal⁻¹ := by positivity
    linarith
  have h1mθ_le1 : 1 - θ ≤ 1 := by linarith
  have hfac : M ^ θ * (V * M) ^ (1 - θ) ≤ max 1 V * M := by
    rcases eq_or_lt_of_le hM_nn with rfl | hM_pos
    · rw [mul_zero]
      rcases eq_or_lt_of_le hθ_nn with hθ0 | hθ_pos
      · rw [← hθ0, sub_zero, Real.rpow_one, mul_zero]; simp
      · rw [Real.zero_rpow hθ_pos.ne', zero_mul]; simp
    · rw [Real.mul_rpow hV_nn hM_pos.le]
      have hMpow : M ^ θ * M ^ (1 - θ) = M := by
        rw [← Real.rpow_add hM_pos, add_sub_cancel, Real.rpow_one]
      calc M ^ θ * (V ^ (1 - θ) * M ^ (1 - θ))
          = V ^ (1 - θ) * (M ^ θ * M ^ (1 - θ)) := by ring
        _ = V ^ (1 - θ) * M := by rw [hMpow]
        _ ≤ max 1 V * M := mul_le_mul_of_nonneg_right
            (rpow_le_max_one hV_nn h1mθ_nn h1mθ_le1) hM_pos.le
  exact hbd.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))

/-- Scaling specialization of `norm_continuousKernelOpLp_le`: if `M_∞ = C₀ t^{-α - n/2}` and
`M₁ = C₁ t^{-α}` for `t > 0`, then `‖T_K f‖_p ≤ max C₀ C₁ * t^{-α - (n/2)(1/q - 1/p)} * ‖f‖_q`. -/
theorem norm_continuousKernelOpLp_le_scaling {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)] (hqp : q ≤ p)
    (K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (E →L[ℝ] F))
    (hK : ContinuousOn (Function.uncurry K)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {t α C₀ C₁ : ℝ} (ht : 0 < t) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hMinf : ∀ x ∈ (Ω : Set _), ∀ y ∈ (Ω : Set _),
      ‖K x y‖ ≤ C₀ * t ^ (-α - (n : ℝ) / 2))
    (hrow : ∀ x ∈ (Ω : Set _), ∫ y in (Ω : Set _), ‖K x y‖ ≤ C₁ * t ^ (-α))
    (hcol : ∀ y ∈ (Ω : Set _), ∫ x in (Ω : Set _), ‖K x y‖ ≤ C₁ * t ^ (-α))
    (f : Lp E q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖continuousKernelOpLp hΩ q p K hK f‖ ≤
      max C₀ C₁ * t ^ (-α - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) * ‖f‖ := by
  let θ : ℝ := q.toReal⁻¹ - p.toReal⁻¹
  have hθ_nn : 0 ≤ θ := by
    dsimp only [θ]
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · simp
    · have hq_top : q ≠ ⊤ := (lt_of_le_of_lt hqp (lt_top_iff_ne_top.mpr hp_top)).ne
      have hq1 : (1 : ℝ≥0∞) ≤ q := Fact.out
      have hq_pos : 0 < q.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le hq1).ne' hq_top
      exact sub_nonneg.mpr (inv_anti₀ hq_pos (ENNReal.toReal_mono hp_top hqp))
  have h1mθ_nn : 0 ≤ 1 - θ := by
    dsimp only [θ]
    have hqinv : q.toReal⁻¹ ≤ 1 := by
      rcases eq_or_ne q ⊤ with rfl | hq_top
      · simp
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q))
    have hpinv : 0 ≤ p.toReal⁻¹ := by positivity
    linarith
  have hbd := norm_continuousKernelOpLp_le hΩ hqp K hK (by positivity) (by positivity)
    hMinf hrow hcol f
  let C : ℝ := max C₀ C₁
  have hC_nn : 0 ≤ C := le_trans hC₀ (le_max_left C₀ C₁)
  have hfac : (C₀ * t ^ (-α - (n : ℝ) / 2)) ^ θ * (C₁ * t ^ (-α)) ^ (1 - θ) ≤
      C * t ^ (-α - (n : ℝ) / 2 * θ) := by
    rw [Real.mul_rpow hC₀ (Real.rpow_nonneg ht.le _),
      Real.mul_rpow hC₁ (Real.rpow_nonneg ht.le _),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
    have hC_le : C₀ ^ θ * C₁ ^ (1 - θ) ≤ C := by
      rcases eq_or_lt_of_le hC_nn with hC0 | hC_pos
      · have hc0 : C₀ = 0 := le_antisymm ((le_max_left C₀ C₁).trans_eq hC0.symm) hC₀
        have hc1 : C₁ = 0 := le_antisymm ((le_max_right C₀ C₁).trans_eq hC0.symm) hC₁
        rw [← hC0, hc0, hc1]
        rcases eq_or_lt_of_le hθ_nn with hθ0 | hθ_pos
        · rw [← hθ0, sub_zero, Real.rpow_one, mul_zero]
        · rw [Real.zero_rpow hθ_pos.ne', zero_mul]
      · calc C₀ ^ θ * C₁ ^ (1 - θ)
            ≤ C ^ θ * C ^ (1 - θ) := mul_le_mul
              (Real.rpow_le_rpow hC₀ (le_max_left C₀ C₁) hθ_nn)
              (Real.rpow_le_rpow hC₁ (le_max_right C₀ C₁) h1mθ_nn)
              (Real.rpow_nonneg hC₁ _) (Real.rpow_nonneg hC_pos.le _)
          _ = C := by rw [← Real.rpow_add hC_pos, add_sub_cancel, Real.rpow_one]
    have ht_eq : t ^ ((-α - (n : ℝ) / 2) * θ) * t ^ (-α * (1 - θ)) =
        t ^ (-α - (n : ℝ) / 2 * θ) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    calc C₀ ^ θ * t ^ ((-α - (n : ℝ) / 2) * θ) * (C₁ ^ (1 - θ) * t ^ (-α * (1 - θ)))
        = (C₀ ^ θ * C₁ ^ (1 - θ)) * (t ^ ((-α - (n : ℝ) / 2) * θ) * t ^ (-α * (1 - θ))) := by ring
      _ = (C₀ ^ θ * C₁ ^ (1 - θ)) * t ^ (-α - (n : ℝ) / 2 * θ) := by rw [ht_eq]
      _ ≤ C * t ^ (-α - (n : ℝ) / 2 * θ) :=
          mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg ht.le _)
  exact hbd.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg _))

end ContinuousKernelOperators

/-! ### Section 2: Scalar Neumann Heat Operator Family on `Lp` -/

section NeumannHeatOperators

variable {n : ℕ} {hn : 2 ≤ n} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
  {hΩ : IsSmoothConnectedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))}
  {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Scalar homogeneous Neumann heat operator `e^{tΔ} : L^q(Ω) →L[ℝ] L^p(Ω)`.
For `t > 0`, it is the integral operator with kernel `p(t, x, y)`; for `t ≤ 0`, it is the
identity when `q = p` and `0` otherwise. -/
def neumannHeatOp (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) →L[ℝ]
      Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  if ht : 0 < t then
    continuousKernelOpLp hΩ.isBounded q p
      (fun x y ↦ neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ)
      (((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.smul
        continuous_const).continuousOn)
  else if hqp : q = p then
    hqp ▸ ContinuousLinearMap.id ℝ _
  else 0

theorem neumannHeatOp_def (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] (t : ℝ) :
    neumannHeatOp S q p t =
      if ht : 0 < t then
        continuousKernelOpLp hΩ.isBounded q p
          (fun x y ↦ neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ)
          (((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.smul
            continuous_const).continuousOn)
      else if hqp : q = p then
        hqp ▸ ContinuousLinearMap.id ℝ _
      else 0 := by
  rw [neumannHeatOp]

@[simp]
theorem neumannHeatOp_zero_self (S : NeumannEigenbasis hn Ω hΩ ρ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    neumannHeatOp S p p 0 = ContinuousLinearMap.id ℝ _ := by
  rw [neumannHeatOp_def, dite_eq_right (lt_irrefl (0 : ℝ)), dite_eq_left rfl]

/-- Almost-everywhere integral representation of `neumannHeatOp S q p t f` for `t > 0`. -/
theorem neumannHeatOp_ae_eq_integral (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] {t : ℝ} (ht : 0 < t)
    (f : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    (neumannHeatOp S q p t f : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), neumannHeatKernel S t x y * f y := by
  rw [neumannHeatOp_def, dite_eq_left ht]
  refine (continuousKernelOpLp_ae_eq hΩ.isBounded q p _ _ f).trans ?_
  filter_upwards with x
  rw [continuousKernelEval_def]
  simp

/-- Agreement of `neumannHeatOp S q p t f` with the smooth spectral semigroup
`neumannHeatSemigroup S h t` whenever `f` and `h ∈ L²(Ω)` agree a.e. on `Ω`. -/
theorem neumannHeatOp_ae_eq_semigroup (S : NeumannEigenbasis hn Ω hΩ ρ)
    (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)] {t : ℝ} (ht : 0 < t)
    {f : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {h : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    (hfh : (f : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      (h : EuclideanSpace ℝ (Fin n) → ℝ)) :
    (neumannHeatOp S q p t f : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      neumannHeatSemigroup S h t := by
  refine (neumannHeatOp_ae_eq_integral S q p ht f).trans ?_
  filter_upwards with x
  rw [neumannHeatSemigroup_eq_integral S h ht x]
  refine integral_congr_ae ?_
  filter_upwards [hfh] with y hy
  rw [hy]

/-- **`L^p(Ω)` contractivity** of `neumannHeatOp S p p t` for all `1 ≤ p ≤ ∞` and `t ≥ 0`. -/
theorem norm_neumannHeatOp_self_le (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t)
    (f : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ‖neumannHeatOp S p p t f‖ ≤ ‖f‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [neumannHeatOp_zero_self]; simp
  · rw [neumannHeatOp_def, dite_eq_left ht_pos]
    have hKprod : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closure (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      hΩ.isBounded.isCompact_closure.prod hΩ.isBounded.isCompact_closure
    obtain ⟨M, hM⟩ := hKprod.exists_bound_of_continuousOn
      (contDiff_neumannHeatKernel_uncurry_space S ht_pos).continuous.continuousOn
    have hbd := norm_continuousKernelOpLp_le hΩ.isBounded (le_refl p)
      (fun x y ↦ neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ)
      (((contDiff_neumannHeatKernel_uncurry_space S ht_pos).continuous.smul
        continuous_const).continuousOn)
      (M_inf := max 0 M) (M₁ := 1) (le_max_left 0 M) zero_le_one
      (fun x hx y hy ↦ by
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
        exact (hM (x, y) ⟨subset_closure hx, subset_closure hy⟩).trans (le_max_right 0 M))
      (fun x hx ↦ by
        have heq : ∫ y in (Ω : Set _),
            ‖neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ‖ =
            ∫ y in (Ω : Set _), |neumannHeatKernel S t x y| := by
          refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ ?_
          rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
        rw [heq, integral_abs_neumannHeatKernel_eq_one S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
          ht_pos (subset_closure hx)])
      (fun y hy ↦ by
        have heq : ∫ x in (Ω : Set _),
            ‖neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ‖ =
            ∫ x in (Ω : Set _), |neumannHeatKernel S t y x| := by
          refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
          rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
            neumannHeatKernel_symm]
        rw [heq, integral_abs_neumannHeatKernel_eq_one S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
          ht_pos (subset_closure hy)]) f
    simpa only [sub_self, Real.rpow_zero, sub_zero, Real.rpow_one, one_mul] using hbd

/-- **General `L^q → L^p` smoothing bound** (without mean-zero assumption) for `neumannHeatOp`:
for all `1 ≤ q ≤ p ≤ ∞` and `t > 0`,
`‖e^{tΔ} w‖_p ≤ C * (1 + t^{-(n/2)(1/q - 1/p)}) * ‖w‖_q`. -/
theorem exists_norm_neumannHeatOp_general_bound (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ∀ w : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ‖neumannHeatOp S q p t w‖ ≤
            C * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) * ‖w‖ := by
  obtain ⟨C_s, hCs_pos, hsmall⟩ := exists_neumannHeatKernel_smallTime_bound S hρ_cd hρ_pos
    hρ_zero hρ_neg hρ_norm
  obtain ⟨C_L, hCL_nn, hlarge⟩ := exists_neumannHeatKernel_largeTime_bound S
  let V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV_pos : 0 < V := by
    have hvol_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      Ω.isOpen.measure_pos volume hΩ.nonempty
    exact ENNReal.toReal_pos hvol_pos.ne' hΩ.isBounded.measure_lt_top.ne
  let C : ℝ := max (max C_s 1) (max 1 V * (V⁻¹ + C_L)) + 1
  refine ⟨C, by positivity, fun q p _ _ hqp {t} ht w ↦ ?_⟩
  rw [neumannHeatOp_def, dite_eq_left ht]
  rcases le_or_gt t 1 with ht1 | ht1
  · -- Small time `0 < t ≤ 1`.
    have hbd := norm_continuousKernelOpLp_le_scaling hΩ.isBounded hqp
      (fun x y ↦ neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ)
      (((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.smul
        continuous_const).continuousOn)
      (t := t) (α := 0) (C₀ := C_s) (C₁ := 1) ht hCs_pos.le zero_le_one
      (fun x hx y hy ↦ by
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (neumannHeatKernel_nonneg S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
            ht (subset_closure hx) (subset_closure hy)), neg_zero, zero_sub]
        simpa [neg_div] using hsmall ht ht1 x (subset_closure hx) y (subset_closure hy))
      (fun x hx ↦ by
        rw [neg_zero, Real.rpow_zero, mul_one]
        have heq : ∫ y in (Ω : Set _),
            ‖neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ‖ =
            ∫ y in (Ω : Set _), |neumannHeatKernel S t x y| := by
          refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y _ ↦ ?_
          rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
        rw [heq, integral_abs_neumannHeatKernel_eq_one S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
          ht (subset_closure hx)])
      (fun y hy ↦ by
        rw [neg_zero, Real.rpow_zero, mul_one]
        have heq : ∫ x in (Ω : Set _),
            ‖neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ‖ =
            ∫ x in (Ω : Set _), |neumannHeatKernel S t y x| := by
          refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
          rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
            neumannHeatKernel_symm]
        rw [heq, integral_abs_neumannHeatKernel_eq_one S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm
          ht (subset_closure hy)]) w
    have hpow_eq : -0 - (n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹) =
        -(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹) := by ring
    rw [hpow_eq] at hbd
    refine hbd.trans ?_
    have hC_ge : max C_s 1 ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hfac : max C_s 1 * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) ≤
        C * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) := by
      have hpow_nn : 0 ≤ t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) :=
        Real.rpow_nonneg ht.le _
      calc max C_s 1 * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))
          ≤ C * t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) :=
            mul_le_mul_of_nonneg_right hC_ge hpow_nn
        _ ≤ C * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  · -- Large time `1 < t`.
    have hpt : ∀ x ∈ (Ω : Set _), ∀ y ∈ (Ω : Set _),
        ‖neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ‖ ≤ V⁻¹ + C_L := fun x hx y hy ↦ by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      have hdiff := hlarge ht1.le x (subset_closure hx) y (subset_closure hy)
      have hexp : Real.exp (-S.gap * t) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr S.gap_pos.le) ht.le)
      have hdiff1 : |neumannHeatKernel S t x y - V⁻¹| ≤ C_L :=
        hdiff.trans (mul_le_of_le_one_right hCL_nn hexp)
      have habs : |neumannHeatKernel S t x y| ≤ |V⁻¹| + |neumannHeatKernel S t x y - V⁻¹| := by
        simpa [add_sub_cancel] using abs_add_le V⁻¹ (neumannHeatKernel S t x y - V⁻¹)
      rw [abs_of_pos (inv_pos.mpr hV_pos)] at habs
      exact habs.trans (add_le_add le_rfl hdiff1)
    have hbd := norm_continuousKernelOpLp_le_of_pointwise hΩ.isBounded hqp
      (fun x y ↦ neumannHeatKernel S t x y • ContinuousLinearMap.id ℝ ℝ)
      (((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.smul
        continuous_const).continuousOn)
      (by positivity) hpt w
    refine hbd.trans ?_
    have hC_ge : max 1 V * (V⁻¹ + C_L) ≤ C :=
      (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
    have hpow_nn : 0 ≤ t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) :=
      Real.rpow_nonneg ht.le _
    have hfac : max 1 V * (V⁻¹ + C_L) ≤
        C * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) :=
      hC_ge.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hpow_nn))
    exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)

/-- **Mean-zero dispersive and exponential decay estimates** (Winkler–Cao Clauses 2 & 3) for
`neumannHeatOp` at decay rate `S.gap > 0`. -/
theorem exists_norm_neumannHeatOp_meanZero_bounds (S : NeumannEigenbasis hn Ω hΩ ρ)
    (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_pos : ∀ x ∈ (Ω : Set _), 0 < ρ x)
    (hρ_zero : ∀ x ∈ frontier (Ω : Set _), ρ x = 0)
    (hρ_neg : ∀ x ∈ (closure (Ω : Set _))ᶜ, ρ x < 0)
    (hρ_norm : ∀ x ∈ frontier (Ω : Set _), ‖gradient ρ x‖ = 1) :
    ∃ k₁ : ℝ, 0 < k₁ ∧
      (∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p → ∀ {t : ℝ}, 0 < t →
        ∀ w : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), w x = 0 →
          ‖neumannHeatOp S q p t w‖ ≤
            k₁ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-S.gap * t) * ‖w‖) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ∀ {t : ℝ}, 0 ≤ t →
        ∀ w : Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), w x = 0 →
          ‖neumannHeatOp S p p t w‖ ≤ k₁ * Real.exp (-S.gap * t) * ‖w‖) := by
  obtain ⟨C_g, hCg_pos, hgen⟩ := exists_norm_neumannHeatOp_general_bound S hρ_cd hρ_pos
    hρ_zero hρ_neg hρ_norm
  obtain ⟨C_L, hCL_nn, hlarge⟩ := exists_neumannHeatKernel_largeTime_bound S
  let V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let k₁ : ℝ := max (Real.exp S.gap * max 1 C_g) (max 1 V * C_L) + 1
  have hk₁_pos : 0 < k₁ := by positivity
  have hlarge_op : ∀ (q p : ℝ≥0∞) [Fact (1 ≤ q)] [Fact (1 ≤ p)], q ≤ p →
      ∀ {t : ℝ}, 1 ≤ t →
      ∀ w : Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), w x = 0 →
        ‖neumannHeatOp S q p t w‖ ≤ (max 1 V * C_L) * Real.exp (-S.gap * t) * ‖w‖ := by
    intro q p _ _ hqp t ht1 w hw0
    have ht : 0 < t := by linarith
    let Ksub : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → (ℝ →L[ℝ] ℝ) :=
      fun x y ↦ (neumannHeatKernel S t x y - V⁻¹) • ContinuousLinearMap.id ℝ ℝ
    have hKsub : ContinuousOn (Function.uncurry Ksub)
        (closure (Ω : Set _) ×ˢ closure (Ω : Set _)) :=
      (((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.sub
        continuous_const).smul continuous_const).continuousOn
    have heq_op : neumannHeatOp S q p t w =
        continuousKernelOpLp hΩ.isBounded q p Ksub hKsub w := by
      rw [Lp.ext_iff]
      refine (neumannHeatOp_ae_eq_integral S q p ht w).trans ?_
      refine EventuallyEq.trans ?_ (continuousKernelOpLp_ae_eq hΩ.isBounded
        q p Ksub hKsub w).symm
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [continuousKernelEval_def]
      let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict (Ω : Set _)
      have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
      have hw_int : Integrable (w : EuclideanSpace ℝ (Fin n) → ℝ) μ :=
        (Lp.memLp w).integrable Fact.out
      have hpw_int : Integrable (fun y ↦ neumannHeatKernel S t x y * w y) μ := by
        simpa using integrable_continuousKernel_apply hΩ.isBounded
          (K := fun a b ↦ neumannHeatKernel S t a b • ContinuousLinearMap.id ℝ ℝ)
          (((contDiff_neumannHeatKernel_uncurry_space S ht).continuous.smul
            continuous_const).continuousOn) w (subset_closure hx)
      have hsub_eq : (fun y ↦ Ksub x y (w y)) =
          fun y ↦ neumannHeatKernel S t x y * w y - V⁻¹ * w y := by
        funext y; simp [Ksub, sub_mul]
      rw [hsub_eq, integral_sub hpw_int (hw_int.const_mul V⁻¹), integral_const_mul, hw0,
        mul_zero, sub_zero]
    rw [heq_op]
    have hpt : ∀ x ∈ (Ω : Set _), ∀ y ∈ (Ω : Set _),
        ‖Ksub x y‖ ≤ C_L * Real.exp (-S.gap * t) := fun x hx y hy ↦ by
      dsimp only [Ksub]
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
      exact hlarge ht1 x (subset_closure hx) y (subset_closure hy)
    have hbd := norm_continuousKernelOpLp_le_of_pointwise hΩ.isBounded hqp
      Ksub hKsub (by positivity) hpt w
    exact hbd.trans_eq (by ring)
  refine ⟨k₁, hk₁_pos, ?_, ?_⟩
  · intro q p _ _ hqp t ht w hw0
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 := hgen q p hqp ht w
      have hexp : 1 ≤ Real.exp S.gap * Real.exp (-S.gap * t) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith [S.gap_pos]
      have hC_le : C_g * Real.exp S.gap ≤ k₁ := by
        have h1' : C_g ≤ max 1 C_g := le_max_right 1 C_g
        have h2' : Real.exp S.gap * C_g ≤ Real.exp S.gap * max 1 C_g :=
          mul_le_mul_of_nonneg_left h1' (Real.exp_pos _).le
        have h3' : Real.exp S.gap * max 1 C_g ≤ k₁ :=
          (le_max_left _ _).trans (by dsimp only [k₁]; linarith)
        linarith
      have hpow_nn : 0 ≤ 1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) := by
        have : 0 ≤ t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) := Real.rpow_nonneg ht.le _
        linarith
      calc ‖neumannHeatOp S q p t w‖
          ≤ C_g * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) * ‖w‖ := h1
        _ ≤ C_g * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              (Real.exp S.gap * Real.exp (-S.gap * t)) * ‖w‖ := by
            have hmul := le_mul_of_one_le_right (mul_nonneg hCg_pos.le hpow_nn) hexp
            exact mul_le_mul_of_nonneg_right hmul (norm_nonneg w)
        _ = (C_g * Real.exp S.gap) *
              (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-S.gap * t) * ‖w‖ := by ring
        _ ≤ k₁ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
              Real.exp (-S.gap * t) * ‖w‖ := by
            have hfac_nn : 0 ≤ (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) *
                Real.exp (-S.gap * t) * ‖w‖ := by positivity
            have hstep := mul_le_mul_of_nonneg_right hC_le hfac_nn
            linarith
    · have hbd := hlarge_op q p hqp ht1.le w hw0
      have hC_le : max 1 V * C_L ≤ k₁ :=
        (le_max_right _ _).trans (by dsimp only [k₁]; linarith)
      have hpow_nn : 0 ≤ t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) :=
        Real.rpow_nonneg ht.le _
      have h1_le : 1 ≤ 1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹)) := by linarith
      have hfac_le : max 1 V * C_L ≤
          k₁ * (1 + t ^ (-(n : ℝ) / 2 * (q.toReal⁻¹ - p.toReal⁻¹))) :=
        hC_le.trans (le_mul_of_one_le_right hk₁_pos.le h1_le)
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hfac_le (Real.exp_pos _).le) (norm_nonneg _))
  · intro p _ t ht w hw0
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 := norm_neumannHeatOp_self_le S hρ_cd hρ_pos hρ_zero hρ_neg hρ_norm p ht w
      have hexp : 1 ≤ Real.exp S.gap * Real.exp (-S.gap * t) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        nlinarith [S.gap_pos]
      have hC_le : Real.exp S.gap ≤ k₁ := by
        have h1' : Real.exp S.gap ≤ Real.exp S.gap * max 1 C_g :=
          le_mul_of_one_le_right (Real.exp_pos _).le (le_max_left 1 C_g)
        exact h1'.trans ((le_max_left _ _).trans (by dsimp only [k₁]; linarith))
      calc ‖neumannHeatOp S p p t w‖
          ≤ ‖w‖ := h1
        _ ≤ (Real.exp S.gap * Real.exp (-S.gap * t)) * ‖w‖ :=
            le_mul_of_one_le_left (norm_nonneg _) hexp
        _ ≤ k₁ * Real.exp (-S.gap * t) * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le) (norm_nonneg _)
    · have hbd := hlarge_op p p (le_refl p) ht1.le w hw0
      have hC_le : max 1 V * C_L ≤ k₁ :=
        (le_max_right _ _).trans (by dsimp only [k₁]; linarith)
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le) (norm_nonneg _))

end NeumannHeatOperators

end
end
end PaperLib.Analysis.NonlinearParabolicRegularity
