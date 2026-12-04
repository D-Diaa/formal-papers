module

public import PaperLib.Analysis.Harmonic.Polyharmonic.Pizzetti
public import PaperLib.Analysis.Harmonic.Polyharmonic.VandermondeWeights
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Solid Mean-Value Characterization of Polyharmonic Functions

This module proves the complete solid mean-value characterization of $(m + 1)$-polyharmonic
functions on any finite-dimensional real inner product space $E$ equipped with an additive Haar
measure $\mu$, together with the explicit two-radius biharmonic specialization.

## Main declarations

* `InnerProductSpace.sum_setAverage_ball_eq_setAverage_ball_zero`: pullback of an alternating
  Vandermonde combination of solid ball averages to the origin-centered ball `ball 0 r`.
* `InnerProductSpace.HasSolidPolyMeanValueOn`, `InnerProductSpace.hasSolidPolyMeanValueOn_def`:
  the solid polyharmonic mean-value property on closed balls inside a set.
* `InnerProductSpace.PolyharmonicOnNhd.eq_sum_setAverage_ball`,
  `InnerProductSpace.PolyharmonicOnNhd.eq_sum_setAverage_ball_of_integrableOn`: forward solid
  mean-value theorems on closed and open balls.
* `InnerProductSpace.polyharmonicOnNhd_of_contDiffOn_hasSolidPolyMeanValueOn`,
  `InnerProductSpace.norm_fderiv_le_of_hasSolidPolyMeanValueOn`,
  `InnerProductSpace.polyharmonicOnNhd_of_continuousOn_hasSolidPolyMeanValueOn`: smooth converse,
  symmetric-difference gradient estimate, and full continuous converse via mollification.
* `InnerProductSpace.polyharmonicOnNhd_iff_solidMeanValue`: the complete solid mean-value
  characterization of $(m + 1)$-polyharmonic functions on an open set.
* `InnerProductSpace.biharmonicOnNhd_iff_solidMeanValue`,
  `InnerProductSpace.biharmonicOnNhd_iff_solidMeanValue_ball_zero`: the explicit biharmonic
  solid mean-value characterization in both ball-average and pulled-back forms.
* `InnerProductSpace.hasSolidPolyMeanValueOn_norm_sq_fin2`,
  `InnerProductSpace.not_biharmonic_solidMeanValue_norm_pow_four_fin2`: positive and negative
  nontrivial witnesses on $\mathbb{R}^2$.

## Source correspondence

* `subsec:harmonic-polyharmonic-meanvalue` — module overview for the solid mean-value
  characterization of polyharmonic functions.
* `thm:harmonic-poly-meanvalue` — `InnerProductSpace.HasSolidPolyMeanValueOn`,
  `InnerProductSpace.hasSolidPolyMeanValueOn_def`,
  `InnerProductSpace.sum_setAverage_ball_eq_setAverage_ball_zero`,
  `InnerProductSpace.PolyharmonicOnNhd.eq_sum_setAverage_ball`,
  `InnerProductSpace.PolyharmonicOnNhd.eq_sum_setAverage_ball_of_integrableOn`,
  `InnerProductSpace.polyharmonicOnNhd_of_contDiffOn_hasSolidPolyMeanValueOn`,
  `InnerProductSpace.norm_fderiv_le_of_hasSolidPolyMeanValueOn`,
  `InnerProductSpace.polyharmonicOnNhd_of_continuousOn_hasSolidPolyMeanValueOn`,
  `InnerProductSpace.polyharmonicOnNhd_iff_solidMeanValue`.
* `cor:harmonic-biharmonic-meanvalue` — `InnerProductSpace.biharmonicOnNhd_iff_solidMeanValue`,
  `InnerProductSpace.biharmonicOnNhd_iff_solidMeanValue_ball_zero`,
  `InnerProductSpace.hasSolidPolyMeanValueOn_norm_sq_fin2`,
  `InnerProductSpace.not_biharmonic_solidMeanValue_norm_pow_four_fin2`.
-/

@[expose] public section

open Filter Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Convolution ENNReal Pointwise

namespace InnerProductSpace

/-! ## Forward Solid Mean-Value Theorems and Pullback Identity -/

section ForwardMeanValue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma setAverage_ball_mul_eq_setAverage_ball_zero {u : E → ℝ} {x₀ : E} {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) :
    ⨍ y in ball x₀ (c * r), u y ∂μ = ⨍ y in ball (0 : E) r, u (x₀ + c • y) ∂μ := by
  have hsmul_ball : c • ball (0 : E) r = ball (0 : E) (c * r) := by
    rw [smul_ball hc.ne', smul_zero, Real.norm_of_nonneg hc.le]
  have hvol : μ.real (ball x₀ (c * r)) = c ^ (Module.finrank ℝ E) * μ.real (ball (0 : E) r) := by
    rw [Measure.addHaar_real_ball_center, ← hsmul_ball, measureReal_def,
      Measure.addHaar_smul_of_nonneg μ hc.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hc.le _), ← measureReal_def]
  have hint : ∫ y in ball x₀ (c * r), u y ∂μ =
      c ^ (Module.finrank ℝ E) * ∫ y in ball (0 : E) r, u (x₀ + c • y) ∂μ := by
    rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add]
    have hcomp := Measure.setIntegral_comp_smul_of_pos μ (fun z ↦ u (z + x₀)) (ball (0 : E) r) hc
    rw [hsmul_ball, smul_eq_mul] at hcomp
    have hne : c ^ (Module.finrank ℝ E) ≠ 0 := (pow_pos hc _).ne'
    have hcomm : (fun y : E ↦ u (x₀ + c • y)) = fun y ↦ u (c • y + x₀) := by ext y; rw [add_comm]
    rw [hcomm, hcomp]; field_simp
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol, hint]
  have hne : c ^ (Module.finrank ℝ E) ≠ 0 := (pow_pos hc _).ne'
  have hμne : μ.real (ball (0 : E) r) ≠ 0 := (Metric.measureReal_ball_pos μ 0 hr).ne'
  field_simp

/-- **Pullback identity for solid polyharmonic mean values.** -/
theorem sum_setAverage_ball_eq_setAverage_ball_zero {m : ℕ} {α : Fin (m + 1) → ℝ}
    {u : E → ℝ} {x₀ : E} {r : ℝ} (hr : 0 < r) (hα0 : ∀ k, 0 < α k)
    (hu : ∀ k, IntegrableOn u (ball x₀ (α k * r)) μ) :
    ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
        ⨍ y in ball x₀ (α k * r), u y ∂μ =
      ⨍ y in ball (0 : E) r,
        (∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
          u (x₀ + α k • y)) ∂μ := by
  have hint_pull : ∀ k : Fin (m + 1),
      IntegrableOn (fun y : E ↦ (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
        u (x₀ + α k • y)) (ball (0 : E) r) μ := fun k ↦ by
    refine Integrable.const_mul ?_ _
    have heq : (fun y : E ↦ u (x₀ + α k • y)) = fun y ↦ u (α k • y + x₀) := by ext y; rw [add_comm]
    rw [heq]
    have htr : IntegrableOn (fun z : E ↦ u (z + x₀)) (ball (0 : E) (α k * r)) μ := by
      have hpre : (fun z : E ↦ z + x₀) ⁻¹' ball x₀ (α k * r) = ball (0 : E) (α k * r) := by
        ext z; simp [mem_ball, dist_eq_norm]
      rw [← hpre]
      exact ((measurePreserving_add_right μ x₀).integrableOn_comp_preimage
        (MeasurableEquiv.addRight x₀).measurableEmbedding).mpr (hu k)
    have hpre2 : (fun y : E ↦ α k • y) ⁻¹' ball (0 : E) (α k * r) = ball (0 : E) r := by
      ext y; simp only [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hα0 k).le]
      exact mul_lt_mul_iff_right₀ (hα0 k)
    have hint_ind : Integrable (fun z : E ↦
        (ball (0 : E) (α k * r)).indicator (fun w ↦ u (w + x₀)) (α k • z)) μ :=
      (htr.integrable_indicator measurableSet_ball).comp_smul (hα0 k).ne'
    have hcomp_ind : (fun z : E ↦
        (ball (0 : E) (α k * r)).indicator (fun w ↦ u (w + x₀)) (α k • z)) =
        (ball (0 : E) r).indicator (fun z ↦ u (α k • z + x₀)) := by
      ext z
      by_cases hz : z ∈ ball (0 : E) r
      · have hz' : α k • z ∈ ball (0 : E) (α k * r) := by rwa [← hpre2] at hz
        rw [indicator_of_mem hz', indicator_of_mem hz]
      · have hz' : α k • z ∉ ball (0 : E) (α k * r) := by rwa [← hpre2] at hz
        rw [indicator_of_notMem hz', indicator_of_notMem hz]
    rw [hcomp_ind] at hint_ind
    exact (integrable_indicator_iff measurableSet_ball).mp hint_ind
  rw [setAverage_eq, smul_eq_mul, integral_finsetSum _ fun k _ ↦ hint_pull k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setAverage_ball_mul_eq_setAverage_ball_zero (μ := μ) (hα0 k) hr, setAverage_eq, smul_eq_mul,
    MeasureTheory.integral_const_mul]; ring

/-- The **solid polyharmonic mean-value property** on `D` for order `m + 1` and radius vector
`α`. -/
def HasSolidPolyMeanValueOn (μ : Measure E) (m : ℕ) (α : Fin (m + 1) → ℝ)
    (u : E → ℝ) (D : Set E) : Prop :=
  ∀ x₀ ∈ D, ∀ r > 0, closedBall x₀ r ⊆ D →
    u x₀ = ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
      ⨍ y in ball x₀ (α k * r), u y ∂μ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional characterization of `HasSolidPolyMeanValueOn`. -/
theorem hasSolidPolyMeanValueOn_def (μ : Measure E) (m : ℕ) (α : Fin (m + 1) → ℝ)
    (u : E → ℝ) (D : Set E) :
    HasSolidPolyMeanValueOn μ m α u D ↔
      ∀ x₀ ∈ D, ∀ r > 0, closedBall x₀ r ⊆ D →
        u x₀ = ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
          ⨍ y in ball x₀ (α k * r), u y ∂μ := Iff.rfl

/-- **Forward solid mean-value theorem on a closed ball.** -/
theorem PolyharmonicOnNhd.eq_sum_setAverage_ball {m : ℕ} {α : Fin (m + 1) → ℝ}
    {u : E → ℝ} {x₀ : E} {r : ℝ} (hu : PolyharmonicOnNhd (m + 1) u (closedBall x₀ r))
    (hr : 0 < r) (hα : StrictMono α) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k ≤ 1) :
    u x₀ = ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
      ⨍ y in ball x₀ (α k * r), u y ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hconst : ∀ k : Fin (m + 1), ⨍ y in ball x₀ (α k * r), u y ∂μ = u x₀ := fun k ↦ by
      have hpos : 0 < μ.real (ball x₀ (α k * r)) :=
        Metric.measureReal_ball_pos μ x₀ (mul_pos (hα0 k) hr)
      rw [setAverage_eq, smul_eq_mul, setIntegral_congr_fun measurableSet_ball
        (g := fun _ ↦ u x₀) fun y _ ↦ congrArg u (Subsingleton.elim y x₀),
        setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
    simp_rw [hconst, ← Finset.sum_mul,
      sum_sign_mul_polyMeanValueWeight hα (fun k ↦ (hα0 k).le), one_mul]
  · set n := Module.finrank ℝ E
    have hn : 1 ≤ n := Module.finrank_pos
    have hpizz : ∀ k : Fin (m + 1), ⨍ y in ball x₀ (α k * r), u y ∂μ =
        ∑ j : Fin (m + 1), pizzettiBallCoeff n j * (α k * r) ^ (2 * (j : ℕ)) *
          InnerProductSpace.iteratedLaplacian j u x₀ := fun k ↦
      PolyharmonicOnNhd.setAverage_ball_eq_pizzetti (μ := μ) hu hr
        ⟨mul_pos (hα0 k) hr, (mul_le_of_le_one_left hr.le (hα1 k)).trans le_rfl⟩
    simp_rw [hpizz, Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (m + 1),
        ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
            (pizzettiBallCoeff n j * (α k * r) ^ (2 * (j : ℕ)) *
              InnerProductSpace.iteratedLaplacian j u x₀) =
          (if (j : ℕ) = 0 then 1 else 0) *
            (pizzettiBallCoeff n j * r ^ (2 * (j : ℕ)) *
              InnerProductSpace.iteratedLaplacian j u x₀) := fun j ↦ by
      have hfact : ∀ k : Fin (m + 1),
          (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
              (pizzettiBallCoeff n j * (α k * r) ^ (2 * (j : ℕ)) *
                InnerProductSpace.iteratedLaplacian j u x₀) =
            ((-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k * α k ^ (2 * (j : ℕ))) *
              (pizzettiBallCoeff n j * r ^ (2 * (j : ℕ)) *
                InnerProductSpace.iteratedLaplacian j u x₀) := fun k ↦ by rw [mul_pow]; ring
      simp_rw [hfact, ← Finset.sum_mul]
      rw [sum_sign_mul_polyMeanValueWeight_mul_pow hα (fun k ↦ (hα0 k).le)
        (Nat.le_of_lt_succ j.isLt)]
    simp_rw [hinner]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, one_mul, mul_zero, pow_zero, pizzettiBallCoeff_zero hn,
      iteratedLaplacian_zero, Fin.val_succ, Nat.succ_ne_zero, zero_mul, Finset.sum_const_zero,
      add_zero]

/-- **Forward solid mean-value theorem on an open ball for integrable polyharmonic functions.** -/
theorem PolyharmonicOnNhd.eq_sum_setAverage_ball_of_integrableOn {m : ℕ} {α : Fin (m + 1) → ℝ}
    {u : E → ℝ} {D : Set E} {x₀ : E} {r : ℝ} (hu : PolyharmonicOnNhd (m + 1) u D)
    (hint : IntegrableOn u D μ) (hr : 0 < r) (hball : ball x₀ r ⊆ D)
    (hα : StrictMono α) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k ≤ 1) :
    u x₀ = ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
      ⨍ y in ball x₀ (α k * r), u y ∂μ := by
  have hlim_k : ∀ k : Fin (m + 1),
      Tendsto (fun ρ : ℝ ↦ ⨍ y in ball x₀ (α k * ρ), u y ∂μ) (𝓝[<] r)
        (𝓝 (⨍ y in ball x₀ (α k * r), u y ∂μ)) := fun k ↦ by
    have hint_k : IntegrableOn u (ball x₀ (α k * r)) μ :=
      hint.mono_set ((ball_subset_ball (mul_le_of_le_one_left hr.le (hα1 k))).trans hball)
    have hint_lim : Tendsto (fun ρ : ℝ ↦ ∫ y in ball x₀ (α k * ρ), u y ∂μ) (𝓝[<] r)
        (𝓝 (∫ y in ball x₀ (α k * r), u y ∂μ)) := by
      simp_rw [← integral_indicator measurableSet_ball]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ ‖(ball x₀ (α k * r)).indicator u y‖) ?_ ?_
        (hint_k.integrable_indicator measurableSet_ball).norm ?_
      · refine eventually_of_mem (Ioo_mem_nhdsLT hr) fun ρ hρ ↦ ?_
        exact ((hint_k.mono_set (ball_subset_ball
          (mul_le_mul_of_nonneg_left hρ.2.le (hα0 k).le))).integrable_indicator
          measurableSet_ball).aestronglyMeasurable
      · refine eventually_of_mem (Ioo_mem_nhdsLT hr) fun ρ hρ ↦ ae_of_all _ fun y ↦ ?_
        by_cases hy : y ∈ ball x₀ (α k * ρ)
        · rw [indicator_of_mem hy,
            indicator_of_mem (ball_subset_ball (mul_le_mul_of_nonneg_left hρ.2.le (hα0 k).le) hy)]
        · rw [indicator_of_notMem hy, norm_zero]; exact norm_nonneg _
      · refine ae_of_all _ fun y ↦ ?_
        by_cases hy : y ∈ ball x₀ (α k * r)
        · rw [indicator_of_mem hy]; rw [mem_ball] at hy
          have hlt : dist y x₀ / α k < r := (div_lt_iff₀ (hα0 k)).mpr (by simpa [mul_comm] using hy)
          refine tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT hlt) fun ρ hρ ↦ ?_)
          have hyρ : y ∈ ball x₀ (α k * ρ) := by
            rw [mem_ball]; linarith [(div_lt_iff₀ (hα0 k)).mp hρ.1]
          exact (indicator_of_mem hyρ u).symm
        · rw [indicator_of_notMem hy]
          refine tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsLT hr) fun ρ hρ ↦ ?_)
          exact (indicator_of_notMem
            (fun h ↦ hy (ball_subset_ball (mul_le_mul_of_nonneg_left hρ.2.le (hα0 k).le) h)) u).symm
    have hvol_lim : Tendsto (fun ρ : ℝ ↦ μ.real (ball x₀ (α k * ρ))) (𝓝[<] r)
        (𝓝 (μ.real (ball x₀ (α k * r)))) := by
      have hvol_eq : ∀ ρ : ℝ, 0 < ρ → μ.real (ball x₀ (α k * ρ)) =
          (α k * ρ) ^ (Module.finrank ℝ E) * μ.real (ball (0 : E) 1) := fun ρ hρ ↦ by
        rw [measureReal_def, Measure.addHaar_ball_of_pos μ x₀ (mul_pos (hα0 k) hρ),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (mul_pos (hα0 k) hρ).le _),
          ← measureReal_def]
      rw [hvol_eq r hr]
      have hcont : Continuous fun ρ : ℝ ↦
          (α k * ρ) ^ (Module.finrank ℝ E) * μ.real (ball (0 : E) 1) :=
        ((continuous_const.mul continuous_id).pow _).mul continuous_const
      exact (hcont.tendsto r).mono_left nhdsWithin_le_nhds |>.congr'
        (eventually_of_mem (Ioo_mem_nhdsLT hr) fun ρ hρ ↦ (hvol_eq ρ hρ.1).symm)
    simp_rw [setAverage_eq, smul_eq_mul]
    exact (hvol_lim.inv₀ (Metric.measureReal_ball_pos μ x₀ (mul_pos (hα0 k) hr)).ne').mul hint_lim
  have hsum_lim : Tendsto (fun ρ : ℝ ↦ ∑ k : Fin (m + 1),
      (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k * ⨍ y in ball x₀ (α k * ρ), u y ∂μ) (𝓝[<] r)
      (𝓝 (∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
        ⨍ y in ball x₀ (α k * r), u y ∂μ)) :=
    tendsto_finsetSum _ fun k _ ↦ (hlim_k k).const_mul _
  have hev : (fun ρ : ℝ ↦ ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
      ⨍ y in ball x₀ (α k * ρ), u y ∂μ) =ᶠ[𝓝[<] r] fun _ ↦ u x₀ := by
    filter_upwards [Ioo_mem_nhdsLT hr] with ρ hρ
    exact ((hu.mono ((closedBall_subset_ball hρ.2).trans hball)).eq_sum_setAverage_ball
      hρ.1 hα hα0 hα1).symm
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hsum_lim

end ForwardMeanValue

/-! ## Converse Solid Mean-Value Theorem and Main Characterizations -/

section ConverseAndMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma HasSolidPolyMeanValueOn.mono {m : ℕ} {α : Fin (m + 1) → ℝ} {u : E → ℝ}
    {D₁ D₂ : Set E} (h : HasSolidPolyMeanValueOn μ m α u D₂) (hsub : D₁ ⊆ D₂) :
    HasSolidPolyMeanValueOn μ m α u D₁ :=
  fun x₀ hx₀ r hr hcb ↦ h x₀ (hsub hx₀) r hr (hcb.trans hsub)

private lemma HasSolidPolyMeanValueOn.sub {m : ℕ} {α : Fin (m + 1) → ℝ} {u v : E → ℝ} {D : Set E}
    (hu : ContinuousOn u D) (hv : ContinuousOn v D) (hα1 : ∀ k, α k ≤ 1)
    (hmu : HasSolidPolyMeanValueOn μ m α u D) (hmv : HasSolidPolyMeanValueOn μ m α v D) :
    HasSolidPolyMeanValueOn μ m α (u - v) D := fun x₀ hx₀ r hr hcb ↦ by
  have hui : ∀ k, IntegrableOn u (ball x₀ (α k * r)) μ := fun k ↦
    ((hu.mono hcb).integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      ((ball_subset_ball (mul_le_of_le_one_left hr.le (hα1 k))).trans ball_subset_closedBall)
  have hvi : ∀ k, IntegrableOn v (ball x₀ (α k * r)) μ := fun k ↦
    ((hv.mono hcb).integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
      ((ball_subset_ball (mul_le_of_le_one_left hr.le (hα1 k))).trans ball_subset_closedBall)
  have hsub_avg : ∀ k, ⨍ y in ball x₀ (α k * r), u y - v y ∂μ =
      (⨍ y in ball x₀ (α k * r), u y ∂μ) - ⨍ y in ball x₀ (α k * r), v y ∂μ :=
    fun k ↦ average_sub (hui k) (hvi k)
  simp only [Pi.sub_apply, hmu x₀ hx₀ r hr hcb, hmv x₀ hx₀ r hr hcb]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsub_avg k, mul_sub]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma HasSolidPolyMeanValueOn.const_smul {m : ℕ} {α : Fin (m + 1) → ℝ} {u : E → ℝ}
    {D : Set E} (c : ℝ) (hmu : HasSolidPolyMeanValueOn μ m α u D) :
    HasSolidPolyMeanValueOn μ m α (c • u) D := fun x₀ hx₀ r hr hcb ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hmu x₀ hx₀ r hr hcb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, MeasureTheory.integral_const_mul]
  ring

private lemma hasSolidPolyMeanValueOn_of_tendstoLocallyUniformlyOn {ι : Type*} {p : Filter ι}
    [p.NeBot] {m : ℕ} {α : Fin (m + 1) → ℝ} {F : ι → E → ℝ} {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k ≤ 1)
    (hFc : ∀ᶠ i in p, ContinuousOn (F i) U) (hFm : ∀ᶠ i in p, HasSolidPolyMeanValueOn μ m α (F i) U)
    (hlim : TendstoLocallyUniformlyOn F f p U) :
    HasSolidPolyMeanValueOn μ m α f U := by
  have hfc : ContinuousOn f U := hlim.continuousOn hFc.frequently
  intro x₀ hx₀ r hr hcb
  have hunif : TendstoUniformlyOn F f p (closedBall x₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hcb (isCompact_closedBall x₀ r)
  have havg : ∀ k : Fin (m + 1), Tendsto (fun i ↦ ⨍ y in ball x₀ (α k * r), F i y ∂μ) p
      (𝓝 (⨍ y in ball x₀ (α k * r), f y ∂μ)) := fun k ↦ by
    have hsub : ball x₀ (α k * r) ⊆ closedBall x₀ r :=
      (ball_subset_ball (mul_le_of_le_one_left hr.le (hα1 k))).trans ball_subset_closedBall
    have hfi : IntegrableOn f (ball x₀ (α k * r)) μ :=
      ((hfc.mono hcb).integrableOn_compact (isCompact_closedBall x₀ r)).mono_set hsub
    have hμ_pos : 0 < μ.real (ball x₀ (α k * r)) :=
      Metric.measureReal_ball_pos μ x₀ (mul_pos (hα0 k) hr)
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε), hFc] with
      i hi hFic
    have hFii : IntegrableOn (F i) (ball x₀ (α k * r)) μ :=
      ((hFic.mono hcb).integrableOn_compact (isCompact_closedBall x₀ r)).mono_set hsub
    rw [Real.dist_eq, ← average_sub hFii hfi, setAverage_eq, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hμ_pos)]
    have hbound : |∫ y in ball x₀ (α k * r), (F i - f) y ∂μ| ≤
        μ.real (ball x₀ (α k * r)) * (ε / 2) := by
      have hnorm : |∫ y in ball x₀ (α k * r), (F i - f) y ∂μ| ≤
          ∫ y in ball x₀ (α k * r), ‖(F i - f) y‖ ∂μ :=
        norm_integral_le_integral_norm (f := F i - f)
      refine hnorm.trans ?_
      calc ∫ y in ball x₀ (α k * r), ‖(F i - f) y‖ ∂μ
          ≤ ∫ _y in ball x₀ (α k * r), (ε / 2) ∂μ := setIntegral_mono_on (hFii.sub hfi).norm
            (integrableOn_const measure_ball_lt_top.ne) measurableSet_ball fun y hy ↦ by
              have hy' := hi y (hsub hy)
              rw [Real.dist_eq] at hy'; simpa [Real.norm_eq_abs, abs_sub_comm] using hy'.le
        _ = μ.real (ball x₀ (α k * r)) * (ε / 2) := by rw [setIntegral_const, smul_eq_mul]
    calc (μ.real (ball x₀ (α k * r)))⁻¹ * |∫ y in ball x₀ (α k * r), (F i - f) y ∂μ|
        ≤ (μ.real (ball x₀ (α k * r)))⁻¹ * (μ.real (ball x₀ (α k * r)) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hμ_pos.le)
      _ < ε := by rw [inv_mul_cancel_left₀ hμ_pos.ne']; exact half_lt_self hε
  have hRHS : Tendsto (fun i ↦ ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
      ⨍ y in ball x₀ (α k * r), F i y ∂μ) p
      (𝓝 (∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
        ⨍ y in ball x₀ (α k * r), f y ∂μ)) :=
    tendsto_finsetSum _ fun k _ ↦ (havg k).const_mul _
  exact tendsto_nhds_unique (hunif.tendsto_at (mem_closedBall_self hr.le))
    (hRHS.congr' (hFm.mono fun i hi ↦ (hi x₀ hx₀ r hr hcb).symm))

/-- **Smooth converse of the solid mean-value theorem.** -/
theorem polyharmonicOnNhd_of_contDiffOn_hasSolidPolyMeanValueOn {m : ℕ} {α : Fin (m + 1) → ℝ}
    {u : E → ℝ} {D : Set E} (hD : IsOpen D) (hu : ContDiffOn ℝ ∞ u D)
    (hα : StrictMono α) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k ≤ 1)
    (hmv : HasSolidPolyMeanValueOn μ m α u D) :
    PolyharmonicOnNhd (m + 1) u D := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · intro x₀ _
    have hconst : u = fun _ ↦ u x₀ := funext fun y ↦ congrArg u (Subsingleton.elim y x₀)
    rw [hconst]; exact polyharmonicAt_const (by omega) _
  · set n := Module.finrank ℝ E
    have hn : 1 ≤ n := Module.finrank_pos
    have hpointwise : ∀ x₀ ∈ D, iteratedLaplacian (m + 1) u x₀ = 0 := fun x₀ hx₀ ↦ by
      obtain ⟨R, hR, hRD⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hx₀)
      have hu_cd : ∀ y ∈ closedBall x₀ R, ContDiffAt ℝ (2 * (m + 1) : ℕ) u y := fun y hy ↦
        (hu.contDiffAt (hD.mem_nhds (hRD hy))).of_le (WithTop.coe_le_coe.mpr le_top)
      have hrem_zero : ∀ r ∈ Ioc 0 R,
          ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
            pizzettiBallRemainder μ (m + 1) u x₀ (α k * r) = 0 := fun r hr ↦ by
        have hid := hmv x₀ hx₀ r hr.1 ((closedBall_subset_closedBall hr.2).trans hRD)
        have hpizz : ∀ k : Fin (m + 1),
            ⨍ y in ball x₀ (α k * r), u y ∂μ =
              (∑ j : Fin (m + 1), pizzettiBallCoeff n j * (α k * r) ^ (2 * (j : ℕ)) *
                iteratedLaplacian j u x₀) +
              pizzettiBallRemainder μ (m + 1) u x₀ (α k * r) := fun k ↦
          setAverage_ball_eq_pizzetti_add_remainder (μ := μ) hR hu_cd
            ⟨mul_pos (hα0 k) hr.1, (mul_le_of_le_one_left hr.1.le (hα1 k)).trans hr.2⟩
        simp_rw [hpizz, mul_add] at hid; rw [Finset.sum_add_distrib] at hid
        have hpoly : ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
            (∑ j : Fin (m + 1), pizzettiBallCoeff n j * (α k * r) ^ (2 * (j : ℕ)) *
              iteratedLaplacian j u x₀) = u x₀ := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          have hinner : ∀ j : Fin (m + 1),
              ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
                  (pizzettiBallCoeff n j * (α k * r) ^ (2 * (j : ℕ)) *
                    iteratedLaplacian j u x₀) =
                (if (j : ℕ) = 0 then 1 else 0) *
                  (pizzettiBallCoeff n j * r ^ (2 * (j : ℕ)) *
                    iteratedLaplacian j u x₀) := fun j ↦ by
            have hfact : ∀ k : Fin (m + 1),
                (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
                    (pizzettiBallCoeff n j * (α k * r) ^ (2 * (j : ℕ)) *
                      iteratedLaplacian j u x₀) =
                  ((-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k * α k ^ (2 * (j : ℕ))) *
                    (pizzettiBallCoeff n j * r ^ (2 * (j : ℕ)) *
                      iteratedLaplacian j u x₀) := fun k ↦ by rw [mul_pow]; ring
            simp_rw [hfact, ← Finset.sum_mul]
            rw [sum_sign_mul_polyMeanValueWeight_mul_pow hα (fun k ↦ (hα0 k).le)
              (Nat.le_of_lt_succ j.isLt)]
          simp_rw [hinner]; rw [Fin.sum_univ_succ]; simp [pizzettiBallCoeff_zero hn]
        linarith
      have hlim_k : ∀ k : Fin (m + 1),
          Tendsto (fun r : ℝ ↦ pizzettiBallRemainder μ (m + 1) u x₀ (α k * r) /
              r ^ (2 * (m + 1))) (𝓝[>] 0)
            (𝓝 (α k ^ (2 * (m + 1)) *
              (pizzettiBallCoeff n (m + 1) * iteratedLaplacian (m + 1) u x₀))) := fun k ↦ by
        have hbase := tendsto_pizzettiBallRemainder_div_pow (μ := μ)
          (hu_cd x₀ (mem_closedBall_self hR.le))
        have hscale0 : Tendsto (fun r : ℝ ↦ α k * r) (𝓝[>] 0) (𝓝 0) :=
          ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) |>.trans (by simp)
        have hscale : Tendsto (fun r : ℝ ↦ α k * r) (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨hscale0, eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ mul_pos (hα0 k) hr⟩
        refine ((hbase.comp hscale).const_mul (α k ^ (2 * (m + 1)))).congr'
          (eventually_of_mem self_mem_nhdsWithin fun r (hr : 0 < r) ↦ ?_)
        simp only [Function.comp_apply]
        rw [mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_pos (hα0 k) _).ne']
      have hlim_sum : Tendsto (fun r : ℝ ↦
          ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
            (pizzettiBallRemainder μ (m + 1) u x₀ (α k * r) / r ^ (2 * (m + 1)))) (𝓝[>] 0)
          (𝓝 ((∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
              α k ^ (2 * (m + 1))) *
            (pizzettiBallCoeff n (m + 1) * iteratedLaplacian (m + 1) u x₀))) := by
        rw [Finset.sum_mul]
        refine tendsto_finsetSum _ fun k _ ↦ ?_
        simpa only [mul_assoc] using
          (hlim_k k).const_mul ((-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k)
      have hlim_eq_zero : Tendsto (fun r : ℝ ↦
          ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
            (pizzettiBallRemainder μ (m + 1) u x₀ (α k * r) / r ^ (2 * (m + 1)))) (𝓝[>] 0)
          (𝓝 0) := by
        refine tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT hR) fun r hr ↦ ?_)
        have h0 := hrem_zero r ⟨hr.1, hr.2.le⟩
        calc (0 : ℝ) = (∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
                pizzettiBallRemainder μ (m + 1) u x₀ (α k * r)) / r ^ (2 * (m + 1)) := by
              rw [h0, zero_div]
          _ = ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
                (pizzettiBallRemainder μ (m + 1) u x₀ (α k * r) / r ^ (2 * (m + 1))) := by
              rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _
      have hmoment_ne : ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
          α k ^ (2 * (m + 1)) ≠ 0 := by
        rw [sum_sign_mul_polyMeanValueWeight_mul_pow_succ hα (fun k ↦ (hα0 k).le)]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Finset.prod_pos fun k _ ↦ sq_pos_of_pos (hα0 k)).ne'
      exact ((mul_eq_zero.mp ((mul_eq_zero.mp
        (tendsto_nhds_unique hlim_sum hlim_eq_zero)).resolve_left hmoment_ne)).resolve_left
        (pizzettiBallCoeff_pos hn (m + 1)).ne')
    intro x₀ hx₀
    exact ⟨(hu.contDiffAt (hD.mem_nhds hx₀)).of_le (WithTop.coe_le_coe.mpr le_top),
      eventually_of_mem (hD.mem_nhds hx₀) fun y hy ↦ hpointwise y hy⟩

private lemma abs_setAverage_ball_sub_le {v : E → ℝ} {x h : E} {ρ M : ℝ}
    (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (hv_x : IntegrableOn v (ball x ρ) μ) (hv_xh : IntegrableOn v (ball (x + h) ρ) μ)
    (hbound_x : ∀ y ∈ ball x ρ, |v y| ≤ M) (hbound_xh : ∀ y ∈ ball (x + h) ρ, |v y| ≤ M) :
    |⨍ y in ball (x + h) ρ, v y ∂μ - ⨍ y in ball x ρ, v y ∂μ| ≤
      2 * M * ((ρ + ‖h‖) ^ (Module.finrank ℝ E) - ρ ^ (Module.finrank ℝ E)) /
        ρ ^ (Module.finrank ℝ E) := by
  set n := Module.finrank ℝ E
  set A := ball (x + h) ρ
  set B := ball x ρ
  have hvol_pos : 0 < μ.real (ball (0 : E) ρ) := Metric.measureReal_ball_pos μ 0 hρ
  have hvol_one : 0 < μ.real (ball (0 : E) 1) := Metric.measureReal_ball_pos μ 0 one_pos
  have hint_diff : ∫ y in A, v y ∂μ - ∫ y in B, v y ∂μ =
      ∫ y in A \ B, v y ∂μ - ∫ y in B \ A, v y ∂μ := by
    have hA := (integral_inter_add_sdiff (s := A) (t := B) measurableSet_ball hv_xh).symm
    have hB := (integral_inter_add_sdiff (s := B) (t := A) measurableSet_ball hv_x).symm
    rw [hA, hB, inter_comm B A]; ring
  have hAB_le : |∫ y in A \ B, v y ∂μ| ≤ M * μ.real (A \ B) := by
    have hnorm : |∫ y in A \ B, v y ∂μ| ≤ ∫ y in A \ B, ‖v y‖ ∂μ :=
      norm_integral_le_integral_norm (f := v)
    refine hnorm.trans ?_
    calc ∫ y in A \ B, ‖v y‖ ∂μ
        ≤ ∫ _y in A \ B, M ∂μ := setIntegral_mono_on (hv_xh.mono_set sdiff_subset).norm
          (integrableOn_const (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne)
          (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ hbound_xh y hy.1
      _ = M * μ.real (A \ B) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hBA_le : |∫ y in B \ A, v y ∂μ| ≤ M * μ.real (B \ A) := by
    have hnorm : |∫ y in B \ A, v y ∂μ| ≤ ∫ y in B \ A, ‖v y‖ ∂μ :=
      norm_integral_le_integral_norm (f := v)
    refine hnorm.trans ?_
    calc ∫ y in B \ A, ‖v y‖ ∂μ
        ≤ ∫ _y in B \ A, M ∂μ := setIntegral_mono_on (hv_x.mono_set sdiff_subset).norm
          (integrableOn_const (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne)
          (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ hbound_x y hy.1
      _ = M * μ.real (B \ A) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hannulus : ∀ c : E, μ.real (ball c (ρ + ‖h‖) \ ball c ρ) =
      ((ρ + ‖h‖) ^ n - ρ ^ n) * μ.real (ball (0 : E) 1) := fun c ↦ by
    have hρh : 0 < ρ + ‖h‖ := add_pos_of_pos_of_nonneg hρ (norm_nonneg h)
    rw [measureReal_sdiff (ball_subset_ball (le_add_of_nonneg_right (norm_nonneg h)))
      measurableSet_ball measure_ball_lt_top.ne]
    simp only [measureReal_def, Measure.addHaar_ball_of_pos μ c hρh,
      Measure.addHaar_ball_of_pos μ c hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hρh.le _), ENNReal.toReal_ofReal (pow_nonneg hρ.le _)]; ring
  have hμ_AB : μ.real (A \ B) ≤ ((ρ + ‖h‖) ^ n - ρ ^ n) * μ.real (ball (0 : E) 1) := by
    rw [← hannulus x]
    refine measureReal_mono (fun y ⟨hyA, hyB⟩ ↦ ⟨?_, hyB⟩)
      (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne
    rw [mem_ball] at hyA ⊢
    calc dist y x ≤ dist y (x + h) + dist (x + h) x := dist_triangle _ _ _
      _ < ρ + ‖h‖ := by simpa [dist_eq_norm] using add_lt_add_right hyA ‖h‖
  have hμ_BA : μ.real (B \ A) ≤ ((ρ + ‖h‖) ^ n - ρ ^ n) * μ.real (ball (0 : E) 1) := by
    rw [← hannulus (x + h)]
    refine measureReal_mono (fun y ⟨hyB, hyA⟩ ↦ ⟨?_, hyA⟩)
      (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne
    rw [mem_ball] at hyB ⊢
    calc dist y (x + h) ≤ dist y x + dist x (x + h) := dist_triangle _ _ _
      _ < ρ + ‖h‖ := by simpa [dist_eq_norm] using add_lt_add_right hyB ‖h‖
  have hvol_ρ : μ.real (ball (0 : E) ρ) = ρ ^ n * μ.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ 0 hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hρ.le _), ← measureReal_def]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    Measure.addHaar_real_ball_center μ (x + h) ρ, Measure.addHaar_real_ball_center μ x ρ, ← mul_sub,
    hint_diff, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
  have hsum_le : |∫ y in A \ B, v y ∂μ - ∫ y in B \ A, v y ∂μ| ≤
      2 * M * (((ρ + ‖h‖) ^ n - ρ ^ n) * μ.real (ball (0 : E) 1)) := by
    have htri := abs_sub (∫ y in A \ B, v y ∂μ) (∫ y in B \ A, v y ∂μ)
    nlinarith [hAB_le, hBA_le, hμ_AB, hμ_BA]
  calc (μ.real (ball (0 : E) ρ))⁻¹ * |∫ y in A \ B, v y ∂μ - ∫ y in B \ A, v y ∂μ|
      ≤ (μ.real (ball (0 : E) ρ))⁻¹ *
          (2 * M * (((ρ + ‖h‖) ^ n - ρ ^ n) * μ.real (ball (0 : E) 1))) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hvol_pos.le)
    _ = 2 * M * ((ρ + ‖h‖) ^ n - ρ ^ n) / ρ ^ n := by
        rw [hvol_ρ]; have hρn : ρ ^ n ≠ 0 := (pow_pos hρ n).ne'
        have h1ne : μ.real (ball (0 : E) 1) ≠ 0 := hvol_one.ne'; field_simp

/-- **Ball symmetric-difference derivative bound.** -/
theorem norm_fderiv_le_of_hasSolidPolyMeanValueOn {m : ℕ} {α : Fin (m + 1) → ℝ}
    {v : E → ℝ} {U : Set E} {x₀ x w : E} {r M : ℝ}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U)
    (hα : StrictMono α) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k ≤ 1)
    (hmv : HasSolidPolyMeanValueOn μ m α v U)
    (hr : 0 < r) (hM0 : 0 ≤ M) (hcb : closedBall x₀ (2 * r) ⊆ U)
    (hbound : ∀ y ∈ closedBall x₀ (2 * r), |v y| ≤ M) (hx : x ∈ ball x₀ r) :
    ‖fderiv ℝ v x w‖ ≤
      (∑ k : Fin (m + 1), polyMeanValueWeight α k *
        (2 * (Module.finrank ℝ E : ℝ) / (α k * r))) * M * ‖w‖ := by
  set n := Module.finrank ℝ E
  have hvc : ContinuousOn v U := hv.continuousOn
  have hv_diff : DifferentiableAt ℝ v x := (hv.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds (hcb (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))))
  have hderiv : HasDerivAt (fun t : ℝ ↦ v (x + t • w)) (fderiv ℝ v x w) 0 := by
    have h1 : HasFDerivAt v (fderiv ℝ v x) (x + (0 : ℝ) • w) := by simpa using hv_diff.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • w) ((1 : ℝ) • w) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const w
      simpa only [one_smul, zero_add] using h1.const_add x
    exact h1.comp_hasDerivAt 0 h2
  have hquot_lim : Tendsto (fun t : ℝ ↦ |v (x + t • w) - v x| / t) (𝓝[>] 0)
      (𝓝 ‖fderiv ℝ v x w‖) :=
    hderiv.tendsto_slope_zero_right.norm.congr' (eventually_of_mem self_mem_nhdsWithin
      fun t (ht : 0 < t) ↦ by simp [smul_eq_mul, inv_mul_eq_div, abs_of_pos ht])
  have hopen_line : ∀ᶠ t : ℝ in 𝓝 0, x + t • w ∈ ball x₀ r :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0).eventually
      (isOpen_ball.mem_nhds (by simpa using hx))
  set B : ℝ → ℝ := fun t ↦ ∑ k : Fin (m + 1), polyMeanValueWeight α k *
    (2 * M * (((α k * r + t * ‖w‖) ^ n - (α k * r) ^ n) / t) / (α k * r) ^ n)
  have hB_lim : Tendsto B (𝓝[>] 0)
      (𝓝 ((∑ k : Fin (m + 1), polyMeanValueWeight α k *
        (2 * (n : ℝ) / (α k * r))) * M * ‖w‖)) := by
    have hk_lim : ∀ k : Fin (m + 1),
        Tendsto (fun t : ℝ ↦ polyMeanValueWeight α k *
          (2 * M * (((α k * r + t * ‖w‖) ^ n - (α k * r) ^ n) / t) / (α k * r) ^ n)) (𝓝[>] 0)
          (𝓝 (polyMeanValueWeight α k * (2 * (n : ℝ) / (α k * r)) * M * ‖w‖)) := fun k ↦ by
      set ρ := α k * r
      have hρ : 0 < ρ := mul_pos (hα0 k) hr
      have hd : HasDerivAt (fun t : ℝ ↦ (ρ + t * ‖w‖) ^ n)
          ((n : ℝ) * ρ ^ (n - 1) * ‖w‖) 0 := by
        have hinner : HasDerivAt (fun t : ℝ ↦ ρ + t * ‖w‖) ‖w‖ 0 := by
          have hmul : HasDerivAt (fun t : ℝ ↦ t * ‖w‖) ((1 : ℝ) * ‖w‖) 0 :=
            (hasDerivAt_id (0 : ℝ)).mul_const ‖w‖
          simpa only [one_mul] using hmul.const_add ρ
        have hp := (hasDerivAt_pow n (ρ + (0 : ℝ) * ‖w‖)).comp (0 : ℝ) hinner
        simpa [Function.comp_def, mul_assoc] using hp
      have hsl' : Tendsto (fun t : ℝ ↦ ((ρ + t * ‖w‖) ^ n - ρ ^ n) / t) (𝓝[>] 0)
          (𝓝 ((n : ℝ) * ρ ^ (n - 1) * ‖w‖)) :=
        hd.tendsto_slope_zero_right.congr fun t ↦ by simp [smul_eq_mul, inv_mul_eq_div]
      refine (((hsl'.const_mul (2 * M)).div_const (ρ ^ n)).const_mul
        (polyMeanValueWeight α k)).trans (le_of_eq ?_)
      congr 1
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · simp [hn0]
      · have hρ_pow : ρ ^ n = ρ ^ (n - 1) * ρ := by
          conv_lhs => rw [← Nat.sub_add_cancel hnpos, pow_succ]
        have hρ_ne : ρ ≠ 0 := hρ.ne'
        have hρ1_ne : ρ ^ (n - 1) ≠ 0 := (pow_pos hρ _).ne'
        rw [hρ_pow]; field_simp
    simpa only [Finset.sum_mul] using tendsto_finsetSum Finset.univ fun k _ ↦ hk_lim k
  refine le_of_tendsto_of_tendsto hquot_lim hB_lim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen_line] with t (ht : 0 < t) hxt
  have hcb_x : closedBall x r ⊆ closedBall x₀ (2 * r) := fun y hy ↦ by
    rw [mem_closedBall] at hy ⊢; rw [mem_ball] at hx; linarith [dist_triangle y x x₀]
  have hcb_xt : closedBall (x + t • w) r ⊆ closedBall x₀ (2 * r) := fun y hy ↦ by
    rw [mem_closedBall] at hy ⊢; rw [mem_ball] at hxt; linarith [dist_triangle y (x + t • w) x₀]
  have hmv_x := hmv x (hcb (hcb_x (mem_closedBall_self hr.le))) r hr (hcb_x.trans hcb)
  have hmv_xt := hmv (x + t • w) (hcb (hcb_xt (mem_closedBall_self hr.le))) r hr (hcb_xt.trans hcb)
  have hdiff_eq : v (x + t • w) - v x =
      ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
        (⨍ y in ball (x + t • w) (α k * r), v y ∂μ - ⨍ y in ball x (α k * r), v y ∂μ) := by
    rw [hmv_xt, hmv_x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm
  have habs_le : |v (x + t • w) - v x| ≤
      ∑ k : Fin (m + 1), polyMeanValueWeight α k *
        (2 * M * ((α k * r + t * ‖w‖) ^ n - (α k * r) ^ n) / (α k * r) ^ n) := by
    rw [hdiff_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hck_pos : 0 < polyMeanValueWeight α k := polyMeanValueWeight_pos hα hα0 k
    have hsign : |(-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k| = polyMeanValueWeight α k := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hck_pos]
    rw [abs_mul, hsign]
    refine mul_le_mul_of_nonneg_left ?_ hck_pos.le
    have hsub_k_x : ball x (α k * r) ⊆ closedBall x₀ (2 * r) :=
      ((ball_subset_ball (mul_le_of_le_one_left hr.le (hα1 k))).trans ball_subset_closedBall).trans
        hcb_x
    have hsub_k_xt : ball (x + t • w) (α k * r) ⊆ closedBall x₀ (2 * r) :=
      ((ball_subset_ball (mul_le_of_le_one_left hr.le (hα1 k))).trans ball_subset_closedBall).trans
        hcb_xt
    have hint_k_x : IntegrableOn v (ball x (α k * r)) μ :=
      ((hvc.mono hcb).integrableOn_compact (isCompact_closedBall x₀ (2 * r))).mono_set hsub_k_x
    have hint_k_xt : IntegrableOn v (ball (x + t • w) (α k * r)) μ :=
      ((hvc.mono hcb).integrableOn_compact (isCompact_closedBall x₀ (2 * r))).mono_set hsub_k_xt
    simpa [norm_smul, Real.norm_of_nonneg ht.le] using
      abs_setAverage_ball_sub_le (μ := μ) (mul_pos (hα0 k) hr) hM0
        hint_k_x hint_k_xt (fun y hy ↦ hbound y (hsub_k_x hy))
        (fun y hy ↦ hbound y (hsub_k_xt hy))
  calc |v (x + t • w) - v x| / t
      ≤ (∑ k : Fin (m + 1), polyMeanValueWeight α k *
          (2 * M * ((α k * r + t * ‖w‖) ^ n - (α k * r) ^ n) / (α k * r) ^ n)) / t :=
        div_le_div_of_nonneg_right habs_le ht.le
    _ = B t := by simp only [B, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma hasSolidPolyMeanValueOn_shift_add {m : ℕ} {α : Fin (m + 1) → ℝ}
    {v : E → ℝ} {U U' : Set E} {h : E} (hmv : HasSolidPolyMeanValueOn μ m α v U)
    (hshift : ∀ y ∈ U', y + h ∈ U) :
    HasSolidPolyMeanValueOn μ m α (fun x ↦ v (x + h)) U' := fun y hy ρ hρ hcb_y ↦ by
  have hcb_shift : closedBall (y + h) ρ ⊆ U := fun z hz ↦ by
    have hsub : z - h ∈ closedBall y ρ := by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      simpa only [sub_add_eq_sub_sub, sub_right_comm] using hz
    simpa [sub_add_cancel] using hshift (z - h) (hcb_y hsub)
  have hid := hmv (y + h) (hshift y hy) ρ hρ hcb_shift
  dsimp only; rw [hid]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [setAverage_eq, setAverage_eq, Measure.addHaar_real_ball_center μ (y + h),
    Measure.addHaar_real_ball_center μ y,
    TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (μ := μ) (x₀ := y + h),
    TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (μ := μ) (x₀ := y)]
  refine congrArg ((μ.real (ball 0 (α k * ρ)))⁻¹ • ·)
    (setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_)
  rw [add_assoc]

private lemma hasSolidPolyMeanValueOn_fderiv_apply {m : ℕ} {α : Fin (m + 1) → ℝ}
    {v : E → ℝ} {U : Set E} (hU : IsOpen U) {n : WithTop ℕ∞} (hn1 : (0 : WithTop ℕ∞) + 1 ≤ n)
    (hv : ContDiffOn ℝ n v U) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k ≤ 1)
    (hmv : HasSolidPolyMeanValueOn μ m α v U) (w : E) :
    HasSolidPolyMeanValueOn μ m α (fun x ↦ fderiv ℝ v x w) U := by
  intro x₀ hx₀ r hr hcb
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall x₀ r).exists_cthickening_subset_open hU hcb
  set U' := thickening (δ / 2) (closedBall x₀ r)
  have hU'_open : IsOpen U' := isOpen_thickening
  have hU'_sub_U : U' ⊆ U := (thickening_subset_cthickening_of_le (by linarith) _).trans hδU
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖w‖ < δ / 2 := by
    have h0 : Tendsto (fun t : ℝ ↦ t * ‖w‖) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans
        (by simp)
    exact h0.eventually (gt_mem_nhds (half_pos hδ))
  have hshift_fn : ∀ t : ℝ, 0 < t → t * ‖w‖ < δ / 2 → ∀ y ∈ U', y + t • w ∈ U :=
    fun t ht htw y hy ↦ by
      obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp hy
      refine hδU (mem_cthickening_of_dist_le _ z δ _ hz ?_)
      calc dist (y + t • w) z ≤ dist (y + t • w) y + dist y z := dist_triangle _ _ _
        _ = t * ‖w‖ + dist y z := by simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg ht.le]
        _ ≤ δ := by linarith
  have hquot_mv : ∀ᶠ t : ℝ in 𝓝[>] 0,
      HasSolidPolyMeanValueOn μ m α (fun x ↦ t⁻¹ * (v (x + t • w) - v x)) U' := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : 0 < t) htw
    have hshift := hshift_fn t ht htw
    exact ((hasSolidPolyMeanValueOn_shift_add hmv hshift).sub
      (hv.continuousOn.comp (continuousOn_id.add continuousOn_const) hshift)
      (hv.continuousOn.mono hU'_sub_U) hα1 (hmv.mono hU'_sub_U)).const_smul t⁻¹
  have hquot_cont : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ContinuousOn (fun x ↦ t⁻¹ * (v (x + t • w) - v x)) U' := by
    filter_upwards [self_mem_nhdsWithin, hsmall] with t (ht : 0 < t) htw
    exact continuousOn_const.mul ((hv.continuousOn.comp (continuousOn_id.add continuousOn_const)
      (hshift_fn t ht htw)).sub (hv.continuousOn.mono hU'_sub_U))
  have hunif : TendstoLocallyUniformlyOn (fun (t : ℝ) (x : E) ↦ t⁻¹ * (v (x + t • w) - v x))
      (fun x ↦ fderiv ℝ v x w) (𝓝[>] 0) U' := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU'_open]
    intro K hKU' hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    set W := cthickening (3 * δ / 4) (closedBall x₀ r)
    have hW_comp : IsCompact W := (isCompact_closedBall x₀ r).cthickening
    have hW_sub : W ⊆ U := (cthickening_mono (by linarith) _).trans hδU
    have hfd_cont : ContinuousOn (fun x ↦ fderiv ℝ v x w) U :=
      ((hv.fderiv_of_isOpen hU hn1).clm_apply contDiffOn_const).continuousOn
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (hW_comp.uniformContinuousOn_of_continuous (hfd_cont.mono hW_sub)) (ε / 2) (half_pos hε)
    have hsmall2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (‖w‖ + 1) < min (δ / 4) η := by
      have h0 : Tendsto (fun t : ℝ ↦ t * (‖w‖ + 1)) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds |>.trans
          (by simp)
      exact h0.eventually (gt_mem_nhds (lt_min (by positivity) hη))
    filter_upwards [self_mem_nhdsWithin, hsmall2] with t (ht : 0 < t) htw x hxK
    have htw_le : t * ‖w‖ < min (δ / 4) η :=
      (mul_le_mul_of_nonneg_left (by linarith) ht.le).trans_lt htw
    have hseg_W : ∀ s ∈ Icc (0 : ℝ) t, x + s • w ∈ W := fun s hs ↦ by
      obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.mp (hKU' hxK)
      refine mem_cthickening_of_dist_le _ z (3 * δ / 4) _ hz ?_
      have hsw : ‖s • w‖ ≤ t * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)
      have hlt_δ : t * ‖w‖ < δ / 4 := htw_le.trans_le (min_le_left _ _)
      calc dist (x + s • w) z ≤ dist (x + s • w) x + dist x z := dist_triangle _ _ _
        _ = ‖s • w‖ + dist x z := by simp [dist_eq_norm]
        _ ≤ 3 * δ / 4 := by linarith
    have hderiv_seg : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun τ : ℝ ↦ v (x + τ • w)) (fderiv ℝ v (x + s • w) w) s := fun s hs ↦ by
      rw [uIcc_of_le ht.le] at hs
      have hv_d : DifferentiableAt ℝ v (x + s • w) :=
        (hv.differentiableOn (by intro h0; subst h0; simp at hn1)).differentiableAt
          (hU.mem_nhds (hW_sub (hseg_W s hs)))
      have hd : HasDerivAt (fun τ : ℝ ↦ x + τ • w) w s := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ • w) ((1 : ℝ) • w) s := (hasDerivAt_id s).smul_const w
        simpa only [one_smul] using h1.const_add x
      exact hv_d.hasFDerivAt.comp_hasDerivAt s hd
    have hseg_cont : ContinuousOn (fun s : ℝ ↦ fderiv ℝ v (x + s • w) w) (Icc 0 t) :=
      (hfd_cont.mono hW_sub).comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const))
        hseg_W
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_seg
      (hseg_cont.intervalIntegrable_of_Icc ht.le)
    simp only [zero_smul, add_zero] at hftc
    have hquot_eq : t⁻¹ * (v (x + t • w) - v x) - fderiv ℝ v x w =
        t⁻¹ * ∫ s in (0 : ℝ)..t, (fderiv ℝ v (x + s • w) w - fderiv ℝ v x w) := by
      rw [← hftc, intervalIntegral.integral_sub (hseg_cont.intervalIntegrable_of_Icc ht.le)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp
    rw [Real.dist_eq, abs_sub_comm, hquot_eq, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    have hint_le : |∫ s in (0 : ℝ)..t, (fderiv ℝ v (x + s • w) w - fderiv ℝ v x w)| ≤
        t * (ε / 2) := by
      have hnorm : |∫ s in (0 : ℝ)..t, (fderiv ℝ v (x + s • w) w - fderiv ℝ v x w)| ≤
          ∫ s in (0 : ℝ)..t, ‖fderiv ℝ v (x + s • w) w - fderiv ℝ v x w‖ :=
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s ↦ fderiv ℝ v (x + s • w) w - fderiv ℝ v x w) ht.le
      refine hnorm.trans ?_
      calc ∫ s in (0 : ℝ)..t, ‖fderiv ℝ v (x + s • w) w - fderiv ℝ v x w‖
          ≤ ∫ _s in (0 : ℝ)..t, (ε / 2) := intervalIntegral.integral_mono_on ht.le
            ((hseg_cont.sub continuousOn_const).norm.intervalIntegrable_of_Icc ht.le)
            intervalIntegrable_const fun s hs ↦ by
              have hdist_sx : dist (x + s • w) x < η := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
                exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)).trans_lt
                  (htw_le.trans_le (min_le_right _ _))
              exact (hη_uc (x + s • w) (hseg_W s hs) x (by simpa using hseg_W 0 ⟨le_rfl, ht.le⟩)
                hdist_sx).le
        _ = t * (ε / 2) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc t⁻¹ * |∫ s in (0 : ℝ)..t, (fderiv ℝ v (x + s • w) w - fderiv ℝ v x w)|
        ≤ t⁻¹ * (t * (ε / 2)) := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ht.le)
      _ < ε := by rw [inv_mul_cancel_left₀ ht.ne']; exact half_lt_self hε
  exact hasSolidPolyMeanValueOn_of_tendstoLocallyUniformlyOn hU'_open hα0 hα1
    hquot_cont hquot_mv hunif x₀
    (self_subset_thickening (half_pos hδ) _ (mem_closedBall_self hr.le))
    r hr (self_subset_thickening (half_pos hδ) _)

private lemma contDiffOn_and_tendstoLocallyUniformlyOn_fderiv_of_hasSolidPolyMeanValueOn
    (k : ℕ) :
    ∀ {F : ℕ → E → ℝ} {f : E → ℝ} {U : Set E} {m : ℕ} {α : Fin (m + 1) → ℝ},
      IsOpen U → StrictMono α → (∀ j, 0 < α j) → (∀ j, α j ≤ 1) →
      (∀ l, ContDiffOn ℝ ∞ (F l) U) →
      (∀ l, HasSolidPolyMeanValueOn μ m α (F l) U) →
      TendstoLocallyUniformlyOn F f atTop U →
      ContDiffOn ℝ k f U ∧
        (1 ≤ k → ∀ w : E, TendstoLocallyUniformlyOn (fun l x ↦ fderiv ℝ (F l) x w)
          (fun x ↦ fderiv ℝ f x w) atTop U) := by
  induction k with
  | zero =>
    intro F f U m α _ _ _ _ hFc _ hlim
    exact ⟨contDiffOn_zero.mpr (hlim.continuousOn (Eventually.of_forall fun l ↦
      (hFc l).continuousOn).frequently), fun hk ↦ by omega⟩
  | succ k ih =>
    intro F f U m α hU hα hα0 hα1 hFc hFm hlim
    have h_dir_conv : ∀ w : E, ∃ gw : E → ℝ,
        TendstoLocallyUniformlyOn (fun l x ↦ fderiv ℝ (F l) x w) gw atTop U := fun w ↦ by
      have hcauchy_loc : ∀ x₀ ∈ U, ∃ r > 0, closedBall x₀ r ⊆ U ∧
          UniformCauchySeqOn (fun l x ↦ fderiv ℝ (F l) x w) atTop (closedBall x₀ r) := by
        intro x₀ hx₀
        obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx₀)
        set r' := R / 4
        have hr' : 0 < r' := by positivity
        have h4r'_eq : 2 * (2 * r') = R := by simp only [r']; ring
        have h4r' : closedBall x₀ (2 * (2 * r')) ⊆ U := h4r'_eq ▸ hRU
        refine ⟨r', hr', (closedBall_subset_closedBall (by linarith)).trans hRU, ?_⟩
        rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
        set C := (∑ j : Fin (m + 1), polyMeanValueWeight α j *
          (2 * (Module.finrank ℝ E : ℝ) / (α j * (2 * r'))))
        have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ ↦
          mul_nonneg (polyMeanValueWeight_pos hα hα0 j).le
            (div_nonneg (by positivity) (mul_pos (hα0 j) (by positivity)).le)
        have hcauchy_K : UniformCauchySeqOn F atTop (closedBall x₀ R) :=
          ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hRU
            (isCompact_closedBall x₀ R)).uniformCauchySeqOn
        set δ := ε / (2 * (C + 1) * (‖w‖ + 1))
        have hδ : 0 < δ := by positivity
        obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hcauchy_K δ hδ
        refine ⟨N, fun a ha b hb x hx ↦ ?_⟩
        have hdiff_cd : ContDiffOn ℝ 1 (F a - F b) U := ((hFc a).sub (hFc b)).of_le (by simp)
        have hdiff_mv : HasSolidPolyMeanValueOn μ m α (F a - F b) U :=
          (hFm a).sub (hFc a).continuousOn (hFc b).continuousOn hα1 (hFm b)
        have hbound_ab : ∀ y ∈ closedBall x₀ (2 * (2 * r')), |(F a - F b) y| ≤ δ := fun y hy ↦ by
          rw [h4r'_eq] at hy; exact (hN a ha b hb y hy).le
        have hx_ball : x ∈ ball x₀ (2 * r') := closedBall_subset_ball (by linarith) hx
        have hxU : x ∈ U := h4r' (ball_subset_closedBall (ball_subset_ball (by linarith) hx_ball))
        have hfderiv_sub : fderiv ℝ (F a - F b) x w = fderiv ℝ (F a) x w - fderiv ℝ (F b) x w := by
          rw [fderiv_sub (((hFc a).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU))
            (((hFc b).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)),
            sub_apply]
        have hle := norm_fderiv_le_of_hasSolidPolyMeanValueOn (μ := μ) hU hdiff_cd hα hα0 hα1
          hdiff_mv (by positivity : 0 < 2 * r') hδ.le h4r' hbound_ab hx_ball (w := w)
        rw [hfderiv_sub, Real.norm_eq_abs] at hle; rw [Real.dist_eq]
        calc |fderiv ℝ (F a) x w - fderiv ℝ (F b) x w|
            ≤ C * δ * ‖w‖ := hle
          _ ≤ (C + 1) * δ * (‖w‖ + 1) := by
              have h1 : C * δ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
              have h2 : (C + 1) * δ * ‖w‖ ≤ (C + 1) * δ * (‖w‖ + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg w)).trans h2
          _ = ε / 2 := by simp only [δ]; field_simp
          _ < ε := half_lt_self hε
      set gw : E → ℝ := fun x ↦ limUnder atTop fun l ↦ fderiv ℝ (F l) x w
      refine ⟨gw, tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x₀ hx₀ ↦ ?_⟩
      obtain ⟨r', hr', _, hcauchy_r'⟩ := hcauchy_loc x₀ hx₀
      have hpt : ∀ x ∈ closedBall x₀ r', Tendsto (fun l ↦ fderiv ℝ (F l) x w) atTop (𝓝 (gw x)) :=
        fun x hx ↦ by
          obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hcauchy_r'.cauchySeq hx)
          simpa [gw, hy.limUnder_eq] using hy
      exact ⟨closedBall x₀ r', nhdsWithin_le_nhds (closedBall_mem_nhds x₀ hr'),
        hcauchy_r'.tendstoUniformlyOn_of_tendsto hpt⟩
    choose g hg_lim using h_dir_conv
    set b := stdOrthonormalBasis ℝ E
    let G : E → (E →L[ℝ] ℝ) := fun x ↦
      ∑ i, ContinuousLinearMap.smulRight (innerSL ℝ (b i)) (g (b i) x)
    have hG_lim : TendstoLocallyUniformlyOn (fun l x ↦ fderiv ℝ (F l) x) G atTop U := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
      intro K hKU hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      set N_dim := Fintype.card (Fin (Module.finrank ℝ E))
      have hev_all : ∀ᶠ l in atTop, ∀ i, ∀ x ∈ K,
          |fderiv ℝ (F l) x (b i) - g (b i) x| < ε / (N_dim + 1) :=
        eventually_all.mpr fun i ↦ by
          simpa [Real.dist_eq, abs_sub_comm] using Metric.tendstoUniformlyOn_iff.mp
            ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp (hg_lim (b i)) K hKU hK)
            (ε / (N_dim + 1)) (by positivity)
      filter_upwards [hev_all] with l hl x hxK
      rw [dist_eq_norm, norm_sub_rev]
      refine (ContinuousLinearMap.opNorm_le_bound _
        (by positivity : 0 ≤ (N_dim : ℝ) * (ε / (N_dim + 1))) fun v ↦ ?_).trans_lt ?_
      · have hv_exp : (fderiv ℝ (F l) x - G x) v =
            ∑ i, ⟪b i, v⟫_ℝ * (fderiv ℝ (F l) x (b i) - g (b i) x) := by
          conv_lhs => rw [← b.sum_repr v]
          simp only [sub_apply, b.repr_apply_apply, map_sum, map_smul, smul_eq_mul, G, sum_apply,
            ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, b.inner_eq_ite, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hv_exp, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i, |⟪b i, v⟫_ℝ * (fderiv ℝ (F l) x (b i) - g (b i) x)|
            ≤ ∑ _i : Fin (Module.finrank ℝ E), (ε / (N_dim + 1)) * ‖v‖ :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul, mul_comm]
                have hbi : |⟪b i, v⟫_ℝ| ≤ ‖v‖ := by
                  calc |⟪b i, v⟫_ℝ| ≤ ‖b i‖ * ‖v‖ := abs_real_inner_le_norm _ _
                    _ = ‖v‖ := by rw [b.orthonormal.norm_eq_one, one_mul]
                exact mul_le_mul (hl i x hxK).le hbi (abs_nonneg _) (by positivity)
          _ = (N_dim : ℝ) * (ε / (N_dim + 1)) * ‖v‖ := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      · have hpos : 0 < ε / (N_dim + 1) := by positivity
        have hlt : (N_dim : ℝ) * (ε / (N_dim + 1)) < ((N_dim : ℝ) + 1) * (ε / (N_dim + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) hpos
        have heq : ((N_dim : ℝ) + 1) * (ε / (N_dim + 1)) = ε := by field_simp
        linarith
    have hf_fderiv : ∀ x ∈ U, HasFDerivAt f (G x) x := fun x hx ↦
      hasFDerivAt_of_tendstoLocallyUniformlyOn hU hG_lim
        (fun l z hz ↦ (((hFc l).differentiableOn (by simp)).differentiableAt
          (hU.mem_nhds hz)).hasFDerivAt) (fun z hz ↦ hlim.tendsto_at hz) hx
    have hfw_lim : ∀ w : E, TendstoLocallyUniformlyOn (fun l x ↦ fderiv ℝ (F l) x w)
        (fun x ↦ fderiv ℝ f x w) atTop U := fun w ↦ by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
      intro K hKU hK; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hG_lim K hKU hK)
        (ε / (‖w‖ + 1)) (by positivity)] with l hl x hxK
      have heq_f : fderiv ℝ f x = G x := (hf_fderiv x (hKU hxK)).fderiv
      rw [Real.dist_eq, abs_sub_comm, heq_f]
      have hop := (fderiv ℝ (F l) x - G x).le_opNorm w
      rw [sub_apply, Real.norm_eq_abs] at hop
      have hlt : ‖fderiv ℝ (F l) x - G x‖ < ε / (‖w‖ + 1) := by
        simpa [dist_eq_norm, norm_sub_rev] using hl x hxK
      calc |fderiv ℝ (F l) x w - G x w|
          ≤ ‖fderiv ℝ (F l) x - G x‖ * ‖w‖ := hop
        _ ≤ ‖fderiv ℝ (F l) x - G x‖ * (‖w‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (‖w‖ + 1)) * (‖w‖ + 1) := mul_lt_mul_of_pos_right hlt (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hfw_cd : ∀ w : E, ContDiffOn ℝ k (fun x ↦ fderiv ℝ f x w) U := fun w ↦
      (ih hU hα hα0 hα1
        (fun l ↦ ((hFc l).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
        (fun l ↦ hasSolidPolyMeanValueOn_fderiv_apply hU (by simp) (hFc l) hα0 hα1 (hFm l) w)
        (hfw_lim w)).1
    have hf_cd_succ : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f U :=
      contDiffOn_succ_of_fderiv_apply
        (fun x hx ↦ (hf_fderiv x hx).differentiableAt.differentiableWithinAt)
        (fun hω ↦ nomatch hω) fun w ↦ (hfw_cd w).congr fun x hx ↦ by
          rw [fderivWithin_of_isOpen hU hx]
    exact ⟨by exact_mod_cast hf_cd_succ, fun _ ↦ hfw_lim⟩

private lemma tendstoLocallyUniformlyOn_iteratedLaplacian_of_hasSolidPolyMeanValueOn
    (j : ℕ) :
    ∀ {F : ℕ → E → ℝ} {f : E → ℝ} {U : Set E} {m : ℕ} {α : Fin (m + 1) → ℝ},
      IsOpen U → StrictMono α → (∀ r, 0 < α r) → (∀ r, α r ≤ 1) →
      (∀ l, ContDiffOn ℝ ∞ (F l) U) →
      (∀ l, HasSolidPolyMeanValueOn μ m α (F l) U) →
      TendstoLocallyUniformlyOn F f atTop U →
      TendstoLocallyUniformlyOn (fun l x ↦ iteratedLaplacian j (F l) x)
        (fun x ↦ iteratedLaplacian j f x) atTop U := by
  induction j with
  | zero => intro F f U m α _ _ _ _ _ _ hlim; exact hlim
  | succ j ih =>
    intro F f U m α hU hα hα0 hα1 hFc hFm hlim
    set b := stdOrthonormalBasis ℝ E
    have hstep1 := contDiffOn_and_tendstoLocallyUniformlyOn_fderiv_of_hasSolidPolyMeanValueOn
      (μ := μ) 2 hU hα hα0 hα1 hFc hFm hlim
    have hdir2 : ∀ i, TendstoLocallyUniformlyOn
        (fun l x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (F l) y (b i)) x (b i))
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) atTop U := fun i ↦
      (contDiffOn_and_tendstoLocallyUniformlyOn_fderiv_of_hasSolidPolyMeanValueOn (μ := μ) 1
        hU hα hα0 hα1
        (fun l ↦ ((hFc l).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
        (fun l ↦ hasSolidPolyMeanValueOn_fderiv_apply hU (by simp) (hFc l) hα0 hα1 (hFm l) (b i))
        (hstep1.2 (by omega) (b i))).2 le_rfl (b i)
    have hΔ_lim : TendstoLocallyUniformlyOn (fun l x ↦ Δ (F l) x) (fun x ↦ Δ f x) atTop U := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
      intro K hKU hK
      have hsum_unif : TendstoUniformlyOn
          (fun l x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (F l) y (b i)) x (b i))
          (fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) atTop K := by
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        set N_dim := Fintype.card (Fin (Module.finrank ℝ E))
        have hev : ∀ᶠ l in atTop, ∀ i, ∀ x ∈ K,
            dist (fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i))
              (fderiv ℝ (fun y ↦ fderiv ℝ (F l) y (b i)) x (b i)) < ε / (N_dim + 1) :=
          eventually_all.mpr fun i ↦ Metric.tendstoUniformlyOn_iff.mp
            ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp (hdir2 i) K hKU hK)
            (ε / (N_dim + 1)) (by positivity)
        filter_upwards [hev] with l hl x hxK
        rw [Real.dist_eq, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
        calc ∑ i, |fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) -
              fderiv ℝ (fun y ↦ fderiv ℝ (F l) y (b i)) x (b i)|
            ≤ ∑ _i : Fin (Module.finrank ℝ E), ε / (N_dim + 1) :=
              Finset.sum_le_sum fun i _ ↦ by
                have hi := hl i x hxK; rw [Real.dist_eq] at hi; exact hi.le
          _ = (N_dim : ℝ) * (ε / (N_dim + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ < ((N_dim : ℝ) + 1) * (ε / (N_dim + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε := by field_simp
      refine (hsum_unif.congr_right fun x hxK ↦ ?_).congr
        (Eventually.of_forall fun l x hxK ↦ ?_)
      · exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
          (((hstep1.1.fderiv_of_isOpen hU (by norm_num)).differentiableOn
            one_ne_zero).differentiableAt (hU.mem_nhds (hKU hxK)))).symm
      · exact (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
          ((((hFc l).fderiv_of_isOpen hU (by simp)).differentiableOn
            one_ne_zero).differentiableAt (hU.mem_nhds (hKU hxK)))).symm
    have hΔ_mv : ∀ l, HasSolidPolyMeanValueOn μ m α (Δ (F l)) U := fun l x₀ hx₀ r hr hcb ↦ by
      have hFl1 : ContDiffOn ℝ 1 (fderiv ℝ (F l)) U := (hFc l).fderiv_of_isOpen hU (by simp)
      have hΔ_eq : EqOn (Δ (F l))
          (fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (F l) y (b i)) x (b i)) U := fun x hx ↦
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
          ((hFl1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx))
      have hi_mv : ∀ i, HasSolidPolyMeanValueOn μ m α
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (F l) y (b i)) x (b i)) U := fun i ↦
        hasSolidPolyMeanValueOn_fderiv_apply hU (le_refl 1)
          (((hFc l).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const) hα0 hα1
          (hasSolidPolyMeanValueOn_fderiv_apply hU (by simp) (hFc l) hα0 hα1 (hFm l) (b i)) (b i)
      have hi_int : ∀ k' i, IntegrableOn
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (F l) y (b i)) x (b i))
          (ball x₀ (α k' * r)) μ := fun k' i ↦ by
        have hcd1 : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ (F l) x (b i)) U :=
          ((hFc l).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
        have hcd0 : ContDiffOn ℝ 0
            (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (F l) y (b i)) x (b i)) U :=
          (hcd1.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
        exact ((hcd0.continuousOn.mono hcb).integrableOn_compact
          (isCompact_closedBall x₀ r)).mono_set
          ((ball_subset_ball (mul_le_of_le_one_left hr.le (hα1 k'))).trans ball_subset_closedBall)
      rw [hΔ_eq hx₀]; simp_rw [fun i ↦ hi_mv i x₀ hx₀ r hr hcb]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      have hball_sub : ball x₀ (α k' * r) ⊆ U :=
        ((ball_subset_ball (mul_le_of_le_one_left hr.le (hα1 k'))).trans
          ball_subset_closedBall).trans hcb
      rw [setAverage_congr_fun measurableSet_ball (ae_of_all _ fun y hy ↦ hΔ_eq (hball_sub hy)),
        setAverage_eq, smul_eq_mul, integral_finsetSum _ fun i _ ↦ hi_int k' i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [setAverage_eq, smul_eq_mul]
    have hiter := ih hU hα hα0 hα1 (fun l ↦ (hFc l).laplacian hU (by simp)) hΔ_mv hΔ_lim
    simpa only [iteratedLaplacian_succ'] using hiter

private lemma hasSolidPolyMeanValueOn_normed_convolution {m : ℕ} {α : Fin (m + 1) → ℝ}
    {u f : E → ℝ} {D : Set E} (hmv : HasSolidPolyMeanValueOn μ m α u D) (hα1 : ∀ k, α k ≤ 1)
    (φ : ContDiffBump (0 : E)) (hf_int : Integrable f μ)
    {W : Set E} (hsub : ∀ x₀ ∈ W, ∀ r > 0, closedBall x₀ r ⊆ W →
      ∀ t ∈ closedBall (0 : E) φ.rOut, closedBall (x₀ - t) r ⊆ D ∧
        EqOn f u (closedBall (x₀ - t) r)) :
    HasSolidPolyMeanValueOn μ m α (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) W := by
  set ρ : E → ℝ := φ.normed μ
  intro x₀ hx₀ r hr hcb
  have hprod_int_fn : ∀ k : Fin (m + 1),
      Integrable (Function.uncurry fun y t ↦ ρ t * f (y - t))
        ((μ.restrict (ball x₀ (α k * r))).prod μ) := fun k ↦
    (φ.integrable_normed.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hf_int).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hshift_int_fn : ∀ k : Fin (m + 1), ∀ t : E,
      ∫ y in ball x₀ (α k * r), f (y - t) ∂μ = ∫ z in ball (x₀ - t) (α k * r), f z ∂μ := by
    intro k t
    rw [TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (μ := μ) (x₀ := x₀),
      TauCeti.setIntegral_ball_eq_setIntegral_ball_zero_add (μ := μ) (x₀ := x₀ - t)]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    rw [add_sub_assoc]
  have hswap : ∀ k : Fin (m + 1),
      ⨍ y in ball x₀ (α k * r), (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) y ∂μ =
        ∫ t, ρ t * ⨍ y in ball (x₀ - t) (α k * r), f y ∂μ ∂μ := fun k ↦ by
    rw [setAverage_eq, smul_eq_mul]
    simp_rw [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [integral_integral_swap (hprod_int_fn k)]
    simp_rw [MeasureTheory.integral_const_mul, hshift_int_fn k]
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [setAverage_eq, smul_eq_mul, Measure.addHaar_real_ball_center μ x₀,
      Measure.addHaar_real_ball_center μ (x₀ - t)]; ring
  have hterm_int : ∀ k : Fin (m + 1), Integrable (fun t ↦ (-1 : ℝ) ^ (k : ℕ) *
      polyMeanValueWeight α k * (ρ t * ⨍ y in ball (x₀ - t) (α k * r), f y ∂μ)) μ := fun k ↦ by
    set B := ball x₀ (α k * r)
    have hright : Integrable (fun t ↦ ∫ y in B, ρ t * f (y - t) ∂μ) μ :=
      (hprod_int_fn k).integral_prod_right
    have heq_fn : (fun t ↦ (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
        (ρ t * ⨍ y in ball (x₀ - t) (α k * r), f y ∂μ)) =
      fun t ↦ ((-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k * (μ.real B)⁻¹) *
        ∫ y in B, ρ t * f (y - t) ∂μ := by
      ext t
      rw [MeasureTheory.integral_const_mul, hshift_int_fn k t, setAverage_eq, smul_eq_mul]
      simp only [B, Measure.addHaar_real_ball_center μ x₀,
        Measure.addHaar_real_ball_center μ (x₀ - t)]; ring
    rw [heq_fn]; exact hright.const_mul _
  simp_rw [hswap, ← MeasureTheory.integral_const_mul]
  rw [← integral_finsetSum _ fun k _ ↦ hterm_int k, convolution_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  by_cases ht : t ∈ closedBall (0 : E) φ.rOut
  · obtain ⟨hcb_D, heq_fu⟩ := hsub x₀ hx₀ r hr hcb t ht
    have hfu_ball : ∀ k : Fin (m + 1),
        ⨍ y in ball (x₀ - t) (α k * r), f y ∂μ = ⨍ y in ball (x₀ - t) (α k * r), u y ∂μ :=
      fun k ↦ setAverage_congr_fun measurableSet_ball (ae_of_all _ fun y hy ↦
        heq_fu (((ball_subset_ball (mul_le_of_le_one_left hr.le (hα1 k))).trans
          ball_subset_closedBall) hy))
    rw [heq_fu (mem_closedBall_self hr.le), hmv (x₀ - t) (hcb_D (mem_closedBall_self hr.le)) r hr
      hcb_D, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfu_ball k]; ring
  · have hρ0 : ρ t = 0 := Function.notMem_support.mp fun hsupp ↦ ht <| by
      rw [φ.support_normed_eq] at hsupp; exact ball_subset_closedBall hsupp
    simp [hρ0]

/-- **Full continuous converse of the solid mean-value theorem.** -/
theorem polyharmonicOnNhd_of_continuousOn_hasSolidPolyMeanValueOn {m : ℕ} {α : Fin (m + 1) → ℝ}
    {u : E → ℝ} {D : Set E} (hD : IsOpen D) (hu : ContinuousOn u D)
    (hα : StrictMono α) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k ≤ 1)
    (hmv : HasSolidPolyMeanValueOn μ m α u D) :
    PolyharmonicOnNhd (m + 1) u D := by
  intro x₀ hx₀
  obtain ⟨R₄, hR₄, hR₄D⟩ := nhds_basis_closedBall.mem_iff.mp (hD.mem_nhds hx₀)
  set R := R₄ / 4
  have hR : 0 < R := by positivity
  have h4R : closedBall x₀ (4 * R) ⊆ D := by
    have heq : 4 * R = R₄ := by simp only [R]; ring
    rwa [heq]
  set K := closedBall x₀ (3 * R)
  set f := K.indicator u
  have hf_int : Integrable f μ :=
    ((hu.mono ((closedBall_subset_closedBall (by linarith)).trans h4R)).integrableOn_compact
      (isCompact_closedBall x₀ (3 * R))).integrable_indicator measurableSet_closedBall
  set φ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking hR
  have hφR : ∀ l, (φ l).rOut ≤ R := fun l ↦ by
    simp only [φ, ContDiffBump.rOut_shrinking]
    exact div_le_self hR.le (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  set U_seq : ℕ → E → ℝ := fun l ↦ (φ l).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f
  have hU_smooth : ∀ l, ContDiffOn ℝ ∞ (U_seq l) (ball x₀ (2 * R)) := fun l ↦
    ((φ l).hasCompactSupport_normed.contDiff_convolution_left _ (φ l).contDiff_normed
      hf_int.locallyIntegrable).contDiffOn
  have hU_mv : ∀ l, HasSolidPolyMeanValueOn μ m α (U_seq l) (ball x₀ (2 * R)) := fun l ↦ by
    refine hasSolidPolyMeanValueOn_normed_convolution hmv hα1 (φ l) hf_int ?_
    intro y _ ρ _ hcb_y t ht
    have hcb_K : closedBall (y - t) ρ ⊆ K := fun z hz ↦ by
      have hzt : z + t ∈ closedBall y ρ := by
        rw [mem_closedBall] at hz ⊢; simpa [dist_eq_norm, sub_eq_add_neg, add_assoc] using hz
      have hzt_ball : z + t ∈ ball x₀ (2 * R) := hcb_y hzt
      rw [mem_ball] at hzt_ball; rw [mem_closedBall_zero_iff] at ht; rw [mem_closedBall]
      have hdist : dist z (z + t) ≤ R := by simpa [dist_eq_norm] using ht.trans (hφR l)
      linarith [dist_triangle z (z + t) x₀]
    exact ⟨hcb_K.trans ((closedBall_subset_closedBall (by linarith)).trans h4R),
      fun z hz ↦ indicator_of_mem (hcb_K hz) u⟩
  have hU_poly : ∀ l, PolyharmonicOnNhd (m + 1) (U_seq l) (ball x₀ (2 * R)) := fun l ↦
    polyharmonicOnNhd_of_contDiffOn_hasSolidPolyMeanValueOn isOpen_ball (hU_smooth l)
      hα hα0 hα1 (hU_mv l)
  have hunif_R : TendstoUniformlyOn U_seq u atTop (ball x₀ R) := by
    have h_ind := ContDiffBump.tendstoUniformlyOn_convolution_indicator_ball (μ := μ)
      (by positivity : 0 < 2 * R) (hu.mono ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))).trans h4R))
      (ContDiffBump.tendsto_rOut_shrinking hR)
    have hhalf : 2 * R / 2 = R := by ring
    rw [hhalf] at h_ind
    refine (h_ind.congr_right fun y hy ↦ indicator_of_mem
      (ball_subset_ball (by linarith) hy) u).congr ?_
    filter_upwards with l y hy
    rw [← convolution_flip]
    simp only [U_seq, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      ContinuousLinearMap.flip_apply]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ ball (0 : E) (φ l).rOut
    · have hyt_2R : y - t ∈ ball x₀ (2 * R) := by
        rw [mem_ball] at hy ⊢; rw [mem_ball_zero_iff] at ht
        have h1 : dist (y - t) y < R := by simpa [dist_eq_norm] using ht.trans_le (hφR l)
        linarith [dist_triangle (y - t) y x₀]
      have hyt_K : y - t ∈ K := ball_subset_closedBall (ball_subset_ball (by linarith) hyt_2R)
      dsimp only [φ]
      rw [indicator_of_mem hyt_2R, show f = K.indicator u from rfl, indicator_of_mem hyt_K]
    · have h0 : (φ l).normed μ t = 0 := Function.notMem_support.mp <| by
        rwa [(φ l).support_normed_eq]
      simp [φ, h0]
  have hloc_R := hunif_R.tendstoLocallyUniformlyOn
  have hU_smooth_R : ∀ l, ContDiffOn ℝ ∞ (U_seq l) (ball x₀ R) := fun l ↦
    (hU_smooth l).mono (ball_subset_ball (by linarith))
  have hU_mv_R : ∀ l, HasSolidPolyMeanValueOn μ m α (U_seq l) (ball x₀ R) := fun l ↦
    (hU_mv l).mono (ball_subset_ball (by linarith))
  have hu_cd_R : ContDiffOn ℝ (2 * (m + 1) : ℕ) u (ball x₀ R) :=
    (contDiffOn_and_tendstoLocallyUniformlyOn_fderiv_of_hasSolidPolyMeanValueOn (μ := μ)
      (2 * (m + 1)) isOpen_ball hα hα0 hα1 hU_smooth_R hU_mv_R hloc_R).1
  have hlap_lim := tendstoLocallyUniformlyOn_iteratedLaplacian_of_hasSolidPolyMeanValueOn (μ := μ)
    (m + 1) isOpen_ball hα hα0 hα1 hU_smooth_R hU_mv_R hloc_R
  have hlap_zero : ∀ y ∈ ball x₀ R, iteratedLaplacian (m + 1) u y = 0 := fun y hy ↦ by
    have hzero_seq : ∀ l, iteratedLaplacian (m + 1) (U_seq l) y = 0 := fun l ↦
      (hU_poly l).iteratedLaplacian_eq_zero (ball_subset_ball (by linarith) hy)
    exact tendsto_nhds_unique (hlap_lim.tendsto_at hy) (by simp [hzero_seq])
  exact ⟨hu_cd_R.contDiffAt (ball_mem_nhds x₀ hR),
    eventually_of_mem (ball_mem_nhds x₀ hR) hlap_zero⟩

/-- **Complete solid mean-value characterization of `(m + 1)`-polyharmonic functions.** -/
theorem polyharmonicOnNhd_iff_solidMeanValue {m : ℕ} {u : E → ℝ} {D : Set E}
    (hD : IsOpen D) (hint : IntegrableOn u D μ) (huc : ContinuousOn u D) :
    PolyharmonicOnNhd (m + 1) u D ↔
      ∀ x₀ ∈ D, ∀ r > 0, ball x₀ r ⊆ D →
        ∀ α : Fin (m + 1) → ℝ, StrictMono α → (∀ k, 0 < α k) → (∀ k, α k ≤ 1) →
          u x₀ = ∑ k : Fin (m + 1), (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight α k *
            ⨍ y in ball x₀ (α k * r), u y ∂μ := by
  refine ⟨fun hu x₀ _ r hr hball α hα hα0 hα1 ↦
    hu.eq_sum_setAverage_ball_of_integrableOn hint hr hball hα hα0 hα1, fun h ↦ ?_⟩
  let α₀ : Fin (m + 1) → ℝ := geomRadiusSeq m (1 / 2)
  have hα₀_mono : StrictMono α₀ := strictMono_geomRadiusSeq (by norm_num) (by norm_num)
  have hα₀_pos : ∀ k, 0 < α₀ k := geomRadiusSeq_pos (by norm_num)
  have hα₀_le : ∀ k, α₀ k ≤ 1 := fun k ↦ by
    dsimp only [α₀]; rw [geomRadiusSeq_def]; exact pow_le_one₀ (by norm_num) (by norm_num)
  refine polyharmonicOnNhd_of_continuousOn_hasSolidPolyMeanValueOn (μ := μ) hD huc
    hα₀_mono hα₀_pos hα₀_le fun x₀ hx₀ r hr hcb ↦ ?_
  exact h x₀ hx₀ r hr (ball_subset_closedBall.trans hcb) α₀ hα₀_mono hα₀_pos hα₀_le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma sum_fin2_polyMeanValueWeight_setAverage_ball {u : E → ℝ} {x₀ : E} {r a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    (∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * polyMeanValueWeight ![a, 1] k *
        ⨍ y in ball x₀ (![a, 1] k * r), u y ∂μ) =
      (1 - a ^ 2)⁻¹ * ⨍ y in ball x₀ (a * r), u y ∂μ -
        (a ^ 2 / (1 - a ^ 2)) * ⨍ y in ball x₀ r, u y ∂μ := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, polyMeanValueWeight_fin2_zero ha0 ha1,
    polyMeanValueWeight_fin2_one ha0 ha1, one_div]; ring

/-- **Biharmonic solid mean-value characterization.** -/
theorem biharmonicOnNhd_iff_solidMeanValue {u : E → ℝ} {D : Set E}
    (hD : IsOpen D) (hint : IntegrableOn u D μ) (huc : ContinuousOn u D) :
    PolyharmonicOnNhd 2 u D ↔
      ∀ x₀ ∈ D, ∀ r > 0, ball x₀ r ⊆ D →
        ∀ a ∈ Ioo (0 : ℝ) 1,
          u x₀ = (1 - a ^ 2)⁻¹ * ⨍ y in ball x₀ (a * r), u y ∂μ -
            (a ^ 2 / (1 - a ^ 2)) * ⨍ y in ball x₀ r, u y ∂μ := by
  refine ⟨fun hu x₀ _ r hr hball a ha ↦ ?_, fun h ↦ ?_⟩
  · have hmono : StrictMono ![a, 1] := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ha.2]
    have hpos : ∀ k : Fin 2, 0 < ![a, 1] k := by
      intro k; fin_cases k
      · exact ha.1
      · norm_num
    have hle : ∀ k : Fin 2, ![a, 1] k ≤ 1 := by
      intro k; fin_cases k
      · exact ha.2.le
      · norm_num
    rw [← sum_fin2_polyMeanValueWeight_setAverage_ball ha.1 ha.2]
    exact hu.eq_sum_setAverage_ball_of_integrableOn hint hr hball hmono hpos hle
  · let α₀ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1]
    have hmono : StrictMono α₀ := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      norm_num [α₀]
    have hpos : ∀ k : Fin 2, 0 < α₀ k := by intro k; fin_cases k <;> norm_num [α₀]
    have hle : ∀ k : Fin 2, α₀ k ≤ 1 := by intro k; fin_cases k <;> norm_num [α₀]
    refine polyharmonicOnNhd_of_continuousOn_hasSolidPolyMeanValueOn (μ := μ) hD huc
      hmono hpos hle fun x₀ hx₀ r hr hcb ↦ ?_
    simpa only [α₀, sum_fin2_polyMeanValueWeight_setAverage_ball (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] using
      h x₀ hx₀ r hr (ball_subset_closedBall.trans hcb) (1 / 2) ⟨by norm_num, by norm_num⟩

/-- **Biharmonic solid mean-value characterization (pulled-back form over `ball 0 r`).** -/
theorem biharmonicOnNhd_iff_solidMeanValue_ball_zero {u : E → ℝ} {D : Set E}
    (hD : IsOpen D) (hint : IntegrableOn u D μ) (huc : ContinuousOn u D) :
    PolyharmonicOnNhd 2 u D ↔
      ∀ x₀ ∈ D, ∀ r > 0, ball x₀ r ⊆ D →
        ∀ a ∈ Ioo (0 : ℝ) 1,
          u x₀ = (1 - a ^ 2)⁻¹ * ⨍ z in ball (0 : E) r, u (x₀ + a • z) ∂μ -
            (a ^ 2 / (1 - a ^ 2)) * ⨍ z in ball (0 : E) r, u (x₀ + z) ∂μ := by
  rw [biharmonicOnNhd_iff_solidMeanValue hD hint huc]
  refine forall₅_congr fun x₀ _ r hr _ ↦ forall₂_congr fun a ha ↦ ?_
  have h1 := setAverage_ball_mul_eq_setAverage_ball_zero (μ := μ) (u := u) (x₀ := x₀)
    (mem_Ioo.mp ha).1 hr
  have h2 := setAverage_ball_mul_eq_setAverage_ball_zero (μ := μ) (u := u) (x₀ := x₀) one_pos hr
  simp only [one_mul, one_smul] at h2; rw [h1, h2]

end ConverseAndMain

/-! ## Non-Vacuity Witnesses on `ℝ²` -/

section Witnesses

/-- Positive nontrivial witness on `ℝ²`: `x ↦ ‖x‖ ^ 2` satisfies the biharmonic solid mean-value
property globally. -/
theorem hasSolidPolyMeanValueOn_norm_sq_fin2 {α : Fin 2 → ℝ}
    (hα : StrictMono α) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k ≤ 1) :
    HasSolidPolyMeanValueOn (volume : Measure (EuclideanSpace ℝ (Fin 2))) 1 α
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) Set.univ :=
  fun x₀ _ r hr _ ↦
    (polyharmonicOnNhd_two_norm_sq.mono (subset_univ (closedBall x₀ r))).eq_sum_setAverage_ball
      hr hα hα0 hα1

/-- Negative nontrivial witness on `ℝ²`: `x ↦ ‖x‖ ^ 4` fails the biharmonic solid mean-value
formula on `ball 0 1`. -/
theorem not_biharmonic_solidMeanValue_norm_pow_four_fin2 :
    ¬ (∀ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ∀ r > 0,
        ball x₀ r ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        ∀ a ∈ Ioo (0 : ℝ) 1,
          (‖x₀‖ ^ 4 : ℝ) =
            (1 - a ^ 2)⁻¹ *
              (⨍ y in ball x₀ (a * r), ‖y‖ ^ 4 ∂(volume : Measure (EuclideanSpace ℝ (Fin 2)))) -
            (a ^ 2 / (1 - a ^ 2)) *
              (⨍ y in ball x₀ r, ‖y‖ ^ 4 ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))))) := by
  intro h
  set E₂ := EuclideanSpace ℝ (Fin 2)
  have hcont : ContinuousOn (fun x : E₂ ↦ ‖x‖ ^ 4) (ball 0 1) :=
    (continuous_norm.pow 4).continuousOn
  have hint : IntegrableOn (fun x : E₂ ↦ ‖x‖ ^ 4) (ball 0 1) volume :=
    ((continuous_norm.pow 4).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E₂) 1)).mono_set ball_subset_closedBall
  have hbiharm : PolyharmonicOnNhd 2 (fun x : E₂ ↦ ‖x‖ ^ 4) (ball 0 1) :=
    (biharmonicOnNhd_iff_solidMeanValue (μ := volume) isOpen_ball hint hcont).mpr h
  have hat0 : PolyharmonicAt 2 (fun x : E₂ ↦ ‖x‖ ^ 4) 0 := hbiharm 0 (mem_ball_self one_pos)
  exact not_polyharmonicAt_two_norm_sq_sq_zero hat0

end Witnesses

end InnerProductSpace
