module

public import PaperLib.Analysis.ScatteringDispersionEstimates.RetardedStrichartz

import PaperLib.Analysis.ScatteringDispersionEstimates.TopMixedDuality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.PDE.Schrodinger.Dispersive
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Endpoint Strichartz Estimates at $r = \infty$ and Rescaled Schrödinger Evolutions

Establishes direct homogeneous, full-time two-pair $T_{q_1, \infty} T_{q_2, r_2}^*$, and
forward/oriented retarded inhomogeneous Strichartz estimates at the spatial endpoint
$r_1 = \infty$ ($2 < q_1 < \infty$), together with multi-dimensional rescaled free Schrödinger
specializations $t \mapsto S(\gamma (t - t_0)) f$ and
$t \mapsto \int_{t_0}^t S(\gamma (t - s)) F(s)\, \mathrm{d}s$ ($\gamma \ne 0$) and the
one-dimensional $(4, \infty)$ non-vacuity witness, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `DispersiveStrichartz.exists_eLpNorm_mixed_apply_top_le`: direct homogeneous Strichartz
  estimate `‖t ↦ ‖U t f‖_{L^\infty(\mu)}‖_{L^q(\mathbb{R})} \le C ‖f‖_2` for `2 < q < ∞` and
  `σ`-admissible `(q, ∞)`.
* `DispersiveStrichartz.exists_eLpNorm_mixed_apply_integral_adjoint_top_le`: full-time two-pair
  `T_{q₁, ∞} T_{q₂, r₂}^*` bound for `2 < q₁ < ∞` and `2 < q₂ < ∞`.
* `DispersiveStrichartz.exists_eLpNorm_mixed_retarded_top_le`: abstract forward retarded
  Strichartz estimate on `I ∩ Iio t` at spatial endpoint `r₁ = ∞` (`2 < q₁ < ∞`, `2 < q₂ ≤ ∞`).
* `DispersiveStrichartz.exists_eLpNorm_mixed_retarded_intervalIntegral_top_le`: abstract oriented
  retarded Duhamel Strichartz estimate on measurable order-connected `I ⊆ ℝ` containing `t₀` at
  `r₁ = ∞` (`2 < q₁ < ∞`, `2 < q₂ ≤ ∞`).
* `DispersiveStrichartz.exists_eLpNorm_mixed_schrodingerPropagator_mul_top_le_of_admissible`:
  homogeneous `L^q_t L^∞_x` Strichartz estimate for rescaled Schrödinger evolutions
  `t ↦ S(γ (t - t₀)) f` (`γ ≠ 0`, `2 < q`).
* `exists_eLpNorm_mixed_retarded_schrodingerPropagator_mul_top_le_of_admissible`: two-pair
  retarded Duhamel Strichartz estimate with `L^∞_x` output for
  `t ↦ ∫ s in t₀..t, S(γ (t - s)) F(s)` (`γ ≠ 0`).
* `DispersiveStrichartz.schrodingerPropagator_strichartz_top_nonvacuous_witness`: non-vacuity
  witness on `ℝ` at the `(4, ∞)` Schrödinger Strichartz pair using the indicator of `(0, 1)`.
-/

public section

namespace DispersiveStrichartz

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal NNReal InnerProductSpace InnerProduct Topology

/-! ### Abstract homogeneous, full-time, and retarded Strichartz estimates at `r = ∞` -/

section AbstractStrichartzTop

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

private theorem enorm_normed_mul_le {E : Type*} [NormedAddCommGroup E] {x y : E} {M : ℝ≥0}
    (h : ‖x‖ ≤ (M : ℝ) * ‖y‖) : ‖x‖ₑ ≤ (M : ℝ≥0∞) * ‖y‖ₑ := by
  have hnn : ‖x‖₊ ≤ M * ‖y‖₊ := by exact_mod_cast h
  simpa only [eNorm_eq_nnNorm, ENNReal.coe_mul] using ENNReal.coe_le_coe.2 hnn

private theorem continuous_setIntegral_inter_Iio_top {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} {g : ℝ → E} (hg : IntegrableOn g I volume) :
    Continuous fun t : ℝ ↦ ∫ s in I ∩ Iio t, g s := by
  refine continuous_iff_continuousAt.2 fun t₀ ↦ ?_
  have hrew (S : Set ℝ) (hS : MeasurableSet S) :
      ∫ s in I ∩ S, g s = ∫ s in I, S.indicator g s := by
    rw [integral_indicator hS, Measure.restrict_restrict hS, Set.inter_comm]
  rw [ContinuousAt]; simp_rw [hrew _ measurableSet_Iio]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖g s‖)
    (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Iio)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun s ↦ by by_cases hs : s ∈ Iio t <;> simp [hs])
    hg.norm ?_
  have hne_ae : ∀ᵐ s ∂(volume.restrict I), s ≠ t₀ := by
    have hvol : (volume.restrict I) {t₀} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton t₀)]
      exact measure_mono_null inter_subset_left (by simp)
    exact ae_iff.2 (by simp [hvol])
  filter_upwards [hne_ae] with s hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Ioi_mem_nhds hlt) fun t ht ↦ by
      dsimp only; rw [Set.indicator_of_mem hlt, Set.indicator_of_mem ht])
  · exact tendsto_const_nhds.congr' (Filter.Eventually.mono (Iio_mem_nhds hgt) fun t ht ↦ by
      dsimp only
      rw [Set.indicator_of_notMem (not_lt_of_gt hgt), Set.indicator_of_notMem (not_lt_of_gt ht)])

/-- **Direct mixed-norm homogeneous Strichartz estimate at `r = ∞`.** Let
`U : ℝ → L²(X, μ) →L[ℂ] L²(X, μ)` have dispersive decay of rate `σ` on a σ-finite measure space
`(X, μ)`, and let `(q, ∞)` be a non-endpoint `σ`-admissible pair (`2 < q < ∞`). Then there exists
`C : ℝ≥0` such that for every `f ∈ L²(X, μ)` with `t ↦ U t f` almost everywhere strongly
measurable, `‖t ↦ ‖U t f‖_{L^∞(μ)}‖_{L^q(ℝ)} ≤ C ‖f‖₂`. -/
theorem exists_eLpNorm_mixed_apply_top_le
    {σ : ℝ} {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU : HasDispersiveDecay μ σ M₀ M₁ U)
    (hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((U t)†) (G t)) volume)
    {q : ℝ≥0} (hq : 2 < q) (hadm : IsStrichartzAdmissible σ (q : ℝ≥0∞) ∞) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t f) volume →
      eLpNorm (fun t ↦ eLpNorm (U t f) ∞ μ) q volume ≤ C * ‖f‖ₑ := by
  have hq1 : 1 < q := one_lt_two.trans hq
  set p : ℝ≥0 := q.conjExponent
  have hpq : p.HolderConjugate q := (NNReal.HolderConjugate.conjExponent hq1).symm
  have : (1 : ℝ≥0∞).HolderConjugate ∞ := inferInstance
  obtain ⟨C, hC⟩ :=
    hU.exists_enorm_integral_inner_apply_le (p := p) (q := q) (r := ∞) (r' := 1) hq hpq hadm
  refine ⟨C, fun f hf ↦ ?_⟩
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ), ‖U t f‖ ≤ (M₁ : ℝ) * ‖f‖ :=
    ae_of_all _ fun t ↦ ((U t).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (hU.norm_le t) (norm_nonneg f))
  refine eLpNorm_mixed_top_le_of_forall_enorm_integral_inner_le (p := p) (q := q) hq1 hpq hf
    hbound fun G M T hG hGM hGsupp ↦ ?_
  have hint : Integrable (fun t ↦ ((U t)†) (G t)) volume := by
    have hdom : Integrable ((Icc (-T) T).indicator (fun _ ↦ (M₁ : ℝ) * max M 0)) volume :=
      (integrable_indicator_iff measurableSet_Icc).2
        (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) eNorm_ne_top)
    refine hdom.mono' (hU_adj_meas G hG) (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Icc (-T) T
    · rw [Set.indicator_of_mem ht]
      calc ‖((U t)†) (G t)‖ ≤ ‖(U t)†‖ * ‖G t‖ := ((U t)†).le_opNorm (G t)
        _ = ‖U t‖ * ‖G t‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ (M₁ : ℝ) * max M 0 :=
            mul_le_mul (hU.norm_le t) ((hGM t).trans (le_max_left M 0)) (norm_nonneg _)
              M₁.coe_nonneg
    · rw [Set.indicator_of_notMem ht, hGsupp t ht, map_zero, norm_zero]
  exact hC f G hG hint

/-- **Full-time two-pair `T_{q₁, ∞} T_{q₂, r₂}^*` Strichartz estimate at `r₁ = ∞`.** Under
dispersive decay of rate `σ` and any two non-endpoint `σ`-admissible pairs `(q₁, ∞)`
(`2 < q₁ < ∞`) and `(q₂, r₂)` (`2 < q₂ < ∞`, with Hölder conjugates `p₂` of `q₂` and `r₂'` of
`r₂`), `‖t ↦ ‖U t (∫ s, (U s)† (F s))‖_{L^∞}‖_{L^{q₁}} ≤ C ‖F‖_{L^{p₂} L^{r₂'}}`. -/
theorem exists_eLpNorm_mixed_apply_integral_adjoint_top_le
    {σ : ℝ} {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU : HasDispersiveDecay μ σ M₀ M₁ U)
    (hU_meas : ∀ f : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t f) volume)
    (hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((U t)†) (G t)) volume)
    {q₁ : ℝ≥0} (hq₁ : 2 < q₁) (hadm₁ : IsStrichartzAdmissible σ (q₁ : ℝ≥0∞) ∞)
    {p₂ q₂ : ℝ≥0} {r₂ r₂' : ℝ≥0∞} (hq₂ : 2 < q₂) (hpq₂ : p₂.HolderConjugate q₂)
    [r₂'.HolderConjugate r₂] (hadm₂ : IsStrichartzAdmissible σ (q₂ : ℝ≥0∞) r₂) :
    ∃ C : ℝ≥0, ∀ F : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable F volume →
      Integrable (fun s ↦ ((U s)†) (F s)) volume →
      eLpNorm (fun t ↦ eLpNorm (U t (∫ s, ((U s)†) (F s))) ∞ μ) q₁ volume ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ volume := by
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_mixed_apply_top_le hU hU_adj_meas hq₁ hadm₁
  obtain ⟨C₂, hC₂⟩ := hU.exists_enorm_integral_adjoint_le (r' := r₂') hq₂ hpq₂ hadm₂
  refine ⟨C₁ * C₂, fun F hF hUF ↦ ?_⟩
  calc eLpNorm (fun t ↦ eLpNorm (U t (∫ s, ((U s)†) (F s))) ∞ μ) q₁ volume
      ≤ C₁ * ‖∫ s, ((U s)†) (F s)‖ₑ := hC₁ _ (hU_meas _)
    _ ≤ C₁ * (C₂ * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ volume) := by
        gcongr; exact hC₂ F hF hUF
    _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ volume := by
        rw [ENNReal.coe_mul, mul_assoc]

/-- **Abstract two-pair forward retarded inhomogeneous Strichartz estimate at `r₁ = ∞`.** Let `U`
have dispersive decay of rate `σ` on a σ-finite space `(X, μ)`, let `(q₁, ∞)` be `σ`-admissible
(`2 < q₁ < ∞`), and let `(q₂, r₂)` be `σ`-admissible with `2 < q₂ ≤ ∞` and Hölder conjugates `p₂`
of `q₂` and `r₂'` of `r₂`. Then there exists `C : ℝ≥0` such that for every measurable `I ⊆ ℝ` and
every almost everywhere strongly measurable `F : ℝ → L²(X, μ)` with `s ↦ (U s)† (F s)` integrable
on `I`,
`‖t ↦ ‖U t (∫ s in I ∩ Iio t, (U s)† (F s))‖_{L^∞(μ)}‖_{L^{q₁}(I)}
  ≤ C ‖F‖_{L^{p₂}(I) L^{r₂'}(μ)}`. -/
theorem exists_eLpNorm_mixed_retarded_top_le
    {σ : ℝ} {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU : HasDispersiveDecay μ σ M₀ M₁ U)
    (hU_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t v) volume)
    (hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((U t)†) (G t)) volume)
    {q₁ : ℝ≥0∞} (hq₁ : 2 < q₁) (hadm₁ : IsStrichartzAdmissible σ q₁ ∞)
    {p₂ q₂ r₂ r₂' : ℝ≥0∞} (hq₂ : 2 < q₂) [p₂.HolderConjugate q₂] [r₂'.HolderConjugate r₂]
    (hadm₂ : IsStrichartzAdmissible σ q₂ r₂) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ), MeasurableSet I → ∀ F : ℝ → Lp ℂ 2 μ,
      AEStronglyMeasurable F volume →
      IntegrableOn (fun s ↦ ((U s)†) (F s)) I volume →
      eLpNorm (fun t ↦ eLpNorm (U t (∫ s in I ∩ Iio t, ((U s)†) (F s))) ∞ μ) q₁
          (volume.restrict I) ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
  have hq₁_top : q₁ ≠ ∞ := by
    rintro rfl
    have h2 := (isStrichartzAdmissible_top_left_iff.1 hadm₁).2
    norm_num at h2
  set q₁₀ : ℝ≥0 := q₁.toNNReal
  have hq₁_coe : (q₁₀ : ℝ≥0∞) = q₁ := ENNReal.coe_toNNReal hq₁_top
  have hq₁₀ : 2 < q₁₀ := by rw [← hq₁_coe] at hq₁; exact_mod_cast hq₁
  have hq₁_one : 1 ≤ q₁ := one_le_two.trans hq₁.le
  have hadm₁₀ : IsStrichartzAdmissible σ (q₁₀ : ℝ≥0∞) ∞ := hq₁_coe.symm ▸ hadm₁
  rcases eq_or_ne q₂ ∞ with rfl | hq₂_top
  · obtain ⟨-, rfl⟩ := isStrichartzAdmissible_top_left_iff.1 hadm₂
    have hp₂_eq : p₂ = 1 := ENNReal.HolderConjugate.unique ∞ p₂ 1
    have hr₂'_eq : r₂' = 2 := by
      have : (2 : ℝ≥0∞).HolderConjugate 2 := NNReal.HolderConjugate.two_two.coe_ennreal
      exact ENNReal.HolderConjugate.unique 2 r₂' 2
    subst hp₂_eq hr₂'_eq
    obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_mixed_apply_top_le hU hU_adj_meas hq₁₀ hadm₁₀
    have hC₁_restrict (I : Set ℝ) (v : Lp ℂ 2 μ) :
        eLpNorm (fun t ↦ eLpNorm (U t v) ∞ μ) q₁ (volume.restrict I) ≤ C₁ * ‖v‖ₑ := by
      rw [← hq₁_coe]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC₁ v (hU_meas v))
    refine ⟨C₁ * M₁, fun I _ F hF hUF ↦ ?_⟩
    refine (eLpNorm_mixed_apply_retarded_le_lintegral hq₁_one le_top hU_meas
      (hC₁_restrict I) hUF).trans ?_
    have hnorm_le (s : ℝ) : ‖((U s)†) (F s)‖ₑ ≤ (M₁ : ℝ≥0∞) * eLpNorm (F s) 2 μ := by
      rw [← Lp.eNorm_def]
      exact enorm_normed_mul_le (((((U s)†).le_opNorm (F s)).trans_eq
        (by rw [ContinuousLinearMap.adjoint.norm_map])).trans
        (mul_le_mul_of_nonneg_right (hU.norm_le s) (norm_nonneg _)))
    have hlint : ∫⁻ s in I, ‖((U s)†) (F s)‖ₑ ≤
        (M₁ : ℝ≥0∞) * eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 (volume.restrict I) :=
      (lintegral_mono hnorm_le).trans_eq (by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          eLpNorm_one_eq_lintegral_eNorm
            (hF.restrict.aemeasurable_eLpNorm_Lp .rfl 2).aestronglyMeasurable]
        simp only [eNorm_eq_self])
    calc (C₁ : ℝ≥0∞) * ∫⁻ s in I, ‖((U s)†) (F s)‖ₑ
        ≤ (C₁ : ℝ≥0∞) * ((M₁ : ℝ≥0∞) *
            eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 (volume.restrict I)) := mul_le_mul_right hlint _
      _ = ((C₁ * M₁ : ℝ≥0) : ℝ≥0∞) *
            eLpNorm (fun s ↦ eLpNorm (F s) 2 μ) 1 (volume.restrict I) := by
          rw [ENNReal.coe_mul, mul_assoc]
  · set q₂₀ : ℝ≥0 := q₂.toNNReal
    have hq₂_coe : (q₂₀ : ℝ≥0∞) = q₂ := ENNReal.coe_toNNReal hq₂_top
    have hq₂₀ : 2 < q₂₀ := by rw [← hq₂_coe] at hq₂; exact_mod_cast hq₂
    have hp₂_top : p₂ ≠ ∞ := by
      rintro rfl
      have hq₂_one := ENNReal.HolderConjugate.unique ∞ q₂ 1
      rw [hq₂_one] at hq₂; norm_num at hq₂
    set p₂₀ : ℝ≥0 := p₂.toNNReal
    have hp₂_coe : (p₂₀ : ℝ≥0∞) = p₂ := ENNReal.coe_toNNReal hp₂_top
    have hpq₂₀ : p₂₀.HolderConjugate q₂₀ := by
      rw [← ENNReal.holderConjugate_coe_iff, hp₂_coe, hq₂_coe]; infer_instance
    obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_mixed_apply_integral_adjoint_top_le hU hU_meas hU_adj_meas
      (r₂' := r₂') hq₁₀ hadm₁₀ hq₂₀ hpq₂₀ (hq₂_coe.symm ▸ hadm₂)
    have hp₂₀_lt_two : p₂₀ < 2 := by
      have hinv : (2 : ℝ)⁻¹ < (p₂₀ : ℝ)⁻¹ := by
        have h1 : (q₂₀ : ℝ)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ zero_lt_two (by exact_mod_cast hq₂₀)
        linarith [hpq₂₀.coe.inv_add_inv_eq_one]
      exact_mod_cast (inv_lt_inv₀ two_pos hpq₂₀.coe.pos).1 hinv
    have hp₂_lt_q₁ : p₂₀ < q₁₀ := hp₂₀_lt_two.trans hq₁₀
    set Kck : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-(1 / (p₂₀ : ℝ))) *
      (1 - (2 : ℝ≥0∞) ^ (-((1 / (p₂₀ : ℝ)) - 1 / (q₁₀ : ℝ))))⁻¹
    have hKck_ne_top : Kck ≠ ∞ := ENNReal.mul_ne_top
      (by
        rw [ENNReal.rpow_neg]
        exact ENNReal.inv_ne_top.2 (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne')
      (ENNReal.inv_ne_top.2 (tsub_pos_of_lt (by
        have hβ_pos : 0 < (1 / (p₂₀ : ℝ)) - 1 / (q₁₀ : ℝ) :=
          sub_pos.2 (one_div_lt_one_div_of_lt hpq₂₀.coe.pos (by exact_mod_cast hp₂_lt_q₁))
        rw [← ENNReal.rpow_zero (x := (2 : ℝ≥0∞))]
        exact ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) ENNReal.ofNat_ne_top
          (by linarith))).ne')
    refine ⟨Kck.toNNReal * C₀, fun I hI F hF hUF ↦ ?_⟩
    have hfull (A : Set ℝ) (hA : MeasurableSet A) (hA_sub : A ⊆ I) :
        eLpNorm (fun t ↦ eLpNorm (U t (∫ s in A, ((U s)†) (F s))) ∞ μ) q₁₀
            (volume.restrict I) ≤
          (C₀ : ℝ≥0∞) * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂₀ (volume.restrict A) := by
      let FA : ℝ → Lp ℂ 2 μ := A.indicator F
      have hUFA_eq : (fun s ↦ ((U s)†) (FA s)) = A.indicator (fun s ↦ ((U s)†) (F s)) := by
        ext s; by_cases hs : s ∈ A <;> simp [FA, hs]
      have heLp_FA : eLpNorm (fun s ↦ eLpNorm (FA s) r₂' μ) p₂₀ volume =
          eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂₀ (volume.restrict A) := by
        have hind :
            (fun s ↦ eLpNorm (FA s) r₂' μ) = A.indicator (fun s ↦ eLpNorm (F s) r₂' μ) := by
          funext s
          by_cases hs : s ∈ A
          · simp [FA, hs]
          · rw [Set.indicator_of_notMem hs]; dsimp only [FA]
            rw [Set.indicator_of_notMem hs, eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 μ), eLpNorm_zero]
        rw [hind, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet]
      have hint_eq : ∫ s in A, ((U s)†) (F s) = ∫ s, ((U s)†) (FA s) := by
        rw [hUFA_eq, integral_indicator hA]
      rw [hint_eq, ← heLp_FA]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (hC₀ FA (hF.indicator hA) (by
          rw [hUFA_eq, integrable_indicator_iff hA]; exact hUF.mono_set hA_sub))
    rw [← hq₁_coe, ← hp₂_coe, ENNReal.coe_mul, ENNReal.coe_toNNReal hKck_ne_top]
    exact christKiselev_retarded_le hpq₂₀.coe.lt.le hp₂_lt_q₁ le_top
      (ENNReal.HolderConjugate.ne_zero r₂' r₂) hU_meas hI hF hUF hfull

/-- **Abstract two-pair oriented retarded Duhamel Strichartz estimate at `r₁ = ∞`** on any
measurable order-connected time domain `I ⊆ ℝ` with basepoint `t₀ ∈ I`: for any `σ`-admissible
pairs `(q₁, ∞)` (`2 < q₁ < ∞`) and `(q₂, r₂)` (`2 < q₂ ≤ ∞`, Hölder conjugates `p₂, r₂'`),
`‖t ↦ ‖∫ s in t₀..t, U t ((U s)† (F s))‖_{L^∞(μ)}‖_{L^{q₁}(I)}
  ≤ C ‖F‖_{L^{p₂}(I) L^{r₂'}(μ)}`. -/
theorem exists_eLpNorm_mixed_retarded_intervalIntegral_top_le
    {σ : ℝ} {M₀ M₁ : ℝ≥0} {U : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hU : HasDispersiveDecay μ σ M₀ M₁ U)
    (hU_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ U t v) volume)
    (hU_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((U t)†) (G t)) volume)
    {q₁ : ℝ≥0∞} (hq₁ : 2 < q₁) (hadm₁ : IsStrichartzAdmissible σ q₁ ∞)
    {p₂ q₂ r₂ r₂' : ℝ≥0∞} (hq₂ : 2 < q₂) [p₂.HolderConjugate q₂] [r₂'.HolderConjugate r₂]
    (hadm₂ : IsStrichartzAdmissible σ q₂ r₂) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ), MeasurableSet I → I.OrdConnected → ∀ t₀ ∈ I,
      ∀ F : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable F volume →
      IntegrableOn (fun s ↦ ((U s)†) (F s)) I volume →
      eLpNorm (fun t ↦ eLpNorm ((∫ s in t₀..t, U t (((U s)†) (F s)) : Lp ℂ 2 μ) : X → ℂ)
          ∞ μ) q₁ (volume.restrict I) ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
  have hq₁_one : 1 ≤ q₁ := one_le_two.trans hq₁.le
  obtain ⟨Cf, hCf⟩ := exists_eLpNorm_mixed_retarded_top_le hU hU_meas hU_adj_meas hq₁ hadm₁
    (p₂ := p₂) (r₂' := r₂') hq₂ hadm₂
  let Urev : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun t ↦ U (-t)
  have hUrev : HasDispersiveDecay μ σ M₀ M₁ Urev :=
    ⟨hU.sigma_pos, fun t ↦ hU.norm_le (-t), fun s t hst g hg ↦ by
      have hsub : ‖-s - -t‖ₑ = ‖s - t‖ₑ := by rw [show -s - -t = -(s - t) by ring, eNorm_neg]
      simpa only [Urev, hsub] using hU.eLpNorm_top_le (neg_inj.ne.2 hst) g hg⟩
  have hneg_mp : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
    Measure.measurePreserving_neg volume
  have hUrev_meas : ∀ v : Lp ℂ 2 μ, AEStronglyMeasurable (fun t ↦ Urev t v) volume :=
    fun v ↦ (hU_meas v).comp_measurePreserving hneg_mp
  have hUrev_adj_meas : ∀ G : ℝ → Lp ℂ 2 μ, AEStronglyMeasurable G volume →
      AEStronglyMeasurable (fun t ↦ ((Urev t)†) (G t)) volume := fun G hG ↦ by
    simpa only [Urev, Function.comp_def, neg_neg] using
      (hU_adj_meas (fun t ↦ G (-t)) (hG.comp_measurePreserving hneg_mp)).comp_measurePreserving
        hneg_mp
  obtain ⟨Cb, hCb⟩ := exists_eLpNorm_mixed_retarded_top_le hUrev hUrev_meas hUrev_adj_meas hq₁
    hadm₁ (p₂ := p₂) (r₂' := r₂') hq₂ hadm₂
  refine ⟨Cf + Cb, fun I hI hI_ord t₀ ht₀ F hF hUF ↦ ?_⟩
  set Ipos : Set ℝ := I ∩ Ici t₀; set Ineg : Set ℝ := I ∩ Iio t₀
  have hIpos_m : MeasurableSet Ipos := hI.inter measurableSet_Ici
  have hIneg_m : MeasurableSet Ineg := hI.inter measurableSet_Iio
  have hU_pull (t : ℝ) (ht : t ∈ I) :
      ∫ s in t₀..t, U t (((U s)†) (F s)) = U t (∫ s in t₀..t, ((U s)†) (F s)) :=
    (U t).intervalIntegral_comp_comm (intervalIntegrable_iff.2
      (hUF.mono_set (uIoc_subset_uIcc.trans (hI_ord.uIcc_subset ht₀ ht))))
  have hpos_ae (t : ℝ) (ht : t ∈ Ipos) :
      ∫ s in t₀..t, ((U s)†) (F s) = ∫ s in Ipos ∩ Iio t, ((U s)†) (F s) := by
    rw [intervalIntegral.integral_of_le ht.2]
    refine setIntegral_congr_set (ae_eq_set.2
      ⟨measure_mono_null (fun s ⟨h1, h2⟩ ↦ by
          by_cases hst : s = t
          · exact hst
          · exact False.elim (h2 ⟨⟨hI_ord.out ht₀ ht.1 ⟨h1.1.le, h1.2⟩, h1.1.le⟩,
              lt_of_le_of_ne h1.2 hst⟩)) (by simp : volume ({t} : Set ℝ) = 0),
       measure_mono_null (fun s ⟨h1, h2⟩ ↦ by
          by_cases hst0 : s = t₀
          · exact hst0
          · exact False.elim (h2 ⟨lt_of_le_of_ne h1.1.2 (Ne.symm hst0), h1.2.le⟩))
         (by simp : volume ({t₀} : Set ℝ) = 0)⟩)
  set Irev : Set ℝ := (fun s : ℝ ↦ -s) ⁻¹' (I ∩ Iic t₀)
  let Frev : ℝ → Lp ℂ 2 μ := fun s ↦ F (-s)
  have hneg_emb : MeasurableEmbedding (fun s : ℝ ↦ -s) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hUFrev_int : IntegrableOn (fun s ↦ ((Urev s)†) (Frev s)) Irev volume := by
    have h1 := hUF.mono_set (inter_subset_left : I ∩ Iic t₀ ⊆ I)
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at h1
    exact hneg_emb.integrableOn_map_iff.1 h1
  have hneg_ae (t : ℝ) (ht : t ∈ Ineg) :
      ∫ s in t₀..t, ((U s)†) (F s) = -(∫ u in Irev ∩ Iio (-t), ((Urev u)†) (Frev u)) := by
    rw [intervalIntegral.integral_of_ge ht.2.le]; congr 1
    rw [show Ioc t t₀ = (I ∩ Iic t₀) ∩ Ioi t from
      Subset.antisymm (fun s hs ↦ ⟨⟨hI_ord.out ht.1 ht₀ ⟨hs.1.le, hs.2⟩, hs.2⟩, hs.1⟩)
        (fun s hs ↦ ⟨hs.2, hs.1.2⟩)]
    have hmap := hneg_emb.setIntegral_map (μ := (volume : Measure ℝ))
      (fun s ↦ ((U s)†) (F s)) ((I ∩ Iic t₀) ∩ Ioi t)
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
    have hpre : (fun s : ℝ ↦ -s) ⁻¹' ((I ∩ Iic t₀) ∩ Ioi t) = Irev ∩ Iio (-t) := by
      ext u; simp [Irev]
    rw [hmap, hpre]
  let gpos : ℝ → ℝ≥0∞ :=
    Ipos.indicator fun t ↦ eLpNorm (U t (∫ s in Ipos ∩ Iio t, ((U s)†) (F s))) ∞ μ
  let gneg : ℝ → ℝ≥0∞ :=
    Ineg.indicator fun t ↦
      eLpNorm (Urev (-t) (∫ u in Irev ∩ Iio (-t), ((Urev u)†) (Frev u))) ∞ μ
  have hg_eq (t : ℝ) (ht : t ∈ I) :
      eLpNorm ((∫ s in t₀..t, U t (((U s)†) (F s)) : Lp ℂ 2 μ) : X → ℂ) ∞ μ =
        gpos t + gneg t := by
    by_cases hle : t₀ ≤ t
    · have htpos : t ∈ Ipos := ⟨ht, hle⟩
      simp only [gpos, gneg, Set.indicator_of_mem htpos,
        Set.indicator_of_notMem (show t ∉ Ineg from fun h ↦ not_lt_of_ge hle h.2), add_zero]
      rw [hU_pull t ht, hpos_ae t htpos]
    · have htneg : t ∈ Ineg := ⟨ht, lt_of_not_ge hle⟩
      simp only [gpos, gneg, Set.indicator_of_notMem (show t ∉ Ipos from fun h ↦ hle h.2),
        Set.indicator_of_mem htneg, zero_add]
      rw [hU_pull t ht, hneg_ae t htneg, map_neg, eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg]
      simp [Urev]
  have hgpos_bound : eLpNorm gpos q₁ (volume.restrict I) ≤
      Cf * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hIpos_m.nullMeasurableSet,
      Measure.restrict_restrict hIpos_m, inter_eq_self_of_subset_left inter_subset_left]
    exact (hCf Ipos hIpos_m F hF (hUF.mono_set inter_subset_left)).trans (mul_le_mul_right
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)) _)
  have hmp_neg_restrict (S : Set ℝ) (hS : MeasurableSet S) :
      MeasurePreserving (fun t : ℝ ↦ -t)
        (volume.restrict ((fun t : ℝ ↦ -t) ⁻¹' S)) (volume.restrict S) :=
    ⟨measurable_neg, by
      have hrm := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg hS
      rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hrm; exact hrm.symm⟩
  have hgneg_bound : eLpNorm gneg q₁ (volume.restrict I) ≤
      Cb * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hIneg_m.nullMeasurableSet,
      Measure.restrict_restrict hIneg_m, inter_eq_self_of_subset_left inter_subset_left]
    have hmp_Ineg : MeasurePreserving (fun t : ℝ ↦ -t)
        (volume.restrict Ineg) (volume.restrict ((fun t : ℝ ↦ -t) ⁻¹' Ineg)) := by
      have hinv : (fun t : ℝ ↦ -t) ⁻¹' ((fun t : ℝ ↦ -t) ⁻¹' Ineg) = Ineg := by ext x; simp
      simpa only [hinv] using
        hmp_neg_restrict ((fun t : ℝ ↦ -t) ⁻¹' Ineg) (measurable_neg hIneg_m)
    have hmeas_rev : AEStronglyMeasurable
        (fun u ↦ eLpNorm (Urev u (∫ s in Irev ∩ Iio u, ((Urev s)†) (Frev s))) ∞ μ)
        (volume.restrict Irev) := by
      have hm1 : AEStronglyMeasurable
          (fun u ↦ Urev u (∫ s in Irev ∩ Iio u, ((Urev s)†) (Frev s))) (volume.restrict Irev) :=
        aestronglyMeasurable_clm_apply (fun x ↦ (hUrev_meas x).restrict)
          (continuous_setIntegral_inter_Iio_top hUFrev_int).aestronglyMeasurable
      exact (hm1.aemeasurable_eLpNorm_Lp .rfl ∞).aestronglyMeasurable
    have hsub_rev : ((fun t : ℝ ↦ -t) ⁻¹' Ineg) ⊆ Irev := fun x hx ↦ ⟨hx.1, hx.2.le⟩
    have hnorm_Frev :
        eLpNorm (fun s ↦ eLpNorm (Frev s) r₂' μ) p₂ (volume.restrict Irev) ≤
          eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
      have hFm : AEStronglyMeasurable (fun s ↦ eLpNorm (F s) r₂' μ)
          (volume.restrict (I ∩ Iic t₀)) :=
        ((hF.mono_measure Measure.restrict_le_self).aemeasurable_eLpNorm_Lp
          .rfl r₂').aestronglyMeasurable
      have hce := eLpNorm_comp_measurePreserving (p := p₂) hFm
        (hmp_neg_restrict (I ∩ Iic t₀) (hI.inter measurableSet_Iic))
      change eLpNorm ((fun s ↦ eLpNorm (F s) r₂' μ) ∘ fun s ↦ -s) p₂ (volume.restrict Irev) ≤ _
      rw [hce]; exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)
    calc eLpNorm
          (fun t ↦ eLpNorm (Urev (-t) (∫ u in Irev ∩ Iio (-t), ((Urev u)†) (Frev u))) ∞ μ)
          q₁ (volume.restrict Ineg)
        = eLpNorm (fun u ↦ eLpNorm (Urev u (∫ s in Irev ∩ Iio u, ((Urev s)†) (Frev s))) ∞ μ)
            q₁ (volume.restrict ((fun t : ℝ ↦ -t) ⁻¹' Ineg)) :=
          eLpNorm_comp_measurePreserving (p := q₁)
            (hmeas_rev.mono_measure (Measure.restrict_mono hsub_rev le_rfl)) hmp_Ineg
      _ ≤ eLpNorm (fun u ↦ eLpNorm (Urev u (∫ s in Irev ∩ Iio u, ((Urev s)†) (Frev s))) ∞ μ)
            q₁ (volume.restrict Irev) :=
          eLpNorm_mono_measure _ (Measure.restrict_mono hsub_rev le_rfl)
      _ ≤ Cb * eLpNorm (fun s ↦ eLpNorm (Frev s) r₂' μ) p₂ (volume.restrict Irev) :=
          hCb Irev (measurable_neg (hI.inter measurableSet_Iic)) Frev
            (hF.comp_measurePreserving hneg_mp) hUFrev_int
      _ ≤ Cb * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) :=
          mul_le_mul_right hnorm_Frev _
  calc eLpNorm (fun t ↦ eLpNorm ((∫ s in t₀..t, U t (((U s)†) (F s)) : Lp ℂ 2 μ) : X → ℂ) ∞ μ)
        q₁ (volume.restrict I)
      = eLpNorm (gpos + gneg) q₁ (volume.restrict I) :=
        eLpNorm_congr_ae ((ae_restrict_mem hI).mono fun t ht ↦ hg_eq t ht)
    _ ≤ eLpNorm gpos q₁ (volume.restrict I) + eLpNorm gneg q₁ (volume.restrict I) :=
        eLpNorm_add_le hq₁_one
    _ ≤ Cf * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) +
          Cb * eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) :=
        add_le_add hgpos_bound hgneg_bound
    _ = ((Cf + Cb : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun s ↦ eLpNorm (F s) r₂' μ) p₂ (volume.restrict I) := by
        rw [ENNReal.coe_add, add_mul]

end AbstractStrichartzTop

/-! ### Multi-dimensional rescaled Schrödinger Strichartz estimates at `r = ∞` -/

section RescaledSchrodingerTop

private theorem nontrivial_of_admissible_finrank_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q r : ℝ≥0∞}
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q r) :
    Nontrivial E := by
  have hpos : 0 < (Module.finrank ℝ E : ℝ) := by linarith [hadm.sigma_pos]
  exact Module.nontrivial_of_finrank_pos (by exact_mod_cast hpos)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem adjoint_schrodingerPropagator_mul_top (γ t : ℝ) :
    (schrodingerPropagator (E := E) ℂ (γ * t))† = schrodingerPropagator ℂ (-(γ * t)) := by
  rw [schrodingerPropagator_def, schrodingerPropagator_def, adjoint_phasePropagator]

private theorem schrodingerPropagator_mul_sub_apply_top (γ t s : ℝ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    schrodingerPropagator ℂ (γ * (t - s)) f =
      schrodingerPropagator ℂ (γ * t) (schrodingerPropagator ℂ (-(γ * s)) f) := by
  rw [show γ * (t - s) = γ * t + -(γ * s) by ring, schrodingerPropagator_def,
    schrodingerPropagator_def, schrodingerPropagator_def, phasePropagator_add_apply]

private theorem schrodingerPropagator_mul_adj_meas_top (γ : ℝ)
    (G : ℝ → Lp ℂ 2 (volume : Measure E)) (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (fun t ↦ ((schrodingerPropagator ℂ (γ * t))†) (G t)) volume := by
  simp_rw [adjoint_schrodingerPropagator_mul_top]
  refine aestronglyMeasurable_clm_apply (fun v ↦ ?_) hG
  exact ((continuous_phasePropagator_apply laplacianSymbol v).comp
    (continuous_const.mul continuous_id).neg).aestronglyMeasurable

/-- **Direct `L^q_t L^∞_x` homogeneous Strichartz estimate for the rescaled Schrödinger
propagator.** For any `γ ≠ 0` and any `(d / 2)`-admissible pair `(q, ∞)` with `2 < q < ∞`
(in particular `(4, ∞)` when `d = 1`), there exists `C : ℝ≥0` such that for every subset
`I ⊆ ℝ`, every initial time `t₀ : ℝ`, and every `f ∈ L²(E)`,
`‖t ↦ ‖S(γ (t - t₀)) f‖_{L^∞(E)}‖_{L^q(I)} ≤ C ‖f‖₂`. -/
theorem exists_eLpNorm_mixed_schrodingerPropagator_mul_top_le_of_admissible {γ : ℝ} (hγ : γ ≠ 0)
    {q : ℝ≥0∞} (hq : 2 < q)
    (hadm : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q ∞) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ) (t₀ : ℝ) (f : Lp ℂ 2 (volume : Measure E)),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ (γ * (t - t₀)) f) ∞ (volume : Measure E))
          q (volume.restrict I) ≤
        C * ‖f‖ₑ := by
  have := nontrivial_of_admissible_finrank_top hadm
  have hdisp := hasDispersiveDecay_schrodingerPropagator_mul (E := E) hγ
  have hq_top : q ≠ ∞ := by
    rintro rfl; have h2 := (isStrichartzAdmissible_top_left_iff.1 hadm).2; norm_num at h2
  set q₀ : ℝ≥0 := q.toNNReal
  have hq_coe : (q₀ : ℝ≥0∞) = q := ENNReal.coe_toNNReal hq_top
  have hU_meas : ∀ v : Lp ℂ 2 (volume : Measure E),
      AEStronglyMeasurable (fun t ↦ schrodingerPropagator ℂ (γ * t) v) volume := fun v ↦
    ((continuous_phasePropagator_apply laplacianSymbol v).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  obtain ⟨C, hC⟩ := exists_eLpNorm_mixed_apply_top_le hdisp
    (schrodingerPropagator_mul_adj_meas_top γ)
    (by rw [← hq_coe] at hq; exact_mod_cast hq) (hq_coe.symm ▸ hadm)
  refine ⟨C, fun I t₀ f ↦ ?_⟩
  have hrew :
      (fun t ↦ eLpNorm (schrodingerPropagator ℂ (γ * (t - t₀)) f) ∞ (volume : Measure E)) =
        fun t ↦ eLpNorm (schrodingerPropagator ℂ (γ * t)
          (schrodingerPropagator ℂ (-(γ * t₀)) f)) ∞ (volume : Measure E) := by
    funext t; rw [schrodingerPropagator_mul_sub_apply_top]
  have hnorm_eq : ‖schrodingerPropagator ℂ (-(γ * t₀)) f‖ₑ = ‖f‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, schrodingerPropagator_def, norm_phasePropagator_apply]
  rw [hrew, ← hnorm_eq, ← hq_coe]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC _ (hU_meas _))

/-- **Two-pair retarded inhomogeneous Strichartz estimate at `r₁ = ∞` for the rescaled
Schrödinger propagator.** For any `γ ≠ 0` and any two `(d / 2)`-admissible pairs `(q₁, ∞)`
(`2 < q₁ < ∞`) and `(q₂, r₂)` (`2 < q₂ ≤ ∞`, Hölder conjugates `p₂` of `q₂` and `r₂'` of `r₂`),
there exists `C : ℝ≥0` such that for every measurable order-connected time domain `I ⊆ ℝ`,
basepoint `t₀ ∈ I`, and almost everywhere strongly measurable `F : ℝ → L²(E)` with
`s ↦ S(-γ s) F(s)` integrable on `I`,
`‖t ↦ ‖∫ s in t₀..t, S(γ (t - s)) F(s)‖_{L^∞(E)}‖_{L^{q₁}(I)}
  ≤ C ‖F‖_{L^{p₂}(I) L^{r₂'}(E)}`. -/
theorem exists_eLpNorm_mixed_retarded_schrodingerPropagator_mul_top_le_of_admissible {γ : ℝ}
    (hγ : γ ≠ 0) {q₁ : ℝ≥0∞} (hq₁ : 2 < q₁)
    (hadm₁ : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q₁ ∞)
    {p₂ q₂ r₂ r₂' : ℝ≥0∞} (hq₂ : 2 < q₂) [p₂.HolderConjugate q₂] [r₂'.HolderConjugate r₂]
    (hadm₂ : IsStrichartzAdmissible ((Module.finrank ℝ E : ℝ) / 2) q₂ r₂) :
    ∃ C : ℝ≥0, ∀ (I : Set ℝ), MeasurableSet I → I.OrdConnected → ∀ t₀ ∈ I,
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F volume →
      IntegrableOn (fun s ↦ schrodingerPropagator ℂ (-(γ * s)) (F s)) I volume →
      eLpNorm (fun t ↦ eLpNorm
          ((∫ s in t₀..t, schrodingerPropagator ℂ (γ * (t - s)) (F s) :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) ∞ (volume : Measure E))
          q₁ (volume.restrict I) ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₂' (volume : Measure E)) p₂ (volume.restrict I) := by
  have := nontrivial_of_admissible_finrank_top hadm₁
  have hdisp := hasDispersiveDecay_schrodingerPropagator_mul (E := E) hγ
  have hU_meas : ∀ v : Lp ℂ 2 (volume : Measure E),
      AEStronglyMeasurable (fun t ↦ schrodingerPropagator ℂ (γ * t) v) volume := fun v ↦
    ((continuous_phasePropagator_apply laplacianSymbol v).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_mixed_retarded_intervalIntegral_top_le hdisp hU_meas
      (schrodingerPropagator_mul_adj_meas_top γ) hq₁ hadm₁ (p₂ := p₂) (r₂' := r₂') hq₂ hadm₂
  refine ⟨C, fun I hI hI_ord t₀ ht₀ F hF hSF ↦ ?_⟩
  have hSF' : IntegrableOn (fun s ↦ ((schrodingerPropagator ℂ (γ * s))†) (F s)) I volume := by
    simpa only [adjoint_schrodingerPropagator_mul_top] using hSF
  simpa only [adjoint_schrodingerPropagator_mul_top, ← schrodingerPropagator_mul_sub_apply_top]
    using hC I hI hI_ord t₀ ht₀ F hF hSF'

/-- Non-vacuity witness on `ℝ` at the spatial `L^∞` endpoint: the indicator of `(0, 1)` is a
nonzero element of `L²(ℝ)` whose free Schrödinger evolution `t ↦ S(t) f` has finite, explicitly
bounded `L⁴_t L^∞_x` mixed Strichartz norm on `ℝ` (`(4, ∞)` is `(1 / 2)`-admissible). -/
theorem schrodingerPropagator_strichartz_top_nonvacuous_witness :
    ∃ (C : ℝ≥0) (f : Lp ℂ 2 (volume : Measure ℝ)), f ≠ 0 ∧
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) ∞ (volume : Measure ℝ)) 4 volume ≤
        C * ‖f‖ₑ ∧
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) ∞ (volume : Measure ℝ)) 4 volume <
        ∞ := by
  have hadm : IsStrichartzAdmissible ((Module.finrank ℝ ℝ : ℝ) / 2) (4 : ℝ≥0∞) ∞ := by
    rw [Module.finrank_self]; simpa only [Nat.cast_one] using isStrichartzAdmissible_half_four_top
  obtain ⟨C, hC⟩ := exists_eLpNorm_mixed_schrodingerPropagator_mul_top_le_of_admissible (E := ℝ)
    (γ := 1) one_ne_zero (q := 4) (by norm_num) hadm
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hfin : volume (Ioo (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ioo]; simp
  set f : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hmeas hfin (1 : ℂ)
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hnorm : ‖f‖ₑ = 0 := by rw [h0]; simp
    rw [Lp.eNorm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
      eLpNorm_indicator_const hmeas.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top] at hnorm
    simp [Real.volume_Ioo] at hnorm
  have hle : eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) ∞ (volume : Measure ℝ))
      4 volume ≤ C * ‖f‖ₑ := by
    simpa only [Measure.restrict_univ, one_mul, sub_zero] using hC univ 0 f
  exact ⟨C, f, hf_ne, hle, hle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)⟩

end RescaledSchrodingerTop

end DispersiveStrichartz
