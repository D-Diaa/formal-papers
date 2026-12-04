module

public import PaperLib.Analysis.QuantitativeRectifiability.HeatKernelCarleson
public import PaperLib.Analysis.QuantitativeRectifiability.Basic

/-!
# Heat-Graph Parametrization and Harmonic Pullback Primitives

This module proves the Dahlberg–Kenig–Stein (DKS) boundary $L^2$ estimate for harmonic functions on
the regularized upper heat-graph domain $\Phi(x', s) = (x', (K_{(s+\varepsilon_0)^2} * A)(x') +
s + \varepsilon_0)$ over a ball $\overline{B}(x_0, 2R) \times [0, 2R]$:

1. **No-log lateral annulus lemma** (`MeasureTheory.intervalIntegral_sq_le_annulus`):
   $\int_0^{2R} f(s)^2\,ds \le 5 \int_R^{2R} f(t)^2\,dt + 8 R \int_0^{2R} \tau f'(\tau)^2\,d\tau$.
2. **Coordinate splitting volume preservation** (`MeasureTheory.volume_preserving_snocCoords`) and
   1D vertical pullback inequality (`MeasureTheory.setIntegral_pullback_vertical_le`).
3. **Heat-graph map** (`MeasureTheory.heatGraphHeight`, `MeasureTheory.heatGraphMap`) with vertical
   sandwich and derivative bounds when $L\sqrt{2n} \le 1/4$.
4. **Harmonic pullback witness and chain-rule helpers** (`MeasureTheory.IsHarmonicOn`,
   `MeasureTheory.hasDerivAt_comp_heatGraphMap_coord`,
   `MeasureTheory.hasDerivAt_comp_heatGraphMap_s`).
-/

open scoped BigOperators NNReal
open MeasureTheory Set Filter Topology

@[expose] public section

namespace MeasureTheory

/-! ## 1. Elementary No-Log Lateral Annulus Inequality -/

section LateralAnnulus

/-- Elementary no-log lateral annulus estimate via integration by parts with `1 = ∂_s s`:
$\int_0^{2R} f(s)^2\,ds \le 5 \int_R^{2R} f(t)^2\,dt + 8 R \int_0^{2R} \tau f'(\tau)^2\,d\tau$. -/
theorem intervalIntegral_sq_le_annulus {R : ℝ} (hR : 0 < R) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) (2 * R), HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (0 : ℝ) (2 * R))) :
    ∫ s in (0 : ℝ)..(2 * R), f s ^ 2 ≤
      5 * (∫ t in R..(2 * R), f t ^ 2) +
        8 * R * (∫ τ in (0 : ℝ)..(2 * R), τ * f' τ ^ 2) := by
  have h2R : (0 : ℝ) ≤ 2 * R := by linarith
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) (2 * R)) := fun t ht ↦
    (hf_deriv t ht).continuousAt.continuousWithinAt
  have hsq_cont : ContinuousOn (fun s ↦ f s ^ 2) (Icc (0 : ℝ) (2 * R)) := hf_cont.pow 2
  have hgrad_cont : ContinuousOn (fun τ ↦ τ * f' τ ^ 2) (Icc (0 : ℝ) (2 * R)) :=
    continuousOn_id.mul (hf'_cont.pow 2)
  have hstep_t : ∀ t ∈ Icc R (2 * R),
      ∫ s in (0 : ℝ)..R, f s ^ 2 ≤
        4 * R * f t ^ 2 + 8 * R * ∫ τ in (0 : ℝ)..(2 * R), τ * f' τ ^ 2 := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith [ht.1]
    have hsub_t : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) (2 * R) := Icc_subset_Icc_right ht.2
    have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun τ ↦ τ * f τ ^ 2) (f s ^ 2 + 2 * s * f s * f' s) s := by
      intro s hs
      rw [uIcc_of_le ht0] at hs
      have hd_sq : HasDerivAt (fun τ ↦ f τ ^ 2) (2 * f s * f' s) s := by
        convert (hf_deriv s (hsub_t hs)).fun_pow 2 using 1; ring
      convert (hasDerivAt_id' s).fun_mul hd_sq using 1; ring
    have h1_cont : ContinuousOn (fun s ↦ f s ^ 2) (Icc (0 : ℝ) t) := hsq_cont.mono hsub_t
    have h2_cont : ContinuousOn (fun s ↦ 2 * s * f s * f' s) (Icc (0 : ℝ) t) :=
      (((continuousOn_id.const_mul 2).mul (hf_cont.mono hsub_t)).mul (hf'_cont.mono hsub_t))
    have hi1 : IntervalIntegrable (fun s ↦ f s ^ 2) volume 0 t :=
      h1_cont.intervalIntegrable_of_Icc ht0
    have hi2 : IntervalIntegrable (fun s ↦ 2 * s * f s * f' s) volume 0 t :=
      h2_cont.intervalIntegrable_of_Icc ht0
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, zero_mul, sub_zero] at hftc
    have hamgm : ∫ s in (0 : ℝ)..t, -(2 * s * f s * f' s) ≤
        ∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * f s ^ 2 + 2 * t * (s * f' s ^ 2)) := by
      refine intervalIntegral.integral_mono_on ht0 hi2.neg
        ((hi1.const_mul (1 / 2 : ℝ)).add
          (((hgrad_cont.mono hsub_t).intervalIntegrable_of_Icc ht0).const_mul (2 * t)))
        fun s hs ↦ ?_
      have hts : 2 * s ^ 2 * f' s ^ 2 ≤ 2 * t * (s * f' s ^ 2) := by
        have h1 : 0 ≤ s * f' s ^ 2 := mul_nonneg hs.1 (sq_nonneg _)
        nlinarith [hs.2]
      nlinarith [sq_nonneg (f s + 2 * s * f' s)]
    have hi_g_t : IntervalIntegrable (fun τ ↦ τ * f' τ ^ 2) volume 0 t :=
      (hgrad_cont.mono hsub_t).intervalIntegrable_of_Icc ht0
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_add (hi1.const_mul (1 / 2 : ℝ)) (hi_g_t.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hamgm
    have hgrad_mono : ∫ τ in (0 : ℝ)..t, τ * f' τ ^ 2 ≤
        ∫ τ in (0 : ℝ)..(2 * R), τ * f' τ ^ 2 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := t) (c := 2 * R) hi_g_t
        ((hgrad_cont.mono (Icc_subset_Icc_left ht0)).intervalIntegrable_of_Icc ht.2)
      have htail : 0 ≤ ∫ τ in t..(2 * R), τ * f' τ ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun τ hτ ↦
          mul_nonneg (ht0.trans hτ.1) (sq_nonneg _)
      linarith
    have hgrad_nn : 0 ≤ ∫ τ in (0 : ℝ)..(2 * R), τ * f' τ ^ 2 :=
      intervalIntegral.integral_nonneg h2R fun τ hτ ↦ mul_nonneg hτ.1 (sq_nonneg _)
    have h0R_le_0t : ∫ s in (0 : ℝ)..R, f s ^ 2 ≤ ∫ s in (0 : ℝ)..t, f s ^ 2 := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := R) (c := t)
        ((hsq_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc hR.le)
        ((hsq_cont.mono (Icc_subset_Icc hR.le ht.2)).intervalIntegrable_of_Icc ht.1)
      have hmid : 0 ≤ ∫ s in R..t, f s ^ 2 :=
        intervalIntegral.integral_nonneg ht.1 fun s _ ↦ sq_nonneg _
      linarith
    nlinarith [sq_nonneg (f t), ht.2]
  have hR2R : R ≤ 2 * R := by linarith
  have havg := intervalIntegral.integral_mono_on hR2R
    (intervalIntegrable_const (μ := volume))
    ((((hsq_cont.mono (Icc_subset_Icc_left hR.le)).intervalIntegrable_of_Icc hR2R).const_mul
      (4 * R)).add (intervalIntegrable_const (μ := volume)))
    hstep_t
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add
      (((hsq_cont.mono (Icc_subset_Icc_left hR.le)).intervalIntegrable_of_Icc hR2R).const_mul
        (4 * R))
      (intervalIntegrable_const (μ := volume)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul] at havg
  have hsubR : 2 * R - R = R := by ring
  rw [hsubR] at havg
  have h0R : ∫ s in (0 : ℝ)..R, f s ^ 2 ≤
      4 * (∫ t in R..(2 * R), f t ^ 2) +
        8 * R * (∫ τ in (0 : ℝ)..(2 * R), τ * f' τ ^ 2) := by
    have hmul : R * (∫ s in (0 : ℝ)..R, f s ^ 2) ≤
        R * (4 * (∫ t in R..(2 * R), f t ^ 2) +
          8 * R * (∫ τ in (0 : ℝ)..(2 * R), τ * f' τ ^ 2)) :=
      havg.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul hR
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := (0 : ℝ)) (b := R) (c := 2 * R)
    ((hsq_cont.mono (Icc_subset_Icc_right hR2R)).intervalIntegrable_of_Icc hR.le)
    ((hsq_cont.mono (Icc_subset_Icc_left hR.le)).intervalIntegrable_of_Icc hR2R)
  calc ∫ s in (0 : ℝ)..(2 * R), f s ^ 2
      = (∫ s in (0 : ℝ)..R, f s ^ 2) + (∫ t in R..(2 * R), f t ^ 2) := hsplit.symm
    _ ≤ (4 * (∫ t in R..(2 * R), f t ^ 2) +
          8 * R * (∫ τ in (0 : ℝ)..(2 * R), τ * f' τ ^ 2)) +
          (∫ t in R..(2 * R), f t ^ 2) := add_le_add h0R le_rfl
    _ = 5 * (∫ t in R..(2 * R), f t ^ 2) +
          8 * R * (∫ τ in (0 : ℝ)..(2 * R), τ * f' τ ^ 2) := by ring

end LateralAnnulus

/-! ## 2. Volume Preservation of `snocCoords` and 1D Vertical Pullback -/

section SnocVolume

/-- The coordinate splitting `(u, t) ↦ u.snocCoords t` preserves Lebesgue measure. -/
theorem volume_preserving_snocCoords (n : ℕ) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1.snocCoords p.2)
      volume volume := by
  let e1 : EuclideanSpace ℝ (Fin n) × ℝ ≃ᵐ (Fin n → ℝ) × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)
  let e2 : (Fin n → ℝ) × ℝ ≃ᵐ ℝ × (Fin n → ℝ) := MeasurableEquiv.prodComm
  let e3 : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm
  let e4 : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  have h1 : MeasurePreserving e1 volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (PiLp.volume_preserving_ofLp (Fin n)).prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving e2 volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h3 : MeasurePreserving e3 volume volume :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))
      (Fin.last n)).symm _
  have h4 : MeasurePreserving e4 volume volume := volume_preserving_toLp (n + 1)
  have hcomp : MeasurePreserving (e4 ∘ e3 ∘ e2 ∘ e1) volume volume :=
    h4.comp (h3.comp (h2.comp h1))
  have heq : (e4 ∘ e3 ∘ e2 ∘ e1) =
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1.snocCoords p.2) := by
    ext ⟨u, t⟩ j
    change (Fin.last n).insertNth (α := fun _ ↦ ℝ) t (WithLp.ofLp u) j = u.snocCoords t j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · rw [EuclideanSpace.snocCoords_castSucc, ← Fin.succAbove_last]
      simp
  rwa [heq] at hcomp

/-- 1D vertical substitution + `volume_preserving_snocCoords`: for a vertical family
`(x', s) ↦ x'.snocCoords (h x' s)` with vertical derivative `α ≥ 3 / 4` landing in a measurable
set `S`, pulling back a nonnegative continuous integrable function `F` costs at most `4 / 3`. -/
theorem setIntegral_pullback_vertical_le {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R)
    {h α : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hh_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ h p.1 p.2)
      (Metric.closedBall x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R)))
    (hα_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ α p.1 p.2)
      (Metric.closedBall x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R)))
    (hh_deriv : ∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
      HasDerivAt (fun τ ↦ h x' τ) (α x' s) s)
    (hα_ge : ∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
      (3 / 4 : ℝ) ≤ α x' s)
    {U S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU_sub : ∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
      x'.snocCoords (h x' s) ∈ U)
    (hS_meas : MeasurableSet S)
    (hS_sub : ∀ x' ∈ Metric.closedBall x₀ (2 * R), ∀ s ∈ Icc (0 : ℝ) (2 * R),
      x'.snocCoords (h x' s) ∈ S)
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF_nn : ∀ w, 0 ≤ F w)
    (hF_cont : ContinuousOn F U)
    (hF_int : IntegrableOn F S) :
    ∫ s in (0 : ℝ)..(2 * R),
      ∫ x' in Metric.closedBall x₀ (2 * R), F (x'.snocCoords (h x' s)) ≤
      (4 / 3 : ℝ) * ∫ w in S, F w := by
  have h2R : (0 : ℝ) ≤ 2 * R := by linarith
  let B := Metric.closedBall x₀ (2 * R)
  let I := Icc (0 : ℝ) (2 * R)
  have hsnoc_cont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1.snocCoords p.2) :=
    (EuclideanSpace.snocCoordsLinearEquiv n).toLinearMap.continuous_of_finiteDimensional
  have hΦ_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1.snocCoords (h p.1 p.2))
      (B ×ˢ I) :=
    hsnoc_cont.comp_continuousOn (continuousOn_fst.prodMk hh_cont)
  have hFΦ_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ F (p.1.snocCoords (h p.1 p.2))) (B ×ˢ I) :=
    hF_cont.comp hΦ_cont fun p hp ↦ hU_sub p.1 hp.1 p.2 hp.2
  have hcomp_BI : IsCompact (B ×ˢ I) := (isCompact_closedBall x₀ (2 * R)).prod isCompact_Icc
  have hFΦ_int_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ F (p.1.snocCoords (h p.1 p.2)))
      ((volume.restrict B).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hFΦ_cont.integrableOn_compact hcomp_BI
  have hswap : ∫ s in (0 : ℝ)..(2 * R), ∫ x' in B, F (x'.snocCoords (h x' s)) =
      ∫ x' in B, ∫ s in (0 : ℝ)..(2 * R), F (x'.snocCoords (h x' s)) := by
    have hI_eq : ∀ g : ℝ → ℝ, ∫ s in (0 : ℝ)..(2 * R), g s = ∫ s in I, g s := fun g ↦ by
      rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc]
    rw [hI_eq]
    have h1 : ∫ s in I, ∫ x' in B, F (x'.snocCoords (h x' s)) =
        ∫ x' in B, ∫ s in I, F (x'.snocCoords (h x' s)) :=
      (integral_prod_symm _ hFΦ_int_prod).symm.trans (integral_prod _ hFΦ_int_prod)
    rw [h1]
    exact setIntegral_congr_fun measurableSet_closedBall fun x' _ ↦ (hI_eq _).symm
  rw [hswap]
  let G : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ S.indicator F (p.1.snocCoords p.2)
  have hmp := volume_preserving_snocCoords n
  have hG_int : Integrable G (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hmeas_ind : Integrable (S.indicator F) volume :=
      (integrable_indicator_iff hS_meas).mpr hF_int
    exact hmp.integrable_comp_of_integrable hmeas_ind
  have hG_int_eq : ∫ w in S, F w = ∫ x' : EuclideanSpace ℝ (Fin n), ∫ y : ℝ, G (x', y) := by
    have hemb : MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1.snocCoords p.2) :=
      (EuclideanSpace.snocCoordsLinearEquiv
        n).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    rw [← integral_indicator hS_meas, ← hmp.integral_comp hemb (S.indicator F)]
    rw [Measure.volume_eq_prod, integral_prod _ hG_int]
  have hslice_le : ∀ x' ∈ B,
      Integrable (fun y : ℝ ↦ G (x', y)) →
      ∫ s in (0 : ℝ)..(2 * R), F (x'.snocCoords (h x' s)) ≤
        (4 / 3 : ℝ) * ∫ y : ℝ, G (x', y) := by
    intro x' hx' hGy_int
    have hh_x : ContinuousOn (fun s ↦ h x' s) I :=
      hh_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hx', hs⟩
    have hα_x : ContinuousOn (fun s ↦ α x' s) I :=
      hα_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hx', hs⟩
    have hF_x : ContinuousOn (fun s ↦ F (x'.snocCoords (h x' s))) I :=
      hFΦ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hx', hs⟩
    have hh_mono : MonotoneOn (fun s ↦ h x' s) I :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 * R)) hh_x
        (fun s hs ↦
          (hh_deriv x' hx' s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hh_deriv x' hx' s (interior_subset hs)).deriv]
          linarith [hα_ge x' hx' s (interior_subset hs)])
    have hh0_le : h x' 0 ≤ h x' (2 * R) :=
      hh_mono ⟨le_rfl, h2R⟩ ⟨h2R, le_rfl⟩ h2R
    have himg : (fun s ↦ h x' s) '' I = Icc (h x' 0) (h x' (2 * R)) := by
      refine Subset.antisymm ?_ (intermediate_value_Icc h2R hh_x)
      rintro y ⟨s, hs, rfl⟩
      exact ⟨hh_mono ⟨le_rfl, h2R⟩ hs hs.1, hh_mono hs ⟨h2R, le_rfl⟩ hs.2⟩
    have hF_slice_cont : ContinuousOn (fun y : ℝ ↦ F (x'.snocCoords y))
        (uIcc (h x' 0) (h x' (2 * R))) := by
      rw [uIcc_of_le hh0_le, ← himg]
      refine hF_cont.comp (hsnoc_cont.comp_continuousOn
        (continuousOn_const.prodMk continuousOn_id)) ?_
      rintro y ⟨s, hs, rfl⟩
      exact hU_sub x' hx' s hs
    have hsub_id : ∫ s in (0 : ℝ)..(2 * R), F (x'.snocCoords (h x' s)) * α x' s =
        ∫ y in (h x' 0)..(h x' (2 * R)), F (x'.snocCoords y) := by
      have hcomp := intervalIntegral.integral_comp_mul_deriv'
        (a := (0 : ℝ)) (b := 2 * R) (f := fun s ↦ h x' s) (f' := fun s ↦ α x' s)
        (g := fun y ↦ F (x'.snocCoords y))
        (fun s hs ↦ hh_deriv x' hx' s (by rwa [uIcc_of_le h2R] at hs))
        (by rwa [uIcc_of_le h2R])
        (by
          refine hF_slice_cont.mono ?_
          rw [uIcc_of_le h2R, himg, uIcc_of_le hh0_le])
      exact hcomp
    have hpt_le : ∫ s in (0 : ℝ)..(2 * R), F (x'.snocCoords (h x' s)) ≤
        (4 / 3 : ℝ) * ∫ s in (0 : ℝ)..(2 * R), F (x'.snocCoords (h x' s)) * α x' s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on h2R
        (hF_x.intervalIntegrable_of_Icc h2R)
        (((hF_x.mul hα_x).intervalIntegrable_of_Icc h2R).const_mul (4 / 3 : ℝ))
        fun s hs ↦ ?_
      have hnn := hF_nn (x'.snocCoords (h x' s))
      have hge := hα_ge x' hx' s hs
      nlinarith
    have hy_le : ∫ y in (h x' 0)..(h x' (2 * R)), F (x'.snocCoords y) ≤
        ∫ y : ℝ, G (x', y) := by
      rw [intervalIntegral.integral_of_le hh0_le, ← integral_Icc_eq_integral_Ioc]
      have hIcc_int : IntegrableOn (fun y : ℝ ↦ F (x'.snocCoords y))
          (Icc (h x' 0) (h x' (2 * R))) := by
        rw [← uIcc_of_le hh0_le]
        exact hF_slice_cont.integrableOn_compact isCompact_uIcc
      have heq_ind : ∫ y in Icc (h x' 0) (h x' (2 * R)), F (x'.snocCoords y) =
          ∫ y in Icc (h x' 0) (h x' (2 * R)), G (x', y) := by
        refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
        have hy_img : y ∈ (fun s ↦ h x' s) '' I := himg.symm ▸ hy
        obtain ⟨s, hs, rfl⟩ := hy_img
        dsimp only [G]
        exact (Set.indicator_of_mem (hS_sub x' hx' s hs) F).symm
      rw [heq_ind]
      exact setIntegral_le_integral hGy_int (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [G]
        exact Set.indicator_nonneg (fun w _ ↦ hF_nn w) _)
    linarith
  have hLHS_int : IntegrableOn
      (fun x' ↦ ∫ s in (0 : ℝ)..(2 * R), F (x'.snocCoords (h x' s))) B := by
    have h1 := hFΦ_int_prod.integral_prod_left
    refine h1.congr (Filter.Eventually.of_forall fun x' ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le h2R, ← integral_Icc_eq_integral_Ioc]
  have hRHS_int_B : IntegrableOn (fun x' ↦ (4 / 3 : ℝ) * ∫ y : ℝ, G (x', y)) B :=
    (hG_int.integral_prod_left.const_mul (4 / 3 : ℝ)).integrableOn
  have hae_B : ∀ᵐ x' ∂(volume.restrict B),
      ∫ s in (0 : ℝ)..(2 * R), F (x'.snocCoords (h x' s)) ≤
        (4 / 3 : ℝ) * ∫ y : ℝ, G (x', y) := by
    have hG_ae : ∀ᵐ x' ∂(volume.restrict B), Integrable (fun y : ℝ ↦ G (x', y)) :=
      ae_restrict_of_ae hG_int.prod_right_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall, hG_ae] with x' hx' hGy
    exact hslice_le x' hx' hGy
  calc ∫ x' in B, ∫ s in (0 : ℝ)..(2 * R), F (x'.snocCoords (h x' s))
      ≤ ∫ x' in B, (4 / 3 : ℝ) * ∫ y : ℝ, G (x', y) :=
        integral_mono_ae hLHS_int hRHS_int_B hae_B
    _ = (4 / 3 : ℝ) * ∫ x' in B, ∫ y : ℝ, G (x', y) := integral_const_mul _ _
    _ ≤ (4 / 3 : ℝ) * ∫ x' : EuclideanSpace ℝ (Fin n), ∫ y : ℝ, G (x', y) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hG_int.integral_prod_left
            (Filter.Eventually.of_forall fun x' ↦ integral_nonneg fun y ↦
              Set.indicator_nonneg (fun w _ ↦ hF_nn w) _))
          (by norm_num)
    _ = (4 / 3 : ℝ) * ∫ w in S, F w := by rw [← hG_int_eq]

end SnocVolume

/-! ## 3. Heat-Graph Parametrization and Derivatives -/

section HeatGraphMap

/-- Height coordinate of the regularized Dahlberg–Kenig–Stein heat-graph parametrization:
$h(x', s) = (K_{(s+\varepsilon_0)^2} * A)(x') + (s + \varepsilon_0)$. -/
noncomputable def heatGraphHeight (n : ℕ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  heatConv n A x' ((s + ε₀) ^ 2) + (s + ε₀)

theorem heatGraphHeight_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    heatGraphHeight n A ε₀ x' s = heatConv n A x' ((s + ε₀) ^ 2) + (s + ε₀) := rfl

/-- Regularized Dahlberg–Kenig–Stein heat-graph map
$\Phi(x', s) = (x', (K_{(s+\varepsilon_0)^2} * A)(x') + (s + \varepsilon_0))$. -/
noncomputable def heatGraphMap (n : ℕ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (s : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  x'.snocCoords (heatGraphHeight n A ε₀ x' s)

theorem heatGraphMap_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    heatGraphMap n A ε₀ x' s = x'.snocCoords (heatGraphHeight n A ε₀ x' s) := rfl

@[simp] theorem heatGraphMap_initCoords (n : ℕ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    (heatGraphMap n A ε₀ x' s).initCoords = x' :=
  EuclideanSpace.initCoords_snocCoords x' _

@[simp] theorem heatGraphMap_last (n : ℕ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    heatGraphMap n A ε₀ x' s (Fin.last n) = heatGraphHeight n A ε₀ x' s :=
  EuclideanSpace.snocCoords_last x' _

/-- Vertical derivative $\alpha(x', s) = \partial_s h(x', s) =
2(s+\varepsilon_0)\partial_t(K_{(s+\varepsilon_0)^2}*A)(x') + 1$. -/
noncomputable def heatGraphAlpha (n : ℕ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  2 * (s + ε₀) * heatConvDt n A x' ((s + ε₀) ^ 2) + 1

theorem heatGraphAlpha_def (n : ℕ) (A : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε₀ : ℝ) (x' : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    heatGraphAlpha n A ε₀ x' s =
      2 * (s + ε₀) * heatConvDt n A x' ((s + ε₀) ^ 2) + 1 := rfl

/-- Vertical sandwich: when $L\sqrt{2n} \le 1/4$, the heat-graph height satisfies
$A(x') + \tfrac{3}{4}(s+\varepsilon_0) \le h(x', s) \le A(x') + \tfrac{5}{4}(s+\varepsilon_0)$. -/
theorem heatGraphHeight_sandwich {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ} {L ε₀ s : ℝ}
    (hL : 0 ≤ L) (hLn : L * √(2 * (n : ℝ)) ≤ 1 / 4)
    (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖)
    (hε₀ : 0 < ε₀) (hs : 0 ≤ s) (x' : EuclideanSpace ℝ (Fin n)) :
    A x' + (3 / 4 : ℝ) * (s + ε₀) ≤ heatGraphHeight n A ε₀ x' s ∧
      heatGraphHeight n A ε₀ x' s ≤ A x' + (5 / 4 : ℝ) * (s + ε₀) := by
  have hτ : 0 < s + ε₀ := by linarith
  have hsub := abs_heatConv_sub_le hL hA x' (t := (s + ε₀) ^ 2) (by positivity)
  have hsqrt : √(2 * (n : ℝ) * (s + ε₀) ^ 2) = √(2 * (n : ℝ)) * (s + ε₀) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hτ.le]
  rw [hsqrt, ← mul_assoc] at hsub
  have hbd : |heatConv n A x' ((s + ε₀) ^ 2) - A x'| ≤ (1 / 4 : ℝ) * (s + ε₀) :=
    hsub.trans (mul_le_mul_of_nonneg_right hLn hτ.le)
  rw [abs_le] at hbd
  rw [heatGraphHeight_def]
  constructor <;> linarith

/-- Vertical derivative bounds: when $L\sqrt{2n} \le 1/4$, $\alpha(x', s) \in [3/4, 5/4]$. -/
theorem heatGraphAlpha_bounds {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ} {L ε₀ s : ℝ}
    (hL : 0 ≤ L) (hLn : L * √(2 * (n : ℝ)) ≤ 1 / 4)
    (hA : ∀ x y, |A x - A y| ≤ L * ‖x - y‖)
    (hε₀ : 0 < ε₀) (hs : 0 ≤ s) (x' : EuclideanSpace ℝ (Fin n)) :
    (3 / 4 : ℝ) ≤ heatGraphAlpha n A ε₀ x' s ∧
      heatGraphAlpha n A ε₀ x' s ≤ (5 / 4 : ℝ) := by
  have hτ : 0 < s + ε₀ := by linarith
  have hbd := (abs_two_mul_heatConvDt_le_of_lipschitz hL hA x' hτ).trans hLn
  rw [abs_le] at hbd
  rw [heatGraphAlpha_def]
  constructor <;> linarith

/-- Joint continuity of `heatGraphHeight` on `ℝ^n × [0, ∞)`. -/
theorem continuousOn_heatGraphHeight {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : HasLinearGrowth A) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatGraphHeight n A ε₀ p.1 p.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  intro ⟨x, s⟩ ⟨_, hs⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hτ : 0 < s + ε₀ := by linarith [mem_Ici.mp hs]
  have ht : 0 < (s + ε₀) ^ 2 := by positivity
  have hpair : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2))
      (x, s) :=
    (continuous_fst.prodMk ((continuous_snd.add continuous_const).pow 2)).continuousAt
  have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      heatConv n A p.1 ((p.2 + ε₀) ^ 2)) (x, s) := by
    simpa only [Function.comp_def] using
      (continuousAt_heatConv hlin x ht).comp
        (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2)) hpair
  have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2 + ε₀) (x, s) :=
    (continuous_snd.add continuous_const).continuousAt
  exact h1.add h2

/-- Joint continuity of `heatGraphMap` on `ℝ^n × [0, ∞)`. -/
theorem continuousOn_heatGraphMap {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : HasLinearGrowth A) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatGraphMap n A ε₀ p.1 p.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  have hsnoc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1.snocCoords p.2) :=
    (EuclideanSpace.snocCoordsLinearEquiv n).toLinearMap.continuous_of_finiteDimensional
  exact hsnoc.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_heatGraphHeight hlin hε₀))

/-- Joint continuity of `heatGraphAlpha` on `ℝ^n × [0, ∞)`. -/
theorem continuousOn_heatGraphAlpha {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : HasLinearGrowth A) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatGraphAlpha n A ε₀ p.1 p.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  intro ⟨x, s⟩ ⟨_, hs⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hτ : 0 < s + ε₀ := by linarith [mem_Ici.mp hs]
  have ht : 0 < (s + ε₀) ^ 2 := by positivity
  have hpair : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2))
      (x, s) :=
    (continuous_fst.prodMk ((continuous_snd.add continuous_const).pow 2)).continuousAt
  have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ 2 * (p.2 + ε₀)) (x, s) :=
    ((continuous_snd.add continuous_const).const_mul 2).continuousAt
  have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      heatConvDt n A p.1 ((p.2 + ε₀) ^ 2)) (x, s) := by
    simpa only [Function.comp_def] using
      (continuousAt_heatConvDt hlin x ht).comp
        (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.1, (p.2 + ε₀) ^ 2)) hpair
  exact (h1.mul h2).add continuousAt_const

theorem hasDerivAt_heatGraphHeight_coord {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : HasLinearGrowth A) (i : Fin n) {ε₀ s : ℝ} (hτ : 0 < s + ε₀)
    (x' : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ heatGraphHeight n A ε₀ (x' + t • EuclideanSpace.single i 1) s)
      (heatConvDx n A i x' ((s + ε₀) ^ 2)) 0 := by
  have hd := hasDerivAt_heatConv_coord hlin i x' (t := (s + ε₀) ^ 2) (by positivity)
  simpa only [heatGraphHeight_def] using hd.add_const (s + ε₀)

theorem hasDerivAt_heatGraphHeight_s {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : HasLinearGrowth A) {ε₀ s : ℝ} (hτ : 0 < s + ε₀)
    (x' : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ : ℝ ↦ heatGraphHeight n A ε₀ x' τ) (heatGraphAlpha n A ε₀ x' s) s := by
  have hsq : HasDerivAt (fun τ : ℝ ↦ (τ + ε₀) ^ 2) (2 * (s + ε₀)) s := by
    convert ((hasDerivAt_id' s).add_const ε₀).fun_pow 2 using 1; ring
  have hdt := hasDerivAt_heatConv_time hlin x' (t := (s + ε₀) ^ 2) (by positivity)
  have h1 : HasDerivAt (fun τ : ℝ ↦ heatConv n A x' ((τ + ε₀) ^ 2))
      (2 * (s + ε₀) * heatConvDt n A x' ((s + ε₀) ^ 2)) s := by
    simpa only [Function.comp_def, mul_comm] using
      HasDerivAt.comp (h := fun τ : ℝ ↦ (τ + ε₀) ^ 2) s hdt hsq
  have h2 : HasDerivAt (fun τ : ℝ ↦ τ + ε₀) 1 s := (hasDerivAt_id' s).add_const ε₀
  simpa only [heatGraphHeight_def, heatGraphAlpha_def] using h1.fun_add h2

theorem hasDerivAt_heatGraphAlpha_coord {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : HasLinearGrowth A) (i : Fin n) {ε₀ s : ℝ} (hτ : 0 < s + ε₀)
    (x' : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ heatGraphAlpha n A ε₀ (x' + t • EuclideanSpace.single i 1) s)
      (2 * (s + ε₀) * heatConvDxt n A i x' ((s + ε₀) ^ 2)) 0 := by
  have hd := hasDerivAt_heatConvDt_coord hlin i x' (t := (s + ε₀) ^ 2) (by positivity)
  simpa only [heatGraphAlpha_def] using (hd.const_mul (2 * (s + ε₀))).add_const 1

theorem hasDerivAt_heatGraphAlpha_s {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : HasLinearGrowth A) {ε₀ s : ℝ} (hτ : 0 < s + ε₀)
    (x' : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun τ : ℝ ↦ heatGraphAlpha n A ε₀ x' τ)
      (2 * heatConvDt n A x' ((s + ε₀) ^ 2) +
        4 * (s + ε₀) ^ 2 * heatConvDtt n A x' ((s + ε₀) ^ 2)) s := by
  have hsq : HasDerivAt (fun τ : ℝ ↦ (τ + ε₀) ^ 2) (2 * (s + ε₀)) s := by
    convert ((hasDerivAt_id' s).add_const ε₀).fun_pow 2 using 1; ring
  have hdtt := hasDerivAt_heatConvDt_time hlin x' (t := (s + ε₀) ^ 2) (by positivity)
  have hdt_comp : HasDerivAt (fun τ : ℝ ↦ heatConvDt n A x' ((τ + ε₀) ^ 2))
      (2 * (s + ε₀) * heatConvDtt n A x' ((s + ε₀) ^ 2)) s := by
    simpa only [Function.comp_def, mul_comm] using
      HasDerivAt.comp (h := fun τ : ℝ ↦ (τ + ε₀) ^ 2) s hdtt hsq
  have hlin_s : HasDerivAt (fun τ : ℝ ↦ 2 * (τ + ε₀)) 2 s := by
    simpa [mul_one] using ((hasDerivAt_id' s).add_const ε₀).const_mul 2
  have hmul := (hlin_s.fun_mul hdt_comp).add_const 1
  have hfun : (fun τ : ℝ ↦ heatGraphAlpha n A ε₀ x' τ) =
      (fun τ : ℝ ↦ 2 * (τ + ε₀) * heatConvDt n A x' ((τ + ε₀) ^ 2) + 1) := rfl
  rw [hfun]
  have hder : 2 * heatConvDt n A x' ((s + ε₀) ^ 2) +
        4 * (s + ε₀) ^ 2 * heatConvDtt n A x' ((s + ε₀) ^ 2) =
      2 * heatConvDt n A x' ((s + ε₀) ^ 2) +
        2 * (s + ε₀) * (2 * (s + ε₀) * heatConvDtt n A x' ((s + ε₀) ^ 2)) := by ring
  rw [hder]
  exact hmul

end HeatGraphMap

/-! ## 4. Harmonic Pullback Identity and DKS Sawtooth $L^2$ Estimate -/

section HarmonicPullback

/-- Explicit $C^2$ harmonicity witness on an open set `U ⊆ ℝ^{n+1}`: first partials `Du`,
symmetric second partials `D2u`, and vanishing Laplacian `∑ m, D2u m m = 0`. -/
structure IsHarmonicOn (n : ℕ) (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (Du : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (D2u : Fin (n + 1) → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop where
  isOpen_U : IsOpen U
  u_cont : ContinuousOn u U
  Du_cont : ∀ m, ContinuousOn (Du m) U
  D2u_cont : ∀ k m, ContinuousOn (D2u k m) U
  u_deriv : ∀ w ∈ U, HasFDerivAt u
    (∑ m : Fin (n + 1), (Du m w) • (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))
    w
  Du_deriv : ∀ m, ∀ w ∈ U, HasFDerivAt (Du m)
    (∑ k : Fin (n + 1), (D2u k m w) •
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) w
  D2u_symm : ∀ k m, ∀ w ∈ U, D2u k m w = D2u m k w
  harmonic : ∀ w ∈ U, ∑ m : Fin (n + 1), D2u m m w = 0

/-- Chain rule along horizontal coordinate `i` for a differentiable function composed with
`heatGraphMap`. -/
theorem hasDerivAt_comp_heatGraphMap_coord {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : HasLinearGrowth A) (i : Fin n) {ε₀ s : ℝ} (hτ : 0 < s + ε₀)
    (x' : EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {dF : Fin (n + 1) → ℝ}
    (hF : HasFDerivAt F
      (∑ m : Fin (n + 1), dF m • (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))
      (heatGraphMap n A ε₀ x' s)) :
    HasDerivAt (fun t : ℝ ↦ F (heatGraphMap n A ε₀ (x' + t • EuclideanSpace.single i 1) s))
      (dF i.castSucc + heatConvDx n A i x' ((s + ε₀) ^ 2) * dF (Fin.last n)) 0 := by
  let Lsnoc : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.snocCoordsLinearEquiv n).toLinearMap.toContinuousLinearMap
  have h1 : HasDerivAt (fun t : ℝ ↦ x' + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x'
  have h2 := hasDerivAt_heatGraphHeight_coord hlin i hτ x'
  have hpair : HasDerivAt (fun t : ℝ ↦ (x' + t • EuclideanSpace.single i (1 : ℝ),
      heatGraphHeight n A ε₀ (x' + t • EuclideanSpace.single i (1 : ℝ)) s))
      (EuclideanSpace.single i (1 : ℝ), heatConvDx n A i x' ((s + ε₀) ^ 2)) 0 :=
    h1.prodMk h2
  have hΦ : HasDerivAt
      (fun t : ℝ ↦ heatGraphMap n A ε₀ (x' + t • EuclideanSpace.single i (1 : ℝ)) s)
      ((EuclideanSpace.single i (1 : ℝ)).snocCoords (heatConvDx n A i x' ((s + ε₀) ^ 2))) 0 := by
    simpa only [Function.comp_def, Lsnoc, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, EuclideanSpace.snocCoordsLinearEquiv_apply, heatGraphMap_def] using
      Lsnoc.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpair
  have hF' : HasFDerivAt F
      (∑ m : Fin (n + 1), dF m • (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))
      (heatGraphMap n A ε₀ (x' + (0 : ℝ) • EuclideanSpace.single i 1) s) := by
    simpa [zero_smul, add_zero] using hF
  have hcomp := hF'.comp_hasDerivAt (0 : ℝ) hΦ
  convert hcomp using 1
  · rfl
  · set v := (EuclideanSpace.single i (1 : ℝ)).snocCoords (heatConvDx n A i x' ((s + ε₀) ^ 2))
    have hclm : (∑ m : Fin (n + 1),
        dF m • (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) v =
        ∑ m : Fin (n + 1), dF m * v m := by
      change (ContinuousLinearMap.apply ℝ ℝ v)
        (∑ m : Fin (n + 1),
          dF m • (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, ContinuousLinearMap.apply_apply, smul_eq_mul]
      rfl
    rw [hclm, Fin.sum_univ_castSucc]
    simp only [v, EuclideanSpace.snocCoords_castSucc, EuclideanSpace.snocCoords_last]
    have hsum_i : ∑ j : Fin n, dF j.castSucc * (EuclideanSpace.single i (1 : ℝ)) j =
        dF i.castSucc := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum_i]; ring

/-- Chain rule along vertical coordinate `s` for a differentiable function composed with
`heatGraphMap`. -/
theorem hasDerivAt_comp_heatGraphMap_s {n : ℕ} {A : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlin : HasLinearGrowth A) {ε₀ s : ℝ} (hτ : 0 < s + ε₀)
    (x' : EuclideanSpace ℝ (Fin n))
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {dF : Fin (n + 1) → ℝ}
    (hF : HasFDerivAt F
      (∑ m : Fin (n + 1), dF m • (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ))
      (heatGraphMap n A ε₀ x' s)) :
    HasDerivAt (fun τ : ℝ ↦ F (heatGraphMap n A ε₀ x' τ))
      (heatGraphAlpha n A ε₀ x' s * dF (Fin.last n)) s := by
  let Lsnoc : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.snocCoordsLinearEquiv n).toLinearMap.toContinuousLinearMap
  have hpair : HasDerivAt (fun τ : ℝ ↦ (x', heatGraphHeight n A ε₀ x' τ))
      ((0 : EuclideanSpace ℝ (Fin n)), heatGraphAlpha n A ε₀ x' s) s :=
    (hasDerivAt_const s x').prodMk (hasDerivAt_heatGraphHeight_s hlin hτ x')
  have hΦ : HasDerivAt (fun τ : ℝ ↦ heatGraphMap n A ε₀ x' τ)
      ((0 : EuclideanSpace ℝ (Fin n)).snocCoords (heatGraphAlpha n A ε₀ x' s)) s := by
    simpa only [Function.comp_def, Lsnoc, LinearMap.coe_toContinuousLinearMap',
      LinearEquiv.coe_coe, EuclideanSpace.snocCoordsLinearEquiv_apply, heatGraphMap_def] using
      Lsnoc.hasFDerivAt.comp_hasDerivAt s hpair
  have hcomp := hF.comp_hasDerivAt s hΦ
  convert hcomp using 1
  · rfl
  · set v := (0 : EuclideanSpace ℝ (Fin n)).snocCoords (heatGraphAlpha n A ε₀ x' s)
    have hclm : (∑ m : Fin (n + 1),
        dF m • (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) v =
        ∑ m : Fin (n + 1), dF m * v m := by
      change (ContinuousLinearMap.apply ℝ ℝ v)
        (∑ m : Fin (n + 1),
          dF m • (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, ContinuousLinearMap.apply_apply, smul_eq_mul]
      rfl
    rw [hclm, Fin.sum_univ_castSucc]
    simp only [v, EuclideanSpace.snocCoords_castSucc, EuclideanSpace.snocCoords_last,
      PiLp.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    ring

/-- Helper: finite sum of `ContinuousOn` real functions is `ContinuousOn`. -/
theorem continuousOn_finset_sum' {α X : Type*} [TopologicalSpace X]
    (S : Finset α) (F : α → X → ℝ) (T : Set X)
    (hF : ∀ a ∈ S, ContinuousOn (F a) T) :
    ContinuousOn (fun x ↦ ∑ a ∈ S, F a x) T := by
  classical
  refine Finset.induction_on S ?_ ?_ hF
  · intro _; simpa using continuousOn_const
  · intro a S' ha ih hF'
    have h1 := hF' a (Finset.mem_insert_self a S')
    have h2 := ih fun b hb ↦ hF' b (Finset.mem_insert_of_mem hb)
    have hadd : ContinuousOn (fun x ↦ F a x + ∑ b ∈ S', F b x) T := ContinuousOn.add h1 h2
    simpa only [Finset.sum_insert ha] using hadd

/-- Helper: product with `radCut R (x' - x₀)` is continuous on `ℝ^n × [0, 2R]` when the factor
is continuous on `closedBall x₀ (2R) × [0, 2R]`. -/
theorem continuousOn_mul_radCut_shift {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) {F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hF : ContinuousOn F (Metric.closedBall x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R))) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ F p * radCut R (p.1 - x₀))
      (Set.univ ×ˢ Icc (0 : ℝ) (2 * R)) := by
  have hrc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ radCut R (p.1 - x₀)) :=
    (continuous_radCut R).comp (continuous_fst.sub continuous_const)
  intro ⟨x, s⟩ ⟨_, hs⟩
  by_cases hx : ‖x - x₀‖ < 2 * R
  · have hmem : (x, s) ∈ Metric.ball x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R) :=
      ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm]), hs⟩
    have hsub : Metric.ball x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R) ⊆
        Metric.closedBall x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R) :=
      Set.prod_mono Metric.ball_subset_closedBall Subset.rfl
    have hF_at : ContinuousWithinAt F (Set.univ ×ˢ Icc (0 : ℝ) (2 * R)) (x, s) := by
      have h1 := (hF.mono hsub) (x, s) hmem
      refine h1.mono_of_mem_nhdsWithin ?_
      have hopen : IsOpen (Metric.ball x₀ (2 * R) ×ˢ (Set.univ : Set ℝ)) :=
        Metric.isOpen_ball.prod isOpen_univ
      have hmem2 : (x, s) ∈ Metric.ball x₀ (2 * R) ×ˢ (Set.univ : Set ℝ) := ⟨hmem.1, trivial⟩
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem2), self_mem_nhdsWithin] with p hp1 hp2
      exact ⟨hp1.1, hp2.2⟩
    exact hF_at.mul hrc.continuousAt.continuousWithinAt
  · push Not at hx
    have hzero : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ F p * radCut R (p.1 - x₀)) =ᶠ[𝓝 (x, s)]
        fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | (3 / 2 : ℝ) * R < ‖p.1 - x₀‖} :=
        isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm
      filter_upwards [hopen.mem_nhds (by change (3 / 2 : ℝ) * R < ‖x - x₀‖; linarith)] with p hp
      rw [radCut_of_norm_ge hR (le_of_lt hp), mul_zero]
    exact (continuousAt_const.congr hzero.symm).continuousWithinAt

/-- Vanishing of `radCutPartial R i y` when `(3 / 2) * R < ‖y‖`, proved via `HasDerivAt.unique`. -/
theorem radCutPartial_of_norm_gt {n : ℕ} {R : ℝ} (hR : 0 < R) (i : Fin n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : (3 / 2 : ℝ) * R < ‖y‖) :
    radCutPartial R i y = 0 := by
  have hd1 := hasDerivAt_radCut_coord (R := R) y i
  have hδ : 0 < ‖y‖ - (3 / 2 : ℝ) * R := sub_pos.mpr hy
  have hd2 : HasDerivAt (fun h : ℝ ↦ radCut R (y + h • EuclideanSpace.single i (1 : ℝ))) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have htri : ‖y‖ - |h| ≤ ‖y + h • EuclideanSpace.single i (1 : ℝ)‖ := by
      have h1 := norm_sub_norm_le y (-(h • EuclideanSpace.single i (1 : ℝ)))
      rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs, norm_single_one, mul_one] at h1
      exact h1
    exact radCut_of_norm_ge hR (by linarith)
  exact hd1.unique hd2

/-- Helper: product with `radCutPartial R i (x' - x₀)` is continuous on `ℝ^n × [0, 2R]` when
the factor is continuous on `closedBall x₀ (2R) × [0, 2R]`. -/
theorem continuousOn_mul_radCutPartial_shift {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (i : Fin n) {F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hF : ContinuousOn F (Metric.closedBall x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R))) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ F p * radCutPartial R i (p.1 - x₀))
      (Set.univ ×ˢ Icc (0 : ℝ) (2 * R)) := by
  have hrc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ radCutPartial R i (p.1 - x₀)) :=
    (continuous_radCutPartial R i).comp (continuous_fst.sub continuous_const)
  intro ⟨x, s⟩ ⟨_, hs⟩
  by_cases hx : ‖x - x₀‖ < 2 * R
  · have hmem : (x, s) ∈ Metric.ball x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R) :=
      ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm]), hs⟩
    have hsub : Metric.ball x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R) ⊆
        Metric.closedBall x₀ (2 * R) ×ˢ Icc (0 : ℝ) (2 * R) :=
      Set.prod_mono Metric.ball_subset_closedBall Subset.rfl
    have hF_at : ContinuousWithinAt F (Set.univ ×ˢ Icc (0 : ℝ) (2 * R)) (x, s) := by
      have h1 := (hF.mono hsub) (x, s) hmem
      refine h1.mono_of_mem_nhdsWithin ?_
      have hopen : IsOpen (Metric.ball x₀ (2 * R) ×ˢ (Set.univ : Set ℝ)) :=
        Metric.isOpen_ball.prod isOpen_univ
      have hmem2 : (x, s) ∈ Metric.ball x₀ (2 * R) ×ˢ (Set.univ : Set ℝ) := ⟨hmem.1, trivial⟩
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem2), self_mem_nhdsWithin] with p hp1 hp2
      exact ⟨hp1.1, hp2.2⟩
    exact hF_at.mul hrc.continuousAt.continuousWithinAt
  · push Not at hx
    have hzero : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ F p * radCutPartial R i (p.1 - x₀)) =ᶠ[
        𝓝 (x, s)] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {p : EuclideanSpace ℝ (Fin n) × ℝ | (3 / 2 : ℝ) * R < ‖p.1 - x₀‖} :=
        isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm
      filter_upwards [hopen.mem_nhds (by change (3 / 2 : ℝ) * R < ‖x - x₀‖; linarith)] with p hp
      rw [radCutPartial_of_norm_gt hR i hp, mul_zero]
    exact (continuousAt_const.congr hzero.symm).continuousWithinAt

end HarmonicPullback

end MeasureTheory
