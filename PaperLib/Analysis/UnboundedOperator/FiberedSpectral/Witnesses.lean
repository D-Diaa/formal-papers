/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.FiberedSpectral.Operator
public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Concrete Non-Vacuity Witnesses and Sharpness Counterexamples for Fibered Spectral Theory

This module provides non-degenerate, genuinely unbounded infinite-dimensional witnesses and
hypothesis-sharpness counterexamples for `MeasureTheory.fiberedOp`,
`MeasureTheory.fiberedPVM`, `MeasureTheory.isSelfAdjoint_fiberedOp`,
`MeasureTheory.realSpectralPVM_fiberedOp`, `MeasureTheory.mem_spectrum_fiberedOp_iff`, and
`MeasureTheory.exists_eigenvector_fiberedOp_of_measure_pos`:

1. `MeasureTheory.exists_fiberedOp_ac_witness`: on `Lp (Lp ℂ 2 μ₀) 2 μ₀` with
   `μ₀ = volume.restrict (Set.Ioo 0 1)`, the unbounded fibered multiplication operator
   `A m := mulRealLp μ₀ (fun x ↦ x⁻¹ + m)` is genuinely unbounded (`domain ≠ ⊤`), self-adjoint,
   has purely absolutely continuous spectral PVM on `ℝ`, and has spectrum `[1, ∞)`.
2. `MeasureTheory.exists_fiberedOp_nondiagonal_eigenvalue_witness`: on
   `Lp (EuclideanSpace ℂ (Fin 2)) 2 μ₀`, the non-diagonal unbounded matrix family
   `B m := ((1 + m⁻¹)/2) • I + ((1 - m⁻¹)/2) • σ_x` produces a genuinely unbounded self-adjoint
   direct integral operator with spectrum `[1, ∞)` and a nonzero eigenvector at `1`.
3. `MeasureTheory.exists_fiberedPVM_not_isPurelyAbsolutelyContinuousOn`: constant atomic fiber
   PVMs yield a `fiberedPVM` that is not purely absolutely continuous on `ℝ`.
4. `MeasureTheory.exists_eigenvalue_measure_zero_no_fibered_eigenvector`: an eigenvalue occurring
   only on a `μ₀`-null set of fibers does not lift to an eigenvector of `fiberedOp μ₀ A`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal

namespace MeasureTheory

open TauCeti (ProjValMeasure)
open TauCeti.ProjValMeasure

section Witnesses

private lemma mem_Ioo_zero_one_pos_measure (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo a b) ≠ 0 := by
  rw [Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb), Real.volume_Ioo]
  simp [hab]

private lemma inv_not_memLp_Ioo_zero_one (m : ℝ) (hm : 0 ≤ m) :
    ¬ MemLp (fun x : ℝ ↦ ((x⁻¹ + m : ℝ) : ℂ)) 2
      ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  intro hmem
  have hsq : Integrable (fun x : ℝ ↦ ‖((x⁻¹ + m : ℝ) : ℂ)‖ ^ 2) μ₀ :=
    hmem.norm.integrable_sq
  have hlt : ∫⁻ x, ENNReal.ofReal (‖((x⁻¹ + m : ℝ) : ℂ)‖ ^ 2) ∂μ₀ < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hsq.2
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  have hgt (n : ℕ) : ((n : ℝ≥0∞) + 1) ≤
      ∫⁻ x, ENNReal.ofReal (‖((x⁻¹ + m : ℝ) : ℂ)‖ ^ 2) ∂μ₀ := by
    let S : Set ℝ := Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))
    have hSm : MeasurableSet S := measurableSet_Ioo
    have hS_sub : S ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.Ioo_subset_Ioo_right (div_le_one_of_le₀ (by linarith) (by positivity))
    have hμS : μ₀ S = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [Measure.restrict_apply hSm, inter_eq_left.mpr hS_sub, Real.volume_Ioo, sub_zero]
    calc ((n : ℝ≥0∞) + 1)
        = ENNReal.ofReal (((n : ℝ) + 1) ^ 2) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          have hcalc : ((n : ℝ) + 1) ^ 2 * (1 / ((n : ℝ) + 1)) = (n : ℝ) + 1 := by
            field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
          rw [hcalc, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
      _ = ∫⁻ _ in S, ENNReal.ofReal (((n : ℝ) + 1) ^ 2) ∂μ₀ := by
          rw [setLIntegral_const, hμS]
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (‖((x⁻¹ + m : ℝ) : ℂ)‖ ^ 2) ∂μ₀ := by
          refine setLIntegral_mono' hSm fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hx0 : 0 < x := hx.1
          have hx1 : x ≤ ((n : ℝ) + 1)⁻¹ := (one_div ((n : ℝ) + 1)) ▸ hx.2.le
          have hinv : (n : ℝ) + 1 ≤ x⁻¹ := by
            rw [le_inv_comm₀ (by positivity) hx0]; exact hx1
          have hle : (n : ℝ) + 1 ≤ ‖((x⁻¹ + m : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            linarith
          exact pow_le_pow_left₀ (by positivity) hle 2
      _ ≤ ∫⁻ x, ENNReal.ofReal (‖((x⁻¹ + m : ℝ) : ℂ)‖ ^ 2) ∂μ₀ :=
          setLIntegral_le_lintegral _ _
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hlt.ne
  have hle := hgt N
  have hlt' : ((N : ℝ≥0∞) + 1) < (N : ℝ≥0∞) := by
    calc ((N : ℝ≥0∞) + 1) ≤ ∫⁻ x, ENNReal.ofReal (‖((x⁻¹ + m : ℝ) : ℂ)‖ ^ 2) ∂μ₀ := hle
      _ < N := hN
  exact not_lt_of_ge (le_self_add : (N : ℝ≥0∞) ≤ N + 1) hlt'

private lemma norm_sq_eq_integral_norm_sq_lp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {α : Type*} [MeasurableSpace α] {ν : Measure α} (u : Lp E 2 ν) :
    ‖u‖ ^ 2 = ∫ x, ‖(u : α → E) x‖ ^ 2 ∂ν := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  have hre : (∫ x, ⟪(u : α → E) x, (u : α → E) x⟫_ℂ ∂ν) =
      ∫ x, ((‖(u : α → E) x‖ ^ 2 : ℝ) : ℂ) ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K]
    simp [Complex.ofReal_pow]
  rw [hre, integral_complex_ofReal]
  simp

private lemma neg_I_im_ne_zero_wit : (-Complex.I).im ≠ 0 := by simp

/-- Concrete infinite-dimensional witness for `fiberedOp`, `isSelfAdjoint_fiberedOp`,
`realSpectralPVM_fiberedOp`, `isPurelyAbsolutelyContinuousOn_fiberedPVM`, and
`mem_spectrum_fiberedOp_iff`:
On `Lp (Lp ℂ 2 μ₀) 2 μ₀` with `μ₀ = volume.restrict (Ioo 0 1)`, the unbounded fibered
multiplication operator `A m := mulRealLp μ₀ (fun x ↦ x⁻¹ + m)` is genuinely unbounded,
self-adjoint, has purely absolutely continuous spectral PVM on `ℝ`, and has spectrum `[1, ∞)`. -/
theorem exists_fiberedOp_ac_witness :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
    let H' := Lp ℂ 2 μ₀
    let f : ℝ → ℝ → ℝ := fun m x ↦ x⁻¹ + m
    let A : ℝ → H' →ₗ.[ℂ] H' := fun m ↦ mulRealLp μ₀ (f m)
    Nontrivial (Lp H' 2 μ₀) ∧
      (fiberedOp μ₀ A).domain ≠ ⊤ ∧
      ∃ (hFA : IsSelfAdjoint (fiberedOp μ₀ A)),
        (fiberedOp μ₀ A).spectrum = Complex.ofReal '' Set.Ici (1 : ℝ) ∧
        ((fiberedOp μ₀ A).realSpectralPVM hFA).IsPurelyAbsolutelyContinuousOn Set.univ := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  let _ : IsFiniteMeasure μ₀ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let H' := Lp ℂ 2 μ₀
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let _ : TopologicalSpace.SeparableSpace H' := by
    dsimp [H']
    have : SecondCountableTopology (Lp ℂ 2 μ₀) := MeasureTheory.Lp.SecondCountableTopology
    infer_instance
  let f : ℝ → ℝ → ℝ := fun m x ↦ x⁻¹ + m
  let A : ℝ → H' →ₗ.[ℂ] H' := fun m ↦ mulRealLp μ₀ (f m)
  have hf_meas (m : ℝ) : Measurable (f m) := measurable_inv.add measurable_const
  have hA_sa (m : ℝ) : IsSelfAdjoint (A m) :=
    isSelfAdjoint_mulRealLp μ₀ (f m) (hf_meas m).aemeasurable
  have hH'_nontriv : Nontrivial H' := by
    let u₀ : H' := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
    refine ⟨⟨u₀, 0, fun h0 ↦ ?_⟩⟩
    have hae : (fun _ : ℝ ↦ (1 : ℂ)) =ᵐ[μ₀] 0 := by
      filter_upwards [(memLp_const (1 : ℂ) (p := 2) (μ := μ₀)).coeFn_toLp,
        Lp.coeFn_zero ℂ 2 μ₀] with x h1 h2
      change (u₀ : ℝ → ℂ) x = 1 at h1
      rw [← h1, h0, h2]
    have hnull : μ₀ Set.univ = 0 := by
      simpa using ae_iff.1 hae
    exact mem_Ioo_zero_one_pos_measure 0 1 le_rfl zero_lt_one le_rfl
      (measure_mono_null (subset_univ _) hnull)
  have hLp_nontriv : Nontrivial (Lp H' 2 μ₀) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : H')
    let F₀ : Lp H' 2 μ₀ := (memLp_const v).toLp (fun _ ↦ v)
    refine ⟨⟨F₀, 0, fun h0 ↦ ?_⟩⟩
    have hae : (fun _ : ℝ ↦ v) =ᵐ[μ₀] 0 := by
      filter_upwards [(memLp_const v (p := 2) (μ := μ₀)).coeFn_toLp,
        Lp.coeFn_zero H' 2 μ₀] with m h1 h2
      change (F₀ : ℝ → H') m = v at h1
      rw [← h1, h0, h2]
    have hnull : μ₀ Set.univ = 0 := by
      have h0' := ae_iff.1 hae
      simpa [hv] using h0'
    exact mem_Ioo_zero_one_pos_measure 0 1 le_rfl zero_lt_one le_rfl
      (measure_mono_null (subset_univ _) hnull)
  have hdom_ne : (fiberedOp μ₀ A).domain ≠ ⊤ := by
    intro htop
    let c1 : H' := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
    let F1 : Lp H' 2 μ₀ := (memLp_const c1).toLp (fun _ ↦ c1)
    have hmem : F1 ∈ (fiberedOp μ₀ A).domain := by rw [htop]; trivial
    rw [mem_fiberedOp_domain_iff] at hmem
    have h1 := hmem.1
    have hc1_ae : (F1 : ℝ → H') =ᵐ[μ₀] fun _ ↦ c1 := (memLp_const c1).coeFn_toLp
    have hdom_ae : ∀ᵐ m ∂μ₀, c1 ∈ (A m).domain := by
      filter_upwards [h1, hc1_ae] with m hm hcm
      rwa [← hcm]
    have hnon : ∀ᵐ m ∂μ₀, ¬ (0 ≤ m) := by
      filter_upwards [hdom_ae] with m hm hm0
      rw [mem_mulRealLp_domain_iff] at hm
      have hm1 : MemLp (fun x ↦ (f m x : ℂ) * 1) 2 μ₀ := by
        refine hm.ae_eq ?_
        filter_upwards [(memLp_const (1 : ℂ) (p := 2) (μ := μ₀)).coeFn_toLp] with x hx
        rw [hx, mul_one]
      have hm2 : MemLp (fun x ↦ (f m x : ℂ)) 2 μ₀ := by simpa using hm1
      exact inv_not_memLp_Ioo_zero_one m hm0 hm2
    have hnull : μ₀ (Set.Ioo 0 1) = 0 := by
      refine measure_mono_null (fun m hm ↦ ?_) (ae_iff.1 hnon)
      simpa using hm.1.le
    exact mem_Ioo_zero_one_pos_measure 0 1 le_rfl zero_lt_one le_rfl hnull
  have hres_cont : ∀ (z : ℂ) (hz : z.im ≠ 0) (v : H'),
      Continuous (fun m : ℝ ↦ (A m).resolvent z v) := by
    intro z hz v
    rw [continuous_iff_seqContinuous]
    intro ms m₀ hms
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun n : ℕ ↦ ‖(A (ms n)).resolvent z v - (A m₀).resolvent z v‖ ^ 2)
        atTop (𝓝 0) := by
      have heq (n : ℕ) : ‖(A (ms n)).resolvent z v - (A m₀).resolvent z v‖ ^ 2 =
          ∫ x : ℝ, ‖((z - (f (ms n) x : ℂ))⁻¹ - (z - (f m₀ x : ℂ))⁻¹) *
            (v : ℝ → ℂ) x‖ ^ 2 ∂μ₀ := by
        rw [norm_sq_eq_integral_norm_sq_lp]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((A (ms n)).resolvent z v) ((A m₀).resolvent z v),
          resolvent_mulRealLp_apply_ae_of_im_ne_zero μ₀ (f (ms n)) (hf_meas _).aemeasurable hz v,
          resolvent_mulRealLp_apply_ae_of_im_ne_zero μ₀ (f m₀) (hf_meas _).aemeasurable hz v]
          with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, sub_mul]
      simp_rw [heq]
      have hbound : Integrable (fun x : ℝ ↦ (2 * |z.im|⁻¹) ^ 2 * ‖(v : ℝ → ℂ) x‖ ^ 2) μ₀ :=
        ((Lp.memLp v).norm.integrable_sq).const_mul _
      have hlim0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂μ₀ := by simp
      rw [hlim0]
      refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hbound
        (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · have hm1 : AEStronglyMeasurable (fun x : ℝ ↦
            (z - (f (ms n) x : ℂ))⁻¹ - (z - (f m₀ x : ℂ))⁻¹) μ₀ :=
          ((Complex.continuous_ofReal.measurable.comp
            (hf_meas (ms n))).const_sub z).inv.aestronglyMeasurable.sub
            ((Complex.continuous_ofReal.measurable.comp
              (hf_meas m₀)).const_sub z).inv.aestronglyMeasurable
        exact (hm1.mul (Lp.aestronglyMeasurable v)).norm.pow 2
      · rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        have hb (r : ℝ) : ‖(z - (r : ℂ))⁻¹‖ ≤ |z.im|⁻¹ := by
          rw [norm_inv]
          refine inv_anti₀ (abs_pos.2 hz) ?_
          simpa using Complex.abs_im_le_norm (z - (r : ℂ))
        calc ‖(z - (f (ms n) x : ℂ))⁻¹ - (z - (f m₀ x : ℂ))⁻¹‖
            ≤ ‖(z - (f (ms n) x : ℂ))⁻¹‖ + ‖(z - (f m₀ x : ℂ))⁻¹‖ := norm_sub_le _ _
          _ ≤ |z.im|⁻¹ + |z.im|⁻¹ := add_le_add (hb _) (hb _)
          _ = 2 * |z.im|⁻¹ := by ring
      · have hne : z - (f m₀ x : ℂ) ≠ 0 := fun h ↦ hz (by simpa using congrArg Complex.im h)
        have hc : ContinuousAt (fun m : ℝ ↦ (z - (f m x : ℂ))⁻¹) m₀ := by
          refine ContinuousAt.inv₀ ?_ hne
          refine continuousAt_const.sub ?_
          exact Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_const.add continuousAt_id)
        have h1 : Tendsto (fun n ↦ (z - (f (ms n) x : ℂ))⁻¹ - (z - (f m₀ x : ℂ))⁻¹)
            atTop (𝓝 0) := by
          simpa only [sub_self, Function.comp_def] using
            (hc.tendsto.comp hms).sub_const ((z - (f m₀ x : ℂ))⁻¹)
        have h2 : Tendsto (fun n ↦
            ((z - (f (ms n) x : ℂ))⁻¹ - (z - (f m₀ x : ℂ))⁻¹) * (v : ℝ → ℂ) x)
            atTop (𝓝 0) := by
          simpa using h1.mul_const ((v : ℝ → ℂ) x)
        simpa using h2.norm.pow 2
    have hnorm_tend := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hnorm_tend
  have hresI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent Complex.I v) μ₀ :=
    fun v ↦ (hres_cont Complex.I (by simp) v).aestronglyMeasurable
  have hresNegI : ∀ v : H', AEStronglyMeasurable (fun m ↦ (A m).resolvent (-Complex.I) v) μ₀ :=
    fun v ↦ (hres_cont (-Complex.I) (by simp) v).aestronglyMeasurable
  have hFA : IsSelfAdjoint (fiberedOp μ₀ A) :=
    isSelfAdjoint_fiberedOp μ₀ A (Eventually.of_forall hA_sa) hresI hresNegI
  have hP_eq (m : ℝ) : (A m).realSpectralPVM (hA_sa m) = mulRealLpPVM μ₀ (f m) (hf_meas m) := by
    symm
    exact LinearPMap.eq_realSpectralPVM_of_integral_resolvent (hA_sa m)
      (hz := neg_I_im_ne_zero_wit)
      (resolvent_mulRealLp_eq_integral_mulRealLpPVM μ₀ (f m) (hf_meas m)
        neg_I_im_ne_zero_wit).symm
  have hAC_fiber (m : ℝ) :
      ((A m).realSpectralPVM (hA_sa m)).IsPurelyAbsolutelyContinuousOn Set.univ := by
    rw [hP_eq m]
    let g_inv : ℝ → ℝ := fun t ↦ (t - m)⁻¹
    have himg : f m '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 + m) := by
      ext y; constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        have h1 : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx1
        simp only [f, mem_Ioi]; linarith
      · intro hy
        have hym : 1 < y - m := by simp only [mem_Ioi] at hy; linarith
        refine ⟨(y - m)⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hym⟩, ?_⟩
        simp [f, inv_inv]
    have hinv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, g_inv (f m x) = x := fun x _ ↦ by
      simp [g_inv, f, inv_inv]
    have hdiff : DifferentiableOn ℝ g_inv (f m '' Set.Ioo (0 : ℝ) 1) := by
      rw [himg]
      intro t ht
      have hne : t - m ≠ 0 := by simp only [mem_Ioi] at ht; linarith
      exact ((differentiableAt_id.sub (differentiableAt_const m)).inv hne).differentiableWithinAt
    have hac : μ₀.map (f m) ≪ volume :=
      map_restrict_volume_absolutelyContinuous_of_leftInverse (hf_meas m) hinv hdiff
    exact isPurelyAbsolutelyContinuousOn_mulRealLpPVM μ₀ (f m) (hf_meas m) hac Set.univ
  have hP_fib : ((fiberedOp μ₀ A).realSpectralPVM hFA).IsPurelyAbsolutelyContinuousOn Set.univ := by
    have hPmeas := aestronglyMeasurable_realSpectralPVM_proj μ₀ A hA_sa hresI hresNegI
    rw [realSpectralPVM_fiberedOp μ₀ A hA_sa hresI hresNegI hPmeas hFA]
    exact isPurelyAbsolutelyContinuousOn_fiberedPVM_univ μ₀ _ hPmeas
      (Eventually.of_forall hAC_fiber)
  have hspec_fiber (m : ℝ) : (A m).spectrum = Complex.ofReal '' Set.Ici (1 + m) := by
    have hf_cont : ContinuousOn (f m) (Set.Ioo (0 : ℝ) 1) := fun x hx ↦
      ((continuousAt_inv₀ hx.1.ne').add continuousAt_const).continuousWithinAt
    have himg : f m '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 + m) := by
      ext y; constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
        have h1 : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx1
        simp only [f, mem_Ioi]; linarith
      · intro hy
        have hym : 1 < y - m := by simp only [mem_Ioi] at hy; linarith
        refine ⟨(y - m)⁻¹, ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hym⟩, ?_⟩
        simp [f, inv_inv]
    rw [spectrum_mulRealLp_eq_ofReal_essentialRange μ₀ (f m) (hf_meas m).aemeasurable,
      essentialRange_restrict_volume_eq_closure_image isOpen_Ioo hf_cont, himg, closure_Ioi]
  have hspec_fib : (fiberedOp μ₀ A).spectrum = Complex.ofReal '' Set.Ici (1 : ℝ) := by
    ext z
    rw [mem_spectrum_fiberedOp_iff μ₀ A (Eventually.of_forall hA_sa) hresI hresNegI z]
    constructor
    · intro hpos
      have him : z.im = 0 := hFA.spectrum_subset_im_eq_zero <|
        (mem_spectrum_fiberedOp_iff μ₀ A (Eventually.of_forall hA_sa) hresI hresNegI z).2 hpos
      have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
      refine ⟨z.re, ?_, hzr⟩
      by_contra hlt
      rw [mem_Ici, not_le] at hlt
      let ε : ℝ := (1 - z.re) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hzero : μ₀ {m | ((A m).spectrum ∩ Metric.ball z ε).Nonempty} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        have hae : ∀ᵐ m ∂μ₀, m ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [ae_iff]; change μ₀ (Set.Ioo 0 1)ᶜ = 0
          rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
        filter_upwards [hae] with m hm
        rintro ⟨w, hwspec, hwball⟩
        rw [hspec_fiber m] at hwspec
        rcases hwspec with ⟨t, ht, rfl⟩
        have hd : |t - z.re| < ε := by
          rw [Metric.mem_ball, Complex.dist_eq, ← hzr, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs] at hwball
          exact hwball
        have ht1 : 1 ≤ t := by simp only [mem_Ici] at ht; linarith [hm.1]
        dsimp [ε] at hd
        linarith [(abs_lt.1 hd).2]
      exact hpos ε hε hzero
    · rintro ⟨r, hr, rfl⟩ ε hε
      let δ : ℝ := min (1 / 2 : ℝ) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_le : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hpos_meas : μ₀ (Set.Ioo 0 δ) ≠ 0 :=
        mem_Ioo_zero_one_pos_measure 0 δ le_rfl hδ_pos hδ_le
      intro hnull
      apply hpos_meas
      refine measure_mono_null (fun m hm ↦ ?_) hnull
      rw [mem_ofPred_eq, hspec_fiber m]
      by_cases hrm : 1 + m ≤ r
      · refine ⟨(r : ℂ), ⟨r, hrm, rfl⟩, ?_⟩
        simp [Metric.mem_ball, hε]
      · refine ⟨((1 + m : ℝ) : ℂ), ⟨1 + m, le_rfl, rfl⟩, ?_⟩
        have hlt : 1 + m < r + ε := by
          have hmδ : m < δ := hm.2
          have hδε : δ ≤ ε / 2 := min_le_right _ _
          linarith [show (1 : ℝ) ≤ r from hr]
        have hle : r ≤ 1 + m := le_of_not_ge hrm
        have hball : dist ((1 + m : ℝ) : ℂ) (r : ℂ) < ε := by
          rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 hle)]
          linarith
        simpa [Metric.mem_ball] using hball
  exact ⟨hLp_nontriv, hdom_ne, hFA, hspec_fib, hP_fib⟩

/-- Pauli flip `σ_x` on `EuclideanSpace ℂ (Fin 2)`. -/
def fiberedPauliX : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

/-- Coordinate formula for `fiberedPauliX`. -/
@[simp] theorem fiberedPauliX_apply (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    fiberedPauliX v i = ![v 1, v 0] i := (rfl)

private lemma clm_ext_fin2 {T₁ T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
    (h : ∀ v (i : Fin 2), T₁ v i = T₂ v i) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ h v i

/-- Self-adjointness of `fiberedPauliX`. -/
theorem isSelfAdjoint_fiberedPauliX : IsSelfAdjoint fiberedPauliX := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, fiberedPauliX,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply]
  ring

/-- Non-diagonal unbounded fibered matrix witness on `Lp (EuclideanSpace ℂ (Fin 2)) 2 μ₀`
(`μ₀ = volume.restrict (Ioo 0 1)`): `A m` acts as the self-adjoint matrix
`(1 + m⁻¹)/2 • I + (1 - m⁻¹)/2 • σ_x`, which is genuinely unbounded (`domain ≠ ⊤`),
self-adjoint, has spectrum `[1, ∞)` with spectral gap `(-∞, 1)`, and has `1` as an eigenvalue
on `(0, 1)` (lifted via `exists_eigenvector_fiberedOp_of_measure_pos`). -/
theorem exists_fiberedOp_nondiagonal_eigenvalue_witness :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
    let H' := EuclideanSpace ℂ (Fin 2)
    let B : ℝ → H' →L[ℂ] H' := fun m ↦
      (((1 + m⁻¹) / 2 : ℝ) : ℂ) • (1 : H' →L[ℂ] H') +
        (((1 - m⁻¹) / 2 : ℝ) : ℂ) • fiberedPauliX
    let A : ℝ → H' →ₗ.[ℂ] H' := fun m ↦ (B m : H' →ₗ[ℂ] H').toPMap ⊤
    Nontrivial (Lp H' 2 μ₀) ∧
      (fiberedOp μ₀ A).domain ≠ ⊤ ∧
      IsSelfAdjoint (fiberedOp μ₀ A) ∧
      (fiberedOp μ₀ A).spectrum = Complex.ofReal '' Set.Ici (1 : ℝ) ∧
      ∃ f : (fiberedOp μ₀ A).domain,
        (f : Lp H' 2 μ₀) ≠ 0 ∧ fiberedOp μ₀ A f = (1 : ℂ) • (f : Lp H' 2 μ₀) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  let _ : IsFiniteMeasure μ₀ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let B : ℝ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := fun m ↦
    (((1 + m⁻¹) / 2 : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      (((1 - m⁻¹) / 2 : ℝ) : ℂ) • fiberedPauliX
  let A : ℝ → EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    fun m ↦ (B m : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toPMap ⊤
  let Pplus : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ((1 / 2 : ℝ) : ℂ) • ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) +
      fiberedPauliX)
  let Pminus : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    ((1 / 2 : ℝ) : ℂ) • ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) -
      fiberedPauliX)
  have hPp_Pm : Pplus + Pminus = 1 := by
    refine clm_ext_fin2 fun v i ↦ ?_
    fin_cases i <;>
      simp [Pplus, Pminus, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring
  have hPp_sq : Pplus * Pplus = Pplus := by
    refine clm_ext_fin2 fun v i ↦ ?_
    fin_cases i <;>
      simp [Pplus, mul_apply_eq_comp, PiLp.add_apply, PiLp.smul_apply] <;> ring
  have hPm_sq : Pminus * Pminus = Pminus := by
    refine clm_ext_fin2 fun v i ↦ ?_
    fin_cases i <;>
      simp [Pminus, mul_apply_eq_comp, PiLp.sub_apply, PiLp.smul_apply] <;> ring
  have hPpPm : Pplus * Pminus = 0 := by
    refine clm_ext_fin2 fun v i ↦ ?_
    fin_cases i <;>
      simp [Pplus, Pminus, mul_apply_eq_comp, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;>
      ring
  have hPmPp : Pminus * Pplus = 0 := by
    refine clm_ext_fin2 fun v i ↦ ?_
    fin_cases i <;>
      simp [Pplus, Pminus, mul_apply_eq_comp, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;>
      ring
  have hB_decomp (m : ℝ) : B m = (1 : ℂ) • Pplus + ((m⁻¹ : ℝ) : ℂ) • Pminus := by
    refine clm_ext_fin2 fun v i ↦ ?_
    fin_cases i <;>
      simp [B, Pplus, Pminus, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply] <;> ring
  have hB_sa (m : ℝ) : IsSelfAdjoint (B m) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [B, add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hp : ⟪fiberedPauliX u, v⟫_ℂ = ⟪u, fiberedPauliX v⟫_ℂ :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_fiberedPauliX u v
    rw [hp]
  have hA_sa (m : ℝ) : IsSelfAdjoint (A m) :=
    LinearPMap.isSelfAdjoint_toPMap_top (hB_sa m)
  have hmul_id (a b c d : ℂ) :
      (a • Pplus + b • Pminus) * (c • Pplus + d • Pminus) =
        (a * c) • Pplus + (b * d) • Pminus := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      hPp_sq, hPm_sq, hPpPm, hPmPp, smul_zero, add_zero, zero_add]
    rw [mul_comm c a, mul_comm d b]
  have hisRes (m : ℝ) {z : ℂ} (hz1 : z ≠ 1) (hzm : z ≠ ((m⁻¹ : ℝ) : ℂ)) :
      LinearPMap.IsResolventAt (A m) z
        ((z - 1)⁻¹ • Pplus + (z - (m⁻¹ : ℂ))⁻¹ • Pminus) := by
    let R : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      (z - 1)⁻¹ • Pplus + (z - (m⁻¹ : ℂ))⁻¹ • Pminus
    have hzm' : z - (m : ℂ)⁻¹ ≠ 0 := by simpa using sub_ne_zero.2 hzm
    refine ⟨fun _ ↦ trivial, fun y ↦ ?_, fun x ↦ ?_⟩
    · change z • R y - B m (R y) = y
      have hmul : (z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - B m) * R =
          1 := by
        rw [hB_decomp m, ← hPp_Pm]
        have h1 : (z • (Pplus + Pminus) - ((1 : ℂ) • Pplus + ((m⁻¹ : ℝ) : ℂ) • Pminus)) =
            (z - 1) • Pplus + (z - (m⁻¹ : ℂ)) • Pminus := by module
        rw [h1]
        dsimp [R]
        rw [hmul_id, mul_inv_cancel₀ (sub_ne_zero.2 hz1), mul_inv_cancel₀ hzm',
          one_smul, one_smul, hPp_Pm]
      simpa [mul_apply_eq_comp, sub_apply] using
        congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T y) hmul
    · change R (z • (x : EuclideanSpace ℂ (Fin 2)) - B m (x : EuclideanSpace ℂ (Fin 2))) =
        (x : EuclideanSpace ℂ (Fin 2))
      have hmul : R * (z • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) - B m) =
          1 := by
        rw [hB_decomp m, ← hPp_Pm]
        have h1 : (z • (Pplus + Pminus) - ((1 : ℂ) • Pplus + ((m⁻¹ : ℝ) : ℂ) • Pminus)) =
            (z - 1) • Pplus + (z - (m⁻¹ : ℂ)) • Pminus := by module
        rw [h1]
        dsimp [R]
        rw [hmul_id, inv_mul_cancel₀ (sub_ne_zero.2 hz1), inv_mul_cancel₀ hzm',
          one_smul, one_smul, hPp_Pm]
      simpa [mul_apply_eq_comp, sub_apply] using
        congrArg
          (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
            T (x : EuclideanSpace ℂ (Fin 2))) hmul
  have hres_formula (m : ℝ) {z : ℂ} (hz1 : z ≠ 1) (hzm : z ≠ ((m⁻¹ : ℝ) : ℂ)) :
      (A m).resolvent z = (z - 1)⁻¹ • Pplus + (z - (m⁻¹ : ℂ))⁻¹ • Pminus :=
    LinearPMap.resolvent_eq_of_isResolventAt (hisRes m hz1 hzm)
  have hres_meas (z : ℂ) (hz : z.im ≠ 0) (v : EuclideanSpace ℂ (Fin 2)) :
      AEStronglyMeasurable (fun m ↦ (A m).resolvent z v) μ₀ := by
    have hz1 : z ≠ 1 := fun h ↦ hz (by simp [h])
    have hzm (m : ℝ) : z ≠ ((m⁻¹ : ℝ) : ℂ) := fun h ↦ hz (by simp [h])
    have heq : (fun m ↦ (A m).resolvent z v) = fun m ↦
        (z - 1)⁻¹ • Pplus v + (z - ((m⁻¹ : ℝ) : ℂ))⁻¹ • Pminus v := by
      funext m
      rw [hres_formula m hz1 (hzm m)]
      simp
    rw [heq]
    refine aestronglyMeasurable_const.add ?_
    have hm_meas : Measurable fun m : ℝ ↦ (z - ((m⁻¹ : ℝ) : ℂ))⁻¹ • Pminus v :=
      ((measurable_const.sub (Complex.continuous_ofReal.measurable.comp
        measurable_inv)).inv).smul measurable_const
    exact hm_meas.aestronglyMeasurable
  have hresI := hres_meas Complex.I (by simp)
  have hresNegI := hres_meas (-Complex.I) (by simp)
  have hFA : IsSelfAdjoint (fiberedOp μ₀ A) :=
    isSelfAdjoint_fiberedOp μ₀ A (Eventually.of_forall hA_sa) hresI hresNegI
  let vplus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let vminus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hvplus_ne : vplus ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    simp [vplus] at this
  have hvminus_ne : vminus ≠ 0 := by
    intro h0
    have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0
    simp [vminus] at this
  have hPp_vplus : Pplus vplus = vplus := by
    refine PiLp.ext fun i ↦ ?_
    change (Pplus vplus) i = vplus i
    fin_cases i <;> simp [Pplus, vplus, PiLp.add_apply, PiLp.smul_apply] <;> ring
  have hPm_vminus : Pminus vminus = vminus := by
    refine PiLp.ext fun i ↦ ?_
    change (Pminus vminus) i = vminus i
    fin_cases i <;> simp [Pminus, vminus, PiLp.sub_apply, PiLp.smul_apply] <;> ring
  have hB_vplus (m : ℝ) : B m vplus = (1 : ℂ) • vplus := by
    rw [hB_decomp m]
    have hpm : Pminus vplus = 0 := by
      have : Pminus (Pplus vplus) = (Pminus * Pplus) vplus := rfl
      rw [hPp_vplus, hPmPp, zero_apply] at this
      exact this
    simp [hPp_vplus, hpm]
  have hB_vminus (m : ℝ) : B m vminus = ((m⁻¹ : ℝ) : ℂ) • vminus := by
    rw [hB_decomp m]
    have hpp : Pplus vminus = 0 := by
      have : Pplus (Pminus vminus) = (Pplus * Pminus) vminus := rfl
      rw [hPm_vminus, hPpPm, zero_apply] at this
      exact this
    simp [hPm_vminus, hpp]
  have hLp_nontriv : Nontrivial (Lp (EuclideanSpace ℂ (Fin 2)) 2 μ₀) := by
    let F₀ : Lp (EuclideanSpace ℂ (Fin 2)) 2 μ₀ := (memLp_const vplus).toLp (fun _ ↦ vplus)
    refine ⟨⟨F₀, 0, fun h0 ↦ ?_⟩⟩
    have hae : (fun _ : ℝ ↦ vplus) =ᵐ[μ₀] 0 := by
      filter_upwards [(memLp_const vplus (p := 2) (μ := μ₀)).coeFn_toLp,
        Lp.coeFn_zero (EuclideanSpace ℂ (Fin 2)) 2 μ₀] with m h1 h2
      change (F₀ : ℝ → EuclideanSpace ℂ (Fin 2)) m = vplus at h1
      rw [← h1, h0, h2]
    have hnull : μ₀ (Set.Ioo 0 1) = 0 := by
      have h0' := ae_iff.1 hae
      exact measure_mono_null (fun _ _ ↦ hvplus_ne) h0'
    exact mem_Ioo_zero_one_pos_measure 0 1 le_rfl zero_lt_one le_rfl hnull
  have hdom_ne : (fiberedOp μ₀ A).domain ≠ ⊤ := by
    intro htop
    let F : Lp (EuclideanSpace ℂ (Fin 2)) 2 μ₀ := (memLp_const vminus).toLp (fun _ ↦ vminus)
    have hmem : F ∈ (fiberedOp μ₀ A).domain := by rw [htop]; trivial
    have hmemLp : MemLp (fun m : ℝ ↦ ((m⁻¹ : ℝ) : ℂ) • vminus) 2 μ₀ := by
      refine (Lp.memLp (fiberedOp μ₀ A ⟨F, hmem⟩)).ae_eq ?_
      filter_upwards [(memLp_const vminus (p := 2) (μ := μ₀)).coeFn_toLp,
        fiberedOp_apply_ae_mem μ₀ A ⟨F, hmem⟩] with m hm ⟨_, hmeq⟩
      rw [hmeq]
      change B m ((F : ℝ → EuclideanSpace ℂ (Fin 2)) m) = _
      rw [hm, hB_vminus m]
    have hnot : ¬ MemLp (fun m : ℝ ↦ ((m⁻¹ : ℝ) : ℂ) • vminus) 2 μ₀ := by
      intro hl
      have hmem1 : MemLp (fun m : ℝ ↦ ((m⁻¹ + 0 : ℝ) : ℂ)) 2 μ₀ := by
        refine (hl.norm.const_mul ‖vminus‖⁻¹).mono'
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_inv.add measurable_const)).aestronglyMeasurable)
          (Eventually.of_forall fun m ↦ ?_)
        rw [add_zero, Complex.norm_real, norm_smul, Complex.norm_real]
        exact le_of_eq ((inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hvminus_ne) ‖m⁻¹‖).symm.trans
          (congrArg (‖vminus‖⁻¹ * ·) (mul_comm ‖vminus‖ ‖m⁻¹‖)))
      exact inv_not_memLp_Ioo_zero_one 0 le_rfl hmem1
    exact hnot hmemLp
  have hspec_fiber (m : ℝ) : (A m).spectrum = {(1 : ℂ), ((m⁻¹ : ℝ) : ℂ)} := by
    ext z
    rw [LinearPMap.mem_spectrum_iff]
    constructor
    · intro hz
      by_contra hnot
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      exact hz (hisRes m hnot.1 hnot.2).mem_resolventSet
    · rintro (rfl | rfl)
      · intro hres1
        have h1 := LinearPMap.resolvent_smul_sub_apply hres1 ⟨vplus, trivial⟩
        have h0 : (1 : ℂ) • vplus - A m ⟨vplus, trivial⟩ = 0 := by
          change (1 : ℂ) • vplus - B m vplus = 0
          rw [hB_vplus m, sub_self]
        rw [h0, map_zero] at h1
        exact hvplus_ne h1.symm
      · intro hresm
        have hm1 := LinearPMap.resolvent_smul_sub_apply hresm ⟨vminus, trivial⟩
        have h0 : ((m⁻¹ : ℝ) : ℂ) • vminus - A m ⟨vminus, trivial⟩ = 0 := by
          change ((m⁻¹ : ℝ) : ℂ) • vminus - B m vminus = 0
          rw [hB_vminus m, sub_self]
        rw [h0, map_zero] at hm1
        exact hvminus_ne hm1.symm
  have hspec_fib : (fiberedOp μ₀ A).spectrum = Complex.ofReal '' Set.Ici (1 : ℝ) := by
    ext z
    rw [mem_spectrum_fiberedOp_iff μ₀ A (Eventually.of_forall hA_sa) hresI hresNegI z]
    constructor
    · intro hpos
      have him : z.im = 0 := hFA.spectrum_subset_im_eq_zero <|
        (mem_spectrum_fiberedOp_iff μ₀ A (Eventually.of_forall hA_sa) hresI hresNegI z).2 hpos
      have hzr : (z.re : ℂ) = z := Complex.ext rfl him.symm
      refine ⟨z.re, ?_, hzr⟩
      by_contra hlt
      rw [mem_Ici, not_le] at hlt
      let ε : ℝ := (1 - z.re) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hzero : μ₀ {m | ((A m).spectrum ∩ Metric.ball z ε).Nonempty} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        have hae : ∀ᵐ m ∂μ₀, m ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [ae_iff]; change μ₀ (Set.Ioo 0 1)ᶜ = 0
          rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
        filter_upwards [hae] with m hm
        rintro ⟨w, hwspec, hwball⟩
        rw [hspec_fiber m] at hwspec
        have hm1 : (1 : ℝ) < m⁻¹ := (one_lt_inv₀ hm.1).mpr hm.2
        have hw1 : 1 ≤ w.re := by
          rcases hwspec with rfl | rfl
          · simp
          · simpa using hm1.le
        have hdist : dist w z < ε := hwball
        have hle : 1 - z.re ≤ ‖w - z‖ := by
          have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
          linarith [(abs_le.1 h1).2, hw1]
        rw [Complex.dist_eq] at hdist
        dsimp [ε] at hdist
        linarith
      exact hpos ε hε hzero
    · rintro ⟨r, hr, rfl⟩ ε hε
      by_cases hr1 : r = 1
      · subst hr1
        intro hnull
        apply mem_Ioo_zero_one_pos_measure 0 1 le_rfl zero_lt_one le_rfl
        refine measure_mono_null (fun m _ ↦ ?_) hnull
        rw [mem_ofPred_eq, hspec_fiber m]
        exact ⟨(1 : ℂ), by simp, by simp [Metric.mem_ball, hε]⟩
      · have hr_gt : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
        let a : ℝ := (r + ε)⁻¹
        let b : ℝ := min 1 (max (r - ε) (2⁻¹ : ℝ))⁻¹
        have ha_pos : 0 < a := inv_pos.mpr (by linarith)
        have hb_gt : a < b := by
          have hr_max : max (r - ε) (2⁻¹ : ℝ) < r + ε := by
            apply max_lt <;> linarith
          have hinv_lt : (r + ε)⁻¹ < (max (r - ε) (2⁻¹ : ℝ))⁻¹ :=
            inv_strictAnti₀ (lt_max_of_lt_right (by norm_num)) hr_max
          have ha_lt_one : a < 1 := inv_lt_one_of_one_lt₀ (by linarith)
          exact lt_min ha_lt_one hinv_lt
        have hb_le : b ≤ 1 := min_le_left _ _
        intro hnull
        apply mem_Ioo_zero_one_pos_measure a b ha_pos.le hb_gt hb_le
        refine measure_mono_null (fun m hm ↦ ?_) hnull
        rw [mem_ofPred_eq, hspec_fiber m]
        refine ⟨((m⁻¹ : ℝ) : ℂ), by simp, ?_⟩
        have hma : a < m := hm.1
        have hmb : m < b := hm.2
        have hm_pos : 0 < m := ha_pos.trans hma
        have hm1 : m⁻¹ < r + ε := by
          have : m⁻¹ < a⁻¹ := inv_strictAnti₀ ha_pos hma
          simpa [a] using this
        have hm2 : r - ε < m⁻¹ := by
          have hle_b : b ≤ (max (r - ε) (2⁻¹ : ℝ))⁻¹ := min_le_right _ _
          have hlt_inv : m < (max (r - ε) (2⁻¹ : ℝ))⁻¹ := hmb.trans_le hle_b
          have hgt_max : max (r - ε) (2⁻¹ : ℝ) < m⁻¹ := by
            have := inv_strictAnti₀ hm_pos hlt_inv
            simpa using this
          exact (le_max_left (r - ε) (2⁻¹ : ℝ)).trans_lt hgt_max
        have hball : dist ((m⁻¹ : ℝ) : ℂ) (r : ℂ) < ε := by
          rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith, by linarith⟩
        simpa [Metric.mem_ball] using hball
  have heig : ∃ f : (fiberedOp μ₀ A).domain,
      (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μ₀) ≠ 0 ∧
        fiberedOp μ₀ A f = (1 : ℂ) • (f : Lp (EuclideanSpace ℂ (Fin 2)) 2 μ₀) := by
    refine exists_eigenvector_fiberedOp_of_measure_pos μ₀ A (Eventually.of_forall hA_sa) hresI
      hresNegI ?_
    intro h0
    apply mem_Ioo_zero_one_pos_measure 0 1 le_rfl zero_lt_one le_rfl
    refine measure_mono_null (fun m _ ↦ ?_) h0
    refine ⟨⟨vplus, trivial⟩, hvplus_ne, ?_⟩
    change B m vplus = (1 : ℂ) • vplus
    exact hB_vplus m
  exact ⟨hLp_nontriv, hdom_ne, hFA, hspec_fib, heig⟩

/-- Hypothesis-sharpness example for `isPurelyAbsolutelyContinuousOn_fiberedPVM`:
when fibers are constant atomic PVMs at `{±1}`, `fiberedPVM` is not purely absolutely
continuous on `ℝ`. -/
theorem exists_fiberedPVM_not_isPurelyAbsolutelyContinuousOn :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
    let H' := EuclideanSpace ℂ (Fin 2)
    let P : ℝ → ProjValMeasure ℝ H' := fun _ ↦
      ((fiberedPauliX : H' →ₗ[ℂ] H').toPMap ⊤).realSpectralPVM
        (LinearPMap.isSelfAdjoint_toPMap_top isSelfAdjoint_fiberedPauliX)
    let hP : ∀ (B : Set ℝ) (hB : MeasurableSet B) (v : H'),
        AEStronglyMeasurable (fun m ↦ (P m).proj B hB v) μ₀ :=
      fun B hB v ↦ by dsimp only [P]; exact aestronglyMeasurable_const
    ¬ (fiberedPVM μ₀ P hP).IsPurelyAbsolutelyContinuousOn Set.univ := by
  intro μ₀ H' P hP hAC
  let _ : IsFiniteMeasure μ₀ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let A₀ : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (fiberedPauliX : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).toPMap ⊤
  have hA₀ : IsSelfAdjoint A₀ := LinearPMap.isSelfAdjoint_toPMap_top isSelfAdjoint_fiberedPauliX
  have hP_eq : ∀ m, P m = A₀.realSpectralPVM hA₀ := fun _ ↦ rfl
  let vplus : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hvplus_ne : vplus ≠ 0 := by
    intro h0; have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h0; simp [vplus] at this
  have heig0 : A₀ ⟨vplus, trivial⟩ = (1 : ℂ) • vplus := by
    change fiberedPauliX vplus = (1 : ℂ) • vplus
    ext i
    fin_cases i <;> simp [fiberedPauliX, vplus]
  have hvplus_rng : vplus ∈
      ((A₀.realSpectralPVM hA₀).proj {1} (measurableSet_singleton 1)).range :=
    (LinearPMap.mem_range_realSpectralPVM_singleton_iff hA₀ 1 vplus).2 ⟨trivial, heig0⟩
  have hdiag_1 (m : ℝ) : (P m).diag vplus {1} = ‖vplus‖ₑ ^ 2 := by
    obtain ⟨u, hu⟩ := hvplus_rng
    change ((A₀.realSpectralPVM hA₀).proj {1} (measurableSet_singleton 1)) u = vplus at hu
    have hp : (P m).proj {1} (measurableSet_singleton 1) vplus = vplus := by
      rw [hP_eq m]
      nth_rw 1 [← hu]
      rw [ProjValMeasure.proj_apply_proj]
      simpa [Set.inter_self] using hu
    rw [← (P m).enorm_sq_proj_apply {1} (measurableSet_singleton 1) vplus, hp]
  let F : Lp H' 2 μ₀ := (memLp_const vplus).toLp (fun _ ↦ vplus)
  have hnull : ((fiberedPVM μ₀ P hP).diag F).restrict Set.univ {1} = 0 :=
    (isPurelyAbsolutelyContinuousOn_iff _ _).mp hAC F Real.volume_singleton
  rw [Measure.restrict_univ, fiberedPVM_diag_apply μ₀ P hP F (measurableSet_singleton 1)] at hnull
  have hae : (fun m ↦ (P m).diag ((F : ℝ → H') m) {1}) =ᵐ[μ₀] fun _ ↦ ‖vplus‖ₑ ^ 2 := by
    filter_upwards [(memLp_const vplus (p := 2) (μ := μ₀)).coeFn_toLp] with m hm
    rw [hm, hdiag_1 m]
  rw [lintegral_congr_ae hae, lintegral_const] at hnull
  have hμ_pos : μ₀ Set.univ ≠ 0 := fun h0 ↦
    mem_Ioo_zero_one_pos_measure 0 1 le_rfl zero_lt_one le_rfl
      (measure_mono_null (subset_univ _) h0)
  have hv_pos : ‖vplus‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 (by simp [hvplus_ne])
  exact absurd hnull (mul_ne_zero hv_pos hμ_pos)

/-- Hypothesis-sharpness example for `exists_eigenvector_fiberedOp_of_measure_pos`:
when `0` is an eigenvalue of `A m` only on the null set `{0}` (`μ₀ {0} = 0`), `fiberedOp μ₀ A`
has no nonzero eigenvector for `0`. -/
theorem exists_eigenvalue_measure_zero_no_fibered_eigenvector :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
    let A : ℝ → ℂ →ₗ.[ℂ] ℂ := fun m ↦
      (((m : ℂ) • (1 : ℂ →L[ℂ] ℂ)) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
    μ₀ {m | ∃ v : (A m).domain, (v : ℂ) ≠ 0 ∧ A m v = (0 : ℂ) • (v : ℂ)} = 0 ∧
      ∀ f : (fiberedOp μ₀ A).domain,
        fiberedOp μ₀ A f = (0 : ℂ) • (f : Lp ℂ 2 μ₀) → (f : Lp ℂ 2 μ₀) = 0 := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  let A : ℝ → ℂ →ₗ.[ℂ] ℂ := fun m ↦
    (((m : ℂ) • (1 : ℂ →L[ℂ] ℂ)) : ℂ →ₗ[ℂ] ℂ).toPMap ⊤
  refine ⟨?_, fun f hf ↦ ?_⟩
  · have hsub : {m | ∃ v : (A m).domain, (v : ℂ) ≠ 0 ∧ A m v = (0 : ℂ) • (v : ℂ)} ⊆ {0} := by
      rintro m ⟨v, hv, heq⟩
      have hmul : (m : ℂ) * (v : ℂ) = 0 := by
        change ((m : ℂ) • (1 : ℂ →L[ℂ] ℂ)) (v : ℂ) = (0 : ℂ) • (v : ℂ) at heq
        simpa [smul_eq_mul] using heq
      rcases mul_eq_zero.1 hmul with hm | hv0
      · exact Complex.ofReal_eq_zero.1 hm
      · exact False.elim (hv hv0)
    exact measure_mono_null hsub (by
      simp [Measure.restrict_le_self.absolutelyContinuous Real.volume_singleton])
  · refine Lp.ext ?_
    have h0 : ⇑(fiberedOp μ₀ A f) =ᵐ[μ₀] 0 := by
      rw [hf, zero_smul]; exact Lp.coeFn_zero ℂ 2 μ₀
    have hae_pos : ∀ᵐ m ∂μ₀, m ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [ae_iff]; change μ₀ (Set.Ioo 0 1)ᶜ = 0
      rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
    filter_upwards [fiberedOp_apply_ae_mem μ₀ A f, h0, hae_pos, Lp.coeFn_zero ℂ 2 μ₀]
      with m ⟨hm_dom, hmeq⟩ hm0 hmIoo hz0
    have hmul : (m : ℂ) * ((f : Lp ℂ 2 μ₀) : ℝ → ℂ) m = 0 := by
      calc (m : ℂ) * ((f : Lp ℂ 2 μ₀) : ℝ → ℂ) m
          = (A m ⟨((f : Lp ℂ 2 μ₀) : ℝ → ℂ) m, hm_dom⟩ : ℂ) := rfl
        _ = (fiberedOp μ₀ A f : ℝ → ℂ) m := hmeq.symm
        _ = 0 := hm0
    have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hmIoo.1.ne'
    rw [hz0, Pi.zero_apply]
    exact (mul_eq_zero.1 hmul).resolve_left hm_ne

end Witnesses

end MeasureTheory
