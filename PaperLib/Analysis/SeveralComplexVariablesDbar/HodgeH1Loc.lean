module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundProjection
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeakCompactness

import PaperLib.Analysis.SeveralComplexVariablesDbar.CompactSupport
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kohn Minimal-Norm Projection and Local `H¹_loc` Regularity for `∂̄`-Solutions

standard Lean axioms Wirtinger integration by parts, Kohn minimal-norm projection onto `(ker
∂̄)ᗮ` in weighted
`L²(U, φ)`, and local `H¹_loc` extraction of weak Wirtinger derivatives `∂̄_j u` and `∂_j u` via
flat-weight Morrey–Kohn–Hörmander estimates and Hilbert weak compactness.

## Main declarations

* `Complex.integral_wirtingerDeriv_apply_eq_zero_of_hasCompactSupport`,
  `Complex.integral_dbarC_mul_eq_neg`, `Complex.integral_wderivC_mul_eq_neg`,
  `Complex.integral_dbarC_mul_eq_neg_on`, `Complex.integral_wderivC_mul_eq_neg_on`:
  Haar-measure integration by parts for coordinate Wirtinger derivatives `∂̄_j` and `∂_j`.
* `Complex.exists_minimal_norm_dbar_solution`: orthogonal projection in weighted `L²(U, φ)` yielding
  a minimal-norm `∂̄`-solution with vanishing weighted formal adjoint `ϑ_φ u = 0` when `q ≥ 1`.
* `Complex.exists_weak_wirtinger_h1_loc_of_dbar_and_adj`: extraction and global gluing of weak
  `L²_loc` Wirtinger derivatives `∂̄_j u` and `∂_j u` on any open set `U ⊆ Fin n → ℂ`.
-/

@[expose] public section

open ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory Metric Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Pointwise Topology

namespace Complex

/-! ### Wirtinger Integration by Parts -/

section WirtingerIBP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
variable {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]

/-- The Haar integral of a directional Wirtinger derivative `∂w/∂v` of a compactly supported `C¹`
map `w : E → F` vanishes on any finite-dimensional complex normed space `E`. -/
theorem integral_wirtingerDeriv_apply_eq_zero_of_hasCompactSupport
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [ν.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {w : E → F} (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) (v : E) :
    ∫ z, TauCeti.wirtingerDeriv w z v ∂ν = 0 := by
  simp_rw [TauCeti.wirtingerDeriv_apply]
  have hi1 : Integrable (fun z ↦ fderiv ℝ w z v) ν :=
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport hw hwc v
  have hi2 : Integrable (fun z ↦ I • fderiv ℝ w z (I • v)) ν :=
    (TauCeti.integrable_fderiv_apply_of_hasCompactSupport hw hwc (I • v)).smul I
  rw [integral_smul, integral_sub hi1 hi2, integral_smul,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hw hwc,
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hw hwc]
  simp

/-- Integration by parts for `∂̄_j` on an open set `U`: for `f ∈ C¹(U)` and `g ∈ C¹_c(U)`,
`∫ (∂̄_j f) * g = -∫ f * (∂̄_j g)`. -/
theorem integral_dbarC_mul_eq_neg_on {U : Set (ι → ℂ)} (hU : IsOpen U) {f g : (ι → ℂ) → ℂ}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ U) (j : ι) :
    ∫ z, dbarC f j z * g z ∂μ = -∫ z, f z * dbarC g j z ∂μ := by
  have hfg_c1 : ContDiff ℝ 1 (fun z ↦ f z * g z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf.contDiffAt (hU.mem_nhds hz)).mul hg.contDiffAt
    · have hg0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hgs hm)
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (hg0.mono fun y hy ↦ by simp [hy])
  have hprod (z : ι → ℂ) :
      dbarC (fun y ↦ f y * g y) j z = f z * dbarC g j z + dbarC f j z * g z := by
    by_cases hz : z ∈ U
    · have hf_at := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
      have hg_at := (hg.differentiable one_ne_zero z)
      simpa only [dbarC_def, smul_eq_mul] using
        TauCeti.conjWirtingerDeriv_smul_apply hf_at hg_at (Pi.single j 1)
    · have hg0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hgs hm)
      have hfg0 : (fun y ↦ f y * g y) =ᶠ[𝓝 z] 0 := hg0.mono fun y hy ↦ by simp [hy]
      have hgz : g z = 0 := hg0.self_of_nhds
      simp [dbarC_def, hfg0.conjWirtingerDeriv_eq, hg0.conjWirtingerDeriv_eq, hgz]
  have hdf_cont : ContinuousOn (fun z ↦ dbarC f j z) U := by
    have hdf := hf.fderiv_of_isOpen hU (m := 0) (by norm_num)
    simp only [dbarC_def, conjWirtingerDeriv_apply]
    exact (((hdf.continuousOn.clm_apply continuousOn_const).add
      ((hdf.continuousOn.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hi1 : Integrable (fun z ↦ f z * dbarC g j z) μ :=
    locallyIntegrableOn_integrable_mul_right (hf.continuousOn.locallyIntegrableOn hU.measurableSet)
      (continuous_conjWirtingerDeriv_c1 hg _) (hasCompactSupport_conjWirtingerDeriv' hgc _)
      ((tsupport_conjWirtingerDeriv_subset' g _).trans hgs)
  have hi2 : Integrable (fun z ↦ dbarC f j z * g z) μ :=
    locallyIntegrableOn_integrable_mul_right (hdf_cont.locallyIntegrableOn hU.measurableSet)
      hg.continuous hgc hgs
  have hzero := integral_conjWirtingerDeriv_apply_eq_zero_of_hasCompactSupport (μ := μ)
    hfg_c1 hgc.mul_left (Pi.single j 1)
  change ∫ z, dbarC (fun y ↦ f y * g y) j z ∂μ = 0 at hzero
  simp_rw [hprod] at hzero
  rw [integral_add hi1 hi2] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

/-- Integration by parts for `∂_j` on an open set `U`: for `f ∈ C¹(U)` and `g ∈ C¹_c(U)`,
`∫ (∂_j f) * g = -∫ f * (∂_j g)`. -/
theorem integral_wderivC_mul_eq_neg_on {U : Set (ι → ℂ)} (hU : IsOpen U) {f g : (ι → ℂ) → ℂ}
    (hf : ContDiffOn ℝ 1 f U) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ U) (j : ι) :
    ∫ z, wderivC f j z * g z ∂μ = -∫ z, f z * wderivC g j z ∂μ := by
  have hfg_c1 : ContDiff ℝ 1 (fun z ↦ f z * g z) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf.contDiffAt (hU.mem_nhds hz)).mul hg.contDiffAt
    · have hg0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hgs hm)
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (hg0.mono fun y hy ↦ by simp [hy])
  have hprod (z : ι → ℂ) :
      wderivC (fun y ↦ f y * g y) j z = f z * wderivC g j z + wderivC f j z * g z := by
    by_cases hz : z ∈ U
    · have hf_at := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
      have hg_at := (hg.differentiable one_ne_zero z)
      simpa only [wderivC_def, smul_eq_mul] using
        TauCeti.wirtingerDeriv_smul_apply hf_at hg_at (Pi.single j 1)
    · have hg0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hgs hm)
      have hfg0 : (fun y ↦ f y * g y) =ᶠ[𝓝 z] 0 := hg0.mono fun y hy ↦ by simp [hy]
      have hgz : g z = 0 := hg0.self_of_nhds
      simp [wderivC_def, hfg0.wirtingerDeriv_eq, hg0.wirtingerDeriv_eq, hgz]
  have hdf_cont : ContinuousOn (fun z ↦ wderivC f j z) U := by
    have hdf := hf.fderiv_of_isOpen hU (m := 0) (by norm_num)
    simp only [wderivC_def, wirtingerDeriv_apply]
    exact (((hdf.continuousOn.clm_apply continuousOn_const).sub
      ((hdf.continuousOn.clm_apply continuousOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
  have hi1 : Integrable (fun z ↦ f z * wderivC g j z) μ :=
    locallyIntegrableOn_integrable_mul_right (hf.continuousOn.locallyIntegrableOn hU.measurableSet)
      (continuous_wirtingerDeriv_c1 hg _) (hasCompactSupport_wirtingerDeriv' hgc _)
      ((tsupport_wirtingerDeriv_subset' g _).trans hgs)
  have hi2 : Integrable (fun z ↦ wderivC f j z * g z) μ :=
    locallyIntegrableOn_integrable_mul_right (hdf_cont.locallyIntegrableOn hU.measurableSet)
      hg.continuous hgc hgs
  have hzero := integral_wirtingerDeriv_apply_eq_zero_of_hasCompactSupport (ν := μ)
    hfg_c1 hgc.mul_left (Pi.single j 1)
  change ∫ z, wderivC (fun y ↦ f y * g y) j z ∂μ = 0 at hzero
  simp_rw [hprod] at hzero
  rw [integral_add hi1 hi2] at hzero
  exact eq_neg_of_add_eq_zero_right hzero

/-- Global integration by parts for `∂̄_j`: for `f ∈ C¹` and `g ∈ C¹_c`,
`∫ (∂̄_j f) * g = -∫ f * (∂̄_j g)`. -/
theorem integral_dbarC_mul_eq_neg {f g : (ι → ℂ) → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (j : ι) :
    ∫ z, dbarC f j z * g z ∂μ = -∫ z, f z * dbarC g j z ∂μ :=
  integral_dbarC_mul_eq_neg_on isOpen_univ hf.contDiffOn hg hgc (subset_univ _) j

/-- Global integration by parts for `∂_j`: for `f ∈ C¹` and `g ∈ C¹_c`,
`∫ (∂_j f) * g = -∫ f * (∂_j g)`. -/
theorem integral_wderivC_mul_eq_neg {f g : (ι → ℂ) → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (j : ι) :
    ∫ z, wderivC f j z * g z ∂μ = -∫ z, f z * wderivC g j z ∂μ :=
  integral_wderivC_mul_eq_neg_on isOpen_univ hf.contDiffOn hg hgc (subset_univ _) j

end WirtingerIBP

/-! ### Kohn Minimal-Norm Projection in Weighted `L²(U, φ)` -/

section MinimalNormProjection

private lemma memLp_weighted_dbar_test {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContinuousOn φ U) {η : (Fin n → ℂ) → ℂ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U) (j : Fin n) :
    MemLp (fun z ↦ (Real.exp (U.indicator φ z) : ℂ) * conj (dbarC η j z)) 2
      (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)) := by
  have hφ_meas : Measurable (U.indicator φ) := measurable_indicator_of_continuousOn_open hU hφ
  have hd_cont : Continuous fun z ↦ dbarC η j z :=
    continuous_conjWirtingerDeriv_c1 (hη.of_le (by simp)) _
  have hd_ts : tsupport (fun z ↦ dbarC η j z) ⊆ tsupport η :=
    tsupport_conjWirtingerDeriv_subset' η _
  have hd_cpt : HasCompactSupport fun z ↦ dbarC η j z :=
    hasCompactSupport_conjWirtingerDeriv' hηc _
  rw [memLp_two_expWeightMeasure_iff hφ_meas]
  refine ⟨(Complex.ofRealCLM.continuous.measurable.comp
      (Real.continuous_exp.measurable.comp hφ_meas)).aestronglyMeasurable.mul
      (conjCLE.continuous.comp hd_cont).aestronglyMeasurable, ?_⟩
  have hK_sub : tsupport (fun z ↦ dbarC η j z) ⊆ U := hd_ts.trans hηs
  have hint_all : Integrable (fun z ↦ ‖dbarC η j z‖ ^ 2 * Real.exp (U.indicator φ z))
      ((piMeasure n).restrict U) := by
    have heq : (fun z ↦ ‖dbarC η j z‖ ^ 2 * Real.exp (U.indicator φ z)) =
        (tsupport (fun z ↦ dbarC η j z)).indicator
          (fun z ↦ ‖dbarC η j z‖ ^ 2 * Real.exp (φ z)) := by
      ext z; by_cases hz : z ∈ tsupport (fun w ↦ dbarC η j w)
      · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (hK_sub hz)]
      · simp [Set.indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport hz]
    rw [heq, integrable_indicator_iff (isClosed_tsupport _).measurableSet, IntegrableOn,
      Measure.restrict_restrict (isClosed_tsupport _).measurableSet,
      inter_eq_self_of_subset_left hK_sub]
    exact ((hd_cont.norm.pow 2).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (hφ.mono hK_sub))).integrableOn_compact
      hd_cpt.isCompact
  refine hint_all.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), norm_conj, mul_pow]
  have hexp : Real.exp (U.indicator φ z) * Real.exp (-U.indicator φ z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -‖dbarC η j z‖ ^ 2 * Real.exp (U.indicator φ z) * hexp

private lemma inner_weighted_dbar_test {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContinuousOn φ U) {η : (Fin n → ℂ) → ℂ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ U) (j : Fin n)
    (x : Lp ℂ 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ))) :
    ⟪(memLp_weighted_dbar_test hU hφ hη hηc hηs j).toLp _, x⟫_ℂ =
      ∫ z, (x : (Fin n → ℂ) → ℂ) z * dbarC η j z ∂(piMeasure n) := by
  have hφ_meas : Measurable (U.indicator φ) := measurable_indicator_of_continuousOn_open hU hφ
  have hx_eq : x = (Lp.memLp x).toLp (x : (Fin n → ℂ) → ℂ) := Lp.ext (Lp.memLp x).coeFn_toLp.symm
  conv_lhs => rw [hx_eq]
  rw [inner_toLp_expWeightMeasure hφ_meas]
  have hpt (z : Fin n → ℂ) :
      conj ((Real.exp (U.indicator φ z) : ℂ) * conj (dbarC η j z)) *
          (x : (Fin n → ℂ) → ℂ) z * Real.exp (-U.indicator φ z) =
        (x : (Fin n → ℂ) → ℂ) z * dbarC η j z := by
    simp only [map_mul, conj_ofReal, conj_conj]
    have hexp : (Real.exp (U.indicator φ z) : ℂ) * (Real.exp (-U.indicator φ z) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    linear_combination (x : (Fin n → ℂ) → ℂ) z * dbarC η j z * hexp
  simp_rw [hpt]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
  have h0 : η =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hηs hm)
  simp [dbarC_def, h0.conjWirtingerDeriv_eq]

/-- **Kohn minimal-norm projection** in weighted `L²(U, φ)`: given any distributional solution
`u₀ ∈ L²(U, φ)` of `∂̄ u₀ = v`, its orthogonal projection `u` onto `(ker ∂̄)ᗮ` still solves
`∂̄ u = v`, has weighted `L²(U, φ)` energy at most that of `u₀`, and satisfies `ϑ_φ u = 0`
distributionally whenever `q = q' + 1`. -/
theorem exists_minimal_norm_dbar_solution {n q : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {u₀ v : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hu₀_mem : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      MemLp (u₀ K) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)))
    (hu₀_weak : HasWeakDelBarFormOn (piMeasure n) U q u₀ v) :
    ∃ u : Finset (Fin n) → (Fin n → ℂ) → ℂ,
      (∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
        MemLp (u K) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ))) ∧
      HasWeakDelBarFormOn (piMeasure n) U q u v ∧
      (∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ z) ∂(piMeasure n) ≤
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u₀ K z‖ ^ 2 * Real.exp (-φ z) ∂(piMeasure n)) ∧
      (∀ q' : ℕ, q = q' + 1 → HasWeakDelBarAdjOn (piMeasure n) U φ q' u 0) := by
  classical
  let μ := piMeasure n
  let φ_ind := U.indicator φ
  have hφ_cont : ContinuousOn φ U := hφ.continuousOn
  have hφ_meas : Measurable φ_ind := measurable_indicator_of_continuousOn_open hU hφ_cont
  let ν : Measure (Fin n → ℂ) := expWeightMeasure (μ.restrict U) φ_ind
  let FormIdx (m k : ℕ) := {S : Finset (Fin m) // S ∈ powersetCard k (Finset.univ : Finset (Fin m))}
  let H := PiLp 2 (fun _ : FormIdx n q ↦ Lp ℂ 2 ν)
  let evalForm (G : H) : Finset (Fin n) → (Fin n → ℂ) → ℂ :=
    fun K ↦ if h : K ∈ powersetCard q (Finset.univ : Finset (Fin n)) then
      (G ⟨K, h⟩ : (Fin n → ℂ) → ℂ) else 0
  have hloc (G : H) (K : Finset (Fin n))
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      LocallyIntegrableOn (evalForm G K) U μ := by
    simp only [evalForm, hK, ↓reduceDIte]
    obtain ⟨hm, hint⟩ := (memLp_two_expWeightMeasure_iff hφ_meas).1 (Lp.memLp (G ⟨K, hK⟩))
    exact locallyIntegrableOn_of_weighted_l2_open hU hφ_cont hm
      ((integrableOn_exp_neg_iff_indicator_open hU).2 hint)
  let L (η : (Fin n → ℂ) → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηs : tsupport η ⊆ U) (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) : H →L[ℂ] ℂ :=
    ∑ j ∈ I.attach,
      ((-1 : ℂ) ^ #{i ∈ I | i < j.1}) •
        ((innerSL ℂ ((memLp_weighted_dbar_test hU hφ_cont hη hηc hηs j.1).toLp _)).comp
          (PiLp.proj 2 (fun _ : FormIdx n q ↦ Lp ℂ 2 ν)
            ⟨I.erase j.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
              rw [Finset.card_erase_of_mem j.2, (Finset.mem_powersetCard.1 hI).2]; rfl⟩⟩))
  have hL_eval (G : H) (η : (Fin n → ℂ) → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηs : tsupport η ⊆ U) (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      L η hη hηc hηs I hI G =
        ∑ j ∈ I, (-1 : ℂ) ^ #{i ∈ I | i < j} *
          ∫ z, evalForm G (I.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [← Finset.sum_attach I]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hK : I.erase j.1 ∈ powersetCard q (Finset.univ : Finset (Fin n)) :=
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem j.2, (Finset.mem_powersetCard.1 hI).2]; rfl⟩
    rw [inner_weighted_dbar_test hU hφ_cont hη hηc hηs j.1]
    congr 1; simp only [evalForm, hK, ↓reduceDIte, dbarC_def]; rfl
  let Z : Submodule ℂ H :=
    ⨅ (η : (Fin n → ℂ) → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
      (hηs : tsupport η ⊆ U) (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))),
      (L η hη hηc hηs I hI).ker
  have hZ_mem (G : H) : G ∈ Z ↔ HasWeakDelBarFormOn μ U q (evalForm G) 0 := by
    simp only [Z, Submodule.mem_iInf, LinearMap.mem_ker, coe_coe]
    constructor
    · intro hker
      refine ⟨fun K hK ↦ hloc G K hK, fun _ _ ↦ locallyIntegrableOn_zero,
        fun η hη hηc hηs I hI ↦ ?_⟩
      simp only [Pi.zero_apply, zero_mul, integral_zero]
      have hk := hker η hη hηc hηs I hI
      rw [hL_eval G η hη hηc hηs I hI] at hk; rw [hk, neg_zero]
    · intro hG η hη hηc hηs I hI
      have he := hG.2.2 η hη hηc hηs I hI
      simp only [Pi.zero_apply, zero_mul, integral_zero] at he
      rw [hL_eval G η hη hηc hηs I hI]; exact neg_eq_zero.1 he.symm
  have hZ_closed : IsClosed (Z : Set H) := by
    have hZ_coe : (Z : Set H) =
        ⋂ (η : (Fin n → ℂ) → ℂ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
          (hηs : tsupport η ⊆ U) (I : Finset (Fin n))
          (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))),
          ((L η hη hηc hηs I hI).ker : Set H) := by
      ext G; simp [Z]
    rw [hZ_coe]
    exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        ContinuousLinearMap.isClosed_ker _
  have : CompleteSpace Z := hZ_closed.completeSpace_coe
  let U₀_H : H := WithLp.toLp 2 fun K : FormIdx n q ↦ (hu₀_mem K.1 K.2).toLp (u₀ K.1)
  obtain ⟨G_H, hG_Z, R_H, hR_orth, hU₀_split⟩ := Z.exists_add_mem_mem_orthogonal U₀_H
  let u : Finset (Fin n) → (Fin n → ℂ) → ℂ := evalForm R_H
  have hu_mem (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      MemLp (u K) 2 ν := by
    simp only [u, evalForm, hK, ↓reduceDIte]; exact Lp.memLp (R_H ⟨K, hK⟩)
  have hinner_eval (p r : Finset (Fin n) → (Fin n → ℂ) → ℂ)
      (hp : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), MemLp (p K) 2 ν)
      (hr : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), MemLp (r K) 2 ν) :
      ⟪(WithLp.toLp 2 fun K : FormIdx n q ↦ (hp K.1 K.2).toLp (p K.1) : H),
        (WithLp.toLp 2 fun K : FormIdx n q ↦ (hr K.1 K.2).toLp (r K.1) : H)⟫_ℂ =
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (p K z) * r K z * Real.exp (-φ z) ∂μ := by
    rw [PiLp.inner_apply, ← Finset.sum_attach (powersetCard q Finset.univ)]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [inner_toLp_expWeightMeasure hφ_meas]
    exact setIntegral_congr_fun hU.measurableSet fun z hz ↦ by
      simp [φ_ind, Set.indicator_of_mem hz]
  have hnorm_sq_eval (p : Finset (Fin n) → (Fin n → ℂ) → ℂ)
      (hp : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), MemLp (p K) 2 ν) :
      ‖(WithLp.toLp 2 fun K : FormIdx n q ↦ (hp K.1 K.2).toLp (p K.1) : H)‖ ^ 2 =
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖p K z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
    have hre := (inner_self_eq_norm_sq (𝕜 := ℂ)
      (WithLp.toLp 2 fun K : FormIdx n q ↦ (hp K.1 K.2).toLp (p K.1) : H)).symm
    rw [hre, hinner_eval p p hp hp, map_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    have hint_c : IntegrableOn (fun z ↦ conj (p K z) * p K z * (Real.exp (-φ z) : ℂ)) U μ := by
      have hsq := ((integrableOn_exp_neg_iff_indicator_open hU).2
        ((memLp_two_expWeightMeasure_iff hφ_meas).1 (hp K hK)).2)
      exact (Complex.ofRealCLM.integrable_comp hsq).congr (.of_forall fun z ↦ by
        simp [Complex.conj_mul'])
    change Complex.reCLM (∫ z in U, conj (p K z) * p K z * (Real.exp (-φ z) : ℂ) ∂μ) = _
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    exact setIntegral_congr_fun hU.measurableSet fun z _ ↦ by
      have hpt : conj (p K z) * p K z * (Real.exp (-φ z) : ℂ) =
          ((‖p K z‖ ^ 2 * Real.exp (-φ z) : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; rfl
      change (conj (p K z) * p K z * (Real.exp (-φ z) : ℂ)).re = _
      rw [hpt, Complex.ofReal_re]
  have hR_eq : R_H = WithLp.toLp 2 fun K : FormIdx n q ↦ (hu_mem K.1 K.2).toLp (u K.1) := by
    ext1 K; refine Lp.ext ?_
    filter_upwards [(hu_mem K.1 K.2).coeFn_toLp] with z hz
    have h1 : u K.1 z = (R_H K : (Fin n → ℂ) → ℂ) z := by
      simp only [u, evalForm, K.2, ↓reduceDIte, Subtype.coe_eta]
    exact h1.symm.trans hz.symm
  have hu_weak : HasWeakDelBarFormOn μ U q u v := by
    have hR_sub : R_H = U₀_H - G_H := eq_sub_of_add_eq' hU₀_split.symm
    have hG_weak : HasWeakDelBarFormOn μ U q (evalForm G_H) 0 := (hZ_mem G_H).1 hG_Z
    have hdiff_ae (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
        (fun z ↦ u₀ K z - evalForm G_H K z) =ᵐ[μ.restrict U] u K := by
      have h1 : (R_H ⟨K, hK⟩ : (Fin n → ℂ) → ℂ) =ᵐ[ν]
          fun z ↦ (U₀_H ⟨K, hK⟩ : (Fin n → ℂ) → ℂ) z - (G_H ⟨K, hK⟩ : (Fin n → ℂ) → ℂ) z := by
        rw [hR_sub]; exact Lp.coeFn_sub (U₀_H ⟨K, hK⟩) (G_H ⟨K, hK⟩)
      have h2 : (U₀_H ⟨K, hK⟩ : (Fin n → ℂ) → ℂ) =ᵐ[ν] u₀ K := (hu₀_mem K hK).coeFn_toLp
      refine (ae_expWeightMeasure_iff hφ_meas).1 ?_
      filter_upwards [h1, h2] with z hz1 hz2
      simp only [u, evalForm, hK, ↓reduceDIte]
      rw [hz1, hz2]
    have hdiff_weak : HasWeakDelBarFormOn μ U q (fun K z ↦ u₀ K z - evalForm G_H K z) v := by
      refine ⟨fun K hK ↦ (hu₀_weak.1 K hK).sub (hG_weak.1 K hK), hu₀_weak.2.1,
        fun η hη hηc hηs I hI ↦ ?_⟩
      have he1 := hu₀_weak.2.2 η hη hηc hηs I hI
      have he2 := hG_weak.2.2 η hη hηc hηs I hI
      simp only [Pi.zero_apply, zero_mul, integral_zero] at he2
      have hsub_j (j : Fin n) (hj : j ∈ I) :
          ∫ z, (u₀ (I.erase j) z - evalForm G_H (I.erase j) z) *
              conjWirtingerDeriv η z (Pi.single j 1) ∂μ =
            ∫ z, u₀ (I.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ -
              ∫ z, evalForm G_H (I.erase j) z * conjWirtingerDeriv η z (Pi.single j 1) ∂μ := by
        have hK : I.erase j ∈ powersetCard q (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem hj, (Finset.mem_powersetCard.1 hI).2]; rfl⟩
        have hi1 := locallyIntegrableOn_integrable_mul_right (hu₀_weak.1 _ hK)
          (continuous_conjWirtingerDeriv_c1 (hη.of_le (by simp)) (Pi.single j 1))
          (hasCompactSupport_conjWirtingerDeriv' hηc (Pi.single j 1))
          ((tsupport_conjWirtingerDeriv_subset' η (Pi.single j 1)).trans hηs)
        have hi2 := locallyIntegrableOn_integrable_mul_right (hG_weak.1 _ hK)
          (continuous_conjWirtingerDeriv_c1 (hη.of_le (by simp)) (Pi.single j 1))
          (hasCompactSupport_conjWirtingerDeriv' hηc (Pi.single j 1))
          ((tsupport_conjWirtingerDeriv_subset' η (Pi.single j 1)).trans hηs)
        simp_rw [sub_mul]; exact integral_sub hi1 hi2
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hsub_j j hj, mul_sub], Finset.sum_sub_distrib,
        neg_sub, neg_eq_zero.1 he2.symm, zero_sub, ← he1]
    exact hdiff_weak.congr_ae hU hdiff_ae fun _ _ ↦ EventuallyEq.rfl
  have henergy :
      ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u K z‖ ^ 2 * Real.exp (-φ z) ∂μ ≤
        ∑ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
          ∫ z in U, ‖u₀ K z‖ ^ 2 * Real.exp (-φ z) ∂μ := by
    rw [← hnorm_sq_eval u hu_mem, ← hR_eq, ← hnorm_sq_eval u₀ hu₀_mem]
    change ‖R_H‖ ^ 2 ≤ ‖U₀_H‖ ^ 2
    have horth : ⟪G_H, R_H⟫_ℂ = 0 := (Submodule.mem_orthogonal Z R_H).1 hR_orth G_H hG_Z
    have hpyth : ‖U₀_H‖ ^ 2 = ‖G_H‖ ^ 2 + ‖R_H‖ ^ 2 := by
      rw [hU₀_split, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
    nlinarith [sq_nonneg ‖G_H‖]
  refine ⟨u, hu_mem, hu_weak, henergy, fun q' hqq' ↦ ?_⟩
  subst hqq'
  refine ⟨hu_weak.1, fun _ _ ↦ locallyIntegrableOn_zero, fun K hK w hw hwc hws ↦ ?_⟩
  simp only [Pi.zero_apply, mul_zero, zero_mul, integral_zero]
  let W : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun K' z ↦ if K' = K then w z else 0
  have hW_c2 (K' : Finset (Fin n)) : ContDiff ℝ 2 (W K') := by
    by_cases h : K' = K
    · subst h; simpa [W] using hw
    · simpa [W, h] using contDiff_const
  have hdW_mem (I : Finset (Fin n))
      (hI : I ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n))) :
      MemLp (delBarCoeff W I) 2 ν := by
    have hd_cont : Continuous (delBarCoeff W I) := by
      rw [funext (delBarCoeff_def W I)]
      refine continuous_finsetSum I fun j _ ↦ ?_
      exact (continuous_conjWirtingerDeriv_c1 ((hW_c2 (I.erase j)).of_le (by norm_num))
        _).const_smul ((-1 : ℂ) ^ #{i ∈ I | i < j})
    have hd_ts : tsupport (delBarCoeff W I) ⊆ tsupport w :=
      closure_minimal (fun z hz ↦ by
        by_contra hnot
        have hw0 : w =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
        have hW0 (K' : Finset (Fin n)) : W K' =ᶠ[𝓝 z] 0 :=
          hw0.mono fun y hy ↦ by simp [W, hy]
        apply hz; rw [delBarCoeff_def]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [(hW0 _).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply]; simp) (isClosed_tsupport w)
    exact memLp_two_open_of_continuous_compact hU hφ_cont hd_cont
      (hwc.of_isClosed_subset (isClosed_tsupport _) hd_ts) (hd_ts.trans hws)
  have hdW_cl : HasWeakDelBarFormOn μ U (q' + 1) (delBarCoeff W) 0 := by
    have hd_c1 (I : Finset (Fin n))
        (_ : I ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n))) :
        ContDiffOn ℝ 1 (delBarCoeff W I) U := by
      rw [funext (delBarCoeff_def W I)]
      refine ContDiffOn.sum fun j _ ↦ ?_
      have hfd := (hW_c2 (I.erase j)).contDiffOn.fderiv_of_isOpen hU (m := 1) (by norm_num)
      have hc : ContDiffOn ℝ 1
          (fun z ↦ conjWirtingerDeriv (W (I.erase j)) z (Pi.single j 1)) U := by
        simp only [conjWirtingerDeriv_apply]
        exact (((hfd.clm_apply contDiffOn_const).add
          ((hfd.clm_apply contDiffOn_const).const_smul Complex.I)).const_smul (2 : ℂ)⁻¹)
      exact hc.const_smul _
    exact (HasWeakDelBarFormOn.of_contDiffOn (μ := μ) hU hd_c1).congr_ae hU
      (fun _ _ ↦ EventuallyEq.rfl) fun M _ ↦
        .of_forall fun z ↦ TauCeti.delBarCoeff_delBarCoeff fun _ _ _ _ ↦ (hW_c2 _).contDiffAt
  let DW_H : H :=
    WithLp.toLp 2 fun I : FormIdx n (q' + 1) ↦ (hdW_mem I.1 I.2).toLp (delBarCoeff W I.1)
  have hDW_Z : DW_H ∈ Z := by
    rw [hZ_mem]
    refine hdW_cl.congr_ae hU (fun I hI ↦ ?_) (fun _ _ ↦ EventuallyEq.rfl)
    simp only [evalForm, DW_H, hI, ↓reduceDIte]
    exact (ae_expWeightMeasure_iff hφ_meas).1 (hdW_mem I hI).coeFn_toLp.symm
  have hpair0 : ∑ I ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)),
      ∫ z in U, conj (delBarCoeff W I z) * u I z * Real.exp (-φ z) ∂μ = 0 := by
    rw [← hinner_eval (delBarCoeff W) u hdW_mem hu_mem, ← hR_eq]
    exact (Submodule.mem_orthogonal Z R_H).1 hR_orth DW_H hDW_Z
  have hcoeff (I : Finset (Fin n)) (z : Fin n → ℂ) :
      delBarCoeff W I z =
        if K ⊆ I then
          ∑ j ∈ I, if I.erase j = K then
            (-1 : ℂ) ^ #{i ∈ I | i < j} * conjWirtingerDeriv w z (Pi.single j 1)
          else 0
        else 0 := by
    rw [delBarCoeff_def]
    by_cases hsub : K ⊆ I
    · simp only [hsub, ↓reduceIte]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases he : I.erase j = K
      · simp [W, he, smul_eq_mul]
      · have hW0 : W (I.erase j) = 0 := by ext y; simp [W, he]
        simp [he, hW0]
    · simp only [hsub, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : I.erase j ≠ K := fun h ↦ hsub (h ▸ Finset.erase_subset j I)
      have hW0 : W (I.erase j) = 0 := by ext y; simp [W, hne]
      simp [hW0]
  have hbij :
      ∑ I ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)),
          ∫ z in U, conj (delBarCoeff W I z) * u I z * Real.exp (-φ z) ∂μ =
        ∑ I ∈ (Finset.univ \ K).image (fun j ↦ insert j K),
          ∫ z in U, conj (delBarCoeff W I z) * u I z * Real.exp (-φ z) ∂μ := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro I hI
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hI
      exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hj).2,
          (Finset.mem_powersetCard.1 hK).2]⟩
    · intro I hI hnot
      have hnsub : ¬ K ⊆ I := by
        intro hsub
        have hcard : (I \ K).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, (Finset.mem_powersetCard.1 hI).2,
            (Finset.mem_powersetCard.1 hK).2]; omega
        obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hcard
        have hj_mem : j ∈ I \ K := hj ▸ Finset.mem_singleton_self j
        have hjI := (Finset.mem_sdiff.1 hj_mem).1
        have hjK := (Finset.mem_sdiff.1 hj_mem).2
        have hins : insert j K = I := by
          ext x
          by_cases hx : x = j
          · subst hx; simp [hjI]
          · constructor
            · intro h; exact hsub (Finset.mem_of_mem_insert_of_ne h hx)
            · intro hxI
              by_cases hxK : x ∈ K
              · exact Finset.mem_insert_of_mem hxK
              · exfalso
                have : x ∈ ({j} : Finset (Fin n)) := hj ▸ Finset.mem_sdiff.2 ⟨hxI, hxK⟩
                exact hx (Finset.mem_singleton.1 this)
        exact hnot (Finset.mem_image.2 ⟨j, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hjK⟩, hins⟩)
      have h0 (z : Fin n → ℂ) : delBarCoeff W I z = 0 := by rw [hcoeff I z]; simp [hnsub]
      simp [h0]
  rw [← hpair0, hbij, Finset.sum_image fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have h1 : j₁ ∈ insert j₂ K := heq ▸ Finset.mem_insert_self j₁ K
    exact (Finset.mem_insert.1 h1).resolve_right (Finset.mem_sdiff.1 hj₁).2]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjK : j ∉ K := (Finset.mem_sdiff.1 hj).2
  have hd_eq (z : Fin n → ℂ) :
      delBarCoeff W (insert j K) z =
        (-1 : ℂ) ^ #{i ∈ K | i < j} * conjWirtingerDeriv w z (Pi.single j 1) := by
    rw [hcoeff _ z]
    simp only [Finset.subset_insert j K, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun i _ hne ↦ by
        have hneK : (insert j K).erase i ≠ K := fun h ↦ by
          have : j ∈ (insert j K).erase i :=
            Finset.mem_erase.2 ⟨hne.symm, Finset.mem_insert_self j K⟩
          rw [h] at this; exact hjK this
        simp [hneK]) (fun h ↦ absurd (Finset.mem_insert_self j K) h)]
    simp [Finset.erase_insert hjK, Finset.filter_insert]
  simp_rw [hd_eq, map_mul, map_pow, map_neg, map_one, mul_assoc]
  rw [integral_const_mul]
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    have hw0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hws hm)
    simp [hw0.conjWirtingerDeriv_eq]).symm

end MinimalNormProjection

/-! ### Local `H¹_loc` Extraction and Global Gluing -/

section LocalH1Extraction

private lemma memLp_restrict_compact_of_weighted {n : ℕ} {U L : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hL : IsCompact L) (hLU : L ⊆ U) {φ : (Fin n → ℂ) → ℝ} (hφ : ContinuousOn φ U)
    {f : (Fin n → ℂ) → ℂ}
    (hf : MemLp f 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ))) :
    MemLp f 2 ((piMeasure n).restrict L) := by
  have hφ_meas : Measurable (U.indicator φ) := measurable_indicator_of_continuousOn_open hU hφ
  obtain ⟨hmeas, hint_ind⟩ := (memLp_two_expWeightMeasure_iff hφ_meas).1 hf
  have hint_U : IntegrableOn (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-φ z)) U (piMeasure n) :=
    (integrableOn_exp_neg_iff_indicator_open hU).2 hint_ind
  have hmeas_L : AEStronglyMeasurable f ((piMeasure n).restrict L) :=
    hmeas.mono_measure (Measure.restrict_mono hLU le_rfl)
  rw [memLp_two_iff_integrable_sq_norm hmeas_L]
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · simp
  · obtain ⟨z₀, _, hmax⟩ := hL.exists_isMaxOn hLne (hφ.mono hLU)
    refine ((hint_U.mono_set hLU).const_mul (Real.exp (φ z₀))).mono' (hmeas_L.norm.pow 2) ?_
    filter_upwards [ae_restrict_mem hL.measurableSet] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : φ z ≤ φ z₀ := hmax hz
    have hexp : 1 ≤ Real.exp (φ z₀) * Real.exp (-φ z) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖f z‖ ^ 2 = ‖f z‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖f z‖ ^ 2 * (Real.exp (φ z₀) * Real.exp (-φ z)) :=
        mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
      _ = Real.exp (φ z₀) * (‖f z‖ ^ 2 * Real.exp (-φ z)) := by ring

private lemma eventually_bdd_integral_norm_sq_mollifyForm {n : ℕ} {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) {F : (Fin n → ℂ) → ℂ} (hF : MemLp F 2 (piMeasure n))
    (hF0 : ∀ z, z ∉ K → F z = 0) :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∫ z, ‖mollifyForm (piMeasure n) m F z‖ ^ 2 ∂(piMeasure n) ≤ C := by
  let μ := piMeasure n
  let B : Set (Fin n → ℂ) := K + closedBall (0 : Fin n → ℂ) 1
  have hB : IsCompact B := hK.add (isCompact_closedBall 0 1)
  have hF_loc : LocallyIntegrable F μ := hF.locallyIntegrable one_le_two
  have hF_ts : tsupport F ⊆ K :=
    closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (hF0 z hz0)) hK.isClosed
  have hr_le : ∀ᶠ m in atTop,
      (ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m).rOut ≤ 1 :=
    (ContDiffBump.tendsto_rOut_shrinking one_pos).eventually (Iic_mem_nhds one_pos)
  have hsupp_m : ∀ᶠ m in atTop, ∀ z, z ∉ B → mollifyForm μ m F z = 0 := by
    filter_upwards [hr_le] with m hm z hz
    have hts := tsupport_mollifyForm_subset (μ := μ) hF_ts hm
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hz (hts hmem)
  have hmem_m : ∀ᶠ m in atTop, MemLp (mollifyForm μ m F) 2 μ := by
    filter_upwards [hr_le] with m hm
    have hts := tsupport_mollifyForm_subset (μ := μ) hF_ts hm
    exact (contDiff_mollifyForm hF_loc m).continuous.memLp_of_hasCompactSupport
      (hB.of_isClosed_subset (isClosed_tsupport _) hts)
  have hF0_B : ∀ z, z ∉ B → F z = 0 := fun z hz ↦
    hF0 z fun hm ↦ hz ⟨z, hm, 0, mem_closedBall_self zero_le_one, add_zero z⟩
  have hlim := tendsto_integral_norm_sq_mul_weight_eventually (μ := μ) (w := fun _ ↦ (1 : ℝ))
    continuous_const (fun _ ↦ zero_le_one) hB hF hmem_m hF0_B hsupp_m
    (tendsto_eLpNorm_mollifyForm_sub hF)
  simp only [mul_one] at hlim
  exact ⟨(∫ z, ‖F z‖ ^ 2 ∂μ) + 1,
    hlim.eventually (Iic_mem_nhds (lt_add_one (∫ z, ‖F z‖ ^ 2 ∂μ)))⟩

private lemma exists_weak_deriv_on_open_of_mollify_bdd {n : ℕ} {V : Set (Fin n → ℂ)}
    {u χC : (Fin n → ℂ) → ℂ} (hχ_one : ∀ z ∈ closure V, χC z = 1)
    (hg_mem : MemLp (fun z ↦ χC z * u z) 2 (piMeasure n))
    (D : ((Fin n → ℂ) → ℂ) → (Fin n → ℂ) → ℂ)
    (hD_cont : ∀ {f : (Fin n → ℂ) → ℂ}, ContDiff ℝ ∞ f → Continuous (D f))
    (hD_cpt : ∀ {f : (Fin n → ℂ) → ℂ}, HasCompactSupport f → HasCompactSupport (D f))
    (hD_ibp : ∀ {f η : (Fin n → ℂ) → ℂ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ η → HasCompactSupport η →
      ∫ z, D f z * η z ∂(piMeasure n) = -∫ z, f z * D η z ∂(piMeasure n))
    (hD_ts : ∀ η : (Fin n → ℂ) → ℂ, tsupport (D η) ⊆ tsupport η)
    {C : ℝ} {m₀ : ℕ}
    (hbdd : ∀ m ≥ m₀,
      ∫ z, ‖D (mollifyForm (piMeasure n) m fun y ↦ χC y * u y) z‖ ^ 2 ∂(piMeasure n) ≤ C)
    (hcpt_m : ∀ m, HasCompactSupport (mollifyForm (piMeasure n) m fun y ↦ χC y * u y)) :
    ∃ d : (Fin n → ℂ) → ℂ,
      MemLp d 2 ((piMeasure n).restrict V) ∧
      ∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
        ∫ z, u z * D η z ∂(piMeasure n) = -∫ z, d z * η z ∂(piMeasure n) := by
  let μ := piMeasure n
  let g : (Fin n → ℂ) → ℂ := fun z ↦ χC z * u z
  have hg_loc : LocallyIntegrable g μ := hg_mem.locallyIntegrable one_le_two
  let fm (m : ℕ) : (Fin n → ℂ) → ℂ := mollifyForm μ m g
  have hfm_sm (m : ℕ) : ContDiff ℝ ∞ (fm m) := contDiff_mollifyForm hg_loc m
  have hDfm_mem (m : ℕ) : MemLp (D (fm m)) 2 (μ.restrict V) :=
    ((hD_cont (hfm_sm m)).memLp_of_hasCompactSupport (hD_cpt (hcpt_m m))).mono_measure
      Measure.restrict_le_self
  let R : ℝ := √(max C 0)
  let seq : ℕ → Lp ℂ 2 (μ.restrict V) := fun k ↦ (hDfm_mem (m₀ + k)).toLp (D (fm (m₀ + k)))
  have hseq_bdd (k : ℕ) : ‖seq k‖ ≤ R := by
    have hnorm_sq : ‖seq k‖ ^ 2 ≤ max C 0 := by
      have h1 : ‖seq k‖ ^ 2 = ∫ z in V, ‖D (fm (m₀ + k)) z‖ ^ 2 ∂μ := by
        have hre := (inner_self_eq_norm_sq (𝕜 := ℂ) (seq k)).symm
        rw [hre, L2.inner_def]
        have hint : Integrable (fun z ↦ inner ℂ (seq k z) (seq k z)) (μ.restrict V) :=
          L2.integrable_inner (seq k) (seq k)
        rw [← integral_re hint]
        refine integral_congr_ae ?_
        filter_upwards [(hDfm_mem (m₀ + k)).coeFn_toLp] with z hz
        rw [hz, inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hint_all : Integrable (fun z ↦ ‖D (fm (m₀ + k)) z‖ ^ 2) μ :=
        (((hD_cont (hfm_sm (m₀ + k))).norm.pow 2).integrable_of_hasCompactSupport
          ((hD_cpt (hcpt_m (m₀ + k))).norm.comp_left (zero_pow two_ne_zero)))
      rw [h1]
      exact (setIntegral_le_integral hint_all (.of_forall fun _ ↦ sq_nonneg _)).trans
        ((hbdd (m₀ + k) (Nat.le_add_right m₀ k)).trans (le_max_left C 0))
    exact Real.le_sqrt_of_sq_le hnorm_sq
  obtain ⟨y, σ, _, hσ, hy_lim⟩ := exists_weak_tendsto_subseq_hilbert hseq_bdd
  refine ⟨(y : (Fin n → ℂ) → ℂ), Lp.memLp y, fun η hη hηc hηs ↦ ?_⟩
  have hconjη_mem : MemLp (fun z ↦ conj (η z)) 2 (μ.restrict V) :=
    ((conjCLE.continuous.comp hη.continuous).memLp_of_hasCompactSupport
      (hηc.comp_left (map_zero _))).mono_measure Measure.restrict_le_self
  let zη : Lp ℂ 2 (μ.restrict V) := hconjη_mem.toLp (fun z ↦ conj (η z))
  have hlim1 : Tendsto (fun k ↦ ⟪zη, seq (σ k)⟫_ℂ) atTop
      (𝓝 (∫ z, (y : (Fin n → ℂ) → ℂ) z * η z ∂μ)) := by
    have heq : ⟪zη, y⟫_ℂ = ∫ z, (y : (Fin n → ℂ) → ℂ) z * η z ∂μ := by
      rw [L2.inner_def]
      conv_rhs =>
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun z hz ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hηs hm)]]
      refine integral_congr_ae ?_
      filter_upwards [hconjη_mem.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply', conj_conj, mul_comm]
    rw [← heq]; exact hy_lim zη
  have hterm (k : ℕ) :
      ⟪zη, seq (σ k)⟫_ℂ = -∫ z, fm (m₀ + σ k) z * D η z ∂μ := by
    have h1 : ⟪zη, seq (σ k)⟫_ℂ = ∫ z, D (fm (m₀ + σ k)) z * η z ∂μ := by
      rw [L2.inner_def]
      conv_rhs =>
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) fun z hz ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hz (hηs hm)]]
      refine integral_congr_ae ?_
      filter_upwards [hconjη_mem.coeFn_toLp, (hDfm_mem (m₀ + σ k)).coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, RCLike.inner_apply', conj_conj, mul_comm]
    rw [h1, hD_ibp (hfm_sm (m₀ + σ k)) hη hηc]
  have hDη_mem : MemLp (fun z ↦ conj (D η z)) 2 μ :=
    (conjCLE.continuous.comp (hD_cont hη)).memLp_of_hasCompactSupport
      ((hD_cpt hηc).comp_left (map_zero _))
  have hfm_mem (m : ℕ) : MemLp (fm m) 2 μ :=
    (hfm_sm m).continuous.memLp_of_hasCompactSupport (hcpt_m m)
  have hlim_int : Tendsto (fun m ↦ ∫ z, fm m z * D η z ∂μ) atTop (𝓝 (∫ z, g z * D η z ∂μ)) := by
    let wη : Lp ℂ 2 μ := hDη_mem.toLp (fun z ↦ conj (D η z))
    let G_lp : Lp ℂ 2 μ := hg_mem.toLp g
    let F_lp (m : ℕ) : Lp ℂ 2 μ := (hfm_mem m).toLp (fm m)
    have hF_tend : Tendsto F_lp atTop (𝓝 G_lp) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0 := (tendsto_eLpNorm_mollifyForm_sub hg_mem).eventually
        (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))
      filter_upwards [h0] with m hm
      rw [dist_eq_norm, Lp.norm_def]
      have hsub_ae : ((F_lp m - G_lp : Lp ℂ 2 μ) : (Fin n → ℂ) → ℂ) =ᵐ[μ] fm m - g := by
        filter_upwards [Lp.coeFn_sub (F_lp m) G_lp, (hfm_mem m).coeFn_toLp, hg_mem.coeFn_toLp] with
          z h1 h2 h3
        change ((F_lp m - G_lp : Lp ℂ 2 μ) : (Fin n → ℂ) → ℂ) z = fm m z - g z
        rw [h1, Pi.sub_apply, h2, h3]
      rw [eLpNorm_congr_ae hsub_ae]
      exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hm) ENNReal.ofReal_ne_top).2 hm |>.trans_eq
        (ENNReal.toReal_ofReal hε.le)
    have hinner_tend := ((innerSL ℂ wη).continuous.tendsto G_lp).comp hF_tend
    have hinner_eq (m : ℕ) : ⟪wη, F_lp m⟫_ℂ = ∫ z, fm m z * D η z ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hDη_mem.coeFn_toLp, (hfm_mem m).coeFn_toLp] with z h1 h2
      rw [h1, h2, RCLike.inner_apply', conj_conj, mul_comm]
    have hinner_G : ⟪wη, G_lp⟫_ℂ = ∫ z, g z * D η z ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hDη_mem.coeFn_toLp, hg_mem.coeFn_toLp] with z h1 h2
      rw [h1, h2, RCLike.inner_apply', conj_conj, mul_comm]
    simpa only [Function.comp_def, innerSL_apply_apply, hinner_eq, hinner_G] using hinner_tend
  have hshift : Tendsto (fun k ↦ m₀ + σ k) atTop atTop :=
    Filter.tendsto_atTop.2 fun b ↦
      (Filter.tendsto_atTop.1 hσ.tendsto_atTop b).mono fun k hk ↦ le_trans hk (Nat.le_add_left _ _)
  have hlim2 : Tendsto (fun k ↦ ⟪zη, seq (σ k)⟫_ℂ) atTop (𝓝 (-∫ z, g z * D η z ∂μ)) := by
    simp_rw [hterm]
    exact (hlim_int.comp hshift).neg
  have hg_eq_u : ∫ z, g z * D η z ∂μ = ∫ z, u z * D η z ∂μ := by
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ tsupport (D η)
    · have hzV : z ∈ closure V := subset_closure (hηs (hD_ts η hz))
      simp [g, hχ_one z hzV]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have huniq := tendsto_nhds_unique hlim1 hlim2
  rw [hg_eq_u] at huniq
  linear_combination huniq

private lemma exists_weak_wirtinger_on_subopen {n q : ℕ} {U V : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hV_cpt : IsCompact (closure V)) (hV_sub : closure V ⊆ U)
    {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {u v : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hu_mem : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      MemLp (u K) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)))
    (hv_cont : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ContinuousOn (v I) U)
    (hu_weak : HasWeakDelBarFormOn (piMeasure n) U q u v)
    (hu_adj : ∀ q' : ℕ, q = q' + 1 → HasWeakDelBarAdjOn (piMeasure n) U φ q' u 0) :
    ∃ wb w : Finset (Fin n) → Fin n → (Fin n → ℂ) → ℂ,
      ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∀ j : Fin n,
        MemLp (wb K j) 2 ((piMeasure n).restrict V) ∧
        MemLp (w K j) 2 ((piMeasure n).restrict V) ∧
        (∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
          ∫ z, u K z * dbarC η j z ∂(piMeasure n) = -∫ z, wb K j z * η z ∂(piMeasure n)) ∧
        (∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
          ∫ z, u K z * wderivC η j z ∂(piMeasure n) = -∫ z, w K j z * η z ∂(piMeasure n)) := by
  classical
  let μ := piMeasure n
  obtain ⟨χ, hχ_sm, _, hχ_one, hχ_cpt, hχ_sub⟩ := hV_cpt.exists_contDiff_cutoff hU hV_sub
  let K₀ : Set (Fin n → ℂ) := tsupport χ
  have hK₀_cpt : IsCompact K₀ := hχ_cpt.isCompact
  have hK₀_sub : K₀ ⊆ U := hχ_sub
  let χC : (Fin n → ℂ) → ℂ := fun z ↦ (χ z : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := ofRealCLM.contDiff.comp hχ_sm
  have hχC_cpt : HasCompactSupport χC := hχ_cpt.comp_left ofReal_zero
  have hχC_sub : tsupport χC ⊆ U := (tsupport_comp_subset ofReal_zero χ).trans hχ_sub
  have hχC_one : ∀ z ∈ closure V, χC z = 1 := fun z hz ↦ by
    have h1 : χ z = 1 := interior_subset (hχ_one hz)
    simp [χC, h1]
  -- Pick a compactly supported open neighborhood `W` of `K₀` inside `U` so `memLp` on `W` applies.
  obtain ⟨δ, hδ_pos, hpad_sub, hpad_cpt⟩ := exists_compact_pad_subset hU hK₀_cpt hK₀_sub
  let W : Set (Fin n → ℂ) := interior (K₀ + closedBall (0 : Fin n → ℂ) δ)
  have hW_open : IsOpen W := isOpen_interior
  have hK₀_W : K₀ ⊆ W := fun z hz ↦ by
    rw [mem_interior]
    exact ⟨ball z δ, fun y hy ↦ ⟨z, hz, y - z, mem_closedBall_zero_iff.2
      (by simpa [dist_eq_norm] using (mem_ball.1 hy).le), add_sub_cancel z y⟩,
      isOpen_ball, mem_ball_self hδ_pos⟩
  have hW_sub : W ⊆ U := interior_subset.trans hpad_sub
  have hu_W (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      MemLp (u K) 2 (μ.restrict W) :=
    (memLp_restrict_compact_of_weighted hU hpad_cpt hpad_sub hφ.continuousOn
      (hu_mem K hK)).mono_measure (Measure.restrict_mono interior_subset le_rfl)
  have hv_W (I : Finset (Fin n)) (hI : I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n))) :
      MemLp (v I) 2 (μ.restrict W) := by
    have hint : IntegrableOn (fun z ↦ ‖v I z‖ ^ 2) (K₀ + closedBall 0 δ) μ :=
      ((hv_cont I hI).mono hpad_sub).norm.pow 2 |>.integrableOn_compact hpad_cpt
    exact ((memLp_two_iff_integrable_sq_norm
      (((hv_cont I hI).mono hpad_sub).aestronglyMeasurable hpad_cpt.measurableSet)).2 hint
      |>.mono_measure (Measure.restrict_mono interior_subset le_rfl))
  have hmul_u (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n)))
      {a : (Fin n → ℂ) → ℂ} (ha : Continuous a) (ha0 : ∀ z, z ∉ K₀ → a z = 0) :
      MemLp (fun z ↦ a z * u K z) 2 μ ∧ ∀ z, z ∉ K₀ → a z * u K z = 0 := by
    refine ⟨(memLp_mul_of_memLp_restrict_of_zero_outside hW_open hK₀_cpt hK₀_W (hu_W K hK) ha
      ha0).1, fun z hz ↦ by simp [ha0 z hz]⟩
  have hχC_zero (z : Fin n → ℂ) (hz : z ∉ K₀) : χC z = 0 := by
    simp [χC, image_eq_zero_of_notMem_tsupport hz]
  have hdbarχ_zero (j : Fin n) (z : Fin n → ℂ) (hz : z ∉ K₀) : dbarC χC j z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz
      ((tsupport_conjWirtingerDeriv_subset' χC _ |>.trans (tsupport_comp_subset ofReal_zero χ)) hm)
  have hwderivχ_zero (j : Fin n) (z : Fin n → ℂ) (hz : z ∉ K₀) : wderivC χC j z = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz
      ((tsupport_wirtingerDeriv_subset' χC _ |>.trans (tsupport_comp_subset ofReal_zero χ)) hm)
  have hg_mem (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      MemLp (fun z ↦ χC z * u K z) 2 μ :=
    (hmul_u K hK hχC_sm.continuous hχC_zero).1
  have hg_loc (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) :
      LocallyIntegrable (fun z ↦ χC z * u K z) μ := (hg_mem K hK).locallyIntegrable one_le_two
  let fm (m : ℕ) (K : Finset (Fin n)) : (Fin n → ℂ) → ℂ :=
    mollifyForm μ m fun z ↦ χC z * u K z
  have hfm_sm (m : ℕ) (K : Finset (Fin n))
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) : ContDiff ℝ ∞ (fm m K) :=
    contDiff_mollifyForm (hg_loc K hK) m
  have hfm_cpt (m : ℕ) (K : Finset (Fin n))
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) : HasCompactSupport (fm m K) := by
    have hts_g : tsupport (fun z ↦ χC z * u K z) ⊆ K₀ :=
      closure_minimal (fun z hz ↦ by_contra fun hz0 ↦ hz (by simp [hχC_zero z hz0]))
        hK₀_cpt.isClosed
    have hts := tsupport_mollifyForm_subset (μ := μ) (m := m)
      (δ := (ContDiffBump.shrinking (c := (0 : Fin n → ℂ)) one_pos m).rOut) hts_g le_rfl
    exact (hK₀_cpt.add (isCompact_closedBall 0 _)).of_isClosed_subset (isClosed_tsupport _) hts
  -- Uniform `L²(μ)` bound on `dbarC (fm m K) j` for `K ∈ powersetCard q univ`, `j : Fin n`.
  have hdbar_bdd (K : Finset (Fin n)) (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n)))
      (j : Fin n) :
      ∃ C : ℝ, ∀ᶠ m in atTop, ∫ z, ‖dbarC (fm m K) j z‖ ^ 2 ∂μ ≤ C := by
    cases q with
    | zero =>
      have hK_empty : K = ∅ := Finset.card_eq_zero.1 (Finset.mem_powersetCard.1 hK).2
      subst hK_empty
      have hF_mem : MemLp (fun z ↦ χC z * v {j} z + dbarC χC j z * u ∅ z) 2 μ := by
        have h1 := (memLp_mul_of_memLp_restrict_of_zero_outside hW_open hK₀_cpt hK₀_W
          (hv_W {j} (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_singleton j⟩))
          hχC_sm.continuous hχC_zero).1
        have h2 := (hmul_u ∅ hK (continuous_conjWirtingerDeriv_c1 (hχC_sm.of_le (by simp)) _)
          (hdbarχ_zero j)).1
        exact h1.add h2
      have hF_zero (z : Fin n → ℂ) (hz : z ∉ K₀) :
          χC z * v {j} z + dbarC χC j z * u ∅ z = 0 := by
        simp [hχC_zero z hz, hdbarχ_zero j z hz]
      have hdbar_eq (m : ℕ) (x : Fin n → ℂ) :
          dbarC (fm m ∅) j x =
            mollifyForm μ m (fun z ↦ χC z * v {j} z + dbarC χC j z * u ∅ z) x := by
        let η := mollKer μ m x
        obtain ⟨hη_sm, hη_cpt⟩ := contDiff_hasCompactSupport_mollKer (μ := μ) m x
        have htest := hu_weak.2.2 (χC * η) (hχC_sm.mul hη_sm) hχC_cpt.mul_right
          ((tsupport_mul_subset_left (f := χC) (g := η)).trans hχC_sub) {j}
          (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_singleton j⟩)
        simp only [Finset.sum_singleton, Finset.filter_singleton, lt_self_iff_false, ↓reduceIte,
          Finset.card_empty, pow_zero, one_mul, Finset.erase_singleton] at htest
        have hleib (y : Fin n → ℂ) :
            conjWirtingerDeriv (χC * η) y (Pi.single j 1) =
              χC y * dbarC η j y + dbarC χC j y * η y := by
          have hm_eq := TauCeti.conjWirtingerDeriv_smul_apply (hχC_sm.differentiable (by simp) y)
            (hη_sm.differentiable (by simp) y) (Pi.single j 1)
          change conjWirtingerDeriv (fun t ↦ χC t * η t) y (Pi.single j 1) = _
          simpa only [dbarC_def, smul_eq_mul] using hm_eq
        simp_rw [hleib, mul_add] at htest
        have hi1 : Integrable (fun y ↦ (χC y * u ∅ y) * dbarC η j y) μ :=
          (hg_loc ∅ hK).integrable_smul_right_of_hasCompactSupport
            (continuous_conjWirtingerDeriv_c1 (hη_sm.of_le (by simp)) _)
            (hasCompactSupport_conjWirtingerDeriv' hη_cpt _)
        have hi2 : Integrable (fun y ↦ (dbarC χC j y * u ∅ y) * η y) μ :=
          (locallyIntegrableOn_integrable_mul_left (hu_weak.1 ∅ hK)
            ((continuous_conjWirtingerDeriv_c1 (hχC_sm.of_le (by simp)) _).mul hη_sm.continuous)
            ((hasCompactSupport_conjWirtingerDeriv' hχC_cpt _).mul_right)
            ((tsupport_mul_subset_left).trans
              ((tsupport_conjWirtingerDeriv_subset' _ _).trans hχC_sub))).congr
            (.of_forall fun _ ↦ by simp only [dbarC_def, Pi.mul_apply]; ring)
        have hi_v : Integrable (fun y ↦ (χC y * v {j} y) * η y) μ :=
          (locallyIntegrableOn_integrable_mul_left
            (hu_weak.2.1 {j} (Finset.mem_powersetCard.2
              ⟨Finset.subset_univ _, Finset.card_singleton j⟩))
            (hχC_sm.continuous.mul hη_sm.continuous) hχC_cpt.mul_right
            ((tsupport_mul_subset_left).trans hχC_sub)).congr
            (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)
        have hsplit : ∫ y, u ∅ y * (χC y * dbarC η j y) + u ∅ y * (dbarC χC j y * η y) ∂μ =
            ∫ y, (χC y * u ∅ y) * dbarC η j y ∂μ + ∫ y, (dbarC χC j y * u ∅ y) * η y ∂μ :=
          (integral_congr_ae (.of_forall fun _ ↦ by ring)).trans (integral_add hi1 hi2)
        rw [hsplit] at htest
        rw [dbarC_mollifyForm_eq (hg_loc ∅ hK) m j x, mollifyForm_eq_integral]
        have hR : ∫ y, (χC y * v {j} y + dbarC χC j y * u ∅ y) * η y ∂μ =
            ∫ y, v {j} y * (χC * η) y ∂μ + ∫ y, (dbarC χC j y * u ∅ y) * η y ∂μ := by
          simp_rw [add_mul]
          rw [integral_add hi_v hi2]
          congr 1; exact integral_congr_ae (.of_forall fun y ↦ by simp only [Pi.mul_apply]; ring)
        rw [show mollKer μ m x = η from rfl, hR]
        linear_combination -htest
      obtain ⟨C, hC⟩ := eventually_bdd_integral_norm_sq_mollifyForm hK₀_cpt hF_mem hF_zero
      refine ⟨C, hC.mono fun m hm ↦ ?_⟩
      simpa only [hdbar_eq m] using hm
    | succ q' =>
      have hadj_φ : HasWeakDelBarAdjOn μ U φ q' u 0 := hu_adj q' rfl
      have hadj_0_raw := hasWeakDelBarAdjOn_add_weight hU hφ.continuousOn hφ.neg hadj_φ
      have hφ_cancel : (fun z ↦ φ z + -φ z) = (0 : (Fin n → ℂ) → ℝ) := by ext z; simp
      rw [hφ_cancel] at hadj_0_raw
      let θ₀ : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun L z ↦
        (0 : Finset (Fin n) → (Fin n → ℂ) → ℂ) L z +
          ∑ i ∈ Finset.univ \ L, (-1 : ℂ) ^ #{a ∈ L | a < i} *
            wderivC (fun y ↦ ((-φ) y : ℂ)) i z * u (insert i L) z
      have hB_bdd (M : Finset (Fin n))
          (hM : M ∈ powersetCard (q' + 2) (Finset.univ : Finset (Fin n))) :
          ∃ C : ℝ, ∀ᶠ m in atTop, ∫ z, ‖delBarCoeff (fm m) M z‖ ^ 2 ∂μ ≤ C := by
        let B : (Fin n → ℂ) → ℂ := fun z ↦ χC z * v M z +
          ∑ i ∈ M, (-1 : ℂ) ^ #{a ∈ M | a < i} * dbarC χC i z * u (M.erase i) z
        have hB_mem : MemLp B 2 μ := by
          have h1 := (memLp_mul_of_memLp_restrict_of_zero_outside hW_open hK₀_cpt hK₀_W
            (hv_W M hM) hχC_sm.continuous hχC_zero).1
          have h2 : MemLp (fun z ↦ ∑ i ∈ M, (-1 : ℂ) ^ #{a ∈ M | a < i} * dbarC χC i z *
              u (M.erase i) z) 2 μ := by
            refine memLp_finsetSum M fun i hi ↦ ?_
            have hI : M.erase i ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)) :=
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
            exact (hmul_u _ hI (continuous_const.mul (continuous_conjWirtingerDeriv_c1
              (hχC_sm.of_le (by simp)) _))
              (fun z hz ↦ by simp [← dbarC_def, hdbarχ_zero i z hz])).1
          exact h1.add h2
        have hB_zero (z : Fin n → ℂ) (hz : z ∉ K₀) : B z = 0 := by
          simp [B, hχC_zero z hz, hdbarχ_zero _ z hz]
        obtain ⟨C, hC⟩ := eventually_bdd_integral_norm_sq_mollifyForm hK₀_cpt hB_mem hB_zero
        refine ⟨C, hC.mono fun m hm ↦ ?_⟩
        have heq (x : Fin n → ℂ) : delBarCoeff (fm m) M x = mollifyForm μ m B x :=
          delBarCoeff_mollifyForm_cutoff_eq hu_weak hχC_sm hχC_cpt hχC_sub hg_loc m hM x
        simpa only [heq] using hm
      have hD_bdd (L : Finset (Fin n))
          (hL : L ∈ powersetCard q' (Finset.univ : Finset (Fin n))) :
          ∃ C : ℝ, ∀ᶠ m in atTop, ∫ z, ‖weightedDelBarAdj 0 (fm m) L z‖ ^ 2 ∂μ ≤ C := by
        let D_L : (Fin n → ℂ) → ℂ := fun z ↦ χC z * θ₀ L z -
          ∑ i ∈ Finset.univ \ L, (-1 : ℂ) ^ #{a ∈ L | a < i} *
            wderivC χC i z * u (insert i L) z
        -- Smooth global extension of `χC * wderivC (-φ) i` vanishes outside `K₀`.
        have ha_cont (i : Fin n) : Continuous fun z ↦
            χC z * ((-1 : ℂ) ^ #{a ∈ L | a < i} * wderivC (fun y ↦ ((-φ) y : ℂ)) i z) := by
          have hw_cont : ContinuousOn (fun z ↦ wderivC (fun y ↦ ((-φ) y : ℂ)) i z) U := by
            have hdf := (ofRealCLM.contDiff.comp_contDiffOn hφ.neg).fderiv_of_isOpen hU (m := 0)
              (by norm_num)
            simp only [wderivC_def, wirtingerDeriv_apply]
            exact (((hdf.continuousOn.clm_apply continuousOn_const).sub
              ((hdf.continuousOn.clm_apply continuousOn_const).const_smul Complex.I)).const_smul
                (2 : ℂ)⁻¹)
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hz : z ∈ U
          · exact hχC_sm.continuous.continuousAt.mul
              (continuousAt_const.mul (hw_cont.continuousAt (hU.mem_nhds hz)))
          · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
            have h0 : χC =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hz (hχC_sub hm)
            filter_upwards [h0] with y hy; simp [hy]
        have hD_mem : MemLp D_L 2 μ := by
          have h1 : MemLp (fun z ↦ χC z * θ₀ L z) 2 μ := by
            have heq : (fun z ↦ χC z * θ₀ L z) = fun z ↦
                ∑ i ∈ Finset.univ \ L,
                  (χC z * ((-1 : ℂ) ^ #{a ∈ L | a < i} * wderivC (fun y ↦ ((-φ) y : ℂ)) i z)) *
                    u (insert i L) z := by
              ext z; simp only [θ₀, Pi.zero_apply, zero_add, Finset.mul_sum]; congr 1
              ext i; ring
            rw [heq]
            refine memLp_finsetSum (Finset.univ \ L) fun i hi ↦ ?_
            have hI : insert i L ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)) :=
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hi).2,
                  (Finset.mem_powersetCard.1 hL).2]⟩
            exact (hmul_u _ hI (ha_cont i) (fun z hz ↦ by simp [hχC_zero z hz])).1
          have h2 : MemLp (fun z ↦ ∑ i ∈ Finset.univ \ L, (-1 : ℂ) ^ #{a ∈ L | a < i} *
              wderivC χC i z * u (insert i L) z) 2 μ := by
            refine memLp_finsetSum (Finset.univ \ L) fun i hi ↦ ?_
            have hI : insert i L ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)) :=
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
                rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hi).2,
                  (Finset.mem_powersetCard.1 hL).2]⟩
            exact (hmul_u _ hI (continuous_const.mul (continuous_wirtingerDeriv_c1
              (hχC_sm.of_le (by simp)) _))
              (fun z hz ↦ by simp [← wderivC_def, hwderivχ_zero i z hz])).1
          exact h1.sub h2
        have hD_zero (z : Fin n → ℂ) (hz : z ∉ K₀) : D_L z = 0 := by
          simp [D_L, hχC_zero z hz, hwderivχ_zero _ z hz]
        obtain ⟨C, hC⟩ := eventually_bdd_integral_norm_sq_mollifyForm hK₀_cpt hD_mem hD_zero
        refine ⟨C, hC.mono fun m hm ↦ ?_⟩
        have heq (x : Fin n → ℂ) : weightedDelBarAdj 0 (fm m) L x = mollifyForm μ m D_L x := by
          have hraw := weightedDelBarAdj_mollifyForm_cutoff_eq (φ := 0) (φ_ext := 0) contDiff_const
            hadj_0_raw hχ_sm hχ_cpt hχ_sub (fun _ _ ↦ EventuallyEq.rfl) hg_loc m hL x
          dsimp only at hraw
          have hd0 (i : Fin n) (y : Fin n → ℂ) :
              wderivC (fun t ↦ ((0 : (Fin n → ℂ) → ℝ) t : ℂ)) i y = 0 := by
            simp [wderivC_def]
          simp only [hd0, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero, add_zero] at hraw
          exact hraw
        simpa only [heq] using hm
      choose CB hCB using hB_bdd
      choose CD hCD using hD_bdd
      have hCB_all : ∀ᶠ m in atTop,
          ∀ (M : Finset (Fin n)) (hM : M ∈ powersetCard (q' + 2) (Finset.univ : Finset (Fin n))),
            ∫ z, ‖delBarCoeff (fm m) M z‖ ^ 2 ∂μ ≤ CB M hM := by
        have hall := (Filter.eventually_all_finset
          (powersetCard (q' + 2) (Finset.univ : Finset (Fin n))).attach).2
          fun M _ ↦ hCB M.1 M.2
        exact hall.mono fun m hm M hM ↦ hm ⟨M, hM⟩ (Finset.mem_attach _ _)
      have hCD_all : ∀ᶠ m in atTop,
          ∀ (L : Finset (Fin n)) (hL : L ∈ powersetCard q' (Finset.univ : Finset (Fin n))),
            ∫ z, ‖weightedDelBarAdj 0 (fm m) L z‖ ^ 2 ∂μ ≤ CD L hL := by
        have hall := (Filter.eventually_all_finset
          (powersetCard q' (Finset.univ : Finset (Fin n))).attach).2
          fun L _ ↦ hCD L.1 L.2
        exact hall.mono fun m hm L hL ↦ hm ⟨L, hL⟩ (Finset.mem_attach _ _)
      refine ⟨(∑ M ∈ (powersetCard (q' + 2) Finset.univ).attach, CB M.1 M.2) +
          (∑ L ∈ (powersetCard q' Finset.univ).attach, CD L.1 L.2), ?_⟩
      filter_upwards [hCB_all, hCD_all] with m hmB hmD
      let fm' : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun I ↦
        if hI : I ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)) then fm m I else 0
      have hfm'_c2 (I : Finset (Fin n)) : ContDiff ℝ 2 (fm' I) := by
        dsimp only [fm']; split_ifs with hI
        · exact (hfm_sm m I hI).of_le (by simp)
        · exact contDiff_const
      have hfm'_cpt (I : Finset (Fin n)) : HasCompactSupport (fm' I) := by
        dsimp only [fm']; split_ifs with hI
        · exact hfm_cpt m I hI
        · exact HasCompactSupport.zero
      have hmkh := morrey_kohn_hormander_identity (μ := μ) isOpen_univ (φ := 0) contDiffOn_const
        q' hfm'_c2 hfm'_cpt (fun _ ↦ subset_univ _)
      have hlevi0 (L : Finset (Fin n)) (z : Fin n → ℂ) :
          (leviForm (0 : (Fin n → ℂ) → ℝ) z (signedFormSlice fm' L z)
            (signedFormSlice fm' L z)).re = 0 := by
        simp [TauCeti.re_leviForm_apply]
      simp only [hlevi0, integral_zero, Finset.sum_const_zero, add_zero,
        Pi.zero_apply, neg_zero, Real.exp_zero, mul_one] at hmkh
      have hterm_le : ∫ z, ‖dbarC (fm m K) j z‖ ^ 2 ∂μ ≤
          ∑ I ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)), ∑ i : Fin n,
            ∫ z, ‖conjWirtingerDeriv (fm' I) z (Pi.single i 1)‖ ^ 2 ∂μ := by
        have h1 : ∫ z, ‖dbarC (fm m K) j z‖ ^ 2 ∂μ =
            ∫ z, ‖conjWirtingerDeriv (fm' K) z (Pi.single j 1)‖ ^ 2 ∂μ := by
          simp only [fm', hK, ↓reduceDIte, dbarC_def]
        rw [h1]
        have hinner : ∫ z, ‖conjWirtingerDeriv (fm' K) z (Pi.single j 1)‖ ^ 2 ∂μ ≤
            ∑ i : Fin n, ∫ z, ‖conjWirtingerDeriv (fm' K) z (Pi.single i 1)‖ ^ 2 ∂μ :=
          Finset.single_le_sum
            (f := fun i ↦ ∫ z, ‖conjWirtingerDeriv (fm' K) z (Pi.single i 1)‖ ^ 2 ∂μ)
            (fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ j)
        exact hinner.trans (Finset.single_le_sum
          (f := fun I ↦ ∑ i : Fin n,
            ∫ z, ‖conjWirtingerDeriv (fm' I) z (Pi.single i 1)‖ ^ 2 ∂μ)
          (fun I _ ↦ Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hK)
      have hdel_eq (M : Finset (Fin n))
          (hM : M ∈ powersetCard (q' + 2) (Finset.univ : Finset (Fin n))) (z : Fin n → ℂ) :
          delBarCoeff fm' M z = delBarCoeff (fm m) M z := by
        rw [delBarCoeff_def, delBarCoeff_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hI : M.erase i ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.1 hM).2]; rfl⟩
        simp only [fm', hI, ↓reduceDIte]
      have hadj_eq (L : Finset (Fin n))
          (hL : L ∈ powersetCard q' (Finset.univ : Finset (Fin n))) (z : Fin n → ℂ) :
          weightedDelBarAdj 0 fm' L z = weightedDelBarAdj 0 (fm m) L z := by
        rw [weightedDelBarAdj_def, weightedDelBarAdj_def]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hI : insert i L ∈ powersetCard (q' + 1) (Finset.univ : Finset (Fin n)) :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
            rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hi).2,
              (Finset.mem_powersetCard.1 hL).2]⟩
        simp only [fm', hI, ↓reduceDIte]
      rw [← hmkh] at hterm_le
      have hB_sum : ∑ M ∈ powersetCard (q' + 2) (Finset.univ : Finset (Fin n)),
            ∫ z, ‖delBarCoeff fm' M z‖ ^ 2 ∂μ ≤
          ∑ M ∈ (powersetCard (q' + 2) Finset.univ).attach, CB M.1 M.2 := by
        rw [← Finset.sum_attach (powersetCard (q' + 2) Finset.univ)]
        refine Finset.sum_le_sum fun M _ ↦ ?_
        simp_rw [hdel_eq M.1 M.2]; exact hmB M.1 M.2
      have hD_sum : ∑ L ∈ powersetCard q' (Finset.univ : Finset (Fin n)),
            ∫ z, ‖weightedDelBarAdj 0 fm' L z‖ ^ 2 ∂μ ≤
          ∑ L ∈ (powersetCard q' Finset.univ).attach, CD L.1 L.2 := by
        rw [← Finset.sum_attach (powersetCard q' Finset.univ)]
        refine Finset.sum_le_sum fun L _ ↦ ?_
        simp_rw [hadj_eq L.1 L.2]; exact hmD L.1 L.2
      exact hterm_le.trans (add_le_add hB_sum hD_sum)
  have hex (K : Finset (Fin n)) (j : Fin n) :
      ∃ p : ((Fin n → ℂ) → ℂ) × ((Fin n → ℂ) → ℂ),
        K ∈ powersetCard q (Finset.univ : Finset (Fin n)) →
          MemLp p.1 2 (μ.restrict V) ∧ MemLp p.2 2 (μ.restrict V) ∧
          (∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
            ∫ z, u K z * dbarC η j z ∂μ = -∫ z, p.1 z * η z ∂μ) ∧
          (∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V →
            ∫ z, u K z * wderivC η j z ∂μ = -∫ z, p.2 z * η z ∂μ) := by
    by_cases hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))
    · obtain ⟨C, hC⟩ := hdbar_bdd K hK j
      obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hC
      obtain ⟨db, hdb_mem, hdb_ibp⟩ := exists_weak_deriv_on_open_of_mollify_bdd
        hχC_one (hg_mem K hK) (fun f ↦ dbarC f j)
        (fun hf ↦ continuous_conjWirtingerDeriv_c1 (hf.of_le (by simp)) _)
        (fun hfc ↦ hasCompactSupport_conjWirtingerDeriv' hfc _)
        (fun hf hη hηc ↦ integral_dbarC_mul_eq_neg (hf.of_le (by simp)) (hη.of_le (by simp)) hηc j)
        (fun η ↦ tsupport_conjWirtingerDeriv_subset' η _)
        hm₀ (fun m ↦ hfm_cpt m K hK)
      have hw_bdd (m : ℕ) (hm : m ≥ m₀) :
          ∫ z, ‖wderivC (fm m K) j z‖ ^ 2 ∂μ ≤ C := by
        have heq := integral_norm_wirtingerDeriv_sq_eq_conjWirtingerDeriv_sq (μ := μ)
          ((hfm_sm m K hK).of_le (by simp)) (hfm_cpt m K hK) j
        simpa only [wderivC_def, dbarC_def, heq] using hm₀ m hm
      obtain ⟨dw, hdw_mem, hdw_ibp⟩ := exists_weak_deriv_on_open_of_mollify_bdd
        hχC_one (hg_mem K hK) (fun f ↦ wderivC f j)
        (fun hf ↦ continuous_wirtingerDeriv_c1 (hf.of_le (by simp)) _)
        (fun hfc ↦ hasCompactSupport_wirtingerDeriv' hfc _)
        (fun hf hη hηc ↦ integral_wderivC_mul_eq_neg (hf.of_le (by simp)) (hη.of_le (by simp))
          hηc j)
        (fun η ↦ tsupport_wirtingerDeriv_subset' η _)
        hw_bdd (fun m ↦ hfm_cpt m K hK)
      exact ⟨(db, dw), fun _ ↦ ⟨hdb_mem, hdw_mem, hdb_ibp, hdw_ibp⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hK⟩
  choose p hp using hex
  exact ⟨fun K j ↦ (p K j).1, fun K j ↦ (p K j).2, fun K hK j ↦ hp K j hK⟩

/-- **Global `H¹_loc` extraction for Kohn minimal-norm `∂̄`-solutions**: if `u ∈ L²(U, φ)` solves
`∂̄ u = v` distributionally with continuous `v` and (when `q = q' + 1`) `ϑ_φ u = 0` for a `C²`
weight `φ` on open `U`, then every component `u K` has global weak Wirtinger derivatives
`∂̄_j u_K, ∂_j u_K ∈ L²_loc(U)`. -/
theorem exists_weak_wirtinger_h1_loc_of_dbar_and_adj {n q : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {φ : (Fin n → ℂ) → ℝ} (hφ : ContDiffOn ℝ 2 φ U)
    {u v : Finset (Fin n) → (Fin n → ℂ) → ℂ}
    (hu_mem : ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)),
      MemLp (u K) 2 (expWeightMeasure ((piMeasure n).restrict U) (U.indicator φ)))
    (hv_cont : ∀ I ∈ powersetCard (q + 1) (Finset.univ : Finset (Fin n)), ContinuousOn (v I) U)
    (hu_weak : HasWeakDelBarFormOn (piMeasure n) U q u v)
    (hu_adj : ∀ q' : ℕ, q = q' + 1 → HasWeakDelBarAdjOn (piMeasure n) U φ q' u 0) :
    ∃ wb w : Finset (Fin n) → Fin n → (Fin n → ℂ) → ℂ,
      ∀ K ∈ powersetCard q (Finset.univ : Finset (Fin n)), ∀ j : Fin n,
        (∀ L : Set (Fin n → ℂ), IsCompact L → L ⊆ U →
          MemLp (wb K j) 2 ((piMeasure n).restrict L) ∧
          MemLp (w K j) 2 ((piMeasure n).restrict L)) ∧
        LocallyIntegrableOn (wb K j) U (piMeasure n) ∧
        LocallyIntegrableOn (w K j) U (piMeasure n) ∧
        (∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
          ∫ z, u K z * dbarC η j z ∂(piMeasure n) = -∫ z, wb K j z * η z ∂(piMeasure n)) ∧
        (∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ U →
          ∫ z, u K z * wderivC η j z ∂(piMeasure n) = -∫ z, w K j z * η z ∂(piMeasure n)) := by
  classical
  let μ := piMeasure n
  obtain ⟨C, hC_mono, hC_cpt, hC_sub, hC_int, hC_union, hC_cov⟩ := exists_compact_exhaustion_open hU
  let V : ℕ → Set (Fin n → ℂ) := fun m ↦ interior (C (m + 1))
  have hV_open (m : ℕ) : IsOpen (V m) := isOpen_interior
  have hV_mono : Monotone V := fun _ _ hle ↦ interior_mono (hC_mono (Nat.add_le_add_right hle 1))
  have hV_cl_sub (m : ℕ) : closure (V m) ⊆ C (m + 1) :=
    closure_minimal interior_subset (hC_cpt (m + 1)).isClosed
  have hV_cl_cpt (m : ℕ) : IsCompact (closure (V m)) :=
    (hC_cpt (m + 1)).of_isClosed_subset isClosed_closure (hV_cl_sub m)
  have hV_cl_U (m : ℕ) : closure (V m) ⊆ U := (hV_cl_sub m).trans (hC_sub (m + 1))
  have hV_sub_U (m : ℕ) : V m ⊆ U := subset_closure.trans (hV_cl_U m)
  have hC_sub_V (m : ℕ) : C m ⊆ V m := hC_int m
  have hV_fin (m : ℕ) : IsFiniteMeasure (μ.restrict (V m)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (subset_closure.trans (hV_cl_sub m)))
        (hC_cpt (m + 1)).measure_lt_top⟩
  have hloc_ex (m : ℕ) := exists_weak_wirtinger_on_subopen hU (hV_cl_cpt m)
    (hV_cl_U m) hφ hu_mem hv_cont hu_weak hu_adj
  choose wb_loc w_loc hloc_spec using hloc_ex
  have hoverlap {r s : ℕ} (hrs : r ≤ s) {K : Finset (Fin n)}
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) (j : Fin n) :
      wb_loc r K j =ᵐ[μ.restrict (V r)] wb_loc s K j ∧
      w_loc r K j =ᵐ[μ.restrict (V r)] w_loc s K j := by
    have hVs : V r ⊆ V s := hV_mono hrs
    have hfin := hV_fin r
    have hli_b_r : LocallyIntegrableOn (wb_loc r K j) (V r) μ :=
      IntegrableOn.locallyIntegrableOn ((hloc_spec r K hK j).1.integrable one_le_two)
    have hli_b_s : LocallyIntegrableOn (wb_loc s K j) (V r) μ :=
      IntegrableOn.locallyIntegrableOn
        (((hloc_spec s K hK j).1.mono_measure (Measure.restrict_mono hVs le_rfl)).integrable
          one_le_two)
    have hli_w_r : LocallyIntegrableOn (w_loc r K j) (V r) μ :=
      IntegrableOn.locallyIntegrableOn ((hloc_spec r K hK j).2.1.integrable one_le_two)
    have hli_w_s : LocallyIntegrableOn (w_loc s K j) (V r) μ :=
      IntegrableOn.locallyIntegrableOn
        (((hloc_spec s K hK j).2.1.mono_measure (Measure.restrict_mono hVs le_rfl)).integrable
          one_le_two)
    have htest (d₁ d₂ : (Fin n → ℂ) → ℂ)
        (hd₁ : LocallyIntegrableOn d₁ (V r) μ) (hd₂ : LocallyIntegrableOn d₂ (V r) μ)
        (heq : ∀ η : (Fin n → ℂ) → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ V r →
          ∫ z, d₁ z * η z ∂μ = ∫ z, d₂ z * η z ∂μ) :
        d₁ =ᵐ[μ.restrict (V r)] d₂ := by
      have hz := (hV_open r).ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd₁.sub hd₂)
        fun g hg hgc hgs ↦ by
          let η : (Fin n → ℂ) → ℂ := fun z ↦ (g z : ℂ)
          have hη_sm : ContDiff ℝ ∞ η := ofRealCLM.contDiff.comp hg
          have hη_cpt : HasCompactSupport η := hgc.comp_left ofReal_zero
          have hη_sub : tsupport η ⊆ V r := (tsupport_comp_subset ofReal_zero g).trans hgs
          have h1 := locallyIntegrableOn_integrable_mul_right hd₁ hη_sm.continuous hη_cpt hη_sub
          have h2 := locallyIntegrableOn_integrable_mul_right hd₂ hη_sm.continuous hη_cpt hη_sub
          have hsmul (z : Fin n → ℂ) : g z • (d₁ z - d₂ z) = d₁ z * η z - d₂ z * η z := by
            simp only [η, Complex.real_smul]; ring
          simp_rw [Pi.sub_apply, hsmul]
          rw [integral_sub h1 h2, heq η hη_sm hη_cpt hη_sub, sub_self]
      rw [EventuallyEq, ae_restrict_iff' (hV_open r).measurableSet]
      filter_upwards [hz] with z hz hzV
      simpa only [Pi.sub_apply, sub_eq_zero] using hz hzV
    refine ⟨htest _ _ hli_b_r hli_b_s fun η hη hηc hηs ↦ neg_injective ?_,
      htest _ _ hli_w_r hli_w_s fun η hη hηc hηs ↦ neg_injective ?_⟩
    · exact ((hloc_spec r K hK j).2.2.1 η hη hηc hηs).symm.trans
        ((hloc_spec s K hK j).2.2.1 η hη hηc (hηs.trans hVs))
    · exact ((hloc_spec r K hK j).2.2.2 η hη hηc hηs).symm.trans
        ((hloc_spec s K hK j).2.2.2 η hη hηc (hηs.trans hVs))
  let wb : Finset (Fin n) → Fin n → (Fin n → ℂ) → ℂ := fun K j z ↦
    if hz : ∃ m, z ∈ V m then wb_loc (Nat.find hz) K j z else 0
  let w : Finset (Fin n) → Fin n → (Fin n → ℂ) → ℂ := fun K j z ↦
    if hz : ∃ m, z ∈ V m then w_loc (Nat.find hz) K j z else 0
  have hglue (m : ℕ) {K : Finset (Fin n)}
      (hK : K ∈ powersetCard q (Finset.univ : Finset (Fin n))) (j : Fin n) :
      wb K j =ᵐ[μ.restrict (V m)] wb_loc m K j ∧ w K j =ᵐ[μ.restrict (V m)] w_loc m K j := by
    have hall_b : ∀ᵐ z ∂μ, ∀ r : Fin (m + 1), z ∈ V r.1 → wb_loc r.1 K j z = wb_loc m K j z :=
      ae_all_iff.2 fun r ↦ (ae_restrict_iff' (hV_open r.1).measurableSet).1
        (hoverlap (Nat.lt_succ_iff.1 r.2) hK j).1
    have hall_w : ∀ᵐ z ∂μ, ∀ r : Fin (m + 1), z ∈ V r.1 → w_loc r.1 K j z = w_loc m K j z :=
      ae_all_iff.2 fun r ↦ (ae_restrict_iff' (hV_open r.1).measurableSet).1
        (hoverlap (Nat.lt_succ_iff.1 r.2) hK j).2
    constructor
    · rw [EventuallyEq, ae_restrict_iff' (hV_open m).measurableSet]
      filter_upwards [hall_b] with z hz hzV
      have hex : ∃ r, z ∈ V r := ⟨m, hzV⟩
      have hle : Nat.find hex ≤ m := Nat.find_min' hex hzV
      simp only [wb, hex, ↓reduceDIte]
      exact hz ⟨Nat.find hex, Nat.lt_succ_of_le hle⟩ (Nat.find_spec hex)
    · rw [EventuallyEq, ae_restrict_iff' (hV_open m).measurableSet]
      filter_upwards [hall_w] with z hz hzV
      have hex : ∃ r, z ∈ V r := ⟨m, hzV⟩
      have hle : Nat.find hex ≤ m := Nat.find_min' hex hzV
      simp only [w, hex, ↓reduceDIte]
      exact hz ⟨Nat.find hex, Nat.lt_succ_of_le hle⟩ (Nat.find_spec hex)
  refine ⟨wb, w, fun K hK j ↦ ?_⟩
  have hmem_L (L : Set (Fin n → ℂ)) (hL : IsCompact L) (hLU : L ⊆ U) :
      MemLp (wb K j) 2 (μ.restrict L) ∧ MemLp (w K j) 2 (μ.restrict L) := by
    obtain ⟨m, hm⟩ := hC_cov L hLU hL
    have hLV : L ⊆ V m := hm.trans (hC_sub_V m)
    have hmono := Measure.restrict_mono hLV le_rfl (μ := μ)
    exact ⟨((hloc_spec m K hK j).1.ae_eq (hglue m hK j).1.symm).mono_measure hmono,
      ((hloc_spec m K hK j).2.1.ae_eq (hglue m hK j).2.symm).mono_measure hmono⟩
  have hli_U : LocallyIntegrableOn (wb K j) U μ ∧ LocallyIntegrableOn (w K j) U μ := by
    constructor <;> intro z hz
    · have hz' : z ∈ ⋃ m, C m := by rwa [hC_union]
      obtain ⟨m, hm⟩ := mem_iUnion.1 hz'
      have hfin := hV_fin m
      refine ⟨V m, nhdsWithin_le_nhds ((hV_open m).mem_nhds (hC_sub_V m hm)), ?_⟩
      exact (((hloc_spec m K hK j).1.ae_eq (hglue m hK j).1.symm).integrable one_le_two)
    · have hz' : z ∈ ⋃ m, C m := by rwa [hC_union]
      obtain ⟨m, hm⟩ := mem_iUnion.1 hz'
      have hfin := hV_fin m
      refine ⟨V m, nhdsWithin_le_nhds ((hV_open m).mem_nhds (hC_sub_V m hm)), ?_⟩
      exact (((hloc_spec m K hK j).2.1.ae_eq (hglue m hK j).2.symm).integrable one_le_two)
  refine ⟨hmem_L, hli_U.1, hli_U.2, fun η hη hηc hηs ↦ ?_, fun η hη hηc hηs ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hC_cov (tsupport η) hηs hηc.isCompact
    have hηV : tsupport η ⊆ V m := hm.trans (hC_sub_V m)
    rw [(hloc_spec m K hK j).2.2.1 η hη hηc hηV]
    congr 1
    conv_lhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V m) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm' ↦ hz (hηV hm')]]
    conv_rhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V m) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm' ↦ hz (hηV hm')]]
    exact integral_congr_ae ((hglue m hK j).1.symm.mono fun z hz ↦ by dsimp only; rw [hz])
  · obtain ⟨m, hm⟩ := hC_cov (tsupport η) hηs hηc.isCompact
    have hηV : tsupport η ⊆ V m := hm.trans (hC_sub_V m)
    rw [(hloc_spec m K hK j).2.2.2 η hη hηc hηV]
    congr 1
    conv_lhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V m) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm' ↦ hz (hηV hm')]]
    conv_rhs =>
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V m) fun z hz ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm' ↦ hz (hηV hm')]]
    exact integral_congr_ae ((hglue m hK j).2.symm.mono fun z hz ↦ by dsimp only; rw [hz])

end LocalH1Extraction

end Complex
