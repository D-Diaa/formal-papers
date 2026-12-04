module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.EuclideanDiffusionIto

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Process.StochasticInterval

/-!
# Additive-Noise, Stopped-Additive-Noise, and 3D Squared Bessel Euclidean Itô Formulas

Ready-to-apply additive-noise and stopped-additive-noise specializations of the finite-dimensional
Euclidean `C²` Itô formula (`EuclideanDiffusionIto`), the bounded-gradient `L²` martingale
upgrade to `indepMultiIto`, and `[Nontrivial]` 3-dimensional squared Bessel witnesses on
`piGluedWienerMeasure (Fin 3)`:

1. **Additive-noise global `C²(ℝᵈ)` Euclidean Itô formulas**:
   `ito_formula_additive_contDiff_euclidean` and
   `ito_formula_additive_contDiff_euclidean_predictable`.
2. **Stopped additive-noise open-domain `C²(U)` Euclidean Itô formulas**:
   `ito_formula_stopped_additive_contDiffOn_euclidean` and
   `ito_formula_stopped_additive_contDiffOn_euclidean_predictable`.
3. **Bounded-gradient `L²` martingale bridges to `indepMultiIto`**:
   `IsFilteredIndepPreBrownian.ito_formula_stopped_additive_contDiffOn_euclidean_indepMultiIto`
   and `ito_formula_stopped_additive_contDiffOn_euclidean_indepMultiIto_predictable`.
4. **Domain-authentic `[Nontrivial]` 3D squared Bessel witnesses**:
   `ProbabilityTheory.squaredBessel_threeDim_ito_witness` and
   `ProbabilityTheory.integral_squaredBessel_threeDim_sub_two_ne_zero`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian`: `ito_formula_additive_contDiff_euclidean`,
  `ito_formula_additive_contDiff_euclidean_predictable`,
  `ito_formula_stopped_additive_contDiffOn_euclidean`,
  `ito_formula_stopped_additive_contDiffOn_euclidean_predictable`,
  `ito_formula_stopped_additive_contDiffOn_euclidean_indepMultiIto`,
  `ito_formula_stopped_additive_contDiffOn_euclidean_indepMultiIto_predictable`.
* `ProbabilityTheory`: `squaredBessel_threeDim_ito_witness`,
  `integral_squaredBessel_threeDim_sub_two_ne_zero`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset InnerProductSpace Laplacian TauCeti
  TauCeti.Probability
open scoped NNReal ENNReal Topology Gradient RealInnerProductSpace Matrix

/-! ### Additive-noise, stopped-additive-noise, and bounded-gradient `L²` bridges -/

section AdditiveAndStoppedEuclideanIto

private lemma nnvolume_restrict_Iic_eq_Ioc_euc_add (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc_euc_add {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc_euc_add]

private lemma integral_Iic_zero_euc_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) : ∫ s in Iic (0 : ℝ≥0), f s ∂nnvolume = 0 := by
  rw [nnvolume_restrict_Iic_eq_Ioc_euc_add, Set.Ioc_self, Measure.restrict_empty,
    integral_zero_measure]

private lemma locallyBrownianIntegrable_stopped_grad_on {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (T : ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess Y τ t ω ∈ U) (i : Fin d) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0) := by
  classical
  have hpredY := isStronglyPredictable_predictableLeftSample fun t ↦ (hY_ad t).stronglyMeasurable
  have hgi_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ∇ F x i) U :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn
      (continuousOn_gradient_of_isOpen hU hF)
  let G (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
      U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0
  have hG_pred : IsStronglyPredictable ℱ G := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y p.1 p.2)) :=
      ((measurable_indicator_of_isOpen_continuousOn hU hgi_cont).comp
        hpredY.measurable).stronglyMeasurable
    have hsm_tau : IsStronglyPredictable ℱ (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0) :=
      IsStronglyPredictable.ite_le hsm hτ
    have hG_eq : Function.uncurry G = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (Function.uncurry fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
          U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, G, hs]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry G)
    rw [hG_eq]; exact hsm_tau.indicator (measurableSet_predictable_Iic_prod ℱ T)
  refine ⟨hG_pred, ?_⟩
  filter_upwards [hY_cont, hY_mem] with ω hcY hmemω S
  have hmem_le : ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω → Y s ω ∈ U := fun s hs hst ↦ by
    have hs_eq := stoppedProcess_eq_of_le (u := Y) hst
    simpa only [hs_eq] using hmemω s hs
  have hC : ∃ C ≥ 0, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω → |∇ F (Y s ω) i| ≤ C := by
    by_cases hnon : ∃ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω
    · have hc_min : IsCompact (Icc (0 : ℝ≥0) T ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}) :=
        isCompact_Icc.inter_right (isClosed_le WithTop.continuous_coe continuous_const)
      obtain ⟨C, hC⟩ := hc_min.exists_bound_of_continuousOn
        (hgi_cont.comp hcY.continuousOn fun s hs ↦ hmem_le s hs.1.2 hs.2)
      refine ⟨max C 0, le_max_right _ _, fun s hs hst ↦ ?_⟩
      have hbd : ‖∇ F (Y s ω) i‖ ≤ C := hC s ⟨⟨zero_le, hs⟩, hst⟩
      exact (Real.norm_eq_abs (∇ F (Y s ω) i) ▸ hbd).trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun s hs hst ↦ absurd ⟨s, hs, hst⟩ hnon⟩
  obtain ⟨C, hC0, hC⟩ := hC
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hfin : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine (memLp_const C).mono
    ((hG_pred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC0]
  change |if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
      U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0| ≤ C
  split_ifs with hs
  · rw [predictableLeftSample_eq_of_continuous hcY s, indicator_of_mem (hmem_le s hs.1 hs.2)]
    exact hC s hs.1 hs.2
  · rw [abs_zero]; exact hC0

private lemma locallyBrownianIntegrable_stopped_grad_on_predictable {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (T : ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess Y τ t ω ∈ U) (i : Fin d) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (Y s ω) else 0) := by
  classical
  have hY_ad : Adapted ℱ Y := fun t ↦ (hY_pred.stronglyAdapted t).measurable
  have hbase := locallyBrownianIntegrable_stopped_grad_on hU hF T hτ hY_ad hY_cont hY_mem i
  have hgi_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ ∇ F x i) U :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_continuousOn
      (continuousOn_gradient_of_isOpen hU hF)
  let G (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then U.indicator (fun x ↦ ∇ F x i) (Y s ω) else 0
  have hG_pred : IsStronglyPredictable ℱ G := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun p : ℝ≥0 × Ω ↦ U.indicator (fun x ↦ ∇ F x i) (Y p.1 p.2)) :=
      ((measurable_indicator_of_isOpen_continuousOn hU hgi_cont).comp
        hY_pred.measurable).stronglyMeasurable
    have hsm_tau : IsStronglyPredictable ℱ (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (Y s ω) else 0) :=
      IsStronglyPredictable.ite_le hsm hτ
    have hG_eq : Function.uncurry G = (Iic T ×ˢ (Set.univ : Set Ω)).indicator
        (Function.uncurry fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
          U.indicator (fun x ↦ ∇ F x i) (Y s ω) else 0) := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T
      · rw [indicator_of_mem (show (s, ω) ∈ Iic T ×ˢ Set.univ from ⟨hs, Set.mem_univ _⟩)]
        dsimp only [Function.uncurry, G]
        by_cases ht : (s : WithTop ℝ≥0) ≤ τ ω
        · rw [ite_eq_left ⟨hs, ht⟩, ite_eq_left ht]
        · rw [ite_eq_right fun h ↦ ht h.2, ite_eq_right ht]
      · rw [indicator_of_notMem (show (s, ω) ∉ Iic T ×ˢ Set.univ from fun h ↦ hs h.1)]
        dsimp only [Function.uncurry, G]
        rw [ite_eq_right fun h ↦ hs h.1]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry G)
    rw [hG_eq]; exact hsm_tau.indicator (measurableSet_predictable_Iic_prod ℱ T)
  refine hbase.congr hG_pred (hY_cont.mono fun ω hcY S ↦ .of_forall fun s ↦ ?_)
  dsimp only [G]
  by_cases hs : s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω
  · rw [ite_eq_left hs, ite_eq_left hs, predictableLeftSample_eq_of_continuous hcY s]
  · rw [ite_eq_right hs, ite_eq_right hs]

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section AdditiveAndStopped

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-- **Additive-noise global `C²(ℝᵈ)` Euclidean Itô formula**: specialization of
`ito_formula_contDiff_euclidean` for `Y_t = y₀ + ∫₀ᵗ g_s ds + (B_t - B_0)` (`σ ≡ 1`). -/
theorem ito_formula_additive_contDiff_euclidean {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) (T : ℝ≥0)
    (y₀ : EuclideanSpace ℝ (Fin d))
    {Y g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hg : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g s ω) (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = y₀ + (∫ s in Iic t, g s ω ∂nnvolume) + WithLp.toLp 2 (fun i ↦ B i t ω - B i 0 ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (Y t ω) - F y₀ =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦ ∇ F (predictableLeftSample Y s ω') i) s) t ω +
      ∫ s in Iic t, (⟪∇ F (Y s ω), g s ω⟫_ℝ + (1 / 2) * Δ F (Y s ω)) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  have h1 : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have h0_bi : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have hY_coord (i : Fin d) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω i = Y 0 ω i +
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun _ _ ↦ 1) t ω +
        ∫ s in Iic t, g s ω i ∂nnvolume := by
    have hloc1 : (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun _ _ ↦ 1) ≡ᵐ[P]
        fun t ω ↦ B i t ω - B i 0 ω :=
      ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_itoIntegral_indist (hcB i)
        h0_bi).trans
        (((hB.coord_isFilteredPreBrownianReal i).itoIntegral_const_indist (hcB i)
          stronglyMeasurable_const (memLp_const 1)).mono fun _ hω t ↦ by
            simpa only [one_mul] using hω t)
    filter_upwards [hY, hg, hloc1] with ω hYω hgω hBω t ht
    have hY0 := hYω 0 zero_le
    have hYt := hYω t ht
    have hY0i : Y 0 ω i = y₀ i := by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hY0
      simpa [integral_Iic_zero_euc_add] using hi
    have hYti := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hYt
    have hproj : (∫ s in Iic t, g s ω ∂nnvolume) i = ∫ s in Iic t, g s ω i ∂nnvolume := by
      let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
      exact (L.integral_comp_comm (hgω.mono_set (Iic_subset_Iic.mpr ht))).symm
    have hBi_eq : B i t ω - B i 0 ω =
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun _ _ ↦ 1) t ω :=
      (hBω t).symm
    simp only [PiLp.add_apply] at hYti
    change Y t ω i = (y₀ i + (∫ s in Iic t, g s ω ∂nnvolume) i) + (B i t ω - B i 0 ω) at hYti
    rw [hYti, hY0i, hproj, hBi_eq]; ring
  have hito := hB.ito_formula_contDiff_euclidean hcB hF T hY_ad hY_cont (fun _ ↦ h1) hg hY_coord
  filter_upwards [hito, hY] with ω hitoω hYω t ht
  have hY0 := hYω 0 zero_le
  have hY0_eq : Y 0 ω = y₀ := by
    have hsub : WithLp.toLp 2 (fun i : Fin d ↦ B i 0 ω - B i 0 ω) = 0 := by ext i; simp
    have h0 := hY0
    rw [integral_Iic_zero_euc_add, hsub, add_zero, add_zero] at h0
    exact h0
  have hlap (s : ℝ≥0) :
      ∑ i : Fin d, hessianMatrix F (Y s ω) i i * (1 : ℝ) ^ 2 = Δ F (Y s ω) := by
    rw [laplacian_eq_sum_diag_hessianMatrix]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [hY0_eq, mul_one, hlap] using hitoω t ht

/-- Strongly predictable specialization of `ito_formula_additive_contDiff_euclidean` where
`Y s ω'` appears directly inside `multiLocalItoIntegral`. -/
theorem ito_formula_additive_contDiff_euclidean_predictable {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiff ℝ 2 F) (T : ℝ≥0)
    (y₀ : EuclideanSpace ℝ (Fin d))
    {Y g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hg : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g s ω) (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Y t ω = y₀ + (∫ s in Iic t, g s ω ∂nnvolume) + WithLp.toLp 2 (fun i ↦ B i t ω - B i 0 ω)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (Y t ω) - F y₀ =
      multiLocalItoIntegral hB (fun i s ω' ↦ (Iic T).indicator (fun _ ↦ ∇ F (Y s ω') i) s) t ω +
      ∫ s in Iic t, (⟪∇ F (Y s ω), g s ω⟫_ℝ + (1 / 2) * Δ F (Y s ω)) ∂nnvolume := by
  have hY_ad : Adapted ℱ Y := fun t ↦ (hY_pred.stronglyAdapted t).measurable
  have h1 : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  have hgrad_cont : Continuous (∇ F) := ContDiff.continuous_gradient hF two_ne_zero
  have hcongr (i : Fin d) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦ ∇ F (predictableLeftSample Y s ω') i) s) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral
        (fun s ω' ↦ (Iic T).indicator (fun _ ↦ ∇ F (Y s ω') i) s) := by
    have hp : IsStronglyPredictable ℱ
        (fun s ω ↦ (Iic T).indicator (fun _ ↦ ∇ F (Y s ω) i) s) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hgi : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∇ F x i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hgrad_cont
      have hsm : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ ∇ F (Y p.1 p.2) i) :=
        hgi.stronglyMeasurable.comp_measurable hY_pred.measurable
      have heq : Function.uncurry (fun s ω ↦ (Iic T).indicator (fun _ ↦ ∇ F (Y s ω) i) s) =
          (Iic T ×ˢ (Set.univ : Set Ω)).indicator (fun p : ℝ≥0 × Ω ↦ ∇ F (Y p.1 p.2) i) := by
        ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]
      change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
      rw [heq]; exact hsm.indicator (measurableSet_predictable_Iic_prod ℱ T)
    have hloc := locallyBrownianIntegrable_gradient_euclidean_mul_Iic hF T hY_ad hY_cont h1 i
    refine (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i)
      (by simpa only [mul_one] using hloc) hp fun _ ↦ hY_cont.mono fun ω hcω ↦ .of_forall fun s ↦ by
        by_cases hs : s ≤ T
        · rw [indicator_of_mem (show s ∈ Iic T from hs),
            indicator_of_mem (show s ∈ Iic T from hs),
            predictableLeftSample_eq_of_continuous hcω s]
        · simp [hs]
  filter_upwards [hB.ito_formula_additive_contDiff_euclidean hcB hF T y₀ hY_ad hY_cont hg hY,
    ae_all_iff.mpr hcongr] with ω hito heq t ht
  have hsum : multiLocalItoIntegral hB
      (fun i s ω' ↦ (Iic T).indicator (fun _ ↦ ∇ F (predictableLeftSample Y s ω') i) s) t ω =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦ ∇ F (Y s ω') i) s) t ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ heq i t
  rw [← hsum]; exact hito t ht

/-- **Stopped additive-noise open-domain `C²(U)` Euclidean Itô formula**: for an `ℱ`-stopping time
`τ`, an adapted a.s. continuous process `Y` satisfying
`Y_t = y₀ + ∫₀ᵗ g_s ds + (B_t - B_0)` on `{t ≤ τ}` for `t ≤ T`, and `F ∈ C²(U)` with
`Y_{t ∧ τ} ∈ U`, expresses `F(Y_{t ∧ τ}) - F(y₀)` simultaneously for all `t ≤ T`. -/
theorem ito_formula_stopped_additive_contDiffOn_euclidean {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (T : ℝ≥0)
    (y₀ : EuclideanSpace ℝ (Fin d)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Y g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hg : ∀ᵐ ω ∂P, IntegrableOn (fun (s : ℝ≥0) ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s ω else 0)
      (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ ω →
      Y t ω = y₀ + (∫ s in Iic t, g s ω ∂nnvolume) + WithLp.toLp 2 (fun i ↦ B i t ω - B i 0 ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess Y τ t ω ∈ U) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (stoppedProcess Y τ t ω) - F y₀ =
      multiLocalItoIntegral hB (fun i s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω') else 0) t ω +
      ∫ s in Iic t, (if (s : WithTop ℝ≥0) ≤ τ ω then
        ⟪∇ F (Y s ω), g s ω⟫_ℝ + (1 / 2) * Δ F (Y s ω) else 0) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  have hle := ℱ.le_ambientNullAugmentation P
  have hτ' : IsStoppingTime 𝒢 τ := fun t ↦ hle t _ (hτ t)
  obtain ⟨Yc, hYc_ad, hYc_cont, hYc_ind⟩ :=
    exists_continuous_adapted_ambientNullAugmentation hY_ad hY_cont
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := stoppedProcess Yc τ
  have hX_ad : Adapted 𝒢 X := fun t ↦
    ((show StronglyAdapted 𝒢 Yc from fun s ↦ (hYc_ad s).stronglyMeasurable).stoppedProcess
      hYc_cont hτ' t).measurable
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    .of_forall fun ω ↦ continuous_stoppedProcess (hYc_cont ω) τ
  have hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ U := by
    filter_upwards [hY_mem, hYc_ind] with ω hmem hYc t ht
    have hstop : stoppedProcess Yc τ t ω = stoppedProcess Y τ t ω := by
      dsimp only [stoppedProcess]; exact hYc _
    simpa only [X, hstop] using hmem t ht
  let σ_stop : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0
  have hσ_lbi_raw : LocallyBrownianIntegrable ℱ P σ_stop :=
    ((locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const).ite_le hτ
  have hσ_lbi_aug : LocallyBrownianIntegrable 𝒢 P σ_stop :=
    locallyBrownianIntegrable_mono hle hσ_lbi_raw
  have h1_bi_aug : BrownianIntegrable 𝒢 P (fun _ _ ↦ (1 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  let g_stop : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
    fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s ω else 0
  have hX_coord (i : Fin d) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      X t ω i = X 0 ω i + (hB'.coord_isFilteredPreBrownianReal i).localItoIntegral σ_stop t ω +
        ∫ s in Iic t, g_stop s ω i ∂nnvolume := by
    have hloc_stop : (hB'.coord_isFilteredPreBrownianReal i).localItoIntegral σ_stop ≡ᵐ[P]
        stoppedProcess (fun t ω ↦ B i t ω - B i 0 ω) τ := by
      have h1 := ((hB'.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_itoIntegral_indist
        (hcB i) h1_bi_aug).trans
        (((hB'.coord_isFilteredPreBrownianReal i).itoIntegral_const_indist (hcB i)
          stronglyMeasurable_const (memLp_const 1)).mono fun _ hω t ↦ by
            simpa only [one_mul] using hω t)
      exact ((hB'.coord_isFilteredPreBrownianReal i).localItoIntegral_ite_le_indist (hcB i)
        ((locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const) hτ').trans
        (h1.mono fun ω hω t ↦ by dsimp only [stoppedProcess]; exact hω _)
    filter_upwards [hY, hg, hYc_ind, hloc_stop] with ω hYω hgω hYc hBω t ht
    have h0_tau : (0 : WithTop ℝ≥0) ≤ τ ω := bot_le
    have hY0_eq : Y 0 ω = y₀ := by
      have hsub : WithLp.toLp 2 (fun j : Fin d ↦ B j 0 ω - B j 0 ω) = 0 := by ext j; simp
      have h0 := hYω 0 zero_le h0_tau
      rw [integral_Iic_zero_euc_add, hsub, add_zero, add_zero] at h0
      exact h0
    have hX0i : X 0 ω i = y₀ i := by
      dsimp only [X]; rw [stoppedProcess_eq_of_le h0_tau, hYc 0, hY0_eq]
    have hB_eq : (hB'.coord_isFilteredPreBrownianReal i).localItoIntegral σ_stop t ω =
        stoppedProcess (fun u ω' ↦ B i u ω' - B i 0 ω') τ t ω := hBω t
    let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
    by_cases hle_τ : (t : WithTop ℝ≥0) ≤ τ ω
    · have hXt : X t ω = y₀ + (∫ s in Iic t, g s ω ∂nnvolume) +
          WithLp.toLp 2 (fun j ↦ B j t ω - B j 0 ω) := by
        dsimp only [X]; rw [stoppedProcess_eq_of_le hle_τ, hYc t]; exact hYω t ht hle_τ
      have hXti := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hXt
      have hg_sub : IntegrableOn (fun s ↦ g s ω) (Iic t) nnvolume := by
        refine (hgω.mono_set (Iic_subset_Iic.mpr ht)).congr_fun (fun s hs ↦ ?_) measurableSet_Iic
        exact ite_eq_left ((WithTop.coe_le_coe.mpr (show s ≤ t from hs)).trans hle_τ)
      have hproj : (∫ s in Iic t, g s ω ∂nnvolume) i = ∫ s in Iic t, g_stop s ω i ∂nnvolume := by
        have hLc := L.integral_comp_comm hg_sub
        change (∫ x in Iic t, L (g x ω) ∂nnvolume) = L (∫ x in Iic t, g x ω ∂nnvolume) at hLc
        change L (∫ s in Iic t, g s ω ∂nnvolume) = ∫ s in Iic t, g_stop s ω i ∂nnvolume
        rw [← hLc]
        refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
        dsimp only [L, g_stop]
        rw [ite_eq_left ((WithTop.coe_le_coe.mpr (show s ≤ t from hs)).trans hle_τ)]
        rfl
      have hB_stop : stoppedProcess (fun u ω' ↦ B i u ω' - B i 0 ω') τ t ω =
          B i t ω - B i 0 ω := stoppedProcess_eq_of_le hle_τ
      simp only [PiLp.add_apply] at hXti
      change X t ω i = (y₀ i + (∫ s in Iic t, g s ω ∂nnvolume) i) + (B i t ω - B i 0 ω) at hXti
      rw [hXti, hX0i, hproj, hB_eq, hB_stop]; ring
    · have hτ_lt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge hle_τ
      have hτ_ne_top : τ ω ≠ ⊤ := hτ_lt.ne_top
      let τ₀ : ℝ≥0 := (τ ω).untop hτ_ne_top
      have hτ_eq : τ ω = (τ₀ : WithTop ℝ≥0) := (WithTop.coe_untop _ hτ_ne_top).symm
      have hτ₀_lt : τ₀ < t := by rw [← WithTop.coe_lt_coe, ← hτ_eq]; exact hτ_lt
      have hτ₀_le_T : τ₀ ≤ T := hτ₀_lt.le.trans ht
      have hX_tau : X t ω = y₀ + (∫ s in Iic τ₀, g s ω ∂nnvolume) +
          WithLp.toLp 2 (fun j ↦ B j τ₀ ω - B j 0 ω) := by
        dsimp only [X]
        rw [stoppedProcess_eq_of_ge hτ_lt.le, hYc _]
        have hun : (τ ω).untopA = τ₀ := WithTop.untopA_eq_untop hτ_ne_top
        rw [hun]
        exact hYω τ₀ hτ₀_le_T hτ_eq.ge
      have hXti := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hX_tau
      have hg_sub : IntegrableOn (fun s ↦ g s ω) (Iic τ₀) nnvolume := by
        refine (hgω.mono_set (Iic_subset_Iic.mpr hτ₀_le_T)).congr_fun
          (fun s hs ↦ ite_eq_left (hτ_eq ▸ WithTop.coe_le_coe.mpr (show s ≤ τ₀ from hs)))
          measurableSet_Iic
      have hg_split : ∫ s in Iic t, g_stop s ω i ∂nnvolume = ∫ s in Iic τ₀, g s ω i ∂nnvolume := by
        rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
        refine integral_congr_ae (.of_forall fun s ↦ ?_)
        by_cases hst : s ≤ t
        · by_cases hsτ : s ≤ τ₀
          · have h1 : (s : WithTop ℝ≥0) ≤ τ ω := hτ_eq ▸ WithTop.coe_le_coe.mpr hsτ
            rw [indicator_of_mem (show s ∈ Iic t from hst),
              indicator_of_mem (show s ∈ Iic τ₀ from hsτ)]
            dsimp only [g_stop]; rw [ite_eq_left h1]
          · have h1 : ¬ ((s : WithTop ℝ≥0) ≤ τ ω) := by
              rw [hτ_eq, WithTop.coe_le_coe]; exact hsτ
            rw [indicator_of_mem (show s ∈ Iic t from hst),
              indicator_of_notMem (show s ∉ Iic τ₀ from hsτ)]
            dsimp only [g_stop]; rw [ite_eq_right h1]; simp
        · have hsτ : ¬ s ≤ τ₀ := fun h ↦ hst (h.trans hτ₀_lt.le)
          rw [indicator_of_notMem (show s ∉ Iic t from hst),
            indicator_of_notMem (show s ∉ Iic τ₀ from hsτ)]
      have hproj : (∫ s in Iic τ₀, g s ω ∂nnvolume) i = ∫ s in Iic t, g_stop s ω i ∂nnvolume := by
        have hLc := L.integral_comp_comm hg_sub
        change (∫ x in Iic τ₀, L (g x ω) ∂nnvolume) = L (∫ x in Iic τ₀, g x ω ∂nnvolume) at hLc
        change L (∫ s in Iic τ₀, g s ω ∂nnvolume) = _
        rw [← hLc, hg_split]; rfl
      have hB_stop : stoppedProcess (fun u ω' ↦ B i u ω' - B i 0 ω') τ t ω =
          B i τ₀ ω - B i 0 ω := by
        rw [stoppedProcess_eq_of_ge hτ_lt.le]
        have hun : (τ ω).untopA = τ₀ := WithTop.untopA_eq_untop hτ_ne_top
        rw [hun]
      simp only [PiLp.add_apply] at hXti
      change X t ω i = (y₀ i + (∫ s in Iic τ₀, g s ω ∂nnvolume) i) + (B i τ₀ ω - B i 0 ω) at hXti
      rw [hXti, hX0i, hproj, hB_eq, hB_stop]; ring
  have hito := hB'.ito_formula_contDiffOn_euclidean hcB hU hF T hX_ad hX_cont hX_mem
    (fun _ ↦ hσ_lbi_aug) hg hX_coord
  let H_raw (i : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
      U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0
  have hH_raw (i : Fin d) :=
    locallyBrownianIntegrable_stopped_grad_on hU hF T hτ hY_ad hY_cont hY_mem i
  let H_aug (i : Fin d) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Iic T).indicator (fun _ ↦
      U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample X s ω) * σ_stop s ω) s
  have hH_aug_lbi (i : Fin d) :=
    locallyBrownianIntegrable_gradient_euclidean_mul_on hU hF hX_ad hX_cont hX_mem hσ_lbi_aug i
  have hstoch_eq (i : Fin d) :
      (hB'.coord_isFilteredPreBrownianReal i).localItoIntegral (H_aug i) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (H_raw i) := by
    have h1 := (hB'.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i)
      (hH_aug_lbi i) ((hH_raw i).isStronglyPredictable.mono (predictable_mono hle)) fun S ↦ by
        filter_upwards [hY_cont, hYc_ind] with ω hcY hYc
        refine .of_forall fun s ↦ ?_
        have hXc' : Continuous (fun u ↦ X u ω) := continuous_stoppedProcess (hYc_cont ω) τ
        dsimp only [H_aug, H_raw, σ_stop]
        rw [predictableLeftSample_eq_of_continuous hXc' s,
          predictableLeftSample_eq_of_continuous hcY s]
        by_cases hs : s ≤ T <;> by_cases ht : (s : WithTop ℝ≥0) ≤ τ ω
        · rw [indicator_of_mem (show s ∈ Iic T from hs), ite_eq_left ht, mul_one,
            ite_eq_left ⟨hs, ht⟩, show X s ω = Y s ω from
              by dsimp only [X]; rw [stoppedProcess_eq_of_le ht, hYc s]]
        · rw [indicator_of_mem (show s ∈ Iic T from hs), ite_eq_right ht, mul_zero,
            ite_eq_right fun h ↦ ht h.2]
        · rw [indicator_of_notMem (show s ∉ Iic T from hs), ite_eq_right fun h ↦ hs h.1]
        · rw [indicator_of_notMem (show s ∉ Iic T from hs), ite_eq_right fun h ↦ hs h.1]
    exact h1.trans
      ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_ambientNullAugmentation_indist
        (hcB i) (hH_raw i))
  filter_upwards [hito, hY, hYc_ind, ae_all_iff.mpr hstoch_eq] with ω hitoω hYω hYc heq t ht
  have hY0_eq : Y 0 ω = y₀ := by
    have hsub : WithLp.toLp 2 (fun j : Fin d ↦ B j 0 ω - B j 0 ω) = 0 := by ext j; simp
    have h0 := hYω 0 zero_le bot_le
    rw [integral_Iic_zero_euc_add, hsub, add_zero, add_zero] at h0
    exact h0
  have hX0_eq : X 0 ω = y₀ := by
    have h0le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := bot_le
    change stoppedProcess Yc τ 0 ω = y₀
    rw [stoppedProcess_eq_of_le (u := Yc) h0le, hYc 0, hY0_eq]
  have hXt_eq : X t ω = stoppedProcess Y τ t ω := by
    dsimp only [X, stoppedProcess]; exact hYc _
  have hstoch_sum : multiLocalItoIntegral hB' H_aug t ω =
      multiLocalItoIntegral hB H_raw t ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ heq i t
  have hdrift_eq : (∫ s in Iic t, (⟪∇ F (X s ω), g_stop s ω⟫_ℝ +
        (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ_stop s ω) ^ 2) ∂nnvolume) =
      ∫ s in Iic t, (if (s : WithTop ℝ≥0) ≤ τ ω then
        ⟪∇ F (Y s ω), g s ω⟫_ℝ + (1 / 2) * Δ F (Y s ω) else 0) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
    by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
    · have hXs : X s ω = Y s ω := by
        dsimp only [X]; rw [stoppedProcess_eq_of_le hsτ, hYc s]
      have hlap : ∑ i : Fin d, hessianMatrix F (Y s ω) i i * (1 : ℝ) ^ 2 = Δ F (Y s ω) := by
        rw [laplacian_eq_sum_diag_hessianMatrix]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only [g_stop, σ_stop]
      rw [ite_eq_left hsτ, ite_eq_left hsτ, ite_eq_left hsτ, hXs, hlap]
    · dsimp only [g_stop, σ_stop]
      rw [ite_eq_right hsτ, ite_eq_right hsτ, ite_eq_right hsτ, inner_zero_right, zero_add]
      simp
  have hres := hitoω t ht
  change F (X t ω) - F (X 0 ω) =
    multiLocalItoIntegral hB' H_aug t ω +
    ∫ s in Iic t, (⟪∇ F (X s ω), g_stop s ω⟫_ℝ +
      (1 / 2) * ∑ i : Fin d, hessianMatrix F (X s ω) i i * (σ_stop s ω) ^ 2) ∂nnvolume at hres
  rw [hXt_eq, hX0_eq, hstoch_sum, hdrift_eq] at hres
  exact hres

/-- Strongly predictable specialization of `ito_formula_stopped_additive_contDiffOn_euclidean` where
`Y s ω'` appears directly inside `multiLocalItoIntegral`. -/
theorem ito_formula_stopped_additive_contDiffOn_euclidean_predictable
    {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (T : ℝ≥0)
    (y₀ : EuclideanSpace ℝ (Fin d)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Y g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hg : ∀ᵐ ω ∂P, IntegrableOn (fun (s : ℝ≥0) ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s ω else 0)
      (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ ω →
      Y t ω = y₀ + (∫ s in Iic t, g s ω ∂nnvolume) + WithLp.toLp 2 (fun i ↦ B i t ω - B i 0 ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess Y τ t ω ∈ U) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (stoppedProcess Y τ t ω) - F y₀ =
      multiLocalItoIntegral hB (fun i s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (Y s ω') else 0) t ω +
      ∫ s in Iic t, (if (s : WithTop ℝ≥0) ≤ τ ω then
        ⟪∇ F (Y s ω), g s ω⟫_ℝ + (1 / 2) * Δ F (Y s ω) else 0) ∂nnvolume := by
  have hY_ad : Adapted ℱ Y := fun t ↦ (hY_pred.stronglyAdapted t).measurable
  have hcongr (i : Fin d) :
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω') else 0) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (Y s ω') else 0) := by
    have hraw := locallyBrownianIntegrable_stopped_grad_on hU hF T hτ hY_ad hY_cont hY_mem i
    have hp := (locallyBrownianIntegrable_stopped_grad_on_predictable hU hF T hτ hY_pred
      hY_cont hY_mem i).isStronglyPredictable
    exact (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_congr_indist (hcB i)
      hraw hp fun _ ↦ hY_cont.mono fun ω hcY ↦ .of_forall fun s ↦ by
        by_cases hs : s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω
        · rw [ite_eq_left hs, ite_eq_left hs, predictableLeftSample_eq_of_continuous hcY s]
        · rw [ite_eq_right hs, ite_eq_right hs]
  have hito := ito_formula_stopped_additive_contDiffOn_euclidean hB hcB hU hF T y₀ hτ
    hY_ad hY_cont hg hY hY_mem
  filter_upwards [hito, ae_all_iff.mpr hcongr] with ω hitoω heq t ht
  have hsum : multiLocalItoIntegral hB (fun i s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω') else 0) t ω =
      multiLocalItoIntegral hB (fun i s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (Y s ω') else 0) t ω := by
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun i _ ↦ heq i t
  rw [← hsum]; exact hitoω t ht

private lemma brownianIntegrable_clamped_stopped_grad_on {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (T : ℝ≥0)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess Y τ t ω ∈ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hgrad_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω → ‖U.indicator (∇ F) (Y s ω)‖ ≤ M)
    (i : Fin d) :
    BrownianIntegrable ℱ P (fun s ω ↦
      if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0) := by
  classical
  have hraw := locallyBrownianIntegrable_stopped_grad_on hU hF T hτ hY_ad hY_cont hY_mem i
  let H_raw : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
      U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0
  let H_clamp : ℝ≥0 → Ω → ℝ := fun s ω ↦ max (-M) (min M (H_raw s ω))
  have hclamp_pred : IsStronglyPredictable ℱ H_clamp := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact stronglyMeasurable_const.sup
      (stronglyMeasurable_const.inf hraw.isStronglyPredictable)
  have hclamp_bi : BrownianIntegrable ℱ P H_clamp := by
    refine ⟨hclamp_pred, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have hfin : IsFiniteMeasure ((nnvolume.restrict (Ioc 0 S)).prod P) := by
      have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) :=
        ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
      infer_instance
    refine MemLp.of_bound
      ((hclamp_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable) M (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine hclamp_bi.congr hraw.isStronglyPredictable fun S ↦ ?_
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hsec : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, H_clamp s ω = H_raw s ω := by
    filter_upwards [hY_cont, hgrad_bdd] with ω hcY hbdd s
    dsimp only [H_clamp, H_raw]
    by_cases hs : s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω
    · have hbd_i : |U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω)| ≤ M := by
        rw [predictableLeftSample_eq_of_continuous hcY s]
        have hcomp : |U.indicator (fun x ↦ ∇ F x i) (Y s ω)| ≤ ‖U.indicator (∇ F) (Y s ω)‖ := by
          by_cases hU' : Y s ω ∈ U
          · simp only [indicator_of_mem hU']
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (∇ F (Y s ω)) i
          · simp [indicator_of_notMem hU']
        exact hcomp.trans (hbdd s hs.1 hs.2)
      have habs := abs_le.mp hbd_i
      rw [ite_eq_left hs, min_eq_right habs.2, max_eq_right habs.1]
    · have hm0 : -M ≤ 0 := by linarith
      rw [ite_eq_right hs, min_eq_right hM, max_eq_right hm0]
  exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hsec).mono
    fun p hp ↦ hp p.1

/-- **Bounded-gradient `L²` martingale bridge for stopped additive-noise `C²(U)` Itô formula**:
when `‖U.indicator (∇ F) (Y s ω)‖ ≤ M` on `{s ≤ T ∧ s ≤ τ}`, the clamped coordinate integrands
belong to `BrownianIntegrable ℱ P` and `multiLocalItoIntegral` upgrades to the genuine `L²(P)`
martingale `indepMultiIto hB` simultaneously for all `t ≤ T`. -/
theorem ito_formula_stopped_additive_contDiffOn_euclidean_indepMultiIto
    {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (T : ℝ≥0)
    (y₀ : EuclideanSpace ℝ (Fin d)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Y g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_ad : Adapted ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hg : ∀ᵐ ω ∂P, IntegrableOn (fun (s : ℝ≥0) ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s ω else 0)
      (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ ω →
      Y t ω = y₀ + (∫ s in Iic t, g s ω ∂nnvolume) + WithLp.toLp 2 (fun i ↦ B i t ω - B i 0 ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess Y τ t ω ∈ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hgrad_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω → ‖U.indicator (∇ F) (Y s ω)‖ ≤ M) :
    (∀ i : Fin d, BrownianIntegrable ℱ P (fun s ω ↦
      if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, F (stoppedProcess Y τ t ω) - F y₀ =
        indepMultiIto hB (fun i s ω' ↦
          if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
            U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω') else 0) t ω +
        ∫ s in Iic t, (if (s : WithTop ℝ≥0) ≤ τ ω then
          ⟪∇ F (Y s ω), g s ω⟫_ℝ + (1 / 2) * Δ F (Y s ω) else 0) ∂nnvolume) := by
  have := hB.isProbabilityMeasure
  have hbi (i : Fin d) :=
    brownianIntegrable_clamped_stopped_grad_on hU hF T hτ hY_ad hY_cont hY_mem hM hgrad_bdd i
  have hito := ito_formula_stopped_additive_contDiffOn_euclidean hB hcB hU hF T y₀ hτ
    hY_ad hY_cont hg hY hY_mem
  refine ⟨hbi, ?_⟩
  filter_upwards [hito, hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hbi]
    with ω hitoω heq t ht
  rw [← heq t]; exact hitoω t ht

/-- Strongly predictable specialization of
`ito_formula_stopped_additive_contDiffOn_euclidean_indepMultiIto` where `Y s ω'` appears directly
inside `indepMultiIto`. -/
theorem ito_formula_stopped_additive_contDiffOn_euclidean_indepMultiIto_predictable
    {d : ℕ} {B : Fin d → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : ContDiffOn ℝ 2 F U) (T : ℝ≥0)
    (y₀ : EuclideanSpace ℝ (Fin d)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Y g : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY_pred : IsStronglyPredictable ℱ Y) (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hg : ∀ᵐ ω ∂P, IntegrableOn (fun (s : ℝ≥0) ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s ω else 0)
      (Iic T) nnvolume)
    (hY : ∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) ≤ τ ω →
      Y t ω = y₀ + (∫ s in Iic t, g s ω ∂nnvolume) + WithLp.toLp 2 (fun i ↦ B i t ω - B i 0 ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, stoppedProcess Y τ t ω ∈ U)
    {M : ℝ} (hM : 0 ≤ M)
    (hgrad_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T, (s : WithTop ℝ≥0) ≤ τ ω → ‖U.indicator (∇ F) (Y s ω)‖ ≤ M) :
    (∀ i : Fin d, BrownianIntegrable ℱ P (fun s ω ↦
      if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (Y s ω) else 0)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, F (stoppedProcess Y τ t ω) - F y₀ =
        indepMultiIto hB (fun i s ω' ↦
          if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
            U.indicator (fun x ↦ ∇ F x i) (Y s ω') else 0) t ω +
        ∫ s in Iic t, (if (s : WithTop ℝ≥0) ≤ τ ω then
          ⟪∇ F (Y s ω), g s ω⟫_ℝ + (1 / 2) * Δ F (Y s ω) else 0) ∂nnvolume) := by
  have := hB.isProbabilityMeasure
  have hY_ad : Adapted ℱ Y := fun t ↦ (hY_pred.stronglyAdapted t).measurable
  obtain ⟨hbi_pls, hito_pls⟩ :=
    ito_formula_stopped_additive_contDiffOn_euclidean_indepMultiIto hB hcB hU hF T y₀ hτ
      hY_ad hY_cont hg hY hY_mem hM hgrad_bdd
  have hp (i : Fin d) :=
    locallyBrownianIntegrable_stopped_grad_on_predictable hU hF T hτ hY_pred hY_cont hY_mem i
  have hae_sec (i : Fin d) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω) else 0) =
      (if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (Y s ω) else 0) :=
    hY_cont.mono fun ω hcY s ↦ by
      by_cases hs : s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω
      · rw [ite_eq_left hs, ite_eq_left hs, predictableLeftSample_eq_of_continuous hcY s]
      · rw [ite_eq_right hs, ite_eq_right hs]
  have hbi (i : Fin d) : BrownianIntegrable ℱ P (fun s ω ↦
      if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω then
        U.indicator (fun x ↦ ∇ F x i) (Y s ω) else 0) := by
    refine (hbi_pls i).congr (hp i).isStronglyPredictable fun S ↦ ?_
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hae_sec i)).mono
      fun p hp' ↦ hp' p.1
  have hcongr (i : Fin d) :
      (hB.coord_isFilteredPreBrownianReal i).itoIntegral (fun s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω') else 0) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal i).itoIntegral (fun s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (Y s ω') else 0) := by
    refine (hB.coord_isFilteredPreBrownianReal i).itoIntegral_congr_indist (hcB i)
      (hbi_pls i) (hbi i).isStronglyPredictable fun S ↦ ?_
    rw [timeMeasure_def]
    exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (hae_sec i)).mono
      fun p hp' ↦ hp' p.1
  refine ⟨hbi, ?_⟩
  filter_upwards [hito_pls, ae_all_iff.mpr hcongr] with ω hito heq t ht
  have hsum : indepMultiIto hB (fun i s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (predictableLeftSample Y s ω') else 0) t ω =
      indepMultiIto hB (fun i s ω' ↦
        if s ≤ T ∧ (s : WithTop ℝ≥0) ≤ τ ω' then
          U.indicator (fun x ↦ ∇ F x i) (Y s ω') else 0) t ω := by
    simp only [indepMultiIto_apply]
    exact Finset.sum_congr rfl fun i _ ↦ heq i t
  rw [← hsum]; exact hito t ht

end AdditiveAndStopped

end ProbabilityTheory.IsFilteredIndepPreBrownian

end AdditiveAndStoppedEuclideanIto

/-! ### Domain-authentic `[Nontrivial]` 3D squared Bessel witnesses -/

section SquaredBesselWitnesses

namespace ProbabilityTheory

/-- **Positive 3D squared Bessel witness**: on `piGluedWienerMeasure (Fin 3)` (`[Nontrivial]`),
instantiating `ito_formula_contDiff_euclidean` with `F x = ‖x‖ ^ 2` recovers the exact 3-dimensional
Itô decomposition `‖W_t‖² = 2 ∑_{i < 3} ∫₀ᵗ W_{i, s} dW_{i, s} + 3 t` simultaneously for all
`t ≤ T`. -/
theorem squaredBessel_threeDim_ito_witness (T : ℝ≥0) :
    Nontrivial (Fin 3 → ℕ → C(unitInterval, ℝ)) ∧
      ∃ (ℱ : Filtration ℝ≥0
          (inferInstance : MeasurableSpace (Fin 3 → ℕ → C(unitInterval, ℝ))))
        (hB : IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 3))
          (piGluedWienerMeasure (Fin 3))),
        ∀ᵐ ω ∂piGluedWienerMeasure (Fin 3), ∀ t ≤ T,
          ‖WithLp.toLp 2 (fun i : Fin 3 ↦ piGluedWienerProcess (Fin 3) i t ω)‖ ^ 2 =
            multiLocalItoIntegral hB
              (fun i s ω' ↦ (Iic T).indicator
                (fun _ ↦ 2 * piGluedWienerProcess (Fin 3) i s ω') s) t ω +
            3 * (t : ℝ) := by
  let Ω := Fin 3 → ℕ → C(unitInterval, ℝ)
  let P := piGluedWienerMeasure (Fin 3)
  let B := piGluedWienerProcess (Fin 3)
  let hmeas : ∀ u, StronglyMeasurable (fun ω (i : Fin 3) ↦ B i u ω) := fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 3) ↦ B i u ω) hmeas
  let hB : IsFilteredIndepPreBrownian ℱ B P :=
    (isIndepPreBrownian_piGluedWienerProcess (Fin 3)).isFilteredIndepPreBrownian_natural hmeas
  have hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) := fun i ↦
    .of_forall fun ω ↦ continuous_gluedWienerProcess (ω i)
  let Wvec (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ B i t ω)
  have hW_cont : ∀ ω, Continuous (fun t ↦ Wvec t ω) := fun ω ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      (continuous_pi fun i ↦ continuous_gluedWienerProcess (ω i))
  have hW_pred : IsStronglyPredictable ℱ Wvec := by
    refine Adapted.isStronglyPredictable_of_continuous ?_ hW_cont
    intro t
    let : MeasurableSpace Ω := ℱ t
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ hB.2.2.1 i t)
  have h1_bi : BrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  have h1_lbi : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (1 : ℝ)) :=
    h1_bi.locallyBrownianIntegrable
  have hW_coord (i : Fin 3) : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Wvec t ω i = Wvec 0 ω i +
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun _ _ ↦ 1) t ω +
        ∫ s in Iic t, (0 : EuclideanSpace ℝ (Fin 3)) i ∂nnvolume := by
    have hloc1 : (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun _ _ ↦ 1) ≡ᵐ[P]
        fun t ω ↦ B i t ω - B i 0 ω :=
      ((hB.coord_isFilteredPreBrownianReal i).localItoIntegral_eq_itoIntegral_indist (hcB i)
        h1_bi).trans
        (((hB.coord_isFilteredPreBrownianReal i).itoIntegral_const_indist (hcB i)
          stronglyMeasurable_const (memLp_const 1)).mono fun _ hω t ↦ by
            simpa only [one_mul] using hω t)
    filter_upwards [hloc1] with ω hBω t _
    have hBi0 : B i 0 ω = 0 := gluedWienerProcess_zero (ω i)
    simp only [Wvec, PiLp.zero_apply, integral_zero, add_zero]
    change B i t ω = B i 0 ω +
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (fun _ _ ↦ 1) t ω
    rw [hBω t, hBi0, sub_zero, zero_add]
  let F : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hF : ContDiff ℝ 2 F := contDiff_norm_sq ℝ
  have hito := hB.ito_formula_contDiff_euclidean_predictable hcB hF T hW_pred (.of_forall hW_cont)
    (fun _ ↦ h1_lbi) (.of_forall fun _ ↦ integrableOn_zero) hW_coord
  have hgrad_i (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : ∇ F x i = 2 * x i := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
      (TauCeti.gradient_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 3)) x)
    simp only [sub_zero, PiLp.smul_apply] at h
    exact h
  have hhess_sum (x : EuclideanSpace ℝ (Fin 3)) :
      ∑ i : Fin 3, hessianMatrix F x i i * (1 : ℝ) ^ 2 = 6 := by
    have h1 : ∑ i : Fin 3, hessianMatrix F x i i = Δ F x :=
      (laplacian_eq_sum_diag_hessianMatrix F x).symm
    have h2 : Δ F x = 2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) :=
      TauCeti.laplacian_norm_sq x
    rw [finrank_euclideanSpace, Fintype.card_fin] at h2
    simp only [one_pow, mul_one, h1, h2]; norm_num
  have hdrift (ω : Ω) (t : ℝ≥0) :
      ∫ s in Iic t, (⟪∇ F (Wvec s ω), (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ +
        (1 / 2) * ∑ i : Fin 3, hessianMatrix F (Wvec s ω) i i * (1 : ℝ) ^ 2) ∂nnvolume =
      3 * (t : ℝ) := by
    have heq : (fun s : ℝ≥0 ↦ ⟪∇ F (Wvec s ω), (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ +
        (1 / 2) * ∑ i : Fin 3, hessianMatrix F (Wvec s ω) i i * (1 : ℝ) ^ 2) = fun _ ↦ (3 : ℝ) := by
      ext s; rw [inner_zero_right, zero_add, hhess_sum (Wvec s ω)]; norm_num
    rw [heq, integral_Iic_eq_Ioc_euc_add, setIntegral_const, smul_eq_mul, Measure.real,
      nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, mul_comm]
  refine ⟨inferInstance, ℱ, hB, ?_⟩
  filter_upwards [hito] with ω hitoω t ht
  have h0 : Wvec 0 ω = 0 := by
    ext i; simp [Wvec, B, piGluedWienerProcess_apply, gluedWienerProcess_zero]
  have hres := hitoω t ht
  change F (Wvec t ω) - F (Wvec 0 ω) =
    multiLocalItoIntegral hB (fun i s ω' ↦ (Iic T).indicator
      (fun _ ↦ ∇ F (Wvec s ω') i * 1) s) t ω +
    ∫ s in Iic t, (⟪∇ F (Wvec s ω), (0 : EuclideanSpace ℝ (Fin 3))⟫_ℝ +
      (1 / 2) * ∑ i : Fin 3, hessianMatrix F (Wvec s ω) i i * (1 : ℝ) ^ 2) ∂nnvolume at hres
  rw [hdrift ω t] at hres
  simpa only [F, h0, norm_zero, zero_pow two_ne_zero, sub_zero, hgrad_i, mul_one] using hres

/-- **Sharpness (negative witness) for the 3D squared Bessel dimension constant**: using wrong
dimension constant `2` instead of `3` in `‖W_t‖² - c * t` under `piGluedWienerMeasure (Fin 3)`
gives nonzero expectation `1 ≠ 0` at `t = 1`. -/
theorem integral_squaredBessel_threeDim_sub_two_ne_zero :
    ∫ ω, (‖WithLp.toLp 2 (fun i : Fin 3 ↦ piGluedWienerProcess (Fin 3) i 1 ω)‖ ^ 2 -
      (2 : ℝ) * (1 : ℝ≥0)) ∂piGluedWienerMeasure (Fin 3) ≠ 0 := by
  have hW := isIndepPreBrownian_piGluedWienerProcess (Fin 3)
  have hint : Integrable (squaredBesselProcess (0 : EuclideanSpace ℝ (Fin 3))
      (piGluedWienerProcess (Fin 3)) 1) (piGluedWienerMeasure (Fin 3)) :=
    hW.integrable_squaredBesselProcess 0 1
  have heq : (fun ω ↦ ‖WithLp.toLp 2
        (fun i : Fin 3 ↦ piGluedWienerProcess (Fin 3) i 1 ω)‖ ^ 2 - (2 : ℝ) * (1 : ℝ≥0)) =
      fun ω ↦ squaredBesselProcess (0 : EuclideanSpace ℝ (Fin 3))
        (piGluedWienerProcess (Fin 3)) 1 ω - 2 := by
    ext ω; rw [EuclideanSpace.norm_sq_eq]; simp [squaredBesselProcess_apply]
  rw [heq, integral_sub hint (integrable_const 2), hW.integral_squaredBesselProcess 0 1,
    integral_const]
  simp only [norm_zero, zero_pow two_ne_zero, zero_add, Fintype.card_fin, NNReal.coe_one,
    mul_one, measure_univ, ENNReal.toReal_one, smul_eq_mul, Measure.real]
  norm_num

end ProbabilityTheory

end SquaredBesselWitnesses

end
end
