module

public import PaperLib.Probability.StochasticCalculus.IndepGirsanov.Novikov

import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import TauCeti.Data.Finset.Sort

/-!
# Multidimensional Girsanov Change-of-Measure Theorem for Independent Brownian Motions

This module proves the multidimensional Girsanov theorem for an arbitrary finite family of mutually
independent filtered Brownian motions `hB : ProbabilityTheory.IsFilteredIndepPreBrownian ℱ B P`
under any martingale horizon `T` (including bounded drifts on `(0, T] × Ω` and multidimensional
Novikov drifts): `jointLevyComplexExp` is an `(ℱ, Q)`-martingale, coordinate increments are jointly
independent across coordinates and monotone time grids, and the tilted coordinate processes form
both an `IsFilteredIndepPreBrownian` and an `IsIndepBrownian` under `Q`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_jointLevyComplexExp_girsanovDrift`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.setIntegral_cexp_sub_girsanovDrift`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.isFilteredIndepPreBrownian_girsanovDrift`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.setIntegral_cexp_grid_sub_girsanovDrift`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.iIndepFun_grid_sub_girsanovDrift`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.iIndepFun_sub_girsanovDrift`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.isIndepBrownian_girsanovDrift`,
  `isFilteredIndepPreBrownian_girsanovDrift_of_bdd_on_Ioc`,
  `isFilteredIndepPreBrownian_girsanovDrift_of_novikov`,
  `ProbabilityTheory.IsFilteredIndepPreBrownian.isIndepBrownian_girsanovDrift_of_novikov`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Private Pratt/Scheffé and general-horizon Girsanov complex exponential helpers -/

section PrivateGirsanovHelpers

private lemma tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral' {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ℕ → Ω → ℂ} {g : Ω → ℂ}
    {u : ℕ → Ω → ℝ} {v : Ω → ℝ}
    (hf_sm : ∀ n, AEStronglyMeasurable (f n) P) (hg_sm : AEStronglyMeasurable g P)
    (hu_int : ∀ n, Integrable (u n) P) (hv_int : Integrable v P)
    (hu_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ u n ω) (hv_nn : ∀ᵐ ω ∂P, 0 ≤ v ω)
    (hf_le : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ u n ω) (hg_le : ∀ᵐ ω ∂P, ‖g ω‖ ≤ v ω)
    (hf_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hu_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ u n ω) atTop (𝓝 (v ω)))
    (hu_eq : ∀ n, ∫ ω, u n ω ∂P = ∫ ω, v ω ∂P) (A : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in A, f n ω ∂P) atTop (𝓝 (∫ ω in A, g ω ∂P)) := by
  have hf_int (n : ℕ) : Integrable (f n) P := (hu_int n).mono' (hf_sm n) (hf_le n)
  have hg_int : Integrable g P := hv_int.mono' hg_sm hg_le
  have hdiff_int (n : ℕ) : Integrable (fun ω ↦ ‖f n ω - g ω‖) P := ((hf_int n).sub hg_int).norm
  have hdom_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ u n ω + v ω - ‖f n ω - g ω‖ := by
    filter_upwards [hf_le n, hg_le] with ω h1 h2; linarith [norm_sub_le (f n ω) (g ω)]
  have hfatou : ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P ≤
      liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P) atTop := by
    calc ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖)) atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hf_ae, hu_ae] with ω hfω huω
          have hpt : Tendsto (fun n ↦ ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖)) atTop
              (𝓝 (ENNReal.ofReal (2 * v ω))) := by
            have h1 : Tendsto (fun n ↦ u n ω + v ω - ‖f n ω - g ω‖) atTop (𝓝 (2 * v ω)) := by
              have h2 := (huω.add (tendsto_const_nhds (x := v ω))).sub
                ((hfω.sub (tendsto_const_nhds (x := g ω))).norm)
              simpa only [sub_self, norm_zero, sub_zero, two_mul] using h2
            exact (ENNReal.continuous_ofReal.tendsto _).comp h1
          exact hpt.liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P) atTop :=
          lintegral_liminf_le' fun n ↦
            ENNReal.measurable_ofReal.comp_aemeasurable
              (((hu_int n).aestronglyMeasurable.add hv_int.aestronglyMeasurable).sub
                (hdiff_int n).aestronglyMeasurable).aemeasurable
  have hreal_liminf (n : ℕ) : ∫⁻ ω, ENNReal.ofReal (u n ω + v ω - ‖f n ω - g ω‖) ∂P =
      ENNReal.ofReal (2 * ∫ ω, v ω ∂P - ∫ ω, ‖f n ω - g ω‖ ∂P) := by
    have huv : Integrable (fun ω ↦ u n ω + v ω) P := (hu_int n).add hv_int
    have hdom : Integrable (fun ω ↦ u n ω + v ω - ‖f n ω - g ω‖) P := huv.sub (hdiff_int n)
    rw [← ofReal_integral_eq_lintegral_ofReal hdom (hdom_nn n),
      integral_sub huv (hdiff_int n), integral_add (hu_int n) hv_int, hu_eq n, two_mul]
  have hL1_zero : Tendsto (fun n ↦ ∫ ω, ‖f n ω - g ω‖ ∂P) atTop (𝓝 0) := by
    have hv0 : 0 ≤ ∫ ω, v ω ∂P := integral_nonneg_of_ae hv_nn
    rcases eq_or_lt_of_le hv0 with h0 | hpos
    · have hv_zero : v =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hv_nn hv_int).mp h0.symm
      have hu_zero (n : ℕ) : u n =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hu_nn n) (hu_int n)).mp ((hu_eq n).trans h0.symm)
      refine tendsto_const_nhds.congr fun n ↦ (integral_eq_zero_of_ae ?_).symm
      filter_upwards [hv_zero, hu_zero n, hf_le n, hg_le] with ω hvz huz hfn hgn
      rw [Pi.zero_apply] at hvz huz
      have h1 : f n ω = 0 := norm_le_zero_iff.mp (huz ▸ hfn)
      have h2 : g ω = 0 := norm_le_zero_iff.mp (hvz ▸ hgn)
      simp [h1, h2]
    rw [Metric.tendsto_nhds]; intro ε hε
    have hlt : ENNReal.ofReal (2 * ∫ ω, v ω ∂P - ε) < ENNReal.ofReal (2 * ∫ ω, v ω ∂P) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have h2v_eq : ∫⁻ ω, ENNReal.ofReal (2 * v ω) ∂P = ENNReal.ofReal (2 * ∫ ω, v ω ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hv_int.const_mul 2)
        (hv_nn.mono fun ω h ↦ show (0 : ℝ) ≤ 2 * v ω by linarith), integral_const_mul]
    rw [h2v_eq] at hfatou
    filter_upwards [eventually_lt_of_lt_liminf (hlt.trans_le hfatou)] with n hn
    rw [hreal_liminf n] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    by_contra hge; push Not at hge
    exact hn.not_ge (ENNReal.ofReal_le_ofReal (by linarith))
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hL1_zero.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_eq_norm, ← integral_sub (hf_int n).integrableOn hg_int.integrableOn]
  calc ‖∫ ω in A, (f n ω - g ω) ∂P‖
      ≤ ∫ ω in A, ‖f n ω - g ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖f n ω - g ω‖ ∂P :=
        setIntegral_le_integral (hdiff_int n) (.of_forall fun _ ↦ norm_nonneg _)
    _ < ε := hn

private lemma stoppedProcess_const_eq_min' {Ω β : Type*} (X : ℝ≥0 → Ω → β) (T u : ℝ≥0) (ω : Ω) :
    stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0)) u ω = X (min u T) ω := by
  by_cases hu : u ≤ T
  · rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hu),
      min_eq_left hu]
  · have hTu : T ≤ u := (lt_of_not_ge hu).le
    rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (T : WithTop ℝ≥0)) (WithTop.coe_le_coe.mpr hTu),
      min_eq_right hTu]; rfl

private lemma setIntegral_jointLevyComplexExp_girsanovDrift_mul_min {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B H : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P) (θ : ι → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T) t ω *
        (indepStochasticExp hB H (min t T) ω : ℂ) ∂P =
      ∫ ω in A, jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T) s ω *
        (indepStochasticExp hB H (min s T) ω : ℂ) ∂P := by
  have := hB.isProbabilityMeasure
  let hW (i : ι) := hB.coord_isFilteredPreBrownianReal i
  let Ht (i : ι) (r : ℝ≥0) (ω : Ω) : ℝ := if (r : WithTop ℝ≥0) ≤ T then H i r ω else 0
  have hHt (i : ι) : LocallyBrownianIntegrable ℱ P (Ht i) :=
    (hH i).ite_le (isStoppingTime_const ℱ T)
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, .of_forall fun _ S ↦ by
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact memLp_const 1⟩
  have hdrift_Ht (i : ι) (u : ℝ≥0) : ∀ᵐ ω ∂P,
      ∫ r in Ioc 0 u, Ht i r ω ∂nnvolume = ∫ r in Ioc 0 (min u T), H i r ω ∂nnvolume := by
    filter_upwards [(hH i).ae_integrableOn_mul h1_loc] with ω hω
    have hint_u : IntegrableOn (fun r ↦ H i r ω) (Ioc 0 u) nnvolume := by
      simpa only [Pi.one_apply, mul_one] using hω u
    rw [← Ioc_union_Ioc_eq_Ioc (zero_le (a := min u T)) (min_le_left u T),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint_u.mono_set (Ioc_subset_Ioc_right (min_le_left u T))).congr_fun
          (fun r hr ↦ by dsimp only [Ht]; exact (ite_eq_left (WithTop.coe_le_coe.mpr
            (hr.2.trans (min_le_right u T)))).symm) measurableSet_Ioc)
        ((integrableOn_zero (μ := nnvolume) (s := Ioc (min u T) u)).congr_fun
          (fun r hr ↦ by
            have hnot : ¬ (r : WithTop ℝ≥0) ≤ T := fun hle ↦
              hr.1.not_ge (le_min hr.2 (WithTop.coe_le_coe.mp hle))
            dsimp only [Ht]; exact (ite_eq_right hnot).symm) measurableSet_Ioc)]
    have h1 : ∫ r in Ioc 0 (min u T), Ht i r ω ∂nnvolume =
        ∫ r in Ioc 0 (min u T), H i r ω ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        dsimp only [Ht]; exact ite_eq_left (WithTop.coe_le_coe.mpr (hr.2.trans (min_le_right u T)))
    have h2 : ∫ r in Ioc (min u T) u, Ht i r ω ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        have hnot : ¬ (r : WithTop ℝ≥0) ≤ T := fun hle ↦
          hr.1.not_ge (le_min hr.2 (WithTop.coe_le_coe.mp hle))
        dsimp only [Ht]; exact ite_eq_right hnot
    rw [h1, h2, add_zero]
  have hM_eq (u : ℝ≥0) :
      indepGirsanovComplexExp B Ht (fun i ↦ (hW i).stochasticExp (Ht i)) θ u =ᵐ[P]
        fun ω ↦ jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T) u ω *
          (indepStochasticExp hB H (min u T) ω : ℂ) := by
    have hall : ∀ᵐ ω ∂P, ∀ i : ι,
        ∫ r in Ioc 0 u, Ht i r ω ∂nnvolume = ∫ r in Ioc 0 (min u T), H i r ω ∂nnvolume :=
      ae_all_iff.mpr fun i ↦ hdrift_Ht i u
    filter_upwards [hall,
      (stoppedProcess_indepStochasticExp_indist hB hc hH (isStoppingTime_const ℱ T)).ae_eq_eval u]
      with ω hd hZ
    rw [indepGirsanovComplexExp_apply]
    rw [jointLevyComplexExp_apply]
    have hprod : (∏ i : ι, Complex.exp (Complex.I * θ i *
          ((B i u ω - ∫ r in Ioc 0 u, Ht i r ω ∂nnvolume : ℝ) : ℂ) +
          (1 / 2 : ℂ) * (θ i) ^ 2 * u) * ((hW i).stochasticExp (Ht i) u ω : ℂ)) =
        (∏ i : ι, Complex.exp (Complex.I * θ i *
          ((B i u ω - ∫ r in Ioc 0 u, Ht i r ω ∂nnvolume : ℝ) : ℂ) +
          (1 / 2 : ℂ) * (θ i) ^ 2 * u)) * ∏ i : ι, ((hW i).stochasticExp (Ht i) u ω : ℂ) :=
      Finset.prod_mul_distrib
    rw [hprod]
    have hZ_prod : (∏ i : ι, ((hW i).stochasticExp (Ht i) u ω : ℂ)) =
        (indepStochasticExp hB H (min u T) ω : ℂ) := by
      rw [← Complex.ofReal_prod]; change (indepStochasticExp hB Ht u ω : ℂ) = _
      rw [← hZ, stoppedProcess_const_eq_min']
    rw [hZ_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [levyComplexExp_apply, girsanovDrift_apply, hd i]
  rw [← setIntegral_congr_ae (ℱ.le s A hA) ((hM_eq t).mono fun _ h _ ↦ h),
    ← setIntegral_congr_ae (ℱ.le s A hA) ((hM_eq s).mono fun _ h _ ↦ h)]
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_multiItoQuadVar_le hHt
  let Hn (n : ℕ) (i : ι) (r : ℝ≥0) (ω : Ω) : ℝ :=
    if (r : WithTop ℝ≥0) ≤ τ n ω then Ht i r ω else 0
  have hHn (n : ℕ) (i : ι) : LocallyBrownianIntegrable ℱ P (Hn n i) :=
    (hHt i).ite_le (hτ_loc.isStoppingTime n)
  have heq_n (n : ℕ) :
      ∫ ω in A, indepGirsanovComplexExp B (Hn n)
          (fun i ↦ (hW i).stochasticExp (Hn n i)) θ t ω ∂P =
        ∫ ω in A, indepGirsanovComplexExp B (Hn n)
          (fun i ↦ (hW i).stochasticExp (Hn n i)) θ s ω ∂P :=
    setIntegral_indepGirsanovComplexExp_of_multiItoQuadVar_le hB hc (hHn n)
      (fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u) θ hst hA
  have hZ_int_one (u : ℝ≥0) : ∫ ω, indepStochasticExp hB Ht u ω ∂P = 1 := by
    have h1 := hZ_mart.setIntegral_eq (zero_le (a := u)) MeasurableSet.univ
    simp only [setIntegral_univ, min_eq_left (zero_le (a := T))] at h1
    have h0 : ∫ ω, indepStochasticExp hB H 0 ω ∂P = 1 := by
      rw [integral_congr_ae (indepStochasticExp_zero_time_ae_eq hB hc hH)]; simp
    have hstop : indepStochasticExp hB Ht u =ᵐ[P] fun ω ↦ indepStochasticExp hB H (min u T) ω :=
      ((stoppedProcess_indepStochasticExp_indist hB hc hH
        (isStoppingTime_const ℱ T)).ae_eq_eval u).mono fun ω hω ↦ by
        rw [← hω, stoppedProcess_const_eq_min']
    rw [integral_congr_ae hstop, ← h1, h0]
  have hZn_mart (n : ℕ) := hB.martingale_indepStochasticExp_of_multiItoQuadVar_le hc (hHn n)
    (fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u)
  have hconv (u : ℝ≥0) :
      Tendsto (fun n ↦ ∫ ω in A, indepGirsanovComplexExp B (Hn n)
          (fun i ↦ (hW i).stochasticExp (Hn n i)) θ u ω ∂P) atTop
        (𝓝 (∫ ω in A, indepGirsanovComplexExp B Ht
          (fun i ↦ (hW i).stochasticExp (Ht i)) θ u ω ∂P)) := by
    let C : ℝ := Real.exp ((1 / 2) * (∑ i : ι, (θ i) ^ 2) * (u : ℝ))
    have hZ_int_u : Integrable (indepStochasticExp hB Ht u) P := by
      refine (hZ_mart.integrable u).congr ?_
      filter_upwards [(stoppedProcess_indepStochasticExp_indist hB hc hH
        (isStoppingTime_const ℱ T)).ae_eq_eval u] with ω hω
      rw [← stoppedProcess_const_eq_min' (indepStochasticExp hB H) T u ω, hω]
    refine tendsto_setIntegral_of_ae_tendsto_of_norm_le_eq_integral'
      (u := fun n ω ↦ C * indepStochasticExp hB (Hn n) u ω)
      (v := fun ω ↦ C * indepStochasticExp hB Ht u ω)
      (fun n ↦ indepGirsanovComplexExp_aestronglyMeasurable hB (hHn n) θ u)
      (indepGirsanovComplexExp_aestronglyMeasurable hB hHt θ u)
      (fun n ↦ ((hZn_mart n).1.integrable u).const_mul C) (hZ_int_u.const_mul C)
      (fun n ↦ .of_forall fun ω ↦
        mul_nonneg (Real.exp_pos _).le (indepStochasticExp_nonneg _ _ _ _))
      (.of_forall fun ω ↦ mul_nonneg (Real.exp_pos _).le (indepStochasticExp_nonneg _ _ _ _))
      (fun n ↦ .of_forall fun ω ↦ le_of_eq (norm_indepGirsanovComplexExp fun i ↦
        (hW i).stochasticExp_nonneg _ _ _))
      (.of_forall fun ω ↦ le_of_eq (norm_indepGirsanovComplexExp fun i ↦
        (hW i).stochasticExp_nonneg _ _ _))
      ?_ ?_
      (fun n ↦ by rw [integral_const_mul, integral_const_mul, (hZn_mart n).2.1 u, hZ_int_one u]) A
    · filter_upwards [hτ_loc.tendsto_top,
        ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun n ↦
          ((hW i).stoppedProcess_stochasticExp_indist (hc i) (hHt i)
            (hτ_loc.isStoppingTime n)).ae_eq_eval u] with ω htop hZstop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top u))] with n hn
      simp_rw [indepGirsanovComplexExp_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hZn : (hW i).stochasticExp (Hn n i) u ω = (hW i).stochasticExp (Ht i) u ω := by
        have h := hZstop i n; rw [stoppedProcess_eq_of_le hn.le] at h; exact h.symm
      have hDn : ∫ r in Ioc 0 u, Hn n i r ω ∂nnvolume = ∫ r in Ioc 0 u, Ht i r ω ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          dsimp only [Hn]; exact ite_eq_left ((WithTop.coe_le_coe.mpr hr.2).trans hn.le)
      rw [hZn, hDn]
    · filter_upwards [hτ_loc.tendsto_top,
        ae_all_iff.mpr fun n ↦ (stoppedProcess_indepStochasticExp_indist hB hc hHt
          (hτ_loc.isStoppingTime n)).ae_eq_eval u] with ω htop hZstop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top u))] with n hn
      have h := hZstop n; rw [stoppedProcess_eq_of_le hn.le] at h; rw [h]
  exact tendsto_nhds_unique (hconv t) ((hconv s).congr fun n ↦ (heq_n n).symm)

end PrivateGirsanovHelpers

/-! ### Multidimensional Girsanov theorem for general `(ℱ, B, P)` -/

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {H : ι → ℝ≥0 → Ω → ℝ}

/-- **Joint complex Lévy exponential martingale under the Girsanov measure**: if
`t ↦ indepStochasticExp hB H (min t T)` is a true `(ℱ, P)`-martingale, then for every
`θ : ι → ℝ`, `jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T)` is a complex
`(ℱ, girsanovMeasure P (indepStochasticExp hB H) T)`-martingale. -/
theorem martingale_jointLevyComplexExp_girsanovDrift
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P) (θ : ι → ℝ) :
    Martingale (jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T))
      ℱ (girsanovMeasure P (indepStochasticExp hB H) T) := by
  have := hB.isProbabilityMeasure
  let Q := girsanovMeasure P (indepStochasticExp hB H) T
  have hZ_int : Integrable (indepStochasticExp hB H T) P := by
    simpa only [min_self] using hZ_mart.integrable T
  have hZ_one : ∫ ω, indepStochasticExp hB H T ω ∂P = 1 :=
    (hB.martingale_indepStochasticExp_min_iff_integral_eq_one hc hH T).mp hZ_mart
  have : IsProbabilityMeasure Q := isProbabilityMeasure_girsanovMeasure hZ_int
    (.of_forall fun ω ↦ indepStochasticExp_nonneg _ _ _ _) hZ_one
  have hadp (i : ι) : Adapted ℱ (girsanovDrift (B i) (H i) T) := fun t ↦
    (stronglyAdapted_girsanovDrift
      (fun u ↦ Measurable.stronglyMeasurable ((hB.coord_isFilteredPreBrownianReal i).adapted u))
      (hH i).isStronglyPredictable T t).measurable
  have hlevy_sm : StronglyAdapted ℱ (jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T)) :=
    stronglyAdapted_jointLevyComplexExp hadp θ
  have hlevy_int_Q (u : ℝ≥0) :
      Integrable (jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T) u) Q :=
    integrable_jointLevyComplexExp hadp θ u
  have hbayes (u : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ u] A) :
      ∫ ω in A, jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T) u ω ∂Q =
        ∫ ω in A, jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T) u ω *
          (indepStochasticExp hB H (min u T) ω : ℂ) ∂P := by
    rw [setIntegral_girsanovMeasure_eq hZ_int.aemeasurable
      (.of_forall fun ω ↦ indepStochasticExp_nonneg _ _ _ _) (ℱ.le u A hA)]
    let Bil : ℂ →L[ℝ] ℝ →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)).flip
    have hpull := condExp_stronglyMeasurable_bilin_of_bound Bil (ℱ.le u) (hlevy_sm u) hZ_int
      (Real.exp ((∑ i : ι, (θ i) ^ 2) * (u : ℝ) / 2))
      (.of_forall fun ω ↦ le_of_eq (norm_jointLevyComplexExp θ _ u ω))
    have hcond_Z : P[indepStochasticExp hB H T | ℱ u] =ᵐ[P]
        fun ω ↦ indepStochasticExp hB H (min u T) ω := by
      have hmax : min (max u T) T = T := min_eq_right (le_max_right u T)
      simpa only [hmax] using hZ_mart.condExp_ae_eq (le_max_left u T)
    have hint_prod : Integrable (fun ω ↦ indepStochasticExp hB H T ω •
        jointLevyComplexExp θ (fun i ↦ girsanovDrift (B i) (H i) T) u ω) P :=
      (hZ_int.const_mul (Real.exp ((∑ i : ι, (θ i) ^ 2) * (u : ℝ) / 2))).mono'
        (hZ_int.aestronglyMeasurable.smul
          ((hlevy_sm u).mono (ℱ.le u)).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (indepStochasticExp_nonneg _ _ _ _),
            norm_jointLevyComplexExp θ _ u ω, mul_comm])
    rw [← setIntegral_condExp (ℱ.le u) hint_prod hA]
    refine setIntegral_congr_ae (ℱ.le u A hA) ?_
    filter_upwards [hpull, hcond_Z] with ω hp hcZ _
    dsimp only [Bil, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply] at hp
    rw [hp, hcZ, Complex.real_smul, mul_comm]
  refine ⟨hlevy_sm, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hlevy_int_Q t)
    (fun A _ _ ↦ (hlevy_int_Q s).integrableOn) (fun A hA _ ↦ ?_)
    (hlevy_sm s).aestronglyMeasurable).symm
  rw [hbayes s hA, hbayes t (ℱ.mono hst A hA)]
  exact (setIntegral_jointLevyComplexExp_girsanovDrift_mul_min hB hc hH hZ_mart θ hst hA).symm

private lemma norm_cexp_I_mul_ofReal' (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul,
    Complex.ofReal_im, sub_self, Real.exp_zero]

private lemma setIntegral_cexp_sub_girsanovDrift
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P) (θ : ι → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    let Q := girsanovMeasure P (indepStochasticExp hB H) T
    let W := fun i ↦ girsanovDrift (B i) (H i) T
    ∫ ω in A, Complex.exp (Complex.I * ∑ i : ι, (θ i : ℂ) *
        ((W i t ω - W i s ω : ℝ) : ℂ)) ∂Q =
      (Q.real A : ℂ) * ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (θ i : ℂ) ^ 2 *
        (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
  have := hB.isProbabilityMeasure
  intro Q W
  have hZ_int : Integrable (indepStochasticExp hB H T) P := by
    simpa only [min_self] using hZ_mart.integrable T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_girsanovMeasure hZ_int
    (.of_forall fun ω ↦ indepStochasticExp_nonneg _ _ _ _)
    ((hB.martingale_indepStochasticExp_min_iff_integral_eq_one hc hH T).mp hZ_mart)
  have hmart := hB.martingale_jointLevyComplexExp_girsanovDrift hc hH hZ_mart θ
  have hW_sm (i : ι) (u : ℝ≥0) : StronglyMeasurable[ℱ u] (W i u) :=
    stronglyAdapted_girsanovDrift
      (fun r ↦ Measurable.stronglyMeasurable ((hB.coord_isFilteredPreBrownianReal i).adapted r))
      (hH i).isStronglyPredictable T u
  let f₀ : Ω → ℂ := A.indicator (fun _ ↦ (1 : ℂ))
  have hf₀_sm : StronglyMeasurable[ℱ s] f₀ := stronglyMeasurable_const.indicator hA
  let g (ω : Ω) : ℂ := Complex.exp (-(Complex.I * ∑ i : ι, (θ i : ℂ) * (W i s ω : ℂ) +
    (1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) * (t : ℂ)))
  have hg_sm : StronglyMeasurable[ℱ s] g :=
    Complex.continuous_exp.comp_stronglyMeasurable
      ((((Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        (Complex.continuous_ofReal.comp_stronglyMeasurable (hW_sm i s)).const_mul _).const_mul _)
        |>.add stronglyMeasurable_const).neg)
  have hce_g : Q[fun ω ↦ g ω * jointLevyComplexExp θ W t ω | ℱ s] =ᵐ[Q]
      fun ω ↦ g ω * jointLevyComplexExp θ W s ω := by
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (ℱ.le s) hg_sm (hmart.integrable t) (Real.exp (-(1 / 2 * (∑ i : ι, θ i ^ 2) * (t : ℝ))))
      (.of_forall fun ω ↦ by
        dsimp only [g]; rw [Complex.norm_exp]; refine le_of_eq (congrArg Real.exp ?_)
        have hcast : -(Complex.I * ∑ i : ι, (θ i : ℂ) * (W i s ω : ℂ) +
            (1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) * (t : ℂ)) =
            -(Complex.I * ((∑ i : ι, θ i * W i s ω : ℝ) : ℂ) +
              ((1 / 2 * (∑ i : ι, θ i ^ 2) * (t : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
        rw [hcast, Complex.neg_re, Complex.add_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, zero_add, Complex.ofReal_re])
    filter_upwards [hpull, hmart.condExp_ae_eq hst] with ω hp hm_ce
    dsimp only [ContinuousLinearMap.mul_apply'] at hp; rw [hp, hm_ce]
  let dW (ω : Ω) : ℂ :=
    Complex.exp (Complex.I * ∑ i : ι, (θ i : ℂ) * ((W i t ω - W i s ω : ℝ) : ℂ))
  have hdW_eq (ω : Ω) : dW ω = g ω * jointLevyComplexExp θ W t ω := by
    rw [jointLevyComplexExp_eq_exp]; dsimp only [dW, g]; rw [← Complex.exp_add]; congr 1
    simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]; ring
  have hrhs_eq (ω : Ω) : g ω * jointLevyComplexExp θ W s ω =
      Complex.exp (-(1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) *
        (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
    rw [jointLevyComplexExp_eq_exp]; dsimp only [g]; rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hdW_int : Integrable dW Q := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun ω ↦ ?_)
    · exact (Complex.continuous_exp.comp_stronglyMeasurable ((Finset.stronglyMeasurable_fun_sum _
        fun i _ ↦ (Complex.continuous_ofReal.comp_stronglyMeasurable (((hW_sm i t).mono
          (ℱ.le t)).sub ((hW_sm i s).mono (ℱ.le s)))).const_mul _).const_mul _))
        |>.aestronglyMeasurable
    · dsimp only [dW]
      have hcast : Complex.I * ∑ i : ι, (θ i : ℂ) * ((W i t ω - W i s ω : ℝ) : ℂ) =
          Complex.I * ((∑ i : ι, θ i * (W i t ω - W i s ω) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, norm_cexp_I_mul_ofReal']
  have hce_dW : Q[dW | ℱ s] =ᵐ[Q]
      fun _ ↦ Complex.exp (-(1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) *
        (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
    rw [show dW = fun ω ↦ g ω * jointLevyComplexExp θ W t ω from funext hdW_eq]
    exact hce_g.trans (.of_forall hrhs_eq)
  have hce_prod := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
    (ℱ.le s) hf₀_sm hdW_int 1 (.of_forall fun ω ↦ by
      dsimp only [f₀]; by_cases hω : ω ∈ A <;> simp [hω])
  calc ∫ ω in A, dW ω ∂Q
      = ∫ ω, f₀ ω * dW ω ∂Q := by
        rw [← integral_indicator (ℱ.le s A hA)]
        exact integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [f₀, hω])
    _ = ∫ ω, Q[fun ω' ↦ f₀ ω' * dW ω' | ℱ s] ω ∂Q := (integral_condExp (ℱ.le s)).symm
    _ = ∫ ω, f₀ ω * Complex.exp (-(1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) ∂Q := by
        refine integral_congr_ae ?_
        filter_upwards [hce_prod, hce_dW] with ω hp hd
        dsimp only [ContinuousLinearMap.mul_apply'] at hp; rw [hp, hd]
    _ = (∫ ω, f₀ ω ∂Q) * Complex.exp (-(1 / 2 : ℂ) * (∑ i : ι, (θ i : ℂ) ^ 2) *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := integral_mul_const _ _
    _ = (Q.real A : ℂ) * ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (θ i : ℂ) ^ 2 *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
        congr 1
        · dsimp only [f₀]
          rw [integral_indicator (ℱ.le s A hA), setIntegral_const, Complex.real_smul, mul_one]
        · rw [← Complex.exp_sum]; congr 1; simp [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Multidimensional Girsanov theorem (filtered independent pre-Brownian motion)**:
whenever `t ↦ indepStochasticExp hB H (min t T)` is an `(ℱ, P)`-martingale, the tilted measure
`Q := girsanovMeasure P (indepStochasticExp hB H) T` is a probability measure mutually absolutely
continuous with `P` under which `fun i ↦ girsanovDrift (B i) (H i) T` is a filtered independent
pre-Brownian motion relative to `ℱ` (`IsFilteredIndepPreBrownian`). -/
theorem isFilteredIndepPreBrownian_girsanovDrift (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P) :
    let Q := girsanovMeasure P (indepStochasticExp hB H) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredIndepPreBrownian ℱ (fun i ↦ girsanovDrift (B i) (H i) T) Q := by
  classical
  have := hB.isProbabilityMeasure
  intro Q
  have hZ_int : Integrable (indepStochasticExp hB H T) P := by
    simpa only [min_self] using hZ_mart.integrable T
  have hZ_one : ∫ ω, indepStochasticExp hB H T ω ∂P = 1 :=
    (hB.martingale_indepStochasticExp_min_iff_integral_eq_one hc hH T).mp hZ_mart
  have hQ_prob : IsProbabilityMeasure Q := isProbabilityMeasure_girsanovMeasure hZ_int
    (.of_forall fun ω ↦ indepStochasticExp_nonneg _ _ _ _) hZ_one
  have hQP : Q ≪ P := girsanovMeasure_absolutelyContinuous P _ T
  have hPQ : P ≪ Q := absolutelyContinuous_girsanovMeasure hZ_int.aemeasurable
    (.of_forall fun ω ↦ indepStochasticExp_pos _ _ _ _)
  let W : ι → ℝ≥0 → Ω → ℝ := fun i ↦ girsanovDrift (B i) (H i) T
  have hW_sm (i : ι) (t : ℝ≥0) : StronglyMeasurable[ℱ t] (W i t) :=
    stronglyAdapted_girsanovDrift
      (fun u ↦ Measurable.stronglyMeasurable ((hB.coord_isFilteredPreBrownianReal i).adapted u))
      (hH i).isStronglyPredictable T t
  have hW_adp (i : ι) : Adapted ℱ (W i) := fun t ↦ (hW_sm i t).measurable
  have hW_coord (i : ι) : IsFilteredPreBrownianReal ℱ (W i) Q := by
    have h0 : W i 0 =ᵐ[Q] 0 := hQP.ae_eq <| by
      filter_upwards [(hB.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero] with ω hω
      simp [W, hω]
    refine (isFilteredPreBrownianReal_iff_forall_martingale_levyComplexExp (hW_adp i) h0).mpr
      fun r ↦ ?_
    have hm := hB.martingale_jointLevyComplexExp_girsanovDrift hc hH hZ_mart
      (Function.update 0 i r)
    have heq : jointLevyComplexExp (Function.update 0 i r) W = levyComplexExp r (W i) := by
      ext t ω
      rw [jointLevyComplexExp_apply, Finset.prod_eq_single i
        (fun j _ hji ↦ by
          rw [Function.update_of_ne hji, Pi.zero_apply, levyComplexExp_zero_left]; rfl)
        (fun h ↦ absurd (Finset.mem_univ i) h), Function.update_self]
    rwa [heq] at hm
  refine ⟨hQ_prob, hQP, hPQ, hQ_prob, fun i ↦ (hW_coord i).toIsPreBrownianReal, hW_adp,
    fun s t hst ↦ ?_⟩
  let ΔW (ω : Ω) (i : ι) : ℝ := W i t ω - W i s ω
  have hΔW_i_m (i : ι) : Measurable (fun ω ↦ ΔW ω i) :=
    (Measurable.mono (hW_adp i t) (ℱ.le t) le_rfl).sub
      (Measurable.mono (hW_adp i s) (ℱ.le s) le_rfl)
  have hΔW_m : Measurable ΔW := Measurable.of_eval hΔW_i_m
  let Y (ω : Ω) : EuclideanSpace ℝ ι := WithLp.toLp 2 (ΔW ω)
  have hY_m : Measurable Y :=
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.comp hΔW_m
  have hchar (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (Q.restrict A).map Y =
        (Q A) • ((Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2)) := by
    have : IsFiniteMeasure ((Q A) •
        ((Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2))) :=
      ⟨by simp [smul_apply]⟩
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
    ext θ
    have hL : charFun ((Q.restrict A).map Y) θ =
        (Q.real A : ℂ) * ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp i : ℝ) : ℂ) ^ 2 *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      rw [charFun_eq_integral_innerProbChar, integral_map hY_m.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      have hin (ω : Ω) : BoundedContinuousFunction.innerProbChar θ (Y ω) =
          Complex.exp (Complex.I * ∑ i : ι, ((θ.ofLp i : ℝ) : ℂ) * (ΔW ω i : ℂ)) := by
        rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply]
        have hsum : (∑ i : ι, inner ℝ ((Y ω).ofLp i) (θ.ofLp i)) = ∑ i : ι, θ.ofLp i * ΔW ω i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, Y]
        rw [hsum]; congr 1; push_cast; ring
      simp_rw [hin]
      exact setIntegral_cexp_sub_girsanovDrift hB hc hH hZ_mart θ.ofLp hst hA
    have hR : charFun ((Q A) •
          ((Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2))) θ =
        (Q.real A : ℂ) * ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp i : ℝ) : ℂ) ^ 2 *
          (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      rw [charFun_eq_integral_innerProbChar, integral_smul_measure,
        integral_map (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
      change (Q.real A : ℂ) * ∫ x : ι → ℝ, BoundedContinuousFunction.innerProbChar θ
          (WithLp.toLp 2 x) ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)) = _
      have hin_pi (x : ι → ℝ) : BoundedContinuousFunction.innerProbChar θ (WithLp.toLp 2 x) =
          ∏ i : ι, Complex.exp (((θ.ofLp i : ℝ) : ℂ) * (x i : ℂ) * Complex.I) := by
        rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply, ← Complex.exp_sum]
        congr 1
        have hsum : (∑ i : ι, inner ℝ ((WithLp.toLp 2 x).ofLp i) (θ.ofLp i)) =
            ∑ i : ι, θ.ofLp i * x i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply]
        rw [hsum]; push_cast; rw [Finset.sum_mul]
      simp_rw [hin_pi]
      have hprod_int := (iIndepFun_pi (μ := fun _ : ι ↦ gaussianReal 0 (t - s))
        (X := fun (_ : ι) x ↦ x) (fun _ ↦ aemeasurable_id)).integral_fun_prod_comp
        (fun i ↦ (measurable_pi_apply i).aemeasurable)
        (fun i ↦ (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (((θ.ofLp i : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable)
      rw [hprod_int]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hm_eq := integral_map
        (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s))
        (φ := fun f : ι → ℝ ↦ f i)
        (f := fun x : ℝ ↦ Complex.exp (((θ.ofLp i : ℝ) : ℂ) * (x : ℂ) * Complex.I))
        (measurable_pi_apply i).aemeasurable
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (((θ.ofLp i : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable
      rw [← hm_eq,
        (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 (t - s)) i).map_eq,
        ← charFun_apply_real, charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_sub hst,
        Complex.ofReal_sub]
      congr 1; ring
    rw [hL, hR]
  have hchar_univ : Q.map Y = (Measure.pi fun _ : ι ↦ gaussianReal 0 (t - s)).map (WithLp.toLp 2) :=
    by simpa only [Measure.restrict_univ, measure_univ, one_smul] using
      hchar Set.univ MeasurableSet.univ
  have hchar_smul (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (Q.restrict A).map Y = (Q A) • (Q.map Y) := by
    rw [hchar A hA, hchar_univ]
  have hof_m : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable
  have hΔW_smul (A : Set Ω) (hA : MeasurableSet[ℱ s] A) :
      (Q.restrict A).map ΔW = (Q A) • (Q.map ΔW) := by
    have h1 := congrArg (Measure.map WithLp.ofLp) (hchar_smul A hA)
    rw [Measure.map_map hof_m hY_m, Measure.map_smul, Measure.map_map hof_m hY_m] at h1
    · exact h1
    · exact hof_m.aemeasurable
  refine ⟨?_, ?_⟩
  · rw [iIndepFun_iff_charFun_pi (fun i ↦ (hΔW_i_m i).aemeasurable)]
    intro θ
    have hL : charFun (Q.map Y) θ = ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) *
        ((θ.ofLp i : ℝ) : ℂ) ^ 2 * (((t : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ ι) ↦ charFun μ θ) hchar_univ
      rw [hchar_univ] at h1
      rw [charFun_eq_integral_innerProbChar, integral_map hY_m.aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
      have hin (ω : Ω) : BoundedContinuousFunction.innerProbChar θ (Y ω) =
          Complex.exp (Complex.I * ∑ i : ι, ((θ.ofLp i : ℝ) : ℂ) * (ΔW ω i : ℂ)) := by
        rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply]
        have hsum : (∑ i : ι, inner ℝ ((Y ω).ofLp i) (θ.ofLp i)) = ∑ i : ι, θ.ofLp i * ΔW ω i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, Y]
        rw [hsum]; congr 1; push_cast; ring
      simp_rw [hin]
      have hce := setIntegral_cexp_sub_girsanovDrift hB hc hH hZ_mart θ.ofLp hst MeasurableSet.univ
      simpa only [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] using hce
    rw [hL]
    refine Finset.prod_congr rfl fun i _ ↦ Eq.symm ?_
    change charFun (Q.map (W i t - W i s)) (θ.ofLp i) = _
    rw [((hW_coord i).hasLaw_sub_of_le hst).map_eq, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_sub hst,
      Complex.ofReal_sub]
    congr 1; ring
  · rw [Indep_iff]
    intro B' A hB' hA
    obtain ⟨Bs, hBs, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB'
    have h1 := congrArg (fun μ : Measure (ι → ℝ) ↦ μ Bs) (hΔW_smul A hA)
    simp only [Measure.map_apply hΔW_m hBs, Measure.restrict_apply (hBs.preimage hΔW_m),
      smul_apply, smul_eq_mul] at h1
    rw [h1, mul_comm]

/-- **Joint increment characteristic function across coordinates and a monotone time grid under
the Girsanov measure**: for any monotone grid `t : Fin (M + 1) → ℝ≥0`, coefficients
`c : ι → Fin M → ℝ`, and `A ∈ ℱ (t 0)`, the joint Fourier transform of the increments
`girsanovDrift (B i) (H i) T (t k.succ) - girsanovDrift (B i) (H i) T (t k.castSucc)` on `A`
factors completely across coordinates and time intervals. -/
theorem setIntegral_cexp_grid_sub_girsanovDrift (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P)
    {M : ℕ} {t : Fin (M + 1) → ℝ≥0} (ht : Monotone t) (c : ι → Fin M → ℝ)
    {A : Set Ω} (hA : MeasurableSet[ℱ (t 0)] A) :
    let Q := girsanovMeasure P (indepStochasticExp hB H) T
    let W := fun i ↦ girsanovDrift (B i) (H i) T
    ∫ ω in A, Complex.exp (Complex.I * ∑ k : Fin M, ∑ i : ι, (c i k : ℂ) *
        ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ)) ∂Q =
      (Q.real A : ℂ) * ∏ k : Fin M, ∏ i : ι,
        Complex.exp (-(1 / 2 : ℂ) * (c i k : ℂ) ^ 2 *
          (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
  classical
  intro Q W
  have ⟨hQ_prob, _, _, hW_Q⟩ := hB.isFilteredIndepPreBrownian_girsanovDrift hc hH hZ_mart
  have hW_sm (i : ι) (u : ℝ≥0) : StronglyMeasurable[ℱ u] (W i u) :=
    stronglyAdapted_girsanovDrift
      (fun r ↦ ((hB.coord_isFilteredPreBrownianReal i).adapted r).stronglyMeasurable)
      (hH i).isStronglyPredictable T u
  induction M with
  | zero => simp [Finset.univ_eq_empty]
  | succ M ih =>
    let t' : Fin (M + 1) → ℝ≥0 := fun k ↦ t k.castSucc
    have ht' : Monotone t' := fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
    let c' : ι → Fin M → ℝ := fun i k ↦ c i k.castSucc
    have hih := ih ht' c' hA
    let s : ℝ≥0 := t (Fin.last M).castSucc
    let u : ℝ≥0 := t (Fin.last M).succ
    have hsu : s ≤ u := ht (Fin.castSucc_le_succ _)
    let θ : ι → ℝ := fun i ↦ c i (Fin.last M)
    have hA_s : MeasurableSet[ℱ s] A := ℱ.mono (ht (Fin.zero_le _)) A hA
    let f₀ (ω : Ω) : ℂ := A.indicator (fun ω' ↦ Complex.exp (Complex.I * ∑ k : Fin M, ∑ i : ι,
      (c' i k : ℂ) * ((W i (t' k.succ) ω' - W i (t' k.castSucc) ω' : ℝ) : ℂ))) ω
    have hf₀_sm : StronglyMeasurable[ℱ s] f₀ := by
      refine (Complex.continuous_exp.comp_stronglyMeasurable ?_).indicator hA_s
      refine (Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_).const_mul _
      have h1 : StronglyMeasurable[ℱ s] (W i (t' k.succ)) :=
        (hW_sm i _).mono (ℱ.mono (ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k.succ))))
      have h0 : StronglyMeasurable[ℱ s] (W i (t' k.castSucc)) :=
        (hW_sm i _).mono (ℱ.mono (ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k.castSucc))))
      exact (Complex.continuous_ofReal.comp_stronglyMeasurable (h1.sub h0)).const_mul _
    have hf₀_norm (ω : Ω) : ‖f₀ ω‖ ≤ 1 := by
      dsimp only [f₀]
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]
        have hcast : Complex.I * ∑ k : Fin M, ∑ i : ι, (c' i k : ℂ) *
            ((W i (t' k.succ) ω - W i (t' k.castSucc) ω : ℝ) : ℂ) =
            Complex.I * ((∑ k : Fin M, ∑ i : ι, c' i k *
              (W i (t' k.succ) ω - W i (t' k.castSucc) ω) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, norm_cexp_I_mul_ofReal']
      · rw [Set.indicator_of_notMem hω, norm_zero]; exact zero_le_one
    let dLast (ω : Ω) : ℂ :=
      Complex.exp (Complex.I * ∑ i : ι, (θ i : ℂ) * ((W i u ω - W i s ω : ℝ) : ℂ))
    have hdLast_int : Integrable dLast Q :=
      Integrable.of_bound (Complex.continuous_exp.comp_stronglyMeasurable
        (((Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
          (Complex.continuous_ofReal.comp_stronglyMeasurable
            (((hW_sm i u).mono (ℱ.le u)).sub ((hW_sm i s).mono (ℱ.le s))))
            |>.const_mul _).const_mul _))).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by
          dsimp only [dLast]
          have hcast : Complex.I * ∑ i : ι, (θ i : ℂ) * ((W i u ω - W i s ω : ℝ) : ℂ) =
              Complex.I * ((∑ i : ι, θ i * (W i u ω - W i s ω) : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, norm_cexp_I_mul_ofReal'])
    have hce_dLast : Q[dLast | ℱ s] =ᵐ[Q]
        fun _ ↦ ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (θ i : ℂ) ^ 2 *
          (((u : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
      have hcon : Integrable (fun _ : Ω ↦ ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (θ i : ℂ) ^ 2 *
          (((u : ℝ) - (s : ℝ) : ℝ) : ℂ))) Q := integrable_const _
      refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hdLast_int
        (fun E _ _ ↦ hcon.integrableOn) (fun E hE _ ↦ ?_)
        stronglyMeasurable_const.aestronglyMeasurable).symm
      simpa only [setIntegral_const, smul_eq_mul, Complex.real_smul, dLast] using
        (setIntegral_cexp_sub_girsanovDrift hB hc hH hZ_mart θ hsu hE).symm
    have hce_prod := condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ)
      (ℱ.le s) hf₀_sm hdLast_int 1 (.of_forall hf₀_norm)
    have hsplit (ω : Ω) : A.indicator (fun ω' ↦ Complex.exp (Complex.I * ∑ k : Fin (M + 1),
        ∑ i : ι, (c i k : ℂ) * ((W i (t k.succ) ω' - W i (t k.castSucc) ω' : ℝ) : ℂ))) ω =
        f₀ ω * dLast ω := by
      by_cases hω : ω ∈ A
      · simp only [f₀, dLast, Set.indicator_of_mem hω, ← Complex.exp_add]
        congr 1; rw [Fin.sum_univ_castSucc, mul_add]; rfl
      · simp [f₀, hω]
    calc ∫ ω in A, Complex.exp (Complex.I * ∑ k : Fin (M + 1), ∑ i : ι, (c i k : ℂ) *
            ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ)) ∂Q
        = ∫ ω, f₀ ω * dLast ω ∂Q := by
          rw [← integral_indicator (ℱ.le _ A hA)]; exact integral_congr_ae (.of_forall hsplit)
      _ = ∫ ω, Q[fun ω' ↦ f₀ ω' * dLast ω' | ℱ s] ω ∂Q := (integral_condExp (ℱ.le s)).symm
      _ = ∫ ω, f₀ ω * (∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (θ i : ℂ) ^ 2 *
            (((u : ℝ) - (s : ℝ) : ℝ) : ℂ))) ∂Q := by
          refine integral_congr_ae ?_
          filter_upwards [hce_prod, hce_dLast] with ω hp hd
          dsimp only [ContinuousLinearMap.mul_apply'] at hp; rw [hp, hd]
      _ = (∫ ω in A, Complex.exp (Complex.I * ∑ k : Fin M, ∑ i : ι, (c' i k : ℂ) *
            ((W i (t' k.succ) ω - W i (t' k.castSucc) ω : ℝ) : ℂ)) ∂Q) *
          ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (θ i : ℂ) ^ 2 *
            (((u : ℝ) - (s : ℝ) : ℝ) : ℂ)) := by
          rw [integral_mul_const, integral_indicator (ℱ.le _ A hA)]
      _ = (Q.real A : ℂ) * ∏ k : Fin (M + 1), ∏ i : ι,
            Complex.exp (-(1 / 2 : ℂ) * (c i k : ℂ) ^ 2 *
              (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
          rw [hih, mul_assoc, Fin.prod_univ_castSucc]; rfl

/-- **Joint increment independence across coordinates and any monotone time grid under
the Girsanov measure**: for any monotone `t : Fin (M + 1) → ℝ≥0`, the coordinate-interval
increments `(i, k) ↦ girsanovDrift (B i) (H i) T (t k.succ) - girsanovDrift (B i) (H i) T
(t k.castSucc)` are mutually independent under `girsanovMeasure P (indepStochasticExp hB H) T`.
-/
theorem iIndepFun_grid_sub_girsanovDrift (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P)
    {M : ℕ} {t : Fin (M + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun (p : ι × Fin M) (ω : Ω) ↦
        girsanovDrift (B p.1) (H p.1) T (t p.2.succ) ω -
          girsanovDrift (B p.1) (H p.1) T (t p.2.castSucc) ω)
      (girsanovMeasure P (indepStochasticExp hB H) T) := by
  classical
  have ⟨hQ_prob, _, _, hW_Q⟩ := hB.isFilteredIndepPreBrownian_girsanovDrift hc hH hZ_mart
  let Q := girsanovMeasure P (indepStochasticExp hB H) T
  let W := fun i ↦ girsanovDrift (B i) (H i) T
  let Δ (p : ι × Fin M) (ω : Ω) : ℝ := W p.1 (t p.2.succ) ω - W p.1 (t p.2.castSucc) ω
  have hW_m (i : ι) (u : ℝ≥0) : Measurable (W i u) :=
    ((stronglyAdapted_girsanovDrift
      (fun r ↦ Measurable.stronglyMeasurable ((hB.coord_isFilteredPreBrownianReal i).adapted r))
      (hH i).isStronglyPredictable T u).mono (ℱ.le u)).measurable
  have hΔ_m (p : ι × Fin M) : Measurable (Δ p) := (hW_m p.1 _).sub (hW_m p.1 _)
  rw [iIndepFun_iff_charFun_pi (fun p ↦ (hΔ_m p).aemeasurable)]
  intro θ
  have hm : Measurable (fun ω ↦ WithLp.toLp 2 (fun p : ι × Fin M ↦ Δ p ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : ι × Fin M ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hΔ_m)
  have hcf_all : charFun (Q.map (fun ω ↦ WithLp.toLp 2 (fun p : ι × Fin M ↦ Δ p ω))) θ =
      ∏ k : Fin M, ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp (i, k) : ℝ) : ℂ) ^ 2 *
        (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
    rw [charFun_eq_integral_innerProbChar, integral_map hm.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    have hin (ω : Ω) : BoundedContinuousFunction.innerProbChar θ
          (WithLp.toLp 2 (fun p : ι × Fin M ↦ Δ p ω)) =
        Complex.exp (Complex.I * ∑ k : Fin M, ∑ i : ι,
          ((θ.ofLp (i, k) : ℝ) : ℂ) * (Δ (i, k) ω : ℂ)) := by
      rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply]
      have hsum : (∑ p : ι × Fin M,
            inner ℝ ((WithLp.toLp 2 (fun q : ι × Fin M ↦ Δ q ω)).ofLp p) (θ.ofLp p)) =
          ∑ p : ι × Fin M, θ.ofLp p * Δ p ω :=
        Finset.sum_congr rfl fun p _ ↦ by simp [RCLike.inner_apply]
      rw [hsum]; congr 1; push_cast; rw [Fintype.sum_prod_type, Finset.sum_comm]; ring
    simp_rw [hin]
    have hA := hB.setIntegral_cexp_grid_sub_girsanovDrift hc hH hZ_mart ht
      (fun i k ↦ θ.ofLp (i, k)) MeasurableSet.univ
    simpa only [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] using hA
  rw [hcf_all]
  have hcf_one (p : ι × Fin M) : charFun (Q.map (Δ p)) (θ p) =
      Complex.exp (-(1 / 2 : ℂ) * ((θ.ofLp p : ℝ) : ℂ) ^ 2 *
        (((t p.2.succ : ℝ) - (t p.2.castSucc : ℝ) : ℝ) : ℂ)) := by
    have hlaw := (hW_Q.coord_isFilteredPreBrownianReal p.1).hasLaw_sub_of_le
      (ht (Fin.castSucc_le_succ p.2))
    change charFun (Q.map (W p.1 (t p.2.succ) - W p.1 (t p.2.castSucc))) (θ.ofLp p) = _
    have hv : ((t p.2.succ - t p.2.castSucc : ℝ≥0) : ℂ) =
        ((t p.2.succ : ℝ) : ℂ) - ((t p.2.castSucc : ℝ) : ℂ) := by
      rw [NNReal.coe_sub (ht (Fin.castSucc_le_succ p.2)), Complex.ofReal_sub]
    rw [hlaw.map_eq, charFun_gaussianReal, hv]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1; rw [Complex.ofReal_sub]; ring
  exact ((Finset.prod_congr rfl fun p _ ↦ hcf_one p).trans
    ((Fintype.prod_prod_type _).trans Finset.prod_comm)).symm

/-- **Joint coordinate increment independence under the Girsanov measure**: for any `s ≤ t`, the
coordinate increments `i ↦ girsanovDrift (B i) (H i) T t - girsanovDrift (B i) (H i) T s` are
mutually independent under `girsanovMeasure P (indepStochasticExp hB H) T`. -/
theorem iIndepFun_sub_girsanovDrift (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    iIndepFun (fun (i : ι) (ω : Ω) ↦
        girsanovDrift (B i) (H i) T t ω - girsanovDrift (B i) (H i) T s ω)
      (girsanovMeasure P (indepStochasticExp hB H) T) := by
  let g : Fin 2 → ℝ≥0 := ![s, t]
  have hg : Monotone g := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [g]
  exact (hB.iIndepFun_grid_sub_girsanovDrift hc hH hZ_mart hg).precomp
    (g := fun i : ι ↦ (i, (0 : Fin 1))) fun _ _ h ↦ congrArg Prod.fst h

/-- **Multidimensional Girsanov theorem (`IsIndepBrownian`)**: under
`Q := girsanovMeasure P (indepStochasticExp hB H) T`, the drift-compensated family
`fun i ↦ girsanovDrift (B i) (H i) T` is an `IsIndepBrownian` (mutually independent coordinate
processes, each a continuous Brownian motion). -/
theorem isIndepBrownian_girsanovDrift (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ indepStochasticExp hB H (min t T)) ℱ P) :
    IsIndepBrownian (fun i ↦ girsanovDrift (B i) (H i) T)
      (girsanovMeasure P (indepStochasticExp hB H) T) := by
  classical
  have ⟨hQ_prob, hQP, _, hW_Q⟩ := hB.isFilteredIndepPreBrownian_girsanovDrift hc hH hZ_mart
  let Q := girsanovMeasure P (indepStochasticExp hB H) T
  let W := fun i ↦ girsanovDrift (B i) (H i) T
  have hW_m (i : ι) (t : ℝ≥0) : Measurable (W i t) :=
    ((stronglyAdapted_girsanovDrift
      (fun r ↦ Measurable.stronglyMeasurable ((hB.coord_isFilteredPreBrownianReal i).adapted r))
      (hH i).isStronglyPredictable T t).mono (ℱ.le t)).measurable
  have hW_path_m (i : ι) : Measurable (fun ω t ↦ W i t ω) := measurable_pi_iff.mpr (hW_m i)
  have h0 (i : ι) : W i 0 =ᵐ[Q] 0 := hQP.ae_eq <| by
    filter_upwards [(hB.coord_isFilteredPreBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    simp [W, hω]
  have hfin_indep (J : Finset ℝ≥0) : iIndepFun (fun i ω (j : J) ↦ W i j.1 ω) Q := by
    let S : Finset ℝ≥0 := insert 0 J
    let M : ℕ := S.card - 1
    obtain ⟨g, -, hg_strict, -, hg_img, -⟩ :=
      Finset.exists_strictMonoOn_Iic_surj S ⟨0, Finset.mem_insert_self _ _⟩
    have hg0 : g 0 = 0 := by
      obtain ⟨r, hr, hreq⟩ : ∃ r ≤ M, g r = 0 := by
        change 0 ∈ g '' Set.Iic M; rw [hg_img]; exact Finset.mem_insert_self _ _
      have hle : g 0 ≤ g r := hg_strict.monotoneOn (Nat.zero_le M) hr (Nat.zero_le r)
      rw [hreq] at hle
      exact le_bot_iff.mp hle
    let t : Fin (M + 1) → ℝ≥0 := fun k ↦ g k.1
    have ht_mono : Monotone t := fun a b hab ↦
      hg_strict.monotoneOn (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) hab
    let kOf (j : J) : Fin (M + 1) :=
      ⟨(Classical.choose (show ∃ r ≤ M, g r = j.1 from by
        change j.1 ∈ g '' Set.Iic M; rw [hg_img]; exact Finset.mem_insert_of_mem j.2)),
       Nat.lt_succ_of_le (Classical.choose_spec (show ∃ r ≤ M, g r = j.1 from by
        change j.1 ∈ g '' Set.Iic M; rw [hg_img]; exact Finset.mem_insert_of_mem j.2)).1⟩
    have hkOf_eq (j : J) : t (kOf j) = j.1 :=
      (Classical.choose_spec (show ∃ r ≤ M, g r = j.1 from by
        change j.1 ∈ g '' Set.Iic M; rw [hg_img]; exact Finset.mem_insert_of_mem j.2)).2
    let X (i : ι) (ω : Ω) : EuclideanSpace ℝ J := WithLp.toLp 2 (fun j : J ↦ W i j.1 ω)
    have hX_m (i : ι) : Measurable (X i) :=
      (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun j ↦ hW_m i j.1)
    have hX_ind : iIndepFun X Q := by
      rw [iIndepFun_iff_charFun_pi (fun i ↦ (hX_m i).aemeasurable)]
      intro θ
      let c (i : ι) (j : J) : ℝ := (θ.ofLp i).ofLp j
      let d (i : ι) (k : Fin M) : ℝ := ∑ j : J, if k.1 < (kOf j).1 then c i j else 0
      have hlin (c' : ι → J → ℝ) (d' : ι → Fin M → ℝ)
          (hd : ∀ i k, d' i k = ∑ j : J, if k.1 < (kOf j).1 then c' i j else 0) :
          ∫ ω, Complex.exp (Complex.I * ∑ i : ι, ∑ j : J, (c' i j : ℂ) * (W i j.1 ω : ℂ)) ∂Q =
            ∏ k : Fin M, ∏ i : ι, Complex.exp (-(1 / 2 : ℂ) * (d' i k : ℂ) ^ 2 *
              (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
        have hae : (fun ω ↦ Complex.exp (Complex.I * ∑ i : ι, ∑ j : J,
              (c' i j : ℂ) * (W i j.1 ω : ℂ))) =ᵐ[Q]
            fun ω ↦ Complex.exp (Complex.I * ∑ k : Fin M, ∑ i : ι, (d' i k : ℂ) *
              ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ)) := by
          filter_upwards [ae_all_iff.mpr h0] with ω hω0
          congr 2
          have hcoord (i : ι) :
              (∑ j : J, (c' i j : ℂ) * (W i j.1 ω : ℂ)) =
              ∑ k : Fin M, (d' i k : ℂ) *
                ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ) := by
            have htele (j : J) : (W i j.1 ω : ℂ) = ∑ k : Fin M, if k.1 < (kOf j).1 then
                ((W i (t k.succ) ω - W i (t k.castSucc) ω : ℝ) : ℂ) else 0 := by
              have hsub (m : ℕ) (hm : m ≤ M) :
                  (∑ k : Fin M, if k.1 < m then
                    (W i (t k.succ) ω - W i (t k.castSucc) ω) else 0) =
                  W i (t ⟨m, Nat.lt_succ_of_le hm⟩) ω - W i (t 0) ω := by
                induction m with
                | zero => simp
                | succ m ihm =>
                  let km : Fin M := ⟨m, hm⟩
                  have hsplit (k : Fin M) :
                      (if k.1 < m + 1 then W i (t k.succ) ω - W i (t k.castSucc) ω else 0) =
                        (if k.1 < m then W i (t k.succ) ω - W i (t k.castSucc) ω else 0) +
                          if k = km then W i (t km.succ) ω - W i (t km.castSucc) ω else 0 := by
                    by_cases h1 : k.1 < m
                    · have hne : k ≠ km := fun h ↦ h1.not_ge (congrArg Fin.val h).ge
                      simp [h1, Nat.lt_succ_of_lt h1, hne]
                    · by_cases h2 : k = km
                      · subst h2; simp [km]
                      · have hnot : ¬ k.1 < m + 1 := by
                          intro hlt; exact h2 (Fin.ext (by dsimp [km]; omega))
                        simp [h1, h2, hnot]
                  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
                    ite_true, ihm (Nat.le_of_lt hm)]
                  change W i (t ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩) ω - W i (t 0) ω +
                    (W i (t ⟨m + 1, Nat.lt_succ_of_le hm⟩) ω -
                      W i (t ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm)⟩) ω) = _
                  ring
              have h0W : W i (t 0) ω = 0 := by
                change W i (g 0) ω = 0; rw [hg0]; exact hω0 i
              have hreal := hsub (kOf j).1 (Nat.le_of_lt_succ (kOf j).isLt)
              rw [show (⟨(kOf j).1, Nat.lt_succ_of_le (Nat.le_of_lt_succ (kOf j).isLt)⟩ :
                  Fin (M + 1)) = kOf j from Fin.ext rfl, hkOf_eq j, h0W, sub_zero] at hreal
              have hc : (W i j.1 ω : ℂ) = ((∑ k : Fin M, if k.1 < (kOf j).1 then
                  (W i (t k.succ) ω - W i (t k.castSucc) ω) else 0 : ℝ) : ℂ) :=
                congrArg ((↑) : ℝ → ℂ) hreal.symm
              rw [hc]; push_cast
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              split_ifs <;> simp
            simp_rw [htele, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hd i k]; push_cast; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
          exact (Finset.sum_congr rfl fun i _ ↦ hcoord i).trans Finset.sum_comm
        rw [integral_congr_ae hae]
        have hce := hB.setIntegral_cexp_grid_sub_girsanovDrift hc hH hZ_mart ht_mono d'
          MeasurableSet.univ
        simpa only [setIntegral_univ, probReal_univ, Complex.ofReal_one, one_mul] using hce
      have hL : charFun (Q.map (fun ω ↦ WithLp.toLp 2 (X · ω))) θ =
          ∏ i : ι, ∏ k : Fin M, Complex.exp (-(1 / 2 : ℂ) * (d i k : ℂ) ^ 2 *
            (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
        have hm_all : Measurable (fun ω ↦ WithLp.toLp 2 (X · ω)) :=
          (PiLp.continuous_toLp 2 (fun _ : ι ↦ EuclideanSpace ℝ J)).measurable.comp
            (measurable_pi_iff.mpr hX_m)
        rw [charFun_eq_integral_innerProbChar, integral_map hm_all.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
        have hin (ω : Ω) : BoundedContinuousFunction.innerProbChar θ (WithLp.toLp 2 (X · ω)) =
            Complex.exp (Complex.I * ∑ i : ι, ∑ j : J, (c i j : ℂ) * (W i j.1 ω : ℂ)) := by
          rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply]
          have hsum (i : ι) :
              inner ℝ ((WithLp.toLp 2 (X · ω)).ofLp i) (θ.ofLp i) = ∑ j : J, c i j * W i j.1 ω := by
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, c, X]
          simp_rw [hsum]; congr 1; push_cast; ring
        simp_rw [hin]; rw [hlin c d fun _ _ ↦ rfl, Finset.prod_comm]
      have hR (i₀ : ι) : charFun (Q.map (X i₀)) (θ i₀) =
          ∏ k : Fin M, Complex.exp (-(1 / 2 : ℂ) * (d i₀ k : ℂ) ^ 2 *
            (((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℝ) : ℂ)) := by
        rw [charFun_eq_integral_innerProbChar, integral_map (hX_m i₀).aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
        have hin (ω : Ω) : BoundedContinuousFunction.innerProbChar (θ i₀) (X i₀ ω) =
            Complex.exp (Complex.I * ∑ i : ι, ∑ j : J,
              ((Function.update (0 : ι → J → ℝ) i₀ (c i₀) i j : ℝ) : ℂ) *
                (W i j.1 ω : ℂ)) := by
          rw [BoundedContinuousFunction.innerProbChar_apply, PiLp.inner_apply]
          have hsum : (∑ j : J, inner ℝ ((X i₀ ω).ofLp j) ((θ i₀).ofLp j)) =
              ∑ i : ι, ∑ j : J, Function.update (0 : ι → J → ℝ) i₀ (c i₀) i j * W i j.1 ω := by
            rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Function.update_of_ne hi])
              (fun h ↦ absurd (Finset.mem_univ i₀) h), Function.update_self]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, c, X]
          rw [hsum]; congr 1; push_cast; ring
        simp_rw [hin]
        have hd_upd (i : ι) (k : Fin M) :
            Function.update (0 : ι → Fin M → ℝ) i₀ (d i₀) i k =
              ∑ j : J, if k.1 < (kOf j).1 then
                Function.update (0 : ι → J → ℝ) i₀ (c i₀) i j else 0 := by
          by_cases hi : i = i₀
          · subst hi; simp [d]
          · simp [Function.update_of_ne hi]
        rw [hlin _ _ hd_upd, Finset.prod_comm, Finset.prod_eq_single i₀
          (fun i _ hi ↦ Finset.prod_eq_one fun k _ ↦ by
            simp [Function.update_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ i₀) h), Function.update_self]
      rw [hL]
      exact Finset.prod_congr rfl fun i _ ↦ (hR i).symm
    have hof_m : Measurable (WithLp.ofLp : EuclideanSpace ℝ J → (J → ℝ)) :=
      measurable_pi_iff.mpr fun j ↦ (PiLp.continuous_apply 2 (fun _ : J ↦ ℝ) j).measurable
    exact hX_ind.comp (fun _ ↦ WithLp.ofLp) (fun _ ↦ hof_m)
  refine ⟨⟨hQ_prob, fun i ↦ (hW_Q.coord_isFilteredPreBrownianReal i).toIsPreBrownianReal, ?_⟩,
    fun i ↦ hQP (ae_continuous_girsanovDrift (hc i) (hH i) T)⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hW_path_m i).aemeasurable)]
  let μ₁ : Measure (ι × ℝ≥0 → ℝ) :=
    (Q.map (fun ω i t ↦ W i t ω)).map (Function.uncurry : (ι → ℝ≥0 → ℝ) → (ι × ℝ≥0 → ℝ))
  let μ₂ : Measure (ι × ℝ≥0 → ℝ) :=
    (Measure.pi fun i ↦ Q.map (fun ω t ↦ W i t ω)).map
      (Function.uncurry : (ι → ℝ≥0 → ℝ) → (ι × ℝ≥0 → ℝ))
  have hunc_m : Measurable (Function.uncurry : (ι → ℝ≥0 → ℝ) → (ι × ℝ≥0 → ℝ)) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hcur_m : Measurable (Function.curry : (ι × ℝ≥0 → ℝ) → (ι → ℝ≥0 → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (i, t)
  have hμ_eq : μ₁ = μ₂ := by
    have : IsProbabilityMeasure μ₁ := (Measure.isProbabilityMeasure_map_iff hunc_m.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.mpr hW_path_m).aemeasurable).mpr
        hQ_prob)
    refine ext_of_generate_finite (measurableCylinders fun _ : ι × ℝ≥0 ↦ ℝ)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders (fun s hs ↦ ?_)
      (by dsimp only [μ₁, μ₂]; simp [Measure.map_apply hunc_m MeasurableSet.univ])
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hs
    let J : Finset ℝ≥0 := I.image Prod.snd
    let proj (x : ι → J → ℝ) (p : I) : ℝ :=
      x p.1.1 ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
    have hproj_m : Measurable proj := measurable_pi_iff.mpr fun p ↦
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    have hcyl_1 : μ₁ (MeasureTheory.cylinder I S) =
        (Q.map (fun ω i (j : J) ↦ W i j.1 ω)) (proj ⁻¹' S) := by
      dsimp only [μ₁]
      rw [Measure.map_map hunc_m (measurable_pi_iff.mpr hW_path_m),
        Measure.map_apply (hunc_m.comp (measurable_pi_iff.mpr hW_path_m))
          (MeasurableSet.cylinder I hS),
        Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          hW_m i j.1) (hS.preimage hproj_m)]
      rfl
    have hcyl_2 : μ₂ (MeasureTheory.cylinder I S) =
        (Measure.pi fun i ↦ Q.map (fun ω (j : J) ↦ W i j.1 ω)) (proj ⁻¹' S) := by
      have hm_pi : Measurable (fun (x : ι → ℝ≥0 → ℝ) (i : ι) (j : J) ↦ x i j.1) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply j.1).comp (measurable_pi_apply i)
      dsimp only [μ₂]
      rw [Measure.map_apply hunc_m (MeasurableSet.cylinder I hS)]
      have hpi_map : (Measure.pi fun i ↦ Q.map (fun ω (j : J) ↦ W i j.1 ω)) =
          (Measure.pi fun i ↦ Q.map (fun ω t ↦ W i t ω)).map
            (fun x i (j : J) ↦ x i j.1) := by
        have hcomp (i : ι) : Q.map (fun ω (j : J) ↦ W i j.1 ω) =
            (Q.map (fun ω t ↦ W i t ω)).map (fun f (j : J) ↦ f j.1) :=
          (Measure.map_map (measurable_pi_iff.mpr fun j : J ↦ measurable_pi_apply j.1)
            (hW_path_m i)).symm
        simp_rw [hcomp]; exact (Measure.pi_map_pi fun _ ↦
          (measurable_pi_iff.mpr fun j : J ↦ measurable_pi_apply j.1).aemeasurable).symm
      rw [hpi_map, Measure.map_apply hm_pi (hS.preimage hproj_m)]; rfl
    rw [hcyl_1, hcyl_2]
    exact congrArg (fun ν : Measure (ι → J → ℝ) ↦ ν (proj ⁻¹' S))
      ((hfin_indep J).map_fun_eq_pi_map fun i ↦
        (measurable_pi_iff.mpr fun j : J ↦ hW_m i j.1).aemeasurable)
  have hcur := congrArg (Measure.map (Function.curry : (ι × ℝ≥0 → ℝ) → (ι → ℝ≥0 → ℝ))) hμ_eq
  dsimp only [μ₁, μ₂] at hcur
  rw [Measure.map_map hcur_m hunc_m, Measure.map_map hcur_m hunc_m,
    show (Function.curry ∘ Function.uncurry : (ι → ℝ≥0 → ℝ) → (ι → ℝ≥0 → ℝ)) = id from rfl,
    Measure.map_id, Measure.map_id] at hcur
  exact hcur

/-- **Multidimensional Girsanov theorem for drifts bounded on `(0, T] × Ω`**. -/
theorem isFilteredIndepPreBrownian_girsanovDrift_of_bdd_on_Ioc
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) (T : ℝ≥0) {K : ℝ}
    (hHb : ∀ i, ∀ s ∈ Ioc 0 T, ∀ ω, |H i s ω| ≤ K) :
    let Q := girsanovMeasure P (indepStochasticExp hB H) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredIndepPreBrownian ℱ (fun i ↦ girsanovDrift (B i) (H i) T) Q :=
  hB.isFilteredIndepPreBrownian_girsanovDrift hc hH
    (hB.martingale_indepStochasticExp_of_bdd_on_Ioc hc hH T hHb).2.2.1

/-- **Multidimensional Girsanov theorem under multidimensional Novikov's criterion**: under
`Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P`,
`fun i ↦ girsanovDrift (B i) (H i) T` is a filtered independent pre-Brownian motion under
`Q := girsanovMeasure P (indepStochasticExp hB H) T`. -/
theorem isFilteredIndepPreBrownian_girsanovDrift_of_novikov
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P) :
    let Q := girsanovMeasure P (indepStochasticExp hB H) T
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredIndepPreBrownian ℱ (fun i ↦ girsanovDrift (B i) (H i) T) Q :=
  hB.isFilteredIndepPreBrownian_girsanovDrift hc hH
    (hB.martingale_indepStochasticExp_min_of_novikov hc hH hNov)

/-- **Multidimensional Girsanov theorem (`IsIndepBrownian`) under multidimensional Novikov's
criterion**. -/
theorem isIndepBrownian_girsanovDrift_of_novikov (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i)) {T : ℝ≥0}
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * multiItoQuadVar H T ω)) P) :
    IsIndepBrownian (fun i ↦ girsanovDrift (B i) (H i) T)
      (girsanovMeasure P (indepStochasticExp hB H) T) :=
  hB.isIndepBrownian_girsanovDrift hc hH
    (hB.martingale_indepStochasticExp_min_of_novikov hc hH hNov)

end ProbabilityTheory.IsFilteredIndepPreBrownian

