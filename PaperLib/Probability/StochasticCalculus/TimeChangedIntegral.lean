module

public import PaperLib.Probability.StochasticCalculus.TimeChangedMeasure
public import PaperLib.Probability.StochasticCalculus.TimeChangedMoments
public import PaperLib.Probability.StochasticCalculus.TimeChangedOrthogonality
public import PaperLib.Probability.StochasticCalculus.TimeChangedIto
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Stochastic Integral and Non-Anticipating Derivative for Time-Changed Lévy Measures

Constructs the isometric stochastic integral `ProbabilityTheory.timeChangedLevyIntegral` on
`predictableL2Submodule P ℱ T lamB lamH ν` by Bounded Linear Transformation (BLT) extension from
elementary `ℱ`-predictable rectangles, proves the `ℱ`-martingale integral property
`ProbabilityTheory.isMartingaleIntegralOn_timeChangedLevyIntegral`, and develops the Hilbert
adjoint non-anticipating derivative `ProbabilityTheory.nonAnticipatingDerivative` together with
its duality identity and Clark–Ocone orthogonal representation.

## Main declarations

* `ProbabilityTheory.IsTimeChangedLevyMeasure.setIntegral_sq_Ioc_eq`
* `ProbabilityTheory.timeChangedLevyIntegral`,
  `ProbabilityTheory.timeChangedLevyIntegral_indicator_rect`,
  `ProbabilityTheory.isMartingaleIntegralOn_timeChangedLevyIntegral`
* `ProbabilityTheory.nonAnticipatingDerivative`,
  `ProbabilityTheory.inner_nonAnticipatingDerivative_eq`,
  `ProbabilityTheory.integral_nonAnticipatingDerivative_mul`
* `ProbabilityTheory.nonAnticipatingDerivative_integral`,
  `ProbabilityTheory.norm_nonAnticipatingDerivative_le`,
  `ProbabilityTheory.orthogonal_decomposition_integral`,
  `ProbabilityTheory.clark_ocone_representation`
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
namespace ProbabilityTheory
section LocalizedSecondMoment
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
  {μ : Set (ℝ × ℝ) → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma abs_integral_mul_le_sqrt_mul_sqrt' {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hcs := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def] at hcs
  have hrew : (∫ ω, inner ℝ ((hf.toLp f) ω) ((hg.toLp g) ω) ∂P) = ∫ ω, f ω * g ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_sq (h : Ω → ℝ) (hh : MemLp h 2 P) : ‖hh.toLp h‖ ^ 2 = ∫ ω, h ω ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with ω hω; rw [hω, RCLike.inner_apply, conj_trivial, sq]
  have hn1 : ‖hf.toLp f‖ = Real.sqrt (∫ ω, f ω ^ 2 ∂P) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (hnorm_sq f hf))
  have hn2 : ‖hg.toLp g‖ = Real.sqrt (∫ ω, g ω ^ 2 ∂P) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (hnorm_sq g hg))
  rwa [hrew, hn1, hn2] at hcs

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma tendsto_timeChangeProdMeasure_Ioc_zero'
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {s t : ℝ} (hst : s < t) {Δ₀ : Set (ℝ × ℝ)} (hΔ₀ : MeasurableSet Δ₀) :
    Tendsto (fun n : ℕ ↦ (timeChangeProdMeasure P T lamB lamH ν
      (univ ×ˢ (Δ₀ ∩ (Ioc s (s + (t - s) / ((n + 2 : ℕ) : ℝ)) ×ˢ univ)))).toReal)
      atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun n ↦ s + (t - s) / ((n + 2 : ℕ) : ℝ)
  have hlim_r : Tendsto r atTop (𝓝 s) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h0 : Tendsto (fun n : ℕ ↦ (t - s) / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h2 := h1.const_mul (t - s); rw [mul_zero] at h2
      convert h2 using 2 with n; push_cast; ring
    simpa [r] using tendsto_const_nhds.add h0
  have hinter : (⋂ n : ℕ, ((univ : Set Ω) ×ˢ (Δ₀ ∩ (Ioc s (r n) ×ˢ univ)))) = ∅ := by
    ext ⟨ω, u, z⟩
    simp only [Set.mem_iInter, Set.mem_prod, Set.mem_univ, Set.mem_inter_iff, Set.mem_Ioc,
      true_and, and_true, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hsu : s < u
    · rcases (hlim_r.eventually (gt_mem_nhds hsu)).exists with ⟨n, hn⟩
      exact ⟨n, fun h ↦ not_lt_of_ge h.2.2 hn⟩
    · exact ⟨0, fun h ↦ hsu h.2.1⟩
  have htend_enn := tendsto_measure_iInter_atTop
    (s := fun n : ℕ ↦ ((univ : Set Ω) ×ˢ (Δ₀ ∩ (Ioc s (r n) ×ˢ univ))))
    (fun _ ↦ (MeasurableSet.univ.prod
      (hΔ₀.inter (measurableSet_Ioc.prod MeasurableSet.univ))).nullMeasurableSet)
    (fun m n hmn ↦ Set.prod_mono Subset.rfl (Set.inter_subset_inter_right _
      (Set.prod_mono (Ioc_subset_Ioc_right (by change r n ≤ r m; dsimp only [r]; gcongr))
        Subset.rfl)))
    ⟨0, (measure_lt_top (timeChangeProdMeasure P T lamB lamH ν) _).ne⟩
  rw [hinter, measure_empty] at htend_enn
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn

private lemma setIntegral_sq_eq_of_sup (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB)) (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν)) {r t : ℝ} (hrt : r < t)
    {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) (hsub : Δ ⊆ Ioc r t ×ˢ univ)
    {F : Set Ω}
    (hF : MeasurableSet[rawRandomMeasureFiltration mΩ T μ r ⊔
      timeChangeSigmaAlgebra mΩ T lamB lamH ν] F) :
    ∫ ω in F, (μ Δ ω) ^ 2 ∂P =
      (timeChangeProdMeasure P T lamB lamH ν (F ×ˢ Δ)).toReal := by
  have hFm : MeasurableSet F :=
    (sup_le ((rawRandomMeasureFiltration mΩ T μ).le r)
      (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν)) F hF
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  have hΛ_meas : Measurable (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal) :=
    (IsTimeChangedLevyMeasure.measurable_timeChangeKernel_apply (ν := ν)
      hlamB hlamH hΔ).ennreal_toReal
  have hlt_Λ : ∫⁻ ω, timeChangeKernel T lamB lamH ν ω Δ ∂P < ⊤ := by
    have hp := timeChangeProdMeasure_apply_prod P (T := T) (ν := ν) hlamB hlamH
      MeasurableSet.univ hΔ
    rw [← setLIntegral_univ, ← hp]; exact hfin_set Δ
  have hΛ_int : Integrable (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal) P := by
    refine ⟨hΛ_meas.aestronglyMeasurable, ?_⟩
    have hpt : (fun ω ↦ ‖(timeChangeKernel T lamB lamH ν ω Δ).toReal‖ₑ) =
        fun ω ↦ ENNReal.ofReal ((timeChangeKernel T lamB lamH ν ω Δ).toReal) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [HasFiniteIntegral, hpt]
    exact lt_of_le_of_lt (lintegral_mono fun _ ↦ ENNReal.ofReal_toReal_le) hlt_Λ
  have hμ_sq_int : Integrable (fun ω ↦ (μ Δ ω) ^ 2) P :=
    (hμ.memLp_two hlamB hlamH hΔ (hfin_set Δ)).integrable_sq
  have hdiff_zero : ∫ ω in F, ((μ Δ ω) ^ 2 -
      (timeChangeKernel T lamB lamH ν ω Δ).toReal) ∂P = 0 := by
    refine hμ.setIntegral_sup_eq_zero_of_cylinder hfin (hμ_sq_int.sub hΛ_int)
      (fun d B hBm hBs S hSm G hGm ↦ ?_) hF
    let E : Set Ω := ⋂ j : Fin d, (μ (B j)) ⁻¹' (S j)
    let trunc (K : ℕ) (y : ℝ) : ℝ := min (y ^ 2) (K : ℝ)
    have htrunc_meas (K : ℕ) : Measurable (trunc K) :=
      (measurable_id.pow_const 2).min measurable_const
    have htrunc_nonneg (K : ℕ) (y : ℝ) : 0 ≤ trunc K y :=
      le_min (sq_nonneg y) (Nat.cast_nonneg K)
    have htrunc_le_sq (K : ℕ) (y : ℝ) : trunc K y ≤ y ^ 2 := min_le_left _ _
    have htrunc_le_K (K : ℕ) (y : ℝ) : trunc K y ≤ (K : ℝ) := min_le_right _ _
    have htrunc_lim (y : ℝ) : Tendsto (fun K : ℕ ↦ trunc K y) atTop (𝓝 (y ^ 2)) := by
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈y ^ 2⌉₊ + 1) fun K hK ↦ ?_
      have hle : y ^ 2 ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hK)
      exact min_eq_left hle
    let Φ (K : ℕ) (ω : Ω) : ℝ :=
      ∫ y : ℝ, trunc K y ∂(IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω)
    have hΦ_meas (K : ℕ) : Measurable[timeChangeSigmaAlgebra mΩ T lamB lamH ν] (Φ K) := by
      let sk : ℕ → SimpleFunc ℝ ℝ :=
        SimpleFunc.approxOn (trunc K) (htrunc_meas K) Set.univ 0 trivial
      have hsk_meas (k : ℕ) :
          Measurable[timeChangeSigmaAlgebra mΩ T lamB lamH ν]
            (fun ω ↦ ∫ y : ℝ, sk k y ∂
              (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω)) := by
        have hrew : (fun ω ↦ ∫ y : ℝ, sk k y ∂
              (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω)) =
            fun ω ↦ ∑ r ∈ (sk k).range,
              (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω
                (sk k ⁻¹' {r})).toReal * r := by
          ext ω
          have : IsProbabilityMeasure
              (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω) :=
            IsTimeChangedLevyMeasure.isProbabilityMeasure_condLawKernel T lamB lamH ν Δ ω
          rw [SimpleFunc.integral_eq_sum _ (sk k).integrable_of_isFiniteMeasure]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Measure.real, smul_eq_mul]
        rw [hrew]
        refine Finset.measurable_sum (sk k).range fun r _ ↦ ?_
        have hset_m : MeasurableSet (sk k ⁻¹' {r}) := (sk k).measurableSet_fiber r
        exact ((Measure.measurable_coe hset_m).ennreal_toReal.comp
          (IsTimeChangedLevyMeasure.measurable_condLawKernel (T := T) (ν := ν)
            hlamB hlamH hΔ)).mul_const r
      let : MeasurableSpace Ω := timeChangeSigmaAlgebra mΩ T lamB lamH ν
      exact measurable_of_tendsto_metrizable hsk_meas (tendsto_pi_nhds.mpr fun ω ↦ by
          have : IsProbabilityMeasure (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω) :=
            IsTimeChangedLevyMeasure.isProbabilityMeasure_condLawKernel T lamB lamH ν Δ ω
          exact tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (K : ℝ))
            (fun k ↦ (sk k).aestronglyMeasurable) (integrable_const _)
            (fun k ↦ Filter.Eventually.of_forall fun y ↦ by
              have h1 := SimpleFunc.norm_approxOn_zero_le (htrunc_meas K) (Set.mem_univ 0) y k
              have h2 : ‖trunc K y‖ ≤ (K : ℝ) := by
                rw [Real.norm_eq_abs, abs_of_nonneg (htrunc_nonneg K y)]; exact htrunc_le_K K y
              linarith)
            (Filter.Eventually.of_forall fun y ↦
              SimpleFunc.tendsto_approxOn (htrunc_meas K) trivial (by simp)))
    have hΦ_nonneg (K : ℕ) (ω : Ω) : 0 ≤ Φ K ω :=
      integral_nonneg fun y ↦ htrunc_nonneg K y
    have hΦ_le_K (K : ℕ) (ω : Ω) : Φ K ω ≤ (K : ℝ) := by
      have : IsProbabilityMeasure (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω) :=
        IsTimeChangedLevyMeasure.isProbabilityMeasure_condLawKernel T lamB lamH ν Δ ω
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ htrunc_nonneg K y)
        (integrable_const (K : ℝ))
        (Filter.Eventually.of_forall fun y ↦ htrunc_le_K K y)).trans_eq ?_
      simp
    have hΦ_lim (ω : Ω) : Tendsto (fun K : ℕ ↦ Φ K ω) atTop
        (𝓝 ((timeChangeKernelB T lamB ω Δ).toReal + (timeChangeKernelH T lamH ν ω Δ).toReal)) := by
      have h_int_y2 := IsTimeChangedLevyMeasure.integrable_sq_condLawKernel
        (T := T) (lamB := lamB) (lamH := lamH) (ν := ν) Δ ω
      rw [← IsTimeChangedLevyMeasure.integral_sq_condLawKernel
        (T := T) (lamB := lamB) (lamH := lamH) (ν := ν) Δ ω]
      exact tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ y ^ 2)
        (fun K ↦ (htrunc_meas K).aestronglyMeasurable) h_int_y2
        (fun K ↦ Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (htrunc_nonneg K y)]; exact htrunc_le_sq K y)
        (Filter.Eventually.of_forall htrunc_lim)
    have hEG_null : NullMeasurableSet (E ∩ G) P := by
      let E' : Set Ω := ⋂ j : Fin d,
        ((IsTimeChangedLevyMeasure.measurable_apply hμ (hBm j) (hfin_set (B j))).mk (μ (B j))) ⁻¹'
          (S j)
      have hE'Gm : MeasurableSet (E' ∩ G) :=
        (MeasurableSet.iInter fun j ↦
          (IsTimeChangedLevyMeasure.measurable_apply hμ (hBm j) (hfin_set (B j))).measurable_mk
            (hSm j)).inter
          ((timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) G hGm)
      have hEE' : E =ᵐ[P] E' := by
        refine (ae_all_iff.mpr fun j ↦
          (IsTimeChangedLevyMeasure.measurable_apply hμ (hBm j) (hfin_set (B j))).ae_eq_mk).mono
          fun ω hω ↦ ?_
        simp only [E, E', Set.mem_iInter, Set.mem_preimage]
        exact forall_congr' fun j ↦ by rw [hω j]
      exact hE'Gm.nullMeasurableSet.congr (hEE'.symm.inter .rfl)
    have hK_eq (K : ℕ) : ∫ ω in E ∩ G, trunc K (μ Δ ω) ∂P = ∫ ω in E ∩ G, Φ K ω ∂P := by
      have happrox (M : ℕ) :
          |∫ ω in E ∩ G, (trunc K (μ Δ ω) - Φ K ω) ∂P| ≤ 2 / ((M + 1 : ℕ) : ℝ) := by
        let N : ℕ := (K + 1) * (M + 1)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        let δ : ℝ := 1 / ((M + 1 : ℕ) : ℝ)
        let c (j : Fin N) : ℝ := (j.1 : ℝ) * δ
        let Gj (j : Fin N) : Set Ω := G ∩ ((Φ K) ⁻¹' Ico (c j) (c j + δ))
        have hGj_meas (j : Fin N) :
            MeasurableSet[timeChangeSigmaAlgebra mΩ T lamB lamH ν] (Gj j) :=
          hGm.inter ((hΦ_meas K) measurableSet_Ico)
        have hGj_disj : Pairwise fun i j ↦ Disjoint (Gj i) (Gj j) := fun i j hij ↦
          Set.disjoint_left.mpr fun ω hi hj ↦ by
            have hi' := hi.2; have hj' := hj.2
            simp only [Set.mem_preimage, Set.mem_Ico, c, δ] at hi' hj'
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
            · have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              have h1 : ((i.1 + 1 : ℕ) : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) ≤
                  (j.1 : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) := by gcongr
              have h2 : ((i.1 + 1 : ℕ) : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) =
                  (i.1 : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) + 1 / ((M + 1 : ℕ) : ℝ) := by
                push_cast; ring
              linarith [hi'.2, hj'.1]
            · have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              have h1 : ((j.1 + 1 : ℕ) : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) ≤
                  (i.1 : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) := by gcongr
              have h2 : ((j.1 + 1 : ℕ) : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) =
                  (j.1 : ℝ) * (1 / ((M + 1 : ℕ) : ℝ)) + 1 / ((M + 1 : ℕ) : ℝ) := by
                push_cast; ring
              linarith [hj'.2, hi'.1]
        have hG_cover : G = ⋃ j : Fin N, Gj j := by
          ext ω
          simp only [Gj, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico,
            exists_and_left]
          refine ⟨fun hG ↦ ⟨hG, ?_⟩, fun h ↦ h.1⟩
          have h0 : 0 ≤ Φ K ω * ((M + 1 : ℕ) : ℝ) :=
            mul_nonneg (hΦ_nonneg K ω) (Nat.cast_nonneg _)
          let idx : ℕ := ⌊Φ K ω * ((M + 1 : ℕ) : ℝ)⌋₊
          have hidx_lt : idx < N := by
            have hle1 : Φ K ω * ((M + 1 : ℕ) : ℝ) ≤ (K : ℝ) * ((M + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (hΦ_le_K K ω) (Nat.cast_nonneg _)
            have hlt2 : (K : ℝ) * ((M + 1 : ℕ) : ℝ) < (N : ℝ) := by
              dsimp [N]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) M]
            exact Nat.floor_lt h0 |>.mpr (hlt2.trans_le' hle1)
          have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
          refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
          · dsimp [c, δ]; rw [mul_one_div, div_le_iff₀ hMpos]; exact Nat.floor_le h0
          · dsimp [c, δ]; rw [mul_one_div, ← add_div, lt_div_iff₀ hMpos]
            exact Nat.lt_floor_add_one (Φ K ω * ((M + 1 : ℕ) : ℝ))
        have hEG_cover : E ∩ G = ⋃ j : Fin N, E ∩ Gj j := by rw [hG_cover, Set.inter_iUnion]
        have hEG_disj : Pairwise fun i j ↦ Disjoint (E ∩ Gj i) (E ∩ Gj j) :=
          fun _ _ hij ↦ (hGj_disj hij).mono Set.inter_subset_right Set.inter_subset_right
        have hEG_null_j (j : Fin N) : NullMeasurableSet (E ∩ Gj j) P := by
          have hsub_j : E ∩ Gj j = (E ∩ G) ∩ Gj j := by
            ext ω; simp only [Gj, Set.mem_inter_iff]; tauto
          rw [hsub_j]
          exact hEG_null.inter
            ((timeChangeSigmaAlgebra_le mΩ T lamB lamH ν _ (hGj_meas j)).nullMeasurableSet)
        have hint_diff : Integrable (fun ω ↦ trunc K (μ Δ ω) - Φ K ω) P :=
          (Integrable.of_bound ((htrunc_meas K).comp_aemeasurable
            (IsTimeChangedLevyMeasure.measurable_apply hμ hΔ
              (hfin_set Δ)).aemeasurable).aestronglyMeasurable (K : ℝ)
            (Filter.Eventually.of_forall fun ω ↦ by
              dsimp only [Function.comp_def]
              rw [Real.norm_eq_abs, abs_of_nonneg (htrunc_nonneg K _)]
              exact htrunc_le_K K _)).sub
            (Integrable.of_bound ((hΦ_meas K).mono
              (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) le_rfl).aestronglyMeasurable (K : ℝ)
              (Filter.Eventually.of_forall fun ω ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg K ω)]; exact hΦ_le_K K ω))
        rw [hEG_cover,
          integral_iUnion_ae hEG_null_j (fun _ _ hij ↦ (hEG_disj hij).aedisjoint)
            hint_diff.integrableOn, tsum_fintype]
        refine Finset.abs_sum_le_sum_abs _ _ |>.trans ?_
        have hterm_j (j : Fin N) :
            |∫ ω in E ∩ Gj j, (trunc K (μ Δ ω) - Φ K ω) ∂P| ≤
              (2 / ((M + 1 : ℕ) : ℝ)) * P.real (Gj j) := by
          have hsplit_j : ∫ ω in E ∩ Gj j, (trunc K (μ Δ ω) - Φ K ω) ∂P =
              (∫ ω in E ∩ Gj j, (trunc K (μ Δ ω) - c j) ∂P) +
                (∫ ω in E ∩ Gj j, (c j - Φ K ω) ∂P) := by
            have hi_a : IntegrableOn (fun ω ↦ trunc K (μ Δ ω) - c j) (E ∩ Gj j) P :=
              (Integrable.of_bound (((htrunc_meas K).comp_aemeasurable
                (IsTimeChangedLevyMeasure.measurable_apply hμ hΔ
                  (hfin_set Δ)).aemeasurable).aestronglyMeasurable.sub
                aestronglyMeasurable_const)
                ((K : ℝ) + |c j|) (Filter.Eventually.of_forall fun ω ↦ by
                  have h1 : |trunc K (μ Δ ω)| ≤ (K : ℝ) := by
                    rw [abs_of_nonneg (htrunc_nonneg K _)]; exact htrunc_le_K K _
                  dsimp only [Function.comp_def]; rw [Pi.sub_apply, Real.norm_eq_abs]
                  linarith [abs_sub (trunc K (μ Δ ω)) (c j)])).integrableOn
            have hi_b : IntegrableOn (fun ω ↦ c j - Φ K ω) (E ∩ Gj j) P :=
              (Integrable.of_bound (measurable_const.sub ((hΦ_meas K).mono
                (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) le_rfl)).aestronglyMeasurable
                (|c j| + (K : ℝ)) (Filter.Eventually.of_forall fun ω ↦ by
                  have h1 : |Φ K ω| ≤ (K : ℝ) := by
                    rw [abs_of_nonneg (hΦ_nonneg K ω)]; exact hΦ_le_K K ω
                  rw [Pi.sub_apply, Real.norm_eq_abs]
                  linarith [abs_sub (c j) (Φ K ω)])).integrableOn
            have heq_fn : (fun ω ↦ trunc K (μ Δ ω) - Φ K ω) =
                fun ω ↦ (trunc K (μ Δ ω) - c j) + (c j - Φ K ω) := by ext ω; ring
            rw [heq_fn, integral_add hi_a hi_b]
          rcases hμ.integral_future_eq_of_cylinder hlamB hlamH hfin hrt
            (fun _ : Fin 1 ↦ Δ) (fun _ ↦ hΔ) (fun _ ↦ hsub)
            (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
            (fun u : Fin 1 → ℝ ↦ trunc K (u 0) - c j)
            (((htrunc_meas K).comp (measurable_pi_apply 0)).sub measurable_const)
            ⟨(K : ℝ) + |c j|, fun u ↦ by
              have h1 : |trunc K (u 0)| ≤ (K : ℝ) := by
                rw [abs_of_nonneg (htrunc_nonneg K (u 0))]; exact htrunc_le_K K (u 0)
              linarith [abs_sub (trunc K (u 0)) (c j)]⟩
            B hBm hBs S hSm (hGj_meas j) with ⟨Hj, hHj_meas, hHj_le, hHj_eq⟩
          have h1_le : |∫ ω in E ∩ Gj j, (trunc K (μ Δ ω) - c j) ∂P| ≤
              δ * P.real (Gj j) := by
            rw [hHj_eq]
            refine abs_integral_le_integral_abs.trans ?_
            have hGm_j : MeasurableSet (Gj j) :=
              (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) _ (hGj_meas j)
            have hHj_int : IntegrableOn (fun ω ↦ ‖Hj ω‖) (Gj j) P :=
              (Integrable.of_bound hHj_meas ((K : ℝ) + |c j|)
                (Filter.Eventually.of_forall fun ω ↦ by
                  rw [Real.norm_eq_abs]
                  refine (hHj_le ω).trans (abs_integral_le_integral_abs.trans ?_)
                  have : IsProbabilityMeasure
                      (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω) :=
                    IsTimeChangedLevyMeasure.isProbabilityMeasure_condLawKernel T lamB lamH ν Δ ω
                  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                    (integrable_const ((K : ℝ) + |c j|))
                    (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq (by simp)
                  have h1 : |trunc K (u 0)| ≤ (K : ℝ) := by
                    rw [abs_of_nonneg (htrunc_nonneg K (u 0))]; exact htrunc_le_K K (u 0)
                  linarith [abs_sub (trunc K (u 0)) (c j)])).norm.integrableOn
            refine (setIntegral_mono_on hHj_int (integrableOn_const (C := δ) (hs := by simp))
              hGm_j fun ω hω ↦ ?_).trans_eq ?_
            · have hle1 := hHj_le ω
              have hmp : (∫ u : Fin 1 → ℝ, (trunc K (u 0) - c j) ∂
                  (Measure.pi fun _ : Fin 1 ↦
                    IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω)) =
                  Φ K ω - c j := by
                have : IsProbabilityMeasure
                    (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω) :=
                  IsTimeChangedLevyMeasure.isProbabilityMeasure_condLawKernel T lamB lamH ν Δ ω
                have mp0 := MeasureTheory.measurePreserving_funUnique
                  (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω) (Fin 1)
                have hmp0 := (mp0.integral_comp' (fun y : ℝ ↦ trunc K y - c j)).symm
                simp only [MeasurableEquiv.funUnique, MeasurableEquiv.piUnique,
                  MeasurableEquiv.coe_mk, Equiv.piUnique_apply] at hmp0
                have htr_i : Integrable (trunc K)
                    (IsTimeChangedLevyMeasure.condLawKernel T lamB lamH ν Δ ω) :=
                  Integrable.of_bound (htrunc_meas K).aestronglyMeasurable (K : ℝ)
                    (Filter.Eventually.of_forall fun y ↦ by
                      rw [Real.norm_eq_abs, abs_of_nonneg (htrunc_nonneg K y)]
                      exact htrunc_le_K K y)
                exact hmp0.symm.trans (by rw [integral_sub htr_i (integrable_const _)]; simp [Φ])
              have hωIco : c j ≤ Φ K ω ∧ Φ K ω < c j + δ := hω.2
              rw [hmp, abs_of_nonneg (sub_nonneg.mpr hωIco.1)] at hle1
              exact hle1.trans (by linarith [hωIco.2])
            · rw [setIntegral_const, smul_eq_mul, mul_comm]
          have h2_le : |∫ ω in E ∩ Gj j, (c j - Φ K ω) ∂P| ≤ δ * P.real (Gj j) := by
            refine abs_integral_le_integral_abs.trans ?_
            have hGm_j : MeasurableSet (Gj j) :=
              (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) _ (hGj_meas j)
            have hi_lhs : IntegrableOn (fun ω ↦ ‖c j - Φ K ω‖) (E ∩ Gj j) P :=
              (Integrable.of_bound (measurable_const.sub ((hΦ_meas K).mono
                (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) le_rfl)).aestronglyMeasurable
                (|c j| + (K : ℝ)) (Filter.Eventually.of_forall fun ω ↦ by
                  have h1 : |Φ K ω| ≤ (K : ℝ) := by
                    rw [abs_of_nonneg (hΦ_nonneg K ω)]; exact hΦ_le_K K ω
                  rw [Pi.sub_apply, Real.norm_eq_abs]
                  linarith [abs_sub (c j) (Φ K ω)])).norm.integrableOn
            have hstep1 : ∫ ω in E ∩ Gj j, ‖c j - Φ K ω‖ ∂P ≤ ∫ ω in E ∩ Gj j, δ ∂P := by
              refine integral_mono_ae hi_lhs (integrableOn_const (C := δ) (hs := by simp)) ?_
              have hmem_ae : ∀ᵐ ω ∂(P.restrict (E ∩ Gj j)), ω ∈ Gj j :=
                (ae_restrict_mem hGm_j).filter_mono
                  (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl))
              refine hmem_ae.mono fun ω hω ↦ ?_
              have hωIco : c j ≤ Φ K ω ∧ Φ K ω < c j + δ := hω.2
              dsimp only
              rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hωIco.1)]
              linarith [hωIco.2]
            have hstep2 : ∫ ω in E ∩ Gj j, δ ∂P ≤ ∫ ω in Gj j, δ ∂P :=
              setIntegral_mono_set (integrableOn_const (C := δ) (hs := by simp))
                (Filter.Eventually.of_forall fun _ ↦ by dsimp [δ]; positivity)
                (ae_of_all _ fun _ h ↦ Set.inter_subset_right h)
            exact (hstep1.trans hstep2).trans_eq
              (by rw [setIntegral_const, smul_eq_mul, mul_comm])
          have htri : |∫ ω in E ∩ Gj j, (trunc K (μ Δ ω) - Φ K ω) ∂P| ≤
              |∫ ω in E ∩ Gj j, (trunc K (μ Δ ω) - c j) ∂P| +
                |∫ ω in E ∩ Gj j, (c j - Φ K ω) ∂P| := by
            rw [hsplit_j]; exact abs_add_le _ _
          have h2δ : δ + δ = 2 / ((M + 1 : ℕ) : ℝ) := by dsimp [δ]; ring
          calc |∫ ω in E ∩ Gj j, (trunc K (μ Δ ω) - Φ K ω) ∂P|
              ≤ δ * P.real (Gj j) + δ * P.real (Gj j) := htri.trans (add_le_add h1_le h2_le)
            _ = (2 / ((M + 1 : ℕ) : ℝ)) * P.real (Gj j) := by rw [← add_mul, h2δ]
        refine (Finset.sum_le_sum fun j _ ↦ hterm_j j).trans ?_
        rw [← Finset.mul_sum]
        have hP_union : P (⋃ j : Fin N, Gj j) = ∑' j : Fin N, P (Gj j) :=
          measure_iUnion hGj_disj
            (fun j ↦ timeChangeSigmaAlgebra_le mΩ T lamB lamH ν _ (hGj_meas j))
        have hsum_P : ∑ j : Fin N, P.real (Gj j) = P.real G := by
          simp only [Measure.real]
          rw [hG_cover, hP_union, tsum_fintype,
            ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P (Gj j))]
        rw [hsum_P]
        have hPG : P.real G ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by simpa using measure_mono (μ := P) (subset_univ G))
        exact mul_le_of_le_one_right (by positivity) hPG
      have hlim_M : Tendsto (fun M : ℕ ↦ (2 : ℝ) / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          push_cast; exact tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [div_eq_mul_inv] using h1.const_mul 2
      have hzero_diff : |∫ ω in E ∩ G, (trunc K (μ Δ ω) - Φ K ω) ∂P| = 0 := by
        have hnonneg : 0 ≤ |∫ ω in E ∩ G, (trunc K (μ Δ ω) - Φ K ω) ∂P| := abs_nonneg _
        have hle := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_M
          (fun M ↦ (abs_of_nonneg hnonneg).trans_le (happrox M))
        exact abs_nonpos_iff.mp hle
      have hsub_eq0 : ∫ ω in E ∩ G, (trunc K (μ Δ ω) - Φ K ω) ∂P = 0 :=
        abs_eq_zero.mp hzero_diff
      have hi_tr : IntegrableOn (fun ω ↦ trunc K (μ Δ ω)) (E ∩ G) P :=
        (Integrable.of_bound ((htrunc_meas K).comp_aemeasurable
          (IsTimeChangedLevyMeasure.measurable_apply hμ hΔ
            (hfin_set Δ)).aemeasurable).aestronglyMeasurable (K : ℝ)
          (Filter.Eventually.of_forall fun ω ↦ by
            dsimp only [Function.comp_def]
            rw [Real.norm_eq_abs, abs_of_nonneg (htrunc_nonneg K _)]
            exact htrunc_le_K K _)).integrableOn
      have hi_Φ : IntegrableOn (Φ K) (E ∩ G) P :=
        (Integrable.of_bound ((hΦ_meas K).mono
          (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) le_rfl).aestronglyMeasurable (K : ℝ)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg K ω)]; exact hΦ_le_K K ω)).integrableOn
      change ∫ ω in E ∩ G, (trunc K (μ Δ ω) - Φ K ω) ∂P = 0 at hsub_eq0
      rw [integral_sub hi_tr hi_Φ, sub_eq_zero] at hsub_eq0
      exact hsub_eq0
    have hLHS_lim : Tendsto (fun K : ℕ ↦ ∫ ω in E ∩ G, trunc K (μ Δ ω) ∂P) atTop
        (𝓝 (∫ ω in E ∩ G, (μ Δ ω) ^ 2 ∂P)) := by
      have hμ_meas := IsTimeChangedLevyMeasure.measurable_apply hμ hΔ (hfin_set Δ)
      exact tendsto_integral_of_dominated_convergence (fun ω ↦ (μ Δ ω) ^ 2)
        (fun K ↦ ((htrunc_meas K).comp_aemeasurable
          hμ_meas.aemeasurable).aestronglyMeasurable.restrict)
        hμ_sq_int.integrableOn
        (fun K ↦ Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (htrunc_nonneg K _)]
          exact htrunc_le_sq K _)
        (Filter.Eventually.of_forall fun ω ↦ htrunc_lim (μ Δ ω))
    have hae_add_Λ : ∀ᵐ ω ∂P,
        (timeChangeKernelB T lamB ω Δ).toReal + (timeChangeKernelH T lamH ν ω Δ).toReal =
          (timeChangeKernel T lamB lamH ν ω Δ).toReal := by
      have hae_lt_all : ∀ᵐ ω ∂P, timeChangeKernel T lamB lamH ν ω Δ < ⊤ :=
        ae_lt_top (IsTimeChangedLevyMeasure.measurable_timeChangeKernel_apply (ν := ν)
          hlamB hlamH hΔ) hlt_Λ.ne
      refine hae_lt_all.mono fun ω hω ↦ ?_
      have hB_ω : Measurable (fun t ↦ lamB t ω) :=
        hlamB.comp (measurable_id.prodMk measurable_const)
      have hH_ω : Measurable (fun t ↦ lamH t ω) :=
        hlamH.comp (measurable_id.prodMk measurable_const)
      rw [timeChangeKernel_eq_add (ν := ν) hB_ω hH_ω] at hω ⊢
      exact (ENNReal.toReal_add (lt_of_le_of_lt le_self_add hω).ne
        (lt_of_le_of_lt le_add_self hω).ne).symm
    have hRHS_lim : Tendsto (fun K : ℕ ↦ ∫ ω in E ∩ G, Φ K ω ∂P) atTop
        (𝓝 (∫ ω in E ∩ G, (timeChangeKernel T lamB lamH ν ω Δ).toReal ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal)
        (fun K ↦ ((hΦ_meas K).mono
          (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) le_rfl).aestronglyMeasurable.restrict)
        hΛ_int.integrableOn
        (fun K ↦ ae_restrict_of_ae (hae_add_Λ.mono fun ω hω ↦ ?_))
        (ae_restrict_of_ae (hae_add_Λ.mono fun ω hω ↦ hω ▸ hΦ_lim ω))
      rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg K ω), ← hω]
      have h_int_y2 := IsTimeChangedLevyMeasure.integrable_sq_condLawKernel
        (T := T) (lamB := lamB) (lamH := lamH) (ν := ν) Δ ω
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ htrunc_nonneg K y)
        h_int_y2 (Filter.Eventually.of_forall fun y ↦ htrunc_le_sq K y)).trans_eq ?_
      exact IsTimeChangedLevyMeasure.integral_sq_condLawKernel
        (T := T) (lamB := lamB) (lamH := lamH) (ν := ν) Δ ω
    simp_rw [hK_eq] at hLHS_lim
    change ∫ ω in E ∩ G, ((μ Δ ω) ^ 2 - (timeChangeKernel T lamB lamH ν ω Δ).toReal) ∂P = 0
    rw [integral_sub hμ_sq_int.integrableOn hΛ_int.integrableOn, sub_eq_zero]
    exact tendsto_nhds_unique hLHS_lim hRHS_lim
  rw [integral_sub hμ_sq_int.integrableOn hΛ_int.integrableOn, sub_eq_zero] at hdiff_zero
  have hae_lt : ∀ᵐ ω ∂(P.restrict F), timeChangeKernel T lamB lamH ν ω Δ < ⊤ :=
    ae_restrict_of_ae
      (ae_lt_top (IsTimeChangedLevyMeasure.measurable_timeChangeKernel_apply (ν := ν)
        hlamB hlamH hΔ) hlt_Λ.ne)
  rw [hdiff_zero,
    integral_toReal (IsTimeChangedLevyMeasure.measurable_timeChangeKernel_apply (ν := ν)
      hlamB hlamH hΔ).aemeasurable.restrict hae_lt,
    timeChangeProdMeasure_apply_prod P (T := T) (ν := ν) hlamB hlamH hFm hΔ]

/-- Localized second-moment identity `∫ ω in F, μ Δ ω ^ 2 ∂P = (P ⊗ Λ)(F ×ˢ Δ).toReal`
for any Borel set `Δ ⊆ (s, t] × ℝ` (`s < t`) and any event `F` measurable with respect to
`𝒢_s = initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ s`. -/
public theorem IsTimeChangedLevyMeasure.setIntegral_sq_Ioc_eq
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {s t : ℝ} (hst : s < t) {Δ : Set (ℝ × ℝ)}
    (hΔ : MeasurableSet Δ) (hsub : Δ ⊆ Ioc s t ×ˢ univ)
    {F : Set Ω}
    (hF : MeasurableSet[initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ s] F) :
    ∫ ω in F, (μ Δ ω) ^ 2 ∂P =
      (timeChangeProdMeasure P T lamB lamH ν (F ×ˢ Δ)).toReal := by
  have hFm : MeasurableSet F :=
    (initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ).le s F hF
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  let r : ℕ → ℝ := fun n ↦ s + (t - s) / ((n + 2 : ℕ) : ℝ)
  have hsr (n : ℕ) : s < r n := lt_add_of_pos_right s (by positivity)
  have hrt (n : ℕ) : r n < t := by
    dsimp [r]
    have h2 : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by norm_cast; omega
    have : (t - s) / ((n + 2 : ℕ) : ℝ) < t - s := div_lt_self (sub_pos.mpr hst) h2
    linarith
  let A (n : ℕ) : Set (ℝ × ℝ) := Δ ∩ (Ioc s (r n) ×ˢ univ)
  let B (n : ℕ) : Set (ℝ × ℝ) := Δ ∩ (Ioc (r n) t ×ˢ univ)
  have hAm (n : ℕ) : MeasurableSet (A n) := hΔ.inter (measurableSet_Ioc.prod MeasurableSet.univ)
  have hBm (n : ℕ) : MeasurableSet (B n) := hΔ.inter (measurableSet_Ioc.prod MeasurableSet.univ)
  have hunion (n : ℕ) : Δ = A n ∪ B n := by
    ext ⟨u, z⟩
    simp only [A, B, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true,
      Set.mem_union]
    exact ⟨fun h ↦ if hur : u ≤ r n then Or.inl ⟨h, (hsub h).1.1, hur⟩
      else Or.inr ⟨h, lt_of_not_ge hur, (hsub h).1.2⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hdisj (n : ℕ) : Disjoint (A n) (B n) := by
    rw [Set.disjoint_left]; intro ⟨u, z⟩ h1 h2; exact not_lt_of_ge h1.2.1.2 h2.2.1.1
  have hF_sup (n : ℕ) : MeasurableSet[rawRandomMeasureFiltration mΩ T μ (r n) ⊔
      timeChangeSigmaAlgebra mΩ T lamB lamH ν] F := by
    rw [initiallyEnlargedMeasureFiltration_def, Filtration.rightContJoin₂_apply,
      Filtration.rightCont_eq] at hF
    exact (iInf₂_le (r n) (hsr n) : _ ≤ (rawRandomMeasureFiltration mΩ T μ).join₂
      (timeChangeConstFiltration mΩ T lamB lamH ν) (r n)) F hF
  have hA_mem (n : ℕ) := hμ.memLp_two hlamB hlamH (hAm n) (hfin_set _)
  have hB_mem (n : ℕ) := hμ.memLp_two hlamB hlamH (hBm n) (hfin_set _)
  have hsplit (n : ℕ) : ∫ ω in F, (μ Δ ω) ^ 2 ∂P = (∫ ω in F, (μ (A n) ω) ^ 2 ∂P) +
      2 * (∫ ω in F, μ (A n) ω * μ (B n) ω ∂P) +
      (timeChangeProdMeasure P T lamB lamH ν (F ×ˢ B n)).toReal := by
    have hadd := hμ.ae_add_of_disjoint (hAm n) (hBm n) (hdisj n) (hfin_set _) (hfin_set _)
    rw [← hunion n] at hadd
    have hrew : ∫ ω in F, (μ Δ ω) ^ 2 ∂P =
        ∫ ω in F, ((μ (A n) ω) ^ 2 + 2 * (μ (A n) ω * μ (B n) ω) + (μ (B n) ω) ^ 2) ∂P :=
      setIntegral_congr_ae hFm (hadd.mono fun ω hω _ ↦ by rw [hω]; ring)
    have hi1 : IntegrableOn (fun ω ↦ (μ (A n) ω) ^ 2) F P := (hA_mem n).integrable_sq.integrableOn
    have hi2 : IntegrableOn (fun ω ↦ 2 * (μ (A n) ω * μ (B n) ω)) F P :=
      ((hA_mem n).integrable_mul (hB_mem n)).const_mul 2 |>.integrableOn
    have hi3 : IntegrableOn (fun ω ↦ (μ (B n) ω) ^ 2) F P := (hB_mem n).integrable_sq.integrableOn
    have hi12 : IntegrableOn (fun ω ↦ (μ (A n) ω) ^ 2 + 2 * (μ (A n) ω * μ (B n) ω)) F P :=
      ((hA_mem n).integrable_sq.add
        (((hA_mem n).integrable_mul (hB_mem n)).const_mul 2)).integrableOn
    rw [hrew, integral_add (f := fun ω ↦ (μ (A n) ω) ^ 2 + 2 * (μ (A n) ω * μ (B n) ω))
        (g := fun ω ↦ (μ (B n) ω) ^ 2) hi12 hi3,
      integral_add (f := fun ω ↦ (μ (A n) ω) ^ 2)
        (g := fun ω ↦ 2 * (μ (A n) ω * μ (B n) ω)) hi1 hi2,
      integral_const_mul,
      setIntegral_sq_eq_of_sup hμ hlamB hlamH hfin (hrt n) (hBm n)
        Set.inter_subset_right (hF_sup n)]
  have hA_tend : Tendsto (fun n : ℕ ↦ (timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A n)).toReal)
      atTop (𝓝 0) := tendsto_timeChangeProdMeasure_Ioc_zero' hfin hst hΔ
  have hterm1 : Tendsto (fun n : ℕ ↦ ∫ ω in F, (μ (A n) ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA_tend
      (fun n ↦ setIntegral_nonneg hFm fun _ _ ↦ sq_nonneg _) (fun n ↦ ?_)
    exact (setIntegral_le_integral (hA_mem n).integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq
      (hμ.integral_sq_eq hlamB hlamH (hAm n) (hfin_set _))
  have hterm2 : Tendsto (fun n : ℕ ↦ 2 * ∫ ω in F, μ (A n) ω * μ (B n) ω ∂P) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun n : ℕ ↦
        2 * (Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A n)).toReal) *
          Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ)).toReal))) atTop (𝓝 0) := by
      have hsqA : Tendsto (fun n : ℕ ↦
          Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A n)).toReal))
          atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hA_tend
      simpa [zero_mul] using
        (hsqA.mul_const
          (Real.sqrt ((timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ)).toReal))).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← integral_indicator hFm]
    have hcongr : (fun ω ↦ F.indicator (fun ω' ↦ μ (A n) ω' * μ (B n) ω') ω) =
        fun ω ↦ F.indicator (μ (A n)) ω * μ (B n) ω := by ext ω; by_cases hω : ω ∈ F <;> simp [hω]
    rw [hcongr]
    refine (abs_integral_mul_le_sqrt_mul_sqrt' ((hA_mem n).indicator hFm.nullMeasurableSet)
      (hB_mem n)).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · refine Real.sqrt_le_sqrt ?_
      have hle_pt : ∀ ω, (F.indicator (μ (A n)) ω) ^ 2 ≤ (μ (A n) ω) ^ 2 := fun ω ↦ by
        by_cases hω : ω ∈ F <;> simp [hω, sq_nonneg]
      exact (integral_mono (((hA_mem n).indicator hFm.nullMeasurableSet).integrable_sq)
        (hA_mem n).integrable_sq hle_pt).trans_eq
        (hμ.integral_sq_eq hlamB hlamH (hAm n) (hfin_set _))
    · refine Real.sqrt_le_sqrt ?_
      rw [hμ.integral_sq_eq hlamB hlamH (hBm n) (hfin_set _)]
      exact ENNReal.toReal_mono (hfin_set Δ).ne
        (measure_mono (Set.prod_mono Subset.rfl Set.inter_subset_left))
  have hterm3 : Tendsto (fun n : ℕ ↦
      (timeChangeProdMeasure P T lamB lamH ν (F ×ˢ B n)).toReal) atTop
      (𝓝 ((timeChangeProdMeasure P T lamB lamH ν (F ×ˢ Δ)).toReal)) := by
    have hdiff_le (n : ℕ) :
        |(timeChangeProdMeasure P T lamB lamH ν (F ×ˢ Δ)).toReal -
          (timeChangeProdMeasure P T lamB lamH ν (F ×ˢ B n)).toReal| ≤
          (timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ A n)).toReal := by
      have hsub_le : F ×ˢ B n ⊆ F ×ˢ Δ := Set.prod_mono Subset.rfl Set.inter_subset_left
      have hfin_FΔ : timeChangeProdMeasure P T lamB lamH ν (F ×ˢ Δ) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (Set.prod_mono (subset_univ F) Subset.rfl))
          (hfin_set Δ)).ne
      have hfin_FB : timeChangeProdMeasure P T lamB lamH ν (F ×ˢ B n) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono hsub_le) (Ne.lt_top hfin_FΔ)).ne
      have hnonneg : 0 ≤ (timeChangeProdMeasure P T lamB lamH ν (F ×ˢ Δ)).toReal -
          (timeChangeProdMeasure P T lamB lamH ν (F ×ˢ B n)).toReal :=
        sub_nonneg.mpr (ENNReal.toReal_mono hfin_FΔ (measure_mono hsub_le))
      rw [abs_of_nonneg hnonneg, ← ENNReal.toReal_sub_of_le (measure_mono hsub_le) hfin_FΔ,
        ← measure_sdiff hsub_le (hFm.prod (hBm n)).nullMeasurableSet hfin_FB]
      refine ENNReal.toReal_mono (hfin_set (A n)).ne (measure_mono fun p hp ↦ ?_)
      have hp_un : p.2 ∈ A n ∪ B n := hunion n ▸ hp.1.2
      exact ⟨trivial, hp_un.resolve_right fun hB ↦ hp.2 ⟨hp.1.1, hB⟩⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA_tend
      (fun _ ↦ norm_nonneg _) fun n ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact hdiff_le n
  have hsum_lim := (hterm1.add hterm2).add hterm3
  simp only [zero_add, ← hsplit] at hsum_lim
  exact tendsto_nhds_unique tendsto_const_nhds hsum_lim
end LocalizedSecondMoment
/-! ### 2. BLT Stochastic Integral on `predictableL2Submodule` -/
section BLTStochasticIntegral
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
  {μ : Set (ℝ × ℝ) → Ω → ℝ}
omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma mu_empty_ae_zero
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν)) :
    μ ∅ =ᵐ[P] 0 := by
  have hfin0 : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ (∅ : Set (ℝ × ℝ))) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  have hadd := hμ.ae_add_of_disjoint MeasurableSet.empty MeasurableSet.empty
    (Set.disjoint_empty (∅ : Set (ℝ × ℝ))) hfin0 hfin0
  rw [union_empty] at hadd
  refine hadd.mono fun ω hω ↦ ?_
  have h0 : μ ∅ ω = μ ∅ ω + μ ∅ ω := hω
  change μ ∅ ω = 0; linarith

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma mu_Ioc_split_time
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) {A : Set ℝ} (hA : MeasurableSet A) :
    μ (Ioc a b ×ˢ A) =ᵐ[P] fun ω ↦ μ (Ioc a c ×ˢ A) ω + μ (Ioc c b ×ˢ A) ω := by
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  have hunion : Ioc a b ×ˢ A = (Ioc a c ×ˢ A) ∪ (Ioc c b ×ˢ A) := by
    rw [← Set.union_prod, Ioc_union_Ioc_eq_Ioc hac hcb]
  have hdisj : Disjoint (Ioc a c ×ˢ A) (Ioc c b ×ˢ A) := by
    rw [Set.disjoint_left]; intro ⟨u, _⟩ h1 h2; exact not_lt_of_ge h1.1.2 h2.1.1
  rw [hunion]
  exact hμ.ae_add_of_disjoint (measurableSet_Ioc.prod hA) (measurableSet_Ioc.prod hA) hdisj
    (hfin_set _) (hfin_set _)

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma mu_Ioc_split_mark
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {a b : ℝ} {A₁ A₂ : Set ℝ} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) :
    μ (Ioc a b ×ˢ A₁) =ᵐ[P]
      fun ω ↦ μ (Ioc a b ×ˢ (A₁ ∩ A₂)) ω + μ (Ioc a b ×ˢ (A₁ \ A₂)) ω := by
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  have hunion : Ioc a b ×ˢ A₁ = (Ioc a b ×ˢ (A₁ ∩ A₂)) ∪ (Ioc a b ×ˢ (A₁ \ A₂)) := by
    rw [← Set.prod_union, inter_union_sdiff]
  have hdisj : Disjoint (Ioc a b ×ˢ (A₁ ∩ A₂)) (Ioc a b ×ˢ (A₁ \ A₂)) := by
    rw [Set.disjoint_left]; intro ⟨_, z⟩ h1 h2; exact h2.2.2 h1.2.2
  rw [hunion]
  exact hμ.ae_add_of_disjoint (measurableSet_Ioc.prod (hA₁.inter hA₂))
    (measurableSet_Ioc.prod (hA₁.diff hA₂)) hdisj (hfin_set _) (hfin_set _)

private lemma integral_mul_Ioc_eq_zero_of_memLp
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    {s t : ℝ} (hst : s < t) {A : Set ℝ} (hA : MeasurableSet A)
    {η : Ω → ℝ}
    (hη_meas : Measurable[initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ s] η)
    (hη_mem : MemLp η 2 P) :
    ∫ ω, η ω * μ (Ioc s t ×ˢ A) ω ∂P = 0 := by
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  have hμ_mem : MemLp (μ (Ioc s t ×ˢ A)) 2 P :=
    hμ.memLp_two hlamB hlamH (measurableSet_Ioc.prod hA) (hfin_set _)
  let trunc (K : ℕ) (ω : Ω) : ℝ := max (-(K : ℝ)) (min (K : ℝ) (η ω))
  have htrunc_meas (K : ℕ) :
      Measurable[initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ s] (trunc K) :=
    measurable_const.max (measurable_const.min hη_meas)
  have htrunc_bdd (K : ℕ) : ∃ C : ℝ, ∀ ω, |trunc K ω| ≤ C :=
    ⟨(K : ℝ), fun ω ↦ abs_le.mpr ⟨le_max_left _ _,
      max_le (by linarith [Nat.cast_nonneg (α := ℝ) K]) (min_le_left _ _)⟩⟩
  have htrunc_le (K : ℕ) (ω : Ω) : |trunc K ω| ≤ |η ω| := abs_le.mpr
    ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (η ω)]) (neg_abs_le (η ω))),
      max_le (by linarith [abs_nonneg (η ω)]) ((min_le_right _ _).trans (le_abs_self (η ω)))⟩
  have htrunc_lim (ω : Ω) : Tendsto (fun K : ℕ ↦ trunc K ω) atTop (𝓝 (η ω)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈|η ω|⌉₊ + 1) fun K hK ↦ ?_
    have hK_ge : |η ω| ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le hK)
    rw [abs_le] at hK_ge; dsimp [trunc]; rw [min_eq_right hK_ge.2, max_eq_right hK_ge.1]
  have hlim : Tendsto (fun K : ℕ ↦ ∫ ω, trunc K ω * μ (Ioc s t ×ˢ A) ω ∂P) atTop
      (𝓝 (∫ ω, η ω * μ (Ioc s t ×ˢ A) ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |η ω| * |μ (Ioc s t ×ˢ A) ω|)
      (fun K ↦ ((htrunc_meas K).mono
        ((initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ).le s)
        le_rfl).aestronglyMeasurable.mul hμ_mem.aestronglyMeasurable)
      (hη_mem.norm.integrable_mul hμ_mem.norm)
      (fun K ↦ Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun ω ↦ (htrunc_lim ω).mul_const _)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (htrunc_le K ω) (abs_nonneg _)
  have hzero : ∀ K : ℕ, ∫ ω, trunc K ω * μ (Ioc s t ×ˢ A) ω ∂P = 0 := fun K ↦
    hμ.integral_mul_Ioc_eq_zero hlamB hlamH hfin hst hA (htrunc_meas K) (htrunc_bdd K)
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

private structure ElemRect {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) where
  (a b : ℝ) (F : Set Ω) (A : Set ℝ)
  (ha0 : 0 ≤ a) (hab : a < b) (hbT : b ≤ T)
  (hF : MeasurableSet[ℱ a] F) (hA : MeasurableSet A)
  (hfin : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ (Ioc a b ×ˢ A)) < ⊤)

private def ElemRect.set (R : ElemRect P ℱ T lamB lamH ν) : Set (Ω × (ℝ × ℝ)) :=
  R.F ×ˢ (Ioc R.a R.b ×ˢ R.A)

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma ElemRect.hFm (R : ElemRect P ℱ T lamB lamH ν) : MeasurableSet R.F :=
  (ℱ.le R.a) R.F R.hF

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma ElemRect.elementaryPredictableSet (R : ElemRect P ℱ T lamB lamH ν) :
    elementaryPredictableSet P ℱ T lamB lamH ν R.set :=
  ⟨R.a, R.b, R.F, R.A, R.ha0, R.hab, R.hbT, R.hF, R.hA, R.hfin, rfl⟩

private noncomputable def ElemRect.indLp (R : ElemRect P ℱ T lamB lamH ν) :
    Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν) :=
  (memLp_indicator_const 2 (R.hFm.prod (measurableSet_Ioc.prod R.hA)).nullMeasurableSet (1 : ℝ)
    (Or.inr (lt_of_le_of_lt (measure_mono (Set.prod_mono (subset_univ _) Subset.rfl))
      R.hfin).ne)).toLp (R.set.indicator (fun _ ↦ (1 : ℝ)))

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma ElemRect.indLp_ae (R : ElemRect P ℱ T lamB lamH ν) :
    (R.indLp : Ω × (ℝ × ℝ) → ℝ) =ᵐ[timeChangeProdMeasure P T lamB lamH ν]
      R.set.indicator (fun _ ↦ (1 : ℝ)) :=
  MemLp.coeFn_toLp _

private noncomputable def ElemRect.intLp
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (R : ElemRect P ℱ T lamB lamH ν) : Lp ℝ 2 P :=
  ((hμ.memLp_two hlamB hlamH (measurableSet_Ioc.prod R.hA) R.hfin).indicator
    R.hFm.nullMeasurableSet).toLp (R.F.indicator (μ (Ioc R.a R.b ×ˢ R.A)))

private lemma ElemRect.intLp_ae
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (R : ElemRect P ℱ T lamB lamH ν) :
    (R.intLp hμ hlamB hlamH : Ω → ℝ) =ᵐ[P] R.F.indicator (μ (Ioc R.a R.b ×ˢ R.A)) :=
  MemLp.coeFn_toLp _

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma ElemRect.inner_indLp
    (R₁ R₂ : ElemRect P ℱ T lamB lamH ν) :
    ⟪R₁.indLp, R₂.indLp⟫_ℝ =
      (timeChangeProdMeasure P T lamB lamH ν (R₁.set ∩ R₂.set)).toReal := by
  rw [L2.inner_def]
  have hcongr : (fun p ↦ inner ℝ (R₁.indLp p) (R₂.indLp p))
      =ᵐ[timeChangeProdMeasure P T lamB lamH ν]
      (R₁.set ∩ R₂.set).indicator 1 := by
    filter_upwards [R₁.indLp_ae, R₂.indLp_ae] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial]
    by_cases hp : p ∈ R₁.set ∩ R₂.set
    · simp [hp, hp.1, hp.2]
    · simp only [Set.mem_inter_iff, not_and_or] at hp; rcases hp with hp | hp <;> simp [hp]
  rw [integral_congr_ae hcongr]; dsimp only [ElemRect.set]
  rw [integral_indicator_one ((R₁.hFm.prod (measurableSet_Ioc.prod R₁.hA)).inter
    (R₂.hFm.prod (measurableSet_Ioc.prod R₂.hA)))]
  rfl

private lemma ElemRect.inner_intLp_of_le
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    (hℱ : ∀ t ∈ Icc 0 T, ℱ t ≤ initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ t)
    (R₁ R₂ : ElemRect P ℱ T lamB lamH ν) (ha : R₁.a ≤ R₂.a) :
    ⟪R₁.intLp hμ hlamB hlamH, R₂.intLp hμ hlamB hlamH⟫_ℝ = ⟪R₁.indLp, R₂.indLp⟫_ℝ := by
  let 𝒢 := initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ
  have hfin_set (E : Set (ℝ × ℝ)) : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ E) < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
  have hF₁_𝒢 : MeasurableSet[𝒢 R₁.a] R₁.F :=
    hℱ R₁.a ⟨R₁.ha0, R₁.hab.le.trans R₁.hbT⟩ R₁.F R₁.hF
  have hF₂_𝒢 : MeasurableSet[𝒢 R₂.a] R₂.F :=
    hℱ R₂.a ⟨R₂.ha0, R₂.hab.le.trans R₂.hbT⟩ R₂.F R₂.hF
  have hF₁₂_𝒢 : MeasurableSet[𝒢 R₂.a] (R₁.F ∩ R₂.F) :=
    (𝒢.mono ha R₁.F hF₁_𝒢).inter hF₂_𝒢
  have h_lhs : ⟪R₁.intLp hμ hlamB hlamH, R₂.intLp hμ hlamB hlamH⟫_ℝ =
      ∫ ω, ((R₁.F ∩ R₂.F).indicator (μ (Ioc R₁.a R₁.b ×ˢ R₁.A)) ω) *
        μ (Ioc R₂.a R₂.b ×ˢ R₂.A) ω ∂P := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [R₁.intLp_ae hμ hlamB hlamH, R₂.intLp_ae hμ hlamB hlamH] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    by_cases h1ω : ω ∈ R₁.F <;> by_cases h2ω : ω ∈ R₂.F <;> simp [h1ω, h2ω]
  rw [h_lhs, R₁.inner_indLp R₂]
  by_cases hb : R₁.b ≤ R₂.a
  · have hinter_empty : R₁.set ∩ R₂.set = ∅ := by
      ext ⟨ω, u, z⟩
      simp only [ElemRect.set, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, ⟨_, hub⟩, _⟩, ⟨_, ⟨hau, _⟩, _⟩⟩; linarith
    rw [hinter_empty, measure_empty, ENNReal.toReal_zero]
    have hμ₁_meas : Measurable[𝒢 R₂.a] (μ (Ioc R₁.a R₁.b ×ˢ R₁.A)) := by
      have hraw := hμ.measurable_of_subset_Icc (measurableSet_Ioc.prod R₁.hA)
        (Set.prod_mono (fun _ hx ↦ show _ ∈ Icc 0 R₂.a from ⟨R₁.ha0.trans hx.1.le, hx.2.trans hb⟩)
          (subset_univ _)) R₁.hfin
      have hle : rawRandomMeasureFiltration mΩ T μ R₂.a ≤ 𝒢 R₂.a := by
        dsimp [𝒢]; rw [initiallyEnlargedMeasureFiltration_def, Filtration.rightContJoin₂_apply]
        exact (le_sup_left : rawRandomMeasureFiltration mΩ T μ R₂.a ≤
          (rawRandomMeasureFiltration mΩ T μ).join₂
            (timeChangeConstFiltration mΩ T lamB lamH ν) R₂.a).trans
          (((rawRandomMeasureFiltration mΩ T μ).join₂
            (timeChangeConstFiltration mΩ T lamB lamH ν)).le_rightCont R₂.a)
      exact hraw.mono hle le_rfl
    have hη_meas : Measurable[𝒢 R₂.a] ((R₁.F ∩ R₂.F).indicator (μ (Ioc R₁.a R₁.b ×ˢ R₁.A))) :=
      hμ₁_meas.indicator hF₁₂_𝒢
    have hη_mem : MemLp ((R₁.F ∩ R₂.F).indicator (μ (Ioc R₁.a R₁.b ×ˢ R₁.A))) 2 P :=
      (hμ.memLp_two hlamB hlamH (measurableSet_Ioc.prod R₁.hA) R₁.hfin).indicator
        (R₁.hFm.inter R₂.hFm).nullMeasurableSet
    exact integral_mul_Ioc_eq_zero_of_memLp hμ hlamB hlamH hfin R₂.hab R₂.hA hη_meas hη_mem
  · push Not at hb
    let d : ℝ := min R₁.b R₂.b
    have hR₂d : R₂.a < d := lt_min hb R₂.hab
    have hd₁ : d ≤ R₁.b := min_le_left _ _
    have hd₂ : d ≤ R₂.b := min_le_right _ _
    have hinter_eq : R₁.set ∩ R₂.set =
        (R₁.F ∩ R₂.F) ×ˢ (Ioc R₂.a d ×ˢ (R₁.A ∩ R₂.A)) := by
      ext ⟨ω, u, z⟩
      simp only [ElemRect.set, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, d, le_min_iff]
      exact ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.2.2.1.1, h.1.2.1.2, h.2.2.1.2⟩, ⟨h.1.2.2, h.2.2.2⟩⟩,
        fun h ↦ ⟨⟨h.1.1, ⟨lt_of_le_of_lt ha h.2.1.1, h.2.1.2.1⟩, h.2.2.1⟩,
          ⟨h.1.2, ⟨h.2.1.1, h.2.1.2.2⟩, h.2.2.2⟩⟩⟩
    rw [hinter_eq]
    have hF₁₂_m : MeasurableSet (R₁.F ∩ R₂.F) := R₁.hFm.inter R₂.hFm
    have hμ₁_split : μ (Ioc R₁.a R₁.b ×ˢ R₁.A) =ᵐ[P] fun ω ↦
        μ (Ioc R₁.a R₂.a ×ˢ R₁.A) ω +
        (μ (Ioc R₂.a d ×ˢ (R₁.A ∩ R₂.A)) ω + μ (Ioc R₂.a d ×ˢ (R₁.A \ R₂.A)) ω) +
        μ (Ioc d R₁.b ×ˢ R₁.A) ω := by
      filter_upwards [mu_Ioc_split_time hμ hfin ha hb.le R₁.hA,
        mu_Ioc_split_time hμ hfin hR₂d.le hd₁ R₁.hA,
        mu_Ioc_split_mark hμ hfin (a := R₂.a) (b := d) R₁.hA R₂.hA] with ω h1 h2 h3
      rw [h1, h2, h3]; ring
    have hμ₂_split : μ (Ioc R₂.a R₂.b ×ˢ R₂.A) =ᵐ[P] fun ω ↦
        (μ (Ioc R₂.a d ×ˢ (R₁.A ∩ R₂.A)) ω + μ (Ioc R₂.a d ×ˢ (R₂.A \ R₁.A)) ω) +
        μ (Ioc d R₂.b ×ˢ R₂.A) ω := by
      filter_upwards [mu_Ioc_split_time hμ hfin hR₂d.le hd₂ R₂.hA,
        mu_Ioc_split_mark hμ hfin (a := R₂.a) (b := d) R₂.hA R₁.hA] with ω h1 h2
      rw [h1, h2, Set.inter_comm R₂.A R₁.A]
    let X₀ := μ (Ioc R₁.a R₂.a ×ˢ R₁.A)
    let X₁ := μ (Ioc R₂.a d ×ˢ (R₁.A ∩ R₂.A))
    let X₂ := μ (Ioc R₂.a d ×ˢ (R₁.A \ R₂.A))
    let X₃ := μ (Ioc d R₁.b ×ˢ R₁.A)
    let Y₁ := μ (Ioc R₂.a d ×ˢ (R₂.A \ R₁.A))
    let Y₂ := μ (Ioc d R₂.b ×ˢ R₂.A)
    have hX₀_m : MemLp X₀ 2 P :=
      hμ.memLp_two hlamB hlamH (measurableSet_Ioc.prod R₁.hA) (hfin_set _)
    have hX₁_m : MemLp X₁ 2 P :=
      hμ.memLp_two hlamB hlamH (measurableSet_Ioc.prod (R₁.hA.inter R₂.hA)) (hfin_set _)
    have hX₂_m : MemLp X₂ 2 P :=
      hμ.memLp_two hlamB hlamH (measurableSet_Ioc.prod (R₁.hA.diff R₂.hA)) (hfin_set _)
    have hX₃_m : MemLp X₃ 2 P :=
      hμ.memLp_two hlamB hlamH (measurableSet_Ioc.prod R₁.hA) (hfin_set _)
    have hY₁_m : MemLp Y₁ 2 P :=
      hμ.memLp_two hlamB hlamH (measurableSet_Ioc.prod (R₂.hA.diff R₁.hA)) (hfin_set _)
    have hY₂_m : MemLp Y₂ 2 P :=
      hμ.memLp_two hlamB hlamH (measurableSet_Ioc.prod R₂.hA) (hfin_set _)
    have hX₀_𝒢 : Measurable[𝒢 R₂.a] X₀ := by
      have hraw := hμ.measurable_of_subset_Icc (measurableSet_Ioc.prod R₁.hA)
        (Set.prod_mono (fun _ hx ↦ show _ ∈ Icc 0 R₂.a from ⟨R₁.ha0.trans hx.1.le, hx.2⟩)
          (subset_univ _)) (hfin_set _)
      have hle : rawRandomMeasureFiltration mΩ T μ R₂.a ≤ 𝒢 R₂.a := by
        dsimp [𝒢]; rw [initiallyEnlargedMeasureFiltration_def, Filtration.rightContJoin₂_apply]
        exact le_sup_left.trans (((rawRandomMeasureFiltration mΩ T μ).join₂
          (timeChangeConstFiltration mΩ T lamB lamH ν)).le_rightCont R₂.a)
      exact hraw.mono hle le_rfl
    have h_to_d (E : Set ℝ) (hE : MeasurableSet E) :
        Measurable[𝒢 d] (μ (Ioc R₂.a d ×ˢ E)) := by
      have hraw := hμ.measurable_of_subset_Icc (measurableSet_Ioc.prod hE)
        (Set.prod_mono (fun _ hx ↦ show _ ∈ Icc 0 d from ⟨R₂.ha0.trans hx.1.le, hx.2⟩)
          (subset_univ _)) (hfin_set _)
      have hle : rawRandomMeasureFiltration mΩ T μ d ≤ 𝒢 d := by
        dsimp [𝒢]; rw [initiallyEnlargedMeasureFiltration_def, Filtration.rightContJoin₂_apply]
        exact le_sup_left.trans (((rawRandomMeasureFiltration mΩ T μ).join₂
          (timeChangeConstFiltration mΩ T lamB lamH ν)).le_rightCont d)
      exact hraw.mono hle le_rfl
    have hX₁_𝒢d : Measurable[𝒢 d] X₁ := h_to_d _ (R₁.hA.inter R₂.hA)
    have hX₂_𝒢d : Measurable[𝒢 d] X₂ := h_to_d _ (R₁.hA.diff R₂.hA)
    have hY₁_𝒢d : Measurable[𝒢 d] Y₁ := h_to_d _ (R₂.hA.diff R₁.hA)
    have hF₁₂_𝒢d : MeasurableSet[𝒢 d] (R₁.F ∩ R₂.F) := 𝒢.mono hR₂d.le _ hF₁₂_𝒢
    have h_pair_R₂a (U : Ω → ℝ) (hUm : Measurable[𝒢 R₂.a] U) (hUp : MemLp U 2 P)
        (E : Set ℝ) (hE : MeasurableSet E) :
        ∫ ω, ((R₁.F ∩ R₂.F).indicator U ω) * μ (Ioc R₂.a d ×ˢ E) ω ∂P = 0 :=
      integral_mul_Ioc_eq_zero_of_memLp hμ hlamB hlamH hfin hR₂d hE
        (hUm.indicator hF₁₂_𝒢) (hUp.indicator hF₁₂_m.nullMeasurableSet)
    have h_pair_d_right (U : Ω → ℝ) (hUm : Measurable[𝒢 d] U) (hUp : MemLp U 2 P) :
        ∫ ω, ((R₁.F ∩ R₂.F).indicator U ω) * Y₂ ω ∂P = 0 := by
      rcases eq_or_lt_of_le hd₂ with hdeq | hdlt
      · have hempty : Ioc d R₂.b ×ˢ R₂.A = ∅ := by simp [hdeq]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [mu_empty_ae_zero hμ hfin] with ω hω
        dsimp [Y₂]; rw [hempty, hω, Pi.zero_apply]; simp
      · exact integral_mul_Ioc_eq_zero_of_memLp hμ hlamB hlamH hfin hdlt R₂.hA
          (hUm.indicator hF₁₂_𝒢d) (hUp.indicator hF₁₂_m.nullMeasurableSet)
    have h_pair_d_left (V : Ω → ℝ) (hVm : Measurable[𝒢 d] V) (hVp : MemLp V 2 P) :
        ∫ ω, ((R₁.F ∩ R₂.F).indicator X₃ ω) * V ω ∂P = 0 := by
      have hcomm : (fun ω ↦ ((R₁.F ∩ R₂.F).indicator X₃ ω) * V ω) =
          fun ω ↦ ((R₁.F ∩ R₂.F).indicator V ω) * X₃ ω := by
        ext ω; by_cases hω : ω ∈ R₁.F ∩ R₂.F <;> simp [hω, mul_comm]
      rw [hcomm]
      rcases eq_or_lt_of_le hd₁ with hdeq | hdlt
      · have hempty : Ioc d R₁.b ×ˢ R₁.A = ∅ := by simp [hdeq]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [mu_empty_ae_zero hμ hfin] with ω hω
        dsimp [X₃]; rw [hempty, hω, Pi.zero_apply]; simp
      · exact integral_mul_Ioc_eq_zero_of_memLp hμ hlamB hlamH hfin hdlt R₁.hA
          (hVm.indicator hF₁₂_𝒢d) (hVp.indicator hF₁₂_m.nullMeasurableSet)
    have hX₃Y₂_zero : ∫ ω, ((R₁.F ∩ R₂.F).indicator X₃ ω) * Y₂ ω ∂P = 0 := by
      rcases min_cases R₁.b R₂.b with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hempty : Ioc d R₁.b ×ˢ R₁.A = ∅ := by simp [d, hmin]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [mu_empty_ae_zero hμ hfin] with ω hω
        dsimp [X₃]; rw [hempty]
        by_cases hωF : ω ∈ R₁.F ∩ R₂.F <;> simp [hωF, hω]
      · have hempty : Ioc d R₂.b ×ˢ R₂.A = ∅ := by simp [d, hmin]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [mu_empty_ae_zero hμ hfin] with ω hω
        dsimp [Y₂]; rw [hempty, hω]; simp
    have hη_ind_meas : Measurable[𝒢 R₂.a] ((R₁.F ∩ R₂.F).indicator (fun _ ↦ (1 : ℝ))) :=
      measurable_const.indicator hF₁₂_𝒢
    have hη_ind_bdd : ∃ C : ℝ, ∀ ω, |(R₁.F ∩ R₂.F).indicator (fun _ ↦ (1 : ℝ)) ω| ≤ C :=
      ⟨1, fun ω ↦ by by_cases hω : ω ∈ R₁.F ∩ R₂.F <;> simp [hω]⟩
    have h_disj_mark {E₁ E₂ : Set ℝ} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
        (hdisj : Disjoint E₁ E₂) :
        ∫ ω, ((R₁.F ∩ R₂.F).indicator (μ (Ioc R₂.a d ×ˢ E₁)) ω) *
          μ (Ioc R₂.a d ×ˢ E₂) ω ∂P = 0 := by
      have hrew : (fun ω ↦ ((R₁.F ∩ R₂.F).indicator (μ (Ioc R₂.a d ×ˢ E₁)) ω) *
            μ (Ioc R₂.a d ×ˢ E₂) ω) =
          fun ω ↦ ((R₁.F ∩ R₂.F).indicator (fun _ ↦ (1 : ℝ)) ω) *
            (μ (Ioc R₂.a d ×ˢ E₁) ω * μ (Ioc R₂.a d ×ˢ E₂) ω) := by
        ext ω; by_cases hω : ω ∈ R₁.F ∩ R₂.F <;> simp [hω]
      rw [hrew]
      refine hμ.integral_mul_disjoint_Ioc_eq_zero hlamB hlamH hfin hR₂d
        (measurableSet_Ioc.prod hE₁) (measurableSet_Ioc.prod hE₂)
        (Set.prod_mono Subset.rfl (Set.subset_univ _))
        (Set.prod_mono Subset.rfl (Set.subset_univ _))
        ?_ hη_ind_meas hη_ind_bdd
      rw [Set.disjoint_left]; intro ⟨_, z⟩ h1 h2; exact Set.disjoint_left.mp hdisj h1.2 h2.2
    have hX₁Y₁ : ∫ ω, ((R₁.F ∩ R₂.F).indicator X₁ ω) * Y₁ ω ∂P = 0 :=
      h_disj_mark (R₁.hA.inter R₂.hA) (R₂.hA.diff R₁.hA)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1)
    have hX₂X₁ : ∫ ω, ((R₁.F ∩ R₂.F).indicator X₂ ω) * X₁ ω ∂P = 0 :=
      h_disj_mark (R₁.hA.diff R₂.hA) (R₁.hA.inter R₂.hA)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2)
    have hX₂Y₁ : ∫ ω, ((R₁.F ∩ R₂.F).indicator X₂ ω) * Y₁ ω ∂P = 0 :=
      h_disj_mark (R₁.hA.diff R₂.hA) (R₂.hA.diff R₁.hA)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1)
    have hX₀X₁ := h_pair_R₂a X₀ hX₀_𝒢 hX₀_m _ (R₁.hA.inter R₂.hA)
    have hX₀Y₁ := h_pair_R₂a X₀ hX₀_𝒢 hX₀_m _ (R₂.hA.diff R₁.hA)
    have hX₀Y₂ := h_pair_d_right X₀ (hX₀_𝒢.mono (𝒢.mono hR₂d.le) le_rfl) hX₀_m
    have hX₁Y₂ := h_pair_d_right X₁ hX₁_𝒢d hX₁_m
    have hX₂Y₂ := h_pair_d_right X₂ hX₂_𝒢d hX₂_m
    have hX₃X₁ := h_pair_d_left X₁ hX₁_𝒢d hX₁_m
    have hX₃Y₁ := h_pair_d_left Y₁ hY₁_𝒢d hY₁_m
    have hsum_int :
        ∫ ω, ((R₁.F ∩ R₂.F).indicator (μ (Ioc R₁.a R₁.b ×ˢ R₁.A)) ω) *
          μ (Ioc R₂.a R₂.b ×ˢ R₂.A) ω ∂P =
        ∫ ω, ((R₁.F ∩ R₂.F).indicator X₁ ω) * X₁ ω ∂P := by
      let f (U V : Ω → ℝ) (ω : Ω) : ℝ := ((R₁.F ∩ R₂.F).indicator U ω) * V ω
      have hint_f {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) : Integrable (f U V) P :=
        (hU.indicator hF₁₂_m.nullMeasurableSet).integrable_mul hV
      have int3 {a b c : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P) :
          ∫ ω, (a ω + b ω + c ω) ∂P = ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P := by
        rw [integral_add (f := fun ω ↦ a ω + b ω) (g := c) (ha.add hb) hc,
          integral_add (f := a) (g := b) ha hb]
      have hcongr : (fun ω ↦ ((R₁.F ∩ R₂.F).indicator (μ (Ioc R₁.a R₁.b ×ˢ R₁.A)) ω) *
            μ (Ioc R₂.a R₂.b ×ˢ R₂.A) ω) =ᵐ[P]
          fun ω ↦ (((f X₀ X₁ ω + f X₀ Y₁ ω + f X₀ Y₂ ω) +
            (f X₁ X₁ ω + f X₁ Y₁ ω + f X₁ Y₂ ω)) +
            ((f X₂ X₁ ω + f X₂ Y₁ ω + f X₂ Y₂ ω) +
            (f X₃ X₁ ω + f X₃ Y₁ ω + f X₃ Y₂ ω))) := by
        filter_upwards [hμ₁_split, hμ₂_split] with ω h1 h2
        have h1' : (R₁.F ∩ R₂.F).indicator (μ (Ioc R₁.a R₁.b ×ˢ R₁.A)) ω =
            (R₁.F ∩ R₂.F).indicator (fun ω' ↦ X₀ ω' + (X₁ ω' + X₂ ω') + X₃ ω') ω := by
          by_cases hω : ω ∈ R₁.F ∩ R₂.F <;> simp [hω, h1, X₀, X₁, X₂, X₃]
        rw [h1', h2]; dsimp [f, X₀, X₁, X₂, X₃, Y₁, Y₂]
        by_cases hω : ω ∈ R₁.F ∩ R₂.F
        · simp [hω]; ring
        · simp [hω]
      have hi0 := ((hint_f hX₀_m hX₁_m).add (hint_f hX₀_m hY₁_m)).add (hint_f hX₀_m hY₂_m)
      have hi1 := ((hint_f hX₁_m hX₁_m).add (hint_f hX₁_m hY₁_m)).add (hint_f hX₁_m hY₂_m)
      have hi2 := ((hint_f hX₂_m hX₁_m).add (hint_f hX₂_m hY₁_m)).add (hint_f hX₂_m hY₂_m)
      have hi3 := ((hint_f hX₃_m hX₁_m).add (hint_f hX₃_m hY₁_m)).add (hint_f hX₃_m hY₂_m)
      rw [integral_congr_ae hcongr,
        integral_add (f := fun ω ↦ (f X₀ X₁ ω + f X₀ Y₁ ω + f X₀ Y₂ ω) +
            (f X₁ X₁ ω + f X₁ Y₁ ω + f X₁ Y₂ ω))
          (g := fun ω ↦ (f X₂ X₁ ω + f X₂ Y₁ ω + f X₂ Y₂ ω) +
            (f X₃ X₁ ω + f X₃ Y₁ ω + f X₃ Y₂ ω)) (hi0.add hi1) (hi2.add hi3),
        integral_add (f := fun ω ↦ f X₀ X₁ ω + f X₀ Y₁ ω + f X₀ Y₂ ω)
          (g := fun ω ↦ f X₁ X₁ ω + f X₁ Y₁ ω + f X₁ Y₂ ω) hi0 hi1,
        integral_add (f := fun ω ↦ f X₂ X₁ ω + f X₂ Y₁ ω + f X₂ Y₂ ω)
          (g := fun ω ↦ f X₃ X₁ ω + f X₃ Y₁ ω + f X₃ Y₂ ω) hi2 hi3,
        int3 (hint_f hX₀_m hX₁_m) (hint_f hX₀_m hY₁_m) (hint_f hX₀_m hY₂_m),
        int3 (hint_f hX₁_m hX₁_m) (hint_f hX₁_m hY₁_m) (hint_f hX₁_m hY₂_m),
        int3 (hint_f hX₂_m hX₁_m) (hint_f hX₂_m hY₁_m) (hint_f hX₂_m hY₂_m),
        int3 (hint_f hX₃_m hX₁_m) (hint_f hX₃_m hY₁_m) (hint_f hX₃_m hY₂_m),
        hX₀X₁, hX₀Y₁, hX₀Y₂, hX₁Y₁, hX₁Y₂, hX₂X₁, hX₂Y₁, hX₂Y₂, hX₃X₁, hX₃Y₁, hX₃Y₂_zero]
      ring
    rw [hsum_int]
    have hdiag : (fun ω ↦ ((R₁.F ∩ R₂.F).indicator X₁ ω) * X₁ ω) =
        (R₁.F ∩ R₂.F).indicator (fun ω ↦ (X₁ ω) ^ 2) := by
      ext ω; by_cases hω : ω ∈ R₁.F ∩ R₂.F <;> simp [hω, sq]
    rw [hdiag, integral_indicator hF₁₂_m]
    exact hμ.setIntegral_sq_Ioc_eq hlamB hlamH hfin hR₂d
      (measurableSet_Ioc.prod (R₁.hA.inter R₂.hA))
      (Set.prod_mono Subset.rfl (Set.subset_univ _)) hF₁₂_𝒢

private lemma ElemRect.inner_intLp
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    (hℱ : ∀ t ∈ Icc 0 T, ℱ t ≤ initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ t)
    (R₁ R₂ : ElemRect P ℱ T lamB lamH ν) :
    ⟪R₁.intLp hμ hlamB hlamH, R₂.intLp hμ hlamB hlamH⟫_ℝ = ⟪R₁.indLp, R₂.indLp⟫_ℝ := by
  rcases le_total R₁.a R₂.a with ha | ha
  · exact R₁.inner_intLp_of_le hμ hlamB hlamH hfin hℱ R₂ ha
  · rw [real_inner_comm (R₂.intLp hμ hlamB hlamH), real_inner_comm R₂.indLp]
    exact R₂.inner_intLp_of_le hμ hlamB hlamH hfin hℱ R₁ ha

private noncomputable def elemSpan {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ) :
    Submodule ℝ (Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) :=
  Submodule.span ℝ (Set.range (ElemRect.indLp (P := P) (ℱ := ℱ) (T := T)
    (lamB := lamB) (lamH := lamH) (ν := ν)))

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma elemSpan_eq_generator_span :
    elemSpan P ℱ T lamB lamH ν =
      Submodule.span ℝ {f : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν) |
        ∃ S : Set (Ω × (ℝ × ℝ)), elementaryPredictableSet P ℱ T lamB lamH ν S ∧
          ∀ᵐ p ∂(timeChangeProdMeasure P T lamB lamH ν),
            f p = S.indicator (fun _ ↦ (1 : ℝ)) p} := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨R, rfl⟩
    exact Submodule.subset_span ⟨R.set, R.elementaryPredictableSet, R.indLp_ae⟩
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨S, ⟨a, b, F, A, ha0, hab, hbT, hF, hA, hfin, rfl⟩, hf⟩
    let R : ElemRect P ℱ T lamB lamH ν := ⟨a, b, F, A, ha0, hab, hbT, hF, hA, hfin⟩
    have heq : f = R.indLp := by
      ext1; filter_upwards [hf, R.indLp_ae] with p h1 h2; rw [h1, h2]; rfl
    rw [heq]; exact Submodule.subset_span ⟨R, rfl⟩

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma predictableL2Submodule_eq_topologicalClosure :
    predictableL2Submodule P ℱ T lamB lamH ν = (elemSpan P ℱ T lamB lamH ν).topologicalClosure := by
  rw [elemSpan_eq_generator_span]
  rfl

private noncomputable def elemSpanIsometry
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    (hℱ : ∀ t ∈ Icc 0 T, ℱ t ≤ initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ t) :
    elemSpan P ℱ T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P := by
  let g : ElemRect P ℱ T lamB lamH ν → Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν) :=
    ElemRect.indLp
  let h : ElemRect P ℱ T lamB lamH ν → Lp ℝ 2 P := ElemRect.intLp hμ hlamB hlamH
  have hnorm_lin (c : ElemRect P ℱ T lamB lamH ν →₀ ℝ) :
      ‖Finsupp.linearCombination ℝ h c‖ = ‖Finsupp.linearCombination ℝ g c‖ := by
    have hsq : ‖Finsupp.linearCombination ℝ h c‖ ^ 2 = ‖Finsupp.linearCombination ℝ g c‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, Finsupp.linearCombination_apply, Finsupp.sum,
        sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun R₁ _ ↦ Finset.sum_congr rfl fun R₂ _ ↦ ?_
      rw [R₂.inner_intLp hμ hlamB hlamH hfin hℱ R₁]
    have h1 := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1
  let K := LinearMap.ker (Finsupp.linearCombination ℝ g)
  have hrange : LinearMap.range (Finsupp.linearCombination ℝ g) = elemSpan P ℱ T lamB lamH ν := by
    rw [Finsupp.range_linearCombination]; rfl
  let eqv := (Finsupp.linearCombination ℝ g).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)
  let f_lin : elemSpan P ℱ T lamB lamH ν →ₗ[ℝ] Lp ℝ 2 P :=
    (Submodule.liftQ K (Finsupp.linearCombination ℝ h) (fun c hc ↦ by
      rw [LinearMap.mem_ker] at hc ⊢; have hn := hnorm_lin c
      rw [hc, norm_zero, norm_eq_zero] at hn; exact hn)).comp eqv.symm.toLinearMap
  refine { toLinearMap := f_lin, norm_map' := fun x ↦ ?_ }
  rcases eqv.surjective x with ⟨q, rfl⟩; rcases Submodule.Quotient.mk_surjective K q with ⟨c, rfl⟩
  have h1 : f_lin (eqv (Submodule.Quotient.mk (p := K) c)) = Finsupp.linearCombination ℝ h c := by
    simp [f_lin]
  have h2 : ((eqv (Submodule.Quotient.mk (p := K) c) : elemSpan P ℱ T lamB lamH ν) :
      Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) = Finsupp.linearCombination ℝ g c := by
    simp [eqv]
  rw [h1, ← Submodule.norm_coe (eqv (Submodule.Quotient.mk (p := K) c)), h2, hnorm_lin]

private lemma elemSpanIsometry_apply_indLp
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    (hℱ : ∀ t ∈ Icc 0 T, ℱ t ≤ initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ t)
    (R : ElemRect P ℱ T lamB lamH ν) :
    elemSpanIsometry hμ hlamB hlamH hfin hℱ
      ⟨R.indLp, Submodule.subset_span ⟨R, rfl⟩⟩ = R.intLp hμ hlamB hlamH := by
  let g := ElemRect.indLp (P := P) (ℱ := ℱ) (T := T) (lamB := lamB) (lamH := lamH) (ν := ν)
  have hrange : LinearMap.range (Finsupp.linearCombination ℝ g) = elemSpan P ℱ T lamB lamH ν := by
    rw [Finsupp.range_linearCombination]; rfl
  let eqv := (Finsupp.linearCombination ℝ g).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)
  have harg : (⟨R.indLp, Submodule.subset_span ⟨R, rfl⟩⟩ : elemSpan P ℱ T lamB lamH ν) =
      eqv (Submodule.Quotient.mk (p := LinearMap.ker (Finsupp.linearCombination ℝ g))
        (Finsupp.single R 1)) := by
    ext1
    change R.indLp = ((Finsupp.linearCombination ℝ g).quotKerEquivRange
      (Submodule.Quotient.mk (Finsupp.single R 1)) : Lp ℝ 2 _)
    rw [LinearMap.quotKerEquivRange_apply_mk, Finsupp.linearCombination_single, one_smul]
  rw [harg]
  dsimp only [elemSpanIsometry, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

private noncomputable def elemSpanIncl :
    elemSpan P ℱ T lamB lamH ν →L[ℝ] predictableL2Submodule P ℱ T lamB lamH ν :=
  LinearMap.mkContinuous
    (Submodule.inclusion (by
      rw [predictableL2Submodule_eq_topologicalClosure]
      exact Submodule.le_topologicalClosure _)) 1 (fun x ↦ by simp)

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
private lemma denseRange_elemSpanIncl :
    DenseRange (elemSpanIncl (P := P) (ℱ := ℱ) (T := T)
      (lamB := lamB) (lamH := lamH) (ν := ν)) := by
  rw [denseRange_iff_closure_range]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true]
  rw [predictableL2Submodule_eq_topologicalClosure] at hx
  have hsub : closure (elemSpan P ℱ T lamB lamH ν : Set _) ⊆
      closure (Set.range ((predictableL2Submodule P ℱ T lamB lamH ν).subtypeL ∘
        elemSpanIncl (P := P) (ℱ := ℱ) (T := T) (lamB := lamB) (lamH := lamH) (ν := ν))) :=
    closure_mono fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩
  have hcl := hsub hx
  rw [Set.range_comp] at hcl
  have hind : Topology.IsInducing (predictableL2Submodule P ℱ T lamB lamH ν).subtypeL :=
    (Isometry.isUniformInducing
      (f := (predictableL2Submodule P ℱ T lamB lamH ν).subtypeL) fun _ _ ↦ rfl).isInducing
  rw [hind.closure_eq_preimage_closure_image]; exact hcl

/-- Isometric stochastic integral `I_μ : ℐ^ℱ →ₗᵢ[ℝ] L²(P)` with respect to the time-changed Lévy
martingale random measure `μ`, constructed by Bounded Linear Transformation (BLT) extension from
elementary `ℱ`-predictable space-time rectangles. -/
public noncomputable def timeChangedLevyIntegral
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    (hℱ : ∀ t ∈ Icc 0 T, ℱ t ≤ initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ t) :
    predictableL2Submodule P ℱ T lamB lamH ν →ₗᵢ[ℝ] Lp ℝ 2 P := by
  let incl := elemSpanIncl (P := P) (ℱ := ℱ) (T := T) (lamB := lamB) (lamH := lamH) (ν := ν)
  have h_dense : DenseRange incl := denseRange_elemSpanIncl
  have h_unif : IsUniformInducing incl := Isometry.isUniformInducing fun _ _ ↦ rfl
  let I_clm := (elemSpanIsometry hμ hlamB hlamH hfin hℱ).toContinuousLinearMap.extend incl
  refine { toLinearMap := I_clm.toLinearMap, norm_map' := fun x ↦ ?_ }
  have hclosed : IsClosed {y : predictableL2Submodule P ℱ T lamB lamH ν | ‖I_clm y‖ = ‖y‖} :=
    isClosed_eq (continuous_norm.comp I_clm.continuous) continuous_norm
  have hsub : Set.range incl ⊆ {y | ‖I_clm y‖ = ‖y‖} := by
    rintro _ ⟨y₀, rfl⟩; change ‖I_clm (incl y₀)‖ = ‖incl y₀‖
    rw [ContinuousLinearMap.extend_eq _ h_dense h_unif y₀, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map, ← Submodule.norm_coe y₀, ← Submodule.norm_coe (incl y₀)]; rfl
  have hmem : x ∈ closure (Set.range incl) := by rw [h_dense.closure_range]; trivial
  exact hclosed.closure_subset_iff.mpr hsub hmem

/-- Action of `timeChangedLevyIntegral` on the `L²(P ⊗ Λ)` indicator of an elementary
`ℱ`-predictable rectangle `F ×ˢ ((a, b] ×ˢ A)` as `F.indicator (μ ((a, b] ×ˢ A))`. -/
public theorem timeChangedLevyIntegral_indicator_rect
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    (hℱ : ∀ t ∈ Icc 0 T, ℱ t ≤ initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ t)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbT : b ≤ T)
    {F : Set Ω} (hF : MeasurableSet[ℱ a] F) {A : Set ℝ} (hA : MeasurableSet A)
    (hfin_rect : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ (Ioc a b ×ˢ A)) < ⊤)
    (β : predictableL2Submodule P ℱ T lamB lamH ν)
    (hβ : (β : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν))
      =ᵐ[timeChangeProdMeasure P T lamB lamH ν]
      (F ×ˢ (Ioc a b ×ˢ A)).indicator (fun _ ↦ (1 : ℝ))) :
    (timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ β : Lp ℝ 2 P) =ᵐ[P]
      F.indicator (μ (Ioc a b ×ˢ A)) := by
  let R : ElemRect P ℱ T lamB lamH ν := ⟨a, b, F, A, ha0, hab, hbT, hF, hA, hfin_rect⟩
  let incl := elemSpanIncl (P := P) (ℱ := ℱ) (T := T) (lamB := lamB) (lamH := lamH) (ν := ν)
  have h_dense : DenseRange incl := denseRange_elemSpanIncl
  have h_unif : IsUniformInducing incl := Isometry.isUniformInducing fun _ _ ↦ rfl
  let y₀ : elemSpan P ℱ T lamB lamH ν := ⟨R.indLp, Submodule.subset_span ⟨R, rfl⟩⟩
  have hβ_eq : β = incl y₀ := by
    ext1; change (β : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) = R.indLp; ext1
    filter_upwards [hβ, R.indLp_ae] with p h1 h2; rw [h1, h2]; rfl
  have happ : timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ β = R.intLp hμ hlamB hlamH := by
    rw [hβ_eq]; dsimp only [timeChangedLevyIntegral]
    change ((elemSpanIsometry hμ hlamB hlamH hfin hℱ).toContinuousLinearMap.extend incl)
      (incl y₀) = _
    rw [ContinuousLinearMap.extend_eq _ h_dense h_unif y₀, LinearIsometry.coe_toContinuousLinearMap]
    exact elemSpanIsometry_apply_indLp hμ hlamB hlamH hfin hℱ R
  rw [happ]; exact R.intLp_ae hμ hlamB hlamH

private lemma indicator_Ioc_sub_Ioc_Ioc {a b s t u : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    ((if u ∈ Ioc 0 t then (1 : ℝ) else 0) - (if u ∈ Ioc 0 s then (1 : ℝ) else 0)) *
        (if u ∈ Ioc a b then (1 : ℝ) else 0) =
      if u ∈ Ioc (max s a) (min t b) then (1 : ℝ) else 0 := by
  simp only [Set.mem_Ioc, max_lt_iff, le_min_iff]
  by_cases hu0 : 0 < u <;> by_cases hut : u ≤ t <;> by_cases hus : u ≤ s <;>
    by_cases hau : a < u <;> by_cases hub : u ≤ b <;> by_cases hsu : s < u <;>
    simp only [hu0, hut, hus, hau, hub, hsu, and_true, and_false,
      ↓reduceIte, sub_self, zero_sub, zero_mul, one_mul, sub_zero] <;> linarith

/-- `timeChangedLevyIntegral` is an `ℱ`-martingale stochastic integral on `[0, T]`. -/
public theorem isMartingaleIntegralOn_timeChangedLevyIntegral
    (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
    (hlamB : Measurable (Function.uncurry lamB))
    (hlamH : Measurable (Function.uncurry lamH))
    (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
    (hℱ : ∀ t ∈ Icc 0 T, ℱ t ≤ initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ t) :
    IsMartingaleIntegralOn P ℱ T lamB lamH ν
      (timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ) := by
  classical
  intro s t hs0 hst htT η hη_meas hη_mem β
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  let I_μ := timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ
  let 𝒢 := initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ
  let incl := elemSpanIncl (P := P) (ℱ := ℱ) (T := T) (lamB := lamB) (lamH := lamH) (ν := ν)
  let Φ : predictableL2Submodule P ℱ T lamB lamH ν →L[ℝ] ℝ :=
    (innerSL ℝ (hη_mem.toLp η)).comp
      ((I_μ.toContinuousLinearMap.comp (timeRestrictPredictable P ℱ T lamB lamH ν t)) -
        (I_μ.toContinuousLinearMap.comp (timeRestrictPredictable P ℱ T lamB lamH ν s)))
  have hΦ_eq (γ : predictableL2Submodule P ℱ T lamB lamH ν) :
      Φ γ = ∫ ω, ((I_μ (timeRestrictPredictable P ℱ T lamB lamH ν t γ) : Lp ℝ 2 P) ω -
        (I_μ (timeRestrictPredictable P ℱ T lamB lamH ν s γ) : Lp ℝ 2 P) ω) * η ω ∂P := by
    simp only [Φ, ContinuousLinearMap.coe_comp, FunLike.coe_sub,
      Function.comp_apply, Pi.sub_apply, innerSL_apply_apply,
      LinearIsometry.coe_toContinuousLinearMap]
    rw [real_inner_comm, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (I_μ (timeRestrictPredictable P ℱ T lamB lamH ν t γ))
      (I_μ (timeRestrictPredictable P ℱ T lamB lamH ν s γ)), hη_mem.coeFn_toLp] with ω h1 h2
    rw [h1, h2, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm, sub_mul]
  rw [← hΦ_eq β]
  have hclosed : IsClosed {γ : predictableL2Submodule P ℱ T lamB lamH ν | Φ γ = 0} :=
    isClosed_eq Φ.continuous continuous_const
  have hsub_range : Set.range incl ⊆ {γ | Φ γ = 0} := by
    have hker_rect (R : ElemRect P ℱ T lamB lamH ν) :
        Φ (incl ⟨R.indLp, Submodule.subset_span ⟨R, rfl⟩⟩) = 0 := by
      let γR : predictableL2Submodule P ℱ T lamB lamH ν :=
        incl ⟨R.indLp, Submodule.subset_span ⟨R, rfl⟩⟩
      change Φ γR = 0; rw [hΦ_eq γR]
      by_cases h_out : t ≤ R.a ∨ R.b ≤ s
      · have hsame : timeRestrictPredictable P ℱ T lamB lamH ν t γR =
            timeRestrictPredictable P ℱ T lamB lamH ν s γR := by
          ext1; ext1
          filter_upwards [timeRestrictPredictable_coe P ℱ T lamB lamH ν t γR,
            timeRestrictPredictable_coe P ℱ T lamB lamH ν s γR, R.indLp_ae] with ⟨ω, u, z⟩ h1 h2 h3
          have hR_coe : ((γR : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) : Ω × ℝ × ℝ → ℝ) =
              (R.indLp : Ω × ℝ × ℝ → ℝ) := rfl
          rw [h1, h2, Set.indicator_apply, Set.indicator_apply, hR_coe, h3]
          simp only [mem_predictableTimeSlice_iff, ElemRect.set, Set.indicator_apply,
            Set.mem_prod, Set.mem_Ioc]
          rcases h_out with hta | hbs <;>
            by_cases hω : ω ∈ R.F <;> by_cases hz : z ∈ R.A <;>
            by_cases hu0 : 0 < u <;>
            by_cases hau : R.a < u <;> by_cases hub : u ≤ R.b <;>
            by_cases hus : u ≤ s <;> by_cases hut : u ≤ t <;>
            simp [hω, hz, hu0, hau, hub, hus, hut] <;> linarith
        rw [hsame]; simp
      · push Not at h_out
        let a' := max s R.a; let b' := min t R.b
        have ha'0 : 0 ≤ a' := le_max_of_le_left hs0
        have ha'b' : a' < b' := max_lt (lt_min hst_lt h_out.2) (lt_min h_out.1 R.hab)
        have hb'T : b' ≤ T := (min_le_left t R.b).trans htT
        have hF' : MeasurableSet[ℱ a'] R.F := ℱ.mono (le_max_right s R.a) R.F R.hF
        have hfin' : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ (Ioc a' b' ×ˢ R.A)) < ⊤ :=
          lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl
            (Set.prod_mono (Ioc_subset_Ioc (le_max_right s R.a) (min_le_right t R.b))
              Subset.rfl))) R.hfin
        let R' : ElemRect P ℱ T lamB lamH ν :=
          ⟨a', b', R.F, R.A, ha'0, ha'b', hb'T, hF', R.hA, hfin'⟩
        let γR' : predictableL2Submodule P ℱ T lamB lamH ν :=
          incl ⟨R'.indLp, Submodule.subset_span ⟨R', rfl⟩⟩
        have hdiff_eq : timeRestrictPredictable P ℱ T lamB lamH ν t γR -
            timeRestrictPredictable P ℱ T lamB lamH ν s γR = γR' := by
          ext1; ext1
          filter_upwards [Lp.coeFn_sub
            (timeRestrictPredictable P ℱ T lamB lamH ν t γR :
              Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν))
            (timeRestrictPredictable P ℱ T lamB lamH ν s γR :
              Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)),
            timeRestrictPredictable_coe P ℱ T lamB lamH ν t γR,
            timeRestrictPredictable_coe P ℱ T lamB lamH ν s γR,
            R.indLp_ae, R'.indLp_ae] with ⟨ω, u, z⟩ hsub h1 h2 h3 h4
          have hR_coe : ((γR : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) : Ω × ℝ × ℝ → ℝ) =
              (R.indLp : Ω × ℝ × ℝ → ℝ) := rfl
          have hR'_coe : ((γR' : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) : Ω × ℝ × ℝ → ℝ) =
              (R'.indLp : Ω × ℝ × ℝ → ℝ) := rfl
          rw [Submodule.coe_sub, hsub, Pi.sub_apply, h1, h2,
            Set.indicator_apply, Set.indicator_apply, hR_coe, hR'_coe, h3, h4]
          simp only [mem_predictableTimeSlice_iff, R', ElemRect.set, Set.indicator_apply,
            Set.mem_prod, Set.mem_Ioc]
          by_cases hω : ω ∈ R.F <;> by_cases hz : z ∈ R.A
          · simp only [hω, hz, a', b', and_true, true_and]
            by_cases hu0 : 0 < u <;> by_cases hus : u ≤ s <;> by_cases hut : u ≤ t <;>
              by_cases hau : R.a < u <;> by_cases hub : u ≤ R.b <;>
              simp [hu0, hus, hut, hau, hub] <;> linarith
          all_goals simp [hω, hz]
        have hint_R' := timeChangedLevyIntegral_indicator_rect hμ hlamB hlamH hfin hℱ
          ha'0 ha'b' hb'T hF' R.hA hfin' γR' R'.indLp_ae
        have hsub_int : (fun ω ↦ ((I_μ (timeRestrictPredictable P ℱ T lamB lamH ν t γR) :
              Lp ℝ 2 P) ω -
            (I_μ (timeRestrictPredictable P ℱ T lamB lamH ν s γR) : Lp ℝ 2 P) ω) * η ω) =ᵐ[P]
            fun ω ↦ (I_μ γR' : Lp ℝ 2 P) ω * η ω := by
          filter_upwards [Lp.coeFn_sub (I_μ (timeRestrictPredictable P ℱ T lamB lamH ν t γR))
            (I_μ (timeRestrictPredictable P ℱ T lamB lamH ν s γR))] with ω hsub
          rw [← Pi.sub_apply, ← hsub, ← map_sub I_μ, hdiff_eq]
        rw [integral_congr_ae hsub_int]
        have hcongr : (fun ω ↦ (I_μ γR' : Lp ℝ 2 P) ω * η ω) =ᵐ[P]
            fun ω ↦ (R.F.indicator η ω) * μ (Ioc a' b' ×ˢ R.A) ω := by
          filter_upwards [hint_R'] with ω hω
          rw [hω]; by_cases hωF : ω ∈ R.F <;> simp [hωF, mul_comm]
        rw [integral_congr_ae hcongr]
        have hF'_𝒢 : MeasurableSet[𝒢 a'] R.F := hℱ a' ⟨ha'0, ha'b'.le.trans hb'T⟩ R.F hF'
        have hη_𝒢 : Measurable[𝒢 a'] η :=
          (hη_meas.mono (ℱ.mono (le_max_left s R.a)) le_rfl).mono
            (hℱ a' ⟨ha'0, ha'b'.le.trans hb'T⟩) le_rfl
        exact integral_mul_Ioc_eq_zero_of_memLp hμ hlamB hlamH hfin ha'b' R.hA
          (hη_𝒢.indicator hF'_𝒢) (hη_mem.indicator R.hFm.nullMeasurableSet)
    have hker_span : ∀ y (hy : y ∈ elemSpan P ℱ T lamB lamH ν), Φ (incl ⟨y, hy⟩) = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hR => rcases hR with ⟨R, rfl⟩; exact hker_rect R
      | zero => exact map_zero (Φ.comp incl)
      | add x z hx hz ihx ihz =>
        change Φ (incl (⟨x, hx⟩ + ⟨z, hz⟩)) = 0; rw [map_add, map_add, ihx, ihz, add_zero]
      | smul a x hx ihx =>
        change Φ (incl (a • ⟨x, hx⟩)) = 0; rw [map_smul, map_smul, ihx, smul_zero]
    rintro _ ⟨y, rfl⟩; exact hker_span y.1 y.2
  have hmem : β ∈ closure (Set.range incl) := by rw [denseRange_elemSpanIncl.closure_range]; trivial
  exact hclosed.closure_subset_iff.mpr hsub_range hmem
end BLTStochasticIntegral
/-! ### 3. Non-Anticipating Derivative, Duality, and Clark–Ocone Representation -/
section NonAnticipatingDerivative
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ mΩ} {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
  {μ : Set (ℝ × ℝ) → Ω → ℝ}
  (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
  (hlamB : Measurable (Function.uncurry lamB)) (hlamH : Measurable (Function.uncurry lamH))
  (hfin : IsFiniteMeasure (timeChangeProdMeasure P T lamB lamH ν))
  (hℱ : ∀ t ∈ Icc 0 T, ℱ t ≤ initiallyEnlargedMeasureFiltration mΩ T lamB lamH ν μ t)
/-- Non-anticipating stochastic derivative `𝒟 := I_μ† : L²(P) →L[ℝ] ℐ^ℱ`, defined as the
continuous linear Hilbert-space adjoint of `timeChangedLevyIntegral`. -/
public noncomputable def nonAnticipatingDerivative :
    Lp ℝ 2 P →L[ℝ] predictableL2Submodule P ℱ T lamB lamH ν :=
  (timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ).toContinuousLinearMap.adjoint

/-- Hilbert-space duality `⟪𝒟 ξ, β⟫_{L²(P ⊗ Λ)} = ⟪ξ, I_μ(β)⟫_{L²(P)}`. -/
public theorem inner_nonAnticipatingDerivative_eq
    (ξ : Lp ℝ 2 P) (β : predictableL2Submodule P ℱ T lamB lamH ν) :
    ⟪nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ, β⟫_ℝ =
      ⟪ξ, timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ β⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left _ β ξ

/-- Integral duality `∫ (𝒟 ξ)(ω, t, z) · β(ω, t, z) d(P ⊗ Λ) = ∫ ξ(ω) · (I_μ β)(ω) dP`. -/
public theorem integral_nonAnticipatingDerivative_mul
    (ξ : Lp ℝ 2 P) (β : predictableL2Submodule P ℱ T lamB lamH ν) :
    ∫ p, ((nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ :
        Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) p) *
        (β : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)) p
      ∂(timeChangeProdMeasure P T lamB lamH ν) =
      ∫ ω, (ξ : Ω → ℝ) ω * (timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ β : Lp ℝ 2 P) ω ∂P := by
  have h1 := inner_nonAnticipatingDerivative_eq hμ hlamB hlamH hfin hℱ ξ β
  change ⟪(nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ :
      Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν)),
      (β : Lp ℝ 2 (timeChangeProdMeasure P T lamB lamH ν))⟫_ℝ = _ at h1
  rw [L2.inner_def, L2.inner_def] at h1
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h1

/-- Left-inverse property `𝒟(I_μ(β)) = β` for every `β ∈ ℐ^ℱ`. -/
public theorem nonAnticipatingDerivative_integral (β : predictableL2Submodule P ℱ T lamB lamH ν) :
    nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ
      (timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ β) = β := by
  refine ext_inner_right ℝ fun γ ↦ ?_
  rw [inner_nonAnticipatingDerivative_eq, LinearIsometry.inner_map_map]

/-- Contraction bound `‖𝒟 ξ‖_{ℐ^ℱ} ≤ ‖ξ‖_{L²(P)}` for every `ξ ∈ L²(P)`. -/
public theorem norm_nonAnticipatingDerivative_le (ξ : Lp ℝ 2 P) :
    ‖nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ‖ ≤ ‖ξ‖ := by
  let Dξ := nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ
  let I_μ := timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ
  rcases eq_or_lt_of_le (norm_nonneg Dξ) with h0 | hpos
  · rw [← h0]; exact norm_nonneg ξ
  · have hsq : ‖Dξ‖ ^ 2 ≤ ‖ξ‖ * ‖Dξ‖ := by
      calc ‖Dξ‖ ^ 2 = ⟪Dξ, Dξ⟫_ℝ := (real_inner_self_eq_norm_sq Dξ).symm
        _ = ⟪ξ, I_μ Dξ⟫_ℝ := inner_nonAnticipatingDerivative_eq hμ hlamB hlamH hfin hℱ ξ Dξ
        _ ≤ ‖ξ‖ * ‖I_μ Dξ‖ := real_inner_le_norm ξ (I_μ Dξ)
        _ = ‖ξ‖ * ‖Dξ‖ := by rw [LinearIsometry.norm_map]
    nlinarith

/-- Orthogonal decomposition `ξ = (ξ - I_μ(𝒟 ξ)) + I_μ(𝒟 ξ)` with `ξ - I_μ(𝒟 ξ) ⊥ ran(I_μ)`. -/
public theorem orthogonal_decomposition_integral (ξ : Lp ℝ 2 P) :
    ξ = (ξ - timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ
          (nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ)) +
        timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ
          (nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ) ∧
      ∀ β : predictableL2Submodule P ℱ T lamB lamH ν,
        ⟪ξ - timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ
            (nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ),
          timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ β⟫_ℝ = 0 :=
  ⟨(sub_add_cancel _ _).symm, fun β ↦ by
    rw [inner_sub_left, LinearIsometry.inner_map_map, inner_nonAnticipatingDerivative_eq, sub_self]⟩

/-- **Clark–Ocone stochastic integral representation**: whenever `ξ - c₀ ∈ ran(I_μ)` (`T ≥ 0`),
the representing predictable integrand is uniquely `𝒟 ξ` and `ξ = c₀ + I_μ(𝒟 ξ)`. -/
public theorem clark_ocone_representation (hT : 0 ≤ T)
    (c₀ : ℝ) (ξ : Lp ℝ 2 P) (β : predictableL2Submodule P ℱ T lamB lamH ν)
    (hξ : ξ - (memLp_const (μ := P) (p := 2) c₀).toLp (fun _ : Ω ↦ c₀) =
      timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ β) :
    β = nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ ∧
      ξ = (memLp_const (μ := P) (p := 2) c₀).toLp (fun _ : Ω ↦ c₀) +
        timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ
          (nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ ξ) := by
  let I_μ := timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ
  let D := nonAnticipatingDerivative hμ hlamB hlamH hfin hℱ
  let c₀Lp := (memLp_const (μ := P) (p := 2) c₀).toLp (fun _ : Ω ↦ c₀)
  have hD_const : D c₀Lp = 0 := by
    refine ext_inner_right ℝ fun γ ↦ ?_
    rw [inner_zero_left, inner_nonAnticipatingDerivative_eq, real_inner_comm, L2.inner_def]
    have hmart : ∫ ω, ((I_μ γ : Lp ℝ 2 P) ω - ((0 : Lp ℝ 2 P) : Ω → ℝ) ω) * c₀ ∂P = 0 := by
      have h0 := (isMartingaleIntegralOn_timeChangedLevyIntegral hμ hlamB hlamH hfin hℱ)
        (η := fun _ : Ω ↦ c₀) le_rfl hT le_rfl
        (measurable_const : Measurable[ℱ 0] (fun _ : Ω ↦ c₀)) (memLp_const (μ := P) (p := 2) c₀) γ
      rw [timeRestrictPredictable_top P ℱ T lamB lamH ν γ,
        timeRestrictPredictable_zero P ℱ T lamB lamH ν γ, map_zero I_μ] at h0; exact h0
    have hcongr : (fun ω ↦ inner ℝ ((I_μ γ : Lp ℝ 2 P) ω) ((c₀Lp : Lp ℝ 2 P) ω)) =ᵐ[P]
        fun ω ↦ ((I_μ γ : Lp ℝ 2 P) ω - ((0 : Lp ℝ 2 P) : Ω → ℝ) ω) * c₀ := by
      filter_upwards [(memLp_const (μ := P) (p := 2) c₀).coeFn_toLp, Lp.coeFn_zero ℝ 2 P]
        with ω hω hz
      rw [hω, hz, Pi.zero_apply, sub_zero, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hcongr, hmart]
  have hβ_eq : β = D ξ := by
    have h1 := congrArg D hξ
    rw [map_sub, hD_const, sub_zero, nonAnticipatingDerivative_integral] at h1; exact h1.symm
  exact ⟨hβ_eq, by rw [← hβ_eq, ← hξ, add_sub_cancel]⟩
end NonAnticipatingDerivative
end ProbabilityTheory
