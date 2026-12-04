module

public import PaperLib.Probability.ParabolicSPDE.StochCutEta
import PaperLib.Probability.ParabolicSPDE.BesselDuality
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Orthogonality and Taylor Remainder Bounds for Stochastic Time Averaging

This module establishes the `L²(P)` orthogonality bound (`term2a_orthogonality_bound`) and
the weak time-averaging Taylor-remainder bound (`term2b_taylor_bound`) used to pass from weak
time-averaged stochastic pairings to the stochastic convolution mild form.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Finset Topology TauCeti
open scoped ENNReal NNReal Real Convolution InnerProductSpace Laplacian Gradient

section StochTimeBoundsMain

variable {d : ℕ} {Ω : Type*}

/-- `L²` orthogonality bound for the dyadic-mesh remainder in stochastic time averaging. -/
theorem term2a_orthogonality_bound {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : @Measure Ω mΩ} {T t : ℝ≥0} (htT : t ≤ T) {p δ ε C_χ α_χ h : ℝ}
    (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    (r_idx m K : ℕ) (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    (ha_sm : ∀ i k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m i)] (fun ω => a i ω k α))
    (ha_bdd : ∃ M_a : ℝ, ∀ i ω k α, |a i ω k α| ≤ M_a) :
    let E := EuclideanSpace ℝ (Fin d)
    let u := dyadicTimeGrid T m
    let I_R : ℝ := ∫ z : E, |besselDualityKernel δ z|
    let I_G : ℝ := ∫ z : E, Real.exp (-α_χ * ‖z‖ ^ 2)
    let K₁ : ℝ := 3 * C_χ * I_R * I_G
    let K₂ : ℝ := 3 * C_χ * I_R
    ∫⁻ ω, ‖∑ i ∈ range (2 ^ m), ∑ k ∈ range K,
      ∫ r in Set.Ioc (min t (u i)) (min t (u (i + 1))),
        (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
          (β k (min t (u (i + 1))) ω - β k r ω) ∂nnvolume‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal (((T : ℝ) / (2 : ℝ) ^ m) ^ 2) *
        (ENNReal.ofReal K₁ *
          (ENNReal.ofReal ((T : ℝ) * K₁) ^ (p / 2 - 1) * ENNReal.ofReal K₂ *
            ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖spatialElemField u (2 ^ m) K h S a s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                ∂volume ∂nnvolume ∂P) ^ (2 / p)) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E u I_R I_G K₁ K₂
  let N := 2 ^ m
  have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  have hmem (r : ℝ≥0) (hr : r ≤ t) :
      (t : ℝ) - (r : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith [NNReal.coe_le_coe.mpr hr], by linarith [NNReal.coe_nonneg r]⟩
  let w (α : Fin d → ℤ) (r : ℝ≥0) : ℝ :=
    ∫ y in spatialBox h α, cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y ∂volume
  have hw_cont (α : Fin d → ℤ) : Continuous (w α) := by
    have h1 := continuousOn_boxIntegral_cutEtaDeriv hδ0 hδ1 hh hψ hcψ (half_pos hε) hχ r_idx α
    have hu_c : Continuous (fun r : ℝ≥0 => max ((t : ℝ) - (r : ℝ)) 0 + ε) :=
      ((continuous_const.sub NNReal.continuous_coe).max continuous_const).add continuous_const
    exact h1.comp_continuous hu_c fun r => by
      have hmax : max ((t : ℝ) - (r : ℝ)) 0 ≤ (T : ℝ) :=
        max_le (by linarith [NNReal.coe_nonneg r]) (NNReal.coe_nonneg T)
      exact ⟨by linarith [le_max_right ((t : ℝ) - (r : ℝ)) 0], by linarith⟩
  have hIR_nn : 0 ≤ I_R := integral_nonneg fun _ => abs_nonneg _
  have hK₂_nn : 0 ≤ K₂ := by
    dsimp only [K₂]; exact mul_nonneg (by linarith [hχ.1]) hIR_nn
  have hw_bd (α : Fin d → ℤ) (r : ℝ≥0) : |w α r| ≤ K₂ * (volume (spatialBox h α)).toReal := by
    have hmax : max ((t : ℝ) - (r : ℝ)) 0 ≤ (T : ℝ) :=
      max_le (by linarith [NNReal.coe_nonneg r]) (NNReal.coe_nonneg T)
    have hu_m : max ((t : ℝ) - (r : ℝ)) 0 + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
      ⟨by linarith [le_max_right ((t : ℝ) - (r : ℝ)) 0], by linarith⟩
    have hfin := volume_spatialBox_lt_top hh α
    have hbd := (cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hu_m).2
    have hint : IntegrableOn (cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε))
        (spatialBox h α) volume :=
      (integrableOn_const (C := K₂) (hs := hfin.ne)).mono'
        (continuous_cutEtaDeriv hδ0 hδ1 hψ hcψ
          (half_pos hε) hχ r_idx hu_m).aestronglyMeasurable.restrict
        (.of_forall fun y => by simpa [Real.norm_eq_abs, K₂] using hbd y)
    calc |w α r|
        ≤ ∫ y in spatialBox h α, |cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y|
            ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ _y in spatialBox h α, K₂ ∂volume :=
          integral_mono hint.abs (integrableOn_const (hs := hfin.ne)) hbd
      _ = K₂ * (volume (spatialBox h α)).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  let c (i : ℕ) (r : ℝ≥0) (ω : Ω) (k : ℕ) : ℝ := ∑ α ∈ S, a i ω k α * w α r
  have hc_eq (i : ℕ) (r : ℝ≥0) (hr : r ≤ t) (ω : Ω) (k : ℕ) :
      (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) = c i r ω k := by
    have hs := hmem r hr
    rw [(boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α)
      (continuous_cutEtaDeriv hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hs).aestronglyMeasurable
      (cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hs).2).2]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [w]; rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr))]
  obtain ⟨M_a, hM_a⟩ := ha_bdd
  let M_c : ℝ := ∑ α ∈ S, max M_a 0 * (K₂ * (volume (spatialBox h α)).toReal)
  have hMc_nn : 0 ≤ M_c := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (le_max_right _ _) (mul_nonneg hK₂_nn ENNReal.toReal_nonneg)
  have hc_bd (i : ℕ) (r : ℝ≥0) (ω : Ω) (k : ℕ) : |c i r ω k| ≤ M_c :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => by
      rw [abs_mul]
      exact mul_le_mul ((hM_a i ω k α).trans (le_max_left _ _)) (hw_bd α r)
        (abs_nonneg _) (le_max_right _ _))
  let I_i (i : ℕ) : Set ℝ≥0 := Set.Ioc (min t (u i)) (min t (u (i + 1)))
  let μ_i (i : ℕ) : Measure ℝ≥0 := nnvolume.restrict (I_i i)
  have hμ_fin (i : ℕ) : IsFiniteMeasure (μ_i i) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let g (i : ℕ) (k : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    c i r ω k * (β k (min t (u (i + 1))) ω - β k (min r (min t (u (i + 1)))) ω)
  let X (i : ℕ) (k : ℕ) (ω : Ω) : ℝ := ∫ r in I_i i, g i k r ω ∂nnvolume
  have hX_eq (i : ℕ) (k : ℕ) (ω : Ω) :
      X i k ω = ∫ r in I_i i,
        (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
          (β k (min t (u (i + 1))) ω - β k r ω) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    dsimp only [g]
    rw [hc_eq i r (hr.2.trans (min_le_left t _)) ω k, min_eq_left hr.2]
  have hui_lt {i : ℕ} {r : ℝ≥0} (hr : r ∈ I_i i) : u i < r := by
    have hlt : min t (u i) < t := hr.1.trans_le (hr.2.trans (min_le_left t _))
    have hui_lt_t : u i < t := by
      by_contra hge
      exact hlt.ne (min_eq_left (not_lt.mp hge))
    have heq : min t (u i) = u i := min_eq_right hui_lt_t.le
    exact heq ▸ hr.1
  have hsm_c (i : ℕ) (k : ℕ) (r : ℝ≥0) : StronglyMeasurable[ℱ (u i)] (fun ω => c i r ω k) :=
    Finset.stronglyMeasurable_fun_sum S fun α _ => (ha_sm i k α).mul_const _
  have hg_sm_filt (i : ℕ) (k : ℕ) (hnonempty : (I_i i).Nonempty) :
      @StronglyMeasurable (ℝ≥0 × Ω) ℝ _ (@Prod.instMeasurableSpace ℝ≥0 Ω _ (ℱ (min t (u (i + 1)))))
        (fun q => g i k q.1 q.2) := by
    rcases hnonempty with ⟨r₀, hr₀⟩
    have hui_le : u i ≤ min t (u (i + 1)) := (hui_lt hr₀).le.trans hr₀.2
    refine @stronglyMeasurable_uncurry_of_continuous Ω (ℱ (min t (u (i + 1)))) _ (fun r => ?_)
      (fun ω => ?_)
    · exact ((hsm_c i k r).mono (ℱ.mono hui_le)).mul
        ((hβ.stronglyAdapted k (min t (u (i + 1)))).sub
          ((hβ.stronglyAdapted k).stronglyMeasurable_le (min_le_right r _)))
    · exact (continuous_finsetSum S fun α _ => continuous_const.mul (hw_cont α)).mul
        (continuous_const.sub ((hβ_cont k ω).comp (continuous_id.min continuous_const)))
  have hg_sm (i : ℕ) (k : ℕ) : StronglyMeasurable (fun q : ℝ≥0 × Ω => g i k q.1 q.2) := by
    refine stronglyMeasurable_uncurry_of_continuous (fun r => ?_) (fun ω => ?_)
    · exact ((hsm_c i k r).mono (ℱ.le _)).mul
        (((hβ.stronglyAdapted k _).mono (ℱ.le _)).sub ((hβ.stronglyAdapted k _).mono (ℱ.le _)))
    · exact (continuous_finsetSum S fun α _ => continuous_const.mul (hw_cont α)).mul
        (continuous_const.sub ((hβ_cont k ω).comp (continuous_id.min continuous_const)))
  have hX_sm_filt (i : ℕ) (k : ℕ) :
      StronglyMeasurable[ℱ (min t (u (i + 1)))] (X i k) := by
    by_cases hne : (I_i i).Nonempty
    · exact @MeasureTheory.StronglyMeasurable.integral_prod_left' ℝ≥0 Ω ℝ _
        (ℱ (min t (u (i + 1)))) (μ_i i) _ _ _ (fun q => g i k q.1 q.2) (hg_sm_filt i k hne)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have h0 : X i k = 0 := funext fun ω => by simp [X, hne]
      rw [h0]; exact stronglyMeasurable_const
  have hg2_int (i : ℕ) (k : ℕ) :
      Integrable (fun q : Ω × ℝ≥0 => (g i k q.2 q.1) ^ 2) (P.prod (μ_i i)) := by
    have hsm : StronglyMeasurable (fun q : Ω × ℝ≥0 => (g i k q.2 q.1) ^ 2) :=
      ((hg_sm i k).comp_measurable measurable_swap).pow 2
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, MeasureTheory.lintegral_prod _ hsm.eNorm.aemeasurable,
      lintegral_lintegral_swap hsm.eNorm.aemeasurable]
    have hbd_r (r : ℝ≥0) (hr : r ∈ I_i i) :
        ∫⁻ ω, ‖(g i k r ω) ^ 2‖ₑ ∂P ≤ ENNReal.ofReal (M_c ^ 2 * (T : ℝ)) := by
      have hpt (ω : Ω) : ‖(g i k r ω) ^ 2‖ₑ ≤
          ENNReal.ofReal (M_c ^ 2 * (β k (min t (u (i + 1))) ω - β k r ω) ^ 2) := by
        dsimp only [g]; rw [min_eq_left hr.2, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _),
          mul_pow]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (c i r ω k), hc_bd i r ω k])
          (hc_bd i r ω k)
      refine (lintegral_mono hpt).trans ?_
      have hint_sq : Integrable (fun ω => (β k (min t (u (i + 1))) ω - β k r ω) ^ 2) P := by
        simpa using ((hβ.isFilteredPreBrownianReal k).memLp_mul_sub hr.2
          (stronglyMeasurable_const (b := (1 : ℝ))) (memLp_const 1)).integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_sq.const_mul _)
        (.of_forall fun ω => by positivity), integral_const_mul]
      have hsq_val : ∫ ω, (β k (min t (u (i + 1))) ω - β k r ω) ^ 2 ∂P =
          (min t (u (i + 1)) : ℝ) - (r : ℝ) := by
        have h := (hβ.isFilteredPreBrownianReal k).integral_sq_mul_sub hr.2
          (stronglyMeasurable_const (b := (1 : ℝ)))
        simpa [one_mul, integral_const, probReal_univ] using h
      rw [hsq_val]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have h1 : (min t (u (i + 1)) : ℝ) ≤ (T : ℝ) :=
        NNReal.coe_le_coe.mpr ((min_le_left t _).trans htT)
      linarith [NNReal.coe_nonneg r]
    calc ∫⁻ r in I_i i, ∫⁻ ω, ‖(g i k r ω) ^ 2‖ₑ ∂P ∂nnvolume
        ≤ ∫⁻ _r in I_i i, ENNReal.ofReal (M_c ^ 2 * (T : ℝ)) ∂nnvolume :=
          setLIntegral_mono' measurableSet_Ioc hbd_r
      _ = ENNReal.ofReal (M_c ^ 2 * (T : ℝ)) * nnvolume (I_i i) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
  have hX_sq_le (i : ℕ) (k : ℕ) (ω : Ω) :
      (X i k ω) ^ 2 ≤ (nnvolume (I_i i)).toReal * ∫ r in I_i i, (g i k r ω) ^ 2 ∂nnvolume := by
    have hc : ContinuousOn (fun r => g i k r ω) (Set.Icc (min t (u i)) (min t (u (i + 1)))) :=
      ((continuous_finsetSum S fun α _ => continuous_const.mul (hw_cont α)).mul
        (continuous_const.sub
          ((hβ_cont k ω).comp (continuous_id.min continuous_const)))).continuousOn
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hmem2 : MemLp (fun r => |g i k r ω|) (ENNReal.ofReal 2) (μ_i i) :=
      (memLp_top_of_bound
        ((hc.abs.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
        B (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
          simpa [Real.norm_eq_abs] using hB r (Set.Ioc_subset_Icc_self hr))).mono_exponent le_top
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      Real.HolderConjugate.two_two (.of_forall fun _ => zero_le_one)
      (.of_forall fun _ => abs_nonneg _) (memLp_const (1 : ℝ)) hmem2
    simp only [μ_i, Real.rpow_two, one_mul, one_pow, integral_const, Measure.real_def,
      Measure.restrict_apply_univ, smul_eq_mul, mul_one, sq_abs] at hcs
    have habs : |X i k ω| ≤ ∫ r in I_i i, |g i k r ω| ∂nnvolume := abs_integral_le_integral_abs
    have hsq := mul_self_le_mul_self (abs_nonneg _) (habs.trans hcs)
    calc (X i k ω) ^ 2 = |X i k ω| * |X i k ω| := by rw [← sq, sq_abs]
      _ ≤ ((nnvolume (I_i i)).toReal ^ (1 / 2 : ℝ) *
            (∫ r in I_i i, (g i k r ω) ^ 2 ∂nnvolume) ^ (1 / 2 : ℝ)) ^ 2 := by
          simpa [sq] using hsq
      _ = (nnvolume (I_i i)).toReal * ∫ r in I_i i, (g i k r ω) ^ 2 ∂nnvolume := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
            ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
          norm_num
  have hX_memLp (i : ℕ) (k : ℕ) : MemLp (X i k) 2 P := by
    rw [memLp_two_iff_integrable_sq ((hX_sm_filt i k).mono (ℱ.le _)).aestronglyMeasurable]
    refine ((hg2_int i k).integral_prod_left.const_mul (nnvolume (I_i i)).toReal).mono'
      (((hX_sm_filt i k).mono (ℱ.le _)).pow 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hX_sq_le i k ω
  have hX_diag (i : ℕ) (k : ℕ) :
      ∫ ω, (X i k ω) ^ 2 ∂P ≤
        ((T : ℝ) / (2 : ℝ) ^ m) ^ 2 * ∫ r in I_i i, (∫ ω, (c i r ω k) ^ 2 ∂P) ∂nnvolume := by
    have hstep_le' : ((min t (u (i + 1)) - min t (u i) : ℝ≥0) : ℝ) ≤ (T : ℝ) / (2 : ℝ) ^ m := by
      have h1 : ((min t (u (i + 1)) : ℝ≥0) : ℝ) - ((min t (u i) : ℝ≥0) : ℝ) ≤
          (u (i + 1) : ℝ) - (u i : ℝ) := by
        have hu : (u i : ℝ) ≤ (u (i + 1) : ℝ) :=
          NNReal.coe_le_coe.mpr (dyadicTimeGrid_monotone T m (Nat.le_succ i))
        rcases le_total t (u (i + 1)) with h1 | h1 <;> rcases le_total t (u i) with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]; linarith
        · rw [min_eq_left h1, min_eq_right h2]; linarith [NNReal.coe_le_coe.mpr h1]
        · rw [min_eq_right h1, min_eq_left h2]
          linarith [NNReal.coe_le_coe.mpr h1, NNReal.coe_le_coe.mpr h2]
        · rw [min_eq_right h1, min_eq_right h2]
      calc ((min t (u (i + 1)) - min t (u i) : ℝ≥0) : ℝ)
          = ((min t (u (i + 1)) : ℝ≥0) : ℝ) - ((min t (u i) : ℝ≥0) : ℝ) :=
            NNReal.coe_sub (min_le_min_left t (dyadicTimeGrid_monotone T m (Nat.le_succ i)))
        _ ≤ (u (i + 1) : ℝ) - (u i : ℝ) := h1
        _ = (T : ℝ) / (2 : ℝ) ^ m := dyadicTimeGrid_step T m i
    have hstep_le : (nnvolume (I_i i)).toReal ≤ (T : ℝ) / (2 : ℝ) ^ m := by
      rw [nnvolume_Ioc, ENNReal.coe_toReal]; exact hstep_le'
    calc ∫ ω, (X i k ω) ^ 2 ∂P
        ≤ ∫ ω, (nnvolume (I_i i)).toReal * ∫ r in I_i i, (g i k r ω) ^ 2 ∂nnvolume ∂P :=
          integral_mono (hX_memLp i k).integrable_sq
            ((hg2_int i k).integral_prod_left.const_mul _) (hX_sq_le i k)
      _ = (nnvolume (I_i i)).toReal * ∫ r in I_i i, (∫ ω, (g i k r ω) ^ 2 ∂P) ∂nnvolume := by
          rw [integral_const_mul, integral_integral_swap (hg2_int i k)]
      _ ≤ (nnvolume (I_i i)).toReal *
            ∫ r in I_i i, ((T : ℝ) / (2 : ℝ) ^ m) * (∫ ω, (c i r ω k) ^ 2 ∂P) ∂nnvolume := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on (hg2_int i k).integral_prod_right
              ?_ measurableSet_Ioc fun r hr => ?_) ENNReal.toReal_nonneg
          · have hcont_int : Continuous (fun r => ∫ ω, (c i r ω k) ^ 2 ∂P) := by
              refine continuous_of_dominated
                (bound := fun _ => M_c ^ 2)
                (fun r => (((hsm_c i k r).mono (ℱ.le _)).pow 2).aestronglyMeasurable)
                (fun r => .of_forall fun ω => by
                  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                  exact sq_le_sq' (by linarith [abs_nonneg (c i r ω k), hc_bd i r ω k])
                    (hc_bd i r ω k))
                (integrable_const _) (.of_forall fun ω =>
                  (continuous_finsetSum S fun α _ => continuous_const.mul (hw_cont α)).pow 2)
            exact ((hcont_int.continuousOn.const_mul _).integrableOn_compact
              isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
          · have hsm_r : StronglyMeasurable[ℱ r] (fun ω => c i r ω k) :=
              (hsm_c i k r).mono (ℱ.mono (hui_lt hr).le)
            have heq : (fun ω => (g i k r ω) ^ 2) =
                fun ω => (c i r ω k * (β k (min t (u (i + 1))) ω - β k r ω)) ^ 2 := by
              ext ω; dsimp only [g]; rw [min_eq_left hr.2]
            rw [heq, (hβ.isFilteredPreBrownianReal k).integral_sq_mul_sub hr.2 hsm_r, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)
            have hsub : ((min t (u (i + 1)) : ℝ≥0) : ℝ) - (r : ℝ) ≤
                ((min t (u (i + 1)) - min t (u i) : ℝ≥0) : ℝ) := by
              rw [NNReal.coe_sub (min_le_min_left t (dyadicTimeGrid_monotone T m (Nat.le_succ i)))]
              have hr1 : ((min t (u i) : ℝ≥0) : ℝ) < (r : ℝ) := NNReal.coe_lt_coe.mpr hr.1
              dsimp only [u] at hr1 ⊢
              linarith
            exact hsub.trans hstep_le'
      _ = (nnvolume (I_i i)).toReal * ((T : ℝ) / (2 : ℝ) ^ m) *
            ∫ r in I_i i, (∫ ω, (c i r ω k) ^ 2 ∂P) ∂nnvolume := by
          rw [integral_const_mul, mul_assoc]
      _ ≤ ((T : ℝ) / (2 : ℝ) ^ m) ^ 2 * ∫ r in I_i i, (∫ ω, (c i r ω k) ^ 2 ∂P) ∂nnvolume := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hstep_le (by positivity))
            (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
  have hX_orth_lt {i j : ℕ} (hij : i < j) (k l : ℕ) :
      ∫ ω, X i k ω * X j l ω ∂P = 0 := by
    have hprod_int :
        Integrable (fun q : Ω × ℝ≥0 => X i k q.1 * g j l q.2 q.1) (P.prod (μ_i j)) := by
      have hsm : StronglyMeasurable (fun q : Ω × ℝ≥0 => X i k q.1 * g j l q.2 q.1) :=
        (((hX_sm_filt i k).mono (ℱ.le _)).comp_measurable measurable_fst).mul
          ((hg_sm j l).comp_measurable measurable_swap)
      have hdom : Integrable (fun q : Ω × ℝ≥0 =>
          ((X i k q.1) ^ 2 + (g j l q.2 q.1) ^ 2) / 2) (P.prod (μ_i j)) :=
        (((hX_memLp i k).integrable_sq.comp_fst (μ_i j)).add (hg2_int j l)).div_const 2
      refine hdom.mono' hsm.aestronglyMeasurable (.of_forall fun ⟨ω, r⟩ => ?_)
      rw [Real.norm_eq_abs]
      have h1 := two_mul_le_add_sq (|X i k ω|) (|g j l r ω|)
      rw [sq_abs, sq_abs, mul_assoc, ← abs_mul] at h1; linarith
    have hrew (ω : Ω) : X i k ω * X j l ω = ∫ r in I_i j, X i k ω * g j l r ω ∂nnvolume := by
      dsimp only [X]; rw [integral_const_mul]
    simp_rw [hrew]
    rw [integral_integral_swap hprod_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    have hbi_le_r : min t (u (i + 1)) ≤ r :=
      (min_le_min_left t (dyadicTimeGrid_monotone T m (Nat.succ_le_of_lt hij))).trans hr.1.le
    have hsm_pre : StronglyMeasurable[ℱ r] (fun ω => X i k ω * c j r ω l) :=
      ((hX_sm_filt i k).mono (ℱ.mono hbi_le_r)).mul ((hsm_c j l r).mono (ℱ.mono (hui_lt hr).le))
    have heq (ω : Ω) : X i k ω * g j l r ω =
        (X i k ω * c j r ω l) * (β l (min t (u (j + 1))) ω - β l r ω) := by
      dsimp only [g]; rw [min_eq_left hr.2]; ring
    simp_rw [heq]
    exact (hβ.isFilteredPreBrownianReal l).integral_mul_sub_eq_zero hr.2 hsm_pre
  have hX_orth_ne (i : ℕ) {k l : ℕ} (hkl : k ≠ l) :
      ∫ ω, X i k ω * X i l ω ∂P = 0 := by
    have hprod_int : Integrable (fun q : Ω × ℝ≥0 × ℝ≥0 =>
        g i k q.2.1 q.1 * g i l q.2.2 q.1) (P.prod ((μ_i i).prod (μ_i i))) := by
      have hsm : StronglyMeasurable (fun q : Ω × ℝ≥0 × ℝ≥0 =>
          g i k q.2.1 q.1 * g i l q.2.2 q.1) :=
        ((hg_sm i k).comp_measurable
            ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
          ((hg_sm i l).comp_measurable
            ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
      have h1 : Integrable (fun q : Ω × ℝ≥0 × ℝ≥0 => (g i k q.2.1 q.1) ^ 2)
          (P.prod ((μ_i i).prod (μ_i i))) := by
        have hmp := (measurePreserving_prodAssoc (μa := P) (μb := μ_i i) (μc := μ_i i)).symm
        exact (hmp.integrable_comp_emb
          (MeasurableEquiv.prodAssoc (α := Ω) (β := ℝ≥0) (γ := ℝ≥0)).symm.measurableEmbedding).mpr
          ((hg2_int i k).comp_fst (μ_i i))
      have h2 : Integrable (fun q : Ω × ℝ≥0 × ℝ≥0 => (g i l q.2.2 q.1) ^ 2)
          (P.prod ((μ_i i).prod (μ_i i))) := by
        have hmp1 := (MeasurePreserving.id P).prod
          (Measure.measurePreserving_swap (μ := μ_i i) (ν := μ_i i))
        have hmp2 := (measurePreserving_prodAssoc (μa := P) (μb := μ_i i) (μc := μ_i i)).symm
        have hemb : MeasurableEmbedding (fun q : Ω × ℝ≥0 × ℝ≥0 => ((q.1, q.2.2), q.2.1)) :=
          (MeasurableEquiv.prodAssoc (α := Ω) (β := ℝ≥0) (γ := ℝ≥0)).symm.measurableEmbedding.comp
            ((MeasurableEquiv.refl Ω).prodCongr
              (MeasurableEquiv.prodComm (α := ℝ≥0) (β := ℝ≥0))).measurableEmbedding
        exact ((hmp2.comp hmp1).integrable_comp_emb hemb).mpr ((hg2_int i l).comp_fst (μ_i i))
      refine ((h1.add h2).div_const 2).mono' hsm.aestronglyMeasurable
        (.of_forall fun ⟨ω, r, s⟩ => ?_)
      rw [Real.norm_eq_abs]
      have h := two_mul_le_add_sq (|g i k r ω|) (|g i l s ω|)
      rw [sq_abs, sq_abs, mul_assoc, ← abs_mul] at h
      dsimp only [Pi.add_apply]; linarith
    have hrew (ω : Ω) : X i k ω * X i l ω =
        ∫ q : ℝ≥0 × ℝ≥0, g i k q.1 ω * g i l q.2 ω ∂((μ_i i).prod (μ_i i)) := by
      rw [MeasureTheory.integral_prod_mul (f := fun r => g i k r ω) (g := fun s => g i l s ω)]
    simp_rw [hrew]
    rw [integral_integral_swap hprod_int]
    have hinner_zero : ∀ᵐ q ∂((μ_i i).prod (μ_i i)), ∫ ω, g i k q.1 ω * g i l q.2 ω ∂P = 0 := by
      have hae1 : ∀ᵐ q : ℝ≥0 × ℝ≥0 ∂((μ_i i).prod (μ_i i)), q.1 ∈ I_i i :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      have hae2 : ∀ᵐ q : ℝ≥0 × ℝ≥0 ∂((μ_i i).prod (μ_i i)), q.2 ∈ I_i i :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae1, hae2] with ⟨r, s⟩ hr hs
      have haux {k' l' : ℕ} (hne : k' ≠ l') {r' s' : ℝ≥0} (hr' : r' ∈ I_i i) (hs' : s' ∈ I_i i)
          (hrs : r' ≤ s') : ∫ ω, g i k' r' ω * g i l' s' ω ∂P = 0 := by
        have hsm1 : StronglyMeasurable[ℱ s'] (fun ω => c i r' ω k') :=
          (hsm_c i k' r').mono (ℱ.mono ((hui_lt hr').le.trans hrs))
        have hsm2 : StronglyMeasurable[ℱ s'] (fun ω => c i s' ω l') :=
          (hsm_c i l' s').mono (ℱ.mono (hui_lt hs').le)
        have hlp1 : MemLp (fun ω => c i r' ω k') 2 P :=
          (memLp_top_of_bound (hsm1.mono (ℱ.le _)).aestronglyMeasurable M_c
            (.of_forall fun ω => by
              simpa [Real.norm_eq_abs] using hc_bd i r' ω k')).mono_exponent le_top
        have hlp2 : MemLp (fun ω => c i s' ω l') 2 P :=
          (memLp_top_of_bound (hsm2.mono (ℱ.le _)).aestronglyMeasurable M_c
            (.of_forall fun ω => by
              simpa [Real.norm_eq_abs] using hc_bd i s' ω l')).mono_exponent le_top
        have hsplit (ω : Ω) : g i k' r' ω * g i l' s' ω =
            ⟪(β k' (min t (u (i + 1))) ω - β k' s' ω) • c i r' ω k',
              (β l' (min t (u (i + 1))) ω - β l' s' ω) • c i s' ω l'⟫_ℝ +
            (c i r' ω k' * (β k' s' ω - β k' r' ω) * c i s' ω l') *
              (β l' (min t (u (i + 1))) ω - β l' s' ω) := by
          dsimp only [g]; rw [min_eq_left hr'.2, min_eq_left hs'.2]
          simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
          ring
        have hi1 : Integrable (fun ω =>
            ⟪(β k' (min t (u (i + 1))) ω - β k' s' ω) • c i r' ω k',
              (β l' (min t (u (i + 1))) ω - β l' s' ω) • c i s' ω l'⟫_ℝ) P :=
          hβ.integrable_inner_smul_sub k' l' hs'.2 hs'.2 hsm1 hsm2 hlp1 hlp2
        have hsm_mid : StronglyMeasurable[ℱ s']
            (fun ω => c i r' ω k' * (β k' s' ω - β k' r' ω) * c i s' ω l') :=
          (hsm1.mul ((hβ.stronglyAdapted k' s').sub
            ((hβ.stronglyAdapted k').stronglyMeasurable_le hrs))).mul hsm2
        have hlp_mid :
            MemLp (fun ω => c i r' ω k' * (β k' s' ω - β k' r' ω) * c i s' ω l') 2 P := by
          have h1 := (hβ.isFilteredPreBrownianReal k').memLp_mul_sub hrs
            ((hsm_c i k' r').mono (ℱ.mono (hui_lt hr').le))
            ((memLp_top_of_bound ((hsm_c i k' r').mono (ℱ.le _)).aestronglyMeasurable M_c
              (.of_forall fun ω => by
                simpa [Real.norm_eq_abs] using hc_bd i r' ω k')).mono_exponent le_top)
          refine (h1.norm.const_mul M_c).mono' (hsm_mid.mono (ℱ.le _)).aestronglyMeasurable
            (.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm M_c]
          exact mul_le_mul_of_nonneg_left (hc_bd i s' ω l') (abs_nonneg _)
        have hi2 : Integrable (fun ω =>
            (c i r' ω k' * (β k' s' ω - β k' r' ω) * c i s' ω l') *
              (β l' (min t (u (i + 1))) ω - β l' s' ω)) P :=
          ((hβ.isFilteredPreBrownianReal l').memLp_mul_sub hs'.2 hsm_mid hlp_mid).integrable
            one_le_two
        simp_rw [hsplit]
        rw [integral_add hi1 hi2,
          hβ.integral_inner_smul_sub_eq_zero_of_ne (H := ℝ) hne hs'.2 hsm1 hsm2 hlp1 hlp2,
          (hβ.isFilteredPreBrownianReal l').integral_mul_sub_eq_zero hs'.2 hsm_mid, add_zero]
      rcases le_total r s with hrs | hsr
      · exact haux hkl hr hs hrs
      · simpa only [mul_comm] using haux hkl.symm hs hr hsr
    exact integral_eq_zero_of_ae hinner_zero
  have hX_orth (i j k l : ℕ) (hne : (i, k) ≠ (j, l)) : ∫ ω, X i k ω * X j l ω ∂P = 0 := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hX_orth_lt hij k l
    · exact hX_orth_ne i fun h => hne (by rw [h])
    · simpa only [mul_comm] using hX_orth_lt hji l k
  let S_X (ω : Ω) : ℝ := ∑ i ∈ range N, ∑ k ∈ range K, X i k ω
  have hSX_sq_int : Integrable (fun ω => (S_X ω) ^ 2) P :=
    (memLp_finsetSum (range N) fun i _ =>
      memLp_finsetSum (range K) fun k _ => hX_memLp i k).integrable_sq
  have hSX_eq : ∫ ω, (S_X ω) ^ 2 ∂P = ∑ i ∈ range N, ∑ k ∈ range K, ∫ ω, (X i k ω) ^ 2 ∂P := by
    let P_idx : Finset (ℕ × ℕ) := range N ×ˢ range K
    have hrew (ω : Ω) : (S_X ω) ^ 2 =
        ∑ p₁ ∈ P_idx, ∑ p₂ ∈ P_idx, X p₁.1 p₁.2 ω * X p₂.1 p₂.2 ω := by
      dsimp only [S_X, P_idx]
      rw [← Finset.sum_product', sq, Finset.sum_mul_sum]
    simp_rw [hrew]
    rw [MeasureTheory.integral_finsetSum P_idx
      (f := fun p₁ ω => ∑ p₂ ∈ P_idx, X p₁.1 p₁.2 ω * X p₂.1 p₂.2 ω)
      fun p₁ _ => MeasureTheory.integrable_finsetSum P_idx fun p₂ _ =>
        (hX_memLp p₁.1 p₁.2).integrable_mul (hX_memLp p₂.1 p₂.2)]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
    rw [MeasureTheory.integral_finsetSum P_idx
      (f := fun p₂ ω => X p₁.1 p₁.2 ω * X p₂.1 p₂.2 ω) fun p₂ _ =>
        (hX_memLp p₁.1 p₁.2).integrable_mul (hX_memLp p₂.1 p₂.2),
      Finset.sum_eq_single p₁]
    · simp only [sq]
    · intro p₂ _ hne; exact hX_orth p₁.1 p₂.1 p₁.2 p₂.2 (Ne.symm hne)
    · intro hnp; exact absurd hp₁ hnp
  have hlhs_eq : (∫⁻ ω, ‖∑ i ∈ range N, ∑ k ∈ range K,
      ∫ r in I_i i, (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
        cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
        (β k (min t (u (i + 1))) ω - β k r ω) ∂nnvolume‖ₑ ^ (2 : ℝ) ∂P) =
      ENNReal.ofReal (∫ ω, (S_X ω) ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hSX_sq_int (.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun ω => ?_
    have hsum_eq : (∑ i ∈ range N, ∑ k ∈ range K,
      ∫ r in I_i i, (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
        cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) *
        (β k (min t (u (i + 1))) ω - β k r ω) ∂nnvolume) = S_X ω :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => (hX_eq i k ω).symm
    rw [hsum_eq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  rw [hlhs_eq, hSX_eq]
  have hsum_bd : ∑ i ∈ range N, ∑ k ∈ range K, ∫ ω, (X i k ω) ^ 2 ∂P ≤
      ((T : ℝ) / (2 : ℝ) ^ m) ^ 2 * ∑ i ∈ range N, ∑ k ∈ range K,
        ∫ r in I_i i, (∫ ω, (c i r ω k) ^ 2 ∂P) ∂nnvolume := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hX_diag i k
  refine (ENNReal.ofReal_le_ofReal hsum_bd).trans ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  let K_t (s : ℝ≥0) (y : E) : ℝ :=
    (Set.Ioc (0 : ℝ≥0) t).indicator
      (fun r => cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) s
  have hKt_am := aestronglyMeasurable_cutEtaDeriv_prod htT hδ0 hδ1 hε hψ hcψ hχ r_idx
  have hKt_L1 (s : ℝ≥0) (_ : s ∈ Set.Ioc (0 : ℝ≥0) T) :
      ∫⁻ y : E, ‖K_t s y‖ₑ ∂volume ≤ ENNReal.ofReal K₁ := by
    by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) t
    · simp only [K_t, Set.indicator_of_mem hs]
      exact (cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx (hmem s hs.2)).1
    · simp [K_t, Set.indicator_of_notMem hs]
  have hKt_bdd (s : ℝ≥0) (_ : s ∈ Set.Ioc (0 : ℝ≥0) T) (y : E) :
      ‖K_t s y‖ₑ ≤ ENNReal.ofReal K₂ := by
    by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) t
    · simp only [K_t, Set.indicator_of_mem hs, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal
        ((cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx (hmem s hs.2)).2 y)
    · simp [K_t, Set.indicator_of_notMem hs]
  have hH_sm (k : ℕ) : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × E => spatialElemField u N K h S a q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)) :=
    (spatialElemField_joint_stronglyMeasurable
      (fun i _ k _ α _ => (ha_sm i k α).mono (ℱ.le _)) k).aestronglyMeasurable
  refine le_trans ?_ (lintegral_enorm_ell2_pair_sq_le hp hKt_am hKt_L1 hKt_bdd hH_sm)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _]
  have hpair_eq (i : ℕ) (hi : i ∈ range N) (k : ℕ) (hk : k ∈ range K) (ω : Ω)
      {r : ℝ≥0} (hr : r ∈ I_i i) :
      ENNReal.ofReal ((c i r ω k) ^ 2) =
        ‖∫ y : E, spatialElemField u N K h S a r ω k y * K_t r y‖ₑ ^ (2 : ℝ) := by
    have hr0t : r ∈ Set.Ioc (0 : ℝ≥0) t := ⟨zero_le.trans_lt hr.1, hr.2.trans (min_le_left t _)⟩
    have hru : r ∈ Set.Ioc (u i) (u (i + 1)) := ⟨hui_lt hr, hr.2.trans (min_le_right t _)⟩
    have hsf (y : E) : spatialElemField u N K h S a r ω k y =
        ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y := by
      rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def,
        ite_eq_left (mem_range.mp hk)]
      rw [Finset.sum_eq_single i]
      · rw [Set.indicator_of_mem hru]
      · intro j _ hji; rw [Set.indicator_of_notMem (dyadic_Ioc_disjoint hji hru)]
      · intro hni; exact absurd hi hni
    have heq : (∫ y : E, spatialElemField u N K h S a r ω k y * K_t r y) = c i r ω k := by
      simp only [K_t, Set.indicator_of_mem hr0t]
      rw [← hc_eq i r hr0t.2 ω k]
      exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [hsf y])
    rw [heq, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hterm_eq (i : ℕ) (hi : i ∈ range N) :
      ENNReal.ofReal (∑ k ∈ range K, ∫ r in I_i i, (∫ ω, (c i r ω k) ^ 2 ∂P) ∂nnvolume) =
      ∫⁻ ω, ∫⁻ r in I_i i,
        (∑ k ∈ range K, ‖∫ y : E, spatialElemField u N K h S a r ω k y * K_t r y‖ₑ ^ (2 : ℝ))
          ∂nnvolume ∂P := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ =>
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _]
    have hc2_int (k : ℕ) :
        Integrable (fun q : ℝ≥0 × Ω => (c i q.1 q.2 k) ^ 2) ((μ_i i).prod P) := by
      have hsm : StronglyMeasurable (fun q : ℝ≥0 × Ω => (c i q.1 q.2 k) ^ 2) :=
        (stronglyMeasurable_uncurry_of_continuous (fun r => (hsm_c i k r).mono (ℱ.le _))
          (fun ω => continuous_finsetSum S fun α _ => continuous_const.mul (hw_cont α))).pow 2
      exact (integrable_const (M_c ^ 2)).mono' hsm.aestronglyMeasurable (.of_forall fun ⟨r, ω⟩ => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (c i r ω k), hc_bd i r ω k]) (hc_bd i r ω k))
    have hk_eq (k : ℕ) (hk : k ∈ range K) :
        ENNReal.ofReal (∫ r in I_i i, (∫ ω, (c i r ω k) ^ 2 ∂P) ∂nnvolume) =
        ∫⁻ ω, ∫⁻ r in I_i i, ‖∫ y : E, spatialElemField u N K h S a r ω k y * K_t r y‖ₑ ^ (2 : ℝ)
          ∂nnvolume ∂P := by
      rw [integral_integral_swap (hc2_int k),
        ofReal_integral_eq_lintegral_ofReal (hc2_int k).integral_prod_right
          (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
      refine lintegral_congr fun ω => ?_
      have hc2_ω : IntegrableOn (fun r => (c i r ω k) ^ 2) (I_i i) nnvolume :=
        (integrableOn_const (C := M_c ^ 2)
          (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).mono'
          ((continuous_finsetSum S fun α _ =>
            continuous_const.mul (hw_cont α)).pow 2).aestronglyMeasurable.restrict
          (.of_forall fun r => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (c i r ω k), hc_bd i r ω k])
              (hc_bd i r ω k))
      rw [ofReal_integral_eq_lintegral_ofReal hc2_ω (.of_forall fun _ => sq_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun r hr => hpair_eq i hi k hk ω hr
    have ham_k (k : ℕ) (hk : k ∈ range K) : AEMeasurable
        (fun ω => ∫⁻ r in I_i i,
          ‖∫ y : E, spatialElemField u N K h S a r ω k y * K_t r y‖ₑ ^ (2 : ℝ) ∂nnvolume) P :=
      ((((stronglyMeasurable_uncurry_of_continuous (fun r => (hsm_c i k r).mono (ℱ.le _))
        (fun ω => continuous_finsetSum S fun α _ => continuous_const.mul (hw_cont α))).pow 2
        ).comp_measurable measurable_swap).measurable.ennreal_ofReal.aemeasurable
          |>.lintegral_prod_right'
        ).congr (.of_forall fun ω => setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
          hpair_eq i hi k hk ω hr)
    rw [Finset.sum_congr rfl hk_eq, ← lintegral_finsetSum' (range K) ham_k]
    refine lintegral_congr fun ω => ?_
    have ham_r (k : ℕ) (hk : k ∈ range K) : AEMeasurable
        (fun r => ‖∫ y : E, spatialElemField u N K h S a r ω k y * K_t r y‖ₑ ^ (2 : ℝ))
        (μ_i i) :=
      (((continuous_finsetSum S fun α _ =>
        continuous_const.mul (hw_cont α)).pow 2).measurable.ennreal_ofReal.aemeasurable).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => hpair_eq i hi k hk ω hr)
    rw [← lintegral_finsetSum' (range K) ham_r]
  have ham_i (i : ℕ) (hi : i ∈ range N) : AEMeasurable
      (fun ω => ∫⁻ r in I_i i,
        (∑ k ∈ range K, ‖∫ y : E, spatialElemField u N K h S a r ω k y * K_t r y‖ₑ ^ (2 : ℝ))
          ∂nnvolume) P := by
    have hsm_sum : AEMeasurable (fun q : Ω × ℝ≥0 =>
        ∑ k ∈ range K, ENNReal.ofReal ((c i q.2 q.1 k) ^ 2)) (P.prod (μ_i i)) :=
      Finset.aemeasurable_fun_sum (range K) fun k _ =>
        (((stronglyMeasurable_uncurry_of_continuous (fun r => (hsm_c i k r).mono (ℱ.le _))
          (fun ω => continuous_finsetSum S fun α _ => continuous_const.mul (hw_cont α))).pow 2
          ).comp_measurable measurable_swap).measurable.ennreal_ofReal.aemeasurable
    exact hsm_sum.lintegral_prod_right'.congr (.of_forall fun ω =>
      setLIntegral_congr_fun measurableSet_Ioc fun r hr =>
        Finset.sum_congr rfl fun k hk => hpair_eq i hi k hk ω hr)
  have hsum_Ioc (f : ℝ≥0 → ℝ≥0∞) :
      ∑ i ∈ range N, ∫⁻ r in I_i i, f r ∂nnvolume = ∫⁻ r in Set.Ioc (0 : ℝ≥0) t, f r ∂nnvolume := by
    have hind (j : ℕ) :
        ∑ i ∈ range j, ∫⁻ r in I_i i, f r ∂nnvolume =
          ∫⁻ r in Set.Ioc (0 : ℝ≥0) (min t (u j)), f r ∂nnvolume := by
      induction j with
      | zero => simp [u]
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) (min t (u j))) (I_i j) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.1
        rw [← lintegral_union measurableSet_Ioc hdisj,
          Set.Ioc_union_Ioc_eq_Ioc zero_le
            (min_le_min_left t (dyadicTimeGrid_monotone T m (Nat.le_succ j)))]
    simpa [u, N, dyadicTimeGrid_end, min_eq_left htT] using hind N
  rw [Finset.sum_congr rfl hterm_eq, ← lintegral_finsetSum' (range N) ham_i]
  refine lintegral_mono fun ω => (hsum_Ioc _).le.trans ?_
  refine (lintegral_mono fun r => sum_le_tsum (range K)).trans ?_
  exact lintegral_mono_set (Set.Ioc_subset_Ioc_right htT)

private lemma finset_sum_rpow_two_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ (2 : ℝ) ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, f i ^ (2 : ℝ) := by
  by_cases htop : ∃ i ∈ s, f i = ⊤
  · rcases htop with ⟨i₀, hi₀, hfi₀⟩
    have hcard : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i₀, hi₀⟩)
    have hsum : ∑ i ∈ s, f i ^ (2 : ℝ) = ⊤ :=
      top_unique ((by rw [hfi₀, ENNReal.top_rpow_of_pos two_pos] : ⊤ = f i₀ ^ (2 : ℝ)).trans_le
        (Finset.single_le_sum (f := fun i => f i ^ (2 : ℝ)) (fun _ _ => bot_le) hi₀))
    rw [hsum, ENNReal.mul_top hcard]; exact le_top
  · push Not at htop
    have hconv (i : ι) (hi : i ∈ s) : f i = ENNReal.ofReal (f i).toReal :=
      (ENNReal.ofReal_toReal (htop i hi)).symm
    have hsum_eq : ∑ i ∈ s, f i = ENNReal.ofReal (∑ i ∈ s, (f i).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl hconv
    have hsq_eq : ∑ i ∈ s, f i ^ (2 : ℝ) = ENNReal.ofReal (∑ i ∈ s, (f i).toReal ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun i hi => ?_
      conv_lhs => rw [hconv i hi]
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsum_eq, hsq_eq,
      ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => (f i).toReal))

/-- Joint strong measurability in `(r, ω)` of an elementary cylindrical stochastic integral
against a fixed `cutEta` spatial test kernel. -/
theorem stronglyMeasurable_cylElemCutEta {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : @Measure Ω mΩ} {T : ℝ≥0} {δ ε C_χ α_χ h v : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    (r_idx m K : ℕ) (hv : v ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε))
    (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    (ha_sm : ∀ i k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m i)] (fun ω => a i ω k α)) :
    StronglyMeasurable (fun q : ℝ≥0 × Ω =>
      cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
        (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            cutEta δ (χ r_idx) ψ v y) q.1 q.2) := by
  let u := dyadicTimeGrid T m
  let N := 2 ^ m
  refine stronglyMeasurable_uncurry_of_continuous (fun r : ℝ≥0 => ?_)
    (fun ω => continuous_cylElemIntegral (fun k => hβ_cont k ω) (u := u) (n := N) (K := K))
  have hrew : (fun ω => cylElemIntegral β u N K
        (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            cutEta δ (χ r_idx) ψ v y) r ω) =
      fun ω => ∑ i ∈ range N, ∑ k ∈ range K,
        (∫ y : EuclideanSpace ℝ (Fin d),
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            cutEta δ (χ r_idx) ψ v y) *
        (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω) :=
    funext fun ω => cylElemIntegral_def ..
  change StronglyMeasurable (fun ω => cylElemIntegral β u N K _ r ω)
  rw [hrew]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
  have hcoef : StronglyMeasurable (fun ω => ∫ y : EuclideanSpace ℝ (Fin d),
      (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
        cutEta δ (χ r_idx) ψ v y) :=
    ((Finset.stronglyMeasurable_fun_sum S fun α _ =>
      ((ha_sm i k α).mono (ℱ.le _)).comp_measurable measurable_fst |>.indicator
        ((measurableSet_spatialBox h α).preimage measurable_snd)).mul
      ((continuous_cutEta hδ0 hδ1 hχ r_idx hv).stronglyMeasurable.comp_measurable
        measurable_snd)).integral_prod_right'
  exact hcoef.mul
    (((hβ.stronglyAdapted k _).mono (ℱ.le _)).sub ((hβ.stronglyAdapted k _).mono (ℱ.le _)))

/-- Joint strong measurability in `(r, ω)` of the box-expanded elementary cylindrical stochastic
integral against the time-derivative test kernel `cutEtaDeriv`. -/
theorem stronglyMeasurable_cylElemCutEtaDeriv {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : @Measure Ω mΩ} {T t : ℝ≥0} (htT : t ≤ T) {δ ε C_χ α_χ h : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    (r_idx m K : ℕ) (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    (ha_sm : ∀ i k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m i)] (fun ω => a i ω k α)) :
    StronglyMeasurable (fun q : ℝ≥0 × Ω =>
      cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
        (fun i ω k => ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
          cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (q.1 : ℝ)) 0 + ε) y ∂volume) q.1 q.2) := by
  let u := dyadicTimeGrid T m
  let N := 2 ^ m
  have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  refine stronglyMeasurable_uncurry_of_continuous
    (f := fun (r : ℝ≥0) (ω : Ω) => cylElemIntegral β u N K
      (fun i ω k => ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
        cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y ∂volume) r ω)
    (fun r : ℝ≥0 => ?_) (fun ω => ?_)
  · have hrew : (fun ω => cylElemIntegral β u N K
          (fun i ω k => ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
            cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y ∂volume) r ω) =
        fun ω => ∑ i ∈ range N, ∑ k ∈ range K,
          (∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
            cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y ∂volume) *
          (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω) :=
      funext fun ω => cylElemIntegral_def ..
    change StronglyMeasurable (fun ω => cylElemIntegral β u N K _ r ω)
    rw [hrew]
    exact Finset.stronglyMeasurable_fun_sum _ fun i _ =>
      Finset.stronglyMeasurable_fun_sum _ fun k _ =>
        (Finset.stronglyMeasurable_fun_sum S fun α _ =>
          ((ha_sm i k α).mono (ℱ.le _)).mul_const _).mul
        (((hβ.stronglyAdapted k _).mono (ℱ.le _)).sub ((hβ.stronglyAdapted k _).mono (ℱ.le _)))
  · have hrew : (fun r : ℝ≥0 => cylElemIntegral β u N K
          (fun i ω k => ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
            cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y ∂volume) r ω) =
        fun r : ℝ≥0 => ∑ i ∈ range N, ∑ k ∈ range K,
          (∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
            cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y ∂volume) *
          (β k (min r (u (i + 1))) ω - β k (min r (u i)) ω) :=
      funext fun r => cylElemIntegral_def ..
    change Continuous (fun r : ℝ≥0 => cylElemIntegral β u N K _ r ω)
    rw [hrew]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
    refine (continuous_finsetSum S fun α _ => continuous_const.mul ?_).mul
      (((hβ_cont k ω).comp (continuous_id.min continuous_const)).sub
        ((hβ_cont k ω).comp (continuous_id.min continuous_const)))
    have h1 := continuousOn_boxIntegral_cutEtaDeriv hδ0 hδ1 hh hψ hcψ (half_pos hε) hχ r_idx α
    refine h1.comp_continuous
      (((continuous_const.sub NNReal.continuous_coe).max continuous_const).add continuous_const)
      fun r => ?_
    have hmax : max ((t : ℝ) - (r : ℝ)) 0 ≤ (T : ℝ) :=
      max_le (by linarith [NNReal.coe_nonneg r]) (NNReal.coe_nonneg T)
    exact ⟨by linarith [le_max_right ((t : ℝ) - (r : ℝ)) 0], by linarith⟩


/-- `L²` Taylor-remainder bound for the weak time-averaging approximation. -/
theorem term2b_taylor_bound {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : @Measure Ω mΩ} {T t : ℝ≥0} (ht0 : 0 < t) (htT : t ≤ T) {p δ ε C_χ α_χ h : ℝ}
    (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hh : 0 < h)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hχ : IsHeatCutoffSeq ψ (ε / 2) ((T : ℝ) + 2 * ε) C_χ α_χ χ)
    (r_idx m K M : ℕ) (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    (ha_sm : ∀ i k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m i)] (fun ω => a i ω k α))
    (ha_bdd : ∃ M_a : ℝ, ∀ i ω k α, |a i ω k α| ≤ M_a) :
    let E := EuclideanSpace ℝ (Fin d)
    let u := dyadicTimeGrid T m
    let N := 2 ^ m
    let J_phi (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ := cylElemIntegral β u N K
      (fun i ω k => ∫ y : E,
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEta δ (χ r_idx) ψ ((t : ℝ) - (weakTimeGrid t M j : ℝ) + ε) y) r ω
    let J' (r : ℝ≥0) (ω : Ω) : ℝ := cylElemIntegral β u N K
      (fun i ω k => ∫ y : E,
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) r ω
    let I_R : ℝ := ∫ z : E, |besselDualityKernel δ z|
    let I_G : ℝ := ∫ z : E, Real.exp (-α_χ * ‖z‖ ^ 2)
    let Δ_M : ℝ := (t : ℝ) / ((M + 1 : ℕ) : ℝ)
    let K₁' : ℝ := 6 * C_χ * I_R * I_G * Δ_M
    let K₂' : ℝ := 6 * C_χ * I_R * Δ_M
    ∫⁻ ω, ‖weakTimeAvgOp t M (fun j r => J_phi j r ω) -
        (J_phi (M + 1) t ω + ∫ r in Set.Ioc (0 : ℝ≥0) t, J' r ω ∂nnvolume)‖ₑ ^ (2 : ℝ) ∂P ≤
      ENNReal.ofReal ((t : ℝ) ^ 2) *
        (ENNReal.ofReal (bdgConst 2) *
          (ENNReal.ofReal K₁' *
            (ENNReal.ofReal ((T : ℝ) * K₁') ^ (p / 2 - 1) * ENNReal.ofReal K₂' *
              ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
                (∑' k : ℕ, ‖spatialElemField u N K h S a s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                  ∂volume ∂nnvolume ∂P) ^ (2 / p))) := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  intro E u N J_phi J' I_R I_G Δ_M K₁' K₂'
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht0
  have ht_le : (t : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr htT
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hΔ_pos : 0 < Δ_M := div_pos ht_pos hM1_pos
  let cM : ℝ := ((M + 1 : ℕ) : ℝ) / (t : ℝ)
  have hcM_pos : 0 < cM := div_pos hM1_pos ht_pos
  have hcM_Δ : cM * Δ_M = 1 := by dsimp only [cM, Δ_M]; field_simp [ht_pos.ne', hM1_pos.ne']
  have hG_int : Integrable (fun z : E => Real.exp (-α_χ * ‖z‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sq hχ.2.1
  have hIG_nn : 0 ≤ I_G := integral_nonneg fun _ => (Real.exp_pos _).le
  have hIR_nn : 0 ≤ I_R := integral_nonneg fun _ => abs_nonneg _
  have hR_int : Integrable (besselDualityKernel δ : E → ℝ) volume :=
    integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hmem_s (j : ℕ) (hj : j ≤ M + 1) :
      (t : ℝ) - (weakTimeGrid t M j : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith [NNReal.coe_le_coe.mpr (weakTimeGrid_le t M hj)],
      by linarith [NNReal.coe_nonneg (weakTimeGrid t M j)]⟩
  have hmem_r (r : ℝ≥0) (hr : r ≤ t) :
      (t : ℝ) - (r : ℝ) + ε ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε) :=
    ⟨by linarith [NNReal.coe_le_coe.mpr hr], by linarith [NNReal.coe_nonneg r]⟩
  let I_j (j : ℕ) : Set ℝ≥0 := Set.Ioc (weakTimeGrid t M j) (weakTimeGrid t M (j + 1))
  let F_j (j : ℕ) (r : ℝ≥0) (ω : Ω) : ℝ :=
    cM * (J_phi (j + 1) r ω - J_phi j r ω) + J' r ω
  have hdiff_eq (ω : Ω) :
      weakTimeAvgOp t M (fun j r => J_phi j r ω) -
        (J_phi (M + 1) t ω + ∫ r in Set.Ioc (0 : ℝ≥0) t, J' r ω ∂nnvolume) =
      -(∑ j ∈ range (M + 1), ∫ r in I_j j, F_j j r ω ∂nnvolume) := by
    have hJ'_int : IntegrableOn (fun r => J' r ω) (Set.Ioc (0 : ℝ≥0) t) nnvolume :=
      (ftc_elem_identity htT hδ0 hδ1 hε hh hψ hcψ hχ r_idx m K M S a hβ_cont ω).1
    have hsplit := setIntegral_Ioc_eq_sum_weakTimeGrid M hJ'_int
    have hJphi_int (j : ℕ) :
        IntegrableOn (fun r => J_phi j r ω) (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
      have hc : Continuous (fun r => J_phi j r ω) :=
        continuous_cylElemIntegral (fun k => hβ_cont k ω) (u := u) (n := N) (K := K)
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [weakTimeAvgOp_def, hsplit]
    have hsum_eq :
        (∑ j ∈ range (M + 1), cM * ∫ r in I_j j, (J_phi (j + 1) r ω - J_phi j r ω) ∂nnvolume) +
          (∑ j ∈ range (M + 1), ∫ r in I_j j, J' r ω ∂nnvolume) =
        ∑ j ∈ range (M + 1), ∫ r in I_j j, F_j j r ω ∂nnvolume := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hsub : I_j j ⊆ Set.Ioc (0 : ℝ≥0) t :=
        Set.Ioc_subset_Ioc zero_le (weakTimeGrid_le t M (Nat.succ_le_of_lt (mem_range.mp hj)))
      have h1_int : IntegrableOn (fun r => cM * (J_phi (j + 1) r ω - J_phi j r ω))
          (I_j j) nnvolume :=
        (((hJphi_int (j + 1)).sub (hJphi_int j)).mono_set hsub).const_mul cM
      rw [← integral_const_mul, ← integral_add h1_int (hJ'_int.mono_set hsub)]
    linarith
  have hF_eval (j : ℕ) (hj : j ∈ range (M + 1)) (r : ℝ≥0) (hr : r ∈ I_j j) (ω : Ω) :
      let u0 := (t : ℝ) - (weakTimeGrid t M j : ℝ) + ε
      let u1 := (t : ℝ) - (weakTimeGrid t M (j + 1) : ℝ) + ε
      let errTwo (z : E) : ℝ :=
        cM * (cutTwoSubLap (χ r_idx) ψ u1 z - cutTwoSubLap (χ r_idx) ψ u0 z) +
          cutTwoSubLapDeriv (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) z
      let errEta : E → ℝ := besselDualityKernel δ ⋆ errTwo
      F_j j r ω = cylElemIntegral β u N K (fun i ω k =>
        ∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * errEta y) r ω := by
    intro u0 u1 errTwo errEta
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
    have hrt : r ≤ t := hr.2.trans (weakTimeGrid_le t M hj1)
    have hu0 := hmem_s j hj0
    have hu1 := hmem_s (j + 1) hj1
    have hur := hmem_r r hrt
    have hint_tsl (v : ℝ) (hv : v ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) :
        Integrable (cutTwoSubLap (χ r_idx) ψ v) volume :=
      (hG_int.const_mul (3 * C_χ)).mono' (continuous_cutTwoSubLap hχ r_idx hv).aestronglyMeasurable
        (.of_forall fun z => by simpa [Real.norm_eq_abs] using abs_cutTwoSubLap_le hχ r_idx hv z)
    have hbd_tsl (v : ℝ) (hv : v ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) (z : E) :
        |cutTwoSubLap (χ r_idx) ψ v z| ≤ 3 * C_χ :=
      (abs_cutTwoSubLap_le hχ r_idx hv z).trans (by
        simpa using mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])) (by linarith [hχ.1]))
    have hη_bd (v : ℝ) (hv : v ∈ Set.Icc (ε / 2) ((T : ℝ) + 2 * ε)) (y : E) :
        |cutEta δ (χ r_idx) ψ v y| ≤ 3 * C_χ * I_R :=
      ((besselDualityKernel_conv_bounds hδ0 hδ1 (hint_tsl v hv) (hbd_tsl v hv)).2.2 y).trans_eq
        (by ring)
    have hηd_bd (y : E) : |cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y| ≤ 3 * C_χ * I_R :=
      (cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hur).2 y
    have herr_lin (y : E) :
        cM * (cutEta δ (χ r_idx) ψ u1 y - cutEta δ (χ r_idx) ψ u0 y) +
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y = errEta y := by
      have hi1 : Integrable (fun z : E =>
          besselDualityKernel δ z * cutTwoSubLap (χ r_idx) ψ u1 (y - z)) volume :=
        (hR_int.norm.const_mul (3 * C_χ)).mono'
          (hR_int.aestronglyMeasurable.mul
            ((continuous_cutTwoSubLap hχ r_idx hu1).comp (continuous_const.sub continuous_id)
              ).aestronglyMeasurable)
          (.of_forall fun z => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (3 * C_χ)]
            exact mul_le_mul_of_nonneg_left (hbd_tsl u1 hu1 _) (abs_nonneg _))
      have hi0 : Integrable (fun z : E =>
          besselDualityKernel δ z * cutTwoSubLap (χ r_idx) ψ u0 (y - z)) volume :=
        (hR_int.norm.const_mul (3 * C_χ)).mono'
          (hR_int.aestronglyMeasurable.mul
            ((continuous_cutTwoSubLap hχ r_idx hu0).comp (continuous_const.sub continuous_id)
              ).aestronglyMeasurable)
          (.of_forall fun z => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (3 * C_χ)]
            exact mul_le_mul_of_nonneg_left (hbd_tsl u0 hu0 _) (abs_nonneg _))
      have hid : Integrable (fun z : E =>
          besselDualityKernel δ z *
            cutTwoSubLapDeriv (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) (y - z)) volume :=
        (hR_int.norm.const_mul (3 * C_χ)).mono'
          (hR_int.aestronglyMeasurable.mul
            ((continuous_cutTwoSubLapDeriv hψ hcψ (half_pos hε) hχ r_idx hur).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (.of_forall fun z => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm (3 * C_χ)]
            have hpt := (hχ.2.2.2 r_idx _ hur).2.2.2.2.2.2.2 (y - z)
            have hbd :
                |cutTwoSubLapDeriv (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) (y - z)| ≤ 3 * C_χ := by
              rw [cutTwoSubLapDeriv_def]
              have h1 := hpt.2.2.2.2.2.2.1
              have h2 := hpt.2.2.2.2.2.2.2.2.1
              have he : Real.exp (-α_χ * ‖y - z‖ ^ 2) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖y - z‖])
              have htri := abs_sub (2 * (χ r_idx (y - z) *
                (heatKernel ((t : ℝ) - (r : ℝ) + ε) ⋆ Δ ψ) (y - z)))
                (heatCutoffLapDeriv (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) (y - z))
              rw [abs_mul, abs_two] at htri
              nlinarith [hχ.1, Real.exp_pos (-α_χ * ‖y - z‖ ^ 2)]
            exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _))
      rw [cutEta_def, cutEta_def, cutEtaDeriv_def]
      simp only [errEta, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hi_diff : Integrable (fun z : E =>
          cM * (besselDualityKernel δ z * cutTwoSubLap (χ r_idx) ψ u1 (y - z) -
            besselDualityKernel δ z * cutTwoSubLap (χ r_idx) ψ u0 (y - z))) volume :=
        (hi1.sub hi0).const_mul cM
      rw [← integral_sub hi1 hi0, ← integral_const_mul, ← integral_add hi_diff hid]
      refine integral_congr_ae (.of_forall fun z => ?_)
      dsimp only [errTwo]; ring
    dsimp only [F_j, J_phi, J']
    rw [cylElemIntegral_def, cylElemIntegral_def, cylElemIntegral_def, cylElemIntegral_def,
      ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hb1 := (boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α)
      (continuous_cutEta hδ0 hδ1 hχ r_idx hu1).aestronglyMeasurable (hη_bd u1 hu1)).1
    have hb0 := (boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α)
      (continuous_cutEta hδ0 hδ1 hχ r_idx hu0).aestronglyMeasurable (hη_bd u0 hu0)).1
    have hbd := (boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α)
      (continuous_cutEtaDeriv hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hur).aestronglyMeasurable
      hηd_bd).1
    have hcoef :
        cM * ((∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            cutEta δ (χ r_idx) ψ u1 y) -
          (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            cutEta δ (χ r_idx) ψ u0 y)) +
        (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
          cutEtaDeriv δ (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) y) =
        ∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * errEta y := by
      have hb_diff : Integrable (fun y : E =>
          cM * ((∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
              cutEta δ (χ r_idx) ψ u1 y -
            (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
              cutEta δ (χ r_idx) ψ u0 y)) volume :=
        (hb1.sub hb0).const_mul cM
      rw [← integral_sub hb1 hb0, ← integral_const_mul, ← integral_add hb_diff hbd]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only; rw [← herr_lin y]; ring
    rw [← hcoef]; ring
  have hF_l2 (j : ℕ) (hj : j ∈ range (M + 1)) (r : ℝ≥0) (hr : r ∈ I_j j) :
      ∫⁻ ω, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal (bdgConst 2) *
          (ENNReal.ofReal K₁' *
            (ENNReal.ofReal ((T : ℝ) * K₁') ^ (p / 2 - 1) * ENNReal.ofReal K₂' *
              ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
                (∑' k : ℕ, ‖spatialElemField u N K h S a s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                  ∂volume ∂nnvolume ∂P) ^ (2 / p)) := by
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
    have hrt : r ≤ t := hr.2.trans (weakTimeGrid_le t M hj1)
    have hu0 := hmem_s j hj0
    have hu1 := hmem_s (j + 1) hj1
    have hur := hmem_r r hrt
    let u0 := (t : ℝ) - (weakTimeGrid t M j : ℝ) + ε
    let u1 := (t : ℝ) - (weakTimeGrid t M (j + 1) : ℝ) + ε
    let errTwo (z : E) : ℝ :=
      cM * (cutTwoSubLap (χ r_idx) ψ u1 z - cutTwoSubLap (χ r_idx) ψ u0 z) +
        cutTwoSubLapDeriv (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) z
    let errEta : E → ℝ := besselDualityKernel δ ⋆ errTwo
    have hu_diff : u1 - u0 = -Δ_M := by
      dsimp only [u0, u1, Δ_M]
      linarith [weakTimeGrid_succ_sub_coe t M j]
    have herrTwo_bd (z : E) : |errTwo z| ≤ 6 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * Δ_M := by
      have h1 := abs_cutTwoSubLap_taylor_le hχ r_idx hu1 hu0 z
      have h2 := abs_cutTwoSubLapDeriv_sub_le hχ r_idx hur hu0 z
      have habs1 : |u1 - u0| = Δ_M := by rw [hu_diff, abs_neg, abs_of_pos hΔ_pos]
      have habs2 : |((t : ℝ) - (r : ℝ) + ε) - u0| ≤ Δ_M := by
        have hsub : ((t : ℝ) - (r : ℝ) + ε) - u0 = -((r : ℝ) - (weakTimeGrid t M j : ℝ)) := by
          dsimp only [u0]; ring
        rw [hsub, abs_neg, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hr.1.le))]
        have hle : (r : ℝ) ≤ (weakTimeGrid t M (j + 1) : ℝ) := NNReal.coe_le_coe.mpr hr.2
        linarith [weakTimeGrid_succ_sub_coe t M j]
      rw [habs1] at h1
      have hrew : errTwo z =
          cM * ((cutTwoSubLap (χ r_idx) ψ u1 z - cutTwoSubLap (χ r_idx) ψ u0 z) -
            (u1 - u0) * cutTwoSubLapDeriv (χ r_idx) ψ u0 z) +
          (cutTwoSubLapDeriv (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) z -
            cutTwoSubLapDeriv (χ r_idx) ψ u0 z) := by
        have hcm : cM * (u1 - u0) = -1 := by rw [hu_diff, mul_neg, hcM_Δ]
        set a1 := cutTwoSubLap (χ r_idx) ψ u1 z
        set a0 := cutTwoSubLap (χ r_idx) ψ u0 z
        set d0 := cutTwoSubLapDeriv (χ r_idx) ψ u0 z
        set dr := cutTwoSubLapDeriv (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) z
        change cM * (a1 - a0) + dr = cM * ((a1 - a0) - (u1 - u0) * d0) + (dr - d0)
        calc cM * (a1 - a0) + dr
            = cM * (a1 - a0) - (cM * (u1 - u0)) * d0 + (dr - d0) := by rw [hcm]; ring
          _ = cM * ((a1 - a0) - (u1 - u0) * d0) + (dr - d0) := by ring
      rw [hrew]
      have hterm1 : |cM * ((cutTwoSubLap (χ r_idx) ψ u1 z - cutTwoSubLap (χ r_idx) ψ u0 z) -
          (u1 - u0) * cutTwoSubLapDeriv (χ r_idx) ψ u0 z)| ≤
          3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * Δ_M := by
        rw [abs_mul, abs_of_pos hcM_pos]
        calc cM * |(cutTwoSubLap (χ r_idx) ψ u1 z - cutTwoSubLap (χ r_idx) ψ u0 z) -
              (u1 - u0) * cutTwoSubLapDeriv (χ r_idx) ψ u0 z|
            ≤ cM * (3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * Δ_M ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hcM_pos.le
          _ = (cM * Δ_M) * (3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * Δ_M) := by ring
          _ = 3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * Δ_M := by rw [hcM_Δ, one_mul]
      have hterm2 : |cutTwoSubLapDeriv (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) z -
          cutTwoSubLapDeriv (χ r_idx) ψ u0 z| ≤
          3 * C_χ * Real.exp (-α_χ * ‖z‖ ^ 2) * Δ_M :=
        h2.trans (mul_le_mul_of_nonneg_left habs2
          (mul_nonneg (by linarith [hχ.1]) (Real.exp_pos _).le))
      linarith [abs_add_le
        (cM * ((cutTwoSubLap (χ r_idx) ψ u1 z - cutTwoSubLap (χ r_idx) ψ u0 z) -
          (u1 - u0) * cutTwoSubLapDeriv (χ r_idx) ψ u0 z))
        (cutTwoSubLapDeriv (χ r_idx) ψ ((t : ℝ) - (r : ℝ) + ε) z -
          cutTwoSubLapDeriv (χ r_idx) ψ u0 z)]
    have herrTwo_cont : Continuous errTwo :=
      (continuous_const.mul
        ((continuous_cutTwoSubLap hχ r_idx hu1).sub (continuous_cutTwoSubLap hχ r_idx hu0))).add
        (continuous_cutTwoSubLapDeriv hψ hcψ (half_pos hε) hχ r_idx hur)
    have herrTwo_int : Integrable errTwo volume :=
      ((hG_int.const_mul (6 * C_χ * Δ_M)).mono' herrTwo_cont.aestronglyMeasurable
        (.of_forall fun z => by
          rw [Real.norm_eq_abs]; exact (herrTwo_bd z).trans_eq (by ring)))
    have herrTwo_unif (z : E) : |errTwo z| ≤ 6 * C_χ * Δ_M :=
      (herrTwo_bd z).trans (by
        have he : Real.exp (-α_χ * ‖z‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hχ.2.1, sq_nonneg ‖z‖])
        have hnn : 0 ≤ 6 * C_χ * Δ_M := by linarith [mul_pos hχ.1 hΔ_pos]
        nlinarith)
    have hconv := besselDualityKernel_conv_bounds hδ0 hδ1 herrTwo_int herrTwo_unif
    have herrTwo_L1 : ∫ z : E, |errTwo z| ≤ 6 * C_χ * Δ_M * I_G := by
      have h1 : ∫ z : E, |errTwo z| ≤ ∫ z : E, (6 * C_χ * Δ_M) * Real.exp (-α_χ * ‖z‖ ^ 2) :=
        integral_mono herrTwo_int.abs (hG_int.const_mul _) fun z =>
          (herrTwo_bd z).trans_eq (by ring)
      exact h1.trans_eq (integral_const_mul _ _)
    have hL1 : ∫⁻ y : E, ‖errEta y‖ₑ ∂volume ≤ ENNReal.ofReal K₁' :=
      hconv.2.1.trans (ENNReal.ofReal_le_ofReal (by
        dsimp only [K₁']
        exact (mul_le_mul_of_nonneg_left herrTwo_L1 hIR_nn).trans_eq (by ring)))
    have hLinf (y : E) : |errEta y| ≤ K₂' := (hconv.2.2 y).trans_eq (by dsimp only [K₂']; ring)
    have hcongr : (∫⁻ ω, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂P) =
        ∫⁻ ω, ‖cylElemIntegral β u N K (fun i ω k => ∫ y : E,
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) * errEta y) r ω‖ₑ ^ (2 : ℝ)
          ∂P := lintegral_congr fun ω => by rw [hF_eval j hj r hr ω]
    rw [hcongr]
    exact lintegral_enorm_cylElemIntegral_pair_sq_le (hrt.trans htT) hp hh hβ hβ_cont ha_sm ha_bdd
      (fun _ _ => hconv.1.aestronglyMeasurable) (fun _ _ => hL1) (fun _ _ => hLinf)
  have hJphi_sm (l : ℕ) (hl : l ≤ M + 1) :
      StronglyMeasurable (fun q : ℝ≥0 × Ω => J_phi l q.1 q.2) :=
    stronglyMeasurable_cylElemCutEta hδ0 hδ1 hχ r_idx m K (hmem_s l hl) S a hβ hβ_cont ha_sm
  let J'_c (r : ℝ≥0) (ω : Ω) : ℝ := cylElemIntegral β u N K (fun i ω k =>
    ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
      cutEtaDeriv δ (χ r_idx) ψ (max ((t : ℝ) - (r : ℝ)) 0 + ε) y ∂volume) r ω
  have hJ'c_sm : StronglyMeasurable (fun q : ℝ≥0 × Ω => J'_c q.1 q.2) :=
    stronglyMeasurable_cylElemCutEtaDeriv htT hδ0 hδ1 hε hh hψ hcψ hχ r_idx m K S a hβ hβ_cont
      ha_sm
  have hJ'_eq_on {r : ℝ≥0} (hrt : r ≤ t) (ω : Ω) : J'_c r ω = J' r ω := by
    have hmem := hmem_r r hrt
    dsimp only [J'_c, J']
    rw [cylElemIntegral_def, cylElemIntegral_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [(boxSum_mul_integrable_and_eq hh S (fun α => a i ω k α)
      (continuous_cutEtaDeriv hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hmem).aestronglyMeasurable
      (cutEtaDeriv_bounds hδ0 hδ1 hψ hcψ (half_pos hε) hχ r_idx hmem).2).2]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [max_eq_left (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrt))]
  have hF_am (j : ℕ) (hj : j ∈ range (M + 1)) :
      AEMeasurable (fun q : Ω × ℝ≥0 => ‖F_j j q.2 q.1‖ₑ ^ (2 : ℝ))
        (P.prod (nnvolume.restrict (I_j j))) := by
    have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
    have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
    have hsm_pair : StronglyMeasurable (fun q : Ω × ℝ≥0 =>
        cM * (J_phi (j + 1) q.2 q.1 - J_phi j q.2 q.1) + J'_c q.2 q.1) := by
      have h1 := (hJphi_sm (j + 1) hj1).comp_measurable measurable_swap
      have h2 := (hJphi_sm j hj0).comp_measurable measurable_swap
      have h3 := hJ'c_sm.comp_measurable measurable_swap
      exact ((h1.sub h2).const_mul cM).add h3
    refine (hsm_pair.eNorm.pow_const (2 : ℝ)).aemeasurable.congr ?_
    have hae : ∀ᵐ q : Ω × ℝ≥0 ∂(P.prod (nnvolume.restrict (I_j j))), q.2 ∈ I_j j :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with ⟨ω, r⟩ hr
    dsimp only [F_j]; rw [hJ'_eq_on (hr.2.trans (weakTimeGrid_le t M hj1)) ω]
  have hvol_Ij (j : ℕ) : nnvolume (I_j j) = ENNReal.ofReal Δ_M := by
    rw [nnvolume_Ioc, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_sub (weakTimeGrid_mono t M (Nat.le_succ j)), weakTimeGrid_succ_sub_coe]
  have hMΔ : ((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Δ_M = ENNReal.ofReal (t : ℝ) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; dsimp only [Δ_M]; exact mul_div_cancel₀ _ hM1_pos.ne'
  set C_bd : ℝ≥0∞ := ENNReal.ofReal (bdgConst 2) *
    (ENNReal.ofReal K₁' *
      (ENNReal.ofReal ((T : ℝ) * K₁') ^ (p / 2 - 1) * ENNReal.ofReal K₂' *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          (∑' k : ℕ, ‖spatialElemField u N K h S a s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
            ∂volume ∂nnvolume ∂P) ^ (2 / p))
  have hpt_le (ω : Ω) :
      ‖weakTimeAvgOp t M (fun j r => J_phi j r ω) -
        (J_phi (M + 1) t ω + ∫ r in Set.Ioc (0 : ℝ≥0) t, J' r ω ∂nnvolume)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (t : ℝ) *
        ∑ j ∈ range (M + 1), ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume := by
    rw [hdiff_eq ω, eNorm_neg]
    have h1 : ‖∑ j ∈ range (M + 1), ∫ r in I_j j, F_j j r ω ∂nnvolume‖ₑ ≤
        ∑ j ∈ range (M + 1), ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ∂nnvolume :=
      (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => eNorm_integral_le_lintegral_eNorm _)
    have hcs (j : ℕ) (hj : j ∈ range (M + 1)) :
        (∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ∂nnvolume) ^ (2 : ℝ) ≤
          ENNReal.ofReal Δ_M * ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume := by
      have ham_r : AEMeasurable (fun r => ‖F_j j r ω‖ₑ) (nnvolume.restrict (I_j j)) := by
        have hj1 : j + 1 ≤ M + 1 := Nat.succ_le_of_lt (mem_range.mp hj)
        have hj0 : j ≤ M + 1 := (Nat.le_succ j).trans hj1
        have hsm_r : StronglyMeasurable (fun r : ℝ≥0 =>
            cM * (J_phi (j + 1) r ω - J_phi j r ω) + J'_c r ω) := by
          have hm : Measurable (fun r : ℝ≥0 => (r, ω)) := measurable_id.prodMk measurable_const
          have h1 := (hJphi_sm (j + 1) hj1).comp_measurable hm
          have h2 := (hJphi_sm j hj0).comp_measurable hm
          have h3 := hJ'c_sm.comp_measurable hm
          exact ((h1.sub h2).const_mul cM).add h3
        refine hsm_r.eNorm.aemeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        dsimp only [F_j]; rw [hJ'_eq_on (hr.2.trans (weakTimeGrid_le t M hj1)) ω]
      have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq (nnvolume.restrict (I_j j))
        Real.HolderConjugate.two_two (f := fun _ => (1 : ℝ≥0∞)) aemeasurable_const ham_r
      simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
        Measure.restrict_apply_univ, hvol_Ij j] at hmul
      calc (∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ∂nnvolume) ^ (2 : ℝ)
          ≤ ((ENNReal.ofReal Δ_M) ^ (1 / 2 : ℝ) *
              (∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow hmul zero_le_two
        _ = ENNReal.ofReal Δ_M * ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
            norm_num
    calc ‖∑ j ∈ range (M + 1), ∫ r in I_j j, F_j j r ω ∂nnvolume‖ₑ ^ (2 : ℝ)
        ≤ (∑ j ∈ range (M + 1), ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ∂nnvolume) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow h1 zero_le_two
      _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) *
            ∑ j ∈ range (M + 1), (∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ∂nnvolume) ^ (2 : ℝ) := by
          simpa [Finset.card_range] using finset_sum_rpow_two_le (range (M + 1))
            (fun j => ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ∂nnvolume)
      _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) *
            ∑ j ∈ range (M + 1), ENNReal.ofReal Δ_M *
              ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume :=
          mul_le_mul_right (Finset.sum_le_sum hcs) _
      _ = ENNReal.ofReal (t : ℝ) *
            ∑ j ∈ range (M + 1), ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume := by
          rw [← Finset.mul_sum, ← mul_assoc, hMΔ]
  calc ∫⁻ ω, ‖weakTimeAvgOp t M (fun j r => J_phi j r ω) -
        (J_phi (M + 1) t ω + ∫ r in Set.Ioc (0 : ℝ≥0) t, J' r ω ∂nnvolume)‖ₑ ^ (2 : ℝ) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (t : ℝ) *
          ∑ j ∈ range (M + 1), ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume ∂P :=
        lintegral_mono hpt_le
    _ = ENNReal.ofReal (t : ℝ) *
          ∑ j ∈ range (M + 1), ∫⁻ ω, ∫⁻ r in I_j j, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂nnvolume ∂P := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' (range (M + 1)) fun j hj => (hF_am j hj).lintegral_prod_right']
    _ = ENNReal.ofReal (t : ℝ) *
          ∑ j ∈ range (M + 1), ∫⁻ r in I_j j, (∫⁻ ω, ‖F_j j r ω‖ₑ ^ (2 : ℝ) ∂P) ∂nnvolume := by
        congr 1; refine Finset.sum_congr rfl fun j hj => ?_
        exact lintegral_lintegral_swap (hF_am j hj)
    _ ≤ ENNReal.ofReal (t : ℝ) *
          ∑ j ∈ range (M + 1), ∫⁻ _r in I_j j, C_bd ∂nnvolume := by
        refine mul_le_mul_right (Finset.sum_le_sum fun j hj => ?_) _
        exact setLIntegral_mono' measurableSet_Ioc fun r hr => hF_l2 j hj r hr
    _ = ENNReal.ofReal ((t : ℝ) ^ 2) * C_bd := by
        simp only [setLIntegral_const, hvol_Ij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc ENNReal.ofReal (t : ℝ) * (((M + 1 : ℕ) : ℝ≥0∞) * (C_bd * ENNReal.ofReal Δ_M))
            = ENNReal.ofReal (t : ℝ) * (((M + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Δ_M) * C_bd := by
              ring
          _ = ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (t : ℝ) * C_bd := by rw [hMΔ]
          _ = ENNReal.ofReal ((t : ℝ) ^ 2) * C_bd := by rw [← ENNReal.ofReal_mul ht_pos.le, ← sq]


end StochTimeBoundsMain

end ProbabilityTheory
