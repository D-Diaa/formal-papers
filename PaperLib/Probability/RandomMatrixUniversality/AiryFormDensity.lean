module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFormSpace

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration by Parts and Piecewise-Linear Density in `AiryFormSpace`

Proves the Fubini product rule, integration by parts against compactly supported weights, and
density of compactly supported piecewise-linear functions in `AiryFormSpace`.

## Main results

* `ProbabilityTheory.airyEval_mul_eq_integral`: integral product rule on `AiryFormSpace`.
* `ProbabilityTheory.integral_mul_airyEval_mul_eq`: Fubini integration by parts on `[0, L]`.
* `ProbabilityTheory.exists_piecewiseLinear_approx_airyFormSpace`: density of compactly supported
  piecewise-linear functions in `AiryFormSpace`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Fubini product rule and integration by parts on `AiryFormSpace` -/

/-- Integral product rule on `AiryFormSpace`: for `x ≥ 0`,
`airyEval u x * airyEval v x =`
`∫_0^x (airyEval u t * airyDeriv v t + airyDeriv u t * airyEval v t) dt`. -/
theorem airyEval_mul_eq_integral (u v : AiryFormSpace) {x : ℝ} (hx : 0 ≤ x) :
    airyEval u x * airyEval v x =
      ∫ t in Ioc (0 : ℝ) x,
        (airyEval u t * (airyDeriv v : ℝ → ℝ) t + (airyDeriv u : ℝ → ℝ) t * airyEval v t) := by
  let μ := volume.restrict (Ioc (0 : ℝ) x)
  have hu_int : Integrable (airyDeriv u : ℝ → ℝ) μ :=
    integrableOn_Ioc_of_airyL2 (airyDeriv u) le_rfl
  have hv_int : Integrable (airyDeriv v : ℝ → ℝ) μ :=
    integrableOn_Ioc_of_airyL2 (airyDeriv v) le_rfl
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ (airyDeriv u : ℝ → ℝ) p.1 * (airyDeriv v : ℝ → ℝ) p.2)
      (μ.prod μ) := hu_int.mul_prod hv_int
  have hlow_m : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    isClosed_le continuous_fst continuous_snd |>.measurableSet
  have hup_m : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    isOpen_lt continuous_snd continuous_fst |>.measurableSet
  have hsplit : ∫ p, (airyDeriv u p.1 * airyDeriv v p.2) ∂(μ.prod μ) =
      (∫ p in {p : ℝ × ℝ | p.1 ≤ p.2}, airyDeriv u p.1 * airyDeriv v p.2 ∂(μ.prod μ)) +
        ∫ p in {p : ℝ × ℝ | p.2 < p.1}, airyDeriv u p.1 * airyDeriv v p.2 ∂(μ.prod μ) := by
    rw [← setIntegral_union
      (Set.disjoint_left.mpr fun p (h1 : p.1 ≤ p.2) (h2 : p.2 < p.1) ↦ not_lt.mpr h1 h2) hup_m
      hprod_int.integrableOn hprod_int.integrableOn]
    have huniv : {p : ℝ × ℝ | p.1 ≤ p.2} ∪ {p : ℝ × ℝ | p.2 < p.1} = Set.univ := by
      ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt p.1 p.2⟩
    rw [huniv, Measure.restrict_univ]
  have h1 : ∫ p in {p : ℝ × ℝ | p.1 ≤ p.2}, airyDeriv u p.1 * airyDeriv v p.2 ∂(μ.prod μ) =
      ∫ t, airyEval u t * airyDeriv v t ∂μ := by
    rw [← integral_indicator hlow_m, integral_prod_symm _ (hprod_int.indicator hlow_m)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    -- Restrict integral over `Ioc 0 x` against `s ≤ t` to `Ioc 0 t`.
    have heq_s : ∫ s, Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
        (fun p : ℝ × ℝ ↦ airyDeriv u p.1 * airyDeriv v p.2) (s, t) ∂μ =
        ∫ s in Ioc (0 : ℝ) t, airyDeriv u s * airyDeriv v t := by
      rw [show (fun s ↦ Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
          (fun p : ℝ × ℝ ↦ airyDeriv u p.1 * airyDeriv v p.2) (s, t)) =
          Set.indicator (Iic t) (fun s ↦ airyDeriv u s * airyDeriv v t) from by
        funext s; by_cases h : s ≤ t <;> simp [h]]
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioc_of_le ht.2]
    rw [heq_s, integral_mul_const, airyEval_def, intervalIntegral.integral_of_le ht.1.le]
  have h2 : ∫ p in {p : ℝ × ℝ | p.2 < p.1}, airyDeriv u p.1 * airyDeriv v p.2 ∂(μ.prod μ) =
      ∫ s, airyDeriv u s * airyEval v s ∂μ := by
    rw [← integral_indicator hup_m, integral_prod _ (hprod_int.indicator hup_m)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have heq_t : ∫ t, Set.indicator {p : ℝ × ℝ | p.2 < p.1}
        (fun p : ℝ × ℝ ↦ airyDeriv u p.1 * airyDeriv v p.2) (s, t) ∂μ =
        ∫ t in Ioo (0 : ℝ) s, airyDeriv u s * airyDeriv v t := by
      rw [show (fun t ↦ Set.indicator {p : ℝ × ℝ | p.2 < p.1}
          (fun p : ℝ × ℝ ↦ airyDeriv u p.1 * airyDeriv v p.2) (s, t)) =
          Set.indicator (Iio s) (fun t ↦ airyDeriv u s * airyDeriv v t) from by
        funext t; by_cases h : t < s <;> simp [h]]
      have hinter : Iio s ∩ Ioc (0 : ℝ) x = Ioo 0 s := by
        ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩
      rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hinter]
    rw [heq_t, restrict_Ioo_eq_restrict_Ioc, integral_const_mul, airyEval_def,
      intervalIntegral.integral_of_le hs.1.le]
  have hfull : ∫ p, airyDeriv u p.1 * airyDeriv v p.2 ∂(μ.prod μ) =
      airyEval u x * airyEval v x := by
    rw [integral_prod_mul, airyEval_def, airyEval_def,
      intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  have hint1 : Integrable (fun t ↦ airyEval u t * airyDeriv v t) μ :=
    hv_int.bdd_mul ((continuousOn_airyEval u).aestronglyMeasurable measurableSet_Ici
      |>.mono_measure (Measure.restrict_mono (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1.le) le_rfl))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hbd := abs_airyEval_sub_le u le_rfl ht.1.le
        rw [airyEval_zero_arg, sub_zero, sub_zero, abs_of_nonneg ht.1.le] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg _)))
  have hint2 : Integrable (fun t ↦ airyDeriv u t * airyEval v t) μ :=
    hu_int.mul_bdd ((continuousOn_airyEval v).aestronglyMeasurable measurableSet_Ici
      |>.mono_measure (Measure.restrict_mono (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1.le) le_rfl))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hbd := abs_airyEval_sub_le v le_rfl ht.1.le
        rw [airyEval_zero_arg, sub_zero, sub_zero, abs_of_nonneg ht.1.le] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg _)))
  rw [← hfull, hsplit, h1, h2, ← integral_add hint1 hint2]

/-- Fubini integration by parts on `(0, L]` for `u, v ∈ AiryFormSpace` against any `C¹` function
`ψ` represented as `ψ(x) = ψ(L) - ∫_x^L ψ'(t) dt`. -/
theorem integral_mul_airyEval_mul_eq (u v : AiryFormSpace) {L : ℝ} (hL : 0 ≤ L)
    {ψ ψ' : ℝ → ℝ} (hψ'_int : IntegrableOn ψ' (Ioc 0 L) volume)
    (hψ_ftc : ∀ t ∈ Ioc (0 : ℝ) L, ψ L - ψ t = ∫ x in Ioc t L, ψ' x) :
    ∫ x in Ioc (0 : ℝ) L, ψ' x * (airyEval u x * airyEval v x) =
      ψ L * (airyEval u L * airyEval v L) -
        ∫ t in Ioc (0 : ℝ) L,
          ψ t * (airyEval u t * airyDeriv v t + airyDeriv u t * airyEval v t) := by
  let μ := volume.restrict (Ioc (0 : ℝ) L)
  let h : ℝ → ℝ := fun t ↦ airyEval u t * airyDeriv v t + airyDeriv u t * airyEval v t
  have hh_int : Integrable h μ := by
    have hu_int : Integrable (airyDeriv u : ℝ → ℝ) μ :=
      integrableOn_Ioc_of_airyL2 (airyDeriv u) le_rfl
    have hv_int : Integrable (airyDeriv v : ℝ → ℝ) μ :=
      integrableOn_Ioc_of_airyL2 (airyDeriv v) le_rfl
    have h1 : Integrable (fun t ↦ airyEval u t * airyDeriv v t) μ :=
      hv_int.bdd_mul ((continuousOn_airyEval u).aestronglyMeasurable measurableSet_Ici
        |>.mono_measure (Measure.restrict_mono (fun t (ht : t ∈ Ioc (0 : ℝ) L) ↦ ht.1.le) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            have hbd := abs_airyEval_sub_le u le_rfl ht.1.le
            rw [airyEval_zero_arg, sub_zero, sub_zero, abs_of_nonneg ht.1.le] at hbd
            exact hbd.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg _)))
    have h2 : Integrable (fun t ↦ airyDeriv u t * airyEval v t) μ :=
      hu_int.mul_bdd ((continuousOn_airyEval v).aestronglyMeasurable measurableSet_Ici
        |>.mono_measure (Measure.restrict_mono (fun t (ht : t ∈ Ioc (0 : ℝ) L) ↦ ht.1.le) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            have hbd := abs_airyEval_sub_le v le_rfl ht.1.le
            rw [airyEval_zero_arg, sub_zero, sub_zero, abs_of_nonneg ht.1.le] at hbd
            exact hbd.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg _)))
    exact h1.add h2
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ ψ' p.1 * h p.2) (μ.prod μ) :=
    hψ'_int.mul_prod hh_int
  have hset_m : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    isClosed_le continuous_snd continuous_fst |>.measurableSet
  -- Evaluate `∬_{t ≤ x} ψ'(x) h(t) dx dt` in both orders!
  have horder1 : ∫ p in {p : ℝ × ℝ | p.2 ≤ p.1}, ψ' p.1 * h p.2 ∂(μ.prod μ) =
      ∫ x in Ioc (0 : ℝ) L, ψ' x * (airyEval u x * airyEval v x) := by
    rw [← integral_indicator hset_m, integral_prod _ (hprod_int.indicator hset_m)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [show (fun t ↦ Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p : ℝ × ℝ ↦ ψ' p.1 * h p.2) (x, t)) =
        Set.indicator (Iic x) (fun t ↦ ψ' x * h t) from by
      funext t; by_cases htx : t ≤ x <;> simp [htx]]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioc_of_le hx.2, integral_const_mul, ← airyEval_mul_eq_integral u v hx.1.le]
  have horder2 : ∫ p in {p : ℝ × ℝ | p.2 ≤ p.1}, ψ' p.1 * h p.2 ∂(μ.prod μ) =
      ∫ t in Ioc (0 : ℝ) L, (ψ L - ψ t) * h t := by
    rw [← integral_indicator hset_m, integral_prod_symm _ (hprod_int.indicator hset_m)]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [show (fun x ↦ Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p : ℝ × ℝ ↦ ψ' p.1 * h p.2) (x, t)) =
        Set.indicator (Ici t) (fun x ↦ ψ' x * h t) from by
      funext x; by_cases htx : t ≤ x <;> simp [htx]]
    have hinter : Ici t ∩ Ioc (0 : ℝ) L = Icc t L := by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht.1.trans_le h1, h2⟩⟩
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hinter, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, integral_mul_const, hψ_ftc t ht]
  have hsub_int : Integrable (fun t ↦ (ψ L - ψ t) * h t) μ := by
    have hψ_bd : ∀ᵐ t ∂μ, |ψ L - ψ t| ≤ ∫ x in Ioc (0 : ℝ) L, |ψ' x| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hψ_ftc t ht]
      calc |∫ x in Ioc t L, ψ' x| ≤ ∫ x in Ioc t L, |ψ' x| := abs_integral_le_integral_abs
        _ ≤ ∫ x in Ioc (0 : ℝ) L, |ψ' x| :=
            setIntegral_mono_set hψ'_int.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall (Ioc_subset_Ioc_left ht.1.le))
    have hψ_cont : ContinuousOn (fun t ↦ ψ L - ψ t) (Ioc (0 : ℝ) L) := by
      refine ContinuousOn.congr (f := fun t ↦ (∫ x in Ioc (0 : ℝ) L, ψ' x) -
          ∫ x in (0 : ℝ)..t, ψ' x) ?_ fun t ht ↦ ?_
      · refine continuousOn_const.sub ?_
        have hprim := intervalIntegral.continuousOn_primitive_interval'
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hL |>.mpr hψ'_int)
          (left_mem_uIcc (a := (0 : ℝ)) (b := L))
        exact hprim.mono (by rw [uIcc_of_le hL]; exact Ioc_subset_Icc_self)
      · dsimp only
        rw [hψ_ftc t ht, intervalIntegral.integral_of_le ht.1.le]
        have hunion : Ioc (0 : ℝ) L = Ioc (0 : ℝ) t ∪ Ioc t L :=
          (Ioc_union_Ioc_eq_Ioc ht.1.le ht.2).symm
        have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioc t L) :=
          Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2.1
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc
          (hψ'_int.mono_set (Ioc_subset_Ioc_right ht.2))
          (hψ'_int.mono_set (Ioc_subset_Ioc_left ht.1.le))]
        ring
    exact hh_int.bdd_mul (hψ_cont.aestronglyMeasurable measurableSet_Ioc) hψ_bd
  have hψ_h_int : Integrable (fun t ↦ ψ t * h t) μ := by
    have h1 := (hh_int.const_mul (ψ L)).sub hsub_int
    refine h1.congr (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [← horder1, horder2]
  calc ∫ t in Ioc (0 : ℝ) L, (ψ L - ψ t) * h t
      = ∫ t in Ioc (0 : ℝ) L, (ψ L * h t - ψ t * h t) :=
        setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ sub_mul _ _ _
    _ = (∫ t in Ioc (0 : ℝ) L, ψ L * h t) - ∫ t in Ioc (0 : ℝ) L, ψ t * h t :=
        integral_sub (hh_int.const_mul (ψ L)) hψ_h_int
    _ = ψ L * (airyEval u L * airyEval v L) - ∫ t in Ioc (0 : ℝ) L, ψ t * h t := by
        rw [integral_const_mul, ← airyEval_mul_eq_integral u v hL]

/-! ### Compactly supported and piecewise-linear density in `AiryFormSpace` -/

/-- Piecewise-linear cutoff `χ_M`: `1` on `[0, M]`, linearly decaying to `0` on `[M, 2M]`, `0` on
`[2M, ∞)`. -/
private def airyCutoff (M : ℕ) (x : ℝ) : ℝ :=
  if x ≤ M then 1 else if x ≤ 2 * M then 2 - x / M else 0

private def airyCutoffDeriv (M : ℕ) (x : ℝ) : ℝ :=
  if M < x ∧ x ≤ 2 * M then -((M : ℝ)⁻¹) else 0

private lemma airyCutoff_eq_one_add_integral {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : 0 ≤ x) :
    airyCutoff M x = 1 + ∫ t in (0 : ℝ)..x, airyCutoffDeriv M t := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [intervalIntegral.integral_of_le hx]
  have hind : airyCutoffDeriv M = Set.indicator (Ioc (M : ℝ) (2 * M)) (fun _ ↦ -((M : ℝ)⁻¹)) := by
    funext t; simp only [airyCutoffDeriv, Set.indicator, mem_Ioc]
  rw [hind, integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Ioc_inter_Ioc, max_eq_left (Nat.cast_nonneg M), min_comm (2 * (M : ℝ)) x,
    setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc]
  unfold airyCutoff
  split_ifs with h1 h2
  · have hle : min x (2 * (M : ℝ)) - M ≤ 0 := by linarith [min_le_left x (2 * (M : ℝ))]
    rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero]; ring
  · have hm : min x (2 * (M : ℝ)) = x := min_eq_left h2
    have hgt : (M : ℝ) < x := not_le.mp h1
    rw [hm, ENNReal.toReal_ofReal (sub_nonneg.mpr hgt.le)]; field_simp; ring
  · have hm : min x (2 * (M : ℝ)) = 2 * M := min_eq_right (not_le.mp h2).le
    rw [hm, ENNReal.toReal_ofReal (by linarith)]; field_simp; ring

/-- Compactly supported elements of `AiryFormSpace` are dense in `AiryFormSpace`. -/
private lemma exists_compactSupport_approx_airyFormSpace (u : AiryFormSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℕ) (_ : 0 < L) (uL : AiryFormSpace),
      (∀ x ≥ (L : ℝ), airyEval uL x = 0) ∧
      ((airyDeriv uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioi (L : ℝ))] 0) ∧
      ‖uL - u‖ < ε / 2 := by
  -- Build `u_M` with derivative `χ_M u' + χ_M' u` supported in `(0, 2M]`.
  have hexM (M : ℕ) (hM : 0 < M) : ∃ uM : AiryFormSpace,
      (∀ x ≥ 0, airyEval uM x = airyCutoff M x * airyEval u x) ∧
      ((airyDeriv uM : ℝ → ℝ) =ᵐ[airyMeasure]
        fun x ↦ airyCutoff M x * airyDeriv u x + airyCutoffDeriv M x * airyEval u x) := by
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hχ_meas : AEStronglyMeasurable (airyCutoff M) airyMeasure := by
      refine Measurable.aestronglyMeasurable ?_
      unfold airyCutoff
      exact Measurable.ite measurableSet_Iic measurable_const
        (Measurable.ite measurableSet_Iic (measurable_const.sub (measurable_id.div_const _))
          measurable_const)
    have hχ_bd : ∀ᵐ x ∂airyMeasure, |airyCutoff M x| ≤ (1 : ℝ) := by
      filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
      unfold airyCutoff
      split_ifs with h1 h2
      · norm_num
      · have hd1 : x / (M : ℝ) ≤ 2 := (div_le_iff₀ hMpos).mpr h2
        have hd2 : 1 ≤ x / (M : ℝ) := (le_div_iff₀ hMpos).mpr (by linarith [not_le.mp h1])
        rw [abs_le]; constructor <;> linarith
      · norm_num
    have hχ'_meas : AEStronglyMeasurable (airyCutoffDeriv M) airyMeasure := by
      refine Measurable.aestronglyMeasurable ?_
      exact Measurable.ite (measurableSet_Ioi.inter measurableSet_Iic) measurable_const
        measurable_const
    have hχ'_bd : ∀ᵐ x ∂airyMeasure, |airyCutoffDeriv M x| ≤ (M : ℝ)⁻¹ := by
      refine Eventually.of_forall fun x ↦ ?_
      unfold airyCutoffDeriv
      split_ifs <;> simp [abs_of_nonneg (inv_nonneg.mpr hMpos.le)]
    let gM1 : AiryL2 := mulBoundedL2 (airyCutoff M) zero_le_one hχ_meas hχ_bd (airyDeriv u)
    let gM2 : AiryL2 := mulBoundedL2 (airyCutoffDeriv M) (inv_nonneg.mpr hMpos.le) hχ'_meas hχ'_bd
      (airyFormInclusion u)
    let gM : AiryL2 := gM1 + gM2
    have hgM_ae : (gM : ℝ → ℝ) =ᵐ[airyMeasure]
        fun x ↦ airyCutoff M x * airyDeriv u x + airyCutoffDeriv M x * airyEval u x := by
      filter_upwards [Lp.coeFn_add gM1 gM2,
        mulBoundedL2_ae_eq _ zero_le_one hχ_meas hχ_bd (airyDeriv u),
        mulBoundedL2_ae_eq _ (inv_nonneg.mpr hMpos.le) hχ'_meas hχ'_bd (airyFormInclusion u),
        airyFormInclusion_ae_eq u] with x h1 h2 h3 h4
      simp only [Pi.add_apply] at h1; rw [h1, h2, h3, h4]
    have hprim (x : ℝ) (hx : 0 ≤ x) :
        ∫ t in (0 : ℝ)..x, (gM : ℝ → ℝ) t = airyCutoff M x * airyEval u x := by
      rw [intervalIntegral.integral_of_le hx]
      have hsub0x : Ioc (0 : ℝ) x ⊆ Ioi (0 : ℝ) := fun t ht ↦ ht.1
      have hae : (gM : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)]
          fun t ↦ airyCutoff M t * airyDeriv u t + airyCutoffDeriv M t * airyEval u t :=
        ae_restrict_of_airyMeasure hsub0x hgM_ae
      rw [integral_congr_ae hae]
      -- Fubini product rule for `airyCutoff M` and `airyEval u` on `(0, x]`!
      let μ := volume.restrict (Ioc (0 : ℝ) x)
      have _ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
      have hχ'_int : Integrable (airyCutoffDeriv M) μ := by
        refine Integrable.of_bound (hχ'_meas.mono_measure (restrict_le_airyMeasure hsub0x))
          (M : ℝ)⁻¹ (Eventually.of_forall fun t ↦ ?_)
        unfold airyCutoffDeriv; split_ifs <;> simp
      have hu_int : Integrable (airyDeriv u : ℝ → ℝ) μ :=
        integrableOn_Ioc_of_airyL2 (airyDeriv u) le_rfl
      have h1_int : Integrable (fun t ↦ airyCutoff M t * airyDeriv u t) μ :=
        hu_int.bdd_mul (hχ_meas.mono_measure (restrict_le_airyMeasure hsub0x))
          (ae_restrict_of_airyMeasure hsub0x hχ_bd)
      have h2_int : Integrable (fun t ↦ airyCutoffDeriv M t * airyEval u t) μ :=
        hχ'_int.mul_bdd ((continuousOn_airyEval u).aestronglyMeasurable measurableSet_Ici
          |>.mono_measure (Measure.restrict_mono (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1.le)
            le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              have hbd := abs_airyEval_sub_le u le_rfl ht.1.le
              rw [airyEval_zero_arg, sub_zero, sub_zero, abs_of_nonneg ht.1.le] at hbd
              exact hbd.trans
                (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg _)))
      have hprod := hχ'_int.mul_prod hu_int
      have hlow_m : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
        isClosed_le continuous_fst continuous_snd |>.measurableSet
      have hup_m : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
        isOpen_lt continuous_snd continuous_fst |>.measurableSet
      have hfull : ∫ p, airyCutoffDeriv M p.1 * airyDeriv u p.2 ∂(μ.prod μ) =
          (airyCutoff M x - 1) * airyEval u x := by
        have hc := airyCutoff_eq_one_add_integral hM hx
        rw [integral_prod_mul, ← intervalIntegral.integral_of_le hx,
          ← intervalIntegral.integral_of_le hx, airyEval_def,
          show ∫ t in (0 : ℝ)..x, airyCutoffDeriv M t = airyCutoff M x - 1 by linarith]
      have hsplit : ∫ p, airyCutoffDeriv M p.1 * airyDeriv u p.2 ∂(μ.prod μ) =
          (∫ p in {p : ℝ × ℝ | p.1 ≤ p.2}, airyCutoffDeriv M p.1 * airyDeriv u p.2 ∂(μ.prod μ)) +
            ∫ p in {p : ℝ × ℝ | p.2 < p.1},
              airyCutoffDeriv M p.1 * airyDeriv u p.2 ∂(μ.prod μ) := by
        rw [← setIntegral_union
          (Set.disjoint_left.mpr fun p (a : p.1 ≤ p.2) (b : p.2 < p.1) ↦ not_lt.mpr a b) hup_m
          hprod.integrableOn hprod.integrableOn]
        have huniv : {p : ℝ × ℝ | p.1 ≤ p.2} ∪ {p : ℝ × ℝ | p.2 < p.1} = Set.univ := by
          ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt p.1 p.2⟩
        rw [huniv, Measure.restrict_univ]
      have ha : ∫ p in {p : ℝ × ℝ | p.1 ≤ p.2},
          airyCutoffDeriv M p.1 * airyDeriv u p.2 ∂(μ.prod μ) =
          ∫ t, (airyCutoff M t - 1) * airyDeriv u t ∂μ := by
        rw [← integral_indicator hlow_m, integral_prod_symm _ (hprod.indicator hlow_m)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [show (fun s ↦ Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
            (fun p : ℝ × ℝ ↦ airyCutoffDeriv M p.1 * airyDeriv u p.2) (s, t)) =
            Set.indicator (Iic t) (fun s ↦ airyCutoffDeriv M s * airyDeriv u t) from by
          funext s; by_cases h : s ≤ t <;> simp [h]]
        have hc := airyCutoff_eq_one_add_integral hM ht.1.le
        rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Iic_inter_Ioc_of_le ht.2, integral_mul_const, ← intervalIntegral.integral_of_le ht.1.le,
          show ∫ s in (0 : ℝ)..t, airyCutoffDeriv M s = airyCutoff M t - 1 by linarith]
      have hb : ∫ p in {p : ℝ × ℝ | p.2 < p.1},
          airyCutoffDeriv M p.1 * airyDeriv u p.2 ∂(μ.prod μ) =
          ∫ s, airyCutoffDeriv M s * airyEval u s ∂μ := by
        rw [← integral_indicator hup_m, integral_prod _ (hprod.indicator hup_m)]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [show (fun t ↦ Set.indicator {p : ℝ × ℝ | p.2 < p.1}
            (fun p : ℝ × ℝ ↦ airyCutoffDeriv M p.1 * airyDeriv u p.2) (s, t)) =
            Set.indicator (Iio s) (fun t ↦ airyCutoffDeriv M s * airyDeriv u t) from by
          funext t; by_cases h : t < s <;> simp [h]]
        have hinter : Iio s ∩ Ioc (0 : ℝ) x = Ioo 0 s := by
          ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩
        rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          hinter, restrict_Ioo_eq_restrict_Ioc, integral_const_mul,
          airyEval_def, intervalIntegral.integral_of_le hs.1.le]
      rw [ha, hb] at hsplit
      have heq1 : ∫ t, (airyCutoff M t - 1) * airyDeriv u t ∂μ =
          (∫ t, airyCutoff M t * airyDeriv u t ∂μ) - airyEval u x := by
        rw [show (fun t ↦ (airyCutoff M t - 1) * airyDeriv u t) =
            fun t ↦ airyCutoff M t * airyDeriv u t - airyDeriv u t from funext fun _ ↦ by ring,
          integral_sub h1_int hu_int, airyEval_def, intervalIntegral.integral_of_le hx]
      rw [integral_add h1_int h2_int]
      linarith
    have hwM : MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (gM : ℝ → ℝ) t)
        2 airyMeasure := by
      have hae : (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (gM : ℝ → ℝ) t)
          =ᵐ[airyMeasure]
          (mulBoundedL2 (airyCutoff M) zero_le_one hχ_meas hχ_bd (airyWeight u) : ℝ → ℝ) := by
        filter_upwards [ae_pos_airyMeasure,
          mulBoundedL2_ae_eq _ zero_le_one hχ_meas hχ_bd (airyWeight u), airyWeight_ae_eq u]
          with x (hx : 0 < x) h1 h2
        rw [hprim x hx.le, h1, h2]; ring
      exact (Lp.memLp _).ae_eq hae.symm
    exact ⟨mkAiryFormSpace gM hwM,
      fun x hx ↦ by rw [airyEval_def, airyDeriv_mkAiryFormSpace]; exact hprim x hx,
      by rw [airyDeriv_mkAiryFormSpace]; exact hgM_ae⟩
  choose uM huM_eval huM_deriv using fun M : ℕ ↦ hexM (M + 1) (Nat.succ_pos M)
  -- Show `‖uM M - u‖² → 0` by Dominated Convergence!
  have htend_norm : Tendsto (fun M : ℕ ↦ ‖uM M - u‖ ^ 2) atTop (𝓝 0) := by
    have hdom_d : Integrable (fun x : ℝ ↦ 8 * (airyDeriv u x) ^ 2 + 2 * (airyEval u x) ^ 2)
        airyMeasure := by
      have h1 := (Lp.memLp (airyDeriv u)).integrable_sq.const_mul 8
      have h2 := ((Lp.memLp (airyFormInclusion u)).ae_eq (airyFormInclusion_ae_eq u))
        |>.integrable_sq.const_mul 2
      exact h1.add h2
    have hdom_w : Integrable (fun x : ℝ ↦ (airyWeight u x) ^ 2) airyMeasure :=
      (Lp.memLp (airyWeight u)).integrable_sq
    have htend_d : Tendsto (fun M : ℕ ↦ ‖airyDeriv (uM M - u)‖ ^ 2) atTop (𝓝 0) := by
      have heq (M : ℕ) : ‖airyDeriv (uM M - u)‖ ^ 2 =
          ∫ x, ((airyCutoff (M + 1) x - 1) * airyDeriv u x +
            airyCutoffDeriv (M + 1) x * airyEval u x) ^ 2 ∂airyMeasure := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (airyDeriv (uM M)) (airyDeriv u), huM_deriv M] with x h1 h2
        rw [RCLike.inner_apply, conj_trivial, airyDeriv_sub, h1, Pi.sub_apply, h2]; ring
      simp_rw [heq]
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂airyMeasure by simp]
      refine tendsto_integral_of_dominated_convergence _ (fun M ↦ ?_) hdom_d (fun M ↦ ?_) ?_
      · have hmem : MemLp (fun x ↦ (airyCutoff (M + 1) x - 1) * airyDeriv u x +
            airyCutoffDeriv (M + 1) x * airyEval u x) 2 airyMeasure := by
          refine (Lp.memLp (airyDeriv (uM M - u))).ae_eq ?_
          filter_upwards [Lp.coeFn_sub (airyDeriv (uM M)) (airyDeriv u), huM_deriv M] with x h1 h2
          rw [airyDeriv_sub, h1, Pi.sub_apply, h2]; ring
        exact hmem.integrable_sq.aestronglyMeasurable
      · filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |airyCutoff (M + 1) x - 1| ≤ 2 := by
          have hle : |airyCutoff (M + 1) x| ≤ 1 := by
            unfold airyCutoff
            split_ifs with ha hb
            · norm_num
            · have hMpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
              have hd1 : x / ((M + 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hMpos).mpr hb
              have hd2 : 1 ≤ x / ((M + 1 : ℕ) : ℝ) :=
                (le_div_iff₀ hMpos).mpr (by linarith [not_le.mp ha])
              rw [abs_le]; constructor <;> linarith
            · norm_num
          rw [abs_le] at hle ⊢; constructor <;> linarith
        have h2 : |airyCutoffDeriv (M + 1) x| ≤ 1 := by
          unfold airyCutoffDeriv
          split_ifs
          · rw [abs_neg, abs_of_nonneg (by positivity)]
            exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos M)
          · norm_num
        have hsq1 : ((airyCutoff (M + 1) x - 1) * airyDeriv u x) ^ 2 ≤
            4 * (airyDeriv u x) ^ 2 := by
          rw [mul_pow]
          have : (airyCutoff (M + 1) x - 1) ^ 2 ≤ 4 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (airyCutoff (M + 1) x - 1)]
          nlinarith [sq_nonneg (airyDeriv u x)]
        have hsq2 : (airyCutoffDeriv (M + 1) x * airyEval u x) ^ 2 ≤ (airyEval u x) ^ 2 := by
          rw [mul_pow]
          have : (airyCutoffDeriv (M + 1) x) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (airyCutoffDeriv (M + 1) x)]
          nlinarith [sq_nonneg (airyEval u x)]
        nlinarith [sq_nonneg ((airyCutoff (M + 1) x - 1) * airyDeriv u x -
          airyCutoffDeriv (M + 1) x * airyEval u x)]
      · filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge x
        filter_upwards [eventually_ge_atTop N] with M hM
        have hle : x ≤ ((M + 1 : ℕ) : ℝ) :=
          hN.trans (by exact_mod_cast (hM.trans (Nat.le_succ M)))
        have hc1 : airyCutoff (M + 1) x = 1 := by unfold airyCutoff; rw [ite_eq_left hle]
        have hc2 : airyCutoffDeriv (M + 1) x = 0 := by
          unfold airyCutoffDeriv; rw [ite_eq_right (fun h ↦ not_lt.mpr hle h.1)]
        simp [hc1, hc2]
    have htend_w : Tendsto (fun M : ℕ ↦ ‖airyWeight (uM M - u)‖ ^ 2) atTop (𝓝 0) := by
      have heq (M : ℕ) : ‖airyWeight (uM M - u)‖ ^ 2 =
          ∫ x, ((airyCutoff (M + 1) x - 1) * airyWeight u x) ^ 2 ∂airyMeasure := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (airyWeight (uM M)) (airyWeight u),
          airyWeight_ae_eq (uM M), airyWeight_ae_eq u, ae_pos_airyMeasure]
          with x h1 h2 h3 (hx : 0 < x)
        rw [RCLike.inner_apply, conj_trivial, airyWeight_sub, h1, Pi.sub_apply,
          h2, huM_eval M x hx.le, h3]
        ring
      simp_rw [heq]
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂airyMeasure by simp]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * (airyWeight u x) ^ 2)
        (fun M ↦ ?_) (hdom_w.const_mul 4) (fun M ↦ ?_) ?_
      · have hmem : MemLp (fun x ↦ (airyCutoff (M + 1) x - 1) * airyWeight u x)
            2 airyMeasure := by
          refine (Lp.memLp (airyWeight (uM M - u))).ae_eq ?_
          filter_upwards [Lp.coeFn_sub (airyWeight (uM M)) (airyWeight u),
            airyWeight_ae_eq (uM M), airyWeight_ae_eq u, ae_pos_airyMeasure]
            with x h1 h2 h3 (hx : 0 < x)
          rw [airyWeight_sub, h1, Pi.sub_apply, h2, huM_eval M x hx.le, h3]; ring
        exact hmem.integrable_sq.aestronglyMeasurable
      · filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
        have hle : |airyCutoff (M + 1) x| ≤ 1 := by
          unfold airyCutoff
          split_ifs with ha hb
          · norm_num
          · have hMpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
            have hd1 : x / ((M + 1 : ℕ) : ℝ) ≤ 2 := (div_le_iff₀ hMpos).mpr hb
            have hd2 : 1 ≤ x / ((M + 1 : ℕ) : ℝ) :=
              (le_div_iff₀ hMpos).mpr (by linarith [not_le.mp ha])
            rw [abs_le]; constructor <;> linarith
          · norm_num
        have hsq : (airyCutoff (M + 1) x - 1) ^ 2 ≤ 4 := by
          have h2 : |airyCutoff (M + 1) x - 1| ≤ 2 := by
            rw [abs_le] at hle ⊢; constructor <;> linarith
          rw [← sq_abs]; nlinarith [abs_nonneg (airyCutoff (M + 1) x - 1)]
        nlinarith [sq_nonneg (airyWeight u x)]
      · filter_upwards [ae_pos_airyMeasure] with x _
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_ge x
        filter_upwards [eventually_ge_atTop N] with M hM
        have hle : x ≤ ((M + 1 : ℕ) : ℝ) :=
          hN.trans (by exact_mod_cast (hM.trans (Nat.le_succ M)))
        have hc1 : airyCutoff (M + 1) x = 1 := by unfold airyCutoff; rw [ite_eq_left hle]
        simp [hc1]
    have hsum : Tendsto (fun M : ℕ ↦ ‖airyDeriv (uM M - u)‖ ^ 2 + ‖airyWeight (uM M - u)‖ ^ 2)
        atTop (𝓝 (0 + 0)) := htend_d.add htend_w
    simpa only [← airyFormSpace_norm_sq_eq, add_zero] using hsum
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend_norm ((ε / 2) ^ 2) (by positivity)
  have hbdM : ‖uM M - u‖ ^ 2 < (ε / 2) ^ 2 := by
    simpa [Real.dist_eq, abs_of_nonneg (sq_nonneg ‖uM M - u‖)] using hM M le_rfl
  have hnormM : ‖uM M - u‖ < ε / 2 := by nlinarith [norm_nonneg (uM M - u)]
  refine ⟨2 * (M + 1), by positivity, uM M, ?_, ?_, hnormM⟩
  · intro x hx
    rw [huM_eval M x (le_trans (by positivity) hx)]
    have hMpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    have hx' : 2 * ((M + 1 : ℕ) : ℝ) ≤ x := by push_cast at hx ⊢; linarith
    have hchi0 : airyCutoff (M + 1) x = 0 := by
      unfold airyCutoff
      rw [ite_eq_right (by linarith : ¬ x ≤ ((M + 1 : ℕ) : ℝ))]
      by_cases h2 : x ≤ 2 * ((M + 1 : ℕ) : ℝ)
      · rw [ite_eq_left h2]
        have hEq : x = 2 * ((M + 1 : ℕ) : ℝ) := le_antisymm h2 hx'
        rw [hEq]; field_simp; ring
      · exact ite_eq_right h2
    rw [hchi0, zero_mul]
  · have hae_out := ae_restrict_of_airyMeasure
      (Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ (2 * (M + 1) : ℕ))) (huM_deriv M)
    filter_upwards [hae_out, ae_restrict_mem measurableSet_Ioi]
      with x h1 (hx : (2 * (M + 1) : ℕ) < x)
    have hgt1 : ¬ x ≤ ((M + 1 : ℕ) : ℝ) := by push_cast at hx ⊢; linarith
    have hgt2 : ¬ x ≤ 2 * ((M + 1 : ℕ) : ℝ) := by push_cast at hx ⊢; linarith
    rw [h1]; unfold airyCutoff airyCutoffDeriv
    rw [ite_eq_right hgt1, ite_eq_right hgt2, ite_eq_right (fun h ↦ hgt2 h.2)]; simp

/-- Compactly supported piecewise-linear functions with mesh `1 / K` supported on `[0, L]` are
dense in `AiryFormSpace`. -/
theorem exists_piecewiseLinear_approx_airyFormSpace (u : AiryFormSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L K : ℕ) (_ : 0 < L) (_ : 0 < K) (v : AiryFormSpace) (c : Fin (L * K) → ℝ),
      (∀ x ≥ (L : ℝ), airyEval v x = 0) ∧
      ((airyDeriv v : ℝ → ℝ) =ᵐ[airyMeasure] fun x ↦
        ∑ j : Fin (L * K), c j *
          Set.indicator (Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) (fun _ ↦ 1) x) ∧
      ‖v - u‖ < ε := by
  obtain ⟨L, hL, uL, huL_zero, huL_deriv0, huL_norm⟩ :=
    exists_compactSupport_approx_airyFormSpace u hε
  -- Step 2: Approximate `airyDeriv uL` on `(0, L]` in `L²` by step functions with zero integral.
  -- Using local averages on `I_j = (j/K, (j+1)/K]`: automatically preserves `∫_0^L = 0`!
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  let μL : Measure ℝ := volume.restrict (Ioc (0 : ℝ) L)
  have huL_memL : MemLp (airyDeriv uL : ℝ → ℝ) 2 μL :=
    (Lp.memLp (airyDeriv uL)).mono_measure
      (restrict_le_airyMeasure (fun x (hx : x ∈ Ioc (0 : ℝ) L) ↦ hx.1))
  -- Local average operator on mesh `1 / K`:
  let avgVal (K : ℕ) (f : ℝ → ℝ) (j : Fin (L * K)) : ℝ :=
    (K : ℝ) * ∫ t in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), f t
  let avgFn (K : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
    ∑ j : Fin (L * K), avgVal K f j *
      Set.indicator (Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) (fun _ ↦ 1) x
  -- Key property 1: `avgFn K` is an `L²(Ioc 0 L)` contraction (Jensen on each bin).
  have havg_sq_le (K : ℕ) (hK : 0 < K) (f : ℝ → ℝ) (hf : MemLp f 2 μL) :
      ∫ x in Ioc (0 : ℝ) L, (avgFn K f x) ^ 2 ≤ ∫ x in Ioc (0 : ℝ) L, (f x) ^ 2 := by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hpart (g : ℝ → ℝ) (hg : IntegrableOn g (Ioc (0 : ℝ) L) volume) :
        ∫ x in Ioc (0 : ℝ) L, g x =
          ∑ j : Fin (L * K), ∫ x in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), g x := by
      have hrec : ∀ m : ℕ, m ≤ L * K →
          ∫ x in Ioc (0 : ℝ) ((m : ℝ) / K), g x =
            ∑ j ∈ Finset.range m, ∫ x in Ioc ((j : ℝ) / K) (((j + 1 : ℕ) : ℝ) / K), g x := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
          have hle1 : (0 : ℝ) ≤ (m : ℝ) / K := by positivity
          have hle2 : (m : ℝ) / K ≤ ((m + 1 : ℕ) : ℝ) / K := by gcongr; omega
          have hle3 : ((m + 1 : ℕ) : ℝ) / K ≤ L := by
            rw [div_le_iff₀ hKpos]; exact_mod_cast hm
          rw [← Ioc_union_Ioc_eq_Ioc hle1 hle2, setIntegral_union
            (Set.disjoint_left.mpr fun x (h1 : x ∈ Ioc _ _) (h2 : x ∈ Ioc _ _) ↦
              not_lt.mpr h1.2 h2.1) measurableSet_Ioc
            (hg.mono_set (Ioc_subset_Ioc_right (hle2.trans hle3)))
            (hg.mono_set (Ioc_subset_Ioc hle1 hle3))]
      have htop : ((L * K : ℕ) : ℝ) / K = L := by push_cast; field_simp
      rw [← htop, hrec (L * K) le_rfl, ← Fin.sum_univ_eq_sum_range]
    have havg_on (j : Fin (L * K)) (x : ℝ)
        (hx : x ∈ Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) :
        avgFn K f x = avgVal K f j := by
      dsimp only [avgFn]
      rw [Finset.sum_eq_single j]
      · rw [Set.indicator_of_mem hx, mul_one]
      · intro i _ hij
        have hnot : x ∉ Ioc ((i.val : ℝ) / K) (((i.val + 1 : ℕ) : ℝ) / K) := by
          intro hi
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · have : (((i.val + 1 : ℕ) : ℝ) / K) ≤ (j.val : ℝ) / K := by
              gcongr; exact_mod_cast hlt
            linarith [hx.1, hi.2]
          · have : (((j.val + 1 : ℕ) : ℝ) / K) ≤ (i.val : ℝ) / K := by
              gcongr; exact_mod_cast hgt
            linarith [hx.2, hi.1]
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    have havg_int : IntegrableOn (fun x ↦ (avgFn K f x) ^ 2) (Ioc (0 : ℝ) L) volume := by
      have hmeas : Measurable (avgFn K f) :=
        Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
      have hbound : ∃ B : ℝ, ∀ x, |(avgFn K f x) ^ 2| ≤ B :=
        ⟨(∑ j : Fin (L * K), |avgVal K f j|) ^ 2, fun x ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]
          have h1 : |avgFn K f x| ≤ ∑ j : Fin (L * K), |avgVal K f j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul]
            by_cases hx : x ∈ Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)
            · rw [Set.indicator_of_mem hx]; simp
            · rw [Set.indicator_of_notMem hx]; simp
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (avgFn K f x)]) h1⟩
      obtain ⟨B, hB⟩ := hbound
      exact IntegrableOn.of_bound (by simp [Real.volume_Ioc])
        (hmeas.pow_const 2).aestronglyMeasurable B (Eventually.of_forall hB)
    rw [hpart _ havg_int, hpart _ hf.integrable_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [havg_on j x hx]]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc]
    have hlen : (((j.val + 1 : ℕ) : ℝ) / K) - (j.val : ℝ) / K = (K : ℝ)⁻¹ := by
      push_cast; field_simp; ring
    rw [hlen, ENNReal.toReal_ofReal (by positivity)]
    -- Jensen: `K⁻¹ * (K * ∫ f)² = K * (∫ f)² ≤ ∫ f²`.
    have hsub : Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K) ⊆ Ioc (0 : ℝ) L := by
      refine Ioc_subset_Ioc (by positivity) ?_
      rw [div_le_iff₀ hKpos]; exact_mod_cast j.isLt
    have hf2 : IntegrableOn (fun x ↦ (f x) ^ 2)
        (Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) volume :=
      hf.integrable_sq.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hf1 : IntegrableOn f (Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) volume := by
      have _ : IsFiniteMeasure μL := ⟨by simp [μL, Real.volume_Ioc]⟩
      exact (hf.integrable one_le_two).mono_measure (Measure.restrict_mono hsub le_rfl)
    let c := avgVal K f j
    have hnonneg : 0 ≤ ∫ x in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), (f x - c) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
    have hexp : ∫ x in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), (f x - c) ^ 2 =
        (∫ x in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), (f x) ^ 2) -
          (K : ℝ)⁻¹ * c ^ 2 := by
      have h1 : ∀ x, (f x - c) ^ 2 = ((f x) ^ 2 - (2 * c) * f x) + c ^ 2 := fun _ ↦ by ring
      simp_rw [h1]
      have hsub_int : IntegrableOn (fun x ↦ (f x) ^ 2 - 2 * c * f x)
          (Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) volume :=
        hf2.sub (hf1.const_mul (2 * c))
      rw [integral_add hsub_int
          (integrableOn_const (μ := volume) (hs := by simp [Real.volume_Ioc])),
        integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul,
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, hlen,
        ENNReal.toReal_ofReal (by positivity)]
      have hc_int : ∫ x in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), f x =
          (K : ℝ)⁻¹ * c := by
        dsimp only [c, avgVal]; field_simp
      rw [hc_int]; ring
    linarith
  -- Step 2b: Choose a continuous function `φ` approximating `airyDeriv uL` in `L²(Ioc 0 L)`.
  let δ_target := ε / (4 * (1 + L * Real.sqrt (1 + L)))
  have hδ_pos : 0 < δ_target := by positivity
  have huL_memL_ofReal : MemLp (airyDeriv uL : ℝ → ℝ) (ENNReal.ofReal (2 : ℝ)) μL := by
    simpa [ENNReal.ofReal_ofNat] using huL_memL
  obtain ⟨φb, hφb_sub, _⟩ :=
    huL_memL_ofReal.exists_boundedContinuous_integral_rpow_sub_le (by norm_num : (0 : ℝ) < 2)
      (by positivity : 0 < (δ_target / 3) ^ 2)
  let φ : ℝ → ℝ := φb
  have hφ_cont : Continuous φ := φb.continuous
  have hφ_L2 : ∫ x in Ioc (0 : ℝ) L, (airyDeriv uL x - φ x) ^ 2 ≤ (δ_target / 3) ^ 2 := by
    simpa [μL, Real.norm_eq_abs, Real.rpow_two, sq_abs] using hφb_sub
  -- Uniform continuity of `φ` on `[0, L]` gives `K` with `|avgFn K φ - φ| ≤ δ_target / (3 * √L)`.
  have huc : UniformContinuousOn φ (Icc (0 : ℝ) L) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc
    (δ_target / (3 * Real.sqrt L)) (by positivity)
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (1 / η)
  have hK : 0 < K := by
    by_contra h0
    have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
    subst hK0; simp at hK_gt; linarith [div_pos zero_lt_one hη]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKinv : (K : ℝ)⁻¹ < η := by
    rw [inv_lt_comm₀ hKpos hη]; simpa [one_div] using hK_gt
  have hφ_avg_L2 : ∫ x in Ioc (0 : ℝ) L, (avgFn K φ x - φ x) ^ 2 ≤ (δ_target / 3) ^ 2 := by
    have hpt : ∀ x ∈ Ioc (0 : ℝ) L, |avgFn K φ x - φ x| ≤ δ_target / (3 * Real.sqrt L) := by
      intro x hx
      -- Find the unique bin `j` containing `x`.
      have hmem_bin : ∃ j : Fin (L * K),
          x ∈ Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K) := by
        let n := Nat.ceil (x * K) - 1
        have hpos_xK : 0 < x * K := mul_pos hx.1 hKpos
        have hceil_pos : 1 ≤ Nat.ceil (x * K) := Nat.one_le_iff_ne_zero.mpr (by
          intro h0; exact not_le.mpr hpos_xK (Nat.ceil_eq_zero.mp h0))
        have hn_lt : n < L * K := by
          have hceil_le : Nat.ceil (x * K) ≤ L * K :=
            Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_right hx.2 hKpos.le)
          omega
        refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
        · rw [div_lt_iff₀ hKpos]
          have hlt : (n : ℝ) < x * K := by
            by_contra hle
            have : Nat.ceil (x * K) ≤ n := Nat.ceil_le.mpr (not_lt.mp hle)
            omega
          exact hlt
        · rw [le_div_iff₀ hKpos]
          have : n + 1 = Nat.ceil (x * K) := Nat.sub_add_cancel hceil_pos
          change x * K ≤ ((n + 1 : ℕ) : ℝ)
          rw [this]; exact Nat.le_ceil _
      obtain ⟨j, hj⟩ := hmem_bin
      have havg_eq : avgFn K φ x = avgVal K φ j := by
        dsimp only [avgFn]
        rw [Finset.sum_eq_single j]
        · rw [Set.indicator_of_mem hj, mul_one]
        · intro i _ hij
          have hnot : x ∉ Ioc ((i.val : ℝ) / K) (((i.val + 1 : ℕ) : ℝ) / K) := by
            intro hi
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
            · have : (((i.val + 1 : ℕ) : ℝ) / K) ≤ (j.val : ℝ) / K := by
                gcongr; exact_mod_cast hlt
              linarith [hj.1, hi.2]
            · have : (((j.val + 1 : ℕ) : ℝ) / K) ≤ (i.val : ℝ) / K := by
                gcongr; exact_mod_cast hgt
              linarith [hj.2, hi.1]
          rw [Set.indicator_of_notMem hnot, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      rw [havg_eq]
      have hlen : (((j.val + 1 : ℕ) : ℝ) / K) - (j.val : ℝ) / K = (K : ℝ)⁻¹ := by
        push_cast; field_simp; ring
      have hconst_int : φ x = (K : ℝ) *
          ∫ _ in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), φ x := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, hlen,
          ENNReal.toReal_ofReal (by positivity), ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
      rw [show avgVal K φ j - φ x = (K : ℝ) *
          ∫ t in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), (φ t - φ x) from by
        dsimp only [avgVal]
        rw [integral_sub (hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (integrableOn_const (hs := by simp [Real.volume_Ioc])), mul_sub, ← hconst_int]]
      rw [abs_mul, abs_of_nonneg hKpos.le]
      have hdiff_le : ∀ t ∈ Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K),
          |φ t - φ x| ≤ δ_target / (3 * Real.sqrt L) := fun t ht ↦ by
        have ht_Icc : t ∈ Icc (0 : ℝ) L :=
          ⟨(by positivity : (0 : ℝ) ≤ (j.val : ℝ) / K).trans ht.1.le,
            ht.2.trans ((div_le_iff₀ hKpos).mpr (by exact_mod_cast j.isLt))⟩
        have hdist : dist t x < η := by
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [ht.1, ht.2, hj.1, hj.2, hlen, hKinv]
        exact (hη_uc t ht_Icc x (Ioc_subset_Icc_self hx) hdist).le
      calc (K : ℝ) * |∫ t in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), (φ t - φ x)|
          ≤ (K : ℝ) * ∫ t in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K), |φ t - φ x| :=
            mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hKpos.le
        _ ≤ (K : ℝ) * ∫ _ in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K),
              (δ_target / (3 * Real.sqrt L)) := by
            have hint_abs : IntegrableOn (fun t ↦ |φ t - φ x|)
                (Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) volume :=
              ((hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).sub
                (integrableOn_const (μ := volume) (hs := by simp [Real.volume_Ioc]))).norm.congr
                  (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
            exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_abs
              (integrableOn_const (μ := volume) (hs := by simp [Real.volume_Ioc]))
              measurableSet_Ioc hdiff_le) hKpos.le
        _ = δ_target / (3 * Real.sqrt L) := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, hlen,
              ENNReal.toReal_ofReal (by positivity), ← mul_assoc, mul_inv_cancel₀ hKpos.ne',
              one_mul]
    have hint_diff : IntegrableOn (fun x ↦ (avgFn K φ x - φ x) ^ 2) (Ioc (0 : ℝ) L) volume := by
      have hmeas : Measurable (avgFn K φ) :=
        Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul (measurable_const.indicator measurableSet_Ioc)
      exact IntegrableOn.of_bound (by simp [Real.volume_Ioc])
        ((hmeas.sub hφ_cont.measurable).pow_const 2).aestronglyMeasurable
        ((δ_target / (3 * Real.sqrt L)) ^ 2)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            have hpos_r : 0 ≤ δ_target / (3 * Real.sqrt L) := by positivity
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (avgFn K φ x - φ x)]) (hpt x hx))
    calc ∫ x in Ioc (0 : ℝ) L, (avgFn K φ x - φ x) ^ 2
        ≤ ∫ _ in Ioc (0 : ℝ) L, (δ_target / (3 * Real.sqrt L)) ^ 2 :=
          setIntegral_mono_on hint_diff
            (integrableOn_const (μ := volume) (hs := by simp [Real.volume_Ioc]))
            measurableSet_Ioc fun x hx ↦ by
              have hpos_r : 0 ≤ δ_target / (3 * Real.sqrt L) := by positivity
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (avgFn K φ x - φ x)]) (hpt x hx)
      _ = (δ_target / 3) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hLpos.le, div_pow, mul_pow, Real.sq_sqrt hLpos.le]
          field_simp
  -- Triangle inequality in `L²(Ioc 0 L)` gives `‖avgFn K (airyDeriv uL) - airyDeriv uL‖ ≤ δ`.
  have havg_lin : ∀ x, avgFn K (airyDeriv uL) x - avgFn K φ x =
      avgFn K (fun t ↦ airyDeriv uL t - φ t) x := fun x ↦ by
    dsimp only [avgFn, avgVal]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K) ⊆ Ioc (0 : ℝ) L :=
      Ioc_subset_Ioc (by positivity) ((div_le_iff₀ hKpos).mpr (by exact_mod_cast j.isLt))
    have h1 : IntegrableOn (airyDeriv uL : ℝ → ℝ)
        (Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) volume :=
      integrableOn_Ioc_of_airyL2 (airyDeriv uL) (by positivity)
    have h2 : IntegrableOn φ (Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) volume :=
      hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← sub_mul, ← mul_sub, ← integral_sub h1 h2]
  have havg_mem : MemLp (avgFn K (airyDeriv uL)) 2 airyMeasure := by
    refine memLp_finsetSum _ fun j _ ↦ ?_
    exact (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ)
      (Or.inr (airyMeasure_Ioc_lt_top _ _).ne)).const_mul _
  let gV : AiryL2 := havg_mem.toLp (avgFn K (airyDeriv uL))
  -- Check `∫_0^x gV = 0` for `x ≥ L` since `∫_0^L avgFn = ∫_0^L airyDeriv uL = airyEval uL L = 0`.
  have hgV_zero_tail (x : ℝ) (hx : (L : ℝ) ≤ x) :
      ∫ t in (0 : ℝ)..x, (gV : ℝ → ℝ) t = 0 := by
    rw [intervalIntegral.integral_of_le (hLpos.le.trans hx)]
    have hae : (gV : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] avgFn K (airyDeriv uL) :=
      ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1) (MemLp.coeFn_toLp havg_mem)
    rw [integral_congr_ae hae]
    have h0_out : ∀ t ∈ Ioc (L : ℝ) x, avgFn K (airyDeriv uL) t = 0 := fun t ht ↦ by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hle : (((j.val + 1 : ℕ) : ℝ) / K) ≤ L :=
        (div_le_iff₀ hKpos).mpr (by exact_mod_cast j.isLt)
      rw [Set.indicator_of_notMem (fun (hmem : t ∈ Ioc _ _) ↦ not_lt.mpr (hmem.2.trans hle) ht.1),
        mul_zero]
    have hunion : Ioc (0 : ℝ) x = Ioc (0 : ℝ) L ∪ Ioc (L : ℝ) x :=
      (Ioc_union_Ioc_eq_Ioc hLpos.le hx).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) L) (Ioc (L : ℝ) x) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have hint_gV : IntegrableOn (avgFn K (airyDeriv uL)) (Ioc (0 : ℝ) x) volume := by
      have hmemx : MemLp (avgFn K (airyDeriv uL)) 2 (volume.restrict (Ioc 0 x)) :=
        havg_mem.mono_measure (restrict_le_airyMeasure (fun t (ht : t ∈ Ioc (0 : ℝ) x) ↦ ht.1))
      have _ : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) x)) := ⟨by simp [Real.volume_Ioc]⟩
      exact hmemx.integrable one_le_two
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hint_gV.mono_set (Ioc_subset_Ioc_right hx))
      (hint_gV.mono_set (Ioc_subset_Ioc_left hLpos.le)),
      setIntegral_eq_zero_of_forall_eq_zero h0_out, add_zero]
    -- Integral of `avgFn` over `(0, L]` equals `∫_0^L airyDeriv uL = airyEval uL L = 0`!
    have hsum_eq : ∫ t in Ioc (0 : ℝ) L, avgFn K (airyDeriv uL) t =
        ∑ j : Fin (L * K), ∫ t in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K),
          (airyDeriv uL : ℝ → ℝ) t := by
      dsimp only [avgFn]
      rw [integral_finsetSum _ fun j _ ↦
        (integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator measurableSet_Ioc
          |>.const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K) ⊆ Ioc (0 : ℝ) L :=
        Ioc_subset_Ioc (by positivity) ((div_le_iff₀ hKpos).mpr (by exact_mod_cast j.isLt))
      rw [integral_const_mul, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc]
      have hlen : (((j.val + 1 : ℕ) : ℝ) / K) - (j.val : ℝ) / K = (K : ℝ)⁻¹ := by
        push_cast; field_simp; ring
      rw [hlen, ENNReal.toReal_ofReal (by positivity)]
      dsimp only [avgVal]; field_simp
    have hpart_u : ∫ t in Ioc (0 : ℝ) L, (airyDeriv uL : ℝ → ℝ) t =
        ∑ j : Fin (L * K), ∫ t in Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K),
          (airyDeriv uL : ℝ → ℝ) t := by
      have hrec : ∀ m : ℕ, m ≤ L * K →
          ∫ t in Ioc (0 : ℝ) ((m : ℝ) / K), (airyDeriv uL : ℝ → ℝ) t =
            ∑ j ∈ Finset.range m, ∫ t in Ioc ((j : ℝ) / K) (((j + 1 : ℕ) : ℝ) / K),
              (airyDeriv uL : ℝ → ℝ) t := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
          have hle1 : (0 : ℝ) ≤ (m : ℝ) / K := by positivity
          have hle2 : (m : ℝ) / K ≤ ((m + 1 : ℕ) : ℝ) / K := by gcongr; omega
          rw [← Ioc_union_Ioc_eq_Ioc hle1 hle2, setIntegral_union
            (Set.disjoint_left.mpr fun t (h1 : t ∈ Ioc _ _) (h2 : t ∈ Ioc _ _) ↦
              not_lt.mpr h1.2 h2.1) measurableSet_Ioc
            (integrableOn_Ioc_of_airyL2 (airyDeriv uL) le_rfl)
            (integrableOn_Ioc_of_airyL2 (airyDeriv uL) hle1)]
      have htop : ((L * K : ℕ) : ℝ) / K = L := by push_cast; field_simp
      rw [← htop, hrec (L * K) le_rfl, ← Fin.sum_univ_eq_sum_range]
    rw [hsum_eq, ← hpart_u, ← intervalIntegral.integral_of_le hLpos.le]
    simpa only [airyEval_def] using huL_zero L le_rfl
  -- Build `v : AiryFormSpace` from `gV`!
  have hwV : MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (gV : ℝ → ℝ) t)
      2 airyMeasure := by
    have hcont : ContinuousOn (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, (gV : ℝ → ℝ) t) (Ici 0) := by
      refine Metric.continuousOn_iff.mpr fun x hx r hr ↦ ?_
      by_cases h0 : ‖gV‖ = 0
      · exact ⟨1, zero_lt_one, fun y hy _ ↦ by
          rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left
            (intervalIntegrable_of_airyL2 gV le_rfl hy) (intervalIntegrable_of_airyL2 gV le_rfl hx)]
          have hbd := abs_intervalIntegral_airyL2_le gV hx hy
          rw [h0, mul_zero] at hbd; exact hbd.trans_lt hr⟩
      · have hpos : 0 < ‖gV‖ := (norm_nonneg _).lt_of_ne' h0
        refine ⟨(r / ‖gV‖) ^ 2, by positivity, fun y hy hxy ↦ ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        rw [intervalIntegral.integral_interval_sub_left
          (intervalIntegrable_of_airyL2 gV le_rfl hy) (intervalIntegrable_of_airyL2 gV le_rfl hx)]
        have hsqrt : Real.sqrt |y - x| < r / ‖gV‖ := by
          rw [← Real.sqrt_sq (div_nonneg hr.le hpos.le)]
          exact Real.sqrt_lt_sqrt (abs_nonneg _) hxy
        exact (abs_intervalIntegral_airyL2_le gV hx hy).trans_lt
          ((mul_lt_mul_of_pos_right hsqrt hpos).trans_eq (div_mul_cancel₀ r hpos.ne'))
    have hmeas : AEStronglyMeasurable
        (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (gV : ℝ → ℝ) t) airyMeasure :=
      aestronglyMeasurable_airyMeasure_of_continuousOn
        ((Continuous.continuousOn (by fun_prop)).mul (hcont.mono Ioi_subset_Ici_self))
    have hdom : MemLp (Set.indicator (Ioc (0 : ℝ) L)
        (fun _ : ℝ ↦ Real.sqrt (1 + L) * (Real.sqrt L * ‖gV‖))) 2 airyMeasure :=
      memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet _
        (Or.inr (airyMeasure_Ioc_lt_top _ _).ne)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hxL : x ≤ L
    · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) L from ⟨hx, hxL⟩)]
      have h1 : Real.sqrt (1 + x) ≤ Real.sqrt (1 + L) := Real.sqrt_le_sqrt (by linarith)
      have h2 := abs_integral_Ioc_airyL2_le gV le_rfl hx.le
      rw [sub_zero] at h2
      have h3 : Real.sqrt x * ‖gV‖ ≤ Real.sqrt L * ‖gV‖ :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxL) (norm_nonneg _)
      exact mul_le_mul h1 (h2.trans h3) (abs_nonneg _) (Real.sqrt_nonneg _)
    · rw [Set.indicator_of_notMem (by simp [hxL]), hgV_zero_tail x (not_le.mp hxL).le,
        abs_zero, mul_zero]
  let v : AiryFormSpace := mkAiryFormSpace gV hwV
  -- Bound `‖airyDeriv (v - uL)‖ ≤ δ_target` and `‖airyWeight (v - uL)‖ ≤ L * √(1 + L) * δ_target`!
  have hd_diff_le : ‖airyDeriv (v - uL)‖ ≤ δ_target := by
    have hsq : ‖airyDeriv (v - uL)‖ ^ 2 ≤ δ_target ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) L ∪ Ioi (L : ℝ) := by
        ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
        exact ⟨fun hx ↦ (le_or_gt x L).imp (fun h ↦ ⟨hx, h⟩) id,
          fun h ↦ h.elim And.left (lt_trans hLpos)⟩
      have hdisj : Disjoint (Ioc (0 : ℝ) L) (Ioi (L : ℝ)) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2
      have hint_sq := (Lp.memLp (airyDeriv (v - uL))).integrable_sq
      have houter : ∫ x in Ioi (L : ℝ), ⟪airyDeriv (v - uL) x, airyDeriv (v - uL) x⟫_ℝ = 0 := by
        refine integral_eq_zero_of_ae ?_
        have hsub : Ioi (L : ℝ) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hLpos.le
        filter_upwards [ae_restrict_of_airyMeasure hsub (Lp.coeFn_sub gV (airyDeriv uL)),
          ae_restrict_of_airyMeasure hsub (MemLp.coeFn_toLp havg_mem),
          huL_deriv0, ae_restrict_mem measurableSet_Ioi] with x h1 h2 h3 (hx : (L : ℝ) < x)
        have h0 : avgFn K (airyDeriv uL) x = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have hle : (((j.val + 1 : ℕ) : ℝ) / K) ≤ L :=
            (div_le_iff₀ hKpos).mpr (by exact_mod_cast j.isLt)
          rw [Set.indicator_of_notMem (fun (hmem : x ∈ Ioc _ _) ↦ not_lt.mpr (hmem.2.trans hle) hx),
            mul_zero]
        rw [airyDeriv_sub, airyDeriv_mkAiryFormSpace, h1, Pi.sub_apply, h2, h0, h3]; simp
      have hint_in : IntegrableOn (fun x ↦ ⟪airyDeriv (v - uL) x, airyDeriv (v - uL) x⟫_ℝ)
          (Ioc (0 : ℝ) L) volume :=
        (hint_sq.mono_measure (restrict_le_airyMeasure (by rw [hunion]; exact subset_union_left)))
          |>.congr (Eventually.of_forall fun _ ↦ by simp [sq])
      have hint_out : IntegrableOn (fun x ↦ ⟪airyDeriv (v - uL) x, airyDeriv (v - uL) x⟫_ℝ)
          (Ioi (L : ℝ)) volume :=
        (hint_sq.mono_measure (restrict_le_airyMeasure (by rw [hunion]; exact subset_union_right)))
          |>.congr (Eventually.of_forall fun _ ↦ by simp [sq])
      rw [congrArg (fun μ ↦ ∫ a, ⟪airyDeriv (v - uL) a, airyDeriv (v - uL) a⟫_ℝ ∂μ)
        airyMeasure_def]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_in hint_out, houter, add_zero]
      have heq_in : ∫ x in Ioc (0 : ℝ) L, ⟪airyDeriv (v - uL) x, airyDeriv (v - uL) x⟫_ℝ =
          ∫ x in Ioc (0 : ℝ) L, (avgFn K (airyDeriv uL) x - airyDeriv uL x) ^ 2 := by
        refine integral_congr_ae ?_
        have hsub : Ioc (0 : ℝ) L ⊆ Ioi (0 : ℝ) := fun x hx ↦ hx.1
        filter_upwards [ae_restrict_of_airyMeasure hsub (Lp.coeFn_sub gV (airyDeriv uL)),
          ae_restrict_of_airyMeasure hsub (MemLp.coeFn_toLp havg_mem)] with x h1 h2
        rw [RCLike.inner_apply, conj_trivial, airyDeriv_sub, airyDeriv_mkAiryFormSpace, h1,
          Pi.sub_apply]
        dsimp only [gV]
        rw [h2, sq]
      rw [heq_in]
      -- Triangle inequality in `Lp ℝ 2 μL`: `avg uL - uL = avg(uL - φ) + (avg φ - φ) + (φ - uL)`.
      have hφ_mem : MemLp φ 2 μL := by
        have _ : IsFiniteMeasure μL := ⟨by simp [μL, Real.volume_Ioc]⟩
        exact MemLp.of_bound hφ_cont.aestronglyMeasurable ‖φb‖
          (Eventually.of_forall fun x ↦ φb.norm_coe_le_norm x)
      have hμL_lt (j : Fin (L * K)) :
          μL (Ioc ((j.val : ℝ) / K) (((j.val + 1 : ℕ) : ℝ) / K)) ≠ ∞ := by
        rw [Measure.restrict_apply measurableSet_Ioc]
        exact ((measure_mono inter_subset_right).trans_lt (by simp [Real.volume_Ioc])).ne
      have havg_uφ_mem : MemLp (avgFn K (fun t ↦ airyDeriv uL t - φ t)) 2 μL := by
        refine memLp_finsetSum _ fun j _ ↦ ?_
        exact (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ)
          (Or.inr (hμL_lt j))).const_mul _
      have havg_φ_mem : MemLp (avgFn K φ) 2 μL := by
        refine memLp_finsetSum _ fun j _ ↦ ?_
        exact (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℝ)
          (Or.inr (hμL_lt j))).const_mul _
      let a1 : Lp ℝ 2 μL := havg_uφ_mem.toLp _
      let a2 : Lp ℝ 2 μL := (havg_φ_mem.sub hφ_mem).toLp (avgFn K φ - φ)
      let a3 : Lp ℝ 2 μL := (hφ_mem.sub huL_memL).toLp (φ - airyDeriv uL)
      have hnorm_a (f : ℝ → ℝ) (hf : MemLp f 2 μL) :
          ‖hf.toLp f‖ ^ 2 = ∫ x in Ioc (0 : ℝ) L, (f x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hf] with x hx
        rw [RCLike.inner_apply, conj_trivial, hx, sq]
      have ha1 : ‖a1‖ ≤ δ_target / 3 := by
        have h1 : ‖a1‖ ^ 2 ≤ (δ_target / 3) ^ 2 :=
          (hnorm_a _ _).trans_le ((havg_sq_le K hK _ (huL_memL.sub hφ_mem)).trans hφ_L2)
        nlinarith [norm_nonneg a1]
      have ha2 : ‖a2‖ ≤ δ_target / 3 := by
        have h2 : ‖a2‖ ^ 2 ≤ (δ_target / 3) ^ 2 := (hnorm_a _ _).trans_le hφ_avg_L2
        nlinarith [norm_nonneg a2]
      have ha3 : ‖a3‖ ≤ δ_target / 3 := by
        have h3 : ‖a3‖ ^ 2 ≤ (δ_target / 3) ^ 2 := by
          rw [hnorm_a _ _]
          simpa only [Pi.sub_apply,
            show ∀ x, (φ x - airyDeriv uL x) ^ 2 = (airyDeriv uL x - φ x) ^ 2 from
              fun _ ↦ by ring] using hφ_L2
        nlinarith [norm_nonneg a3]
      have hsum_norm : ‖a1 + a2 + a3‖ ≤ δ_target := by
        calc ‖a1 + a2 + a3‖ ≤ ‖a1 + a2‖ + ‖a3‖ := norm_add_le _ _
          _ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ := by gcongr; exact norm_add_le _ _
          _ ≤ δ_target / 3 + δ_target / 3 + δ_target / 3 := by linarith
          _ = δ_target := by ring
      have hsum_eq : ‖a1 + a2 + a3‖ ^ 2 =
          ∫ x in Ioc (0 : ℝ) L, (avgFn K (airyDeriv uL) x - airyDeriv uL x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (a1 + a2) a3, Lp.coeFn_add a1 a2,
          MemLp.coeFn_toLp havg_uφ_mem, MemLp.coeFn_toLp (havg_φ_mem.sub hφ_mem),
          MemLp.coeFn_toLp (hφ_mem.sub huL_memL)] with x h1 h2 h3 h4 h5
        rw [RCLike.inner_apply, conj_trivial]
        simp only [Pi.add_apply] at h1 h2
        rw [h1, h2, h3, h4, h5, Pi.sub_apply, Pi.sub_apply, ← havg_lin x]; ring
      rw [← hsum_eq]
      nlinarith [norm_nonneg (a1 + a2 + a3)]
    nlinarith [norm_nonneg (airyDeriv (v - uL))]
  have hw_diff_le : ‖airyWeight (v - uL)‖ ≤ L * Real.sqrt (1 + L) * δ_target := by
    have hsq : ‖airyWeight (v - uL)‖ ^ 2 ≤ (L * Real.sqrt (1 + L) * δ_target) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) L ∪ Ioi (L : ℝ) := by
        ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
        exact ⟨fun hx ↦ (le_or_gt x L).imp (fun h ↦ ⟨hx, h⟩) id,
          fun h ↦ h.elim And.left (lt_trans hLpos)⟩
      have hdisj : Disjoint (Ioc (0 : ℝ) L) (Ioi (L : ℝ)) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2
      have hint_sq := (Lp.memLp (airyWeight (v - uL))).integrable_sq
      have houter : ∫ x in Ioi (L : ℝ), ⟪airyWeight (v - uL) x, airyWeight (v - uL) x⟫_ℝ = 0 := by
        refine integral_eq_zero_of_ae ?_
        have hsub : Ioi (L : ℝ) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hLpos.le
        filter_upwards [ae_restrict_of_airyMeasure hsub (airyWeight_ae_eq (v - uL)),
          ae_restrict_mem measurableSet_Ioi] with x h1 (hx : (L : ℝ) < x)
        have hev : airyEval (v - uL) x = 0 := by
          have := intervalIntegral_airyL2_add (airyDeriv (v - uL)) (airyDeriv uL)
            (hLpos.trans hx).le
          rw [show airyDeriv (v - uL) + airyDeriv uL = airyDeriv v from by
            rw [← airyDeriv_add, sub_add_cancel]] at this
          have hv0 : airyEval v x = 0 := by
            rw [airyEval_def, airyDeriv_mkAiryFormSpace]; exact hgV_zero_tail x hx.le
          have hu0 : airyEval uL x = 0 := huL_zero x hx.le
          rw [airyEval_def] at hv0 hu0 ⊢
          linarith
        rw [RCLike.inner_apply, conj_trivial, h1, hev, mul_zero, mul_zero]; rfl
      have hint_in : IntegrableOn (fun x ↦ ⟪airyWeight (v - uL) x, airyWeight (v - uL) x⟫_ℝ)
          (Ioc (0 : ℝ) L) volume :=
        (hint_sq.mono_measure (restrict_le_airyMeasure (by rw [hunion]; exact subset_union_left)))
          |>.congr (Eventually.of_forall fun _ ↦ by simp [sq])
      have hint_out : IntegrableOn (fun x ↦ ⟪airyWeight (v - uL) x, airyWeight (v - uL) x⟫_ℝ)
          (Ioi (L : ℝ)) volume :=
        (hint_sq.mono_measure (restrict_le_airyMeasure (by rw [hunion]; exact subset_union_right)))
          |>.congr (Eventually.of_forall fun _ ↦ by simp [sq])
      rw [congrArg (fun μ ↦ ∫ a, ⟪airyWeight (v - uL) a, airyWeight (v - uL) a⟫_ℝ ∂μ)
        airyMeasure_def]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_in hint_out, houter, add_zero]
      calc ∫ x in Ioc (0 : ℝ) L, ⟪airyWeight (v - uL) x, airyWeight (v - uL) x⟫_ℝ
          ≤ ∫ _ in Ioc (0 : ℝ) L, ((1 + (L : ℝ)) * L * δ_target ^ 2) := by
            refine setIntegral_mono_ae_restrict hint_in
              (integrableOn_const (hs := by simp [Real.volume_Ioc])) ?_
            filter_upwards [ae_restrict_of_airyMeasure (fun x (hx : x ∈ Ioc (0 : ℝ) L) ↦ hx.1)
              (airyWeight_ae_eq (v - uL)), ae_restrict_mem measurableSet_Ioc] with x h1 hx
            rw [RCLike.inner_apply, conj_trivial, h1, ← sq, mul_pow,
              Real.sq_sqrt (by linarith [hx.1])]
            have hbd := abs_airyEval_sub_le (v - uL) le_rfl hx.1.le
            rw [airyEval_zero_arg, sub_zero, sub_zero, abs_of_nonneg hx.1.le] at hbd
            have hsq_e : airyEval (v - uL) x ^ 2 ≤ L * δ_target ^ 2 := by
              have h1' : |airyEval (v - uL) x| ≤ Real.sqrt L * δ_target :=
                hbd.trans (mul_le_mul (Real.sqrt_le_sqrt hx.2) hd_diff_le (norm_nonneg _)
                  (Real.sqrt_nonneg _))
              have hpos_r : 0 ≤ Real.sqrt L * δ_target := by positivity
              rw [← sq_abs]
              calc |airyEval (v - uL) x| ^ 2 ≤ (Real.sqrt L * δ_target) ^ 2 :=
                    sq_le_sq' (by linarith [abs_nonneg (airyEval (v - uL) x)]) h1'
                _ = L * δ_target ^ 2 := by rw [mul_pow, Real.sq_sqrt hLpos.le]
            have h1x : 1 + x ≤ 1 + (L : ℝ) := by linarith [hx.2]
            calc (1 + x) * airyEval (v - uL) x ^ 2
                ≤ (1 + (L : ℝ)) * (L * δ_target ^ 2) :=
                  mul_le_mul h1x hsq_e (sq_nonneg _) (by positivity)
              _ = (1 + (L : ℝ)) * L * δ_target ^ 2 := by ring
        _ = (L * Real.sqrt (1 + L) * δ_target) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hLpos.le, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hrhs : 0 ≤ (L : ℝ) * Real.sqrt (1 + L) * δ_target := by positivity
    nlinarith [norm_nonneg (airyWeight (v - uL))]
  have hvuL : ‖v - uL‖ < ε / 2 := by
    have hsq := airyFormSpace_norm_sq_eq (v - uL)
    have h1 : ‖v - uL‖ ≤ ‖airyDeriv (v - uL)‖ + ‖airyWeight (v - uL)‖ := by
      nlinarith [norm_nonneg (v - uL), norm_nonneg (airyDeriv (v - uL)),
        norm_nonneg (airyWeight (v - uL))]
    have h2 : ‖airyDeriv (v - uL)‖ + ‖airyWeight (v - uL)‖ ≤
        (1 + L * Real.sqrt (1 + L)) * δ_target := by linarith
    have h3 : (1 + L * Real.sqrt (1 + L)) * δ_target = ε / 4 := by
      dsimp only [δ_target]; field_simp
    linarith
  refine ⟨L, K, hL, hK, v, avgVal K (airyDeriv uL),
    fun x hx ↦ by rw [airyEval_def, airyDeriv_mkAiryFormSpace]; exact hgV_zero_tail x hx,
    by rw [airyDeriv_mkAiryFormSpace]; exact MemLp.coeFn_toLp havg_mem, ?_⟩
  calc ‖v - u‖ = ‖(v - uL) + (uL - u)‖ := by congr 1; abel
    _ ≤ ‖v - uL‖ + ‖uL - u‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hvuL huL_norm
    _ = ε := add_halves ε

end ProbabilityTheory
