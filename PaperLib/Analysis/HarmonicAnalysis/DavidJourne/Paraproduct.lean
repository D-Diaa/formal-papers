module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure
public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.Basic
public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.DistIntegral
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.Prod

/-!
# BMO Paraproduct Operators and Carleson-Measure $L^2$ Boundedness

Constructs the continuous Calderón-wavelet paraproduct operator $\Pi_b$ for $b \in \mathrm{BMO}(V)$
and establishes its $L^2(V; \mathbb{C})$ boundedness via Carleson's embedding theorem
(`MeasureTheory.lintegral_rpow_le_carleson_mul_lintegral_rpow` and
`MeasureTheory.exists_lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction`):

* `MeasureTheory.continuousOn_calderonQFun`, `MeasureTheory.exists_norm_calderonQFun_le_bmo`:
  continuity and uniform BMO bound for $Q_t b(z)$.
* `MeasureTheory.paraproductCarlesonDensity`, `MeasureTheory.paraproductCarlesonMeasure`,
  `MeasureTheory.paraproductCarlesonMeasure_carlesonTent`,
  `MeasureTheory.exists_isCarlesonMeasureWith_paraproduct`,
  `MeasureTheory.isCarlesonMeasure_paraproduct`, `MeasureTheory.carlesonConst_paraproduct_le`,
  `MeasureTheory.isCarlesonMeasureWith_carlesonConst_paraproduct`: the Carleson measure
  $\|Q_t b(z)\|^2 \, dz \, dt / t$, tent evaluation, and Carleson constant bounds.
* `MeasureTheory.lintegral_rpow_paraproductCarlesonMeasure_le_nontangentialMaximalFunction`,
  `MeasureTheory.lintegral_rpow_calderonPFun_paraproductCarlesonMeasure_le`,
  `MeasureTheory.lintegral_enorm_calderonQFun_mul_calderonPFun_sq_le`: Carleson $L^p$ and $L^2$
  embedding bounds for `paraproductCarlesonMeasure b`.
* `MeasureTheory.paraproductOp`, `MeasureTheory.inner_paraproductOp`,
  `MeasureTheory.exists_opNorm_paraproductOp_le`,
  `MeasureTheory.paraproductDistOp`, `MeasureTheory.hasWeakBoundednessProperty_paraproductDistOp`:
  bounded $L^2$ paraproduct operator $\Pi_b$ and its induced distributional operator.
* `MeasureTheory.paraproductTransposeOp`, `MeasureTheory.paraproductTransposeDistOp`:
  complex-bilinear transpose $T_2^t = \overline{T_2^\dagger \bar{\cdot}}$ preserving $L^2$
  boundedness and swapping real test-function pairings.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

namespace MeasureTheory

section Paraproduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

omit [Nontrivial V] in
private lemma exists_sup_calderonPhi :
    ∃ M : ℝ, 0 < M ∧ ∀ x : V, ‖calderonPhi x‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    (hasCompactSupport_calderonPhi (V := V)).exists_bound_of_continuous
      contDiff_calderonPhi.continuous
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun x ↦ (hC x).trans (le_max_left C 1)⟩

omit [Nontrivial V] in
private lemma exists_sup_calderonPsi :
    ∃ M : ℝ, 0 < M ∧ ∀ x : V, ‖calderonPsi x‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    (hasCompactSupport_calderonPsi (V := V)).exists_bound_of_continuous
      contDiff_calderonPsi.continuous
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun x ↦ (hC x).trans (le_max_left C 1)⟩

omit [Nontrivial V] in
private lemma calderonPhiT_eq_dilate (t : ℝ) :
    (calderonPhiT t : V → ℝ) = calderonDilate calderonPhi t := by
  ext x; rw [calderonPhiT_apply, calderonDilate_apply]

omit [Nontrivial V] in
private lemma calderonPsiT_eq_dilate (t : ℝ) :
    (calderonPsiT t : V → ℝ) = calderonDilate calderonPsi t := by
  ext x; rw [calderonPsiT_apply, calderonDilate_apply]

omit [Nontrivial V] in
private lemma calderonPhiT_eq_zero_of_notMem_ball {t : ℝ} (ht : 0 < t) {z w : V}
    (hw : w ∉ ball z t) : calderonPhiT t (z - w) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ hw ?_
  have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPhiT_subset ht hm)
  rw [mem_ball, dist_comm, dist_eq_norm]
  linarith

omit [Nontrivial V] in
private lemma calderonPsiT_eq_zero_of_notMem_ball {t : ℝ} (ht : 0 < t) {z w : V}
    (hw : w ∉ ball z t) : calderonPsiT t (z - w) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hm ↦ hw ?_
  have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset ht hm)
  rw [mem_ball, dist_comm, dist_eq_norm]
  linarith

omit [Nontrivial V] in
private lemma integrable_calderonPhiT_mul_of_locallyIntegrable {t : ℝ} (ht : 0 < t) (z : V)
    {f : V → ℂ} (hf : LocallyIntegrable f volume) :
    Integrable (fun w : V ↦ (calderonPhiT t (z - w) : ℂ) * f w) volume := by
  have hcont : Continuous (fun w : V ↦ calderonPhiT t (z - w)) := by
    rw [calderonPhiT_eq_dilate]
    exact (contDiff_calderonDilate contDiff_calderonPhi t).continuous.comp
      (continuous_const.sub continuous_id)
  have hcs : HasCompactSupport (fun w : V ↦ calderonPhiT t (z - w)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z t) fun w hw ↦ by
      by_contra hnot
      exact hw (calderonPhiT_eq_zero_of_notMem_ball ht fun h ↦ hnot (ball_subset_closedBall h))
  simpa only [Complex.real_smul] using hf.integrable_smul_left_of_hasCompactSupport hcont hcs

omit [Nontrivial V] in
private lemma integrable_calderonPsiT_mul_of_locallyIntegrable {t : ℝ} (ht : 0 < t) (z : V)
    {f : V → ℂ} (hf : LocallyIntegrable f volume) :
    Integrable (fun w : V ↦ (calderonPsiT t (z - w) : ℂ) * f w) volume := by
  have hcont : Continuous (fun w : V ↦ calderonPsiT t (z - w)) := by
    rw [calderonPsiT_eq_dilate]
    exact (contDiff_calderonDilate contDiff_calderonPsi t).continuous.comp
      (continuous_const.sub continuous_id)
  have hcs : HasCompactSupport (fun w : V ↦ calderonPsiT t (z - w)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z t) fun w hw ↦ by
      by_contra hnot
      exact hw (calderonPsiT_eq_zero_of_notMem_ball ht fun h ↦ hnot (ball_subset_closedBall h))
  simpa only [Complex.real_smul] using hf.integrable_smul_left_of_hasCompactSupport hcont hcs

omit [Nontrivial V] in
private lemma lintegral_enorm_sq_Lp (u : Lp ℂ 2 (volume : Measure V)) :
    ∫⁻ z : V, ‖u z‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hmem := Lp.memLp u
  have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hmem.aestronglyMeasurable
  rw [ENNReal.toReal_ofNat] at he
  have hcast : (∫⁻ z : V, ‖u z‖ₑ ^ (2 : ℕ)) = ∫⁻ z : V, ‖u z‖ₑ ^ (2 : ℝ) :=
    lintegral_congr fun z ↦ (ENNReal.rpow_natCast ‖u z‖ₑ 2).symm
  rw [hcast, Lp.norm_def, sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, ← sq, he, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

omit [Nontrivial V] in
private lemma prod_restrict_Ioi_eq :
    (volume : Measure V).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume.prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
  rw [← Measure.prod_restrict, Measure.restrict_univ]

omit [Nontrivial V] in
/-- Continuity of `(z, t) ↦ calderonQFun t b z` on the open upper half-space `V × (0, ∞)` for any
locally integrable `b : V → ℂ`. -/
theorem continuousOn_calderonQFun {b : V → ℂ} (hb : LocallyIntegrable b volume) :
    ContinuousOn (fun q : V × ℝ ↦ calderonQFun q.2 b q.1) (univ ×ˢ Ioi (0 : ℝ)) := by
  refine (isOpen_univ.prod isOpen_Ioi).continuousOn_iff.mpr fun ⟨z₀, t₀⟩ hq ↦ ?_
  have ht₀ : 0 < t₀ := hq.2
  obtain ⟨M, _, hM⟩ := exists_sup_calderonPsi (V := V)
  set n := finrank ℝ V
  set U : Set (V × ℝ) := ball z₀ (t₀ / 2) ×ˢ Ioo (t₀ / 2) (2 * t₀)
  have hU_mem : U ∈ 𝓝 (z₀, t₀) :=
    (isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨mem_ball_self (by positivity), by constructor <;> linarith⟩
  set bound : V → ℝ := (ball z₀ (2 * t₀)).indicator fun w ↦
    M * ((t₀ / 2) ^ n)⁻¹ * ‖b w‖
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (((hb.integrableOn_isCompact (isCompact_closedBall z₀ (2 * t₀))).mono_set
        ball_subset_closedBall).norm.const_mul _)
  have hcont_at : ContinuousAt (fun q : V × ℝ ↦ ∫ w : V, (calderonPsiT q.2 (q.1 - w) : ℂ) * b w)
      (z₀, t₀) := by
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · filter_upwards [hU_mem] with q _
      have hψ_cont : Continuous (fun w : V ↦ (calderonPsiT q.2 (q.1 - w) : ℂ)) := by
        rw [calderonPsiT_eq_dilate]
        exact Complex.continuous_ofReal.comp
          ((contDiff_calderonDilate contDiff_calderonPsi q.2).continuous.comp
            (continuous_const.sub continuous_id))
      exact hψ_cont.aestronglyMeasurable.mul hb.aestronglyMeasurable
    · filter_upwards [hU_mem] with q hqU
      refine .of_forall fun w ↦ ?_
      have htq : 0 < q.2 := lt_trans (by positivity) hqU.2.1
      dsimp only [bound]
      by_cases hw : w ∈ ball z₀ (2 * t₀)
      · rw [indicator_of_mem hw, norm_mul, Complex.norm_real, calderonPsiT_apply,
          norm_mul, Real.norm_of_nonneg (by positivity)]
        have hpow : (q.2 ^ n)⁻¹ ≤ ((t₀ / 2) ^ n)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hqU.2.1.le n)
        have h1 : (q.2 ^ n)⁻¹ * ‖calderonPsi (q.2⁻¹ • (q.1 - w))‖ ≤
            M * ((t₀ / 2) ^ n)⁻¹ := by
          calc (q.2 ^ n)⁻¹ * ‖calderonPsi (q.2⁻¹ • (q.1 - w))‖
              ≤ ((t₀ / 2) ^ n)⁻¹ * M :=
                mul_le_mul hpow (hM _) (norm_nonneg _) (by positivity)
            _ = M * ((t₀ / 2) ^ n)⁻¹ := mul_comm _ _
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      · rw [indicator_of_notMem hw]
        have hzero : calderonPsiT q.2 (q.1 - w) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hm ↦ hw ?_
          have h1 := mem_closedBall_zero_iff.mp (tsupport_calderonPsiT_subset htq hm)
          rw [← dist_eq_norm, dist_comm] at h1
          have hd2 : dist q.1 z₀ < t₀ / 2 := hqU.1
          have hq2 : q.2 < 2 * t₀ := hqU.2.2
          have htri : dist w z₀ ≤ dist w q.1 + dist q.1 z₀ := dist_triangle w q.1 z₀
          rw [mem_ball]
          linarith
        rw [hzero, Complex.ofReal_zero, zero_mul, norm_zero]
    · refine .of_forall fun w ↦ ?_
      have hψ_at : ContinuousAt (fun q : V × ℝ ↦ calderonPsiT q.2 (q.1 - w)) (z₀, t₀) := by
        have heq : (fun q : V × ℝ ↦ calderonPsiT q.2 (q.1 - w)) =
            fun q : V × ℝ ↦ (q.2 ^ n)⁻¹ * calderonPsi (q.2⁻¹ • (q.1 - w)) := by
          ext q; rw [calderonPsiT_apply]
        rw [heq]
        refine ContinuousAt.mul ((continuousAt_snd.pow n).inv₀ (pow_pos ht₀ n).ne') ?_
        refine contDiff_calderonPsi.continuous.continuousAt.comp ?_
        exact (continuousAt_snd.inv₀ ht₀.ne').smul (continuousAt_fst.sub continuousAt_const)
      exact (Complex.continuous_ofReal.continuousAt.comp hψ_at).mul continuousAt_const
  simpa only [calderonQFun_apply] using hcont_at

/-- Uniform BMO sup-bound for the continuous wavelet coefficients `calderonQFun t b z`. -/
theorem exists_norm_calderonQFun_le_bmo :
    ∃ C : ℝ≥0, ∀ {b : V → ℂ}, TauCeti.MemBMO b volume → ∀ (z : V) {t : ℝ}, 0 < t →
      ‖calderonQFun t b z‖ ≤ C * (TauCeti.bmoSeminorm b volume).toReal := by
  obtain ⟨M, hM0, hM⟩ := exists_sup_calderonPsi (V := V)
  set n := finrank ℝ V
  set C : ℝ≥0 := Real.toNNReal (M * (volume (ball (0 : V) 1)).toReal)
  refine ⟨C, fun {b} hb z {t} ht ↦ ?_⟩
  set c : ℂ := ⨍ w in ball z t, b w
  have hint_const : ∫ w : V, (calderonPsiT t (z - w) : ℂ) * c = 0 := by
    rw [integral_mul_const, integral_complex_ofReal]
    have hsub : ∫ w : V, calderonPsiT t (z - w) = ∫ u : V, calderonPsiT t u := by
      simpa using integral_sub_left_eq_self (calderonPsiT t) volume z
    rw [hsub, integral_calderonPsiT ht, Complex.ofReal_zero, zero_mul]
  have hint_prod := integrable_calderonPsiT_mul_of_locallyIntegrable ht z hb.locallyIntegrable
  have hint_c := integrable_calderonPsiT_mul_of_locallyIntegrable ht z (locallyIntegrable_const c)
  have hsub : calderonQFun t b z = ∫ w in ball z t, (calderonPsiT t (z - w) : ℂ) * (b w - c) := by
    rw [calderonQFun_apply, ← sub_zero (∫ w : V, (calderonPsiT t (z - w) : ℂ) * b w),
      ← hint_const, ← integral_sub hint_prod hint_c]
    have hfn : (fun w : V ↦ (calderonPsiT t (z - w) : ℂ) * b w - (calderonPsiT t (z - w) : ℂ) * c) =
        fun w : V ↦ (calderonPsiT t (z - w) : ℂ) * (b w - c) := by
      ext w; ring
    rw [hfn]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
      rw [calderonPsiT_eq_zero_of_notMem_ball ht hw, Complex.ofReal_zero, zero_mul]).symm
  rw [hsub]
  have hb_ball : IntegrableOn b (ball z t) volume :=
    (hb.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall z t)).mono_set
      ball_subset_closedBall
  have hosc : ∫ w in ball z t, ‖b w - c‖ ≤
      (volume (ball z t)).toReal * (TauCeti.bmoSeminorm b volume).toReal := by
    have h1 := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b volume z t
    rw [setLAverage_eq] at h1
    have hle := (ENNReal.div_le_iff (measure_ball_pos volume z ht).ne' measure_ball_lt_top.ne).mp h1
    have hint_diff : IntegrableOn (fun w : V ↦ ‖b w - c‖) (ball z t) volume :=
      (hb_ball.sub (integrableOn_const measure_ball_lt_top.ne)).norm
    have hlint_eq : ENNReal.ofReal (∫ w in ball z t, ‖b w - c‖) =
        ∫⁻ w in ball z t, ‖b w - c‖ₑ := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun w ↦ ofReal_norm (b w - c)
    have hle' : ENNReal.ofReal (∫ w in ball z t, ‖b w - c‖) ≤
        ENNReal.ofReal ((volume (ball z t)).toReal * (TauCeti.bmoSeminorm b volume).toReal) := by
      rw [hlint_eq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal measure_ball_lt_top.ne,
        ENNReal.ofReal_toReal hb.bmoSeminorm_ne_top, mul_comm]
      exact hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg)).mp hle'
  have hvol : (volume (ball z t)).toReal = t ^ n * (volume (ball (0 : V) 1)).toReal := by
    rw [Measure.addHaar_ball volume z ht.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  calc ‖∫ w in ball z t, (calderonPsiT t (z - w) : ℂ) * (b w - c)‖
      ≤ ∫ w in ball z t, ‖(calderonPsiT t (z - w) : ℂ) * (b w - c)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w in ball z t, (M * (t ^ n)⁻¹) * ‖b w - c‖ := by
        refine setIntegral_mono_on ?_
          (((hb_ball.sub (integrableOn_const measure_ball_lt_top.ne)).norm).const_mul _)
          measurableSet_ball fun w _ ↦ ?_
        · exact ((hint_prod.sub hint_c).integrableOn.congr_fun (fun w _ ↦ by
            simp only [Pi.sub_apply]; ring) measurableSet_ball).norm
        · rw [norm_mul, Complex.norm_real, calderonPsiT_apply, norm_mul,
            Real.norm_of_nonneg (by positivity)]
          calc (t ^ n)⁻¹ * ‖calderonPsi (t⁻¹ • (z - w))‖ * ‖b w - c‖
              ≤ ((t ^ n)⁻¹ * M) * ‖b w - c‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hM _) (by positivity)) (norm_nonneg _)
            _ = (M * (t ^ n)⁻¹) * ‖b w - c‖ := by ring
    _ = (M * (t ^ n)⁻¹) * ∫ w in ball z t, ‖b w - c‖ := integral_const_mul _ _
    _ ≤ (M * (t ^ n)⁻¹) *
          ((volume (ball z t)).toReal * (TauCeti.bmoSeminorm b volume).toReal) :=
        mul_le_mul_of_nonneg_left hosc (by positivity)
    _ = (M * (volume (ball (0 : V) 1)).toReal) * (TauCeti.bmoSeminorm b volume).toReal := by
        rw [hvol]
        have htne : t ^ n ≠ 0 := (pow_pos ht n).ne'
        field_simp [htne]
    _ = C * (TauCeti.bmoSeminorm b volume).toReal := by
        rw [Real.coe_toNNReal _ (mul_nonneg hM0.le ENNReal.toReal_nonneg)]

/-- Carleson density `‖Q_t b(z)‖ₑ ^ 2 / t` on the open upper half-space `V × (0, ∞)`. -/
@[expose] noncomputable def paraproductCarlesonDensity (b : V → ℂ) : V × ℝ → ℝ≥0∞ :=
  (univ ×ˢ Ioi (0 : ℝ)).indicator fun q : V × ℝ ↦
    ‖calderonQFun q.2 b q.1‖ₑ ^ 2 / ENNReal.ofReal q.2

omit [Nontrivial V] in
/-- Definitional unfolding of `MeasureTheory.paraproductCarlesonDensity`. -/
theorem paraproductCarlesonDensity_def (b : V → ℂ) :
    paraproductCarlesonDensity b =
      (univ ×ˢ Ioi (0 : ℝ)).indicator fun q : V × ℝ ↦
        ‖calderonQFun q.2 b q.1‖ₑ ^ 2 / ENNReal.ofReal q.2 :=
  rfl

omit [Nontrivial V] in
@[simp]
theorem paraproductCarlesonDensity_apply_of_pos (b : V → ℂ) (z : V) {t : ℝ} (ht : 0 < t) :
    paraproductCarlesonDensity b (z, t) = ‖calderonQFun t b z‖ₑ ^ 2 / ENNReal.ofReal t := by
  simp [paraproductCarlesonDensity_def, ht]

omit [Nontrivial V] in
@[simp]
theorem paraproductCarlesonDensity_apply_of_nonpos (b : V → ℂ) (z : V) {t : ℝ} (ht : t ≤ 0) :
    paraproductCarlesonDensity b (z, t) = 0 := by
  simp [paraproductCarlesonDensity_def, ht]

/-- The Carleson measure `‖Q_t b(z)‖² dz dt / t` associated to `b : V → ℂ`. -/
@[expose] noncomputable def paraproductCarlesonMeasure (b : V → ℂ) : Measure (V × ℝ) :=
  (volume.prod volume).withDensity (paraproductCarlesonDensity b)

omit [Nontrivial V] in
/-- Definitional unfolding of `MeasureTheory.paraproductCarlesonMeasure`. -/
theorem paraproductCarlesonMeasure_def (b : V → ℂ) :
    paraproductCarlesonMeasure b =
      (volume.prod volume).withDensity (paraproductCarlesonDensity b) :=
  rfl

omit [Nontrivial V] in
/-- Representation of `paraproductCarlesonMeasure b` as a density with respect to the upper
half-space product measure `volume.prod (volume.restrict (Ioi 0))`. -/
theorem paraproductCarlesonMeasure_eq_withDensity_prod_restrict (b : V → ℂ) :
    paraproductCarlesonMeasure b =
      ((volume : Measure V).prod (volume.restrict (Ioi (0 : ℝ)))).withDensity
        (fun q : V × ℝ ↦ ‖calderonQFun q.2 b q.1‖ₑ ^ 2 / ENNReal.ofReal q.2) := by
  rw [paraproductCarlesonMeasure_def, paraproductCarlesonDensity_def,
    withDensity_indicator (MeasurableSet.univ.prod measurableSet_Ioi), prod_restrict_Ioi_eq]

omit [Nontrivial V] in
/-- `paraproductCarlesonMeasure b` vanishes on the closed lower half-space `Set.univ ×ˢ Iic 0`. -/
theorem paraproductCarlesonMeasure_lowerHalf (b : V → ℂ) :
    paraproductCarlesonMeasure b (Set.univ ×ˢ Iic (0 : ℝ)) = 0 := by
  rw [paraproductCarlesonMeasure_def,
    withDensity_apply _ (MeasurableSet.univ.prod measurableSet_Iic)]
  exact setLIntegral_eq_zero (MeasurableSet.univ.prod measurableSet_Iic) fun q hq ↦
    paraproductCarlesonDensity_apply_of_nonpos b q.1 hq.2

omit [Nontrivial V] in
/-- Exact `withDensity` evaluation of `paraproductCarlesonMeasure b` on the measurable set
`s : Set (V × ℝ)`. -/
theorem paraproductCarlesonMeasure_apply (b : V → ℂ) {s : Set (V × ℝ)} (hs : MeasurableSet s) :
    paraproductCarlesonMeasure b s =
      ∫⁻ q in s, paraproductCarlesonDensity b q ∂(volume.prod volume) := by
  rw [paraproductCarlesonMeasure_def, withDensity_apply _ hs]

omit [Nontrivial V] in
theorem measurable_paraproductCarlesonDensity {b : V → ℂ} (hb : LocallyIntegrable b volume) :
    Measurable (paraproductCarlesonDensity b) := by
  have hs : MeasurableSet ((univ : Set V) ×ˢ Ioi (0 : ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have hcont_real : ContinuousOn (fun q : V × ℝ ↦ ‖calderonQFun q.2 b q.1‖ ^ 2 / q.2)
        (univ ×ˢ Ioi (0 : ℝ)) :=
      ((continuousOn_calderonQFun hb).norm.pow 2).div continuousOn_snd
        fun q hq ↦ hq.2.ne'
    have hcont : ContinuousOn (fun q : V × ℝ ↦
        ENNReal.ofReal (‖calderonQFun q.2 b q.1‖ ^ 2 / q.2)) (univ ×ˢ Ioi (0 : ℝ)) :=
      ENNReal.continuous_ofReal.comp_continuousOn hcont_real
    have hrestr : (univ ×ˢ Ioi (0 : ℝ)).domRestrict (paraproductCarlesonDensity b) =
        (univ ×ˢ Ioi (0 : ℝ)).domRestrict
          (fun q : V × ℝ ↦ ENNReal.ofReal (‖calderonQFun q.2 b q.1‖ ^ 2 / q.2)) := by
      ext ⟨q, hq⟩
      simp only [Set.domRestrict_apply, paraproductCarlesonDensity, indicator_of_mem hq,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_div_of_pos hq.2]
    rw [hrestr]
    exact (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  · have hrestr : ((univ ×ˢ Ioi (0 : ℝ))ᶜ).domRestrict (paraproductCarlesonDensity b) =
        fun _ ↦ 0 := by
      ext ⟨q, hq⟩
      simp only [Set.domRestrict_apply, paraproductCarlesonDensity, indicator_of_notMem hq]
    rw [hrestr]
    exact measurable_const

omit [Nontrivial V] in
/-- Exact evaluation of `paraproductCarlesonMeasure b` on the Carleson tent
`MeasureTheory.carlesonTent c r`. -/
theorem paraproductCarlesonMeasure_carlesonTent {b : V → ℂ} (hb : LocallyIntegrable b volume)
    (c : V) (r : ℝ) :
    paraproductCarlesonMeasure b (carlesonTent c r) =
      ∫⁻ t in Ioo 0 r, ∫⁻ z in ball c r, ‖calderonQFun t b z‖ₑ ^ 2 / ENNReal.ofReal t := by
  rw [paraproductCarlesonMeasure_apply b (measurableSet_carlesonTent c r), carlesonTent_def,
    ← Measure.prod_restrict,
    lintegral_prod_symm _ (measurable_paraproductCarlesonDensity hb).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  exact paraproductCarlesonDensity_apply_of_pos b z ht.1

/-- **BMO Carleson-measure theorem**: for every `b ∈ BMO(V; ℂ)`, `paraproductCarlesonMeasure b`
is a Carleson measure with constant `C * ‖b‖_{BMO}²`. -/
theorem exists_isCarlesonMeasureWith_paraproduct :
    ∃ C : ℝ≥0, ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      IsCarlesonMeasureWith (C * (TauCeti.bmoSeminorm b volume).toNNReal ^ 2)
        volume (paraproductCarlesonMeasure b) := by
  obtain ⟨C_JN, hC_JN⟩ := exists_bmo_L2_oscillation_V (V := V)
  set n := finrank ℝ V
  set C : ℝ≥0 := Real.toNNReal (calderonConst V) * C_JN * (2 : ℝ≥0) ^ n
  refine ⟨C, fun {b} hb ↦ ⟨paraproductCarlesonMeasure_lowerHalf b, fun c {r} hr ↦ ?_⟩⟩
  rw [paraproductCarlesonMeasure_carlesonTent hb.locallyIntegrable c r]
  set c_avg : ℂ := ⨍ w in ball c (2 * r), b w
  set b_loc : V → ℂ := (ball c (2 * r)).indicator fun w ↦ b w - c_avg
  have hb_loc_mem : MemLp b_loc 2 volume := by
    let _ : IsFiniteMeasure (volume.restrict (ball c (2 * r))) :=
      ⟨by simp [measure_ball_lt_top]⟩
    have h1 : MemLp (fun w : V ↦ b w - c_avg) 2 (volume.restrict (ball c (2 * r))) :=
      (memLp_restrict_ball_of_memBMO hb c (2 * r)).sub (memLp_const c_avg)
    exact (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr h1
  set B_loc : Lp ℂ 2 (volume : Measure V) := hb_loc_mem.toLp b_loc
  have hQ_eq : ∀ q ∈ ball c r ×ˢ Ioo 0 r,
      calderonQFun q.2 b q.1 = calderonQFun q.2 b_loc q.1 := by
    intro ⟨z, t⟩ hq
    have hz : z ∈ ball c r := hq.1
    have ht0 : 0 < t := hq.2.1
    have htr : t < r := hq.2.2
    have hsub_ball : ball z t ⊆ ball c (2 * r) := fun w hw ↦ by
      rw [mem_ball] at hw hz ⊢
      calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
        _ < t + r := add_lt_add hw hz
        _ < 2 * r := by linarith
    have hint_prod := integrable_calderonPsiT_mul_of_locallyIntegrable ht0 z hb.locallyIntegrable
    have hint_c := integrable_calderonPsiT_mul_of_locallyIntegrable ht0 z
      (locallyIntegrable_const c_avg)
    have hint_const0 : ∫ w : V, (calderonPsiT t (z - w) : ℂ) * c_avg = 0 := by
      rw [integral_mul_const, integral_complex_ofReal]
      have hshift : ∫ w : V, calderonPsiT t (z - w) = ∫ u : V, calderonPsiT t u := by
        simpa using integral_sub_left_eq_self (calderonPsiT t) volume z
      rw [hshift, integral_calderonPsiT ht0, Complex.ofReal_zero, zero_mul]
    rw [calderonQFun_apply, calderonQFun_apply,
      ← sub_zero (∫ w : V, (calderonPsiT t (z - w) : ℂ) * b w),
      ← hint_const0, ← integral_sub hint_prod hint_c]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    by_cases hw : w ∈ ball z t
    · simp only [b_loc, indicator_of_mem (hsub_ball hw)]
      ring
    · rw [calderonPsiT_eq_zero_of_notMem_ball ht0 hw, Complex.ofReal_zero]
      ring
  have hQ_ae : ∀ t : ℝ, (fun z : V ↦ calderonQFun t b_loc z) =ᵐ[volume]
      (calderonQ t B_loc : V → ℂ) := fun t ↦ by
    filter_upwards [coeFn_calderonQ t B_loc] with z hz
    rw [hz, calderonQFun_apply, calderonQFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [hb_loc_mem.coeFn_toLp] with w hw
    rw [hw]
  have hloc_eq : ∫⁻ t in Ioo 0 r, ∫⁻ z in ball c r,
      ‖calderonQFun t b z‖ₑ ^ 2 / ENNReal.ofReal t =
      ∫⁻ t in Ioo 0 r, ∫⁻ z in ball c r,
        ‖calderonQFun t b_loc z‖ₑ ^ 2 / ENNReal.ofReal t := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [hQ_eq (z, t) ⟨hz, ht⟩]
  rw [hloc_eq]
  have hsq_id := integrableOn_norm_calderonQ_sq_and_eq B_loc
  have hstep1 : ∫⁻ t in Ioo 0 r, ∫⁻ z in ball c r,
      ‖calderonQFun t b_loc z‖ₑ ^ 2 / ENNReal.ofReal t ≤
      ENNReal.ofReal (calderonConst V * ‖B_loc‖ ^ 2) := by
    calc ∫⁻ t in Ioo 0 r, ∫⁻ z in ball c r,
            ‖calderonQFun t b_loc z‖ₑ ^ 2 / ENNReal.ofReal t
        ≤ ∫⁻ t in Ioo 0 r, ENNReal.ofReal (‖calderonQ t B_loc‖ ^ 2 / t) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
          have hdiv : (∫⁻ z in ball c r, ‖calderonQFun t b_loc z‖ₑ ^ 2 / ENNReal.ofReal t) =
              (∫⁻ z in ball c r, ‖calderonQFun t b_loc z‖ₑ ^ 2) / ENNReal.ofReal t := by
            simp_rw [ENNReal.div_eq_inv_mul]
            exact lintegral_const_mul' _ _
              (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht.1).ne')
          rw [hdiv]
          have hle_all : ∫⁻ z in ball c r, ‖calderonQFun t b_loc z‖ₑ ^ 2 ≤
              ∫⁻ z : V, ‖calderonQ t B_loc z‖ₑ ^ 2 := by
            calc ∫⁻ z in ball c r, ‖calderonQFun t b_loc z‖ₑ ^ 2
                ≤ ∫⁻ z : V, ‖calderonQFun t b_loc z‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
              _ = ∫⁻ z : V, ‖calderonQ t B_loc z‖ₑ ^ 2 :=
                  lintegral_congr_ae ((hQ_ae t).mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz])
          calc (∫⁻ z in ball c r, ‖calderonQFun t b_loc z‖ₑ ^ 2) / ENNReal.ofReal t
              ≤ (∫⁻ z : V, ‖calderonQ t B_loc z‖ₑ ^ 2) / ENNReal.ofReal t :=
                ENNReal.div_le_div_right hle_all _
            _ = ENNReal.ofReal (‖calderonQ t B_loc‖ ^ 2) / ENNReal.ofReal t := by
                rw [lintegral_enorm_sq_Lp]
            _ = ENNReal.ofReal (‖calderonQ t B_loc‖ ^ 2 / t) :=
                (ENNReal.ofReal_div_of_pos ht.1).symm
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖calderonQ t B_loc‖ ^ 2 / t) :=
          lintegral_mono_set fun _ ht ↦ ht.1
      _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), ‖calderonQ t B_loc‖ ^ 2 / t) :=
          (ofReal_integral_eq_lintegral_ofReal hsq_id.1
            ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
              div_nonneg (sq_nonneg _) ht.le)).symm
      _ = ENNReal.ofReal (calderonConst V * ‖B_loc‖ ^ 2) := by rw [hsq_id.2]
  have hB_sq : ENNReal.ofReal (‖B_loc‖ ^ 2) =
      ∫⁻ w in ball c (2 * r), ‖b w - c_avg‖ₑ ^ (2 : ℝ) := by
    rw [← lintegral_enorm_sq_Lp B_loc]
    calc ∫⁻ w : V, ‖B_loc w‖ₑ ^ (2 : ℕ)
        = ∫⁻ w : V, ‖b_loc w‖ₑ ^ (2 : ℕ) :=
          lintegral_congr_ae (hb_loc_mem.coeFn_toLp.mono fun w hw ↦ by
            dsimp only [B_loc]; rw [hw])
      _ = ∫⁻ w in ball c (2 * r), ‖b w - c_avg‖ₑ ^ (2 : ℕ) := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_congr fun w ↦ ?_
          by_cases hw : w ∈ ball c (2 * r)
          · simp [b_loc, indicator_of_mem hw]
          · simp [b_loc, indicator_of_notMem hw]
      _ = ∫⁻ w in ball c (2 * r), ‖b w - c_avg‖ₑ ^ (2 : ℝ) :=
          lintegral_congr fun w ↦ (ENNReal.rpow_natCast _ 2).symm
  have hosc : ∫⁻ w in ball c (2 * r), ‖b w - c_avg‖ₑ ^ (2 : ℝ) ≤
      (C_JN : ℝ≥0∞) * TauCeti.bmoSeminorm b volume ^ (2 : ℝ) * volume (ball c (2 * r)) := by
    have h1 := hC_JN b hb.locallyIntegrable c (2 * r)
    rw [setLAverage_eq] at h1
    exact (ENNReal.div_le_iff (measure_ball_pos volume c (by positivity)).ne'
      measure_ball_lt_top.ne).mp h1
  have hvol2 : volume (ball c (2 * r)) = (2 : ℝ≥0∞) ^ n * volume (ball c r) := by
    rw [Measure.addHaar_ball volume c (by positivity),
      Measure.addHaar_ball volume c hr.le, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, mul_assoc]
  have hbmo_coe : TauCeti.bmoSeminorm b volume ^ (2 : ℝ) =
      ((TauCeti.bmoSeminorm b volume).toNNReal ^ 2 : ℝ≥0) := by
    rw [ENNReal.coe_pow, ENNReal.coe_toNNReal hb.bmoSeminorm_ne_top, ← ENNReal.rpow_natCast]
    norm_num
  calc ∫⁻ t in Ioo 0 r, ∫⁻ z in ball c r, ‖calderonQFun t b_loc z‖ₑ ^ 2 / ENNReal.ofReal t
      ≤ ENNReal.ofReal (calderonConst V * ‖B_loc‖ ^ 2) := hstep1
    _ = ENNReal.ofReal (calderonConst V) *
          ∫⁻ w in ball c (2 * r), ‖b w - c_avg‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_mul calderonConst_pos.le, hB_sq]
    _ ≤ ENNReal.ofReal (calderonConst V) *
          ((C_JN : ℝ≥0∞) * TauCeti.bmoSeminorm b volume ^ (2 : ℝ) *
            volume (ball c (2 * r))) :=
        mul_le_mul_right hosc _
    _ = ↑(C * (TauCeti.bmoSeminorm b volume).toNNReal ^ 2) * volume (ball c r) := by
        rw [hvol2, hbmo_coe]
        simp only [C, ENNReal.ofReal, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
        ring

/-- For every `b ∈ BMO(V; ℂ)`, `paraproductCarlesonMeasure b` is a Carleson measure relative to
`volume`. -/
theorem isCarlesonMeasure_paraproduct {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    IsCarlesonMeasure (volume : Measure V) (paraproductCarlesonMeasure b) := by
  obtain ⟨C, hC⟩ := exists_isCarlesonMeasureWith_paraproduct (V := V)
  exact (hC hb).isCarlesonMeasure

/-- Quantitative quadratic BMO bound on the Carleson constant of `paraproductCarlesonMeasure b`. -/
theorem carlesonConst_paraproduct_le :
    ∃ C : ℝ≥0, ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      carlesonConst (volume : Measure V) (paraproductCarlesonMeasure b) ≤
        C * TauCeti.bmoSeminorm b volume ^ 2 := by
  obtain ⟨C, hC⟩ := exists_isCarlesonMeasureWith_paraproduct (V := V)
  refine ⟨C, fun {b} hb ↦ (hC hb).carlesonConst_le.trans_eq ?_⟩
  rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_toNNReal hb.bmoSeminorm_ne_top]

/-- Finiteness of the Carleson constant of `paraproductCarlesonMeasure b` for `b ∈ BMO(V; ℂ)`. -/
theorem carlesonConst_paraproduct_lt_top {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    carlesonConst (volume : Measure V) (paraproductCarlesonMeasure b) < ∞ :=
  (isCarlesonMeasure_iff_carlesonConst_lt_top (paraproductCarlesonMeasure_lowerHalf b)).mp
    (isCarlesonMeasure_paraproduct hb)

/-- Optimal Carleson-measure attainment for `paraproductCarlesonMeasure b` with constant
`(carlesonConst volume (paraproductCarlesonMeasure b)).toNNReal`. -/
theorem isCarlesonMeasureWith_carlesonConst_paraproduct {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    IsCarlesonMeasureWith
      (carlesonConst (volume : Measure V) (paraproductCarlesonMeasure b)).toNNReal
      (volume : Measure V) (paraproductCarlesonMeasure b) :=
  isCarlesonMeasureWith_toNNReal_carlesonConst (isCarlesonMeasure_paraproduct hb)
    fun _ _ _ ↦ measure_ball_lt_top.ne

/-- Carleson's $L^p$ embedding inequality (`0 < β`, `0 < p < ∞`) for `paraproductCarlesonMeasure b`
in terms of `carlesonConst` and the nontangential maximal function `nontangentialMaximalFunction`,
with constant `M` depending only on `V` and `β`. -/
theorem lintegral_rpow_paraproductCarlesonMeasure_le_nontangentialMaximalFunction
    {F : Type*} [ENorm F] {β : ℝ} (hβ : 0 < β) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      ∀ {p : ℝ}, 0 < p → ∀ {u : V × ℝ → F},
        AEMeasurable (fun q ↦ ‖u q‖ₑ) (paraproductCarlesonMeasure b) →
          ∫⁻ q, ‖u q‖ₑ ^ p ∂(paraproductCarlesonMeasure b) ≤
            carlesonConst (volume : Measure V) (paraproductCarlesonMeasure b) * (M : ℝ≥0∞) *
              ∫⁻ x, nontangentialMaximalFunction β u x ^ p := by
  set D : ℝ≥0 := (2 : ℝ≥0) ^ finrank ℝ V
  have hD_pos : 0 < D := by positivity
  refine ⟨carlesonApertureFactor D β, ?_, fun {b} hb {p} hp {u} hu ↦ ?_⟩
  · rw [carlesonApertureFactor_def]
    split_ifs
    · positivity
    · rw [apertureConst_def]
      positivity
  · have hcar := lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction
      (F := F) (isDoublingMeasureWith_volume (V := V))
      (isCarlesonMeasureWith_carlesonConst_paraproduct hb) hβ hu hp
    simpa only [ENNReal.coe_toNNReal (carlesonConst_paraproduct_lt_top hb).ne] using hcar

omit [Nontrivial V] in
private lemma stronglyMeasurable_calderonPFun {f : V → ℂ} (hf : AEStronglyMeasurable f volume) :
    StronglyMeasurable (fun q : V × ℝ ↦ calderonPFun q.2 f q.1) := by
  have hfn : (fun q : V × ℝ ↦ calderonPFun q.2 f q.1) =
      fun q : V × ℝ ↦ ∫ w : V, (calderonPhiT q.2 (q.1 - w) : ℂ) * hf.mk f w := by
    ext q
    rw [calderonPFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf.ae_eq_mk] with w hw
    rw [hw]
  rw [hfn]
  refine StronglyMeasurable.integral_prod_right' (ν := (volume : Measure V))
    (f := fun p : (V × ℝ) × V ↦
      (calderonPhiT p.1.2 (p.1.1 - p.2) : ℂ) * hf.mk f p.2) ?_
  have hφ : Measurable (fun p : (V × ℝ) × V ↦ (calderonPhiT p.1.2 (p.1.1 - p.2) : ℂ)) := by
    have heq : (fun p : (V × ℝ) × V ↦ calderonPhiT p.1.2 (p.1.1 - p.2)) =
        fun p : (V × ℝ) × V ↦
          (p.1.2 ^ finrank ℝ V)⁻¹ * calderonPhi (p.1.2⁻¹ • (p.1.1 - p.2)) := by
      ext p; rw [calderonPhiT_apply]
    refine Complex.continuous_ofReal.measurable.comp ?_
    rw [heq]
    have hm1 : Measurable (fun p : (V × ℝ) × V ↦ (p.1.2 ^ finrank ℝ V)⁻¹) :=
      ((measurable_snd.comp measurable_fst).pow_const _).inv
    have hm2 : Measurable (fun p : (V × ℝ) × V ↦ p.1.2⁻¹ • (p.1.1 - p.2)) :=
      ((measurable_snd.comp measurable_fst).inv).smul
        ((measurable_fst.comp measurable_fst).sub measurable_snd)
    exact hm1.mul (contDiff_calderonPhi.continuous.measurable.comp hm2)
  exact hφ.stronglyMeasurable.mul (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)

omit [Nontrivial V] in
private lemma stronglyMeasurable_calderonQFun (g : Lp ℂ 2 (volume : Measure V)) :
    StronglyMeasurable (fun q : V × ℝ ↦ calderonQFun q.2 g q.1) := by
  have hfn : (fun q : V × ℝ ↦ calderonQFun q.2 g q.1) =
      fun q : V × ℝ ↦ ∫ w : V, (calderonPsiT q.2 (q.1 - w) : ℂ) * g w := by
    ext q; exact calderonQFun_apply q.2 g q.1
  rw [hfn]
  refine StronglyMeasurable.integral_prod_right' (ν := (volume : Measure V))
    (f := fun p : (V × ℝ) × V ↦ (calderonPsiT p.1.2 (p.1.1 - p.2) : ℂ) * g p.2) ?_
  have hψ : Measurable (fun p : (V × ℝ) × V ↦ (calderonPsiT p.1.2 (p.1.1 - p.2) : ℂ)) := by
    have heq : (fun p : (V × ℝ) × V ↦ calderonPsiT p.1.2 (p.1.1 - p.2)) =
        fun p : (V × ℝ) × V ↦
          (p.1.2 ^ finrank ℝ V)⁻¹ * calderonPsi (p.1.2⁻¹ • (p.1.1 - p.2)) := by
      ext p; rw [calderonPsiT_apply]
    refine Complex.continuous_ofReal.measurable.comp ?_
    rw [heq]
    have hm1 : Measurable (fun p : (V × ℝ) × V ↦ (p.1.2 ^ finrank ℝ V)⁻¹) :=
      ((measurable_snd.comp measurable_fst).pow_const _).inv
    have hm2 : Measurable (fun p : (V × ℝ) × V ↦ p.1.2⁻¹ • (p.1.1 - p.2)) :=
      ((measurable_snd.comp measurable_fst).inv).smul
        ((measurable_fst.comp measurable_fst).sub measurable_snd)
    exact hm1.mul (contDiff_calderonPsi.continuous.measurable.comp hm2)
  exact hψ.stronglyMeasurable.mul ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)

private lemma exists_enorm_calderonPFun_le_mul_setLAverage :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ (f : V → ℂ) (y : V) {t : ℝ}, 0 < t →
      ‖calderonPFun t f y‖ₑ ≤ A * ⨍⁻ z in ball y t, ‖f z‖ₑ ∂volume := by
  obtain ⟨M, hM0, hM⟩ := exists_sup_calderonPhi (V := V)
  set n := finrank ℝ V
  set A : ℝ≥0∞ := ENNReal.ofReal (M * (volume (ball (0 : V) 1)).toReal)
  refine ⟨A, ENNReal.ofReal_ne_top, fun f y {t} ht ↦ ?_⟩
  rw [calderonPFun_apply]
  have hvol : ENNReal.ofReal (M * (t ^ n)⁻¹) * volume (ball y t) = A := by
    rw [Measure.addHaar_ball volume y ht.le, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have htne : t ^ n ≠ 0 := (pow_pos ht n).ne'
    dsimp only [n]
    field_simp [htne]
  calc ‖∫ w : V, (calderonPhiT t (y - w) : ℂ) * f w‖ₑ
      ≤ ∫⁻ w : V, ‖(calderonPhiT t (y - w) : ℂ) * f w‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ w in ball y t, ‖(calderonPhiT t (y - w) : ℂ) * f w‖ₑ := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : w ∈ ball y t
        · rw [indicator_of_mem hw]
        · rw [indicator_of_notMem hw, calderonPhiT_eq_zero_of_notMem_ball ht hw,
            Complex.ofReal_zero, zero_mul, eNorm_zero]
    _ ≤ ∫⁻ w in ball y t, ENNReal.ofReal (M * (t ^ n)⁻¹) * ‖f w‖ₑ := by
        refine lintegral_mono fun w ↦ ?_
        rw [eNorm_mul]
        refine mul_le_mul_left ?_ ‖f w‖ₑ
        rw [← ofReal_norm, Complex.norm_real, calderonPhiT_apply, norm_mul,
          Real.norm_of_nonneg (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (t ^ n)⁻¹ * ‖calderonPhi (t⁻¹ • (y - w))‖
            ≤ (t ^ n)⁻¹ * M :=
              mul_le_mul_of_nonneg_left (hM _) (by positivity)
          _ = M * (t ^ n)⁻¹ := mul_comm _ _
    _ = ENNReal.ofReal (M * (t ^ n)⁻¹) * ∫⁻ w in ball y t, ‖f w‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (M * (t ^ n)⁻¹) *
          (volume (ball y t) * ⨍⁻ w in ball y t, ‖f w‖ₑ ∂volume) := by
        rw [setLAverage_eq, ENNReal.mul_div_cancel (measure_ball_pos volume y ht).ne'
          measure_ball_lt_top.ne]
    _ = A * ⨍⁻ w in ball y t, ‖f w‖ₑ ∂volume := by rw [← mul_assoc, hvol]

/-- Carleson $L^p$ embedding inequality (`1 < p < ∞`) for `calderonPFun` against
`paraproductCarlesonMeasure b` with the optimal Carleson constant `carlesonConst`. -/
theorem lintegral_rpow_calderonPFun_paraproductCarlesonMeasure_le
    {p : ℝ} (hp : 1 < p) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      ∀ {f : V → ℂ}, AEStronglyMeasurable f volume →
        ∫⁻ q : V × ℝ, ‖calderonPFun q.2 f q.1‖ₑ ^ p ∂(paraproductCarlesonMeasure b) ≤
          carlesonConst (volume : Measure V) (paraproductCarlesonMeasure b) *
            (K : ℝ≥0∞) * ∫⁻ x : V, ‖f x‖ₑ ^ p := by
  obtain ⟨A, hA_top, hA⟩ := exists_enorm_calderonPFun_le_mul_setLAverage (V := V)
  have hp0 : 0 < p := zero_lt_one.trans hp
  set D : ℝ≥0 := (2 : ℝ≥0) ^ finrank ℝ V
  set K_en : ℝ≥0∞ :=
    A ^ p * ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 12
  have hK_top : K_en ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hA_top) ENNReal.ofReal_ne_top)
      (by simp)
  set K : ℝ≥0 := K_en.toNNReal + 1
  refine ⟨K, add_pos_of_nonneg_of_pos K_en.toNNReal.coe_nonneg zero_lt_one, fun {b} hb {f} hf ↦ ?_⟩
  have hcar := lintegral_rpow_le_carleson_mul_lintegral_rpow
    (isDoublingMeasureWith_volume (V := V)) (isCarlesonMeasureWith_carlesonConst_paraproduct hb)
    (stronglyMeasurable_calderonPFun hf).eNorm.aemeasurable hf.eNorm
    (fun y {t} ht ↦ hA f y ht) hp
  rw [ENNReal.coe_toNNReal (carlesonConst_paraproduct_lt_top hb).ne] at hcar
  have hK_le : K_en ≤ (K : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hK_top]
    exact ENNReal.coe_le_coe.mpr le_self_add
  calc ∫⁻ q : V × ℝ, ‖calderonPFun q.2 f q.1‖ₑ ^ p ∂(paraproductCarlesonMeasure b)
      ≤ carlesonConst (volume : Measure V) (paraproductCarlesonMeasure b) *
          A ^ p * ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 12 *
          ∫⁻ x : V, ‖f x‖ₑ ^ p := hcar
    _ = carlesonConst (volume : Measure V) (paraproductCarlesonMeasure b) *
          K_en * ∫⁻ x : V, ‖f x‖ₑ ^ p := by
        dsimp only [K_en]; ring
    _ ≤ carlesonConst (volume : Measure V) (paraproductCarlesonMeasure b) *
          (K : ℝ≥0∞) * ∫⁻ x : V, ‖f x‖ₑ ^ p := by
        gcongr

omit [Nontrivial V] in
private lemma paraproduct_integrand_stronglyMeasurable {b : V → ℂ}
    (hb : LocallyIntegrable b volume) (f g : Lp ℂ 2 (volume : Measure V)) :
    AEStronglyMeasurable
      (fun q : V × ℝ ↦
        (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hQb : AEStronglyMeasurable (fun q : V × ℝ ↦ calderonQFun q.2 b q.1)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [prod_restrict_Ioi_eq]
    exact (continuousOn_calderonQFun hb).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioi)
  have hPf : AEStronglyMeasurable (fun q : V × ℝ ↦ calderonPFun q.2 f q.1)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (stronglyMeasurable_calderonPFun (Lp.aestronglyMeasurable f)).aestronglyMeasurable
  have hQg : AEStronglyMeasurable (fun q : V × ℝ ↦ starRingEnd ℂ (calderonQFun q.2 g q.1))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable
      (stronglyMeasurable_calderonQFun g).aestronglyMeasurable
  have ht_inv : AEStronglyMeasurable (fun q : V × ℝ ↦ ((q.2 : ℂ))⁻¹)
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (Complex.continuous_ofReal.measurable.comp measurable_snd).inv.aestronglyMeasurable
  exact (((hQb.mul hPf).mul hQg).mul ht_inv).congr
    (.of_forall fun q ↦ by simp only [Pi.mul_apply, div_eq_mul_inv])

/-- Quantitative Carleson $L^2$ embedding bound for `(Q_t b)(P_t f)` on `V × (0, ∞)`. -/
theorem lintegral_enorm_calderonQFun_mul_calderonPFun_sq_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      ∀ (f : Lp ℂ 2 (volume : Measure V)),
        ∫⁻ q : V × ℝ,
            ‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2
            ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))) ≤
          ENNReal.ofReal (K ^ 2 * (TauCeti.bmoSeminorm b volume).toReal ^ 2 * ‖f‖ ^ 2) := by
  obtain ⟨C_car, hC_car⟩ := carlesonConst_paraproduct_le (V := V)
  obtain ⟨K_p, _, hK_p⟩ := lintegral_rpow_calderonPFun_paraproductCarlesonMeasure_le
    (V := V) (p := 2) one_lt_two
  set K_nn : ℝ≥0 := C_car * K_p
  set K : ℝ := Real.sqrt ((K_nn : ℝ) + 1)
  refine ⟨K, Real.sqrt_pos.mpr (by positivity), fun {b} hb f ↦ ?_⟩
  have hlhs : ∫⁻ q : V × ℝ,
        ‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2
        ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))) =
      ∫⁻ q : V × ℝ, ‖calderonPFun q.2 f q.1‖ₑ ^ (2 : ℝ) ∂(paraproductCarlesonMeasure b) := by
    rw [paraproductCarlesonMeasure_def,
      lintegral_withDensity_eq_lintegral_mul _
        (measurable_paraproductCarlesonDensity hb.locallyIntegrable)
        ((stronglyMeasurable_calderonPFun (Lp.aestronglyMeasurable f)).eNorm.pow_const _),
      prod_restrict_Ioi_eq, ← lintegral_indicator (MeasurableSet.univ.prod measurableSet_Ioi)]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ (univ : Set V) ×ˢ Ioi (0 : ℝ)
    · rw [indicator_of_mem hq, Pi.mul_apply, paraproductCarlesonDensity_apply_of_pos b q.1 hq.2,
        eNorm_mul, mul_pow, ← ENNReal.rpow_natCast ‖calderonPFun q.2 f q.1‖ₑ 2,
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      norm_num
      ring
    · rw [indicator_of_notMem hq, Pi.mul_apply,
        paraproductCarlesonDensity_apply_of_nonpos b q.1 (not_lt.mp fun h ↦ hq ⟨mem_univ _, h⟩),
        zero_mul]
  rw [hlhs]
  have hf_int : ∫⁻ x : V, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← lintegral_enorm_sq_Lp f]
    exact lintegral_congr fun x ↦ ENNReal.rpow_natCast _ 2
  have hK_le : (K_nn : ℝ≥0∞) ≤ ENNReal.ofReal (K ^ 2) := by
    rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_add K_nn.coe_nonneg zero_le_one,
      ENNReal.ofReal_coe_nnreal]
    exact le_self_add
  have hbmo_sq : TauCeti.bmoSeminorm b volume ^ 2 =
      ENNReal.ofReal ((TauCeti.bmoSeminorm b volume).toReal ^ 2) := by
    rw [sq, sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hb.bmoSeminorm_ne_top]
  calc ∫⁻ q : V × ℝ, ‖calderonPFun q.2 f q.1‖ₑ ^ (2 : ℝ) ∂(paraproductCarlesonMeasure b)
      ≤ carlesonConst (volume : Measure V) (paraproductCarlesonMeasure b) *
          (K_p : ℝ≥0∞) * ∫⁻ x : V, ‖f x‖ₑ ^ (2 : ℝ) :=
        hK_p hb (Lp.aestronglyMeasurable f)
    _ ≤ ((C_car : ℝ≥0∞) * TauCeti.bmoSeminorm b volume ^ 2) *
          (K_p : ℝ≥0∞) * ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [hf_int]
        gcongr
        exact hC_car hb
    _ = (K_nn : ℝ≥0∞) * ENNReal.ofReal ((TauCeti.bmoSeminorm b volume).toReal ^ 2) *
          ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [hbmo_sq]
        simp only [K_nn, ENNReal.coe_mul]
        ring
    _ ≤ ENNReal.ofReal (K ^ 2) * ENNReal.ofReal ((TauCeti.bmoSeminorm b volume).toReal ^ 2) *
          ENNReal.ofReal (‖f‖ ^ 2) := by
        gcongr
    _ = ENNReal.ofReal (K ^ 2 * (TauCeti.bmoSeminorm b volume).toReal ^ 2 * ‖f‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_enorm_calderonQFun_sq (g : Lp ℂ 2 (volume : Measure V)) :
    ∫⁻ q : V × ℝ, ‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2
      ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))) =
      ENNReal.ofReal (calderonConst V * ‖g‖ ^ 2) := by
  have hmeas : Measurable (fun q : V × ℝ ↦
      ‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2) :=
    ((stronglyMeasurable_calderonQFun g).eNorm.pow_const 2).div
      (ENNReal.continuous_ofReal.measurable.comp measurable_snd)
  rw [lintegral_prod_symm _ hmeas.aemeasurable]
  have hsq := integrableOn_norm_calderonQ_sq_and_eq g
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ z : V, ‖calderonQFun t g z‖ₑ ^ (2 : ℕ) / ENNReal.ofReal t) =
      ENNReal.ofReal (‖calderonQ t g‖ ^ 2 / t) := fun t ht ↦ by
    have hdiv : (∫⁻ z : V, ‖calderonQFun t g z‖ₑ ^ (2 : ℕ) / ENNReal.ofReal t) =
        (∫⁻ z : V, ‖calderonQFun t g z‖ₑ ^ (2 : ℕ)) / ENNReal.ofReal t := by
      simp_rw [ENNReal.div_eq_inv_mul]
      exact lintegral_const_mul' _ _
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')
    have hq_eq : (∫⁻ z : V, ‖calderonQFun t g z‖ₑ ^ (2 : ℕ)) =
        ∫⁻ z : V, ‖calderonQ t g z‖ₑ ^ (2 : ℕ) :=
      (lintegral_congr_ae ((coeFn_calderonQ t g).mono fun z hz ↦ by rw [hz])).symm
    rw [hdiv, hq_eq, lintegral_enorm_sq_Lp, ENNReal.ofReal_div_of_pos ht]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    ← ofReal_integral_eq_lintegral_ofReal hsq.1
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ div_nonneg (sq_nonneg _) ht.le),
    hsq.2]

/-- Joint integrability of the paraproduct kernel expression on `V × (0, ∞)`. -/
theorem paraproductOp_integrable {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (f g : Lp ℂ 2 (volume : Measure V)) :
    Integrable
      (fun q : V × ℝ ↦
        (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  set μPos : Measure (V × ℝ) := volume.prod (volume.restrict (Ioi (0 : ℝ)))
  refine ⟨paraproduct_integrand_stronglyMeasurable hb.locallyIntegrable f g, ?_⟩
  rw [HasFiniteIntegral]
  obtain ⟨K, _, hK⟩ := lintegral_enorm_calderonQFun_mul_calderonPFun_sq_le (V := V)
  have hpw : ∀ᵐ q ∂μPos,
      ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ₑ ≤
      ‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2 +
        ‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2 := by
    have hae_pos : ∀ᵐ q : V × ℝ ∂μPos, 0 < q.2 := by
      dsimp only [μPos]; rw [prod_restrict_Ioi_eq]
      exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)).mono fun _ hq ↦ hq.2
    refine hae_pos.mono fun q hq ↦ ?_
    set x := ‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖
    set y := ‖calderonQFun q.2 g q.1‖
    have hreal : x * y / q.2 ≤ x ^ 2 / q.2 + y ^ 2 / q.2 := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hq.le
      nlinarith [sq_nonneg (x - y)]
    have hlhs : ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ₑ =
        ENNReal.ofReal (x * y / q.2) := by
      rw [← ofReal_norm, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hq.le]
    have hrhs : ‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2 +
        ‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2 =
        ENNReal.ofReal (x ^ 2 / q.2 + y ^ 2 / q.2) := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos hq,
        ← ENNReal.ofReal_div_of_pos hq, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [hlhs, hrhs]
    exact ENNReal.ofReal_le_ofReal hreal
  calc ∫⁻ q, ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ₑ ∂μPos
      ≤ ∫⁻ q, (‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2 +
          ‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2) ∂μPos :=
        lintegral_mono_ae hpw
    _ = (∫⁻ q, ‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) /
            ENNReal.ofReal q.2 ∂μPos) +
          ∫⁻ q, ‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2 ∂μPos := by
        refine lintegral_add_right _ ?_
        exact ((stronglyMeasurable_calderonQFun g).eNorm.pow_const 2).div
          (ENNReal.continuous_ofReal.measurable.comp measurable_snd)
    _ ≤ ENNReal.ofReal (K ^ 2 * (TauCeti.bmoSeminorm b volume).toReal ^ 2 * ‖f‖ ^ 2) +
          ENNReal.ofReal (calderonConst V * ‖g‖ ^ 2) := by
        rw [lintegral_enorm_calderonQFun_sq g]
        exact add_le_add (hK hb f) le_rfl
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

private lemma exists_paraproduct_bilin_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : V → ℂ}, TauCeti.MemBMO b volume →
      ∀ (f g : Lp ℂ 2 (volume : Measure V)),
        ‖(calderonConst V : ℂ)⁻¹ *
          ∫ q : V × ℝ,
            (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
              starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)
            ∂(volume.prod (volume.restrict (Ioi (0 : ℝ))))‖ ≤
          C * (TauCeti.bmoSeminorm b volume).toReal * ‖f‖ * ‖g‖ := by
  obtain ⟨K, hK_pos, hK⟩ := lintegral_enorm_calderonQFun_mul_calderonPFun_sq_le (V := V)
  obtain ⟨C_Q, hC_Q⟩ := exists_norm_calderonQFun_le_bmo (V := V)
  set cψ := calderonConst V
  have hcψ : 0 < cψ := calderonConst_pos
  set C : ℝ := cψ⁻¹ * K * Real.sqrt cψ
  refine ⟨C, by positivity, fun {b} hb f g ↦ ?_⟩
  set μPos : Measure (V × ℝ) := volume.prod (volume.restrict (Ioi (0 : ℝ)))
  set M := (TauCeti.bmoSeminorm b volume).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hae_pos : ∀ᵐ q : V × ℝ ∂μPos, 0 < q.2 := by
    dsimp only [μPos]; rw [prod_restrict_Ioi_eq]
    exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)).mono fun _ hq ↦ hq.2
  by_cases hM_zero : M = 0
  · have hzero : (fun q : V × ℝ ↦
        (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)) =ᵐ[μPos] fun _ ↦ (0 : ℂ) := by
      refine hae_pos.mono fun q hq ↦ ?_
      have hQb0 : calderonQFun q.2 b q.1 = 0 := by
        have hle := hC_Q hb q.1 hq
        change ‖calderonQFun q.2 b q.1‖ ≤ C_Q * M at hle
        rw [hM_zero, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
      dsimp only
      rw [hQb0, zero_mul, zero_mul, zero_div]
    rw [integral_congr_ae hzero, integral_zero, mul_zero, norm_zero, hM_zero]
    simp
  by_cases hf0 : f = 0
  · have hzero : (fun q : V × ℝ ↦
        (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)) =ᵐ[μPos] fun _ ↦ (0 : ℂ) := by
      refine hae_pos.mono fun q _ ↦ ?_
      have hPf0 : calderonPFun q.2 f q.1 = 0 := by
        rw [calderonPFun_apply]
        have h0 : (fun w : V ↦ (calderonPhiT q.2 (q.1 - w) : ℂ) * f w) =ᵐ[volume]
            fun _ ↦ (0 : ℂ) := by
          filter_upwards [hf0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure V)] with w hw
          rw [hw, Pi.zero_apply, mul_zero]
        rw [integral_congr_ae h0, integral_zero]
      dsimp only
      rw [hPf0, mul_zero, zero_mul, zero_div]
    rw [integral_congr_ae hzero, integral_zero, mul_zero, norm_zero, hf0, norm_zero]
    simp
  by_cases hg0 : g = 0
  · have hzero : (fun q : V × ℝ ↦
        (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)) =ᵐ[μPos] fun _ ↦ (0 : ℂ) := by
      refine hae_pos.mono fun q _ ↦ ?_
      have hQg0 : calderonQFun q.2 g q.1 = 0 := by
        rw [calderonQFun_apply]
        have h0 : (fun w : V ↦ (calderonPsiT q.2 (q.1 - w) : ℂ) * g w) =ᵐ[volume]
            fun _ ↦ (0 : ℂ) := by
          filter_upwards [hg0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure V)] with w hw
          rw [hw, Pi.zero_apply, mul_zero]
        rw [integral_congr_ae h0, integral_zero]
      dsimp only
      rw [hQg0, map_zero, mul_zero, zero_div]
    rw [integral_congr_ae hzero, integral_zero, mul_zero, norm_zero, hg0, norm_zero]
    simp
  have hM_pos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM_zero)
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  set r : ℝ := (Real.sqrt cψ * ‖g‖) / (K * M * ‖f‖)
  have hr_pos : 0 < r := by positivity
  have hpw : ∀ᵐ q ∂μPos,
      ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ₑ ≤
      ENNReal.ofReal (r / 2) *
          (‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2) +
        ENNReal.ofReal ((2 * r)⁻¹) *
          (‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2) := by
    refine hae_pos.mono fun q hq ↦ ?_
    set x := ‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖
    set y := ‖calderonQFun q.2 g q.1‖
    have hreal : x * y / q.2 ≤ (r / 2) * (x ^ 2 / q.2) + (2 * r)⁻¹ * (y ^ 2 / q.2) := by
      have hsq : 0 ≤ (r * x - y) ^ 2 / (2 * r * q.2) := by positivity
      have hident : (r / 2) * (x ^ 2 / q.2) + (2 * r)⁻¹ * (y ^ 2 / q.2) - x * y / q.2 =
          (r * x - y) ^ 2 / (2 * r * q.2) := by
        have hrne : r ≠ 0 := hr_pos.ne'
        have hqne : q.2 ≠ 0 := hq.ne'
        field_simp [hrne, hqne]
        ring
      linarith
    have hlhs : ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ₑ =
        ENNReal.ofReal (x * y / q.2) := by
      rw [← ofReal_norm, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hq.le]
    have hrhs : ENNReal.ofReal (r / 2) *
          (‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2) +
        ENNReal.ofReal ((2 * r)⁻¹) *
          (‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2) =
        ENNReal.ofReal ((r / 2) * (x ^ 2 / q.2) + (2 * r)⁻¹ * (y ^ 2 / q.2)) := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos hq,
        ← ENNReal.ofReal_div_of_pos hq, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    rw [hlhs, hrhs]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmeas_g : Measurable (fun q : V × ℝ ↦
      ENNReal.ofReal ((2 * r)⁻¹) *
        (‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2)) :=
    (((stronglyMeasurable_calderonQFun g).eNorm.pow_const 2).div
      (ENNReal.continuous_ofReal.measurable.comp measurable_snd)).const_mul _
  have hlint_le : ∫⁻ q, ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
        starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ₑ ∂μPos ≤
      ENNReal.ofReal (K * Real.sqrt cψ * M * ‖f‖ * ‖g‖) := by
    calc ∫⁻ q, ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
            starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ₑ ∂μPos
        ≤ ∫⁻ q, (ENNReal.ofReal (r / 2) *
              (‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2) +
            ENNReal.ofReal ((2 * r)⁻¹) *
              (‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2)) ∂μPos :=
          lintegral_mono_ae hpw
      _ = ENNReal.ofReal (r / 2) *
            (∫⁻ q, ‖calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1‖ₑ ^ (2 : ℕ) /
              ENNReal.ofReal q.2 ∂μPos) +
          ENNReal.ofReal ((2 * r)⁻¹) *
            (∫⁻ q, ‖calderonQFun q.2 g q.1‖ₑ ^ (2 : ℕ) / ENNReal.ofReal q.2 ∂μPos) := by
          rw [lintegral_add_right _ hmeas_g,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (r / 2) * ENNReal.ofReal (K ^ 2 * M ^ 2 * ‖f‖ ^ 2) +
            ENNReal.ofReal ((2 * r)⁻¹) * ENNReal.ofReal (cψ * ‖g‖ ^ 2) := by
          rw [lintegral_enorm_calderonQFun_sq g]
          exact add_le_add (mul_le_mul_right (hK hb f) _) le_rfl
      _ = ENNReal.ofReal ((r / 2) * (K ^ 2 * M ^ 2 * ‖f‖ ^ 2) +
            (2 * r)⁻¹ * (cψ * ‖g‖ ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ = ENNReal.ofReal (K * Real.sqrt cψ * M * ‖f‖ * ‖g‖) := by
          congr 1
          have h1 : (r / 2) * (K ^ 2 * M ^ 2 * ‖f‖ ^ 2) =
              (K * Real.sqrt cψ * M * ‖f‖ * ‖g‖) / 2 := by
            dsimp only [r]
            have hK0 : K ≠ 0 := hK_pos.ne'
            have hMne : M ≠ 0 := hM_pos.ne'
            have hfne : ‖f‖ ≠ 0 := hf_pos.ne'
            field_simp [hK0, hMne, hfne]
          have h2 : (2 * r)⁻¹ * (cψ * ‖g‖ ^ 2) =
              (K * Real.sqrt cψ * M * ‖f‖ * ‖g‖) / 2 := by
            dsimp only [r]
            have hs0 : Real.sqrt cψ ≠ 0 := (Real.sqrt_pos.mpr hcψ).ne'
            have hgne : ‖g‖ ≠ 0 := hg_pos.ne'
            have hK0 : K ≠ 0 := hK_pos.ne'
            have hMne : M ≠ 0 := hM_pos.ne'
            have hfne : ‖f‖ ≠ 0 := hf_pos.ne'
            field_simp [hs0, hgne, hK0, hMne, hfne]
            have hsq : Real.sqrt cψ * Real.sqrt cψ = cψ := Real.mul_self_sqrt hcψ.le
            nlinarith [hsq]
          linarith
  have hint := paraproductOp_integrable hb f g
  have hint_norm : ∫ q, ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
      starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ ∂μPos ≤
      K * Real.sqrt cψ * M * ‖f‖ * ‖g‖ := by
    have hof : ENNReal.ofReal (∫ q, ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
        starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ ∂μPos) ≤
        ENNReal.ofReal (K * Real.sqrt cψ * M * ‖f‖ * ‖g‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint.norm (.of_forall fun _ ↦ norm_nonneg _)]
      exact (lintegral_congr fun q ↦ ofReal_norm _).trans_le hlint_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcψ.le]
  calc cψ⁻¹ * ‖∫ q, (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ) ∂μPos‖
      ≤ cψ⁻¹ * ∫ q, ‖(calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)‖ ∂μPos :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ cψ⁻¹ * (K * Real.sqrt cψ * M * ‖f‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = C * M * ‖f‖ * ‖g‖ := by dsimp only [C]; ring

omit [Nontrivial V] in
private lemma calderonPFun_add_Lp {t : ℝ} (ht : 0 < t) (f₁ f₂ : Lp ℂ 2 (volume : Measure V))
    (z : V) : calderonPFun t (f₁ + f₂ : Lp ℂ 2 (volume : Measure V)) z =
      calderonPFun t f₁ z + calderonPFun t f₂ z := by
  rw [calderonPFun_apply, calderonPFun_apply, calderonPFun_apply,
    ← integral_add
      (integrable_calderonPhiT_mul_of_locallyIntegrable ht z
        ((Lp.memLp f₁).locallyIntegrable (by norm_num)))
      (integrable_calderonPhiT_mul_of_locallyIntegrable ht z
        ((Lp.memLp f₂).locallyIntegrable (by norm_num)))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f₁ f₂] with w hw
  rw [hw, Pi.add_apply, mul_add]

omit [Nontrivial V] in
private lemma calderonPFun_smul_Lp (t : ℝ) (c : ℂ) (f : Lp ℂ 2 (volume : Measure V)) (z : V) :
    calderonPFun t (c • f : Lp ℂ 2 (volume : Measure V)) z = c * calderonPFun t f z := by
  rw [calderonPFun_apply, calderonPFun_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with w hw
  rw [hw, Pi.smul_apply, smul_eq_mul]; ring

omit [Nontrivial V] in
private lemma calderonQFun_add_Lp {t : ℝ} (ht : 0 < t) (g₁ g₂ : Lp ℂ 2 (volume : Measure V))
    (z : V) : calderonQFun t (g₁ + g₂ : Lp ℂ 2 (volume : Measure V)) z =
      calderonQFun t g₁ z + calderonQFun t g₂ z := by
  rw [calderonQFun_apply, calderonQFun_apply, calderonQFun_apply,
    ← integral_add
      (integrable_calderonPsiT_mul_of_locallyIntegrable ht z
        ((Lp.memLp g₁).locallyIntegrable (by norm_num)))
      (integrable_calderonPsiT_mul_of_locallyIntegrable ht z
        ((Lp.memLp g₂).locallyIntegrable (by norm_num)))]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add g₁ g₂] with w hw
  rw [hw, Pi.add_apply, mul_add]

omit [Nontrivial V] in
private lemma calderonQFun_smul_Lp (t : ℝ) (c : ℂ) (g : Lp ℂ 2 (volume : Measure V)) (z : V) :
    calderonQFun t (c • g : Lp ℂ 2 (volume : Measure V)) z = c * calderonQFun t g z := by
  rw [calderonQFun_apply, calderonQFun_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c g] with w hw
  rw [hw, Pi.smul_apply, smul_eq_mul]; ring

private noncomputable def paraproductBilin {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    Lp ℂ 2 (volume : Measure V) →L⋆[ℂ] Lp ℂ 2 (volume : Measure V) →L[ℂ] ℂ :=
  let μPos : Measure (V × ℝ) := volume.prod (volume.restrict (Ioi (0 : ℝ)))
  let F : Lp ℂ 2 (volume : Measure V) → Lp ℂ 2 (volume : Measure V) → ℂ := fun f g ↦
    (calderonConst V : ℂ)⁻¹ *
      ∫ q : V × ℝ,
        (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
          starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ) ∂μPos
  have hae_pos : ∀ᵐ q : V × ℝ ∂μPos, 0 < q.2 := by
    dsimp only [μPos]; rw [prod_restrict_Ioi_eq]
    exact (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)).mono fun _ hq ↦ hq.2
  LinearMap.mkContinuousOfExistsBound₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
      (fun f g ↦ starRingEnd ℂ (F f g))
      (fun f₁ f₂ g ↦ by
        rw [← map_add]
        congr 1
        dsimp only [F]
        rw [← mul_add, ← integral_add (paraproductOp_integrable hb f₁ g)
          (paraproductOp_integrable hb f₂ g)]
        congr 1
        refine integral_congr_ae (hae_pos.mono fun q hq ↦ ?_)
        dsimp only
        rw [calderonPFun_add_Lp hq f₁ f₂ q.1]; ring)
      (fun c f g ↦ by
        simp only [smul_eq_mul]
        rw [← map_mul]
        congr 1
        dsimp only [F]
        rw [mul_left_comm]
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun q ↦ ?_)
        dsimp only
        rw [calderonPFun_smul_Lp q.2 c f q.1]; ring)
      (fun f g₁ g₂ ↦ by
        rw [← map_add]
        congr 1
        dsimp only [F]
        rw [← mul_add, ← integral_add (paraproductOp_integrable hb f g₁)
          (paraproductOp_integrable hb f g₂)]
        congr 1
        refine integral_congr_ae (hae_pos.mono fun q hq ↦ ?_)
        dsimp only
        rw [calderonQFun_add_Lp hq g₁ g₂ q.1, map_add]; ring)
      (fun c f g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have h1 : F f (c • g) = starRingEnd ℂ c * F f g := by
          dsimp only [F]
          rw [mul_left_comm]
          congr 1
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun q ↦ ?_)
          dsimp only
          rw [calderonQFun_smul_Lp q.2 c g q.1, map_mul]; ring
        rw [h1, map_mul, Complex.conj_conj]))
    (by
      obtain ⟨C, _, hC⟩ := exists_paraproduct_bilin_bound (V := V)
      refine ⟨C * (TauCeti.bmoSeminorm b volume).toReal, fun f g ↦ ?_⟩
      simpa only [LinearMap.mk₂'ₛₗ_apply, Complex.norm_conj] using hC hb f g)

/-- The **BMO paraproduct operator** `Π_b : L²(V; ℂ) →L[ℂ] L²(V; ℂ)` associated to `b ∈ BMO(V)`,
characterized by `⟪g, Π_b f⟫ = c_ψ⁻¹ ∫₀^∞ ∫_V (Q_t b)(z) (P_t f)(z) conj(Q_t g(z)) dz dt / t`. -/
noncomputable def paraproductOp {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  InnerProductSpace.continuousLinearMapOfBilin (paraproductBilin hb)

/-- Exact inner-product formula for the paraproduct operator `paraproductOp hb`. -/
theorem inner_paraproductOp {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (f g : Lp ℂ 2 (volume : Measure V)) :
    inner ℂ g (paraproductOp hb f) =
      (calderonConst V : ℂ)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (∫ z : V, calderonQFun t b z * calderonPFun t f z *
            starRingEnd ℂ (calderonQFun t g z)) / (t : ℂ) := by
  rw [← inner_conj_symm, paraproductOp, InnerProductSpace.continuousLinearMapOfBilin_apply]
  have h1 : starRingEnd ℂ (paraproductBilin hb f g) =
      (calderonConst V : ℂ)⁻¹ *
        ∫ q : V × ℝ,
          (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
            starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)
          ∂(volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    change starRingEnd ℂ (starRingEnd ℂ _) = _
    rw [Complex.conj_conj]
  rw [h1, integral_prod_symm _ (paraproductOp_integrable hb f g)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only
  rw [integral_div]

/-- Quantitative BMO operator-norm bound for `paraproductOp hb`: there exists `C ≥ 0` depending
only on `V`, `φ`, and `ψ` such that `‖paraproductOp hb‖ ≤ C * ‖b‖_{BMO}` for all
`b ∈ BMO(V; ℂ)`. -/
theorem exists_opNorm_paraproductOp_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : V → ℂ} (hb : TauCeti.MemBMO b volume),
      ‖paraproductOp hb‖ ≤ C * (TauCeti.bmoSeminorm b volume).toReal := by
  obtain ⟨C, hC0, hC⟩ := exists_paraproduct_bilin_bound (V := V)
  refine ⟨C, hC0, fun {b} hb ↦ ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC0 ENNReal.toReal_nonneg) fun f ↦ ?_⟩
  have hpair : ∀ g : Lp ℂ 2 (volume : Measure V),
      ‖inner ℂ g (paraproductOp hb f)‖ ≤
        C * (TauCeti.bmoSeminorm b volume).toReal * ‖f‖ * ‖g‖ := fun g ↦ by
    rw [← inner_conj_symm, paraproductOp, InnerProductSpace.continuousLinearMapOfBilin_apply]
    have h1 : ‖starRingEnd ℂ (paraproductBilin hb f g)‖ =
        ‖(calderonConst V : ℂ)⁻¹ *
          ∫ q : V × ℝ,
            (calderonQFun q.2 b q.1 * calderonPFun q.2 f q.1 *
              starRingEnd ℂ (calderonQFun q.2 g q.1)) / (q.2 : ℂ)
            ∂(volume.prod (volume.restrict (Ioi (0 : ℝ))))‖ := by
      change ‖starRingEnd ℂ (starRingEnd ℂ _)‖ = _
      rw [Complex.conj_conj]
    rw [h1]
    exact hC hb f g
  by_cases hpf : paraproductOp hb f = 0
  · rw [hpf, norm_zero]
    exact mul_nonneg (mul_nonneg hC0 ENNReal.toReal_nonneg) (norm_nonneg f)
  · have hpos : 0 < ‖paraproductOp hb f‖ := norm_pos_iff.mpr hpf
    have hsq := hpair (paraproductOp hb f)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

/-- The distributional paraproduct operator `𝓓(⊤, ℝ) →L[ℝ] 𝓓'(⊤, ℂ)` induced by `paraproductOp`. -/
noncomputable def paraproductDistOp {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ) :=
  lpToDistribution.comp (((paraproductOp hb).restrictScalars ℝ).comp testFunctionToLpComplex)

@[simp]
theorem paraproductDistOp_apply {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    paraproductDistOp hb φ ψ =
      ∫ x : V, paraproductOp hb (testFunctionToLpComplex φ) x * (ψ x : ℂ) := by
  simp [paraproductDistOp, lpToDistribution_apply]

/-- Explicit integral formula for `paraproductDistOp hb φ ψ` on real test functions `φ, ψ`. -/
theorem paraproductDistOp_eq_integral {b : V → ℂ} (hb : TauCeti.MemBMO b volume)
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    paraproductDistOp hb φ ψ =
      (calderonConst V : ℂ)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (∫ z : V, calderonQFun t b z * calderonPFun t (fun x ↦ (φ x : ℂ)) z *
            calderonQFun t (fun x ↦ (ψ x : ℂ)) z) / (t : ℂ) := by
  rw [paraproductDistOp_apply, ← inner_testFunctionToLpComplex ψ, inner_paraproductOp]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  congr 1
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hP : calderonPFun t (testFunctionToLpComplex φ) z =
      calderonPFun t (fun x ↦ (φ x : ℂ)) z := by
    rw [calderonPFun_apply, calderonPFun_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_testFunctionToLpComplex φ] with w hw
    rw [hw]
  have hQ : starRingEnd ℂ (calderonQFun t (testFunctionToLpComplex ψ) z) =
      calderonQFun t (fun x ↦ (ψ x : ℂ)) z := by
    have hQ0 : calderonQFun t (testFunctionToLpComplex ψ) z =
        calderonQFun t (fun x ↦ (ψ x : ℂ)) z := by
      rw [calderonQFun_apply, calderonQFun_apply]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFunctionToLpComplex ψ] with w hw
      rw [hw]
    rw [hQ0, calderonQFun_apply]
    have hreal : ∫ w : V, (calderonPsiT t (z - w) : ℂ) * (ψ w : ℂ) =
        ((∫ w : V, calderonPsiT t (z - w) * ψ w : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun w ↦ by simp)
    rw [hreal, Complex.conj_ofReal]
  rw [hP, hQ]

/-- Every BMO paraproduct operator satisfies the weak boundedness property. -/
theorem hasWeakBoundednessProperty_paraproductDistOp {b : V → ℂ} (hb : TauCeti.MemBMO b volume) :
    HasWeakBoundednessProperty (paraproductDistOp hb) :=
  hasWeakBoundednessProperty_of_L2_bounded (paraproductOp hb)
    (fun φ ψ ↦ (paraproductDistOp_apply hb φ ψ).symm)

private def paraproductConjSL : ℂ →L⋆[ℂ] ℂ where
  toFun := starRingEnd ℂ
  map_add' := map_add (starRingEnd ℂ)
  map_smul' c z := map_mul (starRingEnd ℂ) c z
  cont := Complex.conjCLE.continuous

/-- Complex-bilinear transpose `T₂^t := conj ∘ T₂† ∘ conj` of a bounded `L²` operator. -/
noncomputable def paraproductTransposeOp
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) :
    Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) :=
  let J := paraproductConjSL.compLpL 2 (volume : Measure V)
  J.comp ((ContinuousLinearMap.adjoint T₂).comp J)

/-- Distributional operator induced by `paraproductTransposeOp T₂`. -/
noncomputable def paraproductTransposeDistOp
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) :
    𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ) :=
  lpToDistribution.comp
    (((paraproductTransposeOp T₂).restrictScalars ℝ).comp testFunctionToLpComplex)

omit [Nontrivial V] in
/-- Distributional pairing of `paraproductTransposeDistOp T₂` via `paraproductTransposeOp`. -/
theorem paraproductTransposeDistOp_eq_lpToDistribution
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    paraproductTransposeDistOp T₂ φ ψ =
      ∫ x : V, paraproductTransposeOp T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) := by
  simp [paraproductTransposeDistOp, lpToDistribution_apply]

omit [Nontrivial V] in
/-- Distributional pairing of `paraproductTransposeDistOp T₂` swaps `φ` and `ψ`. -/
@[simp]
theorem paraproductTransposeDistOp_apply
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V))
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    paraproductTransposeDistOp T₂ φ ψ =
      ∫ x : V, T₂ (testFunctionToLpComplex ψ) x * (φ x : ℂ) := by
  rw [paraproductTransposeDistOp_eq_lpToDistribution]
  let J := paraproductConjSL.compLpL 2 (volume : Measure V)
  have hJ_real : ∀ η : 𝓓((⊤ : Opens V), ℝ),
      J (testFunctionToLpComplex η) = testFunctionToLpComplex η := fun η ↦ Lp.ext <| by
    filter_upwards [paraproductConjSL.coeFn_compLpL (p := 2) (μ := (volume : Measure V))
        (testFunctionToLpComplex η), coeFn_testFunctionToLpComplex η] with x hx1 hx2
    rw [show (J (testFunctionToLpComplex η) : V → ℂ) x = _ from hx1, hx2]
    exact Complex.conj_ofReal (η x)
  have hJ_pair : ∀ u : Lp ℂ 2 (volume : Measure V),
      ∫ x : V, (J u) x * (ψ x : ℂ) = inner ℂ u (testFunctionToLpComplex ψ) := fun u ↦ by
    rw [← inner_conj_symm, inner_testFunctionToLpComplex]
    have hint : Integrable (fun x : V ↦ u x * (ψ x : ℂ)) volume := by
      simpa only [Complex.real_smul, mul_comm] using
        ((Lp.memLp u).locallyIntegrable (by norm_num)).integrable_smul_left_of_hasCompactSupport
          ψ.continuous ψ.hasCompactSupport
    have hconj : starRingEnd ℂ (∫ x : V, u x * (ψ x : ℂ)) =
        ∫ x : V, starRingEnd ℂ (u x) * (ψ x : ℂ) := by
      rw [show starRingEnd ℂ (∫ x : V, u x * (ψ x : ℂ)) =
          (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) _ from rfl,
        ← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
      exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.conj_ofReal])
    rw [hconj]
    refine integral_congr_ae ?_
    filter_upwards [paraproductConjSL.coeFn_compLpL (p := 2) (μ := (volume : Measure V)) u]
      with x hx
    rw [show (J u : V → ℂ) x = _ from hx]
    rfl
  change ∫ x : V, (J ((ContinuousLinearMap.adjoint T₂) (J (testFunctionToLpComplex φ)))) x *
      (ψ x : ℂ) = _
  rw [hJ_pair, hJ_real φ, ContinuousLinearMap.adjoint_inner_left, inner_testFunctionToLpComplex]

omit [Nontrivial V] in
/-- The transpose of any bounded `L²` operator satisfies the weak boundedness property. -/
theorem hasWeakBoundednessProperty_paraproductTransposeDistOp
    (T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V)) :
    HasWeakBoundednessProperty (paraproductTransposeDistOp T₂) :=
  hasWeakBoundednessProperty_of_L2_bounded (paraproductTransposeOp T₂)
    (fun φ ψ ↦ (paraproductTransposeDistOp_eq_lpToDistribution T₂ φ ψ).symm)

end Paraproduct

end MeasureTheory

end
