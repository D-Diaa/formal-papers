module

public import PaperLib.Analysis.NonlinearKineticDecoupling.VillaniGuoCutoff

/-!
# Symmetrized Grad Angular-Cutoff Profile and Operator Equivalence

Even, Borel-measurable, non-negative symmetrization `symCutoffProfile` of an admissible Grad
angular-cutoff profile $b \in L^1([-1, 1], (1 - s^2)^{(d-3)/2} ds)$, together with:
1. `isBoltzmannCollisionKernel_gradCutoffKernel_symCutoffProfile`: the symmetrized kernel
   satisfies `IsBoltzmannCollisionKernel`.
2. Exact operator equivalence (`boltzmannGainOp`, `boltzmannLossOp`, `boltzmannCollisionOp`, and
   `IsPeriodicBoltzmannSolution`) between `gradCutoffKernel γ b` and
   `gradCutoffKernel γ (symCutoffProfile b)`.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal RealInnerProductSpace

namespace MeasureTheory

section SymmetrizedCutoffAndEquiv

lemma aestronglyMeasurable_of_isGradCutoffProfile {d : ℕ} {b : ℝ → ℝ}
    (hb : IsGradCutoffProfile d b) :
    AEStronglyMeasurable b (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hw : Measurable (fun s : ℝ ↦ (1 - s ^ 2) ^ (-(((d : ℝ) - 3) / 2))) :=
    (measurable_const.sub (measurable_id.pow_const 2)).pow_const _
  refine (hb.1.aestronglyMeasurable.mul hw.aestronglyMeasurable).congr ?_
  have hae : ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), s ∈ Set.Ioo (-1 : ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae] with s hs
  have hs1 : s ^ 2 < 1 := by
    simpa [sq_abs] using sq_lt_sq₀ (abs_nonneg s) zero_le_one |>.mpr
      (abs_lt.mpr (Set.mem_Ioo.mp hs))
  have h1s : 0 < 1 - s ^ 2 := by linarith
  dsimp only [Pi.mul_apply]
  rw [mul_assoc, ← Real.rpow_add h1s, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Borel-measurable, pointwise non-negative, even symmetrization of a Grad angular-cutoff profile
$b$ supported on $[-1, 1]$. -/
noncomputable def symCutoffProfile (b : ℝ → ℝ) (s : ℝ) : ℝ := by
  classical
  exact if h : AEStronglyMeasurable b (volume.restrict (Set.Icc (-1 : ℝ) 1)) then
    if |s| ≤ 1 then (max (h.mk b s) 0 + max (h.mk b (-s)) 0) / 2 else 0
  else 0

lemma symCutoffProfile_nonneg (b : ℝ → ℝ) (s : ℝ) : 0 ≤ symCutoffProfile b s := by
  classical
  dsimp only [symCutoffProfile]
  split_ifs <;> positivity

lemma symCutoffProfile_neg (b : ℝ → ℝ) (s : ℝ) :
    symCutoffProfile b (-s) = symCutoffProfile b s := by
  classical
  dsimp only [symCutoffProfile]
  simp only [abs_neg, neg_neg]
  split_ifs <;> ring

lemma measurable_symCutoffProfile (b : ℝ → ℝ) : Measurable (symCutoffProfile b) := by
  classical
  unfold symCutoffProfile
  split_ifs with h
  · refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) ?_
      measurable_const
    have hm : Measurable (h.mk b) := h.stronglyMeasurable_mk.measurable
    exact ((hm.max measurable_const).add
      ((hm.comp measurable_neg).max measurable_const)).div_const 2
  · exact measurable_const

private lemma measurePreserving_neg_Icc :
    MeasurePreserving (fun s : ℝ ↦ -s) (volume.restrict (Set.Icc (-1 : ℝ) 1))
      (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  refine ⟨measurable_neg, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
    Measure.restrict_apply hs]
  have hpre : ((fun t : ℝ ↦ -t) ⁻¹' s) ∩ Set.Icc (-1 : ℝ) 1 =
      (fun t : ℝ ↦ -t) ⁻¹' (s ∩ Set.Icc (-1 : ℝ) 1) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Icc),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]

lemma symCutoffProfile_ae_eq {d : ℕ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    symCutoffProfile b =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun s ↦ (b s + b (-s)) / 2 := by
  classical
  have hm := aestronglyMeasurable_of_isGradCutoffProfile hb
  have hmk : hm.mk b =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)] b := hm.ae_eq_mk.symm
  have hmk_neg : (fun s : ℝ ↦ hm.mk b (-s)) =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun s : ℝ ↦ b (-s) :=
    measurePreserving_neg_Icc.quasiMeasurePreserving.ae_eq_comp hmk
  have hb_neg : ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), 0 < b (-s) :=
    measurePreserving_neg_Icc.quasiMeasurePreserving.ae hb.2
  filter_upwards [ae_restrict_mem measurableSet_Icc, hmk, hmk_neg, hb.2, hb_neg]
    with s hs h1 h2 hp1 hp2
  have hs_abs : |s| ≤ 1 := abs_le.mpr hs
  unfold symCutoffProfile
  split_ifs
  rw [h1, h2, max_eq_left hp1.le, max_eq_left hp2.le]

lemma le_two_mul_symCutoffProfile_ae {d : ℕ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), b s ≤ 2 * symCutoffProfile b s := by
  have hb_neg : ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), 0 < b (-s) :=
    measurePreserving_neg_Icc.quasiMeasurePreserving.ae hb.2
  filter_upwards [symCutoffProfile_ae_eq hb, hb_neg] with s hs hpos
  rw [hs]
  linarith

lemma symCutoffProfile_pos_ae {d : ℕ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), 0 < symCutoffProfile b s := by
  have hb_neg : ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), 0 < b (-s) :=
    measurePreserving_neg_Icc.quasiMeasurePreserving.ae hb.2
  filter_upwards [symCutoffProfile_ae_eq hb, hb.2, hb_neg] with s hs h1 h2
  rw [hs]
  linarith

lemma isGradCutoffProfile_symCutoffProfile {d : ℕ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    IsGradCutoffProfile d (symCutoffProfile b) := by
  refine ⟨?_, symCutoffProfile_pos_ae hb⟩
  have hneg_int : IntegrableOn (fun s : ℝ ↦ b (-s) * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Set.Icc (-1 : ℝ) 1) volume := by
    have hcomp := measurePreserving_neg_Icc.integrable_comp_of_integrable hb.1
    refine hcomp.congr (.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_def]
    rw [neg_sq]
  have havg : IntegrableOn
      (fun s : ℝ ↦ ((b s + b (-s)) / 2) * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Set.Icc (-1 : ℝ) 1) volume := by
    refine ((hb.1.add hneg_int).const_mul (1 / 2)).congr (.of_forall fun s ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  refine havg.congr_fun_ae ?_
  filter_upwards [symCutoffProfile_ae_eq hb] with s hs
  rw [hs]

lemma quasiMeasurePreserving_inner_sphereSurfaceMeasure {d : ℕ} (hd : 2 ≤ d)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    QuasiMeasurePreserving (fun w : EuclideanSpace ℝ (Fin d) ↦ inner ℝ e w)
      (sphereSurfaceMeasure d) (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hmeas : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ inner ℝ e w) :=
    (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hcomp := lintegral_comp_inner_sphereSurfaceMeasure hd he (g := s.indicator (fun _ ↦ 1))
    (measurable_const.indicator hs)
  have h_ae : (fun t : ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
      ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2))) =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
      0 := by
    have hs0 : ∀ᵐ t ∂volume.restrict (Set.Icc (-1 : ℝ) 1), t ∉ s :=
      ae_iff.mpr (by simpa using hzero)
    filter_upwards [hs0] with t ht
    simp only [Set.indicator_of_notMem ht, zero_mul, Pi.zero_apply]
  have hlhs : (sphereSurfaceMeasure d) ((fun w ↦ inner ℝ e w) ⁻¹' s) =
      ∫⁻ w : EuclideanSpace ℝ (Fin d), s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (inner ℝ e w)
        ∂sphereSurfaceMeasure d := by
    rw [← one_mul ((sphereSurfaceMeasure d) _), ← lintegral_indicator_const (hmeas hs)]
    refine lintegral_congr fun w ↦ rfl
  rw [hlhs, hcomp]
  have hr0 : (∫⁻ t in Set.Icc (-1 : ℝ) 1,
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) t *
        ENNReal.ofReal ((1 - t ^ 2) ^ (((d : ℝ) - 3) / 2))) = 0 :=
    (lintegral_congr_ae h_ae).trans lintegral_zero
  rw [hr0, mul_zero]

lemma lintegral_ofReal_comp_inner_sphereSurfaceMeasure {d : ℕ} (hd : 2 ≤ d)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    (∫⁻ w : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (φ (inner ℝ e w)) ∂sphereSurfaceMeasure d) =
      ENNReal.ofReal (sphereAxisConst d) *
        ∫⁻ s in Set.Icc (-1 : ℝ) 1,
          ENNReal.ofReal (φ s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
  rw [lintegral_comp_inner_sphereSurfaceMeasure hd he hφ.ennreal_ofReal]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hs1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  rw [ENNReal.ofReal_mul' (Real.rpow_nonneg (by linarith) _)]

lemma integrable_comp_inner_sphereSurfaceMeasure_of_integrableOn {d : ℕ} (hd : 2 ≤ d)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hint : IntegrableOn (fun s ↦ φ s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Set.Icc (-1 : ℝ) 1) volume) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ φ (inner ℝ e w)) (sphereSurfaceMeasure d) ∧
      (∫ w : EuclideanSpace ℝ (Fin d), φ (inner ℝ e w) ∂sphereSurfaceMeasure d) =
        sphereAxisConst d *
          ∫ s in Set.Icc (-1 : ℝ) 1, φ s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  have h_abs_int : IntegrableOn (fun s ↦ |φ s| * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Set.Icc (-1 : ℝ) 1) volume := by
    refine hint.norm.congr ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦ ?_))
    have hs1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    have hw : 0 ≤ (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := Real.rpow_nonneg (by linarith) _
    simp [Real.norm_eq_abs, abs_of_nonneg hw]
  have h_abs_all : ∀ {ψ : ℝ → ℝ}, Measurable ψ → (∀ s, 0 ≤ ψ s) →
      IntegrableOn (fun s ↦ ψ s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
        (Set.Icc (-1 : ℝ) 1) volume →
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ψ (inner ℝ e w)) (sphereSurfaceMeasure d) ∧
        (∫ w : EuclideanSpace ℝ (Fin d), ψ (inner ℝ e w) ∂sphereSurfaceMeasure d) =
          sphereAxisConst d *
            ∫ s in Set.Icc (-1 : ℝ) 1, ψ s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := by
    intro ψ hψ hψ_nn hψ_int
    have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ ψ (inner ℝ e w)) :=
      hψ.comp (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable
    have hl : (∫⁻ w : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (ψ (inner ℝ e w))
          ∂sphereSurfaceMeasure d) < ⊤ := by
      rw [lintegral_ofReal_comp_inner_sphereSurfaceMeasure hd he hψ]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      have hw_nn : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
          0 ≤ ψ s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := fun s hs ↦
        mul_nonneg (hψ_nn s) (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hψ_int
        ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hw_nn))]
      exact ENNReal.ofReal_lt_top
    have hint_w : Integrable (fun w ↦ ψ (inner ℝ e w)) (sphereSurfaceMeasure d) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      refine lt_of_eq_of_lt (lintegral_congr fun w ↦ Real.eNorm_of_nonneg (hψ_nn _)) hl
    refine ⟨hint_w, ?_⟩
    have hw_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
        fun s ↦ ψ s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) :=
      (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦
        mul_nonneg (hψ_nn s) (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _))
    have hof : ENNReal.ofReal (∫ w, ψ (inner ℝ e w) ∂sphereSurfaceMeasure d) =
        ENNReal.ofReal (sphereAxisConst d *
          ∫ s in Set.Icc (-1 : ℝ) 1, ψ s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_w (.of_forall fun _ ↦ hψ_nn _),
        lintegral_ofReal_comp_inner_sphereSurfaceMeasure hd he hψ,
        ENNReal.ofReal_mul (sphereAxisConst_pos hd).le,
        ofReal_integral_eq_lintegral_ofReal hψ_int hw_nn]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ hψ_nn _)
      (mul_nonneg (sphereAxisConst_pos hd).le (integral_nonneg_of_ae hw_nn))).mp hof
  have hpos_int : IntegrableOn (fun s ↦ max (φ s) 0 * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Set.Icc (-1 : ℝ) 1) volume := by
    refine h_abs_int.mono' (AEStronglyMeasurable.mul
      (hφ.max measurable_const).aestronglyMeasurable
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦ ?_))
    have hw : 0 ≤ (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) :=
      Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) hw)]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) hw
  have hneg_int : IntegrableOn (fun s ↦ max (-φ s) 0 * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Set.Icc (-1 : ℝ) 1) volume := by
    refine h_abs_int.mono' (AEStronglyMeasurable.mul
      (hφ.neg.max measurable_const).aestronglyMeasurable
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦ ?_))
    have hw : 0 ≤ (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) :=
      Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) hw)]
    exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) hw
  obtain ⟨hp_w, hp_eq⟩ := h_abs_all (hφ.max measurable_const) (fun _ ↦ le_max_right _ _) hpos_int
  obtain ⟨hn_w, hn_eq⟩ :=
    h_abs_all (ψ := fun s ↦ max (-φ s) 0) (hφ.neg.max measurable_const)
      (fun _ ↦ le_max_right _ _) hneg_int
  have hsub : (fun w ↦ φ (inner ℝ e w)) =
      fun w ↦ max (φ (inner ℝ e w)) 0 - max (-φ (inner ℝ e w)) 0 := by
    ext w; exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hsub_s : (fun s ↦ φ s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) =
      fun s ↦ max (φ s) 0 * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) -
        max (-φ s) 0 * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := by
    ext s; rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  refine ⟨(hp_w.sub hn_w).congr (.of_forall fun w ↦ (hsub ▸ rfl)), ?_⟩
  have hdiff : (∫ w, φ (inner ℝ e w) ∂sphereSurfaceMeasure d) =
      (∫ w, max (φ (inner ℝ e w)) 0 ∂sphereSurfaceMeasure d) -
        ∫ w, max (-φ (inner ℝ e w)) 0 ∂sphereSurfaceMeasure d := by
    rw [← integral_sub hp_w hn_w]
    exact integral_congr_ae (.of_forall fun w ↦ congrFun hsub w)
  rw [hdiff, hp_eq, hn_eq, ← mul_sub, ← integral_sub hpos_int hneg_int]
  congr 1
  exact integral_congr_ae (.of_forall fun s ↦ (congrFun hsub_s s).symm)

/-- Integrated angular cross-section constant $c_b = \int_{\mathbb{S}^{d-1}} b(\langle e, \omega
\rangle) \, d\omega > 0$. -/
noncomputable def gradCutoffConst (d : ℕ) (b : ℝ → ℝ) : ℝ :=
  sphereAxisConst d *
    ∫ s in Set.Icc (-1 : ℝ) 1, symCutoffProfile b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)

lemma gradCutoffConst_def (d : ℕ) (b : ℝ → ℝ) :
    gradCutoffConst d b =
      sphereAxisConst d *
        ∫ s in Set.Icc (-1 : ℝ) 1,
          symCutoffProfile b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) :=
  rfl

lemma gradCutoffConst_pos {d : ℕ} (hd : 2 ≤ d) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    0 < gradCutoffConst d b := by
  have hbs := isGradCutoffProfile_symCutoffProfile hb
  refine mul_pos (sphereAxisConst_pos hd) ?_
  have hae_pos : ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1),
      0 < symCutoffProfile b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2) := by
    have h1 : ∀ᵐ s ∂volume.restrict (Set.Icc (-1 : ℝ) 1), s ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [hbs.2, h1] with s hs_pos hs_ioo
    have hs1 : s ^ 2 < 1 := by
      simpa [sq_abs] using sq_lt_sq₀ (abs_nonneg s) zero_le_one |>.mpr
        (abs_lt.mpr (Set.mem_Ioo.mp hs_ioo))
    exact mul_pos hs_pos (Real.rpow_pos_of_pos (by linarith) _)
  have hne : volume.restrict (Set.Icc (-1 : ℝ) 1) ≠ 0 := by
    intro h
    have h0 : volume (Set.Icc (-1 : ℝ) 1) = 0 := by
      simpa using congrArg (fun m : Measure ℝ ↦ m Set.univ) h
    rw [Real.volume_Icc] at h0
    norm_num at h0
  have hsupp_pos : 0 < (volume.restrict (Set.Icc (-1 : ℝ) 1))
      (Function.support fun s ↦ symCutoffProfile b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
    by_contra h0
    have h0' : (volume.restrict (Set.Icc (-1 : ℝ) 1))
        (Function.support fun s ↦ symCutoffProfile b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) =
        0 :=
      le_antisymm (not_lt.mp h0) (bot_le)
    have hsub : {s | 0 < symCutoffProfile b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)} ⊆
        Function.support (fun s ↦ symCutoffProfile b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)) :=
      fun s hs ↦ hs.ne'
    have hm0 : (volume.restrict (Set.Icc (-1 : ℝ) 1))
        {s | 0 < symCutoffProfile b s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2)}ᶜ = 0 :=
      ae_iff.mp hae_pos
    apply hne
    rw [← Measure.measure_univ_eq_zero]
    have hu := measure_mono_null hsub h0'
    have huni := measure_union_null hm0 hu
    simpa using huni
  exact (integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le) hbs.1).mpr hsupp_pos

lemma boltzmannAngularIntegral_gradCutoffKernel_sym {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    Integrable (gradCutoffKernel γ (symCutoffProfile b) z) (sphereSurfaceMeasure d) ∧
      boltzmannAngularIntegral (gradCutoffKernel γ (symCutoffProfile b)) z =
        ‖z‖ ^ γ * gradCutoffConst d b := by
  let e : EuclideanSpace ℝ (Fin d) := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hinner : ∀ w : EuclideanSpace ℝ (Fin d), inner ℝ z w / ‖z‖ = inner ℝ e w := fun w ↦ by
    simp only [e, real_inner_smul_left]
    ring
  have hbs := isGradCutoffProfile_symCutoffProfile hb
  obtain ⟨hint_s, hint_eq⟩ := integrable_comp_inner_sphereSurfaceMeasure_of_integrableOn hd he
    (measurable_symCutoffProfile b) hbs.1
  have hfun : gradCutoffKernel γ (symCutoffProfile b) z =
      fun w ↦ ‖z‖ ^ γ * symCutoffProfile b (inner ℝ e w) := by
    ext w; simp [gradCutoffKernel_apply, hinner w]
  rw [boltzmannAngularIntegral_apply, hfun]
  refine ⟨hint_s.const_mul (‖z‖ ^ γ), ?_⟩
  rw [integral_const_mul, hint_eq]
  rfl

lemma boltzmannAngularIntegral_gradCutoffKernel_eq_sym {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    boltzmannAngularIntegral (gradCutoffKernel γ b) z =
      boltzmannAngularIntegral (gradCutoffKernel γ (symCutoffProfile b)) z := by
  let e : EuclideanSpace ℝ (Fin d) := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hinner : ∀ w : EuclideanSpace ℝ (Fin d), inner ℝ z w / ‖z‖ = inner ℝ e w := fun w ↦ by
    simp only [e, real_inner_smul_left]
    ring
  have hqmp := quasiMeasurePreserving_inner_sphereSurfaceMeasure hd he
  have hm_b := aestronglyMeasurable_of_isGradCutoffProfile hb
  have hg_aem : AEStronglyMeasurable (fun w ↦ b (inner ℝ e w)) (sphereSurfaceMeasure d) :=
    hm_b.comp_quasiMeasurePreserving hqmp
  have hbs_sym := (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (γ := 0) hz).1
  have hbs_int :
      Integrable (fun w ↦ symCutoffProfile b (inner ℝ e w)) (sphereSurfaceMeasure d) :=
    hbs_sym.congr (.of_forall fun w ↦ by simp [gradCutoffKernel_apply, hinner])
  have hle_ae :
      ∀ᵐ w ∂sphereSurfaceMeasure d, b (inner ℝ e w) ≤ 2 * symCutoffProfile b (inner ℝ e w) :=
    hqmp.ae (le_two_mul_symCutoffProfile_ae hb)
  have hnn_ae : ∀ᵐ w ∂sphereSurfaceMeasure d, 0 ≤ b (inner ℝ e w) :=
    hqmp.ae (hb.2.mono fun _ h ↦ h.le)
  have hg_int : Integrable (fun w ↦ b (inner ℝ e w)) (sphereSurfaceMeasure d) := by
    refine (hbs_int.const_mul 2).mono' hg_aem ?_
    filter_upwards [hle_ae, hnn_ae] with w hle hnn
    rw [Real.norm_of_nonneg hnn]
    exact hle
  have hmp_neg := measurePreserving_neg_sphereSurfaceMeasure d
  have hneg_eq : (∫ w, b (-inner ℝ e w) ∂sphereSurfaceMeasure d) =
      ∫ w, b (inner ℝ e w) ∂sphereSurfaceMeasure d := by
    simp_rw [← inner_neg_right]
    exact hmp_neg.integral_comp (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
      (fun w ↦ b (inner ℝ e w))
  have hae_avg : (fun w ↦ symCutoffProfile b (inner ℝ e w)) =ᵐ[sphereSurfaceMeasure d]
      fun w ↦ (b (inner ℝ e w) + b (-inner ℝ e w)) / 2 :=
    hqmp.ae (symCutoffProfile_ae_eq hb)
  have hg_neg_int : Integrable (fun w ↦ b (-inner ℝ e w)) (sphereSurfaceMeasure d) := by
    simp_rw [← inner_neg_right]
    exact hmp_neg.integrable_comp_of_integrable hg_int
  have hsym_eq : (∫ w, symCutoffProfile b (inner ℝ e w) ∂sphereSurfaceMeasure d) =
      ∫ w, b (inner ℝ e w) ∂sphereSurfaceMeasure d := by
    rw [integral_congr_ae hae_avg]
    have hsplit : (∫ w, (b (inner ℝ e w) + b (-inner ℝ e w)) / 2 ∂sphereSurfaceMeasure d) =
        ((∫ w, b (inner ℝ e w) ∂sphereSurfaceMeasure d) +
          ∫ w, b (-inner ℝ e w) ∂sphereSurfaceMeasure d) / 2 := by
      simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
      rw [integral_const_mul, integral_add hg_int hg_neg_int]
    rw [hsplit, hneg_eq]
    ring
  simp only [boltzmannAngularIntegral_apply, gradCutoffKernel_apply, hinner, integral_const_mul,
    hsym_eq]

theorem isBoltzmannCollisionKernel_gradCutoffKernel_symCutoffProfile {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    IsBoltzmannCollisionKernel (gradCutoffKernel (d := d) γ (symCutoffProfile b)) := by
  let B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    gradCutoffKernel (d := d) γ (symCutoffProfile b)
  have hmeas : Measurable (Function.uncurry B) := by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ γ) := (continuous_norm.comp continuous_fst).measurable.pow_const γ
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inner ℝ p.1 p.2 / ‖p.1‖) :=
      (continuous_inner.measurable).div (continuous_norm.comp continuous_fst).measurable
    exact h1.mul ((measurable_symCutoffProfile b).comp h2)
  have hnonneg : ∀ z w, 0 ≤ B z w := fun z w ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg z) γ) (symCutoffProfile_nonneg b _)
  have hinv : ∀ z₁ z₂ w₁ w₂ : EuclideanSpace ℝ (Fin d),
      ‖w₁‖ = 1 → ‖w₂‖ = 1 → ‖z₁‖ = ‖z₂‖ → |inner ℝ z₁ w₁| = |inner ℝ z₂ w₂| →
        B z₁ w₁ = B z₂ w₂ := by
    intro z₁ z₂ w₁ w₂ _ _ hzn hinn
    simp only [B, gradCutoffKernel_apply, hzn]
    congr 1
    by_cases hz2 : ‖z₂‖ = 0
    · simp [hz2]
    · have habs : |inner ℝ z₁ w₁ / ‖z₂‖| = |inner ℝ z₂ w₂ / ‖z₂‖| := by
        rw [abs_div, abs_div, hinn]
      rcases abs_eq_abs.mp habs with h | h
      · rw [h]
      · rw [h, symCutoffProfile_neg]
  have hae_int : ∀ᵐ z ∂volume, Integrable (B z) (sphereSurfaceMeasure d) := by
    filter_upwards [ae_ne_volume hd 0] with z hz
    exact (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb hz).1
  have hA_ae : boltzmannAngularIntegral B =ᵐ[volume]
      fun z ↦ ‖z‖ ^ γ * gradCutoffConst d b := by
    filter_upwards [ae_ne_volume hd 0] with z hz
    exact (boltzmannAngularIntegral_gradCutoffKernel_sym hd hb hz).2
  have hcont_rhs :
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ γ * gradCutoffConst d b) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hγ₀).mul continuous_const
  have hloc : LocallyIntegrable (boltzmannAngularIntegral B) volume :=
    hcont_rhs.locallyIntegrable.congr hA_ae.symm
  refine ⟨hmeas, hnonneg, hinv, hae_int, hloc, fun R hR ↦ ?_⟩
  let C : ℝ := gradCutoffConst d b
  have hC : 0 ≤ C := (gradCutoffConst_pos hd hb).le
  have hbound : ∀ z : EuclideanSpace ℝ (Fin d),
      (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R, boltzmannAngularIntegral B w =
        (1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R, ‖w‖ ^ γ * C := fun z ↦ by
    congr 1
    exact setIntegral_congr_ae measurableSet_closedBall (hA_ae.mono fun w hw _ ↦ hw)
  have hle : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖(1 + ‖z‖ ^ 2)⁻¹ * ∫ w in Metric.closedBall z R, boltzmannAngularIntegral B w‖ ≤
        (1 + ‖z‖ ^ 2)⁻¹ *
          ((1 + (‖z‖ + R)) *
            (C * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R))) := by
    intro z
    rw [hbound z, Real.norm_of_nonneg (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_closedBall fun w _ ↦ mul_nonneg (by positivity) hC))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hint_rhs : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 + (‖z‖ + R)) * C)
        (Metric.closedBall z R) volume :=
      continuousOn_const.integrableOn_compact (isCompact_closedBall z R)
    have hpt : ∀ w ∈ Metric.closedBall z R, ‖w‖ ^ γ * C ≤ (1 + (‖z‖ + R)) * C := by
      intro w hw
      have hwR : ‖w‖ ≤ ‖z‖ + R := by
        have h1 : ‖w - z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
        calc ‖w‖ = ‖(w - z) + z‖ := by abel_nf
          _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ R + ‖z‖ := by linarith
          _ = ‖z‖ + R := add_comm _ _
      have hpow : ‖w‖ ^ γ ≤ 1 + (‖z‖ + R) := by
        rcases le_total ‖w‖ 1 with hw1 | hw1
        · exact (Real.rpow_le_one (norm_nonneg _) hw1 hγ₀).trans (by linarith [norm_nonneg z, hR])
        · exact (Real.rpow_le_rpow_of_exponent_le hw1 hγ₁).trans (by rw [Real.rpow_one]; linarith)
      exact mul_le_mul_of_nonneg_right hpow hC
    calc (∫ w in Metric.closedBall z R, ‖w‖ ^ γ * C)
        ≤ ∫ w in Metric.closedBall z R, (1 + (‖z‖ + R)) * C :=
          setIntegral_mono_on
            (hcont_rhs.continuousOn.integrableOn_compact (isCompact_closedBall z R))
            hint_rhs measurableSet_closedBall hpt
      _ = (1 + (‖z‖ + R)) *
            (C * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)) := by
          rw [setIntegral_const, smul_eq_mul]
          have hpre : Metric.closedBall z R =
              (fun w ↦ w + (-z)) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
            ext w; simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
          simp only [Measure.real, hpre, measure_preimage_add_right]
          ring
  refine squeeze_zero_norm hle ?_
  let K : ℝ := C * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
  have hrew : (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2)⁻¹ * ((1 + (‖z‖ + R)) * K)) =
      fun z ↦ K * ((1 + R) * (1 + ‖z‖ ^ 2)⁻¹ + ‖z‖ * (1 + ‖z‖ ^ 2)⁻¹) := by
    ext z; ring
  rw [hrew]
  have h1 : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2)⁻¹)
      (Bornology.cobounded _) (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cobounded_atTop))
  have h2 : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ * (1 + ‖z‖ ^ 2)⁻¹)
      (Bornology.cobounded _) (nhds 0) := by
    have hinv : Tendsto (fun t : ℝ ↦ t * (1 + t ^ 2)⁻¹) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero
        ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith
    exact hinv.comp tendsto_norm_cobounded_atTop
  simpa using (tendsto_const_nhds.mul (((tendsto_const_nhds.mul h1).add h2)))

lemma quasiMeasurePreserving_prod_inner {d : ℕ} (hd : 2 ≤ d)
    (v : EuclideanSpace ℝ (Fin d)) :
    QuasiMeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        inner ℝ (v - p.1) p.2 / ‖v - p.1‖)
      (volume.prod (sphereSurfaceMeasure d)) (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      inner ℝ (v - p.1) p.2 / ‖v - p.1‖) :=
    ((continuous_inner.comp ((continuous_const.sub continuous_fst).prodMk
      continuous_snd)).measurable).div
      ((continuous_norm.comp (continuous_const.sub continuous_fst)).measurable)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hzero ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hmeas hs)]
  have hae0 : (fun vStar ↦ sphereSurfaceMeasure d (Prod.mk vStar ⁻¹'
      ((fun p ↦ inner ℝ (v - p.1) p.2 / ‖v - p.1‖) ⁻¹' s))) =ᵐ[volume] 0 := by
    filter_upwards [ae_ne_volume hd v] with vStar hv
    have hne0 : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    let e : EuclideanSpace ℝ (Fin d) := ‖v - vStar‖⁻¹ • (v - vStar)
    have he : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne0)]
    have hpre : Prod.mk vStar ⁻¹'
        ((fun p ↦ inner ℝ (v - p.1) p.2 / ‖v - p.1‖) ⁻¹' s) =
        (fun w ↦ inner ℝ e w) ⁻¹' s := by
      ext w
      have hinn : inner ℝ (v - vStar) w / ‖v - vStar‖ = inner ℝ e w := by
        simp [e, real_inner_smul_left]; ring
      simp [Set.mem_preimage, hinn]
    rw [hpre]
    have hq := (quasiMeasurePreserving_inner_sphereSurfaceMeasure hd he).absolutelyContinuous
    have hmap : Measure.map (fun w ↦ inner ℝ e w) (sphereSurfaceMeasure d) s = 0 := hq hzero
    have hmeas_e : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ inner ℝ e w) :=
      (continuous_inner.comp ((continuous_const (y := e)).prodMk continuous_id)).measurable
    rwa [Measure.map_apply hmeas_e hs] at hmap
  exact (lintegral_congr_ae hae0).trans lintegral_zero

lemma integrable_boltzmannGainInnerIntegrand_gradCutoff_iff {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ w, 0 ≤ f w)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (boltzmannGainInnerIntegrand (gradCutoffKernel γ b) f v)
        (volume.prod (sphereSurfaceMeasure d)) ↔
      Integrable (boltzmannGainInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f v)
        (volume.prod (sphereSurfaceMeasure d)) := by
  let g := boltzmannGainInnerIntegrand (gradCutoffKernel (d := d) γ b) f v
  let g_sym := boltzmannGainInnerIntegrand (gradCutoffKernel (d := d) γ (symCutoffProfile b)) f v
  let Φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ inner ℝ (v - p.1) p.2 / ‖v - p.1‖
  have hqmp := quasiMeasurePreserving_prod_inner hd v
  have hm_b := aestronglyMeasurable_of_isGradCutoffProfile hb
  have hm_post1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f (elasticPostVel v p.1 p.2)) :=
    hf_meas.comp (by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v - inner ℝ (v - p.1) p.2 • p.2) := by fun_prop
      simpa [elasticPostVel_apply] using hc.measurable)
  have hm_post2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f (elasticPostVelStar v p.1 p.2)) :=
    hf_meas.comp (by
      have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.1 + inner ℝ (v - p.1) p.2 • p.2) := by fun_prop
      simpa [elasticPostVelStar_apply] using hc.measurable)
  have hm_norm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖v - p.1‖ ^ γ) :=
    (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable.pow_const γ
  have hg_aem : AEStronglyMeasurable g (volume.prod (sphereSurfaceMeasure d)) :=
    ((hm_norm.aestronglyMeasurable.mul (hm_b.comp_quasiMeasurePreserving hqmp)).mul
      hm_post1.aestronglyMeasurable).mul hm_post2.aestronglyMeasurable
  have hmp_neg : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, -p.2))
      (volume.prod (sphereSurfaceMeasure d)) (volume.prod (sphereSurfaceMeasure d)) :=
    (MeasurePreserving.id volume).prod (measurePreserving_neg_sphereSurfaceMeasure d)
  have hpost : ∀ (u w : EuclideanSpace ℝ (Fin d)),
      elasticPostVel v u (-w) = elasticPostVel v u w ∧
        elasticPostVelStar v u (-w) = elasticPostVelStar v u w := fun u w ↦ by
    simp [elasticPostVel_apply, elasticPostVelStar_apply, inner_neg_right]
  have hae_avg : g_sym =ᵐ[volume.prod (sphereSurfaceMeasure d)]
      fun p ↦ (g p + g (p.1, -p.2)) / 2 := by
    filter_upwards [hqmp.ae (symCutoffProfile_ae_eq hb)] with p hp
    have h1 := hpost p.1 p.2
    simp only [g, g_sym, boltzmannGainInnerIntegrand_apply, gradCutoffKernel_apply]
    change ‖v - p.1‖ ^ γ * symCutoffProfile b (Φ p) * f (elasticPostVel v p.1 p.2) *
        f (elasticPostVelStar v p.1 p.2) = _
    rw [hp, show inner ℝ (v - p.1) (-p.2) / ‖v - p.1‖ = -Φ p by
      simp [Φ, inner_neg_right, neg_div], h1.1, h1.2]
    ring
  have hle_ae : ∀ᵐ p ∂volume.prod (sphereSurfaceMeasure d), g p ≤ 2 * g_sym p := by
    filter_upwards [hqmp.ae (le_two_mul_symCutoffProfile_ae hb)] with p hp
    simp only [g, g_sym, boltzmannGainInnerIntegrand_apply, gradCutoffKernel_apply]
    have h1 : 0 ≤ ‖v - p.1‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
    have h2 : 0 ≤ f (elasticPostVel v p.1 p.2) * f (elasticPostVelStar v p.1 p.2) :=
      mul_nonneg (hf_nn _) (hf_nn _)
    calc ‖v - p.1‖ ^ γ * b (Φ p) * f (elasticPostVel v p.1 p.2) * f (elasticPostVelStar v p.1 p.2)
        = (‖v - p.1‖ ^ γ * (f (elasticPostVel v p.1 p.2) *
            f (elasticPostVelStar v p.1 p.2))) * b (Φ p) := by ring
      _ ≤ (‖v - p.1‖ ^ γ * (f (elasticPostVel v p.1 p.2) *
            f (elasticPostVelStar v p.1 p.2))) * (2 * symCutoffProfile b (Φ p)) :=
          mul_le_mul_of_nonneg_left hp (mul_nonneg h1 h2)
      _ = 2 * (‖v - p.1‖ ^ γ * symCutoffProfile b (Φ p) * f (elasticPostVel v p.1 p.2) *
            f (elasticPostVelStar v p.1 p.2)) := by ring
  have hnn_ae : ∀ᵐ p ∂volume.prod (sphereSurfaceMeasure d), 0 ≤ g p := by
    filter_upwards [hqmp.ae (hb.2.mono fun _ h ↦ h.le)] with p hp
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) γ) hp) (hf_nn _))
      (hf_nn _)
  constructor
  · intro hg_int
    have hneg_int : Integrable (fun p ↦ g (p.1, -p.2)) (volume.prod (sphereSurfaceMeasure d)) :=
      hmp_neg.integrable_comp_of_integrable hg_int
    exact (((hg_int.add hneg_int).div_const 2).congr hae_avg.symm)
  · intro hsym_int
    refine (hsym_int.const_mul 2).mono' hg_aem ?_
    filter_upwards [hle_ae, hnn_ae] with p hle hnn
    rw [Real.norm_of_nonneg hnn]
    exact hle

private lemma integral_sphere_cutoff_mul_even {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ w, 0 ≤ φ w)
    (hφ_even : ∀ w, φ (-w) = φ w) :
    (∫ w, b (inner ℝ e w) * φ w ∂sphereSurfaceMeasure d) =
      ∫ w, symCutoffProfile b (inner ℝ e w) * φ w ∂sphereSurfaceMeasure d := by
  have hqmp := quasiMeasurePreserving_inner_sphereSurfaceMeasure hd he
  have hm_b := aestronglyMeasurable_of_isGradCutoffProfile hb
  have hg_aem : AEStronglyMeasurable (fun w ↦ b (inner ℝ e w) * φ w) (sphereSurfaceMeasure d) :=
    (hm_b.comp_quasiMeasurePreserving hqmp).mul hφ_meas.aestronglyMeasurable
  have hmp_neg := measurePreserving_neg_sphereSurfaceMeasure d
  have hae_avg : (fun w ↦ symCutoffProfile b (inner ℝ e w) * φ w) =ᵐ[sphereSurfaceMeasure d]
      fun w ↦ (b (inner ℝ e w) * φ w + b (inner ℝ e (-w)) * φ (-w)) / 2 := by
    filter_upwards [hqmp.ae (symCutoffProfile_ae_eq hb)] with w hw
    rw [hw, inner_neg_right, hφ_even w]
    ring
  by_cases hint : Integrable (fun w ↦ symCutoffProfile b (inner ℝ e w) * φ w)
      (sphereSurfaceMeasure d)
  · have hg_int : Integrable (fun w ↦ b (inner ℝ e w) * φ w) (sphereSurfaceMeasure d) := by
      refine (hint.const_mul 2).mono' hg_aem ?_
      filter_upwards [hqmp.ae (le_two_mul_symCutoffProfile_ae hb),
        hqmp.ae (hb.2.mono fun _ h ↦ h.le)] with w hle hnn
      rw [Real.norm_of_nonneg (mul_nonneg hnn (hφ_nn w))]
      calc b (inner ℝ e w) * φ w ≤ (2 * symCutoffProfile b (inner ℝ e w)) * φ w :=
            mul_le_mul_of_nonneg_right hle (hφ_nn w)
        _ = 2 * (symCutoffProfile b (inner ℝ e w) * φ w) := by ring
    have hneg_int : Integrable (fun w ↦ b (inner ℝ e (-w)) * φ (-w)) (sphereSurfaceMeasure d) :=
      hmp_neg.integrable_comp_of_integrable hg_int
    have hneg_eq : (∫ w, b (inner ℝ e (-w)) * φ (-w) ∂sphereSurfaceMeasure d) =
        ∫ w, b (inner ℝ e w) * φ w ∂sphereSurfaceMeasure d :=
      hmp_neg.integral_comp (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
        (fun w ↦ b (inner ℝ e w) * φ w)
    rw [integral_congr_ae hae_avg]
    have hsplit : (∫ w, (b (inner ℝ e w) * φ w + b (inner ℝ e (-w)) * φ (-w)) / 2
          ∂sphereSurfaceMeasure d) =
        ((∫ w, b (inner ℝ e w) * φ w ∂sphereSurfaceMeasure d) +
          ∫ w, b (inner ℝ e (-w)) * φ (-w) ∂sphereSurfaceMeasure d) / 2 := by
      simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
      rw [integral_const_mul, integral_add hg_int hneg_int]
    rw [hsplit, hneg_eq]
    ring
  · have hg_nint : ¬ Integrable (fun w ↦ b (inner ℝ e w) * φ w) (sphereSurfaceMeasure d) := by
      intro hg_int
      have hneg_int : Integrable (fun w ↦ b (inner ℝ e (-w)) * φ (-w)) (sphereSurfaceMeasure d) :=
        hmp_neg.integrable_comp_of_integrable hg_int
      exact hint (((hg_int.add hneg_int).div_const 2).congr hae_avg.symm)
    rw [integral_undef hg_nint, integral_undef hint]

lemma boltzmannGainOp_gradCutoff_eq_sym {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ w, 0 ≤ f w)
    (v : EuclideanSpace ℝ (Fin d)) :
    boltzmannGainOp (gradCutoffKernel γ b) f v =
      boltzmannGainOp (gradCutoffKernel γ (symCutoffProfile b)) f v := by
  simp only [boltzmannGainOp_apply, gradCutoffKernel_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_volume hd v] with vStar hv
  have hne0 : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  let e : EuclideanSpace ℝ (Fin d) := ‖v - vStar‖⁻¹ • (v - vStar)
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne0)]
  let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun w ↦ ‖v - vStar‖ ^ γ * (f (elasticPostVel v vStar w) * f (elasticPostVelStar v vStar w))
  have hφ_meas : Measurable φ := by
    have hc1 : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ elasticPostVel v vStar w) := by
      simp only [elasticPostVel_apply]; fun_prop
    have hc2 : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ elasticPostVelStar v vStar w) := by
      simp only [elasticPostVelStar_apply]; fun_prop
    exact measurable_const.mul ((hf_meas.comp hc1.measurable).mul (hf_meas.comp hc2.measurable))
  have hφ_nn : ∀ w, 0 ≤ φ w := fun w ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) γ) (mul_nonneg (hf_nn _) (hf_nn _))
  have hφ_even : ∀ w, φ (-w) = φ w := fun w ↦ by
    simp [φ, elasticPostVel_apply, elasticPostVelStar_apply, inner_neg_right]
  have h1 : (fun w ↦ ‖v - vStar‖ ^ γ * b (inner ℝ (v - vStar) w / ‖v - vStar‖) *
        f (elasticPostVel v vStar w) * f (elasticPostVelStar v vStar w)) =
      fun w ↦ b (inner ℝ e w) * φ w := by
    ext w
    have hinn : inner ℝ (v - vStar) w / ‖v - vStar‖ = inner ℝ e w := by
      simp [e, real_inner_smul_left]; ring
    simp only [φ, hinn]; ring
  have h2 : (fun w ↦ ‖v - vStar‖ ^ γ * symCutoffProfile b (inner ℝ (v - vStar) w / ‖v - vStar‖) *
        f (elasticPostVel v vStar w) * f (elasticPostVelStar v vStar w)) =
      fun w ↦ symCutoffProfile b (inner ℝ e w) * φ w := by
    ext w
    have hinn : inner ℝ (v - vStar) w / ‖v - vStar‖ = inner ℝ e w := by
      simp [e, real_inner_smul_left]; ring
    simp only [φ, hinn]; ring
  rw [h1, h2]
  exact integral_sphere_cutoff_mul_even hd hb he hφ_meas hφ_nn hφ_even

lemma integrable_boltzmannLossInnerIntegrand_gradCutoff_iff {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (boltzmannLossInnerIntegrand (gradCutoffKernel γ b) f v) volume ↔
      Integrable (boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b)) f v)
        volume := by
  refine integrable_congr ?_
  filter_upwards [ae_ne_volume hd v] with vStar hv
  simp only [boltzmannLossInnerIntegrand_apply]
  rw [boltzmannAngularIntegral_gradCutoffKernel_eq_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))]

lemma boltzmannLossOp_gradCutoff_eq_sym {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    boltzmannLossOp (gradCutoffKernel γ b) f v =
      boltzmannLossOp (gradCutoffKernel γ (symCutoffProfile b)) f v := by
  simp only [boltzmannLossOp_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_volume hd v] with vStar hv
  rw [boltzmannAngularIntegral_gradCutoffKernel_eq_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))]

lemma boltzmannCollisionOp_gradCutoff_eq_sym {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ w, 0 ≤ f w)
    (v : EuclideanSpace ℝ (Fin d)) :
    boltzmannCollisionOp (gradCutoffKernel γ b) f v =
      boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b)) f v := by
  simp only [boltzmannCollisionOp_apply]
  rw [boltzmannGainOp_gradCutoff_eq_sym hd hb hf_meas hf_nn v,
    boltzmannLossOp_gradCutoff_eq_sym hd hb f v]

theorem isPeriodicBoltzmannSolution_gradCutoff_iff_sym {d N : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsPeriodicBoltzmannSolution N (gradCutoffKernel γ b) h ↔
      IsPeriodicBoltzmannSolution N (gradCutoffKernel γ (symCutoffProfile b)) h := by
  have hcont : ∀ t ≥ 0, (∀ t ≥ 0, ∀ x₀, ContDiff ℝ N
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        h t (x₀ + toUnitAddTorus p.1) p.2)) →
      ∀ x, Measurable (maxwellianPerturbation (h t) x) := by
    intro t ht hcd x
    have hcd_v : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ h t x v) := by
      have hc : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
          h t (x + toUnitAddTorus 0) v) :=
        (hcd t ht x).continuous.comp
          ((continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))).prodMk continuous_id)
      simpa using hc
    exact ((contDiff_standardMaxwellian d).continuous.add
      ((contDiff_sqrt_standardMaxwellian d).continuous.mul hcd_v)).measurable
  constructor <;> intro ⟨h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · intro t ht x v
    exact ⟨(integrable_boltzmannGainInnerIntegrand_gradCutoff_iff hd hb (hcont t ht h4 x)
        (h1 t ht x) v).mp (h5 t ht x v).1,
      (integrable_boltzmannLossInnerIntegrand_gradCutoff_iff hd hb _ v).mp (h5 t ht x v).2⟩
  · intro t ht x v
    rw [← boltzmannCollisionOp_gradCutoff_eq_sym hd hb (hcont t ht h4 x) (h1 t ht x) v]
    exact h6 t ht x v
  · intro t ht x v
    exact ⟨(integrable_boltzmannGainInnerIntegrand_gradCutoff_iff hd hb (hcont t ht h4 x)
        (h1 t ht x) v).mpr (h5 t ht x v).1,
      (integrable_boltzmannLossInnerIntegrand_gradCutoff_iff hd hb _ v).mpr (h5 t ht x v).2⟩
  · intro t ht x v
    rw [boltzmannCollisionOp_gradCutoff_eq_sym hd hb (hcont t ht h4 x) (h1 t ht x) v]
    exact h6 t ht x v

end SymmetrizedCutoffAndEquiv

end MeasureTheory
