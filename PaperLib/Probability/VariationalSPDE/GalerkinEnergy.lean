module

public import PaperLib.Probability.VariationalSPDE.GalerkinMollify
public import PaperLib.Probability.VariationalSPDE.CylindricalStop

/-!
# Uniform Energy Bounds and Stopped Uniqueness for Cut-Off Galerkin SDEs

Establishes uniform-in-`(m, M)` energy, `L^p(V)`, Hilbert–Schmidt diffusion, and `S^2` maximal
bounds together with stopped pathwise uniqueness for radially cut-off mollified Galerkin SDE
solutions on `galerkinHilbert ι d n`.

## Main declarations

* `ProbabilityTheory.galerkinTruncated_apriori_bounds`
* `ProbabilityTheory.galerkinTruncated_stopped_eq`
* `ProbabilityTheory.regMoll_continuous_and_progressive`
* `ProbabilityTheory.ae_forall_eq_zero_of_integral_norm_sq_eq_zero`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology ProbabilityTheory

namespace ProbabilityTheory

section GalerkinEnergyHelpers

private lemma sSup_norm_image_Iic_nonneg {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (f : ℝ≥0 → E) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖f t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem stronglyMeasurable_eval_of_progressive {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {f : ℝ≥0 → Ω → E} (hf : IsStronglyProgressiveOn ℱ T f) (ω : Ω) :
    AEStronglyMeasurable (fun s : ℝ ↦ f s.toNNReal ω) (volume.restrict (Icc (0 : ℝ) T)) := by
  let φ : ℝ → Iic T × Ω := fun s ↦ (⟨min s.toNNReal T, min_le_right _ _⟩, ω)
  have hφ : @Measurable ℝ (Iic T × Ω) inferInstance
      (Subtype.instMeasurableSpace.prod (ℱ T)) φ :=
    ((continuous_real_toNNReal.measurable.min measurable_const).subtype_mk).prodMk
      measurable_const
  have hsm : StronglyMeasurable (fun s : ℝ ↦ f (min s.toNNReal T) ω) :=
    (hf T le_rfl).comp_measurable hφ
  refine hsm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]

private lemma setIntegral_Icc_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ s in Icc (0 : ℝ) (0 : ℝ), g s = 0 := by
  rw [Icc_self, Measure.restrict_eq_zero.mpr Real.volume_singleton, integral_zero_measure]

private lemma setIntegral_Icc_const (T : ℝ≥0) (c : ℝ) :
    ∫ _ in Icc (0 : ℝ) (T : ℝ), c = (T : ℝ) * c := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]

private lemma hasContinuousSupMoment_norm_sq_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {X : ℝ≥0 → Ω → E} (hX : HasContinuousSupMoment ℱ P T 2 X) :
    IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖X r ω‖ ^ 2) ∧
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) ∧
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) P := by
  have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ‖X r ω‖ ^ 2) :=
    fun r hr ↦ (hX.isStronglyProgressiveOn r hr).norm.pow 2
  have hae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖X s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦ (((hX.continuousOn_path ω).comp
      continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).norm.pow 2
      ).integrableOn_Icc
  have hint : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) P := by
    have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (hX.memLp_sSup_norm.integrable_sq.const_mul (T : ℝ)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hae] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    calc ∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2
        ≤ ∫ _ in Icc (0 : ℝ) T, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 :=
          setIntegral_mono_on hω (integrableOn_const measure_Icc_lt_top.ne)
            measurableSet_Icc fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
              (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
                (hX.continuousOn_path ω)) 2
      _ = (T : ℝ) * (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 := setIntegral_Icc_const T _
  exact ⟨hprog, hae, hint⟩

theorem ae_forall_eq_zero_of_integral_norm_sq_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {Y : ℝ≥0 → Ω → E} (hY : HasContinuousSupMoment ℱ P T 2 Y)
    (h0 : ∀ t ≤ T, ∫ ω, ‖Y t ω‖ ^ 2 ∂P = 0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, Y t ω = 0 := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Iic T)
  let _ : Countable D := hD_cnt.to_subtype
  have hD : ∀ᵐ ω ∂P, ∀ q : D, Y q.1.1 ω = 0 := by
    refine ae_all_iff.mpr fun q ↦ ?_
    have hint : Integrable (fun ω ↦ ‖Y q.1.1 ω‖ ^ 2) P :=
      (hY.memLp_eval q.1.2).norm.integrable_sq
    have hnn : 0 ≤ᵐ[P] fun ω ↦ ‖Y q.1.1 ω‖ ^ 2 := Eventually.of_forall fun _ ↦ sq_nonneg _
    exact ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp (h0 q.1.1 q.1.2)).mono fun ω hω ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  refine hD.mono fun ω hDω t ht ↦ ?_
  have hcont : Continuous (fun q : Iic T ↦ Y q.1 ω) :=
    continuousOn_iff_continuous_domRestrict.mp (hY.continuousOn_path ω)
  have heq := hcont.ext_on hD_dense continuous_const fun q hq ↦ hDω ⟨q, hq⟩
  exact congrFun heq ⟨t, ht⟩

private lemma setIntegral_Icc_min_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {t τ : ℝ≥0} :
    ∫ s in Icc (0 : ℝ) (min t τ : ℝ≥0), g s =
      ∫ s in Icc (0 : ℝ) t, (if s.toNNReal ≤ τ then g s else 0) := by
  have hsub : Icc (0 : ℝ) (min t τ : ℝ≥0) ⊆ Icc (0 : ℝ) t :=
    Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_left t τ))
  have hcongr : ∀ s ∈ Icc (0 : ℝ) t,
      (if s.toNNReal ≤ τ then g s else 0) =
        (Icc (0 : ℝ) (min t τ : ℝ≥0)).indicator g s := by
    intro s hs
    have hiff : s.toNNReal ≤ τ ↔ s ∈ Icc (0 : ℝ) (min t τ : ℝ≥0) := by
      constructor
      · intro hle
        refine ⟨hs.1, ?_⟩
        rw [NNReal.coe_min]
        exact le_min hs.2 ((Real.coe_toNNReal s hs.1) ▸ NNReal.coe_le_coe.mpr hle)
      · intro hm
        exact Real.toNNReal_le_iff_le_coe.mpr
          (hm.2.trans (NNReal.coe_le_coe.mpr (min_le_right t τ)))
    by_cases h : s.toNNReal ≤ τ
    · simp only [h, ↓reduceIte, Set.indicator_of_mem (hiff.mp h)]
    · simp only [h, ↓reduceIte, Set.indicator_of_notMem (mt hiff.mpr h)]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr,
    setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]

private lemma rpow_le_one_add_sq_of_le_two {p r : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hr : 0 ≤ r) :
    r ^ p ≤ 1 + r ^ 2 := by
  rcases le_total r 1 with h1 | h1
  · have hle := Real.rpow_le_rpow hr h1 (show (0 : ℝ) ≤ p by linarith)
    rw [Real.one_rpow] at hle
    linarith [sq_nonneg r]
  · have hle := Real.rpow_le_rpow_of_exponent_le h1 hp2
    rw [Real.rpow_two] at hle
    linarith

theorem self_le_one_add_rpow {q r : ℝ} (hq : 1 < q) (hr : 0 ≤ r) :
    r ≤ 1 + r ^ q := by
  rcases le_total r 1 with h1 | h1
  · linarith [Real.rpow_nonneg hr q]
  · have hle := Real.rpow_le_rpow_of_exponent_le h1 hq.le
    rw [Real.rpow_one] at hle
    linarith

theorem abs_inner_le_rpow_add_lift_rpow {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (hι_inj : Function.Injective ι)
    (d : ℕ → V) (n : ℕ) {p : ℝ} (hp : 1 < p) (b x : galerkinHilbert ι d n) :
    |⟪b, x⟫_ℝ| ≤ ‖b‖ ^ (p / (p - 1)) + ‖ι‖ ^ p * ‖galerkinLift ι hι_inj d n x‖ ^ p := by
  let q : ℝ := p / (p - 1)
  have hq : 1 < q := by dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp, by
    have h0 : p ≠ 0 := by linarith
    have h1 : p - 1 ≠ 0 := by linarith
    dsimp only [q]; field_simp [h0, h1]; ring⟩
  have hcs : |⟪b, x⟫_ℝ| ≤ ‖b‖ * (‖ι‖ * ‖galerkinLift ι hι_inj d n x‖) :=
    (abs_real_inner_le_norm b x).trans (mul_le_mul_of_nonneg_left
      (norm_le_mul_norm_galerkinLift ι hι_inj d n x) (norm_nonneg b))
  have hy := Real.young_inequality_of_nonneg (norm_nonneg b)
    (mul_nonneg (norm_nonneg ι) (norm_nonneg (galerkinLift ι hι_inj d n x))) hpq.symm
  have h1 : ‖b‖ ^ q / q ≤ ‖b‖ ^ q := div_le_self (Real.rpow_nonneg (norm_nonneg b) q) hq.le
  have h2 : (‖ι‖ * ‖galerkinLift ι hι_inj d n x‖) ^ p / p ≤
      ‖ι‖ ^ p * ‖galerkinLift ι hι_inj d n x‖ ^ p := by
    rw [Real.mul_rpow (norm_nonneg ι) (norm_nonneg _)]
    exact div_le_self (mul_nonneg (Real.rpow_nonneg (norm_nonneg ι) p)
      (Real.rpow_nonneg (norm_nonneg _) p)) hp.le
  linarith

private lemma integrable_prod_prog_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ} (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_nn : ∀ t ≤ T, ∀ ω, 0 ≤ g t ω)
    (hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) T))
    (hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, g s.toNNReal ω) P) :
    Integrable (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2)
      (P.prod (volume.restrict (Icc (0 : ℝ) T))) := by
  have hsm : StronglyMeasurable
      (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2) :=
    hg_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  rw [integrable_prod_iff hsm.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [hg_ae] with ω hω
    exact hω.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
      (Set.indicator_of_mem hs (fun r : ℝ ↦ g r.toNNReal ω)).symm)
  · have hmeas : AEStronglyMeasurable
        (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          ‖(Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal ω) s‖) P :=
      hsm.norm.aestronglyMeasurable.integral_prod_right'
    refine hg_int.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    have heq : (∫ s in Icc (0 : ℝ) T,
        ‖(Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal ω) s‖) =
        ∫ s in Icc (0 : ℝ) T, g s.toNNReal ω :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [Set.indicator_of_mem hs, Real.norm_of_nonneg
          (hg_nn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]
    rw [heq, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s hs ↦
      hg_nn s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)]

private lemma integral_setIntegral_swap_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P]
    {T : ℝ≥0} {g : ℝ≥0 → Ω → ℝ} (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_nn : ∀ t ≤ T, ∀ ω, 0 ≤ g t ω)
    (hg_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) T))
    (hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, g s.toNNReal ω) P) :
    (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), Integrable (fun ω ↦ g s.toNNReal ω) P) ∧
    IntegrableOn (fun s : ℝ ↦ ∫ ω, g s.toNNReal ω ∂P) (Icc (0 : ℝ) T) ∧
    (∫ ω, (∫ s in Icc (0 : ℝ) T, g s.toNNReal ω) ∂P) =
      ∫ s in Icc (0 : ℝ) T, (∫ ω, g s.toNNReal ω ∂P) := by
  have hprod := integrable_prod_prog_nonneg hg_prog hg_nn hg_ae hg_int
  have hsm : StronglyMeasurable
      (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2) :=
    hg_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
  have hae_s : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      Integrable (fun ω ↦ g s.toNNReal ω) P := by
    have h1 := (integrable_prod_iff' hsm.aestronglyMeasurable).mp hprod |>.1
    filter_upwards [ae_restrict_mem measurableSet_Icc, h1] with s hs hs_int
    exact hs_int.congr (Eventually.of_forall fun ω ↦ Set.indicator_of_mem hs _)
  have hint_s : IntegrableOn (fun s : ℝ ↦ ∫ ω, g s.toNNReal ω ∂P) (Icc (0 : ℝ) T) :=
    hprod.integral_prod_right.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
      integral_congr_ae (Eventually.of_forall fun ω ↦ Set.indicator_of_mem hs _))
  have hswap := integral_integral_swap (f := fun ω s ↦
    (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s) hprod
  have hlhs : (∫ ω, (∫ s in Icc (0 : ℝ) T,
      (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s) ∂P) =
      ∫ ω, (∫ s in Icc (0 : ℝ) T, g s.toNNReal ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ Set.indicator_of_mem hs _)
  have hrhs : (∫ s in Icc (0 : ℝ) T,
      (∫ ω, (Icc (0 : ℝ) T).indicator (fun r ↦ g r.toNNReal ω) s ∂P)) =
      ∫ s in Icc (0 : ℝ) T, (∫ ω, g s.toNNReal ω ∂P) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ Set.indicator_of_mem hs _)
  exact ⟨hae_s, hint_s, hlhs.symm.trans (hswap.trans hrhs)⟩

private lemma ae_integrableOn_of_progressive_bounded {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {C0 : ℝ}
    {b : ℝ≥0 → Ω → E} (hb_prog : IsStronglyProgressiveOn ℱ T b)
    (hb_bd : ∀ s ≤ T, ∀ ω, ‖b s ω‖ ≤ C0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ b s.toNNReal ω) (Icc (0 : ℝ) T) :=
  Eventually.of_forall fun ω ↦
    (integrableOn_const (C := C0) measure_Icc_lt_top.ne).mono'
      (stronglyMeasurable_eval_of_progressive hb_prog ω)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        hb_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)

private lemma integrableOn_inner_bounded {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {C0 : ℝ} (hC0 : 0 ≤ C0)
    {X b : ℝ≥0 → Ω → E} (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hb_prog : IsStronglyProgressiveOn ℱ T b) (hb_bd : ∀ s ≤ T, ∀ ω, ‖b s ω‖ ≤ C0) (ω : Ω) :
    IntegrableOn (fun s : ℝ ↦ ⟪b s.toNNReal ω, X s.toNNReal ω⟫_ℝ) (Icc (0 : ℝ) T) :=
  (integrableOn_const (C := C0 * sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T))
    measure_Icc_lt_top.ne).mono'
    (stronglyMeasurable_eval_of_progressive (f := fun r ω ↦ ⟪b r ω, X r ω⟫_ℝ)
      (fun r hr ↦ (hb_prog r hr).inner (hX.isStronglyProgressiveOn r hr)) ω)
    ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
      have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb_bd s.toNNReal hsT ω)
        (norm_le_sSup_image_Iic hsT (hX.continuousOn_path ω)) (norm_nonneg _) hC0))

private lemma integrable_eval_inner_bounded {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {C0 : ℝ}
    {X b : ℝ≥0 → Ω → E} (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hb_prog : IsStronglyProgressiveOn ℱ T b) (hb_bd : ∀ s ≤ T, ∀ ω, ‖b s ω‖ ≤ C0)
    {r : ℝ} (hrT : r.toNNReal ≤ T) :
    Integrable (fun ω ↦ 2 * ⟪b r.toNNReal ω, X r.toNNReal ω⟫_ℝ) P := by
  have hbm : StronglyMeasurable[ℱ r.toNNReal] (fun ω ↦ b r.toNNReal ω) :=
    (hb_prog r.toNNReal hrT).comp_measurable
      ((measurable_const (a := (⟨r.toNNReal, le_rfl⟩ : Iic r.toNNReal))).prodMk measurable_id)
  have hsm : StronglyMeasurable (fun ω ↦ 2 * ⟪b r.toNNReal ω, X r.toNNReal ω⟫_ℝ) :=
    ((hbm.inner (hX.stronglyAdapted hrT)).mono (ℱ.le r.toNNReal)).const_mul (2 : ℝ)
  refine (((hX.memLp_eval hrT).norm.integrable one_le_two).const_mul (2 * C0)).mono'
    hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h1 := (abs_real_inner_le_norm (b r.toNNReal ω) (X r.toNNReal ω)).trans
    (mul_le_mul_of_nonneg_right (hb_bd r.toNNReal hrT ω) (norm_nonneg _))
  linarith

private lemma integrable_integral_abs_inner_bounded {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {C0 : ℝ}
    (hC0 : 0 ≤ C0) {X b : ℝ≥0 → Ω → E} (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hb_prog : IsStronglyProgressiveOn ℱ T b) (hb_bd : ∀ s ≤ T, ∀ ω, ‖b s ω‖ ≤ C0) :
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |⟪b s.toNNReal ω, X s.toNNReal ω⟫_ℝ|) P := by
  have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ |⟪b r ω, X r ω⟫_ℝ|) :=
    fun r hr ↦ continuous_abs.comp_stronglyMeasurable
      ((hb_prog r hr).inner (hX.isStronglyProgressiveOn r hr))
  have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
  refine ((hX.memLp_sSup_norm.integrable one_le_two).const_mul ((T : ℝ) * C0)).mono'
    hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
  have hi := (integrableOn_inner_bounded hC0 hX hb_prog hb_bd ω).abs
  calc ∫ s in Icc (0 : ℝ) T, |⟪b s.toNNReal ω, X s.toNNReal ω⟫_ℝ|
      ≤ ∫ _ in Icc (0 : ℝ) T, C0 * sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) :=
        setIntegral_mono_on hi (integrableOn_const measure_Icc_lt_top.ne)
          measurableSet_Icc fun s hs ↦ by
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hb_bd s.toNNReal hsT ω)
            (norm_le_sSup_image_Iic hsT (hX.continuousOn_path ω)) (norm_nonneg _) hC0)
    _ = (T : ℝ) * C0 * sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) := by
        rw [setIntegral_Icc_const]; ring

end GalerkinEnergyHelpers

section GalerkinEnergy

variable {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [TopologicalSpace.SeparableSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Carathéodory regularity of the untruncated mollified coefficients `(b̂_m, σ̂_m)` on `H_n`:
strongly progressive in `(t, ω)` for fixed `x`, and continuous in `x` for fixed `(t, ω)`. -/
theorem regMoll_continuous_and_progressive
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n m : ℕ) :
    (∀ x : galerkinHilbert ι d n,
      IsStronglyProgressiveOn ℱ T
        (fun t ω ↦ regMollDrift ι hadm.injective_embed d n A p θ f m t ω x) ∧
      IsStronglyProgressiveOn ℱ T
        (fun t ω ↦ regMollDiff e ι hadm.injective_embed d n B f m t ω x)) ∧
    (∀ t ≤ T, ∀ ω,
      Continuous (regMollDrift ι hadm.injective_embed d n A p θ f m t ω) ∧
      Continuous (regMollDiff e ι hadm.injective_embed d n B f m t ω)) := by
  constructor
  · intro x
    obtain ⟨_, _, _, _, hprog, _, _⟩ :=
      regCut_lipschitz_bounded_progressive hadm e d n m (M := ‖x‖) (norm_nonneg x)
    have hEq := fun t ω ↦
      regCut_eq_regMoll_of_norm_le e ι hadm.injective_embed d n A B p θ f m t ω (le_refl ‖x‖)
    exact ⟨by simpa only [funext fun t ↦ funext fun ω ↦ (hEq t ω).1] using (hprog x).1,
      by simpa only [funext fun t ↦ funext fun ω ↦ (hEq t ω).2] using (hprog x).2⟩
  · intro t ht ω
    rw [continuous_iff_continuousAt, continuous_iff_continuousAt]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨_, L, _, hL, _, _, hlip⟩ :=
        regCut_lipschitz_bounded_progressive hadm e d n m (M := ‖x‖ + 1) (by positivity)
      have hcut_cont :
          Continuous (regCutDrift ι hadm.injective_embed d n A p θ f m (‖x‖ + 1) t ω) :=
        (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ by
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
          exact (hlip t ht ω u v).1).continuous
      refine hcut_cont.continuousAt.congr ?_
      filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      have hyn : ‖y‖ ≤ ‖x‖ + 1 := by
        have hd : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - x) x
        linarith
      exact (regCut_eq_regMoll_of_norm_le e ι hadm.injective_embed d n A B p θ f m t ω hyn).1
    · obtain ⟨_, L, _, hL, _, hbd, hlip⟩ :=
        regCut_lipschitz_bounded_progressive hadm e d n m (M := ‖x‖ + 1) (by positivity)
      have hcut_cont :
          Continuous (regCutDiff e ι hadm.injective_embed d n B f m (‖x‖ + 1) t ω) :=
        (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖regCutDiff e ι hadm.injective_embed d n B f m (‖x‖ + 1) t ω u -
                regCutDiff e ι hadm.injective_embed d n B f m (‖x‖ + 1) t ω v‖
              ≤ (regCutDiff e ι hadm.injective_embed d n B f m (‖x‖ + 1) t ω u -
                regCutDiff e ι hadm.injective_embed d n B f m (‖x‖ + 1) t ω
                  v).hilbertSchmidtNorm :=
                (regCutDiff e ι hadm.injective_embed d n B f m (‖x‖ + 1) t ω u -
                  regCutDiff e ι hadm.injective_embed d n B f m (‖x‖ + 1) t ω
                    v).norm_le_hilbertSchmidtNorm e
                  (((hbd t ht ω u).1.sub (hbd t ht ω v).1).hilbertSchmidtEnergy_ne_top e)
            _ ≤ L * ‖u - v‖ := (hlip t ht ω u v).2
            _ = (Real.toNNReal L : ℝ) * ‖u - v‖ := by rw [Real.coe_toNNReal L hL]).continuous
      refine hcut_cont.continuousAt.congr ?_
      filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      have hyn : ‖y‖ ≤ ‖x‖ + 1 := by
        have hd : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
        have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - x) x
        linarith
      exact (regCut_eq_regMoll_of_norm_le e ι hadm.injective_embed d n A B p θ f m t ω hyn).2

omit [CompleteSpace H] in
private lemma galerkinTruncated_CE_bound
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n m : ℕ) {M C0 Crem : ℝ}
    (hC0 : 0 ≤ C0) (hCrem : 0 ≤ Crem)
    (hcoer : ∀ s ≤ T, ∀ ω, ∀ x : galerkinHilbert ι d n,
      2 * ⟪regCutDrift ι hadm.injective_embed d n A p θ f m M s ω x, x⟫_ℝ +
        (regCutDiff e ι hadm.injective_embed d n B f m M s ω x).hilbertSchmidtNorm ^ 2 +
        radialCutoff M ‖x‖ *
          (if 2 < p then (θ / (2 * 2 ^ p)) *
            ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p else 0) ≤
        2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f s ω + Crem)
    {ξ : Ω → galerkinHilbert ι d n} {X I : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ regCutDiff e ι hadm.injective_embed d n B f m M s ω (X s ω)) I)
    (hb_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)))
    (hb_bd : ∀ s ≤ T, ∀ ω,
      ‖regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)‖ ≤ C0)
    (hX0_ae : ∀ᵐ ω ∂P, X 0 ω = ξ ω)
    (hrep0 : ∀ᵐ ω ∂P, ∀ r ≤ T, X r ω = X 0 ω + (∫ s in Icc (0 : ℝ) r,
      regCutDrift ι hadm.injective_embed d n A p θ f m M s.toNNReal ω (X s.toNNReal ω)) + I r ω) :
    ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ Real.exp (2 * K * (T : ℝ)) *
      ((∫ ω, ‖ξ ω‖ ^ 2 ∂P) + (1 + θ / 2) * (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) +
        (T : ℝ) * Crem) := by
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let bX : ℝ≥0 → Ω → Hn := fun s ω ↦
    regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)
  let σX : ℝ≥0 → Ω → (U →L[ℝ] Hn) := fun s ω ↦
    regCutDiff e ι hadm.injective_embed d n B f m M s ω (X s ω)
  have hθ := hadm.coercivityConst_pos
  have hK := hadm.monotonicityConst_nonneg
  have hEξ_nn : 0 ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hEf_nn : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P :=
    integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc fun s hs ↦
      hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  obtain ⟨hf_ae_s, hf_int_s, hf_swap⟩ := integral_setIntegral_swap_nonneg
    hadm.isStronglyProgressiveOn_forcing (fun t ht ω ↦ hadm.forcing_nonneg ht ω)
    hadm.ae_integrableOn_forcing hadm.integrable_integral_forcing
  have hbX_ae := ae_integrableOn_of_progressive_bounded (P := P) hb_prog hb_bd
  have hbX_inner_int := integrable_integral_abs_inner_bounded hC0 hX hb_prog hb_bd
  have hEX0 : ∫ ω, ‖X 0 ω‖ ^ 2 ∂P = ∫ ω, ‖ξ ω‖ ^ 2 ∂P :=
    integral_congr_ae (hX0_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  obtain ⟨hX_sq_prog, hX_sq_ae, hX_sq_int⟩ := hasContinuousSupMoment_norm_sq_integrable hX
  obtain ⟨_, hX_sq_int_s, _⟩ := integral_setIntegral_swap_nonneg hX_sq_prog
    (fun _ _ _ ↦ sq_nonneg _) hX_sq_ae hX_sq_int
  have hrate_int_s : IntegrableOn (fun r : ℝ ↦
      (∫ ω, (2 * ⟪bX r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
        (σX r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
      2 * K * (∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P)) (Icc (0 : ℝ) T) := by
    let g : ℝ≥0 → Ω → ℝ := fun r ω ↦
      2 * ⟪bX r ω, X r ω⟫_ℝ + (σX r ω).hilbertSchmidtNorm ^ 2
    have hg_prog : IsStronglyProgressiveOn ℱ T g := fun r hr ↦
      ((hb_prog r hr).inner (hX.isStronglyProgressiveOn r hr)).const_mul (2 : ℝ) |>.add
        (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
          (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) r hr)
    have hsm : StronglyMeasurable
        (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2) :=
      hg_prog.stronglyMeasurable_indicator_Icc.comp_measurable measurable_swap
    have hg_prod : Integrable
        (fun q : Ω × ℝ ↦ (Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal q.1) q.2)
        (P.prod (volume.restrict (Icc (0 : ℝ) T))) := by
      rw [integrable_prod_iff hsm.aestronglyMeasurable]
      refine ⟨?_, ?_⟩
      · filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω
        have hbi := integrableOn_inner_bounded hC0 hX hb_prog hb_bd ω
        exact ((hbi.const_mul 2).fun_add hΦω).congr ((ae_restrict_mem measurableSet_Icc).mono
          fun s hs ↦ (Set.indicator_of_mem hs (fun r : ℝ ↦ g r.toNNReal ω)).symm)
      · have hsm2 : AEStronglyMeasurable
            (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
              ‖(Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal ω) s‖) P :=
          hsm.norm.aestronglyMeasurable.integral_prod_right'
        refine ((hbX_inner_int.const_mul 2).fun_add
          hI.integrable_integral_hilbertSchmidtNorm_sq).mono' hsm2 ?_
        filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω
        have hbi := (integrableOn_inner_bounded hC0 hX hb_prog hb_bd ω).abs
        have hrew : (∫ s in Icc (0 : ℝ) T,
            ‖(Icc (0 : ℝ) T).indicator (fun s ↦ g s.toNNReal ω) s‖) =
            ∫ s in Icc (0 : ℝ) T, |g s.toNNReal ω| :=
          setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
            rw [Set.indicator_of_mem hs, Real.norm_eq_abs]
        have hdom_g : ∀ s : ℝ, |g s.toNNReal ω| ≤
            2 * |⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ| +
              (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2 := fun s ↦ by
          calc |g s.toNNReal ω|
              ≤ |2 * ⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ| +
                |(σX s.toNNReal ω).hilbertSchmidtNorm ^ 2| := abs_add_le _ _
            _ = 2 * |⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ| +
                (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                  abs_of_nonneg (sq_nonneg ((σX s.toNNReal ω).hilbertSchmidtNorm))]
        rw [hrew, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
          ← integral_const_mul, ← integral_add (hbi.const_mul 2) hΦω]
        refine setIntegral_mono_on (((hbi.const_mul 2).fun_add hΦω).mono'
          (stronglyMeasurable_eval_of_progressive (f := fun r ω ↦ |g r ω|)
            (fun r hr ↦ continuous_abs.comp_stronglyMeasurable (hg_prog r hr)) ω)
          (Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hdom_g s))
          ((hbi.const_mul 2).fun_add hΦω) measurableSet_Icc fun s _ ↦ hdom_g s
    have hg_int_s : IntegrableOn (fun s : ℝ ↦ ∫ ω, g s.toNNReal ω ∂P) (Icc (0 : ℝ) T) :=
      hg_prod.integral_prod_right.congr ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
        integral_congr_ae (Eventually.of_forall fun ω ↦ Set.indicator_of_mem hs _))
    exact hg_int_s.sub (hX_sq_int_s.const_mul (2 * K))
  have hσ_ae_s : ∀ᵐ r : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      Integrable (fun ω ↦ (σX r.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    (integral_setIntegral_swap_nonneg
      (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hI.isStronglyProgressiveOn
        (fun s hs ω ↦ hI.isHilbertSchmidt hs ω))
      (fun _ _ _ ↦ sq_nonneg _) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq).1
  intro t ht
  have hid := integral_exp_neg_mul_norm_sq_hilbert hβ ht (2 * K) hX hb_prog hbX_ae
    hbX_inner_int hI hrep0
  rw [hEX0] at hid
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hdom_int : IntegrableOn
      (fun r : ℝ ↦ (1 + θ / 2) * (∫ ω, f r.toNNReal ω ∂P) + Crem) (Icc (0 : ℝ) t) :=
    ((hf_int_s.mono_set hsub).const_mul (1 + θ / 2)).fun_add
      (integrableOn_const measure_Icc_lt_top.ne)
  have hlhs_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-(2 * K) * r) *
      ((∫ ω, (2 * ⟪bX r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
        (σX r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
        2 * K * (∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P))) (Icc (0 : ℝ) t) := by
    refine (hrate_int_s.mono_set hsub).norm.mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        (hrate_int_s.mono_set hsub).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hr.1]))
  have hpt_ae : ∀ᵐ r : ℝ ∂volume.restrict (Icc (0 : ℝ) t),
      Real.exp (-(2 * K) * r) *
        ((∫ ω, (2 * ⟪bX r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
          (σX r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
          2 * K * (∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P)) ≤
        (1 + θ / 2) * (∫ ω, f r.toNNReal ω ∂P) + Crem := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub hf_ae_s,
      ae_restrict_of_ae_restrict_of_subset hsub hσ_ae_s] with r hr hf_r hσ_r
    have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    have hbi_r := integrable_eval_inner_bounded hX hb_prog hb_bd hrT
    have hXr : Integrable (fun ω ↦ ‖X r.toNNReal ω‖ ^ 2) P :=
      (hX.memLp_eval hrT).norm.integrable_sq
    have hsub_eq : (∫ ω, (2 * ⟪bX r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
        (σX r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) -
        2 * K * (∫ ω, ‖X r.toNNReal ω‖ ^ 2 ∂P) =
        ∫ ω, (2 * ⟪bX r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
          (σX r.toNNReal ω).hilbertSchmidtNorm ^ 2 - 2 * K * ‖X r.toNNReal ω‖ ^ 2) ∂P := by
      rw [← integral_const_mul, ← integral_sub (hbi_r.fun_add hσ_r) (hXr.const_mul (2 * K))]
    have hle_in : (∫ ω, (2 * ⟪bX r.toNNReal ω, X r.toNNReal ω⟫_ℝ +
          (σX r.toNNReal ω).hilbertSchmidtNorm ^ 2 - 2 * K * ‖X r.toNNReal ω‖ ^ 2) ∂P) ≤
        (1 + θ / 2) * (∫ ω, f r.toNNReal ω ∂P) + Crem := by
      have hrhs_eq : (1 + θ / 2) * (∫ ω, f r.toNNReal ω ∂P) + Crem =
          ∫ ω, ((1 + θ / 2) * f r.toNNReal ω + Crem) ∂P := by
        rw [integral_add (hf_r.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
      rw [hrhs_eq]
      refine integral_mono ((hbi_r.fun_add hσ_r).sub (hXr.const_mul _))
        ((hf_r.const_mul _).fun_add (integrable_const _)) fun ω ↦ ?_
      have hc := hcoer r.toNNReal hrT ω (X r.toNNReal ω)
      have hnn_cut : 0 ≤ radialCutoff M ‖X r.toNNReal ω‖ *
          (if 2 < p then (θ / (2 * 2 ^ p)) *
            ‖galerkinLift ι hadm.injective_embed d n (X r.toNNReal ω)‖ ^ p else 0) := by
        refine mul_nonneg (radialCutoff_nonneg M _) ?_
        split_ifs <;> positivity
      dsimp only [bX, σX]
      linarith
    have hrhs_nn : 0 ≤ (1 + θ / 2) * (∫ ω, f r.toNNReal ω ∂P) + Crem :=
      add_nonneg (mul_nonneg (by positivity)
        (integral_nonneg fun ω ↦ hadm.forcing_nonneg hrT ω)) hCrem
    have hexp_le : Real.exp (-(2 * K) * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hr.1])
    rw [hsub_eq]
    exact (mul_le_mul_of_nonneg_left hle_in (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left hrhs_nn hexp_le)
  have hint_le := setIntegral_mono_ae_restrict hlhs_int hdom_int hpt_ae
  have hdom_le : ∫ r in Icc (0 : ℝ) t, ((1 + θ / 2) * (∫ ω, f r.toNNReal ω ∂P) + Crem) ≤
      (1 + θ / 2) * (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) + (T : ℝ) * Crem := by
    rw [integral_add ((hf_int_s.mono_set hsub).const_mul _)
      (integrableOn_const measure_Icc_lt_top.ne), integral_const_mul, setIntegral_Icc_const]
    have hf_mono : ∫ r in Icc (0 : ℝ) t, (∫ ω, f r.toNNReal ω ∂P) ≤
        ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P := by
      rw [hf_swap]
      exact setIntegral_mono_set hf_int_s
        ((ae_restrict_mem measurableSet_Icc).mono fun r hr ↦ integral_nonneg fun ω ↦
          hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hr.2) ω)
        (Eventually.of_forall hsub)
    linarith [mul_le_mul_of_nonneg_left hf_mono (by positivity : (0 : ℝ) ≤ 1 + θ / 2),
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) hCrem]
  have hmul_exp : ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤
      Real.exp (2 * K * (t : ℝ)) *
        ((∫ ω, ‖ξ ω‖ ^ 2 ∂P) + (1 + θ / 2) * (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) +
          (T : ℝ) * Crem) := by
    have h1 : Real.exp (-(2 * K) * (t : ℝ)) * (∫ ω, ‖X t ω‖ ^ 2 ∂P) ≤
        (∫ ω, ‖ξ ω‖ ^ 2 ∂P) + (1 + θ / 2) * (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) +
          (T : ℝ) * Crem := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * K * (t : ℝ))).le
    rw [← mul_assoc, ← Real.exp_add, show 2 * K * (t : ℝ) + -(2 * K) * (t : ℝ) = 0 by ring,
      Real.exp_zero, one_mul] at h2
    exact h2
  refine hmul_exp.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht)
      (by positivity))) (by positivity))

omit [CompleteSpace H] in
private lemma galerkinTruncated_CV_Csigma_bound
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n m : ℕ) {M C0 Crem Cs0 CE : ℝ}
    (hM : 0 ≤ M) (hC0 : 0 ≤ C0) (hCs0 : 0 ≤ Cs0)
    (hcoer : ∀ s ≤ T, ∀ ω, ∀ x : galerkinHilbert ι d n,
      2 * ⟪regCutDrift ι hadm.injective_embed d n A p θ f m M s ω x, x⟫_ℝ +
        (regCutDiff e ι hadm.injective_embed d n B f m M s ω x).hilbertSchmidtNorm ^ 2 +
        radialCutoff M ‖x‖ *
          (if 2 < p then (θ / (2 * 2 ^ p)) *
            ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p else 0) ≤
        2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f s ω + Crem)
    (hσbd : ∀ s ≤ T, ∀ ω, ∀ x : galerkinHilbert ι d n,
      (regMollDiff e ι hadm.injective_embed d n B f m s ω x).hilbertSchmidtNorm ^ 2 ≤
        Cs0 * (f s ω + ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p + ‖x‖ ^ 2 + 1))
    {ξ : Ω → galerkinHilbert ι d n} {X I : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ regCutDiff e ι hadm.injective_embed d n B f m M s ω (X s ω)) I)
    (hb_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)))
    (hb_bd : ∀ s ≤ T, ∀ ω,
      ‖regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)‖ ≤ C0)
    (hX0_ae : ∀ᵐ ω ∂P, X 0 ω = ξ ω)
    (hrep0 : ∀ᵐ ω ∂P, ∀ r ≤ T, X r ω = X 0 ω + (∫ s in Icc (0 : ℝ) r,
      regCutDrift ι hadm.injective_embed d n A p θ f m M s.toNNReal ω (X s.toNNReal ω)) + I r ω)
    (hEX_int : ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P ≤ (T : ℝ) * CE) :
    let j := galerkinLift ι hadm.injective_embed d n
    let Eξ := ∫ ω, ‖ξ ω‖ ^ 2 ∂P
    let Ef := ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P
    let CV := if 2 < p then
        (2 * 2 ^ p / θ) * (Eξ + 2 * K * (T : ℝ) * CE + (1 + θ / 2) * Ef + (T : ℝ) * Crem)
      else ‖j‖ ^ p * ((T : ℝ) + (T : ℝ) * CE)
    (∫ ω, (∫ s in Icc (0 : ℝ) T,
      radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) ∂P ≤ CV) ∧
    (∫ ω, (∫ s in Icc (0 : ℝ) T,
      (regCutDiff e ι hadm.injective_embed d n B f m M s.toNNReal ω
        (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤
      Cs0 * (Ef + CV + (T : ℝ) * CE + (T : ℝ))) := by
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  let bX : ℝ≥0 → Ω → Hn := fun s ω ↦
    regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)
  let σX : ℝ≥0 → Ω → (U →L[ℝ] Hn) := fun s ω ↦
    regCutDiff e ι hadm.injective_embed d n B f m M s ω (X s ω)
  let Eξ := ∫ ω, ‖ξ ω‖ ^ 2 ∂P
  let Ef := ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P
  let CV := if 2 < p then
      (2 * 2 ^ p / θ) * (Eξ + 2 * K * (T : ℝ) * CE + (1 + θ / 2) * Ef + (T : ℝ) * Crem)
    else ‖j‖ ^ p * ((T : ℝ) + (T : ℝ) * CE)
  have hp := hadm.one_lt_exp
  have hθ := hadm.coercivityConst_pos
  have hK := hadm.monotonicityConst_nonneg
  have hEX0 : ∫ ω, ‖X 0 ω‖ ^ 2 ∂P = Eξ :=
    integral_congr_ae (hX0_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hbX_ae := ae_integrableOn_of_progressive_bounded (P := P) hb_prog hb_bd
  have hbX_inner_int := integrable_integral_abs_inner_bounded hC0 hX hb_prog hb_bd
  obtain ⟨_, hX_sq_ae, hX_sq_int⟩ := hasContinuousSupMoment_norm_sq_integrable hX
  have hcut_jp_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
      radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦ by
      have hXc : ContinuousOn (fun s : ℝ ↦ X s.toNNReal ω) (Icc (0 : ℝ) T) :=
        (hX.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
          fun s (hs : s ∈ Icc (0 : ℝ) T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2
      exact (((radialCutoff_continuous M).comp_continuousOn hXc.norm).mul
        ((j.continuous.comp_continuousOn hXc).norm.rpow_const fun _ _ ↦ Or.inr (by linarith))
        ).integrableOn_Icc
  have hcut_jp_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) P := by
    have hprog : IsStronglyProgressiveOn ℱ T
        (fun r ω ↦ radialCutoff M ‖X r ω‖ * ‖j (X r ω)‖ ^ p) := fun r hr ↦
      ((radialCutoff_continuous M).comp_stronglyMeasurable
        (hX.isStronglyProgressiveOn r hr).norm).mul
        ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).comp_stronglyMeasurable
          (j.continuous.comp_stronglyMeasurable (hX.isStronglyProgressiveOn r hr)).norm)
    have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
    refine (integrable_const ((T : ℝ) * (‖j‖ * (M + 1)) ^ p)).mono' hsm.aestronglyMeasurable ?_
    filter_upwards [hcut_jp_ae] with ω hω
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      mul_nonneg (radialCutoff_nonneg M _) (Real.rpow_nonneg (norm_nonneg _) _))]
    calc ∫ s in Icc (0 : ℝ) T, radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p
        ≤ ∫ _ in Icc (0 : ℝ) T, (‖j‖ * (M + 1)) ^ p :=
          setIntegral_mono_on hω (integrableOn_const measure_Icc_lt_top.ne)
            measurableSet_Icc fun s _ ↦ by
            by_cases hx : ‖X s.toNNReal ω‖ ≤ M + 1
            · refine (mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _)
                (radialCutoff_le_one M _)).trans ?_
              exact Real.rpow_le_rpow (norm_nonneg _)
                ((j.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
                (by linarith)
            · rw [radialCutoff_eq_zero_of_le (le_of_not_ge hx), zero_mul]; positivity
      _ = (T : ℝ) * (‖j‖ * (M + 1)) ^ p := setIntegral_Icc_const T _
  have hCV : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) ∂P ≤ CV := by
    by_cases h2p : 2 < p
    · have hitoT := integral_norm_sq_hilbert hβ le_rfl hX hb_prog hbX_ae hbX_inner_int hI hrep0
      rw [hEX0] at hitoT
      have hB_int : Integrable
          (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ) P := by
        have hprog : IsStronglyProgressiveOn ℱ T (fun r ω ↦ ⟪bX r ω, X r ω⟫_ℝ) :=
          fun r hr ↦ (hb_prog r hr).inner (hX.isStronglyProgressiveOn r hr)
        have hsm := (hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
        refine hbX_inner_int.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs
      have hcomb : 2 * (∫ ω, (∫ s in Icc (0 : ℝ) T, ⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ) ∂P) +
          (∫ ω, (∫ s in Icc (0 : ℝ) T, (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) +
          (θ / (2 * 2 ^ p)) * (∫ ω, (∫ s in Icc (0 : ℝ) T,
            radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) ∂P) ≤
          2 * K * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P) +
          (1 + θ / 2) * Ef + (T : ℝ) * Crem := by
        have hlhs_congr : (fun ω ↦ 2 * (∫ s in Icc (0 : ℝ) T, ⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ) +
            (∫ s in Icc (0 : ℝ) T, (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2) +
            (θ / (2 * 2 ^ p)) * (∫ s in Icc (0 : ℝ) T,
              radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p)) =ᵐ[P]
            fun ω ↦ ∫ s in Icc (0 : ℝ) T, (2 * ⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ +
              (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2 +
              radialCutoff M ‖X s.toNNReal ω‖ *
                ((θ / (2 * 2 ^ p)) * ‖j (X s.toNNReal ω)‖ ^ p)) := by
          filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq, hcut_jp_ae] with ω hΦω hcω
          have hbi := integrableOn_inner_bounded hC0 hX hb_prog hb_bd ω
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hbi.const_mul 2) hΦω,
            ← integral_add ((hbi.const_mul 2).fun_add hΦω) (hcω.const_mul _)]
          exact setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by ring
        have hrhs_congr : (fun ω ↦ 2 * K * (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) +
            (1 + θ / 2) * (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) + (T : ℝ) * Crem) =ᵐ[P]
            fun ω ↦ ∫ s in Icc (0 : ℝ) T,
              (2 * K * ‖X s.toNNReal ω‖ ^ 2 + (1 + θ / 2) * f s.toNNReal ω + Crem) := by
          filter_upwards [hX_sq_ae, hadm.ae_integrableOn_forcing] with ω hXω hfω
          rw [← setIntegral_Icc_const T Crem, ← integral_const_mul, ← integral_const_mul,
            ← integral_add (hXω.const_mul _) (hfω.const_mul _),
            ← integral_add ((hXω.const_mul _).fun_add (hfω.const_mul _))
              (integrableOn_const measure_Icc_lt_top.ne)]
        have hlhs_int : Integrable (fun ω ↦ 2 * (∫ s in Icc (0 : ℝ) T,
            ⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ) +
            (∫ s in Icc (0 : ℝ) T, (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2) +
            (θ / (2 * 2 ^ p)) * (∫ s in Icc (0 : ℝ) T,
              radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p)) P :=
          ((hB_int.const_mul 2).fun_add hI.integrable_integral_hilbertSchmidtNorm_sq).fun_add
            (hcut_jp_int.const_mul _)
        have hrhs_int : Integrable (fun ω ↦ 2 * K * (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) +
            (1 + θ / 2) * (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) + (T : ℝ) * Crem) P :=
          ((hX_sq_int.const_mul _).fun_add
            (hadm.integrable_integral_forcing.const_mul _)).fun_add (integrable_const _)
        have hT_eq : (T : ℝ) * Crem = ∫ _ : Ω, (T : ℝ) * Crem ∂P := by
          rw [integral_const, probReal_univ, one_smul]
        rw [hT_eq, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_const_mul,
          ← integral_add (hB_int.const_mul 2) hI.integrable_integral_hilbertSchmidtNorm_sq,
          ← integral_add ((hB_int.const_mul 2).fun_add hI.integrable_integral_hilbertSchmidtNorm_sq)
            (hcut_jp_int.const_mul _),
          ← integral_add (hX_sq_int.const_mul _) (hadm.integrable_integral_forcing.const_mul _),
          ← integral_add ((hX_sq_int.const_mul _).fun_add
            (hadm.integrable_integral_forcing.const_mul _)) (integrable_const _),
          integral_congr_ae hlhs_congr, integral_congr_ae hrhs_congr]
        refine integral_mono_ae (hlhs_int.congr hlhs_congr) (hrhs_int.congr hrhs_congr) ?_
        filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq, hcut_jp_ae, hX_sq_ae,
          hadm.ae_integrableOn_forcing] with ω hΦω hcω hXω hfω
        have hbi := integrableOn_inner_bounded hC0 hX hb_prog hb_bd ω
        have hcut_mul : IntegrableOn (fun s : ℝ ↦
            radialCutoff M ‖X s.toNNReal ω‖ * ((θ / (2 * 2 ^ p)) * ‖j (X s.toNNReal ω)‖ ^ p))
            (Icc (0 : ℝ) T) :=
          (hcω.const_mul (θ / (2 * 2 ^ p))).congr (Eventually.of_forall fun _ ↦ by ring)
        exact setIntegral_mono_on (((hbi.const_mul 2).fun_add hΦω).fun_add hcut_mul)
          (((hXω.const_mul _).fun_add (hfω.const_mul _)).fun_add
            (integrableOn_const measure_Icc_lt_top.ne))
          measurableSet_Icc fun s hs ↦ by
          have hc := hcoer s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω (X s.toNNReal ω)
          simpa only [h2p, ↓reduceIte, bX, σX, j] using hc
      have hXT_nn : 0 ≤ ∫ ω, ‖X T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : (θ / (2 * 2 ^ p)) * (∫ ω, (∫ s in Icc (0 : ℝ) T,
          radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) ∂P) ≤
          Eξ + 2 * K * (T : ℝ) * CE + (1 + θ / 2) * Ef + (T : ℝ) * Crem := by
        have hK_le : 2 * K * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P) ≤
            2 * K * (T : ℝ) * CE := by
          calc 2 * K * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P)
              ≤ 2 * K * ((T : ℝ) * CE) := mul_le_mul_of_nonneg_left hEX_int (by positivity)
            _ = 2 * K * (T : ℝ) * CE := by ring
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * 2 ^ p / θ)
      have hinv : (2 * 2 ^ p / θ) * (θ / (2 * 2 ^ p)) = 1 := by
        have h2p_ne : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
        field_simp [hθ.ne', h2p_ne]
      rw [← mul_assoc, hinv, one_mul] at h2
      simpa only [CV, h2p, ↓reduceIte] using h2
    · have hp2 : p ≤ 2 := le_of_not_gt h2p
      have hle : ∫ ω, (∫ s in Icc (0 : ℝ) T,
          radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) ∂P ≤
          ‖j‖ ^ p * ((T : ℝ) + ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P) := by
        have hrhs_congr : (fun ω ↦ ‖j‖ ^ p * ((T : ℝ) + ∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2))
            =ᵐ[P] fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖j‖ ^ p * (1 + ‖X s.toNNReal ω‖ ^ 2) := by
          filter_upwards [hX_sq_ae] with ω hXω
          symm
          rw [integral_const_mul, integral_add (integrableOn_const measure_Icc_lt_top.ne) hXω,
            setIntegral_Icc_const, mul_one]
        have hrhs_eq : ‖j‖ ^ p * ((T : ℝ) + ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P) =
            ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖j‖ ^ p * (1 + ‖X s.toNNReal ω‖ ^ 2)) ∂P := by
          rw [← integral_congr_ae hrhs_congr, integral_const_mul,
            integral_add (integrable_const (T : ℝ)) hX_sq_int,
            integral_const, probReal_univ, one_smul]
        rw [hrhs_eq]
        refine integral_mono_ae hcut_jp_int
          ((((integrable_const (T : ℝ)).fun_add hX_sq_int).const_mul (‖j‖ ^ p)).congr hrhs_congr) ?_
        filter_upwards [hcut_jp_ae, hX_sq_ae] with ω hcω hXω
        refine setIntegral_mono_on hcω
          (((integrableOn_const measure_Icc_lt_top.ne).fun_add hXω).const_mul (‖j‖ ^ p))
          measurableSet_Icc fun s _ ↦ ?_
        calc radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p
            ≤ ‖j (X s.toNNReal ω)‖ ^ p :=
              mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (radialCutoff_le_one M _)
          _ ≤ (‖j‖ * ‖X s.toNNReal ω‖) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) (j.le_opNorm _) (by linarith)
          _ = ‖j‖ ^ p * ‖X s.toNNReal ω‖ ^ p := Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
          _ ≤ ‖j‖ ^ p * (1 + ‖X s.toNNReal ω‖ ^ 2) := mul_le_mul_of_nonneg_left
              (rpow_le_one_add_sq_of_le_two hp hp2 (norm_nonneg _))
              (Real.rpow_nonneg (norm_nonneg _) _)
      have hfinal := hle.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hEX_int)
        (Real.rpow_nonneg (norm_nonneg _) _))
      simpa only [CV, h2p, ↓reduceIte] using hfinal
  refine ⟨hCV, ?_⟩
  have hpt_σ : ∀ s ≤ T, ∀ ω,
      (σX s ω).hilbertSchmidtNorm ^ 2 ≤
        Cs0 * (f s ω + radialCutoff M ‖X s ω‖ * ‖j (X s ω)‖ ^ p + ‖X s ω‖ ^ 2 + 1) := by
    intro s hs ω
    have hhs_eq : (σX s ω).hilbertSchmidtNorm ^ 2 =
        radialCutoff M ‖X s ω‖ ^ 2 *
          (regMollDiff e ι hadm.injective_embed d n B f m s ω
            (X s ω)).hilbertSchmidtNorm ^ 2 := by
      have hstep : (σX s ω).hilbertSchmidtNorm =
          radialCutoff M ‖X s ω‖ *
            (regMollDiff e ι hadm.injective_embed d n B f m s ω (X s ω)).hilbertSchmidtNorm := by
        change (radialCutoff M ‖X s ω‖ • e.columnOperator
          (regMollCol e ι hadm.injective_embed d n B f m s ω (X s ω))).hilbertSchmidtNorm =
          radialCutoff M ‖X s ω‖ * (e.columnOperator
            (regMollCol e ι hadm.injective_embed d n B f m s ω (X s ω))).hilbertSchmidtNorm
        rw [← map_smul, e.hilbertSchmidtNorm_columnOperator, e.hilbertSchmidtNorm_columnOperator,
          norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg M _)]
      rw [hstep, mul_pow]
    rw [hhs_eq]
    have h1 := hσbd s hs ω (X s ω)
    have hle_m := (mul_le_mul_of_nonneg_right (radialCutoff_sq_le M ‖X s ω‖) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h1 (radialCutoff_nonneg M _))
    refine hle_m.trans ?_
    have hη1 : radialCutoff M ‖X s ω‖ ≤ 1 := radialCutoff_le_one M _
    have hf_nn := hadm.forcing_nonneg hs ω
    have hsum_le : radialCutoff M ‖X s ω‖ * (f s ω + ‖j (X s ω)‖ ^ p + ‖X s ω‖ ^ 2 + 1) ≤
        f s ω + radialCutoff M ‖X s ω‖ * ‖j (X s ω)‖ ^ p + ‖X s ω‖ ^ 2 + 1 := by
      have h3 : radialCutoff M ‖X s ω‖ * (f s ω + ‖X s ω‖ ^ 2 + 1) ≤
          f s ω + ‖X s ω‖ ^ 2 + 1 :=
        mul_le_of_le_one_left (by positivity) hη1
      linarith
    calc radialCutoff M ‖X s ω‖ * (Cs0 * (f s ω + ‖j (X s ω)‖ ^ p + ‖X s ω‖ ^ 2 + 1))
        = Cs0 * (radialCutoff M ‖X s ω‖ * (f s ω + ‖j (X s ω)‖ ^ p + ‖X s ω‖ ^ 2 + 1)) := by ring
      _ ≤ Cs0 * (f s ω + radialCutoff M ‖X s ω‖ * ‖j (X s ω)‖ ^ p + ‖X s ω‖ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left hsum_le hCs0
  have hcongr_σ : (fun ω ↦ Cs0 * ((∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) +
      (∫ s in Icc (0 : ℝ) T, radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) +
      (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) + (T : ℝ))) =ᵐ[P]
      fun ω ↦ ∫ s in Icc (0 : ℝ) T, Cs0 * (f s.toNNReal ω +
        radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p +
        ‖X s.toNNReal ω‖ ^ 2 + 1) := by
    filter_upwards [hadm.ae_integrableOn_forcing, hcut_jp_ae, hX_sq_ae] with ω hfω hcω hXω
    symm
    rw [integral_const_mul,
      integral_add ((hfω.fun_add hcω).fun_add hXω) (integrableOn_const measure_Icc_lt_top.ne),
      integral_add (hfω.fun_add hcω) hXω, integral_add hfω hcω,
      setIntegral_Icc_const, mul_one]
  have hsum_int : Integrable (fun ω ↦ Cs0 * ((∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) +
      (∫ s in Icc (0 : ℝ) T, radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) +
      (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) + (T : ℝ))) P :=
    (((hadm.integrable_integral_forcing.fun_add hcut_jp_int).fun_add hX_sq_int).fun_add
      (integrable_const (T : ℝ))).const_mul Cs0
  have hmono : ∫ ω, (∫ s in Icc (0 : ℝ) T, (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤
      ∫ ω, (∫ s in Icc (0 : ℝ) T,
        Cs0 * (f s.toNNReal ω + radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p +
          ‖X s.toNNReal ω‖ ^ 2 + 1)) ∂P := by
    refine integral_mono_ae hI.integrable_integral_hilbertSchmidtNorm_sq
      (hsum_int.congr hcongr_σ) ?_
    filter_upwards [hI.ae_integrableOn_hilbertSchmidtNorm_sq, hadm.ae_integrableOn_forcing,
      hcut_jp_ae, hX_sq_ae] with ω hΦω hfω hcω hXω
    exact setIntegral_mono_on hΦω
      ((((hfω.fun_add hcω).fun_add hXω).fun_add
        (integrableOn_const measure_Icc_lt_top.ne)).const_mul Cs0)
      measurableSet_Icc fun s hs ↦ hpt_σ s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have heval : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      Cs0 * (f s.toNNReal ω + radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p +
        ‖X s.toNNReal ω‖ ^ 2 + 1)) ∂P =
      Cs0 * (Ef + (∫ ω, (∫ s in Icc (0 : ℝ) T,
        radialCutoff M ‖X s.toNNReal ω‖ * ‖j (X s.toNNReal ω)‖ ^ p) ∂P) +
        (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P) + (T : ℝ)) := by
    rw [← integral_congr_ae hcongr_σ, integral_const_mul,
      integral_add ((hadm.integrable_integral_forcing.fun_add hcut_jp_int).fun_add hX_sq_int)
        (integrable_const (T : ℝ)),
      integral_add (hadm.integrable_integral_forcing.fun_add hcut_jp_int) hX_sq_int,
      integral_add hadm.integrable_integral_forcing hcut_jp_int,
      integral_const, probReal_univ, one_smul]
  rw [heval] at hmono
  exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith) hCs0)

omit [CompleteSpace H] in
private lemma galerkinTruncated_CS2_bound
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n m : ℕ) {M C0 Crem CE Cσ : ℝ}
    (hC0 : 0 ≤ C0) (hCrem : 0 ≤ Crem)
    (hcoer : ∀ s ≤ T, ∀ ω, ∀ x : galerkinHilbert ι d n,
      2 * ⟪regCutDrift ι hadm.injective_embed d n A p θ f m M s ω x, x⟫_ℝ +
        (regCutDiff e ι hadm.injective_embed d n B f m M s ω x).hilbertSchmidtNorm ^ 2 +
        radialCutoff M ‖x‖ *
          (if 2 < p then (θ / (2 * 2 ^ p)) *
            ‖galerkinLift ι hadm.injective_embed d n x‖ ^ p else 0) ≤
        2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f s ω + Crem)
    {ξ : Ω → galerkinHilbert ι d n} (hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P)
    {X I : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hX : HasContinuousSupMoment ℱ P T 2 X)
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ regCutDiff e ι hadm.injective_embed d n B f m M s ω (X s ω)) I)
    (hb_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)))
    (hb_bd : ∀ s ≤ T, ∀ ω,
      ‖regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)‖ ≤ C0)
    (hX0_ae : ∀ᵐ ω ∂P, X 0 ω = ξ ω)
    (hrep0 : ∀ᵐ ω ∂P, ∀ r ≤ T, X r ω = X 0 ω + (∫ s in Icc (0 : ℝ) r,
      regCutDrift ι hadm.injective_embed d n A p θ f m M s.toNNReal ω (X s.toNNReal ω)) + I r ω)
    (hEX_int : ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P ≤ (T : ℝ) * CE)
    (hCσ_bd : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (regCutDiff e ι hadm.injective_embed d n B f m M s.toNNReal ω
        (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤ Cσ) :
    ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 ∂P ≤
      2 * (∫ ω, ‖ξ ω‖ ^ 2 ∂P) +
      2 * (2 * K * (T : ℝ) * CE + (1 + θ / 2) * (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) +
        (T : ℝ) * Crem) + 18 ^ 2 * Cσ := by
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let bX : ℝ≥0 → Ω → Hn := fun s ω ↦
    regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)
  let σX : ℝ≥0 → Ω → (U →L[ℝ] Hn) := fun s ω ↦
    regCutDiff e ι hadm.injective_embed d n B f m M s ω (X s ω)
  have hθ := hadm.coercivityConst_pos
  have hK := hadm.monotonicityConst_nonneg
  have hbX_ae := ae_integrableOn_of_progressive_bounded (P := P) (b := bX) hb_prog hb_bd
  obtain ⟨_, hX_sq_ae, hX_sq_int⟩ := hasContinuousSupMoment_norm_sq_integrable hX
  obtain ⟨Mk, hMk⟩ := hβ.exists_isCylindricalInnerIntegral e T hX hI.isStronglyProgressiveOn
    (fun _ hr ↦ hI.isHilbertSchmidt hr) hI.ae_integrableOn_hilbertSchmidtNorm_sq
    hI.integrable_integral_hilbertSchmidtNorm_sq
  have hito := ito_norm_sq_hilbert hβ hX hbX_ae hI hMk hrep0
  let S : Ω → ℝ := fun ω ↦ (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2
  let Z₀ : Ω → ℝ := fun ω ↦ ‖ξ ω‖ ^ 2
  let D : Ω → ℝ := fun ω ↦
    2 * K * (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) +
    (1 + θ / 2) * (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) + (T : ℝ) * Crem
  let J : Ω → ℝ := fun ω ↦
    ∫ s in Icc (0 : ℝ) T, (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hS_int : Integrable S P := hX.memLp_sSup_norm.integrable_sq
  have hD_int : Integrable D P :=
    ((hX_sq_int.const_mul (2 * K)).fun_add (hadm.integrable_integral_forcing.const_mul _)).fun_add
      (integrable_const _)
  have hM_sup_int : Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mk t ω|) '' Iic T)) P := by
    have h1 := hMk.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl
    have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Mk t ω‖) '' Iic T)) =
        fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mk t ω|) '' Iic T) := by
      funext ω; simp [Real.norm_eq_abs]
    rwa [heq] at h1
  have hpt_S : ∀ᵐ ω ∂P, S ω ≤ Z₀ ω + D ω +
      2 * sSup ((fun t : ℝ≥0 ↦ |Mk t ω|) '' Iic T) := by
    filter_upwards [hito, hX0_ae, hI.ae_integrableOn_hilbertSchmidtNorm_sq, hX_sq_ae,
      hadm.ae_integrableOn_forcing] with ω hitoω h0ω hΦω hXω hfω
    have hbi := integrableOn_inner_bounded hC0 hX hb_prog hb_bd ω
    have hD_eq : D ω = ∫ s in Icc (0 : ℝ) T,
        (2 * K * ‖X s.toNNReal ω‖ ^ 2 + (1 + θ / 2) * f s.toNNReal ω + Crem) := by
      dsimp only [D]
      rw [← setIntegral_Icc_const T Crem, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hXω.const_mul _) (hfω.const_mul _),
        ← integral_add ((hXω.const_mul _).fun_add (hfω.const_mul _))
          (integrableOn_const measure_Icc_lt_top.ne)]
    have hB : 0 ≤ Z₀ ω + D ω + 2 * sSup ((fun t : ℝ≥0 ↦ |Mk t ω|) '' Iic T) := by
      have hMnn : 0 ≤ sSup ((fun t : ℝ≥0 ↦ |Mk t ω|) '' Iic T) := by
        simpa [Real.norm_eq_abs] using sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ Mk t ω)
      have hDnn : 0 ≤ D ω := by
        rw [hD_eq]
        refine setIntegral_nonneg measurableSet_Icc fun s hs ↦ by
          have := hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
          positivity
      exact add_nonneg (add_nonneg (sq_nonneg _) hDnn) (by positivity)
    have hsup_le : sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) ≤
        Real.sqrt (Z₀ ω + D ω + 2 * sSup ((fun t : ℝ≥0 ↦ |Mk t ω|) '' Iic T)) := by
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [← Real.sqrt_sq (norm_nonneg (X t ω))]
      refine Real.sqrt_le_sqrt ?_
      have heq := hitoω t ht
      rw [h0ω] at heq
      have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
      have hint_t : 2 * (∫ s in Icc (0 : ℝ) t, ⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ) +
          (∫ s in Icc (0 : ℝ) t, (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤ D ω := by
        rw [← integral_const_mul, ← integral_add ((hbi.mono_set hsub).const_mul 2)
          (hΦω.mono_set hsub), hD_eq]
        have h1 : ∫ s in Icc (0 : ℝ) t, (2 * ⟪bX s.toNNReal ω, X s.toNNReal ω⟫_ℝ +
            (σX s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
            ∫ s in Icc (0 : ℝ) t,
              (2 * K * ‖X s.toNNReal ω‖ ^ 2 + (1 + θ / 2) * f s.toNNReal ω + Crem) := by
          refine setIntegral_mono_on (((hbi.mono_set hsub).const_mul 2).fun_add
              (hΦω.mono_set hsub))
            ((((hXω.mono_set hsub).const_mul _).fun_add ((hfω.mono_set hsub).const_mul _)).fun_add
              (integrableOn_const measure_Icc_lt_top.ne)) measurableSet_Icc fun s hs ↦ ?_
          have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans ht
          have hc := hcoer s.toNNReal hsT ω (X s.toNNReal ω)
          have hnn_cut : 0 ≤ radialCutoff M ‖X s.toNNReal ω‖ *
              (if 2 < p then (θ / (2 * 2 ^ p)) *
                ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p else 0) := by
            refine mul_nonneg (radialCutoff_nonneg M _) ?_; split_ifs <;> positivity
          dsimp only [bX, σX]; linarith
        refine h1.trans (setIntegral_mono_set
          (((hXω.const_mul _).fun_add (hfω.const_mul _)).fun_add
            (integrableOn_const measure_Icc_lt_top.ne))
          ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
            have := hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
            positivity) (Eventually.of_forall hsub))
      have hMle : Mk t ω ≤ sSup ((fun r : ℝ≥0 ↦ |Mk r ω|) '' Iic T) :=
        (le_abs_self _).trans (abs_le_sSup_image_Iic ht
          (hMk.hasContinuousSupMoment.continuousOn_path ω))
      dsimp only [Z₀]; linarith
    calc S ω = (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 := rfl
      _ ≤ (Real.sqrt (Z₀ ω + D ω + 2 * sSup ((fun t : ℝ≥0 ↦ |Mk t ω|) '' Iic T))) ^ 2 :=
          pow_le_pow_left₀ (sSup_norm_image_Iic_nonneg _) hsup_le 2
      _ = Z₀ ω + D ω + 2 * sSup ((fun t : ℝ≥0 ↦ |Mk t ω|) '' Iic T) := Real.sq_sqrt hB
  have hbdg_step : ∫ ω, S ω ∂P ≤ (∫ ω, Z₀ ω ∂P) + (∫ ω, D ω ∂P) +
      18 * ∫ ω, Real.sqrt (S ω * J ω) ∂P := by
    have h1 := integral_mono_ae hS_int
      ((hξ_sq_int.fun_add hD_int).fun_add (hM_sup_int.const_mul 2)) hpt_S
    rw [integral_add (hξ_sq_int.fun_add hD_int) (hM_sup_int.const_mul 2),
      integral_add hξ_sq_int hD_int, integral_const_mul] at h1
    have h2 := hMk.integral_sSup_abs_le_bdg hβ
    have hsqrt_eq : (∫ ω, sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T) * Real.sqrt (J ω) ∂P) =
        ∫ ω, Real.sqrt (S ω * J ω) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [S]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sSup_norm_image_Iic_nonneg _)]
    rw [hsqrt_eq] at h2
    linarith
  have habs := integral_le_two_mul_add_sq_mul_of_bdg hS_int hξ_sq_int hD_int
    hI.integrable_integral_hilbertSchmidtNorm_sq
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 18) hbdg_step
  have hED : ∫ ω, D ω ∂P ≤ 2 * K * (T : ℝ) * CE +
      (1 + θ / 2) * (∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P) + (T : ℝ) * Crem := by
    dsimp only [D]
    rw [integral_add ((hX_sq_int.const_mul (2 * K)).fun_add
        (hadm.integrable_integral_forcing.const_mul _)) (integrable_const _),
      integral_add (hX_sq_int.const_mul (2 * K))
        (hadm.integrable_integral_forcing.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    have hK_le : 2 * K * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P) ≤
        2 * K * (T : ℝ) * CE := by
      calc 2 * K * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P)
          ≤ 2 * K * ((T : ℝ) * CE) := mul_le_mul_of_nonneg_left hEX_int (by positivity)
        _ = 2 * K * (T : ℝ) * CE := by ring
    linarith
  have hfinal := habs.2.2.2
  have hJ_le : 18 ^ 2 * ∫ ω, J ω ∂P ≤ 18 ^ 2 * Cσ :=
    mul_le_mul_of_nonneg_left hCσ_bd (by positivity)
  dsimp only [Z₀, J] at hfinal hJ_le
  linarith

/-- Uniform-in-`(m, M)` energy, `L^p(V)`, Hilbert–Schmidt diffusion, and `S^2` maximal bounds for
any radially cut-off mollified Galerkin SDE solution on `H_n`. -/
theorem galerkinTruncated_apriori_bounds
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n : ℕ)
    {X₀ : Ω → H} (hX₀_lp : MemLp X₀ 2 P) :
    ∃ (CE CV Cσ CS2 : ℝ), 0 ≤ CE ∧ 0 ≤ CV ∧ 0 ≤ Cσ ∧ 0 ≤ CS2 ∧
      ∀ (m : ℕ) {M C0 : ℝ} (_ : 0 ≤ M) (_ : 0 ≤ C0)
        {X I : ℝ≥0 → Ω → galerkinHilbert ι d n},
        HasContinuousSupMoment ℱ P T 2 X →
        IsCylindricalHSWienerIntegral ℱ P β e T
          (fun s ω ↦ regCutDiff e ι hadm.injective_embed d n B f m M s ω (X s ω)) I →
        IsStronglyProgressiveOn ℱ T
          (fun s ω ↦ regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)) →
        (∀ s ≤ T, ∀ ω,
          ‖regCutDrift ι hadm.injective_embed d n A p θ f m M s ω (X s ω)‖ ≤ C0) →
        (∀ᵐ ω ∂P, ∀ t ≤ T,
          X t ω = (galerkinHilbert ι d n).orthogonalProjectionOnto (X₀ ω) +
            (∫ s in Icc (0 : ℝ) t,
              regCutDrift ι hadm.injective_embed d n A p θ f m M s.toNNReal ω
                (X s.toNNReal ω)) + I t ω) →
        (∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ CE) ∧
        (∫ ω, (∫ s in Icc (0 : ℝ) T,
          radialCutoff M ‖X s.toNNReal ω‖ *
            ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) ∂P ≤ CV) ∧
        (∫ ω, (∫ s in Icc (0 : ℝ) T,
          (regCutDiff e ι hadm.injective_embed d n B f m M s.toNNReal ω
            (X s.toNNReal ω)).hilbertSchmidtNorm ^ 2) ∂P ≤ Cσ) ∧
        (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X t ω‖) '' Iic T)) ^ 2 ∂P ≤ CS2) := by
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let j := galerkinLift ι hadm.injective_embed d n
  let ξ : Ω → Hn := fun ω ↦ Hn.orthogonalProjectionOnto (X₀ ω)
  have hξ_sq_int : Integrable (fun ω ↦ ‖ξ ω‖ ^ 2) P :=
    (hX₀_lp.continuousLinearMap_comp Hn.orthogonalProjectionOnto).norm.integrable_sq
  have hp := hadm.one_lt_exp
  have hθ := hadm.coercivityConst_pos
  have hK := hadm.monotonicityConst_nonneg
  obtain ⟨Crem, _, Cs0, hCrem, _, hCs0, hest⟩ := regMoll_and_regCut_estimates hadm e d n
  let Eξ : ℝ := ∫ ω, ‖ξ ω‖ ^ 2 ∂P
  let Ef : ℝ := ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P
  have hEξ_nn : 0 ≤ Eξ := integral_nonneg fun _ ↦ sq_nonneg _
  have hEf_nn : 0 ≤ Ef := integral_nonneg fun ω ↦ setIntegral_nonneg measurableSet_Icc
    fun s hs ↦ hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  let CE : ℝ := Real.exp (2 * K * (T : ℝ)) * (Eξ + (1 + θ / 2) * Ef + (T : ℝ) * Crem)
  have hCE_nn : 0 ≤ CE := by positivity
  let CV : ℝ := if 2 < p then
      (2 * 2 ^ p / θ) * (Eξ + 2 * K * (T : ℝ) * CE + (1 + θ / 2) * Ef + (T : ℝ) * Crem)
    else ‖j‖ ^ p * ((T : ℝ) + (T : ℝ) * CE)
  have hCV_nn : 0 ≤ CV := by dsimp only [CV]; split_ifs <;> positivity
  let Cσ : ℝ := Cs0 * (Ef + CV + (T : ℝ) * CE + (T : ℝ))
  have hCσ_nn : 0 ≤ Cσ := by positivity
  let CS2 : ℝ := 2 * Eξ + 2 * (2 * K * (T : ℝ) * CE + (1 + θ / 2) * Ef + (T : ℝ) * Crem) +
    18 ^ 2 * Cσ
  have hCS2_nn : 0 ≤ CS2 := by positivity
  refine ⟨CE, CV, Cσ, CS2, hCE_nn, hCV_nn, hCσ_nn, hCS2_nn, ?_⟩
  intro m M C0 hM hC0 X I hX hI hb_prog hb_bd hrep
  have hX0_ae : ∀ᵐ ω ∂P, X 0 ω = ξ ω := hrep.mono fun ω hω ↦ by
    have h0 := hω 0 bot_le
    rw [hI.eval_zero ω, add_zero, NNReal.coe_zero, setIntegral_Icc_zero, add_zero] at h0
    exact h0
  have hrep0 : ∀ᵐ ω ∂P, ∀ r ≤ T, X r ω = X 0 ω + (∫ s in Icc (0 : ℝ) r,
      regCutDrift ι hadm.injective_embed d n A p θ f m M s.toNNReal ω (X s.toNNReal ω)) +
      I r ω := by
    filter_upwards [hrep, hX0_ae] with ω hω h0 r hr
    rw [h0]; exact hω r hr
  have hcoer : ∀ s ≤ T, ∀ ω, ∀ x : Hn,
      2 * ⟪regCutDrift ι hadm.injective_embed d n A p θ f m M s ω x, x⟫_ℝ +
        (regCutDiff e ι hadm.injective_embed d n B f m M s ω x).hilbertSchmidtNorm ^ 2 +
        radialCutoff M ‖x‖ *
          (if 2 < p then (θ / (2 * 2 ^ p)) * ‖j x‖ ^ p else 0) ≤
        2 * K * ‖x‖ ^ 2 + (1 + θ / 2) * f s ω + Crem :=
    fun s hs ω x ↦ (hest m s hs ω x).2.1 M
  have hCE : ∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ CE :=
    galerkinTruncated_CE_bound hadm e d n m hC0 hCrem hcoer hX hI hb_prog hb_bd hX0_ae hrep0
  have hEX_int : ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖X s.toNNReal ω‖ ^ 2) ∂P ≤ (T : ℝ) * CE := by
    obtain ⟨hX_sq_prog, hX_sq_ae, hX_sq_int⟩ := hasContinuousSupMoment_norm_sq_integrable hX
    obtain ⟨_, hX_sq_int_s, hX_sq_swap⟩ := integral_setIntegral_swap_nonneg hX_sq_prog
      (fun _ _ _ ↦ sq_nonneg _) hX_sq_ae hX_sq_int
    rw [hX_sq_swap]
    calc ∫ s in Icc (0 : ℝ) T, (∫ ω, ‖X s.toNNReal ω‖ ^ 2 ∂P)
        ≤ ∫ _ in Icc (0 : ℝ) T, CE :=
          setIntegral_mono_on hX_sq_int_s (integrableOn_const measure_Icc_lt_top.ne)
            measurableSet_Icc fun s hs ↦ hCE s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      _ = (T : ℝ) * CE := setIntegral_Icc_const T CE
  obtain ⟨hCV, hCσ⟩ := galerkinTruncated_CV_Csigma_bound hadm e d n m hM hC0 hCs0 hcoer
    (fun s hs ω x ↦ (hest m s hs ω x).2.2.2) hX hI hb_prog hb_bd hX0_ae hrep0 hEX_int
  have hCS2 := galerkinTruncated_CS2_bound hadm e d n m hC0 hCrem hcoer hξ_sq_int hX hI
    hb_prog hb_bd hX0_ae hrep0 hEX_int hCσ
  exact ⟨hCE, hCV, hCσ, hCS2⟩

/-- **Stopped pathwise uniqueness** between two radially cut-off solutions `(X₁, I₁)` (cutoff `M₁`)
and `(X₂, I₂)` (cutoff `M₂ ≥ M₁ > 0`) for the same mollification index `m` up to the joint first
hitting time `τ = min τ_{M₁}(X₁) τ_{M₁}(X₂)`. -/
theorem galerkinTruncated_stopped_eq
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {ι : V →L[ℝ] H} {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    (e : HilbertBasis κ ℝ U) (d : ℕ → V) (n m : ℕ)
    {M₁ M₂ C₁ C₂ : ℝ} (_hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {ξ : Ω → galerkinHilbert ι d n}
    {X₁ I₁ X₂ I₂ : ℝ≥0 → Ω → galerkinHilbert ι d n}
    (hX₁ : HasContinuousSupMoment ℱ P T 2 X₁)
    (hI₁ : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ regCutDiff e ι hadm.injective_embed d n B f m M₁ s ω (X₁ s ω)) I₁)
    (hb₁_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regCutDrift ι hadm.injective_embed d n A p θ f m M₁ s ω (X₁ s ω)))
    (hb₁_bd : ∀ s ≤ T, ∀ ω,
      ‖regCutDrift ι hadm.injective_embed d n A p θ f m M₁ s ω (X₁ s ω)‖ ≤ C₁)
    (hrep₁ : ∀ᵐ ω ∂P, ∀ t ≤ T, X₁ t ω = ξ ω + (∫ s in Icc (0 : ℝ) t,
      regCutDrift ι hadm.injective_embed d n A p θ f m M₁ s.toNNReal ω (X₁ s.toNNReal ω)) +
      I₁ t ω)
    (hX₂ : HasContinuousSupMoment ℱ P T 2 X₂)
    (hI₂ : IsCylindricalHSWienerIntegral ℱ P β e T
      (fun s ω ↦ regCutDiff e ι hadm.injective_embed d n B f m M₂ s ω (X₂ s ω)) I₂)
    (hb₂_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ regCutDrift ι hadm.injective_embed d n A p θ f m M₂ s ω (X₂ s ω)))
    (hb₂_bd : ∀ s ≤ T, ∀ ω,
      ‖regCutDrift ι hadm.injective_embed d n A p θ f m M₂ s ω (X₂ s ω)‖ ≤ C₂)
    (hrep₂ : ∀ᵐ ω ∂P, ∀ t ≤ T, X₂ t ω = ξ ω + (∫ s in Icc (0 : ℝ) t,
      regCutDrift ι hadm.injective_embed d n A p θ f m M₂ s.toNNReal ω (X₂ s.toNNReal ω)) +
      I₂ t ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      X₁ (min t (min (firstHitTime T M₁ X₁ ω) (firstHitTime T M₁ X₂ ω))) ω =
        X₂ (min t (min (firstHitTime T M₁ X₁ ω) (firstHitTime T M₁ X₂ ω))) ω := by
  let hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let Hn := galerkinHilbert ι d n
  let τ₁ : Ω → ℝ≥0 := firstHitTime T M₁ X₁
  let τ₂ : Ω → ℝ≥0 := firstHitTime T M₁ X₂
  let τ : Ω → ℝ≥0 := fun ω ↦ min (τ₁ ω) (τ₂ ω)
  have hτ_le : ∀ ω, τ ω ≤ T := fun ω ↦ (min_le_left _ _).trans (firstHitTime_le T M₁ X₁ ω)
  have hτ₁_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ₁ ω ≤ t} := fun t ht ↦
    measurableSet_firstHitTime_le ht M₁ (fun _ hs ↦ hX₁.stronglyAdapted hs) hX₁.continuousOn_path
  have hτ₂_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ₂ ω ≤ t} := fun t ht ↦
    measurableSet_firstHitTime_le ht M₁ (fun _ hs ↦ hX₂.stronglyAdapted hs) hX₂.continuousOn_path
  have hτ_stop : ∀ t ≤ T, MeasurableSet[ℱ t] {ω | τ ω ≤ t} := fun t ht ↦
    measurableSet_min_stop_le ht hτ₁_stop hτ₂_stop
  let X₁τ : ℝ≥0 → Ω → Hn := fun t ω ↦ X₁ (min t (τ ω)) ω
  let X₂τ : ℝ≥0 → Ω → Hn := fun t ω ↦ X₂ (min t (τ ω)) ω
  let Y : ℝ≥0 → Ω → Hn := fun t ω ↦ X₁τ t ω - X₂τ t ω
  let bdiff : ℝ≥0 → Ω → Hn := fun s ω ↦
    if s ≤ τ ω then
      regCutDrift ι hadm.injective_embed d n A p θ f m M₁ s ω (X₁ s ω) -
        regCutDrift ι hadm.injective_embed d n A p θ f m M₂ s ω (X₂ s ω)
    else 0
  let σdiff : ℝ≥0 → Ω → (U →L[ℝ] Hn) := fun s ω ↦
    if s ≤ τ ω then
      regCutDiff e ι hadm.injective_embed d n B f m M₁ s ω (X₁ s ω) -
        regCutDiff e ι hadm.injective_embed d n B f m M₂ s ω (X₂ s ω)
    else 0
  let Idiff : ℝ≥0 → Ω → Hn := fun t ω ↦ I₁ (min t (τ ω)) ω - I₂ (min t (τ ω)) ω
  have hIdiff : IsCylindricalHSWienerIntegral ℱ P β e T σdiff Idiff :=
    (hI₁.wSub hβ hI₂).stopped hβ hτ_le hτ_stop
  have hstop_sup {Z : ℝ≥0 → Ω → Hn} (hZ : HasContinuousSupMoment ℱ P T 2 Z) :
      HasContinuousSupMoment ℱ P T 2 (fun t ω ↦ Z (min t (τ ω)) ω) := by
    have hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ Z (min t (τ ω)) ω) := by
      intro t ht
      have hmin_meas : @Measurable Ω ℝ≥0 (ℱ t) _ (fun ω ↦ min t (τ ω)) := by
        rw [BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ≥0)]
        refine @measurable_generateFrom Ω ℝ≥0 (ℱ t) _ _ fun s hs ↦ ?_
        rcases hs with ⟨u, rfl⟩
        by_cases hut : t ≤ u
        · have : (fun ω ↦ min t (τ ω)) ⁻¹' Iic u = univ := by
            ext ω; simp [(min_le_left t (τ ω)).trans hut]
          rw [this]; exact MeasurableSet.univ
        · have hu : u < t := lt_of_not_ge hut
          have : (fun ω ↦ min t (τ ω)) ⁻¹' Iic u = {ω | τ ω ≤ u} := by
            ext ω
            simp only [mem_preimage, mem_Iic, min_le_iff, mem_ofPred_eq]
            exact ⟨fun h ↦ h.resolve_left (not_le_of_gt hu), Or.inr⟩
          rw [this]
          exact ℱ.mono hu.le _ (hτ_stop u (hu.le.trans ht))
      let ψ : Ω → Iic t × Ω := fun ω ↦ (⟨min t (τ ω), min_le_left _ _⟩, ω)
      have hψ : @Measurable Ω (Iic t × Ω) (ℱ t) (Subtype.instMeasurableSpace.prod (ℱ t)) ψ :=
        hmin_meas.subtype_mk.prodMk measurable_id
      exact (hZ.isStronglyProgressiveOn t ht).comp_measurable hψ
    have hcont (ω : Ω) : ContinuousOn (fun t : ℝ≥0 ↦ Z (min t (τ ω)) ω) (Iic T) :=
      (hZ.continuousOn_path ω).comp (continuous_id.min continuous_const).continuousOn
        fun _ _ ↦ (min_le_right _ _).trans (hτ_le ω)
    refine ⟨hadapt, hcont, ?_⟩
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Z (min t (τ ω)) ω‖) '' Iic T)) P :=
      (measurable_sSup_norm_image_Iic (fun t ht ↦ (hadapt t ht).mono (ℱ.le t))
        hcont).aestronglyMeasurable
    refine hZ.memLp_sSup_norm.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg (T := T) (fun t ↦ Z (min t (τ ω)) ω))]
    refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨t, _, rfl⟩
    exact norm_le_sSup_image_Iic ((min_le_right _ _).trans (hτ_le ω)) (hZ.continuousOn_path ω)
  have hY : HasContinuousSupMoment ℱ P T 2 Y := (hstop_sup hX₁).sub (hstop_sup hX₂)
  have hbdiff_prog : IsStronglyProgressiveOn ℱ T bdiff :=
    isStronglyProgressiveOn_indicator_le_stop
      (fun t ht ↦ (hb₁_prog t ht).sub (hb₂_prog t ht)) hτ_stop
  have hbdiff_bd : ∀ s ≤ T, ∀ ω, ‖bdiff s ω‖ ≤ C₁ + C₂ := fun s hs ω ↦ by
    dsimp only [bdiff]
    split_ifs
    · exact (norm_sub_le _ _).trans (add_le_add (hb₁_bd s hs ω) (hb₂_bd s hs ω))
    · rw [norm_zero]; exact add_nonneg hC₁ hC₂
  have hbdiff_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ bdiff s.toNNReal ω) (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦
      (integrableOn_const (C := C₁ + C₂) measure_Icc_lt_top.ne).mono'
        (stronglyMeasurable_eval_of_progressive hbdiff_prog ω)
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
          hbdiff_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
  have hbY_int :=
    integrable_integral_abs_inner_bounded (add_nonneg hC₁ hC₂) hY hbdiff_prog hbdiff_bd
  have hY0_ae : ∀ᵐ ω ∂P, Y 0 ω = 0 := by
    filter_upwards [hrep₁, hrep₂] with ω h1 h2
    have e1 := h1 0 bot_le
    have e2 := h2 0 bot_le
    rw [hI₁.eval_zero ω, add_zero, NNReal.coe_zero, setIntegral_Icc_zero, add_zero] at e1
    rw [hI₂.eval_zero ω, add_zero, NNReal.coe_zero, setIntegral_Icc_zero, add_zero] at e2
    dsimp only [Y, X₁τ, X₂τ]
    rw [zero_min, e1, e2, sub_self]
  have hrepY : ∀ᵐ ω ∂P, ∀ r ≤ T,
      Y r ω = Y 0 ω + (∫ s in Icc (0 : ℝ) r, bdiff s.toNNReal ω) + Idiff r ω := by
    filter_upwards [hrep₁, hrep₂, hY0_ae] with ω h1 h2 h0 r hr
    have hrτ : min r (τ ω) ≤ T := (min_le_left r (τ ω)).trans hr
    have e1 := h1 (min r (τ ω)) hrτ
    have e2 := h2 (min r (τ ω)) hrτ
    have hint1 : IntegrableOn (fun s : ℝ ↦
        regCutDrift ι hadm.injective_embed d n A p θ f m M₁ s.toNNReal ω (X₁ s.toNNReal ω))
        (Icc (0 : ℝ) (min r (τ ω) : ℝ≥0)) :=
      (integrableOn_const (C := C₁) measure_Icc_lt_top.ne).mono'
        ((stronglyMeasurable_eval_of_progressive hb₁_prog ω).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hrτ)) le_rfl))
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
          hb₁_bd s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hrτ) ω)
    have hint2 : IntegrableOn (fun s : ℝ ↦
        regCutDrift ι hadm.injective_embed d n A p θ f m M₂ s.toNNReal ω (X₂ s.toNNReal ω))
        (Icc (0 : ℝ) (min r (τ ω) : ℝ≥0)) :=
      (integrableOn_const (C := C₂) measure_Icc_lt_top.ne).mono'
        ((stronglyMeasurable_eval_of_progressive hb₂_prog ω).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hrτ)) le_rfl))
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦
          hb₂_bd s.toNNReal ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans hrτ) ω)
    have hsub_int : (∫ s in Icc (0 : ℝ) (min r (τ ω) : ℝ≥0),
          regCutDrift ι hadm.injective_embed d n A p θ f m M₁ s.toNNReal ω (X₁ s.toNNReal ω)) -
        (∫ s in Icc (0 : ℝ) (min r (τ ω) : ℝ≥0),
          regCutDrift ι hadm.injective_embed d n A p θ f m M₂ s.toNNReal ω (X₂ s.toNNReal ω)) =
        ∫ s in Icc (0 : ℝ) r, bdiff s.toNNReal ω := by
      rw [← integral_sub hint1 hint2, setIntegral_Icc_min_eq]
    rw [h0, zero_add]
    dsimp only [Y, X₁τ, X₂τ, Idiff]
    rw [e1, e2, ← hsub_int]
    abel
  have hσ_ae_s : ∀ᵐ r : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      Integrable (fun ω ↦ (σdiff r.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    (integral_setIntegral_swap_nonneg
      (isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hIdiff.isStronglyProgressiveOn
        (fun s hs ω ↦ hIdiff.isHilbertSchmidt hs ω))
      (fun _ _ _ ↦ sq_nonneg _) hIdiff.ae_integrableOn_hilbertSchmidtNorm_sq
      hIdiff.integrable_integral_hilbertSchmidtNorm_sq).1
  refine ae_forall_eq_zero_of_integral_norm_sq_eq_zero hY (fun t ht ↦ ?_) |>.mono
    fun ω hω t ht ↦ sub_eq_zero.mp (hω t ht)
  have hid := integral_exp_neg_mul_norm_sq_hilbert hβ ht K hY hbdiff_prog hbdiff_ae hbY_int
    hIdiff hrepY
  have hEY0 : ∫ ω, ‖Y 0 ω‖ ^ 2 ∂P = 0 :=
    integral_eq_zero_of_ae (hY0_ae.mono fun ω hω ↦ by simp [hω])
  rw [hEY0, sub_zero] at hid
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hnonpos : Real.exp (-K * (t : ℝ)) * (∫ ω, ‖Y t ω‖ ^ 2 ∂P) ≤ 0 := by
    rw [hid]
    refine setIntegral_nonpos_of_ae_restrict ?_
    have hgt0 : ∀ᵐ r : ℝ ∂volume.restrict (Icc (0 : ℝ) t), (0 : ℝ) < r := by
      have h0 : volume.restrict (Icc (0 : ℝ) t) ({0} : Set ℝ) = 0 := by
        rw [Measure.restrict_apply (MeasurableSet.singleton (0 : ℝ))]
        exact measure_mono_null inter_subset_left Real.volume_singleton
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_iff.mpr (show volume.restrict (Icc (0 : ℝ) t) {r | ¬ (r ≠ 0)} = 0 by
          simp [h0])] with r hr hne
      exact lt_of_le_of_ne hr.1 (Ne.symm hne)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hgt0,
      ae_restrict_of_ae_restrict_of_subset hsub hσ_ae_s] with r hr hrpos hσ_r
    have hrT : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hbi_r := integrable_eval_inner_bounded hY hbdiff_prog hbdiff_bd hrT
    have hYr : Integrable (fun ω ↦ ‖Y r.toNNReal ω‖ ^ 2) P :=
      (hY.memLp_eval hrT).norm.integrable_sq
    rw [← integral_const_mul, ← integral_sub (hbi_r.fun_add hσ_r) (hYr.const_mul K)]
    refine integral_nonpos_of_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hle : r.toNNReal ≤ τ ω
    · have hrnn_pos : (0 : ℝ≥0) < r.toNNReal := Real.toNNReal_pos.mpr hrpos
      have hτ₁_pos : 0 < τ₁ ω := hrnn_pos.trans_le (hle.trans (min_le_left _ _))
      have hτ₂_pos : 0 < τ₂ ω := hrnn_pos.trans_le (hle.trans (min_le_right _ _))
      have hnx₁ : ‖X₁ r.toNNReal ω‖ ≤ M₁ :=
        norm_le_of_le_firstHitTime_of_pos (hX₁.continuousOn_path ω) hτ₁_pos
          (hle.trans (min_le_left _ _))
      have hnx₂ : ‖X₂ r.toNNReal ω‖ ≤ M₂ :=
        (norm_le_of_le_firstHitTime_of_pos (hX₂.continuousOn_path ω) hτ₂_pos
          (hle.trans (min_le_right _ _))).trans hM₁₂
      have heq1 := regCut_eq_regMoll_of_norm_le e ι hadm.injective_embed d n A B p θ f m
        r.toNNReal ω hnx₁
      have heq2 := regCut_eq_regMoll_of_norm_le e ι hadm.injective_embed d n A B p θ f m
        r.toNNReal ω hnx₂
      have hYeq : Y r.toNNReal ω = X₁ r.toNNReal ω - X₂ r.toNNReal ω := by
        dsimp only [Y, X₁τ, X₂τ]; rw [min_eq_left hle]
      have hmon := regMoll_monotone hadm e d n m hrT ω (X₁ r.toNNReal ω) (X₂ r.toNNReal ω)
      dsimp only [bdiff, σdiff]
      simp only [hle, ↓reduceIte, heq1.1, heq1.2, heq2.1, heq2.2, hYeq]
      linarith
    · dsimp only [bdiff, σdiff]
      simp only [hle, ↓reduceIte, inner_zero_left, mul_zero,
        ContinuousLinearMap.hilbertSchmidtNorm_zero, zero_pow two_ne_zero, add_zero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg hadm.monotonicityConst_nonneg (sq_nonneg _))
  have hge0 : 0 ≤ ∫ ω, ‖Y t ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hle0 : ∫ ω, ‖Y t ω‖ ^ 2 ∂P ≤ 0 :=
    nonpos_of_mul_nonpos_right hnonpos (Real.exp_pos _)
  exact le_antisymm hle0 hge0

end GalerkinEnergy

end ProbabilityTheory
