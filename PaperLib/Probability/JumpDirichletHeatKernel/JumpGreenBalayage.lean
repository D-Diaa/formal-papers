module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpBalayageMeasure
import Mathlib.Topology.UrysohnsLemma

/-!
# Riesz–Hunt Balayage Kernel and Proof of `IsJumpHuntHeatKernel`

Establishes pointwise Green-potential balayage domination and interior reproduction for the
canonical pure-jump transition kernel `pCan hadm` via Tonelli's theorem, Fatou's lemma, and
Feller-style small-time concentration, and proves `isJumpHuntHeatKernel_pCan`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction CompactlySupported

namespace ProbabilityTheory

/-! ### 3. Pointwise Balayage Potential Bounds and `isJumpHuntHeatKernel_pCan` -/

section GreenBalayageProof

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private noncomputable def greenKernelENN (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x z : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, ENNReal.ofReal (pCan hadm t x z)

private lemma greenKernelENN_symm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    greenKernelENN hadm x z = greenKernelENN hadm z x := by
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [pCan_symm hadm t x z]

private lemma measurable_greenKernelENN (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      greenKernelENN hadm q.1 q.2) := by
  have hm : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ ↦
      ENNReal.ofReal (pCan hadm p.2 p.1.1 p.1.2)) :=
    ENNReal.continuous_ofReal.measurable.comp ((measurable_pCan hadm).comp
      (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst))))
  exact hm.lintegral_prod_right'

private lemma measurable_greenKernelENN_right (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ greenKernelENN hadm x z) := by
  have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (pCan hadm p.2 x p.1)) :=
    ENNReal.continuous_ofReal.measurable.comp ((measurable_pCan hadm).comp
      (measurable_snd.prodMk ((measurable_const (a := x)).prodMk measurable_fst)))
  exact hm.lintegral_prod_right'

private lemma greenKernelENN_eq_of_ne (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) {x z : EuclideanSpace ℝ (Fin d)} (hxz : x ≠ z) :
    greenKernelENN hadm x z = ENNReal.ofReal (greenFunction (pCan hadm) x z) := by
  rw [greenKernelENN, greenFunction_apply]
  exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_pCan_Ioi hadm htrans hxz)
    (ae_of_all _ fun t ↦ pCan_nonneg hadm t x z)).symm

private lemma exists_Ioc_pCan_diag_lintegral_gt (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) (x : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    ∃ ε a : ℝ, 0 < ε ∧ ε < a ∧
      ENNReal.ofReal M < ∫⁻ t in Ioc ε a, ENNReal.ofReal (pCan hadm t x x) := by
  obtain ⟨c_diag, hc_diag, t₀, ht₀, hlow⟩ := pCan_diag_smallTime_lower hadm
  have hα_lt_d : α < (d : ℝ) := by
    by_cases hβ : β = 0
    · simpa [hβ] using htrans
    · exact hadm.alpha_lt_two.trans (by simpa [hβ] using htrans)
  have h1_le_exp : 1 ≤ (d : ℝ) / α := ((one_lt_div hadm.alpha_pos).mpr hα_lt_d).le
  let a : ℝ := min t₀ 1
  have ha_pos : 0 < a := lt_min ht₀ zero_lt_one
  have ha_le1 : a ≤ 1 := min_le_right t₀ 1
  let L : ℝ := max M 0
  have hL_nn : 0 ≤ L := le_max_right M 0
  let ε : ℝ := a * Real.exp (-(L / c_diag + 1))
  have hexp_lt : Real.exp (-(L / c_diag + 1)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [div_nonneg hL_nn hc_diag.le]
  have hε_pos : 0 < ε := mul_pos ha_pos (Real.exp_pos _)
  have hε_lt_a : ε < a := mul_lt_of_lt_one_right ha_pos hexp_lt
  refine ⟨ε, a, hε_pos, hε_lt_a, ?_⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc ε a) :=
    (continuousOn_id (s := Icc ε a)).inv₀ fun t ht ↦ ne_of_gt (hε_pos.trans_le ht.1)
  have hint_inv : IntegrableOn (fun t : ℝ ↦ c_diag * t⁻¹) (Ioc ε a) volume :=
    (hcont.intervalIntegrable_of_Icc hε_lt_a.le).1.const_mul c_diag
  have hIoc_eq : ∫ t in Ioc ε a, c_diag * t⁻¹ = L + c_diag := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hε_lt_a.le,
      integral_inv_of_pos hε_pos ha_pos]
    have hlog : Real.log (a / ε) = L / c_diag + 1 := by
      have hid : a / ε = Real.exp (L / c_diag + 1) := by
        dsimp only [ε]
        rw [div_mul_eq_div_div, div_self ha_pos.ne', one_div, Real.exp_neg, inv_inv]
      rw [hid, Real.log_exp]
    rw [hlog]; field_simp [hc_diag.ne']
  have hM_lt : ENNReal.ofReal M < ENNReal.ofReal (L + c_diag) :=
    ENNReal.ofReal_lt_ofReal_iff (by linarith [le_max_left M 0]) |>.mpr
      (by linarith [le_max_left M 0])
  refine hM_lt.trans_le ?_
  rw [← hIoc_eq, ofReal_integral_eq_lintegral_ofReal hint_inv]
  · refine setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun t ht ↦ ?_)
    have ht_pos : 0 < t := hε_pos.trans ht.1
    have ht_t0 : t ∈ Ioc 0 t₀ := ⟨ht_pos, ht.2.trans (min_le_left t₀ 1)⟩
    have hrpow_le : t⁻¹ ≤ t ^ (-(d : ℝ) / α) := by
      rw [← Real.rpow_neg_one t, neg_div]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos (ht.2.trans ha_le1)
        (by rw [neg_le_neg_iff]; exact h1_le_exp)
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hrpow_le hc_diag.le).trans
      (hlow ht_t0 x))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg hc_diag.le (inv_nonneg.mpr (hε_pos.trans ht.1).le)

private lemma greenKernelENN_diag_eq_top (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    greenKernelENN hadm x x = ⊤ := by
  by_contra hne
  obtain ⟨ε, a, hε_pos, _, hgt⟩ := exists_Ioc_pCan_diag_lintegral_gt hadm htrans x
    (greenKernelENN hadm x x).toReal
  have hsub : Ioc ε a ⊆ Ioi 0 := fun t ht ↦ hε_pos.trans ht.1
  have hle : ∫⁻ t in Ioc ε a, ENNReal.ofReal (pCan hadm t x x) ≤ greenKernelENN hadm x x :=
    lintegral_mono_set hsub
  have hbad := hgt.trans_le (hle.trans_eq (ENNReal.ofReal_toReal hne).symm)
  exact lt_irrefl _ hbad

private lemma volume_singleton_euclidean_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {z} = 0 := by
  let c₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hle : ∀ r : ℝ, 0 < r →
      (volume : Measure (EuclideanSpace ℝ (Fin d))) {z} ≤ ENNReal.ofReal (r ^ d * c₀) := by
    intro r hr
    calc (volume : Measure (EuclideanSpace ℝ (Fin d))) {z}
        ≤ volume (Metric.ball z r) :=
          measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr))
      _ = ENNReal.ofReal (volume.real (Metric.ball z r)) := by
          rw [Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      _ = ENNReal.ofReal (r ^ d * c₀) := by
          rw [volume_ball_eq_rpow_mul hadm.one_le_dim z hr.le]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹ ^ d * c₀))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ d) atTop (𝓝 0) := by
      have hd0 : d ≠ 0 := by have := hadm.one_le_dim; omega
      simpa [hd0] using tendsto_inv_nat_add_one.pow d
    have hmul0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ d * c₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using hpow.mul_const c₀
    have hlim' := (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hmul0
    rw [ENNReal.ofReal_zero] at hlim'
    exact hlim'
  have hle0 : (volume : Measure (EuclideanSpace ℝ (Fin d))) {z} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (eventually_atTop.mpr ⟨0, fun n _ ↦ hle (((n : ℝ) + 1)⁻¹) (by positivity)⟩)
  exact nonpos_iff_eq_zero.mp hle0

private lemma greenFunction_mul_cc_integrable (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    (z : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun w ↦ greenFunction (pCan hadm) z w * φ w) volume := by
  have hint_G : IntegrableOn (fun w ↦ greenFunction (pCan hadm) z w) (tsupport φ) volume :=
    integrableOn_greenFunction_pCan_compact hadm htrans φ.hasCompactSupport z
  have hm : AEStronglyMeasurable (fun w ↦ greenFunction (pCan hadm) z w * φ w) volume :=
    ((measurable_greenFunction_pCan hadm).comp
      (measurable_const.prodMk measurable_id) |>.mul
        φ.continuous.measurable).aestronglyMeasurable
  have hint_on : IntegrableOn (fun w ↦ greenFunction (pCan hadm) z w * φ w) (tsupport φ)
      volume := by
    refine (hint_G.const_mul ‖φ.toBoundedContinuousFunction‖).mono' hm.restrict ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (greenFunction_pCan_nonneg hadm z w),
      mul_comm ‖φ.toBoundedContinuousFunction‖]
    exact mul_le_mul_of_nonneg_left (c_c_abs_le_norm φ w) (greenFunction_pCan_nonneg hadm z w)
  have hind := hint_on.integrable_indicator (isClosed_tsupport _).measurableSet
  refine hind.congr (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)
  · simp [hw]
  · simp [hw, image_eq_zero_of_notMem_tsupport hw]

private lemma lintegral_greenKernelENN_mul_cc (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    (z : EuclideanSpace ℝ (Fin d)) (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ))
    (hφ_nn : ∀ w, 0 ≤ φ w) :
    ∫⁻ w, greenKernelENN hadm z w * ENNReal.ofReal (φ w) =
      ENNReal.ofReal (∫ w, greenFunction (pCan hadm) z w * φ w) := by
  have hae : (fun w ↦ greenKernelENN hadm z w * ENNReal.ofReal (φ w)) =ᵐ[volume]
      fun w ↦ ENNReal.ofReal (greenFunction (pCan hadm) z w * φ w) := by
    have hne : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), w ≠ z := by
      rw [ae_iff]
      simp only [ne_eq, Decidable.not_not, Set.ofPred_eq_eq_singleton]
      exact volume_singleton_euclidean_zero hadm z
    filter_upwards [hne] with w hw
    rw [greenKernelENN_eq_of_ne hadm htrans hw.symm,
      ENNReal.ofReal_mul (greenFunction_pCan_nonneg hadm z w)]
  rw [lintegral_congr_ae hae]
  exact (ofReal_integral_eq_lintegral_ofReal (greenFunction_mul_cc_integrable hadm htrans z φ)
    (ae_of_all _ fun w ↦ mul_nonneg (greenFunction_pCan_nonneg hadm z w) (hφ_nn w))).symm

private lemma lintegral_H_mul (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    (ν : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (φ : C_c(EuclideanSpace ℝ (Fin d), ℝ)) (hφ_nn : ∀ w, 0 ≤ φ w) :
    ∫⁻ w, (∫⁻ z, greenKernelENN hadm w z ∂(ν : Measure (EuclideanSpace ℝ (Fin d)))) *
        ENNReal.ofReal (φ w) =
      ENNReal.ofReal (∫ z, (∫ w, greenFunction (pCan hadm) z w * φ w)
        ∂(ν : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have h1 : ∫⁻ w, (∫⁻ z, greenKernelENN hadm w z ∂(ν : Measure (EuclideanSpace ℝ (Fin d)))) *
      ENNReal.ofReal (φ w) =
      ∫⁻ w, ∫⁻ z, greenKernelENN hadm w z * ENNReal.ofReal (φ w)
        ∂(ν : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
    exact (lintegral_mul_const _ (measurable_greenKernelENN_right hadm w)).symm
  have hm : AEMeasurable (Function.uncurry fun w z : EuclideanSpace ℝ (Fin d) ↦
      greenKernelENN hadm w z * ENNReal.ofReal (φ w))
      (volume.prod (ν : Measure (EuclideanSpace ℝ (Fin d)))) :=
    (((measurable_greenKernelENN hadm).mul
      (ENNReal.continuous_ofReal.measurable.comp
        (φ.continuous.measurable.comp measurable_fst)))).aemeasurable
  rw [h1, lintegral_lintegral_swap hm]
  have h2 : ∫⁻ z, (∫⁻ w, greenKernelENN hadm w z * ENNReal.ofReal (φ w))
      ∂(ν : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ z, ENNReal.ofReal (∫ w, greenFunction (pCan hadm) z w * φ w)
        ∂(ν : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine lintegral_congr_ae (ae_of_all _ fun z ↦ ?_)
    change ∫⁻ w, greenKernelENN hadm w z * ENNReal.ofReal (φ w) = _
    simp_rw [greenKernelENN_symm hadm _ z]
    exact lintegral_greenKernelENN_mul_cc hadm htrans z φ hφ_nn
  rw [h2]
  exact (ofReal_integral_eq_lintegral_ofReal ((greenPotentialBCF hadm htrans φ).integrable _)
    (ae_of_all _ fun z ↦ integral_nonneg fun w ↦
      mul_nonneg (greenFunction_pCan_nonneg hadm z w) (hφ_nn w))).symm

private lemma exists_cc_bump_integral_one (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    ∃ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      (∀ z, 0 ≤ φ z) ∧ tsupport φ ⊆ Metric.ball x r ∧ ∫ z, φ z = 1 := by
  obtain ⟨χ, hχ1, hχ_comp, hχ_sub, hχ_bd⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton (x := x)) Metric.isOpen_ball
    (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr))
  have hχx : χ x = 1 := hχ1 (Set.mem_singleton x)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp χ.continuous.continuousAt
    (1 / 2 : ℝ) (by norm_num)
  have hint_χ : Integrable χ volume :=
    χ.continuous.integrable_of_hasCompactSupport (hasCompactSupport_def.mpr hχ_comp)
  have hvol_pos : 0 < volume.real (Metric.ball x δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x hδ_pos).ne' measure_ball_lt_top.ne
  have hI_pos : 0 < ∫ z, χ z := by
    have h1 : (1 / 2 : ℝ) * volume.real (Metric.ball x δ) ≤ ∫ z in Metric.ball x δ, χ z := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_χ.integrableOn
        Metric.isOpen_ball.measurableSet fun z hz ↦ ?_
      have hdist := hδ_ball (Metric.mem_ball.mp hz)
      rw [hχx, Real.dist_eq] at hdist
      linarith [(abs_lt.mp hdist).1]
    have h2 : ∫ z in Metric.ball x δ, χ z ≤ ∫ z, χ z :=
      setIntegral_le_integral hint_χ (ae_of_all _ fun z ↦ (hχ_bd z).1)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hvol_pos]
  let I : ℝ := ∫ z, χ z
  have hsupp_sub : Function.support (fun z ↦ I⁻¹ * χ z) ⊆ tsupport χ := by
    intro z hz
    refine subset_tsupport _ ?_
    simp only [Function.mem_support, ne_eq, mul_eq_zero] at hz ⊢
    exact fun h ↦ hz (Or.inr h)
  have hcomp_φ : HasCompactSupport (fun z ↦ I⁻¹ * χ z) :=
    HasCompactSupport.of_support_subset_isCompact hχ_comp hsupp_sub
  refine ⟨⟨⟨fun z ↦ I⁻¹ * χ z, continuous_const.mul χ.continuous⟩, hcomp_φ⟩,
    fun z ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le) (hχ_bd z).1, ?_, ?_⟩
  · exact (closure_minimal hsupp_sub (isClosed_tsupport _)).trans hχ_sub
  · change ∫ z, I⁻¹ * χ z = 1
    rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']

private lemma tendsto_integral_mul_bump {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf_cont : ContinuousAt f x)
    {r : ℕ → ℝ} (hr_lim : Tendsto r atTop (𝓝 0))
    {φ : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ)}
    (hφ_nn : ∀ k z, 0 ≤ φ k z) (hφ_supp : ∀ k, tsupport (φ k) ⊆ Metric.ball x (r k))
    (hφ_int : ∀ k, ∫ z, φ k z = 1)
    (hf_int : ∀ k, Integrable (fun w ↦ f w * φ k w) volume) :
    Tendsto (fun k ↦ ∫ w, f w * φ k w) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hr_lim) δ hδ_pos)
  rw [eventually_atTop]
  refine ⟨K, fun k hk ↦ ?_⟩
  have hrk : r k < δ := by
    have := hK k hk
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hφ_integrable : Integrable (fun w ↦ φ k w) volume :=
    (φ k).continuous.integrable_of_hasCompactSupport (φ k).hasCompactSupport
  have hdiff_int : Integrable (fun w ↦ (f w - f x) * φ k w) volume := by
    have : (fun w ↦ (f w - f x) * φ k w) = fun w ↦ f w * φ k w - f x * φ k w := by
      ext w; ring
    rw [this]
    exact (hf_int k).sub (hφ_integrable.const_mul (f x))
  have hsub : (∫ w, f w * φ k w) - f x = ∫ w, (f w - f x) * φ k w := by
    have hfx : f x = ∫ w, f x * φ k w := by
      rw [integral_const_mul, hφ_int k, mul_one]
    nth_rw 1 [hfx]
    rw [← integral_sub (hf_int k) (hφ_integrable.const_mul (f x))]
    congr 1; ext w; ring
  rw [Real.dist_eq, hsub]
  have hbd_norm : |∫ w, (f w - f x) * φ k w| ≤ ∫ w, (ε / 2) * φ k w := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (integral_mono hdiff_int.norm (hφ_integrable.const_mul (ε / 2)) fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn k w)]
    by_cases hw : w ∈ Metric.ball x δ
    · have hfx_w : |f w - f x| ≤ ε / 2 := (Real.dist_eq _ _ ▸ hδ (Metric.mem_ball.mp hw)).le
      exact mul_le_mul_of_nonneg_right hfx_w (hφ_nn k w)
    · have hw_not : w ∉ tsupport (φ k : EuclideanSpace ℝ (Fin d) → ℝ) := fun hmem ↦
        hw (Metric.ball_subset_ball hrk.le (hφ_supp k hmem))
      simp [image_eq_zero_of_notMem_tsupport hw_not]
  have hε_int : ∫ w, (ε / 2) * φ k w = ε / 2 := by rw [integral_const_mul, hφ_int k, mul_one]
  linarith

private lemma greenKernelENN_chapman_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {t : ℝ} (ht : 0 < t) (x z : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ w, ENNReal.ofReal (pCan hadm t x w) * greenKernelENN hadm w z ≤
      greenKernelENN hadm x z := by
  have h1 : ∫⁻ w, ENNReal.ofReal (pCan hadm t x w) * greenKernelENN hadm w z =
      ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal (pCan hadm t x w) * ENNReal.ofReal (pCan hadm s w z) := by
    refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
    exact (lintegral_const_mul _ ((measurable_pCan hadm).comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const)) |>
        ENNReal.continuous_ofReal.measurable.comp)).symm
  have hm : AEMeasurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (s : ℝ) ↦
      ENNReal.ofReal (pCan hadm t x w) * ENNReal.ofReal (pCan hadm s w z))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ENNReal.ofReal (pCan hadm t x p.1)) :=
      ENNReal.continuous_ofReal.measurable.comp ((measurable_pCan hadm).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ENNReal.ofReal (pCan hadm p.2 p.1 z)) :=
      ENNReal.continuous_ofReal.measurable.comp ((measurable_pCan hadm).comp
        (measurable_snd.prodMk (measurable_fst.prodMk measurable_const)))
    exact (hm1.mul hm2).aemeasurable
  rw [h1, lintegral_lintegral_swap hm]
  have h2 : ∫⁻ s in Ioi (0 : ℝ),
      ∫⁻ w, ENNReal.ofReal (pCan hadm t x w) * ENNReal.ofReal (pCan hadm s w z) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (pCan hadm (t + s) x z) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have heq : (fun w ↦ ENNReal.ofReal (pCan hadm t x w) * ENNReal.ofReal (pCan hadm s w z)) =
        fun w ↦ ENNReal.ofReal (pCan hadm t x w * pCan hadm s w z) := by
      ext w; rw [ENNReal.ofReal_mul (pCan_nonneg hadm t x w)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (pCan_chapman_integrable hadm ht hs.out x z)
      (ae_of_all _ fun w ↦ mul_nonneg (pCan_nonneg hadm t x w) (pCan_nonneg hadm s w z)),
      pCan_chapman hadm ht hs.out x z]
  rw [h2]
  have h3 : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (pCan hadm (t + s) x z) =
      ∫⁻ u in Ioi t, ENNReal.ofReal (pCan hadm u x z) := by
    let f : ℝ → ℝ≥0∞ := (Ioi t).indicator fun u ↦ ENNReal.ofReal (pCan hadm u x z)
    have hf_meas : Measurable f :=
      (ENNReal.continuous_ofReal.measurable.comp
        (measurable_pCan_time hadm x z)).indicator measurableSet_Ioi
    have hcomp : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (pCan hadm (t + s) x z) =
        ∫⁻ s, f (t + s) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae (ae_of_all _ fun s ↦ ?_)
      by_cases hs : 0 < s
      · have hts : t < t + s := by linarith
        simp [f, hs, hts]
      · have hnts : ¬ t < t + s := by linarith
        simp [f, hs, hnts]
    rw [hcomp, (measurePreserving_add_left volume t).lintegral_comp hf_meas]
    exact lintegral_indicator measurableSet_Ioi _
  rw [h3]
  exact lintegral_mono_set (Ioi_subset_Ioi ht.le)

private lemma balayage_diag_liminf (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    (x : EuclideanSpace ℝ (Fin d))
    {r : ℕ → ℝ} (hr_lim : Tendsto r atTop (𝓝 0))
    {φ : ℕ → C_c(EuclideanSpace ℝ (Fin d), ℝ)}
    (hφ_nn : ∀ k z, 0 ≤ φ k z) (hφ_supp : ∀ k, tsupport (φ k) ⊆ Metric.ball x (r k))
    (hφ_int : ∀ k, ∫ z, φ k z = 1) :
    greenKernelENN hadm x x ≤
      liminf (fun k ↦ ∫⁻ w, greenKernelENN hadm x w * ENNReal.ofReal (φ k w)) atTop := by
  let I : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ w, greenKernelENN hadm x w * ENNReal.ofReal (φ k w)
  rw [greenKernelENN_diag_eq_top hadm htrans x, top_le_iff, eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨ε, a, hε_pos, hε_lt_a, hgt⟩ :=
    exists_Ioc_pCan_diag_lintegral_gt hadm htrans x c.toReal
  have hJ_le : ∀ k, ∫⁻ t in Ioc ε a,
      (∫⁻ w, ENNReal.ofReal (pCan hadm t x w * φ k w)) ≤ I k := by
    intro k
    have hm_t : AEMeasurable (Function.uncurry fun (w : EuclideanSpace ℝ (Fin d)) (t : ℝ) ↦
        ENNReal.ofReal (pCan hadm t x w) * ENNReal.ofReal (φ k w))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      ((ENNReal.continuous_ofReal.measurable.comp ((measurable_pCan hadm).comp
        (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))).mul
        (ENNReal.continuous_ofReal.measurable.comp
          ((φ k).continuous.measurable.comp measurable_fst))).aemeasurable
    have hI_swap : I k = ∫⁻ t in Ioi (0 : ℝ),
        ∫⁻ w, ENNReal.ofReal (pCan hadm t x w * φ k w) := by
      have h1 : I k = ∫⁻ w, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (pCan hadm t x w) * ENNReal.ofReal (φ k w) := by
        refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
        exact (lintegral_mul_const _ (ENNReal.continuous_ofReal.measurable.comp
          (measurable_pCan_time hadm x w))).symm
      rw [h1, lintegral_lintegral_swap hm_t]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ lintegral_congr_ae
        (ae_of_all _ fun w ↦ (ENNReal.ofReal_mul (pCan_nonneg hadm t x w)).symm)
    rw [hI_swap]
    exact lintegral_mono_set (fun t ht ↦ hε_pos.trans ht.1)
  have hJ_lim : ∀ t ∈ Ioc ε a,
      Tendsto (fun k ↦ ∫⁻ w, ENNReal.ofReal (pCan hadm t x w * φ k w)) atTop
        (𝓝 (ENNReal.ofReal (pCan hadm t x x))) := by
    intro t ht
    have ht_pos : 0 < t := hε_pos.trans ht.1
    have hcont_t : ContinuousAt (fun w ↦ pCan hadm t x w) x := by
      have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ (Set.univ ×ˢ Set.univ :
          Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) :=
        isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)
      have hpt : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) ↦ pCan hadm q.1 q.2.1 q.2.2) (t, x, x) :=
        (continuousOn_pCan hadm).continuousAt
          (hopen.mem_nhds ⟨ht_pos, Set.mem_univ x, Set.mem_univ x⟩)
      have hsub : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ (t, x, w)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      exact ContinuousAt.comp (x := x)
        (g := fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          pCan hadm q.1 q.2.1 q.2.2)
        (f := fun w : EuclideanSpace ℝ (Fin d) ↦ (t, x, w))
        hpt hsub.continuousAt
    have hint_t : ∀ k, Integrable (fun w ↦ pCan hadm t x w * φ k w) volume := fun k ↦ by
      refine ((pCan_integrable hadm ht_pos x).const_mul
        ‖(φ k).toBoundedContinuousFunction‖).mono'
        (((measurable_pCan hadm).comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).mul
          (φ k).continuous.measurable).aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm t x w),
        mul_comm ‖(φ k).toBoundedContinuousFunction‖]
      exact mul_le_mul_of_nonneg_left (c_c_abs_le_norm (φ k) w) (pCan_nonneg hadm t x w)
    have hlim_real := tendsto_integral_mul_bump hcont_t hr_lim hφ_nn hφ_supp hφ_int hint_t
    have hlim_enn := (ENNReal.continuous_ofReal.continuousAt).tendsto.comp hlim_real
    refine hlim_enn.congr fun k ↦ ?_
    exact ofReal_integral_eq_lintegral_ofReal (hint_t k)
      (ae_of_all _ fun w ↦ mul_nonneg (pCan_nonneg hadm t x w) (hφ_nn k w))
  have hc_eq : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne).symm
  rw [hc_eq]
  refine hgt.trans_le ?_
  have hmeas_J : ∀ k, Measurable (fun t ↦ ∫⁻ w, ENNReal.ofReal (pCan hadm t x w * φ k w)) := by
    intro k
    have hm_w : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (pCan hadm p.1 x p.2 * φ k p.2)) :=
      ENNReal.continuous_ofReal.measurable.comp (((measurable_pCan hadm).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
        ((φ k).continuous.measurable.comp measurable_snd))
    exact hm_w.lintegral_prod_right'
  have hfat : ∫⁻ (t : ℝ) in Ioc ε a,
        liminf (fun k ↦ ∫⁻ w, ENNReal.ofReal (pCan hadm t x w * φ k w)) atTop ≤
      liminf (fun k ↦ ∫⁻ (t : ℝ) in Ioc ε a,
        ∫⁻ w, ENNReal.ofReal (pCan hadm t x w * φ k w)) atTop :=
    lintegral_liminf_le (μ := volume.restrict (Ioc ε a)) hmeas_J
  have hcongr_t : ∫⁻ (t : ℝ) in Ioc ε a, ENNReal.ofReal (pCan hadm t x x) =
      ∫⁻ (t : ℝ) in Ioc ε a,
        liminf (fun k ↦ ∫⁻ w, ENNReal.ofReal (pCan hadm t x w * φ k w)) atTop := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    exact (hJ_lim t ht).liminf_eq.symm
  rw [hcongr_t]
  exact hfat.trans (liminf_le_liminf (Eventually.of_forall hJ_le) (by isBoundedDefault))

private lemma continuousAt_greenFunction_right (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {z x : EuclideanSpace ℝ (Fin d)} (hzx : z ≠ x) :
    ContinuousAt (fun w ↦ greenFunction (pCan hadm) z w) x := by
  have hmem : {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | q.1 ≠ q.2} ∈
      𝓝 (z, x) := by
    refine Filter.mem_of_superset
      (Metric.ball_mem_nhds (z, x) (half_pos (dist_pos.mpr hzx))) fun q hq hEq ↦ ?_
    have hlt : dist q (z, x) < dist z x / 2 := Metric.mem_ball.mp hq
    rw [Prod.dist_eq, max_lt_iff] at hlt
    dsimp only at hlt
    rw [hEq] at hlt
    have htri : dist z x ≤ dist z q.2 + dist q.2 x := dist_triangle z q.2 x
    rw [dist_comm z q.2] at htri
    linarith [hlt.1, hlt.2]
  exact ((continuousOn_greenFunction_pCan_offDiag hadm htrans).continuousAt
    (x := (z, x)) hmem).comp (continuous_const.prodMk continuous_id).continuousAt

private lemma balayage_H_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    (y : EuclideanSpace ℝ (Fin d))
    (νFm : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (hν_le : ∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) →
      ∫ z, (∫ w, greenFunction (pCan hadm) z w * φ w) ∂(νFm : Measure _) ≤
        ∫ w, greenFunction (pCan hadm) y w * φ w)
    {x : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ∫⁻ z, greenKernelENN hadm x z ∂(νFm : Measure _) ≤
      ENNReal.ofReal (greenFunction (pCan hadm) x y) := by
  let r : ℕ → ℝ := fun k ↦ min (dist x y / 2) (((k : ℝ) + 1)⁻¹)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ lt_min (half_pos (dist_pos.mpr hxy)) (by positivity)
  have hbump := fun k : ℕ ↦ exists_cc_bump_integral_one x (hr_pos k)
  choose φ hφ_nn hφ_supp hφ_int using hbump
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have h0 : min (dist x y / 2) 0 = 0 := min_eq_right (half_pos (dist_pos.mpr hxy)).le
    simpa only [h0] using (tendsto_const_nhds (x := dist x y / 2)).min tendsto_inv_nat_add_one
  let I : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun k z ↦ ∫⁻ w, greenKernelENN hadm z w * ENNReal.ofReal (φ k w)
  have hI_meas : ∀ k, Measurable (I k) := fun k ↦ by
    have heq : I k = fun z ↦ ENNReal.ofReal (∫ w, greenFunction (pCan hadm) z w * φ k w) := by
      ext z; exact lintegral_greenKernelENN_mul_cc hadm htrans z (φ k) (hφ_nn k)
    rw [heq]
    exact ENNReal.continuous_ofReal.measurable.comp
      (continuous_and_bounded_greenPotential hadm htrans (φ k).hasCompactSupport
        (φ k).continuous).1.measurable
  have hlim_y : Tendsto (fun k ↦ ∫ w, greenFunction (pCan hadm) y w * φ k w) atTop
      (𝓝 (greenFunction (pCan hadm) y x)) := by
    have hcont : ContinuousAt (fun w ↦ greenFunction (pCan hadm) y w) x :=
      continuousAt_greenFunction_right hadm htrans hxy.symm
    exact tendsto_integral_mul_bump hcont hr_lim hφ_nn hφ_supp hφ_int
      (fun k ↦ greenFunction_mul_cc_integrable hadm htrans y (φ k))
  have hI_int_le : ∀ k, ∫⁻ z, I k z ∂(νFm : Measure _) ≤
      ENNReal.ofReal (∫ w, greenFunction (pCan hadm) y w * φ k w) := fun k ↦ by
    have hswap := lintegral_H_mul hadm htrans νFm (φ k) (hφ_nn k)
    have hcongr : ∫⁻ z, I k z ∂(νFm : Measure _) =
        ENNReal.ofReal (∫ z, (∫ w, greenFunction (pCan hadm) z w * φ k w) ∂(νFm : Measure _)) := by
      have heq : (fun z ↦ I k z) =
          fun z ↦ ENNReal.ofReal (∫ w, greenFunction (pCan hadm) z w * φ k w) := by
        ext z; exact lintegral_greenKernelENN_mul_cc hadm htrans z (φ k) (hφ_nn k)
      rw [heq]
      exact (ofReal_integral_eq_lintegral_ofReal
        ((greenPotentialBCF hadm htrans (φ k)).integrable _)
        (ae_of_all _ fun z ↦ integral_nonneg fun w ↦
          mul_nonneg (greenFunction_pCan_nonneg hadm z w) (hφ_nn k w))).symm
    rw [hcongr]
    exact ENNReal.ofReal_le_ofReal (hν_le (φ k) (hφ_nn k))
  have hliminf_ge : ∀ z, greenKernelENN hadm x z ≤ liminf (fun k ↦ I k z) atTop := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      exact balayage_diag_liminf hadm htrans z hr_lim hφ_nn hφ_supp hφ_int
    · have hcont_z : ContinuousAt (fun w ↦ greenFunction (pCan hadm) z w) x :=
        continuousAt_greenFunction_right hadm htrans hzx
      have hlim_z := tendsto_integral_mul_bump hcont_z hr_lim hφ_nn hφ_supp hφ_int
        (fun k ↦ greenFunction_mul_cc_integrable hadm htrans z (φ k))
      have hlim_enn := (ENNReal.continuous_ofReal.continuousAt).tendsto.comp hlim_z
      have hlim_I : Tendsto (fun k ↦ I k z) atTop
          (𝓝 (ENNReal.ofReal (greenFunction (pCan hadm) z x))) :=
        hlim_enn.congr fun k ↦
          (lintegral_greenKernelENN_mul_cc hadm htrans z (φ k) (hφ_nn k)).symm
      rw [greenKernelENN_symm hadm x z, greenKernelENN_eq_of_ne hadm htrans hzx]
      exact hlim_I.liminf_eq.ge
  have hfatou_z : ∫⁻ z, liminf (fun k ↦ I k z) atTop ∂(νFm : Measure _) ≤
      liminf (fun k ↦ ∫⁻ z, I k z ∂(νFm : Measure _)) atTop :=
    lintegral_liminf_le (μ := (νFm : Measure _)) hI_meas
  have hlim_y_enn : Tendsto (fun k ↦ ENNReal.ofReal (∫ w, greenFunction (pCan hadm) y w * φ k w))
      atTop (𝓝 (ENNReal.ofReal (greenFunction (pCan hadm) y x))) :=
    (ENNReal.continuous_ofReal.continuousAt).tendsto.comp hlim_y
  have hliminf_le_y : liminf (fun k ↦ ∫⁻ z, I k z ∂(νFm : Measure _)) atTop ≤
      ENNReal.ofReal (greenFunction (pCan hadm) y x) :=
    (liminf_le_liminf (Eventually.of_forall hI_int_le) (by isBoundedDefault)).trans_eq
      hlim_y_enn.liminf_eq
  calc ∫⁻ z, greenKernelENN hadm x z ∂(νFm : Measure _)
      ≤ ∫⁻ z, liminf (fun k ↦ I k z) atTop ∂(νFm : Measure _) := lintegral_mono hliminf_ge
    _ ≤ liminf (fun k ↦ ∫⁻ z, I k z ∂(νFm : Measure _)) atTop := hfatou_z
    _ ≤ ENNReal.ofReal (greenFunction (pCan hadm) y x) := hliminf_le_y
    _ = ENNReal.ofReal (greenFunction (pCan hadm) x y) := by
        rw [greenFunction_pCan_symm hadm x y]

private lemma balayage_K_eq_lintegral (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (_hK : IsCompact K)
    (y : EuclideanSpace ℝ (Fin d))
    (νFm : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (hν_supp : (νFm : Measure _) Kᶜ = 0)
    (hν_le : ∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) →
      ∫ z, (∫ w, greenFunction (pCan hadm) z w * φ w) ∂(νFm : Measure _) ≤
        ∫ w, greenFunction (pCan hadm) y w * φ w)
    {x : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) :
    ENNReal.ofReal (∫ z in K, greenFunction (pCan hadm) x z ∂(νFm : Measure _)) =
      ∫⁻ z, greenKernelENN hadm x z ∂(νFm : Measure _) := by
  have hH_bd := balayage_H_le hadm htrans y νFm hν_le hxy
  have hzero_atom : (νFm : Measure _) {x} = 0 := by
    have hlt : ∫⁻ z, greenKernelENN hadm x z ∂(νFm : Measure _) < ⊤ :=
      hH_bd.trans_lt ENNReal.ofReal_lt_top
    have hsing : greenKernelENN hadm x x * (νFm : Measure _) {x} < ⊤ := by
      calc greenKernelENN hadm x x * (νFm : Measure _) {x}
          = ∫⁻ _ in {x}, greenKernelENN hadm x x ∂(νFm : Measure _) := by
            rw [setLIntegral_const]
        _ = ∫⁻ z in {x}, greenKernelENN hadm x z ∂(νFm : Measure _) :=
            setLIntegral_congr_fun (measurableSet_singleton x)
              (fun z hz ↦ by simp only [Set.mem_singleton_iff] at hz; rw [hz])
        _ ≤ ∫⁻ z, greenKernelENN hadm x z ∂(νFm : Measure _) := setLIntegral_le_lintegral _ _
        _ < ⊤ := hlt
    rw [greenKernelENN_diag_eq_top hadm htrans x] at hsing
    by_contra hne
    rw [ENNReal.top_mul hne] at hsing
    exact lt_irrefl ⊤ hsing
  have hae : (fun z ↦ ENNReal.ofReal (greenFunction (pCan hadm) x z)) =ᵐ[(νFm : Measure _)]
      greenKernelENN hadm x := by
    have hne : ∀ᵐ z ∂(νFm : Measure _), z ≠ x := by
      rw [ae_iff]
      simp only [ne_eq, Decidable.not_not, Set.ofPred_eq_eq_singleton]
      exact hzero_atom
    filter_upwards [hne] with z hz
    exact (greenKernelENN_eq_of_ne hadm htrans hz.symm).symm
  have hfin : ∫⁻ z, ‖greenFunction (pCan hadm) x z‖ₑ ∂(νFm : Measure _) < ⊤ := by
    have heq : (fun z ↦ ‖greenFunction (pCan hadm) x z‖ₑ) =
        fun z ↦ ENNReal.ofReal (greenFunction (pCan hadm) x z) := by
      ext z; rw [Real.eNorm_of_nonneg (greenFunction_pCan_nonneg hadm x z)]
    rw [heq, lintegral_congr_ae hae]
    exact hH_bd.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable (fun z ↦ greenFunction (pCan hadm) x z) (νFm : Measure _) :=
    ⟨(measurable_greenFunction_pCan hadm |>.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable, hfin⟩
  have hK_eq : ∫ z in K, greenFunction (pCan hadm) x z ∂(νFm : Measure _) =
      ∫ z, greenFunction (pCan hadm) x z ∂(νFm : Measure _) := by
    have hres : (νFm : Measure _).restrict K = (νFm : Measure _) :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν_supp)
    exact congrArg (fun μ ↦ ∫ z, greenFunction (pCan hadm) x z ∂μ) hres
  rw [hK_eq, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z ↦ greenFunction_pCan_nonneg hadm x z), lintegral_congr_ae hae]

private lemma balayage_interior_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (y : EuclideanSpace ℝ (Fin d))
    (νFm : FiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (hν_supp : (νFm : Measure _) Kᶜ = 0)
    (hν_le : ∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) →
      ∫ z, (∫ w, greenFunction (pCan hadm) z w * φ w) ∂(νFm : Measure _) ≤
        ∫ w, greenFunction (pCan hadm) y w * φ w)
    (hν_eq : ∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ), (∀ z, 0 ≤ φ z) → (∀ z ∈ Kᶜ, φ z = 0) →
      ∫ z, (∫ w, greenFunction (pCan hadm) z w * φ w) ∂(νFm : Measure _) =
        ∫ w, greenFunction (pCan hadm) y w * φ w)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interior K) (hxy : x ≠ y) :
    ∫ z in K, greenFunction (pCan hadm) x z ∂(νFm : Measure _) =
      greenFunction (pCan hadm) x y := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let r : ℝ := min r₀ (dist x y)
  have hr_pos : 0 < r := lt_min hr₀_pos (dist_pos.mpr hxy)
  let r₁ : ℝ := r / 2
  have hr₁_pos : 0 < r₁ := half_pos hr_pos
  obtain ⟨χ, hχ1, hχ_comp, hχ_sub, hχ_bd⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall x r₁) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (half_lt_self hr_pos))
  let χc : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨χ, hasCompactSupport_def.mpr hχ_comp⟩
  have hχ_Kc : ∀ z ∈ Kᶜ, χc z = 0 := fun z hzK ↦ by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hzK ?_
    exact interior_subset (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) (hχ_sub hmem)))
  let H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun w ↦ ∫⁻ z, greenKernelENN hadm w z ∂(νFm : Measure _)
  have hH_ae_ball : ∀ᵐ w ∂volume, w ∈ Metric.ball x r₁ →
      H w = ENNReal.ofReal (greenFunction (pCan hadm) y w) := by
    have hfg : (fun w ↦ H w * ENNReal.ofReal (χc w)) ≤ᵐ[volume]
        fun w ↦ ENNReal.ofReal (greenFunction (pCan hadm) y w) * ENNReal.ofReal (χc w) := by
      filter_upwards with w
      by_cases hw : w ∈ Metric.ball x r
      · have hwy : w ≠ y := fun heq ↦ by
          rw [Metric.mem_ball, dist_comm, heq] at hw
          linarith [min_le_right r₀ (dist x y)]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [← greenFunction_pCan_symm hadm w y]
        exact balayage_H_le hadm htrans y νFm hν_le hwy
      · have hnot : w ∉ tsupport (χc : EuclideanSpace ℝ (Fin d) → ℝ) := fun hm ↦
          hw (hχ_sub hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    have hlint_eq : ∫⁻ w, H w * ENNReal.ofReal (χc w) =
        ∫⁻ w, ENNReal.ofReal (greenFunction (pCan hadm) y w) * ENNReal.ofReal (χc w) := by
      rw [lintegral_H_mul hadm htrans νFm χc (fun z ↦ (hχ_bd z).1),
        hν_eq χc (fun z ↦ (hχ_bd z).1) hχ_Kc]
      have hcongr : (fun w ↦ ENNReal.ofReal (greenFunction (pCan hadm) y w) *
          ENNReal.ofReal (χc w)) =ᵐ[volume]
          fun w ↦ greenKernelENN hadm y w * ENNReal.ofReal (χc w) := by
        have hne : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), w ≠ y := by
          rw [ae_iff]
          simp only [ne_eq, Decidable.not_not, Set.ofPred_eq_eq_singleton]
          exact volume_singleton_euclidean_zero hadm y
        filter_upwards [hne] with w hw
        rw [greenKernelENN_eq_of_ne hadm htrans hw.symm]
      rw [lintegral_congr_ae hcongr, lintegral_greenKernelENN_mul_cc hadm htrans y χc
        (fun z ↦ (hχ_bd z).1)]
    have hfin : ∫⁻ w, H w * ENNReal.ofReal (χc w) ≠ ⊤ := by
      rw [hlint_eq, lintegral_congr_ae (ae_of_all _ fun w ↦
        (ENNReal.ofReal_mul (greenFunction_pCan_nonneg hadm y w)).symm),
        ← ofReal_integral_eq_lintegral_ofReal (greenFunction_mul_cc_integrable hadm htrans y χc)
          (ae_of_all _ fun w ↦ mul_nonneg (greenFunction_pCan_nonneg hadm y w) (hχ_bd w).1)]
      exact ENNReal.ofReal_ne_top
    have hm_rhs : AEMeasurable (fun w ↦ ENNReal.ofReal (greenFunction (pCan hadm) y w) *
        ENNReal.ofReal (χc w)) volume :=
      ((ENNReal.continuous_ofReal.measurable.comp ((measurable_greenFunction_pCan hadm).comp
        (measurable_const.prodMk measurable_id))).mul
        (ENNReal.continuous_ofReal.measurable.comp χc.continuous.measurable)).aemeasurable
    have hae_eq := ae_eq_of_ae_le_of_lintegral_le hfg hfin hm_rhs hlint_eq.ge
    filter_upwards [hae_eq] with w hw_eq hw_ball
    have hχw : χc w = 1 := hχ1 (Metric.ball_subset_closedBall hw_ball)
    simpa [hχw] using hw_eq
  have hsuper : ∀ t > 0, ∫⁻ w in Metric.ball x r₁,
      ENNReal.ofReal (pCan hadm t x w) * ENNReal.ofReal (greenFunction (pCan hadm) y w) ≤ H x := by
    intro t ht
    have h1 : ∫⁻ w in Metric.ball x r₁,
        ENNReal.ofReal (pCan hadm t x w) * ENNReal.ofReal (greenFunction (pCan hadm) y w) =
        ∫⁻ w in Metric.ball x r₁, ENNReal.ofReal (pCan hadm t x w) * H w := by
      refine setLIntegral_congr_fun_ae Metric.isOpen_ball.measurableSet ?_
      filter_upwards [hH_ae_ball] with w hw_imp hw_ball
      rw [hw_imp hw_ball]
    have h2 : ∫⁻ w, ENNReal.ofReal (pCan hadm t x w) * H w ≤ H x := by
      have hswap_in : ∫⁻ w, ENNReal.ofReal (pCan hadm t x w) * H w =
          ∫⁻ w, ∫⁻ z, ENNReal.ofReal (pCan hadm t x w) * greenKernelENN hadm w z
            ∂(νFm : Measure _) := by
        refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
        exact (lintegral_const_mul _ (measurable_greenKernelENN_right hadm w)).symm
      have hm_swap : AEMeasurable (Function.uncurry fun w z : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (pCan hadm t x w) * greenKernelENN hadm w z)
          (volume.prod (νFm : Measure _)) :=
        ((ENNReal.continuous_ofReal.measurable.comp ((measurable_pCan hadm).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_fst)))).mul
          (measurable_greenKernelENN hadm)).aemeasurable
      rw [hswap_in, lintegral_lintegral_swap hm_swap]
      exact lintegral_mono fun z ↦ greenKernelENN_chapman_le hadm ht x z
    exact h1.le.trans ((setLIntegral_le_lintegral _ _).trans h2)
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.ball x r₁).indicator (fun w ↦ greenFunction (pCan hadm) y w)
  have hg_meas : Measurable g :=
    ((measurable_greenFunction_pCan hadm).comp
      (measurable_const.prodMk measurable_id)).indicator Metric.isOpen_ball.measurableSet
  have hg_cont : ContinuousAt g x := by
    have hcont_G : ContinuousAt (fun w ↦ greenFunction (pCan hadm) y w) x :=
      continuousAt_greenFunction_right hadm htrans hxy.symm
    refine hcont_G.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁_pos)] with w hw
    simp [g, hw]
  have hg_bdd : ∃ M : ℝ, ∀ w, |g w| ≤ M := by
    have hcont_on : ContinuousOn (fun w ↦ greenFunction (pCan hadm) y w)
        (Metric.closedBall x r₁) := fun w hw ↦ by
      have hwy : y ≠ w := fun heq ↦ by
        have h1 : dist x w ≤ r₁ := by
          rw [dist_comm]
          exact Metric.mem_closedBall.mp hw
        rw [← heq] at h1
        have hr1_lt : r₁ < dist x y := by
          dsimp only [r₁]
          linarith [min_le_right r₀ (dist x y)]
        linarith
      exact (continuousAt_greenFunction_right hadm htrans hwy).continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_closedBall x r₁).exists_bound_of_continuousOn hcont_on
    refine ⟨max M 0, fun w ↦ ?_⟩
    by_cases hw : w ∈ Metric.ball x r₁
    · simpa only [g, Set.indicator_of_mem hw, Real.norm_eq_abs] using
        (hM w (Metric.ball_subset_closedBall hw)).trans (le_max_left M 0)
    · simp [g, hw, le_max_right M 0]
  obtain ⟨M, hg_M⟩ := hg_bdd
  have hlim_g := tendsto_integral_pCan_mul_of_continuousAt hadm hg_meas hg_M hg_cont
  have hg_x : g x = greenFunction (pCan hadm) x y := by
    simp only [g, Set.indicator_of_mem (Metric.mem_ball_self hr₁_pos)]
    exact greenFunction_pCan_symm hadm y x
  rw [hg_x] at hlim_g
  have hlim_enn := (ENNReal.continuous_ofReal.continuousAt).tendsto.comp hlim_g
  have hle_enn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      ENNReal.ofReal (∫ w, pCan hadm t x w * g w) ≤ H x := by
    rw [eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    have hint_pg : Integrable (fun w ↦ pCan hadm t x w * g w) volume := by
      refine ((pCan_integrable hadm ht_pos x).const_mul M).mono'
        (((measurable_pCan hadm).comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).mul hg_meas).aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pCan_nonneg hadm t x w), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hg_M w) (pCan_nonneg hadm t x w)
    rw [ofReal_integral_eq_lintegral_ofReal hint_pg
      (ae_of_all _ fun w ↦ mul_nonneg (pCan_nonneg hadm t x w)
        (Set.indicator_nonneg (fun z _ ↦ greenFunction_pCan_nonneg hadm y z) w))]
    have hind_eq : (fun w ↦ ENNReal.ofReal (pCan hadm t x w * g w)) =
        (Metric.ball x r₁).indicator (fun w ↦
          ENNReal.ofReal (pCan hadm t x w) * ENNReal.ofReal (greenFunction (pCan hadm) y w)) := by
      ext w
      by_cases hw : w ∈ Metric.ball x r₁
      · simp only [g, Set.indicator_of_mem hw, ENNReal.ofReal_mul (pCan_nonneg hadm t x w)]
      · simp only [g, Set.indicator_of_notMem hw, mul_zero, ENNReal.ofReal_zero]
    rw [hind_eq, lintegral_indicator Metric.isOpen_ball.measurableSet]
    exact hsuper t ht_pos
  have hge_H : ENNReal.ofReal (greenFunction (pCan hadm) x y) ≤ H x :=
    le_of_tendsto hlim_enn hle_enn
  have hK_eq := balayage_K_eq_lintegral hadm htrans hK y νFm hν_supp hν_le hxy
  have hge_real : greenFunction (pCan hadm) x y ≤
      ∫ z in K, greenFunction (pCan hadm) x z ∂(νFm : Measure _) := by
    have hge_enn : ENNReal.ofReal (greenFunction (pCan hadm) x y) ≤
        ENNReal.ofReal (∫ z in K, greenFunction (pCan hadm) x z ∂(νFm : Measure _)) := by
      rw [hK_eq]
      exact hge_H
    exact (ENNReal.ofReal_le_ofReal_iff
      (setIntegral_nonneg hK.measurableSet fun z _ ↦
        greenFunction_pCan_nonneg hadm x z)).mp hge_enn
  have hle_real : ∫ z in K, greenFunction (pCan hadm) x z ∂(νFm : Measure _) ≤
      greenFunction (pCan hadm) x y := by
    have hle_enn : ENNReal.ofReal (∫ z in K, greenFunction (pCan hadm) x z ∂(νFm : Measure _)) ≤
        ENNReal.ofReal (greenFunction (pCan hadm) x y) := by
      rw [hK_eq]
      exact balayage_H_le hadm htrans y νFm hν_le hxy
    exact (ENNReal.ofReal_le_ofReal_iff (greenFunction_pCan_nonneg hadm x y)).mp hle_enn
  exact le_antisymm hle_real hge_real

private lemma isGreenBalayageKernel_of_potential (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (htrans : (if β = 0 then α else 2) < (d : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)),
      IsGreenBalayageKernel (greenFunction (pCan hadm)) K ν ∧
      ∀ t > 0, ∀ x ∈ Kᶜ,
        1 - survivalProb (pDCan hadm Kᶜ) Kᶜ t x volume ≤ balayageHittingProb ν K x := by
  have hchoose := fun y : EuclideanSpace ℝ (Fin d) ↦ exists_balayageMeasure hadm htrans hK hKne y
  choose νFm hν_univ hν_supp hν_lb hν_le hν_eq using hchoose
  let ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun y ↦ (νFm y : Measure _)
  refine ⟨ν, ⟨hν_univ, hν_supp, fun x y hxy ↦ ?_, fun x hx y hxy ↦ ?_⟩,
    fun t ht x hx ↦ ?_⟩
  · have hle_enn : ENNReal.ofReal (∫ z in K, greenFunction (pCan hadm) x z ∂(νFm y : Measure _)) ≤
        ENNReal.ofReal (greenFunction (pCan hadm) x y) := by
      rw [balayage_K_eq_lintegral hadm htrans hK y (νFm y) (hν_supp y) (hν_le y) hxy]
      exact balayage_H_le hadm htrans y (νFm y) (hν_le y) hxy
    exact (ENNReal.ofReal_le_ofReal_iff (greenFunction_pCan_nonneg hadm x y)).mp hle_enn
  · exact balayage_interior_eq hadm htrans hK y (νFm y) (hν_supp y) (hν_le y) (hν_eq y) hx hxy
  · exact hν_lb x hx ht

/-- **Canonical Pure-Jump Hunt Heat-Kernel Realization**: for every admissible jump kernel
`(β, α, ψ, κ)` on `ℝ^d`, the canonical transition density `pCan hadm` and open-domain Dirichlet
killed heat-kernel family `pDCan hadm` satisfy `IsJumpHuntHeatKernel β α ψ κ`. -/
theorem isJumpHuntHeatKernel_pCan (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    IsJumpHuntHeatKernel β α ψ κ (pCan hadm) (pDCan hadm) :=
  ⟨hadm, isConservativeKilledHeatKernelFamily_pCan hadm,
    fun _ hD _ _ _ _ hu_supp hv_supp hu_lip hv_lip hu_D hv_D ↦
      tendsto_dirichletForm_pDCan hadm hD hu_supp hv_supp hu_lip hv_lip hu_D hv_D,
    fun _ _ _ _ hD hU hUD hV' hV hV'V hVD hdisj ↦
      satisfiesIkedaWatanabeLowerBound_pDCan hadm hD hU hUD hV' hV hV'V hVD hdisj,
    fun htrans _ hK hKne ↦ isGreenBalayageKernel_of_potential hadm htrans hK hKne⟩

end GreenBalayageProof

end ProbabilityTheory

