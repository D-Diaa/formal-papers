module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpDuhamelExit

/-!
# Ikeda–Watanabe Single-Jump Lower Bound for `pDCan`

Proves Clause 4 of `ProbabilityTheory.IsJumpHuntHeatKernel` for `(pCan hadm, pDCan hadm)` by
passing `duhamel_pointwise_compact_le` to open/measurable sets via compact inner regularity and
monotone convergence in `ℝ≥0∞`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section IkedaWatanabeLower

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma ofReal_integral_le_lintegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℝ} (hf_nn : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (f a) ∂μ := by
  by_cases hf : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf_nn)).le
  · rw [integral_undef hf, ENNReal.ofReal_zero]; exact zero_le

private lemma exists_monotone_compact_exhaustion_ae
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAfin : volume A ≠ ⊤) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ A) ∧
      volume (A \ ⋃ n, K n) = 0 := by
  have hex : ∀ n : ℕ, ∃ C, C ⊆ A ∧ IsCompact C ∧
      volume (A \ C) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦
    hA.exists_isCompact_sdiff_lt hAfin
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1)))
  choose C hCA hCc hCvol using hex
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ ⋃ j ∈ Finset.range (n + 1), C j
  refine ⟨K, fun m n hmn ↦ Set.biUnion_subset_biUnion_left
      (Finset.range_mono (Nat.succ_le_succ hmn)),
    fun n ↦ Finset.isCompact_biUnion _ fun j _ ↦ hCc j,
    fun n ↦ Set.iUnion₂_subset fun j _ ↦ hCA j, ?_⟩
  refine le_antisymm ?_ zero_le
  have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (nhds 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    exact (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n))).trans hN.le
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_
  have hsub : A \ ⋃ k, K k ⊆ A \ C n := by
    refine Set.sdiff_subset_sdiff_right (Set.subset_iUnion_of_subset n ?_)
    exact Set.subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_self n))
  exact (measure_mono hsub).trans (hCvol n).le

private lemma measurable_transitionProb_pDCan (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D S : Set (EuclideanSpace ℝ (Fin d))} (_hS : MeasurableSet S) (t : ℝ) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      transitionProb (pDCan hadm D) (t - q.1) q.2 S volume) := by
  have hp : StronglyMeasurable
      (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        pDCan hadm D (t - p.1.1) p.1.2 p.2) :=
    ((measurable_pDCan hadm D).comp
      ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
  exact (hp.integral_prod_right' (ν := volume.restrict S)).measurable

private lemma measurable_inner_jump_transitionProb (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D S₂ S₃ : Set (EuclideanSpace ℝ (Fin d))}
    (_hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃) (t : ℝ) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ w in S₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ q.2 w *
        transitionProb (pDCan hadm D) (t - q.1) w S₃ volume)) := by
  have hJ := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have htr := measurable_transitionProb_pDCan hadm (D := D) hS₃ t
  have hf : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (stableLikeJumpKernel β α ψ κ p.1.2 p.2 *
        transitionProb (pDCan hadm D) (t - p.1.1) p.2 S₃ volume)) := by
    refine Measurable.ennreal_ofReal (Measurable.mul ?_ ?_)
    · exact hJ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    · exact htr.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact hf.lintegral_prod_right'

private lemma compact_ennreal_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D U V K₁ K₂ V₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁U : K₁ ⊆ U) (hK₂D : K₂ ⊆ D) (hdisj : Disjoint U K₂)
    (hV₀ : MeasurableSet V₀) (hV₀_fin : volume V₀ ≠ ⊤) (hV₀V : V₀ ⊆ V) (hVD : V ⊆ D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    {a b t : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < t) :
    ∫⁻ s in Icc a b, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V₀ volume) ≤
      ENNReal.ofReal (transitionProb (pDCan hadm D) t x V volume) := by
  have hV₀D : V₀ ⊆ D := hV₀V.trans hVD
  have hle_pt := duhamel_pointwise_compact_le hadm hU hD hUD hK₁ hK₂ hK₁U hK₂D hdisj
    hV₀ hV₀_fin hV₀D hx ha hab hb
  have hmono_V : transitionProb (pDCan hadm D) t x V₀ volume ≤
      transitionProb (pDCan hadm D) t x V volume := by
    rw [transitionProb_apply, transitionProb_apply]
    exact setIntegral_mono_set ((pDCan_integrableOn_and_survivalProb_le_one hadm hD
      (ha.trans (hab.trans hb)) x).1.mono_set hVD)
      (ae_of_all _ fun y ↦ pDCan_nonneg hadm D t x y) hV₀V.eventuallySubset
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hK₁₂_disj : Disjoint K₁ K₂ := hdisj.mono_left hK₁U
  obtain ⟨_, _, M_J, hMJ_nn, _, hJ_bd⟩ :=
    exists_bounded_jumpKernel_of_compact_disjoint hadm hK₁ hK₂ hK₁₂_disj
  have hcomp_p : IsCompact (Icc a b ×ˢ K₁) := isCompact_Icc.prod hK₁
  have hcont_p : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ pDCan hadm U q.1 x q.2)
      (Icc a b ×ˢ K₁) :=
    (continuousOn_pDCan hadm hU).comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      fun ⟨s, z⟩ ⟨hs, hz⟩ ↦ ⟨ha.trans_le hs.1, hx, hK₁U hz⟩
  obtain ⟨M_p0, hMp0⟩ := hcomp_p.exists_bound_of_continuousOn hcont_p
  let M_p : ℝ := max M_p0 0
  have hMp_nn : 0 ≤ M_p := le_max_right _ _
  have hp_le : ∀ s ∈ Icc a b, ∀ z ∈ K₁, pDCan hadm U s x z ≤ M_p := fun s hs z hz ↦
    ((le_abs_self _).trans (hMp0 (s, z) ⟨hs, hz⟩)).trans (le_max_left _ _)
  have hint_w : ∀ s ∈ Icc a b, ∀ z ∈ K₁, IntegrableOn (fun w ↦
      stableLikeJumpKernel β α ψ κ z w *
        transitionProb (pDCan hadm D) (t - s) w V₀ volume) K₂ volume := fun s hs z hz ↦ by
    refine (integrableOn_const hK₂.measure_lt_top.ne (C := M_J)).mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun w ↦ stableLikeJumpKernel β α ψ κ z w)
          (volume.restrict K₂) :=
        (hJ_meas.comp ((measurable_const (a := z)).prodMk measurable_id)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable
          (fun w ↦ transitionProb (pDCan hadm D) (t - s) w V₀ volume)
          (volume.restrict K₂) :=
        ((measurable_transitionProb_pDCan hadm (D := D) hV₀ t).comp
          ((measurable_const (a := s)).prodMk measurable_id)).aestronglyMeasurable
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem hK₂.isClosed.measurableSet] with w hw
      have htr_nn : 0 ≤ transitionProb (pDCan hadm D) (t - s) w V₀ volume :=
        setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y
      have htr_le1 : transitionProb (pDCan hadm D) (t - s) w V₀ volume ≤ 1 := by
        have hsurv := (pDCan_integrableOn_and_survivalProb_le_one hadm hD
          (sub_pos.mpr (hs.2.trans_lt hb)) w).2
        refine le_trans ?_ hsurv
        rw [transitionProb_apply, survivalProb_apply]
        exact setIntegral_mono_set
          (pDCan_integrableOn_and_survivalProb_le_one hadm hD
            (sub_pos.mpr (hs.2.trans_lt hb)) w).1
          (ae_of_all _ fun y ↦ pDCan_nonneg hadm D (t - s) w y) hV₀D.eventuallySubset
      rw [Real.norm_of_nonneg (mul_nonneg (hJ_nn z w) htr_nn)]
      exact (mul_le_mul (hJ_bd z hz w hw) htr_le1 htr_nn hMJ_nn).trans_eq (mul_one _)
  have hw_bd : ∀ s ∈ Icc a b, ∀ z ∈ K₁,
      ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
        transitionProb (pDCan hadm D) (t - s) w V₀ volume ≤ M_J * volume.real K₂ :=
    fun s hs z hz ↦ by
      have h1 := setIntegral_mono_on (hint_w s hs z hz)
        (integrableOn_const hK₂.measure_lt_top.ne (C := M_J))
        hK₂.isClosed.measurableSet fun w hw ↦ by
          have htr_nn : 0 ≤ transitionProb (pDCan hadm D) (t - s) w V₀ volume :=
            setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y
          have htr_le1 : transitionProb (pDCan hadm D) (t - s) w V₀ volume ≤ 1 := by
            have hsurv := (pDCan_integrableOn_and_survivalProb_le_one hadm hD
              (sub_pos.mpr (hs.2.trans_lt hb)) w).2
            refine le_trans ?_ hsurv
            rw [transitionProb_apply, survivalProb_apply]
            exact setIntegral_mono_set
              (pDCan_integrableOn_and_survivalProb_le_one hadm hD
                (sub_pos.mpr (hs.2.trans_lt hb)) w).1
              (ae_of_all _ fun y ↦ pDCan_nonneg hadm D (t - s) w y) hV₀D.eventuallySubset
          exact (mul_le_mul (hJ_bd z hz w hw) htr_le1 htr_nn hMJ_nn).trans_eq (mul_one _)
      exact h1.trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have hw_ae : ∀ s, Measurable (fun z ↦ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
      transitionProb (pDCan hadm D) (t - s) w V₀ volume) := fun s ↦ by
    have hp : StronglyMeasurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        stableLikeJumpKernel β α ψ κ q.1 q.2 *
          transitionProb (pDCan hadm D) (t - s) q.2 V₀ volume) :=
      (hJ_meas.mul ((measurable_transitionProb_pDCan hadm (D := D) hV₀ t).comp
        (measurable_const.prodMk measurable_snd))).stronglyMeasurable
    exact (hp.integral_prod_right' (ν := volume.restrict K₂)).measurable
  have hint_z : ∀ s ∈ Icc a b, IntegrableOn (fun z ↦ pDCan hadm U s x z *
      ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
        transitionProb (pDCan hadm D) (t - s) w V₀ volume) K₁ volume := fun s hs ↦ by
    refine (integrableOn_const hK₁.measure_lt_top.ne
      (C := M_p * (M_J * volume.real K₂))).mono' ?_ ?_
    · have hm_p : AEStronglyMeasurable (fun z ↦ pDCan hadm U s x z) (volume.restrict K₁) :=
        ((measurable_pDCan hadm U).comp
          ((measurable_const (a := s)).prodMk
            ((measurable_const (a := x)).prodMk measurable_id))).aestronglyMeasurable
      exact hm_p.mul (hw_ae s).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hK₁.isClosed.measurableSet] with z hz
      have hnn1 := pDCan_nonneg hadm U s x z
      have hnn2 : 0 ≤ ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V₀ volume :=
        setIntegral_nonneg hK₂.isClosed.measurableSet fun w _ ↦
          mul_nonneg (hJ_nn z w) (setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y)
      rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
      exact mul_le_mul (hp_le s hs z hz) (hw_bd s hs z hz) hnn2 hMp_nn
  have hint_s : IntegrableOn (fun s ↦ ∫ z in K₁, pDCan hadm U s x z *
      ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
        transitionProb (pDCan hadm D) (t - s) w V₀ volume) (Icc a b) volume := by
    refine (integrableOn_const measure_Icc_lt_top.ne
      (C := (M_p * (M_J * volume.real K₂)) * volume.real K₁)).mono' ?_ ?_
    · have hinner_meas : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ∫ w in K₂, stableLikeJumpKernel β α ψ κ q.2 w *
            transitionProb (pDCan hadm D) (t - q.1) w V₀ volume) := by
        have hp : StronglyMeasurable
            (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
              stableLikeJumpKernel β α ψ κ p.1.2 p.2 *
                transitionProb (pDCan hadm D) (t - p.1.1) p.2 V₀ volume) :=
          ((hJ_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
            ((measurable_transitionProb_pDCan hadm (D := D) hV₀ t).comp
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
        exact (hp.integral_prod_right' (ν := volume.restrict K₂)).measurable
      have hp2 : StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          pDCan hadm U q.1 x q.2 *
            ∫ w in K₂, stableLikeJumpKernel β α ψ κ q.2 w *
              transitionProb (pDCan hadm D) (t - q.1) w V₀ volume) :=
        (((measurable_pDCan hadm U).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
          hinner_meas).stronglyMeasurable
      exact (hp2.integral_prod_right' (ν := volume.restrict K₁)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hnn_s : 0 ≤ ∫ z in K₁, pDCan hadm U s x z *
          ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V₀ volume :=
        setIntegral_nonneg hK₁.isClosed.measurableSet fun z _ ↦
          mul_nonneg (pDCan_nonneg hadm U s x z)
            (setIntegral_nonneg hK₂.isClosed.measurableSet fun w _ ↦
              mul_nonneg (hJ_nn z w)
                (setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y))
      rw [Real.norm_of_nonneg hnn_s]
      have h1 := setIntegral_mono_on (hint_z s hs)
        (integrableOn_const hK₁.measure_lt_top.ne (C := M_p * (M_J * volume.real K₂)))
        hK₁.isClosed.measurableSet fun z hz ↦
          mul_le_mul (hp_le s hs z hz) (hw_bd s hs z hz)
            (setIntegral_nonneg hK₂.isClosed.measurableSet fun w _ ↦
              mul_nonneg (hJ_nn z w)
                (setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y))
            hMp_nn
      exact h1.trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_comm])
  have heq_w : ∀ s ∈ Icc a b, ∀ z ∈ K₁,
      ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
        transitionProb (pDCan hadm D) (t - s) w V₀ volume) =
      ENNReal.ofReal (∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
        transitionProb (pDCan hadm D) (t - s) w V₀ volume) := fun s hs z hz ↦
    (ofReal_integral_eq_lintegral_ofReal (hint_w s hs z hz)
      (ae_of_all _ fun w ↦ mul_nonneg (hJ_nn z w)
        (setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y))).symm
  have heq_z : ∀ s ∈ Icc a b,
      ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V₀ volume) =
      ENNReal.ofReal (∫ z in K₁, pDCan hadm U s x z *
        ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V₀ volume) := fun s hs ↦ by
    have hcongr : ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V₀ volume) =
        ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z *
          ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V₀ volume) := by
      refine setLIntegral_congr_fun hK₁.isClosed.measurableSet fun z hz ↦ ?_
      rw [heq_w s hs z hz, ENNReal.ofReal_mul (pDCan_nonneg hadm U s x z)]
    rw [hcongr]
    exact (ofReal_integral_eq_lintegral_ofReal (hint_z s hs)
      (ae_of_all _ fun z ↦ mul_nonneg (pDCan_nonneg hadm U s x z)
        (setIntegral_nonneg hK₂.isClosed.measurableSet fun w _ ↦
          mul_nonneg (hJ_nn z w)
            (setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y)))).symm
  have heq_s :
      ∫⁻ s in Icc a b, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V₀ volume) =
      ENNReal.ofReal (∫ s in Icc a b, ∫ z in K₁, pDCan hadm U s x z *
        ∫ w in K₂, stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V₀ volume) := by
    rw [setLIntegral_congr_fun measurableSet_Icc heq_z]
    refine (ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun s ↦ ?_)).symm
    exact setIntegral_nonneg hK₁.isClosed.measurableSet fun z _ ↦
      mul_nonneg (pDCan_nonneg hadm U s x z)
        (setIntegral_nonneg hK₂.isClosed.measurableSet fun w _ ↦
          mul_nonneg (hJ_nn z w)
            (setIntegral_nonneg hV₀ fun y _ ↦ pDCan_nonneg hadm D (t - s) w y))
  rw [heq_s]
  exact ENNReal.ofReal_le_ofReal (hle_pt.trans hmono_V)

theorem satisfiesIkedaWatanabeLowerBound_pDCan (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D U V' V : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hU : IsOpen U) (hUD : U ⊆ D)
    (hV' : MeasurableSet V') (hV : MeasurableSet V)
    (hV'V : V' ⊆ V) (hVD : V ⊆ D) (hdisj : Disjoint U V') :
    SatisfiesIkedaWatanabeLowerBound (pDCan hadm U) (pDCan hadm D)
      (stableLikeJumpKernel β α ψ κ) U V' V volume := by
  intro t ht x hx
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  let rhs : ℝ≥0∞ := ENNReal.ofReal (transitionProb (pDCan hadm D) t x V volume)
  have hrhs_nn : 0 ≤ transitionProb (pDCan hadm D) t x V volume :=
    setIntegral_nonneg hV fun y _ ↦ pDCan_nonneg hadm D t x y
  -- Step 1: Pass `V₀ n := V ∩ closedBall 0 n` to `V` for fixed `a < b`, `K₁ ⊆ U`, `K₂ ⊆ V'`.
  have hstep_V : ∀ {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ},
      IsCompact K₁ → IsCompact K₂ → K₁ ⊆ U → K₂ ⊆ V' →
      0 < a → a < b → b < t →
      ∫⁻ s in Icc a b, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) ≤ rhs := by
    intro K₁ K₂ a b hK₁ hK₂ hK₁U hK₂V' ha hab hb
    let V₀ : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ V ∩ Metric.closedBall 0 (n : ℝ)
    have hV₀_meas : ∀ n, MeasurableSet (V₀ n) := fun n ↦
      hV.inter Metric.isClosed_closedBall.measurableSet
    have hV₀_fin : ∀ n, volume (V₀ n) ≠ ⊤ := fun n ↦
      ((measure_mono Set.inter_subset_right).trans_lt
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).measure_lt_top).ne
    have hV₀_sub : ∀ n, V₀ n ⊆ V := fun _ ↦ Set.inter_subset_left
    have hV₀_mono : Monotone V₀ := fun m n hmn ↦
      Set.inter_subset_inter_right V (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))
    have hV₀_union : ⋃ n, V₀ n = V := by
      ext y
      simp only [V₀, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
      refine ⟨fun ⟨_, hyV, _⟩ ↦ hyV, fun hyV ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
      exact ⟨n, hyV, hn⟩
    have hsup_tr : ∀ {τ : ℝ}, 0 < τ → ∀ w,
        ⨆ n, ENNReal.ofReal (transitionProb (pDCan hadm D) τ w (V₀ n) volume) =
          ENNReal.ofReal (transitionProb (pDCan hadm D) τ w V volume) := by
      intro τ hτ w
      have hintV : IntegrableOn (fun y ↦ pDCan hadm D τ w y) V volume :=
        (pDCan_integrableOn_and_survivalProb_le_one hadm hD hτ w).1.mono_set hVD
      have heqV : ENNReal.ofReal (transitionProb (pDCan hadm D) τ w V volume) =
          ∫⁻ y, V.indicator (fun y ↦ ENNReal.ofReal (pDCan hadm D τ w y)) y := by
        rw [transitionProb_apply, ofReal_integral_eq_lintegral_ofReal hintV
          (ae_of_all _ fun y ↦ pDCan_nonneg hadm D τ w y), lintegral_indicator hV]
      have heq_n : ∀ n, ENNReal.ofReal (transitionProb (pDCan hadm D) τ w (V₀ n) volume) =
          ∫⁻ y, (V₀ n).indicator (fun y ↦ ENNReal.ofReal (pDCan hadm D τ w y)) y := fun n ↦ by
        rw [transitionProb_apply, ofReal_integral_eq_lintegral_ofReal
          (hintV.mono_set (hV₀_sub n)) (ae_of_all _ fun y ↦ pDCan_nonneg hadm D τ w y),
          lintegral_indicator (hV₀_meas n)]
      simp_rw [heq_n, heqV]
      have hm_ind : ∀ n, Measurable ((V₀ n).indicator
          (fun y ↦ ENNReal.ofReal (pDCan hadm D τ w y))) := fun n ↦
        (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm D).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).indicator
          (hV₀_meas n)
      have hmono_ind : Monotone (fun n y ↦ (V₀ n).indicator
          (fun y ↦ ENNReal.ofReal (pDCan hadm D τ w y)) y) := fun m n hmn y ↦ by
        by_cases hy : y ∈ V₀ m
        · simp [hy, hV₀_mono hmn hy]
        · simp [hy]
      rw [← lintegral_iSup hm_ind hmono_ind]
      congr 1; ext y
      by_cases hyV : y ∈ V
      · have hyU : y ∈ ⋃ n, V₀ n := hV₀_union.symm ▸ hyV
        obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hyU
        refine le_antisymm (iSup_le fun n ↦ ?_) ?_
        · by_cases hyn : y ∈ V₀ n
          · simp [hyn, hyV]
          · simp [hyn]
        · exact le_iSup_of_le n₀ (by simp [hn₀, hyV])
      · have hnot : ∀ n, y ∉ V₀ n := fun n hy ↦ hyV (hV₀_sub n hy)
        simp [hyV, hnot]
    have hsup_w : ∀ s ∈ Icc a b, ∀ z,
        ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume) =
        ⨆ n, ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w (V₀ n) volume) := fun s hs z ↦ by
      have hm : ∀ n, Measurable (fun w ↦ ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w (V₀ n) volume)) := fun n ↦
        ENNReal.measurable_ofReal.comp
          ((hJ_meas.comp (measurable_const.prodMk measurable_id)).mul
            ((measurable_transitionProb_pDCan hadm (D := D) (hV₀_meas n) t).comp
              (measurable_const.prodMk measurable_id)))
      have hmono : Monotone (fun n w ↦ ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w (V₀ n) volume)) := fun m n hmn w ↦ by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hJ_nn z w))
        rw [transitionProb_apply, transitionProb_apply]
        exact setIntegral_mono_set
          ((pDCan_integrableOn_and_survivalProb_le_one hadm hD
            (sub_pos.mpr (hs.2.trans_lt hb)) w).1.mono_set ((hV₀_sub n).trans hVD))
          (ae_of_all _ fun y ↦ pDCan_nonneg hadm D (t - s) w y) (hV₀_mono hmn).eventuallySubset
      rw [← lintegral_iSup hm hmono]
      refine setLIntegral_congr_fun hK₂.isClosed.measurableSet fun w _ ↦ ?_
      simp only [ENNReal.ofReal_mul (hJ_nn z w), ← ENNReal.mul_iSup]
      rw [hsup_tr (sub_pos.mpr (hs.2.trans_lt hb)) w]
    have hsup_z : ∀ s ∈ Icc a b,
        ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) =
        ⨆ n, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w (V₀ n) volume) := fun s hs ↦ by
      have hm : ∀ n, Measurable (fun z ↦ ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w (V₀ n) volume)) := fun n ↦
        (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm U).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
          ((measurable_inner_jump_transitionProb hadm (D := D) hK₂.isClosed.measurableSet
            (hV₀_meas n) t).comp (measurable_const.prodMk measurable_id))
      have hmono : Monotone (fun n z ↦ ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w (V₀ n) volume)) := fun m n hmn z ↦ by
        refine mul_le_mul_of_nonneg_left
          (setLIntegral_mono' hK₂.isClosed.measurableSet fun w _ ↦ ?_) zero_le
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hJ_nn z w))
        rw [transitionProb_apply, transitionProb_apply]
        exact setIntegral_mono_set
          ((pDCan_integrableOn_and_survivalProb_le_one hadm hD
            (sub_pos.mpr (hs.2.trans_lt hb)) w).1.mono_set ((hV₀_sub n).trans hVD))
          (ae_of_all _ fun y ↦ pDCan_nonneg hadm D (t - s) w y) (hV₀_mono hmn).eventuallySubset
      rw [← lintegral_iSup hm hmono]
      refine setLIntegral_congr_fun hK₁.isClosed.measurableSet fun z _ ↦ ?_
      rw [hsup_w s hs z, ENNReal.mul_iSup]
    have hm_s : ∀ n, Measurable (fun s ↦ ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w (V₀ n) volume)) := fun n ↦ by
      have hp : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (pDCan hadm U q.1 x q.2) *
            ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ q.2 w *
              transitionProb (pDCan hadm D) (t - q.1) w (V₀ n) volume)) :=
        (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm U).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).mul
          (measurable_inner_jump_transitionProb hadm (D := D) hK₂.isClosed.measurableSet
            (hV₀_meas n) t)
      exact hp.lintegral_prod_right'
    have hmono_s : Monotone (fun n s ↦ ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in K₂, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w (V₀ n) volume)) := fun m n hmn s ↦ by
      refine setLIntegral_mono' hK₁.isClosed.measurableSet fun z _ ↦
        mul_le_mul_of_nonneg_left
          (setLIntegral_mono' hK₂.isClosed.measurableSet fun w _ ↦ ?_) zero_le
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hJ_nn z w))
      by_cases hs : s < t
      · rw [transitionProb_apply, transitionProb_apply]
        exact setIntegral_mono_set
          ((pDCan_integrableOn_and_survivalProb_le_one hadm hD
            (sub_pos.mpr hs) w).1.mono_set ((hV₀_sub n).trans hVD))
          (ae_of_all _ fun y ↦ pDCan_nonneg hadm D (t - s) w y) (hV₀_mono hmn).eventuallySubset
      · have hle : t - s ≤ 0 := sub_nonpos.mpr (not_lt.mp hs)
        simp [transitionProb_apply, pDCan_eq_zero_of_nonpos hadm D hle]
    rw [setLIntegral_congr_fun measurableSet_Icc hsup_z, lintegral_iSup hm_s hmono_s]
    exact iSup_le fun n ↦ compact_ennreal_bound hadm hD hU hUD hK₁ hK₂ hK₁U
      (hK₂V'.trans (hV'V.trans hVD)) (hdisj.mono_right hK₂V') (hV₀_meas n) (hV₀_fin n)
      (hV₀_sub n) hVD hx ha hab hb
  -- Step 2: Pass compact `K₂ ⊆ V'` to `V'`.
  have hstep_V' : ∀ {K₁ : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ},
      IsCompact K₁ → K₁ ⊆ U → 0 < a → a < b → b < t →
      ∫⁻ s in Icc a b, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) ≤ rhs := by
    intro K₁ a b hK₁ hK₁U ha hab hb
    let V'_m : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun m ↦ V' ∩ Metric.closedBall 0 (m : ℝ)
    have hV'm_meas : ∀ m, MeasurableSet (V'_m m) := fun m ↦
      hV'.inter Metric.isClosed_closedBall.measurableSet
    have hV'm_fin : ∀ m, volume (V'_m m) ≠ ⊤ := fun m ↦
      ((measure_mono Set.inter_subset_right).trans_lt
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)).measure_lt_top).ne
    have hV'm_mono : Monotone V'_m := fun m₁ m₂ hm ↦
      Set.inter_subset_inter_right V' (Metric.closedBall_subset_closedBall (by exact_mod_cast hm))
    have hV'm_union : ⋃ m, V'_m m = V' := by
      ext w; simp only [V'_m, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right]
      refine ⟨fun ⟨_, hw, _⟩ ↦ hw, fun hw ↦ ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_ge ‖w‖
      exact ⟨m, hw, hm⟩
    have hstep_m : ∀ m,
        ∫⁻ s in Icc a b, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
            ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
              transitionProb (pDCan hadm D) (t - s) w V volume) ≤ rhs := by
      intro m
      obtain ⟨K₂_seq, hK₂_mono, hK₂_c, hK₂_sub, hK₂_null⟩ :=
        exists_monotone_compact_exhaustion_ae (hV'm_meas m) (hV'm_fin m)
      have hK₂_Union_meas : MeasurableSet (⋃ k, K₂_seq k) :=
        MeasurableSet.iUnion fun k ↦ (hK₂_c k).isClosed.measurableSet
      have hsub_union : ⋃ k, K₂_seq k ⊆ V'_m m := Set.iUnion_subset hK₂_sub
      have hae_eq : ∀ s z,
          ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) =
          ∫⁻ w in ⋃ k, K₂_seq k, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) := fun s z ↦ by
        rw [← lintegral_indicator (hV'm_meas m), ← lintegral_indicator hK₂_Union_meas]
        refine lintegral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr hK₂_null] with w hw
        by_cases hwu : w ∈ ⋃ k, K₂_seq k
        · simp [hwu, hsub_union hwu]
        · have hwv : w ∉ V'_m m := fun hm' ↦ hw ⟨hm', hwu⟩
          simp [hwu, hwv]
      have hsup_w : ∀ s z,
          ∫⁻ w in ⋃ k, K₂_seq k, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) =
          ⨆ k, ∫⁻ w in K₂_seq k, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) := fun s z ↦ by
        let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w ↦
          ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume)
        have hg_m : Measurable g := ENNReal.measurable_ofReal.comp
          ((hJ_meas.comp (measurable_const.prodMk measurable_id)).mul
            ((measurable_transitionProb_pDCan hadm (D := D) hV t).comp
              (measurable_const.prodMk measurable_id)))
        have h_ind : ∀ k, ∫⁻ w in K₂_seq k, g w = ∫⁻ w, (K₂_seq k).indicator g w := fun k ↦
          (lintegral_indicator (hK₂_c k).isClosed.measurableSet g).symm
        change ∫⁻ w in ⋃ k, K₂_seq k, g w = ⨆ k, ∫⁻ w in K₂_seq k, g w
        rw [← lintegral_indicator hK₂_Union_meas]
        simp_rw [h_ind]
        rw [← lintegral_iSup (fun k ↦ hg_m.indicator (hK₂_c k).isClosed.measurableSet)
          (fun k₁ k₂ hk w ↦ by
            by_cases hw : w ∈ K₂_seq k₁
            · simp [hw, hK₂_mono hk hw]
            · simp [hw])]
        congr 1; ext w
        by_cases hwu : w ∈ ⋃ k, K₂_seq k
        · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hwu
          refine le_antisymm ?_ (iSup_le fun k ↦ by by_cases hwk : w ∈ K₂_seq k <;> simp [hwk, hwu])
          exact le_iSup_of_le k₀ (by simp [hk₀, hwu])
        · have hnot : ∀ k, w ∉ K₂_seq k := fun k hk ↦ hwu (Set.mem_iUnion.mpr ⟨k, hk⟩)
          simp [hwu, hnot]
      have hm_s : ∀ k, Measurable (fun s ↦ ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂_seq k, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume)) := fun k ↦ by
        have hp : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (pDCan hadm U q.1 x q.2) *
              ∫⁻ w in K₂_seq k, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ q.2 w *
                transitionProb (pDCan hadm D) (t - q.1) w V volume)) :=
          (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm U).comp
            (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).mul
            (measurable_inner_jump_transitionProb hadm (D := D) (hK₂_c k).isClosed.measurableSet
              hV t)
        exact hp.lintegral_prod_right'
      have hmono_s : Monotone (fun k s ↦ ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂_seq k, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume)) := fun k₁ k₂ hk s ↦
        setLIntegral_mono' hK₁.isClosed.measurableSet fun z _ ↦
          mul_le_mul_of_nonneg_left (lintegral_mono_set (hK₂_mono hk)) zero_le
      have hm_z : ∀ s k, Measurable (fun z ↦ ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂_seq k, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume)) := fun s k ↦
        (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm U).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
          ((measurable_inner_jump_transitionProb hadm (D := D) (hK₂_c k).isClosed.measurableSet
            hV t).comp (measurable_const.prodMk measurable_id))
      have hmono_z : ∀ s, Monotone (fun k z ↦ ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in K₂_seq k, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume)) := fun s k₁ k₂ hk z ↦
        mul_le_mul_of_nonneg_left (lintegral_mono_set (hK₂_mono hk)) zero_le
      have heq_main :
          ∫⁻ s in Icc a b, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
              ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
                transitionProb (pDCan hadm D) (t - s) w V volume) =
          ⨆ k, ∫⁻ s in Icc a b, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
              ∫⁻ w in K₂_seq k, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
                transitionProb (pDCan hadm D) (t - s) w V volume) := by
        rw [← lintegral_iSup hm_s hmono_s]
        refine setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        rw [← lintegral_iSup (hm_z s) (hmono_z s)]
        refine setLIntegral_congr_fun hK₁.isClosed.measurableSet fun z _ ↦ ?_
        rw [hae_eq s z, hsup_w s z, ENNReal.mul_iSup]
      rw [heq_main]
      exact iSup_le fun k ↦ hstep_V hK₁ (hK₂_c k) hK₁U ((hK₂_sub k).trans Set.inter_subset_left)
        ha hab hb
    have hsup_V' : ∀ s z,
        ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume) =
        ⨆ m, ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume) := fun s z ↦ by
      let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun w ↦
        ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume)
      have hg_m : Measurable g := ENNReal.measurable_ofReal.comp
        ((hJ_meas.comp (measurable_const.prodMk measurable_id)).mul
          ((measurable_transitionProb_pDCan hadm (D := D) hV t).comp
            (measurable_const.prodMk measurable_id)))
      have h_ind : ∀ m, ∫⁻ w in V'_m m, g w = ∫⁻ w, (V'_m m).indicator g w := fun m ↦
        (lintegral_indicator (hV'm_meas m) g).symm
      change ∫⁻ w in V', g w = ⨆ m, ∫⁻ w in V'_m m, g w
      rw [← lintegral_indicator hV']
      simp_rw [h_ind]
      rw [← lintegral_iSup (fun m ↦ hg_m.indicator (hV'm_meas m))
        (fun m₁ m₂ hm w ↦ by
          by_cases hw : w ∈ V'_m m₁
          · simp [hw, hV'm_mono hm hw]
          · simp [hw])]
      congr 1; ext w
      by_cases hw : w ∈ V'
      · obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp (hV'm_union.symm ▸ hw)
        refine le_antisymm ?_ (iSup_le fun m ↦ by by_cases hwm : w ∈ V'_m m <;> simp [hwm, hw])
        exact le_iSup_of_le m₀ (by simp [hm₀, hw])
      · have hnot : ∀ m, w ∉ V'_m m := fun m hm ↦ hw (hm.1)
        simp [hw, hnot]
    have hm_s : ∀ m, Measurable (fun s ↦ ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume)) := fun m ↦ by
      have hp : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (pDCan hadm U q.1 x q.2) *
            ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ q.2 w *
              transitionProb (pDCan hadm D) (t - q.1) w V volume)) :=
        (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm U).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).mul
          (measurable_inner_jump_transitionProb hadm (D := D) (hV'm_meas m) hV t)
      exact hp.lintegral_prod_right'
    have hmono_s : Monotone (fun m s ↦ ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume)) := fun m₁ m₂ hm s ↦
      setLIntegral_mono' hK₁.isClosed.measurableSet fun z _ ↦
        mul_le_mul_of_nonneg_left (lintegral_mono_set (hV'm_mono hm)) zero_le
    have hm_z : ∀ s m, Measurable (fun z ↦ ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume)) := fun s m ↦
      (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm U).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
        ((measurable_inner_jump_transitionProb hadm (D := D) (hV'm_meas m) hV t).comp
          (measurable_const.prodMk measurable_id))
    have hmono_z : ∀ s, Monotone (fun m z ↦ ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume)) := fun s m₁ m₂ hm z ↦
      mul_le_mul_of_nonneg_left (lintegral_mono_set (hV'm_mono hm)) zero_le
    have heq_main :
        ∫⁻ s in Icc a b, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
            ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
              transitionProb (pDCan hadm D) (t - s) w V volume) =
        ⨆ m, ∫⁻ s in Icc a b, ∫⁻ z in K₁, ENNReal.ofReal (pDCan hadm U s x z) *
            ∫⁻ w in V'_m m, ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
              transitionProb (pDCan hadm D) (t - s) w V volume) := by
      rw [← lintegral_iSup hm_s hmono_s]
      refine setLIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      rw [← lintegral_iSup (hm_z s) (hmono_z s)]
      refine setLIntegral_congr_fun hK₁.isClosed.measurableSet fun z _ ↦ ?_
      rw [hsup_V' s z, ENNReal.mul_iSup]
    rw [heq_main]
    exact iSup_le hstep_m
  -- Step 3: Pass compact `K₁ ⊆ U` to open `U`.
  have hstep_U : ∀ {a b : ℝ}, 0 < a → a < b → b < t →
      ∫⁻ s in Icc a b, ∫⁻ z in U, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) ≤ rhs := by
    intro a b ha hab hb
    have hex_K₁ : ∃ K₁ : ℕ → Set (EuclideanSpace ℝ (Fin d)),
        (∀ k, IsCompact (K₁ k)) ∧ (∀ k, K₁ k ⊆ U) ∧ Monotone K₁ ∧ ⋃ k, K₁ k = U := by
      by_cases hUc : Uᶜ.Nonempty
      · let K₁ : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
          Metric.closedBall 0 (k : ℝ) ∩ {z | ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z Uᶜ}
        refine ⟨K₁, fun k ↦ (isCompact_closedBall 0 (k : ℝ)).inter_right
            (isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)),
          fun k z hz ↦ ?_, fun k₁ k₂ hk z hz ↦ ?_, ?_⟩
        · by_contra hzU
          have h0 : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzU
          have hz2 : ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z Uᶜ := hz.2
          rw [h0] at hz2
          exact absurd hz2 (not_le_of_gt (by positivity))
        · refine ⟨Metric.closedBall_subset_closedBall (by exact_mod_cast hk) hz.1, ?_⟩
          have hinv : ((k₂ : ℝ) + 1)⁻¹ ≤ ((k₁ : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
          exact hinv.trans hz.2
        · ext z
          refine ⟨fun hz ↦ ?_, fun hzU ↦ ?_⟩
          · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
            by_contra hzU
            have h0 : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzU
            have hz2 : ((k : ℝ) + 1)⁻¹ ≤ Metric.infDist z Uᶜ := hk.2
            rw [h0] at hz2
            exact absurd hz2 (not_le_of_gt (by positivity))
          · obtain ⟨k₁, hk₁⟩ := exists_nat_ge ‖z‖
            have hpos : 0 < Metric.infDist z Uᶜ := by
              by_contra hle
              rw [not_lt] at hle
              have h0 : Metric.infDist z Uᶜ = 0 := le_antisymm hle Metric.infDist_nonneg
              exact ((hU.isClosed_compl.mem_iff_infDist_zero hUc).mpr h0) hzU
            obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt hpos
            refine Set.mem_iUnion.mpr ⟨max k₁ k₂, ?_, ?_⟩
            · simp only [Metric.mem_closedBall, dist_zero_right]
              exact hk₁.trans (by exact_mod_cast le_max_left k₁ k₂)
            · have h1 : (((max k₁ k₂ : ℕ) : ℝ) + 1)⁻¹ ≤ ((k₂ : ℝ) + 1)⁻¹ :=
                inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_right k₁ k₂))
              exact h1.trans (by simpa [one_div] using hk₂.le)
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc
        refine ⟨fun k ↦ Metric.closedBall 0 (k : ℝ),
          fun k ↦ isCompact_closedBall 0 (k : ℝ),
          fun _ _ _ ↦ by rw [hUc]; trivial,
          fun k₁ k₂ hk ↦ Metric.closedBall_subset_closedBall (by exact_mod_cast hk), ?_⟩
        ext z
        simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, hUc, Set.mem_univ,
          iff_true]
        exact exists_nat_ge ‖z‖
    obtain ⟨K₁, hK₁_c, hK₁_sub, hK₁_mono, hK₁_union⟩ := hex_K₁
    have hsup_U : ∀ s,
        ∫⁻ z in U, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) =
        ⨆ k, ∫⁻ z in K₁ k, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) := fun s ↦ by
      let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun z ↦
        ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume)
      have hg_m : Measurable g :=
        (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm U).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).mul
          ((measurable_inner_jump_transitionProb hadm (D := D) hV' hV t).comp
            (measurable_const.prodMk measurable_id))
      have h_ind : ∀ k, ∫⁻ z in K₁ k, g z = ∫⁻ z, (K₁ k).indicator g z := fun k ↦
        (lintegral_indicator (hK₁_c k).isClosed.measurableSet g).symm
      change ∫⁻ z in U, g z = ⨆ k, ∫⁻ z in K₁ k, g z
      rw [← lintegral_indicator hU.measurableSet]
      simp_rw [h_ind]
      rw [← lintegral_iSup (fun k ↦ hg_m.indicator (hK₁_c k).isClosed.measurableSet)
        (fun k₁ k₂ hk z ↦ by
          by_cases hz : z ∈ K₁ k₁
          · simp [hz, hK₁_mono hk hz]
          · simp [hz])]
      congr 1; ext z
      by_cases hz : z ∈ U
      · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hK₁_union.symm ▸ hz)
        refine le_antisymm ?_ (iSup_le fun k ↦ by by_cases hzk : z ∈ K₁ k <;> simp [hzk, hz])
        exact le_iSup_of_le k₀ (by simp [hk₀, hz])
      · have hnot : ∀ k, z ∉ K₁ k := fun k hk ↦ hz (hK₁_sub k hk)
        simp [hz, hnot]
    have hm_s : ∀ k, Measurable (fun s ↦ ∫⁻ z in K₁ k, ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume)) := fun k ↦ by
      have hp : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (pDCan hadm U q.1 x q.2) *
            ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ q.2 w *
              transitionProb (pDCan hadm D) (t - q.1) w V volume)) :=
        (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm U).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).mul
          (measurable_inner_jump_transitionProb hadm (D := D) hV' hV t)
      exact hp.lintegral_prod_right'
    have hmono_s : Monotone (fun k s ↦ ∫⁻ z in K₁ k, ENNReal.ofReal (pDCan hadm U s x z) *
        ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume)) := fun k₁ k₂ hk s ↦
      lintegral_mono_set (hK₁_mono hk)
    rw [setLIntegral_congr_fun measurableSet_Icc (fun s _ ↦ hsup_U s),
      lintegral_iSup hm_s hmono_s]
    exact iSup_le fun k ↦ hstep_V' (hK₁_c k) (hK₁_sub k) ha hab hb
  -- Step 4: Pass `Icc a_n b_n` to `Ioo 0 t`.
  have hstep_full :
      ∫⁻ s in Ioo 0 t, ∫⁻ z in U, ENNReal.ofReal (pDCan hadm U s x z) *
          ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
            transitionProb (pDCan hadm D) (t - s) w V volume) ≤ rhs := by
    let I_n : ℕ → Set ℝ := fun n ↦ Icc (t / ((n : ℝ) + 3)) (t - t / ((n : ℝ) + 3))
    have hIn_m : ∀ n, MeasurableSet (I_n n) := fun _ ↦ measurableSet_Icc
    have hIn_mono : Monotone I_n := fun m n hmn ↦ by
      have hdiv : t / ((n : ℝ) + 3) ≤ t / ((m : ℝ) + 3) :=
        div_le_div_of_nonneg_left ht.le (by positivity) (by gcongr)
      exact Icc_subset_Icc hdiv (by linarith)
    have hIn_union : ⋃ n, I_n n = Ioo 0 t := by
      ext s
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
        have hpos : 0 < t / ((n : ℝ) + 3) := div_pos ht (by positivity)
        exact ⟨hpos.trans_le hn.1, hn.2.trans_lt (by linarith)⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (lt_min hs.1 (sub_pos.mpr hs.2)) ht)
        refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
        · have h1 : t / ((n : ℝ) + 3) ≤ t * (1 / ((n : ℝ) + 1)) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
          have h2 : t * (1 / ((n : ℝ) + 1)) < min s (t - s) := by
            calc t * (1 / ((n : ℝ) + 1)) < t * (min s (t - s) / t) :=
                  mul_lt_mul_of_pos_left hn ht
              _ = min s (t - s) := mul_div_cancel₀ _ ht.ne'
          exact (h1.trans h2.le).trans (min_le_left _ _)
        · have h1 : t / ((n : ℝ) + 3) ≤ t * (1 / ((n : ℝ) + 1)) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left ht.le (by positivity) (by linarith)
          have h2 : t * (1 / ((n : ℝ) + 1)) < min s (t - s) := by
            calc t * (1 / ((n : ℝ) + 1)) < t * (min s (t - s) / t) :=
                  mul_lt_mul_of_pos_left hn ht
              _ = min s (t - s) := mul_div_cancel₀ _ ht.ne'
          linarith [min_le_right s (t - s)]
    let f_s : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ z in U, ENNReal.ofReal (pDCan hadm U s x z) *
      ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ z w *
        transitionProb (pDCan hadm D) (t - s) w V volume)
    have hf_m : Measurable f_s := by
      have hp : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (pDCan hadm U q.1 x q.2) *
            ∫⁻ w in V', ENNReal.ofReal (stableLikeJumpKernel β α ψ κ q.2 w *
              transitionProb (pDCan hadm D) (t - q.1) w V volume)) :=
        (ENNReal.measurable_ofReal.comp ((measurable_pDCan hadm U).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))).mul
          (measurable_inner_jump_transitionProb hadm (D := D) hV' hV t)
      exact hp.lintegral_prod_right'
    have h_ind : ∀ n, ∫⁻ s in I_n n, f_s s = ∫⁻ s, (I_n n).indicator f_s s := fun n ↦
      (lintegral_indicator (hIn_m n) f_s).symm
    rw [← lintegral_indicator measurableSet_Ioo]
    have hsup_eq : ∫⁻ s, (Ioo 0 t).indicator f_s s = ⨆ n, ∫⁻ s in I_n n, f_s s := by
      simp_rw [h_ind]
      rw [← lintegral_iSup (fun n ↦ hf_m.indicator (hIn_m n)) (fun m n hmn s ↦ by
        by_cases hs : s ∈ I_n m
        · simp [hs, hIn_mono hmn hs]
        · simp [hs])]
      congr 1; ext s
      by_cases hs : s ∈ Ioo 0 t
      · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp (hIn_union.symm ▸ hs)
        refine le_antisymm ?_ (iSup_le fun n ↦ by by_cases hsn : s ∈ I_n n <;> simp [hsn, hs])
        exact le_iSup_of_le n₀ (by simp [hn₀, hs])
      · have hnot : ∀ n, s ∉ I_n n := fun n hn ↦ hs (hIn_union ▸ Set.mem_iUnion.mpr ⟨n, hn⟩)
        simp [hs, hnot]
    rw [hsup_eq]
    refine iSup_le fun n ↦ hstep_U (div_pos ht (by positivity)) ?_ ?_
    · have h3 : 2 * t < ((n : ℝ) + 3) * t := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : t / ((n : ℝ) + 3) < t / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · have hpos : 0 < t / ((n : ℝ) + 3) := div_pos ht (by positivity)
      linarith
  -- Step 5: Compare Bochner integrals against `ℝ≥0∞` lintegrals and conclude in `ℝ`.
  have hboch :
      ENNReal.ofReal (∫ s in Ioo 0 t, ∫ z in U, pDCan hadm U s x z *
        ∫ w in V', stableLikeJumpKernel β α ψ κ z w *
          transitionProb (pDCan hadm D) (t - s) w V volume) ≤ rhs := by
    refine le_trans (ofReal_integral_le_lintegral fun s ↦ ?_) (le_trans ?_ hstep_full)
    · exact setIntegral_nonneg hU.measurableSet fun z _ ↦
        mul_nonneg (pDCan_nonneg hadm U s x z)
          (setIntegral_nonneg hV' fun w _ ↦
            mul_nonneg (hJ_nn z w)
              (setIntegral_nonneg hV fun y _ ↦ pDCan_nonneg hadm D (t - s) w y))
    refine setLIntegral_mono' measurableSet_Ioo fun s _ ↦ ?_
    refine le_trans (ofReal_integral_le_lintegral fun z ↦ ?_) ?_
    · exact mul_nonneg (pDCan_nonneg hadm U s x z)
        (setIntegral_nonneg hV' fun w _ ↦
          mul_nonneg (hJ_nn z w)
            (setIntegral_nonneg hV fun y _ ↦ pDCan_nonneg hadm D (t - s) w y))
    refine setLIntegral_mono' hU.measurableSet fun z _ ↦ ?_
    rw [ENNReal.ofReal_mul (pDCan_nonneg hadm U s x z)]
    refine mul_le_mul_of_nonneg_left (ofReal_integral_le_lintegral fun w ↦ ?_) zero_le
    exact mul_nonneg (hJ_nn z w)
      (setIntegral_nonneg hV fun y _ ↦ pDCan_nonneg hadm D (t - s) w y)
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hboch

end IkedaWatanabeLower

end ProbabilityTheory
