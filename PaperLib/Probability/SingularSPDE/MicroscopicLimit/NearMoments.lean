module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.CoordMartingale

/-!
# Moment Bounds and Coordinate Adaptedness for Near-Stationary Approximations

Provides general $L^1$/$L^2$/$L^4$ integral bounds, continuity of `lineCompactBoxSup`,
`coordNearFiltration`-measurability of `sheLinearMartingale` and `sheQuadMartingale`, and
uniform-in-$N$ $L^2$/$L^4$ estimates for `patchedNearTimeInterp` and its martingale functionals.
-/

@[expose] public section

open Filter MeasureTheory Set Real
open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff

namespace ProbabilityTheory.MicroscopicLimit

section GeneralMomentHelpers

/-- If `X N → 0` in probability and `‖X N‖_{L²(P N)}` is eventually uniformly bounded, then
`∫ |X N| ∂P N → 0`. -/
lemma tendsto_integral_abs_zero_of_tendsto_prob_zero_sq_bd
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {X : ∀ N : ℕ, Ω N → ℝ}
    (hm : ∀ᶠ N in atTop, AEMeasurable (X N) (P N))
    (hprob : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {om | δ < |X N om|}) atTop (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hsq : ∀ᶠ N in atTop,
      Integrable (fun om ↦ |X N om| ^ 2) (P N) ∧ ∫ om, |X N om| ^ 2 ∂P N ≤ C) :
    Tendsto (fun N ↦ ∫ om, |X N om| ∂P N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / 4
  let t : ℝ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have ht : 0 < t := by dsimp only [t]; positivity
  have htC : (t / 2) * C ≤ ε / 4 := by
    dsimp only [t]
    calc (ε / (2 * (C + 1)) / 2) * C = (ε / 4) * (C / (C + 1)) := by field_simp; ring
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).mpr (by linarith))
          (by positivity)
      _ = ε / 4 := mul_one _
  have hpr_tend := eventually_atTop.mpr
    ((Metric.tendsto_atTop.mp (hprob δ hδ)) (ε / 4 * (2 * t)) (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm.and (hpr_tend.and hsq))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hXm, hprN, hsq_int, hsq_bd⟩ := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  let Xm : Ω N → ℝ := hXm.mk (X N)
  have hXm_m : Measurable Xm := hXm.measurable_mk
  have hX_ae : X N =ᵐ[P N] Xm := hXm.ae_eq_mk
  let S : Set (Ω N) := {om | δ < |Xm om|}
  have hSm : MeasurableSet S := measurableSet_Ioi.preimage (continuous_abs.measurable.comp hXm_m)
  have hS_ae : {om | δ < |X N om|} =ᵐ[P N] S :=
    hX_ae.mono fun om hom ↦ by simp only [Set.mem_ofPred_eq, S, hom]
  have hX1 : Integrable (fun om ↦ |X N om|) (P N) :=
    (hsq_int.add (integrable_const (1 : ℝ))).mono'
      (continuous_abs.measurable.comp_aemeasurable hXm).aestronglyMeasurable
      (Eventually.of_forall fun om ↦ by
        simp only [Real.norm_eq_abs, abs_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|X N om| - 1)])
  have hind : Integrable (S.indicator fun _ ↦ (2 * t)⁻¹) (P N) :=
    (integrable_const (2 * t)⁻¹).indicator hSm
  have hpt : ∀ om : Ω N,
      |Xm om| ≤ δ + (S.indicator fun _ ↦ (2 * t)⁻¹) om + (t / 2) * |Xm om| ^ 2 := by
    intro om
    by_cases hom : om ∈ S
    · rw [Set.indicator_of_mem hom]
      have hquad : 0 ≤ (t * |Xm om| - 1) ^ 2 := sq_nonneg _
      have hlin : |Xm om| ≤ (2 * t)⁻¹ + (t / 2) * |Xm om| ^ 2 := by
        have hmul : t * |Xm om| ≤ 1 / 2 + (t ^ 2 / 2) * |Xm om| ^ 2 := by linarith
        calc |Xm om| = t⁻¹ * (t * |Xm om|) := by field_simp [ht.ne']
          _ ≤ t⁻¹ * (1 / 2 + (t ^ 2 / 2) * |Xm om| ^ 2) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = (2 * t)⁻¹ + (t / 2) * |Xm om| ^ 2 := by field_simp [ht.ne']
      linarith
    · rw [Set.indicator_of_notMem hom]
      have hle : |Xm om| ≤ δ := not_lt.mp hom
      linarith [mul_nonneg (by positivity : 0 ≤ t / 2) (sq_nonneg (|Xm om|))]
  have hXm_int : Integrable (fun om ↦ |Xm om|) (P N) :=
    Integrable.congr hX1 (hX_ae.mono fun _ h ↦ by simp [h])
  have hXm_sq_int : Integrable (fun om ↦ |Xm om| ^ 2) (P N) :=
    Integrable.congr hsq_int (hX_ae.mono fun _ h ↦ by simp [h])
  have hmaj1 : Integrable (fun om ↦ δ + (S.indicator fun _ ↦ (2 * t)⁻¹) om) (P N) :=
    (integrable_const δ).add hind
  have hmaj : Integrable (fun om ↦ δ + (S.indicator fun _ ↦ (2 * t)⁻¹) om +
      (t / 2) * |Xm om| ^ 2) (P N) :=
    hmaj1.add (hXm_sq_int.const_mul _)
  have hint_mono := integral_mono hXm_int hmaj hpt
  rw [integral_add hmaj1 (hXm_sq_int.const_mul _),
    integral_add (integrable_const δ) hind, integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_indicator hSm, setIntegral_const, smul_eq_mul, integral_const_mul,
    Measure.real_def] at hint_mono
  have hP_eq : P N S = P N {om | δ < |X N om|} := measure_congr hS_ae.symm
  have hpr_lt : (P N S).toReal < ε / 4 * (2 * t) := by
    rw [hP_eq]
    rw [Measure.real_def, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hprN
    exact hprN
  have hpr_mul : (P N S).toReal * (2 * t)⁻¹ ≤ ε / 4 := by
    calc (P N S).toReal * (2 * t)⁻¹ ≤ (ε / 4 * (2 * t)) * (2 * t)⁻¹ :=
          mul_le_mul_of_nonneg_right hpr_lt.le (by positivity)
      _ = ε / 4 := by field_simp [ht.ne']
  have heq_x1 : ∫ om, |X N om| ∂P N = ∫ om, |Xm om| ∂P N :=
    integral_congr_ae (hX_ae.mono fun _ h ↦ by simp [h])
  have heq_x2 : ∫ om, |Xm om| ^ 2 ∂P N = ∫ om, |X N om| ^ 2 ∂P N :=
    integral_congr_ae (hX_ae.mono fun _ h ↦ by simp [h])
  calc ∫ om, |X N om| ∂P N = ∫ om, |Xm om| ∂P N := heq_x1
    _ ≤ δ + (P N S).toReal * (2 * t)⁻¹ + (t / 2) * ∫ om, |Xm om| ^ 2 ∂P N := hint_mono
    _ = δ + (P N S).toReal * (2 * t)⁻¹ + (t / 2) * ∫ om, |X N om| ^ 2 ∂P N := by rw [heq_x2]
    _ ≤ ε / 4 + ε / 4 + (t / 2) * C :=
        add_le_add (add_le_add le_rfl hpr_mul) (mul_le_mul_of_nonneg_left hsq_bd (by positivity))
    _ ≤ ε / 4 + ε / 4 + ε / 4 := by linarith
    _ < ε := by linarith

/-- Elementary Cauchy-Schwarz for finite measures:
`(∫ g ∂μ)^2 ≤ μ.real univ * ∫ g^2 ∂μ`. -/
lemma sq_integral_le_mul_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, g x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, g x ^ 2 ∂μ := by
  have hg1 : Integrable g μ :=
    (hg2.add (integrable_const (1 : ℝ))).mono' hgm
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x)])
  let m : ℝ := μ.real univ
  let c : ℝ := ∫ x, g x ∂μ
  have h_expand : ∀ x : α,
      (m * g x - c) ^ 2 = (m ^ 2 * g x ^ 2 - (2 * m * c) * g x) + c ^ 2 := fun x ↦ by ring
  have hint_nn : 0 ≤ ∫ x, (m * g x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hint_eq : ∫ x, (m * g x - c) ^ 2 ∂μ =
      m ^ 2 * ∫ x, g x ^ 2 ∂μ - 2 * m * c * ∫ x, g x ∂μ + c ^ 2 * m := by
    simp_rw [h_expand]
    have h1 : Integrable (fun x ↦ m ^ 2 * g x ^ 2 - (2 * m * c) * g x) μ :=
      (hg2.const_mul (m ^ 2)).sub (hg1.const_mul (2 * m * c))
    rw [integral_add h1 (integrable_const (c ^ 2)), integral_sub (hg2.const_mul (m ^ 2))
      (hg1.const_mul (2 * m * c)), integral_const_mul, integral_const_mul, integral_const,
      smul_eq_mul, mul_comm m (c ^ 2)]
  rw [hint_eq] at hint_nn
  change 0 ≤ m ^ 2 * ∫ x, g x ^ 2 ∂μ - 2 * m * c * c + c ^ 2 * m at hint_nn
  have hm_sq : m * c ^ 2 ≤ m ^ 2 * ∫ x, g x ^ 2 ∂μ := by linarith
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hm0 | hm_pos
  · have hμ0 : μ univ = 0 := by
      have hlt : μ univ ≠ ⊤ := measure_ne_top μ univ
      rw [Measure.real_def, eq_comm, ENNReal.toReal_eq_zero_iff] at hm0
      exact hm0.resolve_right hlt
    have hμ_bot : μ = 0 := Measure.measure_univ_eq_zero.mp hμ0
    simp [hμ_bot]
  · have hm_pos' : 0 < m := hm_pos
    calc c ^ 2 = (m * c ^ 2) / m := (mul_div_cancel_left₀ _ hm_pos'.ne').symm
      _ ≤ (m ^ 2 * ∫ x, g x ^ 2 ∂μ) / m := div_le_div_of_nonneg_right hm_sq hm_pos'.le
      _ = m * ∫ x, g x ^ 2 ∂μ := by rw [sq, mul_assoc, mul_div_cancel_left₀ _ hm_pos'.ne']

/-- Elementary $L^4$ integral bound for finite measures:
`(∫ g ∂μ)^4 ≤ (μ.real univ)^3 * ∫ g^4 ∂μ`. -/
lemma pow4_integral_le_mul_integral_pow4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hgm : AEStronglyMeasurable g μ)
    (hg4 : Integrable (fun x ↦ g x ^ 4) μ) :
    (∫ x, g x ∂μ) ^ 4 ≤ μ.real univ ^ 3 * ∫ x, g x ^ 4 ∂μ := by
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ :=
    (hg4.add (integrable_const (1 : ℝ))).mono' (hgm.pow 2)
      (Eventually.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g x)), Pi.add_apply]
        nlinarith [sq_nonneg (g x ^ 2 - 1)])
  have hg_sq2 : Integrable (fun x ↦ (g x ^ 2) ^ 2) μ := by
    simpa only [← pow_mul] using hg4
  have h1 := sq_integral_le_mul_integral_sq hgm hg2
  have h2 := sq_integral_le_mul_integral_sq (hgm.pow 2) hg_sq2
  have h1_sq : ((∫ x, g x ∂μ) ^ 2) ^ 2 ≤ (μ.real univ * ∫ x, g x ^ 2 ∂μ) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  calc (∫ x, g x ∂μ) ^ 4 = ((∫ x, g x ∂μ) ^ 2) ^ 2 := by ring
    _ ≤ (μ.real univ * ∫ x, g x ^ 2 ∂μ) ^ 2 := h1_sq
    _ = μ.real univ ^ 2 * (∫ x, g x ^ 2 ∂μ) ^ 2 := by ring
    _ ≤ μ.real univ ^ 2 * (μ.real univ * ∫ x, (g x ^ 2) ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = μ.real univ ^ 3 * ∫ x, g x ^ 4 ∂μ := by
        have h4 : (fun x ↦ (g x ^ 2) ^ 2) = fun x ↦ g x ^ 4 := funext fun x ↦ by ring
        rw [h4]; ring

/-- Continuity of `f ↦ lineCompactBoxSup K f z₀` on `C(ℝ, ℝ)` for `0 ≤ K`. -/
lemma continuous_lineCompactBoxSup_left {K : ℝ} (hK : 0 ≤ K) (z₀ : C(ℝ, ℝ)) :
    Continuous (fun f : C(ℝ, ℝ) ↦ lineCompactBoxSup K f z₀) := by
  let incl : C(Icc (-K) K, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let restr : C(ℝ, ℝ) → C(Icc (-K) K, ℝ) := fun f ↦ f.comp incl
  have hrestr : Continuous restr := ContinuousMap.continuous_precomp incl
  refine continuous_iff_continuousAt.mpr fun f₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hrestr.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (restr f₀) hε)]
    with f hf
  have hdist : dist (restr f) (restr f₀) < ε := hf
  have hbox : lineCompactBoxSup K f f₀ ≤ dist (restr f) (restr f₀) :=
    (lineCompactBoxSup_le_iff hK).mpr fun x hx ↦ by
      simpa only [restr, ContinuousMap.comp_apply, incl, ContinuousMap.coe_mk, Real.dist_eq] using
        ContinuousMap.dist_apply_le_dist (f := restr f) (g := restr f₀) ⟨x, hx⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := lineCompactBoxSup_triangle hK f f₀ z₀
  have h2 := lineCompactBoxSup_triangle hK f₀ f z₀
  rw [lineCompactBoxSup_comm K f₀ f] at h2
  constructor <;> linarith

end GeneralMomentHelpers

section NearCoordAdapted

private lemma measurable_of_eval_coordNear {T : ℝ} {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] {t : ℝ}
    {g : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → C(X, ℝ)}
    (hg : ∀ x : X, Measurable[coordNearFiltration T t] (fun f ↦ g f x)) :
    Measurable[coordNearFiltration T t] g :=
  (@ContinuousMap.measurable_iff_eval X ℝ _ _ _ _ _ _ _ _
    (C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (coordNearFiltration T t) g).mpr hg

private lemma measurable_restrBox_coordNear {T : ℝ} {a b K₀ : ℝ}
    (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ T) {t : ℝ} (hbt : b ≤ t) :
    Measurable[coordNearFiltration T t]
      (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        (⟨fun p : Icc a b × Icc (-K₀) K₀ ↦
          f ⟨p.1.1, ha.trans p.1.2.1, p.1.2.2.trans hb⟩ p.2.1,
          by
            let curryH : C(Icc (0 : ℝ) T × ℝ, ℝ) ≃ₜ C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
              @Homeomorph.curry (Icc (0 : ℝ) T) ℝ ℝ _ _ _ _ inferInstance
            have heq : (fun p : Icc a b × Icc (-K₀) K₀ ↦
                f ⟨p.1.1, ha.trans p.1.2.1, p.1.2.2.trans hb⟩ p.2.1) =
                (curryH.symm f) ∘
                  (fun p ↦ (⟨p.1.1, ha.trans p.1.2.1, p.1.2.2.trans hb⟩, p.2.1)) :=
              rfl
            rw [heq]
            exact (curryH.symm f).continuous.comp
              ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk
                (continuous_subtype_val.comp continuous_snd))⟩ :
          C(Icc a b × Icc (-K₀) K₀, ℝ))) := by
  refine measurable_of_eval_coordNear fun p ↦ ?_
  dsimp only [ContinuousMap.coe_mk]
  have hle : p.1.1 ≤ t := p.1.2.2.trans hbt
  exact (coordNearFiltration_eval_measurable ⟨p.1.1, ha.trans p.1.2.1, p.1.2.2.trans hb⟩
    p.2.1).mono ((coordNearFiltration T).mono hle) le_rfl

private lemma continuous_compactPairing_evalBox {K₀ C : ℝ} (hK₀ : 1 ≤ K₀) (hC : 0 ≤ C)
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hbd : ∀ z, |ψ z| ≤ C) :
    Continuous (fun g : C(Icc (-K₀) K₀, ℝ) ↦ ∫ x in (-K₀)..K₀,
      (if hx : x ∈ Icc (-K₀) K₀ then g ⟨x, hx⟩ else 0) * ψ x) := by
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hLp : 0 < 2 * K₀ * (C + 1) := by positivity
  refine ⟨ε / (2 * K₀ * (C + 1)), div_pos hε hLp, fun {g} hg ↦ ?_⟩
  have hle : -K₀ ≤ K₀ := by linarith
  have hi : ∀ h : C(Icc (-K₀) K₀, ℝ), IntervalIntegrable
      (fun x ↦ (if hx : x ∈ Icc (-K₀) K₀ then h ⟨x, hx⟩ else 0) * ψ x)
      volume (-K₀) K₀ :=
    fun h ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      have hcont_on : ContinuousOn
          (fun x ↦ (if hx : x ∈ Icc (-K₀) K₀ then h ⟨x, hx⟩ else 0) * ψ x)
          (Icc (-K₀) K₀) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (Icc (-K₀) K₀).domRestrict
            (fun x ↦ (if hx : x ∈ Icc (-K₀) K₀ then h ⟨x, hx⟩ else 0) * ψ x) =
            fun x : Icc (-K₀) K₀ ↦ h x * ψ x.1 := by
          ext x; simp only [Set.domRestrict_apply, dite_eq_left x.2]
        rw [heq]
        exact h.continuous.mul (hψc.comp continuous_subtype_val)
      exact (hcont_on.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hi g) (hi g₀), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := -K₀) (b := K₀)
    (C := dist g g₀ * C) fun x hx ↦ ?_).trans_lt ?_
  · rw [Set.uIoc_of_le hle] at hx
    have hxIcc : x ∈ Icc (-K₀) K₀ := Ioc_subset_Icc_self hx
    rw [Real.norm_eq_abs, dite_eq_left hxIcc, dite_eq_left hxIcc, ← sub_mul, abs_mul]
    exact mul_le_mul ((Real.dist_eq _ _).symm.trans_le
      ((ContinuousMap.dist_le (f := g) (g := g₀) dist_nonneg).mp le_rfl ⟨x, hxIcc⟩))
      (hbd x) (abs_nonneg _) dist_nonneg
  · rw [show |K₀ - (-K₀)| = 2 * K₀ by rw [abs_of_nonneg (by linarith)]; ring]
    calc dist g g₀ * C * (2 * K₀) ≤ dist g g₀ * (C + 1) * (2 * K₀) := by gcongr; linarith
      _ < (ε / (2 * K₀ * (C + 1))) * (C + 1) * (2 * K₀) := by gcongr
      _ = ε := by field_simp [hLp.ne']

private lemma continuous_compactBoxTimeIntegral {a b K₀ C : ℝ} (hab : a ≤ b)
    (hK₀ : 1 ≤ K₀) (hC : 0 ≤ C) {ψ : ℝ → ℝ}
    (hψc : Continuous ψ) (hbd : ∀ z, |ψ z| ≤ C) :
    Continuous (fun g : C(Icc a b × Icc (-K₀) K₀, ℝ) ↦
      ∫ s in a..b, ∫ x in (-K₀)..K₀,
        (if hs : s ∈ Icc a b then if hx : x ∈ Icc (-K₀) K₀ then g (⟨s, hs⟩, ⟨x, hx⟩)
          else 0 else 0) * ψ x) := by
  have hslice : ∀ g : C(Icc a b × Icc (-K₀) K₀, ℝ),
      ContinuousOn (fun s ↦ ∫ x in (-K₀)..K₀,
        (if hs : s ∈ Icc a b then if hx : x ∈ Icc (-K₀) K₀ then g (⟨s, hs⟩, ⟨x, hx⟩)
          else 0 else 0) * ψ x) (Icc a b) := fun g ↦ by
    let sl : C(Icc a b, C(Icc (-K₀) K₀, ℝ)) :=
      ⟨fun s ↦
          ⟨fun x ↦ g (s, x), g.continuous.comp (continuous_const.prodMk continuous_id)⟩, by
        let ch : C(Icc a b × Icc (-K₀) K₀, ℝ) ≃ₜ C(Icc a b, C(Icc (-K₀) K₀, ℝ)) :=
          @Homeomorph.curry (Icc a b) (Icc (-K₀) K₀) ℝ _ _ _ _ inferInstance
        exact (ch g).continuous⟩
    have hcont : Continuous (fun s : Icc a b ↦ ∫ x in (-K₀)..K₀,
        (if hx : x ∈ Icc (-K₀) K₀ then (sl s) ⟨x, hx⟩ else 0) * ψ x) :=
      (continuous_compactPairing_evalBox hK₀ hC hψc hbd).comp sl.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : (Icc a b).domRestrict (fun s ↦ ∫ x in (-K₀)..K₀,
          (if hs : s ∈ Icc a b then
            if hx : x ∈ Icc (-K₀) K₀ then g (⟨s, hs⟩, ⟨x, hx⟩) else 0 else 0) *
              ψ x) =
        fun s : Icc a b ↦ ∫ x in (-K₀)..K₀,
          (if hx : x ∈ Icc (-K₀) K₀ then (sl s) ⟨x, hx⟩ else 0) * ψ x := by
      ext s; simp only [Set.domRestrict_apply, dite_eq_left s.2]; rfl
    rw [hres]; exact hcont
  refine continuous_iff_continuousAt.mpr fun g₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hLp : 0 < (b - a + 1) * (2 * K₀ * (C + 1)) := by
    have : 0 ≤ b - a := sub_nonneg.mpr hab; positivity
  refine ⟨ε / ((b - a + 1) * (2 * K₀ * (C + 1))), div_pos hε hLp, fun {g} hg ↦ ?_⟩
  have hi_g := (hslice g).intervalIntegrable_of_Icc (μ := volume) hab
  have hi_g₀ := (hslice g₀).intervalIntegrable_of_Icc (μ := volume) hab
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_g hi_g₀, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := 2 * K₀ * (C + 1) * dist g g₀) fun s hs ↦ ?_).trans_lt ?_
  · rw [Set.uIoc_of_le hab] at hs
    have hsab : s ∈ Icc a b := Ioc_subset_Icc_self hs
    have hxi : ∀ h : C(Icc a b × Icc (-K₀) K₀, ℝ), IntervalIntegrable (fun x ↦
        (if hs' : s ∈ Icc a b then
          if hx : x ∈ Icc (-K₀) K₀ then h (⟨s, hs'⟩, ⟨x, hx⟩) else 0 else 0) * ψ x)
        volume (-K₀) K₀ := fun h ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -K₀ ≤ K₀)]
      have hcon_on : ContinuousOn (fun x ↦
          (if hs' : s ∈ Icc a b then
            if hx : x ∈ Icc (-K₀) K₀ then h (⟨s, hs'⟩, ⟨x, hx⟩) else 0 else 0) * ψ x)
          (Icc (-K₀) K₀) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heqx : (Icc (-K₀) K₀).domRestrict (fun x ↦
            (if hs' : s ∈ Icc a b then
              if hx : x ∈ Icc (-K₀) K₀ then h (⟨s, hs'⟩, ⟨x, hx⟩) else 0 else 0) *
              ψ x) =
            fun x : Icc (-K₀) K₀ ↦ h (⟨s, hsab⟩, x) * ψ x.1 := by
          ext x; simp only [Set.domRestrict_apply, dite_eq_left hsab, dite_eq_left x.2]
        rw [heqx]
        exact (h.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hψc.comp continuous_subtype_val)
      exact hcon_on.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub (hxi g) (hxi g₀),
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := -K₀) (b := K₀)
      (C := dist g g₀ * C) fun x hx ↦ ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hx
      have hxab : x ∈ Icc (-K₀) K₀ := Ioc_subset_Icc_self hx
      rw [Real.norm_eq_abs, dite_eq_left hsab, dite_eq_left hsab, dite_eq_left hxab,
        dite_eq_left hxab, ← sub_mul, abs_mul]
      exact mul_le_mul ((Real.dist_eq _ _).symm.trans_le
        ((ContinuousMap.dist_le (f := g) (g := g₀) dist_nonneg).mp le_rfl
          (⟨s, hsab⟩, ⟨x, hxab⟩)))
        (hbd x) (abs_nonneg _) dist_nonneg
    · rw [show |K₀ - (-K₀)| = 2 * K₀ by rw [abs_of_nonneg (by linarith)]; ring]
      nlinarith [dist_nonneg (x := g) (y := g₀)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    calc 2 * K₀ * (C + 1) * dist g g₀ * (b - a)
        ≤ (b - a + 1) * (2 * K₀ * (C + 1)) * dist g g₀ := by
          have : 0 ≤ dist g g₀ := dist_nonneg; nlinarith
      _ < (b - a + 1) * (2 * K₀ * (C + 1)) * (ε / ((b - a + 1) * (2 * K₀ * (C + 1)))) := by
          gcongr
      _ = ε := by field_simp [hLp.ne']

/-- Coordinate-filtration measurability of `sheLinearMartingale α id φ t`. -/
lemma measurable_coordNearFiltration_sheLinearMartingale {T : ℝ} (α : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Measurable[coordNearFiltration T t]
      (sheLinearMartingale α (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) := by
  obtain ⟨K₀, C₀, _, C₂, _, hK₀, hC₀, _, hC₂, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  let evalAt : ∀ r : ℝ, r ∈ Icc (0 : ℝ) t →
      C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → C(Icc (-K₀) K₀, ℝ) := fun r hr f ↦
    ⟨fun x ↦ f ⟨r, hr.1, hr.2.trans ht.2⟩ x.1,
      (f ⟨r, hr.1, hr.2.trans ht.2⟩).continuous.comp continuous_subtype_val⟩
  have heval_m : ∀ r (hr : r ∈ Icc (0 : ℝ) t),
      Measurable[coordNearFiltration T t] (evalAt r hr) := fun r hr ↦
    measurable_of_eval_coordNear fun x ↦
      (coordNearFiltration_eval_measurable ⟨r, hr.1, hr.2.trans ht.2⟩ x.1).mono
        ((coordNearFiltration T).mono hr.2) le_rfl
  let boxPair : (C(Icc (-K₀) K₀, ℝ) → ℝ) := fun g ↦
    ∫ x in (-K₀)..K₀, (if hx : x ∈ Icc (-K₀) K₀ then g ⟨x, hx⟩ else 0) * φ x
  have hboxPair_c : Continuous boxPair :=
    continuous_compactPairing_evalBox hK₀ hC₀ hφ.continuous fun z ↦ (hbd z).1
  have hpair_eq : ∀ r (hr : r ∈ Icc (0 : ℝ) t) (f : C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      lineSpatialPairing (f ⟨r, hr.1, hr.2.trans ht.2⟩) φ = boxPair (evalAt r hr f) := by
    intro r hr f
    dsimp only [boxPair, evalAt]
    rw [lineSpatialPairing_def, intervalIntegral.integral_of_le (by linarith)]
    have heq : (fun x ↦ (f ⟨r, hr.1, hr.2.trans ht.2⟩) x * φ x) =
        Set.indicator (Ioc (-K₀) K₀) (fun x ↦
          (if hx : x ∈ Icc (-K₀) K₀ then
            f ⟨r, hr.1, hr.2.trans ht.2⟩ x else 0) * φ x) := by
      ext x
      by_cases hx : x ∈ Ioc (-K₀) K₀
      · rw [Set.indicator_of_mem hx, dite_eq_left (Ioc_subset_Icc_self hx)]
      · rw [Set.indicator_of_notMem hx]
        have hK : K₀ ≤ |x| := by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
          rcases hx with hx | hx
          · exact le_trans (by linarith) (neg_le_abs x)
          · exact le_trans hx.le (le_abs_self x)
        rw [(hout x hK).1, mul_zero]
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
  have hm_t : Measurable[coordNearFiltration T t]
      (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ lineSpatialPairing (f ⟨t, ht⟩) φ) := by
    have heq : (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ lineSpatialPairing (f ⟨t, ht⟩) φ) =
        boxPair ∘ evalAt t ⟨ht.1, le_rfl⟩ := by
      ext f; exact hpair_eq t ⟨ht.1, le_rfl⟩ f
    rw [heq]
    exact hboxPair_c.measurable.comp (heval_m t ⟨ht.1, le_rfl⟩)
  have hm_0 : Measurable[coordNearFiltration T t]
      (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
        lineSpatialPairing (f ⟨0, le_rfl, ht.1.trans ht.2⟩) φ) := by
    have heq : (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦
          lineSpatialPairing (f ⟨0, le_rfl, ht.1.trans ht.2⟩) φ) =
        boxPair ∘ evalAt 0 ⟨le_rfl, ht.1⟩ := by
      ext f; exact hpair_eq 0 ⟨le_rfl, ht.1⟩ f
    rw [heq]
    exact hboxPair_c.measurable.comp (heval_m 0 ⟨le_rfl, ht.1⟩)
  let restr : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → C(Icc (0 : ℝ) t × Icc (-K₀) K₀, ℝ) :=
    fun f ↦
      ⟨fun p ↦ f ⟨p.1.1, p.1.2.1, p.1.2.2.trans ht.2⟩ p.2.1, by
        let curryH : C(Icc (0 : ℝ) T × ℝ, ℝ) ≃ₜ C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
          @Homeomorph.curry (Icc (0 : ℝ) T) ℝ ℝ _ _ _ _ inferInstance
        exact (curryH.symm f).continuous.comp
          ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk
            (continuous_subtype_val.comp continuous_snd))⟩
  have hrestr_m : Measurable[coordNearFiltration T t] restr :=
    measurable_restrBox_coordNear le_rfl ht.1 ht.2 le_rfl
  let boxT : C(Icc (0 : ℝ) t × Icc (-K₀) K₀, ℝ) → ℝ := fun g ↦
    ∫ s in (0 : ℝ)..t, ∫ x in (-K₀)..K₀,
      (if hs : s ∈ Icc (0 : ℝ) t then
        if hx : x ∈ Icc (-K₀) K₀ then g (⟨s, hs⟩, ⟨x, hx⟩) else 0 else 0) *
        deriv (deriv φ) x
  have hboxT_c : Continuous boxT :=
    continuous_compactBoxTimeIntegral ht.1 hK₀ hC₂ h2.continuous fun z ↦ (hbd z).2.2.1
  have hm_int : Measurable[coordNearFiltration T t]
      (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ ∫ s in (0 : ℝ)..t,
        lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then f ⟨s, hs⟩ else 0)
          (deriv (deriv φ))) := by
    have heq : (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ ∫ s in (0 : ℝ)..t,
          lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then f ⟨s, hs⟩ else 0)
            (deriv (deriv φ))) = boxT ∘ restr := by
      ext f
      dsimp only [Function.comp_apply, boxT, restr]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hs0t : s ∈ Icc (0 : ℝ) t := hs
      have hs0T : s ∈ Icc (0 : ℝ) T := ⟨hs0t.1, hs0t.2.trans ht.2⟩
      rw [dite_eq_left hs0T, lineSpatialPairing_def, intervalIntegral.integral_of_le (by linarith)]
      have heq_in : (fun x ↦ f ⟨s, hs0T⟩ x * deriv (deriv φ) x) =
          Set.indicator (Ioc (-K₀) K₀) (fun x ↦
            (if hs' : s ∈ Icc (0 : ℝ) t then if hx : x ∈ Icc (-K₀) K₀ then
              f ⟨s, hs'.1, hs'.2.trans ht.2⟩ x else 0 else 0) * deriv (deriv φ) x) := by
        ext x
        by_cases hx : x ∈ Ioc (-K₀) K₀
        · rw [Set.indicator_of_mem hx, dite_eq_left hs0t, dite_eq_left (Ioc_subset_Icc_self hx)]
        · rw [Set.indicator_of_notMem hx]
          have hK : K₀ ≤ |x| := by
            rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
            rcases hx with hx | hx
            · exact le_trans (by linarith) (neg_le_abs x)
            · exact le_trans hx.le (le_abs_self x)
          rw [(hout x hK).2.2.1, mul_zero]
      rw [← integral_indicator measurableSet_Ioc]
      congr 1
    rw [heq]
    exact hboxT_c.measurable.comp hrestr_m
  have hfin : sheLinearMartingale α (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t =
      fun f ↦ lineSpatialPairing (f ⟨t, ht⟩) φ -
        lineSpatialPairing (f ⟨0, le_rfl, ht.1.trans ht.2⟩) φ -
        (α / 2) * ∫ s in (0 : ℝ)..t,
          lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then f ⟨s, hs⟩ else 0)
            (deriv (deriv φ)) := by
    ext f; exact sheLinearMartingale_of_mem α id φ ht f
  rw [hfin]
  exact (hm_t.sub hm_0).sub (measurable_const.mul hm_int)

/-- Coordinate-filtration measurability of `sheQuadMartingale α lam id φ t`. -/
lemma measurable_coordNearFiltration_sheQuadMartingale {T : ℝ} (α lam : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    Measurable[coordNearFiltration T t]
      (sheQuadMartingale α lam (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t) := by
  obtain ⟨K₀, C₀, _, _, _, hK₀, hC₀, _, _, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  let restr : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → C(Icc (0 : ℝ) t × Icc (-K₀) K₀, ℝ) :=
    fun f ↦
      ⟨fun p ↦ f ⟨p.1.1, p.1.2.1, p.1.2.2.trans ht.2⟩ p.2.1, by
        let curryH : C(Icc (0 : ℝ) T × ℝ, ℝ) ≃ₜ C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
          @Homeomorph.curry (Icc (0 : ℝ) T) ℝ ℝ _ _ _ _ inferInstance
        exact (curryH.symm f).continuous.comp
          ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk
            (continuous_subtype_val.comp continuous_snd))⟩
  have hrestr_m : Measurable[coordNearFiltration T t] restr :=
    measurable_restrBox_coordNear le_rfl ht.1 ht.2 le_rfl
  let sqMap :
      C(Icc (0 : ℝ) t × Icc (-K₀) K₀, ℝ) → C(Icc (0 : ℝ) t × Icc (-K₀) K₀, ℝ) :=
    (⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩ : C(ℝ, ℝ)).comp
  have hsqMap_c : Continuous sqMap :=
    ContinuousMap.continuous_postcomp ⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩
  let boxT2 : C(Icc (0 : ℝ) t × Icc (-K₀) K₀, ℝ) → ℝ := fun g ↦
    ∫ s in (0 : ℝ)..t, ∫ x in (-K₀)..K₀,
      (if hs : s ∈ Icc (0 : ℝ) t then
        if hx : x ∈ Icc (-K₀) K₀ then g (⟨s, hs⟩, ⟨x, hx⟩) else 0 else 0) * φ x ^ 2
  have hboxT2_c : Continuous boxT2 :=
    continuous_compactBoxTimeIntegral ht.1 hK₀ (sq_nonneg C₀)
      (hφ.continuous.pow 2) fun z ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd z).1 2
  have hm_int2 : Measurable[coordNearFiltration T t]
      (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ ∫ s in (0 : ℝ)..t,
        lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ f ⟨s, hs⟩ x ^ 2 else 0)
          (fun x ↦ φ x ^ 2)) := by
    have heq : (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ ∫ s in (0 : ℝ)..t,
          lineSpatialPairing
            (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ f ⟨s, hs⟩ x ^ 2 else 0)
            (fun x ↦ φ x ^ 2)) = boxT2 ∘ sqMap ∘ restr := by
      ext f
      dsimp only [Function.comp_apply, boxT2, sqMap, restr]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      have hs0t : s ∈ Icc (0 : ℝ) t := hs
      have hs0T : s ∈ Icc (0 : ℝ) T := ⟨hs0t.1, hs0t.2.trans ht.2⟩
      rw [dite_eq_left hs0T, lineSpatialPairing_def, intervalIntegral.integral_of_le (by linarith)]
      have heq_in : (fun x ↦ f ⟨s, hs0T⟩ x ^ 2 * φ x ^ 2) =
          Set.indicator (Ioc (-K₀) K₀) (fun x ↦
            (if hs' : s ∈ Icc (0 : ℝ) t then if hx : x ∈ Icc (-K₀) K₀ then
              f ⟨s, hs'.1, hs'.2.trans ht.2⟩ x ^ 2 else 0 else 0) * φ x ^ 2) := by
        ext x
        by_cases hx : x ∈ Ioc (-K₀) K₀
        · rw [Set.indicator_of_mem hx, dite_eq_left hs0t, dite_eq_left (Ioc_subset_Icc_self hx)]
        · rw [Set.indicator_of_notMem hx]
          have hK : K₀ ≤ |x| := by
            rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
            rcases hx with hx | hx
            · exact le_trans (by linarith) (neg_le_abs x)
            · exact le_trans hx.le (le_abs_self x)
          rw [(hout x hK).1, zero_pow two_ne_zero, mul_zero]
      rw [← integral_indicator measurableSet_Ioc]
      congr 1
    rw [heq]
    exact (hboxT2_c.comp hsqMap_c).measurable.comp hrestr_m
  have hfin : sheQuadMartingale α lam (id : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) → _) φ t =
      fun f ↦ sheLinearMartingale α id φ t f ^ 2 - lam ^ 2 * ∫ s in (0 : ℝ)..t,
        lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ f ⟨s, hs⟩ x ^ 2 else 0)
          (fun x ↦ φ x ^ 2) := by
    ext f; exact sheQuadMartingale_of_mem α lam id φ ht f
  rw [hfin]
  exact ((measurable_coordNearFiltration_sheLinearMartingale α hφ hsupp ht).pow_const 2).sub
    (measurable_const.mul hm_int2)

end NearCoordAdapted

section NearUniformMoments

/-- Convexity of `x ↦ |x| ^ m` on weighted combinations `(1 - θ) a + θ b`
for `θ ∈ [0, 1]`. -/
lemma abs_convex_pow_le {m : ℕ} (_hm : 1 ≤ m) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a b : ℝ) : |(1 - θ) * a + θ * b| ^ m ≤ (1 - θ) * |a| ^ m + θ * |b| ^ m := by
  have h1 : |(1 - θ) * a + θ * b| ≤ (1 - θ) * |a| + θ * |b| :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0])
  have hconv := (convexOn_pow m).2 (mem_Ici.mpr (abs_nonneg a)) (mem_Ici.mpr (abs_nonneg b))
    (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul] at hconv
  exact (pow_le_pow_left₀ (abs_nonneg _) h1 m).trans hconv

/-- Moment bound for `spatialLinearInterp N (u · om) x` from uniform-in-lattice bounds. -/
lemma abs_spatialLinearInterp_pow_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {u : ℤ → Ω → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hum : ∀ z : ℤ, AEMeasurable (u z) μ) {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ)
    (hu : ∀ z : ℤ, Integrable (fun om ↦ |u z om| ^ m) μ ∧
      ∫ om, |u z om| ^ m ∂μ ≤ C * Real.exp (κ * |(z : ℝ)| / (N : ℝ))) (x : ℝ) :
    AEMeasurable (fun om ↦ spatialLinearInterp N (fun z ↦ u z om) x) μ ∧
      Integrable (fun om ↦ |spatialLinearInterp N (fun z ↦ u z om) x| ^ m) μ ∧
      ∫ om, |spatialLinearInterp N (fun z ↦ u z om) x| ^ m ∂μ ≤
        C * Real.exp (κ * (|x| + 1)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let z₀ : ℤ := ⌊(N : ℝ) * x⌋
  let θ : ℝ := Int.fract ((N : ℝ) * x)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg _
  have hθ1 : θ ≤ 1 := (Int.fract_lt_one _).le
  have heq : (fun om ↦ spatialLinearInterp N (fun z ↦ u z om) x) =
      fun om ↦ (1 - θ) * u z₀ om + θ * u (z₀ + 1) om := by
    ext om
    rw [spatialLinearInterp_apply_of_ne_zero (by omega)]
  have hm_eval : AEMeasurable (fun om ↦ spatialLinearInterp N (fun z ↦ u z om) x) μ := by
    rw [heq]; exact ((hum z₀).const_mul _).add ((hum (z₀ + 1)).const_mul _)
  have hpt : ∀ om : Ω, |spatialLinearInterp N (fun z ↦ u z om) x| ^ m ≤
      (1 - θ) * |u z₀ om| ^ m + θ * |u (z₀ + 1) om| ^ m := fun om ↦ by
    rw [congr_fun heq om]; exact abs_convex_pow_le hm hθ0 hθ1 (u z₀ om) (u (z₀ + 1) om)
  have hmaj : Integrable (fun om ↦ (1 - θ) * |u z₀ om| ^ m + θ * |u (z₀ + 1) om| ^ m) μ :=
    ((hu z₀).1.const_mul _).add ((hu (z₀ + 1)).1.const_mul _)
  have hint : Integrable (fun om ↦ |spatialLinearInterp N (fun z ↦ u z om) x| ^ m) μ :=
    hmaj.mono'
      (((continuous_abs.measurable.comp_aemeasurable hm_eval).pow_const m).aestronglyMeasurable)
      (Eventually.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) m)]
        exact hpt om)
  have hz0_bd : |(z₀ : ℝ)| / (N : ℝ) ≤ |x| + 1 := by
    have hfl : (z₀ : ℝ) ≤ (N : ℝ) * x := Int.floor_le _
    have hlt : (N : ℝ) * x < (z₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have habs_mul : |(N : ℝ) * x| = (N : ℝ) * |x| := by rw [abs_mul, abs_of_pos hN_pos]
    have habs : |(z₀ : ℝ)| ≤ (N : ℝ) * (|x| + 1) := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le ((N : ℝ) * x)]
      · linarith [le_abs_self ((N : ℝ) * x)]
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  have hz1_bd : |((z₀ + 1 : ℤ) : ℝ)| / (N : ℝ) ≤ |x| + 1 := by
    have hfl : (z₀ : ℝ) ≤ (N : ℝ) * x := Int.floor_le _
    have hlt : (N : ℝ) * x < (z₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have habs_mul : |(N : ℝ) * x| = (N : ℝ) * |x| := by rw [abs_mul, abs_of_pos hN_pos]
    have habs : |((z₀ + 1 : ℤ) : ℝ)| ≤ (N : ℝ) * (|x| + 1) := by
      push_cast; rw [abs_le]
      constructor
      · linarith [neg_abs_le ((N : ℝ) * x)]
      · linarith [le_abs_self ((N : ℝ) * x)]
    exact (div_le_iff₀ hN_pos).mpr (by linarith)
  have hexp0 : Real.exp (κ * |(z₀ : ℝ)| / (N : ℝ)) ≤ Real.exp (κ * (|x| + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hz0_bd hκ
  have hexp1 :
      Real.exp (κ * |((z₀ + 1 : ℤ) : ℝ)| / (N : ℝ)) ≤ Real.exp (κ * (|x| + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hz1_bd hκ
  refine ⟨hm_eval, hint, ?_⟩
  calc ∫ om, |spatialLinearInterp N (fun z ↦ u z om) x| ^ m ∂μ
      ≤ ∫ om, ((1 - θ) * |u z₀ om| ^ m + θ * |u (z₀ + 1) om| ^ m) ∂μ :=
        integral_mono hint hmaj hpt
    _ = (1 - θ) * ∫ om, |u z₀ om| ^ m ∂μ + θ * ∫ om, |u (z₀ + 1) om| ^ m ∂μ := by
        rw [integral_add ((hu z₀).1.const_mul _) ((hu (z₀ + 1)).1.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (1 - θ) * (C * Real.exp (κ * (|x| + 1))) + θ * (C * Real.exp (κ * (|x| + 1))) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left ((hu z₀).2.trans (mul_le_mul_of_nonneg_left hexp0 hC))
            (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left ((hu (z₀ + 1)).2.trans (mul_le_mul_of_nonneg_left hexp1 hC))
            hθ0)
    _ = C * Real.exp (κ * (|x| + 1)) := by ring

/-- Pointwise uniform moment bound for `patchedNearTimeInterp` under
`HasMicroscopicMomentBoundsOn 0 T P Z`. -/
lemma patchedNearTimeInterp_pow_integral_le {Ω : ℕ → Type*}
    [mΩ : ∀ N, MeasurableSpace (Ω N)]
    {T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)}
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z) (p : ℕ) (hp : 1 ≤ p) :
    ∃ κ C : ℝ, 0 ≤ κ ∧ 0 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        Integrable (fun om ↦ |patchedNearTimeInterp T Z N₀ N om t x| ^ (2 * p)) (P N) ∧
        ∫ om, |patchedNearTimeInterp T Z N₀ N om t x| ^ (2 * p) ∂P N ≤
          C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1)) := by
  obtain ⟨κ, hκ, C, hC, hMom_ev⟩ := hMom p hp
  refine ⟨κ, C, hκ, hC, ?_⟩
  filter_upwards [hMom_ev, eventually_ge_atTop N₀, eventually_ge_atTop 1] with N hMN hN₀ hN1 t x
  let M : ℕ := N ^ 3 + 1
  have hM : 1 ≤ M := by omega
  obtain ⟨j, hj, ht_cell⟩ := exists_timeGridPt_mem_Icc hT hM t.2
  let h : ℝ := (T - 0) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hT) (by positivity)
  let θ : ℝ := (t.1 - timeGridPt 0 T M j) / h
  have ht_gap : timeGridPt 0 T M (j + 1) - timeGridPt 0 T M j = h := by
    rw [timeGridPt_sub_timeGridPt]; push_cast; ring
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht_cell.1) hh_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht_cell.2, ht_gap])
  have heq : (fun om ↦ patchedNearTimeInterp T Z N₀ N om t x) =
      fun om ↦ (1 - θ) * spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M j) · om) x +
        θ * spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M (j + 1)) · om) x := by
    ext om
    rw [patchedNearTimeInterp_of_le Z hN₀ om]
    exact piecewiseTimeInterp_apply_of_mem_Icc hT hM _ hj ht_cell x
  have hm_grid : ∀ k : ℕ, k ≤ M →
      AEMeasurable (fun om ↦
        spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M k) · om) x) (P N) ∧
      Integrable (fun om ↦
        |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M k) · om) x| ^ (2 * p)) (P N) ∧
      ∫ om, |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M k) · om) x| ^ (2 * p)
          ∂P N ≤ C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1)) := fun k hk ↦ by
    have hk_mem := timeGridPt_mem_Icc hT.le hM hk
    refine abs_spatialLinearInterp_pow_integral_le hN1 (by omega : 1 ≤ 2 * p)
      (fun z ↦ hZ_am N hN₀ _ hk_mem z) hC (by positivity) (fun z ↦ ?_) x
    have hbd := hMN (timeGridPt 0 T M k) hk_mem z
    refine ⟨by simpa only [Real.norm_eq_abs] using hbd.1, ?_⟩
    convert hbd.2 using 2
  have h0 := hm_grid j (by omega)
  have h1 := hm_grid (j + 1) (by omega)
  have hm_eval : AEMeasurable (fun om ↦ patchedNearTimeInterp T Z N₀ N om t x) (P N) := by
    rw [heq]; exact (h0.1.const_mul _).add (h1.1.const_mul _)
  have hpt : ∀ om : Ω N, |patchedNearTimeInterp T Z N₀ N om t x| ^ (2 * p) ≤
      (1 - θ) * |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M j) · om) x| ^ (2 * p) +
        θ * |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M (j + 1)) · om) x| ^
          (2 * p) := fun om ↦ by
    rw [congr_fun heq om]; exact abs_convex_pow_le (by omega) hθ0 hθ1 _ _
  have hmaj : Integrable (fun om ↦
      (1 - θ) * |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M j) · om) x| ^ (2 * p) +
        θ * |spatialLinearInterp N (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M (j + 1)) · om) x| ^
          (2 * p)) (P N) :=
    (h0.2.1.const_mul _).add (h1.2.1.const_mul _)
  have hint : Integrable (fun om ↦ |patchedNearTimeInterp T Z N₀ N om t x| ^ (2 * p)) (P N) :=
    hmaj.mono'
      (((continuous_abs.measurable.comp_aemeasurable hm_eval).pow_const
        (2 * p)).aestronglyMeasurable)
      (Eventually.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) (2 * p))]
        exact hpt om)
  refine ⟨hint, ?_⟩
  calc ∫ om, |patchedNearTimeInterp T Z N₀ N om t x| ^ (2 * p) ∂P N
      ≤ ∫ om, ((1 - θ) * |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M j) · om) x| ^ (2 * p) +
          θ * |spatialLinearInterp N
            (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M (j + 1)) · om) x| ^ (2 * p)) ∂P N :=
        integral_mono hint hmaj hpt
    _ = (1 - θ) * ∫ om, |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M j) · om) x| ^ (2 * p) ∂P N +
        θ * ∫ om, |spatialLinearInterp N
          (Z N ((N : ℝ) ^ 2 * timeGridPt 0 T M (j + 1)) · om) x| ^ (2 * p) ∂P N := by
        rw [integral_add (h0.2.1.const_mul _) (h1.2.1.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (1 - θ) * (C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1))) +
          θ * (C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left h0.2.2 (sub_nonneg.mpr hθ1))
          (mul_le_mul_of_nonneg_left h1.2.2 hθ0)
    _ = C * Real.exp (2 * (p : ℝ) * κ * (|x| + 1)) := by ring

private lemma lineSpatialPairing_eq_setIntegral_Ioc {f ψ : ℝ → ℝ} {K₀ : ℝ}
    (_hK₀ : 0 ≤ K₀) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → ψ z = 0) :
    lineSpatialPairing f ψ = ∫ x in Ioc (-K₀) K₀, f x * ψ x := by
  rw [lineSpatialPairing_def, ← integral_indicator measurableSet_Ioc]
  congr 1; ext x
  by_cases hx : x ∈ Ioc (-K₀) K₀
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hK : K₀ ≤ |x| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx
      · exact le_trans (by linarith) (neg_le_abs x)
      · exact le_trans hx.le (le_abs_self x)
    rw [hsupp x hK, mul_zero]

/-- Uniform `L^4` pairing bound over space for a single time slice of `C(ℝ, ℝ)`-valued
random variables, with explicit box constant. -/
lemma memLp4_lineSpatialPairing_of_pow4_bd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → C(ℝ, ℝ)} (hYm : AEMeasurable Y μ)
    {ψ : ℝ → ℝ} {K₀ C_ψ : ℝ} (hK₀ : 1 ≤ K₀) (hCψ : 0 ≤ C_ψ)
    (hψc : Continuous ψ) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → ψ z = 0)
    (hψ_bd : ∀ z : ℝ, |ψ z| ≤ C_ψ) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (hY4 : ∀ x : ℝ, |x| ≤ K₀ →
      Integrable (fun om ↦ |Y om x| ^ 4) μ ∧ ∫ om, |Y om x| ^ 4 ∂μ ≤ C_bd) :
    AEMeasurable (fun om ↦ lineSpatialPairing (Y om) ψ) μ ∧
      Integrable (fun om ↦ |lineSpatialPairing (Y om) ψ| ^ 4) μ ∧
      ∫ om, |lineSpatialPairing (Y om) ψ| ^ 4 ∂μ ≤ C_ψ ^ 4 * (2 * K₀) ^ 4 * C_bd := by
  let incl : C(Icc (-K₀) K₀, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let gMap : C(ℝ, ℝ) → ℝ := fun f ↦ ∫ x in (-K₀)..K₀,
    (if hx : x ∈ Icc (-K₀) K₀ then f.comp incl ⟨x, hx⟩ else 0) * ψ x
  have hg_c : Continuous gMap :=
    (continuous_compactPairing_evalBox hK₀ hCψ hψc hψ_bd).comp
      (ContinuousMap.continuous_precomp incl)
  have hg_eq : ∀ f : C(ℝ, ℝ), lineSpatialPairing f ψ = gMap f := fun f ↦ by
    rw [lineSpatialPairing_eq_setIntegral_Ioc (by linarith) hsupp]
    dsimp only [gMap]
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [dite_eq_left (Ioc_subset_Icc_self hx)]; rfl
  have hpair_am : AEMeasurable (fun om ↦ lineSpatialPairing (Y om) ψ) μ := by
    simp_rw [hg_eq]; exact hg_c.measurable.comp_aemeasurable hYm
  let Y' : Ω → C(ℝ, ℝ) := hYm.mk Y
  have hY'_m : Measurable Y' := hYm.measurable_mk
  have hY_ae : Y =ᵐ[μ] Y' := hYm.ae_eq_mk
  have hY'_jm : Measurable (fun p : Ω × ℝ ↦ Y' p.1 p.2) :=
    continuous_eval.measurable.comp (hY'_m.prodMap measurable_id)
  let μx : Measure ℝ := volume.restrict (Ioc (-K₀) K₀)
  have _ : IsFiniteMeasure μx :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hμx_real : μx.real univ = 2 * K₀ := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]; ring
  have hpt_le : ∀ om : Ω, |lineSpatialPairing (Y' om) ψ| ^ 4 ≤
      C_ψ ^ 4 * (2 * K₀) ^ 3 * ∫ x, |Y' om x| ^ 4 ∂μx := fun om ↦ by
    rw [lineSpatialPairing_eq_setIntegral_Ioc (by linarith) hsupp]
    have hi1 : Integrable (fun x ↦ Y' om x * ψ x) μx :=
      ((Y' om).continuous.mul hψc).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : Integrable (fun x ↦ |Y' om x|) μx :=
      (Y' om).continuous.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi4 : Integrable (fun x ↦ |Y' om x| ^ 4) μx :=
      ((Y' om).continuous.abs.pow 4).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hlin : |∫ x, Y' om x * ψ x ∂μx| ≤ C_ψ * ∫ x, |Y' om x| ∂μx := by
      rw [← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono hi1.abs (hi2.const_mul C_ψ)
        fun x ↦ ?_)
      rw [abs_mul, mul_comm C_ψ]
      exact mul_le_mul_of_nonneg_left (hψ_bd x) (abs_nonneg _)
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hlin 4
    have h4_bd := pow4_integral_le_mul_integral_pow4 (Y' om).continuous.abs.aestronglyMeasurable hi4
    rw [hμx_real] at h4_bd
    calc |∫ x, Y' om x * ψ x ∂μx| ^ 4
        ≤ (C_ψ * ∫ x, |Y' om x| ∂μx) ^ 4 := hpow
      _ = C_ψ ^ 4 * (∫ x, |Y' om x| ∂μx) ^ 4 := by ring
      _ ≤ C_ψ ^ 4 * ((2 * K₀) ^ 3 * ∫ x, |Y' om x| ^ 4 ∂μx) :=
          mul_le_mul_of_nonneg_left h4_bd (by positivity)
      _ = C_ψ ^ 4 * (2 * K₀) ^ 3 * ∫ x, |Y' om x| ^ 4 ∂μx := by ring
  have htonelli : ∫⁻ om, ENNReal.ofReal (∫ x, |Y' om x| ^ 4 ∂μx) ∂μ ≤
      ENNReal.ofReal (2 * K₀ * C_bd) := by
    have heq : ∀ om, ENNReal.ofReal (∫ x, |Y' om x| ^ 4 ∂μx) =
        ∫⁻ x, ENNReal.ofReal (|Y' om x| ^ 4) ∂μx := fun om ↦ by
      have hi : Integrable (fun x ↦ |Y' om x| ^ 4) μx :=
        ((Y' om).continuous.abs.pow 4).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      exact ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ by positivity)
    simp_rw [heq]
    have hmeas : Measurable (fun p : Ω × ℝ ↦ ENNReal.ofReal (|Y' p.1 p.2| ^ 4)) :=
      ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hY'_jm).pow_const 4)
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    have hinner : ∀ x : ℝ, |x| ≤ K₀ →
        ∫⁻ om, ENNReal.ofReal (|Y' om x| ^ 4) ∂μ ≤ ENNReal.ofReal C_bd := fun x hx ↦ by
      have hae : (fun om ↦ ENNReal.ofReal (|Y' om x| ^ 4)) =ᵐ[μ]
          fun om ↦ ENNReal.ofReal (|Y om x| ^ 4) :=
        hY_ae.mono fun om hom ↦ by simp [hom]
      rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal (hY4 x hx).1
        (.of_forall fun _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal (hY4 x hx).2
    calc ∫⁻ x, ∫⁻ om, ENNReal.ofReal (|Y' om x| ^ 4) ∂μ ∂μx
        ≤ ∫⁻ _, ENNReal.ofReal C_bd ∂μx :=
          lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
            hinner x (abs_le.mpr ⟨hx.1.le, hx.2⟩))
      _ = ENNReal.ofReal C_bd * μx univ := lintegral_const _
      _ = ENNReal.ofReal (2 * K₀ * C_bd) := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
            ← ENNReal.ofReal_mul (by positivity), mul_comm C_bd]
  let M : ℝ := C_ψ ^ 4 * (2 * K₀) ^ 4 * C_bd
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hlint_bd : ∫⁻ om, ENNReal.ofReal (|lineSpatialPairing (Y om) ψ| ^ 4) ∂μ ≤
      ENNReal.ofReal M := by
    have hae : (fun om ↦ ENNReal.ofReal (|lineSpatialPairing (Y om) ψ| ^ 4)) =ᵐ[μ]
        fun om ↦ ENNReal.ofReal (|lineSpatialPairing (Y' om) ψ| ^ 4) :=
      hY_ae.mono fun om hom ↦ by simp [hom]
    rw [lintegral_congr_ae hae]
    calc ∫⁻ om, ENNReal.ofReal (|lineSpatialPairing (Y' om) ψ| ^ 4) ∂μ
        ≤ ∫⁻ om, ENNReal.ofReal (C_ψ ^ 4 * (2 * K₀) ^ 3) *
            ENNReal.ofReal (∫ x, |Y' om x| ^ 4 ∂μx) ∂μ := by
          refine lintegral_mono fun om ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt_le om)
      _ = ENNReal.ofReal (C_ψ ^ 4 * (2 * K₀) ^ 3) *
            ∫⁻ om, ENNReal.ofReal (∫ x, |Y' om x| ^ 4 ∂μx) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne
      _ ≤ ENNReal.ofReal (C_ψ ^ 4 * (2 * K₀) ^ 3) *
            ENNReal.ofReal (2 * K₀ * C_bd) := by gcongr
      _ = ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [M]; ring
  have hint : Integrable (fun om ↦ |lineSpatialPairing (Y om) ψ| ^ 4) μ := by
    refine ⟨(((continuous_abs.measurable.comp_aemeasurable hpair_am).pow_const
      4).aestronglyMeasurable), ?_⟩
    have heq : (fun om ↦ (‖|lineSpatialPairing (Y om) ψ| ^ 4‖ₑ : ℝ≥0∞)) =
        fun om ↦ ENNReal.ofReal (|lineSpatialPairing (Y om) ψ| ^ 4) := by
      ext om; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [HasFiniteIntegral, heq]
    exact hlint_bd.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hpair_am, hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hM_nn,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
  exact hlint_bd

private lemma pow_k_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {k : ℕ} (hk : k = 2 ∨ k = 4) {g : α → ℝ}
    (hgm : AEStronglyMeasurable g μ) (hgk : Integrable (fun x ↦ g x ^ k) μ) :
    (∫ x, g x ∂μ) ^ k ≤ μ.real univ ^ (k - 1) * ∫ x, g x ^ k ∂μ := by
  rcases hk with rfl | rfl
  · simpa using sq_integral_le_mul_integral_sq hgm hgk
  · simpa using pow4_integral_le_mul_integral_pow4 hgm hgk

/-- Unified `L^k` (`k = 2` or `k = 4`) space-time pairing bound for `C([a, b], C(ℝ, ℝ))`-valued
random variables, with explicit box constant. -/
lemma memLp_k_time_lineSpatialPairing_of_pow_bd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} (hk : k = 2 ∨ k = 4) {a b : ℝ} (hab : a ≤ b)
    {Y : Ω → C(Icc a b, C(ℝ, ℝ))} (hYm : AEMeasurable Y μ)
    {ψ : ℝ → ℝ} {K₀ C_ψ : ℝ} (hK₀ : 1 ≤ K₀) (hCψ : 0 ≤ C_ψ)
    (hψc : Continuous ψ) (hsupp : ∀ z : ℝ, K₀ ≤ |z| → ψ z = 0)
    (hψ_bd : ∀ z : ℝ, |ψ z| ≤ C_ψ) {C_bd : ℝ} (hC_nn : 0 ≤ C_bd)
    (hYk : ∀ (s : Icc a b) (x : ℝ), |x| ≤ K₀ →
      Integrable (fun om ↦ |Y om s x| ^ k) μ ∧ ∫ om, |Y om s x| ^ k ∂μ ≤ C_bd) :
    ∀ t ∈ Icc a b,
      AEMeasurable (fun om ↦ ∫ s in a..t,
        lineSpatialPairing (if hs : s ∈ Icc a b then Y om ⟨s, hs⟩ else 0) ψ) μ ∧
      Integrable (fun om ↦ |∫ s in a..t,
        lineSpatialPairing (if hs : s ∈ Icc a b then Y om ⟨s, hs⟩ else 0) ψ| ^ k) μ ∧
      ∫ om, |∫ s in a..t,
        lineSpatialPairing (if hs : s ∈ Icc a b then Y om ⟨s, hs⟩ else 0) ψ| ^ k ∂μ ≤
        C_ψ ^ k * (b - a) ^ k * (2 * K₀) ^ k * C_bd := by
  let curryH : C(Icc a b × ℝ, ℝ) ≃ₜ C(Icc a b, C(ℝ, ℝ)) :=
    @Homeomorph.curry (Icc a b) ℝ ℝ _ _ _ _ inferInstance
  let Y' : Ω → C(Icc a b, C(ℝ, ℝ)) := hYm.mk Y
  have hY'_m : Measurable Y' := hYm.measurable_mk
  have hY_ae : Y =ᵐ[μ] Y' := hYm.ae_eq_mk
  have hY'_jm : Measurable (fun p : Ω × Icc a b × ℝ ↦ Y' p.1 p.2.1 p.2.2) := by
    have hc : Continuous
        (fun q : C(Icc a b, C(ℝ, ℝ)) × (Icc a b × ℝ) ↦ q.1 q.2.1 q.2.2) :=
      continuous_eval.comp ((continuous_eval.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
    exact hc.measurable.comp (hY'_m.prodMap measurable_id)
  let clamp : ℝ → Icc a b :=
    fun s ↦ ⟨min b (max a s), le_min hab (le_max_left a s), min_le_left b _⟩
  have hclamp_c : Continuous clamp :=
    (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
  let μs : Measure ℝ := volume.restrict (Ioc a b)
  let μx : Measure ℝ := volume.restrict (Ioc (-K₀) K₀)
  have _ : IsFiniteMeasure μs :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have _ : IsFiniteMeasure μx :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hμs_real : μs.real univ = b - a := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hμx_real : μx.real univ = 2 * K₀ := by
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]; ring
  let M : ℝ := C_ψ ^ k * (b - a) ^ k * (2 * K₀) ^ k * C_bd
  intro t ht
  let inclt : C(Icc a t, Icc a b) :=
    ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2.trans ht.2⟩, continuous_subtype_val.subtype_mk _⟩
  let restrt : C(Icc a b, C(ℝ, ℝ)) → C(Icc a t × Icc (-K₀) K₀, ℝ) := fun f ↦
    (curryH.symm f).comp ⟨fun p ↦ (inclt p.1, p.2.1),
      (inclt.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have hrestrt_c : Continuous restrt :=
    (ContinuousMap.continuous_precomp _).comp curryH.symm.continuous
  let boxT : C(Icc a t × Icc (-K₀) K₀, ℝ) → ℝ := fun g ↦
    ∫ s in a..t, ∫ x in (-K₀)..K₀,
      (if hs : s ∈ Icc a t then if hx : x ∈ Icc (-K₀) K₀ then g (⟨s, hs⟩, ⟨x, hx⟩)
        else 0 else 0) * ψ x
  have hboxT_c : Continuous boxT := continuous_compactBoxTimeIntegral ht.1 hK₀ hCψ hψc hψ_bd
  have hbox_eq : ∀ f : C(Icc a b, C(ℝ, ℝ)),
      (∫ s in a..t, lineSpatialPairing (if hs : s ∈ Icc a b then f ⟨s, hs⟩ else 0) ψ) =
        boxT (restrt f) := fun f ↦ by
    dsimp only [boxT, restrt]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsat : s ∈ Icc a t := hs
    have hsab : s ∈ Icc a b := ⟨hsat.1, hsat.2.trans ht.2⟩
    rw [dite_eq_left hsab, lineSpatialPairing_eq_setIntegral_Ioc (by linarith) hsupp,
      intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [dite_eq_left hsat, dite_eq_left (Ioc_subset_Icc_self hx)]; rfl
  have hm_int : AEMeasurable (fun om ↦ ∫ s in a..t,
      lineSpatialPairing (if hs : s ∈ Icc a b then Y om ⟨s, hs⟩ else 0) ψ) μ := by
    simp_rw [hbox_eq]; exact (hboxT_c.comp hrestrt_c).measurable.comp_aemeasurable hYm
  have hpt_le : ∀ om : Ω,
      |∫ s in a..t,
          lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ| ^ k ≤
      C_ψ ^ k * (b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1) *
        ∫ s, (∫ x, |Y' om (clamp s) x| ^ k ∂μx) ∂μs :=
    fun om ↦ by
      have hg_cont : ContinuousOn (fun s ↦
          lineSpatialPairing
            (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ) (Icc a b) := by
        rw [continuousOn_iff_continuous_domRestrict]
        let g : C(Icc a b, ℝ) :=
          ⟨fun s ↦ lineSpatialPairing (Y' om s) ψ, by
            let incl0 : C(Icc (-K₀) K₀, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
            let mp : C(ℝ, ℝ) → ℝ := fun f ↦ ∫ x in (-K₀)..K₀,
              (if hx : x ∈ Icc (-K₀) K₀ then f.comp incl0 ⟨x, hx⟩ else 0) * ψ x
            have hmp_c : Continuous mp :=
              (continuous_compactPairing_evalBox hK₀ hCψ hψc hψ_bd).comp
                (ContinuousMap.continuous_precomp incl0)
            have heq0 : (fun s : Icc a b ↦ lineSpatialPairing (Y' om s) ψ) = mp ∘ Y' om :=
              funext fun s ↦ by
                rw [lineSpatialPairing_eq_setIntegral_Ioc (by linarith) hsupp]
                dsimp only [Function.comp_apply, mp]
                rw [intervalIntegral.integral_of_le (by linarith)]
                refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
                rw [dite_eq_left (Ioc_subset_Icc_self hx)]; rfl
            rw [heq0]; exact hmp_c.comp (Y' om).continuous⟩
        have heq_dom : (Icc a b).domRestrict
            (fun s ↦
              lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ) =
            g := by
          ext s; simp only [Set.domRestrict_apply, g, ContinuousMap.coe_mk, dite_eq_left s.2]
        rw [heq_dom]; exact g.continuous
      have hi_st : IntervalIntegrable (fun s ↦
          lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ) volume a t :=
        (hg_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
      have hcont_pow : ∀ m : ℕ,
          Continuous (fun s : Icc a b ↦ ∫ x, |Y' om s x| ^ m ∂μx) :=
        fun m ↦ by
          let sl : C(Icc a b, C(Icc (-K₀) K₀, ℝ)) :=
            (@Homeomorph.curry (Icc a b) (Icc (-K₀) K₀) ℝ _ _ _ _ inferInstance)
              ⟨fun p ↦ |curryH.symm (Y' om) (p.1, p.2.1)| ^ m,
                (continuous_abs.comp ((curryH.symm (Y' om)).continuous.comp
                  (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).pow m⟩
          have hc := (continuous_compactPairing_evalBox hK₀ zero_le_one
            (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))
            (fun _ ↦ by norm_num)).comp sl.continuous
          have heq : (fun s : Icc a b ↦ ∫ x, |Y' om s x| ^ m ∂μx) = fun s ↦
              ∫ x in (-K₀)..K₀,
                (if hx : x ∈ Icc (-K₀) K₀ then sl s ⟨x, hx⟩ else 0) * 1 :=
            funext fun s ↦ by
              rw [intervalIntegral.integral_of_le (by linarith)]
              refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
              rw [dite_eq_left (Ioc_subset_Icc_self hx), mul_one]; rfl
          rw [heq]; exact hc
      let G₁ : ℝ → ℝ := fun s ↦ ∫ x, |Y' om (clamp s) x| ∂μx
      let Gk : ℝ → ℝ := fun s ↦ ∫ x, |Y' om (clamp s) x| ^ k ∂μx
      have hG1_c : Continuous G₁ := by
        have hcont1 : Continuous (fun s : Icc a b ↦ ∫ x, |Y' om s x| ∂μx) := by
          simpa only [pow_one] using hcont_pow 1
        exact hcont1.comp hclamp_c
      have hGk_c : Continuous Gk := (hcont_pow k).comp hclamp_c
      have hG1_ik : Integrable (fun s ↦ G₁ s ^ k) μs :=
        (hG1_c.pow k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hclamp_eq : ∀ s (hs : s ∈ Ioc a b), clamp s = ⟨s, Ioc_subset_Icc_self hs⟩ :=
        fun s hs ↦ Subtype.ext (by
          dsimp only [clamp]; rw [max_eq_right hs.1.le, min_eq_right hs.2])
      have hG1_nn : ∀ s, 0 ≤ G₁ s := fun s ↦ integral_nonneg fun _ ↦ abs_nonneg _
      have hlin_s : |∫ s in a..t,
          lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ| ≤
          C_ψ * ∫ s, G₁ s ∂μs := by
        rw [intervalIntegral.integral_of_le ht.1]
        have hi_on : IntegrableOn (fun s ↦
            lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ)
            (Ioc a t) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mp hi_st
        have hdom_ioc : IntegrableOn (fun s ↦ C_ψ * G₁ s) (Ioc a b) volume :=
          (hG1_c.const_mul C_ψ).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        calc |∫ s in Ioc a t,
              lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ|
            ≤ ∫ s in Ioc a t,
              |lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ s in Ioc a t, C_ψ * G₁ s := by
              refine setIntegral_mono_on hi_on.abs
                (hdom_ioc.mono_set (Ioc_subset_Ioc_right ht.2)) measurableSet_Ioc
                fun s hs ↦ ?_
              have hsab : s ∈ Icc a b := ⟨(Ioc_subset_Icc_self hs).1,
                (Ioc_subset_Icc_self hs).2.trans ht.2⟩
              rw [dite_eq_left hsab, lineSpatialPairing_eq_setIntegral_Ioc (by linarith) hsupp]
              have hi_x : Integrable (fun x ↦ Y' om ⟨s, hsab⟩ x * ψ x) μx :=
                ((Y' om ⟨s, hsab⟩).continuous.mul hψc).continuousOn.integrableOn_Icc.mono_set
                  Ioc_subset_Icc_self
              have hi_abs : Integrable (fun x ↦ |Y' om ⟨s, hsab⟩ x|) μx :=
                (Y' om ⟨s, hsab⟩).continuous.abs.continuousOn.integrableOn_Icc.mono_set
                  Ioc_subset_Icc_self
              calc |∫ x, Y' om ⟨s, hsab⟩ x * ψ x ∂μx|
                  ≤ ∫ x, |Y' om ⟨s, hsab⟩ x * ψ x| ∂μx := abs_integral_le_integral_abs
                _ ≤ ∫ x, C_ψ * |Y' om ⟨s, hsab⟩ x| ∂μx :=
                    integral_mono hi_x.abs (hi_abs.const_mul C_ψ) fun x ↦ by
                      rw [abs_mul, mul_comm C_ψ]
                      exact mul_le_mul_of_nonneg_left (hψ_bd x) (abs_nonneg _)
                _ = C_ψ * G₁ s := by
                    rw [integral_const_mul]
                    congr 2; ext x; rw [hclamp_eq s ⟨hs.1, hs.2.trans ht.2⟩]
          _ ≤ ∫ s in Ioc a b, C_ψ * G₁ s :=
              setIntegral_mono_set hdom_ioc
                (Eventually.of_forall fun s ↦ mul_nonneg hCψ (hG1_nn s))
                (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
          _ = C_ψ * ∫ s, G₁ s ∂μs := integral_const_mul C_ψ G₁
      have hG1_pow : ∀ s : ℝ, G₁ s ^ k ≤ (2 * K₀) ^ (k - 1) * Gk s := fun s ↦ by
        have hkx : Integrable (fun x ↦ |Y' om (clamp s) x| ^ k) μx :=
          ((Y' om (clamp s)).continuous.abs.pow k).continuousOn.integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
        have hres := pow_k_integral_le hk (Y' om (clamp s)).continuous.abs.aestronglyMeasurable hkx
        rw [hμx_real] at hres
        exact hres
      have hs_pow := pow_k_integral_le hk hG1_c.aestronglyMeasurable hG1_ik
      rw [hμs_real] at hs_pow
      have hpow_g1 : (∫ s, G₁ s ∂μs) ^ k ≤
          (b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1) * ∫ s, Gk s ∂μs := by
        have hi_gk : Integrable Gk μs :=
          hGk_c.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
        calc (∫ s, G₁ s ∂μs) ^ k ≤ (b - a) ^ (k - 1) * ∫ s, G₁ s ^ k ∂μs := hs_pow
          _ ≤ (b - a) ^ (k - 1) * ∫ s, (2 * K₀) ^ (k - 1) * Gk s ∂μs :=
              mul_le_mul_of_nonneg_left (integral_mono hG1_ik (hi_gk.const_mul _) hG1_pow)
                (pow_nonneg (sub_nonneg.mpr hab) _)
          _ = (b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1) * ∫ s, Gk s ∂μs := by
              rw [integral_const_mul]; ring
      calc |∫ s in a..t,
            lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ| ^ k
          ≤ (C_ψ * ∫ s, G₁ s ∂μs) ^ k := pow_le_pow_left₀ (abs_nonneg _) hlin_s k
        _ = C_ψ ^ k * (∫ s, G₁ s ∂μs) ^ k := mul_pow _ _ _
        _ ≤ C_ψ ^ k * ((b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1) * ∫ s, Gk s ∂μs) :=
            mul_le_mul_of_nonneg_left hpow_g1 (pow_nonneg hCψ _)
        _ = C_ψ ^ k * (b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1) * ∫ s, Gk s ∂μs := by ring
  have htonelli : ∫⁻ om, ENNReal.ofReal
      (∫ s, (∫ x, |Y' om (clamp s) x| ^ k ∂μx) ∂μs) ∂μ ≤
      ENNReal.ofReal ((b - a) * (2 * K₀) * C_bd) := by
    have heq_om : ∀ om,
        ENNReal.ofReal (∫ s, (∫ x, |Y' om (clamp s) x| ^ k ∂μx) ∂μs) =
        ∫⁻ s, (∫⁻ x, ENNReal.ofReal (|Y' om (clamp s) x| ^ k) ∂μx) ∂μs :=
      fun om ↦ by
      have hi_s : Integrable (fun s ↦ ∫ x, |Y' om (clamp s) x| ^ k ∂μx) μs := by
        let sl : C(Icc a b, C(Icc (-K₀) K₀, ℝ)) :=
          (@Homeomorph.curry (Icc a b) (Icc (-K₀) K₀) ℝ _ _ _ _ inferInstance)
            ⟨fun p ↦ |curryH.symm (Y' om) (p.1, p.2.1)| ^ k,
              (continuous_abs.comp ((curryH.symm (Y' om)).continuous.comp
                (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).pow k⟩
        have hc : Continuous (fun s : Icc a b ↦ ∫ x, |Y' om s x| ^ k ∂μx) := by
          have heq : (fun s : Icc a b ↦ ∫ x, |Y' om s x| ^ k ∂μx) = fun s ↦
              ∫ x in (-K₀)..K₀,
                (if hx : x ∈ Icc (-K₀) K₀ then sl s ⟨x, hx⟩ else 0) * 1 := by
            ext s; rw [intervalIntegral.integral_of_le (by linarith)]
            refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
            rw [dite_eq_left (Ioc_subset_Icc_self hx), mul_one]; rfl
          rw [heq]
          exact (continuous_compactPairing_evalBox hK₀ zero_le_one
            (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ)))
            (fun _ ↦ by norm_num)).comp sl.continuous
        exact (hc.comp hclamp_c).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [ofReal_integral_eq_lintegral_ofReal hi_s
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)]
      refine lintegral_congr fun s ↦ ?_
      have hi_x : Integrable (fun x ↦ |Y' om (clamp s) x| ^ k) μx :=
        ((Y' om (clamp s)).continuous.abs.pow k).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      exact ofReal_integral_eq_lintegral_ofReal hi_x (.of_forall fun _ ↦ by positivity)
    simp_rw [heq_om]
    have hmeas_sx : Measurable (fun q : (Ω × ℝ) × ℝ ↦
        ENNReal.ofReal (|Y' q.1.1 (clamp q.1.2) q.2| ^ k)) := by
      have hm_arg : Measurable (fun q : (Ω × ℝ) × ℝ ↦ (q.1.1, clamp q.1.2, q.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          ((hclamp_c.measurable.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      exact ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp (hY'_jm.comp hm_arg)).pow_const k)
    have hmeas_s : ∀ s : ℝ, Measurable (fun p : Ω × ℝ ↦
        ENNReal.ofReal (|Y' p.1 (clamp s) p.2| ^ k)) := fun s ↦ by
      have hm_arg : Measurable (fun p : Ω × ℝ ↦ (p.1, clamp s, p.2)) :=
        measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
      exact ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp (hY'_jm.comp hm_arg)).pow_const k)
    have hswap1 :
        (∫⁻ om, ∫⁻ s,
          (∫⁻ x, ENNReal.ofReal (|Y' om (clamp s) x| ^ k) ∂μx) ∂μs ∂μ) =
        ∫⁻ s, ∫⁻ om, (∫⁻ x,
          ENNReal.ofReal (|Y' om (clamp s) x| ^ k) ∂μx) ∂μ ∂μs :=
      lintegral_lintegral_swap
        ((Measurable.lintegral_prod_right' hmeas_sx : Measurable (fun p : Ω × ℝ ↦
          ∫⁻ x, ENNReal.ofReal (|Y' p.1 (clamp p.2) x| ^ k) ∂μx)).aemeasurable)
    rw [hswap1]
    have hinner_s : ∀ s : ℝ,
        ∫⁻ om, (∫⁻ x, ENNReal.ofReal (|Y' om (clamp s) x| ^ k) ∂μx) ∂μ ≤
          ENNReal.ofReal ((2 * K₀) * C_bd) := fun s ↦ by
      rw [lintegral_lintegral_swap (hmeas_s s).aemeasurable]
      have hinner_x : ∀ x : ℝ, |x| ≤ K₀ →
          ∫⁻ om, ENNReal.ofReal (|Y' om (clamp s) x| ^ k) ∂μ ≤ ENNReal.ofReal C_bd :=
        fun x hx ↦ by
          have hae : (fun om ↦ ENNReal.ofReal (|Y' om (clamp s) x| ^ k)) =ᵐ[μ]
              fun om ↦ ENNReal.ofReal (|Y om (clamp s) x| ^ k) :=
            hY_ae.mono fun om hom ↦ by simp [hom]
          rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal
            (hYk (clamp s) x hx).1 (.of_forall fun _ ↦ by positivity)]
          exact ENNReal.ofReal_le_ofReal (hYk (clamp s) x hx).2
      calc ∫⁻ x, ∫⁻ om, ENNReal.ofReal (|Y' om (clamp s) x| ^ k) ∂μ ∂μx
          ≤ ∫⁻ _, ENNReal.ofReal C_bd ∂μx :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
              hinner_x x (abs_le.mpr ⟨hx.1.le, hx.2⟩))
        _ = ENNReal.ofReal C_bd * μx univ := lintegral_const _
        _ = ENNReal.ofReal ((2 * K₀) * C_bd) := by
            rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
              ← ENNReal.ofReal_mul (by positivity), mul_comm C_bd]
    calc ∫⁻ s,
          ∫⁻ om, (∫⁻ x, ENNReal.ofReal (|Y' om (clamp s) x| ^ k) ∂μx) ∂μ ∂μs
        ≤ ∫⁻ _, ENNReal.ofReal ((2 * K₀) * C_bd) ∂μs := lintegral_mono hinner_s
      _ = ENNReal.ofReal ((2 * K₀) * C_bd) * μs univ := lintegral_const _
      _ = ENNReal.ofReal ((b - a) * (2 * K₀) * C_bd) := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc,
            ← ENNReal.ofReal_mul (by positivity), mul_comm ((2 * K₀) * C_bd), ← mul_assoc]
  have hM_eq : C_ψ ^ k * (b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1) *
      ((b - a) * (2 * K₀) * C_bd) = M := by
    have hk1 : (k - 1) + 1 = k := by rcases hk with rfl | rfl <;> norm_num
    dsimp only [M]
    calc C_ψ ^ k * (b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1) * ((b - a) * (2 * K₀) * C_bd)
        = C_ψ ^ k * ((b - a) ^ (k - 1) * (b - a)) *
            ((2 * K₀) ^ (k - 1) * (2 * K₀)) * C_bd := by ring
      _ = C_ψ ^ k * (b - a) ^ k * (2 * K₀) ^ k * C_bd := by
            rw [← pow_succ, ← pow_succ, hk1]
  have hlint_bd : ∫⁻ om, ENNReal.ofReal (|∫ s in a..t,
      lineSpatialPairing (if hs : s ∈ Icc a b then Y om ⟨s, hs⟩ else 0) ψ| ^ k) ∂μ ≤
      ENNReal.ofReal M := by
    have hae : (fun om ↦ ENNReal.ofReal (|∫ s in a..t,
        lineSpatialPairing (if hs : s ∈ Icc a b then Y om ⟨s, hs⟩ else 0) ψ| ^ k)) =ᵐ[μ]
        fun om ↦ ENNReal.ofReal (|∫ s in a..t,
        lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ| ^ k) :=
      hY_ae.mono fun om hom ↦ by simp [hom]
    rw [lintegral_congr_ae hae]
    calc ∫⁻ om, ENNReal.ofReal (|∫ s in a..t,
            lineSpatialPairing (if hs : s ∈ Icc a b then Y' om ⟨s, hs⟩ else 0) ψ| ^ k) ∂μ
        ≤ ∫⁻ om, ENNReal.ofReal (C_ψ ^ k * (b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1)) *
            ENNReal.ofReal (∫ s, (∫ x, |Y' om (clamp s) x| ^ k ∂μx) ∂μs) ∂μ := by
          refine lintegral_mono fun om ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt_le om)
      _ = ENNReal.ofReal (C_ψ ^ k * (b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1)) *
            ∫⁻ om,
              ENNReal.ofReal (∫ s, (∫ x, |Y' om (clamp s) x| ^ k ∂μx) ∂μs) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne
      _ ≤ ENNReal.ofReal (C_ψ ^ k * (b - a) ^ (k - 1) * (2 * K₀) ^ (k - 1)) *
            ENNReal.ofReal ((b - a) * (2 * K₀) * C_bd) := by gcongr
      _ = ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_mul (by
            exact mul_nonneg (mul_nonneg (pow_nonneg hCψ _) (pow_nonneg (sub_nonneg.mpr hab) _))
              (pow_nonneg (by linarith) _)), hM_eq]
  have hint : Integrable (fun om ↦ |∫ s in a..t,
      lineSpatialPairing (if hs : s ∈ Icc a b then Y om ⟨s, hs⟩ else 0) ψ| ^ k) μ := by
    refine ⟨(((continuous_abs.measurable.comp_aemeasurable hm_int).pow_const
      k).aestronglyMeasurable), ?_⟩
    have heq : (fun om ↦ (‖|∫ s in a..t,
        lineSpatialPairing
          (if hs : s ∈ Icc a b then Y om ⟨s, hs⟩ else 0) ψ| ^ k‖ₑ : ℝ≥0∞)) =
        fun om ↦ ENNReal.ofReal (|∫ s in a..t,
        lineSpatialPairing (if hs : s ∈ Icc a b then Y om ⟨s, hs⟩ else 0) ψ| ^ k) := by
      ext om; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [HasFiniteIntegral, heq]
    exact hlint_bd.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm_int, hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hCψ _)
    (pow_nonneg (sub_nonneg.mpr hab) _)) (pow_nonneg (by linarith) _)) hC_nn),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
  exact hlint_bd

/-- Uniform-in-`N` `L^4` bound for `sheLinearMartingale α (patchedNearTimeInterp ... N) φ t` and
`L^2` bound for `sheQuadMartingale α lam (patchedNearTimeInterp ... N) φ t`. -/
theorem patchedNearTimeInterp_martingale_unif_bounds
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {T : ℝ} (hT : 0 < T) {P : ∀ N : ℕ, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Z : ∀ N : ℕ, ℝ → ℤ → Ω N → ℝ} {N₀ : ℕ}
    (hZ_am : ∀ N : ℕ, N₀ ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ z : ℤ,
      AEMeasurable (Z N ((N : ℝ) ^ 2 * s) z) (P N))
    (hMom : HasMicroscopicMomentBoundsOn 0 T P Z)
    (α lam : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∃ M_lin M_quad : ℝ, 0 ≤ M_lin ∧ 0 ≤ M_quad ∧
      ∀ᶠ N : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun om ↦
          |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4) (P N) ∧
        (∫ om, |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4 ∂P N ≤
          M_lin) ∧
        Integrable (fun om ↦
          |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 2) (P N) ∧
        ∫ om, |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 2 ∂P N ≤
          M_quad := by
  obtain ⟨K₀, C₀, _, C₂, _, hK₀, hC₀, _, hC₂, _, hout, _, hbd, _, _⟩ :=
    exists_bounds_of_contDiff_hasCompactSupport hφ hsupp
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp h1).2
  obtain ⟨κ₂, C_p4, hκ₂, hC_p4, hZc4_ev⟩ :=
    patchedNearTimeInterp_pow_integral_le hT hZ_am hMom 2 (by omega)
  let C_box : ℝ := C_p4 * Real.exp (4 * κ₂ * (K₀ + 1))
  have hCbox_nn : 0 ≤ C_box := by dsimp only [C_box]; positivity
  let M_space : ℝ := C₀ ^ 4 * (2 * K₀) ^ 4 * C_box
  let M_time2 : ℝ := C₂ ^ 4 * (T - 0) ^ 4 * (2 * K₀) ^ 4 * C_box
  let M_lin : ℝ := 27 * (M_space + M_space + (|α| / 2) ^ 4 * M_time2)
  let M_sq_int : ℝ := (C₀ ^ 2) ^ 2 * (T - 0) ^ 2 * (2 * K₀) ^ 2 * C_box
  let M_quad : ℝ := 2 * (M_lin + lam ^ 4 * M_sq_int)
  refine ⟨M_lin, M_quad, by positivity, by positivity, ?_⟩
  have hevalT_c : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      Continuous (fun f : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) ↦ f ⟨t, ht⟩) :=
    fun t ht ↦ continuous_eval.comp (continuous_id.prodMk continuous_const)
  let sqSpace : C(C(ℝ, ℝ), C(ℝ, ℝ)) :=
    ⟨ContinuousMap.comp ⟨fun y : ℝ ↦ y ^ 2, continuous_pow 2⟩,
      ContinuousMap.continuous_postcomp _⟩
  let sqPath : C(C(Icc (0 : ℝ) T, C(ℝ, ℝ)), C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :=
    ⟨ContinuousMap.comp sqSpace, ContinuousMap.continuous_postcomp _⟩
  have h_abs_add3 : ∀ a b c : ℝ, |a - b - c| ^ 4 ≤ 27 * (|a| ^ 4 + |b| ^ 4 + |c| ^ 4) := by
    intro a b c
    have htri : |a - b - c| ≤ |a| + |b| + |c| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    have hpow : |a - b - c| ^ 4 ≤ (|a| + |b| + |c|) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) htri 4
    have h2 : (|a| + |b| + |c|) ^ 2 ≤ 3 * (|a| ^ 2 + |b| ^ 2 + |c| ^ 2) := by
      nlinarith [sq_nonneg (|a| - |b|), sq_nonneg (|a| - |c|), sq_nonneg (|b| - |c|)]
    have h4 : (|a| + |b| + |c|) ^ 4 ≤ 9 * (|a| ^ 2 + |b| ^ 2 + |c| ^ 2) ^ 2 := by
      calc (|a| + |b| + |c|) ^ 4 = ((|a| + |b| + |c|) ^ 2) ^ 2 := by ring
        _ ≤ (3 * (|a| ^ 2 + |b| ^ 2 + |c| ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) h2 2
        _ = 9 * (|a| ^ 2 + |b| ^ 2 + |c| ^ 2) ^ 2 := by ring
    have hsq : (|a| ^ 2 + |b| ^ 2 + |c| ^ 2) ^ 2 ≤ 3 * (|a| ^ 4 + |b| ^ 4 + |c| ^ 4) := by
      nlinarith [sq_nonneg (|a| ^ 2 - |b| ^ 2), sq_nonneg (|a| ^ 2 - |c| ^ 2),
        sq_nonneg (|b| ^ 2 - |c| ^ 2)]
    linarith
  have h_abs_sub2 : ∀ a b : ℝ, |a - b| ^ 2 ≤ 2 * (|a| ^ 2 + |b| ^ 2) := fun a b ↦ by
    have htri : |a - b| ≤ |a| + |b| := abs_sub a b
    have hpow := pow_le_pow_left₀ (abs_nonneg _) htri 2
    nlinarith [sq_nonneg (|a| - |b|)]
  filter_upwards [hZc4_ev] with N hN t ht
  have hZc_am : AEMeasurable (patchedNearTimeInterp T Z N₀ N) (P N) :=
    aemeasurable_patchedNearTimeInterp hT hZ_am N
  have hbox_4 : ∀ (s : Icc (0 : ℝ) T) (x : ℝ), |x| ≤ K₀ →
      Integrable (fun om ↦ |patchedNearTimeInterp T Z N₀ N om s x| ^ 4) (P N) ∧
      ∫ om, |patchedNearTimeInterp T Z N₀ N om s x| ^ 4 ∂P N ≤ C_box := by
    intro s x hx
    have h4 := hN s x
    have h_int4 : Integrable (fun om ↦ |patchedNearTimeInterp T Z N₀ N om s x| ^ 4) (P N) := by
      simpa only [show 2 * 2 = 4 by norm_num] using h4.1
    have h_bd4 : ∫ om, |patchedNearTimeInterp T Z N₀ N om s x| ^ 4 ∂P N ≤
        C_p4 * Real.exp (4 * κ₂ * (|x| + 1)) := by
      simpa only [show 2 * 2 = 4 by norm_num,
        show (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 by norm_num] using h4.2
    exact ⟨h_int4, h_bd4.trans (by dsimp only [C_box]; gcongr)⟩
  have ht_eval_am :
      AEMeasurable (fun om ↦ patchedNearTimeInterp T Z N₀ N om ⟨t, ht⟩) (P N) :=
    (hevalT_c t ht).measurable.comp_aemeasurable hZc_am
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have h0_eval_am :
      AEMeasurable (fun om ↦ patchedNearTimeInterp T Z N₀ N om ⟨0, h0_mem⟩) (P N) :=
    (hevalT_c 0 h0_mem).measurable.comp_aemeasurable hZc_am
  have h_pt := memLp4_lineSpatialPairing_of_pow4_bd ht_eval_am hK₀ hC₀ hφ.continuous
    (fun z hz ↦ (hout z hz).1) (fun z ↦ (hbd z).1) hCbox_nn (hbox_4 ⟨t, ht⟩)
  have h_p0 := memLp4_lineSpatialPairing_of_pow4_bd h0_eval_am hK₀ hC₀ hφ.continuous
    (fun z hz ↦ (hout z hz).1) (fun z ↦ (hbd z).1) hCbox_nn (hbox_4 ⟨0, h0_mem⟩)
  have h_ptime := memLp_k_time_lineSpatialPairing_of_pow_bd (Or.inr rfl) hT.le hZc_am
    hK₀ hC₂ h2.continuous (fun z hz ↦ (hout z hz).2.2.1) (fun z ↦ (hbd z).2.2.1)
    hCbox_nn hbox_4 t ht
  let Ysq : Ω N → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := sqPath ∘ patchedNearTimeInterp T Z N₀ N
  have hYsq_am : AEMeasurable Ysq (P N) := sqPath.continuous.measurable.comp_aemeasurable hZc_am
  have hYsq_val : ∀ om s x, Ysq om s x = patchedNearTimeInterp T Z N₀ N om s x ^ 2 :=
    fun _ _ _ ↦ rfl
  have hbox_sq2 : ∀ (s : Icc (0 : ℝ) T) (x : ℝ), |x| ≤ K₀ →
      Integrable (fun om ↦ |Ysq om s x| ^ 2) (P N) ∧
      ∫ om, |Ysq om s x| ^ 2 ∂P N ≤ C_box := fun s x hx ↦ by
    simpa only [hYsq_val, abs_pow, ← pow_mul] using hbox_4 s x hx
  have h_psq := memLp_k_time_lineSpatialPairing_of_pow_bd (Or.inl rfl) hT.le hYsq_am
    hK₀ (sq_nonneg C₀) (hφ.continuous.pow 2)
    (fun z hz ↦ by simp [(hout z hz).1])
    (fun z ↦ by
      dsimp only [Pi.pow_apply]; rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd z).1 2)
    hCbox_nn hbox_sq2 t ht
  have hM_am :
      AEMeasurable (sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t) (P N) :=
    ((measurable_coordNearFiltration_sheLinearMartingale α hφ hsupp ht).mono
      ((coordNearFiltration T).le t) le_rfl).comp_aemeasurable hZc_am
  have hQ_am :
      AEMeasurable (sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ t) (P N) :=
    ((measurable_coordNearFiltration_sheQuadMartingale α lam hφ hsupp ht).mono
      ((coordNearFiltration T).le t) le_rfl).comp_aemeasurable hZc_am
  let A_t : Ω N → ℝ :=
    fun om ↦ lineSpatialPairing (patchedNearTimeInterp T Z N₀ N om ⟨t, ht⟩) φ
  let A_0 : Ω N → ℝ :=
    fun om ↦ lineSpatialPairing (patchedNearTimeInterp T Z N₀ N om ⟨0, h0_mem⟩) φ
  let B_t : Ω N → ℝ := fun om ↦ ∫ s in (0 : ℝ)..t,
    lineSpatialPairing
      (if hs : s ∈ Icc 0 T then patchedNearTimeInterp T Z N₀ N om ⟨s, hs⟩ else 0)
      (deriv (deriv φ))
  let C_t : Ω N → ℝ := fun om ↦ ∫ s in (0 : ℝ)..t,
    lineSpatialPairing (if hs : s ∈ Icc 0 T then Ysq om ⟨s, hs⟩ else 0) (φ ^ 2)
  have hAt_int : Integrable (fun om ↦ |A_t om| ^ 4) (P N) := h_pt.2.1
  have hA0_int : Integrable (fun om ↦ |A_0 om| ^ 4) (P N) := h_p0.2.1
  have hBt_int : Integrable (fun om ↦ |B_t om| ^ 4) (P N) := h_ptime.2.1
  have hCt_int : Integrable (fun om ↦ |C_t om| ^ 2) (P N) := h_psq.2.1
  have hM_pt : ∀ om : Ω N,
      |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4 ≤
      27 * (|A_t om| ^ 4 + |A_0 om| ^ 4 + (|α| / 2) ^ 4 * |B_t om| ^ 4) := fun om ↦ by
    rw [sheLinearMartingale_of_mem _ _ _ ht]
    refine (h_abs_add3 (A_t om) (A_0 om) ((α / 2) * B_t om)).trans_eq ?_
    congr 2; rw [abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num, mul_pow]
  have hM_maj : Integrable (fun om ↦
      27 * (|A_t om| ^ 4 + |A_0 om| ^ 4 + (|α| / 2) ^ 4 * |B_t om| ^ 4)) (P N) :=
    ((hAt_int.add hA0_int).add (hBt_int.const_mul _)).const_mul 27
  have hM_int : Integrable
      (fun om ↦ |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4) (P N) :=
    hM_maj.mono'
      (((continuous_abs.measurable.comp_aemeasurable hM_am).pow_const 4).aestronglyMeasurable)
      (Eventually.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hM_pt om)
  have hM_bd :
      (∫ om, |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4 ∂P N) ≤
        M_lin := by
    calc ∫ om, |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4 ∂P N
        ≤ ∫ om, 27 * (|A_t om| ^ 4 + |A_0 om| ^ 4 + (|α| / 2) ^ 4 * |B_t om| ^ 4) ∂P N :=
          integral_mono hM_int hM_maj hM_pt
      _ = 27 * ∫ om, (|A_t om| ^ 4 + |A_0 om| ^ 4 + (|α| / 2) ^ 4 * |B_t om| ^ 4) ∂P N :=
          integral_const_mul _ _
      _ = 27 * (∫ om, |A_t om| ^ 4 ∂P N + ∫ om, |A_0 om| ^ 4 ∂P N +
            (|α| / 2) ^ 4 * ∫ om, |B_t om| ^ 4 ∂P N) := by
          congr 1
          have hAt0 : Integrable (fun om ↦ |A_t om| ^ 4 + |A_0 om| ^ 4) (P N) :=
            hAt_int.add hA0_int
          have hBtm : Integrable (fun om ↦ (|α| / 2) ^ 4 * |B_t om| ^ 4) (P N) :=
            hBt_int.const_mul _
          rw [integral_add hAt0 hBtm, integral_add hAt_int hA0_int, integral_const_mul]
      _ ≤ 27 * (M_space + M_space + (|α| / 2) ^ 4 * M_time2) := by
          gcongr
          · exact h_pt.2.2
          · exact h_p0.2.2
          · exact h_ptime.2.2
      _ = M_lin := rfl
  have hQ_pt : ∀ om : Ω N,
      |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 2 ≤
      2 * (|sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4 +
        lam ^ 4 * |C_t om| ^ 2) := fun om ↦ by
    rw [sheQuadMartingale_of_mem _ _ _ _ ht]
    refine (h_abs_sub2 (sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om ^ 2)
      (lam ^ 2 * C_t om)).trans_eq ?_
    congr 2
    · rw [abs_pow, ← pow_mul]
    · have hlam4 : |lam| ^ 4 = lam ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [abs_mul, abs_pow, mul_pow, ← pow_mul, show 2 * 2 = 4 by norm_num, hlam4]
  have hQ_maj : Integrable (fun om ↦
      2 * (|sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4 +
        lam ^ 4 * |C_t om| ^ 2)) (P N) :=
    (hM_int.add (hCt_int.const_mul _)).const_mul 2
  have hQ_int : Integrable (fun om ↦
      |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 2) (P N) :=
    hQ_maj.mono'
      (((continuous_abs.measurable.comp_aemeasurable hQ_am).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun om ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hQ_pt om)
  have hQ_bd :
      ∫ om, |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 2 ∂P N ≤
        M_quad := by
    calc ∫ om, |sheQuadMartingale α lam (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 2 ∂P N
        ≤ ∫ om, 2 * (|sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4 +
            lam ^ 4 * |C_t om| ^ 2) ∂P N :=
          integral_mono hQ_int hQ_maj hQ_pt
      _ = 2 * ∫ om, (|sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4 +
            lam ^ 4 * |C_t om| ^ 2) ∂P N := integral_const_mul _ _
      _ = 2 * ((∫ om,
              |sheLinearMartingale α (patchedNearTimeInterp T Z N₀ N) φ t om| ^ 4 ∂P N) +
            lam ^ 4 * ∫ om, |C_t om| ^ 2 ∂P N) := by
          congr 1
          rw [integral_add hM_int (hCt_int.const_mul _), integral_const_mul]
      _ ≤ 2 * (M_lin + lam ^ 4 * M_sq_int) := by
          gcongr; exact h_psq.2.2
      _ = M_quad := rfl
  exact ⟨hM_int, hM_bd, hQ_int, hQ_bd⟩

end NearUniformMoments

/-- `microscopicHeatMartingale` reverses sign when both field and drift are negated. -/
@[simp] lemma microscopicHeatMartingale_neg {Ω : Type*} (α : ℝ) (Z D : ℝ → ℤ → Ω → ℝ)
    (τ : ℝ) (x : ℤ) (om : Ω) :
    microscopicHeatMartingale α (-Z) (-D) τ x om = -microscopicHeatMartingale α Z D τ x om := by
  simp only [microscopicHeatMartingale_def, Pi.neg_apply]
  have hlap (u : ℝ) : intDiscreteLaplacian (fun y ↦ -Z u y om) x =
      -intDiscreteLaplacian (fun y ↦ Z u y om) x := by
    simp only [intDiscreteLaplacian_def]; ring
  simp_rw [hlap, mul_neg, ← neg_add, intervalIntegral.integral_neg]
  ring

end ProbabilityTheory.MicroscopicLimit
