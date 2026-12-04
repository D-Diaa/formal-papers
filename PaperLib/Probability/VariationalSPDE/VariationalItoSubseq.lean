module

public import PaperLib.Probability.VariationalSPDE.VariationalItoSmooth
public import PaperLib.Probability.VariationalSPDE.ItoEnergy

/-!
# Split BDG Bound and Diagonal Subsequence for the Variational Itô Formula

Implements the split BDG bound and Step D of the Krylov–Rozovskii variational Itô formula:

* `IsCylindricalInnerIntegral.integral_sSup_abs_sub_le_bdg_split`: sharper split BDG bound for the
  difference of two cylindrical scalar inner stochastic integrals with the same Hilbert–Schmidt
  diffusion `Φ`, trading a cutoff `R ≥ 0` on `‖Φ‖_HS` for an `L^2([0, T] × Ω; H)` state difference.
* `smoothState_cauchy_subseq`: Step D — Cauchy convergence of the smoothed scalar martingales `M_λ`
  and diagonal subsequence extraction `lam k → ∞` with pathwise uniform convergence of `M_{lam k}`
  and `‖X_{lam k}‖^2` and a.e.-in-time strong convergence `X_{lam k} → ι ∘ u`.
* `variational_ito_pathwise`: Steps E & F — purely deterministic construction of the continuous
  `H`-valued version `X` via Riesz representation, full-measure sequence extraction
  (`exists_seq_tendsto_mul_zero_of_integrableOn`), norm identification `‖X t‖^2 = Φ t`, strong
  convergence `X_k t → X t`, and continuity `ContinuousOn X (Iic T)`.
* `exists_variational_ito_solution`: Step G — assembles the continuous `H`-valued semimartingale
  modification `X` and scalar stochastic integral `M` satisfying the weak evolution equation, the
  pathwise Itô squared-norm identity, and the exponentially weighted expected energy identity.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology Interval

namespace ProbabilityTheory

/-! ### Auxiliary inequalities and Borel–Cantelli helpers -/

section Helpers

private lemma sSup_norm_image_Iic_nonneg' {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0}
    (g : ℝ≥0 → E) : 0 ≤ sSup ((fun t : ℝ≥0 ↦ ‖g t‖) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

private lemma sSup_abs_image_Iic_nonneg {T : ℝ≥0} (g : ℝ≥0 → ℝ) :
    0 ≤ sSup ((fun t : ℝ≥0 ↦ |g t|) '' Iic T) :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

private lemma norm_innerSL_eq' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : H) : ‖innerSL ℝ x‖ = ‖x‖ :=
  (InnerProductSpace.toDual ℝ H).norm_map x

private lemma norm_clampBall_le_self' {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {r : ℝ} (hr : 0 ≤ r) (x : H) : ‖clampBall r x‖ ≤ ‖x‖ := by
  rw [clampBall_def]
  split_ifs with h
  · exact le_rfl
  · have hlt : r < ‖x‖ := lt_of_not_ge h
    have hpos : 0 < ‖x‖ := hr.trans_lt hlt
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hpos.le),
      div_mul_cancel₀ r hpos.ne']
    exact hlt.le

theorem holderConj_div_sub_one {p : ℝ} (hp : 1 < p) :
    0 < p ∧ 1 < p / (p - 1) ∧ 0 < p / (p - 1) ∧ p.HolderConjugate (p / (p - 1)) := by
  have hp_pos : 0 < p := by linarith
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < p / (p - 1) := by linarith
  refine ⟨hp_pos, hq, hq_pos, ?_⟩
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  field_simp [(by linarith : p - 1 ≠ 0)]; ring

private lemma integral_sqrt_le_sqrt_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P) :
    ∫ ω, Real.sqrt (f ω) ∂P ≤ Real.sqrt (∫ ω, f ω ∂P) := by
  have hI_nn : 0 ≤ ∫ ω, f ω ∂P := integral_nonneg hf_nn
  rcases hI_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero]
    have hae : f =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp h0.symm
    have hae' : (fun ω ↦ Real.sqrt (f ω)) =ᵐ[P] fun _ ↦ 0 :=
      hae.mono fun ω hω ↦ by simp [hω]
    rw [integral_congr_ae hae', integral_zero]
  · set c : ℝ := Real.sqrt (∫ ω, f ω ∂P)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
    have hcsq : c ^ 2 = ∫ ω, f ω ∂P := Real.sq_sqrt hI_nn
    have hpt : ∀ ω, Real.sqrt (f ω) ≤ f ω / (2 * c) + c / 2 := fun ω ↦ by
      have hsq : 0 ≤ (Real.sqrt (f ω) - c) ^ 2 := sq_nonneg _
      have hsf : Real.sqrt (f ω) ^ 2 = f ω := Real.sq_sqrt (hf_nn ω)
      have h1 : 2 * c * Real.sqrt (f ω) ≤ f ω + c ^ 2 := by nlinarith
      rw [div_add_div _ _ (by positivity) (by norm_num : (2 : ℝ) ≠ 0),
        le_div_iff₀ (by positivity)]
      nlinarith
    have hle := integral_mono (integrable_sqrt_of_integrable hf_int hf_nn)
      ((hf_int.div_const (2 * c)).fun_add (integrable_const (c / 2))) hpt
    rw [integral_add (hf_int.div_const (2 * c)) (integrable_const (c / 2)),
      integral_div, integral_const, probReal_univ, one_smul, ← hcsq] at hle
    have heq : c ^ 2 / (2 * c) + c / 2 = c := by field_simp [hc_pos.ne']; ring
    linarith

private lemma integral_mul_sqrt_le_sqrt_mul_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {S A : Ω → ℝ}
    (hA_nn : ∀ ω, 0 ≤ A ω)
    (hS2_int : Integrable (fun ω ↦ S ω ^ 2) P) (hA_int : Integrable A P)
    (hSA_int : Integrable (fun ω ↦ S ω * Real.sqrt (A ω)) P) :
    ∫ ω, S ω * Real.sqrt (A ω) ∂P ≤
      Real.sqrt (∫ ω, S ω ^ 2 ∂P) * Real.sqrt (∫ ω, A ω ∂P) := by
  have hIS_nn : 0 ≤ ∫ ω, S ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hIA_nn : 0 ≤ ∫ ω, A ω ∂P := integral_nonneg hA_nn
  rcases hIS_nn.eq_or_lt with hS0 | hSpos
  · rw [← hS0, Real.sqrt_zero, zero_mul]
    have hae : (fun ω ↦ S ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hS2_int).mp hS0.symm
    have hae' : (fun ω ↦ S ω * Real.sqrt (A ω)) =ᵐ[P] fun _ ↦ 0 :=
      hae.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae hae', integral_zero]
  · rcases hIA_nn.eq_or_lt with hA0 | hApos
    · rw [← hA0, Real.sqrt_zero, mul_zero]
      have hae : A =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hA_nn hA_int).mp hA0.symm
      have hae' : (fun ω ↦ S ω * Real.sqrt (A ω)) =ᵐ[P] fun _ ↦ 0 :=
        hae.mono fun ω hω ↦ by simp [hω]
      rw [integral_congr_ae hae', integral_zero]
    · set a : ℝ := Real.sqrt (∫ ω, S ω ^ 2 ∂P)
      set b : ℝ := Real.sqrt (∫ ω, A ω ∂P)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hSpos
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hApos
      have hasq : a ^ 2 = ∫ ω, S ω ^ 2 ∂P := Real.sq_sqrt hIS_nn
      have hbsq : b ^ 2 = ∫ ω, A ω ∂P := Real.sq_sqrt hIA_nn
      have hpt : ∀ ω, S ω * Real.sqrt (A ω) ≤
          (b / (2 * a)) * S ω ^ 2 + (a / (2 * b)) * A ω := fun ω ↦ by
        have hsq : 0 ≤ (b * S ω - a * Real.sqrt (A ω)) ^ 2 := sq_nonneg _
        have h1 : 2 * a * b * (S ω * Real.sqrt (A ω)) ≤ b ^ 2 * S ω ^ 2 + a ^ 2 * A ω := by
          nlinarith [Real.sq_sqrt (hA_nn ω)]
        have h2 : (b / (2 * a)) * S ω ^ 2 + (a / (2 * b)) * A ω =
            (b ^ 2 * S ω ^ 2 + a ^ 2 * A ω) / (2 * a * b) := by
          field_simp [ha_pos.ne', hb_pos.ne']
        rw [h2, le_div_iff₀ (by positivity)]
        linarith
      have hle := integral_mono hSA_int
        ((hS2_int.const_mul (b / (2 * a))).fun_add (hA_int.const_mul (a / (2 * b)))) hpt
      rw [integral_add (hS2_int.const_mul _) (hA_int.const_mul _),
        integral_const_mul, integral_const_mul, ← hasq, ← hbsq] at hle
      have heq : b / (2 * a) * a ^ 2 + a / (2 * b) * b ^ 2 = a * b := by
        field_simp [ha_pos.ne', hb_pos.ne']; ring
      linarith

private lemma ae_summable_of_integral_le_geom {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {g : ℕ → α → ℝ}
    (hg_nn : ∀ k x, 0 ≤ g k x)
    (hg_int : ∀ k, Integrable (g k) μ)
    (hg_bd : ∀ k, ∫ x, g k x ∂μ ≤ (1 / 2 : ℝ) ^ k) :
    ∀ᵐ x ∂μ, Summable (fun k ↦ g k x) := by
  have hmeas : ∀ k, AEMeasurable (fun x ↦ ENNReal.ofReal (g k x)) μ := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hg_int k).aestronglyMeasurable.aemeasurable
  have hlint : ∫⁻ x, ∑' k, ENNReal.ofReal (g k x) ∂μ < ⊤ := by
    rw [lintegral_tsum hmeas]
    have hterm : ∀ k, ∫⁻ x, ENNReal.ofReal (g k x) ∂μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int k) (Eventually.of_forall (hg_nn k))]
      exact ENNReal.ofReal_le_ofReal (hg_bd k)
    have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hfin : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hgeom]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (tsum_le_tsum hterm) hfin
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint.ne] with x hx
  refine summable_of_sum_le (c := (∑' k, ENNReal.ofReal (g k x)).toReal)
    (fun k ↦ hg_nn k x) fun s ↦ ?_
  have h1 : ENNReal.ofReal (∑ k ∈ s, g k x) ≤ ∑' k, ENNReal.ofReal (g k x) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hg_nn k x)]
    exact sum_le_tsum s
  exact (ENNReal.ofReal_le_iff_le_toReal hx.ne).mp h1

theorem tendsto_integral_tail_hs_zero {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (e : HilbertBasis κ ℝ U) {T : ℝ≥0}
    {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ_prog : IsStronglyProgressiveOn ℱ T Φ)
    (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt)
    (hΦ_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T))
    (hΦ_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P) :
    Tendsto (fun R : ℝ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
      else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) atTop (𝓝 0) := by
  have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (Φ s ω).hilbertSchmidtNorm ^ 2) :=
    isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hΦ_prog hΦ_hs
  have hnorm_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (Φ s ω).hilbertSchmidtNorm) :=
    fun t ht ↦ by
      have heq : (fun p : Set.Iic t × Ω ↦ (Φ p.1.1 p.2).hilbertSchmidtNorm) =
          fun p ↦ Real.sqrt ((Φ p.1.1 p.2).hilbertSchmidtNorm ^ 2) := by
        ext p; exact (Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).symm
      rw [heq]; exact Real.continuous_sqrt.comp_stronglyMeasurable (hsq_prog t ht)
  have htail_prog : ∀ R : ℝ, IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ if (Φ s ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
        else (Φ s ω).hilbertSchmidtNorm ^ 2) := fun R t ht ↦
    StronglyMeasurable.ite (measurableSet_le (hnorm_prog t ht).measurable measurable_const)
      stronglyMeasurable_const (hsq_prog t ht)
  have hmeas_R : ∀ R : ℝ, AEStronglyMeasurable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
      else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := fun R ↦
    (((htail_prog R).stronglyMeasurable_setIntegral_Icc le_rfl).mono
      (ℱ.le T)).aestronglyMeasurable
  have hbound : ∀ R : ℝ, ∀ᵐ ω ∂P, ‖∫ s in Icc (0 : ℝ) T,
      if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
      else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2‖ ≤
      ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
    intro R
    filter_upwards [hΦ_ae] with ω hΦω
    have hpt_nn : ∀ s : ℝ, 0 ≤ if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
        else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := fun s ↦ by split_ifs <;> positivity
    have hpt_le : ∀ s : ℝ, (if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
        else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ≤
        (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := fun s ↦ by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hint_tail : IntegrableOn (fun s : ℝ ↦
        if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
        else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
      hΦω.mono' (stronglyMeasurable_eval_of_progressive (htail_prog R) ω)
        (Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (hpt_nn s)]; exact hpt_le s)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun s _ ↦ hpt_nn s)]
    exact setIntegral_mono_on hint_tail hΦω measurableSet_Icc fun s _ ↦ hpt_le s
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun R : ℝ ↦ ∫ s in Icc (0 : ℝ) T,
      if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
      else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) atTop (𝓝 0) := by
    filter_upwards [hΦ_ae] with ω hΦω
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (f := fun _ : ℝ ↦ (0 : ℝ))
      (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Eventually.of_forall fun R ↦ stronglyMeasurable_eval_of_progressive (htail_prog R) ω)
      (Eventually.of_forall fun R ↦ Eventually.of_forall fun s ↦ by split_ifs <;> simp [sq_nonneg])
      hΦω (Eventually.of_forall fun s ↦ tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop (Φ s.toNNReal ω).hilbertSchmidtNorm] with R hR
        have hle : (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R := hR
        simp only [hle, ↓reduceIte]))
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (f := fun _ : Ω ↦ (0 : ℝ))
    (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
    (Eventually.of_forall hmeas_R) (Eventually.of_forall hbound) hΦ_int hlim_ae

private lemma tendsto_inv_mul_smoothDual_zero {Ω V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {T t : ℝ≥0} (ht : t ≤ T)
    {η : ℝ≥0 → Ω → StrongDual ℝ V} {ω : Ω}
    (hη_int1 : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) T))
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k) (hlam_top : Tendsto lam atTop atTop) (v : V) :
    Tendsto (fun k ↦ (lam k)⁻¹ * smoothDual η (lam k) t ω v) atTop (𝓝 0) := by
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
  have hη_t : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) t) := hη_int1.mono_set hsub
  have hdom : IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖) (Icc (0 : ℝ) t) := hη_t.norm
  have hlim_int : Tendsto (fun k ↦ ∫ s in Icc (0 : ℝ) t,
      Real.exp (-(lam k) * ((t : ℝ) - s)) * ‖η s.toNNReal ω‖) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (F := fun k s ↦ Real.exp (-(lam k) * ((t : ℝ) - s)) * ‖η s.toNNReal ω‖)
      (f := fun _ : ℝ ↦ (0 : ℝ)) (fun s : ℝ ↦ ‖η s.toNNReal ω‖)
      (fun k ↦ ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        hdom.aestronglyMeasurable) hdom (fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hexp_le : Real.exp (-(lam k) * ((t : ℝ) - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hlam_pos k, hs.2])
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
      nlinarith [norm_nonneg (η s.toNNReal ω)]) (by
      have hne : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) t), s ≠ (t : ℝ) := by
        rw [ae_iff]
        have hsub' : {s : ℝ | ¬ s ≠ (t : ℝ)} ⊆ {(t : ℝ)} := fun s hs ↦ by simpa using hs
        exact measure_mono_null hsub' (le_zero_iff.mp
          ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton))
      filter_upwards [ae_restrict_mem measurableSet_Icc, hne] with s hs hne_s
      have hpos : 0 < (t : ℝ) - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne_s)
      have hneg_top : Tendsto (fun k ↦ -(lam k) * ((t : ℝ) - s)) atTop atBot := by
        have h1 : Tendsto (fun k ↦ (lam k) * ((t : ℝ) - s)) atTop atTop :=
          hlam_top.atTop_mul_const hpos
        exact (tendsto_neg_atTop_atBot.comp h1).congr fun k ↦ by
          dsimp only [Function.comp_apply]; ring
      simpa using (Real.tendsto_exp_atBot.comp hneg_top).mul_const ‖η s.toNNReal ω‖)
  refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [zero_mul] using hlim_int.mul_const ‖v‖)
  have hsm_eq : (lam k)⁻¹ * smoothDual η (lam k) t ω v =
      (∫ s in Icc (0 : ℝ) t, Real.exp (-(lam k) * ((t : ℝ) - s)) • η s.toNNReal ω) v := by
    rw [smoothDual_def, expSmooth_eq_factor, smul_apply, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hlam_pos k).ne', one_mul,
      ← smul_eq_mul, ← smul_apply, ← integral_smul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [smul_smul, ← Real.exp_add]
    congr 2; ring
  rw [Real.norm_eq_abs, hsm_eq]
  have h1 : |(∫ s in Icc (0 : ℝ) t, Real.exp (-(lam k) * ((t : ℝ) - s)) • η s.toNNReal ω) v| ≤
      ‖∫ s in Icc (0 : ℝ) t, Real.exp (-(lam k) * ((t : ℝ) - s)) • η s.toNNReal ω‖ * ‖v‖ := by
    simpa only [Real.norm_eq_abs] using
      (∫ s in Icc (0 : ℝ) t, Real.exp (-(lam k) * ((t : ℝ) - s)) • η s.toNNReal ω).le_opNorm v
  have h2 : ‖∫ s in Icc (0 : ℝ) t, Real.exp (-(lam k) * ((t : ℝ) - s)) • η s.toNNReal ω‖ ≤
      ∫ s in Icc (0 : ℝ) t, Real.exp (-(lam k) * ((t : ℝ) - s)) * ‖η s.toNNReal ω‖ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))

end Helpers

/-! ### Split BDG bound for differences of cylindrical scalar inner integrals -/

section SplitBDG

/-- **Split $p = 1$ BDG bound** for the difference of two cylindrical scalar inner integrals sharing
the same Hilbert–Schmidt diffusion `Φ`: for any cutoff `R ≥ 0`,
`E[sup_{t ≤ T} |M₁ t - M₂ t|] ≤ 9 R (E[∫_0^T ‖X₁ - X₂‖^2])^{1/2} +
9 (E[(sup ‖X₁‖ + sup ‖X₂‖)^2])^{1/2} (E[∫_0^T 1_{‖Φ‖_HS > R} ‖Φ‖_HS^2])^{1/2}`. -/
theorem IsCylindricalInnerIntegral.integral_sSup_abs_sub_le_bdg_split
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {X₁ X₂ : ℝ≥0 → Ω → H} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)} {M₁ M₂ : ℝ≥0 → Ω → ℝ}
    (hM₁ : IsCylindricalInnerIntegral ℱ P β e T X₁ Φ M₁)
    (hM₂ : IsCylindricalInnerIntegral ℱ P β e T X₂ Φ M₂)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ ω, sSup ((fun t : ℝ≥0 ↦ |M₁ t ω - M₂ t ω|) '' Iic T) ∂P ≤
      9 * R * Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ^ 2) ∂P) +
      9 * Real.sqrt (∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖X₁ t ω‖) '' Iic T) +
        sSup ((fun t : ℝ≥0 ↦ ‖X₂ t ω‖) '' Iic T)) ^ 2 ∂P) *
        Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
          if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
          else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨Mn₁, hMn₁, hlim₁⟩ := hM₁.exists_approx
  obtain ⟨Mn₂, hMn₂, hlim₂⟩ := hM₂.exists_approx
  let S₁ : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X₁ t ω‖) '' Iic T)
  let S₂ : Ω → ℝ := fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖X₂ t ω‖) '' Iic T)
  let S : Ω → ℝ := fun ω ↦ S₁ ω + S₂ ω
  let D : Ω → ℝ := fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ^ 2
  let A_full : Ω → ℝ := fun ω ↦
    ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  let A_tail : Ω → ℝ := fun ω ↦ ∫ s in Icc (0 : ℝ) T,
    if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
    else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hS₁_nn (ω : Ω) : 0 ≤ S₁ ω := sSup_norm_image_Iic_nonneg' _
  have hS₂_nn (ω : Ω) : 0 ≤ S₂ ω := sSup_norm_image_Iic_nonneg' _
  have hS_nn (ω : Ω) : 0 ≤ S ω := add_nonneg (hS₁_nn ω) (hS₂_nn ω)
  have hD_nn (ω : Ω) : 0 ≤ D ω := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hAt_nn (ω : Ω) : 0 ≤ A_tail ω := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ by
    split_ifs <;> positivity
  have hS_lp : MemLp S 2 P :=
    hM₁.hasContinuousSupMoment_state.memLp_sSup_norm.add
      hM₂.hasContinuousSupMoment_state.memLp_sSup_norm
  have hS2_int : Integrable (fun ω ↦ S ω ^ 2) P :=
    hS_lp.norm.integrable_sq.congr (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hS_nn ω)])
  have hD_int : Integrable D P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖X₁ s ω - X₂ s ω‖ ^ 2) := fun t ht ↦
      (continuous_norm.pow 2).comp_stronglyMeasurable
        ((hM₁.hasContinuousSupMoment_state.isStronglyProgressiveOn t ht).sub
          (hM₂.hasContinuousSupMoment_state.isStronglyProgressiveOn t ht))
    have hsm := ((hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
      (ℱ.le T)).aestronglyMeasurable (μ := P)
    refine (hS2_int.const_mul (T : ℝ)).mono' hsm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hD_nn ω)]
    have hcont : ContinuousOn (fun s : ℝ ↦ ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ^ 2)
        (Icc (0 : ℝ) T) :=
      ((((hM₁.hasContinuousSupMoment_state.continuousOn_path ω).sub
        (hM₂.hasContinuousSupMoment_state.continuousOn_path ω)).comp
        continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
          Real.toNNReal_le_iff_le_coe.mpr hs.2).norm.pow 2)
    have hle := setIntegral_mono_on (μ := volume) hcont.integrableOn_Icc
      (continuousOn_const (c := S ω ^ 2)).integrableOn_Icc measurableSet_Icc fun s hs ↦ by
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have h1 := norm_le_sSup_image_Iic hsT (hM₁.hasContinuousSupMoment_state.continuousOn_path ω)
        have h2 := norm_le_sSup_image_Iic hsT (hM₂.hasContinuousSupMoment_state.continuousOn_path ω)
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1 h2)) 2
    simpa [D, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg T),
      smul_eq_mul] using hle
  have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (Φ s ω).hilbertSchmidtNorm ^ 2) :=
    isStronglyProgressiveOn_hilbertSchmidtNorm_sq e hM₁.isStronglyProgressiveOn_diffusion
      (fun s hs ω ↦ hM₁.isHilbertSchmidt_diffusion hs ω)
  have hnorm_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ (Φ s ω).hilbertSchmidtNorm) :=
    fun t ht ↦ by
      have heq : (fun p : Set.Iic t × Ω ↦ (Φ p.1.1 p.2).hilbertSchmidtNorm) =
          fun p ↦ Real.sqrt ((Φ p.1.1 p.2).hilbertSchmidtNorm ^ 2) := by
        ext p; exact (Real.sqrt_sq (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).symm
      rw [heq]; exact Real.continuous_sqrt.comp_stronglyMeasurable (hsq_prog t ht)
  have htail_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ if (Φ s ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
        else (Φ s ω).hilbertSchmidtNorm ^ 2) := fun t ht ↦
    StronglyMeasurable.ite (measurableSet_le (hnorm_prog t ht).measurable measurable_const)
      stronglyMeasurable_const (hsq_prog t ht)
  have hAt_int : Integrable A_tail P := by
    have hsm := ((htail_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
      (ℱ.le T)).aestronglyMeasurable (μ := P)
    refine hM₁.integrable_integral_hilbertSchmidtNorm_sq.mono' hsm ?_
    filter_upwards [hM₁.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω
    have hint_t : IntegrableOn (fun s : ℝ ↦
        if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
        else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
      hΦω.mono' (stronglyMeasurable_eval_of_progressive htail_prog ω)
        (Eventually.of_forall fun s ↦ by split_ifs <;> simp [sq_nonneg])
    rw [Real.norm_of_nonneg (hAt_nn ω)]
    exact setIntegral_mono_on hint_t hΦω measurableSet_Icc fun s _ ↦ by
      split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  have hSA_full_int : Integrable (fun ω ↦ S ω * Real.sqrt (A_full ω)) P := by
    have h1 := integrable_sSup_mul_sqrt_hs hM₁.hasContinuousSupMoment_state
      hM₁.integrable_integral_hilbertSchmidtNorm_sq
    have h2 := integrable_sSup_mul_sqrt_hs hM₂.hasContinuousSupMoment_state
      hM₂.integrable_integral_hilbertSchmidtNorm_sq
    exact (h1.add h2).congr (Eventually.of_forall fun ω ↦ by dsimp only [S, Pi.add_apply]; ring)
  have hSA_tail_int : Integrable (fun ω ↦ S ω * Real.sqrt (A_tail ω)) P := by
    have hsm : AEStronglyMeasurable (fun ω ↦ S ω * Real.sqrt (A_tail ω)) P :=
      hS_lp.aestronglyMeasurable.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable hAt_int.aestronglyMeasurable)
    refine hSA_full_int.mono' hsm ?_
    filter_upwards [hM₁.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω
    have hint_t : IntegrableOn (fun s : ℝ ↦
        if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
        else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
      hΦω.mono' (stronglyMeasurable_eval_of_progressive htail_prog ω)
        (Eventually.of_forall fun s ↦ by split_ifs <;> simp [sq_nonneg])
    have hle : A_tail ω ≤ A_full ω :=
      setIntegral_mono_on hint_t hΦω measurableSet_Icc fun s _ ↦ by
        split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    rw [Real.norm_of_nonneg (mul_nonneg (hS_nn ω) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (hS_nn ω)
  have hsqrtD_int : Integrable (fun ω ↦ Real.sqrt (D ω)) P :=
    integrable_sqrt_of_integrable hD_int hD_nn
  let tailTerm : ℕ → Ω → ℝ := fun n ω ↦
    if (n : ℝ) < S ω then S ω * Real.sqrt (A_full ω) else 0
  have htail_int (n : ℕ) : Integrable (tailTerm n) P := by
    have hmeas_S : Measurable S :=
      (measurable_sSup_norm_image_Iic (T := T)
        (fun t ht ↦ (hM₁.hasContinuousSupMoment_state.stronglyAdapted ht).mono (ℱ.le t))
        (fun ω ↦ hM₁.hasContinuousSupMoment_state.continuousOn_path ω)).add
      (measurable_sSup_norm_image_Iic (T := T)
        (fun t ht ↦ (hM₂.hasContinuousSupMoment_state.stronglyAdapted ht).mono (ℱ.le t))
        (fun ω ↦ hM₂.hasContinuousSupMoment_state.continuousOn_path ω))
    refine hSA_full_int.mono' (hSA_full_int.aestronglyMeasurable.indicator
      (measurableSet_lt (measurable_const (a := (n : ℝ))) hmeas_S) |>.congr
        (Eventually.of_forall fun ω ↦ by simp only [tailTerm, Set.indicator, Set.mem_ofPred_eq]))
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [tailTerm]; split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg (hS_nn ω) (Real.sqrt_nonneg _))]
    · simp [mul_nonneg (hS_nn ω) (Real.sqrt_nonneg _)]
  have hMn_sub_bd (n : ℕ) :
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₁ n t ω - Mn₂ n t ω|) '' Iic T) ∂P ≤
        9 * R * (∫ ω, Real.sqrt (D ω) ∂P) +
        9 * (∫ ω, S ω * Real.sqrt (A_tail ω) ∂P) +
        9 * (∫ ω, tailTerm n ω ∂P) := by
    have hsub_wiener := (hMn₁ n).wSub hβ (hMn₂ n)
    have hbdg := hsub_wiener.integral_sSup_norm_le_bdg hβ
    have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖Mn₁ n t ω - Mn₂ n t ω‖) '' Iic T)) =
        fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |Mn₁ n t ω - Mn₂ n t ω|) '' Iic T) := by
      funext ω; simp [Real.norm_eq_abs]
    rw [heq] at hbdg
    have hrhs_int : Integrable (fun ω ↦ R * Real.sqrt (D ω) +
        S ω * Real.sqrt (A_tail ω) + tailTerm n ω) P :=
      ((hsqrtD_int.const_mul R).fun_add hSA_tail_int).fun_add (htail_int n)
    have hmono : ∫ ω, Real.sqrt (∫ s in Icc (0 : ℝ) T,
        ((innerSL ℝ (clampBall (n : ℝ) (X₁ s.toNNReal ω))).comp (Φ s.toNNReal ω) -
          (innerSL ℝ (clampBall (n : ℝ) (X₂ s.toNNReal ω))).comp (Φ s.toNNReal ω)
          ).hilbertSchmidtNorm ^ 2) ∂P ≤
        ∫ ω, (R * Real.sqrt (D ω) + S ω * Real.sqrt (A_tail ω) + tailTerm n ω) ∂P := by
      refine integral_mono_ae
        (integrable_sqrt_of_integrable hsub_wiener.integrable_integral_hilbertSchmidtNorm_sq
          fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) hrhs_int ?_
      filter_upwards [hM₁.ae_integrableOn_hilbertSchmidtNorm_sq,
        hsub_wiener.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hΦω hsubω
      have hcomp_eq : ∀ s : ℝ,
          (innerSL ℝ (clampBall (n : ℝ) (X₁ s.toNNReal ω))).comp (Φ s.toNNReal ω) -
            (innerSL ℝ (clampBall (n : ℝ) (X₂ s.toNNReal ω))).comp (Φ s.toNNReal ω) =
          (innerSL ℝ (clampBall (n : ℝ) (X₁ s.toNNReal ω) -
            clampBall (n : ℝ) (X₂ s.toNNReal ω))).comp (Φ s.toNNReal ω) := fun s ↦ by
        ext u; simp
      by_cases hSn : S ω ≤ (n : ℝ)
      · have hle_pt : ∀ s ∈ Icc (0 : ℝ) T,
            ((innerSL ℝ (clampBall (n : ℝ) (X₁ s.toNNReal ω))).comp (Φ s.toNNReal ω) -
              (innerSL ℝ (clampBall (n : ℝ) (X₂ s.toNNReal ω))).comp (Φ s.toNNReal ω)
              ).hilbertSchmidtNorm ^ 2 ≤
              R ^ 2 * ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ^ 2 +
              S ω ^ 2 * (if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
                else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
          intro s hs
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
          have h1s := norm_le_sSup_image_Iic hsT
            (hM₁.hasContinuousSupMoment_state.continuousOn_path ω)
          have h2s := norm_le_sSup_image_Iic hsT
            (hM₂.hasContinuousSupMoment_state.continuousOn_path ω)
          have hc1 : clampBall (n : ℝ) (X₁ s.toNNReal ω) = X₁ s.toNNReal ω := by
            have hle1 : ‖X₁ s.toNNReal ω‖ ≤ (n : ℝ) := by linarith [hS₂_nn ω]
            rw [clampBall_def]; simp only [hle1, ↓reduceIte]
          have hc2 : clampBall (n : ℝ) (X₂ s.toNNReal ω) = X₂ s.toNNReal ω := by
            have hle2 : ‖X₂ s.toNNReal ω‖ ≤ (n : ℝ) := by linarith [hS₁_nn ω]
            rw [clampBall_def]; simp only [hle2, ↓reduceIte]
          rw [hcomp_eq s, hc1, hc2]
          have hhs := hilbertSchmidtNorm_comp_left_le (hM₁.isHilbertSchmidt_diffusion hsT ω)
            (innerSL ℝ (X₁ s.toNNReal ω - X₂ s.toNNReal ω))
          rw [norm_innerSL_eq'] at hhs
          have hsq := pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hhs 2
          rw [mul_pow] at hsq
          by_cases hΦR : (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R
          · simp only [hΦR, ↓reduceIte, mul_zero, add_zero]
            have hΦ2 : (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 ≤ R ^ 2 :=
              pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) hΦR 2
            nlinarith [sq_nonneg ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖]
          · simp only [hΦR, ↓reduceIte]
            have htri2 : ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ^ 2 ≤ S ω ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add h1s h2s)) 2
            nlinarith [sq_nonneg (Φ s.toNNReal ω).hilbertSchmidtNorm,
              sq_nonneg (R * ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖)]
        have hD_ion : IntegrableOn (fun s : ℝ ↦ ‖X₁ s.toNNReal ω - X₂ s.toNNReal ω‖ ^ 2)
            (Icc (0 : ℝ) T) :=
          ((((hM₁.hasContinuousSupMoment_state.continuousOn_path ω).sub
            (hM₂.hasContinuousSupMoment_state.continuousOn_path ω)).comp
            continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
              Real.toNNReal_le_iff_le_coe.mpr hs.2).norm.pow 2).integrableOn_Icc
        have hAt_ion : IntegrableOn (fun s : ℝ ↦
            if (Φ s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
            else (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
          hΦω.mono' (stronglyMeasurable_eval_of_progressive htail_prog ω)
            (Eventually.of_forall fun s ↦ by split_ifs <;> simp [sq_nonneg])
        have hint_le : ∫ s in Icc (0 : ℝ) T,
            ((innerSL ℝ (clampBall (n : ℝ) (X₁ s.toNNReal ω))).comp (Φ s.toNNReal ω) -
              (innerSL ℝ (clampBall (n : ℝ) (X₂ s.toNNReal ω))).comp (Φ s.toNNReal ω)
              ).hilbertSchmidtNorm ^ 2 ≤ R ^ 2 * D ω + S ω ^ 2 * A_tail ω := by
          have hadd := integral_add (hD_ion.const_mul (R ^ 2)) (hAt_ion.const_mul (S ω ^ 2))
          rw [integral_const_mul, integral_const_mul] at hadd
          rw [← hadd]
          exact setIntegral_mono_on hsubω
            ((hD_ion.const_mul (R ^ 2)).fun_add (hAt_ion.const_mul (S ω ^ 2)))
            measurableSet_Icc hle_pt
        have hsqrt_le : Real.sqrt (R ^ 2 * D ω + S ω ^ 2 * A_tail ω) ≤
            R * Real.sqrt (D ω) + S ω * Real.sqrt (A_tail ω) := by
          rw [Real.sqrt_le_left (add_nonneg (mul_nonneg hR (Real.sqrt_nonneg _))
            (mul_nonneg (hS_nn ω) (Real.sqrt_nonneg _)))]
          have h1 : (R * Real.sqrt (D ω) + S ω * Real.sqrt (A_tail ω)) ^ 2 =
              R ^ 2 * D ω + S ω ^ 2 * A_tail ω +
              2 * (R * Real.sqrt (D ω)) * (S ω * Real.sqrt (A_tail ω)) := by
            nlinarith [Real.sq_sqrt (hD_nn ω), Real.sq_sqrt (hAt_nn ω)]
          have h2 : 0 ≤ 2 * (R * Real.sqrt (D ω)) * (S ω * Real.sqrt (A_tail ω)) :=
            mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hR (Real.sqrt_nonneg _)))
              (mul_nonneg (hS_nn ω) (Real.sqrt_nonneg _))
          linarith
        have htail_nn : 0 ≤ tailTerm n ω := by
          dsimp only [tailTerm]; split_ifs <;>
            [exact mul_nonneg (hS_nn ω) (Real.sqrt_nonneg _); exact le_rfl]
        exact (Real.sqrt_le_sqrt hint_le).trans (by linarith)
      · have hgt : (n : ℝ) < S ω := lt_of_not_ge hSn
        have hle_pt : ∀ s ∈ Icc (0 : ℝ) T,
            ((innerSL ℝ (clampBall (n : ℝ) (X₁ s.toNNReal ω))).comp (Φ s.toNNReal ω) -
              (innerSL ℝ (clampBall (n : ℝ) (X₂ s.toNNReal ω))).comp (Φ s.toNNReal ω)
              ).hilbertSchmidtNorm ^ 2 ≤
              S ω ^ 2 * (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
          intro s hs
          have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
          rw [hcomp_eq s]
          have hhs := hilbertSchmidtNorm_comp_left_le (hM₁.isHilbertSchmidt_diffusion hsT ω)
            (innerSL ℝ (clampBall (n : ℝ) (X₁ s.toNNReal ω) -
              clampBall (n : ℝ) (X₂ s.toNNReal ω)))
          rw [norm_innerSL_eq'] at hhs
          have hc1 : ‖clampBall (n : ℝ) (X₁ s.toNNReal ω)‖ ≤ S₁ ω :=
            (norm_clampBall_le_self' (Nat.cast_nonneg n) _).trans
              (norm_le_sSup_image_Iic hsT (hM₁.hasContinuousSupMoment_state.continuousOn_path ω))
          have hc2 : ‖clampBall (n : ℝ) (X₂ s.toNNReal ω)‖ ≤ S₂ ω :=
            (norm_clampBall_le_self' (Nat.cast_nonneg n) _).trans
              (norm_le_sSup_image_Iic hsT (hM₂.hasContinuousSupMoment_state.continuousOn_path ω))
          have htri : ‖clampBall (n : ℝ) (X₁ s.toNNReal ω) -
              clampBall (n : ℝ) (X₂ s.toNNReal ω)‖ ≤ S ω :=
            (norm_sub_le _ _).trans (add_le_add hc1 hc2)
          have h2 := hhs.trans (mul_le_mul_of_nonneg_right htri
            (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
          simpa [mul_pow] using
            pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) h2 2
        have hint_le : ∫ s in Icc (0 : ℝ) T,
            ((innerSL ℝ (clampBall (n : ℝ) (X₁ s.toNNReal ω))).comp (Φ s.toNNReal ω) -
              (innerSL ℝ (clampBall (n : ℝ) (X₂ s.toNNReal ω))).comp (Φ s.toNNReal ω)
              ).hilbertSchmidtNorm ^ 2 ≤ S ω ^ 2 * A_full ω := by
          rw [← integral_const_mul]
          exact setIntegral_mono_on hsubω (hΦω.const_mul _) measurableSet_Icc hle_pt
        have hsqrt_le : Real.sqrt (S ω ^ 2 * A_full ω) = S ω * Real.sqrt (A_full ω) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hS_nn ω)]
        have htail_eq : tailTerm n ω = S ω * Real.sqrt (A_full ω) := by
          dsimp only [tailTerm]; simp only [hgt, ↓reduceIte]
        have h1_nn : 0 ≤ R * Real.sqrt (D ω) := mul_nonneg hR (Real.sqrt_nonneg _)
        have h2_nn : 0 ≤ S ω * Real.sqrt (A_tail ω) := mul_nonneg (hS_nn ω) (Real.sqrt_nonneg _)
        calc Real.sqrt _ ≤ Real.sqrt (S ω ^ 2 * A_full ω) := Real.sqrt_le_sqrt hint_le
          _ = tailTerm n ω := by rw [hsqrt_le, htail_eq]
          _ ≤ R * Real.sqrt (D ω) + S ω * Real.sqrt (A_tail ω) + tailTerm n ω := by linarith
    have hrhs_eq : 9 * ∫ ω, (R * Real.sqrt (D ω) + S ω * Real.sqrt (A_tail ω) +
        tailTerm n ω) ∂P =
        9 * R * (∫ ω, Real.sqrt (D ω) ∂P) + 9 * (∫ ω, S ω * Real.sqrt (A_tail ω) ∂P) +
        9 * (∫ ω, tailTerm n ω ∂P) := by
      rw [integral_add ((hsqrtD_int.const_mul R).fun_add hSA_tail_int) (htail_int n),
        integral_add (hsqrtD_int.const_mul R) hSA_tail_int, integral_const_mul]
      ring
    linarith [hbdg.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))]
  have hM_sub_le (n : ℕ) :
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |M₁ t ω - M₂ t ω|) '' Iic T) ∂P ≤
        9 * R * (∫ ω, Real.sqrt (D ω) ∂P) +
        9 * (∫ ω, S ω * Real.sqrt (A_tail ω) ∂P) +
        9 * (∫ ω, tailTerm n ω ∂P) +
        (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₁ n t ω - M₁ t ω|) '' Iic T) ∂P) +
        (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₂ n t ω - M₂ t ω|) '' Iic T) ∂P) := by
    have hM1_int := hM₁.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl
    have hM2_int := hM₂.hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl
    have hMn1_int :=
      ((hMn₁ n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
    have hMn2_int :=
      ((hMn₂ n).hasContinuousSupMoment.memLp_sSup_norm.mono_exponent one_le_two).integrable le_rfl
    have hi12 := integrable_sSup_abs_sub
      (fun t ht ↦ hM₁.hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ hM₁.hasContinuousSupMoment.continuousOn_path ω) hM1_int
      (fun t ht ↦ hM₂.hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ hM₂.hasContinuousSupMoment.continuousOn_path ω) hM2_int
    have hin12 := integrable_sSup_abs_sub
      (fun t ht ↦ (hMn₁ n).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hMn₁ n).hasContinuousSupMoment.continuousOn_path ω) hMn1_int
      (fun t ht ↦ (hMn₂ n).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hMn₂ n).hasContinuousSupMoment.continuousOn_path ω) hMn2_int
    have hin1 := integrable_sSup_abs_sub
      (fun t ht ↦ (hMn₁ n).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hMn₁ n).hasContinuousSupMoment.continuousOn_path ω) hMn1_int
      (fun t ht ↦ hM₁.hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ hM₁.hasContinuousSupMoment.continuousOn_path ω) hM1_int
    have hin2 := integrable_sSup_abs_sub
      (fun t ht ↦ (hMn₂ n).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hMn₂ n).hasContinuousSupMoment.continuousOn_path ω) hMn2_int
      (fun t ht ↦ hM₂.hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ hM₂.hasContinuousSupMoment.continuousOn_path ω) hM2_int
    have htri_int : ∫ ω, sSup ((fun t : ℝ≥0 ↦ |M₁ t ω - M₂ t ω|) '' Iic T) ∂P ≤
        (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₁ n t ω - Mn₂ n t ω|) '' Iic T) ∂P) +
        (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₁ n t ω - M₁ t ω|) '' Iic T) ∂P) +
        (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₂ n t ω - M₂ t ω|) '' Iic T) ∂P) := by
      rw [← integral_add hin12 hin1, ← integral_add (hin12.fun_add hin1) hin2]
      refine integral_mono hi12 ((hin12.fun_add hin1).fun_add hin2) fun ω ↦ ?_
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1' := abs_le_sSup_image_Iic ht
        (((hMn₁ n).hasContinuousSupMoment.continuousOn_path ω).sub
          ((hMn₂ n).hasContinuousSupMoment.continuousOn_path ω))
      have h2' := abs_le_sSup_image_Iic ht
        (((hMn₁ n).hasContinuousSupMoment.continuousOn_path ω).sub
          (hM₁.hasContinuousSupMoment.continuousOn_path ω))
      have h3' := abs_le_sSup_image_Iic ht
        (((hMn₂ n).hasContinuousSupMoment.continuousOn_path ω).sub
          (hM₂.hasContinuousSupMoment.continuousOn_path ω))
      dsimp only [Pi.sub_apply] at h1' h2' h3'
      have htri : |M₁ t ω - M₂ t ω| ≤
          |Mn₁ n t ω - Mn₂ n t ω| + |Mn₁ n t ω - M₁ t ω| + |Mn₂ n t ω - M₂ t ω| := by
        have hdecomp : M₁ t ω - M₂ t ω =
            (Mn₁ n t ω - Mn₂ n t ω) + (M₁ t ω - Mn₁ n t ω) + (Mn₂ n t ω - M₂ t ω) := by ring
        rw [hdecomp]
        have h1 := abs_add_le ((Mn₁ n t ω - Mn₂ n t ω) + (M₁ t ω - Mn₁ n t ω))
          (Mn₂ n t ω - M₂ t ω)
        have h2 := abs_add_le (Mn₁ n t ω - Mn₂ n t ω) (M₁ t ω - Mn₁ n t ω)
        rw [abs_sub_comm (M₁ t ω) (Mn₁ n t ω)] at h2
        linarith
      linarith
    linarith [hMn_sub_bd n]
  have htail_lim : Tendsto (fun n : ℕ ↦ ∫ ω, tailTerm n ω ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ : Ω ↦ (0 : ℝ)) (fun ω ↦ S ω * Real.sqrt (A_full ω))
      (fun n ↦ (htail_int n).aestronglyMeasurable) hSA_full_int
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        dsimp only [tailTerm]; split_ifs
        · rw [Real.norm_of_nonneg (mul_nonneg (hS_nn ω) (Real.sqrt_nonneg _))]
        · simp [mul_nonneg (hS_nn ω) (Real.sqrt_nonneg _)])
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_ge (S ω)
        filter_upwards [Ici_mem_atTop N] with n hn
        dsimp only [tailTerm]
        have hnot : ¬ (n : ℝ) < S ω := not_lt.mpr (hN.trans (Nat.cast_le.mpr hn))
        simp only [hnot, ↓reduceIte]))
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      9 * R * (∫ ω, Real.sqrt (D ω) ∂P) + 9 * (∫ ω, S ω * Real.sqrt (A_tail ω) ∂P) +
      9 * (∫ ω, tailTerm n ω ∂P) +
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₁ n t ω - M₁ t ω|) '' Iic T) ∂P) +
      (∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mn₂ n t ω - M₂ t ω|) '' Iic T) ∂P)) atTop
      (𝓝 (9 * R * (∫ ω, Real.sqrt (D ω) ∂P) + 9 * (∫ ω, S ω * Real.sqrt (A_tail ω) ∂P))) := by
    simpa using (((tendsto_const_nhds.add (htail_lim.const_mul 9)).add hlim₁).add hlim₂)
  have hstep := ge_of_tendsto' hlim_rhs hM_sub_le
  have hcs1 := mul_le_mul_of_nonneg_left (integral_sqrt_le_sqrt_integral hD_nn hD_int)
    (by positivity : 0 ≤ 9 * R)
  have hcs2 := mul_le_mul_of_nonneg_left
    (integral_mul_sqrt_le_sqrt_mul_sqrt hAt_nn hS2_int hAt_int hSA_tail_int)
    (by norm_num : (0 : ℝ) ≤ 9)
  linarith

end SplitBDG

/-! ### Step D: Cauchy convergence of `M_λ` and diagonal subsequence extraction -/

section StepD

private lemma integrableOn_smoothState_sub_sq_of_stepA {Ω V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ≥0} {ι : V →L[ℝ] H} {X₀ : Ω → H} {u : ℝ≥0 → Ω → V}
    {η : ℝ≥0 → Ω → StrongDual ℝ V} {I : ℝ≥0 → Ω → H} {ω : Ω} {r : ℝ} (hr : 0 < r)
    (hu_int1 : IntegrableOn (fun s : ℝ ↦ u s.toNNReal ω) (Icc (0 : ℝ) T))
    (hη_int1 : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) T))
    (hX_cont : ContinuousOn (fun t ↦ smoothState ι X₀ u I r t ω) (Iic T))
    (hb_int : IntegrableOn (fun s : ℝ ↦ smoothDrift ι X₀ u I r s.toNNReal ω) (Icc (0 : ℝ) T))
    (hpair : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      ⟪smoothDrift ι X₀ u I r s.toNNReal ω, smoothState ι X₀ u I r s.toNNReal ω⟫_ℝ =
        smoothDual η r s.toNNReal ω (u s.toNNReal ω) -
          r⁻¹ * ‖smoothDrift ι X₀ u I r s.toNNReal ω‖ ^ 2) :
    IntegrableOn (fun s : ℝ ↦ smoothDual η r s.toNNReal ω (u s.toNNReal ω)) (Icc (0 : ℝ) T) ∧
    IntegrableOn (fun s : ℝ ↦ r⁻¹ * ‖smoothDrift ι X₀ u I r s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) ∧
    IntegrableOn (fun s : ℝ ↦ ‖smoothState ι X₀ u I r s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2)
      (Icc (0 : ℝ) T) := by
  have hηr_cont : ContinuousOn (fun s : ℝ ↦ smoothDual η r s.toNNReal ω) (Icc (0 : ℝ) T) := by
    have h1 := continuousOn_expSmooth (lam := r) (T := T) hη_int1
    refine h1.congr fun s hs ↦ ?_
    rw [smoothDual_def, Real.coe_toNNReal s hs.1]
  have hηu_int : IntegrableOn (fun s : ℝ ↦ smoothDual η r s.toNNReal ω (u s.toNNReal ω))
      (Icc (0 : ℝ) T) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hηr_cont
    refine (hu_int1.norm.const_mul M).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hηr_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc).prodMk
          hu_int1.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM s hs) (norm_nonneg _))
  have hbX_int : IntegrableOn (fun s : ℝ ↦
      ⟪smoothDrift ι X₀ u I r s.toNNReal ω, smoothState ι X₀ u I r s.toNNReal ω⟫_ℝ)
      (Icc (0 : ℝ) T) :=
    integrableOn_inner_of_continuousOn_sde (b := fun s ↦ smoothDrift ι X₀ u I r s ω)
      hb_int hX_cont
  have hdiss_int : IntegrableOn (fun s : ℝ ↦ r⁻¹ * ‖smoothDrift ι X₀ u I r s.toNNReal ω‖ ^ 2)
      (Icc (0 : ℝ) T) :=
    (hηu_int.fun_sub hbX_int).congr (hpair.mono fun s hs ↦ by dsimp only; linarith)
  have herr_int : IntegrableOn (fun s : ℝ ↦
      ‖smoothState ι X₀ u I r s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T) :=
    (hdiss_int.const_mul r⁻¹).congr (Eventually.of_forall fun s ↦ by
      dsimp only
      rw [smoothDrift_def, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, norm_sub_rev]
      field_simp [hr.ne'])
  exact ⟨hηu_int, hdiss_int, herr_int⟩

/-- **Step D**: extracts a strictly increasing sequence `lam k ≥ k + 1` together with smoothed
martingales `M_seq k` and a continuous pathwise limit `M_lim` such that on a full-measure event:
1. `M_seq k → M_lim` uniformly on `[0, T]`,
2. `‖X_{lam k} t‖^2 → Φ t` uniformly on `[0, T]` (with `Φ` the variational Itô RHS),
3. `⟪X_{lam k} t, ι v⟫ → ⟪X₀, ι v⟫ + ∫_0^t η(v) + ⟪I t, ι v⟫` for all `t ≤ T` and `v : V`,
4. `X_{lam k} s → ι(u s)` strongly for Lebesgue-a.e. `s ∈ [0, T]`, and
5. `E[∫_0^T ‖X_{lam k} - ι ∘ u‖^2] < (1 / 2) ^ k` and `E[sup ‖X_{lam k}‖^2] ≤ C_unif`. -/
theorem smoothState_cauchy_subseq {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U}
    {T : ℝ≥0} {ι : V →L[ℝ] H} (hι_dense : DenseRange ι) {p : ℝ} (hp : 1 < p)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {u : ℝ≥0 → Ω → V} (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hu_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P)
    {η : ℝ≥0 → Ω → StrongDual ℝ V} (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T))
    (hη_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P)
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Z I)
    (hweak_all : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T), ∀ v : V,
      ⟪ι (u s.toNNReal ω), ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
        (∫ r in Icc (0 : ℝ) s, η r.toNNReal ω v) + ⟪I s.toNNReal ω, ι v⟫_ℝ) :
    ∃ (lam : ℕ → ℝ) (M_seq : ℕ → ℝ≥0 → Ω → ℝ) (M_lim : ℝ≥0 → Ω → ℝ) (C_unif : ℝ),
      StrictMono lam ∧ (∀ k : ℕ, (k : ℝ) + 1 ≤ lam k) ∧ 0 ≤ C_unif ∧
      (∀ k, HasContinuousSupMoment ℱ P T 2 (smoothState ι X₀ u I (lam k))) ∧
      (∀ k, ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I (lam k) t ω‖) '' Iic T)) ^ 2 ∂P ≤
        C_unif) ∧
      (∀ k, IsCylindricalInnerIntegral ℱ P β e T (smoothState ι X₀ u I (lam k)) Z (M_seq k)) ∧
      (∀ k, ∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) ∂P <
          (1 / 2 : ℝ) ^ k) ∧
      (∀ᵐ ω ∂P,
        ContinuousOn (fun t : ℝ≥0 ↦ M_lim t ω) (Iic T) ∧
        Tendsto (fun k ↦ sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M_lim t ω|) '' Iic T))
          atTop (𝓝 0) ∧
        IntegrableOn (fun s : ℝ ↦ (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) ∧
        IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω (u s.toNNReal ω)) (Icc (0 : ℝ) T) ∧
        (∃ C : ℝ, ∀ k, ∀ t ≤ T, ‖smoothState ι X₀ u I (lam k) t ω‖ ≤ C) ∧
        (∀ t ≤ T, ∀ v : V,
          Tendsto (fun k ↦ ⟪smoothState ι X₀ u I (lam k) t ω, ι v⟫_ℝ) atTop
            (𝓝 (⟪X₀ ω, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) +
              ⟪I t ω, ι v⟫_ℝ))) ∧
        (∀ t ≤ T,
          Tendsto (fun k ↦ ‖smoothState ι X₀ u I (lam k) t ω‖ ^ 2) atTop
            (𝓝 (‖X₀ ω‖ ^ 2 +
              2 * (∫ s in Icc (0 : ℝ) t, η s.toNNReal ω (u s.toNNReal ω)) +
              2 * M_lim t ω +
              ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2))) ∧
        (∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
          Tendsto (fun k ↦ smoothState ι X₀ u I (lam k) s.toNNReal ω) atTop
            (𝓝 (ι (u s.toNNReal ω))))) := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let q : ℝ := p / (p - 1)
  obtain ⟨hp_pos, hq, hq_pos, hconj⟩ := holderConj_div_sub_one hp
  have hu_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ u s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hp (stronglyMeasurable_eval_of_progressive hu_prog ω)
      (hu_all ω)
  have hη_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hq (stronglyMeasurable_eval_of_progressive hη_prog ω)
      (hη_all ω)
  let C_unif : ℝ :=
    2 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) +
    4 * ((1 / p) * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P) +
      (1 / q) * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) ∂P)) +
    326 * (∫ ω, (∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P)
  have hC_nn : 0 ≤ C_unif := by
    have h1 : 0 ≤ ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) ∂P :=
      integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    have h3 : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) ∂P :=
      integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _
    have h4 : 0 ≤ ∫ ω, (∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P :=
      integral_nonneg fun _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
    dsimp only [C_unif]
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1 / p) h2,
      mul_nonneg (by positivity : 0 ≤ 1 / q) h3]
  have hA := smoothState_stepA hp hX₀_meas hu_prog hu_all hη_prog hη_all hI hweak_all
  have hB := fun {r : ℝ} (hr : 0 < r) ↦
    smoothState_stepB hβ hp hX₀_meas hX₀_lp hu_prog hu_all hu_int hη_prog hη_all hη_int
      hI hweak_all hr
  have hM_fam : ∀ r : ℝ, 0 < r →
      ∃ M : ℝ≥0 → Ω → ℝ,
        IsCylindricalInnerIntegral ℱ P β e T (smoothState ι X₀ u I r) Z M ∧
        (∀ᵐ ω ∂P, ∀ t ≤ T, ‖smoothState ι X₀ u I r t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
          2 * (∫ s in Icc (0 : ℝ) t, smoothDual η r s.toNNReal ω (u s.toNNReal ω)) -
          2 * (∫ s in Icc (0 : ℝ) t, r⁻¹ * ‖smoothDrift ι X₀ u I r s.toNNReal ω‖ ^ 2) +
          2 * M t ω + ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) :=
    fun r hr ↦ (hB hr).2.2.2
  let Mfam : ℝ → ℝ≥0 → Ω → ℝ := fun r ↦ if hr : 0 < r then (hM_fam r hr).choose else 0
  have hMfam_inner : ∀ {r : ℝ} (hr : 0 < r),
      IsCylindricalInnerIntegral ℱ P β e T (smoothState ι X₀ u I r) Z (Mfam r) := fun hr ↦ by
    dsimp only [Mfam]; simp only [hr, ↓reduceDIte]; exact (hM_fam _ hr).choose_spec.1
  have hMfam_ito : ∀ {r : ℝ} (hr : 0 < r),
      ∀ᵐ ω ∂P, ∀ t ≤ T, ‖smoothState ι X₀ u I r t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
        2 * (∫ s in Icc (0 : ℝ) t, smoothDual η r s.toNNReal ω (u s.toNNReal ω)) -
        2 * (∫ s in Icc (0 : ℝ) t, r⁻¹ * ‖smoothDrift ι X₀ u I r s.toNNReal ω‖ ^ 2) +
        2 * Mfam r t ω + ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
    fun hr ↦ by dsimp only [Mfam]; simp only [hr, ↓reduceDIte]; exact (hM_fam _ hr).choose_spec.2
  have hlim_diss := smoothState_dissipation_tendsto hβ hι_dense hp hX₀_meas hX₀_lp hu_prog hu_all
    hu_int hη_prog hη_all hη_int hI hweak_all
  have hlim_dual := tendsto_integral_abs_smoothDual_sub hp hu_prog hu_all hu_int hη_prog hη_all
    hη_int
  have hlim_tail := tendsto_integral_tail_hs_zero e hI.isStronglyProgressiveOn
    (fun s hs ω ↦ hI.isHilbertSchmidt hs ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
    hI.integrable_integral_hilbertSchmidtNorm_sq
  have hi_err : ∀ {r : ℝ} (hr : 0 < r), Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖smoothState ι X₀ u I r s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) P := fun {r} hr ↦ by
    refine ((hB hr).2.2.1.const_mul r⁻¹).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    rw [smoothDrift_def, norm_smul, Real.norm_of_nonneg hr.le, mul_pow, norm_sub_rev]
    field_simp [hr.ne']
  have hM_cauchy : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 ≤ L ∧ ∀ r₁ r₂ : ℝ, L ≤ r₁ → L ≤ r₂ →
      ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mfam r₁ t ω - Mfam r₂ t ω|) '' Iic T) ∂P < ε := by
    intro ε hε
    let K_s : ℝ := 9 * Real.sqrt (4 * C_unif) + 1
    have hKs_pos : 0 < K_s := by positivity
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim_tail.eventually
      (Iio_mem_nhds (by positivity : 0 < (ε / (2 * K_s)) ^ 2)))
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := by linarith [le_max_right R₀ 1]
    have htail_lt := hR₀ R (le_max_left R₀ 1)
    have hδ_pos : 0 < (ε / (18 * R)) ^ 2 / 4 := by positivity
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hlim_diss.2.eventually (Iio_mem_nhds hδ_pos))
    refine ⟨max L₀ 1, le_max_right L₀ 1, fun r₁ r₂ hr₁ hr₂ ↦ ?_⟩
    have hr₁_pos : 0 < r₁ := by linarith [le_max_right L₀ 1]
    have hr₂_pos : 0 < r₂ := by linarith [le_max_right L₀ 1]
    have hsplit := IsCylindricalInnerIntegral.integral_sSup_abs_sub_le_bdg_split hβ
      (hMfam_inner hr₁_pos) (hMfam_inner hr₂_pos) hR_pos.le
    have hS12_le : ∫ ω, (sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I r₁ t ω‖) '' Iic T) +
        sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I r₂ t ω‖) '' Iic T)) ^ 2 ∂P ≤ 4 * C_unif := by
      have h1i : Integrable (fun ω ↦
          (sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I r₁ t ω‖) '' Iic T)) ^ 2) P :=
        (hB hr₁_pos).1.memLp_sSup_norm.norm.integrable_sq.congr (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg' _)])
      have h2i : Integrable (fun ω ↦
          (sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I r₂ t ω‖) '' Iic T)) ^ 2) P :=
        (hB hr₂_pos).1.memLp_sSup_norm.norm.integrable_sq.congr (Eventually.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_of_nonneg (sSup_norm_image_Iic_nonneg' _)])
      have hsum_i : Integrable (fun ω ↦
          (sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I r₁ t ω‖) '' Iic T) +
          sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I r₂ t ω‖) '' Iic T)) ^ 2) P :=
        ((hB hr₁_pos).1.memLp_sSup_norm.add (hB hr₂_pos).1.memLp_sSup_norm).norm.integrable_sq.congr
          (Eventually.of_forall fun ω ↦ by
            simp only [Pi.add_apply, Real.norm_of_nonneg (add_nonneg
              (sSup_norm_image_Iic_nonneg' _) (sSup_norm_image_Iic_nonneg' _))])
      have hle := integral_mono hsum_i ((h1i.const_mul 2).fun_add (h2i.const_mul 2)) fun ω ↦ by
        nlinarith [sq_nonneg
          (sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I r₁ t ω‖) '' Iic T) -
           sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I r₂ t ω‖) '' Iic T))]
      rw [integral_add (h1i.const_mul 2) (h2i.const_mul 2), integral_const_mul,
        integral_const_mul] at hle
      dsimp only [C_unif, q]
      linarith [(hB hr₁_pos).2.1, (hB hr₂_pos).2.1]
    have hD_le : ∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖smoothState ι X₀ u I r₁ s.toNNReal ω - smoothState ι X₀ u I r₂ s.toNNReal ω‖ ^ 2) ∂P <
        (ε / (18 * R)) ^ 2 := by
      have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦
          ‖smoothState ι X₀ u I r₁ s ω - smoothState ι X₀ u I r₂ s ω‖ ^ 2) := fun t ht ↦
        (continuous_norm.pow 2).comp_stronglyMeasurable
          (((hB hr₁_pos).1.isStronglyProgressiveOn t ht).sub
            ((hB hr₂_pos).1.isStronglyProgressiveOn t ht))
      have hpt_le : ∀ᵐ ω ∂P, (∫ s in Icc (0 : ℝ) T,
          ‖smoothState ι X₀ u I r₁ s.toNNReal ω - smoothState ι X₀ u I r₂ s.toNNReal ω‖ ^ 2) ≤
          2 * (∫ s in Icc (0 : ℝ) T,
            ‖smoothState ι X₀ u I r₁ s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) +
          2 * (∫ s in Icc (0 : ℝ) T,
            ‖smoothState ι X₀ u I r₂ s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) := by
        filter_upwards [hA.2] with ω hω
        have hi1 := (integrableOn_smoothState_sub_sq_of_stepA hr₁_pos (hu_int1 ω) (hη_int1 ω)
          ((hA.1 hr₁_pos).2.1 ω) ((hA.1 hr₁_pos).2.2.2.1 ω)
          ((hω hr₁_pos).2.mono fun _ h ↦ h.2)).2.2
        have hi2 := (integrableOn_smoothState_sub_sq_of_stepA hr₂_pos (hu_int1 ω) (hη_int1 ω)
          ((hA.1 hr₂_pos).2.1 ω) ((hA.1 hr₂_pos).2.2.2.1 ω)
          ((hω hr₂_pos).2.mono fun _ h ↦ h.2)).2.2
        have hcont12 : ContinuousOn (fun s : ℝ ↦
            ‖smoothState ι X₀ u I r₁ s.toNNReal ω - smoothState ι X₀ u I r₂ s.toNNReal ω‖ ^ 2)
            (Icc (0 : ℝ) T) :=
          ((((hB hr₁_pos).1.continuousOn_path ω).sub ((hB hr₂_pos).1.continuousOn_path ω)).comp
            continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
              Real.toNNReal_le_iff_le_coe.mpr hs.2).norm.pow 2
        have hadd := integral_add (hi1.const_mul 2) (hi2.const_mul 2)
        rw [integral_const_mul, integral_const_mul] at hadd
        rw [← hadd]
        refine setIntegral_mono_on hcont12.integrableOn_Icc
          ((hi1.const_mul 2).fun_add (hi2.const_mul 2)) measurableSet_Icc fun s _ ↦ ?_
        have htri : ‖smoothState ι X₀ u I r₁ s.toNNReal ω -
            smoothState ι X₀ u I r₂ s.toNNReal ω‖ ≤
            ‖smoothState ι X₀ u I r₁ s.toNNReal ω - ι (u s.toNNReal ω)‖ +
            ‖smoothState ι X₀ u I r₂ s.toNNReal ω - ι (u s.toNNReal ω)‖ := by
          have hsub : smoothState ι X₀ u I r₁ s.toNNReal ω - smoothState ι X₀ u I r₂ s.toNNReal ω =
              (smoothState ι X₀ u I r₁ s.toNNReal ω - ι (u s.toNNReal ω)) -
              (smoothState ι X₀ u I r₂ s.toNNReal ω - ι (u s.toNNReal ω)) := by abel
          rw [hsub]; exact norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖smoothState ι X₀ u I r₁ s.toNNReal ω - ι (u s.toNNReal ω)‖ -
          ‖smoothState ι X₀ u I r₂ s.toNNReal ω - ι (u s.toNNReal ω)‖)]
      have hD_int' : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          ‖smoothState ι X₀ u I r₁ s.toNNReal ω - smoothState ι X₀ u I r₂ s.toNNReal ω‖ ^ 2) P :=
        (((hi_err hr₁_pos).const_mul 2).fun_add ((hi_err hr₂_pos).const_mul 2)).mono'
          (((hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)).aestronglyMeasurable)
          (hpt_le.mono fun ω hω ↦ by
            rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
            exact hω)
      have hle_int := integral_mono_ae hD_int'
        (((hi_err hr₁_pos).const_mul 2).fun_add ((hi_err hr₂_pos).const_mul 2)) hpt_le
      rw [integral_add ((hi_err hr₁_pos).const_mul 2) ((hi_err hr₂_pos).const_mul 2),
        integral_const_mul, integral_const_mul] at hle_int
      have h1 := hL₀ r₁ ((le_max_left L₀ 1).trans hr₁)
      have h2 := hL₀ r₂ ((le_max_left L₀ 1).trans hr₂)
      linarith
    have hterm1 : 9 * R * Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖smoothState ι X₀ u I r₁ s.toNNReal ω - smoothState ι X₀ u I r₂ s.toNNReal ω‖ ^ 2) ∂P) <
        ε / 2 := by
      have hsq : Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
          ‖smoothState ι X₀ u I r₁ s.toNNReal ω - smoothState ι X₀ u I r₂ s.toNNReal ω‖ ^ 2) ∂P) <
          ε / (18 * R) := by rw [Real.sqrt_lt' (by positivity)]; exact hD_le
      have hmul := mul_lt_mul_of_pos_left hsq (by positivity : 0 < 9 * R)
      have heq : 9 * R * (ε / (18 * R)) = ε / 2 := by field_simp [hR_pos.ne']; ring
      linarith
    have hterm2 : 9 * Real.sqrt (∫ ω, (sSup ((fun t : ℝ≥0 ↦
          ‖smoothState ι X₀ u I r₁ t ω‖) '' Iic T) +
        sSup ((fun t : ℝ≥0 ↦ ‖smoothState ι X₀ u I r₂ t ω‖) '' Iic T)) ^ 2 ∂P) *
        Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
          if (Z s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
          else (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) < ε / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS12_le) (by norm_num : (0 : ℝ) ≤ 9)
      have h2 : Real.sqrt (∫ ω, (∫ s in Icc (0 : ℝ) T,
          if (Z s.toNNReal ω).hilbertSchmidtNorm ≤ R then (0 : ℝ)
          else (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) < ε / (2 * K_s) := by
        rw [Real.sqrt_lt' (by positivity)]; exact htail_lt
      have h3 : 9 * Real.sqrt (4 * C_unif) < K_s := by dsimp only [K_s]; linarith
      have h4 : 9 * Real.sqrt (4 * C_unif) * (ε / (2 * K_s)) < ε / 2 := by
        have hlt := mul_lt_mul_of_pos_right h3 (by positivity : 0 < ε / (2 * K_s))
        have heq : K_s * (ε / (2 * K_s)) = ε / 2 := by field_simp [hKs_pos.ne']
        linarith
      calc 9 * Real.sqrt _ * Real.sqrt _
          ≤ 9 * Real.sqrt (4 * C_unif) * Real.sqrt _ :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ ≤ 9 * Real.sqrt (4 * C_unif) * (ε / (2 * K_s)) :=
            mul_le_mul_of_nonneg_left h2.le (by positivity)
        _ < ε / 2 := h4
    linarith
  have hL_ex : ∀ k : ℕ, ∃ L : ℝ, 1 ≤ L ∧
      (∀ r₁ r₂ : ℝ, L ≤ r₁ → L ≤ r₂ →
        ∫ ω, sSup ((fun t : ℝ≥0 ↦ |Mfam r₁ t ω - Mfam r₂ t ω|) '' Iic T) ∂P < (1 / 2 : ℝ) ^ k) ∧
      (∀ r : ℝ, L ≤ r →
        (∫ ω, (∫ s in Icc (0 : ℝ) T,
          |smoothDual η r s.toNNReal ω (u s.toNNReal ω) - η s.toNNReal ω (u s.toNNReal ω)|) ∂P) <
            (1 / 2 : ℝ) ^ k ∧
        (∫ ω, (∫ s in Icc (0 : ℝ) T,
          r⁻¹ * ‖smoothDrift ι X₀ u I r s.toNNReal ω‖ ^ 2) ∂P) < (1 / 2 : ℝ) ^ k ∧
        (∫ ω, (∫ s in Icc (0 : ℝ) T,
          ‖smoothState ι X₀ u I r s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) ∂P) <
            (1 / 2 : ℝ) ^ k) := by
    intro k
    have hε : 0 < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨L₁, hL₁_ge, hL₁⟩ := hM_cauchy _ hε
    obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp (hlim_dual.eventually (Iio_mem_nhds hε))
    obtain ⟨L₃, hL₃⟩ := eventually_atTop.mp (hlim_diss.1.eventually (Iio_mem_nhds hε))
    obtain ⟨L₄, hL₄⟩ := eventually_atTop.mp (hlim_diss.2.eventually (Iio_mem_nhds hε))
    refine ⟨max (max L₁ L₂) (max L₃ L₄),
      hL₁_ge.trans ((le_max_left L₁ L₂).trans (le_max_left _ _)),
      fun r₁ r₂ hr₁ hr₂ ↦ hL₁ r₁ r₂ (((le_max_left L₁ L₂).trans (le_max_left _ _)).trans hr₁)
        (((le_max_left L₁ L₂).trans (le_max_left _ _)).trans hr₂),
      fun r hr ↦ ⟨hL₂ r (((le_max_right L₁ L₂).trans (le_max_left _ _)).trans hr),
        hL₃ r (((le_max_left L₃ L₄).trans (le_max_right _ _)).trans hr),
        hL₄ r (((le_max_right L₃ L₄).trans (le_max_right _ _)).trans hr)⟩⟩
  let Lseq : ℕ → ℝ := fun k ↦ (hL_ex k).choose
  let lam : ℕ → ℝ := Nat.rec (max (Lseq 0) 1) fun k prev ↦ max (prev + 1) (Lseq (k + 1))
  have hlam_ge_L (k : ℕ) : Lseq k ≤ lam k := by
    cases k with
    | zero => exact le_max_left _ _
    | succ k => exact le_max_right _ _
  have hlam_succ (k : ℕ) : lam k + 1 ≤ lam (k + 1) := le_max_left _ _
  have hlam_strict : StrictMono lam :=
    strictMono_nat_of_lt_succ fun k ↦ by linarith [hlam_succ k]
  have hlam_ge_k (k : ℕ) : (k : ℝ) + 1 ≤ lam k := by
    induction k with
    | zero => change (0 : ℕ) + 1 ≤ max (Lseq 0) 1; norm_num
    | succ k ih => push_cast; linarith [hlam_succ k]
  have hlam_pos (k : ℕ) : 0 < lam k := by linarith [hlam_ge_k k]
  have hlam_top : Tendsto lam atTop atTop :=
    tendsto_atTop_mono hlam_ge_k (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let M_seq : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ Mfam (lam k)
  let M_lim : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun k ↦ M_seq k t ω)
  have hM_diff_int (k : ℕ) :
      Integrable (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ |M_seq (k + 1) t ω - M_seq k t ω|) '' Iic T)) P :=
    integrable_sSup_abs_sub
      (fun t ht ↦ (hMfam_inner (hlam_pos (k + 1))).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hMfam_inner (hlam_pos (k + 1))).hasContinuousSupMoment.continuousOn_path ω)
      ((hMfam_inner (hlam_pos (k + 1))).hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
      (fun t ht ↦ (hMfam_inner (hlam_pos k)).hasContinuousSupMoment.stronglyAdapted ht)
      (fun ω ↦ (hMfam_inner (hlam_pos k)).hasContinuousSupMoment.continuousOn_path ω)
      ((hMfam_inner (hlam_pos k)).hasContinuousSupMoment.memLp_sSup_norm.integrable le_rfl)
  have hdual_int (k : ℕ) : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      |smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω) -
        η s.toNNReal ω (u s.toNNReal ω)|) P := by
    have hη_exp := isStronglyProgressiveOn_expSmooth (lam k) hη_prog hη_int1
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦
        |smoothDual η (lam k) s ω (u s ω) - η s ω (u s ω)|) := fun t ht ↦
      continuous_abs.comp_stronglyMeasurable
        ((isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
          ((hη_exp.1 t ht).prodMk (hu_prog t ht))).sub
          (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
            ((hη_prog t ht).prodMk (hu_prog t ht))))
    have hdom_int : Integrable (fun ω ↦
        (1 / p) * (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) +
        (1 / q) * (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) +
        (1 / p) * (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) +
        (1 / q) * (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q)) P :=
      (((hu_int.const_mul (1 / p)).fun_add (hη_int.const_mul (1 / q))).fun_add
        (hu_int.const_mul (1 / p))).fun_add (hη_int.const_mul (1 / q))
    refine hdom_int.mono'
      (((hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
    have hcontr := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hq.le (hlam_pos k)
      (stronglyMeasurable_eval_of_progressive hη_prog ω) (hη_all ω)
    have hη_r_q : IntegrableOn (fun s : ℝ ↦ ‖smoothDual η (lam k) s.toNNReal ω‖ ^ q)
        (Icc (0 : ℝ) T) :=
      hcontr.1.congr_fun (fun s hs ↦ by rw [smoothDual_def, Real.coe_toNNReal s hs.1])
        measurableSet_Icc
    have hηu_all : IntegrableOn (fun s : ℝ ↦
        |smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω) -
          η s.toNNReal ω (u s.toNNReal ω)|) (Icc (0 : ℝ) T) := by
      have hdom_s : IntegrableOn (fun s : ℝ ↦
          (‖u s.toNNReal ω‖ ^ p / p + ‖smoothDual η (lam k) s.toNNReal ω‖ ^ q / q) +
          (‖u s.toNNReal ω‖ ^ p / p + ‖η s.toNNReal ω‖ ^ q / q)) (Icc (0 : ℝ) T) :=
        (((hu_all ω).div_const p).fun_add (hη_r_q.div_const q)).fun_add
          (((hu_all ω).div_const p).fun_add ((hη_all ω).div_const q))
      refine hdom_s.mono'
        (stronglyMeasurable_eval_of_progressive hprog ω)
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have h1 := (abs_sub _ _).trans (add_le_add
        (ContinuousLinearMap.le_opNorm (smoothDual η (lam k) s.toNNReal ω) (u s.toNNReal ω))
        (ContinuousLinearMap.le_opNorm (η s.toNNReal ω) (u s.toNNReal ω)))
      have hy1 := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
        (norm_nonneg (smoothDual η (lam k) s.toNNReal ω)) hconj
      have hy2 := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
        (norm_nonneg (η s.toNNReal ω)) hconj
      dsimp only [q] at hy1 hy2 ⊢
      linarith
    have hle_s := setIntegral_mono_on hηu_all
      ((((hu_all ω).div_const p).fun_add (hη_r_q.div_const q)).fun_add
        (((hu_all ω).div_const p).fun_add ((hη_all ω).div_const q))) measurableSet_Icc fun s _ ↦ by
      have h1 := (abs_sub _ _).trans (add_le_add
        (ContinuousLinearMap.le_opNorm (smoothDual η (lam k) s.toNNReal ω) (u s.toNNReal ω))
        (ContinuousLinearMap.le_opNorm (η s.toNNReal ω) (u s.toNNReal ω)))
      have hy1 := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
        (norm_nonneg (smoothDual η (lam k) s.toNNReal ω)) hconj
      have hy2 := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
        (norm_nonneg (η s.toNNReal ω)) hconj
      dsimp only [q] at hy1 hy2 ⊢
      linarith
    rw [integral_add (((hu_all ω).div_const p).fun_add (hη_r_q.div_const q))
        (((hu_all ω).div_const p).fun_add ((hη_all ω).div_const q)),
      integral_add ((hu_all ω).div_const p) (hη_r_q.div_const q),
      integral_add ((hu_all ω).div_const p) ((hη_all ω).div_const q)] at hle_s
    simp_rw [integral_div] at hle_s
    have hcontr_eq : ∫ s in Icc (0 : ℝ) T, ‖smoothDual η (lam k) s.toNNReal ω‖ ^ q ≤
        ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q := by
      have hEq : (∫ s in Icc (0 : ℝ) T, ‖smoothDual η (lam k) s.toNNReal ω‖ ^ q) =
          ∫ s in Icc (0 : ℝ) T, ‖expSmooth (lam k) (fun r ↦ η r.toNNReal ω) s‖ ^ q :=
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [smoothDual_def, Real.coe_toNNReal s hs.1]
      rw [hEq]; exact hcontr.2
    have hdiv_le : (1 / q) * (∫ s in Icc (0 : ℝ) T, ‖smoothDual η (lam k) s.toNNReal ω‖ ^ q) ≤
        (1 / q) * (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) :=
      mul_le_mul_of_nonneg_left hcontr_eq (by positivity)
    have h1 : (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) / p =
        (1 / p) * (∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) := by ring
    have h2 : (∫ s in Icc (0 : ℝ) T, ‖smoothDual η (lam k) s.toNNReal ω‖ ^ q) / q =
        (1 / q) * (∫ s in Icc (0 : ℝ) T, ‖smoothDual η (lam k) s.toNNReal ω‖ ^ q) := by ring
    have h3 : (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) / q =
        (1 / q) * (∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ q) := by ring
    rw [h1, h2, h3] at hle_s
    linarith
  have hae_M := ae_summable_of_integral_le_geom
    (fun k _ ↦ sSup_abs_image_Iic_nonneg _) hM_diff_int (fun k ↦ by
      have hlt := (hL_ex k).choose_spec.2.1 (lam (k + 1)) (lam k)
        ((hlam_ge_L k).trans (hlam_strict (Nat.lt_succ_self k)).le) (hlam_ge_L k)
      exact hlt.le)
  have hae_dual := ae_summable_of_integral_le_geom
    (fun k _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _) hdual_int
    (fun k ↦ ((hL_ex k).choose_spec.2.2 (lam k) (hlam_ge_L k)).1.le)
  have hae_diss := ae_summable_of_integral_le_geom
    (fun k _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      mul_nonneg (inv_nonneg.mpr (hlam_pos k).le) (sq_nonneg _))
    (fun k ↦ (hB (hlam_pos k)).2.2.1)
    (fun k ↦ ((hL_ex k).choose_spec.2.2 (lam k) (hlam_ge_L k)).2.1.le)
  have hae_err := ae_summable_of_integral_le_geom
    (fun k _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
    (fun k ↦ hi_err (hlam_pos k))
    (fun k ↦ ((hL_ex k).choose_spec.2.2 (lam k) (hlam_ge_L k)).2.2.le)
  have hae_ito : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t ≤ T,
      ‖smoothState ι X₀ u I (lam k) t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
        2 * (∫ s in Icc (0 : ℝ) t, smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω)) -
        2 * (∫ s in Icc (0 : ℝ) t,
          (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2) +
        2 * M_seq k t ω + ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2 :=
    ae_all_iff.mpr fun k ↦ hMfam_ito (hlam_pos k)
  refine ⟨lam, M_seq, M_lim, C_unif, hlam_strict, hlam_ge_k, hC_nn,
    fun k ↦ (hB (hlam_pos k)).1, fun k ↦ (hB (hlam_pos k)).2.1,
    fun k ↦ hMfam_inner (hlam_pos k),
    fun k ↦ ((hL_ex k).choose_spec.2.2 (lam k) (hlam_ge_L k)).2.2, ?_⟩
  filter_upwards [hae_M, hae_dual, hae_diss, hae_err, hae_ito, hA.2,
    hI.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hMω hdualω hdissω herrω hitoω hAω hZω
  have hηu_ω : IntegrableOn (fun s : ℝ ↦ η s.toNNReal ω (u s.toNNReal ω)) (Icc (0 : ℝ) T) := by
    have hηu_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ η s ω (u s ω)) := fun t ht ↦
      isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        ((hη_prog t ht).prodMk (hu_prog t ht))
    have hdom : IntegrableOn (fun s : ℝ ↦
        ‖u s.toNNReal ω‖ ^ p / p + ‖η s.toNNReal ω‖ ^ q / q) (Icc (0 : ℝ) T) :=
      ((hu_all ω).div_const p).fun_add ((hη_all ω).div_const q)
    refine hdom.mono' (stronglyMeasurable_eval_of_progressive hηu_prog ω)
      (Eventually.of_forall fun s ↦ ?_)
    have h1 := ContinuousLinearMap.le_opNorm (η s.toNNReal ω) (u s.toNNReal ω)
    have hy := Real.young_inequality_of_nonneg (norm_nonneg (u s.toNNReal ω))
      (norm_nonneg (η s.toNNReal ω)) hconj
    rw [mul_comm] at h1
    exact h1.trans hy
  have hM_unif : TendstoUniformlyOn (fun k t ↦ M_seq k t ω) (fun t ↦ M_lim t ω) atTop (Iic T) := by
    have huc : UniformCauchySeqOn (fun k t ↦ M_seq k t ω) atTop (Iic T) := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hMω.hasSum.tendsto_sum_nat (ε / 2)
        (half_pos hε)
      refine ⟨N, fun n hn m hm t ht ↦ ?_⟩
      wlog hnm : n ≤ m generalizing n m
      · rw [dist_comm]; exact this m hm n hn (le_of_not_ge hnm)
      have htele : |M_seq m t ω - M_seq n t ω| ≤
          ∑ k ∈ Finset.Ico n m,
            sSup ((fun r : ℝ≥0 ↦ |M_seq (k + 1) r ω - M_seq k r ω|) '' Iic T) := by
        have hdiff : M_seq m t ω - M_seq n t ω =
            ∑ k ∈ Finset.Ico n m, (M_seq (k + 1) t ω - M_seq k t ω) :=
          (Finset.sum_Ico_eq_sub _ hnm |>.trans (by
            have h1 := Finset.sum_range_sub (fun k ↦ M_seq k t ω) m
            have h2 := Finset.sum_range_sub (fun k ↦ M_seq k t ω) n
            linarith)).symm
        rw [hdiff]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        exact abs_le_sSup_image_Iic ht
          (((hMfam_inner (hlam_pos (k + 1))).hasContinuousSupMoment.continuousOn_path ω).sub
            ((hMfam_inner (hlam_pos k)).hasContinuousSupMoment.continuousOn_path ω))
      have hsum_eq : ∑ k ∈ Finset.Ico n m,
            sSup ((fun r : ℝ≥0 ↦ |M_seq (k + 1) r ω - M_seq k r ω|) '' Iic T) =
          (∑ k ∈ Finset.range m,
            sSup ((fun r : ℝ≥0 ↦ |M_seq (k + 1) r ω - M_seq k r ω|) '' Iic T)) -
          (∑ k ∈ Finset.range n,
            sSup ((fun r : ℝ≥0 ↦ |M_seq (k + 1) r ω - M_seq k r ω|) '' Iic T)) :=
        Finset.sum_Ico_eq_sub _ hnm
      have hdn := hN n hn
      have hdm := hN m hm
      rw [Real.dist_eq] at hdn hdm ⊢
      have hdiff_lt : |M_seq m t ω - M_seq n t ω| < ε := by
        have h1 : (∑ k ∈ Finset.range m,
              sSup ((fun r : ℝ≥0 ↦ |M_seq (k + 1) r ω - M_seq k r ω|) '' Iic T)) -
            (∑ k ∈ Finset.range n,
              sSup ((fun r : ℝ≥0 ↦ |M_seq (k + 1) r ω - M_seq k r ω|) '' Iic T)) < ε := by
          have htri := abs_sub_le
            (∑ k ∈ Finset.range m,
              sSup ((fun r : ℝ≥0 ↦ |M_seq (k + 1) r ω - M_seq k r ω|) '' Iic T))
            (∑' k, sSup ((fun r : ℝ≥0 ↦ |M_seq (k + 1) r ω - M_seq k r ω|) '' Iic T))
            (∑ k ∈ Finset.range n,
              sSup ((fun r : ℝ≥0 ↦ |M_seq (k + 1) r ω - M_seq k r ω|) '' Iic T))
          rw [abs_sub_comm (∑' k, _)] at htri
          linarith [(le_abs_self _).trans htri]
        linarith
      rwa [abs_sub_comm] at hdiff_lt
    refine huc.tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (huc.cauchySeq ht)
    rwa [show M_lim t ω = x from hx.limUnder_eq]
  have hM_lim_cont : ContinuousOn (fun t : ℝ≥0 ↦ M_lim t ω) (Iic T) :=
    hM_unif.continuousOn (Eventually.of_forall fun k ↦
      (hMfam_inner (hlam_pos k)).hasContinuousSupMoment.continuousOn_path ω).frequently
  have hM_sup_lim : Tendsto (fun k ↦ sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M_lim t ω|) '' Iic T))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hM_unif) (ε / 2) (half_pos hε))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sSup_abs_image_Iic_nonneg _)]
    have hle : sSup ((fun t : ℝ≥0 ↦ |M_seq k t ω - M_lim t ω|) '' Iic T) ≤ ε / 2 := by
      refine csSup_le ((nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := hN k hk t ht
      rw [Real.dist_eq, abs_sub_comm] at h1
      exact h1.le
    linarith
  let Φω : ℝ≥0 → ℝ := fun t ↦ ‖X₀ ω‖ ^ 2 +
    2 * (∫ s in Icc (0 : ℝ) t, η s.toNNReal ω (u s.toNNReal ω)) +
    2 * M_lim t ω + ∫ s in Icc (0 : ℝ) t, (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hΦ_cont : ContinuousOn Φω (Iic T) := by
    have h1 : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) t,
        η s.toNNReal ω (u s.toNNReal ω)) (Iic T) := by
      have hInt1 : IntervalIntegrable (fun s : ℝ ↦ η s.toNNReal ω (u s.toNNReal ω))
          volume (0 : ℝ) (T : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)]
        exact hηu_ω
      have hprim := intervalIntegral.continuousOn_primitive_interval' hInt1 left_mem_uIcc
      rw [uIcc_of_le (NNReal.coe_nonneg T)] at hprim
      refine (hprim.comp NNReal.continuous_coe.continuousOn fun t (ht : t ∈ Iic T) ↦
        ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩).congr fun t _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc]
    have h2 : ContinuousOn (fun t : ℝ≥0 ↦ ∫ s in Icc (0 : ℝ) t,
        (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Iic T) := by
      have hInt2 : IntervalIntegrable (fun s : ℝ ↦ (Z s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          volume (0 : ℝ) (T : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (NNReal.coe_nonneg T)]
        exact hZω
      have hprim := intervalIntegral.continuousOn_primitive_interval' hInt2 left_mem_uIcc
      rw [uIcc_of_le (NNReal.coe_nonneg T)] at hprim
      refine (hprim.comp NNReal.continuous_coe.continuousOn fun t (ht : t ∈ Iic T) ↦
        ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩).congr fun t _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc]
    exact ((continuousOn_const.add (h1.const_mul 2)).add (hM_lim_cont.const_mul 2)).add h2
  have hnorm_diff_le (k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
      |‖smoothState ι X₀ u I (lam k) t ω‖ ^ 2 - Φω t| ≤
        2 * (∫ s in Icc (0 : ℝ) T,
          |smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω) -
            η s.toNNReal ω (u s.toNNReal ω)|) +
        2 * (∫ s in Icc (0 : ℝ) T,
          (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2) +
        2 * sSup ((fun r : ℝ≥0 ↦ |M_seq k r ω - M_lim r ω|) '' Iic T) := by
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)
    have hstepA_int := integrableOn_smoothState_sub_sq_of_stepA (hlam_pos k) (hu_int1 ω)
      (hη_int1 ω) ((hA.1 (hlam_pos k)).2.1 ω) ((hA.1 (hlam_pos k)).2.2.2.1 ω)
      ((hAω (hlam_pos k)).2.mono fun _ h ↦ h.2)
    have h1 : |(∫ s in Icc (0 : ℝ) t, smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω)) -
        (∫ s in Icc (0 : ℝ) t, η s.toNNReal ω (u s.toNNReal ω))| ≤
        ∫ s in Icc (0 : ℝ) T, |smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω) -
          η s.toNNReal ω (u s.toNNReal ω)| := by
      rw [← integral_sub (hstepA_int.1.mono_set hsub) (hηu_ω.mono_set hsub)]
      exact (abs_integral_le_integral_abs).trans
        (setIntegral_mono_set (hstepA_int.1.fun_sub hηu_ω).abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub))
    have h2 : |∫ s in Icc (0 : ℝ) t,
          (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2| ≤
        ∫ s in Icc (0 : ℝ) T,
          (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2 := by
      rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        mul_nonneg (inv_nonneg.mpr (hlam_pos k).le) (sq_nonneg _))]
      exact setIntegral_mono_set hstepA_int.2.1
        (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr (hlam_pos k).le) (sq_nonneg _))
        (Eventually.of_forall hsub)
    have h3 : |M_seq k t ω - M_lim t ω| ≤
        sSup ((fun r : ℝ≥0 ↦ |M_seq k r ω - M_lim r ω|) '' Iic T) :=
      abs_le_sSup_image_Iic ht
        (((hMfam_inner (hlam_pos k)).hasContinuousSupMoment.continuousOn_path ω).sub hM_lim_cont)
    have hdiff : ‖smoothState ι X₀ u I (lam k) t ω‖ ^ 2 - Φω t =
        2 * ((∫ s in Icc (0 : ℝ) t, smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω)) -
          (∫ s in Icc (0 : ℝ) t, η s.toNNReal ω (u s.toNNReal ω))) -
        2 * (∫ s in Icc (0 : ℝ) t,
          (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2) +
        2 * (M_seq k t ω - M_lim t ω) := by
      rw [hitoω k t ht]; dsimp only [Φω]; ring
    rw [hdiff]
    have htri1 := abs_add_le
      (2 * ((∫ s in Icc (0 : ℝ) t, smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω)) -
        (∫ s in Icc (0 : ℝ) t, η s.toNNReal ω (u s.toNNReal ω))) -
      2 * (∫ s in Icc (0 : ℝ) t, (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2))
      (2 * (M_seq k t ω - M_lim t ω))
    have htri2 := abs_sub
      (2 * ((∫ s in Icc (0 : ℝ) t, smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω)) -
        (∫ s in Icc (0 : ℝ) t, η s.toNNReal ω (u s.toNNReal ω))))
      (2 * (∫ s in Icc (0 : ℝ) t, (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri1
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri2
    linarith
  have herr_seq_lim : Tendsto (fun k ↦
      2 * (∫ s in Icc (0 : ℝ) T,
        |smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω) -
          η s.toNNReal ω (u s.toNNReal ω)|) +
      2 * (∫ s in Icc (0 : ℝ) T,
        (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2) +
      2 * sSup ((fun r : ℝ≥0 ↦ |M_seq k r ω - M_lim r ω|) '' Iic T)) atTop (𝓝 0) := by
    simpa using ((hdualω.tendsto_atTop_zero.const_mul 2).add
      (hdissω.tendsto_atTop_zero.const_mul 2)).add (hM_sup_lim.const_mul 2)
  have hXk_bdd : ∃ C : ℝ, ∀ k, ∀ t ≤ T, ‖smoothState ι X₀ u I (lam k) t ω‖ ≤ C := by
    have hcomp : IsCompact (Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
    obtain ⟨B₁, hB₁⟩ := hcomp.exists_bound_of_continuousOn hΦ_cont
    let Eseq : ℕ → ℝ := fun k ↦
      2 * (∫ s in Icc (0 : ℝ) T,
        |smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω) -
          η s.toNNReal ω (u s.toNNReal ω)|) +
      2 * (∫ s in Icc (0 : ℝ) T,
        (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2) +
      2 * sSup ((fun r : ℝ≥0 ↦ |M_seq k r ω - M_lim r ω|) '' Iic T)
    have hE_nn (k : ℕ) : 0 ≤ Eseq k := by
      dsimp only [Eseq]
      have h1 : 0 ≤ ∫ s in Icc (0 : ℝ) T,
          |smoothDual η (lam k) s.toNNReal ω (u s.toNNReal ω) -
            η s.toNNReal ω (u s.toNNReal ω)| :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _
      have h2 : 0 ≤ ∫ s in Icc (0 : ℝ) T,
          (lam k)⁻¹ * ‖smoothDrift ι X₀ u I (lam k) s.toNNReal ω‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          mul_nonneg (inv_nonneg.mpr (hlam_pos k).le) (sq_nonneg _)
      have h3 : 0 ≤ sSup ((fun r : ℝ≥0 ↦ |M_seq k r ω - M_lim r ω|) '' Iic T) :=
        sSup_abs_image_Iic_nonneg _
      linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herr_seq_lim 1 zero_lt_one
    let B₂ : ℝ := 1 + ∑ j ∈ Finset.range N, Eseq j
    have hE_le (k : ℕ) : Eseq k ≤ B₂ := by
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, Eseq j := Finset.sum_nonneg fun j _ ↦ hE_nn j
      by_cases hk : k < N
      · have hle := Finset.single_le_sum (fun j _ ↦ hE_nn j) (Finset.mem_range.mpr hk)
        dsimp only [B₂]; linarith
      · have hlt := hN k (le_of_not_gt hk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nn k)] at hlt
        dsimp only [B₂]; linarith
    refine ⟨Real.sqrt (max B₁ 0 + B₂), fun k t ht ↦ ?_⟩
    have h1 := hnorm_diff_le k ht
    have hΦ_abs : |Φω t| ≤ B₁ := by simpa only [Real.norm_eq_abs] using hB₁ t ht
    have hΦ_le : Φω t ≤ max B₁ 0 :=
      (le_abs_self _).trans (hΦ_abs.trans (le_max_left _ _))
    have hsq_le : ‖smoothState ι X₀ u I (lam k) t ω‖ ^ 2 ≤ max B₁ 0 + B₂ := by
      linarith [le_abs_self (‖smoothState ι X₀ u I (lam k) t ω‖ ^ 2 - Φω t), hE_le k]
    exact Real.le_sqrt_of_sq_le hsq_le
  have hXk_ae : ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      Tendsto (fun k ↦ smoothState ι X₀ u I (lam k) s.toNNReal ω) atTop
        (𝓝 (ι (u s.toNNReal ω))) := by
    have hmeas : ∀ k, AEMeasurable (fun s : ℝ ↦
        ENNReal.ofReal (‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2))
        (volume.restrict (Icc (0 : ℝ) T)) := fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((integrableOn_smoothState_sub_sq_of_stepA (hlam_pos k) (hu_int1 ω) (hη_int1 ω)
          ((hA.1 (hlam_pos k)).2.1 ω) ((hA.1 (hlam_pos k)).2.2.2.1 ω)
          ((hAω (hlam_pos k)).2.mono fun _ h ↦ h.2)).2.2.aestronglyMeasurable.aemeasurable)
    have hlint : ∫⁻ s in Icc (0 : ℝ) T,
        ∑' k, ENNReal.ofReal
          (‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) < ⊤ := by
      rw [lintegral_tsum hmeas]
      have hterm : ∀ k, ∫⁻ s in Icc (0 : ℝ) T,
          ENNReal.ofReal
            (‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) =
          ENNReal.ofReal (∫ s in Icc (0 : ℝ) T,
            ‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) := fun k ↦
        (ofReal_integral_eq_lintegral_ofReal
          (integrableOn_smoothState_sub_sq_of_stepA (hlam_pos k) (hu_int1 ω) (hη_int1 ω)
            ((hA.1 (hlam_pos k)).2.1 ω) ((hA.1 (hlam_pos k)).2.2.2.1 ω)
            ((hAω (hlam_pos k)).2.mono fun _ h ↦ h.2)).2.2
          (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) herrω]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlint.ne] with s hs
    have hsum : Summable (fun k ↦
        ‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) := by
      refine summable_of_sum_le (c := (∑' k, ENNReal.ofReal
          (‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2)).toReal)
        (fun _ ↦ sq_nonneg _) fun F ↦ ?_
      have h1 : ENNReal.ofReal (∑ k ∈ F,
          ‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) ≤
          ∑' k, ENNReal.ofReal
            (‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        exact sum_le_tsum F
      exact (ENNReal.ofReal_le_iff_le_toReal hs.ne).mp h1
    have hnorm0 : Tendsto (fun k ↦
        ‖smoothState ι X₀ u I (lam k) s.toNNReal ω - ι (u s.toNNReal ω)‖) atTop (𝓝 0) := by
      have hsq0 := hsum.tendsto_atTop_zero
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto 0).comp hsq0
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  refine ⟨hM_lim_cont, hM_sup_lim, hZω, hηu_ω, hXk_bdd, fun t ht v ↦ ?_, fun t ht ↦ ?_, hXk_ae⟩
  · have hlim_err := tendsto_inv_mul_smoothDual_zero ht (hη_int1 ω) hlam_pos hlam_top v
    have hlim_sub : Tendsto (fun k ↦
        ⟪X₀ ω, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) + ⟪I t ω, ι v⟫_ℝ -
          (lam k)⁻¹ * smoothDual η (lam k) t ω v) atTop
        (𝓝 (⟪X₀ ω, ι v⟫_ℝ + (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) + ⟪I t ω, ι v⟫_ℝ)) := by
      simpa using tendsto_const_nhds.sub hlim_err
    exact hlim_sub.congr fun k ↦ ((hAω (hlam_pos k)).1 t ht v).symm
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs]; exact hnorm_diff_le k ht) herr_seq_lim

end StepD


end ProbabilityTheory
