module

public import PaperLib.Probability.VariationalSPDE.ExpSmooth
public import PaperLib.Probability.VariationalSPDE.GalerkinApriori

/-!
# Stochastic Preparatory Tools for the Variational Itô Formula

Provides the stochastic building blocks for the Krylov–Rozovskii variational Itô formula
(`VariationalIto.lean`) and infinite-dimensional variational SPDE existence
(`VariationalExistence.lean`):

1. `ProbabilityTheory.IsCylindricalInnerIntegral.congr_integrand_ae`: almost-everywhere integrand
   congruence for scalar cylindrical inner integrals.
2. `ProbabilityTheory.exists_stronglyMeasurable_v_approx`: dense `V`-valued bounded measurable
   approximation of `L^2(P; H)` initial data.
3. `ProbabilityTheory.exists_v_step_wiener_approx`: dense `V`-valued continuous adapted
   elementary step Wiener integral approximation in `L^p([0, T] × Ω; V)` and `L^2([0, T] × Ω; HS)`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal InnerProductSpace ProbabilityTheory

namespace ProbabilityTheory

section InnerCongrAe

/-- Almost-everywhere integrand congruence for `ProbabilityTheory.IsCylindricalInnerIntegral`. -/
theorem IsCylindricalInnerIntegral.congr_integrand_ae
    {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ} {e : HilbertBasis κ ℝ U}
    {T : ℝ≥0} {X : ℝ≥0 → Ω → H} {Φ₁ Φ₂ : ℝ≥0 → Ω → (U →L[ℝ] H)} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsCylindricalInnerIntegral ℱ P β e T X Φ₁ M)
    (hΦ₂_prog : IsStronglyProgressiveOn ℱ T Φ₂)
    (hΦ₂_hs : ∀ t ≤ T, ∀ ω, (Φ₂ t ω).IsHilbertSchmidt)
    (hΦ_eq : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Icc (0 : ℝ) T),
      Φ₁ s.toNNReal ω = Φ₂ s.toNNReal ω) :
    IsCylindricalInnerIntegral ℱ P β e T X Φ₂ M := by
  obtain ⟨Mn, hMn, hlim⟩ := hM.exists_approx
  have hΦ₂_ae : ∀ᵐ ω ∂P,
      IntegrableOn (fun s : ℝ ↦ (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) := by
    filter_upwards [hM.ae_integrableOn_hilbertSchmidtNorm_sq, hΦ_eq] with ω hi heq
    exact hi.congr (heq.mono fun s hs ↦ by dsimp only at hs ⊢; rw [hs])
  have hΦ₂_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ₂ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
    hM.integrable_integral_hilbertSchmidtNorm_sq.congr (hΦ_eq.mono fun ω heq ↦
      integral_congr_ae (heq.mono fun s hs ↦ by dsimp only at hs ⊢; rw [hs]))
  refine ⟨hM.hasContinuousSupMoment_state, hΦ₂_prog, hΦ₂_hs, hΦ₂_ae, hΦ₂_int,
    hM.hasContinuousSupMoment, hM.eval_zero, fun _ ht ↦ hM.integral_eq_zero ht, Mn,
    fun n ↦ ?_, hlim⟩
  have hΨ₂_prog : IsStronglyProgressiveOn ℱ T
      (fun s ω ↦ (innerSL ℝ (clampBall (n : ℝ) (X s ω))).comp (Φ₂ s ω)) := fun t ht ↦ by
    have hclamp : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun p : Iic t × Ω ↦ innerSL ℝ (clampBall (n : ℝ) (X p.1 p.2))) :=
      ((innerSL ℝ (E := H)).continuous.comp
        (continuous_clampBall (Nat.cast_nonneg n))).comp_stronglyMeasurable
        (hM.hasContinuousSupMoment_state.isStronglyProgressiveOn t ht)
    exact isBoundedBilinearMap_comp.continuous.comp_stronglyMeasurable
      (hclamp.prodMk (hΦ₂_prog t ht))
  have hΨ₂_hs (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
      ((innerSL ℝ (clampBall (n : ℝ) (X t ω))).comp (Φ₂ t ω)).IsHilbertSchmidt :=
    (hΦ₂_hs t ht ω).comp_left _
  exact (hMn n).congr_integrand_ae hΨ₂_prog hΨ₂_hs (hΦ_eq.mono fun ω heq ↦
    heq.mono fun s hs ↦ by rw [hs])

end InnerCongrAe

/-! ### Dense `V`-valued approximations of initial data and HS Wiener integrals -/

section DenseVApprox

/-- Every `m`-strongly measurable `X₀ ∈ L^2(P; H)` can be approximated in `L^2(P; H)` by `ι ∘ v₀`
for a uniformly bounded `m`-strongly measurable `v₀ : Ω → V`, whenever `V` is separable and
`ι : V →L[ℝ] H` has dense range. -/
theorem exists_stronglyMeasurable_v_approx {Ω V H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    {ι : V →L[ℝ] H} (hι_dense : DenseRange ι)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[m] X₀) (hX₀_lp : MemLp X₀ 2 P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (v₀ : Ω → V) (R : ℝ), 0 ≤ R ∧ StronglyMeasurable[m] v₀ ∧ (∀ ω, ‖v₀ ω‖ ≤ R) ∧
      ∫ ω, ‖X₀ ω - ι (v₀ ω)‖ ^ 2 ∂P < ε := by
  classical
  have _ : Nonempty V := ⟨0⟩
  let d : ℕ → V := TopologicalSpace.denseSeq V
  have hd_dense : DenseRange (fun k ↦ ι (d k)) :=
    hι_dense.comp (TopologicalSpace.denseRange_denseSeq V) ι.continuous
  let δ : ℝ := Real.sqrt (ε / (2 * (P Set.univ).toReal + 2))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ_sq : δ ^ 2 = ε / (2 * (P Set.univ).toReal + 2) := Real.sq_sqrt (by positivity)
  let sel : ℕ → Ω → V := Nat.rec (fun _ ↦ (0 : V))
    (fun M prev ω ↦ if ‖X₀ ω - ι (d M)‖ < δ then d M else prev ω)
  have hsel_sm : ∀ M, StronglyMeasurable[m] (sel M) := by
    intro M
    induction M with
    | zero => exact stronglyMeasurable_const
    | succ M ih =>
      have hset : MeasurableSet[m] {ω : Ω | ‖X₀ ω - ι (d M)‖ < δ} :=
        measurableSet_lt (hX₀_meas.sub stronglyMeasurable_const).norm.measurable measurable_const
      exact stronglyMeasurable_const.ite hset ih
  have hsel_bd : ∀ M, ∃ R : ℝ, 0 ≤ R ∧ ∀ ω : Ω, ‖sel M ω‖ ≤ R := by
    intro M
    induction M with
    | zero => exact ⟨0, le_rfl, fun _ ↦ by simp [sel]⟩
    | succ M ih =>
      obtain ⟨R, hR0, hR⟩ := ih
      refine ⟨max R ‖d M‖, le_trans hR0 (le_max_left _ _), fun ω ↦ ?_⟩
      change ‖if ‖X₀ ω - ι (d M)‖ < δ then d M else sel M ω‖ ≤ max R ‖d M‖
      split_ifs
      · exact le_max_right _ _
      · exact (hR ω).trans (le_max_left _ _)
  have hsel_err_le : ∀ M (ω : Ω), ‖X₀ ω - ι (sel M ω)‖ ≤ max δ ‖X₀ ω‖ := by
    intro M ω
    induction M with
    | zero => simp [sel]
    | succ M ih =>
      change ‖X₀ ω - ι (if ‖X₀ ω - ι (d M)‖ < δ then d M else sel M ω)‖ ≤ max δ ‖X₀ ω‖
      split_ifs with h
      · exact h.le.trans (le_max_left _ _)
      · exact ih
  have hsel_ev : ∀ ω : Ω, ∀ᶠ M in atTop, ‖X₀ ω - ι (sel M ω)‖ ≤ δ := by
    intro ω
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hd_dense (X₀ ω) δ hδ_pos
    rw [dist_eq_norm] at hk
    refine eventually_atTop.mpr ⟨k + 1, fun M hM ↦ ?_⟩
    have hlt : ‖X₀ ω - ι (sel M ω)‖ < δ := by
      induction M, hM using Nat.le_induction with
      | base =>
        change ‖X₀ ω - ι (if ‖X₀ ω - ι (d k)‖ < δ then d k else sel k ω)‖ < δ
        split_ifs with h
        · exact h
        · exfalso; exact h hk
      | succ M _ ih =>
        change ‖X₀ ω - ι (if ‖X₀ ω - ι (d M)‖ < δ then d M else sel M ω)‖ < δ
        split_ifs with h
        · exact h
        · exact ih
    exact hlt.le
  have hdom : Integrable (fun ω ↦ (max δ ‖X₀ ω‖) ^ 2) P := by
    refine ((integrable_const (δ ^ 2)).fun_add hX₀_lp.norm.integrable_sq).mono'
      (((continuous_const.max continuous_norm).pow 2).comp_aestronglyMeasurable
        hX₀_lp.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        rcases le_total δ ‖X₀ ω‖ with h | h
        · rw [max_eq_right h]; linarith [sq_nonneg δ]
        · rw [max_eq_left h]; linarith [sq_nonneg ‖X₀ ω‖])
  have hint_M (M : ℕ) : Integrable (fun ω ↦ ‖X₀ ω - ι (sel M ω)‖ ^ 2) P := by
    refine hdom.mono'
      (((continuous_norm.pow 2).comp_stronglyMeasurable
        (hX₀_meas.sub (ι.continuous.comp_stronglyMeasurable (hsel_sm M)))).mono
          hm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hsel_err_le M ω) 2)
  have hlim_zero : Tendsto (fun M ↦
      ∫ ω, max (‖X₀ ω - ι (sel M ω)‖ ^ 2 - δ ^ 2) 0 ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun M ω ↦ max (‖X₀ ω - ι (sel M ω)‖ ^ 2 - δ ^ 2) 0)
      (f := fun _ ↦ (0 : ℝ))
      (fun ω ↦ (max δ ‖X₀ ω‖) ^ 2)
      (fun M ↦ ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
        (hint_M M).aestronglyMeasurable)
      hdom
      (fun M ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by
          have := pow_le_pow_left₀ (norm_nonneg _) (hsel_err_le M ω) 2
          linarith [sq_nonneg δ]) (sq_nonneg _))
      (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr'
        ((hsel_ev ω).mono fun M hM ↦ by
          symm; exact max_eq_right (by
            have := pow_le_pow_left₀ (norm_nonneg _) hM 2
            linarith)))
    simpa using h
  have hδ_lt : δ ^ 2 * (P Set.univ).toReal < ε / 2 := by
    rw [hδ_sq]
    have hP_nn : 0 ≤ (P Set.univ).toReal := ENNReal.toReal_nonneg
    have hden_pos : 0 < 2 * (P Set.univ).toReal + 2 := by linarith
    have hlt : (P Set.univ).toReal / (2 * (P Set.univ).toReal + 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]; linarith
    calc ε / (2 * (P Set.univ).toReal + 2) * (P Set.univ).toReal
        = ε * ((P Set.univ).toReal / (2 * (P Set.univ).toReal + 2)) := by ring
      _ < ε * (1 / 2) := mul_lt_mul_of_pos_left hlt hε
      _ = ε / 2 := by ring
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hlim_zero.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2)))
  obtain ⟨R, hR0, hR⟩ := hsel_bd M
  refine ⟨sel M, R, hR0, hsel_sm M, hR, ?_⟩
  have hle : ∫ ω, ‖X₀ ω - ι (sel M ω)‖ ^ 2 ∂P ≤
      (∫ ω, max (‖X₀ ω - ι (sel M ω)‖ ^ 2 - δ ^ 2) 0 ∂P) + δ ^ 2 * (P Set.univ).toReal := by
    have hmax_int : Integrable (fun ω ↦ max (‖X₀ ω - ι (sel M ω)‖ ^ 2 - δ ^ 2) 0) P :=
      hdom.mono'
        (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
          (hint_M M).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_max_right _ _)]
          exact max_le (by
            have := pow_le_pow_left₀ (norm_nonneg _) (hsel_err_le M ω) 2
            linarith [sq_nonneg δ]) (sq_nonneg _))
    have hc_eq : δ ^ 2 * (P Set.univ).toReal = ∫ _ : Ω, δ ^ 2 ∂P := by
      rw [integral_const, smul_eq_mul, Measure.real, mul_comm]
    rw [hc_eq, ← integral_add hmax_int (integrable_const _)]
    refine integral_mono (hint_M M) (hmax_int.fun_add (integrable_const _)) fun ω ↦ ?_
    linarith [le_max_left (‖X₀ ω - ι (sel M ω)‖ ^ 2 - δ ^ 2) 0]
  linarith [hM M le_rfl]

/-- Gaussian `p`-th moment bound for a real Brownian increment on `[0, T]`. -/
private lemma integral_rpow_brownian_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {T p : ℝ} (hp : 1 < p) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : (b : ℝ) ≤ T) :
    Integrable (fun ω ↦ |W b ω - W a ω| ^ p) P ∧
      ∫ ω, |W b ω - W a ω| ^ p ∂P ≤
        (max T 0) ^ (p / 2) * ∫ x : ℝ, |x| ^ p ∂gaussianReal 0 1 := by
  have hp_pos : 0 < p := by linarith
  have hlaw : HasLaw (fun ω ↦ W b ω - W a ω) (gaussianReal 0 (b - a)) P :=
    hW.hasLaw_sub_of_le hab
  have hmem : MemLp (fun ω ↦ W b ω - W a ω) (ENNReal.ofReal p) P :=
    hlaw.memLp (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top)
  have hint : Integrable (fun ω ↦ |W b ω - W a ω| ^ p) P := by
    have h := hmem.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp_pos.le] using h
  refine ⟨hint, ?_⟩
  have heq : (∫ ω, |W b ω - W a ω| ^ p ∂P) = ∫ x : ℝ, |x| ^ p ∂gaussianReal 0 (b - a) :=
    hlaw.integral_comp (by fun_prop : Continuous fun x : ℝ ↦ |x| ^ p).aestronglyMeasurable
  rw [heq]
  let c : ℝ := Real.sqrt ((b - a : ℝ≥0) : ℝ)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hmap : gaussianReal 0 (b - a) = (gaussianReal 0 1).map (fun x ↦ c * x) := by
    rw [gaussianReal_map_const_mul c]
    congr 1
    · simp
    · ext; simp [c, Real.sq_sqrt (NNReal.coe_nonneg _)]
  rw [hmap, integral_map (by fun_prop : Continuous fun x : ℝ ↦ c * x).aemeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ |x| ^ p).aestronglyMeasurable]
  have hpt (x : ℝ) : |c * x| ^ p = c ^ p * |x| ^ p := by
    rw [abs_mul, abs_of_nonneg hc_nn, Real.mul_rpow hc_nn (abs_nonneg x)]
  simp_rw [hpt, integral_const_mul]
  have hcp : c ^ p = ((b - a : ℝ≥0) : ℝ) ^ (p / 2) := by
    dsimp only [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg _), one_div_mul_eq_div]
  rw [hcp]
  have hle_T : ((b - a : ℝ≥0) : ℝ) ≤ max T 0 := by
    have : ((b - a : ℝ≥0) : ℝ) ≤ (b : ℝ) := by
      rw [NNReal.coe_sub hab]; linarith [NNReal.coe_nonneg a]
    exact this.trans (hb.trans (le_max_left _ _))
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (NNReal.coe_nonneg _) hle_T (by positivity))
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

/-- **Dense `V`-valued elementary step Wiener approximation**: for every cylindrical HS Wiener
integral `I` of `Z`, separable `V` with dense `ι : V →L[ℝ] H`, `1 < p`, and `ε > 0`, there exist
a `V`-valued continuous adapted process `W_V ∈ L^p([0, T] × Ω; V)` (with `W_V 0 = 0`) and a
Hilbert–Schmidt step integrand `Z_V` with Wiener integral `I_V` such that `I_V = ι ∘ W_V`
indistinguishably and `E[∫_0^T ‖Z - Z_V‖_HS^2] < ε`. -/
theorem exists_v_step_wiener_approx {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U) (T : ℝ≥0)
    {ι : V →L[ℝ] H} (hι_dense : DenseRange ι) {p : ℝ} (hp : 1 < p)
    {Z : ℝ≥0 → Ω → (U →L[ℝ] H)} {I : ℝ≥0 → Ω → H}
    (hI : IsCylindricalHSWienerIntegral ℱ P β e T Z I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Z_V : ℝ≥0 → Ω → (U →L[ℝ] H)) (W_V : ℝ≥0 → Ω → V) (I_V : ℝ≥0 → Ω → H),
      IsCylindricalHSWienerIntegral ℱ P β e T Z_V I_V ∧
      (∀ ω, ContinuousOn (fun t ↦ W_V t ω) (Iic T)) ∧
      (∀ ω, W_V 0 ω = 0) ∧
      IsStronglyProgressiveOn ℱ T W_V ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, I_V t ω = ι (W_V t ω)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖W_V s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖W_V s.toNNReal ω‖ ^ p) P ∧
      ∫ ω, (∫ s in Icc (0 : ℝ) T, (Z s.toNNReal ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P
        < ε := by
  classical
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hp_pos : 0 < p := by linarith
  -- Step 1: pick HS step approximation within ε / 4
  obtain ⟨nm, Fm, τm, Ψm, hτm, hτmT, hΨm_meas, hΨm_lp, _, hlim⟩ :=
    hβ.exists_hsStepApprox_tendsto e T hI.isStronglyProgressiveOn
      (fun _ ht ω ↦ hI.isHilbertSchmidt ht ω)
      hI.ae_integrableOn_hilbertSchmidtNorm_sq hI.integrable_integral_hilbertSchmidtNorm_sq
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (hlim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4)))
  let n : ℕ := nm m₀
  let F : Finset κ := Fm m₀
  let τ : ℕ → ℝ≥0 := τm m₀
  let Ψ : ℕ → Ω → (U →L[ℝ] H) := Ψm m₀
  have hτ : MonotoneOn τ (Iic n) := hτm m₀
  have hτT : ∀ i ≤ n, τ i ≤ T := hτmT m₀
  have hstep_err : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (Z s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) ∂P < ε / 4 :=
    hm₀ m₀ le_rfl
  -- Step 2: approximate each finitely many Ψ i · (e k) by bounded ℱ(τ i)-measurable v i k : Ω → V
  let denom : ℝ := (n + 1 : ℝ) * ((F.card : ℝ) + 1) * ((T : ℝ) + 1)
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  have hex_v (i : ℕ) (k : κ) : ∃ (v : Ω → V) (R : ℝ), 0 ≤ R ∧
      (i < n → k ∈ F → StronglyMeasurable[ℱ (τ i)] v ∧ (∀ ω, ‖v ω‖ ≤ R) ∧
        ∫ ω, ‖Ψ i ω (e k) - ι (v ω)‖ ^ 2 ∂P < ε / (4 * denom)) := by
    by_cases h : i < n ∧ k ∈ F
    · obtain ⟨v, R, hR0, hvm, hR, herr⟩ :=
        exists_stronglyMeasurable_v_approx (ℱ.le (τ i)) hι_dense
          (hΨm_meas m₀ i h.1 k h.2) (hΨm_lp m₀ i h.1 k h.2) (by positivity : 0 < ε / (4 * denom))
      exact ⟨v, R, hR0, fun _ _ ↦ ⟨hvm, hR, herr⟩⟩
    · exact ⟨0, 0, le_rfl, fun hi hk ↦ (h ⟨hi, hk⟩).elim⟩
  choose v Rv hRv0 hv_prop using hex_v
  let ΨV : ℕ → Ω → (U →L[ℝ] H) := fun i ω ↦
    ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (ι (v i k ω))
  have hΨV_apply (i : ℕ) (ω : Ω) (k : κ) (hk : k ∈ F) : ΨV i ω (e k) = ι (v i k ω) := by
    simp only [ΨV, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [Finset.sum_eq_single k]
    · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 k, one_pow, one_smul]
    · intro l _ hlk; rw [e.orthonormal.2 hlk, zero_smul]
    · intro hnot; exact (hnot hk).elim
  have hΨV_meas (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (τ i)] (fun ω ↦ ΨV i ω (e k)) := by
    simp_rw [hΨV_apply i _ k hk]
    exact ι.continuous.comp_stronglyMeasurable (hv_prop i k hi hk).1
  have hΨV_lp (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) :
      MemLp (fun ω ↦ ΨV i ω (e k)) 2 P := by
    refine MemLp.of_bound ((hΨV_meas i hi k hk).mono (ℱ.le (τ i))).aestronglyMeasurable
      (‖ι‖ * Rv i k) (Eventually.of_forall fun ω ↦ ?_)
    rw [hΨV_apply i ω k hk]
    exact (ι.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hv_prop i k hi hk).2.1 ω) (norm_nonneg ι))
  let Z_V : ℝ≥0 → Ω → (U →L[ℝ] H) := fun s ω ↦ hsStepApprox e F τ ΨV n (s : ℝ) ω
  let W_V : ℝ≥0 → Ω → V := fun t ω ↦
    ∑ i ∈ Finset.range n, ∑ k ∈ F,
      (β k (min (τ (i + 1)) t) ω - β k (min (τ i) t) ω) • v i k ω
  have hZ_V_hs (s : ℝ≥0) (_ : s ≤ T) (ω : Ω) : (Z_V s ω).IsHilbertSchmidt :=
    hsStepApprox_isHilbertSchmidt e F τ ΨV n (s : ℝ) ω
  have hZ_V_prog : IsStronglyProgressiveOn ℱ T Z_V := by
    intro t _
    let mP : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
    have hsum : (fun p : Iic t × Ω ↦ Z_V p.1.1 p.2) = fun p ↦
        ∑ i ∈ Finset.range n, ∑ k ∈ F,
          if (p.1.1 : ℝ) ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) then
            (innerSL ℝ (e k)).smulRight (ΨV i p.2 (e k))
          else 0 := by
      funext ⟨⟨s, _⟩, ω⟩
      ext u
      simp only [Z_V, hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hs : (s : ℝ) ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
      · simp only [Set.indicator_of_mem hs, hs, ↓reduceIte, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      · simp only [Set.indicator_of_notMem hs, hs, ↓reduceIte, zero_apply,
          Finset.sum_const_zero]
    rw [hsum]
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ Finset.stronglyMeasurable_fun_sum _
      fun k hk ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    by_cases hti : t ≤ τ i
    · have h0 : (fun p : Iic t × Ω ↦ if (p.1.1 : ℝ) ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) then
          (innerSL ℝ (e k)).smulRight (ΨV i p.2 (e k)) else 0) = 0 := by
        funext ⟨⟨s, hs⟩, ω⟩
        have hnot : (s : ℝ) ∉ Ioc (τ i : ℝ) (τ (i + 1) : ℝ) := fun h ↦
          not_lt_of_ge (NNReal.coe_le_coe.mpr (hs.trans hti)) h.1
        simp [hnot]
      rw [h0]; exact stronglyMeasurable_zero
    · have hit : τ i ≤ t := le_of_not_ge hti
      have hset : @MeasurableSet (Iic t × Ω) mP
          {p : Iic t × Ω | (p.1.1 : ℝ) ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ)} :=
        measurableSet_Ioc.preimage
          ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.comp
            (@measurable_fst (Iic t) Ω _ (ℱ t)))
      have hsm_v : StronglyMeasurable[mP] (fun p : Iic t × Ω ↦
          (innerSL ℝ (e k)).smulRight (ΨV i p.2 (e k))) :=
        (((ContinuousLinearMap.smulRightL ℝ U H (innerSL ℝ (e k))).continuous
          |>.comp_stronglyMeasurable ((hΨV_meas i hi' k hk).mono (ℱ.mono hit)))
          |>.comp_measurable (@measurable_snd (Iic t) Ω _ (ℱ t)))
      exact hsm_v.ite hset stronglyMeasurable_const
  have hZ_V_eq_on {s : ℝ} (hs : 0 ≤ s) (ω : Ω) :
      Z_V s.toNNReal ω = hsStepApprox e F τ ΨV n s ω := by
    dsimp only [Z_V]; rw [Real.coe_toNNReal s hs]
  have hZ_V_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2)
      (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦
      (integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e F τ ΨV n T ω).congr_fun
        (fun s hs ↦ by rw [hZ_V_eq_on hs.1 ω]) measurableSet_Icc
  have hZ_V_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      (Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) P := by
    have heq (ω : Ω) : (∫ s in Icc (0 : ℝ) T, (Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
        ∑ i ∈ Finset.range n, (((min (τ (i + 1)) T : ℝ≥0) : ℝ) - ((min (τ i) T : ℝ≥0) : ℝ)) *
          ∑ k ∈ F, ‖ΨV i ω (e k)‖ ^ 2 := by
      rw [setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by rw [hZ_V_eq_on hs.1 ω]]
      simpa only [NNReal.coe_min] using
        integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ ΨV T ω
    simp_rw [heq]
    refine integrable_finsetSum _ fun i hi ↦ ?_
    exact (integrable_finsetSum F fun k hk ↦
      (hΨV_lp i (Finset.mem_range.mp hi) k hk).norm.integrable_sq).const_mul _
  obtain ⟨I_V, hI_V, _, _, _⟩ :=
    hβ.exists_isCylindricalHSWienerIntegral e T hZ_V_prog hZ_V_hs hZ_V_ae hZ_V_int
  have hW_V_cont (ω : Ω) : ContinuousOn (fun t ↦ W_V t ω) (Iic T) := by
    refine (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦ ?_).continuousOn
    have hc1 : Continuous (fun t : ℝ≥0 ↦ β k (min (τ (i + 1)) t) ω) :=
      (hβ.continuous_path k ω).comp (continuous_const.min continuous_id)
    have hc2 : Continuous (fun t : ℝ≥0 ↦ β k (min (τ i) t) ω) :=
      (hβ.continuous_path k ω).comp (continuous_const.min continuous_id)
    exact (hc1.sub hc2).smul continuous_const
  have hW_V_zero (ω : Ω) : W_V 0 ω = 0 := by simp [W_V]
  have hW_V_adapt (t : ℝ≥0) (_ : t ≤ T) : StronglyMeasurable[ℱ t] (W_V t) := by
    refine Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hi' : i < n := Finset.mem_range.mp hi
    by_cases hti : t ≤ τ i
    · have h0 : (fun ω ↦ (β k (min (τ (i + 1)) t) ω - β k (min (τ i) t) ω) • v i k ω) = 0 := by
        funext ω
        have h1 : min (τ i) t = t := min_eq_right hti
        have h2 : min (τ (i + 1)) t = t := min_eq_right (hti.trans
          (hτ (mem_Iic.mpr hi'.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i)))
        simp [h1, h2]
      rw [h0]; exact stronglyMeasurable_zero
    · have hit : τ i ≤ t := le_of_not_ge hti
      have hb1 : StronglyMeasurable[ℱ t] (fun ω ↦ β k (min (τ (i + 1)) t) ω) :=
        (hβ.isCylindricalPreBrownian.stronglyAdapted k _).mono (ℱ.mono (min_le_right _ _))
      have hb2 : StronglyMeasurable[ℱ t] (fun ω ↦ β k (min (τ i) t) ω) :=
        (hβ.isCylindricalPreBrownian.stronglyAdapted k _).mono (ℱ.mono (min_le_right _ _))
      exact (hb1.sub hb2).smul ((hv_prop i k hi' hk).1.mono (ℱ.mono hit))
  have hW_V_prog : IsStronglyProgressiveOn ℱ T W_V :=
    isStronglyProgressiveOn_of_continuousOn hW_V_adapt hW_V_cont
  -- Indistinguishability I_V = ι ∘ W_V via constant-sequence tendsto_elemIntegral
  have hIV_eq_W : ∀ᵐ ω ∂P, ∀ t ≤ T, I_V t ω = ι (W_V t ω) := by
    have hιW (t : ℝ≥0) (ω : Ω) :
        ι (W_V t ω) = cylindricalElemIntegral e β (fun i ↦ min (τ i) t) ΨV F n ω := by
      simp only [W_V, cylindricalElemIntegral_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hΨV_apply i ω k hk]
    have hfixed (t : ℝ≥0) (ht : t ≤ T) : I_V t =ᵐ[P] fun ω ↦ ι (W_V t ω) := by
      have hzero_err : Tendsto (fun _ : ℕ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) t,
          (Z_V s.toNNReal ω - hsStepApprox e F τ ΨV n s ω).hilbertSchmidtNorm ^ 2) ∂P)
          atTop (𝓝 0) := by
        have h0 : (∫ ω, (∫ s in Icc (0 : ℝ) t,
            (Z_V s.toNNReal ω - hsStepApprox e F τ ΨV n s ω).hilbertSchmidtNorm ^ 2) ∂P) = 0 := by
          have hi0 (ω : Ω) : (∫ s in Icc (0 : ℝ) t,
              (Z_V s.toNNReal ω - hsStepApprox e F τ ΨV n s ω).hilbertSchmidtNorm ^ 2) = 0 := by
            rw [setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
              rw [hZ_V_eq_on hs.1 ω, sub_self, ContinuousLinearMap.hilbertSchmidtNorm_zero,
                zero_pow two_ne_zero], integral_zero]
          simp_rw [hi0, integral_zero]
        rw [h0]; exact tendsto_const_nhds
      have hlim0 := hI_V.tendsto_elemIntegral ht (n := fun _ ↦ n) (F := fun _ ↦ F)
        (τ := fun _ ↦ τ) (Ψ := fun _ ↦ ΨV) (fun _ ↦ hτ) (fun _ ↦ hΨV_meas) (fun _ ↦ hΨV_lp)
        hzero_err
      have h0 : ∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ i) t) ΨV F n ω - I_V t ω‖ ^ 2 ∂P
          = 0 := tendsto_nhds_unique tendsto_const_nhds hlim0
      have hint : Integrable
          (fun ω ↦ ‖cylindricalElemIntegral e β (fun i ↦ min (τ i) t) ΨV F n ω - I_V t ω‖ ^ 2) P :=
        (((hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min
          e t hτ hΨV_meas hΨV_lp).1).sub
          (hI_V.hasContinuousSupMoment.memLp_eval ht)).norm.integrable_sq
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hint).mp h0] with ω hω
      rw [hιW t ω]
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))).symm
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Iic T)
    let _ : Countable D := hD_cnt.to_subtype
    have hall_D : ∀ᵐ ω ∂P, ∀ q : D, I_V q.1.1 ω = ι (W_V q.1.1 ω) :=
      ae_all_iff.mpr fun q ↦ hfixed q.1.1 q.1.2
    filter_upwards [hall_D] with ω hω t ht
    have heq : (fun q : Iic T ↦ I_V q.1 ω) = fun q : Iic T ↦ ι (W_V q.1 ω) :=
      Continuous.ext_on hD_dense
        (continuousOn_iff_continuous_domRestrict.mp
          (hI_V.hasContinuousSupMoment.continuousOn_path ω))
        (continuousOn_iff_continuous_domRestrict.mp (ι.continuous.comp_continuousOn (hW_V_cont ω)))
        fun q hq ↦ hω ⟨q, hq⟩
    exact congrFun heq ⟨t, ht⟩
  -- L^p integrability of W_V on [0, T] × Ω via Gaussian p-th moment + Tonelli
  have hW_p_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖W_V s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) :=
    Eventually.of_forall fun ω ↦
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_continuousOn
        ((hW_V_cont ω).comp continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
          Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
  have hW_p_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖W_V s.toNNReal ω‖ ^ p) P := by
    let N : ℕ := n * F.card
    let Cmax : ℝ := ∑ i ∈ Finset.range n, ∑ k ∈ F, Rv i k + 1
    have hCmax_pos : 0 < Cmax := by
      dsimp only [Cmax]
      have : 0 ≤ ∑ i ∈ Finset.range n, ∑ k ∈ F, Rv i k :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hRv0 i k
      linarith
    have hpt_bd (s : ℝ≥0) (ω : Ω) :
        ‖W_V s ω‖ ^ p ≤ ((N + 1 : ℝ) * Cmax) ^ p *
          ∑ i ∈ Finset.range n, ∑ k ∈ F,
            |β k (min (τ (i + 1)) s) ω - β k (min (τ i) s) ω| ^ p := by
      let S := ∑ i ∈ Finset.range n, ∑ k ∈ F,
        |β k (min (τ (i + 1)) s) ω - β k (min (τ i) s) ω| ^ p
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _
      have hsum_le : ‖W_V s ω‖ ≤ ∑ i ∈ Finset.range n, ∑ k ∈ F,
          Cmax * |β k (min (τ (i + 1)) s) ω - β k (min (τ i) s) ω| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k hk ↦ ?_))
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        have hv_le : ‖v i k ω‖ ≤ Cmax := by
          have h1 := (hv_prop i k (Finset.mem_range.mp hi) hk).2.1 ω
          have h2 : Rv i k ≤ ∑ j ∈ Finset.range n, ∑ l ∈ F, Rv j l :=
            le_trans (Finset.single_le_sum (fun l _ ↦ hRv0 i l) hk)
              (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun l _ ↦ hRv0 j l) hi)
          dsimp only [Cmax]; linarith
        exact mul_le_mul_of_nonneg_right hv_le (abs_nonneg _)
      have hterm_le (i : ℕ) (hi : i ∈ Finset.range n) (k : κ) (hk : k ∈ F) :
          |β k (min (τ (i + 1)) s) ω - β k (min (τ i) s) ω| ≤ S ^ (1 / p) := by
        have h1 : |β k (min (τ (i + 1)) s) ω - β k (min (τ i) s) ω| ^ p ≤ S :=
          le_trans
            (Finset.single_le_sum
              (f := fun l ↦ |β l (min (τ (i + 1)) s) ω - β l (min (τ i) s) ω| ^ p)
              (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hk)
            (Finset.single_le_sum
              (f := fun j ↦ ∑ l ∈ F, |β l (min (τ (j + 1)) s) ω - β l (min (τ j) s) ω| ^ p)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hi)
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1
          (by positivity : 0 ≤ 1 / p)
        rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
      have hnorm_le : ‖W_V s ω‖ ≤ ((N + 1 : ℝ) * Cmax) * S ^ (1 / p) := by
        calc ‖W_V s ω‖
            ≤ ∑ i ∈ Finset.range n, ∑ k ∈ F, Cmax * S ^ (1 / p) :=
                hsum_le.trans (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun k hk ↦
                  mul_le_mul_of_nonneg_left (hterm_le i hi k hk) hCmax_pos.le)
          _ = (N : ℝ) * (Cmax * S ^ (1 / p)) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, N, Nat.cast_mul]; ring
          _ ≤ ((N + 1 : ℝ) * Cmax) * S ^ (1 / p) := by
                nlinarith [Real.rpow_nonneg hS_nn (1 / p)]
      have hcoef_nn : 0 ≤ (N + 1 : ℝ) * Cmax :=
        mul_nonneg (add_nonneg (Nat.cast_nonneg N) zero_le_one) hCmax_pos.le
      calc ‖W_V s ω‖ ^ p
          ≤ (((N + 1 : ℝ) * Cmax) * S ^ (1 / p)) ^ p :=
              Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp_pos.le
        _ = ((N + 1 : ℝ) * Cmax) ^ p * S := by
              rw [Real.mul_rpow hcoef_nn (Real.rpow_nonneg hS_nn _),
                ← Real.rpow_mul hS_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hterm_int (i : ℕ) (hi : i < n) (k : κ) :
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          |β k (min (τ (i + 1)) s.toNNReal) ω - β k (min (τ i) s.toNNReal) ω| ^ p) P := by
      let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
      have _ : IsFiniteMeasure μT := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
      let G : ℝ × Ω → ℝ := fun q ↦
        |β k (min (τ (i + 1)) q.1.toNNReal) q.2 - β k (min (τ i) q.1.toNNReal) q.2| ^ p
      have hG_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦
          |β k (min (τ (i + 1)) s) ω - β k (min (τ i) s) ω| ^ p) := by
        refine isStronglyProgressiveOn_of_continuousOn (fun t _ ↦ ?_) (fun ω ↦ ?_)
        · have hb1 : StronglyMeasurable[ℱ t] (fun ω ↦ β k (min (τ (i + 1)) t) ω) :=
            (hβ.isCylindricalPreBrownian.stronglyAdapted k _).mono (ℱ.mono (min_le_right _ _))
          have hb2 : StronglyMeasurable[ℱ t] (fun ω ↦ β k (min (τ i) t) ω) :=
            (hβ.isCylindricalPreBrownian.stronglyAdapted k _).mono (ℱ.mono (min_le_right _ _))
          exact (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
            (hb1.sub hb2)
        · exact ((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).comp
            (((hβ.continuous_path k ω).comp (continuous_const.min continuous_id)).sub
              ((hβ.continuous_path k ω).comp (continuous_const.min continuous_id)))).continuousOn
      have hG_asm : AEStronglyMeasurable G (μT.prod P) := by
        have h1 := ((hG_prog.stronglyMeasurable_prog.mono (progMeasurableSpace_le ℱ T))
          |>.comp_measurable ((measurable_toIic T).prodMap measurable_id))
        exact h1.aestronglyMeasurable.congr
          ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).mono
            fun q hq ↦ by
              change |β k (min (τ (i + 1)) (toIic T q.1).1) q.2 -
                β k (min (τ i) (toIic T q.1).1) q.2| ^ p = G q
              rw [toIic_val_of_mem hq])
      have hstep_le : τ i ≤ τ (i + 1) :=
        hτ (mem_Iic.mpr hi.le) (mem_Iic.mpr (Nat.succ_le_of_lt hi)) (Nat.le_succ i)
      have hG_int_prod : Integrable G (μT.prod P) := by
        rw [integrable_prod_iff hG_asm]
        refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
        · have hb := integral_rpow_brownian_sub_le
            (hβ.isCylindricalPreBrownian.isPreBrownianReal k)
            (T := (T : ℝ)) hp
            (min_le_min_right s.toNNReal hstep_le)
            (NNReal.coe_le_coe.mpr ((min_le_left _ _).trans (hτT (i + 1) (Nat.succ_le_of_lt hi))))
          exact hb.1
        · let Cg : ℝ := (max (T : ℝ) 0) ^ (p / 2) * ∫ x : ℝ, |x| ^ p ∂gaussianReal 0 1
          refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Cg)).mono'
            (hG_asm.norm.integral_prod_right') (Eventually.of_forall fun s ↦ ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          have hb := integral_rpow_brownian_sub_le
            (hβ.isCylindricalPreBrownian.isPreBrownianReal k)
            (T := (T : ℝ)) hp
            (min_le_min_right s.toNNReal hstep_le)
            (NNReal.coe_le_coe.mpr ((min_le_left _ _).trans (hτT (i + 1) (Nat.succ_le_of_lt hi))))
          have heq : (∫ ω, ‖G (s, ω)‖ ∂P) = ∫ ω, |β k (min (τ (i + 1)) s.toNNReal) ω -
              β k (min (τ i) s.toNNReal) ω| ^ p ∂P :=
            integral_congr_ae (Eventually.of_forall fun ω ↦
              Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
          rw [heq]; exact hb.2
      exact hG_int_prod.integral_prod_right
    have hdom : Integrable (fun ω ↦ ((N + 1 : ℝ) * Cmax) ^ p *
        ∑ i ∈ Finset.range n, ∑ k ∈ F, ∫ s in Icc (0 : ℝ) T,
          |β k (min (τ (i + 1)) s.toNNReal) ω - β k (min (τ i) s.toNNReal) ω| ^ p) P :=
      (integrable_finsetSum _ fun i hi ↦ integrable_finsetSum F fun k _ ↦
        hterm_int i (Finset.mem_range.mp hi) k).const_mul _
    have hW_p_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖W_V s ω‖ ^ p) := fun r hr ↦
      (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable (hW_V_prog r hr)
    refine hdom.mono' (((hW_p_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
      (ℱ.le T)).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)]
    have hint_ik (i : ℕ) (k : κ) : IntegrableOn (fun s : ℝ ↦
        |β k (min (τ (i + 1)) s.toNNReal) ω - β k (min (τ i) s.toNNReal) ω| ^ p) (Icc (0 : ℝ) T) :=
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).comp
        ((((hβ.continuous_path k ω).comp (continuous_const.min continuous_id)).sub
          ((hβ.continuous_path k ω).comp (continuous_const.min continuous_id))).comp
          continuous_real_toNNReal)).continuousOn.integrableOn_Icc
    have hsum_int : IntegrableOn (fun s : ℝ ↦ ((N + 1 : ℝ) * Cmax) ^ p *
        ∑ i ∈ Finset.range n, ∑ k ∈ F,
          |β k (min (τ (i + 1)) s.toNNReal) ω - β k (min (τ i) s.toNNReal) ω| ^ p)
        (Icc (0 : ℝ) T) :=
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum F fun k _ ↦ hint_ik i k).const_mul _
    have hW_int_ω : IntegrableOn (fun s : ℝ ↦ ‖W_V s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) :=
      ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_continuousOn
        ((hW_V_cont ω).comp continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
          Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
    have hle' := setIntegral_mono_on hW_int_ω hsum_int measurableSet_Icc
      (fun s _ ↦ hpt_bd s.toNNReal ω)
    refine hle'.trans_eq ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum F fun k _ ↦ hint_ik i k]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum F fun k _ ↦ hint_ik i k
  -- Step 3: HS L^2 error bound E[∫_0^T ‖Z - Z_V‖_HS^2] < ε
  have hdiff_eq (s : ℝ) (hs : 0 ≤ s) (ω : Ω) :
      hsStepApprox e F τ Ψ n s ω - Z_V s.toNNReal ω =
        hsStepApprox e F τ (fun i ω ↦ Ψ i ω - ΨV i ω) n s ω := by
    rw [hZ_V_eq_on hs ω]
    ext u
    simp only [sub_apply, hsStepApprox_def, FunLike.coe_sum, Finset.sum_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : s ∈ Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
    · simp only [Set.indicator_of_mem hmem, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        Finset.sum_sub_distrib, smul_sub]
    · simp [Set.indicator_of_notMem hmem]
  have hint_step_ω (ω : Ω) :
      (∫ s in Icc (0 : ℝ) T,
        (hsStepApprox e F τ Ψ n s ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) =
      ∑ i ∈ Finset.range n, (((min (τ (i + 1)) T : ℝ≥0) : ℝ) - ((min (τ i) T : ℝ≥0) : ℝ)) *
        ∑ k ∈ F, ‖Ψ i ω (e k) - ΨV i ω (e k)‖ ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by rw [hdiff_eq s hs.1 ω]]
    simpa only [sub_apply, NNReal.coe_min] using
      integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ (fun i ω ↦ Ψ i ω - ΨV i ω) T ω
  have hint_sub (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) :
      Integrable (fun ω ↦ ‖Ψ i ω (e k) - ΨV i ω (e k)‖ ^ 2) P :=
    ((hΨm_lp m₀ i hi k hk).sub (hΨV_lp i hi k hk)).norm.integrable_sq
  have herr_step : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (hsStepApprox e F τ Ψ n s ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P < ε / 4 := by
    simp_rw [hint_step_ω]
    rw [integral_finsetSum _ fun i hi ↦ (integrable_finsetSum F fun k hk ↦
      hint_sub i (Finset.mem_range.mp hi) k hk).const_mul _]
    have hterm_lt (i : ℕ) (hi : i ∈ Finset.range n) :
        (((min (τ (i + 1)) T : ℝ≥0) : ℝ) - ((min (τ i) T : ℝ≥0) : ℝ)) *
          (∫ ω, ∑ k ∈ F, ‖Ψ i ω (e k) - ΨV i ω (e k)‖ ^ 2 ∂P) ≤
        ((T : ℝ) + 1) * ((F.card : ℝ) * (ε / (4 * denom))) := by
      have hi' : i < n := Finset.mem_range.mp hi
      rw [integral_finsetSum F fun k hk ↦ hint_sub i hi' k hk]
      have hdt_le : ((min (τ (i + 1)) T : ℝ≥0) : ℝ) - ((min (τ i) T : ℝ≥0) : ℝ) ≤ (T : ℝ) + 1 := by
        have h1 : ((min (τ (i + 1)) T : ℝ≥0) : ℝ) ≤ (T : ℝ) :=
          NNReal.coe_le_coe.mpr (min_le_right _ _)
        linarith [NNReal.coe_nonneg (min (τ i) T)]
      have hsum_le : ∑ k ∈ F, ∫ ω, ‖Ψ i ω (e k) - ΨV i ω (e k)‖ ^ 2 ∂P ≤
          (F.card : ℝ) * (ε / (4 * denom)) := by
        calc ∑ k ∈ F, ∫ ω, ‖Ψ i ω (e k) - ΨV i ω (e k)‖ ^ 2 ∂P
            ≤ ∑ _ ∈ F, (ε / (4 * denom)) := Finset.sum_le_sum fun k hk ↦ by
                have h := (hv_prop i k hi' hk).2.2
                simpa only [hΨV_apply i _ k hk] using h.le
          _ = (F.card : ℝ) * (ε / (4 * denom)) := by simp
      exact mul_le_mul hdt_le hsum_le
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    calc ∑ i ∈ Finset.range n, ∫ ω,
            (((min (τ (i + 1)) T : ℝ≥0) : ℝ) - ((min (τ i) T : ℝ≥0) : ℝ)) *
              ∑ k ∈ F, ‖Ψ i ω (e k) - ΨV i ω (e k)‖ ^ 2 ∂P
        = ∑ i ∈ Finset.range n,
            (((min (τ (i + 1)) T : ℝ≥0) : ℝ) - ((min (τ i) T : ℝ≥0) : ℝ)) *
              ∫ ω, ∑ k ∈ F, ‖Ψ i ω (e k) - ΨV i ω (e k)‖ ^ 2 ∂P :=
            Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
      _ ≤ ∑ _ ∈ Finset.range n, ((T : ℝ) + 1) * ((F.card : ℝ) * (ε / (4 * denom))) :=
            Finset.sum_le_sum hterm_lt
      _ = (n : ℝ) * ((F.card : ℝ) * ((T : ℝ) + 1)) * (ε / (4 * denom)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ < denom * (ε / (4 * denom)) := by
            refine mul_lt_mul_of_pos_right ?_ (div_pos hε (mul_pos (by norm_num) hdenom_pos))
            dsimp only [denom]
            have hF_nn : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
            have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
            have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
            nlinarith
      _ = ε / 4 := by field_simp [hdenom_pos.ne']
  have herr_total : ∫ ω, (∫ s in Icc (0 : ℝ) T,
      (Z s.toNNReal ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P < ε := by
    have hi1 := integrable_hs_sub_stepApprox e le_rfl hI.isStronglyProgressiveOn
      (fun _ ht ω ↦ hI.isHilbertSchmidt ht ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq hτ (hΨm_meas m₀) (hΨm_lp m₀)
    have hi2_raw := integrable_hs_sub_stepApprox e le_rfl hI.isStronglyProgressiveOn
      (fun _ ht ω ↦ hI.isHilbertSchmidt ht ω) hI.ae_integrableOn_hilbertSchmidtNorm_sq
      hI.integrable_integral_hilbertSchmidtNorm_sq hτ hΨV_meas hΨV_lp
    have hi2_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        (Z s.toNNReal ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
      hi2_raw.1.mono fun ω hω ↦ hω.congr_fun (fun s hs ↦ by rw [hZ_V_eq_on hs.1 ω])
        measurableSet_Icc
    have hi2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        (Z s.toNNReal ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      hi2_raw.2.congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by rw [hZ_V_eq_on hs.1 ω])
    have hi3_ae (ω : Ω) : IntegrableOn (fun s : ℝ ↦
        (hsStepApprox e F τ Ψ n s ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T) :=
      (integrableOn_hilbertSchmidtNorm_sq_hsStepApprox e F τ (fun i ω ↦ Ψ i ω - ΨV i ω) n T ω)
        |>.congr_fun (fun s hs ↦ by rw [hdiff_eq s hs.1 ω]) measurableSet_Icc
    have hi3_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        (hsStepApprox e F τ Ψ n s ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) P :=
      (integrable_finsetSum _ fun i hi ↦ (integrable_finsetSum F fun k hk ↦
        ((hΨm_lp m₀ i (Finset.mem_range.mp hi) k hk).sub
          (hΨV_lp i (Finset.mem_range.mp hi) k hk)).norm.integrable_sq).const_mul _).congr
        (Eventually.of_forall fun ω ↦ (hint_step_ω ω).symm)
    have htri_int : ∫ ω, (∫ s in Icc (0 : ℝ) T,
        (Z s.toNNReal ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤
        2 * (∫ ω, (∫ s in Icc (0 : ℝ) T,
          (Z s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).hilbertSchmidtNorm ^ 2) ∂P) +
        2 * (∫ ω, (∫ s in Icc (0 : ℝ) T,
          (hsStepApprox e F τ Ψ n s ω - Z_V s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hi1.2.const_mul 2) (hi3_int.const_mul 2)]
      refine integral_mono_ae hi2_int ((hi1.2.const_mul 2).fun_add (hi3_int.const_mul 2)) ?_
      filter_upwards [hi1.1, hi2_ae] with ω h1ω h2ω
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (h1ω.const_mul 2) ((hi3_ae ω).const_mul 2)]
      refine setIntegral_mono_on h2ω ((h1ω.const_mul 2).fun_add ((hi3_ae ω).const_mul 2))
        measurableSet_Icc fun s hs ↦ ?_
      have hhs1 : (Z s.toNNReal ω - hsStepApprox e F τ Ψ n s ω).IsHilbertSchmidt :=
        (hI.isHilbertSchmidt (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω).sub
          (hsStepApprox_isHilbertSchmidt e F τ Ψ n s ω)
      have hhs2 : (hsStepApprox e F τ Ψ n s ω - Z_V s.toNNReal ω).IsHilbertSchmidt :=
        (hsStepApprox_isHilbertSchmidt e F τ Ψ n s ω).sub
          (hZ_V_hs s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)
      have hsum_eq : Z s.toNNReal ω - Z_V s.toNNReal ω =
          (Z s.toNNReal ω - hsStepApprox e F τ Ψ n s ω) +
          (hsStepApprox e F τ Ψ n s ω - Z_V s.toNNReal ω) := by abel
      rw [hsum_eq]
      exact (hilbertSchmidtNorm_add_sq_le e hhs1 hhs2).trans (le_of_eq (by ring))
    linarith
  exact ⟨Z_V, W_V, I_V, hI_V, hW_V_cont, hW_V_zero, hW_V_prog, hIV_eq_W, hW_p_ae, hW_p_int,
    herr_total⟩

end DenseVApprox

/-! ### Exponential smoothing progressivity and null-set zeroing -/

section SmoothHelpers

theorem expSmooth_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T lam t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) {g₁ g₂ : ℝ → E}
    (h : g₁ =ᵐ[volume.restrict (Icc (0 : ℝ) T)] g₂) :
    expSmooth lam g₁ t = expSmooth lam g₂ t := by
  rw [expSmooth_eq_factor, expSmooth_eq_factor]
  congr 1
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
  exact integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset hsub h).mono fun s hs ↦ by
    dsimp only; rw [hs])

theorem integrableOn_of_integrableOn_rpow {E : Type*} [NormedAddCommGroup E] {T p : ℝ}
    (hp : 1 < p) {g : ℝ → E} (hg_asm : AEStronglyMeasurable g (volume.restrict (Icc (0 : ℝ) T)))
    (hgp : IntegrableOn (fun s ↦ ‖g s‖ ^ p) (Icc (0 : ℝ) T)) :
    IntegrableOn g (Icc (0 : ℝ) T) := by
  refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).fun_add hgp).mono'
    hg_asm (Eventually.of_forall fun s ↦ ?_)
  by_cases h1 : ‖g s‖ ≤ 1
  · linarith [Real.rpow_nonneg (norm_nonneg (g s)) p]
  · have hgt : 1 ≤ ‖g s‖ := le_of_not_ge h1
    have hrp : ‖g s‖ ≤ ‖g s‖ ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hgt hp.le
    linarith

theorem isStronglyProgressiveOn_expSmooth {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} (lam : ℝ) {g : ℝ≥0 → Ω → E}
    (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_int : ∀ ω, IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) T)) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ expSmooth lam (fun s ↦ g s.toNNReal ω) t) ∧
      ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ expSmooth lam (fun s ↦ g s.toNNReal ω) t) (Iic T) := by
  have hcont (ω : Ω) :
      ContinuousOn (fun t : ℝ≥0 ↦ expSmooth lam (fun s ↦ g s.toNNReal ω) t) (Iic T) :=
    (continuousOn_expSmooth (hg_int ω)).comp NNReal.continuous_coe.continuousOn
      fun t ht ↦ ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
  have hexp_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ Real.exp (lam * (s : ℝ)) • g s ω) :=
    fun t ht ↦ by
    have hscal : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
        (fun q : Iic t × Ω ↦ Real.exp (lam * (q.1.1 : ℝ))) :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (NNReal.continuous_coe.comp continuous_subtype_val))).measurable.comp
        (@measurable_fst (Iic t) Ω _ (ℱ t))).stronglyMeasurable
    exact hscal.smul (hg_prog t ht)
  have hadapt (t : ℝ≥0) (ht : t ≤ T) :
      StronglyMeasurable[ℱ t] (fun ω ↦ expSmooth lam (fun s ↦ g s.toNNReal ω) t) := by
    have heq : (fun ω ↦ expSmooth lam (fun s ↦ g s.toNNReal ω) t) =
        fun ω ↦ (lam * Real.exp (-lam * (t : ℝ))) •
          ∫ s in Icc (0 : ℝ) t, Real.exp (lam * (s.toNNReal : ℝ)) • g s.toNNReal ω := by
      funext ω
      rw [expSmooth_eq_factor]
      congr 1
      exact setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
        rw [Real.coe_toNNReal s hs.1]
    rw [heq]
    exact (hexp_prog.stronglyMeasurable_setIntegral_Icc ht).const_smul _
  exact ⟨isStronglyProgressiveOn_of_continuousOn hadapt hcont, hcont⟩

theorem isStronglyProgressiveOn_ite_zero_null {Ω κ E : Type*} {mΩ : MeasurableSpace Ω}
    [Zero E] [TopologicalSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0} {N : Set Ω} [DecidablePred (· ∈ N)]
    (hN_meas : MeasurableSet[mΩ] N) (hPN : P N = 0)
    {g : ℝ≥0 → Ω → E} (hg_prog : IsStronglyProgressiveOn ℱ T g) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ if ω ∈ N then (0 : E) else g t ω) := by
  have hN0 : MeasurableSet[ℱ 0] N := hβ.measurableSet_zero_of_null hN_meas hPN
  intro t ht
  have hNt : MeasurableSet[ℱ t] N := ℱ.mono zero_le _ hN0
  have hset : @MeasurableSet (Iic t × Ω) (Subtype.instMeasurableSpace.prod (ℱ t))
      {q : Iic t × Ω | q.2 ∈ N} :=
    hNt.preimage (@measurable_snd (Iic t) Ω _ (ℱ t))
  exact stronglyMeasurable_const.ite hset (hg_prog t ht)

/-- Replace `L^p`/`L^q` strongly progressive processes `u, η` by indistinguishable versions that are
integrable on `[0, T]` for **every** `ω : Ω` by zeroing on an `ℱ 0`-measurable `P`-null set. -/
theorem exists_everywhere_integrable_version {Ω κ V : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ≥0} {p : ℝ} (hp : 1 < p)
    {u : ℝ≥0 → Ω → V} (hu_prog : IsStronglyProgressiveOn ℱ T u)
    (hu_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    {η : ℝ≥0 → Ω → StrongDual ℝ V} (hη_prog : IsStronglyProgressiveOn ℱ T η)
    (hη_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T)) :
    ∃ (u' : ℝ≥0 → Ω → V) (η' : ℝ≥0 → Ω → StrongDual ℝ V),
      IsStronglyProgressiveOn ℱ T u' ∧
      IsStronglyProgressiveOn ℱ T η' ∧
      (∀ ω, IntegrableOn (fun s : ℝ ↦ ‖u' s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) ∧
      (∀ ω, IntegrableOn (fun s : ℝ ↦ ‖η' s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T)) ∧
      (∀ᵐ ω ∂P, ∀ t, u' t ω = u t ω ∧ η' t ω = η t ω) := by
  classical
  have hp_pos : 0 < p := by linarith
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < p / (p - 1) := by linarith
  let bad : Set Ω :=
    {ω | ¬ IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)} ∪
    {ω | ¬ IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T)}
  have hbad_null : P bad = 0 := by
    have h1 : P {ω | ¬ IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)} = 0 :=
      ae_iff.mp hu_ae
    have h2 : P {ω | ¬ IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1)))
        (Icc (0 : ℝ) T)} = 0 := ae_iff.mp hη_ae
    exact measure_mono_null Set.Subset.rfl (measure_union_null h1 h2)
  let N : Set Ω := toMeasurable P bad
  have hN_meas : MeasurableSet[mΩ] N := measurableSet_toMeasurable P bad
  have hPN : P N = 0 := by rw [measure_toMeasurable]; exact hbad_null
  let u' : ℝ≥0 → Ω → V := fun t ω ↦ if ω ∈ N then 0 else u t ω
  let η' : ℝ≥0 → Ω → StrongDual ℝ V := fun t ω ↦ if ω ∈ N then 0 else η t ω
  refine ⟨u', η', isStronglyProgressiveOn_ite_zero_null hβ hN_meas hPN hu_prog,
    isStronglyProgressiveOn_ite_zero_null hβ hN_meas hPN hη_prog, fun ω ↦ ?_, fun ω ↦ ?_, ?_⟩
  · by_cases hω : ω ∈ N
    · simp only [u', hω, ↓reduceIte, norm_zero, Real.zero_rpow hp_pos.ne']
      exact integrableOn_zero
    · simp only [u', hω, ↓reduceIte]
      by_contra hnot
      exact hω (subset_toMeasurable P bad (Or.inl hnot))
  · by_cases hω : ω ∈ N
    · simp only [η', hω, ↓reduceIte, norm_zero, Real.zero_rpow hq_pos.ne']
      exact integrableOn_zero
    · simp only [η', hω, ↓reduceIte]
      by_contra hnot
      exact hω (subset_toMeasurable P bad (Or.inr hnot))
  · have hN_ae : ∀ᵐ ω ∂P, ω ∉ N := by rw [ae_iff]; simpa using hPN
    exact hN_ae.mono fun ω hω t ↦ by simp only [u', η', hω, ↓reduceIte, and_self]

/-- Dominated convergence of `E[∫_0^T ‖expSmooth lam g - g‖^p]` to `0` as `lam → ∞` for any
strongly progressive `g ∈ L^p([0, T] × Ω; E)` with `1 < p`. -/
theorem tendsto_integral_expSmooth_sub_rpow_prod {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 1 < p)
    {g : ℝ≥0 → Ω → E} (hg_prog : IsStronglyProgressiveOn ℱ T g)
    (hg_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T))
    (hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖g s.toNNReal ω‖ ^ p) P) :
    Tendsto (fun lam : ℝ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖expSmooth lam (fun r ↦ g r.toNNReal ω) s - g s.toNNReal ω‖ ^ p) ∂P) atTop (𝓝 0) := by
  have hp_pos : 0 < p := by linarith
  have hg_int1 (ω : Ω) : IntegrableOn (fun s : ℝ ↦ g s.toNNReal ω) (Icc (0 : ℝ) T) :=
    integrableOn_of_integrableOn_rpow hp (stronglyMeasurable_eval_of_progressive hg_prog ω)
      (hg_all ω)
  have hF_meas (lam : ℝ) : AEStronglyMeasurable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
      ‖expSmooth lam (fun r ↦ g r.toNNReal ω) s - g s.toNNReal ω‖ ^ p) P := by
    have hsm_prog := (isStronglyProgressiveOn_expSmooth lam hg_prog hg_int1).1
    have hdiff_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦
        ‖expSmooth lam (fun r ↦ g r.toNNReal ω) s - g s ω‖ ^ p) := fun t ht ↦
      (continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_stronglyMeasurable
        ((hsm_prog t ht).sub (hg_prog t ht))
    have h1 := ((hdiff_prog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
      (ℱ.le T)).aestronglyMeasurable (μ := P)
    refine h1.congr (Eventually.of_forall fun ω ↦ setIntegral_congr_fun measurableSet_Icc
      fun s hs ↦ by rw [Real.coe_toNNReal s hs.1])
  let B : Ω → ℝ := fun ω ↦ 2 ^ p * (2 * ∫ s in Icc (0 : ℝ) T, ‖g s.toNNReal ω‖ ^ p)
  have hB_int : Integrable B P := (hg_int.const_mul 2).const_mul (2 ^ p)
  have hdom_lim : Tendsto (fun lam : ℝ ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
      ‖expSmooth lam (fun r ↦ g r.toNNReal ω) s - g s.toNNReal ω‖ ^ p) ∂P)
      atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall hF_meas) ?_ hB_int ?_
    · refine eventually_atTop.mpr ⟨1, fun lam hlam ↦ Eventually.of_forall fun ω ↦ ?_⟩
      have hlam_pos : 0 < lam := by linarith
      have hcontr := integral_norm_expSmooth_rpow_le (NNReal.coe_nonneg T) hp.le hlam_pos
        (stronglyMeasurable_eval_of_progressive hg_prog ω) (hg_all ω)
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _)]
      have hdom_ω : IntegrableOn (fun s : ℝ ↦
          2 ^ p * (‖expSmooth lam (fun r ↦ g r.toNNReal ω) s‖ ^ p + ‖g s.toNNReal ω‖ ^ p))
          (Icc (0 : ℝ) T) := (hcontr.1.fun_add (hg_all ω)).const_mul (2 ^ p)
      have hsub_int_ω : IntegrableOn (fun s : ℝ ↦
          ‖expSmooth lam (fun r ↦ g r.toNNReal ω) s - g s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T) := by
        refine hdom_ω.mono'
          ((continuous_norm.rpow_const fun _ ↦ Or.inr hp_pos.le).comp_aestronglyMeasurable
            (((continuousOn_expSmooth (hg_int1 ω)).aestronglyMeasurable measurableSet_Icc).sub
              (stronglyMeasurable_eval_of_progressive hg_prog ω)))
          (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
          (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)
      have hle := setIntegral_mono_on hsub_int_ω hdom_ω measurableSet_Icc fun s _ ↦
        (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp_pos.le).trans
          (add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le)
      rw [integral_const_mul, integral_add hcontr.1 (hg_all ω)] at hle
      dsimp only [B]
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith [hcontr.2]) (by positivity))
    · exact Eventually.of_forall fun ω ↦
        tendsto_integral_norm_expSmooth_sub_rpow (NNReal.coe_nonneg T) hp.le
          (stronglyMeasurable_eval_of_progressive hg_prog ω) (hg_all ω)
  simpa using hdom_lim

/-- Energy estimate on the smoothed remainder
`R_λ(t) = e^{-λ t} ΔX₀ + ΔI(t) - expSmooth lam ΔI t`:
`2 lam E[∫_0^T ‖R_λ‖^2] ≤ E[‖ΔX₀‖^2] + E[∫_0^T ‖ΔZ‖_HS^2]`. -/
theorem smoothRemainder_energy_bound {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {e : HilbertBasis κ ℝ U} {T : ℝ≥0}
    {ΔX₀ : Ω → H} (hΔX₀_meas : StronglyMeasurable[ℱ 0] ΔX₀) (hΔX₀_lp : MemLp ΔX₀ 2 P)
    {ΔZ : ℝ≥0 → Ω → (U →L[ℝ] H)} {ΔI : ℝ≥0 → Ω → H}
    (hΔI : IsCylindricalHSWienerIntegral ℱ P β e T ΔZ ΔI)
    {lam : ℝ} (hlam : 0 < lam) :
    let R : ℝ≥0 → Ω → H := fun t ω ↦
      Real.exp (-lam * (t : ℝ)) • ΔX₀ ω + ΔI t ω - expSmooth lam (fun s ↦ ΔI s.toNNReal ω) t
    Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖R s.toNNReal ω‖ ^ 2) P ∧
      2 * lam * (∫ ω, (∫ s in Icc (0 : ℝ) T, ‖R s.toNNReal ω‖ ^ 2) ∂P) ≤
        (∫ ω, ‖ΔX₀ ω‖ ^ 2 ∂P) +
          ∫ ω, (∫ s in Icc (0 : ℝ) T, (ΔZ s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P := by
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let R : ℝ≥0 → Ω → H := fun t ω ↦
    Real.exp (-lam * (t : ℝ)) • ΔX₀ ω + ΔI t ω - expSmooth lam (fun s ↦ ΔI s.toNNReal ω) t
  have hΔI_int (ω : Ω) : IntegrableOn (fun s : ℝ ↦ ΔI s.toNNReal ω) (Icc (0 : ℝ) T) :=
    ((hΔI.hasContinuousSupMoment.continuousOn_path ω).comp continuous_real_toNNReal.continuousOn
      fun s (hs : s ∈ Icc (0 : ℝ) T) ↦ Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc
  have hW := isStronglyProgressiveOn_expSmooth lam
    hΔI.hasContinuousSupMoment.isStronglyProgressiveOn hΔI_int
  have hX0_prog : IsStronglyProgressiveOn ℱ T (fun t ω ↦ Real.exp (-lam * (t : ℝ)) • ΔX₀ ω) :=
    isStronglyProgressiveOn_of_continuousOn
      (fun t _ ↦ (hΔX₀_meas.mono (ℱ.mono zero_le)).const_smul _)
      (fun ω ↦ ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
        continuous_const).continuousOn)
  have hR_prog : IsStronglyProgressiveOn ℱ T R := fun t ht ↦
    ((hX0_prog t ht).add (hΔI.hasContinuousSupMoment.isStronglyProgressiveOn t ht)).sub (hW.1 t ht)
  have hR_cont (ω : Ω) : ContinuousOn (fun t ↦ R t ω) (Iic T) :=
    ((((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).smul
      continuous_const).continuousOn).add
      (hΔI.hasContinuousSupMoment.continuousOn_path ω)).sub (hW.2 ω)
  let bR : ℝ≥0 → Ω → H := fun t ω ↦ (-lam) • R t ω
  have hbR_prog : IsStronglyProgressiveOn ℱ T bR := fun t ht ↦ (hR_prog t ht).const_smul (-lam)
  have hbR_int (ω : Ω) : IntegrableOn (fun s : ℝ ↦ bR s.toNNReal ω) (Icc (0 : ℝ) T) :=
    (((hR_cont ω).comp continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
      Real.toNNReal_le_iff_le_coe.mpr hs.2).integrableOn_Icc).smul (-lam)
  have hrep (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) :
      R t ω = ΔX₀ ω + (∫ s in Icc (0 : ℝ) t, bR s.toNNReal ω) + ΔI t ω := by
    have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht_mem.2
    have h1_int : IntegrableOn (fun s : ℝ ↦ (lam * Real.exp (-lam * s)) • ΔX₀ ω)
        (Icc (0 : ℝ) t) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ (lam * Real.exp (-lam * s)) • ΔX₀ ω).continuousOn)
        |>.integrableOn_Icc
    have h2_int : IntegrableOn (fun s : ℝ ↦
        lam • (ΔI s.toNNReal ω - expSmooth lam (fun r ↦ ΔI r.toNNReal ω) s)) (Icc (0 : ℝ) t) :=
      (((hΔI_int ω).mono_set hsub).sub
        ((continuousOn_expSmooth (hΔI_int ω)).mono hsub).integrableOn_Icc).smul lam
    have hsplit : (∫ s in Icc (0 : ℝ) t, bR s.toNNReal ω) =
        -(∫ s in Icc (0 : ℝ) t, (lam * Real.exp (-lam * s)) • ΔX₀ ω) -
        (∫ s in Icc (0 : ℝ) t,
          lam • (ΔI s.toNNReal ω - expSmooth lam (fun r ↦ ΔI r.toNNReal ω) s)) := by
      have hsub_i := integral_sub h1_int.fun_neg h2_int
      rw [integral_neg] at hsub_i
      rw [← hsub_i]
      refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
      simp only [bR, R, Real.coe_toNNReal s hs.1]
      module
    have hT1 : (∫ s in Icc (0 : ℝ) t, (lam * Real.exp (-lam * s)) • ΔX₀ ω) =
        (1 - Real.exp (-lam * (t : ℝ))) • ΔX₀ ω := by
      rw [integral_smul_const]
      simpa [sub_zero] using
        congrArg (· • ΔX₀ ω) (integral_exp_mul_right_Icc hlam (NNReal.coe_nonneg t))
    have hT2 : (∫ s in Icc (0 : ℝ) t,
        lam • (ΔI s.toNNReal ω - expSmooth lam (fun r ↦ ΔI r.toNNReal ω) s)) =
        expSmooth lam (fun r ↦ ΔI r.toNNReal ω) t :=
      integral_expSmooth_sub hlam ht_mem (hΔI_int ω)
    rw [hsplit, hT1, hT2, sub_smul, one_smul]
    dsimp only [R]; abel
  have hdrift_le : ∀ᵐ ω ∂P, ∀ t ≤ T,
      ∫ s in Icc (0 : ℝ) t, ⟪bR s.toNNReal ω, R s.toNNReal ω⟫_ℝ ≤ (0 : ℝ) :=
    Eventually.of_forall fun ω t _ ↦
      setIntegral_nonpos measurableSet_Icc fun s _ ↦ by
        dsimp only [bR]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖R s.toNNReal ω‖]
  have hR_sup : HasContinuousSupMoment ℱ P T 2 R :=
    (hasContinuousSupMoment_of_hilbert_semimartingale hβ hΔX₀_meas hΔX₀_lp hR_prog hR_cont
      hbR_prog (Eventually.of_forall hbR_int) hΔI (Eventually.of_forall hrep)
      (Eventually.of_forall fun _ ↦ le_rfl) (integrable_const (0 : ℝ)) hdrift_le).1
  have hR2_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖R s.toNNReal ω‖ ^ 2) P := by
    have hprog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖R s ω‖ ^ 2) := fun r hr ↦
      (continuous_norm.pow 2).comp_stronglyMeasurable (hR_prog r hr)
    have hsm := ((hprog.stronglyMeasurable_setIntegral_Icc le_rfl).mono
      (ℱ.le T)).aestronglyMeasurable (μ := P)
    have hsup_int : Integrable (fun ω ↦
        (T : ℝ) * (sSup ((fun t : ℝ≥0 ↦ ‖R t ω‖) '' Iic T)) ^ 2) P :=
      (hR_sup.memLp_sSup_norm.norm.integrable_sq.congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs])).const_mul (T : ℝ)
    refine hsup_int.mono' hsm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
    have hcomp : IsCompact (Iic T) := by rw [← Set.Icc_bot]; exact isCompact_Icc
    have hbdd : BddAbove ((fun t : ℝ≥0 ↦ ‖R t ω‖) '' Iic T) :=
      (hcomp.image_of_continuousOn (hR_cont ω).norm).bddAbove
    have hle := setIntegral_mono_on (μ := volume)
      (((hR_cont ω).comp continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
        Real.toNNReal_le_iff_le_coe.mpr hs.2).norm.pow 2).integrableOn_Icc
      (continuousOn_const (c := (sSup ((fun t : ℝ≥0 ↦ ‖R t ω‖) '' Iic T)) ^ 2)).integrableOn_Icc
        measurableSet_Icc fun s hs ↦ by
        have hmem : ‖R s.toNNReal ω‖ ∈ (fun t : ℝ≥0 ↦ ‖R t ω‖) '' Iic T :=
          ⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hs.2, rfl⟩
        exact pow_le_pow_left₀ (norm_nonneg _) (le_csSup hbdd hmem) 2
    simpa [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg T),
      smul_eq_mul] using hle
  have hbR_abs_int : Integrable
      (fun ω ↦ ∫ s in Icc (0 : ℝ) T, |⟪bR s.toNNReal ω, R s.toNNReal ω⟫_ℝ|) P := by
    refine (hR2_int.const_mul lam).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    dsimp only [bR]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, abs_mul, abs_neg,
      abs_of_nonneg hlam.le, abs_of_nonneg (sq_nonneg _)]
  have hR0 (ω : Ω) : R 0 ω = ΔX₀ ω := by simp [R, expSmooth_zero, hΔI.eval_zero ω]
  have hid := integral_norm_sq_hilbert hβ le_rfl hR_sup hbR_prog (Eventually.of_forall hbR_int)
    hbR_abs_int hΔI (Eventually.of_forall fun ω r hr ↦ by rw [hR0 ω]; exact hrep ω r hr)
  simp_rw [hR0] at hid
  have hneg : (∫ ω, (∫ s in Icc (0 : ℝ) T, ⟪bR s.toNNReal ω, R s.toNNReal ω⟫_ℝ) ∂P) =
      -(lam * ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖R s.toNNReal ω‖ ^ 2) ∂P) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
    dsimp only [bR]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  rw [hneg] at hid
  have hRT_nn : 0 ≤ ∫ ω, ‖R T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  exact ⟨hR2_int, by linarith⟩

end SmoothHelpers

end ProbabilityTheory
