module

public import PaperLib.Probability.JumpDirichletHeatKernel.StableExitLaw
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Canonical Killed Stable Heat Kernel

This module defines the killed Dirichlet transition density `ProbabilityTheory.stableKilledKernel`
on open sets $D \subseteq \mathbb{R}^d$ via the Dynkin–Hunt first-exit subtraction formula,
and proves the killed transition law, nonnegativity, ambient domination, domain monotonicity,
time-and-right continuity, measurability, and the Chapman–Kolmogorov semigroup identity.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Function

namespace ProbabilityTheory

@[expose] public section

section KilledKernelDef

/-- Canonical killed transition density $p_D(t, x, y)$ of the isotropic $\alpha$-stable
$\alpha = 2$) process on open sets $D \subseteq \mathbb{R}^d$, extended by $0$ outside
$(0, \infty) \times D \times D$ and on non-open sets. -/
noncomputable def stableKilledKernel (d : ℕ) (α : ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  @ite _ (IsOpen D ∧ 0 < t ∧ x ∈ D ∧ y ∈ D) (Classical.propDecidable _)
    (isotropicStableKernel d α t x y -
      ∫ ω in {ω | stableExitTime d α D ω < ENNReal.ofReal t},
        isotropicStableKernel d α (t - (stableExitTime d α D ω).toReal)
          (stablePathEval d α (stableExitTime d α D ω).toReal ω) y
        ∂(stablePathMeasure d α x))
    0

/-- Unfolding of `stableKilledKernel` on $(0, \infty) \times D \times D$ for open $D$. -/
lemma stableKilledKernel_of_mem (d : ℕ) (α : ℝ) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) {t : ℝ} (ht : 0 < t) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (hy : y ∈ D) :
    stableKilledKernel d α D t x y =
      isotropicStableKernel d α t x y -
        ∫ ω in {ω | stableExitTime d α D ω < ENNReal.ofReal t},
          isotropicStableKernel d α (t - (stableExitTime d α D ω).toReal)
            (stablePathEval d α (stableExitTime d α D ω).toReal ω) y
          ∂(stablePathMeasure d α x) := by
  classical
  simp [stableKilledKernel, hD, ht, hx, hy]

/-- `stableKilledKernel` vanishes identically on non-open sets. -/
@[simp]
lemma stableKilledKernel_of_not_isOpen (d : ℕ) (α : ℝ) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : ¬ IsOpen D) : stableKilledKernel d α D = 0 := by
  classical
  ext t x y
  simp [stableKilledKernel, hD]

/-- `stableKilledKernel` vanishes for nonpositive times $t \le 0$. -/
@[simp]
lemma stableKilledKernel_of_nonpos (d : ℕ) (α : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    {t : ℝ} (ht : t ≤ 0) (x y : EuclideanSpace ℝ (Fin d)) :
    stableKilledKernel d α D t x y = 0 := by
  classical
  simp [stableKilledKernel, not_lt.mpr ht]

/-- `stableKilledKernel` vanishes when either spatial argument lies outside $D$. -/
@[simp]
lemma stableKilledKernel_of_notMem (d : ℕ) (α : ℝ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ∉ D ∨ y ∉ D) :
    stableKilledKernel d α D t x y = 0 := by
  classical
  rcases hxy with hx | hy
  · simp [stableKilledKernel, hx]
  · simp [stableKilledKernel, hy]

end KilledKernelDef

section Helpers

lemma measurable_of_continuousOn_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    (hc : ContinuousOn f U) (hz : ∀ x, x ∉ U → f x = 0) : Measurable f := by
  classical
  refine measurable_of_isOpen fun V hV ↦ ?_
  have heq : f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, hz x hx]
  rw [heq]
  refine MeasurableSet.union (hc.isOpen_inter_preimage hU hV).measurableSet ?_
  split_ifs
  · exact hU.measurableSet.compl
  · exact MeasurableSet.empty

private lemma le_of_setIntegral_le_of_continuousOn {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hint : ∀ r > 0, Metric.ball y r ⊆ U →
      (∫ z in Metric.ball y r, f z) ≤ ∫ z in Metric.ball y r, g z) :
    f y ≤ g y := by
  by_contra hlt
  rw [not_le] at hlt
  set ε : ℝ := (f y - g y) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hfg : ContinuousAt (fun z ↦ f z - g z) y :=
    (hf.continuousAt (hU.mem_nhds hy)).sub (hg.continuousAt (hU.mem_nhds hy))
  have hev := hfg.tendsto.eventually (Ioi_mem_nhds (by dsimp [ε]; linarith : ε < f y - g y))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := hev
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.isOpen_iff.mp hU y hy
  set r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hcb_U : Metric.closedBall y r ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith [min_le_right r₁ r₂])).trans hr₂_sub
  have hball_U : Metric.ball y r ⊆ U := Metric.ball_subset_closedBall.trans hcb_U
  have hf_int : IntegrableOn f (Metric.ball y r) volume :=
    ((hf.mono hcb_U).integrableOn_compact (isCompact_closedBall y r)).mono_set
      Metric.ball_subset_closedBall
  have hg_int : IntegrableOn g (Metric.ball y r) volume :=
    ((hg.mono hcb_U).integrableOn_compact (isCompact_closedBall y r)).mono_set
      Metric.ball_subset_closedBall
  have hvol_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball y r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  have hge : (∫ z in Metric.ball y r, g z) +
        ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball y r) ≤
      ∫ z in Metric.ball y r, f z := by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ ε) (Metric.ball y r) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    calc (∫ z in Metric.ball y r, g z) +
          ε * (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball y r)
        = (∫ z in Metric.ball y r, g z) + ∫ _ in Metric.ball y r, ε := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ∫ z in Metric.ball y r, (g z + ε) := (integral_add hg_int hconst).symm
      _ ≤ ∫ z in Metric.ball y r, f z := by
            refine setIntegral_mono_on (hg_int.add hconst) hf_int Metric.isOpen_ball.measurableSet
              fun z hz ↦ ?_
            have hdist : dist z y < r₁ :=
              lt_of_lt_of_le (Metric.mem_ball.mp hz) (by dsimp [r]; linarith [min_le_left r₁ r₂])
            have := hr₁_sub hdist
            linarith
  have hle := hint r hr hball_U
  nlinarith

private lemma measurable_uncurry_of_measurable_left_continuousOn_right {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hzero : ∀ x y, (x ∉ D ∨ y ∉ D) → f x y = 0)
    (hm : ∀ y, Measurable (fun x ↦ f x y))
    (hc : ∀ x ∈ D, ContinuousOn (f x) D) :
    Measurable (Function.uncurry f) := by
  let idx : ℕ → EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) :=
    fun n y j ↦ ⌊(2 : ℝ) ^ n * y j⌋
  let pt : ℕ → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) :=
    fun n k ↦ WithLp.toLp 2 (fun j ↦ (k j : ℝ) / (2 : ℝ) ^ n)
  let fn : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n q ↦ (D ×ˢ D).indicator (fun p ↦ f p.1 (pt n (idx n p.2))) q
  have hidx_m : ∀ n, Measurable (idx n) := fun n ↦
    measurable_pi_iff.mpr fun j ↦
      Int.measurable_floor.comp (measurable_const.mul (EuclideanSpace.proj j).continuous.measurable)
  have hfn_m : ∀ n, Measurable (fn n) := by
    intro n
    refine Measurable.indicator ?_ (hD.measurableSet.prod hD.measurableSet)
    intro S hS
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          f p.1 (pt n (idx n p.2))) ⁻¹' S =
        ⋃ k : Fin d → ℤ, ((fun x ↦ f x (pt n k)) ⁻¹' S) ×ˢ (idx n ⁻¹' {k}) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h ↦ ⟨idx n y, h, rfl⟩, fun ⟨k, h1, h2⟩ ↦ h2 ▸ h1⟩
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦
      (hm (pt n k) hS).prod (hidx_m n (MeasurableSet.singleton k))
  have hpt_tendsto : ∀ y : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ pt n (idx n y)) atTop (𝓝 y) := by
    intro y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ n : ℕ, ‖pt n (idx n y) - y‖ ≤ Real.sqrt (d : ℝ) * (1 / 2 : ℝ) ^ n := by
      intro n
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [EuclideanSpace.norm_eq]
      have hcoord : ∀ j : Fin d, ‖(pt n (idx n y) - y) j‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by
        intro j
        have hfl := Int.floor_le ((2 : ℝ) ^ n * y j)
        have hlt := Int.lt_floor_add_one ((2 : ℝ) ^ n * y j)
        have habs : |(idx n y j : ℝ) / (2 : ℝ) ^ n - y j| ≤ (1 / 2 : ℝ) ^ n := by
          rw [abs_le]
          have hinv : (1 / 2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n := by rw [one_div, inv_pow, one_div]
          rw [hinv, div_sub' h2pos.ne', ← neg_div, div_le_div_iff_of_pos_right h2pos,
            div_le_div_iff_of_pos_right h2pos]
          dsimp only [idx]
          constructor <;> linarith
        simpa [pt, Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg ((idx n y j : ℝ) /
          (2 : ℝ) ^ n - y j), habs]) habs
      have hsum : ∑ j : Fin d, ‖(pt n (idx n y) - y) j‖ ^ 2 ≤
          (d : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by
        calc ∑ j : Fin d, ‖(pt n (idx n y) - y) j‖ ^ 2
            ≤ ∑ _j : Fin d, ((1 / 2 : ℝ) ^ n) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
          _ = (d : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2 := by simp
      calc Real.sqrt (∑ j : Fin d, ‖(pt n (idx n y) - y) j‖ ^ 2)
          ≤ Real.sqrt ((d : ℝ) * ((1 / 2 : ℝ) ^ n) ^ 2) := Real.sqrt_le_sqrt hsum
        _ = Real.sqrt (d : ℝ) * (1 / 2 : ℝ) ^ n := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    have hlim : Tendsto (fun n : ℕ ↦ Real.sqrt (d : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt (d : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le hlim
  refine measurable_of_tendsto_metrizable hfn_m (tendsto_pi_nhds.mpr fun ⟨x, y⟩ ↦ ?_)
  by_cases hxy : (x, y) ∈ D ×ˢ D
  · have hfn_eq : ∀ n, fn n (x, y) = f x (pt n (idx n y)) := fun n ↦
      Set.indicator_of_mem hxy (fun p ↦ f p.1 (pt n (idx n p.2)))
    simp_rw [hfn_eq]
    exact ((hc x hxy.1).continuousAt (hD.mem_nhds hxy.2)).tendsto.comp (hpt_tendsto y)
  · have hfn_eq : ∀ n, fn n (x, y) = 0 := fun n ↦
      Set.indicator_of_notMem hxy (fun p ↦ f p.1 (pt n (idx n p.2)))
    have hnot : x ∉ D ∨ y ∉ D := by
      by_contra hall
      push Not at hall
      exact hxy ⟨hall.1, hall.2⟩
    simp_rw [hfn_eq, Function.uncurry, hzero x y hnot]
    exact tendsto_const_nhds

end Helpers

section KilledTransitionLaw

/-- Killed transition law for `stableKilledKernel`: for every open $D$, Borel $B \subseteq D$,
$t > 0$, and $x \in \mathbb{R}^d$,
$\mathbb{P}_x(\tau_D > t,\, X_t \in B) = \int_B p_D(t, x, y)\,dy$. -/
theorem stablePathMeasure_killed_transition_law {d : ℕ} {α t : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (ht : 0 < t) {D B : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hB : MeasurableSet B)
    (hBD : B ⊆ D) (x : EuclideanSpace ℝ (Fin d)) :
    (stablePathMeasure d α x).real
        {ω | ENNReal.ofReal t < stableExitTime d α D ω ∧ stablePathEval d α t ω ∈ B} =
      ∫ y in B, stableKilledKernel d α D t x y := by
  by_cases hx : x ∈ D
  · let μ := stablePathMeasure d α x
    let τ := stableExitTime d α D
    let f : StablePathSpace d → EuclideanSpace ℝ (Fin d) → ℝ := fun ω y ↦
      {ω | τ ω < ENNReal.ofReal t}.indicator
        (fun ω ↦ isotropicStableKernel d α (t - (τ ω).toReal)
          (stablePathEval d α (τ ω).toReal ω) y) ω
    have hτ_m : Measurable τ := measurable_stableExitTime d α D
    have heval_m : Measurable (fun ω ↦ stablePathEval d α (τ ω).toReal ω) :=
      (measurable_uncurry_stablePathEval d α).comp (hτ_m.ennreal_toReal.prodMk measurable_id)
    have hf_m : Measurable (Function.uncurry f) := by
      have hker : Measurable (fun q : StablePathSpace d × EuclideanSpace ℝ (Fin d) ↦
          isotropicStableKernel d α (t - (τ q.1).toReal)
            (stablePathEval d α (τ q.1).toReal q.1) q.2) :=
        (measurable_isotropicStableKernel hα0 hα2).comp
          ((measurable_const.sub (hτ_m.ennreal_toReal.comp measurable_fst)).prodMk
            ((heval_m.comp measurable_fst).prodMk measurable_snd))
      have heq : Function.uncurry f = {q : StablePathSpace d × EuclideanSpace ℝ (Fin d) |
          τ q.1 < ENNReal.ofReal t}.indicator (fun q ↦
            isotropicStableKernel d α (t - (τ q.1).toReal)
              (stablePathEval d α (τ q.1).toReal q.1) q.2) := by
        ext ⟨ω, y⟩
        by_cases hω : τ ω < ENNReal.ofReal t <;> simp [Function.uncurry, f, hω]
      rw [heq]
      exact hker.indicator (measurableSet_lt (hτ_m.comp measurable_fst) measurable_const)
    have hf_nn : ∀ ω y, 0 ≤ f ω y := fun ω y ↦
      Set.indicator_nonneg (fun _ _ ↦ isotropicStableKernel_nonneg α _ _ _) ω
    have hswap : (∫⁻ ω, (∫⁻ y in B, ENNReal.ofReal (f ω y)) ∂μ) =
        ∫⁻ y in B, (∫⁻ ω, ENNReal.ofReal (f ω y) ∂μ) :=
      lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hf_m).aemeasurable
    have hLHS_inner : ∀ ω, (∫⁻ y in B, ENNReal.ofReal (f ω y)) =
        ENNReal.ofReal (∫ y in B, f ω y) := by
      intro ω
      by_cases hω : τ ω < ENNReal.ofReal t
      · have hpos : 0 < t - (τ ω).toReal :=
          sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal hω)
        have hint : IntegrableOn (f ω) B volume := by
          have heq : f ω = fun y ↦ isotropicStableKernel d α (t - (τ ω).toReal)
              (stablePathEval d α (τ ω).toReal ω) y := by
            ext y; simp [f, hω]
          rw [heq]
          exact (integrable_isotropicStableKernel hα0 hα2 hpos _).integrableOn
        exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (hf_nn ω))).symm
      · have heq : f ω = 0 := by ext y; simp [f, hω]
        simp [heq]
    have hLHS_int : Integrable (fun ω ↦ ∫ y in B, f ω y) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (hf_m.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg (hf_nn ω))]
      by_cases hω : τ ω < ENNReal.ofReal t
      · have hpos : 0 < t - (τ ω).toReal := sub_pos.mpr (ENNReal.toReal_lt_of_lt_ofReal hω)
        have heq : f ω = fun y ↦ isotropicStableKernel d α (t - (τ ω).toReal)
            (stablePathEval d α (τ ω).toReal ω) y := by ext y; simp [f, hω]
        rw [heq]
        exact setIntegral_isotropicStableKernel_le_one hα0 hα2 hpos B _
      · have heq : f ω = 0 := by ext y; simp [f, hω]
        simp [heq]
    have hLHS_eq : (∫⁻ ω, (∫⁻ y in B, ENNReal.ofReal (f ω y)) ∂μ) =
        ENNReal.ofReal (μ.real {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B}) := by
      simp_rw [hLHS_inner]
      rw [← ofReal_integral_eq_lintegral_ofReal hLHS_int
        (ae_of_all _ fun ω ↦ integral_nonneg (hf_nn ω))]
      congr 1
      have hsm := stablePathMeasure_strongMarkov_fixedTime hα0 hα2 ht
        (isStableStoppingTime_stableExitTime d α D) hB x
      rw [hsm, ← integral_indicator (measurableSet_lt hτ_m measurable_const)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : τ ω < ENNReal.ofReal t
      · simp [f, hω, τ]
      · simp [f, hω, τ]
    let rD : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∫ ω, f ω y ∂μ
    have hrD_m : Measurable rD := hf_m.stronglyMeasurable.integral_prod_left.measurable
    have hrD_nn : ∀ y, 0 ≤ rD y := fun y ↦ integral_nonneg fun ω ↦ hf_nn ω y
    have hRHS_inner : ∀ y ∈ B, (∫⁻ ω, ENNReal.ofReal (f ω y) ∂μ) = ENNReal.ofReal (rD y) := by
      intro y hy
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD y (hBD hy)
      obtain ⟨C, hC_pos, hC⟩ := exists_isotropicStableKernel_offDiag_le (d := d) hα0 hα2 hr
      have hint : Integrable (fun ω ↦ f ω y) μ := by
        refine (integrable_const C).mono'
          (hf_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
        filter_upwards [stableExitTime_ae_eval_notMem hα0 hα2 hD x] with ω hnot
        rw [Real.norm_of_nonneg (hf_nn ω y)]
        by_cases hω : τ ω < ENNReal.ofReal t
        · simp only [f, Set.indicator_of_mem (show ω ∈ {ω | τ ω < ENNReal.ofReal t} from hω)]
          have hnotD : stablePathEval d α (τ ω).toReal ω ∉ D :=
            hnot (lt_trans hω ENNReal.ofReal_lt_top)
          have hdist : r ≤ ‖stablePathEval d α (τ ω).toReal ω - y‖ := by
            by_contra hlt
            rw [not_le] at hlt
            exact hnotD (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
          exact hC _ _ _ hdist
        · simp only [f, Set.indicator_of_notMem (show ω ∉ {ω | τ ω < ENNReal.ofReal t} from hω)]
          exact hC_pos.le
      exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ hf_nn ω y)).symm
    have hrD_lint : (∫⁻ y in B, ENNReal.ofReal (rD y)) =
        ENNReal.ofReal (μ.real {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B}) := by
      rw [← hLHS_eq, hswap]
      exact setLIntegral_congr_fun hB fun y hy ↦ (hRHS_inner y hy).symm
    have hrD_int : IntegrableOn rD B volume := by
      refine ⟨hrD_m.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (∫⁻ y in B, ‖rD y‖ₑ) = ∫⁻ y in B, ENNReal.ofReal (rD y) :=
        lintegral_congr fun y ↦ Real.eNorm_eq_ofReal (hrD_nn y)
      rw [heq, hrD_lint]
      exact ENNReal.ofReal_lt_top
    have hrD_eq : (∫ y in B, rD y) =
        μ.real {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B} := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hrD_int (ae_of_all _ hrD_nn)
      rw [hrD_lint] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hrD_nn) measureReal_nonneg).mp h1
    have hker_eq : ∀ y ∈ B, stableKilledKernel d α D t x y =
        isotropicStableKernel d α t x y - rD y := by
      intro y hy
      rw [stableKilledKernel_of_mem d α hD ht hx (hBD hy)]
      congr 1
      dsimp only [rD, f]
      rw [integral_indicator (measurableSet_lt hτ_m measurable_const)]
    rw [setIntegral_congr_fun hB hker_eq,
      integral_sub (integrable_isotropicStableKernel hα0 hα2 ht x).integrableOn hrD_int,
      ← stablePathMeasure_eval_law hα0 hα2 ht hB x, hrD_eq]
    have hdisj : Disjoint
        {ω | ENNReal.ofReal t < τ ω ∧ stablePathEval d α t ω ∈ B}
        {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B} :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ not_lt.mpr h1.1.le h2.1
    have hpart : {ω | stablePathEval d α t ω ∈ B} =ᵐ[μ]
        ({ω | ENNReal.ofReal t < τ ω ∧ stablePathEval d α t ω ∈ B} ∪
          {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B}) := by
      filter_upwards [stableExitTime_ae_eval_notMem hα0 hα2 hD x] with ω hnot
      change (stablePathEval d α t ω ∈ B) ↔
        ((ENNReal.ofReal t < τ ω ∧ stablePathEval d α t ω ∈ B) ∨
          (τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B))
      refine ⟨fun hmemB ↦ ?_, fun h ↦ h.elim And.right And.right⟩
      rcases lt_trichotomy (τ ω) (ENNReal.ofReal t) with hlt | heq | hgt
      · exact Or.inr ⟨hlt, hmemB⟩
      · exfalso
        dsimp only [τ] at heq
        have hnotD := hnot (heq ▸ ENNReal.ofReal_lt_top)
        rw [heq, ENNReal.toReal_ofReal ht.le] at hnotD
        exact hnotD (hBD hmemB)
      · exact Or.inl ⟨hgt, hmemB⟩
    have hm1 : MeasurableSet {ω | ENNReal.ofReal t < τ ω ∧ stablePathEval d α t ω ∈ B} :=
      (measurableSet_lt measurable_const hτ_m).inter (measurable_stablePathEval d α t hB)
    have hm2 : MeasurableSet {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B} :=
      (measurableSet_lt hτ_m measurable_const).inter (measurable_stablePathEval d α t hB)
    have hsum : μ.real {ω | stablePathEval d α t ω ∈ B} =
        μ.real {ω | ENNReal.ofReal t < τ ω ∧ stablePathEval d α t ω ∈ B} +
          μ.real {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α t ω ∈ B} := by
      rw [measureReal_congr hpart, measureReal_union hdisj hm2]
    linarith
  · have hLHS : (stablePathMeasure d α x).real
        {ω | ENNReal.ofReal t < stableExitTime d α D ω ∧ stablePathEval d α t ω ∈ B} = 0 := by
      have hemp : {ω | ENNReal.ofReal t < stableExitTime d α D ω ∧ stablePathEval d α t ω ∈ B} =ᵐ[
          stablePathMeasure d α x] (∅ : Set (StablePathSpace d)) := by
        filter_upwards [stableExitTime_eq_zero_of_notMem_ae hα0 hα2 hD hx] with ω h0
        change (ENNReal.ofReal t < stableExitTime d α D ω ∧ stablePathEval d α t ω ∈ B) ↔ False
        simp [h0]
      rw [measureReal_congr hemp, measureReal_empty]
    have hRHS : (∫ y in B, stableKilledKernel d α D t x y) = 0 := by
      simp [stableKilledKernel_of_notMem d α D t (Or.inl hx)]
    rw [hLHS, hRHS]

end KilledTransitionLaw

section TimeRightContinuityAndBasic

/-- Continuity of $(t, y) \mapsto p_D(t, x, y)$ on $(0, \infty) \times D$ for fixed $x \in D$. -/
theorem continuousOn_stableKilledKernel_time_right {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      stableKilledKernel d α D q.1 x q.2) (Ioi 0 ×ˢ D) := by
  intro ⟨t₀, y₀⟩ ⟨ht₀, hy₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  let μ := stablePathMeasure d α x
  let τ := stableExitTime d α D
  have hτ_m : Measurable τ := measurable_stableExitTime d α D
  have heval_m : Measurable (fun ω ↦ stablePathEval d α (τ ω).toReal ω) :=
    (measurable_uncurry_stablePathEval d α).comp (hτ_m.ennreal_toReal.prodMk measurable_id)
  let g : ℝ × EuclideanSpace ℝ (Fin d) → StablePathSpace d → ℝ := fun q ω ↦
    {ω | τ ω < ENNReal.ofReal q.1}.indicator
      (fun ω ↦ isotropicStableKernel d α (q.1 - (τ ω).toReal)
        (stablePathEval d α (τ ω).toReal ω) q.2) ω
  have heq_nhds : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ stableKilledKernel d α D q.1 x q.2) =ᶠ[
      𝓝 (t₀, y₀)] fun q ↦ isotropicStableKernel d α q.1 x q.2 - ∫ ω, g q ω ∂μ := by
    filter_upwards [(isOpen_Ioi.prod hD).mem_nhds ⟨ht₀, hy₀⟩] with ⟨t, y⟩ ⟨ht, hy⟩
    rw [stableKilledKernel_of_mem d α hD ht hx hy]
    congr 1
    exact (integral_indicator (measurableSet_lt hτ_m measurable_const)).symm
  rw [continuousAt_congr heq_nhds]
  have hp_cont : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      isotropicStableKernel d α q.1 x q.2) (t₀, y₀) := by
    have h1 := (continuousOn_isotropicStableKernel (d := d) hα0 hα2).continuousAt
      ((isOpen_Ioi.prod (isOpen_univ.prod isOpen_univ)).mem_nhds
        (x := (t₀, x, y₀)) ⟨ht₀, trivial, trivial⟩)
    exact ContinuousAt.comp (x := (t₀, y₀))
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (q.1, x, q.2)) h1
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousAt
  refine hp_cont.sub ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD y₀ hy₀
  obtain ⟨C, hC_pos, hC⟩ := exists_isotropicStableKernel_offDiag_le (d := d) hα0 hα2 (half_pos hr)
  let N : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioi (t₀ / 2) ×ˢ Metric.ball y₀ (r / 2)
  have hN_nhds : N ∈ 𝓝 (t₀, y₀) :=
    (isOpen_Ioi.prod Metric.isOpen_ball).mem_nhds
      ⟨half_lt_self ht₀, Metric.mem_ball_self (half_pos hr)⟩
  refine continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · refine Eventually.of_forall fun ⟨t, y⟩ ↦ ?_
    have hm : Measurable (fun ω ↦ isotropicStableKernel d α (t - (τ ω).toReal)
        (stablePathEval d α (τ ω).toReal ω) y) :=
      (measurable_isotropicStableKernel hα0 hα2).comp
        ((measurable_const.sub hτ_m.ennreal_toReal).prodMk (heval_m.prodMk measurable_const))
    exact (hm.indicator (measurableSet_lt hτ_m measurable_const)).aestronglyMeasurable
  · filter_upwards [hN_nhds] with ⟨t, y⟩ ⟨_, hy_ball⟩
    filter_upwards [stableExitTime_ae_eval_notMem hα0 hα2 hD x] with ω hnot
    by_cases hω : τ ω < ENNReal.ofReal t
    · simp only [g, Set.indicator_of_mem (show ω ∈ {ω | τ ω < ENNReal.ofReal t} from hω),
        Real.norm_of_nonneg (isotropicStableKernel_nonneg α _ _ _)]
      have hnotD : stablePathEval d α (τ ω).toReal ω ∉ D :=
        hnot (lt_trans hω ENNReal.ofReal_lt_top)
      have hge_r : r ≤ ‖stablePathEval d α (τ ω).toReal ω - y₀‖ := by
        by_contra hlt
        rw [not_le] at hlt
        exact hnotD (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
      have hy_dist : ‖y - y₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
      have htri : ‖stablePathEval d α (τ ω).toReal ω - y₀‖ ≤
          ‖stablePathEval d α (τ ω).toReal ω - y‖ + ‖y - y₀‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (stablePathEval d α (τ ω).toReal ω - y) (y - y₀)
      exact hC _ _ _ (by linarith)
    · simp only [g, Set.indicator_of_notMem (show ω ∉ {ω | τ ω < ENNReal.ofReal t} from hω),
        norm_zero]
      exact hC_pos.le
  · filter_upwards [stableExitTime_ae_eval_notMem hα0 hα2 hD x] with ω hnot
    by_cases htop : τ ω = ⊤
    · have hzero : (fun q ↦ g q ω) =ᶠ[𝓝 (t₀, y₀)] 0 := by
        filter_upwards [hN_nhds] with ⟨t, y⟩ _
        have hnotlt : ¬ τ ω < ENNReal.ofReal t := by rw [htop]; exact not_lt.mpr le_top
        simp [g, hnotlt]
      rw [continuousAt_congr hzero]
      exact continuousAt_const
    · have hlt_top : τ ω < ⊤ := lt_top_iff_ne_top.mpr htop
      have hnotD : stablePathEval d α (τ ω).toReal ω ∉ D := hnot hlt_top
      have hne : stablePathEval d α (τ ω).toReal ω ≠ y₀ := fun heq ↦ hnotD (heq ▸ hy₀)
      have heq_g : (fun q ↦ g q ω) =ᶠ[𝓝 (t₀, y₀)] fun q ↦
          isotropicStableKernel d α (q.1 - (τ ω).toReal)
            (stablePathEval d α (τ ω).toReal ω) q.2 := by
        filter_upwards [hN_nhds] with ⟨t, y⟩ ⟨ht_half, _⟩
        have ht_pos : 0 < t := lt_trans (half_pos ht₀) ht_half
        by_cases hω : τ ω < ENNReal.ofReal t
        · simp [g, hω]
        · simp only [g, Set.indicator_of_notMem (show ω ∉ {ω | τ ω < ENNReal.ofReal t} from hω)]
          have hle_t : t ≤ (τ ω).toReal := by
            have h1 := ENNReal.toReal_mono htop (not_lt.mp hω)
            rwa [ENNReal.toReal_ofReal ht_pos.le] at h1
          exact (isotropicStableKernel_of_nonpos α (sub_nonpos.mpr hle_t) _ _).symm
      rw [continuousAt_congr heq_g]
      have hopen_off : IsOpen ((Set.univ : Set ℝ) ×ˢ
          {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 ≠ p.2}) :=
        isOpen_univ.prod (isOpen_ne_fun continuous_fst continuous_snd)
      have hcont := (continuousOn_isotropicStableKernel_offDiag (d := d) hα0 hα2).continuousAt
        (hopen_off.mem_nhds
          (x := (t₀ - (τ ω).toReal, stablePathEval d α (τ ω).toReal ω, y₀)) ⟨trivial, hne⟩)
      exact ContinuousAt.comp (x := (t₀, y₀))
        (f := fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (q.1 - (τ ω).toReal, stablePathEval d α (τ ω).toReal ω, q.2))
        hcont ((continuous_fst.sub continuous_const).prodMk
          (continuous_const.prodMk continuous_snd)).continuousAt

/-- Nonnegativity of `stableKilledKernel`. -/
theorem stableKilledKernel_nonneg {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ stableKilledKernel d α D t x y := by
  by_cases hD : IsOpen D
  · by_cases ht : 0 < t
    · by_cases hx : x ∈ D
      · by_cases hy : y ∈ D
        · have hc : ContinuousOn (fun z ↦ stableKilledKernel d α D t x z) D :=
            (continuousOn_stableKilledKernel_time_right hα0 hα2 hD hx).comp
              (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨ht, hz⟩
          refine le_of_setIntegral_le_of_continuousOn hD hy continuousOn_const hc fun r _ hsub ↦ ?_
          rw [integral_zero, ← stablePathMeasure_killed_transition_law hα0 hα2 ht hD
            Metric.isOpen_ball.measurableSet hsub x]
          exact measureReal_nonneg
        · rw [stableKilledKernel_of_notMem d α D t (Or.inr hy)]
      · rw [stableKilledKernel_of_notMem d α D t (Or.inl hx)]
    · rw [stableKilledKernel_of_nonpos d α D (not_lt.mp ht)]
  · rw [stableKilledKernel_of_not_isOpen d α hD]; rfl

/-- Upper bound $p_D(t, x, y) \le p(t, x, y)$ by the ambient stable transition density. -/
theorem stableKilledKernel_le_ambient {d : ℕ} {α : ℝ}
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    stableKilledKernel d α D t x y ≤ isotropicStableKernel d α t x y := by
  by_cases hcond : IsOpen D ∧ 0 < t ∧ x ∈ D ∧ y ∈ D
  · obtain ⟨hD, ht, hx, hy⟩ := hcond
    rw [stableKilledKernel_of_mem d α hD ht hx hy]
    have hnn : 0 ≤ ∫ ω in {ω | stableExitTime d α D ω < ENNReal.ofReal t},
        isotropicStableKernel d α (t - (stableExitTime d α D ω).toReal)
          (stablePathEval d α (stableExitTime d α D ω).toReal ω) y
        ∂(stablePathMeasure d α x) :=
      integral_nonneg fun _ ↦ isotropicStableKernel_nonneg α _ _ _
    linarith
  · have hzero : stableKilledKernel d α D t x y = 0 := by
      classical
      simp [stableKilledKernel, hcond]
    rw [hzero]
    exact isotropicStableKernel_nonneg α t x y

/-- Domain monotonicity $p_{D_1}(t, x, y) \le p_{D_2}(t, x, y)$ for open $D_1 \subseteq D_2$. -/
theorem stableKilledKernel_mono_domain {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {t : ℝ} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    stableKilledKernel d α D₁ t x y ≤ stableKilledKernel d α D₂ t x y := by
  by_cases hx : x ∈ D₁
  · by_cases hy : y ∈ D₁
    · have hc₁ : ContinuousOn (fun z ↦ stableKilledKernel d α D₁ t x z) D₁ :=
        (continuousOn_stableKilledKernel_time_right hα0 hα2 hD₁ hx).comp
          (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨ht, hz⟩
      have hc₂ : ContinuousOn (fun z ↦ stableKilledKernel d α D₂ t x z) D₁ :=
        ((continuousOn_stableKilledKernel_time_right hα0 hα2 hD₂ (hsub hx)).comp
          (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨ht, hz⟩).mono hsub
      refine le_of_setIntegral_le_of_continuousOn hD₁ hy hc₁ hc₂ fun r _ hball ↦ ?_
      rw [← stablePathMeasure_killed_transition_law hα0 hα2 ht hD₁
          Metric.isOpen_ball.measurableSet hball x,
        ← stablePathMeasure_killed_transition_law hα0 hα2 ht hD₂
          Metric.isOpen_ball.measurableSet (hball.trans hsub) x]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [stableExitTime_ae_mono hα0 hα2 hD₁ hD₂ hsub x] with ω hle hω
      exact ⟨lt_of_lt_of_le hω.1 hle, hω.2⟩
    · rw [stableKilledKernel_of_notMem d α D₁ t (Or.inr hy)]
      exact stableKilledKernel_nonneg hα0 hα2 D₂ t x y
  · rw [stableKilledKernel_of_notMem d α D₁ t (Or.inl hx)]
    exact stableKilledKernel_nonneg hα0 hα2 D₂ t x y

/-- Whole-space identification $p_{\mathbb{R}^d} = p$. -/
theorem stableKilledKernel_univ {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    stableKilledKernel d α Set.univ = isotropicStableKernel d α := by
  ext t x y
  by_cases ht : 0 < t
  · rw [stableKilledKernel_of_mem d α isOpen_univ ht trivial trivial]
    have hnull : (stablePathMeasure d α x)
        {ω | stableExitTime d α Set.univ ω < ENNReal.ofReal t} = 0 := by
      have hae := stableExitTime_univ_ae (d := d) hα0 hα2 x
      rw [ae_iff] at hae
      refine measure_mono_null (fun ω hω ↦ ?_) hae
      change stableExitTime d α Set.univ ω ≠ ⊤
      exact (lt_trans hω ENNReal.ofReal_lt_top).ne
    have hzero : (∫ ω in {ω | stableExitTime d α Set.univ ω < ENNReal.ofReal t},
        isotropicStableKernel d α (t - (stableExitTime d α Set.univ ω).toReal)
          (stablePathEval d α (stableExitTime d α Set.univ ω).toReal ω) y
        ∂(stablePathMeasure d α x)) = 0 := by
      rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    rw [hzero, sub_zero]
  · rw [stableKilledKernel_of_nonpos d α Set.univ (not_lt.mp ht),
      isotropicStableKernel_of_nonpos α (not_lt.mp ht)]

lemma measurable_stableKilledKernel_right {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y ↦ stableKilledKernel d α D t x y) := by
  by_cases hx : x ∈ D
  · exact measurable_of_continuousOn_isOpen hD
      ((continuousOn_stableKilledKernel_time_right hα0 hα2 hD hx).comp
        (continuous_const.prodMk continuous_id).continuousOn fun z hz ↦ ⟨ht, hz⟩)
      fun y hy ↦ stableKilledKernel_of_notMem d α D t (Or.inr hy)
  · have h0 : (fun y ↦ stableKilledKernel d α D t x y) = 0 := by
      ext y; exact stableKilledKernel_of_notMem d α D t (Or.inl hx)
    rw [h0]; exact measurable_const

theorem integrableOn_stableKilledKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ stableKilledKernel d α D t x y) D volume := by
  refine (integrable_isotropicStableKernel hα0 hα2 ht x).integrableOn.mono'
    (measurable_stableKilledKernel_right hα0 hα2 hD ht x).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (stableKilledKernel_nonneg hα0 hα2 D t x y)]
  exact stableKilledKernel_le_ambient D t x y

theorem survivalProb_stableKilledKernel_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    survivalProb (stableKilledKernel d α D) D t x volume ≤ 1 := by
  rw [survivalProb_apply, ← stablePathMeasure_killed_transition_law hα0 hα2 ht hD
    hD.measurableSet Subset.rfl x]
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end TimeRightContinuityAndBasic

section ChapmanKolmogorov

lemma measurable_stableKilledKernel_left {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {t : ℝ} (ht : 0 < t)
    (y : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun x ↦ stableKilledKernel d α D t x y) := by
  by_cases hy : y ∈ D
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD y hy
    obtain ⟨C, hC_pos, hC⟩ := exists_isotropicStableKernel_offDiag_le (d := d) hα0 hα2 hr
    let τ := stableExitTime d α D
    have hτ_m : Measurable τ := measurable_stableExitTime d α D
    have heval_m : Measurable (fun ω ↦ stablePathEval d α (τ ω).toReal ω) :=
      (measurable_uncurry_stablePathEval d α).comp (hτ_m.ennreal_toReal.prodMk measurable_id)
    let S : Set (StablePathSpace d) :=
      {ω | τ ω < ENNReal.ofReal t ∧ stablePathEval d α (τ ω).toReal ω ∉ D}
    have hS_m : MeasurableSet S :=
      (measurableSet_lt hτ_m measurable_const).inter (heval_m hD.measurableSet.compl)
    let F : StablePathSpace d → ℝ := S.indicator fun ω ↦
      isotropicStableKernel d α (t - (τ ω).toReal) (stablePathEval d α (τ ω).toReal ω) y
    have hF_m : Measurable F :=
      ((measurable_isotropicStableKernel hα0 hα2).comp
        ((measurable_const.sub hτ_m.ennreal_toReal).prodMk
          (heval_m.prodMk measurable_const))).indicator hS_m
    have hF_bdd : ∀ ω, ‖F ω‖ ≤ C := by
      intro ω
      by_cases hω : ω ∈ S
      · simp only [F, Set.indicator_of_mem hω,
          Real.norm_of_nonneg (isotropicStableKernel_nonneg α _ _ _)]
        have hdist : r ≤ ‖stablePathEval d α (τ ω).toReal ω - y‖ := by
          by_contra hlt
          rw [not_le] at hlt
          exact hω.2 (hball (by rwa [Metric.mem_ball, dist_eq_norm]))
        exact hC _ _ _ hdist
      · simp only [F, Set.indicator_of_notMem hω, norm_zero]
        exact hC_pos.le
    have hrepr : (fun x ↦ stableKilledKernel d α D t x y) =
        D.indicator (fun x ↦ isotropicStableKernel d α t x y -
          ∫ ω, F ω ∂(stablePathMeasure d α x)) := by
      ext x
      by_cases hx : x ∈ D
      · simp only [Set.indicator_of_mem hx]
        rw [stableKilledKernel_of_mem d α hD ht hx hy]
        congr 1
        rw [← integral_indicator (measurableSet_lt hτ_m measurable_const)]
        refine integral_congr_ae ?_
        filter_upwards [stableExitTime_ae_eval_notMem hα0 hα2 hD x] with ω hnot
        by_cases hω : τ ω < ENNReal.ofReal t
        · have hnotD : stablePathEval d α (τ ω).toReal ω ∉ D :=
            hnot (lt_trans hω ENNReal.ofReal_lt_top)
          simp [F, S, hω, hnotD, τ]
        · have hnotS : ω ∉ S := fun h ↦ hω h.1
          simp [F, hω, hnotS, τ]
      · simp [hx]
    rw [hrepr]
    refine Measurable.indicator ?_ hD.measurableSet
    exact ((measurable_isotropicStableKernel hα0 hα2).comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))).sub
      (measurable_integral_stablePathMeasure hF_m hF_bdd)
  · have h0 : (fun x ↦ stableKilledKernel d α D t x y) = 0 := by
      ext x; exact stableKilledKernel_of_notMem d α D t (Or.inr hy)
    rw [h0]; exact measurable_const

theorem integrableOn_stableKilledKernel_mul {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun z ↦ stableKilledKernel d α D s x z * stableKilledKernel d α D t z y)
      D volume := by
  let M : ℝ := isotropicStableKernel d α t 0 0
  refine ((integrableOn_stableKilledKernel hα0 hα2 hD hs x).mul_const M).mono'
    ((measurable_stableKilledKernel_right hα0 hα2 hD hs x).mul
      (measurable_stableKilledKernel_left hα0 hα2 hD ht y)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (stableKilledKernel_nonneg hα0 hα2 D s x z)
    (stableKilledKernel_nonneg hα0 hα2 D t z y))]
  exact mul_le_mul_of_nonneg_left
    ((stableKilledKernel_le_ambient D t z y).trans (isotropicStableKernel_le_onDiag hα0 hα2 t z y))
    (stableKilledKernel_nonneg hα0 hα2 D s x z)

/-- Chapman–Kolmogorov semigroup identity for `stableKilledKernel`. -/
theorem stableKilledKernel_chapman_kolmogorov {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    stableKilledKernel d α D (s + t) x y =
      ∫ z in D, stableKilledKernel d α D s x z * stableKilledKernel d α D t z y := by
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ D
    · have hcL : ContinuousOn (fun w ↦ stableKilledKernel d α D (s + t) x w) D :=
        (continuousOn_stableKilledKernel_time_right hα0 hα2 hD hx).comp
          (continuous_const.prodMk continuous_id).continuousOn fun w hw ↦ ⟨add_pos hs ht, hw⟩
      have hcR : ContinuousOn (fun w ↦
          ∫ z in D, stableKilledKernel d α D s x z * stableKilledKernel d α D t z w) D := by
        intro w₀ hw₀
        refine ContinuousAt.continuousWithinAt ?_
        let M : ℝ := isotropicStableKernel d α t 0 0
        refine continuousAt_of_dominated
          (bound := fun z ↦ stableKilledKernel d α D s x z * M)
          ?_ ?_ ((integrableOn_stableKilledKernel hα0 hα2 hD hs x).mul_const M) ?_
        · refine Eventually.of_forall fun w ↦
            ((measurable_stableKilledKernel_right hα0 hα2 hD hs x).mul
              (measurable_stableKilledKernel_left hα0 hα2 hD ht w)).aestronglyMeasurable
        · refine Eventually.of_forall fun w ↦ ae_of_all _ fun z ↦ ?_
          rw [Real.norm_of_nonneg (mul_nonneg (stableKilledKernel_nonneg hα0 hα2 D s x z)
            (stableKilledKernel_nonneg hα0 hα2 D t z w))]
          exact mul_le_mul_of_nonneg_left
            ((stableKilledKernel_le_ambient D t z w).trans
              (isotropicStableKernel_le_onDiag hα0 hα2 t z w))
            (stableKilledKernel_nonneg hα0 hα2 D s x z)
        · refine ae_restrict_of_forall_mem hD.measurableSet fun z hz ↦ ?_
          exact continuousAt_const.mul
            (((continuousOn_stableKilledKernel_time_right hα0 hα2 hD hz).comp
              (continuous_const.prodMk continuous_id).continuousOn
              fun w hw ↦ ⟨ht, hw⟩).continuousAt (hD.mem_nhds hw₀))
      have hint_eq : ∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B → B ⊆ D →
          volume B < ⊤ →
          (∫ w in B, stableKilledKernel d α D (s + t) x w) =
            ∫ w in B, ∫ z in D,
              stableKilledKernel d α D s x z * stableKilledKernel d α D t z w := by
        intro B hB hBD hB_fin
        rw [← stablePathMeasure_killed_transition_law hα0 hα2 (add_pos hs ht) hD hB hBD x,
          stablePathMeasure_killed_markov hα0 hα2 hs.le ht hD hB x]
        let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
          (stablePathMeasure d α z).real
            {ω' | ENNReal.ofReal t < stableExitTime d α D ω' ∧ stablePathEval d α t ω' ∈ B}
        have hg_eq : ∀ z, g z = ∫ w in B, stableKilledKernel d α D t z w := fun z ↦
          stablePathMeasure_killed_transition_law hα0 hα2 ht hD hB hBD z
        have hg_m : Measurable g := measurable_stablePathMeasure_real
          ((measurableSet_lt measurable_const (measurable_stableExitTime d α D)).inter
            (measurable_stablePathEval d α t hB))
        let E : Set (StablePathSpace d) :=
          {ω | ENNReal.ofReal s < stableExitTime d α D ω ∧ stablePathEval d α s ω ∈ D}
        have hE_ae : {ω | ENNReal.ofReal s < stableExitTime d α D ω} =ᵐ[
            stablePathMeasure d α x] E := by
          filter_upwards [stableExitTime_ae_eq_trueExitTime hα0 hα2 hD x] with ω hω
          change (ENNReal.ofReal s < stableExitTime d α D ω) ↔
            (ENNReal.ofReal s < stableExitTime d α D ω ∧ stablePathEval d α s ω ∈ D)
          refine ⟨fun hgt ↦ ⟨hgt, ?_⟩, And.left⟩
          by_contra hnot
          have hle : trueExitTime d α D ω ≤ ENNReal.ofReal s := sInf_le ⟨s, hs.le, rfl, hnot⟩
          rw [← hω] at hle
          exact not_lt.mpr hle hgt
        have hν : ((stablePathMeasure d α x).restrict E).map (stablePathEval d α s) =
            volume.withDensity (fun z ↦ ENNReal.ofReal (stableKilledKernel d α D s x z)) := by
          ext A hA
          rw [Measure.map_apply (measurable_stablePathEval d α s) hA,
            Measure.restrict_apply (measurable_stablePathEval d α s hA),
            withDensity_apply _ hA]
          have hset_eq : stablePathEval d α s ⁻¹' A ∩ E =
              {ω | ENNReal.ofReal s < stableExitTime d α D ω ∧
                stablePathEval d α s ω ∈ A ∩ D} := by
            ext ω
            exact ⟨fun ⟨hA, hE⟩ ↦ ⟨hE.1, hA, hE.2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩
          rw [hset_eq]
          have hlaw := stablePathMeasure_killed_transition_law (d := d) hα0 hα2 hs hD
            (hA.inter hD.measurableSet) Set.inter_subset_right x
          have hreal : (stablePathMeasure d α x) {ω | ENNReal.ofReal s < stableExitTime d α D ω ∧
                stablePathEval d α s ω ∈ A ∩ D} =
              ENNReal.ofReal (∫ z in A ∩ D, stableKilledKernel d α D s x z) := by
            rw [← hlaw, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          rw [hreal, ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_stableKilledKernel hα0 hα2 hD hs x).mono_set Set.inter_subset_right)
            (ae_of_all _ fun z ↦ stableKilledKernel_nonneg hα0 hα2 D s x z)]
          have hind : ∀ z, (A ∩ D).indicator
                (fun z ↦ ENNReal.ofReal (stableKilledKernel d α D s x z)) z =
              A.indicator (fun z ↦ ENNReal.ofReal (stableKilledKernel d α D s x z)) z := by
            intro z
            by_cases hzA : z ∈ A
            · by_cases hzD : z ∈ D
              · simp [hzA, hzD]
              · simp [hzA, hzD]
            · simp [hzA]
          rw [← lintegral_indicator (hA.inter hD.measurableSet), ← lintegral_indicator hA]
          exact lintegral_congr hind
        have hchg : (∫ ω in E, g (stablePathEval d α s ω) ∂(stablePathMeasure d α x)) =
            ∫ z in D, stableKilledKernel d α D s x z * g z := by
          have h1 := integral_map (μ := (stablePathMeasure d α x).restrict E)
            (measurable_stablePathEval d α s).aemeasurable hg_m.aestronglyMeasurable
          have hdens : Measurable (fun z ↦ ENNReal.ofReal (stableKilledKernel d α D s x z)) :=
            ENNReal.measurable_ofReal.comp (measurable_stableKilledKernel_right hα0 hα2 hD hs x)
          rw [hν, integral_withDensity_eq_integral_toReal_smul hdens
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
          rw [← h1, ← integral_indicator hD.measurableSet]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          by_cases hz : z ∈ D
          · simp [hz, smul_eq_mul,
              ENNReal.toReal_ofReal (stableKilledKernel_nonneg hα0 hα2 D s x z)]
          · simp [hz]
        rw [setIntegral_congr_set hE_ae, hchg]
        simp_rw [hg_eq]
        have hker_t_m : Measurable (Function.uncurry (stableKilledKernel d α D t)) :=
          measurable_uncurry_of_measurable_left_continuousOn_right hD
            (fun z w hzw ↦ stableKilledKernel_of_notMem d α D t hzw)
            (fun w ↦ measurable_stableKilledKernel_left hα0 hα2 hD ht w)
            (fun z hz ↦ (continuousOn_stableKilledKernel_time_right hα0 hα2 hD hz).comp
              (continuous_const.prodMk continuous_id).continuousOn fun w hw ↦ ⟨ht, hw⟩)
        let μD : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict D
        let μB : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B
        have hfinB : IsFiniteMeasure μB := ⟨by simpa [μB] using hB_fin⟩
        have hprod_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            stableKilledKernel d α D s x p.1 * stableKilledKernel d α D t p.1 p.2) :=
          ((measurable_stableKilledKernel_right hα0 hα2 hD hs x).comp measurable_fst).mul hker_t_m
        have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            stableKilledKernel d α D s x p.1 * stableKilledKernel d α D t p.1 p.2)
            (μD.prod μB) := by
          refine ((integrableOn_stableKilledKernel hα0 hα2 hD hs x).mul_prod
            (integrable_const (isotropicStableKernel d α t 0 0) (μ := μB))).mono'
            hprod_m.aestronglyMeasurable (ae_of_all _ fun ⟨z, w⟩ ↦ ?_)
          dsimp only
          rw [Real.norm_of_nonneg (mul_nonneg (stableKilledKernel_nonneg hα0 hα2 D s x z)
            (stableKilledKernel_nonneg hα0 hα2 D t z w))]
          exact mul_le_mul_of_nonneg_left
            ((stableKilledKernel_le_ambient D t z w).trans
              (isotropicStableKernel_le_onDiag hα0 hα2 t z w))
            (stableKilledKernel_nonneg hα0 hα2 D s x z)
        have hpull : ∀ z, stableKilledKernel d α D s x z *
              (∫ w in B, stableKilledKernel d α D t z w) =
            ∫ w in B, stableKilledKernel d α D s x z * stableKilledKernel d α D t z w :=
          fun z ↦ (integral_const_mul _ _).symm
        simp_rw [hpull]
        exact integral_integral_swap hprod_int
      refine le_antisymm ?_ ?_
      · exact le_of_setIntegral_le_of_continuousOn hD hy hcL hcR fun r _ hball ↦
          (hint_eq _ Metric.isOpen_ball.measurableSet hball measure_ball_lt_top).le
      · exact le_of_setIntegral_le_of_continuousOn hD hy hcR hcL fun r _ hball ↦
          (hint_eq _ Metric.isOpen_ball.measurableSet hball measure_ball_lt_top).ge
    · rw [stableKilledKernel_of_notMem d α D (s + t) (Or.inr hy)]
      symm
      exact setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ by
        simp [stableKilledKernel_of_notMem d α D t (Or.inr hy)]
  · rw [stableKilledKernel_of_notMem d α D (s + t) (Or.inl hx)]
    symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ by
      simp [stableKilledKernel_of_notMem d α D s (Or.inl hx)]

end ChapmanKolmogorov

end

end ProbabilityTheory
