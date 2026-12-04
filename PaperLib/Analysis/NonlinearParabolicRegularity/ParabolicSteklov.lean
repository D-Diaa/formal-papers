module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Compatibility
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.MoserExponent
public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannSobolev.Trace

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Parabolic Steklov Averages, Distributional Antiderivatives, and Smooth Truncations

General real- and Bochner-analytic building blocks for parabolic energy inequalities of weak
damped Neumann solutions on `Ω × (0, T)`.

## Main declarations

* `TauCeti.PDE.ae_eq_sub_integral_of_weak_time_eq`: 1D distributional integration-by-parts
  characterization on `(0, T)` for test functions vanishing at `T`.
* `TauCeti.PDE.integral_mul_le_L2_sqrt`, `TauCeti.PDE.continuous_integral_mul_norm_sq`,
  `TauCeti.PDE.integral_le_of_ae_tendsto_of_le_tendsto`: `L²` Cauchy–Schwarz, continuity of
  `(v, g) ↦ ∫_Ω a(v) ‖g‖²` on `L²(Ω) × L²(Ω; E)`, and Fatou's lemma.
* `TauCeti.PDE.primitive`, `TauCeti.PDE.primitive_sub_le_mul`, `TauCeti.PDE.primitive_average_le`,
  `TauCeti.PDE.steklov_ftc_convex`: convex primitive calculus and 1D Steklov FTC.
* `TauCeti.PDE.steklov_tendsto_L1_cyl`, `TauCeti.PDE.steklov_tendsto_L2_bochner`: `L¹(Q_{t₁})` and
  Bochner `L²(0, t₁; X)` convergence of forward Steklov averages as `h → 0⁺`.
* `TauCeti.PDE.truncDeriv`, `TauCeti.PDE.truncPhi`, `TauCeti.PDE.truncPsi`: smooth bounded
  nondecreasing truncation sequence converging to `1_{(k, ∞)}`, `(r - k)⁺`, and `½ ((r - k)⁺)²`.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace Real

public section
noncomputable section
namespace TauCeti.PDE

/-! ### 1D distributional integration-by-parts lemma -/

private lemma isFiniteMeasure_Ioo (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma integrableOn_primitive_Ioo {T : ℝ} (hT : 0 < T) {B : ℝ → ℝ}
    (hB : IntegrableOn B (Ioo 0 T) volume) :
    IntegrableOn (fun t ↦ ∫ s in (0 : ℝ)..t, B s) (Ioo 0 T) volume := by
  have hfin := isFiniteMeasure_Ioo 0 T
  have hB_int : IntervalIntegrable B volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr hB
  have hcont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, B s) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hB_int
      (a := (0 : ℝ)) (by simp [hT.le])
    simpa [uIcc_of_le hT.le] using h
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Integrable.mono' (integrable_const C)
    ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Ioo_subset_Icc_self ht)

/-- If `A, B ∈ L¹(0, T)` satisfy `-∫_0^T A φ' - φ(0) A₀ + ∫_0^T B φ = 0` for every `C¹` function
`φ : ℝ → ℝ` with `φ T = 0`, then `A t = A₀ - ∫ s in 0..t, B s` for a.e. `t ∈ (0, T)`. -/
theorem ae_eq_sub_integral_of_weak_time_eq {T : ℝ} (hT : 0 < T) {A B : ℝ → ℝ} {A₀ : ℝ}
    (hA : IntegrableOn A (Ioo 0 T) volume) (hB : IntegrableOn B (Ioo 0 T) volume)
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → φ T = 0 →
      -(∫ t in Ioo 0 T, A t * deriv φ t) - φ 0 * A₀ + ∫ t in Ioo 0 T, B t * φ t = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), A t = A₀ - ∫ s in (0 : ℝ)..t, B s := by
  let D : ℝ → ℝ := fun t ↦ A t - (A₀ - ∫ s in (0 : ℝ)..t, B s)
  have hfin := isFiniteMeasure_Ioo 0 T
  have hD_int : IntegrableOn D (Ioo 0 T) volume :=
    hA.sub ((integrable_const A₀).sub (integrableOn_primitive_Ioo hT hB))
  have hD_zero : ∀ᵐ t ∂volume, t ∈ Ioo 0 T → D t = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hD_int.locallyIntegrableOn ?_
    intro g hg_cd hg_supp htsupp
    let φ : ℝ → ℝ := fun t ↦ ∫ s in T..t, g s
    have hφ_deriv : ∀ t, HasDerivAt φ (g t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable T t)
        (hg_cd.continuous.stronglyMeasurableAtFilter _ _) hg_cd.continuous.continuousAt
    have hφ_cd : ContDiff ℝ 1 φ := contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hφ_deriv t).differentiableAt,
        by simpa only [funext fun t ↦ (hφ_deriv t).deriv] using hg_cd.continuous⟩
    have hφT : φ T = 0 := intervalIntegral.integral_same
    have hφ0 : φ 0 = -(∫ s in Ioo 0 T, g s) := by
      simp only [φ, intervalIntegral.integral_symm 0 T, intervalIntegral.integral_of_le hT.le,
        integral_Ioc_eq_integral_Ioo]
    have hg_int : IntegrableOn g (Ioo 0 T) volume :=
      hg_cd.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hprod_int : Integrable (Function.uncurry fun t s : ℝ ↦
        ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q ↦ B q.1 * g q.2) (t, s))
        ((volume.restrict (Ioo 0 T)).prod (volume.restrict (Ioo 0 T))) :=
      (hB.mul_prod hg_int).indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hBφ : ∫ t in Ioo 0 T, B t * φ t =
        -(∫ s in Ioo 0 T, g s * ∫ t in (0 : ℝ)..s, B t) := by
      have hinner : ∀ t ∈ Ioo 0 T, B t * φ t =
          -(∫ s in Ioo 0 T, ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q ↦ B q.1 * g q.2) (t, s)) :=
        fun t ht ↦ by
          have h1 : φ t = -(∫ s in Ioo t T, g s) := by
            simp only [φ, intervalIntegral.integral_symm t T,
              intervalIntegral.integral_of_le ht.2.le, integral_Ioc_eq_integral_Ioo]
          rw [h1, mul_neg]
          congr 1
          rw [← integral_const_mul]
          have hset : Ioo t T = Ioi t ∩ Ioo 0 T := by
            ext s; simp only [mem_Ioo, mem_inter_iff, mem_Ioi]
            exact ⟨fun h ↦ ⟨h.1, ht.1.trans h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
          rw [hset, ← Measure.restrict_restrict measurableSet_Ioi,
            ← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae (.of_forall fun s ↦ ?_)
          by_cases hts : t < s <;> simp [hts]
      have hswap := integral_integral_swap hprod_int
      calc ∫ t in Ioo 0 T, B t * φ t
          = ∫ t in Ioo 0 T, -(∫ s in Ioo 0 T,
              ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q ↦ B q.1 * g q.2) (t, s)) :=
            setIntegral_congr_fun measurableSet_Ioo hinner
        _ = -(∫ t in Ioo 0 T, ∫ s in Ioo 0 T,
              ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q ↦ B q.1 * g q.2) (t, s)) :=
            integral_neg _
        _ = -(∫ s in Ioo 0 T, ∫ t in Ioo 0 T,
              ({q : ℝ × ℝ | q.1 < q.2}).indicator (fun q ↦ B q.1 * g q.2) (t, s)) := by
            rw [hswap]
        _ = -(∫ s in Ioo 0 T, g s * ∫ t in (0 : ℝ)..s, B t) := by
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
            have hset : Ioo 0 s = Iio s ∩ Ioo 0 T := by
              ext t; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
              exact ⟨fun h ↦ ⟨h.2, h.1, h.2.trans hs.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
            rw [intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo,
              ← integral_const_mul, hset, ← Measure.restrict_restrict measurableSet_Iio,
              ← integral_indicator measurableSet_Iio]
            refine integral_congr_ae (.of_forall fun t ↦ ?_)
            by_cases hts : t < s <;> simp [hts, mul_comm]
    have heq := hweak φ hφ_cd hφT
    have hderiv_eq : ∀ t, deriv φ t = g t := fun t ↦ (hφ_deriv t).deriv
    simp_rw [hderiv_eq] at heq
    rw [hφ0, hBφ] at heq
    have hsupp_zero : ∀ t, t ∉ Ioo 0 T → g t • D t = 0 := fun t ht ↦ by
      have hnt : t ∉ tsupport g := fun h ↦ ht (htsupp h)
      rw [image_eq_zero_of_notMem_tsupport hnt, zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero]
    have hM : ∃ M : ℝ, ∀ t ∈ Ioo 0 T, |g t| ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cd.continuous.continuousOn
      exact ⟨M, fun t ht ↦ hM t (Ioo_subset_Icc_self ht)⟩
    obtain ⟨M, hM⟩ := hM
    have hmul_int : ∀ {f : ℝ → ℝ}, IntegrableOn f (Ioo 0 T) volume →
        IntegrableOn (fun t ↦ g t * f t) (Ioo 0 T) volume := fun {f} hf ↦ by
      refine (hf.norm.const_mul M).mono' (hg_cd.continuous.aestronglyMeasurable.mul hf.1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM t ht) (abs_nonneg _)
    have h1 := hmul_int hA
    have h2 : IntegrableOn (fun t ↦ g t * A₀) (Ioo 0 T) volume := hg_int.mul_const A₀
    have h3 := hmul_int (integrableOn_primitive_Ioo hT hB)
    have h23 : IntegrableOn (fun t ↦ g t * A₀ - g t * ∫ s in (0 : ℝ)..t, B s) (Ioo 0 T) volume :=
      h2.sub h3
    have hsplit : (fun t ↦ g t • D t) =
        fun t ↦ (g t * A t) - (g t * A₀ - g t * ∫ s in (0 : ℝ)..t, B s) := by
      ext t; simp only [D, smul_eq_mul]; ring
    rw [hsplit, integral_sub h1 h23, integral_sub h2 h3, integral_mul_const]
    have hcomm : ∫ t in Ioo 0 T, g t * A t = ∫ t in Ioo 0 T, A t * g t :=
      integral_congr_ae (.of_forall fun t ↦ mul_comm _ _)
    rw [hcomm]
    linarith
  filter_upwards [ae_restrict_iff' measurableSet_Ioo |>.mpr hD_zero] with t ht
  exact sub_eq_zero.mp ht

/-! ### Continuity of weighted `L²` energy functional and Fatou lemma -/

/-- Cauchy-Schwarz inequality in integral form for two `L²` real-valued functions. -/
theorem integral_mul_le_L2_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  let fp : Lp ℝ 2 μ := hf.toLp f
  let gp : Lp ℝ 2 μ := hg.toLp g
  have hinner : ∫ x, f x * g x ∂μ = inner ℝ fp gp := by
    rw [L2.inner_def (𝕜 := ℝ) fp gp]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm : ∀ {u : α → ℝ} (hu : MemLp u 2 μ), ‖hu.toLp u‖ = √(∫ x, u x ^ 2 ∂μ) := fun {u} hu ↦ by
    have hsq : ‖hu.toLp u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
      have h := L2.inner_def (𝕜 := ℝ) (hu.toLp u) (hu.toLp u)
      rw [real_inner_self_eq_norm_sq] at h
      rw [h]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp] with x hux
      rw [hux, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [hinner, ← hnorm hf, ← hnorm hg]
  exact real_inner_le_norm fp gp

/-- For continuous bounded `a : ℝ → ℝ`, `(v, g) ↦ ∫_Ω a(v) ‖g‖²` is continuous on
`L²(Ω; ℝ) × L²(Ω; E)`. -/
theorem continuous_integral_mul_norm_sq {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : ℝ → ℝ} (ha_cont : Continuous a) {B : ℝ} (hB : 0 ≤ B) (ha_bdd : ∀ r, |a r| ≤ B) :
    Continuous (fun p : Lp ℝ 2 (volume.restrict Ω) ×
        Lp (EuclideanSpace ℝ (Fin N)) 2 (volume.restrict Ω) ↦
      ∫ x in Ω, a (p.1 x) * ‖p.2 x‖ ^ 2) := by
  let μ := volume.restrict Ω
  let E := EuclideanSpace ℝ (Fin N)
  have hint_sq : ∀ g : Lp E 2 μ, Integrable (fun x ↦ ‖g x‖ ^ 2) μ := fun g ↦
    (Lp.memLp g).norm.integrable_sq
  have hint_a : ∀ (v : Lp ℝ 2 μ) (g : Lp E 2 μ),
      Integrable (fun x ↦ a (v x) * ‖g x‖ ^ 2) μ := fun v g ↦ by
    refine ((hint_sq g).const_mul B).mono'
      ((ha_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)).mul
        ((Lp.aestronglyMeasurable g).norm.pow 2)) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖g x‖)]
    exact mul_le_mul_of_nonneg_right (ha_bdd _) (sq_nonneg _)
  have hnorm_sq : ∀ g : Lp E 2 μ, ∫ x in Ω, ‖g x‖ ^ 2 = ‖g‖ ^ 2 := fun g ↦ by
    have h := L2.inner_def (𝕜 := ℝ) g g
    simpa only [real_inner_self_eq_norm_sq] using h.symm
  rw [continuous_iff_seqContinuous]
  intro p q hpq
  have hp1 : Tendsto (fun n ↦ (p n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hpq
  have hp2 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hpq
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have h1_sub : Tendsto (fun k ↦ (p (ns k)).1) atTop (𝓝 q.1) := hp1.comp hns
  have h2_sub : Tendsto (fun k ↦ (p (ns k)).2) atTop (𝓝 q.2) := hp2.comp hns
  obtain ⟨ms, hms, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h1_sub).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have h2_ms : Tendsto (fun j ↦ (p (ns (ms j))).2) atTop (𝓝 q.2) :=
    h2_sub.comp hms.tendsto_atTop
  -- Split into `a(v_j) (‖g_j‖² - ‖g‖²)` and `(a(v_j) - a(v)) ‖g‖²`.
  have hterm2 : Tendsto (fun j ↦ ∫ x in Ω, (a ((p (ns (ms j))).1 x) - a (q.1 x)) * ‖q.2 x‖ ^ 2)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ x in Ω, (0 : ℝ) := (integral_zero _ _).symm
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (2 * B) * ‖q.2 x‖ ^ 2) ?_
      ((hint_sq q.2).const_mul (2 * B)) ?_ ?_
    · intro j
      exact (((ha_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).sub
        (ha_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))).mul
        ((Lp.aestronglyMeasurable q.2).norm.pow 2))
    · intro j
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖q.2 x‖)]
      have hdiff : |a ((p (ns (ms j))).1 x) - a (q.1 x)| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith [ha_bdd ((p (ns (ms j))).1 x), ha_bdd (q.1 x)])
      exact mul_le_mul_of_nonneg_right hdiff (sq_nonneg _)
    · filter_upwards [hae] with x hx
      have hc : Tendsto (fun j ↦ a ((p (ns (ms j))).1 x) - a (q.1 x)) atTop (𝓝 0) := by
        simpa [sub_self] using
          ((ha_cont.tendsto _).comp hx).sub (tendsto_const_nhds (x := a (q.1 x)))
      simpa [zero_mul] using hc.mul tendsto_const_nhds
  have hterm1 : Tendsto (fun j ↦
      ∫ x in Ω, a ((p (ns (ms j))).1 x) * (‖(p (ns (ms j))).2 x‖ ^ 2 - ‖q.2 x‖ ^ 2))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun j ↦ B * (‖(p (ns (ms j))).2 - q.2‖ *
        (‖(p (ns (ms j))).2‖ + ‖q.2‖))) (fun j ↦ ?_) ?_
    · set g_j := (p (ns (ms j))).2
      have hcs_int : Integrable (fun x ↦ ‖(g_j - q.2) x‖ * (‖g_j x‖ + ‖q.2 x‖)) μ :=
        (Lp.memLp (g_j - q.2)).norm.integrable_mul ((Lp.memLp g_j).norm.add (Lp.memLp q.2).norm)
      have hdiff_int : Integrable (fun x ↦ a ((p (ns (ms j))).1 x) * (‖g_j x‖ ^ 2 - ‖q.2 x‖ ^ 2))
          μ := by
        have hsub := (hint_a (p (ns (ms j))).1 g_j).sub (hint_a (p (ns (ms j))).1 q.2)
        refine hsub.congr (.of_forall fun x ↦ ?_)
        simp only [Pi.sub_apply]
        ring
      have hpt : ∀ᵐ x ∂μ,
          ‖a ((p (ns (ms j))).1 x) * (‖g_j x‖ ^ 2 - ‖q.2 x‖ ^ 2)‖ ≤
            B * (‖(g_j - q.2) x‖ * (‖g_j x‖ + ‖q.2 x‖)) := by
        filter_upwards [Lp.coeFn_sub g_j q.2] with x hx
        rw [Real.norm_eq_abs, abs_mul, hx, Pi.sub_apply]
        have hsq : |‖g_j x‖ ^ 2 - ‖q.2 x‖ ^ 2| = |‖g_j x‖ - ‖q.2 x‖| * (‖g_j x‖ + ‖q.2 x‖) := by
          rw [show ‖g_j x‖ ^ 2 - ‖q.2 x‖ ^ 2 = (‖g_j x‖ - ‖q.2 x‖) * (‖g_j x‖ + ‖q.2 x‖) by ring,
            abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        rw [hsq]
        have htri : |‖g_j x‖ - ‖q.2 x‖| ≤ ‖g_j x - q.2 x‖ := abs_norm_sub_norm_le _ _
        exact mul_le_mul (ha_bdd _)
          (mul_le_mul_of_nonneg_right htri (add_nonneg (norm_nonneg _) (norm_nonneg _)))
          (mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))) hB
      have h1 : ‖∫ x in Ω, a ((p (ns (ms j))).1 x) * (‖g_j x‖ ^ 2 - ‖q.2 x‖ ^ 2)‖ ≤
          B * ∫ x in Ω, ‖(g_j - q.2) x‖ * (‖g_j x‖ + ‖q.2 x‖) := by
        calc ‖∫ x in Ω, a ((p (ns (ms j))).1 x) * (‖g_j x‖ ^ 2 - ‖q.2 x‖ ^ 2)‖
            ≤ ∫ x in Ω, ‖a ((p (ns (ms j))).1 x) * (‖g_j x‖ ^ 2 - ‖q.2 x‖ ^ 2)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ω, B * (‖(g_j - q.2) x‖ * (‖g_j x‖ + ‖q.2 x‖)) :=
              integral_mono_ae hdiff_int.norm (hcs_int.const_mul B) hpt
          _ = B * ∫ x in Ω, ‖(g_j - q.2) x‖ * (‖g_j x‖ + ‖q.2 x‖) := integral_const_mul B _
      have hcs : ∫ x in Ω, ‖(g_j - q.2) x‖ * (‖g_j x‖ + ‖q.2 x‖) ≤
          ‖g_j - q.2‖ * (‖g_j‖ + ‖q.2‖) := by
        have h2a := integral_mul_le_L2_sqrt (Lp.memLp (g_j - q.2)).norm (Lp.memLp g_j).norm
        have h2b := integral_mul_le_L2_sqrt (Lp.memLp (g_j - q.2)).norm (Lp.memLp q.2).norm
        have hint_a1 := (Lp.memLp (g_j - q.2)).norm.integrable_mul (Lp.memLp g_j).norm
        have hint_b1 := (Lp.memLp (g_j - q.2)).norm.integrable_mul (Lp.memLp q.2).norm
        have hadd : ∫ x in Ω, ‖(g_j - q.2) x‖ * (‖g_j x‖ + ‖q.2 x‖) =
            (∫ x in Ω, ‖(g_j - q.2) x‖ * ‖g_j x‖) + ∫ x in Ω, ‖(g_j - q.2) x‖ * ‖q.2 x‖ := by
          simpa [mul_add] using integral_add hint_a1 hint_b1
        rw [hadd]
        have hs1 : √(∫ x in Ω, ‖(g_j - q.2) x‖ ^ 2) = ‖g_j - q.2‖ := by
          rw [hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
        have hs2 : √(∫ x in Ω, ‖g_j x‖ ^ 2) = ‖g_j‖ := by
          rw [hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
        have hs3 : √(∫ x in Ω, ‖q.2 x‖ ^ 2) = ‖q.2‖ := by
          rw [hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
        rw [hs1, hs2] at h2a
        rw [hs1, hs3] at h2b
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hcs hB)
    · have h0 : Tendsto (fun j ↦ ‖(p (ns (ms j))).2 - q.2‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp h2_ms
      have hbd : Tendsto (fun j ↦ ‖(p (ns (ms j))).2‖ + ‖q.2‖) atTop (𝓝 (‖q.2‖ + ‖q.2‖)) :=
        h2_ms.norm.add tendsto_const_nhds
      simpa [mul_zero] using (tendsto_const_nhds (x := B)).mul (h0.mul hbd)
  have hsum : Tendsto (fun j ↦
      (∫ x in Ω, a ((p (ns (ms j))).1 x) * ‖(p (ns (ms j))).2 x‖ ^ 2) -
        ∫ x in Ω, a (q.1 x) * ‖q.2 x‖ ^ 2) atTop (𝓝 0) := by
    have hadd := hterm1.add hterm2
    rw [add_zero] at hadd
    refine hadd.congr fun j ↦ ?_
    have hi1 : Integrable (fun x ↦
        a ((p (ns (ms j))).1 x) * (‖(p (ns (ms j))).2 x‖ ^ 2 - ‖q.2 x‖ ^ 2)) μ := by
      refine ((hint_a (p (ns (ms j))).1 (p (ns (ms j))).2).sub
        (hint_a (p (ns (ms j))).1 q.2)).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply]; ring
    have hi2 : Integrable (fun x ↦ (a ((p (ns (ms j))).1 x) - a (q.1 x)) * ‖q.2 x‖ ^ 2) μ := by
      refine ((hint_a (p (ns (ms j))).1 q.2).sub (hint_a q.1 q.2)).congr (.of_forall fun x ↦ ?_)
      simp only [Pi.sub_apply]; ring
    rw [← integral_add hi1 hi2, ← integral_sub (hint_a (p (ns (ms j))).1 (p (ns (ms j))).2)
      (hint_a q.1 q.2)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    ring
  simpa [Function.comp_def] using (hsum.add_const (∫ x in Ω, a (q.1 x) * ‖q.2 x‖ ^ 2)).congr
    fun j ↦ by ring

/-- Fatou's lemma for nonnegative integrable functions with an asymptotically convergent upper
bound. -/
theorem integral_le_of_ae_tendsto_of_le_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (hf_int : ∀ n, Integrable (f n) μ) (hf_nn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hg_int : Integrable g μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hle : ∀ n, ∫ x, f n x ∂μ ≤ a n) (ha : Tendsto a atTop (𝓝 C)) :
    ∫ x, g x ∂μ ≤ C := by
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := by
    filter_upwards [hae, ae_all_iff.mpr hf_nn] with x hx hnn
    exact ge_of_tendsto' hx hnn
  have hC_nn : 0 ≤ C := by
    refine ge_of_tendsto' ha fun n ↦ (integral_nonneg_of_ae (hf_nn n)).trans (hle n)
  rw [← ENNReal.ofReal_le_ofReal_iff hC_nn,
    ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  have hlim_eq : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[μ]
      fun x ↦ liminf (fun n ↦ ENNReal.ofReal (f n x)) atTop := by
    filter_upwards [hae] with x hx
    exact (((ENNReal.continuous_ofReal.tendsto (g x)).comp hx).liminf_eq).symm
  rw [lintegral_congr_ae hlim_eq]
  have hfatou : ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (f n x)) atTop ∂μ ≤
      liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop :=
    lintegral_liminf_le' fun n ↦ (hf_int n).1.aemeasurable.ennreal_ofReal
  have hupper : liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (f n x) ∂μ) atTop ≤ ENNReal.ofReal C := by
    have ha_enn : Tendsto (fun n ↦ ENNReal.ofReal (a n)) atTop (𝓝 (ENNReal.ofReal C)) :=
      (ENNReal.continuous_ofReal.tendsto C).comp ha
    rw [← ha_enn.liminf_eq]
    refine liminf_le_liminf (.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (hf_nn n)]
    exact ENNReal.ofReal_le_ofReal (hle n)
  exact hfatou.trans hupper

/-! ### Convex primitives and 1D Steklov FTC -/

/-- Primitive `Ψ r = ∫ s in 0..r, Φ s` of a continuous function `Φ`. -/
def primitive (Φ : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, Φ s

/-- Definitional unfolding of `primitive`. -/
theorem primitive_def (Φ : ℝ → ℝ) (r : ℝ) : primitive Φ r = ∫ s in (0 : ℝ)..r, Φ s := by rfl

/-- The primitive `primitive Φ` vanishes at `0`. -/
@[simp]
theorem primitive_zero (Φ : ℝ → ℝ) : primitive Φ 0 = 0 := by
  simp [primitive]

/-- The derivative of `primitive Φ` at `r` is `Φ r` when `Φ` is continuous. -/
theorem hasDerivAt_primitive {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (r : ℝ) :
    HasDerivAt (primitive Φ) (Φ r) r :=
  intervalIntegral.integral_hasDerivAt_right (hΦ.intervalIntegrable 0 r)
    (hΦ.stronglyMeasurableAtFilter _ _) hΦ.continuousAt

/-- If `Φ` vanishes on `(-∞, k]` with `0 ≤ k`, then `primitive Φ` vanishes on `(-∞, k]`. -/
theorem primitive_eq_zero_of_le {Φ : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hΦ0 : ∀ r ≤ k, Φ r = 0) {r : ℝ} (hr : r ≤ k) : primitive Φ r = 0 := by
  unfold primitive
  have h0 : ∀ s ∈ uIcc (0 : ℝ) r, Φ s = 0 := fun s hs ↦
    hΦ0 s (hs.2.trans (max_le hk hr))
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

/-- If `Φ ≥ 0` vanishes on `(-∞, k]` with `0 ≤ k`, then `primitive Φ` is nonnegative. -/
theorem primitive_nonneg {Φ : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (hΦ0 : ∀ r ≤ k, Φ r = 0) (hΦ_nn : ∀ r, 0 ≤ Φ r) (r : ℝ) : 0 ≤ primitive Φ r := by
  rcases le_total r k with hrk | hkr
  · rw [primitive_eq_zero_of_le hk hΦ0 hrk]
  · unfold primitive
    exact intervalIntegral.integral_nonneg (hk.trans hkr) fun s _ ↦ hΦ_nn s

/-- Lipschitz bound for `primitive Φ` when `Φ` is continuous and bounded by `M`. -/
theorem abs_primitive_sub_le {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {M : ℝ}
    (hΦ_bdd : ∀ r, |Φ r| ≤ M) (a b : ℝ) : |primitive Φ a - primitive Φ b| ≤ M * |a - b| := by
  have hsub : primitive Φ a - primitive Φ b = ∫ s in b..a, Φ s := by
    unfold primitive
    exact intervalIntegral.integral_interval_sub_left (hΦ.intervalIntegrable 0 a)
      (hΦ.intervalIntegrable 0 b)
  rw [hsub, ← Real.norm_eq_abs]
  simpa [Real.norm_eq_abs, abs_sub_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a) (C := M)
      (f := Φ) fun s _ ↦ by simpa [Real.norm_eq_abs] using hΦ_bdd s

/-- Convexity inequality `Ψ a - Ψ b ≤ Φ a * (a - b)` for a continuous monotone function `Φ`. -/
theorem primitive_sub_le_mul {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (hmono : Monotone Φ) (a b : ℝ) :
    primitive Φ a - primitive Φ b ≤ Φ a * (a - b) := by
  have hsub : primitive Φ a - primitive Φ b = ∫ s in b..a, Φ s := by
    unfold primitive
    exact intervalIntegral.integral_interval_sub_left (hΦ.intervalIntegrable 0 a)
      (hΦ.intervalIntegrable 0 b)
  rw [hsub]
  rcases le_total b a with hba | hab
  · calc ∫ s in b..a, Φ s
        ≤ ∫ _s in b..a, Φ a :=
          intervalIntegral.integral_mono_on hba (hΦ.intervalIntegrable b a)
            intervalIntegrable_const fun s hs ↦ hmono hs.2
      _ = Φ a * (a - b) := by simp [mul_comm]
  · have hge : Φ a * (b - a) ≤ ∫ s in a..b, Φ s := by
      calc Φ a * (b - a) = ∫ _s in a..b, Φ a := by simp [mul_comm]
        _ ≤ ∫ s in a..b, Φ s :=
            intervalIntegral.integral_mono_on hab intervalIntegrable_const
              (hΦ.intervalIntegrable a b) fun s hs ↦ hmono hs.1
    rw [intervalIntegral.integral_symm a b]
    linarith

/-- Jensen's inequality on `(0, h)` for the primitive `Ψ` of a bounded continuous monotone `Φ`. -/
theorem primitive_average_le {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (hmono : Monotone Φ)
    {M : ℝ} (hΦ_bdd : ∀ r, |Φ r| ≤ M)
    {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 h) volume) :
    primitive Φ (h⁻¹ * ∫ t in Ioo 0 h, f t) ≤ h⁻¹ * ∫ t in Ioo 0 h, primitive Φ (f t) := by
  set m := h⁻¹ * ∫ t in Ioo 0 h, f t
  have hfin := isFiniteMeasure_Ioo 0 h
  have hΨ_cont : Continuous (primitive Φ) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_primitive hΦ r).continuousAt
  have hΨ_int : IntegrableOn (fun t ↦ primitive Φ (f t)) (Ioo 0 h) volume := by
    refine (hf.norm.const_mul M).mono' (hΨ_cont.comp_aestronglyMeasurable hf.1) ?_
    filter_upwards with t
    have hbd := abs_primitive_sub_le hΦ hΦ_bdd (f t) 0
    rw [primitive_zero, sub_zero, sub_zero] at hbd
    simpa [Real.norm_eq_abs] using hbd
  have hlin : ∫ t in Ioo 0 h, (primitive Φ m + Φ m * (f t - m)) = h * primitive Φ m := by
    have hsub_int : IntegrableOn (fun t ↦ f t - m) (Ioo 0 h) volume := hf.sub (integrable_const m)
    rw [integral_add (integrable_const _) (hsub_int.const_mul (Φ m)),
      integral_const_mul, integral_sub hf (integrable_const m)]
    simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hh.le]
    have hm : h * m = ∫ t in Ioo 0 h, f t := by
      simp [m, mul_inv_cancel_left₀ hh.ne']
    rw [hm, sub_self, mul_zero, add_zero]
  have hle : ∫ t in Ioo 0 h, (primitive Φ m + Φ m * (f t - m)) ≤
      ∫ t in Ioo 0 h, primitive Φ (f t) := by
    refine integral_mono ((integrable_const _).add ((hf.sub (integrable_const m)).const_mul _))
      hΨ_int fun t ↦ ?_
    have hconv := primitive_sub_le_mul hΦ hmono m (f t)
    linarith
  rw [hlin] at hle
  calc primitive Φ m = h⁻¹ * (h * primitive Φ m) := by field_simp [hh.ne']
    _ ≤ h⁻¹ * ∫ t in Ioo 0 h, primitive Φ (f t) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)

private lemma steklov_ftc_convex_continuous {t₁ h : ℝ} (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t in Ioo 0 t₁,
        Φ (h⁻¹ * ∫ s in t..(t + h), g s) * ((g (t + h) - g t) / h) =
      primitive Φ (h⁻¹ * ∫ s in t₁..(t₁ + h), g s) -
        primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, g s) := by
  let g_h : ℝ → ℝ := fun t ↦ h⁻¹ * ∫ s in t..(t + h), g s
  have hg_h_deriv : ∀ t, HasDerivAt g_h ((g (t + h) - g t) / h) t := fun t ↦ by
    have hsub : g_h = fun τ ↦ h⁻¹ * ((∫ s in (0 : ℝ)..(τ + h), g s) - ∫ s in (0 : ℝ)..τ, g s) :=
      funext fun τ ↦ by
        simp only [g_h]
        congr 1
        exact (intervalIntegral.integral_interval_sub_left
          (hg.intervalIntegrable 0 (τ + h)) (hg.intervalIntegrable 0 τ)).symm
    rw [hsub]
    have hd1 : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
    have hd2 : HasDerivAt (fun τ ↦ ∫ s in (0 : ℝ)..(τ + h), g s) (g (t + h)) t := by
      have hshift : HasDerivAt (fun τ ↦ τ + h) 1 t := (hasDerivAt_id t).add_const h
      have hcomp := (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 (t + h))
        (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).comp t hshift
      simpa only [Function.comp_def, mul_one] using hcomp
    simpa [div_eq_inv_mul] using (hd2.sub hd1).const_mul h⁻¹
  have hcomp_deriv : ∀ t, HasDerivAt (fun τ ↦ primitive Φ (g_h τ))
      (Φ (g_h t) * ((g (t + h) - g t) / h)) t := fun t ↦
    (hasDerivAt_primitive hΦ_cd.continuous (g_h t)).comp t (hg_h_deriv t)
  have hg_h_cont : Continuous g_h :=
    continuous_iff_continuousAt.mpr fun t ↦ (hg_h_deriv t).continuousAt
  have hint_cont : Continuous (fun t ↦ Φ (g_h t) * ((g (t + h) - g t) / h)) :=
    (hΦ_cd.continuous.comp hg_h_cont).mul
      (((hg.comp (continuous_id.add continuous_const)).sub hg).div_const h)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hcomp_deriv t) (hint_cont.intervalIntegrable 0 t₁)
  rw [intervalIntegral.integral_of_le ht₁.le, integral_Ioc_eq_integral_Ioo] at hftc
  simpa [g_h, zero_add] using hftc

/-- 1D Steklov fundamental theorem of calculus for `f ∈ L¹(0, t₁ + h)` and bounded Lipschitz `C¹`
nonlinearity `Φ`. -/
theorem steklov_ftc_convex {t₁ h : ℝ} (ht₁ : 0 < t₁) (hh : 0 < h)
    {Φ : ℝ → ℝ} (hΦ_cd : ContDiff ℝ 1 Φ) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hΦ_bdd : ∀ r, |Φ r| ≤ M) (hΦ'_bdd : ∀ r, |deriv Φ r| ≤ L)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 (t₁ + h)) volume) :
    ∫ t in Ioo 0 t₁,
        Φ (h⁻¹ * ∫ s in t..(t + h), f s) * ((f (t + h) - f t) / h) =
      primitive Φ (h⁻¹ * ∫ s in t₁..(t₁ + h), f s) -
        primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, f s) := by
  let f₀ : ℝ → ℝ := (Ioo 0 (t₁ + h)).indicator f
  have hf₀_int : Integrable f₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have hf₀_mem : MemLp f₀ 1 volume := (memLp_one_iff_integrable).mpr hf₀_int
  have hΦ_lip : ∀ a b, |Φ a - Φ b| ≤ L * |a - b| := fun a b ↦ by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Φ) (C := L)
      (fun x _ ↦ (hΦ_cd.differentiable one_ne_zero x))
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using hΦ'_bdd x) convex_univ
      (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using h
  -- Mollify `f₀` on `ℝ` by smooth bumps `φ n`.
  let φ : ℕ → ContDiffBump (0 : ℝ) := fun n ↦
    { rIn := 1 / (2 * (n + 1 : ℝ))
      rOut := 1 / (n + 1 : ℝ)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hn : (0 : ℝ) < n + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hn]; linarith }
  have hφ_rOut : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let g : ℕ → ℝ → ℝ := fun n ↦ (φ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f₀
  have hg_cont : ∀ n, Continuous (g n) := fun n ↦
    (φ n).hasCompactSupport_normed.continuous_convolution_left _ (φ n).continuous_normed
      hf₀_int.locallyIntegrable
  have hg_int : ∀ n, Integrable (g n) volume := fun n ↦ by
    have hmem : MemLp (g n) 1 volume :=
      (Lp.memLp (TauCeti.normedBumpLp ENNReal.one_ne_top (φ n) volume (hf₀_mem.toLp f₀))).ae_eq
        (TauCeti.normedBumpLp_ae_eq_convolution ENNReal.one_ne_top (φ n) hf₀_mem)
    exact memLp_one_iff_integrable.mp hmem
  have hg_L1 : Tendsto (fun n ↦ ∫ s, |g n s - f₀ s|) atTop (𝓝 0) := by
    have ht := TauCeti.tendsto_normedBumpLp ENNReal.one_ne_top hφ_rOut (hf₀_mem.toLp f₀)
    have h0 : Tendsto (fun n ↦ ‖TauCeti.normedBumpLp ENNReal.one_ne_top (φ n) volume
        (hf₀_mem.toLp f₀) - hf₀_mem.toLp f₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp ht
    refine h0.congr fun n ↦ ?_
    rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    have hl : (∫⁻ s, ‖(TauCeti.normedBumpLp ENNReal.one_ne_top (φ n) volume (hf₀_mem.toLp f₀) -
        hf₀_mem.toLp f₀) s‖ₑ) = ENNReal.ofReal (∫ s, |g n s - f₀ s|) := by
      have habs : Integrable (fun s ↦ |g n s - f₀ s|) volume := ((hg_int n).sub hf₀_int).abs
      rw [ofReal_integral_eq_lintegral_ofReal habs (.of_forall fun _ ↦ abs_nonneg _)]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          (TauCeti.normedBumpLp ENNReal.one_ne_top (φ n) volume (hf₀_mem.toLp f₀))
          (hf₀_mem.toLp f₀),
        TauCeti.normedBumpLp_ae_eq_convolution ENNReal.one_ne_top (φ n) hf₀_mem,
        hf₀_mem.coeFn_toLp] with s h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, Real.eNorm_eq_ofReal_abs]
    rw [hl, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hg_norm_le : ∀ n, ∫ s, |g n s| ≤ (∫ s, |g n s - f₀ s|) + ∫ s, |f₀ s| := fun n ↦ by
    calc ∫ s, |g n s|
        ≤ ∫ s, (|g n s - f₀ s| + |f₀ s|) := by
          refine integral_mono (hg_int n).abs (((hg_int n).sub hf₀_int).abs.add hf₀_int.abs)
            fun s ↦ by simpa [sub_add_cancel] using abs_add_le (g n s - f₀ s) (f₀ s)
      _ = (∫ s, |g n s - f₀ s|) + ∫ s, |f₀ s| :=
          integral_add ((hg_int n).sub hf₀_int).abs hf₀_int.abs
  -- Agreement of `f₀` and `f` on `Ioo 0 (t₁ + h)`.
  have hf_avg_eq : ∀ t ∈ Icc 0 t₁,
      ∫ s in t..(t + h), f s = ∫ s in t..(t + h), f₀ s := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hs_mem : s ∈ Ioo 0 (t₁ + h) :=
      ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 (by linarith [ht.2])⟩
    simp [f₀, hs_mem]
  have havg_diff : ∀ n (t : ℝ),
      |(h⁻¹ * ∫ s in t..(t + h), g n s) - (h⁻¹ * ∫ s in t..(t + h), f₀ s)| ≤
        h⁻¹ * ∫ s, |g n s - f₀ s| := fun n t ↦ by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hh),
      ← intervalIntegral.integral_sub (hg_int n).intervalIntegrable hf₀_int.intervalIntegrable,
      intervalIntegral.integral_of_le (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh.le)
    calc |∫ s in Ioc t (t + h), (g n s - f₀ s)|
        ≤ ∫ s in Ioc t (t + h), |g n s - f₀ s| := abs_integral_le_integral_abs
      _ ≤ ∫ s, |g n s - f₀ s| :=
          setIntegral_le_integral ((hg_int n).sub hf₀_int).abs (.of_forall fun _ ↦ abs_nonneg _)
  -- RHS convergence.
  have hRHS : Tendsto (fun n ↦
      primitive Φ (h⁻¹ * ∫ s in t₁..(t₁ + h), g n s) -
        primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, g n s))
      atTop (𝓝 (primitive Φ (h⁻¹ * ∫ s in t₁..(t₁ + h), f s) -
        primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, f s))) := by
    have hpt_tendsto : ∀ t ∈ Icc 0 t₁,
        Tendsto (fun n ↦ primitive Φ (h⁻¹ * ∫ s in t..(t + h), g n s)) atTop
          (𝓝 (primitive Φ (h⁻¹ * ∫ s in t..(t + h), f s))) := fun t ht ↦ by
      rw [hf_avg_eq t ht, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa [mul_zero] using (tendsto_const_nhds (x := M * h⁻¹)).mul hg_L1)
      rw [Real.norm_eq_abs]
      calc |primitive Φ (h⁻¹ * ∫ s in t..(t + h), g n s) -
              primitive Φ (h⁻¹ * ∫ s in t..(t + h), f₀ s)|
          ≤ M * |(h⁻¹ * ∫ s in t..(t + h), g n s) - (h⁻¹ * ∫ s in t..(t + h), f₀ s)| :=
            abs_primitive_sub_le hΦ_cd.continuous hΦ_bdd _ _
        _ ≤ M * (h⁻¹ * ∫ s, |g n s - f₀ s|) := mul_le_mul_of_nonneg_left (havg_diff n t) hM
        _ = (M * h⁻¹) * ∫ s, |g n s - f₀ s| := by ring
    have ht0 := hpt_tendsto 0 (left_mem_Icc.mpr ht₁.le)
    rw [zero_add] at ht0
    exact (hpt_tendsto t₁ (right_mem_Icc.mpr ht₁.le)).sub ht0
  -- LHS convergence.
  have hLHS : Tendsto (fun n ↦ ∫ t in Ioo 0 t₁,
      Φ (h⁻¹ * ∫ s in t..(t + h), g n s) * ((g n (t + h) - g n t) / h))
      atTop (𝓝 (∫ t in Ioo 0 t₁,
        Φ (h⁻¹ * ∫ s in t..(t + h), f s) * ((f (t + h) - f t) / h))) := by
    have hshift_int : ∀ {u : ℝ → ℝ}, Integrable u volume →
        IntegrableOn (fun t ↦ (u (t + h) - u t) / h) (Ioo 0 t₁) volume := fun {u} hu ↦
      ((hu.comp_add_right h).sub hu).div_const h |>.integrableOn
    have hshift_L1 : ∀ {u : ℝ → ℝ}, Integrable u volume →
        ∫ t in Ioo 0 t₁, |(u (t + h) - u t) / h| ≤ (2 * h⁻¹) * ∫ s, |u s| := fun {u} hu ↦ by
      have h1 : ∫ t in Ioo 0 t₁, |(u (t + h) - u t) / h| ≤
          h⁻¹ * ((∫ t, |u (t + h)|) + ∫ t, |u t|) := by
        calc ∫ t in Ioo 0 t₁, |(u (t + h) - u t) / h|
            ≤ ∫ t, |(u (t + h) - u t) / h| :=
              setIntegral_le_integral (((hu.comp_add_right h).sub hu).div_const h).abs
                (.of_forall fun _ ↦ abs_nonneg _)
          _ ≤ ∫ t, h⁻¹ * (|u (t + h)| + |u t|) := by
              refine integral_mono (((hu.comp_add_right h).sub hu).div_const h).abs
                (((hu.comp_add_right h).abs.add hu.abs).const_mul h⁻¹) fun t ↦ ?_
              rw [abs_div, abs_of_pos hh, div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left (abs_sub _ _) (inv_nonneg.mpr hh.le)
          _ = h⁻¹ * ((∫ t, |u (t + h)|) + ∫ t, |u t|) := by
              rw [integral_const_mul, integral_add (hu.comp_add_right h).abs hu.abs]
      have htr : ∫ t, |u (t + h)| = ∫ t, |u t| := integral_add_right_eq_self (fun t ↦ |u t|) h
      rw [htr] at h1
      linarith
    have havg_f₀_cont : Continuous (fun t ↦ h⁻¹ * ∫ s in t..(t + h), f₀ s) := by
      have hprim : Continuous (fun τ ↦ ∫ s in (0 : ℝ)..τ, f₀ s) :=
        intervalIntegral.continuous_primitive (fun _ _ ↦ hf₀_int.intervalIntegrable) 0
      have heq : (fun t ↦ h⁻¹ * ∫ s in t..(t + h), f₀ s) =
          fun t ↦ h⁻¹ * ((∫ s in (0 : ℝ)..(t + h), f₀ s) - ∫ s in (0 : ℝ)..t, f₀ s) :=
        funext fun t ↦ by
          congr 1
          exact (intervalIntegral.integral_interval_sub_left
            hf₀_int.intervalIntegrable hf₀_int.intervalIntegrable).symm
      rw [heq]
      exact continuous_const.mul ((hprim.comp (continuous_id.add continuous_const)).sub hprim)
    have hLHS_f₀ : ∫ t in Ioo 0 t₁,
        Φ (h⁻¹ * ∫ s in t..(t + h), f s) * ((f (t + h) - f t) / h) =
        ∫ t in Ioo 0 t₁,
          Φ (h⁻¹ * ∫ s in t..(t + h), f₀ s) * ((f₀ (t + h) - f₀ t) / h) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hf_avg_eq t (Ioo_subset_Icc_self ht)]
      have ht1' : t ∈ Ioo 0 (t₁ + h) := ⟨ht.1, lt_trans ht.2 (by linarith)⟩
      have ht2' : t + h ∈ Ioo 0 (t₁ + h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp [f₀, ht1', ht2']
    rw [hLHS_f₀, tendsto_iff_norm_sub_tendsto_zero]
    have hbound : Tendsto (fun n ↦
        (L * h⁻¹ * ∫ s, |g n s - f₀ s|) * (2 * h⁻¹ * ((∫ s, |g n s - f₀ s|) + ∫ s, |f₀ s|)) +
          M * (2 * h⁻¹ * ∫ s, |g n s - f₀ s|)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ L * h⁻¹ * ∫ s, |g n s - f₀ s|) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := L * h⁻¹)).mul hg_L1
      have h2 : Tendsto (fun n ↦ 2 * h⁻¹ * ((∫ s, |g n s - f₀ s|) + ∫ s, |f₀ s|))
          atTop (𝓝 (2 * h⁻¹ * (0 + ∫ s, |f₀ s|))) :=
        tendsto_const_nhds.mul (hg_L1.add tendsto_const_nhds)
      have h3 : Tendsto (fun n ↦ M * (2 * h⁻¹ * ∫ s, |g n s - f₀ s|)) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := M)).mul
          ((tendsto_const_nhds (x := 2 * h⁻¹)).mul hg_L1)
      simpa [zero_mul, add_zero] using (h1.mul h2).add h3
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbound
    have hgn_int : IntegrableOn (fun t ↦ Φ (h⁻¹ * ∫ s in t..(t + h), g n s) *
        ((g n (t + h) - g n t) / h)) (Ioo 0 t₁) volume := by
      have hprim_gn : Continuous (fun τ ↦ ∫ s in (0 : ℝ)..τ, g n s) :=
        intervalIntegral.continuous_primitive (fun _ _ ↦ (hg_int n).intervalIntegrable) 0
      have havg_gn_cont : Continuous (fun t ↦ h⁻¹ * ∫ s in t..(t + h), g n s) := by
        have heq : (fun t ↦ h⁻¹ * ∫ s in t..(t + h), g n s) =
            fun t ↦ h⁻¹ * ((∫ s in (0 : ℝ)..(t + h), g n s) - ∫ s in (0 : ℝ)..t, g n s) :=
          funext fun t ↦ by
            congr 1
            exact (intervalIntegral.integral_interval_sub_left
              (hg_int n).intervalIntegrable (hg_int n).intervalIntegrable).symm
        rw [heq]
        exact continuous_const.mul
          ((hprim_gn.comp (continuous_id.add continuous_const)).sub hprim_gn)
      refine ((hshift_int (hg_int n)).norm.const_mul M).mono'
        ((hΦ_cd.continuous.comp havg_gn_cont).aestronglyMeasurable.mul
          (hshift_int (hg_int n)).1) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hΦ_bdd _) (abs_nonneg _)
    have hf₀_lhs_int : IntegrableOn (fun t ↦ Φ (h⁻¹ * ∫ s in t..(t + h), f₀ s) *
        ((f₀ (t + h) - f₀ t) / h)) (Ioo 0 t₁) volume := by
      refine ((hshift_int hf₀_int).norm.const_mul M).mono'
        ((hΦ_cd.continuous.comp havg_f₀_cont).aestronglyMeasurable.mul (hshift_int hf₀_int).1) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hΦ_bdd _) (abs_nonneg _)
    rw [← integral_sub hgn_int hf₀_lhs_int]
    calc ‖∫ t in Ioo 0 t₁, (Φ (h⁻¹ * ∫ s in t..(t + h), g n s) * ((g n (t + h) - g n t) / h) -
            Φ (h⁻¹ * ∫ s in t..(t + h), f₀ s) * ((f₀ (t + h) - f₀ t) / h))‖
        ≤ ∫ t in Ioo 0 t₁, ‖Φ (h⁻¹ * ∫ s in t..(t + h), g n s) * ((g n (t + h) - g n t) / h) -
            Φ (h⁻¹ * ∫ s in t..(t + h), f₀ s) * ((f₀ (t + h) - f₀ t) / h)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioo 0 t₁,
            ((L * h⁻¹ * ∫ s, |g n s - f₀ s|) * |(g n (t + h) - g n t) / h| +
              M * |((g n - f₀) (t + h) - (g n - f₀) t) / h|) := by
          refine integral_mono (hgn_int.sub hf₀_lhs_int).norm
            (((hshift_int (hg_int n)).abs.const_mul _).add
              ((hshift_int ((hg_int n).sub hf₀_int)).abs.const_mul M)) fun t ↦ ?_
          rw [Real.norm_eq_abs]
          have hsplit :
              Φ (h⁻¹ * ∫ s in t..(t + h), g n s) * ((g n (t + h) - g n t) / h) -
                Φ (h⁻¹ * ∫ s in t..(t + h), f₀ s) * ((f₀ (t + h) - f₀ t) / h) =
              (Φ (h⁻¹ * ∫ s in t..(t + h), g n s) - Φ (h⁻¹ * ∫ s in t..(t + h), f₀ s)) *
                ((g n (t + h) - g n t) / h) +
              Φ (h⁻¹ * ∫ s in t..(t + h), f₀ s) *
                (((g n - f₀) (t + h) - (g n - f₀) t) / h) := by
            simp only [Pi.sub_apply]; ring
          rw [hsplit]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            calc |Φ (h⁻¹ * ∫ s in t..(t + h), g n s) - Φ (h⁻¹ * ∫ s in t..(t + h), f₀ s)|
                ≤ L * |(h⁻¹ * ∫ s in t..(t + h), g n s) - (h⁻¹ * ∫ s in t..(t + h), f₀ s)| :=
                  hΦ_lip _ _
              _ ≤ L * (h⁻¹ * ∫ s, |g n s - f₀ s|) := mul_le_mul_of_nonneg_left (havg_diff n t) hL
              _ = L * h⁻¹ * ∫ s, |g n s - f₀ s| := by ring
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hΦ_bdd _) (abs_nonneg _)
      _ = (L * h⁻¹ * ∫ s, |g n s - f₀ s|) * (∫ t in Ioo 0 t₁, |(g n (t + h) - g n t) / h|) +
            M * (∫ t in Ioo 0 t₁, |((g n - f₀) (t + h) - (g n - f₀) t) / h|) := by
          rw [integral_add ((hshift_int (hg_int n)).abs.const_mul _)
              ((hshift_int ((hg_int n).sub hf₀_int)).abs.const_mul M),
            integral_const_mul, integral_const_mul]
      _ ≤ (L * h⁻¹ * ∫ s, |g n s - f₀ s|) * (2 * h⁻¹ * ((∫ s, |g n s - f₀ s|) + ∫ s, |f₀ s|)) +
            M * (2 * h⁻¹ * ∫ s, |g n s - f₀ s|) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_left
              ((hshift_L1 (hg_int n)).trans
                (mul_le_mul_of_nonneg_left (hg_norm_le n) (by positivity)))
              (mul_nonneg (mul_nonneg hL (inv_nonneg.mpr hh.le))
                (integral_nonneg fun _ ↦ abs_nonneg _))
          · exact mul_le_mul_of_nonneg_left (hshift_L1 ((hg_int n).sub hf₀_int)) hM
  have hEq : ∀ n, ∫ t in Ioo 0 t₁,
        Φ (h⁻¹ * ∫ s in t..(t + h), g n s) * ((g n (t + h) - g n t) / h) =
      primitive Φ (h⁻¹ * ∫ s in t₁..(t₁ + h), g n s) -
        primitive Φ (h⁻¹ * ∫ s in (0 : ℝ)..h, g n s) :=
    fun n ↦ steklov_ftc_convex_continuous ht₁ hΦ_cd (hg_cont n)
  exact tendsto_nhds_unique (hLHS.congr fun n ↦ hEq n) hRHS

/-! ### `L¹` and Bochner `L²` convergence of forward Steklov averages -/

/-- The shear `(x, a) ↦ (x + g a, a)` preserves any product measure `μ × ν` when `μ` is
right-translation invariant. -/
private lemma measurePreserving_shear_snd {G : Type*} [MeasurableSpace G] [AddGroup G]
    [MeasurableAdd₂ G] {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {g : α → G} (hg : Measurable g) :
    MeasurePreserving (fun p : G × α ↦ (p.1 + g p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hmeas : Measurable (fun p : G × α ↦ (p.1 + g p.2, p.2)) :=
    (measurable_fst.add (hg.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS, Measure.prod_apply_symm (hmeas hS), Measure.prod_apply_symm hS]
  refine lintegral_congr fun a ↦ ?_
  have hpre : (fun x : G ↦ (x, a)) ⁻¹' ((fun p : G × α ↦ (p.1 + g p.2, p.2)) ⁻¹' S) =
      (fun x : G ↦ x + g a) ⁻¹' ((fun x : G ↦ (x, a)) ⁻¹' S) := rfl
  rw [hpre]
  exact measure_preimage_add_right μ (g a) _

/-- Forward Steklov averages of an `L¹(Q_T)` function converge in `L¹(Q_{t₁})` as `h → 0⁺`. -/
theorem steklov_tendsto_L1_cyl {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : MeasurableSet Ω) {t₁ T : ℝ} (ht₁T : t₁ < T)
    {H : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hH : Integrable H (parabolicCylinderMeasure Ω T)) :
    Tendsto (fun h : ℝ ↦ ∫ z,
        |(h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s)) - H z| ∂parabolicCylinderMeasure Ω t₁)
      (𝓝[>] 0) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin N)
  let Q : Set (E × ℝ) := Ω ×ˢ Ioo 0 T
  have hQ_meas : MeasurableSet Q := hΩ.prod measurableSet_Ioo
  let H₀ : E × ℝ → ℝ := Q.indicator H
  have hadd (z : E × ℝ) (s : ℝ) : z + ((0 : E), s) = (z.1, z.2 + s) :=
    Prod.ext (add_zero z.1) rfl
  have hcyl_eq : parabolicCylinderMeasure Ω T =
      ((volume : Measure E).prod (volume : Measure ℝ)).restrict Q := by
    rw [parabolicCylinderMeasure_def, Measure.prod_restrict]
  have hH₀_int : Integrable H₀ ((volume : Measure E).prod (volume : Measure ℝ)) := by
    rw [integrable_indicator_iff hQ_meas]
    change Integrable H _
    rwa [← hcyl_eq]
  have hH₀_mem : MemLp H₀ 1 ((volume : Measure E).prod (volume : Measure ℝ)) :=
    memLp_one_iff_integrable.mpr hH₀_int
  have hsh (s : ℝ) : Integrable (fun z : E × ℝ ↦ |H₀ (z.1, z.2 + s)|)
      ((volume : Measure E).prod (volume : Measure ℝ)) := by
    simpa only [hadd] using (hH₀_int.comp_add_right ((0 : E), s)).abs
  have hsh_sub (s : ℝ) : Integrable (fun z : E × ℝ ↦ |H₀ (z.1, z.2 + s) - H₀ z|)
      ((volume : Measure E).prod (volume : Measure ℝ)) := by
    simpa only [Pi.sub_apply, hadd] using ((hH₀_int.comp_add_right ((0 : E), s)).sub hH₀_int).abs
  have htr : Tendsto (fun s : ℝ ↦ ∫ z : E × ℝ, |H₀ (z.1, z.2 + s) - H₀ z|
      ∂((volume : Measure E).prod (volume : Measure ℝ))) (𝓝 0) (𝓝 0) := by
    have ht := (hH₀_mem.tendsto_eLpNorm_comp_add_sub le_rfl ENNReal.one_ne_top).comp
      (show Tendsto (fun s : ℝ ↦ ((0 : E), s)) (𝓝 0) (𝓝 ((0 : E), (0 : ℝ))) from
        tendsto_const_nhds.prodMk_nhds tendsto_id)
    have ht' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
    simp only [ENNReal.toReal_zero] at ht'
    refine ht'.congr fun s ↦ ?_
    have hint_s : Integrable (fun z : E × ℝ ↦ H₀ (z + ((0 : E), s)) - H₀ z)
        ((volume : Measure E).prod (volume : Measure ℝ)) :=
      (hH₀_int.comp_add_right ((0 : E), s)).sub hH₀_int
    have hnorm := eLpNorm_one_eq_lintegral_eNorm hint_s.aestronglyMeasurable
    change (eLpNorm (fun z : E × ℝ ↦ H₀ (z + ((0 : E), s)) - H₀ z) 1
      ((volume : Measure E).prod (volume : Measure ℝ))).toReal = _
    rw [hnorm]
    have hl : (∫⁻ z : E × ℝ, ‖H₀ (z + ((0 : E), s)) - H₀ z‖ₑ
        ∂((volume : Measure E).prod (volume : Measure ℝ))) =
        ENNReal.ofReal (∫ z : E × ℝ, |H₀ (z.1, z.2 + s) - H₀ z|
          ∂((volume : Measure E).prod (volume : Measure ℝ))) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hsh_sub s) (.of_forall fun _ ↦ abs_nonneg _)]
      refine lintegral_congr fun z ↦ ?_
      rw [hadd, Real.eNorm_eq_ofReal_abs]
    rw [hl, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htr (ε / 2) (half_pos hε))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos (sub_pos.mpr ht₁T))] with h hh
  have hh_pos : 0 < h := hh.1
  have hh_δ : h < δ := hh.2.trans_le (min_le_left _ _)
  have hh_T : t₁ + h < T := by linarith [hh.2.trans_le (min_le_right _ _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _),
    parabolicCylinderMeasure_def]
  have hQ1_eq : (volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁)) =
      ((volume : Measure E).prod (volume : Measure ℝ)).restrict (Ω ×ˢ Ioo 0 t₁) :=
    Measure.prod_restrict Ω (Ioo 0 t₁)
  have hfin_h := isFiniteMeasure_Ioo 0 h
  have hshear : MeasurePreserving (fun p : (E × ℝ) × ℝ ↦ (p.1 + ((0 : E), p.2), p.2))
      (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h)))
      (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h))) :=
    measurePreserving_shear_snd (measurable_const.prodMk measurable_id)
  have hH₀_shift_meas : AEStronglyMeasurable
      (fun p : (E × ℝ) × ℝ ↦ H₀ (p.1.1, p.1.2 + p.2))
      (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h))) := by
    have h1 := hH₀_int.1.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp hshear.quasiMeasurePreserving)
    simpa only [Function.comp_def, hadd] using h1
  have hF_meas : AEStronglyMeasurable
      (fun p : (E × ℝ) × ℝ ↦ |H₀ (p.1.1, p.1.2 + p.2) - H₀ p.1|)
      (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h))) := by
    have h2 : AEStronglyMeasurable (fun p : (E × ℝ) × ℝ ↦ H₀ p.1)
        (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h))) :=
      hH₀_int.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact (hH₀_shift_meas.sub h2).norm
  have hF_int_vol : Integrable (fun p : (E × ℝ) × ℝ ↦ |H₀ (p.1.1, p.1.2 + p.2) - H₀ p.1|)
      (((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h))) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨.of_forall hsh_sub, ?_⟩
    simp_rw [Real.norm_eq_abs, abs_abs]
    refine Integrable.mono'
      (integrable_const (2 * ∫ z : E × ℝ, |H₀ z|
        ∂((volume : Measure E).prod (volume : Measure ℝ))))
      (by simpa only [Function.comp_def, Prod.swap_prod_mk] using
        hF_meas.prod_swap.integral_prod_right') ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have h1 : ∫ z : E × ℝ, |H₀ (z.1, z.2 + s) - H₀ z|
          ∂((volume : Measure E).prod (volume : Measure ℝ)) ≤
        (∫ z : E × ℝ, |H₀ (z.1, z.2 + s)|
          ∂((volume : Measure E).prod (volume : Measure ℝ))) +
        ∫ z : E × ℝ, |H₀ z|
          ∂((volume : Measure E).prod (volume : Measure ℝ)) := by
      calc ∫ z : E × ℝ, |H₀ (z.1, z.2 + s) - H₀ z|
              ∂((volume : Measure E).prod (volume : Measure ℝ))
          ≤ ∫ z : E × ℝ, (|H₀ (z.1, z.2 + s)| + |H₀ z|)
              ∂((volume : Measure E).prod (volume : Measure ℝ)) :=
            integral_mono (hsh_sub s) ((hsh s).add hH₀_int.abs) fun z ↦ abs_sub _ _
        _ = (∫ z : E × ℝ, |H₀ (z.1, z.2 + s)|
              ∂((volume : Measure E).prod (volume : Measure ℝ))) +
            ∫ z : E × ℝ, |H₀ z|
              ∂((volume : Measure E).prod (volume : Measure ℝ)) :=
            integral_add (hsh s) hH₀_int.abs
    have htr_eq : ∫ z : E × ℝ, |H₀ (z.1, z.2 + s)|
          ∂((volume : Measure E).prod (volume : Measure ℝ)) =
        ∫ z : E × ℝ, |H₀ z|
          ∂((volume : Measure E).prod (volume : Measure ℝ)) := by
      simpa only [hadd] using integral_add_right_eq_self
        (μ := (volume : Measure E).prod (volume : Measure ℝ))
        (fun z : E × ℝ ↦ |H₀ z|) ((0 : E), s)
    rw [htr_eq] at h1
    linarith
  have hprod_le :
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))).prod (volume.restrict (Ioo 0 h)) ≤
      ((volume : Measure E).prod (volume : Measure ℝ)).prod (volume.restrict (Ioo 0 h)) :=
    Measure.prod_mono (by rw [hQ1_eq]; exact Measure.restrict_le_self) le_rfl
  have hF_int_μ₁ : Integrable (fun p : (E × ℝ) × ℝ ↦ |H₀ (p.1.1, p.1.2 + p.2) - H₀ p.1|)
      (((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))).prod
        (volume.restrict (Ioo 0 h))) :=
    hF_int_vol.mono_measure hprod_le
  have hH₀_shift_μ₁ : AEStronglyMeasurable (fun p : (E × ℝ) × ℝ ↦ H₀ (p.1.1, p.1.2 + p.2))
      (((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))).prod
        (volume.restrict (Ioo 0 h))) :=
    hH₀_shift_meas.mono_measure hprod_le
  -- Pointwise bound on `Ω × Ioo 0 t₁`.
  have hpt : ∀ᵐ z ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))),
      |(h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s)) - H z| ≤
      h⁻¹ * ∫ s in Ioo 0 h, |H₀ (z.1, z.2 + s) - H₀ z| := by
    have hmem : ∀ᵐ z ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))),
        z ∈ Ω ×ˢ Ioo 0 t₁ := by
      rw [hQ1_eq]; exact ae_restrict_mem (hΩ.prod measurableSet_Ioo)
    filter_upwards [hmem, hF_int_μ₁.prod_right_ae, hH₀_shift_μ₁.prodMk_left] with z hz hz_int hz_sm
    have hHz : H₀ z = H z := by
      simp [H₀, Q, hz.1, hz.2.1, hz.2.2.trans ht₁T]
    have hshift : ∫ s in z.2..(z.2 + h), H (z.1, s) = ∫ s in Ioo 0 h, H₀ (z.1, z.2 + s) := by
      have hc := intervalIntegral.integral_comp_add_left (fun s ↦ H (z.1, s)) z.2 (a := (0 : ℝ))
        (b := h)
      rw [add_zero] at hc
      rw [← hc, intervalIntegral.integral_of_le hh_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hmemQ : (z.1, z.2 + s) ∈ Q :=
        ⟨hz.1, by linarith [hz.2.1, hs.1], by linarith [hz.2.2, hs.2]⟩
      simp [H₀, hmemQ]
    have hsub_eq : (h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s)) - H z =
        h⁻¹ * ∫ s in Ioo 0 h, (H₀ (z.1, z.2 + s) - H₀ z) := by
      rw [hshift, ← hHz]
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ H₀ z) (Ioo 0 h) volume := integrable_const _
      have hH₀_s : IntegrableOn (fun s ↦ H₀ (z.1, z.2 + s)) (Ioo 0 h) volume := by
        have h1 : IntegrableOn (fun s ↦ |H₀ (z.1, z.2 + s) - H₀ z| + |H₀ z|) (Ioo 0 h) volume :=
          hz_int.add (integrable_const _)
        refine h1.mono' hz_sm (.of_forall fun s ↦ ?_)
        rw [Real.norm_eq_abs]
        simpa [sub_add_cancel] using abs_add_le (H₀ (z.1, z.2 + s) - H₀ z) (H₀ z)
      rw [integral_sub hH₀_s hconst_int, setIntegral_const, smul_eq_mul, Measure.real,
        Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hh_pos.le]
      field_simp [hh_pos.ne']
    rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hh_pos.le)
  -- Check integrability of LHS and apply Fubini to RHS.
  have hLHS_int : Integrable (fun z ↦ |(h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s)) - H z|)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))) := by
    have hsm_avg : AEStronglyMeasurable (fun z ↦ h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s))
        ((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))) := by
      have hae : (fun z ↦ h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s))
          =ᵐ[(volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))]
          fun z ↦ h⁻¹ * ∫ s in Ioo 0 h, H₀ (z.1, z.2 + s) := by
        have hmem : ∀ᵐ z ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))),
            z ∈ Ω ×ˢ Ioo 0 t₁ := by
          rw [hQ1_eq]; exact ae_restrict_mem (hΩ.prod measurableSet_Ioo)
        filter_upwards [hmem] with z hz
        congr 1
        have hc := intervalIntegral.integral_comp_add_left (fun s ↦ H (z.1, s)) z.2 (a := (0 : ℝ))
          (b := h)
        rw [add_zero] at hc
        rw [← hc, intervalIntegral.integral_of_le hh_pos.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hmemQ : (z.1, z.2 + s) ∈ Q :=
          ⟨hz.1, by linarith [hz.2.1, hs.1], by linarith [hz.2.2, hs.2]⟩
        simp [H₀, hmemQ]
      exact (hH₀_shift_μ₁.integral_prod_right'.const_mul h⁻¹).congr hae.symm
    have hH_μ₁ : Integrable H ((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))) :=
      hH.mono_measure (by
        rw [parabolicCylinderMeasure_def]
        exact Measure.prod_mono le_rfl
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁T.le) le_rfl))
    refine (hF_int_μ₁.integral_prod_left.const_mul h⁻¹).mono' (hsm_avg.sub hH_μ₁.1).norm ?_
    filter_upwards [hpt] with z hz
    rw [Real.norm_eq_abs, abs_abs]
    exact hz
  have hchain : ∫ z, |(h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s)) - H z|
        ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))) ≤
      h⁻¹ * ∫ s in Ioo 0 h, ∫ z : E × ℝ, |H₀ (z.1, z.2 + s) - H₀ z|
        ∂((volume : Measure E).prod (volume : Measure ℝ)) := by
    calc ∫ z, |(h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s)) - H z|
            ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁)))
        ≤ ∫ z, h⁻¹ * (∫ s in Ioo 0 h, |H₀ (z.1, z.2 + s) - H₀ z|)
            ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))) :=
          integral_mono_ae hLHS_int (hF_int_μ₁.integral_prod_left.const_mul h⁻¹) hpt
      _ = h⁻¹ * ∫ z, (∫ s in Ioo 0 h, |H₀ (z.1, z.2 + s) - H₀ z|)
            ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))) := integral_const_mul h⁻¹ _
      _ = h⁻¹ * ∫ s in Ioo 0 h, ∫ z, |H₀ (z.1, z.2 + s) - H₀ z|
            ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁))) := by
          rw [integral_integral_swap (f := fun z s ↦ |H₀ (z.1, z.2 + s) - H₀ z|) hF_int_μ₁]
      _ ≤ h⁻¹ * ∫ s in Ioo 0 h, ∫ z : E × ℝ, |H₀ (z.1, z.2 + s) - H₀ z|
            ∂((volume : Measure E).prod (volume : Measure ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh_pos.le)
          refine integral_mono hF_int_μ₁.integral_prod_right
            hF_int_vol.integral_prod_right fun s ↦ ?_
          rw [hQ1_eq]
          exact setIntegral_le_integral (hsh_sub s) (.of_forall fun _ ↦ abs_nonneg _)
  have hinner_le : ∫ s in Ioo 0 h, ∫ z : E × ℝ, |H₀ (z.1, z.2 + s) - H₀ z|
        ∂((volume : Measure E).prod (volume : Measure ℝ)) ≤
      h * (ε / 2) := by
    calc ∫ s in Ioo 0 h, ∫ z : E × ℝ, |H₀ (z.1, z.2 + s) - H₀ z|
            ∂((volume : Measure E).prod (volume : Measure ℝ))
        ≤ ∫ _s in Ioo 0 h, (ε / 2) := by
          refine integral_mono_ae hF_int_vol.integral_prod_right (integrable_const (ε / 2)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsd : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans hh_δ
          have hlt := hδ hsd
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hlt
          exact hlt.le
      _ = h * (ε / 2) := by
          simp [smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hh_pos.le]
  calc ∫ z, |(h⁻¹ * ∫ s in z.2..(z.2 + h), H (z.1, s)) - H z|
          ∂((volume.restrict Ω).prod (volume.restrict (Ioo 0 t₁)))
      ≤ h⁻¹ * (h * (ε / 2)) :=
        hchain.trans (mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr hh_pos.le))
    _ = ε / 2 := by field_simp [hh_pos.ne']
    _ < ε := half_lt_self hε

/-- Forward Steklov averages of a Bochner `L²(0, T; X)` function converge in `L²(0, t₁; X)` as
`h → 0⁺`. -/
theorem steklov_tendsto_L2_bochner {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {t₁ T : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T)
    {g : ℝ → X} (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) :
    Tendsto (fun h : ℝ ↦ ∫ t in Ioo 0 t₁, ‖(h⁻¹ • ∫ s in t..(t + h), g s) - g t‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let g₀ : ℝ → X := (Ioo 0 T).indicator g
  have hg₀_mem : MemLp g₀ 2 volume := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    exact hg
  have htr : Tendsto (fun s : ℝ ↦ ∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have ht := hg₀_mem.tendsto_eLpNorm_comp_add_sub (by norm_num) ENNReal.ofNat_ne_top
    have ht' := (continuous_pow 2).continuousAt.tendsto.comp
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht)
    simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at ht'
    refine ht'.congr fun s ↦ ?_
    have hdiff : MemLp (fun t : ℝ ↦ g₀ (t + s) - g₀ t) 2 volume :=
      (hg₀_mem.comp_measurePreserving (measurePreserving_add_right volume s)).sub hg₀_mem
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hnorm := MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top hdiff
    change ((eLpNorm (fun t : ℝ ↦ g₀ (t + s) - g₀ t) 2 volume).toReal) ^ 2 = _
    rw [hnorm, ENNReal.toReal_ofReal (by positivity), h2]
    have hnn : 0 ≤ ∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ (2 : ℝ) :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hsq : ((∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ 2 =
        ∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
    rw [hsq]
    exact integral_congr_ae (.of_forall fun t ↦ Real.rpow_two _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp htr (ε / 2) (half_pos hε))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos (sub_pos.mpr ht₁T))] with h hh
  have hh_pos : 0 < h := hh.1
  have hh_δ : h < δ := hh.2.trans_le (min_le_left _ _)
  have hh_T : t₁ + h < T := by linarith [hh.2.trans_le (min_le_right _ _)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hfin_h := isFiniteMeasure_Ioo 0 h
  have hfin_t₁ := isFiniteMeasure_Ioo 0 t₁
  have hshear : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2))
      (volume.prod (volume.restrict (Ioo 0 h))) (volume.prod (volume.restrict (Ioo 0 h))) :=
    measurePreserving_shear_snd measurable_id
  have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖g₀ (p.1 + p.2) - g₀ p.1‖ ^ 2)
      (volume.prod (volume.restrict (Ioo 0 h))) :=
    ((hg₀_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp hshear.quasiMeasurePreserving)).sub
      (hg₀_mem.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).norm.pow 2
  have hF_int_vol : Integrable (fun p : ℝ × ℝ ↦ ‖g₀ (p.1 + p.2) - g₀ p.1‖ ^ 2)
      (volume.prod (volume.restrict (Ioo 0 h))) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨.of_forall fun s ↦ ?_, ?_⟩
    · exact ((hg₀_mem.comp_measurePreserving (measurePreserving_add_right volume s)).sub
        hg₀_mem).norm.integrable_sq
    · simp_rw [Real.norm_eq_abs, abs_pow, abs_norm]
      refine Integrable.mono' (integrable_const (4 * ∫ t : ℝ, ‖g₀ t‖ ^ 2))
        (by simpa only [Function.comp_def, Prod.swap_prod_mk] using
          hF_meas.prod_swap.integral_prod_right') ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      have hint_tr : Integrable (fun t : ℝ ↦ ‖g₀ (t + s)‖ ^ 2) volume :=
        (hg₀_mem.comp_measurePreserving (measurePreserving_add_right volume s)).norm.integrable_sq
      have h1 : ∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ 2 ≤
          2 * (∫ t : ℝ, ‖g₀ (t + s)‖ ^ 2) + 2 * (∫ t : ℝ, ‖g₀ t‖ ^ 2) := by
        calc ∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ 2
            ≤ ∫ t : ℝ, (2 * ‖g₀ (t + s)‖ ^ 2 + 2 * ‖g₀ t‖ ^ 2) := by
              refine integral_mono
                (((hg₀_mem.comp_measurePreserving
                  (measurePreserving_add_right volume s)).sub hg₀_mem).norm.integrable_sq)
                ((hint_tr.const_mul 2).add (hg₀_mem.norm.integrable_sq.const_mul 2)) fun t ↦ ?_
              have htri : ‖g₀ (t + s) - g₀ t‖ ≤ ‖g₀ (t + s)‖ + ‖g₀ t‖ := norm_sub_le _ _
              nlinarith [norm_nonneg (g₀ (t + s) - g₀ t), norm_nonneg (g₀ (t + s)),
                norm_nonneg (g₀ t), sq_nonneg (‖g₀ (t + s)‖ - ‖g₀ t‖)]
          _ = 2 * (∫ t : ℝ, ‖g₀ (t + s)‖ ^ 2) + 2 * (∫ t : ℝ, ‖g₀ t‖ ^ 2) := by
              rw [integral_add (hint_tr.const_mul 2) (hg₀_mem.norm.integrable_sq.const_mul 2),
                integral_const_mul, integral_const_mul]
      have htr_eq : ∫ t : ℝ, ‖g₀ (t + s)‖ ^ 2 = ∫ t : ℝ, ‖g₀ t‖ ^ 2 :=
        integral_add_right_eq_self (fun t : ℝ ↦ ‖g₀ t‖ ^ 2) s
      rw [htr_eq] at h1
      linarith
  have hF_int_t₁ : Integrable (fun p : ℝ × ℝ ↦ ‖g₀ (p.1 + p.2) - g₀ p.1‖ ^ 2)
      ((volume.restrict (Ioo 0 t₁)).prod (volume.restrict (Ioo 0 h))) :=
    hF_int_vol.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  -- Pointwise Cauchy-Schwarz bound on `Ioo 0 t₁`.
  have hg_int_T : IntegrableOn g (Ioo 0 T) volume := by
    have hfin_T := isFiniteMeasure_Ioo 0 T
    exact hg.integrable one_le_two
  have hg₀_int : Integrable g₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg_int_T
  have hpt : ∀ᵐ t ∂volume.restrict (Ioo 0 t₁),
      ‖(h⁻¹ • ∫ s in t..(t + h), g s) - g t‖ ^ 2 ≤
        h⁻¹ * ∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hF_int_t₁.prod_right_ae] with t ht ht_int
    have hg0_t : g₀ t = g t := by simp [g₀, ht.1, ht.2.trans ht₁T]
    have hshift : ∫ s in t..(t + h), g s = ∫ s in Ioo 0 h, g₀ (t + s) := by
      have hc := intervalIntegral.integral_comp_add_left g t (a := (0 : ℝ)) (b := h)
      rw [add_zero] at hc
      rw [← hc, intervalIntegral.integral_of_le hh_pos.le, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hmem : t + s ∈ Ioo 0 T := ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      simp [g₀, hmem]
    have hsub_eq : (h⁻¹ • ∫ s in t..(t + h), g s) - g t =
        h⁻¹ • ∫ s in Ioo 0 h, (g₀ (t + s) - g₀ t) := by
      rw [hshift, ← hg0_t,
        integral_sub ((hg₀_int.comp_add_left t).integrableOn) (integrable_const (g₀ t)),
        setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hh_pos.le,
        smul_sub, smul_smul, inv_mul_cancel₀ hh_pos.ne', one_smul]
    rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh_pos)]
    have hnorm_le : ‖∫ s in Ioo 0 h, (g₀ (t + s) - g₀ t)‖ ≤
        ∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ := norm_integral_le_integral_norm _
    have hmem2 : MemLp (fun s ↦ ‖g₀ (t + s) - g₀ t‖) 2 (volume.restrict (Ioo 0 h)) := by
      refine memLp_two_iff_integrable_sq_norm ?_ |>.mpr ?_
      · exact ((hg₀_int.comp_add_left t).integrableOn.1.sub aestronglyMeasurable_const).norm
      · simpa only [Real.norm_eq_abs, sq_abs] using ht_int
    have hcs := integral_mul_le_L2_sqrt (memLp_const (1 : ℝ)) hmem2
    simp only [one_mul, one_pow, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hh_pos.le] at hcs
    have hsq_le : (∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖) ^ 2 ≤
        h * ∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ ^ 2 := by
      calc (∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖) ^ 2
          ≤ (√h * √(∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun _ ↦ norm_nonneg _) hcs 2
        _ = (√h) ^ 2 * (√(∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ ^ 2)) ^ 2 := mul_pow _ _ 2
        _ = h * ∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ ^ 2 := by
            rw [Real.sq_sqrt hh_pos.le, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    calc (h⁻¹ * ‖∫ s in Ioo 0 h, (g₀ (t + s) - g₀ t)‖) ^ 2
        ≤ (h⁻¹ * ∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hh_pos.le) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hh_pos.le)) 2
      _ = h⁻¹ ^ 2 * (∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖) ^ 2 := mul_pow _ _ 2
      _ ≤ h⁻¹ ^ 2 * (h * ∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
      _ = h⁻¹ * ∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ ^ 2 := by field_simp [hh_pos.ne']
  -- Integrability of LHS and Fubini on RHS.
  have hLHS_int : IntegrableOn (fun t ↦ ‖(h⁻¹ • ∫ s in t..(t + h), g s) - g t‖ ^ 2)
      (Ioo 0 t₁) volume := by
    have hcont : ContinuousOn (fun t ↦ h⁻¹ • ∫ s in t..(t + h), g s) (Icc 0 t₁) := by
      have hT_pos : 0 ≤ T := (ht₁.trans ht₁T).le
      have hprim := intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT_pos).mpr hg_int_T)
        (a := (0 : ℝ)) (by simp [hT_pos])
      rw [uIcc_of_le hT_pos] at hprim
      have hcomp : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..(t + h), g s) (Icc 0 t₁) :=
        hprim.comp (continuousOn_id.add continuousOn_const) fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdiff := (continuousOn_const (c := h⁻¹)).smul (hcomp.sub
        (hprim.mono (Icc_subset_Icc_right ht₁T.le)))
      refine hdiff.congr fun t ht ↦ ?_
      congr 1
      exact (intervalIntegral.integral_interval_sub_left
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [ht.1])).mpr
          (hg_int_T.mono_set (Ioo_subset_Ioo_right (by linarith [ht.2]))))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          (hg_int_T.mono_set (Ioo_subset_Ioo_right (ht.2.trans ht₁T.le))))).symm
    have hsm : AEStronglyMeasurable (fun t ↦ ‖(h⁻¹ • ∫ s in t..(t + h), g s) - g t‖ ^ 2)
        (volume.restrict (Ioo 0 t₁)) :=
      (((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).sub
        (hg.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Ioo_subset_Ioo_right ht₁T.le) le_rfl))).norm.pow 2
    refine (hF_int_t₁.integral_prod_left.const_mul h⁻¹).mono' hsm ?_
    filter_upwards [hpt] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ht
  have hchain : ∫ t in Ioo 0 t₁, ‖(h⁻¹ • ∫ s in t..(t + h), g s) - g t‖ ^ 2 ≤
      h⁻¹ * ∫ s in Ioo 0 h, ∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ 2 := by
    calc ∫ t in Ioo 0 t₁, ‖(h⁻¹ • ∫ s in t..(t + h), g s) - g t‖ ^ 2
        ≤ ∫ t in Ioo 0 t₁, h⁻¹ * ∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ ^ 2 :=
          integral_mono_ae hLHS_int (hF_int_t₁.integral_prod_left.const_mul h⁻¹) hpt
      _ = h⁻¹ * ∫ t in Ioo 0 t₁, ∫ s in Ioo 0 h, ‖g₀ (t + s) - g₀ t‖ ^ 2 :=
          integral_const_mul h⁻¹ _
      _ = h⁻¹ * ∫ s in Ioo 0 h, ∫ t in Ioo 0 t₁, ‖g₀ (t + s) - g₀ t‖ ^ 2 := by
          rw [integral_integral_swap (f := fun t s ↦ ‖g₀ (t + s) - g₀ t‖ ^ 2) hF_int_t₁]
      _ ≤ h⁻¹ * ∫ s in Ioo 0 h, ∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh_pos.le)
          refine integral_mono hF_int_t₁.integral_prod_right
            hF_int_vol.integral_prod_right fun s ↦ ?_
          exact setIntegral_le_integral
            (((hg₀_mem.comp_measurePreserving (measurePreserving_add_right volume s)).sub
              hg₀_mem).norm.integrable_sq) (.of_forall fun _ ↦ sq_nonneg _)
  have hinner_le : ∫ s in Ioo 0 h, ∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ 2 ≤ h * (ε / 2) := by
    calc ∫ s in Ioo 0 h, ∫ t : ℝ, ‖g₀ (t + s) - g₀ t‖ ^ 2
        ≤ ∫ _s in Ioo 0 h, (ε / 2) := by
          refine integral_mono_ae hF_int_vol.integral_prod_right (integrable_const (ε / 2)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          have hsd : dist s 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans hh_δ
          have hlt := hδ hsd
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hlt
          exact hlt.le
      _ = h * (ε / 2) := by
          simp [smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hh_pos.le]
  calc ∫ t in Ioo 0 t₁, ‖(h⁻¹ • ∫ s in t..(t + h), g s) - g t‖ ^ 2
      ≤ h⁻¹ * (h * (ε / 2)) :=
        hchain.trans (mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr hh_pos.le))
    _ = ε / 2 := by field_simp [hh_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Smooth bounded nondecreasing truncation sequence -/

/-- Piecewise-linear continuous derivative approximation of `1_{(k, ∞)}` supported in
`[k, k + m + 2]`. -/
def truncDeriv (k : ℝ) (m : ℕ) (s : ℝ) : ℝ :=
  min 1 (min (max ((s - k) * (m + 1 : ℝ)) 0) (max (k + (m + 2 : ℝ) - s) 0))

/-- Definitional unfolding of `truncDeriv`. -/
theorem truncDeriv_def (k : ℝ) (m : ℕ) (s : ℝ) :
    truncDeriv k m s =
      min 1 (min (max ((s - k) * (m + 1 : ℝ)) 0) (max (k + (m + 2 : ℝ) - s) 0)) := by
  rfl

/-- Smooth (`C¹`) bounded nondecreasing approximation of `(r - k)⁺`. -/
def truncPhi (k : ℝ) (m : ℕ) (r : ℝ) : ℝ := ∫ s in (0 : ℝ)..r, truncDeriv k m s

/-- Definitional unfolding of `truncPhi`. -/
theorem truncPhi_def (k : ℝ) (m : ℕ) (r : ℝ) :
    truncPhi k m r = ∫ s in (0 : ℝ)..r, truncDeriv k m s := by
  rfl

/-- Convex primitive of `truncPhi k m`, approximating `½ ((r - k)⁺)²`. -/
def truncPsi (k : ℝ) (m : ℕ) (r : ℝ) : ℝ := primitive (truncPhi k m) r

/-- Definitional unfolding of `truncPsi` as `primitive (truncPhi k m)`. -/
theorem truncPsi_def (k : ℝ) (m : ℕ) (r : ℝ) : truncPsi k m r = primitive (truncPhi k m) r := by
  rfl

/-- The smooth truncation `truncPhi k m` vanishes at `0`. -/
@[simp]
theorem truncPhi_zero (k : ℝ) (m : ℕ) : truncPhi k m 0 = 0 := by
  simp [truncPhi]

/-- The convex truncation primitive `truncPsi k m` vanishes at `0`. -/
@[simp]
theorem truncPsi_zero (k : ℝ) (m : ℕ) : truncPsi k m 0 = 0 := by
  simp [truncPsi]

/-- The piecewise-linear truncation derivative `truncDeriv k m` is continuous. -/
theorem continuous_truncDeriv (k : ℝ) (m : ℕ) : Continuous (truncDeriv k m) :=
  continuous_const.min
    ((((continuous_id.sub continuous_const).mul continuous_const).max continuous_const).min
      ((continuous_const.sub continuous_id).max continuous_const))

/-- Nonnegativity of `truncDeriv k m`. -/
theorem truncDeriv_nonneg (k : ℝ) (m : ℕ) (s : ℝ) : 0 ≤ truncDeriv k m s :=
  le_min zero_le_one (le_min (le_max_right _ _) (le_max_right _ _))

/-- Upper bound `truncDeriv k m s ≤ 1`. -/
theorem truncDeriv_le_one (k : ℝ) (m : ℕ) (s : ℝ) : truncDeriv k m s ≤ 1 :=
  min_le_left _ _

/-- `truncDeriv k m s` vanishes for `s ≤ k`. -/
theorem truncDeriv_eq_zero_of_le (k : ℝ) (m : ℕ) {s : ℝ} (hs : s ≤ k) : truncDeriv k m s = 0 := by
  have h1 : (s - k) * (m + 1 : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  unfold truncDeriv
  rw [max_eq_right h1, min_eq_left (le_max_right _ _), min_eq_right zero_le_one]

/-- `truncDeriv k m` vanishes at the threshold `k`. -/
@[simp]
theorem truncDeriv_self (k : ℝ) (m : ℕ) : truncDeriv k m k = 0 :=
  truncDeriv_eq_zero_of_le k m le_rfl

/-- `truncDeriv k m s` vanishes for `s ≥ k + m + 2`. -/
theorem truncDeriv_eq_zero_of_ge (k : ℝ) (m : ℕ) {s : ℝ} (hs : k + (m + 2 : ℝ) ≤ s) :
    truncDeriv k m s = 0 := by
  have h1 : k + (m + 2 : ℝ) - s ≤ 0 := by linarith
  unfold truncDeriv
  rw [max_eq_right h1, min_eq_right (le_max_right _ _), min_eq_right zero_le_one]

/-- For `s > k`, `truncDeriv k m s` converges to `1` as `m → ∞`. -/
theorem tendsto_truncDeriv_of_gt (k : ℝ) {s : ℝ} (hs : k < s) :
    Tendsto (fun m : ℕ ↦ truncDeriv k m s) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((s - k)⁻¹)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (s - k)
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with m hm
  have hm1 : (N₁ : ℝ) ≤ m := by exact_mod_cast (le_max_left N₁ N₂).trans hm
  have hm2 : (N₂ : ℝ) ≤ m := by exact_mod_cast (le_max_right N₁ N₂).trans hm
  have hpos : 0 < s - k := sub_pos.mpr hs
  have hleft : 1 ≤ (s - k) * (m + 1 : ℝ) := by
    have hinv : (s - k)⁻¹ < m + 1 := by linarith
    have := (inv_lt_iff_one_lt_mul₀ hpos).mp hinv
    linarith
  have hright : 1 ≤ k + (m + 2 : ℝ) - s := by linarith
  symm
  unfold truncDeriv
  rw [max_eq_left (zero_le_one.trans hleft), max_eq_left (zero_le_one.trans hright),
    min_eq_left (le_min hleft hright)]

/-- `truncPhi k m` has derivative `truncDeriv k m r` at every `r : ℝ`. -/
theorem hasDerivAt_truncPhi (k : ℝ) (m : ℕ) (r : ℝ) :
    HasDerivAt (truncPhi k m) (truncDeriv k m r) r :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_truncDeriv k m).intervalIntegrable 0 r)
    ((continuous_truncDeriv k m).stronglyMeasurableAtFilter _ _)
    (continuous_truncDeriv k m).continuousAt

/-- The truncation `truncPhi k m` is continuously differentiable (`C¹`). -/
theorem contDiff_truncPhi (k : ℝ) (m : ℕ) : ContDiff ℝ 1 (truncPhi k m) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun r ↦ (hasDerivAt_truncPhi k m r).differentiableAt,
      by simpa only [funext fun r ↦ (hasDerivAt_truncPhi k m r).deriv] using
        continuous_truncDeriv k m⟩

/-- Formula `deriv (truncPhi k m) r = truncDeriv k m r`. -/
theorem deriv_truncPhi (k : ℝ) (m : ℕ) (r : ℝ) : deriv (truncPhi k m) r = truncDeriv k m r :=
  (hasDerivAt_truncPhi k m r).deriv

/-- The smooth truncation `truncPhi k m` is nondecreasing on `ℝ`. -/
theorem monotone_truncPhi (k : ℝ) (m : ℕ) : Monotone (truncPhi k m) :=
  monotone_of_deriv_nonneg (fun r ↦ (hasDerivAt_truncPhi k m r).differentiableAt) fun r ↦ by
    rw [deriv_truncPhi]
    exact truncDeriv_nonneg k m r

/-- For `0 ≤ k`, `truncPhi k m r` vanishes for `r ≤ k`. -/
theorem truncPhi_eq_zero_of_le {k : ℝ} (hk : 0 ≤ k) (m : ℕ) {r : ℝ} (hr : r ≤ k) :
    truncPhi k m r = 0 := by
  unfold truncPhi
  exact primitive_eq_zero_of_le hk (fun _s hs ↦ truncDeriv_eq_zero_of_le k m hs) hr

/-- For `0 ≤ k`, `truncPhi k m` is nonnegative. -/
theorem truncPhi_nonneg {k : ℝ} (hk : 0 ≤ k) (m : ℕ) (r : ℝ) : 0 ≤ truncPhi k m r := by
  unfold truncPhi
  exact primitive_nonneg hk
    (fun _s hs ↦ truncDeriv_eq_zero_of_le k m hs) (truncDeriv_nonneg k m) r

/-- For `0 ≤ k`, `truncPhi k m r` is bounded above by `(r - k)⁺`. -/
theorem truncPhi_le_posPart {k : ℝ} (hk : 0 ≤ k) (m : ℕ) (r : ℝ) :
    truncPhi k m r ≤ max (r - k) 0 := by
  rcases le_total r k with hrk | hkr
  · rw [truncPhi_eq_zero_of_le hk m hrk]; exact le_max_right _ _
  · have hsplit : truncPhi k m r = ∫ s in k..r, truncDeriv k m s := by
      unfold truncPhi
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_truncDeriv k m).intervalIntegrable 0 k)
        ((continuous_truncDeriv k m).intervalIntegrable k r),
        show ∫ s in (0 : ℝ)..k, truncDeriv k m s = 0 from truncPhi_eq_zero_of_le hk m le_rfl,
        zero_add]
    rw [hsplit, max_eq_left (sub_nonneg.mpr hkr)]
    calc ∫ s in k..r, truncDeriv k m s
        ≤ ∫ _s in k..r, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hkr ((continuous_truncDeriv k m).intervalIntegrable k r)
            intervalIntegrable_const fun s _ ↦ truncDeriv_le_one k m s
      _ = r - k := by simp

/-- For `0 ≤ k`, `truncPhi k m` is uniformly bounded above by `m + 2`. -/
theorem truncPhi_le_bound {k : ℝ} (hk : 0 ≤ k) (m : ℕ) (r : ℝ) :
    truncPhi k m r ≤ (m + 2 : ℝ) := by
  rcases le_total r (k + (m + 2 : ℝ)) with hr | hr
  · exact (truncPhi_le_posPart hk m r).trans (max_le (by linarith) (by positivity))
  · have hsplit : truncPhi k m r = truncPhi k m (k + (m + 2 : ℝ)) := by
      unfold truncPhi
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_truncDeriv k m).intervalIntegrable 0 (k + (m + 2 : ℝ)))
        ((continuous_truncDeriv k m).intervalIntegrable (k + (m + 2 : ℝ)) r)]
      have h0 : ∫ s in (k + (m + 2 : ℝ))..r, truncDeriv k m s = 0 := by
        have hcongr : ∀ s ∈ uIcc (k + (m + 2 : ℝ)) r, truncDeriv k m s = 0 := fun s hs ↦
          truncDeriv_eq_zero_of_ge k m ((uIcc_of_le hr ▸ hs).1)
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [h0, add_zero]
    rw [hsplit]
    refine (truncPhi_le_posPart hk m (k + (m + 2 : ℝ))).trans ?_
    simp only [add_sub_cancel_left, sup_le_iff, le_rfl, true_and]
    positivity

/-- For `0 ≤ k`, `truncPhi k m r` converges to `(r - k)⁺` as `m → ∞`. -/
theorem tendsto_truncPhi {k : ℝ} (hk : 0 ≤ k) (r : ℝ) :
    Tendsto (fun m : ℕ ↦ truncPhi k m r) atTop (𝓝 (max (r - k) 0)) := by
  rcases le_total r k with hrk | hkr
  · rw [max_eq_right (sub_nonpos.mpr hrk)]
    exact tendsto_const_nhds.congr fun m ↦ (truncPhi_eq_zero_of_le hk m hrk).symm
  · have hfin := isFiniteMeasure_Ioo k r
    have heq : ∀ m : ℕ, truncPhi k m r = ∫ s in Ioo k r, truncDeriv k m s := fun m ↦ by
      unfold truncPhi
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((continuous_truncDeriv k m).intervalIntegrable 0 k)
        ((continuous_truncDeriv k m).intervalIntegrable k r),
        show ∫ s in (0 : ℝ)..k, truncDeriv k m s = 0 from truncPhi_eq_zero_of_le hk m le_rfl,
        zero_add, intervalIntegral.integral_of_le hkr, integral_Ioc_eq_integral_Ioo]
    have hlim : max (r - k) 0 = ∫ _s in Ioo k r, (1 : ℝ) := by
      rw [max_eq_left (sub_nonneg.mpr hkr), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hkr)]
    simp_rw [heq]
    rw [hlim]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (continuous_truncDeriv k m).aestronglyMeasurable) (integrable_const 1)
      (fun m ↦ .of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (truncDeriv_nonneg k m s)]
        exact truncDeriv_le_one k m s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact tendsto_truncDeriv_of_gt k hs.1

/-- For `0 ≤ k`, `truncPsi k m r` vanishes for `r ≤ k`. -/
theorem truncPsi_eq_zero_of_le {k : ℝ} (hk : 0 ≤ k) (m : ℕ) {r : ℝ} (hr : r ≤ k) :
    truncPsi k m r = 0 :=
  primitive_eq_zero_of_le hk (fun _s hs ↦ truncPhi_eq_zero_of_le hk m hs) hr

/-- For `0 ≤ k`, `truncPsi k m` is nonnegative. -/
theorem truncPsi_nonneg {k : ℝ} (hk : 0 ≤ k) (m : ℕ) (r : ℝ) : 0 ≤ truncPsi k m r :=
  primitive_nonneg hk
    (fun _s hs ↦ truncPhi_eq_zero_of_le hk m hs) (truncPhi_nonneg hk m) r

private lemma integral_sub_const_Ioo {k r : ℝ} (hkr : k ≤ r) :
    ∫ s in Ioo k r, (s - k) = (1 / 2) * (r - k) ^ 2 := by
  have hd : ∀ s ∈ uIcc k r, HasDerivAt (fun x : ℝ ↦ (1 / 2) * (x - k) ^ 2) (s - k) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x - k) 1 s := (hasDerivAt_id s).sub_const k
      have h2 := (h1.pow 2).const_mul (1 / 2 : ℝ)
      convert h2 using 1
      ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.sub continuous_const).intervalIntegrable k r)
  rw [intervalIntegral.integral_of_le hkr, integral_Ioc_eq_integral_Ioo] at hftc
  simpa using hftc

private lemma truncPsi_eq_setIntegral_Ioo {k : ℝ} (hk : 0 ≤ k) (m : ℕ) {r : ℝ} (hkr : k ≤ r) :
    truncPsi k m r = ∫ s in Ioo k r, truncPhi k m s := by
  unfold truncPsi primitive
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((contDiff_truncPhi k m).continuous.intervalIntegrable 0 k)
    ((contDiff_truncPhi k m).continuous.intervalIntegrable k r),
    show ∫ s in (0 : ℝ)..k, truncPhi k m s = 0 from truncPsi_eq_zero_of_le hk m le_rfl,
    zero_add, intervalIntegral.integral_of_le hkr, integral_Ioc_eq_integral_Ioo]

/-- For `0 ≤ k`, `truncPsi k m r` is bounded above by `½ ((r - k)⁺)²`. -/
theorem truncPsi_le_half_sq {k : ℝ} (hk : 0 ≤ k) (m : ℕ) (r : ℝ) :
    truncPsi k m r ≤ (1 / 2) * (max (r - k) 0) ^ 2 := by
  rcases le_total r k with hrk | hkr
  · rw [truncPsi_eq_zero_of_le hk m hrk]; positivity
  · rw [truncPsi_eq_setIntegral_Ioo hk m hkr, max_eq_left (sub_nonneg.mpr hkr),
      ← integral_sub_const_Ioo hkr]
    refine setIntegral_mono_on
      ((contDiff_truncPhi k m).continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((continuous_id.sub continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun s hs ↦ ?_
    exact (truncPhi_le_posPart hk m s).trans_eq (max_eq_left (sub_nonneg.mpr hs.1.le))

/-- For `0 ≤ k`, `truncPsi k m r` converges to `½ ((r - k)⁺)²` as `m → ∞`. -/
theorem tendsto_truncPsi {k : ℝ} (hk : 0 ≤ k) (r : ℝ) :
    Tendsto (fun m : ℕ ↦ truncPsi k m r) atTop (𝓝 ((1 / 2) * (max (r - k) 0) ^ 2)) := by
  rcases le_total r k with hrk | hkr
  · rw [max_eq_right (sub_nonpos.mpr hrk)]
    simpa using tendsto_const_nhds.congr fun m ↦ (truncPsi_eq_zero_of_le hk m hrk).symm
  · have hfin := isFiniteMeasure_Ioo k r
    simp_rw [fun m ↦ truncPsi_eq_setIntegral_Ioo hk m hkr]
    rw [max_eq_left (sub_nonneg.mpr hkr), ← integral_sub_const_Ioo hkr]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ r - k)
      (fun m ↦ (contDiff_truncPhi k m).continuous.aestronglyMeasurable) (integrable_const (r - k))
      (fun m ↦ (ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (truncPhi_nonneg hk m s)]
      exact (truncPhi_le_posPart hk m s).trans (max_le (by linarith [hs.2]) (by linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simpa [max_eq_left (sub_nonneg.mpr hs.1.le)] using tendsto_truncPhi hk s

end TauCeti.PDE
