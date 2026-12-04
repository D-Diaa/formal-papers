module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiDyadic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Continuity, Higher Regularity, and Variance Derivative of the Parisi Flow

Establishes:
1. Fubini identity and weak-$*$ continuity of `parisiFunctional β h` on `ParisiMeasure`, plus
   covariance-series formulas under `Function.update`.
2. Higher $C^3$ regularity (`HasParisiBounds`) preservation and uniform exponential Gronwall bound
   for `parisiStepOp` and `parisiDyadicBackward`.
3. Exact variance-derivative identity for `parisiStepOp`, Lipschitz stability of `parisiInit` and
   `parisiFunctional` in weights, and joint continuity in `(t, ζ)`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ParisiFunctionalContinuity

/-- Integration-by-parts / Fubini identity expressing the tail penalty
$\int_0^1 t \xi''(t) \alpha_\zeta(t) \, dt$ as $\int_0^1 (\theta(1) - \theta(q)) \, d\zeta(q)$. -/
theorem integral_Icc_mul_parisiCDF_eq {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) :
    ∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t =
      ∫ q : Set.Icc (0 : ℝ) 1, (pSpinCovTheta β 1 - pSpinCovTheta β (q : ℝ))
        ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
  let μt : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let μq : Measure (Set.Icc (0 : ℝ) 1) := (ζ : Measure (Set.Icc (0 : ℝ) 1))
  let F : ℝ × Set.Icc (0 : ℝ) 1 → ℝ :=
    fun p ↦ (p.1 * pSpinCovSecondDeriv β p.1) * if (p.2 : ℝ) ≤ p.1 then (1 : ℝ) else 0
  have hcont_t : ContinuousOn (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t) (Set.Icc 0 1) :=
    continuousOn_id.mul ((continuousOn_pSpinCovSecondDeriv hβ).mono
      (Set.Icc_subset_Icc (by norm_num) le_rfl))
  have haesm_t : AEStronglyMeasurable (fun t : ℝ ↦ t * pSpinCovSecondDeriv β t) μt :=
    hcont_t.aestronglyMeasurable measurableSet_Icc
  have hS_meas : MeasurableSet {p : ℝ × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) ≤ p.1} :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_fst).measurableSet
  have haesm_ind :
      AEStronglyMeasurable (fun p : ℝ × Set.Icc (0 : ℝ) 1 ↦ if (p.2 : ℝ) ≤ p.1 then (1 : ℝ) else 0)
        (μt.prod μq) :=
    (Measurable.ite hS_meas measurable_const measurable_const).aestronglyMeasurable
  have haesm_F : AEStronglyMeasurable F (μt.prod μq) :=
    haesm_t.comp_fst.mul haesm_ind
  have hbound_t : Integrable (fun _ : ℝ ↦ pSpinCovSecondDeriv β 1) μt :=
    integrableOn_const (C := pSpinCovSecondDeriv β 1)
      (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
  have hdom : Integrable (fun _ : ℝ × Set.Icc (0 : ℝ) 1 ↦ pSpinCovSecondDeriv β 1 * (1 : ℝ))
      (μt.prod μq) :=
    hbound_t.mul_prod (integrable_const (1 : ℝ))
  have hae_t : ∀ᵐ t ∂μt, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hF_int : Integrable F (μt.prod μq) := by
    refine hdom.mono' haesm_F ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_t] with p hp
    have h2le : pSpinCovSecondDeriv β p.1 ≤ pSpinCovSecondDeriv β 1 := by
      rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
      exact (hβ.summable_covSecondDeriv (abs_le.mpr ⟨by linarith [hp.1], hp.2⟩)).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_left
          ((pow_le_one₀ hp.1 hp.2).trans_eq (one_pow k).symm) (by positivity))
        (hβ.summable_covSecondDeriv (by norm_num))
    have h2nn : 0 ≤ pSpinCovSecondDeriv β p.1 := pSpinCovSecondDeriv_nonneg hp.1
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |p.1 * pSpinCovSecondDeriv β p.1| ≤ pSpinCovSecondDeriv β 1 := by
      rw [abs_of_nonneg (mul_nonneg hp.1 h2nn)]
      nlinarith [hp.2, h2nn, h2le]
    have h2 : |(if (p.2 : ℝ) ≤ p.1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    exact (mul_le_mul h1 h2 (abs_nonneg _) (pSpinCovSecondDeriv_nonneg zero_le_one))
  have hcdf_eq (t : ℝ) :
      parisiCDF ζ t = ∫ q : Set.Icc (0 : ℝ) 1, (if (q : ℝ) ≤ t then (1 : ℝ) else 0) ∂μq := by
    rw [parisiCDF_def]
    have hm : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t} :=
      (isClosed_le continuous_subtype_val continuous_const).measurableSet
    have heq : (fun q : Set.Icc (0 : ℝ) 1 ↦ if (q : ℝ) ≤ t then (1 : ℝ) else 0) =
        ({u : Set.Icc (0 : ℝ) 1 | (u : ℝ) ≤ t}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext q; simp [Set.indicator]
    rw [heq, integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]
  have hlhs : (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t * parisiCDF ζ t) =
      ∫ t, (∫ q, F (t, q) ∂μq) ∂μt := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [hcdf_eq t, ← integral_const_mul]
  have hinner (q : Set.Icc (0 : ℝ) 1) :
      (∫ t, F (t, q) ∂μt) = pSpinCovTheta β 1 - pSpinCovTheta β (q : ℝ) := by
    have hsplit : (∫ t, F (t, q) ∂μt) = ∫ t in Set.Icc (q : ℝ) 1, t * pSpinCovSecondDeriv β t := by
      have hm_q : MeasurableSet (Set.Icc (q : ℝ) 1) := measurableSet_Icc
      have heq_ind : (fun t : ℝ ↦ F (t, q)) =ᵐ[μt]
          (Set.Icc (q : ℝ) 1).indicator (fun t ↦ t * pSpinCovSecondDeriv β t) := by
        filter_upwards [hae_t] with t ht
        dsimp only [F]
        by_cases hqt : (q : ℝ) ≤ t
        · simp only [hqt, ↓reduceIte, mul_one]
          rw [Set.indicator_of_mem (⟨hqt, ht.2⟩ : t ∈ Set.Icc (q : ℝ) 1)]
        · simp only [hqt, ↓reduceIte, mul_zero]
          rw [Set.indicator_of_notMem (fun h : t ∈ Set.Icc (q : ℝ) 1 ↦ hqt h.1)]
      rw [integral_congr_ae heq_ind, integral_indicator hm_q,
        Measure.restrict_restrict hm_q, Set.inter_eq_left.mpr
          (Set.Icc_subset_Icc q.2.1 le_rfl)]
    rw [hsplit, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le q.2.2]
    have hcont_q : ContinuousOn (fun t ↦ t * pSpinCovSecondDeriv β t) (Set.uIcc (q : ℝ) 1) := by
      rw [Set.uIcc_of_le q.2.2]
      exact hcont_t.mono (Set.Icc_subset_Icc q.2.1 le_rfl)
    have hderiv : ∀ t ∈ Set.uIcc (q : ℝ) 1,
        HasDerivAt (pSpinCovTheta β) (t * pSpinCovSecondDeriv β t) t := by
      rw [Set.uIcc_of_le q.2.2]; intro t ht
      have htabs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [q.2.1, ht.1], ht.2⟩
      have hd := ((hasDerivAt_id t).mul (hasDerivAt_pSpinCovDeriv hβ htabs)).sub
        (hasDerivAt_pSpinCovSeries hβ htabs)
      convert hd using 1
      · ext s; rfl
      · simp only [id_eq]; ring
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_q.intervalIntegrable
  rw [hlhs, ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  exact integral_congr_ae (ae_of_all _ hinner)

/-- Weak-$*$ continuity of `parisiFunctional β h` on `ParisiMeasure` for every admissible `β`. -/
theorem continuous_parisiFunctionalGen {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) :
    Continuous (parisiFunctional β h) := by
  have heq : parisiFunctional β h = fun ζ ↦ parisiInit β ζ h - (1 / 2 : ℝ) *
      ∫ q : Set.Icc (0 : ℝ) 1, (pSpinCovTheta β 1 - pSpinCovTheta β (q : ℝ))
        ∂(ζ : Measure (Set.Icc (0 : ℝ) 1)) := by
    ext ζ; rw [parisiFunctional_def, integral_Icc_mul_parisiCDF_eq hβ ζ]
  rw [heq]
  have hθ_cont : Continuous (fun q : Set.Icc (0 : ℝ) 1 ↦
      pSpinCovTheta β 1 - pSpinCovTheta β (q : ℝ)) := by
    refine continuous_const.sub ?_
    have hθ_on : ContinuousOn (pSpinCovTheta β) (Set.Icc (-1 : ℝ) 1) :=
      (continuousOn_id.mul (continuousOn_pSpinCovDeriv hβ)).sub
        (continuousOn_pSpinCovSeries hβ)
    exact (continuousOn_iff_continuous_domRestrict.mp
      (hθ_on.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)))
  let g : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, hθ_cont⟩
  exact (continuous_parisiInit hβ h).sub (continuous_const.mul
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g))

lemma isAdmissiblePSpinWeights_update {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (p : ℕ) (c : ℝ) : IsAdmissiblePSpinWeights (Function.update β p c) := by
  rw [isAdmissiblePSpinWeights_iff] at hβ ⊢
  refine hβ.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop p] with k hk
  rw [Function.update_of_ne (by omega), Real.norm_of_nonneg (by positivity)]

lemma pSpinCovSeries_update {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (c : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovSeries (Function.update β p c) s =
      pSpinCovSeries β s + (c ^ 2 - (β p) ^ 2) * s ^ p := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hadm := isAdmissiblePSpinWeights_update hβ (k₀ + 2) c
  rw [pSpinCovSeries_def, pSpinCovSeries_def]
  have hsub := ((hadm.summable_covSeries hs).tsum_sub (hβ.summable_covSeries hs))
  have hsingle : (∑' k : ℕ, (Function.update β (k₀ + 2) c (k + 2) ^ 2 * s ^ (k + 2) -
      β (k + 2) ^ 2 * s ^ (k + 2))) = (c ^ 2 - β (k₀ + 2) ^ 2) * s ^ (k₀ + 2) := by
    rw [tsum_eq_single k₀]
    · rw [Function.update_self]; ring
    · intro k hk; rw [Function.update_of_ne (by omega)]; ring
  linarith [hsub.symm.trans hsingle]

lemma pSpinCovDeriv_update {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (c : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovDeriv (Function.update β p c) s =
      pSpinCovDeriv β s + (p : ℝ) * (c ^ 2 - (β p) ^ 2) * s ^ (p - 1) := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hadm := isAdmissiblePSpinWeights_update hβ (k₀ + 2) c
  rw [pSpinCovDeriv_def, pSpinCovDeriv_def]
  have hsub := ((hadm.summable_covDeriv hs).tsum_sub (hβ.summable_covDeriv hs))
  have hsingle : (∑' k : ℕ, (((k + 2 : ℕ) : ℝ) * Function.update β (k₀ + 2) c (k + 2) ^ 2 *
        s ^ (k + 1) - ((k + 2 : ℕ) : ℝ) * β (k + 2) ^ 2 * s ^ (k + 1))) =
      ((k₀ + 2 : ℕ) : ℝ) * (c ^ 2 - β (k₀ + 2) ^ 2) * s ^ (k₀ + 1) := by
    rw [tsum_eq_single k₀]
    · rw [Function.update_self]; ring
    · intro k hk; rw [Function.update_of_ne (by omega)]; ring
  rw [show k₀ + 2 - 1 = k₀ + 1 by omega]
  linarith [hsub.symm.trans hsingle]

lemma pSpinCovSecondDeriv_update {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (c : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovSecondDeriv (Function.update β p c) s =
      pSpinCovSecondDeriv β s +
        (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (c ^ 2 - (β p) ^ 2) * s ^ (p - 2) := by
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have hadm := isAdmissiblePSpinWeights_update hβ (k₀ + 2) c
  rw [pSpinCovSecondDeriv_def, pSpinCovSecondDeriv_def]
  have hsub := ((hadm.summable_covSecondDeriv hs).tsum_sub (hβ.summable_covSecondDeriv hs))
  have hsingle : (∑' k : ℕ, (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) *
        Function.update β (k₀ + 2) c (k + 2) ^ 2 * s ^ k -
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * β (k + 2) ^ 2 * s ^ k)) =
      ((k₀ + 2 : ℕ) : ℝ) * ((k₀ + 1 : ℕ) : ℝ) * (c ^ 2 - β (k₀ + 2) ^ 2) * s ^ k₀ := by
    rw [tsum_eq_single k₀]
    · rw [Function.update_self]; ring
    · intro k hk; rw [Function.update_of_ne (by omega)]; ring
  rw [show k₀ + 2 - 1 = k₀ + 1 by omega, show k₀ + 2 - 2 = k₀ by omega]
  linarith [hsub.symm.trans hsingle]

lemma pSpinCovTheta_update {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {p : ℕ} (hp : 2 ≤ p) (c : ℝ) {s : ℝ} (hs : |s| ≤ 1) :
    pSpinCovTheta (Function.update β p c) s =
      pSpinCovTheta β s + ((p - 1 : ℕ) : ℝ) * (c ^ 2 - (β p) ^ 2) * s ^ p := by
  rw [pSpinCovTheta_def, pSpinCovTheta_def, pSpinCovDeriv_update hβ hp c hs,
    pSpinCovSeries_update hβ hp c hs]
  have hp1 : s ^ p = s * s ^ (p - 1) := by
    obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [show k₀ + 2 - 1 = k₀ + 1 by omega, pow_succ']
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [hp1, hcast]; ring

end ParisiFunctionalContinuity

section ParisiStepDerivatives

private lemma continuous_of_lip_one {f : ℝ → ℝ} (hf : ∀ a b, |f a - f b| ≤ |a - b|) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun t ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun s hs ↦ (hf s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩

private lemma exp_alpha_step_bound_ball {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (x₀ : ℝ) {t : ℝ} (ht : t ∈ Metric.ball x₀ 1)
    (z : ℝ) :
    Real.exp (α * f (t + z * Real.sqrt v)) ≤
      Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|) := by
  have hdist : |t - x₀| < 1 := by simpa [Real.dist_eq] using ht
  have hdiff : |f (t + z * Real.sqrt v) - f x₀| ≤ 1 + |z * Real.sqrt v| := by
    have h1 := hf (t + z * Real.sqrt v) x₀
    have h2 : |t + z * Real.sqrt v - x₀| ≤ |t - x₀| + |z * Real.sqrt v| := by
      rw [show t + z * Real.sqrt v - x₀ = (t - x₀) + z * Real.sqrt v by ring]
      exact abs_add_le _ _
    linarith
  have hmul : α * (f (t + z * Real.sqrt v) - f x₀) ≤ |α| + |α * Real.sqrt v| * |z| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |α| * |f (t + z * Real.sqrt v) - f x₀|
        ≤ |α| * (1 + |z * Real.sqrt v|) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg α)
      _ = |α| + |α * Real.sqrt v| * |z| := by rw [mul_add, mul_one, abs_mul, abs_mul]; ring
  calc Real.exp (α * f (t + z * Real.sqrt v))
      = Real.exp (α * f x₀) * Real.exp (α * (f (t + z * Real.sqrt v) - f x₀)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (α * f x₀) * Real.exp (|α| + |α * Real.sqrt v| * |z|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) (Real.exp_pos _).le
    _ = Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|) := by
        rw [Real.exp_add, ← mul_assoc, ← Real.exp_add]

private lemma hasDerivAt_shift {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c t : ℝ) :
    HasDerivAt (fun s ↦ g (s + c)) (deriv g (t + c)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s + c) 1 t :=
    (hasDerivAt_id' t).add (hasDerivAt_const t c) |>.congr_deriv (add_zero 1)
  exact ((hg (t + c)).hasDerivAt.comp t hlin).congr_deriv (mul_one _)

private lemma hasDerivAt_parisiTiltZ_x {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (hf1 : Differentiable ℝ f)
    (hf1_cont : Continuous (deriv f)) (hf1_bd : ∀ y, |deriv f y| ≤ 1) (x₀ : ℝ) :
    HasDerivAt (parisiTiltZ α v f)
      (α * ∫ z : ℝ, Real.exp (α * f (x₀ + z * Real.sqrt v)) *
        deriv f (x₀ + z * Real.sqrt v) ∂(gaussianReal 0 1)) x₀ := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_cont : Continuous f := continuous_of_lip_one hf
  let F : ℝ → ℝ → ℝ := fun t z ↦ Real.exp (α * f (t + z * Real.sqrt v))
  let F' : ℝ → ℝ → ℝ := fun t z ↦
    α * Real.exp (α * f (t + z * Real.sqrt v)) * deriv f (t + z * Real.sqrt v)
  let bnd : ℝ → ℝ := fun z ↦
    |α| * Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)
  have hbm : Integrable bnd γ :=
    (integrable_exp_mul_abs_gaussianReal _).const_mul _
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bnd) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    (Eventually.of_forall fun t ↦ (Real.continuous_exp.comp (continuous_const.mul
      (hf_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))))).aestronglyMeasurable)
    (integrable_exp_alpha_step hf x₀)
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (hf_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))))).mul
      (hf1_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const)))).aestronglyMeasurable
    (ae_of_all _ fun z t ht ↦ ?_) hbm (ae_of_all _ fun z t _ ↦ ?_)).2
  · have heq : (∫ z : ℝ, F' x₀ z ∂γ) =
        α * ∫ z : ℝ, Real.exp (α * f (x₀ + z * Real.sqrt v)) *
          deriv f (x₀ + z * Real.sqrt v) ∂γ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only [F']; ring)
    have hZ : parisiTiltZ α v f = fun t ↦ ∫ z : ℝ, F t z ∂γ := by
      ext t; exact parisiTiltZ_def α v f t
    rw [hZ, ← heq]
    exact hderiv
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp := exp_alpha_step_bound_ball (α := α) (v := v) hf x₀ ht z
    calc |α| * Real.exp (α * f (t + z * Real.sqrt v)) * |deriv f (t + z * Real.sqrt v)|
        ≤ |α| * (Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)) * 1 := by
          gcongr; exact hf1_bd _
      _ = bnd z := by dsimp only [bnd]; ring
  · exact ((hasDerivAt_shift hf1 (z * Real.sqrt v) t).const_mul α).exp.congr_deriv
      (by dsimp only [F']; ring)

private lemma hasDerivAt_parisiTiltExpect_of_bounded {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) (hf1 : Differentiable ℝ f)
    (hf1_cont : Continuous (deriv f)) (hf1_bd : ∀ y, |deriv f y| ≤ 1)
    {φ φ' : ℝ → ℝ → ℝ} {C C' : ℝ}
    (hφ_diff : ∀ t z, HasDerivAt (fun s ↦ φ s z) (φ' t z) t)
    (hφ_cont_z : ∀ t, Continuous (fun z ↦ φ t z))
    (hφ'_cont_z : ∀ t, Continuous (fun z ↦ φ' t z))
    (hφ_bd : ∀ t z, |φ t z| ≤ C) (hφ'_bd : ∀ t z, |φ' t z| ≤ C') (x₀ : ℝ) :
    HasDerivAt (fun t ↦ parisiTiltExpect α v f t (φ t))
      (parisiTiltExpect α v f x₀ (φ' x₀) +
        α * parisiTiltCov α v f x₀ (φ x₀) (fun z ↦ deriv f (x₀ + z * Real.sqrt v))) x₀ := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_cont : Continuous f := continuous_of_lip_one hf
  let N : ℝ → ℝ := fun t ↦ ∫ z, Real.exp (α * f (t + z * Real.sqrt v)) * φ t z ∂γ
  let N' : ℝ := ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) *
    (φ' x₀ z + α * φ x₀ z * deriv f (x₀ + z * Real.sqrt v)) ∂γ
  let bnd : ℝ → ℝ := fun z ↦
    (|C'| + |α| * |C|) * Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)
  have hbm : Integrable bnd γ :=
    (integrable_exp_mul_abs_gaussianReal _).const_mul _
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hC'0 : 0 ≤ |C'| := abs_nonneg C'
  have hintN : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v)) * φ x₀ z) γ :=
    integrable_exp_alpha_step_mul_pow hf x₀ (hφ_cont_z x₀).aestronglyMeasurable
      (C := |C|) (k := 0) fun z ↦ by
        simp only [pow_zero]; linarith [hφ_bd x₀ z, le_abs_self C, hC0]
  have hderivN : HasDerivAt N N' x₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t z ↦
        Real.exp (α * f (t + z * Real.sqrt v)) * φ t z)
      (F' := fun t z ↦ Real.exp (α * f (t + z * Real.sqrt v)) *
        (φ' t z + α * φ t z * deriv f (t + z * Real.sqrt v)))
      (bound := bnd) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      (Eventually.of_forall fun t ↦ ((Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_const.add
          (continuous_id.mul continuous_const))))).mul (hφ_cont_z t)).aestronglyMeasurable)
      hintN
      (((Real.continuous_exp.comp (continuous_const.mul (hf_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))))).mul ((hφ'_cont_z x₀).add
          ((continuous_const.mul (hφ_cont_z x₀)).mul (hf1_cont.comp
            (continuous_const.add (continuous_id.mul continuous_const)))))).aestronglyMeasurable)
      (ae_of_all _ fun z t ht ↦ ?_) hbm (ae_of_all _ fun z t _ ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp := exp_alpha_step_bound_ball (α := α) (v := v) hf x₀ ht z
      have hfac : |φ' t z + α * φ t z * deriv f (t + z * Real.sqrt v)| ≤ |C'| + |α| * |C| := by
        refine (abs_add_le _ _).trans (add_le_add ((hφ'_bd t z).trans (le_abs_self C')) ?_)
        rw [abs_mul, abs_mul]
        calc |α| * |φ t z| * |deriv f (t + z * Real.sqrt v)|
            ≤ |α| * |C| * 1 := mul_le_mul
              (mul_le_mul_of_nonneg_left ((hφ_bd t z).trans (le_abs_self C)) (abs_nonneg α))
              (hf1_bd _) (abs_nonneg _) (mul_nonneg (abs_nonneg α) hC0)
          _ = |α| * |C| := mul_one _
      calc Real.exp (α * f (t + z * Real.sqrt v)) *
            |φ' t z + α * φ t z * deriv f (t + z * Real.sqrt v)|
          ≤ (Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)) *
              (|C'| + |α| * |C|) :=
            mul_le_mul hexp hfac (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = bnd z := by dsimp only [bnd]; ring
    · have he_at := ((hasDerivAt_shift hf1 (z * Real.sqrt v) t).const_mul α).exp
      exact (he_at.mul (hφ_diff t z)).congr_deriv (by ring)
  have hderivZ := hasDerivAt_parisiTiltZ_x (α := α) (v := v) hf hf1 hf1_cont hf1_bd x₀
  have hdiv := hderivN.div hderivZ (parisiTiltZ_pos hf x₀).ne'
  have heq_fun : (fun t ↦ parisiTiltExpect α v f t (φ t)) =
      fun t ↦ N t / parisiTiltZ α v f t := by
    ext t; rw [parisiTiltExpect_def, div_eq_inv_mul]
  rw [heq_fun]
  have hint_φ' : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v)) * φ' x₀ z) γ :=
    integrable_exp_alpha_step_mul_pow hf x₀ (hφ'_cont_z x₀).aestronglyMeasurable
      (C := |C'|) (k := 0) fun z ↦ by
        simp only [pow_zero]; linarith [hφ'_bd x₀ z, le_abs_self C', hC'0]
  have hint_φf : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v)) *
      (φ x₀ z * deriv f (x₀ + z * Real.sqrt v))) γ :=
    integrable_exp_alpha_step_mul_pow hf x₀
      ((hφ_cont_z x₀).mul (hf1_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const)))).aestronglyMeasurable
      (C := |C|) (k := 0) fun z ↦ by
        simp only [pow_zero, abs_mul]
        have h1 : |φ x₀ z| * |deriv f (x₀ + z * Real.sqrt v)| ≤ |C| * 1 :=
          mul_le_mul ((hφ_bd x₀ z).trans (le_abs_self C)) (hf1_bd _) (abs_nonneg _) hC0
        linarith
  have hN'_eq : N' = (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * φ' x₀ z ∂γ) +
      α * ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) *
        (φ x₀ z * deriv f (x₀ + z * Real.sqrt v)) ∂γ := by
    dsimp only [N']
    rw [← integral_const_mul, ← integral_add hint_φ' (hint_φf.const_mul α)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  refine hdiv.congr_deriv ?_
  rw [hN'_eq, parisiTiltCov_def, parisiTiltExpect_def, parisiTiltExpect_def,
    parisiTiltExpect_def, parisiTiltExpect_def]
  have hZne := (parisiTiltZ_pos (α := α) (v := v) hf x₀).ne'
  set Z := parisiTiltZ α v f x₀
  set I0 := N x₀
  set I1 := ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * φ' x₀ z ∂γ
  set I2 := ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) *
    (φ x₀ z * deriv f (x₀ + z * Real.sqrt v)) ∂γ
  set I3 := ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * deriv f (x₀ + z * Real.sqrt v) ∂γ
  have hI0 : (∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * φ x₀ z ∂γ) = I0 := rfl
  rw [hI0]; field_simp [hZne]; ring

private lemma continuous_parisiTiltExpect_of_bounded {α v : ℝ} {f : ℝ → ℝ}
    (hf : ∀ a b, |f a - f b| ≤ |a - b|) {φ : ℝ → ℝ → ℝ} {C : ℝ}
    (hφ_cont_x : ∀ z, Continuous (fun t ↦ φ t z))
    (hφ_cont_z : ∀ t, Continuous (fun z ↦ φ t z))
    (hφ_bd : ∀ t z, |φ t z| ≤ C) :
    Continuous (fun t ↦ parisiTiltExpect α v f t (φ t)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_cont : Continuous f := continuous_of_lip_one hf
  rw [continuous_iff_continuousAt]; intro x₀
  have hZ_cont : ContinuousAt (parisiTiltZ α v f) x₀ := by
    let bndZ : ℝ → ℝ := fun z ↦ Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)
    have hbmZ : Integrable bndZ γ := (integrable_exp_mul_abs_gaussianReal _).const_mul _
    refine continuousAt_of_dominated (bound := bndZ) ?_ ?_ hbmZ ?_
    · exact Eventually.of_forall fun t ↦ (Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_const.add
          (continuous_id.mul continuous_const))))).aestronglyMeasurable
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with t ht
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact exp_alpha_step_bound_ball hf x₀ ht z
    · exact ae_of_all _ fun z ↦ by
        refine Continuous.continuousAt ?_
        exact Real.continuous_exp.comp (continuous_const.mul
          (hf_cont.comp (continuous_id.add continuous_const)))
  have hN_cont : ContinuousAt (fun t ↦ ∫ z, Real.exp (α * f (t + z * Real.sqrt v)) * φ t z ∂γ)
      x₀ := by
    let bndN : ℝ → ℝ := fun z ↦
      |C| * Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)
    have hbmN : Integrable bndN γ := (integrable_exp_mul_abs_gaussianReal _).const_mul _
    refine continuousAt_of_dominated (bound := bndN) ?_ ?_ hbmN ?_
    · exact Eventually.of_forall fun t ↦ ((Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_const.add
          (continuous_id.mul continuous_const))))).mul (hφ_cont_z t)).aestronglyMeasurable
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with t ht
      refine ae_of_all _ fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (α * f (t + z * Real.sqrt v)) * |φ t z|
          ≤ (Real.exp (α * f x₀ + |α|) * Real.exp (|α * Real.sqrt v| * |z|)) * |C| :=
            mul_le_mul (exp_alpha_step_bound_ball hf x₀ ht z)
              ((hφ_bd t z).trans (le_abs_self C)) (abs_nonneg _)
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = bndN z := by dsimp only [bndN]; ring
    · exact ae_of_all _ fun z ↦ ((Real.continuous_exp.comp (continuous_const.mul
        (hf_cont.comp (continuous_id.add continuous_const)))).mul
        (hφ_cont_x z)).continuousAt
  have heq : (fun t ↦ parisiTiltExpect α v f t (φ t)) =
      fun t ↦ (parisiTiltZ α v f t)⁻¹ *
        ∫ z, Real.exp (α * f (t + z * Real.sqrt v)) * φ t z ∂γ := by
    ext t; exact parisiTiltExpect_def α v f t (φ t)
  rw [heq]
  exact (hZ_cont.inv₀ (parisiTiltZ_pos hf x₀).ne').mul hN_cont

lemma hasDerivAt_parisiStepOp_of_bounds {α v M : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : HasParisiBounds M f) (x₀ : ℝ) :
    HasDerivAt (parisiStepOp α v f)
      (parisiTiltExpect α v f x₀ (fun z ↦ deriv f (x₀ + z * Real.sqrt v))) x₀ := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf_lip := hf.lipschitz_one
  have hf1_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  have hf2_cd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff |>.2.2
  have hf1_cont : Continuous (deriv f) := hf2_cd.continuous
  rcases hα.eq_or_lt with rfl | hαpos
  · have heq : parisiStepOp 0 v f = fun x ↦ ∫ z, f (x + z * Real.sqrt v) ∂γ := by
      ext x; exact parisiStepOp_zero_left v f x
    rw [heq, parisiTiltExpect_zero_alpha]
    have hint : Integrable (fun z ↦ f (x₀ + z * Real.sqrt v)) γ := by
      refine ((integrable_const |f x₀|).add
        ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (Real.sqrt v))).mono'
        (hf_lip |> continuous_of_lip_one |>.comp (continuous_const.add
          (continuous_id.mul continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs]
      have hd := hf_lip (x₀ + z * Real.sqrt v) x₀
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)] at hd
      simp only [Pi.add_apply]
      linarith [abs_sub_abs_le_abs_sub (f (x₀ + z * Real.sqrt v)) (f x₀)]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t z ↦
        f (t + z * Real.sqrt v))
      (F' := fun t z ↦ deriv f (t + z * Real.sqrt v)) (bound := fun _ ↦ (1 : ℝ))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      (Eventually.of_forall fun t ↦ ((continuous_of_lip_one hf_lip).comp
        (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable)
      hint
      (hf1_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun z t _ ↦ by rw [Real.norm_eq_abs]; exact hf.abs_deriv_le_one _)
      (integrable_const 1)
      (ae_of_all _ fun z t _ ↦ hasDerivAt_shift hf1_diff (z * Real.sqrt v) t)).2
  · have heq : parisiStepOp α v f = fun x ↦ α⁻¹ * Real.log (parisiTiltZ α v f x) := by
      ext x; exact parisiStepOp_eq_log_tiltZ hαpos v f x
    rw [heq]
    have hZ := hasDerivAt_parisiTiltZ_x (α := α) (v := v) hf_lip hf1_diff hf1_cont
      hf.abs_deriv_le_one x₀
    have hlog := (hZ.log (parisiTiltZ_pos hf_lip x₀).ne').const_mul α⁻¹
    refine hlog.congr_deriv ?_
    rw [parisiTiltExpect_def]
    have hZne := (parisiTiltZ_pos (α := α) (v := v) hf_lip x₀).ne'
    have hαne := hαpos.ne'
    set Z := parisiTiltZ α v f x₀
    set I := ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * deriv f (x₀ + z * Real.sqrt v) ∂γ
    change α⁻¹ * ((α * I) / Z) = Z⁻¹ * I
    field_simp [hαne, hZne]

lemma hasDerivAt_deriv_parisiStepOp_of_bounds {α v M : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : HasParisiBounds M f) (x₀ : ℝ) :
    HasDerivAt (deriv (parisiStepOp α v f))
      (parisiTiltExpect α v f x₀ (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt v)) +
        α * parisiTiltCov α v f x₀ (fun z ↦ deriv f (x₀ + z * Real.sqrt v))
          (fun z ↦ deriv f (x₀ + z * Real.sqrt v))) x₀ := by
  have heq : deriv (parisiStepOp α v f) = fun x ↦
      parisiTiltExpect α v f x (fun z ↦ deriv f (x + z * Real.sqrt v)) :=
    funext fun x ↦ (hasDerivAt_parisiStepOp_of_bounds hα hf x).deriv
  rw [heq]
  have hf1_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  have hf2_cd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff |>.2.2
  have hf2_diff : Differentiable ℝ (deriv f) := hf2_cd.differentiable (by decide)
  have hf1_cont : Continuous (deriv f) := hf2_cd.continuous
  have hf3_cd : ContDiff ℝ 1 (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hf2_cd |>.2.2
  have hf2_cont : Continuous (deriv (deriv f)) := hf3_cd.continuous
  have hf2_bd : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hf.deriv2_nonneg y)]
    linarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]
  refine hasDerivAt_parisiTiltExpect_of_bounded hf.lipschitz_one hf1_diff hf1_cont
    hf.abs_deriv_le_one (φ := fun t z ↦ deriv f (t + z * Real.sqrt v))
    (φ' := fun t z ↦ deriv (deriv f) (t + z * Real.sqrt v))
    (fun t z ↦ hasDerivAt_shift hf2_diff (z * Real.sqrt v) t)
    (fun t ↦ hf1_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (fun t ↦ hf2_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (fun _ _ ↦ hf.abs_deriv_le_one _) (fun _ _ ↦ hf2_bd _) x₀

lemma parisiStepOp_pde_identity {α v M : ℝ} (hα : 0 ≤ α) {f : ℝ → ℝ}
    (hf : HasParisiBounds M f) (x : ℝ) :
    deriv (deriv (parisiStepOp α v f)) x + α * (deriv (parisiStepOp α v f) x) ^ 2 =
      parisiTiltExpect α v f x (fun z ↦
        deriv (deriv f) (x + z * Real.sqrt v) + α * (deriv f (x + z * Real.sqrt v)) ^ 2) := by
  have h1 : deriv (parisiStepOp α v f) x =
      parisiTiltExpect α v f x (fun z ↦ deriv f (x + z * Real.sqrt v)) :=
    (hasDerivAt_parisiStepOp_of_bounds hα hf x).deriv
  have h2 : deriv (deriv (parisiStepOp α v f)) x =
      parisiTiltExpect α v f x (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v)) +
        α * parisiTiltCov α v f x (fun z ↦ deriv f (x + z * Real.sqrt v))
          (fun z ↦ deriv f (x + z * Real.sqrt v)) :=
    (hasDerivAt_deriv_parisiStepOp_of_bounds hα hf x).deriv
  rw [h2, h1, parisiTiltCov_def]
  have hf2_cd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff |>.2.2
  have hf1_cont : Continuous (deriv f) := hf2_cd.continuous
  have hf3_cd : ContDiff ℝ 1 (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hf2_cd |>.2.2
  have hf2_cont : Continuous (deriv (deriv f)) := hf3_cd.continuous
  have hf2_bd : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hf.deriv2_nonneg y)]
    linarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]
  let D1 : ℝ → ℝ := fun z ↦ deriv f (x + z * Real.sqrt v)
  let D2 : ℝ → ℝ := fun z ↦ deriv (deriv f) (x + z * Real.sqrt v)
  have hint_D2 : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * D2 z)
      (gaussianReal 0 1) :=
    integrable_exp_alpha_step_mul_pow hf.lipschitz_one x
      (hf2_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).aestronglyMeasurable
      (C := 1) (k := 0) fun z ↦ by simp only [pow_zero]; linarith [hf2_bd (x + z * Real.sqrt v)]
  have hint_D1sq : Integrable (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * (α * (D1 z) ^ 2))
      (gaussianReal 0 1) :=
    integrable_exp_alpha_step_mul_pow hf.lipschitz_one x
      (continuous_const.mul ((hf1_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).pow 2)).aestronglyMeasurable
      (C := |α|) (k := 0) fun z ↦ by
        simp only [pow_zero, abs_mul, abs_pow]
        have h1 : |α| * |D1 z| ^ 2 ≤ |α| * 1 ^ 2 := by gcongr; exact hf.abs_deriv_le_one _
        linarith [abs_nonneg α]
  have hlin : parisiTiltExpect α v f x (fun z ↦ D2 z + α * (D1 z) ^ 2) =
      parisiTiltExpect α v f x D2 + α * parisiTiltExpect α v f x (fun z ↦ D1 z * D1 z) := by
    rw [parisiTiltExpect_def, parisiTiltExpect_def, parisiTiltExpect_def]
    have hsum : (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * (D2 z + α * (D1 z) ^ 2)
        ∂(gaussianReal 0 1)) =
        (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * D2 z ∂(gaussianReal 0 1)) +
        α * ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * (D1 z * D1 z) ∂(gaussianReal 0 1) := by
      rw [← integral_const_mul,
        ← integral_add hint_D2 (hint_D1sq.congr (ae_of_all _ fun z ↦ by ring))]
      refine integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    rw [hsum]; ring
  rw [hlin]; ring

lemma hasDerivAt_deriv2_parisiStepOp_of_bounds {α v M : ℝ} (hα : 0 ≤ α) (_hM : 0 ≤ M)
    {f : ℝ → ℝ} (hf : HasParisiBounds M f) (x₀ : ℝ) :
    HasDerivAt (deriv (deriv (parisiStepOp α v f)))
      (parisiTiltExpect α v f x₀ (fun z ↦ deriv (deriv (deriv f)) (x₀ + z * Real.sqrt v)) +
        3 * α * parisiTiltCov α v f x₀ (fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt v))
          (fun z ↦ deriv f (x₀ + z * Real.sqrt v)) +
        α ^ 2 * parisiTiltExpect α v f x₀ (fun z ↦
          (deriv f (x₀ + z * Real.sqrt v) - deriv (parisiStepOp α v f) x₀) ^ 3)) x₀ := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hf1_diff : Differentiable ℝ f := hf.contDiff.differentiable (by decide)
  have hf2_cd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff |>.2.2
  have hf2_diff : Differentiable ℝ (deriv f) := hf2_cd.differentiable (by decide)
  have hf1_cont : Continuous (deriv f) := hf2_cd.continuous
  have hf3_cd : ContDiff ℝ 1 (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hf2_cd |>.2.2
  have hf3_diff : Differentiable ℝ (deriv (deriv f)) := hf3_cd.differentiable (by decide)
  have hf2_cont : Continuous (deriv (deriv f)) := hf3_cd.continuous
  have hf3_cont : Continuous (deriv (deriv (deriv f))) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hf3_cd |>.2.2).continuous
  have hf2_bd : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hf.deriv2_nonneg y)]
    linarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]
  have heq : deriv (deriv (parisiStepOp α v f)) = fun x ↦
      parisiTiltExpect α v f x (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v)) +
        α * (parisiTiltExpect α v f x (fun z ↦ (deriv f (x + z * Real.sqrt v)) ^ 2) -
          (parisiTiltExpect α v f x (fun z ↦ deriv f (x + z * Real.sqrt v))) ^ 2) := by
    ext x
    rw [(hasDerivAt_deriv_parisiStepOp_of_bounds hα hf x).deriv, parisiTiltCov_def]
    simp only [sq]
  rw [heq]
  have hd_E2 := hasDerivAt_parisiTiltExpect_of_bounded (α := α) (v := v) hf.lipschitz_one
    hf1_diff hf1_cont hf.abs_deriv_le_one
    (φ := fun t z ↦ deriv (deriv f) (t + z * Real.sqrt v))
    (φ' := fun t z ↦ deriv (deriv (deriv f)) (t + z * Real.sqrt v))
    (fun t z ↦ hasDerivAt_shift hf3_diff (z * Real.sqrt v) t)
    (fun t ↦ hf2_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (fun t ↦ hf3_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (fun _ _ ↦ hf2_bd _) (fun _ _ ↦ hf.abs_deriv3_le _) x₀
  have hd_E1sq := hasDerivAt_parisiTiltExpect_of_bounded (α := α) (v := v) hf.lipschitz_one
    hf1_diff hf1_cont hf.abs_deriv_le_one
    (φ := fun t z ↦ (deriv f (t + z * Real.sqrt v)) ^ 2)
    (φ' := fun t z ↦ 2 * deriv f (t + z * Real.sqrt v) * deriv (deriv f) (t + z * Real.sqrt v))
    (fun t z ↦ ((hasDerivAt_shift hf2_diff (z * Real.sqrt v) t).pow 2).congr_deriv (by ring))
    (fun t ↦ (hf1_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).pow 2)
    (fun t ↦ (continuous_const.mul (hf1_cont.comp (continuous_const.add
      (continuous_id.mul continuous_const)))).mul (hf2_cont.comp
        (continuous_const.add (continuous_id.mul continuous_const))))
    (fun t z ↦ by
      rw [abs_pow]
      calc |deriv f (t + z * Real.sqrt v)| ^ 2 ≤ 1 ^ 2 := by
            gcongr; exact hf.abs_deriv_le_one _
        _ = 1 := one_pow 2)
    (fun t z ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le]
      calc 2 * |deriv f (t + z * Real.sqrt v)| * |deriv (deriv f) (t + z * Real.sqrt v)|
          ≤ 2 * 1 * 1 := by
            gcongr
            · exact hf.abs_deriv_le_one _
            · exact hf2_bd _
        _ = 2 := by ring) x₀
  have hd_E1 := hasDerivAt_parisiTiltExpect_of_bounded (α := α) (v := v) hf.lipschitz_one
    hf1_diff hf1_cont hf.abs_deriv_le_one
    (φ := fun t z ↦ deriv f (t + z * Real.sqrt v))
    (φ' := fun t z ↦ deriv (deriv f) (t + z * Real.sqrt v))
    (fun t z ↦ hasDerivAt_shift hf2_diff (z * Real.sqrt v) t)
    (fun t ↦ hf1_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (fun t ↦ hf2_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
    (fun _ _ ↦ hf.abs_deriv_le_one _) (fun _ _ ↦ hf2_bd _) x₀
  have hcomb := hd_E2.add ((hd_E1sq.sub (hd_E1.pow 2)).const_mul α)
  refine hcomb.congr_deriv ?_
  let D1 : ℝ → ℝ := fun z ↦ deriv f (x₀ + z * Real.sqrt v)
  let D2 : ℝ → ℝ := fun z ↦ deriv (deriv f) (x₀ + z * Real.sqrt v)
  let μ1 : ℝ := parisiTiltExpect α v f x₀ D1
  have hμ1 : deriv (parisiStepOp α v f) x₀ = μ1 :=
    (hasDerivAt_parisiStepOp_of_bounds hα hf x₀).deriv
  rw [hμ1]
  have hint_prod : Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v)) * (D1 z * D2 z))
      γ :=
    integrable_exp_alpha_step_mul_pow hf.lipschitz_one x₀
      ((hf1_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
        (hf2_cont.comp (continuous_const.add
          (continuous_id.mul continuous_const)))).aestronglyMeasurable
      (C := 1) (k := 0) fun z ↦ by
        simp only [pow_zero, abs_mul]
        have h1 : |D1 z| * |D2 z| ≤ 1 * 1 :=
          mul_le_mul (hf.abs_deriv_le_one _) (hf2_bd _) (abs_nonneg _) zero_le_one
        linarith
  have hint_p (k : ℕ) :
      Integrable (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v)) * (D1 z) ^ k) γ :=
    integrable_exp_alpha_step_mul_pow hf.lipschitz_one x₀
      ((hf1_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).pow k).aestronglyMeasurable
      (C := 1) (k := 0) fun z ↦ by
        simp only [pow_zero, abs_pow]
        have h1 : |D1 z| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (hf.abs_deriv_le_one _)
        linarith
  have h2D12 : parisiTiltExpect α v f x₀ (fun z ↦ 2 * D1 z * D2 z) =
      2 * parisiTiltExpect α v f x₀ (fun z ↦ D2 z * D1 z) := by
    rw [parisiTiltExpect_def, parisiTiltExpect_def, mul_left_comm]
    refine congrArg (fun r ↦ (parisiTiltZ α v f x₀)⁻¹ * r) ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  have hcube : parisiTiltExpect α v f x₀ (fun z ↦ (D1 z - μ1) ^ 3) =
      parisiTiltExpect α v f x₀ (fun z ↦ (D1 z) ^ 2 * D1 z) -
        3 * μ1 * parisiTiltExpect α v f x₀ (fun z ↦ D1 z * D1 z) + 2 * μ1 ^ 3 := by
    have hexp : (fun z ↦ Real.exp (α * f (x₀ + z * Real.sqrt v)) * (D1 z - μ1) ^ 3) =
        fun z ↦ ((Real.exp (α * f (x₀ + z * Real.sqrt v)) * (D1 z) ^ 3 -
          3 * μ1 * (Real.exp (α * f (x₀ + z * Real.sqrt v)) * (D1 z) ^ 2)) +
          3 * μ1 ^ 2 * (Real.exp (α * f (x₀ + z * Real.sqrt v)) * D1 z)) -
          μ1 ^ 3 * Real.exp (α * f (x₀ + z * Real.sqrt v)) := by
      ext z; ring
    have hi3 := hint_p 3
    have hi2 := (hint_p 2).const_mul (3 * μ1)
    have hi1 : Integrable
        (fun z ↦ 3 * μ1 ^ 2 * (Real.exp (α * f (x₀ + z * Real.sqrt v)) * D1 z)) γ :=
      ((hint_p 1).congr (ae_of_all _ fun z ↦ by dsimp only; rw [pow_one])).const_mul (3 * μ1 ^ 2)
    have hi0 := (integrable_exp_alpha_step hf.lipschitz_one x₀ (α := α) (v := v)).const_mul
      (μ1 ^ 3)
    have hs1 := integral_sub ((hi3.sub hi2).add hi1) hi0
    have hs2 := integral_add (hi3.sub hi2) hi1
    have hs3 := integral_sub hi3 hi2
    dsimp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 hs3
    rw [parisiTiltExpect_def, hexp, hs1, hs2, hs3,
      integral_const_mul, integral_const_mul, integral_const_mul, ← parisiTiltZ_def]
    have hZne := (parisiTiltZ_pos (α := α) (v := v) hf.lipschitz_one x₀).ne'
    have heq2 : (fun z ↦ D1 z * D1 z) = fun z ↦ (D1 z) ^ 2 := funext fun z ↦ (sq (D1 z)).symm
    have heq3 : (fun z ↦ (D1 z) ^ 2 * D1 z) = fun z ↦ (D1 z) ^ 3 :=
      funext fun z ↦ by ring
    rw [heq2, heq3, parisiTiltExpect_def, parisiTiltExpect_def]
    set Z := parisiTiltZ α v f x₀
    set I1 := ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * D1 z ∂γ
    set I2 := ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * (D1 z) ^ 2 ∂γ
    set I3 := ∫ z, Real.exp (α * f (x₀ + z * Real.sqrt v)) * (D1 z) ^ 3 ∂γ
    have hμ_eq : Z⁻¹ * I1 = μ1 := by rw [← parisiTiltExpect_def]
    have hI1 : I1 = Z * μ1 := by rw [← hμ_eq, mul_inv_cancel_left₀ hZne]
    rw [hI1]; field_simp [hZne]; ring
  rw [h2D12, hcube, parisiTiltCov_def, parisiTiltCov_def, parisiTiltCov_def]
  have hcov_symm : parisiTiltExpect α v f x₀ (fun z ↦ D2 z * D1 z) =
      parisiTiltExpect α v f x₀ (fun z ↦ D1 z * D2 z) := by
    rw [parisiTiltExpect_def, parisiTiltExpect_def]
    refine congrArg (fun r ↦ (parisiTiltZ α v f x₀)⁻¹ * r)
      (integral_congr_ae (ae_of_all _ fun z ↦ by ring))
  have hcov_sq : parisiTiltExpect α v f x₀ (fun z ↦ (D1 z) ^ 2 * D1 z) =
      parisiTiltExpect α v f x₀ (fun z ↦ D1 z * D1 z * D1 z) := by
    rw [parisiTiltExpect_def, parisiTiltExpect_def]
    refine congrArg (fun r ↦ (parisiTiltZ α v f x₀)⁻¹ * r)
      (integral_congr_ae (ae_of_all _ fun z ↦ by ring))
  have hsq_eq : parisiTiltExpect α v f x₀ (fun z ↦ (D1 z) ^ 2) =
      parisiTiltExpect α v f x₀ (fun z ↦ D1 z * D1 z) := by
    rw [parisiTiltExpect_def, parisiTiltExpect_def]
    refine congrArg (fun r ↦ (parisiTiltZ α v f x₀)⁻¹ * r)
      (integral_congr_ae (ae_of_all _ fun z ↦ by ring))
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  dsimp only [D1, D2, μ1] at hcov_symm hcov_sq hsq_eq ⊢
  rw [hcov_symm, hcov_sq, hsq_eq]
  ring

lemma hasParisiBounds_parisiStepOp {α v V M : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hv0 : 0 ≤ v) (hvV : v ≤ V) (hM : 0 ≤ M) {f : ℝ → ℝ} (hf : HasParisiBounds M f) :
    HasParisiBounds ((M + 1) * Real.exp (3 * parisiCovBound V * v) - 1)
      (parisiStepOp α v f) := by
  let g := parisiStepOp α v f
  have hf_lip := hf.lipschitz_one
  have hf2_cd : ContDiff ℝ 2 (deriv f) := (contDiff_succ_iff_deriv (n := 2)).mp hf.contDiff |>.2.2
  have hf1_cont : Continuous (deriv f) := hf2_cd.continuous
  have hf3_cd : ContDiff ℝ 1 (deriv (deriv f)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hf2_cd |>.2.2
  have hf2_cont : Continuous (deriv (deriv f)) := hf3_cd.continuous
  have hf3_cont : Continuous (deriv (deriv (deriv f))) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp hf3_cd |>.2.2).continuous
  have hf2_bd : ∀ y, |deriv (deriv f) y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hf.deriv2_nonneg y)]
    linarith [hf.deriv2_le_one_sub_sq y, sq_nonneg (deriv f y)]
  have hg1_eq : deriv g = fun x ↦
      parisiTiltExpect α v f x (fun z ↦ deriv f (x + z * Real.sqrt v)) :=
    funext fun x ↦ (hasDerivAt_parisiStepOp_of_bounds hα0 hf x).deriv
  have hg2_eq : deriv (deriv g) = fun x ↦
      parisiTiltExpect α v f x (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v)) +
        α * parisiTiltCov α v f x (fun z ↦ deriv f (x + z * Real.sqrt v))
          (fun z ↦ deriv f (x + z * Real.sqrt v)) :=
    funext fun x ↦ (hasDerivAt_deriv_parisiStepOp_of_bounds hα0 hf x).deriv
  have hg3_eq : deriv (deriv (deriv g)) = fun x ↦
      parisiTiltExpect α v f x (fun z ↦ deriv (deriv (deriv f)) (x + z * Real.sqrt v)) +
        3 * α * parisiTiltCov α v f x (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v))
          (fun z ↦ deriv f (x + z * Real.sqrt v)) +
        α ^ 2 * parisiTiltExpect α v f x (fun z ↦
          (deriv f (x + z * Real.sqrt v) - deriv g x) ^ 3) :=
    funext fun x ↦ (hasDerivAt_deriv2_parisiStepOp_of_bounds hα0 hM hf x).deriv
  have hg_diff : Differentiable ℝ g :=
    fun x ↦ (hasDerivAt_parisiStepOp_of_bounds hα0 hf x).differentiableAt
  have hg1_diff : Differentiable ℝ (deriv g) :=
    fun x ↦ (hasDerivAt_deriv_parisiStepOp_of_bounds hα0 hf x).differentiableAt
  have hg2_diff : Differentiable ℝ (deriv (deriv g)) :=
    fun x ↦ (hasDerivAt_deriv2_parisiStepOp_of_bounds hα0 hM hf x).differentiableAt
  have hg1_cont : Continuous (deriv g) := hg1_diff.continuous
  have hg3_cont : Continuous (deriv (deriv (deriv g))) := by
    rw [hg3_eq]
    have hc1 := continuous_parisiTiltExpect_of_bounded (α := α) (v := v) hf_lip
      (φ := fun t z ↦ deriv (deriv (deriv f)) (t + z * Real.sqrt v)) (C := M)
      (fun z ↦ hf3_cont.comp (continuous_id.add continuous_const))
      (fun t ↦ hf3_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
      (fun _ _ ↦ hf.abs_deriv3_le _)
    have hc2a := continuous_parisiTiltExpect_of_bounded (α := α) (v := v) hf_lip
      (φ := fun t z ↦ deriv (deriv f) (t + z * Real.sqrt v) * deriv f (t + z * Real.sqrt v))
      (C := 1)
      (fun z ↦ (hf2_cont.comp (continuous_id.add continuous_const)).mul
        (hf1_cont.comp (continuous_id.add continuous_const)))
      (fun t ↦ (hf2_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
        (hf1_cont.comp (continuous_const.add (continuous_id.mul continuous_const))))
      (fun t z ↦ by
        rw [abs_mul]
        calc |deriv (deriv f) (t + z * Real.sqrt v)| * |deriv f (t + z * Real.sqrt v)|
            ≤ 1 * 1 := mul_le_mul (hf2_bd _) (hf.abs_deriv_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1)
    have hc2b := continuous_parisiTiltExpect_of_bounded (α := α) (v := v) hf_lip
      (φ := fun t z ↦ deriv (deriv f) (t + z * Real.sqrt v)) (C := 1)
      (fun z ↦ hf2_cont.comp (continuous_id.add continuous_const))
      (fun t ↦ hf2_cont.comp (continuous_const.add (continuous_id.mul continuous_const)))
      (fun _ _ ↦ hf2_bd _)
    have hc3 := continuous_parisiTiltExpect_of_bounded (α := α) (v := v) hf_lip
      (φ := fun t z ↦ (deriv f (t + z * Real.sqrt v) - deriv g t) ^ 3) (C := 8)
      (fun z ↦ ((hf1_cont.comp (continuous_id.add continuous_const)).sub hg1_cont).pow 3)
      (fun t ↦ ((hf1_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).sub continuous_const).pow 3)
      (fun t z ↦ by
        have hg1_bd : |deriv g t| ≤ 1 := by
          rw [hg1_eq]
          have h1 : parisiTiltExpect α v f t (fun z ↦ deriv f (t + z * Real.sqrt v)) ≤ 1 := by
            rw [← parisiTiltExpect_const hf_lip t 1, parisiTiltExpect_def, parisiTiltExpect_def]
            refine mul_le_mul_of_nonneg_left (integral_mono
              (integrable_exp_alpha_step_mul_pow hf_lip t (hf1_cont.comp (continuous_const.add
                (continuous_id.mul continuous_const))).aestronglyMeasurable (C := 1) (k := 0)
                fun z ↦ by
                  simp only [pow_zero]; linarith [hf.abs_deriv_le_one (t + z * Real.sqrt v)])
              ((integrable_exp_alpha_step hf_lip t (α := α) (v := v)).mul_const 1) fun z ↦ ?_)
              (inv_nonneg.mpr (parisiTiltZ_pos hf_lip t).le)
            simp only [mul_one]
            exact mul_le_of_le_one_right (Real.exp_pos _).le
              ((abs_le.mp (hf.abs_deriv_le_one _)).2)
          have h2 : -1 ≤ parisiTiltExpect α v f t (fun z ↦ deriv f (t + z * Real.sqrt v)) := by
            rw [← parisiTiltExpect_const hf_lip t (-1), parisiTiltExpect_def, parisiTiltExpect_def]
            refine mul_le_mul_of_nonneg_left (integral_mono
              ((integrable_exp_alpha_step hf_lip t (α := α) (v := v)).mul_const (-1))
              (integrable_exp_alpha_step_mul_pow hf_lip t (hf1_cont.comp (continuous_const.add
                (continuous_id.mul continuous_const))).aestronglyMeasurable (C := 1) (k := 0)
                fun z ↦ by
                  simp only [pow_zero]; linarith [hf.abs_deriv_le_one (t + z * Real.sqrt v)])
              fun z ↦ ?_) (inv_nonneg.mpr (parisiTiltZ_pos hf_lip t).le)
            exact mul_le_mul_of_nonneg_left (abs_le.mp (hf.abs_deriv_le_one _)).1
              (Real.exp_pos _).le
          exact abs_le.mpr ⟨h2, h1⟩
        rw [abs_pow]
        have hsub : |deriv f (t + z * Real.sqrt v) - deriv g t| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [hf.abs_deriv_le_one (t + z * Real.sqrt v), hg1_bd])
        calc |deriv f (t + z * Real.sqrt v) - deriv g t| ^ 3 ≤ 2 ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg _) hsub 3
          _ = 8 := by norm_num)
    have hcov_cont : Continuous (fun t ↦ parisiTiltCov α v f t
        (fun z ↦ deriv (deriv f) (t + z * Real.sqrt v))
        (fun z ↦ deriv f (t + z * Real.sqrt v))) := by
      simp_rw [parisiTiltCov_def]
      exact hc2a.sub (hc2b.mul (hg1_eq ▸ hg1_cont))
    exact (hc1.add (continuous_const.mul hcov_cont)).add (continuous_const.mul hc3)
  have hcd3 : ContDiff ℝ 3 g :=
    (contDiff_succ_iff_deriv (n := 2)).mpr ⟨hg_diff, by simp,
      (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hg1_diff, by simp,
        contDiff_one_iff_deriv.mpr ⟨hg2_diff, hg3_cont⟩⟩⟩
  have hmono_expect (x : ℝ) {φ : ℝ → ℝ} (hφm : AEStronglyMeasurable φ (gaussianReal 0 1))
      {a b : ℝ} (ha : ∀ z, a ≤ φ z) (hb : ∀ z, φ z ≤ b) :
      a ≤ parisiTiltExpect α v f x φ ∧ parisiTiltExpect α v f x φ ≤ b := by
    have hCbd : ∀ z, |φ z| ≤ max |a| |b| * (1 + |z| ^ 0) := fun z ↦ by
      simp only [pow_zero]
      have hab : |φ z| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [ha z, le_abs_self a, neg_le_abs a, le_max_left |a| |b|],
         by linarith [hb z, le_abs_self b, le_max_right |a| |b|]⟩
      linarith [le_max_left |a| |b|, abs_nonneg a]
    have hint := integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf_lip x hφm hCbd
    have hinta := (integrable_exp_alpha_step hf_lip x (α := α) (v := v)).mul_const a
    have hintb := (integrable_exp_alpha_step hf_lip x (α := α) (v := v)).mul_const b
    have hZnn : 0 ≤ (parisiTiltZ α v f x)⁻¹ :=
      inv_nonneg.mpr (parisiTiltZ_pos (α := α) (v := v) hf_lip x).le
    refine ⟨?_, ?_⟩
    · rw [← parisiTiltExpect_const hf_lip x a, parisiTiltExpect_def, parisiTiltExpect_def]
      exact mul_le_mul_of_nonneg_left (integral_mono hinta hint fun z ↦
        mul_le_mul_of_nonneg_left (ha z) (Real.exp_pos _).le) hZnn
    · rw [← parisiTiltExpect_const hf_lip x b, parisiTiltExpect_def, parisiTiltExpect_def]
      exact mul_le_mul_of_nonneg_left (integral_mono hint hintb fun z ↦
        mul_le_mul_of_nonneg_left (hb z) (Real.exp_pos _).le) hZnn
  have hg1_bd (x : ℝ) : |deriv g x| ≤ 1 := by
    rw [hg1_eq]
    have h := hmono_expect x (φ := fun z ↦ deriv f (x + z * Real.sqrt v))
      (hf1_cont.comp
        (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
      (fun z ↦ (abs_le.mp (hf.abs_deriv_le_one (x + z * Real.sqrt v))).1)
      (fun z ↦ (abs_le.mp (hf.abs_deriv_le_one (x + z * Real.sqrt v))).2)
    exact abs_le.mpr h
  have hcov_nn (x : ℝ) : 0 ≤ parisiTiltCov α v f x (fun z ↦ deriv f (x + z * Real.sqrt v))
      (fun z ↦ deriv f (x + z * Real.sqrt v)) := by
    have hm1 : AEStronglyMeasurable (fun z ↦ deriv f (x + z * Real.sqrt v)) (gaussianReal 0 1) :=
      (hf1_cont.comp
        (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
    rw [parisiTiltCov_symm_integral hf_lip x
      (φ := fun z ↦ deriv f (x + z * Real.sqrt v))
      (ψ := fun z ↦ deriv f (x + z * Real.sqrt v))
      hm1 hm1 (C₁ := 1) (C₂ := 1) (k₁ := 0) (k₂ := 0)
      (fun z ↦ by
        simp only [pow_zero]; linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v)])
      (fun z ↦ by
        simp only [pow_zero]; linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v)])]
    refine mul_nonneg (by positivity) (integral_nonneg fun p ↦ ?_)
    have hsq : (deriv f (x + p.1 * Real.sqrt v) - deriv f (x + p.2 * Real.sqrt v)) *
        (deriv f (x + p.1 * Real.sqrt v) - deriv f (x + p.2 * Real.sqrt v)) =
        (deriv f (x + p.1 * Real.sqrt v) - deriv f (x + p.2 * Real.sqrt v)) ^ 2 := by ring
    rw [mul_assoc, hsq]; positivity
  have hg2_nn (x : ℝ) : 0 ≤ deriv (deriv g) x := by
    rw [hg2_eq]
    have hE2 := (hmono_expect x (φ := fun z ↦ deriv (deriv f) (x + z * Real.sqrt v))
      (hf2_cont.comp
        (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
      (fun z ↦ hf.deriv2_nonneg _) (fun z ↦ (abs_le.mp (hf2_bd _)).2)).1
    linarith [mul_nonneg hα0 (hcov_nn x)]
  have hg2_ub (x : ℝ) : deriv (deriv g) x ≤ 1 - (deriv g x) ^ 2 := by
    have hg2x : deriv (deriv g) x =
        parisiTiltExpect α v f x (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v)) +
          α * (parisiTiltExpect α v f x (fun z ↦
            deriv f (x + z * Real.sqrt v) * deriv f (x + z * Real.sqrt v)) -
            (deriv g x) ^ 2) := by
      rw [hg2_eq, hg1_eq]; dsimp only; rw [parisiTiltCov_def, sq]
    have hvar : (deriv g x) ^ 2 ≤ parisiTiltExpect α v f x (fun z ↦
        deriv f (x + z * Real.sqrt v) * deriv f (x + z * Real.sqrt v)) := by
      have hc := hcov_nn x
      rw [parisiTiltCov_def] at hc
      rw [hg1_eq]; dsimp only; rw [sq]; linarith
    have hsum : parisiTiltExpect α v f x (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v)) +
        parisiTiltExpect α v f x (fun z ↦
          deriv f (x + z * Real.sqrt v) * deriv f (x + z * Real.sqrt v)) =
        parisiTiltExpect α v f x (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v) +
          deriv f (x + z * Real.sqrt v) * deriv f (x + z * Real.sqrt v)) := by
      have hm2 : AEStronglyMeasurable (fun z ↦ deriv (deriv f) (x + z * Real.sqrt v))
          (gaussianReal 0 1) :=
        (hf2_cont.comp
          (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
      have hm1 : AEStronglyMeasurable (fun z ↦
          deriv f (x + z * Real.sqrt v) * deriv f (x + z * Real.sqrt v)) (gaussianReal 0 1) :=
        ((hf1_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
          (hf1_cont.comp
            (continuous_const.add (continuous_id.mul continuous_const)))).aestronglyMeasurable
      have hi2 := integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf_lip x hm2
        (C := 1) (k := 0) fun z ↦ by
        simp only [pow_zero]; linarith [hf2_bd (x + z * Real.sqrt v)]
      have hi1 := integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf_lip x hm1
        (C := 1) (k := 0) fun z ↦ by
        simp only [pow_zero]; rw [abs_mul]
        have h1 : |deriv f (x + z * Real.sqrt v)| * |deriv f (x + z * Real.sqrt v)| ≤ 1 * 1 :=
          mul_le_mul (hf.abs_deriv_le_one _) (hf.abs_deriv_le_one _) (abs_nonneg _) zero_le_one
        linarith
      rw [parisiTiltExpect_def, parisiTiltExpect_def, parisiTiltExpect_def, ← mul_add]
      refine congrArg (fun r ↦ (parisiTiltZ α v f x)⁻¹ * r) ?_
      rw [← integral_add hi2 hi1]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
    have hE_le_one : parisiTiltExpect α v f x (fun z ↦
        deriv (deriv f) (x + z * Real.sqrt v) +
          deriv f (x + z * Real.sqrt v) * deriv f (x + z * Real.sqrt v)) ≤ 1 := by
      refine (hmono_expect x (φ := fun z ↦
        deriv (deriv f) (x + z * Real.sqrt v) +
          deriv f (x + z * Real.sqrt v) * deriv f (x + z * Real.sqrt v))
        ((hf2_cont.comp (continuous_const.add
          (continuous_id.mul continuous_const))).add ((hf1_cont.comp
          (continuous_const.add (continuous_id.mul continuous_const))).mul (hf1_cont.comp
          (continuous_const.add (continuous_id.mul continuous_const))))).aestronglyMeasurable
        (a := 0) (b := 1) (fun z ↦ add_nonneg (hf.deriv2_nonneg _) (mul_self_nonneg _))
        fun z ↦ ?_).2
      have h1 := hf.deriv2_le_one_sub_sq (x + z * Real.sqrt v)
      nlinarith [sq (deriv f (x + z * Real.sqrt v))]
    nlinarith [hα0, hα1, hvar, hsum, hE_le_one]
  have hg3_bd (x : ℝ) :
      |deriv (deriv (deriv g)) x| ≤ (M + 1) * Real.exp (3 * parisiCovBound V * v) - 1 := by
    rw [hg3_eq]
    let D1 : ℝ → ℝ := fun z ↦ deriv f (x + z * Real.sqrt v)
    let D2 : ℝ → ℝ := fun z ↦ deriv (deriv f) (x + z * Real.sqrt v)
    let D3 : ℝ → ℝ := fun z ↦ deriv (deriv (deriv f)) (x + z * Real.sqrt v)
    have hE3 : |parisiTiltExpect α v f x D3| ≤ M := abs_le.mpr
      (hmono_expect x (φ := D3) (hf3_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).aestronglyMeasurable
        (fun z ↦ (abs_le.mp (hf.abs_deriv3_le _)).1)
        (fun z ↦ (abs_le.mp (hf.abs_deriv3_le _)).2))
    have hD1_m : AEStronglyMeasurable D1 (gaussianReal 0 1) :=
      (hf1_cont.comp
        (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
    have hD2_m : AEStronglyMeasurable D2 (gaussianReal 0 1) :=
      (hf2_cont.comp
        (continuous_const.add (continuous_id.mul continuous_const))).aestronglyMeasurable
    have hD1_lip : ∀ z₁ z₂, |D1 z₁ - D1 z₂| ≤ 1 * Real.sqrt v * |z₁ - z₂| := fun z₁ z₂ ↦ by
      calc |D1 z₁ - D1 z₂|
          = |deriv f (x + z₁ * Real.sqrt v) - deriv f (x + z₂ * Real.sqrt v)| := rfl
        _ ≤ |(x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v)| := hf.deriv_lipschitz_one _ _
        _ = 1 * Real.sqrt v * |z₁ - z₂| := by
            rw [show (x + z₁ * Real.sqrt v) - (x + z₂ * Real.sqrt v) = (z₁ - z₂) * Real.sqrt v
              by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]; ring
    have hD2_lip : ∀ z₁ z₂, |D2 z₁ - D2 z₂| ≤ M * Real.sqrt v * |z₁ - z₂| := fun z₁ z₂ ↦ by
      have hd := hf.deriv2_lipschitz hM (x + z₁ * Real.sqrt v) (x + z₂ * Real.sqrt v)
      rwa [show x + z₁ * Real.sqrt v - (x + z₂ * Real.sqrt v) = (z₁ - z₂) * Real.sqrt v by ring,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg v), mul_comm |z₁ - z₂| _, ← mul_assoc] at hd
    have hcov21 : |parisiTiltCov α v f x D2 D1| ≤ parisiCovBound V * M * v := by
      have hc := abs_parisiTiltCov_le_of_lip hα0 hα1 hv0 hvV hf_lip x hD2_m hD1_m
        (C₁ := 1) (C₂ := 1) (k₁ := 0) (k₂ := 0)
        (fun z ↦ by simp only [pow_zero]; linarith [hf2_bd (x + z * Real.sqrt v)])
        (fun z ↦ by simp only [pow_zero]; linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v)])
        hM zero_le_one hD2_lip hD1_lip
      rw [parisiCovBound_def]; simpa only [mul_one] using hc
    have hvar1 : |parisiTiltCov α v f x D1 D1| ≤ parisiCovBound V * v := by
      have hc := abs_parisiTiltCov_le_of_lip hα0 hα1 hv0 hvV hf_lip x hD1_m hD1_m
        (C₁ := 1) (C₂ := 1) (k₁ := 0) (k₂ := 0)
        (fun z ↦ by simp only [pow_zero]; linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v)])
        (fun z ↦ by simp only [pow_zero]; linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v)])
        zero_le_one zero_le_one hD1_lip hD1_lip
      rw [parisiCovBound_def]; simpa only [mul_one] using hc
    have hE_cube : |parisiTiltExpect α v f x (fun z ↦ (D1 z - deriv g x) ^ 3)| ≤
        2 * parisiCovBound V * v := by
      have hvar_eq : parisiTiltExpect α v f x (fun z ↦ (D1 z - deriv g x) ^ 2) =
          parisiTiltCov α v f x D1 D1 := by
        have hi2 := integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf_lip x
          (hD1_m.mul hD1_m) (C := 1) (k := 0) fun z ↦ by
            simp only [pow_zero]
            dsimp only [Pi.mul_apply]
            rw [abs_mul]
            have h1 : |D1 z| * |D1 z| ≤ 1 * 1 := mul_le_mul (hf.abs_deriv_le_one _)
              (hf.abs_deriv_le_one _) (abs_nonneg _) zero_le_one
            linarith
        have hi1 := (integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf_lip x hD1_m
          (C := 1) (k := 0) fun z ↦ by
            simp only [pow_zero]; linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v)]).const_mul
            (2 * deriv g x)
        have hi0 := (integrable_exp_alpha_step hf_lip x (α := α) (v := v)).const_mul
          ((deriv g x) ^ 2)
        rw [parisiTiltExpect_def]
        have hsplit : (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * (D1 z - deriv g x) ^ 2
            ∂gaussianReal 0 1) =
            (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * (D1 z * D1 z) ∂gaussianReal 0 1) -
              2 * deriv g x * (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * D1 z
                ∂gaussianReal 0 1) +
              (deriv g x) ^ 2 * parisiTiltZ α v f x := by
          have heq : (fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * (D1 z - deriv g x) ^ 2) =
              fun z ↦ Real.exp (α * f (x + z * Real.sqrt v)) * (D1 z * D1 z) -
                2 * deriv g x * (Real.exp (α * f (x + z * Real.sqrt v)) * D1 z) +
                (deriv g x) ^ 2 * Real.exp (α * f (x + z * Real.sqrt v)) := by
            ext z; ring
          have hs1 := integral_add (hi2.sub hi1) hi0
          have hs2 := integral_sub hi2 hi1
          dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at hs1 hs2
          rw [heq, hs1, hs2, integral_const_mul, integral_const_mul, ← parisiTiltZ_def]
        rw [hsplit, parisiTiltCov_def, parisiTiltExpect_def, parisiTiltExpect_def]
        have hμ : (parisiTiltZ α v f x)⁻¹ *
            (∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * D1 z ∂gaussianReal 0 1) =
            deriv g x := by rw [← parisiTiltExpect_def, hg1_eq]
        have hZne := (parisiTiltZ_pos (α := α) (v := v) hf_lip x).ne'
        set Z := parisiTiltZ α v f x
        set I1 := ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * D1 z ∂gaussianReal 0 1
        set I2 := ∫ z, Real.exp (α * f (x + z * Real.sqrt v)) * (D1 z * D1 z) ∂gaussianReal 0 1
        have hI1 : I1 = Z * deriv g x := by rw [← hμ, mul_inv_cancel_left₀ hZne]
        rw [hI1]
        field_simp [hZne]
        ring
      have hpt : ∀ z, |(D1 z - deriv g x) ^ 3| ≤ 2 * (D1 z - deriv g x) ^ 2 := fun z ↦ by
        have h2 : |D1 z - deriv g x| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v), hg1_bd x])
        rw [abs_pow, show |D1 z - deriv g x| ^ 3 = |D1 z - deriv g x| * |D1 z - deriv g x| ^ 2
            by ring, sq_abs]
        exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      have h_ub : |parisiTiltExpect α v f x (fun z ↦ (D1 z - deriv g x) ^ 3)| ≤
          2 * parisiTiltExpect α v f x (fun z ↦ (D1 z - deriv g x) ^ 2) := by
        have hZnn : 0 ≤ (parisiTiltZ α v f x)⁻¹ :=
          inv_nonneg.mpr (parisiTiltZ_pos (α := α) (v := v) hf_lip x).le
        rw [parisiTiltExpect_def, parisiTiltExpect_def, abs_mul, abs_of_nonneg hZnn, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ hZnn
        refine abs_integral_le_integral_abs.trans ?_
        have hc_m : AEStronglyMeasurable (fun _ : ℝ ↦ deriv g x) (gaussianReal 0 1) :=
          aestronglyMeasurable_const
        have hi3 := (integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf_lip x
          ((hD1_m.sub hc_m).pow 3) (C := 8) (k := 0) fun z ↦ by
            simp only [pow_zero]; dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [abs_pow]
            have h2 : |D1 z - deriv g x| ≤ 2 :=
              (abs_sub _ _).trans (by
                linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v), hg1_bd x])
            have h3 : |D1 z - deriv g x| ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h2 3
            linarith).abs
        have hi2 := (integrable_exp_alpha_step_mul_pow (α := α) (v := v) hf_lip x
          ((hD1_m.sub hc_m).pow 2) (C := 4) (k := 0) fun z ↦ by
            simp only [pow_zero]; dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [abs_pow]
            have h2 : |D1 z - deriv g x| ≤ 2 :=
              (abs_sub _ _).trans (by
                linarith [hf.abs_deriv_le_one (x + z * Real.sqrt v), hg1_bd x])
            have h3 : |D1 z - deriv g x| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
            linarith).const_mul 2
        rw [← integral_const_mul]
        refine integral_mono hi3 hi2 fun z ↦ ?_
        dsimp only
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (α * f (x + z * Real.sqrt v)) * |(D1 z - deriv g x) ^ 3|
            ≤ Real.exp (α * f (x + z * Real.sqrt v)) * (2 * (D1 z - deriv g x) ^ 2) :=
              mul_le_mul_of_nonneg_left (hpt z) (Real.exp_pos _).le
          _ = 2 * (Real.exp (α * f (x + z * Real.sqrt v)) * (D1 z - deriv g x) ^ 2) := by ring
      calc |parisiTiltExpect α v f x (fun z ↦ (D1 z - deriv g x) ^ 3)|
          ≤ 2 * parisiTiltExpect α v f x (fun z ↦ (D1 z - deriv g x) ^ 2) := h_ub
        _ = 2 * parisiTiltCov α v f x D1 D1 := by rw [hvar_eq]
        _ ≤ 2 * (parisiCovBound V * v) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hvar1) zero_le_two
        _ = 2 * parisiCovBound V * v := by ring
    have htri : |parisiTiltExpect α v f x D3 + 3 * α * parisiTiltCov α v f x D2 D1 +
          α ^ 2 * parisiTiltExpect α v f x (fun z ↦ (D1 z - deriv g x) ^ 3)| ≤
        M + 3 * parisiCovBound V * M * v + 2 * parisiCovBound V * v := by
      refine (abs_add_le _ _).trans ?_
      refine ((add_le_add (abs_add_le _ _) (le_rfl))).trans ?_
      have ht2 : |3 * α * parisiTiltCov α v f x D2 D1| ≤ 3 * parisiCovBound V * M * v := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg hα0]
        calc 3 * α * |parisiTiltCov α v f x D2 D1|
            ≤ 3 * 1 * (parisiCovBound V * M * v) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hα1 (by norm_num)) hcov21
                (abs_nonneg _) (by norm_num)
          _ = 3 * parisiCovBound V * M * v := by ring
      have ht3 : |α ^ 2 * parisiTiltExpect α v f x (fun z ↦ (D1 z - deriv g x) ^ 3)| ≤
          2 * parisiCovBound V * v := by
        rw [abs_mul, abs_pow, abs_of_nonneg hα0]
        have hαsq : α ^ 2 ≤ 1 := by nlinarith
        calc α ^ 2 * |parisiTiltExpect α v f x (fun z ↦ (D1 z - deriv g x) ^ 3)|
            ≤ 1 * (2 * parisiCovBound V * v) := mul_le_mul hαsq hE_cube (abs_nonneg _) zero_le_one
          _ = 2 * parisiCovBound V * v := one_mul _
      linarith [hE3, ht2, ht3]
    have hcb_nn : 0 ≤ parisiCovBound V := parisiCovBound_nonneg V
    have hexp_le : 1 + 3 * parisiCovBound V * v ≤ Real.exp (3 * parisiCovBound V * v) := by
      linarith [Real.add_one_le_exp (3 * parisiCovBound V * v)]
    have halg : M + 3 * parisiCovBound V * M * v + 2 * parisiCovBound V * v ≤
        (M + 1) * (1 + 3 * parisiCovBound V * v) - 1 := by
      nlinarith [mul_nonneg hcb_nn hv0]
    have hgron : (M + 1) * (1 + 3 * parisiCovBound V * v) - 1 ≤
        (M + 1) * Real.exp (3 * parisiCovBound V * v) - 1 := by gcongr
    exact htri.trans (halg.trans hgron)
  exact ⟨hcd3, hg1_bd, hg2_nn, hg2_ub, hg3_bd⟩

lemma hasParisiBounds_parisiDyadicBackward {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (ζ : ParisiMeasure) (n m : ℕ) (hm : m ≤ 2 ^ n) :
    HasParisiBounds
      (3 * Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1) *
        (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))) - 1)
      (parisiDyadicBackward β ζ n m) := by
  induction m with
  | zero =>
    have hq1 : (((2 ^ n - 0 : ℕ) : ℝ) / (2 : ℝ) ^ n) = 1 := by simp
    simp only [hq1, sub_self, mul_zero, Real.exp_zero, mul_one, parisiDyadicBackward_zero]
    norm_num; exact hasParisiBounds_parisiTerminal
  | succ m ih =>
    have hlt : m < 2 ^ n := Nat.lt_of_succ_le hm
    have ih' := ih hlt.le
    set r : ℕ := 2 ^ n - 1 - m
    have hrSucc : r + 1 = 2 ^ n - m := by omega
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    have hqR0 : 0 ≤ qR := by positivity
    have hqLe : qR ≤ qNext := by dsimp only [qR, qNext]; gcongr; exact_mod_cast Nat.le_succ r
    have hqNext1 : qNext ≤ 1 := by
      dsimp only [qNext]; rw [div_le_one (by positivity)]; exact_mod_cast (by omega : r + 1 ≤ 2 ^ n)
    have hv0 : 0 ≤ v := sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨hqR0, hqLe.trans hqNext1⟩
      ⟨hqR0.trans hqLe, hqNext1⟩ hqLe)
    have hvV : v ≤ pSpinCovDeriv β 1 := by
      have hle := monotoneOn_pSpinCovDeriv hβ ⟨hqR0.trans hqLe, hqNext1⟩ ⟨zero_le_one, le_rfl⟩
        hqNext1
      linarith [pSpinCovDeriv_nonneg hqR0 (β := β)]
    have hM0 : 0 ≤ 3 * Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1) *
        (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))) - 1 := by
      have hdiff0 : 0 ≤ pSpinCovDeriv β 1 -
          pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
        refine sub_nonneg.mpr (monotoneOn_pSpinCovDeriv hβ ⟨by positivity, ?_⟩
          ⟨zero_le_one, le_rfl⟩ ?_)
        · rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) m
        · rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le (2 ^ n) m
      have h1 : 1 ≤ Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1) *
          (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))) :=
        Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) (parisiCovBound_nonneg _)) hdiff0)
      linarith
    have hstep := hasParisiBounds_parisiStepOp (parisiCDF_nonnegGen ζ qR) (parisiCDF_le_oneGen ζ qR)
      hv0 hvV hM0 ih'
    have h_eq_M : (3 * Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1) *
          (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n))) - 1 + 1) *
          Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1) * v) - 1 =
        3 * Real.exp (3 * parisiCovBound (pSpinCovDeriv β 1) *
          (pSpinCovDeriv β 1 - pSpinCovDeriv β (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n))) -
          1 := by
      have hqR_eq : (((2 ^ n - (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) = qR := by
        dsimp only [qR]; rw [show 2 ^ n - (m + 1) = r by omega]
      have hqNext_eq : (((2 ^ n - m : ℕ) : ℝ) / (2 : ℝ) ^ n) = qNext := by
        dsimp only [qNext]; rw [hrSucc]
      rw [hqR_eq, hqNext_eq, sub_add_cancel, mul_assoc, ← Real.exp_add]
      congr 2; dsimp only [v]; ring_nf
    rw [h_eq_M] at hstep
    have heq_back : parisiDyadicBackward β ζ n (m + 1) =
        parisiStepOp (parisiCDF ζ qR) v (parisiDyadicBackward β ζ n m) := by
      change (if m < 2 ^ n then _ else _) = _; split_ifs; rfl
    exact heq_back ▸ hstep

end ParisiStepDerivatives

end ProbabilityTheory
