module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpTiltedEnergy
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Whole-Space Resolvent and Bochner $L^2$ Resolvent for Jump Semigroups

This file defines the whole-space resolvent `ProbabilityTheory.kernelResolvent` for bounded-rate
symmetric jump kernels and the Bochner $L^2(D)$ resolvent `ProbabilityTheory.subMarkovResolventLp`
for the killed sub-Markov semigroup, establishing:

1. Measurability, $L^\infty$ and $L^1$ bounds (`ProbabilityTheory.kernelResolvent_props`), exact
   resolvent equation (`ProbabilityTheory.kernelResolvent_eq`), and exact quadratic variational
   identity on $L^2(\mathbb{R}^d)$ (`ProbabilityTheory.kernelResolvent_variational_eq`).
2. Lower-truncated and band-limited jump kernels (`truncJumpKernel`, `bandJumpKernel`) as
   bounded-rate symmetric kernels (`exists_isBoundedSymmetricKernel_truncJumpKernel`).
3. Strong continuity of `subMarkovOpLp`, Bochner $L^2(D)$ resolvent `subMarkovResolventLp`,
   inner-product evaluation (`inner_subMarkovResolventLp`), and the exact $h \downarrow 0$
   Dirichlet quotient limit (`tendsto_quotient_subMarkovResolventLp`).
-/

open MeasureTheory Filter Topology Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators

@[expose] public section

namespace ProbabilityTheory

/-! ### 1. Whole-Space Resolvent and Exact Quadratic Variational Minimization -/

section ResolventVariational

variable {d : ℕ}

/-- Whole-space resolvent $R_\lambda f(x) = \int_0^\infty e^{-\lambda t} P_t f(x)\,dt$ for a
bounded-rate symmetric jump kernel. -/
noncomputable def kernelResolvent
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (Λ lam : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x


@[simp] lemma kernelResolvent_zero
    (K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (Λ lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    kernelResolvent K Λ lam 0 x = 0 := by
  dsimp only [kernelResolvent]
  have hzero : ∀ t, kernelSemigroup K Λ t 0 x = 0 := fun t ↦ by
    rw [kernelSemigroup_def]
    have hiter : ∀ n, (kernelStepOp K Λ)^[n] 0 x = 0 := fun n ↦ by
      have h0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) = fun y ↦ (0 : ℝ) * (0 : ℝ) := by ext; simp
      rw [h0]
      simpa only [zero_mul] using kernelStepOp_iter_const_mul (K := K) (Λ := Λ) 0 (fun _ ↦ 0) n x
    simp [hiter]
  simp [hzero]

lemma measurable_uncurry_kernelSemigroup
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ kernelSemigroup K Λ p.2 f p.1) := by
  simp_rw [kernelSemigroup_def]
  refine ((measurable_const.mul measurable_snd).neg.exp).mul (Measurable.tsum fun n ↦ ?_)
  exact (((measurable_const.mul measurable_snd).pow_const n).div_const _).mul
    ((measurable_kernelStepOp_iter hK hf_meas n).comp measurable_fst)

lemma kernelResolvent_props
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ lam M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (hf_int : Integrable f volume) :
    Measurable (kernelResolvent K Λ lam f) ∧
      (∀ x, |kernelResolvent K Λ lam f x| ≤ M / lam) ∧
      Integrable (kernelResolvent K Λ lam f) volume ∧
      ∫ x, |kernelResolvent K Λ lam f x| ≤ lam⁻¹ * ∫ x, |f x| := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Ioi 0) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0
    exact h.congr_fun (fun t _ ↦ by ring_nf) measurableSet_Ioi
  have hexp_val : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) = lam⁻¹ := by
    have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; congr 1; ring
    rw [h1, integral_exp_mul_Ioi (a := -lam) (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]; ring
  have hmeas_joint : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.exp (-(lam * p.2)) * kernelSemigroup K Λ p.2 f p.1) :=
    ((measurable_const.mul measurable_snd).neg.exp).mul
      (measurable_uncurry_kernelSemigroup hK hf_meas)
  have hmeas : Measurable (kernelResolvent K Λ lam f) :=
    hmeas_joint.stronglyMeasurable.integral_prod_right'.measurable
  have hbdd : ∀ x, |kernelResolvent K Λ lam f x| ≤ M / lam := fun x ↦ by
    have hslice : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x)
        (Ioi 0) volume :=
      (hexp_int.mul_const M).mono'
        (hmeas_joint.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            (abs_kernelSemigroup_le hK hf_meas hf_bdd (le_of_lt ht) x) (Real.exp_pos _).le)
    calc |kernelResolvent K Λ lam f x|
        ≤ ∫ t in Ioi (0 : ℝ), |Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * M := by
          refine setIntegral_mono_on hslice.abs (hexp_int.mul_const M) measurableSet_Ioi
            fun t ht ↦ ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left
            (abs_kernelSemigroup_le hK hf_meas hf_bdd (le_of_lt ht) x) (Real.exp_pos _).le
      _ = (∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t))) * M := integral_mul_const _ _
      _ = M / lam := by rw [hexp_val, div_eq_inv_mul]
  have hprod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(lam * p.1)) * kernelSemigroup K Λ p.1 f p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-(lam * p.1)) * kernelSemigroup K Λ p.1 f p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      (hmeas_joint.comp (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        (integrable_kernelSemigroup_and_le hK hf_meas hf_bdd hf_int
          (le_of_lt ht)).1.const_mul (Real.exp (-(lam * t))), ?_⟩
    refine (hexp_int.mul_const (∫ x, |f x|)).mono' hm.norm.integral_prod_right'
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h1 : (fun x ↦ ‖Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x‖) =
        fun x ↦ Real.exp (-(lam * t)) * |kernelSemigroup K Λ t f x| := by
      ext x; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [h1, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (integrable_kernelSemigroup_and_le hK hf_meas hf_bdd hf_int (le_of_lt ht)).2
      (Real.exp_pos _).le
  have hint : Integrable (kernelResolvent K Λ lam f) volume := hprod.integral_prod_right
  have hint_le : ∫ x, |kernelResolvent K Λ lam f x| ≤ lam⁻¹ * ∫ x, |f x| := by
    calc ∫ x, |kernelResolvent K Λ lam f x|
        ≤ ∫ x, ∫ t in Ioi (0 : ℝ), |Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x| := by
          refine integral_mono hint.abs hprod.norm.integral_prod_right fun x ↦ ?_
          exact abs_integral_le_integral_abs
      _ = ∫ t in Ioi (0 : ℝ), ∫ x, |Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x| :=
          (integral_integral_swap hprod.norm).symm
      _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * ∫ x, |f x| := by
          refine setIntegral_mono_on hprod.norm.integral_prod_left
            (hexp_int.mul_const _) measurableSet_Ioi fun t ht ↦ ?_
          have h1 : (fun x ↦ |Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x|) =
              fun x ↦ Real.exp (-(lam * t)) * |kernelSemigroup K Λ t f x| := by
            ext x; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          rw [h1, integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (integrable_kernelSemigroup_and_le hK hf_meas hf_bdd hf_int (le_of_lt ht)).2
            (Real.exp_pos _).le
      _ = lam⁻¹ * ∫ x, |f x| := by rw [integral_mul_const, hexp_val]
  exact ⟨hmeas, hbdd, hint, hint_le⟩

/-- Exact resolvent equation $\lambda R_\lambda f(x) - L(R_\lambda f)(x) = f(x)$. -/
theorem kernelResolvent_eq
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ lam M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) (hlam : 0 < lam) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    lam * kernelResolvent K Λ lam f x - kernelGenOp K (kernelResolvent K Λ lam f) x = f x := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Ioi 0) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0
    exact h.congr_fun (fun t _ ↦ by ring_nf) measurableSet_Ioi
  have hmeas_joint := measurable_uncurry_kernelSemigroup hK hf_meas
  have hprod_K : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      K x p.1 * (Real.exp (-(lam * p.2)) * kernelSemigroup K Λ p.2 f p.1))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        K x p.1 * (Real.exp (-(lam * p.2)) * kernelSemigroup K Λ p.2 f p.1))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (((hK.measurable.comp (measurable_const.prodMk measurable_fst))).mul
        (((measurable_const.mul measurable_snd).neg.exp).mul hmeas_joint)).aestronglyMeasurable
    rw [integrable_prod_iff hm]
    have hslice_meas : ∀ y, Measurable (fun t : ℝ ↦
        K x y * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f y)) := fun y ↦
      measurable_const.mul (((measurable_const.mul measurable_id).neg.exp).mul
        (hmeas_joint.comp (measurable_const.prodMk measurable_id)))
    refine ⟨ae_of_all _ fun y ↦ (hexp_int.mul_const (K x y * M)).mono'
      (hslice_meas y).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg x y),
          abs_of_pos (Real.exp_pos _)]
        have h1 := abs_kernelSemigroup_le hK hf_meas hf_bdd (le_of_lt ht) y
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(lam * t))).le
        exact (mul_le_mul_of_nonneg_left h2 (hK.nonneg x y)).trans_eq (by ring)), ?_⟩
    refine ((hK.integrable x).mul_const (M * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)))).mono'
      hm.norm.integral_prod_right' (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hslice_n : IntegrableOn (fun t ↦
        ‖K x y * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f y)‖) (Ioi 0) volume :=
      (hexp_int.mul_const (K x y * M)).mono'
        (hslice_meas y).norm.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
          rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg x y),
            abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (abs_kernelSemigroup_le hK hf_meas hf_bdd (le_of_lt ht) y)
              (Real.exp_pos (-(lam * t))).le)
            (hK.nonneg x y)).trans_eq (by ring))
    calc ∫ t in Ioi (0 : ℝ), ‖K x y * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f y)‖
        ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * (K x y * M) := by
          refine setIntegral_mono_on hslice_n (hexp_int.mul_const _) measurableSet_Ioi
            fun t ht ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg x y),
            abs_of_pos (Real.exp_pos _)]
          exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (abs_kernelSemigroup_le hK hf_meas hf_bdd (le_of_lt ht) y) (Real.exp_pos _).le)
            (hK.nonneg x y)).trans_eq (by ring)
      _ = K x y * (M * ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t))) := by
          rw [integral_mul_const]; ring
  have hswap : ∫ y, K x y * kernelResolvent K Λ lam f y =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * ∫ y, K x y * kernelSemigroup K Λ t f y := by
    have h1 : ∀ y, K x y * kernelResolvent K Λ lam f y =
        ∫ t in Ioi (0 : ℝ), K x y * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f y) :=
      fun y ↦ (integral_const_mul _ _).symm
    simp_rw [h1]
    rw [integral_integral_swap hprod_K]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have h2 : (fun y ↦ K x y * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f y)) =
        fun y ↦ Real.exp (-(lam * t)) * (K x y * kernelSemigroup K Λ t f y) := by ext y; ring
    rw [h2, integral_const_mul]
  have hP_int : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x)
      (Ioi 0) volume :=
    (hexp_int.mul_const M).mono'
      (((measurable_const.mul measurable_id).neg.exp).mul
        (hmeas_joint.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (abs_kernelSemigroup_le hK hf_meas hf_bdd (le_of_lt ht) x) (Real.exp_pos _).le)
  have ha : IntegrableOn (fun t ↦ Real.exp (-(lam * t)) * ∫ y, K x y * kernelSemigroup K Λ t f y)
      (Ioi 0) volume := by
    have h := hprod_K.integral_prod_right
    refine h.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only
    have h2 : (fun y ↦ K x y * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f y)) =
        fun y ↦ Real.exp (-(lam * t)) * (K x y * kernelSemigroup K Λ t f y) := by ext y; ring
    rw [h2, integral_const_mul]
  have hL_int : IntegrableOn
      (fun t ↦ Real.exp (-(lam * t)) * kernelGenOp K (kernelSemigroup K Λ t f) x)
      (Ioi 0) volume := by
    have h1 : (fun t ↦ Real.exp (-(lam * t)) * kernelGenOp K (kernelSemigroup K Λ t f) x) =
        fun t ↦ (Real.exp (-(lam * t)) * ∫ y, K x y * kernelSemigroup K Λ t f y) -
          kernelRate K x * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x) := by
      ext t; rw [kernelGenOp_def]; ring
    rw [h1]
    exact ha.sub (hP_int.const_mul (kernelRate K x))
  have hL_eq : kernelGenOp K (kernelResolvent K Λ lam f) x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) * kernelGenOp K (kernelSemigroup K Λ t f) x := by
    rw [kernelGenOp_def, hswap]
    have h1 : (fun t ↦ Real.exp (-(lam * t)) * kernelGenOp K (kernelSemigroup K Λ t f) x) =
        fun t ↦ (Real.exp (-(lam * t)) * ∫ y, K x y * kernelSemigroup K Λ t f y) -
          kernelRate K x * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x) := by
      ext t; rw [kernelGenOp_def]; ring
    rw [h1, integral_sub ha (hP_int.const_mul (kernelRate K x)), integral_const_mul]
    rfl
  rw [hL_eq]
  dsimp only [kernelResolvent]
  rw [← integral_const_mul, ← integral_sub (hP_int.const_mul lam) hL_int]
  let Φ : ℝ → ℝ := fun t ↦ -Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x
  have hΦ_deriv_all : ∀ t : ℝ, HasDerivAt Φ
      (lam * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x) -
        Real.exp (-(lam * t)) * kernelGenOp K (kernelSemigroup K Λ t f) x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ -Real.exp (-(lam * s))) (lam * Real.exp (-(lam * t))) t := by
      have ha' : HasDerivAt (fun s ↦ -(lam * s)) (-lam) t :=
        ((hasDerivAt_id' t).const_mul (-lam)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)
      have hb : HasDerivAt (fun s ↦ -Real.exp (-(lam * s)))
          (-(Real.exp (-(lam * t)) * -lam)) t :=
        (ha'.exp.neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact hb.congr_deriv (by ring)
    have h2 := hasDerivAt_kernelSemigroup hK hf_meas hf_bdd t x
    refine (h1.mul h2).congr_deriv ?_; ring
  have hΦ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Φ
      (lam * (Real.exp (-(lam * t)) * kernelSemigroup K Λ t f x) -
        Real.exp (-(lam * t)) * kernelGenOp K (kernelSemigroup K Λ t f) x) t :=
    fun t _ ↦ hΦ_deriv_all t
  have hΦ_cont : ContinuousWithinAt Φ (Ici 0) 0 := (hΦ_deriv_all 0).continuousAt.continuousWithinAt
  have hΦ_top : Tendsto Φ atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ Real.exp (-(lam * t)) * M) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp only [Φ]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_kernelSemigroup_le hK hf_meas hf_bdd ht x)
        (Real.exp_pos _).le
    · have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-(lam * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hlam))
      simpa only [zero_mul] using hexp_lim.mul_const M
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hΦ_cont hΦ_deriv
    ((hP_int.const_mul lam).sub hL_int) hΦ_top
  rw [hftc]
  dsimp only [Φ]
  simp only [mul_zero, neg_zero, Real.exp_zero, kernelSemigroup_zero]; ring

/-- Exact quadratic variational identity for $u = R_\lambda f$ against any
$w \in L^2(\mathbb{R}^d)$:
$J_K(w) - J_K(u) = \lambda \|w - u\|_2^2 + \frac{1}{2} \mathcal{E}_K(w - u, w - u)$. -/
theorem kernelResolvent_variational_eq
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {Λ lam M : ℝ}
    (hK : IsBoundedSymmetricKernel K Λ) (hlam : 0 < lam) {f w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (hf_int : Integrable f volume)
    (hw_meas : Measurable w) (hw_l2 : MemLp w 2 volume) :
    let u := kernelResolvent K Λ lam f
    (lam * (∫ x, w x ^ 2) + (1 / 2 : ℝ) * (∫ x, ∫ y, (w x - w y) ^ 2 * K x y) -
        2 * ∫ x, f x * w x) -
      (lam * (∫ x, u x ^ 2) + (1 / 2 : ℝ) * (∫ x, ∫ y, (u x - u y) ^ 2 * K x y) -
        2 * ∫ x, f x * u x) =
      lam * (∫ x, (w x - u x) ^ 2) +
        (1 / 2 : ℝ) * ∫ x, ∫ y, ((w x - u x) - (w y - u y)) ^ 2 * K x y := by
  intro u
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0)
  obtain ⟨hu_meas, hu_bdd, hu_int, _⟩ := kernelResolvent_props hK hlam hf_meas hf_bdd hf_int
  have hu_meas' : Measurable u := hu_meas
  have hf_l2 : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).mpr <|
      (hf_int.norm.const_mul M).mono' (hf_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
          exact mul_le_mul_of_nonneg_right (hf_bdd x) (abs_nonneg _))
  have hu_l2 : MemLp u 2 volume :=
    (memLp_two_iff_integrable_sq hu_meas'.aestronglyMeasurable).mpr <|
      (hu_int.norm.const_mul (M / lam)).mono' (hu_meas'.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
          exact mul_le_mul_of_nonneg_right (hu_bdd x) (abs_nonneg _))
  have hsq_K : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable v → MemLp v 2 volume →
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v p.1 ^ 2 * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) := fun {v} hv_m hv_l2 ↦
    integrable_prod_mul_kernel hK (hv_m.pow_const 2)
      ((memLp_two_iff_integrable_sq hv_m.aestronglyMeasurable).mp hv_l2)
      (measurable_const (a := (1 : ℝ))) (M := 1) (fun _ ↦ by norm_num)
  have hbilin_prod : ∀ {v₁ v₂ : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable v₁ → MemLp v₁ 2 volume → Measurable v₂ → MemLp v₂ 2 volume →
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v₁ p.1 - v₁ p.2) * (v₂ p.1 - v₂ p.2) * K p.1 p.2) (volume.prod volume) :=
    fun {v₁ v₂} h1m h1l2 h2m h2l2 ↦ by
      have hp11 := hsq_K h1m h1l2
      have hp21 := hsq_K h2m h2l2
      have hp12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v₁ p.2 ^ 2 * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) :=
        ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hp11).congr
          (ae_of_all _ fun ⟨x, y⟩ ↦ by
            simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
      have hp22 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v₂ p.2 ^ 2 * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) :=
        ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hp21).congr
          (ae_of_all _ fun ⟨x, y⟩ ↦ by
            simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
      refine (((hp11.add hp12).add (hp21.add hp22)).const_mul 2).mono'
        ((((h1m.comp measurable_fst).sub (h1m.comp measurable_snd)).mul
          ((h2m.comp measurable_fst).sub (h2m.comp measurable_snd))).mul
          hK.measurable).aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg x y)]
      have h1 : |v₁ x - v₁ y| * |v₂ x - v₂ y| ≤
          2 * (v₁ x ^ 2 + v₁ y ^ 2 + (v₂ x ^ 2 + v₂ y ^ 2)) := by
        have ha : (|v₁ x - v₁ y|) ^ 2 = (v₁ x - v₁ y) ^ 2 := sq_abs _
        have hb : (|v₂ x - v₂ y|) ^ 2 = (v₂ x - v₂ y) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|v₁ x - v₁ y| - |v₂ x - v₂ y|),
          sq_nonneg (v₁ x + v₁ y), sq_nonneg (v₂ x + v₂ y)]
      exact (mul_le_mul_of_nonneg_right h1 (hK.nonneg x y)).trans_eq (by ring)
  have hcross_gen : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable v → MemLp v 2 volume →
      -(∫ x, v x * kernelGenOp K u x) =
        (1 / 2 : ℝ) * ∫ x, ∫ y, (v x - v y) * (u x - u y) * K x y := fun {v} hv_m hv_l2 ↦ by
    have hp_vu : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v p.1 * u p.1 * K p.1 p.2) (volume.prod volume) := by
      refine ((hsq_K hv_m hv_l2).add (hsq_K hu_meas' hu_l2)).mono'
        ((((hv_m.comp measurable_fst).mul (hu_meas'.comp measurable_fst)).mul
          hK.measurable)).aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg x y)]
      have h1 : |v x| * |u x| ≤ v x ^ 2 + u x ^ 2 := by
        nlinarith [sq_nonneg (|v x| - |u x|), sq_abs (v x), sq_abs (u x)]
      exact (mul_le_mul_of_nonneg_right h1 (hK.nonneg x y)).trans_eq (by ring)
    have hp_vuy : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v p.1 * u p.2 * K p.1 p.2) (volume.prod volume) := by
      have hp_u2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          u p.2 ^ 2 * (K p.1 p.2 * (1 : ℝ))) (volume.prod volume) :=
        ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding |>.mpr (hsq_K hu_meas' hu_l2)).congr
          (ae_of_all _ fun ⟨x, y⟩ ↦ by
            simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
      refine ((hsq_K hv_m hv_l2).add hp_u2).mono'
        ((((hv_m.comp measurable_fst).mul (hu_meas'.comp measurable_snd)).mul
          hK.measurable)).aestronglyMeasurable (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK.nonneg x y)]
      have h1 : |v x| * |u y| ≤ v x ^ 2 + u y ^ 2 := by
        nlinarith [sq_nonneg (|v x| - |u y|), sq_abs (v x), sq_abs (u y)]
      exact (mul_le_mul_of_nonneg_right h1 (hK.nonneg x y)).trans_eq (by ring)
    have hp_vyu : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v p.2 * u p.1 * K p.1 p.2) (volume.prod volume) :=
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hp_vuy).congr
        (ae_of_all _ fun ⟨x, y⟩ ↦ by
          simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
    have hp_vyuy : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v p.2 * u p.2 * K p.1 p.2) (volume.prod volume) :=
      ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hp_vu).congr
        (ae_of_all _ fun ⟨x, y⟩ ↦ by
          simp only [Function.comp_apply, Prod.swap_prod_mk, hK.symm x y])
    have hfull : ∫ x, ∫ y, (v x - v y) * (u x - u y) * K x y =
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.1 * u p.1 * K p.1 p.2 ∂(volume.prod volume)) -
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.1 * u p.2 * K p.1 p.2 ∂(volume.prod volume)) -
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.2 * u p.1 * K p.1 p.2 ∂(volume.prod volume)) +
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.2 * u p.2 * K p.1 p.2 ∂(volume.prod volume)) := by
      rw [← integral_prod _ (hbilin_prod hv_m hv_l2 hu_meas' hu_l2)]
      have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v p.1 - v p.2) * (u p.1 - u p.2) * K p.1 p.2) =
          fun p ↦ ((v p.1 * u p.1 * K p.1 p.2 - v p.1 * u p.2 * K p.1 p.2) -
            v p.2 * u p.1 * K p.1 p.2) + v p.2 * u p.2 * K p.1 p.2 := by
        ext ⟨x, y⟩; ring
      have hp12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v p.1 * u p.1 * K p.1 p.2 - v p.1 * u p.2 * K p.1 p.2) (volume.prod volume) :=
        hp_vu.sub hp_vuy
      have hp123 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (v p.1 * u p.1 * K p.1 p.2 - v p.1 * u p.2 * K p.1 p.2) -
            v p.2 * u p.1 * K p.1 p.2) (volume.prod volume) :=
        hp12.sub hp_vyu
      rw [hfun, integral_add hp123 hp_vyuy, integral_sub hp12 hp_vyu, integral_sub hp_vu hp_vuy]
    have e1 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.2 * u p.2 * K p.1 p.2 ∂(volume.prod volume) =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.1 * u p.1 * K p.1 p.2 ∂(volume.prod volume) := by
      rw [integral_prod _ hp_vyuy, integral_prod _ hp_vu,
        integral_integral_swap (f := fun x y ↦ v y * u y * K x y) hp_vyuy]
      refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp only; rw [hK.symm x y]
    have e2 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.2 * u p.1 * K p.1 p.2 ∂(volume.prod volume) =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.1 * u p.2 * K p.1 p.2 ∂(volume.prod volume) := by
      rw [integral_prod _ hp_vyu, integral_prod _ hp_vuy,
        integral_integral_swap (f := fun x y ↦ v y * u x * K x y) hp_vyu]
      refine integral_congr_ae (ae_of_all _ fun y ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_))
      dsimp only; rw [hK.symm x y]
    have e3 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.1 * u p.1 * K p.1 p.2 ∂(volume.prod volume) =
        ∫ x, v x * (kernelRate K x * u x) := by
      rw [integral_prod _ hp_vu]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [integral_const_mul, kernelRate_def]; ring
    have e4 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          v p.1 * u p.2 * K p.1 p.2 ∂(volume.prod volume) =
        ∫ x, v x * ∫ y, K x y * u y := by
      rw [integral_prod _ hp_vuy]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have h1 : (fun y ↦ v x * u y * K x y) = fun y ↦ v x * (K x y * u y) := by ext y; ring
      rw [h1, integral_const_mul]
    have ha_int : Integrable (fun x ↦ v x * ∫ y, K x y * u y) volume := by
      refine hp_vuy.integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      have h1 : (fun y ↦ v x * u y * K x y) = fun y ↦ v x * (K x y * u y) := by ext y; ring
      rw [h1, integral_const_mul]
    have hb_int : Integrable (fun x ↦ v x * (kernelRate K x * u x)) volume := by
      refine hp_vu.integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [integral_const_mul, kernelRate_def]; ring
    have hgen : ∫ x, v x * kernelGenOp K u x =
        (∫ x, v x * ∫ y, K x y * u y) - ∫ x, v x * (kernelRate K x * u x) := by
      have h1 : (fun x ↦ v x * kernelGenOp K u x) =
          fun x ↦ v x * (∫ y, K x y * u y) - v x * (kernelRate K x * u x) := by
        ext x; rw [kernelGenOp_def]; ring
      rw [h1, integral_sub ha_int hb_int]
    rw [hfull, e1, e2, e3, e4, hgen]; ring
  have hEL : ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable v → MemLp v 2 volume →
      ∫ x, f x * v x = lam * (∫ x, u x * v x) +
        (1 / 2 : ℝ) * ∫ x, ∫ y, (v x - v y) * (u x - u y) * K x y := fun {v} hv_m hv_l2 ↦ by
    have hf_eq : ∀ x, f x * v x = lam * (u x * v x) - v x * kernelGenOp K u x := fun x ↦ by
      have h1 := kernelResolvent_eq hK hlam hf_meas hf_bdd x
      change lam * u x - kernelGenOp K u x = f x at h1
      linarith [congrArg (· * v x) h1]
    have h1 : Integrable (fun x ↦ lam * (u x * v x)) volume :=
      (hu_l2.integrable_mul hv_l2).const_mul _
    have h2 : Integrable (fun x ↦ v x * kernelGenOp K u x) volume := by
      have hLu_l2 : MemLp (kernelGenOp K u) 2 volume := by
        refine (memLp_two_iff_integrable_sq
          (measurable_kernelGenOp hK hu_meas').aestronglyMeasurable).mpr ?_
        refine ((integrable_kernelGenOp_and_le hK hu_meas' hu_bdd hu_int).1.norm.const_mul
            (2 * Λ * (M / lam))).mono'
          ((measurable_kernelGenOp hK hu_meas').pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq]
            exact mul_le_mul_of_nonneg_right
              (abs_kernelGenOp_le hK hu_meas' hu_bdd x) (abs_nonneg _))
      exact hv_l2.integrable_mul hLu_l2
    simp_rw [hf_eq]
    rw [integral_sub h1 h2, integral_const_mul]
    linarith [hcross_gen hv_m hv_l2]
  have hEL_w := hEL hw_meas hw_l2
  have hEL_u := hEL hu_meas' hu_l2
  have hL2_exp : ∫ x, (w x - u x) ^ 2 =
      (∫ x, w x ^ 2) - 2 * (∫ x, u x * w x) + ∫ x, u x ^ 2 := by
    have hw2 := (memLp_two_iff_integrable_sq hw_meas.aestronglyMeasurable).mp hw_l2
    have hu2 := (memLp_two_iff_integrable_sq hu_meas'.aestronglyMeasurable).mp hu_l2
    have huw : Integrable (fun x ↦ u x * w x) volume := hu_l2.integrable_mul hw_l2
    have h12 : Integrable (fun x ↦ w x ^ 2 - 2 * (u x * w x)) volume :=
      hw2.sub (huw.const_mul 2)
    have hfun : (fun x ↦ (w x - u x) ^ 2) = fun x ↦ (w x ^ 2 - 2 * (u x * w x)) + u x ^ 2 := by
      ext x; ring
    rw [hfun, integral_add h12 hu2, integral_sub hw2 (huw.const_mul 2), integral_const_mul]
  have hE_exp : ∫ x, ∫ y, ((w x - u x) - (w y - u y)) ^ 2 * K x y =
      (∫ x, ∫ y, (w x - w y) ^ 2 * K x y) -
        2 * (∫ x, ∫ y, (w x - w y) * (u x - u y) * K x y) +
        ∫ x, ∫ y, (u x - u y) ^ 2 * K x y := by
    have hww : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w p.1 - w p.2) ^ 2 * K p.1 p.2) (volume.prod volume) :=
      (hbilin_prod hw_meas hw_l2 hw_meas hw_l2).congr (ae_of_all _ fun ⟨x, y⟩ ↦ by ring)
    have hwu := hbilin_prod hw_meas hw_l2 hu_meas' hu_l2
    have huu : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u p.1 - u p.2) ^ 2 * K p.1 p.2) (volume.prod volume) :=
      (hbilin_prod hu_meas' hu_l2 hu_meas' hu_l2).congr (ae_of_all _ fun ⟨x, y⟩ ↦ by ring)
    have hdiff : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((w p.1 - u p.1) - (w p.2 - u p.2)) ^ 2 * K p.1 p.2) (volume.prod volume) :=
      (hbilin_prod (hw_meas.sub hu_meas') (hw_l2.sub hu_l2)
        (hw_meas.sub hu_meas') (hw_l2.sub hu_l2)).congr (ae_of_all _ fun ⟨x, y⟩ ↦ by
          dsimp only [Pi.sub_apply]; ring)
    have h12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w p.1 - w p.2) ^ 2 * K p.1 p.2 -
          2 * ((w p.1 - w p.2) * (u p.1 - u p.2) * K p.1 p.2)) (volume.prod volume) :=
      hww.sub (hwu.const_mul 2)
    rw [← integral_prod _ hdiff, ← integral_prod _ hww, ← integral_prod _ hwu,
      ← integral_prod _ huu]
    have hfun : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((w p.1 - u p.1) - (w p.2 - u p.2)) ^ 2 * K p.1 p.2) =
        fun p ↦ ((w p.1 - w p.2) ^ 2 * K p.1 p.2 -
          2 * ((w p.1 - w p.2) * (u p.1 - u p.2) * K p.1 p.2)) +
          (u p.1 - u p.2) ^ 2 * K p.1 p.2 := by ext ⟨x, y⟩; ring
    rw [hfun, integral_add h12 huu, integral_sub hww (hwu.const_mul 2), integral_const_mul]
  have hEL_u' : ∫ x, f x * u x = lam * (∫ x, u x ^ 2) +
      (1 / 2 : ℝ) * ∫ x, ∫ y, (u x - u y) ^ 2 * K x y := by
    refine hEL_u.trans ?_
    congr 1
    · congr 1; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    · congr 1
      exact integral_congr_ae (ae_of_all _ fun x ↦
        integral_congr_ae (ae_of_all _ fun y ↦ by ring))
  rw [hL2_exp, hE_exp, hEL_w, hEL_u']; ring

end ResolventVariational

/-! ### 2. Truncated and Band-Limited Jump Kernels -/

section TruncatedJumpKernels

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lower-truncated jump kernel
$K_\varepsilon(x, y) = J(x, y)\,\mathbf{1}_{\{\|x - y\| > \varepsilon\}}$. -/
noncomputable def truncJumpKernel (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ε < ‖x - y‖ then stableLikeJumpKernel β α ψ κ x y else 0

/-- Band-limited jump kernel
$K_{\varepsilon, R}(x, y) = J(x, y)\,\mathbf{1}_{\{\varepsilon < \|x - y\| \le R\}}$. -/
noncomputable def bandJumpKernel (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε R : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ε < ‖x - y‖ ∧ ‖x - y‖ ≤ R then stableLikeJumpKernel β α ψ κ x y else 0

lemma truncJumpKernel_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    truncJumpKernel β α ψ κ ε x y =
      if ε < ‖x - y‖ then stableLikeJumpKernel β α ψ κ x y else 0 := rfl

lemma bandJumpKernel_def (β : ℝ≥0∞) (α : ℝ) (ψ : ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε R : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    bandJumpKernel β α ψ κ ε R x y =
      if ε < ‖x - y‖ ∧ ‖x - y‖ ≤ R then stableLikeJumpKernel β α ψ κ x y else 0 := rfl

lemma truncJumpKernel_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ) (ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ truncJumpKernel β α ψ κ ε x y := by
  rw [truncJumpKernel_def]
  split_ifs
  · exact stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff x y
  · exact le_rfl

lemma bandJumpKernel_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ) (ε R : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ bandJumpKernel β α ψ κ ε R x y := by
  rw [bandJumpKernel_def]
  split_ifs
  · exact stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff x y
  · exact le_rfl

lemma bandJumpKernel_le_truncJumpKernel (hadm : IsAdmissibleJumpKernel β α ψ κ) (ε R : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    bandJumpKernel β α ψ κ ε R x y ≤ truncJumpKernel β α ψ κ ε x y := by
  rw [bandJumpKernel_def, truncJumpKernel_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff x y
  · exact le_rfl

lemma truncJumpKernel_le_jumpKernel (hadm : IsAdmissibleJumpKernel β α ψ κ) (ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    truncJumpKernel β α ψ κ ε x y ≤ stableLikeJumpKernel β α ψ κ x y := by
  rw [truncJumpKernel_def]
  split_ifs
  · exact le_rfl
  · exact stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff x y

lemma truncJumpKernel_anti (hadm : IsAdmissibleJumpKernel β α ψ κ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (x y : EuclideanSpace ℝ (Fin d)) :
    truncJumpKernel β α ψ κ ε₂ x y ≤ truncJumpKernel β α ψ κ ε₁ x y := by
  rw [truncJumpKernel_def, truncJumpKernel_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt hε h1) h2
  · exact stableLikeJumpKernel_nonneg hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff x y
  · exact le_rfl

lemma truncJumpKernel_sub_bandJumpKernel_eq {ε R : ℝ} (hεR : ε ≤ R)
    (x y : EuclideanSpace ℝ (Fin d)) :
    truncJumpKernel β α ψ κ ε x y - bandJumpKernel β α ψ κ ε R x y =
      truncJumpKernel β α ψ κ R x y := by
  rw [truncJumpKernel_def, bandJumpKernel_def, truncJumpKernel_def]
  by_cases h1 : R < ‖x - y‖
  · have h2 : ε < ‖x - y‖ := lt_of_le_of_lt hεR h1
    simp [h1, h2, not_le.mpr h1]
  · have hle : ‖x - y‖ ≤ R := not_lt.mp h1
    by_cases h2 : ε < ‖x - y‖
    · simp [h1, h2, hle]
    · simp [h1, h2]

/-- Both `truncJumpKernel` and `bandJumpKernel` are bounded-rate symmetric jump kernels with uniform
rate bound $C_J / \Phi_{\beta, \alpha}(\varepsilon)$ from `exists_jumpKernel_tail_le`. -/
theorem exists_isBoundedSymmetricKernel_truncJumpKernel (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_J > 0,
      (∀ ε > 0, IsBoundedSymmetricKernel (truncJumpKernel β α ψ κ ε)
        (C_J / stableLikeScale β α ε)) ∧
      (∀ ε > 0, ∀ R > 0, IsBoundedSymmetricKernel (bandJumpKernel β α ψ κ ε R)
        (C_J / stableLikeScale β α ε)) := by
  obtain ⟨C_J, hC_J, htail⟩ := exists_jumpKernel_tail_le hadm
  have hJ_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      stableLikeJumpKernel β α ψ κ p.1 p.2) :=
    measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff
  have hnorm_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1 - p.2‖) := (measurable_fst.sub measurable_snd).norm
  have htrunc : ∀ ε > 0, IsBoundedSymmetricKernel (truncJumpKernel β α ψ κ ε)
      (C_J / stableLikeScale β α ε) := fun ε hε ↦ by
    have hΦ_pos : 0 < stableLikeScale β α ε := stableLikeScale_pos β α hε
    refine ⟨div_pos hC_J hΦ_pos, ?_, fun x y ↦ truncJumpKernel_nonneg hadm ε x y, ?_, ?_, ?_⟩
    · exact hJ_meas.ite (measurableSet_lt measurable_const hnorm_meas) measurable_const
    · intro x y
      rw [truncJumpKernel_def, truncJumpKernel_def, norm_sub_rev,
        stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm]
    · intro x
      have hset : (fun y ↦ truncJumpKernel β α ψ κ ε x y) =
          (Metric.closedBall x ε)ᶜ.indicator (fun y ↦ stableLikeJumpKernel β α ψ κ x y) := by
        ext y
        simp only [truncJumpKernel_def, Set.indicator, Set.mem_compl_iff, Metric.mem_closedBall,
          dist_eq_norm, norm_sub_rev, not_le]
      change Integrable (fun y ↦ truncJumpKernel β α ψ κ ε x y) volume
      rw [hset, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl]
      exact (htail ε hε x).1
    · intro x
      have hset : (fun y ↦ truncJumpKernel β α ψ κ ε x y) =
          (Metric.closedBall x ε)ᶜ.indicator (fun y ↦ stableLikeJumpKernel β α ψ κ x y) := by
        ext y
        simp only [truncJumpKernel_def, Set.indicator, Set.mem_compl_iff, Metric.mem_closedBall,
          dist_eq_norm, norm_sub_rev, not_le]
      rw [hset, integral_indicator Metric.isClosed_closedBall.measurableSet.compl]
      exact (htail ε hε x).2
  refine ⟨C_J, hC_J, htrunc, fun ε hε R _ ↦ ?_⟩
  have hKε := htrunc ε hε
  have hband_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      bandJumpKernel β α ψ κ ε R p.1 p.2) :=
    hJ_meas.ite
      ((measurableSet_lt measurable_const hnorm_meas).inter
        (measurableSet_le hnorm_meas measurable_const))
      measurable_const
  have hband_int : ∀ x, Integrable (bandJumpKernel β α ψ κ ε R x) volume := fun x ↦
    (hKε.integrable x).mono'
      (hband_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        change ‖bandJumpKernel β α ψ κ ε R x y‖ ≤ truncJumpKernel β α ψ κ ε x y
        rw [Real.norm_of_nonneg (bandJumpKernel_nonneg hadm ε R x y)]
        exact bandJumpKernel_le_truncJumpKernel hadm ε R x y)
  refine ⟨hKε.rate_pos, hband_meas, fun x y ↦ bandJumpKernel_nonneg hadm ε R x y, ?_, hband_int,
    fun x ↦ (integral_mono (hband_int x) (hKε.integrable x) fun y ↦
      bandJumpKernel_le_truncJumpKernel hadm ε R x y).trans (hKε.integral_le x)⟩
  intro x y
  rw [bandJumpKernel_def, bandJumpKernel_def, norm_sub_rev,
    stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm]

end TruncatedJumpKernels

/-! ### 3. Bochner $L^2$ Resolvent and Quotient Limit for `subMarkovOp` -/

section SubMarkovResolvent

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- The killed semigroup $P_t^D f$ viewed as an element of $L^2(D)$. -/
noncomputable def subMarkovOpLp
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (t : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    EuclideanSpace ℝ (Fin d) →₂[volume.restrict D] ℝ :=
  (memLp_two_subMarkovOp_and_le (hsys.killedFamily.isSymmetricSubMarkovDensity hD) t hf).1.toLp
    (subMarkovOp D (pD D) t f volume)

lemma norm_sq_eq_integral_L2 {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (u : EuclideanSpace ℝ (Fin d) →₂[μ] ℝ) :
    ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.inner_apply, sq]

lemma inner_eq_integral_L2 {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (u v : EuclideanSpace ℝ (Fin d) →₂[μ] ℝ) :
    inner ℝ u v = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.inner_apply]

lemma norm_subMarkovOpLp_le
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (t : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    ‖subMarkovOpLp hsys hD t hf‖ ≤ ‖hf.toLp f‖ := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hsq : ‖subMarkovOpLp hsys hD t hf‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 := by
    rw [norm_sq_eq_integral_L2, norm_sq_eq_integral_L2]
    have h1 : ∫ x in D, (subMarkovOpLp hsys hD t hf : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 =
        ∫ x in D, subMarkovOp D (pD D) t f volume x ^ 2 := by
      dsimp only [subMarkovOpLp]
      exact integral_congr_ae ((MemLp.coeFn_toLp _).mono fun x hx ↦ by dsimp only; rw [hx])
    have h2 : ∫ x in D, (hf.toLp f : EuclideanSpace ℝ (Fin d) → ℝ) x ^ 2 =
        ∫ x in D, f x ^ 2 :=
      integral_congr_ae ((hf.coeFn_toLp).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [h1, h2]
    exact (memLp_two_subMarkovOp_and_le hpD t hf).2
  nlinarith [norm_nonneg (subMarkovOpLp hsys hD t hf), norm_nonneg (hf.toLp f)]

lemma continuousOn_subMarkovOpLp
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    ContinuousOn (fun t : ℝ ↦ subMarkovOpLp hsys hD t hf) (Ici 0) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      ‖subMarkovOpLp hsys hD b hf - subMarkovOpLp hsys hD a hf‖ ^ 2 ≤
        ∫ x in D, (subMarkovOp D (pD D) (b - a) f volume x - f x) ^ 2 := fun {a b} ha hab ↦ by
    rw [norm_sq_eq_integral_L2]
    have hcoe : ⇑(subMarkovOpLp hsys hD b hf - subMarkovOpLp hsys hD a hf) =ᵐ[volume.restrict D]
        fun x ↦ subMarkovOp D (pD D) b f volume x - subMarkovOp D (pD D) a f volume x := by
      have hb : ⇑(subMarkovOpLp hsys hD b hf) =ᵐ[volume.restrict D]
          subMarkovOp D (pD D) b f volume :=
        MemLp.coeFn_toLp (memLp_two_subMarkovOp_and_le hpD b hf).1
      have ha' : ⇑(subMarkovOpLp hsys hD a hf) =ᵐ[volume.restrict D]
          subMarkovOp D (pD D) a f volume :=
        MemLp.coeFn_toLp (memLp_two_subMarkovOp_and_le hpD a hf).1
      filter_upwards [Lp.coeFn_sub (subMarkovOpLp hsys hD b hf) (subMarkovOpLp hsys hD a hf),
        hb, ha'] with x hsub hbx hax
      rw [hsub, Pi.sub_apply, hbx, hax]
    have hsq_eq : ∫ x in D, ⇑(subMarkovOpLp hsys hD b hf - subMarkovOpLp hsys hD a hf) x ^ 2 =
        ∫ x in D, (subMarkovOp D (pD D) b f volume x - subMarkovOp D (pD D) a f volume x) ^ 2 :=
      integral_congr_ae (hcoe.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hsq_eq]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [sub_zero]
      refine le_of_eq (setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_)
      rw [subMarkovOp_zero, Set.indicator_of_mem hx]
    · rcases eq_or_lt_of_le hab with rfl | hab_lt
      · simp only [sub_self, zero_pow two_ne_zero, integral_zero]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      · have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
        have hsemi := subMarkovOp_add_time hpD ha_pos hba_pos hf
        have hba_eq : a + (b - a) = b := by ring
        rw [hba_eq] at hsemi
        have hPt_l2 := (memLp_two_subMarkovOp_and_le hpD (b - a) hf).1
        have hdiff_ae : (fun x ↦ subMarkovOp D (pD D) b f volume x -
            subMarkovOp D (pD D) a f volume x) =ᵐ[volume.restrict D]
            subMarkovOp D (pD D) a
              (fun y ↦ subMarkovOp D (pD D) (b - a) f volume y - f y) volume := by
          filter_upwards [ae_restrict_mem hD.measurableSet] with x _
          have hsub := subMarkovOp_sub (D := D) (p := pD D) (μ := volume) a x
            (fun _ ↦ hpD.integrableOn_mul_of_memLp_two ha_pos x hPt_l2)
            (fun _ ↦ hpD.integrableOn_mul_of_memLp_two ha_pos x hf)
          rw [hsemi x]
          exact hsub.symm
        have hdiff_eq : ∫ x in D,
              (subMarkovOp D (pD D) b f volume x - subMarkovOp D (pD D) a f volume x) ^ 2 =
            ∫ x in D, subMarkovOp D (pD D) a
              (subMarkovOp D (pD D) (b - a) f volume - f) volume x ^ 2 :=
          integral_congr_ae (hdiff_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; rfl)
        rw [hdiff_eq]
        exact (memLp_two_subMarkovOp_and_le hpD a (hPt_l2.sub hf)).2
  have hzero_lim : Tendsto (fun h : ℝ ↦ ∫ x in D, (subMarkovOp D (pD D) h f volume x - f x) ^ 2)
      (nhdsWithin 0 (Ici 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hgt := (Metric.tendsto_nhds.mp (hsys.tendsto_l2_subMarkovOp_zero hD hf)) ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgt ⊢
    obtain ⟨δ, hδ, hball⟩ := hgt
    refine ⟨δ, hδ, fun h hh hIci ↦ ?_⟩
    rcases eq_or_lt_of_le hIci with rfl | hh_pos
    · have h0 : ∫ x in D, (subMarkovOp D (pD D) 0 f volume x - f x) ^ 2 = 0 := by
        have hfun : EqOn (fun x ↦ (subMarkovOp D (pD D) 0 f volume x - f x) ^ 2)
            (fun _ ↦ (0 : ℝ)) D :=
          fun x hx ↦ by simp [subMarkovOp_zero, Set.indicator_of_mem hx]
        rw [setIntegral_congr_fun hD.measurableSet hfun, integral_zero]
      rw [h0, dist_self]
      exact hε
    · exact hball hh hh_pos
  intro s hs
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun t ↦ ‖subMarkovOpLp hsys hD t hf - subMarkovOpLp hsys hD s hf‖ ^ 2)
      (nhdsWithin s (Ici 0)) (nhds 0) := by
    have habs_lim : Tendsto (fun t : ℝ ↦ |t - s|)
        (nhdsWithin s (Ici 0)) (nhdsWithin 0 (Ici 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun t ↦ abs_nonneg _)
      have hcont : Continuous (fun t : ℝ ↦ |t - s|) := (continuous_id.sub continuous_const).abs
      simpa only [sub_self, abs_zero] using
        (hcont.continuousAt (x := s)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ (hzero_lim.comp habs_lim)
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Function.comp_def]
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hstep hs hst
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hstep ht hts
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt

lemma integrableOn_exp_smul_subMarkovOpLp
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {lam : ℝ} (hlam : 0 < lam)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) • subMarkovOpLp hsys hD t hf)
      (Ioi 0) volume := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t))) (Ioi 0) volume := by
    have h := integrableOn_exp_mul_Ioi (a := -lam) (by linarith) 0
    exact h.congr_fun (fun t _ ↦ by ring_nf) measurableSet_Ioi
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-(lam * t)) • subMarkovOpLp hsys hD t hf)
      (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.smul
      ((continuousOn_subMarkovOpLp hsys hD hf).mono Ioi_subset_Ici_self)
  refine (hexp_int.mul_const ‖hf.toLp f‖).mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (norm_subMarkovOpLp_le hsys hD t hf) (Real.exp_pos _).le

/-- Bochner $L^2(D)$-valued resolvent
$R_\lambda^D f = \int_0^\infty e^{-\lambda t} P_t^D f\,dt \in L^2(D)$. -/
noncomputable def subMarkovResolventLp
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    EuclideanSpace ℝ (Fin d) →₂[volume.restrict D] ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) • subMarkovOpLp hsys hD t hf

/-- Inner-product evaluation of the Bochner $L^2(D)$ resolvent against any $w \in L^2(D)$. -/
theorem inner_subMarkovResolventLp
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {lam : ℝ} (hlam : 0 < lam)
    {f w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) (hw : MemLp w 2 (volume.restrict D)) :
    ∫ x in D, w x * (subMarkovResolventLp hsys hD lam hf : EuclideanSpace ℝ (Fin d) → ℝ) x =
      ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
        ∫ x in D, w x * subMarkovOp D (pD D) t f volume x := by
  have hint := integrableOn_exp_smul_subMarkovOpLp hsys hD hlam hf
  have hcomm := (innerSL ℝ (hw.toLp w)).integral_comp_comm hint
  rw [innerSL_apply_apply] at hcomm
  have hlhs : inner ℝ (hw.toLp w) (subMarkovResolventLp hsys hD lam hf) =
      ∫ x in D, w x * (subMarkovResolventLp hsys hD lam hf : EuclideanSpace ℝ (Fin d) → ℝ) x := by
    rw [inner_eq_integral_L2]
    exact integral_congr_ae (hw.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [← hlhs]
  dsimp only [subMarkovResolventLp]
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [innerSL_apply_apply, inner_smul_right, inner_eq_integral_L2]
  congr 1
  have hPt : (subMarkovOpLp hsys hD t hf : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
      subMarkovOp D (pD D) t f volume :=
    MemLp.coeFn_toLp (memLp_two_subMarkovOp_and_le
      (hsys.killedFamily.isSymmetricSubMarkovDensity hD) t hf).1
  refine integral_congr_ae ?_
  filter_upwards [hw.coeFn_toLp, hPt] with x hwx hPx
  rw [hwx, hPx]

/-- Exact $h \downarrow 0$ Dirichlet quotient limit of the $L^2(D)$ resolvent $u = R_\lambda^D f$
paired against any $w \in L^2(D)$:
$h^{-1}\langle w, u - P_h^D u\rangle \to \langle w, f\rangle - \lambda\langle w, u\rangle$. -/
theorem tendsto_quotient_subMarkovResolventLp
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {lam : ℝ} (hlam : 0 < lam)
    {f w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) (hw : MemLp w 2 (volume.restrict D)) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := subMarkovResolventLp hsys hD lam hf
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in D, w x * (u x - subMarkovOp D (pD D) h u volume x))
      (nhdsWithin 0 (Ioi 0))
      (nhds ((∫ x in D, w x * f x) - lam * ∫ x in D, w x * u x)) := by
  intro u
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hu_l2 : MemLp u 2 (volume.restrict D) := Lp.memLp (subMarkovResolventLp hsys hD lam hf)
  let φ : ℝ → ℝ := fun t ↦
    Real.exp (-(lam * t)) * ∫ x in D, w x * subMarkovOp D (pD D) t f volume x
  have hφ_cont : ContinuousOn φ (Ici 0) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ inner ℝ (hw.toLp w) (subMarkovOpLp hsys hD t hf)) (Ici 0) :=
      ((innerSL ℝ (hw.toLp w)).continuous.comp_continuousOn (continuousOn_subMarkovOpLp hsys hD hf))
    have h2 : EqOn (fun t : ℝ ↦ inner ℝ (hw.toLp w) (subMarkovOpLp hsys hD t hf))
        (fun t : ℝ ↦ ∫ x in D, w x * subMarkovOp D (pD D) t f volume x) (Ici 0) := fun t _ ↦ by
      dsimp only
      rw [inner_eq_integral_L2]
      have hPt : (subMarkovOpLp hsys hD t hf : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
          subMarkovOp D (pD D) t f volume :=
        MemLp.coeFn_toLp (memLp_two_subMarkovOp_and_le hpD t hf).1
      refine integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp, hPt] with x hwx hPx
      rw [hwx, hPx]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      (h1.congr h2.symm)
  have hφ_zero : φ 0 = ∫ x in D, w x * f x := by
    dsimp only [φ]
    rw [mul_zero, neg_zero, Real.exp_zero, one_mul]
    refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
    rw [subMarkovOp_zero, Set.indicator_of_mem hx]
  have hφ_int : IntegrableOn φ (Ioi 0) volume := by
    have h1 := ((innerSL ℝ (hw.toLp w)).integrable_comp
      (integrableOn_exp_smul_subMarkovOpLp hsys hD hlam hf))
    refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    dsimp only [φ, Function.comp_apply]
    rw [innerSL_apply_apply, inner_smul_right, inner_eq_integral_L2]
    congr 1
    have hPt : (subMarkovOpLp hsys hD t hf : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict D]
        subMarkovOp D (pD D) t f volume :=
      MemLp.coeFn_toLp (memLp_two_subMarkovOp_and_le hpD t hf).1
    refine integral_congr_ae ?_
    filter_upwards [hw.coeFn_toLp, hPt] with x hwx hPx
    rw [hwx, hPx]
  have hu_inner : ∫ x in D, w x * u x = ∫ t in Ioi (0 : ℝ), φ t :=
    inner_subMarkovResolventLp hsys hD hlam hf hw
  have hident : ∀ {h : ℝ}, 0 < h →
      h⁻¹ * ∫ x in D, w x * (u x - subMarkovOp D (pD D) h u volume x) =
        h⁻¹ * (1 - Real.exp (lam * h)) * (∫ x in D, w x * u x) +
          Real.exp (lam * h) * (h⁻¹ * ∫ t in Ioc 0 h, φ t) := fun {h} hh ↦ by
    have hPhu_l2 := (memLp_two_subMarkovOp_and_le hpD h hu_l2).1
    have hPhw_l2 := (memLp_two_subMarkovOp_and_le hpD h hw).1
    have hsplit_u : ∫ x in D, w x * (u x - subMarkovOp D (pD D) h u volume x) =
        (∫ x in D, w x * u x) - ∫ x in D, w x * subMarkovOp D (pD D) h u volume x := by
      have hwu : Integrable (fun x ↦ w x * u x) (volume.restrict D) := hw.integrable_mul hu_l2
      have hwPhu : Integrable (fun x ↦ w x * subMarkovOp D (pD D) h u volume x)
          (volume.restrict D) := hw.integrable_mul hPhu_l2
      have hfun : (fun x ↦ w x * (u x - subMarkovOp D (pD D) h u volume x)) =
          fun x ↦ w x * u x - w x * subMarkovOp D (pD D) h u volume x := by ext x; ring
      rw [hfun, integral_sub hwu hwPhu]
    have hPhu_eq : ∫ x in D, w x * subMarkovOp D (pD D) h u volume x =
        Real.exp (lam * h) * ∫ s in Ioi h, φ s := by
      rw [integral_mul_subMarkovOp_eq hpD h hw hu_l2,
        inner_subMarkovResolventLp hsys hD hlam hf hPhw_l2]
      have hshift : ∫ t in Ioi (0 : ℝ), Real.exp (-(lam * t)) *
            ∫ x in D, subMarkovOp D (pD D) h w volume x * subMarkovOp D (pD D) t f volume x =
          Real.exp (lam * h) * ∫ t in Ioi (0 : ℝ), φ (t + h) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        have hPtf_l2 := (memLp_two_subMarkovOp_and_le hpD t hf).1
        have hsemi : ∫ x in D, subMarkovOp D (pD D) h w volume x *
            subMarkovOp D (pD D) t f volume x =
            ∫ x in D, w x * subMarkovOp D (pD D) (h + t) f volume x := by
          rw [← integral_mul_subMarkovOp_eq hpD h hw hPtf_l2]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only; rw [← subMarkovOp_add_time hpD hh ht hf x])
        rw [hsemi, add_comm h t]
        dsimp only [φ]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hshift]; congr 1
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hind : (Ioi (0 : ℝ)).indicator (fun t ↦ φ (t + h)) =
          fun t ↦ (Ioi h).indicator φ (t + h) := by
        ext t
        by_cases ht : 0 < t
        · have ht' : h < t + h := by linarith
          simp [Set.indicator_of_mem, Set.mem_Ioi, ht, ht']
        · have ht' : ¬ h < t + h := by linarith
          simp [Set.indicator_of_notMem, Set.mem_Ioi, ht, ht']
      rw [hind, integral_add_right_eq_self (μ := volume) ((Ioi h).indicator φ) h]
    have hIoi_split : ∫ t in Ioi (0 : ℝ), φ t =
        (∫ t in Ioc 0 h, φ t) + ∫ s in Ioi h, φ s := by
      have hunion : Ioi (0 : ℝ) = Ioc 0 h ∪ Ioi h := (Ioc_union_Ioi_eq_Ioi hh.le).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) h) (Ioi h) := Ioc_disjoint_Ioi_same
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi
        (hφ_int.mono_set (Ioc_subset_Ioi_self))
        (hφ_int.mono_set (Ioi_subset_Ioi hh.le))]
    rw [hsplit_u, hPhu_eq, show ∫ s in Ioi h, φ s = (∫ x in D, w x * u x) - ∫ t in Ioc 0 h, φ t
      from by linarith [hu_inner, hIoi_split]]
    ring
  have hterm1 : Tendsto (fun h : ℝ ↦ h⁻¹ * (1 - Real.exp (lam * h)))
      (nhdsWithin 0 (Ioi 0)) (nhds (-lam)) := by
    have hd : HasDerivAt (fun h : ℝ ↦ 1 - Real.exp (lam * h)) (-lam) 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ lam * h) lam 0 := by
        simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul lam
      have h2 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
      refine h2.congr_deriv ?_; simp
    have hslope := hd.tendsto_slope_zero_right
    refine hslope.congr fun h ↦ ?_
    simp [smul_eq_mul]
  have hterm2 : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ t in Ioc 0 h, φ t)
      (nhdsWithin 0 (Ioi 0)) (nhds (φ 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hc := (Metric.tendsto_nhds.mp (hφ_cont 0 (le_rfl : (0 : ℝ) ∈ Ici 0)))
      (ε / 2) (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hc ⊢
    obtain ⟨δ, hδ, hball⟩ := hc
    refine ⟨δ, hδ, fun h hh (hh_pos : 0 < h) ↦ ?_⟩
    rw [Real.dist_eq]
    have hvol : ∫ _ in Ioc (0 : ℝ) h, φ 0 = h * φ 0 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hh_pos.le, sub_zero]
    have hsub : h⁻¹ * (∫ t in Ioc 0 h, φ t) - φ 0 =
        h⁻¹ * ∫ t in Ioc 0 h, (φ t - φ 0) := by
      rw [integral_sub (hφ_int.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (by simp : volume (Ioc (0 : ℝ) h) ≠ ⊤)), hvol]
      field_simp [hh_pos.ne']
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
    have hle : |∫ t in Ioc 0 h, (φ t - φ 0)| ≤ h * (ε / 2) := by
      calc |∫ t in Ioc 0 h, (φ t - φ 0)|
          ≤ ∫ t in Ioc 0 h, |φ t - φ 0| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioc (0 : ℝ) h, (ε / 2) := by
            refine setIntegral_mono_on
              ((hφ_int.mono_set Ioc_subset_Ioi_self).sub
                (integrableOn_const (by simp : volume (Ioc (0 : ℝ) h) ≠ ⊤))).abs
              (integrableOn_const (by simp : volume (Ioc (0 : ℝ) h) ≠ ⊤))
              measurableSet_Ioc fun t ht ↦ ?_
            have ht_dist : dist t 0 < δ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
              have hh_lt : h < δ := by
                rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh; exact hh
              exact ht.2.trans_lt hh_lt
            exact (Real.dist_eq (φ t) (φ 0) ▸ hball ht_dist ht.1.le).le
        _ = h * (ε / 2) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hh_pos.le, sub_zero]
    have hbound : h⁻¹ * |∫ t in Ioc 0 h, (φ t - φ 0)| ≤ ε / 2 := by
      calc h⁻¹ * |∫ t in Ioc 0 h, (φ t - φ 0)|
          ≤ h⁻¹ * (h * (ε / 2)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh_pos.le)
        _ = ε / 2 := inv_mul_cancel_left₀ hh_pos.ne' _
    linarith
  have hexp_lim : Tendsto (fun h : ℝ ↦ Real.exp (lam * h)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun h : ℝ ↦ Real.exp (lam * h)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    simpa only [mul_zero, Real.exp_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hsum := (hterm1.mul_const (∫ x in D, w x * u x)).add (hexp_lim.mul hterm2)
  have hgoal_val : -lam * (∫ x in D, w x * u x) + 1 * φ 0 =
      (∫ x in D, w x * f x) - lam * ∫ x in D, w x * u x := by rw [hφ_zero]; ring
  rw [hgoal_val] at hsum
  exact hsum.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ (hident hh).symm)

end SubMarkovResolvent

end ProbabilityTheory

end
