module

public import PaperLib.Analysis.SilvaDistribution.Dual

import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Sebastião e Silva's Structure Theorem for Distributions of Exponential Type

This module proves Sebastião e Silva's structure theorem
(`Distribution.isExpDistribution_iff_exists_iterated_lineDerivCLM_ofFun`): a classical
distribution `μ ∈ 𝓓'((⊤ : Opens ℝ), ℝ)` belongs to `𝒦'` (`Distribution.IsExpDistribution μ`)
if and only if there exist a differentiation order `r : ℕ`, a growth rate `a : ℝ`, and a bounded
continuous function `f : ℝ → ℝ` such that

`μ = ∂^r (exp (a * |x|) * f x)` in `𝓓'((⊤ : Opens ℝ), ℝ)`.

## Main declarations

* `Distribution.isExpDistribution_iff_exists_iterated_lineDerivCLM_ofFun`.
* `Distribution.exists_iterated_lineDerivCLM_ofFun_of_isExpDistribution`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv NNReal SchwartzMap Topology Uniformity

namespace Distribution

section StructureTheorem

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    rw [integral_add (hf j (Finset.mem_insert_self j s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma inv_cosh_mul_iteratedDeriv_bound {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      |iteratedDeriv k (fun t : ℝ ↦ (Real.cosh (a * t))⁻¹) x| ≤ C * Real.exp (-a * |x|) := by
  have hpoly : ∀ n : ℕ, ∃ P : Polynomial ℝ, ∀ x : ℝ,
      iteratedDeriv n (fun t : ℝ ↦ (Real.cosh (a * t))⁻¹) x =
        a ^ n * P.eval (Real.tanh (a * x)) * (Real.cosh (a * x))⁻¹ := fun n ↦ by
    induction n with
    | zero => exact ⟨1, fun x ↦ by simp⟩
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨(1 - Polynomial.X ^ 2) * P.derivative - Polynomial.X * P, fun x ↦ ?_⟩
      rw [iteratedDeriv_succ, show iteratedDeriv n (fun t : ℝ ↦ (Real.cosh (a * t))⁻¹) =
          fun t ↦ a ^ n * P.eval (Real.tanh (a * t)) * (Real.cosh (a * t))⁻¹ from funext hP]
      have hax : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      have htanh : HasDerivAt (fun t : ℝ ↦ Real.tanh (a * t))
          (a * (1 - Real.tanh (a * x) ^ 2)) x :=
        ((Real.hasDerivAt_tanh (a * x)).comp x hax).congr_deriv
          (by rw [← Real.one_sub_tanh_sq (a * x)]; ring)
      have hP_eval : HasDerivAt (fun t : ℝ ↦ a ^ n * P.eval (Real.tanh (a * t)))
          (a ^ n * (P.derivative.eval (Real.tanh (a * x)) * (a * (1 - Real.tanh (a * x) ^ 2)))) x :=
        ((P.hasDerivAt _).comp x htanh).const_mul (a ^ n)
      have hw : HasDerivAt (fun t : ℝ ↦ (Real.cosh (a * t))⁻¹)
          (a * (-Real.tanh (a * x) * (Real.cosh (a * x))⁻¹)) x :=
        ((Real.hasDerivAt_inv_cosh (a * x)).comp x hax).congr_deriv (by simp; ring)
      have hprod : HasDerivAt
          (fun t : ℝ ↦ a ^ n * P.eval (Real.tanh (a * t)) * (Real.cosh (a * t))⁻¹) _ x :=
        hP_eval.mul hw
      rw [hprod.deriv]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X, pow_succ]
      ring
  obtain ⟨P, hP⟩ := hpoly k
  let B : ℝ := ∑ i ∈ P.support, |P.coeff i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨a ^ k * B * 2, by positivity, fun x ↦ ?_⟩
  rw [hP x, abs_mul, abs_mul, abs_of_pos (pow_pos ha k),
    abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
  have htanh_le : |Real.tanh (a * x)| ≤ 1 :=
    abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
  have hP_le : |P.eval (Real.tanh (a * x))| ≤ B := by
    rw [Polynomial.eval_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) htanh_le)
  have hcosh_le : (Real.cosh (a * x))⁻¹ ≤ 2 * Real.exp (-a * |x|) := by
    have hexp_le : Real.exp (a * |x|) ≤ 2 * Real.cosh (a * x) := by
      rw [Real.cosh_eq, mul_div_cancel₀ _ two_ne_zero]
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(a * x))]
      · rw [abs_of_neg hx, mul_neg]; linarith [Real.exp_pos (a * x)]
    have hinv := inv_anti₀ (Real.exp_pos _) hexp_le
    rw [← Real.exp_neg, ← neg_mul] at hinv
    have h2 : (Real.cosh (a * x))⁻¹ = 2 * (2 * Real.cosh (a * x))⁻¹ := by
      field_simp [(Real.cosh_pos _).ne']
    rw [h2]; exact mul_le_mul_of_nonneg_left hinv zero_le_two
  calc a ^ k * |P.eval (Real.tanh (a * x))| * (Real.cosh (a * x))⁻¹
      ≤ a ^ k * B * (2 * Real.exp (-a * |x|)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP_le (pow_nonneg ha.le k)) hcosh_le
          (inv_pos.mpr (Real.cosh_pos _)).le (mul_nonneg (pow_nonneg ha.le k) hB)
    _ = a ^ k * B * 2 * Real.exp (-a * |x|) := by ring

private lemma testFunction_sq_le_L2_norm_sq (g : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) :
    (g x) ^ 2 ≤ ‖TestFunction.ambientToLp 2 volume g‖ ^ 2 +
      ‖TestFunction.ambientToLp 2 volume (∂_{(1 : ℝ)} g)‖ ^ 2 := by
  have hsq_cont : ContDiff ℝ 1 (fun t : ℝ ↦ (g t) ^ 2) := (g.contDiff.of_le (mod_cast le_top)).pow 2
  have hsq_supp : HasCompactSupport (fun t : ℝ ↦ (g t) ^ 2) := by
    have heq : (fun t : ℝ ↦ (g t) ^ 2) = (g : ℝ → ℝ) * (g : ℝ → ℝ) := funext fun t ↦ sq (g t)
    rw [heq]; exact g.hasCompactSupport.mul_left
  have hg_int : Integrable (fun t : ℝ ↦ (g t) ^ 2) volume :=
    (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport).integrable_sq
  have hdg_cont : Continuous (deriv (g : ℝ → ℝ)) := by
    have hcoe : (fun t : ℝ ↦ (TestFunction.lineDerivCLM ℝ (1 : ℝ) g) t) = deriv (g : ℝ → ℝ) :=
      funext (TestFunction.lineDerivOp_one_apply_eq_deriv g)
    rw [← hcoe]; exact (TestFunction.lineDerivCLM ℝ (1 : ℝ) g).continuous
  have hdg_int : Integrable (fun t : ℝ ↦ (deriv (g : ℝ → ℝ) t) ^ 2) volume :=
    (hdg_cont.memLp_of_hasCompactSupport g.hasCompactSupport.deriv).integrable_sq
  have hderiv_int : Integrable (fun t : ℝ ↦ deriv (fun u : ℝ ↦ (g u) ^ 2) t) volume :=
    (hsq_cont.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsq_supp.deriv
  have hn1 : ‖TestFunction.ambientToLp 2 volume g‖ ^ 2 = ∫ t : ℝ, (g t) ^ 2 := by
    rw [TestFunction.norm_ambientToLp_sq]; simp [Real.norm_eq_abs]
  have hn2 : ‖TestFunction.ambientToLp 2 volume (∂_{(1 : ℝ)} g)‖ ^ 2 =
      ∫ t : ℝ, (deriv (g : ℝ → ℝ) t) ^ 2 := by
    rw [TestFunction.norm_ambientToLp_sq]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs, TestFunction.lineDerivOp_one_apply_eq_deriv]
  rw [hn1, hn2, ← integral_add hg_int hdg_int, ← hsq_supp.integral_Iic_deriv_eq hsq_cont x]
  refine (setIntegral_mono_on hderiv_int.integrableOn (hg_int.add hdg_int).integrableOn
    measurableSet_Iic fun t _ ↦ ?_).trans (setIntegral_le_integral (hg_int.add hdg_int)
      (ae_of_all _ fun t ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hd : HasDerivAt (fun u : ℝ ↦ (g u) ^ 2) (2 * (g t) ^ 1 * deriv g t) t :=
    (g.contDiff.differentiable (by simp) t).hasDerivAt.pow 2
  change deriv (fun u : ℝ ↦ (g u) ^ 2) t ≤ (g t) ^ 2 + (deriv (g : ℝ → ℝ) t) ^ 2
  rw [hd.deriv]; nlinarith [sq_nonneg (g t - deriv (g : ℝ → ℝ) t)]

private lemma integral_exp_neg_two_abs :
    Integrable (fun u : ℝ ↦ Real.exp (-2 * |u|)) volume ∧
      ∫ u : ℝ, Real.exp (-2 * |u|) = 1 := by
  have hIoi_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * u)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hIoi_val : ∫ u in Ioi (0 : ℝ), Real.exp (-2 * u) = 1 / 2 := by
    have hd (u : ℝ) : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * t))
        (Real.exp (-2 * u)) u :=
      (((hasDerivAt_id u).const_mul (-2 : ℝ)).exp.const_mul (-(1 / 2 : ℝ))).congr_deriv
        (by simp; ring)
    have hbot : Tendsto (fun t : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-2 * t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul
        (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop
          (by norm_num : (-2 : ℝ) < 0) tendsto_id))
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hd u) hIoi_int hbot]; norm_num
  have hIoi_abs : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * |u|)) (Ioi 0) volume ∧
      ∫ u in Ioi (0 : ℝ), Real.exp (-2 * |u|) = 1 / 2 := by
    have hcongr : EqOn (fun u : ℝ ↦ Real.exp (-2 * |u|)) (fun u : ℝ ↦ Real.exp (-2 * u))
        (Ioi 0) := fun u hu ↦ by dsimp; rw [abs_of_pos hu]
    exact ⟨hIoi_int.congr_fun hcongr.symm measurableSet_Ioi,
      (setIntegral_congr_fun measurableSet_Ioi hcongr).trans hIoi_val⟩
  have hIic_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-2 * |u|)) (Iic 0) volume :=
    (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) 0).congr_fun
      (fun u hu ↦ by dsimp; rw [abs_of_nonpos hu]; ring_nf) measurableSet_Iic
  have hIic_val : ∫ u in Iic (0 : ℝ), Real.exp (-2 * |u|) = 1 / 2 := by
    rw [← neg_zero, ← integral_comp_neg_Ioi]; simpa [abs_neg] using hIoi_abs.2
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic_int.union hIoi_abs.1
  · rw [← intervalIntegral.integral_Iic_add_Ioi hIic_int hIoi_abs.1, hIic_val, hIoi_abs.2]; norm_num

private lemma memLp_exp_neg_abs_sub (x : ℝ) :
    ∃ hmem : MemLp (fun y : ℝ ↦ Real.exp (-|x - y|)) 2 volume,
      ‖hmem.toLp (fun y : ℝ ↦ Real.exp (-|x - y|))‖ = 1 := by
  have hint_sq : Integrable (fun y : ℝ ↦ Real.exp (-|x - y|) ^ 2) volume := by
    have heq : (fun y : ℝ ↦ Real.exp (-|x - y|) ^ 2) = fun y ↦ Real.exp (-2 * |x - y|) := by
      ext y; rw [sq, ← Real.exp_add]; congr 1; ring
    rw [heq]; exact integral_exp_neg_two_abs.1.comp_sub_left x
  have hmem : MemLp (fun y : ℝ ↦ Real.exp (-|x - y|)) 2 volume :=
    (memLp_two_iff_integrable_sq (Real.continuous_exp.comp
      (continuous_const.sub continuous_id).abs.neg).aestronglyMeasurable).mpr hint_sq
  refine ⟨hmem, ?_⟩
  have hsq1 : ‖hmem.toLp (fun y : ℝ ↦ Real.exp (-|x - y|))‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hcongr : ∫ y : ℝ, inner ℝ (hmem.toLp (fun z ↦ Real.exp (-|x - z|)) y)
        (hmem.toLp (fun z ↦ Real.exp (-|x - z|)) y) = ∫ y : ℝ, Real.exp (-2 * |x - y|) := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hmem] with y hy
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      have h1 : (hmem.toLp (fun z ↦ Real.exp (-|x - z|))) y = Real.exp (-|x - y|) := hy
      rw [h1, ← Real.exp_add]; congr 1; ring
    rw [hcongr, integral_sub_left_eq_self (fun u : ℝ ↦ Real.exp (-2 * |u|)) volume x]
    exact integral_exp_neg_two_abs.2
  exact (sq_eq_one_iff.mp hsq1).resolve_right (by linarith [norm_nonneg (hmem.toLp _)])

private lemma exp_green_kernel_integrable (g : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (-|x - y|) * g y) volume ∧
      |∫ y : ℝ, Real.exp (-|x - y|) * g y| ≤ ‖g‖ ∧
      ∫ y : ℝ, Real.exp (-|x - y|) * |g y| ≤ ‖g‖ := by
  obtain ⟨hmem_k, hnorm_k⟩ := memLp_exp_neg_abs_sub x
  let k := hmem_k.toLp (fun y : ℝ ↦ Real.exp (-|x - y|))
  let gabs := (Lp.memLp g).norm.toLp (fun y : ℝ ↦ ‖g y‖)
  have hcongr : (fun y : ℝ ↦ Real.exp (-|x - y|) * g y) =ᵐ[volume] fun y ↦ inner ℝ (k y) (g y) := by
    filter_upwards [MemLp.coeFn_toLp hmem_k] with y hy
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm (g y)]
    exact congrArg (· * g y) hy.symm
  have hcongr_abs : (fun y : ℝ ↦ Real.exp (-|x - y|) * |g y|) =ᵐ[volume]
      fun y ↦ inner ℝ (k y) (gabs y) := by
    filter_upwards [MemLp.coeFn_toLp hmem_k, MemLp.coeFn_toLp (Lp.memLp g).norm] with y hy hgy
    rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm (gabs y)]
    have h1 : k y = Real.exp (-|x - y|) := hy
    have h2 : gabs y = |g y| := by
      change ((Lp.memLp g).norm.toLp (fun z : ℝ ↦ ‖g z‖)) y = |g y|
      exact hgy.trans (Real.norm_eq_abs (g y))
    rw [h1, h2]
  have hnorm_gabs : ‖gabs‖ = ‖g‖ := by
    dsimp [gabs]; rw [Lp.norm_def, Lp.norm_def]; congr 1
    exact (eLpNorm_congr_ae (MemLp.coeFn_toLp (Lp.memLp g).norm)).trans
      (eLpNorm_norm (g : ℝ → ℝ) (Lp.aestronglyMeasurable g))
  refine ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℝ) k g).congr hcongr.symm, ?_, ?_⟩
  · rw [integral_congr_ae hcongr, ← MeasureTheory.L2.inner_def]
    calc |inner ℝ k g| ≤ ‖k‖ * ‖g‖ := abs_real_inner_le_norm k g
      _ = ‖g‖ := by rw [hnorm_k, one_mul]
  · rw [integral_congr_ae hcongr_abs, ← MeasureTheory.L2.inner_def]
    calc inner ℝ k gabs ≤ |inner ℝ k gabs| := le_abs_self _
      _ ≤ ‖k‖ * ‖gabs‖ := abs_real_inner_le_norm k gabs
      _ = ‖g‖ := by rw [hnorm_k, hnorm_gabs, one_mul]

private lemma exp_green_kernel_continuous (g : Lp ℝ 2 (volume : Measure ℝ)) :
    Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * ∫ y : ℝ, Real.exp (-|x - y|) * g y) := by
  rw [continuous_iff_continuousAt]; intro x₀
  refine ContinuousOn.continuousAt (ContinuousOn.const_smul (c := (1 / 2 : ℝ)) ?_)
    (Metric.closedBall_mem_nhds x₀ zero_lt_one)
  refine continuousOn_of_dominated
    (bound := fun y : ℝ ↦ Real.exp 1 * (Real.exp (-|x₀ - y|) * |g y|))
    (fun x _ ↦ ((Real.continuous_exp.comp
      (continuous_const.sub continuous_id).abs.neg).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g))) ?_ ?_ ?_
  · intro x hx; refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdist : |x₀ - x| ≤ 1 := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] at hx; exact hx
    have htri : |x₀ - y| ≤ |x - y| + 1 :=
      calc |x₀ - y| = |(x₀ - x) + (x - y)| := by ring_nf
        _ ≤ |x₀ - x| + |x - y| := abs_add_le _ _
        _ ≤ |x - y| + 1 := by linarith
    have hexp : Real.exp (-|x - y|) ≤ Real.exp 1 * Real.exp (-|x₀ - y|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-|x - y|) * |g y| ≤ (Real.exp 1 * Real.exp (-|x₀ - y|)) * |g y| :=
          mul_le_mul_of_nonneg_right hexp (abs_nonneg _)
      _ = Real.exp 1 * (Real.exp (-|x₀ - y|) * |g y|) := by ring
  · exact ((exp_green_kernel_integrable g x₀).1.norm.congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])).const_mul _
  · exact ae_of_all _ fun y ↦ Continuous.continuousOn
      (((Real.continuous_exp.comp (continuous_id.sub continuous_const).abs.neg)).mul
        continuous_const)

private lemma exp_green_kernel_pairing (g : Lp ℝ 2 (volume : Measure ℝ))
    (h : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x : ℝ, ((1 / 2 : ℝ) * ∫ y : ℝ, Real.exp (-|x - y|) * g y) * (h x - deriv (deriv h) x) =
      ∫ y : ℝ, g y * h y := by
  let Lh : ℝ → ℝ := fun x ↦ h x - deriv (deriv h) x
  have hLh_cont : Continuous Lh := by
    have hd2 : Continuous (deriv (deriv (h : ℝ → ℝ))) := by
      let D : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ)
      have heq : deriv (deriv (h : ℝ → ℝ)) = fun x ↦ (D (D h)) x := funext fun x ↦ by
        change deriv (deriv (h : ℝ → ℝ)) x = (∂_{(1 : ℝ)} (D h)) x
        rw [TestFunction.lineDerivOp_one_apply_eq_deriv]
        have hd1 : (D h : ℝ → ℝ) = deriv (h : ℝ → ℝ) :=
          funext (TestFunction.lineDerivOp_one_apply_eq_deriv h)
        rw [hd1]
      rw [heq]; exact (D (D h)).continuous
    exact h.continuous.sub hd2
  have hLh_supp : HasCompactSupport Lh :=
    h.hasCompactSupport.sub ((h.hasCompactSupport.deriv).deriv)
  have hprod_meas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ Real.exp (-|p.1 - p.2|) * g p.2 * Lh p.1) (volume.prod volume) :=
    ((Real.continuous_exp.comp
      (continuous_fst.sub continuous_snd).abs.neg).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g).comp_snd).mul hLh_cont.aestronglyMeasurable.comp_fst
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-|p.1 - p.2|) * g p.2 * Lh p.1) (volume.prod volume) := by
    rw [integrable_prod_iff hprod_meas]
    refine ⟨ae_of_all _ fun x ↦ (exp_green_kernel_integrable g x).1.mul_const (Lh x), ?_⟩
    refine ((hLh_cont.integrable_of_hasCompactSupport hLh_supp).norm.mul_const ‖g‖).mono'
      hprod_meas.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ y : ℝ, ‖Real.exp (-|x - y|) * g y * Lh x‖
        = |Lh x| * ∫ y : ℝ, Real.exp (-|x - y|) * |g y| := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]; ring
      _ ≤ |Lh x| * ‖g‖ :=
          mul_le_mul_of_nonneg_left (exp_green_kernel_integrable g x).2.2 (abs_nonneg _)
  have hker (y : ℝ) : (1 / 2 : ℝ) * ∫ x : ℝ, Real.exp (-|x - y|) * Lh x = h y := by
    have hd1_smooth : ContDiff ℝ ∞ (deriv (h : ℝ → ℝ)) :=
      (contDiff_succ_iff_deriv.mp (h.contDiff.of_le (mod_cast le_top))).2.2
    have hleft_cont : ContDiff ℝ 1 (fun x : ℝ ↦ Real.exp (x - y) * (h x - deriv h x)) :=
      (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).mul
        ((h.contDiff.of_le (mod_cast le_top)).sub (hd1_smooth.of_le (mod_cast le_top)))
    have hleft_supp : HasCompactSupport (fun x : ℝ ↦ Real.exp (x - y) * (h x - deriv h x)) :=
      (h.hasCompactSupport.sub h.hasCompactSupport.deriv).mul_left
    have hleft_deriv (x : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.exp (t - y) * (h t - deriv h t))
        (Real.exp (x - y) * Lh x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (t - y)) (Real.exp (x - y)) x := by
        simpa using ((hasDerivAt_id x).sub_const y).exp
      have h2 := (h.contDiff.differentiable (by simp) x).hasDerivAt.sub
        (hd1_smooth.differentiable (by simp) x).hasDerivAt
      convert h1.mul h2 using 1; dsimp [Lh]; ring
    have hleft_val : ∫ x in Iic y, Real.exp (-|x - y|) * Lh x = h y - deriv h y := by
      have hcongr : EqOn (fun x : ℝ ↦ Real.exp (-|x - y|) * Lh x)
          (fun x : ℝ ↦ deriv (fun t : ℝ ↦ Real.exp (t - y) * (h t - deriv h t)) x) (Iic y) :=
        fun x hx ↦ by
          dsimp; rw [abs_of_nonpos (sub_nonpos.mpr (mem_Iic.mp hx)), neg_neg, (hleft_deriv x).deriv]
      rw [setIntegral_congr_fun measurableSet_Iic hcongr,
        hleft_supp.integral_Iic_deriv_eq hleft_cont y]
      simp
    have hright_deriv (x : ℝ) : HasDerivAt (fun t : ℝ ↦ -Real.exp (y - t) * (h t + deriv h t))
        (Real.exp (y - x) * Lh x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (y - t)) (Real.exp (y - x)) x :=
        (((hasDerivAt_id x).const_sub y).exp.neg).congr_deriv (by simp)
      have h2 := (h.contDiff.differentiable (by simp) x).hasDerivAt.add
        (hd1_smooth.differentiable (by simp) x).hasDerivAt
      convert h1.mul h2 using 1; dsimp [Lh]; ring
    have hright_top : Tendsto (fun x : ℝ ↦ -Real.exp (y - x) * (h x + deriv h x)) atTop (𝓝 0) := by
      obtain ⟨R, hR⟩ :=
        (h.hasCompactSupport.add h.hasCompactSupport.deriv).isCompact.isBounded.subset_closedBall 0
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (max R 0)] with x hx
      have hnot : x ∉ tsupport ((h : ℝ → ℝ) + deriv (h : ℝ → ℝ)) := fun hm ↦ by
        have hxb := hR hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hxb
        linarith [le_max_left R 0, le_abs_self x]
      have hz : ((h : ℝ → ℝ) + deriv (h : ℝ → ℝ)) x = 0 := image_eq_zero_of_notMem_tsupport hnot
      change 0 = -Real.exp (y - x) * ((h : ℝ → ℝ) + deriv (h : ℝ → ℝ)) x
      rw [hz, mul_zero]
    have hright_val : ∫ x in Ioi y, Real.exp (-|x - y|) * Lh x = h y + deriv h y := by
      have hcongr : EqOn (fun x : ℝ ↦ Real.exp (-|x - y|) * Lh x)
          (fun x : ℝ ↦ Real.exp (y - x) * Lh x) (Ioi y) := fun x hx ↦ by
        dsimp; rw [abs_of_nonneg (sub_nonneg.mpr (mem_Ioi.mp hx).le), neg_sub]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
        integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hright_deriv x)
          (((Real.continuous_exp.comp (continuous_const.sub continuous_id)).mul
            hLh_cont).integrable_of_hasCompactSupport hLh_supp.mul_left).integrableOn hright_top]
      simp
    have hint_x : Integrable (fun x : ℝ ↦ Real.exp (-|x - y|) * Lh x) volume :=
      ((Real.continuous_exp.comp (continuous_id.sub continuous_const).abs.neg).mul
        hLh_cont).integrable_of_hasCompactSupport hLh_supp.mul_left
    rw [← intervalIntegral.integral_Iic_add_Ioi hint_x.integrableOn hint_x.integrableOn,
      hleft_val, hright_val]
    ring
  calc ∫ x : ℝ, ((1 / 2 : ℝ) * ∫ y : ℝ, Real.exp (-|x - y|) * g y) * Lh x
      = (1 / 2 : ℝ) * ∫ x : ℝ, ∫ y : ℝ, Real.exp (-|x - y|) * g y * Lh x := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [mul_assoc, ← integral_mul_const]
    _ = (1 / 2 : ℝ) * ∫ y : ℝ, ∫ x : ℝ, Real.exp (-|x - y|) * g y * Lh x := by
        rw [integral_integral_swap hprod_int]
    _ = ∫ y : ℝ, g y * ((1 / 2 : ℝ) * ∫ x : ℝ, Real.exp (-|x - y|) * Lh x) := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        have hpull : (∫ x : ℝ, Real.exp (-|x - y|) * g y * Lh x) =
            g y * ∫ x : ℝ, Real.exp (-|x - y|) * Lh x := by
          rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
        rw [hpull]; ring
    _ = ∫ y : ℝ, g y * h y := integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hker y])

private lemma cosh_mul_iteratedDeriv_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    ∃ q : ℝ → ℝ, Continuous q ∧ (∃ M : ℝ, ∀ x : ℝ, |q x| ≤ M) ∧
      ∀ x : ℝ, iteratedDeriv n (fun t : ℝ ↦ Real.cosh (a * t)) x = Real.exp (a * |x|) * q x := by
  have hcs : ∀ m : ℕ, ∀ x : ℝ,
      iteratedDeriv m (fun t : ℝ ↦ Real.cosh (a * t)) x =
        if m % 2 = 0 then a ^ m * Real.cosh (a * x) else a ^ m * Real.sinh (a * x) := fun m ↦ by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x; rw [iteratedDeriv_succ, funext ih]
      have hax : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      by_cases hm : m % 2 = 0
      · have hodd : (m + 1) % 2 ≠ 0 := by omega
        have hd : HasDerivAt (fun t : ℝ ↦ a ^ m * Real.cosh (a * t))
            (a ^ (m + 1) * Real.sinh (a * x)) x :=
          (((Real.hasDerivAt_cosh (a * x)).comp x hax).const_mul (a ^ m)).congr_deriv
            (by rw [pow_succ]; ring)
        have heq : (fun t ↦
            if m % 2 = 0 then a ^ m * Real.cosh (a * t) else a ^ m * Real.sinh (a * t)) =
            fun t ↦ a ^ m * Real.cosh (a * t) := funext fun _ ↦ ite_eq_left hm
        rw [ite_eq_right hodd, heq, hd.deriv]
      · have heven : (m + 1) % 2 = 0 := by omega
        have hd : HasDerivAt (fun t : ℝ ↦ a ^ m * Real.sinh (a * t))
            (a ^ (m + 1) * Real.cosh (a * x)) x :=
          (((Real.hasDerivAt_sinh (a * x)).comp x hax).const_mul (a ^ m)).congr_deriv
            (by rw [pow_succ]; ring)
        have heq : (fun t ↦
            if m % 2 = 0 then a ^ m * Real.cosh (a * t) else a ^ m * Real.sinh (a * t)) =
            fun t ↦ a ^ m * Real.sinh (a * t) := funext fun _ ↦ ite_eq_right hm
        rw [ite_eq_left heven, heq, hd.deriv]
  let q : ℝ → ℝ := fun x ↦ iteratedDeriv n (fun t : ℝ ↦ Real.cosh (a * t)) x * Real.exp (-a * |x|)
  have hq_cont : Continuous q := by
    have hf_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cosh (a * t)) :=
      Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
    exact (hf_smooth.continuous_iteratedDeriv n (mod_cast le_top)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
  refine ⟨q, hq_cont, ⟨a ^ n, fun x ↦ ?_⟩, fun x ↦ by
    dsimp [q]; rw [mul_left_comm, ← Real.exp_add]; simp⟩
  have h1 : Real.exp (a * x) ≤ Real.exp (a * |x|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) ha)
  have h2 : Real.exp (-(a * x)) ≤ Real.exp (a * |x|) :=
    Real.exp_le_exp.mpr (by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs x) ha)
  have hcosh : |Real.cosh (a * x)| ≤ Real.exp (a * |x|) := by
    rw [abs_of_pos (Real.cosh_pos _), Real.cosh_eq]; linarith
  have hsinh : |Real.sinh (a * x)| ≤ Real.exp (a * |x|) := by
    rw [Real.sinh_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine div_le_of_le_mul₀ zero_le_two (Real.exp_pos _).le ?_
    calc |Real.exp (a * x) - Real.exp (-(a * x))|
        ≤ |Real.exp (a * x)| + |Real.exp (-(a * x))| := abs_sub _ _
      _ = Real.exp (a * x) + Real.exp (-(a * x)) := by
          rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (a * |x|) * 2 := by linarith
  have hderiv_le : |iteratedDeriv n (fun t : ℝ ↦ Real.cosh (a * t)) x| ≤
      a ^ n * Real.exp (a * |x|) := by
    rw [hcs n x]; split_ifs
    · rw [abs_mul, abs_of_nonneg (pow_nonneg ha n)]
      exact mul_le_mul_of_nonneg_left hcosh (pow_nonneg ha n)
    · rw [abs_mul, abs_of_nonneg (pow_nonneg ha n)]
      exact mul_le_mul_of_nonneg_left hsinh (pow_nonneg ha n)
  dsimp [q]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |iteratedDeriv n (fun t : ℝ ↦ Real.cosh (a * t)) x| * Real.exp (-a * |x|)
      ≤ (a ^ n * Real.exp (a * |x|)) * Real.exp (-a * |x|) :=
        mul_le_mul_of_nonneg_right hderiv_le (Real.exp_pos _).le
    _ = a ^ n := by rw [mul_assoc, ← Real.exp_add]; simp

private lemma abs_integral_exp_abs_le {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_bnd : ∀ t : ℝ, |g t| ≤ M * Real.exp (a * |t|)) (x : ℝ) :
    |∫ t in (0 : ℝ)..x, g t| ≤ (M / a) * Real.exp (a * |x|) := by
  have hint_abs (u v : ℝ) : IntervalIntegrable (fun t : ℝ ↦ M * Real.exp (a * |t|)) volume u v :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_abs))).intervalIntegrable u v
  rcases le_or_gt 0 x with hx | hx
  · have hd (t : ℝ) : HasDerivAt (fun u : ℝ ↦ (M / a) * Real.exp (a * u))
        (M * Real.exp (a * t)) t :=
      (((hasDerivAt_id t).const_mul a).exp.const_mul (M / a)).congr_deriv
        (by simp; field_simp [ha.ne'])
    have hint_pos : IntervalIntegrable (fun t : ℝ ↦ M * Real.exp (a * t)) volume 0 x :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 x
    have hcongr : ∫ t in (0 : ℝ)..x, M * Real.exp (a * |t|) = (M / a) * (Real.exp (a * x) - 1) := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ M * Real.exp (a * t))
        (fun t ht ↦ by rw [uIcc_of_le hx] at ht; rw [abs_of_nonneg ht.1]),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint_pos]
      simp [mul_sub]
    have hle := (intervalIntegral.abs_integral_le_integral_abs hx).trans
      (intervalIntegral.integral_mono_on hx (hg_cont.abs.intervalIntegrable 0 x)
        (hint_abs 0 x) fun t _ ↦ hg_bnd t)
    rw [hcongr] at hle; rw [abs_of_nonneg hx]
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hM ha.le))
  · have hx0 : x ≤ 0 := hx.le
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ ↦ -(M / a) * Real.exp (-a * u))
        (M * Real.exp (-a * t)) t :=
      (((hasDerivAt_id t).const_mul (-a)).exp.const_mul (-(M / a))).congr_deriv
        (by simp; field_simp [ha.ne'])
    have hint_neg : IntervalIntegrable (fun t : ℝ ↦ M * Real.exp (-a * t)) volume x 0 :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable x 0
    have hcongr : ∫ t in x..(0 : ℝ), M * Real.exp (a * |t|) =
        (M / a) * (Real.exp (-a * x) - 1) := by
      rw [intervalIntegral.integral_congr (g := fun t ↦ M * Real.exp (-a * t))
        (fun t ht ↦ by dsimp; rw [uIcc_of_le hx0] at ht; rw [abs_of_nonpos ht.2, mul_neg, neg_mul]),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint_neg]
      simp [mul_sub]; ring
    rw [intervalIntegral.integral_symm x 0, abs_neg]
    have hle := (intervalIntegral.abs_integral_le_integral_abs hx0).trans
      (intervalIntegral.integral_mono_on hx0 (hg_cont.abs.intervalIntegrable x 0)
        (hint_abs x 0) fun t _ ↦ hg_bnd t)
    rw [hcongr] at hle; rw [abs_of_neg hx, mul_neg, ← neg_mul]
    exact hle.trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hM ha.le))

private lemma fold_exp_continuous_bounded_deriv {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∀ {b : ℝ → ℝ}, Continuous b → (∃ M : ℝ, ∀ x : ℝ, |b x| ≤ M) →
      ∃ f : ℝ → ℝ, Continuous f ∧ (∃ M' : ℝ, ∀ x : ℝ, |f x| ≤ M') ∧
        (Distribution.lineDerivCLM (1 : ℝ))^[k]
          (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * f x) volume ⊤) =
          Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * b x) volume ⊤ := by
  induction k with
  | zero => intro b hb hM; exact ⟨b, hb, hM, rfl⟩
  | succ k ih =>
    intro b hb ⟨M, hM⟩
    let M₀ : ℝ := max M 0
    have hM₀ : 0 ≤ M₀ := le_max_right _ _
    let g : ℝ → ℝ := fun t ↦ Real.exp (a * |t|) * b t
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hb
    let B : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
    have hB_deriv (x : ℝ) : HasDerivAt B (g x) x :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hg_cont.continuousAt
    have hB_cont : Continuous B := continuous_iff_continuousAt.mpr fun x ↦ (hB_deriv x).continuousAt
    let b₁ : ℝ → ℝ := fun x ↦ Real.exp (-a * |x|) * B x
    have hb₁_cont : Continuous b₁ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hB_cont
    have hg_bnd (t : ℝ) : |g t| ≤ M₀ * Real.exp (a * |t|) := by
      dsimp [g]; rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM t).trans (le_max_left M 0)) (Real.exp_pos _).le
    have hb₁_bnd (x : ℝ) : |b₁ x| ≤ M₀ / a := by
      dsimp [b₁]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-a * |x|) * |B x|
          ≤ Real.exp (-a * |x|) * ((M₀ / a) * Real.exp (a * |x|)) :=
            mul_le_mul_of_nonneg_left (abs_integral_exp_abs_le ha hM₀ hg_cont hg_bnd x)
              (Real.exp_pos _).le
        _ = M₀ / a := by rw [mul_left_comm, ← Real.exp_add]; simp
    have hstep : Distribution.lineDerivCLM (1 : ℝ)
        (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * b₁ x) volume ⊤) =
        Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤ := by
      have heq_B : (fun x : ℝ ↦ Real.exp (a * |x|) * b₁ x) = B := funext fun x ↦ by
        dsimp [b₁]; rw [← mul_assoc, ← Real.exp_add]; simp
      rw [heq_B]; ext φ
      rw [Distribution.lineDerivCLM_apply, Distribution.ofFun_apply
        (hB_cont.locallyIntegrable.locallyIntegrableOn _), Distribution.ofFun_apply
        (hg_cont.locallyIntegrable.locallyIntegrableOn _)]
      have hdφ : (fun x : ℝ ↦ (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) x) = deriv (φ : ℝ → ℝ) :=
        funext fun x ↦ TestFunction.lineDerivOp_one_apply_eq_deriv φ x
      have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := (φ : ℝ → ℝ)) (u' := deriv (φ : ℝ → ℝ)) (v := B) (v' := g)
        (fun x _ ↦ (φ.contDiff.differentiable (by simp) x).hasDerivAt)
        (fun x _ ↦ hB_deriv x)
        ((φ.continuous.mul hg_cont).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right)
        ((((TestFunction.lineDerivCLM ℝ (1 : ℝ) φ).continuous.mul hB_cont).congr
          (fun x ↦ congrArg (· * B x) (congrFun hdφ x))).integrable_of_hasCompactSupport
          φ.hasCompactSupport.deriv.mul_right)
        ((φ.continuous.mul hB_cont).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right)
      have hlhs : ∫ x : ℝ, (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ) x • B x =
          ∫ x : ℝ, deriv (φ : ℝ → ℝ) x * B x :=
        integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [smul_eq_mul, congrFun hdφ x])
      have hrhs : ∫ x : ℝ, φ x • g x = ∫ x : ℝ, φ x * g x :=
        integral_congr_ae (ae_of_all _ fun x ↦ smul_eq_mul _ _)
      rw [hlhs, hrhs, hibp]
    obtain ⟨f, hf_cont, hf_bnd, hfk⟩ := ih hb₁_cont ⟨M₀ / a, hb₁_bnd⟩
    exact ⟨f, hf_cont, hf_bnd, by rw [Function.iterate_succ_apply', hfk]; exact hstep⟩

private lemma exists_L2_rep_of_expDistribution (U : ExpDistribution ℝ) :
    ∃ (p : ℕ) (gVec : Fin (p + 2) → Lp ℝ 2 (volume : Measure ℝ)),
      ∀ (hw_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.cosh (((p + 1 : ℕ) : ℝ) * t))⁻¹))
        (ψ : 𝓓((⊤ : Opens ℝ), ℝ)),
        U (TestFunction.toPowerExpTestCLM 1 zero_le_one
          (TestFunction.smulLeftCLM hw_smooth ψ)) =
          ∑ j : Fin (p + 2), ∫ y : ℝ, gVec j y * deriv^[j.1] (ψ : ℝ → ℝ) y := by
  obtain ⟨s, C₀, -, hC₀⟩ := Seminorm.bound_of_continuous (PowerExpTest.withSeminorms (𝕜 := ℝ))
    ((normSeminorm ℝ ℝ).comp U.toLinearMap) (continuous_norm.comp U.continuous)
  let p : ℕ := s.sup id
  let a : ℝ := ((p + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hU_bnd (ψ : ExpTest ℝ) : |U ψ| ≤ (C₀ : ℝ) * PowerExpTest.seminorm ℝ 1 p ψ := by
    have h1 : |U ψ| ≤ (C₀ : ℝ) * (s.sup (powerExpTestSeminormFamily ℝ 1 ℝ)) ψ := by
      simpa [Seminorm.comp_apply, Real.norm_eq_abs, smul_apply, NNReal.smul_def,
        smul_eq_mul] using hC₀ ψ
    exact h1.trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le (apply_nonneg _ _)
      fun q hq ↦ by
        rw [powerExpTestSeminormFamily_apply]
        exact PowerExpTest.seminorm_mono (Finset.le_sup (f := id) hq) ψ) C₀.2)
  let w : ℝ → ℝ := fun t ↦ (Real.cosh (a * t))⁻¹
  have hw_smooth : ContDiff ℝ ∞ w :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv fun t ↦ (Real.cosh_pos _).ne'
  let W_test : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] ExpTest ℝ :=
    ((TestFunction.toPowerExpTestCLM 1 zero_le_one).comp
      (TestFunction.smulLeftCLM hw_smooth)).toLinearMap
  have hW_coe (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : ℝ) : W_test ψ x = w x * ψ x := by
    change (TestFunction.toPowerExpTestCLM 1 zero_le_one
      (TestFunction.smulLeftCLM hw_smooth ψ)) x = w x * ψ x
    rw [TestFunction.toPowerExpTestCLM_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul]
  choose C_w hC_w0 hC_w using fun k : ℕ ↦ inv_cosh_mul_iteratedDeriv_bound ha k
  let D : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ)
  have hD_pow (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (k : ℕ) :
      (D ^ k) ψ = (LineDeriv.lineDerivOp (1 : ℝ))^[k] ψ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg D ih
  let ι_comp (j : Fin (p + 2)) : 𝓓((⊤ : Opens ℝ), ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
    (TestFunction.ambientToLp 2 volume).comp (D ^ j.1)
  let H := PiLp 2 (fun _ : Fin (p + 2) ↦ Lp ℝ 2 (volume : Measure ℝ))
  let ι : 𝓓((⊤ : Opens ℝ), ℝ) →ₗ[ℝ] H :=
    { toFun ψ := WithLp.toLp 2 (fun j : Fin (p + 2) ↦ ι_comp j ψ)
      map_add' ψ₁ ψ₂ := PiLp.ext fun j ↦ (ι_comp j).map_add ψ₁ ψ₂
      map_smul' c ψ := PiLp.ext fun j ↦ (ι_comp j).map_smul c ψ }
  have hderiv_le (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {k : ℕ} (hk : k ≤ p) (x : ℝ) :
      |iteratedDeriv k (ψ : ℝ → ℝ) x| ≤ ‖ι ψ‖ := by
    let g := (D ^ k) ψ
    have hg_sq := testFunction_sq_le_L2_norm_sq g x
    have hg_coe : g x = iteratedDeriv k (ψ : ℝ → ℝ) x := by
      rw [iteratedDeriv_eq_iterate, ← TestFunction.coe_iterate_lineDerivOp_one ψ k, ← hD_pow ψ k]
    have hj1 : TestFunction.ambientToLp 2 volume g = ι ψ ⟨k, by omega⟩ := rfl
    have hj2 : TestFunction.ambientToLp 2 volume (∂_{(1 : ℝ)} g) = ι ψ ⟨k + 1, by omega⟩ := by
      change TestFunction.ambientToLp 2 volume (D ((D ^ k) ψ)) =
        TestFunction.ambientToLp 2 volume ((D ^ (k + 1)) ψ)
      rw [pow_succ']; rfl
    have hne : (⟨k, by omega⟩ : Fin (p + 2)) ≠ ⟨k + 1, by omega⟩ := fun h ↦
      absurd (congrArg Fin.val h) (Nat.ne_of_lt (Nat.lt_succ_self k))
    have hsum_sq : ‖ι ψ ⟨k, by omega⟩‖ ^ 2 + ‖ι ψ ⟨k + 1, by omega⟩‖ ^ 2 ≤ ‖ι ψ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ‖ι ψ ⟨k, by omega⟩‖ ^ 2 + ‖ι ψ ⟨k + 1, by omega⟩‖ ^ 2
          = ∑ j ∈ ({⟨k, by omega⟩, ⟨k + 1, by omega⟩} : Finset (Fin (p + 2))), ‖ι ψ j‖ ^ 2 := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ j : Fin (p + 2), ‖ι ψ j‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    rw [← hg_coe]
    have hsq_le : (g x) ^ 2 ≤ ‖ι ψ‖ ^ 2 := hg_sq.trans (by rw [hj1, hj2]; exact hsum_sq)
    exact (sq_le_sq.mp hsq_le).trans_eq (abs_of_nonneg (norm_nonneg (ι ψ)))
  let K_bnd : ℝ := ∑ q ∈ Finset.Iic p, ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * C_w i
  have hK_bnd : 0 ≤ K_bnd := Finset.sum_nonneg fun q _ ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC_w0 i)
  have hsem_le (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      PowerExpTest.seminorm ℝ 1 p (W_test ψ) ≤ K_bnd * ‖ι ψ‖ := by
    refine PowerExpTest.seminorm_le_bound ℝ p (W_test ψ) (mul_nonneg hK_bnd (norm_nonneg _))
      fun q hq x ↦ ?_
    have hwψ : (W_test ψ : ℝ → ℝ) = fun t ↦ w t * ψ t := funext (hW_coe ψ)
    rw [hwψ, Real.norm_eq_abs, Real.rpow_one]
    have hmul := iteratedDeriv_mul (hw_smooth.of_le (mod_cast le_top)).contDiffAt
      (ψ.contDiff.of_le (mod_cast le_top)).contDiffAt (n := q) (x := x)
    have hleib : |iteratedDeriv q (fun t ↦ w t * ψ t) x| ≤
        ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * |iteratedDeriv i w x| *
          |iteratedDeriv (q - i) ψ x| := by
      rw [show (fun t ↦ w t * ψ t) = w * (ψ : ℝ → ℝ) from rfl, hmul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hsum_term : ∑ i ∈ Finset.range (q + 1), Real.exp ((p : ℝ) * |x|) *
        ((q.choose i : ℝ) * |iteratedDeriv i w x| * |iteratedDeriv (q - i) ψ x|) ≤
        (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * C_w i) * ‖ι ψ‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hexp_le : Real.exp ((p : ℝ) * |x|) * |iteratedDeriv i w x| ≤ C_w i := by
        calc Real.exp ((p : ℝ) * |x|) * |iteratedDeriv i w x|
            ≤ Real.exp ((p : ℝ) * |x|) * (C_w i * Real.exp (-a * |x|)) :=
              mul_le_mul_of_nonneg_left (hC_w i x) (Real.exp_pos _).le
          _ = C_w i * Real.exp (-|x|) := by
              rw [mul_left_comm, ← Real.exp_add]; congr 2; dsimp [a]; push_cast; ring
          _ ≤ C_w i := mul_le_of_le_one_right (hC_w0 i)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x)))
      calc Real.exp ((p : ℝ) * |x|) *
            ((q.choose i : ℝ) * |iteratedDeriv i w x| * |iteratedDeriv (q - i) ψ x|)
          = (q.choose i : ℝ) * (Real.exp ((p : ℝ) * |x|) * |iteratedDeriv i w x|) *
              |iteratedDeriv (q - i) ψ x| := by ring
        _ ≤ (q.choose i : ℝ) * C_w i * ‖ι ψ‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _))
              (hderiv_le ψ ((Nat.sub_le q i).trans hq) x) (abs_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (hC_w0 i))
    have hsingle : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * C_w i ≤ K_bnd :=
      Finset.single_le_sum (f := fun r : ℕ ↦ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * C_w i)
        (fun r _ ↦ Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hC_w0 i))
        (Finset.mem_Iic.mpr hq)
    calc Real.exp ((p : ℝ) * |x|) * |iteratedDeriv q (fun t ↦ w t * ψ t) x|
        ≤ Real.exp ((p : ℝ) * |x|) * ∑ i ∈ Finset.range (q + 1),
            (q.choose i : ℝ) * |iteratedDeriv i w x| * |iteratedDeriv (q - i) ψ x| :=
          mul_le_mul_of_nonneg_left hleib (Real.exp_pos _).le
      _ = ∑ i ∈ Finset.range (q + 1), Real.exp ((p : ℝ) * |x|) *
            ((q.choose i : ℝ) * |iteratedDeriv i w x| * |iteratedDeriv (q - i) ψ x|) :=
          Finset.mul_sum _ _ _
      _ ≤ K_bnd * ‖ι ψ‖ := hsum_term.trans (mul_le_mul_of_nonneg_right hsingle (norm_nonneg _))
  have hU_H (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) : |U (W_test ψ)| ≤ ((C₀ : ℝ) * K_bnd) * ‖ι ψ‖ := by
    calc |U (W_test ψ)| ≤ (C₀ : ℝ) * PowerExpTest.seminorm ℝ 1 p (W_test ψ) := hU_bnd (W_test ψ)
      _ ≤ (C₀ : ℝ) * (K_bnd * ‖ι ψ‖) := mul_le_mul_of_nonneg_left (hsem_le ψ) C₀.2
      _ = ((C₀ : ℝ) * K_bnd) * ‖ι ψ‖ := (mul_assoc _ _ _).symm
  let M : Submodule ℝ H := LinearMap.range ι
  have hwd : ∀ ψ₁ ψ₂ : 𝓓((⊤ : Opens ℝ), ℝ), ι ψ₁ = ι ψ₂ → U (W_test ψ₁) = U (W_test ψ₂) :=
    fun ψ₁ ψ₂ hι ↦ by
      have hdiff : |U (W_test (ψ₁ - ψ₂))| ≤ ((C₀ : ℝ) * K_bnd) * ‖ι (ψ₁ - ψ₂)‖ := hU_H _
      rw [map_sub ι, hι, sub_self, norm_zero, mul_zero] at hdiff
      have h0 : U (W_test (ψ₁ - ψ₂)) = 0 :=
        le_antisymm (abs_le.mp hdiff).2 (by linarith [(abs_le.mp hdiff).1])
      rw [map_sub W_test, map_sub U, sub_eq_zero] at h0; exact h0
  let L₀_lin : M →ₗ[ℝ] ℝ :=
    { toFun v := U (W_test v.2.choose)
      map_add' v₁ v₂ := by
        have hι : ι (v₁ + v₂ : M).2.choose = ι (v₁.2.choose + v₂.2.choose) := by
          rw [map_add, v₁.2.choose_spec, v₂.2.choose_spec, (v₁ + v₂).2.choose_spec]; rfl
        rw [hwd _ _ hι, map_add W_test, map_add U]
      map_smul' c v := by
        have hι : ι (c • v : M).2.choose = ι (c • v.2.choose) := by
          rw [map_smul, v.2.choose_spec, (c • v).2.choose_spec]; rfl
        rw [hwd _ _ hι, map_smul W_test, map_smul U]; rfl }
  let L₀ : M →L[ℝ] ℝ := L₀_lin.mkContinuous ((C₀ : ℝ) * K_bnd) fun v ↦ by
    rw [Real.norm_eq_abs]
    change |U (W_test v.2.choose)| ≤ ((C₀ : ℝ) * K_bnd) * ‖(v : H)‖
    have hv : ‖ι v.2.choose‖ = ‖(v : H)‖ := congrArg norm v.2.choose_spec
    rw [← hv]; exact hU_H v.2.choose
  let e : M →L[ℝ] M.topologicalClosure :=
    { toLinearMap := Submodule.inclusion M.le_topologicalClosure
      cont := continuous_inclusion M.le_topologicalClosure }
  have he_dense : DenseRange e := by
    change DenseRange (Set.inclusion M.le_topologicalClosure)
    exact (denseRange_inclusion_iff M.le_topologicalClosure).mpr
      (by rw [Submodule.topologicalClosure_coe])
  have he_unif : IsUniformInducing e :=
    (isUniformEmbedding_subtype_val.isUniformInducing).of_comp_iff.mp
      isUniformEmbedding_subtype_val.isUniformInducing
  let _ : CompleteSpace M.topologicalClosure := M.isClosed_topologicalClosure.completeSpace_coe
  let L₂ : H →L[ℝ] ℝ := (L₀.extend e).comp M.topologicalClosure.orthogonalProjectionOnto
  have hL₂_ι (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) : L₂ (ι ψ) = U (W_test ψ) := by
    let v : M := ⟨ι ψ, ⟨ψ, rfl⟩⟩
    have hproj : M.topologicalClosure.orthogonalProjectionOnto (ι ψ) = e v := Subtype.ext (by
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr (M.le_topologicalClosure ⟨ψ, rfl⟩)]; rfl)
    change (L₀.extend e) (M.topologicalClosure.orthogonalProjectionOnto (ι ψ)) = U (W_test ψ)
    rw [hproj, L₀.extend_eq he_dense he_unif v]; exact hwd v.2.choose ψ v.2.choose_spec
  let gVec : H := (InnerProductSpace.toDual ℝ H).symm L₂
  refine ⟨p, fun j ↦ gVec j, fun hw_s ψ ↦ ?_⟩
  have hW_apply : TestFunction.toPowerExpTestCLM 1 zero_le_one
      (TestFunction.smulLeftCLM hw_s ψ) = W_test ψ := PowerExpTest.ext fun x ↦ by
    rw [hW_coe, TestFunction.toPowerExpTestCLM_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul]
  rw [hW_apply, ← hL₂_ι ψ,
    ← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := ι ψ) (y := L₂), PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change inner ℝ (gVec j) (TestFunction.ambientToLp 2 volume ((D ^ j.1) ψ)) = _
  rw [TestFunction.inner_ambientToLp]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm, hD_pow ψ j.1,
    TestFunction.coe_iterate_lineDerivOp_one]

/-- Forward direction of Sebastião e Silva's structure theorem: every `μ ∈ 𝒦'` has the form
`μ = ∂^r (exp (a * |x|) * f x)` for some `r : ℕ`, `a : ℝ`, and bounded continuous `f : ℝ → ℝ`. -/
theorem exists_iterated_lineDerivCLM_ofFun_of_isExpDistribution
    {μ : 𝓓'((⊤ : Opens ℝ), ℝ)} (hμ : IsExpDistribution μ) :
    ∃ (r : ℕ) (a : ℝ) (f : ℝ → ℝ), Continuous f ∧ (∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M) ∧
      μ = (Distribution.lineDerivCLM (1 : ℝ))^[r]
        (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * f x) volume ⊤) := by
  obtain ⟨U, hU⟩ := hμ
  obtain ⟨p, gVec, hgVec⟩ := exists_L2_rep_of_expDistribution U
  let a : ℝ := ((p + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hw_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.cosh (a * t))⁻¹) :=
    (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).inv fun t ↦ (Real.cosh_pos _).ne'
  let G (j : Fin (p + 2)) (x : ℝ) : ℝ :=
    (1 / 2 : ℝ) * ∫ y : ℝ, Real.exp (-|x - y|) * gVec j y
  have hG_cont (j : Fin (p + 2)) : Continuous (G j) := exp_green_kernel_continuous (gVec j)
  have hG_bnd (j : Fin (p + 2)) (x : ℝ) : |G j x| ≤ (1 / 2 : ℝ) * ‖gVec j‖ := by
    dsimp [G]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (exp_green_kernel_integrable (gVec j) x).2.1 (by norm_num)
  have hcosh_smooth : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.cosh (a * t)) :=
    Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)
  choose q hq_cont hq_bnd hq_eq using fun n : ℕ ↦ cosh_mul_iteratedDeriv_eq ha.le n
  let coeff (j : Fin (p + 2)) (m : ℕ) (x : ℝ) : ℝ :=
    (if m ≤ j.1 then (j.1.choose m : ℝ) * q (j.1 - m) x else 0) -
      (if m ≤ j.1 + 2 then ((j.1 + 2).choose m : ℝ) * q (j.1 + 2 - m) x else 0)
  let b (m : ℕ) (x : ℝ) : ℝ := ∑ j : Fin (p + 2), G j x * coeff j m x
  have hcoeff_cont (j : Fin (p + 2)) (m : ℕ) : Continuous (coeff j m) :=
    Continuous.sub (by split_ifs; exacts [continuous_const.mul (hq_cont _), continuous_const])
      (by split_ifs; exacts [continuous_const.mul (hq_cont _), continuous_const])
  have hb_cont (m : ℕ) : Continuous (b m) := by fun_prop
  have hb_bnd (m : ℕ) : ∃ M_m : ℝ, ∀ x : ℝ, |b m x| ≤ M_m := by
    choose Mq hMq using hq_bnd
    refine ⟨∑ j : Fin (p + 2), ((1 / 2 : ℝ) * ‖gVec j‖) *
        ((j.1.choose m : ℝ) * max (Mq (j.1 - m)) 0 +
          ((j.1 + 2).choose m : ℝ) * max (Mq (j.1 + 2 - m)) 0), fun x ↦ ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]; refine mul_le_mul (hG_bnd j x) ((abs_sub _ _).trans (add_le_add ?_ ?_))
      (abs_nonneg _) (by positivity)
    · split_ifs
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((hMq _ x).trans (le_max_left _ _)) (Nat.cast_nonneg _)
      · rw [abs_zero]; positivity
    · split_ifs
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((hMq _ x).trans (le_max_left _ _)) (Nat.cast_nonneg _)
      · rw [abs_zero]; positivity
  have hμ_sum (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
      μ φ = ∑ m ∈ Finset.range (p + 4),
        ∫ x : ℝ, (Real.exp (a * |x|) * b m x) * deriv^[m] (φ : ℝ → ℝ) x := by
    let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.smulLeftCLM hcosh_smooth φ
    have hW_eq : ∀ x : ℝ, (TestFunction.toPowerExpTestCLM 1 zero_le_one
        (TestFunction.smulLeftCLM hw_smooth ψ)) x = φ x := fun x ↦ by
      rw [TestFunction.toPowerExpTestCLM_apply, TestFunction.smulLeftCLM_apply, smul_eq_mul,
        show ψ x = Real.cosh (a * x) * φ x by
          rw [TestFunction.smulLeftCLM_apply, smul_eq_mul]]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.cosh_pos _).ne', one_mul]
    rw [← hU φ _ hW_eq, hgVec hw_smooth ψ]
    have hexp_k (k : ℕ) (hk : k ≤ p + 3) (x : ℝ) :
        deriv^[k] (ψ : ℝ → ℝ) x = ∑ m ∈ Finset.range (p + 4),
          Real.exp (a * |x|) * (if m ≤ k then (k.choose m : ℝ) * q (k - m) x else 0) *
            deriv^[m] (φ : ℝ → ℝ) x := by
      have hψ_fun : (ψ : ℝ → ℝ) = (φ : ℝ → ℝ) * (fun t : ℝ ↦ Real.cosh (a * t)) :=
        funext fun t ↦ by simp [ψ, TestFunction.smulLeftCLM_apply, mul_comm]
      rw [← iteratedDeriv_eq_iterate, hψ_fun, iteratedDeriv_mul
        (φ.contDiff.of_le (mod_cast le_top)).contDiffAt
        (hcosh_smooth.of_le (mod_cast le_top)).contDiffAt,
        ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ p + 4)) fun m _ hm_not ↦ by
          simp only [Finset.mem_range, not_lt] at hm_not; simp [not_le.mpr (by omega : k < m)]]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hmk : m ≤ k
      · rw [ite_eq_left hmk, hq_eq, iteratedDeriv_eq_iterate]; ring
      · rw [ite_eq_right hmk, Nat.choose_eq_zero_of_lt (not_le.mp hmk)]; simp
    have hint_term (j : Fin (p + 2)) (m : ℕ) : Integrable (fun x : ℝ ↦
        (G j x * Real.exp (a * |x|) * coeff j m x) * deriv^[m] (φ : ℝ → ℝ) x) volume := by
      have hm_supp : HasCompactSupport (fun x : ℝ ↦ deriv^[m] (φ : ℝ → ℝ) x) := by
        rw [← TestFunction.coe_iterate_lineDerivOp_one φ m]
        exact ((LineDeriv.lineDerivOp (1 : ℝ))^[m] φ).hasCompactSupport
      have hm_cont : Continuous (fun x : ℝ ↦ (G j x * Real.exp (a * |x|) * coeff j m x) *
          deriv^[m] (φ : ℝ → ℝ) x) := by
        refine ((hG_cont j).mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs)) |>.mul (hcoeff_cont j m)).mul ?_
        rw [← TestFunction.coe_iterate_lineDerivOp_one φ m]
        exact ((LineDeriv.lineDerivOp (1 : ℝ))^[m] φ).continuous
      exact hm_cont.integrable_of_hasCompactSupport hm_supp.mul_left
    have hterm_eq (j : Fin (p + 2)) :
        ∫ y : ℝ, gVec j y * deriv^[j.1] (ψ : ℝ → ℝ) y =
          ∑ m ∈ Finset.range (p + 4),
            ∫ x : ℝ, (G j x * Real.exp (a * |x|) * coeff j m x) *
              deriv^[m] (φ : ℝ → ℝ) x := by
      let h : 𝓓((⊤ : Opens ℝ), ℝ) := (LineDeriv.lineDerivOp (1 : ℝ))^[j.1] ψ
      have hh_coe : (h : ℝ → ℝ) = deriv^[j.1] (ψ : ℝ → ℝ) :=
        TestFunction.coe_iterate_lineDerivOp_one ψ j.1
      have hh2 (x : ℝ) : h x - deriv (deriv h) x =
          deriv^[j.1] (ψ : ℝ → ℝ) x - deriv^[j.1 + 2] (ψ : ℝ → ℝ) x := by
        rw [hh_coe]
        congr 1
        have hstep1 : deriv (deriv^[j.1] (ψ : ℝ → ℝ)) = deriv^[j.1 + 1] (ψ : ℝ → ℝ) :=
          (Function.iterate_succ_apply' deriv j.1 (ψ : ℝ → ℝ)).symm
        rw [hstep1]
        exact congrFun (Function.iterate_succ_apply' deriv (j.1 + 1) (ψ : ℝ → ℝ)).symm x
      have hpair := (exp_green_kernel_pairing (gVec j) h).symm
      have hlhs_h : ∫ y : ℝ, gVec j y * deriv^[j.1] (ψ : ℝ → ℝ) y = ∫ y : ℝ, gVec j y * h y :=
        integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hh_coe])
      rw [hlhs_h, hpair]
      have hrhs_h : ∫ x : ℝ, G j x * (h x - deriv (deriv h) x) =
          ∫ x : ℝ, ∑ m ∈ Finset.range (p + 4),
            (G j x * Real.exp (a * |x|) * coeff j m x) * deriv^[m] (φ : ℝ → ℝ) x :=
        integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only
          rw [hh2 x, hexp_k j.1 (by omega) x, hexp_k (j.1 + 2) (by omega) x,
            ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by dsimp [coeff]; ring)
      rw [hrhs_h]; exact integral_finset_sum_real _ fun m _ ↦ hint_term j m
    simp_rw [hterm_eq]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← integral_finset_sum_real _ fun j _ ↦ hint_term j m]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [b]; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let r : ℕ := p + 3
  have hfold (m : Fin (p + 4)) : ∃ f_m : ℝ → ℝ, Continuous f_m ∧
      (∃ M_m : ℝ, ∀ x : ℝ, |f_m x| ≤ M_m) ∧
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
        ((Distribution.lineDerivCLM (1 : ℝ))^[r]
          (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * f_m x) volume ⊤)) φ =
          ∫ x : ℝ, (Real.exp (a * |x|) * b m.1 x) * deriv^[m.1] (φ : ℝ → ℝ) x := by
    have hm_cont : Continuous (fun x : ℝ ↦ (-1 : ℝ) ^ m.1 * b m.1 x) :=
      continuous_const.mul (hb_cont m.1)
    obtain ⟨M_m, hM_m⟩ := hb_bnd m.1
    obtain ⟨f_m, hf_cont, hf_bnd, hfk⟩ := fold_exp_continuous_bounded_deriv ha (r - m.1) hm_cont
      ⟨M_m, fun x ↦ by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hM_m x⟩
    refine ⟨f_m, hf_cont, hf_bnd, fun φ ↦ ?_⟩
    have hr_sub : m.1 + (r - m.1) = r := Nat.add_sub_of_le (Nat.le_of_lt_succ m.2)
    have hiter : (Distribution.lineDerivCLM (1 : ℝ))^[r]
        (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * f_m x) volume ⊤) =
        (Distribution.lineDerivCLM (1 : ℝ))^[m.1] (Distribution.ofFun (⊤ : Opens ℝ)
          (fun x ↦ Real.exp (a * |x|) * ((-1 : ℝ) ^ m.1 * b m.1 x)) volume ⊤) := by
      conv_lhs => rw [← hr_sub]
      rw [Function.iterate_add_apply, hfk]
    rw [hiter]
    change ((LineDeriv.lineDerivOp (1 : ℝ))^[m.1]
      (Distribution.ofFun (⊤ : Opens ℝ)
        (fun x ↦ Real.exp (a * |x|) * ((-1 : ℝ) ^ m.1 * b m.1 x)) volume ⊤)) φ = _
    have hloc_bm : LocallyIntegrableOn
        (fun x : ℝ ↦ Real.exp (a * |x|) * ((-1 : ℝ) ^ m.1 * b m.1 x)) (⊤ : Opens ℝ) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        hm_cont).locallyIntegrable.locallyIntegrableOn _
    rw [Distribution.iterate_lineDerivOp_apply_apply, Distribution.ofFun_apply hloc_bm,
      smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [TestFunction.coe_iterate_lineDerivOp_one, smul_eq_mul]
    calc (-1 : ℝ) ^ m.1 * (deriv^[m.1] (φ : ℝ → ℝ) x *
          (Real.exp (a * |x|) * ((-1 : ℝ) ^ m.1 * b m.1 x)))
        = ((-1 : ℝ) ^ m.1 * (-1 : ℝ) ^ m.1) *
            ((Real.exp (a * |x|) * b m.1 x) * deriv^[m.1] (φ : ℝ → ℝ) x) := by ring
      _ = (Real.exp (a * |x|) * b m.1 x) * deriv^[m.1] (φ : ℝ → ℝ) x := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  choose f_seq hf_cont hf_bnd hf_eq using hfold
  let f : ℝ → ℝ := fun x ↦ ∑ m : Fin (p + 4), f_seq m x
  have hf_cont_sum : Continuous f := by fun_prop
  choose Mf hMf using hf_bnd
  refine ⟨r, a, f, hf_cont_sum, ⟨∑ m : Fin (p + 4), max (Mf m) 0, fun x ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
        (hMf m x).trans (le_max_left _ _))⟩, ?_⟩
  have hsum_ofFun : Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * f x) volume ⊤ =
      ∑ m : Fin (p + 4), Distribution.ofFun (⊤ : Opens ℝ)
        (fun x ↦ Real.exp (a * |x|) * f_seq m x) volume ⊤ := by
    ext φ
    have hloc_f : LocallyIntegrableOn (fun x : ℝ ↦ Real.exp (a * |x|) * f x) (⊤ : Opens ℝ) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        hf_cont_sum).locallyIntegrable.locallyIntegrableOn _
    have hloc_fm (m : Fin (p + 4)) : LocallyIntegrableOn
        (fun x : ℝ ↦ Real.exp (a * |x|) * f_seq m x) (⊤ : Opens ℝ) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        (hf_cont m)).locallyIntegrable.locallyIntegrableOn _
    rw [Distribution.ofFun_apply hloc_f, FunLike.coe_sum, Finset.sum_apply]
    simp_rw [Distribution.ofFun_apply (hloc_fm _)]
    rw [← integral_finset_sum_real Finset.univ
      (f := fun m x ↦ φ x • (Real.exp (a * |x|) * f_seq m x)) fun m _ ↦
        (φ.continuous.smul ((Real.continuous_exp.comp
          (continuous_const.mul continuous_abs)).mul (hf_cont m))).integrable_of_hasCompactSupport
          φ.hasCompactSupport.smul_right]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    rw [smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_eq_mul]
  have hiter_sum : (Distribution.lineDerivCLM (1 : ℝ))^[r]
      (∑ m : Fin (p + 4), Distribution.ofFun (⊤ : Opens ℝ)
        (fun x ↦ Real.exp (a * |x|) * f_seq m x) volume ⊤) =
      ∑ m : Fin (p + 4), (Distribution.lineDerivCLM (1 : ℝ))^[r]
        (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * f_seq m x) volume ⊤) := by
    have hlin : ∀ (k : ℕ) (F : Fin (p + 4) → 𝓓'((⊤ : Opens ℝ), ℝ)),
        (Distribution.lineDerivCLM (1 : ℝ))^[k] (∑ m : Fin (p + 4), F m) =
          ∑ m : Fin (p + 4), (Distribution.lineDerivCLM (1 : ℝ))^[k] (F m) := fun k F ↦ by
      induction k with
      | zero => rfl
      | succ k ih => simp_rw [Function.iterate_succ_apply', ih, map_sum]
    exact hlin r _
  rw [hsum_ofFun, hiter_sum]; ext φ
  rw [hμ_sum φ, FunLike.coe_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun m _ ↦ (hf_eq m φ).symm

/-- **Sebastião e Silva's Structure Theorem**: a real distribution `μ ∈ 𝓓'((⊤ : Opens ℝ), ℝ)`
belongs to `𝒦'` (`IsExpDistribution μ`) if and only if there exist `r : ℕ`, `a : ℝ`, and a
bounded continuous function `f : ℝ → ℝ` such that `μ = ∂^r (exp (a * |x|) * f x)`. -/
theorem isExpDistribution_iff_exists_iterated_lineDerivCLM_ofFun (μ : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsExpDistribution μ ↔
      ∃ (r : ℕ) (a : ℝ) (f : ℝ → ℝ), Continuous f ∧ (∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M) ∧
        μ = (Distribution.lineDerivCLM (1 : ℝ))^[r]
          (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * f x) volume ⊤) := by
  refine ⟨exists_iterated_lineDerivCLM_ofFun_of_isExpDistribution, ?_⟩
  rintro ⟨r, a, f, hf_cont, ⟨M, hf_bnd⟩, rfl⟩
  have hg_cont : Continuous (fun x ↦ Real.exp (a * |x|) * f x) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul hf_cont
  have hg_bnd (x : ℝ) : |Real.exp (a * |x|) * f x| ≤ max M 0 * Real.exp (a * |x| ^ (1 : ℝ)) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hf_bnd x).trans (le_max_left M 0)) (Real.exp_pos _).le
  have h0 : IsExpDistribution
      (Distribution.ofFun (⊤ : Opens ℝ) (fun x ↦ Real.exp (a * |x|) * f x) volume ⊤) :=
    isPowerExpDistribution_of_locallyIntegrable_exp_bound zero_lt_one hg_cont.locallyIntegrable
      hg_bnd
  induction r with
  | zero => exact h0
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact ih.lineDerivOp

end StructureTheorem

end Distribution

end
