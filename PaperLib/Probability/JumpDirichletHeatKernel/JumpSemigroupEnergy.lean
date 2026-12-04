module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Killed Jump Semigroups and Approximating Dirichlet Forms

Semigroup $L^2$ contraction, convexity and monotonicity of the approximating Dirichlet forms
$\mathcal{E}^D_h(f, g) = h^{-1} \int_D f(x)(g(x) - P^D_h g(x))\,dx$, and strong $L^2$ continuity
as $t \downarrow 0$ for any pure-jump Hunt heat-kernel system `IsJumpHuntHeatKernel`.

## Main declarations

* `ProbabilityTheory.killedSemigroupOp`, `ProbabilityTheory.approxDirichletForm`: killed transition
  semigroup $P^D_t f(x) = \int_D p_D(D, t, x, y) f(y)\,dy$ and approximating Dirichlet form.
* `ProbabilityTheory.approxDirichletForm_antitone`,
  `ProbabilityTheory.approxDirichletForm_killedSemigroup_le`: semigroup convexity and energy
  monotonicity bounds $\mathcal{E}^D_h(P^D_s f, P^D_s f) \le (2s)^{-1} \|f\|_{L^2(D)}^2$.
* `ProbabilityTheory.tendsto_killedSemigroup_l2_of_lipschitz`,
  `ProbabilityTheory.tendsto_ambientSemigroup_l2_indicator`: strong $L^2$ continuity as
  $t \downarrow 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Killed Semigroup Operator and $L^2$ Contraction / Convexity -/

section KilledSemigroup

/-- Killed transition semigroup $(P^D_t f)(x) = \int_D p_D(D, t, x, y) f(y)\,dy$ for $t > 0$,
and $f(x)$ for $t \le 0$. -/
noncomputable def killedSemigroupOp {d : ℕ}
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if t ≤ 0 then f x else ∫ y in D, pD D t x y * f y

/-- Approximating Dirichlet form $\mathcal{E}^D_h(f, g) = h^{-1}\int_D f(x)(g(x) - P^D_h g(x))\,dx$.
-/
noncomputable def approxDirichletForm {d : ℕ}
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  h⁻¹ * ∫ x in D, f x * (g x - killedSemigroupOp pD D h g x)

lemma killedSemigroup_of_pos {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ} (ht : 0 < t)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    killedSemigroupOp pD D t f x = ∫ y in D, pD D t x y * f y := by
  simp [killedSemigroupOp, not_le.mpr ht]

lemma killedSemigroup_zero {d : ℕ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    killedSemigroupOp pD D 0 f = f := by
  ext x; simp [killedSemigroupOp]

private lemma measurable_pD_slice {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D p volume) (t : ℝ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p t q.1 q.2) :=
  hp.measurable.comp ((measurable_const (a := t)).prodMk measurable_id)

lemma measurable_killedSemigroup {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) (t : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (killedSemigroupOp pD D t f) := by
  change Measurable (fun x ↦ if t ≤ 0 then f x else ∫ y in D, pD D t x y * f y)
  by_cases ht : t ≤ 0
  · simpa only [ht, ↓reduceIte] using hf
  · simp only [ht, ↓reduceIte]
    exact (((measurable_pD_slice hp t).mul (hf.comp measurable_snd)).stronglyMeasurable
      ).integral_prod_right.measurable

lemma integrableOn_pD_mul_of_sq_integrableOn {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun y ↦ f y ^ 2) D volume) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ p t x y * f y) D volume := by
  have hp2 : IntegrableOn (fun y ↦ p t x y ^ 2) D volume := by
    refine (hp.integrableOn_mul ht ht x x).congr (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [hp.symm ht y x, sq]
  have hm : Measurable (fun y ↦ p t x y * f y) :=
    ((measurable_pD_slice hp t).comp (measurable_const.prodMk measurable_id)).mul hf_meas
  refine (hp2.add hf2).mono' hm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg ht x y)]
  have h1 : (p t x y - |f y|) ^ 2 = p t x y ^ 2 - 2 * (p t x y * |f y|) + f y ^ 2 := by
    rw [sub_sq, sq_abs]; ring
  nlinarith [sq_nonneg (p t x y - |f y|), h1]

lemma integrableOn_prod_mul_pD {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D p volume) {t : ℝ} (ht : 0 < t)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f q.1 * g q.2 * p t q.1 q.2) (D ×ˢ D) (volume.prod volume) := by
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f q.1 * g q.2 * p t q.1 q.2) :=
    ((hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).mul (measurable_pD_slice hp t)
  rw [IntegrableOn, ← Measure.prod_restrict]
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hpt : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖f q.1 * g q.2 * p t q.1 q.2‖ₑ ≤
        ENNReal.ofReal (f q.1 ^ 2 * p t q.1 q.2) + ENNReal.ofReal (g q.2 ^ 2 * p t q.1 q.2) := by
    intro q
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (hp.nonneg ht _ _))
      (mul_nonneg (sq_nonneg _) (hp.nonneg ht _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hp.nonneg ht q.1 q.2)]
    have h1 : (|f q.1| - |g q.2|) ^ 2 = f q.1 ^ 2 - 2 * (|f q.1| * |g q.2|) + g q.2 ^ 2 := by
      rw [sub_sq, sq_abs, sq_abs]; ring
    have h2 : |f q.1| * |g q.2| ≤ f q.1 ^ 2 + g q.2 ^ 2 := by
      nlinarith [sq_nonneg (|f q.1| - |g q.2|), h1]
    have := mul_le_mul_of_nonneg_right h2 (hp.nonneg ht q.1 q.2)
    linarith
  have hm1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (f q.1 ^ 2 * p t q.1 q.2)) :=
    ENNReal.measurable_ofReal.comp
      (((hf_meas.comp measurable_fst).pow_const 2).mul (measurable_pD_slice hp t))
  have hm2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (g q.2 ^ 2 * p t q.1 q.2)) :=
    ENNReal.measurable_ofReal.comp
      (((hg_meas.comp measurable_snd).pow_const 2).mul (measurable_pD_slice hp t))
  have hI1 : ∫⁻ q, ENNReal.ofReal (f q.1 ^ 2 * p t q.1 q.2)
      ∂((volume.restrict D).prod (volume.restrict D)) < ⊤ := by
    rw [lintegral_prod _ hm1.aemeasurable]
    have hle : ∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal (f x ^ 2 * p t x y) ≤
        ∫⁻ x in D, ENNReal.ofReal (f x ^ 2) := by
      refine lintegral_mono fun x ↦ ?_
      simp_rw [ENNReal.ofReal_mul (sq_nonneg (f x))]
      have hmy : Measurable (fun y ↦ ENNReal.ofReal (p t x y)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_pD_slice hp t).comp (measurable_const.prodMk measurable_id))
      rw [lintegral_const_mul _ hmy,
        ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht x)
          (ae_of_all _ fun y ↦ hp.nonneg ht x y)]
      calc ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (∫ y in D, p t x y)
          ≤ ENNReal.ofReal (f x ^ 2) * 1 := by
            gcongr; exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one ht x)
        _ = ENNReal.ofReal (f x ^ 2) := mul_one _
    exact hle.trans_lt (by
      rw [← ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_lt_top)
  have hI2 : ∫⁻ q, ENNReal.ofReal (g q.2 ^ 2 * p t q.1 q.2)
      ∂((volume.restrict D).prod (volume.restrict D)) < ⊤ := by
    rw [lintegral_prod_symm _ hm2.aemeasurable]
    have hle : ∫⁻ y in D, ∫⁻ x in D, ENNReal.ofReal (g y ^ 2 * p t x y) ≤
        ∫⁻ y in D, ENNReal.ofReal (g y ^ 2) := by
      refine lintegral_mono fun y ↦ ?_
      simp_rw [hp.symm ht _ y, ENNReal.ofReal_mul (sq_nonneg (g y))]
      have hmx : Measurable (fun x ↦ ENNReal.ofReal (p t y x)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_pD_slice hp t).comp (measurable_const.prodMk measurable_id))
      rw [lintegral_const_mul _ hmx,
        ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht y)
          (ae_of_all _ fun x ↦ hp.nonneg ht y x)]
      calc ENNReal.ofReal (g y ^ 2) * ENNReal.ofReal (∫ x in D, p t y x)
          ≤ ENNReal.ofReal (g y ^ 2) * 1 := by
            gcongr; exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one ht y)
        _ = ENNReal.ofReal (g y ^ 2) := mul_one _
    exact hle.trans_lt (by
      rw [← ofReal_integral_eq_lintegral_ofReal hg2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_lt_top)
  calc ∫⁻ q, ‖f q.1 * g q.2 * p t q.1 q.2‖ₑ ∂((volume.restrict D).prod (volume.restrict D))
      ≤ ∫⁻ q, (ENNReal.ofReal (f q.1 ^ 2 * p t q.1 q.2) +
          ENNReal.ofReal (g q.2 ^ 2 * p t q.1 q.2))
          ∂((volume.restrict D).prod (volume.restrict D)) := lintegral_mono hpt
    _ = _ + _ := lintegral_add_left hm1 _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hI1, hI2⟩

lemma killedSemigroup_l2_contraction {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) {t : ℝ} (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume) :
    IntegrableOn (fun x ↦ killedSemigroupOp pD D t f x ^ 2) D volume ∧
      ∫ x in D, killedSemigroupOp pD D t f x ^ 2 ≤ ∫ x in D, f x ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa only [killedSemigroup_zero] using ⟨hf2, le_rfl⟩
  have hprod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t q.1 q.2 * f q.2 ^ 2) ((volume.restrict D).prod (volume.restrict D)) := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pD D t q.1 q.2 * f q.2 ^ 2) :=
      (measurable_pD_slice hp t).mul ((hf_meas.comp measurable_snd).pow_const 2)
    have hm_enn : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (pD D t q.1 q.2 * f q.2 ^ 2)) := ENNReal.measurable_ofReal.comp hm
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖pD D t q.1 q.2 * f q.2 ^ 2‖ₑ) =
        fun q ↦ ENNReal.ofReal (pD D t q.1 q.2 * f q.2 ^ 2) := by
      ext q
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (hp.nonneg ht_pos _ _) (sq_nonneg _))]
    rw [hEq, lintegral_prod_symm _ hm_enn.aemeasurable]
    have hle : ∫⁻ y in D, ∫⁻ x in D, ENNReal.ofReal (pD D t x y * f y ^ 2) ≤
        ∫⁻ y in D, ENNReal.ofReal (f y ^ 2) := by
      refine lintegral_mono fun y ↦ ?_
      simp_rw [hp.symm ht_pos _ y, mul_comm (pD D t y _) (f y ^ 2),
        ENNReal.ofReal_mul (sq_nonneg (f y))]
      have hmx : Measurable (fun x ↦ ENNReal.ofReal (pD D t y x)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_pD_slice hp t).comp (measurable_const.prodMk measurable_id))
      rw [lintegral_const_mul _ hmx,
        ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht_pos y)
          (ae_of_all _ fun x ↦ hp.nonneg ht_pos y x)]
      calc ENNReal.ofReal (f y ^ 2) * ENNReal.ofReal (∫ x in D, pD D t y x)
          ≤ ENNReal.ofReal (f y ^ 2) * 1 := by
            gcongr; exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one ht_pos y)
        _ = ENNReal.ofReal (f y ^ 2) := mul_one _
    exact hle.trans_lt (by
      rw [← ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_lt_top)
  have hae_int : ∀ᵐ x ∂(volume.restrict D),
      Integrable (fun y ↦ pD D t x y * f y ^ 2) (volume.restrict D) :=
    hprod.prod_right_ae
  have hdom_int : Integrable (fun x ↦ ∫ y in D, pD D t x y * f y ^ 2) (volume.restrict D) :=
    hprod.integral_prod_left
  have hpt_ae : ∀ᵐ x ∂(volume.restrict D),
      killedSemigroupOp pD D t f x ^ 2 ≤ ∫ y in D, pD D t x y * f y ^ 2 := by
    filter_upwards [hae_int] with x hx_int
    rw [killedSemigroup_of_pos ht_pos]
    have hsp_m : Measurable (fun y ↦ Real.sqrt (pD D t x y)) :=
      Real.continuous_sqrt.measurable.comp
        ((measurable_pD_slice hp t).comp (measurable_const.prodMk measurable_id))
    have ha : MemLp (fun y ↦ Real.sqrt (pD D t x y)) 2 (volume.restrict D) := by
      rw [memLp_two_iff_integrable_sq hsp_m.aestronglyMeasurable]
      refine (hp.integrableOn ht_pos x).congr (ae_of_all _ fun y ↦ ?_)
      exact (Real.sq_sqrt (hp.nonneg ht_pos x y)).symm
    have hbm : Measurable (fun y ↦ Real.sqrt (pD D t x y) * f y) := hsp_m.mul hf_meas
    have hb : MemLp (fun y ↦ Real.sqrt (pD D t x y) * f y) 2 (volume.restrict D) := by
      rw [memLp_two_iff_integrable_sq hbm.aestronglyMeasurable]
      refine hx_int.congr (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [mul_pow, Real.sq_sqrt (hp.nonneg ht_pos x y)]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ha hb
    have h1 : (∫ y in D, Real.sqrt (pD D t x y) * (Real.sqrt (pD D t x y) * f y)) =
        ∫ y in D, pD D t x y * f y := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [← mul_assoc, Real.mul_self_sqrt (hp.nonneg ht_pos x y)]
    have h2 : (∫ y in D, Real.sqrt (pD D t x y) ^ 2) = survivalProb (pD D) D t x volume := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ Real.sq_sqrt (hp.nonneg ht_pos x y))
    have h3 : (∫ y in D, (Real.sqrt (pD D t x y) * f y) ^ 2) =
        ∫ y in D, pD D t x y * f y ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only; rw [mul_pow, Real.sq_sqrt (hp.nonneg ht_pos x y)]
    rw [h1, h2, h3] at hcs
    exact hcs.trans (mul_le_of_le_one_left
      (integral_nonneg fun y ↦ mul_nonneg (hp.nonneg ht_pos x y) (sq_nonneg _))
      (hp.survivalProb_le_one ht_pos x))
  have hsq_int : IntegrableOn (fun x ↦ killedSemigroupOp pD D t f x ^ 2) D volume :=
    hdom_int.mono' ((measurable_killedSemigroup hp t hf_meas).pow_const 2).aestronglyMeasurable
      (hpt_ae.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  refine ⟨hsq_int, ?_⟩
  calc ∫ x in D, killedSemigroupOp pD D t f x ^ 2
      ≤ ∫ x in D, ∫ y in D, pD D t x y * f y ^ 2 := integral_mono_ae hsq_int hdom_int hpt_ae
    _ = ∫ y in D, ∫ x in D, pD D t x y * f y ^ 2 := integral_integral_swap hprod
    _ = ∫ y in D, survivalProb (pD D) D t y volume * f y ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [survivalProb_apply, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht_pos x y])
    _ ≤ ∫ y in D, f y ^ 2 := by
        have hmul_int :
            IntegrableOn (fun y ↦ survivalProb (pD D) D t y volume * f y ^ 2) D volume := by
          have h1 := hprod.integral_prod_right
          refine h1.congr (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [survivalProb_apply, ← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht_pos x y])
        refine integral_mono hmul_int hf2 fun y ↦
          mul_le_of_le_one_left (sq_nonneg _) (hp.survivalProb_le_one ht_pos y)

lemma killedSemigroup_l1_contraction {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) {t : ℝ} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf1 : IntegrableOn f D volume) :
    IntegrableOn (killedSemigroupOp pD D t f) D volume ∧
      ∫ x in D, |killedSemigroupOp pD D t f x| ≤ ∫ x in D, |f x| := by
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t q.1 q.2 * |f q.2|) :=
    (measurable_pD_slice hp t).mul (continuous_abs.measurable.comp (hf_meas.comp measurable_snd))
  have hm_enn : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (pD D t q.1 q.2 * |f q.2|)) := ENNReal.measurable_ofReal.comp hm
  have hprod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D t q.1 q.2 * |f q.2|) ((volume.restrict D).prod (volume.restrict D)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖pD D t q.1 q.2 * |f q.2|‖ₑ) = fun q ↦ ENNReal.ofReal (pD D t q.1 q.2 * |f q.2|) := by
      ext q
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hp.nonneg ht _ _) (abs_nonneg _))]
    rw [hEq, lintegral_prod_symm _ hm_enn.aemeasurable]
    have hle : ∫⁻ y in D, ∫⁻ x in D, ENNReal.ofReal (pD D t x y * |f y|) ≤
        ∫⁻ y in D, ENNReal.ofReal |f y| := by
      refine lintegral_mono fun y ↦ ?_
      simp_rw [hp.symm ht _ y, mul_comm (pD D t y _) |f y|, ENNReal.ofReal_mul (abs_nonneg (f y))]
      have hmx : Measurable (fun x ↦ ENNReal.ofReal (pD D t y x)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_pD_slice hp t).comp (measurable_const.prodMk measurable_id))
      rw [lintegral_const_mul _ hmx,
        ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn ht y)
          (ae_of_all _ fun x ↦ hp.nonneg ht y x)]
      calc ENNReal.ofReal |f y| * ENNReal.ofReal (∫ x in D, pD D t y x)
          ≤ ENNReal.ofReal |f y| * 1 := by
            gcongr; exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one ht y)
        _ = ENNReal.ofReal |f y| := mul_one _
    exact hle.trans_lt (by
      rw [← ofReal_integral_eq_lintegral_ofReal hf1.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact ENNReal.ofReal_lt_top)
  have hdom : Integrable (fun x ↦ ∫ y in D, pD D t x y * |f y|) (volume.restrict D) :=
    hprod.integral_prod_left
  have hpt : ∀ x, |killedSemigroupOp pD D t f x| ≤ ∫ y in D, pD D t x y * |f y| := fun x ↦ by
    rw [killedSemigroup_of_pos ht]
    calc |∫ y in D, pD D t x y * f y|
        ≤ ∫ y in D, |pD D t x y * f y| := abs_integral_le_integral_abs
      _ = ∫ y in D, pD D t x y * |f y| :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [abs_mul, abs_of_nonneg (hp.nonneg ht x y)])
  have hint : IntegrableOn (killedSemigroupOp pD D t f) D volume :=
    hdom.mono' (measurable_killedSemigroup hp t hf_meas).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hpt x)
  refine ⟨hint, ?_⟩
  calc ∫ x in D, |killedSemigroupOp pD D t f x|
      ≤ ∫ x in D, ∫ y in D, pD D t x y * |f y| := integral_mono hint.abs hdom hpt
    _ = ∫ y in D, ∫ x in D, pD D t x y * |f y| := integral_integral_swap hprod
    _ = ∫ y in D, survivalProb (pD D) D t y volume * |f y| := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [survivalProb_apply, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht x y])
    _ ≤ ∫ y in D, |f y| := by
        have hmul : IntegrableOn (fun y ↦ survivalProb (pD D) D t y volume * |f y|) D volume := by
          refine hprod.integral_prod_right.congr (ae_of_all _ fun y ↦ ?_)
          dsimp only; rw [survivalProb_apply, ← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht x y])
        exact integral_mono hmul hf1.abs fun y ↦
          mul_le_of_le_one_left (abs_nonneg _) (hp.survivalProb_le_one ht y)

lemma killedSemigroup_symm {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) {t : ℝ} (ht : 0 ≤ t)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    ∫ x in D, f x * killedSemigroupOp pD D t g x =
      ∫ x in D, killedSemigroupOp pD D t f x * g x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [killedSemigroup_zero]
  have hprod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f q.1 * g q.2 * pD D t q.1 q.2) ((volume.restrict D).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    exact integrableOn_prod_mul_pD hp ht_pos hf_meas hg_meas hf2 hg2
  calc ∫ x in D, f x * killedSemigroupOp pD D t g x
      = ∫ x in D, ∫ y in D, f x * g y * pD D t x y := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [killedSemigroup_of_pos ht_pos, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    _ = ∫ y in D, ∫ x in D, f x * g y * pD D t x y := integral_integral_swap hprod
    _ = ∫ y in D, killedSemigroupOp pD D t f y * g y := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [killedSemigroup_of_pos ht_pos, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm ht_pos x y]; ring)

lemma killedSemigroup_add {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume) (x : EuclideanSpace ℝ (Fin d)) :
    killedSemigroupOp pD D s (killedSemigroupOp pD D t f) x =
      killedSemigroupOp pD D (s + t) f x := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp [killedSemigroup_zero]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [killedSemigroup_zero]
  rw [killedSemigroup_of_pos hs_pos, killedSemigroup_of_pos (add_pos hs_pos ht_pos)]
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D s x q.1 * pD D t q.1 q.2 * f q.2) :=
    (((measurable_pD_slice hp s).comp (measurable_const.prodMk measurable_fst)).mul
      (measurable_pD_slice hp t)).mul (hf_meas.comp measurable_snd)
  have hm_abs : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (pD D s x q.1 * pD D t q.1 q.2 * |f q.2|)) :=
    ENNReal.measurable_ofReal.comp
      ((((measurable_pD_slice hp s).comp (measurable_const.prodMk measurable_fst)).mul
        (measurable_pD_slice hp t)).mul
        (continuous_abs.measurable.comp (hf_meas.comp measurable_snd)))
  have hprod : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      pD D s x q.1 * pD D t q.1 q.2 * f q.2) ((volume.restrict D).prod (volume.restrict D)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖pD D s x q.1 * pD D t q.1 q.2 * f q.2‖ₑ) =
        fun q ↦ ENNReal.ofReal (pD D s x q.1 * pD D t q.1 q.2 * |f q.2|) := by
      ext q
      rw [Real.eNorm_eq_ofReal_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (hp.nonneg hs_pos _ _) (hp.nonneg ht_pos _ _))]
    rw [hEq, lintegral_prod_symm _ hm_abs.aemeasurable]
    have hinner : ∀ y, ∫⁻ z in D, ENNReal.ofReal (pD D s x z * pD D t z y * |f y|) =
        ENNReal.ofReal (pD D (s + t) x y * |f y|) := fun y ↦ by
      simp_rw [mul_comm (pD D s x _ * pD D t _ y) |f y|, ENNReal.ofReal_mul (abs_nonneg (f y))]
      have hmz : Measurable (fun z ↦ ENNReal.ofReal (pD D s x z * pD D t z y)) :=
        ENNReal.measurable_ofReal.comp
          (((measurable_pD_slice hp s).comp (measurable_const.prodMk measurable_id)).mul
            ((measurable_pD_slice hp t).comp (measurable_id.prodMk measurable_const)))
      rw [lintegral_const_mul _ hmz,
        ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn_mul hs_pos ht_pos x y)
          (ae_of_all _ fun z ↦ mul_nonneg (hp.nonneg hs_pos x z) (hp.nonneg ht_pos z y)),
        ← hp.chapmanKolmogorov hs_pos ht_pos x y, mul_comm,
        ← ENNReal.ofReal_mul (hp.nonneg (add_pos hs_pos ht_pos) x y)]
    simp_rw [hinner]
    have hint := (integrableOn_pD_mul_of_sq_integrableOn hp (add_pos hs_pos ht_pos)
      hf_meas hf2 x).abs
    have hEq2 : ∫⁻ y in D, ENNReal.ofReal (pD D (s + t) x y * |f y|) =
        ENNReal.ofReal (∫ y in D, |pD D (s + t) x y * f y|) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
      refine lintegral_congr fun y ↦ ?_
      rw [abs_mul, abs_of_nonneg (hp.nonneg (add_pos hs_pos ht_pos) x y)]
    rw [hEq2]; exact ENNReal.ofReal_lt_top
  calc ∫ z in D, pD D s x z * killedSemigroupOp pD D t f z
      = ∫ z in D, ∫ y in D, pD D s x z * pD D t z y * f y := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [killedSemigroup_of_pos ht_pos, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    _ = ∫ y in D, ∫ z in D, pD D s x z * pD D t z y * f y := integral_integral_swap hprod
    _ = ∫ y in D, pD D (s + t) x y * f y := by
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only; rw [integral_mul_const, hp.chapmanKolmogorov hs_pos ht_pos x y]

/-- Elementary convexity criterion: every antitone midpoint-convex function on $[0, \infty)$ is
convex on $[0, \infty)$. -/
private lemma convexOn_Ici_zero_of_antitone_midpoint {φ : ℝ → ℝ}
    (hanti : AntitoneOn φ (Ici (0 : ℝ)))
    (hmid : ∀ x ≥ 0, ∀ y ≥ 0, φ ((x + y) / 2) ≤ (φ x + φ y) / 2) :
    ConvexOn ℝ (Ici (0 : ℝ)) φ := by
  have hdyadic : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n → ∀ a ≥ 0, ∀ b ≥ 0,
      φ ((1 - (k : ℝ) / (2 : ℝ) ^ n) * a + ((k : ℝ) / (2 : ℝ) ^ n) * b) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * φ a + ((k : ℝ) / (2 : ℝ) ^ n) * φ b := by
    intro n
    induction n with
    | zero =>
      intro k hk a _ b _
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk a ha b hb
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      by_cases heven : Even k
      · obtain ⟨m, rfl⟩ := heven
        have hm : m ≤ 2 ^ n := by omega
        have hrat : ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n := by
          push_cast; rw [pow_succ]; field_simp [h2pos.ne']; ring
        rw [hrat]; exact ih m hm a ha b hb
      · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
        obtain ⟨m, rfl⟩ := hodd
        have hm1 : m ≤ 2 ^ n := by omega
        have hm2 : m + 1 ≤ 2 ^ n := by omega
        let t₁ : ℝ := (m : ℝ) / (2 : ℝ) ^ n
        let t₂ : ℝ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have ht₁_mem : 0 ≤ t₁ ∧ t₁ ≤ 1 :=
          ⟨by positivity, (div_le_one h2pos).mpr (by exact_mod_cast hm1)⟩
        have ht₂_mem : 0 ≤ t₂ ∧ t₂ ≤ 1 :=
          ⟨by positivity, (div_le_one h2pos).mpr (by exact_mod_cast hm2)⟩
        have hx1 : 0 ≤ (1 - t₁) * a + t₁ * b := by nlinarith
        have hx2 : 0 ≤ (1 - t₂) * a + t₂ * b := by nlinarith
        have hmid_x : (1 - ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) * a +
            (((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) * b =
            (((1 - t₁) * a + t₁ * b) + ((1 - t₂) * a + t₂ * b)) / 2 := by
          dsimp only [t₁, t₂]; push_cast; rw [pow_succ]; field_simp [h2pos.ne']; ring
        have hmid_rhs : (((1 - t₁) * φ a + t₁ * φ b) + ((1 - t₂) * φ a + t₂ * φ b)) / 2 =
            (1 - ((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) * φ a +
              (((2 * m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) * φ b := by
          dsimp only [t₁, t₂]; push_cast; rw [pow_succ]; field_simp [h2pos.ne']; ring
        rw [hmid_x]
        calc φ ((((1 - t₁) * a + t₁ * b) + ((1 - t₂) * a + t₂ * b)) / 2)
            ≤ (φ ((1 - t₁) * a + t₁ * b) + φ ((1 - t₂) * a + t₂ * b)) / 2 := hmid _ hx1 _ hx2
          _ ≤ (((1 - t₁) * φ a + t₁ * φ b) + ((1 - t₂) * φ a + t₂ * φ b)) / 2 := by
              linarith [ih m hm1 a ha b hb, ih (m + 1) hm2 a ha b hb]
          _ = _ := hmid_rhs
  refine ⟨convex_Ici 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hu_eq : u = 1 - v := by linarith
  subst hu_eq
  have hv_le1 : v ≤ 1 := by linarith
  suffices hord : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ t ∈ Icc (0 : ℝ) 1,
      φ ((1 - t) * a + t * b) ≤ (1 - t) * φ a + t * φ b by
    rcases le_total x y with hxy | hyx
    · simpa only [smul_eq_mul] using hord x y hx hxy v ⟨hv, hv_le1⟩
    · have := hord y x hy hyx (1 - v) ⟨by linarith, by linarith⟩
      simpa only [smul_eq_mul, sub_sub_cancel, add_comm] using this
  intro a b ha hab t ht
  have hle_seq : ∀ n : ℕ, φ ((1 - t) * a + t * b) ≤
      (1 - (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n) * φ a +
        ((Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n) * φ b := fun n ↦ by
    let k : ℕ := Nat.floor (t * (2 : ℝ) ^ n)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hk_le_real : (k : ℝ) ≤ t * (2 : ℝ) ^ n := Nat.floor_le (mul_nonneg ht.1 h2pos.le)
    have hk_le : k ≤ 2 ^ n := by
      have : (k : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        push_cast; exact hk_le_real.trans (mul_le_of_le_one_left h2pos.le ht.2)
      exact_mod_cast this
    have hq_le : (k : ℝ) / (2 : ℝ) ^ n ≤ t := (div_le_iff₀ h2pos).mpr hk_le_real
    have hq_nn : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
    have hq_le1 : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := hq_le.trans ht.2
    have harg_le : (1 - (k : ℝ) / (2 : ℝ) ^ n) * a + ((k : ℝ) / (2 : ℝ) ^ n) * b ≤
        (1 - t) * a + t * b := by nlinarith
    have harg_nn : 0 ≤ (1 - (k : ℝ) / (2 : ℝ) ^ n) * a + ((k : ℝ) / (2 : ℝ) ^ n) * b := by
      nlinarith
    have harg2_nn : 0 ≤ (1 - t) * a + t * b := by nlinarith [ht.1, ht.2]
    exact (hanti harg_nn harg2_nn harg_le).trans (hdyadic n k hk_le a ha b (ha.trans hab))
  have htend_q : Tendsto (fun n : ℕ ↦ (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)
      atTop (nhds t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun n : ℕ ↦ t - ((1 / 2 : ℝ) ^ n)) (h := fun _ ↦ t) ?_ tendsto_const_nhds ?_ ?_
    · simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    · intro n
      dsimp only
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hlt : t * (2 : ℝ) ^ n - 1 < (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) :=
        (Nat.sub_one_lt_floor _).trans_le le_rfl
      rw [one_div, inv_pow, le_div_iff₀ h2pos, sub_mul, inv_mul_cancel₀ h2pos.ne']
      exact hlt.le
    · intro n
      dsimp only
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      exact (div_le_iff₀ h2pos).mpr (Nat.floor_le (mul_nonneg ht.1 h2pos.le))
  have htend_rhs : Tendsto (fun n : ℕ ↦
      (1 - (Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n) * φ a +
        ((Nat.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n) * φ b)
      atTop (nhds ((1 - t) * φ a + t * φ b)) :=
    ((tendsto_const_nhds.sub htend_q).mul_const (φ a)).add (htend_q.mul_const (φ b))
  exact ge_of_tendsto htend_rhs (Eventually.of_forall hle_seq)

/-- The semigroup quadratic form $t \mapsto \langle f, P^D_t f \rangle_{L^2(D)}$ is nonnegative,
antitone, and convex on $[0, \infty)$ for every $f \in L^2(D)$. -/
theorem convexOn_semigroup_inner {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume) :
    let φ : ℝ → ℝ := fun t ↦ ∫ x in D, f x * killedSemigroupOp pD D t f x
    (∀ t ≥ 0, 0 ≤ φ t) ∧ AntitoneOn φ (Ici (0 : ℝ)) ∧ ConvexOn ℝ (Ici (0 : ℝ)) φ := by
  intro φ
  have hhalf : ∀ t ≥ 0, φ t = ∫ x in D, killedSemigroupOp pD D (t / 2) f x ^ 2 := fun t ht ↦ by
    dsimp only [φ]
    have hadd : killedSemigroupOp pD D t f =
        killedSemigroupOp pD D (t / 2) (killedSemigroupOp pD D (t / 2) f) := by
      ext x; rw [killedSemigroup_add hp (by linarith) (by linarith) hf_meas hf2 x, add_halves]
    rw [hadd, killedSemigroup_symm hp (by linarith) hf_meas
      (measurable_killedSemigroup hp (t / 2) hf_meas) hf2
      (killedSemigroup_l2_contraction hp (by linarith) hf_meas hf2).1]
    simp_rw [sq]
  have hnn : ∀ t ≥ 0, 0 ≤ φ t := fun t ht ↦ by
    rw [hhalf t ht]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hanti : AntitoneOn φ (Ici (0 : ℝ)) := fun s hs t ht hst ↦ by
    rw [mem_Ici] at hs ht
    rw [hhalf s hs, hhalf t ht]
    have hdiff : 0 ≤ (t - s) / 2 := by linarith
    have hcomp : killedSemigroupOp pD D (t / 2) f =
        killedSemigroupOp pD D ((t - s) / 2) (killedSemigroupOp pD D (s / 2) f) := by
      ext x
      rw [killedSemigroup_add hp hdiff (by linarith) hf_meas hf2 x]
      congr 1; ring
    rw [hcomp]
    exact (killedSemigroup_l2_contraction hp hdiff (measurable_killedSemigroup hp (s / 2) hf_meas)
      (killedSemigroup_l2_contraction hp (by linarith) hf_meas hf2).1).2
  have hmid : ∀ s ≥ 0, ∀ t ≥ 0, φ ((s + t) / 2) ≤ (φ s + φ t) / 2 := fun s hs t ht ↦ by
    have hcomp : killedSemigroupOp pD D ((s + t) / 2) f =
        killedSemigroupOp pD D (s / 2) (killedSemigroupOp pD D (t / 2) f) := by
      ext x
      rw [killedSemigroup_add hp (by linarith) (by linarith) hf_meas hf2 x]
      congr 1; ring
    have hs2 := killedSemigroup_l2_contraction hp (by linarith : 0 ≤ s / 2) hf_meas hf2
    have ht2 := killedSemigroup_l2_contraction hp (by linarith : 0 ≤ t / 2) hf_meas hf2
    have hsymm : φ ((s + t) / 2) =
        ∫ x in D, killedSemigroupOp pD D (s / 2) f x * killedSemigroupOp pD D (t / 2) f x := by
      dsimp only [φ]
      rw [hcomp, killedSemigroup_symm hp (by linarith) hf_meas
        (measurable_killedSemigroup hp (t / 2) hf_meas) hf2 ht2.1]
    have hmul_int : IntegrableOn
        (fun x ↦ killedSemigroupOp pD D (s / 2) f x * killedSemigroupOp pD D (t / 2) f x)
        D volume := by
      refine (hs2.1.add ht2.1).mono'
        ((measurable_killedSemigroup hp (s / 2) hf_meas).mul
          (measurable_killedSemigroup hp (t / 2) hf_meas)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|killedSemigroupOp pD D (s / 2) f x| -
        |killedSemigroupOp pD D (t / 2) f x|),
        sq_abs (killedSemigroupOp pD D (s / 2) f x), sq_abs (killedSemigroupOp pD D (t / 2) f x)]
    rw [hsymm, hhalf s hs, hhalf t ht, ← integral_add hs2.1 ht2.1, ← integral_div]
    refine integral_mono hmul_int ((hs2.1.add ht2.1).div_const 2) fun x ↦ ?_
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (killedSemigroupOp pD D (s / 2) f x - killedSemigroupOp pD D (t / 2) f x)]
  exact ⟨hnn, hanti, convexOn_Ici_zero_of_antitone_midpoint hanti hmid⟩

end KilledSemigroup

/-! ### 2. Approximating Dirichlet Form Properties and Strong $L^2$ Continuity -/

section ApproxDirichletForm

lemma integrableOn_mul_killedSemigroup {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) {t : ℝ} (ht : 0 ≤ t)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    IntegrableOn (fun x ↦ f x * killedSemigroupOp pD D t g x) D volume := by
  have hP2 := (killedSemigroup_l2_contraction hp ht hg_meas hg2).1
  refine (hf2.add hP2).mono'
    (hf_meas.mul (measurable_killedSemigroup hp t hg_meas)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |killedSemigroupOp pD D t g x|),
    sq_abs (f x), sq_abs (killedSemigroupOp pD D t g x)]

lemma integrableOn_mul_of_sq {E : Type*} [MeasurableSpace E] {μ : Measure E} {D : Set E}
    {f g : E → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D μ) (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D μ) :
    IntegrableOn (fun x ↦ f x * g x) D μ := by
  refine (hf2.add hg2).mono' (hf_meas.mul hg_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]

lemma approxDirichletForm_eq_sub {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) {h : ℝ} (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    approxDirichletForm pD D h f g =
      h⁻¹ * ((∫ x in D, f x * g x) - ∫ x in D, f x * killedSemigroupOp pD D h g x) := by
  dsimp only [approxDirichletForm]
  congr 1
  rw [← integral_sub (integrableOn_mul_of_sq hf_meas hg_meas hf2 hg2)
    (integrableOn_mul_killedSemigroup hp hh.le hf_meas hg_meas hf2 hg2)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

lemma approxDirichletForm_symm {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) {h : ℝ} (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    (hg2 : IntegrableOn (fun x ↦ g x ^ 2) D volume) :
    approxDirichletForm pD D h f g = approxDirichletForm pD D h g f := by
  rw [approxDirichletForm_eq_sub hp hh hf_meas hg_meas hf2 hg2,
    approxDirichletForm_eq_sub hp hh hg_meas hf_meas hg2 hf2,
    killedSemigroup_symm hp hh.le hf_meas hg_meas hf2 hg2]
  congr 1
  · congr 1
    · exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
    · exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

lemma approxDirichletForm_self_nonneg {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume) :
    0 ≤ approxDirichletForm pD D h f f := by
  rw [approxDirichletForm_eq_sub hp hh hf_meas hf_meas hf2 hf2]
  have hanti := (convexOn_semigroup_inner hp hf_meas hf2).2.1
  have hle : ∫ x in D, f x * killedSemigroupOp pD D h f x ≤ ∫ x in D, f x * f x := by
    simpa only [killedSemigroup_zero] using hanti le_rfl hh.le hh.le
  exact mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr hle)

/-- Monotonicity of $h \mapsto \mathcal{E}^D_h(f, f)$ on $(0, \infty)$: smaller step $h$ gives
larger approximating Dirichlet energy. -/
theorem approxDirichletForm_antitone {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) :
    approxDirichletForm pD D h₂ f f ≤ approxDirichletForm pD D h₁ f f := by
  have hh₂ : 0 < h₂ := hh₁.trans_le hle
  rw [approxDirichletForm_eq_sub hp hh₁ hf_meas hf_meas hf2 hf2,
    approxDirichletForm_eq_sub hp hh₂ hf_meas hf_meas hf2 hf2]
  have hconv := (convexOn_semigroup_inner hp hf_meas hf2).2.2
  have hsec := hconv.secant_mono (a := 0) (x := h₁) (y := h₂) le_rfl hh₁.le hh₂.le
    hh₁.ne' hh₂.ne' hle
  simp only [sub_zero, killedSemigroup_zero] at hsec
  rw [div_eq_inv_mul, div_eq_inv_mul] at hsec
  linarith

/-- Semigroup regularization energy bound: for every $s > 0$ and $h > 0$,
$\mathcal{E}^D_h(P^D_s f, P^D_s f) \le (2 s)^{-1}\int_D f^2$. -/
theorem approxDirichletForm_killedSemigroup_le {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume)
    {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    approxDirichletForm pD D h (killedSemigroupOp pD D s f) (killedSemigroupOp pD D s f) ≤
      (2 * s)⁻¹ * ∫ x in D, f x ^ 2 := by
  have hP := killedSemigroup_l2_contraction hp hs.le hf_meas hf2
  have hPm := measurable_killedSemigroup hp s hf_meas
  rw [approxDirichletForm_eq_sub hp hh hPm hPm hP.1 hP.1]
  have h2s : ∫ x in D, killedSemigroupOp pD D s f x * killedSemigroupOp pD D s f x =
      ∫ x in D, f x * killedSemigroupOp pD D (2 * s) f x := by
    have hcomp : killedSemigroupOp pD D (2 * s) f =
        killedSemigroupOp pD D s (killedSemigroupOp pD D s f) := by
      ext x; rw [killedSemigroup_add hp hs.le hs.le hf_meas hf2 x, two_mul]
    rw [hcomp, killedSemigroup_symm hp hs.le hf_meas hPm hf2 hP.1]
  have h2sh : ∫ x in D, killedSemigroupOp pD D s f x *
        killedSemigroupOp pD D h (killedSemigroupOp pD D s f) x =
      ∫ x in D, f x * killedSemigroupOp pD D (2 * s + h) f x := by
    have h1 : killedSemigroupOp pD D h (killedSemigroupOp pD D s f) =
        killedSemigroupOp pD D (h + s) f := by
      ext x; exact killedSemigroup_add hp hh.le hs.le hf_meas hf2 x
    have h2 : killedSemigroupOp pD D (2 * s + h) f =
        killedSemigroupOp pD D s (killedSemigroupOp pD D (h + s) f) := by
      ext x
      rw [killedSemigroup_add hp hs.le (by linarith) hf_meas hf2 x]
      congr 1; ring
    rw [h1, h2, killedSemigroup_symm hp hs.le hf_meas
      (measurable_killedSemigroup hp (h + s) hf_meas) hf2
      (killedSemigroup_l2_contraction hp (by linarith) hf_meas hf2).1]
  rw [h2s, h2sh]
  obtain ⟨hnn, _, hconv⟩ := convexOn_semigroup_inner hp hf_meas hf2
  have hslope := hconv.slope_mono_adjacent (x := 0) (y := 2 * s) (z := 2 * s + h)
    le_rfl (show (0 : ℝ) ≤ 2 * s + h by linarith) (by linarith) (by linarith)
  simp only [sub_zero, add_sub_cancel_left, killedSemigroup_zero] at hslope
  have hle1 : ((∫ x in D, f x * killedSemigroupOp pD D (2 * s) f x) -
      ∫ x in D, f x * killedSemigroupOp pD D (2 * s + h) f x) / h ≤
      ((∫ x in D, f x * f x) - ∫ x in D, f x * killedSemigroupOp pD D (2 * s) f x) / (2 * s) := by
    have hneg := neg_le_neg hslope
    have hL : -(((∫ x in D, f x * killedSemigroupOp pD D (2 * s + h) f x) -
        ∫ x in D, f x * killedSemigroupOp pD D (2 * s) f x) / h) =
        ((∫ x in D, f x * killedSemigroupOp pD D (2 * s) f x) -
          ∫ x in D, f x * killedSemigroupOp pD D (2 * s + h) f x) / h := by ring
    have hR : -(((∫ x in D, f x * killedSemigroupOp pD D (2 * s) f x) -
        ∫ x in D, f x * f x) / (2 * s)) =
        ((∫ x in D, f x * f x) - ∫ x in D, f x * killedSemigroupOp pD D (2 * s) f x) / (2 * s) := by
      ring
    linarith
  have hle2 : ((∫ x in D, f x * f x) - ∫ x in D, f x * killedSemigroupOp pD D (2 * s) f x) /
      (2 * s) ≤ (∫ x in D, f x ^ 2) / (2 * s) := by
    have hsq : ∫ x in D, f x * f x = ∫ x in D, f x ^ 2 := by simp_rw [sq]
    rw [hsq]
    exact div_le_div_of_nonneg_right (sub_le_self _ (hnn (2 * s) (by linarith))) (by linarith)
  have htot := hle1.trans hle2
  rw [div_eq_inv_mul, div_eq_inv_mul] at htot
  exact htot

/-- Jump-energy lower bound for the approximating form:
$\frac{1}{2 h}\iint_{D \times D} (f(x) - f(y))^2 p_D(D, h, x, y)\,dy\,dx \le \mathcal{E}^D_h(f, f)$.
-/
theorem half_jump_integral_le_approxDirichletForm {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsSymmetricSubMarkovDensity D (pD D) volume) {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume) :
    (2 * h)⁻¹ * ∫ q in D ×ˢ D, (f q.1 - f q.2) ^ 2 * pD D h q.1 q.2 ∂(volume.prod volume) ≤
      approxDirichletForm pD D h f f := by
  have hprod_ff : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f q.1 * f q.2 * pD D h q.1 q.2) ((volume.restrict D).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict]
    exact integrableOn_prod_mul_pD hp hh hf_meas hf_meas hf2 hf2
  have hprod_x2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f q.1 ^ 2 * pD D h q.1 q.2) ((volume.restrict D).prod (volume.restrict D)) := by
    have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f q.1 ^ 2 * pD D h q.1 q.2) :=
      ((hf_meas.comp measurable_fst).pow_const 2).mul (measurable_pD_slice hp h)
    have hm_enn : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (f q.1 ^ 2 * pD D h q.1 q.2)) := ENNReal.measurable_ofReal.comp hm
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖f q.1 ^ 2 * pD D h q.1 q.2‖ₑ) = fun q ↦ ENNReal.ofReal (f q.1 ^ 2 * pD D h q.1 q.2) := by
      ext q
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hp.nonneg hh _ _))]
    rw [hEq, lintegral_prod _ hm_enn.aemeasurable]
    have hle : ∫⁻ x in D, ∫⁻ y in D, ENNReal.ofReal (f x ^ 2 * pD D h x y) ≤
        ∫⁻ x in D, ENNReal.ofReal (f x ^ 2) := by
      refine lintegral_mono fun x ↦ ?_
      simp_rw [ENNReal.ofReal_mul (sq_nonneg (f x))]
      have hmy : Measurable (fun y ↦ ENNReal.ofReal (pD D h x y)) :=
        ENNReal.measurable_ofReal.comp
          ((measurable_pD_slice hp h).comp (measurable_const.prodMk measurable_id))
      rw [lintegral_const_mul _ hmy,
        ← ofReal_integral_eq_lintegral_ofReal (hp.integrableOn hh x)
          (ae_of_all _ fun y ↦ hp.nonneg hh x y)]
      calc ENNReal.ofReal (f x ^ 2) * ENNReal.ofReal (∫ y in D, pD D h x y)
          ≤ ENNReal.ofReal (f x ^ 2) * 1 := by
            gcongr; exact ENNReal.ofReal_le_one.mpr (hp.survivalProb_le_one hh x)
        _ = ENNReal.ofReal (f x ^ 2) := mul_one _
    exact hle.trans_lt (by
      rw [← ofReal_integral_eq_lintegral_ofReal hf2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_lt_top)
  have hprod_y2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f q.2 ^ 2 * pD D h q.1 q.2) ((volume.restrict D).prod (volume.restrict D)) := by
    have hsw : Integrable ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f q.1 ^ 2 * pD D h q.1 q.2) ∘ Prod.swap)
        ((volume.restrict D).prod (volume.restrict D)) :=
      ((Measure.measurePreserving_swap (μ := volume.restrict D)
        (ν := volume.restrict D)).integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hprod_x2
    refine hsw.congr (ae_of_all _ fun q ↦ ?_)
    dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hp.symm hh q.2 q.1]
  have hIx : ∫ q in D ×ˢ D, f q.1 ^ 2 * pD D h q.1 q.2 ∂(volume.prod volume) ≤
      ∫ x in D, f x ^ 2 := by
    rw [← Measure.prod_restrict, integral_prod _ hprod_x2]
    have hdom : IntegrableOn (fun x ↦ f x ^ 2 * survivalProb (pD D) D h x volume) D volume := by
      refine hprod_x2.integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [survivalProb_apply, integral_const_mul]
    have hEq : ∫ x in D, ∫ y in D, f x ^ 2 * pD D h x y =
        ∫ x in D, f x ^ 2 * survivalProb (pD D) D h x volume :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [survivalProb_apply, integral_const_mul])
    rw [hEq]
    exact integral_mono hdom hf2 fun x ↦
      mul_le_of_le_one_right (sq_nonneg _) (hp.survivalProb_le_one hh x)
  have hIy : ∫ q in D ×ˢ D, f q.2 ^ 2 * pD D h q.1 q.2 ∂(volume.prod volume) =
      ∫ q in D ×ˢ D, f q.1 ^ 2 * pD D h q.1 q.2 ∂(volume.prod volume) := by
    rw [← Measure.prod_restrict, integral_prod_symm _ hprod_y2, integral_prod _ hprod_x2]
    exact integral_congr_ae (ae_of_all _ fun y ↦
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hp.symm hh x y]))
  have hIxy : ∫ q in D ×ˢ D, f q.1 * f q.2 * pD D h q.1 q.2 ∂(volume.prod volume) =
      ∫ x in D, f x * killedSemigroupOp pD D h f x := by
    rw [← Measure.prod_restrict, integral_prod _ hprod_ff]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [killedSemigroup_of_pos hh, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hexpand : ∫ q in D ×ˢ D, (f q.1 - f q.2) ^ 2 * pD D h q.1 q.2 ∂(volume.prod volume) =
      (∫ q in D ×ˢ D, f q.1 ^ 2 * pD D h q.1 q.2 ∂(volume.prod volume)) +
      (∫ q in D ×ˢ D, f q.2 ^ 2 * pD D h q.1 q.2 ∂(volume.prod volume)) -
      2 * (∫ q in D ×ˢ D, f q.1 * f q.2 * pD D h q.1 q.2 ∂(volume.prod volume)) := by
    have hadd : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f q.1 ^ 2 * pD D h q.1 q.2 + f q.2 ^ 2 * pD D h q.1 q.2)
        ((volume.restrict D).prod (volume.restrict D)) := hprod_x2.add hprod_y2
    rw [← Measure.prod_restrict, ← integral_const_mul, ← integral_add hprod_x2 hprod_y2,
      ← integral_sub hadd (hprod_ff.const_mul 2)]
    exact integral_congr_ae (ae_of_all _ fun q ↦ by dsimp only; ring)
  rw [hexpand, hIy, hIxy, approxDirichletForm_eq_sub hp hh hf_meas hf_meas hf2 hf2]
  have hsq : ∫ x in D, f x * f x = ∫ x in D, f x ^ 2 := by simp_rw [sq]
  rw [hsq, mul_inv]
  have hh_inv : 0 < h⁻¹ := inv_pos.mpr hh
  nlinarith

/-- For compactly supported Lipschitz $f$ in $D$, $\mathcal{E}^D_h(f, f) \le
\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(f, f)$ for every $h > 0$, and
$\|P^D_h f - f\|_{L^2(D)}^2 \le \frac{h}{2}\mathcal{E}_{\mathbb{R}^d}(f, f)$. -/
theorem approxDirichletForm_le_half_dirichletForm_of_lipschitz {d : ℕ} {β : ℝ≥0∞} {α : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K_f : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_supp : HasCompactSupport f) (hf_lip : LipschitzWith K_f f) (hf_D : tsupport f ⊆ D) :
    (∀ h > 0, approxDirichletForm pD D h f f ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f) ∧
    (∀ h > 0, ∫ x in D, (killedSemigroupOp pD D h f x - f x) ^ 2 ≤
      h * ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f)) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hf_cont : Continuous f := hf_lip.continuous
  have hf_meas : Measurable f := hf_cont.measurable
  have hf2 : IntegrableOn (fun x ↦ f x ^ 2) D volume :=
    ((hf_cont.pow 2).integrable_of_hasCompactSupport
      (hf_supp.comp_left (zero_pow two_ne_zero))).integrableOn
  have hlim := hsys.tendsto_dirichletForm hD hf_supp hf_supp hf_lip hf_lip hf_D hf_D
  have hlim' : Tendsto (fun t : ℝ ↦ approxDirichletForm pD D t f f)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [approxDirichletForm]
    simp_rw [killedSemigroup_of_pos ht]
  have hle_form : ∀ h > 0, approxDirichletForm pD D h f f ≤
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f := fun h hh ↦ by
    have hge : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        approxDirichletForm pD D h f f ≤ approxDirichletForm pD D t f f := by
      filter_upwards [Ioo_mem_nhdsGT hh] with t ht
      exact approxDirichletForm_antitone hp hf_meas hf2 ht.1 ht.2.le
    exact ge_of_tendsto hlim' hge
  refine ⟨hle_form, fun h hh ↦ ?_⟩
  have hP := killedSemigroup_l2_contraction hp hh.le hf_meas hf2
  have hPm := measurable_killedSemigroup hp h hf_meas
  have hmul := integrableOn_mul_killedSemigroup hp hh.le hf_meas hf_meas hf2 hf2
  have hexp : ∫ x in D, (killedSemigroupOp pD D h f x - f x) ^ 2 =
      (∫ x in D, killedSemigroupOp pD D h f x ^ 2) -
        2 * (∫ x in D, f x * killedSemigroupOp pD D h f x) + ∫ x in D, f x ^ 2 := by
    have hsub_int : IntegrableOn
        (fun x ↦ killedSemigroupOp pD D h f x ^ 2 - 2 * (f x * killedSemigroupOp pD D h f x))
        D volume := hP.1.sub (hmul.const_mul 2)
    rw [← integral_const_mul, ← integral_sub hP.1 (hmul.const_mul 2), ← integral_add hsub_int hf2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; ring)
  have hP_le : ∫ x in D, killedSemigroupOp pD D h f x ^ 2 ≤
      ∫ x in D, f x * killedSemigroupOp pD D h f x := by
    have hanti := (convexOn_semigroup_inner hp hf_meas hf2).2.1
    have h2 : ∫ x in D, killedSemigroupOp pD D h f x ^ 2 =
        ∫ x in D, f x * killedSemigroupOp pD D (2 * h) f x := by
      have hcomp : killedSemigroupOp pD D (2 * h) f =
          killedSemigroupOp pD D h (killedSemigroupOp pD D h f) := by
        ext x; rw [killedSemigroup_add hp hh.le hh.le hf_meas hf2 x, two_mul]
      rw [hcomp, killedSemigroup_symm hp hh.le hf_meas hPm hf2 hP.1]
      simp_rw [sq]
    rw [h2]
    exact hanti (show (0 : ℝ) ≤ h from hh.le) (show (0 : ℝ) ≤ 2 * h by linarith) (by linarith)
  have hsub_le : (∫ x in D, f x ^ 2) - ∫ x in D, f x * killedSemigroupOp pD D h f x ≤
      h * ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f) := by
    have h1 := hle_form h hh
    rw [approxDirichletForm_eq_sub hp hh hf_meas hf_meas hf2 hf2] at h1
    have hsq : ∫ x in D, f x * f x = ∫ x in D, f x ^ 2 := by simp_rw [sq]
    rw [hsq, ← div_eq_inv_mul, div_le_iff₀ hh] at h1
    linarith
  linarith

/-- Strong $L^2(D)$ continuity of $P^D_t f \to f$ for compactly supported Lipschitz $f$ in $D$. -/
theorem tendsto_killedSemigroup_l2_of_lipschitz {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K_f : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_supp : HasCompactSupport f) (hf_lip : LipschitzWith K_f f) (hf_D : tsupport f ⊆ D) :
    Tendsto (fun t : ℝ ↦ ∫ x in D, (killedSemigroupOp pD D t f x - f x) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hbd := (approxDirichletForm_le_half_dirichletForm_of_lipschitz hsys hD
    hf_supp hf_lip hf_D).2
  let C : ℝ := (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ f f
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun t : ℝ ↦ t * C) (nhdsWithin 0 (Ioi 0)) (nhds 0) by
      simpa only [id_eq, zero_mul] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
          (continuousAt_id (x := (0 : ℝ)))).mul_const C)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hbd t ht

/-- Compactly supported Lipschitz $L^2$ approximation of any finite-measure indicator
$\mathbf{1}_F$ on $\mathbb{R}^d$ ($d \ge 1$). -/
private lemma exists_lipschitz_l2_approx_indicator {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF_meas : MeasurableSet F) (hF_fin : volume F ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K_φ : ℝ≥0) (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      HasCompactSupport φ ∧ LipschitzWith K_φ φ ∧
      ∫ x, (φ x - F.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 < ε := by
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨K, hKF, hK_comp, hFK_lt⟩ := hF_meas.exists_isCompact_sdiff_lt hF_fin hε2
  obtain ⟨U₀, hFU₀, hU₀_open, hU₀_fin, hU₀F_lt⟩ := hF_meas.exists_isOpen_sdiff_lt hF_fin hε2
  by_cases hKne : K.Nonempty
  · obtain ⟨R, hK_ball⟩ := hK_comp.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    let R' : ℝ := max R 1
    have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hK_ball' : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R' :=
      hK_ball.trans (Metric.ball_subset_ball (le_max_left _ _))
    let U : Set (EuclideanSpace ℝ (Fin d)) := U₀ ∩ Metric.ball 0 R'
    have hU_open : IsOpen U := hU₀_open.inter Metric.isOpen_ball
    have hKU : K ⊆ U := subset_inter (hKF.trans hFU₀) hK_ball'
    have hUc_ne : Uᶜ.Nonempty := by
      refine ⟨EuclideanSpace.single ⟨0, hd⟩ R', fun hmem ↦ ?_⟩
      have hb := Metric.mem_ball.mp hmem.2
      rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg hR'_pos.le] at hb
      exact lt_irrefl R' hb
    have hg_lip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist x Uᶜ) :=
      Metric.lipschitz_infDist_pt Uᶜ
    obtain ⟨x_min, hx_min_K, hx_min⟩ := hK_comp.exists_isMinOn hKne hg_lip.continuous.continuousOn
    let δ : ℝ := Metric.infDist x_min Uᶜ
    have hδ_pos : 0 < δ :=
      (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp fun h ↦ h (hKU hx_min_K)
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ min 1 (δ⁻¹ * Metric.infDist x Uᶜ)
    have hφ_lip : LipschitzWith ⟨δ⁻¹, inv_nonneg.mpr hδ_pos.le⟩ φ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      dsimp only [φ, NNReal.coe_mk]
      have h1 : |min (1 : ℝ) (δ⁻¹ * Metric.infDist x Uᶜ) -
          min (1 : ℝ) (δ⁻¹ * Metric.infDist y Uᶜ)| ≤
          |δ⁻¹ * Metric.infDist x Uᶜ - δ⁻¹ * Metric.infDist y Uᶜ| :=
        abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
      calc dist (min 1 (δ⁻¹ * Metric.infDist x Uᶜ)) (min 1 (δ⁻¹ * Metric.infDist y Uᶜ))
          = |min 1 (δ⁻¹ * Metric.infDist x Uᶜ) - min 1 (δ⁻¹ * Metric.infDist y Uᶜ)| :=
            Real.dist_eq _ _
        _ ≤ |δ⁻¹ * Metric.infDist x Uᶜ - δ⁻¹ * Metric.infDist y Uᶜ| := h1
        _ = δ⁻¹ * |Metric.infDist x Uᶜ - Metric.infDist y Uᶜ| := by
            rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hδ_pos)]
        _ ≤ δ⁻¹ * dist x y := by
            have := hg_lip.dist_le_mul x y
            rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
            exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hδ_pos.le)
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) R')
        fun x hx ↦ ?_
      by_contra hnot
      have hx_notU : x ∉ U := fun h ↦ hnot (Metric.ball_subset_closedBall h.2)
      have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx_notU
      exact hx (by dsimp only [φ]; rw [h0, mul_zero, min_eq_right zero_le_one])
    refine ⟨⟨δ⁻¹, inv_nonneg.mpr hδ_pos.le⟩, φ, hφ_supp, hφ_lip, ?_⟩
    have hUK_meas : MeasurableSet (U₀ \ K) := hU₀_open.measurableSet.diff hK_comp.measurableSet
    have hUK_fin : volume (U₀ \ K) ≠ ⊤ :=
      (measure_mono Set.sdiff_subset |>.trans_lt hU₀_fin).ne
    have hpt : ∀ x, (φ x - F.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ≤
        (U₀ \ K).indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      have hφ_nn : 0 ≤ φ x := le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hδ_pos.le)
        Metric.infDist_nonneg)
      have hφ_le1 : φ x ≤ 1 := min_le_left _ _
      by_cases hxK : x ∈ K
      · have hge : δ ≤ Metric.infDist x Uᶜ := hx_min hxK
        have hφ1 : φ x = 1 := min_eq_left (by
          rw [← inv_mul_cancel₀ hδ_pos.ne']
          exact mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hδ_pos.le))
        rw [hφ1, Set.indicator_of_mem (hKF hxK), sub_self, zero_pow two_ne_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · by_cases hxU₀ : x ∈ U₀
        · rw [Set.indicator_of_mem (s := U₀ \ K) ⟨hxU₀, hxK⟩]
          by_cases hxF : x ∈ F
          · rw [Set.indicator_of_mem hxF]; nlinarith
          · rw [Set.indicator_of_notMem hxF]; nlinarith
        · have hx_notU : x ∉ U := fun h ↦ hxU₀ h.1
          have hφ0 : φ x = 0 := by
            dsimp only [φ]
            rw [Metric.infDist_zero_of_mem hx_notU, mul_zero, min_eq_right zero_le_one]
          have hx_notF : x ∉ F := fun h ↦ hxU₀ (hFU₀ h)
          rw [hφ0, Set.indicator_of_notMem hx_notF, sub_self, zero_pow two_ne_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hint_rhs : Integrable ((U₀ \ K).indicator (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const hUK_fin).integrable_indicator hUK_meas
    have hint_lhs : Integrable (fun x ↦ (φ x - F.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2) volume :=
      hint_rhs.mono'
        ((hφ_lip.continuous.measurable.sub (measurable_const.indicator hF_meas)).pow_const 2
          ).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x)
    have hint_le : ∫ x, (φ x - F.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 ≤ volume.real (U₀ \ K) := by
      calc ∫ x, (φ x - F.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2
          ≤ ∫ x, (U₀ \ K).indicator (fun _ ↦ (1 : ℝ)) x := integral_mono hint_lhs hint_rhs hpt
        _ = volume.real (U₀ \ K) := by
            rw [integral_indicator hUK_meas, setIntegral_const, smul_eq_mul, mul_one]
    have hvol_lt : volume (U₀ \ K) < ENNReal.ofReal ε := by
      have hsub : U₀ \ K ⊆ (U₀ \ F) ∪ (F \ K) := fun x hx ↦ by
        by_cases hxF : x ∈ F
        · exact Or.inr ⟨hxF, hx.2⟩
        · exact Or.inl ⟨hx.1, hxF⟩
      calc volume (U₀ \ K)
          ≤ volume ((U₀ \ F) ∪ (F \ K)) := measure_mono hsub
        _ ≤ volume (U₀ \ F) + volume (F \ K) := measure_union_le _ _
        _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hU₀F_lt hFK_lt
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
    exact hint_le.trans_lt (ENNReal.toReal_lt_of_lt_ofReal hvol_lt)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    refine ⟨0, 0, HasCompactSupport.zero, LipschitzWith.const 0, ?_⟩
    have hvol_lt : volume.real F < ε := by
      rw [Set.sdiff_empty] at hFK_lt
      have h1 : volume F < ENNReal.ofReal ε :=
        hFK_lt.trans ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
      exact ENNReal.toReal_lt_of_lt_ofReal h1
    have hint_eq : ∫ x, ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x -
        F.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2 = volume.real F := by
      have hfun : (fun x ↦ ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x -
          F.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2) = F.indicator (fun _ ↦ (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ F <;> simp [hx]
      rw [hfun, integral_indicator hF_meas, setIntegral_const, smul_eq_mul, mul_one]
    linarith

/-- Strong $L^2(\mathbb{R}^d)$ continuity of $P_t \mathbf{1}_F \to \mathbf{1}_F$ as $t \downarrow 0$
for every finite-measure measurable set $F \subseteq \mathbb{R}^d$. -/
theorem tendsto_ambientSemigroup_l2_indicator {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF_meas : MeasurableSet F) (hF_fin : volume F ≠ ⊤) :
    Tendsto (fun t : ℝ ↦ ∫ x, (killedSemigroupOp pD Set.univ t
      (F.indicator (fun _ ↦ (1 : ℝ))) x - F.indicator (fun _ ↦ (1 : ℝ)) x) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hp := hsys.killedFamily.isSymmetricSubMarkovDensity isOpen_univ
  let g : EuclideanSpace ℝ (Fin d) → ℝ := F.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator hF_meas
  have hg2 : IntegrableOn (fun x ↦ g x ^ 2) Set.univ volume := by
    rw [integrableOn_univ]
    have : (fun x ↦ g x ^ 2) = g := by ext x; by_cases hx : x ∈ F <;> simp [g, hx]
    rw [this]; exact (integrableOn_const hF_fin).integrable_indicator hF_meas
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K_φ, φ, hφ_supp, hφ_lip, hφ_approx⟩ :=
    exists_lipschitz_l2_approx_indicator hsys.killedFamily.one_le_dim hF_meas hF_fin
      (by positivity : 0 < ε / 12)
  have hφ_meas : Measurable φ := hφ_lip.continuous.measurable
  have hφ2 : IntegrableOn (fun x ↦ φ x ^ 2) Set.univ volume :=
    ((hφ_lip.continuous.pow 2).integrable_of_hasCompactSupport
      (hφ_supp.comp_left (zero_pow two_ne_zero))).integrableOn
  have hlim_φ :=
    tendsto_killedSemigroup_l2_of_lipschitz hsys isOpen_univ hφ_supp hφ_lip (subset_univ _)
  have hev_φ : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      ∫ x in Set.univ, (killedSemigroupOp pD Set.univ t φ x - φ x) ^ 2 < ε / 6 := by
    have hmem := (Metric.tendsto_nhds.mp hlim_φ) (ε / 6) (by positivity)
    filter_upwards [hmem] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at ht
    exact ht
  filter_upwards [self_mem_nhdsWithin, hev_φ] with t ht hφ_t
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hdiff_meas : Measurable (fun x ↦ g x - φ x) := hg_meas.sub hφ_meas
  have hdiff2 : IntegrableOn (fun x ↦ (g x - φ x) ^ 2) Set.univ volume := by
    refine (hg2.add hφ2).const_mul 2 |>.mono' (hdiff_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (g x + φ x)]
  have hPdiff := killedSemigroup_l2_contraction hp ht.le hdiff_meas hdiff2
  have hP_lin : ∀ x, killedSemigroupOp pD Set.univ t g x - killedSemigroupOp pD Set.univ t φ x =
      killedSemigroupOp pD Set.univ t (fun y ↦ g y - φ y) x := fun x ↦ by
    rw [killedSemigroup_of_pos ht, killedSemigroup_of_pos ht, killedSemigroup_of_pos ht,
      ← integral_sub (integrableOn_pD_mul_of_sq_integrableOn hp ht hg_meas hg2 x)
        (integrableOn_pD_mul_of_sq_integrableOn hp ht hφ_meas hφ2 x)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hPg2 := (killedSemigroup_l2_contraction hp ht.le hg_meas hg2).1
  have hPφ2 := (killedSemigroup_l2_contraction hp ht.le hφ_meas hφ2).1
  have htri_int1 : IntegrableOn (fun x ↦ (killedSemigroupOp pD Set.univ t φ x - φ x) ^ 2)
      Set.univ volume := by
    refine (hPφ2.add hφ2).const_mul 2 |>.mono'
      (((measurable_killedSemigroup hp t hφ_meas).sub hφ_meas).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (killedSemigroupOp pD Set.univ t φ x + φ x)]
  have htri_lhs : Integrable (fun x ↦ (killedSemigroupOp pD Set.univ t g x - g x) ^ 2) volume := by
    rw [← integrableOn_univ]
    refine (hPg2.add hg2).const_mul 2 |>.mono'
      (((measurable_killedSemigroup hp t hg_meas).sub hg_meas).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (killedSemigroupOp pD Set.univ t g x + g x)]
  have htri_pt : ∀ x, (killedSemigroupOp pD Set.univ t g x - g x) ^ 2 ≤
      3 * killedSemigroupOp pD Set.univ t (fun y ↦ g y - φ y) x ^ 2 +
        3 * (killedSemigroupOp pD Set.univ t φ x - φ x) ^ 2 + 3 * (φ x - g x) ^ 2 := fun x ↦ by
    have hsplit : killedSemigroupOp pD Set.univ t g x - g x =
        killedSemigroupOp pD Set.univ t (fun y ↦ g y - φ y) x +
          (killedSemigroupOp pD Set.univ t φ x - φ x) + (φ x - g x) := by
      rw [← hP_lin x]; ring
    rw [hsplit]
    nlinarith [sq_nonneg (killedSemigroupOp pD Set.univ t (fun y ↦ g y - φ y) x -
        (killedSemigroupOp pD Set.univ t φ x - φ x)),
      sq_nonneg (killedSemigroupOp pD Set.univ t (fun y ↦ g y - φ y) x - (φ x - g x)),
      sq_nonneg ((killedSemigroupOp pD Set.univ t φ x - φ x) - (φ x - g x))]
  have hdiff_symm : ∫ x in Set.univ, (g x - φ x) ^ 2 = ∫ x, (φ x - g x) ^ 2 := by
    rw [setIntegral_univ]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hdiff_int' : Integrable (fun x ↦ (φ x - g x) ^ 2) volume := by
    rw [← integrableOn_univ]
    refine hdiff2.congr (ae_of_all _ fun x ↦ by ring)
  have hle : ∫ x, (killedSemigroupOp pD Set.univ t g x - g x) ^ 2 ≤
      3 * (∫ x in Set.univ, killedSemigroupOp pD Set.univ t (fun y ↦ g y - φ y) x ^ 2) +
        3 * (∫ x in Set.univ, (killedSemigroupOp pD Set.univ t φ x - φ x) ^ 2) +
        3 * (∫ x, (φ x - g x) ^ 2) := by
    rw [← integrableOn_univ] at hdiff_int'
    have h1 := hPdiff.1.const_mul 3
    have h2 := htri_int1.const_mul 3
    have h3 := hdiff_int'.const_mul 3
    have h12 : IntegrableOn (fun x ↦ 3 * killedSemigroupOp pD Set.univ t (fun y ↦ g y - φ y) x ^ 2 +
        3 * (killedSemigroupOp pD Set.univ t φ x - φ x) ^ 2) Set.univ volume := h1.add h2
    rw [← setIntegral_univ (f := fun x ↦ (killedSemigroupOp pD Set.univ t g x - g x) ^ 2),
      ← setIntegral_univ (f := fun x ↦ (φ x - g x) ^ 2),
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add h1 h2, ← integral_add h12 h3]
    refine integral_mono htri_lhs.integrableOn (h12.add h3) fun x ↦ ?_
    dsimp only [Pi.add_apply]; exact htri_pt x
  have hPdiff_le : ∫ x in Set.univ, killedSemigroupOp pD Set.univ t (fun y ↦ g y - φ y) x ^ 2 ≤
      ∫ x, (φ x - g x) ^ 2 := hPdiff.2.trans_eq hdiff_symm
  dsimp only [g] at hle hPdiff_le
  linarith

end ApproxDirichletForm

end ProbabilityTheory
