/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Distributions.GeneralizedArcsine

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PaperLib.Probability.Distributions.GeneralizedArcsineStieltjes
import PaperLib.Probability.Distributions.MomentDeterminacy

/-!
# Sera–Yano Multiray Joint Arcsine–Mittag-Leffler Law

This module formalizes the double Laplace–Stieltjes transform characterization of the multiray
joint arcsine–Mittag-Leffler law on $\Delta_d \times [0, \infty)$ appearing in Barlow–Pitman–Yor
(*Séminaire de Probabilités XXIII*, LNM 1372, 1989, Theorem 1) and Sera–Yano (*Trans. Amer. Math.
Soc.* 372(5):3191–3209, 2019, Theorem 2.5 and Eq. (2.8)), and proves its marginal-identification
theorems under standard Lean axioms using
`PaperLib.Probability.Distributions.GeneralizedArcsineStieltjes`:

1. `PaperLib.ProbabilityTheory.IsSeraYanoJointLaw`: characterization of a probability measure
   $\nu$ on $(\mathrm{Fin}\,d \to \mathbb{R}) \times \mathbb{R}$ supported on
   $\Delta_d \times [0, \infty)$ via its double Laplace–Stieltjes transform.
2. Identification of the two-ray first marginal as Lamperti's generalized arcsine distribution
   (`IsSeraYanoJointLaw.map_fst_zero_eq_generalizedArcsineMeasure`).
3. Half-normal local-time marginal identification at $\alpha = 1/2$
   (`IsSeraYanoJointLaw.map_snd_eq_halfNormal`), explicit $d = 1$ positive witness
   (`isSeraYanoJointLaw_one_half`), and negative sharpness check
   (`not_isSeraYanoJointLaw_dirac_zero`).

## Main declarations

- `PaperLib.ProbabilityTheory.IsSeraYanoJointLaw`
- `PaperLib.ProbabilityTheory.isSeraYanoJointLaw_def`
- `PaperLib.ProbabilityTheory.IsSeraYanoJointLaw.map_fst_zero_eq_generalizedArcsineMeasure`
- `PaperLib.ProbabilityTheory.integral_exp_halfNormal_eq`
- `PaperLib.ProbabilityTheory.isSeraYanoJointLaw_one_half`
- `PaperLib.ProbabilityTheory.not_isSeraYanoJointLaw_dirac_zero`
- `PaperLib.ProbabilityTheory.IsSeraYanoJointLaw.map_snd_eq_halfNormal`

- `\label{sec:dist-sera-yano}`: module overview.
- `\label{def:dist-sera-yano-law}`: `IsSeraYanoJointLaw`, `isSeraYanoJointLaw_def`.
- `\label{thm:dist-sera-yano-arcsine}`:
  `IsSeraYanoJointLaw.map_fst_zero_eq_generalizedArcsineMeasure`.
- `\label{thm:dist-sera-yano-half}`: `integral_exp_halfNormal_eq`,
  `isSeraYanoJointLaw_one_half`, `not_isSeraYanoJointLaw_dirac_zero`,
  `IsSeraYanoJointLaw.map_snd_eq_halfNormal`.

## References

- M. Barlow, J. Pitman, and M. Yor, "Une extension multidimensionnelle de la loi de l'arc sinus",
  *Séminaire de Probabilités XXIII*, Lecture Notes in Math. 1372, Springer, Berlin, 1989,
  pp. 294–314, Theorem 1. DOI: `10.1007/BFb0083980`, MR1022917, zbMATH `0684.60072`.
- T. Sera and K. Yano, "Multiray generalization of the arcsine laws for occupation times of
  infinite ergodic transformations", *Transactions of the American Mathematical Society* 372
  (2019), no. 5, 3191–3209, Theorem 2.5 and Eq. (2.8). DOI: `10.1090/tran/7722`, MR3988607,
  zbMATH `1427.37006`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Definition of the Sera–Yano Multiray Joint Law -/

/-- The **Sera–Yano multiray joint arcsine–Mittag-Leffler law** predicate on
$(\mathrm{Fin}\,d \to \mathbb{R}) \times \mathbb{R}$ with return index $\alpha$ and ray weights
$\beta : \mathrm{Fin}\,d \to \mathbb{R}$ (Barlow–Pitman–Yor 1989, Theorem 1; Sera–Yano 2019,
Theorem 2.5 and Eq. (2.8)).

A Borel measure $\nu$ satisfies `IsSeraYanoJointLaw α β ν` when $\nu$ is a probability measure
supported on $\Delta_d \times [0, \infty)$ obeying the double Laplace–Stieltjes transform identity
$$
  \int \left(\int_0^\infty e^{-t}
    \exp\Bigl(-t \sum_j \lambda_j v_j - \mu t^\alpha \frac{y}{\Gamma(1 + \alpha)}\Bigr)\,dt\right)
    d\nu(v, y)
  = \frac{\sum_j \beta_j (1 + \lambda_j)^{\alpha - 1}}{\mu + \sum_j \beta_j (1 + \lambda_j)^\alpha}
$$
for all $\lambda \in [0, \infty)^d$ and $\mu \ge 0$. -/
def IsSeraYanoJointLaw {d : ℕ} (α : ℝ) (β : Fin d → ℝ)
    (ν : Measure ((Fin d → ℝ) × ℝ)) : Prop :=
  IsProbabilityMeasure ν ∧
    (∀ᵐ p ∂ν, (∀ j : Fin d, 0 ≤ p.1 j) ∧ (∑ j : Fin d, p.1 j = 1) ∧ 0 ≤ p.2) ∧
    ∀ (lam : Fin d → ℝ), (∀ j : Fin d, 0 ≤ lam j) → ∀ μ : ℝ, 0 ≤ μ →
      ∫ p, (∫ t in Ioi (0 : ℝ),
        Real.exp (-t) *
          Real.exp (-t * (∑ j : Fin d, lam j * p.1 j) -
            μ * t ^ α * (p.2 / Real.Gamma (1 + α)))) ∂ν =
        (∑ j : Fin d, β j * (1 + lam j) ^ (α - 1)) /
          (μ + ∑ j : Fin d, β j * (1 + lam j) ^ α)

/-- Definitional unfolding for `PaperLib.ProbabilityTheory.IsSeraYanoJointLaw`. -/
theorem isSeraYanoJointLaw_def {d : ℕ} (α : ℝ) (β : Fin d → ℝ)
    (ν : Measure ((Fin d → ℝ) × ℝ)) :
    IsSeraYanoJointLaw α β ν =
      (IsProbabilityMeasure ν ∧
        (∀ᵐ p ∂ν, (∀ j : Fin d, 0 ≤ p.1 j) ∧ (∑ j : Fin d, p.1 j = 1) ∧ 0 ≤ p.2) ∧
        ∀ (lam : Fin d → ℝ), (∀ j : Fin d, 0 ≤ lam j) → ∀ μ : ℝ, 0 ≤ μ →
          ∫ p, (∫ t in Ioi (0 : ℝ),
            Real.exp (-t) *
              Real.exp (-t * (∑ j : Fin d, lam j * p.1 j) -
                μ * t ^ α * (p.2 / Real.Gamma (1 + α)))) ∂ν =
            (∑ j : Fin d, β j * (1 + lam j) ^ (α - 1)) /
              (μ + ∑ j : Fin d, β j * (1 + lam j) ^ α)) := by
  rfl

/-! ### 2. Two-Ray Generalized Arcsine Marginal Identification -/

section TwoRayArcsineMarginal

/-- **Two-ray marginal identification**: if $\nu$ satisfies `IsSeraYanoJointLaw α ![b₀, 1 - b₀] ν`
for $\alpha \in (0, 1)$ and $b_0 \in (0, 1)$, then the marginal law of the first ray occupation
fraction $(v, y) \mapsto v_0$ is Lamperti's generalized arcsine distribution
`generalizedArcsineMeasure α ((1 - b₀) / b₀)`. -/
theorem IsSeraYanoJointLaw.map_fst_zero_eq_generalizedArcsineMeasure
    {α b₀ : ℝ} {ν : Measure ((Fin 2 → ℝ) × ℝ)}
    (hα0 : 0 < α) (hα1 : α < 1) (hb0 : 0 < b₀) (hb1 : b₀ < 1)
    (hν : IsSeraYanoJointLaw α ![b₀, 1 - b₀] ν) :
    ν.map (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) =
      generalizedArcsineMeasure α ((1 - b₀) / b₀) := by
  rcases hν with ⟨hprob, hsupp, hlap⟩
  have hmeas0 : Measurable (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0) :=
    (measurable_pi_apply (0 : Fin 2)).comp measurable_fst
  have hprob_map : IsProbabilityMeasure (ν.map (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0)) :=
    ⟨by rw [Measure.map_apply hmeas0 MeasurableSet.univ, Set.preimage_univ, hprob.measure_univ]⟩
  have hb : 0 < (1 - b₀) / b₀ := div_pos (sub_pos.mpr hb1) hb0
  have hprob_arc : IsProbabilityMeasure (generalizedArcsineMeasure α ((1 - b₀) / b₀)) :=
    isProbabilityMeasure_generalizedArcsineMeasure hα0 hα1 hb
  have hsupp_map : ∀ᵐ x ∂(ν.map (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0)), x ∈ Icc (0 : ℝ) 1 :=
    (ae_map_iff hmeas0.aemeasurable measurableSet_Icc).mpr <| hsupp.mono fun p hp ↦ by
      have hsum : p.1 0 + p.1 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2.1
      exact ⟨hp.1 0, by linarith [hp.1 1]⟩
  have hsupp_arc : ∀ᵐ x ∂(generalizedArcsineMeasure α ((1 - b₀) / b₀)), x ∈ Icc (0 : ℝ) 1 := by
    have h0 : generalizedArcsineMeasure α ((1 - b₀) / b₀) (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [generalizedArcsineMeasure_def, withDensity_apply _ measurableSet_Icc.compl]
      refine setLIntegral_eq_zero measurableSet_Icc.compl ?_
      intro x hx
      have hnot : x ∉ Ioo (0 : ℝ) 1 := fun h ↦ hx ⟨h.1.le, h.2.le⟩
      simp [generalizedArcsinePDF_apply, generalizedArcsinePDFReal_of_notMem hnot]
    exact ae_iff.mpr h0
  refine @eq_of_forall_stieltjes_eq_Icc _ _ hprob_map hprob_arc hsupp_map hsupp_arc fun l hl ↦ ?_
  rw [integral_inv_one_add_mul_generalizedArcsineMeasure hα0 hα1 hb hl]
  have hmap_int : ∫ x, (1 + l * x)⁻¹ ∂(ν.map (fun p : (Fin 2 → ℝ) × ℝ ↦ p.1 0)) =
      ∫ p, (1 + l * p.1 0)⁻¹ ∂ν := by
    refine integral_map hmeas0.aemeasurable ?_
    exact (measurable_const.add (measurable_const.mul measurable_id)).inv.aestronglyMeasurable
  rw [hmap_int]
  have hspec := hlap ![l, 0] (fun j ↦ by fin_cases j <;> simp [hl]) 0 le_rfl
  have hlhs : ∫ p, (∫ t in Ioi (0 : ℝ), Real.exp (-t) *
      Real.exp (-t * (∑ j : Fin 2, ![l, 0] j * p.1 j) -
        0 * t ^ α * (p.2 / Real.Gamma (1 + α)))) ∂ν =
      ∫ p, (1 + l * p.1 0)⁻¹ ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hsupp] with p hp
    have hsum : ∑ j : Fin 2, ![l, 0] j * p.1 j = l * p.1 0 := by
      simp [Fin.sum_univ_two]
    have ha_pos : 0 < 1 + l * p.1 0 := by
      have : 0 ≤ l * p.1 0 := mul_nonneg hl (hp.1 0)
      linarith
    have hexp : ∀ t : ℝ, Real.exp (-t) *
        Real.exp (-t * (∑ j : Fin 2, ![l, 0] j * p.1 j) -
          0 * t ^ α * (p.2 / Real.Gamma (1 + α))) =
        Real.exp (-(1 + l * p.1 0) * t) := fun t ↦ by
      rw [hsum, zero_mul, zero_mul, sub_zero, ← Real.exp_add]
      congr 1; ring
    simp_rw [hexp]
    have h1 := integral_exp_neg_mul_rpow zero_lt_one ha_pos
    simpa [Real.rpow_one, Real.rpow_neg_one, Real.Gamma_add_one one_ne_zero] using h1
  rw [hlhs] at hspec
  rw [hspec]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_zero, Real.one_rpow, mul_one, zero_add]
  have hb0_ne : b₀ ≠ 0 := hb0.ne'
  have hden1 : (1 + l) ^ α + (1 - b₀) / b₀ ≠ 0 := by positivity
  have hden2 : b₀ * (1 + l) ^ α + (1 - b₀) ≠ 0 := by
    have : 0 < b₀ * (1 + l) ^ α := mul_pos hb0 (Real.rpow_pos_of_pos (by linarith) _)
    linarith
  field_simp [hb0_ne, hden1, hden2]

end TwoRayArcsineMarginal

/-! ### 3. Half-Normal Local-Time Marginal at $\alpha = 1/2$ and Explicit Witness -/

section HalfNormalMarginal

private lemma gamma_three_halves : Real.Gamma (1 + 1 / 2 : ℝ) = √Real.pi / 2 := by
  rw [add_comm (1 : ℝ) (1 / 2), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma integral_quad_aux (μ : ℝ) (hμ : 0 ≤ μ) :
    ∫ v in Ioi (0 : ℝ), v / (v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ) = (1 + μ)⁻¹ := by
  by_cases hμ1 : μ = 1
  · subst hμ1
    have heq : ∀ v ∈ Ioi (0 : ℝ),
        v / (v ^ 2 + 2 * 1 * v + 1) ^ (3 / 2 : ℝ) =
          (v + 1) ^ (-2 : ℝ) - (v + 1) ^ (-3 : ℝ) := by
      intro v hv
      have hv1 : 0 < v + 1 := by linarith [Set.mem_Ioi.mp hv]
      have hsq : v ^ 2 + 2 * 1 * v + 1 = (v + 1) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; ring
      rw [hsq, ← Real.rpow_mul hv1.le, show (2 : ℝ) * (3 / 2 : ℝ) = 3 by norm_num]
      rw [Real.rpow_neg hv1.le, Real.rpow_neg hv1.le]
      have h2 : (v + 1) ^ (2 : ℝ) = (v + 1) ^ 2 := Real.rpow_two (v + 1)
      have h3 : (v + 1) ^ (3 : ℝ) = (v + 1) ^ 3 := by norm_cast
      rw [h2, h3]
      field_simp [hv1.ne']
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    let F : ℝ → ℝ := fun v ↦ -(v + 1)⁻¹ + (1 / 2 : ℝ) * (v + 1) ^ (-2 : ℝ)
    have hderiv : ∀ v ∈ Ici (0 : ℝ),
        HasDerivAt F ((v + 1) ^ (-2 : ℝ) - (v + 1) ^ (-3 : ℝ)) v := by
      intro v hv
      have hv1 : 0 < v + 1 := by linarith [Set.mem_Ici.mp hv]
      have h1 : HasDerivAt (fun x : ℝ ↦ -(x + 1)⁻¹) ((v + 1) ^ (-2 : ℝ)) v := by
        have hd := ((hasDerivAt_id v).add_const 1).inv hv1.ne'
        refine hd.neg.congr_deriv ?_
        dsimp only [id]
        rw [Real.rpow_neg hv1.le, Real.rpow_two]; ring
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x + 1) ^ (-2 : ℝ))
          (-((v + 1) ^ (-3 : ℝ))) v := by
        have hd := ((hasDerivAt_id v).add_const 1).rpow_const (p := (-2 : ℝ)) (Or.inl hv1.ne')
        refine (hd.const_mul (1 / 2 : ℝ)).congr_deriv ?_
        dsimp only [id]; norm_num; ring
      exact (h1.add h2).congr_deriv (by ring)
    have htend : Tendsto F atTop (𝓝 0) := by
      have hlin : Tendsto (fun v : ℝ ↦ v + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_id
      have ht1 : Tendsto (fun v : ℝ ↦ -(v + 1)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hlin).neg
      have ht2 : Tendsto (fun v : ℝ ↦ (1 / 2 : ℝ) * (v + 1) ^ (-2 : ℝ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp hlin)
      have hsum := ht1.add ht2
      rw [add_zero] at hsum
      exact hsum
    have hnn : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ (v + 1) ^ (-2 : ℝ) - (v + 1) ^ (-3 : ℝ) := by
      intro v hv
      rw [← heq v hv]
      have : 0 < v ^ 2 + 2 * 1 * v + 1 := by nlinarith [Set.mem_Ioi.mp hv]
      exact div_nonneg (Set.mem_Ioi.mp hv).le (Real.rpow_nonneg this.le _)
    have hint : IntegrableOn (fun v : ℝ ↦ (v + 1) ^ (-2 : ℝ) - (v + 1) ^ (-3 : ℝ)) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg (hderiv 0 self_mem_Ici).continuousAt.continuousWithinAt
        (fun v hv ↦ hderiv v hv.out.le) hnn htend
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    dsimp only [F]
    norm_num
  · let q : ℝ → ℝ := fun v ↦ v ^ 2 + 2 * μ * v + 1
    have hq_pos : ∀ v : ℝ, 0 ≤ v → 0 < q v := fun v hv ↦ by
      dsimp only [q]; nlinarith
    let F : ℝ → ℝ := fun v ↦ -(μ * v + 1) / ((1 - μ ^ 2) * √(q v))
    have h1μ2 : 1 - μ ^ 2 ≠ 0 := by
      intro h0
      have : μ ^ 2 = 1 := by linarith
      have : μ = 1 ∨ μ = -1 := sq_eq_one_iff.mp this
      rcases this with rfl | rfl
      · exact hμ1 rfl
      · linarith
    have hderiv : ∀ v ∈ Ici (0 : ℝ), HasDerivAt F (v / (q v) ^ (3 / 2 : ℝ)) v := by
      intro v hv
      have hqv : 0 < q v := hq_pos v hv
      have hsq_ne : √(q v) ≠ 0 := (Real.sqrt_pos.mpr hqv).ne'
      have hqd : HasDerivAt q (2 * v + 2 * μ) v := by
        have := ((hasDerivAt_pow 2 v).add ((hasDerivAt_id v).const_mul (2 * μ))).add_const 1
        refine this.congr_deriv ?_; ring
      have hsqd : HasDerivAt (fun x : ℝ ↦ √(q x)) ((v + μ) / √(q v)) v := by
        have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(q v))) (q v) := by
          have h1 := Real.hasDerivAt_rpow_const (x := q v) (p := (1 / 2 : ℝ)) (Or.inl hqv.ne')
          have hfun : (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) = Real.sqrt := by
            ext t; exact (Real.sqrt_eq_rpow t).symm
          rw [hfun] at h1
          refine h1.congr_deriv ?_
          rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hqv.le,
            ← Real.sqrt_eq_rpow]
          ring
        have := hsqrt.comp v hqd
        refine this.congr_deriv ?_
        field_simp [hsq_ne]
      have hnumd : HasDerivAt (fun x : ℝ ↦ -(μ * x + 1)) (-μ) v := by
        have := (((hasDerivAt_id v).const_mul μ).add_const 1).neg
        exact this.congr_deriv (by ring)
      have hd := hnumd.div (hsqd.const_mul (1 - μ ^ 2)) (mul_ne_zero h1μ2 hsq_ne)
      refine hd.congr_deriv ?_
      have h32 : (q v) ^ (3 / 2 : ℝ) = q v * √(q v) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hqv.le (by norm_num)]
        norm_num
      rw [h32]
      have hsq2 : √(q v) ^ 2 = q v := Real.sq_sqrt hqv.le
      field_simp [h1μ2, hsq_ne, hqv.ne']
      rw [hsq2]
      dsimp only [q]
      ring
    have htend : Tendsto F atTop (𝓝 (-μ / (1 - μ ^ 2))) := by
      have hratio : Tendsto (fun v : ℝ ↦ (μ + v⁻¹) / √(1 + 2 * μ * v⁻¹ + (v ^ 2)⁻¹))
          atTop (𝓝 μ) := by
        have hv1 : Tendsto (fun v : ℝ ↦ v⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have hv2 : Tendsto (fun v : ℝ ↦ (v ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
        have htop : Tendsto (fun v : ℝ ↦ μ + v⁻¹) atTop (𝓝 μ) := by
          simpa using tendsto_const_nhds.add hv1
        have hbot : Tendsto (fun v : ℝ ↦ √(1 + 2 * μ * v⁻¹ + (v ^ 2)⁻¹)) atTop (𝓝 1) := by
          have hin : Tendsto (fun v : ℝ ↦ 1 + 2 * μ * v⁻¹ + (v ^ 2)⁻¹) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hv1)).add hv2
          have hc : Tendsto (fun v : ℝ ↦ √(1 + 2 * μ * v⁻¹ + (v ^ 2)⁻¹)) atTop (𝓝 √1) :=
            (Real.continuous_sqrt.tendsto 1).comp hin
          rwa [Real.sqrt_one] at hc
        have hd := htop.div hbot one_ne_zero
        rwa [div_one] at hd
      have hfull : Tendsto (fun v : ℝ ↦ -((μ + v⁻¹) / √(1 + 2 * μ * v⁻¹ + (v ^ 2)⁻¹)) /
          (1 - μ ^ 2)) atTop (𝓝 (-μ / (1 - μ ^ 2))) :=
        (hratio.neg).div_const _
      refine hfull.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
      have hq_eq : q v = v ^ 2 * (1 + 2 * μ * v⁻¹ + (v ^ 2)⁻¹) := by
        dsimp only [q]
        field_simp [hv.ne']
      have hsq : √(q v) = v * √(1 + 2 * μ * v⁻¹ + (v ^ 2)⁻¹) := by
        rw [hq_eq, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le]
      have hsq_in_ne : √(1 + 2 * μ * v⁻¹ + (v ^ 2)⁻¹) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [F]
      rw [hsq]
      field_simp [hv.ne', h1μ2, hsq_in_ne]
    have hint : IntegrableOn (fun v : ℝ ↦ v / (q v) ^ (3 / 2 : ℝ)) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg (hderiv 0 self_mem_Ici).continuousAt.continuousWithinAt
        (fun v hv ↦ hderiv v hv.out.le)
        (fun v hv ↦ div_nonneg hv.out.le (Real.rpow_nonneg (hq_pos v hv.out.le).le _)) htend
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
    have hF0 : F 0 = -1 / (1 - μ ^ 2) := by simp [F, q]
    rw [hF0]
    have h1μ : 1 + μ ≠ 0 := by linarith
    field_simp [h1μ2, h1μ]
    ring

/-- **Laplace–Stieltjes identity for the scaled half-normal law**: for
$\rho_{1/2} = (z \mapsto \sqrt{\pi / 2}\,|z|)_* \mathcal{N}(0, 1)$ and every $\mu \ge 0$,
$$
  \int_{\mathbb{R}} \left(\int_0^\infty
    e^{-t} \exp\Bigl(-\mu \sqrt{t}\,\frac{2 y}{\sqrt{\pi}}\Bigr)\,dt\right) d\rho_{1/2}(y)
  = (1 + \mu)^{-1}.
$$ -/
theorem integral_exp_halfNormal_eq {μ : ℝ} (hμ : 0 ≤ μ) :
    ∫ y, (∫ t in Ioi (0 : ℝ),
        Real.exp (-t) * Real.exp (-μ * √t * (2 / √Real.pi * y)))
      ∂((gaussianReal 0 1).map (fun z : ℝ ↦ √(Real.pi / 2) * |z|)) =
      (1 + μ)⁻¹ := by
  have hmap_meas : Measurable (fun z : ℝ ↦ √(Real.pi / 2) * |z|) :=
    (continuous_const.mul continuous_abs).measurable
  have hinner_meas : StronglyMeasurable (fun y : ℝ ↦
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (2 / √Real.pi * y))) := by
    have hjoint : Measurable (fun p : ℝ × ℝ ↦
        Real.exp (-p.2) * Real.exp (-μ * √p.2 * (2 / √Real.pi * p.1))) :=
      (Real.continuous_exp.measurable.comp measurable_snd.neg).mul
        (Real.continuous_exp.measurable.comp
          (((measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_snd)).mul
            (measurable_const.mul measurable_fst))))
    exact hjoint.stronglyMeasurable.integral_prod_right
  rw [integral_map hmap_meas.aemeasurable hinner_meas.aestronglyMeasurable]
  have hscale_y : ∀ z : ℝ, 2 / √Real.pi * (√(Real.pi / 2) * |z|) = √2 * |z| := fun z ↦ by
    rw [Real.sqrt_div Real.pi_pos.le]
    have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsqpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2 : (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt zero_le_two).symm
    calc 2 / √Real.pi * (√Real.pi / √2 * |z|)
        = (√2 * √2) / √Real.pi * (√Real.pi / √2 * |z|) := by rw [← h2]
      _ = √2 * |z| := by field_simp [hsq2, hsqpi]
  simp_rw [hscale_y]
  have hgauss : (gaussianReal 0 1) = volume.withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hgauss, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have hpdf_eq : ∀ z : ℝ, (gaussianPDF 0 1 z).toReal =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2) := fun z ↦ by
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), gaussianPDFReal]
    simp [sub_zero]
  simp_rw [smul_eq_mul, hpdf_eq]
  have hmul_out : ∀ z : ℝ,
      ((√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2) / 2)) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * |z|))) =
      (√(2 * Real.pi))⁻¹ * (Real.exp (-(z ^ 2) / 2) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * |z|)))) :=
    fun z ↦ mul_assoc _ _ _
  simp_rw [hmul_out, integral_const_mul]
  have heven : ∀ z : ℝ, Real.exp (-((-z) ^ 2) / 2) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * |-z|))) =
      Real.exp (-(z ^ 2) / 2) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * |z|))) := fun z ↦ by
    simp [abs_neg]
  have hint_pos : ∫ z : ℝ, Real.exp (-(z ^ 2) / 2) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * |z|))) =
      2 * ∫ z in Ioi (0 : ℝ), Real.exp (-(z ^ 2) / 2) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * z))) := by
    let F : ℝ → ℝ := fun z ↦ Real.exp (-(z ^ 2) / 2) *
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * |z|)))
    have hF_int : Integrable F := by
      have hmeas : AEStronglyMeasurable F volume := by
        have h1 : Measurable (fun z : ℝ ↦ Real.exp (-(z ^ 2) / 2)) :=
          Real.continuous_exp.measurable.comp ((measurable_id.pow_const 2).neg.div_const 2)
        have h2 : StronglyMeasurable (fun z : ℝ ↦
            ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * |z|))) := by
          have hj : Measurable (fun p : ℝ × ℝ ↦
              Real.exp (-p.2) * Real.exp (-μ * √p.2 * (√2 * |p.1|))) :=
            (Real.continuous_exp.measurable.comp measurable_snd.neg).mul
              (Real.continuous_exp.measurable.comp
                ((measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_snd)).mul
                  (measurable_const.mul (continuous_abs.measurable.comp measurable_fst))))
          exact hj.stronglyMeasurable.integral_prod_right
        exact (h1.stronglyMeasurable.mul h2).aestronglyMeasurable
      have hgauss_int : Integrable (fun z : ℝ ↦ Real.exp (-(z ^ 2) / 2)) := by
        simpa [div_eq_inv_mul, mul_comm, neg_mul] using
          integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      refine hgauss_int.mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
      have hinner_le : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * |z|)) ≤ 1 := by
        have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
          simpa [Real.rpow_one, Real.Gamma_add_one one_ne_zero] using
            integral_exp_neg_mul_rpow (p := 1) (b := 1) zero_lt_one zero_lt_one
        rw [← h1]
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun t _ ↦ ?_
        · refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
          · exact ((Real.continuous_exp.comp continuous_neg).mul
              (Real.continuous_exp.comp ((continuous_const.mul Real.continuous_sqrt).mul
                continuous_const))).aestronglyMeasurable
          · refine (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ ?_
            rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
            exact mul_le_of_le_one_right (Real.exp_pos _).le
              (Real.exp_le_one_iff.mpr (by
                have : 0 ≤ μ * √t * (√2 * |z|) := by positivity
                linarith))
        · exact integrableOn_exp_neg_Ioi 0
        · exact mul_le_of_le_one_right (Real.exp_pos _).le
            (Real.exp_le_one_iff.mpr (by
              have : 0 ≤ μ * √t * (√2 * |z|) := by positivity
              linarith))
      have hinner_nn : 0 ≤ ∫ t in Ioi (0 : ℝ),
          Real.exp (-t) * Real.exp (-μ * √t * (√2 * |z|)) :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hinner_nn)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hinner_le
    have hsplit : ∫ z : ℝ, F z = (∫ z in Ioi (0 : ℝ), F z) + ∫ z in Iic (0 : ℝ), F z := by
      rw [← setIntegral_union (Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt.mpr hz2 hz1)
        measurableSet_Iic hF_int.integrableOn hF_int.integrableOn]
      have hunion : Ioi (0 : ℝ) ∪ Iic 0 = Set.univ := by
        ext z; simp
      rw [hunion, setIntegral_univ]
    have hIic : ∫ z in Iic (0 : ℝ), F z = ∫ z in Ioi (0 : ℝ), F z := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
        ← integral_indicator measurableSet_Ioi]
      have hneg_comp := Measure.integral_comp_mul_left (g := (Iio (0 : ℝ)).indicator F) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, smul_eq_mul, one_mul, neg_one_mul] at hneg_comp
      rw [← hneg_comp]
      congr 1; ext z
      by_cases hz : 0 < z
      · have hneg : -z < 0 := neg_lt_zero.mpr hz
        simp only [Set.indicator_of_mem (show -z ∈ Iio (0 : ℝ) from hneg),
          Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz), F, heven]
      · have hneg : ¬ (-z < 0) := by linarith
        simp only [Set.indicator_of_notMem (show -z ∉ Iio (0 : ℝ) from hneg),
          Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz)]
    rw [hsplit, hIic, ← two_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    dsimp only [F]
    rw [abs_of_pos (Set.mem_Ioi.mp hz)]
  rw [hint_pos]
  have hinner_sub : ∀ z ∈ Ioi (0 : ℝ),
      Real.exp (-(z ^ 2) / 2) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * z))) =
      ∫ v in Ioi (0 : ℝ), v * (z ^ 2 * Real.exp (-((v ^ 2 + 2 * μ * v + 1) / 2) * z ^ 2)) := by
    intro z hz
    have hz_pos : 0 < z := hz
    have hstep1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (√2 * z)) =
        (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), Real.exp (-u / 2) * Real.exp (-μ * √u * z) := by
      have h := integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ Real.exp (-t) * Real.exp (-μ * √t * (√2 * z))) (0 : ℝ)
        (b := (1 / 2 : ℝ)) (by norm_num)
      simp only [mul_zero, smul_eq_mul] at h
      have hcongr : ∀ u ∈ Ioi (0 : ℝ),
          Real.exp (-((1 / 2 : ℝ) * u)) * Real.exp (-μ * √((1 / 2 : ℝ) * u) * (√2 * z)) =
          Real.exp (-u / 2) * Real.exp (-μ * √u * z) := fun u _ ↦ by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.sqrt_div zero_le_one, Real.sqrt_one]
        have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        congr 1
        · congr 1; ring
        · congr 1; field_simp [hsq2]
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at h
      have h' := congrArg ((1 / 2 : ℝ) * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), one_mul] at h'
      exact h'.symm
    have hstep2 : (1 / 2 : ℝ) * ∫ u in Ioi (0 : ℝ), Real.exp (-u / 2) * Real.exp (-μ * √u * z) =
        ∫ s in Ioi (0 : ℝ), s * (Real.exp (-(s ^ 2) / 2) * Real.exp (-μ * s * z)) := by
      have h := MeasureTheory.integral_comp_rpow_Ioi
        (fun u : ℝ ↦ Real.exp (-u / 2) * Real.exp (-μ * √u * z)) (p := (2 : ℝ)) two_ne_zero
      rw [abs_of_pos zero_lt_two] at h
      simp only [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two] at h
      have hcongr : ∀ s ∈ Ioi (0 : ℝ),
          2 * s * (Real.exp (-(s ^ 2) / 2) * Real.exp (-μ * √(s ^ 2) * z)) =
          2 * (s * (Real.exp (-(s ^ 2) / 2) * Real.exp (-μ * s * z))) := fun s hs ↦ by
        rw [Real.sqrt_sq (Set.mem_Ioi.mp hs).le]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul] at h
      rw [← h, ← mul_assoc]
      norm_num
    have hstep3 : ∫ s in Ioi (0 : ℝ), s * (Real.exp (-(s ^ 2) / 2) * Real.exp (-μ * s * z)) =
        ∫ v in Ioi (0 : ℝ), z ^ 2 * v * Real.exp (-(z ^ 2 * (v ^ 2 + 2 * μ * v)) / 2) := by
      have h := integral_comp_mul_left_Ioi
        (fun s : ℝ ↦ s * (Real.exp (-(s ^ 2) / 2) * Real.exp (-μ * s * z))) (0 : ℝ) hz_pos
      simp only [mul_zero, smul_eq_mul] at h
      have h' := congrArg (z * ·) h
      rw [← mul_assoc, mul_inv_cancel₀ hz_pos.ne', one_mul, ← integral_const_mul] at h'
      rw [← h']
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [← Real.exp_add]
      have hexp : -(z * v) ^ 2 / 2 + -μ * (z * v) * z = -(z ^ 2 * (v ^ 2 + 2 * μ * v)) / 2 := by
        ring
      rw [hexp]
      ring
    rw [hstep1, hstep2, hstep3, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    have hexp : Real.exp (-(z ^ 2) / 2) * Real.exp (-(z ^ 2 * (v ^ 2 + 2 * μ * v)) / 2) =
        Real.exp (-((v ^ 2 + 2 * μ * v + 1) / 2) * z ^ 2) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc Real.exp (-(z ^ 2) / 2) * (z ^ 2 * v * Real.exp (-(z ^ 2 * (v ^ 2 + 2 * μ * v)) / 2))
        = v * (z ^ 2 * (Real.exp (-(z ^ 2) / 2) *
            Real.exp (-(z ^ 2 * (v ^ 2 + 2 * μ * v)) / 2))) := by ring
      _ = v * (z ^ 2 * Real.exp (-((v ^ 2 + 2 * μ * v + 1) / 2) * z ^ 2)) := by rw [hexp]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_sub]
  let K : ℝ → ℝ → ℝ := fun z v ↦ v * (z ^ 2 * Real.exp (-((v ^ 2 + 2 * μ * v + 1) / 2) * z ^ 2))
  have hK_nn : ∀ z ∈ Ioi (0 : ℝ), ∀ v ∈ Ioi (0 : ℝ), 0 ≤ K z v := fun _ _ v hv ↦ by
    have hv0 : 0 < v := hv
    dsimp only [K]; positivity
  have hK_meas : Measurable (Function.uncurry K) := by
    dsimp only [Function.uncurry, K]
    refine measurable_snd.mul ((measurable_fst.pow_const 2).mul
      (Real.continuous_exp.measurable.comp ?_))
    exact (((((measurable_snd.pow_const 2).add (measurable_const.mul measurable_snd)).add
      measurable_const).div_const 2).neg).mul (measurable_fst.pow_const 2)
  have hswap_z : ∀ v ∈ Ioi (0 : ℝ),
      ∫ z in Ioi (0 : ℝ), K z v =
        √(Real.pi / 2) * (v / (v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ)) := by
    intro v hv
    dsimp only [K]
    rw [integral_const_mul]
    set A : ℝ := (v ^ 2 + 2 * μ * v + 1) / 2
    have hA : 0 < A := by dsimp only [A]; nlinarith [Set.mem_Ioi.mp hv]
    have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := (2 : ℝ)) (q := (2 : ℝ)) (b := A)
      zero_lt_two (by norm_num) hA
    have hcongr : ∀ z ∈ Ioi (0 : ℝ), z ^ 2 * Real.exp (-A * z ^ 2) =
        z ^ (2 : ℝ) * Real.exp (-A * z ^ (2 : ℝ)) := fun z _ ↦ by simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, h1]
    have hgam : Real.Gamma ((2 + 1) / 2 : ℝ) = √Real.pi / 2 := by
      have : ((2 + 1) / 2 : ℝ) = 1 + 1 / 2 := by norm_num
      rw [this, gamma_three_halves]
    rw [hgam]
    have hq_pos : 0 < v ^ 2 + 2 * μ * v + 1 := by nlinarith [Set.mem_Ioi.mp hv]
    have hApow : A ^ (-(2 + 1) / 2 : ℝ) =
        (2 : ℝ) ^ (3 / 2 : ℝ) * ((v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ))⁻¹ := by
      dsimp only [A]
      rw [show (-(2 + 1) / 2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.div_rpow hq_pos.le zero_le_two, inv_div,
        div_eq_mul_inv]
    rw [hApow]
    have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 2 : ℝ) * (√Real.pi / 2) = √(Real.pi / 2) := by
      have h232 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * √2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' zero_le_two (by norm_num)]
        norm_num
      rw [h232, Real.sqrt_div Real.pi_pos.le]
      have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have h2 : (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt zero_le_two).symm
      calc 2 * √2 * (1 / 2) * (√Real.pi / 2)
          = √2 * √Real.pi / (√2 * √2) := by rw [← h2]; ring
        _ = √Real.pi / √2 := by field_simp [hsq2]
    calc v * ((2 : ℝ) ^ (3 / 2 : ℝ) * ((v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ))⁻¹ *
            (1 / 2) * (√Real.pi / 2))
        = ((2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 2) * (√Real.pi / 2)) *
            (v / (v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ)) := by ring
      _ = √(Real.pi / 2) * (v / (v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ)) := by rw [h2pow]
  have hlint_eq : ∫⁻ z in Ioi (0 : ℝ), (∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (K z v)) =
      ENNReal.ofReal (√(Real.pi / 2) * (1 + μ)⁻¹) := by
    have hton := MeasureTheory.lintegral_lintegral_swap
      (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume.restrict (Ioi (0 : ℝ)))
      (f := fun z v ↦ ENNReal.ofReal (K z v)) hK_meas.ennreal_ofReal.aemeasurable
    rw [hton]
    have hinner_l : ∀ v ∈ Ioi (0 : ℝ),
        ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (K z v) =
          ENNReal.ofReal (√(Real.pi / 2) * (v / (v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ))) := by
      intro v hv
      rw [← hswap_z v hv]
      have hint_z : IntegrableOn (fun z : ℝ ↦ K z v) (Ioi 0) := by
        dsimp only [K]
        set A : ℝ := (v ^ 2 + 2 * μ * v + 1) / 2
        have hA : 0 < A := by dsimp only [A]; nlinarith [Set.mem_Ioi.mp hv]
        have h1 : IntegrableOn (fun z : ℝ ↦ z ^ 2 * Real.exp (-A * z ^ 2)) (Ioi 0) := by
          have := (integrable_rpow_mul_exp_neg_mul_sq hA (s := (2 : ℝ))
            (by norm_num)).integrableOn (s := Ioi (0 : ℝ))
          refine this.congr_fun (fun z _ ↦ ?_) measurableSet_Ioi
          simp
        exact h1.const_mul v
      exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_z
        ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ hK_nn z hz v hv)).symm
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_l]
    have hint_v : IntegrableOn (fun v : ℝ ↦
        √(Real.pi / 2) * (v / (v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ))) (Ioi 0) := by
      have h0_int : IntegrableOn (fun v : ℝ ↦ v / (v ^ 2 + 1) ^ (3 / 2 : ℝ)) (Ioi 0) := by
        refine integrableOn_Ioi_deriv_of_nonneg (g := fun v : ℝ ↦ -(√(v ^ 2 + 1))⁻¹) ?_ ?_ ?_
          (l := 0) ?_
        · exact ((Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).inv₀
            fun x ↦ (Real.sqrt_pos.mpr (by dsimp only [Pi.add_apply]; positivity)).ne').neg
            |>.continuousWithinAt
        · intro v _
          have hq : 0 < v ^ 2 + 1 := by positivity
          have hsq : √(v ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
          have h1 : HasDerivAt (fun x : ℝ ↦ √(x ^ 2 + 1)) (v / √(v ^ 2 + 1)) v := by
            have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(v ^ 2 + 1))) (v ^ 2 + 1) := by
              have hr := Real.hasDerivAt_rpow_const (x := v ^ 2 + 1) (p := (1 / 2 : ℝ))
                (Or.inl hq.ne')
              have hfun : (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) = Real.sqrt := by
                ext t; exact (Real.sqrt_eq_rpow t).symm
              rw [hfun] at hr
              refine hr.congr_deriv ?_
              rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hq.le,
                ← Real.sqrt_eq_rpow]
              ring
            have := hsqrt.comp v ((hasDerivAt_pow 2 v).add_const 1)
            refine this.congr_deriv ?_; field_simp [hsq]; ring
          refine (h1.inv hsq).neg.congr_deriv ?_
          have h32 : (v ^ 2 + 1) ^ (3 / 2 : ℝ) = (v ^ 2 + 1) * √(v ^ 2 + 1) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq.le (by norm_num)]; norm_num
          rw [h32]
          have hsq2 : √(v ^ 2 + 1) ^ 2 = v ^ 2 + 1 := Real.sq_sqrt hq.le
          field_simp [hsq, hq.ne']
          rw [hsq2]
        · intro v hv
          exact div_nonneg (Set.mem_Ioi.mp hv).le (Real.rpow_nonneg (by positivity) _)
        · have hinf : Tendsto (fun v : ℝ ↦ √(v ^ 2 + 1)) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp
              (tendsto_atTop_add_const_right atTop 1 (tendsto_pow_atTop two_ne_zero))
          simpa using (tendsto_inv_atTop_zero.comp hinf).neg
      have hv_int : IntegrableOn (fun v : ℝ ↦ v / (v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ))
          (Ioi 0) := by
        refine h0_int.mono' ?_ ?_
        · exact (continuousOn_id.div
            ((((continuousOn_pow 2).add (continuousOn_const.mul continuousOn_id)).add
              continuousOn_const).rpow_const fun v hv ↦ Or.inl (by
                dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
                nlinarith [Set.mem_Ioi.mp hv]))
            fun v hv ↦ (Real.rpow_pos_of_pos (by
              dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
              nlinarith [Set.mem_Ioi.mp hv]) _).ne')
            |>.aestronglyMeasurable measurableSet_Ioi
        · refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ ?_
          have hv0 : 0 < v := hv
          have hq : v ^ 2 + 1 ≤ v ^ 2 + 2 * μ * v + 1 := by nlinarith
          have hnn : 0 ≤ v / (v ^ 2 + 2 * μ * v + 1) ^ (3 / 2 : ℝ) :=
            div_nonneg hv0.le (Real.rpow_nonneg (by nlinarith) _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact div_le_div_of_nonneg_left hv0.le (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hq (by norm_num))
      exact hv_int.const_mul _
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_v
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ by
        have : 0 < v ^ 2 + 2 * μ * v + 1 := by nlinarith [Set.mem_Ioi.mp hv]
        exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hv.out.le (Real.rpow_nonneg this.le _))),
      integral_const_mul, integral_quad_aux μ hμ]
  have hinner_int : ∀ z ∈ Ioi (0 : ℝ), IntegrableOn (fun v : ℝ ↦ K z v) (Ioi 0) := by
    intro z hz
    have hz0 : 0 < z := hz
    have hA : 0 < z ^ 2 / 2 := by positivity
    have h1 : IntegrableOn (fun v : ℝ ↦ v * Real.exp (-(z ^ 2 / 2) * v ^ 2)) (Ioi 0) := by
      have := (integrable_rpow_mul_exp_neg_mul_sq hA (s := (1 : ℝ)) (by norm_num)).integrableOn
        (s := Ioi (0 : ℝ))
      refine this.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
      simp [Real.rpow_one]
    refine (h1.const_mul (z ^ 2)).mono' ?_ ?_
    · exact ((continuous_id.mul (continuous_const.mul
        (Real.continuous_exp.comp (((((continuous_pow 2).add
          (continuous_const.mul continuous_id)).add
          continuous_const).div_const 2).neg.mul continuous_const)))).aestronglyMeasurable)
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ ?_
      have hv0 : 0 < v := hv
      dsimp only [K]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp : -((v ^ 2 + 2 * μ * v + 1) / 2) * z ^ 2 ≤ -(z ^ 2 / 2) * v ^ 2 := by
        have h1' : 0 ≤ (2 * μ * v + 1) * z ^ 2 := by positivity
        linarith
      calc v * (z ^ 2 * Real.exp (-((v ^ 2 + 2 * μ * v + 1) / 2) * z ^ 2))
          ≤ v * (z ^ 2 * Real.exp (-(z ^ 2 / 2) * v ^ 2)) := by gcongr
        _ = z ^ 2 * (v * Real.exp (-(z ^ 2 / 2) * v ^ 2)) := by ring
  have houter_l : ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (∫ v in Ioi (0 : ℝ), K z v) =
      ENNReal.ofReal (√(Real.pi / 2) * (1 + μ)⁻¹) := by
    rw [← hlint_eq]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hinner_int z hz)
      ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ hK_nn z hz v hv)
  have houter_meas : AEStronglyMeasurable (fun z : ℝ ↦ ∫ v in Ioi (0 : ℝ), K z v)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hK_meas.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  have houter_eq : ∫ z in Ioi (0 : ℝ), (∫ v in Ioi (0 : ℝ), K z v) =
      √(Real.pi / 2) * (1 + μ)⁻¹ := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦
        setIntegral_nonneg measurableSet_Ioi fun v hv ↦ hK_nn z hz v hv)
      houter_meas, houter_l, ENNReal.toReal_ofReal (by positivity)]
  rw [houter_eq]
  have hsq2 : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2 : (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt zero_le_two).symm
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le]
  calc (√2 * √Real.pi)⁻¹ * (2 * (√Real.pi / √2 * (1 + μ)⁻¹))
      = (√2 * √Real.pi)⁻¹ * ((√2 * √2) * (√Real.pi / √2 * (1 + μ)⁻¹)) := by rw [← h2]
    _ = (1 + μ)⁻¹ := by field_simp [hsq2, hsqpi]

private lemma ae_prod_of_ae_sets {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {s : Set α} {t : Set β} (_hs : MeasurableSet s) (_ht : MeasurableSet t)
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ y ∂ν, y ∈ t) :
    ∀ᵐ p ∂(μ.prod ν), p.1 ∈ s ∧ p.2 ∈ t := by
  have hsub : (s ×ˢ t)ᶜ ⊆ sᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ tᶜ := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
    rcases hp with h1 | h2
    · exact Or.inl ⟨h1, trivial⟩
    · exact Or.inr ⟨trivial, h2⟩
  have hμ0 : μ sᶜ = 0 := ae_iff.mp hμ
  have hν0 : ν tᶜ = 0 := ae_iff.mp hν
  have h0 : (μ.prod ν) (s ×ˢ t)ᶜ = 0 := by
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hμ0, zero_mul]
    · rw [Measure.prod_prod, hν0, mul_zero]
  exact ae_iff.mpr h0

private lemma isSeraYanoJointLaw_one_half_of_laplace (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ_supp : ∀ᵐ y ∂ρ, 0 ≤ y)
    (hρ_lap : ∀ μ : ℝ, 0 ≤ μ →
      ∫ y, (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (2 / √Real.pi * y))) ∂ρ =
        (1 + μ)⁻¹) :
    IsSeraYanoJointLaw (1 / 2 : ℝ) ![1] ((Measure.dirac (![1] : Fin 1 → ℝ)).prod ρ) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have hdirac : ∀ᵐ v ∂(Measure.dirac (![1] : Fin 1 → ℝ)),
        v ∈ ({(![1] : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) := by simp
    have hprod := ae_prod_of_ae_sets (measurableSet_singleton _) measurableSet_Ici hdirac hρ_supp
    filter_upwards [hprod] with p hp
    rcases hp with ⟨hp1, hp2⟩
    rw [Set.mem_singleton_iff] at hp1
    refine ⟨fun j ↦ ?_, ?_, hp2⟩
    · fin_cases j; simp [hp1]
    · simp [hp1]
  · intro lam hlam μ hμ
    have hlam0 : 0 ≤ lam 0 := hlam 0
    set c : ℝ := 1 + lam 0
    have hc_pos : 0 < c := by linarith
    have hsqc_pos : 0 < √c := Real.sqrt_pos.mpr hc_pos
    have hjoint_meas : Measurable (fun p : (Fin 1 → ℝ) × ℝ ↦
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          Real.exp (-t * (∑ j : Fin 1, lam j * p.1 j) -
            μ * t ^ (1 / 2 : ℝ) * (p.2 / Real.Gamma (1 + 1 / 2)))) := by
      have h1 : Measurable (fun q : ((Fin 1 → ℝ) × ℝ) × ℝ ↦
          Real.exp (-q.2) * Real.exp (-q.2 * (∑ j : Fin 1, lam j * q.1.1 j) -
            μ * q.2 ^ (1 / 2 : ℝ) * (q.1.2 / Real.Gamma (1 + 1 / 2)))) := by
        refine (Real.continuous_exp.measurable.comp measurable_snd.neg).mul
          (Real.continuous_exp.measurable.comp ?_)
        refine (measurable_snd.neg.mul ?_).sub ?_
        · exact Finset.measurable_sum _ fun j _ ↦
            measurable_const.mul ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
        · exact (measurable_const.mul (measurable_snd.pow_const _)).mul
            ((measurable_snd.comp measurable_fst).div_const _)
      exact h1.stronglyMeasurable.integral_prod_right.measurable
    have hint_prod : Integrable (fun p : (Fin 1 → ℝ) × ℝ ↦
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          Real.exp (-t * (∑ j : Fin 1, lam j * p.1 j) -
            μ * t ^ (1 / 2 : ℝ) * (p.2 / Real.Gamma (1 + 1 / 2))))
        ((Measure.dirac (![1] : Fin 1 → ℝ)).prod ρ) := by
      refine Integrable.of_bound hjoint_meas.aestronglyMeasurable 1 ?_
      have hdirac : ∀ᵐ v ∂(Measure.dirac (![1] : Fin 1 → ℝ)),
          v ∈ ({(![1] : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) := by simp
      have hae := ae_prod_of_ae_sets (measurableSet_singleton _) measurableSet_Ici hdirac hρ_supp
      filter_upwards [hae] with p hp
      have hp1 : ∀ j : Fin 1, 0 ≤ p.1 j := fun j ↦ by
        fin_cases j
        have h1 : p.1 = ![1] := Set.mem_singleton_iff.mp hp.1
        simp [h1]
      have hnn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          Real.exp (-t * (∑ j : Fin 1, lam j * p.1 j) -
            μ * t ^ (1 / 2 : ℝ) * (p.2 / Real.Gamma (1 + 1 / 2))) :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
        simpa [Real.rpow_one, Real.Gamma_add_one one_ne_zero] using
          integral_exp_neg_mul_rpow (p := 1) (b := 1) zero_lt_one zero_lt_one
      have hpt_le : ∀ t ∈ Ioi (0 : ℝ),
          Real.exp (-t) * Real.exp (-t * (∑ j : Fin 1, lam j * p.1 j) -
            μ * t ^ (1 / 2 : ℝ) * (p.2 / Real.Gamma (1 + 1 / 2))) ≤ Real.exp (-t) := by
        intro t ht
        have hsum_nn : 0 ≤ ∑ j : Fin 1, lam j * p.1 j :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (hp1 j)
        have hgam_pos : 0 < Real.Gamma (1 + 1 / 2 : ℝ) := by
          rw [gamma_three_halves]; positivity
        have hexp_le : -t * (∑ j : Fin 1, lam j * p.1 j) -
            μ * t ^ (1 / 2 : ℝ) * (p.2 / Real.Gamma (1 + 1 / 2)) ≤ 0 := by
          have h1' : 0 ≤ t * ∑ j : Fin 1, lam j * p.1 j := mul_nonneg ht.out.le hsum_nn
          have h2' : 0 ≤ μ * t ^ (1 / 2 : ℝ) * (p.2 / Real.Gamma (1 + 1 / 2)) :=
            mul_nonneg (mul_nonneg hμ (Real.rpow_nonneg ht.out.le _))
              (div_nonneg hp.2 hgam_pos.le)
          linarith
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hexp_le)
      calc ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
              Real.exp (-t * (∑ j : Fin 1, lam j * p.1 j) -
                μ * t ^ (1 / 2 : ℝ) * (p.2 / Real.Gamma (1 + 1 / 2)))
          ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) := by
            refine setIntegral_mono_on ?_ (integrableOn_exp_neg_Ioi 0) measurableSet_Ioi hpt_le
            refine (integrableOn_exp_neg_Ioi 0).mono' ?_ ?_
            · exact ((Real.continuous_exp.comp continuous_neg).mul
                (Real.continuous_exp.comp ((continuous_neg.mul continuous_const).sub
                  ((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).mul
                    continuous_const)))).aestronglyMeasurable
            · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
              rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
              exact hpt_le t ht
        _ = 1 := h1
    rw [MeasureTheory.integral_prod _ hint_prod, integral_dirac]
    have hscale_t : ∀ y : ℝ,
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) *
          Real.exp (-t * (∑ j : Fin 1, lam j * (![1] : Fin 1 → ℝ) j) -
            μ * t ^ (1 / 2 : ℝ) * (y / Real.Gamma (1 + 1 / 2))) =
        c⁻¹ * ∫ u in Ioi (0 : ℝ),
          Real.exp (-u) * Real.exp (-(μ / √c) * √u * (2 / √Real.pi * y)) := by
      intro y
      have hcomp := integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ Real.exp (-t) *
          Real.exp (-t * (∑ j : Fin 1, lam j * (![1] : Fin 1 → ℝ) j) -
            μ * t ^ (1 / 2 : ℝ) * (y / Real.Gamma (1 + 1 / 2)))) (0 : ℝ) (inv_pos.mpr hc_pos)
      simp only [mul_zero, smul_eq_mul, inv_inv] at hcomp
      have h' := congrArg (c⁻¹ * ·) hcomp
      rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h'
      rw [← h']
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [Fin.sum_univ_one, Matrix.cons_val_zero, mul_one, ← Real.exp_add, ← Real.exp_add,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (inv_nonneg.mpr hc_pos.le), Real.sqrt_inv,
        gamma_three_halves]
      congr 1
      dsimp only [c]
      field_simp [hc_pos.ne', hsqc_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
      ring
    simp_rw [hscale_t, integral_const_mul]
    rw [hρ_lap (μ / √c) (div_nonneg hμ hsqc_pos.le)]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hc_pos.le,
      ← Real.sqrt_eq_rpow]
    have hden1 : 1 + μ / √c ≠ 0 := by positivity
    have hden2 : μ + √c ≠ 0 := by positivity
    dsimp only [c] at hc_pos hsqc_pos hden1 hden2 ⊢
    field_simp [hc_pos.ne', hsqc_pos.ne', hden1, hden2]
    rw [Real.sq_sqrt hc_pos.le]
    ring

/-- **Positive $d = 1$ witness for `IsSeraYanoJointLaw`**: the product measure
$\delta_{(1)} \otimes (z \mapsto \sqrt{\pi / 2}\,|z|)_* \mathcal{N}(0, 1)$ satisfies
`IsSeraYanoJointLaw (1 / 2) ![1]`. -/
theorem isSeraYanoJointLaw_one_half :
    IsSeraYanoJointLaw (1 / 2 : ℝ) ![1]
      ((Measure.dirac (![1] : Fin 1 → ℝ)).prod
        ((gaussianReal 0 1).map (fun z : ℝ ↦ √(Real.pi / 2) * |z|))) := by
  have hmap_meas : Measurable (fun z : ℝ ↦ √(Real.pi / 2) * |z|) :=
    (continuous_const.mul continuous_abs).measurable
  have hρ_prob : IsProbabilityMeasure
      ((gaussianReal 0 1).map (fun z : ℝ ↦ √(Real.pi / 2) * |z|)) :=
    ⟨by rw [Measure.map_apply hmap_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hρ_supp : ∀ᵐ y ∂((gaussianReal 0 1).map (fun z : ℝ ↦ √(Real.pi / 2) * |z|)), 0 ≤ y :=
    (ae_map_iff hmap_meas.aemeasurable measurableSet_Ici).mpr <|
      Filter.Eventually.of_forall fun z ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg z)
  exact @isSeraYanoJointLaw_one_half_of_laplace _ hρ_prob hρ_supp
    (fun μ hμ ↦ integral_exp_halfNormal_eq hμ)

/-- **Sharpness check for `IsSeraYanoJointLaw`**: the degenerate point mass $\delta_{((1), 0)}$
does not satisfy `IsSeraYanoJointLaw (1 / 2) ![1]`. -/
theorem not_isSeraYanoJointLaw_dirac_zero :
    ¬ IsSeraYanoJointLaw (1 / 2 : ℝ) ![1] (Measure.dirac ((![1] : Fin 1 → ℝ), (0 : ℝ))) := by
  rintro ⟨_, _, hlap⟩
  have hspec := hlap ![0] (fun j ↦ by fin_cases j; simp) 1 zero_le_one
  simp only [integral_dirac, Fin.sum_univ_one, Matrix.cons_val_zero, zero_mul,
    zero_div, mul_zero, sub_zero, Real.exp_zero, mul_one, add_zero, Real.one_rpow, one_mul] at hspec
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
    simpa [Real.rpow_one, Real.Gamma_add_one one_ne_zero] using
      integral_exp_neg_mul_rpow (p := 1) (b := 1) zero_lt_one zero_lt_one
  rw [h1] at hspec
  norm_num at hspec

private lemma gamma_add_one_half_ge (k : ℕ) :
    (√Real.pi / 2) * (k.factorial : ℝ) ≤ Real.Gamma ((k : ℝ) + 1 / 2 + 1) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [add_comm (1 / 2 : ℝ) 1, gamma_three_halves]
  | succ k ih =>
    have hne : (k : ℝ) + 1 / 2 + 1 ≠ 0 := by positivity
    have heq : ((k + 1 : ℕ) : ℝ) + 1 / 2 + 1 = ((k : ℝ) + 1 / 2 + 1) + 1 := by push_cast; ring
    rw [heq, Real.Gamma_add_one hne, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 / 2 + 1 := by push_cast; linarith
    have hnn : 0 ≤ (√Real.pi / 2) * (k.factorial : ℝ) := by positivity
    calc (√Real.pi / 2) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
        = ((k + 1 : ℕ) : ℝ) * ((√Real.pi / 2) * (k.factorial : ℝ)) := by ring
      _ ≤ ((k : ℝ) + 1 / 2 + 1) * Real.Gamma ((k : ℝ) + 1 / 2 + 1) :=
          mul_le_mul h1 ih hnn (by positivity)

private lemma gamma_one_add_half_ge (N : ℕ) :
    (√Real.pi / 2) * ((N / 2).factorial : ℝ) ≤ Real.Gamma (1 + (N : ℝ) / 2) := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k zero_lt_two
    rw [hdiv, show (1 : ℝ) + ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
    have hsq : √Real.pi / 2 ≤ 1 := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
      have hle : √Real.pi ≤ 2 := by
        calc √Real.pi ≤ √4 := Real.sqrt_le_sqrt hpi4
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      linarith
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hsq
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv, show (1 : ℝ) + ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 + 1 by push_cast; ring]
    exact gamma_add_one_half_ge k

private def stdExpMeasure : Measure ℝ :=
  volume.withDensity
    (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) t)

private lemma measurable_stdExpDensity :
    Measurable (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) t) :=
  (Real.continuous_exp.measurable.comp measurable_neg).ennreal_ofReal.indicator measurableSet_Ioi

private instance isProbabilityMeasure_stdExpMeasure : IsProbabilityMeasure stdExpMeasure := by
  constructor
  rw [stdExpMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Ioi,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-t) = 1 := by
    simpa [Real.rpow_one, Real.Gamma_add_one one_ne_zero] using
      integral_exp_neg_mul_rpow (p := 1) (b := 1) zero_lt_one zero_lt_one
  rw [h1, ENNReal.ofReal_one]

private lemma ae_pos_stdExpMeasure : ∀ᵐ t ∂stdExpMeasure, 0 < t := by
  change stdExpMeasure (Ioi (0 : ℝ))ᶜ = 0
  rw [stdExpMeasure, withDensity_apply _ measurableSet_Ioi.compl]
  refine setLIntegral_eq_zero measurableSet_Ioi.compl fun t ht ↦ ?_
  simp [Set.indicator_of_notMem ht]

private lemma moments_of_halfNormal_laplace (σ_base : Measure ℝ) [IsProbabilityMeasure σ_base]
    (hsupp_b : ∀ᵐ y ∂σ_base, 0 ≤ y)
    (hlap_b : ∀ μ : ℝ, 0 ≤ μ →
      ∫ y, (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (2 / √Real.pi * y)))
        ∂σ_base = (1 + μ)⁻¹) (p : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ p) σ_base ∧
      ∫ y, y ^ p ∂σ_base =
        (p.factorial : ℝ) * (√Real.pi / 2) ^ p / Real.Gamma (1 + (p : ℝ) / 2) := by
  let φ : ℝ × ℝ → ℝ := fun q ↦ (2 / √Real.pi) * √q.1 * q.2
  have hφ_meas : Measurable φ :=
    (measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_fst)).mul measurable_snd
  let σ : Measure ℝ := (stdExpMeasure.prod σ_base).map φ
  have hσ_prob : IsProbabilityMeasure σ :=
    ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hσ_supp : ∀ᵐ x ∂σ, 0 ≤ x := by
    dsimp only [σ]
    refine (ae_map_iff hφ_meas.aemeasurable measurableSet_Ici).mpr ?_
    filter_upwards [ae_prod_of_ae_sets measurableSet_Ioi measurableSet_Ici
      ae_pos_stdExpMeasure hsupp_b] with q hq
    rcases hq with ⟨_, hy⟩
    change 0 ≤ q.2 at hy
    dsimp only [φ]
    positivity
  have hexp1_supp_ge : ∀ᵐ x ∂stdExpMeasure, 0 ≤ x := ae_pos_stdExpMeasure.mono fun _ h ↦ h.le
  have hσ_eq : σ = stdExpMeasure := by
    refine @eq_of_forall_laplace_eq_Ici σ stdExpMeasure hσ_prob inferInstance
      hσ_supp hexp1_supp_ge fun μ hμ ↦ ?_
    have h1 : ∫ x, Real.exp (-μ * x) ∂stdExpMeasure = (1 + μ)⁻¹ := by
      rw [stdExpMeasure, integral_withDensity_eq_integral_toReal_smul measurable_stdExpDensity
        (ae_of_all _ fun t ↦ by by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht])]
      have hcongr : ∀ t : ℝ,
          ((Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) t).toReal •
            Real.exp (-μ * t) =
          (Ioi (0 : ℝ)).indicator (fun s ↦ Real.exp (-(1 + μ) * s)) t := fun t ↦ by
        by_cases ht : t ∈ Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem ht, ENNReal.toReal_ofReal (Real.exp_pos _).le,
            smul_eq_mul, ← Real.exp_add]
          congr 1; ring
        · simp [ht]
      simp_rw [hcongr]
      rw [integral_indicator measurableSet_Ioi]
      have h2 := integral_exp_neg_mul_rpow (p := 1) (b := 1 + μ) zero_lt_one (by linarith)
      simpa [Real.rpow_one, Real.rpow_neg_one, Real.Gamma_add_one one_ne_zero] using h2
    rw [h1]
    dsimp only [σ]
    rw [integral_map (f := fun x : ℝ ↦ Real.exp (-μ * x)) hφ_meas.aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable]
    have hint_prod : Integrable (fun q : ℝ × ℝ ↦ Real.exp (-μ * φ q))
        (stdExpMeasure.prod σ_base) := by
      refine Integrable.of_bound
        ((Real.continuous_exp.measurable.comp (measurable_const.mul hφ_meas)).aestronglyMeasurable)
        1 ?_
      filter_upwards [ae_prod_of_ae_sets measurableSet_Ioi measurableSet_Ici
        ae_pos_stdExpMeasure hsupp_b] with q hq
      rcases hq with ⟨_, hy⟩
      change 0 ≤ q.2 at hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by
        have : 0 ≤ μ * φ q := by dsimp only [φ]; positivity
        linarith)
    rw [MeasureTheory.integral_prod_symm _ hint_prod, ← hlap_b μ hμ]
    congr 1
    ext y
    rw [stdExpMeasure, integral_withDensity_eq_integral_toReal_smul measurable_stdExpDensity
      (ae_of_all _ fun t ↦ by by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [ht])]
    have hcongr : ∀ t : ℝ,
        ((Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) t).toReal •
          Real.exp (-μ * φ (t, y)) =
        (Ioi (0 : ℝ)).indicator
          (fun s ↦ Real.exp (-s) * Real.exp (-μ * √s * (2 / √Real.pi * y))) t := fun t ↦ by
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp only [Set.indicator_of_mem ht, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          smul_eq_mul, φ]
        congr 2; ring
      · simp [ht]
    simp_rw [hcongr]
    rw [integral_indicator measurableSet_Ioi]
  have hlint_eq : ∫⁻ x, ENNReal.ofReal (x ^ p) ∂σ =
      ∫⁻ x, ENNReal.ofReal (x ^ p) ∂stdExpMeasure := by
    rw [hσ_eq]
  have hrhs : ∫⁻ x, ENNReal.ofReal (x ^ p) ∂stdExpMeasure = ENNReal.ofReal (p.factorial : ℝ) := by
    rw [stdExpMeasure, lintegral_withDensity_eq_lintegral_mul
      (g := fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) _ measurable_stdExpDensity
      (measurable_id.pow_const p).ennreal_ofReal]
    have hcongr : ∀ t : ℝ,
        (Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) t *
          ENNReal.ofReal (t ^ p) =
        (Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (s ^ p * Real.exp (-s))) t := fun t ↦ by
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp only [Set.indicator_of_mem ht,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      · simp only [Set.indicator_of_notMem ht, zero_mul]
    dsimp only [Pi.mul_apply]
    simp_rw [hcongr]
    rw [lintegral_indicator measurableSet_Ioi]
    have hint_g : IntegrableOn (fun s : ℝ ↦ s ^ p * Real.exp (-s)) (Ioi 0) := by
      have h1 := Real.GammaIntegral_convergent (s := (p : ℝ) + 1) (by positivity)
      refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [show (p : ℝ) + 1 - 1 = (p : ℝ) by ring, Real.rpow_natCast, mul_comm]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_g
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ by
        have hs0 : 0 < s := hs; positivity)]
    have hval : ∫ s in Ioi (0 : ℝ), s ^ p * Real.exp (-s) = (p.factorial : ℝ) := by
      have h1 := integral_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (q := (p : ℝ)) zero_lt_one
        (by linarith [Nat.cast_nonneg (α := ℝ) p])
      simp only [Real.rpow_one, one_mul, div_one, Real.Gamma_nat_eq_factorial] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [Real.rpow_natCast]
    rw [hval]
  have hlhs : ∫⁻ x, ENNReal.ofReal (x ^ p) ∂σ =
      ENNReal.ofReal ((2 / √Real.pi) ^ p * Real.Gamma (1 + (p : ℝ) / 2)) *
        ∫⁻ y, ENNReal.ofReal (y ^ p) ∂σ_base := by
    dsimp only [σ]
    rw [lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ p))
        (measurable_id.pow_const p).ennreal_ofReal hφ_meas,
      MeasureTheory.lintegral_prod_symm _
        ((hφ_meas.pow_const p).ennreal_ofReal.aemeasurable)]
    have hinner : ∀ y : ℝ, 0 ≤ y →
        ∫⁻ t, ENNReal.ofReal (φ (t, y) ^ p) ∂stdExpMeasure =
          ENNReal.ofReal ((2 / √Real.pi) ^ p * Real.Gamma (1 + (p : ℝ) / 2)) *
            ENNReal.ofReal (y ^ p) := by
      intro y hy
      rw [stdExpMeasure, lintegral_withDensity_eq_lintegral_mul
        (g := fun t : ℝ ↦ ENNReal.ofReal (φ (t, y) ^ p)) _ measurable_stdExpDensity
        (((measurable_const.mul Real.continuous_sqrt.measurable).mul measurable_const).pow_const p
          |>.ennreal_ofReal)]
      have hcongr : ∀ t : ℝ,
          (Ioi (0 : ℝ)).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) t *
            ENNReal.ofReal (φ (t, y) ^ p) =
          ENNReal.ofReal ((2 / √Real.pi) ^ p * y ^ p) *
            (Ioi (0 : ℝ)).indicator
              (fun s ↦ ENNReal.ofReal (s ^ ((p : ℝ) / 2) * Real.exp (-s))) t := fun t ↦ by
        by_cases ht : t ∈ Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem ht, φ]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hsq : √t ^ p = t ^ ((p : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.out.le,
              show (1 / 2 : ℝ) * (p : ℝ) = (p : ℝ) / 2 by ring]
          rw [mul_pow, mul_pow, hsq]
          ring
        · simp only [Set.indicator_of_notMem ht, zero_mul, mul_zero]
      dsimp only [Pi.mul_apply]
      simp_rw [hcongr]
      rw [lintegral_const_mul _
          (f := (Ioi (0 : ℝ)).indicator
            (fun s ↦ ENNReal.ofReal (s ^ ((p : ℝ) / 2) * Real.exp (-s))))
          (((measurable_id.pow_const _).mul
            (Real.continuous_exp.measurable.comp measurable_neg)).ennreal_ofReal.indicator
            measurableSet_Ioi),
        lintegral_indicator measurableSet_Ioi]
      have hint_g : IntegrableOn (fun s : ℝ ↦ s ^ ((p : ℝ) / 2) * Real.exp (-s)) (Ioi 0) := by
        have h1 := Real.GammaIntegral_convergent (s := 1 + (p : ℝ) / 2) (by positivity)
        refine h1.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
        rw [show (1 : ℝ) + (p : ℝ) / 2 - 1 = (p : ℝ) / 2 by ring, mul_comm]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_g
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
          mul_nonneg (Real.rpow_nonneg hs.out.le _) (Real.exp_pos _).le)]
      have hval : ∫ s in Ioi (0 : ℝ), s ^ ((p : ℝ) / 2) * Real.exp (-s) =
          Real.Gamma (1 + (p : ℝ) / 2) := by
        have h1 := integral_rpow_mul_exp_neg_rpow (p := (1 : ℝ)) (q := (p : ℝ) / 2) zero_lt_one
          (by linarith [Nat.cast_nonneg (α := ℝ) p])
        simpa [Real.rpow_one, add_comm ((p : ℝ) / 2) 1] using h1
      rw [hval, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    rw [lintegral_congr_ae (hsupp_b.mono hinner),
      lintegral_const_mul _ (f := fun y : ℝ ↦ ENNReal.ofReal (y ^ p))
        (measurable_id.pow_const p).ennreal_ofReal]
  rw [hlhs, hrhs] at hlint_eq
  have hc_pos : 0 < (2 / √Real.pi) ^ p * Real.Gamma (1 + (p : ℝ) / 2) :=
    mul_pos (pow_pos (div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)) p)
      (Real.Gamma_pos_of_pos (by positivity))
  have hlint_y : ∫⁻ y, ENNReal.ofReal (y ^ p) ∂σ_base =
      ENNReal.ofReal ((p.factorial : ℝ) * (√Real.pi / 2) ^ p /
        Real.Gamma (1 + (p : ℝ) / 2)) := by
    have hc_ne0 : ENNReal.ofReal ((2 / √Real.pi) ^ p * Real.Gamma (1 + (p : ℝ) / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hc_top : ENNReal.ofReal ((2 / √Real.pi) ^ p * Real.Gamma (1 + (p : ℝ) / 2)) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    have hmul := congrArg
      ((ENNReal.ofReal ((2 / √Real.pi) ^ p * Real.Gamma (1 + (p : ℝ) / 2)))⁻¹ * ·) hlint_eq
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne0 hc_top, one_mul] at hmul
    rw [hmul, ← ENNReal.ofReal_inv_of_pos hc_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
    congr 1
    rw [mul_inv, ← inv_pow, inv_div]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < 1 + (p : ℝ) / 2)).ne']
  have hint_p : Integrable (fun y : ℝ ↦ y ^ p) σ_base := by
    refine ⟨(continuous_pow p).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (fun y : ℝ ↦ ‖y ^ p‖ₑ) =ᵐ[σ_base] fun y : ℝ ↦ ENNReal.ofReal (y ^ p) := by
      filter_upwards [hsupp_b] with y hy
      rw [Real.eNorm_eq_ofReal (pow_nonneg hy p)]
    rw [lintegral_congr_ae hcongr, hlint_y]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint_p, ?_⟩
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (hsupp_b.mono fun y hy ↦ pow_nonneg hy p) (continuous_pow p).aestronglyMeasurable,
    hlint_y, ENNReal.toReal_ofReal (by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
        (Real.Gamma_pos_of_pos (by positivity)).le)]

private lemma remainder_tendsto_of_halfNormal_moments (σ_base : Measure ℝ)
    (hs : ∀ᵐ y ∂σ_base, 0 ≤ y)
    (hm : ∀ p : ℕ, ∫ y, y ^ p ∂σ_base =
      (p.factorial : ℝ) * (√Real.pi / 2) ^ p / Real.Gamma (1 + (p : ℝ) / 2)) (t : ℝ) :
    Tendsto (fun N : ℕ ↦
      (|t| ^ N / (N.factorial : ℝ)) * ∫ y, |y| ^ N ∂σ_base) atTop (𝓝 0) := by
  set c : ℝ := max 1 (|t| * (√Real.pi / 2))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_ge : |t| * (√Real.pi / 2) ≤ c := le_max_right _ _
  have ht_half : Tendsto (fun k : ℕ ↦ (2 / √Real.pi) * c * ((c ^ 2) ^ k / (k.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.summable_pow_div_factorial (c ^ 2)).tendsto_atTop_zero
  have ht_comp : Tendsto (fun N : ℕ ↦
      (2 / √Real.pi) * c * ((c ^ 2) ^ (N / 2) / ((N / 2).factorial : ℝ))) atTop (𝓝 0) :=
    ht_half.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩)
  refine squeeze_zero (fun N ↦ mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ by positivity)) (fun N ↦ ?_) ht_comp
  have habs_eq : ∫ y, |y| ^ N ∂σ_base = ∫ y, y ^ N ∂σ_base :=
    integral_congr_ae (hs.mono fun y hy ↦ by dsimp only; rw [abs_of_nonneg hy])
  rw [habs_eq, hm N]
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hsimp : (|t| ^ N / (N.factorial : ℝ)) *
      ((N.factorial : ℝ) * (√Real.pi / 2) ^ N / Real.Gamma (1 + (N : ℝ) / 2)) =
      (|t| * (√Real.pi / 2)) ^ N / Real.Gamma (1 + (N : ℝ) / 2) := by
    rw [mul_pow]
    field_simp [hfac_ne]
  rw [hsimp]
  have hpow_le : (|t| * (√Real.pi / 2)) ^ N ≤ c * (c ^ 2) ^ (N / 2) := by
    calc (|t| * (√Real.pi / 2)) ^ N ≤ c ^ N := pow_le_pow_left₀ (by positivity) hc_ge N
      _ ≤ c ^ (2 * (N / 2) + 1) := pow_le_pow_right₀ hc1 (by omega)
      _ = c * (c ^ 2) ^ (N / 2) := by rw [pow_succ, pow_mul, mul_comm]
  have hgam_le := gamma_one_add_half_ge N
  have hgam_pos : 0 < (√Real.pi / 2) * ((N / 2).factorial : ℝ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  calc (|t| * (√Real.pi / 2)) ^ N / Real.Gamma (1 + (N : ℝ) / 2)
      ≤ (c * (c ^ 2) ^ (N / 2)) / ((√Real.pi / 2) * ((N / 2).factorial : ℝ)) :=
        div_le_div₀ (by positivity) hpow_le hgam_pos hgam_le
    _ = (2 / √Real.pi) * c * ((c ^ 2) ^ (N / 2) / ((N / 2).factorial : ℝ)) := by
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N / 2))]

/-- **Half-normal local-time marginal identification at $\alpha = 1 / 2$**: for any $d \in
\mathbb{N}$ and ray weights $\beta : \mathrm{Fin}\,d \to \mathbb{R}$ summing to $1$, if $\nu$
satisfies `IsSeraYanoJointLaw (1 / 2) β ν`, then the second marginal $\nu.\mathrm{map}\,
\mathrm{Prod.snd}$ equals the scaled half-normal law
$(z \mapsto \sqrt{\pi / 2}\,|z|)_* \mathcal{N}(0, 1)$. -/
theorem IsSeraYanoJointLaw.map_snd_eq_halfNormal {d : ℕ} {β : Fin d → ℝ}
    {ν : Measure ((Fin d → ℝ) × ℝ)} (hβ_sum : ∑ j : Fin d, β j = 1)
    (hν : IsSeraYanoJointLaw (1 / 2 : ℝ) β ν) :
    ν.map Prod.snd =
      (gaussianReal 0 1).map (fun z : ℝ ↦ √(Real.pi / 2) * |z|) := by
  rcases hν with ⟨hprob, hsupp, hlap⟩
  let ρ : Measure ℝ := ν.map Prod.snd
  let ρh : Measure ℝ := (gaussianReal 0 1).map (fun z : ℝ ↦ √(Real.pi / 2) * |z|)
  have hmap_meas : Measurable (fun z : ℝ ↦ √(Real.pi / 2) * |z|) :=
    (continuous_const.mul continuous_abs).measurable
  have hρ_prob : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
      hprob.measure_univ]⟩
  have hρh_prob : IsProbabilityMeasure ρh :=
    ⟨by rw [Measure.map_apply hmap_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp_ρ : ∀ᵐ y ∂ρ, 0 ≤ y := by
    dsimp only [ρ]
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ici).mpr ?_
    filter_upwards [hsupp] with p hp
    exact hp.2.2
  have hsupp_ρh : ∀ᵐ y ∂ρh, 0 ≤ y := by
    dsimp only [ρh]
    refine (ae_map_iff hmap_meas.aemeasurable measurableSet_Ici).mpr ?_
    exact Filter.Eventually.of_forall fun z ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg z)
  have hlap_ρ : ∀ μ : ℝ, 0 ≤ μ →
      ∫ y, (∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (2 / √Real.pi * y))) ∂ρ =
        (1 + μ)⁻¹ := by
    intro μ hμ
    have hinner_meas : StronglyMeasurable (fun y : ℝ ↦
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * Real.exp (-μ * √t * (2 / √Real.pi * y))) := by
      have hj : Measurable (fun p : ℝ × ℝ ↦
          Real.exp (-p.2) * Real.exp (-μ * √p.2 * (2 / √Real.pi * p.1))) :=
        (Real.continuous_exp.measurable.comp measurable_snd.neg).mul
          (Real.continuous_exp.measurable.comp
            ((measurable_const.mul (Real.continuous_sqrt.measurable.comp measurable_snd)).mul
              (measurable_const.mul measurable_fst)))
      exact hj.stronglyMeasurable.integral_prod_right
    rw [integral_map measurable_snd.aemeasurable hinner_meas.aestronglyMeasurable]
    have hspec := hlap (fun _ ↦ 0) (fun _ ↦ le_rfl) μ hμ
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, zero_sub, add_zero, Real.one_rpow,
      mul_one, hβ_sum] at hspec
    rw [add_comm 1 μ, ← one_div, ← hspec]
    congr 1
    ext p
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [gamma_three_halves, ← Real.sqrt_eq_rpow]
    congr 2
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hm_ρ := @moments_of_halfNormal_laplace ρ hρ_prob hsupp_ρ hlap_ρ
  have hm_ρh := @moments_of_halfNormal_laplace ρh hρh_prob hsupp_ρh
    (fun μ hμ ↦ integral_exp_halfNormal_eq hμ)
  exact @eq_of_forall_integral_pow_eq_of_tendsto ρ ρh hρ_prob hρh_prob
    (fun k ↦ (hm_ρ k).1) (fun k ↦ (hm_ρh k).1)
    (fun k ↦ (hm_ρ k).2.trans (hm_ρh k).2.symm)
    (remainder_tendsto_of_halfNormal_moments ρ hsupp_ρ (fun k ↦ (hm_ρ k).2))
    (remainder_tendsto_of_halfNormal_moments ρh hsupp_ρh (fun k ↦ (hm_ρh k).2))

end HalfNormalMarginal

end PaperLib.ProbabilityTheory
