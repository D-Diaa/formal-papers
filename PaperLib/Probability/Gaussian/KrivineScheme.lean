module

public import PaperLib.Analysis.OperatorIdeal.GrothendieckConstant

import CslibFrontier.Foundations.Probability.Gaussian.Hermite
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.RingTheory.Polynomial.Hermite
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hermite Correlation Series, Power-Series Reversion, and Majorant Barriers

This module develops the degree-graded Gaussian Hermite expansion of Krivine correlation functions
`H_{f,g}(t) = ∑' m, b_m(f, g) * t ^ m`, establishes a constructive formal power-series reversion
theorem and near-linearity inverse-majorant admissibility criterion, and proves the cubic
inverse-majorant inequality together with the one-parameter affine admissibility barrier for odd
correlation profiles.

## Main definitions

* `PaperLib.Grothendieck.hermiteDegFinset`: finite set of multi-indices `α : Fin k → ℕ` with total
  degree `∑ i, α i = m`.
* `PaperLib.Grothendieck.hermiteProj`: degree-`m` Gaussian Hermite projection `P_m f`.
* `PaperLib.Grothendieck.gaussianCorrCoeff`: degree-`m` Maclaurin coefficient `b_m(f, g)` of
  `gaussianCorr f g`.
* `PaperLib.Grothendieck.cauchyPow`: `m`-fold Cauchy product coefficients of a formal series.
* `PaperLib.Grothendieck.seriesInverseCoeff`: formal compositional inverse coefficients of a
  power series `∑ m, b m * t ^ m` with `b 0 = 0` and `b 1 ≠ 0`.

## Main results

* `PaperLib.Grothendieck.integral_abs_stdGaussian` and
  `PaperLib.Grothendieck.integral_abs_cube_stdGaussian`: first and third absolute moments of the
  standard Gaussian distribution (`√(2 / π)` and `2 * √(2 / π)`).
* `PaperLib.Grothendieck.hasSum_gaussianCorrCoeff`: convergent Maclaurin expansion of
  `gaussianCorr f g t` on `[-1, 1]`.
* `PaperLib.Grothendieck.abs_gaussianCorrCoeff_one_le_one`: sharp linear-coefficient bound
  `|b_1(f, g)| ≤ 1` for odd Gaussian sign functions, with hyperplane boundary witness
  `(b_1, b_3) = (1, 1 / 6)`.
* `PaperLib.Grothendieck.seriesInverseCoeff_majorant_and_inv` and
  `PaperLib.Grothendieck.isInverseMajorantAdmissible_of_near_linear`: near-linearity inverse
  power-series admissibility criterion.
* `PaperLib.Grothendieck.admissible_cubic_majorant_le_one`,
  `PaperLib.Grothendieck.admissible_le_of_affine_coeff_bound`, and
  `PaperLib.Grothendieck.admissible_le_eleven_div_twelve`: cubic inverse-majorant inequality and
  affine-constraint admissibility barriers.

## References

* J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les sphères*,
  Adv. Math. 31 (1979), no. 1, 16–30.
* M. Braverman, K. Makarychev, Y. Makarychev, and A. Naor, *The Grothendieck constant is strictly
  smaller than Krivine's bound*, Proc. 52nd IEEE FOCS (2011), 453–462.

## Tags

Krivine scheme, Hermite projection, Gaussian correlation, power series reversion, inverse majorant
-/

public section

namespace PaperLib.Grothendieck

open MeasureTheory ProbabilityTheory Real Filter
open scoped Real InnerProductSpace Topology NNReal

/-! ### Degree-graded Hermite projections and correlation Maclaurin coefficients -/

/-- The finite set of multi-indices `α : Fin k → ℕ` of total degree `∑ i, α i = m`. -/
def hermiteDegFinset (k m : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (m + 1)).filter fun α ↦ ∑ i, α i = m

/-- A multi-index `α : Fin k → ℕ` belongs to `hermiteDegFinset k m` iff `∑ i, α i = m`. -/
@[simp]
theorem mem_hermiteDegFinset {k m : ℕ} {α : Fin k → ℕ} :
    α ∈ hermiteDegFinset k m ↔ ∑ i, α i = m := by
  simp only [hermiteDegFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : α i ≤ ∑ j : Fin k, α j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The degree-`m` Gaussian Hermite projection
`P_m f(x) = ∑_{|α| = m} hermiteCoeff f α * multiHermite α x`. -/
noncomputable def hermiteProj {k : ℕ} (m : ℕ) (f : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  ∑ α ∈ hermiteDegFinset k m, hermiteCoeff f α * multiHermite α x

/-- `hermiteProj m f` is Borel measurable. -/
@[fun_prop]
theorem measurable_hermiteProj {k : ℕ} (m : ℕ) (f : (Fin k → ℝ) → ℝ) :
    Measurable (hermiteProj m f) :=
  Finset.measurable_sum _ fun α _ ↦ measurable_const.mul (continuous_multiHermite α).measurable

/-- `hermiteProj m f` lies in `L²(stdGaussianPi k)`. -/
theorem memLp_hermiteProj {k : ℕ} (m : ℕ) (f : (Fin k → ℝ) → ℝ) :
    MemLp (hermiteProj m f) 2 (stdGaussianPi k) :=
  memLp_finsetSum _ fun α _ ↦ (memLp_multiHermite α).const_mul (hermiteCoeff f α)

/-- `L²` inner product of same-degree Hermite projections. -/
theorem integral_hermiteProj_mul {k : ℕ} (m : ℕ) (f g : (Fin k → ℝ) → ℝ) :
    ∫ x, hermiteProj m f x * hermiteProj m g x ∂stdGaussianPi k =
      ∑ α ∈ hermiteDegFinset k m, hermiteCoeff f α * hermiteCoeff g α := by
  classical
  have hterm_int : ∀ α β : Fin k → ℕ, Integrable
      (fun x ↦ (hermiteCoeff f α * multiHermite α x) *
        (hermiteCoeff g β * multiHermite β x)) (stdGaussianPi k) := fun α β ↦
    ((memLp_multiHermite α).const_mul _).integrable_mul
      ((memLp_multiHermite β).const_mul _)
  simp_rw [hermiteProj, Finset.sum_mul]
  rw [integral_finsetSum _ fun α _ ↦ by
    simp_rw [Finset.mul_sum]; exact integrable_finsetSum _ fun β _ ↦ hterm_int α β]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun β _ ↦ hterm_int α β]
  have hval : ∀ β : Fin k → ℕ,
      ∫ x, (hermiteCoeff f α * multiHermite α x) *
        (hermiteCoeff g β * multiHermite β x) ∂stdGaussianPi k =
        if α = β then hermiteCoeff f α * hermiteCoeff g β else 0 := fun β ↦ by
    have hrew : (fun x ↦ (hermiteCoeff f α * multiHermite α x) *
        (hermiteCoeff g β * multiHermite β x)) =
        fun x ↦ (hermiteCoeff f α * hermiteCoeff g β) * (multiHermite α x * multiHermite β x) := by
      ext x; ring
    rw [hrew, integral_const_mul, integral_multiHermite_mul_multiHermite]
    split_ifs <;> ring
  simp_rw [hval]
  simp [hα]

/-- Squared `L²` norm of the degree-`m` Hermite projection. -/
theorem integral_hermiteProj_sq {k : ℕ} (m : ℕ) (f : (Fin k → ℝ) → ℝ) :
    ∫ x, hermiteProj m f x ^ 2 ∂stdGaussianPi k =
      ∑ α ∈ hermiteDegFinset k m, hermiteCoeff f α ^ 2 := by
  simp_rw [sq]; exact integral_hermiteProj_mul m f f

/-- Grouping an absolutely summable multi-index series by total degree `m = ∑ i, α i`. -/
theorem hasSum_by_hermiteDeg {k : ℕ} {c : (Fin k → ℕ) → ℝ} (hc : Summable c) :
    HasSum (fun m : ℕ ↦ ∑ α ∈ hermiteDegFinset k m, c α) (∑' α, c α) := by
  let e : (Σ m : ℕ, {α : Fin k → ℕ // α ∈ hermiteDegFinset k m}) ≃ (Fin k → ℕ) :=
    { toFun := fun p ↦ p.2.1
      invFun := fun α ↦ ⟨∑ i, α i, ⟨α, mem_hermiteDegFinset.mpr rfl⟩⟩
      left_inv := fun ⟨m, ⟨α, hα⟩⟩ ↦ by
        have hm : ∑ i, α i = m := mem_hermiteDegFinset.mp hα
        subst hm; rfl
      right_inv := fun _ ↦ rfl }
  have hsig : HasSum (fun p : Σ m : ℕ, {α // α ∈ hermiteDegFinset k m} ↦ c (e p)) (∑' α, c α) :=
    (e.hasSum_iff).mpr hc.hasSum
  refine hsig.sigma fun m ↦ ?_
  rw [← Finset.sum_attach (hermiteDegFinset k m)]
  exact hasSum_fintype (fun α : {α // α ∈ hermiteDegFinset k m} ↦ c α.1)

/-- Degree-graded Parseval identity for `f ∈ L²(stdGaussianPi k)`. -/
theorem hasSum_integral_hermiteProj_sq {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : MemLp f 2 (stdGaussianPi k)) :
    HasSum (fun m : ℕ ↦ ∫ x, hermiteProj m f x ^ 2 ∂stdGaussianPi k)
      (∫ x, f x ^ 2 ∂stdGaussianPi k) := by
  have hsq := hasSum_hermiteCoeff_sq hf
  have hgrp := hasSum_by_hermiteDeg hsq.summable
  rw [hsq.tsum_eq] at hgrp
  simp_rw [integral_hermiteProj_sq]; exact hgrp

/-- `hermiteDegFinset k 1` is the image of `Fin k` under `i ↦ Pi.single i 1`. -/
theorem hermiteDegFinset_one_eq_image (k : ℕ) :
    hermiteDegFinset k 1 = Finset.univ.image (fun i : Fin k ↦ Pi.single i (1 : ℕ)) := by
  ext α
  rw [mem_hermiteDegFinset, Finset.mem_image]
  constructor
  · intro hsum
    have hex : ∃ i : Fin k, α i ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum
    rcases hex with ⟨i₀, hi₀⟩
    refine ⟨i₀, Finset.mem_univ i₀, funext fun j ↦ ?_⟩
    by_cases hj : j = i₀
    · subst hj
      have hle : α j ≤ ∑ i, α i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      simp only [Pi.single_eq_same]; omega
    · simp only [Pi.single_eq_of_ne hj]
      by_contra hne
      have hpair : α i₀ + α j ≤ ∑ i, α i := by
        rw [← Finset.sum_pair (Ne.symm hj)]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  · rintro ⟨i, -, rfl⟩
    simp

/-- `multiHermite (Pi.single i 1) x = x i`. -/
@[simp]
theorem multiHermite_single_one {k : ℕ} (i : Fin k) (x : Fin k → ℝ) :
    multiHermite (Pi.single i 1) x = x i := by
  classical
  rw [multiHermite_def, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i,
      normalizedHermite ((Pi.single i (1 : ℕ) : Fin k → ℕ) j) (x j) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), normalizedHermite_zero]
  rw [hrest, one_mul, Pi.single_eq_same, normalizedHermite_one]

/-- The degree-`1` Hermite coefficient along coordinate `i` is `∫ x, f x * x i ∂stdGaussianPi k`. -/
theorem hermiteCoeff_single_one {k : ℕ} (f : (Fin k → ℝ) → ℝ) (i : Fin k) :
    hermiteCoeff f (Pi.single i 1) = ∫ x, f x * x i ∂stdGaussianPi k := by
  simp [hermiteCoeff_def]

/-- Explicit formula for the degree-`1` Hermite projection. -/
theorem hermiteProj_one_apply {k : ℕ} (f : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :
    hermiteProj 1 f x = ∑ i : Fin k, (∫ y, f y * y i ∂stdGaussianPi k) * x i := by
  have hinj : Function.Injective (fun i : Fin k ↦ Pi.single i (1 : ℕ)) := fun i j h ↦ by
    by_contra hij
    have := congr_fun h i
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
  rw [hermiteProj, hermiteDegFinset_one_eq_image, Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  simp [hermiteCoeff_single_one]

/-- Squared `L²` norm of the degree-`1` Hermite projection. -/
theorem integral_hermiteProj_one_sq {k : ℕ} (f : (Fin k → ℝ) → ℝ) :
    ∫ x, hermiteProj 1 f x ^ 2 ∂stdGaussianPi k =
      ∑ i : Fin k, (∫ y, f y * y i ∂stdGaussianPi k) ^ 2 := by
  have hinj : Function.Injective (fun i : Fin k ↦ Pi.single i (1 : ℕ)) := fun i j h ↦ by
    by_contra hij
    have := congr_fun h i
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
  rw [integral_hermiteProj_sq, hermiteDegFinset_one_eq_image,
    Finset.sum_image fun _ _ _ _ h ↦ hinj h]
  simp [hermiteCoeff_single_one]

private lemma integral_even_mul_exp {g G : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_even : ∀ x, g (-x) = g x) (hg_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ g x)
    (hG_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt G (g x * Real.exp (-x ^ 2 / 2)) x)
    (hG_tend : Tendsto G atTop (𝓝 0)) :
    ∫ x : ℝ, g x * Real.exp (-x ^ 2 / 2) = 2 * (-G 0) := by
  let f : ℝ → ℝ := fun x ↦ g x * Real.exp (-x ^ 2 / 2)
  have hf_cont : Continuous f :=
    hg_cont.mul (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2))
  have hhalf : ∫ x in Set.Ioi (0 : ℝ), f x = -G 0 := by
    simpa [sub_eq_neg_add] using integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv
      (fun x hx ↦ mul_nonneg (hg_nn x hx.le) (Real.exp_nonneg _)) hG_tend
  have hG_le : ∀ b : ℝ, 0 ≤ b → G b ≤ 0 := fun b hb ↦ by
    have hmono : MonotoneOn G (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun x hx ↦ (hG_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hG_deriv x (interior_subset hx)).hasDerivWithinAt)
        (fun x hx ↦ mul_nonneg (hg_nn x (interior_subset hx)) (Real.exp_nonneg _))
    exact ge_of_tendsto hG_tend ((Filter.eventually_ge_atTop b).mono fun t ht ↦
      hmono hb (hb.trans ht) ht)
  have hint_r : IntegrableOn f (Set.Ioi 0) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (-G 0) 0
      (fun b ↦ hf_cont.integrableOn_Ioc) tendsto_id
      (Filter.eventually_of_mem (Filter.eventually_gt_atTop (0 : ℝ)) fun b (hb : 0 < b) ↦ by
        have hcongr : ∫ x in (0 : ℝ)..b, ‖f x‖ = ∫ x in (0 : ℝ)..b, f x :=
          intervalIntegral.integral_congr fun x hx ↦
            Real.norm_of_nonneg (mul_nonneg (hg_nn x (Set.uIcc_of_le hb.le ▸ hx).1)
              (Real.exp_nonneg _))
        calc ∫ x in (0 : ℝ)..b, ‖f x‖ = ∫ x in (0 : ℝ)..b, f x := hcongr
          _ = G b - G 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun x hx ↦ hG_deriv x (Set.uIcc_of_le hb.le ▸ hx).1)
                (hf_cont.intervalIntegrable 0 b)
          _ ≤ -G 0 := by linarith [hG_le b hb.le])
  have hf_even : ∀ x, f (-x) = f x := fun x ↦ by dsimp [f]; rw [hg_even]; ring_nf
  have hint_l : IntegrableOn f (Set.Iic 0) volume := by
    have hio : IntegrableOn f (Set.Iio 0) volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have h1 : Integrable (f ∘ Neg.neg) (volume.restrict (Set.Ioi 0)) :=
        hint_r.congr_fun (fun x _ ↦ (hf_even x).symm) measurableSet_Ioi
      have hmap : Measure.map Neg.neg (volume.restrict (Set.Ioi (0 : ℝ))) =
          volume.restrict (Set.Iio 0) := by
        ext s hs
        rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
          Measure.restrict_apply hs,
          ← hmp.measure_preimage (hs.inter measurableSet_Iio).nullMeasurableSet]
        congr 1; ext x; simp
      rw [IntegrableOn, ← hmap]
      exact (integrable_map_measure hf_cont.aestronglyMeasurable
        measurable_neg.aemeasurable).mpr h1
    have h0 : IntegrableOn f ({0} : Set ℝ) volume :=
      (hf_cont.integrableOn_Icc (a := 0) (b := 0)).mono_set (by simp)
    rw [show Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq]]
    exact hio.union h0
  have hl : ∫ x in Set.Iio (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    have hmap : Measure.map Neg.neg (volume.restrict (Set.Ioi (0 : ℝ))) =
        volume.restrict (Set.Iio 0) := by
      ext s hs
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs,
        ← (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
          (hs.inter measurableSet_Iio).nullMeasurableSet]
      congr 1; ext x; simp
    rw [← hmap, integral_map measurable_neg.aemeasurable hf_cont.aestronglyMeasurable]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hf_even x
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_l hint_r,
    integral_Iic_eq_integral_Iio, hl, hhalf]
  ring

/-- First absolute moment of the standard Gaussian distribution: `𝔼[|Z|] = √(2 / π)`. -/
theorem integral_abs_stdGaussian :
    ∫ s : ℝ, |s| ∂gaussianReal 0 1 = √(2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hrew : (fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x|) =
      fun x ↦ (√(2 * Real.pi))⁻¹ * (|x| * Real.exp (-x ^ 2 / 2)) := by ext x; ring
  rw [hrew, integral_const_mul, integral_even_mul_exp (G := fun t ↦ -Real.exp (-t ^ 2 / 2))
    continuous_abs abs_neg (fun _ _ ↦ abs_nonneg _) (fun x hx ↦ by
      rw [abs_of_nonneg hx]
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
        convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; ring
      convert h1.exp.neg using 1; ring)
    (by
      have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const two_pos
      simpa using (Real.tendsto_exp_atBot.comp hsq).neg)]
  simp only [sq, zero_mul, neg_zero, zero_div, Real.exp_zero, neg_neg, mul_one]
  rw [Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le]
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hpi : (√Real.pi : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  field_simp; linarith

/-- Third absolute moment of the standard Gaussian distribution: `𝔼[|Z|³] = 2 * √(2 / π)`. -/
theorem integral_abs_cube_stdGaussian :
    ∫ s : ℝ, |s| ^ 3 ∂gaussianReal 0 1 = 2 * √(2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  have hrew : (fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * |x| ^ 3) =
      fun x ↦ (√(2 * Real.pi))⁻¹ * (|x| ^ 3 * Real.exp (-x ^ 2 / 2)) := by ext x; ring
  let F : ℝ → ℝ := fun t ↦ -(t ^ 2 + 2) * Real.exp (-t ^ 2 / 2)
  have hFtend : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ 6 * Real.exp (-t / 2)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with t ht
      rw [Real.norm_eq_abs]
      have habs : |F t| = (t ^ 2 + 2) * Real.exp (-t ^ 2 / 2) := by
        dsimp [F]; rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
      rw [habs]
      have hu : 0 ≤ (t ^ 2 - t) / 2 := by nlinarith
      have hexp := Real.sum_le_exp_of_nonneg hu 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
      calc (t ^ 2 + 2) * Real.exp (-t ^ 2 / 2)
          ≤ 6 * Real.exp ((t ^ 2 - t) / 2) * Real.exp (-t ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_nonneg _)
        _ = 6 * Real.exp (-t / 2) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · have hlin : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot :=
        tendsto_neg_atTop_atBot.atBot_div_const two_pos
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul 6
  rw [hrew, integral_const_mul, integral_even_mul_exp (G := F) (continuous_abs.pow 3)
    (g := fun x ↦ |x| ^ 3) (fun x ↦ by simp) (fun _ _ ↦ by positivity) (fun x hx ↦ by
      rw [abs_of_nonneg hx]
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2)) (-2 * x) x := by
        convert ((hasDerivAt_pow 2 x).add (hasDerivAt_const x 2)).neg using 1; ring
      have h2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
        convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; ring
      convert h1.mul h2.exp using 1; ring) hFtend]
  simp only [F, sq, zero_mul, zero_add, neg_zero, zero_div, Real.exp_zero, mul_one, neg_neg]
  rw [Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le]
  have h2 : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hpi : (√Real.pi : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  field_simp; nlinarith

/-- Any measurable function `f : ℝ^k → ℝ` with `|f| ≤ 1` a.e. has degree-`1` Gaussian Hermite
energy `∫ x, (P_1 f x)² ≤ 2 / π`. -/
theorem integral_hermiteProj_one_sq_le_two_div_pi {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf_meas : AEStronglyMeasurable f (stdGaussianPi k))
    (hf_le : ∀ᵐ x ∂stdGaussianPi k, |f x| ≤ 1) :
    ∫ x, hermiteProj 1 f x ^ 2 ∂stdGaussianPi k ≤ 2 / Real.pi := by
  let v : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 fun i ↦ ∫ x, f x * x i ∂stdGaussianPi k
  have hnorm_sq : ∫ x, hermiteProj 1 f x ^ 2 ∂stdGaussianPi k = ‖v‖ ^ 2 := by
    rw [integral_hermiteProj_one_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
  rw [hnorm_sq]
  by_cases hv : ‖v‖ = 0
  · rw [hv, zero_pow two_ne_zero]; positivity
  have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
  let u : EuclideanSpace ℝ (Fin k) := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv]
  have hf_lp : MemLp f 2 (stdGaussianPi k) :=
    MemLp.of_bound hf_meas 1 (hf_le.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have hcoord_int : ∀ i : Fin k, Integrable (fun x : Fin k → ℝ ↦ f x * x i) (stdGaussianPi k) :=
    fun i ↦ by
      have hxi : MemLp (fun x : Fin k → ℝ ↦ x i) 2 (stdGaussianPi k) := by
        exact (memLp_multiHermite (Pi.single i (1 : ℕ))).ae_eq
          (Eventually.of_forall (multiHermite_single_one i))
      exact hf_lp.integrable_mul hxi
  have hlin_law : (stdGaussianPi k).map (fun x : Fin k → ℝ ↦ ⟪u, WithLp.toLp 2 x⟫_ℝ) =
      gaussianReal 0 1 := by
    have hmp := measurePreserving_toLp_pi_gaussianReal (Fin k)
    have h1 := stdGaussian_map_inner u
    have hu_nn : ‖u‖₊ ^ 2 = (1 : ℝ≥0) := by ext; push_cast; rw [hu, one_pow]
    rw [hu_nn] at h1
    have hmap := (Measure.map_map (μ := stdGaussianPi k)
      (g := fun y : EuclideanSpace ℝ (Fin k) ↦ ⟪u, y⟫_ℝ)
      (f := WithLp.toLp 2)
      (continuous_const.inner continuous_id).measurable
      (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k ↦ ℝ)).measurable).symm
    exact hmap.trans (by rw [hmp.map_eq, h1])
  have hdot : ‖v‖ = ∫ x, f x * ⟪u, WithLp.toLp 2 x⟫_ℝ ∂stdGaussianPi k := by
    have hexp : (fun x : Fin k → ℝ ↦ f x * ⟪u, WithLp.toLp 2 x⟫_ℝ) =
        fun x ↦ ∑ i : Fin k, u i * (f x * x i) := by
      ext x; rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
    rw [hexp, integral_finsetSum _ fun i _ ↦ (hcoord_int i).const_mul (u i)]
    simp_rw [integral_const_mul]
    have hsum : ∑ i : Fin k, u i * (∫ x, f x * x i ∂stdGaussianPi k) = ‖v‖⁻¹ * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (‖v‖⁻¹ * v i) * v i = ‖v‖⁻¹ * ‖v i‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs]; ring
    rw [hsum, sq, inv_mul_cancel_left₀ hv]
  have habs_int : Integrable (fun x : Fin k → ℝ ↦ |⟪u, WithLp.toLp 2 x⟫_ℝ|) (stdGaussianPi k) := by
    have h1 : Integrable (fun s : ℝ ↦ |s|) (gaussianReal 0 1) := by
      have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) :=
        (memLp_normalizedHermite 1).ae_eq (Eventually.of_forall normalizedHermite_one)
      exact (hm.integrable one_le_two).abs
    rw [← hlin_law] at h1
    exact h1.comp_measurable
      ((continuous_const.inner
        (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k ↦ ℝ))).measurable)
  have hle : ‖v‖ ≤ √(2 / Real.pi) := by
    calc ‖v‖ = ∫ x, f x * ⟪u, WithLp.toLp 2 x⟫_ℝ ∂stdGaussianPi k := hdot
      _ ≤ ∫ x, |f x * ⟪u, WithLp.toLp 2 x⟫_ℝ| ∂stdGaussianPi k :=
          le_trans (le_abs_self _) (abs_integral_le_integral_abs)
      _ ≤ ∫ x, |⟪u, WithLp.toLp 2 x⟫_ℝ| ∂stdGaussianPi k := by
          refine integral_mono_ae ?_ habs_int ?_
          · exact Integrable.mono' habs_int
              (continuous_abs.comp_aestronglyMeasurable (hf_meas.mul (continuous_const.inner
                (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k ↦ ℝ))).aestronglyMeasurable))
              (hf_le.mono fun x hx ↦ by
                rw [Real.norm_eq_abs, abs_abs, abs_mul]
                exact mul_le_of_le_one_left (abs_nonneg _) hx)
          · filter_upwards [hf_le] with x hx
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx
      _ = ∫ s, |s| ∂gaussianReal 0 1 := by
          rw [← hlin_law, integral_map
            (continuous_const.inner
              (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin k ↦ ℝ))).aemeasurable
            continuous_abs.aestronglyMeasurable]
      _ = √(2 / Real.pi) := integral_abs_stdGaussian
  calc ‖v‖ ^ 2 ≤ √(2 / Real.pi) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hle 2
    _ = 2 / Real.pi := Real.sq_sqrt (by positivity)

/-- The degree-`m` Maclaurin coefficient `b_m(f, g)` of `gaussianCorr f g`. -/
@[expose] noncomputable def gaussianCorrCoeff {k : ℕ} (f g : (Fin k → ℝ) → ℝ) (m : ℕ) : ℝ :=
  (Real.pi / 2) * ∑ α ∈ hermiteDegFinset k m, hermiteCoeff f α * hermiteCoeff g α

/-- Finite-sum Hermite expansion of `gaussianCorrCoeff`. -/
theorem gaussianCorrCoeff_eq_sum {k : ℕ} (f g : (Fin k → ℝ) → ℝ) (m : ℕ) :
    gaussianCorrCoeff f g m =
      (Real.pi / 2) * ∑ α ∈ hermiteDegFinset k m, hermiteCoeff f α * hermiteCoeff g α :=
  rfl

/-- `b_m(f, g) = (π / 2) * ⟪P_m f, P_m g⟫_{L²(N(0, I_k))}`. -/
theorem gaussianCorrCoeff_eq_integral_hermiteProj {k : ℕ} (f g : (Fin k → ℝ) → ℝ) (m : ℕ) :
    gaussianCorrCoeff f g m =
      (Real.pi / 2) * ∫ x, hermiteProj m f x * hermiteProj m g x ∂stdGaussianPi k := by
  rw [gaussianCorrCoeff, integral_hermiteProj_mul]

/-- The Maclaurin coefficients `b_m(f, g)` are absolutely summable (`∑' m, |b_m| ≤ (π / 2) ‖f‖ ‖g‖`
in `ℓ¹`). -/
theorem summable_abs_gaussianCorrCoeff {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : MemLp f 2 (stdGaussianPi k)) (hg : MemLp g 2 (stdGaussianPi k)) :
    Summable fun m : ℕ ↦ |gaussianCorrCoeff f g m| := by
  have hgrp := (hasSum_by_hermiteDeg (summable_abs_hermiteCoeff_mul hf hg)).summable.mul_left
    (Real.pi / 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_) hgrp
  rw [gaussianCorrCoeff, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

/-- Convergent Maclaurin expansion `H_{f,g}(t) = ∑' m, b_m(f, g) * t ^ m` on `[-1, 1]`. -/
theorem hasSum_gaussianCorrCoeff {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : MemLp f 2 (stdGaussianPi k)) (hg : MemLp g 2 (stdGaussianPi k))
    {t : ℝ} (ht : |t| ≤ 1) :
    HasSum (fun m : ℕ ↦ gaussianCorrCoeff f g m * t ^ m) (gaussianCorr f g t) := by
  have hsum : Summable fun α : Fin k → ℕ ↦
      t ^ (∑ i, α i) * (hermiteCoeff f α * hermiteCoeff g α) :=
    Summable.of_norm_bounded (summable_abs_hermiteCoeff_mul hf hg) fun α ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
  rw [gaussianCorr_eq_tsum_hermiteCoeff hf hg ht]
  refine ((hasSum_by_hermiteDeg hsum).mul_left (Real.pi / 2)).congr_fun fun m ↦ ?_
  rw [gaussianCorrCoeff, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [mem_hermiteDegFinset.mp hα, mul_comm]

/-- All even-degree correlation coefficients vanish for odd Gaussian sign functions. -/
theorem gaussianCorrCoeff_eq_zero_of_even {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : IsOddSignFun f) {m : ℕ} (hm : Even m) :
    gaussianCorrCoeff f g m = 0 := by
  rw [gaussianCorrCoeff]
  convert mul_zero (Real.pi / 2)
  exact Finset.sum_eq_zero fun α hα ↦ by
    rw [hf.hermiteCoeff_eq_zero_of_even (mem_hermiteDegFinset.mp hα ▸ hm), zero_mul]

/-- `|b_1(f, g)| ≤ 1` for every pair of odd Gaussian sign functions `f, g`. -/
theorem abs_gaussianCorrCoeff_one_le_one {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : IsOddSignFun f) (hg : IsOddSignFun g) :
    |gaussianCorrCoeff f g 1| ≤ 1 := by
  have hf1 : ∫ x, hermiteProj 1 f x ^ 2 ∂stdGaussianPi k ≤ 2 / Real.pi :=
    integral_hermiteProj_one_sq_le_two_div_pi hf.measurable.aestronglyMeasurable
      (hf.ae_abs_eq_one.mono fun _ h ↦ h.le)
  have hg1 : ∫ x, hermiteProj 1 g x ^ 2 ∂stdGaussianPi k ≤ 2 / Real.pi :=
    integral_hermiteProj_one_sq_le_two_div_pi hg.measurable.aestronglyMeasurable
      (hg.ae_abs_eq_one.mono fun _ h ↦ h.le)
  have hmean : |∫ x, hermiteProj 1 f x * hermiteProj 1 g x ∂stdGaussianPi k| ≤ 2 / Real.pi := by
    have h1 : Integrable (fun x ↦ hermiteProj 1 f x * hermiteProj 1 g x) (stdGaussianPi k) :=
      (memLp_hermiteProj 1 f).integrable_mul (memLp_hermiteProj 1 g)
    have h2f := (memLp_hermiteProj 1 f).integrable_sq
    have h2g := (memLp_hermiteProj 1 g).integrable_sq
    have hpos : ∫ x, hermiteProj 1 f x * hermiteProj 1 g x ∂stdGaussianPi k ≤ 2 / Real.pi := by
      have hle : ∫ x, 2 * (hermiteProj 1 f x * hermiteProj 1 g x) ∂stdGaussianPi k ≤
          ∫ x, (hermiteProj 1 f x ^ 2 + hermiteProj 1 g x ^ 2) ∂stdGaussianPi k :=
        integral_mono (h1.const_mul 2)
          (h2f.add h2g) fun x ↦ by
          dsimp; nlinarith [sq_nonneg (hermiteProj 1 f x -
            hermiteProj 1 g x)]
      rw [integral_const_mul, integral_add h2f h2g] at hle
      linarith
    have hneg : -(2 / Real.pi) ≤ ∫ x, hermiteProj 1 f x * hermiteProj 1 g x ∂stdGaussianPi k := by
      have hle : ∫ x, -(2 * (hermiteProj 1 f x * hermiteProj 1 g x)) ∂stdGaussianPi k ≤
          ∫ x, (hermiteProj 1 f x ^ 2 + hermiteProj 1 g x ^ 2) ∂stdGaussianPi k :=
        integral_mono (h1.const_mul 2).neg (h2f.add h2g) fun x ↦ by
          dsimp; nlinarith [sq_nonneg (hermiteProj 1 f x + hermiteProj 1 g x)]
      rw [integral_neg, integral_const_mul, integral_add h2f h2g] at hle
      linarith
    exact abs_le.mpr ⟨hneg, hpos⟩
  rw [gaussianCorrCoeff_eq_integral_hermiteProj, abs_mul, abs_of_pos (by positivity)]
  calc (Real.pi / 2) * |∫ x, hermiteProj 1 f x * hermiteProj 1 g x ∂stdGaussianPi k|
      ≤ (Real.pi / 2) * (2 / Real.pi) := mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = 1 := by have := Real.pi_ne_zero; field_simp

/-- The third orthonormal probabilist Hermite polynomial is `ψ_3(x) = (x ^ 3 - 3 * x) / √6`. -/
theorem normalizedHermite_three (x : ℝ) :
    normalizedHermite 3 x = (x ^ 3 - 3 * x) / √6 := by
  rw [normalizedHermite_def]
  have h3 : Polynomial.hermite 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
      rw [Polynomial.hermite_succ_succ, Polynomial.hermite_one, Polynomial.hermite_zero]; simp; ring
    rw [Polynomial.hermite_succ_succ, h2, Polynomial.hermite_one]; ring
  rw [h3]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat,
    map_sub, map_pow, map_mul, map_ofNat, Polynomial.aeval_X]

/-- Hyperplane rounding achieves `b_1 = 1`. -/
theorem gaussianCorrCoeff_hyperplaneSign_one :
    gaussianCorrCoeff hyperplaneSign hyperplaneSign 1 = 1 := by
  rw [gaussianCorrCoeff_eq_integral_hermiteProj]
  have hsq : ∫ x, hermiteProj 1 hyperplaneSign x * hermiteProj 1 hyperplaneSign x
      ∂stdGaussianPi 1 = (∫ y, hyperplaneSign y * y 0 ∂stdGaussianPi 1) ^ 2 := by
    simpa [← sq] using integral_hermiteProj_one_sq hyperplaneSign
  rw [hsq]
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have hint : ∫ y : Fin 1 → ℝ, hyperplaneSign y * y 0 ∂stdGaussianPi 1 =
      ∫ s : ℝ, realSign s * s ∂gaussianReal 0 1 := by
    have hmap := integral_map (μ := stdGaussianPi 1) (φ := fun y : Fin 1 → ℝ ↦ y 0)
      (f := fun s : ℝ ↦ realSign s * s) (measurable_pi_apply 0).aemeasurable
      (measurable_realSign.mul measurable_id).aestronglyMeasurable
    exact hmap.symm.trans (by rw [show (fun y : Fin 1 → ℝ ↦ y 0) = Function.eval 0 from rfl,
      hmp.map_eq])
  have hsgn : ∀ s : ℝ, realSign s * s = |s| := fun s ↦ by
    rcases lt_trichotomy s 0 with h | rfl | h
    · rw [realSign_of_neg h, abs_of_neg h]; ring
    · simp
    · rw [realSign_of_pos h, abs_of_pos h, one_mul]
  simp_rw [hint, hsgn, integral_abs_stdGaussian, Real.sq_sqrt (show 0 ≤ 2 / Real.pi by positivity)]
  have := Real.pi_ne_zero; field_simp

/-- Hyperplane rounding achieves `b_3 = 1 / 6`. -/
theorem gaussianCorrCoeff_hyperplaneSign_three :
    gaussianCorrCoeff hyperplaneSign hyperplaneSign 3 = 1 / 6 := by
  have hdeg : hermiteDegFinset 1 3 = {fun _ : Fin 1 ↦ 3} := by
    ext α; simp [funext_iff]
  rw [gaussianCorrCoeff, hdeg, Finset.sum_singleton, ← sq]
  have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
  have hc : hermiteCoeff hyperplaneSign (fun _ : Fin 1 ↦ 3) =
      ∫ s : ℝ, realSign s * normalizedHermite 3 s ∂gaussianReal 0 1 := by
    rw [hermiteCoeff_def]
    have hfn : (fun y : Fin 1 → ℝ ↦ hyperplaneSign y * multiHermite (fun _ ↦ 3) y) =
        fun y ↦ realSign (y 0) * normalizedHermite 3 (y 0) := by
      ext y; simp [hyperplaneSign_apply, multiHermite_def]
    rw [hfn]
    have hmap := integral_map (μ := stdGaussianPi 1) (φ := fun y : Fin 1 → ℝ ↦ y 0)
      (f := fun s : ℝ ↦ realSign s * normalizedHermite 3 s) (measurable_pi_apply 0).aemeasurable
      (measurable_realSign.mul (continuous_normalizedHermite 3).measurable).aestronglyMeasurable
    exact hmap.symm.trans (by rw [show (fun y : Fin 1 → ℝ ↦ y 0) = Function.eval 0 from rfl,
      hmp.map_eq])
  have hrew : ∀ s : ℝ, realSign s * normalizedHermite 3 s = (|s| ^ 3 - 3 * |s|) / √6 := fun s ↦ by
    rw [normalizedHermite_three]
    rcases lt_trichotomy s 0 with h | rfl | h
    · rw [realSign_of_neg h, abs_of_neg h]; ring
    · simp
    · rw [realSign_of_pos h, abs_of_pos h, one_mul]
  have habs1 : Integrable (fun s : ℝ ↦ |s|) (gaussianReal 0 1) :=
    (((memLp_normalizedHermite 1).ae_eq
      (Eventually.of_forall normalizedHermite_one)).integrable one_le_two).norm
  have hdom4 : Integrable (fun s : ℝ ↦ 3 + 4 * normalizedHermite 2 s ^ 2) (gaussianReal 0 1) :=
    (integrable_const 3).add (((memLp_normalizedHermite 2).integrable_sq).const_mul 4)
  have habs3 : Integrable (fun s : ℝ ↦ |s| ^ 3) (gaussianReal 0 1) := by
    refine hdom4.mono' (continuous_abs.pow 3).aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), normalizedHermite_two, div_pow,
      Real.sq_sqrt two_pos.le]
    have hs4 : s ^ 4 ≤ 2 + 4 * ((s ^ 2 - 1) ^ 2 / 2) := by nlinarith [sq_nonneg (s ^ 2 - 2)]
    have habs4 : |s| ^ 4 = s ^ 4 := by
      calc |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
        _ = s ^ 4 := by rw [sq_abs]; ring
    by_cases hs : |s| ≤ 1
    · linarith [pow_le_one₀ (abs_nonneg s) (n := 3) hs, sq_nonneg (s ^ 2 - 1)]
    · push Not at hs
      have : |s| ^ 3 ≤ |s| ^ 4 := by nlinarith [pow_nonneg (abs_nonneg s) 3]
      linarith
  rw [hc]
  simp_rw [hrew, div_eq_mul_inv]
  rw [integral_mul_const, integral_sub habs3 (habs1.const_mul 3), integral_const_mul,
    integral_abs_cube_stdGaussian, integral_abs_stdGaussian]
  have hval : (2 * √(2 / Real.pi) - 3 * √(2 / Real.pi)) * (√6)⁻¹ = -√(2 / Real.pi) / √6 := by ring
  rw [hval, div_pow, neg_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
  have := Real.pi_ne_zero; field_simp

/-! ### Constructive power-series reversion and cubic inverse-majorant barrier -/

/-- The degree-`r` coefficient of the `m`-th Cauchy power `(∑ j, a j * z ^ j) ^ m`. -/
def cauchyPow (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, r => if r = 0 then 1 else 0
  | m + 1, r => ∑ j ∈ Finset.range (r + 1), a j * cauchyPow a m (r - j)

@[simp]
private lemma cauchyPow_zero (a : ℕ → ℝ) (r : ℕ) :
    cauchyPow a 0 r = if r = 0 then 1 else 0 := rfl

private lemma cauchyPow_one (a : ℕ → ℝ) (r : ℕ) : cauchyPow a 1 r = a r := by
  rw [cauchyPow, Finset.sum_eq_single r
    (fun j hj hne ↦ by have := Finset.mem_range.mp hj; simp [show r - j ≠ 0 by omega])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h)]
  simp

private lemma cauchyPow_eq_zero_of_lt {a : ℕ → ℝ} (ha0 : a 0 = 0) :
    ∀ {m r : ℕ}, r < m → cauchyPow a m r = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, r, h => by
    rw [cauchyPow]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle := Finset.mem_range.mp hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [ha0]
    · rw [cauchyPow_eq_zero_of_lt ha0 (by omega), mul_zero]

private lemma cauchyPow_diag {a : ℕ → ℝ} (ha0 : a 0 = 0) :
    ∀ m : ℕ, cauchyPow a m m = a 1 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [cauchyPow]
    have hsingle : ∀ j ∈ Finset.range (m + 2), j ≠ 1 → a j * cauchyPow a m (m + 1 - j) = 0 := by
      intro j hj hne
      have hjle := Finset.mem_range.mp hj
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [ha0]
      · rw [cauchyPow_eq_zero_of_lt ha0 (by omega), mul_zero]
    rw [Finset.sum_eq_single 1 (fun j hj hne ↦ hsingle j hj hne)
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    simp [cauchyPow_diag ha0 m, pow_succ']

private lemma cauchyPow_congr {a b : ℕ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    ∀ {m r N : ℕ}, (∀ j ≤ N, a j = b j) → r ≤ N + m - 1 → 2 ≤ m →
      cauchyPow a m r = cauchyPow b m r := by
  intro m
  induction m with
  | zero => intro _ _ _ _ hm; omega
  | succ m ih =>
    intro r N hagree hr hm
    rw [cauchyPow, cauchyPow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [ha0, hb0]
    rcases lt_or_ge (r - j) m with hlt | hge
    · rw [cauchyPow_eq_zero_of_lt ha0 hlt, cauchyPow_eq_zero_of_lt hb0 hlt, mul_zero, mul_zero]
    have hjle : j ≤ N := by omega
    rw [hagree j hjle]
    rcases eq_or_ne m 1 with rfl | hm1
    · rw [cauchyPow_one, cauchyPow_one, hagree (r - j) (by omega)]
    · rw [ih hagree (by omega) (by omega)]

private lemma abs_cauchyPow_le (a : ℕ → ℝ) :
    ∀ m r : ℕ, |cauchyPow a m r| ≤ cauchyPow (fun j ↦ |a j|) m r
  | 0, r => by dsimp [cauchyPow]; split_ifs <;> norm_num
  | m + 1, r => by
    rw [cauchyPow, cauchyPow]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_cauchyPow_le a m (r - j)) (abs_nonneg _)

private lemma cauchyPow_nonneg {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ∀ m r : ℕ, 0 ≤ cauchyPow c m r
  | 0, r => by dsimp [cauchyPow]; split_ifs <;> norm_num
  | m + 1, r => Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc j) (cauchyPow_nonneg hc m (r - j))

private lemma cauchyPow_scale (a : ℕ → ℝ) (z : ℝ) :
    ∀ m r : ℕ, cauchyPow (fun j ↦ a j * z ^ j) m r = cauchyPow a m r * z ^ r
  | 0, r => by dsimp [cauchyPow]; split_ifs with h <;> simp [h]
  | m + 1, r => by
    rw [cauchyPow, cauchyPow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [cauchyPow_scale a z m (r - j)]
    calc a j * z ^ j * (cauchyPow a m (r - j) * z ^ (r - j))
        = a j * cauchyPow a m (r - j) * (z ^ j * z ^ (r - j)) := by ring
      _ = a j * cauchyPow a m (r - j) * z ^ r := by rw [← pow_add, Nat.add_sub_of_le hjle]

private lemma sum_cauchyPow_le_pow {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ∀ m N : ℕ, ∑ r ∈ Finset.range (N + 1), cauchyPow c m r ≤
      (∑ j ∈ Finset.range (N + 1), c j) ^ m
  | 0, N => by
    rw [pow_zero, Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (by simp)]; simp
  | m + 1, N => by
    calc ∑ r ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (r + 1), c j * cauchyPow c m (r - j)
        = ∑ j ∈ Finset.range (N + 1), c j *
            ∑ u ∈ Finset.range (N - j + 1), cauchyPow c m u := by
          have hs1 := (Finset.sum_sigma (Finset.range (N + 1)) (fun r ↦ Finset.range (r + 1))
            (fun p ↦ c p.2 * cauchyPow c m (p.1 - p.2))).symm
          have hs2 := (Finset.sum_sigma (Finset.range (N + 1)) (fun j ↦ Finset.range (N - j + 1))
            (fun p ↦ c p.1 * cauchyPow c m p.2)).symm
          rw [hs1]; symm; simp_rw [Finset.mul_sum]; rw [hs2]
          refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
          · intro ⟨j, u⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
          · intro ⟨j₁, u₁⟩ _ ⟨j₂, u₂⟩ _ h
            simp only [Sigma.mk.inj_iff] at h
            rcases h with ⟨h1, h2⟩
            have hj : j₁ = j₂ := eq_of_heq h2
            subst hj
            exact Sigma.ext rfl (heq_of_eq (Nat.add_left_cancel h1))
          · intro ⟨r, j⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
            exact ⟨⟨j, r - j⟩, by simp; omega, Sigma.ext (show j + (r - j) = r by omega) HEq.rfl⟩
          · intro ⟨j, u⟩ _; simp
      _ ≤ ∑ j ∈ Finset.range (N + 1), c j * (∑ i ∈ Finset.range (N + 1), c i) ^ m := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hc j)
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun r _ _ ↦ cauchyPow_nonneg hc m r)).trans
            (sum_cauchyPow_le_pow hc m N)
      _ = (∑ j ∈ Finset.range (N + 1), c j) ^ (m + 1) := by
          rw [← Finset.sum_mul, pow_succ']

private lemma sum_cauchyPow_step_le_pow {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) (hc0 : c 0 = 0)
    {m R : ℕ} (hm : 2 ≤ m) :
    ∑ r ∈ Finset.range (R + 2), cauchyPow c m r ≤ (∑ j ∈ Finset.range (R + 1), c j) ^ m := by
  let c' : ℕ → ℝ := fun j ↦ if j ≤ R then c j else 0
  have hc'_nn : ∀ j, 0 ≤ c' j := fun j ↦ by dsimp [c']; split_ifs <;> [exact hc j; exact le_rfl]
  have hc'0 : c' 0 = 0 := by simp [c', hc0]
  have heq : ∀ r ∈ Finset.range (R + 2), cauchyPow c m r = cauchyPow c' m r := fun r hr ↦
    cauchyPow_congr (N := R) hc0 hc'0 (fun j hj ↦ by simp only [c', hj, ↓reduceIte])
      (by have := Finset.mem_range.mp hr; omega) hm
  rw [Finset.sum_congr rfl heq]
  refine (sum_cauchyPow_le_pow hc'_nn m (R + 1)).trans ?_
  have hsum_eq : ∑ j ∈ Finset.range (R + 2), c' j = ∑ j ∈ Finset.range (R + 1), c j := by
    rw [Finset.sum_range_succ]
    have : c' (R + 1) = 0 := by simp [c']
    rw [this, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [c', Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  rw [hsum_eq]

private lemma cauchyPow_eq_zero_of_odd {a : ℕ → ℝ} (hodd : ∀ j, Even j → a j = 0) :
    ∀ m r : ℕ, (Even m ↔ Odd r) → cauchyPow a m r = 0
  | 0, r, h => by
    have hr : r ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero (h.mp Even.zero))
    simp [hr]
  | m + 1, r, h => by
    rw [cauchyPow]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases Nat.even_or_odd j with hj_ev | hj_od
    · rw [hodd j hj_ev, zero_mul]
    · rw [cauchyPow_eq_zero_of_odd hodd m (r - j) ?_, mul_zero]
      have hpar : Even m ↔ Even r := by
        rw [Nat.even_add_one, ← Nat.not_even_iff_odd] at h
        tauto
      have hsub : Odd (r - j) ↔ Even r := by
        have hr_eq : r = (r - j) + j := (Nat.sub_add_cancel hjle).symm
        rcases hj_od with ⟨q, rfl⟩
        rcases Nat.even_or_odd (r - (2 * q + 1)) with ⟨p, hp⟩ | ⟨p, hp⟩
        · constructor
          · intro ho; exfalso; exact Nat.not_even_iff_odd.mpr ho ⟨p, hp⟩
          · intro ⟨s, hs⟩; omega
        · constructor
          · intro _; exact ⟨p + q + 1, by omega⟩
          · intro _; exact ⟨p, hp⟩
      exact hpar.trans hsub.symm

private lemma hasSum_cauchyPow {a : ℕ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsum : Summable fun j ↦ |a j| * ρ ^ j) (m : ℕ) :
    Summable (fun r ↦ cauchyPow (fun j ↦ |a j|) m r * ρ ^ r) ∧
      (∀ z : ℝ, |z| ≤ ρ → HasSum (fun r ↦ cauchyPow a m r * z ^ r) ((∑' j, a j * z ^ j) ^ m)) := by
  induction m with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun r hr ↦ ?_, fun z _ ↦ ?_⟩
    · have hne : r ≠ 0 := by simpa using hr
      simp [hne]
    · rw [pow_zero]
      simpa using (hasSum_single (f := fun r ↦ cauchyPow a 0 r * z ^ r) 0 fun r hr ↦ by simp [hr])
  | succ m ih =>
    obtain ⟨hsm, hpow⟩ := ih
    have hsn := summable_sum_mul_antidiagonal_of_summable_norm'
      (f := fun j ↦ |a j| * ρ ^ j) (g := fun u ↦ cauchyPow (fun j ↦ |a j|) m u * ρ ^ u)
      (hsum.congr fun j ↦ (Real.norm_of_nonneg (by positivity)).symm) hsum
      (hsm.congr fun u ↦ (Real.norm_of_nonneg
        (mul_nonneg (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) m u) (pow_nonneg hρ u))).symm) hsm
    have hsm1 : Summable (fun r ↦ cauchyPow (fun j ↦ |a j|) (m + 1) r * ρ ^ r) := by
      refine hsn.congr fun r ↦ ?_
      rw [← cauchyPow_scale, cauchyPow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [cauchyPow_scale]
    refine ⟨hsm1, fun z hz ↦ ?_⟩
    have hza : Summable fun j ↦ ‖a j * z ^ j‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz j) (abs_nonneg _)) hsum
    have hzm : Summable fun u ↦ ‖cauchyPow a m u * z ^ u‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (abs_cauchyPow_le a m u) (pow_le_pow_left₀ (abs_nonneg z) hz u)
          (pow_nonneg (abs_nonneg z) u) (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) m u)) hsm
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hza hzm
    have hzm' : Summable fun r ↦ cauchyPow a (m + 1) r * z ^ r :=
      Summable.of_norm_bounded hsm1 fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (abs_cauchyPow_le a (m + 1) r) (pow_le_pow_left₀ (abs_nonneg z) hz r)
          (pow_nonneg (abs_nonneg z) r) (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) (m + 1) r)
    have hanti : ∀ r : ℕ,
        (∑ kl ∈ Finset.antidiagonal r, (a kl.1 * z ^ kl.1) * (cauchyPow a m kl.2 * z ^ kl.2)) =
          cauchyPow a (m + 1) r * z ^ r := fun r ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← cauchyPow_scale, cauchyPow]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [cauchyPow_scale]
    simp_rw [hanti] at hcauchy
    rw [pow_succ', ← (hpow z hz).tsum_eq, hcauchy]
    exact hzm'.hasSum

private lemma tsum_cauchyPow_nonneg_eq_pow {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsum : Summable fun j ↦ c j * ρ ^ j) (m : ℕ) :
    ∑' r, cauchyPow c m r * ρ ^ r = (∑' j, c j * ρ ^ j) ^ m := by
  have hsum_abs : Summable fun j ↦ |c j| * ρ ^ j :=
    hsum.congr fun j ↦ by rw [abs_of_nonneg (hc j)]
  have h := (hasSum_cauchyPow hρ hsum_abs m).2 ρ (abs_of_nonneg hρ).le
  exact h.tsum_eq

private noncomputable def seriesInvTrunc (b : ℕ → ℝ) : ℕ → (ℕ → ℝ)
  | 0 => fun _ ↦ 0
  | 1 => fun j ↦ if j = 1 then (b 1)⁻¹ else 0
  | R + 2 =>
    let prev := seriesInvTrunc b (R + 1)
    let next := -(b 1)⁻¹ * ∑ m ∈ Finset.Icc 2 (R + 2), b m * cauchyPow prev m (R + 2)
    fun j ↦ if j = R + 2 then next else prev j

private lemma seriesInvTrunc_zero (b : ℕ → ℝ) : ∀ R, seriesInvTrunc b R 0 = 0
  | 0 => rfl
  | 1 => by simp [seriesInvTrunc]
  | R + 2 => by simp [seriesInvTrunc, seriesInvTrunc_zero b (R + 1)]

private lemma seriesInvTrunc_eq_of_le (b : ℕ → ℝ) {j : ℕ} :
    ∀ {R₁ R₂ : ℕ}, j ≤ R₁ → R₁ ≤ R₂ → seriesInvTrunc b R₂ j = seriesInvTrunc b R₁ j := by
  intro R₁ R₂ hj hle
  induction hle with
  | refl => rfl
  | @step R hle ih =>
    have hjR : j ≤ R := hj.trans hle
    rcases R with _ | R
    · have hj0 : j = 0 := by omega
      subst hj0; simp [seriesInvTrunc_zero]
    · have hne : j ≠ R + 2 := by omega
      simp [seriesInvTrunc, hne, ih]

/-- The formal compositional inverse coefficients `(a_r)_{r ≥ 0}` of a power series
`H(t) = ∑ m, b m * t ^ m` with `b 0 = 0` and `b 1 ≠ 0`. -/
noncomputable def seriesInverseCoeff (b : ℕ → ℝ) (r : ℕ) : ℝ :=
  seriesInvTrunc b r r

/-- `seriesInverseCoeff b 0 = 0`. -/
@[simp]
theorem seriesInverseCoeff_zero (b : ℕ → ℝ) : seriesInverseCoeff b 0 = 0 := by
  simp [seriesInverseCoeff, seriesInvTrunc]

/-- `seriesInverseCoeff b 1 = (b 1)⁻¹`. -/
@[simp]
theorem seriesInverseCoeff_one (b : ℕ → ℝ) : seriesInverseCoeff b 1 = (b 1)⁻¹ := by
  simp [seriesInverseCoeff, seriesInvTrunc]

private lemma seriesInvTrunc_agree (b : ℕ → ℝ) {j R : ℕ} (hj : j ≤ R) :
    seriesInvTrunc b R j = seriesInverseCoeff b j :=
  seriesInvTrunc_eq_of_le b le_rfl hj

/-- Recursion satisfied by `seriesInverseCoeff b` for every `r ≥ 2`. -/
theorem seriesInverseCoeff_of_two_le (b : ℕ → ℝ) {r : ℕ} (hr : 2 ≤ r) :
    seriesInverseCoeff b r =
      -(b 1)⁻¹ * ∑ m ∈ Finset.Icc 2 r, b m * cauchyPow (seriesInverseCoeff b) m r := by
  obtain ⟨R, rfl⟩ : ∃ R, r = R + 2 := ⟨r - 2, by omega⟩
  dsimp [seriesInverseCoeff, seriesInvTrunc]
  simp only [↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  congr 1
  exact cauchyPow_congr (seriesInvTrunc_zero b (R + 1)) (seriesInverseCoeff_zero b)
    (fun j hj ↦ seriesInvTrunc_agree b hj) (by omega) hm.1

/-- Formal composition identity `(H ∘ G)_r = δ_{r, 1}` for `seriesInverseCoeff b`. -/
theorem seriesInverseCoeff_comp_eq {b : ℕ → ℝ} (hb1 : b 1 ≠ 0) (r : ℕ) :
    b 1 * seriesInverseCoeff b r +
      ∑ m ∈ Finset.Icc 2 r, b m * cauchyPow (seriesInverseCoeff b) m r =
      if r = 1 then 1 else 0 := by
  rcases r with _ | _ | R
  · simp
  · simp [mul_inv_cancel₀ hb1]
  · rw [seriesInverseCoeff_of_two_le b (by omega)]
    have : R + 2 ≠ 1 := by omega
    simp only [this, ↓reduceIte]
    field_simp; ring

/-- If `b` has only odd-degree terms (`b_{2k} = 0`), then `seriesInverseCoeff b` also has only
odd-degree terms (`a_{2k} = 0`). -/
theorem seriesInverseCoeff_eq_zero_of_even {b : ℕ → ℝ} (hodd : ∀ m, Even m → b m = 0) :
    ∀ r : ℕ, Even r → seriesInverseCoeff b r = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases r with _ | _ | R
    · rfl
    · exfalso; exact Nat.not_even_one hr
    · rw [seriesInverseCoeff_of_two_le b (by omega)]
      convert mul_zero (-(b 1)⁻¹)
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      rcases Nat.even_or_odd m with hm_ev | hm_od
      · rw [hodd m hm_ev, zero_mul]
      · let a' : ℕ → ℝ := fun j ↦ if j ≤ R + 1 then seriesInverseCoeff b j else 0
        have ha'0 : a' 0 = 0 := by simp [a']
        have ha'_odd : ∀ j, Even j → a' j = 0 := fun j hj ↦ by
          dsimp [a']; split_ifs with hle
          · exact ih j (by omega) hj
          · rfl
        rw [cauchyPow_congr (N := R + 1) (seriesInverseCoeff_zero b) ha'0
          (fun j hj ↦ by simp only [a', hj, ↓reduceIte]) (by omega) hm.1,
          cauchyPow_eq_zero_of_odd ha'_odd m (R + 2) ?_, mul_zero]
        have hnm : ¬ Even m := Nat.not_even_iff_odd.mpr hm_od
        have hnr : ¬ Odd (R + 2) := fun ho ↦ Nat.not_even_iff_odd.mpr ho hr
        tauto

/-- Explicit cubic coefficient `a_3 = -b_3 / b_1 ^ 4` when `b_2 = 0`. -/
theorem seriesInverseCoeff_three {b : ℕ → ℝ} (hb1 : b 1 ≠ 0) (hb2 : b 2 = 0) :
    seriesInverseCoeff b 3 = -b 3 / b 1 ^ 4 := by
  have h23 : Finset.Icc 2 3 = {2, 3} := by decide
  rw [seriesInverseCoeff_of_two_le b (by omega), h23, Finset.sum_pair (by norm_num),
    hb2, zero_mul, zero_add, cauchyPow_diag (seriesInverseCoeff_zero b) 3,
    seriesInverseCoeff_one]
  field_simp

/-- **Near-linearity power-series reversion and inverse-majorant bound**: if `b 0 = 0`, `0 < b 1`,
`Summable (fun m ↦ |b m|)`, and `0 < γ` satisfies `γ + Δ ≤ b 1` where
`Δ = ∑' m, if 2 ≤ m then |b m| else 0`, then `a = seriesInverseCoeff b` satisfies:
1. `Summable (fun r ↦ |a r| * γ ^ r)`,
2. `∑' r, |a r| * γ ^ r ≤ (γ + Δ * ((γ + Δ) / b 1) ^ 2) / b 1 ≤ (γ + Δ) / b 1`,
3. `∑' m, b m * (∑' r, a r * z ^ r) ^ m = z` and `|∑' r, a r * z ^ r| ≤ (γ + Δ) / b 1` for every
   `z ∈ [-γ, γ]`. -/
theorem seriesInverseCoeff_majorant_and_inv {b : ℕ → ℝ} (hb0 : b 0 = 0) (hb1 : 0 < b 1)
    (hbsum : Summable fun m ↦ |b m|) {γ : ℝ} (hγ : 0 < γ)
    (hbudget : γ + (∑' m, if 2 ≤ m then |b m| else 0) ≤ b 1) :
    let a := seriesInverseCoeff b
    let Δ := ∑' m, if 2 ≤ m then |b m| else 0
    let ρ := (γ + Δ) / b 1
    Summable (fun r ↦ |a r| * γ ^ r) ∧
      (∑' r, |a r| * γ ^ r ≤ (γ + Δ * ρ ^ 2) / b 1) ∧
      ((γ + Δ * ρ ^ 2) / b 1 ≤ ρ) ∧
      (∀ z : ℝ, |z| ≤ γ → |∑' r, a r * z ^ r| ≤ ρ ∧
        ∑' m, b m * (∑' r, a r * z ^ r) ^ m = z) := by
  intro a Δ ρ
  have hΔsum : Summable fun m : ℕ ↦ if 2 ≤ m then |b m| else 0 :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact abs_nonneg _]) hbsum
  have hΔnn : 0 ≤ Δ := tsum_nonneg fun m ↦ by split_ifs <;> positivity
  have hρ_pos : 0 < ρ := div_pos (by linarith) hb1
  have hρ_le_one : ρ ≤ 1 := (div_le_one hb1).mpr hbudget
  have hsharp_le : (γ + Δ * ρ ^ 2) / b 1 ≤ ρ := by
    refine div_le_div_of_nonneg_right ?_ hb1.le
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  let c : ℕ → ℝ := fun j ↦ |a j| * γ ^ j
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ by positivity
  have hc0 : c 0 = 0 := by simp [c, a]
  have hc1 : c 1 = γ / b 1 := by
    simp [c, a, abs_of_pos hb1, div_eq_inv_mul]
  -- Inductive bound on every partial sum `∑ r ∈ range (R + 1), c r ≤ (γ + Δ * ρ ^ 2) / b 1`.
  have hpart : ∀ R : ℕ, ∑ r ∈ Finset.range (R + 1), c r ≤ (γ + Δ * ρ ^ 2) / b 1 := by
    intro R
    induction R with
    | zero => rw [zero_add, Finset.range_one, Finset.sum_singleton, hc0]; positivity
    | succ R ih =>
      have hSR_ρ : ∑ r ∈ Finset.range (R + 1), c r ≤ ρ := ih.trans hsharp_le
      rcases R with _ | R'
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1]
        exact div_le_div_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hΔnn (sq_nonneg ρ))) hb1.le
      -- Separate r = 0, r = 1, and r ∈ Icc 2 (R' + 2).
      have hsplit : ∑ r ∈ Finset.range (R' + 3), c r =
          c 1 + ∑ r ∈ Finset.Icc 2 (R' + 2), c r := by
        have hset : Finset.range (R' + 3) = insert 0 (insert 1 (Finset.Icc 2 (R' + 2))) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hc0, zero_add]
      rw [hsplit, hc1]
      have hcr_le : ∀ r ∈ Finset.Icc 2 (R' + 2),
          c r ≤ (b 1)⁻¹ * ∑ m ∈ Finset.Icc 2 r, |b m| * cauchyPow c m r := fun r hr ↦ by
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        dsimp only [c]
        rw [show a r = -(b 1)⁻¹ * ∑ m ∈ Finset.Icc 2 r, b m * cauchyPow a m r from
          seriesInverseCoeff_of_two_le b hr2, abs_mul, abs_neg, abs_inv, abs_of_pos hb1, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb1.le)
        calc |∑ m ∈ Finset.Icc 2 r, b m * cauchyPow a m r| * γ ^ r
            ≤ (∑ m ∈ Finset.Icc 2 r, |b m * cauchyPow a m r|) * γ ^ r :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hγ.le r)
          _ ≤ ∑ m ∈ Finset.Icc 2 r, |b m| * cauchyPow c m r := by
              rw [Finset.sum_mul]
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [abs_mul, mul_assoc, cauchyPow_scale]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (abs_cauchyPow_le a m r) (pow_nonneg hγ.le r))
                (abs_nonneg _)
      have hswap : ∑ r ∈ Finset.Icc 2 (R' + 2), ∑ m ∈ Finset.Icc 2 r, |b m| * cauchyPow c m r ≤
          ∑ m ∈ Finset.Icc 2 (R' + 2), |b m| * ∑ r ∈ Finset.range (R' + 3), cauchyPow c m r := by
        have hext : ∀ r ∈ Finset.Icc 2 (R' + 2),
            ∑ m ∈ Finset.Icc 2 r, |b m| * cauchyPow c m r ≤
              ∑ m ∈ Finset.Icc 2 (R' + 2), |b m| * cauchyPow c m r := fun r hr ↦
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
              (Finset.mem_Icc.mp hm).2.trans (Finset.mem_Icc.mp hr).2⟩)
            (fun m _ _ ↦ mul_nonneg (abs_nonneg _) (cauchyPow_nonneg hc_nn m r))
        refine (Finset.sum_le_sum hext).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg
            (fun r hr ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hr).2; omega))
            (fun r _ _ ↦ cauchyPow_nonneg hc_nn m r))
          (abs_nonneg _)
      have htail : ∑ r ∈ Finset.Icc 2 (R' + 2), c r ≤ (b 1)⁻¹ * (Δ * ρ ^ 2) := by
        calc ∑ r ∈ Finset.Icc 2 (R' + 2), c r
            ≤ ∑ r ∈ Finset.Icc 2 (R' + 2),
                (b 1)⁻¹ * ∑ m ∈ Finset.Icc 2 r, |b m| * cauchyPow c m r :=
              Finset.sum_le_sum hcr_le
          _ = (b 1)⁻¹ * ∑ r ∈ Finset.Icc 2 (R' + 2),
                ∑ m ∈ Finset.Icc 2 r, |b m| * cauchyPow c m r := by rw [← Finset.mul_sum]
          _ ≤ (b 1)⁻¹ * ∑ m ∈ Finset.Icc 2 (R' + 2),
                |b m| * ∑ r ∈ Finset.range (R' + 3), cauchyPow c m r :=
              mul_le_mul_of_nonneg_left hswap (inv_nonneg.mpr hb1.le)
          _ ≤ (b 1)⁻¹ * ∑ m ∈ Finset.Icc 2 (R' + 2), |b m| * ρ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
                mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (inv_nonneg.mpr hb1.le)
              have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
              calc ∑ r ∈ Finset.range (R' + 3), cauchyPow c m r
                  ≤ (∑ j ∈ Finset.range (R' + 2), c j) ^ m :=
                    sum_cauchyPow_step_le_pow hc_nn hc0 hm2
                _ ≤ ρ ^ m := pow_le_pow_left₀
                    (Finset.sum_nonneg fun j _ ↦ hc_nn j) hSR_ρ m
                _ ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ_pos.le hρ_le_one hm2
          _ ≤ (b 1)⁻¹ * (Δ * ρ ^ 2) := by
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ρ)) (inv_nonneg.mpr hb1.le)
              calc ∑ m ∈ Finset.Icc 2 (R' + 2), |b m|
                  = ∑ m ∈ Finset.Icc 2 (R' + 2), (if 2 ≤ m then |b m| else 0) :=
                    Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_Icc.mp hm).1]
                _ ≤ Δ := hΔsum.sum_le_tsum _ fun m _ ↦ by split_ifs <;> positivity
      calc γ / b 1 + ∑ r ∈ Finset.Icc 2 (R' + 2), c r
          ≤ γ / b 1 + (b 1)⁻¹ * (Δ * ρ ^ 2) := add_le_add_right htail _
        _ = (γ + Δ * ρ ^ 2) / b 1 := by field_simp
  have hrange : ∀ N : ℕ, ∑ r ∈ Finset.range N, c r ≤ (γ + Δ * ρ ^ 2) / b 1 := fun N ↦ by
    rcases N with _ | R
    · rw [Finset.sum_range_zero]
      exact div_nonneg (add_nonneg hγ.le (mul_nonneg hΔnn (sq_nonneg ρ))) hb1.le
    · exact hpart R
  have hcsum : Summable c := summable_of_sum_range_le hc_nn hrange
  have hctsum : ∑' r, c r ≤ (γ + Δ * ρ ^ 2) / b 1 := hcsum.tsum_le_of_sum_range_le hrange
  refine ⟨hcsum, hctsum, hsharp_le, fun z hz ↦ ?_⟩
  have hsum_z : Summable fun r ↦ |a r * z ^ r| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun r ↦ by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz r) (abs_nonneg _)) hcsum
  let w : ℝ := ∑' r, a r * z ^ r
  have hw_le : |w| ≤ ρ := by
    have hnorm_z : Summable fun r ↦ ‖a r * z ^ r‖ :=
      hsum_z.congr fun r ↦ (Real.norm_eq_abs _).symm
    calc |w| ≤ ∑' r, |a r * z ^ r| := by
          have h := norm_tsum_le_tsum_norm hnorm_z
          simpa only [Real.norm_eq_abs] using h
      _ ≤ ∑' r, c r := Summable.tsum_le_tsum (fun r ↦ by
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz r) (abs_nonneg _))
          hsum_z hcsum
      _ ≤ ρ := hctsum.trans hsharp_le
  refine ⟨hw_le, ?_⟩
  -- Interchange `∑' m` and `∑' r` in `∑' m, b m * w ^ m` via absolute convergence.
  let F : ℕ × ℕ → ℝ := fun p ↦ b p.1 * (cauchyPow a p.1 p.2 * z ^ p.2)
  have hrow : ∀ m : ℕ, Summable (fun r ↦ ‖F (m, r)‖) ∧
    (∑' r, ‖F (m, r)‖) ≤ |b m| := fun m ↦ by
    have hsm := (hasSum_cauchyPow hγ.le hcsum m).1
    have hdom : ∀ r, ‖F (m, r)‖ ≤ |b m| * (cauchyPow (fun j ↦ |a j|) m r * γ ^ r) := fun r ↦ by
      dsimp [F]; rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (abs_cauchyPow_le a m r) (pow_le_pow_left₀ (abs_nonneg z) hz r)
          (pow_nonneg (abs_nonneg z) r) (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) m r))
        (abs_nonneg _)
    have hs := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom (hsm.mul_left |b m|)
    refine ⟨hs, (Summable.tsum_le_tsum hdom hs (hsm.mul_left |b m|)).trans ?_⟩
    rw [tsum_mul_left, tsum_cauchyPow_nonneg_eq_pow (fun _ ↦ abs_nonneg _) hγ.le hcsum m]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (tsum_nonneg hc_nn) ((hctsum.trans hsharp_le).trans hρ_le_one))
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun m ↦ (hrow m).1,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun m ↦ (hrow m).2) hbsum⟩
  have hF_sum : Summable F := hF_norm.of_norm
  calc ∑' m, b m * w ^ m
      = ∑' m, ∑' r, F (m, r) := tsum_congr fun m ↦ by
          dsimp only [F]
          rw [tsum_mul_left, ((hasSum_cauchyPow hγ.le hcsum m).2 z hz).tsum_eq]
    _ = ∑' r, ∑' m, F (m, r) := (Summable.tsum_comm' (f := fun m r ↦ F (m, r)) hF_sum
          (fun m ↦ (hrow m).1.of_norm)
          (fun r ↦ summable_of_ne_finset_zero (s := Finset.range (r + 1)) fun m hm ↦ by
            have hlt : r < m := by simp only [Finset.mem_range, not_lt] at hm; omega
            dsimp [F]; rw [cauchyPow_eq_zero_of_lt (seriesInverseCoeff_zero b) hlt,
              zero_mul, mul_zero])).symm
    _ = ∑' r, (if r = 1 then (1 : ℝ) else 0) * z ^ r := tsum_congr fun r ↦ by
          have hfin : ∑' m, F (m, r) = (∑ m ∈ Finset.range (r + 1), b m * cauchyPow a m r) *
              z ^ r := by
            have hvan : ∀ m ∉ Finset.range (r + 1), F (m, r) = 0 := fun m hm ↦ by
              have hlt : r < m := by simp only [Finset.mem_range, not_lt] at hm; omega
              dsimp [F]; rw [cauchyPow_eq_zero_of_lt (seriesInverseCoeff_zero b) hlt,
                zero_mul, mul_zero]
            rw [tsum_eq_sum hvan, Finset.sum_mul]
            exact Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm
          rw [hfin]
          congr 1
          rcases r with _ | r'
          · simp [hb0]
          · have hsplit : Finset.range (r' + 2) =
                insert 0 (insert 1 (Finset.Icc 2 (r' + 1))) := by
              ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
              hb0, zero_mul, zero_add, cauchyPow_one, seriesInverseCoeff_comp_eq hb1.ne' (r' + 1)]
    _ = z := by
        rw [tsum_eq_single 1 fun r hr ↦ by simp [hr]]
        simp

/-- **Near-linearity inverse-majorant certificate**: if `H(t) = ∑' m, b m * t ^ m` on `[-1, 1]`
with `b 0 = 0`, `0 < b 1`, `Summable (fun m ↦ |b m|)`, and `0 < γ` with
`γ + ∑_{m ≥ 2} |b m| ≤ b 1`, then `γ` is inverse-majorant admissible for `H` with explicit series
`seriesInverseCoeff b` (and strict majorant `< 1` whenever `γ + ∑_{m ≥ 2} |b m| < b 1`). -/
theorem isInverseMajorantAdmissible_of_near_linear {H : ℝ → ℝ} {b : ℕ → ℝ}
    (hb0 : b 0 = 0) (hb1 : 0 < b 1) (hbsum : Summable fun m ↦ |b m|)
    (hH : ∀ t : ℝ, |t| ≤ 1 → H t = ∑' m, b m * t ^ m)
    {γ : ℝ} (hγ : 0 < γ)
    (hbudget : γ + (∑' m, if 2 ≤ m then |b m| else 0) ≤ b 1) :
    IsInverseMajorantAdmissible H (seriesInverseCoeff b) γ := by
  obtain ⟨hcsum, hctsum, hsharp, hinv⟩ :=
    seriesInverseCoeff_majorant_and_inv hb0 hb1 hbsum hγ hbudget
  have hρ1 : (γ + (∑' m, if 2 ≤ m then |b m| else 0)) / b 1 ≤ 1 := (div_le_one hb1).mpr hbudget
  refine ⟨hγ, seriesInverseCoeff_zero b, hcsum, (hctsum.trans hsharp).trans hρ1, fun z hz ↦ ?_⟩
  obtain ⟨hw, hcomp⟩ := hinv z hz.le
  rw [hH _ (hw.trans hρ1), hcomp]

private lemma powerSeries_coeff_zero_of_eq_zero {c : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsum : Summable fun r ↦ |c r| * δ ^ r)
    (hzero : ∀ z, |z| < δ → ∑' r, c r * z ^ r = 0) :
    ∀ n : ℕ, c n = 0 := by
  have hshift : ∀ (d : ℕ → ℝ), Summable (fun r ↦ |d r| * δ ^ r) →
      (∀ z, |z| < δ → ∑' r, d r * z ^ r = 0) →
      d 0 = 0 ∧ Summable (fun r ↦ |d (r + 1)| * δ ^ r) ∧
        ∀ z, |z| < δ → ∑' r, d (r + 1) * z ^ r = 0 := by
    intro d hd hdz
    have hd0 : d 0 = 0 := by
      have := hdz 0 (by simpa using hδ)
      rwa [tsum_eq_single 0 fun r hr ↦ by simp [zero_pow hr], pow_zero, mul_one] at this
    have hd1 : Summable (fun r ↦ |d (r + 1)| * δ ^ r) := by
      have hmul : Summable (fun r ↦ |d (r + 1)| * δ ^ (r + 1)) :=
        (summable_nat_add_iff 1).mpr hd
      simpa [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hδ.ne'] using hmul.div_const δ
    refine ⟨hd0, hd1, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0
      have hcont : ContinuousOn (fun w : ℝ ↦ ∑' r, d (r + 1) * w ^ r)
          (Set.Icc (-(δ / 2)) (δ / 2)) := by
        let S : Set ℝ := Set.Icc (-(δ / 2)) (δ / 2)
        have hdom : Summable fun r ↦ |d (r + 1)| * (δ / 2) ^ r :=
          Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) r)
              (abs_nonneg _)) hd1
        rw [continuousOn_iff_continuous_domRestrict]
        exact continuous_tsum (fun r ↦ continuous_const.mul (continuous_subtype_val.pow r))
          hdom fun r w ↦ by
            have hw : |(w : ℝ)| ≤ δ / 2 := abs_le.mpr w.2
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw r) (abs_nonneg _)
      have hnz : ∀ n : ℕ, ∑' r, d (r + 1) * (δ / (2 * ((n : ℝ) + 1))) ^ r = 0 := fun n ↦ by
        set w : ℝ := δ / (2 * ((n : ℝ) + 1))
        have hw_pos : 0 < w := by positivity
        have hw_lt : |w| < δ := by
          rw [abs_of_pos hw_pos, div_lt_iff₀ (by positivity)]; nlinarith
        have hsumw : Summable fun r ↦ d r * w ^ r :=
          Summable.of_norm_bounded hd fun r ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hw_lt.le r)
              (abs_nonneg _)
        have hsp := hsumw.tsum_eq_zero_add
        rw [hdz w hw_lt, hd0, zero_mul, zero_add] at hsp
        simp_rw [pow_succ, ← mul_assoc, mul_comm _ w] at hsp
        rw [tsum_mul_left] at hsp
        exact (mul_eq_zero.mp hsp.symm).resolve_left hw_pos.ne'
      have htend_w : Tendsto (fun n : ℕ ↦ δ / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ δ / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (δ / 2 * 0)) :=
          tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [mul_zero] at h1
        exact h1.congr fun n ↦ by field_simp
      have hmem : ∀ n : ℕ, δ / (2 * ((n : ℝ) + 1)) ∈ Set.Icc (-(δ / 2)) (δ / 2) := fun n ↦ by
        refine ⟨by linarith [show 0 < δ / (2 * ((n : ℝ) + 1)) by positivity], ?_⟩
        rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, by linarith⟩
      have hlim := (hcont.continuousWithinAt h0mem).tendsto.comp
        (tendsto_inf.mpr ⟨htend_w, tendsto_principal.mpr (Eventually.of_forall hmem)⟩)
      exact tendsto_nhds_unique hlim (by simp [Function.comp_def, hnz])
    · have hsumz : Summable fun r ↦ d r * z ^ r :=
        Summable.of_norm_bounded hd fun r ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz.le r) (abs_nonneg _)
      have hsp := hsumz.tsum_eq_zero_add
      rw [hdz z hz, hd0, zero_mul, zero_add] at hsp
      simp_rw [pow_succ, ← mul_assoc, mul_comm _ z] at hsp
      rw [tsum_mul_left] at hsp
      exact (mul_eq_zero.mp hsp.symm).resolve_left hz0
  intro n
  induction n generalizing c with
  | zero => exact (hshift c hsum hzero).1
  | succ n ih =>
    obtain ⟨-, hs1, hz1⟩ := hshift c hsum hzero
    exact ih hs1 hz1

/-- **Cubic inverse-majorant inequality**: if `H(t) = ∑' m, b m * t ^ m` on `[-1, 1]` with
`b 0 = b 2 = 0`, `0 < b 1`, and `Summable (fun m ↦ |b m|)`, then every inverse-majorant
admissible `(a, γ)` satisfies `a 1 = (b 1)⁻¹`, `a 2 = 0`, `a 3 = -b 3 / b 1 ^ 4`, and hence
`γ / b 1 + |b 3| * γ ^ 3 / b 1 ^ 4 ≤ 1`. -/
theorem admissible_cubic_majorant_le_one {H : ℝ → ℝ} {b a : ℕ → ℝ} {γ : ℝ}
    (hb0 : b 0 = 0) (hb2 : b 2 = 0) (hb1 : 0 < b 1) (hbsum : Summable fun m ↦ |b m|)
    (hH : ∀ t : ℝ, |t| ≤ 1 → H t = ∑' m, b m * t ^ m)
    (hadm : IsInverseMajorantAdmissible H a γ) :
    a 1 = (b 1)⁻¹ ∧ a 2 = 0 ∧ a 3 = -b 3 / b 1 ^ 4 ∧
      γ / b 1 + |b 3| * γ ^ 3 / b 1 ^ 4 ≤ 1 := by
  rcases hadm with ⟨hγ, ha0, hasum, hale, hinv⟩
  let d : ℕ → ℝ := fun r ↦
    (∑ m ∈ Finset.range (r + 1), b m * cauchyPow a m r) - if r = 1 then 1 else 0
  let δ : ℝ := γ / 2
  have hδ : 0 < δ := half_pos hγ
  have hasum_δ : Summable fun r ↦ |a r| * δ ^ r :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (half_le_self hγ.le) r) (abs_nonneg _))
      hasum
  have htsum_δ : ∑' r, |a r| * δ ^ r ≤ 1 :=
    (Summable.tsum_le_tsum (fun r ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (half_le_self hγ.le) r) (abs_nonneg _))
      hasum_δ hasum).trans hale
  let G : ℕ × ℕ → ℝ := fun p ↦ |b p.1| * (cauchyPow (fun j ↦ |a j|) p.1 p.2 * δ ^ p.2)
  have hG : Summable G := by
    rw [summable_prod_of_nonneg fun p ↦
      mul_nonneg (abs_nonneg _)
        (mul_nonneg (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) p.1 p.2) (pow_nonneg hδ.le p.2))]
    refine ⟨fun m ↦ ((hasSum_cauchyPow hδ.le hasum_δ m).1).mul_left |b m|,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by
        exact mul_nonneg (abs_nonneg _)
          (mul_nonneg (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) _ _) (pow_nonneg hδ.le _)))
        (fun m ↦ ?_) hbsum⟩
    dsimp only
    rw [tsum_mul_left, tsum_cauchyPow_nonneg_eq_pow (fun _ ↦ abs_nonneg _) hδ.le hasum_δ m]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (tsum_nonneg fun _ ↦ by positivity) htsum_δ)
  have hG_nn : ∀ p : ℕ × ℕ, 0 ≤ G p.swap := fun p ↦
    mul_nonneg (abs_nonneg _)
      (mul_nonneg (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) p.2 p.1) (pow_nonneg hδ.le p.1))
  have hG_col := (summable_prod_of_nonneg hG_nn).mp hG.prod_symm
  have hd_sum : Summable fun r ↦ |d r| * δ ^ r := by
    have hcol : Summable fun r ↦ ∑' m, G (m, r) := hG_col.2
    have h1 : Summable fun r : ℕ ↦ (if r = 1 then (1 : ℝ) else 0) * δ ^ r :=
      summable_of_ne_finset_zero (s := {1}) fun r hr ↦ by simp at hr; simp [hr]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) (hcol.add h1)
    dsimp only [d]
    calc |∑ m ∈ Finset.range (r + 1), b m * cauchyPow a m r - (if r = 1 then 1 else 0)| * δ ^ r
        ≤ ((∑ m ∈ Finset.range (r + 1), |b m * cauchyPow a m r|) +
            (if r = 1 then 1 else 0)) * δ ^ r := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hδ.le r)
          refine (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
          split_ifs <;> norm_num
      _ ≤ (∑' m, G (m, r)) + (if r = 1 then 1 else 0) * δ ^ r := by
          rw [add_mul, Finset.sum_mul]
          refine add_le_add ?_ le_rfl
          refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
            ((hG_col.1 r).sum_le_tsum _ fun m _ ↦
              mul_nonneg (abs_nonneg _)
                (mul_nonneg (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) m r) (pow_nonneg hδ.le r)))
          dsimp [G]; rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (abs_cauchyPow_le a m r) (pow_nonneg hδ.le r))
            (abs_nonneg _)
  have hd_zero : ∀ z, |z| < δ → ∑' r, d r * z ^ r = 0 := fun z hz ↦ by
    have hzγ : |z| < γ := hz.trans (half_lt_self hγ)
    let w := ∑' r, a r * z ^ r
    have hsum_z : Summable fun r ↦ |a r * z ^ r| :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun r ↦ by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz.le r) (abs_nonneg _))
        hasum_δ
    have hw1 : |w| ≤ 1 := by
      have hnorm_z : Summable fun r ↦ ‖a r * z ^ r‖ :=
        hsum_z.congr fun r ↦ (Real.norm_eq_abs _).symm
      have hwn : |w| ≤ ∑' r, |a r * z ^ r| := by
        have h := norm_tsum_le_tsum_norm hnorm_z
        simpa only [Real.norm_eq_abs] using h
      refine hwn.trans ?_
      exact (Summable.tsum_le_tsum (fun r ↦ by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hz.le r) (abs_nonneg _))
        hsum_z hasum_δ).trans htsum_δ
    let Fz : ℕ × ℕ → ℝ := fun p ↦ b p.1 * (cauchyPow a p.1 p.2 * z ^ p.2)
    have hFz : Summable Fz := Summable.of_norm_bounded hG fun p ↦ by
      dsimp [Fz, G]; rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (abs_cauchyPow_le a p.1 p.2) (pow_le_pow_left₀ (abs_nonneg z) hz.le p.2)
          (pow_nonneg (abs_nonneg z) p.2) (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) p.1 p.2))
        (abs_nonneg _)
    have hcomp : ∑' r, (∑ m ∈ Finset.range (r + 1), b m * cauchyPow a m r) * z ^ r = z := by
      calc ∑' r, (∑ m ∈ Finset.range (r + 1), b m * cauchyPow a m r) * z ^ r
          = ∑' r, ∑' m, Fz (m, r) := tsum_congr fun r ↦ by
              rw [tsum_eq_sum (s := Finset.range (r + 1)) fun m hm ↦ by
                have hlt : r < m := by simp only [Finset.mem_range, not_lt] at hm; omega
                dsimp [Fz]; rw [cauchyPow_eq_zero_of_lt ha0 hlt, zero_mul, mul_zero],
                Finset.sum_mul]
              exact Finset.sum_congr rfl fun m _ ↦ mul_assoc _ _ _
        _ = ∑' m, ∑' r, Fz (m, r) := Summable.tsum_comm' (f := fun m r ↦ Fz (m, r)) hFz
              (fun m ↦ Summable.of_norm_bounded (((hasSum_cauchyPow hδ.le hasum_δ m).1).mul_left
                |b m|) fun r ↦ by
                dsimp [Fz]; rw [abs_mul, abs_mul, abs_pow]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (abs_cauchyPow_le a m r) (pow_le_pow_left₀ (abs_nonneg z) hz.le r)
                    (pow_nonneg (abs_nonneg z) r)
                    (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) m r)) (abs_nonneg _))
              (fun r ↦ summable_of_ne_finset_zero (s := Finset.range (r + 1)) fun m hm ↦ by
                have hlt : r < m := by simp only [Finset.mem_range, not_lt] at hm; omega
                dsimp [Fz]; rw [cauchyPow_eq_zero_of_lt ha0 hlt, zero_mul, mul_zero])
        _ = ∑' m, b m * w ^ m := tsum_congr fun m ↦ by
              dsimp [Fz]; rw [tsum_mul_left, ((hasSum_cauchyPow hδ.le hasum_δ m).2 z hz.le).tsum_eq]
        _ = H w := (hH w hw1).symm
        _ = z := hinv z hzγ
    have hs1 : Summable fun r : ℕ ↦
        (∑ m ∈ Finset.range (r + 1), b m * cauchyPow a m r) * z ^ r :=
      Summable.of_norm_bounded hG_col.2 fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        refine le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
          (pow_nonneg (abs_nonneg z) r)) (le_trans ?_
            ((hG_col.1 r).sum_le_tsum (Finset.range (r + 1)) fun m _ ↦ hG_nn (r, m)))
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        dsimp [G]; rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (abs_cauchyPow_le a m r) (pow_le_pow_left₀ (abs_nonneg z) hz.le r)
            (pow_nonneg (abs_nonneg z) r) (cauchyPow_nonneg (fun _ ↦ abs_nonneg _) m r))
          (abs_nonneg _)
    have hs2 : Summable fun r : ℕ ↦ (if r = 1 then (1 : ℝ) else 0) * z ^ r :=
      summable_of_ne_finset_zero (s := {1}) fun r hr ↦ by simp at hr; simp [hr]
    simp_rw [d, sub_mul]
    rw [hs1.tsum_sub hs2, hcomp, tsum_eq_single 1 fun r hr ↦ by simp [hr]]
    simp
  have hd_all := powerSeries_coeff_zero_of_eq_zero hδ hd_sum hd_zero
  have ha1 : a 1 = (b 1)⁻¹ := by
    have h1 := hd_all 1
    simp only [d, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, zero_mul,
      cauchyPow_one, ↓reduceIte] at h1
    exact eq_inv_of_mul_eq_one_right (by linarith)
  have ha2 : a 2 = 0 := by
    have h2 := hd_all 2
    simp only [d, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb2, zero_mul,
      cauchyPow_one, add_zero, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, sub_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hb1.ne'
  have ha3 : a 3 = -b 3 / b 1 ^ 4 := by
    have h3 := hd_all 3
    simp only [d, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb0, hb2, zero_mul,
      cauchyPow_one, cauchyPow_diag ha0 3, show (3 : ℕ) ≠ 1 by decide, ↓reduceIte,
      sub_zero, ha1] at h3
    have hb1ne : b 1 ≠ 0 := hb1.ne'
    have h4 : b 1 * a 3 = -(b 3 * (b 1)⁻¹ ^ 3) := by linarith
    calc a 3 = (b 1)⁻¹ * (b 1 * a 3) := by field_simp
      _ = -b 3 / b 1 ^ 4 := by rw [h4]; field_simp
  refine ⟨ha1, ha2, ha3, ?_⟩
  have h13 : |a 1| * γ ^ 1 + |a 3| * γ ^ 3 ≤ ∑' r, |a r| * γ ^ r := by
    rw [← Finset.sum_pair (f := fun r ↦ |a r| * γ ^ r) (show (1 : ℕ) ≠ 3 by decide)]
    exact hasum.sum_le_tsum {1, 3} fun _ _ ↦ by positivity
  refine (h13.trans hale).trans' (le_of_eq ?_)
  rw [ha1, ha3, pow_one, abs_inv, abs_of_pos hb1, abs_div, abs_neg, abs_pow, abs_of_pos hb1]
  ring

/-- **Affine-coefficient inverse-majorant barrier**: if `H(t) = ∑' m, b m * t ^ m` on `[-1, 1]`
satisfies `b 0 = b 2 = 0`, `0 < b 1 ≤ 1`, `Summable |b|`, and the affine inequality
`(1 + λ) * b 1 - (λ + 5 / 6) ≤ b 3` for some `λ ≥ 1 / 2`, then every inverse-majorant admissible
parameter `γ` for `H` obeys `γ ≤ (λ + 5 / 6) / (1 + λ)`. -/
theorem admissible_le_of_affine_coeff_bound {H : ℝ → ℝ} {b a : ℕ → ℝ} {γ lam : ℝ}
    (hb0 : b 0 = 0) (hb2 : b 2 = 0) (hb1_pos : 0 < b 1) (hb1_le : b 1 ≤ 1)
    (hbsum : Summable fun m ↦ |b m|)
    (hH : ∀ t : ℝ, |t| ≤ 1 → H t = ∑' m, b m * t ^ m)
    (hlam : 1 / 2 ≤ lam) (haff : (1 + lam) * b 1 - (lam + 5 / 6) ≤ b 3)
    (hadm : IsInverseMajorantAdmissible H a γ) :
    γ ≤ (lam + 5 / 6) / (1 + lam) := by
  obtain ⟨-, -, -, hmaj⟩ := admissible_cubic_majorant_le_one hb0 hb2 hb1_pos hbsum hH hadm
  set Γ : ℝ := (lam + 5 / 6) / (1 + lam)
  have h1lam : 0 < 1 + lam := by linarith
  have hΓ_pos : 0 < Γ := div_pos (by linarith) h1lam
  by_contra hgt
  push Not at hgt
  have hγ_le_b1 : γ ≤ b 1 := by
    have hγ0 : 0 < γ := hadm.gamma_pos
    have : γ / b 1 ≤ 1 := le_trans (by linarith [show 0 ≤ |b 3| * γ ^ 3 / b 1 ^ 4 by positivity])
      hmaj
    exact (div_le_one hb1_pos).mp this
  have hb1_gt : Γ < b 1 := hgt.trans_le hγ_le_b1
  have hb3_ge : (1 + lam) * (b 1 - Γ) ≤ b 3 := by
    have heq : (1 + lam) * (b 1 - Γ) = (1 + lam) * b 1 - (lam + 5 / 6) := by
      dsimp [Γ]; field_simp
    linarith
  have hb3_pos : 0 < b 3 := lt_of_lt_of_le (mul_pos h1lam (sub_pos.mpr hb1_gt)) hb3_ge
  have hstrict : Γ / b 1 + (1 + lam) * (b 1 - Γ) * Γ ^ 3 / b 1 ^ 4 <
      γ / b 1 + |b 3| * γ ^ 3 / b 1 ^ 4 := by
    rw [abs_of_pos hb3_pos]
    refine add_lt_add_of_lt_of_le (div_lt_div_of_pos_right hgt hb1_pos)
      (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul hb3_ge (pow_le_pow_left₀ hΓ_pos.le hgt.le 3) (by positivity) hb3_pos.le
  have hlt1 : Γ / b 1 + (1 + lam) * (b 1 - Γ) * Γ ^ 3 / b 1 ^ 4 < 1 := hstrict.trans_le hmaj
  have hb4 : 0 < b 1 ^ 4 := pow_pos hb1_pos 4
  have hpoly : Γ * b 1 ^ 3 + (1 + lam) * (b 1 - Γ) * Γ ^ 3 < b 1 ^ 4 := by
    have hmul := mul_lt_mul_of_pos_right hlt1 hb4
    have hlhs : (Γ / b 1 + (1 + lam) * (b 1 - Γ) * Γ ^ 3 / b 1 ^ 4) * b 1 ^ 4 =
        Γ * b 1 ^ 3 + (1 + lam) * (b 1 - Γ) * Γ ^ 3 := by
      have := hb1_pos.ne'; field_simp
    linarith
  have hfactor : (1 + lam) * Γ ^ 3 * (b 1 - Γ) < b 1 ^ 3 * (b 1 - Γ) := by nlinarith
  have hcube : (1 + lam) * Γ ^ 3 < b 1 ^ 3 := lt_of_mul_lt_mul_right hfactor (sub_pos.mpr hb1_gt).le
  have hb1_cube : b 1 ^ 3 ≤ 1 := pow_le_one₀ hb1_pos.le hb1_le
  have hcontra : 1 ≤ (1 + lam) * Γ ^ 3 := by
    have hval : (1 + lam) * Γ ^ 3 = (lam + 5 / 6) ^ 3 / (1 + lam) ^ 2 := by
      dsimp [Γ]; field_simp
    rw [hval, one_le_div (sq_pos_of_pos h1lam)]
    -- Write `lam = 1 / 2 + u` with `u ≥ 0`: `(4/3 + u)^3 - (3/2 + u)^2 ≥ 26/216 > 0`.
    have hu : 0 ≤ lam - 1 / 2 := sub_nonneg.mpr hlam
    have hu2 : 0 ≤ (lam - 1 / 2) ^ 2 := sq_nonneg _
    have hu3 : 0 ≤ (lam - 1 / 2) ^ 3 := pow_nonneg hu 3
    have hrew : (lam + 5 / 6) ^ 3 - (1 + lam) ^ 2 =
        13 / 108 + (7 / 3) * (lam - 1 / 2) + 3 * (lam - 1 / 2) ^ 2 +
          (lam - 1 / 2) ^ 3 := by ring
    linarith
  linarith

/-- Specialization of `admissible_le_of_affine_coeff_bound` to `λ = 1`:
if `0 < b 1 ≤ 1` and `2 * b 1 - 11 / 6 ≤ b 3`, then every admissible `γ` satisfies `γ ≤ 11 / 12`. -/
theorem admissible_le_eleven_div_twelve {H : ℝ → ℝ} {b a : ℕ → ℝ} {γ : ℝ}
    (hb0 : b 0 = 0) (hb2 : b 2 = 0) (hb1_pos : 0 < b 1) (hb1_le : b 1 ≤ 1)
    (hbsum : Summable fun m ↦ |b m|)
    (hH : ∀ t : ℝ, |t| ≤ 1 → H t = ∑' m, b m * t ^ m)
    (haff : 2 * b 1 - 11 / 6 ≤ b 3)
    (hadm : IsInverseMajorantAdmissible H a γ) :
    γ ≤ 11 / 12 := by
  have h := admissible_le_of_affine_coeff_bound hb0 hb2 hb1_pos hb1_le hbsum hH
    (lam := 1) (by norm_num) (by linarith) hadm
  linarith

end PaperLib.Grothendieck
