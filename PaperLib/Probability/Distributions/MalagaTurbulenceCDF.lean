module

public import PaperLib.Probability.Distributions.MalagaTurbulence

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Cumulative Distribution Function and Special Cases of the Málaga ($\mathcal{M}$) Distribution

This module proves Borel measurability, unit total mass, the closed-form Meijer-$G$ cumulative
distribution function (CDF), and the classical special-case reductions (Gamma--Gamma and
$K$-distribution specializations and limits) of the Málaga ($\mathcal{M}$) atmospheric optical
turbulence distribution defined in `PaperLib.Probability.Distributions.MalagaTurbulence`.

## Main declarations

* `ProbabilityTheory.measurable_malagaPDFReal`: Borel measurability of
  `ProbabilityTheory.malagaPDFReal a ε r ζt U b s`.
* `ProbabilityTheory.integral_malagaPDFReal_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_malagaMeasure`: unit total mass of the Málaga density
  and probability measure instance on $\mathbb{R}$.
* `ProbabilityTheory.cdf_malagaMeasure_eq_malagaCDFMeijerG`: closed-form Meijer-$G$ cumulative
  distribution function for detection modes $s \in \{1, 2\}$.
* `ProbabilityTheory.tendsto_malagaPDFReal_gammaGamma_of_coherentPower_pos`,
  `ProbabilityTheory.tendsto_malagaPDFReal_gammaGamma`,
  `ProbabilityTheory.tendsto_malagaPDFReal_kDistribution_of_coherentPower_zero`,
  `ProbabilityTheory.malagaPDFReal_kDistribution`: Gamma--Gamma (`r → 0+` at fixed `ζt > 0`) and
  $K$-distribution (`ζt → 0+` and `b = 1`) limits and specializations.
* `ProbabilityTheory.malagaPDFReal_witness_pos`: concrete non-vacuity witness showing strict PDF
  positivity and probability measure normalization.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma continuousOn_finset_sum_aux {ι X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (t : Finset ι) {f : ι → X → M}
    {s : Set X} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert i t hi ih =>
    have hf' : ∀ j ∈ t, ContinuousOn (f j) s := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i t)).add (ih hf')

private lemma tendsto_finset_sum_aux {ι α M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [ContinuousAdd M] (t : Finset ι) {f : ι → α → M} {l : Filter α} {b : ι → M}
    (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, b i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
  | insert i t hi ih =>
    have hf' : ∀ j ∈ t, Tendsto (f j) l (𝓝 (b j)) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hsum, Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih hf')

/-- Borel measurability of `ProbabilityTheory.malagaPDFReal a ε r ζt U b s`. -/
theorem measurable_malagaPDFReal (a ε r ζt U : ℝ) (b s : ℕ) :
    Measurable (malagaPDFReal a ε r ζt U b s) := by
  by_cases hp : 0 < a ∧ 0 < ε ∧ 0 < r ∧ 0 < ζt ∧ 0 < U ∧ 1 ≤ b ∧ (s = 1 ∨ s = 2)
  · rcases hp with ⟨ha, hε, hr, hζ, hU, hb, hs⟩
    have heq : malagaPDFReal a ε r ζt U b s = fun γ : ℝ ↦
        if 0 < γ then
          (1 / γ) * malagaCoeffZ1 a ε r ζt b s *
            ∑ q ∈ Finset.Icc 1 b, malagaCoeffH a r ζt b q *
              Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
                (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
                  ((1 : ℝ) / (s : ℝ)))
        else 0 := by
      ext γ
      rw [malagaPDFReal_def]
      by_cases hγ : 0 < γ
      · simp [ha, hε, hr, hζ, hU, hb, hs, hγ]
      · simp [hγ]
    rw [heq]
    have hcont : ContinuousOn (fun γ : ℝ ↦
        (1 / γ) * malagaCoeffZ1 a ε r ζt b s *
          ∑ q ∈ Finset.Icc 1 b, malagaCoeffH a r ζt b q *
            Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
              (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
                ((1 : ℝ) / (s : ℝ)))) (Ioi 0) := by
      have hZ2 := malagaCoeffZ2_pos ha hε hr hζ hb
      have hSNR := malagaElectricalSNR_pos ha hε hr hζ hU hb hs
      refine ContinuousOn.mul
        ((continuousOn_const.div continuousOn_id fun γ (hγ : 0 < γ) ↦ hγ.ne').mul
          continuousOn_const)
        (continuousOn_finset_sum_aux _ fun q hq ↦ ContinuousOn.mul continuousOn_const ?_)
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      have hcont_arg : ContinuousOn (fun γ : ℝ ↦
          malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ))) (Ioi 0) := by
        refine ContinuousOn.mul continuousOn_const
          (ContinuousOn.rpow (continuousOn_id.div_const _) continuousOn_const fun γ hγ ↦ Or.inl ?_)
        have : 0 < γ := hγ; positivity
      exact (continuousOn_meijerG_one_three hε ha hq1).comp hcont_arg fun γ hγ ↦ by
        have : 0 < γ := hγ; change 0 < _; positivity
    have hpw := ContinuousOn.measurable_piecewise (g := fun _ : ℝ ↦ (0 : ℝ))
      hcont continuousOn_const measurableSet_Ioi
    convert hpw using 1
    ext γ
    simp only [Set.piecewise, mem_Ioi]
  · have heq : malagaPDFReal a ε r ζt U b s = fun _ ↦ 0 := by
      ext γ; rw [malagaPDFReal_def, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1, h.2.2.1,
        h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩ hp]
    rw [heq]; exact measurable_const

private lemma continuous_finset_prod_aux {ι X M : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [CommMonoid M] [ContinuousMul M] (t : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | insert i t hi ih =>
    have hf' : ∀ j ∈ t, Continuous (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hprod : (fun x ↦ ∏ j ∈ insert i t, f j x) = fun x ↦ f i x * ∏ j ∈ t, f j x := by
      ext x; rw [Finset.prod_insert hi]
    rw [hprod]
    exact (hf i (Finset.mem_insert_self i t)).mul (ih hf')

private lemma isFoxHOpenStrip_meijerG_one_three {ε a : ℝ} {q : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hq : 1 ≤ q) :
    Hypergeometric.IsFoxHOpenStrip 3 0
      (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ)) (fun _ ↦ 1)
      (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) (fun _ ↦ 1)
      (-min (min (ε ^ 2) a) 1) 1 := by
  have h1 : 0 < min (min (ε ^ 2) a) 1 := lt_min (lt_min (sq_pos_of_pos hε) ha) zero_lt_one
  refine Real.isFoxHOpenStrip_unit_of_meijerG (by linarith) (by decide) (by decide)
    (by decide) (fun k _ ↦ ?_) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    (fun k hk ↦ absurd k.2 (by omega)) (fun j _ ↦ ?_)
  · fin_cases k
    · change 0 ≤ ε ^ 2 + -min (min (ε ^ 2) a) 1
      linarith [min_le_left (min (ε ^ 2) a) 1, min_le_left (ε ^ 2) a]
    · change 0 ≤ a + -min (min (ε ^ 2) a) 1
      linarith [min_le_left (min (ε ^ 2) a) 1, min_le_right (ε ^ 2) a]
    · change 0 ≤ (q : ℝ) + -min (min (ε ^ 2) a) 1
      have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
      linarith [min_le_right (min (ε ^ 2) a) 1]
  · fin_cases j
    change 0 ≤ (ε ^ 2 + 1) + -min (min (ε ^ 2) a) 1
    linarith [min_le_left (min (ε ^ 2) a) 1, min_le_left (ε ^ 2) a]

private lemma integrableOn_and_integral_Ioi_inv_mul_meijerG_one_three {ε a c μ : ℝ} {q s : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hq : 1 ≤ q) (hs : 1 ≤ s) (hc : 0 < c) (hμ : 0 < μ) :
    IntegrableOn (fun γ : ℝ ↦ (1 / γ) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (c * (γ / μ) ^ ((1 : ℝ) / (s : ℝ)))) (Ioi 0) ∧
      ∫ γ in Ioi (0 : ℝ), (1 / γ) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (c * (γ / μ) ^ ((1 : ℝ) / (s : ℝ))) =
      (s : ℝ) * Real.Gamma a * ((q - 1).factorial : ℝ) / ε ^ 2 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let φ : ℝ → ℝ := fun γ ↦ c * (γ / μ) ^ ((1 : ℝ) / (s : ℝ))
  have hbij : BijOn φ (Ioi 0) (Ioi 0) := by
    refine ⟨fun γ (hγ : 0 < γ) ↦ mul_pos hc (Real.rpow_pos_of_pos (div_pos hγ hμ) _),
      fun γ₁ hγ₁ γ₂ hγ₂ h ↦ ?_,
      fun y (hy : 0 < y) ↦ ⟨μ * (y / c) ^ (s : ℝ),
        mul_pos hμ (Real.rpow_pos_of_pos (div_pos hy hc) _), ?_⟩⟩
    · have h1 : (γ₁ / μ) ^ ((1 : ℝ) / (s : ℝ)) = (γ₂ / μ) ^ ((1 : ℝ) / (s : ℝ)) :=
        mul_left_cancel₀ hc.ne' h
      exact mul_right_cancel₀ (inv_ne_zero hμ.ne')
        (Real.rpow_left_injOn (one_div_pos.mpr hs_pos).ne'
          (div_pos hγ₁ hμ).le (div_pos hγ₂ hμ).le h1)
    · dsimp [φ]
      rw [mul_div_cancel_left₀ _ hμ.ne', ← Real.rpow_mul (div_pos hy hc).le,
        mul_one_div_cancel hs_pos.ne', Real.rpow_one, mul_div_cancel₀ _ hc.ne']
  have hderiv : ∀ γ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ
      (c * ((1 / (s : ℝ)) * (γ / μ) ^ ((1 : ℝ) / (s : ℝ) - 1) * μ⁻¹)) (Ioi 0) γ := by
    intro γ (hγ : 0 < γ)
    have hd1 := ((hasDerivAt_id γ).div_const μ).rpow_const (p := (1 : ℝ) / (s : ℝ))
      (Or.inl (div_pos hγ hμ).ne')
    refine (hd1.const_mul c).congr_deriv ?_ |>.hasDerivWithinAt
    dsimp; ring
  have hstrip := isFoxHOpenStrip_meijerG_one_three hε ha hq
  have hmin0 : 0 < min (min (ε ^ 2) a) 1 := lt_min (lt_min (sq_pos_of_pos hε) ha) zero_lt_one
  have hm0 := Real.hasMellin_meijerG_of_isFoxHOpenStrip (s := 0) hstrip
    (by simp [hmin0]) (by simp)
  have hm0_int : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ ((0 : ℂ) - 1) •
      (Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] y : ℂ)) (Ioi 0) := hm0.1
  have hint_y : IntegrableOn (fun y : ℝ ↦
      y⁻¹ * Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] y) (Ioi 0) := by
    refine IntegrableOn.congr_fun hm0_int.re (fun y _ ↦ ?_) measurableSet_Ioi
    rw [RCLike.re_to_complex, smul_eq_mul, zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hval_y : ∫ y in Ioi (0 : ℝ),
      y⁻¹ * Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] y =
      Real.Gamma a * ((q - 1).factorial : ℝ) / ε ^ 2 := by
    have hre := congrArg Complex.re hm0.2
    rw [mellin, ← RCLike.re_to_complex, ← integral_re hm0_int] at hre
    have hl : (∫ y in Ioi (0 : ℝ), RCLike.re ((y : ℂ) ^ ((0 : ℂ) - 1) •
          (Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] y : ℂ))) =
        ∫ y in Ioi (0 : ℝ), y⁻¹ * Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [RCLike.re_to_complex, smul_eq_mul, zero_sub, Complex.cpow_neg_one, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hr : (Complex.meijerGKernel 3 0 (fun j ↦ ((![ε ^ 2 + 1] j : ℝ) : ℂ))
        (fun k ↦ ((![ε ^ 2, a, (q : ℝ)] k : ℝ) : ℂ)) 0).re =
        Real.Gamma a * ((q - 1).factorial : ℝ) / ε ^ 2 := by
      rw [Complex.meijerGKernel_def, Fin.prod_univ_three, Fin.prod_univ_one]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, ↓reduceIte,
        Nat.not_lt_zero, add_zero]
      have ha0 : (![ε ^ 2 + 1] (0 : Fin 1)) = ε ^ 2 + 1 := rfl
      have hb0 : (![ε ^ 2, a, (q : ℝ)] (0 : Fin 3)) = ε ^ 2 := rfl
      have hb1 : (![ε ^ 2, a, (q : ℝ)] (1 : Fin 3)) = a := rfl
      have hb2 : (![ε ^ 2, a, (q : ℝ)] (2 : Fin 3)) = (q : ℝ) := rfl
      rw [ha0, hb0, hb1, hb2, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        Complex.Gamma_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.ofReal_re, Real.Gamma_add_one (sq_pos_of_pos hε).ne',
        show (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 by
          rw [Nat.cast_sub hq, Nat.cast_one, sub_add_cancel],
        Real.Gamma_nat_eq_factorial]
      field_simp [(sq_pos_of_pos hε).ne']
    rw [hl] at hre
    exact hre.trans hr
  have hpt : EqOn (fun γ : ℝ ↦ |c * ((1 / (s : ℝ)) * (γ / μ) ^ ((1 : ℝ) / (s : ℝ) - 1) * μ⁻¹)| •
        ((φ γ)⁻¹ * Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] (φ γ)))
      (fun γ : ℝ ↦ (1 / (s : ℝ)) * ((1 / γ) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] (φ γ))) (Ioi 0) := by
    intro γ hγ
    have hγ0 : 0 < γ := hγ
    have hpow_pos : 0 < (γ / μ) ^ ((1 : ℝ) / (s : ℝ) - 1) :=
      Real.rpow_pos_of_pos (div_pos hγ0 hμ) _
    dsimp only
    rw [smul_eq_mul, abs_of_pos (by positivity)]
    dsimp [φ]
    have hp : (γ / μ) ^ ((1 : ℝ) / (s : ℝ) - 1) * ((γ / μ) ^ ((1 : ℝ) / (s : ℝ)))⁻¹ =
        (γ / μ)⁻¹ := by
      rw [← Real.rpow_neg (div_pos hγ0 hμ).le, ← Real.rpow_add (div_pos hγ0 hμ),
        show (1 : ℝ) / (s : ℝ) - 1 + -(1 / (s : ℝ)) = -1 by ring, Real.rpow_neg_one]
    have hsc : c * ((1 / (s : ℝ)) * (γ / μ) ^ ((1 : ℝ) / (s : ℝ) - 1) * μ⁻¹) *
        (c * (γ / μ) ^ ((1 : ℝ) / (s : ℝ)))⁻¹ = (1 / (s : ℝ)) * (1 / γ) := by
      rw [mul_inv, ← mul_assoc (c * _),
        show c * ((1 / (s : ℝ)) * (γ / μ) ^ ((1 : ℝ) / (s : ℝ) - 1) * μ⁻¹) * c⁻¹ =
          (1 / (s : ℝ)) * μ⁻¹ * (γ / μ) ^ ((1 : ℝ) / (s : ℝ) - 1) by field_simp [hc.ne'],
        mul_assoc ((1 / (s : ℝ)) * μ⁻¹), hp]
      field_simp [hγ0.ne', hμ.ne', hs_pos.ne']
    rw [← mul_assoc, hsc, mul_assoc]
  have hint_pre : IntegrableOn (fun γ : ℝ ↦
      |c * ((1 / (s : ℝ)) * (γ / μ) ^ ((1 : ℝ) / (s : ℝ) - 1) * μ⁻¹)| •
        ((φ γ)⁻¹ * Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] (φ γ)))
      (Ioi 0) := by
    have himg : IntegrableOn (fun y : ℝ ↦ y⁻¹ * Real.meijerG 3 0 ![ε ^ 2 +
      1] ![ε ^ 2, a, (q : ℝ)] y)
        (φ '' Ioi 0) := by rwa [hbij.image_eq]
    have hs1 : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul hs1 hderiv hbij.injOn
      (fun y : ℝ ↦ y⁻¹ * Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] y)).mp himg
  have hint_pull : IntegrableOn (fun γ : ℝ ↦ (1 / (s : ℝ)) * ((1 / γ) *
      Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] (φ γ))) (Ioi 0) :=
    IntegrableOn.congr_fun hint_pre hpt measurableSet_Ioi
  have hint_main : IntegrableOn (fun γ : ℝ ↦ (1 / γ) *
      Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] (φ γ)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hint_pull.const_mul (s : ℝ)) (fun γ _ ↦ ?_) measurableSet_Ioi
    dsimp; field_simp [hs_pos.ne']
  have hval_main : ∫ γ in Ioi (0 : ℝ), (1 / γ) *
      Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] (φ γ) =
      (s : ℝ) * Real.Gamma a * ((q - 1).factorial : ℝ) / ε ^ 2 := by
    have h1 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hbij.injOn
      (fun y : ℝ ↦ y⁻¹ * Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)] y)
    rw [hbij.image_eq, hval_y, setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_const_mul] at h1
    have h2 := congrArg ((s : ℝ) * ·) h1.symm
    rwa [← mul_assoc, mul_one_div_cancel hs_pos.ne', one_mul,
      show (s : ℝ) * (Real.Gamma a * ((q - 1).factorial : ℝ) / ε ^ 2) =
        (s : ℝ) * Real.Gamma a * ((q - 1).factorial : ℝ) / ε ^ 2 by ring] at h2
  exact ⟨hint_main, hval_main⟩

private lemma integrableOn_finset_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (t : Finset ι) {f : ι → α → E} {s : Set α}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | insert i t hi ih =>
    have hf' : ∀ j ∈ t, IntegrableOn (f j) s μ := fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i t)).add (ih hf')

private lemma setIntegral_finset_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (t : Finset ι) {f : ι → α → E} {s : Set α}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    ∫ x in s, (∑ i ∈ t, f i x) ∂μ = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    have hf' : ∀ j ∈ t, IntegrableOn (f j) s μ := fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)
    have hsum : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
      ext x; rw [Finset.sum_insert hi]
    rw [hsum, integral_add (hf i (Finset.mem_insert_self i t)) (integrableOn_finset_sum t hf'),
      ih hf', Finset.sum_insert hi]

private lemma integrable_malagaPDFReal {a ε r ζt U : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hU : 0 < U)
    (hb : 1 ≤ b) (hs : s = 1 ∨ s = 2) :
    Integrable (malagaPDFReal a ε r ζt U b s) volume := by
  have hs_pos : 1 ≤ s := by rcases hs with rfl | rfl <;> omega
  have hZ2 := malagaCoeffZ2_pos ha hε hr hζ hb
  have hSNR := malagaElectricalSNR_pos ha hε hr hζ hU hb hs
  have h_ioi : IntegrableOn (malagaPDFReal a ε r ζt U b s) (Ioi 0) := by
    have hsum_int : IntegrableOn (fun γ : ℝ ↦ ∑ q ∈ Finset.Icc 1 b,
        (malagaCoeffZ1 a ε r ζt b s * malagaCoeffH a r ζt b q) * ((1 / γ) *
          Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
            (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
              ((1 : ℝ) / (s : ℝ))))) (Ioi 0) :=
      integrableOn_finset_sum _ fun q hq ↦
        (integrableOn_and_integral_Ioi_inv_mul_meijerG_one_three hε ha
          (Finset.mem_Icc.mp hq).1 hs_pos hZ2 hSNR).1.const_mul _
    refine IntegrableOn.congr_fun hsum_int (fun γ hγ ↦ ?_) measurableSet_Ioi
    have hγ0 : 0 < γ := hγ
    rw [malagaPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hε, hr, hζ, hU, hb, hs, hγ0⟩ h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  have h_iic : IntegrableOn (malagaPDFReal a ε r ζt U b s) (Ioi 0)ᶜ := by
    rw [Set.compl_Ioi]
    exact IntegrableOn.congr_fun (integrableOn_zero)
      (fun γ hγ ↦ (malagaPDFReal_of_nonpos hγ).symm) measurableSet_Iic
  have hunion : IntegrableOn (malagaPDFReal a ε r ζt U b s) (Ioi 0 ∪ (Ioi 0)ᶜ) volume :=
    h_ioi.union h_iic
  rw [Set.union_compl_self, integrableOn_univ] at hunion
  exact hunion

/-- Total unit mass $\int_{\mathbb{R}} f_\gamma(\gamma)\,d\gamma = 1$ of the Málaga density. -/
theorem integral_malagaPDFReal_eq_one {a ε r ζt U : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hU : 0 < U)
    (hb : 1 ≤ b) (hs : s = 1 ∨ s = 2) :
    ∫ γ : ℝ, malagaPDFReal a ε r ζt U b s γ = 1 := by
  have hs_pos : 1 ≤ s := by rcases hs with rfl | rfl <;> omega
  have hZ2 := malagaCoeffZ2_pos ha hε hr hζ hb
  have hSNR := malagaElectricalSNR_pos ha hε hr hζ hU hb hs
  have hint := integrable_malagaPDFReal ha hε hr hζ hU hb hs
  rw [← integral_add_compl measurableSet_Ioi hint, Set.compl_Ioi,
    setIntegral_congr_fun measurableSet_Iic (fun γ hγ ↦ malagaPDFReal_of_nonpos hγ),
    integral_zero, add_zero]
  have hrew : EqOn (malagaPDFReal a ε r ζt U b s) (fun γ : ℝ ↦ ∑ q ∈ Finset.Icc 1 b,
      (malagaCoeffZ1 a ε r ζt b s * malagaCoeffH a r ζt b q) * ((1 / γ) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ))))) (Ioi 0) := by
    intro γ hγ
    have hγ0 : 0 < γ := hγ
    rw [malagaPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hε, hr, hζ, hU, hb, hs, hγ0⟩ h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrew,
    setIntegral_finset_sum _ fun q hq ↦
      (integrableOn_and_integral_Ioi_inv_mul_meijerG_one_three hε ha
        (Finset.mem_Icc.mp hq).1 hs_pos hZ2 hSNR).1.const_mul _]
  have hterm : ∀ q ∈ Finset.Icc 1 b,
      ∫ γ in Ioi (0 : ℝ), (malagaCoeffZ1 a ε r ζt b s * malagaCoeffH a r ζt b q) * ((1 / γ) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ)))) =
      (Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
        (r * (b : ℝ) + ζt) ^ (b - 1) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    rw [integral_const_mul,
      (integrableOn_and_integral_Ioi_inv_mul_meijerG_one_three hε ha hq1 hs_pos hZ2 hSNR).2,
      malagaCoeffZ1_mul_coeffH ha hr hζ hb hs_pos hq1]
    have hne_s : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs_pos).ne'
    have hne_Γ : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hne_ε : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
    have hne_fac : ((q - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_rbz : (r * (b : ℝ) + ζt) ^ (b - 1) ≠ 0 := (by positivity)
    field_simp [hne_s, hne_Γ, hne_ε, hne_fac, hne_rbz]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hshift : ∑ q ∈ Finset.Icc 1 b,
      (Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) =
      ∑ k ∈ Finset.range b,
        (Nat.choose (b - 1) k : ℝ) * (r * (b : ℝ)) ^ (b - 1 - k) * ζt ^ k := by
    refine Finset.sum_bij (fun q _ ↦ q - 1)
      (fun q hq ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega))
      (fun q₁ hq₁ q₂ hq₂ h ↦ by have := Finset.mem_Icc.mp hq₁; have := Finset.mem_Icc.mp hq₂; omega)
      (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
        Nat.add_sub_cancel k 1⟩)
      (fun q hq ↦ by
        have := Finset.mem_Icc.mp hq
        rw [show b - q = b - 1 - (q - 1) by omega])
  have hbin : ∑ k ∈ Finset.range b,
      (Nat.choose (b - 1) k : ℝ) * (r * (b : ℝ)) ^ (b - 1 - k) * ζt ^ k =
      (r * (b : ℝ) + ζt) ^ (b - 1) := by
    have h := add_pow ζt (r * (b : ℝ)) (b - 1)
    rw [add_comm ζt (r * (b : ℝ)), Nat.sub_add_cancel hb] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hshift, hbin, div_self (by positivity)]

/-- `ProbabilityTheory.malagaMeasure a ε r ζt U b s` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_malagaMeasure {a ε r ζt U : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hU : 0 < U)
    (hb : 1 ≤ b) (hs : s = 1 ∨ s = 2) :
    IsProbabilityMeasure (malagaMeasure a ε r ζt U b s) := by
  refine ⟨?_⟩
  rw [malagaMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnonneg : ∀ᵐ γ ∂volume, 0 ≤ malagaPDFReal a ε r ζt U b s γ :=
    ae_of_all _ (malagaPDFReal_nonneg a ε r ζt U b s)
  have hint := integrable_malagaPDFReal ha hε hr hζ hU hb hs
  change ∫⁻ γ : ℝ, ENNReal.ofReal (malagaPDFReal a ε r ζt U b s γ) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    integral_malagaPDFReal_eq_one ha hε hr hζ hU hb hs, ENNReal.ofReal_one]

private lemma isFoxHOpenStrip_meijerG_s {ε a : ℝ} {q s : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hq : 1 ≤ q) (hs : 1 ≤ s) :
    Hypergeometric.IsFoxHOpenStrip (3 * s) 0
      (fun j ↦ ((malagaSeqL1 ε s j : ℝ) : ℂ)) (fun _ ↦ 1)
      (fun k ↦ ((malagaSeqL2 ε a q s k : ℝ) : ℂ)) (fun _ ↦ 1)
      (-min (min (ε ^ 2) a) 1 / (s : ℝ)) 1 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmin : 0 < min (min (ε ^ 2) a) 1 := lt_min (lt_min (sq_pos_of_pos hε) ha) zero_lt_one
  refine Real.isFoxHOpenStrip_unit_of_meijerG
    (lt_trans (div_neg_of_neg_of_pos (neg_lt_zero.mpr hmin) hs_pos) zero_lt_one)
    (by omega) (Nat.zero_le _)
    (by omega) (fun k _ ↦ ?_) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    (fun k hk ↦ absurd k.2 (by omega)) (fun j _ ↦ ?_)
  · rw [malagaSeqL2_def]
    split_ifs
    · have : min (min (ε ^ 2) a) 1 ≤ ε ^ 2 :=
        (min_le_left _ _).trans (min_le_left _ _)
      have : 0 ≤ (k.1 : ℝ) := Nat.cast_nonneg _
      have hnum : 0 ≤ ε ^ 2 + (k.1 : ℝ) - min (min (ε ^ 2) a) 1 := by linarith
      rw [neg_div, ← sub_eq_add_neg, ← sub_div]
      exact div_nonneg hnum hs_pos.le
    · have : min (min (ε ^ 2) a) 1 ≤ a := (min_le_left _ _).trans (min_le_right _ _)
      have : 0 ≤ ((k.1 - s : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnum : 0 ≤ a + ((k.1 - s : ℕ) : ℝ) - min (min (ε ^ 2) a) 1 := by linarith
      rw [neg_div, ← sub_eq_add_neg, ← sub_div]
      exact div_nonneg hnum hs_pos.le
    · have : min (min (ε ^ 2) a) 1 ≤ (q : ℝ) :=
        (min_le_right _ _).trans (Nat.one_le_cast.mpr hq)
      have : 0 ≤ ((k.1 - 2 * s : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnum : 0 ≤ (q : ℝ) + ((k.1 - 2 * s : ℕ) : ℝ) - min (min (ε ^ 2) a) 1 := by linarith
      rw [neg_div, ← sub_eq_add_neg, ← sub_div]
      exact div_nonneg hnum hs_pos.le
  · rw [malagaSeqL1_def]
    have h1 : min (min (ε ^ 2) a) 1 ≤ ε ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : 0 ≤ (j.1 : ℝ) := Nat.cast_nonneg _
    rw [neg_div, ← sub_eq_add_neg, ← sub_div]
    exact div_nonneg (by linarith) hs_pos.le

private lemma isFoxHOpenStrip_meijerG_cdf_s {ε a : ℝ} {q s : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hq : 1 ≤ q) (hs : 1 ≤ s) :
    Hypergeometric.IsFoxHOpenStrip (3 * s) 1
      (fun j ↦ ((Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) (malagaSeqL1 ε s) j : ℝ) : ℂ)) (fun _ ↦ 1)
      (fun k ↦ ((Fin.snoc (α := fun _ ↦ ℝ) (malagaSeqL2 ε a q s) (0 : ℝ) k : ℝ) : ℂ))
      (fun _ ↦ 1) (-min (min (ε ^ 2) a) 1 / (s : ℝ)) 0 := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmin : 0 < min (min (ε ^ 2) a) 1 := lt_min (lt_min (sq_pos_of_pos hε) ha) zero_lt_one
  refine Real.isFoxHOpenStrip_unit_of_meijerG (div_neg_of_neg_of_pos (neg_lt_zero.mpr hmin) hs_pos)
    (by omega) (by omega) (by omega) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_)
  · obtain ⟨k₀, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_of_val_ne (Nat.ne_of_lt hk))
    change 0 ≤ (Fin.snoc (α := fun _ ↦ ℝ) (malagaSeqL2 ε a q s) (0 : ℝ) k₀.castSucc : ℝ) +
      (-min (min (ε ^ 2) a) 1 / (s : ℝ))
    rw [Fin.snoc_castSucc (α := fun _ ↦ ℝ), malagaSeqL2_def]
    split_ifs
    · have : min (min (ε ^ 2) a) 1 ≤ ε ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
      have : 0 ≤ (k₀.1 : ℝ) := Nat.cast_nonneg _
      rw [neg_div, ← sub_eq_add_neg, ← sub_div]
      exact div_nonneg (by linarith) hs_pos.le
    · have : min (min (ε ^ 2) a) 1 ≤ a := (min_le_left _ _).trans (min_le_right _ _)
      have : 0 ≤ ((k₀.1 - s : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [neg_div, ← sub_eq_add_neg, ← sub_div]
      exact div_nonneg (by linarith) hs_pos.le
    · have : min (min (ε ^ 2) a) 1 ≤ (q : ℝ) :=
        (min_le_right _ _).trans (Nat.one_le_cast.mpr hq)
      have : 0 ≤ ((k₀.1 - 2 * s : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [neg_div, ← sub_eq_add_neg, ← sub_div]
      exact div_nonneg (by linarith) hs_pos.le
  · have hj0 : j = 0 := Fin.ext (by
      have hjv : (j : ℕ) < 1 := hj
      exact Nat.lt_one_iff.mp hjv)
    subst hj0
    change 0 ≤ 1 - (Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) (malagaSeqL1 ε s) 0) - 0
    simp
  · have hk_eq : k = Fin.last (3 * s) := Fin.ext (by
      have hkv : 3 * s ≤ (k : ℕ) := hk
      have hklt : (k : ℕ) < 3 * s + 1 := k.2
      simp only [Fin.val_last]
      omega)
    subst hk_eq
    change 0 ≤ 1 - (Fin.snoc (α := fun _ ↦ ℝ) (malagaSeqL2 ε a q s) (0 : ℝ) (Fin.last (3 * s))) - 0
    simp
  · have hj_ne0 : j ≠ 0 := fun h0 ↦ by
      have hjv : 1 ≤ (j : ℕ) := hj
      rw [h0, Fin.val_zero] at hjv
      omega
    obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq.mpr hj_ne0
    change 0 ≤ (Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) (malagaSeqL1 ε s) j₀.succ) +
      (-min (min (ε ^ 2) a) 1 / (s : ℝ))
    rw [Fin.cons_succ, malagaSeqL1_def]
    have h1 : min (min (ε ^ 2) a) 1 ≤ ε ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : 0 ≤ (j₀.1 : ℝ) := Nat.cast_nonneg _
    rw [neg_div, ← sub_eq_add_neg, ← sub_div]
    exact div_nonneg (by linarith) hs_pos.le

private lemma integral_Ioc_inv_mul_meijerG_s {ε a c γ : ℝ} {q s : ℕ}
    (hε : 0 < ε) (ha : 0 < a) (hq : 1 ≤ q) (hs : 1 ≤ s) (hc : 0 < c) (hγ : 0 < γ) :
    ∫ t in Ioc (0 : ℝ) γ, (1 / t) *
        Real.meijerG (3 * s) 0 (malagaSeqL1 ε s) (malagaSeqL2 ε a q s) (c * t) =
      Real.meijerG (3 * s) 1
        (Fin.cons (1 : ℝ) (malagaSeqL1 ε s))
        (Fin.snoc (malagaSeqL2 ε a q s) (0 : ℝ)) (c * γ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hmin : 0 < min (min (ε ^ 2) a) 1 := lt_min (lt_min (sq_pos_of_pos hε) ha) zero_lt_one
  set σ₀ : ℝ := -min (min (ε ^ 2) a) 1 / (2 * (s : ℝ))
  have hσ₀_neg : σ₀ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hmin) (by positivity)
  have hσ₀_gt : -min (min (ε ^ 2) a) 1 / (s : ℝ) < σ₀ := by
    dsimp [σ₀]
    rw [neg_div, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by positivity) hs_pos]
    nlinarith
  have hstrip0 := isFoxHOpenStrip_meijerG_s hε ha hq hs
  have hstrip1 := isFoxHOpenStrip_meijerG_cdf_s hε ha hq hs
  have hσ₀_mem0 : σ₀ ∈ Ioo (-min (min (ε ^ 2) a) 1 / (s : ℝ)) 1 := ⟨hσ₀_gt, by linarith⟩
  have hσ₀_mem1 : σ₀ ∈ Ioo (-min (min (ε ^ 2) a) 1 / (s : ℝ)) 0 := ⟨hσ₀_gt, hσ₀_neg⟩
  let K0 : ℂ → ℂ := Complex.meijerGKernel (3 * s) 0
    (fun j ↦ ((malagaSeqL1 ε s j : ℝ) : ℂ)) (fun k ↦ ((malagaSeqL2 ε a q s k : ℝ) : ℂ))
  let K1 : ℂ → ℂ := Complex.meijerGKernel (3 * s) 1
    (fun j ↦ ((Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) (malagaSeqL1 ε s) j : ℝ) : ℂ))
    (fun k ↦ ((Fin.snoc (α := fun _ ↦ ℝ) (malagaSeqL2 ε a q s) (0 : ℝ) k : ℝ) : ℂ))
  have hvert0 : Complex.VerticalIntegrable K0 σ₀ := by
    obtain ⟨_, hm, hn, hA, hB, hconv, hb₁, _, _, ha₁⟩ :=
      (Hypergeometric.isFoxHOpenStrip_iff (3 * s) 0 _ _ _ _ _ _).mp hstrip0
    have hfs := Hypergeometric.isFoxHStrip_of_foxHConvergenceCoeff_pos (3 * s) 0
      (fun j ↦ ((malagaSeqL1 ε s j : ℝ) : ℂ)) (fun _ ↦ 1)
      (fun k ↦ ((malagaSeqL2 ε a q s k : ℝ) : ℂ)) (fun _ ↦ 1) σ₀ hm hn hA hB hconv
      (fun k hk ↦ by
        have hb1k := hb₁ k hk
        simp only [Complex.ofReal_re, one_mul] at hb1k ⊢
        linarith)
      (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
      (fun k _ _ _ ↦ absurd k.2 (by omega))
      (fun j hj k h_eq ↦ by
        have ha1j := ha₁ j hj
        simp only [Complex.ofReal_re, one_mul] at ha1j h_eq
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith)
    have hK0_fn : K0 = Hypergeometric.foxHKernel (3 * s) 0
        (fun j ↦ ((malagaSeqL1 ε s j : ℝ) : ℂ)) (fun _ ↦ 1)
        (fun k ↦ ((malagaSeqL2 ε a q s k : ℝ) : ℂ)) (fun _ ↦ 1) :=
      funext fun u ↦ Complex.meijerGKernel_eq_foxHKernel _ _ _ _ u
    rw [hK0_fn]
    exact hfs.2.2.2.2.2.2
  let μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 γ)
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    ((1 / p.1 : ℝ) : ℂ) * (((c * p.1 : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (p.2 : ℂ) * Complex.I)) *
      K0 ((σ₀ : ℂ) + (p.2 : ℂ) * Complex.I))
  have hΦ_int : Integrable Φ (μt.prod volume) := by
    have hK0_cont : Continuous fun τ : ℝ ↦ K0 ((σ₀ : ℂ) + (τ : ℂ) * Complex.I) := by
      have hk_ne' : ∀ (k : Fin (3 * s)) (τ : ℝ) (m : ℕ),
          ((malagaSeqL2 ε a q s k : ℝ) : ℂ) + ((σ₀ : ℂ) + (τ : ℂ) * Complex.I) ≠ -(m : ℂ) := by
        intro k τ m h
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, Complex.ofReal_im, Complex.neg_re, Complex.natCast_re] at hre
        have hpos : 0 < malagaSeqL2 ε a q s k + σ₀ := by
          obtain ⟨_, _, _, _, _, _, hb₁, _, _, _⟩ :=
            (Hypergeometric.isFoxHOpenStrip_iff (3 * s) 0 _ _ _ _ _ _).mp hstrip0
          have hb1k := hb₁ k k.2
          simp only [Complex.ofReal_re, one_mul] at hb1k
          linarith
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      have hj_ne : ∀ (j : Fin s) (τ : ℝ),
          Complex.Gamma (((malagaSeqL1 ε s j : ℝ) : ℂ) + ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)) ≠ 0 := by
        intro j τ
        refine Complex.Gamma_ne_zero_of_re_pos ?_
        obtain ⟨_, _, _, _, _, _, _, _, _, ha₁⟩ :=
          (Hypergeometric.isFoxHOpenStrip_iff (3 * s) 0 _ _ _ _ _ _).mp hstrip0
        have ha1j := ha₁ j (Nat.zero_le _)
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, Complex.ofReal_im, one_mul] at ha1j ⊢
        linarith
      dsimp [K0]
      simp_rw [Complex.meijerGKernel_def]
      refine Continuous.mul ?_ ?_
      · refine continuous_finset_prod_aux _ fun k _ ↦ ?_
        simp only [k.2, ↓reduceIte]
        rw [continuous_iff_continuousAt]
        intro τ
        have hd := Complex.differentiableAt_Gamma _ (hk_ne' k τ)
        have harg : ContinuousAt (fun τ' : ℝ ↦ ((malagaSeqL2 ε a q s k : ℝ) : ℂ) +
            ((σ₀ : ℂ) + (τ' : ℂ) * Complex.I)) τ := by fun_prop
        exact ContinuousAt.comp_of_eq (f := fun τ' : ℝ ↦ ((malagaSeqL2 ε a q s k : ℝ) : ℂ) +
            ((σ₀ : ℂ) + (τ' : ℂ) * Complex.I)) (g := Complex.Gamma)
          hd.continuousAt harg rfl
      · refine continuous_finset_prod_aux _ fun j _ ↦ ?_
        simp only [Nat.not_lt_zero, ↓reduceIte]
        rw [continuous_iff_continuousAt]
        intro τ
        refine ContinuousAt.inv₀ ?_ (hj_ne j τ)
        have hne : ∀ m : ℕ, ((malagaSeqL1 ε s j : ℝ) : ℂ) +
            ((σ₀ : ℂ) + (τ : ℂ) * Complex.I) ≠ -(m : ℂ) := fun m h ↦ by
          have hre := congrArg Complex.re h
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            mul_zero, Complex.ofReal_im, Complex.neg_re, Complex.natCast_re] at hre
          obtain ⟨_, _, _, _, _, _, _, _, _, ha₁⟩ :=
            (Hypergeometric.isFoxHOpenStrip_iff (3 * s) 0 _ _ _ _ _ _).mp hstrip0
          have ha1j := ha₁ j (Nat.zero_le _)
          simp only [Complex.ofReal_re, one_mul] at ha1j
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          linarith
        have harg : ContinuousAt (fun τ' : ℝ ↦ ((malagaSeqL1 ε s j : ℝ) : ℂ) +
            ((σ₀ : ℂ) + (τ' : ℂ) * Complex.I)) τ := by fun_prop
        exact ContinuousAt.comp_of_eq (f := fun τ' : ℝ ↦ ((malagaSeqL1 ε s j : ℝ) : ℂ) +
            ((σ₀ : ℂ) + (τ' : ℂ) * Complex.I)) (g := Complex.Gamma)
          (Complex.differentiableAt_Gamma _ hne).continuousAt harg rfl
    have hmeas : AEStronglyMeasurable Φ (μt.prod volume) := by
      have hK0_meas : Measurable (fun τ : ℝ ↦ K0 ((σ₀ : ℂ) + (τ : ℂ) * Complex.I)) :=
        hK0_cont.measurable
      have hΦ_meas : Measurable Φ := by
        dsimp [Φ]
        refine Measurable.mul (Complex.continuous_ofReal.measurable.comp (by fun_prop))
          (Measurable.mul ?_ (hK0_meas.comp measurable_snd))
        simp_rw [Complex.cpow_def]
        refine Measurable.ite
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul measurable_fst)) (measurableSet_singleton 0))
          (Measurable.ite (Measurable.neg (Measurable.const_add
            ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_const) _)
            (measurableSet_singleton 0)) measurable_const measurable_const)
          (Complex.continuous_exp.measurable.comp
            ((Complex.measurable_log.comp (Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul measurable_fst))).mul
              (measurable_const.add ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul
                measurable_const)).neg))
      exact hΦ_meas.aestronglyMeasurable
    have ht_int : Integrable (fun t : ℝ ↦ c ^ (-σ₀) * t ^ (-σ₀ - 1)) μt := by
      have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-σ₀ - 1)) (Ioc 0 γ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      exact h1.const_mul (c ^ (-σ₀))
    have hdom_int : Integrable (fun p : ℝ × ℝ ↦
        (c ^ (-σ₀) * p.1 ^ (-σ₀ - 1)) * ‖K0 ((σ₀ : ℂ) + (p.2 : ℂ) * Complex.I)‖)
        (μt.prod volume) :=
      ht_int.mul_prod hvert0.norm
    refine hdom_int.mono' hmeas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with
      p hp
    have ht0 : 0 < p.1 := hp.1
    dsimp [Φ]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hc ht0), Real.mul_rpow hc.le ht0.le]
    have hre_exp : (-((σ₀ : ℂ) + (p.2 : ℂ) * Complex.I)).re = -σ₀ := by simp
    rw [hre_exp]
    have hpre : 1 / p.1 * (c ^ (-σ₀) * p.1 ^ (-σ₀)) = c ^ (-σ₀) * p.1 ^ (-σ₀ - 1) := by
      rw [Real.rpow_sub ht0, Real.rpow_one]; ring
    rw [← mul_assoc (1 / p.1), ← mul_assoc (1 / p.1), mul_assoc (1 / p.1) (c ^ (-σ₀)), hpre]
  have hleft : ∀ t ∈ Ioc (0 : ℝ) γ,
      ((1 / t : ℝ) : ℂ) *
        (Real.meijerG (3 * s) 0 (malagaSeqL1 ε s) (malagaSeqL2 ε a q s) (c * t) : ℂ) =
      (1 / (2 * Real.pi) : ℝ) • ∫ τ : ℝ, Φ (t, τ) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hG0 := Real.meijerG_eq_foxHReal_of_isFoxHOpenStrip (mul_pos hc ht0) hstrip0 hσ₀_mem0
    rw [Hypergeometric.foxHReal_eq_mellinInv] at hG0
    have hK0_eq : Hypergeometric.foxHKernel (3 * s) 0 (fun j ↦ ((malagaSeqL1 ε s j : ℝ) : ℂ))
        (fun _ ↦ 1) (fun k ↦ ((malagaSeqL2 ε a q s k : ℝ) : ℂ)) (fun _ ↦ 1) = K0 :=
      funext fun u ↦ (Complex.meijerGKernel_eq_foxHKernel _ _ _ _ u).symm
    rw [hK0_eq, mellinInv] at hG0
    rw [hG0, Complex.real_smul, Complex.real_smul, ← mul_assoc,
      mul_comm ((1 / t : ℝ) : ℂ), mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    dsimp [Φ]
  have hK1_eq : ∀ τ : ℝ,
      K1 ((σ₀ : ℂ) + (τ : ℂ) * Complex.I) =
        (-((σ₀ : ℂ) + (τ : ℂ) * Complex.I))⁻¹ * K0 ((σ₀ : ℂ) + (τ : ℂ) * Complex.I) := by
    intro τ
    set u : ℂ := (σ₀ : ℂ) + (τ : ℂ) * Complex.I
    have hu_re : u.re = σ₀ := by simp [u]
    have hu : u ≠ 0 := fun h ↦ by linarith [show (0 : ℂ).re = 0 from rfl, congrArg Complex.re h]
    dsimp [K1, K0]
    rw [Complex.meijerGKernel_def, Complex.meijerGKernel_def]
    have hprod_b : (∏ k : Fin (3 * s + 1),
        if (k : ℕ) < 3 * s then
          Complex.Gamma (((Fin.snoc (α := fun _ ↦ ℝ) (malagaSeqL2 ε a q s) 0 k : ℝ) : ℂ) + u)
        else (Complex.Gamma (1 - ((Fin.snoc (α := fun _ ↦ ℝ)
            (malagaSeqL2 ε a q s) 0 k : ℝ) : ℂ) - u))⁻¹) =
        (∏ k : Fin (3 * s),
          Complex.Gamma (((malagaSeqL2 ε a q s k : ℝ) : ℂ) + u)) *
          (Complex.Gamma (1 - u))⁻¹ := by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.is_lt, ↓reduceIte,
        Fin.val_last, lt_self_iff_false, Complex.ofReal_zero, sub_zero]
    have hprod_b0 : (∏ k : Fin (3 * s),
        if (k : ℕ) < 3 * s then Complex.Gamma (((malagaSeqL2 ε a q s k : ℝ) : ℂ) + u)
        else (Complex.Gamma (1 - ((malagaSeqL2 ε a q s k : ℝ) : ℂ) - u))⁻¹) =
        ∏ k : Fin (3 * s), Complex.Gamma (((malagaSeqL2 ε a q s k : ℝ) : ℂ) + u) :=
      Finset.prod_congr rfl fun k _ ↦ ite_eq_left_iff.mpr fun hk ↦ absurd k.2 hk
    have hprod_a : (∏ j : Fin (s + 1),
        if (j : ℕ) < 1 then
          Complex.Gamma (1 - ((Fin.cons (α := fun _ ↦ ℝ) 1 (malagaSeqL1 ε s) j : ℝ) : ℂ) - u)
        else (Complex.Gamma (((Fin.cons (α := fun _ ↦ ℝ) 1 (malagaSeqL1 ε s) j : ℝ) : ℂ) + u))⁻¹) =
        Complex.Gamma (-u) *
          ∏ j : Fin s, (Complex.Gamma (((malagaSeqL1 ε s j : ℝ) : ℂ) + u))⁻¹ := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.zero_lt_one, ↓reduceIte,
        Complex.ofReal_one, sub_self, zero_sub]
      congr 1
    have hprod_a0 : (∏ j : Fin s,
        if (j : ℕ) < 0 then Complex.Gamma (1 - ((malagaSeqL1 ε s j : ℝ) : ℂ) - u)
        else (Complex.Gamma (((malagaSeqL1 ε s j : ℝ) : ℂ) + u))⁻¹) =
        ∏ j : Fin s, (Complex.Gamma (((malagaSeqL1 ε s j : ℝ) : ℂ) + u))⁻¹ :=
      Finset.prod_congr rfl fun j _ ↦ ite_eq_right_iff.mpr fun hj ↦ absurd hj (Nat.not_lt_zero _)
    rw [hprod_b, hprod_b0, hprod_a, hprod_a0]
    have hΓ1 : Complex.Gamma (1 - u) = (-u) * Complex.Gamma (-u) := by
      rw [show (1 : ℂ) - u = (-u) + 1 by ring, Complex.Gamma_add_one (-u) (neg_ne_zero.mpr hu)]
    have hΓ1_ne : Complex.Gamma (1 - u) ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      rw [Complex.sub_re, Complex.one_re, hu_re]
      linarith
    have hΓ_ne : Complex.Gamma (-u) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hΓ1
      exact hΓ1_ne hΓ1
    rw [hΓ1, mul_inv,
      show (∏ k : Fin (3 * s), Complex.Gamma (((malagaSeqL2 ε a q s k : ℝ) : ℂ) + u)) *
          ((-u)⁻¹ * (Complex.Gamma (-u))⁻¹) *
          (Complex.Gamma (-u) * ∏ j : Fin s, (Complex.Gamma (((malagaSeqL1 ε s j : ℝ) : ℂ) +
            u))⁻¹) =
        (-u)⁻¹ * ((Complex.Gamma (-u))⁻¹ * Complex.Gamma (-u)) *
          ((∏ k : Fin (3 * s), Complex.Gamma (((malagaSeqL2 ε a q s k : ℝ) : ℂ) + u)) *
            ∏ j : Fin s, (Complex.Gamma (((malagaSeqL1 ε s j : ℝ) : ℂ) + u))⁻¹) by ring,
      inv_mul_cancel₀ hΓ_ne, mul_one]
  have hinner_τ : ∀ τ : ℝ, ∫ t : ℝ, Φ (t, τ) ∂μt =
      ((c * γ : ℝ) : ℂ) ^ (-((σ₀ : ℂ) + (τ : ℂ) * Complex.I)) •
        K1 ((σ₀ : ℂ) + (τ : ℂ) * Complex.I) := by
    intro τ
    set u : ℂ := (σ₀ : ℂ) + (τ : ℂ) * Complex.I
    have hu_re : u.re = σ₀ := by simp [u]
    have hu_ne : u ≠ 0 := fun h ↦ by linarith [show (0 : ℂ).re = 0 from rfl, congrArg Complex.re h]
    have hnu_ne : -u ≠ 0 := neg_ne_zero.mpr hu_ne
    have hrew : EqOn (fun t : ℝ ↦ Φ (t, τ)) (fun t : ℝ ↦
        ((c : ℂ) ^ (-u) * K0 u) * (t : ℂ) ^ (-u - 1)) (Ioc 0 γ) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      dsimp [Φ]
      rw [one_div, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hc.le ht0.le, ← Complex.cpow_neg_one,
        show -((σ₀ : ℂ) + (τ : ℂ) * Complex.I) = -u from rfl,
        show (t : ℂ) ^ (-1 : ℂ) * ((c : ℂ) ^ (-u) * (t : ℂ) ^ (-u) * K0 u) =
          ((c : ℂ) ^ (-u) * K0 u) * ((t : ℂ) ^ (-u) * (t : ℂ) ^ (-1 : ℂ)) by ring,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      congr 1
    rw [setIntegral_congr_fun measurableSet_Ioc hrew, integral_const_mul,
      ← intervalIntegral.integral_of_le hγ.le]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hγ.le
      (f := fun t : ℝ ↦ (t : ℂ) ^ (-u) / (-u))
      (f' := fun t : ℝ ↦ (t : ℂ) ^ (-u - 1))
      ((continuous_iff_continuousAt.mpr fun t ↦
        Complex.continuousAt_ofReal_cpow_const t (-u)
          (Or.inl (by simp [hu_re, hσ₀_neg]))).continuousOn.div_const (-u))
      (fun t ht ↦ by
        have hslit : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht.1
        have hd := ((hasDerivAt_id (t : ℂ)).cpow_const (c := -u) hslit).comp_ofReal.div_const (-u)
        refine hd.congr_deriv ?_
        dsimp; field_simp [hnu_ne])
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.le).mpr
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hγ.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (r := -σ₀ - 1) (by linarith))).mono'
          (by
            simp_rw [Complex.cpow_def]
            exact (Measurable.ite (Complex.continuous_ofReal.measurable (measurableSet_singleton 0))
              measurable_const (Complex.continuous_exp.measurable.comp
                ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul
                  measurable_const))).aestronglyMeasurable)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
            simp [hu_re])))
    rw [hftc, Complex.ofReal_zero, Complex.zero_cpow hnu_ne, zero_div, sub_zero,
      hK1_eq τ, smul_eq_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hc.le hγ.le]
    ring
  have hG1 := Real.meijerG_eq_foxHReal_of_isFoxHOpenStrip (mul_pos hc hγ) hstrip1 hσ₀_mem1
  rw [Hypergeometric.foxHReal_eq_mellinInv] at hG1
  have hK1_eq' : Hypergeometric.foxHKernel (3 * s) 1
      (fun j ↦ ((Fin.cons (α := fun _ ↦ ℝ) (1 : ℝ) (malagaSeqL1 ε s) j : ℝ) : ℂ)) (fun _ ↦ 1)
      (fun k ↦ ((Fin.snoc (α := fun _ ↦ ℝ) (malagaSeqL2 ε a q s) (0 : ℝ) k : ℝ) : ℂ))
      (fun _ ↦ 1) = K1 :=
    funext fun u ↦ (Complex.meijerGKernel_eq_foxHKernel _ _ _ _ u).symm
  rw [hK1_eq', mellinInv] at hG1
  have hc_int : ((∫ t in Ioc (0 : ℝ) γ, (1 / t) *
        Real.meijerG (3 * s) 0 (malagaSeqL1 ε s) (malagaSeqL2 ε a q s) (c * t) : ℝ) : ℂ) =
      (Real.meijerG (3 * s) 1 (Fin.cons (1 : ℝ) (malagaSeqL1 ε s))
        (Fin.snoc (malagaSeqL2 ε a q s) (0 : ℝ)) (c * γ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have hleft' : EqOn (fun t : ℝ ↦ ((1 / t * Real.meijerG (3 * s) 0 (malagaSeqL1 ε s)
        (malagaSeqL2 ε a q s) (c * t) : ℝ) : ℂ))
        (fun t : ℝ ↦ (1 / (2 * Real.pi) : ℝ) • ∫ τ : ℝ, Φ (t, τ)) (Ioc 0 γ) := by
      intro t ht
      dsimp only
      rw [Complex.ofReal_mul]
      exact hleft t ht
    rw [setIntegral_congr_fun measurableSet_Ioc hleft',
      MeasureTheory.integral_smul, MeasureTheory.integral_integral_swap hΦ_int]
    change (1 / (2 * Real.pi) : ℝ) • ∫ y : ℝ, ∫ x : ℝ, Φ (x, y) ∂μt = _
    simp_rw [hinner_τ]
    exact hG1.symm
  exact Complex.ofReal_injective hc_int

/-- Closed-form Meijer-$G$ CDF of `ProbabilityTheory.malagaMeasure` for $s \in \{1, 2\}$. -/
theorem cdf_malagaMeasure_eq_malagaCDFMeijerG {a ε r ζt U γ : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hU : 0 < U)
    (hb : 1 ≤ b) (hs : s = 1 ∨ s = 2) (hγ : 0 < γ) :
    cdf (malagaMeasure a ε r ζt U b s) γ = malagaCDFMeijerG a ε r ζt U b s γ := by
  have hs_pos : 1 ≤ s := by rcases hs with rfl | rfl <;> omega
  have hprob := isProbabilityMeasure_malagaMeasure ha hε hr hζ hU hb hs
  have hint := integrable_malagaPDFReal ha hε hr hζ hU hb hs
  have hZ4 := malagaCoeffZ4_pos ha hε hr hζ hb hs_pos
  have hSNR := malagaElectricalSNR_pos ha hε hr hζ hU hb hs
  rw [cdf_eq_real, measureReal_def, malagaMeasure_def, withDensity_apply _ measurableSet_Iic]
  have hsplit : ∫⁻ t in Iic γ, malagaPDF a ε r ζt U b s t =
      ∫⁻ t in Ioc 0 γ, malagaPDF a ε r ζt U b s t := by
    rw [← Iic_union_Ioc_eq_Iic hγ.le, lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
    have hzero : ∫⁻ t in Iic (0 : ℝ), malagaPDF a ε r ζt U b s t = 0 := by
      have hcongr : ∀ t ∈ Iic (0 : ℝ), malagaPDF a ε r ζt U b s t = (fun _ : ℝ ↦ (0 : ℝ≥0∞)) t :=
        fun t ht ↦ by simp [malagaPDFReal_of_nonpos ht]
      rw [setLIntegral_congr_fun measurableSet_Iic hcongr, lintegral_zero]
    rw [hzero, zero_add]
  rw [hsplit]
  have hlint_eq : (∫⁻ t in Ioc 0 γ, malagaPDF a ε r ζt U b s t) =
      ∫⁻ t in Ioc 0 γ, ENNReal.ofReal (malagaPDFReal a ε r ζt U b s t) := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    exact malagaPDF_eq_ofReal a ε r ζt U b s t
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (ae_of_all _ (malagaPDFReal_nonneg a ε r ζt U b s)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t _ ↦
      malagaPDFReal_nonneg a ε r ζt U b s t)]
  have hrew : EqOn (malagaPDFReal a ε r ζt U b s) (fun t : ℝ ↦ ∑ q ∈ Finset.Icc 1 b,
      (malagaCoeffZ3 a ε r ζt b s * malagaCoeffW a r ζt b q s) * ((1 / t) *
        Real.meijerG (3 * s) 0 (malagaSeqL1 ε s) (malagaSeqL2 ε a q s)
          ((malagaCoeffZ4 a ε r ζt b s / malagaElectricalSNR a ε r ζt U b s) * t))) (Ioc 0 γ) := by
    intro t ht
    rw [malagaPDFReal_eq_meijerG_s ha hε hr hζ hU hb hs ht.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show malagaCoeffZ4 a ε r ζt b s * (t / malagaElectricalSNR a ε r ζt U b s) =
      (malagaCoeffZ4 a ε r ζt b s / malagaElectricalSNR a ε r ζt U b s) * t by ring]
    ring
  have hZ2 := malagaCoeffZ2_pos ha hε hr hζ hb
  have hterm_int : ∀ q ∈ Finset.Icc 1 b,
      IntegrableOn (fun t : ℝ ↦ (malagaCoeffZ3 a ε r ζt b s * malagaCoeffW a r ζt b q s) *
        ((1 / t) * Real.meijerG (3 * s) 0 (malagaSeqL1 ε s) (malagaSeqL2 ε a q s)
          ((malagaCoeffZ4 a ε r ζt b s / malagaElectricalSNR a ε r ζt U b s) * t))) (Ioc 0 γ) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hs_r : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
    have h_base : IntegrableOn (fun t : ℝ ↦ (malagaCoeffZ1 a ε r ζt b s * malagaCoeffH a r ζt b q) *
        ((1 / t) * Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (t / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ))))) (Ioi 0) :=
      (integrableOn_and_integral_Ioi_inv_mul_meijerG_one_three hε ha hq1 hs_pos hZ2
        hSNR).1.const_mul (malagaCoeffZ1 a ε r ζt b s * malagaCoeffH a r ζt b q)
    have h_ioi : IntegrableOn (fun t : ℝ ↦ (malagaCoeffZ1 a ε r ζt b s * malagaCoeffH a r ζt b q) *
        ((1 / t) * Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (t / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ))))) (Ioc 0 γ) :=
      h_base.mono_set Ioc_subset_Ioi_self
    refine IntegrableOn.congr_fun h_ioi (fun t ht ↦ ?_) measurableSet_Ioc
    have ht0 : 0 < t := ht.1
    rw [meijerG_one_three_rpow_inv_eq hε ha hq1 hs hZ2 (div_pos ht0 hSNR),
      malagaCoeffZ3_def, malagaCoeffW_def, malagaCoeffZ4_def]
    have hpow : (s : ℝ) ^ (a + (q : ℝ) - 1) = (s : ℝ) ^ (a - 1) * (s : ℝ) ^ q := by
      rw [← Real.rpow_natCast (s : ℝ) q, ← Real.rpow_add hs_r]; congr 1; ring
    rw [hpow, show (malagaCoeffZ2 a ε r ζt b) ^ s / (s : ℝ) ^ (2 * s) /
        malagaElectricalSNR a ε r ζt U b s * t =
      (malagaCoeffZ2 a ε r ζt b) ^ s / (s : ℝ) ^ (2 * s) *
        (t / malagaElectricalSNR a ε r ζt U b s) by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hrew,
    setIntegral_finset_sum _ hterm_int,
    malagaCDFMeijerG_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hε, hr, hζ, hU, hb, hs, hγ⟩ h),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [integral_const_mul,
    integral_Ioc_inv_mul_meijerG_s hε ha (Finset.mem_Icc.mp hq).1 hs_pos (div_pos hZ4 hSNR) hγ,
    show (malagaCoeffZ4 a ε r ζt b s / malagaElectricalSNR a ε r ζt U b s) * γ =
      malagaCoeffZ4 a ε r ζt b s * (γ / malagaElectricalSNR a ε r ζt U b s) by ring]
  ring

/-! ### 5. Special-Case Reductions and Non-Vacuity Witness -/

/-- General Gamma--Gamma limit ($\zeta_t > 0$ fixed, $r \to 0^+$) of the Málaga PDF. -/
theorem tendsto_malagaPDFReal_gammaGamma_of_coherentPower_pos {a ε ζt U γ : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hζ : 0 < ζt) (hU : 0 < U) (hb : 1 ≤ b)
    (hs : s = 1 ∨ s = 2) (hγ : 0 < γ) :
    Tendsto (fun r : ℝ ↦ malagaPDFReal a ε r ζt U b s γ) (𝓝[>] 0)
      (𝓝 ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a * Real.Gamma b)) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (b : ℝ)]
          ((ε ^ 2 * a * (b : ℝ) / (ε ^ 2 + 1)) *
            (γ / malagaElectricalSNR a ε 0 ζt U b s) ^ ((1 : ℝ) / (s : ℝ))))) := by
  have hs_pos : 1 ≤ s := by rcases hs with rfl | rfl <;> omega
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hSNR0 : 0 < malagaElectricalSNR a ε 0 ζt U b s := by
    rcases hs with rfl | rfl
    · simp [hU]
    · rw [malagaElectricalSNR_two]; positivity
  have hSNR_lim : Tendsto (fun r : ℝ ↦ malagaElectricalSNR a ε r ζt U b s) (𝓝[>] 0)
      (𝓝 (malagaElectricalSNR a ε 0 ζt U b s)) := by
    rcases hs with rfl | rfl
    · simp
    · simp only [malagaElectricalSNR_two]
      have hcont : ContinuousAt (fun r : ℝ ↦
          (a * ε ^ 2 * (ε ^ 2 + 1) ^ (-2 : ℝ) * (ε ^ 2 + 2) * (r + ζt)) /
            ((a + 1) * (2 * r * (r + 2 * ζt) + ζt ^ 2 * (1 + 1 / (b : ℝ)))) * U) 0 := by
        fun_prop (disch := positivity)
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont
  have hZ2_lim : Tendsto (fun r : ℝ ↦ malagaCoeffZ2 a ε r ζt b) (𝓝[>] 0)
      (𝓝 (ε ^ 2 * a * (b : ℝ) / (ε ^ 2 + 1))) := by
    simp_rw [malagaCoeffZ2_def]
    have hcont : ContinuousAt (fun r : ℝ ↦
        (ε ^ 2 * a * (b : ℝ) * (r + ζt)) / ((ε ^ 2 + 1) * (r * (b : ℝ) + ζt))) 0 := by
      fun_prop (disch := positivity)
    have h0 : Tendsto (fun r : ℝ ↦
        (ε ^ 2 * a * (b : ℝ) * (r + ζt)) / ((ε ^ 2 + 1) * (r * (b : ℝ) + ζt))) (𝓝[>] 0)
        (𝓝 ((ε ^ 2 * a * (b : ℝ) * (0 + ζt)) / ((ε ^ 2 + 1) * (0 * (b : ℝ) + ζt)))) :=
      tendsto_nhdsWithin_of_tendsto_nhds hcont
    simp only [zero_add, zero_mul] at h0
    rwa [show (ε ^ 2 * a * (b : ℝ) * ζt) / ((ε ^ 2 + 1) * ζt) =
      ε ^ 2 * a * (b : ℝ) / (ε ^ 2 + 1) by
      field_simp [hζ.ne', (by positivity : ε ^ 2 + 1 ≠ 0)]] at h0
  have hG_lim : ∀ q ∈ Finset.Icc 1 b,
      Tendsto (fun r : ℝ ↦ Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ)))) (𝓝[>] 0)
        (𝓝 (Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          ((ε ^ 2 * a * (b : ℝ) / (ε ^ 2 + 1)) *
            (γ / malagaElectricalSNR a ε 0 ζt U b s) ^ ((1 : ℝ) / (s : ℝ))))) := by
    intro q hq
    have harg_lim : Tendsto (fun r : ℝ ↦ malagaCoeffZ2 a ε r ζt b *
        (γ / malagaElectricalSNR a ε r ζt U b s) ^ ((1 : ℝ) / (s : ℝ))) (𝓝[>] 0)
        (𝓝 ((ε ^ 2 * a * (b : ℝ) / (ε ^ 2 + 1)) *
          (γ / malagaElectricalSNR a ε 0 ζt U b s) ^ ((1 : ℝ) / (s : ℝ)))) :=
      hZ2_lim.mul ((tendsto_const_nhds.div hSNR_lim hSNR0.ne').rpow_const
        (Or.inl (div_pos hγ hSNR0).ne'))
    exact ((continuousOn_meijerG_one_three hε ha (Finset.mem_Icc.mp hq).1).continuousAt
      (Ioi_mem_nhds (by positivity))).tendsto.comp harg_lim
  have hrew : ∀ᶠ r in 𝓝[>] (0 : ℝ), malagaPDFReal a ε r ζt U b s γ =
      ∑ q ∈ Finset.Icc 1 b,
        ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
            (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [malagaPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hε, hr, hζ, hU, hb, hs,
      hγ⟩ h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [show (1 / γ) * malagaCoeffZ1 a ε r ζt b s *
        (malagaCoeffH a r ζt b q *
          Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
            (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
              ((1 : ℝ) / (s : ℝ)))) =
        (1 / γ) * (malagaCoeffZ1 a ε r ζt b s * malagaCoeffH a r ζt b q) *
          Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
            (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
              ((1 : ℝ) / (s : ℝ))) by ring,
      malagaCoeffZ1_mul_coeffH ha hr hζ hb hs_pos (Finset.mem_Icc.mp hq).1]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hsplit_sum : (fun r : ℝ ↦ ∑ q ∈ Finset.Icc 1 b,
        ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
            (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ)))) =
      fun r : ℝ ↦
        ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (b - 1) : ℝ) * (r * (b : ℝ)) ^ (b - b) * ζt ^ (b - 1) /
            (((b - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (b : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ))) +
        ∑ q ∈ (Finset.Icc 1 b).erase b,
          ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
            ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
              (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
          Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
            (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
              ((1 : ℝ) / (s : ℝ))) := by
    ext r
    exact (Finset.add_sum_erase _ _ (Finset.right_mem_Icc.mpr hb)).symm
  rw [hsplit_sum]
  have hb_term : Tendsto (fun r : ℝ ↦
      ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        ((Nat.choose (b - 1) (b - 1) : ℝ) * (r * (b : ℝ)) ^ (b - b) * ζt ^ (b - 1) /
          (((b - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
      Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (b : ℝ)]
        (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
          ((1 : ℝ) / (s : ℝ)))) (𝓝[>] 0)
      (𝓝 ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a * Real.Gamma b)) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (b : ℝ)]
          ((ε ^ 2 * a * (b : ℝ) / (ε ^ 2 + 1)) *
            (γ / malagaElectricalSNR a ε 0 ζt U b s) ^ ((1 : ℝ) / (s : ℝ))))) := by
    have hcoeff : Tendsto (fun r : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        ((Nat.choose (b - 1) (b - 1) : ℝ) * (r * (b : ℝ)) ^ (b - b) * ζt ^ (b - 1) /
          (((b - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) (𝓝[>] 0)
        (𝓝 (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a * Real.Gamma b))) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (b - 1) : ℝ) * (r * (b : ℝ)) ^ (b - b) * ζt ^ (b - 1) /
            (((b - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) 0 := by
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
        fun_prop (disch := positivity)
      have h0 : Tendsto (fun r : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (b - 1) : ℝ) * (r * (b : ℝ)) ^ (b - b) * ζt ^ (b - 1) /
            (((b - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) (𝓝[>] 0)
          (𝓝 ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
            ((Nat.choose (b - 1) (b - 1) : ℝ) * (0 * (b : ℝ)) ^ (b - b) * ζt ^ (b - 1) /
              (((b - 1).factorial : ℝ) * (0 * (b : ℝ) + ζt) ^ (b - 1))))) :=
        tendsto_nhdsWithin_of_tendsto_nhds hcont
      have hfac : ((b - 1).factorial : ℝ) = Real.Gamma b := by
        rw [← Real.Gamma_nat_eq_factorial,
          show (((b - 1 : ℕ) : ℝ) + 1) = (b : ℝ) by
            rw [Nat.cast_sub hb, Nat.cast_one, sub_add_cancel]]
      have h_eq_lim : (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (b - 1) : ℝ) * (0 * (b : ℝ)) ^ (b - b) * ζt ^ (b - 1) /
            (((b - 1).factorial : ℝ) * (0 * (b : ℝ) + ζt) ^ (b - 1))) =
          ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a * Real.Gamma b) := by
        simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul,
          zero_mul, zero_add, hfac]
        field_simp [(by positivity : ζt ^ (b - 1) ≠ 0), (by positivity : Real.Gamma b ≠ 0),
          (by positivity : Real.Gamma a ≠ 0), hγ.ne', hs_pos]
      rwa [h_eq_lim] at h0
    exact hcoeff.mul (hG_lim b (Finset.right_mem_Icc.mpr hb))
  have hother : Tendsto (fun r : ℝ ↦ ∑ q ∈ (Finset.Icc 1 b).erase b,
      ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
          (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
      Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
        (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
          ((1 : ℝ) / (s : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _q ∈ (Finset.Icc 1 b).erase b, 0 by simp]
    refine tendsto_finset_sum_aux _ fun q hq ↦ ?_
    have hq_mem := Finset.mem_of_mem_erase hq
    have hq_ne := (Finset.mem_erase.mp hq).1
    have hqb : q ≤ b := (Finset.mem_Icc.mp hq_mem).2
    have hpow_ne : b - q ≠ 0 := by omega
    have hcoeff0 : Tendsto (fun r : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
          (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
            (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) 0 := by
        fun_prop (disch := positivity)
      have h0 : Tendsto (fun r : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
            (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) (𝓝[>] 0)
          (𝓝 ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
            ((Nat.choose (b - 1) (q - 1) : ℝ) * (0 * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
              (((q - 1).factorial : ℝ) * (0 * (b : ℝ) + ζt) ^ (b - 1))))) :=
        tendsto_nhdsWithin_of_tendsto_nhds hcont
      simpa [zero_pow hpow_ne] using h0
    simpa using hcoeff0.mul (hG_lim q hq_mem)
  simpa using hb_term.add hother

/-- Gamma--Gamma limit ($\varrho = 1$, $\zeta_t = 1$, $r \to 0^+$) of the Málaga PDF. -/
theorem tendsto_malagaPDFReal_gammaGamma {a ε U γ : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hU : 0 < U) (hb : 1 ≤ b) (hs : s = 1 ∨ s = 2) (hγ : 0 < γ) :
    Tendsto (fun r : ℝ ↦ malagaPDFReal a ε r 1 U b s γ) (𝓝[>] 0)
      (𝓝 ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a * Real.Gamma b)) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (b : ℝ)]
          ((ε ^ 2 * a * (b : ℝ) / (ε ^ 2 + 1)) *
            (γ / malagaElectricalSNR a ε 0 1 U b s) ^ ((1 : ℝ) / (s : ℝ))))) :=
  tendsto_malagaPDFReal_gammaGamma_of_coherentPower_pos ha hε zero_lt_one hU hb hs hγ

/-- Vanishing-coherent-power ($K$-distribution) limit ($\zeta_t \to 0^+$ with $r > 0$ fixed) of
the Málaga PDF. -/
theorem tendsto_malagaPDFReal_kDistribution_of_coherentPower_zero {a ε r U γ : ℝ} {b s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hU : 0 < U) (hb : 1 ≤ b)
    (hs : s = 1 ∨ s = 2) (hγ : 0 < γ) :
    Tendsto (fun ζt : ℝ ↦ malagaPDFReal a ε r ζt U b s γ) (𝓝[>] 0)
      (𝓝 ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, 1]
          ((ε ^ 2 * a / (ε ^ 2 + 1)) *
            (γ / malagaElectricalSNR a ε r 0 U b s) ^ ((1 : ℝ) / (s : ℝ))))) := by
  have hs_pos : 1 ≤ s := by rcases hs with rfl | rfl <;> omega
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hSNR0 : 0 < malagaElectricalSNR a ε r 0 U b s := by
    rcases hs with rfl | rfl
    · simp [hU]
    · rw [malagaElectricalSNR_two]; positivity
  have hSNR_lim : Tendsto (fun ζt : ℝ ↦ malagaElectricalSNR a ε r ζt U b s) (𝓝[>] 0)
      (𝓝 (malagaElectricalSNR a ε r 0 U b s)) := by
    rcases hs with rfl | rfl
    · simp
    · simp only [malagaElectricalSNR_two]
      have hcont : ContinuousAt (fun ζt : ℝ ↦
          (a * ε ^ 2 * (ε ^ 2 + 1) ^ (-2 : ℝ) * (ε ^ 2 + 2) * (r + ζt)) /
            ((a + 1) * (2 * r * (r + 2 * ζt) + ζt ^ 2 * (1 + 1 / (b : ℝ)))) * U) 0 := by
        fun_prop (disch := positivity)
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont
  have hZ2_lim : Tendsto (fun ζt : ℝ ↦ malagaCoeffZ2 a ε r ζt b) (𝓝[>] 0)
      (𝓝 (ε ^ 2 * a / (ε ^ 2 + 1))) := by
    simp_rw [malagaCoeffZ2_def]
    have hcont : ContinuousAt (fun ζt : ℝ ↦
        (ε ^ 2 * a * (b : ℝ) * (r + ζt)) / ((ε ^ 2 + 1) * (r * (b : ℝ) + ζt))) 0 := by
      fun_prop (disch := positivity)
    have h0 : Tendsto (fun ζt : ℝ ↦
        (ε ^ 2 * a * (b : ℝ) * (r + ζt)) / ((ε ^ 2 + 1) * (r * (b : ℝ) + ζt))) (𝓝[>] 0)
        (𝓝 ((ε ^ 2 * a * (b : ℝ) * (r + 0)) / ((ε ^ 2 + 1) * (r * (b : ℝ) + 0)))) :=
      tendsto_nhdsWithin_of_tendsto_nhds hcont
    simp only [add_zero] at h0
    rwa [show ε ^ 2 * a * (b : ℝ) * r / ((ε ^ 2 + 1) * (r * (b : ℝ))) =
      ε ^ 2 * a / (ε ^ 2 + 1) by field_simp [hb_pos.ne', hr.ne']] at h0
  have hG_lim : ∀ q ∈ Finset.Icc 1 b,
      Tendsto (fun ζt : ℝ ↦ Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ)))) (𝓝[>] 0)
        (𝓝 (Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          ((ε ^ 2 * a / (ε ^ 2 + 1)) *
            (γ / malagaElectricalSNR a ε r 0 U b s) ^ ((1 : ℝ) / (s : ℝ))))) := by
    intro q hq
    have harg_lim : Tendsto (fun ζt : ℝ ↦ malagaCoeffZ2 a ε r ζt b *
        (γ / malagaElectricalSNR a ε r ζt U b s) ^ ((1 : ℝ) / (s : ℝ))) (𝓝[>] 0)
        (𝓝 ((ε ^ 2 * a / (ε ^ 2 + 1)) *
          (γ / malagaElectricalSNR a ε r 0 U b s) ^ ((1 : ℝ) / (s : ℝ)))) :=
      hZ2_lim.mul ((tendsto_const_nhds.div hSNR_lim hSNR0.ne').rpow_const
        (Or.inl (div_pos hγ hSNR0).ne'))
    exact ((continuousOn_meijerG_one_three hε ha (Finset.mem_Icc.mp hq).1).continuousAt
      (Ioi_mem_nhds (by positivity))).tendsto.comp harg_lim
  have hrew : ∀ᶠ ζt in 𝓝[>] (0 : ℝ), malagaPDFReal a ε r ζt U b s γ =
      ∑ q ∈ Finset.Icc 1 b,
        ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
            (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ))) := by
    filter_upwards [self_mem_nhdsWithin] with ζt (hζ : 0 < ζt)
    rw [malagaPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hε, hr, hζ, hU, hb, hs, hγ⟩ h),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [show (1 / γ) * malagaCoeffZ1 a ε r ζt b s *
        (malagaCoeffH a r ζt b q *
          Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
            (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
              ((1 : ℝ) / (s : ℝ)))) =
        (1 / γ) * (malagaCoeffZ1 a ε r ζt b s * malagaCoeffH a r ζt b q) *
          Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
            (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
              ((1 : ℝ) / (s : ℝ))) by ring,
      malagaCoeffZ1_mul_coeffH ha hr hζ hb hs_pos (Finset.mem_Icc.mp hq).1]
    ring
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have hsplit_sum : (fun ζt : ℝ ↦ ∑ q ∈ Finset.Icc 1 b,
        ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
            (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ)))) =
      fun ζt : ℝ ↦
        ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (1 - 1) : ℝ) * (r * (b : ℝ)) ^ (b - 1) * ζt ^ (1 - 1) /
            (((1 - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, ((1 : ℕ) : ℝ)]
          (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
            ((1 : ℝ) / (s : ℝ))) +
        ∑ q ∈ (Finset.Icc 1 b).erase 1,
          ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
            ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
              (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
          Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
            (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
              ((1 : ℝ) / (s : ℝ))) := by
    ext ζt
    exact (Finset.add_sum_erase _ _ (Finset.left_mem_Icc.mpr hb)).symm
  rw [hsplit_sum]
  have h1_term : Tendsto (fun ζt : ℝ ↦
      ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        ((Nat.choose (b - 1) (1 - 1) : ℝ) * (r * (b : ℝ)) ^ (b - 1) * ζt ^ (1 - 1) /
          (((1 - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
      Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, ((1 : ℕ) : ℝ)]
        (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
          ((1 : ℝ) / (s : ℝ)))) (𝓝[>] 0)
      (𝓝 ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, 1]
          ((ε ^ 2 * a / (ε ^ 2 + 1)) *
            (γ / malagaElectricalSNR a ε r 0 U b s) ^ ((1 : ℝ) / (s : ℝ))))) := by
    have hcoeff : Tendsto (fun ζt : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        ((Nat.choose (b - 1) (1 - 1) : ℝ) * (r * (b : ℝ)) ^ (b - 1) * ζt ^ (1 - 1) /
          (((1 - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) (𝓝[>] 0)
        (𝓝 (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a))) := by
      have hcont : ContinuousAt (fun ζt : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (1 - 1) : ℝ) * (r * (b : ℝ)) ^ (b - 1) * ζt ^ (1 - 1) /
            (((1 - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) 0 := by
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
          Nat.factorial_zero, one_mul]
        fun_prop (disch := positivity)
      have h0 : Tendsto (fun ζt : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (1 - 1) : ℝ) * (r * (b : ℝ)) ^ (b - 1) * ζt ^ (1 - 1) /
            (((1 - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) (𝓝[>] 0)
          (𝓝 ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
            ((Nat.choose (b - 1) (1 - 1) : ℝ) * (r * (b : ℝ)) ^ (b - 1) * 0 ^ (1 - 1) /
              (((1 - 1).factorial : ℝ) * (r * (b : ℝ) + 0) ^ (b - 1))))) :=
        tendsto_nhdsWithin_of_tendsto_nhds hcont
      simpa only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        Nat.factorial_zero, add_zero, one_mul,
        div_self (by positivity : (r * (b : ℝ)) ^ (b - 1) ≠ 0)] using h0
    simpa using hcoeff.mul (hG_lim 1 (Finset.left_mem_Icc.mpr hb))
  have hother : Tendsto (fun ζt : ℝ ↦ ∑ q ∈ (Finset.Icc 1 b).erase 1,
      ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
          (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) *
      Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, (q : ℝ)]
        (malagaCoeffZ2 a ε r ζt b * (γ / malagaElectricalSNR a ε r ζt U b s) ^
          ((1 : ℝ) / (s : ℝ)))) (𝓝[>] 0) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _q ∈ (Finset.Icc 1 b).erase 1, 0 by simp]
    refine tendsto_finset_sum_aux _ fun q hq ↦ ?_
    have hq_mem := Finset.mem_of_mem_erase hq
    have hq_ne := (Finset.mem_erase.mp hq).1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq_mem).1
    have hpow_ne : q - 1 ≠ 0 := by omega
    have hcoeff0 : Tendsto (fun ζt : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
          (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun ζt : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
            (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) 0 := by
        fun_prop (disch := positivity)
      have h0 : Tendsto (fun ζt : ℝ ↦ (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
          ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * ζt ^ (q - 1) /
            (((q - 1).factorial : ℝ) * (r * (b : ℝ) + ζt) ^ (b - 1)))) (𝓝[>] 0)
          (𝓝 ((ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
            ((Nat.choose (b - 1) (q - 1) : ℝ) * (r * (b : ℝ)) ^ (b - q) * 0 ^ (q - 1) /
              (((q - 1).factorial : ℝ) * (r * (b : ℝ) + 0) ^ (b - 1))))) :=
        tendsto_nhdsWithin_of_tendsto_nhds hcont
      simpa [zero_pow hpow_ne] using h0
    simpa using hcoeff0.mul (hG_lim q hq_mem)
  simpa using h1_term.add hother

/-- $K$-distribution specialization ($b = 1$) of the Málaga PDF. -/
theorem malagaPDFReal_kDistribution {a ε r ζt U γ : ℝ} {s : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) (hζ : 0 < ζt) (hU : 0 < U)
    (hs : s = 1 ∨ s = 2) (hγ : 0 < γ) :
    malagaPDFReal a ε r ζt U 1 s γ =
      (ε ^ 2 / ((s : ℝ) * γ * Real.Gamma a)) *
        Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, 1]
          ((ε ^ 2 * a / (ε ^ 2 + 1)) *
            (γ / malagaElectricalSNR a ε r ζt U 1 s) ^ ((1 : ℝ) / (s : ℝ))) := by
  have hs_pos : 1 ≤ s := by rcases hs with rfl | rfl <;> omega
  rw [malagaPDFReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha, hε, hr, hζ, hU, le_rfl, hs,
    hγ⟩ h),
    Finset.Icc_self, Finset.sum_singleton,
    show (1 / γ) * malagaCoeffZ1 a ε r ζt 1 s *
        (malagaCoeffH a r ζt 1 1 *
          Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, ((1 : ℕ) : ℝ)]
            (malagaCoeffZ2 a ε r ζt 1 * (γ / malagaElectricalSNR a ε r ζt U 1 s) ^
              ((1 : ℝ) / (s : ℝ)))) =
        (1 / γ) * (malagaCoeffZ1 a ε r ζt 1 s * malagaCoeffH a r ζt 1 1) *
          Real.meijerG 3 0 ![ε ^ 2 + 1] ![ε ^ 2, a, ((1 : ℕ) : ℝ)]
            (malagaCoeffZ2 a ε r ζt 1 * (γ / malagaElectricalSNR a ε r ζt U 1 s) ^
              ((1 : ℝ) / (s : ℝ))) by ring,
    malagaCoeffZ1_mul_coeffH ha hr hζ le_rfl hs_pos le_rfl]
  simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero, mul_one,
    Nat.factorial_zero, div_one]
  have hZ2 : malagaCoeffZ2 a ε r ζt 1 = ε ^ 2 * a / (ε ^ 2 + 1) := by
    rw [malagaCoeffZ2_def]; simp only [Nat.cast_one, mul_one]
    field_simp [(by positivity : ε ^ 2 + 1 ≠ 0), (by positivity : r + ζt ≠ 0)]
  rw [hZ2]
  ring

/-- Concrete non-vacuity witness showing strict positivity of the Málaga PDF and probability
measure normalization at `(a, ε, r, ζt, U, b, s, γ) = (2, 1, 1, 1, 1, 1, 1, 1)`. -/
theorem malagaPDFReal_witness_pos :
    0 < malagaPDFReal 2 1 1 1 1 1 1 1 ∧
      IsProbabilityMeasure (malagaMeasure 2 1 1 1 1 1 1) :=
  ⟨malagaPDFReal_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl (Or.inl rfl) (by norm_num),
    isProbabilityMeasure_malagaMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl (Or.inl rfl)⟩

end ProbabilityTheory
