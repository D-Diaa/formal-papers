module

public import PaperLib.Analysis.SpecialFunctions.Ferrers.CutHypergeometric
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.Ferrers.FerrersP
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Generalized Kummer Summation Theorems at `z = -1`

This module establishes the duplication-transformed classical Kummer summation theorem at `z = -1`
and the forward and backward integer-shift generalizations of Kummer's summation theorem due to
Rakha and Rathie:

1. **Duplication-form Kummer summation**
   (`PaperLib.Complex.regularizedGaussHGFunCut_neg_one_of_sub_eq_one_duplication`,
   `PaperLib.Complex.ordinaryHypergeometric_neg_one_of_sub_eq_one`): for all `a, b : ℂ`,
   $$\mathbf{F}_{\mathrm{cut}}(a, b; 1 + a - b; -1)
     = \frac{2^{-a}\sqrt{\pi}}{\Gamma\!\left(\frac{a + 1}{2}\right)
       \Gamma\!\left(1 + \frac{a}{2} - b\right)},$$
   remaining valid at even negative integers `a = -2m` where `Γ(1 + a / 2)` has a pole.
2. **Forward integer-shift Kummer summation (`c = 1 + a - b + i`, `i ∈ ℕ`)**
   (`PaperLib.Hypergeometric.rakhaRathieForwardSum`,
   `PaperLib.Complex.ascPochhammer_mul_regularizedGaussHGFunCut_neg_one_add_nat`,
   `PaperLib.Complex.regularizedGaussHGFunCut_neg_one_add_nat`,
   `PaperLib.Complex.ordinaryHypergeometric_neg_one_add_nat`,
   `PaperLib.Complex.ordinaryHypergeometric_neg_one_add_nat_gamma`):
   $${}_2F_1(a, b; 1 + a - b + i; -1)
     = \frac{2^{-a}\sqrt{\pi}\,\Gamma(b - i)\,\Gamma(1 + a - b + i)}
       {\Gamma(b)\,\Gamma\!\left(\frac{a}{2} - b + \frac{i}{2} + \frac{1}{2}\right)
        \Gamma\!\left(\frac{a}{2} - b + \frac{i}{2} + 1\right)}
       \sum_{r=0}^{i} (-1)^r \binom{i}{r}
       \frac{\Gamma\!\left(\frac{a}{2} - b + \frac{i}{2} + \frac{r}{2} + \frac{1}{2}\right)}
       {\Gamma\!\left(\frac{a}{2} - \frac{i}{2} + \frac{r}{2} + \frac{1}{2}\right)}.$$
3. **Backward integer-shift Kummer summation (`c = 1 + a - b - i`, `i ∈ ℕ`)**
   (`PaperLib.Hypergeometric.rakhaRathieBackwardSum`,
   `PaperLib.Complex.regularizedGaussHGFunCut_neg_one_sub_nat`,
   `PaperLib.Complex.ordinaryHypergeometric_neg_one_sub_nat`):
   $${}_2F_1(a, b; 1 + a - b - i; -1)
     = \frac{2^{-a}\sqrt{\pi}\,\Gamma(1 + a - b - i)}
       {\Gamma\!\left(\frac{a}{2} - b - \frac{i}{2} + \frac{1}{2}\right)
        \Gamma\!\left(\frac{a}{2} - b - \frac{i}{2} + 1\right)}
       \sum_{r=0}^{i} \binom{i}{r}
       \frac{\Gamma\!\left(\frac{a}{2} - b - \frac{i}{2} + \frac{r}{2} + \frac{1}{2}\right)}
       {\Gamma\!\left(\frac{a}{2} - \frac{i}{2} + \frac{r}{2} + \frac{1}{2}\right)}.$$

## Main declarations

* `PaperLib.Complex.regularizedGaussHGFunCut_neg_one_of_sub_eq_one_duplication`,
  `PaperLib.Complex.ordinaryHypergeometric_neg_natCast_eq_cut`,
  `PaperLib.Complex.ordinaryHypergeometric_neg_one_of_sub_eq_one`.
* `PaperLib.Hypergeometric.rakhaRathieForwardSum`,
  `PaperLib.Hypergeometric.rakhaRathieForwardSum_def`,
  `PaperLib.Hypergeometric.rakhaRathieForwardSum_zero`,
  `PaperLib.Hypergeometric.rakhaRathieForwardSum_eq_gamma_sum`,
  `PaperLib.Complex.ascPochhammer_mul_regularizedGaussHGFunCut_neg_one_add_nat`,
  `PaperLib.Complex.regularizedGaussHGFunCut_neg_one_add_nat`,
  `PaperLib.Complex.ordinaryHypergeometric_neg_one_add_nat`,
  `PaperLib.Complex.ordinaryHypergeometric_neg_one_add_nat_gamma`.
* `PaperLib.Hypergeometric.rakhaRathieBackwardSum`,
  `PaperLib.Hypergeometric.rakhaRathieBackwardSum_def`,
  `PaperLib.Hypergeometric.rakhaRathieBackwardSum_zero`,
  `PaperLib.Hypergeometric.rakhaRathieBackwardSum_eq_gamma_sum`,
  `PaperLib.Complex.regularizedGaussHGFunCut_neg_one_sub_nat`,
  `PaperLib.Complex.ordinaryHypergeometric_neg_one_sub_nat`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Nat Real Topology

namespace PaperLib

namespace Hypergeometric

open _root_.Complex (Gamma Gamma_add_one Gamma_ne_zero)

/-- Entire Pochhammer-regularized inner sum for the forward Rakha–Rathie generalization of
Kummer's summation theorem at lower parameter `c = 1 + a - b + i`. -/
@[expose] def rakhaRathieForwardSum (i : ℕ) (a b : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (i + 1),
    (i.choose r : ℂ) * (-1 : ℂ) ^ r *
      (if Even r then
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b + (i : ℂ) / 2 + 1 / 2) *
          (Gamma (a / 2 - b + (i : ℂ) / 2 + 1))⁻¹
      else
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b + (i : ℂ) / 2 + 1) *
          (Gamma (a / 2 - b + (i : ℂ) / 2 + 1 / 2))⁻¹) *
      (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹

/-- Definitional unfolding of `PaperLib.Hypergeometric.rakhaRathieForwardSum`. -/
theorem rakhaRathieForwardSum_def (i : ℕ) (a b : ℂ) :
    rakhaRathieForwardSum i a b =
      ∑ r ∈ Finset.range (i + 1),
        (i.choose r : ℂ) * (-1 : ℂ) ^ r *
          (if Even r then
            (ascPochhammer ℂ (r / 2)).eval (a / 2 - b + (i : ℂ) / 2 + 1 / 2) *
              (Gamma (a / 2 - b + (i : ℂ) / 2 + 1))⁻¹
          else
            (ascPochhammer ℂ (r / 2)).eval (a / 2 - b + (i : ℂ) / 2 + 1) *
              (Gamma (a / 2 - b + (i : ℂ) / 2 + 1 / 2))⁻¹) *
          (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹ := rfl

/-- Specialization of `PaperLib.Hypergeometric.rakhaRathieForwardSum` at `i = 0`. -/
theorem rakhaRathieForwardSum_zero (a b : ℂ) :
    rakhaRathieForwardSum 0 a b =
      (Gamma ((a + 1) / 2))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ := by
  simp only [rakhaRathieForwardSum_def, zero_add, Finset.sum_range_one, Nat.choose_self,
    Nat.cast_one, pow_zero, one_mul, Nat.zero_div, ascPochhammer_zero, Polynomial.eval_one,
    CharP.cast_eq_zero, zero_div, sub_zero, add_zero, Even.zero, ↓reduceIte]
  rw [show a / 2 - b + 1 = 1 + a / 2 - b by ring,
    show a / 2 + 1 / 2 = (a + 1) / 2 by ring, mul_comm]

/-- Entire Pochhammer-regularized inner sum for the backward Rakha–Rathie generalization of
Kummer's summation theorem at lower parameter `c = 1 + a - b - i`. -/
@[expose] def rakhaRathieBackwardSum (i : ℕ) (a b : ℂ) : ℂ :=
  ∑ r ∈ Finset.range (i + 1),
    (i.choose r : ℂ) *
      (if Even r then
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b - (i : ℂ) / 2 + 1 / 2) *
          (Gamma (a / 2 - b - (i : ℂ) / 2 + 1))⁻¹
      else
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b - (i : ℂ) / 2 + 1) *
          (Gamma (a / 2 - b - (i : ℂ) / 2 + 1 / 2))⁻¹) *
      (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹

/-- Definitional unfolding of `PaperLib.Hypergeometric.rakhaRathieBackwardSum`. -/
theorem rakhaRathieBackwardSum_def (i : ℕ) (a b : ℂ) :
    rakhaRathieBackwardSum i a b =
      ∑ r ∈ Finset.range (i + 1),
        (i.choose r : ℂ) *
          (if Even r then
            (ascPochhammer ℂ (r / 2)).eval (a / 2 - b - (i : ℂ) / 2 + 1 / 2) *
              (Gamma (a / 2 - b - (i : ℂ) / 2 + 1))⁻¹
          else
            (ascPochhammer ℂ (r / 2)).eval (a / 2 - b - (i : ℂ) / 2 + 1) *
              (Gamma (a / 2 - b - (i : ℂ) / 2 + 1 / 2))⁻¹) *
          (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹ := rfl

/-- Specialization of `PaperLib.Hypergeometric.rakhaRathieBackwardSum` at `i = 0`. -/
theorem rakhaRathieBackwardSum_zero (a b : ℂ) :
    rakhaRathieBackwardSum 0 a b =
      (Gamma ((a + 1) / 2))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ := by
  simp only [rakhaRathieBackwardSum_def, zero_add, Finset.sum_range_one, Nat.choose_self,
    Nat.cast_one, one_mul, Nat.zero_div, ascPochhammer_zero, Polynomial.eval_one,
    CharP.cast_eq_zero, zero_div, sub_zero, add_zero, Even.zero, ↓reduceIte]
  rw [show a / 2 - b + 1 = 1 + a / 2 - b by ring,
    show a / 2 + 1 / 2 = (a + 1) / 2 by ring, mul_comm]

private lemma complex_gamma_add_nat_eq_mul_ascPochhammer {w : ℂ} (k : ℕ)
    (hw : ∀ n : ℕ, w + (n : ℂ) ≠ 0) :
    Gamma (w + k) = Gamma w * (ascPochhammer ℂ k).eval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w + (k : ℂ) ≠ 0 := hw k
    have hadd : w + ((k + 1 : ℕ) : ℂ) = (w + k) + 1 := by push_cast; ring
    rw [hadd, Gamma_add_one (w + k) hwk, ih, ascPochhammer_succ_eval]; ring

private lemma even_odd_pochhammer_gamma_factor {z : ℂ}
    (hz0 : ∀ n : ℕ, z + (n : ℂ) ≠ 0) (hz1 : ∀ n : ℕ, z + 1 / 2 + (n : ℂ) ≠ 0) (r : ℕ) :
    (if Even r then
      (ascPochhammer ℂ (r / 2)).eval z * (Gamma (z + 1 / 2))⁻¹
    else
      (ascPochhammer ℂ (r / 2)).eval (z + 1 / 2) * (Gamma z)⁻¹) =
    (Gamma z * Gamma (z + 1 / 2))⁻¹ * Gamma (z + (r : ℂ) / 2) := by
  have hGz : Gamma z ≠ 0 := Gamma_ne_zero fun m hm ↦ hz0 m (by rw [hm]; ring)
  have hGz1 : Gamma (z + 1 / 2) ≠ 0 :=
    Gamma_ne_zero fun m hm ↦ hz1 m (by rw [hm]; ring)
  rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    have hk2 : (k + k) / 2 = k := by omega
    simp only [hev, ↓reduceIte, hk2]
    rw [show z + ((k + k : ℕ) : ℂ) / 2 = z + (k : ℂ) by push_cast; ring,
      complex_gamma_add_nat_eq_mul_ascPochhammer k hz0, mul_inv]
    field_simp [hGz, hGz1]
  · have hodd : ¬ Even (2 * k + 1) := by simp
    have hk2 : (2 * k + 1) / 2 = k := by omega
    simp only [hodd, ↓reduceIte, hk2]
    rw [show z + ((2 * k + 1 : ℕ) : ℂ) / 2 = (z + 1 / 2) + (k : ℂ) by push_cast; ring,
      complex_gamma_add_nat_eq_mul_ascPochhammer k hz1, mul_inv]
    have hGz1' : Gamma ((z * 2 + 1) / 2) ≠ 0 := by convert hGz1 using 2; ring
    field_simp [hGz, hGz1, hGz1']

/-- Gamma-quotient expansion of `PaperLib.Hypergeometric.rakhaRathieForwardSum` away from
half-integer poles of the denominator Gamma factors. -/
theorem rakhaRathieForwardSum_eq_gamma_sum (i : ℕ) {a b : ℂ}
    (hz0 : ∀ n : ℕ, a / 2 - b + (i : ℂ) / 2 + 1 / 2 + (n : ℂ) ≠ 0)
    (hz1 : ∀ n : ℕ, a / 2 - b + (i : ℂ) / 2 + 1 + (n : ℂ) ≠ 0) :
    rakhaRathieForwardSum i a b =
      (Gamma (a / 2 - b + (i : ℂ) / 2 + 1 / 2) *
        Gamma (a / 2 - b + (i : ℂ) / 2 + 1))⁻¹ *
        ∑ r ∈ Finset.range (i + 1),
          (i.choose r : ℂ) * (-1 : ℂ) ^ r *
            Gamma (a / 2 - b + (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) *
            (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹ := by
  rw [rakhaRathieForwardSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hz1' : ∀ n : ℕ, (a / 2 - b + (i : ℂ) / 2 + 1 / 2) + 1 / 2 + (n : ℂ) ≠ 0 := fun n ↦ by
    convert hz1 n using 1; ring
  have hfac := even_odd_pochhammer_gamma_factor hz0 hz1' r
  rw [show (a / 2 - b + (i : ℂ) / 2 + 1 / 2) + 1 / 2 = a / 2 - b + (i : ℂ) / 2 + 1 by ring,
    show (a / 2 - b + (i : ℂ) / 2 + 1 / 2) + (r : ℂ) / 2 =
      a / 2 - b + (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2 by ring] at hfac
  rw [hfac]; ring

/-- Gamma-quotient expansion of `PaperLib.Hypergeometric.rakhaRathieBackwardSum` away from
half-integer poles of the denominator Gamma factors. -/
theorem rakhaRathieBackwardSum_eq_gamma_sum (i : ℕ) {a b : ℂ}
    (hz0 : ∀ n : ℕ, a / 2 - b - (i : ℂ) / 2 + 1 / 2 + (n : ℂ) ≠ 0)
    (hz1 : ∀ n : ℕ, a / 2 - b - (i : ℂ) / 2 + 1 + (n : ℂ) ≠ 0) :
    rakhaRathieBackwardSum i a b =
      (Gamma (a / 2 - b - (i : ℂ) / 2 + 1 / 2) *
        Gamma (a / 2 - b - (i : ℂ) / 2 + 1))⁻¹ *
        ∑ r ∈ Finset.range (i + 1),
          (i.choose r : ℂ) *
            Gamma (a / 2 - b - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) *
            (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹ := by
  rw [rakhaRathieBackwardSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hz1' : ∀ n : ℕ, (a / 2 - b - (i : ℂ) / 2 + 1 / 2) + 1 / 2 + (n : ℂ) ≠ 0 := fun n ↦ by
    convert hz1 n using 1; ring
  have hfac := even_odd_pochhammer_gamma_factor hz0 hz1' r
  rw [show (a / 2 - b - (i : ℂ) / 2 + 1 / 2) + 1 / 2 = a / 2 - b - (i : ℂ) / 2 + 1 by ring,
    show (a / 2 - b - (i : ℂ) / 2 + 1 / 2) + (r : ℂ) / 2 =
      a / 2 - b - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2 by ring] at hfac
  rw [hfac]; ring

end Hypergeometric

namespace Complex

open _root_.Complex

/-! ### 1. Duplication-Form Classical Kummer Summation at `z = -1` -/

/-- **Duplication-form Kummer summation theorem** at `z = -1`: for all `a, b : ℂ`,
`regularizedGaussHGFunCut a b (1 + a - b) (-1) =`
`2 ^ (-a) * √π / (Γ((a + 1) / 2) * Γ(1 + a / 2 - b))`.
Unlike the `Γ(1 + a / 2) / Γ(1 + a)` form, this holds unconditionally at even negative integers
`a = -2m`. -/
theorem regularizedGaussHGFunCut_neg_one_of_sub_eq_one_duplication (a b : ℂ) :
    regularizedGaussHGFunCut a b (1 + a - b) (-1) =
      (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) *
        (Gamma ((a + 1) / 2))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ := by
  have hL : AnalyticOnNhd ℂ (fun z ↦ regularizedGaussHGFunCut z b (1 + z - b) (-1)) Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    exact differentiable_regularizedGaussHGFunCut_comp differentiable_id (differentiable_const b)
      (((differentiable_const (1 : ℂ)).add differentiable_id).sub (differentiable_const b))
      neg_one_mem_cutPlane
  have hR : AnalyticOnNhd ℂ
      (fun z ↦ (2 : ℂ) ^ (-z) * ofReal (Real.sqrt Real.pi) *
        (Gamma ((z + 1) / 2))⁻¹ * (Gamma (1 + z / 2 - b))⁻¹) Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    refine ((((differentiable_id (𝕜 := ℂ)).neg.const_cpow (Or.inl two_ne_zero)).mul
      (differentiable_const _)).mul
      (differentiable_one_div_Gamma.comp
        ((differentiable_id.add (differentiable_const 1)).div_const 2))).mul
      (differentiable_one_div_Gamma.comp
        (((differentiable_const (1 : ℂ)).add (differentiable_id.div_const 2)).sub
          (differentiable_const b)))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) ?_ (Set.mem_univ a)
  filter_upwards [hopen.mem_nhds (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})] with z hz
  have hkum := regularizedGaussHGFunCut_neg_one_of_sub_eq_one (a := z) (b := b) fun m hm ↦ by
    have hre := congrArg _root_.Complex.re hm
    simp only [add_re, one_re, div_ofNat_re, neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdup := Gamma_mul_Gamma_add_half ((z + 1) / 2)
  rw [show 2 * ((z + 1) / 2) = 1 + z by ring,
    show (z + 1) / 2 + 1 / 2 = 1 + z / 2 by ring,
    show 1 - (1 + z) = -z by ring] at hdup
  have hGa1 : Gamma (1 + z) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith)
  have hGhalf : Gamma ((z + 1) / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [div_ofNat_re, add_re, one_re]; linarith)
  rw [hkum]
  have hrel : Gamma (1 + z / 2) * (Gamma (1 + z))⁻¹ =
      (2 : ℂ) ^ (-z) * ofReal (Real.sqrt Real.pi) * (Gamma ((z + 1) / 2))⁻¹ := by
    field_simp [hGa1, hGhalf]
    rw [show (2 + z) / 2 = 1 + z / 2 by ring]
    linear_combination hdup
  rw [hrel]

/-- Bridge equating `ordinaryHypergeometric (-(m : ℂ)) b c z` to
`ordinaryHypergeometricCut (-(m : ℂ)) b c z` for all `z ∈ cutPlane` whenever `c ∉ -ℕ`. -/
theorem ordinaryHypergeometric_neg_natCast_eq_cut (m : ℕ) (b : ℂ) {c z : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ)) (hz : z ∈ cutPlane) :
    ordinaryHypergeometric (-(m : ℂ)) b c z = ordinaryHypergeometricCut (-(m : ℂ)) b c z := by
  let P : ℂ → ℂ := fun w ↦
    ∑ k ∈ Finset.range (m + 1), ordinaryHypergeometricCoefficient (-(m : ℂ)) b c k * w ^ k
  have hP_an : AnalyticOnNhd ℂ P cutPlane := by
    refine DifferentiableOn.analyticOnNhd (fun w _ ↦ ?_) isOpen_cutPlane
    exact (DifferentiableAt.fun_sum fun k _ ↦
      (differentiableAt_pow k).const_mul _).differentiableWithinAt
  have hP_eq : P z = ordinaryHypergeometricCut (-(m : ℂ)) b c z := by
    refine hP_an.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_ordinaryHypergeometricCut (-(m : ℂ)) b c)
      isConnected_cutPlane.isPreconnected (by simp : (0 : ℂ) ∈ cutPlane) ?_ hz
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [ordinaryHypergeometricCut_eq_ordinaryHypergeometric (-(m : ℂ)) b hc hw,
      _root_.Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
  rw [_root_.Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum]
  exact hP_eq

private lemma ordinaryHypergeometric_eq_cut_neg_one {a b c : ℂ}
    (hc : ∀ k : ℕ, c ≠ -(k : ℂ))
    (hconv : 0 < (c - a - b).re ∨ (∃ m : ℕ, a = -(m : ℂ)) ∨ (∃ m : ℕ, b = -(m : ℂ))) :
    ordinaryHypergeometric a b c (-1) = ordinaryHypergeometricCut a b c (-1) := by
  rcases hconv with hre | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsum := hasSum_ordinaryHypergeometricCut_of_unit_circle hc (w := -1)
      (by norm_num) (by norm_num) hre
    rw [ordinaryHypergeometric_eq_tsum]
    refine (hsum.congr_fun fun k ↦ ?_).tsum_eq
    simp [ordinaryHypergeometricSeries, ordinaryHypergeometricCoefficient]
  · exact ordinaryHypergeometric_neg_natCast_eq_cut m b hc neg_one_mem_cutPlane
  · have hsymm1 : ordinaryHypergeometric (𝕂 := ℂ) (𝔸 := ℂ) a (-(m : ℂ)) c (-1) =
        ordinaryHypergeometric (𝕂 := ℂ) (𝔸 := ℂ) (-(m : ℂ)) a c (-1) := by
      rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum]
      exact tsum_congr fun k ↦ by
        rw [← ordinaryHypergeometricSeries_apply_eq (𝕂 := ℂ) (𝔸 := ℂ),
          ordinaryHypergeometricSeries_symm,
          ordinaryHypergeometricSeries_apply_eq (𝕂 := ℂ) (𝔸 := ℂ)]
    rw [hsymm1, ordinaryHypergeometric_neg_natCast_eq_cut m a hc neg_one_mem_cutPlane,
      ordinaryHypergeometricCut_symm (-(m : ℂ)) a c neg_one_mem_cutPlane]

/-- **Ordinary hypergeometric Kummer summation theorem** at `z = -1`: whenever `1 + a - b ∉ -ℕ`
and either `0 < (1 - 2 * b).re`, `a = -(m : ℂ)`, or `b = -(m : ℂ)`,
`₂F₁(a, b; 1 + a - b; -1) = Γ(1 + a - b) * 2 ^ (-a) * √π / (Γ((a + 1) / 2) * Γ(1 + a / 2 - b))`. -/
theorem ordinaryHypergeometric_neg_one_of_sub_eq_one {a b : ℂ}
    (hc : ∀ k : ℕ, 1 + a - b ≠ -(k : ℂ))
    (hconv : 0 < (1 - 2 * b).re ∨ (∃ m : ℕ, a = -(m : ℂ)) ∨ (∃ m : ℕ, b = -(m : ℂ))) :
    ordinaryHypergeometric a b (1 + a - b) (-1) =
      Gamma (1 + a - b) * (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) *
        (Gamma ((a + 1) / 2))⁻¹ * (Gamma (1 + a / 2 - b))⁻¹ := by
  have hconv' : 0 < (1 + a - b - a - b).re ∨
      (∃ m : ℕ, a = -(m : ℂ)) ∨ (∃ m : ℕ, b = -(m : ℂ)) := by
    rcases hconv with hre | ha | hb
    · exact Or.inl (by convert hre using 2; ring)
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr hb)
  rw [ordinaryHypergeometric_eq_cut_neg_one hc hconv', ordinaryHypergeometricCut_def,
    regularizedGaussHGFunCut_neg_one_of_sub_eq_one_duplication]
  ring

/-! ### 2. Rakha–Rathie Forward Generalization (`c = 1 + a - b + i`) -/

private lemma hasDerivAt_one_sub_sqrt_div_one_add_sqrt_ks {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.sqrt x) / (1 + Real.sqrt x))
      (-(1 / (Real.sqrt u * (1 + Real.sqrt u) ^ 2))) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.sqrt x) (-(1 / (2 * Real.sqrt u))) u := by
    simpa using ((Real.hasDerivAt_sqrt hu.ne').const_sub 1)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt x) (1 / (2 * Real.sqrt u)) u := by
    simpa using ((Real.hasDerivAt_sqrt hu.ne').const_add 1)
  have hden : 1 + Real.sqrt u ≠ 0 := by positivity
  have hsq : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  refine (h1.div h2 hden).congr_deriv ?_
  field_simp [hden, hsq]
  ring

private lemma image_one_sub_sqrt_div_Ioo_ks :
    (fun u : ℝ ↦ (1 - Real.sqrt u) / (1 + Real.sqrt u)) '' Set.Ioo (0 : ℝ) 1 =
      Set.Ioo (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have hr0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
    have hr1 : Real.sqrt u < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hu1)
    have hden : 0 < 1 + Real.sqrt u := by linarith
    exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
  · rintro ⟨ht0, ht1⟩
    have hden : 0 < 1 + t := by linarith
    set r : ℝ := (1 - t) / (1 + t)
    have hr0 : 0 < r := div_pos (by linarith) hden
    have hr1 : r < 1 := (div_lt_one hden).mpr (by linarith)
    refine ⟨r ^ 2, ⟨sq_pos_of_pos hr0, by nlinarith⟩, ?_⟩
    rw [Real.sqrt_sq hr0.le]
    dsimp only [r]
    field_simp [hden.ne']
    ring

private lemma injOn_one_sub_sqrt_div_ks :
    Set.InjOn (fun u : ℝ ↦ (1 - Real.sqrt u) / (1 + Real.sqrt u)) (Set.Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ h
  have hd1 : 0 < 1 + Real.sqrt u₁ := by positivity
  have hd2 : 0 < 1 + Real.sqrt u₂ := by positivity
  rw [div_eq_div_iff hd1.ne' hd2.ne'] at h
  have hsq : Real.sqrt u₁ = Real.sqrt u₂ := by linarith
  have h1 : Real.sqrt u₁ ^ 2 = Real.sqrt u₂ ^ 2 := congrArg (· ^ 2) hsq
  rwa [Real.sq_sqrt hu₁.1.le, Real.sq_sqrt hu₂.1.le] at h1

private lemma ofReal_sqrt_cpow_ks {u : ℝ} (hu : 0 < u) (s : ℂ) :
    ((Real.sqrt u : ℝ) : ℂ) ^ s = (u : ℂ) ^ (s / 2) := by
  have hr_ne : ((Real.sqrt u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hu).ne'
  have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  rw [cpow_def_of_ne_zero hr_ne, cpow_def_of_ne_zero hu_ne,
    ← ofReal_log (Real.sqrt_nonneg u), Real.log_sqrt hu.le, ← ofReal_log hu.le, ofReal_div]
  congr 1; push_cast; ring

private lemma ofReal_inv_cpow_of_pos_ks {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (((x⁻¹ : ℝ) : ℂ)) ^ s = (x : ℂ) ^ (-s) := by
  rw [ofReal_inv, inv_cpow_eq_ite]
  simp [arg_ofReal_of_nonneg hx.le, Real.pi_ne_zero.symm, ← cpow_neg]

private lemma ofReal_mul_cpow_of_pos_ks {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    (((x * y : ℝ) : ℂ)) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ s := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (mul_pos hx hy).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'),
    ← ofReal_log (mul_pos hx hy).le, ← ofReal_log hx.le, ← ofReal_log hy.le,
    Real.log_mul hx.ne' hy.ne', ofReal_add, add_mul, exp_add]

private lemma integrableOn_beta_piece_ks {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (α - 1) * (1 - (u : ℂ)) ^ (β - 1))
      (Set.Ioo (0 : ℝ) 1) volume := by
  have h := betaIntegral_convergent hα hβ
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  exact h

private lemma setIntegral_beta_piece_ks {α β : ℂ} :
    (∫ u in Set.Ioo (0 : ℝ) 1, (u : ℂ) ^ (α - 1) * (1 - (u : ℂ)) ^ (β - 1)) =
      betaIntegral α β := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_finset_sum_ks {s : Finset ℕ} {f : ℕ → ℝ → ℂ} {A : Set ℝ}
    (hf : ∀ r ∈ s, IntegrableOn (f r) A volume) :
    IntegrableOn (fun u ↦ ∑ r ∈ s, f r u) A volume := by
  classical
  have h : ∀ t : Finset ℕ, (∀ r ∈ t, IntegrableOn (f r) A volume) →
      IntegrableOn (fun u ↦ ∑ r ∈ t, f r u) A volume := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro hft
      simp only [Finset.sum_insert ha]
      exact (hft a (Finset.mem_insert_self a t)).add
        (ih fun r hr ↦ hft r (Finset.mem_insert_of_mem hr))
  exact h s hf

private lemma setIntegral_finset_sum_ks {s : Finset ℕ} {f : ℕ → ℝ → ℂ} {A : Set ℝ}
    (hf : ∀ r ∈ s, IntegrableOn (f r) A volume) :
    (∫ u in A, ∑ r ∈ s, f r u) = ∑ r ∈ s, ∫ u in A, f r u := by
  classical
  have h : ∀ t : Finset ℕ, (∀ r ∈ t, IntegrableOn (f r) A volume) →
      (∫ u in A, ∑ r ∈ t, f r u) = ∑ r ∈ t, ∫ u in A, f r u := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro hft
      simp only [Finset.sum_insert ha]
      rw [integral_add (hft a (Finset.mem_insert_self a t))
        (integrableOn_finset_sum_ks fun r hr ↦ hft r (Finset.mem_insert_of_mem hr)),
        ih fun r hr ↦ hft r (Finset.mem_insert_of_mem hr)]
  exact h s hf

private lemma duplication_inv_two_mul_ks (z : ℂ) :
    (Gamma (2 * z))⁻¹ =
      (Gamma z)⁻¹ * (Gamma (z + 1 / 2))⁻¹ * (2 : ℂ) ^ (1 - 2 * z) *
        ofReal (Real.sqrt Real.pi) := by
  have hdup := Gamma_mul_Gamma_add_half z
  have hpi_ne : (ofReal (Real.sqrt Real.pi) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2pow : (2 : ℂ) ^ (1 - 2 * z) ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _
  by_cases hG2 : Gamma (2 * z) = 0
  · rw [hG2] at hdup
    simp only [zero_mul] at hdup
    rcases mul_eq_zero.mp hdup with h1 | h2
    · rw [hG2, inv_zero, h1, inv_zero, zero_mul, zero_mul, zero_mul]
    · rw [hG2, inv_zero, h2, inv_zero, mul_zero, zero_mul, zero_mul]
  · have hprod_ne : Gamma z * Gamma (z + 1 / 2) ≠ 0 := by
      intro h0; rw [h0] at hdup
      have hright :
          Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * ofReal (Real.sqrt Real.pi) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hG2 h2pow) hpi_ne
      exact hright hdup.symm
    have hGz_ne : Gamma z ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hGz2_ne : Gamma (z + 1 / 2) ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hdup' : Gamma z * Gamma (z + 1 / 2) =
        Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * ofReal (Real.sqrt Real.pi) := by
      simpa [show (2 * z + 1) / 2 = z + 1 / 2 by ring] using hdup
    have hmul : Gamma (2 * z) * ((Gamma z)⁻¹ * (Gamma (z + 1 / 2))⁻¹ *
        (2 : ℂ) ^ (1 - 2 * z) * ofReal (Real.sqrt Real.pi)) = 1 := by
      calc
        Gamma (2 * z) * ((Gamma z)⁻¹ * (Gamma (z + 1 / 2))⁻¹ *
            (2 : ℂ) ^ (1 - 2 * z) * ofReal (Real.sqrt Real.pi))
          = (Gamma (2 * z) * (2 : ℂ) ^ (1 - 2 * z) * ofReal (Real.sqrt Real.pi)) *
              (Gamma z)⁻¹ * (Gamma (z + 1 / 2))⁻¹ := by ring
        _ = (Gamma z * Gamma (z + 1 / 2)) * (Gamma z)⁻¹ * (Gamma (z + 1 / 2))⁻¹ := by rw [← hdup']
        _ = (Gamma z * (Gamma z)⁻¹) * (Gamma (z + 1 / 2) * (Gamma (z + 1 / 2))⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hGz_ne, mul_inv_cancel₀ hGz2_ne, mul_one]
    exact inv_eq_of_mul_eq_one_right hmul

private lemma differentiable_ascPochhammer_eval (k : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ (ascPochhammer ℂ k).eval z) := by
  induction k with
  | zero => simp [differentiable_const]
  | succ k ih =>
    simp_rw [ascPochhammer_succ_eval]
    exact ih.mul (differentiable_id.add (differentiable_const _))

private lemma regularizedGaussHGFunCut_neg_one_add_nat_of_re_pos (i : ℕ) {a b : ℂ}
    (hb : (i : ℝ) < b.re) (hcb : 0 < (1 + a - 2 * b + (i : ℂ)).re) :
    (ascPochhammer ℂ i).eval (1 - b) * regularizedGaussHGFunCut a b (1 + a - b + i) (-1) =
      (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) * (-1 : ℂ) ^ i *
        Hypergeometric.rakhaRathieForwardSum i a b := by
  have hb_pos : 0 < b.re := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hbi_pos : 0 < (b - (i : ℂ)).re := by simp only [sub_re, natCast_re]; linarith
  have hcb' : 0 < (1 + a - b + (i : ℂ) - b).re := by convert hcb using 2; ring
  rw [regularizedGaussHGFunCut_eq_betaIntegral a hb_pos hcb' neg_one_mem_cutPlane]
  have hsub :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (1 + a - b + (i : ℂ) - b - 1) *
          (1 - (t : ℂ) * (-1)) ^ (-a)) =
      (2 : ℂ) ^ (-2 * b + (i : ℂ)) *
        ∑ r ∈ Finset.range (i + 1),
          (i.choose r : ℂ) * (-1 : ℂ) ^ r *
            betaIntegral ((a + 1 + (i : ℂ) + (r : ℂ)) / 2 - b) (b - (i : ℂ)) := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := fun u : ℝ ↦ (1 - Real.sqrt u) / (1 + Real.sqrt u))
      (f' := fun u : ℝ ↦ -(1 / (Real.sqrt u * (1 + Real.sqrt u) ^ 2)))
      measurableSet_Ioo
      (fun u hu ↦ (hasDerivAt_one_sub_sqrt_div_one_add_sqrt_ks hu.1).hasDerivWithinAt)
      injOn_one_sub_sqrt_div_ks
      (fun t : ℝ ↦
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (1 + a - b + (i : ℂ) - b - 1) *
          (1 - (t : ℂ) * (-1)) ^ (-a))
    rw [image_one_sub_sqrt_div_Ioo_ks] at hchg
    rw [hchg]
    have hpw : EqOn
        (fun u : ℝ ↦
          |-(1 / (Real.sqrt u * (1 + Real.sqrt u) ^ 2))| •
            ((((1 - Real.sqrt u) / (1 + Real.sqrt u) : ℝ) : ℂ) ^ (b - 1) *
              (1 - (((1 - Real.sqrt u) / (1 + Real.sqrt u) : ℝ) : ℂ)) ^
                (1 + a - b + (i : ℂ) - b - 1) *
              (1 - (((1 - Real.sqrt u) / (1 + Real.sqrt u) : ℝ) : ℂ) * (-1)) ^ (-a)))
        (fun u : ℝ ↦
          ∑ r ∈ Finset.range (i + 1),
            ((2 : ℂ) ^ (-2 * b + (i : ℂ)) * ((i.choose r : ℂ) * (-1 : ℂ) ^ r)) *
              ((u : ℂ) ^ (((a + 1 + (i : ℂ) + (r : ℂ)) / 2 - b) - 1) *
                (1 - (u : ℂ)) ^ ((b - (i : ℂ)) - 1)))
        (Set.Ioo (0 : ℝ) 1) := by
      intro u hu
      dsimp only
      set r0 : ℝ := Real.sqrt u
      have hr0 : 0 < r0 := Real.sqrt_pos.mpr hu.1
      have hr1 : r0 < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hu.2)
      have hr_sq : r0 ^ 2 = u := Real.sq_sqrt hu.1.le
      have h1r_pos : 0 < 1 - r0 := by linarith
      have h1pr_pos : 0 < 1 + r0 := by linarith
      have habs : |-(1 / (r0 * (1 + r0) ^ 2))| =
          (u ^ (-(1 / 2 : ℝ))) * ((1 + r0) ^ (-2 : ℝ)) := by
        rw [abs_neg, abs_of_pos (by positivity), Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow,
          Real.rpow_neg h1pr_pos.le, Real.rpow_two, one_div, mul_inv]
      rw [real_smul, habs]
      have ht1 : (((1 - r0) / (1 + r0) : ℝ) : ℂ) ^ (b - 1) =
          ((1 - r0 : ℝ) : ℂ) ^ (b - 1) * ((1 + r0 : ℝ) : ℂ) ^ (1 - b) := by
        rw [div_eq_mul_inv, ofReal_mul_cpow_of_pos_ks h1r_pos (inv_pos.mpr h1pr_pos),
          ofReal_inv_cpow_of_pos_ks h1pr_pos]
        congr 2; ring
      have ht2 : (1 - (((1 - r0) / (1 + r0) : ℝ) : ℂ)) ^ (1 + a - b + (i : ℂ) - b - 1) =
          (2 : ℂ) ^ (a - 2 * b + (i : ℂ)) * (u : ℂ) ^ ((a - 2 * b + (i : ℂ)) / 2) *
            ((1 + r0 : ℝ) : ℂ) ^ (2 * b - (i : ℂ) - a) := by
        have h1 : 1 - (((1 - r0) / (1 + r0) : ℝ) : ℂ) =
            (((2 * r0) * (1 + r0)⁻¹ : ℝ) : ℂ) := by
          rw [← ofReal_one, ← ofReal_sub]; congr 1; field_simp [h1pr_pos.ne']; ring
        have hexp1 : 1 + a - b + (i : ℂ) - b - 1 = a - 2 * b + (i : ℂ) := by ring
        have hexp2 : -(a - 2 * b + (i : ℂ)) = 2 * b - (i : ℂ) - a := by ring
        rw [h1, hexp1, ofReal_mul_cpow_of_pos_ks (by positivity) (inv_pos.mpr h1pr_pos),
          ofReal_mul_cpow_of_pos_ks (by norm_num) hr0, ofReal_inv_cpow_of_pos_ks h1pr_pos,
          ofReal_sqrt_cpow_ks hu.1 (a - 2 * b + (i : ℂ)), hexp2]
        push_cast; rfl
      have ht3 : (1 - (((1 - r0) / (1 + r0) : ℝ) : ℂ) * (-1)) ^ (-a) =
          (2 : ℂ) ^ (-a) * ((1 + r0 : ℝ) : ℂ) ^ a := by
        have h1 : 1 - (((1 - r0) / (1 + r0) : ℝ) : ℂ) * (-1) =
            (((2 : ℝ) * (1 + r0)⁻¹ : ℝ) : ℂ) := by
          rw [mul_neg_one, sub_neg_eq_add, ← ofReal_one, ← ofReal_add]
          congr 1; field_simp [h1pr_pos.ne']; ring
        rw [h1, ofReal_mul_cpow_of_pos_ks (by norm_num) (inv_pos.mpr h1pr_pos),
          ofReal_inv_cpow_of_pos_ks h1pr_pos, neg_neg]
        push_cast; rfl
      have h1pr_prod :
          ((1 + r0 : ℝ) : ℂ) ^ (1 - b) * ((1 + r0 : ℝ) : ℂ) ^ (2 * b - (i : ℂ) - a) *
            ((1 + r0 : ℝ) : ℂ) ^ a * (((1 + r0) ^ (-2 : ℝ) : ℝ) : ℂ) =
          ((1 + r0 : ℝ) : ℂ) ^ (b - (i : ℂ) - 1) := by
        have hne : ((1 + r0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1pr_pos.ne'
        rw [ofReal_cpow h1pr_pos.le, ← cpow_add _ _ hne, ← cpow_add _ _ hne, ← cpow_add _ _ hne]
        congr 1; push_cast; ring
      have h1r_split :
          ((1 - r0 : ℝ) : ℂ) ^ (b - 1) =
            ((1 - r0 : ℝ) : ℂ) ^ (b - (i : ℂ) - 1) * ((1 - r0 : ℝ) : ℂ) ^ (i : ℕ) := by
        have hne : ((1 - r0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1r_pos.ne'
        rw [← cpow_natCast, ← cpow_add _ _ hne]; congr 1; ring
      have h1u_prod :
          ((1 - r0 : ℝ) : ℂ) ^ (b - (i : ℂ) - 1) * ((1 + r0 : ℝ) : ℂ) ^ (b - (i : ℂ) - 1) =
            (1 - (u : ℂ)) ^ (b - (i : ℂ) - 1) := by
        rw [← mul_cpow_ofReal_nonneg h1r_pos.le h1pr_pos.le, ← ofReal_mul,
          show (1 - r0) * (1 + r0) = 1 - u by linear_combination -hr_sq, ofReal_sub, ofReal_one]
      have hbin :
          ((1 - r0 : ℝ) : ℂ) ^ (i : ℕ) =
            ∑ r ∈ Finset.range (i + 1),
              (i.choose r : ℂ) * (-1 : ℂ) ^ r * (u : ℂ) ^ ((r : ℂ) / 2) := by
        have h1 : ((1 - r0 : ℝ) : ℂ) = (-(r0 : ℂ)) + 1 := by push_cast; ring
        rw [h1, add_pow]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hr_pow : (-(r0 : ℂ)) ^ r = (-1 : ℂ) ^ r * (u : ℂ) ^ ((r : ℂ) / 2) := by
          rw [neg_eq_neg_one_mul, mul_pow, ← cpow_natCast (r0 : ℂ) r,
            ofReal_sqrt_cpow_ks hu.1 (r : ℂ)]
        rw [one_pow, mul_one, hr_pow]; ring
      have h2_prod : (2 : ℂ) ^ (a - 2 * b + (i : ℂ)) * (2 : ℂ) ^ (-a) =
          (2 : ℂ) ^ (-2 * b + (i : ℂ)) := by
        rw [← cpow_add _ _ two_ne_zero]; congr 1; ring
      rw [ht1, ht2, ht3, ofReal_mul]
      calc
        ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((1 + r0) ^ (-2 : ℝ) : ℝ) *
            (((1 - r0 : ℝ) : ℂ) ^ (b - 1) * ((1 + r0 : ℝ) : ℂ) ^ (1 - b) *
              ((2 : ℂ) ^ (a - 2 * b + (i : ℂ)) * (u : ℂ) ^ ((a - 2 * b + (i : ℂ)) / 2) *
                ((1 + r0 : ℝ) : ℂ) ^ (2 * b - (i : ℂ) - a)) *
              ((2 : ℂ) ^ (-a) * ((1 + r0 : ℝ) : ℂ) ^ a))
          = ((2 : ℂ) ^ (a - 2 * b + (i : ℂ)) * (2 : ℂ) ^ (-a)) *
              (((1 - r0 : ℝ) : ℂ) ^ (b - (i : ℂ) - 1) * ((1 + r0 : ℝ) : ℂ) ^ (b - (i : ℂ) - 1)) *
              ((u : ℂ) ^ ((a - 2 * b + (i : ℂ)) / 2) *
                (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
              ((1 - r0 : ℝ) : ℂ) ^ (i : ℕ) := by
            calc _ = ((2 : ℂ) ^ (a - 2 * b + (i : ℂ)) * (2 : ℂ) ^ (-a)) *
                  (((1 - r0 : ℝ) : ℂ) ^ (b - 1) *
                    (((1 + r0 : ℝ) : ℂ) ^ (1 - b) * ((1 + r0 : ℝ) : ℂ) ^ (2 * b - (i : ℂ) - a) *
                      ((1 + r0 : ℝ) : ℂ) ^ a * (((1 + r0) ^ (-2 : ℝ) : ℝ) : ℂ))) *
                  ((u : ℂ) ^ ((a - 2 * b + (i : ℂ)) / 2) *
                    (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by ring
              _ = _ := by rw [h1pr_prod, h1r_split]; ring
        _ = (2 : ℂ) ^ (-2 * b + (i : ℂ)) * (1 - (u : ℂ)) ^ (b - (i : ℂ) - 1) *
              ((u : ℂ) ^ ((a - 2 * b + (i : ℂ)) / 2) *
                (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
              ∑ r ∈ Finset.range (i + 1),
                (i.choose r : ℂ) * (-1 : ℂ) ^ r * (u : ℂ) ^ ((r : ℂ) / 2) := by
            rw [h2_prod, h1u_prod, hbin]
        _ = ∑ r ∈ Finset.range (i + 1),
              ((2 : ℂ) ^ (-2 * b + (i : ℂ)) * ((i.choose r : ℂ) * (-1 : ℂ) ^ r)) *
                ((u : ℂ) ^ (((a + 1 + (i : ℂ) + (r : ℂ)) / 2 - b) - 1) *
                  (1 - (u : ℂ)) ^ ((b - (i : ℂ)) - 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hu_exp : (u : ℂ) ^ ((a - 2 * b + (i : ℂ)) / 2) *
                (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (u : ℂ) ^ ((r : ℂ) / 2) =
                (u : ℂ) ^ (((a + 1 + (i : ℂ) + (r : ℂ)) / 2 - b) - 1) := by
              have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
              rw [ofReal_cpow hu.1.le, ← cpow_add _ _ hu_ne, ← cpow_add _ _ hu_ne]
              congr 1; push_cast; ring
            calc
              (2 : ℂ) ^ (-2 * b + (i : ℂ)) * (1 - (u : ℂ)) ^ (b - (i : ℂ) - 1) *
                  ((u : ℂ) ^ ((a - 2 * b + (i : ℂ)) / 2) *
                    (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
                  ((i.choose r : ℂ) * (-1 : ℂ) ^ r * (u : ℂ) ^ ((r : ℂ) / 2))
                = ((2 : ℂ) ^ (-2 * b + (i : ℂ)) * ((i.choose r : ℂ) * (-1 : ℂ) ^ r)) *
                    (((u : ℂ) ^ ((a - 2 * b + (i : ℂ)) / 2) *
                      (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (u : ℂ) ^ ((r : ℂ) / 2)) *
                      (1 - (u : ℂ)) ^ ((b - (i : ℂ)) - 1)) := by ring
              _ = _ := by rw [hu_exp]
    rw [setIntegral_congr_fun measurableSet_Ioo hpw, setIntegral_finset_sum_ks]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, setIntegral_beta_piece_ks, mul_assoc]
    · intro r _
      have hα_pos : 0 < ((a + 1 + (i : ℂ) + (r : ℂ)) / 2 - b).re := by
        simp only [sub_re, div_ofNat_re, add_re, one_re, natCast_re]
        simp only [sub_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
          natCast_re] at hcb
        linarith [Nat.cast_nonneg (α := ℝ) r]
      exact (integrableOn_beta_piece_ks hα_pos hbi_pos).const_mul _
  rw [hsub, show 1 + a - b + (i : ℂ) - b = 1 + a - 2 * b + (i : ℂ) by ring]
  have hpoch : (ascPochhammer ℂ i).eval (1 - b) * (Gamma b)⁻¹ =
      (-1 : ℂ) ^ i * (Gamma (b - (i : ℂ)))⁻¹ := by
    have href := _root_.Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (R := ℂ) i (b - (i : ℂ))
    rw [show 1 - (b - (i : ℂ)) - (i : ℂ) = 1 - b by ring] at href
    have hGb : Gamma b ≠ 0 := Gamma_ne_zero_of_re_pos hb_pos
    have hgam := Hypergeometric.complex_gamma_add_nat_eq_mul_ascPochhammer (w := b - (i : ℂ)) i
      (fun n h0 ↦ by
        have hre := congrArg _root_.Complex.re h0
        simp only [add_re, natCast_re, zero_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [show b - (i : ℂ) + (i : ℂ) = b by ring] at hgam
    have hpoch_ne : (ascPochhammer ℂ i).eval (b - (i : ℂ)) ≠ 0 :=
      right_ne_zero_of_mul (hgam ▸ hGb)
    rw [href, hgam, mul_inv, mul_comm (Gamma (b - (i : ℂ)))⁻¹]
    calc
      (-1 : ℂ) ^ i * (ascPochhammer ℂ i).eval (b - (i : ℂ)) *
          (((ascPochhammer ℂ i).eval (b - (i : ℂ)))⁻¹ * (Gamma (b - (i : ℂ)))⁻¹)
        = (-1 : ℂ) ^ i * ((ascPochhammer ℂ i).eval (b - (i : ℂ)) *
            ((ascPochhammer ℂ i).eval (b - (i : ℂ)))⁻¹) * (Gamma (b - (i : ℂ)))⁻¹ := by ring
      _ = (-1 : ℂ) ^ i * (Gamma (b - (i : ℂ)))⁻¹ := by rw [mul_inv_cancel₀ hpoch_ne, mul_one]
  have hz_pos : 0 < (a / 2 - b + (i : ℂ) / 2 + 1 / 2).re := by
    simp only [sub_re, add_re, div_ofNat_re, natCast_re, one_re]
    simp only [sub_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      natCast_re] at hcb
    linarith
  have hdup := duplication_inv_two_mul_ks (a / 2 - b + (i : ℂ) / 2 + 1 / 2)
  rw [show 2 * (a / 2 - b + (i : ℂ) / 2 + 1 / 2) = 1 + a - 2 * b + (i : ℂ) by ring,
    show a / 2 - b + (i : ℂ) / 2 + 1 / 2 + 1 / 2 = a / 2 - b + (i : ℂ) / 2 + 1 by ring,
    show 1 - (1 + a - 2 * b + (i : ℂ)) = 2 * b - (i : ℂ) - a by ring] at hdup
  rw [Hypergeometric.rakhaRathieForwardSum_eq_gamma_sum i
    (fun n h0 ↦ by
      have hre := congrArg _root_.Complex.re h0
      simp only [add_re, sub_re, div_ofNat_re, natCast_re, one_re, zero_re] at hz_pos hre
      linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n h0 ↦ by
      have hre := congrArg _root_.Complex.re h0
      simp only [add_re, sub_re, div_ofNat_re, natCast_re, one_re, zero_re] at hz_pos hre
      linarith [Nat.cast_nonneg (α := ℝ) n])]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 2; ext r
  have hα_pos : 0 < ((a + 1 + (i : ℂ) + (r : ℂ)) / 2 - b).re := by
    simp only [sub_re, div_ofNat_re, add_re, one_re, natCast_re]
    simp only [sub_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      natCast_re] at hcb
    linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [betaIntegral_eq_Gamma_mul_div _ _ hα_pos hbi_pos,
    show (a + 1 + (i : ℂ) + (r : ℂ)) / 2 - b + (b - (i : ℂ)) =
      a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2 by ring,
    show (a + 1 + (i : ℂ) + (r : ℂ)) / 2 - b =
      a / 2 - b + (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2 by ring,
    div_eq_mul_inv]
  have h2_rel : (2 : ℂ) ^ (2 * b - (i : ℂ) - a) * (2 : ℂ) ^ (-2 * b + (i : ℂ)) =
      (2 : ℂ) ^ (-a) := by
    rw [← cpow_add _ _ two_ne_zero]; congr 1; ring
  calc
    (ascPochhammer ℂ i).eval (1 - b) *
        ((Gamma b * Gamma (1 + a - 2 * b + (i : ℂ)))⁻¹ *
          ((2 : ℂ) ^ (-2 * b + (i : ℂ)) *
            ((i.choose r : ℂ) * (-1 : ℂ) ^ r *
              (Gamma (a / 2 - b + (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) *
                Gamma (b - (i : ℂ)) *
                (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹))))
      = ((ascPochhammer ℂ i).eval (1 - b) * (Gamma b)⁻¹) * Gamma (b - (i : ℂ)) *
          (Gamma (1 + a - 2 * b + (i : ℂ)))⁻¹ * (2 : ℂ) ^ (-2 * b + (i : ℂ)) *
          ((i.choose r : ℂ) * (-1 : ℂ) ^ r *
            Gamma (a / 2 - b + (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) *
            (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹) := by
        rw [mul_inv]; ring
    _ = ((-1 : ℂ) ^ i * ((Gamma (b - (i : ℂ)))⁻¹ * Gamma (b - (i : ℂ)))) *
          ((Gamma (a / 2 - b + (i : ℂ) / 2 + 1 / 2))⁻¹ *
            (Gamma (a / 2 - b + (i : ℂ) / 2 + 1))⁻¹ *
            ((2 : ℂ) ^ (2 * b - (i : ℂ) - a) * (2 : ℂ) ^ (-2 * b + (i : ℂ))) *
            ofReal (Real.sqrt Real.pi)) *
          ((i.choose r : ℂ) * (-1 : ℂ) ^ r *
            Gamma (a / 2 - b + (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) *
            (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹) := by
        rw [hpoch, hdup]; ring
    _ = (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) * (-1 : ℂ) ^ i *
          ((Gamma (a / 2 - b + (i : ℂ) / 2 + 1 / 2) *
            Gamma (a / 2 - b + (i : ℂ) / 2 + 1))⁻¹ *
            ((i.choose r : ℂ) * (-1 : ℂ) ^ r *
              Gamma (a / 2 - b + (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) *
              (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹)) := by
        rw [inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos hbi_pos), mul_one, h2_rel, mul_inv]; ring

private lemma differentiable_rakhaRathieForwardSum_left (i : ℕ) (b : ℂ) :
    Differentiable ℂ (fun a : ℂ ↦ Hypergeometric.rakhaRathieForwardSum i a b) := by
  refine Differentiable.fun_sum fun r _ ↦ ?_
  have h1 : Differentiable ℂ (fun a : ℂ ↦
      if Even r then
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b + (i : ℂ) / 2 + 1 / 2) *
          (Gamma (a / 2 - b + (i : ℂ) / 2 + 1))⁻¹
      else
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b + (i : ℂ) / 2 + 1) *
          (Gamma (a / 2 - b + (i : ℂ) / 2 + 1 / 2))⁻¹) := by
    by_cases hr : Even r
    · simp only [hr, ↓reduceIte]
      exact ((differentiable_ascPochhammer_eval (r / 2)).comp
        (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const b).add_const
          ((i : ℂ) / 2)).add_const (1 / 2))).mul
        (differentiable_one_div_Gamma.comp
          (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const b).add_const
            ((i : ℂ) / 2)).add_const 1))
    · simp only [hr, ↓reduceIte]
      exact ((differentiable_ascPochhammer_eval (r / 2)).comp
        (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const b).add_const
          ((i : ℂ) / 2)).add_const 1)).mul
        (differentiable_one_div_Gamma.comp
          (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const b).add_const
            ((i : ℂ) / 2)).add_const (1 / 2)))
  exact ((differentiable_const _).mul h1).mul
    (differentiable_one_div_Gamma.comp
      (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const ((i : ℂ) / 2)).add_const
        ((r : ℂ) / 2)).add_const (1 / 2)))

private lemma differentiable_rakhaRathieForwardSum_right (i : ℕ) (a : ℂ) :
    Differentiable ℂ (fun b : ℂ ↦ Hypergeometric.rakhaRathieForwardSum i a b) := by
  refine Differentiable.fun_sum fun r _ ↦ ?_
  have h1 : Differentiable ℂ (fun b : ℂ ↦
      if Even r then
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b + (i : ℂ) / 2 + 1 / 2) *
          (Gamma (a / 2 - b + (i : ℂ) / 2 + 1))⁻¹
      else
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b + (i : ℂ) / 2 + 1) *
          (Gamma (a / 2 - b + (i : ℂ) / 2 + 1 / 2))⁻¹) := by
    by_cases hr : Even r
    · simp only [hr, ↓reduceIte]
      exact ((differentiable_ascPochhammer_eval (r / 2)).comp
        (((differentiable_id (𝕜 := ℂ)).const_sub (a / 2)).add_const
          ((i : ℂ) / 2) |>.add_const (1 / 2))).mul
        (differentiable_one_div_Gamma.comp
          (((differentiable_id (𝕜 := ℂ)).const_sub (a / 2)).add_const
            ((i : ℂ) / 2) |>.add_const 1))
    · simp only [hr, ↓reduceIte]
      exact ((differentiable_ascPochhammer_eval (r / 2)).comp
        (((differentiable_id (𝕜 := ℂ)).const_sub (a / 2)).add_const
          ((i : ℂ) / 2) |>.add_const 1)).mul
        (differentiable_one_div_Gamma.comp
          (((differentiable_id (𝕜 := ℂ)).const_sub (a / 2)).add_const
            ((i : ℂ) / 2) |>.add_const (1 / 2)))
  exact ((differentiable_const _).mul h1).mul (differentiable_const _)

/-- **Pole-free forward Rakha–Rathie Kummer identity** at `z = -1`: for all `i : ℕ` and all
`a, b : ℂ`,
`(1 - b)_i * regularizedGaussHGFunCut a b (1 + a - b + i) (-1) =`
`2 ^ (-a) * √π * (-1)^i * rakhaRathieForwardSum i a b`. -/
theorem ascPochhammer_mul_regularizedGaussHGFunCut_neg_one_add_nat (i : ℕ) (a b : ℂ) :
    (ascPochhammer ℂ i).eval (1 - b) * regularizedGaussHGFunCut a b (1 + a - b + i) (-1) =
      (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) * (-1 : ℂ) ^ i *
        Hypergeometric.rakhaRathieForwardSum i a b := by
  have h_for_b_large : ∀ b₀ : ℂ, (i : ℝ) < b₀.re → ∀ a₀ : ℂ,
      (ascPochhammer ℂ i).eval (1 - b₀) *
          regularizedGaussHGFunCut a₀ b₀ (1 + a₀ - b₀ + i) (-1) =
        (2 : ℂ) ^ (-a₀) * ofReal (Real.sqrt Real.pi) * (-1 : ℂ) ^ i *
          Hypergeometric.rakhaRathieForwardSum i a₀ b₀ := by
    intro b₀ hb₀ a₀
    have hL : AnalyticOnNhd ℂ
        (fun z ↦ (ascPochhammer ℂ i).eval (1 - b₀) *
          regularizedGaussHGFunCut z b₀ (1 + z - b₀ + i) (-1)) Set.univ := by
      rw [analyticOnNhd_univ_iff_differentiable]
      exact (differentiable_const _).mul
        (differentiable_regularizedGaussHGFunCut_comp differentiable_id (differentiable_const b₀)
          (((differentiable_id (𝕜 := ℂ)).const_add 1).sub_const b₀ |>.add_const (i : ℂ))
          neg_one_mem_cutPlane)
    have hR : AnalyticOnNhd ℂ
        (fun z ↦ (2 : ℂ) ^ (-z) * ofReal (Real.sqrt Real.pi) * (-1 : ℂ) ^ i *
          Hypergeometric.rakhaRathieForwardSum i z b₀) Set.univ := by
      rw [analyticOnNhd_univ_iff_differentiable]
      exact ((((differentiable_id (𝕜 := ℂ)).neg.const_cpow (Or.inl two_ne_zero)).mul
        (differentiable_const _)).mul (differentiable_const _)).mul
        (differentiable_rakhaRathieForwardSum_left i b₀)
    let z₀ : ℂ := ((2 * b₀.re + 1 : ℝ) : ℂ)
    have hopen : IsOpen {z : ℂ | 0 < (1 + z - 2 * b₀ + (i : ℂ)).re} :=
      isOpen_lt continuous_const
        (continuous_re.comp
          ((((differentiable_id (𝕜 := ℂ)).const_add 1).sub_const (2 * b₀)).add_const
            (i : ℂ)).continuous)
    refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
      (Set.mem_univ z₀) ?_ (Set.mem_univ a₀)
    filter_upwards [hopen.mem_nhds (by
      dsimp only [z₀]
      simp only [Set.mem_ofPred_eq, add_re, one_re, sub_re, mul_re, re_ofNat, im_ofNat, ofReal_re,
        zero_mul, sub_zero, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) i])] with z hz
    exact regularizedGaussHGFunCut_neg_one_add_nat_of_re_pos i hb₀ hz
  have hL : AnalyticOnNhd ℂ
      (fun w ↦ (ascPochhammer ℂ i).eval (1 - w) *
        regularizedGaussHGFunCut a w (1 + a - w + i) (-1)) Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    exact ((differentiable_ascPochhammer_eval i).comp
      ((differentiable_id (𝕜 := ℂ)).const_sub 1)).mul
      (differentiable_regularizedGaussHGFunCut_comp (differentiable_const a) differentiable_id
        (((differentiable_id (𝕜 := ℂ)).const_sub (1 + a)).add_const (i : ℂ))
        neg_one_mem_cutPlane)
  have hR : AnalyticOnNhd ℂ
      (fun w ↦ (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) * (-1 : ℂ) ^ i *
        Hypergeometric.rakhaRathieForwardSum i a w) Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    exact (differentiable_const _).mul (differentiable_rakhaRathieForwardSum_right i a)
  let w₀ : ℂ := (((i : ℝ) + 1 : ℝ) : ℂ)
  have hopen : IsOpen {w : ℂ | (i : ℝ) < w.re} := isOpen_lt continuous_const continuous_re
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
    (Set.mem_univ w₀) ?_ (Set.mem_univ b)
  filter_upwards [hopen.mem_nhds (by
    dsimp only [w₀]; simp only [Set.mem_ofPred_eq, ofReal_re]; linarith)] with w hw
  exact h_for_b_large w hw a

/-- **Regularized forward Rakha–Rathie Kummer summation theorem** at `z = -1`: whenever
`(1 - b)_i ≠ 0` (in particular for all `b = -m` with `m : ℕ`),
`regularizedGaussHGFunCut a b (1 + a - b + i) (-1) =`
`2 ^ (-a) * √π * (-1)^i * ((1 - b)_i)⁻¹ * rakhaRathieForwardSum i a b`. -/
theorem regularizedGaussHGFunCut_neg_one_add_nat (i : ℕ) (a : ℂ) {b : ℂ}
    (hb : (ascPochhammer ℂ i).eval (1 - b) ≠ 0) :
    regularizedGaussHGFunCut a b (1 + a - b + i) (-1) =
      (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) *
        ((-1 : ℂ) ^ i * ((ascPochhammer ℂ i).eval (1 - b))⁻¹) *
        Hypergeometric.rakhaRathieForwardSum i a b := by
  have h := ascPochhammer_mul_regularizedGaussHGFunCut_neg_one_add_nat i a b
  have h' : regularizedGaussHGFunCut a b (1 + a - b + i) (-1) *
      (ascPochhammer ℂ i).eval (1 - b) =
      (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) * (-1 : ℂ) ^ i *
        Hypergeometric.rakhaRathieForwardSum i a b := by
    linear_combination h
  rw [← mul_assoc, mul_right_comm _ _ (Hypergeometric.rakhaRathieForwardSum i a b),
    eq_mul_inv_iff_mul_eq₀ hb]
  linear_combination h'

/-- **Ordinary hypergeometric forward Rakha–Rathie Kummer summation theorem** at `z = -1` in
Pochhammer-regularized form (valid also when `b ∈ -ℕ`). -/
theorem ordinaryHypergeometric_neg_one_add_nat (i : ℕ) {a b : ℂ}
    (hc : ∀ k : ℕ, 1 + a - b + i ≠ -(k : ℂ))
    (hb : (ascPochhammer ℂ i).eval (1 - b) ≠ 0)
    (hconv : 0 < (1 - 2 * b + (i : ℂ)).re ∨
      (∃ m : ℕ, a = -(m : ℂ)) ∨ (∃ m : ℕ, b = -(m : ℂ))) :
    ordinaryHypergeometric a b (1 + a - b + i) (-1) =
      Gamma (1 + a - b + i) * (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) *
        ((-1 : ℂ) ^ i * ((ascPochhammer ℂ i).eval (1 - b))⁻¹) *
        Hypergeometric.rakhaRathieForwardSum i a b := by
  have hconv' : 0 < (1 + a - b + (i : ℂ) - a - b).re ∨
      (∃ m : ℕ, a = -(m : ℂ)) ∨ (∃ m : ℕ, b = -(m : ℂ)) := by
    rcases hconv with hre | ha | hb'
    · exact Or.inl (by convert hre using 2; ring)
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr hb')
  rw [ordinaryHypergeometric_eq_cut_neg_one hc hconv', ordinaryHypergeometricCut_def,
    regularizedGaussHGFunCut_neg_one_add_nat i a hb]
  ring

/-- **Literal Gamma-quotient forward Rakha–Rathie Kummer summation theorem** at `z = -1` (Rakha &
Rathie 2011, eq. (1.4)). -/
theorem ordinaryHypergeometric_neg_one_add_nat_gamma (i : ℕ) {a b : ℂ}
    (hc : ∀ k : ℕ, 1 + a - b + i ≠ -(k : ℂ))
    (hb : ∀ k : ℕ, b - (i : ℂ) + (k : ℂ) ≠ 0)
    (hz0 : ∀ n : ℕ, a / 2 - b + (i : ℂ) / 2 + 1 / 2 + (n : ℂ) ≠ 0)
    (hz1 : ∀ n : ℕ, a / 2 - b + (i : ℂ) / 2 + 1 + (n : ℂ) ≠ 0)
    (hconv : 0 < (1 - 2 * b + (i : ℂ)).re ∨
      (∃ m : ℕ, a = -(m : ℂ)) ∨ (∃ m : ℕ, b = -(m : ℂ))) :
    ordinaryHypergeometric a b (1 + a - b + i) (-1) =
      ((2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) * Gamma (b - i) *
          Gamma (1 + a - b + i)) /
        (Gamma b * Gamma (a / 2 - b + (i : ℂ) / 2 + 1 / 2) *
          Gamma (a / 2 - b + (i : ℂ) / 2 + 1)) *
        ∑ r ∈ Finset.range (i + 1),
          (i.choose r : ℂ) * (-1 : ℂ) ^ r *
            (Gamma (a / 2 - b + (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) /
              Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2)) := by
  have hpoch_eq : (ascPochhammer ℂ i).eval (1 - b) =
      (-1 : ℂ) ^ i * (Gamma b / Gamma (b - (i : ℂ))) := by
    have href := _root_.Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (R := ℂ) i (b - (i : ℂ))
    rw [show 1 - (b - (i : ℂ)) - (i : ℂ) = 1 - b by ring] at href
    have hGbi : Gamma (b - (i : ℂ)) ≠ 0 := Gamma_ne_zero fun m hm ↦ hb m (by rw [hm]; ring)
    have hgam := Hypergeometric.complex_gamma_add_nat_eq_mul_ascPochhammer (w := b - (i : ℂ)) i
      (fun n h0 ↦ hb n h0)
    rw [show b - (i : ℂ) + (i : ℂ) = b by ring] at hgam
    rw [href, hgam]
    field_simp [hGbi]
  have hb_ne : (ascPochhammer ℂ i).eval (1 - b) ≠ 0 := by
    rw [hpoch_eq]
    have hGb : Gamma b ≠ 0 := Gamma_ne_zero fun m hm ↦ by
      have := hb (m + i); rw [hm] at this; apply this; push_cast; ring
    have hGbi : Gamma (b - (i : ℂ)) ≠ 0 := Gamma_ne_zero fun m hm ↦ hb m (by rw [hm]; ring)
    exact mul_ne_zero (pow_ne_zero i (by norm_num)) (div_ne_zero hGb hGbi)
  rw [ordinaryHypergeometric_neg_one_add_nat i hc hb_ne hconv,
    Hypergeometric.rakhaRathieForwardSum_eq_gamma_sum i hz0 hz1, hpoch_eq]
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero fun m hm ↦ by
    have := hb (m + i); rw [hm] at this; apply this; push_cast; ring
  have hGbi : Gamma (b - (i : ℂ)) ≠ 0 := Gamma_ne_zero fun m hm ↦ hb m (by rw [hm]; ring)
  have hGz0 : Gamma (a / 2 - b + (i : ℂ) / 2 + 1 / 2) ≠ 0 :=
    Gamma_ne_zero fun m hm ↦ hz0 m (by rw [hm]; ring)
  have hGz1 : Gamma (a / 2 - b + (i : ℂ) / 2 + 1) ≠ 0 :=
    Gamma_ne_zero fun m hm ↦ hz1 m (by rw [hm]; ring)
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp [hGb, hGbi, hGz0, hGz1, pow_ne_zero i (by norm_num : (-1 : ℂ) ≠ 0)]

/-! ### 3. Rakha–Rathie Backward Generalization (`c = 1 + a - b - i`) -/

private lemma regularizedGaussHGFunCut_neg_one_sub_nat_of_re_pos (i : ℕ) {a b : ℂ}
    (hb : 0 < b.re) (hcb : 0 < (1 + a - 2 * b - (i : ℂ)).re) :
    regularizedGaussHGFunCut a b (1 + a - b - i) (-1) =
      (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) *
        Hypergeometric.rakhaRathieBackwardSum i a b := by
  have hcb' : 0 < (1 + a - b - (i : ℂ) - b).re := by convert hcb using 2; ring
  rw [regularizedGaussHGFunCut_eq_betaIntegral a hb hcb' neg_one_mem_cutPlane]
  have hsub :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (1 + a - b - (i : ℂ) - b - 1) *
          (1 - (t : ℂ) * (-1)) ^ (-a)) =
      (2 : ℂ) ^ (-2 * b - (i : ℂ)) *
        ∑ r ∈ Finset.range (i + 1),
          (i.choose r : ℂ) *
            betaIntegral ((a + 1 - (i : ℂ) + (r : ℂ)) / 2 - b) b := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (f := fun u : ℝ ↦ (1 - Real.sqrt u) / (1 + Real.sqrt u))
      (f' := fun u : ℝ ↦ -(1 / (Real.sqrt u * (1 + Real.sqrt u) ^ 2)))
      measurableSet_Ioo
      (fun u hu ↦ (hasDerivAt_one_sub_sqrt_div_one_add_sqrt_ks hu.1).hasDerivWithinAt)
      injOn_one_sub_sqrt_div_ks
      (fun t : ℝ ↦
        (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (1 + a - b - (i : ℂ) - b - 1) *
          (1 - (t : ℂ) * (-1)) ^ (-a))
    rw [image_one_sub_sqrt_div_Ioo_ks] at hchg
    rw [hchg]
    have hpw : EqOn
        (fun u : ℝ ↦
          |-(1 / (Real.sqrt u * (1 + Real.sqrt u) ^ 2))| •
            ((((1 - Real.sqrt u) / (1 + Real.sqrt u) : ℝ) : ℂ) ^ (b - 1) *
              (1 - (((1 - Real.sqrt u) / (1 + Real.sqrt u) : ℝ) : ℂ)) ^
                (1 + a - b - (i : ℂ) - b - 1) *
              (1 - (((1 - Real.sqrt u) / (1 + Real.sqrt u) : ℝ) : ℂ) * (-1)) ^ (-a)))
        (fun u : ℝ ↦
          ∑ r ∈ Finset.range (i + 1),
            ((2 : ℂ) ^ (-2 * b - (i : ℂ)) * (i.choose r : ℂ)) *
              ((u : ℂ) ^ (((a + 1 - (i : ℂ) + (r : ℂ)) / 2 - b) - 1) *
                (1 - (u : ℂ)) ^ (b - 1)))
        (Set.Ioo (0 : ℝ) 1) := by
      intro u hu
      dsimp only
      set r0 : ℝ := Real.sqrt u
      have hr0 : 0 < r0 := Real.sqrt_pos.mpr hu.1
      have hr1 : r0 < 1 := Real.sqrt_lt' zero_lt_one |>.mpr (by simpa using hu.2)
      have hr_sq : r0 ^ 2 = u := Real.sq_sqrt hu.1.le
      have h1r_pos : 0 < 1 - r0 := by linarith
      have h1pr_pos : 0 < 1 + r0 := by linarith
      have habs : |-(1 / (r0 * (1 + r0) ^ 2))| =
          (u ^ (-(1 / 2 : ℝ))) * ((1 + r0) ^ (-2 : ℝ)) := by
        rw [abs_neg, abs_of_pos (by positivity), Real.rpow_neg hu.1.le, ← Real.sqrt_eq_rpow,
          Real.rpow_neg h1pr_pos.le, Real.rpow_two, one_div, mul_inv]
      rw [real_smul, habs]
      have ht1 : (((1 - r0) / (1 + r0) : ℝ) : ℂ) ^ (b - 1) =
          ((1 - r0 : ℝ) : ℂ) ^ (b - 1) * ((1 + r0 : ℝ) : ℂ) ^ (1 - b) := by
        rw [div_eq_mul_inv, ofReal_mul_cpow_of_pos_ks h1r_pos (inv_pos.mpr h1pr_pos),
          ofReal_inv_cpow_of_pos_ks h1pr_pos]
        congr 2; ring
      have ht2 : (1 - (((1 - r0) / (1 + r0) : ℝ) : ℂ)) ^ (1 + a - b - (i : ℂ) - b - 1) =
          (2 : ℂ) ^ (a - 2 * b - (i : ℂ)) * (u : ℂ) ^ ((a - 2 * b - (i : ℂ)) / 2) *
            ((1 + r0 : ℝ) : ℂ) ^ (2 * b + (i : ℂ) - a) := by
        have h1 : 1 - (((1 - r0) / (1 + r0) : ℝ) : ℂ) =
            (((2 * r0) * (1 + r0)⁻¹ : ℝ) : ℂ) := by
          rw [← ofReal_one, ← ofReal_sub]; congr 1; field_simp [h1pr_pos.ne']; ring
        have hexp1 : 1 + a - b - (i : ℂ) - b - 1 = a - 2 * b - (i : ℂ) := by ring
        have hexp2 : -(a - 2 * b - (i : ℂ)) = 2 * b + (i : ℂ) - a := by ring
        rw [h1, hexp1, ofReal_mul_cpow_of_pos_ks (by positivity) (inv_pos.mpr h1pr_pos),
          ofReal_mul_cpow_of_pos_ks (by norm_num) hr0, ofReal_inv_cpow_of_pos_ks h1pr_pos,
          ofReal_sqrt_cpow_ks hu.1 (a - 2 * b - (i : ℂ)), hexp2]
        push_cast; rfl
      have ht3 : (1 - (((1 - r0) / (1 + r0) : ℝ) : ℂ) * (-1)) ^ (-a) =
          (2 : ℂ) ^ (-a) * ((1 + r0 : ℝ) : ℂ) ^ a := by
        have h1 : 1 - (((1 - r0) / (1 + r0) : ℝ) : ℂ) * (-1) =
            (((2 : ℝ) * (1 + r0)⁻¹ : ℝ) : ℂ) := by
          rw [mul_neg_one, sub_neg_eq_add, ← ofReal_one, ← ofReal_add]
          congr 1; field_simp [h1pr_pos.ne']; ring
        rw [h1, ofReal_mul_cpow_of_pos_ks (by norm_num) (inv_pos.mpr h1pr_pos),
          ofReal_inv_cpow_of_pos_ks h1pr_pos, neg_neg]
        push_cast; rfl
      have h1pr_prod :
          ((1 + r0 : ℝ) : ℂ) ^ (1 - b) * ((1 + r0 : ℝ) : ℂ) ^ (2 * b + (i : ℂ) - a) *
            ((1 + r0 : ℝ) : ℂ) ^ a * (((1 + r0) ^ (-2 : ℝ) : ℝ) : ℂ) =
          ((1 + r0 : ℝ) : ℂ) ^ (b - 1) * ((1 + r0 : ℝ) : ℂ) ^ (i : ℕ) := by
        have hne : ((1 + r0 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1pr_pos.ne'
        rw [ofReal_cpow h1pr_pos.le, ← cpow_natCast, ← cpow_add _ _ hne, ← cpow_add _ _ hne,
          ← cpow_add _ _ hne, ← cpow_add _ _ hne]
        congr 1; push_cast; ring
      have h1u_prod :
          ((1 - r0 : ℝ) : ℂ) ^ (b - 1) * ((1 + r0 : ℝ) : ℂ) ^ (b - 1) =
            (1 - (u : ℂ)) ^ (b - 1) := by
        rw [← mul_cpow_ofReal_nonneg h1r_pos.le h1pr_pos.le, ← ofReal_mul,
          show (1 - r0) * (1 + r0) = 1 - u by linear_combination -hr_sq, ofReal_sub, ofReal_one]
      have hbin :
          ((1 + r0 : ℝ) : ℂ) ^ (i : ℕ) =
            ∑ r ∈ Finset.range (i + 1), (i.choose r : ℂ) * (u : ℂ) ^ ((r : ℂ) / 2) := by
        have h1 : ((1 + r0 : ℝ) : ℂ) = (r0 : ℂ) + 1 := by push_cast; ring
        rw [h1, add_pow]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [one_pow, mul_one, ← cpow_natCast (r0 : ℂ) r, ofReal_sqrt_cpow_ks hu.1 (r : ℂ)]; ring
      have h2_prod : (2 : ℂ) ^ (a - 2 * b - (i : ℂ)) * (2 : ℂ) ^ (-a) =
          (2 : ℂ) ^ (-2 * b - (i : ℂ)) := by
        rw [← cpow_add _ _ two_ne_zero]; congr 1; ring
      rw [ht1, ht2, ht3, ofReal_mul]
      calc
        ((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((1 + r0) ^ (-2 : ℝ) : ℝ) *
            (((1 - r0 : ℝ) : ℂ) ^ (b - 1) * ((1 + r0 : ℝ) : ℂ) ^ (1 - b) *
              ((2 : ℂ) ^ (a - 2 * b - (i : ℂ)) * (u : ℂ) ^ ((a - 2 * b - (i : ℂ)) / 2) *
                ((1 + r0 : ℝ) : ℂ) ^ (2 * b + (i : ℂ) - a)) *
              ((2 : ℂ) ^ (-a) * ((1 + r0 : ℝ) : ℂ) ^ a))
          = ((2 : ℂ) ^ (a - 2 * b - (i : ℂ)) * (2 : ℂ) ^ (-a)) *
              (((1 - r0 : ℝ) : ℂ) ^ (b - 1) * ((1 + r0 : ℝ) : ℂ) ^ (b - 1)) *
              ((u : ℂ) ^ ((a - 2 * b - (i : ℂ)) / 2) *
                (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
              ((1 + r0 : ℝ) : ℂ) ^ (i : ℕ) := by
            calc _ = ((2 : ℂ) ^ (a - 2 * b - (i : ℂ)) * (2 : ℂ) ^ (-a)) *
                  (((1 - r0 : ℝ) : ℂ) ^ (b - 1) *
                    (((1 + r0 : ℝ) : ℂ) ^ (1 - b) * ((1 + r0 : ℝ) : ℂ) ^ (2 * b + (i : ℂ) - a) *
                      ((1 + r0 : ℝ) : ℂ) ^ a * (((1 + r0) ^ (-2 : ℝ) : ℝ) : ℂ))) *
                  ((u : ℂ) ^ ((a - 2 * b - (i : ℂ)) / 2) *
                    (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by ring
              _ = _ := by rw [h1pr_prod]; ring
        _ = (2 : ℂ) ^ (-2 * b - (i : ℂ)) * (1 - (u : ℂ)) ^ (b - 1) *
              ((u : ℂ) ^ ((a - 2 * b - (i : ℂ)) / 2) *
                (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
              ∑ r ∈ Finset.range (i + 1), (i.choose r : ℂ) * (u : ℂ) ^ ((r : ℂ) / 2) := by
            rw [h2_prod, h1u_prod, hbin]
        _ = ∑ r ∈ Finset.range (i + 1),
              ((2 : ℂ) ^ (-2 * b - (i : ℂ)) * (i.choose r : ℂ)) *
                ((u : ℂ) ^ (((a + 1 - (i : ℂ) + (r : ℂ)) / 2 - b) - 1) *
                  (1 - (u : ℂ)) ^ (b - 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hu_exp : (u : ℂ) ^ ((a - 2 * b - (i : ℂ)) / 2) *
                (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (u : ℂ) ^ ((r : ℂ) / 2) =
                (u : ℂ) ^ (((a + 1 - (i : ℂ) + (r : ℂ)) / 2 - b) - 1) := by
              have hu_ne : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.1.ne'
              rw [ofReal_cpow hu.1.le, ← cpow_add _ _ hu_ne, ← cpow_add _ _ hu_ne]
              congr 1; push_cast; ring
            calc
              (2 : ℂ) ^ (-2 * b - (i : ℂ)) * (1 - (u : ℂ)) ^ (b - 1) *
                  ((u : ℂ) ^ ((a - 2 * b - (i : ℂ)) / 2) *
                    (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) *
                  ((i.choose r : ℂ) * (u : ℂ) ^ ((r : ℂ) / 2))
                = ((2 : ℂ) ^ (-2 * b - (i : ℂ)) * (i.choose r : ℂ)) *
                    (((u : ℂ) ^ ((a - 2 * b - (i : ℂ)) / 2) *
                      (((u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (u : ℂ) ^ ((r : ℂ) / 2)) *
                      (1 - (u : ℂ)) ^ (b - 1)) := by ring
              _ = _ := by rw [hu_exp]
    rw [setIntegral_congr_fun measurableSet_Ioo hpw, setIntegral_finset_sum_ks]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, setIntegral_beta_piece_ks, mul_assoc]
    · intro r _
      have hα_pos : 0 < ((a + 1 - (i : ℂ) + (r : ℂ)) / 2 - b).re := by
        simp only [sub_re, div_ofNat_re, add_re, one_re, natCast_re]
        simp only [sub_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
          natCast_re] at hcb
        linarith [Nat.cast_nonneg (α := ℝ) r]
      exact (integrableOn_beta_piece_ks hα_pos hb).const_mul _
  rw [hsub, show 1 + a - b - (i : ℂ) - b = 1 + a - 2 * b - (i : ℂ) by ring]
  have hz_pos : 0 < (a / 2 - b - (i : ℂ) / 2 + 1 / 2).re := by
    simp only [sub_re, add_re, div_ofNat_re, natCast_re, one_re]
    simp only [sub_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      natCast_re] at hcb
    linarith
  have hdup := duplication_inv_two_mul_ks (a / 2 - b - (i : ℂ) / 2 + 1 / 2)
  rw [show 2 * (a / 2 - b - (i : ℂ) / 2 + 1 / 2) = 1 + a - 2 * b - (i : ℂ) by ring,
    show a / 2 - b - (i : ℂ) / 2 + 1 / 2 + 1 / 2 = a / 2 - b - (i : ℂ) / 2 + 1 by ring,
    show 1 - (1 + a - 2 * b - (i : ℂ)) = 2 * b + (i : ℂ) - a by ring] at hdup
  rw [Hypergeometric.rakhaRathieBackwardSum_eq_gamma_sum i
    (fun n h0 ↦ by
      have hre := congrArg _root_.Complex.re h0
      simp only [add_re, sub_re, div_ofNat_re, natCast_re, one_re, zero_re] at hz_pos hre
      linarith [Nat.cast_nonneg (α := ℝ) n])
    (fun n h0 ↦ by
      have hre := congrArg _root_.Complex.re h0
      simp only [add_re, sub_re, div_ofNat_re, natCast_re, one_re, zero_re] at hz_pos hre
      linarith [Nat.cast_nonneg (α := ℝ) n])]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 2; ext r
  have hα_pos : 0 < ((a + 1 - (i : ℂ) + (r : ℂ)) / 2 - b).re := by
    simp only [sub_re, div_ofNat_re, add_re, one_re, natCast_re]
    simp only [sub_re, add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      natCast_re] at hcb
    linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [betaIntegral_eq_Gamma_mul_div _ _ hα_pos hb,
    show (a + 1 - (i : ℂ) + (r : ℂ)) / 2 - b + b =
      a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2 by ring,
    show (a + 1 - (i : ℂ) + (r : ℂ)) / 2 - b =
      a / 2 - b - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2 by ring,
    div_eq_mul_inv]
  have h2_rel : (2 : ℂ) ^ (2 * b + (i : ℂ) - a) * (2 : ℂ) ^ (-2 * b - (i : ℂ)) =
      (2 : ℂ) ^ (-a) := by
    rw [← cpow_add _ _ two_ne_zero]; congr 1; ring
  calc
    (Gamma b * Gamma (1 + a - 2 * b - (i : ℂ)))⁻¹ *
        ((2 : ℂ) ^ (-2 * b - (i : ℂ)) *
          ((i.choose r : ℂ) *
            (Gamma (a / 2 - b - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) * Gamma b *
              (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹)))
      = ((Gamma b)⁻¹ * Gamma b) * (Gamma (1 + a - 2 * b - (i : ℂ)))⁻¹ *
          (2 : ℂ) ^ (-2 * b - (i : ℂ)) *
          ((i.choose r : ℂ) * Gamma (a / 2 - b - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) *
            (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹) := by
        rw [mul_inv]; ring
    _ = ((Gamma (a / 2 - b - (i : ℂ) / 2 + 1 / 2))⁻¹ *
          (Gamma (a / 2 - b - (i : ℂ) / 2 + 1))⁻¹ *
          ((2 : ℂ) ^ (2 * b + (i : ℂ) - a) * (2 : ℂ) ^ (-2 * b - (i : ℂ))) *
          ofReal (Real.sqrt Real.pi)) *
          ((i.choose r : ℂ) * Gamma (a / 2 - b - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) *
            (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹) := by
        rw [inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos hb), one_mul, hdup]; ring
    _ = (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) *
          ((Gamma (a / 2 - b - (i : ℂ) / 2 + 1 / 2) *
            Gamma (a / 2 - b - (i : ℂ) / 2 + 1))⁻¹ *
            ((i.choose r : ℂ) * Gamma (a / 2 - b - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) *
              (Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2))⁻¹)) := by
        rw [h2_rel, mul_inv]; ring

private lemma differentiable_rakhaRathieBackwardSum_left (i : ℕ) (b : ℂ) :
    Differentiable ℂ (fun a : ℂ ↦ Hypergeometric.rakhaRathieBackwardSum i a b) := by
  refine Differentiable.fun_sum fun r _ ↦ ?_
  have h1 : Differentiable ℂ (fun a : ℂ ↦
      if Even r then
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b - (i : ℂ) / 2 + 1 / 2) *
          (Gamma (a / 2 - b - (i : ℂ) / 2 + 1))⁻¹
      else
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b - (i : ℂ) / 2 + 1) *
          (Gamma (a / 2 - b - (i : ℂ) / 2 + 1 / 2))⁻¹) := by
    by_cases hr : Even r
    · simp only [hr, ↓reduceIte]
      exact ((differentiable_ascPochhammer_eval (r / 2)).comp
        (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const b).sub_const
          ((i : ℂ) / 2)).add_const (1 / 2))).mul
        (differentiable_one_div_Gamma.comp
          (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const b).sub_const
            ((i : ℂ) / 2)).add_const 1))
    · simp only [hr, ↓reduceIte]
      exact ((differentiable_ascPochhammer_eval (r / 2)).comp
        (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const b).sub_const
          ((i : ℂ) / 2)).add_const 1)).mul
        (differentiable_one_div_Gamma.comp
          (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const b).sub_const
            ((i : ℂ) / 2)).add_const (1 / 2)))
  exact ((differentiable_const _).mul h1).mul
    (differentiable_one_div_Gamma.comp
      (((((differentiable_id (𝕜 := ℂ)).div_const 2).sub_const ((i : ℂ) / 2)).add_const
        ((r : ℂ) / 2)).add_const (1 / 2)))

private lemma differentiable_rakhaRathieBackwardSum_right (i : ℕ) (a : ℂ) :
    Differentiable ℂ (fun b : ℂ ↦ Hypergeometric.rakhaRathieBackwardSum i a b) := by
  refine Differentiable.fun_sum fun r _ ↦ ?_
  have h1 : Differentiable ℂ (fun b : ℂ ↦
      if Even r then
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b - (i : ℂ) / 2 + 1 / 2) *
          (Gamma (a / 2 - b - (i : ℂ) / 2 + 1))⁻¹
      else
        (ascPochhammer ℂ (r / 2)).eval (a / 2 - b - (i : ℂ) / 2 + 1) *
          (Gamma (a / 2 - b - (i : ℂ) / 2 + 1 / 2))⁻¹) := by
    by_cases hr : Even r
    · simp only [hr, ↓reduceIte]
      exact ((differentiable_ascPochhammer_eval (r / 2)).comp
        (((differentiable_id (𝕜 := ℂ)).const_sub (a / 2)).sub_const
          ((i : ℂ) / 2) |>.add_const (1 / 2))).mul
        (differentiable_one_div_Gamma.comp
          (((differentiable_id (𝕜 := ℂ)).const_sub (a / 2)).sub_const
            ((i : ℂ) / 2) |>.add_const 1))
    · simp only [hr, ↓reduceIte]
      exact ((differentiable_ascPochhammer_eval (r / 2)).comp
        (((differentiable_id (𝕜 := ℂ)).const_sub (a / 2)).sub_const
          ((i : ℂ) / 2) |>.add_const 1)).mul
        (differentiable_one_div_Gamma.comp
          (((differentiable_id (𝕜 := ℂ)).const_sub (a / 2)).sub_const
            ((i : ℂ) / 2) |>.add_const (1 / 2)))
  exact ((differentiable_const _).mul h1).mul (differentiable_const _)

/-- **Regularized backward Rakha–Rathie Kummer summation theorem** at `z = -1`: for all `i : ℕ`
and all `a, b : ℂ`,
`regularizedGaussHGFunCut a b (1 + a - b - i) (-1) =`
`2 ^ (-a) * √π * rakhaRathieBackwardSum i a b`. -/
theorem regularizedGaussHGFunCut_neg_one_sub_nat (i : ℕ) (a b : ℂ) :
    regularizedGaussHGFunCut a b (1 + a - b - i) (-1) =
      (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) *
        Hypergeometric.rakhaRathieBackwardSum i a b := by
  have h_for_b_pos : ∀ b₀ : ℂ, 0 < b₀.re → ∀ a₀ : ℂ,
      regularizedGaussHGFunCut a₀ b₀ (1 + a₀ - b₀ - i) (-1) =
        (2 : ℂ) ^ (-a₀) * ofReal (Real.sqrt Real.pi) *
          Hypergeometric.rakhaRathieBackwardSum i a₀ b₀ := by
    intro b₀ hb₀ a₀
    have hL : AnalyticOnNhd ℂ
        (fun z ↦ regularizedGaussHGFunCut z b₀ (1 + z - b₀ - i) (-1)) Set.univ := by
      rw [analyticOnNhd_univ_iff_differentiable]
      exact differentiable_regularizedGaussHGFunCut_comp differentiable_id (differentiable_const b₀)
        (((differentiable_id (𝕜 := ℂ)).const_add 1).sub_const b₀ |>.sub_const (i : ℂ))
        neg_one_mem_cutPlane
    have hR : AnalyticOnNhd ℂ
        (fun z ↦ (2 : ℂ) ^ (-z) * ofReal (Real.sqrt Real.pi) *
          Hypergeometric.rakhaRathieBackwardSum i z b₀) Set.univ := by
      rw [analyticOnNhd_univ_iff_differentiable]
      exact (((differentiable_id (𝕜 := ℂ)).neg.const_cpow (Or.inl two_ne_zero)).mul
        (differentiable_const _)).mul (differentiable_rakhaRathieBackwardSum_left i b₀)
    let z₀ : ℂ := ((2 * b₀.re + (i : ℝ) + 1 : ℝ) : ℂ)
    have hopen : IsOpen {z : ℂ | 0 < (1 + z - 2 * b₀ - (i : ℂ)).re} :=
      isOpen_lt continuous_const
        (continuous_re.comp
          ((((differentiable_id (𝕜 := ℂ)).const_add 1).sub_const (2 * b₀)).sub_const
            (i : ℂ)).continuous)
    refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
      (Set.mem_univ z₀) ?_ (Set.mem_univ a₀)
    filter_upwards [hopen.mem_nhds (by
      dsimp only [z₀]
      simp only [Set.mem_ofPred_eq, add_re, one_re, sub_re, mul_re, re_ofNat, im_ofNat, ofReal_re,
        zero_mul, sub_zero, natCast_re]
      linarith)] with z hz
    exact regularizedGaussHGFunCut_neg_one_sub_nat_of_re_pos i hb₀ hz
  have hL : AnalyticOnNhd ℂ
      (fun w ↦ regularizedGaussHGFunCut a w (1 + a - w - i) (-1)) Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    exact differentiable_regularizedGaussHGFunCut_comp (differentiable_const a) differentiable_id
      (((differentiable_id (𝕜 := ℂ)).const_sub (1 + a)).sub_const (i : ℂ))
      neg_one_mem_cutPlane
  have hR : AnalyticOnNhd ℂ
      (fun w ↦ (2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) *
        Hypergeometric.rakhaRathieBackwardSum i a w) Set.univ := by
    rw [analyticOnNhd_univ_iff_differentiable]
    exact (differentiable_const _).mul (differentiable_rakhaRathieBackwardSum_right i a)
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_univ
    (Set.mem_univ (1 : ℂ)) ?_ (Set.mem_univ b)
  filter_upwards [hopen.mem_nhds (by simp : (1 : ℂ) ∈ {w : ℂ | 0 < w.re})] with w hw
  exact h_for_b_pos w hw a

/-- **Ordinary hypergeometric backward Rakha–Rathie Kummer summation theorem** at `z = -1`
(Rakha & Rathie 2011, eq. (1.5), corrected numerator `Γ(1 + a - b - i)` and denominator signs). -/
theorem ordinaryHypergeometric_neg_one_sub_nat (i : ℕ) {a b : ℂ}
    (hc : ∀ k : ℕ, 1 + a - b - i ≠ -(k : ℂ))
    (hz0 : ∀ n : ℕ, a / 2 - b - (i : ℂ) / 2 + 1 / 2 + (n : ℂ) ≠ 0)
    (hz1 : ∀ n : ℕ, a / 2 - b - (i : ℂ) / 2 + 1 + (n : ℂ) ≠ 0)
    (hconv : 0 < (1 - 2 * b - (i : ℂ)).re ∨
      (∃ m : ℕ, a = -(m : ℂ)) ∨ (∃ m : ℕ, b = -(m : ℂ))) :
    ordinaryHypergeometric a b (1 + a - b - i) (-1) =
      ((2 : ℂ) ^ (-a) * ofReal (Real.sqrt Real.pi) * Gamma (1 + a - b - i)) /
        (Gamma (a / 2 - b - (i : ℂ) / 2 + 1 / 2) *
          Gamma (a / 2 - b - (i : ℂ) / 2 + 1)) *
        ∑ r ∈ Finset.range (i + 1),
          (i.choose r : ℂ) *
            (Gamma (a / 2 - b - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2) /
              Gamma (a / 2 - (i : ℂ) / 2 + (r : ℂ) / 2 + 1 / 2)) := by
  have hconv' : 0 < (1 + a - b - (i : ℂ) - a - b).re ∨
      (∃ m : ℕ, a = -(m : ℂ)) ∨ (∃ m : ℕ, b = -(m : ℂ)) := by
    rcases hconv with hre | ha | hb'
    · exact Or.inl (by convert hre using 2; ring)
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr hb')
  rw [ordinaryHypergeometric_eq_cut_neg_one hc hconv', ordinaryHypergeometricCut_def,
    regularizedGaussHGFunCut_neg_one_sub_nat i a b,
    Hypergeometric.rakhaRathieBackwardSum_eq_gamma_sum i hz0 hz1]
  simp only [div_eq_mul_inv, mul_inv, Finset.mul_sum]
  congr 2; ext r
  ring

end Complex

end PaperLib

end
