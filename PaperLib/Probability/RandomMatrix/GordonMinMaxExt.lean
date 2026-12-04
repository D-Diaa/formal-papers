module

public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Finite-Index Gordon Min–Max and Max–Min Comparison

Under standard Lean axioms, this module formalizes finite-index Gordon min–max and max–min
Gaussian comparison inequalities via the smooth softmin–log-sum-exp functional
`F_β(z) = -β⁻¹ log ∑_i (∑_j exp(β z_{i,j}))⁻¹`, trigonometric covariance interpolation,
multivariate Gaussian integration by parts, and a signed row-cluster Hessian decomposition
separating same-row and different-row variance increments.

## Main declarations

* `ProbabilityTheory.integral_inf'_sup'_le_of_gordon`:
  Gordon's min–max comparison inequality `𝔼[min_i max_j X_{i,j}] ≤ 𝔼[min_i max_j Y_{i,j}]`.
* `ProbabilityTheory.integral_sup'_inf'_le_of_gordon`:
  Dual max–min comparison inequality `𝔼[max_i min_j X_{i,j}] ≤ 𝔼[max_i min_j Y_{i,j}]`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Smooth min–max approximation and finite-index Gordon comparison -/

section GordonMinMax

private lemma continuous_sum_univ {α I : Type*} [TopologicalSpace α] [Fintype I]
    {f : I → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous fun x ↦ ∑ i : I, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

private def gordonRowLSE {I J : Type*} [Fintype J] (β : ℝ) (z : I × J → ℝ) (i : I) : ℝ :=
  Finset.univ.logSumExp fun j : J ↦ β * z (i, j)

private def gordonColWeight {I J : Type*} [Fintype J] (β : ℝ) (z : I × J → ℝ) (i : I)
    (j : J) : ℝ := Finset.univ.softmax (fun j' : J ↦ β * z (i, j')) j

private def gordonRowWeight {I J : Type*} [Fintype I] [Fintype J] (β : ℝ) (z : I × J → ℝ)
    (i : I) : ℝ := Finset.univ.softmax (fun i' : I ↦ -gordonRowLSE β z i') i

private def gordonWeight {I J : Type*} [Fintype I] [Fintype J] (β : ℝ) (z : I × J → ℝ)
    (p : I × J) : ℝ := gordonRowWeight β z p.1 * gordonColWeight β z p.1 p.2

private def gordonSmooth {I J : Type*} [Fintype I] [Fintype J] (β : ℝ) (z : I × J → ℝ) : ℝ :=
  Finset.univ.softmin β fun i : I ↦ β⁻¹ * gordonRowLSE β z i

private lemma gordonSmooth_eq {I J : Type*} [Fintype I] [Fintype J] {β : ℝ} (hβ : β ≠ 0)
    (z : I × J → ℝ) :
    gordonSmooth β z = -(Finset.univ.logSumExp fun i : I ↦ -gordonRowLSE β z i) / β := by
  simp only [gordonSmooth, Finset.softmin_def, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]

private lemma gordonColWeight_nonneg {I J : Type*} [Fintype J] (β : ℝ) (z : I × J → ℝ)
    (i : I) (j : J) : 0 ≤ gordonColWeight β z i j := Finset.softmax_nonneg _ _ _

private lemma gordonColWeight_le_one {I J : Type*} [Fintype J] (β : ℝ) (z : I × J → ℝ)
    (i : I) (j : J) : gordonColWeight β z i j ≤ 1 := Finset.softmax_le_one _ (Finset.mem_univ j)

private lemma sum_gordonColWeight {I J : Type*} [Fintype J] [Nonempty J] (β : ℝ)
    (z : I × J → ℝ) (i : I) : ∑ j : J, gordonColWeight β z i j = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

private lemma gordonRowWeight_nonneg {I J : Type*} [Fintype I] [Fintype J] (β : ℝ)
    (z : I × J → ℝ) (i : I) : 0 ≤ gordonRowWeight β z i := Finset.softmax_nonneg _ _ _

private lemma gordonRowWeight_le_one {I J : Type*} [Fintype I] [Fintype J] (β : ℝ)
    (z : I × J → ℝ) (i : I) : gordonRowWeight β z i ≤ 1 :=
  Finset.softmax_le_one _ (Finset.mem_univ i)

private lemma sum_gordonRowWeight {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (β : ℝ) (z : I × J → ℝ) : ∑ i : I, gordonRowWeight β z i = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

private lemma gordonWeight_nonneg {I J : Type*} [Fintype I] [Fintype J] (β : ℝ)
    (z : I × J → ℝ) (p : I × J) : 0 ≤ gordonWeight β z p :=
  mul_nonneg (gordonRowWeight_nonneg β z p.1) (gordonColWeight_nonneg β z p.1 p.2)

private lemma gordonWeight_le_one {I J : Type*} [Fintype I] [Fintype J] (β : ℝ)
    (z : I × J → ℝ) (p : I × J) : gordonWeight β z p ≤ 1 :=
  (mul_le_of_le_one_left (gordonColWeight_nonneg β z p.1 p.2)
    (gordonRowWeight_le_one β z p.1)).trans (gordonColWeight_le_one β z p.1 p.2)

private lemma inf'_sup'_sub_le_gordonSmooth {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] {β : ℝ} (hβ : 0 < β) (z : I × J → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z (i, j)) -
      Real.log (Fintype.card I) / β ≤ gordonSmooth β z := by
  let m : I → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z (i, j)
  have hm_le (i : I) : m i ≤ β⁻¹ * gordonRowLSE β z i := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : J ↦ z (i, j))
    have h1 : β * m i ≤ gordonRowLSE β z i := by
      change β * (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z (i, j)) ≤ _
      rw [hj₀]; exact Finset.le_logSumExp (fun j : J ↦ β * z (i, j)) (Finset.mem_univ j₀)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at h2
  have hinf : (Finset.univ.inf' Finset.univ_nonempty m) ≤
      Finset.univ.inf' Finset.univ_nonempty fun i : I ↦ β⁻¹ * gordonRowLSE β z i :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (Finset.inf'_le m (Finset.mem_univ i)).trans
      (hm_le i)
  have hsoft := Finset.inf'_sub_log_card_div_le_softmin (s := (Finset.univ : Finset I))
    Finset.univ_nonempty hβ (fun i ↦ β⁻¹ * gordonRowLSE β z i)
  rw [Finset.card_univ] at hsoft
  exact (sub_le_sub_right hinf _).trans hsoft

private lemma gordonSmooth_le_inf'_sup'_add {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] {β : ℝ} (hβ : 0 < β) (z : I × J → ℝ) :
    gordonSmooth β z ≤
      (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z (i, j)) +
      Real.log (Fintype.card J) / β := by
  let m : I → ℝ := fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z (i, j)
  have hle_m (i : I) : β⁻¹ * gordonRowLSE β z i ≤ m i + Real.log (Fintype.card J) / β := by
    have hlse := Finset.logSumExp_le_sup'_add_log_card (s := (Finset.univ : Finset J))
      Finset.univ_nonempty (fun j ↦ β * z (i, j))
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j : J ↦ β * z (i, j)) ≤ β * m i :=
      Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j' : J ↦ z (i, j')) (Finset.mem_univ j)) hβ.le
    have h1 : gordonRowLSE β z i ≤ β * m i + Real.log (Fintype.card J) := by
      simpa [gordonRowLSE, Finset.card_univ] using hlse.trans (add_le_add hsup le_rfl)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul] at h2
    simpa only [inv_mul_eq_div] using h2
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty m
  have hsoft := Finset.softmin_le_inf' (s := (Finset.univ : Finset I)) Finset.univ_nonempty hβ
    (fun i ↦ β⁻¹ * gordonRowLSE β z i)
  have hinf := Finset.inf'_le (fun i : I ↦ β⁻¹ * gordonRowLSE β z i) (Finset.mem_univ i₀)
  have hbound := hle_m i₀
  change _ ≤ (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
    Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z (i, j)) + Real.log (Fintype.card J) / β
  rw [← hi₀] at hbound; exact hsoft.trans (hinf.trans hbound)

private lemma abs_gordonSmooth_le {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] {β : ℝ} (hβ : 0 < β) (z : I × J → ℝ) :
    |gordonSmooth β z| ≤
      |Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z (i, j)| +
      (Real.log (Fintype.card I) + Real.log (Fintype.card J)) / β := by
  let M : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
    Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ z (i, j)
  have hI : 0 ≤ Real.log (Fintype.card I) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  have hJ : 0 ≤ Real.log (Fintype.card J) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))
  have h1 : Real.log (Fintype.card I) / β ≤
      (Real.log (Fintype.card I) + Real.log (Fintype.card J)) / β := by gcongr; linarith
  have h2 : Real.log (Fintype.card J) / β ≤
      (Real.log (Fintype.card I) + Real.log (Fintype.card J)) / β := by gcongr; linarith
  rw [abs_le]
  exact ⟨by linarith [inf'_sup'_sub_le_gordonSmooth hβ z, neg_abs_le M],
    by linarith [gordonSmooth_le_inf'_sup'_add hβ z, le_abs_self M]⟩

private lemma continuous_gordonRowLSE {α I J : Type*} [TopologicalSpace α] [Fintype J]
    [Nonempty J] (β : ℝ) {Z : α → I × J → ℝ} (hZ : Continuous Z) (i : I) :
    Continuous (fun x ↦ gordonRowLSE β (Z x) i) := by
  simp_rw [gordonRowLSE, Finset.logSumExp_def]
  exact Continuous.log (continuous_sum_univ fun j ↦ Real.continuous_exp.comp
    (continuous_const.mul ((continuous_apply (i, j)).comp hZ)))
    fun x ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'

private lemma continuous_gordonColWeight {α I J : Type*} [TopologicalSpace α] [Fintype J]
    [Nonempty J] (β : ℝ) {Z : α → I × J → ℝ} (hZ : Continuous Z) (i : I) (j : J) :
    Continuous (fun x ↦ gordonColWeight β (Z x) i j) := by
  simp_rw [gordonColWeight, Finset.softmax_apply]
  exact Continuous.div
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_apply (i, j)).comp hZ)))
    (continuous_sum_univ fun j' ↦ Real.continuous_exp.comp
      (continuous_const.mul ((continuous_apply (i, j')).comp hZ)))
    fun x ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'

private lemma continuous_gordonRowWeight {α I J : Type*} [TopologicalSpace α] [Fintype I]
    [Nonempty I] [Fintype J] [Nonempty J] (β : ℝ) {Z : α → I × J → ℝ} (hZ : Continuous Z)
    (i : I) : Continuous (fun x ↦ gordonRowWeight β (Z x) i) := by
  simp_rw [gordonRowWeight, Finset.softmax_apply]
  exact Continuous.div (Real.continuous_exp.comp (continuous_gordonRowLSE β hZ i).neg)
    (continuous_sum_univ fun i' ↦ Real.continuous_exp.comp (continuous_gordonRowLSE β hZ i').neg)
    fun x ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'

private lemma continuous_gordonWeight {α I J : Type*} [TopologicalSpace α] [Fintype I]
    [Nonempty I] [Fintype J] [Nonempty J] (β : ℝ) {Z : α → I × J → ℝ} (hZ : Continuous Z)
    (p : I × J) : Continuous (fun x ↦ gordonWeight β (Z x) p) :=
  (continuous_gordonRowWeight β hZ p.1).mul (continuous_gordonColWeight β hZ p.1 p.2)

private lemma continuous_gordonSmooth {α I J : Type*} [TopologicalSpace α] [Fintype I]
    [Nonempty I] [Fintype J] [Nonempty J] {β : ℝ} (hβ : β ≠ 0) {Z : α → I × J → ℝ}
    (hZ : Continuous Z) : Continuous (fun x ↦ gordonSmooth β (Z x)) := by
  simp_rw [gordonSmooth_eq hβ, Finset.logSumExp_def]
  exact (Continuous.neg (Continuous.log (continuous_sum_univ fun i ↦
    Real.continuous_exp.comp (continuous_gordonRowLSE β hZ i).neg)
    fun x ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne')).div_const β

private lemma hasDerivAt_gordonRowLSE {I J : Type*} [Fintype J] [Nonempty J] (β : ℝ)
    {f : I × J → ℝ → ℝ} {f' : I × J → ℝ} {t : ℝ} (hf : ∀ p, HasDerivAt (f p) (f' p) t)
    (i : I) :
    HasDerivAt (fun s ↦ gordonRowLSE β (fun q ↦ f q s) i)
      (β * ∑ j : J, gordonColWeight β (fun q ↦ f q t) i j * f' (i, j)) t := by
  change HasDerivAt (fun x ↦ Finset.univ.logSumExp fun σ : J ↦ β * f (i, σ) x) _ t
  have hcomp := ProbabilityTheory.hasDerivAt_logSumExp_comp
    (S := (Finset.univ : Finset J)) Finset.univ_nonempty fun j _ ↦ (hf (i, j)).const_mul β
  convert hcomp using 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [gordonColWeight]; ring

private lemma hasDerivAt_gordonSmooth {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] {β : ℝ} (hβ : β ≠ 0) {f : I × J → ℝ → ℝ} {f' : I × J → ℝ} {t : ℝ}
    (hf : ∀ p, HasDerivAt (f p) (f' p) t) :
    HasDerivAt (fun s ↦ gordonSmooth β fun q ↦ f q s)
      (∑ p : I × J, gordonWeight β (fun q ↦ f q t) p * f' p) t := by
  simp_rw [gordonSmooth_eq hβ]
  have hcomp := ProbabilityTheory.hasDerivAt_logSumExp_comp
    (S := (Finset.univ : Finset I)) Finset.univ_nonempty
    (f := fun i s ↦ -gordonRowLSE β (fun q ↦ f q s) i)
    fun i _ ↦ (hasDerivAt_gordonRowLSE β hf i).neg
  convert (hcomp.neg).div_const β using 1
  rw [Fintype.sum_prod_type]
  simp only [gordonWeight, gordonRowWeight, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [mul_assoc]; rw [← Finset.mul_sum]; field_simp [hβ]

private lemma hasDerivAt_gordonWeight {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] (β : ℝ) {f : I × J → ℝ → ℝ} {f' : I × J → ℝ} {t : ℝ}
    (hf : ∀ p, HasDerivAt (f p) (f' p) t) (i : I) (j : J) :
    HasDerivAt (fun s ↦ gordonWeight β (fun q ↦ f q s) (i, j))
      (β * gordonWeight β (fun q ↦ f q t) (i, j) *
        (f' (i, j) - 2 * (∑ j' : J, gordonColWeight β (fun q ↦ f q t) i j' * f' (i, j')) +
          ∑ p' : I × J, gordonWeight β (fun q ↦ f q t) p' * f' p')) t := by
  change HasDerivAt (fun s ↦ gordonRowWeight β (fun q ↦ f q s) i *
      gordonColWeight β (fun q ↦ f q s) i j) _ t
  let z : I × J → ℝ := fun q ↦ f q t
  let q : I → J → ℝ := gordonColWeight β z; let pRow : I → ℝ := gordonRowWeight β z
  let meanRow : I → ℝ := fun i' ↦ ∑ j' : J, q i' j' * f' (i', j')
  let meanAll : ℝ := ∑ p' : I × J, gordonWeight β z p' * f' p'
  have hmeanAll : ∑ i' : I, pRow i' * meanRow i' = meanAll := by
    dsimp only [meanAll, meanRow, pRow, q]; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by simp [gordonWeight, mul_assoc]
  have hq_der := ProbabilityTheory.hasDerivAt_softmax_comp (S := (Finset.univ : Finset J))
    (Finset.mem_univ j) fun j' _ ↦ (hf (i, j')).const_mul β
  have hp_der := ProbabilityTheory.hasDerivAt_softmax_comp (S := (Finset.univ : Finset I))
    (Finset.mem_univ i) fun i' _ ↦ (hasDerivAt_gordonRowLSE β hf i').neg
  have hneg_fn : (fun x : ℝ ↦ Finset.univ.softmax
      (fun ρ ↦ (-fun s ↦ gordonRowLSE β (fun q ↦ f q s) ρ) x) i) =
      fun x : ℝ ↦ Finset.univ.softmax (fun ρ ↦ -gordonRowLSE β (fun q ↦ f q x) ρ) i := rfl
  have hneg_der : (fun ρ ↦ (-fun s ↦ gordonRowLSE β (fun q ↦ f q s) ρ) t) =
      fun ρ ↦ -gordonRowLSE β (fun q ↦ f q t) ρ := rfl
  simp only [hneg_fn, hneg_der] at hp_der
  convert hp_der.mul hq_der using 1
  · exact rfl
  have hsum1 : ∑ j' : J, q i j' * (β * f' (i, j')) = β * meanRow i := by
    dsimp only [meanRow]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring
  have hsum2 : ∑ i' : I, pRow i' * -(β * meanRow i') = -(β * meanAll) := by
    rw [← hmeanAll, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i' _ ↦ by ring
  dsimp only [pRow, q, meanRow, meanAll, z, gordonWeight, gordonRowWeight, gordonColWeight] at hsum1
  dsimp only [pRow, q, meanRow, meanAll, z, gordonWeight, gordonRowWeight, gordonColWeight] at hsum2
  dsimp only [pRow, q, meanRow, meanAll, z, gordonWeight, gordonRowWeight, gordonColWeight]
  rw [hsum1, hsum2]; ring

private lemma sum_gordon_hessian_identity {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (p : I → ℝ) (q : I → J → ℝ) (hp : ∑ i : I, p i = 1) (hq : ∀ i : I, ∑ j : J, q i j = 1)
    (c : I × J → ℝ) :
    ∑ i : I, ∑ j : J, c (i, j) * (p i * q i j) *
        (c (i, j) - 2 * (∑ j' : J, q i j' * c (i, j')) +
          ∑ i' : I, ∑ j' : J, (p i' * q i' j') * c (i', j')) =
      (1 / 2) * ∑ i : I, p i * (2 - p i) * ∑ j : J, ∑ j' : J,
          q i j * q i j' * (c (i, j) - c (i, j')) ^ 2 -
        (1 / 2) * ∑ i : I, ∑ i' ∈ Finset.univ.erase i, p i * p i' * ∑ j : J, ∑ j' : J,
          q i j * q i' j' * (c (i, j) - c (i', j')) ^ 2 := by
  let m (i : I) : ℝ := ∑ j : J, q i j * c (i, j)
  let v (i : I) : ℝ := ∑ j : J, q i j * c (i, j) ^ 2
  let mbar : ℝ := ∑ i : I, p i * m i
  have hmbar : ∑ i' : I, ∑ j' : J, (p i' * q i' j') * c (i', j') = mbar :=
    Finset.sum_congr rfl fun i' _ ↦ by
      dsimp only [m]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring
  have hLHS : ∑ i : I, ∑ j : J, c (i, j) * (p i * q i j) * (c (i, j) - 2 * m i + mbar) =
      ∑ i : I, p i * v i - 2 * ∑ i : I, p i * m i ^ 2 + mbar ^ 2 := by
    have hrow (i : I) : ∑ j : J, c (i, j) * (p i * q i j) * (c (i, j) - 2 * m i + mbar) =
        p i * v i - 2 * (p i * m i ^ 2) + p i * m i * mbar := by
      have hexp (j : J) : c (i, j) * (p i * q i j) * (c (i, j) - 2 * m i + mbar) =
          p i * (q i j * c (i, j) ^ 2) - 2 * p i * m i * (q i j * c (i, j)) +
            p i * mbar * (q i j * c (i, j)) := by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change p i * v i - 2 * p i * m i * m i + p i * mbar * m i = _; ring
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    change ∑ i : I, p i * v i - 2 * ∑ i : I, p i * m i ^ 2 + mbar * mbar = _; ring
  have hpair (i i' : I) :
      ∑ j : J, ∑ j' : J, q i j * q i' j' * (c (i, j) - c (i', j')) ^ 2 =
        v i + v i' - 2 * m i * m i' := by
    have h1 : ∑ j : J, ∑ j' : J, q i j * q i' j' * c (i, j) ^ 2 = v i := by
      calc ∑ j : J, ∑ j' : J, q i j * q i' j' * c (i, j) ^ 2
          = ∑ j : J, ∑ j' : J, (q i j * c (i, j) ^ 2) * q i' j' :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = v i * ∑ j' : J, q i' j' :=
              (Finset.sum_mul_sum Finset.univ Finset.univ (fun j ↦ q i j * c (i, j) ^ 2)
                (fun j' ↦ q i' j')).symm
        _ = v i := by rw [hq i', mul_one]
    have h2 : ∑ j : J, ∑ j' : J, q i j * q i' j' * c (i', j') ^ 2 = v i' := by
      calc ∑ j : J, ∑ j' : J, q i j * q i' j' * c (i', j') ^ 2
          = ∑ j : J, ∑ j' : J, q i j * (q i' j' * c (i', j') ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ j : J, q i j) * v i' :=
              (Finset.sum_mul_sum Finset.univ Finset.univ (fun j ↦ q i j)
                (fun j' ↦ q i' j' * c (i', j') ^ 2)).symm
        _ = v i' := by rw [hq i, one_mul]
    have h3 : ∑ j : J, ∑ j' : J, q i j * q i' j' * (2 * c (i, j) * c (i', j')) =
        2 * m i * m i' := by
      calc ∑ j : J, ∑ j' : J, q i j * q i' j' * (2 * c (i, j) * c (i', j'))
          = 2 * ∑ j : J, ∑ j' : J, (q i j * c (i, j)) * (q i' j' * c (i', j')) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 2 * (m i * m i') := congrArg (2 * ·)
              (Finset.sum_mul_sum Finset.univ Finset.univ (fun j ↦ q i j * c (i, j))
                (fun j' ↦ q i' j' * c (i', j'))).symm
        _ = 2 * m i * m i' := by ring
    have hexp (j j' : J) : q i j * q i' j' * (c (i, j) - c (i', j')) ^ 2 =
        q i j * q i' j' * c (i, j) ^ 2 + q i j * q i' j' * c (i', j') ^ 2 -
          q i j * q i' j' * (2 * c (i, j) * c (i', j')) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]
  have hsame : (1 / 2) * ∑ i : I, p i * (2 - p i) * (v i + v i - 2 * m i * m i) =
      2 * ∑ i : I, p i * v i - 2 * ∑ i : I, p i * m i ^ 2 -
        ∑ i : I, p i ^ 2 * (v i - m i ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hoff_all : (1 / 2) * ∑ i : I, ∑ i' : I, p i * p i' * (v i + v i' - 2 * m i * m i') =
      ∑ i : I, p i * v i - mbar ^ 2 := by
    have h1 : ∑ i : I, ∑ i' : I, p i * p i' * v i = ∑ i : I, p i * v i := by
      calc ∑ i : I, ∑ i' : I, p i * p i' * v i
          = ∑ i : I, ∑ i' : I, (p i * v i) * p i' :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i : I, p i * v i) * ∑ i' : I, p i' :=
              (Finset.sum_mul_sum Finset.univ Finset.univ (fun i ↦ p i * v i) p).symm
        _ = ∑ i : I, p i * v i := by rw [hp, mul_one]
    have h2 : ∑ i : I, ∑ i' : I, p i * p i' * v i' = ∑ i' : I, p i' * v i' := by
      calc ∑ i : I, ∑ i' : I, p i * p i' * v i'
          = ∑ i : I, ∑ i' : I, p i * (p i' * v i') :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i : I, p i) * ∑ i' : I, p i' * v i' :=
              (Finset.sum_mul_sum Finset.univ Finset.univ p (fun i' ↦ p i' * v i')).symm
        _ = ∑ i' : I, p i' * v i' := by rw [hp, one_mul]
    have h3 : ∑ i : I, ∑ i' : I, p i * p i' * (2 * m i * m i') = 2 * mbar ^ 2 := by
      have hexp3 (i i' : I) :
          p i * p i' * (2 * m i * m i') = 2 * ((p i * m i) * (p i' * m i')) := by ring
      calc ∑ i : I, ∑ i' : I, p i * p i' * (2 * m i * m i')
          = ∑ i : I, ∑ i' : I, 2 * ((p i * m i) * (p i' * m i')) := by simp_rw [hexp3]
        _ = 2 * ∑ i : I, ∑ i' : I, (p i * m i) * (p i' * m i') := by simp_rw [← Finset.mul_sum]
        _ = 2 * (mbar * mbar) := congrArg (2 * ·)
              (Finset.sum_mul_sum Finset.univ Finset.univ (fun i ↦ p i * m i)
                (fun i' ↦ p i' * m i')).symm
        _ = 2 * mbar ^ 2 := by ring
    have hexp (i i' : I) : p i * p i' * (v i + v i' - 2 * m i * m i') =
        p i * p i' * v i + p i * p i' * v i' - p i * p i' * (2 * m i * m i') := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]; ring
  have hoff : (1 / 2) * ∑ i : I, ∑ i' ∈ Finset.univ.erase i, p i * p i' *
      (v i + v i' - 2 * m i * m i') =
      ∑ i : I, p i * v i - mbar ^ 2 - ∑ i : I, p i ^ 2 * (v i - m i ^ 2) := by
    have hsplit (i : I) : ∑ i' ∈ Finset.univ.erase i, p i * p i' * (v i + v i' - 2 * m i * m i') =
        (∑ i' : I, p i * p i' * (v i + v i' - 2 * m i * m i')) -
          p i * p i * (v i + v i - 2 * m i * m i) :=
      eq_sub_of_add_eq' (Finset.add_sum_erase (Finset.univ : Finset I)
        (fun i' ↦ p i * p i' * (v i + v i' - 2 * m i * m i')) (Finset.mem_univ i))
    calc (1 / 2) * ∑ i : I, ∑ i' ∈ Finset.univ.erase i, p i * p i' *
          (v i + v i' - 2 * m i * m i')
        = (1 / 2) * ∑ i : I, ((∑ i' : I, p i * p i' * (v i + v i' - 2 * m i * m i')) -
            p i * p i * (v i + v i - 2 * m i * m i)) :=
          congrArg ((1 / 2) * ·) (Finset.sum_congr rfl fun i _ ↦ hsplit i)
      _ = (1 / 2) * ∑ i : I, ∑ i' : I, p i * p i' * (v i + v i' - 2 * m i * m i') -
            (1 / 2) * ∑ i : I, p i * p i * (v i + v i - 2 * m i * m i) := by
          rw [Finset.sum_sub_distrib, mul_sub]
      _ = ∑ i : I, p i * v i - mbar ^ 2 - ∑ i : I, p i ^ 2 * (v i - m i ^ 2) := by
          rw [hoff_all]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmbar]; change (∑ i : I, ∑ j : J, c (i, j) * (p i * q i j) *
      (c (i, j) - 2 * m i + mbar)) = _; rw [hLHS]
  simp_rw [hpair]; rw [hsame, hoff]; ring

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma abs_gordonWeight_hessian_le {I J : Type*} [Fintype I] [Fintype J]
    (β : ℝ) (z : I × J → ℝ) (i : I) (j : J) (c : I × J → ℝ) :
    |gordonWeight β z (i, j) * (c (i, j) -
        2 * (∑ j' : J, gordonColWeight β z i j' * c (i, j')) +
        ∑ p' : I × J, gordonWeight β z p' * c p')| ≤
      |c (i, j)| + 2 * (∑ j' : J, |c (i, j')|) + ∑ p' : I × J, |c p'| := by
  rw [abs_mul, abs_of_nonneg (gordonWeight_nonneg β z (i, j))]
  refine (mul_le_of_le_one_left (abs_nonneg _) (gordonWeight_le_one β z (i, j))).trans ?_
  have hsum_j : |∑ j' : J, gordonColWeight β z i j' * c (i, j')| ≤ ∑ j' : J, |c (i, j')| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (gordonColWeight_nonneg β z i j')]
    exact mul_le_of_le_one_left (abs_nonneg _) (gordonColWeight_le_one β z i j')
  have h2_bound : |2 * ∑ j' : J, gordonColWeight β z i j' * c (i, j')| ≤
      2 * ∑ j' : J, |c (i, j')| := by
    rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hsum_j zero_le_two
  have h1 : |c (i, j) - 2 * ∑ j' : J, gordonColWeight β z i j' * c (i, j')| ≤
      |c (i, j)| + 2 * ∑ j' : J, |c (i, j')| :=
    (abs_sub _ _).trans (add_le_add le_rfl h2_bound)
  have h2 : |∑ p' : I × J, gordonWeight β z p' * c p'| ≤ ∑ p' : I × J, |c p'| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p' _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (gordonWeight_nonneg β z p')]
    exact mul_le_of_le_one_left (abs_nonneg _) (gordonWeight_le_one β z p')
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma integral_gordon_ibp_factor {I J ι : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] [Fintype ι] [DecidableEq I] (C : I × J → ι → ℝ) (y : I × J → ℝ) (s β : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I × J → ℝ := fun g p ↦ s * (∑ a : ι, C p a * g a) + y p
    ∫ g, (∑ i : I, ∑ j : J, ∑ a : ι, C (i, j) a * (g a * gordonWeight β (Z g) (i, j))) ∂μ =
      ∫ g, (1 / 2) * s * β * (
        ∑ i : I, gordonRowWeight β (Z g) i * (2 - gordonRowWeight β (Z g) i) *
          ∑ j : J, ∑ j' : J, gordonColWeight β (Z g) i j * gordonColWeight β (Z g) i j' *
            ∑ a : ι, (C (i, j) a - C (i, j') a) ^ 2 -
        ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
          gordonRowWeight β (Z g) i * gordonRowWeight β (Z g) i' *
          ∑ j : J, ∑ j' : J, gordonColWeight β (Z g) i j * gordonColWeight β (Z g) i' j' *
            ∑ a : ι, (C (i, j) a - C (i', j') a) ^ 2) ∂μ := by
  classical
  intro μ Z
  have hZ_cont : Continuous Z := continuous_pi fun p ↦
    (continuous_const.mul (continuous_sum_univ fun a ↦
      continuous_const.mul (continuous_apply a))).add continuous_const
  have hw_cont (p : I × J) := continuous_gordonWeight β hZ_cont p
  have hq_cont (i : I) (j : J) := continuous_gordonColWeight β hZ_cont i j
  have hfib (i : I) (j : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C (i, j) a * (g a * gordonWeight β (Z g) (i, j))) μ :=
    ((integrable_abs_eval_pi_gaussianReal a).mono'
      ((continuous_apply a).mul (hw_cont (i, j))).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gordonWeight_nonneg _ _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (gordonWeight_le_one _ _ _))).const_mul _
  let H : (ι → ℝ) → I → J → ι → ℝ := fun g i j a ↦
    gordonWeight β (Z g) (i, j) * (C (i, j) a -
      2 * (∑ j' : J, gordonColWeight β (Z g) i j' * C (i, j') a) +
      ∑ p' : I × J, gordonWeight β (Z g) p' * C p' a)
  have hH_cont (i : I) (j : J) (a : ι) : Continuous (fun g ↦ H g i j a) :=
    (hw_cont (i, j)).mul ((continuous_const.sub (continuous_const.mul
      (continuous_sum_univ fun j' ↦ (hq_cont i j').mul continuous_const))).add
      (continuous_sum_univ fun p' ↦ (hw_cont p').mul continuous_const))
  have hH_int (i : I) (j : J) (a : ι) (c : ℝ) :
      Integrable (fun g : ι → ℝ ↦ c * H g i j a) μ :=
    (integrable_const (|c| * (|C (i, j) a| + 2 * (∑ j' : J, |C (i, j') a|) +
        ∑ p' : I × J, |C p' a|))).mono'
      (continuous_const.mul (hH_cont i j a)).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_gordonWeight_hessian_le β (Z g) i j (fun p ↦ C p a)) (abs_nonneg _))
  have hIBP (i : I) (j : J) (a : ι) :
      ∫ g, g a * gordonWeight β (Z g) (i, j) ∂μ = ∫ g, (β * s) * H g i j a ∂μ := by
    have hbound (g : ι → ℝ) : |(β * s) * H g i j a| ≤
        |β * s| * (|C (i, j) a| + 2 * (∑ j' : J, |C (i, j') a|) + ∑ p' : I × J, |C p' a|) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_gordonWeight_hessian_le β (Z g) i j (fun p ↦ C p a))
        (abs_nonneg _)
    refine integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := 1) (B := |β * s| * (|C (i, j) a| + 2 * (∑ j' : J, |C (i, j') a|) +
        ∑ p' : I × J, |C p' a|))
      (hw_cont (i, j)) (continuous_const.mul (hH_cont i j a))
      (fun g ↦ by rw [abs_of_nonneg (gordonWeight_nonneg _ _ _)]; exact gordonWeight_le_one _ _ _)
      hbound (fun g t ↦ ?_)
    have hZ_der (p : I × J) : HasDerivAt (fun u ↦ Z (Function.update g a u) p) (s * C p a) t := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C p a' * Function.update g a u a' =
          C p a * u + ∑ a' ∈ Finset.univ.erase a, C p a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C p a' * Function.update g a u a') (C p a) t := by
        simp_rw [hdecomp]
        simpa using ((hasDerivAt_id t).const_mul (C p a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C p a' * g a')
      exact (hsum.const_mul s).add_const (y p)
    have hdw := hasDerivAt_gordonWeight β hZ_der i j
    rw [show (fun q ↦ Z (Function.update g a t) q) = Z (Function.update g a t) from rfl] at hdw
    convert hdw using 1
    dsimp only [H]
    simp_rw [show ∀ u v : ℝ, u * (s * v) = s * (u * v) from fun _ _ ↦ by ring, ← Finset.mul_sum]
    ring
  have hint_ij (i : I) (j : J) := integrable_finsetSum Finset.univ fun a _ ↦ hfib i j a
  have hH_ij (i : I) (j : J) := integrable_finsetSum Finset.univ
    fun a _ ↦ hH_int i j a (β * s * C (i, j) a)
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  calc ∑ i : I, ∫ g, ∑ j : J, ∑ a : ι, C (i, j) a * (g a * gordonWeight β (Z g) (i, j)) ∂μ
      = ∑ i : I, ∑ j : J, ∑ a : ι, ∫ g, (β * s * C (i, j) a) * H g i j a ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hfib i j a]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, hIBP i j a, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    _ = ∫ g, ∑ i : I, ∑ j : J, ∑ a : ι, (β * s * C (i, j) a) * H g i j a ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hH_ij i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦ hH_ij i j]
        exact Finset.sum_congr rfl fun j _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ hH_int i j a (β * s * C (i, j) a)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
        dsimp only
        have hswap : ∑ i : I, ∑ j : J, ∑ a : ι, (β * s * C (i, j) a) * H g i j a =
            (β * s) * ∑ a : ι, ∑ i : I, ∑ j : J, C (i, j) a * H g i j a := by
          rw [Finset.mul_sum]
          have h1 : ∑ i : I, ∑ j : J, ∑ a : ι, (β * s * C (i, j) a) * H g i j a =
              ∑ i : I, ∑ a : ι, ∑ j : J, (β * s) * (C (i, j) a * H g i j a) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
          rw [h1, Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hswap]
        have hsum_id (a : ι) : ∑ i : I, ∑ j : J, C (i, j) a * H g i j a =
            (1 / 2) * ∑ i : I, gordonRowWeight β (Z g) i * (2 - gordonRowWeight β (Z g) i) *
              ∑ j : J, ∑ j' : J, gordonColWeight β (Z g) i j * gordonColWeight β (Z g) i j' *
                (C (i, j) a - C (i, j') a) ^ 2 -
            (1 / 2) * ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
              gordonRowWeight β (Z g) i * gordonRowWeight β (Z g) i' *
              ∑ j : J, ∑ j' : J, gordonColWeight β (Z g) i j * gordonColWeight β (Z g) i' j' *
                (C (i, j) a - C (i', j') a) ^ 2 := by
          have hid := sum_gordon_hessian_identity (gordonRowWeight β (Z g))
            (gordonColWeight β (Z g)) (sum_gordonRowWeight β (Z g))
            (sum_gordonColWeight β (Z g)) (fun p ↦ C p a)
          convert hid using 1
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [H, gordonWeight]; rw [Fintype.sum_prod_type]; ring
        simp_rw [hsum_id, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hS1 : ∑ a : ι, ∑ i : I, gordonRowWeight β (Z g) i * (2 - gordonRowWeight β (Z g) i) *
            ∑ j : J, ∑ j' : J, gordonColWeight β (Z g) i j * gordonColWeight β (Z g) i j' *
              (C (i, j) a - C (i, j') a) ^ 2 =
            ∑ i : I, gordonRowWeight β (Z g) i * (2 - gordonRowWeight β (Z g) i) *
              ∑ j : J, ∑ j' : J, gordonColWeight β (Z g) i j * gordonColWeight β (Z g) i j' *
                ∑ a : ι, (C (i, j) a - C (i, j') a) ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
        have hS2 : ∑ a : ι, ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
            gordonRowWeight β (Z g) i * gordonRowWeight β (Z g) i' *
            ∑ j : J, ∑ j' : J, gordonColWeight β (Z g) i j * gordonColWeight β (Z g) i' j' *
              (C (i, j) a - C (i', j') a) ^ 2 =
            ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
              gordonRowWeight β (Z g) i * gordonRowWeight β (Z g) i' *
              ∑ j : J, ∑ j' : J, gordonColWeight β (Z g) i j * gordonColWeight β (Z g) i' j' *
                ∑ a : ι, (C (i, j) a - C (i', j') a) ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
        rw [hS1, hS2]; ring)

private lemma abs_unit_comb_le {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| :=
  ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])).trans
    (add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha)
      (mul_le_of_le_one_left (abs_nonneg _) hb))

private lemma integrable_gordon_same_term {α I J : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {β c : ℝ} {Z : α → I × J → ℝ} (hZ : Measurable Z) (d : I → J → J → ℝ) :
    Integrable (fun q ↦ c * ∑ i : I,
        gordonRowWeight β (Z q) i * (2 - gordonRowWeight β (Z q) i) *
          ∑ j : J, ∑ j' : J, gordonColWeight β (Z q) i j * gordonColWeight β (Z q) i j' *
            d i j j') μ := by
  have hm : Measurable (fun q : α ↦ c * ∑ i : I,
      gordonRowWeight β (Z q) i * (2 - gordonRowWeight β (Z q) i) *
        ∑ j : J, ∑ j' : J, gordonColWeight β (Z q) i j * gordonColWeight β (Z q) i j' *
          d i j j') := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hrow := (continuous_gordonRowWeight β continuous_id i).measurable.comp hZ
    have hcol (j : J) := (continuous_gordonColWeight β continuous_id i j).measurable.comp hZ
    exact (hrow.mul (measurable_const.sub hrow)).mul (Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun j' _ ↦ ((hcol j).mul (hcol j')).mul measurable_const)
  refine (integrable_const (|c| * ∑ i : I, 2 * ∑ j : J, ∑ j' : J, |d i j j'|)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun i _ ↦ ?_) (abs_nonneg _)
  rw [abs_mul]
  have hp_nn : 0 ≤ gordonRowWeight β (Z q) i := gordonRowWeight_nonneg _ _ _
  have hrow_abs : |gordonRowWeight β (Z q) i * (2 - gordonRowWeight β (Z q) i)| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg hp_nn (by linarith [gordonRowWeight_le_one β (Z q) i]))]
    exact (mul_le_of_le_one_left (by linarith [gordonRowWeight_le_one β (Z q) i])
      (gordonRowWeight_le_one _ _ _)).trans (by linarith)
  refine mul_le_mul hrow_abs ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun j' _ ↦ ?_) (abs_nonneg _) zero_le_two
  rw [abs_mul, abs_mul, abs_of_nonneg (gordonColWeight_nonneg _ _ _ _),
    abs_of_nonneg (gordonColWeight_nonneg _ _ _ _)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
    (gordonColWeight_nonneg _ _ _ _) (gordonColWeight_le_one _ _ _ _)).trans
    (gordonColWeight_le_one _ _ _ _))

private lemma integrable_gordon_diff_term {α I J : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [DecidableEq I] {β c : ℝ} {Z : α → I × J → ℝ} (hZ : Measurable Z) (d : I → I → J → J → ℝ) :
    Integrable (fun q ↦ c * ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
        gordonRowWeight β (Z q) i * gordonRowWeight β (Z q) i' *
          ∑ j : J, ∑ j' : J, gordonColWeight β (Z q) i j * gordonColWeight β (Z q) i' j' *
            d i i' j j') μ := by
  have hm : Measurable (fun q : α ↦ c * ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
      gordonRowWeight β (Z q) i * gordonRowWeight β (Z q) i' *
        ∑ j : J, ∑ j' : J, gordonColWeight β (Z q) i j * gordonColWeight β (Z q) i' j' *
          d i i' j j') := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      Finset.measurable_sum _ fun i' _ ↦ ?_)
    have hrow (k : I) := (continuous_gordonRowWeight β continuous_id k).measurable.comp hZ
    have hcol (k : I) (j : J) := (continuous_gordonColWeight β continuous_id k j).measurable.comp hZ
    exact ((hrow i).mul (hrow i')).mul (Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun j' _ ↦
        ((hcol i j).mul (hcol i' j')).mul measurable_const)
  refine (integrable_const (|c| * ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
      ∑ j : J, ∑ j' : J, |d i i' j j'|)).mono' hm.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun i' _ ↦ ?_) (abs_nonneg _)
  rw [abs_mul, abs_mul, abs_of_nonneg (gordonRowWeight_nonneg _ _ _),
    abs_of_nonneg (gordonRowWeight_nonneg _ _ _)]
  have hrr : gordonRowWeight β (Z q) i * gordonRowWeight β (Z q) i' ≤ 1 :=
    (mul_le_of_le_one_left (gordonRowWeight_nonneg _ _ _) (gordonRowWeight_le_one _ _ _)).trans
      (gordonRowWeight_le_one _ _ _)
  simpa only [one_mul] using mul_le_mul hrr ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun j' _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (gordonColWeight_nonneg _ _ _ _),
          abs_of_nonneg (gordonColWeight_nonneg _ _ _ _)]
        exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
          (gordonColWeight_nonneg _ _ _ _) (gordonColWeight_le_one _ _ _ _)).trans
          (gordonColWeight_le_one _ _ _ _)))
    (abs_nonneg _) zero_le_one

private lemma integral_gordonSmooth_le_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂] (A : I × J → ι₁ → ℝ) (B : I × J → ι₂ → ℝ)
    (hsame : ∀ i : I, ∀ j j' : J,
      ∑ a : ι₁, (A (i, j) a - A (i, j') a) ^ 2 ≤
        ∑ b : ι₂, (B (i, j) b - B (i, j') b) ^ 2)
    (hdiff : ∀ i i' : I, i ≠ i' → ∀ j j' : J,
      ∑ b : ι₂, (B (i, j) b - B (i', j') b) ^ 2 ≤
        ∑ a : ι₁, (A (i, j) a - A (i', j') a) ^ 2)
    {β : ℝ} (hβ : 0 < β) :
    ∫ g, gordonSmooth β (fun p ↦ ∑ a : ι₁, A p a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, gordonSmooth β (fun p ↦ ∑ b : ι₂, B p b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I × J → (ι₁ → ℝ) → ℝ := fun p g ↦ ∑ a : ι₁, A p a * g a
  let Y : I × J → (ι₂ → ℝ) → ℝ := fun p h ↦ ∑ b : ι₂, B p b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I × J → ℝ :=
    fun θ q p ↦ Real.cos θ * X p q.1 + Real.sin θ * Y p q.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ q, gordonSmooth β (Z θ q) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) : Continuous (fun q ↦ Z θ q) :=
    continuous_pi fun p ↦ by dsimp [Z, X, Y]; fun_prop
  have hF_cont (θ : ℝ) := continuous_gordonSmooth hβ.ne' (hZ_cont θ)
  have hw_cont (θ : ℝ) (p : I × J) := continuous_gordonWeight β (hZ_cont θ) p
  have hbound_int : Integrable (fun q : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ p : I × J, (|X p q.1| + |Y p q.2|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun p _ ↦
      ((integrable_abs_linear_pi_gaussianReal (A p)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gaussianReal (B p)).comp_snd (μ := μ₁))
  let Cpad : ℝ := (Real.log (Fintype.card I) + Real.log (Fintype.card J)) / β
  have hF_int (θ : ℝ) : Integrable (fun q ↦ gordonSmooth β (Z θ q)) (μ₁.prod μ₂) := by
    refine (hbound_int.add (integrable_const Cpad)).mono'
      (hF_cont θ).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ Z θ q (i, j))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : J ↦ Z θ q (i₀, j))
    have hM : |Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ Z θ q (i, j)| ≤
        ∑ p : I × J, (|X p q.1| + |Y p q.2|) := by
      rw [hi₀, hj₀]
      exact (abs_unit_comb_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)).trans
        (Finset.single_le_sum (f := fun p ↦ |X p q.1| + |Y p q.2|)
          (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ (i₀, j₀)))
    exact (abs_gordonSmooth_le hβ (Z θ q)).trans (add_le_add hM le_rfl)
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ q ↦
    ∑ p : I × J, gordonWeight β (Z θ q) p * (-Real.sin θ * X p q.1 + Real.cos θ * Y p q.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ q, F' θ q ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_sum_univ fun p ↦ (hw_cont θ p).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun q t _ ↦ ?_) hbound_int
      (ae_of_all _ fun q t _ ↦ hasDerivAt_gordonSmooth hβ.ne' fun p ↦
        ((Real.hasDerivAt_cos t).mul_const (X p q.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y p q.2)))).2
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (gordonWeight_nonneg β (Z t q) p)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gordonWeight_le_one β (Z t q) p)).trans
      (abs_unit_comb_le (by rw [abs_neg]; exact Real.abs_sin_le_one t) (Real.abs_cos_le_one t))
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv φ θ := by
    rw [(hderiv_φ θ).deriv]
    let dB_same : I → J → J → ℝ := fun i j j' ↦ ∑ b : ι₂, (B (i, j) b - B (i, j') b) ^ 2
    let dA_same : I → J → J → ℝ := fun i j j' ↦ ∑ a : ι₁, (A (i, j) a - A (i, j') a) ^ 2
    let dB_diff : I → I → J → J → ℝ := fun i i' j j' ↦ ∑ b : ι₂, (B (i, j) b - B (i', j') b) ^ 2
    let dA_diff : I → I → J → J → ℝ := fun i i' j j' ↦ ∑ a : ι₁, (A (i, j) a - A (i', j') a) ^ 2
    let cθ := (1 / 2) * Real.sin θ * Real.cos θ * β
    have hsB_int := integrable_gordon_same_term (μ := μ₁.prod μ₂) (β := β) (c := cθ)
      (hZ_cont θ).measurable dB_same
    have hsA_int := integrable_gordon_same_term (μ := μ₁.prod μ₂) (β := β) (c := cθ)
      (hZ_cont θ).measurable dA_same
    have hdB_int := integrable_gordon_diff_term (μ := μ₁.prod μ₂) (β := β) (c := cθ)
      (hZ_cont θ).measurable dB_diff
    have hdA_int := integrable_gordon_diff_term (μ := μ₁.prod μ₂) (β := β) (c := cθ)
      (hZ_cont θ).measurable dA_diff
    have hY_sum_int : Integrable (fun q : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ j : J, ∑ b : ι₂, B (i, j) b * (q.2 b * gordonWeight β (Z θ q) (i, j)))
        (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          (((integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)).mono'
            (((continuous_apply b).comp continuous_snd).mul
              (hw_cont θ (i, j))).aestronglyMeasurable
            (ae_of_all _ fun q ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gordonWeight_nonneg _ _ _)]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (gordonWeight_le_one _ _ _))).const_mul _
    have hX_sum_int : Integrable (fun q : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ j : J, ∑ a : ι₁, A (i, j) a * (q.1 a * gordonWeight β (Z θ q) (i, j)))
        (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦
          (((integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)).mono'
            (((continuous_apply a).comp continuous_fst).mul
              (hw_cont θ (i, j))).aestronglyMeasurable
            (ae_of_all _ fun q ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gordonWeight_nonneg _ _ _)]
              exact mul_le_of_le_one_right (abs_nonneg _)
                (gordonWeight_le_one _ _ _))).const_mul _
    have hF'_eq (q : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ q =
        (Real.cos θ * ∑ i : I, ∑ j : J, ∑ b : ι₂,
          B (i, j) b * (q.2 b * gordonWeight β (Z θ q) (i, j))) -
        Real.sin θ * ∑ i : I, ∑ j : J, ∑ a : ι₁,
          A (i, j) a * (q.1 a * gordonWeight β (Z θ q) (i, j)) := by
      dsimp only [F', X, Y]; rw [Fintype.sum_prod_type]; simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]
      rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    let S_B : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun q ↦ cθ * ∑ i : I,
      gordonRowWeight β (Z θ q) i * (2 - gordonRowWeight β (Z θ q) i) * ∑ j : J, ∑ j' : J,
        gordonColWeight β (Z θ q) i j * gordonColWeight β (Z θ q) i j' * dB_same i j j'
    let D_B : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun q ↦ cθ * ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
      gordonRowWeight β (Z θ q) i * gordonRowWeight β (Z θ q) i' * ∑ j : J, ∑ j' : J,
        gordonColWeight β (Z θ q) i j * gordonColWeight β (Z θ q) i' j' * dB_diff i i' j j'
    let S_A : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun q ↦ cθ * ∑ i : I,
      gordonRowWeight β (Z θ q) i * (2 - gordonRowWeight β (Z θ q) i) * ∑ j : J, ∑ j' : J,
        gordonColWeight β (Z θ q) i j * gordonColWeight β (Z θ q) i j' * dA_same i j j'
    let D_A : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun q ↦ cθ * ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
      gordonRowWeight β (Z θ q) i * gordonRowWeight β (Z θ q) i' * ∑ j : J, ∑ j' : J,
        gordonColWeight β (Z θ q) i j * gordonColWeight β (Z θ q) i' j' * dA_diff i i' j j'
    have hY_part : ∫ q, Real.cos θ * ∑ i : I, ∑ j : J, ∑ b : ι₂,
          B (i, j) b * (q.2 b * gordonWeight β (Z θ q) (i, j)) ∂(μ₁.prod μ₂) =
        ∫ q, S_B q ∂(μ₁.prod μ₂) - ∫ q, D_B q ∂(μ₁.prod μ₂) := by
      calc ∫ q, Real.cos θ * ∑ i : I, ∑ j : J, ∑ b : ι₂,
              B (i, j) b * (q.2 b * gordonWeight β (Z θ q) (i, j)) ∂(μ₁.prod μ₂)
          = Real.cos θ * ∫ q, ∑ i : I, ∑ j : J, ∑ b : ι₂,
              B (i, j) b * (q.2 b * gordonWeight β (Z θ q) (i, j)) ∂(μ₁.prod μ₂) :=
            integral_const_mul _ _
        _ = ∫ g, Real.cos θ * ∫ h, ∑ i : I, ∑ j : J, ∑ b : ι₂,
              B (i, j) b * (h b * gordonWeight β (Z θ (g, h)) (i, j)) ∂μ₂ ∂μ₁ := by
            rw [integral_prod _ hY_sum_int, ← integral_const_mul]
        _ = ∫ g, ∫ h, (S_B (g, h) - D_B (g, h)) ∂μ₂ ∂μ₁ := by
            refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
            have hibp := integral_gordon_ibp_factor B (fun p ↦ Real.cos θ * X p g) (Real.sin θ) β
            have hZeq (h : ι₂ → ℝ) :
                (fun p ↦ Real.sin θ * (∑ b : ι₂, B p b * h b) + Real.cos θ * X p g) =
                  Z θ (g, h) := by
              funext p; simp [Z, Y, add_comm]
            simp_rw [hZeq] at hibp
            change (∫ h, ∑ i : I, ∑ j : J, ∑ b : ι₂,
              B (i, j) b * (h b * gordonWeight β (Z θ (g, h)) (i, j)) ∂μ₂) = _ at hibp
            rw [hibp, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun h ↦ by
              dsimp only [S_B, D_B, cθ, dB_same, dB_diff]; ring)
        _ = ∫ q, (S_B q - D_B q) ∂(μ₁.prod μ₂) :=
            (integral_prod (fun q ↦ S_B q - D_B q) (hsB_int.sub hdB_int)).symm
        _ = ∫ q, S_B q ∂(μ₁.prod μ₂) - ∫ q, D_B q ∂(μ₁.prod μ₂) := integral_sub hsB_int hdB_int
    have hX_part : ∫ q, Real.sin θ * ∑ i : I, ∑ j : J, ∑ a : ι₁,
          A (i, j) a * (q.1 a * gordonWeight β (Z θ q) (i, j)) ∂(μ₁.prod μ₂) =
        ∫ q, S_A q ∂(μ₁.prod μ₂) - ∫ q, D_A q ∂(μ₁.prod μ₂) := by
      calc ∫ q, Real.sin θ * ∑ i : I, ∑ j : J, ∑ a : ι₁,
              A (i, j) a * (q.1 a * gordonWeight β (Z θ q) (i, j)) ∂(μ₁.prod μ₂)
          = Real.sin θ * ∫ q, ∑ i : I, ∑ j : J, ∑ a : ι₁,
              A (i, j) a * (q.1 a * gordonWeight β (Z θ q) (i, j)) ∂(μ₁.prod μ₂) :=
            integral_const_mul _ _
        _ = ∫ h, Real.sin θ * ∫ g, ∑ i : I, ∑ j : J, ∑ a : ι₁,
              A (i, j) a * (g a * gordonWeight β (Z θ (g, h)) (i, j)) ∂μ₁ ∂μ₂ := by
            rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul]
        _ = ∫ h, ∫ g, (S_A (g, h) - D_A (g, h)) ∂μ₁ ∂μ₂ := by
            refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
            have hibp := integral_gordon_ibp_factor A (fun p ↦ Real.sin θ * Y p h) (Real.cos θ) β
            have hZeq (g : ι₁ → ℝ) :
                (fun p ↦ Real.cos θ * (∑ a : ι₁, A p a * g a) + Real.sin θ * Y p h) =
                  Z θ (g, h) := rfl
            simp_rw [hZeq] at hibp
            change (∫ g, ∑ i : I, ∑ j : J, ∑ a : ι₁,
              A (i, j) a * (g a * gordonWeight β (Z θ (g, h)) (i, j)) ∂μ₁) = _ at hibp
            rw [hibp, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun g ↦ by
              dsimp only [S_A, D_A, cθ, dA_same, dA_diff]; ring)
        _ = ∫ q, (S_A q - D_A q) ∂(μ₁.prod μ₂) :=
            (integral_prod_symm (fun q ↦ S_A q - D_A q) (hsA_int.sub hdA_int)).symm
        _ = ∫ q, S_A q ∂(μ₁.prod μ₂) - ∫ q, D_A q ∂(μ₁.prod μ₂) := integral_sub hsA_int hdA_int
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hc_nn : 0 ≤ cθ := by dsimp only [cθ]; positivity
    have h1 : ∫ q, S_A q ∂(μ₁.prod μ₂) ≤ ∫ q, S_B q ∂(μ₁.prod μ₂) :=
      integral_mono hsA_int hsB_int fun q ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦
            mul_le_mul_of_nonneg_left (hsame i j j') (mul_nonneg (gordonColWeight_nonneg _ _ _ _)
              (gordonColWeight_nonneg _ _ _ _)))
          (mul_nonneg (gordonRowWeight_nonneg _ _ _)
            (by linarith [gordonRowWeight_le_one β (Z θ q) i]))) hc_nn
    have h2 : ∫ q, D_B q ∂(μ₁.prod μ₂) ≤ ∫ q, D_A q ∂(μ₁.prod μ₂) :=
      integral_mono hdB_int hdA_int fun q ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' hi' ↦
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦
            mul_le_mul_of_nonneg_left (hdiff i i' (Finset.ne_of_mem_erase hi').symm j j')
              (mul_nonneg (gordonColWeight_nonneg _ _ _ _) (gordonColWeight_nonneg _ _ _ _)))
            (mul_nonneg (gordonRowWeight_nonneg _ _ _) (gordonRowWeight_nonneg _ _ _))) hc_nn
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _), hY_part, hX_part]
    linarith
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, gordonSmooth β (fun p ↦ X p g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, gordonSmooth β (fun p ↦ Y p h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at h0le

private lemma integrable_inf'_sup'_linear_pi_gaussianReal {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι] (C : I × J → ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
          Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C (i, j) a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C (i, j) a * x a) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  refine (integrable_finsetSum Finset.univ fun p : I × J ↦ fun _ ↦
      integrable_abs_linear_pi_gaussianReal (C p)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι, C (i, j) a * x a)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ ∑ a : ι, C (i₀, j) a * x a)
  rw [hi₀, hj₀]
  exact Finset.single_le_sum (f := fun p : I × J ↦ |∑ a : ι, C p a * x a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (i₀, j₀))

private lemma integrable_gordonSmooth_linear_pi_gaussianReal {I J ι : Type*} [Fintype I]
    [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι] (C : I × J → ι → ℝ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ι → ℝ ↦ gordonSmooth β fun p ↦ ∑ a : ι, C p a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  let c : ℝ := (Real.log (Fintype.card I) + Real.log (Fintype.card J)) / β
  have hcont : Continuous (fun x : ι → ℝ ↦ gordonSmooth β fun p ↦ ∑ a : ι, C p a * x a) :=
    continuous_gordonSmooth hβ.ne' (continuous_pi fun p ↦ by fun_prop)
  refine (((integrable_inf'_sup'_linear_pi_gaussianReal C).abs).add (integrable_const c)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_gordonSmooth_le hβ fun p ↦ ∑ a : ι, C p a * x a

private lemma integral_le_of_sandwich {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {fX gX : Ω₁ → ℝ} {fY gY : Ω₂ → ℝ} {c₁ c₂ : ℝ}
    (hfX : Integrable fX μ₁) (hgX : Integrable gX μ₁)
    (hfY : Integrable fY μ₂) (hgY : Integrable gY μ₂)
    (h1 : ∀ x, fX x - c₁ ≤ gX x) (h2 : ∀ y, gY y ≤ fY y + c₂)
    (hsm : ∫ x, gX x ∂μ₁ ≤ ∫ y, gY y ∂μ₂) :
    ∫ x, fX x ∂μ₁ ≤ ∫ y, fY y ∂μ₂ + (c₁ + c₂) := by
  have hc1 : ∫ _, c₁ ∂μ₁ = c₁ := by simp [integral_const]
  have hc2 : ∫ _, c₂ ∂μ₂ = c₂ := by simp [integral_const]
  have hfX' : Integrable (fun x ↦ fX x - c₁) μ₁ := hfX.sub (integrable_const c₁)
  have hfY' : Integrable (fun y ↦ fY y + c₂) μ₂ := hfY.add (integrable_const c₂)
  have hsub := integral_mono hfX' hgX h1
  have hadd := integral_mono hgY hfY' h2
  rw [integral_sub hfX (integrable_const c₁), hc1] at hsub
  rw [integral_add hfY (integrable_const c₂), hc2] at hadd
  linarith

private lemma div_add_div_le_eps {c₁ c₂ ε : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hε : 0 < ε) :
    let β : ℝ := (c₁ + c₂ + 1) / ε
    c₁ / β + c₂ / β ≤ ε := by
  intro β
  have hden : 0 < c₁ + c₂ + 1 := by linarith
  have h1 : c₁ / β + c₂ / β = ε * ((c₁ + c₂) / (c₁ + c₂ + 1)) := by
    dsimp only [β]; field_simp [hden.ne', hε.ne']
  rw [h1]
  exact mul_le_of_le_one_right hε.le ((div_le_one hden).mpr (by linarith))

/-- **Gordon's min–max Gaussian comparison inequality (finite index sets).**
Suppose `A : I × J → ι₁ → ℝ` and `B : I × J → ι₂ → ℝ` satisfy same-row variance increment
dominance (`i = i'`: `∑ a, (A (i, j) a - A (i, j') a)^2 ≤ ∑ b, (B (i, j) b - B (i, j') b)^2`)
and reverse different-row variance increment dominance (`i ≠ i'`:
`∑ b, (B (i, j) b - B (i', j') b)^2 ≤ ∑ a, (A (i, j) a - A (i', j') a)^2`). Then
`𝔼[min_i max_j ∑_a A (i, j) a g_a] ≤ 𝔼[min_i max_j ∑_b B (i, j) b h_b]`. -/
theorem integral_inf'_sup'_le_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂] (A : I × J → ι₁ → ℝ) (B : I × J → ι₂ → ℝ)
    (hsame : ∀ i : I, ∀ j j' : J,
      ∑ a : ι₁, (A (i, j) a - A (i, j') a) ^ 2 ≤
        ∑ b : ι₂, (B (i, j) b - B (i, j') b) ^ 2)
    (hdiff : ∀ i i' : I, i ≠ i' → ∀ j j' : J,
      ∑ b : ι₂, (B (i, j) b - B (i', j') b) ^ 2 ≤
        ∑ a : ι₁, (A (i, j) a - A (i', j') a) ^ 2) :
    ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι₁, A (i, j) a * g a)
      ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
    ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ b : ι₂, B (i, j) b * h b)
      ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hcI : 0 ≤ Real.log (Fintype.card I) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  have hcJ : 0 ≤ Real.log (Fintype.card J) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))
  have hβ : 0 < (Real.log (Fintype.card I) + Real.log (Fintype.card J) + 1) / ε :=
    div_pos (by linarith) hε
  have hcomb := integral_le_of_sandwich
    (integrable_inf'_sup'_linear_pi_gaussianReal A)
    (integrable_gordonSmooth_linear_pi_gaussianReal A hβ)
    (integrable_inf'_sup'_linear_pi_gaussianReal B)
    (integrable_gordonSmooth_linear_pi_gaussianReal B hβ)
    (fun g ↦ inf'_sup'_sub_le_gordonSmooth hβ fun p ↦ ∑ a : ι₁, A p a * g a)
    (fun h ↦ gordonSmooth_le_inf'_sup'_add hβ fun p ↦ ∑ b : ι₂, B p b * h b)
    (integral_gordonSmooth_le_of_gordon A B hsame hdiff hβ)
  exact hcomb.trans (add_le_add (le_refl _) (div_add_div_le_eps hcI hcJ hε))

private lemma inf'_sup'_neg_eq_neg_sup'_inf' {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (f : I → J → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ -f i j) =
      -(Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ f i j) := by
  have hrow (i : I) : (Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ -f i j) =
      -(Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ f i j) := by
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
        neg_le_neg (Finset.inf'_le (fun j' : J ↦ f i j') (Finset.mem_univ j))
    · rw [neg_le]; exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ by
        rw [neg_le]; exact Finset.le_sup' (fun j' : J ↦ -f i j') (Finset.mem_univ j)
  simp_rw [hrow]
  refine le_antisymm ?_ ?_
  · rw [le_neg]; refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [le_neg]
    exact Finset.inf'_le (fun i' : I ↦ -(Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ f i' j))
      (Finset.mem_univ i)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ neg_le_neg (Finset.le_sup'
      (fun i' : I ↦ Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ f i' j)
      (Finset.mem_univ i))

/-- **Dual max–min Gordon Gaussian comparison inequality (finite index sets).**
Suppose `A : I × J → ι₁ → ℝ` and `B : I × J → ι₂ → ℝ` satisfy reverse same-row dominance
(`i = i'`: `∑ b, (B (i, j) b - B (i, j') b)^2 ≤ ∑ a, (A (i, j) a - A (i, j') a)^2`) and
different-row dominance (`i ≠ i'`:
`∑ a, (A (i, j) a - A (i', j') a)^2 ≤ ∑ b, (B (i, j) b - B (i', j') b)^2`). Then
`𝔼[max_i min_j ∑_a A (i, j) a g_a] ≤ 𝔼[max_i min_j ∑_b B (i, j) b h_b]`.
(Swapping `A` and `B` gives `𝔼[max_i min_j Y] ≤ 𝔼[max_i min_j X]` under the same variance
hypotheses as `integral_inf'_sup'_le_of_gordon`.) -/
theorem integral_sup'_inf'_le_of_gordon
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂] (A : I × J → ι₁ → ℝ) (B : I × J → ι₂ → ℝ)
    (hsame : ∀ i : I, ∀ j j' : J,
      ∑ b : ι₂, (B (i, j) b - B (i, j') b) ^ 2 ≤
        ∑ a : ι₁, (A (i, j) a - A (i, j') a) ^ 2)
    (hdiff : ∀ i i' : I, i ≠ i' → ∀ j j' : J,
      ∑ a : ι₁, (A (i, j) a - A (i', j') a) ^ 2 ≤
        ∑ b : ι₂, (B (i, j) b - B (i', j') b) ^ 2) :
    ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ∑ a : ι₁, A (i, j) a * g a)
      ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
    ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ∑ b : ι₂, B (i, j) b * h b)
      ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  have hsame' : ∀ i : I, ∀ j j' : J,
      ∑ b : ι₂, (-B (i, j) b - -B (i, j') b) ^ 2 ≤
        ∑ a : ι₁, (-A (i, j) a - -A (i, j') a) ^ 2 := fun i j j' ↦ by
    simpa only [neg_sub_neg] using hsame i j' j
  have hdiff' : ∀ i i' : I, i ≠ i' → ∀ j j' : J,
      ∑ a : ι₁, (-A (i, j) a - -A (i', j') a) ^ 2 ≤
        ∑ b : ι₂, (-B (i, j) b - -B (i', j') b) ^ 2 := fun i i' hii' j j' ↦ by
    simpa only [neg_sub_neg] using hdiff i' i hii'.symm j' j
  have hg := integral_inf'_sup'_le_of_gordon (fun p b ↦ -B p b) (fun p a ↦ -A p a) hsame' hdiff'
  have heqA (g : ι₁ → ℝ) : (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ a : ι₁, (-A (i, j) a) * g a) =
      -(Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ∑ a : ι₁, A (i, j) a * g a) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    exact inf'_sup'_neg_eq_neg_sup'_inf' fun i j ↦ ∑ a : ι₁, A (i, j) a * g a
  have heqB (h : ι₂ → ℝ) : (Finset.univ.inf' Finset.univ_nonempty fun i : I ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ∑ b : ι₂, (-B (i, j) b) * h b) =
      -(Finset.univ.sup' Finset.univ_nonempty fun i : I ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : J ↦ ∑ b : ι₂, B (i, j) b * h b) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    exact inf'_sup'_neg_eq_neg_sup'_inf' fun i j ↦ ∑ b : ι₂, B (i, j) b * h b
  simp_rw [heqA, heqB, integral_neg] at hg; linarith

end GordonMinMax

end ProbabilityTheory
