module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gordon's Min-Max Gaussian Comparison and Smooth Concentration

Finite-index Gordon min-max comparison for centered Gaussian processes, Borell–TIS sub-Gaussian
concentration of minimax Gaussian linear observables via two-level log-sum-exp smoothing, and
boundary / strict-separation witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Two-Level Smooth Min-Max Log-Sum-Exp Approximation -/

section TwoLevelSoftmax

private def logSumExp {K : Type*} [Fintype K] (β : ℝ) (x : K → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ k : K, Real.exp (β * x k))

private def gibbsWeight {K : Type*} [Fintype K] (β : ℝ) (x : K → ℝ) (k : K) : ℝ :=
  Real.exp (β * x k) / ∑ k' : K, Real.exp (β * x k')

private def minMaxSoftmax {I J : Type*} [Fintype I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) : ℝ :=
  -logSumExp α (fun i ↦ -logSumExp β (z i))

private abbrev outerMinWeight {I J : Type*} [Fintype I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) (i : I) : ℝ :=
  gibbsWeight α (fun i' ↦ -logSumExp β (z i')) i

private abbrev rowWeight {I J : Type*} [Fintype J] (β : ℝ) (z : I → J → ℝ) (i : I) (j : J) : ℝ :=
  gibbsWeight β (z i) j

private abbrev jointMinMaxWeight {I J : Type*} [Fintype I] [Fintype J]
    (α β : ℝ) (z : I → J → ℝ) (i : I) (j : J) : ℝ :=
  outerMinWeight α β z i * rowWeight β z i j

private lemma sum_exp_pos {K : Type*} [Fintype K] [Nonempty K] (β : ℝ) (x : K → ℝ) :
    0 < ∑ k : K, Real.exp (β * x k) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma gibbsWeight_nonneg {K : Type*} [Fintype K] [Nonempty K]
    (β : ℝ) (x : K → ℝ) (k : K) : 0 ≤ gibbsWeight β x k :=
  div_nonneg (Real.exp_pos _).le (sum_exp_pos β x).le

private lemma gibbsWeight_le_one {K : Type*} [Fintype K] [Nonempty K]
    (β : ℝ) (x : K → ℝ) (k : K) : gibbsWeight β x k ≤ 1 :=
  (div_le_one (sum_exp_pos β x)).mpr <| Finset.single_le_sum
    (f := fun k' ↦ Real.exp (β * x k')) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k)

private lemma abs_gibbsWeight_mul_le {K₁ K₂ : Type*} [Fintype K₁] [Nonempty K₁]
    [Fintype K₂] [Nonempty K₂] (β₁ β₂ : ℝ) (x₁ : K₁ → ℝ) (x₂ : K₂ → ℝ) (k₁ : K₁) (k₂ : K₂) :
    |gibbsWeight β₁ x₁ k₁ * gibbsWeight β₂ x₂ k₂| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg (gibbsWeight_nonneg _ _ _) (gibbsWeight_nonneg _ _ _))]
  exact (mul_le_mul (gibbsWeight_le_one _ _ _) (gibbsWeight_le_one _ _ _)
    (gibbsWeight_nonneg _ _ _) zero_le_one).trans_eq (one_mul 1)

private lemma jointMinMaxWeight_nonneg {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (z : I → J → ℝ) (i : I) (j : J) :
    0 ≤ jointMinMaxWeight α β z i j :=
  mul_nonneg (gibbsWeight_nonneg _ _ _) (gibbsWeight_nonneg _ _ _)

private lemma jointMinMaxWeight_le_one {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (z : I → J → ℝ) (i : I) (j : J) :
    jointMinMaxWeight α β z i j ≤ 1 :=
  (mul_le_mul (gibbsWeight_le_one _ _ _) (gibbsWeight_le_one _ _ _)
    (gibbsWeight_nonneg _ _ _) zero_le_one).trans_eq (one_mul 1)

private lemma sum_gibbsWeight {K : Type*} [Fintype K] [Nonempty K] (β : ℝ) (x : K → ℝ) :
    ∑ k : K, gibbsWeight β x k = 1 := by
  simp only [gibbsWeight, ← Finset.sum_div]; exact div_self (sum_exp_pos β x).ne'

private lemma sum_jointMinMaxWeight {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (z : I → J → ℝ) :
    ∑ i : I, ∑ j : J, jointMinMaxWeight α β z i j = 1 := by
  simp_rw [← Finset.mul_sum, sum_gibbsWeight, mul_one, sum_gibbsWeight]

private lemma continuous_logSumExp {α K : Type*} [TopologicalSpace α] [Fintype K] [Nonempty K]
    {β : ℝ} {X : α → K → ℝ} (hX : ∀ k, Continuous fun p ↦ X p k) :
    Continuous fun p ↦ logSumExp β (X p) :=
  continuous_const.mul ((continuous_finsetSum Finset.univ fun k _ ↦
    Real.continuous_exp.comp (continuous_const.mul (hX k))).log fun p ↦ (sum_exp_pos β (X p)).ne')

private lemma continuous_gibbsWeight {α K : Type*} [TopologicalSpace α] [Fintype K] [Nonempty K]
    {β : ℝ} {X : α → K → ℝ} (hX : ∀ k, Continuous fun p ↦ X p k) (k : K) :
    Continuous fun p ↦ gibbsWeight β (X p) k :=
  (Real.continuous_exp.comp (continuous_const.mul (hX k))).div
    (continuous_finsetSum Finset.univ fun k' _ ↦
      Real.continuous_exp.comp (continuous_const.mul (hX k')))
    fun p ↦ (sum_exp_pos β (X p)).ne'

private lemma continuous_jointMinMaxWeight {α I J : Type*} [TopologicalSpace α]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {r β : ℝ} {Z : α → I → J → ℝ}
    (hZ : ∀ i j, Continuous fun p ↦ Z p i j) (i : I) (j : J) :
    Continuous fun p ↦ jointMinMaxWeight r β (Z p) i j :=
  (continuous_gibbsWeight (fun i' ↦ (continuous_logSumExp (β := β) (hZ i')).neg) i).mul
    (continuous_gibbsWeight (hZ i) j)

private lemma contDiff_logSumExp {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Nonempty K] {β : ℝ} {f : K → E → ℝ} (hf : ∀ k, ContDiff ℝ 1 (f k)) :
    ContDiff ℝ 1 fun x ↦ logSumExp β fun k ↦ f k x :=
  contDiff_const.mul ((ContDiff.sum fun k _ ↦ (contDiff_const.mul (hf k)).exp).log
    fun x ↦ (sum_exp_pos β fun k ↦ f k x).ne')

private lemma sup'_le_logSumExp {K : Type*} [Fintype K] [Nonempty K] {β : ℝ} (hβ : 0 < β)
    (x : K → ℝ) : Finset.univ.sup' Finset.univ_nonempty x ≤ logSumExp β x := by
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  have hlog : β * x k₀ ≤ Real.log (∑ k : K, Real.exp (β * x k)) := by
    rw [← Real.log_exp (β * x k₀)]
    exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum
      (f := fun k ↦ Real.exp (β * x k)) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k₀))
  rw [hk₀, logSumExp, mul_comm β⁻¹]; exact (le_mul_inv_iff₀ hβ).mpr (by linarith)

private lemma logSumExp_le_sup'_add {K : Type*} [Fintype K] [Nonempty K] {β : ℝ} (hβ : 0 < β)
    (x : K → ℝ) :
    logSumExp β x ≤ Finset.univ.sup' Finset.univ_nonempty x + β⁻¹ * Real.log (Fintype.card K) := by
  set M := Finset.univ.sup' Finset.univ_nonempty x
  have hsum : ∑ k : K, Real.exp (β * x k) ≤ (Fintype.card K : ℝ) * Real.exp (β * M) :=
    (Finset.sum_le_sum (g := fun _ : K ↦ Real.exp (β * M)) fun k _ ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ k)) hβ.le)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have hcard : (0 : ℝ) < Fintype.card K := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (∑ k : K, Real.exp (β * x k)) ≤ Real.log (Fintype.card K) + β * M :=
    (Real.log_le_log (sum_exp_pos β x) hsum).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm] at hmul; exact hmul

private lemma inf'_eq_neg_sup'_neg {K : Type*} [Fintype K] [Nonempty K] (v : K → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty v =
      -Finset.univ.sup' Finset.univ_nonempty fun k ↦ -v k :=
  le_antisymm
    (le_neg.mp <| Finset.sup'_le Finset.univ_nonempty _ fun _ hk ↦
      neg_le_neg (Finset.inf'_le v hk))
    (Finset.le_inf' Finset.univ_nonempty _ fun _ hk ↦
      neg_le.mp (Finset.le_sup' (fun k' ↦ -v k') hk))

private lemma inf'_sup'_sub_le_minMaxSoftmax {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (z i)) -
      α⁻¹ * Real.log (Fintype.card I) ≤ minMaxSoftmax α β z := by
  have h1 := logSumExp_le_sup'_add hα (fun i : I ↦ -logSumExp β (z i))
  have h1' := (inf'_eq_neg_sup'_neg (fun i ↦ logSumExp β (z i))).symm
  have h2 : Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (z i)) ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ logSumExp β (z i)) :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      (Finset.inf'_le _ (Finset.mem_univ i)).trans (sup'_le_logSumExp hβ (z i))
  rw [minMaxSoftmax]; linarith

private lemma minMaxSoftmax_le_inf'_sup'_add {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    minMaxSoftmax α β z ≤
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (z i)) +
      β⁻¹ * Real.log (Fintype.card J) := by
  have h1 := sup'_le_logSumExp hα (fun i : I ↦ -logSumExp β (z i))
  have h1' := (inf'_eq_neg_sup'_neg (fun i ↦ logSumExp β (z i))).symm
  have h2 : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ logSumExp β (z i)) ≤
      Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (z i)) +
      β⁻¹ * Real.log (Fintype.card J) := by
    rw [← sub_le_iff_le_add]
    exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ sub_le_iff_le_add.mpr <|
      (Finset.inf'_le (fun i' ↦ logSumExp β (z i')) (Finset.mem_univ i)).trans
        (logSumExp_le_sup'_add hβ (z i))
  rw [minMaxSoftmax]; linarith

private lemma abs_inf'_sup'_le_sum_abs {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (z : I → J → ℝ) :
    |Finset.univ.inf' Finset.univ_nonempty fun i ↦ Finset.univ.sup' Finset.univ_nonempty (z i)| ≤
      ∑ i : I, ∑ j : J, |z i j| := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty (z i))
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (z i₀)
  rw [hi₀, hj₀]
  exact (Finset.single_le_sum (f := fun j ↦ |z i₀ j|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ j₀)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j : J, |z i j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀))

private lemma abs_minMaxSoftmax_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    |minMaxSoftmax α β z| ≤
      |Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (z i))| +
      (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)) := by
  have hcI : 0 ≤ α⁻¹ * Real.log (Fintype.card I) := mul_nonneg (inv_nonneg.mpr hα.le)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
  have hcJ : 0 ≤ β⁻¹ * Real.log (Fintype.card J) := mul_nonneg (inv_nonneg.mpr hβ.le)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J)))
  set v := Finset.univ.inf' Finset.univ_nonempty
    fun i ↦ Finset.univ.sup' Finset.univ_nonempty (z i)
  rw [abs_le]; constructor <;>
    linarith [inf'_sup'_sub_le_minMaxSoftmax hα hβ z, minMaxSoftmax_le_inf'_sup'_add hα hβ z,
      neg_abs_le v, le_abs_self v]

private lemma hasDerivAt_logSumExp {K : Type*} [Fintype K] [Nonempty K] {β : ℝ} (hβ : 0 < β)
    {f : K → ℝ → ℝ} {f' : K → ℝ} {t : ℝ} (hf : ∀ k, HasDerivAt (f k) (f' k) t) :
    HasDerivAt (fun s ↦ logSumExp β fun k ↦ f k s)
      (∑ k : K, gibbsWeight β (fun k' ↦ f k' t) k * f' k) t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
    (Real.hasDerivAt_exp _).comp t ((hf k).const_mul β)
  refine ((hsum.log (sum_exp_pos β fun k' ↦ f k' t).ne').const_mul β⁻¹).congr_deriv ?_
  have hβne : β ≠ 0 := hβ.ne'
  simp only [gibbsWeight, Finset.sum_div, Finset.mul_sum, Function.comp_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by field_simp

private lemma hasDerivAt_gibbsWeight {K : Type*} [Fintype K] [Nonempty K] (β : ℝ)
    {f : K → ℝ → ℝ} {f' : K → ℝ} {t : ℝ} (hf : ∀ k, HasDerivAt (f k) (f' k) t) (k : K) :
    HasDerivAt (fun s ↦ gibbsWeight β (fun k' ↦ f k' s) k)
      (β * gibbsWeight β (fun k' ↦ f k' t) k *
        (f' k - ∑ k' : K, gibbsWeight β (fun k'' ↦ f k'' t) k' * f' k')) t := by
  let x : K → ℝ := fun k' ↦ f k' t
  have hnum := (Real.hasDerivAt_exp _).comp t ((hf k).const_mul β)
  have hden := HasDerivAt.fun_sum (u := Finset.univ) fun k' _ ↦
    (Real.hasDerivAt_exp _).comp t ((hf k').const_mul β)
  have hne := (sum_exp_pos β x).ne'; refine (hnum.fun_div hden hne).congr_deriv ?_
  set S : ℝ := ∑ k' : K, Real.exp (β * x k'); set T : ℝ := ∑ k' : K, Real.exp (β * x k') * f' k'
  have hT : ∑ k' : K, Real.exp (β * x k') * (β * f' k') = β * T := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hM : ∑ k' : K, gibbsWeight β x k' * f' k' = T / S := by
    simp only [gibbsWeight, div_mul_eq_mul_div, ← Finset.sum_div]; rfl
  change (Real.exp (β * x k) * (β * f' k) * S -
      Real.exp (β * x k) * ∑ k' : K, Real.exp (β * x k') * (β * f' k')) / S ^ 2 =
    β * (Real.exp (β * x k) / S) * (f' k - ∑ k' : K, gibbsWeight β x k' * f' k')
  rw [hT, hM]; field_simp [hne]

private lemma hasDerivAt_minMaxSoftmax {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : I → J → ℝ → ℝ} {f' : I → J → ℝ} {t : ℝ} (hf : ∀ i j, HasDerivAt (f i j) (f' i j) t) :
    HasDerivAt (fun s ↦ minMaxSoftmax α β fun i' j' ↦ f i' j' s)
      (∑ i : I, ∑ j : J, jointMinMaxWeight α β (fun i' j' ↦ f i' j' t) i j * f' i j) t := by
  have hd := (hasDerivAt_logSumExp hα fun i ↦ (hasDerivAt_logSumExp hβ (hf i)).fun_neg).fun_neg
  refine hd.congr_deriv ?_; simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, mul_neg, neg_neg]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasDerivAt_jointMinMaxWeight {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α : ℝ) {β : ℝ} (hβ : 0 < β)
    {f : I → J → ℝ → ℝ} {f' : I → J → ℝ} {t : ℝ} (hf : ∀ i j, HasDerivAt (f i j) (f' i j) t)
    (i : I) (j : J) :
    let z := fun i' j' ↦ f i' j' t
    let M' : I → ℝ := fun i' ↦ ∑ j' : J, rowWeight β z i' j' * f' i' j'
    HasDerivAt (fun s ↦ jointMinMaxWeight α β (fun i' j' ↦ f i' j' s) i j)
      (-α * jointMinMaxWeight α β z i j * (M' i - ∑ i' : I, outerMinWeight α β z i' * M' i') +
        β * jointMinMaxWeight α β z i j * (f' i j - M' i)) t := by
  have hq := hasDerivAt_gibbsWeight α (fun i' ↦ (hasDerivAt_logSumExp hβ (hf i')).fun_neg) i
  refine (hq.mul (hasDerivAt_gibbsWeight β (hf i) j)).congr_deriv ?_
  simp only [mul_neg, Finset.sum_neg_distrib]; ring

private lemma abs_jointMinMaxWeight_deriv_le {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (α β : ℝ) (z c : I → J → ℝ) (i : I) (j : J) :
    let M' : I → ℝ := fun i' ↦ ∑ j' : J, rowWeight β z i' j' * c i' j'
    |-α * jointMinMaxWeight α β z i j * (M' i - ∑ i' : I, outerMinWeight α β z i' * M' i') +
      β * jointMinMaxWeight α β z i j * (c i j - M' i)| ≤
      2 * (|α| + |β|) * ∑ i' : I, ∑ j' : J, |c i' j'| := by
  dsimp only; set M : ℝ := ∑ i' : I, ∑ j' : J, |c i' j'|
  set M' : I → ℝ := fun i' ↦ ∑ j' : J, gibbsWeight β (z i') j' * c i' j'
  have hM'_le (i' : I) : |M' i'| ≤ M := ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun j' _ ↦ by
      rw [abs_mul, abs_of_nonneg (gibbsWeight_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (gibbsWeight_le_one _ _ _)).trans
    (Finset.single_le_sum (f := fun k ↦ ∑ j' : J, |c k j'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i'))
  have hMb : |∑ i' : I, outerMinWeight α β z i' * M' i'| ≤ M :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun i' ↦ outerMinWeight α β z i' * M) fun i' _ ↦ by
        rw [abs_mul, abs_of_nonneg (gibbsWeight_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left (hM'_le i') (gibbsWeight_nonneg _ _ _)).trans_eq
        (by rw [← Finset.sum_mul, sum_gibbsWeight, one_mul])
  have hc_le : |c i j| ≤ M := (Finset.single_le_sum (f := fun j' ↦ |c i j'|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum
    (f := fun k ↦ ∑ j' : J, |c k j'|) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i))
  have hbound (r x : ℝ) (hx : |x| ≤ 2 * M) :
      |r * jointMinMaxWeight α β z i j * x| ≤ |r| * (2 * M) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (jointMinMaxWeight_nonneg α β z i j), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (jointMinMaxWeight_le_one α β z i j)).trans hx)
      (abs_nonneg r)
  have h1 := hbound (-α) (M' i - ∑ i' : I, outerMinWeight α β z i' * M' i')
    ((abs_sub _ _).trans (by linarith [hM'_le i, hMb]))
  have h2 := hbound β (c i j - M' i) ((abs_sub _ _).trans (by linarith [hM'_le i, hc_le]))
  rw [abs_neg] at h1; exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma hasFDerivAt_logSumExp {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Nonempty K] {β : ℝ} (hβ : 0 < β) {f : K → E → ℝ} {f' : K → E →L[ℝ] ℝ} {x : E}
    (hf : ∀ k, HasFDerivAt (f k) (f' k) x) :
    HasFDerivAt (fun y ↦ logSumExp β fun k ↦ f k y)
      (∑ k : K, (gibbsWeight β (fun k' ↦ f k' x) k) • f' k) x := by
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ by
    simpa [smul_smul, mul_comm] using ((hf k).const_mul β).exp
  refine ((hsum.log (sum_exp_pos β fun k' ↦ f k' x).ne').const_mul β⁻¹).congr_fderiv ?_
  have hβne : β ≠ 0 := hβ.ne'; simp only [gibbsWeight, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (· • f' k) (by field_simp)

end TwoLevelSoftmax

/-! ### 2. Quadratic Weight Identity and Gaussian Integration by Parts -/

section GordonQuadraticAndIBP

private lemma sum_weighted_sq_diff_eq {I J : Type*} [Fintype I] [Fintype J]
    (w₁ : I → ℝ) (hw₁ : ∑ i, w₁ i = 1) (w₂ : J → ℝ) (hw₂ : ∑ j, w₂ j = 1) (x : I → ℝ) (y : J → ℝ) :
    (1 / 2 : ℝ) * ∑ i, ∑ j, w₁ i * w₂ j * (x i - y j) ^ 2 =
      ((∑ i, w₁ i * x i ^ 2) + (∑ j, w₂ j * y j ^ 2)) / 2 -
        (∑ i, w₁ i * x i) * (∑ j, w₂ j * y j) := by
  simp_rw [show ∀ i j, w₁ i * w₂ j * (x i - y j) ^ 2 = (w₁ i * x i ^ 2) * w₂ j +
    w₁ i * (w₂ j * y j ^ 2) - 2 * ((w₁ i * x i) * (w₂ j * y j)) from fun _ _ ↦ by ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hw₂, mul_one],
    show ∑ i : I, ∑ j : J, w₁ i * (w₂ j * y j ^ 2) = ∑ j : J, w₂ j * y j ^ 2 by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hw₁, one_mul],
    show ∑ i : I, ∑ j : J, 2 * ((w₁ i * x i) * (w₂ j * y j)) =
        2 * (∑ i : I, w₁ i * x i) * (∑ j : J, w₂ j * y j) by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]]; ring

private lemma sum_jointMinMaxWeight_scalar_identity {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] (q : I → ℝ) (hq : ∑ i : I, q i = 1) (p : I → J → ℝ)
    (hp : ∀ i : I, ∑ j : J, p i j = 1) (α β : ℝ) (c : I → J → ℝ) :
    let M : I → ℝ := fun i ↦ ∑ j : J, p i j * c i j
    let Mbar : ℝ := ∑ i : I, q i * M i
    (∑ i : I, ∑ j : J, c i j *
        (-α * (q i * p i j) * (M i - Mbar) + β * (q i * p i j) * (c i j - M i))) =
      (-α / 2) * ∑ i : I, ∑ i' ∈ Finset.univ.erase i, q i * q i' *
          ∑ j : J, ∑ j' : J, p i j * p i' j' * (c i j - c i' j') ^ 2 +
        (1 / 2) * ∑ i : I, (β * q i + α * q i * (1 - q i)) *
          ∑ j : J, ∑ j' : J, p i j * p i j' * (c i j - c i j') ^ 2 := by
  dsimp only; set M : I → ℝ := fun i ↦ ∑ j : J, p i j * c i j; set Mbar : ℝ := ∑ i : I, q i * M i
  set S : I → ℝ := fun i ↦ ∑ j : J, p i j * c i j ^ 2
  set D : I → I → ℝ := fun i i' ↦ ∑ j : J, ∑ j' : J, p i j * p i' j' * (c i j - c i' j') ^ 2
  set XS := ∑ i : I, q i * S i; set XM := ∑ i : I, q i * M i ^ 2
  set XD := ∑ i : I, q i * D i i; set XQ := ∑ i : I, q i ^ 2 * D i i
  set XO := ∑ i : I, ∑ i' ∈ Finset.univ.erase i, q i * q i' * D i i'
  have hinner (i i' : I) : D i i' = S i + S i' - 2 * (M i * M i') := by
    linarith [sum_weighted_sq_diff_eq (p i) (hp i) (p i') (hp i') (c i) (c i')]
  have hM_sq (i : I) : S i - M i ^ 2 = (1 / 2 : ℝ) * D i i := by rw [hinner i i, sq]; ring
  have hLHS : ∑ i : I, ∑ j : J, c i j *
        (-α * (q i * p i j) * (M i - Mbar) + β * (q i * p i j) * (c i j - M i)) =
      -α * (XM - Mbar ^ 2) + β * ((1 / 2 : ℝ) * XD) := by
    have hstep1 (i : I) (j : J) :
        c i j * (-α * (q i * p i j) * (M i - Mbar) + β * (q i * p i j) * (c i j - M i)) =
          (-α * q i * (M i - Mbar) - β * q i * M i) * (p i j * c i j) +
            (β * q i) * (p i j * c i j ^ 2) := by ring
    simp_rw [hstep1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hstep2 (i : I) :
        (-α * q i * (M i - Mbar) - β * q i * M i) * M i + β * q i * S i =
          (-α) * (q i * M i ^ 2) - (-α * Mbar) * (q i * M i) + (β / 2) * (q i * D i i) := by
      have hMi : S i = M i ^ 2 + (1 / 2 : ℝ) * D i i := by linarith [hM_sq i]
      rw [hMi]; ring
    have hsum2 : ∑ i : I, ((-α * q i * (M i - Mbar) - β * q i * M i) *
          (∑ j : J, p i j * c i j) + β * q i * ∑ j : J, p i j * c i j ^ 2) =
        ∑ i : I, ((-α) * (q i * M i ^ 2) - (-α * Mbar) * (q i * M i) +
          (β / 2) * (q i * D i i)) :=
      Finset.sum_congr rfl fun i _ ↦ hstep2 i
    rw [← Finset.sum_add_distrib, hsum2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp_rw [← Finset.mul_sum]
    change -α * XM - (-α * Mbar) * Mbar + β / 2 * XD = _; ring
  have h_all : (1 / 2 : ℝ) * (XO + XQ) = XS - Mbar ^ 2 := by
    have hsplit : ∑ i : I, ∑ i' : I, q i * q i' * D i i' = XO + XQ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun i' ↦ q i * q i' * D i i') (Finset.mem_univ i),
        sq, add_comm]
    have ht1 : ∑ i : I, ∑ i' : I, q i * q i' * S i = XS := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [mul_right_comm (q i) _ (S i), ← Finset.mul_sum, hq, mul_one]
    have ht2 : ∑ i : I, ∑ i' : I, q i * q i' * S i' = XS := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.sum_mul, hq, one_mul]
    have ht3 : ∑ i : I, ∑ i' : I, q i * q i' * (2 * (M i * M i')) = 2 * Mbar ^ 2 := by
      simp_rw [show ∀ i i', q i * q i' * (2 * (M i * M i')) =
        2 * ((q i * M i) * (q i' * M i')) from fun _ _ ↦ by ring, ← Finset.mul_sum]
      rw [← Finset.sum_mul, sq]
    rw [← hsplit]
    simp_rw [hinner, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [ht1, ht2, ht3]; ring
  have hqM : XS - XM = (1 / 2 : ℝ) * XD := by
    rw [show XS - XM = ∑ i : I, q i * (S i - M i ^ 2) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hM_sq i]; ring
  have hrhs : ∑ i : I, (β * q i + α * q i * (1 - q i)) * D i i = β * XD + α * (XD - XQ) := by
    have hdiff : XD - XQ = ∑ i : I, q i * (1 - q i) * D i i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change _ = (-α / 2) * XO + (1 / 2) * ∑ i : I, (β * q i + α * q i * (1 - q i)) * D i i
  rw [hLHS, hrhs]; have hXO : XO = 2 * XS - 2 * Mbar ^ 2 - XQ := by linarith
  have hXM : XM = XS - (1 / 2 : ℝ) * XD := by linarith
  rw [hXO, hXM]; ring

private lemma sum_comm_mul_gmm {κ₁ κ₂ : Type*} [Fintype κ₂]
    (s : Finset κ₁) (c : κ₁ → ℝ) (f : κ₁ → κ₂ → ℝ) :
    ∑ a : κ₂, ∑ i ∈ s, c i * f i a = ∑ i ∈ s, c i * ∑ a : κ₂, f i a := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma sum_jointMinMaxWeight_deriv_identity {I J ι : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype ι] (q : I → ℝ) (hq : ∑ i : I, q i = 1) (p : I → J → ℝ)
    (hp : ∀ i : I, ∑ j : J, p i j = 1) (α β : ℝ) (C : I → J → ι → ℝ) :
    let M : I → ι → ℝ := fun i a ↦ ∑ j : J, p i j * C i j a
    let Mbar : ι → ℝ := fun a ↦ ∑ i : I, q i * M i a
    (∑ i : I, ∑ j : J, ∑ a : ι, C i j a *
        (-α * (q i * p i j) * (M i a - Mbar a) + β * (q i * p i j) * (C i j a - M i a))) =
      (-α / 2) * ∑ i : I, ∑ i' ∈ Finset.univ.erase i, q i * q i' *
          ∑ j : J, ∑ j' : J, p i j * p i' j' * ∑ a : ι, (C i j a - C i' j' a) ^ 2 +
        (1 / 2) * ∑ i : I, (β * q i + α * q i * (1 - q i)) *
          ∑ j : J, ∑ j' : J, p i j * p i j' * ∑ a : ι, (C i j a - C i j' a) ^ 2 := by
  dsimp only; rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
  simp_rw [sum_jointMinMaxWeight_scalar_identity q hq p hp α β, Finset.sum_add_distrib,
    ← Finset.mul_sum]; congr 1
  · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm_mul_gmm (Finset.univ.erase i)]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ sum_comm_mul_gmm Finset.univ _ _
  · congr 1; rw [sum_comm_mul_gmm Finset.univ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ sum_comm_mul_gmm Finset.univ _ _

private lemma integrable_abs_eval_pi_gmm {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gmm {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gmm a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private def gmmQuadCross {I J ι : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype ι]
    (C : I → J → ι → ℝ) (z : I → J → ℝ) (α β : ℝ) : ℝ :=
  ∑ i : I, ∑ i' ∈ Finset.univ.erase i, outerMinWeight α β z i * outerMinWeight α β z i' *
    ∑ j : J, ∑ j' : J, rowWeight β z i j * rowWeight β z i' j' * ∑ a : ι, (C i j a - C i' j' a) ^ 2

private def gmmQuadSame {I J ι : Type*} [Fintype I] [Fintype J] [Fintype ι]
    (C : I → J → ι → ℝ) (z : I → J → ℝ) (α β : ℝ) : ℝ :=
  ∑ i : I, (β * outerMinWeight α β z i +
      α * outerMinWeight α β z i * (1 - outerMinWeight α β z i)) *
    ∑ j : J, ∑ j' : J, rowWeight β z i j * rowWeight β z i j' * ∑ a : ι, (C i j a - C i j' a) ^ 2

private def gmmQuadRHS {I J ι : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype ι]
    (C : I → J → ι → ℝ) (z : I → J → ℝ) (s α β : ℝ) : ℝ :=
  (-α / 2) * s * gmmQuadCross C z α β + (1 / 2) * s * gmmQuadSame C z α β

private lemma integral_sum₃ {Ω I J κ : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    [Fintype κ] {μ : Measure Ω} {f : I → J → κ → Ω → ℝ} (hf : ∀ i j k, Integrable (f i j k) μ) :
    ∫ ω, (∑ i : I, ∑ j : J, ∑ k : κ, f i j k ω) ∂μ =
      ∑ i : I, ∑ j : J, ∑ k : κ, ∫ ω, f i j k ω ∂μ := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hf i j k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hf i j k]
  exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hf i j k

private lemma integrable_sum_proj_gmm {Ω I J κ : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype I] [Fintype J] [Fintype κ] [Nonempty I] [Nonempty J]
    {μ : Measure Ω} {Z : Ω → I → J → ℝ} {α β : ℝ}
    (hw_cont : ∀ i j, Continuous fun ω ↦ jointMinMaxWeight α β (Z ω) i j) (C : I → J → κ → ℝ)
    (proj : Ω → κ → ℝ) (hproj : ∀ k, Continuous fun ω ↦ proj ω k)
    (hint : ∀ k, Integrable (fun ω ↦ |proj ω k|) μ) :
    Integrable (fun ω ↦ ∑ i : I, ∑ j : J, ∑ k : κ,
      C i j k * (proj ω k * jointMinMaxWeight α β (Z ω) i j)) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦ ((hint k).mono'
      ((hproj k).mul (hw_cont i j)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (jointMinMaxWeight_nonneg α β (Z ω) i j)]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (jointMinMaxWeight_le_one α β (Z ω) i j))).const_mul _

private lemma integral_minMaxSoftmax_ibp_factor {I J ι : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s α β : ℝ) (hβ : 0 < β) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → J → ℝ := fun g i j ↦ s * (∑ a : ι, C i j a * g a) + y i j
    ∫ g, (∑ i : I, ∑ j : J, ∑ a : ι, C i j a * (g a * jointMinMaxWeight α β (Z g) i j)) ∂μ =
      ∫ g, gmmQuadRHS C (Z g) s α β ∂μ := by
  classical
  intro μ Z
  have hZ_cont (i : I) (j : J) : Continuous (fun g : ι → ℝ ↦ Z g i j) := by dsimp [Z]; fun_prop
  have hp_cont (i : I) := continuous_gibbsWeight (β := β) (hZ_cont i)
  have hq_cont := continuous_gibbsWeight (β := α)
    (fun i' ↦ (continuous_logSumExp (β := β) (hZ_cont i')).neg)
  have hw_cont := continuous_jointMinMaxWeight (r := α) (β := β) hZ_cont
  have hfib (i : I) (j : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i j a * (g a * jointMinMaxWeight α β (Z g) i j)) μ :=
    ((integrable_abs_eval_pi_gmm a).mono'
      ((continuous_apply a).mul (hw_cont i j)).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jointMinMaxWeight_nonneg α β (Z g) i j)]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (jointMinMaxWeight_le_one α β (Z g) i j))).const_mul _
  let D : I → J → ι → (ι → ℝ) → ℝ := fun i j a g ↦ by
    let M' : I → ℝ := fun i' ↦ ∑ j' : J, rowWeight β (Z g) i' j' * (s * C i' j' a)
    exact -α * jointMinMaxWeight α β (Z g) i j *
        (M' i - ∑ i' : I, outerMinWeight α β (Z g) i' * M' i') +
      β * jointMinMaxWeight α β (Z g) i j * (s * C i j a - M' i)
  have hD_cont (i : I) (j : J) (a : ι) : Continuous (D i j a) := by
    let hM' : ∀ i', Continuous (fun g ↦ ∑ j' : J, rowWeight β (Z g) i' j' * (s * C i' j' a)) :=
      fun i' ↦ continuous_finsetSum Finset.univ fun j' _ ↦ (hp_cont i' j').mul continuous_const
    exact ((continuous_const.mul (hw_cont i j)).mul ((hM' i).sub
      (continuous_finsetSum Finset.univ fun i' _ ↦ (hq_cont i').mul (hM' i')))).add
        ((continuous_const.mul (hw_cont i j)).mul (continuous_const.sub (hM' i)))
  let Bnd : ι → ℝ := fun a ↦ 2 * (|α| + |β|) * ∑ i' : I, ∑ j' : J, |s * C i' j' a|
  have hD_bdd (i : I) (j : J) (a : ι) (g : ι → ℝ) : |D i j a g| ≤ Bnd a :=
    abs_jointMinMaxWeight_deriv_le α β (Z g) (fun i' j' ↦ s * C i' j' a) i j
  have hD_int (i : I) (j : J) (a : ι) : Integrable (fun g ↦ C i j a * D i j a g) μ :=
    ((integrable_const (Bnd a)).mono' (hD_cont i j a).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by rw [Real.norm_eq_abs]; exact hD_bdd i j a g)).const_mul _
  have hIBP (i : I) (j : J) (a : ι) : ∫ g, g a * jointMinMaxWeight α β (Z g) i j ∂μ =
      ∫ g, D i j a g ∂μ := by
    refine TauCeti.Probability.integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := 1) (B := Bnd a) (hw_cont i j) (hD_cont i j a) (fun g ↦ by
        rw [abs_of_nonneg (jointMinMaxWeight_nonneg α β (Z g) i j)]
        exact jointMinMaxWeight_le_one α β (Z g) i j) (hD_bdd i j a) (fun g t ↦ ?_)
    have hZ_der (i' : I) (j' : J) :
        HasDerivAt (fun u ↦ Z (Function.update g a u) i' j') (s * C i' j' a) t := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C i' j' a' * Function.update g a u a' =
          C i' j' a * u + ∑ a' ∈ Finset.univ.erase a, C i' j' a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C i' j' a' * Function.update g a u a')
          (C i' j' a) t := by
        simp_rw [hdecomp]; simpa using ((hasDerivAt_id t).const_mul (C i' j' a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C i' j' a' * g a')
      exact (hsum.const_mul s).add_const (y i' j')
    exact hasDerivAt_jointMinMaxWeight α hβ hZ_der i j
  rw [integral_sum₃ hfib, Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun a _ ↦ by rw [integral_const_mul, hIBP i j a, ← integral_const_mul],
    ← integral_sum₃ hD_int]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only [gmmQuadRHS, gmmQuadCross, gmmQuadSame]
  have hfactor (i : I) (j : J) (a : ι) : C i j a * D i j a g = s * (C i j a * (
      -α * (outerMinWeight α β (Z g) i * rowWeight β (Z g) i j) *
        ((∑ j' : J, rowWeight β (Z g) i j' * C i j' a) -
          ∑ i' : I, outerMinWeight α β (Z g) i' *
            ∑ j' : J, rowWeight β (Z g) i' j' * C i' j' a) +
      β * (outerMinWeight α β (Z g) i * rowWeight β (Z g) i j) *
        (C i j a - ∑ j' : J, rowWeight β (Z g) i j' * C i j' a))) := by
    dsimp only [D]
    have hM'_fac (i' : I) :
        ∑ j' : J, rowWeight β (Z g) i' j' * (s * C i' j' a) =
          s * ∑ j' : J, rowWeight β (Z g) i' j' * C i' j' a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hMbar_fac :
        ∑ i' : I, outerMinWeight α β (Z g) i' *
            (s * ∑ j' : J, rowWeight β (Z g) i' j' * C i' j' a) =
          s * ∑ i' : I, outerMinWeight α β (Z g) i' *
            ∑ j' : J, rowWeight β (Z g) i' j' * C i' j' a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hM'_fac]; rw [hMbar_fac]; ring
  simp_rw [hfactor, ← Finset.mul_sum]
  rw [sum_jointMinMaxWeight_deriv_identity (outerMinWeight α β (Z g)) (sum_gibbsWeight _ _)
    (rowWeight β (Z g)) (fun i ↦ sum_gibbsWeight _ _) α β C]; ring

private lemma integrable_gmmQuadRHS {Ω I J ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → I → J → ℝ}
    (hZ : ∀ i j, Continuous fun ω ↦ Z ω i j) (C : I → J → ι → ℝ) (s α β : ℝ) :
    Integrable (fun p ↦ gmmQuadRHS C (Z p) s α β) μ := by
  have hp (i : I) := continuous_gibbsWeight (β := β) (hZ i)
  have hq := continuous_gibbsWeight (β := α) (fun i' ↦ (continuous_logSumExp (β := β) (hZ i')).neg)
  have hcont : Continuous fun p ↦ gmmQuadRHS C (Z p) s α β := by
    refine (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum (Finset.univ.erase i) fun i' _ ↦ ((hq i).mul (hq i')).mul
        (continuous_finsetSum Finset.univ fun j _ ↦ continuous_finsetSum Finset.univ fun j' _ ↦
          ((hp i j).mul (hp i' j')).mul continuous_const))).add
      (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        ((continuous_const.mul (hq i)).add
          ((continuous_const.mul (hq i)).mul (continuous_const.sub (hq i)))).mul
          (continuous_finsetSum Finset.univ fun j _ ↦ continuous_finsetSum Finset.univ fun j' _ ↦
            ((hp i j).mul (hp i j')).mul continuous_const)))
  let B : ℝ := |(-α / 2) * s| * (∑ i : I, ∑ i' ∈ Finset.univ.erase i, ∑ j : J, ∑ j' : J,
      |∑ a : ι, (C i j a - C i' j' a) ^ 2|) +
    |(1 / 2) * s| * (|β| + |α|) * (∑ i : I, ∑ j : J, ∑ j' : J,
      |∑ a : ι, (C i j a - C i j' a) ^ 2|)
  refine (integrable_const B).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  dsimp only [gmmQuadRHS, gmmQuadCross, gmmQuadSame]
  have hprw (i i' : I) (j j' : J) (d : ℝ) :
      |rowWeight β (Z p) i j * rowWeight β (Z p) i' j' * d| ≤ |d| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_gibbsWeight_mul_le _ _ _ _ _ _)
  have hc1 : |(-α / 2) * s * ∑ i : I, ∑ i' ∈ Finset.univ.erase i,
        outerMinWeight α β (Z p) i * outerMinWeight α β (Z p) i' *
          ∑ j : J, ∑ j' : J, rowWeight β (Z p) i j * rowWeight β (Z p) i' j' *
            ∑ a : ι, (C i j a - C i' j' a) ^ 2| ≤
      |(-α / 2) * s| * ∑ i : I, ∑ i' ∈ Finset.univ.erase i, ∑ j : J, ∑ j' : J,
        |∑ a : ι, (C i j a - C i' j' a) ^ 2| := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i' _ ↦ ?_) (abs_nonneg _)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_gibbsWeight_mul_le _ _ _ _ _ _)).trans
      ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j' _ ↦ hprw i i' j j' _)
  have hs1 : |(1 / 2) * s * ∑ i : I, (β * outerMinWeight α β (Z p) i +
        α * outerMinWeight α β (Z p) i * (1 - outerMinWeight α β (Z p) i)) *
          ∑ j : J, ∑ j' : J, rowWeight β (Z p) i j * rowWeight β (Z p) i j' *
            ∑ a : ι, (C i j a - C i j' a) ^ 2| ≤
      |(1 / 2) * s| * (|β| + |α|) * ∑ i : I, ∑ j : J, ∑ j' : J,
        |∑ a : ι, (C i j a - C i j' a) ^ 2| := by
    rw [abs_mul, mul_assoc]; refine mul_le_mul_of_nonneg_left (by
      rw [Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      have hq0 := gibbsWeight_nonneg α (fun i'' ↦ -logSumExp β (Z p i'')) i
      have hq1 := gibbsWeight_le_one α (fun i'' ↦ -logSumExp β (Z p i'')) i
      have hcoef : |β * outerMinWeight α β (Z p) i +
          α * outerMinWeight α β (Z p) i * (1 - outerMinWeight α β (Z p) i)| ≤ |β| + |α| :=
        (abs_add_le _ _).trans <| add_le_add
          (by rw [abs_mul, abs_of_nonneg hq0]; exact mul_le_of_le_one_right (abs_nonneg _) hq1)
          (by rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hq1))]
              exact mul_le_of_le_one_right (abs_nonneg _)
                ((mul_le_of_le_one_left (sub_nonneg.mpr hq1) hq1).trans (by linarith)))
      exact mul_le_mul hcoef ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j' _ ↦
          hprw i i j j' _) (abs_nonneg _) (by positivity)) (abs_nonneg _)
  rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add hc1 hs1)

private lemma integral_minMaxSoftmax_le_of_sq_sub {I J ι₁ ι₂ : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hsame : ∀ i : I, ∀ j₁ j₂ : J,
      ∑ b : ι₂, (B i j₁ b - B i j₂ b) ^ 2 ≤ ∑ a : ι₁, (A i j₁ a - A i j₂ a) ^ 2)
    (hdiff : ∀ i₁ i₂ : I, i₁ ≠ i₂ → ∀ j₁ j₂ : J,
      ∑ a : ι₁, (A i₁ j₁ a - A i₂ j₂ a) ^ 2 ≤ ∑ b : ι₂, (B i₁ j₁ b - B i₂ j₂ b) ^ 2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ h, minMaxSoftmax α β (fun i j ↦ ∑ b : ι₂, B i j b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, minMaxSoftmax α β (fun i j ↦ ∑ a : ι₁, A i j a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → J → (ι₁ → ℝ) → ℝ := fun i j g ↦ ∑ a : ι₁, A i j a * g a
  let Y : I → J → (ι₂ → ℝ) → ℝ := fun i j h ↦ ∑ b : ι₂, B i j b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ :=
    fun θ p i j ↦ Real.cos θ * X i j p.1 + Real.sin θ * Y i j p.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, minMaxSoftmax α β (Z θ p) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) (i : I) (j : J) : Continuous (fun p ↦ Z θ p i j) := by
    dsimp [Z, X, Y]; fun_prop
  have hF_cont (θ : ℝ) : Continuous (fun p ↦ minMaxSoftmax α β (Z θ p)) :=
    (continuous_logSumExp fun i' ↦ (continuous_logSumExp (β := β) (hZ_cont θ i')).neg).neg
  have hw_cont (θ : ℝ) := continuous_jointMinMaxWeight (r := α) (β := β) (hZ_cont θ)
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, ∑ j : J, (|X i j p.1| + |Y i j p.2|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((integrable_abs_linear_pi_gmm (A i j)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gmm (B i j)).comp_snd (μ := μ₁))
  have hF_int (θ : ℝ) : Integrable (fun p ↦ minMaxSoftmax α β (Z θ p)) (μ₁.prod μ₂) := by
    refine (hbound_int.add (integrable_const
        (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)))).mono'
      (hF_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]; simp only [Pi.add_apply]
    refine (abs_minMaxSoftmax_le hα hβ (Z θ p)).trans (add_le_add ?_ le_rfl)
    refine (abs_inf'_sup'_le_sum_abs (Z θ p)).trans (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ (abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ))
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ))
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, ∑ j : J, jointMinMaxWeight α β (Z θ p) i j *
      (-Real.sin θ * X i j p.1 + Real.cos θ * Y i j p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) := continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ (hw_cont θ i j).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ hasDerivAt_minMaxSoftmax hα hβ fun i j ↦
        ((Real.hasDerivAt_cos t).mul_const (X i j p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y i j p.2)))).2
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [abs_mul, abs_of_nonneg (jointMinMaxWeight_nonneg α β (Z t p) i j)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (jointMinMaxWeight_le_one α β (Z t p) i j)).trans
      ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_neg]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one t))
      (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one t))
  have hderiv_nonpos (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : deriv φ θ ≤ 0 := by
    rw [(hderiv_φ θ).deriv]
    have hY_sum_int := integrable_sum_proj_gmm (hw_cont θ) B (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ p.2)
      (fun b ↦ (continuous_apply b).comp continuous_snd)
      fun b ↦ (integrable_abs_eval_pi_gmm b).comp_snd (μ := μ₁)
    have hX_sum_int := integrable_sum_proj_gmm (hw_cont θ) A (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ p.1)
      (fun a ↦ (continuous_apply a).comp continuous_fst)
      fun a ↦ (integrable_abs_eval_pi_gmm a).comp_fst (ν := μ₂)
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        Real.cos θ * (∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (p.2 b * jointMinMaxWeight α β (Z θ p) i j)) -
        Real.sin θ * (∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (p.1 a * jointMinMaxWeight α β (Z θ p) i j)) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hY_all_int := integrable_gmmQuadRHS (μ := μ₁.prod μ₂) (hZ_cont θ) B
      (Real.cos θ * Real.sin θ) α β
    have hX_all_int := integrable_gmmQuadRHS (μ := μ₁.prod μ₂) (hZ_cont θ) A
      (Real.sin θ * Real.cos θ) α β
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ j : J, ∑ b : ι₂,
          B i j b * (p.2 b * jointMinMaxWeight α β (Z θ p) i j) ∂(μ₁.prod μ₂) =
        ∫ p, gmmQuadRHS B (Z θ p) (Real.cos θ * Real.sin θ) α β ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul, integral_prod _ hY_all_int]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_minMaxSoftmax_ibp_factor B (fun i j ↦ Real.cos θ * X i j g)
        (Real.sin θ) α β hβ
      have hZeq (h : ι₂ → ℝ) : (fun i j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) +
          Real.cos θ * X i j g) = Z θ (g, h) := by funext i j; simp [Z, Y, add_comm]
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [gmmQuadRHS]; ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ j : J, ∑ a : ι₁,
          A i j a * (p.1 a * jointMinMaxWeight α β (Z θ p) i j) ∂(μ₁.prod μ₂) =
        ∫ p, gmmQuadRHS A (Z θ p) (Real.sin θ * Real.cos θ) α β ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul, integral_prod_symm _ hX_all_int]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_minMaxSoftmax_ibp_factor A (fun i j ↦ Real.sin θ * Y i j h)
        (Real.cos θ) α β hβ
      have hZeq (g : ι₁ → ℝ) : (fun i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) +
          Real.sin θ * Y i j h) = Z θ (g, h) := rfl
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [gmmQuadRHS]; ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub hY_all_int hX_all_int]
    refine integral_nonpos fun p ↦ ?_
    change gmmQuadRHS B (Z θ p) (Real.cos θ * Real.sin θ) α β -
      gmmQuadRHS A (Z θ p) (Real.sin θ * Real.cos θ) α β ≤ 0; rw [sub_nonpos]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hcross_le : gmmQuadCross A (Z θ p) α β ≤ gmmQuadCross B (Z θ p) α β :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' hi' ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦
          mul_le_mul_of_nonneg_left (hdiff i i' (Finset.ne_of_mem_erase hi').symm j j')
            (mul_nonneg (gibbsWeight_nonneg _ _ _) (gibbsWeight_nonneg _ _ _)))
          (mul_nonneg (gibbsWeight_nonneg _ _ _) (gibbsWeight_nonneg _ _ _))
    have hsame_le : gmmQuadSame B (Z θ p) α β ≤ gmmQuadSame A (Z θ p) α β :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦
          mul_le_mul_of_nonneg_left (hsame i j j')
            (mul_nonneg (gibbsWeight_nonneg _ _ _) (gibbsWeight_nonneg _ _ _)))
        (add_nonneg (mul_nonneg hβ.le (gibbsWeight_nonneg _ _ _))
          (mul_nonneg (mul_nonneg hα.le (gibbsWeight_nonneg _ _ _))
            (sub_nonneg.mpr (gibbsWeight_le_one _ _ _))))
    dsimp only [gmmQuadRHS]; nlinarith [mul_nonneg hsin hcos,
      show 0 ≤ (α / 2) * (Real.sin θ * Real.cos θ) by positivity,
      show 0 ≤ (1 / 2 : ℝ) * (Real.sin θ * Real.cos θ) by positivity]
  have hanti : AntitoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonpos θ (interior_subset hθ))
  have hle := hanti ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, minMaxSoftmax α β (fun i j ↦ X i j g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, minMaxSoftmax α β (fun i j ↦ Y i j h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at hle

end GordonQuadraticAndIBP

/-! ### 3. Gordon's Min-Max Comparison Theorem and Smooth Concentration -/

section GordonMinMax

private lemma integrable_inf'_sup'_linear_pi_gmm {I J ι : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι] (C : I → J → ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_abs_linear_pi_gmm (C i j)).mono'
    (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_inf'_sup'_le_sum_abs fun i j ↦ ∑ a : ι, C i j a * x a)

private lemma integrable_minMaxSoftmax_linear_pi_gmm {I J ι : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x : ι → ℝ ↦ minMaxSoftmax α β fun i j ↦ ∑ a : ι, C i j a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  (((integrable_inf'_sup'_linear_pi_gmm C).abs).add
      (integrable_const (α⁻¹ * Real.log (Fintype.card I) +
        β⁻¹ * Real.log (Fintype.card J)))).mono'
    ((continuous_logSumExp fun i' ↦ (continuous_logSumExp (β := β) (fun j' ↦ by
      fun_prop : ∀ j', Continuous fun x : ι → ℝ ↦
        ∑ a : ι, C i' j' a * x a)).neg).neg).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_minMaxSoftmax_le hα hβ fun i j ↦ ∑ a : ι, C i j a * x a)

/-- **Gordon's min-max Gaussian comparison theorem (finite index sets, product Gaussian form).**
Let `X_{i,j} = ∑ a, A i j a * g a` and `Y_{i,j} = ∑ b, B i j b * h b` be centered Gaussian
families on finite nonempty index sets `I` and `J` satisfying the same-row increment domination
`𝔼[(Y_{i,j₁} - Y_{i,j₂})²] ≤ 𝔼[(X_{i,j₁} - X_{i,j₂})²]` and the cross-row increment domination
`𝔼[(X_{i₁,j₁} - X_{i₂,j₂})²] ≤ 𝔼[(Y_{i₁,j₁} - Y_{i₂,j₂})²]` (`i₁ ≠ i₂`). Then
`𝔼[min_i max_j Y_{i,j}] ≤ 𝔼[min_i max_j X_{i,j}]`. -/
theorem gordon_minmax_le {I J ι₁ ι₂ : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ)
    (hsame : ∀ i : I, ∀ j₁ j₂ : J,
      ∑ b : ι₂, (B i j₁ b - B i j₂ b) ^ 2 ≤ ∑ a : ι₁, (A i j₁ a - A i j₂ a) ^ 2)
    (hdiff : ∀ i₁ i₂ : I, i₁ ≠ i₂ → ∀ j₁ j₂ : J,
      ∑ a : ι₁, (A i₁ j₁ a - A i₂ j₂ a) ^ 2 ≤ ∑ b : ι₂, (B i₁ j₁ b - B i₂ j₂ b) ^ 2) :
    ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hX_int := integrable_inf'_sup'_linear_pi_gmm A
  have hY_int := integrable_inf'_sup'_linear_pi_gmm B
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set cI : ℝ := Real.log (Fintype.card I); set cJ : ℝ := Real.log (Fintype.card J)
  have hcI : 0 ≤ cI := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  have hcJ : 0 ≤ cJ := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))
  set α : ℝ := (cI + 1) / (ε / 2); have hα : 0 < α := by positivity
  set β : ℝ := (cJ + 1) / (ε / 2); have hβ : 0 < β := by positivity
  have h1 : (∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b) ∂μ₂) -
        α⁻¹ * cI ≤
      ∫ h, minMaxSoftmax α β (fun i j ↦ ∑ b : ι₂, B i j b * h b) ∂μ₂ := by
    rw [show _ - α⁻¹ * cI = ∫ h, ((Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b) - α⁻¹ * cI) ∂μ₂
      by rw [integral_sub hY_int (integrable_const _), integral_const, probReal_univ, one_smul]]
    exact integral_mono (hY_int.sub (integrable_const _))
      (integrable_minMaxSoftmax_linear_pi_gmm B hα hβ)
      fun _ ↦ inf'_sup'_sub_le_minMaxSoftmax hα hβ _
  have h2 : ∫ g, minMaxSoftmax α β (fun i j ↦ ∑ a : ι₁, A i j a * g a) ∂μ₁ ≤
      (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a) ∂μ₁) +
        β⁻¹ * cJ := by
    rw [show _ + β⁻¹ * cJ = ∫ g, ((Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a) + β⁻¹ * cJ) ∂μ₁
      by rw [integral_add hX_int (integrable_const _), integral_const, probReal_univ, one_smul]]
    exact integral_mono (integrable_minMaxSoftmax_linear_pi_gmm A hα hβ)
      (hX_int.add (integrable_const _)) fun _ ↦ minMaxSoftmax_le_inf'_sup'_add hα hβ _
  have hαI : α⁻¹ * cI ≤ ε / 2 := by
    rw [show α⁻¹ * cI = (ε / 2) * (cI / (cI + 1)) by dsimp only [α]; field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have hβJ : β⁻¹ * cJ ≤ ε / 2 := by
    rw [show β⁻¹ * cJ = (ε / 2) * (cJ / (cJ + 1)) by dsimp only [β]; field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  linarith [integral_minMaxSoftmax_le_of_sq_sub A B hsame hdiff hα hβ]

/-- **Gordon's min-max Gaussian comparison theorem (Euclidean inner-product form).**
For finite families `A : I → J → EuclideanSpace ℝ ι₁` and `B : I → J → EuclideanSpace ℝ ι₂`
satisfying `‖B i j₁ - B i j₂‖² ≤ ‖A i j₁ - A i j₂‖²` for each `i` and
`‖A i₁ j₁ - A i₂ j₂‖² ≤ ‖B i₁ j₁ - B i₂ j₂‖²` for `i₁ ≠ i₂`,
`𝔼_{h ~ N(0, I)}[min_i max_j ⟪B i j, h⟫] ≤ 𝔼_{g ~ N(0, I)}[min_i max_j ⟪A i j, g⟫]`. -/
theorem gordon_minmax_inner_le {I J ι₁ ι₂ : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι₁] [Fintype ι₂]
    (A : I → J → EuclideanSpace ℝ ι₁) (B : I → J → EuclideanSpace ℝ ι₂)
    (hsame : ∀ i : I, ∀ j₁ j₂ : J, ‖B i j₁ - B i j₂‖ ^ 2 ≤ ‖A i j₁ - A i j₂‖ ^ 2)
    (hdiff : ∀ i₁ i₂ : I, i₁ ≠ i₂ → ∀ j₁ j₂ : J,
      ‖A i₁ j₁ - A i₂ j₂‖ ^ 2 ≤ ‖B i₁ j₁ - B i₂ j₂‖ ^ 2) :
    ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪B i j, h⟫)
        ∂stdGaussian (EuclideanSpace ℝ ι₂) ≤
      ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪A i j, g⟫)
        ∂stdGaussian (EuclideanSpace ℝ ι₁) := by
  have hnorm₁ (v : EuclideanSpace ℝ ι₁) : ‖v‖ ^ 2 = ∑ a : ι₁, v.ofLp a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm₂ (v : EuclideanSpace ℝ ι₂) : ‖v‖ ^ 2 = ∑ b : ι₂, v.ofLp b ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have hcmp := gordon_minmax_le (fun i j a ↦ (A i j).ofLp a) (fun i j b ↦ (B i j).ofLp b)
    (fun i j₁ j₂ ↦ by
      have h := hsame i j₁ j₂; rw [hnorm₁, hnorm₂] at h; simpa only [PiLp.sub_apply] using h)
    (fun i₁ i₂ hi j₁ j₂ ↦ by
      have h := hdiff i₁ i₂ hi j₁ j₂; rw [hnorm₁, hnorm₂] at h
      simpa only [PiLp.sub_apply] using h)
  have hinner₁ (x : ι₁ → ℝ) (i : I) (j : J) :
      ∑ a : ι₁, (A i j).ofLp a * x a = ⟪A i j, WithLp.toLp 2 x⟫ := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hinner₂ (y : ι₂ → ℝ) (i : I) (j : J) :
      ∑ b : ι₂, (B i j).ofLp b * y b = ⟪B i j, WithLp.toLp 2 y⟫ := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hcont₁ : Continuous (fun g : EuclideanSpace ℝ ι₁ ↦ Finset.univ.inf' Finset.univ_nonempty
      fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪A i j, g⟫) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  have hcont₂ : Continuous (fun h : EuclideanSpace ℝ ι₂ ↦ Finset.univ.inf' Finset.univ_nonempty
      fun i ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪B i j, h⟫) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  rw [← map_pi_eq_stdGaussian (ι := ι₂), integral_map (by fun_prop) hcont₂.aestronglyMeasurable,
    ← map_pi_eq_stdGaussian (ι := ι₁), integral_map (by fun_prop) hcont₁.aestronglyMeasurable]
  simpa only [Function.comp_def, hinner₁, hinner₂] using hcmp

/-- **Borell–TIS sub-Gaussian concentration for finite min-max Gaussian linear observables.**
For any finite nonempty index sets `I`, `J` and family `A : I → J → E` on a finite-dimensional
real inner product space `E` with `‖A i j‖ ≤ σ`, the centered min-max observable
`g ↦ min_i max_j ⟪A i j, g⟫ - 𝔼[min_i max_j ⟪A i j, ·⟫]` is `(π² / 4 * σ²)`-sub-Gaussian
under `stdGaussian E`. -/
theorem hasSubgaussianMGF_inf_sup_inner_sub_integral {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (A : I → J → E) {σ : ℝ≥0} (hσ : ∀ i j, ‖A i j‖ ≤ σ) :
    let φ : E → ℝ := fun g ↦
      Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪A i j, g⟫
    HasSubgaussianMGF (fun g ↦ φ g - ∫ y, φ y ∂stdGaussian E)
      (NNReal.pi ^ 2 / 4 * σ ^ 2) (stdGaussian E) := by
  classical
  intro φ
  let F : ℝ → ℝ → E → ℝ := fun α β g ↦ minMaxSoftmax α β (fun i j ↦ ⟪A i j, g⟫)
  have hF_cd (α β : ℝ) : ContDiff ℝ 1 (F α β) :=
    (contDiff_logSumExp fun i ↦
      (contDiff_logSumExp fun j ↦ (innerSL ℝ (A i j)).contDiff).neg).neg
  have hF_norm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : E) : ‖fderiv ℝ (F α β) g‖ ≤ σ := by
    let z : I → J → ℝ := fun i j ↦ ⟪A i j, g⟫
    have hfd : HasFDerivAt (F α β)
        (∑ i : I, ∑ j : J, (jointMinMaxWeight α β z i j) • innerSL ℝ (A i j)) g := by
      have h1 := (hasFDerivAt_logSumExp hα (x := g) fun i ↦
        (hasFDerivAt_logSumExp hβ (x := g) fun j ↦
          (innerSL ℝ (A i j)).hasFDerivAt).fun_neg).fun_neg
      refine h1.congr_fderiv ?_; dsimp only [z]
      simp only [Finset.smul_sum, smul_neg, neg_neg, Finset.sum_neg_distrib, smul_smul]; rfl
    rw [hfd.fderiv]
    calc ‖∑ i : I, ∑ j : J, (jointMinMaxWeight α β z i j) • innerSL ℝ (A i j)‖
        ≤ ∑ i : I, ∑ j : J, jointMinMaxWeight α β z i j * (σ : ℝ) :=
          (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
              have hw0 := jointMinMaxWeight_nonneg α β z i j
              rw [norm_smul, Real.norm_of_nonneg hw0, innerSL_apply_norm]
              exact mul_le_mul_of_nonneg_left (hσ i j) hw0
      _ = σ := by simp_rw [← Finset.sum_mul, sum_jointMinMaxWeight, one_mul]
  have hsub_αβ : ∀ α β : ℝ, 0 < α → 0 < β →
      HasSubgaussianMGF (fun g ↦ F α β g - ∫ y, F α β y ∂stdGaussian E)
        (NNReal.pi ^ 2 / 4 * σ ^ 2) (stdGaussian E) := fun α β hα hβ ↦
    TauCeti.Probability.hasSubgaussianMGF_stdGaussian_sub_integral (hF_cd α β) (hF_norm hα hβ)
  have hφ_int : Integrable φ (stdGaussian E) := by
    have hinner (x : E) : Integrable (fun g ↦ ⟪x, g⟫) (stdGaussian E) :=
      (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ x) 1 (by simp)).integrable le_rfl
    refine (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hinner (A i j)).abs).mono'
      (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
        Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
          by fun_prop).aestronglyMeasurable (ae_of_all _ fun g ↦ by
            rw [Real.norm_eq_abs]; exact abs_inf'_sup'_le_sum_abs fun i j ↦ ⟪A i j, g⟫)
  have hF_int {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : Integrable (F α β) (stdGaussian E) :=
    (hφ_int.abs.add (integrable_const
        (α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)))).mono'
      (hF_cd α β).continuous.aestronglyMeasurable (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs]; exact abs_minMaxSoftmax_le hα hβ fun i j ↦ ⟪A i j, g⟫)
  let err : ℝ → ℝ → ℝ := fun α β ↦
    α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)
  have hpt_exp : ∀ α β : ℝ, 0 < α → 0 < β → ∀ t : ℝ, ∀ g : E,
      Real.exp (t * (φ g - ∫ y, φ y ∂stdGaussian E)) ≤
        Real.exp (|t| * (2 * err α β)) *
          Real.exp (t * (F α β g - ∫ y, F α β y ∂stdGaussian E)) := fun α β hα hβ t g ↦ by
    have hlo : (∫ y, φ y ∂stdGaussian E) - α⁻¹ * Real.log (Fintype.card I) ≤
        ∫ y, F α β y ∂stdGaussian E := by
      rw [show _ - α⁻¹ * Real.log (Fintype.card I) =
        ∫ y, (φ y - α⁻¹ * Real.log (Fintype.card I)) ∂stdGaussian E by
        rw [integral_sub hφ_int (integrable_const _), integral_const, probReal_univ, one_smul]]
      exact integral_mono (hφ_int.sub (integrable_const _)) (hF_int hα hβ)
        fun y ↦ inf'_sup'_sub_le_minMaxSoftmax hα hβ _
    have hhi : ∫ y, F α β y ∂stdGaussian E ≤
        (∫ y, φ y ∂stdGaussian E) + β⁻¹ * Real.log (Fintype.card J) := by
      rw [show _ + β⁻¹ * Real.log (Fintype.card J) =
        ∫ y, (φ y + β⁻¹ * Real.log (Fintype.card J)) ∂stdGaussian E by
        rw [integral_add hφ_int (integrable_const _), integral_const, probReal_univ, one_smul]]
      exact integral_mono (hF_int hα hβ) (hφ_int.add (integrable_const _))
        fun y ↦ minMaxSoftmax_le_inf'_sup'_add hα hβ _
    have hcI : 0 ≤ α⁻¹ * Real.log (Fintype.card I) := mul_nonneg (inv_nonneg.mpr hα.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
    have hcJ : 0 ≤ β⁻¹ * Real.log (Fintype.card J) := mul_nonneg (inv_nonneg.mpr hβ.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J)))
    have habs : |(φ g - ∫ y, φ y ∂stdGaussian E) - (F α β g - ∫ y, F α β y ∂stdGaussian E)| ≤
        2 * err α β := abs_le.mpr
      ⟨by linarith [minMaxSoftmax_le_inf'_sup'_add hα hβ (fun i j ↦ ⟪A i j, g⟫)],
       by linarith [inf'_sup'_sub_le_minMaxSoftmax hα hβ (fun i j ↦ ⟪A i j, g⟫)]⟩
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hmul := (le_abs_self (t * ((φ g - ∫ y, φ y ∂stdGaussian E) -
      (F α β g - ∫ y, F α β y ∂stdGaussian E)))).trans <|
        abs_mul t _ ▸ mul_le_mul_of_nonneg_left habs (abs_nonneg t)
    linarith
  have hexp_int (t : ℝ) :
      Integrable (fun g ↦ Real.exp (t * (φ g - ∫ y, φ y ∂stdGaussian E))) (stdGaussian E) :=
    (((hsub_αβ 1 1 zero_lt_one zero_lt_one).integrable_exp_mul t).const_mul _).mono'
      (Real.continuous_exp.comp (continuous_const.mul <|
        (Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
          Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop).sub
          continuous_const)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt_exp 1 1 zero_lt_one zero_lt_one t g)
  refine ⟨hexp_int, fun t ↦ ?_⟩
  set c : ℝ := ((NNReal.pi ^ 2 / 4 * σ ^ 2 : ℝ≥0) : ℝ) * t ^ 2 / 2
  refine ge_of_tendsto' (by
    have hlim : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ * Real.log (Fintype.card I) +
          (n + 1 : ℝ)⁻¹ * Real.log (Fintype.card J))) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
          (Real.log (Fintype.card I))).add
        ((tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const
            (Real.log (Fintype.card J)))
    simpa [err] using (Real.continuous_exp.continuousAt.tendsto.comp
      ((hlim.const_mul 2).const_mul |t|)).mul_const (Real.exp c) :
    Filter.Tendsto (fun n : ℕ ↦ Real.exp (|t| * (2 * err (n + 1) (n + 1))) * Real.exp c)
      Filter.atTop (𝓝 (Real.exp c))) fun n ↦ ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine (show mgf (fun g ↦ φ g - ∫ y, φ y ∂stdGaussian E) (stdGaussian E) t ≤
      Real.exp (|t| * (2 * err (n + 1) (n + 1))) *
        mgf (fun g ↦ F (n + 1) (n + 1) g - ∫ y, F (n + 1) (n + 1) y ∂stdGaussian E)
          (stdGaussian E) t by
    rw [mgf, mgf, ← integral_const_mul]
    exact integral_mono (hexp_int t)
      (((hsub_αβ (n + 1) (n + 1) hn hn).integrable_exp_mul t).const_mul _)
      (hpt_exp (n + 1) (n + 1) hn hn t)).trans
    (mul_le_mul_of_nonneg_left ((hsub_αβ (n + 1) (n + 1) hn hn).mgf_le t) (Real.exp_pos _).le)

end GordonMinMax

/-! ### 4. Boundary and Strict-Separation Witnesses -/

section Witnesses

/-- **Boundary witness (`I = Fin 1, J = Fin 1`)**: for any single Gaussian linear observable
`⟪a, g⟫`, Gordon's min-max expectation equals `0`. -/
theorem gordon_minmax_singleton_eq {ι : Type*} [Fintype ι] (a : EuclideanSpace ℝ ι) :
    ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ ⟪a, g⟫)
      ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
  have hfn : (fun g : EuclideanSpace ℝ ι ↦
      Finset.univ.inf' Finset.univ_nonempty fun _ : Fin 1 ↦
        Finset.univ.sup' Finset.univ_nonempty fun _ : Fin 1 ↦ ⟪a, g⟫) =
      fun g ↦ innerSL ℝ a g := by funext g; simp
  rw [hfn, IsGaussian.integral_dual (innerSL ℝ a), integral_id_stdGaussian, map_zero]

/-- **Strict separation witness for Gordon's min-max comparison**:
on `I = Fin 2, J = Fin 1` and `EuclideanSpace ℝ (Fin 2)` with `A i 0 = e₀` and `B i 0 = eᵢ`,
all cross-row and same-row increment conditions hold while
`𝔼[min_i ⟪B i 0, h⟫] = -1 / √π < 0 = 𝔼[min_i ⟪A i 0, g⟫]`. -/
theorem exists_gordon_minmax_strict_separation :
    ∃ (A B : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, ∀ j₁ j₂ : Fin 1, ‖B i j₁ - B i j₂‖ ^ 2 ≤ ‖A i j₁ - A i j₂‖ ^ 2) ∧
      (∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin 1,
        ‖A i₁ j₁ - A i₂ j₂‖ ^ 2 ≤ ‖B i₁ j₁ - B i₂ j₂‖ ^ 2) ∧
      ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪B i j, h⟫)
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) <
      ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
          Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪A i j, g⟫)
        ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ e0
  let B : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun i _ ↦ if i = 0 then e0 else e1
  refine ⟨A, B, fun i j₁ j₂ ↦ by fin_cases j₁; fin_cases j₂; simp [A, B],
    fun _ _ _ _ _ ↦ by simp [A], ?_⟩
  have hA_eq : ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪A i j, g⟫)
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = 0 := by
    have hfn : (fun g : EuclideanSpace ℝ (Fin 2) ↦ Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin 2 ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin 1 ↦ ⟪A i j, g⟫) =
        fun g ↦ innerSL ℝ e0 g := by funext g; simp [A]
    rw [hfn, IsGaussian.integral_dual (innerSL ℝ e0), integral_id_stdGaussian, map_zero]
  have hB_eq : ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪B i j, h⟫)
      ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = -1 / Real.sqrt Real.pi := by
    have hfn : (fun h : EuclideanSpace ℝ (Fin 2) ↦ Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin 2 ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin 1 ↦ ⟪B i j, h⟫) =
        fun h ↦ (h.ofLp 0 + h.ofLp 1) / 2 - |h.ofLp 0 - h.ofLp 1| / 2 := by
      funext h
      have hB0 : ⟪B 0 0, h⟫ = h.ofLp 0 := by simp [B, e0, EuclideanSpace.inner_single_left]
      have hB1 : ⟪B 1 0, h⟫ = h.ofLp 1 := by simp [B, e1, EuclideanSpace.inner_single_left]
      have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : Fin 2 ↦ ⟪B i 0, h⟫) =
          min (h.ofLp 0) (h.ofLp 1) := le_antisymm (le_min (by simp [hB0]) (by simp [hB1]))
        (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp [hB0, hB1])
      have hmin (x y : ℝ) : min x y = (x + y) / 2 - |x - y| / 2 := by
        rcases le_total x y with hxy | hxy
        · rw [min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
        · rw [min_eq_right hxy, abs_of_nonneg (sub_nonneg.mpr hxy)]; ring
      simpa [hinf, Finset.sup'_singleton] using hmin (h.ofLp 0) (h.ofLp 1)
    have hmp : MeasurePreserving (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 x)
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    rw [hfn, ← hmp.map_eq, integral_map (by fun_prop) (by fun_prop)]
    set μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    have hd_law : HasLaw (fun x : Fin 2 → ℝ ↦ x 0 - x 1) (gaussianReal 0 2) μ := by
      have h0 := (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).hasLaw
      have h1 : HasLaw (fun x : Fin 2 → ℝ ↦ -(x 1)) (gaussianReal 0 1) μ := by
        convert ProbabilityTheory.gaussianReal_neg
          (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 1).hasLaw using 1; simp
      have hind := ((iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1)
        (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).indepFun
          (by decide : (0 : Fin 2) ≠ 1)).comp measurable_id measurable_neg
      refine ⟨by fun_prop, ?_⟩
      simpa [sub_eq_add_neg, Pi.add_def, one_add_one_eq_two] using
        gaussianReal_add_gaussianReal_of_indepFun hind h0 h1
    have hd_abs : ∫ x : Fin 2 → ℝ, |x 0 - x 1| ∂μ = 2 / Real.sqrt Real.pi := by
      rw [show (fun x : Fin 2 → ℝ ↦ |x 0 - x 1|) = (fun t : ℝ ↦ |t|) ∘ (fun x ↦ x 0 - x 1)
        from rfl, hd_law.integral_comp (by fun_prop),
        TauCeti.Probability.integral_abs_gaussianReal (2 : ℝ≥0)]
      simp only [NNReal.coe_ofNat]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul_self zero_le_two]
    have hmean (i : Fin 2) : ∫ x : Fin 2 → ℝ, x i ∂μ = 0 := by
      have hi := (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).hasLaw
      simpa using hi.integral_comp (by fun_prop : Continuous (id : ℝ → ℝ)).aestronglyMeasurable
    have hint (i : Fin 2) : Integrable (fun x : Fin 2 → ℝ ↦ x i) μ :=
      ((measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).integrable_comp
        continuous_id.aestronglyMeasurable).mpr ((memLp_id_gaussianReal 1).integrable le_rfl)
    calc ∫ x : Fin 2 → ℝ, ((x 0 + x 1) / 2 - |x 0 - x 1| / 2) ∂μ
        = (∫ x : Fin 2 → ℝ, (x 0 + x 1) / 2 ∂μ) - ∫ x : Fin 2 → ℝ, |x 0 - x 1| / 2 ∂μ :=
          integral_sub (((hint 0).add (hint 1)).div_const 2)
            (((hint 0).sub (hint 1)).abs.div_const 2)
      _ = ((∫ x : Fin 2 → ℝ, x 0 ∂μ + ∫ x : Fin 2 → ℝ, x 1 ∂μ) / 2) -
            (∫ x : Fin 2 → ℝ, |x 0 - x 1| ∂μ) / 2 := by
          rw [integral_div, integral_add (hint 0) (hint 1), integral_div]
      _ = -1 / Real.sqrt Real.pi := by rw [hmean 0, hmean 1, hd_abs]; ring
  rw [hA_eq, hB_eq]; exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)

end Witnesses

end ProbabilityTheory
