module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Kahane–Gordon Gaussian Minimax Comparison

Smooth softmin–softmax Gaussian interpolation and integration by parts, smooth test-function
Gaussian comparison, and the finite-index Kahane–Gordon Gaussian minimax expectation inequality.

## Main declarations

* Smooth softmin–softmax definitions: `ProbabilityTheory.gordonSoftmax`,
  `ProbabilityTheory.gordonSoftmin`.
* Smooth Gaussian comparison: `ProbabilityTheory.kahane_gordon_smooth_integral_le`,
  `ProbabilityTheory.kahane_gordon_integral_le_of_cov_le`.
* Finite-index Kahane–Gordon expectation minimax: `ProbabilityTheory.gordon_minimax_integral_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal

namespace ProbabilityTheory

/-! ### 1. Softmin–softmax smoothing, weights, and derivatives -/

section SmoothMinimax

/-- Log-sum-exp smooth maximum `β⁻¹ log (∑ j, exp (β w j))` on a finite index type. -/
def gordonSoftmax {J : Type*} [Fintype J] (β : ℝ) (w : J → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ j : J, Real.exp (β * w j))

/-- Definitional unfolding of `gordonSoftmax`. -/
theorem gordonSoftmax_def {J : Type*} [Fintype J] (β : ℝ) (w : J → ℝ) :
    gordonSoftmax β w = β⁻¹ * Real.log (∑ j : J, Real.exp (β * w j)) := by rfl

/-- Log-sum-exp smooth minimum `-α⁻¹ log (∑ i, exp (-α u i))` on a finite index type. -/
def gordonSoftmin {I : Type*} [Fintype I] (α : ℝ) (u : I → ℝ) : ℝ :=
  -gordonSoftmax α (fun i ↦ -u i)

/-- Definitional unfolding of `gordonSoftmin`. -/
theorem gordonSoftmin_def {I : Type*} [Fintype I] (α : ℝ) (u : I → ℝ) :
    gordonSoftmin α u = -gordonSoftmax α (fun i ↦ -u i) := by rfl

private def softmaxWt {J : Type*} [Fintype J] (β : ℝ) (w : J → ℝ) (j : J) : ℝ :=
  Real.exp (β * w j) / ∑ k : J, Real.exp (β * w k)

private def softminWt {I : Type*} [Fintype I] (α : ℝ) (u : I → ℝ) (i : I) : ℝ :=
  softmaxWt α (fun k ↦ -u k) i

private lemma sum_exp_pos {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (w : J → ℝ) :
    0 < ∑ j : J, Real.exp (β * w j) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma softmaxWt_nonneg {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (w : J → ℝ) (j : J) :
    0 ≤ softmaxWt β w j :=
  div_nonneg (Real.exp_pos _).le (sum_exp_pos β w).le

private lemma softmaxWt_le_one {J : Type*} [Fintype J] [Nonempty J] (β : ℝ) (w : J → ℝ) (j : J) :
    softmaxWt β w j ≤ 1 :=
  (div_le_one (sum_exp_pos β w)).mpr (Finset.single_le_sum (f := fun k ↦ Real.exp (β * w k))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j))

private lemma softminWt_nonneg {I : Type*} [Fintype I] [Nonempty I] (α : ℝ) (u : I → ℝ) (i : I) :
    0 ≤ softminWt α u i :=
  softmaxWt_nonneg α _ i

private lemma softminWt_le_one {I : Type*} [Fintype I] [Nonempty I] (α : ℝ) (u : I → ℝ) (i : I) :
    softminWt α u i ≤ 1 :=
  softmaxWt_le_one α _ i

private lemma continuous_sum_univ {α I : Type*} [TopologicalSpace α] [Fintype I]
    {f : I → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : I, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

private lemma continuous_gordonSoftmax {α J : Type*} [TopologicalSpace α] [Fintype J] [Nonempty J]
    {w : α → J → ℝ} (hw : ∀ j, Continuous fun x ↦ w x j) (β : ℝ) :
    Continuous fun x ↦ gordonSoftmax β (w x) :=
  continuous_const.mul (Continuous.log (continuous_sum_univ fun j ↦
    Real.continuous_exp.comp (continuous_const.mul (hw j))) fun _ ↦ (sum_exp_pos _ _).ne')

private lemma continuous_gordonSoftmin {α I : Type*} [TopologicalSpace α] [Fintype I] [Nonempty I]
    {u : α → I → ℝ} (hu : ∀ i, Continuous fun x ↦ u x i) (α' : ℝ) :
    Continuous fun x ↦ gordonSoftmin α' (u x) :=
  (continuous_gordonSoftmax (fun i ↦ (hu i).neg) α').neg

private lemma continuous_softmaxWt {α J : Type*} [TopologicalSpace α] [Fintype J] [Nonempty J]
    {w : α → J → ℝ} (hw : ∀ j, Continuous fun x ↦ w x j) (β : ℝ) (j : J) :
    Continuous fun x ↦ softmaxWt β (w x) j :=
  (Real.continuous_exp.comp (continuous_const.mul (hw j))).div
    (continuous_sum_univ fun k ↦ Real.continuous_exp.comp (continuous_const.mul (hw k)))
    fun _ ↦ (sum_exp_pos _ _).ne'

private lemma continuous_softminWt {α I : Type*} [TopologicalSpace α] [Fintype I] [Nonempty I]
    {u : α → I → ℝ} (hu : ∀ i, Continuous fun x ↦ u x i) (α' : ℝ) (i : I) :
    Continuous fun x ↦ softminWt α' (u x) i :=
  continuous_softmaxWt (fun k ↦ (hu k).neg) α' i

private lemma sup'_le_gordonSoftmax {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (w : J → ℝ) : Finset.univ.sup' Finset.univ_nonempty w ≤ gordonSoftmax β w := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  have hlog : β * w j₀ ≤ Real.log (∑ j : J, Real.exp (β * w j)) := by
    rw [← Real.log_exp (β * w j₀)]
    exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (f := fun k ↦ Real.exp (β * w k))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀))
  rw [hj₀, gordonSoftmax, mul_comm β⁻¹]; exact (le_mul_inv_iff₀ hβ).mpr (by linarith)

private lemma gordonSoftmax_le_sup'_add {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    (w : J → ℝ) :
    gordonSoftmax β w ≤
      Finset.univ.sup' Finset.univ_nonempty w + β⁻¹ * Real.log (Fintype.card J) := by
  set M := Finset.univ.sup' Finset.univ_nonempty w
  have hsum : ∑ j : J, Real.exp (β * w j) ≤ (Fintype.card J : ℝ) * Real.exp (β * M) := by
    calc ∑ j : J, Real.exp (β * w j) ≤ ∑ _ : J, Real.exp (β * M) := Finset.sum_le_sum fun j _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.le_sup' w (Finset.mem_univ j)) hβ.le)
      _ = (Fintype.card J : ℝ) * Real.exp (β * M) := by simp
  have hcard : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (∑ j : J, Real.exp (β * w j)) ≤ Real.log (Fintype.card J) + β * M :=
    (Real.log_le_log (sum_exp_pos β w) hsum).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [gordonSoftmax]
  calc β⁻¹ * Real.log (∑ j : J, Real.exp (β * w j)) ≤ β⁻¹ * (Real.log (Fintype.card J) + β * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    _ = M + β⁻¹ * Real.log (Fintype.card J) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm]

private lemma sup'_neg_eq_neg_inf' {I : Type*} [Fintype I] [Nonempty I] (u : I → ℝ) :
    (Finset.univ.sup' Finset.univ_nonempty fun i : I ↦ -u i) =
      -(Finset.univ.inf' Finset.univ_nonempty u) := by
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      neg_le_neg (Finset.inf'_le u (Finset.mem_univ i))
  · rw [neg_le]; exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      neg_le.mp (Finset.le_sup' (fun k : I ↦ -u k) (Finset.mem_univ i))

private lemma gordonSoftmin_le_inf' {I : Type*} [Fintype I] [Nonempty I] {α : ℝ} (hα : 0 < α)
    (u : I → ℝ) : gordonSoftmin α u ≤ Finset.univ.inf' Finset.univ_nonempty u := by
  have h := sup'_le_gordonSoftmax hα (fun i ↦ -u i)
  rw [sup'_neg_eq_neg_inf'] at h; rw [gordonSoftmin]; linarith

private lemma inf'_sub_le_gordonSoftmin {I : Type*} [Fintype I] [Nonempty I] {α : ℝ} (hα : 0 < α)
    (u : I → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty u - α⁻¹ * Real.log (Fintype.card I) ≤
      gordonSoftmin α u := by
  have h := gordonSoftmax_le_sup'_add hα (fun i ↦ -u i)
  rw [sup'_neg_eq_neg_inf'] at h; rw [gordonSoftmin]; linarith

private lemma inf'_sup'_sub_le_softmin_softmax {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j) -
      α⁻¹ * Real.log (Fintype.card I) ≤
    gordonSoftmin α (fun i ↦ gordonSoftmax β (z i)) := by
  refine le_trans ?_ (inf'_sub_le_gordonSoftmin hα fun i ↦ gordonSoftmax β (z i))
  refine sub_le_sub_right (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_) _
  exact (Finset.inf'_le (fun k : I ↦ Finset.univ.sup' Finset.univ_nonempty (z k))
    (Finset.mem_univ i)).trans (sup'_le_gordonSoftmax hβ (z i))

private lemma softmin_softmax_le_inf'_sup'_add {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z : I → J → ℝ) :
    gordonSoftmin α (fun i ↦ gordonSoftmax β (z i)) ≤
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ z i j) +
      β⁻¹ * Real.log (Fintype.card J) := by
  refine (gordonSoftmin_le_inf' hα fun i ↦ gordonSoftmax β (z i)).trans ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty (z i))
  calc Finset.univ.inf' Finset.univ_nonempty (fun i ↦ gordonSoftmax β (z i))
      ≤ gordonSoftmax β (z i₀) := Finset.inf'_le _ (Finset.mem_univ i₀)
    _ ≤ Finset.univ.sup' Finset.univ_nonempty (z i₀) + β⁻¹ * Real.log (Fintype.card J) :=
        gordonSoftmax_le_sup'_add hβ (z i₀)
    _ = _ := by rw [hi₀]

private lemma hasDerivAt_gordonSoftmax {J : Type*} [Fintype J] [Nonempty J] {β : ℝ} (hβ : 0 < β)
    {f : J → ℝ → ℝ} {f' : J → ℝ} {t : ℝ} (hf : ∀ j, HasDerivAt (f j) (f' j) t) :
    HasDerivAt (fun s ↦ gordonSoftmax β fun j ↦ f j s)
      (∑ j : J, softmaxWt β (fun k ↦ f k t) j * f' j) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : J, Real.exp (β * f j s))
      (∑ j : J, Real.exp (β * f j t) * (β * f' j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (Real.hasDerivAt_exp _).comp t ((hf j).const_mul β)
  have hlog := (hsum.log (sum_exp_pos β (fun k ↦ f k t)).ne').const_mul β⁻¹
  have hval : β⁻¹ * ((∑ j : J, Real.exp (β * f j t) * (β * f' j)) /
        ∑ j : J, Real.exp (β * f j t)) =
      ∑ j : J, softmaxWt β (fun k ↦ f k t) j * f' j := by
    simp only [softmaxWt, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; have hβne : β ≠ 0 := hβ.ne'; field_simp
  exact hval ▸ hlog

private lemma hasDerivAt_softmaxWt {J : Type*} [Fintype J] [Nonempty J] (β : ℝ)
    {f : J → ℝ → ℝ} {f' : J → ℝ} {t : ℝ} (hf : ∀ k, HasDerivAt (f k) (f' k) t) (j : J) :
    HasDerivAt (fun s ↦ softmaxWt β (fun k ↦ f k s) j)
      (β * softmaxWt β (fun k ↦ f k t) j *
        (f' j - ∑ k : J, softmaxWt β (fun r ↦ f r t) k * f' k)) t := by
  have hnum : HasDerivAt (fun s ↦ Real.exp (β * f j s)) (Real.exp (β * f j t) * (β * f' j)) t :=
    (Real.hasDerivAt_exp _).comp t ((hf j).const_mul β)
  have hden : HasDerivAt (fun s ↦ ∑ k : J, Real.exp (β * f k s))
      (∑ k : J, Real.exp (β * f k t) * (β * f' k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (Real.hasDerivAt_exp _).comp t ((hf k).const_mul β)
  have hS : ∑ k : J, Real.exp (β * f k t) ≠ 0 := (sum_exp_pos β (fun r ↦ f r t)).ne'
  have hval : (Real.exp (β * f j t) * (β * f' j) * ∑ k : J, Real.exp (β * f k t) -
        Real.exp (β * f j t) * ∑ k : J, Real.exp (β * f k t) * (β * f' k)) /
        (∑ k : J, Real.exp (β * f k t)) ^ 2 =
      β * softmaxWt β (fun r ↦ f r t) j *
        (f' j - ∑ k : J, softmaxWt β (fun r ↦ f r t) k * f' k) := by
    rw [show ∑ k : J, Real.exp (β * f k t) * (β * f' k) =
        β * ∑ k : J, Real.exp (β * f k t) * f' k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, sub_div]
    simp only [softmaxWt, mul_sub]; congr 1
    · field_simp
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp
  exact hval ▸ hnum.fun_div hden hS

private lemma hasDerivAt_gordonSoftmin {I : Type*} [Fintype I] [Nonempty I] {α : ℝ} (hα : 0 < α)
    {u : I → ℝ → ℝ} {u' : I → ℝ} {t : ℝ} (hu : ∀ i, HasDerivAt (u i) (u' i) t) :
    HasDerivAt (fun s ↦ gordonSoftmin α fun i ↦ u i s)
      (∑ i : I, softminWt α (fun k ↦ u k t) i * u' i) t := by
  convert (hasDerivAt_gordonSoftmax hα (f := fun i s ↦ -u i s)
    (fun i ↦ (hu i).neg)).neg using 1
  · funext s; rfl
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [softminWt]

private lemma hasDerivAt_softminWt {I : Type*} [Fintype I] [Nonempty I] (α : ℝ)
    {u : I → ℝ → ℝ} {u' : I → ℝ} {t : ℝ} (hu : ∀ k, HasDerivAt (u k) (u' k) t) (i : I) :
    HasDerivAt (fun s ↦ softminWt α (fun k ↦ u k s) i)
      (-α * softminWt α (fun k ↦ u k t) i *
        (u' i - ∑ k : I, softminWt α (fun r ↦ u r t) k * u' k)) t := by
  convert hasDerivAt_softmaxWt α (f := fun k s ↦ -u k s) (fun k ↦ (hu k).neg) i using 1
  · funext s; rfl
  · dsimp only [softminWt]; simp only [mul_neg, neg_mul, Finset.sum_neg_distrib]; ring

private def smoothPhi {I J : Type*} [Fintype I] [Fintype J] (α β : ℝ) (z : I → J → ℝ) : ℝ :=
  gordonSoftmin α (fun i ↦ gordonSoftmax β (z i))

private lemma continuous_smoothPhi {α I J : Type*} [TopologicalSpace α]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {z : α → I → J → ℝ} (hz : ∀ i j, Continuous fun x ↦ z x i j) (α' β : ℝ) :
    Continuous fun x ↦ smoothPhi α' β (z x) :=
  continuous_gordonSoftmin (fun i ↦ continuous_gordonSoftmax (hz i) β) α'

private lemma hasDerivAt_smoothPhi {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {z : I → J → ℝ → ℝ} {z' : I → J → ℝ} {t : ℝ}
    (hz : ∀ i j, HasDerivAt (z i j) (z' i j) t) :
    HasDerivAt (fun s ↦ smoothPhi α β fun i j ↦ z i j s)
      (∑ i : I, ∑ j : J,
        softminWt α (fun k ↦ gordonSoftmax β (fun r ↦ z k r t)) i *
          softmaxWt β (fun r ↦ z i r t) j * z' i j) t := by
  have hu (i : I) : HasDerivAt (fun s ↦ gordonSoftmax β fun j ↦ z i j s)
      (∑ j : J, softmaxWt β (fun r ↦ z i r t) j * z' i j) t :=
    hasDerivAt_gordonSoftmax hβ (hz i)
  convert hasDerivAt_gordonSoftmin hα hu using 1
  · funext s; rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivAt_weight_term {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {F' F'' : ℝ → ℝ} (hF'' : ∀ u, HasDerivAt F' (F'' u) u)
    {z : I → J → ℝ → ℝ} {z' : I → J → ℝ} {t : ℝ}
    (hz : ∀ i j, HasDerivAt (z i j) (z' i j) t) (i₁ : I) (j₁ : J) :
    let zt : I → J → ℝ := fun i j ↦ z i j t
    let Φ : ℝ := smoothPhi α β zt
    let p : I → ℝ := softminWt α (fun i ↦ gordonSoftmax β (zt i))
    let q : I → J → ℝ := fun i ↦ softmaxWt β (zt i)
    HasDerivAt
      (fun s ↦ F' (smoothPhi α β fun i j ↦ z i j s) *
        softminWt α (fun i ↦ gordonSoftmax β fun j ↦ z i j s) i₁ *
        softmaxWt β (fun j ↦ z i₁ j s) j₁)
      (F'' Φ * p i₁ * q i₁ j₁ * (∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * z' i₂ j₂) +
        F' Φ * (-α * p i₁ * ((∑ j₂ : J, q i₁ j₂ * z' i₁ j₂) -
          ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * z' i₂ j₂)) * q i₁ j₁ +
        F' Φ * p i₁ * (β * q i₁ j₁ * (z' i₁ j₁ - ∑ j₂ : J, q i₁ j₂ * z' i₁ j₂))) t := by
  intro zt Φ p q
  have hd1 : HasDerivAt (fun s ↦ F' (smoothPhi α β fun i j ↦ z i j s))
      (F'' Φ * ∑ i : I, ∑ j : J,
        softminWt α (fun k ↦ gordonSoftmax β (fun r ↦ z k r t)) i *
          softmaxWt β (fun r ↦ z i r t) j * z' i j) t :=
    (hF'' Φ).comp t (hasDerivAt_smoothPhi hα hβ hz)
  have hu (i : I) : HasDerivAt (fun s ↦ gordonSoftmax β fun j ↦ z i j s)
      (∑ j₂ : J, q i j₂ * z' i j₂) t := hasDerivAt_gordonSoftmax hβ (hz i)
  have hd2 : HasDerivAt (fun s ↦ softminWt α (fun i ↦ gordonSoftmax β fun j ↦ z i j s) i₁)
      (-α * p i₁ * ((∑ j₂ : J, q i₁ j₂ * z' i₁ j₂) -
        ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * z' i₂ j₂)) t := by
    convert hasDerivAt_softminWt α hu i₁ using 1
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
  have hd3 := hasDerivAt_softmaxWt β (hz i₁) j₁
  convert (hd1.mul hd2).mul hd3 using 1
  dsimp only [Pi.mul_apply]; ring

end SmoothMinimax

/-! ### 2. Gaussian integration by parts and interpolation monotonicity -/

section GaussianIBP

private lemma sum_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 1) :=
    TauCeti.Probability.integrable_abs_gaussianReal 0 1
  exact ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    h1.aestronglyMeasurable).mpr h1

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, v a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |v a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private noncomputable def ibpKern {I J : Type*} [Fintype I] [Fintype J]
    (K : I → J → I → J → ℝ) (F' F'' α β : ℝ) (p : I → ℝ) (q : I → J → ℝ) : ℝ :=
  F'' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
    K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) -
  α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ i₁ j₂ * p i₁ * q i₁ j₁ * q i₁ j₂) +
  α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
    K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) +
  β * F' * (∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ *
    (K i₁ j₁ i₁ j₁ - ∑ j₂ : J, K i₁ j₁ i₁ j₂ * q i₁ j₂))

private lemma ibpKern_bound {I J : Type*} [Fintype I] [Fintype J]
    (K : I → J → I → J → ℝ) {F' F'' M₁ M₂ α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hF' : |F'| ≤ M₁) (hF'' : |F''| ≤ M₂)
    (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (q : I → J → ℝ) (hq0 : ∀ i j, 0 ≤ q i j) (hq1 : ∀ i j, q i j ≤ 1) :
    |ibpKern K F' F'' α β p q| ≤
      (M₂ + 2 * α * M₁) * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J, |K i₁ j₁ i₂ j₂|) +
      (α * M₁ + 2 * β * M₁) * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, |K i₁ j₁ i₁ j₂|) +
      β * M₁ * (∑ i₁ : I, ∑ j₁ : J, |K i₁ j₁ i₁ j₁|) := by
  have hpq1 (i : I) (j : J) : p i * q i j ≤ 1 :=
    (mul_le_of_le_one_left (hq0 i j) (hp1 i)).trans (hq1 i j)
  have hpq2 (i₁ : I) (j₁ : J) (i₂ : I) (j₂ : J) : p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂ ≤ 1 := by
    rw [mul_assoc (p i₁ * q i₁ j₁)]
    exact (mul_le_of_le_one_left (mul_nonneg (hp0 i₂) (hq0 i₂ j₂)) (hpq1 i₁ j₁)).trans (hpq1 i₂ j₂)
  have hpqq (i₁ : I) (j₁ j₂ : J) : p i₁ * q i₁ j₁ * q i₁ j₂ ≤ 1 :=
    (mul_le_of_le_one_left (hq0 i₁ j₂) (hpq1 i₁ j₁)).trans (hq1 i₁ j₂)
  have hS1 : |∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
      K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂| ≤
      ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J, |K i₁ j₁ i₂ j₂| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₁ _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₂ _ ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ _ ↦ ?_))))
    have hnn : 0 ≤ p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂ :=
      mul_nonneg (mul_nonneg (mul_nonneg (hp0 i₁) (hq0 i₁ j₁)) (hp0 i₂)) (hq0 i₂ j₂)
    rw [show K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂ =
        K i₁ j₁ i₂ j₂ * (p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) by ring, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right (abs_nonneg _) (hpq2 i₁ j₁ i₂ j₂)
  have hS2 : |∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ i₁ j₂ * p i₁ * q i₁ j₁ * q i₁ j₂| ≤
      ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, |K i₁ j₁ i₁ j₂| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₁ _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ _ ↦ ?_)))
    have hnn : 0 ≤ p i₁ * q i₁ j₁ * q i₁ j₂ :=
      mul_nonneg (mul_nonneg (hp0 i₁) (hq0 i₁ j₁)) (hq0 i₁ j₂)
    rw [show K i₁ j₁ i₁ j₂ * p i₁ * q i₁ j₁ * q i₁ j₂ =
        K i₁ j₁ i₁ j₂ * (p i₁ * q i₁ j₁ * q i₁ j₂) by ring, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_right (abs_nonneg _) (hpqq i₁ j₁ j₂)
  have hS3 : |∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ *
      (K i₁ j₁ i₁ j₁ - ∑ j₂ : J, K i₁ j₁ i₁ j₂ * q i₁ j₂)| ≤
      (∑ i₁ : I, ∑ j₁ : J, |K i₁ j₁ i₁ j₁|) +
        2 * ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, |K i₁ j₁ i₁ j₂| := by
    have h1 : |∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ * K i₁ j₁ i₁ j₁| ≤
        ∑ i₁ : I, ∑ j₁ : J, |K i₁ j₁ i₁ j₁| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₁ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ ↦ ?_))
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 i₁) (hq0 i₁ j₁))]
      exact mul_le_of_le_one_left (abs_nonneg _) (hpq1 i₁ j₁)
    have h2 : |∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ * ∑ j₂ : J, K i₁ j₁ i₁ j₂ * q i₁ j₂| ≤
        2 * ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, |K i₁ j₁ i₁ j₂| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₁ _ ↦ ?_)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₁ _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 i₁) (hq0 i₁ j₁)), Finset.mul_sum]
      calc p i₁ * q i₁ j₁ * |∑ j₂ : J, K i₁ j₁ i₁ j₂ * q i₁ j₂|
          ≤ 1 * ∑ j₂ : J, |K i₁ j₁ i₁ j₂ * q i₁ j₂| :=
            mul_le_mul (hpq1 i₁ j₁) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) zero_le_one
        _ ≤ ∑ j₂ : J, 2 * |K i₁ j₁ i₁ j₂| := by
            rw [one_mul]; refine Finset.sum_le_sum fun j₂ _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hq0 i₁ j₂)]
            have hle : |K i₁ j₁ i₁ j₂| * q i₁ j₂ ≤ |K i₁ j₁ i₁ j₂| * 1 :=
              mul_le_mul_of_nonneg_left (hq1 i₁ j₂) (abs_nonneg _)
            linarith [abs_nonneg (K i₁ j₁ i₁ j₂)]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have habs := abs_sub_le (∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ * K i₁ j₁ i₁ j₁) 0
      (∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ * ∑ j₂ : J, K i₁ j₁ i₁ j₂ * q i₁ j₂)
    rw [sub_zero, zero_sub, abs_neg] at habs
    linarith [habs, h1, h2]
  dsimp only [ibpKern]
  have hM1 : 0 ≤ M₁ := (abs_nonneg F').trans hF'
  have hM2 : 0 ≤ M₂ := (abs_nonneg F'').trans hF''
  have hb1 : |F'' * ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
      K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂| ≤
      M₂ * ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J, |K i₁ j₁ i₂ j₂| := by
    rw [abs_mul]; exact mul_le_mul hF'' hS1 (abs_nonneg _) hM2
  have hb2 : |α * F' * ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ i₁ j₂ * p i₁ * q i₁ j₁ * q i₁ j₂| ≤
      (α * M₁) * ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, |K i₁ j₁ i₁ j₂| := by
    rw [abs_mul, abs_mul, abs_of_pos hα]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF' hα.le) hS2 (abs_nonneg _) (by positivity)
  have hb3 : |α * F' * ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
      K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂| ≤
      (α * M₁) * ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J, |K i₁ j₁ i₂ j₂| := by
    rw [abs_mul, abs_mul, abs_of_pos hα]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF' hα.le) hS1 (abs_nonneg _) (by positivity)
  have hb4 : |β * F' * ∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ *
      (K i₁ j₁ i₁ j₁ - ∑ j₂ : J, K i₁ j₁ i₁ j₂ * q i₁ j₂)| ≤
      (β * M₁) * ((∑ i₁ : I, ∑ j₁ : J, |K i₁ j₁ i₁ j₁|) +
        2 * ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, |K i₁ j₁ i₁ j₂|) := by
    rw [abs_mul, abs_mul, abs_of_pos hβ]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hF' hβ.le) hS3 (abs_nonneg _) (by positivity)
  have htr1 := abs_add_le
    (F'' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
        K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) -
      α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ i₁ j₂ * p i₁ * q i₁ j₁ * q i₁ j₂) +
      α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
        K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂))
    (β * F' * (∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ *
      (K i₁ j₁ i₁ j₁ - ∑ j₂ : J, K i₁ j₁ i₁ j₂ * q i₁ j₂)))
  have htr2 := abs_add_le
    (F'' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
        K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) -
      α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ i₁ j₂ * p i₁ * q i₁ j₁ * q i₁ j₂))
    (α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
      K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂))
  have htr3 := abs_sub
    (F'' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
      K i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂))
    (α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, K i₁ j₁ i₁ j₂ * p i₁ * q i₁ j₁ * q i₁ j₂))
  have h1234 := (htr1.trans (add_le_add_left (htr2.trans (add_le_add_left htr3 _)) _)).trans
    (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4)
  set S1 := ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J, |K i₁ j₁ i₂ j₂|
  set S2 := ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, |K i₁ j₁ i₁ j₂|
  set S3 := ∑ i₁ : I, ∑ j₁ : J, |K i₁ j₁ i₁ j₁|
  have hS1_nn : 0 ≤ S1 := by positivity
  change _ ≤ (M₂ + 2 * α * M₁) * S1 + (α * M₁ + 2 * β * M₁) * S2 + β * M₁ * S3
  clear_value S1 S2 S3
  have hnn : 0 ≤ α * M₁ * S1 := by positivity
  linarith

private lemma integral_smoothPhi_ibp_factor {I J ι : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] [Fintype ι]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {F' F'' : ℝ → ℝ} (hF'' : ∀ u, HasDerivAt F' (F'' u) u) (hF''_cont : Continuous F'')
    {M₁ M₂ : ℝ} (hF'_bdd : ∀ u, |F' u| ≤ M₁) (hF''_bdd : ∀ u, |F'' u| ≤ M₂)
    (C : I → J → ι → ℝ) (y : I → J → ℝ) (s : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → J → ℝ := fun g i j ↦ s * (∑ a : ι, C i j a * g a) + y i j
    let K : I → J → I → J → ℝ := fun i₁ j₁ i₂ j₂ ↦ ∑ a : ι, C i₁ j₁ a * C i₂ j₂ a
    ∫ g, (∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, C i₁ j₁ a *
        (g a * (F' (smoothPhi α β (Z g)) *
          softminWt α (fun i ↦ gordonSoftmax β (Z g i)) i₁ *
          softmaxWt β (Z g i₁) j₁))) ∂μ =
      ∫ g, s * ibpKern K (F' (smoothPhi α β (Z g))) (F'' (smoothPhi α β (Z g))) α β
        (softminWt α (fun i ↦ gordonSoftmax β (Z g i)))
        (fun i ↦ softmaxWt β (Z g i)) ∂μ := by
  classical
  intro μ Z K
  have hF'_cont : Continuous F' :=
    Differentiable.continuous fun u ↦ (hF'' u).differentiableAt
  have hZ_cont (i : I) (j : J) : Continuous (fun g : ι → ℝ ↦ Z g i j) := by dsimp [Z]; fun_prop
  have hΦ_cont : Continuous (fun g : ι → ℝ ↦ smoothPhi α β (Z g)) :=
    continuous_smoothPhi hZ_cont α β
  have hp_cont (i : I) :
      Continuous (fun g : ι → ℝ ↦ softminWt α (fun k ↦ gordonSoftmax β (Z g k)) i) :=
    continuous_softminWt (fun k ↦ continuous_gordonSoftmax (hZ_cont k) β) α i
  have hq_cont (i : I) (j : J) : Continuous (fun g : ι → ℝ ↦ softmaxWt β (Z g i) j) :=
    continuous_softmaxWt (hZ_cont i) β j
  have hM1 : 0 ≤ M₁ := (abs_nonneg (F' 0)).trans (hF'_bdd 0)
  have hM2 : 0 ≤ M₂ := (abs_nonneg (F'' 0)).trans (hF''_bdd 0)
  let W : (ι → ℝ) → I → J → ℝ := fun g i₁ j₁ ↦
    F' (smoothPhi α β (Z g)) *
      softminWt α (fun i ↦ gordonSoftmax β (Z g i)) i₁ * softmaxWt β (Z g i₁) j₁
  have hW_cont (i₁ : I) (j₁ : J) : Continuous (fun g ↦ W g i₁ j₁) :=
    ((hF'_cont.comp hΦ_cont).mul (hp_cont i₁)).mul (hq_cont i₁ j₁)
  have hW_bdd (i₁ : I) (j₁ : J) (g : ι → ℝ) : |W g i₁ j₁| ≤ M₁ := by
    dsimp only [W]
    rw [abs_mul, abs_mul, abs_of_nonneg (softminWt_nonneg _ _ _),
      abs_of_nonneg (softmaxWt_nonneg _ _ _)]
    calc |F' (smoothPhi α β (Z g))| * softminWt α _ i₁ * softmaxWt β _ j₁
        ≤ M₁ * 1 * 1 := mul_le_mul (mul_le_mul (hF'_bdd _) (softminWt_le_one _ _ _)
          (softminWt_nonneg _ _ _) hM1) (softmaxWt_le_one _ _ _) (softmaxWt_nonneg _ _ _)
          (mul_nonneg hM1 zero_le_one)
      _ = M₁ := by ring
  let dW : (ι → ℝ) → I → J → ι → ℝ := fun g i₁ j₁ a ↦
    F'' (smoothPhi α β (Z g)) * softminWt α (fun i ↦ gordonSoftmax β (Z g i)) i₁ *
      softmaxWt β (Z g i₁) j₁ *
      (∑ i₂ : I, ∑ j₂ : J, softminWt α (fun i ↦ gordonSoftmax β (Z g i)) i₂ *
        softmaxWt β (Z g i₂) j₂ * (s * C i₂ j₂ a)) +
    F' (smoothPhi α β (Z g)) * (-α * softminWt α (fun i ↦ gordonSoftmax β (Z g i)) i₁ *
      ((∑ j₂ : J, softmaxWt β (Z g i₁) j₂ * (s * C i₁ j₂ a)) -
        ∑ i₂ : I, ∑ j₂ : J, softminWt α (fun i ↦ gordonSoftmax β (Z g i)) i₂ *
          softmaxWt β (Z g i₂) j₂ * (s * C i₂ j₂ a))) * softmaxWt β (Z g i₁) j₁ +
    F' (smoothPhi α β (Z g)) * softminWt α (fun i ↦ gordonSoftmax β (Z g i)) i₁ *
      (β * softmaxWt β (Z g i₁) j₁ *
        ((s * C i₁ j₁ a) - ∑ j₂ : J, softmaxWt β (Z g i₁) j₂ * (s * C i₁ j₂ a)))
  have hdW_cont (i₁ : I) (j₁ : J) (a : ι) : Continuous (fun g ↦ dW g i₁ j₁ a) := by
    dsimp only [dW]
    have hc1 : Continuous (fun g ↦ ∑ i₂ : I, ∑ j₂ : J,
        softminWt α (fun i ↦ gordonSoftmax β (Z g i)) i₂ *
          softmaxWt β (Z g i₂) j₂ * (s * C i₂ j₂ a)) :=
      continuous_sum_univ fun i₂ ↦ continuous_sum_univ fun j₂ ↦
        ((hp_cont i₂).mul (hq_cont i₂ j₂)).mul continuous_const
    have hc2 : Continuous (fun g ↦ ∑ j₂ : J, softmaxWt β (Z g i₁) j₂ * (s * C i₁ j₂ a)) :=
      continuous_sum_univ fun j₂ ↦ (hq_cont i₁ j₂).mul continuous_const
    exact ((((hF''_cont.comp hΦ_cont).mul (hp_cont i₁)).mul (hq_cont i₁ j₁)).mul hc1).add
      (((hF'_cont.comp hΦ_cont).mul ((continuous_const.mul (hp_cont i₁)).mul (hc2.sub hc1))).mul
        (hq_cont i₁ j₁)) |>.add
      (((hF'_cont.comp hΦ_cont).mul (hp_cont i₁)).mul
        ((continuous_const.mul (hq_cont i₁ j₁)).mul (continuous_const.sub hc2)))
  let Bnd : ℝ := M₂ * (∑ i₂ : I, ∑ j₂ : J, |s| * (∑ a : ι, |C i₂ j₂ a|)) +
    α * M₁ * ((∑ j₂ : J, ∑ i₁ : I, |s| * (∑ a : ι, |C i₁ j₂ a|)) +
      ∑ i₂ : I, ∑ j₂ : J, |s| * (∑ a : ι, |C i₂ j₂ a|)) +
    β * M₁ * ((∑ i₁ : I, ∑ j₁ : J, |s| * (∑ a : ι, |C i₁ j₁ a|)) +
      ∑ i₁ : I, ∑ j₂ : J, |s| * (∑ a : ι, |C i₁ j₂ a|))
  have hdW_bdd (i₁ : I) (j₁ : J) (a : ι) (g : ι → ℝ) : |dW g i₁ j₁ a| ≤ Bnd := by
    set p := softminWt α (fun i ↦ gordonSoftmax β (Z g i))
    set q := fun i ↦ softmaxWt β (Z g i)
    have hpq (i : I) (j : J) : p i * q i j ≤ 1 :=
      (mul_le_of_le_one_left (softmaxWt_nonneg _ _ _) (softminWt_le_one _ _ _)).trans
        (softmaxWt_le_one _ _ _)
    have hs1 : |∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a)| ≤
        ∑ i₂ : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i₂ j₂ a'|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i₂ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ _ ↦ ?_))
      rw [abs_mul, abs_of_nonneg (mul_nonneg (softminWt_nonneg _ _ _) (softmaxWt_nonneg _ _ _)),
        abs_mul]
      calc p i₂ * q i₂ j₂ * (|s| * |C i₂ j₂ a|)
          ≤ 1 * (|s| * |C i₂ j₂ a|) :=
            mul_le_mul_of_nonneg_right (hpq i₂ j₂) (by positivity)
        _ ≤ |s| * ∑ a' : ι, |C i₂ j₂ a'| := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun a' ↦ |C i₂ j₂ a'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)) (abs_nonneg _)
    have hs2 (i : I) : |∑ j₂ : J, q i j₂ * (s * C i j₂ a)| ≤
        ∑ j₂ : J, ∑ i' : I, |s| * (∑ a' : ι, |C i' j₂ a'|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j₂ _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (softmaxWt_nonneg _ _ _), abs_mul]
      calc q i j₂ * (|s| * |C i j₂ a|) ≤ 1 * (|s| * |C i j₂ a|) :=
            mul_le_mul_of_nonneg_right (softmaxWt_le_one _ _ _) (by positivity)
        _ ≤ |s| * ∑ a' : ι, |C i j₂ a'| := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun a' ↦ |C i j₂ a'|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)) (abs_nonneg _)
        _ ≤ ∑ i' : I, |s| * ∑ a' : ι, |C i' j₂ a'| :=
            Finset.single_le_sum (f := fun i' ↦ |s| * ∑ a' : ι, |C i' j₂ a'|)
              (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    have hC1 : |s * C i₁ j₁ a| ≤ ∑ i' : I, ∑ j' : J, |s| * ∑ a' : ι, |C i' j' a'| := by
      rw [abs_mul]
      calc |s| * |C i₁ j₁ a| ≤ |s| * ∑ a' : ι, |C i₁ j₁ a'| :=
            mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun a' ↦ |C i₁ j₁ a'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)) (abs_nonneg _)
        _ ≤ ∑ j' : J, |s| * ∑ a' : ι, |C i₁ j' a'| :=
            Finset.single_le_sum (f := fun j' ↦ |s| * ∑ a' : ι, |C i₁ j' a'|)
              (fun _ _ ↦ by positivity) (Finset.mem_univ j₁)
        _ ≤ ∑ i' : I, ∑ j' : J, |s| * ∑ a' : ι, |C i' j' a'| :=
            Finset.single_le_sum (f := fun i' ↦ ∑ j' : J, |s| * ∑ a' : ι, |C i' j' a'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i₁)
    have hC2 : |∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)| ≤
        ∑ i' : I, ∑ j₂ : J, |s| * ∑ a' : ι, |C i' j₂ a'| := by
      rw [sum_swap]; exact hs2 i₁
    dsimp only [dW]
    have ht1 : |F'' (smoothPhi α β (Z g)) * p i₁ * q i₁ j₁ *
        ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a)| ≤
        M₂ * ∑ i₂ : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i₂ j₂ a'|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (softminWt_nonneg _ _ _),
        abs_of_nonneg (softmaxWt_nonneg _ _ _)]
      calc |F'' _| * p i₁ * q i₁ j₁ * |∑ i₂, _|
          ≤ M₂ * 1 * 1 * ∑ i₂ : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i₂ j₂ a'|) :=
            mul_le_mul (mul_le_mul (mul_le_mul (hF''_bdd _) (softminWt_le_one _ _ _)
              (softminWt_nonneg _ _ _) hM2) (softmaxWt_le_one _ _ _) (softmaxWt_nonneg _ _ _)
              (mul_nonneg hM2 zero_le_one))
              hs1 (abs_nonneg _) (mul_nonneg (mul_nonneg hM2 zero_le_one) zero_le_one)
        _ = _ := by ring
    have ht2 : |F' (smoothPhi α β (Z g)) * (-α * p i₁ *
          ((∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)) -
            ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a))) * q i₁ j₁| ≤
        α * M₁ * ((∑ j₂ : J, ∑ i' : I, |s| * (∑ a' : ι, |C i' j₂ a'|)) +
          ∑ i₂ : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i₂ j₂ a'|)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hα,
        abs_of_nonneg (softminWt_nonneg _ _ _), abs_of_nonneg (softmaxWt_nonneg _ _ _)]
      have hsub : |(∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)) -
            ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a)| ≤
          (∑ j₂ : J, ∑ i' : I, |s| * (∑ a' : ι, |C i' j₂ a'|)) +
            ∑ i₂ : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i₂ j₂ a'|) := by
        have habs := abs_sub_le (∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)) 0
          (∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a))
        rw [sub_zero, zero_sub, abs_neg] at habs
        linarith [habs, hs2 i₁, hs1]
      have hsum_nn : 0 ≤ (∑ j₂ : J, ∑ i' : I, |s| * (∑ a' : ι, |C i' j₂ a'|)) +
          ∑ i₂ : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i₂ j₂ a'|) := by positivity
      calc |F' _| * (α * p i₁ * |(_ - _)|) * q i₁ j₁
          ≤ M₁ * (α * 1 * ((∑ j₂ : J, ∑ i' : I, |s| * (∑ a' : ι, |C i' j₂ a'|)) +
              ∑ i₂ : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i₂ j₂ a'|))) * 1 :=
            mul_le_mul (mul_le_mul (hF'_bdd _)
              (mul_le_mul (mul_le_mul_of_nonneg_left (softminWt_le_one _ _ _) hα.le)
                hsub (abs_nonneg _) (mul_nonneg hα.le zero_le_one))
              (mul_nonneg (mul_nonneg hα.le (softminWt_nonneg _ _ _)) (abs_nonneg _)) hM1)
              (softmaxWt_le_one _ _ _) (softmaxWt_nonneg _ _ _)
              (mul_nonneg hM1 (mul_nonneg (mul_nonneg hα.le zero_le_one) hsum_nn))
        _ = _ := by ring
    have ht3 : |F' (smoothPhi α β (Z g)) * p i₁ *
        (β * q i₁ j₁ * (s * C i₁ j₁ a - ∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)))| ≤
        β * M₁ * ((∑ i' : I, ∑ j' : J, |s| * (∑ a' : ι, |C i' j' a'|)) +
          ∑ i' : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i' j₂ a'|)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hβ,
        abs_of_nonneg (softminWt_nonneg _ _ _), abs_of_nonneg (softmaxWt_nonneg _ _ _)]
      have hsub : |s * C i₁ j₁ a - ∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)| ≤
          (∑ i' : I, ∑ j' : J, |s| * (∑ a' : ι, |C i' j' a'|)) +
            ∑ i' : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i' j₂ a'|) := by
        have habs := abs_sub_le (s * C i₁ j₁ a) 0 (∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a))
        rw [sub_zero, zero_sub, abs_neg] at habs
        linarith [habs, hC1, hC2]
      calc |F' _| * p i₁ * (β * q i₁ j₁ * |(_ - _)|)
          ≤ M₁ * 1 * (β * 1 * ((∑ i' : I, ∑ j' : J, |s| * (∑ a' : ι, |C i' j' a'|)) +
              ∑ i' : I, ∑ j₂ : J, |s| * (∑ a' : ι, |C i' j₂ a'|))) :=
            mul_le_mul (mul_le_mul (hF'_bdd _) (softminWt_le_one _ _ _)
              (softminWt_nonneg _ _ _) hM1)
              (mul_le_mul (mul_le_mul_of_nonneg_left (softmaxWt_le_one _ _ _) hβ.le)
                hsub (abs_nonneg _) (mul_nonneg hβ.le zero_le_one))
              (mul_nonneg (mul_nonneg hβ.le (softmaxWt_nonneg _ _ _)) (abs_nonneg _))
              (mul_nonneg hM1 zero_le_one)
        _ = _ := by ring
    have htr := abs_add_le
      (F'' (smoothPhi α β (Z g)) * p i₁ * q i₁ j₁ *
          ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a) +
        F' (smoothPhi α β (Z g)) * (-α * p i₁ *
          ((∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)) -
            ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a))) * q i₁ j₁)
      (F' (smoothPhi α β (Z g)) * p i₁ *
        (β * q i₁ j₁ * (s * C i₁ j₁ a - ∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a))))
    have htr2 := abs_add_le
      (F'' (smoothPhi α β (Z g)) * p i₁ * q i₁ j₁ *
          ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a))
      (F' (smoothPhi α β (Z g)) * (-α * p i₁ *
          ((∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)) -
            ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a))) * q i₁ j₁)
    dsimp only [Bnd]; linarith
  have hIBP (i₁ : I) (j₁ : J) (a : ι) :
      ∫ g, g a * W g i₁ j₁ ∂μ = ∫ g, dW g i₁ j₁ a ∂μ := by
    refine TauCeti.Probability.integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (hW_cont i₁ j₁) (hdW_cont i₁ j₁ a) (hW_bdd i₁ j₁) (hdW_bdd i₁ j₁ a) fun g t ↦ ?_
    have hZ_der (i : I) (j : J) :
        HasDerivAt (fun u ↦ Z (Function.update g a u) i j) (s * C i j a) t := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C i j a' * Function.update g a u a' =
          C i j a * u + ∑ a' ∈ Finset.univ.erase a, C i j a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C i j a' * Function.update g a u a')
          (C i j a) t := by
        simp_rw [hdecomp]
        simpa using ((hasDerivAt_id t).const_mul (C i j a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C i j a' * g a')
      exact (hsum.const_mul s).add_const (y i j)
    exact hasDerivAt_weight_term hα hβ hF'' hZ_der i₁ j₁
  have hfib_int (i₁ : I) (j₁ : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i₁ j₁ a * (g a * W g i₁ j₁)) μ :=
    (((integrable_abs_eval_pi_gaussianReal a).const_mul M₁).mono'
      ((continuous_apply a).mul (hW_cont i₁ j₁)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hW_bdd i₁ j₁ g) (abs_nonneg _))).const_mul _
  have hdW_int (i₁ : I) (j₁ : J) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i₁ j₁ a * dW g i₁ j₁ a) μ :=
    (integrable_const (|C i₁ j₁ a| * Bnd)).mono'
      (continuous_const.mul (hdW_cont i₁ j₁ a)).aestronglyMeasurable
      (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hdW_bdd i₁ j₁ a g) (abs_nonneg _))
  rw [integral_finsetSum Finset.univ fun i₁ _ ↦
        integrable_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hfib_int i₁ j₁ a]
  calc ∑ i₁ : I, ∫ g, ∑ j₁ : J, ∑ a : ι, C i₁ j₁ a * (g a * W g i₁ j₁) ∂μ
      = ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, ∫ g, C i₁ j₁ a * dW g i₁ j₁ a ∂μ := by
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hfib_int i₁ j₁ a]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hfib_int i₁ j₁ a]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [integral_const_mul, hIBP i₁ j₁ a, ← integral_const_mul]
    _ = ∫ g, ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, C i₁ j₁ a * dW g i₁ j₁ a ∂μ := by
        rw [integral_finsetSum Finset.univ fun i₁ _ ↦
          integrable_finsetSum Finset.univ fun j₁ _ ↦
            integrable_finsetSum Finset.univ fun a _ ↦ hdW_int i₁ j₁ a]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ hdW_int i₁ j₁ a]
        exact Finset.sum_congr rfl fun j₁ _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ hdW_int i₁ j₁ a).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  dsimp only [dW, ibpKern, K]
  set F'v := F' (smoothPhi α β (Z g))
  set F''v := F'' (smoothPhi α β (Z g))
  set p := softminWt α (fun i ↦ gordonSoftmax β (Z g i))
  set q := fun i ↦ softmaxWt β (Z g i)
  have h1 : ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, C i₁ j₁ a *
      (F''v * p i₁ * q i₁ j₁ * ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a)) =
      s * (F''v * ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
        (∑ a : ι, C i₁ j₁ a * C i₂ j₂ a) * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [sum_swap]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [sum_swap]
    exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have h2 : ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, C i₁ j₁ a *
      (F'v * (-α * p i₁ * ((∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)) -
        ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a))) * q i₁ j₁) =
      s * (-α * F'v * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J,
          (∑ a : ι, C i₁ j₁ a * C i₁ j₂ a) * p i₁ * q i₁ j₁ * q i₁ j₂) +
        α * F'v * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
          (∑ a : ι, C i₁ j₁ a * C i₂ j₂ a) * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂)) := by
    have hsplit (i₁ : I) (j₁ : J) (a : ι) :
        C i₁ j₁ a * (F'v * (-α * p i₁ * ((∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)) -
          ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a))) * q i₁ j₁) =
        -(C i₁ j₁ a * (F'v * α * p i₁ * q i₁ j₁ * ∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a))) +
        C i₁ j₁ a * (F'v * α * p i₁ * q i₁ j₁ *
          ∑ i₂ : I, ∑ j₂ : J, p i₂ * q i₂ j₂ * (s * C i₂ j₂ a)) := by ring
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib, mul_add]
    congr 1
    · simp only [Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [← Finset.sum_neg_distrib, sum_swap]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    · simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [sum_swap]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [sum_swap]
      exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have h3 : ∑ i₁ : I, ∑ j₁ : J, ∑ a : ι, C i₁ j₁ a *
      (F'v * p i₁ * (β * q i₁ j₁ * (s * C i₁ j₁ a - ∑ j₂ : J, q i₁ j₂ * (s * C i₁ j₂ a)))) =
      s * (β * F'v * (∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ *
        ((∑ a : ι, C i₁ j₁ a * C i₁ j₁ a) -
          ∑ j₂ : J, (∑ a : ι, C i₁ j₁ a * C i₁ j₂ a) * q i₁ j₂))) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib]; congr 1
    · simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    · simp only [Finset.mul_sum, Finset.sum_mul]
      rw [sum_swap]
      exact Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3]; ring

private lemma ibpKern_sub_nonneg {I J : Type*} [Fintype I] [Fintype J]
    {KA KB : I → J → I → J → ℝ}
    (hvar : ∀ i j, KA i j i j = KB i j i j)
    (hrow : ∀ i j₁ j₂, KA i j₁ i j₂ ≤ KB i j₁ i j₂)
    (hcross : ∀ i₁ j₁ i₂ j₂, i₁ ≠ i₂ → KB i₁ j₁ i₂ j₂ ≤ KA i₁ j₁ i₂ j₂)
    {F' F'' α β : ℝ} (_hα : 0 < α) (_hβ : 0 < β)
    (hF' : F' ≤ 0) (hF'' : 0 ≤ F'') (hF''_add : F'' + α * F' ≤ 0)
    (p : I → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (q : I → J → ℝ) (hq0 : ∀ i j, 0 ≤ q i j) :
    0 ≤ ibpKern KB F' F'' α β p q - ibpKern KA F' F'' α β p q := by
  classical
  set Δ : I → J → I → J → ℝ := fun i₁ j₁ i₂ j₂ ↦ KB i₁ j₁ i₂ j₂ - KA i₁ j₁ i₂ j₂
  have hΔ_var (i : I) (j : J) : Δ i j i j = 0 := sub_eq_zero.mpr (hvar i j).symm
  have hΔ_row (i : I) (j₁ j₂ : J) : 0 ≤ Δ i j₁ i j₂ := sub_nonneg.mpr (hrow i j₁ j₂)
  have hΔ_cross (i₁ : I) (j₁ : J) (i₂ : I) (j₂ : J) (hne : i₁ ≠ i₂) : Δ i₁ j₁ i₂ j₂ ≤ 0 :=
    sub_nonpos.mpr (hcross i₁ j₁ i₂ j₂ hne)
  have hdiff : ibpKern KB F' F'' α β p q - ibpKern KA F' F'' α β p q =
      (F'' * ∑ i : I, ∑ j₁ : J, ∑ j₂ : J, Δ i j₁ i j₂ * p i ^ 2 * q i j₁ * q i j₂) +
      ((-α * F') * ∑ i : I, ∑ j₁ : J, ∑ j₂ : J,
        Δ i j₁ i j₂ * (p i * (1 - p i)) * q i j₁ * q i j₂) +
      ((F'' + α * F') * ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : J,
        Δ i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) +
      ((-β * F') * ∑ i : I, ∑ j₁ : J, ∑ j₂ : J, Δ i j₁ i j₂ * p i * q i j₁ * q i j₂) := by
    have h1 : (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
          Δ i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) =
        (∑ i : I, ∑ j₁ : J, ∑ j₂ : J, Δ i j₁ i j₂ * p i ^ 2 * q i j₁ * q i j₂) +
        (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ ∈ Finset.univ.erase i₁, ∑ j₂ : J,
          Δ i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      congr 1; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
    have hβterm : (∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ *
          (Δ i₁ j₁ i₁ j₁ - ∑ j₂ : J, Δ i₁ j₁ i₁ j₂ * q i₁ j₂)) =
        -(∑ i : I, ∑ j₁ : J, ∑ j₂ : J, Δ i j₁ i j₂ * p i * q i j₁ * q i j₂) := by
      simp_rw [hΔ_var, zero_sub, mul_neg, Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
    dsimp only [ibpKern, Δ]
    have hlin : (F'' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
            KB i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) -
          α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, KB i₁ j₁ i₁ j₂ * p i₁ * q i₁ j₁ * q i₁ j₂) +
          α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
            KB i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) +
          β * F' * (∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ *
            (KB i₁ j₁ i₁ j₁ - ∑ j₂ : J, KB i₁ j₁ i₁ j₂ * q i₁ j₂))) -
        (F'' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
            KA i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) -
          α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, KA i₁ j₁ i₁ j₂ * p i₁ * q i₁ j₁ * q i₁ j₂) +
          α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
            KA i₁ j₁ i₂ j₂ * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) +
          β * F' * (∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ *
            (KA i₁ j₁ i₁ j₁ - ∑ j₂ : J, KA i₁ j₁ i₁ j₂ * q i₁ j₂))) =
        (F'' + α * F') * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
          (KB i₁ j₁ i₂ j₂ - KA i₁ j₁ i₂ j₂) * p i₁ * q i₁ j₁ * p i₂ * q i₂ j₂) -
        α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J,
          (KB i₁ j₁ i₁ j₂ - KA i₁ j₁ i₁ j₂) * p i₁ * q i₁ j₁ * q i₁ j₂) +
        β * F' * (∑ i₁ : I, ∑ j₁ : J, p i₁ * q i₁ j₁ *
          ((KB i₁ j₁ i₁ j₁ - KA i₁ j₁ i₁ j₁) -
            ∑ j₂ : J, (KB i₁ j₁ i₁ j₂ - KA i₁ j₁ i₁ j₂) * q i₁ j₂)) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hlin, h1, hβterm]
    have hdiag_α : (F'' + α * F') *
          (∑ i : I, ∑ j₁ : J, ∑ j₂ : J,
            (KB i j₁ i j₂ - KA i j₁ i j₂) * p i ^ 2 * q i j₁ * q i j₂) -
        α * F' * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J,
          (KB i₁ j₁ i₁ j₂ - KA i₁ j₁ i₁ j₂) * p i₁ * q i₁ j₁ * q i₁ j₂) =
        F'' * (∑ i : I, ∑ j₁ : J, ∑ j₂ : J,
          (KB i j₁ i j₂ - KA i j₁ i j₂) * p i ^ 2 * q i j₁ * q i j₂) +
        (-α * F') * (∑ i : I, ∑ j₁ : J, ∑ j₂ : J,
          (KB i j₁ i j₂ - KA i j₁ i j₂) * (p i * (1 - p i)) * q i j₁ * q i j₂) := by
      have hsum_eq : (∑ i : I, ∑ j₁ : J, ∑ j₂ : J,
            (KB i j₁ i j₂ - KA i j₁ i j₂) * (p i * (1 - p i)) * q i j₁ * q i j₂) =
          (∑ i : I, ∑ j₁ : J, ∑ j₂ : J,
            (KB i j₁ i j₂ - KA i j₁ i j₂) * p i * q i j₁ * q i j₂) -
          (∑ i : I, ∑ j₁ : J, ∑ j₂ : J,
            (KB i j₁ i j₂ - KA i j₁ i j₂) * p i ^ 2 * q i j₁ * q i j₂) := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
          Finset.sum_congr rfl fun j₂ _ ↦ by ring
      rw [hsum_eq]; ring
    linarith [hdiag_α]
  rw [hdiff]
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · refine mul_nonneg hF'' (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j₁ _ ↦
      Finset.sum_nonneg fun j₂ _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (hΔ_row i j₁ j₂) (sq_nonneg _)) (hq0 i j₁)) (hq0 i j₂)
  · refine mul_nonneg (by nlinarith) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j₁ _ ↦
      Finset.sum_nonneg fun j₂ _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (hΔ_row i j₁ j₂)
      (mul_nonneg (hp0 i) (sub_nonneg.mpr (hp1 i)))) (hq0 i j₁)) (hq0 i j₂)
  · refine mul_nonneg_of_nonpos_of_nonpos hF''_add (Finset.sum_nonpos fun i₁ _ ↦
      Finset.sum_nonpos fun j₁ _ ↦ Finset.sum_nonpos fun i₂ hi₂ ↦ Finset.sum_nonpos fun j₂ _ ↦ ?_)
    have hne : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂).symm
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (hΔ_cross i₁ j₁ i₂ j₂ hne)
          (hp0 i₁)) (hq0 i₁ j₁)) (hp0 i₂)) (hq0 i₂ j₂)
  · refine mul_nonneg (by nlinarith) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j₁ _ ↦
      Finset.sum_nonneg fun j₂ _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (mul_nonneg (hΔ_row i j₁ j₂) (hp0 i)) (hq0 i j₁)) (hq0 i j₂)

/-- **Smooth test-function Kahane–Gordon Gaussian comparison.** For any `α, β > 0` and any twice
differentiable test function `F : ℝ → ℝ` with `F' ≤ 0`, `0 ≤ F''`, `F'' + α F' ≤ 0`, and bounded
first and second derivatives, under the Kahane–Gordon variance and covariance hypotheses,
`𝔼[F(gordonSoftmin α (gordonSoftmax β X))] ≤ 𝔼[F(gordonSoftmin α (gordonSoftmax β Y))]`. -/
theorem kahane_gordon_smooth_integral_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (c : I → J → ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hrow : ∀ i j₁ j₂, ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcross : ∀ i₁ j₁ i₂ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {F F' F'' : ℝ → ℝ} (hF' : ∀ u, HasDerivAt F (F' u) u) (hF'' : ∀ u, HasDerivAt F' (F'' u) u)
    (hF''_cont : Continuous F'')
    (hF'_nonpos : ∀ u, F' u ≤ 0) (hF''_nonneg : ∀ u, 0 ≤ F'' u)
    (hF''_add : ∀ u, F'' u + α * F' u ≤ 0)
    {M₁ M₂ : ℝ} (hF'_bdd : ∀ u, |F' u| ≤ M₁) (hF''_bdd : ∀ u, |F'' u| ≤ M₂) :
    ∫ g, F (gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ a : ι₁, A i j a * g a + c i j))
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, F (gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ b : ι₂, B i j b * h b + c i j))
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hF_cont : Continuous F := Differentiable.continuous fun u ↦ (hF' u).differentiableAt
  have hF'_cont : Continuous F' := Differentiable.continuous fun u ↦ (hF'' u).differentiableAt
  have hM1 : 0 ≤ M₁ := (abs_nonneg (F' 0)).trans (hF'_bdd 0)
  have hF_lin (u : ℝ) : |F u| ≤ |F 0| + M₁ * |u| := by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F) (f' := F') (C := M₁)
      (fun x _ ↦ (hF' x).hasDerivWithinAt) (fun x _ ↦ hF'_bdd x) convex_univ
      (Set.mem_univ 0) (Set.mem_univ u)
    simp only [Real.norm_eq_abs, sub_zero] at hm
    linarith [abs_sub_abs_le_abs_sub (F u) (F 0)]
  let X : (ι₁ → ℝ) → I → J → ℝ := fun g i j ↦ ∑ a : ι₁, A i j a * g a + c i j
  let Y : (ι₂ → ℝ) → I → J → ℝ := fun h i j ↦ ∑ b : ι₂, B i j b * h b + c i j
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → J → ℝ :=
    fun θ p i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * p.1 a) +
      Real.sin θ * (∑ b : ι₂, B i j b * p.2 b) + c i j
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, F (smoothPhi α β (Z θ p)) ∂(μ₁.prod μ₂)
  have hZ_cont (θ : ℝ) (i : I) (j : J) : Continuous (fun p ↦ Z θ p i j) := by dsimp [Z]; fun_prop
  have hΦ_cont (θ : ℝ) : Continuous (fun p ↦ smoothPhi α β (Z θ p)) :=
    continuous_smoothPhi (hZ_cont θ) α β
  have hp_cont (θ : ℝ) (i : I) :
      Continuous (fun p ↦ softminWt α (fun k ↦ gordonSoftmax β (Z θ p k)) i) :=
    continuous_softminWt (fun k ↦ continuous_gordonSoftmax (hZ_cont θ k) β) α i
  have hq_cont (θ : ℝ) (i : I) (j : J) : Continuous (fun p ↦ softmaxWt β (Z θ p i) j) :=
    continuous_softmaxWt (hZ_cont θ i) β j
  let C_log : ℝ := α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)
  have hC_log : 0 ≤ C_log := add_nonneg
    (mul_nonneg (inv_nonneg.mpr hα.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))))
    (mul_nonneg (inv_nonneg.mpr hβ.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))))
  let B_Z : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun p ↦
    C_log + ∑ i : I, ∑ j : J, (|∑ a : ι₁, A i j a * p.1 a| + |∑ b : ι₂, B i j b * p.2 b| + |c i j|)
  have hBZ_int : Integrable B_Z (μ₁.prod μ₂) :=
    (integrable_const C_log).add (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (((integrable_abs_linear_pi_gaussianReal (A i j)).comp_fst (ν := μ₂)).add
          ((integrable_abs_linear_pi_gaussianReal (B i j)).comp_snd (μ := μ₁))).add
          (integrable_const |c i j|))
  have hΦ_bdd (θ : ℝ) (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : |smoothPhi α β (Z θ p)| ≤ B_Z p := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty (Z θ p i))
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z θ p i₀)
    have hm : |Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ Z θ p i j| ≤
        ∑ i : I, ∑ j : J,
          (|∑ a : ι₁, A i j a * p.1 a| + |∑ b : ι₂, B i j b * p.2 b| + |c i j|) := by
      rw [hi₀, hj₀]
      have hZ_ij : |Z θ p i₀ j₀| ≤
          |∑ a : ι₁, A i₀ j₀ a * p.1 a| + |∑ b : ι₂, B i₀ j₀ b * p.2 b| + |c i₀ j₀| := by
        dsimp only [Z]
        have h1 := abs_add_le (Real.cos θ * (∑ a : ι₁, A i₀ j₀ a * p.1 a) +
          Real.sin θ * (∑ b : ι₂, B i₀ j₀ b * p.2 b)) (c i₀ j₀)
        have h2 := abs_add_le (Real.cos θ * (∑ a : ι₁, A i₀ j₀ a * p.1 a))
          (Real.sin θ * (∑ b : ι₂, B i₀ j₀ b * p.2 b))
        rw [abs_mul, abs_mul] at h2
        have h3 : |Real.cos θ| * |∑ a : ι₁, A i₀ j₀ a * p.1 a| ≤
            1 * |∑ a : ι₁, A i₀ j₀ a * p.1 a| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (abs_nonneg _)
        have h4 : |Real.sin θ| * |∑ b : ι₂, B i₀ j₀ b * p.2 b| ≤
            1 * |∑ b : ι₂, B i₀ j₀ b * p.2 b| :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (abs_nonneg _)
        linarith
      exact hZ_ij.trans ((Finset.single_le_sum
        (f := fun j ↦ |∑ a : ι₁, A i₀ j a * p.1 a| + |∑ b : ι₂, B i₀ j b * p.2 b| + |c i₀ j|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ j₀)).trans
        (Finset.single_le_sum (f := fun i ↦ ∑ j : J,
          (|∑ a : ι₁, A i j a * p.1 a| + |∑ b : ι₂, B i j b * p.2 b| + |c i j|))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i₀)))
    rw [abs_le]
    have hlow := inf'_sup'_sub_le_softmin_softmax hα hβ (Z θ p)
    have hhigh := softmin_softmax_le_inf'_sup'_add hα hβ (Z θ p)
    have hc1 : 0 ≤ α⁻¹ * Real.log (Fintype.card I) :=
      mul_nonneg (inv_nonneg.mpr hα.le)
        (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
    have hc2 : 0 ≤ β⁻¹ * Real.log (Fintype.card J) :=
      mul_nonneg (inv_nonneg.mpr hβ.le)
        (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J)))
    dsimp only [smoothPhi, B_Z, C_log]
    constructor <;> linarith [(abs_le.mp hm).1, (abs_le.mp hm).2]
  have hF_int (θ : ℝ) : Integrable (fun p ↦ F (smoothPhi α β (Z θ p))) (μ₁.prod μ₂) :=
    ((integrable_const |F 0|).add (hBZ_int.const_mul M₁)).mono'
      (hF_cont.comp (hΦ_cont θ)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        exact (hF_lin _).trans (by gcongr; exact hΦ_bdd θ p))
  let G' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    F' (smoothPhi α β (Z θ p)) *
      ∑ i : I, ∑ j : J, softminWt α (fun k ↦ gordonSoftmax β (Z θ p k)) i *
        softmaxWt β (Z θ p i) j *
        (-Real.sin θ * (∑ a : ι₁, A i j a * p.1 a) + Real.cos θ * (∑ b : ι₂, B i j b * p.2 b))
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, G' θ p ∂(μ₁.prod μ₂)) θ := by
    have hG'_cont : Continuous (G' θ) :=
      (hF'_cont.comp (hΦ_cont θ)).mul (continuous_sum_univ fun i ↦ continuous_sum_univ fun j ↦
        ((hp_cont θ i).mul (hq_cont θ i j)).mul (by fun_prop))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hF_cont.comp (hΦ_cont t)).aestronglyMeasurable)
      (hF_int θ) hG'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_)
      (hBZ_int.const_mul M₁) (ae_of_all _ fun p t _ ↦ ?_)).2
    · rw [Real.norm_eq_abs]; dsimp only [G']; rw [abs_mul]
      have hsum_le : |∑ i : I, ∑ j : J,
          softminWt α (fun k ↦ gordonSoftmax β (Z t p k)) i *
            softmaxWt β (Z t p i) j *
            (-Real.sin t * (∑ a : ι₁, A i j a * p.1 a) +
              Real.cos t * (∑ b : ι₂, B i j b * p.2 b))| ≤ B_Z p := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)).trans (by dsimp only [B_Z]; linarith [hC_log]))
        rw [abs_mul, abs_of_nonneg (mul_nonneg (softminWt_nonneg _ _ _) (softmaxWt_nonneg _ _ _))]
        set pt := softminWt α (fun k ↦ gordonSoftmax β (Z t p k))
        set qt := fun i ↦ softmaxWt β (Z t p i)
        have hpq1 : pt i * qt i j ≤ 1 :=
          (mul_le_of_le_one_left (softmaxWt_nonneg _ _ _) (softminWt_le_one _ _ _)).trans
            (softmaxWt_le_one _ _ _)
        have h1 := abs_add_le (-Real.sin t * (∑ a : ι₁, A i j a * p.1 a))
          (Real.cos t * (∑ b : ι₂, B i j b * p.2 b))
        rw [abs_mul, abs_mul, abs_neg] at h1
        have h2 : |Real.sin t| * |∑ a : ι₁, A i j a * p.1 a| ≤ 1 * |∑ a : ι₁, A i j a * p.1 a| :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg _)
        have h3 : |Real.cos t| * |∑ b : ι₂, B i j b * p.2 b| ≤ 1 * |∑ b : ι₂, B i j b * p.2 b| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg _)
        have habs : |-Real.sin t * (∑ a : ι₁, A i j a * p.1 a) +
              Real.cos t * (∑ b : ι₂, B i j b * p.2 b)| ≤
            |∑ a : ι₁, A i j a * p.1 a| + |∑ b : ι₂, B i j b * p.2 b| + |c i j| := by
          linarith [abs_nonneg (c i j)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hpq1).trans habs
      exact mul_le_mul (hF'_bdd _) hsum_le (abs_nonneg _) hM1
    · have hZ_der (i : I) (j : J) : HasDerivAt (fun s ↦ Z s p i j)
          (-Real.sin t * (∑ a : ι₁, A i j a * p.1 a) +
            Real.cos t * (∑ b : ι₂, B i j b * p.2 b)) t :=
        (((Real.hasDerivAt_cos t).mul_const _).add
          ((Real.hasDerivAt_sin t).mul_const _)).add_const (c i j)
      exact (hF' _).comp t (hasDerivAt_smoothPhi hα hβ hZ_der)
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv φ θ := by
    rw [(hderiv_φ θ).deriv]
    let KA : I → J → I → J → ℝ := fun i₁ j₁ i₂ j₂ ↦ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a
    let KB : I → J → I → J → ℝ := fun i₁ j₁ i₂ j₂ ↦ ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b
    have hkern_int (K : I → J → I → J → ℝ) :
        Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          Real.sin θ * Real.cos θ *
            ibpKern K (F' (smoothPhi α β (Z θ p))) (F'' (smoothPhi α β (Z θ p))) α β
              (softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)))
              (fun i ↦ softmaxWt β (Z θ p i))) (μ₁.prod μ₂) := by
      let B_k : ℝ := |Real.sin θ * Real.cos θ| *
        ((M₂ + 2 * α * M₁) * (∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J, |K i₁ j₁ i₂ j₂|) +
         (α * M₁ + 2 * β * M₁) * (∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J, |K i₁ j₁ i₁ j₂|) +
         β * M₁ * (∑ i₁ : I, ∑ j₁ : J, |K i₁ j₁ i₁ j₁|))
      have hk_cont : Continuous (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          Real.sin θ * Real.cos θ *
            ibpKern K (F' (smoothPhi α β (Z θ p))) (F'' (smoothPhi α β (Z θ p))) α β
              (softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)))
              (fun i ↦ softmaxWt β (Z θ p i))) := by
        dsimp only [ibpKern]
        have hc1 : Continuous (fun p ↦ F'' (smoothPhi α β (Z θ p)) *
            ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
              K i₁ j₁ i₂ j₂ * softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)) i₁ *
                softmaxWt β (Z θ p i₁) j₁ * softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)) i₂ *
                softmaxWt β (Z θ p i₂) j₂) :=
          (hF''_cont.comp (hΦ_cont θ)).mul (continuous_sum_univ fun i₁ ↦
            continuous_sum_univ fun j₁ ↦ continuous_sum_univ fun i₂ ↦
              continuous_sum_univ fun j₂ ↦
                (((((hp_cont θ i₁).const_mul (K i₁ j₁ i₂ j₂)).mul (hq_cont θ i₁ j₁)).mul
                  (hp_cont θ i₂)).mul (hq_cont θ i₂ j₂)))
        have hc2 : Continuous (fun p ↦ α * F' (smoothPhi α β (Z θ p)) *
            ∑ i₁ : I, ∑ j₁ : J, ∑ j₂ : J,
              K i₁ j₁ i₁ j₂ * softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)) i₁ *
                softmaxWt β (Z θ p i₁) j₁ * softmaxWt β (Z θ p i₁) j₂) :=
          ((hF'_cont.comp (hΦ_cont θ)).const_mul α).mul (continuous_sum_univ fun i₁ ↦
            continuous_sum_univ fun j₁ ↦ continuous_sum_univ fun j₂ ↦
              ((((hp_cont θ i₁).const_mul (K i₁ j₁ i₁ j₂)).mul (hq_cont θ i₁ j₁)).mul
                (hq_cont θ i₁ j₂)))
        have hc3 : Continuous (fun p ↦ α * F' (smoothPhi α β (Z θ p)) *
            ∑ i₁ : I, ∑ j₁ : J, ∑ i₂ : I, ∑ j₂ : J,
              K i₁ j₁ i₂ j₂ * softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)) i₁ *
                softmaxWt β (Z θ p i₁) j₁ * softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)) i₂ *
                softmaxWt β (Z θ p i₂) j₂) :=
          ((hF'_cont.comp (hΦ_cont θ)).const_mul α).mul (continuous_sum_univ fun i₁ ↦
            continuous_sum_univ fun j₁ ↦ continuous_sum_univ fun i₂ ↦
              continuous_sum_univ fun j₂ ↦
                (((((hp_cont θ i₁).const_mul (K i₁ j₁ i₂ j₂)).mul (hq_cont θ i₁ j₁)).mul
                  (hp_cont θ i₂)).mul (hq_cont θ i₂ j₂)))
        have hc4 : Continuous (fun p ↦ β * F' (smoothPhi α β (Z θ p)) *
            ∑ i₁ : I, ∑ j₁ : J,
              softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)) i₁ * softmaxWt β (Z θ p i₁) j₁ *
                (K i₁ j₁ i₁ j₁ - ∑ j₂ : J, K i₁ j₁ i₁ j₂ * softmaxWt β (Z θ p i₁) j₂)) :=
          ((hF'_cont.comp (hΦ_cont θ)).const_mul β).mul (continuous_sum_univ fun i₁ ↦
            continuous_sum_univ fun j₁ ↦
              ((hp_cont θ i₁).mul (hq_cont θ i₁ j₁)).mul
                (Continuous.sub continuous_const
                  (continuous_sum_univ fun j₂ ↦ (hq_cont θ i₁ j₂).const_mul (K i₁ j₁ i₁ j₂))))
        exact (((hc1.sub hc2).add hc3).add hc4).const_mul (Real.sin θ * Real.cos θ)
      refine (integrable_const B_k).mono' hk_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (ibpKern_bound K hα hβ (hF'_bdd _) (hF''_bdd _) _ (softminWt_nonneg _ _)
          (softminWt_le_one _ _) _ (fun i j ↦ softmaxWt_nonneg _ _ j)
          (fun i j ↦ softmaxWt_le_one _ _ j)) (abs_nonneg _)
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ j : J, ∑ b : ι₂, B i j b * (p.2 b *
          (F' (smoothPhi α β (Z θ p)) *
            softminWt α (fun k ↦ gordonSoftmax β (Z θ p k)) i *
            softmaxWt β (Z θ p i) j))) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦
          ((((integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)).const_mul M₁).mono'
            (((continuous_apply b).comp continuous_snd).mul
              (((hF'_cont.comp (hΦ_cont θ)).mul (hp_cont θ i)).mul
                (hq_cont θ i j))).aestronglyMeasurable
            (ae_of_all _ fun p ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply]
              rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_mul, abs_mul, abs_of_nonneg (softminWt_nonneg _ _ _),
                abs_of_nonneg (softmaxWt_nonneg _ _ _)]
              calc |F' (smoothPhi α β (Z θ p))| * softminWt α _ i * softmaxWt β _ j
                  ≤ M₁ * 1 * 1 := mul_le_mul (mul_le_mul (hF'_bdd _) (softminWt_le_one _ _ _)
                    (softminWt_nonneg _ _ _) hM1) (softmaxWt_le_one _ _ _)
                    (softmaxWt_nonneg _ _ _) (mul_nonneg hM1 zero_le_one)
                _ = M₁ := by ring)).const_mul _
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ j : J, ∑ a : ι₁, A i j a * (p.1 a *
          (F' (smoothPhi α β (Z θ p)) *
            softminWt α (fun k ↦ gordonSoftmax β (Z θ p k)) i *
            softmaxWt β (Z θ p i) j))) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦
          ((((integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)).const_mul M₁).mono'
            (((continuous_apply a).comp continuous_fst).mul
              (((hF'_cont.comp (hΦ_cont θ)).mul (hp_cont θ i)).mul
                (hq_cont θ i j))).aestronglyMeasurable
            (ae_of_all _ fun p ↦ by
              dsimp only [Pi.mul_apply, Function.comp_apply]
              rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_mul, abs_mul, abs_of_nonneg (softminWt_nonneg _ _ _),
                abs_of_nonneg (softmaxWt_nonneg _ _ _)]
              calc |F' (smoothPhi α β (Z θ p))| * softminWt α _ i * softmaxWt β _ j
                  ≤ M₁ * 1 * 1 := mul_le_mul (mul_le_mul (hF'_bdd _) (softminWt_le_one _ _ _)
                    (softminWt_nonneg _ _ _) hM1) (softmaxWt_le_one _ _ _)
                    (softmaxWt_nonneg _ _ _) (mul_nonneg hM1 zero_le_one)
                _ = M₁ := by ring)).const_mul _
    have hG'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : G' θ p =
        (Real.cos θ * ∑ i : I, ∑ j : J, ∑ b : ι₂, B i j b * (p.2 b *
          (F' (smoothPhi α β (Z θ p)) *
            softminWt α (fun k ↦ gordonSoftmax β (Z θ p k)) i *
            softmaxWt β (Z θ p i) j))) -
        Real.sin θ * ∑ i : I, ∑ j : J, ∑ a : ι₁, A i j a * (p.1 a *
          (F' (smoothPhi α β (Z θ p)) *
            softminWt α (fun k ↦ gordonSoftmax β (Z θ p k)) i *
            softmaxWt β (Z θ p i) j)) := by
      dsimp only [G']; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ j : J, ∑ b : ι₂, B i j b * (p.2 b *
          (F' (smoothPhi α β (Z θ p)) *
            softminWt α (fun k ↦ gordonSoftmax β (Z θ p k)) i *
            softmaxWt β (Z θ p i) j)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ *
          ibpKern KB (F' (smoothPhi α β (Z θ p))) (F'' (smoothPhi α β (Z θ p))) α β
            (softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)))
            (fun i ↦ softmaxWt β (Z θ p i)) ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul, integral_prod _ (hkern_int KB)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_smoothPhi_ibp_factor hα hβ hF'' hF''_cont hF'_bdd hF''_bdd
        B (fun i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) + c i j) (Real.sin θ)
      have hZeq (h : ι₂ → ℝ) :
          (fun i j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) +
            (Real.cos θ * (∑ a : ι₁, A i j a * g a) + c i j)) = Z θ (g, h) := by
        funext i j; dsimp only [Z]; ring
      have hZeq' (h : ι₂ → ℝ) (i : I) :
          (fun j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) +
            (Real.cos θ * (∑ a : ι₁, A i j a * g a) + c i j)) = Z θ (g, h) i :=
        congrFun (hZeq h) i
      simp only [hZeq, hZeq'] at hibp
      change Real.cos θ * _ = _
      rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ j : J, ∑ a : ι₁, A i j a * (p.1 a *
          (F' (smoothPhi α β (Z θ p)) *
            softminWt α (fun k ↦ gordonSoftmax β (Z θ p k)) i *
            softmaxWt β (Z θ p i) j)) ∂(μ₁.prod μ₂) =
        ∫ p, Real.sin θ * Real.cos θ *
          ibpKern KA (F' (smoothPhi α β (Z θ p))) (F'' (smoothPhi α β (Z θ p))) α β
            (softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)))
            (fun i ↦ softmaxWt β (Z θ p i)) ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hkern_int KA)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_smoothPhi_ibp_factor hα hβ hF'' hF''_cont hF'_bdd hF''_bdd
        A (fun i j ↦ Real.sin θ * (∑ b : ι₂, B i j b * h b) + c i j) (Real.cos θ)
      have hZeq (g : ι₁ → ℝ) :
          (fun i j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) +
            (Real.sin θ * (∑ b : ι₂, B i j b * h b) + c i j)) = Z θ (g, h) := by
        funext i j; dsimp only [Z]; ring
      have hZeq' (g : ι₁ → ℝ) (i : I) :
          (fun j ↦ Real.cos θ * (∑ a : ι₁, A i j a * g a) +
            (Real.sin θ * (∑ b : ι₂, B i j b * h b) + c i j)) = Z θ (g, h) i :=
        congrFun (hZeq g) i
      simp only [hZeq, hZeq'] at hibp
      change Real.sin θ * _ = _
      rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    simp_rw [hG'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub (hkern_int KB) (hkern_int KA)]
    refine integral_nonneg fun p ↦ ?_; change 0 ≤ _ - _; rw [sub_nonneg]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hvar' : ∀ i j, KA i j i j = KB i j i j := fun i j ↦ by
      simpa only [KA, KB, sq] using hvar i j
    have hksub := ibpKern_sub_nonneg hvar' hrow hcross hα hβ
      (hF'_nonpos (smoothPhi α β (Z θ p)))
      (hF''_nonneg (smoothPhi α β (Z θ p)))
      (hF''_add (smoothPhi α β (Z θ p)))
      (softminWt α (fun i ↦ gordonSoftmax β (Z θ p i)))
      (softminWt_nonneg _ _) (softminWt_le_one _ _)
      (fun i ↦ softmaxWt β (Z θ p i)) (fun i ↦ softmaxWt_nonneg _ _)
    nlinarith [mul_nonneg hsin hcos]
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, F (smoothPhi α β (X g)) ∂μ₁ := by
    dsimp only [φ, Z, X]
    simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, F (smoothPhi α β (Y h)) ∂μ₂ := by
    dsimp only [φ, Z, Y]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at h0le

/-- **Smooth softmin–softmax Kahane–Gordon Gaussian comparison.** For any `α, β > 0`, if `A` and
`B` have matching variances, `A` has smaller or equal within-row covariances than `B`, and `B` has
smaller or equal cross-row covariances than `A`, then
`𝔼[gordonSoftmin α (gordonSoftmax β Y)] ≤ 𝔼[gordonSoftmin α (gordonSoftmax β X)]`. -/
theorem kahane_gordon_integral_le_of_cov_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (c : I → J → ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hrow : ∀ i j₁ j₂, ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcross : ∀ i₁ j₁ i₂ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ h, gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ b : ι₂, B i j b * h b + c i j)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
      ∫ g, gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ a : ι₁, A i j a * g a + c i j)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  have h := kahane_gordon_smooth_integral_le A B c hvar hrow hcross hα hβ
    (F := fun u ↦ -u) (F' := fun _ ↦ -1) (F'' := fun _ ↦ 0)
    (fun u ↦ (hasDerivAt_id u).neg) (fun _ ↦ hasDerivAt_const _ _) continuous_const
    (fun _ ↦ by norm_num) (fun _ ↦ le_rfl) (fun _ ↦ by linarith)
    (M₁ := 1) (M₂ := 0) (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
  simpa only [integral_neg, neg_le_neg_iff] using h

end GaussianIBP

/-! ### 3. Finite-index Kahane–Gordon minimax theorems -/

section FiniteMinimax

private lemma integrable_inf'_sup'_linear_pi_gaussianReal {I J ι : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) (c : I → J → ℝ) :
    Integrable (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by fun_prop
  refine (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_abs_linear_pi_gaussianReal (C i j)).add (integrable_const |c i j|)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : I ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : J ↦ ∑ a : ι, C i₀ j a * x a + c i₀ j)
  rw [hi₀, hj₀]
  exact ((abs_add_le _ _).trans (Finset.single_le_sum
    (f := fun j ↦ |∑ a : ι, C i₀ j a * x a| + |c i₀ j|)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j₀))).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j : J, (|∑ a : ι, C i j a * x a| + |c i j|))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ i₀))

private lemma integrable_softmin_softmax_pi_gaussianReal {I J ι : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype ι]
    (C : I → J → ι → ℝ) (c : I → J → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (fun x : ι → ℝ ↦
        gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ a : ι, C i j a * x a + c i j))
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hcont : Continuous (fun x : ι → ℝ ↦
      gordonSoftmin α (fun i ↦ gordonSoftmax β fun j ↦ ∑ a : ι, C i j a * x a + c i j)) :=
    continuous_smoothPhi (fun i j ↦ by fun_prop) α β
  set C_log : ℝ := α⁻¹ * Real.log (Fintype.card I) + β⁻¹ * Real.log (Fintype.card J)
  have hC_log : 0 ≤ C_log := add_nonneg
    (mul_nonneg (inv_nonneg.mpr hα.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))))
    (mul_nonneg (inv_nonneg.mpr hβ.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))))
  refine (((integrable_inf'_sup'_linear_pi_gaussianReal C c).abs).add
      (integrable_const C_log)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  have hc1 : 0 ≤ α⁻¹ * Real.log (Fintype.card I) :=
    mul_nonneg (inv_nonneg.mpr hα.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
  have hc2 : 0 ≤ β⁻¹ * Real.log (Fintype.card J) :=
    mul_nonneg (inv_nonneg.mpr hβ.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J)))
  constructor <;>
    linarith [inf'_sup'_sub_le_softmin_softmax hα hβ (fun i j ↦ ∑ a : ι, C i j a * x a + c i j),
      softmin_softmax_le_inf'_sup'_add hα hβ (fun i j ↦ ∑ a : ι, C i j a * x a + c i j),
      neg_abs_le (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j),
      le_abs_self (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι, C i j a * x a + c i j)]

/-- **Kahane–Gordon Gaussian minimax comparison (expectation).** For finite index sets `I, J`, if
`A` and `B` satisfy variance equality, same-row covariance inequality `cov_A ≤ cov_B`, and
cross-row covariance inequality `cov_B ≤ cov_A` (`i₁ ≠ i₂`), then
`𝔼[min_i max_j (∑_b B_{ijb} h_b + c_{ij})] ≤ 𝔼[min_i max_j (∑_a A_{ija} g_a + c_{ij})]`. -/
theorem gordon_minimax_integral_le
    {I J ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype ι₁] [Fintype ι₂]
    (A : I → J → ι₁ → ℝ) (B : I → J → ι₂ → ℝ) (c : I → J → ℝ)
    (hvar : ∀ i j, ∑ a : ι₁, A i j a ^ 2 = ∑ b : ι₂, B i j b ^ 2)
    (hrow : ∀ i j₁ j₂, ∑ a : ι₁, A i j₁ a * A i j₂ a ≤ ∑ b : ι₂, B i j₁ b * B i j₂ b)
    (hcross : ∀ i₁ j₁ i₂ j₂, i₁ ≠ i₂ →
      ∑ b : ι₂, B i₁ j₁ b * B i₂ j₂ b ≤ ∑ a : ι₁, A i₁ j₁ a * A i₂ j₂ a) :
    ∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j)
      ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) ≤
    ∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j)
      ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hX_int := integrable_inf'_sup'_linear_pi_gaussianReal A c
  have hY_int := integrable_inf'_sup'_linear_pi_gaussianReal B c
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set cI : ℝ := Real.log (Fintype.card I)
  set cJ : ℝ := Real.log (Fintype.card J)
  have hcI : 0 ≤ cI := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  have hcJ : 0 ≤ cJ := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := J))
  set α : ℝ := 2 * (cI + 1) / ε; have hα : 0 < α := div_pos (by linarith) hε
  set β : ℝ := 2 * (cJ + 1) / ε; have hβ : 0 < β := div_pos (by linarith) hε
  have h1 : (∫ h, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j) ∂μ₂) -
      α⁻¹ * cI ≤
      ∫ h, gordonSoftmin α (fun i ↦
        gordonSoftmax β fun j ↦ ∑ b : ι₂, B i j b * h b + c i j) ∂μ₂ := by
    calc _ = ∫ h, ((Finset.univ.inf' Finset.univ_nonempty fun i ↦
              Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ b : ι₂, B i j b * h b + c i j) -
            α⁻¹ * cI) ∂μ₂ := by
          rw [integral_sub hY_int (integrable_const _), integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (hY_int.sub (integrable_const _))
          (integrable_softmin_softmax_pi_gaussianReal B c hα hβ) fun h ↦
          inf'_sup'_sub_le_softmin_softmax hα hβ (fun i j ↦ ∑ b : ι₂, B i j b * h b + c i j)
  have h2 : (∫ g, gordonSoftmin α (fun i ↦
        gordonSoftmax β fun j ↦ ∑ a : ι₁, A i j a * g a + c i j) ∂μ₁) ≤
      (∫ g, (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j) ∂μ₁) +
      β⁻¹ * cJ := by
    calc _ ≤ ∫ g, ((Finset.univ.inf' Finset.univ_nonempty fun i ↦
              Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ a : ι₁, A i j a * g a + c i j) +
            β⁻¹ * cJ) ∂μ₁ :=
          integral_mono (integrable_softmin_softmax_pi_gaussianReal A c hα hβ)
            (hX_int.add (integrable_const _)) fun g ↦
            softmin_softmax_le_inf'_sup'_add hα hβ (fun i j ↦ ∑ a : ι₁, A i j a * g a + c i j)
      _ = _ := by
          rw [integral_add hX_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hαc : α⁻¹ * cI ≤ ε / 2 := by
    rw [show α⁻¹ * cI = (ε / 2) * (cI / (cI + 1)) by dsimp only [α]; field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have hβc : β⁻¹ * cJ ≤ ε / 2 := by
    rw [show β⁻¹ * cJ = (ε / 2) * (cJ / (cJ + 1)) by dsimp only [β]; field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  linarith [kahane_gordon_integral_le_of_cov_le A B c hvar hrow hcross hα hβ]

end FiniteMinimax

end ProbabilityTheory
