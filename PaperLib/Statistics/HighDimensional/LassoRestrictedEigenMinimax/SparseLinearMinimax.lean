module

public import PaperLib.Statistics.HighDimensional.LassoRestrictedEigenMinimax.FanoAssouadMinimax
public import PaperLib.Statistics.HighDimensional.SparseRegression

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import PaperLib.Statistics.HighDimensional.SparsePacking
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gilbert–Varshamov Minimax Lower Bounds for High-Dimensional Sparse Linear Regression

Self-contained development of non-asymptotic minimax lower bounds for high-dimensional sparse
Gaussian linear regression across all sparsity regimes `1 ≤ s ≤ p`:

1. **Sparse parameter ball and Gaussian regression family**:
   - `PaperLib.Statistics.SnellQuantileLassoMinimax.sparseBall`: the `s`-sparse subset
     `{β : Fin p → ℝ | (Finset.univ.filter (β · ≠ 0)).card ≤ s}` with `sparseBall_def`,
     `mem_sparseBall`, `zero_mem_sparseBall`, `sparseBall_mono`, and `sparseBall_zero`.
   - `PaperLib.Statistics.SnellQuantileLassoMinimax.sparseLinearRegressionFamily`: product Gaussian
     model `Measure.pi fun i ↦ gaussianReal ((X *ᵥ β) i) (Real.toNNReal (σ ^ 2))` with
     `sparseLinearRegressionFamily_def`, `sparseLinearRegressionFamily_apply`,
     `isProbabilityMeasure_sparseLinearRegressionFamily`, and closed-form relative entropy
     `klDiv_sparseLinearRegressionFamily`.
2. **Minimax lower bounds across all `1 ≤ s ≤ p`**:
   - `sparseLinearRegression_varshamovGilbert_minimaxLowerBound` and
     `sparseLinearRegression_varshamovGilbert_minimaxLowerBound_real` (in
     `PaperLib.Statistics.SnellQuantileLassoMinimax`): `ℓ₂`-estimation minimax lower bounds
     scaling as `s * log (e * p / s) * σ ^ 2 / (n * κUp ^ 2)` under a `2 * s`-sparse upper
     eigenvalue bound on `X`.
   - `sparseLinearRegression_prediction_minimaxLowerBound` and
     `sparseLinearRegression_prediction_minimaxLowerBound_real` (in
     `PaperLib.Statistics.SnellQuantileLassoMinimax`): prediction-error minimax lower bounds
     scaling as `κLo ^ 2 * s * log (e * p / s) * σ ^ 2 / (n * κUp ^ 2)` when `X` also obeys a
     `2 * s`-sparse lower eigenvalue bound.

## Main declarations

In `namespace PaperLib.Statistics.SnellQuantileLassoMinimax`:

- `sparseBall`, `sparseLinearRegressionFamily`, `klDiv_sparseLinearRegressionFamily`
- `sparseLinearRegression_varshamovGilbert_minimaxLowerBound`
- `sparseLinearRegression_varshamovGilbert_minimaxLowerBound_real`
- `sparseLinearRegression_prediction_minimaxLowerBound`
- `sparseLinearRegression_prediction_minimaxLowerBound_real`

## References

- G. Raskutti, M. J. Wainwright, and B. Yu (2011), *Minimax Rates of Estimation for
  High-Dimensional Linear Regression Over $\ell_q$-Balls*,
  IEEE Trans. Inform. Theory 57(10), 6976–6994, `doi:10.1109/tit.2011.2165799`.
- M. J. Wainwright (2019), *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*,
  Cambridge University Press, `doi:10.1017/9781108627771`.
- A. B. Tsybakov (2009), *Introduction to Nonparametric Estimation*,
  Springer, `doi:10.1007/b13794`.
- P. Bühlmann and S. van de Geer (2011), *Statistics for High-Dimensional Data*,
  Springer, `doi:10.1007/978-3-642-20192-9`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Matrix PaperLib.Matrix
open _root_.Statistics.SnellQuantileLassoMinimax (minimaxRiskENNReal minimaxRisk minimaxRisk_def
  minimaxRiskENNReal_le_of_estimator minimaxRisk_le_of_estimator isLossSeparated_of_isSemimetric
  leCam_kl_minimaxLowerBound fanoAssouad_klHamming_minimaxLowerBound)
open scoped ENNReal NNReal BigOperators

namespace PaperLib.Statistics.SnellQuantileLassoMinimax

/-! ### Section 1: Sparse Ball and Sparse Gaussian Linear Regression Family -/

section SparseModelDefs

/-- The set of `s`-sparse vectors in `Fin p → ℝ`, consisting of all `β` having at most `s` nonzero
coordinates. -/
@[expose] def sparseBall (p s : ℕ) : Set (Fin p → ℝ) :=
  {β | (Finset.univ.filter fun j ↦ β j ≠ 0).card ≤ s}

/-- Definitional unfolding of `sparseBall`. -/
theorem sparseBall_def (p s : ℕ) :
    sparseBall p s = {β | (Finset.univ.filter fun j ↦ β j ≠ 0).card ≤ s} := by rfl

/-- Membership characterization of `sparseBall`. -/
@[grind =] theorem mem_sparseBall {p s : ℕ} {β : Fin p → ℝ} :
    β ∈ sparseBall p s ↔ (Finset.univ.filter fun j ↦ β j ≠ 0).card ≤ s := Iff.rfl

/-- The zero vector belongs to `sparseBall p s` for every `p` and `s`. -/
theorem zero_mem_sparseBall (p s : ℕ) : (0 : Fin p → ℝ) ∈ sparseBall p s := by
  simp [mem_sparseBall]

/-- Monotonicity of `sparseBall p s` in the sparsity level `s`. -/
theorem sparseBall_mono (p : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    sparseBall p s₁ ⊆ sparseBall p s₂ := fun _ hβ ↦ (mem_sparseBall.mp hβ).trans hs

/-- The `0`-sparse ball contains only the zero vector. -/
@[simp] theorem sparseBall_zero (p : ℕ) : sparseBall p 0 = {0} := by
  ext β
  simp only [mem_sparseBall, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, not_not, Set.mem_singleton_iff]
  exact ⟨fun h ↦ funext h, fun h j ↦ by simp [h]⟩

/-- Product Gaussian linear regression family `y ~ N(X *ᵥ β, σ² I_n)` on `Fin n → ℝ`. -/
@[expose] def sparseLinearRegressionFamily {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ)
    (β : Fin p → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal ((X *ᵥ β) i) (Real.toNNReal (σ ^ 2))

/-- Definitional unfolding of `sparseLinearRegressionFamily` as a function of `β`. -/
theorem sparseLinearRegressionFamily_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) :
    sparseLinearRegressionFamily X σ =
      fun β ↦ Measure.pi fun i ↦ gaussianReal ((X *ᵥ β) i) (Real.toNNReal (σ ^ 2)) := by rfl

/-- Evaluation of `sparseLinearRegressionFamily` at a parameter vector `β`. -/
theorem sparseLinearRegressionFamily_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ)
    (β : Fin p → ℝ) : sparseLinearRegressionFamily X σ β =
      Measure.pi fun i ↦ gaussianReal ((X *ᵥ β) i) (Real.toNNReal (σ ^ 2)) := by rfl

/-- Every distribution in `sparseLinearRegressionFamily` is a probability measure. -/
instance isProbabilityMeasure_sparseLinearRegressionFamily {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (σ : ℝ) (β : Fin p → ℝ) :
    IsProbabilityMeasure (sparseLinearRegressionFamily X σ β) := by
  rw [sparseLinearRegressionFamily_apply]
  infer_instance

/-- Exact Kullback–Leibler divergence between two Gaussian linear regression distributions with
common noise standard deviation `σ > 0`. -/
theorem klDiv_sparseLinearRegressionFamily {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {σ : ℝ}
    (hσ : 0 < σ) (β₁ β₂ : Fin p → ℝ) :
    klDiv (sparseLinearRegressionFamily X σ β₁) (sparseLinearRegressionFamily X σ β₂) =
      ENNReal.ofReal ((n : ℝ) * designNormSq X (β₁ - β₂) / (2 * σ ^ 2)) := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by
    intro h
    have hval : (Real.toNNReal (σ ^ 2) : ℝ) = 0 := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ (sq_nonneg σ)] at hval
    exact (pow_pos hσ 2).ne' hval
  rw [sparseLinearRegressionFamily_apply, sparseLinearRegressionFamily_apply,
    InformationTheory.klDiv_pi_gaussianReal (X *ᵥ β₁) (X *ᵥ β₂) (fun _ ↦ hv) (fun _ ↦ hv)]
  congr 1
  rcases eq_or_ne n 0 with rfl | hn
  · simp [designNormSq_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hσ2 : (σ ^ 2 : ℝ) ≠ 0 := (pow_pos hσ 2).ne'
    have hterm : ∀ i : Fin n,
        Real.log ((Real.toNNReal (σ ^ 2) : ℝ) / (Real.toNNReal (σ ^ 2) : ℝ)) +
          ((Real.toNNReal (σ ^ 2) : ℝ) + ((X *ᵥ β₁) i - (X *ᵥ β₂) i) ^ 2) /
            (Real.toNNReal (σ ^ 2) : ℝ) - 1 =
          ((X *ᵥ (β₁ - β₂)) i) ^ 2 / σ ^ 2 := fun i ↦ by
      rw [Real.coe_toNNReal _ (sq_nonneg σ), div_self hσ2, Real.log_one, zero_add,
        add_div, div_self hσ2, add_sub_cancel_left, Matrix.mulVec_sub, Pi.sub_apply]
    simp_rw [hterm]
    rw [designNormSq_def, Fintype.card_fin, ← Finset.sum_div]
    field_simp [hn_ne, hσ.ne']

end SparseModelDefs

/-! ### Section 2: Semimetric, Logarithmic, and Separation Helpers -/

section Helpers

private lemma vecL2Dist_symm {κ : Type*} [Fintype κ] (u v : κ → ℝ) :
    Real.sqrt (vecL2NormSq (u - v)) = Real.sqrt (vecL2NormSq (v - u)) := by
  rw [show u - v = -(v - u) by abel, vecL2NormSq_neg]

private lemma vecL2Dist_tri {κ : Type*} [Fintype κ] (u w v : κ → ℝ) :
    Real.sqrt (vecL2NormSq (u - v)) ≤
      Real.sqrt (vecL2NormSq (u - w)) + Real.sqrt (vecL2NormSq (w - v)) := by
  let a : κ → ℝ := u - w
  let b : κ → ℝ := w - v
  have hab : u - v = a + b := by
    ext j; dsimp only [a, b]; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hab, ← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hdot : ∑ j : κ, a j * b j ≤ Real.sqrt (vecL2NormSq a) * Real.sqrt (vecL2NormSq b) := by
    have hsq : (∑ j : κ, a j * b j) ^ 2 ≤
        (Real.sqrt (vecL2NormSq a) * Real.sqrt (vecL2NormSq b)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (vecL2NormSq_nonneg a), Real.sq_sqrt (vecL2NormSq_nonneg b),
        vecL2NormSq_def, vecL2NormSq_def]
      exact hcs
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hexp : vecL2NormSq (a + b) =
      vecL2NormSq a + 2 * ∑ j : κ, a j * b j + vecL2NormSq b := by
    simp only [vecL2NormSq_def, Pi.add_apply]
    calc ∑ j : κ, (a j + b j) ^ 2
        = ∑ j : κ, (a j ^ 2 + (2 * (a j * b j) + b j ^ 2)) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : κ, a j ^ 2 + (2 * ∑ j : κ, a j * b j + ∑ j : κ, b j ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by ring
  rw [hexp, add_sq, Real.sq_sqrt (vecL2NormSq_nonneg a), Real.sq_sqrt (vecL2NormSq_nonneg b)]
  linarith

private lemma designDist_eq_mul_vecL2Dist {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (u v : κ → ℝ) :
    Real.sqrt (designNormSq X (u - v)) =
      Real.sqrt (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (vecL2NormSq (X *ᵥ u - X *ᵥ v)) := by
  rw [designNormSq_def, one_div, Matrix.mulVec_sub, ← vecL2NormSq_def,
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]

private lemma designDist_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (u v : κ → ℝ) :
    Real.sqrt (designNormSq X (u - v)) = Real.sqrt (designNormSq X (v - u)) := by
  rw [designDist_eq_mul_vecL2Dist, designDist_eq_mul_vecL2Dist, vecL2Dist_symm]

private lemma designDist_tri {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (u w v : κ → ℝ) :
    Real.sqrt (designNormSq X (u - v)) ≤
      Real.sqrt (designNormSq X (u - w)) + Real.sqrt (designNormSq X (w - v)) := by
  rw [designDist_eq_mul_vecL2Dist X u v, designDist_eq_mul_vecL2Dist X u w,
    designDist_eq_mul_vecL2Dist X w v, ← mul_add]
  exact mul_le_mul_of_nonneg_left (vecL2Dist_tri (X *ᵥ u) (X *ᵥ w) (X *ᵥ v)) (Real.sqrt_nonneg _)

private lemma support_sub_card_le {p s : ℕ} {β₁ β₂ : Fin p → ℝ}
    (h₁ : β₁ ∈ sparseBall p s) (h₂ : β₂ ∈ sparseBall p s) :
    (Finset.univ.filter fun j ↦ (β₁ - β₂) j ≠ 0).card ≤ 2 * s := by
  have hsub : (Finset.univ.filter fun j ↦ (β₁ - β₂) j ≠ 0) ⊆
      (Finset.univ.filter fun j ↦ β₁ j ≠ 0) ∪ (Finset.univ.filter fun j ↦ β₂ j ≠ 0) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot
    push Not at hnot
    have h1 : β₁ j = 0 := hnot.1 (Finset.mem_univ j)
    have h2 : β₂ j = 0 := hnot.2 (Finset.mem_univ j)
    exact hj.2 (by simp [h1, h2])
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc₁ := mem_sparseBall.mp h₁
  have hc₂ := mem_sparseBall.mp h₂
  omega

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]

private lemma log_exp_mul_div_le_three {p s : ℕ} (hs : 1 ≤ s) (hp : p < 4 * s) :
    Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤ 3 := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hps : (p : ℝ) / (s : ℝ) ≤ 4 := by
    rw [div_le_iff₀ hs_pos]
    exact_mod_cast (by omega : p ≤ 4 * s)
  have hmul : Real.exp 1 * (p : ℝ) / (s : ℝ) ≤ Real.exp 1 * 4 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hps (Real.exp_pos 1).le
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · have : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
    have hle := Real.log_le_log (by positivity) hmul
    rw [Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp, log_four_eq] at hle
    linarith [log_two_le_one]

private lemma log_exp_mul_div_le_two_mul_log_div {p s : ℕ} (hs : 1 ≤ s) (hp : 4 * s ≤ p) :
    Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤ 2 * Real.log ((p : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hge4 : (4 : ℝ) ≤ (p : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]
    exact_mod_cast hp
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((p : ℝ) / (s : ℝ)) := by
    have h := Real.log_le_log (by norm_num) hge4
    rw [log_four_eq] at h
    linarith [log_two_ge_half]
  rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  linarith

private lemma sep_of_vecL2_lower {p s : ℕ} {d : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} {cLo r0 : ℝ}
    (hd_nonneg : ∀ a b, 0 ≤ d a b) (hd_symm : ∀ a b, d a b = d b a)
    (hd_tri : ∀ a b c, d a c ≤ d a b + d b c) (hcLo : 0 < cLo) (hr0 : 0 ≤ r0)
    (hLo : ∀ β₁ ∈ sparseBall p s, ∀ β₂ ∈ sparseBall p s,
      cLo ^ 2 * vecL2NormSq (β₁ - β₂) ≤ d β₁ β₂ ^ 2)
    {β₁ β₂ : Fin p → ℝ} (h₁ : β₁ ∈ sparseBall p s) (h₂ : β₂ ∈ sparseBall p s)
    (hsep : r0 ≤ vecL2NormSq (β₁ - β₂)) :
    ∀ θ : Fin p → ℝ, ENNReal.ofReal (cLo ^ 2 * r0 / 4) ≤
      max (ENNReal.ofReal (d β₁ θ ^ 2)) (ENNReal.ofReal (d β₂ θ ^ 2)) := by
  have hsq : (cLo * Real.sqrt r0) ^ 2 ≤ d β₁ β₂ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hr0]
    exact (mul_le_mul_of_nonneg_left hsep (sq_nonneg cLo)).trans (hLo β₁ h₁ β₂ h₂)
  have hd_ge : 2 * (cLo * Real.sqrt r0 / 2) ≤ d β₁ β₂ := by
    have h1 := (abs_le_of_sq_le_sq' hsq (hd_nonneg β₁ β₂)).2
    linarith
  have hphi := isLossSeparated_of_isSemimetric hd_symm hd_tri
    (Φ := fun t ↦ t ^ 2) (L := fun u v ↦ ENNReal.ofReal (d u v ^ 2))
    (fun _ hx _ _ hxy ↦ pow_le_pow_left₀ hx hxy 2) (by positivity)
    (fun _ _ ↦ le_rfl) hd_ge
  have heq : (cLo * Real.sqrt r0 / 2) ^ 2 = cLo ^ 2 * r0 / 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hr0]; ring
  simpa only [heq] using hphi

private lemma klDiv_to_zero_le {n p s : ℕ} {X : Matrix (Fin n) (Fin p) ℝ} {σ κUp : ℝ}
    (hσ : 0 < σ)
    (hX : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v)
    {β : Fin p → ℝ} (hβ : β ∈ sparseBall p s) :
    klDiv (sparseLinearRegressionFamily X σ β) (sparseLinearRegressionFamily X σ 0) ≤
      ENNReal.ofReal ((n : ℝ) * κUp ^ 2 * vecL2NormSq β / (2 * σ ^ 2)) := by
  rw [klDiv_sparseLinearRegressionFamily X hσ β 0, sub_zero]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsupp : (Finset.univ.filter fun j ↦ β j ≠ 0).card ≤ 2 * s :=
    (mem_sparseBall.mp hβ).trans (by omega)
  have hdes := hX β hsupp
  rw [show (n : ℝ) * κUp ^ 2 * vecL2NormSq β / (2 * σ ^ 2) =
      (n : ℝ) * (κUp ^ 2 * vecL2NormSq β) / (2 * σ ^ 2) by ring]
  gcongr

end Helpers

/-! ### Section 3: Four-Regime Master Minimax Lower Bound -/

section MasterLowerBound

private lemma sparseLinear_minimax_regime_small {n p s : ℕ} (hs : 1 ≤ s) (hsp : s ≤ p)
    (hn : 1 ≤ n) (hp : p < 4 * s) (hs16 : s < 16)
    {σ κUp cLo : ℝ} (hσ : 0 < σ) (hκUp : 0 < κUp) (hcLo : 0 < cLo)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v)
    {d : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hd_nonneg : ∀ a b, 0 ≤ d a b)
    (hd_symm : ∀ a b, d a b = d b a) (hd_tri : ∀ a b c, d a c ≤ d a b + d b c)
    (hLo : ∀ β₁ ∈ sparseBall p s, ∀ β₂ ∈ sparseBall p s,
      cLo ^ 2 * vecL2NormSq (β₁ - β₂) ≤ d β₁ β₂ ^ 2) :
    ENNReal.ofReal ((1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
        Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)) ≤
      minimaxRiskENNReal (sparseBall p s) (sparseLinearRegressionFamily X σ)
        (fun β₁ β₂ ↦ ENNReal.ofReal (d β₁ β₂ ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let j0 : Fin p := ⟨0, by omega⟩
  let a : ℝ := σ / (Real.sqrt n * κUp)
  have : 0 < a := by positivity
  have ha_sq : a ^ 2 = σ ^ 2 / ((n : ℝ) * κUp ^ 2) := by
    dsimp only [a]; rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
  let θ₁ : Fin p → ℝ := a • Pi.single j0 1
  have hθ₁_mem : θ₁ ∈ sparseBall p s := by
    rw [mem_sparseBall]
    have hsub : (Finset.univ.filter fun j : Fin p ↦ θ₁ j ≠ 0) ⊆ {j0} := by
      intro j hj
      rw [Finset.mem_singleton]
      by_contra hne
      exact (Finset.mem_filter.mp hj).2 (by simp [θ₁, Pi.single_eq_of_ne hne])
    exact (Finset.card_le_card hsub).trans (by simp [hs])
  have hnorm : vecL2NormSq (θ₁ - 0) = a ^ 2 := by
    rw [sub_zero, vecL2NormSq_def, Finset.sum_eq_single j0]
    · simp [θ₁]
    · intro j _ hne; simp [θ₁, Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have hsep := sep_of_vecL2_lower hd_nonneg hd_symm hd_tri hcLo (sq_nonneg a) hLo hθ₁_mem
    (zero_mem_sparseBall p s) hnorm.ge
  have hkl : klDiv (sparseLinearRegressionFamily X σ θ₁)
      (sparseLinearRegressionFamily X σ 0) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    refine (klDiv_to_zero_le hσ hX hθ₁_mem).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnorm0 : vecL2NormSq θ₁ = a ^ 2 := by simpa only [sub_zero] using hnorm
    rw [hnorm0, ha_sq]
    field_simp [hn_pos.ne', hκUp.ne', hσ.ne']
    norm_num
  have hkl_ne : klDiv (sparseLinearRegressionFamily X σ θ₁)
      (sparseLinearRegressionFamily X σ 0) ≠ ⊤ :=
    (hkl.trans_lt ENNReal.ofReal_lt_top).ne
  have hlc := leCam_kl_minimaxLowerBound (Θ₀ := sparseBall p s)
    (P := sparseLinearRegressionFamily X σ)
    (L := fun β₁ β₂ ↦ ENNReal.ofReal (d β₁ β₂ ^ 2))
    (r := cLo ^ 2 * a ^ 2 / 4) (by positivity) hθ₁_mem (zero_mem_sparseBall p s) hsep
  rw [ProbabilityTheory.one_sub_div_two_rpow_half_eq_ofReal hkl_ne,
    ← ENNReal.ofReal_mul (by positivity)] at hlc
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlc
  have hkl_toReal : (klDiv (sparseLinearRegressionFamily X σ θ₁)
      (sparseLinearRegressionFamily X σ 0)).toReal ≤ 1 / 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl).trans_eq (ENNReal.toReal_ofReal (by norm_num))
  have hsqrt : Real.sqrt ((klDiv (sparseLinearRegressionFamily X σ θ₁)
      (sparseLinearRegressionFamily X σ 0)).toReal / 2) ≤ 1 / 2 := by
    calc Real.sqrt ((klDiv (sparseLinearRegressionFamily X σ θ₁)
          (sparseLinearRegressionFamily X σ 0)).toReal / 2)
        ≤ Real.sqrt ((1 / 2 : ℝ) / 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 2 := by
          rw [show ((1 / 2 : ℝ) / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : (1 / 2 : ℝ) ≤ max (1 - Real.sqrt ((klDiv (sparseLinearRegressionFamily X σ θ₁)
      (sparseLinearRegressionFamily X σ 0)).toReal / 2)) 0 :=
    le_max_of_le_left (by linarith)
  have hlog_le : Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤ 3 :=
    log_exp_mul_div_le_three hs hp
  have hs_le : (s : ℝ) ≤ 15 := by exact_mod_cast (by omega : s ≤ 15)
  have : 0 ≤ Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) := by
    refine Real.log_nonneg ?_
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    rw [le_div_iff₀ hs_pos, one_mul]
    have hsp_r : (s : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsp
    have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have hslog : (s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤ 45 := by nlinarith
  have hscale : (1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
      Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2) ≤
      cLo ^ 2 * a ^ 2 / 4 / 2 * (1 / 2) := by
    rw [ha_sq]
    have hfac : 0 ≤ cLo ^ 2 * (σ ^ 2 / ((n : ℝ) * κUp ^ 2)) := by positivity
    calc (1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
            Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)
        = (1 / 4096 : ℝ) * ((s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ))) *
            (cLo ^ 2 * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) := by ring
      _ ≤ (1 / 4096 : ℝ) * 45 * (cLo ^ 2 * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) :=
          mul_le_mul_of_nonneg_right (by linarith) hfac
      _ ≤ (1 / 16 : ℝ) * (cLo ^ 2 * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) :=
          mul_le_mul_of_nonneg_right (by norm_num) hfac
      _ = cLo ^ 2 * (σ ^ 2 / ((n : ℝ) * κUp ^ 2)) / 4 / 2 * (1 / 2) := by ring
  exact hscale.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

private lemma exists_binary_vg_ge_sixteen {M : ℕ} (hM : 16 ≤ M) :
    ∃ B : Finset (Fin M → Bool),
      2 ≤ B.card ∧
      (M : ℝ) / 8 * Real.log 2 ≤ Real.log (B.card : ℝ) ∧
      ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → (M : ℝ) / 8 ≤ (hammingDist b b' : ℝ) := by
  let r : ℕ := M / 8
  let vol : ℕ := ∑ k ∈ Finset.range (r + 1), M.choose k
  have hball : ∀ u ∈ (Finset.univ : Finset (Fin M → Bool)),
      (Finset.univ.filter fun v : Fin M → Bool ↦ hammingDist u v ≤ r).card ≤ vol := by
    intro u _
    let diffSet : (Fin M → Bool) → Finset (Fin M) := fun v ↦ Finset.univ.filter fun i ↦ u i ≠ v i
    have hinj : Function.Injective diffSet := by
      intro v₁ v₂ heq
      funext i
      have hi := Finset.ext_iff.mp heq i
      simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases hu : u i <;> cases h1 : v₁ i <;> cases h2 : v₂ i <;> simp_all
    have hsub : (Finset.univ.filter fun v : Fin M → Bool ↦ hammingDist u v ≤ r).image diffSet ⊆
        (Finset.range (r + 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin M)).powersetCard k := by
      intro S hS
      rcases Finset.mem_image.mp hS with ⟨v, hv, rfl⟩
      have hle : (diffSet v).card ≤ r := (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨(diffSet v).card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    calc (Finset.univ.filter fun v : Fin M → Bool ↦ hammingDist u v ≤ r).card
        = ((Finset.univ.filter fun v : Fin M → Bool ↦ hammingDist u v ≤ r).image diffSet).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((Finset.range (r + 1)).biUnion fun k ↦
            (Finset.univ : Finset (Fin M)).powersetCard k).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (r + 1),
            ((Finset.univ : Finset (Fin M)).powersetCard k).card := Finset.card_biUnion_le
      _ = vol := by simp [vol]
  obtain ⟨B, -, hsep, hcard⟩ := ProbabilityTheory.exists_maximal_separated_subset_card_ge
    (Finset.univ : Finset (Fin M → Bool)) hammingDist
    (fun u _ ↦ hammingDist_self u) (fun u _ v _ ↦ hammingDist_comm u v) r vol hball
  have huniv : (Finset.univ : Finset (Fin M → Bool)).card = 2 ^ M := by simp
  rw [huniv] at hcard
  have hcard_r : (2 : ℝ) ^ M ≤ (B.card : ℝ) * (vol : ℝ) := by exact_mod_cast hcard
  have hvol_pos : (0 : ℝ) < (vol : ℝ) := by
    have h0 : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (Nat.succ_pos r)
    have h1 : 1 ≤ vol := by
      simpa [vol] using Finset.single_le_sum (f := fun k ↦ M.choose k) (fun _ _ ↦ Nat.zero_le _) h0
    exact_mod_cast h1
  have hvol_mul : (vol : ℝ) * (4 : ℝ) ^ r ≤ (2 : ℝ) ^ M := by
    have hbinom : ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * (1 / 3 : ℝ) ^ k =
        (4 / 3 : ℝ) ^ M := by
      have h := add_pow (1 / 3 : ℝ) (1 : ℝ) M
      rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] at h
      rw [h]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    have hsub_sum : ∑ k ∈ Finset.range (r + 1), (M.choose k : ℝ) * (1 / 3 : ℝ) ^ k ≤
        (4 / 3 : ℝ) ^ M := by
      rw [← hbinom]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : r + 1 ≤ M + 1)) fun _ _ _ ↦ by positivity
    have hlow : (vol : ℝ) * (1 / 3 : ℝ) ^ r ≤
        ∑ k ∈ Finset.range (r + 1), (M.choose k : ℝ) * (1 / 3 : ℝ) ^ k := by
      have hvol_cast : (vol : ℝ) = ∑ k ∈ Finset.range (r + 1), (M.choose k : ℝ) := by simp [vol]
      rw [hvol_cast, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hkr
    have h12 : (12 : ℝ) ^ r ≤ (3 / 2 : ℝ) ^ M := by
      calc (12 : ℝ) ^ r ≤ ((3 / 2 : ℝ) ^ 8) ^ r :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) r
        _ = (3 / 2 : ℝ) ^ (8 * r) := (pow_mul _ 8 r).symm
        _ ≤ (3 / 2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) (by omega)
    have hstep : (vol : ℝ) * (1 / 3 : ℝ) ^ r ≤ (4 / 3 : ℝ) ^ M := hlow.trans hsub_sum
    have hmul := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ (12 : ℝ) ^ r)
    have hlhs : (vol : ℝ) * (1 / 3 : ℝ) ^ r * (12 : ℝ) ^ r = (vol : ℝ) * (4 : ℝ) ^ r := by
      rw [mul_assoc, ← mul_pow]; norm_num
    rw [hlhs] at hmul
    calc (vol : ℝ) * (4 : ℝ) ^ r ≤ (4 / 3 : ℝ) ^ M * (12 : ℝ) ^ r := hmul
      _ ≤ (4 / 3 : ℝ) ^ M * (3 / 2 : ℝ) ^ M := mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = (2 : ℝ) ^ M := by rw [← mul_pow]; norm_num
  have h4le : (4 : ℝ) ^ r ≤ (B.card : ℝ) :=
    le_of_mul_le_mul_right ((by linarith : (4 : ℝ) ^ r * (vol : ℝ) ≤ (2 : ℝ) ^ M).trans hcard_r)
      hvol_pos
  have hr2 : 2 ≤ r := by omega
  have hB2 : 2 ≤ B.card := by
    have h16 : (2 : ℝ) ≤ (4 : ℝ) ^ r :=
      (by norm_num : (2 : ℝ) ≤ 4 ^ 2).trans (pow_le_pow_right₀ (by norm_num) hr2)
    have h2r : (2 : ℝ) ≤ (B.card : ℝ) := h16.trans h4le
    exact_mod_cast h2r
  have hlog : (M : ℝ) / 8 * Real.log 2 ≤ Real.log (B.card : ℝ) := by
    have hle := Real.log_le_log (by positivity) h4le
    rw [Real.log_pow, log_four_eq] at hle
    have hM16 : (M : ℝ) ≤ 16 * (r : ℝ) := by exact_mod_cast (by omega : M ≤ 16 * r)
    nlinarith [log_two_ge_half]
  refine ⟨B, hB2, hlog, fun b hb b' hb' hne ↦ ?_⟩
  have hlt : r < hammingDist b b' := hsep b hb b' hb' hne
  have hcast : (M : ℝ) < 8 * (hammingDist b b' : ℝ) := by
    exact_mod_cast (by omega : M < 8 * hammingDist b b')
  linarith

private lemma sparseLinear_minimax_regime_dense {n p s : ℕ} (hs16 : 16 ≤ s) (hsp : s ≤ p)
    (hn : 1 ≤ n) (hp : p < 4 * s)
    {σ κUp cLo : ℝ} (hσ : 0 < σ) (hκUp : 0 < κUp) (hcLo : 0 < cLo)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v)
    {d : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hd_nonneg : ∀ a b, 0 ≤ d a b)
    (hd_symm : ∀ a b, d a b = d b a) (hd_tri : ∀ a b c, d a c ≤ d a b + d b c)
    (hLo : ∀ β₁ ∈ sparseBall p s, ∀ β₂ ∈ sparseBall p s,
      cLo ^ 2 * vecL2NormSq (β₁ - β₂) ≤ d β₁ β₂ ^ 2) :
    ENNReal.ofReal ((1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
        Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)) ≤
      minimaxRiskENNReal (sparseBall p s) (sparseLinearRegressionFamily X σ)
        (fun β₁ β₂ ↦ ENNReal.ofReal (d β₁ β₂ ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨B, hB_card, hB_log, hB_sep⟩ := exists_binary_vg_ge_sixteen hs16
  let a : ℝ := Real.sqrt (Real.log 2 * σ ^ 2 / (16 * (n : ℝ) * κUp ^ 2))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = Real.log 2 * σ ^ 2 / (16 * (n : ℝ) * κUp ^ 2) :=
    Real.sq_sqrt (by positivity)
  let embed : (Fin s → Bool) → (Fin p → ℝ) := fun b j ↦
    if hj : j.1 < s then (if b ⟨j.1, hj⟩ then a else -a) else 0
  have hembed_inj : Function.Injective embed := by
    intro b₁ b₂ heq
    funext k
    have hk := congrFun heq ⟨k.1, by omega⟩
    simp only [embed, k.2, ↓reduceDIte] at hk
    cases h1 : b₁ k <;> cases h2 : b₂ k <;> simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hk
    · rfl
    · linarith
    · linarith
    · rfl
  have hembed_mem : ∀ b : Fin s → Bool, embed b ∈ sparseBall p s := fun b ↦ by
    rw [mem_sparseBall]
    have hsub : (Finset.univ.filter fun j : Fin p ↦ embed b j ≠ 0) ⊆
        Finset.univ.filter fun j : Fin p ↦ j.1 < s := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hlt
      exact hj.2 (by simp [embed, hlt])
    have hcard_lt : (Finset.univ.filter fun j : Fin p ↦ j.1 < s).card = s := by
      have hbij : (Finset.univ.filter fun j : Fin p ↦ j.1 < s).card =
          (Finset.univ : Finset (Fin s)).card :=
        Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k _ ↦ ⟨⟨k.1, by omega⟩, by simp [k.2], by ext; rfl⟩)
      simpa using hbij
    exact (Finset.card_le_card hsub).trans_eq hcard_lt
  have hembed_norm : ∀ b : Fin s → Bool, vecL2NormSq (embed b) ≤ (s : ℝ) * a ^ 2 := fun b ↦ by
    rw [vecL2NormSq_def]
    have hsum_eq : ∑ j : Fin p, embed b j ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.1 < s), a ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p ↦ j.1 < s)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ j.1 < s), embed b j ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [embed, (Finset.mem_filter.mp hj).2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j.1 < s := (Finset.mem_filter.mp hj).2
      simp only [embed, hj', ↓reduceDIte]
      cases b ⟨j.1, hj'⟩ <;> simp
    have hcard_lt : (Finset.univ.filter fun j : Fin p ↦ j.1 < s).card = s := by
      have hbij : (Finset.univ.filter fun j : Fin p ↦ j.1 < s).card =
          (Finset.univ : Finset (Fin s)).card :=
        Finset.card_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun k _ ↦ ⟨⟨k.1, by omega⟩, by simp [k.2], by ext; rfl⟩)
      simpa using hbij
    rw [hsum_eq, Finset.sum_const, hcard_lt, nsmul_eq_mul]
  have hembed_dist : ∀ b₁ b₂ : Fin s → Bool,
      4 * (hammingDist b₁ b₂ : ℝ) * a ^ 2 ≤ vecL2NormSq (embed b₁ - embed b₂) := fun b₁ b₂ ↦ by
    rw [vecL2NormSq_def]
    let D : Finset (Fin p) :=
      (Finset.univ.filter fun k : Fin s ↦ b₁ k ≠ b₂ k).map (Fin.castLEEmb hsp)
    have hD_card : D.card = hammingDist b₁ b₂ := by
      simp [D, hammingDist]
    calc 4 * (hammingDist b₁ b₂ : ℝ) * a ^ 2
        = ∑ _j ∈ D, 4 * a ^ 2 := by
          rw [Finset.sum_const, hD_card, nsmul_eq_mul]; ring
      _ ≤ ∑ j ∈ D, (embed b₁ j - embed b₂ j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_map] at hj
          obtain ⟨k, hk, rfl⟩ := hj
          have hne : b₁ k ≠ b₂ k := (Finset.mem_filter.mp hk).2
          have hklt : (Fin.castLEEmb hsp k).1 < s := k.2
          have hfin : (⟨(Fin.castLEEmb hsp k).1, hklt⟩ : Fin s) = k := by ext; rfl
          simp only [embed, hklt, ↓reduceDIte, hfin]
          cases h1 : b₁ k <;> cases h2 : b₂ k
          · exact absurd (h1.trans h2.symm) hne
          · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [sq_nonneg a]
          · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [sq_nonneg a]
          · exact absurd (h1.trans h2.symm) hne
      _ ≤ ∑ j : Fin p, (embed b₁ - embed b₂) j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun _ _ _ ↦ sq_nonneg _
  let S : Finset (Fin p → ℝ) := B.image embed
  have hS_card : S.card = B.card := Finset.card_image_of_injective B hembed_inj
  have hS_sub : (S : Set (Fin p → ℝ)) ⊆ sparseBall p s := by
    intro θ hθ
    rcases Finset.mem_image.mp hθ with ⟨b, _, rfl⟩
    exact hembed_mem b
  have hS_sep : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, θ₁ ≠ θ₂ → ∀ θ,
      ENNReal.ofReal (cLo ^ 2 * ((s : ℝ) / 2 * a ^ 2) / 4) ≤
        max (ENNReal.ofReal (d θ₁ θ ^ 2)) (ENNReal.ofReal (d θ₂ θ ^ 2)) := by
    intro θ₁ h₁ θ₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨b₁, hb₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨b₂, hb₂, rfl⟩
    have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (congrArg embed h)
    have hham := hB_sep b₁ hb₁ b₂ hb₂ hb_ne
    have hl2 : (s : ℝ) / 2 * a ^ 2 ≤ vecL2NormSq (embed b₁ - embed b₂) :=
      (show (s : ℝ) / 2 * a ^ 2 ≤ 4 * (hammingDist b₁ b₂ : ℝ) * a ^ 2 by
        nlinarith [sq_nonneg a]).trans (hembed_dist b₁ b₂)
    exact sep_of_vecL2_lower hd_nonneg hd_symm hd_tri hcLo (by positivity) hLo (hembed_mem b₁)
      (hembed_mem b₂) hl2
  let βKl : ℝ := (s : ℝ) / 32 * Real.log 2
  have hS_kl : ∀ θ ∈ S, klDiv (sparseLinearRegressionFamily X σ θ)
      (sparseLinearRegressionFamily X σ 0) ≤ ENNReal.ofReal βKl := by
    intro θ hθ
    rcases Finset.mem_image.mp hθ with ⟨b, _, rfl⟩
    refine (klDiv_to_zero_le hσ hX (hembed_mem b)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (n : ℝ) * κUp ^ 2 * vecL2NormSq (embed b) / (2 * σ ^ 2) ≤
        (n : ℝ) * κUp ^ 2 * ((s : ℝ) * a ^ 2) / (2 * σ ^ 2) := by
      gcongr; exact hembed_norm b
    refine h1.trans_eq ?_
    rw [ha_sq]; dsimp only [βKl]
    field_simp [hn_pos.ne', hκUp.ne', hσ.ne']; ring
  obtain ⟨-, hFano, -⟩ := fanoAssouad_klHamming_minimaxLowerBound (Θ₀ := sparseBall p s)
    (P := sparseLinearRegressionFamily X σ)
    (L := fun β₁ β₂ ↦ ENNReal.ofReal (d β₁ β₂ ^ 2))
  have hf := hFano (r := cLo ^ 2 * ((s : ℝ) / 2 * a ^ 2) / 4) (β := βKl) (S := S)
    (Q := sparseLinearRegressionFamily X σ 0) (by positivity) (by positivity) hS_sub
    (by omega) hS_sep inferInstance (fun _ _ ↦ inferInstance) hS_kl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hf
  have hlogS : (s : ℝ) / 8 * Real.log 2 ≤ Real.log (S.card : ℝ) := by
    rw [hS_card]; exact hB_log
  have hlogS_pos : 0 < Real.log (S.card : ℝ) := by
    have : (0 : ℝ) < (s : ℝ) / 8 * Real.log 2 := by positivity
    linarith
  have hhs16 : (16 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs16
  have hfrac : (βKl + Real.log 2) / Real.log (S.card : ℝ) ≤ 3 / 4 := by
    rw [div_le_iff₀ hlogS_pos]
    dsimp only [βKl]
    nlinarith
  have hmax : (1 / 4 : ℝ) ≤ max (1 - (βKl + Real.log 2) / Real.log (S.card : ℝ)) 0 :=
    le_max_of_le_left (by linarith)
  have hlog_le : Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) ≤ 3 :=
    log_exp_mul_div_le_three (by omega) hp
  have hscale : (1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
      Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2) ≤
      cLo ^ 2 * ((s : ℝ) / 2 * a ^ 2) / 4 * (1 / 4) := by
    rw [ha_sq]
    have hfac : 0 ≤ cLo ^ 2 * (s : ℝ) * (σ ^ 2 / ((n : ℝ) * κUp ^ 2)) := by positivity
    calc (1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
            Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)
        = (1 / 4096 : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) *
            (cLo ^ 2 * (s : ℝ) * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) := by ring
      _ ≤ (1 / 4096 : ℝ) * 3 * (cLo ^ 2 * (s : ℝ) * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) :=
          mul_le_mul_of_nonneg_right (by linarith) hfac
      _ ≤ (Real.log 2 / 512) * (cLo ^ 2 * (s : ℝ) * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) :=
          mul_le_mul_of_nonneg_right (by linarith [log_two_ge_half]) hfac
      _ = cLo ^ 2 * ((s : ℝ) / 2 * (Real.log 2 * σ ^ 2 / (16 * (n : ℝ) * κUp ^ 2))) / 4 *
            (1 / 4) := by ring
  exact hscale.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

private lemma sparseLinear_minimax_regime_oneSparse {n p : ℕ} (hp : 4 ≤ p) (hn : 1 ≤ n)
    {σ κUp cLo : ℝ} (hσ : 0 < σ) (hκUp : 0 < κUp) (hcLo : 0 < cLo)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * 1 →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v)
    {d : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hd_nonneg : ∀ a b, 0 ≤ d a b)
    (hd_symm : ∀ a b, d a b = d b a) (hd_tri : ∀ a b c, d a c ≤ d a b + d b c)
    (hLo : ∀ β₁ ∈ sparseBall p 1, ∀ β₂ ∈ sparseBall p 1,
      cLo ^ 2 * vecL2NormSq (β₁ - β₂) ≤ d β₁ β₂ ^ 2) :
    ENNReal.ofReal ((1 / 4096 : ℝ) * cLo ^ 2 * (1 : ℝ) *
        Real.log (Real.exp 1 * (p : ℝ) / (1 : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)) ≤
      minimaxRiskENNReal (sparseBall p 1) (sparseLinearRegressionFamily X σ)
        (fun β₁ β₂ ↦ ENNReal.ofReal (d β₁ β₂ ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogp_ge : 2 * Real.log 2 ≤ Real.log (p : ℝ) := by
    have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h := Real.log_le_log (by norm_num) h4
    rwa [log_four_eq] at h
  have hlogp_pos : 0 < Real.log (p : ℝ) := by linarith [log_two_ge_half]
  let a : ℝ := Real.sqrt (Real.log (p : ℝ) * σ ^ 2 / (2 * (n : ℝ) * κUp ^ 2))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = Real.log (p : ℝ) * σ ^ 2 / (2 * (n : ℝ) * κUp ^ 2) :=
    Real.sq_sqrt (by positivity)
  let embed : Fin p → (Fin p → ℝ) := fun j ↦ a • Pi.single j 1
  have hembed_inj : Function.Injective embed := by
    intro j₁ j₂ heq
    by_contra hne
    have hval := congrFun heq j₁
    simp only [embed, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      mul_one, mul_zero] at hval
    exact ha_pos.ne' hval
  have hembed_mem : ∀ j : Fin p, embed j ∈ sparseBall p 1 := fun j ↦ by
    rw [mem_sparseBall]
    have hsub : (Finset.univ.filter fun k : Fin p ↦ embed j k ≠ 0) ⊆ {j} := by
      intro k hk
      rw [Finset.mem_singleton]
      by_contra hne
      exact (Finset.mem_filter.mp hk).2 (by simp [embed, Pi.single_eq_of_ne hne])
    exact (Finset.card_le_card hsub).trans (by simp)
  let S : Finset (Fin p → ℝ) := Finset.univ.image embed
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ, Fintype.card_fin]
  have hS_sub : (S : Set (Fin p → ℝ)) ⊆ sparseBall p 1 := by
    intro θ hθ; rcases Finset.mem_image.mp hθ with ⟨j, _, rfl⟩; exact hembed_mem j
  have hS_sep : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, θ₁ ≠ θ₂ → ∀ θ,
      ENNReal.ofReal (cLo ^ 2 * (2 * a ^ 2) / 4) ≤
        max (ENNReal.ofReal (d θ₁ θ ^ 2)) (ENNReal.ofReal (d θ₂ θ ^ 2)) := by
    intro θ₁ h₁ θ₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨j₂, _, rfl⟩
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (congrArg embed h)
    have hl2 : 2 * a ^ 2 ≤ vecL2NormSq (embed j₁ - embed j₂) := by
      rw [vecL2NormSq_def]
      have hpair : ({j₁, j₂} : Finset (Fin p)) ⊆ Finset.univ := Finset.subset_univ _
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hpair fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_pair hj_ne]
      simp only [Pi.sub_apply, embed, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.single_eq_of_ne hj_ne, Pi.single_eq_of_ne hj_ne.symm]
      linarith [sq_nonneg a]
    exact sep_of_vecL2_lower hd_nonneg hd_symm hd_tri hcLo (by positivity) hLo (hembed_mem j₁)
      (hembed_mem j₂) hl2
  let βKl : ℝ := Real.log (p : ℝ) / 4
  have hS_kl : ∀ θ ∈ S, klDiv (sparseLinearRegressionFamily X σ θ)
      (sparseLinearRegressionFamily X σ 0) ≤ ENNReal.ofReal βKl := by
    intro θ hθ
    rcases Finset.mem_image.mp hθ with ⟨j, _, rfl⟩
    refine (klDiv_to_zero_le hσ hX (hembed_mem j)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnorm : vecL2NormSq (embed j) = a ^ 2 := by
      rw [vecL2NormSq_def, Finset.sum_eq_single j]
      · simp [embed]
      · intro k _ hne; simp [embed, Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hnorm, ha_sq]; dsimp only [βKl]
    field_simp [hn_pos.ne', hκUp.ne', hσ.ne']; norm_num
  obtain ⟨-, hFano, -⟩ := fanoAssouad_klHamming_minimaxLowerBound (Θ₀ := sparseBall p 1)
    (P := sparseLinearRegressionFamily X σ)
    (L := fun β₁ β₂ ↦ ENNReal.ofReal (d β₁ β₂ ^ 2))
  have hf := hFano (r := cLo ^ 2 * (2 * a ^ 2) / 4) (β := βKl) (S := S)
    (Q := sparseLinearRegressionFamily X σ 0) (by positivity) (by positivity) hS_sub
    (by omega) hS_sep inferInstance (fun _ _ ↦ inferInstance) hS_kl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hf
  have hfrac : (βKl + Real.log 2) / Real.log (S.card : ℝ) ≤ 3 / 4 := by
    rw [hS_card, div_le_iff₀ hlogp_pos]; dsimp only [βKl]; linarith
  have hmax : (1 / 4 : ℝ) ≤ max (1 - (βKl + Real.log 2) / Real.log (S.card : ℝ)) 0 :=
    le_max_of_le_left (by linarith)
  have hlog_le : Real.log (Real.exp 1 * (p : ℝ) / (1 : ℝ)) ≤ 2 * Real.log (p : ℝ) := by
    simpa only [Nat.cast_one, div_one] using
      log_exp_mul_div_le_two_mul_log_div (p := p) (s := 1) le_rfl (by omega)
  have hscale : (1 / 4096 : ℝ) * cLo ^ 2 * (1 : ℝ) *
      Real.log (Real.exp 1 * (p : ℝ) / (1 : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2) ≤
      cLo ^ 2 * (2 * a ^ 2) / 4 * (1 / 4) := by
    rw [ha_sq]
    have hfac : 0 ≤ cLo ^ 2 * (σ ^ 2 / ((n : ℝ) * κUp ^ 2)) := by positivity
    calc (1 / 4096 : ℝ) * cLo ^ 2 * (1 : ℝ) *
            Real.log (Real.exp 1 * (p : ℝ) / (1 : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)
        = (1 / 4096 : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (1 : ℝ)) *
            (cLo ^ 2 * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) := by ring
      _ ≤ (1 / 4096 : ℝ) * (2 * Real.log (p : ℝ)) *
            (cLo ^ 2 * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) :=
          mul_le_mul_of_nonneg_right (by linarith) hfac
      _ ≤ (1 / 16 : ℝ) * Real.log (p : ℝ) * (cLo ^ 2 * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hfac
      _ = cLo ^ 2 * (2 * (Real.log (p : ℝ) * σ ^ 2 / (2 * (n : ℝ) * κUp ^ 2))) / 4 *
            (1 / 4) := by ring
  exact hscale.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

private lemma sparseLinear_minimax_regime_sparse {n p s : ℕ} (hs2 : 2 ≤ s) (hp : 4 * s ≤ p)
    (hn : 1 ≤ n) {σ κUp cLo : ℝ} (hσ : 0 < σ) (hκUp : 0 < κUp) (hcLo : 0 < cLo)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v)
    {d : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hd_nonneg : ∀ a b, 0 ≤ d a b)
    (hd_symm : ∀ a b, d a b = d b a) (hd_tri : ∀ a b c, d a c ≤ d a b + d b c)
    (hLo : ∀ β₁ ∈ sparseBall p s, ∀ β₂ ∈ sparseBall p s,
      cLo ^ 2 * vecL2NormSq (β₁ - β₂) ≤ d β₁ β₂ ^ 2) :
    ENNReal.ofReal ((1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
        Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)) ≤
      minimaxRiskENNReal (sparseBall p s) (sparseLinearRegressionFamily X σ)
        (fun β₁ β₂ ↦ ENNReal.ofReal (d β₁ β₂ ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hge4 : (4 : ℝ) ≤ (p : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hs_pos]; exact_mod_cast hp
  have hlogps_ge : 2 * Real.log 2 ≤ Real.log ((p : ℝ) / (s : ℝ)) := by
    have h := Real.log_le_log (by norm_num) hge4
    rwa [log_four_eq] at h
  have hlogps_pos : 0 < Real.log ((p : ℝ) / (s : ℝ)) := by linarith [log_two_ge_half]
  obtain ⟨A, hA_sub, hA_sep, hA_card1, hA_log⟩ :=
    ProbabilityTheory.exists_sparsePacking_log_card_ge_of_ge_four (d := p) (s := s) (N := 4)
      (by omega) (by omega) le_rfl
  have hA_log_clean : ((s : ℝ) / 2) * Real.log ((p : ℝ) / (s : ℝ)) ≤ Real.log (A.card : ℝ) := by
    have hEq : ((s : ℝ) / 2) * Real.log ((p : ℝ) / (2 * (s : ℝ))) +
        ((s : ℝ) / 4) * Real.log (4 : ℕ) = ((s : ℝ) / 2) * Real.log ((p : ℝ) / (s : ℝ)) := by
      rw [Nat.cast_ofNat, log_four_eq,
        show ((s : ℝ) / 2) * Real.log ((p : ℝ) / (2 * (s : ℝ))) +
          ((s : ℝ) / 4) * (2 * Real.log 2) =
          ((s : ℝ) / 2) * (Real.log ((p : ℝ) / (2 * (s : ℝ))) + Real.log 2) by ring,
        ← Real.log_mul (by positivity) (by norm_num)]
      congr 2; field_simp [hs_pos.ne']
    linarith
  have hA_log_ge2 : 2 * Real.log 2 ≤ Real.log (A.card : ℝ) := by
    have hs2_r : (1 : ℝ) ≤ (s : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
      linarith
    have h1 : Real.log ((p : ℝ) / (s : ℝ)) ≤ ((s : ℝ) / 2) * Real.log ((p : ℝ) / (s : ℝ)) :=
      le_mul_of_one_le_left hlogps_pos.le hs2_r
    linarith
  have hA_card2 : 2 ≤ A.card := by
    have h4le : (4 : ℝ) ≤ (A.card : ℝ) := by
      rw [← Real.log_le_log_iff (by norm_num) (by exact_mod_cast (by omega : 0 < A.card)),
        log_four_eq]
      exact hA_log_ge2
    have h4nat : 4 ≤ A.card := by exact_mod_cast h4le
    omega
  let a : ℝ := Real.sqrt (Real.log ((p : ℝ) / (s : ℝ)) * σ ^ 2 / (64 * (n : ℝ) * κUp ^ 2))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = Real.log ((p : ℝ) / (s : ℝ)) * σ ^ 2 / (64 * (n : ℝ) * κUp ^ 2) :=
    Real.sq_sqrt (by positivity)
  let embed : (Fin p → Fin 5) → (Fin p → ℝ) := fun u j ↦ a * ((u j : ℕ) : ℝ)
  have hembed_inj : Function.Injective embed := by
    intro u v heq
    funext j
    have hj := congrFun heq j
    dsimp only [embed] at hj
    have hnat : ((u j : ℕ) : ℝ) = ((v j : ℕ) : ℝ) := mul_left_cancel₀ ha_pos.ne' hj
    exact Fin.ext (Nat.cast_injective hnat)
  have hembed_mem : ∀ u ∈ A, embed u ∈ sparseBall p s := fun u hu ↦ by
    rw [mem_sparseBall]
    have hsp_u : hammingNorm u = s :=
      ProbabilityTheory.mem_sparseVectors.mp (hA_sub hu)
    have hfilt : (Finset.univ.filter fun j : Fin p ↦ embed u j ≠ 0) =
        Finset.univ.filter fun j : Fin p ↦ u j ≠ 0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, embed, mul_ne_zero_iff,
        Nat.cast_ne_zero]
      exact ⟨fun h h0 ↦ h.2 (by simp [h0]), fun h ↦ ⟨ha_pos.ne', fun h0 ↦ h (Fin.ext h0)⟩⟩
    rw [hfilt]
    exact hsp_u.le
  have hembed_norm : ∀ u ∈ A, vecL2NormSq (embed u) ≤ 16 * (s : ℝ) * a ^ 2 := fun u hu ↦ by
    have hsp_u : hammingNorm u = s :=
      ProbabilityTheory.mem_sparseVectors.mp (hA_sub hu)
    rw [vecL2NormSq_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin p ↦ u j ≠ 0)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ ¬ u j ≠ 0), embed u j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h0 : u j = 0 := not_not.mp (Finset.mem_filter.mp hj).2
        simp [embed, h0]
    rw [hzero, add_zero]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ u j ≠ 0), embed u j ^ 2
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin p ↦ u j ≠ 0), 16 * a ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp only [embed]
          rw [mul_pow]
          have hle4 : ((u j : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ (u j).isLt
          have : (0 : ℝ) ≤ ((u j : ℕ) : ℝ) := Nat.cast_nonneg _
          have hsq16 : (((u j : ℕ) : ℝ)) ^ 2 ≤ 16 := by nlinarith
          nlinarith [sq_nonneg a]
      _ = 16 * (s : ℝ) * a ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : (Finset.univ.filter fun j : Fin p ↦ u j ≠ 0).card = s := hsp_u
          rw [hc]; ring
  have hembed_dist : ∀ u v : Fin p → Fin 5,
      (hammingDist u v : ℝ) * a ^ 2 ≤ vecL2NormSq (embed u - embed v) := fun u v ↦ by
    rw [vecL2NormSq_def]
    let D : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ u j ≠ v j
    have hD_card : D.card = hammingDist u v := rfl
    calc (hammingDist u v : ℝ) * a ^ 2
        = ∑ _j ∈ D, a ^ 2 := by rw [Finset.sum_const, hD_card, nsmul_eq_mul]
      _ ≤ ∑ j ∈ D, (embed u j - embed v j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hne : (u j : ℕ) ≠ (v j : ℕ) := Fin.val_ne_of_ne (Finset.mem_filter.mp hj).2
          have hge1 : (1 : ℝ) ≤ |((u j : ℕ) : ℝ) - ((v j : ℕ) : ℝ)| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : ((u j : ℕ) : ℝ) + 1 ≤ ((v j : ℕ) : ℝ) := by exact_mod_cast hlt
              rw [abs_of_nonpos (by linarith)]; linarith
            · have : ((v j : ℕ) : ℝ) + 1 ≤ ((u j : ℕ) : ℝ) := by exact_mod_cast hgt
              rw [abs_of_nonneg (by linarith)]; linarith
          have hsq1 : (1 : ℝ) ≤ (((u j : ℕ) : ℝ) - ((v j : ℕ) : ℝ)) ^ 2 := by
            rw [← sq_abs]
            nlinarith
          dsimp only [embed]
          rw [← mul_sub, mul_pow]
          nlinarith [sq_nonneg a]
      _ ≤ ∑ j : Fin p, (embed u - embed v) j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D) fun _ _ _ ↦ sq_nonneg _
  let S : Finset (Fin p → ℝ) := A.image embed
  have hS_card : S.card = A.card := Finset.card_image_of_injective A hembed_inj
  have hS_sub : (S : Set (Fin p → ℝ)) ⊆ sparseBall p s := by
    intro θ hθ; rcases Finset.mem_image.mp hθ with ⟨u, hu, rfl⟩; exact hembed_mem u hu
  have hS_sep : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, θ₁ ≠ θ₂ → ∀ θ,
      ENNReal.ofReal (cLo ^ 2 * ((s : ℝ) / 2 * a ^ 2) / 4) ≤
        max (ENNReal.ofReal (d θ₁ θ ^ 2)) (ENNReal.ofReal (d θ₂ θ ^ 2)) := by
    intro θ₁ h₁ θ₂ h₂ hne
    rcases Finset.mem_image.mp h₁ with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨v, hv, rfl⟩
    have huv : u ≠ v := fun h ↦ hne (congrArg embed h)
    have hgt : s / 2 < hammingDist u v := hA_sep u hu v hv huv
    have hhalf : (s : ℝ) / 2 ≤ (hammingDist u v : ℝ) := by
      have : s ≤ 2 * hammingDist u v := by omega
      have hcast : (s : ℝ) ≤ 2 * (hammingDist u v : ℝ) := by exact_mod_cast this
      linarith
    have hl2 : (s : ℝ) / 2 * a ^ 2 ≤ vecL2NormSq (embed u - embed v) :=
      (mul_le_mul_of_nonneg_right hhalf (sq_nonneg a)).trans (hembed_dist u v)
    exact sep_of_vecL2_lower hd_nonneg hd_symm hd_tri hcLo (by positivity) hLo (hembed_mem u hu)
      (hembed_mem v hv) hl2
  let βKl : ℝ := (s : ℝ) / 8 * Real.log ((p : ℝ) / (s : ℝ))
  have hS_kl : ∀ θ ∈ S, klDiv (sparseLinearRegressionFamily X σ θ)
      (sparseLinearRegressionFamily X σ 0) ≤ ENNReal.ofReal βKl := by
    intro θ hθ
    rcases Finset.mem_image.mp hθ with ⟨u, hu, rfl⟩
    refine (klDiv_to_zero_le hσ hX (hembed_mem u hu)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (n : ℝ) * κUp ^ 2 * vecL2NormSq (embed u) / (2 * σ ^ 2) ≤
        (n : ℝ) * κUp ^ 2 * (16 * (s : ℝ) * a ^ 2) / (2 * σ ^ 2) := by
      gcongr; exact hembed_norm u hu
    refine h1.trans_eq ?_
    rw [ha_sq]; dsimp only [βKl]
    field_simp [hn_pos.ne', hκUp.ne', hσ.ne']; ring
  obtain ⟨-, hFano, -⟩ := fanoAssouad_klHamming_minimaxLowerBound (Θ₀ := sparseBall p s)
    (P := sparseLinearRegressionFamily X σ)
    (L := fun β₁ β₂ ↦ ENNReal.ofReal (d β₁ β₂ ^ 2))
  have hf := hFano (r := cLo ^ 2 * ((s : ℝ) / 2 * a ^ 2) / 4) (β := βKl) (S := S)
    (Q := sparseLinearRegressionFamily X σ 0) (by positivity) (by positivity) hS_sub
    (by omega) hS_sep inferInstance (fun _ _ ↦ inferInstance) hS_kl
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hf
  have hlogS_pos : 0 < Real.log (S.card : ℝ) := by
    rw [hS_card]; linarith [log_two_ge_half]
  have hfrac : (βKl + Real.log 2) / Real.log (S.card : ℝ) ≤ 3 / 4 := by
    rw [hS_card, div_le_iff₀ (by rwa [← hS_card])]
    dsimp only [βKl]
    linarith [hA_log_clean, hA_log_ge2]
  have hmax : (1 / 4 : ℝ) ≤ max (1 - (βKl + Real.log 2) / Real.log (S.card : ℝ)) 0 :=
    le_max_of_le_left (by linarith)
  have hlog_le := log_exp_mul_div_le_two_mul_log_div (p := p) (s := s) (by omega) hp
  have hscale : (1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
      Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2) ≤
      cLo ^ 2 * ((s : ℝ) / 2 * a ^ 2) / 4 * (1 / 4) := by
    rw [ha_sq]
    have hfac : 0 ≤ cLo ^ 2 * (s : ℝ) * (σ ^ 2 / ((n : ℝ) * κUp ^ 2)) := by positivity
    calc (1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
            Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)
        = (1 / 4096 : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) *
            (cLo ^ 2 * (s : ℝ) * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) := by ring
      _ ≤ (1 / 4096 : ℝ) * (2 * Real.log ((p : ℝ) / (s : ℝ))) *
            (cLo ^ 2 * (s : ℝ) * (σ ^ 2 / ((n : ℝ) * κUp ^ 2))) :=
          mul_le_mul_of_nonneg_right (by linarith) hfac
      _ = cLo ^ 2 * ((s : ℝ) / 2 *
            (Real.log ((p : ℝ) / (s : ℝ)) * σ ^ 2 / (64 * (n : ℝ) * κUp ^ 2))) / 4 *
            (1 / 4) := by ring
  exact hscale.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

private lemma sparseLinear_minimax_semimetric {n p s : ℕ} (hs : 1 ≤ s) (hsp : s ≤ p)
    (hn : 1 ≤ n) {σ κUp cLo : ℝ} (hσ : 0 < σ) (hκUp : 0 < κUp) (hcLo : 0 < cLo)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v)
    {d : (Fin p → ℝ) → (Fin p → ℝ) → ℝ} (hd_nonneg : ∀ a b, 0 ≤ d a b)
    (hd_symm : ∀ a b, d a b = d b a) (hd_tri : ∀ a b c, d a c ≤ d a b + d b c)
    (hLo : ∀ β₁ ∈ sparseBall p s, ∀ β₂ ∈ sparseBall p s,
      cLo ^ 2 * vecL2NormSq (β₁ - β₂) ≤ d β₁ β₂ ^ 2) :
    ENNReal.ofReal ((1 / 4096 : ℝ) * cLo ^ 2 * (s : ℝ) *
        Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)) ≤
      minimaxRiskENNReal (sparseBall p s) (sparseLinearRegressionFamily X σ)
        (fun β₁ β₂ ↦ ENNReal.ofReal (d β₁ β₂ ^ 2)) := by
  by_cases hp : p < 4 * s
  · by_cases hs16 : s < 16
    · exact sparseLinear_minimax_regime_small hs hsp hn hp hs16 hσ hκUp hcLo X hX hd_nonneg
        hd_symm hd_tri hLo
    · exact sparseLinear_minimax_regime_dense (by omega) hsp hn hp hσ hκUp hcLo X hX hd_nonneg
        hd_symm hd_tri hLo
  · have hp' : 4 * s ≤ p := by omega
    by_cases hs1 : s = 1
    · subst hs1
      simpa only [Nat.cast_one] using
        sparseLinear_minimax_regime_oneSparse (by omega) hn hσ hκUp hcLo X hX hd_nonneg hd_symm
          hd_tri hLo
    · exact sparseLinear_minimax_regime_sparse (by omega) hp' hn hσ hκUp hcLo X hX hd_nonneg
        hd_symm hd_tri hLo

/-- Gilbert–Varshamov minimax lower bound for high-dimensional sparse Gaussian linear regression
under squared `ℓ₂` estimation error across all `1 ≤ s ≤ p`. -/
theorem sparseLinearRegression_varshamovGilbert_minimaxLowerBound
    {n p s : ℕ} (hs : 1 ≤ s) (hsp : s ≤ p) (hn : 1 ≤ n)
    {σ κUp : ℝ} (hσ : 0 < σ) (hκUp : 0 < κUp) (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v) :
    ENNReal.ofReal ((1 / 4096 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) *
        σ ^ 2 / ((n : ℝ) * κUp ^ 2)) ≤
      minimaxRiskENNReal (sparseBall p s) (sparseLinearRegressionFamily X σ)
        (fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂))) := by
  have h := sparseLinear_minimax_semimetric hs hsp hn hσ hκUp one_pos X hX
    (d := fun β₁ β₂ ↦ Real.sqrt (vecL2NormSq (β₁ - β₂)))
    (fun _ _ ↦ Real.sqrt_nonneg _) vecL2Dist_symm vecL2Dist_tri
    (fun β₁ _ β₂ _ ↦ by rw [one_pow, one_mul, Real.sq_sqrt (vecL2NormSq_nonneg _)])
  have hloss : (fun β₁ β₂ : Fin p → ℝ ↦ ENNReal.ofReal (Real.sqrt (vecL2NormSq (β₁ - β₂)) ^ 2)) =
      fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂)) := by
    ext β₁ β₂; rw [Real.sq_sqrt (vecL2NormSq_nonneg _)]
  rw [hloss] at h
  simpa only [one_pow, mul_one] using h

/-- Real-valued Gilbert–Varshamov minimax lower bound for high-dimensional sparse Gaussian linear
regression under squared `ℓ₂` estimation error when the extended-real minimax risk is finite. -/
theorem sparseLinearRegression_varshamovGilbert_minimaxLowerBound_real
    {n p s : ℕ} (hs : 1 ≤ s) (hsp : s ≤ p) (hn : 1 ≤ n)
    {σ κUp : ℝ} (hσ : 0 < σ) (hκUp : 0 < κUp) (X : Matrix (Fin n) (Fin p) ℝ)
    (hX : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v)
    (hfin : minimaxRiskENNReal (sparseBall p s) (sparseLinearRegressionFamily X σ)
      (fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂))) ≠ ⊤) :
    (1 / 4096 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) *
        σ ^ 2 / ((n : ℝ) * κUp ^ 2) ≤
      minimaxRisk (sparseBall p s) (sparseLinearRegressionFamily X σ)
        (fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂))) := by
  have hnn : 0 ≤ (1 / 4096 : ℝ) * (s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) *
      σ ^ 2 / ((n : ℝ) * κUp ^ 2) := by
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    have hsp_r : (s : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsp
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hs_pos, one_mul]
      nlinarith [Real.one_le_exp zero_le_one]
    positivity
  rw [minimaxRisk_def, ← ENNReal.toReal_ofReal hnn]
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr
    (sparseLinearRegression_varshamovGilbert_minimaxLowerBound hs hsp hn hσ hκUp X hX)

/-- Gilbert–Varshamov prediction-error minimax lower bound for high-dimensional sparse Gaussian
linear regression across all `1 ≤ s ≤ p`, under two-sided `2 * s`-sparse eigenvalue bounds. -/
theorem sparseLinearRegression_prediction_minimaxLowerBound
    {n p s : ℕ} (hs : 1 ≤ s) (hsp : s ≤ p) (hn : 1 ≤ n)
    {σ κLo κUp : ℝ} (hσ : 0 < σ) (hκLo : 0 < κLo) (hκUp : 0 < κUp)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hXLo : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      κLo ^ 2 * vecL2NormSq v ≤ designNormSq X v)
    (hXUp : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v) :
    ENNReal.ofReal ((1 / 4096 : ℝ) * κLo ^ 2 * (s : ℝ) *
        Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2)) ≤
      minimaxRiskENNReal (sparseBall p s) (sparseLinearRegressionFamily X σ)
        (fun β₁ β₂ ↦ ENNReal.ofReal (designNormSq X (β₁ - β₂))) := by
  have h := sparseLinear_minimax_semimetric hs hsp hn hσ hκUp hκLo X hXUp
    (d := fun β₁ β₂ ↦ Real.sqrt (designNormSq X (β₁ - β₂)))
    (fun _ _ ↦ Real.sqrt_nonneg _) (designDist_symm X) (designDist_tri X)
    (fun β₁ h₁ β₂ h₂ ↦ by
      rw [Real.sq_sqrt (designNormSq_nonneg X _)]
      exact hXLo (β₁ - β₂) (support_sub_card_le h₁ h₂))
  have hloss : (fun β₁ β₂ : Fin p → ℝ ↦ ENNReal.ofReal (Real.sqrt (designNormSq X (β₁ - β₂)) ^ 2)) =
      fun β₁ β₂ ↦ ENNReal.ofReal (designNormSq X (β₁ - β₂)) := by
    ext β₁ β₂; rw [Real.sq_sqrt (designNormSq_nonneg X _)]
  rwa [hloss] at h

/-- Real-valued prediction-error minimax lower bound for high-dimensional sparse Gaussian linear
regression when the extended-real prediction minimax risk is finite. -/
theorem sparseLinearRegression_prediction_minimaxLowerBound_real
    {n p s : ℕ} (hs : 1 ≤ s) (hsp : s ≤ p) (hn : 1 ≤ n)
    {σ κLo κUp : ℝ} (hσ : 0 < σ) (hκLo : 0 < κLo) (hκUp : 0 < κUp)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (hXLo : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      κLo ^ 2 * vecL2NormSq v ≤ designNormSq X v)
    (hXUp : ∀ v : Fin p → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * s →
      designNormSq X v ≤ κUp ^ 2 * vecL2NormSq v)
    (hfin : minimaxRiskENNReal (sparseBall p s) (sparseLinearRegressionFamily X σ)
      (fun β₁ β₂ ↦ ENNReal.ofReal (designNormSq X (β₁ - β₂))) ≠ ⊤) :
    (1 / 4096 : ℝ) * κLo ^ 2 * (s : ℝ) * Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) *
        σ ^ 2 / ((n : ℝ) * κUp ^ 2) ≤
      minimaxRisk (sparseBall p s) (sparseLinearRegressionFamily X σ)
        (fun β₁ β₂ ↦ ENNReal.ofReal (designNormSq X (β₁ - β₂))) := by
  have hnn : 0 ≤ (1 / 4096 : ℝ) * κLo ^ 2 * (s : ℝ) *
      Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) * σ ^ 2 / ((n : ℝ) * κUp ^ 2) := by
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs
    have hsp_r : (s : ℝ) ≤ (p : ℝ) := by exact_mod_cast hsp
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (p : ℝ) / (s : ℝ)) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hs_pos, one_mul]
      nlinarith [Real.one_le_exp zero_le_one]
    positivity
  rw [minimaxRisk_def, ← ENNReal.toReal_ofReal hnn]
  exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr
    (sparseLinearRegression_prediction_minimaxLowerBound hs hsp hn hσ hκLo hκUp X hXLo hXUp)

end MasterLowerBound

/-! ### Section 4: Non-Degenerate Positive and Zero-Noise / Zero-Sparsity Sharpness Witnesses -/

section Witnesses

private lemma lintegral_sq_sub_gaussianReal_eq (m : ℝ) :
    ∫⁻ x, ENNReal.ofReal ((m - x) ^ 2) ∂(gaussianReal m 1) =
      ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1) := by
  have hmap : gaussianReal m 1 = (gaussianReal 0 1).map (fun x : ℝ ↦ x + m) := by
    rw [gaussianReal_map_add_const, zero_add]
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal ((m - x) ^ 2) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const 2)
  have hadd : Measurable fun x : ℝ ↦ x + m := measurable_id.add_const m
  rw [hmap, lintegral_map hmeas hadd]
  refine lintegral_congr fun x ↦ ?_
  congr 1; ring

private lemma lintegral_sq_gaussianReal_lt_top :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1) < ⊤ := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Concrete non-degenerate positive and sharpness witness for sparse linear regression minimax
risk on the `2 × 2` identity design `X = 1`. -/
example :
    ∃ X : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ v : Fin 2 → ℝ, designNormSq X v = (2 : ℝ)⁻¹ * vecL2NormSq v) ∧
      minimaxRiskENNReal (sparseBall 2 1) (sparseLinearRegressionFamily X 1)
        (fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂))) ≠ ⊤ ∧
      0 < minimaxRisk (sparseBall 2 1) (sparseLinearRegressionFamily X 1)
        (fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂))) ∧
      0 < minimaxRisk (sparseBall 2 1) (sparseLinearRegressionFamily X 1)
        (fun β₁ β₂ ↦ ENNReal.ofReal (designNormSq X (β₁ - β₂))) ∧
      minimaxRisk (sparseBall 2 1) (sparseLinearRegressionFamily X 0)
        (fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂))) = 0 ∧
      minimaxRisk (sparseBall 2 0) (sparseLinearRegressionFamily X 1)
        (fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂))) = 0 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hXeq : ∀ v : Fin 2 → ℝ, designNormSq X v = (2 : ℝ)⁻¹ * vecL2NormSq v := fun v ↦ by
    simp [X, designNormSq_def, vecL2NormSq_def, one_div]
  have hmeas_l2 : ∀ β : Fin 2 → ℝ,
      Measurable fun y : Fin 2 → ℝ ↦ ENNReal.ofReal (vecL2NormSq (β - y)) := fun β ↦ by
    refine ENNReal.measurable_ofReal.comp ?_
    rw [show (fun y : Fin 2 → ℝ ↦ vecL2NormSq (β - y)) =
        fun y ↦ ∑ j : Fin 2, (β j - y j) ^ 2 from funext fun _ ↦ vecL2NormSq_def _]
    exact Finset.measurable_sum _ fun j _ ↦
      (measurable_const.sub (measurable_pi_apply j)).pow_const 2
  let C : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal 0 1)
  have hC_lt : C < ⊤ := lintegral_sq_gaussianReal_lt_top
  have hrisk_id : ∀ β : Fin 2 → ℝ,
      ∫⁻ y, ENNReal.ofReal (vecL2NormSq (β - y)) ∂(sparseLinearRegressionFamily X 1 β) =
        2 * C := fun β ↦ by
    have hv1 : Real.toNNReal ((1 : ℝ) ^ 2) = 1 := by simp
    have hP : sparseLinearRegressionFamily X 1 β =
        Measure.pi fun i : Fin 2 ↦ gaussianReal (β i) 1 := by
      rw [sparseLinearRegressionFamily_apply]
      congr 1; funext i
      rw [hv1]
      simp [X]
    rw [hP]
    have hsum : (fun y : Fin 2 → ℝ ↦ ENNReal.ofReal (vecL2NormSq (β - y))) =
        fun y ↦ ENNReal.ofReal ((β 0 - y 0) ^ 2) + ENNReal.ofReal ((β 1 - y 1) ^ 2) := by
      funext y
      rw [vecL2NormSq_def, Fin.sum_univ_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rfl
    have hm0 : Measurable fun y : Fin 2 → ℝ ↦ ENNReal.ofReal ((β 0 - y 0) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.sub (measurable_pi_apply 0)).pow_const 2)
    rw [hsum, lintegral_add_left hm0]
    have hmarg : ∀ i : Fin 2,
        ∫⁻ y, ENNReal.ofReal ((β i - y i) ^ 2) ∂(Measure.pi fun k : Fin 2 ↦ gaussianReal (β k) 1) =
          C := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun k : Fin 2 ↦ gaussianReal (β k) 1) i
      have hfm : Measurable fun x : ℝ ↦ ENNReal.ofReal ((β i - x) ^ 2) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const 2)
      change ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal ((β i - Function.eval i y) ^ 2) ∂_ = C
      rw [hmp.lintegral_comp hfm]
      exact lintegral_sq_sub_gaussianReal_eq (β i)
    rw [hmarg 0, hmarg 1, two_mul]
  have hfin_l2 : minimaxRiskENNReal (sparseBall 2 1) (sparseLinearRegressionFamily X 1)
      (fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂))) ≠ ⊤ := by
    have hle : minimaxRiskENNReal (sparseBall 2 1) (sparseLinearRegressionFamily X 1)
        (fun β₁ β₂ ↦ ENNReal.ofReal (vecL2NormSq (β₁ - β₂))) ≤ 2 * C := by
      refine (minimaxRiskENNReal_le_of_estimator (fun y : Fin 2 → ℝ ↦ y)
        fun β _ ↦ hmeas_l2 β).trans (iSup₂_le fun β _ ↦ (hrisk_id β).le)
    exact (hle.trans_lt (ENNReal.mul_lt_top (by simp) hC_lt)).ne
  have hfin_pred : minimaxRiskENNReal (sparseBall 2 1) (sparseLinearRegressionFamily X 1)
      (fun β₁ β₂ ↦ ENNReal.ofReal (designNormSq X (β₁ - β₂))) ≠ ⊤ := by
    have hmeas_pred : ∀ β : Fin 2 → ℝ,
        Measurable fun y : Fin 2 → ℝ ↦ ENNReal.ofReal (designNormSq X (β - y)) := fun β ↦ by
      have heq : (fun y : Fin 2 → ℝ ↦ ENNReal.ofReal (designNormSq X (β - y))) =
          fun y ↦ ENNReal.ofReal (2 : ℝ)⁻¹ * ENNReal.ofReal (vecL2NormSq (β - y)) := by
        funext y; rw [hXeq, ENNReal.ofReal_mul (by norm_num)]
      rw [heq]; exact measurable_const.mul (hmeas_l2 β)
    have hle : minimaxRiskENNReal (sparseBall 2 1) (sparseLinearRegressionFamily X 1)
        (fun β₁ β₂ ↦ ENNReal.ofReal (designNormSq X (β₁ - β₂))) ≤ 2 * C := by
      refine (minimaxRiskENNReal_le_of_estimator (fun y : Fin 2 → ℝ ↦ y)
        fun β _ ↦ hmeas_pred β).trans (iSup₂_le fun β _ ↦ ?_)
      refine (lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_).trans (hrisk_id β).le
      rw [hXeq]; linarith [vecL2NormSq_nonneg (β - y)]
    exact (hle.trans_lt (ENNReal.mul_lt_top (by simp) hC_lt)).ne
  have hXUp : ∀ v : Fin 2 → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * 1 →
      designNormSq X v ≤ (1 : ℝ) ^ 2 * vecL2NormSq v := fun v _ ↦ by
    rw [hXeq]; linarith [vecL2NormSq_nonneg v]
  have hXLo : ∀ v : Fin 2 → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ 2 * 1 →
      (1 / 2 : ℝ) ^ 2 * vecL2NormSq v ≤ designNormSq X v := fun v _ ↦ by
    rw [hXeq]; linarith [vecL2NormSq_nonneg v]
  have hlog_pos : 0 < Real.log (Real.exp 1 * (2 : ℝ) / (1 : ℝ)) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    linarith
  refine ⟨X, hXeq, hfin_l2, ?_, ?_, ?_, ?_⟩
  · have hlb := sparseLinearRegression_varshamovGilbert_minimaxLowerBound_real
      (n := 2) (p := 2) (s := 1) le_rfl (by omega) (by omega) one_pos one_pos X hXUp hfin_l2
    have hpos : (0 : ℝ) < (1 / 4096 : ℝ) * (1 : ℝ) *
        Real.log (Real.exp 1 * (2 : ℝ) / (1 : ℝ)) * (1 : ℝ) ^ 2 / ((2 : ℝ) * (1 : ℝ) ^ 2) := by
      positivity
    exact hpos.trans_le (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hlb)
  · have hlb := sparseLinearRegression_prediction_minimaxLowerBound_real
      (n := 2) (p := 2) (s := 1) le_rfl (by omega) (by omega) one_pos (by norm_num) one_pos
      X hXLo hXUp hfin_pred
    have hpos : (0 : ℝ) < (1 / 4096 : ℝ) * (1 / 2 : ℝ) ^ 2 * (1 : ℝ) *
        Real.log (Real.exp 1 * (2 : ℝ) / (1 : ℝ)) * (1 : ℝ) ^ 2 / ((2 : ℝ) * (1 : ℝ) ^ 2) := by
      positivity
    exact hpos.trans_le (by simpa only [Nat.cast_one, Nat.cast_ofNat] using hlb)
  · refine le_antisymm ?_ (by rw [minimaxRisk_def]; exact ENNReal.toReal_nonneg)
    refine minimaxRisk_le_of_estimator le_rfl (fun y : Fin 2 → ℝ ↦ y) (fun β _ ↦ hmeas_l2 β)
      fun β _ ↦ ?_
    have hv0 : Real.toNNReal ((0 : ℝ) ^ 2) = 0 := by simp
    have hP0 : sparseLinearRegressionFamily X 0 β =
        Measure.pi fun i : Fin 2 ↦ Measure.dirac (β i) := by
      rw [sparseLinearRegressionFamily_apply]
      congr 1; funext i
      rw [hv0, gaussianReal_zero_var]
      simp [X]
    rw [hP0]
    have hsum : (fun y : Fin 2 → ℝ ↦ ENNReal.ofReal (vecL2NormSq (β - y))) =
        fun y ↦ ENNReal.ofReal ((β 0 - y 0) ^ 2) + ENNReal.ofReal ((β 1 - y 1) ^ 2) := by
      funext y
      rw [vecL2NormSq_def, Fin.sum_univ_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rfl
    have hm0 : Measurable fun y : Fin 2 → ℝ ↦ ENNReal.ofReal ((β 0 - y 0) ^ 2) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.sub (measurable_pi_apply 0)).pow_const 2)
    rw [hsum, lintegral_add_left hm0]
    have hmarg0 : ∀ i : Fin 2,
        ∫⁻ y, ENNReal.ofReal ((β i - y i) ^ 2) ∂(Measure.pi fun k : Fin 2 ↦ Measure.dirac (β k)) =
          0 := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun k : Fin 2 ↦ Measure.dirac (β k)) i
      have hfm : Measurable fun x : ℝ ↦ ENNReal.ofReal ((β i - x) ^ 2) :=
        ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_id).pow_const 2)
      change ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal ((β i - Function.eval i y) ^ 2) ∂_ = 0
      rw [hmp.lintegral_comp hfm, lintegral_dirac' _ hfm]
      simp
    rw [hmarg0 0, hmarg0 1, add_zero]
    simp
  · refine le_antisymm ?_ (by rw [minimaxRisk_def]; exact ENNReal.toReal_nonneg)
    refine minimaxRisk_le_of_estimator le_rfl (fun _ : Fin 2 → ℝ ↦ (0 : Fin 2 → ℝ))
      (fun _ _ ↦ measurable_const) fun β hβ ↦ ?_
    rw [sparseBall_zero, Set.mem_singleton_iff] at hβ
    subst hβ
    simp

end Witnesses

end PaperLib.Statistics.SnellQuantileLassoMinimax
