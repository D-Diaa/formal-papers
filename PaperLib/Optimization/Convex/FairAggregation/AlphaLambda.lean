module

public import PaperLib.Optimization.Convex.FairAggregation.Owa
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Constant-Elasticity $\alpha$-Fairness and $(\alpha, \lambda)$-Fair Operators

Reusable optimization infrastructure for the scalar constant-elasticity utility $u_\alpha$,
the $\alpha$-fairness operator $\Psi_\alpha$, and the $(\alpha, \lambda)$-fair operator
$F_{\alpha, \lambda}$, building on `PaperLib.Optimization.Convex.FairAggregation.Owa`.

## Main definitions

- `PaperLib.Optimization.alphaUtility`: scalar constant-elasticity utility $u_\alpha(w)$.
- `PaperLib.Optimization.alphaFairness`: $\alpha$-fairness operator $\Psi_\alpha(W)$.
- `PaperLib.Optimization.alphaLambdaFair`: $(\alpha, \lambda)$-fair operator
  $F_{\alpha, \lambda}(W)$.

## Main results

- **Scalar utility**: `PaperLib.Optimization.strictMonoOn_alphaUtility_Ioi`,
  `PaperLib.Optimization.strictMonoOn_alphaUtility_Ici`,
  `PaperLib.Optimization.concaveOn_alphaUtility_Ioi`,
  `PaperLib.Optimization.strictConcaveOn_alphaUtility_Ioi`,
  `PaperLib.Optimization.concaveOn_alphaUtility_Ici`,
  `PaperLib.Optimization.continuousOn_alphaUtility_Ioi`,
  `PaperLib.Optimization.continuousOn_alphaUtility_Ici`,
  `PaperLib.Optimization.alphaUtility_transfer_le`,
  `PaperLib.Optimization.alphaUtility_transfer_lt`.
- **$\alpha$- and $(\alpha, \lambda)$-fair operators**:
  `PaperLib.Optimization.alphaLambdaFair_comp_perm`,
  `PaperLib.Optimization.alphaLambdaFair_avgOwaWeights`,
  `PaperLib.Optimization.alphaLambdaFair_minOwaWeights`,
  `PaperLib.Optimization.alphaLambdaFair_eq_inf_perm_pos`,
  `PaperLib.Optimization.alphaLambdaFair_eq_inf_perm_nonneg`,
  `PaperLib.Optimization.concaveOn_alphaLambdaFair_pos`,
  `PaperLib.Optimization.concaveOn_alphaLambdaFair_nonneg`,
  `PaperLib.Optimization.continuousOn_alphaLambdaFair_pos`,
  `PaperLib.Optimization.continuousOn_alphaLambdaFair_nonneg`,
  `PaperLib.Optimization.alphaLambdaFair_mono_pos`,
  `PaperLib.Optimization.alphaLambdaFair_mono_nonneg`,
  `PaperLib.Optimization.alphaLambdaFair_transfer_le`,
  `PaperLib.Optimization.alphaLambdaFair_smul_of_ne_one`,
  `PaperLib.Optimization.alphaLambdaFair_smul_one`,
  `PaperLib.Optimization.alphaLambdaFair_smul_le_iff`, plus sharpness and unboundedness theorems.

## References

- Jeonghoon Mo and Jean Walrand, *Fair end-to-end window-based congestion control*,
  IEEE/ACM Trans. Networking 8 (2000), 556–567.
- Tian Lan, David Kao, Mung Chiang, and Ashutosh Sabharwal, *An axiomatic theory of fairness
  in network resource allocation*, Proc. IEEE INFOCOM (2010), 1–9.
- Włodzimierz Ogryczak, Hanan Luss, Michał Pióro, Dritan Nace, Artur Tomaszewski,
  *Fair Optimization and Networks: A Survey*, Journal of Applied Mathematics (2014), 612018.
-/

public section

namespace PaperLib.Optimization

/-! ### Scalar constant-elasticity utility -/

section AlphaUtility

/-- The scalar constant-elasticity utility `u_α(w)`: `Real.log w` if `α = 1`, and
`w ^ (1 - α) / (1 - α)` otherwise. -/
noncomputable def alphaUtility (α w : ℝ) : ℝ :=
  if α = 1 then Real.log w else w ^ (1 - α) / (1 - α)

/-- Definitional equality for `PaperLib.Optimization.alphaUtility`. -/
lemma alphaUtility_def (α w : ℝ) :
    alphaUtility α w = if α = 1 then Real.log w else w ^ (1 - α) / (1 - α) := by
  rw [alphaUtility]

@[simp, grind =] lemma alphaUtility_one (w : ℝ) :
    alphaUtility 1 w = Real.log w := by
  simp [alphaUtility_def]

/-- Explicit power formula for `alphaUtility α w` when `α ≠ 1`. -/
lemma alphaUtility_of_ne_one {α : ℝ} (hα : α ≠ 1) (w : ℝ) :
    alphaUtility α w = w ^ (1 - α) / (1 - α) := by
  simp [alphaUtility_def, hα]

@[simp, grind =] lemma alphaUtility_zero_left (w : ℝ) :
    alphaUtility 0 w = w := by
  simp [alphaUtility_def]

/-- At `α = 1` and `w = 1`, `alphaUtility 1 1 = 0`. -/
lemma alphaUtility_one_one : alphaUtility 1 1 = 0 := by
  simp

/-- At `w = 0`, `alphaUtility α 0 = 0` whenever `α < 1`. -/
lemma alphaUtility_zero_right_of_lt_one {α : ℝ} (hα : α < 1) :
    alphaUtility α 0 = 0 := by
  rw [alphaUtility_of_ne_one hα.ne, Real.zero_rpow (sub_pos.mpr hα).ne', zero_div]

/-- At `w = 1`, `alphaUtility α 1 = (1 - α)⁻¹` whenever `α ≠ 1`. -/
lemma alphaUtility_one_right {α : ℝ} (hα : α ≠ 1) :
    alphaUtility α 1 = (1 - α)⁻¹ := by
  rw [alphaUtility_of_ne_one hα, Real.one_rpow, one_div]

/-- For `α < 1` and `0 ≤ w`, `0 ≤ alphaUtility α w`. -/
theorem alphaUtility_nonneg_of_lt_one {α w : ℝ} (hα : α < 1) (hw : 0 ≤ w) :
    0 ≤ alphaUtility α w := by
  rw [alphaUtility_of_ne_one hα.ne]
  exact div_nonneg (Real.rpow_nonneg hw _) (sub_pos.mpr hα).le

/-- For `1 < α` and `0 < w`, `alphaUtility α w < 0`. -/
theorem alphaUtility_neg_of_gt_one {α w : ℝ} (hα : 1 < α) (hw : 0 < w) :
    alphaUtility α w < 0 := by
  rw [alphaUtility_of_ne_one hα.ne']
  exact div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hw _) (sub_neg.mpr hα)

/-- At `α = 1`, `alphaUtility 1 w < 0` for `0 < w < 1`. -/
theorem alphaUtility_one_neg_of_lt_one {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    alphaUtility 1 w < 0 := by
  rw [alphaUtility_one]
  exact Real.log_neg hw0 hw1

/-- For `α ≠ 1` and positive `t`, `w`,
`alphaUtility α (t * w) = t ^ (1 - α) * alphaUtility α w`. -/
lemma alphaUtility_mul_of_ne_one {α : ℝ} (hα : α ≠ 1) {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    alphaUtility α (t * w) = t ^ (1 - α) * alphaUtility α w := by
  rw [alphaUtility_of_ne_one hα, alphaUtility_of_ne_one hα, Real.mul_rpow ht.le hw.le,
    mul_div_assoc]

/-- For `0 ≤ α`, `alphaUtility α` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_alphaUtility_Ioi {α : ℝ} (hα : 0 ≤ α) :
    StrictMonoOn (alphaUtility α) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hα with rfl | _
  · intro x _ y _ hxy
    simpa only [alphaUtility_zero_left] using hxy
  · rcases lt_trichotomy α 1 with hα1 | rfl | hα1
    · intro x (hx : 0 < x) y (hy : 0 < y) hxy
      rw [alphaUtility_of_ne_one hα1.ne, alphaUtility_of_ne_one hα1.ne]
      exact div_lt_div_of_pos_right
        (Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hα1) hx.le hy.le hxy)
        (sub_pos.mpr hα1)
    · intro x (hx : 0 < x) y (hy : 0 < y) hxy
      rw [alphaUtility_one, alphaUtility_one]
      exact Real.strictMonoOn_log hx hy hxy
    · intro x (hx : 0 < x) y (hy : 0 < y) hxy
      rw [alphaUtility_of_ne_one hα1.ne', alphaUtility_of_ne_one hα1.ne']
      exact div_lt_div_of_neg_of_lt (sub_neg.mpr hα1)
        (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hα1) hx hy hxy)

/-- For `0 ≤ α < 1`, `alphaUtility α` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_alphaUtility_Ici {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    StrictMonoOn (alphaUtility α) (Set.Ici 0) := by
  rcases eq_or_lt_of_le hα0 with rfl | _
  · intro x _ y _ hxy
    simpa only [alphaUtility_zero_left] using hxy
  · intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    rw [alphaUtility_of_ne_one hα1.ne, alphaUtility_of_ne_one hα1.ne]
    exact div_lt_div_of_pos_right
      (Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hα1) hx hy hxy)
      (sub_pos.mpr hα1)

private lemma strictConcaveOn_smul_pos {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : StrictConcaveOn ℝ s f) :
    StrictConcaveOn ℝ s (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  calc
    a • (c * f x) + b • (c * f y) = c * (a • f x + b • f y) := by
      simp only [smul_eq_mul]
      ring
    _ < c * f (a • x + b • y) := mul_lt_mul_of_pos_left (hf.2 hx hy hxy ha hb hab) hc

private lemma strictConvexOn_rpow_Ioi_of_neg {r : ℝ} (hr : r < 0) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ r) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) ?_ ?_
  · exact continuousOn_id.rpow_const fun x (hx : 0 < x) ↦ Or.inl hx.ne'
  · rw [interior_Ioi]
    intro x (hx : 0 < x) y (hy : 0 < y) hxy
    rw [Real.deriv_rpow_const, Real.deriv_rpow_const]
    exact mul_lt_mul_of_neg_left
      (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (by linarith) hx hy hxy) hr

/-- For `0 < α`, `alphaUtility α` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_alphaUtility_Ioi {α : ℝ} (hα : 0 < α) :
    StrictConcaveOn ℝ (Set.Ioi 0) (alphaUtility α) := by
  rcases lt_trichotomy α 1 with hα1 | rfl | hα1
  · have hbase : StrictConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ (1 - α)) :=
      (Real.strictConcaveOn_rpow (sub_pos.mpr hα1) (by linarith)).subset
        Set.Ioi_subset_Ici_self (convex_Ioi 0)
    refine (strictConcaveOn_smul_pos (inv_pos.mpr (sub_pos.mpr hα1)) hbase).congr fun x _ ↦ ?_
    rw [alphaUtility_of_ne_one hα1.ne, div_eq_inv_mul]
  · refine strictConcaveOn_log_Ioi.congr fun x _ ↦ ?_
    rw [alphaUtility_one]
  · have hbase : StrictConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ -(x ^ (1 - α))) :=
      (strictConvexOn_rpow_Ioi_of_neg (sub_neg.mpr hα1)).neg
    refine (strictConcaveOn_smul_pos (inv_pos.mpr (sub_pos.mpr hα1)) hbase).congr fun x _ ↦ ?_
    dsimp only
    rw [alphaUtility_of_ne_one hα1.ne']
    have hne : 1 - α ≠ 0 := (sub_neg.mpr hα1).ne
    have hne' : α - 1 ≠ 0 := (sub_pos.mpr hα1).ne'
    field_simp
    ring

/-- For `0 ≤ α`, `alphaUtility α` is concave on `(0, ∞)`. -/
theorem concaveOn_alphaUtility_Ioi {α : ℝ} (hα : 0 ≤ α) :
    ConcaveOn ℝ (Set.Ioi 0) (alphaUtility α) := by
  rcases eq_or_lt_of_le hα with rfl | hα0
  · refine (concaveOn_id (convex_Ioi 0)).congr fun x _ ↦ ?_
    exact (alphaUtility_zero_left x).symm
  · exact (strictConcaveOn_alphaUtility_Ioi hα0).concaveOn

/-- For `0 ≤ α < 1`, `alphaUtility α` is concave on `[0, ∞)`. -/
theorem concaveOn_alphaUtility_Ici {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ConcaveOn ℝ (Set.Ici 0) (alphaUtility α) := by
  have hbase : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ x ^ (1 - α)) :=
    Real.concaveOn_rpow (sub_nonneg.mpr hα1.le) (by linarith)
  refine (hbase.smul (inv_nonneg.mpr (sub_pos.mpr hα1).le)).congr fun x _ ↦ ?_
  dsimp only
  rw [alphaUtility_of_ne_one hα1.ne, smul_eq_mul, div_eq_inv_mul]

/-- For every `α : ℝ`, `alphaUtility α` is continuous on `(0, ∞)`. -/
theorem continuousOn_alphaUtility_Ioi (α : ℝ) :
    ContinuousOn (alphaUtility α) (Set.Ioi 0) := by
  by_cases hα : α = 1
  · subst hα
    have hlog : ContinuousOn Real.log (Set.Ioi 0) :=
      Real.continuousOn_log.mono fun _ (hx : 0 < _) ↦ hx.ne'
    exact hlog.congr fun x _ ↦ alphaUtility_one x
  · refine ((continuousOn_id.rpow_const (p := 1 - α)
      fun x (hx : 0 < x) ↦ Or.inl hx.ne').div_const (1 - α)).congr fun x _ ↦ ?_
    dsimp only
    exact alphaUtility_of_ne_one hα x

/-- For every `α < 1`, `alphaUtility α` is continuous on `[0, ∞)`. -/
theorem continuousOn_alphaUtility_Ici {α : ℝ} (hα1 : α < 1) :
    ContinuousOn (alphaUtility α) (Set.Ici 0) := by
  refine ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (sub_nonneg.mpr hα1.le)).div_const
    (1 - α)).congr fun x _ ↦ ?_
  dsimp only
  exact alphaUtility_of_ne_one hα1.ne x

/-- Scalar Pigou–Dalton transfer inequality for `0 ≤ α`, `0 < a < b`, and
`0 < δ ≤ (b - a) / 2`. -/
theorem alphaUtility_transfer_le {α a b δ : ℝ} (hα : 0 ≤ α) (ha : 0 < a) (hab : a < b)
    (hδ0 : 0 < δ) (hδ : δ ≤ (b - a) / 2) :
    alphaUtility α a + alphaUtility α b ≤ alphaUtility α (a + δ) + alphaUtility α (b - δ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let t : ℝ := δ / (b - a)
  have ht0 : 0 ≤ t := div_nonneg hδ0.le hba.le
  have ht1 : 0 ≤ 1 - t := by
    have ht_half : t ≤ 1 / 2 := (div_le_div_iff_of_pos_right hba).mpr hδ |>.trans_eq (by
      field_simp)
    linarith
  have hsum1 : (1 - t) + t = 1 := by ring
  have hsum2 : t + (1 - t) = 1 := by ring
  have hcomb1 : (1 - t) • a + t • b = a + δ := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hcomb2 : t • a + (1 - t) • b = b - δ := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hb : 0 < b := ha.trans hab
  have hc1 := (concaveOn_alphaUtility_Ioi hα).2 ha hb ht1 ht0 hsum1
  have hc2 := (concaveOn_alphaUtility_Ioi hα).2 ha hb ht0 ht1 hsum2
  rw [hcomb1] at hc1
  rw [hcomb2] at hc2
  have hadd := add_le_add hc1 hc2
  simp only [smul_eq_mul] at hadd
  linarith

/-- Strict scalar Pigou–Dalton transfer inequality for `0 < α`, `0 < a < b`, and
`0 < δ ≤ (b - a) / 2`. -/
theorem alphaUtility_transfer_lt {α a b δ : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b)
    (hδ0 : 0 < δ) (hδ : δ ≤ (b - a) / 2) :
    alphaUtility α a + alphaUtility α b < alphaUtility α (a + δ) + alphaUtility α (b - δ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let t : ℝ := δ / (b - a)
  have ht0 : 0 < t := div_pos hδ0 hba
  have ht1 : 0 < 1 - t := by
    have ht_half : t ≤ 1 / 2 := (div_le_div_iff_of_pos_right hba).mpr hδ |>.trans_eq (by
      field_simp)
    linarith
  have hsum1 : (1 - t) + t = 1 := by ring
  have hsum2 : t + (1 - t) = 1 := by ring
  have hcomb1 : (1 - t) • a + t • b = a + δ := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hcomb2 : t • a + (1 - t) • b = b - δ := by
    simp only [smul_eq_mul, t]
    field_simp
    ring
  have hb : 0 < b := ha.trans hab
  have hc1 := (strictConcaveOn_alphaUtility_Ioi hα).2 ha hb hab.ne ht1 ht0 hsum1
  have hc2 := (strictConcaveOn_alphaUtility_Ioi hα).2 ha hb hab.ne ht0 ht1 hsum2
  rw [hcomb1] at hc1
  rw [hcomb2] at hc2
  have hadd := add_lt_add hc1 hc2
  simp only [smul_eq_mul] at hadd
  linarith

end AlphaUtility

/-! ### Constant-elasticity $\alpha$-fairness operator -/

section AlphaFairness

/-- The $\alpha$-fairness operator `Ψ_α(W) = ∑ j, alphaUtility α (W j)`. -/
noncomputable def alphaFairness {p : ℕ} (α : ℝ) (W : Fin p → ℝ) : ℝ :=
  ∑ j, alphaUtility α (W j)

/-- Definitional equality for `PaperLib.Optimization.alphaFairness`. -/
lemma alphaFairness_def {p : ℕ} (α : ℝ) (W : Fin p → ℝ) :
    alphaFairness α W = ∑ j, alphaUtility α (W j) := by
  rw [alphaFairness]

/-- Permutation symmetry: permuting coordinates of `W` preserves `alphaFairness α W`. -/
@[simp, grind =] theorem alphaFairness_comp_perm {p : ℕ} (α : ℝ) (W : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) :
    alphaFairness α (W ∘ σ) = alphaFairness α W := by
  simp only [alphaFairness_def, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ alphaUtility α (W j)

@[simp, grind =] lemma alphaFairness_zero_left {p : ℕ} (W : Fin p → ℝ) :
    alphaFairness 0 W = ∑ j, W j := by
  simp [alphaFairness_def]

/-- Evaluation of `alphaFairness α` on a constant vector. -/
theorem alphaFairness_const {p : ℕ} (α c : ℝ) :
    alphaFairness α (fun _ : Fin p ↦ c) = (p : ℝ) * alphaUtility α c := by
  simp [alphaFairness_def]

end AlphaFairness

/-! ### The $(\alpha, \lambda)$-fair operator -/

section AlphaLambdaFair

/-- The $(\alpha, \lambda)$-fair operator
`F_{α, λ}(W) = ∑ j, lam j * alphaUtility α (sortedVec W j)`. -/
noncomputable def alphaLambdaFair {p : ℕ} (α : ℝ) (lam W : Fin p → ℝ) : ℝ :=
  ∑ j, lam j * alphaUtility α (sortedVec W j)

/-- Definitional equality for `PaperLib.Optimization.alphaLambdaFair`. -/
lemma alphaLambdaFair_def {p : ℕ} (α : ℝ) (lam W : Fin p → ℝ) :
    alphaLambdaFair α lam W = ∑ j, lam j * alphaUtility α (sortedVec W j) := by
  rw [alphaLambdaFair]

/-- Symmetry: permuting coordinates of `W` leaves `alphaLambdaFair α lam W` unchanged. -/
@[simp, grind =] theorem alphaLambdaFair_comp_perm {p : ℕ} (α : ℝ) (lam W : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) :
    alphaLambdaFair α lam (W ∘ σ) = alphaLambdaFair α lam W := by
  simp only [alphaLambdaFair_def, sortedVec_comp_perm]

/-- At `α = 0`, `alphaLambdaFair 0 lam W` specializes to the OWA operator `owaOp lam W`. -/
theorem alphaLambdaFair_zero_left {p : ℕ} (lam W : Fin p → ℝ) :
    alphaLambdaFair 0 lam W = owaOp lam W := by
  simp [alphaLambdaFair_def, owaOp_def]

/-- For uniform weights `avgOwaWeights p`, `alphaLambdaFair α (avgOwaWeights p) W` equals
`p⁻¹ * alphaFairness α W`. -/
theorem alphaLambdaFair_avgOwaWeights {p : ℕ} (α : ℝ) (W : Fin p → ℝ) :
    alphaLambdaFair α (avgOwaWeights p) W = (p : ℝ)⁻¹ * alphaFairness α W := by
  rw [alphaLambdaFair_def, alphaFairness_def]
  have hsum :
      ∑ j : Fin p, avgOwaWeights p j * alphaUtility α (sortedVec W j) =
        ∑ j : Fin p, (p : ℝ)⁻¹ * alphaUtility α (W (Tuple.sort W j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [avgOwaWeights_apply, sortedVec_def, Function.comp_apply]
  rw [hsum, ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Tuple.sort W) fun j ↦ alphaUtility α (W j)

/-- For Rawlsian weights `minOwaWeights p`, `alphaLambdaFair α (minOwaWeights p) W` equals
`alphaUtility α (min_j W j)`. -/
theorem alphaLambdaFair_minOwaWeights {p : ℕ} [NeZero p] (α : ℝ) (W : Fin p → ℝ) :
    alphaLambdaFair α (minOwaWeights p) W =
      alphaUtility α (Finset.univ.inf' Finset.univ_nonempty W) := by
  rw [alphaLambdaFair_def, ← sortedVec_zero_eq_inf']
  have hsum :
      ∑ j : Fin p, minOwaWeights p j * alphaUtility α (sortedVec W j) =
        ∑ j : Fin p, if j = 0 then alphaUtility α (sortedVec W j) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [minOwaWeights_apply, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> simp
  rw [hsum]
  simp

/-- For a nondecreasing vector `W`, `alphaLambdaFair α lam W` equals
`∑ j, lam j * alphaUtility α (W j)`. -/
theorem alphaLambdaFair_eq_sum_of_monotone {p : ℕ} (α : ℝ) (lam : Fin p → ℝ) {W : Fin p → ℝ}
    (hW : Monotone W) :
    alphaLambdaFair α lam W = ∑ j, lam j * alphaUtility α (W j) := by
  rw [alphaLambdaFair_def, sortedVec_eq_self_of_monotone hW]

/-- Variational OWA representation on `{W | ∀ j, 0 < W j}` for `0 ≤ α`:
`alphaLambdaFair α lam W = owaOp lam (alphaUtility α ∘ W)`. -/
theorem alphaLambdaFair_eq_owaOp_comp_pos {p : ℕ} {α : ℝ} (hα : 0 ≤ α) (lam : Fin p → ℝ)
    {W : Fin p → ℝ} (hW : ∀ j, 0 < W j) :
    alphaLambdaFair α lam W = owaOp lam (alphaUtility α ∘ W) := by
  have hcomp : sortedVec (alphaUtility α ∘ W) = alphaUtility α ∘ sortedVec W :=
    sortedVec_comp_strictMonoOn (strictMonoOn_alphaUtility_Ioi hα) hW
  rw [owaOp_def, hcomp, alphaLambdaFair_def]
  rfl

/-- Variational OWA representation on `{W | ∀ j, 0 ≤ W j}` for `0 ≤ α < 1`:
`alphaLambdaFair α lam W = owaOp lam (alphaUtility α ∘ W)`. -/
theorem alphaLambdaFair_eq_owaOp_comp_nonneg {p : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (lam : Fin p → ℝ) {W : Fin p → ℝ} (hW : ∀ j, 0 ≤ W j) :
    alphaLambdaFair α lam W = owaOp lam (alphaUtility α ∘ W) := by
  have hcomp : sortedVec (alphaUtility α ∘ W) = alphaUtility α ∘ sortedVec W :=
    sortedVec_comp_strictMonoOn (strictMonoOn_alphaUtility_Ici hα0 hα1) hW
  rw [owaOp_def, hcomp, alphaLambdaFair_def]
  rfl

/-- Min–max permutation representation on `{W | ∀ j, 0 < W j}` for `0 ≤ α` and nonincreasing
weights `lam`. -/
theorem alphaLambdaFair_eq_inf_perm_pos {p : ℕ} {α : ℝ} (hα : 0 ≤ α) {lam : Fin p → ℝ}
    (hanti : Antitone lam) {W : Fin p → ℝ} (hW : ∀ j, 0 < W j) :
    alphaLambdaFair α lam W =
      Finset.univ.inf' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin p) ↦ ∑ j, lam j * alphaUtility α (W (σ j))) := by
  rw [alphaLambdaFair_eq_owaOp_comp_pos hα lam hW, owaOp_eq_inf_perm hanti]
  rfl

/-- Min–max permutation representation on `{W | ∀ j, 0 ≤ W j}` for `0 ≤ α < 1` and
nonincreasing weights `lam`. -/
theorem alphaLambdaFair_eq_inf_perm_nonneg {p : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {lam : Fin p → ℝ} (hanti : Antitone lam) {W : Fin p → ℝ} (hW : ∀ j, 0 ≤ W j) :
    alphaLambdaFair α lam W =
      Finset.univ.inf' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin p) ↦ ∑ j, lam j * alphaUtility α (W (σ j))) := by
  rw [alphaLambdaFair_eq_owaOp_comp_nonneg hα0 hα1 lam hW, owaOp_eq_inf_perm hanti]
  rfl

private lemma convex_pos_orthant (p : ℕ) :
    Convex ℝ {W : Fin p → ℝ | ∀ j, 0 < W j} := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab j
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst b
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add, one_mul] using hW₂ j
  · have h1 : 0 < a * W₁ j := mul_pos ha_pos (hW₁ j)
    have h2 : 0 ≤ b * W₂ j := mul_nonneg hb (hW₂ j).le
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_pos_of_pos_of_nonneg h1 h2

private lemma convex_nonneg_orthant (p : ℕ) :
    Convex ℝ {W : Fin p → ℝ | ∀ j, 0 ≤ W j} := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb _ j
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    add_nonneg (mul_nonneg ha (hW₁ j)) (mul_nonneg hb (hW₂ j))

/-- Concavity of `alphaLambdaFair α lam` on `{W | ∀ j, 0 < W j}` when `0 ≤ α`, `∀ j, 0 ≤ lam j`,
and `Antitone lam`. -/
theorem concaveOn_alphaLambdaFair_pos {p : ℕ} {α : ℝ} (hα : 0 ≤ α) {lam : Fin p → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hanti : Antitone lam) :
    ConcaveOn ℝ {W : Fin p → ℝ | ∀ j, 0 < W j} (alphaLambdaFair α lam) := by
  refine ⟨convex_pos_orthant p, fun W₁ hW₁ W₂ hW₂ a b ha hb hab ↦ ?_⟩
  have hconv_comb : ∀ j, 0 < (a • W₁ + b • W₂) j :=
    convex_pos_orthant p hW₁ hW₂ ha hb hab
  rw [alphaLambdaFair_eq_owaOp_comp_pos hα lam hW₁,
    alphaLambdaFair_eq_owaOp_comp_pos hα lam hW₂,
    alphaLambdaFair_eq_owaOp_comp_pos hα lam hconv_comb]
  have h_owa :
      a • owaOp lam (alphaUtility α ∘ W₁) + b • owaOp lam (alphaUtility α ∘ W₂) ≤
        owaOp lam (a • (alphaUtility α ∘ W₁) + b • (alphaUtility α ∘ W₂)) :=
    (concaveOn_owaOp hanti).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have h_pt :
      ∀ j, (a • (alphaUtility α ∘ W₁) + b • (alphaUtility α ∘ W₂)) j ≤
        (alphaUtility α ∘ (a • W₁ + b • W₂)) j := by
    intro j
    exact (concaveOn_alphaUtility_Ioi hα).2 (hW₁ j) (hW₂ j) ha hb hab
  exact h_owa.trans (owaOp_mono hlam h_pt)

/-- Concavity of `alphaLambdaFair α lam` on `{W | ∀ j, 0 ≤ W j}` when `0 ≤ α < 1`,
`∀ j, 0 ≤ lam j`, and `Antitone lam`. -/
theorem concaveOn_alphaLambdaFair_nonneg {p : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {lam : Fin p → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hanti : Antitone lam) :
    ConcaveOn ℝ {W : Fin p → ℝ | ∀ j, 0 ≤ W j} (alphaLambdaFair α lam) := by
  refine ⟨convex_nonneg_orthant p, fun W₁ hW₁ W₂ hW₂ a b ha hb hab ↦ ?_⟩
  have hconv_comb : ∀ j, 0 ≤ (a • W₁ + b • W₂) j :=
    convex_nonneg_orthant p hW₁ hW₂ ha hb hab
  rw [alphaLambdaFair_eq_owaOp_comp_nonneg hα0 hα1 lam hW₁,
    alphaLambdaFair_eq_owaOp_comp_nonneg hα0 hα1 lam hW₂,
    alphaLambdaFair_eq_owaOp_comp_nonneg hα0 hα1 lam hconv_comb]
  have h_owa :
      a • owaOp lam (alphaUtility α ∘ W₁) + b • owaOp lam (alphaUtility α ∘ W₂) ≤
        owaOp lam (a • (alphaUtility α ∘ W₁) + b • (alphaUtility α ∘ W₂)) :=
    (concaveOn_owaOp hanti).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have h_pt :
      ∀ j, (a • (alphaUtility α ∘ W₁) + b • (alphaUtility α ∘ W₂)) j ≤
        (alphaUtility α ∘ (a • W₁ + b • W₂)) j := by
    intro j
    exact (concaveOn_alphaUtility_Ici hα0 hα1).2 (hW₁ j) (hW₂ j) ha hb hab
  exact h_owa.trans (owaOp_mono hlam h_pt)

private lemma sortedVec_add_const {p : ℕ} (W : Fin p → ℝ) (c : ℝ) :
    sortedVec (fun k ↦ W k + c) = fun j ↦ sortedVec W j + c := by
  have hmono : Monotone ((fun k ↦ W k + c) ∘ Tuple.sort W) := by
    intro i j hij
    have hsort : W (Tuple.sort W i) ≤ W (Tuple.sort W j) := by
      simpa only [sortedVec_def, Function.comp_apply] using monotone_sortedVec W hij
    exact add_le_add_left hsort c
  have hsort_eq :=
    ((Tuple.comp_sort_eq_comp_iff_monotone (f := fun k ↦ W k + c) (σ := Tuple.sort W)).mpr
      hmono).symm
  rw [sortedVec_def, sortedVec_def]
  exact hsort_eq

private lemma continuous_sortedVec {p : ℕ} :
    Continuous (sortedVec : (Fin p → ℝ) → Fin p → ℝ) := by
  refine continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun W₀ ↦ ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  have hev : ∀ᶠ W : Fin p → ℝ in nhds W₀, ∀ k, |W k - W₀ k| < ε / 2 := by
    rw [Filter.eventually_all]
    intro k
    have hproj : ContinuousAt (fun W : Fin p → ℝ ↦ W k) W₀ :=
      (continuous_apply k).continuousAt
    exact (Metric.continuousAt_iff'.mp hproj) (ε / 2) hδ
  refine hev.mono fun W hW ↦ ?_
  have hlo : ∀ k, (W₀ k - ε / 2) ≤ W k := fun k ↦ by
    have := (abs_lt.mp (hW k)).1
    linarith
  have hhi : ∀ k, W k ≤ (W₀ k + ε / 2) := fun k ↦ by
    have := (abs_lt.mp (hW k)).2
    linarith
  have hs_lo := sortedVec_mono hlo j
  have hs_hi := sortedVec_mono hhi j
  rw [show (fun k ↦ W₀ k - ε / 2) = fun k ↦ W₀ k + -(ε / 2) from rfl,
    sortedVec_add_const] at hs_lo
  rw [sortedVec_add_const] at hs_hi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma sortedVec_mem_Ioi {p : ℕ} {W : Fin p → ℝ} (hW : ∀ j, 0 < W j) (j : Fin p) :
    sortedVec W j ∈ Set.Ioi 0 := by
  rw [sortedVec_def, Function.comp_apply]
  exact hW (Tuple.sort W j)

private lemma sortedVec_mem_Ici {p : ℕ} {W : Fin p → ℝ} (hW : ∀ j, 0 ≤ W j) (j : Fin p) :
    sortedVec W j ∈ Set.Ici 0 := by
  rw [sortedVec_def, Function.comp_apply]
  exact hW (Tuple.sort W j)

/-- Continuity of `alphaLambdaFair α lam` on `{W | ∀ j, 0 < W j}`. -/
theorem continuousOn_alphaLambdaFair_pos {p : ℕ} (α : ℝ) (lam : Fin p → ℝ) :
    ContinuousOn (alphaLambdaFair α lam) {W : Fin p → ℝ | ∀ j, 0 < W j} := by
  have heq :
      Set.EqOn (alphaLambdaFair α lam)
        (fun W : Fin p → ℝ ↦ ∑ j, lam j * alphaUtility α (sortedVec W j))
        {W : Fin p → ℝ | ∀ j, 0 < W j} :=
    fun W _ ↦ alphaLambdaFair_def α lam W
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  refine continuousOn_const.mul ?_
  have hcomp :
      ContinuousOn (fun W : Fin p → ℝ ↦ alphaUtility α (sortedVec W j))
        {W : Fin p → ℝ | ∀ j, 0 < W j} :=
    (continuousOn_alphaUtility_Ioi α).comp
      ((continuous_apply j).comp continuous_sortedVec).continuousOn
      fun W hW ↦ sortedVec_mem_Ioi hW j
  exact hcomp

/-- Continuity of `alphaLambdaFair α lam` on `{W | ∀ j, 0 ≤ W j}` when `α < 1`. -/
theorem continuousOn_alphaLambdaFair_nonneg {p : ℕ} {α : ℝ} (hα1 : α < 1) (lam : Fin p → ℝ) :
    ContinuousOn (alphaLambdaFair α lam) {W : Fin p → ℝ | ∀ j, 0 ≤ W j} := by
  have heq :
      Set.EqOn (alphaLambdaFair α lam)
        (fun W : Fin p → ℝ ↦ ∑ j, lam j * alphaUtility α (sortedVec W j))
        {W : Fin p → ℝ | ∀ j, 0 ≤ W j} :=
    fun W _ ↦ alphaLambdaFair_def α lam W
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  refine continuousOn_const.mul ?_
  have hcomp :
      ContinuousOn (fun W : Fin p → ℝ ↦ alphaUtility α (sortedVec W j))
        {W : Fin p → ℝ | ∀ j, 0 ≤ W j} :=
    (continuousOn_alphaUtility_Ici hα1).comp
      ((continuous_apply j).comp continuous_sortedVec).continuousOn
      fun W hW ↦ sortedVec_mem_Ici hW j
  exact hcomp

/-- Pareto monotonicity on `{W | ∀ j, 0 < W j}`: nonnegative weights preserve coordinatewise
inequalities when `0 ≤ α`. -/
theorem alphaLambdaFair_mono_pos {p : ℕ} {α : ℝ} {lam W W' : Fin p → ℝ} (hα : 0 ≤ α)
    (hlam : ∀ j, 0 ≤ lam j) (hW : ∀ j, 0 < W j) (hle : ∀ j, W j ≤ W' j) :
    alphaLambdaFair α lam W ≤ alphaLambdaFair α lam W' := by
  have hW' : ∀ j, 0 < W' j := fun j ↦ (hW j).trans_le (hle j)
  rw [alphaLambdaFair_eq_owaOp_comp_pos hα lam hW, alphaLambdaFair_eq_owaOp_comp_pos hα lam hW']
  refine owaOp_mono hlam fun j ↦ ?_
  exact (strictMonoOn_alphaUtility_Ioi hα).monotoneOn (hW j) (hW' j) (hle j)

/-- Pareto monotonicity on `{W | ∀ j, 0 ≤ W j}`: nonnegative weights preserve coordinatewise
inequalities when `0 ≤ α < 1`. -/
theorem alphaLambdaFair_mono_nonneg {p : ℕ} {α : ℝ} {lam W W' : Fin p → ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (hlam : ∀ j, 0 ≤ lam j) (hW : ∀ j, 0 ≤ W j) (hle : ∀ j, W j ≤ W' j) :
    alphaLambdaFair α lam W ≤ alphaLambdaFair α lam W' := by
  have hW' : ∀ j, 0 ≤ W' j := fun j ↦ (hW j).trans (hle j)
  rw [alphaLambdaFair_eq_owaOp_comp_nonneg hα0 hα1 lam hW,
    alphaLambdaFair_eq_owaOp_comp_nonneg hα0 hα1 lam hW']
  refine owaOp_mono hlam fun j ↦ ?_
  exact (strictMonoOn_alphaUtility_Ici hα0 hα1).monotoneOn (hW j) (hW' j) (hle j)

/-- Pigou–Dalton transfer principle for `alphaLambdaFair`: transferring `δ ∈ (0, (W s - W r) / 2]`
from a richer coordinate `s` to a poorer coordinate `r` (`W r < W s`) does not decrease
`alphaLambdaFair α lam`. -/
theorem alphaLambdaFair_transfer_le {p : ℕ} {α : ℝ} {lam W : Fin p → ℝ} {r s : Fin p} {δ : ℝ}
    (hα : 0 ≤ α) (hlam : ∀ j, 0 ≤ lam j) (hanti : Antitone lam) (hW : ∀ j, 0 < W j)
    (hrs : W r < W s) (hδ0 : 0 < δ) (hδ : δ ≤ (W s - W r) / 2) :
    alphaLambdaFair α lam W ≤
      alphaLambdaFair α lam (Function.update (Function.update W r (W r + δ)) s (W s - δ)) := by
  have hdiff : 0 < W s - W r := sub_pos.mpr hrs
  let t : ℝ := δ / (W s - W r)
  have ht0 : 0 ≤ t := div_nonneg hδ0.le hdiff.le
  have ht1 : 0 ≤ 1 - t := by
    have ht_half : t ≤ 1 / 2 :=
      (div_le_div_iff_of_pos_right hdiff).mpr hδ |>.trans_eq (by field_simp)
    linarith
  have hsum : (1 - t) + t = 1 := by ring
  let τ : Equiv.Perm (Fin p) := Equiv.swap r s
  have hcomb :
      Function.update (Function.update W r (W r + δ)) s (W s - δ) =
        (1 - t) • W + t • (W ∘ τ) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, τ]
    by_cases hjs : j = s
    · subst hjs
      rw [Function.update_self, Equiv.swap_apply_right]
      simp only [t]
      field_simp
      ring
    · rw [Function.update_of_ne hjs]
      by_cases hjr : j = r
      · subst hjr
        rw [Function.update_self, Equiv.swap_apply_left]
        simp only [t]
        field_simp
        ring
      · rw [Function.update_of_ne hjr, Equiv.swap_apply_of_ne_of_ne hjr hjs]
        ring
  have hWτ : ∀ j, 0 < (W ∘ τ) j := fun j ↦ hW (τ j)
  have hconc := (concaveOn_alphaLambdaFair_pos hα hlam hanti).2 hW hWτ ht1 ht0 hsum
  rw [alphaLambdaFair_comp_perm, smul_eq_mul, smul_eq_mul, ← add_mul, hsum, one_mul,
    ← hcomb] at hconc
  exact hconc

/-- Constant-vector invariance: if `∑ j, lam j = 1`, then `alphaLambdaFair α lam (fun _ ↦ c)`
equals `alphaUtility α c`, independent of `p` and `lam`. -/
theorem alphaLambdaFair_const {p : ℕ} (α : ℝ) {lam : Fin p → ℝ} (hsum : ∑ j, lam j = 1) (c : ℝ) :
    alphaLambdaFair α lam (fun _ ↦ c) = alphaUtility α c := by
  simp only [alphaLambdaFair_def, sortedVec_const, ← Finset.sum_mul, hsum, one_mul]

/-- Population-size independence at `W = 1`: `alphaLambdaFair α lam 1 = alphaLambdaFair α lam' 1`
for any normalized weight vectors `lam : Fin p → ℝ` and `lam' : Fin q → ℝ`. -/
theorem alphaLambdaFair_ones_eq {p q : ℕ} (α : ℝ) {lam : Fin p → ℝ} {lam' : Fin q → ℝ}
    (hlam : ∑ j, lam j = 1) (hlam' : ∑ j, lam' j = 1) :
    alphaLambdaFair α lam (fun _ ↦ 1) = alphaLambdaFair α lam' (fun _ ↦ 1) := by
  rw [alphaLambdaFair_const α hlam 1, alphaLambdaFair_const α hlam' 1]

/-- For `α ≠ 1`, the population-size ratio at `1` equals `1`. -/
theorem alphaLambdaFair_ones_ratio_eq_one {p q : ℕ} {α : ℝ} (hα : α ≠ 1)
    {lam : Fin p → ℝ} {lam' : Fin q → ℝ} (hlam : ∑ j, lam j = 1) (hlam' : ∑ j, lam' j = 1) :
    alphaLambdaFair α lam (fun _ ↦ 1) / alphaLambdaFair α lam' (fun _ ↦ 1) = 1 := by
  rw [alphaLambdaFair_const α hlam 1, alphaLambdaFair_const α hlam' 1,
    alphaUtility_one_right hα, div_self (inv_ne_zero (sub_ne_zero.mpr hα.symm))]

/-- At `α = 1`, `alphaLambdaFair 1 lam (fun _ ↦ 1) = 0` whenever `∑ j, lam j = 1`. -/
theorem alphaLambdaFair_one_ones_eq_zero {p : ℕ} {lam : Fin p → ℝ} (hlam : ∑ j, lam j = 1) :
    alphaLambdaFair 1 lam (fun _ ↦ 1) = 0 := by
  rw [alphaLambdaFair_const 1 hlam 1, alphaUtility_one_one]

/-- Scale covariance for `α ≠ 1`:
`alphaLambdaFair α lam (t • W) = t ^ (1 - α) * alphaLambdaFair α lam W` for `t > 0` and
positive `W`. -/
theorem alphaLambdaFair_smul_of_ne_one {p : ℕ} {α : ℝ} (hα : α ≠ 1) (lam : Fin p → ℝ) {t : ℝ}
    (ht : 0 < t) {W : Fin p → ℝ} (hW : ∀ j, 0 < W j) :
    alphaLambdaFair α lam (t • W) = t ^ (1 - α) * alphaLambdaFair α lam W := by
  rw [alphaLambdaFair_def, sortedVec_smul ht.le, alphaLambdaFair_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : 0 < sortedVec W j := sortedVec_mem_Ioi hW j
  simp only [Pi.smul_apply, smul_eq_mul, alphaUtility_mul_of_ne_one hα ht hj]
  ring

/-- Scale covariance at `α = 1`:
`alphaLambdaFair 1 lam (t • W) = alphaLambdaFair 1 lam W + Real.log t` when `∑ j, lam j = 1`,
`t > 0`, and `W` is positive coordinatewise. -/
theorem alphaLambdaFair_smul_one {p : ℕ} {lam : Fin p → ℝ} (hsum : ∑ j, lam j = 1) {t : ℝ}
    (ht : 0 < t) {W : Fin p → ℝ} (hW : ∀ j, 0 < W j) :
    alphaLambdaFair 1 lam (t • W) = alphaLambdaFair 1 lam W + Real.log t := by
  rw [alphaLambdaFair_def, sortedVec_smul ht.le, alphaLambdaFair_def]
  have hterm :
      ∑ j : Fin p, lam j * alphaUtility 1 ((t • sortedVec W) j) =
        ∑ j : Fin p, (lam j * alphaUtility 1 (sortedVec W j) + lam j * Real.log t) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : 0 < sortedVec W j := sortedVec_mem_Ioi hW j
    simp only [Pi.smul_apply, smul_eq_mul, alphaUtility_one, Real.log_mul ht.ne' hj.ne']
    ring
  rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

/-- Positive rescaling preserves the preference order induced by `alphaLambdaFair α lam` on
`{W | ∀ j, 0 < W j}`. -/
theorem alphaLambdaFair_smul_le_iff {p : ℕ} {α : ℝ} (hα : 0 ≤ α) {lam : Fin p → ℝ}
    (hlam : IsSimplexWeights lam) {t : ℝ} (ht : 0 < t) {W W' : Fin p → ℝ}
    (hW : ∀ j, 0 < W j) (hW' : ∀ j, 0 < W' j) :
    alphaLambdaFair α lam (t • W) ≤ alphaLambdaFair α lam (t • W') ↔
      alphaLambdaFair α lam W ≤ alphaLambdaFair α lam W' := by
  rcases eq_or_lt_of_le hα with rfl | _
  · simp only [alphaLambdaFair_zero_left, owaOp_smul _ ht.le, mul_le_mul_iff_right₀ ht]
  · by_cases h1 : α = 1
    · subst h1
      rw [alphaLambdaFair_smul_one hlam.2 ht hW, alphaLambdaFair_smul_one hlam.2 ht hW',
        add_le_add_iff_right]
    · rw [alphaLambdaFair_smul_of_ne_one h1 lam ht hW,
        alphaLambdaFair_smul_of_ne_one h1 lam ht hW',
        mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos ht _)]

end AlphaLambdaFair

/-! ### Sharpness and counterexample witnesses -/

section Counterexamples

/-- Counterexample to literal scale invariance: `F_{0, avg}(2 • 1) ≠ F_{0, avg}(1)`. -/
theorem exists_alphaLambdaFair_smul_ne :
    ∃ (p : ℕ) (lam : Fin p → ℝ) (α t : ℝ) (W : Fin p → ℝ),
      2 ≤ p ∧ 0 ≤ α ∧ IsFairOwaWeights lam ∧ 0 < t ∧ (∀ j, 0 < W j) ∧
        alphaLambdaFair α lam (t • W) ≠ alphaLambdaFair α lam W := by
  refine ⟨2, avgOwaWeights 2, 0, 2, (fun _ ↦ 1), le_rfl, le_rfl,
    isFairOwaWeights_avgOwaWeights (by omega), by norm_num, fun _ ↦ zero_lt_one, ?_⟩
  have hsum : ∑ j : Fin 2, avgOwaWeights 2 j = 1 :=
    (isFairOwaWeights_avgOwaWeights (by omega)).sum_eq_one
  simp_rw [alphaLambdaFair_zero_left]
  rw [owaOp_smul _ (by norm_num), owaOp_const hsum 1]
  norm_num

/-- For `1 < α` and normalized weights `lam`, `alphaLambdaFair α lam` takes strictly negative
values on `{W | ∀ j, 0 < W j}` (witnessed by `W = fun _ ↦ 1`). -/
theorem exists_alphaLambdaFair_neg_of_gt_one {p : ℕ} {α : ℝ} (hα : 1 < α) {lam : Fin p → ℝ}
    (hsum : ∑ j, lam j = 1) :
    ∃ W : Fin p → ℝ, (∀ j, 0 < W j) ∧ alphaLambdaFair α lam W < 0 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
  rw [alphaLambdaFair_const α hsum 1]
  exact alphaUtility_neg_of_gt_one hα zero_lt_one

/-- At `α = 1` and for normalized weights `lam`, `alphaLambdaFair 1 lam` takes strictly negative
values on `{W | ∀ j, 0 < W j}` (witnessed by `W = fun _ ↦ 1 / 2`). -/
theorem exists_alphaLambdaFair_one_neg {p : ℕ} {lam : Fin p → ℝ} (hsum : ∑ j, lam j = 1) :
    ∃ W : Fin p → ℝ, (∀ j, 0 < W j) ∧ alphaLambdaFair 1 lam W < 0 := by
  refine ⟨fun _ ↦ 1 / 2, fun _ ↦ by norm_num, ?_⟩
  rw [alphaLambdaFair_const 1 hsum (1 / 2)]
  exact alphaUtility_one_neg_of_lt_one (by norm_num) (by norm_num)

/-- For `α < 1` and normalized weights `lam`, `alphaLambdaFair α lam` is not bounded above on
`{W | ∀ j, 0 < W j}`. -/
theorem not_bddAbove_alphaLambdaFair_of_lt_one {p : ℕ} {α : ℝ} (hα : α < 1) {lam : Fin p → ℝ}
    (hsum : ∑ j, lam j = 1) :
    ¬ BddAbove (alphaLambdaFair α lam '' {W : Fin p → ℝ | ∀ j, 0 < W j}) := by
  rintro ⟨M, hM⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  let B : ℝ := max 1 ((1 - α) * M) + 1
  have hB : 1 < B := by
    have h1 : 1 ≤ max 1 ((1 - α) * M) := le_max_left _ _
    linarith
  have hB_pos : 0 < B := zero_lt_one.trans hB
  let c : ℝ := B ^ (1 - α)⁻¹
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hB_pos _
  have hc_mem : alphaLambdaFair α lam (fun _ ↦ c) ∈
      alphaLambdaFair α lam '' {W : Fin p → ℝ | ∀ j, 0 < W j} :=
    ⟨fun _ ↦ c, fun _ ↦ hc_pos, rfl⟩
  have hle : alphaLambdaFair α lam (fun _ ↦ c) ≤ M := hM hc_mem
  rw [alphaLambdaFair_const α hsum c, alphaUtility_of_ne_one hα.ne] at hle
  have hpow : c ^ (1 - α) = B := Real.rpow_inv_rpow hB_pos.le h1α.ne'
  rw [hpow, div_le_iff₀ h1α] at hle
  have hBM : (1 - α) * M < B := by
    have h2 : (1 - α) * M ≤ max 1 ((1 - α) * M) := le_max_right _ _
    linarith
  linarith

/-- For `1 < α` and normalized weights `lam`, `alphaLambdaFair α lam` is not bounded below on
`{W | ∀ j, 0 < W j}`. -/
theorem not_bddBelow_alphaLambdaFair_of_gt_one {p : ℕ} {α : ℝ} (hα : 1 < α) {lam : Fin p → ℝ}
    (hsum : ∑ j, lam j = 1) :
    ¬ BddBelow (alphaLambdaFair α lam '' {W : Fin p → ℝ | ∀ j, 0 < W j}) := by
  rintro ⟨M, hM⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have h1α : 1 - α < 0 := sub_neg.mpr hα
  let B : ℝ := max 1 ((1 - α) * M) + 1
  have hB : 1 < B := by
    have h1 : 1 ≤ max 1 ((1 - α) * M) := le_max_left _ _
    linarith
  have hB_pos : 0 < B := zero_lt_one.trans hB
  let c : ℝ := (B ^ (α - 1)⁻¹)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hB_pos _)
  have hc_mem : alphaLambdaFair α lam (fun _ ↦ c) ∈
      alphaLambdaFair α lam '' {W : Fin p → ℝ | ∀ j, 0 < W j} :=
    ⟨fun _ ↦ c, fun _ ↦ hc_pos, rfl⟩
  have hle : M ≤ alphaLambdaFair α lam (fun _ ↦ c) := hM hc_mem
  rw [alphaLambdaFair_const α hsum c, alphaUtility_of_ne_one hα.ne'] at hle
  have hpow : c ^ (1 - α) = B := by
    have hneg : 1 - α = -(α - 1) := by ring
    rw [hneg, Real.rpow_neg hc_pos.le, ← Real.inv_rpow hc_pos.le, inv_inv,
      Real.rpow_inv_rpow hB_pos.le hα1.ne']
  rw [hpow] at hle
  have hmul := mul_le_mul_of_nonpos_left hle h1α.le
  rw [mul_div_cancel₀ _ h1α.ne] at hmul
  have hBM : (1 - α) * M < B := by
    have h2 : (1 - α) * M ≤ max 1 ((1 - α) * M) := le_max_right _ _
    linarith
  linarith

/-- At `α = 1` and for normalized weights `lam`, `alphaLambdaFair 1 lam` is not bounded above on
`{W | ∀ j, 0 < W j}`. -/
theorem not_bddAbove_alphaLambdaFair_one {p : ℕ} {lam : Fin p → ℝ} (hsum : ∑ j, lam j = 1) :
    ¬ BddAbove (alphaLambdaFair 1 lam '' {W : Fin p → ℝ | ∀ j, 0 < W j}) := by
  rintro ⟨M, hM⟩
  let c : ℝ := Real.exp (M + 1)
  have hc_pos : 0 < c := Real.exp_pos (M + 1)
  have hle := hM ⟨fun _ ↦ c, fun _ ↦ hc_pos, rfl⟩
  rw [alphaLambdaFair_const 1 hsum c, alphaUtility_one, Real.log_exp] at hle
  linarith

/-- At `α = 1` and for normalized weights `lam`, `alphaLambdaFair 1 lam` is not bounded below on
`{W | ∀ j, 0 < W j}`. -/
theorem not_bddBelow_alphaLambdaFair_one {p : ℕ} {lam : Fin p → ℝ} (hsum : ∑ j, lam j = 1) :
    ¬ BddBelow (alphaLambdaFair 1 lam '' {W : Fin p → ℝ | ∀ j, 0 < W j}) := by
  rintro ⟨M, hM⟩
  let c : ℝ := Real.exp (M - 1)
  have hc_pos : 0 < c := Real.exp_pos (M - 1)
  have hle := hM ⟨fun _ ↦ c, fun _ ↦ hc_pos, rfl⟩
  rw [alphaLambdaFair_const 1 hsum c, alphaUtility_one, Real.log_exp] at hle
  linarith

end Counterexamples

end PaperLib.Optimization
