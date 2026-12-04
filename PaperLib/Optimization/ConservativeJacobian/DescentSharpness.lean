module

public import PaperLib.Optimization.ConservativeJacobian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries

/-!
# Sharpness Counterexamples for Definable Conservative-Gradient Descent

This module constructs three one-dimensional sharpness counterexamples showing that none of the
main hypotheses in `Optimization.bolte_pauwels_definable_descent` can be dropped or weakened:

1. `Optimization.sharpness_nonconvex_conservative_gradient`: on $\varphi(x) = |x|$ with the
   non-convex conservative gradient $J(0) = \{-1, 1\}$, iterates converge to $0$ with
   $0 \in \mathrm{conv}(J(0))$ yet $0 \notin J(0)$, showing the convex hull cannot be removed.
2. `Optimization.sharpness_unbounded_iterates`: on $\varphi(x) = x$ with $J(x) = \{1\}$ and
   $\alpha_k = (k + 1)^{-1}$, iterates diverge to $-\infty$ with empty cluster-point set and
   no critical point, showing boundedness cannot be omitted.
3. `Optimization.sharpness_signed_stepsizes`: on $\varphi(x) = \min(x, x/2)$ with oscillating
   signed step sizes where $\sum_{k < N} \alpha_k \to +\infty$ and $\sum \alpha_k^2 < \infty$,
   iterates converge to $0$ while $0 \notin \mathrm{conv}(J(z))$ everywhere, showing
   nonnegativity $\alpha_k \ge 0$ cannot be weakened to conditional divergence of
   $\sum \alpha_k$.

## Main declarations

- `Optimization.sharpness_nonconvex_conservative_gradient`
- `Optimization.sharpness_unbounded_iterates`
- `Optimization.sharpness_signed_stepsizes`
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Optimization

/-! ### One-Dimensional Sharpness Counterexamples -/

section SharpnessCounterexamples

private lemma isConservativeGradient_abs_real :
    IsConservativeGradient (fun x : ℝ ↦ |x|)
      (fun x : ℝ ↦ if x < 0 then {-1} else if 0 < x then {1} else {-1, 1}) := by
  let S : Fin 2 → Set ℝ := ![Iic 0, Ici 0]
  let f : Fin 2 → ℝ → ℝ := ![fun x : ℝ ↦ -x, fun x : ℝ ↦ x]
  have hcov : IsConservativeJacobian (fun x : ℝ ↦ |x|)
      (fun x ↦ {fderiv ℝ (f i) x | (i : Fin 2) (_ : x ∈ S i)}) := by
    refine isConservativeJacobian_of_finite_closed_cover
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
        simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b).locallyLipschitz
      (fun i ↦ by fin_cases i <;> [exact isClosed_Iic; exact isClosed_Ici])
      (by
        ext x
        simp only [mem_iUnion, Fin.exists_fin_two, Fin.isValue, mem_univ, iff_true]
        exact le_total x 0)
      (fun i ↦ by fin_cases i <;> [exact contDiff_neg; exact contDiff_id])
      (fun i x hx ↦ by
        fin_cases i
        · have hx0 : x ≤ 0 := by simpa [S] using hx
          simp [f, abs_of_nonpos hx0]
        · have hx0 : 0 ≤ x := by simpa [S] using hx
          simp [f, abs_of_nonneg hx0])
  rw [isConservativeGradient_iff_isConservativeJacobian]
  have himg : (fun x : ℝ ↦ innerSL ℝ ''
        (if x < 0 then ({-1} : Set ℝ) else if 0 < x then {1} else {-1, 1})) =
      fun x : ℝ ↦ {fderiv ℝ (f i) x | (i : Fin 2) (_ : x ∈ S i)} := by
    ext x L
    simp only [mem_image, mem_ofPred_eq, Fin.exists_fin_two]
    have hfd0 : fderiv ℝ (f 0) x = innerSL ℝ (-1 : ℝ) := by
      apply ContinuousLinearMap.ext
      intro v
      have hd : HasDerivAt (fun t : ℝ ↦ -t) (-1 : ℝ) x := (hasDerivAt_id x).neg
      simp [f, hd.hasFDerivAt.fderiv]
    have hfd1 : fderiv ℝ (f 1) x = innerSL ℝ (1 : ℝ) := by
      apply ContinuousLinearMap.ext
      intro v
      have hd : HasDerivAt (fun t : ℝ ↦ t) (1 : ℝ) x := hasDerivAt_id x
      simp [f, hd.hasFDerivAt.fderiv]
    have hS0 : (x ∈ S 0) ↔ x ≤ 0 := Iff.rfl
    have hS1 : (x ∈ S 1) ↔ 0 ≤ x := Iff.rfl
    simp only [hS0, hS1, hfd0, hfd1]
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · simp only [hneg, ↓reduceIte, mem_singleton_iff, exists_eq_left, hneg.le,
        not_le.2 hneg, exists_prop, true_and, false_and, or_false]
    · simp only [lt_irrefl, ↓reduceIte, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, le_refl, exists_prop, true_and]
    · simp only [not_lt.2 hpos.le, ↓reduceIte, hpos, mem_singleton_iff, exists_eq_left,
        not_le.2 hpos, hpos.le, exists_prop, false_and, true_and, false_or]
  rw [himg]
  exact hcov

/-- **Sharpness counterexample 1 (non-convex conservative gradient)**: for `φ(x) = |x|` on `ℝ` with
non-convex conservative gradient `J(x) = {-1}` (`x < 0`), `{-1, 1}` (`x = 0`), `{1}` (`x > 0`),
the alternating trajectory `x_k = (-1)^k (k + 1)^{-1}` satisfies all Bolte–Pauwels hypotheses and
converges to `0`, with `0 ∈ convexHull ℝ (J 0)` yet `0 ∉ J 0`. -/
theorem sharpness_nonconvex_conservative_gradient :
    ∃ (φ : ℝ → ℝ) (J : ℝ → Set ℝ) (x p α : ℕ → ℝ) (R : ℝ),
      LocallyLipschitz φ ∧
      IsConservativeGradient φ J ∧
      (∀ k, x (k + 1) = x k - α k * p k) ∧
      (∀ k, p k ∈ J (x k)) ∧
      (∀ k, 0 < α k) ∧
      ¬ Summable α ∧
      Summable (fun k ↦ α k ^ 2) ∧
      (∀ k, |x k| ≤ R) ∧
      Tendsto x atTop (𝓝 0) ∧
      (0 : ℝ) ∈ convexHull ℝ (J 0) ∧
      (0 : ℝ) ∉ J 0 := by
  let φ : ℝ → ℝ := fun x ↦ |x|
  let J : ℝ → Set ℝ := fun x ↦ if x < 0 then {-1} else if 0 < x then {1} else {-1, 1}
  let x : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / ((k : ℝ) + 1)
  let p : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k
  let α : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 2)⁻¹
  refine ⟨φ, J, x, p, α, 1,
    (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b).locallyLipschitz,
    isConservativeGradient_abs_real, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    dsimp only [x, p, α]
    rw [h2, pow_succ]
    field_simp [h1, (by positivity : (k : ℝ) + 2 ≠ 0)]
    ring
  · intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hpow : (-1 : ℝ) ^ (m + m) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hx_pos : 0 < x (m + m) := by dsimp [x]; rw [hpow]; positivity
      simp [J, p, hpow, not_lt.2 hx_pos.le, hx_pos]
    · have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      have hx_neg : x (2 * m + 1) < 0 := by
        dsimp [x]; rw [hpow]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
      simp [J, p, hpow, hx_neg]
  · intro k; dsimp only [α]; positivity
  · intro hsum
    have hge : ∀ k : ℕ, ((k : ℝ) + 1)⁻¹ ≤ α k := fun k ↦ le_add_of_nonneg_right (by positivity)
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hge hsum
    have h1' : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
      simpa [Nat.cast_add, Nat.cast_one] using h1
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 h1')
  · have hbase : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) := by
      have h0 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.2 one_lt_two
      simpa [Nat.cast_add, Nat.cast_one, inv_pow] using (summable_nat_add_iff 1).2 h0
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hbase.mul_left 4)
    have hle : ((k : ℝ) + 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith)
    have hsum_le : ((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 2)⁻¹ ≤ 2 * ((k : ℝ) + 1)⁻¹ := by linarith
    have hnn : 0 ≤ ((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 2)⁻¹ := by positivity
    dsimp only [α]
    calc
      (((k : ℝ) + 1)⁻¹ + ((k : ℝ) + 2)⁻¹) ^ 2 ≤ (2 * ((k : ℝ) + 1)⁻¹) ^ 2 :=
        pow_le_pow_left₀ hnn hsum_le 2
      _ = 4 * ((k : ℝ) + 1)⁻¹ ^ 2 := by ring
  · intro k
    dsimp only [x]
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    dsimp only [x]
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
      one_div]
  · have hJ0 : J 0 = {-1, 1} := by simp [J]
    rw [hJ0]
    have hcomb : (0 : ℝ) = (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) := by norm_num
    rw [hcomb]
    exact (convex_convexHull ℝ ({-1, 1} : Set ℝ))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by norm_num) (by norm_num) (by norm_num)
  · simp [J]

/-- **Sharpness counterexample 2 (unbounded iterates)**: for `φ(x) = x` on `ℝ` with `J(x) = {1}`
and `α_k = (k + 1)^{-1}`, `x_k = -∑_{j < k} (j + 1)^{-1} → -∞`, so `(x_k)` is unbounded, has no
cluster points, `φ(x_k) → -∞`, and `0 ∉ convexHull ℝ (J x)` everywhere. -/
theorem sharpness_unbounded_iterates :
    ∃ (φ : ℝ → ℝ) (J : ℝ → Set ℝ) (x p α : ℕ → ℝ),
      LocallyLipschitz φ ∧
      IsConservativeGradient φ J ∧
      (∀ k, x (k + 1) = x k - α k * p k) ∧
      (∀ k, p k ∈ J (x k)) ∧
      (∀ k, 0 < α k) ∧
      ¬ Summable α ∧
      Summable (fun k ↦ α k ^ 2) ∧
      (¬ ∃ R : ℝ, ∀ k, |x k| ≤ R) ∧
      (∀ xStar : ℝ, ¬ MapClusterPt xStar atTop x) ∧
      Tendsto (fun k ↦ φ (x k)) atTop atBot ∧
      (∀ z : ℝ, (0 : ℝ) ∉ convexHull ℝ (J z)) := by
  let φ : ℝ → ℝ := id
  let J : ℝ → Set ℝ := fun _ ↦ {1}
  let x : ℕ → ℝ := fun k ↦ -∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹
  let p : ℕ → ℝ := fun _ ↦ 1
  let α : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hx_bot : Tendsto x atTop atBot := by
    have hharm : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹) atTop atTop := by
      simpa [one_div] using Real.tendsto_sum_range_one_div_nat_succ_atTop
    exact tendsto_neg_atTop_atBot.comp hharm
  have hgrad_id : gradient id = fun _ : ℝ ↦ (1 : ℝ) := by
    funext z
    have hg : HasGradientAt id (1 : ℝ) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert (hasDerivAt_id z).hasFDerivAt using 1
      exact ContinuousLinearMap.ext fun v ↦ by simp
    exact hg.gradient
  refine ⟨φ, J, x, p, α, LipschitzWith.id.locallyLipschitz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hx_bot, ?_⟩
  · simpa [φ, J, hgrad_id] using isConservativeGradient_of_contDiff (contDiff_id : ContDiff ℝ 1 id)
  · intro k; dsimp only [x, p, α]; rw [Finset.sum_range_succ]; ring
  · intro k; simp [J, p]
  · intro k; dsimp only [α]; positivity
  · intro hsum
    have hsum' : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
      simpa [α, Nat.cast_add, Nat.cast_one] using hsum
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hsum')
  · have h0 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.2 one_lt_two
    simpa [α, Nat.cast_add, Nat.cast_one, inv_pow] using (summable_nat_add_iff 1).2 h0
  · rintro ⟨R, hR⟩
    have hev : ∀ᶠ k in atTop, x k < -R - 1 := hx_bot (Iio_mem_atBot (-R - 1))
    obtain ⟨k, hk⟩ := eventually_atTop.1 hev
    have hRk := abs_le.1 (hR k)
    linarith [hk k le_rfl]
  · intro xStar hclust
    have hfreq :=
      mapClusterPt_iff_frequently.1 hclust (Ioi (xStar - 1)) (Ioi_mem_nhds (by linarith))
    have hev := hx_bot (Iic_mem_atBot (xStar - 1))
    obtain ⟨k, hk1, hk2⟩ := (hfreq.and_eventually hev).exists
    exact (mem_Iic.1 hk2).not_gt (mem_Ioi.1 hk1)
  · intro z; simp [J]

private lemma isConservativeGradient_min_half :
    IsConservativeGradient (fun x : ℝ ↦ min x (x / 2))
      (fun x : ℝ ↦ if x < 0 then {1} else if 0 < x then {1 / 2} else {1 / 2, 1}) := by
  let S : Fin 2 → Set ℝ := ![Iic 0, Ici 0]
  let f : Fin 2 → ℝ → ℝ := ![fun x : ℝ ↦ x, fun x : ℝ ↦ x / 2]
  have hcov : IsConservativeJacobian (fun x : ℝ ↦ min x (x / 2))
      (fun x ↦ {fderiv ℝ (f i) x | (i : Fin 2) (_ : x ∈ S i)}) := by
    refine isConservativeJacobian_of_finite_closed_cover
      (LipschitzWith.id.min (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
        simp only [NNReal.coe_one, one_mul, Real.dist_eq]
        rw [← sub_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith [abs_nonneg (a - b)])).locallyLipschitz
      (fun i ↦ by fin_cases i <;> [exact isClosed_Iic; exact isClosed_Ici])
      (by
        ext x
        simp only [mem_iUnion, Fin.exists_fin_two, Fin.isValue, mem_univ, iff_true]
        exact le_total x 0)
      (fun i ↦ by fin_cases i <;> [exact contDiff_id; exact contDiff_id.div_const 2])
      (fun i x hx ↦ by
        fin_cases i
        · have hx0 : x ≤ 0 := by simpa [S] using hx
          simp [f, min_eq_left (by linarith : x ≤ x / 2)]
        · have hx0 : 0 ≤ x := by simpa [S] using hx
          simp [f, min_eq_right (by linarith : x / 2 ≤ x)])
  rw [isConservativeGradient_iff_isConservativeJacobian]
  have himg : (fun x : ℝ ↦ innerSL ℝ ''
        (if x < 0 then ({1} : Set ℝ) else if 0 < x then {1 / 2} else {1 / 2, 1})) =
      fun x : ℝ ↦ {fderiv ℝ (f i) x | (i : Fin 2) (_ : x ∈ S i)} := by
    ext x L
    simp only [mem_image, mem_ofPred_eq, Fin.exists_fin_two]
    have hfd0 : fderiv ℝ (f 0) x = innerSL ℝ (1 : ℝ) := by
      apply ContinuousLinearMap.ext
      intro v
      simp [f]
    have hfd1 : fderiv ℝ (f 1) x = innerSL ℝ (1 / 2 : ℝ) := by
      apply ContinuousLinearMap.ext
      intro v
      have hd : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x := by
        simpa using (hasDerivAt_id x).div_const 2
      simp [f, hd.hasFDerivAt.fderiv]
    have hS0 : (x ∈ S 0) ↔ x ≤ 0 := Iff.rfl
    have hS1 : (x ∈ S 1) ↔ 0 ≤ x := Iff.rfl
    simp only [hS0, hS1, hfd0, hfd1]
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · simp only [hneg, ↓reduceIte, mem_singleton_iff, exists_eq_left, hneg.le,
        not_le.2 hneg, exists_prop, true_and, false_and, or_false]
    · simp only [lt_irrefl, ↓reduceIte, mem_insert_iff, mem_singleton_iff, exists_eq_or_imp,
        exists_eq_left, le_refl, exists_prop, true_and]
      exact Or.comm
    · simp only [not_lt.2 hpos.le, ↓reduceIte, hpos, mem_singleton_iff, exists_eq_left,
        not_le.2 hpos, hpos.le, exists_prop, false_and, true_and, false_or]
  rw [himg]
  exact hcov

/-- **Sharpness counterexample 3 (signed step sizes)**: for `φ(x) = min(x, x / 2)` on `ℝ` with
conservative gradient `J(x) = {1}` (`x < 0`), `{1 / 2, 1}` (`x = 0`), `{1 / 2}` (`x > 0`),
oscillating signed step sizes `α_{2m} = -(m + 2)^{-1}`, `α_{2m+1} = 2 (m + 2)^{-1}` satisfy
`∑_{k < N} α_k → +∞` and `∑ α_k^2 < ∞`, with bounded iterates `x_k → 0`, yet
`0 ∉ convexHull ℝ (J z)` for every `z ∈ ℝ`. -/
theorem sharpness_signed_stepsizes :
    ∃ (φ : ℝ → ℝ) (J : ℝ → Set ℝ) (x p α : ℕ → ℝ) (R : ℝ),
      LocallyLipschitz φ ∧
      IsConservativeGradient φ J ∧
      (∀ k, x (k + 1) = x k - α k * p k) ∧
      (∀ k, p k ∈ J (x k)) ∧
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) atTop atTop ∧
      Summable (fun k ↦ α k ^ 2) ∧
      (∀ k, |x k| ≤ R) ∧
      Tendsto x atTop (𝓝 0) ∧
      (∀ z : ℝ, (0 : ℝ) ∉ convexHull ℝ (J z)) := by
  let φ : ℝ → ℝ := fun x ↦ min x (x / 2)
  let J : ℝ → Set ℝ := fun x ↦ if x < 0 then {1} else if 0 < x then {1 / 2} else {1 / 2, 1}
  let x : ℕ → ℝ := fun k ↦ if Even k then 0 else (((k / 2 : ℕ) : ℝ) + 2)⁻¹
  let α : ℕ → ℝ := fun k ↦
    if Even k then -((((k / 2 : ℕ) : ℝ) + 2)⁻¹) else 2 * (((k / 2 : ℕ) : ℝ) + 2)⁻¹
  let p : ℕ → ℝ := fun k ↦ if Even k then 1 else 1 / 2
  have hsum_even : ∀ M : ℕ, ∑ k ∈ Finset.range (2 * M), α k =
      ∑ m ∈ Finset.range M, ((m : ℝ) + 2)⁻¹ := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hev : Even (2 * M) := even_two_mul M
      have hodd : ¬ Even (2 * M + 1) := by simp
      have hdiv1 : (2 * M) / 2 = M := Nat.mul_div_right M two_pos
      have hdiv2 : (2 * M + 1) / 2 = M := by omega
      simp only [α, hev, hodd, ↓reduceIte, hdiv1, hdiv2]
      ring
  refine ⟨φ, J, x, p, α, 1 / 2,
    (LipschitzWith.id.min (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [← sub_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith [abs_nonneg (a - b)])).locallyLipschitz,
    isConservativeGradient_min_half, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hev : Even (m + m) := ⟨m, rfl⟩
      have hodd : ¬ Even (m + m + 1) := by
        rw [← two_mul]; simp
      have hdiv1 : (m + m) / 2 = m := by omega
      have hdiv2 : (m + m + 1) / 2 = m := by omega
      simp only [x, α, p, hev, hodd, ↓reduceIte, hdiv1, hdiv2]
      ring
    · have hodd : ¬ Even (2 * m + 1) := by simp
      have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by ring⟩
      have hdiv1 : (2 * m + 1) / 2 = m := by omega
      simp only [x, α, p, hodd, hev, ↓reduceIte, hdiv1]
      ring
  · intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hev : Even (m + m) := ⟨m, rfl⟩
      simp [x, p, J, hev]
    · have hodd : ¬ Even (2 * m + 1) := by simp
      have hpos : (0 : ℝ) < (((2 * m + 1) / 2 : ℕ) : ℝ) + 2 := by positivity
      simp [x, p, J, hodd, not_lt.2 (inv_pos.2 hpos).le, inv_pos.2 hpos]
  · have hharm : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, ((m : ℝ) + 2)⁻¹) atTop atTop := by
      have h1 : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1)⁻¹) atTop atTop := by
        have hcomp := Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun M ↦ ?_
        simp [one_div]
      have heq : (fun M : ℕ ↦ ∑ m ∈ Finset.range M, ((m : ℝ) + 2)⁻¹) =
          fun M : ℕ ↦ (∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1)⁻¹) - 1 := by
        ext M
        rw [Finset.sum_range_succ']
        have hshift : ∑ k ∈ Finset.range M, (((k + 1 : ℕ) : ℝ) + 1)⁻¹ =
            ∑ m ∈ Finset.range M, ((m : ℝ) + 2)⁻¹ :=
          Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
        rw [hshift]; norm_num
      rw [heq]
      exact tendsto_atTop_add_const_right atTop (-1) h1
    rw [tendsto_atTop] at hharm ⊢
    intro B
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hharm (B + 1))
    refine eventually_atTop.2 ⟨2 * M₀, fun N hN ↦ ?_⟩
    rcases Nat.even_or_odd N with ⟨M, rfl⟩ | ⟨M, rfl⟩
    · have hM : M₀ ≤ M := by omega
      rw [← two_mul, hsum_even M]
      linarith [hM₀ M hM]
    · have hM : M₀ ≤ M := by omega
      rw [Finset.sum_range_succ, hsum_even M]
      have hev : Even (2 * M) := even_two_mul M
      have hdiv : (2 * M) / 2 = M := Nat.mul_div_right M two_pos
      simp only [α, hev, ↓reduceIte, hdiv]
      have hinv_le : ((M : ℝ) + 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) M])
      linarith [hM₀ M hM]
  · have hbase : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) := by
      have h0 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.2 one_lt_two
      simpa [Nat.cast_add, Nat.cast_one, inv_pow] using (summable_nat_add_iff 1).2 h0
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hbase.mul_left 16)
    have hle_nat : k + 1 ≤ 2 * (k / 2 + 2) := by omega
    have hle_real : (k : ℝ) + 1 ≤ 2 * (((k / 2 : ℕ) : ℝ) + 2) := by exact_mod_cast hle_nat
    have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < ((k / 2 : ℕ) : ℝ) + 2 := by positivity
    have hinv : (((k / 2 : ℕ) : ℝ) + 2)⁻¹ ≤ 2 * ((k : ℝ) + 1)⁻¹ := by
      have hhalf : ((k : ℝ) + 1) / 2 ≤ ((k / 2 : ℕ) : ℝ) + 2 := by linarith
      have h1 : (((k / 2 : ℕ) : ℝ) + 2)⁻¹ ≤ (((k : ℝ) + 1) / 2)⁻¹ :=
        inv_anti₀ (by positivity) hhalf
      have h2 : (((k : ℝ) + 1) / 2)⁻¹ = 2 * ((k : ℝ) + 1)⁻¹ := by field_simp [hpos1.ne']
      linarith
    dsimp only [α]
    split_ifs with hev
    · rw [neg_sq]
      calc
        (((k / 2 : ℕ) : ℝ) + 2)⁻¹ ^ 2 ≤ (2 * ((k : ℝ) + 1)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hinv 2
        _ ≤ 16 * ((k : ℝ) + 1)⁻¹ ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) + 1)⁻¹]
    · calc
        (2 * (((k / 2 : ℕ) : ℝ) + 2)⁻¹) ^ 2 ≤ (2 * (2 * ((k : ℝ) + 1)⁻¹)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        _ = 16 * ((k : ℝ) + 1)⁻¹ ^ 2 := by ring
  · intro k
    dsimp only [x]
    split_ifs with hev
    · norm_num
    · rw [abs_of_pos (by positivity), one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (k / 2)])
  · refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ))
    have hle_nat : k + 1 ≤ 2 * (k / 2 + 2) := by omega
    have hle_real : (k : ℝ) + 1 ≤ 2 * (((k / 2 : ℕ) : ℝ) + 2) := by exact_mod_cast hle_nat
    have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    dsimp only [x]
    split_ifs with hev
    · rw [norm_zero]; positivity
    · rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hhalf : ((k : ℝ) + 1) / 2 ≤ ((k / 2 : ℕ) : ℝ) + 2 := by linarith
      have h1 : (((k / 2 : ℕ) : ℝ) + 2)⁻¹ ≤ (((k : ℝ) + 1) / 2)⁻¹ :=
        inv_anti₀ (by positivity) hhalf
      have h2 : (((k : ℝ) + 1) / 2)⁻¹ = 2 * ((k : ℝ) + 1)⁻¹ := by field_simp [hpos1.ne']
      exact h1.trans_eq h2
  · intro z hz
    have hsub : J z ⊆ Icc (1 / 2 : ℝ) 1 := by
      intro v hv
      dsimp only [J] at hv
      split_ifs at hv with h1 h2
      · rw [mem_singleton_iff.1 hv]; norm_num
      · rw [mem_singleton_iff.1 hv]; norm_num
      · rcases hv with rfl | rfl <;> norm_num
    have hmem := convexHull_min hsub (convex_Icc (1 / 2 : ℝ) 1) hz
    norm_num at hmem

end SharpnessCounterexamples

end Optimization
