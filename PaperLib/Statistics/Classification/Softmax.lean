module

public import PaperLib.Analysis.SpecialFunctions.Softmax
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weighted Softmax Functions and Exact Lipschitz Continuity

Finite-index weighted softmax probability maps on `ι → ℝ`, together with their bridge to the
canonical finite softmax `(Finset.univ : Finset ι).softmax`, positivity, simplex normalization,
additive shift invariance, argmax monotonicity, directional derivatives, and global Euclidean
and $\ell^1$ Lipschitz bounds:

1. **Weighted softmax (`ProbabilityTheory.weightedSoftmax`) and uniform bridge**: definitional
   unfolding (`weightedSoftmax_def`, `weightedSoftmax_apply`), bridge to canonical
   `Finset.softmax` under constant unit weights (`weightedSoftmax_one_eq_softmax`), positivity of
   the weighted exponential partition function (`sum_weighted_exp_pos`), nonnegativity, unit upper
   bound, simplex summation to `1`, strict positivity on positive-weight coordinates, translation
   invariance (`weightedSoftmax_add_const`), and order equivalence (`weightedSoftmax_le_iff`,
   `weightedSoftmax_lt_iff`, `univ_softmax_le_iff`).
2. **Directional derivative and exact Lipschitz bounds**: directional derivative along affine
   segments (`hasDerivAt_weightedSoftmax_line`), Lagrange Mean Value Theorem bounds in Euclidean
   norm (`abs_weightedSoftmax_sub_le_half_euclidean`, `abs_weightedSoftmax_sub_le_euclidean`,
   `lipschitzWith_weightedSoftmax_euclidean_half`, `lipschitzWith_weightedSoftmax_euclidean`) and
   $\ell^1$ norm (`abs_weightedSoftmax_sub_le_half_sum`, `abs_weightedSoftmax_sub_le_sum`), as well
   as continuity (`continuous_weightedSoftmax`) and Borel measurability
   (`measurable_weightedSoftmax`).
3. **Concrete two-class witnesses**: non-uniform weight evaluation on `Fin 2`
   (`weightedSoftmax_fin2_nonuniform`) and directional derivative sharpness
   (`hasDerivAt_weightedSoftmax_fin2_sharp`).

## Main declarations

- `ProbabilityTheory.weightedSoftmax`, `ProbabilityTheory.weightedSoftmax_def`,
  `ProbabilityTheory.weightedSoftmax_apply`, `ProbabilityTheory.weightedSoftmax_one_eq_softmax`.
- `ProbabilityTheory.sum_weighted_exp_pos`, `ProbabilityTheory.weightedSoftmax_nonneg`,
  `ProbabilityTheory.weightedSoftmax_le_one`, `ProbabilityTheory.weightedSoftmax_mem_Icc`,
  `ProbabilityTheory.sum_weightedSoftmax_eq_one`, `ProbabilityTheory.weightedSoftmax_pos`,
  `ProbabilityTheory.weightedSoftmax_add_const`, `ProbabilityTheory.weightedSoftmax_le_iff`,
  `ProbabilityTheory.weightedSoftmax_lt_iff`, `ProbabilityTheory.univ_softmax_le_iff`.
- `ProbabilityTheory.hasDerivAt_weightedSoftmax_line`,
  `ProbabilityTheory.abs_weightedSoftmax_sub_le_half_euclidean`,
  `ProbabilityTheory.abs_weightedSoftmax_sub_le_euclidean`,
  `ProbabilityTheory.lipschitzWith_weightedSoftmax_euclidean_half`,
  `ProbabilityTheory.lipschitzWith_weightedSoftmax_euclidean`,
  `ProbabilityTheory.abs_weightedSoftmax_sub_le_half_sum`,
  `ProbabilityTheory.abs_weightedSoftmax_sub_le_sum`,
  `ProbabilityTheory.continuous_weightedSoftmax_apply`,
  `ProbabilityTheory.continuous_weightedSoftmax`,
  `ProbabilityTheory.measurable_weightedSoftmax_apply`,
  `ProbabilityTheory.measurable_weightedSoftmax`.
- `ProbabilityTheory.weightedSoftmax_fin2_nonuniform`,
  `ProbabilityTheory.hasDerivAt_weightedSoftmax_fin2_sharp`.
-/

public section

open scoped BigOperators NNReal

namespace ProbabilityTheory

/-! ### Weighted softmax definition, uniform bridge, and algebraic properties -/

section Core

variable {ι : Type*} [Fintype ι]

/-- Weighted softmax probability distribution
$w_k \exp(x_k) / \sum_{j \in \iota} w_j \exp(x_j)$ on a finite index type `ι`. -/
@[expose] noncomputable def weightedSoftmax (w : ι → ℝ) (x : ι → ℝ) (k : ι) : ℝ :=
  w k * Real.exp (x k) / ∑ j : ι, w j * Real.exp (x j)

/-- Function-level definitional expansion of `weightedSoftmax`. -/
theorem weightedSoftmax_def (w : ι → ℝ) (x : ι → ℝ) :
    weightedSoftmax w x = fun k ↦ w k * Real.exp (x k) / ∑ j : ι, w j * Real.exp (x j) :=
  rfl

/-- Pointwise evaluation formula for `weightedSoftmax`. -/
@[simp, grind =]
theorem weightedSoftmax_apply (w : ι → ℝ) (x : ι → ℝ) (k : ι) :
    weightedSoftmax w x k = w k * Real.exp (x k) / ∑ j : ι, w j * Real.exp (x j) :=
  rfl

/-- Under constant unit weights `fun _ ↦ 1`, `weightedSoftmax` coincides pointwise with the
canonical finite softmax `(Finset.univ : Finset ι).softmax`. -/
theorem weightedSoftmax_one_eq_softmax (z : ι → ℝ) (i : ι) :
    weightedSoftmax (fun _ ↦ 1) z i = (Finset.univ : Finset ι).softmax z i := by
  simp [weightedSoftmax_apply, Finset.softmax_apply]

/-- Under nonnegative weights `w` with at least one strictly positive coordinate, the weighted
exponential partition function $\sum_j w_j \exp(x_j)$ is strictly positive. -/
theorem sum_weighted_exp_pos {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j)
    (x : ι → ℝ) :
    0 < ∑ j : ι, w j * Real.exp (x j) := by
  obtain ⟨j₀, hj₀⟩ := hw_pos
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw₀ j) (Real.exp_pos (x j)).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (Real.exp_pos (x j₀))⟩

/-- `weightedSoftmax` is nonnegative whenever all weights `w j` are nonnegative. -/
theorem weightedSoftmax_nonneg {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (x : ι → ℝ) (k : ι) :
    0 ≤ weightedSoftmax w x k :=
  div_nonneg (mul_nonneg (hw₀ k) (Real.exp_pos (x k)).le)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw₀ j) (Real.exp_pos (x j)).le)

/-- `weightedSoftmax` is bounded above by `1` whenever all weights `w j` are nonnegative. -/
theorem weightedSoftmax_le_one {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (x : ι → ℝ) (k : ι) :
    weightedSoftmax w x k ≤ 1 := by
  rw [weightedSoftmax_apply]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hw₀ j) (Real.exp_pos (x j)).le)
      (Finset.mem_univ k))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw₀ j) (Real.exp_pos (x j)).le)

/-- `weightedSoftmax` takes values in `[0, 1]` whenever all weights `w j` are nonnegative. -/
theorem weightedSoftmax_mem_Icc {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (x : ι → ℝ) (k : ι) :
    weightedSoftmax w x k ∈ Set.Icc 0 1 :=
  ⟨weightedSoftmax_nonneg hw₀ x k, weightedSoftmax_le_one hw₀ x k⟩

/-- Under nonnegative weights with at least one positive coordinate, `weightedSoftmax` sums to
`1` over `ι`. -/
theorem sum_weightedSoftmax_eq_one {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j)
    (x : ι → ℝ) :
    ∑ k : ι, weightedSoftmax w x k = 1 := by
  simp_rw [weightedSoftmax_apply, ← Finset.sum_div]
  exact div_self (sum_weighted_exp_pos hw₀ hw_pos x).ne'

/-- At any coordinate `k` with `0 < w k`, `weightedSoftmax w x k` is strictly positive. -/
theorem weightedSoftmax_pos {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) {k : ι} (hwk : 0 < w k)
    (x : ι → ℝ) :
    0 < weightedSoftmax w x k :=
  div_pos (mul_pos hwk (Real.exp_pos (x k))) (sum_weighted_exp_pos hw₀ ⟨k, hwk⟩ x)

/-- `weightedSoftmax` is invariant under adding a constant shift `c` to every logit. -/
theorem weightedSoftmax_add_const (w : ι → ℝ) (x : ι → ℝ) (c : ℝ) (k : ι) :
    weightedSoftmax w (fun j ↦ x j + c) k = weightedSoftmax w x k := by
  simp only [weightedSoftmax_apply, Real.exp_add, ← mul_assoc, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

/-- Order comparison between two coordinates of `weightedSoftmax w x` reduces to comparing
`w i * Real.exp (x i)` and `w k * Real.exp (x k)`. -/
theorem weightedSoftmax_le_iff {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j)
    (x : ι → ℝ) (i k : ι) :
    weightedSoftmax w x i ≤ weightedSoftmax w x k ↔
      w i * Real.exp (x i) ≤ w k * Real.exp (x k) := by
  simp_rw [weightedSoftmax_apply]
  exact div_le_div_iff_of_pos_right (sum_weighted_exp_pos hw₀ hw_pos x)

/-- Strict order comparison between two coordinates of `weightedSoftmax w x`. -/
theorem weightedSoftmax_lt_iff {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j)
    (x : ι → ℝ) (i k : ι) :
    weightedSoftmax w x i < weightedSoftmax w x k ↔
      w i * Real.exp (x i) < w k * Real.exp (x k) := by
  simp_rw [weightedSoftmax_apply]
  exact div_lt_div_iff_of_pos_right (sum_weighted_exp_pos hw₀ hw_pos x)

/-- On any finite index type, `(Finset.univ : Finset ι).softmax` preserves the coordinate order of
logits. -/
theorem univ_softmax_le_iff (x : ι → ℝ) (i k : ι) :
    (Finset.univ : Finset ι).softmax x i ≤ (Finset.univ : Finset ι).softmax x k ↔ x i ≤ x k := by
  rw [← weightedSoftmax_one_eq_softmax, ← weightedSoftmax_one_eq_softmax,
    weightedSoftmax_le_iff (fun _ ↦ zero_le_one) ⟨i, zero_lt_one⟩]
  simp [Real.exp_le_exp]

end Core

/-! ### Directional derivatives, Lipschitz continuity, continuity, and measurability -/

section Lipschitz

variable {ι : Type*} [Fintype ι]

/-- Directional derivative of `t ↦ weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k` at `t`:
with $\phi = \mathrm{weightedSoftmax}(w, y + t(x - y))$, the derivative equals
$\phi_k (1 - \phi_k)(x_k - y_k) - \sum_{j \neq k} \phi_k \phi_j (x_j - y_j)$. -/
theorem hasDerivAt_weightedSoftmax_line [DecidableEq ι] {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (x y : ι → ℝ) (k : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) k)
      (weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k *
          (1 - weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k) * (x k - y k) -
        ∑ j ∈ Finset.univ.erase k,
          weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k *
            weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) j * (x j - y j)) t := by
  let z : ℝ → ι → ℝ := fun s j ↦ y j + s * (x j - y j)
  let num : ℝ → ℝ := fun s ↦ w k * Real.exp (z s k)
  let den : ℝ → ℝ := fun s ↦ ∑ j : ι, w j * Real.exp (z s j)
  have hlin : ∀ j : ι, HasDerivAt (fun s : ℝ ↦ z s j) (x j - y j) t := fun j ↦ by
    simpa [z] using ((hasDerivAt_id t).mul_const (x j - y j)).const_add (y j)
  have hexp : ∀ j : ι, HasDerivAt (fun s : ℝ ↦ w j * Real.exp (z s j))
      (w j * Real.exp (z t j) * (x j - y j)) t := fun j ↦ by
    simpa [mul_assoc] using ((hlin j).exp).const_mul (w j)
  have hnum : HasDerivAt num (w k * Real.exp (z t k) * (x k - y k)) t := hexp k
  have hden : HasDerivAt den (∑ j : ι, w j * Real.exp (z t j) * (x j - y j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ hexp j
  have hden_pos : 0 < den t := sum_weighted_exp_pos hw₀ hw_pos (z t)
  have hdiv : HasDerivAt (fun s ↦ num s / den s)
      ((w k * Real.exp (z t k) * (x k - y k) * den t -
          num t * ∑ j : ι, w j * Real.exp (z t j) * (x j - y j)) / den t ^ 2) t :=
    hnum.div hden hden_pos.ne'
  have hval :
      (w k * Real.exp (z t k) * (x k - y k) * den t -
          num t * ∑ j : ι, w j * Real.exp (z t j) * (x j - y j)) / den t ^ 2 =
        weightedSoftmax w (z t) k * (1 - weightedSoftmax w (z t) k) * (x k - y k) -
          ∑ j ∈ Finset.univ.erase k,
            weightedSoftmax w (z t) k * weightedSoftmax w (z t) j * (x j - y j) := by
    have hsum_split :
        ∑ j : ι, weightedSoftmax w (z t) k * weightedSoftmax w (z t) j * (x j - y j) =
          weightedSoftmax w (z t) k * weightedSoftmax w (z t) k * (x k - y k) +
            ∑ j ∈ Finset.univ.erase k,
              weightedSoftmax w (z t) k * weightedSoftmax w (z t) j * (x j - y j) :=
      (Finset.add_sum_erase Finset.univ
        (fun j ↦ weightedSoftmax w (z t) k * weightedSoftmax w (z t) j * (x j - y j))
        (Finset.mem_univ k)).symm
    have hsum_num :
        ∑ j : ι, weightedSoftmax w (z t) k * weightedSoftmax w (z t) j * (x j - y j) =
          (num t * ∑ j : ι, w j * Real.exp (z t j) * (x j - y j)) / den t ^ 2 := by
      simp only [weightedSoftmax_apply]
      change ∑ j : ι, (num t / den t) * ((w j * Real.exp (z t j)) / den t) * (x j - y j) = _
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hdiag :
        weightedSoftmax w (z t) k * (1 - weightedSoftmax w (z t) k) * (x k - y k) =
          (num t * (x k - y k) * den t) / den t ^ 2 -
            weightedSoftmax w (z t) k * weightedSoftmax w (z t) k * (x k - y k) := by
      simp only [weightedSoftmax_apply]
      change (num t / den t) * (1 - num t / den t) * (x k - y k) =
        (num t * (x k - y k) * den t) / den t ^ 2 - (num t / den t) * (num t / den t) * (x k - y k)
      have hne : den t ≠ 0 := hden_pos.ne'
      field_simp [hne]
    rw [sub_div]
    change (num t * (x k - y k) * den t) / den t ^ 2 -
      (num t * ∑ j : ι, w j * Real.exp (z t j) * (x j - y j)) / den t ^ 2 = _
    linarith [hsum_split, hsum_num, hdiag]
  simpa only [weightedSoftmax_apply, z, num, den, hval] using hdiv

private lemma abs_weightedSoftmax_deriv_le_half_euclidean [DecidableEq ι] {w : ι → ℝ}
    (hw₀ : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j) (x y : ι → ℝ) (k : ι) (t : ℝ) :
    |weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k *
        (1 - weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k) * (x k - y k) -
      ∑ j ∈ Finset.univ.erase k,
        weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k *
          weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) j * (x j - y j)| ≤
      (1 / 2) * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
  set ϕ : ι → ℝ := weightedSoftmax w (fun j ↦ y j + t * (x j - y j))
  set δ : ι → ℝ := fun j ↦ x j - y j
  let c : ι → ℝ := fun j ↦ if j = k then ϕ k * (1 - ϕ k) else -(ϕ k * ϕ j)
  have hderiv_eq :
      ϕ k * (1 - ϕ k) * δ k - ∑ j ∈ Finset.univ.erase k, ϕ k * ϕ j * δ j =
        ∑ j : ι, c j * δ j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j * δ j) (Finset.mem_univ k)]
    have hck : c k * δ k = ϕ k * (1 - ϕ k) * δ k := by simp [c]
    rw [hck, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    dsimp only [c]
    split_ifs with h
    · exact absurd h hne
    · ring
  have hϕ_nonneg : ∀ j, 0 ≤ ϕ j := fun j ↦ weightedSoftmax_nonneg hw₀ _ j
  have hϕ_le_one : ϕ k ≤ 1 := weightedSoftmax_le_one hw₀ _ k
  have hϕ_sum : ∑ j : ι, ϕ j = 1 := sum_weightedSoftmax_eq_one hw₀ hw_pos _
  have herase_sum : ∑ j ∈ Finset.univ.erase k, ϕ j = 1 - ϕ k := by
    have := Finset.add_sum_erase Finset.univ ϕ (Finset.mem_univ k)
    linarith
  have hsum_sq_le : ∑ j ∈ Finset.univ.erase k, ϕ j ^ 2 ≤ (1 - ϕ k) ^ 2 := by
    rw [← herase_sum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hϕ_nonneg j
  have hc_sq : ∑ j : ι, c j ^ 2 ≤ 1 / 4 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j ^ 2) (Finset.mem_univ k)]
    have hdiag : c k ^ 2 = (ϕ k * (1 - ϕ k)) ^ 2 := by simp [c]
    have hoff : ∑ j ∈ Finset.univ.erase k, c j ^ 2 =
        ϕ k ^ 2 * ∑ j ∈ Finset.univ.erase k, ϕ j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      dsimp only [c]
      split_ifs with h
      · exact absurd h hne
      · ring
    rw [hdiag, hoff]
    have hquad : ϕ k * (1 - ϕ k) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (ϕ k - 1 / 2)]
    have hquad_nn : 0 ≤ ϕ k * (1 - ϕ k) := mul_nonneg (hϕ_nonneg k) (sub_nonneg.mpr hϕ_le_one)
    have hquad_sq : (ϕ k * (1 - ϕ k)) ^ 2 ≤ 1 / 16 := by nlinarith
    have h1 : ϕ k ^ 2 * ∑ j ∈ Finset.univ.erase k, ϕ j ^ 2 ≤ ϕ k ^ 2 * (1 - ϕ k) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_sq_le (sq_nonneg _)
    nlinarith
  have hnorm_sq : ∑ j : ι, δ j ^ 2 = ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [δ, Real.norm_eq_abs, sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) c δ
  have hsq_le : (∑ j : ι, c j * δ j) ^ 2 ≤ ((1 / 2) * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖) ^ 2 := by
    calc (∑ j : ι, c j * δ j) ^ 2
        ≤ (∑ j : ι, c j ^ 2) * (∑ j : ι, δ j ^ 2) := hcs
      _ ≤ (1 / 4) * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ ^ 2 := by
          rw [hnorm_sq]
          exact mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _)
      _ = ((1 / 2) * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖) ^ 2 := by ring
  rw [hderiv_eq]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))

private lemma abs_weightedSoftmax_deriv_le_half_sum [DecidableEq ι] {w : ι → ℝ}
    (hw₀ : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j) (x y : ι → ℝ) (k : ι) (t : ℝ) :
    |weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k *
        (1 - weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k) * (x k - y k) -
      ∑ j ∈ Finset.univ.erase k,
        weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) k *
          weightedSoftmax w (fun j ↦ y j + t * (x j - y j)) j * (x j - y j)| ≤
      (1 / 2) * ∑ j : ι, |x j - y j| := by
  set ϕ : ι → ℝ := weightedSoftmax w (fun j ↦ y j + t * (x j - y j))
  set δ : ι → ℝ := fun j ↦ x j - y j
  let c : ι → ℝ := fun j ↦ if j = k then ϕ k * (1 - ϕ k) else -(ϕ k * ϕ j)
  have hderiv_eq :
      ϕ k * (1 - ϕ k) * δ k - ∑ j ∈ Finset.univ.erase k, ϕ k * ϕ j * δ j =
        ∑ j : ι, c j * δ j := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ c j * δ j) (Finset.mem_univ k)]
    have hck : c k * δ k = ϕ k * (1 - ϕ k) * δ k := by simp [c]
    rw [hck, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ k := (Finset.mem_erase.mp hj).1
    dsimp only [c]
    split_ifs with h
    · exact absurd h hne
    · ring
  have hϕ_nonneg : ∀ j, 0 ≤ ϕ j := fun j ↦ weightedSoftmax_nonneg hw₀ _ j
  have hϕ_le_one : ∀ j, ϕ j ≤ 1 := fun j ↦ weightedSoftmax_le_one hw₀ _ j
  have hc_abs : ∀ j, |c j| ≤ 1 / 2 := fun j ↦ by
    dsimp only [c]
    split_ifs with hjk
    · subst hjk
      have hnn : 0 ≤ ϕ j * (1 - ϕ j) := mul_nonneg (hϕ_nonneg j) (sub_nonneg.mpr (hϕ_le_one j))
      rw [abs_of_nonneg hnn]
      nlinarith [sq_nonneg (ϕ j - 1 / 2)]
    · rw [abs_neg]
      have hnn : 0 ≤ ϕ k * ϕ j := mul_nonneg (hϕ_nonneg k) (hϕ_nonneg j)
      rw [abs_of_nonneg hnn]
      have hsum_le : ϕ k + ϕ j ≤ 1 := by
        have hsub : ({k, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hϕ_nonneg m
        rw [Finset.sum_pair (Ne.symm hjk), sum_weightedSoftmax_eq_one hw₀ hw_pos _] at hle
        exact hle
      have hprod : ϕ k * ϕ j ≤ ϕ k * (1 - ϕ k) :=
        mul_le_mul_of_nonneg_left (by linarith) (hϕ_nonneg k)
      nlinarith [sq_nonneg (ϕ k - 1 / 2)]
  rw [hderiv_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc_abs j) (abs_nonneg _)

/-- Exact `(1 / 2)`-Lipschitz continuity of `weightedSoftmax w · k` with respect to the
Euclidean ($\ell^2$) norm on `ι → ℝ`. -/
theorem abs_weightedSoftmax_sub_le_half_euclidean {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (x y : ι → ℝ) (k : ι) :
    |weightedSoftmax w x k - weightedSoftmax w y k| ≤
      (1 / 2) * ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
  classical
  let g : ℝ → ℝ := fun s ↦ weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) k
  let g' : ℝ → ℝ := fun s ↦
    weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) k *
        (1 - weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) k) * (x k - y k) -
      ∑ j ∈ Finset.univ.erase k,
        weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) k *
          weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) j * (x j - y j)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s :=
    fun s _ ↦ hasDerivAt_weightedSoftmax_line hw₀ hw_pos x y k s
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨t, ht_mem, ht⟩ := exists_deriv_eq_slope g zero_lt_one hcont
    (fun s hs ↦ (hderiv s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
  have hg1 : g 1 = weightedSoftmax w x k := by
    simp only [g]; congr 1; ext j; ring
  have hg0 : g 0 = weightedSoftmax w y k := by
    simp only [g]; congr 1; ext j; ring
  have hderiv_t : deriv g t = g' t :=
    (hderiv t ⟨ht_mem.1.le, ht_mem.2.le⟩).deriv
  have hslope : g' t = weightedSoftmax w x k - weightedSoftmax w y k := by
    rw [← hderiv_t, ht, hg1, hg0, sub_zero, div_one]
  rw [← hslope]
  exact abs_weightedSoftmax_deriv_le_half_euclidean hw₀ hw_pos x y k t

/-- `1`-Lipschitz continuity of `weightedSoftmax w · k` with respect to the Euclidean norm on
`ι → ℝ`. -/
theorem abs_weightedSoftmax_sub_le_euclidean {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (x y : ι → ℝ) (k : ι) :
    |weightedSoftmax w x k - weightedSoftmax w y k| ≤
      ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := by
  refine (abs_weightedSoftmax_sub_le_half_euclidean hw₀ hw_pos x y k).trans ?_
  have hnn : 0 ≤ ‖WithLp.toLp 2 x - WithLp.toLp 2 y‖ := norm_nonneg _
  linarith

/-- Each coordinate `x ↦ weightedSoftmax w x.ofLp k` on `EuclideanSpace ℝ ι` is
`(1 / 2)`-Lipschitz (`2⁻¹ : ℝ≥0`). -/
theorem lipschitzWith_weightedSoftmax_euclidean_half {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (k : ι) :
    LipschitzWith (2⁻¹ : ℝ≥0) (fun x : EuclideanSpace ℝ ι ↦ weightedSoftmax w x.ofLp k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  simpa [one_div] using abs_weightedSoftmax_sub_le_half_euclidean hw₀ hw_pos x.ofLp y.ofLp k

/-- Each coordinate `x ↦ weightedSoftmax w x.ofLp k` on `EuclideanSpace ℝ ι` is `1`-Lipschitz. -/
theorem lipschitzWith_weightedSoftmax_euclidean {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (k : ι) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ ι ↦ weightedSoftmax w x.ofLp k) := by
  refine (lipschitzWith_weightedSoftmax_euclidean_half hw₀ hw_pos k).weaken ?_
  norm_num

/-- `(1 / 2)`-Lipschitz continuity of `weightedSoftmax w · k` with respect to the $\ell^1$ sum
norm $\sum_j |x_j - y_j|$. -/
theorem abs_weightedSoftmax_sub_le_half_sum {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (x y : ι → ℝ) (k : ι) :
    |weightedSoftmax w x k - weightedSoftmax w y k| ≤ (1 / 2) * ∑ j : ι, |x j - y j| := by
  classical
  let g : ℝ → ℝ := fun s ↦ weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) k
  let g' : ℝ → ℝ := fun s ↦
    weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) k *
        (1 - weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) k) * (x k - y k) -
      ∑ j ∈ Finset.univ.erase k,
        weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) k *
          weightedSoftmax w (fun j ↦ y j + s * (x j - y j)) j * (x j - y j)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' s) s :=
    fun s _ ↦ hasDerivAt_weightedSoftmax_line hw₀ hw_pos x y k s
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  obtain ⟨t, ht_mem, ht⟩ := exists_deriv_eq_slope g zero_lt_one hcont
    (fun s hs ↦ (hderiv s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
  have hg1 : g 1 = weightedSoftmax w x k := by
    simp only [g]; congr 1; ext j; ring
  have hg0 : g 0 = weightedSoftmax w y k := by
    simp only [g]; congr 1; ext j; ring
  have hderiv_t : deriv g t = g' t :=
    (hderiv t ⟨ht_mem.1.le, ht_mem.2.le⟩).deriv
  have hslope : g' t = weightedSoftmax w x k - weightedSoftmax w y k := by
    rw [← hderiv_t, ht, hg1, hg0, sub_zero, div_one]
  rw [← hslope]
  exact abs_weightedSoftmax_deriv_le_half_sum hw₀ hw_pos x y k t

/-- `1`-Lipschitz continuity of `weightedSoftmax w · k` with respect to the $\ell^1$ sum norm
$\sum_j |x_j - y_j|$. -/
theorem abs_weightedSoftmax_sub_le_sum {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (x y : ι → ℝ) (k : ι) :
    |weightedSoftmax w x k - weightedSoftmax w y k| ≤ ∑ j : ι, |x j - y j| := by
  refine (abs_weightedSoftmax_sub_le_half_sum hw₀ hw_pos x y k).trans ?_
  have hnn : 0 ≤ ∑ j : ι, |x j - y j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  linarith

/-- Continuity of `x ↦ weightedSoftmax w x k` on `ι → ℝ`. -/
theorem continuous_weightedSoftmax_apply {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j)
    (hw_pos : ∃ j, 0 < w j) (k : ι) :
    Continuous (fun x : ι → ℝ ↦ weightedSoftmax w x k) := by
  simp_rw [weightedSoftmax_apply]
  refine Continuous.div ?_ ?_ fun x ↦ (sum_weighted_exp_pos hw₀ hw_pos x).ne'
  · fun_prop
  · fun_prop

/-- Continuity of `weightedSoftmax w : (ι → ℝ) → (ι → ℝ)` in the product topology. -/
theorem continuous_weightedSoftmax {w : ι → ℝ} (hw₀ : ∀ j, 0 ≤ w j) (hw_pos : ∃ j, 0 < w j) :
    Continuous (weightedSoftmax w) :=
  continuous_pi_iff.mpr fun k ↦ continuous_weightedSoftmax_apply hw₀ hw_pos k

/-- Borel measurability of `x ↦ weightedSoftmax w x k` on `ι → ℝ`. -/
theorem measurable_weightedSoftmax_apply (w : ι → ℝ) (k : ι) :
    Measurable (fun x : ι → ℝ ↦ weightedSoftmax w x k) := by
  simp_rw [weightedSoftmax_apply]
  refine Measurable.div ?_ ?_
  · exact measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_pi_apply k))
  · exact Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_pi_apply j))

/-- Borel measurability of `weightedSoftmax w : (ι → ℝ) → (ι → ℝ)` for any weight vector `w`. -/
theorem measurable_weightedSoftmax (w : ι → ℝ) :
    Measurable (weightedSoftmax w) :=
  measurable_pi_iff.mpr fun k ↦ measurable_weightedSoftmax_apply w k

end Lipschitz

/-! ### Concrete two-class witnesses and sharpness -/

section Witnesses

/-- Non-uniform weights `![1, 3]` with zero logits yield
`weightedSoftmax (![1, 3]) (![0, 0]) 0 = 1 / 4`. -/
theorem weightedSoftmax_fin2_nonuniform :
    weightedSoftmax (![1, 3] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ) 0 = 1 / 4 := by
  rw [weightedSoftmax_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
  norm_num

/-- Along the symmetric direction `x = ![1, -1]` from `y = ![0, 0]`, the directional derivative
of `weightedSoftmax (fun _ ↦ 1) · 0` at `t = 0` equals `1 / 2`, attaining
`(1 / 4) * ∑ j, |x j - y j|`. -/
theorem hasDerivAt_weightedSoftmax_fin2_sharp :
    HasDerivAt (fun s : ℝ ↦ weightedSoftmax (fun _ : Fin 2 ↦ (1 : ℝ))
      (fun j : Fin 2 ↦ (![0, 0] : Fin 2 → ℝ) j +
        s * ((![1, -1] : Fin 2 → ℝ) j - (![0, 0] : Fin 2 → ℝ) j)) 0) (1 / 2) 0 := by
  have hd := hasDerivAt_weightedSoftmax_line (w := fun _ : Fin 2 ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) ⟨0, zero_lt_one⟩ (![1, -1] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ) 0 0
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hzero : (fun j : Fin 2 ↦ (![0, 0] : Fin 2 → ℝ) j +
      (0 : ℝ) * ((![1, -1] : Fin 2 → ℝ) j - (![0, 0] : Fin 2 → ℝ) j)) = ![0, 0] := by
    ext j; fin_cases j <;> simp
  have hval0 : weightedSoftmax (fun _ : Fin 2 ↦ (1 : ℝ)) (![0, 0] : Fin 2 → ℝ) 0 = 1 / 2 := by
    rw [weightedSoftmax_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
    norm_num
  have hval1 : weightedSoftmax (fun _ : Fin 2 ↦ (1 : ℝ)) (![0, 0] : Fin 2 → ℝ) 1 = 1 / 2 := by
    rw [weightedSoftmax_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
    norm_num
  rw [herase, Finset.sum_singleton, hzero, hval0, hval1] at hd
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  have hd_val : (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - 0) - 1 / 2 * (1 / 2) * (-1 - 0) = 1 / 2 := by
    norm_num
  rw [hd_val] at hd
  exact hd

end Witnesses

end ProbabilityTheory
