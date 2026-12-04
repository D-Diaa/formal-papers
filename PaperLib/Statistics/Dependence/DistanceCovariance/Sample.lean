module

public import PaperLib.Statistics.Dependence.DistanceCorrelation
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reindexing Invariance and $V$-Statistic Expansion of Sample Distance Covariance

Building on the canonical doubly centered pairwise distance matrix
`ProbabilityTheory.doubleCenter (ProbabilityTheory.distMatrix x)` and squared sample distance
covariance `ProbabilityTheory.empiricalDistCovSq` from
`PaperLib.Statistics.Dependence.DistanceCorrelation`, this module establishes:

- Reindexing (permutation) invariance under equivalences of finite index sets
  (`ProbabilityTheory.doubleCenter_distMatrix_comp_equiv`,
  `ProbabilityTheory.empiricalDistCovSq_comp_equiv`).
- The fourth-order $V$-statistic expansion `S₁ + S₂ - 2 S₃` on arbitrary pseudo-metric spaces
  (`ProbabilityTheory.empiricalDistCovSq_eq_vStat`).
- The explicit closed form `dist x₀ x₁ * dist y₀ y₁ / 4` for two-point samples
  (`ProbabilityTheory.empiricalDistCovSq_fin_two`).

## Main declarations

- `ProbabilityTheory.doubleCenter_comp_equiv`,
  `ProbabilityTheory.doubleCenter_distMatrix_comp_equiv`: equivariance of double centering under
  index equivalences.
- `ProbabilityTheory.empiricalDistCovSq_comp_equiv`: invariance of `empiricalDistCovSq` under
  reindexing equivalences.
- `ProbabilityTheory.empiricalDistCovSq_eq_vStat`: algebraic $V$-statistic expansion
  `S₁ + S₂ - 2 S₃`.
- `ProbabilityTheory.empiricalDistCovSq_fin_two`: closed form for two-point samples.
-/

public section

noncomputable section

namespace ProbabilityTheory

variable {𝒳 𝒴 κ κ' : Type*} [PseudoMetricSpace 𝒳] [PseudoMetricSpace 𝒴]
  [Fintype κ] [Fintype κ']

/-- Reindexing a square matrix along a finite-type equivalence commutes with `doubleCenter`. -/
theorem doubleCenter_comp_equiv (e : κ' ≃ κ) (M : Matrix κ κ ℝ) (j k : κ') :
    doubleCenter (Matrix.of fun a b ↦ M (e a) (e b)) j k = doubleCenter M (e j) (e k) := by
  simp only [doubleCenter_apply, Matrix.of_apply, Fintype.card_congr e]
  have hrow : ∑ l : κ', M (e j) (e l) = ∑ l : κ, M (e j) l :=
    e.sum_comp fun l ↦ M (e j) l
  have hcol : ∑ i : κ', M (e i) (e k) = ∑ i : κ, M i (e k) :=
    e.sum_comp fun i ↦ M i (e k)
  have hgrand : ∑ i : κ', ∑ l : κ', M (e i) (e l) = ∑ i : κ, ∑ l : κ, M i l := by
    calc
      ∑ i : κ', ∑ l : κ', M (e i) (e l) = ∑ i : κ', ∑ l : κ, M (e i) l :=
        Finset.sum_congr rfl fun i _ ↦ e.sum_comp fun l ↦ M (e i) l
      _ = ∑ i : κ, ∑ l : κ, M i l := e.sum_comp fun i ↦ ∑ l : κ, M i l
  rw [hrow, hcol, hgrand]

/-- Reindexing a finite sample along an equivalence commutes with double centering of its
pairwise distance matrix. -/
theorem doubleCenter_distMatrix_comp_equiv (e : κ' ≃ κ) (x : κ → 𝒳) (j k : κ') :
    doubleCenter (distMatrix (x ∘ e)) j k = doubleCenter (distMatrix x) (e j) (e k) := by
  have hmat : distMatrix (x ∘ e) = Matrix.of fun a b ↦ distMatrix x (e a) (e b) := by
    ext a b; simp
  rw [hmat, doubleCenter_comp_equiv]

/-- Permutation (reindexing) invariance of squared sample distance covariance
`empiricalDistCovSq`. -/
@[simp, grind =]
theorem empiricalDistCovSq_comp_equiv (e : κ' ≃ κ) (x : κ → 𝒳) (y : κ → 𝒴) :
    empiricalDistCovSq (x ∘ e) (y ∘ e) = empiricalDistCovSq x y := by
  simp only [empiricalDistCovSq_def, doubleCenter_distMatrix_comp_equiv, Fintype.card_congr e]
  congr 1
  calc
    ∑ j, ∑ k, doubleCenter (distMatrix x) (e j) (e k) *
        doubleCenter (distMatrix y) (e j) (e k)
        = ∑ j, ∑ k, doubleCenter (distMatrix x) (e j) k *
            doubleCenter (distMatrix y) (e j) k :=
          Finset.sum_congr rfl fun j _ ↦
            e.sum_comp fun k ↦
              doubleCenter (distMatrix x) (e j) k * doubleCenter (distMatrix y) (e j) k
    _ = ∑ j, ∑ k, doubleCenter (distMatrix x) j k * doubleCenter (distMatrix y) j k :=
          e.sum_comp fun j ↦
            ∑ k, doubleCenter (distMatrix x) j k * doubleCenter (distMatrix y) j k

/-- Algebraic V-statistic expansion of squared sample distance covariance:
$\mathcal{V}_n^2(x, y) = S_1(x, y) + S_2(x, y) - 2 S_3(x, y)$ where
$S_1 = |\kappa|^{-2} \sum_{j, k} d(x_j, x_k) d(y_j, y_k)$,
$S_2 = \bar{a}_{\cdot\cdot} \bar{b}_{\cdot\cdot}$, and
$S_3 = |\kappa|^{-3} \sum_{j, k, l} d(x_j, x_k) d(y_j, y_l)$. -/
theorem empiricalDistCovSq_eq_vStat (x : κ → 𝒳) (y : κ → 𝒴) :
    empiricalDistCovSq x y =
      ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, dist (x j) (x k) * dist (y j) (y k) +
        (((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, dist (x j) (x k)) *
          (((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ j, ∑ k, dist (y j) (y k)) -
        2 * (((Fintype.card κ : ℝ) ^ 3)⁻¹ *
          ∑ j, ∑ k, ∑ l, dist (x j) (x k) * dist (y j) (y l)) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [empiricalDistCovSq_def]
  · have hn : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let a : κ → κ → ℝ := fun j k ↦ dist (x j) (x k)
    let b : κ → κ → ℝ := fun j k ↦ dist (y j) (y k)
    let rA : κ → ℝ := fun j ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ l, a j l
    let cA : κ → ℝ := fun k ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i, a i k
    let gA : ℝ := ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ i, ∑ l, a i l
    let rB : κ → ℝ := fun j ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ l, b j l
    let cB : κ → ℝ := fun k ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i, b i k
    let gB : ℝ := ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ i, ∑ l, b i l
    have hA : ∀ j k, doubleCenter (distMatrix x) j k = a j k - rA j - cA k + gA := fun j k ↦ by
      simp [doubleCenter_apply, distMatrix_apply, a, rA, cA, gA]
    have hB : ∀ j k, doubleCenter (distMatrix y) j k = b j k - rB j - cB k + gB := fun j k ↦ by
      simp [doubleCenter_apply, distMatrix_apply, b, rB, cB, gB]
    have hkill : ∑ j, ∑ k, doubleCenter (distMatrix x) j k * doubleCenter (distMatrix y) j k =
        ∑ j, ∑ k, doubleCenter (distMatrix x) j k * b j k := by
      have hterm : ∀ j k, doubleCenter (distMatrix x) j k * doubleCenter (distMatrix y) j k =
          doubleCenter (distMatrix x) j k * b j k -
          doubleCenter (distMatrix x) j k * rB j -
          doubleCenter (distMatrix x) j k * cB k +
          doubleCenter (distMatrix x) j k * gB := by
        intro j k; rw [hB j k]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ j, ∑ k, doubleCenter (distMatrix x) j k * rB j = 0 := by
        simp_rw [← Finset.sum_mul, sum_doubleCenter_row, zero_mul, Finset.sum_const_zero]
      have h2 : ∑ j, ∑ k, doubleCenter (distMatrix x) j k * cB k = 0 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, sum_doubleCenter_col, zero_mul, Finset.sum_const_zero]
      have h3 : ∑ j, ∑ k, doubleCenter (distMatrix x) j k * gB = 0 := by
        simp_rw [← Finset.sum_mul, sum_doubleCenter_row, Finset.sum_const_zero, zero_mul]
      linarith
    have hrow : ∑ j, ∑ k, rA j * b j k =
        (Fintype.card κ : ℝ)⁻¹ * ∑ j, ∑ k, ∑ l, a j k * b j l := by
      simp_rw [rA, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    have hcol : ∑ j, ∑ k, cA k * b j k =
        (Fintype.card κ : ℝ)⁻¹ * ∑ j, ∑ k, ∑ l, a j k * b j l := by
      calc
        ∑ j, ∑ k, cA k * b j k
            = ∑ k, ∑ j, rA k * b k j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              have hcr : cA k = rA k := by
                simp only [cA, rA, a, dist_comm]
              have hbs : b j k = b k j := dist_comm (y j) (y k)
              rw [hcr, hbs]
        _ = (Fintype.card κ : ℝ)⁻¹ * ∑ j, ∑ k, ∑ l, a j k * b j l := hrow
    rw [empiricalDistCovSq_def, hkill]
    have hexp : ∀ j k, doubleCenter (distMatrix x) j k * b j k =
        a j k * b j k - rA j * b j k - cA k * b j k + gA * b j k := by
      intro j k; rw [hA]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hrow, hcol]
    have h4 : ∑ j, ∑ k, gA * b j k = gA * ∑ j, ∑ k, b j k := by
      simp_rw [← Finset.mul_sum]
    rw [h4]
    dsimp only [a, b, gA]
    field_simp
    ring

/-- Explicit closed form for squared sample distance covariance of a two-point sample:
`empiricalDistCovSq ![x₀, x₁] ![y₀, y₁] = dist x₀ x₁ * dist y₀ y₁ / 4`. -/
theorem empiricalDistCovSq_fin_two (x₀ x₁ : 𝒳) (y₀ y₁ : 𝒴) :
    empiricalDistCovSq ![x₀, x₁] ![y₀, y₁] = dist x₀ x₁ * dist y₀ y₁ / 4 := by
  rw [empiricalDistCovSq_eq_vStat]
  simp only [Fin.sum_univ_two, Fintype.card_fin, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, dist_self, dist_comm x₁ x₀, dist_comm y₁ y₀]
  norm_num
  ring

end ProbabilityTheory
