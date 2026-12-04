module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Anisotropic Dilations and Homogeneous Pseudo-Norms

This module develops coordinatewise anisotropic dilations `Manifold.weightedDilation` on
`Fin n → ℝ`, weighted homogeneity `Manifold.IsWeightedHomogeneous`, the homogeneous pseudo-norm
`Manifold.weightedPseudoNorm`, closed homogeneous cubes `Manifold.weightedCube`, weighted
multi-index degree `Manifold.weightedDegree`, and coordinate monomials `Manifold.coordMonomial`,
establishing their multiplicative action, continuity, compactness, neighborhood bases at `0`, and
global monomial domination bounds.

## Main declarations

- `Manifold.weightedDilation`, `Manifold.IsWeightedHomogeneous`:
  anisotropic dilation `x ↦ (r ^ w i * x i)_i` and `δ^w`-homogeneity of degree `d`.
- `Manifold.weightedPseudoNorm`, `Manifold.weightedCube`:
  the `w`-homogeneous pseudo-norm `∑ i, |x i| ^ (w i)⁻¹` and closed homogeneous cubes, together
  with dilation homogeneity, point separation, continuity, compactness, and `𝓝 0` neighborhood
  membership.
- `Manifold.weightedDegree`, `Manifold.coordMonomial`:
  weighted multi-index degree `∑ i, α i * w i`, coordinate monomials `∏ i, x i ^ α i`, weighted
  homogeneity, and pointwise domination by powers of `Manifold.weightedPseudoNorm`.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Manifold

section WeightedDilation

variable {n : ℕ}

/-- The `w`-anisotropic dilation `x ↦ (r ^ w i * x i)_i` on `Fin n → ℝ`. -/
def weightedDilation (w : Fin n → ℕ) (r : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ r ^ w i * x i

theorem weightedDilation_def (w : Fin n → ℕ) (r : ℝ) (x : Fin n → ℝ) :
    weightedDilation w r x = fun i ↦ r ^ w i * x i := rfl

@[simp]
theorem weightedDilation_apply (w : Fin n → ℕ) (r : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    weightedDilation w r x i = r ^ w i * x i := rfl

/-- Unit anisotropic dilation acts as the identity on `Fin n → ℝ`. -/
@[simp]
theorem weightedDilation_one (w : Fin n → ℕ) (x : Fin n → ℝ) :
    weightedDilation w 1 x = x := by ext i; simp [weightedDilation]

/-- Multiplicativity of anisotropic dilations in the scale parameter. -/
theorem weightedDilation_mul (w : Fin n → ℕ) (r s : ℝ) (x : Fin n → ℝ) :
    weightedDilation w (r * s) x = weightedDilation w r (weightedDilation w s x) := by
  ext i; simp [weightedDilation, mul_pow, mul_assoc]

@[simp]
theorem weightedDilation_zero_point (w : Fin n → ℕ) (r : ℝ) :
    weightedDilation w r 0 = 0 := by ext i; simp [weightedDilation]

/-- Continuity of `r ↦ weightedDilation w r x` for fixed `x : Fin n → ℝ`. -/
theorem continuous_weightedDilation_left (w : Fin n → ℕ) (x : Fin n → ℝ) :
    Continuous (fun r ↦ weightedDilation w r x) :=
  continuous_pi fun i ↦ (continuous_pow (w i)).mul continuous_const

/-- For positive coordinate weights `1 ≤ w i`, `weightedDilation w r x → 0` as `r → 0`. -/
theorem tendsto_weightedDilation_zero {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (x : Fin n → ℝ) :
    Tendsto (fun r ↦ weightedDilation w r x) (𝓝 0) (𝓝 0) := by
  have h0 : weightedDilation w 0 x = 0 := by
    ext i; have hwi : w i ≠ 0 := by have := hw i; omega
    simp [weightedDilation, zero_pow hwi]
  simpa only [h0] using
    ((continuous_weightedDilation_left w x).continuousAt (x := (0 : ℝ))).tendsto

/-- A function `f : (Fin n → ℝ) → ℝ` is `δ^w`-homogeneous of degree `d` if
`f (weightedDilation w r x) = r ^ d * f x` for all `x` and all `r > 0`. -/
def IsWeightedHomogeneous (w : Fin n → ℕ) (d : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x (r : ℝ), 0 < r → f (weightedDilation w r x) = r ^ d * f x

theorem isWeightedHomogeneous_def (w : Fin n → ℕ) (d : ℕ) (f : (Fin n → ℝ) → ℝ) :
    IsWeightedHomogeneous w d f ↔
      ∀ x (r : ℝ), 0 < r → f (weightedDilation w r x) = r ^ d * f x := Iff.rfl

/-- The constant zero function is weighted homogeneous of every degree `d`. -/
theorem isWeightedHomogeneous_zero (w : Fin n → ℕ) (d : ℕ) :
    IsWeightedHomogeneous w d (fun _ ↦ 0) := fun _ _ _ ↦ by simp

/-- Scalar multiples preserve `IsWeightedHomogeneous w d`. -/
theorem IsWeightedHomogeneous.smul {w : Fin n → ℕ} {d : ℕ} {f : (Fin n → ℝ) → ℝ}
    (c : ℝ) (hf : IsWeightedHomogeneous w d f) :
    IsWeightedHomogeneous w d (fun x ↦ c * f x) := fun x r hr ↦ by
  dsimp only; rw [hf x r hr]; ring

/-- Finite sums preserve `IsWeightedHomogeneous w d`. -/
theorem isWeightedHomogeneous_sum {ι : Type*} (s : Finset ι) (w : Fin n → ℕ) (d : ℕ)
    (f : ι → (Fin n → ℝ) → ℝ) (hf : ∀ i ∈ s, IsWeightedHomogeneous w d (f i)) :
    IsWeightedHomogeneous w d (fun x ↦ ∑ i ∈ s, f i x) := fun x r hr ↦ by
  dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ hf i hi x r hr

/-- The `w`-homogeneous pseudo-norm `∑ i, |x i| ^ (w i)⁻¹` on `Fin n → ℝ`. -/
noncomputable def weightedPseudoNorm (w : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, |x i| ^ ((w i : ℝ)⁻¹)

theorem weightedPseudoNorm_def (w : Fin n → ℕ) (x : Fin n → ℝ) :
    weightedPseudoNorm w x = ∑ i, |x i| ^ ((w i : ℝ)⁻¹) := rfl

/-- Nonnegativity of the `w`-homogeneous pseudo-norm. -/
theorem weightedPseudoNorm_nonneg (w : Fin n → ℕ) (x : Fin n → ℝ) :
    0 ≤ weightedPseudoNorm w x :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) _

/-- Symmetry of `weightedPseudoNorm` under negation. -/
@[simp]
theorem weightedPseudoNorm_neg (w : Fin n → ℕ) (x : Fin n → ℝ) :
    weightedPseudoNorm w (-x) = weightedPseudoNorm w x := by simp [weightedPseudoNorm]

@[simp]
theorem weightedPseudoNorm_zero {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) :
    weightedPseudoNorm w 0 = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by
    have hwi : w i ≠ 0 := by have := hw i; omega
    simp [Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hwi))]

/-- Positive `1`-homogeneity of `weightedPseudoNorm` under `weightedDilation`. -/
theorem weightedPseudoNorm_dilation {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    weightedPseudoNorm w (weightedDilation w r x) = r * weightedPseudoNorm w x := by
  rw [weightedPseudoNorm, weightedPseudoNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwi : (w i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hw i; omega)
  rw [weightedDilation_apply, abs_mul, abs_pow, abs_of_pos hr,
    Real.mul_rpow (pow_nonneg hr.le _) (abs_nonneg _), ← Real.rpow_natCast r (w i),
    ← Real.rpow_mul hr.le, mul_inv_cancel₀ hwi, Real.rpow_one]

/-- Point separation for `weightedPseudoNorm` when `1 ≤ w i` for all `i`. -/
theorem weightedPseudoNorm_eq_zero_iff {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (x : Fin n → ℝ) :
    weightedPseudoNorm w x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedPseudoNorm_zero hw⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Real.rpow_nonneg (abs_nonneg (x i)) _).mp h
  ext i
  have hwi : (w i : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by have := hw i; omega))
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg (x i)) hwi).mp (hterm i (Finset.mem_univ i)))

/-- Continuity of `weightedPseudoNorm w` on `Fin n → ℝ`. -/
theorem continuous_weightedPseudoNorm (w : Fin n → ℕ) :
    Continuous (weightedPseudoNorm w) := by
  unfold weightedPseudoNorm; classical
  have ht : ∀ i : Fin n, Continuous (fun x : Fin n → ℝ ↦ |x i| ^ ((w i : ℝ)⁻¹)) := fun i ↦
    (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦
      Or.inr (inv_nonneg.mpr (Nat.cast_nonneg _))
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (ht a).add ih

/-- Coordinatewise bound `|x i| ≤ weightedPseudoNorm w x ^ w i` for `1 ≤ w i`. -/
theorem abs_le_weightedPseudoNorm_pow {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ weightedPseudoNorm w x ^ w i := by
  have hle : |x i| ^ ((w i : ℝ)⁻¹) ≤ weightedPseudoNorm w x := by
    rw [weightedPseudoNorm]
    exact Finset.single_le_sum (f := fun j ↦ |x j| ^ ((w j : ℝ)⁻¹))
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) _) (Finset.mem_univ i)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg (x i)) _) hle (w i)
  have hwi : (w i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hw i; omega)
  rwa [← Real.rpow_natCast (|x i| ^ ((w i : ℝ)⁻¹)) (w i), ← Real.rpow_mul (abs_nonneg _),
    inv_mul_cancel₀ hwi, Real.rpow_one] at hpow

/-- The closed `w`-homogeneous cube `{x | weightedPseudoNorm w x ≤ ρ}` of radius `ρ`. -/
def weightedCube (w : Fin n → ℕ) (ρ : ℝ) : Set (Fin n → ℝ) :=
  {x | weightedPseudoNorm w x ≤ ρ}

theorem weightedCube_def (w : Fin n → ℕ) (ρ : ℝ) :
    weightedCube w ρ = {x | weightedPseudoNorm w x ≤ ρ} := rfl

@[simp]
theorem mem_weightedCube_iff (w : Fin n → ℕ) (ρ : ℝ) (x : Fin n → ℝ) :
    x ∈ weightedCube w ρ ↔ weightedPseudoNorm w x ≤ ρ := Iff.rfl

/-- Monotonicity of `weightedCube w ρ` in the radius `ρ`. -/
theorem weightedCube_mono {w : Fin n → ℕ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    weightedCube w ρ₁ ⊆ weightedCube w ρ₂ := fun _ hx ↦ le_trans hx hρ

/-- Compactness of closed `w`-homogeneous cubes when `1 ≤ w i` for all `i`. -/
theorem isCompact_weightedCube {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (ρ : ℝ) :
    IsCompact (weightedCube w ρ) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_weightedPseudoNorm w) continuous_const) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  by_cases hρ : ρ < 0
  · exact ⟨0, fun x hx ↦ absurd ((mem_weightedCube_iff w ρ x).mp hx)
      (not_le.mpr (lt_of_lt_of_le hρ (weightedPseudoNorm_nonneg w x)))⟩
  · push Not at hρ
    refine ⟨max 1 ρ ^ Finset.univ.sup w, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left 1 ρ)) _)]
    intro i; rw [Real.norm_eq_abs]
    calc |x i| ≤ weightedPseudoNorm w x ^ w i := abs_le_weightedPseudoNorm_pow hw x i
      _ ≤ ρ ^ w i := pow_le_pow_left₀ (weightedPseudoNorm_nonneg w x) hx (w i)
      _ ≤ max 1 ρ ^ w i := pow_le_pow_left₀ hρ (le_max_right 1 ρ) (w i)
      _ ≤ max 1 ρ ^ Finset.univ.sup w :=
          pow_le_pow_right₀ (le_max_left 1 ρ) (Finset.le_sup (Finset.mem_univ i))

/-- Every positive-radius closed `w`-homogeneous cube is a neighborhood of `0`. -/
theorem weightedCube_mem_nhds_zero {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) {ρ : ℝ} (hρ : 0 < ρ) :
    weightedCube w ρ ∈ 𝓝 (0 : Fin n → ℝ) :=
  (continuous_weightedPseudoNorm w).continuousAt.preimage_mem_nhds
    (by rw [weightedPseudoNorm_zero hw]; exact Iic_mem_nhds hρ)

/-- Every neighborhood of `0` in `Fin n → ℝ` contains a positive-radius `weightedCube`. -/
theorem exists_weightedCube_subset {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    {s : Set (Fin n → ℝ)} (hs : s ∈ 𝓝 (0 : Fin n → ℝ)) :
    ∃ ρ > 0, weightedCube w ρ ⊆ s := by
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hε, hball⟩
  refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hρ0 : 0 ≤ min (ε / 2) 1 := (lt_min (half_pos hε) one_pos).le
  have hnorm : ‖x‖ ≤ min (ε / 2) 1 := by
    rw [pi_norm_le_iff_of_nonneg hρ0]
    intro i; rw [Real.norm_eq_abs]
    calc |x i| ≤ weightedPseudoNorm w x ^ w i := abs_le_weightedPseudoNorm_pow hw x i
      _ ≤ min (ε / 2) 1 ^ w i := pow_le_pow_left₀ (weightedPseudoNorm_nonneg w x) hx (w i)
      _ ≤ min (ε / 2) 1 ^ 1 := pow_le_pow_of_le_one hρ0 (min_le_right _ _) (hw i)
      _ = min (ε / 2) 1 := pow_one _
  exact lt_of_le_of_lt hnorm (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))

/-- The `w`-weighted degree `∑ i, α i * w i` of a multi-index `α : Fin n → ℕ`. -/
def weightedDegree (w : Fin n → ℕ) (α : Fin n → ℕ) : ℕ :=
  ∑ i, α i * w i

theorem weightedDegree_def (w : Fin n → ℕ) (α : Fin n → ℕ) :
    weightedDegree w α = ∑ i, α i * w i := rfl

@[simp]
theorem weightedDegree_zero (w : Fin n → ℕ) : weightedDegree w 0 = 0 := by simp [weightedDegree]

/-- Additivity of `weightedDegree w` with respect to multi-index addition. -/
theorem weightedDegree_add (w : Fin n → ℕ) (α β : Fin n → ℕ) :
    weightedDegree w (α + β) = weightedDegree w α + weightedDegree w β := by
  simp [weightedDegree, add_mul, Finset.sum_add_distrib]

@[simp]
theorem weightedDegree_single (w : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    weightedDegree w (Pi.single i k) = k * w i := by
  classical
  simp [weightedDegree, Pi.single_apply]

/-- For positive coordinate weights `1 ≤ w i`, the unweighted multi-index order is at most
`weightedDegree w α`. -/
theorem sum_le_weightedDegree {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (α : Fin n → ℕ) :
    ∑ i, α i ≤ weightedDegree w α :=
  Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right (α i) (hw i)

/-- For positive coordinate weights `1 ≤ w i`, `weightedDegree w α = 0` iff `α = 0`. -/
theorem weightedDegree_eq_zero_iff {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i) (α : Fin n → ℕ) :
    weightedDegree w α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ weightedDegree_zero w⟩
  ext i
  exact (Nat.mul_eq_zero.mp ((Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i))).resolve_right
    (by have := hw i; omega)

/-- The coordinate monomial `∏ i, x i ^ α i` associated to a multi-index `α : Fin n → ℕ`. -/
def coordMonomial (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, x i ^ α i

theorem coordMonomial_def (α : Fin n → ℕ) (x : Fin n → ℝ) :
    coordMonomial α x = ∏ i, x i ^ α i := rfl

@[simp]
theorem coordMonomial_zero (x : Fin n → ℝ) : coordMonomial 0 x = 1 := by simp [coordMonomial]

/-- Multiplicativity of coordinate monomials under multi-index addition. -/
theorem coordMonomial_add (α β : Fin n → ℕ) (x : Fin n → ℝ) :
    coordMonomial (α + β) x = coordMonomial α x * coordMonomial β x := by
  simp [coordMonomial, pow_add, Finset.prod_mul_distrib]

/-- Every coordinate monomial `coordMonomial α` is `δ^w`-homogeneous of degree
`weightedDegree w α`. -/
theorem isWeightedHomogeneous_coordMonomial (w : Fin n → ℕ) (α : Fin n → ℕ) :
    IsWeightedHomogeneous w (weightedDegree w α) (coordMonomial α) := fun x r _ ↦ by
  simp only [coordMonomial, weightedDilation_apply, weightedDegree, mul_pow,
    Finset.prod_mul_distrib, ← pow_mul, ← Finset.prod_pow_eq_pow_sum]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]

/-- Global pointwise bound `|coordMonomial α x| ≤ weightedPseudoNorm w x ^ weightedDegree w α`. -/
theorem abs_coordMonomial_le_weightedPseudoNorm_pow {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (α : Fin n → ℕ) (x : Fin n → ℝ) :
    |coordMonomial α x| ≤ weightedPseudoNorm w x ^ weightedDegree w α := by
  rw [coordMonomial, Finset.abs_prod, weightedDegree, ← Finset.prod_pow_eq_pow_sum]
  have ht : ∀ i : Fin n, |x i ^ α i| ≤ weightedPseudoNorm w x ^ (α i * w i) := fun i ↦ by
    rw [abs_pow, pow_mul']
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_weightedPseudoNorm_pow hw x i) (α i)
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (ht a) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (pow_nonneg (weightedPseudoNorm_nonneg w x) _)

/-- Pointwise bound for a finite linear combination of coordinate monomials of weighted degree
`d`. -/
theorem abs_sum_coordMonomial_le {w : Fin n → ℕ} (hw : ∀ i, 1 ≤ w i)
    (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℝ) (d : ℕ)
    (hd : ∀ α ∈ s, weightedDegree w α = d) (x : Fin n → ℝ) :
    |∑ α ∈ s, c α * coordMonomial α x| ≤ (∑ α ∈ s, |c α|) * weightedPseudoNorm w x ^ d := by
  rw [Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun α hα ↦ ?_)
  rw [abs_mul, ← hd α hα]
  exact mul_le_mul_of_nonneg_left
    (abs_coordMonomial_le_weightedPseudoNorm_pow hw α x) (abs_nonneg _)

/-- Real-analyticity of coordinate monomials at every point of `Fin n → ℝ`. -/
theorem analyticAt_coordMonomial (α : Fin n → ℕ) (x : Fin n → ℝ) :
    AnalyticAt ℝ (coordMonomial α) x :=
  Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt x).pow (α i)

end WeightedDilation

end Manifold
