module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.LocalExtr
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.QuadricSeparation.Defs

import Mathlib.Analysis.Convex.PathConnected

/-!
# Unconstrained Local-to-Global Quadratic Optimality and Moore–Penrose Pseudoinverse Minima

For finite-dimensional real inhomogeneous quadratic forms
`Matrix.inhomogQuad A a a₀ x = x ⬝ᵥ A *ᵥ x + 2 * (a ⬝ᵥ x) + a₀`, this module establishes the
stationary-point Taylor expansion, unconstrained local-to-global optimality, Moore–Penrose
pseudoinverse (`Matrix.pinv`) minimum and minimizer-set characterizations, nullspace affine
parametrization of zero-minimum level sets, and global nonnegativity, strict positivity, and
zero-locus emptiness criteria:

1. **Stationary-point quadratic expansion and local-to-global optimality**:
   at any stationary point `A *ᵥ x₀ + a = 0` of a symmetric matrix `A`, `inhomogQuad A a a₀`
   evaluates to `a ⬝ᵥ x₀ + a₀` and expands globally as
   `inhomogQuad A a a₀ x₀ + (x - x₀) ⬝ᵥ A *ᵥ (x - x₀)`. Every unconstrained local minimizer `x₀`
   forces `A.PosSemidef` (hence global convexity on `Set.univ`), `A *ᵥ x₀ + a = 0`, and global
   optimality of `x₀`; consequently, under `Matrix.HasTwoSideSlater`, no zero of
   `inhomogQuad A a a₀` can be a local minimizer.
2. **Moore–Penrose pseudoinverse minima and nullspace affine parametrization**:
   range-identity `A *ᵥ (A.pinv *ᵥ a) = a` whenever `a ∈ Set.range A.mulVec`, closed-form infimum
   `sInf (Set.range (inhomogQuad A a a₀)) = a₀ - a ⬝ᵥ A.pinv *ᵥ a` when `A.PosSemidef` and
   `a ∈ Set.range A.mulVec`, identification of the global minimizer set with the affine kernel
   coset `{x | A *ᵥ x + a = 0} = {x | ∃ u, A *ᵥ u = 0 ∧ x = -(A.pinv *ᵥ a) + u}`, universal
   existence of finite nullspace basis matrices (`Matrix.exists_isNullspaceMatrix`), and range
   parametrization of `{x | inhomogQuad A a a₀ x = 0}` when the minimum value vanishes.
3. **Global nonnegativity, strict positivity, and empty zero-level sets**:
   exact characterizations of `∀ x, 0 ≤ inhomogQuad A a a₀ x`, `∀ x, 0 < inhomogQuad A a a₀ x`,
   `{x | inhomogQuad A a a₀ x = 0} = ∅`, and `¬ HasTwoSideSlater` via `A.PosSemidef`,
   `a ∈ Set.range A.mulVec`, and the Schur-complement scalar `a₀ - a ⬝ᵥ A.pinv *ᵥ a`.
4. **Concrete `Fin 2` witnesses**:
   explicit singular positive-semidefinite `2 × 2` witnesses `A = Matrix.diagonal ![1, 0]`
   exhibiting both an attained minimum along a one-dimensional affine line of minimizers and
   unboundedness below when `a ∉ Set.range A.mulVec`.

## Main declarations

- `Matrix.inhomogQuad_eq_add_dotProduct_of_mulVec_add_eq_zero`,
  `Matrix.posSemidef_and_mulVec_add_eq_zero_of_isLocalMin_inhomogQuad`,
  `Matrix.convexOn_univ_inhomogQuad_of_posSemidef`,
  `Matrix.not_isLocalMin_inhomogQuad_zero_of_hasTwoSideSlater`: stationary-point expansion,
  local-to-global optimality, global convexity, and two-side Slater local-minimum exclusion.
- `Matrix.mulVec_pinv_mulVec_of_mem_range`, `Matrix.mulVec_neg_pinv_add_eq_zero`,
  `Matrix.inhomogQuad_neg_pinv_mulVec`, `Matrix.sub_dotProduct_pinv_le_inhomogQuad`,
  `Matrix.bddBelow_range_inhomogQuad_of_posSemidef`, `Matrix.sInf_range_inhomogQuad_eq`,
  `Matrix.inhomogQuad_eq_sub_dotProduct_pinv_iff`,
  `Matrix.argmin_inhomogQuad_eq_setOf_mulVec_add_eq_zero`,
  `Matrix.setOf_mulVec_add_eq_zero_eq_neg_pinv_add_ker`,
  `Matrix.setOf_inhomogQuad_eq_zero_eq_setOf_mulVec_add_eq_zero`,
  `Matrix.exists_isNullspaceMatrix`, `Matrix.setOf_inhomogQuad_eq_zero_eq_range_nullspace`:
  Moore–Penrose pseudoinverse calculus, global minimum value, minimizer set, and nullspace
  parametrization.
- `Matrix.forall_nonneg_inhomogQuad_iff`, `Matrix.forall_pos_inhomogQuad_iff`,
  `Matrix.continuous_inhomogQuad`,
  `Matrix.setOf_inhomogQuad_eq_zero_eq_empty_iff_forall_pos_or_neg`,
  `Matrix.setOf_inhomogQuad_eq_zero_eq_empty_iff`, `Matrix.not_hasTwoSideSlater_iff`,
  `Matrix.not_hasTwoSideSlater_inhomogQuad_iff`: global sign and zero-locus characterizations.
- `Matrix.exists_singular_posSemidef_inhomogQuad_min_fin_two`,
  `Matrix.exists_singular_posSemidef_not_bddBelow_fin_two`: concrete `Fin 2` witnesses for singular
  positive-semidefinite quadratics.
-/

public section

open Set
open scoped Matrix Topology

namespace Matrix

/-! ### Stationary-Point Expansion and Unconstrained Local-to-Global Optimality -/

section LocalToGlobal

variable {n : Type*} [Fintype n]

private lemma dotProduct_mulVec_comm_of_isSymm {A : Matrix n n ℝ} (hA : A.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]

/-- At a stationary point `A *ᵥ x₀ + a = 0` of a symmetric matrix `A`, `Matrix.inhomogQuad A a a₀`
has value `a ⬝ᵥ x₀ + a₀` at `x₀` and expands globally as
`inhomogQuad A a a₀ x = inhomogQuad A a a₀ x₀ + (x - x₀) ⬝ᵥ A *ᵥ (x - x₀)`. -/
theorem inhomogQuad_eq_add_dotProduct_of_mulVec_add_eq_zero {A : Matrix n n ℝ} (hA : A.IsSymm)
    {a : n → ℝ} {a₀ : ℝ} {x₀ : n → ℝ} (hx₀ : A *ᵥ x₀ + a = 0) :
    inhomogQuad A a a₀ x₀ = a ⬝ᵥ x₀ + a₀ ∧
      ∀ x : n → ℝ, inhomogQuad A a a₀ x = inhomogQuad A a a₀ x₀ + (x - x₀) ⬝ᵥ A *ᵥ (x - x₀) := by
  have hAx₀ : A *ᵥ x₀ = -a := eq_neg_of_add_eq_zero_left hx₀
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [inhomogQuad_apply, hAx₀, dotProduct_neg, dotProduct_comm x₀ a]
    ring
  · have hray := inhomogQuad_add_smul hA a a₀ x₀ (x - x₀) 1
    rw [one_smul, add_sub_cancel, hAx₀, dotProduct_neg, dotProduct_comm (x - x₀) a] at hray
    linarith

private lemma quad_coeff_nonneg_and_lin_eq_zero_of_local_nonneg {α β ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, |t| < ε → 0 ≤ β * t ^ 2 + 2 * α * t) : 0 ≤ β ∧ α = 0 := by
  have hs₀ : 0 < ε / 2 := half_pos hε
  have hs₀_lt : |ε / 2| < ε := by rw [abs_of_pos hs₀]; linarith
  have hs₀_neg_lt : |-(ε / 2)| < ε := by rw [abs_neg]; exact hs₀_lt
  have hpos₀ := h (ε / 2) hs₀_lt
  have hneg₀ := h (-(ε / 2)) hs₀_neg_lt
  have hsq : 0 < (ε / 2) ^ 2 := sq_pos_of_pos hs₀
  have hβ : 0 ≤ β := by nlinarith
  refine ⟨hβ, ?_⟩
  have hβ1 : 0 < β + 1 := by linarith
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · let s : ℝ := min (ε / 2) ((-α) / (β + 1))
    have hs_pos : 0 < s := lt_min hs₀ (div_pos (neg_pos.mpr hα_neg) hβ1)
    have hs_lt : |s| < ε := by
      rw [abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := h s hs_lt
    have h2 : 0 ≤ β * s + 2 * α := by nlinarith
    have hs_le : s ≤ (-α) / (β + 1) := min_le_right _ _
    have h3 : (β + 1) * s ≤ -α := by
      have hmul := mul_le_mul_of_nonneg_left hs_le hβ1.le
      rwa [mul_div_cancel₀ (-α) hβ1.ne'] at hmul
    nlinarith
  · rfl
  · let s : ℝ := min (ε / 2) (α / (β + 1))
    have hs_pos : 0 < s := lt_min hs₀ (div_pos hα_pos hβ1)
    have hs_lt : |-s| < ε := by
      rw [abs_neg, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h1 := h (-s) hs_lt
    have h2 : 0 ≤ β * s - 2 * α := by nlinarith
    have hs_le : s ≤ α / (β + 1) := min_le_right _ _
    have h3 : (β + 1) * s ≤ α := by
      have hmul := mul_le_mul_of_nonneg_left hs_le hβ1.le
      rwa [mul_div_cancel₀ α hβ1.ne'] at hmul
    nlinarith

/-- **Unconstrained local-to-global optimality for inhomogeneous quadratics**: if `A` is symmetric
and `x₀` is a local minimizer of `Matrix.inhomogQuad A a a₀` on `n → ℝ`, then `A` is positive
semidefinite, `A *ᵥ x₀ + a = 0`, `x₀` is a global minimizer of `inhomogQuad A a a₀`, and
`inhomogQuad A a a₀ x₀ = a ⬝ᵥ x₀ + a₀`. -/
theorem posSemidef_and_mulVec_add_eq_zero_of_isLocalMin_inhomogQuad {A : Matrix n n ℝ}
    (hA : A.IsSymm) {a : n → ℝ} {a₀ : ℝ} {x₀ : n → ℝ}
    (hmin : IsLocalMin (inhomogQuad A a a₀) x₀) :
    A.PosSemidef ∧ A *ᵥ x₀ + a = 0 ∧
      (∀ x : n → ℝ, inhomogQuad A a a₀ x₀ ≤ inhomogQuad A a a₀ x) ∧
      inhomogQuad A a a₀ x₀ = a ⬝ᵥ x₀ + a₀ := by
  have hdir : ∀ d : n → ℝ, 0 ≤ d ⬝ᵥ A *ᵥ d ∧ d ⬝ᵥ (A *ᵥ x₀ + a) = 0 := fun d ↦ by
    have hcont : Continuous (fun t : ℝ ↦ x₀ + t • d) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun t : ℝ ↦ x₀ + t • d) (𝓝 0) (𝓝 x₀) := by
      simpa only [zero_smul, add_zero] using hcont.tendsto 0
    have hnhds : ∀ᶠ t : ℝ in 𝓝 0,
        inhomogQuad A a a₀ x₀ ≤ inhomogQuad A a a₀ (x₀ + t • d) :=
      htend.eventually hmin
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    refine quad_coeff_nonneg_and_lin_eq_zero_of_local_nonneg hε fun t ht ↦ ?_
    have ht_dist : dist t 0 < ε := by simpa only [Real.dist_eq, sub_zero] using ht
    have hle := hball ht_dist
    rw [inhomogQuad_add_smul hA a a₀ x₀ d t] at hle
    rw [dotProduct_add, dotProduct_comm d a]
    linarith
  have hPSD : A.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    exact ⟨isHermitian_iff_isSymm.mpr hA, fun d ↦ by simpa only [star_trivial] using (hdir d).1⟩
  have hstat : A *ᵥ x₀ + a = 0 :=
    dotProduct_self_eq_zero.mp (hdir (A *ᵥ x₀ + a)).2
  obtain ⟨hval, htaylor⟩ := inhomogQuad_eq_add_dotProduct_of_mulVec_add_eq_zero hA hstat
  refine ⟨hPSD, hstat, fun x ↦ ?_, hval⟩
  rw [htaylor x]
  have hnn : 0 ≤ (x - x₀) ⬝ᵥ A *ᵥ (x - x₀) := by
    simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg (x - x₀)
  linarith

/-- If `A` is positive semidefinite, then `Matrix.inhomogQuad A a a₀` is convex on `Set.univ`. -/
theorem convexOn_univ_inhomogQuad_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {a : n → ℝ} {a₀ : ℝ} :
    ConvexOn ℝ Set.univ (inhomogQuad A a a₀) := by
  have hSymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hu_eq : u = 1 - v := eq_sub_of_add_eq huv
  have hdiff :
      (u • inhomogQuad A a a₀ x + v • inhomogQuad A a a₀ y) -
        inhomogQuad A a a₀ (u • x + v • y) =
      u * v * ((x - y) ⬝ᵥ A *ᵥ (x - y)) := by
    simp only [inhomogQuad_apply, smul_eq_mul, mulVec_add, mulVec_smul, mulVec_sub,
      dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_sub,
      sub_dotProduct]
    rw [dotProduct_mulVec_comm_of_isSymm hSymm y x, hu_eq]
    ring
  have hquad : 0 ≤ (x - y) ⬝ᵥ A *ᵥ (x - y) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x - y)
  have hprod : 0 ≤ u * v * ((x - y) ⬝ᵥ A *ᵥ (x - y)) :=
    mul_nonneg (mul_nonneg hu hv) hquad
  linarith

/-- If `A` is symmetric and `Matrix.inhomogQuad A a a₀` satisfies `Matrix.HasTwoSideSlater`, then
no zero `x₀` of `inhomogQuad A a a₀` is an unconstrained local minimizer. -/
theorem not_isLocalMin_inhomogQuad_zero_of_hasTwoSideSlater {A : Matrix n n ℝ} (hA : A.IsSymm)
    {a : n → ℝ} {a₀ : ℝ} (hSlater : HasTwoSideSlater (inhomogQuad A a a₀))
    {x₀ : n → ℝ} (hx₀ : inhomogQuad A a a₀ x₀ = 0) :
    ¬ IsLocalMin (inhomogQuad A a a₀) x₀ := by
  intro hmin
  obtain ⟨_, _, hglob, _⟩ := posSemidef_and_mulVec_add_eq_zero_of_isLocalMin_inhomogQuad hA hmin
  obtain ⟨y, hy⟩ := hSlater.exists_lt_zero
  have hle := hglob y
  rw [hx₀] at hle
  exact not_le_of_gt hy hle

end LocalToGlobal

/-! ### Moore–Penrose Pseudoinverse Minima and Nullspace Affine Parametrization -/

section PinvMinima

private lemma pinv_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (-A).pinv = -A.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, mul_pinv_mul_self, pinv_mul_self_mul_pinv,
    isHermitian_mul_pinv, isHermitian_pinv_mul, and_self]

/-- If `a` lies in the column space `Set.range A.mulVec`, then `A *ᵥ (A.pinv *ᵥ a) = a`. -/
theorem mulVec_pinv_mulVec_of_mem_range {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {a : m → ℝ} (ha : a ∈ Set.range A.mulVec) :
    A *ᵥ (A.pinv *ᵥ a) = a :=
  (isMoorePenroseInverse_pinv A).isInnerInverse.exists_mulVec_eq_iff.mp ha

/-- If `a ∈ Set.range A.mulVec`, then `-(A.pinv *ᵥ a)` solves `A *ᵥ x + a = 0`. -/
theorem mulVec_neg_pinv_add_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {a : m → ℝ} (ha : a ∈ Set.range A.mulVec) :
    A *ᵥ (-(A.pinv *ᵥ a)) + a = 0 := by
  rw [mulVec_neg, mulVec_pinv_mulVec_of_mem_range ha, neg_add_cancel]

/-- Evaluating `Matrix.inhomogQuad A a a₀` at `-(A.pinv *ᵥ a)` when `a ∈ Set.range A.mulVec`
yields `a₀ - a ⬝ᵥ A.pinv *ᵥ a`. -/
theorem inhomogQuad_neg_pinv_mulVec {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    {a : n → ℝ} (ha : a ∈ Set.range A.mulVec) {a₀ : ℝ} :
    inhomogQuad A a a₀ (-(A.pinv *ᵥ a)) = a₀ - a ⬝ᵥ A.pinv *ᵥ a := by
  rw [inhomogQuad_apply, mulVec_neg, mulVec_pinv_mulVec_of_mem_range ha, dotProduct_neg,
    neg_dotProduct, neg_neg, dotProduct_neg, dotProduct_comm (A.pinv *ᵥ a) a]
  ring

/-- Global lower bound `a₀ - a ⬝ᵥ A.pinv *ᵥ a ≤ inhomogQuad A a a₀ x` when `A.PosSemidef` and
`a ∈ Set.range A.mulVec`. -/
theorem sub_dotProduct_pinv_le_inhomogQuad {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {a : n → ℝ} (ha : a ∈ Set.range A.mulVec) {a₀ : ℝ} (x : n → ℝ) :
    a₀ - a ⬝ᵥ A.pinv *ᵥ a ≤ inhomogQuad A a a₀ x := by
  have hSymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hx₀ : A *ᵥ (-(A.pinv *ᵥ a)) + a = 0 := mulVec_neg_pinv_add_eq_zero ha
  rw [(inhomogQuad_eq_add_dotProduct_of_mulVec_add_eq_zero hSymm hx₀).2 x,
    inhomogQuad_neg_pinv_mulVec ha]
  have hnn : 0 ≤ (x - -(A.pinv *ᵥ a)) ⬝ᵥ A *ᵥ (x - -(A.pinv *ᵥ a)) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x - -(A.pinv *ᵥ a))
  linarith

/-- If `A.PosSemidef` and `a ∈ Set.range A.mulVec`, then `Set.range (inhomogQuad A a a₀)` is
bounded below. -/
theorem bddBelow_range_inhomogQuad_of_posSemidef {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {a : n → ℝ} (ha : a ∈ Set.range A.mulVec) {a₀ : ℝ} :
    BddBelow (Set.range (inhomogQuad A a a₀)) := by
  refine ⟨a₀ - a ⬝ᵥ A.pinv *ᵥ a, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact sub_dotProduct_pinv_le_inhomogQuad hA ha x

/-- Closed-form global infimum `sInf (Set.range (inhomogQuad A a a₀)) = a₀ - a ⬝ᵥ A.pinv *ᵥ a`
when `A.PosSemidef` and `a ∈ Set.range A.mulVec`. -/
theorem sInf_range_inhomogQuad_eq {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {a : n → ℝ} (ha : a ∈ Set.range A.mulVec) {a₀ : ℝ} :
    sInf (Set.range (inhomogQuad A a a₀)) = a₀ - a ⬝ᵥ A.pinv *ᵥ a := by
  refine le_antisymm ?_ ?_
  · exact csInf_le (bddBelow_range_inhomogQuad_of_posSemidef hA ha)
      ⟨-(A.pinv *ᵥ a), inhomogQuad_neg_pinv_mulVec ha⟩
  · refine le_csInf ⟨inhomogQuad A a a₀ 0, 0, rfl⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact sub_dotProduct_pinv_le_inhomogQuad hA ha x

/-- When `A.PosSemidef` and `a ∈ Set.range A.mulVec`, `x` attains the minimum value
`a₀ - a ⬝ᵥ A.pinv *ᵥ a` of `Matrix.inhomogQuad A a a₀` if and only if `A *ᵥ x + a = 0`. -/
theorem inhomogQuad_eq_sub_dotProduct_pinv_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {a : n → ℝ} (ha : a ∈ Set.range A.mulVec) {a₀ : ℝ} {x : n → ℝ} :
    inhomogQuad A a a₀ x = a₀ - a ⬝ᵥ A.pinv *ᵥ a ↔ A *ᵥ x + a = 0 := by
  let x₀ : n → ℝ := -(A.pinv *ᵥ a)
  have hSymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
  have hx₀ : A *ᵥ x₀ + a = 0 := mulVec_neg_pinv_add_eq_zero ha
  have hAx₀ : A *ᵥ x₀ = -a := eq_neg_of_add_eq_zero_left hx₀
  rw [(inhomogQuad_eq_add_dotProduct_of_mulVec_add_eq_zero hSymm hx₀).2 x,
    inhomogQuad_neg_pinv_mulVec ha]
  have hzero : (x - x₀) ⬝ᵥ A *ᵥ (x - x₀) = 0 ↔ A *ᵥ (x - x₀) = 0 := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_zero_iff (x := x - x₀)
  have hlin : A *ᵥ (x - x₀) = A *ᵥ x + a := by
    rw [mulVec_sub, hAx₀, sub_neg_eq_add]
  rw [add_eq_left, hzero, hlin]

/-- When `A.PosSemidef` and `a ∈ Set.range A.mulVec`, the set of global minimizers of
`Matrix.inhomogQuad A a a₀` is `{x | A *ᵥ x + a = 0}`. -/
theorem argmin_inhomogQuad_eq_setOf_mulVec_add_eq_zero {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {a : n → ℝ} (ha : a ∈ Set.range A.mulVec) {a₀ : ℝ} :
    {x : n → ℝ | ∀ y : n → ℝ, inhomogQuad A a a₀ x ≤ inhomogQuad A a a₀ y} =
      {x : n → ℝ | A *ᵥ x + a = 0} := by
  ext x
  rw [mem_ofPred_eq, mem_ofPred_eq, ← inhomogQuad_eq_sub_dotProduct_pinv_iff (a₀ := a₀) hA ha]
  refine ⟨fun h ↦ le_antisymm ?_ (sub_dotProduct_pinv_le_inhomogQuad hA ha x), fun hx y ↦ ?_⟩
  · simpa only [inhomogQuad_neg_pinv_mulVec ha] using h (-(A.pinv *ᵥ a))
  · rw [hx]
    exact sub_dotProduct_pinv_le_inhomogQuad hA ha y

/-- Kernel-coset decomposition of `{x | A *ᵥ x + a = 0}` around `-(A.pinv *ᵥ a)` when
`a ∈ Set.range A.mulVec`. -/
theorem setOf_mulVec_add_eq_zero_eq_neg_pinv_add_ker {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {a : m → ℝ} (ha : a ∈ Set.range A.mulVec) :
    {x : n → ℝ | A *ᵥ x + a = 0} =
      {x : n → ℝ | ∃ u : n → ℝ, A *ᵥ u = 0 ∧ x = -(A.pinv *ᵥ a) + u} := by
  have hx₀ : A *ᵥ (-(A.pinv *ᵥ a)) = -a :=
    eq_neg_of_add_eq_zero_left (mulVec_neg_pinv_add_eq_zero ha)
  ext x
  simp only [mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨x - -(A.pinv *ᵥ a), ?_, (add_sub_cancel _ _).symm⟩, ?_⟩
  · rw [mulVec_sub, eq_neg_of_add_eq_zero_left hx, hx₀, sub_self]
  · rintro ⟨u, hu, rfl⟩
    rw [mulVec_add, hx₀, hu, add_zero, neg_add_cancel]

/-- When `A.PosSemidef`, `a ∈ Set.range A.mulVec`, and the minimum value
`a₀ - a ⬝ᵥ A.pinv *ᵥ a` is `0`, the zero-level set of `Matrix.inhomogQuad A a a₀` coincides with
`{x | A *ᵥ x + a = 0}`. -/
theorem setOf_inhomogQuad_eq_zero_eq_setOf_mulVec_add_eq_zero {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {a : n → ℝ} (ha : a ∈ Set.range A.mulVec) {a₀ : ℝ}
    (hmin : a₀ - a ⬝ᵥ A.pinv *ᵥ a = 0) :
    {x : n → ℝ | inhomogQuad A a a₀ x = 0} = {x : n → ℝ | A *ᵥ x + a = 0} := by
  ext x
  simp only [mem_ofPred_eq, ← hmin, inhomogQuad_eq_sub_dotProduct_pinv_iff hA ha]

/-- Every matrix `M : Matrix m n ℝ` with `[Fintype n]` admits a finite nullspace basis matrix
`Z : Matrix n (Fin k) ℝ` satisfying `Matrix.IsNullspaceMatrix M Z`. -/
theorem exists_isNullspaceMatrix {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    ∃ (k : ℕ) (Z : Matrix n (Fin k) ℝ), IsNullspaceMatrix M Z := by
  let K : Submodule ℝ (n → ℝ) := LinearMap.ker M.mulVecLin
  let k : ℕ := Module.finrank ℝ K
  let b : Module.Basis (Fin k) ℝ K := Module.finBasis ℝ K
  let Z : Matrix n (Fin k) ℝ := Matrix.of fun i j ↦ (b j : n → ℝ) i
  refine ⟨k, Z, isNullspaceMatrix_iff.mpr ⟨?_, fun x hx ↦ ?_⟩⟩
  · ext i j
    have hbj : (M *ᵥ (b j : n → ℝ)) i = 0 := congrFun (b j).prop i
    simpa only [Matrix.mul_apply, Z, of_apply, Matrix.zero_apply, mulVec, dotProduct] using hbj
  · have hxK : x ∈ K := hx
    refine ⟨fun j ↦ (b.repr ⟨x, hxK⟩) j, ?_⟩
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨x, hxK⟩)
    ext i
    have hi := congrFun hrepr.symm i
    simpa only [Z, mulVec, dotProduct, of_apply, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_comm] using hi

/-- Affine nullspace parametrization of `{x | inhomogQuad A a a₀ x = 0}` when `A.PosSemidef`,
`a ∈ Set.range A.mulVec`, `a₀ - a ⬝ᵥ A.pinv *ᵥ a = 0`, and `Matrix.IsNullspaceMatrix A Z`. -/
theorem setOf_inhomogQuad_eq_zero_eq_range_nullspace {n k : Type*} [Fintype n] [Fintype k]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {a : n → ℝ} (ha : a ∈ Set.range A.mulVec) {a₀ : ℝ}
    (hmin : a₀ - a ⬝ᵥ A.pinv *ᵥ a = 0) {Z : Matrix n k ℝ} (hZ : IsNullspaceMatrix A Z) :
    {x : n → ℝ | inhomogQuad A a a₀ x = 0} =
      Set.range fun y : k → ℝ ↦ -(A.pinv *ᵥ a) + Z *ᵥ y := by
  rw [setOf_inhomogQuad_eq_zero_eq_setOf_mulVec_add_eq_zero hA ha hmin,
    setOf_mulVec_add_eq_zero_eq_neg_pinv_add_ker ha]
  ext x
  simp only [mem_ofPred_eq, mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨y, rfl⟩ := hZ.exists_mulVec_eq hu
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨Z *ᵥ y, hZ.mulVec_eq_zero y, rfl⟩

end PinvMinima

/-! ### Global Nonnegativity, Strict Positivity, and Zero-Locus Emptiness -/

section GlobalSign

/-- **Global nonnegativity characterization for inhomogeneous quadratics**: for symmetric `A`,
`0 ≤ inhomogQuad A a a₀ x` for all `x` if and only if `A.PosSemidef`, `a ∈ Set.range A.mulVec`,
and `0 ≤ a₀ - a ⬝ᵥ A.pinv *ᵥ a`. -/
theorem forall_nonneg_inhomogQuad_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    {a : n → ℝ} {a₀ : ℝ} :
    (∀ x : n → ℝ, 0 ≤ inhomogQuad A a a₀ x) ↔
      A.PosSemidef ∧ a ∈ Set.range A.mulVec ∧ 0 ≤ a₀ - a ⬝ᵥ A.pinv *ᵥ a := by
  refine ⟨fun hnn ↦ ?_, fun ⟨hPSD, ha, hmin⟩ x ↦
    le_trans hmin (sub_dotProduct_pinv_le_inhomogQuad hPSD ha x)⟩
  have hPSD : A.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr hA, fun d ↦ ?_⟩
    simp only [star_trivial]
    by_contra! hneg
    let c : ℝ := -(d ⬝ᵥ A *ᵥ d)
    have hc : 0 < c := neg_pos.mpr hneg
    let M : ℝ := max a₀ 0 + 1
    have hM_pos : 0 < M := by have := le_max_right a₀ 0; dsimp [M]; linarith
    let t : ℝ := M / c + 1
    have ht1 : 1 ≤ t := le_add_of_nonneg_left (div_nonneg hM_pos.le hc.le)
    have hct : M ≤ c * t := by
      dsimp [t]; rw [mul_add, mul_div_cancel₀ M hc.ne', mul_one]; linarith
    have hct2 : M ≤ c * t ^ 2 := by nlinarith
    have hp := hnn (t • d)
    have hm := hnn ((-t) • d)
    simp only [inhomogQuad_apply, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      at hp hm
    have hsum : 0 ≤ (d ⬝ᵥ A *ᵥ d) * t ^ 2 + a₀ := by nlinarith
    have ha₀M : a₀ < M := by have := le_max_left a₀ 0; dsimp [M]; linarith
    dsimp [c] at hct2
    linarith
  have hAAp : A * (A * A.pinv) = A := by
    have hsymmP : (A * A.pinv)ᵀ = A * A.pinv :=
      (isHermitian_iff_isSymm.mp (isHermitian_mul_pinv A)).eq
    calc A * (A * A.pinv)
        = Aᵀ * (A * A.pinv)ᵀ := by rw [hA.eq, hsymmP]
      _ = (A * A.pinv * A)ᵀ := (transpose_mul (A * A.pinv) A).symm
      _ = Aᵀ := congrArg transpose (mul_pinv_mul_self A)
      _ = A := hA.eq
  let w : n → ℝ := a - A *ᵥ (A.pinv *ᵥ a)
  have hAw : A *ᵥ w = 0 := by
    dsimp [w]; rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hAAp, sub_self]
  have haw : a ⬝ᵥ w = w ⬝ᵥ w := by
    have horth : (A *ᵥ (A.pinv *ᵥ a)) ⬝ᵥ w = 0 := by
      rw [dotProduct_comm, dotProduct_mulVec_comm_of_isSymm hA, hAw, dotProduct_zero]
    conv_lhs => rw [(sub_add_cancel a (A *ᵥ (A.pinv *ᵥ a))).symm]
    rw [add_dotProduct, horth, add_zero]
  have hw0 : w = 0 := by
    by_contra hw_ne
    have hww_ne : w ⬝ᵥ w ≠ 0 := fun h0 ↦ hw_ne (dotProduct_self_eq_zero.mp h0)
    have hww_pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (dotProduct_self_star_nonneg w) hww_ne.symm
    let M : ℝ := max a₀ 0 + 1
    let t : ℝ := M / (2 * (w ⬝ᵥ w))
    have ht_eval := hnn ((-t) • w)
    rw [inhomogQuad_apply, mulVec_smul, hAw, smul_zero, dotProduct_zero, zero_add,
      dotProduct_smul, smul_eq_mul, haw] at ht_eval
    have hcancel : 2 * (-t * (w ⬝ᵥ w)) = -M := by
      have h2w : 2 * (w ⬝ᵥ w) ≠ 0 := by linarith
      dsimp [t]
      calc 2 * (-(M / (2 * (w ⬝ᵥ w))) * (w ⬝ᵥ w))
          = -(M / (2 * (w ⬝ᵥ w)) * (2 * (w ⬝ᵥ w))) := by ring
        _ = -M := by rw [div_mul_cancel₀ M h2w]
    rw [hcancel] at ht_eval
    have ha₀M : a₀ < M := by have := le_max_left a₀ 0; dsimp [M]; linarith
    linarith
  have ha : a ∈ Set.range A.mulVec := ⟨A.pinv *ᵥ a, (sub_eq_zero.mp hw0).symm⟩
  exact ⟨hPSD, ha, (inhomogQuad_neg_pinv_mulVec ha) ▸ hnn (-(A.pinv *ᵥ a))⟩

/-- **Global strict positivity characterization for inhomogeneous quadratics**: for symmetric `A`,
`0 < inhomogQuad A a a₀ x` for all `x` if and only if `A.PosSemidef`, `a ∈ Set.range A.mulVec`,
and `0 < a₀ - a ⬝ᵥ A.pinv *ᵥ a`. -/
theorem forall_pos_inhomogQuad_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    {a : n → ℝ} {a₀ : ℝ} :
    (∀ x : n → ℝ, 0 < inhomogQuad A a a₀ x) ↔
      A.PosSemidef ∧ a ∈ Set.range A.mulVec ∧ 0 < a₀ - a ⬝ᵥ A.pinv *ᵥ a := by
  refine ⟨fun hpos ↦ ?_, fun ⟨hPSD, ha, hmin⟩ x ↦
    lt_of_lt_of_le hmin (sub_dotProduct_pinv_le_inhomogQuad hPSD ha x)⟩
  obtain ⟨hPSD, ha, _⟩ := (forall_nonneg_inhomogQuad_iff hA).mp fun x ↦ (hpos x).le
  refine ⟨hPSD, ha, ?_⟩
  rw [← inhomogQuad_neg_pinv_mulVec ha]
  exact hpos (-(A.pinv *ᵥ a))

/-- `Matrix.inhomogQuad A a a₀` is continuous on `ι → ℝ` for every finite index type `ι`. -/
@[continuity, fun_prop]
theorem continuous_inhomogQuad' {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {a : ι → ℝ} {a₀ : ℝ} :
    Continuous (inhomogQuad A a a₀) := by
  rw [inhomogQuad_def]
  simp only [dotProduct, mulVec]
  fun_prop

/-- Connectedness dichotomy for empty quadric zero-level sets: `{x | inhomogQuad A a a₀ x = 0}` is
empty if and only if `inhomogQuad A a a₀` is either globally strictly positive or globally strictly
negative on `ι → ℝ`. -/
theorem setOf_inhomogQuad_eq_zero_eq_empty_iff_forall_pos_or_neg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} {a : ι → ℝ} {a₀ : ℝ} :
    {x : ι → ℝ | inhomogQuad A a a₀ x = 0} = ∅ ↔
      (∀ x : ι → ℝ, 0 < inhomogQuad A a a₀ x) ∨ (∀ x : ι → ℝ, inhomogQuad A a a₀ x < 0) := by
  refine ⟨fun hemp ↦ ?_, fun h ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · by_contra! hnot
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hnot
    have hu_ne : inhomogQuad A a a₀ u ≠ 0 := fun h0 ↦ eq_empty_iff_forall_notMem.mp hemp u h0
    have hv_ne : inhomogQuad A a a₀ v ≠ 0 := fun h0 ↦ eq_empty_iff_forall_notMem.mp hemp v h0
    have hdisj : Disjoint (Set.univ : Set (ι → ℝ)) {x | inhomogQuad A a a₀ x = 0} := by
      rw [hemp]
      exact disjoint_empty _
    have hsep : SeparatesSet (inhomogQuad A a a₀) Set.univ :=
      separatesSet_iff.mpr
        ⟨hdisj, ⟨u, mem_univ u, lt_of_le_of_ne hu hu_ne⟩,
          ⟨v, mem_univ v, lt_of_le_of_ne hv hv_ne.symm⟩⟩
    exact SeparatesSet.not_isPreconnected continuous_inhomogQuad'.continuousOn hsep
      (convex_univ : Convex ℝ (Set.univ : Set (ι → ℝ))).isPreconnected
  · rcases h with hpos | hneg
    · exact (hpos x).ne' hx
    · exact (hneg x).ne hx

/-- **Zero-locus emptiness characterization for symmetric inhomogeneous quadratics**: for symmetric
`A`, `{x | inhomogQuad A a a₀ x = 0} = ∅` if and only if `a ∈ Set.range A.mulVec` and either
`A.PosSemidef` with `0 < a₀ - a ⬝ᵥ A.pinv *ᵥ a`, or `(-A).PosSemidef` with
`a₀ - a ⬝ᵥ A.pinv *ᵥ a < 0`. -/
theorem setOf_inhomogQuad_eq_zero_eq_empty_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {a : n → ℝ} {a₀ : ℝ} :
    {x : n → ℝ | inhomogQuad A a a₀ x = 0} = ∅ ↔
      (A.PosSemidef ∧ a ∈ Set.range A.mulVec ∧ 0 < a₀ - a ⬝ᵥ A.pinv *ᵥ a) ∨
        ((-A).PosSemidef ∧ a ∈ Set.range A.mulVec ∧ a₀ - a ⬝ᵥ A.pinv *ᵥ a < 0) := by
  rw [setOf_inhomogQuad_eq_zero_eq_empty_iff_forall_pos_or_neg, forall_pos_inhomogQuad_iff hA]
  refine or_congr_right ?_
  have hneg_pos :
      (∀ x : n → ℝ, inhomogQuad A a a₀ x < 0) ↔
        ∀ x : n → ℝ, 0 < inhomogQuad (-A) (-a) (-a₀) x :=
    forall_congr' fun x ↦ by rw [inhomogQuad_neg, Left.neg_pos_iff]
  have hrange : (-a) ∈ Set.range (-A).mulVec ↔ a ∈ Set.range A.mulVec := by
    simp only [mem_range, neg_mulVec, neg_inj]
  have hval : 0 < -a₀ - (-a) ⬝ᵥ (-A).pinv *ᵥ (-a) ↔ a₀ - a ⬝ᵥ A.pinv *ᵥ a < 0 := by
    rw [pinv_neg, neg_mulVec, mulVec_neg, neg_neg, neg_dotProduct]
    constructor <;> intro h <;> linarith
  rw [hneg_pos, forall_pos_inhomogQuad_iff hA.neg, hrange, hval]

/-- Failure of `Matrix.HasTwoSideSlater g` is equivalent to `g` having constant weak sign on its
domain (`(∀ x, 0 ≤ g x) ∨ (∀ x, g x ≤ 0)`). -/
theorem not_hasTwoSideSlater_iff {α : Type*} {g : α → ℝ} :
    ¬ HasTwoSideSlater g ↔ (∀ x : α, 0 ≤ g x) ∨ (∀ x : α, g x ≤ 0) := by
  rw [hasTwoSideSlater_iff, not_and_or, not_exists, not_exists]
  simp only [not_lt]

/-- Moore–Penrose characterization of `¬ Matrix.HasTwoSideSlater (inhomogQuad A a a₀)` for
symmetric `A`. -/
theorem not_hasTwoSideSlater_inhomogQuad_iff {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {a : n → ℝ} {a₀ : ℝ} :
    ¬ HasTwoSideSlater (inhomogQuad A a a₀) ↔
      (A.PosSemidef ∧ a ∈ Set.range A.mulVec ∧ 0 ≤ a₀ - a ⬝ᵥ A.pinv *ᵥ a) ∨
        ((-A).PosSemidef ∧ a ∈ Set.range A.mulVec ∧ a₀ - a ⬝ᵥ A.pinv *ᵥ a ≤ 0) := by
  rw [not_hasTwoSideSlater_iff, forall_nonneg_inhomogQuad_iff hA]
  refine or_congr_right ?_
  have hneg_nn :
      (∀ x : n → ℝ, inhomogQuad A a a₀ x ≤ 0) ↔
        ∀ x : n → ℝ, 0 ≤ inhomogQuad (-A) (-a) (-a₀) x :=
    forall_congr' fun x ↦ by rw [inhomogQuad_neg, neg_nonneg]
  have hrange : (-a) ∈ Set.range (-A).mulVec ↔ a ∈ Set.range A.mulVec := by
    simp only [mem_range, neg_mulVec, neg_inj]
  have hval : 0 ≤ -a₀ - (-a) ⬝ᵥ (-A).pinv *ᵥ (-a) ↔ a₀ - a ⬝ᵥ A.pinv *ᵥ a ≤ 0 := by
    rw [pinv_neg, neg_mulVec, mulVec_neg, neg_neg, neg_dotProduct]
    constructor <;> intro h <;> linarith
  rw [hneg_nn, forall_nonneg_inhomogQuad_iff hA.neg, hrange, hval]

end GlobalSign

/-! ### Concrete `Fin 2` Singular Positive-Semidefinite Witnesses -/

section Witnesses

/-- Concrete `Fin 2` singular positive-semidefinite witness with attained minimum and
one-dimensional minimizer line: for `A = Matrix.diagonal ![1, 0]`, `a = ![1, 0]`, and `a₀ = 3`,
`A` is positive semidefinite of rank `1` (`¬ IsUnit A`, `A ≠ 0`), `A.pinv = A`,
`a ∈ Set.range A.mulVec`, `sInf (Set.range (inhomogQuad A a a₀)) = 2`, the global minimizer set is
the vertical line `{x | x 0 = -1}`, and shifting `a₀` to `1` yields the affine nullspace zero set
`Set.range fun y : Fin 1 → ℝ ↦ ![-1, 0] + Matrix.of ![![0], ![1]] *ᵥ y`. -/
theorem exists_singular_posSemidef_inhomogQuad_min_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let a : Fin 2 → ℝ := ![1, 0]
    let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    A.PosSemidef ∧ ¬ IsUnit A ∧ A ≠ 0 ∧ A.pinv = A ∧
      a ∈ Set.range A.mulVec ∧
      sInf (Set.range (inhomogQuad A a 3)) = 2 ∧
      {x : Fin 2 → ℝ | ∀ y : Fin 2 → ℝ, inhomogQuad A a 3 x ≤ inhomogQuad A a 3 y} =
        {x : Fin 2 → ℝ | x 0 = -1} ∧
      IsNullspaceMatrix A Z ∧
      {x : Fin 2 → ℝ | inhomogQuad A a 1 x = 0} =
        Set.range fun y : Fin 1 → ℝ ↦ ![-1, 0] + Z *ᵥ y := by
  intro A a Z
  have hPSD : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hnotUnit : ¬ IsUnit A := by
    rw [isUnit_iff_isUnit_det]; simp [A, det_diagonal, Fin.prod_univ_two]
  have hne0 : A ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; simp [A] at h00
  have hAA : A * A = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hpinv : A.pinv = A := pinv_eq_iff_isMoorePenroseInverse.mpr <| by
    rw [isMoorePenroseInverse_iff, hAA, hAA]
    exact ⟨rfl, rfl, hPSD.isHermitian, hPSD.isHermitian⟩
  have ha : a ∈ Set.range A.mulVec := ⟨a, by ext i; fin_cases i <;> simp [A, a, mulVec_diagonal]⟩
  have hdot : a ⬝ᵥ A.pinv *ᵥ a = 1 := by
    rw [hpinv]; simp [A, a, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  have hsInf : sInf (Set.range (inhomogQuad A a 3)) = 2 := by
    rw [sInf_range_inhomogQuad_eq hPSD ha, hdot]; norm_num
  have hargmin :
      {x : Fin 2 → ℝ | ∀ y : Fin 2 → ℝ, inhomogQuad A a 3 x ≤ inhomogQuad A a 3 y} =
        {x : Fin 2 → ℝ | x 0 = -1} := by
    rw [argmin_inhomogQuad_eq_setOf_mulVec_add_eq_zero hPSD ha]
    ext x
    simp only [mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun hx0 ↦ ?_⟩
    · have h0 := congrFun hx 0
      simp only [A, a, Pi.add_apply, Pi.zero_apply, mulVec_diagonal, cons_val_zero, one_mul] at h0
      linarith
    · ext i; fin_cases i <;> simp [A, a, mulVec_diagonal, hx0]
  have hZ : IsNullspaceMatrix A Z := by
    refine isNullspaceMatrix_iff.mpr ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A, Z, Matrix.mul_apply, Fin.sum_univ_two]
    · have hx0 : x 0 = 0 := by simpa [A, mulVec_diagonal] using congrFun hx 0
      refine ⟨fun _ ↦ x 1, ?_⟩
      ext i; fin_cases i <;> simp [Z, mulVec, dotProduct, hx0]
  have hzero1 :
      {x : Fin 2 → ℝ | inhomogQuad A a 1 x = 0} =
        Set.range fun y : Fin 1 → ℝ ↦ ![-1, 0] + Z *ᵥ y := by
    have hmin1 : (1 : ℝ) - a ⬝ᵥ A.pinv *ᵥ a = 0 := by rw [hdot]; norm_num
    rw [setOf_inhomogQuad_eq_zero_eq_range_nullspace hPSD ha hmin1 hZ]
    have hneg : -(A.pinv *ᵥ a) = ![-1, 0] := by
      rw [hpinv]; ext i; fin_cases i <;> simp [A, a, mulVec_diagonal]
    rw [hneg]
  exact ⟨hPSD, hnotUnit, hne0, hpinv, ha, hsInf, hargmin, hZ, hzero1⟩

/-- Concrete `Fin 2` singular positive-semidefinite witness with `a ∉ Set.range A.mulVec`: for
`A = Matrix.diagonal ![1, 0]`, `a = ![0, 1]`, and `a₀ = 0` (`f(x) = x₀² + 2 x₁`), `A` is positive
semidefinite and `f` is convex on `Set.univ`, yet `a ∉ Set.range A.mulVec`, `Set.range f` is not
bounded below, `f` satisfies `Matrix.HasTwoSideSlater`, and `f` has no local minimizer anywhere on
`Fin 2 → ℝ`. -/
theorem exists_singular_posSemidef_not_bddBelow_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let a : Fin 2 → ℝ := ![0, 1]
    A.PosSemidef ∧ ¬ IsUnit A ∧
      ConvexOn ℝ Set.univ (inhomogQuad A a 0) ∧
      a ∉ Set.range A.mulVec ∧
      ¬ BddBelow (Set.range (inhomogQuad A a 0)) ∧
      HasTwoSideSlater (inhomogQuad A a 0) ∧
      ∀ x₀ : Fin 2 → ℝ, ¬ IsLocalMin (inhomogQuad A a 0) x₀ := by
  intro A a
  have hPSD : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hSymm : A.IsSymm := isSymm_diagonal _
  have hnotUnit : ¬ IsUnit A := by
    rw [isUnit_iff_isUnit_det]; simp [A, det_diagonal, Fin.prod_univ_two]
  have heval : ∀ x : Fin 2 → ℝ, inhomogQuad A a 0 x = x 0 ^ 2 + 2 * x 1 := fun x ↦ by
    simp only [inhomogQuad_apply, A, a, mulVec_diagonal, dotProduct, Fin.sum_univ_two,
      cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have ha_not_mem : a ∉ Set.range A.mulVec := by
    rintro ⟨x, hx⟩; have h1 := congrFun hx 1; simp [A, a, mulVec_diagonal] at h1
  have hnotBdd : ¬ BddBelow (Set.range (inhomogQuad A a 0)) := by
    rintro ⟨B, hB⟩
    have hle : B ≤ inhomogQuad A a 0 ![0, (B - 1) / 2] := hB ⟨![0, (B - 1) / 2], rfl⟩
    rw [heval] at hle
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one] at hle
    linarith
  have hSlater : HasTwoSideSlater (inhomogQuad A a 0) :=
    hasTwoSideSlater_iff.mpr
      ⟨⟨![0, -1], by rw [heval]; norm_num⟩, ⟨![0, 1], by rw [heval]; norm_num⟩⟩
  have hnoLocalMin : ∀ x₀ : Fin 2 → ℝ, ¬ IsLocalMin (inhomogQuad A a 0) x₀ := fun x₀ hmin ↦ by
    obtain ⟨_, hstat, _, _⟩ :=
      posSemidef_and_mulVec_add_eq_zero_of_isLocalMin_inhomogQuad hSymm hmin
    exact ha_not_mem ⟨-x₀, by rw [mulVec_neg, eq_neg_of_add_eq_zero_left hstat, neg_neg]⟩
  exact ⟨hPSD, hnotUnit, convexOn_univ_inhomogQuad_of_posSemidef hPSD, ha_not_mem, hnotBdd,
    hSlater, hnoLocalMin⟩

end Witnesses

end Matrix
