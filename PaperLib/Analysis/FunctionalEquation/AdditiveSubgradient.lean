module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational

/-!
# Darboux Boundedness for Additive Maps and Rational Subgradients of Midpoint-Convex Functions

Foundational real-analytic and convex-analytic theory of **Cauchy's additive functional equation**
(`ℝ →+ ℝ`) and **midpoint-convex** (Jensen-convex) functions on intervals of `ℝ`:

1. **Darboux's one-sided boundedness theorem and Hamel discontinuity**: every additive map
   `A : ℝ →+ ℝ` bounded above or bounded below on a nonempty open subset `U ⊆ ℝ` satisfies
   `A x = A 1 * x` for all `x : ℝ` and is globally continuous; conversely, irrationality of `√2`
   and `ℚ`-linear extension yield a concrete discontinuous additive map sending `1 ↦ 0` and
   `√2 ↦ 1`, which is unbounded both above and below on every nonempty open set.
2. **Midpoint convexity and rational convex combinations**: definition and algebraic closure of
   `Real.IsMidpointConvexOn`, positive/negative witnesses, Cauchy's forward-backward equal-weight
   Jensen inequality, and the two-point rational convex-combination inequality for `q ∈ ℚ ∩ [0, 1]`.
3. **Rational Hahn–Banach extension and Rodé additive subgradients**: a self-contained Zorn-lemma
   Hahn–Banach extension theorem for `ℚ`-linear functionals into `ℝ` dominated by a `ℚ`-sublinear
   gauge, existence of additive subgradients `A : ℝ →+ ℝ` for midpoint-convex functions at interior
   points `p ∈ interior I` (valid across all `y ∈ I` including boundary endpoints), and sharpness
   at boundary points via `x ↦ -√x` on `[0, 1]`.
4. **Global convexity from interior linear subgradients, Bernstein–Doetsch regularity, and
   separation**: deducing `ConvexOn ℝ I g` on all of `I` (including endpoints) from linear
   subgradients on `interior I`, recovering the Bernstein–Doetsch theorem from Darboux's theorem,
   and separating `Real.IsMidpointConvexOn Set.univ` from `ConvexOn ℝ Set.univ` via a discontinuous
   additive homomorphism.

## Main declarations

- `AddMonoidHom.eq_mul_of_bddAbove_on_open`, `AddMonoidHom.eq_mul_of_bddBelow_on_open`,
  `AddMonoidHom.continuous_of_bddAbove_on_open`, `AddMonoidHom.continuous_of_bddBelow_on_open`,
  `AddMonoidHom.eq_mul_of_continuous`, `AddMonoidHom.exists_gt_on_open_of_not_continuous`,
  `AddMonoidHom.exists_lt_on_open_of_not_continuous`:
  Darboux's automatic linearity and continuity under one-sided open-set bounds.
- `Real.exists_addMonoidHom_not_continuous`:
  existence of a discontinuous additive map `A : ℝ →+ ℝ` with `A 1 = 0` and `A (Real.sqrt 2) = 1`.
- `Real.IsMidpointConvexOn`, `Real.isMidpointConvexOn_def`, `Real.isMidpointConvexOn_iff`,
  `Real.IsMidpointConvexOn.subset`, `Real.IsMidpointConvexOn.add`, `Real.IsMidpointConvexOn.smul`,
  `Real.IsMidpointConvexOn.const_mul`, `Real.IsMidpointConvexOn.sub_affine`,
  `Real.isMidpointConvexOn_const`, `Real.isMidpointConvexOn_addMonoidHom`,
  `Real.isMidpointConvexOn_neg_affine`, `ConvexOn.isMidpointConvexOn`,
  `Real.isMidpointConvexOn_sq`, `Real.isMidpointConvexOn_abs`,
  `Real.not_isMidpointConvexOn_neg_sq`, `Real.isMidpointConvexOn_neg_sqrt_Icc`:
  definition, algebraic closure, and benchmark witnesses for midpoint convexity.
- `Real.IsMidpointConvexOn.apply_sum_div_le`, `Real.IsMidpointConvexOn.apply_rat_combo_le`:
  equal-weight finite Jensen inequality and rational convex-combination inequality.
- `Real.exists_ratLinear_extension_of_le_sublinear`,
  `Real.IsMidpointConvexOn.exists_addMonoidHom_subgradient_of_mem_interior`,
  `Real.not_exists_addMonoidHom_subgradient_neg_sqrt_zero`:
  `ℚ`-linear Hahn–Banach extension, interior additive subgradient existence, and boundary
  sharpness.
- `Real.convexOn_of_interior_linear_subgradient`,
  `Real.IsMidpointConvexOn.convexOn_of_bddAbove_on_open`,
  `Real.exists_addMonoidHom_isMidpointConvexOn_not_convexOn`:
  global convexity from interior linear subgradients, Bernstein–Doetsch theorem, and separation
  between midpoint convexity and real convexity.
-/

namespace AddMonoidHom

/-- Rational homogeneity of an additive map `A : ℝ →+ ℝ`. -/
private lemma map_ratCast_mul (A : ℝ →+ ℝ) (q : ℚ) (x : ℝ) :
    A ((q : ℝ) * x) = (q : ℝ) * A x := by
  simpa only [coe_toRatLinearMap, Rat.smul_def] using A.toRatLinearMap.map_smul q x

/-- **Darboux's upper-bound theorem** for Cauchy's additive functional equation: if an additive
homomorphism `A : ℝ →+ ℝ` is bounded above on a nonempty open set `U : Set ℝ`, then
`A x = A 1 * x` for every `x : ℝ`. -/
public theorem eq_mul_of_bddAbove_on_open {A : ℝ →+ ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) (hbdd : ∃ M : ℝ, ∀ x ∈ U, A x ≤ M) (x : ℝ) : A x = A 1 * x := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let B : ℝ →+ ℝ :=
    { toFun := fun y ↦ A y - A 1 * y
      map_zero' := by simp
      map_add' := fun u v ↦ by simp only [map_add]; ring }
  have hB1 : B 1 = 0 := by simp [B]
  have hBq : ∀ q : ℚ, B (q : ℝ) = 0 := fun q ↦ by
    simpa only [mul_one, hB1, mul_zero] using map_ratCast_mul B q 1
  let K : ℝ := M - A x₀ + |A 1| * δ
  have hB_le : ∀ t : ℝ, |t| < δ → B t ≤ K := by
    intro t ht
    have hmem : x₀ + t ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact ht
    have hAt : A t ≤ M - A x₀ := by
      have h := hM (x₀ + t) hmem
      rw [map_add] at h
      linarith
    have hlin_bound : -(A 1 * t) ≤ |A 1| * δ := by
      calc -(A 1 * t) ≤ |A 1 * t| := neg_le_abs _
        _ = |A 1| * |t| := abs_mul _ _
        _ ≤ |A 1| * δ := mul_le_mul_of_nonneg_left ht.le (abs_nonneg _)
    change A t - A 1 * t ≤ M - A x₀ + |A 1| * δ
    linarith
  suffices hBx : B x = 0 by
    change A x - A 1 * x = 0 at hBx
    linarith
  by_contra hne0
  let y₁ : ℝ := if 0 < B x then x else -x
  have hy₁_pos : 0 < B y₁ := by
    dsimp only [y₁]
    split_ifs with hpos
    · exact hpos
    · rw [map_neg]
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · linarith
      · exact absurd hgt hpos
  obtain ⟨m, hm⟩ := exists_nat_gt (K / B y₁)
  have hm_gt : K < (m : ℝ) * B y₁ := (div_lt_iff₀ hy₁_pos).mp hm
  obtain ⟨q, hql, hqu⟩ :=
    exists_rat_btwn (by linarith : (m : ℝ) * y₁ - δ < (m : ℝ) * y₁ + δ)
  have ht_abs : |(m : ℝ) * y₁ - (q : ℝ)| < δ :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hBt_le : B ((m : ℝ) * y₁ - (q : ℝ)) ≤ K := hB_le _ ht_abs
  have hBt_eq : B ((m : ℝ) * y₁ - (q : ℝ)) = (m : ℝ) * B y₁ := by
    rw [map_sub, hBq q, sub_zero]
    simpa only [Rat.cast_natCast] using map_ratCast_mul B (m : ℚ) y₁
  linarith

/-- **Darboux's lower-bound theorem** for Cauchy's additive functional equation: if an additive
homomorphism `A : ℝ →+ ℝ` is bounded below on a nonempty open set `U : Set ℝ`, then
`A x = A 1 * x` for every `x : ℝ`. -/
public theorem eq_mul_of_bddBelow_on_open {A : ℝ →+ ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) (hbdd : ∃ m : ℝ, ∀ x ∈ U, m ≤ A x) (x : ℝ) : A x = A 1 * x := by
  obtain ⟨m, hm⟩ := hbdd
  have hneg := eq_mul_of_bddAbove_on_open (A := -A) hU hne
    ⟨-m, fun y hy ↦ neg_le_neg (hm y hy)⟩ x
  simp only [neg_apply, neg_mul] at hneg
  exact neg_injective hneg

/-- Any additive homomorphism `A : ℝ →+ ℝ` bounded above on a nonempty open set `U : Set ℝ` is
continuous on `ℝ`. -/
public theorem continuous_of_bddAbove_on_open {A : ℝ →+ ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) (hbdd : ∃ M : ℝ, ∀ x ∈ U, A x ≤ M) : Continuous A := by
  have hlin : (A : ℝ → ℝ) = fun x ↦ A 1 * x :=
    funext (A.eq_mul_of_bddAbove_on_open hU hne hbdd)
  rw [hlin]
  exact continuous_const.mul continuous_id

/-- Any additive homomorphism `A : ℝ →+ ℝ` bounded below on a nonempty open set `U : Set ℝ` is
continuous on `ℝ`. -/
public theorem continuous_of_bddBelow_on_open {A : ℝ →+ ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hne : U.Nonempty) (hbdd : ∃ m : ℝ, ∀ x ∈ U, m ≤ A x) : Continuous A := by
  have hlin : (A : ℝ → ℝ) = fun x ↦ A 1 * x :=
    funext (A.eq_mul_of_bddBelow_on_open hU hne hbdd)
  rw [hlin]
  exact continuous_const.mul continuous_id

/-- Every continuous additive homomorphism `A : ℝ →+ ℝ` satisfies `A x = A 1 * x` for all
`x : ℝ`. -/
public theorem eq_mul_of_continuous {A : ℝ →+ ℝ} (hA : Continuous A) (x : ℝ) : A x = A 1 * x := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp (hA.continuousAt (x := 0)) 1 zero_lt_one
  refine A.eq_mul_of_bddAbove_on_open (U := Metric.ball (0 : ℝ) δ) Metric.isOpen_ball
    (Metric.nonempty_ball.mpr hδ) ⟨1, fun y hy ↦ ?_⟩ x
  have hdist := hball hy
  rw [Real.dist_eq, map_zero, sub_zero] at hdist
  exact (le_abs_self _).trans hdist.le

/-- Any discontinuous additive homomorphism `A : ℝ →+ ℝ` is unbounded above on every nonempty
open set `U : Set ℝ`. -/
public theorem exists_gt_on_open_of_not_continuous {A : ℝ →+ ℝ} (hA : ¬ Continuous A) {U : Set ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (M : ℝ) : ∃ x ∈ U, M < A x := by
  by_contra h
  push Not at h
  exact hA (A.continuous_of_bddAbove_on_open hU hne ⟨M, h⟩)

/-- Any discontinuous additive homomorphism `A : ℝ →+ ℝ` is unbounded below on every nonempty
open set `U : Set ℝ`. -/
public theorem exists_lt_on_open_of_not_continuous {A : ℝ →+ ℝ} (hA : ¬ Continuous A) {U : Set ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (m : ℝ) : ∃ x ∈ U, A x < m := by
  by_contra h
  push Not at h
  exact hA (A.continuous_of_bddBelow_on_open hU hne ⟨m, h⟩)

end AddMonoidHom

namespace Real

section HamelDiscontinuous

/-- **Hamel-basis discontinuous additive homomorphism**: there exists an additive map
`A : ℝ →+ ℝ` satisfying `A 1 = 0`, `A (Real.sqrt 2) = 1`, and `¬ Continuous A`. -/
public theorem exists_addMonoidHom_not_continuous :
    ∃ A : ℝ →+ ℝ, A 1 = 0 ∧ A (Real.sqrt 2) = 1 ∧ ¬ Continuous A := by
  let p : Submodule ℚ ℝ := Submodule.span ℚ {(1 : ℝ)}
  have hv : Real.sqrt 2 ∉ p := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    rw [Rat.smul_def, mul_one] at hq
    exact irrational_sqrt_two ⟨q, hq⟩
  obtain ⟨L, hLp, hLsqrt⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℝ) hv (1 : ℝ)
  let A : ℝ →+ ℝ := L.toAddMonoidHom
  have hA1 : A 1 = 0 := by
    have h1 : (1 : ℝ) ∈ p := Submodule.mem_span_singleton_self 1
    simpa [A] using DFunLike.congr_fun hLp ⟨1, h1⟩
  have hAsqrt : A (Real.sqrt 2) = 1 := hLsqrt
  refine ⟨A, hA1, hAsqrt, fun hcont ↦ ?_⟩
  have hlin := A.eq_mul_of_continuous hcont (Real.sqrt 2)
  rw [hAsqrt, hA1, zero_mul] at hlin
  exact one_ne_zero hlin

end HamelDiscontinuous

section MidpointConvexBasic

/-- A function `g : ℝ → ℝ` is **midpoint-convex** (or **Jensen-convex**) on `I : Set ℝ` if
`g ((x + y) / 2) ≤ (g x + g y) / 2` for all `x ∈ I` and `y ∈ I`. -/
def IsMidpointConvexOn (I : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, g ((x + y) / 2) ≤ (g x + g y) / 2

/-- Definitional equality for `Real.IsMidpointConvexOn`. -/
theorem isMidpointConvexOn_def (I : Set ℝ) (g : ℝ → ℝ) :
    IsMidpointConvexOn I g = ∀ x ∈ I, ∀ y ∈ I, g ((x + y) / 2) ≤ (g x + g y) / 2 :=
  rfl

/-- Pointwise characterization of `Real.IsMidpointConvexOn`. -/
@[simp, grind =]
theorem isMidpointConvexOn_iff {I : Set ℝ} {g : ℝ → ℝ} :
    IsMidpointConvexOn I g ↔ ∀ x ∈ I, ∀ y ∈ I, g ((x + y) / 2) ≤ (g x + g y) / 2 :=
  Iff.rfl

/-- Midpoint convexity is preserved by restricting to a subset `J ⊆ I`. -/
theorem IsMidpointConvexOn.subset {I J : Set ℝ} {g : ℝ → ℝ} (hg : IsMidpointConvexOn I g)
    (hJI : J ⊆ I) : IsMidpointConvexOn J g :=
  fun x hx y hy ↦ hg x (hJI hx) y (hJI hy)

/-- Pointwise sum of two midpoint-convex functions on `I` is midpoint-convex on `I`. -/
theorem IsMidpointConvexOn.add {I : Set ℝ} {f g : ℝ → ℝ} (hf : IsMidpointConvexOn I f)
    (hg : IsMidpointConvexOn I g) : IsMidpointConvexOn I (f + g) := by
  intro x hx y hy
  simp only [Pi.add_apply]
  linarith [hf x hx y hy, hg x hx y hy]

/-- Nonnegative scalar multiple `c • g` of a midpoint-convex function on `I` is midpoint-convex
on `I`. -/
theorem IsMidpointConvexOn.smul {I : Set ℝ} {c : ℝ} {g : ℝ → ℝ} (hc : 0 ≤ c)
    (hg : IsMidpointConvexOn I g) : IsMidpointConvexOn I (c • g) := by
  intro x hx y hy
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (hg x hx y hy) hc
  linarith

/-- Nonnegative constant multiple `x ↦ c * g x` of a midpoint-convex function on `I` is
midpoint-convex on `I`. -/
theorem IsMidpointConvexOn.const_mul {I : Set ℝ} {c : ℝ} {g : ℝ → ℝ} (hc : 0 ≤ c)
    (hg : IsMidpointConvexOn I g) : IsMidpointConvexOn I (fun x ↦ c * g x) :=
  hg.smul hc

/-- Constant functions are midpoint-convex on any set `I : Set ℝ`. -/
theorem isMidpointConvexOn_const (I : Set ℝ) (c : ℝ) : IsMidpointConvexOn I (fun _ ↦ c) := by
  intro _ _ _ _
  linarith

/-- Every additive homomorphism `A : ℝ →+ ℝ` is midpoint-convex on any set `I : Set ℝ`. -/
theorem isMidpointConvexOn_addMonoidHom (I : Set ℝ) (A : ℝ →+ ℝ) :
    IsMidpointConvexOn I A := by
  intro x _ y _
  have h2 : A ((x + y) / 2) + A ((x + y) / 2) = A x + A y := by
    rw [← map_add, add_halves, map_add]
  linarith

/-- The negation `x ↦ -(a * x + b)` of any affine function on `ℝ` is midpoint-convex on `I`. -/
theorem isMidpointConvexOn_neg_affine (I : Set ℝ) (a b : ℝ) :
    IsMidpointConvexOn I (fun x ↦ -(a * x + b)) := by
  intro x _ y _
  dsimp only
  linarith

/-- Subtracting an affine function `x ↦ a * x + b` preserves midpoint convexity on `I`. -/
theorem IsMidpointConvexOn.sub_affine {I : Set ℝ} {g : ℝ → ℝ} (hg : IsMidpointConvexOn I g)
    (a b : ℝ) : IsMidpointConvexOn I (fun x ↦ g x - (a * x + b)) := by
  intro x hx y hy
  have h := hg x hx y hy
  dsimp only at h ⊢
  linarith

/-- Every function convex over `ℝ` on `I : Set ℝ` is midpoint-convex on `I`. -/
theorem _root_.ConvexOn.isMidpointConvexOn {I : Set ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ I g) :
    IsMidpointConvexOn I g := by
  intro x hx y hy
  have h := hg.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at h
  have harg : (1 / 2 : ℝ) * x + 1 / 2 * y = (x + y) / 2 := by ring
  rw [harg] at h
  linarith

/-- Positive witness: `x ↦ x ^ 2` is midpoint-convex on `Set.univ`. -/
theorem isMidpointConvexOn_sq : IsMidpointConvexOn Set.univ (fun x : ℝ ↦ x ^ 2) := by
  intro x _ y _; dsimp only; nlinarith [sq_nonneg (x - y)]

/-- Positive witness: `x ↦ |x|` is midpoint-convex on `Set.univ`. -/
theorem isMidpointConvexOn_abs : IsMidpointConvexOn Set.univ abs := by
  intro x _ y _
  calc |(x + y) / 2| = |x + y| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    _ ≤ (|x| + |y|) / 2 := by gcongr; exact abs_add_le x y

/-- Negative witness: `x ↦ -(x ^ 2)` is not midpoint-convex on `Set.univ`. -/
theorem not_isMidpointConvexOn_neg_sq :
    ¬ IsMidpointConvexOn Set.univ (fun x : ℝ ↦ -(x ^ 2)) := by
  intro h
  have h02 := h 0 (Set.mem_univ 0) 2 (Set.mem_univ 2)
  norm_num at h02

/-- Positive witness on `[0, 1]`: `x ↦ -Real.sqrt x` is midpoint-convex on `Set.Icc 0 1`. -/
theorem isMidpointConvexOn_neg_sqrt_Icc :
    IsMidpointConvexOn (Set.Icc 0 1) (fun x : ℝ ↦ -Real.sqrt x) := by
  intro x hx y hy
  dsimp only
  have havg_nonneg : 0 ≤ (Real.sqrt x + Real.sqrt y) / 2 := by positivity
  suffices hle : (Real.sqrt x + Real.sqrt y) / 2 ≤ Real.sqrt ((x + y) / 2) by linarith
  rw [← Real.sqrt_sq havg_nonneg]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt hx.1, Real.sq_sqrt hy.1, sq_nonneg (Real.sqrt x - Real.sqrt y)]

end MidpointConvexBasic

section RationalCombinations

/-- The arithmetic mean of `m ≥ 1` points in a convex set `I : Set ℝ` belongs to `I`. -/
private lemma sum_div_mem_of_convex {I : Set ℝ} (hI : Convex ℝ I) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {z : Fin m → ℝ}, (∀ i, z i ∈ I) →
      (∑ i : Fin m, z i) / (m : ℝ) ∈ I
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, z, hz => by
      simpa only [Fin.sum_univ_one, Nat.cast_one, div_one] using hz 0
  | n + 2, _, z, hz => by
      let avg : ℝ := (∑ i : Fin (n + 1), z i.castSucc) / ((n + 1 : ℕ) : ℝ)
      have havg : avg ∈ I :=
        sum_div_mem_of_convex hI (by omega) (fun i ↦ hz i.castSucc)
      have hlast : z (Fin.last (n + 1)) ∈ I := hz (Fin.last (n + 1))
      have ha : 0 ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by positivity
      have hb : 0 ≤ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) := by positivity
      have hab : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) + 1 / ((n + 2 : ℕ) : ℝ) = 1 := by
        push_cast; field_simp; ring
      have hmem := hI havg hlast ha hb hab
      simp only [smul_eq_mul] at hmem
      have heq : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * avg +
          1 / ((n + 2 : ℕ) : ℝ) * z (Fin.last (n + 1)) =
          (∑ i : Fin (n + 2), z i) / ((n + 2 : ℕ) : ℝ) := by
        dsimp only [avg]
        conv_rhs => rw [Fin.sum_univ_castSucc]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn1, hn2]
      rwa [← heq]

/-- Doubling step for equal-weight Jensen: if the `m`-point equal-weight inequality holds on `I`,
then the `(m + m)`-point equal-weight inequality holds on `I`. -/
private lemma apply_sum_div_le_double {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg : IsMidpointConvexOn I g) {m : ℕ} (hm : 1 ≤ m)
    (ih : ∀ z : Fin m → ℝ, (∀ i, z i ∈ I) →
      g ((∑ i : Fin m, z i) / (m : ℝ)) ≤ (∑ i : Fin m, g (z i)) / (m : ℝ))
    (w : Fin (m + m) → ℝ) (hw : ∀ i, w i ∈ I) :
    g ((∑ i : Fin (m + m), w i) / ((m + m : ℕ) : ℝ)) ≤
      (∑ i : Fin (m + m), g (w i)) / ((m + m : ℕ) : ℝ) := by
  let w₁ : Fin m → ℝ := fun i ↦ w (Fin.castAdd m i)
  let w₂ : Fin m → ℝ := fun i ↦ w (Fin.natAdd m i)
  have hu : (∑ i : Fin m, w₁ i) / (m : ℝ) ∈ I :=
    sum_div_mem_of_convex hI hm (fun i ↦ hw (Fin.castAdd m i))
  have hv : (∑ i : Fin m, w₂ i) / (m : ℝ) ∈ I :=
    sum_div_mem_of_convex hI hm (fun i ↦ hw (Fin.natAdd m i))
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit_in : (∑ i : Fin (m + m), w i) / ((m + m : ℕ) : ℝ) =
      ((∑ i : Fin m, w₁ i) / (m : ℝ) + (∑ i : Fin m, w₂ i) / (m : ℝ)) / 2 := by
    rw [Fin.sum_univ_add, Nat.cast_add]; dsimp only [w₁, w₂]; field_simp [hm0]; ring
  have hsplit_out :
      ((∑ i : Fin m, g (w₁ i)) / (m : ℝ) + (∑ i : Fin m, g (w₂ i)) / (m : ℝ)) / 2 =
        (∑ i : Fin (m + m), g (w i)) / ((m + m : ℕ) : ℝ) := by
    rw [Fin.sum_univ_add, Nat.cast_add]; dsimp only [w₁, w₂]; field_simp [hm0]; ring
  rw [hsplit_in, ← hsplit_out]
  linarith [hg _ hu _ hv, ih w₁ (fun i ↦ hw (Fin.castAdd m i)),
    ih w₂ (fun i ↦ hw (Fin.natAdd m i))]

/-- Iterated additive doubling `1, 2, 4, 8, ...` so
`dyadicSize (k + 1) = dyadicSize k + dyadicSize k` holds definitionally. -/
private abbrev dyadicSize : ℕ → ℕ
  | 0 => 1
  | k + 1 => dyadicSize k + dyadicSize k

private lemma one_le_dyadicSize (k : ℕ) : 1 ≤ dyadicSize k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => change 1 ≤ dyadicSize k + dyadicSize k; omega

private lemma le_dyadicSize (k : ℕ) : k ≤ dyadicSize k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have h1 := one_le_dyadicSize k
      change k + 1 ≤ dyadicSize k + dyadicSize k; omega

/-- Equal-weight Jensen inequality along `dyadicSize k`. -/
private lemma apply_sum_div_dyadicSize_le {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hg : IsMidpointConvexOn I g) (k : ℕ) :
    ∀ z : Fin (dyadicSize k) → ℝ, (∀ i, z i ∈ I) →
      g ((∑ i : Fin (dyadicSize k), z i) / ((dyadicSize k : ℕ) : ℝ)) ≤
        (∑ i : Fin (dyadicSize k), g (z i)) / ((dyadicSize k : ℕ) : ℝ) := by
  induction k with
  | zero =>
      intro z _
      simp only [dyadicSize, Fin.sum_univ_one, Nat.cast_one, div_one, le_refl]
  | succ k ih => exact apply_sum_div_le_double hI hg (one_le_dyadicSize k) ih

/-- Cauchy backward descent step `(m + 1) → m` (`1 ≤ m`) for equal-weight Jensen. -/
private lemma apply_sum_div_le_pred {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    {m : ℕ} (hm : 1 ≤ m)
    (hsucc : ∀ w : Fin (m + 1) → ℝ, (∀ i, w i ∈ I) →
      g ((∑ i : Fin (m + 1), w i) / ((m + 1 : ℕ) : ℝ)) ≤
        (∑ i : Fin (m + 1), g (w i)) / ((m + 1 : ℕ) : ℝ))
    (z : Fin m → ℝ) (hz : ∀ i, z i ∈ I) :
    g ((∑ i : Fin m, z i) / (m : ℝ)) ≤ (∑ i : Fin m, g (z i)) / (m : ℝ) := by
  let avg : ℝ := (∑ i : Fin m, z i) / (m : ℝ)
  have havg_mem : avg ∈ I := sum_div_mem_of_convex hI hm hz
  let w : Fin (m + 1) → ℝ := Fin.snoc z avg
  have hw : ∀ i, w i ∈ I := Fin.lastCases (by simpa only [w, Fin.snoc_last] using havg_mem)
    (fun i ↦ by simpa only [w, Fin.snoc_castSucc] using hz i)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_avg : (∑ i : Fin (m + 1), w i) / ((m + 1 : ℕ) : ℝ) = avg := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_add, Nat.cast_one]
    dsimp only [avg]
    field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
  have hstep := hsucc w hw
  rw [hw_avg, Fin.sum_univ_castSucc] at hstep
  simp only [w, Fin.snoc_castSucc, Fin.snoc_last] at hstep
  have hmul := (le_div_iff₀ hm1_pos).mp hstep
  push_cast at hmul
  exact (le_div_iff₀ hm_pos).mpr (by linarith)

/-- Iterated Cauchy descent `(m + d) → m` (`1 ≤ m`). -/
private lemma apply_sum_div_le_of_add {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) :
    ∀ d : ℕ,
      (∀ w : Fin (m + d) → ℝ, (∀ i, w i ∈ I) →
        g ((∑ i : Fin (m + d), w i) / ((m + d : ℕ) : ℝ)) ≤
          (∑ i : Fin (m + d), g (w i)) / ((m + d : ℕ) : ℝ)) →
      ∀ z : Fin m → ℝ, (∀ i, z i ∈ I) →
        g ((∑ i : Fin m, z i) / (m : ℝ)) ≤ (∑ i : Fin m, g (z i)) / (m : ℝ)
  | 0, h0 => h0
  | d + 1, hd =>
      apply_sum_div_le_of_add hI hm d (apply_sum_div_le_pred hI (by omega : 1 ≤ m + d) hd)

/-- **Cauchy equal-weight finite Jensen inequality**: if `I : Set ℝ` is convex and `g` is
midpoint-convex on `I`, then `g ((∑ i, z i) / m) ≤ (∑ i, g (z i)) / m` for every `m ≥ 1` and
every `z : Fin m → ℝ` taking values in `I`. -/
theorem IsMidpointConvexOn.apply_sum_div_le {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsMidpointConvexOn I g) (hI : Convex ℝ I) {m : ℕ} (hm : 1 ≤ m)
    {z : Fin m → ℝ} (hz : ∀ i, z i ∈ I) :
    g ((∑ i : Fin m, z i) / (m : ℝ)) ≤ (∑ i : Fin m, g (z i)) / (m : ℝ) := by
  let d : ℕ := dyadicSize m - m
  have hmd : m + d = dyadicSize m := Nat.add_sub_of_le (le_dyadicSize m)
  have hdyad : ∀ w : Fin (m + d) → ℝ, (∀ i, w i ∈ I) →
      g ((∑ i : Fin (m + d), w i) / ((m + d : ℕ) : ℝ)) ≤
        (∑ i : Fin (m + d), g (w i)) / ((m + d : ℕ) : ℝ) := by
    rw [hmd]; exact apply_sum_div_dyadicSize_le hI hg m
  exact apply_sum_div_le_of_add hI hm d hdyad z hz

/-- Sum of `a` copies of `v` followed by `m - a` copies of `u` over `Fin m`. -/
private lemma sum_fin_ite_lt (u v : ℝ) :
    ∀ {m a : ℕ}, a ≤ m →
      (∑ i : Fin m, if (i : ℕ) < a then v else u) =
        ((m - a : ℕ) : ℝ) * u + (a : ℝ) * v
  | 0, a, ha => by obtain rfl : a = 0 := Nat.eq_zero_of_le_zero ha; simp
  | m + 1, a, ha => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rcases Nat.of_le_succ ha with hle | rfl
      · have hnot : ¬ m < a := Nat.not_lt.mpr hle
        simp only [hnot, ↓reduceIte]
        rw [sum_fin_ite_lt u v hle, Nat.succ_sub hle]; push_cast; ring
      · have hall : (∑ i : Fin m, if (i : ℕ) < m + 1 then v else u) = (m : ℝ) * v := by
          have hcongr : (fun i : Fin m ↦ if (i : ℕ) < m + 1 then v else u) = fun _ ↦ v := by
            ext i; simp only [Nat.lt_succ_of_lt i.isLt, ↓reduceIte]
          rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [hall, Nat.lt_succ_self m, ↓reduceIte, Nat.sub_self]; push_cast; ring

/-- **Cauchy rational convex-combination inequality**: if `I : Set ℝ` is convex and `g : ℝ → ℝ`
is midpoint-convex on `I`, then `g ((1 - q) * x + q * y) ≤ (1 - q) * g x + q * g y` for all
`x ∈ I`, `y ∈ I`, and `q : ℚ` with `0 ≤ q` and `q ≤ 1`. -/
theorem IsMidpointConvexOn.apply_rat_combo_le {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsMidpointConvexOn I g) (hI : Convex ℝ I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    g ((1 - (q : ℝ)) * x + (q : ℝ) * y) ≤ (1 - (q : ℝ)) * g x + (q : ℝ) * g y := by
  let m : ℕ := q.den
  have hm_pos : 0 < m := q.pos
  let a : ℕ := q.num.toNat
  have ha_coe : (a : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
  have ha_le : a ≤ m := by
    have hle_z : q.num ≤ (m : ℤ) := by simpa [m] using (Rat.le_iff q 1).mp hq1
    omega
  have hq_eq : (q : ℝ) = (a : ℝ) / (m : ℝ) := by rw [Rat.cast_def, ← ha_coe]; simp [m]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have h1q_eq : 1 - (q : ℝ) = ((m - a : ℕ) : ℝ) / (m : ℝ) := by
    rw [hq_eq, Nat.cast_sub ha_le]; field_simp [hm_ne]
  let z : Fin m → ℝ := fun i ↦ if (i : ℕ) < a then y else x
  have hz : ∀ i, z i ∈ I := fun i ↦ by dsimp only [z]; split_ifs <;> assumption
  have hjensen := hg.apply_sum_div_le hI hm_pos hz
  have hsum_in : (∑ i : Fin m, z i) / (m : ℝ) = (1 - (q : ℝ)) * x + (q : ℝ) * y := by
    dsimp only [z]; rw [sum_fin_ite_lt x y ha_le, h1q_eq, hq_eq]; field_simp [hm_ne]
  have hsum_out : (∑ i : Fin m, g (z i)) / (m : ℝ) = (1 - (q : ℝ)) * g x + (q : ℝ) * g y := by
    have hg_ite : (fun i : Fin m ↦ g (z i)) = fun i : Fin m ↦ if (i : ℕ) < a then g y else g x := by
      ext i; dsimp only [z]; split_ifs <;> rfl
    rw [hg_ite, sum_fin_ite_lt (g x) (g y) ha_le, h1q_eq, hq_eq]; field_simp [hm_ne]
  rwa [hsum_in, hsum_out] at hjensen

end RationalCombinations

section RatHahnBanach

/-- One-dimensional extension step for the `ℚ`-linear Hahn–Banach theorem into `ℝ`. -/
private lemma ratLinear_extension_step {E : Type*} [AddCommGroup E] [Module ℚ E]
    (p : E →ₗ.[ℚ] ℝ) (P : E → ℝ)
    (hP_hom : ∀ q : ℚ, 0 < q → ∀ x : E, P (q • x) = (q : ℝ) * P x)
    (hP_add : ∀ x y : E, P (x + y) ≤ P x + P y)
    (hp : ∀ w : p.domain, p w ≤ P w) (hdom : p.domain ≠ ⊤) :
    ∃ p' : E →ₗ.[ℚ] ℝ, p < p' ∧ ∀ z : p'.domain, p' z ≤ P z := by
  obtain ⟨v, -, hv⟩ : ∃ v ∈ (⊤ : Submodule ℚ E), v ∉ p.domain :=
    IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hdom)
  have h_gap : ∀ w₁ w₂ : p.domain, p w₁ - P ((w₁ : E) - v) ≤ P ((w₂ : E) + v) - p w₂ := by
    intro w₁ w₂
    have hsum : p w₁ + p w₂ ≤ P ((w₁ : E) + (w₂ : E)) := by
      rw [← p.map_add]
      exact hp (w₁ + w₂)
    have hsplit : (w₁ : E) + (w₂ : E) = ((w₁ : E) - v) + ((w₂ : E) + v) := by abel
    have hsubadd : P ((w₁ : E) + (w₂ : E)) ≤ P ((w₁ : E) - v) + P ((w₂ : E) + v) := by
      rw [hsplit]
      exact hP_add _ _
    linarith
  let S : Set ℝ := Set.range (fun w₁ : p.domain ↦ p w₁ - P ((w₁ : E) - v))
  have hS_ne : S.Nonempty := ⟨p 0 - P ((0 : E) - v), ⟨0, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨P ((0 : E) + v) - p 0, by
    rintro _ ⟨w₁, rfl⟩
    exact h_gap w₁ 0⟩
  let c : ℝ := sSup S
  have hc_low : ∀ w₁ : p.domain, p w₁ - P ((w₁ : E) - v) ≤ c :=
    fun w₁ ↦ le_csSup hS_bdd ⟨w₁, rfl⟩
  have hc_high : ∀ w₂ : p.domain, c ≤ P ((w₂ : E) + v) - p w₂ :=
    fun w₂ ↦ csSup_le hS_ne (by rintro _ ⟨w₁, rfl⟩; exact h_gap w₁ w₂)
  refine ⟨p.supSpanSingleton v c hv, ?_, ?_⟩
  · refine lt_iff_le_not_ge.mpr ⟨p.left_le_sup _ _, fun H ↦ ?_⟩
    have Hdom := LinearPMap.domain_mono.monotone H
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, Submodule.span_le,
      Set.singleton_subset_iff] at Hdom
    exact hv Hdom.2
  · rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.mp hz with ⟨w, hw, y', hy', rfl⟩
    rcases Submodule.mem_span_singleton.mp hy' with ⟨q, rfl⟩
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hw]
    simp only [RingHom.id_apply, Rat.smul_def]
    rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
    · let r : ℚ := -q
      have hr_pos : 0 < r := neg_pos.mpr hq_neg
      have hrR_pos : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr_pos
      let w₁ : p.domain := r⁻¹ • ⟨w, hw⟩
      have h1 := hc_low w₁
      have h1' : p w₁ - c ≤ P (r⁻¹ • w - v) := by
        simpa [w₁] using sub_le_iff_le_add.mp (by linarith : p w₁ - c ≤ P ((w₁ : E) - v) + 0)
      have hmul := mul_le_mul_of_nonneg_left h1' hrR_pos.le
      have hLHS : (r : ℝ) * (p w₁ - c) = p ⟨w, hw⟩ + (q : ℝ) * c := by
        have hp_smul : (r : ℝ) * p w₁ = p ⟨w, hw⟩ := by
          have := p.map_smul r w₁
          simp only [Rat.smul_def, w₁, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul] at this
          exact this.symm
        have hrq : (r : ℝ) = -(q : ℝ) := by simp [r]
        rw [mul_sub, hp_smul, hrq]; ring
      have hRHS : (r : ℝ) * P (r⁻¹ • w - v) = P (w + q • v) := by
        rw [← hP_hom r hr_pos (r⁻¹ • w - v), smul_sub, smul_smul,
          mul_inv_cancel₀ hr_pos.ne', one_smul]
        simp only [r, neg_smul, sub_neg_eq_add]
      linarith
    · simp only [Rat.cast_zero, zero_mul, add_zero, zero_smul]
      exact hp ⟨w, hw⟩
    · have hqR_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq_pos
      let w₂ : p.domain := q⁻¹ • ⟨w, hw⟩
      have h2 := hc_high w₂
      have h2' : p w₂ + c ≤ P (q⁻¹ • w + v) := by
        have : c ≤ P (q⁻¹ • w + v) - p w₂ := by simpa [w₂] using h2
        linarith
      have hmul := mul_le_mul_of_nonneg_left h2' hqR_pos.le
      have hLHS : (q : ℝ) * (p w₂ + c) = p ⟨w, hw⟩ + (q : ℝ) * c := by
        have hp_smul : (q : ℝ) * p w₂ = p ⟨w, hw⟩ := by
          have := p.map_smul q w₂
          simp only [Rat.smul_def, w₂, smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul] at this
          exact this.symm
        rw [mul_add, hp_smul]
      have hRHS : (q : ℝ) * P (q⁻¹ • w + v) = P (w + q • v) := by
        rw [← hP_hom q hq_pos (q⁻¹ • w + v), smul_add, smul_smul,
          mul_inv_cancel₀ hq_pos.ne', one_smul]
      linarith

/-- **Rational Hahn–Banach extension theorem into `ℝ`**: given a `ℚ`-vector space `E`, a
`ℚ`-subspace `W : Submodule ℚ E`, a positively `ℚ`-homogeneous subadditive gauge `P : E → ℝ`,
and a `ℚ`-linear functional `f : W →ₗ[ℚ] ℝ` satisfying `f w ≤ P w` on `W`, there exists a global
`ℚ`-linear functional `L : E →ₗ[ℚ] ℝ` extending `f` and satisfying `L x ≤ P x` for all `x : E`. -/
theorem exists_ratLinear_extension_of_le_sublinear {E : Type*} [AddCommGroup E] [Module ℚ E]
    {W : Submodule ℚ E} (f : W →ₗ[ℚ] ℝ) (P : E → ℝ)
    (hP_hom : ∀ q : ℚ, 0 < q → ∀ x : E, P (q • x) = (q : ℝ) * P x)
    (hP_add : ∀ x y : E, P (x + y) ≤ P x + P y)
    (hf : ∀ w : W, f w ≤ P w) :
    ∃ L : E →ₗ[ℚ] ℝ, (∀ w : W, L w = f w) ∧ ∀ x : E, L x ≤ P x := by
  let p₀ : E →ₗ.[ℚ] ℝ := ⟨W, f⟩
  let C : Set (E →ₗ.[ℚ] ℝ) := {p | ∀ x : p.domain, p x ≤ P x}
  have hp₀C : p₀ ∈ C := hf
  have hchain : ∀ c ⊆ C, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ C, ∀ z ∈ c, z ≤ ub := by
    intro c hcC hch y hy
    have hc_ne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := hch.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ hz ↦ LinearPMap.le_sSup hcd hz⟩
    rintro ⟨x, hx⟩
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.mpr (hcd.mono LinearPMap.domain_mono.monotone)
    obtain ⟨_, ⟨q, hqc, rfl⟩, hqx⟩ := (Submodule.mem_sSup_of_directed (hc_ne.image _) hdir).mp hx
    have hq_le : q ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup hcd hqc
    have heq : LinearPMap.sSup c hcd ⟨x, hx⟩ = q ⟨x, hqx⟩ := (hq_le.2 rfl).symm
    rw [heq]
    exact hcC hqc ⟨x, hqx⟩
  obtain ⟨q, hp₀q, hqC, hq_max⟩ := zorn_le_nonempty₀ C hchain p₀ hp₀C
  have hq_top : q.domain = ⊤ := by
    by_contra hne
    obtain ⟨q', hqq', hq'C⟩ := ratLinear_extension_step q P hP_hom hP_add hqC hne
    exact hqq'.ne' ((hq_max hq'C hqq'.le).antisymm hqq'.le)
  rcases q with ⟨q_dom, q_fun⟩
  subst hq_top
  refine ⟨q_fun.comp (LinearMap.id.codRestrict ⊤ (fun _ ↦ trivial)), ?_, ?_⟩
  · intro w
    exact (hp₀q.2 rfl).symm
  · intro x
    exact hqC ⟨x, trivial⟩

end RatHahnBanach

section AdditiveSubgradients

/-- Monotonicity of positive rational difference quotients of a centered midpoint-convex function
on a convex neighborhood of `0`. -/
private lemma rat_slope_mono_at_zero {I₀ : Set ℝ} (hI₀ : Convex ℝ I₀) (h0_mem : (0 : ℝ) ∈ I₀)
    {f₀ : ℝ → ℝ} (hf₀ : IsMidpointConvexOn I₀ f₀) (hf₀_zero : f₀ 0 = 0) {v : ℝ}
    {r₁ r₂ : ℚ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂_mem : (r₂ : ℝ) * v ∈ I₀) :
    (r₁ : ℝ) * v ∈ I₀ ∧ f₀ ((r₁ : ℝ) * v) / (r₁ : ℝ) ≤ f₀ ((r₂ : ℝ) * v) / (r₂ : ℝ) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  let q : ℚ := r₁ / r₂
  have hq0 : 0 ≤ q := div_nonneg hr₁.le hr₂.le
  have hq1 : q ≤ 1 := (div_le_one hr₂).mpr hr₁₂
  have hr₁R : (0 : ℝ) < (r₁ : ℝ) := Rat.cast_pos.mpr hr₁
  have hr₂R : (0 : ℝ) < (r₂ : ℝ) := Rat.cast_pos.mpr hr₂
  have hcombo : (1 - (q : ℝ)) * (0 : ℝ) + (q : ℝ) * ((r₂ : ℝ) * v) = (r₁ : ℝ) * v := by
    dsimp only [q]; push_cast; field_simp [hr₂R.ne']; ring
  have hr₁_mem : (r₁ : ℝ) * v ∈ I₀ := by
    have hq0R : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
    have hq1R : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
    have hmem := hI₀ h0_mem hr₂_mem (sub_nonneg.mpr hq1R) hq0R (sub_add_cancel 1 _)
    simpa only [smul_eq_mul, hcombo] using hmem
  refine ⟨hr₁_mem, ?_⟩
  have hrat := hf₀.apply_rat_combo_le hI₀ h0_mem hr₂_mem hq0 hq1
  rw [hcombo, hf₀_zero, mul_zero, zero_add] at hrat
  have hq_cast : (q : ℝ) = (r₁ : ℝ) / (r₂ : ℝ) := by simp [q]
  rw [hq_cast] at hrat
  rw [div_le_iff₀ hr₁R]
  calc f₀ ((r₁ : ℝ) * v) ≤ (r₁ : ℝ) / (r₂ : ℝ) * f₀ ((r₂ : ℝ) * v) := hrat
    _ = f₀ ((r₂ : ℝ) * v) / (r₂ : ℝ) * (r₁ : ℝ) := by ring

/-- Lower bound on positive rational difference quotients from a negative rational step inside
`I₀`. -/
private lemma neg_rat_slope_le_pos_rat_slope {I₀ : Set ℝ} (hI₀ : Convex ℝ I₀)
    {f₀ : ℝ → ℝ} (hf₀ : IsMidpointConvexOn I₀ f₀) (hf₀_zero : f₀ 0 = 0) {v : ℝ}
    {r₀ r : ℚ} (hr₀ : 0 < r₀) (hr₀_mem : -(r₀ : ℝ) * v ∈ I₀)
    (hr : 0 < r) (hr_mem : (r : ℝ) * v ∈ I₀) :
    -(f₀ (-(r₀ : ℝ) * v) / (r₀ : ℝ)) ≤ f₀ ((r : ℝ) * v) / (r : ℝ) := by
  have hsum_pos : 0 < r + r₀ := add_pos hr hr₀
  let q : ℚ := r₀ / (r + r₀)
  have hq0 : 0 ≤ q := div_nonneg hr₀.le hsum_pos.le
  have hq1 : q ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
  have hr₀R : (0 : ℝ) < (r₀ : ℝ) := Rat.cast_pos.mpr hr₀
  have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hsumR : (0 : ℝ) < (r : ℝ) + (r₀ : ℝ) := add_pos hrR hr₀R
  have hcombo : (1 - (q : ℝ)) * (-(r₀ : ℝ) * v) + (q : ℝ) * ((r : ℝ) * v) = 0 := by
    dsimp only [q]; push_cast; field_simp [hsumR.ne']; ring
  have hrat := hf₀.apply_rat_combo_le hI₀ hr₀_mem hr_mem hq0 hq1
  rw [hcombo, hf₀_zero] at hrat
  have hq_cast : (q : ℝ) = (r₀ : ℝ) / ((r : ℝ) + (r₀ : ℝ)) := by simp [q]
  have h1q_cast : 1 - (q : ℝ) = (r : ℝ) / ((r : ℝ) + (r₀ : ℝ)) := by
    rw [hq_cast]; field_simp [hsumR.ne']; ring
  rw [h1q_cast, hq_cast] at hrat
  have hmul := mul_le_mul_of_nonneg_left hrat (div_nonneg hsumR.le (mul_pos hrR hr₀R).le)
  have hsimp : ((r : ℝ) + (r₀ : ℝ)) / ((r : ℝ) * (r₀ : ℝ)) *
      ((r : ℝ) / ((r : ℝ) + (r₀ : ℝ)) * f₀ (-(r₀ : ℝ) * v) +
        (r₀ : ℝ) / ((r : ℝ) + (r₀ : ℝ)) * f₀ ((r : ℝ) * v)) =
      f₀ (-(r₀ : ℝ) * v) / (r₀ : ℝ) + f₀ ((r : ℝ) * v) / (r : ℝ) := by
    field_simp [hrR.ne', hr₀R.ne', hsumR.ne']
  rw [mul_zero, hsimp] at hmul
  linarith

/-- **Rodé / Hahn–Banach existence of additive subgradients at interior points**: if `I : Set ℝ`
is convex, `g : ℝ → ℝ` is midpoint-convex on `I`, and `p ∈ interior I`, then there exists an
additive homomorphism `A : ℝ →+ ℝ` such that `g p + A (y - p) ≤ g y` for all `y ∈ I` (including
boundary endpoints of `I`). -/
theorem IsMidpointConvexOn.exists_addMonoidHom_subgradient_of_mem_interior {I : Set ℝ} {g : ℝ → ℝ}
    (hg : IsMidpointConvexOn I g) (hI : Convex ℝ I) {p : ℝ} (hp : p ∈ interior I) :
    ∃ A : ℝ →+ ℝ, ∀ y ∈ I, g p + A (y - p) ≤ g y := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let I₀ : Set ℝ := (fun u ↦ p + u) ⁻¹' I
  have hI₀ : Convex ℝ I₀ := hI.translate_preimage_right p
  have hball₀ : ∀ u : ℝ, |u| < δ → u ∈ I₀ := fun u hu ↦ by
    apply hball; rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]; exact hu
  have h0_mem : (0 : ℝ) ∈ I₀ := hball₀ 0 (by simpa only [abs_zero] using hδ)
  let f₀ : ℝ → ℝ := fun u ↦ g (p + u) - g p
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
  have hf₀ : IsMidpointConvexOn I₀ f₀ := fun u hu v hv ↦ by
    have hmid := hg (p + u) hu (p + v) hv
    have hpuv : p + (u + v) / 2 = (p + u + (p + v)) / 2 := by ring
    dsimp only [f₀]; rw [hpuv]; linarith
  let S : ℝ → Set ℝ := fun v ↦
    {y : ℝ | ∃ r : ℚ, 0 < r ∧ (r : ℝ) * v ∈ I₀ ∧ y = f₀ ((r : ℝ) * v) / (r : ℝ)}
  have hex_small : ∀ v : ℝ, ∃ r : ℚ, 0 < r ∧ (r : ℝ) * v ∈ I₀ ∧ -(r : ℝ) * v ∈ I₀ := fun v ↦ by
    obtain ⟨r, hr0, hrub⟩ := exists_rat_btwn (div_pos hδ (by positivity : 0 < |v| + 1))
    have hr_pos : 0 < r := by exact_mod_cast hr0
    have habs : |(r : ℝ) * v| < δ := by
      rw [abs_mul, abs_of_pos (Rat.cast_pos.mpr hr_pos)]
      calc (r : ℝ) * |v| ≤ (r : ℝ) * (|v| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (Rat.cast_pos.mpr hr_pos).le
        _ < δ := (lt_div_iff₀ (by positivity)).mp hrub
    exact ⟨r, hr_pos, hball₀ _ habs, hball₀ _ (by simpa only [neg_mul, abs_neg] using habs)⟩
  have hS_ne : ∀ v : ℝ, (S v).Nonempty := fun v ↦
    let ⟨r, hr, hrv, _⟩ := hex_small v; ⟨f₀ ((r : ℝ) * v) / (r : ℝ), r, hr, hrv, rfl⟩
  have hS_bdd : ∀ v : ℝ, BddBelow (S v) := fun v ↦ by
    obtain ⟨r₀, hr₀, -, hnr₀⟩ := hex_small v
    refine ⟨-(f₀ (-(r₀ : ℝ) * v) / (r₀ : ℝ)), ?_⟩
    rintro _ ⟨r, hr, hrv, rfl⟩
    exact neg_rat_slope_le_pos_rat_slope hI₀ hf₀ hf₀_zero hr₀ hnr₀ hr hrv
  let P : ℝ → ℝ := fun v ↦ sInf (S v)
  have hP_zero : P 0 = 0 := le_antisymm
    (csInf_le (hS_bdd 0) ⟨1, one_pos, by simpa using h0_mem, by simp [hf₀_zero]⟩)
    (le_csInf (hS_ne 0) (by rintro _ ⟨r, _, _, rfl⟩; simp [hf₀_zero]))
  have hP_le_f₀ : ∀ u ∈ I₀, P u ≤ f₀ u := fun u hu ↦
    csInf_le (hS_bdd u) ⟨1, one_pos, by simpa using hu, by simp⟩
  have hP_hom_le : ∀ q : ℚ, 0 < q → ∀ v : ℝ, P ((q : ℝ) * v) ≤ (q : ℝ) * P v := by
    intro q hq v
    have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    rw [mul_comm (q : ℝ) (P v), ← div_le_iff₀ hqR]
    refine le_csInf (hS_ne v) ?_
    rintro _ ⟨s, hs, hsv, rfl⟩
    let r : ℚ := s / q
    have hr : 0 < r := div_pos hs hq
    have hrv : (r : ℝ) * ((q : ℝ) * v) = (s : ℝ) * v := by
      dsimp only [r]; push_cast; field_simp [hqR.ne']
    have hmemS : f₀ ((r : ℝ) * ((q : ℝ) * v)) / (r : ℝ) ∈ S ((q : ℝ) * v) :=
      ⟨r, hr, hrv ▸ hsv, rfl⟩
    have hle := csInf_le (hS_bdd ((q : ℝ) * v)) hmemS
    rw [div_le_iff₀ hqR]
    calc P ((q : ℝ) * v) ≤ f₀ ((r : ℝ) * ((q : ℝ) * v)) / (r : ℝ) := hle
      _ = f₀ ((s : ℝ) * v) / (s : ℝ) * (q : ℝ) := by
          rw [hrv]; dsimp only [r]; push_cast; field_simp [hqR.ne', (Rat.cast_pos.mpr hs).ne']
  have hP_hom : ∀ q : ℚ, 0 < q → ∀ v : ℝ, P (q • v) = (q : ℝ) * P v := by
    intro q hq v
    rw [Rat.smul_def]
    apply le_antisymm (hP_hom_le q hq v)
    have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    have hinv := hP_hom_le q⁻¹ (inv_pos.mpr hq) ((q : ℝ) * v)
    have hcancel : ((q⁻¹ : ℚ) : ℝ) * ((q : ℝ) * v) = v := by
      push_cast; field_simp [hqR.ne']
    rw [hcancel, Rat.cast_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv hqR.le
    calc (q : ℝ) * P v ≤ (q : ℝ) * ((q : ℝ)⁻¹ * P ((q : ℝ) * v)) := hmul
      _ = P ((q : ℝ) * v) := by field_simp [hqR.ne']
  have hP_add : ∀ u v : ℝ, P (u + v) ≤ P u + P v := by
    intro u v
    suffices hpair : ∀ y₁ ∈ S u, ∀ y₂ ∈ S v, P (u + v) ≤ y₁ + y₂ by
      have h1 : ∀ y₁ ∈ S u, P (u + v) - y₁ ≤ P v := fun y₁ hy₁ ↦
        le_csInf (hS_ne v) fun y₂ hy₂ ↦ by linarith [hpair y₁ hy₁ y₂ hy₂]
      have h2 : P (u + v) - P v ≤ P u :=
        le_csInf (hS_ne u) fun y₁ hy₁ ↦ by linarith [h1 y₁ hy₁]
      linarith
    rintro _ ⟨r₁, hr₁, hr₁u, rfl⟩ _ ⟨r₂, hr₂, hr₂v, rfl⟩
    let r : ℚ := min r₁ r₂ / 2
    have hr : 0 < r := div_pos (lt_min hr₁ hr₂) two_pos
    have h2r : 0 < 2 * r := mul_pos two_pos hr
    have h2r_le₁ : 2 * r ≤ r₁ := by dsimp only [r]; linarith [min_le_left r₁ r₂]
    have h2r_le₂ : 2 * r ≤ r₂ := by dsimp only [r]; linarith [min_le_right r₁ r₂]
    obtain ⟨hu2, hslope₁⟩ := rat_slope_mono_at_zero hI₀ h0_mem hf₀ hf₀_zero h2r h2r_le₁ hr₁u
    obtain ⟨hv2, hslope₂⟩ := rat_slope_mono_at_zero hI₀ h0_mem hf₀ hf₀_zero h2r h2r_le₂ hr₂v
    have hmid_eq : (r : ℝ) * (u + v) = (((2 * r : ℚ) : ℝ) * u + ((2 * r : ℚ) : ℝ) * v) / 2 := by
      push_cast; ring
    have hruv_mem : (r : ℝ) * (u + v) ∈ I₀ := by
      rw [hmid_eq]
      have h := hI₀ hu2 hv2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (by norm_num)
      simpa only [smul_eq_mul, (by ring : 1 / 2 * (((2 * r : ℚ) : ℝ) * u) +
        1 / 2 * (((2 * r : ℚ) : ℝ) * v) =
        (((2 * r : ℚ) : ℝ) * u + ((2 * r : ℚ) : ℝ) * v) / 2)] using h
    have hf₀_mid : f₀ ((r : ℝ) * (u + v)) ≤
        (f₀ (((2 * r : ℚ) : ℝ) * u) + f₀ (((2 * r : ℚ) : ℝ) * v)) / 2 := by
      rw [hmid_eq]; exact hf₀ _ hu2 _ hv2
    have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
    have hquot : f₀ ((r : ℝ) * (u + v)) / (r : ℝ) ≤
        f₀ (((2 * r : ℚ) : ℝ) * u) / ((2 * r : ℚ) : ℝ) +
          f₀ (((2 * r : ℚ) : ℝ) * v) / ((2 * r : ℚ) : ℝ) := by
      rw [div_le_iff₀ hrR]
      calc f₀ ((r : ℝ) * (u + v))
          ≤ (f₀ (((2 * r : ℚ) : ℝ) * u) + f₀ (((2 * r : ℚ) : ℝ) * v)) / 2 := hf₀_mid
        _ = (f₀ (((2 * r : ℚ) : ℝ) * u) / ((2 * r : ℚ) : ℝ) +
              f₀ (((2 * r : ℚ) : ℝ) * v) / ((2 * r : ℚ) : ℝ)) * (r : ℝ) := by
            push_cast; field_simp [hrR.ne']
    linarith [csInf_le (hS_bdd (u + v)) ⟨r, hr, hruv_mem, rfl⟩]
  obtain ⟨L, -, hLP⟩ := exists_ratLinear_extension_of_le_sublinear
    (0 : (⊥ : Submodule ℚ ℝ) →ₗ[ℚ] ℝ) P hP_hom hP_add
    (fun w ↦ by
      have hw0 : (w : ℝ) = 0 := (Submodule.mem_bot ℚ).mp w.2
      rw [LinearMap.zero_apply, hw0, hP_zero])
  refine ⟨L.toAddMonoidHom, fun y hy ↦ ?_⟩
  have hy₀ : y - p ∈ I₀ := by change p + (y - p) ∈ I; simpa only [add_sub_cancel] using hy
  have hf₀_val : f₀ (y - p) = g y - g p := by dsimp only [f₀]; rw [add_sub_cancel]
  change g p + L (y - p) ≤ g y
  linarith [hLP (y - p), hP_le_f₀ (y - p) hy₀]

/-- **Boundary sharpness for additive subgradients**: although `x ↦ -Real.sqrt x` is
midpoint-convex on `Set.Icc 0 1`, there is no additive homomorphism `A : ℝ →+ ℝ` (even
discontinuous) satisfying `-Real.sqrt 0 + A (y - 0) ≤ -Real.sqrt y` for all `y ∈ Set.Icc 0 1`. -/
theorem not_exists_addMonoidHom_subgradient_neg_sqrt_zero :
    ¬ ∃ A : ℝ →+ ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      -Real.sqrt 0 + A (y - 0) ≤ -Real.sqrt y := by
  rintro ⟨A, hA⟩
  have hlin : ∀ x : ℝ, A x = A 1 * x := by
    refine A.eq_mul_of_bddAbove_on_open isOpen_Ioo (Set.nonempty_Ioo.mpr zero_lt_one) ⟨0, ?_⟩
    intro y hy
    have h := hA y ⟨hy.1.le, hy.2.le⟩
    simp only [Real.sqrt_zero, neg_zero, zero_add, sub_zero] at h
    exact h.trans (neg_nonpos.mpr (Real.sqrt_nonneg y))
  let s : ℝ := |A 1| + 2
  have hs_pos : 0 < s := by positivity
  have hs_gt1 : 1 ≤ s := by dsimp only [s]; linarith [abs_nonneg (A 1)]
  let y : ℝ := 1 / s ^ 2
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (sq_pos_of_pos hs_pos)).mpr (by nlinarith)⟩
  have hineq := hA y hy_mem
  simp only [Real.sqrt_zero, neg_zero, zero_add, sub_zero, hlin y] at hineq
  have hsqrt_y : Real.sqrt y = 1 / s := by
    dsimp only [y]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hs_pos.le]
  rw [hsqrt_y] at hineq
  have hmul := mul_le_mul_of_nonneg_right hineq (sq_nonneg s)
  have hLHS : A 1 * y * s ^ 2 = A 1 := by dsimp only [y]; field_simp [hs_pos.ne']
  have hRHS : -(1 / s) * s ^ 2 = -s := by field_simp [hs_pos.ne']
  rw [hLHS, hRHS] at hmul
  dsimp only [s] at hmul
  linarith [neg_abs_le (A 1)]

end AdditiveSubgradients

section GlobalConvexityAndSeparation

/-- Strict open interval between two ordered points of a convex set `I : Set ℝ` lies inside
`interior I`. -/
private lemma Ioo_subset_interior_of_convex {I : Set ℝ} (hI : Convex ℝ I) {u v : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) : Set.Ioo u v ⊆ interior I := by
  refine interior_maximal (fun z hz ↦ ?_) isOpen_Ioo
  have hvu : 0 < v - u := sub_pos.mpr huv
  have ha : 0 ≤ (v - z) / (v - u) := div_nonneg (sub_nonneg.mpr hz.2.le) hvu.le
  have hb : 0 ≤ (z - u) / (v - u) := div_nonneg (sub_nonneg.mpr hz.1.le) hvu.le
  have hab : (v - z) / (v - u) + (z - u) / (v - u) = 1 := by field_simp [hvu.ne']; ring
  have hmem := hI hu hv ha hb hab
  have heq : ((v - z) / (v - u)) • u + ((z - u) / (v - u)) • v = z := by
    simp only [smul_eq_mul]; field_simp [hvu.ne']; ring
  rwa [heq] at hmem

/-- **Global convexity from interior linear subgradients**: if `I : Set ℝ` is convex and `g : ℝ → ℝ`
admits a real linear subgradient `y ↦ g p + a * (y - p)` on all of `I` at every interior point
`p ∈ interior I`, then `g` is convex on the entire interval `I` (including boundary endpoints). -/
theorem convexOn_of_interior_linear_subgradient {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → ℝ}
    (hsub : ∀ p ∈ interior I, ∃ a : ℝ, ∀ y ∈ I, g p + a * (y - p) ≤ g y) :
    ConvexOn ℝ I g := by
  refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  rcases eq_or_ne x y with rfl | hxy
  · have h1 : a * x + b * x = x := by linear_combination x * hab
    have h2 : a * g x + b * g x = g x := by linear_combination g x * hab
    rw [h1, h2]
  let p : ℝ := a * x + b * y
  have hp_int : p ∈ interior I := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · apply Ioo_subset_interior_of_convex hI hx hy hlt
      exact ⟨by dsimp only [p]; linear_combination b * hlt - x * hab,
        by dsimp only [p]; linear_combination a * hlt + y * hab⟩
    · apply Ioo_subset_interior_of_convex hI hy hx hgt
      exact ⟨by dsimp only [p]; linear_combination a * hgt - y * hab,
        by dsimp only [p]; linear_combination b * hgt + x * hab⟩
  obtain ⟨s, hs⟩ := hsub p hp_int
  have hx_ineq := hs x hx
  have hy_ineq := hs y hy
  have hcomb : a * (g p + s * (x - p)) + b * (g p + s * (y - p)) = g p := by
    dsimp only [p]
    linear_combination (g (a * x + b * y) - s * (a * x + b * y)) * hab
  have hle : a * (g p + s * (x - p)) + b * (g p + s * (y - p)) ≤ a * g x + b * g y :=
    add_le_add (mul_le_mul_of_nonneg_left hx_ineq ha_pos.le)
      (mul_le_mul_of_nonneg_left hy_ineq hb_pos.le)
  linarith

/-- **Bernstein–Doetsch theorem** on an arbitrary convex set `I : Set ℝ` (including boundary
endpoints): if `g : ℝ → ℝ` is midpoint-convex on `I` and bounded above on a nonempty open subset
`U ⊆ I`, then `g` is convex over `ℝ` on all of `I`. -/
theorem IsMidpointConvexOn.convexOn_of_bddAbove_on_open {I U : Set ℝ} {g : ℝ → ℝ}
    (hg : IsMidpointConvexOn I g) (hI : Convex ℝ I) (hUI : U ⊆ I) (hU : IsOpen U)
    (hne : U.Nonempty) (hbdd : ∃ M : ℝ, ∀ x ∈ U, g x ≤ M) :
    ConvexOn ℝ I g := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨x₀, hx₀⟩ := hne
  refine convexOn_of_interior_linear_subgradient hI fun p hp ↦ ?_
  obtain ⟨A, hA⟩ := hg.exists_addMonoidHom_subgradient_of_mem_interior hI hp
  let V : Set ℝ := (fun w ↦ p + w) ⁻¹' U
  have hV_open : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hV_ne : V.Nonempty := ⟨x₀ - p, by change p + (x₀ - p) ∈ U; simpa using hx₀⟩
  have hA_bdd : ∃ K : ℝ, ∀ w ∈ V, A w ≤ K := ⟨M - g p, fun w hw ↦ by
    have hpw_U : p + w ∈ U := hw
    have hsub := hA (p + w) (hUI hpw_U)
    rw [add_sub_cancel_left] at hsub
    linarith [hM (p + w) hpw_U]⟩
  refine ⟨A 1, fun y hy ↦ ?_⟩
  rw [← A.eq_mul_of_bddAbove_on_open hV_open hV_ne hA_bdd (y - p)]
  exact hA y hy

/-- **Separation of midpoint convexity and real convexity**: there exists a discontinuous additive
homomorphism `A : ℝ →+ ℝ` such that `IsMidpointConvexOn Set.univ A` holds whereas
`¬ ConvexOn ℝ Set.univ A`. -/
theorem exists_addMonoidHom_isMidpointConvexOn_not_convexOn :
    ∃ A : ℝ →+ ℝ, IsMidpointConvexOn Set.univ A ∧ ¬ ConvexOn ℝ Set.univ A ∧ ¬ Continuous A := by
  obtain ⟨A, -, -, hnot_cont⟩ := exists_addMonoidHom_not_continuous
  refine ⟨A, isMidpointConvexOn_addMonoidHom Set.univ A, fun hconv ↦ hnot_cont ?_, hnot_cont⟩
  refine A.continuous_of_bddAbove_on_open isOpen_Ioo (Set.nonempty_Ioo.mpr zero_lt_one) ⟨|A 1|, ?_⟩
  intro x hx
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) h1x hx.1.le (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, map_zero] at h
  calc A x ≤ x * A 1 := h
    _ ≤ |x * A 1| := le_abs_self _
    _ = |x| * |A 1| := abs_mul x (A 1)
    _ ≤ 1 * |A 1| := mul_le_mul_of_nonneg_right (by rw [abs_of_pos hx.1]; exact hx.2.le)
        (abs_nonneg _)
    _ = |A 1| := one_mul _

end GlobalConvexityAndSeparation

end Real
