module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiable Convex Functions and Second-Order Optimality

This module establishes foundational results in finite- and infinite-dimensional convex analysis
on canonical `Mathlib` carriers (`Convex`, `ConvexOn`, `StrictConvexOn`, `ConcaveOn`,
`HasFDerivAt`, `HasGradientAt`, `Matrix.PosSemidef`, `Matrix.PosDef`, `IsLocalMinOn`, `IsMinOn`):

1. Characterization of `convexHull ℝ (Set.range v)` via finite nonnegative weights summing to `1`,
   and convexity of the strict convex combination range.
2. Closure of `ConvexOn` under nonnegative scalar multiplication, nonnegative linear combinations,
   pointwise maxima on intersections, and the duality `ConcaveOn ℝ M f ↔ ConvexOn ℝ M (-f)`.
3. First-order differentiability characterizations of `ConvexOn`, `StrictConvexOn`, and
   `ConcaveOn` on open convex sets via Fréchet derivatives (`HasFDerivAt`) and gradients
   (`HasGradientAt`).
4. Second-order Hessian characterizations via twice Fréchet-differentiable maps and via the
   coordinate Hessian matrix `coordHessian f x` on `ι → ℝ` for `C^2` functions.
5. Local-to-global optimality and uniqueness of global minimizers for convex and strictly convex
   functions.
6. Non-vacuity and sharpness witnesses (`x ↦ x ^ 2`, `x ↦ x ^ 4`, and `x ↦ -x ^ 2`).

All declarations in this file depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace ConvexAnalysis

open BigOperators Matrix Topology Filter
open scoped InnerProductSpace

/-! ### Finite Convex Combinations and Convex Hull -/

/-- A point belongs to the convex hull of a finitely indexed family `v : ι → E` if and only if
it is a convex combination `∑ i, w i • v i` with `0 ≤ w i` and `∑ i, w i = 1`. -/
theorem mem_convexHull_range_iff_exists_weights {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) (x : E) :
    x ∈ convexHull ℝ (Set.range v) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x := by
  classical
  constructor
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w, hw₀, hw₁, hwx⟩
    refine ⟨fun i ↦ if i ∈ s then w i else 0, ?_, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs with hi
      · exact hw₀ i hi
      · exact le_rfl
    · rw [← Finset.sum_subset (Finset.subset_univ s)]
      · simp [hw₁]
      · intro i _ hi
        simp [hi]
    · rw [← Finset.sum_subset (Finset.subset_univ s)]
      · have haff := Finset.affineCombination_eq_linear_combination s v w hw₁
        simpa [haff] using hwx
      · intro i _ hi
        simp [hi]
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    exact (convex_convexHull ℝ (Set.range v)).sum_mem
      (fun i _ ↦ hw₀ i) hw₁ (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)

/-- The set of strict convex combinations `∑ i, w i • v i` with `0 < w i` and `∑ i, w i = 1`
is convex. -/
theorem convex_strictConvexCombRange {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    Convex ℝ {x : E | ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x} := by
  rintro x ⟨wx, hwx₀, hwx₁, rfl⟩ y ⟨wy, hwy₀, hwy₁, rfl⟩ a b ha hb hab
  refine ⟨fun i ↦ a * wx i + b * wy i, ?_, ?_, ?_⟩
  · intro i
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : 0 < b := by linarith
      simpa using mul_pos hb' (hwy₀ i)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hwx₀ i)) (mul_nonneg hb (le_of_lt (hwy₀ i)))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hwx₁, hwy₁, mul_one]
    exact hab
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

/-! ### Operations Preserving Convexity -/

/-- Multiplying a convex function by a nonnegative scalar preserves convexity. -/
theorem convexOn_const_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {M : Set E} {f : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ConvexOn ℝ M f) :
    ConvexOn ℝ M (fun x ↦ c * f x) :=
  hf.smul hc

/-- A nonnegative linear combination `c₁ * f₁ + c₂ * f₂` of convex functions on `M₁` and `M₂`
is convex on `M₁ ∩ M₂`. -/
theorem convexOn_add_const_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {M₁ M₂ : Set E} {f₁ f₂ : E → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hf₁ : ConvexOn ℝ M₁ f₁) (hf₂ : ConvexOn ℝ M₂ f₂) :
    ConvexOn ℝ (M₁ ∩ M₂) (fun x ↦ c₁ * f₁ x + c₂ * f₂ x) := by
  have hM : Convex ℝ (M₁ ∩ M₂) := hf₁.1.inter hf₂.1
  exact ((hf₁.subset Set.inter_subset_left hM).smul hc₁).add
    ((hf₂.subset Set.inter_subset_right hM).smul hc₂)

/-- The pointwise maximum `x ↦ max (f₁ x) (f₂ x)` of two convex functions on `M₁` and `M₂`
is convex on `M₁ ∩ M₂`. -/
theorem convexOn_sup_inter {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {M₁ M₂ : Set E} {f₁ f₂ : E → ℝ}
    (hf₁ : ConvexOn ℝ M₁ f₁) (hf₂ : ConvexOn ℝ M₂ f₂) :
    ConvexOn ℝ (M₁ ∩ M₂) (fun x ↦ max (f₁ x) (f₂ x)) := by
  have hM : Convex ℝ (M₁ ∩ M₂) := hf₁.1.inter hf₂.1
  exact (hf₁.subset Set.inter_subset_left hM).sup (hf₂.subset Set.inter_subset_right hM)

/-- A real-valued function `f` is concave on `M` if and only if `-f` is convex on `M`. -/
theorem concaveOn_iff_convexOn_neg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {M : Set E} {f : E → ℝ} :
    ConcaveOn ℝ M f ↔ ConvexOn ℝ M (-f) :=
  neg_convexOn_iff.symm

/-! ### Private Line-Restriction Helpers -/

private def lineSeg {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) (t : ℝ) : E :=
  x + t • (y - x)

private lemma lineSeg_eq_comb {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) (t : ℝ) :
    lineSeg x y t = (1 - t) • x + t • y := by
  simp only [lineSeg]
  module

private lemma lineSeg_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    lineSeg x y 0 = x := by
  simp [lineSeg]

private lemma lineSeg_one {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    lineSeg x y 1 = y := by
  simp [lineSeg]

private lemma lineSeg_comb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E) {a b : ℝ} (hab : a + b = 1) (s t : ℝ) :
    lineSeg x y (a * s + b * t) = a • lineSeg x y s + b • lineSeg x y t := by
  simp only [lineSeg_eq_comb]
  have h1 : 1 - (a * s + b * t) = a * (1 - s) + b * (1 - t) := by linarith
  rw [h1]
  module

private lemma lineSeg_mem_of_mem_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Set E} (hM : Convex ℝ M) {x y : E} (hx : x ∈ M) (hy : y ∈ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lineSeg x y t ∈ M := by
  rw [lineSeg_eq_comb]
  exact hM hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma hasDerivAt_lineSeg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t : ℝ) :
    HasDerivAt (lineSeg x y) (y - x) t := by
  unfold lineSeg
  simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x

private lemma hasDerivAt_comp_lineSeg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {x y : E} {t : ℝ}
    (hf' : HasFDerivAt f (f' (lineSeg x y t)) (lineSeg x y t)) :
    HasDerivAt (fun s ↦ f (lineSeg x y s)) (f' (lineSeg x y t) (y - x)) t := by
  change HasDerivAt (f ∘ lineSeg x y) (f' (lineSeg x y t) (y - x)) t
  simpa using hf'.comp_hasDerivAt t (hasDerivAt_lineSeg x y t)

private lemma convexOn_comp_lineSeg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Set E} {f : E → ℝ} (hf : ConvexOn ℝ M f) {x y : E} (hx : x ∈ M) (hy : y ∈ M) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ f (lineSeg x y t)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro s hs t ht a b ha hb hab
  dsimp only
  simp only [smul_eq_mul]
  rw [lineSeg_comb x y hab s t]
  exact hf.2 (lineSeg_mem_of_mem_Icc hf.1 hx hy hs)
    (lineSeg_mem_of_mem_Icc hf.1 hx hy ht) ha hb hab

private lemma strictConvexOn_comp_lineSeg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ M f)
    {x y : E} (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ f (lineSeg x y t)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro s hs t ht hst a b ha hb hab
  dsimp only
  simp only [smul_eq_mul]
  rw [lineSeg_comb x y hab s t]
  have hseg_ne : lineSeg x y s ≠ lineSeg x y t := by
    intro heq
    apply hst
    have hdiff : (s - t) • (y - x) = 0 := by
      have : lineSeg x y s - lineSeg x y t = 0 := sub_eq_zero.mpr heq
      simpa [lineSeg, sub_smul] using this
    rcases smul_eq_zero.mp hdiff with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact False.elim (hxy (sub_eq_zero.mp h0).symm)
  exact hf.2 (lineSeg_mem_of_mem_Icc hf.1 hx hy hs)
    (lineSeg_mem_of_mem_Icc hf.1 hx hy ht) hseg_ne ha hb hab

/-! ### First-Order Differentiability Characterizations -/

/-- A Fréchet-differentiable function `f` on an open convex set `M` is convex if and only if
`f' x (y - x) ≤ f y - f x` for all `x, y ∈ M`. -/
theorem convexOn_iff_forall_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (_hM_open : IsOpen M) (hM_conv : Convex ℝ M)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf' : ∀ x ∈ M, HasFDerivAt f (f' x) x) :
    ConvexOn ℝ M f ↔ ∀ x ∈ M, ∀ y ∈ M, f' x (y - x) ≤ f y - f x := by
  constructor
  · intro hf x hx y hy
    have hg : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ f (lineSeg x y t)) :=
      convexOn_comp_lineSeg hf hx hy
    have hx0 : HasFDerivAt f (f' (lineSeg x y 0)) (lineSeg x y 0) := by
      rw [lineSeg_zero]
      exact hf' x hx
    have hderiv : HasDerivAt (fun t ↦ f (lineSeg x y t)) (f' x (y - x)) 0 := by
      simpa [lineSeg_zero] using hasDerivAt_comp_lineSeg hx0
    have hslope := hg.deriv_le_slope (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv.differentiableAt
    rw [hderiv.deriv, slope_def_field, lineSeg_zero, lineSeg_one, sub_zero, div_one] at hslope
    exact hslope
  · intro h
    refine ⟨hM_conv, ?_⟩
    intro x hx y hy a b ha hb hab
    set z := a • x + b • y
    have hz : z ∈ M := hM_conv hx hy ha hb hab
    have hx' := mul_le_mul_of_nonneg_left (h z hz x hx) ha
    have hy' := mul_le_mul_of_nonneg_left (h z hz y hy) hb
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      simp only [z]
      calc
        a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
            = (1 - (a + b)) • (a • x + b • y) := by module
        _ = 0 := by rw [hab, sub_self, zero_smul]
    have hlhs : a * f' z (x - z) + b * f' z (y - z) = 0 := by
      calc
        a * f' z (x - z) + b * f' z (y - z)
            = f' z (a • (x - z) + b • (y - z)) := by
              simp [map_add, map_smul, smul_eq_mul]
        _ = f' z 0 := by rw [hcomb]
        _ = 0 := map_zero _
    have hrhs : a * (f x - f z) + b * (f y - f z) = a * f x + b * f y - f z := by
      calc
        a * (f x - f z) + b * (f y - f z)
            = a * f x + b * f y - (a + b) * f z := by ring
        _ = a * f x + b * f y - f z := by rw [hab, one_mul]
    simp only [smul_eq_mul]
    linarith

/-- A Fréchet-differentiable function `f` on an open convex set `M` is strictly convex if and
only if `f' x (y - x) < f y - f x` for all distinct `x, y ∈ M`. -/
theorem strictConvexOn_iff_forall_fderiv_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (_hM_open : IsOpen M) (hM_conv : Convex ℝ M)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf' : ∀ x ∈ M, HasFDerivAt f (f' x) x) :
    StrictConvexOn ℝ M f ↔ ∀ x ∈ M, ∀ y ∈ M, x ≠ y → f' x (y - x) < f y - f x := by
  constructor
  · intro hf x hx y hy hxy
    have hg : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ f (lineSeg x y t)) :=
      strictConvexOn_comp_lineSeg hf hx hy hxy
    have hx0 : HasFDerivAt f (f' (lineSeg x y 0)) (lineSeg x y 0) := by
      rw [lineSeg_zero]
      exact hf' x hx
    have hderiv : HasDerivAt (fun t ↦ f (lineSeg x y t)) (f' x (y - x)) 0 := by
      simpa [lineSeg_zero] using hasDerivAt_comp_lineSeg hx0
    have hslope := hg.deriv_lt_slope (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one hderiv.differentiableAt
    rw [hderiv.deriv, slope_def_field, lineSeg_zero, lineSeg_one, sub_zero, div_one] at hslope
    exact hslope
  · intro h
    refine ⟨hM_conv, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    set z := a • x + b • y
    have hz : z ∈ M := hM_conv hx hy (le_of_lt ha) (le_of_lt hb) hab
    have hzx : z ≠ x := by
      intro heq
      have h1 : (a • x + b • y) - (a + b) • x = 0 := by
        rw [hab, one_smul]
        change z - x = 0
        exact sub_eq_zero.mpr heq
      have hdiff : b • (y - x) = 0 := by
        calc
          b • (y - x) = (a • x + b • y) - (a + b) • x := by module
          _ = 0 := h1
      rcases smul_eq_zero.mp hdiff with hb0 | hyx0
      · exact ne_of_gt hb hb0
      · exact hxy (sub_eq_zero.mp hyx0).symm
    have hzy : z ≠ y := by
      intro heq
      have h1 : (a • x + b • y) - (a + b) • y = 0 := by
        rw [hab, one_smul]
        change z - y = 0
        exact sub_eq_zero.mpr heq
      have hdiff : a • (x - y) = 0 := by
        calc
          a • (x - y) = (a • x + b • y) - (a + b) • y := by module
          _ = 0 := h1
      rcases smul_eq_zero.mp hdiff with ha0 | hxy0
      · exact ne_of_gt ha ha0
      · exact hxy (sub_eq_zero.mp hxy0)
    have hx' := mul_lt_mul_of_pos_left (h z hz x hx hzx) ha
    have hy' := mul_lt_mul_of_pos_left (h z hz y hy hzy) hb
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      simp only [z]
      calc
        a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
            = (1 - (a + b)) • (a • x + b • y) := by module
        _ = 0 := by rw [hab, sub_self, zero_smul]
    have hlhs : a * f' z (x - z) + b * f' z (y - z) = 0 := by
      calc
        a * f' z (x - z) + b * f' z (y - z)
            = f' z (a • (x - z) + b • (y - z)) := by
              simp [map_add, map_smul, smul_eq_mul]
        _ = f' z 0 := by rw [hcomb]
        _ = 0 := map_zero _
    have hrhs : a * (f x - f z) + b * (f y - f z) = a * f x + b * f y - f z := by
      calc
        a * (f x - f z) + b * (f y - f z)
            = a * f x + b * f y - (a + b) * f z := by ring
        _ = a * f x + b * f y - f z := by rw [hab, one_mul]
    simp only [smul_eq_mul]
    linarith

/-- A Fréchet-differentiable function `f` on an open convex set `M` is concave if and only if
`f y - f x ≤ f' x (y - x)` for all `x, y ∈ M`. -/
theorem concaveOn_iff_forall_fderiv_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (hM_open : IsOpen M) (hM_conv : Convex ℝ M)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} (hf' : ∀ x ∈ M, HasFDerivAt f (f' x) x) :
    ConcaveOn ℝ M f ↔ ∀ x ∈ M, ∀ y ∈ M, f y - f x ≤ f' x (y - x) := by
  rw [concaveOn_iff_convexOn_neg,
    convexOn_iff_forall_fderiv_le hM_open hM_conv (fun x hx ↦ (hf' x hx).neg)]
  constructor
  · intro h x hx y hy
    have hxy := h x hx y hy
    change (-f' x) (y - x) ≤ -f y - -f x at hxy
    rw [neg_apply] at hxy
    linarith
  · intro h x hx y hy
    have hxy := h x hx y hy
    change (-f' x) (y - x) ≤ -f y - -f x
    rw [neg_apply]
    linarith

/-- A gradient-differentiable function `f` on an open convex subset `M` of a real Hilbert
space is convex if and only if `⟪grad x, y - x⟫_ℝ ≤ f y - f x` for all `x, y ∈ M`. -/
theorem convexOn_iff_forall_gradient_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H} (hM_open : IsOpen M)
      (hM_conv : Convex ℝ M)
    {f : H → ℝ} {grad : H → H} (hgrad : ∀ x ∈ M, HasGradientAt f (grad x) x) :
    ConvexOn ℝ M f ↔ ∀ x ∈ M, ∀ y ∈ M, ⟪grad x, y - x⟫_ℝ ≤ f y - f x := by
  rw [convexOn_iff_forall_fderiv_le hM_open hM_conv (fun x hx ↦ (hgrad x hx).hasFDerivAt)]
  simp only [InnerProductSpace.toDual_apply_apply]

/-- A gradient-differentiable function `f` on an open convex subset `M` of a real Hilbert
space is concave if and only if `f y - f x ≤ ⟪grad x, y - x⟫_ℝ` for all `x, y ∈ M`. -/
theorem concaveOn_iff_forall_gradient_ge {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H} (hM_open : IsOpen M)
      (hM_conv : Convex ℝ M)
    {f : H → ℝ} {grad : H → H} (hgrad : ∀ x ∈ M, HasGradientAt f (grad x) x) :
    ConcaveOn ℝ M f ↔ ∀ x ∈ M, ∀ y ∈ M, f y - f x ≤ ⟪grad x, y - x⟫_ℝ := by
  rw [concaveOn_iff_forall_fderiv_ge hM_open hM_conv (fun x hx ↦ (hgrad x hx).hasFDerivAt)]
  simp only [InnerProductSpace.toDual_apply_apply]

/-! ### Second-Order Hessian Characterizations -/

private lemma line_preimage_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Set E} (hM : Convex ℝ M) (x v : E) :
    Convex ℝ {t : ℝ | x + t • v ∈ M} := by
  intro s hs t ht a b ha hb hab
  change x + (a * s + b * t) • v ∈ M
  have hcomb : x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v) := by
    calc
      x + (a * s + b * t) • v = (a + b) • x + (a * s + b * t) • v := by rw [hab, one_smul]
      _ = a • (x + s • v) + b • (x + t • v) := by module
  rw [hcomb]
  exact hM hs ht ha hb hab

private lemma line_preimage_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (hM : IsOpen M) (x v : E) :
    IsOpen {t : ℝ | x + t • v ∈ M} := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hM.preimage hcont

private lemma hasDerivAt_line_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {x v : E} {t : ℝ}
    (hf' : HasFDerivAt f (f' (x + t • v)) (x + t • v)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (f' (x + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  change HasDerivAt (f ∘ fun s : ℝ ↦ x + s • v) (f' (x + t • v) v) t
  simpa using hf'.comp_hasDerivAt t hline

private lemma hasDerivAt_line_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] E →L[ℝ] ℝ} {x v : E} {t : ℝ}
    (hf'' : HasFDerivAt f' (f'' (x + t • v)) (x + t • v)) :
    HasDerivAt (fun s : ℝ ↦ f' (x + s • v) v) (f'' (x + t • v) v v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f' (x + s • v)) (f'' (x + t • v) v) t := by
    change HasDerivAt (f' ∘ fun s : ℝ ↦ x + s • v) (f'' (x + t • v) v) t
    simpa using hf''.comp_hasDerivAt t hline
  change HasDerivAt ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fun s : ℝ ↦ f' (x + s • v))
    (f'' (x + t • v) v v) t
  simpa using (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp

/-- A twice Fréchet-differentiable function `f` on an open convex set `M` is convex if and only
if its second Fréchet derivative is positive semidefinite (`0 ≤ f'' x v v`) at every `x ∈ M`. -/
theorem convexOn_iff_secondFDeriv_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (hM_open : IsOpen M) (hM_conv : Convex ℝ M)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hf' : ∀ x ∈ M, HasFDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ M, HasFDerivAt f' (f'' x) x) :
    ConvexOn ℝ M f ↔ ∀ x ∈ M, ∀ v : E, 0 ≤ f'' x v v := by
  constructor
  · intro hf x hx v
    let U : Set ℝ := {t : ℝ | x + t • v ∈ M}
    have hU_open : IsOpen U := line_preimage_isOpen hM_open x v
    have hU_conv : Convex ℝ U := line_preimage_convex hM_conv x v
    have h0U : (0 : ℝ) ∈ U := by simpa [U] using hx
    have hg_conv : ConvexOn ℝ U (fun t ↦ f (x + t • v)) := by
      refine ⟨hU_conv, ?_⟩
      intro s hs t ht a b ha hb hab
      dsimp only
      simp only [smul_eq_mul]
      have hcomb : x + (a * s + b * t) • v = a • (x + s • v) + b • (x + t • v) := by
        calc
          x + (a * s + b * t) • v = (a + b) • x + (a * s + b * t) • v := by rw [hab, one_smul]
          _ = a • (x + s • v) + b • (x + t • v) := by module
      rw [hcomb]
      exact hf.2 hs ht ha hb hab
    have hg_diff : ∀ t ∈ U, DifferentiableAt ℝ (fun s ↦ f (x + s • v)) t := fun t ht ↦
      (hasDerivAt_line_comp (hf' _ ht)).differentiableAt
    have hmono : MonotoneOn (deriv (fun s ↦ f (x + s • v))) U :=
      hg_conv.monotoneOn_deriv hg_diff
    have hderiv_eq : Set.EqOn (deriv (fun s ↦ f (x + s • v))) (fun s ↦ f' (x + s • v) v) U :=
      fun t ht ↦ (hasDerivAt_line_comp (hf' _ ht)).deriv
    have hmono' : MonotoneOn (fun s ↦ f' (x + s • v) v) U := hmono.congr hderiv_eq
    have hd2 : HasDerivAt (fun s : ℝ ↦ f' (x + s • v) v) (f'' x v v) 0 := by
      have h0 : HasFDerivAt f' (f'' (x + (0 : ℝ) • v)) (x + (0 : ℝ) • v) := by
        simpa using hf'' x hx
      have hd2' := hasDerivAt_line_fderiv_apply h0
      simpa using hd2'
    have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono (0 : ℝ) (fun (_ : ℝ) ht ↦ ne_of_gt ht)
    have hslope_tendsto := (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left hnhds_le
    have hU_nhds : U ∈ 𝓝[>] (0 : ℝ) := nhdsWithin_le_nhds (hU_open.mem_nhds h0U)
    have hnonneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun s ↦ f' (x + s • v) v) 0 t := by
      filter_upwards [hU_nhds, self_mem_nhdsWithin] with t htU ht0
      rw [slope_def_field, sub_zero]
      exact div_nonneg (sub_nonneg.mpr (hmono' h0U htU (le_of_lt ht0))) (le_of_lt ht0)
    exact ge_of_tendsto hslope_tendsto hnonneg_ev
  · intro h
    rw [convexOn_iff_forall_fderiv_le hM_open hM_conv hf']
    intro x hx y hy
    let v := y - x
    let U : Set ℝ := {t : ℝ | x + t • v ∈ M}
    have hU_open : IsOpen U := line_preimage_isOpen hM_open x v
    have hU_conv : Convex ℝ U := line_preimage_convex hM_conv x v
    have h0U : (0 : ℝ) ∈ U := by simpa [U] using hx
    have h1U : (1 : ℝ) ∈ U := by simpa [U, v] using hy
    have hg1 : ∀ t ∈ U, HasDerivAt (fun s ↦ f (x + s • v)) (f' (x + t • v) v) t :=
      fun t ht ↦ hasDerivAt_line_comp (hf' _ ht)
    have hg2 : ∀ t ∈ U, HasDerivAt (fun s ↦ f' (x + s • v) v) (f'' (x + t • v) v v) t :=
      fun t ht ↦ hasDerivAt_line_fderiv_apply (hf'' _ ht)
    have hderiv_eq : Set.EqOn (deriv (fun s ↦ f (x + s • v))) (fun s ↦ f' (x + s • v) v) U :=
      fun t ht ↦ (hg1 t ht).deriv
    have hg'_mono : MonotoneOn (fun s ↦ f' (x + s • v) v) U := by
      refine monotoneOn_of_deriv_nonneg hU_conv
        (fun t ht ↦ (hg2 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg2 t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htU : t ∈ U := interior_subset ht
      rw [(hg2 t htU).deriv]
      exact h (x + t • v) htU v
    have hderiv_mono : MonotoneOn (deriv (fun s ↦ f (x + s • v))) (interior U) := by
      rw [hU_open.interior_eq]
      exact hg'_mono.congr hderiv_eq.symm
    have hg_cont : ContinuousOn (fun s ↦ f (x + s • v)) U :=
      fun t ht ↦ (hg1 t ht).continuousAt.continuousWithinAt
    have hg_diff_int : DifferentiableOn ℝ (fun s ↦ f (x + s • v)) (interior U) :=
      fun t ht ↦ (hg1 t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hg_conv : ConvexOn ℝ U (fun s ↦ f (x + s • v)) :=
      hderiv_mono.convexOn_of_deriv hU_conv hg_cont hg_diff_int
    have hslope := hg_conv.deriv_le_slope h0U h1U zero_lt_one (hg1 0 h0U).differentiableAt
    rw [(hg1 0 h0U).deriv, slope_def_field] at hslope
    simpa [v] using hslope

/-- If `f` is twice Fréchet-differentiable on an open convex set `M` and `0 < f'' x v v` for all
`x ∈ M` and `v ≠ 0`, then `f` is strictly convex on `M`. -/
theorem strictConvexOn_of_secondFDeriv_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (hM_open : IsOpen M) (hM_conv : Convex ℝ M)
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {f'' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hf' : ∀ x ∈ M, HasFDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ M, HasFDerivAt f' (f'' x) x)
    (hpos : ∀ x ∈ M, ∀ v : E, v ≠ 0 → 0 < f'' x v v) :
    StrictConvexOn ℝ M f := by
  rw [strictConvexOn_iff_forall_fderiv_lt hM_open hM_conv hf']
  intro x hx y hy hxy
  let v := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  let U : Set ℝ := {t : ℝ | x + t • v ∈ M}
  have hU_open : IsOpen U := line_preimage_isOpen hM_open x v
  have hU_conv : Convex ℝ U := line_preimage_convex hM_conv x v
  have h0U : (0 : ℝ) ∈ U := by simpa [U] using hx
  have h1U : (1 : ℝ) ∈ U := by simpa [U, v] using hy
  have hg1 : ∀ t ∈ U, HasDerivAt (fun s ↦ f (x + s • v)) (f' (x + t • v) v) t :=
    fun t ht ↦ hasDerivAt_line_comp (hf' _ ht)
  have hg2 : ∀ t ∈ U, HasDerivAt (fun s ↦ f' (x + s • v) v) (f'' (x + t • v) v v) t :=
    fun t ht ↦ hasDerivAt_line_fderiv_apply (hf'' _ ht)
  have hderiv_eq : Set.EqOn (deriv (fun s ↦ f (x + s • v))) (fun s ↦ f' (x + s • v) v) U :=
    fun t ht ↦ (hg1 t ht).deriv
  have hg'_mono : StrictMonoOn (fun s ↦ f' (x + s • v) v) U := by
    refine strictMonoOn_of_deriv_pos hU_conv
      (fun t ht ↦ (hg2 t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    have htU : t ∈ U := interior_subset ht
    rw [(hg2 t htU).deriv]
    exact hpos (x + t • v) htU v hv
  have hderiv_mono : StrictMonoOn (deriv (fun s ↦ f (x + s • v))) (interior U) := by
    rw [hU_open.interior_eq]
    exact hg'_mono.congr hderiv_eq.symm
  have hg_cont : ContinuousOn (fun s ↦ f (x + s • v)) U :=
    fun t ht ↦ (hg1 t ht).continuousAt.continuousWithinAt
  have hg_sconv : StrictConvexOn ℝ U (fun s ↦ f (x + s • v)) :=
    hderiv_mono.strictConvexOn_of_deriv hU_conv hg_cont
  have hslope := hg_sconv.deriv_lt_slope h0U h1U zero_lt_one (hg1 0 h0U).differentiableAt
  rw [(hg1 0 h0U).deriv, slope_def_field] at hslope
  simpa [v] using hslope

/-- The coordinate Hessian matrix `(∂²f / ∂x_i ∂x_j)(x)` of a function `f : (ι → ℝ) → ℝ` at `x`. -/
@[expose] noncomputable def coordHessian {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1)

/-- Definitional unfolding of `coordHessian`. -/
theorem coordHessian_def {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coordHessian f x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) :=
  rfl

/-- Entrywise evaluation of `coordHessian`. -/
@[simp] theorem coordHessian_apply {ι : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (i j : ι) :
    coordHessian f x i j = fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) :=
  rfl

private lemma coordHessian_isHermitian_of_contDiffAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (coordHessian f x).IsHermitian := by
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right le_rfl).differentiableAt one_ne_zero
  have hentry : ∀ i j : ι,
      coordHessian f x i j = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have happly : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ f)
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp x hf2.hasFDerivAt
    rw [coordHessian_apply]
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ f) x
      (Pi.single i 1) = _
    rw [happly.fderiv]
    rfl
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  rw [hentry j i, hentry i j]
  exact hsymm (Pi.single j 1) (Pi.single i 1)

private lemma coordHessian_quadForm_eq_sndFDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf2 : DifferentiableAt ℝ (fderiv ℝ f) x) (v : ι → ℝ) :
    star v ⬝ᵥ (coordHessian f x *ᵥ v) = fderiv ℝ (fderiv ℝ f) x v v := by
  have hentry : ∀ i j : ι,
      coordHessian f x i j = fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    have happly : HasFDerivAt ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ f)
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp x hf2.hasFDerivAt
    rw [coordHessian_apply]
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)) ∘ fderiv ℝ f) x
      (Pi.single i 1) = _
    rw [happly.fderiv]
    rfl
  have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  let B := fderiv ℝ (fderiv ℝ f) x
  have hB : B v v = ∑ i : ι, ∑ j : ι, v i * (B (Pi.single i 1) (Pi.single j 1) * v j) := by
    calc
      B v v = B (∑ i : ι, v i • Pi.single i 1) (∑ j : ι, v j • Pi.single j 1) := by
            conv_lhs => rw [hv]
      _ = ∑ j : ι, v j * ∑ i : ι, v i * B (Pi.single i 1) (Pi.single j 1) := by
            simp [map_sum, smul_eq_mul]
      _ = ∑ i : ι, ∑ j : ι, v i * (B (Pi.single i 1) (Pi.single j 1) * v j) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hB]
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hentry i j]

/-- A `C^2` function `f : (ι → ℝ) → ℝ` on an open convex set `M` is convex if and only if its
coordinate Hessian `coordHessian f x` is positive semidefinite at every `x ∈ M`. -/
theorem convexOn_iff_coordHessian_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Set (ι → ℝ)} (hM_open : IsOpen M) (hM_conv : Convex ℝ M)
    {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f M) :
    ConvexOn ℝ M f ↔ ∀ x ∈ M, (coordHessian f x).PosSemidef := by
  have hf' : ∀ x ∈ M, HasFDerivAt f (fderiv ℝ f x) x := fun x hx ↦
    ((hf.contDiffAt (hM_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
  have hf'' : ∀ x ∈ M, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := fun x hx ↦
    (((hf.contDiffAt (hM_open.mem_nhds hx)).fderiv_right le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt
  rw [convexOn_iff_secondFDeriv_nonneg hM_open hM_conv hf' hf'']
  constructor
  · intro h x hx
    have hct : ContDiffAt ℝ 2 f x := hf.contDiffAt (hM_open.mem_nhds hx)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨coordHessian_isHermitian_of_contDiffAt hct, fun v ↦ ?_⟩
    rw [coordHessian_quadForm_eq_sndFDeriv (hf'' x hx).differentiableAt v]
    exact h x hx v
  · intro h x hx v
    rw [← coordHessian_quadForm_eq_sndFDeriv (hf'' x hx).differentiableAt v]
    exact (h x hx).dotProduct_mulVec_nonneg v

/-- If `f : (ι → ℝ) → ℝ` is `C^2` on an open convex set `M` and `coordHessian f x` is positive
definite at every `x ∈ M`, then `f` is strictly convex on `M`. -/
theorem strictConvexOn_of_coordHessian_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Set (ι → ℝ)} (hM_open : IsOpen M) (hM_conv : Convex ℝ M)
    {f : (ι → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f M)
    (hpos : ∀ x ∈ M, (coordHessian f x).PosDef) :
    StrictConvexOn ℝ M f := by
  have hf' : ∀ x ∈ M, HasFDerivAt f (fderiv ℝ f x) x := fun x hx ↦
    ((hf.contDiffAt (hM_open.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt
  have hf'' : ∀ x ∈ M, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := fun x hx ↦
    (((hf.contDiffAt (hM_open.mem_nhds hx)).fderiv_right le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt
  refine strictConvexOn_of_secondFDeriv_pos hM_open hM_conv hf' hf'' fun x hx v hv ↦ ?_
  rw [← coordHessian_quadForm_eq_sndFDeriv (hf'' x hx).differentiableAt v]
  exact (hpos x hx).dotProduct_mulVec_pos hv

/-! ### Local-to-Global Optimality for Convex Functions -/

/-- Any local minimizer of a convex function on a convex set `M` is a global minimizer on `M`. -/
theorem isMinOn_of_isLocalMinOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {M : Set E} (hM : Convex ℝ M) {f : E → ℝ} (hf : ConvexOn ℝ M f)
    {xStar : E} (hxStar : xStar ∈ M) (hloc : IsLocalMinOn f M xStar) :
    IsMinOn f M xStar := by
  intro y hy
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hloc
  let γ : ℝ → E := fun t ↦ (1 - t) • xStar + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = xStar := by simp [γ]
  have hpre : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ M → f xStar ≤ f (γ t) := by
    rw [← hγ0] at hloc ⊢
    exact (hγ_cont.continuousAt.eventually hloc).filter_mono nhdsWithin_le_nhds
  have hex := Filter.Eventually.exists (Filter.inter_mem hpre (Ioo_mem_nhdsGT zero_lt_one))
  rcases hex with ⟨t, hmin_t, ht0, ht1⟩
  have htM : γ t ∈ M := hM hxStar hy (by linarith) (by linarith) (sub_add_cancel 1 t)
  have hle1 : f xStar ≤ f (γ t) := hmin_t htM
  have hle2 : f (γ t) ≤ (1 - t) * f xStar + t * f y :=
    hf.2 hxStar hy (by linarith) (by linarith) (sub_add_cancel 1 t)
  have hlin : t * f xStar ≤ t * f y := by linarith
  exact le_of_mul_le_mul_left hlin ht0

/-- Any local minimizer of a strictly convex function on a convex set `M` is the unique global
minimizer on `M`. -/
theorem eq_of_isLocalMinOn_of_strictConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {M : Set E} (hM : Convex ℝ M) {f : E → ℝ} (hf : StrictConvexOn ℝ M f)
    {xStar : E} (hxStar : xStar ∈ M) (hloc : IsLocalMinOn f M xStar) :
    ∀ y ∈ M, f y ≤ f xStar → y = xStar := by
  have hmin : IsMinOn f M xStar := isMinOn_of_isLocalMinOn hM hf.convexOn hxStar hloc
  intro y hy hy_le
  by_contra hyx
  let z : E := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • y
  have hzM : z ∈ M := hM hxStar hy (by norm_num) (by norm_num) (by norm_num)
  have hz_lt : f z < (1 / 2 : ℝ) * f xStar + (1 / 2 : ℝ) * f y :=
    hf.2 hxStar hy (Ne.symm hyx) (by norm_num) (by norm_num) (by norm_num)
  have hx_le_z : f xStar ≤ f z := hmin hzM
  linarith

/-- Any strict local minimizer of a convex function on a convex set `M` is the unique global
minimizer on `M`. -/
theorem eq_of_isStrictLocalMinOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    {M : Set E} (hM : Convex ℝ M) {f : E → ℝ} (hf : ConvexOn ℝ M f)
    {xStar : E} (hxStar : xStar ∈ M)
    (hstrict : ∃ U ∈ nhdsWithin xStar M, ∀ y ∈ U, y ≠ xStar → f xStar < f y) :
    ∀ y ∈ M, f y ≤ f xStar → y = xStar := by
  rcases hstrict with ⟨U, hU, hU_strict⟩
  rw [mem_nhdsWithin] at hU
  rcases hU with ⟨V, hV_open, hxV, hVU⟩
  intro y hy hy_le
  by_contra hyx
  let γ : ℝ → E := fun t ↦ (1 - t) • xStar + t • y
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = xStar := by simp [γ]
  have hpre : γ ⁻¹' V ∈ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_le_nhds (hγ_cont.continuousAt.preimage_mem_nhds (hγ0 ▸ hV_open.mem_nhds hxV))
  have hex := Filter.Eventually.exists (Filter.inter_mem hpre (Ioo_mem_nhdsGT zero_lt_one))
  rcases hex with ⟨t, htV, ht0, ht1⟩
  have htM : γ t ∈ M := hM hxStar hy (by linarith) (by linarith) (sub_add_cancel 1 t)
  have ht_ne : γ t ≠ xStar := by
    intro heq
    have hdiff : t • (y - xStar) = 0 := by
      calc
        t • (y - xStar) = ((1 - t) • xStar + t • y) - xStar := by module
        _ = γ t - xStar := rfl
        _ = 0 := sub_eq_zero.mpr heq
    rcases smul_eq_zero.mp hdiff with ht_eq0 | hyx0
    · exact ne_of_gt ht0 ht_eq0
    · exact hyx (sub_eq_zero.mp hyx0)
  have hlt1 : f xStar < f (γ t) := hU_strict (γ t) (hVU ⟨htV, htM⟩) ht_ne
  have hle2 : f (γ t) ≤ (1 - t) * f xStar + t * f y :=
    hf.2 hxStar hy (by linarith) (by linarith) (sub_add_cancel 1 t)
  have hlin : t * f xStar < t * f y := by linarith
  have hx_lt_y : f xStar < f y := lt_of_mul_lt_mul_left hlin (le_of_lt ht0)
  linarith

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- The quadratic function `x ↦ x ^ 2` is strictly convex on `ℝ`. -/
theorem strictConvexOn_sq_real : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
  have hderiv : ∀ x : ℝ, deriv (fun t : ℝ ↦ t ^ 2) x = 2 * x := by
    intro x
    simp
  have hmono : StrictMonoOn (deriv (fun x : ℝ ↦ x ^ 2)) (interior Set.univ) := by
    intro x _ y _ hxy
    rw [hderiv x, hderiv y]
    linarith
  exact hmono.strictConvexOn_of_deriv convex_univ (continuous_pow 2).continuousOn

/-- Zero is a global minimizer of `x ↦ x ^ 2` on `ℝ`. -/
theorem isMinOn_sq_real_zero : IsMinOn (fun x : ℝ ↦ x ^ 2) Set.univ 0 := by
  intro x _
  simp [sq_nonneg x]

/-- The quartic function `x ↦ x ^ 4` is strictly convex on `ℝ`, even though its second derivative
vanishes at `0`, demonstrating that positive definiteness of the Hessian is sufficient but not
necessary for strict convexity. -/
theorem strictConvexOn_pow_four_real : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 4) := by
  have hderiv : ∀ x : ℝ, deriv (fun t : ℝ ↦ t ^ 4) x = 4 * x ^ 3 := by
    intro x
    simp
  have hmono : StrictMonoOn (deriv (fun x : ℝ ↦ x ^ 4)) (interior Set.univ) := by
    intro x _ y _ hxy
    rw [hderiv x, hderiv y]
    have hpow : x ^ 3 < y ^ 3 := (Odd.strictMono_pow (by decide : Odd 3)) hxy
    linarith
  exact hmono.strictConvexOn_of_deriv convex_univ (continuous_pow 4).continuousOn

/-- The second derivative of `x ↦ x ^ 4` vanishes at `x = 0`. -/
theorem second_deriv_pow_four_zero :
    deriv (deriv (fun x : ℝ ↦ x ^ 4)) 0 = 0 := by
  have h1 : deriv (fun x : ℝ ↦ x ^ 4) = fun x : ℝ ↦ 4 * x ^ 3 := by
    ext x
    simp
  have h2 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3) (4 * (3 * (0 : ℝ) ^ 2)) 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 : ℝ)
  rw [h1, h2.deriv]
  norm_num

/-- Counterexample showing that the reversed inequality `f y - f x ≥ f' x (y - x)` fails for
concave differentiable functions: `f x = -x ^ 2` is concave on `ℝ`, yet at `x = 0, y = 1` we
have `f 1 - f 0 = -1 < 0 = f' 0 (1 - 0)`. -/
theorem not_concaveOn_fderiv_ge_neg_sq :
    ConcaveOn ℝ Set.univ (fun x : ℝ ↦ -(x ^ 2)) ∧
      ¬ (∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ (Set.univ : Set ℝ),
        -(y ^ 2) - -(x ^ 2) ≥ (-2 * x) * (y - x)) := by
  refine ⟨?_, ?_⟩
  · rw [concaveOn_iff_convexOn_neg]
    have hneg : -(fun x : ℝ ↦ -(x ^ 2)) = fun x : ℝ ↦ x ^ 2 := by
      ext x
      simp
    rw [hneg]
    exact strictConvexOn_sq_real.convexOn
  · intro h
    have h01 := h 0 (Set.mem_univ 0) 1 (Set.mem_univ 1)
    norm_num at h01

end ConvexAnalysis
