module

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Convex.McCormick.BinaryProduct
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Nonnegative Big-$M$ Variant and Finite-Sum Extensions of Glover–McCormick Envelopes

Extends `PaperLib.Optimization.IsGloverProd` (from
`PaperLib.Optimization.Convex.McCormick.BinaryProduct`) with polyhedral symmetry, convexity,
sandwich bounds, and finite-sum MILP linearizations, and develops its simplified nonnegative
Big-$M$ variant `PaperLib.Optimization.IsBigMMcCormick` for binary-continuous products
`p = z * d` with `z ∈ [0, 1]` and `0 ≤ m ≤ d ≤ M` over `ℝ`.

## Main definitions

- `PaperLib.Optimization.IsBigMMcCormick`: simplified nonnegative Big-$M$ McCormick variant
  `p ≤ M * z`, `p ≤ d`, `m * z ≤ p`, and `d - M * (1 - z) ≤ p`.

## Main results

- `PaperLib.Optimization.isGloverProd_iff_max_le_and_le_min`,
  `PaperLib.Optimization.IsGloverProd.mono_bounds`,
  `PaperLib.Optimization.isGloverProd_iff_eq_mul_and_bounds`,
  `PaperLib.Optimization.existsUnique_isGloverProd`,
  `PaperLib.Optimization.isGloverProd_one_sub_iff`,
  `PaperLib.Optimization.convex_isGloverProd`: polyhedral sandwich, monotonicity, uniqueness,
  complement symmetry, and convexity for `IsGloverProd`.
- `PaperLib.Optimization.IsBigMMcCormick.of_isGloverProd`,
  `PaperLib.Optimization.isGloverProd_zero_iff_isBigMMcCormick`,
  `PaperLib.Optimization.IsBigMMcCormick.of_unitInterval`,
  `PaperLib.Optimization.IsBigMMcCormick.mono_bounds`,
  `PaperLib.Optimization.IsBigMMcCormick.eq_mul`,
  `PaperLib.Optimization.isBigMMcCormick_iff_eq_mul`,
  `PaperLib.Optimization.existsUnique_isBigMMcCormick`,
  `PaperLib.Optimization.convex_isBigMMcCormick`: comparison with `IsGloverProd`, binary
  exactness, uniqueness, and convexity for `IsBigMMcCormick`.
- `PaperLib.Optimization.sum_eq_sum_mul_of_isGloverProd`,
  `PaperLib.Optimization.sum_mul_isGloverProd_eq_iff`,
  `PaperLib.Optimization.sum_mul_isGloverProd_le_iff`,
  `PaperLib.Optimization.le_sum_mul_isGloverProd_iff`,
  `PaperLib.Optimization.sum_mul_isBigMMcCormick_eq_iff`,
  `PaperLib.Optimization.sum_mul_isBigMMcCormick_le_iff`,
  `PaperLib.Optimization.le_sum_mul_isBigMMcCormick_iff`,
  `PaperLib.Optimization.sum_max_le_sum_of_isGloverProd`,
  `PaperLib.Optimization.sum_le_sum_min_of_isGloverProd`: finite-sum MILP linearizations and
  relaxation bounds.

## References

- F. Glover, *Improved Linear Integer Programming Formulations of Nonlinear Integer Problems*,
  Management Science 22 (1975), 455–460, DOI `10.1287/mnsc.22.4.455`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  DOI `10.1002/9781118627372`.
- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002, DOI `10.1007/978-1-4757-3532-1`.
-/

public section

open Optimization (IsBinary isBinary_iff isBinary_zero)

namespace PaperLib.Optimization

/-! ### Complementary polyhedral API for `PaperLib.Optimization.IsGloverProd` -/

section GloverProdAPI

/-- Lower-envelope max characterization and upper-envelope min characterization of
`IsGloverProd`. -/
theorem isGloverProd_iff_max_le_and_le_min (yL yU z y w : ℝ) :
    IsGloverProd yL yU z y w ↔
      max (yL * z) (y - yU * (1 - z)) ≤ w ∧ w ≤ min (yU * z) (y - yL * (1 - z)) := by
  simp only [isGloverProd_iff, max_le_iff, le_min_iff]
  tauto

/-- Monotonicity of `IsGloverProd` under widening `[yL, yU] ⊆ [yL', yU']` when `0 ≤ z ≤ 1`. -/
theorem IsGloverProd.mono_bounds {yL yL' yU yU' z y w : ℝ}
    (h : IsGloverProd yL yU z y w) (hyL : yL' ≤ yL) (hyU : yU ≤ yU')
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    IsGloverProd yL' yU' z y w := by
  obtain ⟨h1, h2, h3, h4⟩ := isGloverProd_iff.mp h
  have hz1' : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hyL_z : yL' * z ≤ yL * z := mul_le_mul_of_nonneg_right hyL hz0
  have hyU_z : yU * z ≤ yU' * z := mul_le_mul_of_nonneg_right hyU hz0
  have hyL_sub : yL' * (1 - z) ≤ yL * (1 - z) := mul_le_mul_of_nonneg_right hyL hz1'
  have hyU_sub : yU * (1 - z) ≤ yU' * (1 - z) := mul_le_mul_of_nonneg_right hyU hz1'
  exact ⟨hyL_z.trans h1, h2.trans hyU_z, by linarith, by linarith⟩

lemma isGloverProd_zero_iff (yL yU y w : ℝ) :
    IsGloverProd yL yU 0 y w ↔ w = 0 ∧ yL ≤ y ∧ y ≤ yU := by
  simp only [isGloverProd_iff, mul_zero, sub_zero, mul_one]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have hw0 : w = 0 := le_antisymm h2 h1
    subst hw0
    exact ⟨rfl, by linarith, by linarith⟩
  · rintro ⟨rfl, hyL, hyU⟩
    exact ⟨le_rfl, le_rfl, by linarith, by linarith⟩

lemma isGloverProd_one_iff (yL yU y w : ℝ) :
    IsGloverProd yL yU 1 y w ↔ w = y ∧ yL ≤ y ∧ y ≤ yU := by
  simp only [isGloverProd_iff, mul_one, sub_self, mul_zero, sub_zero]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have hwy : w = y := le_antisymm h4 h3
    subst hwy
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, hyL, hyU⟩
    exact ⟨hyL, hyU, le_rfl, le_rfl⟩

/-- Full binary characterization of `IsGloverProd`: for `IsBinary z`,
`IsGloverProd yL yU z y w ↔ w = z * y ∧ yL ≤ y ∧ y ≤ yU`. -/
theorem isGloverProd_iff_eq_mul_and_bounds {yL yU z y w : ℝ} (hz : IsBinary z) :
    IsGloverProd yL yU z y w ↔ w = z * y ∧ yL ≤ y ∧ y ≤ yU := by
  rcases (isBinary_iff z).mp hz with rfl | rfl
  · rw [isGloverProd_zero_iff, zero_mul]
  · rw [isGloverProd_one_iff, one_mul]

/-- Existence and uniqueness of `w` satisfying `IsGloverProd yL yU z y w` for binary `z` and
`yL ≤ y ≤ yU`. -/
theorem existsUnique_isGloverProd {yL yU z y : ℝ}
    (hz : IsBinary z) (hyL : yL ≤ y) (hyU : y ≤ yU) :
    ∃! w : ℝ, IsGloverProd yL yU z y w :=
  ⟨z * y, (isGloverProd_iff_eq_mul ((isBinary_iff z).mp hz) ⟨hyL, hyU⟩).mpr rfl,
    fun _ hw ↦ hw.eq_mul ((isBinary_iff z).mp hz)⟩

/-- Complement involution symmetry of the Glover–McCormick polytope: `(z, y, w)` satisfies
`IsGloverProd yL yU` if and only if `(1 - z, y, y - w)` does. -/
theorem isGloverProd_one_sub_iff (yL yU z y w : ℝ) :
    IsGloverProd yL yU (1 - z) y (y - w) ↔ IsGloverProd yL yU z y w := by
  simp only [isGloverProd_iff, sub_sub_cancel]
  constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Polyhedral convexity: for fixed `yL, yU`, the Glover–McCormick relaxation set
`{(z, y, w) | IsGloverProd yL yU z y w}` is convex in `ℝ × ℝ × ℝ`. -/
theorem convex_isGloverProd (yL yU : ℝ) :
    Convex ℝ {x : ℝ × ℝ × ℝ | IsGloverProd yL yU x.1 x.2.1 x.2.2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, isGloverProd_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hx hy ⊢
  have h1z : 1 - (a * x.1 + b * y.1) = a * (1 - x.1) + b * (1 - y.1) := by
    calc 1 - (a * x.1 + b * y.1) = (a + b) - (a * x.1 + b * y.1) := by rw [hab]
      _ = a * (1 - x.1) + b * (1 - y.1) := by ring
  rw [h1z]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc yL * (a * x.1 + b * y.1) = a * (yL * x.1) + b * (yL * y.1) := by ring
      _ ≤ a * x.2.2 + b * y.2.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
  · calc a * x.2.2 + b * y.2.2 ≤ a * (yU * x.1) + b * (yU * y.1) :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = yU * (a * x.1 + b * y.1) := by ring
  · calc a * x.2.1 + b * y.2.1 - yU * (a * (1 - x.1) + b * (1 - y.1))
        = a * (x.2.1 - yU * (1 - x.1)) + b * (y.2.1 - yU * (1 - y.1)) := by ring
      _ ≤ a * x.2.2 + b * y.2.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.2.1 hb)
  · calc a * x.2.2 + b * y.2.2 ≤ a * (x.2.1 - yL * (1 - x.1)) + b * (y.2.1 - yL * (1 - y.1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2.2 hb)
      _ = a * x.2.1 + b * y.2.1 - yL * (a * (1 - x.1) + b * (1 - y.1)) := by ring

end GloverProdAPI

/-! ### Nonnegative Big-$M$ McCormick variant -/

section BigMMcCormick

/-- Nonnegative Big-$M$ variant of the McCormick envelope for `z ∈ [0, 1]` and `0 ≤ m ≤ d ≤ M`,
relaxing `p ≤ d - m * (1 - z)` to `p ≤ d`:
`p ≤ M * z`, `p ≤ d`, `m * z ≤ p`, and `d - M * (1 - z) ≤ p`. -/
@[expose]
def IsBigMMcCormick (m M z d p : ℝ) : Prop :=
  p ≤ M * z ∧ p ≤ d ∧ m * z ≤ p ∧ d - M * (1 - z) ≤ p

lemma isBigMMcCormick_def (m M z d p : ℝ) :
    IsBigMMcCormick m M z d p =
      (p ≤ M * z ∧ p ≤ d ∧ m * z ≤ p ∧ d - M * (1 - z) ≤ p) := rfl

@[grind =]
lemma isBigMMcCormick_iff (m M z d p : ℝ) :
    IsBigMMcCormick m M z d p ↔
      p ≤ M * z ∧ p ≤ d ∧ m * z ≤ p ∧ d - M * (1 - z) ≤ p := Iff.rfl

/-- Every `IsGloverProd m M z d p` tuple satisfies the nonnegative Big-$M$ variant whenever `0 ≤ m`
and `z ≤ 1`. -/
theorem IsBigMMcCormick.of_isGloverProd {m M z d p : ℝ}
    (hm : 0 ≤ m) (hz1 : z ≤ 1) (h : IsGloverProd m M z d p) :
    IsBigMMcCormick m M z d p := by
  obtain ⟨h1, h2, h3, h4⟩ := isGloverProd_iff.mp h
  have hsub : d - m * (1 - z) ≤ d := sub_le_self d (mul_nonneg hm (sub_nonneg.mpr hz1))
  exact ⟨h2, h4.trans hsub, h1, h3⟩

/-- When `m = 0`, `IsGloverProd` and `IsBigMMcCormick` coincide identically. -/
theorem isGloverProd_zero_iff_isBigMMcCormick (M z d p : ℝ) :
    IsGloverProd 0 M z d p ↔ IsBigMMcCormick 0 M z d p := by
  simp only [isGloverProd_iff, isBigMMcCormick_iff, zero_mul, sub_zero]
  tauto

/-- Soundness of `IsBigMMcCormick` on `[0, 1] × [m, M]` with `0 ≤ m`: the exact product `z * d`
satisfies `IsBigMMcCormick m M z d (z * d)`. -/
theorem IsBigMMcCormick.of_unitInterval {m M z d : ℝ}
    (hm : 0 ≤ m) (hmd : m ≤ d) (hdM : d ≤ M) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    IsBigMMcCormick m M z d (z * d) :=
  IsBigMMcCormick.of_isGloverProd hm hz1 (isGloverProd_mul_of_mem_Icc ⟨hz0, hz1⟩ ⟨hmd, hdM⟩)

/-- `Set.Icc` form of `IsBigMMcCormick.of_unitInterval`. -/
theorem IsBigMMcCormick.of_mem_Icc {m M z d : ℝ}
    (hm : 0 ≤ m) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc m M) :
    IsBigMMcCormick m M z d (z * d) :=
  IsBigMMcCormick.of_unitInterval hm hd.1 hd.2 hz.1 hz.2

/-- Monotonicity of `IsBigMMcCormick` under widening `[m, M] ⊆ [m', M']` when `0 ≤ z ≤ 1`. -/
theorem IsBigMMcCormick.mono_bounds {m m' M M' z d p : ℝ}
    (h : IsBigMMcCormick m M z d p) (hm : m' ≤ m) (hM : M ≤ M')
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    IsBigMMcCormick m' M' z d p := by
  obtain ⟨h1, h2, h3, h4⟩ := (isBigMMcCormick_iff m M z d p).mp h
  have hz1' : 0 ≤ 1 - z := sub_nonneg.mpr hz1
  have hm_z : m' * z ≤ m * z := mul_le_mul_of_nonneg_right hm hz0
  have hM_z : M * z ≤ M' * z := mul_le_mul_of_nonneg_right hM hz0
  have hM_sub : M * (1 - z) ≤ M' * (1 - z) := mul_le_mul_of_nonneg_right hM hz1'
  exact ⟨h1.trans hM_z, h2, hm_z.trans h3, by linarith⟩

lemma isBigMMcCormick_zero_iff (m M d p : ℝ) :
    IsBigMMcCormick m M 0 d p ↔ p = 0 ∧ 0 ≤ d ∧ d ≤ M := by
  simp only [isBigMMcCormick_iff, mul_zero, sub_zero, mul_one]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have hp0 : p = 0 := le_antisymm h1 h3
    subst hp0
    exact ⟨rfl, h2, by linarith⟩
  · rintro ⟨rfl, hd0, hdM⟩
    exact ⟨le_rfl, hd0, le_rfl, by linarith⟩

lemma isBigMMcCormick_one_iff (m M d p : ℝ) :
    IsBigMMcCormick m M 1 d p ↔ p = d ∧ m ≤ d ∧ d ≤ M := by
  simp only [isBigMMcCormick_iff, mul_one, sub_self, mul_zero, sub_zero]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have hpd : p = d := le_antisymm h2 h4
    subst hpd
    exact ⟨rfl, h3, h1⟩
  · rintro ⟨rfl, hmd, hdM⟩
    exact ⟨hdM, le_rfl, hmd, le_rfl⟩

/-- Unconditional soundness of `IsBigMMcCormick` on binary `z`: whenever `IsBinary z` and
`IsBigMMcCormick m M z d p`, we have `p = z * d`. -/
theorem IsBigMMcCormick.eq_mul {m M z d p : ℝ} (hz : IsBinary z)
    (h : IsBigMMcCormick m M z d p) :
    p = z * d := by
  rcases (isBinary_iff z).mp hz with rfl | rfl
  · rw [isBigMMcCormick_zero_iff] at h; simp [h.1]
  · rw [isBigMMcCormick_one_iff] at h; simp [h.1]

/-- Exactness of `IsBigMMcCormick` on binary `z` under `0 ≤ m ≤ d ≤ M`:
`IsBigMMcCormick m M z d p ↔ p = z * d`. -/
theorem isBigMMcCormick_iff_eq_mul {m M z d p : ℝ}
    (hz : IsBinary z) (hm : 0 ≤ m) (hmd : m ≤ d) (hdM : d ≤ M) :
    IsBigMMcCormick m M z d p ↔ p = z * d := by
  rcases (isBinary_iff z).mp hz with rfl | rfl
  · rw [isBigMMcCormick_zero_iff, zero_mul]
    exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, hm.trans hmd, hdM⟩⟩
  · rw [isBigMMcCormick_one_iff, one_mul]
    exact ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, hmd, hdM⟩⟩

/-- Existence and uniqueness of `p` satisfying `IsBigMMcCormick m M z d p` for binary `z` and
`0 ≤ m ≤ d ≤ M`. -/
theorem existsUnique_isBigMMcCormick {m M z d : ℝ}
    (hz : IsBinary z) (hm : 0 ≤ m) (hmd : m ≤ d) (hdM : d ≤ M) :
    ∃! p : ℝ, IsBigMMcCormick m M z d p :=
  ⟨z * d, (isBigMMcCormick_iff_eq_mul hz hm hmd hdM).mpr rfl,
    fun _ hp ↦ (isBigMMcCormick_iff_eq_mul hz hm hmd hdM).mp hp⟩

/-- Polyhedral convexity: for fixed `m, M`, the Big-$M$ McCormick set
`{(z, d, p) | IsBigMMcCormick m M z d p}` is convex in `ℝ × ℝ × ℝ`. -/
theorem convex_isBigMMcCormick (m M : ℝ) :
    Convex ℝ {x : ℝ × ℝ × ℝ | IsBigMMcCormick m M x.1 x.2.1 x.2.2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, isBigMMcCormick_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] at hx hy ⊢
  have h1z : 1 - (a * x.1 + b * y.1) = a * (1 - x.1) + b * (1 - y.1) := by
    calc 1 - (a * x.1 + b * y.1) = (a + b) - (a * x.1 + b * y.1) := by rw [hab]
      _ = a * (1 - x.1) + b * (1 - y.1) := by ring
  rw [h1z]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc a * x.2.2 + b * y.2.2 ≤ a * (M * x.1) + b * (M * y.1) :=
        add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = M * (a * x.1 + b * y.1) := by ring
  · exact add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
  · calc m * (a * x.1 + b * y.1) = a * (m * x.1) + b * (m * y.1) := by ring
      _ ≤ a * x.2.2 + b * y.2.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.2.1 hb)
  · calc a * x.2.1 + b * y.2.1 - M * (a * (1 - x.1) + b * (1 - y.1))
        = a * (x.2.1 - M * (1 - x.1)) + b * (y.2.1 - M * (1 - y.1)) := by ring
      _ ≤ a * x.2.2 + b * y.2.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2.2 hb)

end BigMMcCormick

/-! ### Finite-sum linearizations and relaxation bounds -/

section FiniteSums

/-- Unweighted finite-sum exactness for `IsGloverProd` on binary `z`. -/
theorem sum_eq_sum_mul_of_isGloverProd {ι : Type*} (s : Finset ι) {yL yU z y w : ι → ℝ}
    (hz : ∀ i ∈ s, IsBinary (z i))
    (h : ∀ i ∈ s, IsGloverProd (yL i) (yU i) (z i) (y i) (w i)) :
    ∑ i ∈ s, w i = ∑ i ∈ s, z i * y i :=
  Finset.sum_congr rfl fun i hi ↦ (h i hi).eq_mul ((isBinary_iff (z i)).mp (hz i hi))

/-- Weighted finite-sum exactness for `IsGloverProd` on binary `z`. -/
theorem sum_mul_eq_sum_mul_of_isGloverProd {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {yL yU z y w : ι → ℝ} (hz : ∀ i ∈ s, IsBinary (z i))
    (h : ∀ i ∈ s, IsGloverProd (yL i) (yU i) (z i) (y i) (w i)) :
    ∑ i ∈ s, c i * w i = ∑ i ∈ s, c i * (z i * y i) :=
  Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).eq_mul ((isBinary_iff (z i)).mp (hz i hi))]

/-- Finset-level finite-sum upper-bound linearization via `IsGloverProd`. -/
theorem finset_sum_mul_isGloverProd_le_iff {ι : Type*} (s : Finset ι)
    (c yL yU z y : ι → ℝ) (α : ℝ) (hz : ∀ i ∈ s, IsBinary (z i))
    (hyL : ∀ i ∈ s, yL i ≤ y i) (hyU : ∀ i ∈ s, y i ≤ yU i) :
    ∑ i ∈ s, c i * (z i * y i) ≤ α ↔
      ∃ w : ι → ℝ, (∀ i ∈ s, IsGloverProd (yL i) (yU i) (z i) (y i) (w i)) ∧
        ∑ i ∈ s, c i * w i ≤ α := by
  constructor
  · intro hα
    refine ⟨fun i ↦ z i * y i, fun i hi ↦ ?_, hα⟩
    exact isGloverProd_mul ((isBinary_iff (z i)).mp (hz i hi)) ⟨hyL i hi, hyU i hi⟩
  · rintro ⟨w, hw, hsum⟩
    rwa [← sum_mul_eq_sum_mul_of_isGloverProd s c hz hw]

/-- Finite-sum equality linearization via `IsGloverProd` over an arbitrary `[Fintype ι]`. -/
theorem sum_mul_isGloverProd_eq_iff {ι : Type*} [Fintype ι]
    (c yL yU z y : ι → ℝ) (α : ℝ) (hz : ∀ i, IsBinary (z i))
    (hyL : ∀ i, yL i ≤ y i) (hyU : ∀ i, y i ≤ yU i) :
    ∑ i : ι, c i * (z i * y i) = α ↔
      ∃ w : ι → ℝ, (∀ i, IsGloverProd (yL i) (yU i) (z i) (y i) (w i)) ∧
        ∑ i : ι, c i * w i = α := by
  constructor
  · intro hα
    refine ⟨fun i ↦ z i * y i, fun i ↦ ?_, hα⟩
    exact isGloverProd_mul ((isBinary_iff (z i)).mp (hz i)) ⟨hyL i, hyU i⟩
  · rintro ⟨w, hw, hsum⟩
    rwa [← sum_mul_eq_sum_mul_of_isGloverProd Finset.univ c (fun i _ ↦ hz i) (fun i _ ↦ hw i)]

/-- Finite-sum upper-bound linearization via `IsGloverProd` over `[Fintype ι]`. -/
theorem sum_mul_isGloverProd_le_iff {ι : Type*} [Fintype ι]
    (c yL yU z y : ι → ℝ) (α : ℝ) (hz : ∀ i, IsBinary (z i))
    (hyL : ∀ i, yL i ≤ y i) (hyU : ∀ i, y i ≤ yU i) :
    ∑ i : ι, c i * (z i * y i) ≤ α ↔
      ∃ w : ι → ℝ, (∀ i, IsGloverProd (yL i) (yU i) (z i) (y i) (w i)) ∧
        ∑ i : ι, c i * w i ≤ α := by
  simpa using finset_sum_mul_isGloverProd_le_iff Finset.univ c yL yU z y α
    (fun i _ ↦ hz i) (fun i _ ↦ hyL i) (fun i _ ↦ hyU i)

/-- Finite-sum lower-bound linearization via `IsGloverProd` over `[Fintype ι]`. -/
theorem le_sum_mul_isGloverProd_iff {ι : Type*} [Fintype ι]
    (c yL yU z y : ι → ℝ) (α : ℝ) (hz : ∀ i, IsBinary (z i))
    (hyL : ∀ i, yL i ≤ y i) (hyU : ∀ i, y i ≤ yU i) :
    α ≤ ∑ i : ι, c i * (z i * y i) ↔
      ∃ w : ι → ℝ, (∀ i, IsGloverProd (yL i) (yU i) (z i) (y i) (w i)) ∧
        α ≤ ∑ i : ι, c i * w i := by
  have hneg := sum_mul_isGloverProd_le_iff (fun i ↦ -c i) yL yU z y (-α) hz hyL hyU
  simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hneg
  exact hneg

/-- Weighted finite-sum exactness for `IsBigMMcCormick` on binary `z`. -/
theorem sum_mul_eq_sum_mul_of_isBigMMcCormick {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {m M z d p : ι → ℝ} (hz : ∀ i ∈ s, IsBinary (z i))
    (h : ∀ i ∈ s, IsBigMMcCormick (m i) (M i) (z i) (d i) (p i)) :
    ∑ i ∈ s, w i * p i = ∑ i ∈ s, w i * (z i * d i) :=
  Finset.sum_congr rfl fun i hi ↦ by rw [(h i hi).eq_mul (hz i hi)]

/-- Finite-sum equality linearization via `IsBigMMcCormick` over `[Fintype ι]` under
`0 ≤ m i ≤ d i ≤ M i`. -/
theorem sum_mul_isBigMMcCormick_eq_iff {ι : Type*} [Fintype ι]
    (w m M z d : ι → ℝ) (α : ℝ) (hz : ∀ i, IsBinary (z i))
    (hm : ∀ i, 0 ≤ m i) (hmd : ∀ i, m i ≤ d i) (hdM : ∀ i, d i ≤ M i) :
    ∑ i : ι, w i * (z i * d i) = α ↔
      ∃ p : ι → ℝ, (∀ i, IsBigMMcCormick (m i) (M i) (z i) (d i) (p i)) ∧
        ∑ i : ι, w i * p i = α := by
  constructor
  · intro hα
    exact ⟨fun i ↦ z i * d i,
      fun i ↦ IsBigMMcCormick.of_unitInterval (hm i) (hmd i) (hdM i) (hz i).nonneg (hz i).le_one,
      hα⟩
  · rintro ⟨p, hp, hsum⟩
    rwa [← sum_mul_eq_sum_mul_of_isBigMMcCormick Finset.univ w (fun i _ ↦ hz i)
      (fun i _ ↦ hp i)]

/-- Finite-sum upper-bound linearization via `IsBigMMcCormick` over `[Fintype ι]` under
`0 ≤ m i ≤ d i ≤ M i`. -/
theorem sum_mul_isBigMMcCormick_le_iff {ι : Type*} [Fintype ι]
    (w m M z d : ι → ℝ) (α : ℝ) (hz : ∀ i, IsBinary (z i))
    (hm : ∀ i, 0 ≤ m i) (hmd : ∀ i, m i ≤ d i) (hdM : ∀ i, d i ≤ M i) :
    ∑ i : ι, w i * (z i * d i) ≤ α ↔
      ∃ p : ι → ℝ, (∀ i, IsBigMMcCormick (m i) (M i) (z i) (d i) (p i)) ∧
        ∑ i : ι, w i * p i ≤ α := by
  constructor
  · intro hα
    exact ⟨fun i ↦ z i * d i,
      fun i ↦ IsBigMMcCormick.of_unitInterval (hm i) (hmd i) (hdM i) (hz i).nonneg (hz i).le_one,
      hα⟩
  · rintro ⟨p, hp, hsum⟩
    rwa [← sum_mul_eq_sum_mul_of_isBigMMcCormick Finset.univ w (fun i _ ↦ hz i)
      (fun i _ ↦ hp i)]

/-- Finite-sum lower-bound linearization via `IsBigMMcCormick` over `[Fintype ι]` under
`0 ≤ m i ≤ d i ≤ M i`. -/
theorem le_sum_mul_isBigMMcCormick_iff {ι : Type*} [Fintype ι]
    (w m M z d : ι → ℝ) (α : ℝ) (hz : ∀ i, IsBinary (z i))
    (hm : ∀ i, 0 ≤ m i) (hmd : ∀ i, m i ≤ d i) (hdM : ∀ i, d i ≤ M i) :
    α ≤ ∑ i : ι, w i * (z i * d i) ↔
      ∃ p : ι → ℝ, (∀ i, IsBigMMcCormick (m i) (M i) (z i) (d i) (p i)) ∧
        α ≤ ∑ i : ι, w i * p i := by
  have hneg := sum_mul_isBigMMcCormick_le_iff (fun i ↦ -w i) m M z d (-α) hz hm hmd hdM
  simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff] at hneg
  exact hneg

/-- Finite-sum LP-relaxation lower bound: any Glover–McCormick-feasible family `w` dominates the
sum of the pointwise lower envelopes `max (yL i * z i) (y i - yU i * (1 - z i))`. -/
theorem sum_max_le_sum_of_isGloverProd {ι : Type*} (s : Finset ι) {yL yU z y w : ι → ℝ}
    (h : ∀ i ∈ s, IsGloverProd (yL i) (yU i) (z i) (y i) (w i)) :
    ∑ i ∈ s, max (yL i * z i) (y i - yU i * (1 - z i)) ≤ ∑ i ∈ s, w i :=
  Finset.sum_le_sum fun i hi ↦
    ((isGloverProd_iff_max_le_and_le_min (yL i) (yU i) (z i) (y i) (w i)).mp (h i hi)).1

/-- Finite-sum LP-relaxation upper bound: any Glover–McCormick-feasible family `w` is bounded
above by the sum of the pointwise upper envelopes `min (yU i * z i) (y i - yL i * (1 - z i))`. -/
theorem sum_le_sum_min_of_isGloverProd {ι : Type*} (s : Finset ι) {yL yU z y w : ι → ℝ}
    (h : ∀ i ∈ s, IsGloverProd (yL i) (yU i) (z i) (y i) (w i)) :
    ∑ i ∈ s, w i ≤ ∑ i ∈ s, min (yU i * z i) (y i - yL i * (1 - z i)) :=
  Finset.sum_le_sum fun i hi ↦
    ((isGloverProd_iff_max_le_and_le_min (yL i) (yU i) (z i) (y i) (w i)).mp (h i hi)).2

end FiniteSums

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Fractional LP-relaxation gap witness: `(z, m, M, d, p) = (1 / 2, 0, 2, 1, 0)` satisfies both
`IsGloverProd` and `IsBigMMcCormick` within `[0, 1] × [0, 2]`, yet `p ≠ z * d`. -/
private theorem nonnegBigM_fractional_gap_witness :
    IsGloverProd 0 2 (1 / 2) 1 0 ∧ IsBigMMcCormick 0 2 (1 / 2) 1 0 ∧
      (0 : ℝ) ≠ (1 / 2 : ℝ) * 1 := by
  simp only [isGloverProd_iff, isBigMMcCormick_iff]
  norm_num

/-- Strict LP-relaxation separation between `IsBigMMcCormick` and `IsGloverProd` when `0 < m`:
`(z, m, M, d, p) = (1 / 2, 2, 4, 2, 2)` satisfies `IsBigMMcCormick`, yet violates
`p ≤ d - m * (1 - z)` and therefore fails `IsGloverProd`. -/
private theorem bigMMcCormick_strict_relaxation_witness :
    IsBigMMcCormick 2 4 (1 / 2) 2 2 ∧
      ¬ ((2 : ℝ) ≤ 2 - 2 * (1 - (1 / 2 : ℝ))) ∧
      ¬ IsGloverProd 2 4 (1 / 2) 2 2 := by
  simp only [isBigMMcCormick_iff, isGloverProd_iff]
  norm_num

/-- Counterexample showing the sign in `d - M * (1 - z) ≤ p` cannot be flipped to
`p ≤ d - M * (1 - z)`: at `z = 0, m = 0, M = 5, d = 1, p = 0`, the true product `p = z * d`
satisfies `IsGloverProd`, violates `p ≤ d - M * (1 - z)`, and in fact no `p'` satisfies the
flipped inequality system. -/
private theorem gloverProd_flipped_lower_bound_witness :
    IsBinary (0 : ℝ) ∧ IsGloverProd 0 5 0 1 0 ∧
      ¬ ((0 : ℝ) ≤ 1 - 5 * (1 - 0)) ∧
      ∀ p : ℝ, ¬ (0 * 0 ≤ p ∧ p ≤ 5 * 0 ∧ p ≤ 1 - 0 * (1 - 0) ∧ p ≤ 1 - 5 * (1 - 0)) := by
  refine ⟨isBinary_zero, ?_, by norm_num, fun p ⟨h1, _, _, h4⟩ ↦ by linarith [h1, h4]⟩
  simp only [isGloverProd_iff]
  norm_num

/-- Necessity of `0 ≤ m` for `IsBigMMcCormick`: at `m = -1, M = 1, z = 0, d = -1, p = 0`, the
true product `p = z * d` satisfies `IsGloverProd`, yet fails `IsBigMMcCormick`. -/
private theorem bigMMcCormick_neg_lower_bound_witness :
    IsBinary (0 : ℝ) ∧ IsGloverProd (-1) 1 0 (-1) 0 ∧
      ¬ IsBigMMcCormick (-1) 1 0 (-1) 0 := by
  refine ⟨isBinary_zero, ?_, ?_⟩
  · simp only [isGloverProd_iff]; norm_num
  · simp only [isBigMMcCormick_iff]; norm_num

end Witnesses

end PaperLib.Optimization
