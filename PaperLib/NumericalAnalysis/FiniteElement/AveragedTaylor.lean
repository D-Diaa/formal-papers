module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Banach-Space-Valued Multivariate and Ball-Averaged Taylor Polynomials

This module develops Banach-space-valued multivariate Fréchet Taylor polynomials, multi-index
coordinate expansions on `EuclideanSpace ℝ (Fin d)`, and Brenner–Scott ball-averaged Taylor
polynomials and integral remainder formulas on open convex domains:

* `AveragedTaylor.frechetTaylorPoly`: Banach-space-valued Taylor polynomial of degree `< g`
  centered at `y` and evaluated at `x`, with evaluation identities, linearity, polynomial
  reproduction, and exact interval and set integral remainder formulas
  (`AveragedTaylor.sub_frechetTaylorPoly_eq_intervalIntegral`,
  `AveragedTaylor.sub_frechetTaylorPoly_eq_integral`).
* `AveragedTaylor.multiIndexAbs`, `AveragedTaylor.multiIndexFactorial`,
  `AveragedTaylor.multiIndexPow`, `AveragedTaylor.multiIndicesOfDeg`,
  `AveragedTaylor.tupleOfMultiIndex`, `AveragedTaylor.coordPartialDeriv`,
  `AveragedTaylor.iteratedCoordDeriv`: coordinate multi-index combinatorics and partial derivatives
  on `EuclideanSpace ℝ (Fin d)`, the multinomial Fréchet expansion
  `AveragedTaylor.inv_factorial_smul_iteratedFDeriv_eq_sum`, and multi-index integral remainder
  identities (`AveragedTaylor.sub_frechetTaylorPoly_eq_multiIndex_integral`,
  `AveragedTaylor.sub_eq_sum_coordPartialDeriv_integral`).
* `AveragedTaylor.averagedTaylorPoly`, `AveragedTaylor.averagedTaylorRemainder`,
  `AveragedTaylor.ballMollifier`: measure-averaged Taylor polynomials, remainders, constant and
  degree-`< g` reproduction, order-one center independence and two-point difference identity,
  Brenner–Scott integral remainder representations
  (`AveragedTaylor.averagedTaylorRemainder_eq_multiIndex_integral`,
  `AveragedTaylor.averagedTaylorRemainder_one_eq`), pointwise first-order norm bounds, smooth
  normalized ball mollifier existence (`AveragedTaylor.exists_smooth_mollifier_ball`), quadratic
  order-factor sharpness, and planar non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `AveragedTaylor.frechetTaylorPoly`, `AveragedTaylor.sub_frechetTaylorPoly_eq_intervalIntegral`,
  `AveragedTaylor.sub_frechetTaylorPoly_eq_integral`
* `AveragedTaylor.multiIndexAbs`, `AveragedTaylor.multiIndexFactorial`,
  `AveragedTaylor.multiIndexPow`, `AveragedTaylor.multiIndicesOfDeg`,
  `AveragedTaylor.tupleOfMultiIndex`, `AveragedTaylor.coordPartialDeriv`,
  `AveragedTaylor.iteratedCoordDeriv`, `AveragedTaylor.inv_factorial_smul_iteratedFDeriv_eq_sum`,
  `AveragedTaylor.sub_frechetTaylorPoly_eq_multiIndex_integral`,
  `AveragedTaylor.sub_eq_sum_coordPartialDeriv_integral`
* `AveragedTaylor.averagedTaylorPoly`, `AveragedTaylor.averagedTaylorRemainder`,
  `AveragedTaylor.ballMollifier`, `AveragedTaylor.exists_smooth_mollifier_ball`,
  `AveragedTaylor.averagedTaylorRemainder_eq_multiIndex_integral`,
  `AveragedTaylor.averagedTaylorRemainder_one_eq`,
  `AveragedTaylor.norm_averagedTaylorRemainder_one_le`,
  `AveragedTaylor.norm_averagedTaylorRemainder_one_sq_le_of_bound`,
  `AveragedTaylor.norm_sub_sq_le_of_coordPartialDeriv_le`
-/

@[expose] public section

noncomputable section

open Finset Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace AveragedTaylor

/-! ### Section 1: Banach-Space-Valued Fréchet Taylor Polynomial and Integral Remainder -/
section FrechetTaylorPoly

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Banach-space-valued Fréchet Taylor polynomial of degree strictly less than `g` of `f : E → F`
centered at `y` and evaluated at `x`:
`T_y^g f(x) = ∑_{k < g} (k!)⁻¹ • D^k f(y)(x - y, …, x - y)`. -/
def frechetTaylorPoly (g : ℕ) (f : E → F) (y x : E) : F :=
  ∑ k ∈ Finset.range g, ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f y (fun _ ↦ x - y)

theorem frechetTaylorPoly_def (g : ℕ) (f : E → F) (y x : E) :
    frechetTaylorPoly g f y x =
      ∑ k ∈ Finset.range g, ((k.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ k f y (fun _ ↦ x - y) := rfl

@[simp, grind =] theorem frechetTaylorPoly_zero (f : E → F) (y x : E) :
    frechetTaylorPoly 0 f y x = 0 := by simp [frechetTaylorPoly]

@[simp, grind =] theorem frechetTaylorPoly_one (f : E → F) (y x : E) :
    frechetTaylorPoly 1 f y x = f y := by simp [frechetTaylorPoly]

/-- Separating off the degree-`g` homogeneous Fréchet term in `frechetTaylorPoly (g + 1)`. -/
theorem frechetTaylorPoly_succ (g : ℕ) (f : E → F) (y x : E) :
    frechetTaylorPoly (g + 1) f y x = frechetTaylorPoly g f y x +
      ((g.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ g f y (fun _ ↦ x - y) := Finset.sum_range_succ _ g

/-- First-order affine Fréchet Taylor polynomial (`g = 2`):
`T_y^2 f(x) = f y + Df(y)(x - y)`. -/
theorem frechetTaylorPoly_two (f : E → F) (y x : E) :
    frechetTaylorPoly 2 f y x = f y + fderiv ℝ f y (x - y) := by
  rw [frechetTaylorPoly_succ, frechetTaylorPoly_one]; simp [iteratedFDeriv_one_apply]

/-- Evaluating `frechetTaylorPoly g f y` at the expansion center `y` recovers `f y` when
`1 ≤ g`. -/
@[simp] theorem frechetTaylorPoly_self {g : ℕ} (hg : 1 ≤ g) (f : E → F) (y : E) :
    frechetTaylorPoly g f y y = f y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hg)
  rw [frechetTaylorPoly_def, Finset.sum_range_succ']
  have hzero : ∑ k ∈ Finset.range m, (((k + 1).factorial : ℝ)⁻¹) •
      iteratedFDeriv ℝ (k + 1) f y (fun _ : Fin (k + 1) ↦ y - y) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hmap : iteratedFDeriv ℝ (k + 1) f y (fun _ : Fin (k + 1) ↦ (0 : E)) = 0 :=
      (iteratedFDeriv ℝ (k + 1) f y).map_coord_zero 0 rfl
    rw [sub_self, hmap, smul_zero]
  rw [hzero, zero_add]; simp

@[simp, grind =] theorem frechetTaylorPoly_zero_fun (g : ℕ) (y x : E) :
    frechetTaylorPoly g (0 : E → F) y x = 0 := by simp [frechetTaylorPoly]

@[simp] theorem frechetTaylorPoly_neg (g : ℕ) (f : E → F) (y x : E) :
    frechetTaylorPoly g (-f) y x = -frechetTaylorPoly g f y x := by
  rw [frechetTaylorPoly_def, frechetTaylorPoly_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iteratedFDeriv_neg_apply, neg_apply, smul_neg]

/-- For `1 ≤ g`, the Fréchet Taylor polynomial of a constant map `fun _ ↦ c` reproduces `c`. -/
@[simp] theorem frechetTaylorPoly_const {g : ℕ} (hg : 1 ≤ g) (c : F) (y x : E) :
    frechetTaylorPoly g (fun _ : E ↦ c) y x = c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hg)
  rw [frechetTaylorPoly_def, Finset.sum_range_succ']; simp [iteratedFDeriv_succ_const]

/-- Pointwise additivity of `frechetTaylorPoly` when `f₁` and `f₂` are `C^g` at `y`. -/
theorem frechetTaylorPoly_add_of_contDiffAt {g : ℕ} {f₁ f₂ : E → F} {y : E}
    (hf₁ : ContDiffAt ℝ g f₁ y) (hf₂ : ContDiffAt ℝ g f₂ y) (x : E) :
    frechetTaylorPoly g (f₁ + f₂) y x =
      frechetTaylorPoly g f₁ y x + frechetTaylorPoly g f₂ y x := by
  rw [frechetTaylorPoly_def, frechetTaylorPoly_def, frechetTaylorPoly_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : (k : ℕ∞ω) ≤ g := mod_cast (Finset.mem_range.mp hk).le
  rw [iteratedFDeriv_add_apply (hf₁.of_le hk_le) (hf₂.of_le hk_le), add_apply, smul_add]

/-- Additivity of `frechetTaylorPoly` on an open set `U` where `f₁` and `f₂` are `C^g`. -/
theorem frechetTaylorPoly_add {g : ℕ} {f₁ f₂ : E → F} {U : Set E} (hU : IsOpen U) {y : E}
    (hy : y ∈ U) (hf₁ : ContDiffOn ℝ g f₁ U) (hf₂ : ContDiffOn ℝ g f₂ U) (x : E) :
    frechetTaylorPoly g (f₁ + f₂) y x = frechetTaylorPoly g f₁ y x + frechetTaylorPoly g f₂ y x :=
  frechetTaylorPoly_add_of_contDiffAt (hf₁.contDiffAt (hU.mem_nhds hy))
    (hf₂.contDiffAt (hU.mem_nhds hy)) x

/-- Pointwise scalar homogeneity of `frechetTaylorPoly` when `f` is `C^g` at `y`. -/
theorem frechetTaylorPoly_smul_of_contDiffAt {g : ℕ} (c : ℝ) {f : E → F} {y : E}
    (hf : ContDiffAt ℝ g f y) (x : E) :
    frechetTaylorPoly g (c • f) y x = c • frechetTaylorPoly g f y x := by
  rw [frechetTaylorPoly_def, frechetTaylorPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : (k : ℕ∞ω) ≤ g := mod_cast (Finset.mem_range.mp hk).le
  rw [iteratedFDeriv_const_smul_apply (hf.of_le hk_le), smul_apply, smul_comm]

/-- Scalar homogeneity of `frechetTaylorPoly` on an open set `U` where `f` is `C^g`. -/
theorem frechetTaylorPoly_smul {g : ℕ} (c : ℝ) {f : E → F} {U : Set E} (hU : IsOpen U) {y : E}
    (hy : y ∈ U) (hf : ContDiffOn ℝ g f U) (x : E) :
    frechetTaylorPoly g (c • f) y x = c • frechetTaylorPoly g f y x :=
  frechetTaylorPoly_smul_of_contDiffAt c (hf.contDiffAt (hU.mem_nhds hy)) x

/-- Pointwise subtractivity of `frechetTaylorPoly` when `f₁` and `f₂` are `C^g` at `y`. -/
theorem frechetTaylorPoly_sub_of_contDiffAt {g : ℕ} {f₁ f₂ : E → F} {y : E}
    (hf₁ : ContDiffAt ℝ g f₁ y) (hf₂ : ContDiffAt ℝ g f₂ y) (x : E) :
    frechetTaylorPoly g (f₁ - f₂) y x =
      frechetTaylorPoly g f₁ y x - frechetTaylorPoly g f₂ y x := by
  have hneg : ContDiffAt ℝ g (-f₂) y := hf₂.neg
  have hsub : f₁ - f₂ = f₁ + -f₂ := sub_eq_add_neg f₁ f₂
  rw [hsub, frechetTaylorPoly_add_of_contDiffAt hf₁ hneg x, frechetTaylorPoly_neg,
    ← sub_eq_add_neg]

/-- Subtractivity of `frechetTaylorPoly` on an open set `U` where `f₁` and `f₂` are `C^g`. -/
theorem frechetTaylorPoly_sub {g : ℕ} {f₁ f₂ : E → F} {U : Set E} (hU : IsOpen U) {y : E}
    (hy : y ∈ U) (hf₁ : ContDiffOn ℝ g f₁ U) (hf₂ : ContDiffOn ℝ g f₂ U) (x : E) :
    frechetTaylorPoly g (f₁ - f₂) y x = frechetTaylorPoly g f₁ y x - frechetTaylorPoly g f₂ y x :=
  frechetTaylorPoly_sub_of_contDiffAt (hf₁.contDiffAt (hU.mem_nhds hy))
    (hf₂.contDiffAt (hU.mem_nhds hy)) x
end FrechetTaylorPoly
section FrechetTaylorRemainder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Banach-space-valued integral Taylor remainder** (interval-integral form): for `1 ≤ g` and
`f : E → F` of class `C^g` on an open convex set `U` containing `x` and `y`,
`f x - T_y^g f(x) = ∫_{z=0}^1 (g * z^(g - 1) / g!) • D^g f(x + z • (y - x))(x - y, …, x - y)`. -/
theorem sub_frechetTaylorPoly_eq_intervalIntegral {g : ℕ} (hg : 1 ≤ g) {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    {f : E → F} (hf : ContDiffOn ℝ g f U) :
    f x - frechetTaylorPoly g f y x =
      ∫ z in (0 : ℝ)..1, ((g : ℝ) * z ^ (g - 1) / (g.factorial : ℝ)) •
        iteratedFDeriv ℝ g f (x + z • (y - x)) (fun _ ↦ x - y) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hg)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1) f (y + t • (x - y)) := fun t ht ↦
    hf.contDiffAt (hU.mem_nhds (hconv.add_smul_sub_mem hy hx ht))
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (x := y) (y := x - y) (n := n) hseg
  rw [add_sub_cancel, ← frechetTaylorPoly_def (n + 1) f y x] at htaylor
  have hsub : f x - frechetTaylorPoly (n + 1) f y x = (n.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (y + t • (x - y)) (fun _ ↦ x - y) :=
    sub_eq_of_eq_add' htaylor
  rw [hsub]
  simp_rw [show ∀ t : ℝ, y + t • (x - y) = x + (1 - t) • (y - x) from fun t ↦ by module]
  have hchg := intervalIntegral.integral_comp_sub_left
    (fun z : ℝ ↦ z ^ n • iteratedFDeriv ℝ (n + 1) f (x + z • (y - x)) (fun _ ↦ x - y))
    (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero] at hchg
  rw [hchg, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [smul_smul, show n.succ - 1 = n from rfl, show n + 1 = n.succ from rfl]; congr 1
  have hfac : (n.succ.factorial : ℝ) = (n.succ : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hn1 : (n.succ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [hfac, mul_div_mul_left _ _ hn1, div_eq_inv_mul]

/-- **Banach-space-valued integral Taylor remainder** (set-integral form on `Set.Icc 0 1`): for
`1 ≤ g` and `f : E → F` of class `C^g` on an open convex set `U` containing `x` and `y`,
`f x - T_y^g f(x) = ∫ z in Set.Icc 0 1, (g * z^(g - 1) / g!) • D^g f(x + z • (y - x))(x - y)`. -/
theorem sub_frechetTaylorPoly_eq_integral {g : ℕ} (hg : 1 ≤ g) {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    {f : E → F} (hf : ContDiffOn ℝ g f U) :
    f x - frechetTaylorPoly g f y x =
      ∫ z in Set.Icc (0 : ℝ) 1, ((g : ℝ) * z ^ (g - 1) / (g.factorial : ℝ)) •
        iteratedFDeriv ℝ g f (x + z • (y - x)) (fun _ ↦ x - y) := by
  rw [sub_frechetTaylorPoly_eq_intervalIntegral hg hU hconv hx hy hf,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- **Exact polynomial reproduction**: if `f : E → F` is `C^g` (`1 ≤ g`) on an open convex set `U`
and its `g`-th Fréchet derivative vanishes on `U`, then `frechetTaylorPoly g f y x = f x` for all
`x, y ∈ U`. -/
theorem frechetTaylorPoly_eq_self_of_iteratedFDeriv_eq_zero {g : ℕ} (hg : 1 ≤ g) {U : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    {f : E → F} (hf : ContDiffOn ℝ g f U) (hzero : ∀ z ∈ U, iteratedFDeriv ℝ g f z = 0) :
    frechetTaylorPoly g f y x = f x := by
  have hrem := sub_frechetTaylorPoly_eq_integral hg hU hconv hx hy hf
  have hint : ∫ z in Set.Icc (0 : ℝ) 1, ((g : ℝ) * z ^ (g - 1) / (g.factorial : ℝ)) •
      iteratedFDeriv ℝ g f (x + z • (y - x)) (fun _ ↦ x - y) = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      simp [hzero _ (hconv.add_smul_sub_mem hx hy hz)]
  rw [hint] at hrem; exact (sub_eq_zero.mp hrem).symm
end FrechetTaylorRemainder

/-! ### Section 2: Coordinate Multi-Index Specialization on `EuclideanSpace ℝ (Fin d)` -/
section MultiIndexCombinatorics

/-- Total degree `|α| = ∑ i, α i` of a coordinate multi-index `α : Fin d → ℕ`. -/
def multiIndexAbs {d : ℕ} (α : Fin d → ℕ) : ℕ := ∑ i, α i

theorem multiIndexAbs_def {d : ℕ} (α : Fin d → ℕ) : multiIndexAbs α = ∑ i, α i := rfl

@[simp, grind =] theorem multiIndexAbs_zero {d : ℕ} : multiIndexAbs (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexAbs]

@[simp, grind =] theorem multiIndexAbs_add {d : ℕ} (α β : Fin d → ℕ) :
    multiIndexAbs (α + β) = multiIndexAbs α + multiIndexAbs β := by
  simp [multiIndexAbs, Finset.sum_add_distrib]

@[simp, grind =] theorem multiIndexAbs_single {d : ℕ} (i : Fin d) (k : ℕ) :
    multiIndexAbs (Pi.single i k) = k := by simp [multiIndexAbs]

@[simp, grind =] theorem multiIndexAbs_eq_zero_iff {d : ℕ} {α : Fin d → ℕ} :
    multiIndexAbs α = 0 ↔ α = 0 := by
  rw [multiIndexAbs_def, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ by simp [h]⟩

/-- Multi-index factorial `α! = ∏ i, (α i)!` of `α : Fin d → ℕ`. -/
def multiIndexFactorial {d : ℕ} (α : Fin d → ℕ) : ℕ := ∏ i, (α i).factorial

theorem multiIndexFactorial_def {d : ℕ} (α : Fin d → ℕ) :
    multiIndexFactorial α = ∏ i, (α i).factorial := rfl

@[simp, grind =] theorem multiIndexFactorial_zero {d : ℕ} :
    multiIndexFactorial (0 : Fin d → ℕ) = 1 := by simp [multiIndexFactorial]

@[simp, grind =] theorem multiIndexFactorial_single {d : ℕ} (i : Fin d) (k : ℕ) :
    multiIndexFactorial (Pi.single i k) = k.factorial := by
  rw [multiIndexFactorial_def,
    Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

/-- Every multi-index factorial `α!` is strictly positive. -/
theorem multiIndexFactorial_pos {d : ℕ} (α : Fin d → ℕ) : 0 < multiIndexFactorial α :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

theorem multiIndexFactorial_ne_zero {d : ℕ} (α : Fin d → ℕ) : multiIndexFactorial α ≠ 0 :=
  (multiIndexFactorial_pos α).ne'

/-- Coordinate monomial `v^α = ∏ i, (v i) ^ (α i)` on `EuclideanSpace ℝ (Fin d)`. -/
def multiIndexPow {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) : ℝ :=
  ∏ i, (v i) ^ (α i)

theorem multiIndexPow_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) :
    multiIndexPow v α = ∏ i, (v i) ^ (α i) := rfl

@[simp, grind =] theorem multiIndexPow_zero {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    multiIndexPow v 0 = 1 := by simp [multiIndexPow]

@[simp, grind =] theorem multiIndexPow_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (k : ℕ) : multiIndexPow v (Pi.single i k) = (v i) ^ k := by
  rw [multiIndexPow_def,
    Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp

theorem multiIndexPow_single_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    multiIndexPow v (Pi.single i 1) = v i := by simp

@[simp, grind =] theorem multiIndexPow_add {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (α β : Fin d → ℕ) : multiIndexPow v (α + β) = multiIndexPow v α * multiIndexPow v β := by
  simp [multiIndexPow, pow_add, Finset.prod_mul_distrib]

private def coordList {d : ℕ} (α : Fin d → ℕ) : List (Fin d) :=
  (List.ofFn fun i : Fin d ↦ List.replicate (α i) i).flatten

private lemma length_coordList {d : ℕ} (α : Fin d → ℕ) :
    (coordList α).length = multiIndexAbs α := by
  rw [coordList, List.length_flatten, List.map_ofFn, List.sum_ofFn, multiIndexAbs_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma count_coordList {d : ℕ} (α : Fin d → ℕ) (j : Fin d) :
    (coordList α).count j = α j := by
  rw [coordList, List.count_flatten, List.map_ofFn, List.sum_ofFn, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [List.count_replicate, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma card_filter_eq_count_list {d : ℕ} (j : Fin d) :
    ∀ l : List (Fin d), (Finset.univ.filter fun k : Fin l.length ↦ l[k.1] = j).card = l.count j
  | [] => by simp
  | a :: t => by
    rw [Finset.card_filter]
    change (∑ i : Fin (t.length + 1), if (a :: t)[i.1] = j then 1 else 0) = List.count j (a :: t)
    rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin t.length, if (a :: t)[i.succ.1] = j then 1 else 0) = t.count j := by
      simpa only [Fin.val_succ, List.getElem_cons_succ, ← Finset.card_filter] using
        card_filter_eq_count_list j t
    rw [htail, List.count_cons]; by_cases h : a = j <;> simp [h, add_comm]

/-- Canonical ordered coordinate tuple of length `multiIndexAbs α` in which each index `i : Fin d`
appears with multiplicity `α i`. -/
@[no_expose]
def tupleOfMultiIndex {d : ℕ} (α : Fin d → ℕ) : Fin (multiIndexAbs α) → Fin d :=
  fun k ↦ (coordList α)[k.1]'(by rw [length_coordList]; exact k.2)

/-- In `tupleOfMultiIndex α`, each coordinate `j : Fin d` occurs exactly `α j` times. -/
theorem card_tupleOfMultiIndex_eq {d : ℕ} (α : Fin d → ℕ) (j : Fin d) :
    (Finset.univ.filter fun k : Fin (multiIndexAbs α) ↦ tupleOfMultiIndex α k = j).card = α j := by
  rw [← count_coordList α j, ← card_filter_eq_count_list j (coordList α)]
  have hcast : ∀ (m : ℕ) (hm : m = (coordList α).length) (f : Fin m → Fin d),
      (∀ k : Fin m, f k = (coordList α)[k.1]'(hm ▸ k.2)) →
      (Finset.univ.filter fun k : Fin m ↦ f k = j).card =
        (Finset.univ.filter fun k : Fin (coordList α).length ↦ (coordList α)[k.1] = j).card := by
    rintro _ rfl f hf; congr 1; ext k; simp [hf k]
  exact hcast (multiIndexAbs α) (length_coordList α).symm (tupleOfMultiIndex α) fun _ ↦ rfl

private def coordHistogram {d g : ℕ} (σ : Fin g → Fin d) : Fin d → ℕ :=
  fun i ↦ (Finset.univ.filter fun k : Fin g ↦ σ k = i).card

private lemma multiIndexAbs_coordHistogram {d g : ℕ} (σ : Fin g → Fin d) :
    multiIndexAbs (coordHistogram σ) = g := by
  rw [multiIndexAbs_def]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin g)))
    (t := (Finset.univ : Finset (Fin d))) (f := σ) (fun _ _ ↦ Finset.mem_univ _)
  simpa [coordHistogram] using hfib.symm

/-- Finite set of all coordinate multi-indices `α : Fin d → ℕ` of total degree `|α| = g`. -/
def multiIndicesOfDeg (d g : ℕ) : Finset (Fin d → ℕ) :=
  Finset.univ.image fun σ : Fin g → Fin d ↦ fun i ↦ (Finset.univ.filter fun k ↦ σ k = i).card

theorem multiIndicesOfDeg_def (d g : ℕ) :
    multiIndicesOfDeg d g =
      Finset.univ.image fun σ : Fin g → Fin d ↦ fun i ↦ (Finset.univ.filter fun k ↦ σ k = i).card :=
  rfl

@[simp, grind =] theorem mem_multiIndicesOfDeg_iff {d g : ℕ} {α : Fin d → ℕ} :
    α ∈ multiIndicesOfDeg d g ↔ multiIndexAbs α = g := by
  rw [multiIndicesOfDeg_def, Finset.mem_image]; constructor
  · rintro ⟨σ, -, rfl⟩; exact multiIndexAbs_coordHistogram σ
  · intro hα
    let e : Fin g ≃ Fin (multiIndexAbs α) := finCongr hα.symm
    refine ⟨fun k ↦ tupleOfMultiIndex α (e k), Finset.mem_univ _, funext fun j ↦ ?_⟩
    rw [← card_tupleOfMultiIndex_eq α j]
    refine Finset.card_bij (fun k _ ↦ e k) (fun k hk ↦ by simpa using hk)
      (fun _ _ _ _ h ↦ e.injective h) fun k hk ↦ ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩

@[simp] theorem multiIndicesOfDeg_zero (d : ℕ) : multiIndicesOfDeg d 0 = {0} := by ext α; simp

/-- At degree `g = 1`, `multiIndicesOfDeg d 1` is the image of `Fin d` under `i ↦ Pi.single i 1`. -/
theorem multiIndicesOfDeg_one (d : ℕ) :
    multiIndicesOfDeg d 1 = Finset.univ.image fun i : Fin d ↦ Pi.single i 1 := by
  ext α; rw [mem_multiIndicesOfDeg_iff, Finset.mem_image]; constructor
  · intro hα
    have hne : ∃ i : Fin d, α i ≠ 0 := by
      by_contra! hall; have h0 : multiIndexAbs α = 0 := by simp [multiIndexAbs_def, hall]
      omega
    obtain ⟨i, hi⟩ := hne; refine ⟨i, Finset.mem_univ i, funext fun j ↦ ?_⟩
    have hsplit : α i + ∑ k ∈ Finset.univ.erase i, α k = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), ← multiIndexAbs_def, hα]
    have hai : α i = 1 := by omega
    have hrest : ∀ k ∈ Finset.univ.erase i, α k = 0 := Finset.sum_eq_zero_iff.mp (by omega)
    by_cases hji : j = i
    · subst hji; simp [hai]
    · simp [hji, hrest j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
  · rintro ⟨i, -, rfl⟩; simp
end MultiIndexCombinatorics
section CoordDerivatives

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Coordinate partial derivative `∂_i f(z) = Df(z)(e_i)` along the `i`-th standard Euclidean basis
vector `EuclideanSpace.single i 1`. -/
def coordPartialDeriv {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (z : EuclideanSpace ℝ (Fin d)) : F := fderiv ℝ f z (EuclideanSpace.single i 1)

theorem coordPartialDeriv_def {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (z : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i f z = fderiv ℝ f z (EuclideanSpace.single i 1) := rfl

@[simp, grind =] theorem coordPartialDeriv_zero {d : ℕ} (i : Fin d)
    (z : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i (0 : EuclideanSpace ℝ (Fin d) → F) z = 0 := by simp [coordPartialDeriv]

@[simp] theorem coordPartialDeriv_const {d : ℕ} (i : Fin d) (c : F)
    (z : EuclideanSpace ℝ (Fin d)) :
    coordPartialDeriv i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) z = 0 := by simp [coordPartialDeriv]

/-- Iterated coordinate partial derivative `D^α f(z)` of order `|α|`, defined by evaluating
`iteratedFDeriv ℝ (multiIndexAbs α) f z` on the canonical basis tuple `tupleOfMultiIndex α`. -/
def iteratedCoordDeriv {d : ℕ} (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → F)
    (z : EuclideanSpace ℝ (Fin d)) : F :=
  iteratedFDeriv ℝ (multiIndexAbs α) f z fun k ↦ EuclideanSpace.single (tupleOfMultiIndex α k) 1

theorem iteratedCoordDeriv_def {d : ℕ} (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → F)
    (z : EuclideanSpace ℝ (Fin d)) :
    iteratedCoordDeriv α f z = iteratedFDeriv ℝ (multiIndexAbs α) f z
      fun k ↦ EuclideanSpace.single (tupleOfMultiIndex α k) 1 := rfl

@[simp, grind =] theorem iteratedCoordDeriv_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → F)
    (z : EuclideanSpace ℝ (Fin d)) : iteratedCoordDeriv (0 : Fin d → ℕ) f z = f z := by
  have hcast : ∀ (m : ℕ), m = 0 → ∀ (v : Fin m → EuclideanSpace ℝ (Fin d)),
      iteratedFDeriv ℝ m f z v = f z := by rintro _ rfl v; exact iteratedFDeriv_zero_apply v
  exact hcast (multiIndexAbs (0 : Fin d → ℕ)) multiIndexAbs_zero _

@[simp, grind =] theorem iteratedCoordDeriv_zero_fun {d : ℕ} (α : Fin d → ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    iteratedCoordDeriv α (0 : EuclideanSpace ℝ (Fin d) → F) z = 0 := by simp [iteratedCoordDeriv]

/-- On a unit coordinate multi-index `Pi.single i 1`, `iteratedCoordDeriv` coincides with
`coordPartialDeriv i`. -/
@[simp, grind =] theorem iteratedCoordDeriv_single_one {d : ℕ} (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) (z : EuclideanSpace ℝ (Fin d)) :
    iteratedCoordDeriv (Pi.single i 1) f z = coordPartialDeriv i f z := by
  have hdeg : multiIndexAbs (Pi.single i (1 : ℕ)) = 1 := multiIndexAbs_single i 1
  have hcard := card_tupleOfMultiIndex_eq (Pi.single i 1) i; simp only [Pi.single_eq_same] at hcard
  have hall : ∀ k : Fin (multiIndexAbs (Pi.single i 1)),
      tupleOfMultiIndex (Pi.single i 1) k = i := fun k ↦ by
    have hsub : (Finset.univ.filter fun k ↦ tupleOfMultiIndex (Pi.single i 1) k = i) =
        Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard, hdeg])
    have hk : k ∈ Finset.univ.filter fun k ↦ tupleOfMultiIndex (Pi.single i 1) k = i := by
      rw [hsub]; exact Finset.mem_univ k
    exact (Finset.mem_filter.mp hk).2
  have hcast : ∀ (m : ℕ), m = 1 →
      iteratedFDeriv ℝ m f z (fun _ : Fin m ↦ EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ f z (EuclideanSpace.single i 1) := by
    rintro _ rfl; exact iteratedFDeriv_one_apply _
  rw [iteratedCoordDeriv_def]; simp_rw [hall]; exact hcast _ hdeg

private lemma contDiffAt_iteratedFDeriv_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → F} {x : E} : ∀ {n : ℕ}, ContDiffAt ℝ n f x →
      ∀ (v : Fin n → E) (a b : Fin n),
        iteratedFDeriv ℝ n f x (v ∘ Equiv.swap a b) = iteratedFDeriv ℝ n f x v
  | 0, _, v, a, _ => Fin.elim0 a
  | 1, _, v, a, b => by
    rw [show v ∘ Equiv.swap a b = v from funext fun k ↦ by
      rw [Function.comp_apply, Subsingleton.elim (Equiv.swap a b k) k]]
  | n + 2, hf, v, a, b => by
    have htail (τ : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 2) → E)
        (hτ : ∀ (y : E) (u : Fin (n + 1) → E), ContDiffAt ℝ (n + 1) f y →
          iteratedFDeriv ℝ (n + 1) f y (u ∘ τ) = iteratedFDeriv ℝ (n + 1) f y u) :
        iteratedFDeriv ℝ (n + 2) f x (Fin.cons (w 0) (Fin.tail w ∘ τ)) =
          iteratedFDeriv ℝ (n + 2) f x w := by
      have hf1 : ContDiffAt ℝ (n + 1 : ℕ) f x := hf.of_le (by norm_cast; omega)
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) f) x :=
        (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt one_ne_zero
      rw [hdiff.iteratedFDeriv_succ_apply_left', hdiff.iteratedFDeriv_succ_apply_left']
      simp only [Fin.cons_zero, Fin.tail_cons]
      have heq : (fun y ↦ iteratedFDeriv ℝ (n + 1) f y (Fin.tail w ∘ τ)) =ᶠ[𝓝 x]
          (fun y ↦ iteratedFDeriv ℝ (n + 1) f y (Fin.tail w)) := by
        filter_upwards [hf1.eventually (by simp)] with y hy; exact hτ y _ hy
      rw [Filter.EventuallyEq.fderiv_eq heq]
    have h01 (w : Fin (n + 2) → E) :
        iteratedFDeriv ℝ (n + 2) f x (w ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (n + 2) f x w := by
      have hcd2 : ContDiffAt ℝ 2 (iteratedFDeriv ℝ n f) x :=
        hf.iteratedFDeriv_right (by norm_cast; omega)
      have hcurry (u : Fin (n + 2) → E) : iteratedFDeriv ℝ (n + 2) f x u =
          fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ n f)) x (u 0) (u 1) (Fin.tail (Fin.tail u)) := by
        let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) F).symm
        have hfd := L.toContinuousLinearEquiv.comp_fderiv
          (f := fderiv ℝ (iteratedFDeriv ℝ n f)) (x := x)
        rw [iteratedFDeriv_succ_apply_left]; rw [show fderiv ℝ (iteratedFDeriv ℝ (n + 1) f) x = _
          from hfd]; rfl
      rw [hcurry, hcurry]; have hsymm := (hcd2.isSymmSndFDerivAt (by simp)).eq (w 1) (w 0)
      have htail2 : Fin.tail (Fin.tail (w ∘ Equiv.swap 0 1)) = Fin.tail (Fin.tail w) := by
        ext k; have h0 : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
        have h1 : k.succ.succ ≠ (1 : Fin (n + 2)) := fun h ↦ Fin.succ_ne_zero k
          (Fin.succ_injective _ h)
        simp [Fin.tail, Equiv.swap_apply_of_ne_of_ne h0 h1]
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, htail2, hsymm]
    have hswap0 (j : Fin (n + 2)) (w : Fin (n + 2) → E) :
        iteratedFDeriv ℝ (n + 2) f x (w ∘ Equiv.swap 0 j) = iteratedFDeriv ℝ (n + 2) f x w := by
      refine Fin.cases (by simp) (fun i ↦ ?_) j
      have h0i (y : E) (u : Fin (n + 1) → E) (hy : ContDiffAt ℝ (n + 1) f y) :=
        contDiffAt_iteratedFDeriv_swap hy u 0 i
      let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
      let g : Equiv.Perm (Fin (n + 2)) :=
        { toFun k := Fin.cases 0 (fun m ↦ (τ m).succ) k
          invFun k := Fin.cases 0 (fun m ↦ (τ m).succ) k
          left_inv k := Fin.cases rfl (fun m ↦ by simp [τ]) k
          right_inv k := Fin.cases rfl (fun m ↦ by simp [τ]) k }
      have hlift (u : Fin (n + 2) → E) :
          iteratedFDeriv ℝ (n + 2) f x (u ∘ g) = iteratedFDeriv ℝ (n + 2) f x u := by
        have he : u ∘ g = Fin.cons (u 0) (Fin.tail u ∘ τ) := by
          ext k; refine Fin.cases (by simp [g]) (fun _ ↦ rfl) k
        rw [he, htail τ u h0i]
      have hconj : Equiv.swap (0 : Fin (n + 2)) i.succ = g * Equiv.swap 0 1 * g := by
        ext k; refine Fin.cases ?_ (fun m ↦ ?_) k
        · have hs0 : (Equiv.swap (0 : Fin (n + 2)) i.succ 0 : ℕ) = i.1 + 1 := by
            simp [Equiv.swap_apply_left]
          have hg0 : (g (Equiv.swap (0 : Fin (n + 2)) 1 (g 0)) : ℕ) = i.1 + 1 := by
            have h0 : g 0 = 0 := rfl
            have h1 : Equiv.swap (0 : Fin (n + 2)) 1 0 = 1 := Equiv.swap_apply_left 0 1
            have h2 : g 1 = (τ 0).succ := rfl
            simp [h0, h1, h2, τ]
          exact hs0.trans hg0.symm
        · have hg_succ : ∀ j : Fin (n + 1), g j.succ = (τ j).succ := fun _ ↦ rfl
          have hg_zero : g 0 = 0 := rfl
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg_succ]
          by_cases hmi : m = i
          · subst hmi
            rw [Equiv.swap_apply_right, show τ m = 0 from by simp [τ],
              show (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) from rfl,
              Equiv.swap_apply_right, hg_zero]
          · have hms_i : m.succ ≠ i.succ := fun h ↦ hmi (Fin.succ_injective _ h)
            rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero m) hms_i]
            by_cases hm0 : m = 0
            · subst hm0; have hi0 : i ≠ 0 := Ne.symm hmi
              have his_1 : i.succ ≠ (1 : Fin (n + 2)) := fun h ↦ hi0 (Fin.succ_injective _
                (h.trans (show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl)))
              rw [show τ 0 = i from by simp [τ],
                Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) his_1, hg_succ,
                show τ i = 0 from by simp [τ]]
            · have hτm : τ m = m := Equiv.swap_apply_of_ne_of_ne hm0 hmi
              have hms_1 : m.succ ≠ (1 : Fin (n + 2)) := fun h ↦ hm0 (Fin.succ_injective _
                (h.trans (show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl)))
              rw [hτm, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero m) hms_1, hg_succ, hτm]
      rw [hconj]; change iteratedFDeriv ℝ (n + 2) f x (((w ∘ g) ∘ Equiv.swap 0 1) ∘ g) = _
      rw [hlift, h01, hlift]
    by_cases hab : a = b
    · subst hab; simp
    · by_cases ha0 : a = 0
      · subst ha0; exact hswap0 b v
      · by_cases hb0 : b = 0
        · subst hb0; rw [Equiv.swap_comm]; exact hswap0 a v
        · have hconj : Equiv.swap a b = Equiv.swap 0 a * Equiv.swap 0 b * Equiv.swap 0 a := by
            ext k
            refine congrArg Fin.val ?_
            simp only [Equiv.Perm.mul_apply]
            by_cases hka : k = a
            · rw [hka, Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hb0 (Ne.symm hab)]
            · by_cases hkb : k = b
              · rw [hkb, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hb0 (Ne.symm hab),
                  Equiv.swap_apply_right, Equiv.swap_apply_left]
              · by_cases hk0 : k = 0
                · rw [hk0, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) (Ne.symm hb0),
                    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha0 hab,
                    Equiv.swap_apply_right]
                · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Equiv.swap_apply_of_ne_of_ne hk0 hka,
                    Equiv.swap_apply_of_ne_of_ne hk0 hkb, Equiv.swap_apply_of_ne_of_ne hk0 hka]
          rw [hconj]
          change iteratedFDeriv ℝ (n + 2) f x (((v ∘ Equiv.swap 0 a) ∘ Equiv.swap 0 b) ∘
            Equiv.swap 0 a) = _
          rw [hswap0 a, hswap0 b, hswap0 a]

private theorem contDiffAt_iteratedFDeriv_comp_perm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → F} {x : E} {n : ℕ} (hf : ContDiffAt ℝ n f x)
    (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => rfl
  | swap_mul τ a b _ ih =>
    change iteratedFDeriv ℝ n f x ((v ∘ Equiv.swap a b) ∘ τ) = iteratedFDeriv ℝ n f x v
    rw [ih (v ∘ Equiv.swap a b), contDiffAt_iteratedFDeriv_swap hf v a b]

private lemma exists_perm_comp_eq_of_card_eq {d m : ℕ} {a b : Fin m → Fin d}
    (h : ∀ j : Fin d,
      (Finset.univ.filter fun k ↦ a k = j).card = (Finset.univ.filter fun k ↦ b k = j).card) :
    ∃ σ : Equiv.Perm (Fin m), a ∘ σ = b := by
  have hcard (j : Fin d) : Fintype.card {k // a k = j} = Fintype.card {k // b k = j} := by
    simpa [Fintype.card_subtype] using h j
  let e : ∀ j : Fin d, {k // a k = j} ≃ {k // b k = j} :=
    fun j ↦ Classical.choice ⟨Fintype.equivOfCardEq (hcard j)⟩
  let σ : Equiv.Perm (Fin m) := (Equiv.sigmaFiberEquiv b).symm.trans
    ((Equiv.sigmaCongrRight fun j ↦ (e j).symm).trans (Equiv.sigmaFiberEquiv a))
  refine ⟨σ, funext fun k ↦ ?_⟩
  have h1 : ∀ s : Σ j, {k // a k = j}, a (Equiv.sigmaFiberEquiv a s) = s.1 := fun s ↦ s.2.2
  have h2 := h1 ((Equiv.sigmaCongrRight fun j ↦ (e j).symm) ((Equiv.sigmaFiberEquiv b).symm k))
  change a (Equiv.sigmaFiberEquiv a
    ((Equiv.sigmaCongrRight fun j ↦ (e j).symm) ((Equiv.sigmaFiberEquiv b).symm k))) = b k
  rw [h2]; exact ((Equiv.sigmaFiberEquiv b).symm k).2.2

private lemma card_coordHistogram_eq_multinomial {d g : ℕ} {α : Fin d → ℕ}
    (hα : multiIndexAbs α = g) :
    (Finset.univ.filter fun σ : Fin g → Fin d ↦ coordHistogram σ = α).card =
      Nat.multinomial Finset.univ α := by
  subst hα
  set S := Finset.univ.filter fun σ : Fin (multiIndexAbs α) → Fin d ↦ coordHistogram σ = α
  have hmul : multiIndexFactorial α * S.card = (multiIndexAbs α).factorial := by
    let φ : Equiv.Perm (Fin (multiIndexAbs α)) → (Fin (multiIndexAbs α) → Fin d) :=
      fun τ ↦ tupleOfMultiIndex α ∘ τ
    have hmaps : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (multiIndexAbs α)))), φ τ ∈ S := by
      intro τ _; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, φ]
      ext j; rw [coordHistogram, ← card_tupleOfMultiIndex_eq α j]
      exact Finset.card_bij (fun k _ ↦ τ k) (fun k hk ↦ by simpa using hk)
        (fun _ _ _ _ h ↦ τ.injective h)
        (fun k hk ↦ ⟨τ.symm k, by simpa using hk, τ.apply_symm_apply k⟩)
    have hfiber (σ : Fin (multiIndexAbs α) → Fin d) (hσ : σ ∈ S) :
        (Finset.univ.filter fun τ : Equiv.Perm (Fin (multiIndexAbs α)) ↦ φ τ = σ).card =
          multiIndexFactorial α := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨τ₀, hτ₀⟩ := exists_perm_comp_eq_of_card_eq (a := tupleOfMultiIndex α) (b := σ)
        fun j ↦ by
          rw [card_tupleOfMultiIndex_eq α j]
          have hσj := congr_fun hσ j; simpa [coordHistogram] using hσj.symm
      let stab := Finset.univ.filter fun τ : Equiv.Perm (Fin (multiIndexAbs α)) ↦
        tupleOfMultiIndex α ∘ τ = tupleOfMultiIndex α
      have hcard_eq : (Finset.univ.filter fun τ ↦ φ τ = σ).card = stab.card := by
        refine Finset.card_bij (fun τ _ ↦ τ * τ₀⁻¹) ?_ (fun _ _ _ _ h ↦ mul_right_cancel h) ?_
        · intro τ hτ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hτ
          simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and]
          funext k; have h1 := congr_fun hτ (τ₀⁻¹ k); have h2 := congr_fun hτ₀ (τ₀⁻¹ k)
          simp only [Function.comp_apply, Equiv.Perm.mul_apply] at h1 h2 ⊢
          rw [h1, ← h2, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        · intro τ hτ; simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          refine ⟨τ * τ₀, ?_, mul_inv_cancel_right τ τ₀⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]; funext k
          rw [Function.comp_apply, Equiv.Perm.mul_apply,
            show tupleOfMultiIndex α (τ (τ₀ k)) = (tupleOfMultiIndex α ∘ τ) (τ₀ k) from rfl,
            congr_fun hτ]; exact congr_fun hτ₀ k
      rw [hcard_eq]
      let e : {τ : Equiv.Perm (Fin (multiIndexAbs α)) //
            tupleOfMultiIndex α ∘ τ = tupleOfMultiIndex α} ≃
          (∀ j : Fin d, Equiv.Perm {k : Fin (multiIndexAbs α) // tupleOfMultiIndex α k = j}) :=
        { toFun τ j :=
            { toFun k := ⟨τ.1 k.1, (congr_fun τ.2 k.1).trans k.2⟩
              invFun k := ⟨τ.1.symm k.1,
                ((congr_fun τ.2 (τ.1.symm k.1)).symm.trans (by simp)).trans k.2⟩
              left_inv k := Subtype.ext (τ.1.symm_apply_apply k.1)
              right_inv k := Subtype.ext (τ.1.apply_symm_apply k.1) }
          invFun f :=
            ⟨(Equiv.sigmaFiberEquiv (tupleOfMultiIndex α)).symm.trans
              ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv (tupleOfMultiIndex α))),
              funext fun k ↦ by
                have h1 (s : Σ j, {k // tupleOfMultiIndex α k = j}) :
                    tupleOfMultiIndex α (Equiv.sigmaFiberEquiv (tupleOfMultiIndex α) s) = s.1 :=
                  s.2.2
                simpa using h1 ((Equiv.sigmaCongrRight f)
                  ((Equiv.sigmaFiberEquiv (tupleOfMultiIndex α)).symm k))⟩
          left_inv τ := by ext k; simp
          right_inv f := funext fun j ↦ Equiv.Perm.ext fun ⟨x, hx⟩ ↦ by subst hx; rfl }
      rw [show stab.card = Fintype.card {τ : Equiv.Perm (Fin (multiIndexAbs α)) //
          tupleOfMultiIndex α ∘ τ = tupleOfMultiIndex α} from (Fintype.card_subtype _).symm,
        Fintype.card_congr e, Fintype.card_pi, multiIndexFactorial_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Fintype.card_perm, Fintype.card_subtype, card_tupleOfMultiIndex_eq]
    have htotal := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := S) (f := φ) hmaps
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at htotal
    rw [htotal, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have hspec : multiIndexFactorial α * Nat.multinomial Finset.univ α =
      (multiIndexAbs α).factorial := by
    simpa [multiIndexFactorial_def, multiIndexAbs_def] using Nat.multinomial_spec Finset.univ α
  exact Nat.eq_of_mul_eq_mul_left (multiIndexFactorial_pos α) (hmul.trans hspec.symm)

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; change v.ofLp j = (WithLp.ofLp (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ))) j
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [PiLp.single_apply]

private lemma prod_coord_eq_multiIndexPow {d g : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (σ : Fin g → Fin d) : (∏ k : Fin g, v (σ k)) = multiIndexPow v (coordHistogram σ) := by
  rw [multiIndexPow_def, ← Finset.prod_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin g))) (t := (Finset.univ : Finset (Fin d))) (g := σ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hconst : ∀ k ∈ Finset.univ.filter (fun k : Fin g ↦ σ k = i), v (σ k) = v i := by
    intro k hk; rw [(Finset.mem_filter.mp hk).2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, coordHistogram]

/-- **Multinomial coordinate expansion of `iteratedFDeriv` on `EuclideanSpace ℝ (Fin d)`**: if
`f : EuclideanSpace ℝ (Fin d) → F` is `C^g` at `z`, then
`(g!)⁻¹ • D^g f(z)(v, …, v) = ∑_{|α| = g} (v^α / α!) • D^α f(z)`. -/
theorem inv_factorial_smul_iteratedFDeriv_eq_sum {d g : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → F} {z v : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ g f z) :
    ((g.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ g f z (fun _ ↦ v) =
      ∑ α ∈ multiIndicesOfDeg d g,
        (multiIndexPow v α / (multiIndexFactorial α : ℝ)) • iteratedCoordDeriv α f z := by
  have hv := euclideanSpace_eq_sum_single v
  have hexpand : iteratedFDeriv ℝ g f z (fun _ : Fin g ↦ v) =
      ∑ σ : Fin g → Fin d, (∏ k : Fin g, v (σ k)) •
        iteratedFDeriv ℝ g f z (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) := by
    conv_lhs => rw [hv]
    rw [ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ (iteratedFDeriv ℝ g f z).map_smul_univ
      (fun k ↦ v (σ k)) (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ))
  rw [hexpand, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin g → Fin d))) (t := multiIndicesOfDeg d g)
    (g := coordHistogram)
    (fun σ _ ↦ mem_multiIndicesOfDeg_iff.mpr (multiIndexAbs_coordHistogram σ)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_deg : multiIndexAbs α = g := mem_multiIndicesOfDeg_iff.mp hα
  have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Fin g → Fin d ↦ coordHistogram σ = α),
      (∏ k : Fin g, v (σ k)) •
          iteratedFDeriv ℝ g f z (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) =
        multiIndexPow v α • iteratedCoordDeriv α f z := by
    intro σ hσ; have hσ_eq : coordHistogram σ = α := (Finset.mem_filter.mp hσ).2
    rw [prod_coord_eq_multiIndexPow, hσ_eq]; congr 1
    have hcast : ∀ (m : ℕ) (hm : m = g) (a : Fin m → Fin d),
        iteratedFDeriv ℝ m f z (fun k ↦ EuclideanSpace.single (a k) (1 : ℝ)) =
          iteratedFDeriv ℝ g f z
            (fun k ↦ EuclideanSpace.single (a ((finCongr hm).symm k)) (1 : ℝ)) := by
      rintro _ rfl a; rfl
    let e : Fin (multiIndexAbs α) ≃ Fin g := finCongr hα_deg
    let b : Fin g → Fin d := fun k ↦ tupleOfMultiIndex α (e.symm k)
    obtain ⟨τ, hτ⟩ := exists_perm_comp_eq_of_card_eq (a := b) (b := σ) fun j ↦ by
      have hb : (Finset.univ.filter fun k ↦ b k = j).card = α j := by
        rw [← card_tupleOfMultiIndex_eq α j]
        refine Finset.card_bij (fun k _ ↦ e.symm k) (fun k hk ↦ by simpa [b] using hk)
          (fun _ _ _ _ h ↦ e.symm.injective h)
          fun k hk ↦ ⟨e k, by simpa [b] using hk, e.symm_apply_apply k⟩
      have hσj := congr_fun hσ_eq j; simpa [coordHistogram] using hb.trans hσj.symm
    have hfun : (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) =
        (fun k ↦ EuclideanSpace.single (b k) (1 : ℝ)) ∘ τ := by
      funext k; simp only [Function.comp_apply, ← congr_fun hτ k]
    rw [hfun, contDiffAt_iteratedFDeriv_comp_perm hf _ τ, iteratedCoordDeriv_def,
      hcast (multiIndexAbs α) hα_deg (tupleOfMultiIndex α)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_coordHistogram_eq_multinomial hα_deg,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]; congr 1
  have hspec : (multiIndexFactorial α : ℝ) * (Nat.multinomial Finset.univ α : ℝ) =
      (g.factorial : ℝ) := by
    exact_mod_cast (by
      rw [← hα_deg]
      simpa [multiIndexFactorial_def, multiIndexAbs_def] using Nat.multinomial_spec Finset.univ α)
  have hfac_ne : (g.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero g)
  have hα_ne : (multiIndexFactorial α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero α)
  rw [eq_div_iff hα_ne]
  calc (g.factorial : ℝ)⁻¹ * (Nat.multinomial Finset.univ α : ℝ) * multiIndexPow v α *
        (multiIndexFactorial α : ℝ)
      = (g.factorial : ℝ)⁻¹ * ((multiIndexFactorial α : ℝ) *
          (Nat.multinomial Finset.univ α : ℝ)) * multiIndexPow v α := by ring
    _ = (g.factorial : ℝ)⁻¹ * (g.factorial : ℝ) * multiIndexPow v α := by rw [hspec]
    _ = multiIndexPow v α := by rw [inv_mul_cancel₀ hfac_ne, one_mul]

/-- Multi-index coordinate expansion of `frechetTaylorPoly g f y x` when `f` is `C^g` at `y`. -/
theorem frechetTaylorPoly_eq_sum_multiIndicesOfDeg {d g : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → F} {y : EuclideanSpace ℝ (Fin d)}
    (hf : ContDiffAt ℝ g f y) (x : EuclideanSpace ℝ (Fin d)) :
    frechetTaylorPoly g f y x =
      ∑ k ∈ Finset.range g, ∑ α ∈ multiIndicesOfDeg d k,
        (multiIndexPow (x - y) α / (multiIndexFactorial α : ℝ)) • iteratedCoordDeriv α f y := by
  rw [frechetTaylorPoly_def]
  exact Finset.sum_congr rfl fun k hk ↦ inv_factorial_smul_iteratedFDeriv_eq_sum
    (hf.of_le (mod_cast (Finset.mem_range.mp hk).le))
end CoordDerivatives
section MultiIndexRemainder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
private lemma continuousOn_iteratedCoordDeriv_of_isOpen {d : ℕ} {α : Fin d → ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiffOn ℝ (multiIndexAbs α) f U) : ContinuousOn (iteratedCoordDeriv α f) U :=
  (continuous_eval_const _).comp_continuousOn fun w hw ↦
    (((hf w hw).contDiffAt (hU.mem_nhds hw)).iteratedFDeriv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt

/-- **Multi-index integral Taylor remainder** on `EuclideanSpace ℝ (Fin d)`: for `1 ≤ g` and
`f` of class `C^g` on an open convex set `U` containing `x` and `y`,
`f x - T_y^g f(x) = ∑_{|α| = g} (x - y)^α • ∫ z in [0, 1], (g * z^(g-1) / α!) • D^α f(...)`. -/
theorem sub_frechetTaylorPoly_eq_multiIndex_integral [CompleteSpace F] {d g : ℕ} (hg : 1 ≤ g)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : y ∈ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ g f U) :
    f x - frechetTaylorPoly g f y x =
      ∑ α ∈ multiIndicesOfDeg d g, multiIndexPow (x - y) α • ∫ z in Set.Icc (0 : ℝ) 1,
        ((g : ℝ) * z ^ (g - 1) / (multiIndexFactorial α : ℝ)) •
          iteratedCoordDeriv α f (x + z • (y - x)) := by
  rw [sub_frechetTaylorPoly_eq_integral hg hU hconv hx hy hf]
  have hcongr : Set.EqOn
      (fun z : ℝ ↦ ((g : ℝ) * z ^ (g - 1) / (g.factorial : ℝ)) •
        iteratedFDeriv ℝ g f (x + z • (y - x)) (fun _ ↦ x - y))
      (fun z : ℝ ↦ ∑ α ∈ multiIndicesOfDeg d g, multiIndexPow (x - y) α •
        (((g : ℝ) * z ^ (g - 1) / (multiIndexFactorial α : ℝ)) •
          iteratedCoordDeriv α f (x + z • (y - x))))
      (Set.Icc (0 : ℝ) 1) := by
    intro z hz
    have hf_at : ContDiffAt ℝ g f (x + z • (y - x)) :=
      hf.contDiffAt (hU.mem_nhds (hconv.add_smul_sub_mem hx hy hz))
    have hsplit : ((g : ℝ) * z ^ (g - 1) / (g.factorial : ℝ)) •
        iteratedFDeriv ℝ g f (x + z • (y - x)) (fun _ ↦ x - y) =
      ((g : ℝ) * z ^ (g - 1)) •
        (((g.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ g f (x + z • (y - x)) (fun _ ↦ x - y)) := by
      rw [smul_smul, div_eq_mul_inv]
    dsimp only; rw [hsplit, inv_factorial_smul_iteratedFDeriv_eq_sum hf_at, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hcongr,
    MeasureTheory.integral_finsetSum]
  · exact Finset.sum_congr rfl fun α _ ↦ MeasureTheory.integral_smul (multiIndexPow (x - y) α) _
  · intro α hα
    have hα_deg : multiIndexAbs α = g := mem_multiIndicesOfDeg_iff.mp hα
    have hD_cont : ContinuousOn (fun z : ℝ ↦ iteratedCoordDeriv α f (x + z • (y - x)))
        (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_iteratedCoordDeriv_of_isOpen hU (hα_deg.symm ▸ hf)).comp
        (by fun_prop) fun z hz ↦ hconv.add_smul_sub_mem hx hy hz
    exact (continuousOn_const.smul ((by fun_prop : ContinuousOn
      (fun z : ℝ ↦ (g : ℝ) * z ^ (g - 1) / (multiIndexFactorial α : ℝ))
      (Set.Icc (0 : ℝ) 1)).smul hD_cont)).integrableOn_compact isCompact_Icc

/-- **First-order coordinate integral remainder** (`g = 1`) on `EuclideanSpace ℝ (Fin d)`:
`f x - f y = ∑ i, (x i - y i) • ∫ z in Set.Icc 0 1, ∂_i f(x + z • (y - x))`. -/
theorem sub_eq_sum_coordPartialDeriv_integral [CompleteSpace F] {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : y ∈ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ 1 f U) :
    f x - f y = ∑ i : Fin d, (x i - y i) •
      ∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (y - x)) := by
  have h1 := sub_frechetTaylorPoly_eq_multiIndex_integral (g := 1) le_rfl hU hconv hx hy hf
  rw [frechetTaylorPoly_one] at h1
  rw [h1, multiIndicesOfDeg_one, Finset.sum_image]
  · exact Finset.sum_congr rfl fun i _ ↦ by simp
  · intro i _ j _ hij; by_contra hne; have hval := congr_fun hij i; simp [hne] at hval
end MultiIndexRemainder

/-! ### Section 3: Ball-Averaged Taylor Polynomials, Remainders, Bounds, and Mollifiers -/
section AveragedTaylorBasic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E]

/-- **Ball-averaged Taylor polynomial** of order `g` of `f : E → F` over `B : Set E` with weight
`η : E → ℝ` and measure `μ`: `Q^g f(x) = ∫ y in B, η y • T_y^g f(x) ∂μ`. -/
def averagedTaylorPoly (μ : Measure E) (B : Set E) (η : E → ℝ) (g : ℕ) (f : E → F)
    (x : E) : F :=
  ∫ y in B, η y • frechetTaylorPoly g f y x ∂μ

theorem averagedTaylorPoly_def (μ : Measure E) (B : Set E) (η : E → ℝ) (g : ℕ) (f : E → F)
    (x : E) :
    averagedTaylorPoly μ B η g f x = ∫ y in B, η y • frechetTaylorPoly g f y x ∂μ := rfl

/-- **Averaged Taylor remainder** `R^g f(x) = f x - Q^g f(x)`. -/
def averagedTaylorRemainder (μ : Measure E) (B : Set E) (η : E → ℝ) (g : ℕ) (f : E → F)
    (x : E) : F :=
  f x - averagedTaylorPoly μ B η g f x

theorem averagedTaylorRemainder_def (μ : Measure E) (B : Set E) (η : E → ℝ) (g : ℕ) (f : E → F)
    (x : E) : averagedTaylorRemainder μ B η g f x = f x - averagedTaylorPoly μ B η g f x := rfl

@[simp, grind =] theorem averagedTaylorPoly_zero (μ : Measure E) (B : Set E) (η : E → ℝ)
    (f : E → F) (x : E) : averagedTaylorPoly μ B η 0 f x = 0 := by simp [averagedTaylorPoly]

@[simp, grind =] theorem averagedTaylorRemainder_zero (μ : Measure E) (B : Set E) (η : E → ℝ)
    (f : E → F) (x : E) : averagedTaylorRemainder μ B η 0 f x = f x := by
  simp [averagedTaylorRemainder]

@[simp, grind =] theorem averagedTaylorPoly_zero_fun (μ : Measure E) (B : Set E) (η : E → ℝ)
    (g : ℕ) (x : E) : averagedTaylorPoly μ B η g (0 : E → F) x = 0 := by simp [averagedTaylorPoly]

@[simp, grind =] theorem averagedTaylorRemainder_zero_fun (μ : Measure E) (B : Set E) (η : E → ℝ)
    (g : ℕ) (x : E) : averagedTaylorRemainder μ B η g (0 : E → F) x = 0 := by
  simp [averagedTaylorRemainder]

/-- Order-one averaged Taylor polynomial `Q^1 f(x) = ∫ y in B, η y • f y ∂μ` (independent of
`x`). -/
theorem averagedTaylorPoly_one_eq (μ : Measure E) (B : Set E) (η : E → ℝ) (f : E → F) (x : E) :
    averagedTaylorPoly μ B η 1 f x = ∫ y in B, η y • f y ∂μ := by simp [averagedTaylorPoly]

/-- Exact two-point difference identity via the order-one averaged Taylor remainder:
`f x - f x₀ = R^1 f(x) - R^1 f(x₀)`. -/
theorem sub_eq_averagedTaylorRemainder_one_sub (μ : Measure E) (B : Set E) (η : E → ℝ)
    (f : E → F) (x x₀ : E) :
    f x - f x₀ = averagedTaylorRemainder μ B η 1 f x - averagedTaylorRemainder μ B η 1 f x₀ := by
  rw [averagedTaylorRemainder_def, averagedTaylorRemainder_def, averagedTaylorPoly_one_eq,
    averagedTaylorPoly_one_eq, sub_sub_sub_cancel_right]
section ConstantAndReproduction
variable [CompleteSpace F]
/-- **Constant reproduction** for `averagedTaylorPoly`: if `1 ≤ g` and `∫ y in B, η y ∂μ = 1`, then
`Q^g(fun _ ↦ c)(x) = c`. -/
theorem averagedTaylorPoly_const {μ : Measure E} {B : Set E} {η : E → ℝ} {g : ℕ}
    (hg : 1 ≤ g) (hη_one : ∫ y in B, η y ∂μ = 1)
    (c : F) (x : E) : averagedTaylorPoly μ B η g (fun _ : E ↦ c) x = c := by
  rw [averagedTaylorPoly_def]; simp_rw [frechetTaylorPoly_const hg]
  rw [integral_smul_const, hη_one, one_smul]

/-- **Constant remainder vanishing**: under the hypotheses of `averagedTaylorPoly_const`,
`R^g(fun _ ↦ c)(x) = 0`. -/
theorem averagedTaylorRemainder_const {μ : Measure E} {B : Set E} {η : E → ℝ} {g : ℕ}
    (hg : 1 ≤ g) (hη_one : ∫ y in B, η y ∂μ = 1)
    (c : F) (x : E) : averagedTaylorRemainder μ B η g (fun _ : E ↦ c) x = 0 := by
  rw [averagedTaylorRemainder_def, averagedTaylorPoly_const hg hη_one, sub_self]
end ConstantAndReproduction
end AveragedTaylorBasic
section BallMollifier
private instance isOpenPosMeasure_euclideanSpace {d : ℕ} :
    MeasureTheory.Measure.IsOpenPosMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  inferInstance

/-- Canonical smooth normalized ball mollifier on `Metric.ball x₀ ρ` in `EuclideanSpace ℝ (Fin d)`
built from Mathlib's `ContDiffBump` normalized by `volume`. -/
def ballMollifier {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  ({ rIn := ρ / 2, rOut := ρ, rIn_pos := half_pos hρ, rIn_lt_rOut := half_lt_self hρ } :
      ContDiffBump x₀).normed volume

theorem ballMollifier_nonneg {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ ballMollifier x₀ hρ y := ContDiffBump.nonneg_normed _ _

theorem ballMollifier_contDiff {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (ballMollifier x₀ hρ) := ContDiffBump.contDiff_normed _

theorem ballMollifier_support {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.support (ballMollifier x₀ hρ) = Metric.ball x₀ ρ :=
  ContDiffBump.support_normed_eq _

theorem ballMollifier_setIntegral_eq_one {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 < ρ) : ∫ y in Metric.ball x₀ ρ, ballMollifier x₀ hρ y = 1 := by
  have hcompl : ∀ y : EuclideanSpace ℝ (Fin d),
      y ∉ Metric.ball x₀ ρ → ballMollifier x₀ hρ y = 0 := fun y hy ↦ by
    rw [← Function.notMem_support, ballMollifier_support x₀ hρ]; exact hy
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  exact ContDiffBump.integral_normed _

/-- **Existence of a smooth normalized ball mollifier** on `Metric.ball x₀ ρ` (`0 < ρ`) in
`EuclideanSpace ℝ (Fin d)`. -/
theorem exists_smooth_mollifier_ball {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y) ∧
      Function.support η = Metric.ball x₀ ρ ∧ ∫ y in Metric.ball x₀ ρ, η y = 1 :=
  ⟨ballMollifier x₀ hρ, ballMollifier_contDiff x₀ hρ, ballMollifier_nonneg x₀ hρ,
    ballMollifier_support x₀ hρ, ballMollifier_setIntegral_eq_one x₀ hρ⟩
end BallMollifier
section EuclideanAveragedTaylor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
private lemma integrableOn_ball_of_continuousOn_closedBall {d : ℕ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} {G : Type*} [NormedAddCommGroup G]
    {g : EuclideanSpace ℝ (Fin d) → G} (hg : ContinuousOn g (Metric.closedBall x₀ ρ)) :
    IntegrableOn g (Metric.ball x₀ ρ) volume :=
  (hg.integrableOn_compact (isCompact_closedBall x₀ ρ)).mono_set Metric.ball_subset_closedBall

omit [CompleteSpace F] in
private lemma continuousOn_frechetTaylorPoly_center {d g : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ g f U)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hB : Metric.closedBall x₀ ρ ⊆ U) :
    ContinuousOn (fun y ↦ frechetTaylorPoly g f y x) (Metric.closedBall x₀ ρ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  simp_rw [funext fun y ↦ frechetTaylorPoly_def g f y x]
  refine continuous_finsetSum _ fun k hk ↦ continuous_const.smul ?_
  have hk_le : (k : ℕ∞ω) ≤ g := mod_cast (Finset.mem_range.mp hk).le
  have hcontD : ContinuousOn (iteratedFDeriv ℝ k f) (Metric.closedBall x₀ ρ) := fun y hy ↦
    ((((hf.of_le hk_le) y (hB hy)).contDiffAt (hU.mem_nhds (hB hy))).iteratedFDeriv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt.mono hB
  exact ContinuousEval.continuous_eval.comp ((continuousOn_iff_continuous_domRestrict.mp
    hcontD).prodMk (continuous_pi fun _ ↦ continuous_const.sub continuous_subtype_val))

private lemma continuousOn_segmentIntegral_of_continuousOn {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set (EuclideanSpace ℝ (Fin d))} {φ : EuclideanSpace ℝ (Fin d) → G}
    (hφ : ContinuousOn φ U) {x₀ x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ}
    (hB : Metric.closedBall x₀ ρ ⊆ U) (hconv : Convex ℝ U) (hx : x ∈ U) :
    ContinuousOn (fun y ↦ ∫ z in Set.Icc (0 : ℝ) 1, φ (x + z • (y - x)))
      (Metric.closedBall x₀ ρ) := by
  let ψ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) := fun p ↦ x + p.2 • (p.1 - x)
  have hψ_maps : MapsTo ψ (Metric.closedBall x₀ ρ ×ˢ Set.Icc (0 : ℝ) 1) U := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩; exact hconv.add_smul_sub_mem hx (hB hy) hz
  have hjoint : ContinuousOn (φ ∘ ψ) (Metric.closedBall x₀ ρ ×ˢ Set.Icc (0 : ℝ) 1) :=
    hφ.comp (by fun_prop : Continuous ψ).continuousOn hψ_maps
  rcases ((isCompact_closedBall x₀ ρ).prod isCompact_Icc).bddAbove_image hjoint.norm with ⟨M, hM⟩
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]; intro y₀
  refine continuousAt_of_dominated (bound := fun _ ↦ M) ?_ ?_
    (integrableOn_const isCompact_Icc.measure_ne_top) ?_
  · exact Filter.Eventually.of_forall fun y ↦ ContinuousOn.aestronglyMeasurable
      (hjoint.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        fun z hz ↦ ⟨y.2, hz⟩) measurableSet_Icc
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    exact hM ⟨(y.1, z), ⟨y.2, hz⟩, rfl⟩
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun z hz ↦ ?_
    have hc : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) ↦ φ (x + z • (q - x)))
        (Metric.closedBall x₀ ρ) :=
      hφ.comp (by fun_prop) fun y hy ↦ hconv.add_smul_sub_mem hx (hB hy) hz
    have hc' : Continuous (fun q : Metric.closedBall x₀ ρ ↦
        φ (x + z • ((q : EuclideanSpace ℝ (Fin d)) - x))) :=
      continuousOn_iff_continuous_domRestrict.mp hc
    exact hc'.continuousAt

omit [CompleteSpace F] in
private lemma continuousOn_coordPartialDeriv_of_isOpen {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiffOn ℝ 1 f U) (i : Fin d) : ContinuousOn (coordPartialDeriv i f) U := fun w hw ↦
  (((hf w hw).contDiffAt (hU.mem_nhds hw)).fderiv_right (m := 0)
    (by simp)).continuousAt.clm_apply continuousAt_const |>.continuousWithinAt

/-- **Exact degree-`< g` reproduction** for `averagedTaylorPoly` on a Euclidean ball: if
`1 ≤ g`, `Metric.closedBall x₀ ρ ⊆ U`, `x ∈ U`, `f` is `C^g` on open convex `U`, `D^g f = 0` on
`U`, and `∫ y in Metric.ball x₀ ρ, η y = 1`, then
`averagedTaylorPoly volume (Metric.ball x₀ ρ) η g f x = f x`. -/
theorem averagedTaylorPoly_eq_self_of_iteratedFDeriv_eq_zero {d g : ℕ} (hg : 1 ≤ g)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hB : Metric.closedBall x₀ ρ ⊆ U) (hx : x ∈ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ g f U)
    (hzero : ∀ z ∈ U, iteratedFDeriv ℝ g f z = 0)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_one : ∫ y in Metric.ball x₀ ρ, η y = 1) :
    averagedTaylorPoly volume (Metric.ball x₀ ρ) η g f x = f x := by
  have hcongr : Set.EqOn (fun y ↦ η y • frechetTaylorPoly g f y x) (fun y ↦ η y • f x)
      (Metric.ball x₀ ρ) := fun y hy ↦ by
    dsimp only; rw [frechetTaylorPoly_eq_self_of_iteratedFDeriv_eq_zero hg hU hconv hx
      (hB (Metric.ball_subset_closedBall hy)) hf hzero]
  rw [averagedTaylorPoly_def, MeasureTheory.setIntegral_congr_fun measurableSet_ball hcongr,
    integral_smul_const, hη_one, one_smul]

/-- **Brenner–Scott integral remainder representation** (`1 ≤ g`): for `f` of class `C^g` on an
open convex set `U` containing `Metric.closedBall x₀ ρ` and `x`, and `η` continuous on
`Metric.closedBall x₀ ρ` with `∫ y in Metric.ball x₀ ρ, η y = 1`, `R^g f(x)` equals
`∫ y in B(x₀, ρ), η y • ∑_{|α|=g} (x - y)^α • ∫ z in [0, 1], (g z^(g-1) / α!) • D^α f(...)`. -/
theorem averagedTaylorRemainder_eq_multiIndex_integral {d g : ℕ} (hg : 1 ≤ g)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hB : Metric.closedBall x₀ ρ ⊆ U) (hx : x ∈ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ g f U)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : ContinuousOn η (Metric.closedBall x₀ ρ))
    (hη_one : ∫ y in Metric.ball x₀ ρ, η y = 1) :
    averagedTaylorRemainder volume (Metric.ball x₀ ρ) η g f x =
      ∫ y in Metric.ball x₀ ρ, η y • ∑ α ∈ multiIndicesOfDeg d g, multiIndexPow (x - y) α •
        ∫ z in Set.Icc (0 : ℝ) 1, ((g : ℝ) * z ^ (g - 1) / (multiIndexFactorial α : ℝ)) •
          iteratedCoordDeriv α f (x + z • (y - x)) := by
  have hint_const : IntegrableOn (fun y ↦ η y • f x) (Metric.ball x₀ ρ) volume :=
    integrableOn_ball_of_continuousOn_closedBall
      (hη_cont.smul (continuousOn_const : ContinuousOn (fun _ ↦ f x) _))
  have hint_poly : IntegrableOn (fun y ↦ η y • frechetTaylorPoly g f y x)
      (Metric.ball x₀ ρ) volume :=
    integrableOn_ball_of_continuousOn_closedBall
      (hη_cont.smul (continuousOn_frechetTaylorPoly_center (x := x) hU hf hB))
  have hfx : f x = ∫ y in Metric.ball x₀ ρ, η y • f x := by
    rw [integral_smul_const, hη_one, one_smul]
  rw [averagedTaylorRemainder_def, averagedTaylorPoly_def]; conv_lhs => rw [hfx]
  rw [← MeasureTheory.integral_sub hint_const hint_poly]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
  rw [← smul_sub, sub_frechetTaylorPoly_eq_multiIndex_integral hg hU hconv hx
    (hB (Metric.ball_subset_closedBall hy)) hf]

/-- **First-order Brenner–Scott integral remainder** (`g = 1`) on `Metric.ball x₀ ρ`:
`R^1 f(x) = ∫ y in B(x₀, ρ), η y • ∑ i, (x i - y i) • ∫ z in [0, 1], ∂_i f(x + z(y - x))`. -/
theorem averagedTaylorRemainder_one_eq {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hB : Metric.closedBall x₀ ρ ⊆ U) (hx : x ∈ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ 1 f U)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : ContinuousOn η (Metric.closedBall x₀ ρ))
    (hη_one : ∫ y in Metric.ball x₀ ρ, η y = 1) :
    averagedTaylorRemainder volume (Metric.ball x₀ ρ) η 1 f x =
      ∫ y in Metric.ball x₀ ρ, η y • ∑ i : Fin d, (x i - y i) •
        ∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (y - x)) := by
  rw [averagedTaylorRemainder_eq_multiIndex_integral le_rfl hU hconv hB hx hf hη_cont hη_one]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
  rw [multiIndicesOfDeg_one, Finset.sum_image]
  · exact congrArg (η y • ·) (Finset.sum_congr rfl fun i _ ↦ by simp)
  · intro i _ j _ hij; by_contra hne; have hval := congr_fun hij i; simp [hne] at hval

/-- **Pointwise norm bound for `R^1 f(x)`** on `Metric.ball x₀ ρ`:
`‖R^1 f(x)‖ ≤ ∑ i, (|x i - x₀ i| + ρ) * ∫ y in B(x₀, ρ), η y * ∫ z in [0, 1], ‖∂_i f(...)‖`. -/
theorem norm_averagedTaylorRemainder_one_le {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hB : Metric.closedBall x₀ ρ ⊆ U) (hx : x ∈ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ 1 f U)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : ContinuousOn η (Metric.closedBall x₀ ρ))
    (hη_nonneg : ∀ y ∈ Metric.ball x₀ ρ, 0 ≤ η y)
    (hη_one : ∫ y in Metric.ball x₀ ρ, η y = 1) :
    ‖averagedTaylorRemainder volume (Metric.ball x₀ ρ) η 1 f x‖ ≤
      ∑ i : Fin d, (|x i - x₀ i| + ρ) * ∫ y in Metric.ball x₀ ρ,
        η y * ∫ z in Set.Icc (0 : ℝ) 1, ‖coordPartialDeriv i f (x + z • (y - x))‖ := by
  have hrho_pos : 0 < ρ := by
    by_contra hle; push Not at hle; simp [Metric.ball_eq_empty.mpr hle] at hη_one
  rw [averagedTaylorRemainder_one_eq hU hconv hB hx hf hη_cont hη_one]
  have hcont_I := fun i ↦ continuousOn_segmentIntegral_of_continuousOn
    (continuousOn_coordPartialDeriv_of_isOpen hU hf i) hB hconv hx
  have hcont_J := fun i ↦ continuousOn_segmentIntegral_of_continuousOn
    (continuousOn_coordPartialDeriv_of_isOpen hU hf i).norm hB hconv hx
  have hint_term : ∀ i : Fin d, IntegrableOn (fun y ↦ η y • ((x i - y i) •
      ∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (y - x))))
      (Metric.ball x₀ ρ) volume := fun i ↦
    integrableOn_ball_of_continuousOn_closedBall (hη_cont.smul
      (((continuousOn_const : ContinuousOn (fun _ ↦ x i) _).sub
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousOn).smul (hcont_I i)))
  have hsum_comm :
      ∫ y in Metric.ball x₀ ρ, η y • ∑ i : Fin d, (x i - y i) •
        ∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (y - x)) =
      ∑ i : Fin d, ∫ y in Metric.ball x₀ ρ, η y • ((x i - y i) •
        ∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (y - x))) := by
    simp_rw [Finset.smul_sum]; exact MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_term i
  rw [hsum_comm]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hbound_int := integrableOn_ball_of_continuousOn_closedBall
    ((continuousOn_const : ContinuousOn (fun _ ↦ |x i - x₀ i| + ρ) _).mul
      (hη_cont.mul (hcont_J i)))
  have hmono :
      ∫ y in Metric.ball x₀ ρ, ‖η y • ((x i - y i) •
        ∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (y - x)))‖ ≤
      ∫ y in Metric.ball x₀ ρ, (|x i - x₀ i| + ρ) *
        (η y * ∫ z in Set.Icc (0 : ℝ) 1, ‖coordPartialDeriv i f (x + z • (y - x))‖) := by
    refine MeasureTheory.setIntegral_mono_on (hint_term i).norm hbound_int measurableSet_ball ?_
    intro y hy
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hη_nonneg y hy)]
    have hcoord : |y i - x₀ i| ≤ ρ := by
      have h1 : |y i - x₀ i| = ‖(y - x₀) i‖ := by simp [Real.norm_eq_abs]
      exact h1.symm ▸ (PiLp.norm_apply_le (p := 2) (y - x₀) i).trans (mem_ball_iff_norm.mp hy).le
    have hdist : |x i - y i| ≤ |x i - x₀ i| + ρ := by
      calc |x i - y i| = |(x i - x₀ i) - (y i - x₀ i)| := by ring_nf
        _ ≤ |x i - x₀ i| + |y i - x₀ i| := abs_sub _ _
        _ ≤ |x i - x₀ i| + ρ := by linarith [hcoord]
    have hint_norm := MeasureTheory.norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (fun z ↦ coordPartialDeriv i f (x + z • (y - x)))
    calc η y * (|x i - y i| *
          ‖∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (y - x))‖)
        ≤ η y * ((|x i - x₀ i| + ρ) *
            ∫ z in Set.Icc (0 : ℝ) 1, ‖coordPartialDeriv i f (x + z • (y - x))‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdist hint_norm (norm_nonneg _) (by positivity))
            (hη_nonneg y hy)
      _ = (|x i - x₀ i| + ρ) *
            (η y * ∫ z in Set.Icc (0 : ℝ) 1, ‖coordPartialDeriv i f (x + z • (y - x))‖) := by ring
  exact hmono.trans_eq (MeasureTheory.integral_const_mul _ _)

/-- **Squared uniform coordinate-derivative bound for `R^1 f(x)`**: if
`‖∂_i f(w)‖ ≤ M i` for all `w ∈ U` and `i : Fin d`, then
`‖R^1 f(x)‖^2 ≤ d * ∑ i, (M i)^2 * (|x i - x₀ i| + ρ)^2`. -/
theorem norm_averagedTaylorRemainder_one_sq_le_of_bound {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hB : Metric.closedBall x₀ ρ ⊆ U) (hx : x ∈ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ 1 f U)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : ContinuousOn η (Metric.closedBall x₀ ρ))
    (hη_nonneg : ∀ y ∈ Metric.ball x₀ ρ, 0 ≤ η y)
    (hη_one : ∫ y in Metric.ball x₀ ρ, η y = 1)
    {M : Fin d → ℝ} (hM : ∀ w ∈ U, ∀ i : Fin d, ‖coordPartialDeriv i f w‖ ≤ M i) :
    ‖averagedTaylorRemainder volume (Metric.ball x₀ ρ) η 1 f x‖ ^ 2 ≤
      (d : ℝ) * ∑ i : Fin d, M i ^ 2 * (|x i - x₀ i| + ρ) ^ 2 := by
  have hrho_pos : 0 < ρ := by
    by_contra hle; push Not at hle; simp [Metric.ball_eq_empty.mpr hle] at hη_one
  have h1 := norm_averagedTaylorRemainder_one_le hU hconv hB hx hf hη_cont hη_nonneg hη_one
  have hterm : ∀ i : Fin d, (|x i - x₀ i| + ρ) * ∫ y in Metric.ball x₀ ρ,
        η y * ∫ z in Set.Icc (0 : ℝ) 1, ‖coordPartialDeriv i f (x + z • (y - x))‖ ≤
      M i * (|x i - x₀ i| + ρ) := fun i ↦ by
    have hint_J := integrableOn_ball_of_continuousOn_closedBall (hη_cont.mul
      (continuousOn_segmentIntegral_of_continuousOn
        (continuousOn_coordPartialDeriv_of_isOpen hU hf i).norm hB hconv hx))
    have hint_ηM := integrableOn_ball_of_continuousOn_closedBall
      (hη_cont.mul (continuousOn_const : ContinuousOn (fun _ ↦ M i) _))
    have houter : ∫ y in Metric.ball x₀ ρ,
          η y * ∫ z in Set.Icc (0 : ℝ) 1, ‖coordPartialDeriv i f (x + z • (y - x))‖ ≤ M i := by
      have hmono := MeasureTheory.setIntegral_mono_on hint_J hint_ηM measurableSet_ball
        fun y hy ↦ by
          have hyU := hB (Metric.ball_subset_closedBall hy)
          have hseg_int : IntegrableOn (fun z ↦ ‖coordPartialDeriv i f (x + z • (y - x))‖)
              (Set.Icc (0 : ℝ) 1) volume :=
            ((continuousOn_coordPartialDeriv_of_isOpen hU hf i).norm.comp (by fun_prop)
              fun z hz ↦ hconv.add_smul_sub_mem hx hyU hz).integrableOn_compact isCompact_Icc
          have hinner : ∫ z in Set.Icc (0 : ℝ) 1, ‖coordPartialDeriv i f (x + z • (y - x))‖ ≤
              M i :=
            (MeasureTheory.setIntegral_mono_on hseg_int
              (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc
              fun z hz ↦ hM _ (hconv.add_smul_sub_mem hx hyU hz) i).trans_eq (by simp)
          exact mul_le_mul_of_nonneg_left hinner (hη_nonneg y hy)
      refine hmono.trans_eq ?_
      change ∫ y in Metric.ball x₀ ρ, η y * M i = M i
      rw [MeasureTheory.integral_mul_const, hη_one, one_mul]
    calc (|x i - x₀ i| + ρ) * ∫ y in Metric.ball x₀ ρ,
          η y * ∫ z in Set.Icc (0 : ℝ) 1, ‖coordPartialDeriv i f (x + z • (y - x))‖
        ≤ (|x i - x₀ i| + ρ) * M i := mul_le_mul_of_nonneg_left houter (by positivity)
      _ = M i * (|x i - x₀ i| + ρ) := mul_comm _ _
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (h1.trans (Finset.sum_le_sum fun i _ ↦ hterm i)) 2).trans ?_
  simpa [mul_pow] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ M i * (|x i - x₀ i| + ρ))

/-- **Direct two-point segment norm bound** on an open convex set `U`: if `‖∂_i f(w)‖ ≤ M i` for
all `w ∈ U` and `i : Fin d`, then `‖f x - f x₀‖^2 ≤ d * ∑ i, (M i)^2 * |x i - x₀ i|^2`. -/
theorem norm_sub_sq_le_of_coordPartialDeriv_le {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x x₀ : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hx₀ : x₀ ∈ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ 1 f U)
    {M : Fin d → ℝ} (hM : ∀ w ∈ U, ∀ i : Fin d, ‖coordPartialDeriv i f w‖ ≤ M i) :
    ‖f x - f x₀‖ ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, M i ^ 2 * |x i - x₀ i| ^ 2 := by
  have hdiff := sub_eq_sum_coordPartialDeriv_integral hU hconv hx hx₀ hf
  have hlin : ‖f x - f x₀‖ ≤ ∑ i : Fin d, M i * |x i - x₀ i| := by
    rw [hdiff]
    have htri : ‖∑ i : Fin d, (x i - x₀ i) •
        ∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (x₀ - x))‖ ≤
        ∑ i : Fin d, ‖(x i - x₀ i) •
          ∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (x₀ - x))‖ :=
      norm_sum_le _ _
    refine htri.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    have hnorm := MeasureTheory.norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (fun z ↦ coordPartialDeriv i f (x + z • (x₀ - x)))
    have hseg_cont : ContinuousOn (fun z : ℝ ↦ ‖coordPartialDeriv i f (x + z • (x₀ - x))‖)
        (Set.Icc (0 : ℝ) 1) :=
      (continuousOn_coordPartialDeriv_of_isOpen hU hf i).norm.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun z hz ↦ hconv.add_smul_sub_mem hx hx₀ hz
    have hseg_int : IntegrableOn (fun z ↦ ‖coordPartialDeriv i f (x + z • (x₀ - x))‖)
        (Set.Icc (0 : ℝ) 1) volume :=
      hseg_cont.integrableOn_compact isCompact_Icc
    have hmono : ∫ z in Set.Icc (0 : ℝ) 1, ‖coordPartialDeriv i f (x + z • (x₀ - x))‖ ≤ M i :=
      (MeasureTheory.setIntegral_mono_on hseg_int
        (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc
        fun z hz ↦ hM _ (hconv.add_smul_sub_mem hx hx₀ hz) i).trans_eq (by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
            Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul])
    calc |x i - x₀ i| * ‖∫ z in Set.Icc (0 : ℝ) 1, coordPartialDeriv i f (x + z • (x₀ - x))‖
        ≤ |x i - x₀ i| * M i := mul_le_mul_of_nonneg_left (hnorm.trans hmono) (abs_nonneg _)
      _ = M i * |x i - x₀ i| := mul_comm _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) hlin 2).trans ?_
  simpa [mul_pow] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ M i * |x i - x₀ i|)

/-- **Radius-relaxed two-point segment norm bound** (`0 ≤ ρ`) deduced from
`norm_sub_sq_le_of_coordPartialDeriv_le`. -/
theorem norm_sub_sq_le_add_sq_of_coordPartialDeriv_le {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x x₀ : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hx₀ : x₀ ∈ U) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ 1 f U)
    {M : Fin d → ℝ} (hM : ∀ w ∈ U, ∀ i : Fin d, ‖coordPartialDeriv i f w‖ ≤ M i) :
    ‖f x - f x₀‖ ^ 2 ≤ (d : ℝ) * ∑ i : Fin d, M i ^ 2 * (|x i - x₀ i| + ρ) ^ 2 := by
  refine (norm_sub_sq_le_of_coordPartialDeriv_le hU hconv hx hx₀ hf hM).trans ?_
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg d)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (le_add_of_nonneg_right hρ) 2) (sq_nonneg _)
end EuclideanAveragedTaylor

/-! ### Section 4: Sharpness of the Order Factor and Planar Non-Vacuity Witnesses -/
section SharpnessAndWitnesses

/-- Omitting the factor `g` from the multi-index integral remainder kernel scales the exact
ball-averaged Taylor remainder by `1 / g`. -/
theorem unweighted_multiIndex_integral_eq_inv_smul_remainder {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {d g : ℕ} (hg : 1 ≤ g)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hconv : Convex ℝ U)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {ρ : ℝ} (hB : Metric.closedBall x₀ ρ ⊆ U) (hx : x ∈ U)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiffOn ℝ g f U)
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : ContinuousOn η (Metric.closedBall x₀ ρ))
    (hη_one : ∫ y in Metric.ball x₀ ρ, η y = 1) :
    (∫ y in Metric.ball x₀ ρ, η y • ∑ α ∈ multiIndicesOfDeg d g, multiIndexPow (x - y) α •
      ∫ z in Set.Icc (0 : ℝ) 1, (z ^ (g - 1) / (multiIndexFactorial α : ℝ)) •
        iteratedCoordDeriv α f (x + z • (y - x))) =
      ((g : ℝ)⁻¹) • averagedTaylorRemainder volume (Metric.ball x₀ ρ) η g f x := by
  rw [averagedTaylorRemainder_eq_multiIndex_integral hg hU hconv hB hx hf hη_cont hη_one]
  rw [← MeasureTheory.integral_smul ((g : ℝ)⁻¹)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
  rw [smul_comm ((g : ℝ)⁻¹) (η y)]
  refine congrArg (η y • ·) ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_comm ((g : ℝ)⁻¹) (multiIndexPow (x - y) α), ← MeasureTheory.integral_smul ((g : ℝ)⁻¹)]
  refine congrArg (multiIndexPow (x - y) α • ·)
    (MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun z _ ↦ ?_)
  rw [smul_smul]; congr 1
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hg)
  field_simp [hg_ne]

/-- On `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), the second-order (`g = 2`) ball-averaged Taylor
remainder of `f(w) = (w 0)^2` on `Metric.ball x₀ ρ` against any nonnegative normalized continuous
bump `η` is strictly positive: `0 < R^2 f(x)`. -/
theorem averagedTaylorRemainder_two_coord_sq_pos {d : ℕ} (hd : 1 ≤ d)
    (x₀ x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : ContinuousOn η (Metric.closedBall x₀ ρ))
    (hη_nonneg : ∀ y ∈ Metric.ball x₀ ρ, 0 ≤ η y)
    (hη_one : ∫ y in Metric.ball x₀ ρ, η y = 1) :
    0 < averagedTaylorRemainder volume (Metric.ball x₀ ρ) η 2
      (fun w : EuclideanSpace ℝ (Fin d) ↦ (w ⟨0, hd⟩) ^ 2) x := by
  let i₀ : Fin d := ⟨0, hd⟩
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ (w i₀) ^ 2
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i₀
  have hq_cd : ContDiff ℝ 2 q := (L.contDiff.pow 2).of_le le_top
  have hq_deriv : ∀ y : EuclideanSpace ℝ (Fin d), fderiv ℝ q y (x - y) =
      2 * y i₀ * (x i₀ - y i₀) := fun y ↦ by
    have hfd : HasFDerivAt q ((2 * L y) • L) y := by
      simpa [q, L, smul_eq_mul, mul_assoc] using (L.hasFDerivAt.pow 2)
    rw [hfd.fderiv]; simp [L, smul_eq_mul, mul_assoc]
  have hT2 : ∀ y : EuclideanSpace ℝ (Fin d), q x - frechetTaylorPoly 2 q y x =
      (x i₀ - y i₀) ^ 2 := fun y ↦ by rw [frechetTaylorPoly_two, hq_deriv y]; dsimp [q]; ring
  have hfx : q x = ∫ y in Metric.ball x₀ ρ, η y * q x := by
    rw [MeasureTheory.integral_mul_const, hη_one, one_mul]
  have hint_const : IntegrableOn (fun y ↦ η y * q x) (Metric.ball x₀ ρ) volume :=
    integrableOn_ball_of_continuousOn_closedBall
      (hη_cont.mul (continuousOn_const : ContinuousOn (fun _ ↦ q x) _))
  have hint_poly : IntegrableOn (fun y ↦ η y * frechetTaylorPoly 2 q y x)
      (Metric.ball x₀ ρ) volume :=
    integrableOn_ball_of_continuousOn_closedBall (hη_cont.mul
      (continuousOn_frechetTaylorPoly_center (x := x) isOpen_univ hq_cd.contDiffOn (subset_univ _)))
  have hrem_eq : averagedTaylorRemainder volume (Metric.ball x₀ ρ) η 2 q x =
      ∫ y in Metric.ball x₀ ρ, η y * (x i₀ - y i₀) ^ 2 := by
    rw [averagedTaylorRemainder_def, averagedTaylorPoly_def]; conv_lhs => rw [hfx]
    simp_rw [smul_eq_mul]; rw [← MeasureTheory.integral_sub hint_const hint_poly]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
    rw [← mul_sub, hT2 y]
  rw [hrem_eq]
  have hint_sq : IntegrableOn (fun y ↦ η y * (x i₀ - y i₀) ^ 2) (Metric.ball x₀ ρ) volume :=
    integrableOn_ball_of_continuousOn_closedBall (hη_cont.mul (((continuousOn_const :
      ContinuousOn (fun _ ↦ x i₀) _).sub
        (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.continuousOn).pow 2))
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_ball
      fun y hy ↦ mul_nonneg (hη_nonneg y hy) (sq_nonneg _)) hint_sq).2 ?_
  have hex_y1 : ∃ y₁ ∈ Metric.ball x₀ ρ, 0 < η y₁ := by
    by_contra hnone; push Not at hnone
    have hzero_on : Set.EqOn η 0 (Metric.ball x₀ ρ) := fun y hy ↦
      le_antisymm (hnone y hy) (hη_nonneg y hy)
    have hzero_int : ∫ y in Metric.ball x₀ ρ, η y = 0 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_ball hzero_on]; simp
    linarith [hη_one, hzero_int]
  rcases hex_y1 with ⟨y₁, hy₁_ball, hy₁_pos⟩
  have hη_open : ContinuousOn η (Metric.ball x₀ ρ) := hη_cont.mono Metric.ball_subset_closedBall
  have hnhds : Metric.ball x₀ ρ ∈ 𝓝 y₁ := Metric.isOpen_ball.mem_nhds hy₁_ball
  have hev_pos : ∀ᶠ y in 𝓝 y₁, 0 < η y :=
    (hη_open.continuousAt hnhds).eventually (lt_mem_nhds hy₁_pos)
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds hev_pos) with ⟨δ, hδ_pos, hδ⟩
  let t : ℝ := if y₁ i₀ = x i₀ then δ / 2 else 0
  let y₂ : EuclideanSpace ℝ (Fin d) := y₁ + t • EuclideanSpace.single i₀ (1 : ℝ)
  have hy₂_norm : ‖y₂ - y₁‖ < δ := by
    by_cases heq : y₁ i₀ = x i₀
    · simp only [y₂, t, heq, ↓reduceIte, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ_pos), PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hδ_pos
    · simp [y₂, t, heq, hδ_pos]
  have hy₂_ev : y₂ ∈ Metric.ball x₀ ρ ∩ {y | 0 < η y} := hδ (mem_ball_iff_norm.mpr hy₂_norm)
  have hy₂_ball : y₂ ∈ Metric.ball x₀ ρ := hy₂_ev.1; have hy₂_η : 0 < η y₂ := hy₂_ev.2
  have hy₂_ne : y₂ i₀ ≠ x i₀ := by
    by_cases heq : y₁ i₀ = x i₀
    · simp only [y₂, t, heq, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, mul_one, ne_eq]; linarith [hδ_pos]
    · simp [y₂, t, heq]
  have h1 : ∀ᶠ y in 𝓝 y₂, 0 < η y * (x i₀ - y i₀) ^ 2 := by
    have hη2 : ContinuousAt η y₂ := hη_open.continuousAt (Metric.isOpen_ball.mem_nhds hy₂_ball)
    have hcont_sub : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (x i₀ - y i₀) ^ 2) y₂ :=
      ((continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous).pow 2).continuousAt
    exact (hη2.mul hcont_sub).eventually
      (lt_mem_nhds (mul_pos hy₂_η (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hy₂_ne)))))
  rcases Metric.mem_nhds_iff.mp (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hy₂_ball) h1) with
    ⟨ε, hε_pos, hε⟩
  have hsub : Metric.ball y₂ ε ⊆
      (Function.support fun y ↦ η y * (x i₀ - y i₀) ^ 2) ∩ Metric.ball x₀ ρ := fun w hw ↦
    ⟨(hε hw).2.ne', (hε hw).1⟩
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume y₂ hε_pos) (MeasureTheory.measure_mono hsub)

/-- **Strict quadratic discrepancy (`g = 2`)**: omitting the factor `g = 2` from the Brenner–Scott
integral remainder formula on `f(w) = (w 0)^2` strictly halves the nonzero remainder and therefore
produces a strictly distinct value (`≠`). -/
theorem unweighted_remainder_two_coord_sq_ne {d : ℕ} (hd : 1 ≤ d)
    (x₀ x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ} (hη_cont : ContinuousOn η (Metric.closedBall x₀ ρ))
    (hη_nonneg : ∀ y ∈ Metric.ball x₀ ρ, 0 ≤ η y)
    (hη_one : ∫ y in Metric.ball x₀ ρ, η y = 1) :
    (∫ y in Metric.ball x₀ ρ, η y • ∑ α ∈ multiIndicesOfDeg d 2, multiIndexPow (x - y) α •
      ∫ z in Set.Icc (0 : ℝ) 1, (z ^ (2 - 1) / (multiIndexFactorial α : ℝ)) •
        iteratedCoordDeriv α (fun w : EuclideanSpace ℝ (Fin d) ↦ (w ⟨0, hd⟩) ^ 2)
          (x + z • (y - x))) ≠
      averagedTaylorRemainder volume (Metric.ball x₀ ρ) η 2
        (fun w : EuclideanSpace ℝ (Fin d) ↦ (w ⟨0, hd⟩) ^ 2) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hd⟩
  have hq_cd : ContDiffOn ℝ 2 (fun w : EuclideanSpace ℝ (Fin d) ↦ (w ⟨0, hd⟩) ^ 2) Set.univ :=
    ((L.contDiff.pow 2).of_le le_top).contDiffOn
  rw [unweighted_multiIndex_integral_eq_inv_smul_remainder (g := 2) (by decide) isOpen_univ
    convex_univ (Set.subset_univ _) (Set.mem_univ x) hq_cd hη_cont hη_one]
  have hpos := averagedTaylorRemainder_two_coord_sq_pos hd x₀ x hη_cont hη_nonneg hη_one
  rw [smul_eq_mul]; linarith

/-- **Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`**: exhibits a smooth
normalized ball mollifier `η` on `Metric.ball 0 1`, an affine coordinate map `ℓ` with exact
second-order reproduction (`R^2 ℓ = 0`) and nontrivial first-order remainder satisfying the sharp
bound (`0 < ‖R^1 ℓ(x)‖^2 ≤ 18`), and a quadratic map `q` realizing strict discrepancy for the
unweighted `g = 2` kernel. -/
theorem exists_planar_averagedTaylor_witness :
    ∃ (η : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ η ∧ (∀ y, 0 ≤ η y) ∧ Function.support η = Metric.ball 0 1 ∧
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, η y = 1 ∧
      averagedTaylorRemainder volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 2
        (fun w ↦ w 0) x = 0 ∧
      0 < ‖averagedTaylorRemainder volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 1
        (fun w ↦ w 0) x‖ ^ 2 ∧
      ‖averagedTaylorRemainder volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 1
        (fun w ↦ w 0) x‖ ^ 2 ≤ 18 ∧
      0 < averagedTaylorRemainder volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 2
        (fun w ↦ (w 0) ^ 2) x ∧
      (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        η y • ∑ α ∈ multiIndicesOfDeg 2 2, multiIndexPow (x - y) α •
          ∫ z in Set.Icc (0 : ℝ) 1, (z ^ (2 - 1) / (multiIndexFactorial α : ℝ)) •
            iteratedCoordDeriv α (fun w ↦ (w 0) ^ 2) (x + z • (y - x))) ≠
        averagedTaylorRemainder volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 2
          (fun w ↦ (w 0) ^ 2) x := by
  obtain ⟨η, hη_cd, hη_nonneg, hη_supp, hη_one⟩ :=
    exists_smooth_mollifier_ball (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
  let ℓ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ w 0
  have hℓ_cd : ContDiff ℝ ∞ ℓ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hℓ_cd2 : ContDiffOn ℝ 2 ℓ Set.univ := (hℓ_cd.of_le (by simp)).contDiffOn
  have hℓ_cd1 : ContDiffOn ℝ 1 ℓ Set.univ := (hℓ_cd.of_le (by simp)).contDiffOn
  have hℓ_zero2 : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      iteratedFDeriv ℝ 2 ℓ z = 0 := fun z _ ↦ by
    ext v
    have hfd : fderiv ℝ ℓ = fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
      funext fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
    rw [iteratedFDeriv_two_apply]
    have hfd1 : fderiv ℝ (fun y ↦ fderiv ℝ ℓ y) z = 0 := by
      rw [hfd]; exact fderiv_const_apply (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    simp [hfd1]
  have hη_cont : ContinuousOn η (Metric.closedBall 0 1) := hη_cd.continuous.continuousOn
  have hR2 : averagedTaylorRemainder volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 2
      ℓ x = 0 := by
    rw [averagedTaylorRemainder_def,
      averagedTaylorPoly_eq_self_of_iteratedFDeriv_eq_zero (by decide) isOpen_univ convex_univ
        (Set.subset_univ _) (Set.mem_univ x) hℓ_cd2 hℓ_zero2 hη_one, sub_self]
  have hR1_ge : 1 ≤ averagedTaylorRemainder volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      η 1 ℓ x := by
    have hQ1 : averagedTaylorPoly volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 1 ℓ x =
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, η y * ℓ y := by
      rw [averagedTaylorPoly_one_eq]; simp [smul_eq_mul]
    have hfx : 2 = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, η y * 2 := by
      rw [MeasureTheory.integral_mul_const, hη_one, one_mul]
    have hint1 : IntegrableOn (fun y ↦ η y * (2 : ℝ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume :=
      integrableOn_ball_of_continuousOn_closedBall
        (hη_cont.mul (continuousOn_const : ContinuousOn (fun _ ↦ (2 : ℝ)) _))
    have hint2 : IntegrableOn (fun y ↦ η y * ℓ y)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume :=
      integrableOn_ball_of_continuousOn_closedBall (hη_cont.mul hℓ_cd.continuous.continuousOn)
    have hR1_int : averagedTaylorRemainder volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
        η 1 ℓ x = ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, η y * (2 - ℓ y) := by
      rw [averagedTaylorRemainder_def, hQ1, show ℓ x = 2 by simp [ℓ, x]]
      conv_lhs => rw [hfx]; rw [← MeasureTheory.integral_sub hint1 hint2]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_ball fun y _ ↦ by ring
    rw [hR1_int]
    have hmono := MeasureTheory.setIntegral_mono_on
      (integrableOn_ball_of_continuousOn_closedBall hη_cont)
      (integrableOn_ball_of_continuousOn_closedBall
        (hη_cont.mul ((continuousOn_const : ContinuousOn (fun _ ↦ (2 : ℝ)) _).sub
          hℓ_cd.continuous.continuousOn)))
      measurableSet_ball fun y hy ↦ by
        have hy0 : ℓ y < 1 := by
          have hnorm : |y 0| ≤ ‖y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) y 0
          have hlt : ‖y‖ < 1 := by simpa [mem_ball_iff_norm] using hy
          exact (abs_lt.mp (hnorm.trans_lt hlt)).2
        simpa using mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 2 - ℓ y) (hη_nonneg y)
    have hmono' : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, η y ≤
        ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, η y * (2 - ℓ y) := hmono
    linarith [hη_one]
  have hR1_pos_sq : 0 < ‖averagedTaylorRemainder volume
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 1 ℓ x‖ ^ 2 := by
    have habs : 1 ≤ |averagedTaylorRemainder volume
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 1 ℓ x| := hR1_ge.trans (le_abs_self _)
    have hsq : 1 ≤ |averagedTaylorRemainder volume
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 1 ℓ x| ^ 2 := by nlinarith
    simpa [Real.norm_eq_abs] using lt_of_lt_of_le zero_lt_one hsq
  let M : Fin 2 → ℝ := ![1, 0]
  have hM : ∀ w ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))), ∀ i : Fin 2,
      ‖coordPartialDeriv i ℓ w‖ ≤ M i := fun w _ i ↦ by
    rw [coordPartialDeriv_def]
    change ‖fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w (EuclideanSpace.single i 1)‖ ≤ M i
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv]; fin_cases i <;> simp [M]
  have hR1_le : ‖averagedTaylorRemainder volume
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) η 1 ℓ x‖ ^ 2 ≤ 18 := by
    have hbd := norm_averagedTaylorRemainder_one_sq_le_of_bound isOpen_univ convex_univ
      (Set.subset_univ _) (Set.mem_univ x) hℓ_cd1 hη_cont (fun y _ ↦ hη_nonneg y) hη_one hM
    have hsum : ((2 : ℕ) : ℝ) * ∑ i : Fin 2, M i ^ 2 *
        (|x i - (0 : EuclideanSpace ℝ (Fin 2)) i| + 1) ^ 2 = 18 := by
      rw [Fin.sum_univ_two]
      have hx0 : x 0 = 2 := by simp [x]
      have hx1 : x 1 = 0 := by simp [x]
      rw [hx0, hx1]; simp [M]; norm_num
    exact hbd.trans hsum.le
  exact ⟨η, x, hη_cd, hη_nonneg, hη_supp, hη_one, hR2, hR1_pos_sq, hR1_le,
    averagedTaylorRemainder_two_coord_sq_pos (by decide) 0 x hη_cont (fun y _ ↦ hη_nonneg y) hη_one,
    unweighted_remainder_two_coord_sq_ne (by decide) 0 x hη_cont (fun y _ ↦ hη_nonneg y) hη_one⟩
end SharpnessAndWitnesses
end AveragedTaylor
