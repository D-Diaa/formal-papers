/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnconditionalBasisRigidity.QuasiNormed
public import Mathlib.Analysis.LocallyConvex.Basic

import Mathlib.Analysis.PSeries

/-!
# Quasi-Normed Spaces, `p`-Banach Spaces, and Summability in Sequence Spaces

This module develops the foundational theory of `p`-seminorms, `p`-norms, and complete
`p`-normed (`p`-Banach) spaces for `0 < p ≤ 1` over normed fields `𝕜`, together with the
sequence spaces `ℓ^p(I, 𝕜)` and their non-locally-convex geometry for `0 < p < 1`, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Condensed.LiquidNuclear.PSeminorm`: `p`-seminorms on a `𝕜`-module `E`, with `FunLike`,
  pointwise zero/addition/partial-order instances, and linear-map pullback
  `PaperLib.Condensed.LiquidNuclear.PSeminorm.comp`.
* `PaperLib.Condensed.LiquidNuclear.PNorm`: point-separating `p`-norms inducing metric and uniform
  space structures (`PaperLib.Condensed.LiquidNuclear.PNorm.toMetricSpace`,
  `PaperLib.Condensed.LiquidNuclear.PNorm.toUniformSpace`) and canonical `1`-norms on normed spaces
  (`PaperLib.Condensed.LiquidNuclear.PNorm.ofNormedSpace`).
* `PaperLib.Condensed.LiquidNuclear.PBanachSpace`: bundled complete `p`-normed spaces
  (`0 < p ≤ 1`), with Banach-space embedding
  `PaperLib.Condensed.LiquidNuclear.PBanachSpace.ofBanach`, closed subspaces
  `PaperLib.Condensed.LiquidNuclear.PBanachSpace.closedSubspace`, and quotients
  `PaperLib.Condensed.LiquidNuclear.PBanachSpace.quotient`.
* `PaperLib.Condensed.LiquidNuclear.lpSequenceSpace`, `PaperLib.Condensed.LiquidNuclear.lpPNorm`,
  `PaperLib.Condensed.LiquidNuclear.lpPBanachSpace`,
  `PaperLib.Condensed.LiquidNuclear.lpSequenceInclusion`: the sequence spaces `ℓ^p(I, 𝕜)`
  (`0 < p ≤ 1`), their `p`-Banach structures, and canonical linear inclusions
  `ℓ^p(I, 𝕜) →ₗ[𝕜] ℓ^q(I, 𝕜)`.

## Main results

* `PaperLib.Condensed.LiquidNuclear.rpow_add_le_add_rpow_of_pos_le_one`,
  `PaperLib.Condensed.LiquidNuclear.rpow_add_lt_add_rpow_of_pos_lt_one`,
  `PaperLib.Condensed.LiquidNuclear.rpow_sum_le_sum_rpow`,
  `PaperLib.Condensed.LiquidNuclear.sum_rpow_rpow_inv_le_of_le`: scalar `p`-subadditivity and
  monotonicity of finite `ℓ^p` quasi-norms.
* `PaperLib.Condensed.LiquidNuclear.PNorm.continuous`,
  `PaperLib.Condensed.LiquidNuclear.PNorm.isPSubadditiveNorm_rpow_inv`: continuity of a `p`-norm
  in its induced topology and bridge to `NormedSpace.IsPSubadditiveNorm`.
* `PaperLib.Condensed.LiquidNuclear.PBanachSpace.tendsto_sum_of_summable_pNorm`,
  `PaperLib.Condensed.LiquidNuclear.PBanachSpace.quotient`: unconditional series convergence in
  `p`-Banach spaces and completeness of quotients by closed submodules.
* `PaperLib.Condensed.LiquidNuclear.completeSpace_lpSequenceSpace`,
  `PaperLib.Condensed.LiquidNuclear.lpSequence_inclusion_monotone_lt`: completeness of `ℓ^p(I, 𝕜)`
  and monotonicity / strict contraction / strict inclusion for `0 < p < q ≤ 1`.
* `PaperLib.Condensed.LiquidNuclear.lpSequenceSpace_convexHull_ball_unbounded`,
  `PaperLib.Condensed.LiquidNuclear.not_locallyConvexSpace_lpSequenceSpace`,
  `PaperLib.Condensed.LiquidNuclear.pBanachSpaceWitness_nontrivial`,
  `PaperLib.Condensed.LiquidNuclear.not_locallyConvexSpace_pBanachSpaceWitness`: unbounded convex
  hulls of `p`-norm balls and failure of local convexity for `0 < p < 1`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics 233, Springer, 2016, Chapter 2 (`doi:10.1007/978-3-319-31557-7`,
  `ISBN 3-319-31557-9`).
* P. Scholze, *Lectures on Condensed Mathematics*, Lecture Notes, 2019, Lectures 6–7.
* P. Scholze, *Lectures on Analytic Geometry*, 2026, §8 (`doi:10.48550/arxiv.2605.03655`).

## Tags

p-norm, p-Banach space, quasi-normed space, sequence space, local convexity
-/

public section

open Filter Finset Function Set
open scoped ENNReal Topology Uniformity lp

namespace PaperLib.Condensed.LiquidNuclear

universe u v w

/-! ### Section 1: Scalar `p`-subadditivity (`0 < p ≤ 1`) and `ℓ^p` comparison -/

section ScalarSubadditivity

/-- Scalar `p`-subadditivity: `(a + b) ^ p ≤ a ^ p + b ^ p` for `0 ≤ a`, `0 ≤ b`,
and `0 < p ≤ 1`. -/
theorem rpow_add_le_add_rpow_of_pos_le_one {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p :=
  Real.rpow_add_le_add_rpow ha hb hp₀.le hp₁

/-- Strict scalar `p`-subadditivity: `(a + b) ^ p < a ^ p + b ^ p` for `0 < a`, `0 < b`,
and `0 < p < 1`. -/
theorem rpow_add_lt_add_rpow_of_pos_lt_one {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (_hp₀ : 0 < p) (hp₁ : p < 1) : (a + b) ^ p < a ^ p + b ^ p := by
  have hab : 0 < a + b := add_pos ha hb
  have hp_neg : p - 1 < 0 := sub_neg.mpr hp₁
  have hsplit : ∀ {x : ℝ}, 0 < x → x ^ p = x * x ^ (p - 1) := fun {x} hx ↦ by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  rw [hsplit hab, hsplit ha, hsplit hb, add_mul]
  exact add_lt_add
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg ha (lt_add_of_pos_right a hb) hp_neg) ha)
    (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hb (lt_add_of_pos_left b ha) hp_neg) hb)

/-- Finite-sum `p`-subadditivity: `(∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p` for
`0 < p ≤ 1` and nonnegative terms `f i ≥ 0`. -/
theorem rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp₀.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (rpow_add_le_add_rpow_of_pos_le_one ha0 hs0 hp₀ hp₁).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Monotonicity of finite `ℓ^p`-norms: `(∑ i ∈ s, f i ^ q) ^ (1 / q) ≤
(∑ i ∈ s, f i ^ p) ^ (1 / p)` for `0 < p ≤ q` and nonnegative terms `f i ≥ 0`. -/
theorem sum_rpow_rpow_inv_le_of_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p q : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  have hq₀ : 0 < q := hp₀.trans_le hpq
  have hsub : (∑ i ∈ s, f i ^ q) ^ (p / q) ≤ ∑ i ∈ s, (f i ^ q) ^ (p / q) :=
    rpow_sum_le_sum_rpow s (fun i ↦ f i ^ q) (fun i hi ↦ Real.rpow_nonneg (hf i hi) q)
      (div_pos hp₀ hq₀) ((div_le_one hq₀).mpr hpq)
  have hrew : ∑ i ∈ s, (f i ^ q) ^ (p / q) = ∑ i ∈ s, f i ^ p :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← Real.rpow_mul (hf i hi), mul_div_cancel₀ p hq₀.ne']
  rw [hrew] at hsub
  have hsum_q_nn : 0 ≤ ∑ i ∈ s, f i ^ q :=
    Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) q
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_q_nn (p / q)) hsub
    (one_div_pos.mpr hp₀).le
  rwa [← Real.rpow_mul hsum_q_nn,
    show (p / q) * (1 / p) = 1 / q by field_simp [hp₀.ne', hq₀.ne']] at hpow

end ScalarSubadditivity

/-! ### Section 2: `PSeminorm` and `PNorm` -/

section PSeminormSection

/-- A `p`-seminorm on a `𝕜`-module `E` (`p ∈ ℝ`) is a map `q : E → ℝ` satisfying `q 0 = 0`,
subadditivity `q (x + y) ≤ q x + q y`, and `p`-homogeneity `q (c • x) = ‖c‖ ^ p * q x`. -/
structure PSeminorm (𝕜 : Type u) (E : Type v) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (p : ℝ) where
  /-- Underlying real-valued function of a `p`-seminorm. -/
  toFun : E → ℝ
  /-- Value at zero is zero. -/
  map_zero' : toFun 0 = 0
  /-- Subadditivity of the `p`-seminorm. -/
  add_le' : ∀ x y : E, toFun (x + y) ≤ toFun x + toFun y
  /-- `p`-homogeneity under scalar multiplication. -/
  smul' : ∀ (c : 𝕜) (x : E), toFun (c • x) = ‖c‖ ^ p * toFun x

namespace PSeminorm

variable {𝕜 : Type u} {E : Type v} {F : Type w}
  [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] {p : ℝ}

instance instFunLike : FunLike (PSeminorm 𝕜 E p) E ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (q : PSeminorm 𝕜 E p) : q.toFun = q := rfl

@[ext] theorem ext {q₁ q₂ : PSeminorm 𝕜 E p} (h : ∀ x, q₁ x = q₂ x) : q₁ = q₂ :=
  DFunLike.ext q₁ q₂ h

@[simp] theorem map_zero (q : PSeminorm 𝕜 E p) : q 0 = 0 := q.map_zero'

@[simp] theorem map_smul (q : PSeminorm 𝕜 E p) (c : 𝕜) (x : E) : q (c • x) = ‖c‖ ^ p * q x :=
  q.smul' c x

@[simp] theorem map_neg (q : PSeminorm 𝕜 E p) (x : E) : q (-x) = q x := by
  rw [← neg_one_smul 𝕜 x, q.map_smul, norm_neg, norm_one, Real.one_rpow, one_mul]

/-- Subadditivity of a `p`-seminorm. -/
theorem add_le (q : PSeminorm 𝕜 E p) (x y : E) : q (x + y) ≤ q x + q y := q.add_le' x y

/-- Difference bound for a `p`-seminorm: `q (x - y) ≤ q x + q y`. -/
theorem sub_le (q : PSeminorm 𝕜 E p) (x y : E) : q (x - y) ≤ q x + q y := by
  rw [sub_eq_add_neg]; exact (q.add_le x (-y)).trans_eq (by rw [q.map_neg])

/-- Symmetry of `q (x - y)` in `x` and `y`. -/
theorem map_sub_comm (q : PSeminorm 𝕜 E p) (x y : E) : q (x - y) = q (y - x) := by
  rw [← neg_sub y x, q.map_neg]

/-- Nonnegativity of a `p`-seminorm, derived from `0 = q (x + -x) ≤ 2 * q x`. -/
theorem nonneg (q : PSeminorm 𝕜 E p) (x : E) : 0 ≤ q x := by
  have h : (0 : ℝ) ≤ q x + q x := by simpa [q.map_zero, q.map_neg] using q.add_le x (-x)
  linarith

/-- Reverse triangle inequality for a `p`-seminorm: `|q x - q y| ≤ q (x - y)`. -/
theorem abs_sub_le (q : PSeminorm 𝕜 E p) (x y : E) : |q x - q y| ≤ q (x - y) := by
  rw [_root_.abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := q.add_le (x - y) y; rw [sub_add_cancel] at h; linarith
  · have h := q.add_le (y - x) x; rw [sub_add_cancel, q.map_sub_comm] at h; linarith

/-- Finite-sum subadditivity for a `p`-seminorm. -/
theorem sum_le (q : PSeminorm 𝕜 E p) {ι : Type*} (s : Finset ι) (f : ι → E) :
    q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (q.add_le _ _).trans (add_le_add le_rfl ih)

/-- Pullback of a `p`-seminorm along a `𝕜`-linear map. -/
@[expose] def comp (q : PSeminorm 𝕜 E p) (f : F →ₗ[𝕜] E) : PSeminorm 𝕜 F p where
  toFun x := q (f x)
  map_zero' := by simp
  add_le' x y := by rw [map_add]; exact q.add_le (f x) (f y)
  smul' c x := by rw [LinearMap.map_smul, q.map_smul]

@[simp] theorem comp_apply (q : PSeminorm 𝕜 E p) (f : F →ₗ[𝕜] E) (x : F) :
    q.comp f x = q (f x) := rfl

/-- Function-level characterization of a pullback `p`-seminorm. -/
theorem comp_def (q : PSeminorm 𝕜 E p) (f : F →ₗ[𝕜] E) : q.comp f = fun x ↦ q (f x) := rfl

@[simp] theorem comp_id (q : PSeminorm 𝕜 E p) : q.comp (LinearMap.id : E →ₗ[𝕜] E) = q :=
  ext fun _ ↦ rfl

instance instZero : Zero (PSeminorm 𝕜 E p) where
  zero :=
    { toFun := fun _ ↦ 0
      map_zero' := rfl
      add_le' := fun _ _ ↦ by simp
      smul' := fun _ _ ↦ by simp }

@[simp] theorem zero_apply (x : E) : (0 : PSeminorm 𝕜 E p) x = 0 := rfl

instance instAdd : Add (PSeminorm 𝕜 E p) where
  add q₁ q₂ :=
    { toFun := fun x ↦ q₁ x + q₂ x
      map_zero' := by simp
      add_le' := fun x y ↦ by
        change q₁.toFun (x + y) + q₂.toFun (x + y) ≤
          (q₁.toFun x + q₂.toFun x) + (q₁.toFun y + q₂.toFun y)
        exact (add_le_add (q₁.add_le' x y) (q₂.add_le' x y)).trans_eq (by ring)
      smul' := fun c x ↦ by simp [mul_add] }

@[simp] theorem add_apply (q₁ q₂ : PSeminorm 𝕜 E p) (x : E) : (q₁ + q₂) x = q₁ x + q₂ x := rfl

instance instPartialOrder : PartialOrder (PSeminorm 𝕜 E p) :=
  PartialOrder.lift _ DFunLike.coe_injective

/-- Pointwise order characterization on `PSeminorm`. -/
theorem le_def {q₁ q₂ : PSeminorm 𝕜 E p} : q₁ ≤ q₂ ↔ ∀ x, q₁ x ≤ q₂ x := Iff.rfl

end PSeminorm

/-- A `p`-norm on a `𝕜`-module `E` (`p ∈ ℝ`) is a `p`-seminorm `q` that separates points:
`q x = 0 → x = 0`. -/
structure PNorm (𝕜 : Type u) (E : Type v) [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (p : ℝ) extends PSeminorm 𝕜 E p where
  /-- Point separation: if `q x = 0`, then `x = 0`. -/
  eq_zero_of_map_eq_zero' : ∀ x : E, toFun x = 0 → x = 0

instance PNorm.instFunLike {𝕜 : Type u} {E : Type v} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] {p : ℝ} : FunLike (PNorm 𝕜 E p) E ℝ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk s₁ h₁ => cases g with | mk s₂ h₂ =>
    congr; exact DFunLike.coe_injective h

/-- Subadditivity of a `p`-norm: `q (x + y) ≤ q x + q y`. -/
theorem pNorm_add_le {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {p : ℝ} (q : PNorm 𝕜 E p) (x y : E) : q (x + y) ≤ q x + q y :=
  q.toPSeminorm.add_le x y

section PNormAPI

variable {𝕜 : Type u} {E : Type v} {F : Type w}
  [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] {p : ℝ}

@[simp] theorem PNorm.toFun_eq_coe (q : PNorm 𝕜 E p) : q.toFun = q := rfl

@[simp] theorem PNorm.coe_toPSeminorm (q : PNorm 𝕜 E p) : (q.toPSeminorm : E → ℝ) = q := rfl

@[ext] theorem PNorm.ext {q₁ q₂ : PNorm 𝕜 E p} (h : ∀ x, q₁ x = q₂ x) : q₁ = q₂ :=
  DFunLike.ext q₁ q₂ h

@[simp] theorem pNorm_zero (q : PNorm 𝕜 E p) : q 0 = 0 := q.toPSeminorm.map_zero

@[simp] theorem pNorm_smul (q : PNorm 𝕜 E p) (c : 𝕜) (x : E) : q (c • x) = ‖c‖ ^ p * q x :=
  q.toPSeminorm.map_smul c x

@[simp] theorem pNorm_neg (q : PNorm 𝕜 E p) (x : E) : q (-x) = q x := q.toPSeminorm.map_neg x

@[simp] theorem pNorm_eq_zero (q : PNorm 𝕜 E p) {x : E} : q x = 0 ↔ x = 0 :=
  ⟨q.eq_zero_of_map_eq_zero' x, fun h ↦ h ▸ pNorm_zero q⟩

/-- Difference bound for a `p`-norm: `q (x - y) ≤ q x + q y`. -/
theorem pNorm_sub_le (q : PNorm 𝕜 E p) (x y : E) : q (x - y) ≤ q x + q y :=
  q.toPSeminorm.sub_le x y

/-- Symmetry of `q (x - y)` for a `p`-norm. -/
theorem pNorm_sub_comm (q : PNorm 𝕜 E p) (x y : E) : q (x - y) = q (y - x) :=
  q.toPSeminorm.map_sub_comm x y

/-- Nonnegativity of a `p`-norm. -/
theorem pNorm_nonneg (q : PNorm 𝕜 E p) (x : E) : 0 ≤ q x := q.toPSeminorm.nonneg x

@[simp] theorem pNorm_pos_iff (q : PNorm 𝕜 E p) {x : E} : 0 < q x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]; simp [pNorm_nonneg q x]

/-- Finite-sum subadditivity for a `p`-norm. -/
theorem pNorm_sum_le (q : PNorm 𝕜 E p) {ι : Type*} (s : Finset ι) (f : ι → E) :
    q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) :=
  q.toPSeminorm.sum_le s f

/-- Reverse triangle inequality for a `p`-norm: `|q x - q y| ≤ q (x - y)`. -/
theorem pNorm_abs_sub_le (q : PNorm 𝕜 E p) (x y : E) : |q x - q y| ≤ q (x - y) :=
  q.toPSeminorm.abs_sub_le x y

/-- Pullback of a `p`-norm along an injective `𝕜`-linear map. -/
@[expose] def PNorm.comp (q : PNorm 𝕜 E p) (f : F →ₗ[𝕜] E) (hf : Function.Injective f) :
    PNorm 𝕜 F p where
  toPSeminorm := q.toPSeminorm.comp f
  eq_zero_of_map_eq_zero' x hx := hf (by rw [map_zero]; exact (pNorm_eq_zero q).mp hx)

@[simp] theorem PNorm.comp_apply (q : PNorm 𝕜 E p) (f : F →ₗ[𝕜] E)
    (hf : Function.Injective f) (x : F) : q.comp f hf x = q (f x) := rfl

/-- Function-level characterization of a pullback `p`-norm. -/
theorem PNorm.comp_def (q : PNorm 𝕜 E p) (f : F →ₗ[𝕜] E)
    (hf : Function.Injective f) : q.comp f hf = fun x ↦ q (f x) := rfl

/-- Metric space structure on `E` induced by a `p`-norm via `dist x y = q (x - y)`. -/
@[expose, instance_reducible]
def PNorm.toMetricSpace (q : PNorm 𝕜 E p) : MetricSpace E where
  dist x y := q (x - y)
  dist_self x := by simp
  dist_comm x y := pNorm_sub_comm q x y
  dist_triangle x y z := by rw [show x - z = (x - y) + (y - z) by abel]; exact pNorm_add_le q _ _
  edist x y := ENNReal.ofReal (q (x - y))
  edist_dist x y := rfl
  eq_of_dist_eq_zero {x y} h := sub_eq_zero.mp ((pNorm_eq_zero q).mp h)

@[simp] theorem PNorm.dist_eq (q : PNorm 𝕜 E p) (x y : E) :
    @dist E q.toMetricSpace.toDist x y = q (x - y) := rfl

@[simp] theorem PNorm.edist_eq (q : PNorm 𝕜 E p) (x y : E) :
    @edist E q.toMetricSpace.toPseudoMetricSpace.toEDist x y = ENNReal.ofReal (q (x - y)) := rfl

/-- Uniform space structure on `E` induced by a `p`-norm. -/
@[expose, instance_reducible]
def PNorm.toUniformSpace (q : PNorm 𝕜 E p) : UniformSpace E := q.toMetricSpace.toUniformSpace

/-- A `p`-norm `q : E → ℝ` is continuous with respect to its induced uniform topology. -/
theorem PNorm.continuous (q : PNorm 𝕜 E p) :
    @Continuous E ℝ q.toUniformSpace.toTopologicalSpace _ q := by
  let m := q.toMetricSpace
  change @Continuous E ℝ m.toUniformSpace.toTopologicalSpace _ q
  rw [@Metric.continuous_iff E ℝ m.toPseudoMetricSpace _ q]
  intro x ε hε
  exact ⟨ε, hε, fun y hy ↦ by rw [Real.dist_eq]; exact (pNorm_abs_sub_le q y x).trans_lt hy⟩

/-- Bridge to `NormedSpace.IsPSubadditiveNorm`: for `0 < p ≤ 1`, the quasi-norm
`‖x‖ = (q x) ^ (1 / p)` induced by a `p`-norm `q` is `p`-subadditive. -/
theorem PNorm.isPSubadditiveNorm_rpow_inv (q : PNorm 𝕜 E p) (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    @NormedSpace.IsPSubadditiveNorm E _ ⟨fun x ↦ (q x) ^ (1 / p)⟩ p := by
  rw [NormedSpace.isPSubadditiveNorm_iff]
  refine ⟨hp₀, hp₁, fun x ↦ Real.rpow_nonneg (pNorm_nonneg q x) _, fun x y ↦ ?_⟩
  change ((q (x + y)) ^ (1 / p)) ^ p ≤ ((q x) ^ (1 / p)) ^ p + ((q y) ^ (1 / p)) ^ p
  rw [← Real.rpow_mul (pNorm_nonneg q (x + y)), ← Real.rpow_mul (pNorm_nonneg q x),
    ← Real.rpow_mul (pNorm_nonneg q y), one_div_mul_cancel hp₀.ne',
    Real.rpow_one, Real.rpow_one, Real.rpow_one]
  exact pNorm_add_le q x y

end PNormAPI

section PNormOfNormedSpace

/-- Standard `1`-norm on any normed space viewed as a `PNorm 𝕜 E 1`. -/
@[expose] def PNorm.ofNormedSpace (𝕜 : Type u) (E : Type v) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : PNorm 𝕜 E 1 where
  toFun x := ‖x‖
  map_zero' := norm_zero
  add_le' := norm_add_le
  smul' c x := by rw [norm_smul, Real.rpow_one]
  eq_zero_of_map_eq_zero' x hx := norm_eq_zero.mp hx

@[simp] theorem PNorm.ofNormedSpace_apply (𝕜 : Type u) (E : Type v) [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) :
    PNorm.ofNormedSpace 𝕜 E x = ‖x‖ := rfl

end PNormOfNormedSpace

end PSeminormSection

/-! ### Section 3: `PBanachSpace`, closed subspaces, and quotients -/

section PBanachSpaceSection

/-- A `p`-Banach space over a normed field `𝕜` (`0 < p ≤ 1`) is a `𝕜`-vector space equipped
with a `p`-norm whose induced uniform structure is complete. -/
structure PBanachSpace (𝕜 : Type u) [NormedField 𝕜] (p : ℝ) : Type (max u (v + 1)) where
  /-- Underlying vector space carrier. -/
  Carrier : Type v
  /-- Additive commutative group structure on `Carrier`. -/
  toAddCommGroup : AddCommGroup Carrier := by infer_instance
  /-- `𝕜`-module structure on `Carrier`. -/
  toModule : Module 𝕜 Carrier := by infer_instance
  /-- Complete `p`-norm on `Carrier`. -/
  pNorm : PNorm 𝕜 Carrier p
  /-- Strict positivity `0 < p`. -/
  hp_pos : 0 < p
  /-- Subadditivity bound `p ≤ 1`. -/
  hp_le : p ≤ 1
  /-- Completeness of the `p`-norm uniform structure. -/
  complete : @CompleteSpace Carrier pNorm.toUniformSpace

instance instCoeSortPBanachSpace (𝕜 : Type u) [NormedField 𝕜] (p : ℝ) :
    CoeSort (PBanachSpace.{u, v} 𝕜 p) (Type v) where
  coe V := V.Carrier

namespace PBanachSpace

section CoreInstances

variable {𝕜 : Type u} [NormedField 𝕜] {p : ℝ}

@[reducible, expose, instance]
def addCommGroup (V : PBanachSpace.{u, v} 𝕜 p) : AddCommGroup V := V.toAddCommGroup

@[reducible, expose, instance]
def module (V : PBanachSpace.{u, v} 𝕜 p) : Module 𝕜 V := V.toModule

/-- Uniform space structure on a `p`-Banach space induced by its `p`-norm. -/
@[expose, instance_reducible]
def uniformSpace (V : PBanachSpace.{u, v} 𝕜 p) : UniformSpace V := V.pNorm.toUniformSpace

/-- Metric space structure on a `p`-Banach space induced by its `p`-norm. -/
@[expose, instance_reducible]
def metricSpace (V : PBanachSpace.{u, v} 𝕜 p) : MetricSpace V := V.pNorm.toMetricSpace

/-- Distance in a `p`-Banach space equals `V.pNorm (x - y)`. -/
theorem dist_eq (V : PBanachSpace.{u, v} 𝕜 p) (x y : V) :
    @dist V V.metricSpace.toDist x y = V.pNorm (x - y) := rfl

end CoreInstances

section OfBanach

/-- Every Banach space over `𝕜` (`[RCLike 𝕜]`) is a `1`-Banach space. -/
@[expose]
def ofBanach (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] : PBanachSpace.{u, v} 𝕜 1 where
  Carrier := E
  pNorm := PNorm.ofNormedSpace 𝕜 E
  hp_pos := zero_lt_one
  hp_le := le_rfl
  complete := by
    let m := (PNorm.ofNormedSpace 𝕜 E).toMetricSpace
    refine @Metric.complete_of_cauchySeq_tendsto E m.toPseudoMetricSpace fun F hF ↦ ?_
    have hF' : CauchySeq F := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff E ℕ m.toPseudoMetricSpace _ _ F).mp hF ε hε
      exact ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ by simpa [m, dist_eq_norm] using hN m₁ hm₁ n₁ hn₁⟩
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hF'
    refine ⟨a, (@Metric.tendsto_atTop E ℕ m.toPseudoMetricSpace).mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha ε hε
    exact ⟨N, fun n hn ↦ by simpa [m, dist_eq_norm] using hN n hn⟩

@[simp] theorem ofBanach_pNorm_apply (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (x : E) :
    (ofBanach 𝕜 E).pNorm x = ‖x‖ := rfl

end OfBanach

section SeriesAndSubspaces

variable {𝕜 : Type u} [NormedField 𝕜] {p : ℝ}

/-- In any `p`-Banach space `V`, if `∑' n, V.pNorm (u n)` converges in `ℝ`, then `u` is
unconditionally summable in `V` and `V.pNorm (∑' n, u n) ≤ ∑' n, V.pNorm (u n)`. -/
theorem tendsto_sum_of_summable_pNorm (V : PBanachSpace.{u, v} 𝕜 p) {u : ℕ → V}
    (hu : Summable (fun n ↦ V.pNorm (u n))) :
    @Summable V ℕ _ V.pNorm.toUniformSpace.toTopologicalSpace u
        (SummationFilter.unconditional ℕ) ∧
      V.pNorm (@tsum V ℕ _ V.pNorm.toUniformSpace.toTopologicalSpace u
        (SummationFilter.unconditional ℕ)) ≤ ∑' n, V.pNorm (u n) := by
  let instMetric : MetricSpace V := V.metricSpace
  let instComplete : CompleteSpace V := V.complete
  let F : Finset ℕ → V := fun s ↦ ∑ n ∈ s, u n
  -- Step 1: Show the net of finite partial sums `F s` is Cauchy via vanishing `pNorm` tails.
  have hF_cauchy : CauchySeq F := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp hu (ε / 2) (half_pos hε)
    refine ⟨s₀, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    have hsplit : ∀ s : Finset ℕ, s₀ ⊆ s → F s = F s₀ + ∑ n ∈ s \ s₀, u n := fun s hs ↦ by
      dsimp [F]; rw [← Finset.sum_sdiff hs, add_comm]
    have htail : ∀ s : Finset ℕ, V.pNorm (∑ n ∈ s \ s₀, u n) < ε / 2 := fun s ↦ by
      have hlt := hs₀ (s \ s₀) disjoint_sdiff_self_left
      rw [Real.norm_eq_abs, abs_of_nonneg
        (Finset.sum_nonneg fun n _ ↦ pNorm_nonneg V.pNorm (u n))] at hlt
      exact (pNorm_sum_le V.pNorm (s \ s₀) u).trans_lt hlt
    rw [hsplit s₁ hs₁, hsplit s₂ hs₂, dist_eq, add_sub_add_left_eq_sub]
    exact (pNorm_sub_le V.pNorm _ _).trans_lt
      ((add_lt_add (htail s₁) (htail s₂)).trans_eq (add_halves ε))
  -- Step 2: Use completeness on `Finset.range N` to conclude unconditional `HasSum`.
  have hrange_cauchy : CauchySeq (fun N : ℕ ↦ F (Finset.range N)) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨s₀, hs₀⟩ := Metric.cauchySeq_iff.mp hF_cauchy ε hε
      obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s₀
      exact ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ hs₀ _ (hN.trans (Finset.range_mono hm₁))
        _ (hN.trans (Finset.range_mono hn₁))⟩
  obtain ⟨a, ha_range⟩ := cauchySeq_tendsto_of_complete hrange_cauchy
  have ha_hasSum : HasSum u a :=
    tendsto_nhds_of_cauchySeq_of_subseq hF_cauchy tendsto_finset_range ha_range
  -- Step 3: Pass to the limit along `Finset.range N` using continuity of `V.pNorm`.
  refine ⟨⟨a, ha_hasSum⟩, ?_⟩
  rw [ha_hasSum.tsum_eq]
  exact le_of_tendsto_of_tendsto (V.pNorm.continuous.continuousAt.tendsto.comp ha_range)
    hu.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ pNorm_sum_le V.pNorm (Finset.range N) u)

/-- Induced `p`-norm on a `𝕜`-submodule `W` of a `p`-Banach space `V`. -/
@[expose] def subspacePNorm (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V) : PNorm 𝕜 W p :=
  V.pNorm.comp W.subtype Subtype.val_injective

@[simp] theorem subspacePNorm_apply (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V) (x : W) :
    V.subspacePNorm W x = V.pNorm x.1 := rfl

/-- A closed `𝕜`-submodule `W` of a `p`-Banach space `V` inherits a `PBanachSpace 𝕜 p`
structure. -/
@[expose] def closedSubspace (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (hW : @IsClosed V V.pNorm.toUniformSpace.toTopologicalSpace (W : Set V)) :
    PBanachSpace.{u, v} 𝕜 p where
  Carrier := W
  pNorm := V.subspacePNorm W
  hp_pos := V.hp_pos
  hp_le := V.hp_le
  complete := by
    let mW := (V.subspacePNorm W).toMetricSpace
    let instMetric : MetricSpace V := V.metricSpace
    let instComplete : CompleteSpace V := V.complete
    refine @Metric.complete_of_cauchySeq_tendsto W mW.toPseudoMetricSpace fun F hF ↦ ?_
    have hF_V : CauchySeq (fun n ↦ (F n : V)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff W ℕ mW.toPseudoMetricSpace _ _ F).mp hF ε hε
      exact ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ hN m₁ hm₁ n₁ hn₁⟩
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hF_V
    refine ⟨⟨a, hW.mem_of_tendsto ha (Eventually.of_forall fun n ↦ (F n).property)⟩, ?_⟩
    rw [@Metric.tendsto_atTop W ℕ mW.toPseudoMetricSpace]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha ε hε
    exact ⟨N, fun n hn ↦ hN n hn⟩

@[simp] theorem closedSubspace_pNorm_apply (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (hW : @IsClosed V V.pNorm.toUniformSpace.toTopologicalSpace (W : Set V)) (x : W) :
    (V.closedSubspace W hW).pNorm x = V.pNorm x.1 := rfl

private lemma quotientFiber_nonempty (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (x : V ⧸ W) : Nonempty {y : V // Submodule.Quotient.mk y = x} :=
  ⟨⟨Quotient.out x, Quotient.out_eq x⟩⟩

private lemma quotientFiber_bddBelow (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (x : V ⧸ W) :
    BddBelow (Set.range fun z : {z : V // Submodule.Quotient.mk z = x} ↦ V.pNorm z.val) :=
  ⟨0, Set.forall_mem_range.mpr fun z ↦ pNorm_nonneg V.pNorm z.val⟩

private lemma quotientFiber_exists_lt (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    {x : V ⧸ W} {r : ℝ}
    (hr : (⨅ y : {y : V // Submodule.Quotient.mk y = x}, V.pNorm y.val) < r) :
    ∃ y : V, Submodule.Quotient.mk y = x ∧ V.pNorm y < r := by
  have hne : Nonempty {y : V // Submodule.Quotient.mk y = x} := quotientFiber_nonempty V W x
  obtain ⟨⟨y, hy⟩, hy_lt⟩ := exists_lt_of_ciInf_lt hr
  exact ⟨y, hy, hy_lt⟩

/-- Quotient `p`-norm on `V ⧸ W` for a closed `𝕜`-submodule `W` of a `p`-Banach space `V`,
defined by `x ↦ ⨅ (y : V) (_ : Submodule.Quotient.mk y = x), V.pNorm y`. -/
@[expose] noncomputable def quotientPNorm (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (hW : @IsClosed V V.pNorm.toUniformSpace.toTopologicalSpace (W : Set V)) :
    PNorm 𝕜 (V ⧸ W) p where
  toFun x := ⨅ y : {y : V // Submodule.Quotient.mk y = x}, V.pNorm y.1
  map_zero' := by
    -- Step 1: Zero vanishes since `0` represents the zero coset and `pNorm ≥ 0`.
    have hne : Nonempty {y : V // Submodule.Quotient.mk y = (0 : V ⧸ W)} :=
      quotientFiber_nonempty V W 0
    have hle : (⨅ y : {y : V // Submodule.Quotient.mk y = (0 : V ⧸ W)}, V.pNorm y.val) ≤ 0 := by
      have h := ciInf_le (quotientFiber_bddBelow V W 0) ⟨0, Submodule.Quotient.mk_zero W⟩
      simpa [pNorm_zero] using h
    exact le_antisymm hle (le_ciInf fun y ↦ pNorm_nonneg V.pNorm y.val)
  add_le' x₁ x₂ := by
    -- Step 2: Subadditivity by choosing near-infimal representatives and adding.
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y₁, hy₁, hlt₁⟩ := quotientFiber_exists_lt V W (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨y₂, hy₂, hlt₂⟩ := quotientFiber_exists_lt V W (lt_add_of_pos_right _ (half_pos hε))
    have hle : (⨅ y : {y : V // Submodule.Quotient.mk y = x₁ + x₂}, V.pNorm y.val) ≤
        V.pNorm (y₁ + y₂) :=
      ciInf_le (quotientFiber_bddBelow V W (x₁ + x₂))
        ⟨y₁ + y₂, by rw [Submodule.Quotient.mk_add, hy₁, hy₂]⟩
    linarith [pNorm_add_le V.pNorm y₁ y₂]
  smul' c x := by
    -- Step 3: `p`-homogeneity via upper bound `q (c • x) ≤ ‖c‖ ^ p * q x` and inversion by `c⁻¹`.
    have hhalf : ∀ (c₀ : 𝕜) (x₀ : V ⧸ W),
        (⨅ y : {y : V // Submodule.Quotient.mk y = c₀ • x₀}, V.pNorm y.val) ≤
          ‖c₀‖ ^ p * ⨅ y : {y : V // Submodule.Quotient.mk y = x₀}, V.pNorm y.val := by
      intro c₀ x₀
      by_cases hc₀ : c₀ = 0
      · subst hc₀
        rw [zero_smul, norm_zero, Real.zero_rpow V.hp_pos.ne', zero_mul]
        have h := ciInf_le (quotientFiber_bddBelow V W 0) ⟨0, Submodule.Quotient.mk_zero W⟩
        simpa [pNorm_zero] using h
      · have hc_pos : 0 < ‖c₀‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hc₀) p
        have hne : Nonempty {y : V // Submodule.Quotient.mk y = x₀} :=
          quotientFiber_nonempty V W x₀
        rw [← inv_mul_le_iff₀ hc_pos]
        refine le_ciInf fun ⟨y, hy⟩ ↦ ?_
        rw [inv_mul_le_iff₀ hc_pos, ← pNorm_smul V.pNorm c₀ y]
        exact ciInf_le (quotientFiber_bddBelow V W (c₀ • x₀))
          ⟨c₀ • y, by rw [Submodule.Quotient.mk_smul, hy]⟩
    by_cases hc : c = 0
    · subst hc
      have h0 := hhalf 0 x
      rw [zero_smul, norm_zero, Real.zero_rpow V.hp_pos.ne', zero_mul] at h0 ⊢
      have hne : Nonempty {y : V // Submodule.Quotient.mk y = (0 : V ⧸ W)} :=
        quotientFiber_nonempty V W 0
      exact le_antisymm h0 (le_ciInf fun y ↦ pNorm_nonneg V.pNorm y.val)
    · have hc_pos : 0 < ‖c‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) p
      have hinv := hhalf c⁻¹ (c • x)
      rw [inv_smul_smul₀ hc, norm_inv, Real.inv_rpow (norm_nonneg c)] at hinv
      exact le_antisymm (hhalf c x) ((le_inv_mul_iff₀ hc_pos).mp hinv)
  eq_zero_of_map_eq_zero' x hx := by
    -- Step 4: Point separation using closedness of `W` along a `1/(n+1)` sequence in `x`.
    let instMetric : MetricSpace V := V.metricSpace
    obtain ⟨y₀, hy₀⟩ := Quotient.exists_rep x
    have hseq : ∀ n : ℕ, ∃ y : V,
        Submodule.Quotient.mk (p := W) y = Submodule.Quotient.mk (p := W) y₀ ∧
          V.pNorm y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hlt : (⨅ y : {y : V // Submodule.Quotient.mk (p := W) y = x},
          V.pNorm y.val) < 1 / ((n : ℝ) + 1) := by
        change (⨅ y : {y : V // Submodule.Quotient.mk (p := W) y = x},
          V.pNorm y.val) = 0 at hx
        rw [hx]; positivity
      obtain ⟨y, hy, hy_lt⟩ := quotientFiber_exists_lt V W hlt
      exact ⟨y, hy.trans hy₀.symm, hy_lt⟩
    choose y hy_mk hy_norm using hseq
    have hw_tendsto : Tendsto (fun n : ℕ ↦ y₀ - y n) atTop (𝓝 y₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq, show (y₀ - y n) - y₀ = -y n by abel, pNorm_neg]
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      exact (hy_norm n).trans (hle.trans_lt hN)
    rw [← hy₀]
    exact (Submodule.Quotient.mk_eq_zero W).mpr (hW.mem_of_tendsto hw_tendsto
      (Eventually.of_forall fun n ↦ (Submodule.Quotient.eq W).mp (hy_mk n).symm))

/-- Definitional formula for the quotient `p`-norm `V.quotientPNorm W hW`. -/
theorem quotientPNorm_def (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (hW : @IsClosed V V.pNorm.toUniformSpace.toTopologicalSpace (W : Set V)) (x : V ⧸ W) :
    V.quotientPNorm W hW x = ⨅ y : {y : V // Submodule.Quotient.mk y = x}, V.pNorm y.1 := rfl

/-- The quotient map is contractive for `quotientPNorm`. -/
theorem quotientPNorm_mk_le (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (hW : @IsClosed V V.pNorm.toUniformSpace.toTopologicalSpace (W : Set V)) (y : V) :
    V.quotientPNorm W hW (Submodule.Quotient.mk y) ≤ V.pNorm y :=
  ciInf_le (quotientFiber_bddBelow V W (Submodule.Quotient.mk y)) ⟨y, rfl⟩

/-- Quotient `p`-Banach space `V ⧸ W` for a closed `𝕜`-submodule `W` of `V`. -/
@[expose] noncomputable def quotient (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (hW : @IsClosed V V.pNorm.toUniformSpace.toTopologicalSpace (W : Set V)) :
    PBanachSpace.{u, v} 𝕜 p where
  Carrier := V ⧸ W
  pNorm := V.quotientPNorm W hW
  hp_pos := V.hp_pos
  hp_le := V.hp_le
  complete := by
    let mQ := (V.quotientPNorm W hW).toMetricSpace
    let instMetric : MetricSpace V := V.metricSpace
    refine @Metric.complete_of_cauchySeq_tendsto (V ⧸ W) mQ.toPseudoMetricSpace fun u hu ↦ ?_
    -- Step 1: Extract a rapidly Cauchy subsequence with step distances `< 2 ^ (-n)` and lift steps.
    obtain ⟨φ, hφ_mono, hφ_bound⟩ := @Metric.exists_subseq_bounded_of_cauchySeq (V ⧸ W)
      mQ.toPseudoMetricSpace u hu (fun n ↦ (1 / 2 : ℝ) ^ n) (fun _ ↦ by positivity)
    have hstep : ∀ n : ℕ, ∃ v : V,
        Submodule.Quotient.mk v = u (φ (n + 1)) - u (φ n) ∧
          V.pNorm v < (1 / 2 : ℝ) ^ n := fun n ↦ by
      have hlt : V.quotientPNorm W hW (u (φ (n + 1)) - u (φ n)) < (1 / 2 : ℝ) ^ n :=
        hφ_bound n (φ (n + 1)) (hφ_mono.monotone (Nat.le_succ n))
      rw [quotientPNorm_def] at hlt
      exact quotientFiber_exists_lt V W hlt
    choose v hv_mk hv_norm using hstep
    -- Step 2: Sum the lifted increments in `V` via `tendsto_sum_of_summable_pNorm`.
    obtain ⟨hv_sum, _⟩ := V.tendsto_sum_of_summable_pNorm
      (Summable.of_nonneg_of_le (fun n ↦ pNorm_nonneg V.pNorm (v n))
        (fun n ↦ (hv_norm n).le) summable_geometric_two)
    obtain ⟨y₀, hy₀⟩ := Quotient.exists_rep (u (φ 0))
    let s : V := @tsum V ℕ _ V.pNorm.toUniformSpace.toTopologicalSpace v
      (SummationFilter.unconditional ℕ)
    have hisom : Isometry (fun y : V ↦ y₀ + y) :=
      Isometry.of_dist_eq fun a b ↦ by rw [dist_eq, dist_eq, add_sub_add_left_eq_sub]
    have hS_tendsto : Tendsto (fun N : ℕ ↦ y₀ + ∑ n ∈ Finset.range N, v n) atTop (𝓝 (y₀ + s)) :=
      hisom.continuous.continuousAt.tendsto.comp hv_sum.hasSum.tendsto_sum_nat
    -- Step 3: Project along the `1`-Lipschitz quotient map to converge along `u ∘ φ` and hence `u`.
    have hmk_eq : ∀ N : ℕ, Submodule.Quotient.mk (y₀ + ∑ n ∈ Finset.range N, v n) = u (φ N) := by
      intro N
      induction N with
      | zero => rw [Finset.sum_range_zero, add_zero]; exact hy₀
      | succ N ih =>
        rw [Finset.sum_range_succ, ← add_assoc, Submodule.Quotient.mk_add, ih, hv_mk N,
          add_sub_cancel]
    have hmk_lip : @LipschitzWith V (V ⧸ W) V.metricSpace.toPseudoEMetricSpace
        mQ.toPseudoEMetricSpace 1 (Submodule.Quotient.mk : V → V ⧸ W) :=
      lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ by
        rw [PNorm.dist_eq, PNorm.dist_eq, NNReal.coe_one, one_mul, ← Submodule.Quotient.mk_sub]
        exact V.quotientPNorm_mk_le W hW (a - b)
    have hmk_cont : @Continuous V (V ⧸ W) V.uniformSpace.toTopologicalSpace
        mQ.toUniformSpace.toTopologicalSpace (Submodule.Quotient.mk : V → V ⧸ W) :=
      @LipschitzWith.continuous V (V ⧸ W) V.metricSpace.toPseudoEMetricSpace
        mQ.toPseudoEMetricSpace 1 _ hmk_lip
    rw [@continuous_iff_continuousAt V (V ⧸ W) V.uniformSpace.toTopologicalSpace
      mQ.toUniformSpace.toTopologicalSpace] at hmk_cont
    have hsub_tendsto : @Tendsto ℕ (V ⧸ W) (u ∘ φ) atTop
        (@nhds (V ⧸ W) mQ.toUniformSpace.toTopologicalSpace (Submodule.Quotient.mk (y₀ + s))) := by
      simpa only [Function.comp_def, hmk_eq] using
        Filter.Tendsto.comp (hmk_cont (y₀ + s)) hS_tendsto
    exact ⟨Submodule.Quotient.mk (y₀ + s),
      @tendsto_nhds_of_cauchySeq_of_subseq (V ⧸ W) ℕ mQ.toUniformSpace _ u hu
        ℕ φ atTop _ hφ_mono.tendsto_atTop (Submodule.Quotient.mk (y₀ + s)) hsub_tendsto⟩

@[simp] theorem quotient_pNorm_eq (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (hW : @IsClosed V V.pNorm.toUniformSpace.toTopologicalSpace (W : Set V)) (x : V ⧸ W) :
    (V.quotient W hW).pNorm x = V.quotientPNorm W hW x := rfl

/-- The quotient map is contractive for the quotient `p`-Banach space `(V.quotient W hW).pNorm`. -/
theorem quotient_mk_pNorm_le (V : PBanachSpace.{u, v} 𝕜 p) (W : Submodule 𝕜 V)
    (hW : @IsClosed V V.pNorm.toUniformSpace.toTopologicalSpace (W : Set V)) (y : V) :
    (V.quotient W hW).pNorm (Submodule.Quotient.mk y) ≤ V.pNorm y :=
  V.quotientPNorm_mk_le W hW y

end SeriesAndSubspaces

end PBanachSpace

end PBanachSpaceSection

/-! ### Section 4: `lpSequenceSpace`, completeness, strict inclusions, and non-local convexity -/

section LPSequenceSpaces

/-- The sequence space `ℓ^p(I, 𝕜)` over `𝕜 ∈ {ℝ, ℂ}`, defined as `lp (fun _ : I ↦ 𝕜) p`. -/
abbrev lpSequenceSpace (𝕜 : Type u) (I : Type v) [RCLike 𝕜] (p : ℝ) : Type (max u v) :=
  lp (fun _ : I ↦ 𝕜) (ENNReal.ofReal p)

private lemma ofReal_toReal_pos {p : ℝ} (hp₀ : 0 < p) : (0 : ℝ) < (ENNReal.ofReal p).toReal := by
  rwa [ENNReal.toReal_ofReal hp₀.le]

private lemma lp_rpow_summable {𝕜 : Type u} {I : Type v} [RCLike 𝕜] {p : ℝ}
    (hp₀ : 0 < p) (x : lpSequenceSpace 𝕜 I p) : Summable (fun i : I ↦ ‖x i‖ ^ p) := by
  simpa only [ENNReal.toReal_ofReal hp₀.le] using (lp.memℓp x).summable (ofReal_toReal_pos hp₀)

/-- Canonical `p`-norm on `ℓ^p(I, 𝕜)` for `0 < p ≤ 1`, given by `x ↦ ∑' i, ‖x i‖ ^ p`. -/
@[expose] noncomputable def lpPNorm (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) : PNorm 𝕜 (lpSequenceSpace 𝕜 I p) p where
  toFun x := ∑' i : I, ‖x i‖ ^ p
  map_zero' := by simp [Real.zero_rpow hp₀.ne']
  add_le' x y := by
    have hx := lp_rpow_summable hp₀ x
    have hy := lp_rpow_summable hp₀ y
    have hxy := lp_rpow_summable hp₀ (x + y)
    calc
      ∑' i : I, ‖(x + y) i‖ ^ p ≤ ∑' i : I, (‖x i‖ ^ p + ‖y i‖ ^ p) :=
        hxy.tsum_le_tsum (fun i ↦ by
          rw [lp.coeFn_add, Pi.add_apply]
          exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp₀.le).trans
            (rpow_add_le_add_rpow_of_pos_le_one (norm_nonneg _) (norm_nonneg _) hp₀ hp₁))
          (hx.add hy)
      _ = (∑' i : I, ‖x i‖ ^ p) + ∑' i : I, ‖y i‖ ^ p := hx.tsum_add hy
  smul' c x := by
    have hrew : (fun i : I ↦ ‖(c • x) i‖ ^ p) = fun i : I ↦ ‖c‖ ^ p * ‖x i‖ ^ p :=
      funext fun i ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, norm_smul,
          Real.mul_rpow (norm_nonneg c) (norm_nonneg (x i))]
    rw [hrew, tsum_mul_left]
  eq_zero_of_map_eq_zero' x hx := by
    have hnorm_tsum : ‖x‖ ^ p = ∑' i : I, ‖x i‖ ^ p := by
      simpa only [ENNReal.toReal_ofReal hp₀.le] using lp.norm_rpow_eq_tsum (ofReal_toReal_pos hp₀) x
    exact lp.norm_eq_zero_iff.mp
      ((Real.rpow_eq_zero (lp.norm_nonneg' x) hp₀.ne').mp (hnorm_tsum.trans hx))

@[simp] theorem lpPNorm_apply (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (x : lpSequenceSpace 𝕜 I p) :
    lpPNorm 𝕜 I hp₀ hp₁ x = ∑' i : I, ‖x i‖ ^ p := rfl

/-- Relation `lpPNorm 𝕜 I hp₀ hp₁ x = ‖x‖ ^ p` between the `p`-norm and quasi-norm on `ℓ^p`. -/
theorem lpPNorm_eq_norm_rpow (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (x : lpSequenceSpace 𝕜 I p) :
    lpPNorm 𝕜 I hp₀ hp₁ x = ‖x‖ ^ p := by
  simpa only [lpPNorm_apply, ENNReal.toReal_ofReal hp₀.le] using
    (lp.norm_rpow_eq_tsum (ofReal_toReal_pos hp₀) x).symm

/-- Value of `lpPNorm` on a single-coordinate basis vector `lp.single (ENNReal.ofReal p) i c`. -/
theorem lpPNorm_single (𝕜 : Type u) (I : Type v) [RCLike 𝕜] [DecidableEq I] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (i : I) (c : 𝕜) :
    lpPNorm 𝕜 I hp₀ hp₁ (lp.single (ENNReal.ofReal p) i c) = ‖c‖ ^ p := by
  rw [lpPNorm_eq_norm_rpow 𝕜 I hp₀ hp₁, lp.norm_single (ENNReal.ofReal_pos.mpr hp₀)]

/-- Completeness of `ℓ^p(I, 𝕜)` for all `0 < p ≤ 1` under the metric induced by `lpPNorm`. -/
theorem completeSpace_lpSequenceSpace (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    @CompleteSpace (lpSequenceSpace 𝕜 I p) (lpPNorm 𝕜 I hp₀ hp₁).toUniformSpace := by
  let m := (lpPNorm 𝕜 I hp₀ hp₁).toMetricSpace
  refine @Metric.complete_of_cauchySeq_tendsto (lpSequenceSpace 𝕜 I p)
    m.toPseudoMetricSpace fun F hF ↦ ?_
  -- Step 1: Extract coordinatewise limits `f i` from the coordinate domination `‖z i‖ ^ p ≤ q z`.
  have hcoord_le : ∀ (z : lpSequenceSpace 𝕜 I p) (i : I),
      ‖z i‖ ^ p ≤ lpPNorm 𝕜 I hp₀ hp₁ z := fun z i ↦
    (lp_rpow_summable hp₀ z).le_tsum i fun j _ ↦ Real.rpow_nonneg (norm_nonneg (z j)) p
  have hcoord_cauchy : ∀ i : I, CauchySeq (fun n : ℕ ↦ F n i) := fun i ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ ℕ m.toPseudoMetricSpace _ _ F).mp hF (ε ^ p)
        (Real.rpow_pos_of_pos hε p)
      refine ⟨N, fun m₁ hm₁ n₁ hn₁ ↦ ?_⟩
      rw [dist_eq_norm]
      exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp₀).mp
        ((hcoord_le (F m₁ - F n₁) i).trans_lt (hN m₁ hm₁ n₁ hn₁))
  choose f hf_lim using fun i ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy i)
  -- Step 2: Uniform `p`-norm boundedness of `F n` yields `Memℓp f (ENNReal.ofReal p)`.
  obtain ⟨R, _, hR⟩ := @cauchySeq_bdd (lpSequenceSpace 𝕜 I p) m.toPseudoMetricSpace F hF
  have hF_bdd : ∀ n : ℕ, lpPNorm 𝕜 I hp₀ hp₁ (F n) ≤ R + lpPNorm 𝕜 I hp₀ hp₁ (F 0) := fun n ↦ by
    have htri := @dist_triangle (lpSequenceSpace 𝕜 I p) m.toPseudoMetricSpace (F n) (F 0) 0
    change lpPNorm 𝕜 I hp₀ hp₁ (F n - 0) ≤
      @dist (lpSequenceSpace 𝕜 I p) m.toDist (F n) (F 0) + lpPNorm 𝕜 I hp₀ hp₁ (F 0 - 0) at htri
    rw [sub_zero, sub_zero] at htri
    linarith [hR n 0]
  have hf_mem : Memℓp f (ENNReal.ofReal p) :=
    memℓp_gen' (C := R + lpPNorm 𝕜 I hp₀ hp₁ (F 0)) fun s ↦ by
      have hcont : Continuous (fun g : I → 𝕜 ↦ ∑ i ∈ s, ‖g i‖ ^ (ENNReal.ofReal p).toReal) :=
        continuous_finsetSum s fun i _ ↦
          (continuous_apply i).norm.rpow_const fun _ ↦ Or.inr (ofReal_toReal_pos hp₀).le
      refine le_of_tendsto (hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hf_lim))
        (Eventually.of_forall fun n ↦ ?_)
      simp only [ENNReal.toReal_ofReal hp₀.le]
      exact ((lp_rpow_summable hp₀ (F n)).sum_le_tsum s fun i _ ↦
        Real.rpow_nonneg (norm_nonneg (F n i)) p).trans (hF_bdd n)
  -- Step 3: Pass `k → ∞` on finite partial sums to conclude `F n → ⟨f, hf_mem⟩` in `lpPNorm`.
  refine ⟨⟨f, hf_mem⟩, (@Metric.tendsto_atTop (lpSequenceSpace 𝕜 I p) ℕ m.toPseudoMetricSpace).mpr
    fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff _ ℕ m.toPseudoMetricSpace _ _ F).mp hF
    (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have htsum_le : lpPNorm 𝕜 I hp₀ hp₁ (F n - ⟨f, hf_mem⟩) ≤ ε / 2 := by
    refine Real.tsum_le_of_sum_le
      (fun i ↦ Real.rpow_nonneg (norm_nonneg ((F n - ⟨f, hf_mem⟩) i)) p) fun s ↦ ?_
    have hcont : Continuous (fun h : I → 𝕜 ↦ ∑ i ∈ s, ‖F n i - h i‖ ^ p) :=
      continuous_finsetSum s fun i _ ↦
        (continuous_const.sub (continuous_apply i)).norm.rpow_const fun _ ↦ Or.inr hp₀.le
    refine le_of_tendsto (hcont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hf_lim))
      (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    exact ((lp_rpow_summable hp₀ (F n - F k)).sum_le_tsum s fun i _ ↦
      Real.rpow_nonneg (norm_nonneg _) p).trans (hN n hn k hk).le
  exact htsum_le.trans_lt (half_lt_self hε)

/-- The sequence space `ℓ^p(I, 𝕜)` (`0 < p ≤ 1`) packaged as a `PBanachSpace 𝕜 p`. -/
@[expose] noncomputable def lpPBanachSpace (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) : PBanachSpace.{u, max u v} 𝕜 p where
  Carrier := lpSequenceSpace 𝕜 I p
  pNorm := lpPNorm 𝕜 I hp₀ hp₁
  hp_pos := hp₀
  hp_le := hp₁
  complete := completeSpace_lpSequenceSpace 𝕜 I hp₀ hp₁

@[simp] theorem lpPBanachSpace_pNorm_apply (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) (x : lpSequenceSpace 𝕜 I p) :
    (lpPBanachSpace 𝕜 I hp₀ hp₁).pNorm x = ∑' i : I, ‖x i‖ ^ p := rfl

/-- Canonical linear inclusion `ℓ^p(I, 𝕜) →ₗ[𝕜] ℓ^q(I, 𝕜)` for `0 < p ≤ q`. -/
@[expose] noncomputable def lpSequenceInclusion (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p q : ℝ}
    (_hp₀ : 0 < p) (hpq : p ≤ q) : lpSequenceSpace 𝕜 I p →ₗ[𝕜] lpSequenceSpace 𝕜 I q :=
  lp.linearMapOfLE 𝕜 (fun _ : I ↦ 𝕜) (ENNReal.ofReal_le_ofReal hpq)

@[simp] theorem coe_lpSequenceInclusion (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) (x : lpSequenceSpace 𝕜 I p) :
    (lpSequenceInclusion 𝕜 I hp₀ hpq x : I → 𝕜) = x := rfl

/-- Coordinatewise evaluation of `lpSequenceInclusion`. -/
theorem lpSequenceInclusion_apply (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) (x : lpSequenceSpace 𝕜 I p) (i : I) :
    lpSequenceInclusion 𝕜 I hp₀ hpq x i = x i := rfl

/-- Injectivity of the canonical linear inclusion `lpSequenceInclusion`. -/
theorem lpSequenceInclusion_injective (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) : Function.Injective (lpSequenceInclusion 𝕜 I hp₀ hpq) := by
  intro x y hxy
  ext i
  exact congr_fun (congrArg (fun z : lpSequenceSpace 𝕜 I q ↦ (z : I → 𝕜)) hxy) i

/-- `p`-norm comparison `lpPNorm q (ι x) ≤ (lpPNorm p x) ^ (q / p)` for `0 < p ≤ q ≤ 1`. -/
theorem lpSequenceInclusion_pNorm_le (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) (hq₁ : q ≤ 1) (x : lpSequenceSpace 𝕜 I p) :
    lpPNorm 𝕜 I (hp₀.trans_le hpq) hq₁ (lpSequenceInclusion 𝕜 I hp₀ hpq x) ≤
      (lpPNorm 𝕜 I hp₀ (hpq.trans hq₁) x) ^ (q / p) := by
  have hq₀ : 0 < q := hp₀.trans_le hpq
  have hx_sum := lp_rpow_summable hp₀ x
  rw [lpPNorm_apply, lpPNorm_apply]
  refine Real.tsum_le_of_sum_le
    (fun i ↦ Real.rpow_nonneg (norm_nonneg (x i)) q) fun s ↦ ?_
  have h1 : (∑ i ∈ s, ‖x i‖ ^ q) ^ (1 / q) ≤ (∑' i : I, ‖x i‖ ^ p) ^ (1 / p) :=
    (sum_rpow_rpow_inv_le_of_le s (fun i ↦ ‖x i‖) (fun i _ ↦ norm_nonneg (x i)) hp₀ hpq).trans
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
        (hx_sum.sum_le_tsum s fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
        (one_div_pos.mpr hp₀).le)
  have hsum_q_nn : 0 ≤ ∑ i ∈ s, ‖x i‖ ^ q :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) q
  have hsum_p_nn : 0 ≤ ∑' i : I, ‖x i‖ ^ p :=
    tsum_nonneg fun i ↦ Real.rpow_nonneg (norm_nonneg (x i)) p
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hsum_q_nn (1 / q)) h1 hq₀.le
  rwa [← Real.rpow_mul hsum_q_nn, one_div_mul_cancel hq₀.ne', Real.rpow_one,
    ← Real.rpow_mul hsum_p_nn, one_div_mul_eq_div] at h2

/-- Unit-ball `p`-norm contraction `lpPNorm q (ι x) ≤ lpPNorm p x` when `lpPNorm p x ≤ 1`. -/
theorem lpSequenceInclusion_pNorm_le_of_le_one (𝕜 : Type u) (I : Type v) [RCLike 𝕜]
    {p q : ℝ} (hp₀ : 0 < p) (hpq : p ≤ q) (hq₁ : q ≤ 1)
    {x : lpSequenceSpace 𝕜 I p} (hx : lpPNorm 𝕜 I hp₀ (hpq.trans hq₁) x ≤ 1) :
    lpPNorm 𝕜 I (hp₀.trans_le hpq) hq₁ (lpSequenceInclusion 𝕜 I hp₀ hpq x) ≤
      lpPNorm 𝕜 I hp₀ (hpq.trans hq₁) x :=
  (lpSequenceInclusion_pNorm_le 𝕜 I hp₀ hpq hq₁ x).trans
    (Real.rpow_le_self_of_le_one (pNorm_nonneg (lpPNorm 𝕜 I hp₀ (hpq.trans hq₁)) x) hx
      ((one_le_div hp₀).mpr hpq))

/-- Quasi-norm contraction `‖lpSequenceInclusion 𝕜 I hp₀ hpq x‖ ≤ ‖x‖` for `0 < p ≤ q ≤ 1`. -/
theorem lpSequenceInclusion_norm_le (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p ≤ q) (hq₁ : q ≤ 1) (x : lpSequenceSpace 𝕜 I p) :
    ‖lpSequenceInclusion 𝕜 I hp₀ hpq x‖ ≤ ‖x‖ := by
  have hq₀ : 0 < q := hp₀.trans_le hpq
  have hle := lpSequenceInclusion_pNorm_le 𝕜 I hp₀ hpq hq₁ x
  rw [lpPNorm_eq_norm_rpow 𝕜 I hq₀ hq₁, lpPNorm_eq_norm_rpow 𝕜 I hp₀ (hpq.trans hq₁)] at hle
  calc
    ‖lpSequenceInclusion 𝕜 I hp₀ hpq x‖
        = (‖lpSequenceInclusion 𝕜 I hp₀ hpq x‖ ^ q) ^ (1 / q) := by
          rw [← Real.rpow_mul (lp.norm_nonneg' _), mul_one_div_cancel hq₀.ne', Real.rpow_one]
    _ ≤ ((‖x‖ ^ p) ^ (q / p)) ^ (1 / q) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' _) q)
            hle (one_div_pos.mpr hq₀).le
    _ = ‖x‖ := by
          rw [← Real.rpow_mul (lp.norm_nonneg' _), ← Real.rpow_mul (lp.norm_nonneg' _),
            show p * (q / p) * (1 / q) = 1 by field_simp [hp₀.ne', hq₀.ne'], Real.rpow_one]

private lemma sum_add_tsum_ite_compl {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ)
    (hf : Summable f) :
    (∑ i ∈ s, f i) + ∑' i : I, (if i ∉ s then f i else 0) = ∑' i : I, f i := by
  have hf_in : Summable (fun i : I ↦ if i ∈ s then f i else 0) :=
    summable_of_ne_finset_zero (s := s) fun i hi ↦ ite_eq_right hi
  have hf_out : Summable (fun i : I ↦ if i ∉ s then f i else 0) := by
    rw [show (fun i : I ↦ if i ∉ s then f i else 0) =
      f - fun i : I ↦ if i ∈ s then f i else 0 by ext i; by_cases hi : i ∈ s <;> simp [hi]]
    exact hf.sub hf_in
  have htsum_in : (∑' i : I, (if i ∈ s then f i else 0)) = ∑ i ∈ s, f i :=
    (@tsum_eq_sum ℝ I _ _ (fun i : I ↦ if i ∈ s then f i else 0)
      (SummationFilter.unconditional I) _ s fun i hi ↦ ite_eq_right hi).trans
      (Finset.sum_congr rfl fun i hi ↦ by simp [hi])
  rw [← htsum_in, ← hf_in.tsum_add hf_out]
  exact tsum_congr fun i ↦ by by_cases hi : i ∈ s <;> simp [hi]

/-- Strict quasi-norm contraction `‖lpSequenceInclusion 𝕜 I hp₀ hpq.le x‖ < ‖x‖` for
`0 < p < q ≤ 1` whenever `x` is supported on at least two distinct coordinates. -/
theorem lpSequenceInclusion_norm_lt (𝕜 : Type u) (I : Type v) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p < q) (_hq₁ : q ≤ 1) (x : lpSequenceSpace 𝕜 I p)
    (hx : ∃ i j : I, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0) :
    ‖lpSequenceInclusion 𝕜 I hp₀ hpq.le x‖ < ‖x‖ := by
  classical
  rcases hx with ⟨i, j, hij, hxi, hxj⟩
  have hq₀ : 0 < q := hp₀.trans hpq
  let r : ℝ := p / q
  have hr₀ : 0 < r := div_pos hp₀ hq₀
  have hr₁ : r < 1 := (div_lt_one hq₀).mpr hpq
  let s : Finset I := {i, j}
  have hx_p := lp_rpow_summable hp₀ x
  have hx_q := lp_rpow_summable hq₀ (lpSequenceInclusion 𝕜 I hp₀ hpq.le x)
  -- Step 1: Strict `(p / q)`-subadditivity on the two-point support `s = {i, j}`.
  have hs_lt : (∑ k ∈ s, ‖x k‖ ^ q) ^ r < ∑ k ∈ s, ‖x k‖ ^ p := by
    rw [Finset.sum_pair hij, Finset.sum_pair hij]
    have hlt := rpow_add_lt_add_rpow_of_pos_lt_one
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hxi) q)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hxj) q) hr₀ hr₁
    rwa [← Real.rpow_mul (norm_nonneg (x i)), ← Real.rpow_mul (norm_nonneg (x j)),
      show q * r = p by dsimp [r]; exact mul_div_cancel₀ p hq₀.ne'] at hlt
  -- Step 2: Non-strict `(p / q)`-subadditivity on the complement `I \ s`.
  let tail_q : I → ℝ := fun k ↦ if k ∉ s then ‖x k‖ ^ q else 0
  let tail_p : I → ℝ := fun k ↦ if k ∉ s then ‖x k‖ ^ p else 0
  have htail_q_nn : ∀ k : I, 0 ≤ tail_q k := fun k ↦ by dsimp [tail_q]; split_ifs <;> positivity
  have htail_p_nn : ∀ k : I, 0 ≤ tail_p k := fun k ↦ by dsimp [tail_p]; split_ifs <;> positivity
  have htail_p_sum : Summable tail_p := by
    rw [show tail_p = (fun k : I ↦ ‖x k‖ ^ p) - fun k : I ↦ if k ∈ s then ‖x k‖ ^ p else 0 by
      ext k; dsimp [tail_p]; by_cases hk : k ∈ s <;> simp [hk]]
    exact hx_p.sub (summable_of_ne_finset_zero (s := s) fun k hk ↦ ite_eq_right hk)
  have htail_le : (∑' k : I, tail_q k) ^ r ≤ ∑' k : I, tail_p k := by
    have h1 : ∑' k : I, tail_q k ≤ (∑' k : I, tail_p k) ^ (q / p) := by
      refine Real.tsum_le_of_sum_le htail_q_nn fun u ↦ ?_
      have hrew_q : ∑ k ∈ u, tail_q k = ∑ k ∈ u.filter (· ∉ s), ‖x k‖ ^ q :=
        (Finset.sum_filter _ _).symm
      have hrew_p : ∑ k ∈ u, tail_p k = ∑ k ∈ u.filter (· ∉ s), ‖x k‖ ^ p :=
        (Finset.sum_filter _ _).symm
      rw [hrew_q]
      have hfin := sum_rpow_rpow_inv_le_of_le (u.filter (· ∉ s)) (fun k ↦ ‖x k‖)
        (fun k _ ↦ norm_nonneg (x k)) hp₀ hpq.le
      rw [← hrew_p] at hfin
      have h2 := hfin.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ htail_p_nn k)
        (htail_p_sum.sum_le_tsum u fun k _ ↦ htail_p_nn k) (one_div_pos.mpr hp₀).le)
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) q) _)
        h2 hq₀.le
      rwa [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) q),
        one_div_mul_cancel hq₀.ne', Real.rpow_one,
        ← Real.rpow_mul (tsum_nonneg htail_p_nn), one_div_mul_eq_div] at hpow
    have hpow := Real.rpow_le_rpow (tsum_nonneg htail_q_nn) h1 hr₀.le
    rwa [← Real.rpow_mul (tsum_nonneg htail_p_nn),
      show (q / p) * r = 1 by dsimp [r]; field_simp [hp₀.ne', hq₀.ne'],
      Real.rpow_one] at hpow
  -- Step 3: Recombine `s` and `I \ s`, then raise to `1 / p` to obtain `‖ι x‖ < ‖x‖`.
  have htotal_lt : (∑' k : I, ‖x k‖ ^ q) ^ r < ∑' k : I, ‖x k‖ ^ p := by
    rw [← sum_add_tsum_ite_compl s (fun k ↦ ‖x k‖ ^ q) hx_q,
      ← sum_add_tsum_ite_compl s (fun k ↦ ‖x k‖ ^ p) hx_p]
    exact (rpow_add_le_add_rpow_of_pos_le_one
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg (x k)) q)
      (tsum_nonneg htail_q_nn) hr₀ hr₁.le).trans_lt (add_lt_add_of_lt_of_le hs_lt htail_le)
  have hpow_final := Real.rpow_lt_rpow
    (Real.rpow_nonneg (tsum_nonneg fun k ↦ Real.rpow_nonneg (norm_nonneg (x k)) q) r)
    htotal_lt (one_div_pos.mpr hp₀)
  have hnorm_lhs : ‖lpSequenceInclusion 𝕜 I hp₀ hpq.le x‖ =
      ((∑' k : I, ‖x k‖ ^ q) ^ r) ^ (1 / p) := by
    have hn : ‖lpSequenceInclusion 𝕜 I hp₀ hpq.le x‖ = (∑' k : I, ‖x k‖ ^ q) ^ (1 / q) := by
      simpa only [coe_lpSequenceInclusion, ENNReal.toReal_ofReal hq₀.le] using
        lp.norm_eq_tsum_rpow (ofReal_toReal_pos hq₀) (lpSequenceInclusion 𝕜 I hp₀ hpq.le x)
    rw [hn, ← Real.rpow_mul (tsum_nonneg fun k ↦ Real.rpow_nonneg (norm_nonneg (x k)) q),
      show r * (1 / p) = 1 / q by dsimp [r]; field_simp [hp₀.ne', hq₀.ne']]
  have hnorm_rhs : ‖x‖ = (∑' k : I, ‖x k‖ ^ p) ^ (1 / p) := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using lp.norm_eq_tsum_rpow (ofReal_toReal_pos hp₀) x
  rwa [← hnorm_lhs, ← hnorm_rhs] at hpow_final

/-- Strict inclusion `ℓ^p(ℕ, 𝕜) ⊊ ℓ^q(ℕ, 𝕜)` for `0 < p < q`, witnessed by the sequence
`n ↦ ((n : ℝ) + 1) ^ (-(1 / p))`. -/
theorem exists_mem_lpSequenceSpace_not_mem_range (𝕜 : Type u) [RCLike 𝕜] {p q : ℝ}
    (hp₀ : 0 < p) (hpq : p < q) :
    ∃ y : lpSequenceSpace 𝕜 ℕ q, ∀ x : lpSequenceSpace 𝕜 ℕ p,
      (lpSequenceInclusion 𝕜 ℕ hp₀ hpq.le x : ℕ → 𝕜) ≠ y := by
  have hq₀ : 0 < q := hp₀.trans hpq
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (-(1 / p))
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hsum_q : Summable (fun n : ℕ ↦ ‖(a n : 𝕜)‖ ^ q) := by
    have hpseries := Real.summable_one_div_nat_rpow.mpr ((one_lt_div hp₀).mpr hpq)
    rw [← summable_nat_add_iff 1] at hpseries
    refine hpseries.congr fun n ↦ ?_
    rw [RCLike.norm_ofReal, abs_of_pos (ha_pos n)]
    dsimp [a]
    rw [← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one,
      show -(1 / p) * q = -(q / p) by ring, Real.rpow_neg (by positivity), one_div]
  refine ⟨⟨fun n ↦ (a n : 𝕜),
    memℓp_gen (by simpa [ENNReal.toReal_ofReal hq₀.le] using hsum_q)⟩, fun x hx ↦ ?_⟩
  have hx_sum := lp_rpow_summable hp₀ x
  have hharm_shift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
    hx_sum.congr fun n ↦ by
      have hxn : x n = (a n : 𝕜) := congr_fun hx n
      rw [hxn, RCLike.norm_ofReal, abs_of_pos (ha_pos n)]
      dsimp [a]
      rw [← Real.rpow_mul (by positivity),
        show -(1 / p) * p = (-1 : ℝ) by field_simp [hp₀.ne'], Real.rpow_neg_one, one_div]
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hharm_shift))

/-- Combined monotonicity and strict contraction theorem for the inclusion
`ℓ^p(I, 𝕜) →ₗ[𝕜] ℓ^q(I, 𝕜)` when `0 < p < q ≤ 1`. -/
theorem lpSequence_inclusion_monotone_lt (𝕜 : Type u) (I : Type v) [RCLike 𝕜]
    {p q : ℝ} (hp₀ : 0 < p) (hpq : p < q) (hq₁ : q ≤ 1) :
    (∀ x : lpSequenceSpace 𝕜 I p, ‖lpSequenceInclusion 𝕜 I hp₀ hpq.le x‖ ≤ ‖x‖) ∧
    (∀ x : lpSequenceSpace 𝕜 I p, (∃ i j : I, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0) →
      ‖lpSequenceInclusion 𝕜 I hp₀ hpq.le x‖ < ‖x‖) ∧
    (∀ x : lpSequenceSpace 𝕜 I p,
      lpPNorm 𝕜 I (hp₀.trans hpq) hq₁ (lpSequenceInclusion 𝕜 I hp₀ hpq.le x) ≤
        (lpPNorm 𝕜 I hp₀ (hpq.le.trans hq₁) x) ^ (q / p)) ∧
    (∀ x : lpSequenceSpace 𝕜 I p, lpPNorm 𝕜 I hp₀ (hpq.le.trans hq₁) x ≤ 1 →
      lpPNorm 𝕜 I (hp₀.trans hpq) hq₁ (lpSequenceInclusion 𝕜 I hp₀ hpq.le x) ≤
        lpPNorm 𝕜 I hp₀ (hpq.le.trans hq₁) x) ∧
    (∃ y : lpSequenceSpace 𝕜 ℕ q, ∀ x : lpSequenceSpace 𝕜 ℕ p,
      (lpSequenceInclusion 𝕜 ℕ hp₀ hpq.le x : ℕ → 𝕜) ≠ y) :=
  ⟨lpSequenceInclusion_norm_le 𝕜 I hp₀ hpq.le hq₁,
   lpSequenceInclusion_norm_lt 𝕜 I hp₀ hpq hq₁,
   lpSequenceInclusion_pNorm_le 𝕜 I hp₀ hpq.le hq₁,
   fun _ ↦ lpSequenceInclusion_pNorm_le_of_le_one 𝕜 I hp₀ hpq.le hq₁,
   exists_mem_lpSequenceSpace_not_mem_range 𝕜 hp₀ hpq⟩

/-- For `0 < p < 1`, the convex hull of every open `p`-norm ball around `0` in `ℓ^p(ℕ, ℝ)` is
`p`-norm unbounded. -/
theorem lpSequenceSpace_convexHull_ball_unbounded {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ y ∈ convexHull ℝ {x : lpSequenceSpace ℝ ℕ p | lpPNorm ℝ ℕ hp₀ hp₁.le x < r},
      M < lpPNorm ℝ ℕ hp₀ hp₁.le y := by
  let c : ℝ := (r / 2) ^ (1 / p)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (half_pos hr) _
  have hc_pow : c ^ p = r / 2 := by
    dsimp [c]; rw [← Real.rpow_mul (half_pos hr).le, one_div_mul_cancel hp₀.ne', Real.rpow_one]
  let x : ℕ → lpSequenceSpace ℝ ℕ p := fun n ↦ lp.single (ENNReal.ofReal p) n c
  have hx_mem : ∀ n : ℕ, x n ∈ {z : lpSequenceSpace ℝ ℕ p | lpPNorm ℝ ℕ hp₀ hp₁.le z < r} :=
    fun n ↦ by
      change lpPNorm ℝ ℕ hp₀ hp₁.le (lp.single (ENNReal.ofReal p) n c) < r
      rw [lpPNorm_single, Real.norm_of_nonneg hc_pos.le, hc_pow]
      exact half_lt_self hr
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 - p) * (r / 2)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hp₁)).comp tendsto_natCast_atTop_atTop).atTop_mul_const
      (half_pos hr)
  obtain ⟨N, hN_gt, hN_ge1⟩ := ((tendsto_atTop.mp htend (M + 1)).and (eventually_ge_atTop 1)).exists
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  let y : lpSequenceSpace ℝ ℕ p := ∑ n ∈ Finset.range N, ((1 : ℝ) / N) • x n
  have hy_val : lpPNorm ℝ ℕ hp₀ hp₁.le y = (N : ℝ) ^ (1 - p) * (r / 2) := by
    have hy_eq : y = ∑ n ∈ Finset.range N, lp.single (ENNReal.ofReal p) n ((1 / (N : ℝ)) * c) :=
      Finset.sum_congr rfl fun n _ ↦ by dsimp [x]; rw [← lp.single_smul, smul_eq_mul]
    rw [hy_eq, lpPNorm_eq_norm_rpow]
    have hnorm_sum := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) (p := ENNReal.ofReal p)
      (ofReal_toReal_pos hp₀) (fun _ ↦ (1 / (N : ℝ)) * c) (Finset.range N)
    simp only [ENNReal.toReal_ofReal hp₀.le] at hnorm_sum
    rw [hnorm_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hc_pos.le),
      Real.mul_rpow (by positivity) hc_pos.le, hc_pow, one_div,
      Real.inv_rpow hN_pos.le, Real.rpow_sub hN_pos, Real.rpow_one, div_eq_mul_inv]
    ring
  refine ⟨y, mem_convexHull_iff.mpr fun t hBt ht_conv ↦ ?_, hy_val ▸ (lt_add_one M).trans_le hN_gt⟩
  refine ht_conv.sum_mem (fun _ _ ↦ by positivity) ?_ fun n _ ↦ hBt (hx_mem n)
  simp [Finset.sum_const, Finset.card_range, hN_pos.ne']

/-- Failure of local convexity for `ℓ^p(ℕ, ℝ)` when `0 < p < 1`. -/
theorem not_locallyConvexSpace_lpSequenceSpace {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ¬ @LocallyConvexSpace ℝ (lpSequenceSpace ℝ ℕ p) _ _ _ _
      (lpPNorm ℝ ℕ hp₀ hp₁.le).toUniformSpace.toTopologicalSpace := by
  let instMetric : MetricSpace (lpSequenceSpace ℝ ℕ p) := (lpPNorm ℝ ℕ hp₀ hp₁.le).toMetricSpace
  intro hLC
  rw [locallyConvexSpace_iff_exists_convex_subset] at hLC
  obtain ⟨S, hS_nhds, hS_conv, hSU⟩ := hLC 0 _ (Metric.ball_mem_nhds 0 zero_lt_one)
  obtain ⟨r, hr_pos, hrS⟩ := Metric.mem_nhds_iff.mp hS_nhds
  have hB_sub : {x : lpSequenceSpace ℝ ℕ p | lpPNorm ℝ ℕ hp₀ hp₁.le x < r} ⊆ S :=
    fun x hx ↦ hrS (by rw [Metric.mem_ball, PNorm.dist_eq, sub_zero]; exact hx)
  obtain ⟨y, hy_hull, hy_gt⟩ := lpSequenceSpace_convexHull_ball_unbounded hp₀ hp₁ hr_pos 1
  have hy_U : y ∈ Metric.ball (0 : lpSequenceSpace ℝ ℕ p) 1 :=
    hSU (convexHull_min hB_sub hS_conv hy_hull)
  rw [Metric.mem_ball, PNorm.dist_eq, sub_zero] at hy_U
  linarith

/-- Non-vacuity witness: `ℓ^{1/2}(ℕ, ℝ)` is a concrete `p`-Banach space over `ℝ`
with `p = 1 / 2`. -/
@[expose]
noncomputable def pBanachSpaceWitness : PBanachSpace ℝ (1 / 2 : ℝ) :=
  lpPBanachSpace ℝ ℕ (by norm_num) (by norm_num)

/-- Nontriviality of the witness `pBanachSpaceWitness = ℓ^{1/2}(ℕ, ℝ)`. -/
theorem pBanachSpaceWitness_nontrivial : Nontrivial pBanachSpaceWitness := by
  refine ⟨⟨lp.single (E := fun _ : ℕ ↦ ℝ) (ENNReal.ofReal (1 / 2)) 0 (1 : ℝ),
    (0 : lpSequenceSpace ℝ ℕ (1 / 2)), fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun z : lpSequenceSpace ℝ ℕ (1 / 2) ↦ z 0) h
  simp at h0

/-- The witness `ℓ^{1/2}(ℕ, ℝ)` is not locally convex. -/
theorem not_locallyConvexSpace_pBanachSpaceWitness :
    ¬ @LocallyConvexSpace ℝ pBanachSpaceWitness _ _ _ _
      pBanachSpaceWitness.pNorm.toUniformSpace.toTopologicalSpace :=
  not_locallyConvexSpace_lpSequenceSpace (p := 1 / 2) (by norm_num) (by norm_num)

end LPSequenceSpaces

end PaperLib.Condensed.LiquidNuclear
