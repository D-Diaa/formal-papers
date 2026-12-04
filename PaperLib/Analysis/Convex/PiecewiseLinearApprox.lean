/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Topology.Separation.InvFunOn

/-!
# Piecewise Linear Interpolation of Univariate Convex and Concave Functions

Basic structural theory and $L^1$ estimates for univariate piecewise linear interpolation of convex
and concave functions on compact intervals $[a, b] \subset \mathbb{R}$, proved unconditionally under
standard Lean axioms.

## Source correspondence

1. `chordInterp`, `IsDLinearInterp` (`def:cvx-pla-dlinear`, `prop:cvx-pla-dlinear-props`): affine
   chords and $D$-piece linear interpolants linked to `IntervalSubdivision.piecewiseLinear`, with
   inheritance of continuity, convexity, concavity, monotonicity, nonnegativity, affine/reflection
   symmetry, gluing, and inversion.
2. `intervalIntegral_abs_sub_*`, `setIntegral_Icc_eq_intervalIntegral`,
   `setIntegral_Ioo_eq_intervalIntegral` (`prop:cvx-pla-one-chord`): one-chord $L^1$ triangle,
   $1/8$-slope, and $1/8$-inverse-slope bounds on `[a, b]` and `[0, 1]`, including one-sided
   infinite endpoint derivatives.
3. `concaveOn_sq_sub_zero_comp_sqrt`, `monotoneOn_sq_sub_zero_comp_sqrt`,
   `concaveOn_sq_one_add_sqrt_rpow_inv_sub_one`, `monotoneOn_sq_one_add_sqrt_rpow_inv_sub_one`
   (`lem:cvx-pla-sqrt-sq`): concavity and monotonicity of $u \mapsto (F(\sqrt{u}) - F(0))^2$.
4. `setIntegral_Icc_abs_sub_eq_inv_of_strictMonoOn`,
   `setIntegral_Icc_abs_sub_eq_inv_of_strictAntiOn`,
   `setIntegral_Icc_inv_eq_sub_mul_of_strictAntiOn`, `setIntegral_Icc_inv_le_of_strictAntiOn`
   (`prop:cvx-pla-inv-isometry`): inverse-function $L^1$-isometry, layer-cake identity, and
   sub-density inequality.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Convex

/-! ### 1. Chord Interpolation and $D$-Piece Linear Interpolants -/

section ChordInterp

/-- The affine chord interpolating `f : ℝ → ℝ` at endpoints `a` and `b`. -/
def chordInterp (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  f a + ((f b - f a) / (b - a)) * (x - a)

/-- Definitional unfolding of `Convex.chordInterp`. -/
theorem chordInterp_def (f : ℝ → ℝ) (a b x : ℝ) :
    chordInterp f a b x = f a + ((f b - f a) / (b - a)) * (x - a) := rfl

/-- `chordInterp f a b` evaluates to `f a` at the left endpoint `a`. -/
@[simp, grind =]
theorem chordInterp_left (f : ℝ → ℝ) (a b : ℝ) : chordInterp f a b a = f a := by
  simp [chordInterp]

/-- `chordInterp f a b` evaluates to `f b` at the right endpoint `b`. -/
@[simp, grind =]
theorem chordInterp_right (f : ℝ → ℝ) (a b : ℝ) : chordInterp f a b b = f b := by
  rcases eq_or_ne a b with rfl | hab; · simp [chordInterp]
  simp only [chordInterp]; field_simp [sub_ne_zero.mpr hab.symm]; ring

/-- Expresses `chordInterp` in terms of `AffineMap.lineMap`. -/
theorem chordInterp_eq_lineMap (f : ℝ → ℝ) (a b x : ℝ) :
    chordInterp f a b x = AffineMap.lineMap (f a) (f b) ((x - a) / (b - a)) := by
  simp only [chordInterp, AffineMap.lineMap_apply_module', smul_eq_mul]; ring

/-- Symmetry of `chordInterp` in its two endpoints `a` and `b`. -/
theorem chordInterp_comm (f : ℝ → ℝ) (a b x : ℝ) :
    chordInterp f a b x = chordInterp f b a x := by
  rcases eq_or_ne a b with rfl | hab; · rfl
  simp only [chordInterp]; field_simp [sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hab]; ring

/-- Expresses `chordInterp` in terms of `slope`. -/
theorem chordInterp_eq_slope (f : ℝ → ℝ) (a b x : ℝ) :
    chordInterp f a b x = f a + slope f a b * (x - a) := by
  simp only [chordInterp, slope_def_field]

/-- The affine chord of a convex function on `[a, b]` lies above the function on `[a, b]`. -/
theorem le_chordInterp_of_convexOn {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hx : x ∈ Icc a b) : f x ≤ chordInterp f a b x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hab; · simp [le_antisymm hx.2 hx.1]
  have hp : 0 < b - a := sub_pos.mpr hab
  have hle := hf.2 ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
    (div_nonneg (sub_nonneg.mpr hx.2) hp.le) (div_nonneg (sub_nonneg.mpr hx.1) hp.le)
    (by field_simp [hp.ne']; ring)
  simp only [smul_eq_mul, show (b - x) / (b - a) * a + (x - a) / (b - a) * b = x by
    field_simp [hp.ne']; ring] at hle
  exact hle.trans_eq (by simp only [chordInterp]; field_simp [hp.ne']; ring)

/-- The affine chord of a concave function on `[a, b]` lies below the function on `[a, b]`. -/
theorem chordInterp_le_of_concaveOn {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hx : x ∈ Icc a b) : chordInterp f a b x ≤ f x := by
  have h := le_chordInterp_of_convexOn hf.neg hx; simp only [Pi.neg_apply, chordInterp] at h ⊢
  rw [show (-f b - -f a) / (b - a) = -((f b - f a) / (b - a)) by ring] at h; linarith

/-- Continuity of the affine chord map `chordInterp f a b`. -/
theorem continuous_chordInterp (f : ℝ → ℝ) (a b : ℝ) : Continuous (chordInterp f a b) := by
  unfold chordInterp; fun_prop

/-- If `a ≤ b` and `f a ≤ f b`, then `chordInterp f a b` is monotone on `[a, b]`. -/
theorem monotoneOn_chordInterp {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hfab : f a ≤ f b) :
    MonotoneOn (chordInterp f a b) (Icc a b) := fun _ _ _ _ hxy ↦ by
  simp only [chordInterp]; nlinarith [div_nonneg (sub_nonneg.mpr hfab) (sub_nonneg.mpr hab)]

/-- If `a ≤ b` and `f b ≤ f a`, then `chordInterp f a b` is antitone on `[a, b]`. -/
theorem antitoneOn_chordInterp {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hfab : f b ≤ f a) :
    AntitoneOn (chordInterp f a b) (Icc a b) := fun _ _ _ _ hxy ↦ by
  simp only [chordInterp]
  nlinarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfab) (sub_nonneg.mpr hab)]

/-- If `a < b` and `f a < f b`, then `chordInterp f a b` is strictly monotone on `[a, b]`. -/
theorem strictMonoOn_chordInterp {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfab : f a < f b) :
    StrictMonoOn (chordInterp f a b) (Icc a b) := fun _ _ _ _ hxy ↦ by
  simp only [chordInterp]; nlinarith [div_pos (sub_pos.mpr hfab) (sub_pos.mpr hab)]

/-- If `a < b` and `f b < f a`, then `chordInterp f a b` is strictly antitone on `[a, b]`. -/
theorem strictAntiOn_chordInterp {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfab : f b < f a) :
    StrictAntiOn (chordInterp f a b) (Icc a b) := fun _ _ _ _ hxy ↦ by
  simp only [chordInterp]; nlinarith [div_neg_of_neg_of_pos (sub_neg.mpr hfab) (sub_pos.mpr hab)]

/-- Vertical shift/reflection identity for `chordInterp`. -/
theorem chordInterp_const_sub (f : ℝ → ℝ) (m a b x : ℝ) :
    chordInterp (fun t ↦ m - f t) a b x = m - chordInterp f a b x := by
  simp only [chordInterp]; ring

/-- Horizontal reflection identity for `chordInterp`. -/
theorem chordInterp_comp_reflect (f : ℝ → ℝ) (c a b x : ℝ) :
    chordInterp (fun t ↦ f (c - t)) a b x = chordInterp f (c - b) (c - a) (c - x) := by
  rw [chordInterp_comm f (c - b) (c - a) (c - x)]; simp only [chordInterp]
  rw [show (c - b) - (c - a) = -(b - a) by ring, show (c - x) - (c - a) = -(x - a) by ring,
    div_neg, neg_mul, mul_neg, neg_neg]

/-- Affine precomposition and postcomposition identity for `chordInterp`. -/
theorem chordInterp_affine (f : ℝ → ℝ) {α β p q a b x : ℝ} (hp : p ≠ 0) :
    chordInterp (fun t ↦ α * f (p * t + q) + β) a b x =
      α * chordInterp f (p * a + q) (p * b + q) (p * x + q) + β := by
  simp only [chordInterp, show (p * b + q) - (p * a + q) = p * (b - a) by ring,
    show (p * x + q) - (p * a + q) = p * (x - a) by ring]; field_simp [hp]; ring

/-- Adding a linear function commutes with `chordInterp`. -/
theorem chordInterp_add_linear (f : ℝ → ℝ) (c d : ℝ) {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    chordInterp (fun t ↦ f t + c * t + d) a b x = chordInterp f a b x + c * x + d := by
  simp only [chordInterp]; field_simp [sub_ne_zero.mpr hab.symm]; ring

private lemma chordInterp_affineComb (f : ℝ → ℝ) (u v x y α β : ℝ) (hsum : α + β = 1) :
    chordInterp f u v (α * x + β * y) = α * chordInterp f u v x + β * chordInterp f u v y := by
  simp only [chordInterp]; linear_combination (f u - (f v - f u) / (v - u) * u) * hsum.symm

end ChordInterp

section DLinearInterp

/-- A function `g : ℝ → ℝ` is a `D`-piece linear interpolation of `f : ℝ → ℝ` on `[a, b]` if
`1 ≤ D` and there exists a strict interval subdivision `x : Fin (D + 1) → ℝ` of `[a, b]` such that
`g` agrees with `f` at every node `x i` and coincides with `chordInterp f (x i.castSucc) (x i.succ)`
on every closed cell `[x i.castSucc, x i.succ]`. -/
def IsDLinearInterp (D : ℕ) (f g : ℝ → ℝ) (a b : ℝ) : Prop :=
  1 ≤ D ∧ ∃ x : Fin (D + 1) → ℝ, Order.IsStrictIntervalSubdivision x a b ∧
    (∀ i : Fin (D + 1), g (x i) = f (x i)) ∧
    ∀ i : Fin D, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      g t = chordInterp f (x i.castSucc) (x i.succ) t

/-- Characterization of `Convex.IsDLinearInterp`. -/
theorem isDLinearInterp_iff {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ} :
    IsDLinearInterp D f g a b ↔
      1 ≤ D ∧ ∃ x : Fin (D + 1) → ℝ, Order.IsStrictIntervalSubdivision x a b ∧
        (∀ i : Fin (D + 1), g (x i) = f (x i)) ∧
        ∀ i : Fin D, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
          g t = chordInterp f (x i.castSucc) (x i.succ) t := Iff.rfl

/-- Every `D`-piece linear interpolation has `1 ≤ D`. -/
theorem IsDLinearInterp.one_le {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) : 1 ≤ D := h.1

/-- Existence of a `D`-piece linear interpolation on `[a, b]` implies `a < b`. -/
theorem IsDLinearInterp.lt {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) : a < b :=
  h.2.choose_spec.1.lt_of_pos (Nat.pos_of_ne_zero (by have := h.1; omega))

/-- A `D`-piece linear interpolation agrees with `f` at the left endpoint `a`. -/
theorem IsDLinearInterp.apply_left {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) : g a = f a := by
  obtain ⟨_, _, hx, hn, _⟩ := h; simpa [hx.isIntervalSubdivision.apply_zero] using hn 0

/-- A `D`-piece linear interpolation agrees with `f` at the right endpoint `b`. -/
theorem IsDLinearInterp.apply_right {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) : g b = f b := by
  obtain ⟨_, _, hx, hn, _⟩ := h; simpa [hx.isIntervalSubdivision.apply_last] using hn (Fin.last D)

/-- Congruence on `[a, b]` for `IsDLinearInterp`. -/
theorem IsDLinearInterp.congr {D : ℕ} {f g₁ g₂ : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g₁ a b) (heq : EqOn g₁ g₂ (Icc a b)) : IsDLinearInterp D f g₂ a b := by
  obtain ⟨hD, x, hx, hn, hc⟩ := h; have hm := hx.isIntervalSubdivision.mem_Icc
  exact ⟨hD, x, hx, fun i ↦ by rw [← heq (hm i), hn i], fun i t ht ↦ by
    rw [← heq ⟨(hm i.castSucc).1.trans ht.1, ht.2.trans (hm i.succ).2⟩, hc i t ht]⟩

/-- `IntervalSubdivision.piecewiseLinear` on a strict subdivision gives an `IsDLinearInterp`. -/
theorem isDLinearInterp_piecewiseLinear {a b : ℝ} (P : IntervalSubdivision a b)
    (hstrict : StrictMono P.pts) (f : ℝ → ℝ) : IsDLinearInterp P.n f (P.piecewiseLinear f) a b :=
  ⟨P.hn, P.pts, P.isStrictIntervalSubdivision hstrict, P.piecewiseLinear_pts f,
    fun i t ht ↦ by rw [P.piecewiseLinear_eq_lineMap f i ht, chordInterp_eq_lineMap]⟩

/-- Any `IsDLinearInterp D f g a b` agrees on `[a, b]` with `P.piecewiseLinear f`. -/
theorem IsDLinearInterp.exists_eqOn_piecewiseLinear {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) :
    ∃ P : IntervalSubdivision a b, P.n = D ∧ StrictMono P.pts ∧
      EqOn g (P.piecewiseLinear f) (Icc a b) := by
  obtain ⟨hD, x, hx, _, hc⟩ := h
  let P := IntervalSubdivision.ofIsIntervalSubdivision hD hx.isIntervalSubdivision
  refine ⟨P, rfl, hx.strictMono, fun t ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := P.exists_mem_Icc ht
  rw [P.piecewiseLinear_eq_lineMap f i hi, ← chordInterp_eq_lineMap]; exact hc i t hi

/-- Every `D`-piece linear interpolation is continuous on `[a, b]`. -/
theorem IsDLinearInterp.continuousOn {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) : ContinuousOn g (Icc a b) := by
  obtain ⟨P, _, _, heq⟩ := h.exists_eqOn_piecewiseLinear
  exact (P.continuousOn_piecewiseLinear f).congr heq

/-- Vertical shift/reflection closure of `IsDLinearInterp`. -/
theorem IsDLinearInterp.const_sub {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (m : ℝ)
    (h : IsDLinearInterp D f g a b) :
    IsDLinearInterp D (fun t ↦ m - f t) (fun t ↦ m - g t) a b := by
  obtain ⟨hD, x, hx, hn, hc⟩ := h
  exact ⟨hD, x, hx, fun i ↦ by dsimp only; rw [hn i],
    fun i t ht ↦ by dsimp only; rw [hc i t ht, chordInterp_const_sub]⟩

private lemma IsDLinearInterp.neg {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) : IsDLinearInterp D (-f) (-g) a b := by
  simpa [Pi.neg_def] using h.const_sub 0

/-- Adding a linear function preserves `IsDLinearInterp`. -/
theorem IsDLinearInterp.add_linear {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (c d : ℝ)
    (h : IsDLinearInterp D f g a b) :
    IsDLinearInterp D (fun t ↦ f t + c * t + d) (fun t ↦ g t + c * t + d) a b := by
  obtain ⟨hD, x, hx, hn, hc⟩ := h
  exact ⟨hD, x, hx, fun i ↦ by dsimp only; rw [hn i], fun i t ht ↦ by
    dsimp only; rw [hc i t ht, chordInterp_add_linear f c d (hx.apply_castSucc_lt_succ i).ne]⟩

private lemma exists_cell {D : ℕ} {x : Fin (D + 1) → ℝ} {a b t : ℝ} (hD : 1 ≤ D)
    (hx : Order.IsStrictIntervalSubdivision x a b) (ht : t ∈ Icc a b) :
    ∃ i : Fin D, t ∈ Icc (x i.castSucc) (x i.succ) := by
  rwa [← hx.isIntervalSubdivision.iUnion_Icc_castSucc_succ hD, mem_iUnion] at ht

/-- For convex `f`, every `D`-piece linear interpolation satisfies `f ≤ g` on `[a, b]`. -/
theorem IsDLinearInterp.ge_of_convexOn {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hf : ConvexOn ℝ (Icc a b) f) : ∀ t ∈ Icc a b, f t ≤ g t := by
  obtain ⟨hD, x, hx, _, hc⟩ := h; intro t ht; obtain ⟨i, hi⟩ := exists_cell hD hx ht; rw [hc i t hi]
  exact le_chordInterp_of_convexOn (hf.subset (Icc_subset_Icc
    (hx.isIntervalSubdivision.mem_Icc i.castSucc).1 (hx.isIntervalSubdivision.mem_Icc i.succ).2)
    (convex_Icc _ _)) hi

/-- For concave `f`, every `D`-piece linear interpolation satisfies `g ≤ f` on `[a, b]`. -/
theorem IsDLinearInterp.le_of_concaveOn {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hf : ConcaveOn ℝ (Icc a b) f) : ∀ t ∈ Icc a b, g t ≤ f t :=
  fun t ht ↦ by simpa using h.neg.ge_of_convexOn hf.neg t ht

private lemma chordInterp_le_of_convexOn_outside {f : ℝ → ℝ} {a b u v z : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (hz : z ∈ Icc a b)
    (huv : u < v) (hside : v ≤ z ∨ z ≤ u) : chordInterp f u v z ≤ f z := by
  rcases hside with hvz | hzu
  · rcases eq_or_lt_of_le hvz with rfl | hlt; · simp
    have h := mul_le_mul_of_nonneg_right
      (hf.slope_mono hu ⟨hv, huv.ne'⟩ ⟨hz, (huv.trans hlt).ne'⟩ hvz)
      (sub_pos.mpr (huv.trans hlt)).le
    simp only [chordInterp, slope_def_field] at h ⊢
    rw [div_mul_cancel₀ _ (sub_pos.mpr (huv.trans hlt)).ne'] at h; linarith
  · rcases eq_or_lt_of_le hzu with rfl | hlt; · simp
    have h := mul_le_mul_of_nonpos_right
      (hf.slope_mono hu ⟨hz, hlt.ne⟩ ⟨hv, huv.ne'⟩ (hzu.trans huv.le)) (sub_neg.mpr hlt).le
    simp only [chordInterp, slope_def_field] at h ⊢
    rw [div_mul_cancel₀ _ (sub_neg.mpr hlt).ne] at h; linarith

private lemma chordInterp_le_chordInterp_on_Icc {f : ℝ → ℝ} {u₁ v₁ u₂ v₂ t : ℝ} (h2 : u₂ < v₂)
    (ht : t ∈ Icc u₂ v₂) (h1 : chordInterp f u₁ v₁ u₂ ≤ f u₂)
    (h3 : chordInterp f u₁ v₁ v₂ ≤ f v₂) : chordInterp f u₁ v₁ t ≤ chordInterp f u₂ v₂ t := by
  have hp : 0 < v₂ - u₂ := sub_pos.mpr h2
  have hs : (v₂ - t) / (v₂ - u₂) + (t - u₂) / (v₂ - u₂) = 1 := by field_simp [hp.ne']; ring
  have hc : (v₂ - t) / (v₂ - u₂) * u₂ + (t - u₂) / (v₂ - u₂) * v₂ = t := by
    field_simp [hp.ne']; ring
  conv_lhs => rw [← hc, chordInterp_affineComb f u₁ v₁ u₂ v₂ _ _ hs]
  conv_rhs => rw [← hc, chordInterp_affineComb f u₂ v₂ u₂ v₂ _ _ hs, chordInterp_left,
    chordInterp_right]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (div_nonneg (sub_nonneg.mpr ht.2) hp.le))
    (mul_le_mul_of_nonneg_left h3 (div_nonneg (sub_nonneg.mpr ht.1) hp.le))

/-- For convex `f`, every `D`-piece linear interpolation `g` is convex on `[a, b]`. -/
theorem IsDLinearInterp.convexOn {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hf : ConvexOn ℝ (Icc a b) f) : ConvexOn ℝ (Icc a b) g := by
  obtain ⟨hD, x, hx, _, hc⟩ := h
  have hm := hx.isIntervalSubdivision.mem_Icc; have hlt := hx.apply_castSucc_lt_succ
  have hle : ∀ i : Fin D, ∀ t ∈ Icc a b, chordInterp f (x i.castSucc) (x i.succ) t ≤ g t := by
    intro i t ht; obtain ⟨j, hj⟩ := exists_cell hD hx ht; rw [hc j t hj]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 := hx.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
      exact chordInterp_le_chordInterp_on_Icc (hlt j) hj
        (chordInterp_le_of_convexOn_outside hf (hm _) (hm _) (hm _) (hlt i) (Or.inl h1))
        (chordInterp_le_of_convexOn_outside hf (hm _) (hm _) (hm _) (hlt i)
          (Or.inl (h1.trans (hlt j).le)))
    · exact le_rfl
    · have h2 := hx.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hji)
      exact chordInterp_le_chordInterp_on_Icc (hlt j) hj
        (chordInterp_le_of_convexOn_outside hf (hm _) (hm _) (hm _) (hlt i)
          (Or.inr ((hlt j).le.trans h2)))
        (chordInterp_le_of_convexOn_outside hf (hm _) (hm _) (hm _) (hlt i) (Or.inr h2))
  refine ⟨convex_Icc a b, fun u hu v hv α β hα hβ hsum ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_cell hD hx ((convex_Icc a b) hu hv hα hβ hsum)
  rw [hc i _ hi]; simp only [smul_eq_mul] at hi ⊢; rw [chordInterp_affineComb f _ _ u v α β hsum]
  exact add_le_add (mul_le_mul_of_nonneg_left (hle i u hu) hα)
    (mul_le_mul_of_nonneg_left (hle i v hv) hβ)

/-- For concave `f`, every `D`-piece linear interpolation `g` is concave on `[a, b]`. -/
theorem IsDLinearInterp.concaveOn {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hf : ConcaveOn ℝ (Icc a b) f) : ConcaveOn ℝ (Icc a b) g := by
  simpa using (h.neg.convexOn hf.neg).neg

/-- For monotone `f`, every `D`-piece linear interpolation `g` is monotone on `[a, b]`. -/
theorem IsDLinearInterp.monotoneOn {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hf : MonotoneOn f (Icc a b)) : MonotoneOn g (Icc a b) := by
  obtain ⟨hD, x, hx, _, hc⟩ := h
  have hm := hx.isIntervalSubdivision.mem_Icc; have hlt := hx.apply_castSucc_lt_succ
  intro u hu v hv huv; obtain ⟨i, hi⟩ := exists_cell hD hx hu
  obtain ⟨j, hj⟩ := exists_cell hD hx hv; rw [hc i u hi, hc j v hj]
  have hmc := fun k ↦ monotoneOn_chordInterp (hlt k).le (hf (hm _) (hm _) (hlt k).le)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (by simpa using hmc i hi ⟨(hlt i).le, le_rfl⟩ hi.2 : _ ≤ f (x i.succ)).trans <|
      (hf (hm _) (hm _) (hx.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
      (by simpa using hmc j ⟨le_rfl, (hlt j).le⟩ hj hj.1)
  · exact hmc i hi hj huv
  · have hxj := hx.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hji)
    simp [le_antisymm (by linarith [hj.2, hxj]) hi.1, le_antisymm hj.2 (by linarith [hi.1, hxj]),
      le_antisymm hxj (by linarith [hi.1, hj.2])]

/-- For strictly monotone `f`, every `D`-piece linear interpolation `g` is strictly monotone on
`[a, b]`. -/
theorem IsDLinearInterp.strictMonoOn {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hf : StrictMonoOn f (Icc a b)) :
    StrictMonoOn g (Icc a b) := by
  obtain ⟨hD, x, hx, _, hc⟩ := h
  have hm := hx.isIntervalSubdivision.mem_Icc; have hlt := hx.apply_castSucc_lt_succ
  intro u hu v hv huv; obtain ⟨i, hi⟩ := exists_cell hD hx hu
  obtain ⟨j, hj⟩ := exists_cell hD hx hv; rw [hc i u hi, hc j v hj]
  have hmc := fun k ↦ strictMonoOn_chordInterp (hlt k) (hf (hm _) (hm _) (hlt k))
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h1 : chordInterp f (x i.castSucc) (x i.succ) u ≤ f (x i.succ) := by
      simpa using (hmc i).monotoneOn hi ⟨(hlt i).le, le_rfl⟩ hi.2
    have hle := hx.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have h2 := hf.monotoneOn (hm _) (hm _) hle
    have h3 : f (x j.castSucc) ≤ chordInterp f (x j.castSucc) (x j.succ) v := by
      simpa using (hmc j).monotoneOn ⟨le_rfl, (hlt j).le⟩ hj hj.1
    rcases eq_or_lt_of_le hi.2 with rfl | hlt_i
    · rcases eq_or_lt_of_le hle with hEq | hlt_m
      · exact (h1.trans h2).trans_lt (by simpa using hmc j ⟨le_rfl, (hlt j).le⟩ hj (hEq ▸ huv))
      · exact h1.trans_lt ((hf (hm _) (hm _) hlt_m).trans_le h3)
    · exact (by simpa using hmc i hi ⟨(hlt i).le, le_rfl⟩ hlt_i : _ < f (x i.succ)).trans_le
        (h2.trans h3)
  · exact hmc i hi hj huv
  · linarith [hx.strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hji), hi.1, hj.2]

/-- For antitone `f`, every `D`-piece linear interpolation `g` is antitone on `[a, b]`. -/
theorem IsDLinearInterp.antitoneOn {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hf : AntitoneOn f (Icc a b)) : AntitoneOn g (Icc a b) :=
  fun _ hu _ hv huv ↦ by simpa using h.neg.monotoneOn hf.neg hu hv huv

/-- For strictly antitone `f`, every `D`-piece linear interpolation `g` is strictly antitone on
`[a, b]`. -/
theorem IsDLinearInterp.strictAntiOn {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hf : StrictAntiOn f (Icc a b)) : StrictAntiOn g (Icc a b) :=
  fun _ hu _ hv huv ↦ by simpa using h.neg.strictMonoOn hf.neg hu hv huv

/-- Nonnegativity on `[a, b]` is preserved by `D`-piece linear interpolation. -/
theorem IsDLinearInterp.nonneg {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hf : ∀ t ∈ Icc a b, 0 ≤ f t) : ∀ t ∈ Icc a b, 0 ≤ g t := by
  obtain ⟨hD, x, hx, _, hc⟩ := h; intro t ht; obtain ⟨i, hi⟩ := exists_cell hD hx ht; rw [hc i t hi]
  have hp : 0 < x i.succ - x i.castSucc := sub_pos.mpr (hx.apply_castSucc_lt_succ i)
  rw [show chordInterp f (x i.castSucc) (x i.succ) t =
    (x i.succ - t) / (x i.succ - x i.castSucc) * f (x i.castSucc) +
      (t - x i.castSucc) / (x i.succ - x i.castSucc) * f (x i.succ) by
    simp only [chordInterp]; field_simp [hp.ne']; ring]
  exact add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hi.2) hp.le)
      (hf _ (hx.isIntervalSubdivision.mem_Icc _)))
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hi.1) hp.le)
      (hf _ (hx.isIntervalSubdivision.mem_Icc _)))

/-- Reflection symmetry `t ↦ a + b - t` preserves `IsDLinearInterp`. -/
theorem IsDLinearInterp.comp_reflect {D : ℕ} {f g : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) :
    IsDLinearInterp D (fun t ↦ f (a + b - t)) (fun t ↦ g (a + b - t)) a b := by
  obtain ⟨hD, x, hx, hn, hc⟩ := h; let y : Fin (D + 1) → ℝ := fun i ↦ a + b - x i.rev
  have hy : Order.IsStrictIntervalSubdivision y a b := Order.isStrictIntervalSubdivision_iff.mpr
    ⟨fun _ _ hij ↦ by dsimp only [y]; linarith [hx.strictMono (Fin.rev_lt_rev.mpr hij)],
      by simp [y, hx.isIntervalSubdivision.apply_last],
      by simp [y, hx.isIntervalSubdivision.apply_zero]⟩
  refine ⟨hD, y, hy, fun i ↦ by dsimp only [y]; rw [sub_sub_cancel, hn], fun i t ht ↦ ?_⟩
  have h1 : (i.castSucc).rev = i.rev.succ := Fin.ext (by simp [Fin.val_rev]; omega)
  have h2 : (i.succ).rev = i.rev.castSucc := Fin.ext (by simp [Fin.val_rev])
  have ht' : a + b - t ∈ Icc (x i.rev.castSucc) (x i.rev.succ) := by
    dsimp only [y] at ht; rw [h1, h2] at ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  dsimp only; rw [hc i.rev _ ht', chordInterp_comp_reflect,
    show a + b - y i.succ = x i.rev.castSucc by dsimp only [y]; rw [h2]; ring,
    show a + b - y i.castSucc = x i.rev.succ by dsimp only [y]; rw [h1]; ring]

/-- Positive affine rescaling and affine postcomposition preserve `IsDLinearInterp`. -/
theorem IsDLinearInterp.comp_affine {D : ℕ} {f g : ℝ → ℝ} {a b α β p q : ℝ} (hp : 0 < p)
    (h : IsDLinearInterp D f g (p * a + q) (p * b + q)) :
    IsDLinearInterp D (fun t ↦ α * f (p * t + q) + β) (fun t ↦ α * g (p * t + q) + β) a b := by
  obtain ⟨hD, x, hx, hn, hc⟩ := h; let y : Fin (D + 1) → ℝ := fun i ↦ (x i - q) / p
  have hpy : ∀ i, p * y i + q = x i := fun i ↦ by dsimp only [y]; field_simp [hp.ne']; ring
  have hy : Order.IsStrictIntervalSubdivision y a b := Order.isStrictIntervalSubdivision_iff.mpr
    ⟨fun _ _ hij ↦ div_lt_div_of_pos_right (sub_lt_sub_right (hx.strictMono hij) q) hp,
      by dsimp only [y]; rw [hx.isIntervalSubdivision.apply_zero]; field_simp [hp.ne']; ring,
      by dsimp only [y]; rw [hx.isIntervalSubdivision.apply_last]; field_simp [hp.ne']; ring⟩
  refine ⟨hD, y, hy, fun i ↦ by dsimp only; rw [hpy i, hn i], fun i t ht ↦ ?_⟩
  have ht' : p * t + q ∈ Icc (x i.castSucc) (x i.succ) := by
    rw [← hpy i.castSucc, ← hpy i.succ]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  dsimp only; rw [hc i _ ht', chordInterp_affine f hp.ne', hpy i.castSucc, hpy i.succ]

/-- Gluing a `D₁`-piece linear interpolation on `[a, c]` and a `D₂`-piece linear interpolation on
`[c, b]` produces a `(D₁ + D₂)`-piece linear interpolation on `[a, b]`. -/
theorem IsDLinearInterp.concat {D₁ D₂ : ℕ} {f g : ℝ → ℝ} {a b c : ℝ}
    (h₁ : IsDLinearInterp D₁ f g a c) (h₂ : IsDLinearInterp D₂ f g c b) :
    IsDLinearInterp (D₁ + D₂) f g a b := by
  obtain ⟨hD₁, x₁, hx₁, hn₁, hc₁⟩ := h₁; obtain ⟨hD₂, x₂, hx₂, hn₂, hc₂⟩ := h₂
  let x : Fin (D₁ + D₂ + 1) → ℝ := fun i ↦
    if hi : i.val ≤ D₁ then x₁ ⟨i.val, by omega⟩ else x₂ ⟨i.val - D₁, by omega⟩
  have hx_ge : ∀ i : Fin (D₁ + D₂ + 1), D₁ ≤ i.val → x i = x₂ ⟨i.val - D₁, by omega⟩ :=
    fun i hi ↦ by
      dsimp only [x]; split_ifs with hle
      · rw [show (⟨i.val, by omega⟩ : Fin (D₁ + 1)) = Fin.last D₁ from Fin.ext (le_antisymm hle hi),
          show (⟨i.val - D₁, by omega⟩ : Fin (D₂ + 1)) = 0 from Fin.ext (by dsimp; omega),
          hx₁.isIntervalSubdivision.apply_last, hx₂.isIntervalSubdivision.apply_zero]
      · rfl
  have hx_cell : ∀ k : Fin (D₁ + D₂),
      (∀ hk : k.val < D₁, x k.castSucc = x₁ (⟨k.val, hk⟩ : Fin D₁).castSucc ∧
        x k.succ = x₁ (⟨k.val, hk⟩ : Fin D₁).succ) ∧
      (∀ hk : D₁ ≤ k.val, x k.castSucc = x₂ (⟨k.val - D₁, by omega⟩ : Fin D₂).castSucc ∧
        x k.succ = x₂ (⟨k.val - D₁, by omega⟩ : Fin D₂).succ) := fun k ↦
    ⟨fun hk ↦ ⟨by simp only [x, show k.castSucc.val ≤ D₁ by simp; omega, ↓reduceDIte]; rfl,
      by simp only [x, show k.succ.val ≤ D₁ by simp; omega, ↓reduceDIte]; rfl⟩,
     fun hk ↦ ⟨by rw [hx_ge k.castSucc (by simp; omega)]; congr 1,
      by rw [hx_ge k.succ (by simp; omega)]; congr 1; exact Fin.ext (by simp; omega)⟩⟩
  have hx : Order.IsStrictIntervalSubdivision x a b := Order.isStrictIntervalSubdivision_iff.mpr
    ⟨Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
        by_cases hk : k.val < D₁
        · rw [(hx_cell k).1 hk |>.1, (hx_cell k).1 hk |>.2]; exact hx₁.apply_castSucc_lt_succ _
        · rw [(hx_cell k).2 (by omega) |>.1, (hx_cell k).2 (by omega) |>.2]
          exact hx₂.apply_castSucc_lt_succ _,
      by simp only [x, Fin.val_zero, Nat.zero_le, ↓reduceDIte]
         exact hx₁.isIntervalSubdivision.apply_zero,
      by rw [hx_ge (Fin.last _) (by simp),
           show (⟨(Fin.last (D₁ + D₂)).val - D₁, by omega⟩ : Fin (D₂ + 1)) = Fin.last D₂ from
             Fin.ext (by simp)]; exact hx₂.isIntervalSubdivision.apply_last⟩
  refine ⟨by omega, x, hx,
    fun i ↦ by dsimp only [x]; split_ifs <;> [exact hn₁ _; exact hn₂ _], fun k t ht ↦ ?_⟩
  by_cases hk : k.val < D₁
  · rw [(hx_cell k).1 hk |>.1, (hx_cell k).1 hk |>.2] at ht ⊢; exact hc₁ _ t ht
  · rw [(hx_cell k).2 (by omega) |>.1, (hx_cell k).2 (by omega) |>.2] at ht ⊢; exact hc₂ _ t ht

/-- The inverse of a strictly increasing `D`-piece linear interpolation is a `D`-piece linear
interpolation of the inverse function. -/
theorem IsDLinearInterp.inv_of_strictMonoOn {D : ℕ} {f g fInv gInv : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hmono : StrictMonoOn f (Icc a b))
    (hfInv : LeftInvOn fInv f (Icc a b)) (hgInv : LeftInvOn gInv g (Icc a b)) :
    IsDLinearInterp D fInv gInv (f a) (f b) := by
  obtain ⟨hD, x, hx, hn, hc⟩ := h; have hm := hx.isIntervalSubdivision.mem_Icc
  let y : Fin (D + 1) → ℝ := fun i ↦ f (x i)
  have hy : Order.IsStrictIntervalSubdivision y (f a) (f b) :=
    Order.isStrictIntervalSubdivision_iff.mpr
      ⟨fun i j hij ↦ hmono (hm i) (hm j) (hx.strictMono hij),
        by simp [y, hx.isIntervalSubdivision.apply_zero],
        by simp [y, hx.isIntervalSubdivision.apply_last]⟩
  refine ⟨hD, y, hy, fun i ↦ by dsimp only [y]; rw [← hn i, hgInv (hm i), hn i, hfInv (hm i)],
    fun i s hs ↦ ?_⟩
  let t := chordInterp fInv (y i.castSucc) (y i.succ) s
  have hpy : 0 < y i.succ - y i.castSucc := sub_pos.mpr (hy.apply_castSucc_lt_succ i)
  have hpx : 0 < x i.succ - x i.castSucc := sub_pos.mpr (hx.apply_castSucc_lt_succ i)
  have ht_mem : t ∈ Icc (x i.castSucc) (x i.succ) := by
    dsimp only [t, chordInterp]; rw [hfInv (hm i.castSucc), hfInv (hm i.succ)]
    have h2 : (x i.succ - x i.castSucc) / (y i.succ - y i.castSucc) * (s - y i.castSucc) ≤
        x i.succ - x i.castSucc := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpy]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) hpx.le
    exact ⟨by linarith [mul_nonneg (div_nonneg hpx.le hpy.le) (sub_nonneg.mpr hs.1)], by linarith⟩
  have hgt : g t = s := by
    rw [hc i t ht_mem]; dsimp only [t, chordInterp]; rw [hfInv (hm i.castSucc), hfInv (hm i.succ)]
    dsimp only [y] at hpy ⊢; field_simp [hpx.ne', hpy.ne']; ring
  exact (congrArg gInv hgt).symm.trans
    (hgInv ⟨(hm i.castSucc).1.trans ht_mem.1, ht_mem.2.trans (hm i.succ).2⟩)

/-- The inverse of a strictly decreasing `D`-piece linear interpolation is a `D`-piece linear
interpolation of the inverse function. -/
theorem IsDLinearInterp.inv_of_strictAntiOn {D : ℕ} {f g fInv gInv : ℝ → ℝ} {a b : ℝ}
    (h : IsDLinearInterp D f g a b) (hanti : StrictAntiOn f (Icc a b))
    (hfInv : LeftInvOn fInv f (Icc a b)) (hgInv : LeftInvOn gInv g (Icc a b)) :
    IsDLinearInterp D fInv gInv (f b) (f a) := by
  have href : MapsTo (fun t : ℝ ↦ a + b - t) (Icc a b) (Icc a b) := fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [sub_sub_cancel] using (h.comp_reflect.inv_of_strictMonoOn
    (fInv := fun y ↦ a + b - fInv y) (gInv := fun y ↦ a + b - gInv y)
    (fun _ hu _ hv _ ↦ hanti (href hv) (href hu) (by linarith))
    (fun _ ht ↦ by dsimp only; rw [hfInv (href ht)]; ring)
    (fun _ ht ↦ by dsimp only; rw [hgInv (href ht)]; ring)).const_sub (a + b)

end DLinearInterp

/-! ### 2. One-Chord $L^1$ Error Bounds -/

section OneChordBounds

private lemma integral_const_mul_sub_left (c u v : ℝ) :
    ∫ x in u..v, c * (x - u) = (1 / 2 : ℝ) * c * (v - u) ^ 2 := by
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume u v := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hid (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma integral_const_mul_sub_right (c u v : ℝ) :
    ∫ x in u..v, c * (v - x) = (1 / 2 : ℝ) * c * (v - u) ^ 2 := by
  have hid : IntervalIntegrable (fun x : ℝ ↦ x) volume u v := continuous_id.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hid,
    intervalIntegral.integral_const, integral_id, smul_eq_mul]; ring

private lemma intervalIntegral_abs_sub_chordInterp_neg (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, |(-f) x - chordInterp (-f) a b x|) = ∫ x in a..b, |f x - chordInterp f a b x| :=
  intervalIntegral.integral_congr fun x _ ↦ by
    have hch : chordInterp (-f) a b x = -chordInterp f a b x := by
      simpa [Pi.neg_def] using chordInterp_const_sub f 0 a b x
    rw [hch, Pi.neg_apply, show -f x - -chordInterp f a b x = -(f x - chordInterp f a b x) by ring,
      abs_neg]

private lemma intervalIntegral_sub_chord_le_of_support {f : ℝ → ℝ} {a b d_a d_b : ℝ}
    (hab : a < b) (hcont : ContinuousOn f (Icc a b))
    (hchord : ∀ x ∈ Icc a b, chordInterp f a b x ≤ f x)
    (hle_a : ∀ x ∈ Icc a b, f x ≤ f a + d_a * (x - a))
    (hle_b : ∀ x ∈ Icc a b, f x ≤ f b + d_b * (x - b)) :
    (d_b < d_a → ∫ x in a..b, |f x - chordInterp f a b x| ≤
      (1 / 2 : ℝ) * ((d_a * (b - a) - (f b - f a)) * ((f b - f a) - d_b * (b - a))) /
        (d_a - d_b)) ∧
    (d_a = d_b → ∫ x in a..b, |f x - chordInterp f a b x| = 0) := by
  have hp : 0 < b - a := sub_pos.mpr hab
  have hc_abs : ContinuousOn (fun x ↦ |f x - chordInterp f a b x|) (Icc a b) :=
    (hcont.sub (continuous_chordInterp f a b).continuousOn).abs
  have hΔa : f b - f a ≤ d_a * (b - a) := by linarith [hle_a b ⟨hab.le, le_rfl⟩]
  have hΔb : d_b * (b - a) ≤ f b - f a := by linarith [hle_b a ⟨le_rfl, hab.le⟩]
  constructor
  · intro hlt; have hd : 0 < d_a - d_b := sub_pos.mpr hlt
    let x₀ : ℝ := a + ((f b - f a) - d_b * (b - a)) / (d_a - d_b)
    have hge : a ≤ x₀ := by dsimp only [x₀]; linarith [div_nonneg (sub_nonneg.mpr hΔb) hd.le]
    have hle : x₀ ≤ b := by
      dsimp only [x₀]
      have hdiv : ((f b - f a) - d_b * (b - a)) / (d_a - d_b) ≤ b - a :=
        (div_le_iff₀ hd).mpr (by nlinarith)
      linarith
    have hi1 : IntervalIntegrable (fun x ↦ |f x - chordInterp f a b x|) volume a x₀ :=
      (hc_abs.mono (Icc_subset_Icc_right hle)).intervalIntegrable_of_Icc hge
    have hi2 : IntervalIntegrable (fun x ↦ |f x - chordInterp f a b x|) volume x₀ b :=
      (hc_abs.mono (Icc_subset_Icc_left hge)).intervalIntegrable_of_Icc hle
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; let Δ := (f b - f a) / (b - a)
    have h1 : ∫ x in a..x₀, |f x - chordInterp f a b x| ≤
        (1 / 2 : ℝ) * (d_a - Δ) * (x₀ - a) ^ 2 := by
      rw [← integral_const_mul_sub_left]; refine intervalIntegral.integral_mono_on hge hi1
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)
        fun x hx ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (hchord x ⟨hx.1, hx.2.trans hle⟩))]
      simp only [chordInterp, Δ]; linarith [hle_a x ⟨hx.1, hx.2.trans hle⟩]
    have h2 : ∫ x in x₀..b, |f x - chordInterp f a b x| ≤
        (1 / 2 : ℝ) * (Δ - d_b) * (b - x₀) ^ 2 := by
      rw [← integral_const_mul_sub_right]; refine intervalIntegral.integral_mono_on hle hi2
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
        fun x hx ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (hchord x ⟨hge.trans hx.1, hx.2⟩)),
        show chordInterp f a b x = f b + Δ * (x - b) by
          simp only [chordInterp, Δ]; field_simp [hp.ne']; ring]
      linarith [hle_b x ⟨hge.trans hx.1, hx.2⟩]
    calc _ ≤ (1 / 2 : ℝ) * (d_a - Δ) * (x₀ - a) ^ 2 + (1 / 2 : ℝ) * (Δ - d_b) * (b - x₀) ^ 2 := by
          linarith
      _ = _ := by dsimp only [x₀, Δ]; field_simp [hp.ne', hd.ne']; ring
  · rintro rfl
    have heq : ∀ x ∈ Icc a b, f x = chordInterp f a b x := fun x hx ↦
      le_antisymm ((show chordInterp f a b x = f a + d_a * (x - a) by
        simp only [chordInterp, le_antisymm hΔa hΔb]; field_simp [hp.ne']) ▸ hle_a x hx)
        (hchord x hx)
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
      rw [uIcc_of_le hab.le] at hx; simp [heq x hx], intervalIntegral.integral_zero]

private lemma concaveOn_le_tangent_left {f : ℝ → ℝ} {a b d_a : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hd : HasDerivWithinAt f d_a (Ici a) a) :
    ∀ x ∈ Icc a b, f x ≤ f a + d_a * (x - a) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hlt; · simp
  have hs := hf.slope_le_of_hasDerivWithinAt_Ioi ⟨le_rfl, hab.le⟩ hx hlt
    (hd.mono Ioi_subset_Ici_self)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hs; linarith

private lemma concaveOn_le_tangent_right {f : ℝ → ℝ} {a b d_b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hd : HasDerivWithinAt f d_b (Iic b) b) :
    ∀ x ∈ Icc a b, f x ≤ f b + d_b * (x - b) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt; · simp
  have hs := hf.le_slope_of_hasDerivWithinAt_Iio hx ⟨hab.le, le_rfl⟩ hlt
    (hd.mono Iio_subset_Iic_self)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hs; linarith

private lemma concaveOn_slope_bounds {f : ℝ → ℝ} {a b d_a d_b : ℝ} (hab : a < b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hda : HasDerivWithinAt f d_a (Ici a) a)
    (hdb : HasDerivWithinAt f d_b (Iic b) b) :
    d_b ≤ (f b - f a) / (b - a) ∧ (f b - f a) / (b - a) ≤ d_a :=
  ⟨(le_div_iff₀ (sub_pos.mpr hab)).mpr (by
      linarith [concaveOn_le_tangent_right hab hf hdb a ⟨le_rfl, hab.le⟩]),
   (div_le_iff₀ (sub_pos.mpr hab)).mpr (by
      linarith [concaveOn_le_tangent_left hab hf hda b ⟨hab.le, le_rfl⟩])⟩

/-- General `[a, b]` one-chord triangle $L^1$ bound for a concave function. -/
theorem intervalIntegral_abs_sub_chordInterp_le_triangle_of_concaveOn {f : ℝ → ℝ}
    {a b d_a d_b : ℝ} (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b)
    (hne : d_a ≠ d_b) :
    let Δ := (f b - f a) / (b - a)
    ∫ x in a..b, |f x - chordInterp f a b x| ≤
      ((b - a) ^ 2 / 2) * (|d_a - Δ| * |Δ - d_b|) / |d_a - d_b| := by
  intro Δ; obtain ⟨hΔb, hΔa⟩ := concaveOn_slope_bounds hab hf hda hdb
  have hlt : d_b < d_a := lt_of_le_of_ne (hΔb.trans hΔa) hne.symm
  refine ((intervalIntegral_sub_chord_le_of_support hab hcont
    (fun x hx ↦ chordInterp_le_of_concaveOn hf hx) (concaveOn_le_tangent_left hab hf hda)
    (concaveOn_le_tangent_right hab hf hdb)).1 hlt).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hΔa), abs_of_nonneg (sub_nonneg.mpr hΔb),
    abs_of_pos (sub_pos.mpr hlt)]
  field_simp [(sub_pos.mpr hab).ne', (sub_pos.mpr hlt).ne']

/-- General `[a, b]` one-chord triangle $L^1$ bound for a convex function. -/
theorem intervalIntegral_abs_sub_chordInterp_le_triangle_of_convexOn {f : ℝ → ℝ}
    {a b d_a d_b : ℝ} (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b)
    (hne : d_a ≠ d_b) :
    let Δ := (f b - f a) / (b - a)
    ∫ x in a..b, |f x - chordInterp f a b x| ≤
      ((b - a) ^ 2 / 2) * (|d_a - Δ| * |Δ - d_b|) / |d_a - d_b| := by
  intro Δ; have h := intervalIntegral_abs_sub_chordInterp_le_triangle_of_concaveOn hab hf.neg
    hcont.neg hda.neg hdb.neg (neg_inj.ne.mpr hne)
  rw [intervalIntegral_abs_sub_chordInterp_neg] at h
  exact h.trans_eq (by
    rw [show ((-f) b - (-f) a) / (b - a) = -Δ by simp [Δ]; ring,
      show -d_a - -Δ = -(d_a - Δ) by ring, show -Δ - -d_b = -(Δ - d_b) by ring,
      show -d_a - -d_b = -(d_a - d_b) by ring, abs_neg, abs_neg, abs_neg])

/-- General `[a, b]` one-chord $1 / 8$ slope $L^1$ bound for a concave function. -/
theorem intervalIntegral_abs_sub_chordInterp_le_of_concaveOn {f : ℝ → ℝ}
    {a b d_a d_b : ℝ} (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b) :
    ∫ x in a..b, |f x - chordInterp f a b x| ≤ ((b - a) ^ 2 / 8) * |d_a - d_b| := by
  by_cases hne : d_a = d_b
  · rw [(intervalIntegral_sub_chord_le_of_support hab hcont
      (fun x hx ↦ chordInterp_le_of_concaveOn hf hx) (concaveOn_le_tangent_left hab hf hda)
      (concaveOn_le_tangent_right hab hf hdb)).2 hne, hne]; simp
  · refine (intervalIntegral_abs_sub_chordInterp_le_triangle_of_concaveOn hab hf hcont hda hdb
      hne).trans ?_
    obtain ⟨hΔb, hΔa⟩ := concaveOn_slope_bounds hab hf hda hdb
    have hlt : d_b < d_a := lt_of_le_of_ne (hΔb.trans hΔa) (Ne.symm hne)
    set Δ := (f b - f a) / (b - a)
    rw [abs_of_nonneg (sub_nonneg.mpr hΔa), abs_of_nonneg (sub_nonneg.mpr hΔb),
      abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)]
    nlinarith [sq_nonneg ((d_a - Δ) - (Δ - d_b)), sq_nonneg (b - a)]

/-- General `[a, b]` one-chord $1 / 8$ slope $L^1$ bound for a convex function. -/
theorem intervalIntegral_abs_sub_chordInterp_le_of_convexOn {f : ℝ → ℝ}
    {a b d_a d_b : ℝ} (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b) :
    ∫ x in a..b, |f x - chordInterp f a b x| ≤ ((b - a) ^ 2 / 8) * |d_a - d_b| := by
  have h := intervalIntegral_abs_sub_chordInterp_le_of_concaveOn hab hf.neg hcont.neg
    hda.neg hdb.neg
  rwa [intervalIntegral_abs_sub_chordInterp_neg, show -d_a - -d_b = -(d_a - d_b) by ring, abs_neg]
    at h

private lemma triangle_le_inv_bound {Δ d_a d_b len : ℝ}
    (hlt : d_b < d_a) (hsign : 0 < d_a * d_b) :
    (len ^ 2 / 2) * ((d_a - Δ) * (Δ - d_b)) / (d_a - d_b) ≤
      ((Δ * len) ^ 2 / 8) * |1 / d_a - 1 / d_b| := by
  have hd : 0 < d_a - d_b := sub_pos.mpr hlt
  have ha : d_a ≠ 0 := fun h ↦ by simp [h] at hsign
  have hb : d_b ≠ 0 := fun h ↦ by simp [h] at hsign
  rw [show |1 / d_a - 1 / d_b| = (d_a - d_b) / (d_a * d_b) by
      rw [show 1 / d_a - 1 / d_b = -((d_a - d_b) / (d_a * d_b)) by field_simp [ha, hb]; ring,
        abs_neg, abs_of_pos (div_pos hd hsign)], div_le_iff₀ hd]
  calc len ^ 2 / 2 * ((d_a - Δ) * (Δ - d_b))
      = len ^ 2 * (4 * (d_a * d_b) * ((d_a - Δ) * (Δ - d_b)) / (8 * (d_a * d_b))) := by
          field_simp [hsign.ne']; ring
    _ ≤ len ^ 2 * (Δ ^ 2 * (d_a - d_b) ^ 2 / (8 * (d_a * d_b))) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Δ * (d_a + d_b) - 2 * d_a * d_b)])
            (by positivity)) (sq_nonneg _)
    _ = _ := by field_simp [hsign.ne']

/-- General `[a, b]` one-chord $1 / 8$ inverse-slope $L^1$ bound for a concave function whose
endpoint derivatives share the same nonzero sign (`0 < d_a * d_b`). -/
theorem intervalIntegral_abs_sub_chordInterp_le_inv_of_concaveOn {f : ℝ → ℝ}
    {a b d_a d_b : ℝ} (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b)
    (hsign : 0 < d_a * d_b) :
    ∫ x in a..b, |f x - chordInterp f a b x| ≤ ((f b - f a) ^ 2 / 8) * |1 / d_a - 1 / d_b| := by
  by_cases hne : d_a = d_b
  · rw [(intervalIntegral_sub_chord_le_of_support hab hcont
      (fun x hx ↦ chordInterp_le_of_concaveOn hf hx) (concaveOn_le_tangent_left hab hf hda)
      (concaveOn_le_tangent_right hab hf hdb)).2 hne, hne]; simp
  · refine (intervalIntegral_abs_sub_chordInterp_le_triangle_of_concaveOn hab hf hcont hda hdb
      hne).trans ?_
    obtain ⟨hΔb, hΔa⟩ := concaveOn_slope_bounds hab hf hda hdb
    have hlt : d_b < d_a := lt_of_le_of_ne (hΔb.trans hΔa) (Ne.symm hne)
    set Δ := (f b - f a) / (b - a)
    rw [abs_of_nonneg (sub_nonneg.mpr hΔa), abs_of_nonneg (sub_nonneg.mpr hΔb),
      abs_of_pos (sub_pos.mpr hlt),
      show f b - f a = Δ * (b - a) by dsimp only [Δ]; field_simp [(sub_pos.mpr hab).ne']]
    exact triangle_le_inv_bound hlt hsign

/-- General `[a, b]` one-chord $1 / 8$ inverse-slope $L^1$ bound for a convex function whose
endpoint derivatives share the same nonzero sign (`0 < d_a * d_b`). -/
theorem intervalIntegral_abs_sub_chordInterp_le_inv_of_convexOn {f : ℝ → ℝ}
    {a b d_a d_b : ℝ} (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hdb : HasDerivWithinAt f d_b (Iic b) b)
    (hsign : 0 < d_a * d_b) :
    ∫ x in a..b, |f x - chordInterp f a b x| ≤ ((f b - f a) ^ 2 / 8) * |1 / d_a - 1 / d_b| := by
  have h := intervalIntegral_abs_sub_chordInterp_le_inv_of_concaveOn hab hf.neg hcont.neg
    hda.neg hdb.neg (by linarith)
  rw [intervalIntegral_abs_sub_chordInterp_neg] at h
  exact h.trans_eq (by rw [show ((-f) b - (-f) a) ^ 2 = (f b - f a) ^ 2 by simp; ring,
    show 1 / -d_a - 1 / -d_b = -(1 / d_a - 1 / d_b) by ring, abs_neg])

/-- General `[a, b]` one-chord inverse-slope $L^1$ bound for a concave function with positive left
derivative `d_b` at `b` (allowing infinite right derivative at `a`). -/
theorem intervalIntegral_abs_sub_chordInterp_le_inv_right_of_concaveOn {f : ℝ → ℝ}
    {a b d_b : ℝ} (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hdb : HasDerivWithinAt f d_b (Iic b) b) (hdb_pos : 0 < d_b) :
    ∫ x in a..b, |f x - chordInterp f a b x| ≤ ((f b - f a) ^ 2 / 8) * (1 / d_b) := by
  have hp : 0 < b - a := sub_pos.mpr hab; set Δ := (f b - f a) / (b - a)
  have h1 : ∫ x in a..b, |f x - chordInterp f a b x| ≤ (1 / 2 : ℝ) * (Δ - d_b) * (b - a) ^ 2 := by
    rw [← integral_const_mul_sub_right]
    refine intervalIntegral.integral_mono_on hab.le
      (((hcont.sub (continuous_chordInterp f a b).continuousOn).abs).intervalIntegrable_of_Icc
        hab.le)
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _)
      fun x hx ↦ ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (chordInterp_le_of_concaveOn hf hx)),
      show chordInterp f a b x = f b + Δ * (x - b) by
        simp only [chordInterp, Δ]; field_simp [hp.ne']; ring]
    linarith [concaveOn_le_tangent_right hab hf hdb x hx]
  refine h1.trans ?_; rw [show f b - f a = Δ * (b - a) by dsimp only [Δ]; field_simp [hp.ne']]
  calc (1 / 2 : ℝ) * (Δ - d_b) * (b - a) ^ 2
      = (4 * d_b * (Δ - d_b) / (8 * d_b)) * (b - a) ^ 2 := by field_simp [hdb_pos.ne']; ring
    _ ≤ (Δ ^ 2 / (8 * d_b)) * (b - a) ^ 2 := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Δ - 2 * d_b)]) (by positivity))
        (sq_nonneg _)
    _ = _ := by field_simp [hdb_pos.ne']

private lemma concaveOn_comp_reflect {f : ℝ → ℝ} {a b : ℝ} (hf : ConcaveOn ℝ (Icc a b) f) :
    ConcaveOn ℝ (Icc a b) (fun t ↦ f (a + b - t)) :=
  ⟨convex_Icc a b, fun u hu v hv α β hα hβ hsum ↦ by
    have hc : a + b - (α • u + β • v) = α • (a + b - u) + β • (a + b - v) := by
      simp only [smul_eq_mul]; linear_combination (a + b) * hsum.symm
    dsimp only; rw [hc]
    exact hf.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hv.2], by linarith [hv.1]⟩
      hα hβ hsum⟩

private lemma hasDerivWithinAt_comp_reflect_left {f : ℝ → ℝ} {a b d_a : ℝ}
    (hda : HasDerivWithinAt f d_a (Ici a) a) :
    HasDerivWithinAt (fun t ↦ f (a + b - t)) (-d_a) (Iic b) b := by
  simpa [Function.comp_def] using HasDerivWithinAt.comp b
    (show HasDerivWithinAt f d_a (Ici a) (a + b - b) by simpa using hda)
    (((hasDerivAt_id b).const_sub (a + b)).hasDerivWithinAt (s := Iic b))
    (fun t (ht : t ≤ b) ↦ show a ≤ a + b - t by linarith)

private lemma intervalIntegral_comp_reflect_chord (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x in a..b, |f (a + b - x) - chordInterp (fun t ↦ f (a + b - t)) a b x|) =
      ∫ x in a..b, |f x - chordInterp f a b x| := by
  rw [intervalIntegral.integral_congr fun x _ ↦ by
    rw [chordInterp_comp_reflect, show a + b - b = a by ring, show a + b - a = b by ring]]
  simpa [show a + b - b = a by ring, show a + b - a = b by ring] using
    intervalIntegral.integral_comp_sub_left (fun x ↦ |f x - chordInterp f a b x|) (a + b)
      (a := a) (b := b)

/-- General `[a, b]` one-chord inverse-slope $L^1$ bound for a concave function with negative
right derivative `d_a` at `a` (allowing infinite left derivative at `b`). -/
theorem intervalIntegral_abs_sub_chordInterp_le_inv_left_of_concaveOn {f : ℝ → ℝ}
    {a b d_a : ℝ} (hab : a < b) (hf : ConcaveOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hda_neg : d_a < 0) :
    ∫ x in a..b, |f x - chordInterp f a b x| ≤ ((f b - f a) ^ 2 / 8) * |1 / d_a| := by
  have h := intervalIntegral_abs_sub_chordInterp_le_inv_right_of_concaveOn hab
    (concaveOn_comp_reflect hf) (hcont.comp (continuous_const.sub continuous_id).continuousOn
      fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (hasDerivWithinAt_comp_reflect_left hda) (neg_pos.mpr hda_neg)
  rw [intervalIntegral_comp_reflect_chord] at h
  exact h.trans_eq (by rw [show a + b - b = a by ring, show a + b - a = b by ring,
    show (f a - f b) ^ 2 = (f b - f a) ^ 2 by ring,
    abs_of_neg (div_neg_of_pos_of_neg zero_lt_one hda_neg)]; ring)

/-- General `[a, b]` one-chord inverse-slope $L^1$ bound for a convex function with positive right
derivative `d_a` at `a` (allowing infinite left derivative at `b`). -/
theorem intervalIntegral_abs_sub_chordInterp_le_inv_left_of_convexOn {f : ℝ → ℝ}
    {a b d_a : ℝ} (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hda : HasDerivWithinAt f d_a (Ici a) a) (hda_pos : 0 < d_a) :
    ∫ x in a..b, |f x - chordInterp f a b x| ≤ ((f b - f a) ^ 2 / 8) * (1 / d_a) := by
  have h := intervalIntegral_abs_sub_chordInterp_le_inv_left_of_concaveOn hab hf.neg hcont.neg
    hda.neg (neg_lt_zero.mpr hda_pos)
  rw [intervalIntegral_abs_sub_chordInterp_neg] at h
  exact h.trans_eq (by rw [show ((-f) b - (-f) a) ^ 2 = (f b - f a) ^ 2 by simp; ring, div_neg,
    abs_neg, abs_of_pos (div_pos zero_lt_one hda_pos)])

/-- General `[a, b]` one-chord inverse-slope $L^1$ bound for a convex function with negative left
derivative `d_b` at `b` (allowing infinite right derivative at `a`). -/
theorem intervalIntegral_abs_sub_chordInterp_le_inv_right_of_convexOn {f : ℝ → ℝ}
    {a b d_b : ℝ} (hab : a < b) (hf : ConvexOn ℝ (Icc a b) f)
    (hcont : ContinuousOn f (Icc a b))
    (hdb : HasDerivWithinAt f d_b (Iic b) b) (hdb_neg : d_b < 0) :
    ∫ x in a..b, |f x - chordInterp f a b x| ≤ ((f b - f a) ^ 2 / 8) * |1 / d_b| := by
  have h := intervalIntegral_abs_sub_chordInterp_le_inv_right_of_concaveOn hab hf.neg hcont.neg
    hdb.neg (neg_pos.mpr hdb_neg)
  rw [intervalIntegral_abs_sub_chordInterp_neg] at h
  exact h.trans_eq (by rw [show ((-f) b - (-f) a) ^ 2 = (f b - f a) ^ 2 by simp; ring,
    abs_of_neg (div_neg_of_pos_of_neg zero_lt_one hdb_neg)]; ring)

private lemma chordInterp_unit {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf1 : f 1 = 1) (x : ℝ) :
    chordInterp f 0 1 x = x := by simp [chordInterp, hf0, hf1]

/-- Normalized one-chord triangle $L^1$ bound on `[0, 1]` for a concave function. -/
theorem intervalIntegral_abs_sub_id_le_triangle_of_concaveOn {f : ℝ → ℝ} {d₀ d₁ : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hd0 : HasDerivWithinAt f d₀ (Ici 0) 0)
    (hd1 : HasDerivWithinAt f d₁ (Iic 1) 1) (hlt : d₁ < d₀) :
    ∫ x in (0 : ℝ)..1, |f x - x| ≤ (1 / 2 : ℝ) * ((d₀ - 1) * (1 - d₁)) / (d₀ - d₁) := by
  obtain ⟨h1, h0⟩ := concaveOn_slope_bounds zero_lt_one hf hd0 hd1
  simp only [hf0, hf1, sub_zero, div_one] at h1 h0
  simpa [chordInterp_unit hf0 hf1, hf0, hf1, abs_of_nonneg (sub_nonneg.mpr h0),
    abs_of_nonneg (sub_nonneg.mpr h1), abs_of_pos (sub_pos.mpr hlt)] using
    intervalIntegral_abs_sub_chordInterp_le_triangle_of_concaveOn zero_lt_one hf hcont hd0 hd1
      hlt.ne'

/-- Normalized one-chord $1 / 8$ slope $L^1$ bound on `[0, 1]` for a concave function. -/
theorem intervalIntegral_abs_sub_id_le_of_concaveOn {f : ℝ → ℝ} {d₀ d₁ : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hd0 : HasDerivWithinAt f d₀ (Ici 0) 0)
    (hd1 : HasDerivWithinAt f d₁ (Iic 1) 1) :
    ∫ x in (0 : ℝ)..1, |f x - x| ≤ (1 / 8 : ℝ) * (d₀ - d₁) := by
  obtain ⟨h1, h0⟩ := concaveOn_slope_bounds zero_lt_one hf hd0 hd1
  simp only [hf0, hf1, sub_zero, div_one] at h1 h0
  simpa [chordInterp_unit hf0 hf1, abs_of_nonneg (sub_nonneg.mpr (h1.trans h0))] using
    intervalIntegral_abs_sub_chordInterp_le_of_concaveOn zero_lt_one hf hcont hd0 hd1

/-- Normalized one-chord $1 / 8$ inverse-slope $L^1$ bound on `[0, 1]` for a concave function. -/
theorem intervalIntegral_abs_sub_id_le_inv_of_concaveOn {f : ℝ → ℝ} {d₀ d₁ : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hd0 : HasDerivWithinAt f d₀ (Ici 0) 0)
    (hd1 : HasDerivWithinAt f d₁ (Iic 1) 1) (hd1_pos : 0 < d₁) :
    ∫ x in (0 : ℝ)..1, |f x - x| ≤ (1 / 8 : ℝ) * (1 / d₁ - 1 / d₀) := by
  obtain ⟨h1, h0⟩ := concaveOn_slope_bounds zero_lt_one hf hd0 hd1
  simp only [hf0, hf1, sub_zero, div_one] at h1 h0
  have h := intervalIntegral_abs_sub_chordInterp_le_inv_of_concaveOn zero_lt_one hf hcont hd0 hd1
    (mul_pos (lt_of_lt_of_le zero_lt_one h0) hd1_pos)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hd1_pos
    (h1.trans h0)))] at h
  simpa [chordInterp_unit hf0 hf1, hf0, hf1] using h

/-- Normalized one-chord $1 / 8$ inverse-slope $L^1$ bound on `[0, 1]` for a concave function
requiring only a positive left derivative at `1`. -/
theorem intervalIntegral_abs_sub_id_le_inv_right_of_concaveOn {f : ℝ → ℝ} {d₁ : ℝ}
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hcont : ContinuousOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hd1 : HasDerivWithinAt f d₁ (Iic 1) 1) (hd1_pos : 0 < d₁) :
    ∫ x in (0 : ℝ)..1, |f x - x| ≤ (1 / 8 : ℝ) * (1 / d₁) := by
  simpa [chordInterp_unit hf0 hf1, hf0, hf1] using
    intervalIntegral_abs_sub_chordInterp_le_inv_right_of_concaveOn zero_lt_one hf hcont hd1 hd1_pos

/-- Set integral over `[a, b]` equals the interval integral `∫ x in a..b, f x` for `a ≤ b`. -/
theorem setIntegral_Icc_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Icc a b, f x = ∫ x in a..b, f x := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

/-- Set integral over `(a, b)` equals the interval integral `∫ x in a..b, f x` for `a ≤ b`. -/
theorem setIntegral_Ioo_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]

end OneChordBounds

/-! ### 3. Concavity of $u \mapsto (F(\sqrt{u}) - F(0))^2$ -/

section SqrtSquareConcavity

private lemma sq_sub_zero_comp_sqrt_le_of_le {F : ℝ → ℝ} (hmono : MonotoneOn F (Ici 0))
    (hconc : ConcaveOn ℝ (Ici 0) F) {u v α β : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β = 1) :
    α * (F (Real.sqrt u) - F 0) ^ 2 + β * (F (Real.sqrt v) - F 0) ^ 2 ≤
      (F (Real.sqrt (α * u + β * v)) - F 0) ^ 2 := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rw [show α * u + β * u = (α + β) * u by ring, hsum, one_mul]; nlinarith
  set x := Real.sqrt u; set y := Real.sqrt v; set z := Real.sqrt (α * u + β * v)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg u; have hxy : x < y := Real.sqrt_lt_sqrt hu hlt
  have hy0 : 0 < y := hx0.trans_lt hxy; have hdy : 0 < y - x := sub_pos.mpr hxy
  have hxz : x ≤ z := Real.sqrt_le_sqrt (by nlinarith)
  have hzy : z ≤ y := Real.sqrt_le_sqrt (by nlinarith)
  have hx2 : x ^ 2 = u := Real.sq_sqrt hu; have hy2 : y ^ 2 = v := Real.sq_sqrt (hu.trans huv)
  have hz2 : z ^ 2 = α * u + β * v := Real.sq_sqrt (by nlinarith)
  set p := F x - F 0; set q := F y - F 0
  have hp0 : 0 ≤ p := sub_nonneg.mpr (hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx0 hx0)
  have hpq : p ≤ q := sub_le_sub_right (hmono hx0 hy0.le hxy.le) (F 0)
  have hray : x * q ≤ y * p := by
    have h := hconc.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hy0.le
      (sub_nonneg.mpr ((div_le_one hy0).mpr hxy.le)) (div_nonneg hx0 hy0.le) (by ring)
    simp only [smul_eq_mul, show (1 - x / y) * 0 + x / y * y = x by field_simp [hy0.ne']; ring] at h
    have hm := mul_le_mul_of_nonneg_left h hy0.le
    rw [show y * ((1 - x / y) * F 0 + x / y * F y) = (y - x) * F 0 + x * F y by
      field_simp [hy0.ne']] at hm; dsimp only [p, q]; linarith
  have hlin : ((y - z) * p + (z - x) * q) / (y - x) ≤ F z - F 0 := by
    have h := hconc.2 hx0 hy0.le (div_nonneg (sub_nonneg.mpr hzy) hdy.le)
      (div_nonneg (sub_nonneg.mpr hxz) hdy.le) (by field_simp [hdy.ne']; ring)
    simp only [smul_eq_mul, show (y - z) / (y - x) * x + (z - x) / (y - x) * y = z by
      field_simp [hdy.ne']; ring] at h
    have : ((y - z) * p + (z - x) * q) / (y - x) =
        (y - z) / (y - x) * F x + (z - x) / (y - x) * F y - F 0 := by
      dsimp only [p, q]; field_simp [hdy.ne']; ring
    linarith
  have hlin0 : 0 ≤ ((y - z) * p + (z - x) * q) / (y - x) :=
    div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hzy) hp0)
      (mul_nonneg (sub_nonneg.mpr hxz) (hp0.trans hpq))) hdy.le
  refine le_trans ?_ (show (((y - z) * p + (z - x) * q) / (y - x)) ^ 2 ≤ (F z - F 0) ^ 2 by
    nlinarith)
  have hsy : 0 < y + x := by linarith
  have hne : y ^ 2 - x ^ 2 ≠ 0 := by nlinarith
  have hα_eq : α = (y ^ 2 - z ^ 2) / (y ^ 2 - x ^ 2) := (eq_div_iff hne).mpr (by nlinarith)
  have hβ_eq : β = (z ^ 2 - x ^ 2) / (y ^ 2 - x ^ 2) := (eq_div_iff hne).mpr (by nlinarith)
  have hge : 0 ≤ (((y - z) * p + (z - x) * q) / (y - x)) ^ 2 - (α * p ^ 2 + β * q ^ 2) := by
    rw [show (((y - z) * p + (z - x) * q) / (y - x)) ^ 2 - (α * p ^ 2 + β * q ^ 2) =
      (2 * (y - z) * (z - x) * (q - p) * (y * p - x * q)) / ((y - x) ^ 2 * (y + x)) by
      rw [hα_eq, hβ_eq, show y ^ 2 - x ^ 2 = (y - x) * (y + x) by ring]
      field_simp [hdy.ne', hsy.ne']; ring]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr hzy)) (sub_nonneg.mpr hxz)) (sub_nonneg.mpr hpq)) (sub_nonneg.mpr hray))
      (mul_pos (sq_pos_of_pos hdy) hsy).le
  linarith

/-- If `F : ℝ → ℝ` is monotone and concave on `[0, ∞)`, then `u ↦ (F (√u) - F 0) ^ 2` is concave
on `[0, ∞)`. -/
theorem concaveOn_sq_sub_zero_comp_sqrt {F : ℝ → ℝ} (hmono : MonotoneOn F (Ici 0))
    (hconc : ConcaveOn ℝ (Ici 0) F) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun u ↦ (F (Real.sqrt u) - F 0) ^ 2) :=
  ⟨convex_Ici 0, fun u hu v hv α β hα hβ hsum ↦ by
    simp only [smul_eq_mul]; rcases le_total u v with huv | hvu
    · exact sq_sub_zero_comp_sqrt_le_of_le hmono hconc hu huv hα hβ hsum
    · rw [add_comm (α * _), add_comm (α * u)]
      exact sq_sub_zero_comp_sqrt_le_of_le hmono hconc hv hvu hβ hα (by linarith)⟩

/-- If `F : ℝ → ℝ` is monotone on `[0, ∞)`, then `u ↦ (F (√u) - F 0) ^ 2` is monotone on
`[0, ∞)`. -/
theorem monotoneOn_sq_sub_zero_comp_sqrt {F : ℝ → ℝ} (hmono : MonotoneOn F (Ici 0)) :
    MonotoneOn (fun u ↦ (F (Real.sqrt u) - F 0) ^ 2) (Ici (0 : ℝ)) := fun u _ v _ huv ↦ by
  have h1 := sub_nonneg.mpr
    (hmono (le_rfl : (0 : ℝ) ∈ Ici 0) (Real.sqrt_nonneg u) (Real.sqrt_nonneg u))
  have h2 := sub_le_sub_right
    (hmono (Real.sqrt_nonneg u) (Real.sqrt_nonneg v) (Real.sqrt_le_sqrt huv)) (F 0)
  nlinarith

/-- For every integer `D ≥ 1`, `u ↦ ((1 + √u) ^ (1 / D) - 1) ^ 2` is concave on `[0, ∞)`. -/
theorem concaveOn_sq_one_add_sqrt_rpow_inv_sub_one {D : ℕ} (hD : 1 ≤ D) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun u ↦ ((1 + Real.sqrt u) ^ (1 / (D : ℝ)) - 1) ^ 2) := by
  let F : ℝ → ℝ := fun x ↦ (1 + x) ^ (1 / (D : ℝ))
  have hp0 : 0 ≤ 1 / (D : ℝ) := by positivity
  have hp1 : 1 / (D : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hD) (by positivity)
  have hconc : ConcaveOn ℝ (Ici 0) F := ⟨convex_Ici 0, fun x hx y hy α β hα hβ hsum ↦ by
    dsimp only [F]; rw [show 1 + (α • x + β • y) = α • (1 + x) + β • (1 + y) by
      simp only [smul_eq_mul]; linear_combination hsum.symm]
    exact (Real.concaveOn_rpow hp0 hp1).2 (mem_Ici.mpr (by linarith [mem_Ici.mp hx]))
      (mem_Ici.mpr (by linarith [mem_Ici.mp hy])) hα hβ hsum⟩
  simpa [F] using concaveOn_sq_sub_zero_comp_sqrt (fun x hx y _ hxy ↦
    Real.rpow_le_rpow (by linarith [mem_Ici.mp hx]) (by linarith) hp0) hconc

/-- For every `D : ℕ`, `u ↦ ((1 + √u) ^ (1 / D) - 1) ^ 2` is monotone on `[0, ∞)`. -/
theorem monotoneOn_sq_one_add_sqrt_rpow_inv_sub_one (D : ℕ) :
    MonotoneOn (fun u ↦ ((1 + Real.sqrt u) ^ (1 / (D : ℝ)) - 1) ^ 2) (Ici (0 : ℝ)) := by
  let F : ℝ → ℝ := fun x ↦ (1 + x) ^ (1 / (D : ℝ))
  simpa [F] using monotoneOn_sq_sub_zero_comp_sqrt (F := F) fun x hx y _ hxy ↦
    Real.rpow_le_rpow (by linarith [mem_Ici.mp hx]) (by linarith) (by positivity)

end SqrtSquareConcavity

/-! ### 4. Inverse-Function $L^1$-Isometry and Sub-Density Inequality -/

section InverseL1Isometry

private lemma continuousOn_inv_of_strictMonoOn {f fInv : ℝ → ℝ} {a b c d : ℝ}
    (hf_mono : StrictMonoOn f (Icc a b)) (hf_cont : ContinuousOn f (Icc a b))
    (hf_maps : MapsTo f (Icc a b) (Icc c d)) (hfInv_maps : MapsTo fInv (Icc c d) (Icc a b))
    (hf_rinv : RightInvOn fInv f (Icc c d)) : ContinuousOn fInv (Icc c d) := by
  have himg : f '' Icc a b = Icc c d := Subset.antisymm hf_maps.image_subset fun y hy ↦
    ⟨fInv y, hfInv_maps hy, hf_rinv hy⟩
  refine (himg ▸ hf_cont.continuousOn_invFunOn_image_of_isCompact isCompact_Icc Subset.rfl
    hf_mono.injOn (by simp)).congr fun y hy ↦ ?_
  have hmem : ∃ x ∈ Icc a b, f x = y := ⟨fInv y, hfInv_maps hy, hf_rinv hy⟩
  exact hf_mono.injOn (hfInv_maps hy) (Function.invFunOn_mem hmem)
    ((hf_rinv hy).trans (Function.invFunOn_eq hmem).symm)

private lemma lintegral_Icc_indicator_between {u v c d : ℝ} (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) :
    (∫⁻ y in Icc c d, ({q : (ℝ × ℝ) × ℝ |
      (q.1.2 < q.2 ∧ q.2 < q.1.1) ∨ (q.1.1 < q.2 ∧ q.2 < q.1.2)}).indicator 1 ((u, v), y)) =
      ENNReal.ofReal |u - v| := by
  have hset : {y ∈ Icc c d | (v < y ∧ y < u) ∨ (u < y ∧ y < v)} = Ioo (min u v) (max u v) := by
    rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv]; ext y
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨_, _⟩ ↦ by linarith) id,
        fun hy ↦ ⟨⟨hu.1.trans hy.1.le, hy.2.le.trans hv.2⟩, Or.inr hy⟩⟩
    · rw [min_eq_right hvu, max_eq_left hvu]; ext y
      exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun ⟨_, _⟩ ↦ by linarith),
        fun hy ↦ ⟨⟨hv.1.trans hy.1.le, hy.2.le.trans hu.2⟩, Or.inl hy⟩⟩
  rw [← lintegral_indicator measurableSet_Icc,
    show (Icc c d).indicator _ = (Ioo (min u v) (max u v)).indicator 1 by
      funext y; by_cases hy : y ∈ Icc c d
      · rw [Set.indicator_of_mem hy, ← hset]
        simp only [Set.indicator_apply, Pi.one_apply, mem_ofPred_eq, hy, true_and]
      · rw [Set.indicator_of_notMem hy,
          Set.indicator_of_notMem (by rw [← hset]; exact fun h ↦ hy h.1)],
    lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, max_sub_min_eq_abs, abs_sub_comm]

/-- Inverse-function $L^1$-isometry for strictly increasing continuous functions mapping `[a, b]`
onto `[c, d]`. -/
theorem setIntegral_Icc_abs_sub_eq_inv_of_strictMonoOn {f g fInv gInv : ℝ → ℝ} {a b c d : ℝ}
    (hf_mono : StrictMonoOn f (Icc a b)) (hg_mono : StrictMonoOn g (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_maps : MapsTo f (Icc a b) (Icc c d)) (hg_maps : MapsTo g (Icc a b) (Icc c d))
    (hfInv_maps : MapsTo fInv (Icc c d) (Icc a b)) (hgInv_maps : MapsTo gInv (Icc c d) (Icc a b))
    (hf_rinv : RightInvOn fInv f (Icc c d)) (hg_rinv : RightInvOn gInv g (Icc c d)) :
    ∫ x in Icc a b, |f x - g x| = ∫ y in Icc c d, |fInv y - gInv y| := by
  let S : Set ((ℝ × ℝ) × ℝ) := {q | (q.1.2 < q.2 ∧ q.2 < q.1.1) ∨ (q.1.1 < q.2 ∧ q.2 < q.1.2)}
  have hS : IsOpen S :=
    ((isOpen_lt (continuous_snd.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_fst.comp continuous_fst))).union
    ((isOpen_lt (continuous_fst.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_snd.comp continuous_fst)))
  let F : ℝ × ℝ → ℝ≥0∞ := S.indicator 1 ∘ fun p ↦ ((f p.1, g p.1), p.2)
  have hFm : AEMeasurable F ((volume.prod volume).restrict (Icc a b ×ˢ Icc c d)) :=
    (measurable_const.indicator hS.measurableSet).comp_aemeasurable
      ((((hf_cont.comp continuousOn_fst mapsTo_fst_prod).prodMk
        (hg_cont.comp continuousOn_fst mapsTo_fst_prod)).prodMk continuousOn_snd).aemeasurable
        (measurableSet_Icc.prod measurableSet_Icc))
  have hton := (MeasureTheory.setLIntegral_prod F hFm).symm.trans
    (MeasureTheory.setLIntegral_prod_symm F hFm)
  have hlhs : (∫⁻ x in Icc a b, ∫⁻ y in Icc c d, F (x, y)) =
      ∫⁻ x in Icc a b, ENNReal.ofReal |f x - g x| :=
    setLIntegral_congr_fun measurableSet_Icc fun x hx ↦
      lintegral_Icc_indicator_between (hf_maps hx) (hg_maps hx)
  have hrhs : (∫⁻ y in Icc c d, ∫⁻ x in Icc a b, F (x, y)) =
      ∫⁻ y in Icc c d, ENNReal.ofReal |fInv y - gInv y| :=
    setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [setLIntegral_congr_fun measurableSet_Icc
        (g := fun x ↦ S.indicator 1 ((gInv y, fInv y), x)) fun x hx ↦ by
          have h1 : y < f x ↔ fInv y < x := by
            have h := hf_mono.lt_iff_lt (hfInv_maps hy) hx; rwa [hf_rinv hy] at h
          have h2 : g x < y ↔ x < gInv y := by
            have h := hg_mono.lt_iff_lt hx (hgInv_maps hy); rwa [hg_rinv hy] at h
          have h3 : f x < y ↔ x < fInv y := by
            have h := hf_mono.lt_iff_lt hx (hfInv_maps hy); rwa [hf_rinv hy] at h
          have h4 : y < g x ↔ gInv y < x := by
            have h := hg_mono.lt_iff_lt (hgInv_maps hy) hx; rwa [hg_rinv hy] at h
          simp only [F, Function.comp_apply, S, Set.indicator_apply, Pi.one_apply, mem_ofPred_eq,
            h1, h2, h3, h4, and_comm],
        lintegral_Icc_indicator_between (hgInv_maps hy) (hfInv_maps hy), abs_sub_comm]
  rw [hlhs, hrhs] at hton
  have hm1 : AEStronglyMeasurable (fun x ↦ |f x - g x|) (volume.restrict (Icc a b)) :=
    (hf_cont.sub hg_cont).abs.aestronglyMeasurable measurableSet_Icc
  have hm2 : AEStronglyMeasurable (fun y ↦ |fInv y - gInv y|) (volume.restrict (Icc c d)) :=
    ((continuousOn_inv_of_strictMonoOn hf_mono hf_cont hf_maps hfInv_maps hf_rinv).sub
      (continuousOn_inv_of_strictMonoOn hg_mono hg_cont hg_maps hgInv_maps
        hg_rinv)).abs.aestronglyMeasurable measurableSet_Icc
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hm1,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _) hm2, hton]

/-- Inverse-function $L^1$-isometry for strictly decreasing continuous functions mapping `[a, b]`
onto `[c, d]`. -/
theorem setIntegral_Icc_abs_sub_eq_inv_of_strictAntiOn {f g fInv gInv : ℝ → ℝ} {a b c d : ℝ}
    (hf_anti : StrictAntiOn f (Icc a b)) (hg_anti : StrictAntiOn g (Icc a b))
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_maps : MapsTo f (Icc a b) (Icc c d)) (hg_maps : MapsTo g (Icc a b) (Icc c d))
    (hfInv_maps : MapsTo fInv (Icc c d) (Icc a b)) (hgInv_maps : MapsTo gInv (Icc c d) (Icc a b))
    (hf_rinv : RightInvOn fInv f (Icc c d)) (hg_rinv : RightInvOn gInv g (Icc c d)) :
    ∫ x in Icc a b, |f x - g x| = ∫ y in Icc c d, |fInv y - gInv y| := by
  have href : MapsTo (fun t : ℝ ↦ a + b - t) (Icc a b) (Icc a b) := fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := setIntegral_Icc_abs_sub_eq_inv_of_strictMonoOn
    (f := fun t ↦ f (a + b - t)) (g := fun t ↦ g (a + b - t))
    (fInv := fun y ↦ a + b - fInv y) (gInv := fun y ↦ a + b - gInv y)
    (fun _ hu _ hv _ ↦ hf_anti (href hv) (href hu) (by linarith))
    (fun _ hu _ hv _ ↦ hg_anti (href hv) (href hu) (by linarith))
    (hf_cont.comp (continuous_const.sub continuous_id).continuousOn href)
    (hg_cont.comp (continuous_const.sub continuous_id).continuousOn href)
    (hf_maps.comp href) (hg_maps.comp href) (href.comp hfInv_maps) (href.comp hgInv_maps)
    (fun y hy ↦ by dsimp only; rw [sub_sub_cancel, hf_rinv hy])
    (fun y hy ↦ by dsimp only; rw [sub_sub_cancel, hg_rinv hy])
  have hlhs : (∫ x in Icc a b, |f (a + b - x) - g (a + b - x)|) = ∫ x in Icc a b, |f x - g x| := by
    rcases le_or_gt a b with hab | hba
    · rw [setIntegral_Icc_eq_intervalIntegral hab, setIntegral_Icc_eq_intervalIntegral hab]
      simpa [show a + b - b = a by ring, show a + b - a = b by ring] using
        intervalIntegral.integral_comp_sub_left (fun x ↦ |f x - g x|) (a + b) (a := a) (b := b)
    · simp [Icc_eq_empty_of_lt hba]
  rw [← hlhs, h1]; exact setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by
    rw [show (a + b - fInv y) - (a + b - gInv y) = -(fInv y - gInv y) by ring, abs_neg]

/-- Layer-cake identity for a continuous, strictly decreasing, nonnegative function on `[0, b]`:
`∫ y in Icc (f b) (f 0), fInv y + b * f b = ∫ x in Icc 0 b, f x`. -/
theorem setIntegral_Icc_inv_eq_sub_mul_of_strictAntiOn {f fInv : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf_anti : StrictAntiOn f (Icc 0 b)) (hf_cont : ContinuousOn f (Icc 0 b))
    (hf_nn : ∀ x ∈ Icc 0 b, 0 ≤ f x) (hfInv_maps : MapsTo fInv (Icc (f b) (f 0)) (Icc 0 b))
    (hf_rinv : RightInvOn fInv f (Icc (f b) (f 0))) :
    (∫ y in Icc (f b) (f 0), fInv y) + b * f b = ∫ x in Icc 0 b, f x := by
  have hfb_le := hf_anti.antitoneOn ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  have hfb_nn := hf_nn b ⟨hb, le_rfl⟩
  rcases eq_or_lt_of_le hb with rfl | _; · simp
  let F : ℝ × ℝ → ℝ≥0∞ := ({q : ℝ × ℝ | q.2 < q.1}).indicator 1 ∘ fun p : ℝ × ℝ ↦ (f p.1, p.2)
  have hFm : AEMeasurable F ((volume.prod volume).restrict (Icc 0 b ×ˢ Icc 0 (f 0))) :=
    (measurable_const.indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet).comp_aemeasurable
      (((hf_cont.comp continuousOn_fst mapsTo_fst_prod).prodMk continuousOn_snd).aemeasurable
        (measurableSet_Icc.prod measurableSet_Icc))
  have hton := (MeasureTheory.setLIntegral_prod F hFm).symm.trans
    (MeasureTheory.setLIntegral_prod_symm F hFm)
  have hdisj : Disjoint (Ico 0 (f b)) (Icc (f b) (f 0)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
  have hlhs : (∫⁻ x in Icc 0 b, ∫⁻ y in Icc 0 (f 0), F (x, y)) =
      ∫⁻ x in Icc 0 b, ENNReal.ofReal (f x) :=
    setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ by
      have hfx := hf_anti.antitoneOn ⟨le_rfl, hb⟩ hx hx.1
      rw [← lintegral_indicator measurableSet_Icc,
        show (Icc 0 (f 0)).indicator (fun y ↦ F (x, y)) = (Ico 0 (f x)).indicator 1 by
          funext y; by_cases hy0 : 0 ≤ y
          · by_cases hyx : y < f x <;> simp [F, hy0, hyx, fun h : y < f x ↦ h.le.trans hfx]
          · simp [F, hy0],
        lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_zero]
  have hpart2 : (∫⁻ y in Icc (f b) (f 0), ∫⁻ x in Icc 0 b, F (x, y)) =
      ∫⁻ y in Icc (f b) (f 0), ENNReal.ofReal (fInv y) :=
    setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [← lintegral_indicator measurableSet_Icc,
        show (Icc 0 b).indicator (fun x ↦ F (x, y)) = (Ico 0 (fInv y)).indicator 1 by
          funext x; by_cases hx0 : 0 ≤ x
          · by_cases hxb : x ≤ b
            · have hiff : y < f x ↔ x < fInv y := by
                have h := hf_anti.lt_iff_gt (hfInv_maps hy) ⟨hx0, hxb⟩; rwa [hf_rinv hy] at h
              by_cases hxlt : x < fInv y <;> simp [F, hx0, hxb, hxlt, hiff]
            · simp [F, hx0, hxb, show ¬ x < fInv y by linarith [(hfInv_maps hy).2]]
          · simp [F, hx0],
        lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_zero]
  rw [hlhs, ← Ico_union_Icc_eq_Icc hfb_nn hfb_le, Measure.restrict_union hdisj measurableSet_Icc,
    lintegral_add_measure, hpart2,
    setLIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ ENNReal.ofReal b) fun y hy ↦ by
      rw [← lintegral_indicator measurableSet_Icc,
        show (Icc 0 b).indicator (fun x ↦ F (x, y)) = (Icc 0 b).indicator 1 by
          funext x; by_cases hx : x ∈ Icc 0 b
          · simp [F, hx, hy.2.trans_le (hf_anti.antitoneOn hx ⟨hb, le_rfl⟩ hx.2)]
          · simp [F, hx],
        lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero],
    setLIntegral_const, Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul hb] at hton
  have hfin : ∫⁻ y in Icc (f b) (f 0), ENNReal.ofReal (fInv y) ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (setLIntegral_mono_ae' measurableSet_Icc
      (ae_of_all _ fun y hy ↦ ENNReal.ofReal_le_ofReal (hfInv_maps hy).2))
  have hfInv_c : ContinuousOn fInv (Icc (f b) (f 0)) := by
    have href : MapsTo (fun t : ℝ ↦ b - t) (Icc 0 b) (Icc 0 b) := fun _ ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ((continuousOn_const (c := b)).sub (continuousOn_inv_of_strictMonoOn
      (f := fun t ↦ f (b - t)) (fInv := fun y ↦ b - fInv y)
      (fun _ hu _ hv _ ↦ hf_anti (href hv) (href hu) (by linarith))
      (hf_cont.comp (continuous_const.sub continuous_id).continuousOn href)
      (fun _ ht ↦ ⟨hf_anti.antitoneOn (href ht) ⟨hb, le_rfl⟩ (href ht).2,
        hf_anti.antitoneOn ⟨le_rfl, hb⟩ (href ht) (href ht).1⟩)
      (href.comp hfInv_maps) (fun y hy ↦ by dsimp only; rw [sub_sub_cancel, hf_rinv hy]))).congr
      fun _ _ ↦ by simp
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ (hfInv_maps hy).1)
      (hfInv_c.aestronglyMeasurable measurableSet_Icc),
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc hf_nn)
      (hf_cont.aestronglyMeasurable measurableSet_Icc),
    hton, ENNReal.toReal_add ENNReal.ofReal_ne_top hfin,
    ENNReal.toReal_ofReal (mul_nonneg hb hfb_nn), add_comm]

/-- Sub-density inequality for a continuous, strictly decreasing, nonnegative function on
`[0, b]`: `∫ y in Icc (f b) (f 0), fInv y ≤ ∫ x in Icc 0 b, f x`. -/
theorem setIntegral_Icc_inv_le_of_strictAntiOn {f fInv : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf_anti : StrictAntiOn f (Icc 0 b)) (hf_cont : ContinuousOn f (Icc 0 b))
    (hf_nn : ∀ x ∈ Icc 0 b, 0 ≤ f x) (hfInv_maps : MapsTo fInv (Icc (f b) (f 0)) (Icc 0 b))
    (hf_rinv : RightInvOn fInv f (Icc (f b) (f 0))) :
    ∫ y in Icc (f b) (f 0), fInv y ≤ ∫ x in Icc 0 b, f x := by
  linarith [setIntegral_Icc_inv_eq_sub_mul_of_strictAntiOn hb hf_anti hf_cont hf_nn hfInv_maps
    hf_rinv, mul_nonneg hb (hf_nn b ⟨hb, le_rfl⟩)]

end InverseL1Isometry

end Convex

end
