/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BanachStrongConvex
public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.Convex.WeightedInverse
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Smooth Strongly-Convex Bilevel Problems and Lower-Level Minimizers

Product-$L^2$ Lipschitz continuity, smooth strongly-convex unconstrained bilevel problems in
Hilbert spaces, unique lower-level minimizers, canonical unconstrained bilevel program embedding,
and implicit hypergradient definitions under standard Lean axioms.

## Main declarations

- `Optimization.Bilevel.IsProdL2Lipschitz`, `isProdL2Lipschitz_def`, `isProdL2Lipschitz_iff`,
  `IsProdL2Lipschitz.nonneg`, `norm_le`, `norm_sq_le`, `lipschitz_fst`, `lipschitz_snd`,
  `continuous`, `mono`, `avg`, `isProdL2Lipschitz_prod_iff`, `prod_norm_sq_add_le`, `prod_fst`,
  `prod_snd`.
- `Optimization.Bilevel.strongConvexOn_avg`, `IsSmoothStronglyConvexBilevel`,
  `isSmoothStronglyConvexBilevel_avg`, `toBilevelProgram`.
- `Optimization.Bilevel.lowerArgmin`, `adjointArgmin`, `hyperobjective`,
  `implicitHypergradient`, `hasLipschitzGrad_lowerObj`, `existsUnique_lowerMinimizer`,
  `lowerArgmin_isMinOn`, `eq_lowerArgmin_of_isMinOn`, `reactionSet_toBilevelProgram_eq_singleton`,
  `lowerGradY_lowerArgmin_eq_zero`, `eq_lowerArgmin_iff_lowerGradY_eq_zero`.
-/

public section

namespace Optimization.Bilevel

section ProductL2Lipschitz

variable {Ex Ey W : Type*}
  [SeminormedAddCommGroup Ex] [SeminormedAddCommGroup Ey] [SeminormedAddCommGroup W]

/-- Product-$L^2$ Lipschitz continuity of a bivariate map `h : Ex → Ey → W` with constant `L`. -/
def IsProdL2Lipschitz (L : ℝ) (h : Ex → Ey → W) : Prop :=
  0 ≤ L ∧ ∀ x₁ x₂ y₁ y₂,
    ‖h x₁ y₁ - h x₂ y₂‖ ≤ L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)

/-- Unfolding identity for `IsProdL2Lipschitz`. -/
theorem isProdL2Lipschitz_def (L : ℝ) (h : Ex → Ey → W) :
    IsProdL2Lipschitz L h =
      (0 ≤ L ∧ ∀ x₁ x₂ y₁ y₂,
        ‖h x₁ y₁ - h x₂ y₂‖ ≤ L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) := by
  rfl

/-- Characterization of `IsProdL2Lipschitz`. -/
@[simp, grind =]
theorem isProdL2Lipschitz_iff {L : ℝ} {h : Ex → Ey → W} :
    IsProdL2Lipschitz L h ↔
      0 ≤ L ∧ ∀ x₁ x₂ y₁ y₂,
        ‖h x₁ y₁ - h x₂ y₂‖ ≤ L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
  Iff.rfl

namespace IsProdL2Lipschitz

/-- Nonnegativity of the product-$L^2$ Lipschitz constant. -/
theorem nonneg {L : ℝ} {h : Ex → Ey → W} (hh : IsProdL2Lipschitz L h) : 0 ≤ L :=
  hh.1

/-- Product-$L^2$ norm bound at any pair of points. -/
theorem norm_le {L : ℝ} {h : Ex → Ey → W} (hh : IsProdL2Lipschitz L h)
    (x₁ x₂ : Ex) (y₁ y₂ : Ey) :
    ‖h x₁ y₁ - h x₂ y₂‖ ≤ L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
  hh.2 x₁ x₂ y₁ y₂

/-- Squared product-$L^2$ norm bound at any pair of points. -/
theorem norm_sq_le {L : ℝ} {h : Ex → Ey → W} (hh : IsProdL2Lipschitz L h)
    (x₁ x₂ : Ex) (y₁ y₂ : Ey) :
    ‖h x₁ y₁ - h x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have h1 := hh.norm_le x₁ x₂ y₁ y₂
  have hnonneg : 0 ≤ ‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2 := by positivity
  have hsq :
      ‖h x₁ y₁ - h x₂ y₂‖ ^ 2 ≤ (L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (h x₁ y₁ - h x₂ y₂)]) h1
  rwa [mul_pow, Real.sq_sqrt hnonneg] at hsq

/-- Lipschitz bound in the first argument with the second fixed. -/
theorem lipschitz_fst {L : ℝ} {h : Ex → Ey → W} (hh : IsProdL2Lipschitz L h)
    (x₁ x₂ : Ex) (y : Ey) : ‖h x₁ y - h x₂ y‖ ≤ L * ‖x₁ - x₂‖ := by
  have h1 := hh.norm_le x₁ x₂ y y
  simpa [Real.sqrt_sq (norm_nonneg (x₁ - x₂))] using h1

/-- Lipschitz bound in the second argument with the first fixed. -/
theorem lipschitz_snd {L : ℝ} {h : Ex → Ey → W} (hh : IsProdL2Lipschitz L h)
    (x : Ex) (y₁ y₂ : Ey) : ‖h x y₁ - h x y₂‖ ≤ L * ‖y₁ - y₂‖ := by
  have h1 := hh.norm_le x x y₁ y₂
  simpa [Real.sqrt_sq (norm_nonneg (y₁ - y₂))] using h1

/-- Joint continuity of a product-$L^2$ Lipschitz map on `Ex × Ey`. -/
theorem continuous {L : ℝ} {h : Ex → Ey → W} (hh : IsProdL2Lipschitz L h) :
    Continuous (Function.uncurry h) := by
  have hL2 : 0 ≤ 2 * L := mul_nonneg (by norm_num) hh.nonneg
  refine (LipschitzWith.of_dist_le_mul (K := ⟨2 * L, hL2⟩) fun p q ↦ ?_).continuous
  rw [dist_eq_norm, Function.uncurry_apply_pair, Function.uncurry_apply_pair]
  have hsqrt :
      Real.sqrt (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) ≤ 2 * dist p q := by
    have hp1 : ‖p.1 - q.1‖ ≤ dist p q := by
      simpa [dist_eq_norm] using norm_fst_le (p - q)
    have hp2 : ‖p.2 - q.2‖ ≤ dist p q := by
      simpa [dist_eq_norm] using norm_snd_le (p - q)
    have hp1sq : ‖p.1 - q.1‖ ^ 2 ≤ (dist p q) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (p.1 - q.1)]) hp1
    have hp2sq : ‖p.2 - q.2‖ ^ 2 ≤ (dist p q) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (p.2 - q.2)]) hp2
    have hsq : ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 ≤ (2 * dist p q) ^ 2 := by
      have hd : 0 ≤ dist p q := dist_nonneg
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  calc
    ‖h p.1 p.2 - h q.1 q.2‖
      ≤ L * Real.sqrt (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) := hh.norm_le p.1 q.1 p.2 q.2
    _ ≤ L * (2 * dist p q) := mul_le_mul_of_nonneg_left hsqrt hh.nonneg
    _ = (2 * L) * dist p q := by ring

/-- Monotonicity of `IsProdL2Lipschitz` with respect to the Lipschitz constant. -/
theorem mono {L L' : ℝ} {h : Ex → Ey → W} (hh : IsProdL2Lipschitz L h) (hLL' : L ≤ L') :
    IsProdL2Lipschitz L' h := by
  refine ⟨hh.nonneg.trans hLL', fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  exact (hh.norm_le x₁ x₂ y₁ y₂).trans (mul_le_mul_of_nonneg_right hLL' (Real.sqrt_nonneg _))

/-- Closure of `IsProdL2Lipschitz` under finite nonempty averages with a uniform constant. -/
theorem avg {ι : Type*} [Fintype ι] [Nonempty ι] [NormedSpace ℝ W] {L : ℝ}
    {h : ι → Ex → Ey → W} (hh : ∀ i, IsProdL2Lipschitz L (h i)) :
    IsProdL2Lipschitz L (fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, h i x y) := by
  have hL : 0 ≤ L := (hh (Classical.arbitrary ι)).nonneg
  refine ⟨hL, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsub :
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, h i x₁ y₁ - (Fintype.card ι : ℝ)⁻¹ • ∑ i, h i x₂ y₂ =
        (Fintype.card ι : ℝ)⁻¹ • ∑ i, (h i x₁ y₁ - h i x₂ y₂) := by
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard.le)]
  calc
    (Fintype.card ι : ℝ)⁻¹ * ‖∑ i, (h i x₁ y₁ - h i x₂ y₂)‖
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖h i x₁ y₁ - h i x₂ y₂‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ *
          ∑ _i : ι, L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcard.le)
        exact Finset.sum_le_sum fun i _ ↦ (hh i).norm_le x₁ x₂ y₁ y₂
    _ = L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard.ne', one_mul]

end IsProdL2Lipschitz

/-- Equivalence characterizing `IsProdL2Lipschitz` for `WithLp 2`-paired bivariate maps. -/
theorem isProdL2Lipschitz_prod_iff {W₁ W₂ : Type*}
    [SeminormedAddCommGroup W₁] [SeminormedAddCommGroup W₂]
    {L : ℝ} {fx : Ex → Ey → W₁} {fy : Ex → Ey → W₂} :
    IsProdL2Lipschitz L (fun x y ↦ WithLp.toLp 2 (fx x y, fy x y)) ↔
      0 ≤ L ∧ ∀ x₁ x₂ y₁ y₂,
        ‖fx x₁ y₁ - fx x₂ y₂‖ ^ 2 + ‖fy x₁ y₁ - fy x₂ y₂‖ ^ 2 ≤
          L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  constructor
  · intro hh
    refine ⟨hh.nonneg, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    have hsq := hh.norm_sq_le x₁ x₂ y₁ y₂
    have hnorm :
        ‖WithLp.toLp 2 (fx x₁ y₁, fy x₁ y₁) - WithLp.toLp 2 (fx x₂ y₂, fy x₂ y₂)‖ =
          Real.sqrt (‖fx x₁ y₁ - fx x₂ y₂‖ ^ 2 + ‖fy x₁ y₁ - fy x₂ y₂‖ ^ 2) := by
      rw [← WithLp.toLp_sub]
      simpa using WithLp.prod_norm_eq_of_L2
        (WithLp.toLp 2 (fx x₁ y₁ - fx x₂ y₂, fy x₁ y₁ - fy x₂ y₂))
    rw [hnorm, Real.sq_sqrt (by positivity)] at hsq
    exact hsq
  · rintro ⟨hL, hle⟩
    refine ⟨hL, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    have hnorm :
        ‖WithLp.toLp 2 (fx x₁ y₁, fy x₁ y₁) - WithLp.toLp 2 (fx x₂ y₂, fy x₂ y₂)‖ =
          Real.sqrt (‖fx x₁ y₁ - fx x₂ y₂‖ ^ 2 + ‖fy x₁ y₁ - fy x₂ y₂‖ ^ 2) := by
      rw [← WithLp.toLp_sub]
      simpa using WithLp.prod_norm_eq_of_L2
        (WithLp.toLp 2 (fx x₁ y₁ - fx x₂ y₂, fy x₁ y₁ - fy x₂ y₂))
    rw [hnorm]
    have h1 := hle x₁ x₂ y₁ y₂
    rw [← Real.sqrt_sq hL, ← Real.sqrt_mul (sq_nonneg L) _]
    exact Real.sqrt_le_sqrt h1

namespace IsProdL2Lipschitz

/-- Squared sum bound for the components of a `WithLp 2`-paired product-$L^2$ Lipschitz map. -/
theorem prod_norm_sq_add_le {W₁ W₂ : Type*}
    [SeminormedAddCommGroup W₁] [SeminormedAddCommGroup W₂]
    {L : ℝ} {fx : Ex → Ey → W₁} {fy : Ex → Ey → W₂}
    (hh : IsProdL2Lipschitz L (fun x y ↦ WithLp.toLp 2 (fx x y, fy x y)))
    (x₁ x₂ : Ex) (y₁ y₂ : Ey) :
    ‖fx x₁ y₁ - fx x₂ y₂‖ ^ 2 + ‖fy x₁ y₁ - fy x₂ y₂‖ ^ 2 ≤
      L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
  (isProdL2Lipschitz_prod_iff.mp hh).2 x₁ x₂ y₁ y₂

/-- First component of a `WithLp 2`-paired product-$L^2$ Lipschitz map is product-$L^2$
Lipschitz. -/
theorem prod_fst {W₁ W₂ : Type*}
    [SeminormedAddCommGroup W₁] [SeminormedAddCommGroup W₂]
    {L : ℝ} {fx : Ex → Ey → W₁} {fy : Ex → Ey → W₂}
    (hh : IsProdL2Lipschitz L (fun x y ↦ WithLp.toLp 2 (fx x y, fy x y))) :
    IsProdL2Lipschitz L fx := by
  refine ⟨hh.nonneg, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  have h1 : ‖fx x₁ y₁ - fx x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
    have hadd := hh.prod_norm_sq_add_le x₁ x₂ y₁ y₂
    linarith [sq_nonneg ‖fy x₁ y₁ - fy x₂ y₂‖]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hh.nonneg,
    ← Real.sqrt_mul (sq_nonneg L) _]
  exact Real.sqrt_le_sqrt h1

/-- Second component of a `WithLp 2`-paired product-$L^2$ Lipschitz map is product-$L^2$
Lipschitz. -/
theorem prod_snd {W₁ W₂ : Type*}
    [SeminormedAddCommGroup W₁] [SeminormedAddCommGroup W₂]
    {L : ℝ} {fx : Ex → Ey → W₁} {fy : Ex → Ey → W₂}
    (hh : IsProdL2Lipschitz L (fun x y ↦ WithLp.toLp 2 (fx x y, fy x y))) :
    IsProdL2Lipschitz L fy := by
  refine ⟨hh.nonneg, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  have h1 : ‖fy x₁ y₁ - fy x₂ y₂‖ ^ 2 ≤ L ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
    have hadd := hh.prod_norm_sq_add_le x₁ x₂ y₁ y₂
    linarith [sq_nonneg ‖fx x₁ y₁ - fx x₂ y₂‖]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hh.nonneg,
    ← Real.sqrt_mul (sq_nonneg L) _]
  exact Real.sqrt_le_sqrt h1

end IsProdL2Lipschitz

end ProductL2Lipschitz

section BilevelStructure

/-- Strong convexity on a convex set is closed under finite nonempty averages with a common
modulus. -/
theorem strongConvexOn_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] [Nonempty ι] {s : Set E} {m : ℝ} {f : ι → E → ℝ}
    (hf : ∀ i, StrongConvexOn s m (f i)) :
    StrongConvexOn s m (fun x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i x) := by
  have hconv_s : Convex ℝ s := (hf (Classical.arbitrary ι)).1
  refine ⟨hconv_s, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum :
      ∑ i : ι, f i (a • x + b • y) ≤
        ∑ i : ι, (a • f i x + b • f i y - a * b * (m / 2 * ‖x - y‖ ^ 2)) :=
    Finset.sum_le_sum fun i _ ↦ (hf i).2 hx hy ha hb hab
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, smul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
  simp only [smul_eq_mul]
  rw [mul_sub, mul_add, ← Finset.mul_sum, ← Finset.mul_sum,
    ← mul_assoc (Fintype.card ι : ℝ)⁻¹ (Fintype.card ι : ℝ), inv_mul_cancel₀ hcard.ne',
    one_mul] at hmul
  linarith

section SmoothStronglyConvex

variable {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]

/-- Smooth strongly-convex unconstrained bilevel optimization problem on Hilbert spaces `Ex`
and `Ey`, with first- and second-order partial derivatives and product-$L^2$ Lipschitz moduli. -/
structure IsSmoothStronglyConvexBilevel
    (f g : Ex → Ey → ℝ) (fx gx : Ex → Ey → Ex) (fy gy : Ex → Ey → Ey)
    (gxy : Ex → Ey → Ey →L[ℝ] Ex) (gyy : Ex → Ey → Ey →L[ℝ] Ey)
    (C_f L_f L_g L_gxy L_gyy μ_g : ℝ) : Prop where
  /-- Nonnegativity of $C_f$. -/
  cf_nonneg : 0 ≤ C_f
  /-- Nonnegativity of $L_f$. -/
  lf_nonneg : 0 ≤ L_f
  /-- Positivity of $L_g$. -/
  lg_pos : 0 < L_g
  /-- Nonnegativity of $L_{g,xy}$. -/
  lgxy_nonneg : 0 ≤ L_gxy
  /-- Nonnegativity of $L_{g,yy}$. -/
  lgyy_nonneg : 0 ≤ L_gyy
  /-- Positivity of strong convexity modulus $\mu_g$. -/
  mug_pos : 0 < μ_g
  /-- Uniform $C_f$-Lipschitz continuity of $f(x, \cdot)$ in $y$. -/
  lip_f_snd : ∀ x y₁ y₂, |f x y₁ - f x y₂| ≤ C_f * ‖y₁ - y₂‖
  /-- Joint Fréchet differentiability of $f$ with gradient $(f_x, f_y)$. -/
  hasFDerivAt_f : ∀ x y, HasFDerivAt (Function.uncurry f)
    ((innerSL ℝ (fx x y)).comp (.fst ℝ Ex Ey) +
      (innerSL ℝ (fy x y)).comp (.snd ℝ Ex Ey)) (x, y)
  /-- Joint Fréchet differentiability of $g$ with gradient $(g_x, g_y)$. -/
  hasFDerivAt_g : ∀ x y, HasFDerivAt (Function.uncurry g)
    ((innerSL ℝ (gx x y)).comp (.fst ℝ Ex Ey) +
      (innerSL ℝ (gy x y)).comp (.snd ℝ Ex Ey)) (x, y)
  /-- Joint Fréchet differentiability of $g_y$ with derivative
  $g_{xy}^* \circ \mathrm{fst} + g_{yy} \circ \mathrm{snd}$. -/
  hasFDerivAt_gy : ∀ x y, HasFDerivAt (Function.uncurry gy)
    ((gxy x y).adjoint.comp (.fst ℝ Ex Ey) + (gyy x y).comp (.snd ℝ Ex Ey)) (x, y)
  /-- Self-adjointness of $g_{yy}(x, y)$. -/
  adjoint_gyy : ∀ x y, (gyy x y).adjoint = gyy x y
  /-- Product-$L^2$ Lipschitz continuity of $(f_x, f_y)$ with constant $L_f$. -/
  lip_grad_f : IsProdL2Lipschitz L_f (fun x y ↦ WithLp.toLp 2 (fx x y, fy x y))
  /-- Product-$L^2$ Lipschitz continuity of $(g_x, g_y)$ with constant $L_g$. -/
  lip_grad_g : IsProdL2Lipschitz L_g (fun x y ↦ WithLp.toLp 2 (gx x y, gy x y))
  /-- Product-$L^2$ Lipschitz continuity of $g_{xy}$ with constant $L_{g,xy}$. -/
  lip_gxy : IsProdL2Lipschitz L_gxy gxy
  /-- Product-$L^2$ Lipschitz continuity of $g_{yy}$ with constant $L_{g,yy}$. -/
  lip_gyy : IsProdL2Lipschitz L_gyy gyy
  /-- Uniform $\mu_g$-strong convexity of $g(x, \cdot)$ on $E_y$. -/
  strongConvex_g : ∀ x, StrongConvexOn Set.univ μ_g (g x)

/-- Closure of `IsSmoothStronglyConvexBilevel` under finite nonempty averages with identical
constants. -/
theorem isSmoothStronglyConvexBilevel_avg {ι : Type*} [Fintype ι] [Nonempty ι]
    {f g : ι → Ex → Ey → ℝ} {fx gx : ι → Ex → Ey → Ex} {fy gy : ι → Ex → Ey → Ey}
    {gxy : ι → Ex → Ey → Ey →L[ℝ] Ex} {gyy : ι → Ex → Ey → Ey →L[ℝ] Ey}
    {C_f L_f L_g L_gxy L_gyy μ_g : ℝ}
    (hb : ∀ i, IsSmoothStronglyConvexBilevel (f i) (g i) (fx i) (gx i) (fy i) (gy i)
      (gxy i) (gyy i) C_f L_f L_g L_gxy L_gyy μ_g) :
    IsSmoothStronglyConvexBilevel
      (fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i x y)
      (fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, g i x y)
      (fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, fx i x y)
      (fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, gx i x y)
      (fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, fy i x y)
      (fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, gy i x y)
      (fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, gxy i x y)
      (fun x y ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i, gyy i x y)
      C_f L_f L_g L_gxy L_gyy μ_g := by
  have h0 := hb (Classical.arbitrary ι)
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine
    { cf_nonneg := h0.cf_nonneg
      lf_nonneg := h0.lf_nonneg
      lg_pos := h0.lg_pos
      lgxy_nonneg := h0.lgxy_nonneg
      lgyy_nonneg := h0.lgyy_nonneg
      mug_pos := h0.mug_pos
      lip_f_snd := fun x y₁ y₂ ↦ ?_
      hasFDerivAt_f := fun x y ↦ ?_
      hasFDerivAt_g := fun x y ↦ ?_
      hasFDerivAt_gy := fun x y ↦ ?_
      adjoint_gyy := fun x y ↦ ?_
      lip_grad_f := ?_
      lip_grad_g := ?_
      lip_gxy := IsProdL2Lipschitz.avg fun i ↦ (hb i).lip_gxy
      lip_gyy := IsProdL2Lipschitz.avg fun i ↦ (hb i).lip_gyy
      strongConvex_g := fun x ↦ strongConvexOn_avg fun i ↦ (hb i).strongConvex_g x }
  · have hsub :
        (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i x y₁ - (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i x y₂ =
          (Fintype.card ι : ℝ)⁻¹ * ∑ i, (f i x y₁ - f i x y₂) := by
      simp only [smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hcard.le)]
    calc
      (Fintype.card ι : ℝ)⁻¹ * |∑ i, (f i x y₁ - f i x y₂)|
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, |f i x y₁ - f i x y₂| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, C_f * ‖y₁ - y₂‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ (hb i).lip_f_snd x y₁ y₂) (inv_nonneg.mpr hcard.le)
      _ = C_f * ‖y₁ - y₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard.ne', one_mul]
  · have hderiv :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hb i).hasFDerivAt_f x y).const_smul
        (Fintype.card ι : ℝ)⁻¹
    convert hderiv using 1
    · funext p
      simp [Function.uncurry]
    · apply ContinuousLinearMap.ext
      intro p
      simp [map_smul, map_sum, Finset.sum_add_distrib]
  · have hderiv :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hb i).hasFDerivAt_g x y).const_smul
        (Fintype.card ι : ℝ)⁻¹
    convert hderiv using 1
    · funext p
      simp [Function.uncurry]
    · apply ContinuousLinearMap.ext
      intro p
      simp [map_smul, map_sum, Finset.sum_add_distrib]
  · have hderiv :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hb i).hasFDerivAt_gy x y).const_smul
        (Fintype.card ι : ℝ)⁻¹
    convert hderiv using 1
    · funext p
      simp [Function.uncurry]
    · apply ContinuousLinearMap.ext
      intro p
      simp [map_smul, map_sum, Finset.sum_add_distrib, smul_add]
  · simp [map_smul, map_sum, fun i ↦ (hb i).adjoint_gyy x y]
  · convert IsProdL2Lipschitz.avg fun i ↦ (hb i).lip_grad_f using 2 with x
    funext y
    apply congrArg (WithLp.toLp 2)
    ext <;> simp [Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum]
  · convert IsProdL2Lipschitz.avg fun i ↦ (hb i).lip_grad_g using 2 with x
    funext y
    apply congrArg (WithLp.toLp 2)
    ext <;> simp [Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum]

end SmoothStronglyConvex

section Bridge

variable {Ex Ey : Type*}

/-- Canonical embedding of an unconstrained bilevel problem `(f, g)` into `BilevelProgram`. -/
def toBilevelProgram (f g : Ex → Ey → ℝ) : BilevelProgram Ex Ey Empty Empty where
  upperObj := f
  lowerObj := g
  upperCon := Empty.elim
  lowerCon := Empty.elim

/-- Unfolding identity for `toBilevelProgram`. -/
theorem toBilevelProgram_def (f g : Ex → Ey → ℝ) :
    toBilevelProgram f g =
      { upperObj := f, lowerObj := g, upperCon := Empty.elim, lowerCon := Empty.elim } := by
  rfl

/-- Upper objective of `toBilevelProgram`. -/
@[simp]
theorem toBilevelProgram_upperObj (f g : Ex → Ey → ℝ) :
    (toBilevelProgram f g).upperObj = f := by
  rfl

/-- Lower objective of `toBilevelProgram`. -/
@[simp]
theorem toBilevelProgram_lowerObj (f g : Ex → Ey → ℝ) :
    (toBilevelProgram f g).lowerObj = g := by
  rfl

/-- Lower-level feasibility is universal for `toBilevelProgram`. -/
@[simp]
theorem lowerFeasibleSet_toBilevelProgram (f g : Ex → Ey → ℝ) (x : Ex) :
    (toBilevelProgram f g).lowerFeasibleSet x = Set.univ := by
  ext y
  simp [BilevelProgram.mem_lowerFeasibleSet_iff, toBilevelProgram]

/-- Characterization of the reaction set of `toBilevelProgram` via `IsMinOn`. -/
theorem isMinOn_iff_mem_reactionSet_toBilevelProgram (f g : Ex → Ey → ℝ) (x : Ex) (y : Ey) :
    IsMinOn (g x) Set.univ y ↔ y ∈ (toBilevelProgram f g).reactionSet x := by
  rw [BilevelProgram.mem_reactionSet_iff_isMinOn, lowerFeasibleSet_toBilevelProgram]
  simp

end Bridge

end BilevelStructure

section LowerMinimizerAndHypergradient

section BilevelDefs

/-- Canonical choice of the lower-level minimizer `y*(x)` via `Classical.epsilon`. -/
noncomputable def lowerArgmin {Ex Ey : Type*} [Nonempty Ey] (g : Ex → Ey → ℝ) (x : Ex) : Ey :=
  Classical.epsilon (fun y ↦ IsMinOn (g x) Set.univ y)

/-- Unfolding identity for `lowerArgmin`. -/
theorem lowerArgmin_def {Ex Ey : Type*} [Nonempty Ey] (g : Ex → Ey → ℝ) :
    lowerArgmin g = fun x ↦ Classical.epsilon (fun y ↦ IsMinOn (g x) Set.univ y) := by
  rfl

/-- Pointwise evaluation identity for `lowerArgmin`. -/
theorem lowerArgmin_apply {Ex Ey : Type*} [Nonempty Ey] (g : Ex → Ey → ℝ) (x : Ex) :
    lowerArgmin g x = Classical.epsilon (fun y ↦ IsMinOn (g x) Set.univ y) := by
  rfl

/-- Adjoint vector `z*(x) = -(∇²_{yy} g(x, y*(x)))⁻¹ ∇_y f(x, y*(x))`. -/
noncomputable def adjointArgmin {Ex Ey : Type*} [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]
    (fy : Ex → Ey → Ey) (g : Ex → Ey → ℝ)
    (gyy : Ex → Ey → Ey →L[ℝ] Ey) (x : Ex) : Ey :=
  -Ring.inverse (gyy x (lowerArgmin g x)) (fy x (lowerArgmin g x))

/-- Unfolding identity for `adjointArgmin`. -/
theorem adjointArgmin_def {Ex Ey : Type*} [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]
    (fy : Ex → Ey → Ey) (g : Ex → Ey → ℝ) (gyy : Ex → Ey → Ey →L[ℝ] Ey) :
    adjointArgmin fy g gyy = fun x ↦
      -Ring.inverse (gyy x (lowerArgmin g x)) (fy x (lowerArgmin g x)) := by
  rfl

/-- Pointwise evaluation identity for `adjointArgmin`. -/
theorem adjointArgmin_apply {Ex Ey : Type*} [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]
    (fy : Ex → Ey → Ey) (g : Ex → Ey → ℝ) (gyy : Ex → Ey → Ey →L[ℝ] Ey) (x : Ex) :
    adjointArgmin fy g gyy x =
      -Ring.inverse (gyy x (lowerArgmin g x)) (fy x (lowerArgmin g x)) := by
  rfl

/-- Bilevel hyperobjective `Φ(x) = f(x, y*(x))`. -/
noncomputable def hyperobjective {Ex Ey : Type*} [Nonempty Ey]
    (f g : Ex → Ey → ℝ) (x : Ex) : ℝ :=
  f x (lowerArgmin g x)

/-- Unfolding identity for `hyperobjective`. -/
theorem hyperobjective_def {Ex Ey : Type*} [Nonempty Ey] (f g : Ex → Ey → ℝ) :
    hyperobjective f g = fun x ↦ f x (lowerArgmin g x) := by
  rfl

/-- Pointwise evaluation identity for `hyperobjective`. -/
theorem hyperobjective_apply {Ex Ey : Type*} [Nonempty Ey] (f g : Ex → Ey → ℝ) (x : Ex) :
    hyperobjective f g x = f x (lowerArgmin g x) := by
  rfl

/-- Implicit hypergradient `∇Φ(x) = ∇_x f(x, y*(x)) + ∇²_{xy} g(x, y*(x)) z*(x)`. -/
noncomputable def implicitHypergradient {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]
    (fx : Ex → Ey → Ex) (fy : Ex → Ey → Ey) (g : Ex → Ey → ℝ)
    (gxy : Ex → Ey → Ey →L[ℝ] Ex) (gyy : Ex → Ey → Ey →L[ℝ] Ey) (x : Ex) : Ex :=
  fx x (lowerArgmin g x) + gxy x (lowerArgmin g x) (adjointArgmin fy g gyy x)

/-- Unfolding identity for `implicitHypergradient`. -/
theorem implicitHypergradient_def {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]
    (fx : Ex → Ey → Ex) (fy : Ex → Ey → Ey) (g : Ex → Ey → ℝ)
    (gxy : Ex → Ey → Ey →L[ℝ] Ex) (gyy : Ex → Ey → Ey →L[ℝ] Ey) :
    implicitHypergradient fx fy g gxy gyy = fun x ↦
      fx x (lowerArgmin g x) + gxy x (lowerArgmin g x) (adjointArgmin fy g gyy x) := by
  rfl

/-- Pointwise evaluation identity for `implicitHypergradient`. -/
theorem implicitHypergradient_apply {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
    [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]
    (fx : Ex → Ey → Ex) (fy : Ex → Ey → Ey) (g : Ex → Ey → ℝ)
    (gxy : Ex → Ey → Ey →L[ℝ] Ex) (gyy : Ex → Ey → Ey →L[ℝ] Ey) (x : Ex) :
    implicitHypergradient fx fy g gxy gyy x =
      fx x (lowerArgmin g x) + gxy x (lowerArgmin g x) (adjointArgmin fy g gyy x) := by
  rfl

end BilevelDefs

variable {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  {f g : Ex → Ey → ℝ} {fx gx : Ex → Ey → Ex} {fy gy : Ex → Ey → Ey}
  {gxy : Ex → Ey → Ey →L[ℝ] Ex} {gyy : Ex → Ey → Ey →L[ℝ] Ey}
  {C_f L_f L_g L_gxy L_gyy μ_g : ℝ}

private theorem hasFDerivAt_lowerObj_snd
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    HasFDerivAt (g x) (innerSL ℝ (gy x y)) y := by
  have hcomp := (hb.hasFDerivAt_g x y).comp y (hasFDerivAt_prodMk_right x y)
  simpa [Function.comp_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.fst_comp_inr, ContinuousLinearMap.snd_comp_inr] using hcomp

/-- Smoothness (`HasLipschitzGrad`) of the lower-level objective in the lower variable `y`. -/
theorem hasLipschitzGrad_lowerObj
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) :
    TauCeti.HasLipschitzGrad L_g (g x) (gy x) := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hb.lg_pos.le, hasFDerivAt_lowerObj_snd hb x, ?_⟩
  exact fun y₁ y₂ ↦ hb.lip_grad_g.prod_snd.lipschitz_snd x y₁ y₂

/-- Existence and uniqueness of the unconstrained lower-level minimizer in a Hilbert space. -/
theorem existsUnique_lowerMinimizer
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) :
    ∃! y : Ey, IsMinOn (g x) Set.univ y := by
  have hhalf : 0 < μ_g / 2 := half_pos hb.mug_pos
  have hsc : StrongConvexOn Set.univ (2 * (μ_g / 2)) (g x) := by
    have heq : 2 * (μ_g / 2) = μ_g := mul_div_cancel₀ μ_g (by norm_num)
    rw [heq]
    exact hb.strongConvex_g x
  have hbc : ConvexAnalysis.IsBanachStronglyConvexWith (μ_g / 2) (fun y : Ey ↦ (g x y : EReal)) :=
    (ConvexAnalysis.isBanachStronglyConvexWith_coe_iff hhalf.le).2 hsc
  have hcont : Continuous (g x) :=
    continuous_iff_continuousAt.2 fun y ↦ (hasFDerivAt_lowerObj_snd hb x y).continuousAt
  have hlsc : LowerSemicontinuous (fun y : Ey ↦ (g x y : EReal)) :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hex := hbc.existsUnique_isMinOn hhalf hlsc isClosed_univ convex_univ
    ⟨0, Set.mem_univ _, EReal.coe_ne_top _⟩
  rcases hex with ⟨yStar, ⟨_, _, hmin⟩, huniq⟩
  refine ⟨yStar, ?_, ?_⟩
  · intro y _
    exact EReal.coe_le_coe_iff.mp (hmin y (Set.mem_univ y))
  · intro y hy
    refine huniq y ⟨Set.mem_univ y, EReal.coe_ne_top _, fun z _ ↦ ?_⟩
    exact EReal.coe_le_coe_iff.mpr (hy (Set.mem_univ z))

/-- Optimality of `lowerArgmin g x` for the lower-level problem at `x`. -/
theorem lowerArgmin_isMinOn
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) :
    IsMinOn (g x) Set.univ (lowerArgmin g x) := by
  rw [lowerArgmin_apply]
  exact Classical.epsilon_spec (existsUnique_lowerMinimizer hb x).exists

/-- Uniqueness characterization of `lowerArgmin g x` among global lower-level minimizers. -/
theorem eq_lowerArgmin_of_isMinOn
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    {x : Ex} {y : Ey} (hy : IsMinOn (g x) Set.univ y) :
    y = lowerArgmin g x :=
  (existsUnique_lowerMinimizer hb x).unique hy (lowerArgmin_isMinOn hb x)

/-- Under strong convexity, the reaction set of `toBilevelProgram f g` at `x` is the singleton
`{lowerArgmin g x}`. -/
theorem reactionSet_toBilevelProgram_eq_singleton
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) :
    (toBilevelProgram f g).reactionSet x = {lowerArgmin g x} := by
  ext y
  rw [← isMinOn_iff_mem_reactionSet_toBilevelProgram, Set.mem_singleton_iff]
  exact ⟨eq_lowerArgmin_of_isMinOn hb, fun h ↦ h ▸ lowerArgmin_isMinOn hb x⟩

/-- First-order stationarity of the lower-level minimizer `lowerArgmin g x`. -/
theorem lowerGradY_lowerArgmin_eq_zero
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) :
    gy x (lowerArgmin g x) = 0 :=
  (hasLipschitzGrad_lowerObj hb x).grad_eq_zero_of_isMin (lowerArgmin_isMinOn hb x)

/-- Equivalence between `y = lowerArgmin g x` and vanishing of the lower-level `y`-gradient. -/
theorem eq_lowerArgmin_iff_lowerGradY_eq_zero
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    y = lowerArgmin g x ↔ gy x y = 0 := by
  constructor
  · rintro rfl
    exact lowerGradY_lowerArgmin_eq_zero hb x
  · intro hzero
    refine eq_lowerArgmin_of_isMinOn hb fun z _ ↦ ?_
    have hsc := (hb.strongConvex_g x).add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_lowerObj_snd hb x y) z
    rw [hzero, inner_zero_left, add_zero] at hsc
    have hnonneg : 0 ≤ μ_g / 2 * ‖z - y‖ ^ 2 := by positivity [hb.mug_pos]
    exact le_trans (le_add_of_nonneg_right hnonneg) hsc

end LowerMinimizerAndHypergradient

end Optimization.Bilevel
