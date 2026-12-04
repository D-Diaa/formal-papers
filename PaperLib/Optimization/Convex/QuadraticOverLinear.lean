module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

/-!
# Quadratic-over-Linear Perspective Function and First-Order Tangent Minorant

Reusable convex-analytic foundations under standard Lean axioms for the scalar quadratic-over-linear
perspective function `(x, y) ↦ x ^ 2 / y` and its first-order supporting-tangent minorant used in
sequential convex approximation (SCA):

1. **Quadratic-over-linear perspective (`Optimization.quadraticOverLinear`)**:
   - Definition `Optimization.quadraticOverLinear` with unfolding lemmas
     `Optimization.quadraticOverLinear_def` and `Optimization.quadraticOverLinear_apply`, plus
     square-root identity `Optimization.quadraticOverLinear_sqrt_eq_div`.
   - Exact algebraic Jensen-gap identity `Optimization.quadraticOverLinear_convexity_gap`, strict
     Jensen inequality `Optimization.quadraticOverLinear_convexity_lt`, and joint convexity
     `Optimization.convexOn_quadraticOverLinear` on `{(x, y) | 0 < y}` as well as
     `Optimization.convexOn_quadraticOverLinear_pos` on `{(x, y) | 0 < x ∧ 0 < y}`.
2. **First-order tangent minorant and SCA superlevel convexity**:
   - Definition `Optimization.quadraticOverLinearMinorant` of the supporting linear minorant
     `(x, y) ↦ (2 * x₀ / y₀) * x - (x₀ / y₀) ^ 2 * y` at `(x₀, y₀)` with unfolding lemmas
     `Optimization.quadraticOverLinearMinorant_def` and
     `Optimization.quadraticOverLinearMinorant_apply`.
   - Exact nonnegative residual identity `Optimization.quadraticOverLinear_sub_minorant`, global
     lower bound `Optimization.quadraticOverLinearMinorant_le`, strict lower bound
     `Optimization.quadraticOverLinearMinorant_lt`, and tangency equality
     `Optimization.quadraticOverLinearMinorant_self`.
   - Concavity of the composed minorant `Optimization.concaveOn_quadraticOverLinearMinorant` and
     convexity of superlevel sets `{v ∈ S | c ≤ quadraticOverLinearMinorant x₀ y₀ (f v) (g v)}`
     (`Optimization.convex_quadraticOverLinearMinorant_superlevel`) when `f` is concave on `S`,
     `g` is convex on `S`, and `0 ≤ x₀ / y₀`.

## Main declarations

- `Optimization.quadraticOverLinear`, `Optimization.quadraticOverLinear_def`,
  `Optimization.quadraticOverLinear_apply`, `Optimization.quadraticOverLinear_sqrt_eq_div`.
- `Optimization.quadraticOverLinear_convexity_gap`,
  `Optimization.quadraticOverLinear_convexity_lt`, `Optimization.convexOn_quadraticOverLinear`,
  `Optimization.convexOn_quadraticOverLinear_pos`.
- `Optimization.quadraticOverLinearMinorant`, `Optimization.quadraticOverLinearMinorant_def`,
  `Optimization.quadraticOverLinearMinorant_apply`,
  `Optimization.quadraticOverLinear_sub_minorant`, `Optimization.quadraticOverLinearMinorant_le`,
  `Optimization.quadraticOverLinearMinorant_lt`, `Optimization.quadraticOverLinearMinorant_self`,
  `Optimization.concaveOn_quadraticOverLinearMinorant`,
  `Optimization.convex_quadraticOverLinearMinorant_superlevel`.
-/

public section

namespace Optimization

/-! ### 1. Quadratic-over-linear perspective function -/

/-- The scalar quadratic-over-linear perspective function `(x, y) ↦ x ^ 2 / y`. -/
noncomputable def quadraticOverLinear (x y : ℝ) : ℝ :=
  x ^ 2 / y

/-- Definitional unfolding of `quadraticOverLinear`. -/
theorem quadraticOverLinear_def (x y : ℝ) :
    quadraticOverLinear x y = x ^ 2 / y := by
  rfl

/-- Simplification rule expanding `quadraticOverLinear x y`. -/
@[simp]
theorem quadraticOverLinear_apply (x y : ℝ) :
    quadraticOverLinear x y = x ^ 2 / y := by
  rfl

/-- Evaluating `quadraticOverLinear` at `Real.sqrt x` recovers `x / y` whenever `0 ≤ x`. -/
theorem quadraticOverLinear_sqrt_eq_div {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    quadraticOverLinear (Real.sqrt x) y = x / y := by
  rw [quadraticOverLinear_apply, Real.sq_sqrt hx]

/-- Exact algebraic Jensen-combination identity for `quadraticOverLinear`. -/
theorem quadraticOverLinear_convexity_gap {a b x₁ y₁ x₂ y₂ : ℝ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy : a * y₁ + b * y₂ ≠ 0) :
    a * quadraticOverLinear x₁ y₁ + b * quadraticOverLinear x₂ y₂ -
        quadraticOverLinear (a * x₁ + b * x₂) (a * y₁ + b * y₂) =
      a * b * (x₁ * y₂ - x₂ * y₁) ^ 2 / (y₁ * y₂ * (a * y₁ + b * y₂)) := by
  simp only [quadraticOverLinear_apply]
  field_simp
  ring

/-- Strict Jensen inequality for `quadraticOverLinear` on `{(x, y) | 0 < y}` whenever `a, b > 0`
and `(x₁, y₁)` is not collinear with `(x₂, y₂)` (i.e. `x₁ * y₂ ≠ x₂ * y₁`). -/
theorem quadraticOverLinear_convexity_lt {a b x₁ y₁ x₂ y₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hne : x₁ * y₂ ≠ x₂ * y₁) :
    quadraticOverLinear (a * x₁ + b * x₂) (a * y₁ + b * y₂) <
      a * quadraticOverLinear x₁ y₁ + b * quadraticOverLinear x₂ y₂ := by
  have hden : 0 < a * y₁ + b * y₂ := by positivity
  have hgap := quadraticOverLinear_convexity_gap (a := a) (b := b) (x₁ := x₁) (y₁ := y₁)
    (x₂ := x₂) (y₂ := y₂) hy₁.ne' hy₂.ne' hden.ne'
  have hdiff : x₁ * y₂ - x₂ * y₁ ≠ 0 := sub_ne_zero.mpr hne
  have hnum : 0 < a * b * (x₁ * y₂ - x₂ * y₁) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero hdiff)
  have hpos :
      0 < a * b * (x₁ * y₂ - x₂ * y₁) ^ 2 / (y₁ * y₂ * (a * y₁ + b * y₂)) :=
    div_pos hnum (mul_pos (mul_pos hy₁ hy₂) hden)
  rw [← hgap] at hpos
  linarith

private lemma convex_halfplane_snd_pos :
    Convex ℝ {p : ℝ × ℝ | 0 < p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    rw [zero_mul, zero_add, hab, one_mul]
    exact hq
  · have h1 : 0 < a * p.2 := mul_pos ha_pos hp
    have h2 : 0 ≤ b * q.2 := mul_nonneg hb hq.le
    linarith

/-- The quadratic-over-linear perspective `(x, y) ↦ x ^ 2 / y` is jointly convex on the open
upper half-plane `{(x, y) | 0 < y}`. -/
theorem convexOn_quadraticOverLinear :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.2} (fun p ↦ quadraticOverLinear p.1 p.2) := by
  refine ⟨convex_halfplane_snd_pos, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hp2 : 0 < p.2 := hp
  have hq2 : 0 < q.2 := hq
  have hden : 0 < a * p.2 + b * q.2 := by
    have hmem := convex_halfplane_snd_pos hp hq ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul] using hmem
  have hgap := quadraticOverLinear_convexity_gap (x₁ := p.1) (y₁ := p.2)
    (x₂ := q.1) (y₂ := q.2) hp2.ne' hq2.ne' hden.ne'
  have hnonneg :
      0 ≤ a * b * (p.1 * q.2 - q.1 * p.2) ^ 2 / (p.2 * q.2 * (a * p.2 + b * q.2)) := by
    positivity
  rw [← hgap] at hnonneg
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  linarith

/-- The quadratic-over-linear perspective `(x, y) ↦ x ^ 2 / y` is jointly convex on the strict
positive quadrant `{(x, y) | 0 < x ∧ 0 < y}`. -/
theorem convexOn_quadraticOverLinear_pos :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} (fun p ↦ quadraticOverLinear p.1 p.2) := by
  refine convexOn_quadraticOverLinear.subset (fun _ hp ↦ hp.2) ?_
  intro p hp q hq a b ha hb hab
  refine ⟨?_, convex_halfplane_snd_pos hp.2 hq.2 ha hb hab⟩
  have hswap : Convex ℝ {r : ℝ × ℝ | 0 < r.2} := convex_halfplane_snd_pos
  have hp' : (p.2, p.1) ∈ {r : ℝ × ℝ | 0 < r.2} := hp.1
  have hq' : (q.2, q.1) ∈ {r : ℝ × ℝ | 0 < r.2} := hq.1
  have hmem := hswap hp' hq' ha hb hab
  simpa only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul] using hmem

/-! ### 2. First-order supporting-tangent minorant and SCA superlevel convexity -/

/-- First-order supporting-tangent linear minorant of `(x, y) ↦ x ^ 2 / y` around `(x₀, y₀)`. -/
noncomputable def quadraticOverLinearMinorant (x₀ y₀ x y : ℝ) : ℝ :=
  2 * x₀ / y₀ * x - (x₀ / y₀) ^ 2 * y

/-- Definitional unfolding of `quadraticOverLinearMinorant`. -/
theorem quadraticOverLinearMinorant_def (x₀ y₀ x y : ℝ) :
    quadraticOverLinearMinorant x₀ y₀ x y = 2 * x₀ / y₀ * x - (x₀ / y₀) ^ 2 * y := by
  rfl

/-- Simplification rule expanding `quadraticOverLinearMinorant x₀ y₀ x y`. -/
@[simp]
theorem quadraticOverLinearMinorant_apply (x₀ y₀ x y : ℝ) :
    quadraticOverLinearMinorant x₀ y₀ x y = 2 * x₀ / y₀ * x - (x₀ / y₀) ^ 2 * y := by
  rfl

/-- Exact algebraic residual between `quadraticOverLinear x y` and its tangent minorant at
`(x₀, y₀)`. -/
theorem quadraticOverLinear_sub_minorant {x₀ y₀ x y : ℝ} (hy₀ : y₀ ≠ 0) (hy : y ≠ 0) :
    quadraticOverLinear x y - quadraticOverLinearMinorant x₀ y₀ x y =
      (x * y₀ - x₀ * y) ^ 2 / (y₀ ^ 2 * y) := by
  simp only [quadraticOverLinear_apply, quadraticOverLinearMinorant_apply]
  field_simp
  ring

/-- Global first-order tangent lower bound `quadraticOverLinearMinorant x₀ y₀ x y ≤ x ^ 2 / y`
for all `y₀ ≠ 0` and `0 < y`. -/
theorem quadraticOverLinearMinorant_le {x₀ y₀ x y : ℝ} (hy₀ : y₀ ≠ 0) (hy : 0 < y) :
    quadraticOverLinearMinorant x₀ y₀ x y ≤ quadraticOverLinear x y := by
  have hsub := quadraticOverLinear_sub_minorant (x₀ := x₀) (y₀ := y₀) (x := x) (y := y)
    hy₀ hy.ne'
  have hnonneg : 0 ≤ (x * y₀ - x₀ * y) ^ 2 / (y₀ ^ 2 * y) := by
    positivity
  rw [← hsub] at hnonneg
  linarith

/-- Strict first-order tangent lower bound: when `y₀ ≠ 0`, `0 < y`, and `(x, y)` is not
collinear with `(x₀, y₀)` (i.e. `x * y₀ ≠ x₀ * y`), the minorant gap is strictly positive. -/
theorem quadraticOverLinearMinorant_lt {x₀ y₀ x y : ℝ} (hy₀ : y₀ ≠ 0) (hy : 0 < y)
    (hne : x * y₀ ≠ x₀ * y) :
    quadraticOverLinearMinorant x₀ y₀ x y < quadraticOverLinear x y := by
  have hsub := quadraticOverLinear_sub_minorant (x₀ := x₀) (y₀ := y₀) (x := x) (y := y)
    hy₀ hy.ne'
  have hdiff : x * y₀ - x₀ * y ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < (x * y₀ - x₀ * y) ^ 2 / (y₀ ^ 2 * y) :=
    div_pos (sq_pos_of_ne_zero hdiff) (mul_pos (sq_pos_of_ne_zero hy₀) hy)
  rw [← hsub] at hpos
  linarith

/-- Tangency equality `quadraticOverLinearMinorant x₀ y₀ x₀ y₀ = quadraticOverLinear x₀ y₀` for
all `y₀ ≠ 0`. -/
theorem quadraticOverLinearMinorant_self {x₀ y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    quadraticOverLinearMinorant x₀ y₀ x₀ y₀ = quadraticOverLinear x₀ y₀ := by
  have hsub := quadraticOverLinear_sub_minorant (x₀ := x₀) (y₀ := y₀) (x := x₀) (y := y₀) hy₀ hy₀
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_eq_zero] at hsub
  exact hsub.symm

/-- If `f` is concave on `S`, `g` is convex on `S`, and `0 ≤ x₀ / y₀`, then the composition
`v ↦ quadraticOverLinearMinorant x₀ y₀ (f v) (g v)` is concave on `S`. -/
theorem concaveOn_quadraticOverLinearMinorant {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} {f g : E → ℝ} (hf : ConcaveOn ℝ S f) (hg : ConvexOn ℝ S g)
    {x₀ y₀ : ℝ} (hxy : 0 ≤ x₀ / y₀) :
    ConcaveOn ℝ S (fun v ↦ quadraticOverLinearMinorant x₀ y₀ (f v) (g v)) := by
  refine ⟨hf.1, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hf_comb : a * f u + b * f v ≤ f (a • u + b • v) := hf.2 hu hv ha hb hab
  have hg_comb : g (a • u + b • v) ≤ a * g u + b * g v := hg.2 hu hv ha hb hab
  have hα : 0 ≤ 2 * (x₀ / y₀) := by positivity
  have hβ : 0 ≤ (x₀ / y₀) ^ 2 := sq_nonneg (x₀ / y₀)
  have h1 : 2 * (x₀ / y₀) * (a * f u + b * f v) ≤ 2 * (x₀ / y₀) * f (a • u + b • v) :=
    mul_le_mul_of_nonneg_left hf_comb hα
  have h2 : (x₀ / y₀) ^ 2 * g (a • u + b • v) ≤ (x₀ / y₀) ^ 2 * (a * g u + b * g v) :=
    mul_le_mul_of_nonneg_left hg_comb hβ
  simp only [quadraticOverLinearMinorant_apply, smul_eq_mul]
  have hlin :
      a * (2 * x₀ / y₀ * f u - (x₀ / y₀) ^ 2 * g u) +
          b * (2 * x₀ / y₀ * f v - (x₀ / y₀) ^ 2 * g v) =
        2 * (x₀ / y₀) * (a * f u + b * f v) - (x₀ / y₀) ^ 2 * (a * g u + b * g v) := by
    ring
  have hrhs :
      2 * (x₀ / y₀) * f (a • u + b • v) - (x₀ / y₀) ^ 2 * g (a • u + b • v) =
        2 * x₀ / y₀ * f (a • u + b • v) - (x₀ / y₀) ^ 2 * g (a • u + b • v) := by
    ring
  linarith

/-- Superlevel convexity for sequential convex approximation: if `f` is concave on a convex set
`S`, `g` is convex on `S`, and `0 ≤ x₀ / y₀`, then `{v ∈ S | c ≤ minorant (f v) (g v)}` is
convex. -/
theorem convex_quadraticOverLinearMinorant_superlevel {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {f g : E → ℝ} (hf : ConcaveOn ℝ S f) (hg : ConvexOn ℝ S g)
    {x₀ y₀ c : ℝ} (hxy : 0 ≤ x₀ / y₀) :
    Convex ℝ {v ∈ S | c ≤ quadraticOverLinearMinorant x₀ y₀ (f v) (g v)} := by
  intro u hu v hv a b ha hb hab
  rcases hu with ⟨huS, hu_le⟩
  rcases hv with ⟨hvS, hv_le⟩
  refine ⟨hS huS hvS ha hb hab, ?_⟩
  have hconc := (concaveOn_quadraticOverLinearMinorant hf hg hxy).2 huS hvS ha hb hab
  simp only [smul_eq_mul] at hconc
  have hc : c = a * c + b * c := by
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := by ring
  have hcomb :
      a * c + b * c ≤
        a * quadraticOverLinearMinorant x₀ y₀ (f u) (g u) +
          b * quadraticOverLinearMinorant x₀ y₀ (f v) (g v) :=
    add_le_add (mul_le_mul_of_nonneg_left hu_le ha) (mul_le_mul_of_nonneg_left hv_le hb)
  linarith

end Optimization

end
