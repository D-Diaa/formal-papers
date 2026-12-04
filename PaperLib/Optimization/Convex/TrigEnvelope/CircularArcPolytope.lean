module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Outer Tangent-Intersection Polytopes for Circular Arcs

Polyhedral outer relaxations of unit-circle arcs `{(cos x, sin x) | x ∈ [L, U]}` via tangent
intersections, together with soundness, radial and half-space bounds, excess-area monotonicity,
asymptotic convergence, and sharpness witnesses:

1. **Unit-circle tangent intersections**: `PaperLib.Optimization.circleTangentPoint`, unit-circle
   tangent equations at both endpoints, and unique linear-system characterization on intervals of
   length strictly between `0` and `π`.
2. **Subdivision nodes and outer polytope vertices**: `PaperLib.Optimization.arcSubdivNode` and
   `PaperLib.Optimization.arcPolytopeVertices` combining the `N` consecutive tangent intersections
   with the two arc endpoints `(cos L, sin L)` and `(cos U, sin U)`.
3. **Enclosure and dual bounds**: triangular sub-arc containment, interior node midpoint identity,
   full circular-arc enclosure in `convexHull ℝ (Set.range (arcPolytopeVertices L U N))`,
   tangent half-space inequalities (on spans `U - L ≤ 2 * π`), and the secant-squared radial
   bound.
4. **Excess area monotonicity and convergence**: `PaperLib.Optimization.arcPolytopeExcessArea` and
   `PaperLib.Optimization.arcPolytopeChordArea`, strict positivity, strict antitonicity in `N`,
   and convergence to `0` as `N → ∞`.
5. **Sharpness and span guard**: indispensability of including arc endpoints on `[0, π / 2]` and a
   counterexample when `U - L > 2 * π`.

## Main definitions

- `PaperLib.Optimization.circleTangentPoint`: intersection of two unit-circle tangents at angles
  `a` and `b`.
- `PaperLib.Optimization.arcSubdivNode`: uniform subdivision nodes on `[L, U]` with `N` segments.
- `PaperLib.Optimization.arcPolytopeVertices`: the `N + 2` vertices of the outer tangent-
  intersection polytope (the `N` consecutive tangent intersections plus the two arc endpoints).
- `PaperLib.Optimization.arcPolytopeExcessArea`: excess area between the `N`-segment outer tangent
  polytope and the unit-circle sector on `[L, U]`.
- `PaperLib.Optimization.arcPolytopeChordArea`: chord-referenced polygon area of the `N`-segment
  outer tangent polytope on `[L, U]`.

## Main results

- `PaperLib.Optimization.circleTangentPoint_def`, `PaperLib.Optimization.circleTangentPoint_apply`,
  `PaperLib.Optimization.circleTangentPoint_self`,
  `PaperLib.Optimization.cos_mul_fst_add_sin_mul_snd_eq_one_left`,
  `PaperLib.Optimization.cos_mul_fst_add_sin_mul_snd_eq_one_right`,
  `PaperLib.Optimization.circleTangentPoint_eq_of_tangent_eq`,
  `PaperLib.Optimization.tangent_eq_iff_eq_circleTangentPoint`,
  `PaperLib.Optimization.existsUnique_tangent_eq`.
- `PaperLib.Optimization.arcSubdivNode_def`, `PaperLib.Optimization.arcSubdivNode_zero`,
  `PaperLib.Optimization.arcSubdivNode_self`, `PaperLib.Optimization.arcSubdivNode_mem_Icc`,
  `PaperLib.Optimization.arcSubdivNode_succ_sub`, `PaperLib.Optimization.arcSubdivNode_sub_pred`,
  `PaperLib.Optimization.arcSubdivNode_le_of_le`.
- `PaperLib.Optimization.arcPolytopeVertices_def`,
  `PaperLib.Optimization.arcPolytopeVertices_castAdd`,
  `PaperLib.Optimization.arcPolytopeVertices_natAdd_zero`,
  `PaperLib.Optimization.arcPolytopeVertices_natAdd_one`.
- `PaperLib.Optimization.arcPoint_mem_convexHull_triangle`,
  `PaperLib.Optimization.arcSubdivNode_midpoint_circleTangentPoint`,
  `PaperLib.Optimization.arcSubdivNode_eq_midpoint_arcPolytopeVertices`,
  `PaperLib.Optimization.arcSubdivNode_mem_convexHull_arcPolytopeVertices`,
  `PaperLib.Optimization.arcPoint_mem_convexHull_arcPolytopeVertices`,
  `PaperLib.Optimization.tangent_halfspace_le_of_mem_convexHull_arcPolytopeVertices`,
  `PaperLib.Optimization.tangent_halfspace_le_of_mem_convexHull_arcPolytopeVertices_of_le_two`,
  `PaperLib.Optimization.sq_add_sq_le_sec_sq_of_mem_convexHull_arcPolytopeVertices`.
- `PaperLib.Optimization.arcPolytopeExcessArea_def`,
  `PaperLib.Optimization.arcPolytopeExcessArea_apply`,
  `PaperLib.Optimization.arcPolytopeChordArea_def`,
  `PaperLib.Optimization.arcPolytopeChordArea_apply`,
  `PaperLib.Optimization.arcPolytopeChordArea_eq_excessArea_add`,
  `PaperLib.Optimization.arcPolytopeExcessArea_le_arcPolytopeChordArea`,
  `PaperLib.Optimization.arcPolytopeExcessArea_pos`,
  `PaperLib.Optimization.arcPolytopeExcessArea_strictAnti`,
  `PaperLib.Optimization.tendsto_arcPolytopeExcessArea_zero`.
- `PaperLib.Optimization.not_forall_tangent_halfspace_le_of_step_lt_pi`: counterexample showing
  necessity of the `U - L ≤ 2 * π` span bound for `N ≥ 3`. Non-vacuity and sharpness witnesses on
  the quarter-circle are also verified as `private` theorems.

## References

- M. Tawarmalani and N. V. Sahinidis, *Convexification and Global Optimization in Continuous and
  Mixed-Integer Nonlinear Programming*, Springer, 2002. DOI: `10.1007/978-1-4757-3532-1`,
  ISBN: `9781441952356`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
  DOI: `10.1515/9781400873173`, ISBN: `0-691-08069-0`.
- H. Hijazi, C. Coffrin, and P. Van Hentenryck, *Convex quadratic relaxations for mixed-integer
  nonlinear programs in power systems*, Mathematical Programming Computation 9 (2016), 321–367.
  DOI: `10.1007/s12532-016-0112-z`.
- C. Coffrin, H. L. Hijazi, and P. Van Hentenryck, *The QC Relaxation: A Theoretical and
  Computational Study on Optimal Power Flow*, IEEE Transactions on Power Systems 31 (2015),
  3008–3018. DOI: `10.1109/tpwrs.2015.2463111`.
- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems*, Mathematical Programming 10 (1976), 147–175.
  DOI: `10.1007/bf01580665`.
-/

public section

open Filter
open scoped Topology

namespace PaperLib.Optimization

/-! ### 1. Unit-Circle Tangent Intersections -/

section TangentPoint

/-- The unit-circle tangent intersection point for angles `a` and `b`, defined by
`(cos ((a + b) / 2) / cos ((b - a) / 2), sin ((a + b) / 2) / cos ((b - a) / 2))`. -/
@[expose] noncomputable def circleTangentPoint (a b : ℝ) : ℝ × ℝ :=
  (Real.cos ((a + b) / 2) / Real.cos ((b - a) / 2),
   Real.sin ((a + b) / 2) / Real.cos ((b - a) / 2))

/-- Definitional unfolding of `PaperLib.Optimization.circleTangentPoint`. -/
theorem circleTangentPoint_def (a b : ℝ) :
    circleTangentPoint a b =
      (Real.cos ((a + b) / 2) / Real.cos ((b - a) / 2),
       Real.sin ((a + b) / 2) / Real.cos ((b - a) / 2)) :=
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.circleTangentPoint`. -/
@[simp, grind =]
theorem circleTangentPoint_apply (a b : ℝ) :
    circleTangentPoint a b =
      (Real.cos ((a + b) / 2) / Real.cos ((b - a) / 2),
       Real.sin ((a + b) / 2) / Real.cos ((b - a) / 2)) :=
  rfl

/-- At equal angles `a = b`, `PaperLib.Optimization.circleTangentPoint a a` reduces to
`(cos a, sin a)`. -/
theorem circleTangentPoint_self (a : ℝ) :
    circleTangentPoint a a = (Real.cos a, Real.sin a) := by
  have hadd : (a + a) / 2 = a := by ring
  simp [hadd]

/-- Left unit-circle tangent equation satisfied by `PaperLib.Optimization.circleTangentPoint a b`
whenever `Real.cos ((b - a) / 2) ≠ 0`. -/
theorem cos_mul_fst_add_sin_mul_snd_eq_one_left {a b : ℝ}
    (hcos : Real.cos ((b - a) / 2) ≠ 0) :
    Real.cos a * (circleTangentPoint a b).1 + Real.sin a * (circleTangentPoint a b).2 = 1 := by
  rw [circleTangentPoint_def]
  dsimp only
  field_simp
  rw [← Real.cos_sub, show a - (a + b) / 2 = -((b - a) / 2) by ring, Real.cos_neg]

/-- Right unit-circle tangent equation satisfied by `PaperLib.Optimization.circleTangentPoint a b`
whenever `Real.cos ((b - a) / 2) ≠ 0`. -/
theorem cos_mul_fst_add_sin_mul_snd_eq_one_right {a b : ℝ}
    (hcos : Real.cos ((b - a) / 2) ≠ 0) :
    Real.cos b * (circleTangentPoint a b).1 + Real.sin b * (circleTangentPoint a b).2 = 1 := by
  rw [circleTangentPoint_def]
  dsimp only
  field_simp
  rw [← Real.cos_sub, show b - (a + b) / 2 = (b - a) / 2 by ring]

private lemma cos_half_sub_pos {a b : ℝ} (hpos : 0 < b - a) (hlt : b - a < Real.pi) :
    0 < Real.cos ((b - a) / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- Uniqueness of the unit-circle tangent intersection: when `0 < b - a < π`, any `p : ℝ × ℝ`
satisfying both unit-circle tangent equations equals
`PaperLib.Optimization.circleTangentPoint a b`. -/
theorem circleTangentPoint_eq_of_tangent_eq {a b : ℝ} {p : ℝ × ℝ}
    (hpos : 0 < b - a) (hlt : b - a < Real.pi)
    (ha : Real.cos a * p.1 + Real.sin a * p.2 = 1)
    (hb : Real.cos b * p.1 + Real.sin b * p.2 = 1) :
    p = circleTangentPoint a b := by
  have hcos_ne : Real.cos ((b - a) / 2) ≠ 0 := (cos_half_sub_pos hpos hlt).ne'
  have hqa := cos_mul_fst_add_sin_mul_snd_eq_one_left hcos_ne
  have hqb := cos_mul_fst_add_sin_mul_snd_eq_one_right hcos_ne
  have hdet_ne : Real.cos a * Real.sin b - Real.sin a * Real.cos b ≠ 0 := by
    rw [show Real.cos a * Real.sin b - Real.sin a * Real.cos b = Real.sin (b - a) by
      rw [Real.sin_sub]; ring]
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  set q := circleTangentPoint a b
  have h1 : (Real.cos a * Real.sin b - Real.sin a * Real.cos b) * (p.1 - q.1) = 0 := by
    linear_combination Real.sin b * ha - Real.sin b * hqa - Real.sin a * hb + Real.sin a * hqb
  have h2 : (Real.cos a * Real.sin b - Real.sin a * Real.cos b) * (p.2 - q.2) = 0 := by
    linear_combination Real.cos a * hb - Real.cos a * hqb - Real.cos b * ha + Real.cos b * hqa
  exact Prod.ext
    (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hdet_ne))
    (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hdet_ne))

/-- Equivalence characterizing solutions to both unit-circle tangent equations on `(a, b)` with
`0 < b - a < π` as `PaperLib.Optimization.circleTangentPoint a b`. -/
theorem tangent_eq_iff_eq_circleTangentPoint {a b : ℝ} {p : ℝ × ℝ}
    (hpos : 0 < b - a) (hlt : b - a < Real.pi) :
    (Real.cos a * p.1 + Real.sin a * p.2 = 1 ∧ Real.cos b * p.1 + Real.sin b * p.2 = 1) ↔
      p = circleTangentPoint a b := by
  constructor
  · rintro ⟨ha, hb⟩
    exact circleTangentPoint_eq_of_tangent_eq hpos hlt ha hb
  · rintro rfl
    have hcos_ne : Real.cos ((b - a) / 2) ≠ 0 := (cos_half_sub_pos hpos hlt).ne'
    exact ⟨cos_mul_fst_add_sin_mul_snd_eq_one_left hcos_ne,
      cos_mul_fst_add_sin_mul_snd_eq_one_right hcos_ne⟩

/-- Unique existence of the common tangent point on the unit circle for `0 < b - a < π`. -/
theorem existsUnique_tangent_eq {a b : ℝ} (hpos : 0 < b - a) (hlt : b - a < Real.pi) :
    ∃! p : ℝ × ℝ,
      Real.cos a * p.1 + Real.sin a * p.2 = 1 ∧ Real.cos b * p.1 + Real.sin b * p.2 = 1 :=
  ⟨circleTangentPoint a b,
    (tangent_eq_iff_eq_circleTangentPoint hpos hlt).mpr rfl,
    fun _ hp ↦ (tangent_eq_iff_eq_circleTangentPoint hpos hlt).mp hp⟩

end TangentPoint

/-! ### 2. Uniform Subdivision Nodes and Outer Polytope Vertices -/

section PolytopeDef

/-- The `i`-th uniform subdivision node `L + i * ((U - L) / N)` on `[L, U]` with `N` segments. -/
@[expose] noncomputable def arcSubdivNode (L U : ℝ) (N i : ℕ) : ℝ :=
  L + (i : ℝ) * ((U - L) / N)

/-- Definitional unfolding of `PaperLib.Optimization.arcSubdivNode`. -/
theorem arcSubdivNode_def (L U : ℝ) (N i : ℕ) :
    arcSubdivNode L U N i = L + (i : ℝ) * ((U - L) / N) :=
  rfl

/-- At index `0`, `PaperLib.Optimization.arcSubdivNode` equals the left endpoint `L`. -/
@[simp, grind =]
theorem arcSubdivNode_zero (L U : ℝ) (N : ℕ) : arcSubdivNode L U N 0 = L := by
  simp [arcSubdivNode_def]

/-- For `N ≠ 0`, `PaperLib.Optimization.arcSubdivNode` at index `N` equals the right endpoint
`U`. -/
@[simp]
theorem arcSubdivNode_self (L U : ℝ) {N : ℕ} (hN : N ≠ 0) : arcSubdivNode L U N N = U := by
  rw [arcSubdivNode_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
  ring

/-- Whenever `L ≤ U` and `i ≤ N`, the subdivision node `arcSubdivNode L U N i` lies in `[L, U]`. -/
theorem arcSubdivNode_mem_Icc {L U : ℝ} {N i : ℕ} (hLU : L ≤ U) (hi : i ≤ N) :
    arcSubdivNode L U N i ∈ Set.Icc L U := by
  rw [arcSubdivNode_def, Set.mem_Icc]
  have hstep : 0 ≤ (U - L) / N := div_nonneg (sub_nonneg.mpr hLU) (Nat.cast_nonneg N)
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hstep), ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simpa using hLU
  · have hi_le : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
    have hmul : (i : ℝ) * ((U - L) / N) ≤ (N : ℝ) * ((U - L) / N) :=
      mul_le_mul_of_nonneg_right hi_le hstep
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNpos.ne')] at hmul
    linarith

/-- Step difference between consecutive subdivision nodes `i + 1` and `i`. -/
theorem arcSubdivNode_succ_sub (L U : ℝ) (N i : ℕ) :
    arcSubdivNode L U N (i + 1) - arcSubdivNode L U N i = (U - L) / N := by
  rw [arcSubdivNode_def, arcSubdivNode_def, Nat.cast_succ]
  ring

/-- Step difference between subdivision node `i` and its predecessor `i - 1` for `1 ≤ i`. -/
theorem arcSubdivNode_sub_pred (L U : ℝ) (N : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    arcSubdivNode L U N i - arcSubdivNode L U N (i - 1) = (U - L) / N := by
  have h := arcSubdivNode_succ_sub L U N (i - 1)
  rwa [Nat.sub_add_cancel hi] at h

/-- Monotonicity of `PaperLib.Optimization.arcSubdivNode L U N` in the node index when
`L ≤ U`. -/
theorem arcSubdivNode_le_of_le {L U : ℝ} (hLU : L ≤ U) (N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    arcSubdivNode L U N i ≤ arcSubdivNode L U N j := by
  rw [arcSubdivNode_def, arcSubdivNode_def]
  have hstep : 0 ≤ (U - L) / N := div_nonneg (sub_nonneg.mpr hLU) (Nat.cast_nonneg N)
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith [mul_le_mul_of_nonneg_right hij' hstep]

/-- The `N + 2` vertices of the outer tangent-intersection polytope on `[L, U]`: the `N`
consecutive tangent intersections `P(x_k, x_{k+1})` (`k < N`) followed by the endpoints
`(cos L, sin L)` and `(cos U, sin U)`. -/
@[expose] noncomputable def arcPolytopeVertices (L U : ℝ) (N : ℕ) (k : Fin (N + 2)) : ℝ × ℝ :=
  if k.val < N then
    circleTangentPoint (arcSubdivNode L U N k.val) (arcSubdivNode L U N (k.val + 1))
  else if k.val = N then
    (Real.cos L, Real.sin L)
  else
    (Real.cos U, Real.sin U)

/-- Definitional unfolding of `PaperLib.Optimization.arcPolytopeVertices`. -/
theorem arcPolytopeVertices_def (L U : ℝ) (N : ℕ) (k : Fin (N + 2)) :
    arcPolytopeVertices L U N k =
      if k.val < N then
        circleTangentPoint (arcSubdivNode L U N k.val) (arcSubdivNode L U N (k.val + 1))
      else if k.val = N then
        (Real.cos L, Real.sin L)
      else
        (Real.cos U, Real.sin U) :=
  rfl

/-- Vertex evaluation on the first `N` indices `k.castAdd 2`. -/
@[simp, grind =]
theorem arcPolytopeVertices_castAdd (L U : ℝ) (N : ℕ) (k : Fin N) :
    arcPolytopeVertices L U N (k.castAdd 2) =
      circleTangentPoint (arcSubdivNode L U N k.val) (arcSubdivNode L U N (k.val + 1)) := by
  simp [arcPolytopeVertices_def, Fin.val_castAdd, k.isLt]

/-- Vertex evaluation at index `Fin.natAdd N 0`, yielding the left arc endpoint. -/
@[simp, grind =]
theorem arcPolytopeVertices_natAdd_zero (L U : ℝ) (N : ℕ) :
    arcPolytopeVertices L U N (Fin.natAdd N 0) = (Real.cos L, Real.sin L) := by
  simp [arcPolytopeVertices_def]

/-- Vertex evaluation at index `Fin.natAdd N 1`, yielding the right arc endpoint. -/
@[simp, grind =]
theorem arcPolytopeVertices_natAdd_one (L U : ℝ) (N : ℕ) :
    arcPolytopeVertices L U N (Fin.natAdd N 1) = (Real.cos U, Real.sin U) := by
  simp [arcPolytopeVertices_def]

end PolytopeDef

/-! ### 3. Circular-Arc Enclosure and Dual Polytope Bounds -/

section Soundness

private lemma abs_sin_eq_sin_abs {δ : ℝ} (hδ : |δ| ≤ Real.pi) :
    |Real.sin δ| = Real.sin |δ| := by
  rcases le_total 0 δ with hnonneg | hnonpos
  · rw [abs_of_nonneg hnonneg]
    have hle : δ ≤ Real.pi := by rwa [abs_of_nonneg hnonneg] at hδ
    exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hle)
  · have hle : -δ ≤ Real.pi := by rwa [abs_of_nonpos hnonpos] at hδ
    have hsin : 0 ≤ Real.sin (-δ) := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hnonpos) hle
    rw [abs_of_nonpos hnonpos, ← abs_neg (Real.sin δ), ← Real.sin_neg, abs_of_nonneg hsin]

/-- Triangular outer enclosure of a sub-arc: whenever `0 < b - a < π` and `x ∈ [a, b]`, the unit
circle point `(cos x, sin x)` lies in the convex hull of `(cos a, sin a)`, `(cos b, sin b)`, and
`PaperLib.Optimization.circleTangentPoint a b`. -/
theorem arcPoint_mem_convexHull_triangle {a b x : ℝ}
    (hpos : 0 < b - a) (hlt : b - a < Real.pi) (hx : x ∈ Set.Icc a b) :
    (Real.cos x, Real.sin x) ∈
      convexHull ℝ
        {(Real.cos a, Real.sin a), (Real.cos b, Real.sin b), circleTangentPoint a b} := by
  set m : ℝ := (a + b) / 2
  set h : ℝ := (b - a) / 2
  set δ : ℝ := x - m
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hh_lt : h < Real.pi / 2 := by dsimp [h]; linarith
  have hh_pi : h < Real.pi := by linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos hh_pi
  have hcos_pos : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hh_lt⟩
  have hsin_ne : Real.sin h ≠ 0 := hsin_pos.ne'
  have hcos_ne : Real.cos h ≠ 0 := hcos_pos.ne'
  have hδ_le : |δ| ≤ h := abs_le.mpr ⟨by dsimp [δ, m, h]; linarith [hx.1],
    by dsimp [δ, m, h]; linarith [hx.2]⟩
  have hcos_le : Real.cos h ≤ Real.cos δ := by
    rw [← Real.cos_abs δ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ) hh_pi.le hδ_le
  set γ : ℝ := Real.cos h * (Real.cos δ - Real.cos h) / Real.sin h ^ 2
  set α : ℝ := (1 - γ) / 2 - Real.sin δ / (2 * Real.sin h)
  set β : ℝ := (1 - γ) / 2 + Real.sin δ / (2 * Real.sin h)
  have hγ_nonneg : 0 ≤ γ :=
    div_nonneg (mul_nonneg hcos_pos.le (sub_nonneg.mpr hcos_le)) (sq_nonneg _)
  have h1subγ : 1 - γ = (1 - Real.cos h * Real.cos δ) / Real.sin h ^ 2 := by
    have hsq := Real.sin_sq_add_cos_sq h
    dsimp [γ]
    field_simp
    linarith
  have hsin_abs : |Real.sin δ| = Real.sin |δ| := abs_sin_eq_sin_abs (hδ_le.trans hh_pi.le)
  have hcos_sub_le : Real.cos h * Real.cos δ + Real.sin h * |Real.sin δ| ≤ 1 := by
    have hadd : Real.cos (h - |δ|) = Real.cos h * Real.cos |δ| + Real.sin h * Real.sin |δ| :=
      Real.cos_sub h |δ|
    rw [Real.cos_abs, ← hsin_abs] at hadd
    rw [← hadd]
    exact Real.cos_le_one _
  have hsin_bound : |Real.sin δ| / (2 * Real.sin h) ≤ (1 - γ) / 2 := by
    rw [h1subγ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsin_pos]
  have hα_nonneg : 0 ≤ α := by
    have hsin_div : Real.sin δ / (2 * Real.sin h) ≤ |Real.sin δ| / (2 * Real.sin h) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    dsimp [α]
    linarith
  have hβ_nonneg : 0 ≤ β := by
    have hneg : -|Real.sin δ| ≤ Real.sin δ := neg_abs_le _
    have hsin_div : -(|Real.sin δ| / (2 * Real.sin h)) ≤ Real.sin δ / (2 * Real.sin h) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hneg (by positivity)
    dsimp [β]
    linarith
  have hsum : α + β + γ = 1 := by dsimp [α, β]; ring
  have ha_eq : a = m - h := by dsimp [m, h]; ring
  have hb_eq : b = m + h := by dsimp [m, h]; ring
  have hx_eq : x = m + δ := by dsimp [δ]; ring
  have hblend : (1 - γ) * Real.cos h + γ / Real.cos h = Real.cos δ := by
    have hsq : Real.sin h ^ 2 = 1 - Real.cos h ^ 2 := by linarith [Real.sin_sq_add_cos_sq h]
    dsimp [γ]
    field_simp
    rw [hsq]
    ring
  have hα_sub_β : α - β = -(Real.sin δ / Real.sin h) := by
    dsimp [α, β]
    field_simp
    ring
  have hα_add_β : α + β = 1 - γ := by dsimp [α, β]; ring
  have hα_sub_mul : (α - β) * Real.sin h = -Real.sin δ := by
    rw [hα_sub_β, neg_mul, div_mul_cancel₀ _ hsin_ne]
  have hcomb :
      α • (Real.cos a, Real.sin a) + β • (Real.cos b, Real.sin b) + γ • circleTangentPoint a b =
        (Real.cos x, Real.sin x) := by
    have hm_eq : (a + b) / 2 = m := rfl
    have hh_eq : (b - a) / 2 = h := rfl
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, circleTangentPoint_def, hm_eq, hh_eq]
      rw [ha_eq, hb_eq, hx_eq, Real.cos_sub, Real.cos_add, Real.cos_add]
      linear_combination Real.cos m * hblend +
        Real.cos m * Real.cos h * hα_add_β + Real.sin m * hα_sub_mul
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, circleTangentPoint_def, hm_eq, hh_eq]
      rw [ha_eq, hb_eq, hx_eq, Real.sin_sub, Real.sin_add, Real.sin_add]
      linear_combination Real.sin m * hblend +
        Real.sin m * Real.cos h * hα_add_β - Real.cos m * hα_sub_mul
  refine mem_convexHull_of_exists_fintype ![α, β, γ]
    ![(Real.cos a, Real.sin a), (Real.cos b, Real.sin b), circleTangentPoint a b]
    (fun i ↦ by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_three, hsum])
    (fun i ↦ by fin_cases i <;> simp)
    (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)

/-- Subdivision nodes at index `1 ≤ i` are exact midpoints of adjacent tangent intersection
points: for `L ≤ U`, `1 ≤ i`, and `(U - L) / N < π`,
`(cos x_i, sin x_i) = (1 / 2) • P(x_{i-1}, x_i) + (1 / 2) • P(x_i, x_{i+1})`. -/
theorem arcSubdivNode_midpoint_circleTangentPoint {L U : ℝ} {N i : ℕ}
    (hLU : L ≤ U) (hi : 1 ≤ i) (hstep : (U - L) / N < Real.pi) :
    (Real.cos (arcSubdivNode L U N i), Real.sin (arcSubdivNode L U N i)) =
      (1 / 2 : ℝ) • circleTangentPoint (arcSubdivNode L U N (i - 1)) (arcSubdivNode L U N i) +
      (1 / 2 : ℝ) • circleTangentPoint (arcSubdivNode L U N i) (arcSubdivNode L U N (i + 1)) := by
  set x : ℝ := arcSubdivNode L U N i
  set d : ℝ := (U - L) / N
  have hd_nonneg : 0 ≤ d := div_nonneg (sub_nonneg.mpr hLU) (Nat.cast_nonneg N)
  have hcos_ne : Real.cos (d / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  rw [show arcSubdivNode L U N (i - 1) = x - d by linarith [arcSubdivNode_sub_pred L U N hi],
    show arcSubdivNode L U N (i + 1) = x + d by linarith [arcSubdivNode_succ_sub L U N i]]
  have hm1 : ((x - d) + x) / 2 = x - d / 2 := by ring
  have hh1 : (x - (x - d)) / 2 = d / 2 := by ring
  have hm2 : (x + (x + d)) / 2 = x + d / 2 := by ring
  have hh2 : ((x + d) - x) / 2 = d / 2 := by ring
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      circleTangentPoint_def, hm1, hh1, hm2, hh2]
  · rw [Real.cos_sub, Real.cos_add]; field_simp; ring
  · rw [Real.sin_sub, Real.sin_add]; field_simp; ring

/-- Vertex-indexed midpoint identity: for `L ≤ U`, `1 ≤ i < N`, and `(U - L) / N < π`,
every interior subdivision node `(cos x_i, sin x_i)` is the midpoint of consecutive polytope
vertices `k = i - 1` and `k = i`. -/
theorem arcSubdivNode_eq_midpoint_arcPolytopeVertices {L U : ℝ} {N i : ℕ}
    (hLU : L ≤ U) (hi : 1 ≤ i) (hiN : i < N) (hstep : (U - L) / N < Real.pi) :
    (Real.cos (arcSubdivNode L U N i), Real.sin (arcSubdivNode L U N i)) =
      (1 / 2 : ℝ) • arcPolytopeVertices L U N
        ((⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) hiN⟩ : Fin N).castAdd 2) +
      (1 / 2 : ℝ) • arcPolytopeVertices L U N ((⟨i, hiN⟩ : Fin N).castAdd 2) := by
  rw [arcPolytopeVertices_castAdd, arcPolytopeVertices_castAdd]
  simp only [Nat.sub_add_cancel hi]
  exact arcSubdivNode_midpoint_circleTangentPoint hLU hi hstep

/-- Every subdivision node `x_i` (`i ≤ N`) maps to a point `(cos x_i, sin x_i)` in the convex
hull of `PaperLib.Optimization.arcPolytopeVertices L U N`. -/
theorem arcSubdivNode_mem_convexHull_arcPolytopeVertices {L U : ℝ} {N i : ℕ}
    (hLU : L ≤ U) (hN : 0 < N) (hiN : i ≤ N) (hstep : (U - L) / N < Real.pi) :
    (Real.cos (arcSubdivNode L U N i), Real.sin (arcSubdivNode L U N i)) ∈
      convexHull ℝ (Set.range (arcPolytopeVertices L U N)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [arcSubdivNode_zero, ← arcPolytopeVertices_natAdd_zero L U N]
    exact subset_convexHull ℝ _ ⟨Fin.natAdd N 0, rfl⟩
  · rcases eq_or_lt_of_le hiN with hi_eq | hi_lt
    · rw [hi_eq, arcSubdivNode_self L U hN.ne', ← arcPolytopeVertices_natAdd_one L U N]
      exact subset_convexHull ℝ _ ⟨Fin.natAdd N 1, rfl⟩
    · rw [arcSubdivNode_eq_midpoint_arcPolytopeVertices hLU hi_pos hi_lt hstep]
      exact convex_convexHull ℝ _
        (subset_convexHull ℝ _ (Set.mem_range_self _))
        (subset_convexHull ℝ _ (Set.mem_range_self _))
        (by norm_num) (by norm_num) (by norm_num)

private lemma exists_subinterval_of_mem_Icc {L U x : ℝ} {N : ℕ}
    (hLU : L < U) (hN : 0 < N) (hx : x ∈ Set.Icc L U) :
    ∃ k : Fin N, x ∈ Set.Icc (arcSubdivNode L U N k.val) (arcSubdivNode L U N (k.val + 1)) := by
  have haux : ∀ m : ℕ, m ≤ N → x ≤ arcSubdivNode L U N m →
      x = L ∨ ∃ k : Fin N,
        x ∈ Set.Icc (arcSubdivNode L U N k.val) (arcSubdivNode L U N (k.val + 1)) := by
    intro m hm hxm
    induction m with
    | zero =>
      left; rw [arcSubdivNode_zero] at hxm; exact le_antisymm hxm hx.1
    | succ m ih =>
      rcases le_total x (arcSubdivNode L U N m) with hle | hge
      · exact ih (Nat.le_of_succ_le hm) hle
      · exact Or.inr ⟨⟨m, hm⟩, hge, hxm⟩
  have hU : x ≤ arcSubdivNode L U N N := by rw [arcSubdivNode_self L U hN.ne']; exact hx.2
  rcases haux N le_rfl hU with hxL | hfound
  · refine ⟨⟨0, hN⟩, ?_⟩
    rw [Fin.val_mk, arcSubdivNode_zero, hxL]
    have h01 := arcSubdivNode_le_of_le hLU.le N (Nat.zero_le 1)
    rw [arcSubdivNode_zero] at h01
    exact ⟨le_rfl, h01⟩
  · exact hfound

/-- Circular-arc outer enclosure: whenever `L ≤ U`, `0 < N`, and `(U - L) / N < π`, every point
`(cos x, sin x)` on the arc `x ∈ [L, U]` belongs to
`convexHull ℝ (Set.range (arcPolytopeVertices L U N))`. -/
theorem arcPoint_mem_convexHull_arcPolytopeVertices {L U x : ℝ} {N : ℕ}
    (hLU : L ≤ U) (hN : 0 < N) (hstep : (U - L) / N < Real.pi) (hx : x ∈ Set.Icc L U) :
    (Real.cos x, Real.sin x) ∈ convexHull ℝ (Set.range (arcPolytopeVertices L U N)) := by
  rcases eq_or_lt_of_le hLU with rfl | hlt
  · rw [le_antisymm hx.2 hx.1, ← arcPolytopeVertices_natAdd_zero L L N]
    exact subset_convexHull ℝ _ ⟨Fin.natAdd N 0, rfl⟩
  · obtain ⟨k, hkx⟩ := exists_subinterval_of_mem_Icc hlt hN hx
    have hdiff := arcSubdivNode_succ_sub L U N k.val
    have hpos : 0 < arcSubdivNode L U N (k.val + 1) - arcSubdivNode L U N k.val := by
      rw [hdiff]; exact div_pos (sub_pos.mpr hlt) (Nat.cast_pos.mpr hN)
    have htri := arcPoint_mem_convexHull_triangle hpos (by rwa [hdiff]) hkx
    refine convexHull_min ?_ (convex_convexHull ℝ _) htri
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact arcSubdivNode_mem_convexHull_arcPolytopeVertices hlt.le hN k.isLt.le hstep
    · exact arcSubdivNode_mem_convexHull_arcPolytopeVertices hlt.le hN k.isLt hstep
    · exact subset_convexHull ℝ _ ⟨k.castAdd 2, arcPolytopeVertices_castAdd L U N k⟩

private lemma convex_halfspace (a b : ℝ) :
    Convex ℝ {p : ℝ × ℝ | Real.cos a * p.1 + Real.sin a * p.2 ≤ b} := by
  intro p hp q hq u v hu hv huv
  rw [Set.mem_ofPred_eq] at hp hq ⊢
  calc
    Real.cos a * (u • p + v • q).1 + Real.sin a * (u • p + v • q).2
      = u * (Real.cos a * p.1 + Real.sin a * p.2) +
          v * (Real.cos a * q.1 + Real.sin a * q.2) := by
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    _ ≤ u * b + v * b := add_le_add (mul_le_mul_of_nonneg_left hp hu)
        (mul_le_mul_of_nonneg_left hq hv)
    _ = b := by rw [← add_mul, huv, one_mul]

private lemma cos_le_cos_of_mem_Icc_two_pi {h θ : ℝ}
    (hh0 : 0 ≤ h) (h1 : h ≤ θ) (h2 : θ ≤ 2 * Real.pi - h) :
    Real.cos θ ≤ Real.cos h := by
  rcases le_total θ Real.pi with hle | hge
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hh0 hle h1
  · rw [← Real.cos_two_pi_sub θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hh0 (by linarith) (by linarith)

/-- Tangent half-space inequalities for the outer circular-arc polytope: when `L ≤ U`,
`U - L ≤ 2 * π`, `0 < N`, and `(U - L) / N < π`, every point `p` in
`convexHull ℝ (Set.range (arcPolytopeVertices L U N))` satisfies
`(cos x_i) * p.1 + (sin x_i) * p.2 ≤ 1` for all `i ≤ N`. -/
theorem tangent_halfspace_le_of_mem_convexHull_arcPolytopeVertices
    {L U : ℝ} {N i : ℕ} {p : ℝ × ℝ}
    (hLU : L ≤ U) (hspan : U - L ≤ 2 * Real.pi) (hN : 0 < N)
    (hstep : (U - L) / N < Real.pi) (hi : i ≤ N)
    (hp : p ∈ convexHull ℝ (Set.range (arcPolytopeVertices L U N))) :
    Real.cos (arcSubdivNode L U N i) * p.1 + Real.sin (arcSubdivNode L U N i) * p.2 ≤ 1 := by
  have hsub :
      convexHull ℝ (Set.range (arcPolytopeVertices L U N)) ⊆
        {q : ℝ × ℝ |
          Real.cos (arcSubdivNode L U N i) * q.1 + Real.sin (arcSubdivNode L U N i) * q.2 ≤ 1} := by
    refine convexHull_min ?_ (convex_halfspace (arcSubdivNode L U N i) 1)
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq]
    rw [arcPolytopeVertices_def]
    split_ifs with hkN hkeq
    · set x : ℝ := arcSubdivNode L U N i
      set d : ℝ := (U - L) / N
      set h : ℝ := d / 2
      set m : ℝ := (arcSubdivNode L U N k.val + arcSubdivNode L U N (k.val + 1)) / 2
      have hd_nonneg : 0 ≤ d := div_nonneg (sub_nonneg.mpr hLU) (Nat.cast_nonneg N)
      have hh0 : 0 ≤ h := by dsimp [h]; linarith
      have hh_lt : h < Real.pi / 2 := by dsimp [h, d]; linarith
      have hcos_pos : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hh_lt⟩
      have hh_diff : (arcSubdivNode L U N (k.val + 1) - arcSubdivNode L U N k.val) / 2 = h := by
        rw [arcSubdivNode_succ_sub]
      have hnum :
          Real.cos x * Real.cos m + Real.sin x * Real.sin m = Real.cos (x - m) := by
        rw [Real.cos_sub]
      have heval :
          Real.cos x * (circleTangentPoint (arcSubdivNode L U N k.val)
              (arcSubdivNode L U N (k.val + 1))).1 +
            Real.sin x * (circleTangentPoint (arcSubdivNode L U N k.val)
              (arcSubdivNode L U N (k.val + 1))).2 =
            Real.cos (x - m) / Real.cos h := by
        rw [circleTangentPoint_def, hh_diff]
        dsimp only [m]
        rw [← hnum]
        ring
      rw [heval, div_le_one hcos_pos]
      have hm_eq : m = L + ((k.val : ℝ) + 1 / 2) * d := by
        dsimp [m, d]
        rw [arcSubdivNode_def, arcSubdivNode_def, Nat.cast_succ]
        ring
      have hxm : x - m = ((i : ℝ) - ((k.val : ℝ) + 1 / 2)) * d := by
        dsimp [x]
        rw [hm_eq, arcSubdivNode_def]
        dsimp [d]
        ring
      have hNd : (N : ℝ) * d = U - L := by
        dsimp [d]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
      have hle_cos : Real.cos (x - m) ≤ Real.cos h := by
        have habs_coeff : 1 / 2 ≤ |(i : ℝ) - ((k.val : ℝ) + 1 / 2)| ∧
            |(i : ℝ) - ((k.val : ℝ) + 1 / 2)| ≤ (N : ℝ) - 1 / 2 := by
          have hk_le : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
          have hi_le : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
          rcases le_or_gt i k.val with hik | hki
          · have hik' : (i : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hik
            rw [abs_of_nonpos (by linarith)]
            exact ⟨by linarith, by linarith⟩
          · have hki' : (k.val : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (hki : k.val + 1 ≤ i)
            rw [abs_of_nonneg (by linarith)]
            exact ⟨by linarith, by linarith⟩
        have habs_xm : |x - m| = |(i : ℝ) - ((k.val : ℝ) + 1 / 2)| * d := by
          rw [hxm, abs_mul, abs_of_nonneg hd_nonneg]
        have h1 : h ≤ |x - m| := by
          rw [habs_xm]
          dsimp [h]
          nlinarith [habs_coeff.1]
        have h2 : |x - m| ≤ 2 * Real.pi - h := by
          rw [habs_xm]
          have hmul := mul_le_mul_of_nonneg_right habs_coeff.2 hd_nonneg
          have hsub_h : ((N : ℝ) - 1 / 2) * d = (U - L) - h := by
            dsimp [h]
            linarith [hNd]
          linarith [hmul, hsub_h, hspan]
        rw [← Real.cos_abs (x - m)]
        exact cos_le_cos_of_mem_Icc_two_pi hh0 h1 h2
      exact hle_cos
    · rw [← Real.cos_sub]
      exact Real.cos_le_one _
    · rw [← Real.cos_sub]
      exact Real.cos_le_one _
  exact hsub hp

/-- For `N ≤ 2`, `(U - L) / N < π` automatically ensures `U - L ≤ 2 * π`, so the tangent
half-space inequalities hold without an explicit `2 * π` span hypothesis. -/
theorem tangent_halfspace_le_of_mem_convexHull_arcPolytopeVertices_of_le_two
    {L U : ℝ} {N i : ℕ} {p : ℝ × ℝ}
    (hLU : L ≤ U) (hN : 0 < N) (hN2 : N ≤ 2) (hstep : (U - L) / N < Real.pi) (hi : i ≤ N)
    (hp : p ∈ convexHull ℝ (Set.range (arcPolytopeVertices L U N))) :
    Real.cos (arcSubdivNode L U N i) * p.1 + Real.sin (arcSubdivNode L U N i) * p.2 ≤ 1 := by
  have hspan : U - L ≤ 2 * Real.pi := by
    have hN' : (N : ℝ) ≤ 2 := by exact_mod_cast hN2
    have hstep0 : 0 ≤ (U - L) / N := div_nonneg (sub_nonneg.mpr hLU) (Nat.cast_nonneg N)
    calc
      U - L = (N : ℝ) * ((U - L) / N) := (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')).symm
      _ ≤ 2 * Real.pi := by nlinarith
  exact tangent_halfspace_le_of_mem_convexHull_arcPolytopeVertices hLU hspan hN hstep hi hp

private lemma convex_sq_add_sq_le (R : ℝ) :
    Convex ℝ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R} := by
  intro p hp q hq u v hu hv huv
  rw [Set.mem_ofPred_eq] at hp hq ⊢
  have hid :
      (u • p + v • q).1 ^ 2 + (u • p + v • q).2 ^ 2 =
        u * (p.1 ^ 2 + p.2 ^ 2) + v * (q.1 ^ 2 + q.2 ^ 2) -
          u * v * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hvu : v = 1 - u := by linarith
    rw [hvu]
    ring
  rw [hid]
  have hdrop : 0 ≤ u * v * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) :=
    mul_nonneg (mul_nonneg hu hv) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlin : u * (p.1 ^ 2 + p.2 ^ 2) + v * (q.1 ^ 2 + q.2 ^ 2) ≤ R := by
    calc
      u * (p.1 ^ 2 + p.2 ^ 2) + v * (q.1 ^ 2 + q.2 ^ 2) ≤ u * R + v * R :=
        add_le_add (mul_le_mul_of_nonneg_left hp hu) (mul_le_mul_of_nonneg_left hq hv)
      _ = R := by rw [← add_mul, huv, one_mul]
  linarith

/-- Radial bound for the outer circular-arc polytope: whenever `L ≤ U`, `0 < N`, and
`(U - L) / N < π`, every point `p` in `convexHull ℝ (Set.range (arcPolytopeVertices L U N))`
satisfies `p.1 ^ 2 + p.2 ^ 2 ≤ 1 / (Real.cos ((U - L) / (2 * N))) ^ 2`. -/
theorem sq_add_sq_le_sec_sq_of_mem_convexHull_arcPolytopeVertices
    {L U : ℝ} {N : ℕ} {p : ℝ × ℝ}
    (hLU : L ≤ U) (hN : 0 < N) (hstep : (U - L) / N < Real.pi)
    (hp : p ∈ convexHull ℝ (Set.range (arcPolytopeVertices L U N))) :
    p.1 ^ 2 + p.2 ^ 2 ≤ 1 / (Real.cos ((U - L) / (2 * N))) ^ 2 := by
  set h : ℝ := (U - L) / (2 * N)
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.mpr hLU) (by positivity)
  have hh_lt : h < Real.pi / 2 := by
    have hh_eq : h = ((U - L) / N) / 2 := by dsimp [h]; ring
    linarith
  have hcos_pos : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hh_lt⟩
  have hcos_le : Real.cos h ≤ 1 := Real.cos_le_one h
  have hsq_pos : 0 < Real.cos h ^ 2 := sq_pos_of_pos hcos_pos
  have hsq_le : Real.cos h ^ 2 ≤ 1 := by nlinarith
  have hone_le : 1 ≤ 1 / Real.cos h ^ 2 := (one_le_div hsq_pos).mpr hsq_le
  have hsub :
      convexHull ℝ (Set.range (arcPolytopeVertices L U N)) ⊆
        {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 1 / Real.cos h ^ 2} := by
    refine convexHull_min ?_ (convex_sq_add_sq_le (1 / Real.cos h ^ 2))
    rintro _ ⟨k, rfl⟩
    rw [Set.mem_ofPred_eq, arcPolytopeVertices_def]
    split_ifs with hkN hkeq
    · set m : ℝ := (arcSubdivNode L U N k.val + arcSubdivNode L U N (k.val + 1)) / 2
      have hh_diff : (arcSubdivNode L U N (k.val + 1) - arcSubdivNode L U N k.val) / 2 = h := by
        rw [arcSubdivNode_succ_sub]
        dsimp [h]
        ring
      rw [circleTangentPoint_def, hh_diff]
      dsimp only [m]
      have heq : (Real.cos m / Real.cos h) ^ 2 + (Real.sin m / Real.cos h) ^ 2 =
          1 / Real.cos h ^ 2 := by
        calc
          (Real.cos m / Real.cos h) ^ 2 + (Real.sin m / Real.cos h) ^ 2
            = (Real.cos m ^ 2 + Real.sin m ^ 2) / Real.cos h ^ 2 := by ring
          _ = 1 / Real.cos h ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      exact heq.le
    · rw [Real.cos_sq_add_sin_sq]
      exact hone_le
    · rw [Real.cos_sq_add_sin_sq]
      exact hone_le
  exact hsub hp

end Soundness

/-! ### 4. Excess Area Monotonicity and Asymptotic Convergence -/

section ExcessArea

/-- Excess area between the `N`-segment outer tangent polytope and the unit-circle sector on
`[L, U]`: `N * tan ((U - L) / (2 * N)) - (U - L) / 2`. -/
@[expose] noncomputable def arcPolytopeExcessArea (L U : ℝ) (N : ℕ) : ℝ :=
  N * Real.tan ((U - L) / (2 * N)) - (U - L) / 2

/-- Definitional unfolding of `PaperLib.Optimization.arcPolytopeExcessArea`. -/
theorem arcPolytopeExcessArea_def (L U : ℝ) (N : ℕ) :
    arcPolytopeExcessArea L U N = N * Real.tan ((U - L) / (2 * N)) - (U - L) / 2 :=
  rfl

/-- Evaluation formula for `PaperLib.Optimization.arcPolytopeExcessArea`. -/
@[simp, grind =]
theorem arcPolytopeExcessArea_apply (L U : ℝ) (N : ℕ) :
    arcPolytopeExcessArea L U N = N * Real.tan ((U - L) / (2 * N)) - (U - L) / 2 :=
  rfl

/-- Chord-referenced polygon area of the `N`-segment outer tangent polytope on `[L, U]`:
`N * tan ((U - L) / (2 * N)) - (1 / 2) * sin (U - L)`. -/
@[expose] noncomputable def arcPolytopeChordArea (L U : ℝ) (N : ℕ) : ℝ :=
  N * Real.tan ((U - L) / (2 * N)) - (1 / 2 : ℝ) * Real.sin (U - L)

/-- Definitional unfolding of `PaperLib.Optimization.arcPolytopeChordArea`. -/
theorem arcPolytopeChordArea_def (L U : ℝ) (N : ℕ) :
    arcPolytopeChordArea L U N =
      N * Real.tan ((U - L) / (2 * N)) - (1 / 2 : ℝ) * Real.sin (U - L) :=
  rfl

/-- Evaluation formula for `PaperLib.Optimization.arcPolytopeChordArea`. -/
@[simp, grind =]
theorem arcPolytopeChordArea_apply (L U : ℝ) (N : ℕ) :
    arcPolytopeChordArea L U N =
      N * Real.tan ((U - L) / (2 * N)) - (1 / 2 : ℝ) * Real.sin (U - L) :=
  rfl

/-- Algebraic relation between the chord-referenced polygon area and sector excess area. -/
theorem arcPolytopeChordArea_eq_excessArea_add (L U : ℝ) (N : ℕ) :
    arcPolytopeChordArea L U N =
      arcPolytopeExcessArea L U N + ((U - L) - Real.sin (U - L)) / 2 := by
  rw [arcPolytopeChordArea_def, arcPolytopeExcessArea_def]
  ring

/-- Comparison between the sector excess area and the chord-referenced polygon area for `L ≤ U`. -/
theorem arcPolytopeExcessArea_le_arcPolytopeChordArea {L U : ℝ} (hLU : L ≤ U) (N : ℕ) :
    arcPolytopeExcessArea L U N ≤ arcPolytopeChordArea L U N := by
  rw [arcPolytopeChordArea_eq_excessArea_add]
  rcases eq_or_lt_of_le hLU with rfl | hlt
  · simp
  · linarith [Real.sin_lt (sub_pos.mpr hlt)]

private lemma strictMonoOn_tan_div :
    StrictMonoOn (fun t ↦ Real.tan t / t) (Set.Ioo 0 (Real.pi / 2)) := by
  have hcont : ContinuousOn (fun t ↦ Real.tan t / t) (Set.Ioo 0 (Real.pi / 2)) := by
    intro x hx
    have hcos : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩).ne'
    exact ContinuousAt.continuousWithinAt
      ((Real.hasDerivAt_tan hcos).div (hasDerivAt_id x) hx.1.ne').continuousAt
  have hderiv : ∀ x ∈ interior (Set.Ioo 0 (Real.pi / 2)),
      HasDerivWithinAt (fun t ↦ Real.tan t / t)
        (((1 / Real.cos x ^ 2) * x - Real.tan x * 1) / x ^ 2)
        (interior (Set.Ioo 0 (Real.pi / 2))) x := by
    intro x hx
    rw [interior_Ioo] at hx
    have hcos : Real.cos x ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩).ne'
    exact ((Real.hasDerivAt_tan hcos).div (hasDerivAt_id x) hx.1.ne').hasDerivWithinAt
  have hpos : ∀ x ∈ interior (Set.Ioo 0 (Real.pi / 2)),
      0 < ((1 / Real.cos x ^ 2) * x - Real.tan x * 1) / x ^ 2 := by
    intro x hx
    rw [interior_Ioo] at hx
    have hx_pos : 0 < x := hx.1
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hx.1], hx.2⟩
    have hsin_lt : Real.sin (2 * x) < 2 * x := Real.sin_lt (by linarith)
    have hnum_eq :
        ((1 / Real.cos x ^ 2) * x - Real.tan x * 1) / x ^ 2 =
          (2 * x - Real.sin (2 * x)) / (2 * x ^ 2 * Real.cos x ^ 2) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hcos_ne : Real.cos x ≠ 0 := hcos_pos.ne'
      field_simp
    rw [hnum_eq]
    exact div_pos (by linarith) (by positivity)
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 (Real.pi / 2)) hcont hderiv hpos

/-- Positivity of the excess area: whenever `L < U`, `0 < N`, and `(U - L) / N < π`,
`0 < PaperLib.Optimization.arcPolytopeExcessArea L U N`. -/
theorem arcPolytopeExcessArea_pos {L U : ℝ} {N : ℕ}
    (hLU : L < U) (hN : 0 < N) (hstep : (U - L) / N < Real.pi) :
    0 < arcPolytopeExcessArea L U N := by
  rw [arcPolytopeExcessArea_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht0 : 0 < (U - L) / (2 * N) := div_pos (sub_pos.mpr hLU) (by positivity)
  have ht_eq : (U - L) / (2 * (N : ℝ)) = ((U - L) / N) / 2 := by ring
  have htpi : (U - L) / (2 * N) < Real.pi / 2 := by linarith
  have htan := Real.lt_tan ht0 htpi
  have hmul : (N : ℝ) * ((U - L) / (2 * N)) < (N : ℝ) * Real.tan ((U - L) / (2 * N)) :=
    mul_lt_mul_of_pos_left htan hNpos
  have hN_mul : (N : ℝ) * ((U - L) / (2 * N)) = (U - L) / 2 := by
    have hN_ne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp
  linarith

/-- Strict monotonicity of excess area reduction: for `L < U`, `0 < N₁ < N₂`, and
`(U - L) / N₁ < π`, `arcPolytopeExcessArea L U N₂ < arcPolytopeExcessArea L U N₁`. -/
theorem arcPolytopeExcessArea_strictAnti {L U : ℝ} {N₁ N₂ : ℕ}
    (hLU : L < U) (hN₁ : 0 < N₁) (hN : N₁ < N₂) (hstep : (U - L) / N₁ < Real.pi) :
    arcPolytopeExcessArea L U N₂ < arcPolytopeExcessArea L U N₁ := by
  have hN₂ : 0 < N₂ := hN₁.trans hN
  have hN₁₂ : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr hN
  set t₁ : ℝ := (U - L) / (2 * N₁)
  set t₂ : ℝ := (U - L) / (2 * N₂)
  have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hLU) (by positivity)
  have ht₂_pos : 0 < t₂ := div_pos (sub_pos.mpr hLU) (by positivity)
  have ht₁_eq : t₁ = ((U - L) / N₁) / 2 := by dsimp [t₁]; ring
  have ht₁_pi : t₁ < Real.pi / 2 := by linarith
  have ht₂_lt : t₂ < t₁ := by
    dsimp [t₁, t₂]
    exact div_lt_div_of_pos_left (sub_pos.mpr hLU) (by positivity) (by linarith)
  have ht₂_pi : t₂ < Real.pi / 2 := ht₂_lt.trans ht₁_pi
  have hratio : Real.tan t₂ / t₂ < Real.tan t₁ / t₁ :=
    strictMonoOn_tan_div ⟨ht₂_pos, ht₂_pi⟩ ⟨ht₁_pos, ht₁_pi⟩ ht₂_lt
  have hrewrite : ∀ {N : ℕ}, 0 < N →
      arcPolytopeExcessArea L U N =
        ((U - L) / 2) * (Real.tan ((U - L) / (2 * N)) / ((U - L) / (2 * N)) - 1) := by
    intro N hN_pos
    rw [arcPolytopeExcessArea_def]
    have hUL_ne : U - L ≠ 0 := (sub_pos.mpr hLU).ne'
    have _hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
    field_simp
  rw [hrewrite hN₂, hrewrite hN₁]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hratio 1) (half_pos (sub_pos.mpr hLU))

/-- Asymptotic convergence of the excess area to `0` as `N → ∞` whenever `L ≤ U`. -/
theorem tendsto_arcPolytopeExcessArea_zero {L U : ℝ} (hLU : L ≤ U) :
    Tendsto (fun N : ℕ ↦ arcPolytopeExcessArea L U N) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hLU with rfl | hlt
  · simp
  · set c : ℝ := (U - L) / 2
    have hc_pos : 0 < c := half_pos (sub_pos.mpr hlt)
    have htan_div : Tendsto (fun x : ℝ ↦ Real.tan x / x) (𝓝[≠] 0) (𝓝 1) := by
      have hcos : Tendsto (fun x : ℝ ↦ (Real.cos x)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
        have h1 : Tendsto Real.cos (𝓝[≠] 0) (𝓝 (Real.cos 0)) :=
          Real.continuous_cos.continuousWithinAt.tendsto
        rw [Real.cos_zero] at h1
        simpa using h1.inv₀ one_ne_zero
      have hmul := Real.tendsto_sin_div_nhdsNE_zero.mul hcos
      rw [mul_one] at hmul
      refine hmul.congr fun x ↦ ?_
      rw [Real.tan_eq_sin_div_cos]
      ring
    have harg : Tendsto (fun N : ℕ ↦ c / (N : ℝ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact div_ne_zero hc_pos.ne' (Nat.cast_ne_zero.mpr (by omega))
    have hcomp : Tendsto (fun N : ℕ ↦ c * (Real.tan (c / (N : ℝ)) / (c / (N : ℝ))) - c)
        atTop (𝓝 0) := by
      have hlim := ((tendsto_const_nhds (x := c)).mul (htan_div.comp harg)).sub_const c
      simpa using hlim
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [arcPolytopeExcessArea_def]
    have _hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have _hc_ne : c ≠ 0 := hc_pos.ne'
    have hdiv_eq : (U - L) / (2 * (N : ℝ)) = c / (N : ℝ) := by dsimp [c]; ring
    rw [hdiv_eq]
    dsimp [c]
    field_simp

end ExcessArea

/-! ### 5. Sharpness Witnesses and Span Counterexample -/

section Witnesses

/-- Sharpness witness: on `[0, π / 2]` with `N = 1`, the sole tangent intersection is `(1, 1)`, so
the arc endpoint `(1, 0) = (cos 0, sin 0)` does not lie in the convex hull of
`{circleTangentPoint 0 (π / 2)}` alone. -/
private theorem arcEndpoint_notMem_convexHull_singleton_tangent_witness :
    ((1 : ℝ), (0 : ℝ)) ∉ convexHull ℝ {circleTangentPoint 0 (Real.pi / 2)} := by
  have hpi4 : (0 + Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have hpi4' : (Real.pi / 2 - 0) / 2 = Real.pi / 4 := by ring
  have hpt : circleTangentPoint 0 (Real.pi / 2) = ((1 : ℝ), (1 : ℝ)) := by
    rw [circleTangentPoint_def, hpi4, hpi4', Real.sin_pi_div_four, Real.cos_pi_div_four]
    simp
  rw [hpt, convexHull_singleton, Set.mem_singleton_iff]
  norm_num

/-- Positive witness on `[0, π / 2]` with `N = 1`: `(1, 0)` and `(cos (π / 4), sin (π / 4))` belong
to `convexHull ℝ (Set.range (arcPolytopeVertices 0 (π / 2) 1))`, and the excess area is strictly
positive (`1 - π / 4 > 0`). -/
private theorem arcPolytopeVertices_quarterCircle_witness :
    ((1 : ℝ), (0 : ℝ)) ∈ convexHull ℝ (Set.range (arcPolytopeVertices 0 (Real.pi / 2) 1)) ∧
    (Real.cos (Real.pi / 4), Real.sin (Real.pi / 4)) ∈
      convexHull ℝ (Set.range (arcPolytopeVertices 0 (Real.pi / 2) 1)) ∧
    0 < arcPolytopeExcessArea 0 (Real.pi / 2) 1 := by
  have hLU : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hstep : (Real.pi / 2 - 0) / (1 : ℕ) < Real.pi := by linarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · simpa using arcPoint_mem_convexHull_arcPolytopeVertices hLU Nat.one_pos hstep
      ⟨le_rfl, hLU⟩
  · exact arcPoint_mem_convexHull_arcPolytopeVertices hLU Nat.one_pos hstep
      ⟨by positivity, by linarith [Real.pi_pos]⟩
  · exact arcPolytopeExcessArea_pos (by linarith [Real.pi_pos]) Nat.one_pos hstep

/-- Counterexample showing sharpness of the `U - L ≤ 2 * π` guard in
`tangent_halfspace_le_of_mem_convexHull_arcPolytopeVertices`: at `L = 0`, `U = 5 * π / 2`,
`N = 3`, the step `(U - L) / N = 5 * π / 6 < π` holds, yet vertex `k = 0` violates the `i = 3`
tangent half-space inequality because `tan (5 * π / 12) > 1`. -/
theorem not_forall_tangent_halfspace_le_of_step_lt_pi :
    ∃ (L U : ℝ) (N i : ℕ) (p : ℝ × ℝ),
      L ≤ U ∧ 0 < N ∧ (U - L) / N < Real.pi ∧ i ≤ N ∧
      p ∈ convexHull ℝ (Set.range (arcPolytopeVertices L U N)) ∧
      1 < Real.cos (arcSubdivNode L U N i) * p.1 + Real.sin (arcSubdivNode L U N i) * p.2 := by
  let L : ℝ := 0
  let U : ℝ := 5 * Real.pi / 2
  let N : ℕ := 3
  let p : ℝ × ℝ := arcPolytopeVertices L U N ((0 : Fin 3).castAdd 2)
  refine ⟨L, U, N, 3, p, by positivity, by omega, ?_, le_rfl,
    subset_convexHull ℝ _ ⟨(0 : Fin 3).castAdd 2, rfl⟩, ?_⟩
  · dsimp [L, U, N]
    linarith [Real.pi_pos]
  · have hx3 : arcSubdivNode L U N 3 = 5 * Real.pi / 2 := by
      simp [L, U, N]
    have hcos3 : Real.cos (arcSubdivNode L U N 3) = 0 := by
      rw [hx3, show (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi_div_two]
    have hsin3 : Real.sin (arcSubdivNode L U N 3) = 1 := by
      rw [hx3, show (5 * Real.pi / 2 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_pi_div_two]
    have hp_val : p = circleTangentPoint 0 (5 * Real.pi / 6) := by
      change arcPolytopeVertices L U N ((0 : Fin 3).castAdd 2) = _
      rw [arcPolytopeVertices_castAdd]
      simp only [Fin.val_zero, zero_add, L, U, N, arcSubdivNode_def]
      congr 1 <;> ring
    have hp2 : p.2 = Real.tan (5 * Real.pi / 12) := by
      rw [hp_val, circleTangentPoint_def]
      dsimp only
      rw [Real.tan_eq_sin_div_cos]
      have hm : (0 + 5 * Real.pi / 6) / 2 = 5 * Real.pi / 12 := by ring
      have hh : (5 * Real.pi / 6 - 0) / 2 = 5 * Real.pi / 12 := by ring
      rw [hm, hh]
    rw [hcos3, hsin3, hp2, zero_mul, one_mul, zero_add]
    have htan_mono : Real.tan (Real.pi / 4) < Real.tan (5 * Real.pi / 12) := by
      refine Real.strictMonoOn_tan ?_ ?_ (by linarith [Real.pi_pos])
      · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rwa [Real.tan_pi_div_four] at htan_mono

end Witnesses

end PaperLib.Optimization
