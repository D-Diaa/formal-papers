module

public import PaperLib.NumericalAnalysis.Interpolation.CubicSpline.C2Spline

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.ComputeDegree

/-!
# Tensor-Product Bicubic Hermite Patches and $C^2$ Spline Surfaces

Rectangular $16$-DOF bicubic Hermite patches (`bicubicCell`), global tensor-product piecewise
bicubic Hermite surfaces (`piecewiseBicubic`), directional $1$-D three-slope `ContDiff ℝ 2`
characterization, and clamped $C^2$ bicubic spline surfaces (`clampedBicubicSpline`).

## Main declarations
* Patch: `PaperLib.CubicSpline.bicubicPolyEval`, `PaperLib.CubicSpline.bicubicCell`,
  `PaperLib.CubicSpline.contDiff_bicubicCell`,
  `PaperLib.CubicSpline.bicubicCell_edge_horiz`,
  `PaperLib.CubicSpline.deriv_snd_bicubicCell_edge_horiz`,
  `PaperLib.CubicSpline.bicubicCell_edge_vert`,
  `PaperLib.CubicSpline.deriv_fst_bicubicCell_edge_vert`,
  `PaperLib.CubicSpline.bicubicCell_corner`,
  `PaperLib.CubicSpline.deriv_mixed_xy_bicubicCell_corner`,
  `PaperLib.CubicSpline.bicubicPolyEval_eq_bicubicCell`,
  `PaperLib.CubicSpline.bicubicCornerJetEquiv`,
  `PaperLib.CubicSpline.bicubicTwistBubble_corner_spec`.
* Global & clamped: `PaperLib.CubicSpline.piecewiseBicubic`,
  `PaperLib.CubicSpline.piecewiseBicubic_swap`,
  `PaperLib.CubicSpline.piecewiseBicubic_eq_bicubicCell_of_mem_Icc`,
  `PaperLib.CubicSpline.contDiff_one_piecewiseBicubic`,
  `PaperLib.CubicSpline.deriv_mixed_xy_piecewiseBicubic_eq_yx`,
  `PaperLib.CubicSpline.continuous_deriv_mixed_piecewiseBicubic`,
  `PaperLib.CubicSpline.contDiff_two_piecewiseBicubic_iff`,
  `PaperLib.CubicSpline.clampedBicubicFxy_eq_swap`,
  `PaperLib.CubicSpline.clampedBicubicSpline`,
  `PaperLib.CubicSpline.contDiff_two_clampedBicubicSpline`,
  `PaperLib.CubicSpline.existsUnique_clampedBicubicDerivs`,
  `PaperLib.CubicSpline.bicubicPolyEval_eq_clampedBicubicSpline`.
-/

public section
noncomputable section

open Filter Polynomial Set
open scoped Matrix Topology

namespace PaperLib.CubicSpline

private lemma fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

private lemma exists_cell_piecewiseHermite {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (t : ℝ) :
    ∃ r : Fin (N + 1), ∀ f d : Fin (N + 2) → ℝ, piecewiseHermite x f d t =
      hermiteCell (x r.castSucc) (x r.succ) (f r.castSucc) (f r.succ)
        (d r.castSucc) (d r.succ) t := by
  classical
  by_cases h0 : t ≤ x 0
  · exact ⟨0, fun f d ↦ piecewiseHermite_eq_hermiteCell_of_le_one hx f d
      (h0.trans (hx (Fin.zero_lt_one : (0 : Fin (N + 2)) < 1)).le)⟩
  · by_cases hex : ∃ k : Fin (N + 1), t ∈ Ioc (x k.castSucc) (x k.succ)
    · obtain ⟨k, hk⟩ := hex
      exact ⟨k, fun f d ↦ piecewiseHermite_eq_hermiteCell_of_mem_Icc hx f d k ⟨hk.1.le, hk.2⟩⟩
    · refine ⟨Fin.last N, fun f d ↦ ?_⟩
      have hne := (hx (Fin.castSucc_lt_succ (i := Fin.last N))).ne
      rw [(piecewiseHermite_def x f d t).2.2 h0 hex, panelHermitePoly_def,
        hermiteCell_eq_eval_hermitePoly hne]

private def piecewiseHermiteLinear {N : ℕ} (x : Fin (N + 2) → ℝ) (s : ℝ) :
    ((Fin (N + 2) → ℝ) × (Fin (N + 2) → ℝ)) →ₗ[ℝ] ℝ where
  toFun p := piecewiseHermite x p.1 p.2 s
  map_add' p q := piecewiseHermite_add x p.1 p.2 q.1 q.2 s
  map_smul' c p := piecewiseHermite_smul x c p.1 p.2 s

private lemma piecewiseHermite_basis_sum {N : ℕ} (x f d : Fin (N + 2) → ℝ) (s : ℝ) :
    piecewiseHermite x f d s = ∑ i : Fin (N + 2), (f i * piecewiseHermite x (Pi.single i 1) 0 s +
      d i * piecewiseHermite x 0 (Pi.single i 1) s) := by
  have hfd : (f, d) = (∑ i : Fin (N + 2), f i • (Pi.single i 1, 0)) +
      ∑ i : Fin (N + 2), d i • (0, Pi.single i 1) :=
    Prod.ext (by ext k; simp [Prod.fst_sum, Pi.single_apply])
      (by ext k; simp [Prod.snd_sum, Pi.single_apply])
  simpa only [piecewiseHermiteLinear, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum,
    LinearMap.map_smul, smul_eq_mul, Finset.sum_add_distrib] using
    congrArg (piecewiseHermiteLinear x s) hfd

/-! ### 1. Bicubic Polynomials and the Rectangular 16-DOF Bicubic Hermite Patch -/

/-- Pointwise evaluation $\sum_{i=0}^3 \sum_{j=0}^3 c_{i,j} x^i y^j$ of a bicubic polynomial. -/
def bicubicPolyEval (c : Fin 4 → Fin 4 → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, c i j * p.1 ^ i.val * p.2 ^ j.val

theorem bicubicPolyEval_apply (c : Fin 4 → Fin 4 → ℝ) (p : ℝ × ℝ) :
    bicubicPolyEval c p = ∑ i : Fin 4, ∑ j : Fin 4, c i j * p.1 ^ i.val * p.2 ^ j.val := by rfl

/-- Arbitrary-order smoothness of `bicubicPolyEval c` on `ℝ × ℝ`. -/
theorem contDiff_bicubicPolyEval {n : WithTop ℕ∞} (c : Fin 4 → Fin 4 → ℝ) :
    ContDiff ℝ n (bicubicPolyEval c) := by
  rw [show bicubicPolyEval c = _ from funext (bicubicPolyEval_apply c)]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (contDiff_const.mul (contDiff_fst.pow i.val)).mul (contDiff_snd.pow j.val)

private lemma hasDerivAt_fst_bicubicPolyEval (c : Fin 4 → Fin 4 → ℝ) (x y : ℝ) :
    HasDerivAt (fun s ↦ bicubicPolyEval c (s, y))
      (∑ i : Fin 4, ∑ j : Fin 4, c i j * (↑i.val * x ^ (i.val - 1)) * y ^ j.val) x := by
  simp only [bicubicPolyEval_apply]; exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum
    fun j _ ↦ ((hasDerivAt_pow i.val x).const_mul (c i j)).mul_const (y ^ j.val)

private lemma hasDerivAt_snd_bicubicPolyEval (c : Fin 4 → Fin 4 → ℝ) (x y : ℝ) :
    HasDerivAt (fun t ↦ bicubicPolyEval c (x, t))
      (∑ i : Fin 4, ∑ j : Fin 4, c i j * x ^ i.val * (↑j.val * y ^ (j.val - 1))) y := by
  simp only [bicubicPolyEval_apply]; exact HasDerivAt.fun_sum fun i _ ↦
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow j.val y).const_mul (c i j * x ^ i.val)

private lemma deriv_mixed_bicubicPolyEval (c : Fin 4 → Fin 4 → ℝ) (x y : ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ bicubicPolyEval c (s, t)) y) x =
      deriv (fun t ↦ deriv (fun s ↦ bicubicPolyEval c (s, t)) x) y := by
  let dx (i : Fin 4) : ℝ := ↑i.val * x ^ (i.val - 1)
  let dy (j : Fin 4) : ℝ := ↑j.val * y ^ (j.val - 1)
  have hxy : HasDerivAt (fun s ↦ ∑ i : Fin 4, ∑ j : Fin 4, c i j * s ^ i.val * dy j)
      (∑ i : Fin 4, ∑ j : Fin 4, c i j * dx i * dy j) x := HasDerivAt.fun_sum fun i _ ↦
    HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pow i.val x).const_mul (c i j)).mul_const (dy j)
  have hyx : HasDerivAt (fun t ↦ ∑ i : Fin 4, ∑ j : Fin 4, c i j * dx i * t ^ j.val)
      (∑ i : Fin 4, ∑ j : Fin 4, c i j * dx i * dy j) y := HasDerivAt.fun_sum fun i _ ↦
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow j.val y).const_mul (c i j * dx i)
  rw [funext fun s ↦ (hasDerivAt_snd_bicubicPolyEval c s y).deriv,
    funext fun t ↦ (hasDerivAt_fst_bicubicPolyEval c x t).deriv, hxy.deriv, hyx.deriv]

section Patch
variable (ax bx ay by_ : ℝ) (f fx fy fxy : Fin 2 → Fin 2 → ℝ)
/-- Rectangular $16$-DOF bicubic Hermite patch on $[a_x, b_x] \times [a_y, b_y]$. -/
def bicubicCell (p : ℝ × ℝ) : ℝ :=
  let hx := bx - ax; let hy := by_ - ay; let ux := (p.1 - ax) / hx; let uy := (p.2 - ay) / hy
  let φx := ![hermiteH0 ux, hermiteH1 ux]; let φy := ![hermiteH0 uy, hermiteH1 uy]
  let ψx := ![hx * hermiteK0 ux, hx * hermiteK1 ux]
  let ψy := ![hy * hermiteK0 uy, hy * hermiteK1 uy]
  ∑ a : Fin 2, ∑ b : Fin 2,
    (f a b * φx a * φy b + fx a b * ψx a * φy b + fy a b * φx a * ψy b + fxy a b * ψx a * ψy b)

theorem bicubicCell_def : bicubicCell ax bx ay by_ f fx fy fxy = fun p ↦
    let hx := bx - ax; let hy := by_ - ay; let ux := (p.1 - ax) / hx; let uy := (p.2 - ay) / hy
    let φx := ![hermiteH0 ux, hermiteH1 ux]; let φy := ![hermiteH0 uy, hermiteH1 uy]
    let ψx := ![hx * hermiteK0 ux, hx * hermiteK1 ux]
    let ψy := ![hy * hermiteK0 uy, hy * hermiteK1 uy]
    ∑ a : Fin 2, ∑ b : Fin 2, (f a b * φx a * φy b + fx a b * ψx a * φy b +
      fy a b * φx a * ψy b + fxy a b * ψx a * ψy b) := by rfl

theorem bicubicCell_apply (p : ℝ × ℝ) :
    bicubicCell ax bx ay by_ f fx fy fxy p =
      let hx := bx - ax; let hy := by_ - ay; let ux := (p.1 - ax) / hx; let uy := (p.2 - ay) / hy
      let φx := ![hermiteH0 ux, hermiteH1 ux]; let φy := ![hermiteH0 uy, hermiteH1 uy]
      let ψx := ![hx * hermiteK0 ux, hx * hermiteK1 ux]
      let ψy := ![hy * hermiteK0 uy, hy * hermiteK1 uy]
      ∑ a : Fin 2, ∑ b : Fin 2, (f a b * φx a * φy b + fx a b * ψx a * φy b +
        fy a b * φx a * ψy b + fxy a b * ψx a * ψy b) := by rfl

/-- Iterated $1$-dimensional Hermite factorization (`y`-then-`x`) of `bicubicCell`. -/
theorem bicubicCell_eq_hermiteCell_x (p : ℝ × ℝ) : bicubicCell ax bx ay by_ f fx fy fxy p =
    hermiteCell ax bx (hermiteCell ay by_ (f 0 0) (f 0 1) (fy 0 0) (fy 0 1) p.2)
      (hermiteCell ay by_ (f 1 0) (f 1 1) (fy 1 0) (fy 1 1) p.2)
      (hermiteCell ay by_ (fx 0 0) (fx 0 1) (fxy 0 0) (fxy 0 1) p.2)
      (hermiteCell ay by_ (fx 1 0) (fx 1 1) (fxy 1 0) (fxy 1 1) p.2) p.1 := by
  simp only [bicubicCell_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hermiteCell_def]; ring

/-- Iterated $1$-dimensional Hermite factorization (`x`-then-`y`) of `bicubicCell`. -/
theorem bicubicCell_eq_hermiteCell_y (p : ℝ × ℝ) : bicubicCell ax bx ay by_ f fx fy fxy p =
    hermiteCell ay by_ (hermiteCell ax bx (f 0 0) (f 1 0) (fx 0 0) (fx 1 0) p.1)
      (hermiteCell ax bx (f 0 1) (f 1 1) (fx 0 1) (fx 1 1) p.1)
      (hermiteCell ax bx (fy 0 0) (fy 1 0) (fxy 0 0) (fxy 1 0) p.1)
      (hermiteCell ax bx (fy 0 1) (fy 1 1) (fxy 0 1) (fxy 1 1) p.1) p.2 := by
  simp only [bicubicCell_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hermiteCell_def]; ring

/-- Additivity of `bicubicCell` in `(f, fx, fy, fxy)`. -/
theorem bicubicCell_add (f₂ fx₂ fy₂ fxy₂ : Fin 2 → Fin 2 → ℝ) (p : ℝ × ℝ) :
    bicubicCell ax bx ay by_ (f + f₂) (fx + fx₂) (fy + fy₂) (fxy + fxy₂) p =
      bicubicCell ax bx ay by_ f fx fy fxy p + bicubicCell ax bx ay by_ f₂ fx₂ fy₂ fxy₂ p := by
  simp only [bicubicCell_apply, Pi.add_apply, Fin.sum_univ_two]; ring

/-- Scalar homogeneity of `bicubicCell` in `(f, fx, fy, fxy)`. -/
theorem bicubicCell_smul (c : ℝ) (p : ℝ × ℝ) :
    bicubicCell ax bx ay by_ (c • f) (c • fx) (c • fy) (c • fxy) p =
      c * bicubicCell ax bx ay by_ f fx fy fxy p := by
  simp only [bicubicCell_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring

/-- Exact reproduction of constant functions by `bicubicCell`. -/
theorem bicubicCell_const (c : ℝ) (p : ℝ × ℝ) :
    bicubicCell ax bx ay by_ (fun _ _ ↦ c) 0 0 0 p = c := by
  rw [bicubicCell_eq_hermiteCell_x]; simp

private def bicubicCellCoeffs : Fin 4 → Fin 4 → ℝ :=
  let φx := ![hermiteCellPoly ax bx 1 0 0 0, hermiteCellPoly ax bx 0 1 0 0]
  let ψx := ![hermiteCellPoly ax bx 0 0 1 0, hermiteCellPoly ax bx 0 0 0 1]
  let φy := ![hermiteCellPoly ay by_ 1 0 0 0, hermiteCellPoly ay by_ 0 1 0 0]
  let ψy := ![hermiteCellPoly ay by_ 0 0 1 0, hermiteCellPoly ay by_ 0 0 0 1]
  fun i j ↦ ∑ a : Fin 2, ∑ b : Fin 2, (f a b * (φx a).coeff i.val * (φy b).coeff j.val +
    fx a b * (ψx a).coeff i.val * (φy b).coeff j.val +
    fy a b * (φx a).coeff i.val * (ψy b).coeff j.val +
    fxy a b * (ψx a).coeff i.val * (ψy b).coeff j.val)

private lemma bicubicCell_eq_bicubicPolyEval_coeffs (p : ℝ × ℝ) :
    bicubicCell ax bx ay by_ f fx fy fxy p =
      bicubicPolyEval (bicubicCellCoeffs ax bx ay by_ f fx fy fxy) p := by
  have hev (a b u₀ u₁ v₀ v₁ t : ℝ) : hermiteCell a b u₀ u₁ v₀ v₁ t =
      ∑ i : Fin 4, (hermiteCellPoly a b u₀ u₁ v₀ v₁).coeff i.val * t ^ i.val := by
    let q := hermiteCellPoly a b u₀ u₁ v₀ v₁
    have hq : q.natDegree ≤ 3 := natDegree_hermiteCellPoly_le a b u₀ u₁ v₀ v₁
    have hexp : q = C (q.coeff 3) * X ^ 3 + C (q.coeff 2) * X ^ 2 +
        C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n; match n with
      | 0 | 1 | 2 | 3 => simp
      | k + 4 => rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rw [← eval_hermiteCellPoly]; change q.eval t = _; conv_lhs => rw [hexp]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, eval_add, eval_mul, eval_pow, eval_C, eval_X]; ring
  have hx0 := hev ax bx 1 0 0 0 p.1; have hx1 := hev ax bx 0 1 0 0 p.1
  have hdx0 := hev ax bx 0 0 1 0 p.1; have hdx1 := hev ax bx 0 0 0 1 p.1
  have hy0 := hev ay by_ 1 0 0 0 p.2; have hy1 := hev ay by_ 0 1 0 0 p.2
  have hdy0 := hev ay by_ 0 0 1 0 p.2; have hdy1 := hev ay by_ 0 0 0 1 p.2
  simp only [hermiteCell_def, one_mul, zero_mul, add_zero, zero_add]
    at hx0 hx1 hdx0 hdx1 hy0 hy1 hdy0 hdy1
  simp only [bicubicCell_apply, bicubicPolyEval_apply, bicubicCellCoeffs, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx1, hdx0, hdx1, hy0, hy1, hdy0, hdy1,
    Fin.sum_univ_four]; ring

/-- Arbitrary-order $C^\infty$ smoothness (`ContDiff ℝ n`) of `bicubicCell`. -/
theorem contDiff_bicubicCell {n : WithTop ℕ∞} :
    ContDiff ℝ n (bicubicCell ax bx ay by_ f fx fy fxy) := by
  rw [funext (bicubicCell_eq_bicubicPolyEval_coeffs ax bx ay by_ f fx fy fxy)]
  exact contDiff_bicubicPolyEval _

/-- Global mixed-partial symmetry $\partial_x \partial_y Q = \partial_y \partial_x Q$. -/
theorem deriv_mixed_xy_bicubicCell_eq_yx (p : ℝ × ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ bicubicCell ax bx ay by_ f fx fy fxy (x, y)) p.2) p.1 =
      deriv (fun y ↦ deriv (fun x ↦ bicubicCell ax bx ay by_ f fx fy fxy (x, y)) p.1) p.2 := by
  simp only [bicubicCell_eq_bicubicPolyEval_coeffs]; exact deriv_mixed_bicubicPolyEval _ p.1 p.2
end Patch

section NondegPatch
variable {ax bx ay by_ : ℝ} {f fx fy fxy : Fin 2 → Fin 2 → ℝ}
/-- Horizontal edge trace compatibility along `(x, if b = 0 then ay else by_)` (`ay ≠ by_`). -/
theorem bicubicCell_edge_horiz (hay : ay ≠ by_) (b : Fin 2) (x : ℝ) :
    bicubicCell ax bx ay by_ f fx fy fxy (x, if b = 0 then ay else by_) =
      hermiteCell ax bx (f 0 b) (f 1 b) (fx 0 b) (fx 1 b) x := by
  rw [bicubicCell_eq_hermiteCell_y]; fin_cases b <;> simp [hermiteCell_right hay]

/-- Horizontal edge normal-derivative compatibility $\partial_y Q(x, y_b)$ (`ay ≠ by_`). -/
theorem deriv_snd_bicubicCell_edge_horiz (hay : ay ≠ by_) (b : Fin 2) (x : ℝ) :
    deriv (fun y ↦ bicubicCell ax bx ay by_ f fx fy fxy (x, y)) (if b = 0 then ay else by_) =
      hermiteCell ax bx (fy 0 b) (fy 1 b) (fxy 0 b) (fxy 1 b) x := by
  rw [funext fun y ↦ bicubicCell_eq_hermiteCell_y ax bx ay by_ f fx fy fxy (x, y)]
  fin_cases b <;> simp [deriv_hermiteCell_left hay, deriv_hermiteCell_right hay]

/-- Vertical edge trace compatibility along `(if a = 0 then ax else bx, y)` (`ax ≠ bx`). -/
theorem bicubicCell_edge_vert (hax : ax ≠ bx) (a : Fin 2) (y : ℝ) :
    bicubicCell ax bx ay by_ f fx fy fxy (if a = 0 then ax else bx, y) =
      hermiteCell ay by_ (f a 0) (f a 1) (fy a 0) (fy a 1) y := by
  rw [bicubicCell_eq_hermiteCell_x]; fin_cases a <;> simp [hermiteCell_right hax]

/-- Vertical edge normal-derivative compatibility $\partial_x Q(x_a, y)$ (`ax ≠ bx`). -/
theorem deriv_fst_bicubicCell_edge_vert (hax : ax ≠ bx) (a : Fin 2) (y : ℝ) :
    deriv (fun x ↦ bicubicCell ax bx ay by_ f fx fy fxy (x, y)) (if a = 0 then ax else bx) =
      hermiteCell ay by_ (fx a 0) (fx a 1) (fxy a 0) (fxy a 1) y := by
  rw [funext fun x ↦ bicubicCell_eq_hermiteCell_x ax bx ay by_ f fx fy fxy (x, y)]
  fin_cases a <;> simp [deriv_hermiteCell_left hax, deriv_hermiteCell_right hax]

/-- Exact corner value interpolation at all four corners `(a, b) : Fin 2 × Fin 2`. -/
theorem bicubicCell_corner (hax : ax ≠ bx) (hay : ay ≠ by_) (a b : Fin 2) :
    bicubicCell ax bx ay by_ f fx fy fxy (if a = 0 then ax else bx, if b = 0 then ay else by_) =
      f a b := by rw [bicubicCell_edge_horiz hay]; fin_cases a <;> simp [hermiteCell_right hax]

/-- Exact corner `x`-partial derivative interpolation at all four corners `(a, b)`. -/
theorem deriv_fst_bicubicCell_corner (hax : ax ≠ bx) (hay : ay ≠ by_) (a b : Fin 2) :
    deriv (fun x ↦ bicubicCell ax bx ay by_ f fx fy fxy (x, if b = 0 then ay else by_))
      (if a = 0 then ax else bx) = fx a b := by
  rw [deriv_fst_bicubicCell_edge_vert hax]; fin_cases b <;> simp [hermiteCell_right hay]

/-- Exact corner `y`-partial derivative interpolation at all four corners `(a, b)`. -/
theorem deriv_snd_bicubicCell_corner (hax : ax ≠ bx) (hay : ay ≠ by_) (a b : Fin 2) :
    deriv (fun y ↦ bicubicCell ax bx ay by_ f fx fy fxy (if a = 0 then ax else bx, y))
      (if b = 0 then ay else by_) = fy a b := by
  rw [deriv_snd_bicubicCell_edge_horiz hay]; fin_cases a <;> simp [hermiteCell_right hax]

/-- Exact corner mixed partial derivative $\partial_x \partial_y Q = f^{xy}_{ab}$ at `(a, b)`. -/
theorem deriv_mixed_xy_bicubicCell_corner (hax : ax ≠ bx) (hay : ay ≠ by_) (a b : Fin 2) :
    deriv (fun x ↦ deriv (fun y ↦ bicubicCell ax bx ay by_ f fx fy fxy (x, y))
        (if b = 0 then ay else by_)) (if a = 0 then ax else bx) = fxy a b := by
  rw [funext (deriv_snd_bicubicCell_edge_horiz hay b)]
  fin_cases a <;> simp [deriv_hermiteCell_left hax, deriv_hermiteCell_right hax]

/-- Exact corner mixed partial derivative $\partial_y \partial_x Q = f^{xy}_{ab}$ at `(a, b)`. -/
theorem deriv_mixed_yx_bicubicCell_corner (hax : ax ≠ bx) (hay : ay ≠ by_) (a b : Fin 2) :
    deriv (fun y ↦ deriv (fun x ↦ bicubicCell ax bx ay by_ f fx fy fxy (x, y))
        (if a = 0 then ax else bx)) (if b = 0 then ay else by_) = fxy a b := by
  rw [← deriv_mixed_xy_bicubicCell_eq_yx ax bx ay by_ f fx fy fxy
    (if a = 0 then ax else bx, if b = 0 then ay else by_)]
  exact deriv_mixed_xy_bicubicCell_corner hax hay a b

private lemma hermiteCell_of_cubic_sum {a b : ℝ} (hab : a ≠ b) (w : Fin 4 → ℝ) {g : ℝ → ℝ}
    (hg : ∀ s, ∑ i : Fin 4, w i * s ^ i.val = g s) (t : ℝ) :
    g t = hermiteCell a b (g a) (g b) (deriv g a) (deriv g b) t := by
  let P : Polynomial ℝ := ∑ i : Fin 4, C (w i) * X ^ i.val
  have hdeg : P.natDegree ≤ 3 := by
    simp only [P, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]; compute_degree!
  have hev (u : ℝ) : P.eval u = g u := by
    rw [← hg u]; simp only [P, Fin.sum_univ_four, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have hder (u : ℝ) : P.derivative.eval u = deriv g u := by
    rw [← funext hev]; exact (P.hasDerivAt u).deriv.symm
  simpa only [hev, hder] using eval_eq_hermiteCell_of_natDegree_le_three hab hdeg t

private lemma eq_of_sum_fin_four_eq {u v : Fin 4 → ℝ}
    (h : ∀ t : ℝ, ∑ i : Fin 4, u i * t ^ i.val = ∑ i : Fin 4, v i * t ^ i.val) : u = v := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl] at h0 h1 hm1 h2; norm_num at h0 h1 hm1 h2
  ext ⟨k, hk⟩; interval_cases k <;> [exact (by linarith : u 0 = v 0);
    exact (by linarith : u 1 = v 1); exact (by linarith : u 2 = v 2);
    exact (by linarith : u 3 = v 3)]

/-- Injectivity of `bicubicPolyEval` on `Fin 4 → Fin 4 → ℝ`. -/
theorem bicubicPolyEval_injective {c₁ c₂ : Fin 4 → Fin 4 → ℝ}
    (h : bicubicPolyEval c₁ = bicubicPolyEval c₂) : c₁ = c₂ := by
  have hrow (y : ℝ) : (fun i : Fin 4 ↦ ∑ j : Fin 4, c₁ i j * y ^ j.val) =
      fun i : Fin 4 ↦ ∑ j : Fin 4, c₂ i j * y ^ j.val := eq_of_sum_fin_four_eq fun x ↦ by
    have hx := congr_fun h (x, y); simp only [bicubicPolyEval_apply, Fin.sum_univ_four] at hx ⊢
    linarith
  ext i j; exact congr_fun (eq_of_sum_fin_four_eq fun y ↦ congr_fun (hrow y) i) j

/-- **Bicubic Polynomial Reproduction**: for `ax ≠ bx` and `ay ≠ by_`, every `bicubicPolyEval c`
coincides everywhere on `ℝ × ℝ` with `bicubicCell` of its $16$ corner values and partials. -/
theorem bicubicPolyEval_eq_bicubicCell (hax : ax ≠ bx) (hay : ay ≠ by_)
    (c : Fin 4 → Fin 4 → ℝ) (p : ℝ × ℝ) : bicubicPolyEval c p = bicubicCell ax bx ay by_
      (fun a b ↦ bicubicPolyEval c (if a = 0 then ax else bx, if b = 0 then ay else by_))
      (fun a b ↦ deriv (fun s ↦ bicubicPolyEval c (s, if b = 0 then ay else by_))
        (if a = 0 then ax else bx))
      (fun a b ↦ deriv (fun t ↦ bicubicPolyEval c (if a = 0 then ax else bx, t))
        (if b = 0 then ay else by_))
      (fun a b ↦ deriv (fun s ↦ deriv (fun t ↦ bicubicPolyEval c (s, t))
          (if b = 0 then ay else by_)) (if a = 0 then ax else bx)) p := by
  let q := bicubicPolyEval c
  have hqx (y x : ℝ) := hermiteCell_of_cubic_sum hax (fun i ↦ ∑ j, c i j * y ^ j.val)
    (g := fun s ↦ q (s, y))
    (fun s ↦ by simp only [q, bicubicPolyEval_apply, Fin.sum_univ_four]; ring) x
  have hqy (x y : ℝ) := hermiteCell_of_cubic_sum hay (fun j ↦ ∑ i, c i j * x ^ i.val)
    (g := fun t ↦ q (x, t))
    (fun t ↦ by simp only [q, bicubicPolyEval_apply, Fin.sum_univ_four]; ring) y
  have hqxy (x y : ℝ) : deriv (fun s ↦ q (s, y)) x =
      hermiteCell ay by_ (deriv (fun s ↦ q (s, ay)) x) (deriv (fun s ↦ q (s, by_)) x)
        (deriv (fun s ↦ deriv (fun t ↦ q (s, t)) ay) x)
        (deriv (fun s ↦ deriv (fun t ↦ q (s, t)) by_) x) y := by
    have hraw := hermiteCell_of_cubic_sum hay
      (fun j ↦ ∑ i : Fin 4, c i j * (↑i.val * x ^ (i.val - 1)))
      (g := fun t ↦ deriv (fun s ↦ q (s, t)) x) (fun t ↦ by
        rw [show deriv (fun s ↦ q (s, t)) x = _ from (hasDerivAt_fst_bicubicPolyEval c x t).deriv]
        simp only [Fin.sum_univ_four]; ring) y
    have hsym (v : ℝ) : deriv (fun t ↦ deriv (fun s ↦ q (s, t)) x) v =
        deriv (fun s ↦ deriv (fun t ↦ q (s, t)) v) x := (deriv_mixed_bicubicPolyEval c x v).symm
    simpa only [hsym] using hraw
  rw [bicubicCell_eq_hermiteCell_x]; simp only [fin2_one_ne_zero, ↓reduceIte]; change q p = _
  rw [← hqy ax p.2, ← hqy bx p.2, ← hqxy ax p.2, ← hqxy bx p.2]; exact hqx p.2 p.1

private def cornerJet (ax bx ay by_ : ℝ) (c : Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 2 → Fin 2 → ℝ :=
  ![fun a b ↦ bicubicPolyEval c (if a = 0 then ax else bx, if b = 0 then ay else by_),
    fun a b ↦ deriv (fun s ↦ bicubicPolyEval c (s, if b = 0 then ay else by_))
      (if a = 0 then ax else bx),
    fun a b ↦ deriv (fun t ↦ bicubicPolyEval c (if a = 0 then ax else bx, t))
      (if b = 0 then ay else by_),
    fun a b ↦ deriv (fun s ↦ deriv (fun t ↦ bicubicPolyEval c (s, t))
        (if b = 0 then ay else by_)) (if a = 0 then ax else bx)]

/-- **Bicubic 16-Jet Linear Equivalence** at `{ax, bx} × {ay, by_}` (`ax ≠ bx`, `ay ≠ by_`). -/
def bicubicCornerJetEquiv (hax : ax ≠ bx) (hay : ay ≠ by_) :
    (Fin 4 → Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → Fin 2 → Fin 2 → ℝ) :=
  LinearEquiv.symm
    { toFun := fun J ↦ bicubicCellCoeffs ax bx ay by_ (J 0) (J 1) (J 2) (J 3)
      map_add' := fun _ _ ↦ by
        ext i j; simp only [bicubicCellCoeffs, Pi.add_apply, Fin.sum_univ_two]; ring
      map_smul' := fun _ _ ↦ by
        ext i j; simp only [bicubicCellCoeffs, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Fin.sum_univ_two]; ring
      invFun := cornerJet ax bx ay by_
      left_inv := fun J ↦ by
        have hfun := funext fun p ↦ (bicubicCell_eq_bicubicPolyEval_coeffs ax bx ay by_
          (J 0) (J 1) (J 2) (J 3) p).symm
        ext k a b; dsimp only [cornerJet]; rw [hfun]; fin_cases k <;>
          [exact bicubicCell_corner hax hay a b; exact deriv_fst_bicubicCell_corner hax hay a b;
            exact deriv_snd_bicubicCell_corner hax hay a b;
            exact deriv_mixed_xy_bicubicCell_corner hax hay a b]
      right_inv := fun c ↦ bicubicPolyEval_injective (funext fun p ↦ by
        dsimp only [cornerJet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three]; rw [← bicubicCell_eq_bicubicPolyEval_coeffs]
        exact (bicubicPolyEval_eq_bicubicCell hax hay c p).symm) }

@[simp] theorem bicubicCornerJetEquiv_apply (hax : ax ≠ bx) (hay : ay ≠ by_)
    (c : Fin 4 → Fin 4 → ℝ) : bicubicCornerJetEquiv hax hay c =
      ![fun a b ↦ bicubicPolyEval c (if a = 0 then ax else bx, if b = 0 then ay else by_),
        fun a b ↦ deriv (fun s ↦ bicubicPolyEval c (s, if b = 0 then ay else by_))
          (if a = 0 then ax else bx),
        fun a b ↦ deriv (fun t ↦ bicubicPolyEval c (if a = 0 then ax else bx, t))
          (if b = 0 then ay else by_),
        fun a b ↦ deriv (fun s ↦ deriv (fun t ↦ bicubicPolyEval c (s, t))
            (if b = 0 then ay else by_)) (if a = 0 then ax else bx)] := by rfl

/-- Evaluating `(bicubicCornerJetEquiv hax hay).symm J` recovers `bicubicCell`. -/
theorem bicubicPolyEval_bicubicCornerJetEquiv_symm (hax : ax ≠ bx) (hay : ay ≠ by_)
    (J : Fin 4 → Fin 2 → Fin 2 → ℝ) (p : ℝ × ℝ) :
    bicubicPolyEval ((bicubicCornerJetEquiv hax hay).symm J) p =
      bicubicCell ax bx ay by_ (J 0) (J 1) (J 2) (J 3) p :=
  (bicubicCell_eq_bicubicPolyEval_coeffs ax bx ay by_ (J 0) (J 1) (J 2) (J 3) p).symm

/-- Rectangular bicubic corner-twist bubble $K_0(u(x)) K_0(v(y))$ at `(ax, ay)`. -/
def bicubicTwistBubble (ax bx ay by_ : ℝ) (p : ℝ × ℝ) : ℝ :=
  hermiteK0 ((p.1 - ax) / (bx - ax)) * hermiteK0 ((p.2 - ay) / (by_ - ay))

theorem bicubicTwistBubble_apply (ax bx ay by_ : ℝ) (p : ℝ × ℝ) :
    bicubicTwistBubble ax bx ay by_ p =
      hermiteK0 ((p.1 - ax) / (bx - ax)) * hermiteK0 ((p.2 - ay) / (by_ - ay)) := by rfl

/-- `bicubicTwistBubble` vanishes with `∂_x, ∂_y` at corners with nonzero twist at `(ax, ay)`. -/
theorem bicubicTwistBubble_corner_spec (hax : ax ≠ bx) (hay : ay ≠ by_) :
    let B := bicubicTwistBubble ax bx ay by_
    (∀ a b : Fin 2, B (if a = 0 then ax else bx, if b = 0 then ay else by_) = 0 ∧
      deriv (fun x ↦ B (x, if b = 0 then ay else by_)) (if a = 0 then ax else bx) = 0 ∧
      deriv (fun y ↦ B (if a = 0 then ax else bx, y)) (if b = 0 then ay else by_) = 0) ∧
    deriv (fun x ↦ deriv (fun y ↦ B (x, y)) ay) ax = ((bx - ax) * (by_ - ay))⁻¹ ∧
    deriv (fun x ↦ deriv (fun y ↦ B (x, y)) ay) ax ≠ 0 := by
  have hbx : bx - ax ≠ 0 := sub_ne_zero.mpr hax.symm
  have hby : by_ - ay ≠ 0 := sub_ne_zero.mpr hay.symm
  let tw : Fin 2 → Fin 2 → ℝ := fun a b ↦ if a = 0 ∧ b = 0 then ((bx - ax) * (by_ - ay))⁻¹ else 0
  have hB : bicubicTwistBubble ax bx ay by_ = bicubicCell ax bx ay by_ 0 0 0 tw := by
    ext p; simp only [bicubicTwistBubble_apply, bicubicCell_apply, tw, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, fin2_one_ne_zero, and_self,
      and_false, false_and, ↓reduceIte, zero_mul, add_zero, zero_add]; field_simp [hbx, hby]
  have hmix : deriv (fun x ↦ deriv (fun y ↦ bicubicCell ax bx ay by_ 0 0 0 tw (x, y)) ay) ax =
      ((bx - ax) * (by_ - ay))⁻¹ := by
    simpa [tw] using
      deriv_mixed_xy_bicubicCell_corner (f := 0) (fx := 0) (fy := 0) (fxy := tw) hax hay 0 0
  refine ⟨fun a b ↦ ?_, by rw [hB]; exact hmix,
    by rw [hB, hmix]; exact inv_ne_zero (mul_ne_zero hbx hby)⟩
  rw [hB]; exact ⟨bicubicCell_corner hax hay a b, deriv_fst_bicubicCell_corner hax hay a b,
    deriv_snd_bicubicCell_corner hax hay a b⟩
end NondegPatch

/-! ### 2. Global Tensor-Product Piecewise Bicubic Hermite Surface -/

section GlobalDefs
variable {Nx Ny : ℕ} (x : Fin (Nx + 2) → ℝ) (y : Fin (Ny + 2) → ℝ)
  (f fx fy fxy : Fin (Nx + 2) → Fin (Ny + 2) → ℝ)
/-- Global tensor-product piecewise bicubic Hermite surface on grids `x` and `y`. -/
def piecewiseBicubic (p : ℝ × ℝ) : ℝ :=
  piecewiseHermite x (fun i ↦ piecewiseHermite y (f i) (fy i) p.2)
    (fun i ↦ piecewiseHermite y (fx i) (fxy i) p.2) p.1

theorem piecewiseBicubic_apply (p : ℝ × ℝ) : piecewiseBicubic x y f fx fy fxy p =
    piecewiseHermite x (fun i ↦ piecewiseHermite y (f i) (fy i) p.2)
      (fun i ↦ piecewiseHermite y (fx i) (fxy i) p.2) p.1 := by rfl

/-- **Tensor-Product Transpose Symmetry (`x`-then-`y` equals `y`-then-`x`)** on `ℝ × ℝ`. -/
theorem piecewiseBicubic_eq_piecewiseHermite_y (hx : StrictMono x) (hy : StrictMono y)
    (p : ℝ × ℝ) : piecewiseBicubic x y f fx fy fxy p =
    piecewiseHermite y (fun j ↦ piecewiseHermite x (fun i ↦ f i j) (fun i ↦ fx i j) p.1)
      (fun j ↦ piecewiseHermite x (fun i ↦ fy i j) (fun i ↦ fxy i j) p.1) p.2 := by
  obtain ⟨r, hr⟩ := exists_cell_piecewiseHermite hx p.1
  obtain ⟨s, hs⟩ := exists_cell_piecewiseHermite hy p.2
  rw [piecewiseBicubic_apply, hr, hs, hs, hs, hs, hs]; simp only [hr]
  let ix : Fin 2 → Fin (Nx + 2) := fun a ↦ if a = 0 then r.castSucc else r.succ
  let iy : Fin 2 → Fin (Ny + 2) := fun b ↦ if b = 0 then s.castSucc else s.succ
  simpa only [ix, iy, fin2_one_ne_zero, ↓reduceIte] using
    (bicubicCell_eq_hermiteCell_x (x r.castSucc) (x r.succ) (y s.castSucc) (y s.succ)
      (fun a b ↦ f (ix a) (iy b)) (fun a b ↦ fx (ix a) (iy b))
      (fun a b ↦ fy (ix a) (iy b)) (fun a b ↦ fxy (ix a) (iy b)) p).symm.trans
    (bicubicCell_eq_hermiteCell_y _ _ _ _ _ _ _ _ p)

/-- Coordinate-swap symmetry of `piecewiseBicubic` under `Prod.swap`. -/
theorem piecewiseBicubic_swap (hx : StrictMono x) (hy : StrictMono y) (p : ℝ × ℝ) :
    piecewiseBicubic x y f fx fy fxy p =
    piecewiseBicubic y x (fun j i ↦ f i j) (fun j i ↦ fy i j)
      (fun j i ↦ fx i j) (fun j i ↦ fxy i j) p.swap :=
  piecewiseBicubic_eq_piecewiseHermite_y x y f fx fy fxy hx hy p
end GlobalDefs

private def clampedSlopesLinear {N : ℕ} (x : Fin (N + 2) → ℝ) :
    ((Fin (N + 2) → ℝ) × ℝ × ℝ) →ₗ[ℝ] (Fin (N + 2) → ℝ) where
  toFun p := clampedSlopes x p.1 p.2.1 p.2.2
  map_add' p q := by
    have hrhs : clampedSlopeRhs x (p.1 + q.1) (p.2.1 + q.2.1) (p.2.2 + q.2.2) =
        clampedSlopeRhs x p.1 p.2.1 p.2.2 + clampedSlopeRhs x q.1 q.2.1 q.2.2 := by
      ext r; simp only [clampedSlopeRhs_def, Pi.add_apply]
      split_ifs <;> [rfl; rfl; exact slopeGamma_add _ _ _ _ _ _ _ _]
    simp only [Prod.fst_add, Prod.snd_add, clampedSlopes_def, hrhs, Matrix.mulVec_add]
  map_smul' c p := by
    have hrhs : clampedSlopeRhs x (c • p.1) (c * p.2.1) (c * p.2.2) =
        c • clampedSlopeRhs x p.1 p.2.1 p.2.2 := by
      ext r; simp only [clampedSlopeRhs_def, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> [rfl; rfl; exact slopeGamma_smul _ _ _ _ _ _]
    simp [clampedSlopes_def, hrhs, Matrix.mulVec_smul]

private lemma linearMap_clamped_triple {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : ((Fin (N + 2) → ℝ) × ℝ × ℝ) →ₗ[ℝ] E) (g : Fin (N + 2) → ℝ) (a b : ℝ) :
    L (g, a, b) = (∑ k, g k • L (Pi.single k 1, 0, 0)) + a • L (0, 1, 0) + b • L (0, 0, 1) := by
  have hb : (g, a, b) = (∑ k, g k • (Pi.single k 1, 0, 0)) + a • (0, 1, 0) + b • (0, 0, 1) :=
    Prod.ext (by ext m; simp [Prod.fst_sum, Pi.single_apply])
      (Prod.ext (by simp [Prod.snd_sum]) (by simp [Prod.snd_sum]))
  simpa only [map_add, map_sum, LinearMap.map_smul] using congrArg L hb

private lemma clampedSlopes_decomp {N : ℕ} (x g : Fin (N + 2) → ℝ) (a b : ℝ) (i : Fin (N + 2)) :
    clampedSlopes x g a b i = (∑ k, clampedSlopesLinear x (Pi.single k 1, 0, 0) i * g k) +
      clampedSlopesLinear x (0, 1, 0) i * a + clampedSlopesLinear x (0, 0, 1) i * b := by
  have h := congr_fun (linearMap_clamped_triple (clampedSlopesLinear x) g a b) i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  change clampedSlopesLinear x (g, a, b) i = _; rw [h]
  simp only [mul_comm (g _), mul_comm a, mul_comm b]

private lemma clampedCubicSpline_decomp {N : ℕ} (x g : Fin (N + 2) → ℝ) (a b s : ℝ) :
    clampedCubicSpline x g a b s = (∑ k, g k * clampedCubicSpline x (Pi.single k 1) 0 0 s) +
      a * clampedCubicSpline x 0 1 0 s + b * clampedCubicSpline x 0 0 1 s := by
  let L : ((Fin (N + 2) → ℝ) × ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ clampedCubicSpline x p.1 p.2.1 p.2.2 s
      map_add' := fun p q ↦ clampedCubicSpline_add x p.1 q.1 p.2.1 p.2.2 q.2.1 q.2.2 s
      map_smul' := fun c p ↦ clampedCubicSpline_smul x c p.1 p.2.1 p.2.2 s }
  have h := linearMap_clamped_triple L g a b; simp only [smul_eq_mul] at h; exact h

private lemma eq_clampedSlopes_of_contDiff_two {N : ℕ} {x f d : Fin (N + 2) → ℝ}
    (hx : StrictMono x) {s₀ sL : ℝ} (hc2 : ContDiff ℝ 2 (piecewiseHermite x f d))
    (h0 : d 0 = s₀) (hL : d (Fin.last (N + 1)) = sL) : d = clampedSlopes x f s₀ sL :=
  (existsUnique_clampedSlopes hx f s₀ sL).unique ⟨hc2, h0, hL⟩ ⟨contDiff_two_clampedCubicSpline
    hx f s₀ sL, clampedSlopes_zero hx f s₀ sL, clampedSlopes_last hx f s₀ sL⟩

private def threeSlopeRes {N : ℕ} (x f d : Fin (N + 2) → ℝ) (i : Fin N) : ℝ :=
  d i.succ.castSucc - (interiorGamma x f i +
    interiorAlpha x i * d i.succ.succ + interiorBeta x i * d i.castSucc.castSucc)

private lemma threeSlopeRes_hermiteCell {Nx : ℕ} (x : Fin (Nx + 2) → ℝ) (a b : ℝ)
    (f₀ f₁ d₀ d₁ fy₀ fy₁ fxy₀ fxy₁ : Fin (Nx + 2) → ℝ) (i : Fin Nx) (t : ℝ) :
    threeSlopeRes x (fun k ↦ hermiteCell a b (f₀ k) (f₁ k) (fy₀ k) (fy₁ k) t)
        (fun k ↦ hermiteCell a b (d₀ k) (d₁ k) (fxy₀ k) (fxy₁ k) t) i =
      hermiteCell a b (threeSlopeRes x f₀ d₀ i) (threeSlopeRes x f₁ d₁ i)
        (threeSlopeRes x fy₀ fxy₀ i) (threeSlopeRes x fy₁ fxy₁ i) t := by
  have hmul (dxL dxR u v w c : ℝ) : slopeGamma dxL dxR (u * c) (v * c) (w * c) =
      slopeGamma dxL dxR u v w * c := by simp only [mul_comm _ c, slopeGamma_smul]
  simp only [threeSlopeRes, interiorGamma_def, hermiteCell_def, mul_assoc]
  rw [slopeGamma_add, slopeGamma_add, slopeGamma_add, hmul, hmul, hmul, hmul]; ring

private lemma deriv_piecewiseHermite_basis_sum {N : ℕ} {g : Fin (N + 2) → ℝ} (hg : StrictMono g)
    (u v : Fin (N + 2) → ℝ) (s : ℝ) : deriv (piecewiseHermite g u v) s = ∑ i : Fin (N + 2),
      (u i * deriv (piecewiseHermite g (Pi.single i 1) 0) s +
        v i * deriv (piecewiseHermite g 0 (Pi.single i 1)) s) := by
  rw [funext (piecewiseHermite_basis_sum g u v)]; exact (HasDerivAt.fun_sum fun i _ ↦
    ((differentiable_piecewiseHermite hg (Pi.single i 1) 0 s).hasDerivAt.const_mul (u i)).fun_add
      ((differentiable_piecewiseHermite hg 0 (Pi.single i 1) s).hasDerivAt.const_mul (v i))).deriv

section GlobalGrid
variable {Nx Ny : ℕ} {x : Fin (Nx + 2) → ℝ} {y : Fin (Ny + 2) → ℝ}
  {f fx fy fxy : Fin (Nx + 2) → Fin (Ny + 2) → ℝ}
/-- **Cellwise Bicubic Patch Agreement** on each grid rectangle. -/
theorem piecewiseBicubic_eq_bicubicCell_of_mem_Icc (hx : StrictMono x) (hy : StrictMono y)
    (r : Fin (Nx + 1)) (s : Fin (Ny + 1))
    {p : ℝ × ℝ} (hp : p ∈ Icc (x r.castSucc) (x r.succ) ×ˢ Icc (y s.castSucc) (y s.succ)) :
    piecewiseBicubic x y f fx fy fxy p =
      bicubicCell (x r.castSucc) (x r.succ) (y s.castSucc) (y s.succ)
        (fun a b ↦ f (if a = 0 then r.castSucc else r.succ)
          (if b = 0 then s.castSucc else s.succ))
        (fun a b ↦ fx (if a = 0 then r.castSucc else r.succ)
          (if b = 0 then s.castSucc else s.succ))
        (fun a b ↦ fy (if a = 0 then r.castSucc else r.succ)
          (if b = 0 then s.castSucc else s.succ))
        (fun a b ↦ fxy (if a = 0 then r.castSucc else r.succ)
          (if b = 0 then s.castSucc else s.succ)) p := by
  rw [piecewiseBicubic_apply, piecewiseHermite_eq_hermiteCell_of_mem_Icc hx _ _ r hp.1]
  simp only [piecewiseHermite_eq_hermiteCell_of_mem_Icc hy _ _ s hp.2,
    bicubicCell_eq_hermiteCell_x, fin2_one_ne_zero, ↓reduceIte]

/-- **Global $C^1(\mathbb{R}^2)$ Regularity** of `piecewiseBicubic`. -/
theorem contDiff_one_piecewiseBicubic (hx : StrictMono x) (hy : StrictMono y) :
    ContDiff ℝ 1 (piecewiseBicubic x y f fx fy fxy) := by
  rw [show piecewiseBicubic x y f fx fy fxy = fun p ↦ ∑ i : Fin (Nx + 2),
    (piecewiseHermite y (f i) (fy i) p.2 * piecewiseHermite x (Pi.single i 1) 0 p.1 +
      piecewiseHermite y (fx i) (fxy i) p.2 * piecewiseHermite x 0 (Pi.single i 1) p.1) from
    funext fun p ↦ piecewiseHermite_basis_sum x _ _ p.1]
  exact ContDiff.sum fun i _ ↦
    (((contDiff_one_piecewiseHermite hy).comp contDiff_snd).mul
      ((contDiff_one_piecewiseHermite hx).comp contDiff_fst)).add
    (((contDiff_one_piecewiseHermite hy).comp contDiff_snd).mul
      ((contDiff_one_piecewiseHermite hx).comp contDiff_fst))

private def mixedDerivSum (x : Fin (Nx + 2) → ℝ) (y : Fin (Ny + 2) → ℝ)
    (f fx fy fxy : Fin (Nx + 2) → Fin (Ny + 2) → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin (Nx + 2), (deriv (piecewiseHermite y (f i) (fy i)) p.2 *
      deriv (piecewiseHermite x (Pi.single i 1) 0) p.1 +
    deriv (piecewiseHermite y (fx i) (fxy i)) p.2 *
      deriv (piecewiseHermite x 0 (Pi.single i 1)) p.1)

private lemma deriv_snd_piecewiseBicubic_eq (hy : StrictMono y) (s t : ℝ) :
    deriv (fun t' ↦ piecewiseBicubic x y f fx fy fxy (s, t')) t =
      piecewiseHermite x (fun i ↦ deriv (piecewiseHermite y (f i) (fy i)) t)
        (fun i ↦ deriv (piecewiseHermite y (fx i) (fxy i)) t) s := by
  rw [show (fun t' ↦ piecewiseBicubic x y f fx fy fxy (s, t')) = fun t' ↦ ∑ i : Fin (Nx + 2),
    (piecewiseHermite y (f i) (fy i) t' * piecewiseHermite x (Pi.single i 1) 0 s +
      piecewiseHermite y (fx i) (fxy i) t' * piecewiseHermite x 0 (Pi.single i 1) s) from
    funext fun t' ↦ piecewiseHermite_basis_sum x _ _ s, piecewiseHermite_basis_sum x]
  exact (HasDerivAt.fun_sum fun i _ ↦
    ((differentiable_piecewiseHermite hy (f i) (fy i) t).hasDerivAt.mul_const _).fun_add
      ((differentiable_piecewiseHermite hy (fx i) (fxy i) t).hasDerivAt.mul_const _)).deriv

private lemma hasDerivAt_deriv_fst_piecewiseBicubic (hx : StrictMono x) (hy : StrictMono y)
    (p : ℝ × ℝ) : HasDerivAt (fun t ↦ deriv (fun s ↦ piecewiseBicubic x y f fx fy fxy (s, t)) p.1)
      (mixedDerivSum x y f fx fy fxy p) p.2 := by
  rw [show (fun t ↦ deriv (fun s ↦ piecewiseBicubic x y f fx fy fxy (s, t)) p.1) = fun t ↦
    ∑ i : Fin (Nx + 2), (piecewiseHermite y (f i) (fy i) t *
        deriv (piecewiseHermite x (Pi.single i 1) 0) p.1 +
      piecewiseHermite y (fx i) (fxy i) t * deriv (piecewiseHermite x 0 (Pi.single i 1)) p.1) by
    ext t; simp only [piecewiseBicubic_apply]; exact deriv_piecewiseHermite_basis_sum hx _ _ p.1]
  exact HasDerivAt.fun_sum fun i _ ↦
    ((differentiable_piecewiseHermite hy (f i) (fy i) p.2).hasDerivAt.mul_const _).fun_add
      ((differentiable_piecewiseHermite hy (fx i) (fxy i) p.2).hasDerivAt.mul_const _)

private lemma deriv_mixed_xy_eq_sum (hx : StrictMono x) (hy : StrictMono y) (p : ℝ × ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ piecewiseBicubic x y f fx fy fxy (s, t)) p.2) p.1 =
      mixedDerivSum x y f fx fy fxy p := by
  rw [funext fun s ↦ deriv_snd_piecewiseBicubic_eq (f := f) (fx := fx) (fy := fy) (fxy := fxy)
    hy s p.2, deriv_piecewiseHermite_basis_sum hx]; rfl

/-- Existence of the mixed partial derivative $\partial_x (\partial_y S)$ on `ℝ × ℝ`. -/
theorem differentiable_deriv_snd_piecewiseBicubic (hx : StrictMono x) (hy : StrictMono y)
    (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun s ↦ deriv (fun t ↦ piecewiseBicubic x y f fx fy fxy (s, t)) p.2)
      p.1 := by
  rw [funext fun s ↦ deriv_snd_piecewiseBicubic_eq (f := f) (fx := fx) (fy := fy) (fxy := fxy)
    hy s p.2]; exact differentiable_piecewiseHermite hx _ _ p.1

/-- Existence of the mixed partial derivative $\partial_y (\partial_x S)$ on `ℝ × ℝ`. -/
theorem differentiable_deriv_fst_piecewiseBicubic (hx : StrictMono x) (hy : StrictMono y)
    (p : ℝ × ℝ) :
    DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ piecewiseBicubic x y f fx fy fxy (s, t)) p.1)
      p.2 := (hasDerivAt_deriv_fst_piecewiseBicubic hx hy p).differentiableAt

/-- **Mixed Partial Symmetry**: $\partial_x (\partial_y S) = \partial_y (\partial_x S)$. -/
theorem deriv_mixed_xy_piecewiseBicubic_eq_yx (hx : StrictMono x) (hy : StrictMono y)
    (p : ℝ × ℝ) :
    deriv (fun s ↦ deriv (fun t ↦ piecewiseBicubic x y f fx fy fxy (s, t)) p.2) p.1 =
      deriv (fun t ↦ deriv (fun s ↦ piecewiseBicubic x y f fx fy fxy (s, t)) p.1) p.2 := by
  rw [deriv_mixed_xy_eq_sum hx hy, (hasDerivAt_deriv_fst_piecewiseBicubic hx hy p).deriv]

/-- **Global Continuity of the Mixed Partial Derivative** $\partial_x (\partial_y S)$. -/
theorem continuous_deriv_mixed_piecewiseBicubic (hx : StrictMono x) (hy : StrictMono y) :
    Continuous (fun p : ℝ × ℝ ↦
      deriv (fun s ↦ deriv (fun t ↦ piecewiseBicubic x y f fx fy fxy (s, t)) p.2) p.1) := by
  rw [funext (deriv_mixed_xy_eq_sum (f := f) (fx := fx) (fy := fy) (fxy := fxy) hx hy)]
  refine (contDiff_zero (𝕜 := ℝ)).mp (ContDiff.sum fun i _ ↦ (contDiff_zero (𝕜 := ℝ)).mpr ?_)
  exact (((contDiff_one_piecewiseHermite hy).continuous_deriv_one.comp
      continuous_snd).mul
    ((contDiff_one_piecewiseHermite hx).continuous_deriv_one.comp
      continuous_fst)).add
    (((contDiff_one_piecewiseHermite hy).continuous_deriv_one.comp
      continuous_snd).mul
    ((contDiff_one_piecewiseHermite hx).continuous_deriv_one.comp
      continuous_fst))

/-- Horizontal grid-line value slice $s \mapsto S(s, y_j)$. -/
@[simp] theorem piecewiseBicubic_slice_y (hy : StrictMono y) (j : Fin (Ny + 2)) (s : ℝ) :
    piecewiseBicubic x y f fx fy fxy (s, y j) =
      piecewiseHermite x (fun i ↦ f i j) (fun i ↦ fx i j) s := by
  simp [piecewiseBicubic_apply, piecewiseHermite_node hy]

/-- Vertical grid-line value slice $t \mapsto S(x_i, t)$. -/
@[simp] theorem piecewiseBicubic_slice_x (hx : StrictMono x) (i : Fin (Nx + 2)) (t : ℝ) :
    piecewiseBicubic x y f fx fy fxy (x i, t) = piecewiseHermite y (f i) (fy i) t := by
  simp [piecewiseBicubic_apply, piecewiseHermite_node hx]

/-- Horizontal grid-line normal-derivative slice $s \mapsto \partial_y S(s, y_j)$. -/
theorem deriv_snd_piecewiseBicubic_slice_y (hy : StrictMono y) (j : Fin (Ny + 2)) (s : ℝ) :
    deriv (fun t ↦ piecewiseBicubic x y f fx fy fxy (s, t)) (y j) =
      piecewiseHermite x (fun i ↦ fy i j) (fun i ↦ fxy i j) s := by
  rw [deriv_snd_piecewiseBicubic_eq hy s (y j)]; simp [deriv_piecewiseHermite_node hy]

/-- Vertical grid-line normal-derivative slice $t \mapsto \partial_x S(x_i, t)$. -/
theorem deriv_fst_piecewiseBicubic_slice_x (hx : StrictMono x) (i : Fin (Nx + 2)) (t : ℝ) :
    deriv (fun s ↦ piecewiseBicubic x y f fx fy fxy (s, t)) (x i) =
      piecewiseHermite y (fx i) (fxy i) t := by
  simp only [piecewiseBicubic_apply]; exact deriv_piecewiseHermite_node hx _ _ i

/-- Nodal value interpolation $S(x_i, y_j) = f_{i,j}$ at `(i, j)`. -/
theorem piecewiseBicubic_node (hx : StrictMono x) (hy : StrictMono y)
    (i : Fin (Nx + 2)) (j : Fin (Ny + 2)) :
    piecewiseBicubic x y f fx fy fxy (x i, y j) = f i j := by
  rw [piecewiseBicubic_slice_y hy]; exact piecewiseHermite_node hx _ _ i

/-- Nodal `x`-partial derivative interpolation $\partial_x S(x_i, y_j) = f^x_{i,j}$. -/
theorem deriv_fst_piecewiseBicubic_node (hx : StrictMono x) (hy : StrictMono y)
    (i : Fin (Nx + 2)) (j : Fin (Ny + 2)) :
    deriv (fun s ↦ piecewiseBicubic x y f fx fy fxy (s, y j)) (x i) = fx i j := by
  rw [deriv_fst_piecewiseBicubic_slice_x hx]; exact piecewiseHermite_node hy _ _ j

/-- Nodal `y`-partial derivative interpolation $\partial_y S(x_i, y_j) = f^y_{i,j}$. -/
theorem deriv_snd_piecewiseBicubic_node (hx : StrictMono x) (hy : StrictMono y)
    (i : Fin (Nx + 2)) (j : Fin (Ny + 2)) :
    deriv (fun t ↦ piecewiseBicubic x y f fx fy fxy (x i, t)) (y j) = fy i j := by
  rw [deriv_snd_piecewiseBicubic_slice_y hy]; exact piecewiseHermite_node hx _ _ i

/-- Nodal mixed partial derivative $\partial_x \partial_y S(x_i, y_j) = f^{xy}_{i,j}$. -/
theorem deriv_mixed_xy_piecewiseBicubic_node (hx : StrictMono x) (hy : StrictMono y)
    (i : Fin (Nx + 2)) (j : Fin (Ny + 2)) :
    deriv (fun s ↦ deriv (fun t ↦ piecewiseBicubic x y f fx fy fxy (s, t)) (y j)) (x i) =
      fxy i j := by
  rw [funext (deriv_snd_piecewiseBicubic_slice_y hy j)]
  exact deriv_piecewiseHermite_node hx _ _ i

/-- Nodal mixed partial derivative $\partial_y \partial_x S(x_i, y_j) = f^{xy}_{i,j}$. -/
theorem deriv_mixed_yx_piecewiseBicubic_node (hx : StrictMono x) (hy : StrictMono y)
    (i : Fin (Nx + 2)) (j : Fin (Ny + 2)) :
    deriv (fun t ↦ deriv (fun s ↦ piecewiseBicubic x y f fx fy fxy (s, t)) (x i)) (y j) =
      fxy i j := by
  rw [funext (deriv_fst_piecewiseBicubic_slice_x hx i)]
  exact deriv_piecewiseHermite_node hy _ _ j

private def horizThreeSlope {Nx Ny : ℕ} (x : Fin (Nx + 2) → ℝ)
    (f fx fy fxy : Fin (Nx + 2) → Fin (Ny + 2) → ℝ) : Prop :=
  ∀ (j : Fin (Ny + 2)) (i : Fin Nx),
    (fx i.succ.castSucc j = interiorGamma x (fun k ↦ f k j) i +
        interiorAlpha x i * fx i.succ.succ j + interiorBeta x i * fx i.castSucc.castSucc j) ∧
      (fxy i.succ.castSucc j = interiorGamma x (fun k ↦ fy k j) i +
        interiorAlpha x i * fxy i.succ.succ j + interiorBeta x i * fxy i.castSucc.castSucc j)

private lemma horiz_threeSlope_of_contDiffOn_two (hx : StrictMono x) (hy : StrictMono y)
    (hc2 : ContDiffOn ℝ 2 (piecewiseBicubic x y f fx fy fxy)
      (Icc (x 0) (x (Fin.last (Nx + 1))) ×ˢ Icc (y 0) (y (Fin.last (Ny + 1))))) :
    horizThreeSlope x f fx fy fxy := by
  have hcell (s : Fin (Ny + 1)) (i : Fin Nx) :
      threeSlopeRes x (fun k ↦ f k s.castSucc) (fun k ↦ fx k s.castSucc) i = 0 ∧
      threeSlopeRes x (fun k ↦ f k s.succ) (fun k ↦ fx k s.succ) i = 0 ∧
      threeSlopeRes x (fun k ↦ fy k s.castSucc) (fun k ↦ fxy k s.castSucc) i = 0 ∧
      threeSlopeRes x (fun k ↦ fy k s.succ) (fun k ↦ fxy k s.succ) i = 0 := by
    refine eq_zero_of_hermiteCell_eq_zero_on_Icc (a := y s.castSucc) (b := y s.succ)
      (hy (Fin.castSucc_lt_succ (i := s))) fun t ht ↦ ?_; rw [← threeSlopeRes_hermiteCell]
    have htI := Icc_subset_Icc (hy.monotone (Fin.zero_le _)) (hy.monotone (Fin.le_last _)) ht
    have hc2_s : ContDiffOn ℝ 2 (piecewiseHermite x (fun k ↦ piecewiseHermite y (f k) (fy k) t)
        (fun k ↦ piecewiseHermite y (fx k) (fxy k) t)) (Icc (x 0) (x (Fin.last (Nx + 1)))) := by
      simpa only [Function.comp_def, piecewiseBicubic_apply, id_eq] using
        hc2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun u hu ↦ ⟨hu, htI⟩
    rw [funext fun k ↦ (piecewiseHermite_eq_hermiteCell_of_mem_Icc hy (f k) (fy k) s ht).symm,
      funext fun k ↦ (piecewiseHermite_eq_hermiteCell_of_mem_Icc hy (fx k) (fxy k) s ht).symm]
    exact sub_eq_zero.mpr ((contDiffOn_two_piecewiseHermite_iff hx _ _).mp hc2_s i)
  intro j i; refine Fin.lastCases ?_ (fun s ↦ ?_) j
  · obtain ⟨_, h1, _, h2⟩ := hcell (Fin.last Ny) i; rw [Fin.succ_last] at h1 h2
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  · obtain ⟨h1, _, h2, _⟩ := hcell s i; exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

private lemma swap_contDiffOn_two (hx : StrictMono x) (hy : StrictMono y)
    (hc2 : ContDiffOn ℝ 2 (piecewiseBicubic x y f fx fy fxy)
      (Icc (x 0) (x (Fin.last (Nx + 1))) ×ˢ Icc (y 0) (y (Fin.last (Ny + 1))))) :
    ContDiffOn ℝ 2 (piecewiseBicubic y x (fun j i ↦ f i j) (fun j i ↦ fy i j)
      (fun j i ↦ fx i j) (fun j i ↦ fxy i j))
      (Icc (y 0) (y (Fin.last (Ny + 1))) ×ˢ Icc (x 0) (x (Fin.last (Nx + 1)))) := by
  rw [show piecewiseBicubic y x (fun j i ↦ f i j) (fun j i ↦ fy i j)
      (fun j i ↦ fx i j) (fun j i ↦ fxy i j) = (piecewiseBicubic x y f fx fy fxy) ∘ Prod.swap from
    funext fun p : ℝ × ℝ ↦ (piecewiseBicubic_swap x y f fx fy fxy hx hy p.swap).symm]
  exact hc2.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩

private lemma contDiff_two_of_directional_threeSlope (hx : StrictMono x) (hy : StrictMono y)
    (ha : horizThreeSlope x f fx fy fxy) (hb : horizThreeSlope y (fun j i ↦ f i j)
      (fun j i ↦ fy i j) (fun j i ↦ fx i j) (fun j i ↦ fxy i j)) :
    ContDiff ℝ 2 (piecewiseBicubic x y f fx fy fxy) := by
  let F (k : Fin (Nx + 2)) := piecewiseHermite y (f k) (fy k)
  let D (k : Fin (Nx + 2)) := piecewiseHermite y (fx k) (fxy k)
  have hF (k : Fin (Nx + 2)) : ContDiff ℝ 2 (F k) :=
    (contDiff_two_piecewiseHermite_iff hy (f k) (fy k)).mpr fun j ↦ (hb k j).1
  have hD (k : Fin (Nx + 2)) : ContDiff ℝ 2 (D k) :=
    (contDiff_two_piecewiseHermite_iff hy (fx k) (fxy k)).mpr fun j ↦ (hb k j).2
  have hD_eq (t : ℝ) : (fun k ↦ D k t) =
      clampedSlopes x (fun k ↦ F k t) (D 0 t) (D (Fin.last (Nx + 1)) t) := by
    refine eq_clampedSlopes_of_contDiff_two hx
      ((contDiff_two_piecewiseHermite_iff hx _ _).mpr fun i ↦ ?_) rfl rfl
    have h0 (j : Fin (Ny + 2)) : threeSlopeRes x (fun k ↦ f k j) (fun k ↦ fx k j) i = 0 ∧
        threeSlopeRes x (fun k ↦ fy k j) (fun k ↦ fxy k j) i = 0 :=
      ⟨sub_eq_zero.mpr (ha j i).1, sub_eq_zero.mpr (ha j i).2⟩
    obtain ⟨s, hs⟩ := exists_cell_piecewiseHermite hy t
    refine sub_eq_zero.mp (show threeSlopeRes x (fun k ↦ F k t) (fun k ↦ D k t) i = 0 by
      dsimp only [F, D]; simp only [hs]; rw [threeSlopeRes_hermiteCell, (h0 s.castSucc).1,
        (h0 s.succ).1, (h0 s.castSucc).2, (h0 s.succ).2, hermiteCell_const])
  rw [show piecewiseBicubic x y f fx fy fxy = fun p ↦
      (∑ k : Fin (Nx + 2), F k p.2 * clampedCubicSpline x (Pi.single k 1) 0 0 p.1) +
        D 0 p.2 * clampedCubicSpline x 0 1 0 p.1 +
        D (Fin.last (Nx + 1)) p.2 * clampedCubicSpline x 0 0 1 p.1 by
    ext p; rw [piecewiseBicubic_apply]; change piecewiseHermite x (fun k ↦ F k p.2)
      (fun k ↦ D k p.2) p.1 = _
    rw [hD_eq p.2]; exact clampedCubicSpline_decomp x (fun k ↦ F k p.2) _ _ p.1]
  exact ((ContDiff.sum fun k _ ↦ ((hF k).comp contDiff_snd).mul
      ((contDiff_two_clampedCubicSpline hx (Pi.single k 1) 0 0).comp contDiff_fst)).add
    (((hD 0).comp contDiff_snd).mul
      ((contDiff_two_clampedCubicSpline hx 0 1 0).comp contDiff_fst))).add
    (((hD (Fin.last (Nx + 1))).comp contDiff_snd).mul
      ((contDiff_two_clampedCubicSpline hx 0 0 1).comp contDiff_fst))

/-- Equivalence between global `ContDiff ℝ 2` and grid-domain `ContDiffOn ℝ 2`. -/
theorem contDiff_two_piecewiseBicubic_iff_contDiffOn (hx : StrictMono x) (hy : StrictMono y) :
    ContDiff ℝ 2 (piecewiseBicubic x y f fx fy fxy) ↔
      ContDiffOn ℝ 2 (piecewiseBicubic x y f fx fy fxy)
        (Icc (x 0) (x (Fin.last (Nx + 1))) ×ˢ Icc (y 0) (y (Fin.last (Ny + 1)))) :=
  ⟨ContDiff.contDiffOn, fun hc2 ↦ contDiff_two_of_directional_threeSlope hx hy
    (horiz_threeSlope_of_contDiffOn_two hx hy hc2)
    (horiz_threeSlope_of_contDiffOn_two hy hx (swap_contDiffOn_two hx hy hc2))⟩

/-- **Directional Three-Slope Characterization of `ContDiff ℝ 2`** for `piecewiseBicubic`. -/
theorem contDiff_two_piecewiseBicubic_iff (hx : StrictMono x) (hy : StrictMono y) :
    ContDiff ℝ 2 (piecewiseBicubic x y f fx fy fxy) ↔ (∀ (j : Fin (Ny + 2)) (i : Fin Nx),
        (fx i.succ.castSucc j = interiorGamma x (fun k ↦ f k j) i +
            interiorAlpha x i * fx i.succ.succ j + interiorBeta x i * fx i.castSucc.castSucc j) ∧
          (fxy i.succ.castSucc j = interiorGamma x (fun k ↦ fy k j) i +
            interiorAlpha x i * fxy i.succ.succ j +
              interiorBeta x i * fxy i.castSucc.castSucc j)) ∧
      (∀ (i : Fin (Nx + 2)) (j : Fin Ny), (fy i j.succ.castSucc = interiorGamma y (f i) j +
            interiorAlpha y j * fy i j.succ.succ + interiorBeta y j * fy i j.castSucc.castSucc) ∧
          (fxy i j.succ.castSucc = interiorGamma y (fx i) j +
            interiorAlpha y j * fxy i j.succ.succ +
              interiorBeta y j * fxy i j.castSucc.castSucc)) :=
  ⟨fun hc2 ↦ ⟨horiz_threeSlope_of_contDiffOn_two hx hy hc2.contDiffOn,
      horiz_threeSlope_of_contDiffOn_two hy hx (swap_contDiffOn_two hx hy hc2.contDiffOn)⟩,
    fun ⟨ha, hb⟩ ↦ contDiff_two_of_directional_threeSlope hx hy ha hb⟩
end GlobalGrid

/-! ### 3. Clamped $C^2$ Bicubic Spline Surface and Unisolvence -/

section ClampedDefs
variable {Nx Ny : ℕ} (x : Fin (Nx + 2) → ℝ) (y : Fin (Ny + 2) → ℝ)
  (f : Fin (Nx + 2) → Fin (Ny + 2) → ℝ) (fx0 fxN : Fin (Ny + 2) → ℝ)
  (fy0 fyN : Fin (Nx + 2) → ℝ) (fxy00 fxyN0 fxy0N fxyNN : ℝ)
/-- Nodal `x`-slopes `fx` of the clamped $C^2$ bicubic spline along horizontal grid lines. -/
def clampedBicubicFx : Fin (Nx + 2) → Fin (Ny + 2) → ℝ :=
  fun i j ↦ clampedSlopes x (fun k ↦ f k j) (fx0 j) (fxN j) i

theorem clampedBicubicFx_def : clampedBicubicFx x f fx0 fxN =
    fun i j ↦ clampedSlopes x (fun k ↦ f k j) (fx0 j) (fxN j) i := by rfl

/-- Nodal `y`-slopes `fy` of the clamped $C^2$ bicubic spline along vertical grid lines. -/
def clampedBicubicFy : Fin (Nx + 2) → Fin (Ny + 2) → ℝ :=
  fun i j ↦ clampedSlopes y (f i) (fy0 i) (fyN i) j

theorem clampedBicubicFy_def :
    clampedBicubicFy y f fy0 fyN = fun i j ↦ clampedSlopes y (f i) (fy0 i) (fyN i) j := by rfl

/-- Nodal twists `fxy` of the clamped $C^2$ bicubic spline solved first in `x` and then in `y`. -/
def clampedBicubicFxy : Fin (Nx + 2) → Fin (Ny + 2) → ℝ :=
  fun i j ↦ clampedSlopes y (clampedBicubicFx x f fx0 fxN i)
    (clampedSlopes x fy0 fxy00 fxyN0 i) (clampedSlopes x fyN fxy0N fxyNN i) j

theorem clampedBicubicFxy_def : clampedBicubicFxy x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN =
    fun i j ↦ clampedSlopes y (clampedBicubicFx x f fx0 fxN i)
      (clampedSlopes x fy0 fxy00 fxyN0 i) (clampedSlopes x fyN fxy0N fxyNN i) j := by rfl

/-- **Commutation of Clamped Bicubic Twist Computation (`x`-then-`y` equals `y`-then-`x`)**. -/
theorem clampedBicubicFxy_eq_swap (i : Fin (Nx + 2)) (j : Fin (Ny + 2)) :
    clampedBicubicFxy x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN i j =
      clampedSlopes x (fun k ↦ clampedBicubicFy y f fy0 fyN k j)
        (clampedSlopes y fx0 fxy00 fxy0N j) (clampedSlopes y fxN fxyN0 fxyNN j) i := by
  rw [clampedBicubicFxy_def, clampedSlopes_decomp y, clampedSlopes_decomp x]
  simp only [clampedBicubicFx_def, clampedBicubicFy_def, clampedSlopes_decomp x,
    clampedSlopes_decomp y, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, mul_comm (clampedSlopesLinear y _ j) (clampedSlopesLinear x _ i)]; ring

/-- Global clamped $C^2$ bicubic spline surface from grid values, normal slopes, and twists. -/
def clampedBicubicSpline : ℝ × ℝ → ℝ :=
  piecewiseBicubic x y f (clampedBicubicFx x f fx0 fxN) (clampedBicubicFy y f fy0 fyN)
    (clampedBicubicFxy x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN)

theorem clampedBicubicSpline_def :
    clampedBicubicSpline x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN =
      piecewiseBicubic x y f (clampedBicubicFx x f fx0 fxN) (clampedBicubicFy y f fy0 fyN)
        (clampedBicubicFxy x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN) := by rfl
end ClampedDefs

section ClampedGrid
variable {Nx Ny : ℕ} {x : Fin (Nx + 2) → ℝ} {y : Fin (Ny + 2) → ℝ}
  {f : Fin (Nx + 2) → Fin (Ny + 2) → ℝ} {fx0 fxN : Fin (Ny + 2) → ℝ}
  {fy0 fyN : Fin (Nx + 2) → ℝ} {fxy00 fxyN0 fxy0N fxyNN : ℝ}
/-- **Global `ContDiff ℝ 2` Smoothness of `clampedBicubicSpline`**. -/
theorem contDiff_two_clampedBicubicSpline (hx : StrictMono x) (hy : StrictMono y) :
    ContDiff ℝ 2 (clampedBicubicSpline x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN) := by
  rw [clampedBicubicSpline_def, contDiff_two_piecewiseBicubic_iff hx hy]
  refine ⟨fun j i ↦ ⟨?_, ?_⟩, fun i j ↦ ⟨?_, ?_⟩⟩
  · exact (contDiff_two_piecewiseHermite_iff hx _ _).mp
      (contDiff_two_clampedCubicSpline hx _ _ _) i
  · have hrow := funext fun k ↦
      clampedBicubicFxy_eq_swap x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN k j
    have hc2_row : ContDiff ℝ 2 (piecewiseHermite x (fun k ↦ clampedBicubicFy y f fy0 fyN k j)
        (fun k ↦ clampedBicubicFxy x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN k j)) := by
      rw [hrow]; exact contDiff_two_clampedCubicSpline hx _ _ _
    exact (contDiff_two_piecewiseHermite_iff hx _ _).mp hc2_row i
  · exact (contDiff_two_piecewiseHermite_iff hy _ _).mp
      (contDiff_two_clampedCubicSpline hy _ _ _) j
  · exact (contDiff_two_piecewiseHermite_iff hy _ _).mp
      (contDiff_two_clampedCubicSpline hy _ _ _) j

/-- Nodal value interpolation of `clampedBicubicSpline` at `(x i, y j)`. -/
@[simp] theorem clampedBicubicSpline_node (hx : StrictMono x) (hy : StrictMono y)
    (i : Fin (Nx + 2)) (j : Fin (Ny + 2)) :
    clampedBicubicSpline x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN (x i, y j) = f i j := by
  rw [clampedBicubicSpline_def]; exact piecewiseBicubic_node hx hy i j

private def clampedDerivsSpec (fx fy fxy : Fin (Nx + 2) → Fin (Ny + 2) → ℝ) : Prop :=
  ContDiff ℝ 2 (piecewiseBicubic x y f fx fy fxy) ∧
    (∀ j, fx 0 j = fx0 j ∧ fx (Fin.last (Nx + 1)) j = fxN j) ∧
    (∀ i, fy i 0 = fy0 i ∧ fy i (Fin.last (Ny + 1)) = fyN i) ∧
    fxy 0 0 = fxy00 ∧ fxy (Fin.last (Nx + 1)) 0 = fxyN0 ∧
    fxy 0 (Fin.last (Ny + 1)) = fxy0N ∧ fxy (Fin.last (Nx + 1)) (Fin.last (Ny + 1)) = fxyNN

private lemma clamped_derivs_eq_iff {fx fy fxy : Fin (Nx + 2) → Fin (Ny + 2) → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    clampedDerivsSpec (x := x) (y := y) (f := f) (fx0 := fx0) (fxN := fxN) (fy0 := fy0)
      (fyN := fyN) (fxy00 := fxy00) (fxyN0 := fxyN0) (fxy0N := fxy0N) (fxyNN := fxyNN) fx fy fxy ↔
      fx = clampedBicubicFx x f fx0 fxN ∧ fy = clampedBicubicFy y f fy0 fyN ∧
      fxy = clampedBicubicFxy x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN := by
  constructor
  · rintro ⟨hc2, hfx_bd, hfy_bd, hc00, hcN0, hc0N, hcNN⟩
    obtain ⟨ha, hb⟩ := (contDiff_two_piecewiseBicubic_iff hx hy).mp hc2
    have hfx_eq : fx = clampedBicubicFx x f fx0 fxN := funext fun i ↦ funext fun j ↦
      congr_fun (eq_clampedSlopes_of_contDiff_two hx
        ((contDiff_two_piecewiseHermite_iff hx (fun k ↦ f k j) (fun k ↦ fx k j)).mpr
          fun m ↦ (ha j m).1) (hfx_bd j).1 (hfx_bd j).2) i
    have hfy_eq : fy = clampedBicubicFy y f fy0 fyN := funext fun i ↦ funext fun j ↦
      congr_fun (eq_clampedSlopes_of_contDiff_two hy
        ((contDiff_two_piecewiseHermite_iff hy (f i) (fy i)).mpr fun m ↦ (hb i m).1)
        (hfy_bd i).1 (hfy_bd i).2) j
    have hrow (j : Fin (Ny + 2)) (g : Fin (Nx + 2) → ℝ) (hg : ∀ k, fy k j = g k) {a b : ℝ}
        (h0 : fxy 0 j = a) (hL : fxy (Fin.last (Nx + 1)) j = b) :
        (fun i ↦ fxy i j) = clampedSlopes x g a b := eq_clampedSlopes_of_contDiff_two hx (by
      rw [← funext hg]; exact (contDiff_two_piecewiseHermite_iff hx _ (fun k ↦ fxy k j)).mpr
        fun m ↦ (ha j m).2) h0 hL
    have hbot := hrow 0 fy0 (fun k ↦ (hfy_bd k).1) hc00 hcN0
    have htop := hrow (Fin.last (Ny + 1)) fyN (fun k ↦ (hfy_bd k).2) hc0N hcNN
    refine ⟨hfx_eq, hfy_eq, funext fun i ↦ funext fun j ↦ ?_⟩; rw [clampedBicubicFxy_def]
    exact congr_fun (eq_clampedSlopes_of_contDiff_two hy (by
      rw [← hfx_eq]; exact (contDiff_two_piecewiseHermite_iff hy (fx i) (fxy i)).mpr
        fun m ↦ (hb i m).2) (congr_fun hbot i) (congr_fun htop i)) j
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨contDiff_two_clampedBicubicSpline hx hy, fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [clampedBicubicFx_def, clampedBicubicFy_def, clampedBicubicFxy_def,
        clampedSlopes_zero, clampedSlopes_last, hx, hy]

/-- **Clamped $C^2$ Bicubic Spline Surface Unisolvence** for `(fx, fy, fxy)`. -/
theorem existsUnique_clampedBicubicDerivs (hx : StrictMono x) (hy : StrictMono y) :
    ∃! d : (Fin (Nx + 2) → Fin (Ny + 2) → ℝ) ×
        (Fin (Nx + 2) → Fin (Ny + 2) → ℝ) × (Fin (Nx + 2) → Fin (Ny + 2) → ℝ),
      ContDiff ℝ 2 (piecewiseBicubic x y f d.1 d.2.1 d.2.2) ∧
        (∀ j, d.1 0 j = fx0 j ∧ d.1 (Fin.last (Nx + 1)) j = fxN j) ∧
        (∀ i, d.2.1 i 0 = fy0 i ∧ d.2.1 i (Fin.last (Ny + 1)) = fyN i) ∧
        d.2.2 0 0 = fxy00 ∧ d.2.2 (Fin.last (Nx + 1)) 0 = fxyN0 ∧
        d.2.2 0 (Fin.last (Ny + 1)) = fxy0N ∧
        d.2.2 (Fin.last (Nx + 1)) (Fin.last (Ny + 1)) = fxyNN :=
  ⟨(clampedBicubicFx x f fx0 fxN, clampedBicubicFy y f fy0 fyN,
      clampedBicubicFxy x y f fx0 fxN fy0 fyN fxy00 fxyN0 fxy0N fxyNN),
    (clamped_derivs_eq_iff hx hy).mpr ⟨rfl, rfl, rfl⟩,
    fun ⟨_, _, _⟩ hd ↦ by obtain ⟨rfl, rfl, rfl⟩ := (clamped_derivs_eq_iff hx hy).mp hd; rfl⟩

/-- **Clamped Bicubic Polynomial Reproduction** of `bicubicPolyEval c` on `ℝ × ℝ`. -/
theorem bicubicPolyEval_eq_clampedBicubicSpline (hx : StrictMono x) (hy : StrictMono y)
    (c : Fin 4 → Fin 4 → ℝ) (p : ℝ × ℝ) :
    let q := bicubicPolyEval c; let iL := Fin.last (Nx + 1); let jL := Fin.last (Ny + 1)
    q p = clampedBicubicSpline x y (fun i j ↦ q (x i, y j))
      (fun j ↦ deriv (fun s ↦ q (s, y j)) (x 0)) (fun j ↦ deriv (fun s ↦ q (s, y j)) (x iL))
      (fun i ↦ deriv (fun t ↦ q (x i, t)) (y 0)) (fun i ↦ deriv (fun t ↦ q (x i, t)) (y jL))
      (deriv (fun s ↦ deriv (fun t ↦ q (s, t)) (y 0)) (x 0))
      (deriv (fun s ↦ deriv (fun t ↦ q (s, t)) (y 0)) (x iL))
      (deriv (fun s ↦ deriv (fun t ↦ q (s, t)) (y jL)) (x 0))
      (deriv (fun s ↦ deriv (fun t ↦ q (s, t)) (y jL)) (x iL)) p := by
  let q := bicubicPolyEval c
  let qfx := fun i j ↦ deriv (fun s ↦ q (s, y j)) (x i)
  let qfy := fun i j ↦ deriv (fun t ↦ q (x i, t)) (y j)
  let qfxy := fun i j ↦ deriv (fun s ↦ deriv (fun t ↦ q (s, t)) (y j)) (x i)
  have hS_eq : piecewiseBicubic x y (fun i j ↦ q (x i, y j)) qfx qfy qfxy = q := by
    ext pt; obtain ⟨r, hr⟩ := exists_cell_piecewiseHermite hx pt.1
    obtain ⟨s, hs⟩ := exists_cell_piecewiseHermite hy pt.2
    rw [piecewiseBicubic_apply, hr, hs, hs, hs, hs]
    have hcell := @bicubicPolyEval_eq_bicubicCell (x r.castSucc) (x r.succ)
      (y s.castSucc) (y s.succ) (hx (Fin.castSucc_lt_succ (i := r))).ne
      (hy (Fin.castSucc_lt_succ (i := s))).ne c pt; rw [bicubicCell_eq_hermiteCell_x] at hcell
    simpa only [q, qfx, qfy, qfxy, fin2_one_ne_zero, ↓reduceIte] using hcell.symm
  obtain ⟨hqfx, hqfy, hqfxy⟩ := (clamped_derivs_eq_iff (f := fun i j ↦ q (x i, y j))
    (fx := qfx) (fy := qfy) (fxy := qfxy) hx hy).mp
    ⟨by rw [hS_eq]; exact contDiff_bicubicPolyEval c, fun _ ↦ ⟨rfl, rfl⟩,
      fun _ ↦ ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  change q p = _; rw [clampedBicubicSpline_def, ← hqfx, ← hqfy, ← hqfxy, hS_eq]
end ClampedGrid

end PaperLib.CubicSpline
