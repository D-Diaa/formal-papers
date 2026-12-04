module

public import PaperLib.NumericalAnalysis.FiniteElement.BiquadraticQ2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Physical-Cell Biquadratic $Q_2$ Reconstruction, $C^3$ Error Bounds, and Cubic Sharpness

This module establishes physical-cell biquadratic ($Q_2$) interpolation on Cartesian rectangles
$[x_c - h_x / 2, x_c + h_x / 2] \times [y_c - h_y / 2, y_c + h_y / 2]$ and proves sharp third-order
pointwise error estimates for functions valued in an arbitrary real normed space `E`:

1. **One-dimensional $C^3$ quadratic Lagrange error bounds**
   (`FiniteElement.norm_sub_quadLagrange_le`, `FiniteElement.norm_sub_quadLagrange_le_div_72`,
   `FiniteElement.norm_sub_quadLagrange_ref_le`): sharp bound
   $\frac{M}{72 \sqrt{3}}\,h^3$ via `Lagrange.norm_sub_nodalReconstruct_le` and maximization of
   $|s(s^2 - 1)| \le \frac{2}{3\sqrt{3}}$ on $[-1, 1]$, together with exact 1D cubic error and
   sharpness (`FiniteElement.cube_sub_quadLagrange`,
   `FiniteElement.norm_cube_sub_quadLagrange_sharp`).
2. **Physical-cell $Q_2$ reconstruction** (`FiniteElement.q2CellReconstruct`): nodal interpolation,
   constants, linearity, biquadratic polynomial reproduction, inter-element $C^0$ continuity across
   shared vertical and horizontal interfaces, smoothness, and Lebesgue stability $25 / 16$.
3. **Anisotropic $O(h_x^3 + h_y^3)$ and scaled $C^3$ error estimates**
   (`FiniteElement.norm_sub_q2CellReconstruct_le`,
   `FiniteElement.norm_sub_q2CellReconstruct_le_div_72`,
   `FiniteElement.norm_smul_sub_q2CellReconstruct_le`,
   `FiniteElement.norm_sub_q2CellReconstruct_scaled_le`,
   `FiniteElement.norm_smul_sub_q2CellReconstruct_hyperbolic_le`,
   `FiniteElement.norm_sub_q2CellReconstruct_hyperbolic_le`): tensor-product error decomposition
   combining 1D $C^3$ interpolation along slices with the 1D Lebesgue constant $5 / 4$.
4. **Two-dimensional cubic sharpness witnesses** (`FiniteElement.cube_sub_q2CellReconstruct`,
   `FiniteElement.abs_cube_sub_q2CellReconstruct_quarter`,
   `FiniteElement.norm_cube_sub_q2CellReconstruct_sharp`): exact error formula for $f(x, y) = x^3$
   attaining equality in `FiniteElement.norm_sub_q2CellReconstruct_le` at
   $x = x_c + \frac{1}{\sqrt{3}}\frac{h_x}{2}$.

## References

* P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, Classics in Applied
  Mathematics, vol. 40, SIAM, 2002, Chapter 3.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Texts in Applied Mathematics, vol. 15, Springer, 2008, Chapters 3–4.
* E. Isaacson and H. B. Keller, *Analysis of Numerical Methods*, Wiley, 1966, Chapter 6.

## Main declarations

* `FiniteElement.norm_sub_quadLagrange_le`, `FiniteElement.norm_sub_quadLagrange_le_div_72`,
  `FiniteElement.norm_sub_quadLagrange_ref_le`, `FiniteElement.cube_sub_quadLagrange`,
  `FiniteElement.norm_cube_sub_quadLagrange_sharp`.
* `FiniteElement.q2CellReconstruct`, `FiniteElement.q2CellReconstruct_node`,
  `FiniteElement.q2CellReconstruct_biquadratic`,
  `FiniteElement.q2CellReconstruct_match_vertical_edge`,
  `FiniteElement.q2CellReconstruct_match_horizontal_edge`,
  `FiniteElement.norm_q2CellReconstruct_le`.
* `FiniteElement.norm_sub_q2CellReconstruct_le`,
  `FiniteElement.norm_sub_q2CellReconstruct_le_div_72`,
  `FiniteElement.norm_smul_sub_q2CellReconstruct_le`,
  `FiniteElement.norm_sub_q2CellReconstruct_scaled_le`,
  `FiniteElement.norm_smul_sub_q2CellReconstruct_hyperbolic_le`,
  `FiniteElement.norm_sub_q2CellReconstruct_hyperbolic_le`.
* `FiniteElement.cube_sub_q2CellReconstruct`,
  `FiniteElement.abs_cube_sub_q2CellReconstruct_quarter`,
  `FiniteElement.norm_cube_sub_q2CellReconstruct_sharp`.
-/

public section
noncomputable section

namespace FiniteElement

open Set
open scoped ContDiff

/-! ### 1. One-Dimensional $C^3$ Quadratic Lagrange Error Bounds and Sharpness -/

section QuadLagrangeError1D

private lemma abs_mul_sq_sub_one_le {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |s * (s ^ 2 - 1)| ≤ 2 / (3 * Real.sqrt 3) := by
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  have hsq : (s * (s ^ 2 - 1)) ^ 2 ≤ (2 / (3 * Real.sqrt 3)) ^ 2 := by
    rw [div_pow, mul_pow (3 : ℝ), Real.sq_sqrt (by norm_num)]
    have hnonneg : 0 ≤ (1 / 27 : ℝ) * (1 - 3 * s ^ 2) ^ 2 * (4 - 3 * s ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith)
    linarith [show (4 : ℝ) / 27 - s ^ 2 * (s ^ 2 - 1) ^ 2 =
        (1 / 27 : ℝ) * (1 - 3 * s ^ 2) ^ 2 * (4 - 3 * s ^ 2) by ring,
      show (s * (s ^ 2 - 1)) ^ 2 = s ^ 2 * (s ^ 2 - 1) ^ 2 by ring,
      show (2 : ℝ) ^ 2 / (3 ^ 2 * 3) = 4 / 27 by norm_num]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- Sharp one-dimensional quadratic Lagrange interpolation error bound: on
`[xc - h / 2, xc + h / 2]` (`0 < h`), for a `C³` function `f : ℝ → E` with third derivative bounded
in norm by `M`, the pointwise interpolation error is at most `(M / (72 * Real.sqrt 3)) * h ^ 3`. -/
theorem norm_sub_quadLagrange_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xc h M : ℝ} (hh : 0 < h) {f : ℝ → E}
    (hf : ContDiffOn ℝ 3 f (Icc (xc - h / 2) (xc + h / 2)))
    (hM : ∀ t ∈ Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 f (Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc (xc - h / 2) (xc + h / 2)) :
    ‖f x - ∑ a : Fin 3, lagrangeQuadBasis a (2 * (x - xc) / h) •
        f (xc + nodeRef a * (h / 2))‖ ≤ (M / (72 * Real.sqrt 3)) * h ^ 3 := by
  let ξ : Fin 3 → ℝ := fun a ↦ xc + (h / 2) * nodeRef a
  have hξ_inj : Function.Injective ξ := fun i j hij ↦
    injective_nodeRef (mul_left_cancel₀ (by positivity : h / 2 ≠ 0) (add_left_cancel hij))
  have hξ_mem : ∀ a : Fin 3, ξ a ∈ Icc (xc - h / 2) (xc + h / 2) := fun a ↦ by
    have ha := nodeRef_mem_Icc a; dsimp [ξ]; exact ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  let s : ℝ := 2 * (x - xc) / h
  have hs_mem : s ∈ Icc (-1 : ℝ) 1 := by
    dsimp [s]; rw [mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx_eq : x = xc + (h / 2) * s := by dsimp [s]; field_simp [hh.ne']; ring
  have hrecon_eq : Lagrange.nodalReconstruct ξ (fun a ↦ f (ξ a)) x =
      ∑ a : Fin 3, lagrangeQuadBasis a s • f (xc + nodeRef a * (h / 2)) := by
    rw [Lagrange.nodalReconstruct_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have haff := Lagrange.eval_basis_affine (s := Finset.univ) (ξ := nodeRef)
      (t₀ := xc) (dt := h / 2) (by positivity) a s
    rw [← hx_eq] at haff; dsimp [ξ]
    rw [haff, ← lagrangeQuadBasis_eq_lagrangeBasis, mul_comm (h / 2) (nodeRef a)]
  have hf' : ContDiffOn ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) f (Icc (xc - h / 2) (xc + h / 2)) := by
    simpa using hf
  have hrem := Lagrange.norm_sub_nodalReconstruct_le (M := 2) (by linarith) hξ_inj hξ_mem hf' hM hx
  rw [hrecon_eq] at hrem
  have hprod : ∏ a : Fin 3, |x - ξ a| = (h ^ 3 / 8) * |s * (s ^ 2 - 1)| := by
    rw [Fin.prod_univ_three]
    have h0 : x - ξ 0 = (h / 2) * (s + 1) := by dsimp [ξ]; rw [nodeRef_zero, hx_eq]; ring
    have h1 : x - ξ 1 = (h / 2) * s := by dsimp [ξ]; rw [nodeRef_one, hx_eq]; ring
    have h2 : x - ξ 2 = (h / 2) * (s - 1) := by dsimp [ξ]; rw [nodeRef_two, hx_eq]; ring
    rw [h0, h1, h2, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < h / 2),
      show |s * (s ^ 2 - 1)| = |s + 1| * |s| * |s - 1| by rw [← abs_mul, ← abs_mul]; congr 1; ring]
    ring
  have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num
  rw [hprod, hfac] at hrem
  have hcub := abs_mul_sq_sub_one_le hs_mem
  calc ‖f x - ∑ a : Fin 3, lagrangeQuadBasis a s • f (xc + nodeRef a * (h / 2))‖
      ≤ M / 6 * ((h ^ 3 / 8) * |s * (s ^ 2 - 1)|) := hrem
    _ ≤ M / 6 * ((h ^ 3 / 8) * (2 / (3 * Real.sqrt 3))) := by gcongr
    _ = (M / (72 * Real.sqrt 3)) * h ^ 3 := by ring

/-- Rational-constant form of `norm_sub_quadLagrange_le` with bound `(M / 72) * h ^ 3`. -/
theorem norm_sub_quadLagrange_le_div_72 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xc h M : ℝ} (hh : 0 < h) {f : ℝ → E}
    (hf : ContDiffOn ℝ 3 f (Icc (xc - h / 2) (xc + h / 2)))
    (hM : ∀ t ∈ Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 f (Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ M)
    {x : ℝ} (hx : x ∈ Icc (xc - h / 2) (xc + h / 2)) :
    ‖f x - ∑ a : Fin 3, lagrangeQuadBasis a (2 * (x - xc) / h) •
        f (xc + nodeRef a * (h / 2))‖ ≤ (M / 72) * h ^ 3 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x hx)
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  calc ‖f x - ∑ a : Fin 3, lagrangeQuadBasis a (2 * (x - xc) / h) •
          f (xc + nodeRef a * (h / 2))‖
      ≤ (M / (72 * Real.sqrt 3)) * h ^ 3 := norm_sub_quadLagrange_le hh hf hM hx
    _ ≤ (M / 72) * h ^ 3 := by gcongr; linarith

/-- Reference-interval (`[-1, 1]`) specialization of `norm_sub_quadLagrange_le` with constant
`M / (9 * Real.sqrt 3)`. -/
theorem norm_sub_quadLagrange_ref_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : ℝ} {f : ℝ → E} (hf : ContDiffOn ℝ 3 f (Icc (-1 : ℝ) 1))
    (hM : ∀ t ∈ Icc (-1 : ℝ) 1, ‖iteratedDerivWithin 3 f (Icc (-1 : ℝ) 1) t‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ‖f s - ∑ a : Fin 3, lagrangeQuadBasis a s • f (nodeRef a)‖ ≤ M / (9 * Real.sqrt 3) := by
  have h := norm_sub_quadLagrange_le (xc := 0) (h := 2) (by norm_num) (by simpa using hf)
    (by simpa using hM) (by simpa using hs)
  have heq : (∑ a : Fin 3, lagrangeQuadBasis a (2 * (s - 0) / 2) • f (0 + nodeRef a * (2 / 2))) =
      ∑ a : Fin 3, lagrangeQuadBasis a s • f (nodeRef a) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [show 2 * (s - 0) / 2 = s by ring, show 0 + nodeRef a * (2 / 2) = nodeRef a by ring]
  rw [heq] at h
  exact h.trans_eq (by ring)

/-- Exact one-dimensional cubic error formula for $u \mapsto u^3$ on `[xc - h / 2, xc + h / 2]`
(`h ≠ 0`): with $\xi = 2(x - x_c)/h$, the quadratic Lagrange remainder equals
$\frac{h^3}{8}\,\xi(\xi^2 - 1)$. -/
theorem cube_sub_quadLagrange (xc h x : ℝ) (hh : h ≠ 0) :
    let ξ := 2 * (x - xc) / h
    x ^ 3 - ∑ a : Fin 3, lagrangeQuadBasis a ξ * (xc + nodeRef a * (h / 2)) ^ 3 =
      (h ^ 3 / 8) * ξ * (ξ ^ 2 - 1) := by
  intro ξ
  have hx_eq : x = xc + ξ * (h / 2) := by dsimp [ξ]; field_simp [hh]; ring
  calc x ^ 3 - ∑ a : Fin 3, lagrangeQuadBasis a ξ * (xc + nodeRef a * (h / 2)) ^ 3
      = (xc + ξ * (h / 2)) ^ 3 -
          ∑ a : Fin 3, lagrangeQuadBasis a ξ * (xc + nodeRef a * (h / 2)) ^ 3 := by
            nth_rw 1 [hx_eq]
    _ = (h ^ 3 / 8) * ξ * (ξ ^ 2 - 1) := by
          rw [Fin.sum_univ_three]
          simp only [lagrangeQuadBasis_zero, lagrangeQuadBasis_one, lagrangeQuadBasis_two,
            nodeRef_zero, nodeRef_one, nodeRef_two]
          ring

/-- Sharpness witness for `norm_sub_quadLagrange_le`: the cubic $f(u) = u^3$ satisfies `‖f'''‖ ≤ 6`
on `[xc - h / 2, xc + h / 2]` (`0 < h`) and attains `(6 / (72 * Real.sqrt 3)) * h ^ 3` at
$x = x_c + \frac{1}{\sqrt{3}}\frac{h}{2}$. -/
theorem norm_cube_sub_quadLagrange_sharp (xc : ℝ) {h : ℝ} (hh : 0 < h) :
    let f : ℝ → ℝ := fun u ↦ u ^ 3
    let x := xc + (1 / Real.sqrt 3) * (h / 2)
    x ∈ Icc (xc - h / 2) (xc + h / 2) ∧
      ContDiffOn ℝ 3 f (Icc (xc - h / 2) (xc + h / 2)) ∧
      (∀ t ∈ Icc (xc - h / 2) (xc + h / 2),
        ‖iteratedDerivWithin 3 f (Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ 6) ∧
      ‖f x - ∑ a : Fin 3, lagrangeQuadBasis a (2 * (x - xc) / h) •
          f (xc + nodeRef a * (h / 2))‖ = (6 / (72 * Real.sqrt 3)) * h ^ 3 := by
  intro f x
  have hsq3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_le : 1 / Real.sqrt 3 ≤ 1 := (div_le_one (by positivity)).mpr hsq3
  refine ⟨⟨by dsimp [x]; nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg 3)],
      by dsimp [x]; nlinarith⟩,
    (contDiff_id.pow 3).contDiffOn, ?_, ?_⟩
  · intro t ht
    rw [show f = fun u : ℝ ↦ u ^ 3 from rfl,
      iteratedDerivWithin_pow ht (uniqueDiffOn_Icc (by linarith))]; norm_num
  · simp only [smul_eq_mul]
    have hcub := cube_sub_quadLagrange xc h x hh.ne'
    dsimp only at hcub
    have hξ : 2 * (x - xc) / h = 1 / Real.sqrt 3 := by dsimp [x]; field_simp [hh.ne']; ring
    rw [hξ] at hcub
    have hsq : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hval : f x - ∑ a : Fin 3, lagrangeQuadBasis a (2 * (x - xc) / h) *
        f (xc + nodeRef a * (h / 2)) = -((6 / (72 * Real.sqrt 3)) * h ^ 3) := by
      dsimp [f]; rw [hξ, hcub, hsq]; ring
    rw [hval, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]

end QuadLagrangeError1D

/-! ### 2. Physical-Cell `Q₂` Reconstruction and Inter-Element Continuity -/

section CellReconstruct

section Monoid

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Physical-cell $Q_2$ interpolant of `f : ℝ → ℝ → E` on
`[xc - hx / 2, xc + hx / 2] × [yc - hy / 2, yc + hy / 2]`, mapping `(x, y)` to reference
coordinates `(2 * (x - xc) / hx, 2 * (y - yc) / hy)`. -/
def q2CellReconstruct (f : ℝ → ℝ → E) (xc yc hx hy x y : ℝ) : E :=
  q2Reconstruct (fun a b ↦ f (xc + nodeRef a * (hx / 2)) (yc + nodeRef b * (hy / 2)))
    (2 * (x - xc) / hx) (2 * (y - yc) / hy)

/-- Definitional equation for `q2CellReconstruct`. -/
theorem q2CellReconstruct_def (f : ℝ → ℝ → E) (xc yc hx hy x y : ℝ) :
    q2CellReconstruct f xc yc hx hy x y =
      q2Reconstruct (fun a b ↦ f (xc + nodeRef a * (hx / 2)) (yc + nodeRef b * (hy / 2)))
        (2 * (x - xc) / hx) (2 * (y - yc) / hy) := by rfl

/-- Nodal interpolation of `q2CellReconstruct` on a nondegenerate cell (`hx ≠ 0`, `hy ≠ 0`). -/
theorem q2CellReconstruct_node (f : ℝ → ℝ → E) {xc yc hx hy : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (a b : Fin 3) :
    q2CellReconstruct f xc yc hx hy (xc + nodeRef a * (hx / 2)) (yc + nodeRef b * (hy / 2)) =
      f (xc + nodeRef a * (hx / 2)) (yc + nodeRef b * (hy / 2)) := by
  rw [q2CellReconstruct_def,
    show 2 * (xc + nodeRef a * (hx / 2) - xc) / hx = nodeRef a by field_simp [hhx]; ring,
    show 2 * (yc + nodeRef b * (hy / 2) - yc) / hy = nodeRef b by field_simp [hhy]; ring,
    q2Reconstruct_nodeRef]

/-- Constant reproduction for `q2CellReconstruct`. -/
@[simp] theorem q2CellReconstruct_const (c : E) (xc yc hx hy x y : ℝ) :
    q2CellReconstruct (fun _ _ ↦ c) xc yc hx hy x y = c := by
  rw [q2CellReconstruct_def, q2Reconstruct_const]

/-- Zero preservation for `q2CellReconstruct`. -/
@[simp] theorem q2CellReconstruct_zero (xc yc hx hy x y : ℝ) :
    q2CellReconstruct (0 : ℝ → ℝ → E) xc yc hx hy x y = 0 :=
  q2CellReconstruct_const (0 : E) xc yc hx hy x y

/-- Additivity of `q2CellReconstruct` in the sampled field `f`. -/
theorem q2CellReconstruct_add (f g : ℝ → ℝ → E) (xc yc hx hy x y : ℝ) :
    q2CellReconstruct (fun u v ↦ f u v + g u v) xc yc hx hy x y =
      q2CellReconstruct f xc yc hx hy x y + q2CellReconstruct g xc yc hx hy x y := by
  rw [q2CellReconstruct_def, q2CellReconstruct_def, q2CellReconstruct_def, q2Reconstruct_add]

/-- Scalar homogeneity of `q2CellReconstruct` in the sampled field `f`. -/
theorem q2CellReconstruct_smul (c : ℝ) (f : ℝ → ℝ → E) (xc yc hx hy x y : ℝ) :
    q2CellReconstruct (fun u v ↦ c • f u v) xc yc hx hy x y =
      c • q2CellReconstruct f xc yc hx hy x y := by
  rw [q2CellReconstruct_def, q2CellReconstruct_def, q2Reconstruct_smul]

private lemma sum_lagrangeQuadBasis_tensor_row_cell (w f g α : Fin 3 → ℝ) (c : Fin 3 → Fin 3 → E)
    (hax : ∀ j : Fin 3, ∑ b : Fin 3, w b * g b ^ (j : ℕ) = α j) :
    ∑ b : Fin 3, w b • ∑ i : Fin 3, ∑ j : Fin 3, (f i * g b ^ (j : ℕ)) • c i j =
      ∑ i : Fin 3, ∑ j : Fin 3, (f i * α j) • c i j := by
  simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  calc ∑ b : Fin 3, w b * (f i * g b ^ (j : ℕ))
      = f i * ∑ b : Fin 3, w b * g b ^ (j : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = f i * α j := by rw [hax j]

private lemma q2Reconstruct_affine_biquadratic (c : Fin 3 → Fin 3 → E) (cx hx cy hy ξ η : ℝ) :
    let p : ℝ → ℝ → E :=
      fun u v ↦ ∑ i : Fin 3, ∑ j : Fin 3, (u ^ (i : ℕ) * v ^ (j : ℕ)) • c i j
    q2Reconstruct (fun a b ↦ p (cx + nodeRef a * hx) (cy + nodeRef b * hy)) ξ η =
      p (cx + ξ * hx) (cy + η * hy) := by
  intro p; rw [q2Reconstruct_eq_nested]; dsimp [p]
  have hinner : ∀ a : Fin 3,
      (∑ b : Fin 3, lagrangeQuadBasis b η • ∑ i : Fin 3, ∑ j : Fin 3,
          ((cx + nodeRef a * hx) ^ (i : ℕ) * (cy + nodeRef b * hy) ^ (j : ℕ)) • c i j) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((cx + nodeRef a * hx) ^ (i : ℕ) * (cy + η * hy) ^ (j : ℕ)) • c i j := fun a ↦
    sum_lagrangeQuadBasis_tensor_row_cell (fun b ↦ lagrangeQuadBasis b η)
      (fun i ↦ (cx + nodeRef a * hx) ^ (i : ℕ)) (fun b ↦ cy + nodeRef b * hy)
      (fun j ↦ (cy + η * hy) ^ (j : ℕ)) c (fun j ↦ sum_lagrangeQuadBasis_affine_pow j cy hy η)
  simp_rw [hinner, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  calc ∑ a : Fin 3, lagrangeQuadBasis a ξ *
          ((cx + nodeRef a * hx) ^ (i : ℕ) * (cy + η * hy) ^ (j : ℕ))
      = (cy + η * hy) ^ (j : ℕ) *
          ∑ a : Fin 3, lagrangeQuadBasis a ξ * (cx + nodeRef a * hx) ^ (i : ℕ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = (cx + ξ * hx) ^ (i : ℕ) * (cy + η * hy) ^ (j : ℕ) := by
          rw [sum_lagrangeQuadBasis_affine_pow, mul_comm]

/-- Exact reproduction of any biquadratic polynomial on a nondegenerate physical cell
(`hx ≠ 0`, `hy ≠ 0`). -/
theorem q2CellReconstruct_biquadratic (c : Fin 3 → Fin 3 → E) {xc yc hx hy : ℝ}
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) (x y : ℝ) :
    let p : ℝ → ℝ → E :=
      fun u v ↦ ∑ i : Fin 3, ∑ j : Fin 3, (u ^ (i : ℕ) * v ^ (j : ℕ)) • c i j
    q2CellReconstruct p xc yc hx hy x y = p x y := by
  intro p
  rw [q2CellReconstruct_def, q2Reconstruct_affine_biquadratic c xc (hx / 2) yc (hy / 2),
    show xc + 2 * (x - xc) / hx * (hx / 2) = x by field_simp [hhx]; ring,
    show yc + 2 * (y - yc) / hy * (hy / 2) = y by field_simp [hhy]; ring]

/-- Physical-cell $C^0$ continuity across a shared vertical interface `xInt = xcL + hxL / 2 =
xcR - hxR / 2` for two cells sharing `(yc, hy)` and edge nodal values. -/
theorem q2CellReconstruct_match_vertical_edge (fL fR : ℝ → ℝ → E)
    {xcL hxL xcR hxR yc hy xInt : ℝ} (hhxL : hxL ≠ 0) (hhxR : hxR ≠ 0)
    (hL : xcL + hxL / 2 = xInt) (hR : xcR - hxR / 2 = xInt)
    (hmatch : ∀ b : Fin 3,
      fL xInt (yc + nodeRef b * (hy / 2)) = fR xInt (yc + nodeRef b * (hy / 2))) (y : ℝ) :
    q2CellReconstruct fL xcL yc hxL hy xInt y = q2CellReconstruct fR xcR yc hxR hy xInt y := by
  rw [q2CellReconstruct_def, q2CellReconstruct_def,
    show 2 * (xInt - xcL) / hxL = 1 by rw [← hL]; field_simp [hhxL]; ring,
    show 2 * (xInt - xcR) / hxR = -1 by rw [← hR]; field_simp [hhxR]; ring]
  refine q2Reconstruct_match_vertical_edge (fun b ↦ ?_) _
  rw [nodeRef_two, nodeRef_zero, one_mul, neg_one_mul, hL,
    show xcR + -(hxR / 2) = xInt by linarith]
  exact hmatch b

/-- Physical-cell $C^0$ continuity across a shared horizontal interface `yInt = ycB + hyB / 2 =
ycT - hyT / 2` for two cells sharing `(xc, hx)` and edge nodal values. -/
theorem q2CellReconstruct_match_horizontal_edge (fB fT : ℝ → ℝ → E)
    {xc hx ycB hyB ycT hyT yInt : ℝ} (hhyB : hyB ≠ 0) (hhyT : hyT ≠ 0)
    (hB : ycB + hyB / 2 = yInt) (hT : ycT - hyT / 2 = yInt)
    (hmatch : ∀ a : Fin 3,
      fB (xc + nodeRef a * (hx / 2)) yInt = fT (xc + nodeRef a * (hx / 2)) yInt) (x : ℝ) :
    q2CellReconstruct fB xc ycB hx hyB x yInt = q2CellReconstruct fT xc ycT hx hyT x yInt := by
  rw [q2CellReconstruct_def, q2CellReconstruct_def,
    show 2 * (yInt - ycB) / hyB = 1 by rw [← hB]; field_simp [hhyB]; ring,
    show 2 * (yInt - ycT) / hyT = -1 by rw [← hT]; field_simp [hhyT]; ring]
  refine q2Reconstruct_match_horizontal_edge (fun a ↦ ?_) _
  rw [nodeRef_two, nodeRef_zero, one_mul, neg_one_mul, hB,
    show ycT + -(hyT / 2) = yInt by linarith]
  exact hmatch a

end Monoid

section Group

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Subtractivity of `q2CellReconstruct` in the sampled field `f`. -/
theorem q2CellReconstruct_sub (f g : ℝ → ℝ → E) (xc yc hx hy x y : ℝ) :
    q2CellReconstruct (fun u v ↦ f u v - g u v) xc yc hx hy x y =
      q2CellReconstruct f xc yc hx hy x y - q2CellReconstruct g xc yc hx hy x y := by
  rw [q2CellReconstruct_def, q2CellReconstruct_def, q2CellReconstruct_def, q2Reconstruct_sub]

end Group

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `q2CellReconstruct f xc yc hx hy` is jointly `ContDiff ℝ n` on `ℝ × ℝ` for every `n`. -/
theorem contDiff_q2CellReconstruct (f : ℝ → ℝ → E) (xc yc hx hy : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ q2CellReconstruct f xc yc hx hy p.1 p.2) := by
  simp_rw [q2CellReconstruct_def]
  exact (contDiff_q2Reconstruct _ n).comp (by fun_prop :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ (2 * (p.1 - xc) / hx, 2 * (p.2 - yc) / hy)))

/-- Physical-cell Lebesgue stability bound: on `[xc - hx / 2, xc + hx / 2] ×
[yc - hy / 2, yc + hy / 2]` (`hx > 0`, `hy > 0`), if all nine cell nodal values have norm at most
`C`, then `‖q2CellReconstruct f xc yc hx hy x y‖ ≤ (25 / 16) * C`. -/
theorem norm_q2CellReconstruct_le (f : ℝ → ℝ → E) {xc yc hx hy C : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy)
    (hf : ∀ a b : Fin 3, ‖f (xc + nodeRef a * (hx / 2)) (yc + nodeRef b * (hy / 2))‖ ≤ C)
    {x y : ℝ} (hx_mem : x ∈ Icc (xc - hx / 2) (xc + hx / 2))
    (hy_mem : y ∈ Icc (yc - hy / 2) (yc + hy / 2)) :
    ‖q2CellReconstruct f xc yc hx hy x y‖ ≤ (25 / 16 : ℝ) * C := by
  rw [q2CellReconstruct_def]
  refine norm_q2Reconstruct_le _ hf ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [le_div_iff₀ hhx]; linarith [hx_mem.1]
  · rw [div_le_iff₀ hhx]; linarith [hx_mem.2]
  · rw [le_div_iff₀ hhy]; linarith [hy_mem.1]
  · rw [div_le_iff₀ hhy]; linarith [hy_mem.2]

/-! ### 3. Two-Dimensional $C^3$ Error Bounds and Scaled-Field Corollaries -/

/-- Anisotropic third-order 2D $Q_2$ interpolation error bound: on the rectangle
`[xc - hx / 2, xc + hx / 2] × [yc - hy / 2, yc + hy / 2]` (`hx > 0`, `hy > 0`), under `C³`
bounds `Mx` along `t ↦ f t y` and `My` along the three vertical lines
`s ↦ f (xc + nodeRef a * (hx / 2)) s`, the error is at most
`(1 / (72 * Real.sqrt 3)) * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3)`. -/
theorem norm_sub_q2CellReconstruct_le {xc yc hx hy Mx My : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {f : ℝ → ℝ → E} {x y : ℝ} (hx_mem : x ∈ Icc (xc - hx / 2) (xc + hx / 2))
    (hy_mem : y ∈ Icc (yc - hy / 2) (yc + hy / 2))
    (hfx : ContDiffOn ℝ 3 (fun t ↦ f t y) (Icc (xc - hx / 2) (xc + hx / 2)))
    (hMx : ∀ t ∈ Icc (xc - hx / 2) (xc + hx / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ f u y) (Icc (xc - hx / 2) (xc + hx / 2)) t‖ ≤ Mx)
    (hfy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ f (xc + nodeRef a * (hx / 2)) s)
      (Icc (yc - hy / 2) (yc + hy / 2)))
    (hMy : ∀ a : Fin 3, ∀ s ∈ Icc (yc - hy / 2) (yc + hy / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ f (xc + nodeRef a * (hx / 2)) v)
        (Icc (yc - hy / 2) (yc + hy / 2)) s‖ ≤ My) :
    ‖f x y - q2CellReconstruct f xc yc hx hy x y‖ ≤
      (1 / (72 * Real.sqrt 3)) * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3) := by
  let ξ := 2 * (x - xc) / hx
  let η := 2 * (y - yc) / hy
  have hξ_mem : ξ ∈ Icc (-1 : ℝ) 1 := by
    dsimp [ξ]; rw [mem_Icc, le_div_iff₀ hhx, div_le_iff₀ hhx]
    exact ⟨by linarith [hx_mem.1], by linarith [hx_mem.2]⟩
  let Ix : E := ∑ a : Fin 3, lagrangeQuadBasis a ξ • f (xc + nodeRef a * (hx / 2)) y
  let errY : Fin 3 → E := fun a ↦ f (xc + nodeRef a * (hx / 2)) y -
    ∑ b : Fin 3, lagrangeQuadBasis b η • f (xc + nodeRef a * (hx / 2)) (yc + nodeRef b * (hy / 2))
  have hsplit : f x y - q2CellReconstruct f xc yc hx hy x y =
      (f x y - Ix) + ∑ a : Fin 3, lagrangeQuadBasis a ξ • errY a := by
    rw [q2CellReconstruct_def, q2Reconstruct_eq_nested]
    simp only [Ix, errY, smul_sub, Finset.sum_sub_distrib]; abel
  have hx_err : ‖f x y - Ix‖ ≤ (Mx / (72 * Real.sqrt 3)) * hx ^ 3 :=
    norm_sub_quadLagrange_le hhx hfx hMx hx_mem
  have hy_err : ∀ a : Fin 3, ‖errY a‖ ≤ (My / (72 * Real.sqrt 3)) * hy ^ 3 := fun a ↦
    norm_sub_quadLagrange_le hhy (hfy a) (hMy a) hy_mem
  have hMy0 : 0 ≤ My := (norm_nonneg _).trans (hMy 0 y hy_mem)
  have hterm2 : ‖∑ a : Fin 3, lagrangeQuadBasis a ξ • errY a‖ ≤
      (5 / 4 : ℝ) * ((My / (72 * Real.sqrt 3)) * hy ^ 3) :=
    calc _ ≤ ∑ a : Fin 3, ‖lagrangeQuadBasis a ξ • errY a‖ := norm_sum_le _ _
      _ = ∑ a : Fin 3, |lagrangeQuadBasis a ξ| * ‖errY a‖ := by
            simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ a : Fin 3, |lagrangeQuadBasis a ξ| * ((My / (72 * Real.sqrt 3)) * hy ^ 3) := by
            gcongr with a _; exact hy_err a
      _ = (∑ a : Fin 3, |lagrangeQuadBasis a ξ|) * ((My / (72 * Real.sqrt 3)) * hy ^ 3) := by
            rw [← Finset.sum_mul]
      _ ≤ (5 / 4 : ℝ) * ((My / (72 * Real.sqrt 3)) * hy ^ 3) := by
            gcongr; exact sum_abs_lagrangeQuadBasis_le hξ_mem
  calc ‖f x y - q2CellReconstruct f xc yc hx hy x y‖
      = ‖(f x y - Ix) + ∑ a : Fin 3, lagrangeQuadBasis a ξ • errY a‖ := by rw [hsplit]
    _ ≤ ‖f x y - Ix‖ + ‖∑ a : Fin 3, lagrangeQuadBasis a ξ • errY a‖ := norm_add_le _ _
    _ ≤ (Mx / (72 * Real.sqrt 3)) * hx ^ 3 +
          (5 / 4 : ℝ) * ((My / (72 * Real.sqrt 3)) * hy ^ 3) := add_le_add hx_err hterm2
    _ = (1 / (72 * Real.sqrt 3)) * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3) := by ring

/-- Rational-constant form of `norm_sub_q2CellReconstruct_le` with constant `1 / 72`. -/
theorem norm_sub_q2CellReconstruct_le_div_72 {xc yc hx hy Mx My : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    {f : ℝ → ℝ → E} {x y : ℝ} (hx_mem : x ∈ Icc (xc - hx / 2) (xc + hx / 2))
    (hy_mem : y ∈ Icc (yc - hy / 2) (yc + hy / 2))
    (hfx : ContDiffOn ℝ 3 (fun t ↦ f t y) (Icc (xc - hx / 2) (xc + hx / 2)))
    (hMx : ∀ t ∈ Icc (xc - hx / 2) (xc + hx / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ f u y) (Icc (xc - hx / 2) (xc + hx / 2)) t‖ ≤ Mx)
    (hfy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ f (xc + nodeRef a * (hx / 2)) s)
      (Icc (yc - hy / 2) (yc + hy / 2)))
    (hMy : ∀ a : Fin 3, ∀ s ∈ Icc (yc - hy / 2) (yc + hy / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ f (xc + nodeRef a * (hx / 2)) v)
        (Icc (yc - hy / 2) (yc + hy / 2)) s‖ ≤ My) :
    ‖f x y - q2CellReconstruct f xc yc hx hy x y‖ ≤
      (1 / 72 : ℝ) * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3) := by
  have hMx0 : 0 ≤ Mx := (norm_nonneg _).trans (hMx x hx_mem)
  have hMy0 : 0 ≤ My := (norm_nonneg _).trans (hMy 0 y hy_mem)
  have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  calc ‖f x y - q2CellReconstruct f xc yc hx hy x y‖
      ≤ (1 / (72 * Real.sqrt 3)) * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3) :=
        norm_sub_q2CellReconstruct_le hhx hhy hx_mem hy_mem hfx hMx hfy hMy
    _ ≤ (1 / 72 : ℝ) * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3) := by gcongr; linarith

/-- Scaled-field $O(|\tau| (h_x^3 + h_y^3))$ corollary: for a scalar-multiplied field
$\tau \cdot g(x, y)$, the $Q_2$ reconstruction error scales by $|\tau|$. -/
theorem norm_smul_sub_q2CellReconstruct_le {xc yc hx hy Mx My : ℝ} (τ : ℝ)
    (hhx : 0 < hx) (hhy : 0 < hy) {g : ℝ → ℝ → E} {x y : ℝ}
    (hx_mem : x ∈ Icc (xc - hx / 2) (xc + hx / 2)) (hy_mem : y ∈ Icc (yc - hy / 2) (yc + hy / 2))
    (hgx : ContDiffOn ℝ 3 (fun t ↦ g t y) (Icc (xc - hx / 2) (xc + hx / 2)))
    (hMx : ∀ t ∈ Icc (xc - hx / 2) (xc + hx / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ g u y) (Icc (xc - hx / 2) (xc + hx / 2)) t‖ ≤ Mx)
    (hgy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ g (xc + nodeRef a * (hx / 2)) s)
      (Icc (yc - hy / 2) (yc + hy / 2)))
    (hMy : ∀ a : Fin 3, ∀ s ∈ Icc (yc - hy / 2) (yc + hy / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ g (xc + nodeRef a * (hx / 2)) v)
        (Icc (yc - hy / 2) (yc + hy / 2)) s‖ ≤ My) :
    ‖τ • g x y - q2CellReconstruct (fun u v ↦ τ • g u v) xc yc hx hy x y‖ ≤
      (1 / (72 * Real.sqrt 3)) * |τ| * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3) := by
  rw [q2CellReconstruct_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |τ| * ‖g x y - q2CellReconstruct g xc yc hx hy x y‖
      ≤ |τ| * ((1 / (72 * Real.sqrt 3)) * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3)) :=
        mul_le_mul_of_nonneg_left
          (norm_sub_q2CellReconstruct_le hhx hhy hx_mem hy_mem hgx hMx hgy hMy) (abs_nonneg τ)
    _ = (1 / (72 * Real.sqrt 3)) * |τ| * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3) := by ring

/-- Scaled-increment $O(\tau (h_x^3 + h_y^3))$ corollary for a general $C^3$ field `Δ` whose third
spatial derivatives are bounded by `τ * Mx` and `τ * My`. -/
theorem norm_sub_q2CellReconstruct_scaled_le {xc yc hx hy τ Mx My : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) {Δ : ℝ → ℝ → E} {x y : ℝ}
    (hx_mem : x ∈ Icc (xc - hx / 2) (xc + hx / 2)) (hy_mem : y ∈ Icc (yc - hy / 2) (yc + hy / 2))
    (hΔx : ContDiffOn ℝ 3 (fun t ↦ Δ t y) (Icc (xc - hx / 2) (xc + hx / 2)))
    (hMx : ∀ t ∈ Icc (xc - hx / 2) (xc + hx / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ Δ u y) (Icc (xc - hx / 2) (xc + hx / 2)) t‖ ≤ τ * Mx)
    (hΔy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ Δ (xc + nodeRef a * (hx / 2)) s)
      (Icc (yc - hy / 2) (yc + hy / 2)))
    (hMy : ∀ a : Fin 3, ∀ s ∈ Icc (yc - hy / 2) (yc + hy / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ Δ (xc + nodeRef a * (hx / 2)) v)
        (Icc (yc - hy / 2) (yc + hy / 2)) s‖ ≤ τ * My) :
    ‖Δ x y - q2CellReconstruct Δ xc yc hx hy x y‖ ≤
      (1 / (72 * Real.sqrt 3)) * τ * (Mx * hx ^ 3 + (5 / 4) * My * hy ^ 3) :=
  (norm_sub_q2CellReconstruct_le hhx hhy hx_mem hy_mem hΔx hMx hΔy hMy).trans_eq (by ring)

/-- Hyperbolic-scaling $O(h^4)$ corollary: on a square cell `hx = hy = h` (`0 < h`) with scaling
factor `τ = ν * h` (`0 ≤ ν`), the $Q_2$ reconstruction error of `(ν * h) • g` is bounded by
`(ν / (72 * Real.sqrt 3)) * (Mx + (5 / 4) * My) * h ^ 4`. -/
theorem norm_smul_sub_q2CellReconstruct_hyperbolic_le {xc yc h ν Mx My : ℝ}
    (hh : 0 < h) (hν : 0 ≤ ν) {g : ℝ → ℝ → E} {x y : ℝ}
    (hx_mem : x ∈ Icc (xc - h / 2) (xc + h / 2)) (hy_mem : y ∈ Icc (yc - h / 2) (yc + h / 2))
    (hgx : ContDiffOn ℝ 3 (fun t ↦ g t y) (Icc (xc - h / 2) (xc + h / 2)))
    (hMx : ∀ t ∈ Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ g u y) (Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ Mx)
    (hgy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ g (xc + nodeRef a * (h / 2)) s)
      (Icc (yc - h / 2) (yc + h / 2)))
    (hMy : ∀ a : Fin 3, ∀ s ∈ Icc (yc - h / 2) (yc + h / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ g (xc + nodeRef a * (h / 2)) v)
        (Icc (yc - h / 2) (yc + h / 2)) s‖ ≤ My) :
    ‖(ν * h) • g x y - q2CellReconstruct (fun u v ↦ (ν * h) • g u v) xc yc h h x y‖ ≤
      (ν / (72 * Real.sqrt 3)) * (Mx + (5 / 4) * My) * h ^ 4 := by
  have hle := norm_smul_sub_q2CellReconstruct_le (ν * h) hh hh hx_mem hy_mem hgx hMx hgy hMy
  rw [abs_of_nonneg (mul_nonneg hν hh.le)] at hle
  exact hle.trans_eq (by ring)

/-- Hyperbolic-scaling $O(h^4)$ corollary for a general $C^3$ field `Δ` on `hx = hy = h` (`0 < h`)
whose third spatial derivatives are bounded by `(ν * h) * Mx` and `(ν * h) * My`. -/
theorem norm_sub_q2CellReconstruct_hyperbolic_le {xc yc h ν Mx My : ℝ}
    (hh : 0 < h) {Δ : ℝ → ℝ → E} {x y : ℝ}
    (hx_mem : x ∈ Icc (xc - h / 2) (xc + h / 2)) (hy_mem : y ∈ Icc (yc - h / 2) (yc + h / 2))
    (hΔx : ContDiffOn ℝ 3 (fun t ↦ Δ t y) (Icc (xc - h / 2) (xc + h / 2)))
    (hMx : ∀ t ∈ Icc (xc - h / 2) (xc + h / 2),
      ‖iteratedDerivWithin 3 (fun u ↦ Δ u y) (Icc (xc - h / 2) (xc + h / 2)) t‖ ≤ (ν * h) * Mx)
    (hΔy : ∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ Δ (xc + nodeRef a * (h / 2)) s)
      (Icc (yc - h / 2) (yc + h / 2)))
    (hMy : ∀ a : Fin 3, ∀ s ∈ Icc (yc - h / 2) (yc + h / 2),
      ‖iteratedDerivWithin 3 (fun v ↦ Δ (xc + nodeRef a * (h / 2)) v)
        (Icc (yc - h / 2) (yc + h / 2)) s‖ ≤ (ν * h) * My) :
    ‖Δ x y - q2CellReconstruct Δ xc yc h h x y‖ ≤
      (ν / (72 * Real.sqrt 3)) * (Mx + (5 / 4) * My) * h ^ 4 :=
  (norm_sub_q2CellReconstruct_scaled_le hh hh hx_mem hy_mem hΔx hMx hΔy hMy).trans_eq (by ring)

end Normed

/-! ### 4. Cubic Sharpness Witnesses for $Q_2$ Interpolation -/

section Sharpness

/-- Exact pointwise cubic error formula for $f(x, y) = x^3$ on a nondegenerate cell (`hx ≠ 0`):
$x^3 - \mathcal{I}_{Q_2}(x^3)(x, y) = \frac{h_x^3}{8}\,\xi(\xi^2 - 1)$ where
$\xi = 2(x - x_c)/h_x$. -/
theorem cube_sub_q2CellReconstruct (xc yc hx hy x y : ℝ) (hhx : hx ≠ 0) :
    let ξ := 2 * (x - xc) / hx
    x ^ 3 - q2CellReconstruct (fun u _ ↦ u ^ 3) xc yc hx hy x y =
      (hx ^ 3 / 8) * ξ * (ξ ^ 2 - 1) := by
  intro ξ
  rw [q2CellReconstruct_def, q2Reconstruct_eq_nested]
  simp only [smul_eq_mul, ← Finset.sum_mul, sum_lagrangeQuadBasis, one_mul]
  exact cube_sub_quadLagrange xc hx x hhx

/-- Rational-point $O(h_x^3)$ scaling witness for $f(x, y) = x^3$ at $x = x_c + h_x / 4$
($\xi = 1 / 2$): exact error $(3 / 64)\,h_x^3$ for $0 < h_x$. -/
theorem abs_cube_sub_q2CellReconstruct_quarter (xc yc hy y : ℝ) {hx : ℝ} (hhx : 0 < hx) :
    |(xc + hx / 4) ^ 3 - q2CellReconstruct (fun u _ ↦ u ^ 3) xc yc hx hy (xc + hx / 4) y| =
      (3 / 64 : ℝ) * hx ^ 3 := by
  have h := cube_sub_q2CellReconstruct xc yc hx hy (xc + hx / 4) y hhx.ne'
  dsimp only at h
  rw [show 2 * (xc + hx / 4 - xc) / hx = 1 / 2 by field_simp [hhx.ne']; ring] at h
  rw [h, show (hx ^ 3 / 8) * (1 / 2) * ((1 / 2 : ℝ) ^ 2 - 1) = -((3 / 64 : ℝ) * hx ^ 3) by ring,
    abs_neg, abs_of_pos (by positivity)]

/-- Exact sharpness witness for `norm_sub_q2CellReconstruct_le`: for $f(x, y) = x^3$ on any
nondegenerate cell (`hx > 0`, `hy > 0`), $f$ satisfies the $C^3$ hypotheses with `Mx = 6` and
`My = 0`, and attains exact equality in `norm_sub_q2CellReconstruct_le` at
$x = x_c + \frac{1}{\sqrt{3}}\,\frac{h_x}{2}$. -/
theorem norm_cube_sub_q2CellReconstruct_sharp (xc yc : ℝ) {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (y : ℝ) :
    let f : ℝ → ℝ → ℝ := fun u _ ↦ u ^ 3
    let x := xc + (1 / Real.sqrt 3) * (hx / 2)
    x ∈ Icc (xc - hx / 2) (xc + hx / 2) ∧
      ContDiffOn ℝ 3 (fun t ↦ f t y) (Icc (xc - hx / 2) (xc + hx / 2)) ∧
      (∀ t ∈ Icc (xc - hx / 2) (xc + hx / 2),
        ‖iteratedDerivWithin 3 (fun u ↦ f u y) (Icc (xc - hx / 2) (xc + hx / 2)) t‖ ≤ 6) ∧
      (∀ a : Fin 3, ContDiffOn ℝ 3 (fun s ↦ f (xc + nodeRef a * (hx / 2)) s)
        (Icc (yc - hy / 2) (yc + hy / 2))) ∧
      (∀ a : Fin 3, ∀ s ∈ Icc (yc - hy / 2) (yc + hy / 2),
        ‖iteratedDerivWithin 3 (fun v ↦ f (xc + nodeRef a * (hx / 2)) v)
          (Icc (yc - hy / 2) (yc + hy / 2)) s‖ ≤ 0) ∧
      ‖f x y - q2CellReconstruct f xc yc hx hy x y‖ =
        (1 / (72 * Real.sqrt 3)) * (6 * hx ^ 3 + (5 / 4) * 0 * hy ^ 3) := by
  intro f x
  have hsq3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_le : 1 / Real.sqrt 3 ≤ 1 := (div_le_one (by positivity)).mpr hsq3
  refine ⟨⟨by dsimp [x]; nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg 3)],
      by dsimp [x]; nlinarith⟩,
    (contDiff_id.pow 3).contDiffOn, ?_, fun _ ↦ contDiffOn_const, ?_, ?_⟩
  · intro t ht
    rw [show (fun u : ℝ ↦ f u y) = fun u ↦ u ^ 3 from rfl,
      iteratedDerivWithin_pow ht (uniqueDiffOn_Icc (by linarith))]; norm_num
  · intro a s hs
    have hzero : iteratedDerivWithin 3 (fun _ : ℝ ↦ (xc + nodeRef a * (hx / 2)) ^ 3)
        (Icc (yc - hy / 2) (yc + hy / 2)) s = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by linarith))
        contDiffAt_const hs, iteratedDeriv_const]; simp
    rw [show (fun v : ℝ ↦ f (xc + nodeRef a * (hx / 2)) v) =
        fun _ ↦ (xc + nodeRef a * (hx / 2)) ^ 3 from rfl, hzero, norm_zero]
  · have h := cube_sub_q2CellReconstruct xc yc hx hy x y hhx.ne'
    dsimp only at h
    rw [show 2 * (x - xc) / hx = 1 / Real.sqrt 3 by dsimp [x]; field_simp [hhx.ne']; ring] at h
    have hsq : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hval : f x y - q2CellReconstruct f xc yc hx hy x y =
        -((1 / (72 * Real.sqrt 3)) * (6 * hx ^ 3 + (5 / 4) * 0 * hy ^ 3)) := by
      dsimp [f]; rw [h, hsq]; ring
    rw [hval, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]

end Sharpness

end CellReconstruct

end FiniteElement

