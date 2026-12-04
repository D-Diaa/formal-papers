module

public import PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Harmonic Analysis and Character Separation for Affine $\mathfrak{g}_2$

This module develops the Kac--Peterson harmonic analysis for affine $\mathfrak{g}_2$ at level
$k \ge 1$ ($m = k + 4 \ge 5$) and proves character separation on the closed alcove $\overline{A_0}$:

- Group structure and $W(G_2)$-invariance of `g2WeylOrbit`, `g2WeylSign`, and `g2WeightForm`.
- Exact $6$-factor Weyl denominator identity for $G_2$, yielding positivity of
  `g2SMatrixKP k (g2Unit k) p` on `g2Alcove k` and vanishing on the affine wall
  $a_1 + 2 a_2 = k + 1$.
- Finite Fourier orthogonality on the $3 m^2$-element torus `ZMod (3 * m) × ZMod m`, proving
  `g2SMatrixKP_orthog` and `g2SMatrix_orthog`.
- Elementary injectivity of the fundamental/adjoint character pair $(c_1, c_2)$ on the closed
  alcove $\overline{A_0}$ at $v_0 = e^{\pi i / (3m)}$ (as well as generically on $\mathbb{N}^2$).
-/

public noncomputable section

open Finset BigOperators

namespace CategoryTheory

/-! ### Weyl Group Action and Bilinear Form -/

/-- Multiplication table of $W(G_2) \cong D_6$ on `Fin 12` ($0 \dots 5$ are rotations $r^j$;
$6 \dots 11$ are reflections $s_1 r^j$). -/
def g2WeylMul (w₁ w₂ : Fin 12) : Fin 12 :=
  if w₁.1 < 6 then
    if w₂.1 < 6 then ⟨(w₁.1 + w₂.1) % 6, by omega⟩
    else ⟨6 + (w₂.1 - 6 + (6 - w₁.1 % 6)) % 6, by omega⟩
  else
    if w₂.1 < 6 then ⟨6 + (w₁.1 - 6 + w₂.1) % 6, by omega⟩
    else ⟨(w₂.1 - 6 + (6 - (w₁.1 - 6) % 6)) % 6, by omega⟩

/-- Group inverse in $W(G_2) \cong D_6$ on `Fin 12`. -/
def g2WeylInvEquiv : Fin 12 ≃ Fin 12 where
  toFun w := ⟨if w.1 < 6 then (6 - w.1) % 6 else w.1, by have := w.2; split_ifs <;> omega⟩
  invFun w := ⟨if w.1 < 6 then (6 - w.1) % 6 else w.1, by have := w.2; split_ifs <;> omega⟩
  left_inv w := by fin_cases w <;> decide
  right_inv w := by fin_cases w <;> decide

/-- Left multiplication by `w` as an equivalence on `Fin 12`. -/
def g2WeylMulLeft (w : Fin 12) : Fin 12 ≃ Fin 12 where
  toFun := g2WeylMul w
  invFun := g2WeylMul (g2WeylInvEquiv w)
  left_inv x := by fin_cases w <;> fin_cases x <;> decide
  right_inv x := by fin_cases w <;> fin_cases x <;> decide

/-- Right multiplication by `w` as an equivalence on `Fin 12`. -/
def g2WeylMulRight (w : Fin 12) : Fin 12 ≃ Fin 12 where
  toFun x := g2WeylMul x w
  invFun x := g2WeylMul x (g2WeylInvEquiv w)
  left_inv x := by fin_cases w <;> fin_cases x <;> decide
  right_inv x := by fin_cases w <;> fin_cases x <;> decide

private lemma g2WeylOrbit_eq (w : Fin 12) (u : ℤ × ℤ) :
    g2WeylOrbit w u =
      match w.1 with
      | 0 => (u.1, u.2)
      | 1 => (-u.1 - 3 * u.2, u.1 + 2 * u.2)
      | 2 => (-2 * u.1 - 3 * u.2, u.1 + u.2)
      | 3 => (-u.1, -u.2)
      | 4 => (u.1 + 3 * u.2, -u.1 - 2 * u.2)
      | 5 => (2 * u.1 + 3 * u.2, -u.1 - u.2)
      | 6 => (-u.1, u.1 + u.2)
      | 7 => (u.1 + 3 * u.2, -u.2)
      | 8 => (2 * u.1 + 3 * u.2, -u.1 - 2 * u.2)
      | 9 => (u.1, -u.1 - u.2)
      | 10 => (-u.1 - 3 * u.2, u.2)
      | _ => (-2 * u.1 - 3 * u.2, u.1 + 2 * u.2) := rfl

@[simp] theorem g2WeylMul_zero_left (w : Fin 12) : g2WeylMul 0 w = w := by
  fin_cases w <;> decide

@[simp] theorem g2WeylMul_zero_right (w : Fin 12) : g2WeylMul w 0 = w := by
  fin_cases w <;> decide

@[simp] theorem g2WeylOrbit_zero (u : ℤ × ℤ) : g2WeylOrbit 0 u = u := rfl

@[simp] theorem g2WeylOrbit_three (u : ℤ × ℤ) : g2WeylOrbit 3 u = (-u.1, -u.2) := rfl

@[simp] theorem g2WeylSign_three : g2WeylSign 3 = 1 := rfl

theorem g2WeylSign_mul (w₁ w₂ : Fin 12) :
    g2WeylSign (g2WeylMul w₁ w₂) = g2WeylSign w₁ * g2WeylSign w₂ := by
  fin_cases w₁ <;> fin_cases w₂ <;> decide

@[simp] theorem g2WeylSign_inv (w : Fin 12) : g2WeylSign (g2WeylInvEquiv w) = g2WeylSign w := by
  fin_cases w <;> decide

theorem g2WeylOrbit_mul (w₁ w₂ : Fin 12) (u : ℤ × ℤ) :
    g2WeylOrbit (g2WeylMul w₁ w₂) u = g2WeylOrbit w₁ (g2WeylOrbit w₂ u) := by
  fin_cases w₁ <;> fin_cases w₂ <;>
    (ext <;> simp [g2WeylMul, g2WeylOrbit_eq] <;> ring)

@[simp] theorem g2WeylOrbit_inv_left (w : Fin 12) (u : ℤ × ℤ) :
    g2WeylOrbit (g2WeylInvEquiv w) (g2WeylOrbit w u) = u := by
  rw [← g2WeylOrbit_mul]
  have h : g2WeylMul (g2WeylInvEquiv w) w = 0 := by fin_cases w <;> decide
  rw [h, g2WeylOrbit_zero]

theorem g2WeightForm_symm (u v : ℤ × ℤ) : g2WeightForm u v = g2WeightForm v u := by
  simp only [g2WeightForm_def]; ring

theorem g2WeightForm_neg_left (u v : ℤ × ℤ) :
    g2WeightForm (-u.1, -u.2) v = -g2WeightForm u v := by
  simp only [g2WeightForm_def]; push_cast; ring

theorem g2WeightForm_weylOrbit_adj_equiv (w : Fin 12) (u v : ℤ × ℤ) :
    g2WeightForm (g2WeylOrbit w u) v = g2WeightForm u (g2WeylOrbit (g2WeylInvEquiv w) v) := by
  fin_cases w <;> simp [g2WeylOrbit_eq, g2WeylInvEquiv, g2WeightForm_def] <;> ring

@[simp] theorem g2WeightForm_weylOrbit_both (w : Fin 12) (u v : ℤ × ℤ) :
    g2WeightForm (g2WeylOrbit w u) (g2WeylOrbit w v) = g2WeightForm u v := by
  rw [g2WeightForm_weylOrbit_adj_equiv, g2WeylOrbit_inv_left]

/-- Integer-scaled invariant bilinear form $3 \langle u, v \rangle =
2 u_1 v_1 + 3 u_1 v_2 + 3 u_2 v_1 + 6 u_2 v_2$ on $\mathbb{Z}^2$. -/
def g2WeightForm3 (u v : ℤ × ℤ) : ℤ :=
  2 * u.1 * v.1 + 3 * u.1 * v.2 + 3 * u.2 * v.1 + 6 * u.2 * v.2

theorem g2WeightForm_eq_div_three (u v : ℤ × ℤ) :
    g2WeightForm u v = (g2WeightForm3 u v : ℝ) / 3 := by
  simp only [g2WeightForm_def, g2WeightForm3]; push_cast; ring

theorem g2WeightForm3_symm (u v : ℤ × ℤ) : g2WeightForm3 u v = g2WeightForm3 v u := by
  simp only [g2WeightForm3]; ring

@[simp] theorem g2WeightForm3_weylOrbit_both (w : Fin 12) (u v : ℤ × ℤ) :
    g2WeightForm3 (g2WeylOrbit w u) (g2WeylOrbit w v) = g2WeightForm3 u v := by
  fin_cases w <;> simp [g2WeylOrbit_eq, g2WeightForm3] <;> ring

/-! ### Alternating Weyl Sum and Weyl Denominator Identity -/

/-- The alternating Weyl sum
$\sum_{w \in W(G_2)} \det(w) \exp(-2 \pi i \langle w u, v \rangle / (k + 4))$. -/
def g2WeylSum (k : ℕ) (u v : ℤ × ℤ) : ℂ :=
  ∑ w : Fin 12, (g2WeylSign w : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I *
      (g2WeightForm (g2WeylOrbit w u) v : ℂ) / ((k : ℂ) + 4))

theorem g2WeylSum_def (k : ℕ) (u v : ℤ × ℤ) :
    g2WeylSum k u v =
      ∑ w : Fin 12, (g2WeylSign w : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (g2WeightForm (g2WeylOrbit w u) v : ℂ) / ((k : ℂ) + 4)) := by
  unfold g2WeylSum; rfl

theorem g2SMatrixKP_eq_mul_weylSum (k : ℕ) (p q : g2Alcove k) :
    g2SMatrixKP k p q =
      (-(1 : ℂ) / ((Real.sqrt 3 * ((k : ℝ) + 4)) : ℂ)) *
        g2WeylSum k ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) ((q.1.1 : ℤ) + 1, (q.1.2 : ℤ) + 1) := by
  rw [g2SMatrixKP_def]; rfl

theorem g2WeylSum_symm (k : ℕ) (u v : ℤ × ℤ) : g2WeylSum k u v = g2WeylSum k v u := by
  simp only [g2WeylSum]
  refine Fintype.sum_equiv g2WeylInvEquiv _ _ fun w ↦ ?_
  rw [g2WeylSign_inv, g2WeightForm_weylOrbit_adj_equiv, g2WeightForm_symm]

theorem g2WeylSum_weylOrbit_left (k : ℕ) (w₀ : Fin 12) (u v : ℤ × ℤ) :
    g2WeylSum k (g2WeylOrbit w₀ u) v = (g2WeylSign w₀ : ℂ) * g2WeylSum k u v := by
  simp only [g2WeylSum, Finset.mul_sum]
  refine Fintype.sum_equiv (g2WeylMulRight w₀) _ _ fun w ↦ ?_
  simp only [g2WeylMulRight, Equiv.coe_fn_mk, g2WeylOrbit_mul, g2WeylSign_mul, Int.cast_mul]
  have hs : ((g2WeylSign w₀ : ℂ)) * ((g2WeylSign w₀ : ℂ)) = 1 := by
    fin_cases w₀ <;> simp [g2WeylSign_def]
  calc (g2WeylSign w : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (g2WeightForm (g2WeylOrbit w (g2WeylOrbit w₀ u)) v : ℂ) / ((k : ℂ) + 4))
      = (g2WeylSign w₀ : ℂ) * (g2WeylSign w₀ : ℂ) * (g2WeylSign w : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (g2WeightForm (g2WeylOrbit w (g2WeylOrbit w₀ u)) v : ℂ) / ((k : ℂ) + 4)) := by
        rw [hs, one_mul]
    _ = _ := by ring

theorem g2WeylSum_weylOrbit_right (k : ℕ) (w₀ : Fin 12) (u v : ℤ × ℤ) :
    g2WeylSum k u (g2WeylOrbit w₀ v) = (g2WeylSign w₀ : ℂ) * g2WeylSum k u v := by
  rw [g2WeylSum_symm, g2WeylSum_weylOrbit_left, g2WeylSum_symm]

private lemma g2WeylSign_sq (w : Fin 12) : g2WeylSign w * g2WeylSign w = 1 := by
  fin_cases w <;> decide

private lemma g2WeylMul_inv_left (w : Fin 12) : g2WeylMul (g2WeylInvEquiv w) w = 0 := by
  fin_cases w <;> decide

@[simp] theorem g2WeylSum_conj (k : ℕ) (u v : ℤ × ℤ) :
    star (g2WeylSum k u v) = g2WeylSum k u v := by
  simp only [g2WeylSum, Complex.star_def, map_sum, map_mul, map_intCast, ← Complex.exp_conj]
  refine Fintype.sum_equiv (g2WeylMulLeft 3) _ _ fun w ↦ ?_
  simp only [g2WeylMulLeft, Equiv.coe_fn_mk, g2WeylOrbit_mul, g2WeylSign_mul, g2WeylSign_three,
    one_mul, g2WeylOrbit_three, g2WeightForm_neg_left]
  congr 2
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_add, map_natCast, Complex.ofReal_neg]
  ring

@[simp] theorem g2SMatrixKP_conj (k : ℕ) (p q : g2Alcove k) :
    star (g2SMatrixKP k p q) = g2SMatrixKP k p q := by
  rw [g2SMatrixKP_eq_mul_weylSum, star_mul', g2WeylSum_conj]
  congr 1
  simp only [Complex.star_def, map_div₀, map_neg, map_one, map_mul, map_add,
    Complex.conj_ofReal, map_ofNat]

@[simp] theorem g2SMatrixKP_im (k : ℕ) (p q : g2Alcove k) : (g2SMatrixKP k p q).im = 0 :=
  Complex.conj_eq_iff_im.mp (g2SMatrixKP_conj k p q)

/-- The six positive roots of $G_2$ in fundamental weight coordinates. -/
def g2PosRootList : List (ℤ × ℤ) :=
  [(2, -1), (-3, 2), (-1, 1), (1, 0), (3, -1), (0, 1)]

/-- Polynomial Weyl denominator identity for $G_2$ in variables $x, y \in \mathbb{C}^\times$. -/
private theorem g2_weylDenom_twelve {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x - x⁻¹) * (y - y⁻¹) * (x * y - (x * y)⁻¹) * (x ^ 2 * y - (x ^ 2 * y)⁻¹) *
        (x ^ 3 * y - (x ^ 3 * y)⁻¹) * (x ^ 3 * y ^ 2 - (x ^ 3 * y ^ 2)⁻¹) =
      (x ^ (10 : ℤ) * y ^ (6 : ℤ) + x ^ (2 : ℤ) * y ^ (4 : ℤ) +
        x ^ (-8 : ℤ) * y ^ (-2 : ℤ) + x ^ (-10 : ℤ) * y ^ (-6 : ℤ) +
        x ^ (-2 : ℤ) * y ^ (-4 : ℤ) + x ^ (8 : ℤ) * y ^ (2 : ℤ)) -
      (x ^ (8 : ℤ) * y ^ (6 : ℤ) + x ^ (10 : ℤ) * y ^ (4 : ℤ) +
        x ^ (2 : ℤ) * y ^ (-2 : ℤ) + x ^ (-8 : ℤ) * y ^ (-6 : ℤ) +
        x ^ (-10 : ℤ) * y ^ (-4 : ℤ) + x ^ (-2 : ℤ) * y ^ (2 : ℤ)) := by
  have hz : ∀ (a : ℂ) (n : ℕ), a ^ (-(n : ℤ)) = (a ^ n)⁻¹ := fun a n ↦ zpow_neg a n
  simp only [zpow_neg, zpow_ofNat]
  field_simp [hx, hy]
  ring

private theorem exp_sub_inv_eq_sin (θ : ℝ) :
    Complex.exp (-(θ : ℂ) * Complex.I) - (Complex.exp (-(θ : ℂ) * Complex.I))⁻¹ =
      -2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [← Complex.exp_neg, show -(-(θ : ℂ) * Complex.I) = (θ : ℂ) * Complex.I by ring,
    show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_sin]
  ring

private theorem sum_fin12 {α : Type*} [AddCommMonoid α] (f : Fin 12 → α) :
    ∑ w : Fin 12, f w =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  abel

/-- **Weyl denominator identity for $G_2$**: the alternating sum over $W(G_2)$ at $\rho = (1, 1)$
equals $-64 \prod_{\alpha \in \Phi^+} \sin(\pi \langle \alpha, v \rangle / (k + 4))$. -/
theorem g2WeylSum_rho (k : ℕ) (v : ℤ × ℤ) :
    g2WeylSum k (1, 1) v =
      -64 * ((Real.sin (Real.pi * g2WeightForm (2, -1) v / ((k : ℝ) + 4)) *
        Real.sin (Real.pi * g2WeightForm (-3, 2) v / ((k : ℝ) + 4)) *
        Real.sin (Real.pi * g2WeightForm (-1, 1) v / ((k : ℝ) + 4)) *
        Real.sin (Real.pi * g2WeightForm (1, 0) v / ((k : ℝ) + 4)) *
        Real.sin (Real.pi * g2WeightForm (3, -1) v / ((k : ℝ) + 4)) *
        Real.sin (Real.pi * g2WeightForm (0, 1) v / ((k : ℝ) + 4)) : ℝ) : ℂ) := by
  set m : ℝ := (k : ℝ) + 4
  set θ₁ : ℝ := Real.pi * g2WeightForm (2, -1) v / m
  set θ₂ : ℝ := Real.pi * g2WeightForm (-3, 2) v / m
  set x : ℂ := Complex.exp (-(θ₁ : ℂ) * Complex.I)
  set y : ℂ := Complex.exp (-(θ₂ : ℂ) * Complex.I)
  have hx : x ≠ 0 := Complex.exp_ne_zero _
  have hy : y ≠ 0 := Complex.exp_ne_zero _
  have hxy (a b : ℤ) : x ^ a * y ^ b =
      Complex.exp (-(((a : ℝ) * θ₁ + (b : ℝ) * θ₂ : ℝ) : ℂ) * Complex.I) := by
    simp only [x, y, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hfac (a b : ℤ) (r : ℤ × ℤ)
      (hr : g2WeightForm r v = (a : ℝ) * g2WeightForm (2, -1) v +
        (b : ℝ) * g2WeightForm (-3, 2) v) :
      x ^ a * y ^ b - (x ^ a * y ^ b)⁻¹ =
        -2 * Complex.I * (Real.sin (Real.pi * g2WeightForm r v / m) : ℂ) := by
    have hθ : Real.pi * g2WeightForm r v / m = (a : ℝ) * θ₁ + (b : ℝ) * θ₂ := by
      rw [hr]; simp only [θ₁, θ₂]; ring
    rw [hxy a b, ← hθ, exp_sub_inv_eq_sin]
  have h1 := hfac 1 0 (2, -1) (by ring)
  have h2 := hfac 0 1 (-3, 2) (by ring)
  have h3 := hfac 1 1 (-1, 1) (by simp only [g2WeightForm_def]; push_cast; ring)
  have h4 := hfac 2 1 (1, 0) (by simp only [g2WeightForm_def]; push_cast; ring)
  have h5 := hfac 3 1 (3, -1) (by simp only [g2WeightForm_def]; push_cast; ring)
  have h6 := hfac 3 2 (0, 1) (by simp only [g2WeightForm_def]; push_cast; ring)
  have hz2 : ∀ z : ℂ, z ^ (2 : ℤ) = z ^ 2 := fun _ ↦ rfl
  have hz3 : ∀ z : ℂ, z ^ (3 : ℤ) = z ^ 3 := fun _ ↦ rfl
  simp only [zpow_one, zpow_zero, mul_one, one_mul, hz2, hz3] at h1 h2 h3 h4 h5 h6
  have hprod :
      (x - x⁻¹) * (y - y⁻¹) * (x * y - (x * y)⁻¹) * (x ^ 2 * y - (x ^ 2 * y)⁻¹) *
          (x ^ 3 * y - (x ^ 3 * y)⁻¹) * (x ^ 3 * y ^ 2 - (x ^ 3 * y ^ 2)⁻¹) =
        -64 * ((Real.sin (Real.pi * g2WeightForm (2, -1) v / m) *
          Real.sin (Real.pi * g2WeightForm (-3, 2) v / m) *
          Real.sin (Real.pi * g2WeightForm (-1, 1) v / m) *
          Real.sin (Real.pi * g2WeightForm (1, 0) v / m) *
          Real.sin (Real.pi * g2WeightForm (3, -1) v / m) *
          Real.sin (Real.pi * g2WeightForm (0, 1) v / m) : ℝ) : ℂ) := by
    rw [h1, h2, h3, h4, h5, h6]
    have hI6 : (-2 * Complex.I) ^ 6 = (-64 : ℂ) := by
      calc (-2 * Complex.I) ^ 6 = 64 * (Complex.I ^ 2) ^ 3 := by ring
        _ = -64 := by rw [Complex.I_sq]; norm_num
    simp only [Complex.ofReal_mul]
    linear_combination hI6 * ((Real.sin (Real.pi * g2WeightForm (2, -1) v / m) : ℂ) *
      (Real.sin (Real.pi * g2WeightForm (-3, 2) v / m) : ℂ) *
      (Real.sin (Real.pi * g2WeightForm (-1, 1) v / m) : ℂ) *
      (Real.sin (Real.pi * g2WeightForm (1, 0) v / m) : ℂ) *
      (Real.sin (Real.pi * g2WeightForm (3, -1) v / m) : ℂ) *
      (Real.sin (Real.pi * g2WeightForm (0, 1) v / m) : ℂ))
  rw [← hprod, g2_weylDenom_twelve hx hy]
  have hterm (a b : ℤ) (u : ℤ × ℤ)
      (hu : 2 * g2WeightForm u v = (a : ℝ) * g2WeightForm (2, -1) v +
        (b : ℝ) * g2WeightForm (-3, 2) v) :
      Complex.exp (-(2 * Real.pi * Complex.I * (g2WeightForm u v : ℂ)) / ((k : ℂ) + 4)) =
        x ^ a * y ^ b := by
    rw [hxy a b]
    congr 1
    have hθ : (a : ℝ) * θ₁ + (b : ℝ) * θ₂ = 2 * Real.pi * g2WeightForm u v / m := by
      simp only [θ₁, θ₂]
      calc (a : ℝ) * (Real.pi * g2WeightForm (2, -1) v / m) +
            (b : ℝ) * (Real.pi * g2WeightForm (-3, 2) v / m)
          = Real.pi * ((a : ℝ) * g2WeightForm (2, -1) v +
              (b : ℝ) * g2WeightForm (-3, 2) v) / m := by ring
        _ = Real.pi * (2 * g2WeightForm u v) / m := by rw [hu]
        _ = 2 * Real.pi * g2WeightForm u v / m := by ring
    rw [hθ]
    simp only [m]
    push_cast
    ring
  simp only [g2WeylSum, sum_fin12, g2WeylSign_def, g2WeylOrbit_eq]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 12).1 = 3 from rfl,
    show (4 : Fin 12).1 = 4 from rfl, show (5 : Fin 12).1 = 5 from rfl,
    show (6 : Fin 12).1 = 6 from rfl, show (7 : Fin 12).1 = 7 from rfl,
    show (8 : Fin 12).1 = 8 from rfl, show (9 : Fin 12).1 = 9 from rfl,
    show (10 : Fin 12).1 = 10 from rfl, show (11 : Fin 12).1 = 11 from rfl]
  norm_num
  rw [hterm 10 6 (1, 1) (by simp [g2WeightForm_def]; ring),
    hterm 2 4 (-4, 3) (by simp [g2WeightForm_def]; ring),
    hterm (-8) (-2) (-5, 2) (by simp [g2WeightForm_def]; ring),
    hterm (-10) (-6) (-1, -1) (by simp [g2WeightForm_def]; ring),
    hterm (-2) (-4) (4, -3) (by simp [g2WeightForm_def]; ring),
    hterm 8 2 (5, -2) (by simp [g2WeightForm_def]; ring),
    hterm 8 6 (-1, 2) (by simp [g2WeightForm_def]; ring),
    hterm 10 4 (4, -1) (by simp [g2WeightForm_def]; ring),
    hterm 2 (-2) (5, -3) (by simp [g2WeightForm_def]; ring),
    hterm (-8) (-6) (1, -2) (by simp [g2WeightForm_def]; ring),
    hterm (-10) (-4) (-4, 1) (by simp [g2WeightForm_def]; ring),
    hterm (-2) 2 (-5, 3) (by simp [g2WeightForm_def]; ring)]
  simp only [zpow_neg, zpow_ofNat]
  ring

/-- Positivity of the vacuum row $S^{\mathrm{KP}}_{0, p} > 0$ on the entire alcove $P_+^k$. -/
theorem g2SMatrixKP_zero_pos (k : ℕ) (p : g2Alcove k) :
    0 < (g2SMatrixKP k (g2Unit k) p).re := by
  rw [g2SMatrixKP_eq_mul_weylSum]
  simp only [g2Unit_val, Int.ofNat_zero, zero_add]
  rw [g2WeylSum_rho]
  have hm : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have hden : (0 : ℝ) < Real.sqrt 3 * ((k : ℝ) + 4) := by positivity
  have hval :
      (-(1 : ℂ) / ((Real.sqrt 3 * ((k : ℝ) + 4)) : ℂ)) *
        (-64 * ((Real.sin (Real.pi * g2WeightForm (2, -1) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (-3, 2) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (-1, 1) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (1, 0) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (3, -1) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (0, 1) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) : ℝ) : ℂ)) =
        (((64 / (Real.sqrt 3 * ((k : ℝ) + 4))) *
          (Real.sin (Real.pi * g2WeightForm (2, -1) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (-3, 2) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (-1, 1) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (1, 0) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (3, -1) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4)) *
          Real.sin (Real.pi * g2WeightForm (0, 1) ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
            ((k : ℝ) + 4))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hval, Complex.ofReal_re]
  have hp : (p.1.1 : ℝ) + 2 * (p.1.2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast p.2
  have ha1 : (0 : ℝ) ≤ (p.1.1 : ℝ) := Nat.cast_nonneg _
  have ha2 : (0 : ℝ) ≤ (p.1.2 : ℝ) := Nat.cast_nonneg _
  have hsin_pos (r : ℤ × ℤ)
      (hlo : 0 < g2WeightForm r ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1))
      (hhi : g2WeightForm r ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) < (k : ℝ) + 4) :
      0 < Real.sin (Real.pi * g2WeightForm r ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1) /
        ((k : ℝ) + 4)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · rw [div_lt_iff₀ hm]
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      nlinarith
  have hs1 := hsin_pos (2, -1)
    (by simp [g2WeightForm_def]; linarith) (by simp [g2WeightForm_def]; linarith)
  have hs2 := hsin_pos (-3, 2)
    (by simp [g2WeightForm_def]; linarith) (by simp [g2WeightForm_def]; linarith)
  have hs3 := hsin_pos (-1, 1)
    (by simp [g2WeightForm_def]; linarith) (by simp [g2WeightForm_def]; linarith)
  have hs4 := hsin_pos (1, 0)
    (by simp [g2WeightForm_def]; linarith) (by simp [g2WeightForm_def]; linarith)
  have hs5 := hsin_pos (3, -1)
    (by simp [g2WeightForm_def]; linarith) (by simp [g2WeightForm_def]; linarith)
  have hs6 := hsin_pos (0, 1)
    (by simp [g2WeightForm_def]; linarith) (by simp [g2WeightForm_def]; linarith)
  positivity

theorem g2SMatrixKP_zero_eq_ofReal (k : ℕ) (p : g2Alcove k) :
    g2SMatrixKP k (g2Unit k) p = ((g2SMatrixKP k (g2Unit k) p).re : ℂ) :=
  Complex.ext rfl (by simp [g2SMatrixKP_im])

theorem g2SMatrixKP_zero_zero_ne_zero (k : ℕ) :
    g2SMatrixKP k (g2Unit k) (g2Unit k) ≠ 0 := by
  intro h
  have hpos := g2SMatrixKP_zero_pos k (g2Unit k)
  rw [h, Complex.zero_re] at hpos
  exact lt_irrefl _ hpos

/-- Positive real Kac--Peterson quantum dimension
$d_p = S^{\mathrm{KP}}_{0, p} / S^{\mathrm{KP}}_{0, 0}$. -/
def g2QDim (k : ℕ) (p : g2Alcove k) : ℝ :=
  (g2SMatrix k (g2Unit k) p).re

theorem g2SMatrix_zero_eq_qDim (k : ℕ) (p : g2Alcove k) :
    g2SMatrix k (g2Unit k) p = (g2QDim k p : ℂ) := by
  simp only [g2QDim, g2SMatrix_def]
  rw [g2SMatrixKP_zero_eq_ofReal k p, g2SMatrixKP_zero_eq_ofReal k (g2Unit k),
    ← Complex.ofReal_div, Complex.ofReal_re]

theorem g2QDim_pos (k : ℕ) (p : g2Alcove k) : 0 < g2QDim k p := by
  simp only [g2QDim, g2SMatrix_def]
  rw [g2SMatrixKP_zero_eq_ofReal k p, g2SMatrixKP_zero_eq_ofReal k (g2Unit k),
    ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_pos (g2SMatrixKP_zero_pos k p) (g2SMatrixKP_zero_pos k (g2Unit k))

/-- On the affine wall $a_1 + 2 a_2 = k + 1$, the shifted Weyl denominator vanishes. -/
theorem g2WeylSum_rho_wall_zero (k a₁ a₂ : ℕ) (hwall : a₁ + 2 * a₂ = k + 1) :
    g2WeylSum k (1, 1) ((a₁ : ℤ) + 1, (a₂ : ℤ) + 1) = 0 := by
  rw [g2WeylSum_rho]
  have hm : ((k : ℝ) + 4) ≠ 0 := by positivity
  have harg : Real.pi * g2WeightForm (0, 1) ((a₁ : ℤ) + 1, (a₂ : ℤ) + 1) / ((k : ℝ) + 4) =
      Real.pi := by
    have hcast : (a₁ : ℝ) + 2 * (a₂ : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hwall
    have hform : g2WeightForm (0, 1) ((a₁ : ℤ) + 1, (a₂ : ℤ) + 1) = (k : ℝ) + 4 := by
      simp only [g2WeightForm_def]; push_cast; linarith
    rw [hform, mul_div_cancel_right₀ _ hm]
  rw [harg, Real.sin_pi]
  simp

/-! ### Finite Fourier Orthogonality on `ZMod (3 * m) × ZMod m` -/

private theorem exp_g2Form_periodic (k : ℕ) (u v : ℤ × ℤ) (a b : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I *
        (g2WeightForm u (v.1 + 3 * ((k : ℤ) + 4) * a, v.2 + ((k : ℤ) + 4) * b) : ℂ) /
          ((k : ℂ) + 4)) =
      Complex.exp (-2 * Real.pi * Complex.I * (g2WeightForm u v : ℂ) / ((k : ℂ) + 4)) := by
  have hm : ((k : ℂ) + 4) ≠ 0 := by
    have h : (0 : ℝ) < (k : ℝ) + 4 := by positivity
    exact_mod_cast h.ne'
  set n : ℤ := -(2 * u.1 * a + u.1 * b + 3 * u.2 * a + 2 * u.2 * b)
  have hdiff :
      -2 * Real.pi * Complex.I *
          (g2WeightForm u (v.1 + 3 * ((k : ℤ) + 4) * a, v.2 + ((k : ℤ) + 4) * b) : ℂ) /
            ((k : ℂ) + 4) =
        -2 * Real.pi * Complex.I * (g2WeightForm u v : ℂ) / ((k : ℂ) + 4) +
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [g2WeightForm_def, n]
    push_cast
    field_simp [hm]
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Well-defined torus character $\chi_u(x) = \exp(-2\pi i \langle u, x \rangle / (k + 4))$ on
`ZMod (3 * (k + 4)) × ZMod (k + 4)`. -/
private def g2TorusChar (k : ℕ) (u : ℤ × ℤ) (x : ZMod (3 * (k + 4)) × ZMod (k + 4)) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I *
    (g2WeightForm u ((x.1.val : ℤ), (x.2.val : ℤ)) : ℂ) / ((k : ℂ) + 4))

private theorem g2TorusChar_cast (k : ℕ) (u : ℤ × ℤ) (v₁ v₂ : ℤ) :
    g2TorusChar k u ((v₁ : ZMod (3 * (k + 4))), (v₂ : ZMod (k + 4))) =
      Complex.exp (-2 * Real.pi * Complex.I * (g2WeightForm u (v₁, v₂) : ℂ) / ((k : ℂ) + 4)) := by
  have h1 : (((v₁ : ZMod (3 * (k + 4))).val : ℤ) : ZMod (3 * (k + 4))) =
      (v₁ : ZMod (3 * (k + 4))) := by simp
  have h2 : (((v₂ : ZMod (k + 4)).val : ℤ) : ZMod (k + 4)) = (v₂ : ZMod (k + 4)) := by simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hv1 : (((v₁ : ZMod (3 * (k + 4))).val : ℤ)) = v₁ + 3 * ((k : ℤ) + 4) * (-a) := by
    push_cast at ha; linarith
  have hv2 : (((v₂ : ZMod (k + 4)).val : ℤ)) = v₂ + ((k : ℤ) + 4) * (-b) := by
    push_cast at hb; linarith
  simp only [g2TorusChar, hv1, hv2]
  exact exp_g2Form_periodic k u (v₁, v₂) (-a) (-b)

private theorem g2TorusChar_mul_conj (k : ℕ) (u₁ u₂ : ℤ × ℤ)
    (x : ZMod (3 * (k + 4)) × ZMod (k + 4)) :
    g2TorusChar k u₁ x * star (g2TorusChar k u₂ x) =
      g2TorusChar k (u₁.1 - u₂.1, u₁.2 - u₂.2) x := by
  simp only [g2TorusChar, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_add, Complex.conj_natCast, g2WeightForm_def]
  push_cast
  ring

private theorem sum_zmod_exp_eq (N : ℕ) [NeZero N] (c : ℤ) :
    ∑ t : ZMod N, Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (t.val : ℂ) / (N : ℂ)) =
      if (N : ℤ) ∣ c then (N : ℂ) else 0 := by
  set ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) / (N : ℂ))
  have hterm (t : ZMod N) :
      Complex.exp (-2 * Real.pi * Complex.I * (c : ℂ) * (t.val : ℂ) / (N : ℂ)) = ζ ^ t.val := by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  have hN0 : 0 < N := NeZero.pos N
  have hsum : ∑ t : ZMod N, ζ ^ t.val = ∑ i ∈ Finset.range N, ζ ^ i := by
    refine Finset.sum_nbij (fun t : ZMod N ↦ t.val) (fun t _ ↦ Finset.mem_range.mpr t.val_lt)
      (fun t₁ _ t₂ _ h ↦ ZMod.val_injective N h)
      (fun i hi ↦ ⟨(i : ZMod N), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  by_cases hdvd : (N : ℤ) ∣ c
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have harg : -2 * Real.pi * Complex.I * (((N : ℤ) * q : ℤ) : ℂ) / (N : ℂ) =
          ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNne]
      simp only [ζ, harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hq' : (c : ℂ) = ((-q : ℤ) : ℂ) * (N : ℂ) := by
        have hmul := congrArg (· * (N : ℂ)) hq
        have hstep : (-2 * Real.pi * Complex.I * (c : ℂ)) =
            (2 * Real.pi * Complex.I) * ((q : ℂ) * (N : ℂ)) := by
          have : -2 * Real.pi * Complex.I * (c : ℂ) / (N : ℂ) * (N : ℂ) =
              -2 * Real.pi * Complex.I * (c : ℂ) := div_mul_cancel₀ _ hNne
          linear_combination hmul - this
        have hstep2 : (2 * Real.pi * Complex.I) * (c : ℂ) =
            (2 * Real.pi * Complex.I) * (((-q : ℤ) : ℂ) * (N : ℂ)) := by
          push_cast; linear_combination -hstep
        exact mul_left_cancel₀ hpiI hstep2
      have hqZ : c = (-q) * (N : ℤ) := by exact_mod_cast hq'
      exact hdvd ⟨-q, by linarith⟩
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have harg : (N : ℂ) * (-2 * Real.pi * Complex.I * (c : ℂ) / (N : ℂ)) =
          ((-c : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hNne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ζ N
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζne)

private theorem sum_g2TorusChar (k : ℕ) (u : ℤ × ℤ) :
    ∑ x : ZMod (3 * (k + 4)) × ZMod (k + 4), g2TorusChar k u x =
      if (3 * ((k : ℤ) + 4) ∣ u.1) ∧ (((k : ℤ) + 4) ∣ u.2) then
        (3 * ((k : ℂ) + 4) ^ 2)
      else 0 := by
  let _ : NeZero (3 * (k + 4)) := ⟨by omega⟩
  let _ : NeZero (k + 4) := ⟨by omega⟩
  have hsplit (x : ZMod (3 * (k + 4)) × ZMod (k + 4)) :
      g2TorusChar k u x =
        Complex.exp (-2 * Real.pi * Complex.I * ((2 * u.1 + 3 * u.2 : ℤ) : ℂ) *
            (x.1.val : ℂ) / ((3 * (k + 4) : ℕ) : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((u.1 + 2 * u.2 : ℤ) : ℂ) *
            (x.2.val : ℂ) / ((k + 4 : ℕ) : ℂ)) := by
    simp only [g2TorusChar, ← Complex.exp_add, g2WeightForm_def]
    congr 1
    have hm : ((k : ℂ) + 4) ≠ 0 := by
      have h : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      exact_mod_cast h.ne'
    push_cast
    field_simp [hm]
    ring
  simp_rw [hsplit]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, sum_zmod_exp_eq, sum_zmod_exp_eq]
  have hiff : (((3 * (k + 4) : ℕ) : ℤ) ∣ (2 * u.1 + 3 * u.2) ∧
      ((k + 4 : ℕ) : ℤ) ∣ (u.1 + 2 * u.2)) ↔
      (3 * ((k : ℤ) + 4) ∣ u.1 ∧ ((k : ℤ) + 4) ∣ u.2) := by
    push_cast
    constructor
    · rintro ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
      refine ⟨⟨2 * q₁ - q₂, by linarith⟩, ⟨2 * q₂ - 3 * q₁, by linarith⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      refine ⟨⟨2 * a + b, by linarith⟩, ⟨3 * a + 2 * b, by linarith⟩⟩
  by_cases h : 3 * ((k : ℤ) + 4) ∣ u.1 ∧ ((k : ℤ) + 4) ∣ u.2
  · obtain ⟨h1, h2⟩ := hiff.mpr h
    simp only [h1, h2, h.1, h.2, and_self, ↓reduceIte]
    push_cast; ring
  · simp only [h, ↓reduceIte]
    by_cases h1 : ((3 * (k + 4) : ℕ) : ℤ) ∣ (2 * u.1 + 3 * u.2)
    · have h2 : ¬ ((k + 4 : ℕ) : ℤ) ∣ (u.1 + 2 * u.2) := fun h2 ↦ h (hiff.mp ⟨h1, h2⟩)
      simp only [h1, h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- Weyl action on the finite torus `ZMod (3 * (k + 4)) × ZMod (k + 4)`. -/
private def g2TorusWeyl (k : ℕ) (w : Fin 12)
    (x : ZMod (3 * (k + 4)) × ZMod (k + 4)) : ZMod (3 * (k + 4)) × ZMod (k + 4) :=
  let v := g2WeylOrbit w ((x.1.val : ℤ), (x.2.val : ℤ))
  ((v.1 : ZMod (3 * (k + 4))), (v.2 : ZMod (k + 4)))

private theorem g2TorusWeyl_cast (k : ℕ) (w : Fin 12) (v₁ v₂ : ℤ) :
    g2TorusWeyl k w ((v₁ : ZMod (3 * (k + 4))), (v₂ : ZMod (k + 4))) =
      (((g2WeylOrbit w (v₁, v₂)).1 : ZMod (3 * (k + 4))),
        ((g2WeylOrbit w (v₁, v₂)).2 : ZMod (k + 4))) := by
  have h1 : (((v₁ : ZMod (3 * (k + 4))).val : ℤ) : ZMod (3 * (k + 4))) =
      (v₁ : ZMod (3 * (k + 4))) := by simp
  have h2 : (((v₂ : ZMod (k + 4)).val : ℤ) : ZMod (k + 4)) = (v₂ : ZMod (k + 4)) := by simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1 h2
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hv1 : ((v₁ : ZMod (3 * (k + 4))).val : ℤ) = v₁ + 3 * ((k : ℤ) + 4) * (-a) := by
    push_cast at ha; linarith
  have hv2 : ((v₂ : ZMod (k + 4)).val : ℤ) = v₂ + ((k : ℤ) + 4) * (-b) := by
    push_cast at hb; linarith
  simp only [g2TorusWeyl, hv1, hv2, Prod.mk.injEq]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
  push_cast
  fin_cases w <;> simp only [g2WeylOrbit_eq]
  · exact ⟨⟨a, by ring⟩, ⟨b, by ring⟩⟩
  · exact ⟨⟨-a - b, by ring⟩, ⟨3 * a + 2 * b, by ring⟩⟩
  · exact ⟨⟨-2 * a - b, by ring⟩, ⟨3 * a + b, by ring⟩⟩
  · exact ⟨⟨-a, by ring⟩, ⟨-b, by ring⟩⟩
  · exact ⟨⟨a + b, by ring⟩, ⟨-3 * a - 2 * b, by ring⟩⟩
  · exact ⟨⟨2 * a + b, by ring⟩, ⟨-3 * a - b, by ring⟩⟩
  · exact ⟨⟨-a, by ring⟩, ⟨3 * a + b, by ring⟩⟩
  · exact ⟨⟨a + b, by ring⟩, ⟨-b, by ring⟩⟩
  · exact ⟨⟨2 * a + b, by ring⟩, ⟨-3 * a - 2 * b, by ring⟩⟩
  · exact ⟨⟨a, by ring⟩, ⟨-3 * a - b, by ring⟩⟩
  · exact ⟨⟨-a - b, by ring⟩, ⟨b, by ring⟩⟩
  · exact ⟨⟨-2 * a - b, by ring⟩, ⟨3 * a + 2 * b, by ring⟩⟩

private theorem g2TorusWeyl_mul (k : ℕ) (w₁ w₂ : Fin 12)
    (x : ZMod (3 * (k + 4)) × ZMod (k + 4)) :
    g2TorusWeyl k (g2WeylMul w₁ w₂) x = g2TorusWeyl k w₁ (g2TorusWeyl k w₂ x) := by
  have hx : x = (((x.1.val : ℤ) : ZMod (3 * (k + 4))), ((x.2.val : ℤ) : ZMod (k + 4))) := by
    ext <;> simp
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [g2TorusWeyl_cast, g2TorusWeyl_cast, g2TorusWeyl_cast, g2WeylOrbit_mul]

/-- The Weyl sum evaluated on the torus `ZMod (3 * (k + 4)) × ZMod (k + 4)`. -/
private def g2TorusWeylSum (k : ℕ) (u : ℤ × ℤ)
    (x : ZMod (3 * (k + 4)) × ZMod (k + 4)) : ℂ :=
  ∑ w : Fin 12, (g2WeylSign w : ℂ) * g2TorusChar k (g2WeylOrbit w u) x

private theorem g2TorusWeylSum_cast (k : ℕ) (u : ℤ × ℤ) (v₁ v₂ : ℤ) :
    g2TorusWeylSum k u ((v₁ : ZMod (3 * (k + 4))), (v₂ : ZMod (k + 4))) =
      g2WeylSum k u (v₁, v₂) := by
  simp only [g2TorusWeylSum, g2WeylSum, g2TorusChar_cast]

private theorem g2TorusWeylSum_weyl (k : ℕ) (u : ℤ × ℤ) (w₀ : Fin 12)
    (x : ZMod (3 * (k + 4)) × ZMod (k + 4)) :
    g2TorusWeylSum k u (g2TorusWeyl k w₀ x) = (g2WeylSign w₀ : ℂ) * g2TorusWeylSum k u x := by
  have hx : x = (((x.1.val : ℤ) : ZMod (3 * (k + 4))), ((x.2.val : ℤ) : ZMod (k + 4))) := by
    ext <;> simp
  rw [hx, g2TorusWeyl_cast, g2TorusWeylSum_cast, g2TorusWeylSum_cast, g2WeylSum_weylOrbit_right]

/-- Uniqueness of shifted alcove representatives modulo the affine Weyl action on the torus. -/
private theorem g2Alcove_torus_inj (k : ℕ) {p₁ p₂ : g2Alcove k} {w₁ w₂ : Fin 12}
    (h : g2TorusWeyl k w₁ ((((p₁.1.1 : ℤ) + 1 : ℤ) : ZMod (3 * (k + 4))),
        (((p₁.1.2 : ℤ) + 1 : ℤ) : ZMod (k + 4))) =
      g2TorusWeyl k w₂ ((((p₂.1.1 : ℤ) + 1 : ℤ) : ZMod (3 * (k + 4))),
        (((p₂.1.2 : ℤ) + 1 : ℤ) : ZMod (k + 4)))) :
    p₁ = p₂ ∧ w₁ = w₂ := by
  have hact := congrArg (g2TorusWeyl k (g2WeylInvEquiv w₂)) h
  rw [← g2TorusWeyl_mul, ← g2TorusWeyl_mul, g2WeylMul_inv_left] at hact
  set w := g2WeylMul (g2WeylInvEquiv w₂) w₁
  rw [g2TorusWeyl_cast, g2TorusWeyl_cast, g2WeylOrbit_zero, Prod.mk.injEq,
    ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub] at hact
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hact
  push_cast at ha hb
  have hp1 : (p₁.1.1 : ℤ) + 2 * (p₁.1.2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast p₁.2
  have hp2 : (p₂.1.1 : ℤ) + 2 * (p₂.1.2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast p₂.2
  set x₁ : ℤ := (p₁.1.1 : ℤ) + 1
  set y₁ : ℤ := (p₁.1.2 : ℤ) + 1
  set x₂ : ℤ := (p₂.1.1 : ℤ) + 1
  set y₂ : ℤ := (p₂.1.2 : ℤ) + 1
  set m : ℤ := (k : ℤ) + 4
  have hx1 : 1 ≤ x₁ := by omega
  have hy1 : 1 ≤ y₁ := by omega
  have h1 : x₁ + 2 * y₁ ≤ m - 1 := by omega
  have hx2 : 1 ≤ x₂ := by omega
  have hy2 : 1 ≤ y₂ := by omega
  have h2 : x₂ + 2 * y₂ ≤ m - 1 := by omega
  have hkey : ∀ w' : Fin 12,
      x₂ - (g2WeylOrbit w' (x₁, y₁)).1 = 3 * m * a →
      y₂ - (g2WeylOrbit w' (x₁, y₁)).2 = m * b →
      w' = 0 ∧ x₁ = x₂ ∧ y₁ = y₂ := by
    intro w' ha' hb'
    have hbd1 : -3 * m < x₂ - (g2WeylOrbit w' (x₁, y₁)).1 ∧
        x₂ - (g2WeylOrbit w' (x₁, y₁)).1 < 3 * m := by
      fin_cases w' <;> simp only [g2WeylOrbit_eq] <;> omega
    have hbd2 : -m < y₂ - (g2WeylOrbit w' (x₁, y₁)).2 ∧
        y₂ - (g2WeylOrbit w' (x₁, y₁)).2 < 2 * m := by
      fin_cases w' <;> simp only [g2WeylOrbit_eq] <;> omega
    have ha0 : a = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : a ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ a := by omega
        nlinarith
    have hb01 : b = 0 ∨ b = 1 := by
      by_contra hne
      have hcases : b ≤ -1 ∨ 2 ≤ b := by omega
      rcases hcases with hle | hge <;> nlinarith
    subst ha0
    rcases hb01 with rfl | rfl
    · fin_cases w' <;> simp only [g2WeylOrbit_eq] at ha' hb'
      · exact ⟨rfl, by omega, by omega⟩
      all_goals omega
    · fin_cases w' <;> simp only [g2WeylOrbit_eq] at ha' hb' <;> omega
  obtain ⟨hw0, hxx, hyy⟩ := hkey w ha hb
  have hp : p₁ = p₂ := Subtype.ext (Prod.ext (by omega) (by omega))
  have hw : w₁ = w₂ := by
    have := congrArg (g2WeylMul w₂) hw0
    have hmul : g2WeylMul w₂ (g2WeylMul (g2WeylInvEquiv w₂) w₁) = w₁ := by
      fin_cases w₁ <;> fin_cases w₂ <;> decide
    have hzero : g2WeylMul w₂ 0 = w₂ := by fin_cases w₂ <;> decide
    rw [hmul, hzero] at this
    exact this
  exact ⟨hp, hw⟩

/-- Every point of the torus is either fixed by a reflection (so alternating Weyl sums vanish on it)
or lies in the $W(G_2)$-orbit of a shifted alcove weight. -/
private theorem g2Torus_dichotomy (k : ℕ) (x : ZMod (3 * (k + 4)) × ZMod (k + 4)) :
    (∃ w : Fin 12, g2WeylSign w = -1 ∧ g2TorusWeyl k w x = x) ∨
      (∃ (p : g2Alcove k) (w : Fin 12),
        x = g2TorusWeyl k w ((((p.1.1 : ℤ) + 1 : ℤ) : ZMod (3 * (k + 4))),
          (((p.1.2 : ℤ) + 1 : ℤ) : ZMod (k + 4)))) := by
  classical
  set m : ℤ := (k : ℤ) + 4
  have hm : 0 < m := by omega
  -- Consider the integer norm N(u) = g2WeightForm3 u u ≥ 0 on the preimage of the W-orbit of x.
  let P : ℕ → Prop := fun n ↦
    ∃ (u : ℤ × ℤ) (w : Fin 12),
      g2TorusWeyl k w x = ((u.1 : ZMod (3 * (k + 4))), (u.2 : ZMod (k + 4))) ∧
      (g2WeightForm3 u u).toNat = n
  have hnonneg (u : ℤ × ℤ) : 0 ≤ g2WeightForm3 u u := by
    have h : 2 * g2WeightForm3 u u = (2 * u.1 + 3 * u.2) ^ 2 + 3 * u.2 ^ 2 := by
      simp only [g2WeightForm3]; ring
    nlinarith [sq_nonneg (2 * u.1 + 3 * u.2), sq_nonneg u.2]
  have hPex : ∃ n, P n := by
    refine ⟨(g2WeightForm3 ((x.1.val : ℤ), (x.2.val : ℤ)) ((x.1.val : ℤ), (x.2.val : ℤ))).toNat,
      ((x.1.val : ℤ), (x.2.val : ℤ)), 0, ?_, rfl⟩
    ext <;> simp [g2TorusWeyl, g2WeylOrbit_eq]
  let n₀ := Nat.find hPex
  obtain ⟨u₀, w₀, hu₀, hn₀⟩ := Nat.find_spec hPex
  have hmin : ∀ (u : ℤ × ℤ) (w : Fin 12),
      g2TorusWeyl k w x = ((u.1 : ZMod (3 * (k + 4))), (u.2 : ZMod (k + 4))) →
      g2WeightForm3 u₀ u₀ ≤ g2WeightForm3 u u := by
    intro u w hu
    have hle : n₀ ≤ (g2WeightForm3 u u).toNat := Nat.find_min' hPex ⟨u, w, hu, rfl⟩
    have h0 := hnonneg u₀
    have h1 := hnonneg u
    omega
  -- Move u₀ into the dominant cone {a ≥ 0, b ≥ 0} by a W-element w₁.
  have hdom : ∃ w₁ : Fin 12, 0 ≤ (g2WeylOrbit w₁ u₀).1 ∧ 0 ≤ (g2WeylOrbit w₁ u₀).2 := by
    by_contra hall
    push Not at hall
    have h0 : 0 ≤ u₀.1 → u₀.2 < 0 := hall 0
    have h1 : 0 ≤ -u₀.1 - 3 * u₀.2 → u₀.1 + 2 * u₀.2 < 0 := hall 1
    have h2 : 0 ≤ -2 * u₀.1 - 3 * u₀.2 → u₀.1 + u₀.2 < 0 := hall 2
    have h3 : 0 ≤ -u₀.1 → -u₀.2 < 0 := hall 3
    have h4 : 0 ≤ u₀.1 + 3 * u₀.2 → -u₀.1 - 2 * u₀.2 < 0 := hall 4
    have h5 : 0 ≤ 2 * u₀.1 + 3 * u₀.2 → -u₀.1 - u₀.2 < 0 := hall 5
    have h6 : 0 ≤ -u₀.1 → u₀.1 + u₀.2 < 0 := hall 6
    have h7 : 0 ≤ u₀.1 + 3 * u₀.2 → -u₀.2 < 0 := hall 7
    have h8 : 0 ≤ 2 * u₀.1 + 3 * u₀.2 → -u₀.1 - 2 * u₀.2 < 0 := hall 8
    have h9 : 0 ≤ u₀.1 → -u₀.1 - u₀.2 < 0 := hall 9
    have h10 : 0 ≤ -u₀.1 - 3 * u₀.2 → u₀.2 < 0 := hall 10
    have h11 : 0 ≤ -2 * u₀.1 - 3 * u₀.2 → u₀.1 + 2 * u₀.2 < 0 := hall 11
    omega
  obtain ⟨w₁, ha_nn, hb_nn⟩ := hdom
  set u := g2WeylOrbit w₁ u₀
  set w := g2WeylMul w₁ w₀
  have hu : g2TorusWeyl k w x = ((u.1 : ZMod (3 * (k + 4))), (u.2 : ZMod (k + 4))) := by
    rw [g2TorusWeyl_mul, hu₀, g2TorusWeyl_cast]
  have hnorm_u : g2WeightForm3 u u = g2WeightForm3 u₀ u₀ := g2WeightForm3_weylOrbit_both w₁ u₀ u₀
  -- Minimality against shifting by (0, -m) forces u.1 + 2 * u.2 ≤ m.
  have hshift : g2TorusWeyl k w x =
      ((u.1 : ZMod (3 * (k + 4))), ((u.2 - m : ℤ) : ZMod (k + 4))) := by
    rw [hu]; congr 1
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨-1, by push_cast; ring⟩
  have hmin_shift := hmin (u.1, u.2 - m) w hshift
  rw [← hnorm_u] at hmin_shift
  have hdiff : g2WeightForm3 (u.1, u.2 - m) (u.1, u.2 - m) - g2WeightForm3 u u =
      6 * m * (m - u.1 - 2 * u.2) := by
    simp only [g2WeightForm3]; ring
  have hbound : u.1 + 2 * u.2 ≤ m := by nlinarith
  -- Helper: if a reflection r fixes the torus class of u, then its conjugate fixes x.
  have hrefl (r : Fin 12) (hr : g2WeylSign r = -1)
      (hfix : g2TorusWeyl k r ((u.1 : ZMod (3 * (k + 4))), (u.2 : ZMod (k + 4))) =
        ((u.1 : ZMod (3 * (k + 4))), (u.2 : ZMod (k + 4)))) :
      ∃ wr : Fin 12, g2WeylSign wr = -1 ∧ g2TorusWeyl k wr x = x := by
    refine ⟨g2WeylMul (g2WeylInvEquiv w) (g2WeylMul r w), ?_, ?_⟩
    · rw [g2WeylSign_mul, g2WeylSign_mul, g2WeylSign_inv, hr]
      have hs := g2WeylSign_sq w
      linarith
    · rw [g2TorusWeyl_mul, g2TorusWeyl_mul, hu, hfix, ← hu, ← g2TorusWeyl_mul, g2WeylMul_inv_left]
      ext <;> simp [g2TorusWeyl, g2WeylOrbit_eq]
  by_cases h1 : u.1 = 0
  · left
    refine hrefl 6 rfl ?_
    rw [g2TorusWeyl_cast]
    change (((-u.1 : ℤ) : ZMod (3 * (k + 4))), ((u.1 + u.2 : ℤ) : ZMod (k + 4))) = _
    simp [h1]
  · by_cases h2 : u.2 = 0
    · left
      refine hrefl 7 rfl ?_
      rw [g2TorusWeyl_cast]
      change (((u.1 + 3 * u.2 : ℤ) : ZMod (3 * (k + 4))), ((-u.2 : ℤ) : ZMod (k + 4))) = _
      simp [h2]
    · by_cases h3 : u.1 + 2 * u.2 = m
      · left
        refine hrefl 9 rfl ?_
        rw [g2TorusWeyl_cast]
        change ((u.1 : ZMod (3 * (k + 4))), ((-u.1 - u.2 : ℤ) : ZMod (k + 4))) = _
        simp only [Prod.mk.injEq, true_and]
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨1, by push_cast; linarith⟩
      · right
        have ha_pos : 1 ≤ u.1 := by omega
        have hb_pos : 1 ≤ u.2 := by omega
        have hlt : u.1 + 2 * u.2 ≤ m - 1 := by omega
        let p : g2Alcove k := ⟨((u.1 - 1).toNat, (u.2 - 1).toNat), by omega⟩
        refine ⟨p, g2WeylInvEquiv w, ?_⟩
        have hp1 : ((p.1.1 : ℤ) + 1) = u.1 := by simp [p]; omega
        have hp2 : ((p.1.2 : ℤ) + 1) = u.2 := by simp [p]; omega
        rw [hp1, hp2, ← hu, ← g2TorusWeyl_mul, g2WeylMul_inv_left]
        ext <;> simp [g2TorusWeyl, g2WeylOrbit_eq]

/-- **Unitarity / orthogonality of the Kac--Peterson $S$-matrix for $\mathfrak{g}_2$**:
$\sum_{r \in P_+^k} S^{\mathrm{KP}}_{p, r} \overline{S^{\mathrm{KP}}_{q, r}} = \delta_{p, q}$. -/
theorem g2SMatrixKP_orthog (k : ℕ) (p q : g2Alcove k) :
    ∑ r : g2Alcove k, g2SMatrixKP k p r * star (g2SMatrixKP k q r) =
      if p = q then 1 else 0 := by
  set u : ℤ × ℤ := ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ) + 1)
  set v : ℤ × ℤ := ((q.1.1 : ℤ) + 1, (q.1.2 : ℤ) + 1)
  -- Step 1: Compute the full torus inner product of g2TorusWeylSum u and g2TorusWeylSum v.
  have htorus :
      ∑ x : ZMod (3 * (k + 4)) × ZMod (k + 4),
          g2TorusWeylSum k u x * star (g2TorusWeylSum k v x) =
        if p = q then (36 * ((k : ℂ) + 4) ^ 2) else 0 := by
    simp only [g2TorusWeylSum, Complex.star_def, map_sum, map_mul, map_intCast]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (w₁ : Fin 12) :
        ∑ x : ZMod (3 * (k + 4)) × ZMod (k + 4),
          ∑ w₂ : Fin 12,
            (g2WeylSign w₁ : ℂ) * g2TorusChar k (g2WeylOrbit w₁ u) x *
              ((g2WeylSign w₂ : ℂ) * (starRingEnd ℂ) (g2TorusChar k (g2WeylOrbit w₂ v) x)) =
          ∑ w₂ : Fin 12, (g2WeylSign w₁ : ℂ) * (g2WeylSign w₂ : ℂ) *
            ∑ x : ZMod (3 * (k + 4)) × ZMod (k + 4),
              g2TorusChar k
                ((g2WeylOrbit w₁ u).1 - (g2WeylOrbit w₂ v).1,
                 (g2WeylOrbit w₁ u).2 - (g2WeylOrbit w₂ v).2) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hmc := g2TorusChar_mul_conj k (g2WeylOrbit w₁ u) (g2WeylOrbit w₂ v) x
      rw [Complex.star_def] at hmc
      rw [← hmc]
      ring
    simp_rw [hinner, sum_g2TorusChar]
    -- The condition (3m | a, m | b) for w₁ u - w₂ v holds iff p = q and w₁ = w₂.
    have hcond (w₁ w₂ : Fin 12) :
        (3 * ((k : ℤ) + 4) ∣ (g2WeylOrbit w₁ u).1 - (g2WeylOrbit w₂ v).1 ∧
          ((k : ℤ) + 4) ∣ (g2WeylOrbit w₁ u).2 - (g2WeylOrbit w₂ v).2) ↔
        (p = q ∧ w₁ = w₂) := by
      constructor
      · intro h
        apply g2Alcove_torus_inj k
        rw [g2TorusWeyl_cast, g2TorusWeyl_cast, Prod.mk.injEq,
          ZMod.intCast_eq_intCast_iff_dvd_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
        have h1' : 3 * ((k : ℤ) + 4) ∣ (g2WeylOrbit w₂ v).1 - (g2WeylOrbit w₁ u).1 := by
          simpa [neg_sub] using dvd_neg.mpr h.1
        have h2' : ((k : ℤ) + 4) ∣ (g2WeylOrbit w₂ v).2 - (g2WeylOrbit w₁ u).2 := by
          simpa [neg_sub] using dvd_neg.mpr h.2
        exact ⟨by simpa [u, v] using h1', by simpa [u, v] using h2'⟩
      · rintro ⟨rfl, rfl⟩
        simp [u, v]
    simp_rw [hcond]
    by_cases hpq : p = q
    · simp only [hpq, true_and, ↓reduceIte]
      have hdiag (w₁ : Fin 12) :
          ∑ w₂ : Fin 12, (g2WeylSign w₁ : ℂ) * (g2WeylSign w₂ : ℂ) *
              (if w₁ = w₂ then 3 * ((k : ℂ) + 4) ^ 2 else 0) =
            3 * ((k : ℂ) + 4) ^ 2 := by
        rw [Finset.sum_eq_single w₁]
        · have hs : (g2WeylSign w₁ : ℂ) * (g2WeylSign w₁ : ℂ) = 1 := by
            fin_cases w₁ <;> simp [g2WeylSign_def]
          simp [hs]
        · intro w₂ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdiag]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · simp [hpq]
  -- Step 2: Collapse the torus sum to 12 times the alcove sum via dichotomy and injectivity.
  let emb : g2Alcove k × Fin 12 → ZMod (3 * (k + 4)) × ZMod (k + 4) := fun ⟨r, w⟩ ↦
    g2TorusWeyl k w ((((r.1.1 : ℤ) + 1 : ℤ) : ZMod (3 * (k + 4))),
      (((r.1.2 : ℤ) + 1 : ℤ) : ZMod (k + 4)))
  have hemb_inj : Function.Injective emb := by
    rintro ⟨r₁, w₁⟩ ⟨r₂, w₂⟩ h
    obtain ⟨hr, hw⟩ := g2Alcove_torus_inj k h
    exact Prod.ext hr hw
  have hzero_outside : ∀ x ∈ (Finset.univ : Finset (ZMod (3 * (k + 4)) × ZMod (k + 4))),
      x ∉ Finset.univ.image emb →
      g2TorusWeylSum k u x * star (g2TorusWeylSum k v x) = 0 := by
    intro x _ hx
    rcases g2Torus_dichotomy k x with ⟨w, hw_sgn, hw_fix⟩ | ⟨r, w, rfl⟩
    · have h0 : g2TorusWeylSum k u x = 0 := by
        have heq := g2TorusWeylSum_weyl k u w x
        rw [hw_fix, hw_sgn] at heq
        simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at heq
        have h2 : (2 : ℂ) * g2TorusWeylSum k u x = 0 := by linear_combination heq
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [h0, zero_mul]
    · exact absurd (Finset.mem_image.mpr ⟨(r, w), Finset.mem_univ _, rfl⟩) hx
  have hcollapse :
      ∑ x : ZMod (3 * (k + 4)) × ZMod (k + 4),
          g2TorusWeylSum k u x * star (g2TorusWeylSum k v x) =
        12 * ∑ r : g2Alcove k, g2WeylSum k u ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1) *
          star (g2WeylSum k v ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1)) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)) hzero_outside,
      Finset.sum_image (fun a _ b _ h ↦ hemb_inj h), Fintype.sum_prod_type]
    have hterm (r : g2Alcove k) (w : Fin 12) :
        g2TorusWeylSum k u (emb (r, w)) * star (g2TorusWeylSum k v (emb (r, w))) =
          g2WeylSum k u ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1) *
            star (g2WeylSum k v ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1)) := by
      simp only [emb, g2TorusWeylSum_weyl, g2TorusWeylSum_cast, Complex.star_def, map_mul,
        map_intCast]
      have hs : (g2WeylSign w : ℂ) * (g2WeylSign w : ℂ) = 1 := by
        fin_cases w <;> simp [g2WeylSign_def]
      calc (g2WeylSign w : ℂ) * g2WeylSum k u ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1) *
            ((g2WeylSign w : ℂ) *
              (starRingEnd ℂ) (g2WeylSum k v ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1)))
          = ((g2WeylSign w : ℂ) * (g2WeylSign w : ℂ)) *
              (g2WeylSum k u ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1) *
                (starRingEnd ℂ) (g2WeylSum k v ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1))) := by ring
        _ = _ := by rw [hs, one_mul]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    norm_num
  -- Step 3: Multiply by the normalization factor 1 / (3 * (k + 4)^2).
  have hpre :
      ∑ r : g2Alcove k, g2SMatrixKP k p r * star (g2SMatrixKP k q r) =
        (1 / (3 * ((k : ℂ) + 4) ^ 2)) *
          ∑ r : g2Alcove k, g2WeylSum k u ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1) *
            star (g2WeylSum k v ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1)) := by
    have hsq : ((Real.sqrt 3 : ℂ) * ((k : ℂ) + 4)) ^ 2 = 3 * ((k : ℂ) + 4) ^ 2 := by
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      push_cast; ring
    have hcoef : (-(1 : ℂ) / ((Real.sqrt 3 : ℂ) * ((k : ℂ) + 4))) *
        (-(1 : ℂ) / ((Real.sqrt 3 : ℂ) * ((k : ℂ) + 4))) =
          1 / (3 * ((k : ℂ) + 4) ^ 2) := by
      rw [div_mul_div_comm, ← sq ((Real.sqrt 3 : ℂ) * ((k : ℂ) + 4)), hsq]; ring
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [g2SMatrixKP_eq_mul_weylSum, Complex.star_def, map_mul, map_div₀, map_neg, map_one,
      map_add, Complex.conj_ofReal, map_ofNat]
    change (-(1 : ℂ) / ((Real.sqrt 3 : ℂ) * ((k : ℂ) + 4)) *
        g2WeylSum k u ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1)) *
      (-(1 : ℂ) / ((Real.sqrt 3 : ℂ) * ((k : ℂ) + 4)) *
        (starRingEnd ℂ) (g2WeylSum k v ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1))) = _
    rw [← hcoef]
    ring
  rw [hpre]
  have hsum_eq :
      ∑ r : g2Alcove k, g2WeylSum k u ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1) *
          star (g2WeylSum k v ((r.1.1 : ℤ) + 1, (r.1.2 : ℤ) + 1)) =
        if p = q then 3 * ((k : ℂ) + 4) ^ 2 else 0 := by
    have h12 : (12 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h12
    rw [← hcollapse, htorus]
    split_ifs <;> ring
  rw [hsum_eq]
  have h3m_ne : 3 * ((k : ℂ) + 4) ^ 2 ≠ 0 := by
    have h : (0 : ℝ) < 3 * ((k : ℝ) + 4) ^ 2 := by positivity
    exact_mod_cast h.ne'
  split_ifs
  · exact one_div_mul_cancel h3m_ne
  · simp

/-- Global dimension identity: $\sum_{p \in P_+^k} d_p^2 = (S^{\mathrm{KP}}_{0, 0})^{-2}$. -/
theorem g2QDim_sum_sq (k : ℕ) :
    (∑ p : g2Alcove k, g2QDim k p ^ 2 : ℝ) =
      1 / (g2SMatrixKP k (g2Unit k) (g2Unit k)).re ^ 2 := by
  have h00_pos := g2SMatrixKP_zero_pos k (g2Unit k)
  have h00_ne : (g2SMatrixKP k (g2Unit k) (g2Unit k)).re ≠ 0 := h00_pos.ne'
  have h0 := g2SMatrixKP_orthog k (g2Unit k) (g2Unit k)
  simp only [↓reduceIte] at h0
  have hreal : (∑ p : g2Alcove k, (g2SMatrixKP k (g2Unit k) p).re ^ 2) = 1 := by
    have := congrArg Complex.re h0
    simp only [Complex.one_re, Complex.re_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    conv_rhs => rw [g2SMatrixKP_zero_eq_ofReal k p]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
  have hterm (p : g2Alcove k) :
      g2QDim k p ^ 2 = (g2SMatrixKP k (g2Unit k) p).re ^ 2 /
        (g2SMatrixKP k (g2Unit k) (g2Unit k)).re ^ 2 := by
    simp only [g2QDim, g2SMatrix_def]
    conv_lhs =>
      rw [g2SMatrixKP_zero_eq_ofReal k p, g2SMatrixKP_zero_eq_ofReal k (g2Unit k),
        ← Complex.ofReal_div, Complex.ofReal_re, div_pow]
  simp_rw [hterm, ← Finset.sum_div, hreal]

/-- Orthogonality of the normalized modular $S$-matrix `g2SMatrix k`. -/
theorem g2SMatrix_orthog (k : ℕ) (p q : g2Alcove k) :
    ∑ r : g2Alcove k, g2SMatrix k p r * star (g2SMatrix k q r) =
      if p = q then ((∑ s : g2Alcove k, g2QDim k s ^ 2 : ℝ) : ℂ) else 0 := by
  have h00_real := g2SMatrixKP_zero_eq_ofReal k (g2Unit k)
  have h00_conj : star (g2SMatrixKP k (g2Unit k) (g2Unit k)) =
      g2SMatrixKP k (g2Unit k) (g2Unit k) := g2SMatrixKP_conj k (g2Unit k) (g2Unit k)
  have hlhs :
      ∑ r : g2Alcove k, g2SMatrix k p r * star (g2SMatrix k q r) =
        (∑ r : g2Alcove k, g2SMatrixKP k p r * star (g2SMatrixKP k q r)) /
          (g2SMatrixKP k (g2Unit k) (g2Unit k) ^ 2) := by
    simp only [g2SMatrix_def, Complex.star_def, map_div₀]
    rw [← Complex.star_def, h00_conj]
    simp_rw [div_mul_div_comm, ← sq]
    rw [← Finset.sum_div]
  rw [hlhs, g2SMatrixKP_orthog k p q, g2QDim_sum_sq k]
  split_ifs
  · rw [h00_real]; push_cast; rfl
  · simp

theorem g2Twist_unit (k : ℕ) : g2Twist k (g2Unit k) = 1 := by
  simp [g2Twist_def, g2WeightForm_def]

theorem g2Twist_norm (k : ℕ) (p : g2Alcove k) : ‖g2Twist k p‖ = 1 := by
  rw [g2Twist_def]
  have harg : Real.pi * Complex.I *
      (g2WeightForm ((p.1.1 : ℤ), (p.1.2 : ℤ)) ((p.1.1 : ℤ) + 2, (p.1.2 : ℤ) + 2) : ℂ) /
        ((k : ℂ) + 4) =
      (((Real.pi * g2WeightForm ((p.1.1 : ℤ), (p.1.2 : ℤ))
        ((p.1.1 : ℤ) + 2, (p.1.2 : ℤ) + 2) / ((k : ℝ) + 4)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-! ### Character Separation of $(c_1, c_2)$ on $\overline{A_0}$ at $v_0 = e^{\pi i / (3 m)}$ -/

/-- The quantum parameter $v_0 = \exp(\pi i / (3(k + 4)))$ for level-$k$ affine $\mathfrak{g}_2$. -/
def g2RootOfUnity (k : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (3 * ((k : ℂ) + 4)))

theorem g2RootOfUnity_def (k : ℕ) :
    g2RootOfUnity k = Complex.exp (Real.pi * Complex.I / (3 * ((k : ℂ) + 4))) := by
  unfold g2RootOfUnity; rfl

@[simp] theorem g2RootOfUnity_ne_zero (k : ℕ) : g2RootOfUnity k ≠ 0 :=
  Complex.exp_ne_zero _

theorem g2RootOfUnity_zpow (k : ℕ) (n : ℤ) :
    g2RootOfUnity k ^ n =
      Complex.exp (((n : ℝ) * Real.pi / (3 * ((k : ℝ) + 4)) : ℝ) * Complex.I) := by
  rw [g2RootOfUnity, ← Complex.exp_int_mul]
  congr 1; push_cast; ring

/-- The fundamental $7$-dimensional character eigenvalue $c_1(\mu; v)$ at $v \in F^\times$. -/
def g2Char1 {F : Type*} [DivisionRing F] (v : F) (μ : ℤ × ℤ) : F :=
  let x := μ.1 + 1
  let y := μ.2 + 1
  1 + v ^ (2 * x) + v ^ (-(2 * x)) +
    v ^ (2 * x + 6 * y) + v ^ (-(2 * x + 6 * y)) +
    v ^ (4 * x + 6 * y) + v ^ (-(4 * x + 6 * y))

theorem g2Char1_def {F : Type*} [DivisionRing F] (v : F) (μ : ℤ × ℤ) :
    g2Char1 v μ =
      1 + v ^ (2 * (μ.1 + 1)) + v ^ (-(2 * (μ.1 + 1))) +
        v ^ (2 * (μ.1 + 1) + 6 * (μ.2 + 1)) + v ^ (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1))) +
        v ^ (4 * (μ.1 + 1) + 6 * (μ.2 + 1)) + v ^ (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1))) := by
  unfold g2Char1; rfl

/-- The adjoint $14$-dimensional character eigenvalue $c_2(\mu; v)$ at $v \in F^\times$. -/
def g2Char2 {F : Type*} [DivisionRing F] (v : F) (μ : ℤ × ℤ) : F :=
  let x := μ.1 + 1
  let y := μ.2 + 1
  2 + v ^ (2 * x) + v ^ (-(2 * x)) +
    v ^ (2 * x + 6 * y) + v ^ (-(2 * x + 6 * y)) +
    v ^ (4 * x + 6 * y) + v ^ (-(4 * x + 6 * y)) +
    v ^ (6 * y) + v ^ (-(6 * y)) +
    v ^ (6 * x + 6 * y) + v ^ (-(6 * x + 6 * y)) +
    v ^ (6 * x + 12 * y) + v ^ (-(6 * x + 12 * y))

theorem g2Char2_def {F : Type*} [DivisionRing F] (v : F) (μ : ℤ × ℤ) :
    g2Char2 v μ =
      2 + v ^ (2 * (μ.1 + 1)) + v ^ (-(2 * (μ.1 + 1))) +
        v ^ (2 * (μ.1 + 1) + 6 * (μ.2 + 1)) + v ^ (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1))) +
        v ^ (4 * (μ.1 + 1) + 6 * (μ.2 + 1)) + v ^ (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1))) +
        v ^ (6 * (μ.2 + 1)) + v ^ (-(6 * (μ.2 + 1))) +
        v ^ (6 * (μ.1 + 1) + 6 * (μ.2 + 1)) + v ^ (-(6 * (μ.1 + 1) + 6 * (μ.2 + 1))) +
        v ^ (6 * (μ.1 + 1) + 12 * (μ.2 + 1)) + v ^ (-(6 * (μ.1 + 1) + 12 * (μ.2 + 1))) := by
  unfold g2Char2; rfl

private theorem exp_add_exp_neg_eq_two_cos (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp ((-(θ : ℂ)) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [show (-(θ : ℂ)) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos]
  push_cast; ring

private theorem g2Char1_at_root (k : ℕ) (μ : ℤ × ℤ) :
    let m : ℝ := (k : ℝ) + 4
    let φ₁ : ℝ := Real.pi * (2 * ((μ.1 : ℝ) + 1)) / (3 * m)
    let φ₂ : ℝ := Real.pi * (2 * ((μ.1 : ℝ) + 1) + 6 * ((μ.2 : ℝ) + 1)) / (3 * m)
    let φ₃ : ℝ := -(φ₁ + φ₂)
    g2Char1 (g2RootOfUnity k) μ =
      ((1 + (2 * Real.cos φ₁ + 2 * Real.cos φ₂ + 2 * Real.cos φ₃) : ℝ) : ℂ) := by
  intro m φ₁ φ₂ φ₃
  have hpair (n : ℤ) :
      g2RootOfUnity k ^ n + g2RootOfUnity k ^ (-n) =
        ((2 * Real.cos (Real.pi * (n : ℝ) / (3 * m)) : ℝ) : ℂ) := by
    rw [g2RootOfUnity_zpow, g2RootOfUnity_zpow]
    have h1 : ((n : ℝ) * Real.pi / (3 * ((k : ℝ) + 4)) : ℝ) = Real.pi * (n : ℝ) / (3 * m) := by
      simp only [m]; ring
    have h2 : (((-n : ℤ) : ℝ) * Real.pi / (3 * ((k : ℝ) + 4)) : ℝ) =
        -(Real.pi * (n : ℝ) / (3 * m)) := by
      simp only [m]; push_cast; ring
    rw [h1, h2, Complex.ofReal_neg, exp_add_exp_neg_eq_two_cos]
  have h3cos : Real.cos φ₃ = Real.cos (Real.pi * ((4 * (μ.1 + 1) + 6 * (μ.2 + 1) : ℤ) : ℝ) /
      (3 * m)) := by
    rw [show φ₃ = -(Real.pi * ((4 * (μ.1 + 1) + 6 * (μ.2 + 1) : ℤ) : ℝ) / (3 * m)) by
      simp only [φ₃, φ₁, φ₂]; push_cast; ring, Real.cos_neg]
  simp only [g2Char1]
  calc 1 + g2RootOfUnity k ^ (2 * (μ.1 + 1)) + g2RootOfUnity k ^ (-(2 * (μ.1 + 1))) +
        g2RootOfUnity k ^ (2 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
        g2RootOfUnity k ^ (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1))) +
        g2RootOfUnity k ^ (4 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
        g2RootOfUnity k ^ (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1)))
      = 1 + (g2RootOfUnity k ^ (2 * (μ.1 + 1)) + g2RootOfUnity k ^ (-(2 * (μ.1 + 1)))) +
        (g2RootOfUnity k ^ (2 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
          g2RootOfUnity k ^ (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1)))) +
        (g2RootOfUnity k ^ (4 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
          g2RootOfUnity k ^ (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1)))) := by ring
    _ = _ := by
      rw [hpair, hpair, hpair, h3cos]
      have h1' : Real.pi * ((2 * (μ.1 + 1) : ℤ) : ℝ) / (3 * m) = φ₁ := by
        simp only [φ₁]; push_cast; ring
      have h2' : Real.pi * ((2 * (μ.1 + 1) + 6 * (μ.2 + 1) : ℤ) : ℝ) / (3 * m) = φ₂ := by
        simp only [φ₂]; push_cast; ring
      rw [h1', h2']
      push_cast; ring

private theorem g2Char2_at_root (k : ℕ) (μ : ℤ × ℤ) :
    let m : ℝ := (k : ℝ) + 4
    let φ₁ : ℝ := Real.pi * (2 * ((μ.1 : ℝ) + 1)) / (3 * m)
    let φ₂ : ℝ := Real.pi * (2 * ((μ.1 : ℝ) + 1) + 6 * ((μ.2 : ℝ) + 1)) / (3 * m)
    let φ₃ : ℝ := -(φ₁ + φ₂)
    let a₁ := 2 * Real.cos φ₁
    let a₂ := 2 * Real.cos φ₂
    let a₃ := 2 * Real.cos φ₃
    g2Char2 (g2RootOfUnity k) μ = ((2 + (a₁ * a₂ + a₂ * a₃ + a₃ * a₁) : ℝ) : ℂ) := by
  intro m φ₁ φ₂ φ₃ a₁ a₂ a₃
  have hpair (n : ℤ) :
      g2RootOfUnity k ^ n + g2RootOfUnity k ^ (-n) =
        ((2 * Real.cos (Real.pi * (n : ℝ) / (3 * m)) : ℝ) : ℂ) := by
    rw [g2RootOfUnity_zpow, g2RootOfUnity_zpow]
    have h1 : ((n : ℝ) * Real.pi / (3 * ((k : ℝ) + 4)) : ℝ) = Real.pi * (n : ℝ) / (3 * m) := by
      simp only [m]; ring
    have h2 : (((-n : ℤ) : ℝ) * Real.pi / (3 * ((k : ℝ) + 4)) : ℝ) =
        -(Real.pi * (n : ℝ) / (3 * m)) := by
      simp only [m]; push_cast; ring
    rw [h1, h2, Complex.ofReal_neg, exp_add_exp_neg_eq_two_cos]
  have hprod (α β : ℝ) :
      (2 * Real.cos α) * (2 * Real.cos β) = 2 * Real.cos (α - β) + 2 * Real.cos (α + β) := by
    have h1 := Real.cos_sub α β
    have h2 := Real.cos_add α β
    linarith
  have he2 : a₁ * a₂ + a₂ * a₃ + a₃ * a₁ =
      2 * Real.cos φ₁ + 2 * Real.cos φ₂ + 2 * Real.cos φ₃ +
      2 * Real.cos (φ₂ - φ₁) + 2 * Real.cos (φ₁ - φ₃) + 2 * Real.cos (φ₂ - φ₃) := by
    simp only [a₁, a₂, a₃]
    rw [hprod φ₁ φ₂, hprod φ₂ φ₃, hprod φ₃ φ₁]
    have hc1 : Real.cos (φ₁ - φ₂) = Real.cos (φ₂ - φ₁) := by rw [← Real.cos_neg]; ring_nf
    have hc2 : Real.cos (φ₁ + φ₂) = Real.cos φ₃ := by simp only [φ₃, Real.cos_neg]
    have hc3 : Real.cos (φ₂ + φ₃) = Real.cos φ₁ := by
      rw [show φ₂ + φ₃ = -φ₁ by simp only [φ₃]; ring, Real.cos_neg]
    have hc4 : Real.cos (φ₃ - φ₁) = Real.cos (φ₁ - φ₃) := by rw [← Real.cos_neg]; ring_nf
    have hc5 : Real.cos (φ₃ + φ₁) = Real.cos φ₂ := by
      rw [show φ₃ + φ₁ = -φ₂ by simp only [φ₃]; ring, Real.cos_neg]
    rw [hc1, hc2, hc3, hc4, hc5]; ring
  have h1' : Real.pi * ((2 * (μ.1 + 1) : ℤ) : ℝ) / (3 * m) = φ₁ := by
    simp only [φ₁]; push_cast; ring
  have h2' : Real.pi * ((2 * (μ.1 + 1) + 6 * (μ.2 + 1) : ℤ) : ℝ) / (3 * m) = φ₂ := by
    simp only [φ₂]; push_cast; ring
  have h3' : Real.cos (Real.pi * ((4 * (μ.1 + 1) + 6 * (μ.2 + 1) : ℤ) : ℝ) / (3 * m)) =
      Real.cos φ₃ := by
    rw [show φ₃ = -(Real.pi * ((4 * (μ.1 + 1) + 6 * (μ.2 + 1) : ℤ) : ℝ) / (3 * m)) by
      simp only [φ₃, φ₁, φ₂]; push_cast; ring, Real.cos_neg]
  have h4' : Real.pi * ((6 * (μ.2 + 1) : ℤ) : ℝ) / (3 * m) = φ₂ - φ₁ := by
    simp only [φ₁, φ₂]; push_cast; ring
  have h5' : Real.pi * ((6 * (μ.1 + 1) + 6 * (μ.2 + 1) : ℤ) : ℝ) / (3 * m) = φ₁ - φ₃ := by
    simp only [φ₃, φ₁, φ₂]; push_cast; ring
  have h6' : Real.pi * ((6 * (μ.1 + 1) + 12 * (μ.2 + 1) : ℤ) : ℝ) / (3 * m) = φ₂ - φ₃ := by
    simp only [φ₃, φ₁, φ₂]; push_cast; ring
  simp only [g2Char2]
  calc 2 + g2RootOfUnity k ^ (2 * (μ.1 + 1)) + g2RootOfUnity k ^ (-(2 * (μ.1 + 1))) +
        g2RootOfUnity k ^ (2 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
        g2RootOfUnity k ^ (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1))) +
        g2RootOfUnity k ^ (4 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
        g2RootOfUnity k ^ (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1))) +
        g2RootOfUnity k ^ (6 * (μ.2 + 1)) + g2RootOfUnity k ^ (-(6 * (μ.2 + 1))) +
        g2RootOfUnity k ^ (6 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
        g2RootOfUnity k ^ (-(6 * (μ.1 + 1) + 6 * (μ.2 + 1))) +
        g2RootOfUnity k ^ (6 * (μ.1 + 1) + 12 * (μ.2 + 1)) +
        g2RootOfUnity k ^ (-(6 * (μ.1 + 1) + 12 * (μ.2 + 1)))
      = 2 + (g2RootOfUnity k ^ (2 * (μ.1 + 1)) + g2RootOfUnity k ^ (-(2 * (μ.1 + 1)))) +
        (g2RootOfUnity k ^ (2 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
          g2RootOfUnity k ^ (-(2 * (μ.1 + 1) + 6 * (μ.2 + 1)))) +
        (g2RootOfUnity k ^ (4 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
          g2RootOfUnity k ^ (-(4 * (μ.1 + 1) + 6 * (μ.2 + 1)))) +
        (g2RootOfUnity k ^ (6 * (μ.2 + 1)) + g2RootOfUnity k ^ (-(6 * (μ.2 + 1)))) +
        (g2RootOfUnity k ^ (6 * (μ.1 + 1) + 6 * (μ.2 + 1)) +
          g2RootOfUnity k ^ (-(6 * (μ.1 + 1) + 6 * (μ.2 + 1)))) +
        (g2RootOfUnity k ^ (6 * (μ.1 + 1) + 12 * (μ.2 + 1)) +
          g2RootOfUnity k ^ (-(6 * (μ.1 + 1) + 12 * (μ.2 + 1)))) := by ring
    _ = _ := by
      rw [hpair, hpair, hpair, hpair, hpair, hpair, h1', h2', h3', h4', h5', h6', he2]
      push_cast; ring

private theorem two_cos_cubic_rel (α β : ℝ) :
    (2 * Real.cos α) ^ 2 + (2 * Real.cos β) ^ 2 + (2 * Real.cos (-(α + β))) ^ 2 -
      (2 * Real.cos α) * (2 * Real.cos β) * (2 * Real.cos (-(α + β))) = 4 := by
  rw [Real.cos_neg, Real.cos_add]
  have hs1 := Real.sin_sq_add_cos_sq α
  have hs2 := Real.sin_sq_add_cos_sq β
  nlinarith [sq_nonneg (Real.sin α * Real.sin β)]

private theorem ordered_triple_eq_of_symm {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (ha1 : a₂ ≤ a₁) (ha2 : a₃ ≤ a₂) (hb1 : b₂ ≤ b₁) (hb2 : b₃ ≤ b₂)
    (he1 : a₁ + a₂ + a₃ = b₁ + b₂ + b₃)
    (he2 : a₁ * a₂ + a₂ * a₃ + a₃ * a₁ = b₁ * b₂ + b₂ * b₃ + b₃ * b₁)
    (he3 : a₁ * a₂ * a₃ = b₁ * b₂ * b₃) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  have hpoly (t : ℝ) : (t - a₁) * (t - a₂) * (t - a₃) = (t - b₁) * (t - b₂) * (t - b₃) := by
    linear_combination -t ^ 2 * he1 + t * he2 - he3
  have hmem (x : ℝ) (hx : (x - b₁) * (x - b₂) * (x - b₃) = 0) :
      x = b₁ ∨ x = b₂ ∨ x = b₃ := by
    rcases mul_eq_zero.mp hx with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  have ha1_mem : a₁ = b₁ ∨ a₁ = b₂ ∨ a₁ = b₃ := hmem a₁ (by rw [← hpoly a₁]; ring)
  have hb1_mem : b₁ = a₁ ∨ b₁ = a₂ ∨ b₁ = a₃ := by
    have h0 : (b₁ - a₁) * (b₁ - a₂) * (b₁ - a₃) = 0 := by rw [hpoly b₁]; ring
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  have h1eq : a₁ = b₁ := by
    have hle1 : a₁ ≤ b₁ := by rcases ha1_mem with rfl | rfl | rfl <;> linarith
    have hle2 : b₁ ≤ a₁ := by rcases hb1_mem with rfl | rfl | rfl <;> linarith
    linarith
  subst h1eq
  have hs : a₂ + a₃ = b₂ + b₃ := by linarith
  have hp : a₂ * a₃ = b₂ * b₃ := by nlinarith
  have hsq : (a₂ - a₃) ^ 2 = (b₂ - b₃) ^ 2 := by
    calc (a₂ - a₃) ^ 2 = (a₂ + a₃) ^ 2 - 4 * (a₂ * a₃) := by ring
      _ = (b₂ + b₃) ^ 2 - 4 * (b₂ * b₃) := by rw [hs, hp]
      _ = (b₂ - b₃) ^ 2 := by ring
  have hd : a₂ - a₃ = b₂ - b₃ := by
    have hmul : (a₂ - a₃ - (b₂ - b₃)) * (a₂ - a₃ + (b₂ - b₃)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h <;> linarith
  exact ⟨rfl, by linarith, by linarith⟩

/-- **Character separation on the closed alcove $\overline{A_0}$ at $v_0 = e^{\pi i / (3 (k+4))}$**:
the pair $(c_1(\mu; v_0), c_2(\mu; v_0))$ uniquely determines $\mu \in \overline{A_0}$. -/
theorem g2Char_pair_inj_on_closedAlcove (k : ℕ) {μ ν : ℕ × ℕ}
    (hμ : μ.1 + 2 * μ.2 ≤ k + 1) (hν : ν.1 + 2 * ν.2 ≤ k + 1)
    (hc1 : g2Char1 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) =
      g2Char1 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ)))
    (hc2 : g2Char2 (g2RootOfUnity k) ((μ.1 : ℤ), (μ.2 : ℤ)) =
      g2Char2 (g2RootOfUnity k) ((ν.1 : ℤ), (ν.2 : ℤ))) :
    μ = ν := by
  set m : ℝ := (k : ℝ) + 4
  have hm : 0 < m := by positivity
  let φ₁ (p : ℕ × ℕ) : ℝ := Real.pi * (2 * ((p.1 : ℝ) + 1)) / (3 * m)
  let φ₂ (p : ℕ × ℕ) : ℝ := Real.pi * (2 * ((p.1 : ℝ) + 1) + 6 * ((p.2 : ℝ) + 1)) / (3 * m)
  let φ₃ (p : ℕ × ℕ) : ℝ := -(φ₁ p + φ₂ p)
  let ψ₃ (p : ℕ × ℕ) : ℝ :=
    min (Real.pi * (4 * ((p.1 : ℝ) + 1) + 6 * ((p.2 : ℝ) + 1)) / (3 * m))
      (2 * Real.pi - Real.pi * (4 * ((p.1 : ℝ) + 1) + 6 * ((p.2 : ℝ) + 1)) / (3 * m))
  have hcosψ (p : ℕ × ℕ) : Real.cos (φ₃ p) = Real.cos (ψ₃ p) := by
    set t := Real.pi * (4 * ((p.1 : ℝ) + 1) + 6 * ((p.2 : ℝ) + 1)) / (3 * m)
    have ht : φ₃ p = -t := by simp only [φ₃, φ₁, φ₂, t]; ring
    rw [ht, Real.cos_neg]
    simp only [ψ₃]
    rcases le_total t (2 * Real.pi - t) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, Real.cos_two_pi_sub]
  have hord (p : ℕ × ℕ) (hp : p.1 + 2 * p.2 ≤ k + 1) :
      0 ≤ φ₁ p ∧ φ₁ p ≤ φ₂ p ∧ φ₂ p ≤ ψ₃ p ∧ ψ₃ p ≤ Real.pi := by
    have hpR : (p.1 : ℝ) + 2 * (p.2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hp
    have h1 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨by simp only [φ₁]; positivity, ?_, ?_, ?_⟩
    · simp only [φ₁, φ₂]
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    · simp only [φ₂, ψ₃, le_min_iff]
      constructor
      · exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      · rw [le_sub_iff_add_le, ← add_div]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * m)]
        have : (p.1 : ℝ) + 1 + 2 * ((p.2 : ℝ) + 1) ≤ m := by simp only [m]; linarith
        nlinarith
    · simp only [ψ₃, min_le_iff]
      rcases le_total (Real.pi * (4 * ((p.1 : ℝ) + 1) + 6 * ((p.2 : ℝ) + 1)) / (3 * m))
          Real.pi with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
  have hmono (p : ℕ × ℕ) (hp : p.1 + 2 * p.2 ≤ k + 1) :
      2 * Real.cos (φ₂ p) ≤ 2 * Real.cos (φ₁ p) ∧
        2 * Real.cos (φ₃ p) ≤ 2 * Real.cos (φ₂ p) := by
    obtain ⟨h0, h12, h23, h3pi⟩ := hord p hp
    rw [hcosψ p]
    refine ⟨mul_le_mul_of_nonneg_left
        (Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ h12)
        (by norm_num),
      mul_le_mul_of_nonneg_left
        (Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h3pi⟩ h23)
        (by norm_num)⟩
  rw [g2Char1_at_root, g2Char1_at_root] at hc1
  rw [g2Char2_at_root, g2Char2_at_root] at hc2
  have hc1R := Complex.ofReal_injective hc1
  have hc2R := Complex.ofReal_injective hc2
  have he1 : 2 * Real.cos (φ₁ μ) + 2 * Real.cos (φ₂ μ) + 2 * Real.cos (φ₃ μ) =
      2 * Real.cos (φ₁ ν) + 2 * Real.cos (φ₂ ν) + 2 * Real.cos (φ₃ ν) := by
    dsimp only [φ₁, φ₂, φ₃, m] at hc1R ⊢
    simp only [Int.cast_natCast] at hc1R
    linarith
  have he2 :
      (2 * Real.cos (φ₁ μ)) * (2 * Real.cos (φ₂ μ)) +
        (2 * Real.cos (φ₂ μ)) * (2 * Real.cos (φ₃ μ)) +
        (2 * Real.cos (φ₃ μ)) * (2 * Real.cos (φ₁ μ)) =
      (2 * Real.cos (φ₁ ν)) * (2 * Real.cos (φ₂ ν)) +
        (2 * Real.cos (φ₂ ν)) * (2 * Real.cos (φ₃ ν)) +
        (2 * Real.cos (φ₃ ν)) * (2 * Real.cos (φ₁ ν)) := by
    dsimp only [φ₁, φ₂, φ₃, m] at hc2R ⊢
    simp only [Int.cast_natCast] at hc2R
    linarith
  have he3 :
      (2 * Real.cos (φ₁ μ)) * (2 * Real.cos (φ₂ μ)) * (2 * Real.cos (φ₃ μ)) =
        (2 * Real.cos (φ₁ ν)) * (2 * Real.cos (φ₂ ν)) * (2 * Real.cos (φ₃ ν)) := by
    have hμ3 := two_cos_cubic_rel (φ₁ μ) (φ₂ μ)
    have hν3 := two_cos_cubic_rel (φ₁ ν) (φ₂ ν)
    have hsq :
        (2 * Real.cos (φ₁ μ)) ^ 2 + (2 * Real.cos (φ₂ μ)) ^ 2 + (2 * Real.cos (φ₃ μ)) ^ 2 =
          (2 * Real.cos (φ₁ ν)) ^ 2 + (2 * Real.cos (φ₂ ν)) ^ 2 + (2 * Real.cos (φ₃ ν)) ^ 2 := by
      have hsq_id (a b c : ℝ) :
          a ^ 2 + b ^ 2 + c ^ 2 = (a + b + c) ^ 2 - 2 * (a * b + b * c + c * a) := by
        ring
      rw [hsq_id, hsq_id, he1, he2]
    change (2 * Real.cos (φ₁ μ)) ^ 2 + (2 * Real.cos (φ₂ μ)) ^ 2 + (2 * Real.cos (φ₃ μ)) ^ 2 -
      (2 * Real.cos (φ₁ μ)) * (2 * Real.cos (φ₂ μ)) * (2 * Real.cos (φ₃ μ)) = 4 at hμ3
    change (2 * Real.cos (φ₁ ν)) ^ 2 + (2 * Real.cos (φ₂ ν)) ^ 2 + (2 * Real.cos (φ₃ ν)) ^ 2 -
      (2 * Real.cos (φ₁ ν)) * (2 * Real.cos (φ₂ ν)) * (2 * Real.cos (φ₃ ν)) = 4 at hν3
    linarith
  obtain ⟨hμ1, hμ2⟩ := hmono μ hμ
  obtain ⟨hν1, hν2⟩ := hmono ν hν
  obtain ⟨ha1, ha2, _⟩ := ordered_triple_eq_of_symm hμ1 hμ2 hν1 hν2 he1 he2 he3
  have hcos1 : Real.cos (φ₁ μ) = Real.cos (φ₁ ν) := by linarith
  have hcos2 : Real.cos (φ₂ μ) = Real.cos (φ₂ ν) := by linarith
  obtain ⟨hμ0, hμ12, hμ23, hμ3pi⟩ := hord μ hμ
  obtain ⟨hν0, hν12, hν23, hν3pi⟩ := hord ν hν
  have hφ1 : φ₁ μ = φ₁ ν :=
    Real.injOn_cos ⟨hμ0, by linarith⟩ ⟨hν0, by linarith⟩ hcos1
  have hφ2 : φ₂ μ = φ₂ ν :=
    Real.injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hcos2
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h3m_ne : 3 * m ≠ 0 := by positivity
  have h1R : (μ.1 : ℝ) = (ν.1 : ℝ) := by
    have hmul := congrArg (· * (3 * m)) hφ1
    simp only [φ₁] at hmul
    rw [div_mul_cancel₀ _ h3m_ne, div_mul_cancel₀ _ h3m_ne] at hmul
    have := mul_left_cancel₀ hpi_ne hmul
    linarith
  have h2R : (μ.2 : ℝ) = (ν.2 : ℝ) := by
    have hmul := congrArg (· * (3 * m)) hφ2
    simp only [φ₂] at hmul
    rw [div_mul_cancel₀ _ h3m_ne, div_mul_cancel₀ _ h3m_ne] at hmul
    have := mul_left_cancel₀ hpi_ne hmul
    linarith
  exact Prod.ext (Nat.cast_injective h1R) (Nat.cast_injective h2R)

end CategoryTheory
