/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Kustaanheimo–Stiefel Map, Laplacian Intertwining, and Coarea Identity

This module develops the 4D Kustaanheimo–Stiefel (Hopf) quadratic regularizing map
$\mathrm{KS} \colon \mathbb{R}^4 \to \mathbb{R}^3$, its $S^1$ fiber symmetry, exact Laplacian
intertwining, and exact Lebesgue/Bochner coarea identity supporting the
Fournais–Hoffmann-Ostenhof–Hoffmann-Ostenhof–Sørensen pair-coalescence theorem
(see `AnalyticDescent.lean` for $S^1$-invariant real-analytic descent).

## Main declarations

* `ksMap`, `norm_ksMap`, `ksMap_surjective`, `contDiff_ksMap`, `analyticOnNhd_ksMap`:
  the 4D Kustaanheimo–Stiefel map $\mathbb{R}^4 \to \mathbb{R}^3$, norm identity
  $\|\mathrm{KS}(z)\| = \|z\|^2$, surjectivity, and global real-analyticity.
* `ksRot`, `ksMap_ksRot`, `ksMap_eq_iff_exists_ksRot`: the isometric $S^1$ fiber rotation action.
* `laplacian_ksMap`, `laplacian_comp_ksMap`: harmonicity of $\mathrm{KS}$ and exact Laplacian
  intertwining $\Delta_z (f \circ \mathrm{KS})(z) = 4 \|z\|^2 (\Delta_r f)(\mathrm{KS}(z))$.
* `lintegral_comp_ksMap`, `integral_comp_ksMap`: exact coarea change-of-variables identity
  $\int_{\mathbb{R}^4} f(\mathrm{KS}(z))\,dz = \frac{\pi}{4} \int_{\mathbb{R}^3} f(r)/\|r\|\,dr$.
-/

public section
noncomputable section
namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### The 4D Kustaanheimo–Stiefel Map and $S^1$ Fiber Action -/

/-- The 4D Kustaanheimo–Stiefel (Hopf) quadratic map $\mathbb{R}^4 \to \mathbb{R}^3$:
in complex coordinates $w_1 = z_0 + i z_1$, $w_2 = z_2 + i z_3$, it sends
$(w_1, w_2) \mapsto (2\mathrm{Re}(w_1 \overline{w_2}), 2\mathrm{Im}(w_1 \overline{w_2}),
|w_1|^2 - |w_2|^2)$. -/
def ksMap (z : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * (z 0 * z 2 + z 1 * z 3), 2 * (z 1 * z 2 - z 0 * z 3),
    z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2]

theorem ksMap_def (z : EuclideanSpace ℝ (Fin 4)) :
    ksMap z = WithLp.toLp 2 ![2 * (z 0 * z 2 + z 1 * z 3), 2 * (z 1 * z 2 - z 0 * z 3),
      z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2] := by
  rw [ksMap]

@[simp] theorem ksMap_apply_zero (z : EuclideanSpace ℝ (Fin 4)) :
    ksMap z 0 = 2 * (z 0 * z 2 + z 1 * z 3) := by rw [ksMap]; rfl

@[simp] theorem ksMap_apply_one (z : EuclideanSpace ℝ (Fin 4)) :
    ksMap z 1 = 2 * (z 1 * z 2 - z 0 * z 3) := by rw [ksMap]; rfl

@[simp] theorem ksMap_apply_two (z : EuclideanSpace ℝ (Fin 4)) :
    ksMap z 2 = z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2 := by rw [ksMap]; rfl

@[simp] theorem ksMap_zero : ksMap 0 = 0 := by ext i; fin_cases i <;> simp [ksMap_def]

private lemma norm_sq_euc4 (z : EuclideanSpace ℝ (Fin 4)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_euc3 (r : EuclideanSpace ℝ (Fin 3)) :
    ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]

/-- Exact Euclidean norm identity: $\|\mathrm{KS}(z)\| = \|z\|^2$ for all $z \in \mathbb{R}^4$. -/
@[simp] theorem norm_ksMap (z : EuclideanSpace ℝ (Fin 4)) : ‖ksMap z‖ = ‖z‖ ^ 2 := by
  have hsq : ‖ksMap z‖ ^ 2 = (‖z‖ ^ 2) ^ 2 := by
    rw [norm_sq_euc3, norm_sq_euc4]
    simp only [ksMap_apply_zero, ksMap_apply_one, ksMap_apply_two]; ring
  nlinarith [norm_nonneg (ksMap z), sq_nonneg ‖z‖]

@[simp] theorem ksMap_eq_zero_iff (z : EuclideanSpace ℝ (Fin 4)) : ksMap z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, norm_ksMap, sq_eq_zero_iff, norm_eq_zero]

private lemma ksMap_section_pos {r : EuclideanSpace ℝ (Fin 3)} (hpos : 0 < ‖r‖ + r 2) :
    let a := Real.sqrt ((‖r‖ + r 2) / 2)
    ksMap (WithLp.toLp 2 ![a, 0, r 0 / (2 * a), -r 1 / (2 * a)]) = r := by
  dsimp only
  let a := Real.sqrt ((‖r‖ + r 2) / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (half_pos hpos)
  have ha2 : a ^ 2 = (‖r‖ + r 2) / 2 := Real.sq_sqrt (by positivity)
  have ha4 : 4 * a ^ 4 = (‖r‖ + r 2) ^ 2 := by nlinarith [ha2]
  have hr2 : r 0 ^ 2 + r 1 ^ 2 = ‖r‖ ^ 2 - r 2 ^ 2 := by linarith [norm_sq_euc3 r]
  ext i; fin_cases i
  · change 2 * (a * (r 0 / (2 * a)) + 0 * (-r 1 / (2 * a))) = r 0; field_simp [ha.ne']; ring
  · change 2 * (0 * (r 0 / (2 * a)) - a * (-r 1 / (2 * a))) = r 1; field_simp [ha.ne']; ring
  · change a ^ 2 + 0 ^ 2 - (r 0 / (2 * a)) ^ 2 - (-r 1 / (2 * a)) ^ 2 = r 2
    field_simp [ha.ne']; nlinarith [ha2, ha4, hr2]

/-- The Kustaanheimo–Stiefel map `ksMap` is surjective onto $\mathbb{R}^3$. -/
theorem ksMap_surjective : Function.Surjective ksMap := by
  intro r
  by_cases hpos : 0 < ‖r‖ + r 2
  · exact ⟨_, ksMap_section_pos hpos⟩
  · by_cases hr : r = 0
    · exact ⟨0, by simp [hr]⟩
    · have hneg : 0 < ‖r‖ - r 2 := by linarith [norm_pos_iff.mpr hr, not_lt.mp hpos]
      let b := Real.sqrt ((‖r‖ - r 2) / 2)
      have hb : 0 < b := Real.sqrt_pos.mpr (half_pos hneg)
      have hb2 : b ^ 2 = (‖r‖ - r 2) / 2 := Real.sq_sqrt (by positivity)
      have hb4 : 4 * b ^ 4 = (‖r‖ - r 2) ^ 2 := by nlinarith [hb2]
      have hr2 : r 0 ^ 2 + r 1 ^ 2 = ‖r‖ ^ 2 - r 2 ^ 2 := by linarith [norm_sq_euc3 r]
      refine ⟨WithLp.toLp 2 ![r 0 / (2 * b), r 1 / (2 * b), b, 0], ?_⟩
      ext i; fin_cases i
      · change 2 * (r 0 / (2 * b) * b + r 1 / (2 * b) * 0) = r 0; field_simp [hb.ne']; ring
      · change 2 * (r 1 / (2 * b) * b - r 0 / (2 * b) * 0) = r 1; field_simp [hb.ne']; ring
      · change (r 0 / (2 * b)) ^ 2 + (r 1 / (2 * b)) ^ 2 - b ^ 2 - 0 ^ 2 = r 2
        field_simp [hb.ne']; nlinarith [hb2, hb4, hr2]

/-- The $S^1$ fiber rotation on $\mathbb{R}^4 \cong \mathbb{C}^2$ acting by
$(w_1, w_2) \mapsto (e^{i\theta} w_1, e^{i\theta} w_2)$. -/
def ksRot (θ : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun z := WithLp.toLp 2 ![Real.cos θ * z 0 - Real.sin θ * z 1,
    Real.sin θ * z 0 + Real.cos θ * z 1,
    Real.cos θ * z 2 - Real.sin θ * z 3,
    Real.sin θ * z 2 + Real.cos θ * z 3]
  invFun z := WithLp.toLp 2 ![Real.cos θ * z 0 + Real.sin θ * z 1,
    -Real.sin θ * z 0 + Real.cos θ * z 1,
    Real.cos θ * z 2 + Real.sin θ * z 3,
    -Real.sin θ * z 2 + Real.cos θ * z 3]
  map_add' x y := by
    ext i; fin_cases i
    · change Real.cos θ * (x 0 + y 0) - Real.sin θ * (x 1 + y 1) =
        (Real.cos θ * x 0 - Real.sin θ * x 1) + (Real.cos θ * y 0 - Real.sin θ * y 1); ring
    · change Real.sin θ * (x 0 + y 0) + Real.cos θ * (x 1 + y 1) =
        (Real.sin θ * x 0 + Real.cos θ * x 1) + (Real.sin θ * y 0 + Real.cos θ * y 1); ring
    · change Real.cos θ * (x 2 + y 2) - Real.sin θ * (x 3 + y 3) =
        (Real.cos θ * x 2 - Real.sin θ * x 3) + (Real.cos θ * y 2 - Real.sin θ * y 3); ring
    · change Real.sin θ * (x 2 + y 2) + Real.cos θ * (x 3 + y 3) =
        (Real.sin θ * x 2 + Real.cos θ * x 3) + (Real.sin θ * y 2 + Real.cos θ * y 3); ring
  map_smul' c x := by
    ext i; fin_cases i
    · change Real.cos θ * (c * x 0) - Real.sin θ * (c * x 1) =
        c * (Real.cos θ * x 0 - Real.sin θ * x 1); ring
    · change Real.sin θ * (c * x 0) + Real.cos θ * (c * x 1) =
        c * (Real.sin θ * x 0 + Real.cos θ * x 1); ring
    · change Real.cos θ * (c * x 2) - Real.sin θ * (c * x 3) =
        c * (Real.cos θ * x 2 - Real.sin θ * x 3); ring
    · change Real.sin θ * (c * x 2) + Real.cos θ * (c * x 3) =
        c * (Real.sin θ * x 2 + Real.cos θ * x 3); ring
  left_inv z := by
    have hsc := Real.sin_sq_add_cos_sq θ
    ext i; fin_cases i
    · change Real.cos θ * (Real.cos θ * z 0 - Real.sin θ * z 1) +
        Real.sin θ * (Real.sin θ * z 0 + Real.cos θ * z 1) = z 0; linear_combination z 0 * hsc
    · change -Real.sin θ * (Real.cos θ * z 0 - Real.sin θ * z 1) +
        Real.cos θ * (Real.sin θ * z 0 + Real.cos θ * z 1) = z 1; linear_combination z 1 * hsc
    · change Real.cos θ * (Real.cos θ * z 2 - Real.sin θ * z 3) +
        Real.sin θ * (Real.sin θ * z 2 + Real.cos θ * z 3) = z 2; linear_combination z 2 * hsc
    · change -Real.sin θ * (Real.cos θ * z 2 - Real.sin θ * z 3) +
        Real.cos θ * (Real.sin θ * z 2 + Real.cos θ * z 3) = z 3; linear_combination z 3 * hsc
  right_inv z := by
    have hsc := Real.sin_sq_add_cos_sq θ
    ext i; fin_cases i
    · change Real.cos θ * (Real.cos θ * z 0 + Real.sin θ * z 1) -
        Real.sin θ * (-Real.sin θ * z 0 + Real.cos θ * z 1) = z 0; linear_combination z 0 * hsc
    · change Real.sin θ * (Real.cos θ * z 0 + Real.sin θ * z 1) +
        Real.cos θ * (-Real.sin θ * z 0 + Real.cos θ * z 1) = z 1; linear_combination z 1 * hsc
    · change Real.cos θ * (Real.cos θ * z 2 + Real.sin θ * z 3) -
        Real.sin θ * (-Real.sin θ * z 2 + Real.cos θ * z 3) = z 2; linear_combination z 2 * hsc
    · change Real.sin θ * (Real.cos θ * z 2 + Real.sin θ * z 3) +
        Real.cos θ * (-Real.sin θ * z 2 + Real.cos θ * z 3) = z 3; linear_combination z 3 * hsc
  norm_map' z := by
    let w : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![Real.cos θ * z 0 - Real.sin θ * z 1,
      Real.sin θ * z 0 + Real.cos θ * z 1, Real.cos θ * z 2 - Real.sin θ * z 3,
      Real.sin θ * z 2 + Real.cos θ * z 3]
    have hsq : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [norm_sq_euc4, norm_sq_euc4]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) * Real.sin_sq_add_cos_sq θ
    change ‖w‖ = ‖z‖; nlinarith [norm_nonneg w, norm_nonneg z]

@[simp] theorem ksRot_apply_zero (θ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ksRot θ z 0 = Real.cos θ * z 0 - Real.sin θ * z 1 := by rw [ksRot]; rfl

@[simp] theorem ksRot_apply_one (θ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ksRot θ z 1 = Real.sin θ * z 0 + Real.cos θ * z 1 := by rw [ksRot]; rfl

@[simp] theorem ksRot_apply_two (θ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ksRot θ z 2 = Real.cos θ * z 2 - Real.sin θ * z 3 := by rw [ksRot]; rfl

@[simp] theorem ksRot_apply_three (θ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ksRot θ z 3 = Real.sin θ * z 2 + Real.cos θ * z 3 := by rw [ksRot]; rfl

theorem norm_ksRot (θ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) : ‖ksRot θ z‖ = ‖z‖ :=
  (ksRot θ).norm_map z

theorem continuous_ksRot_left (z : EuclideanSpace ℝ (Fin 4)) :
    Continuous fun θ : ℝ ↦ ksRot θ z := by
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun θ ↦ Real.cos θ * z 0 - Real.sin θ * z 1; fun_prop
  · change Continuous fun θ ↦ Real.sin θ * z 0 + Real.cos θ * z 1; fun_prop
  · change Continuous fun θ ↦ Real.cos θ * z 2 - Real.sin θ * z 3; fun_prop
  · change Continuous fun θ ↦ Real.sin θ * z 2 + Real.cos θ * z 3; fun_prop

@[simp] theorem ksRot_zero (z : EuclideanSpace ℝ (Fin 4)) : ksRot 0 z = z := by
  ext i; fin_cases i <;> simp [ksRot]

theorem ksRot_add (θ₁ θ₂ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ksRot (θ₁ + θ₂) z = ksRot θ₁ (ksRot θ₂ z) := by
  ext i; fin_cases i <;> simp [ksRot, Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem ksRot_symm_eq (θ : ℝ) : (ksRot θ).symm = ksRot (-θ) :=
  LinearIsometryEquiv.ext fun z ↦ by
    rw [LinearIsometryEquiv.symm_apply_eq, ← ksRot_add, add_neg_cancel, ksRot_zero]

/-- The Kustaanheimo–Stiefel map is invariant under the $S^1$ fiber rotation `ksRot`. -/
@[simp] theorem ksMap_ksRot (θ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ksMap (ksRot θ z) = ksMap z := by
  have hsc := Real.sin_sq_add_cos_sq θ
  ext i; fin_cases i
  · change ksMap (ksRot θ z) 0 = ksMap z 0
    simp only [ksMap_apply_zero, ksRot_apply_zero, ksRot_apply_one, ksRot_apply_two,
      ksRot_apply_three]; linear_combination 2 * (z 0 * z 2 + z 1 * z 3) * hsc
  · change ksMap (ksRot θ z) 1 = ksMap z 1
    simp only [ksMap_apply_one, ksRot_apply_zero, ksRot_apply_one, ksRot_apply_two,
      ksRot_apply_three]; linear_combination 2 * (z 1 * z 2 - z 0 * z 3) * hsc
  · change ksMap (ksRot θ z) 2 = ksMap z 2
    simp only [ksMap_apply_two, ksRot_apply_zero, ksRot_apply_one, ksRot_apply_two,
      ksRot_apply_three]; linear_combination (z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2) * hsc

private lemma exists_rot2d_of_sq_eq {a b u v : ℝ} (hne : a ^ 2 + b ^ 2 ≠ 0)
    (heq : a ^ 2 + b ^ 2 = u ^ 2 + v ^ 2) :
    ∃ θ : ℝ, Real.cos θ * a - Real.sin θ * b = u ∧ Real.sin θ * a + Real.cos θ * b = v ∧
      Real.cos θ = (a * u + b * v) / (a ^ 2 + b ^ 2) ∧
      Real.sin θ = (a * v - b * u) / (a ^ 2 + b ^ 2) := by
  let c := (a * u + b * v) / (a ^ 2 + b ^ 2); let s := (a * v - b * u) / (a ^ 2 + b ^ 2)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]; field_simp [hne]; linear_combination (a ^ 2 + b ^ 2) * heq.symm
  let w : ℂ := ⟨c, s⟩
  have hw : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, show c * c + s * s = 1 by linarith [sq c, sq s, hcs],
      Real.sqrt_one]
  have hwne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; norm_num at hw
  have hcos : Real.cos (Complex.arg w) = c := by simpa [hw, w] using Complex.cos_arg hwne
  have hsin : Real.sin (Complex.arg w) = s := by simpa [hw, w] using Complex.sin_arg w
  exact ⟨Complex.arg w, by rw [hcos, hsin]; dsimp only [c, s]; field_simp [hne]; ring,
    by rw [hcos, hsin]; dsimp only [c, s]; field_simp [hne]; ring, hcos, hsin⟩

private lemma rot2d_second_pair {z0 z1 z2 z3 w0 w1 w2 w3 c s : ℝ}
    (hne : z0 ^ 2 + z1 ^ 2 ≠ 0) (hsq : z0 ^ 2 + z1 ^ 2 = w0 ^ 2 + w1 ^ 2)
    (h0 : z0 * z2 + z1 * z3 = w0 * w2 + w1 * w3)
    (h1 : z1 * z2 - z0 * z3 = w1 * w2 - w0 * w3)
    (hc : c = (z0 * w0 + z1 * w1) / (z0 ^ 2 + z1 ^ 2))
    (hs : s = (z0 * w1 - z1 * w0) / (z0 ^ 2 + z1 ^ 2)) :
    c * z2 - s * z3 = w2 ∧ s * z2 + c * z3 = w3 := by
  rw [hc, hs]
  exact ⟨by field_simp [hne]; linear_combination w0 * h0 + w1 * h1 - w2 * hsq,
    by field_simp [hne]; linear_combination w1 * h0 - w0 * h1 - w3 * hsq⟩

/-- Two points in $\mathbb{R}^4$ have the same Kustaanheimo–Stiefel image if and only if they lie
in the same $S^1$ fiber orbit under `ksRot`. -/
theorem ksMap_eq_iff_exists_ksRot (z w : EuclideanSpace ℝ (Fin 4)) :
    ksMap z = ksMap w ↔ ∃ θ : ℝ, ksRot θ z = w := by
  refine ⟨fun h ↦ ?_, fun ⟨θ, hθ⟩ ↦ hθ ▸ (ksMap_ksRot θ z).symm⟩
  have hnorm : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by rw [← norm_ksMap, h, norm_ksMap]
  have h0 : z 0 * z 2 + z 1 * z 3 = w 0 * w 2 + w 1 * w 3 := by
    have := congrArg (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 0) h
    simp only [ksMap_apply_zero] at this; linarith
  have h1 : z 1 * z 2 - z 0 * z 3 = w 1 * w 2 - w 0 * w 3 := by
    have := congrArg (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 1) h
    simp only [ksMap_apply_one] at this; linarith
  have h2 : z 0 ^ 2 + z 1 ^ 2 - z 2 ^ 2 - z 3 ^ 2 = w 0 ^ 2 + w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2 := by
    simpa [ksMap_apply_two] using congrArg (fun r : EuclideanSpace ℝ (Fin 3) ↦ r 2) h
  rw [norm_sq_euc4, norm_sq_euc4] at hnorm
  have hsq1 : z 0 ^ 2 + z 1 ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by linarith
  have hsq2 : z 2 ^ 2 + z 3 ^ 2 = w 2 ^ 2 + w 3 ^ 2 := by linarith
  by_cases h10 : z 0 ^ 2 + z 1 ^ 2 = 0
  · have hz0 : z 0 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hz1 : z 1 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), hsq1]
    have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), hsq1]
    by_cases h20 : z 2 ^ 2 + z 3 ^ 2 = 0
    · have hz2 : z 2 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      have hz3 : z 3 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 2), sq_nonneg (w 3), hsq2]
      have hw3 : w 3 = 0 := by nlinarith [sq_nonneg (w 2), sq_nonneg (w 3), hsq2]
      refine ⟨0, ?_⟩; rw [ksRot_zero]; ext i; fin_cases i
      · exact hz0.trans hw0.symm
      · exact hz1.trans hw1.symm
      · exact hz2.trans hw2.symm
      · exact hz3.trans hw3.symm
    · obtain ⟨θ, hr2, hr3, _, _⟩ := exists_rot2d_of_sq_eq h20 hsq2
      refine ⟨θ, ?_⟩; ext i; fin_cases i
      · change ksRot θ z 0 = w 0; rw [ksRot_apply_zero, hz0, hz1, hw0]; ring
      · change ksRot θ z 1 = w 1; rw [ksRot_apply_one, hz0, hz1, hw1]; ring
      · change ksRot θ z 2 = w 2; rw [ksRot_apply_two]; exact hr2
      · change ksRot θ z 3 = w 3; rw [ksRot_apply_three]; exact hr3
  · obtain ⟨θ, hr0, hr1, hcos, hsin⟩ := exists_rot2d_of_sq_eq h10 hsq1
    obtain ⟨hr2, hr3⟩ := rot2d_second_pair h10 hsq1 h0 h1 hcos hsin
    refine ⟨θ, ?_⟩; ext i; fin_cases i
    · change ksRot θ z 0 = w 0; rw [ksRot_apply_zero]; exact hr0
    · change ksRot θ z 1 = w 1; rw [ksRot_apply_one]; exact hr1
    · change ksRot θ z 2 = w 2; rw [ksRot_apply_two]; exact hr2
    · change ksRot θ z 3 = w 3; rw [ksRot_apply_three]; exact hr3

/-- The Kustaanheimo–Stiefel map `ksMap` is globally real-analytic on $\mathbb{R}^4$. -/
theorem analyticOnNhd_ksMap : AnalyticOnNhd ℝ ksMap Set.univ := fun z _ ↦ by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  have hp : ∀ j : Fin 4, AnalyticAt ℝ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j) z :=
    fun j ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j).analyticAt z
  have hcomp : AnalyticAt ℝ (e ∘ ksMap) z := by
    rw [analyticAt_pi_iff]; intro i; fin_cases i
    · exact analyticAt_const.mul (((hp 0).mul (hp 2)).add ((hp 1).mul (hp 3)))
    · exact analyticAt_const.mul (((hp 1).mul (hp 2)).sub ((hp 0).mul (hp 3)))
    · exact ((((hp 0).pow 2).add ((hp 1).pow 2)).sub ((hp 2).pow 2)).sub ((hp 3).pow 2)
  rw [show ksMap = fun x ↦ e.symm ((e ∘ ksMap) x) from funext fun x ↦ by simp]
  exact AnalyticAt.comp (e.symm.analyticAt _) hcomp

/-- The Kustaanheimo–Stiefel map `ksMap` is smooth ($C^\infty$) on $\mathbb{R}^4$. -/
theorem contDiff_ksMap : ContDiff ℝ ⊤ ksMap :=
  contDiff_iff_contDiffAt.mpr fun z ↦ (analyticOnNhd_ksMap z (mem_univ z)).contDiffAt

/-! ### Exact Jacobian and Laplacian Intertwining -/

/-- Explicit Fréchet derivative of `ksMap` at $z \in \mathbb{R}^4$. -/
def ksFDeriv (z : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ WithLp.toLp 2
        ![2 * (h 0 * z 2 + z 0 * h 2 + h 1 * z 3 + z 1 * h 3),
          2 * (h 1 * z 2 + z 1 * h 2 - h 0 * z 3 - z 0 * h 3),
          2 * (z 0 * h 0 + z 1 * h 1 - z 2 * h 2 - z 3 * h 3)]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

theorem hasFDerivAt_ksMap (z : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt ksMap (ksFDeriv z) z := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j
  let g : Fin 3 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun i ↦ (ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp (ksFDeriv z))
  have hpi : HasFDerivAt (fun x i ↦ e (ksMap x) i) (ContinuousLinearMap.pi g) z := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact (((((p 0).hasFDerivAt (x := z)).mul ((p 2).hasFDerivAt (x := z))).add
          (((p 1).hasFDerivAt (x := z)).mul ((p 3).hasFDerivAt (x := z)))).const_mul 2).congr_fderiv
        (by ext h; simp [g, e, p, ksFDeriv]; ring)
    · exact (((((p 1).hasFDerivAt (x := z)).mul ((p 2).hasFDerivAt (x := z))).sub
          (((p 0).hasFDerivAt (x := z)).mul ((p 3).hasFDerivAt (x := z)))).const_mul 2).congr_fderiv
        (by ext h; simp [g, e, p, ksFDeriv]; ring)
    · exact ((((((p 0).hasFDerivAt (x := z)).pow 2).add (((p 1).hasFDerivAt (x := z)).pow 2)).sub
          (((p 2).hasFDerivAt (x := z)).pow 2)).sub
        (((p 3).hasFDerivAt (x := z)).pow 2)).congr_fderiv
        (by ext h; simp [g, e, p, ksFDeriv]; ring)
  have hcomp := e.symm.hasFDerivAt.comp z hpi
  change HasFDerivAt (fun x ↦ e.symm (fun i ↦ e (ksMap x) i)) _ z at hcomp
  rw [show (fun x ↦ e.symm (fun i ↦ e (ksMap x) i)) = ksMap from funext fun _ ↦ by simp] at hcomp
  exact hcomp.congr_fderiv (by ext h i; fin_cases i <;> simp [g, e, ksFDeriv])

private lemma fderiv_fderiv_apply_eq_fderiv_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {z : E}
    (hg : ContDiffAt ℝ 2 g z) (v w : E) :
    fderiv ℝ (fderiv ℝ g) z v w = fderiv ℝ (fun x ↦ fderiv ℝ g x w) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h := ((ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  simpa [Function.comp_def] using congrArg (fun L ↦ L v) h.symm

private def ksFDerivLeft (v : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ksFDeriv x v
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [ksFDeriv] <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [ksFDeriv] <;> ring }

private lemma ksFDerivLeft_self (v : EuclideanSpace ℝ (Fin 4)) :
    ksFDerivLeft v v = (2 : ℝ) • ksMap v := by
  ext i; fin_cases i
  · change ksFDerivLeft v v 0 = ((2 : ℝ) • ksMap v) 0; simp [ksFDerivLeft, ksFDeriv]; ring
  · change ksFDerivLeft v v 1 = ((2 : ℝ) • ksMap v) 1; simp [ksFDerivLeft, ksFDeriv]; ring
  · change ksFDerivLeft v v 2 = ((2 : ℝ) • ksMap v) 2; simp [ksFDerivLeft, ksFDeriv]; ring

/-- Each component of `ksMap` is harmonic on $\mathbb{R}^4$: $\Delta (\mathrm{KS}) = 0$. -/
theorem laplacian_ksMap (z : EuclideanSpace ℝ (Fin 4)) : Δ ksMap z = 0 := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis ksMap b) z]
  have hterm : ∀ j : Fin 4, iteratedFDeriv ℝ 2 ksMap z ![b j, b j] = (2 : ℝ) • ksMap (b j) :=
    fun j ↦ by
      rw [iteratedFDeriv_two_apply]
      change fderiv ℝ (fderiv ℝ ksMap) z (b j) (b j) = _
      rw [fderiv_fderiv_apply_eq_fderiv_apply (contDiff_ksMap.of_le (by simp)).contDiffAt,
        show (fun x ↦ fderiv ℝ ksMap x (b j)) = ksFDerivLeft (b j) from
          funext fun x ↦ by rw [(hasFDerivAt_ksMap x).fderiv]; rfl,
        (ksFDerivLeft (b j)).hasFDerivAt.fderiv, ksFDerivLeft_self]
  simp_rw [hterm, ← Finset.smul_sum]
  suffices ∑ j : Fin 4, ksMap (b j) = 0 by rw [this, smul_zero]
  ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]
  fin_cases i <;> simp [Fin.sum_univ_four, b, EuclideanSpace.basisFun_apply, ksMap_def]

/-- **Exact Kustaanheimo–Stiefel Laplacian intertwining identity**: for every function
$f \colon \mathbb{R}^3 \to F$ that is $C^2$ at $\mathrm{KS}(z)$,
$\Delta_z(f \circ \mathrm{KS})(z) = 4 \|z\|^2 (\Delta_r f)(\mathrm{KS}(z))$. -/
theorem laplacian_comp_ksMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 3) → F} {z : EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiffAt ℝ 2 f (ksMap z)) :
    Δ (f ∘ ksMap) z = (4 * ‖z‖ ^ 2) • Δ f (ksMap z) := by
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let b3 := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcomp : ContDiffAt ℝ 2 (f ∘ ksMap) z := hf.comp z (contDiff_ksMap.of_le (by simp)).contDiffAt
  have hD1 : ∀ᶠ x in 𝓝 z, fderiv ℝ (f ∘ ksMap) x = (fderiv ℝ f (ksMap x)).comp (ksFDeriv x) := by
    filter_upwards [contDiff_ksMap.continuous.continuousAt.eventually (hf.eventually (by simp))]
      with x hx
    exact ((hx.differentiableAt (by simp)).hasFDerivAt.comp x (hasFDerivAt_ksMap x)).fderiv
  have hterm : ∀ j : Fin 4,
      iteratedFDeriv ℝ 2 (f ∘ ksMap) z ![b4 j, b4 j] =
        fderiv ℝ (fderiv ℝ f) (ksMap z) (ksFDeriv z (b4 j)) (ksFDeriv z (b4 j)) +
          fderiv ℝ f (ksMap z) ((2 : ℝ) • ksMap (b4 j)) := fun j ↦ by
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ (f ∘ ksMap)) z (b4 j) (b4 j) = _
    rw [fderiv_fderiv_apply_eq_fderiv_apply hcomp]
    have hev : (fun x ↦ fderiv ℝ (f ∘ ksMap) x (b4 j)) =ᶠ[𝓝 z]
        fun x ↦ fderiv ℝ f (ksMap x) (ksFDerivLeft (b4 j) x) := by
      filter_upwards [hD1] with x hx; simp [hx, ksFDerivLeft]
    rw [hev.fderiv_eq]
    have hdf : HasFDerivAt (fun x ↦ fderiv ℝ f (ksMap x))
        ((fderiv ℝ (fderiv ℝ f) (ksMap z)).comp (ksFDeriv z)) z :=
      (((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp z
        (hasFDerivAt_ksMap z))
    rw [(hdf.clm_apply (ksFDerivLeft (b4 j)).hasFDerivAt).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ksFDerivLeft_self]; rw [add_comm]; rfl
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ ksMap) b4) z,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f b3) (ksMap z)]
  simp_rw [hterm, Finset.sum_add_distrib, ← map_sum, ← Finset.smul_sum]
  have hsum0 : ∑ j : Fin 4, ksMap (b4 j) = 0 := by
    ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]
    fin_cases i <;> simp [Fin.sum_univ_four, b4, EuclideanSpace.basisFun_apply, ksMap_def]
  rw [hsum0, smul_zero, map_zero, add_zero]
  set H : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] F :=
    fderiv ℝ (fderiv ℝ f) (ksMap z)
  have hexpand : ∀ v : EuclideanSpace ℝ (Fin 3),
      H v v = ∑ a : Fin 3, ∑ c : Fin 3, (v a * v c) • H (b3 a) (b3 c) := fun v ↦ by
    have hv : v = ∑ a : Fin 3, v a • b3 a := by
      ext i; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [b3, EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, sum_apply, map_smul, smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm]
  simp_rw [hexpand]; rw [Finset.sum_comm]
  have hswap : (∑ a : Fin 3, ∑ j : Fin 4, ∑ c : Fin 3,
      (ksFDeriv z (b4 j) a * ksFDeriv z (b4 j) c) • H (b3 a) (b3 c)) =
    ∑ a : Fin 3, ∑ c : Fin 3,
      (∑ j : Fin 4, ksFDeriv z (b4 j) a * ksFDeriv z (b4 j) c) • H (b3 a) (b3 c) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ ↦ (Finset.sum_smul ..).symm
  rw [hswap]
  have horth : ∀ a c : Fin 3,
      ∑ j : Fin 4, ksFDeriv z (b4 j) a * ksFDeriv z (b4 j) c =
        if a = c then 4 * ‖z‖ ^ 2 else 0 := fun a c ↦ by
    rw [norm_sq_euc4]
    fin_cases a <;> fin_cases c <;>
      simp [Fin.sum_univ_four, ksFDeriv, b4, EuclideanSpace.basisFun_apply] <;> ring
  simp_rw [horth, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [Ne.symm hca]) (by simp),
    ite_eq_left rfl, iteratedFDeriv_two_apply]; rfl

/-! ### Exact Coarea / Change-of-Variables Integral Identity for `ksMap` -/

private def ksChartDom : Set (EuclideanSpace ℝ (Fin 3)) := {r | 0 < ‖r‖ + r 2}

private lemma isOpen_ksChartDom : IsOpen ksChartDom :=
  isOpen_lt continuous_const (continuous_norm.add (PiLp.continuous_apply 2 _ 2))

private lemma volume_coord_eq_zero {n : ℕ} (i : Fin n) :
    volume {x : EuclideanSpace ℝ (Fin n) | x i = 0} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).toLinearMap
  have hne : S ≠ ⊤ := fun htop ↦ by
    have h1 : EuclideanSpace.single i (1 : ℝ) ∈ S := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at h1; simp at h1
  exact Measure.addHaar_submodule volume S hne

private lemma volume_compl_ksChartDom : volume (ksChartDomᶜ) = 0 := by
  refine measure_mono_null (fun r hr ↦ ?_) (volume_coord_eq_zero (0 : Fin 3))
  simp only [ksChartDom, mem_compl_iff, mem_ofPred_eq, not_lt] at hr
  change r 0 = 0
  have hnorm := norm_sq_euc3 r
  nlinarith [norm_nonneg r, sq_nonneg (r 0), sq_nonneg (r 1)]

private def ksChart (p : EuclideanSpace ℝ (Fin 3) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let a := Real.sqrt ((‖p.1‖ + p.1 2) / 2)
  ksRot p.2 (WithLp.toLp 2 ![a, 0, p.1 0 / (2 * a), -p.1 1 / (2 * a)])

private lemma ksMap_ksChart {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ ksChartDom) (θ : ℝ) :
    ksMap (ksChart (r, θ)) = r := by
  dsimp only [ksChart]; rw [ksMap_ksRot]; exact ksMap_section_pos hr

private lemma injOn_ksChart : InjOn ksChart (ksChartDom ×ˢ Ioo 0 (2 * Real.pi)) := by
  rintro ⟨r₁, θ₁⟩ ⟨hr₁, hθ₁⟩ ⟨r₂, θ₂⟩ ⟨hr₂, hθ₂⟩ heq
  have hr : r₁ = r₂ := by
    have := congrArg ksMap heq; rwa [ksMap_ksChart hr₁, ksMap_ksChart hr₂] at this
  subst hr
  have ha : 0 < Real.sqrt ((‖r₁‖ + r₁ 2) / 2) := Real.sqrt_pos.mpr (half_pos hr₁)
  have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_right_cancel₀ ha.ne' <| by
    simpa [ksChart] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) heq
  have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_right_cancel₀ ha.ne' <| by
    simpa [ksChart] using congrArg (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 1) heq
  have hcexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcexp
  have hreal : θ₁ = θ₂ + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat] at this; linarith
  have hk0 : k = 0 := by
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : k < 1 := by
      exact_mod_cast (by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, hreal] : (k : ℝ) < 1)
    have h2 : -1 < k := by
      exact_mod_cast (by nlinarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2, hreal] : (-1 : ℝ) < k)
    omega
  rw [hk0] at hreal; exact Prod.ext rfl (by simpa using hreal)

private lemma volume_compl_image_ksChart :
    volume ((ksChart '' (ksChartDom ×ˢ Ioo 0 (2 * Real.pi)))ᶜ) = 0 := by
  refine measure_mono_null (fun z hz ↦ ?_) (volume_coord_eq_zero (1 : Fin 4))
  simp only [mem_compl_iff, mem_image, mem_prod, mem_Ioo, not_exists, not_and] at hz
  by_contra hz1
  have hpos12 : 0 < z 0 ^ 2 + z 1 ^ 2 := by linarith [sq_pos_of_ne_zero hz1, sq_nonneg (z 0)]
  let r := ksMap z
  have hnr : ‖r‖ + r 2 = 2 * (z 0 ^ 2 + z 1 ^ 2) := by
    rw [norm_ksMap, norm_sq_euc4, ksMap_apply_two]; ring
  let a : ℝ := Real.sqrt ((‖r‖ + r 2) / 2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by rw [hnr]; positivity)
  have ha2 : a ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [show a = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) by simp [a, hnr], Real.sq_sqrt hpos12.le]
  let w : ℂ := ⟨z 0 / a, z 1 / a⟩
  have hw_norm : ‖w‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk,
      show z 0 / a * (z 0 / a) + z 1 / a * (z 1 / a) = 1 by field_simp [ha_pos.ne']; linarith [ha2],
      Real.sqrt_one]
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
  let θ₀ := Complex.arg w; let θ := if 0 < θ₀ then θ₀ else θ₀ + 2 * Real.pi
  have hθ_mem : θ ∈ Ioo 0 (2 * Real.pi) := by
    have harg_ne0 : θ₀ ≠ 0 := fun h0 ↦ hz1 <| (div_eq_zero_iff.mp <| by
      have := Complex.sin_arg w; rw [show Complex.arg w = 0 from h0, Real.sin_zero, hw_norm,
        div_one] at this; exact this.symm).resolve_right ha_pos.ne'
    dsimp only [θ]; split_ifs with hpos
    · exact ⟨hpos, by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩
    · have := lt_of_le_of_ne (not_lt.mp hpos) harg_ne0
      exact ⟨by linarith [Complex.neg_pi_lt_arg w, Real.pi_pos], by linarith⟩
  have hcos : Real.cos θ = z 0 / a := by
    dsimp only [θ]; split_ifs
    · simpa [θ₀, hw_norm, w] using Complex.cos_arg hw_ne
    · rw [Real.cos_add_two_pi]; simpa [θ₀, hw_norm, w] using Complex.cos_arg hw_ne
  have hsin : Real.sin θ = z 1 / a := by
    dsimp only [θ]; split_ifs
    · simpa [θ₀, hw_norm, w] using Complex.sin_arg w
    · rw [Real.sin_add_two_pi]; simpa [θ₀, hw_norm, w] using Complex.sin_arg w
  refine hz (r, θ) ⟨by simp only [ksChartDom, mem_ofPred_eq, hnr]; positivity, hθ_mem⟩ ?_
  ext i; fin_cases i
  · change Real.cos θ * a - Real.sin θ * 0 = z 0; rw [hcos]; field_simp [ha_pos.ne']; ring
  · change Real.sin θ * a + Real.cos θ * 0 = z 1; rw [hsin]; field_simp [ha_pos.ne']; ring
  · change Real.cos θ * (r 0 / (2 * a)) - Real.sin θ * (-r 1 / (2 * a)) = z 2
    rw [hcos, hsin]; simp only [r, ksMap_apply_zero, ksMap_apply_one]
    field_simp [ha_pos.ne']; linear_combination z 2 * ha2.symm
  · change Real.sin θ * (r 0 / (2 * a)) + Real.cos θ * (-r 1 / (2 * a)) = z 3
    rw [hcos, hsin]; simp only [r, ksMap_apply_zero, ksMap_apply_one]
    field_simp [ha_pos.ne']; linear_combination z 3 * ha2.symm

private def prodEuc3RealEquiv :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun p ↦ WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2, p.2]
       invFun := fun v ↦ (WithLp.toLp 2 ![v 0, v 1, v 2], v 3)
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext i; fin_cases i <;> simp) rfl
       right_inv := fun _ ↦ by ext i; fin_cases i <;> simp } :
      (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4))

private lemma measurePreserving_prodEuc3RealEquiv :
    MeasurePreserving prodEuc3RealEquiv volume volume := by
  have hmp1 : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ((WithLp.ofLp p.1 : Fin 3 → ℝ), p.2))
      volume volume := (PiLp.volume_preserving_ofLp (Fin 3)).prod (MeasurePreserving.id volume)
  have hmp2 : MeasurePreserving
      (fun p : (Fin 3 → ℝ) × ℝ ↦
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)).symm (p.2, p.1))
      volume volume :=
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)).symm).comp
      Measure.measurePreserving_swap
  have hmp3 : MeasurePreserving (WithLp.toLp 2 : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4))
      volume volume := PiLp.volume_preserving_toLp (Fin 4)
  have hEq : (prodEuc3RealEquiv : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4)) =
      (WithLp.toLp 2) ∘
        (fun p : (Fin 3 → ℝ) × ℝ ↦
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)).symm (p.2, p.1)) ∘
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ((WithLp.ofLp p.1 : Fin 3 → ℝ), p.2)) := by
    funext ⟨r, θ⟩; ext i; fin_cases i
    · change r 0 = Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4) θ r.ofLp (Fin.succAbove 3 0)
      rw [Fin.insertNth_apply_succAbove]
    · change r 1 = Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4) θ r.ofLp (Fin.succAbove 3 1)
      rw [Fin.insertNth_apply_succAbove]
    · change r 2 = Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4) θ r.ofLp (Fin.succAbove 3 2)
      rw [Fin.insertNth_apply_succAbove]
    · change θ = Fin.insertNth (α := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4) θ r.ofLp 3
      rw [Fin.insertNth_apply_same]
  rw [hEq]; exact hmp3.comp (hmp2.comp hmp1)

private def ksChartL0 (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let a : ℝ := Real.sqrt ((‖r‖ + r 2) / 2)
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j
  let R3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
      prodEuc3RealEquiv.symm.toContinuousLinearMap
  let da := (4 * a)⁻¹ • (((‖r‖⁻¹ • innerSL ℝ r).comp R3) + p 2)
  let dc2 := (2 * a)⁻¹ • p 0 - (r 0 / (2 * a ^ 2)) • da
  let dc3 := (-(2 * a)⁻¹) • p 1 + (r 1 / (2 * a ^ 2)) • da
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ WithLp.toLp 2
        ![da h, h 3 * a, dc2 h + h 3 * (r 1 / (2 * a)), dc3 h + h 3 * (r 0 / (2 * a))]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma hasFDerivAt_ksChart {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ ksChartDom) (θ : ℝ) :
    HasFDerivAt (ksChart ∘ prodEuc3RealEquiv.symm)
      ((ksRot θ).toContinuousLinearEquiv.toContinuousLinearMap.comp (ksChartL0 r))
      (prodEuc3RealEquiv (r, θ)) := by
  have hpos : 0 < ‖r‖ + r 2 := hr
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos
  let a : ℝ := Real.sqrt ((‖r‖ + r 2) / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (half_pos hpos)
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j
  let R3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
      prodEuc3RealEquiv.symm.toContinuousLinearMap
  let v₀ : EuclideanSpace ℝ (Fin 4) := prodEuc3RealEquiv (r, θ)
  have hR3v₀ : R3 v₀ = r := by ext i; fin_cases i <;> rfl
  have hnorm_d : HasFDerivAt (fun v ↦ ‖R3 v‖) ((‖r‖⁻¹ • innerSL ℝ r).comp R3) v₀ := by
    have hnsq : HasFDerivAt (fun v ↦ ‖R3 v‖ ^ 2) ((2 • innerSL ℝ r).comp R3) v₀ := by
      have h1 := (hasStrictFDerivAt_norm_sq r).hasFDerivAt
      rw [← hR3v₀] at h1; exact h1.comp v₀ R3.hasFDerivAt
    have hsqrt := (Real.hasDerivAt_sqrt (by rw [hR3v₀]; positivity)).comp_hasFDerivAt v₀ hnsq
    rw [show (Real.sqrt ∘ fun v ↦ ‖R3 v‖ ^ 2) = fun v ↦ ‖R3 v‖ from
      funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt.congr_fderiv (by
      ext h; simp only [hR3v₀, Real.sqrt_sq hrpos.le, smul_apply, ContinuousLinearMap.comp_apply,
        smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hrpos.ne'])
  let da := (4 * a)⁻¹ • (((‖r‖⁻¹ • innerSL ℝ r).comp R3) + p 2)
  let c0 : EuclideanSpace ℝ (Fin 4) → ℝ := fun v ↦ Real.sqrt ((‖R3 v‖ + R3 v 2) / 2)
  have hc0_d : HasFDerivAt c0 da v₀ := by
    have hinner : HasFDerivAt (fun v ↦ (‖R3 v‖ + R3 v 2) / 2)
        ((1 / 2 : ℝ) • (((‖r‖⁻¹ • innerSL ℝ r).comp R3) + p 2)) v₀ :=
      (((hnorm_d.add ((p 2).hasFDerivAt (x := v₀))).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun v ↦
          show (‖R3 v‖ + R3 v 2) / 2 = (1 / 2 : ℝ) * (‖R3 v‖ + p 2 v) from by
            change (‖R3 v‖ + v 2) / 2 = (1 / 2 : ℝ) * (‖R3 v‖ + v 2)
            ring)).congr_fderiv (by ext h; simp [smul_add])
    exact ((Real.hasDerivAt_sqrt (by rw [hR3v₀]; exact (half_pos hpos).ne')).comp_hasFDerivAt v₀
      hinner).congr_fderiv (by
        ext h; simp only [da, smul_apply, add_apply, smul_eq_mul, hR3v₀, a]; ring)
  let c2 : EuclideanSpace ℝ (Fin 4) → ℝ := fun v ↦ v 0 / (2 * c0 v)
  let c3 : EuclideanSpace ℝ (Fin 4) → ℝ := fun v ↦ -v 1 / (2 * c0 v)
  have hc0v₀ : c0 v₀ = a := by simp [c0, hR3v₀, a]
  have hc2v₀ : c2 v₀ = r 0 / (2 * a) := by dsimp only [c2]; rw [hc0v₀]; rfl
  have hc3v₀ : c3 v₀ = -r 1 / (2 * a) := by dsimp only [c3]; rw [hc0v₀]; rfl
  have hinv_den : HasFDerivAt (fun v ↦ (2 * c0 v)⁻¹) ((-(2 * a ^ 2)⁻¹) • da) v₀ :=
    ((hasDerivAt_inv (by rw [hc0v₀]; positivity)).comp_hasFDerivAt v₀
      (hc0_d.const_mul 2)).congr_fderiv
      (by ext h; simp only [hc0v₀, smul_apply, smul_eq_mul]; field_simp [ha.ne'])
  let dc2 := (2 * a)⁻¹ • p 0 - (r 0 / (2 * a ^ 2)) • da
  have hc2_d : HasFDerivAt c2 dc2 v₀ := by
    have hmul := ((p 0).hasFDerivAt (x := v₀)).mul hinv_den
    change HasFDerivAt (fun v ↦ p 0 v * (2 * c0 v)⁻¹) _ v₀ at hmul
    rw [show (fun v ↦ p 0 v * (2 * c0 v)⁻¹) = c2 from
      funext fun v ↦ by simp [c2, p, div_eq_mul_inv]] at hmul
    exact hmul.congr_fderiv (by
      ext h; have hv0 : p 0 v₀ = r 0 := rfl
      simp only [dc2, hv0, hc0v₀, sub_apply, add_apply, smul_apply, smul_eq_mul]
      field_simp [ha.ne']; ring)
  let dc3 := (-(2 * a)⁻¹) • p 1 + (r 1 / (2 * a ^ 2)) • da
  have hc3_d : HasFDerivAt c3 dc3 v₀ := by
    have hmul := ((p 1).hasFDerivAt (x := v₀)).neg.mul hinv_den
    change HasFDerivAt (fun v ↦ -(p 1 v) * (2 * c0 v)⁻¹) _ v₀ at hmul
    rw [show (fun v ↦ -(p 1 v) * (2 * c0 v)⁻¹) = c3 from
      funext fun v ↦ by simp [c3, p, div_eq_mul_inv]] at hmul
    exact hmul.congr_fderiv (by
      ext h; have hv1 : p 1 v₀ = r 1 := rfl
      simp only [dc3, Pi.neg_apply, hv1, hc0v₀, add_apply, smul_apply, neg_apply, smul_eq_mul]
      field_simp [ha.ne']; ring)
  have hcos_d : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (v 3))
      ((-Real.sin θ) • p 3) v₀ := by
    have h1 := (Real.hasDerivAt_cos (p 3 v₀)).comp_hasFDerivAt v₀ ((p 3).hasFDerivAt (x := v₀))
    change HasFDerivAt (fun v ↦ Real.cos (v 3)) _ v₀ at h1; rw [show p 3 v₀ = θ from rfl] at h1
    exact h1.congr_fderiv (by ext h; simp [smul_eq_mul])
  have hsin_d : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦ Real.sin (v 3))
      ((Real.cos θ) • p 3) v₀ := by
    have h1 := (Real.hasDerivAt_sin (p 3 v₀)).comp_hasFDerivAt v₀ ((p 3).hasFDerivAt (x := v₀))
    change HasFDerivAt (fun v ↦ Real.sin (v 3)) _ v₀ at h1; rw [show p 3 v₀ = θ from rfl] at h1
    exact h1.congr_fderiv (by ext h; simp [smul_eq_mul])
  let f' := (ksRot θ).toContinuousLinearEquiv.toContinuousLinearMap.comp (ksChartL0 r)
  let e4 : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  let g4 : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun i ↦ (ContinuousLinearMap.proj i).comp (e4.toContinuousLinearMap.comp f')
  have hv3' : v₀ 3 = θ := rfl
  have hL0 : ∀ h, ksChartL0 r h 0 = da h ∧ ksChartL0 r h 1 = h 3 * a ∧
      ksChartL0 r h 2 = dc2 h + h 3 * (r 1 / (2 * a)) ∧
      ksChartL0 r h 3 = dc3 h + h 3 * (r 0 / (2 * a)) := fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  have hpi : HasFDerivAt (fun v i ↦ e4 ((ksChart ∘ prodEuc3RealEquiv.symm) v) i)
      (ContinuousLinearMap.pi g4) v₀ := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · have h := (hcos_d.mul hc0_d).sub (hsin_d.mul (hasFDerivAt_const 0 v₀))
      change HasFDerivAt (fun v ↦ Real.cos (v 3) * c0 v - Real.sin (v 3) * 0) _ v₀ at h
      rw [show (fun v ↦ Real.cos (v 3) * c0 v - Real.sin (v 3) * 0) =
        fun v ↦ e4 ((ksChart ∘ prodEuc3RealEquiv.symm) v) 0 from
          funext fun v ↦ by simp [e4, ksChart, c0, R3, prodEuc3RealEquiv]] at h
      exact h.congr_fderiv (by
        ext h; change _ = (ksRot θ (ksChartL0 r h)) 0
        rw [ksRot_apply_zero, (hL0 h).1, (hL0 h).2.1]
        simp only [hv3', hc0v₀, p, sub_apply, add_apply, smul_apply, PiLp.proj_apply,
          zero_apply, smul_eq_mul, mul_zero, zero_mul]; ring)
    · have h := (hsin_d.mul hc0_d).add (hcos_d.mul (hasFDerivAt_const 0 v₀))
      change HasFDerivAt (fun v ↦ Real.sin (v 3) * c0 v + Real.cos (v 3) * 0) _ v₀ at h
      rw [show (fun v ↦ Real.sin (v 3) * c0 v + Real.cos (v 3) * 0) =
        fun v ↦ e4 ((ksChart ∘ prodEuc3RealEquiv.symm) v) 1 from
          funext fun v ↦ by simp [e4, ksChart, c0, R3, prodEuc3RealEquiv]] at h
      exact h.congr_fderiv (by
        ext h; change _ = (ksRot θ (ksChartL0 r h)) 1
        rw [ksRot_apply_one, (hL0 h).1, (hL0 h).2.1]
        simp only [hv3', hc0v₀, p, add_apply, smul_apply, PiLp.proj_apply,
          zero_apply, smul_eq_mul, mul_zero, zero_mul]; ring)
    · have h := (hcos_d.mul hc2_d).sub (hsin_d.mul hc3_d)
      change HasFDerivAt (fun v ↦ Real.cos (v 3) * c2 v - Real.sin (v 3) * c3 v) _ v₀ at h
      rw [show (fun v ↦ Real.cos (v 3) * c2 v - Real.sin (v 3) * c3 v) =
        fun v ↦ e4 ((ksChart ∘ prodEuc3RealEquiv.symm) v) 2 from
          funext fun v ↦ by simp [e4, ksChart, c2, c3, c0, R3, prodEuc3RealEquiv]] at h
      exact h.congr_fderiv (by
        ext h; change _ = (ksRot θ (ksChartL0 r h)) 2
        rw [ksRot_apply_two, (hL0 h).2.2.1, (hL0 h).2.2.2]
        simp only [hv3', hc2v₀, hc3v₀, p, sub_apply, add_apply, smul_apply, PiLp.proj_apply,
          smul_eq_mul]; ring)
    · have h := (hsin_d.mul hc2_d).add (hcos_d.mul hc3_d)
      change HasFDerivAt (fun v ↦ Real.sin (v 3) * c2 v + Real.cos (v 3) * c3 v) _ v₀ at h
      rw [show (fun v ↦ Real.sin (v 3) * c2 v + Real.cos (v 3) * c3 v) =
        fun v ↦ e4 ((ksChart ∘ prodEuc3RealEquiv.symm) v) 3 from
          funext fun v ↦ by simp [e4, ksChart, c2, c3, c0, R3, prodEuc3RealEquiv]] at h
      exact h.congr_fderiv (by
        ext h; change _ = (ksRot θ (ksChartL0 r h)) 3
        rw [ksRot_apply_three, (hL0 h).2.2.1, (hL0 h).2.2.2]
        simp only [hv3', hc2v₀, hc3v₀, p, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
        ring)
  have hcomp := (e4.symm.hasFDerivAt
    (x := fun i ↦ e4 ((ksChart ∘ prodEuc3RealEquiv.symm) v₀) i)).comp v₀ hpi
  change HasFDerivAt (fun v ↦ e4.symm (fun i ↦ e4 ((ksChart ∘ prodEuc3RealEquiv.symm) v) i))
    _ v₀ at hcomp
  rw [show (fun v ↦ e4.symm (fun i ↦ e4 ((ksChart ∘ prodEuc3RealEquiv.symm) v) i)) =
    ksChart ∘ prodEuc3RealEquiv.symm from funext fun _ ↦ by simp] at hcomp
  exact hcomp.congr_fderiv (by ext h i; fin_cases i <;> simp [g4, e4, f'])

private lemma abs_det_ksChart {r : EuclideanSpace ℝ (Fin 3)} (hr : r ∈ ksChartDom) (θ : ℝ) :
    |((ksRot θ).toContinuousLinearEquiv.toContinuousLinearMap.comp (ksChartL0 r)).det| =
      (8 * ‖r‖)⁻¹ := by
  have hpos : 0 < ‖r‖ + r 2 := hr
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hpos
  let a : ℝ := Real.sqrt ((‖r‖ + r 2) / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (half_pos hpos)
  have ha2 : a ^ 2 = (‖r‖ + r 2) / 2 := Real.sq_sqrt (by positivity)
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) j
  let R3 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
      prodEuc3RealEquiv.symm.toContinuousLinearMap
  let da := (4 * a)⁻¹ • (((‖r‖⁻¹ • innerSL ℝ r).comp R3) + p 2)
  let rotLM := (ksRot θ).toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap
  let L0LM := (ksChartL0 r).toLinearMap
  have hrepr : ∀ (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4), b.toBasis.repr v i = v i :=
    fun v i ↦ by simp [b]
  have hdet_rot : |LinearMap.det rotLM| = 1 := by
    let Mrot := LinearMap.toMatrix b.toBasis b.toBasis rotLM
    have hMrot : Mrot.transpose * Mrot = 1 := by
      ext i j
      simp only [Mrot, Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply, hrepr,
        rotLM, Fin.sum_univ_four, Matrix.one_apply]
      have hsc := Real.sin_sq_add_cos_sq θ
      fin_cases i <;> fin_cases j <;> simp [b, EuclideanSpace.basisFun_apply] <;> nlinarith [hsc]
    have hsq : |LinearMap.det rotLM| ^ 2 = 1 := by
      rw [sq_abs, ← LinearMap.det_toMatrix b.toBasis rotLM]
      have h1 := congrArg Matrix.det hMrot
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1; linarith [sq Mrot.det]
    nlinarith [abs_nonneg (LinearMap.det rotLM)]
  change |LinearMap.det (rotLM.comp L0LM)| = _
  rw [LinearMap.det_comp, abs_mul, hdet_rot, one_mul, ← LinearMap.det_toMatrix b.toBasis L0LM]
  have hda2 : da (b 2) = a / (2 * ‖r‖) := by
    have hrb2 : ⟪r, R3 (b 2)⟫_ℝ = r 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [R3, prodEuc3RealEquiv, b, EuclideanSpace.basisFun_apply]
    have hpb2 : p 2 (b 2) = 1 := by simp [p, b, EuclideanSpace.basisFun_apply]
    simp only [da, smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      hrb2, hpb2, smul_eq_mul]; field_simp [ha.ne', hrpos.ne']; linarith [ha2]
  have hda3 : da (b 3) = 0 := by
    have hrb3 : R3 (b 3) = 0 := by
      ext i; fin_cases i <;> simp [R3, prodEuc3RealEquiv, b, EuclideanSpace.basisFun_apply]
    have hpb3 : p 2 (b 3) = 0 := by simp [p, b, EuclideanSpace.basisFun_apply]
    simp [da, hrb3, hpb3]
  let d0 := da (b 0); let d1 := da (b 1); let d2 := da (b 2)
  let u0 := r 0 / (2 * a ^ 2); let u1 := r 1 / (2 * a ^ 2)
  have hL0 : ∀ h, ksChartL0 r h 0 = da h ∧ ksChartL0 r h 1 = h 3 * a ∧
      ksChartL0 r h 2 = (2 * a)⁻¹ * h 0 - u0 * da h + h 3 * (r 1 / (2 * a)) ∧
      ksChartL0 r h 3 = -(2 * a)⁻¹ * h 1 + u1 * da h + h 3 * (r 0 / (2 * a)) :=
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  let ML : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![d0, d1, d2, 0], ![0, 0, 0, a],
      ![(2 * a)⁻¹ - u0 * d0, -u0 * d1, -u0 * d2, r 1 / (2 * a)],
      ![u1 * d0, -(2 * a)⁻¹ + u1 * d1, u1 * d2, r 0 / (2 * a)]]
  have hd0 : da (EuclideanSpace.single 0 1) = d0 := by simp [d0, b]
  have hd1 : da (EuclideanSpace.single 1 1) = d1 := by simp [d1, b]
  have hd2 : da (EuclideanSpace.single 2 1) = d2 := by simp [d2, b]
  have hd3 : da (EuclideanSpace.single 3 1) = 0 := by simpa [b] using hda3
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis L0LM = ML := by
    ext i j; rw [LinearMap.toMatrix_apply, hrepr]; change ksChartL0 r (b j) i = ML i j
    fin_cases i
    · change ksChartL0 r (b j) 0 = ML 0 j; rw [(hL0 (b j)).1]
      fin_cases j <;> simp [ML, hda3, d0, d1, d2]
    · change ksChartL0 r (b j) 1 = ML 1 j; rw [(hL0 (b j)).2.1]
      fin_cases j <;> simp [ML, b, EuclideanSpace.basisFun_apply]
    · change ksChartL0 r (b j) 2 = ML 2 j; rw [(hL0 (b j)).2.2.1]
      fin_cases j <;> simp [ML, b, EuclideanSpace.basisFun_apply, hd0, hd1, hd2, hd3]
    · change ksChartL0 r (b j) 3 = ML 3 j; rw [(hL0 (b j)).2.2.2]
      fin_cases j <;> simp [ML, b, EuclideanSpace.basisFun_apply, hd0, hd1, hd2, hd3]
  rw [hmat, Matrix.det_succ_row ML (1 : Fin 4)]
  have hrow1 : ∑ j : Fin 4, (-1 : ℝ) ^ ((1 : Fin 4) + j : ℕ) * ML 1 j *
      (ML.submatrix (Fin.succAbove 1) j.succAbove).det =
      a * (ML.submatrix (Fin.succAbove 1) (Fin.succAbove 3)).det := by
    rw [Fin.sum_univ_four]
    have h1 : ML 1 0 = 0 ∧ ML 1 1 = 0 ∧ ML 1 2 = 0 ∧ ML 1 3 = a := ⟨rfl, rfl, rfl, rfl⟩
    rw [h1.1, h1.2.1, h1.2.2.1, h1.2.2.2]; norm_num
  rw [hrow1, Matrix.det_fin_three]
  change |a * (d0 * (-u0 * d1) * (u1 * d2) - d0 * (-u0 * d2) * (-(2 * a)⁻¹ + u1 * d1) -
      d1 * ((2 * a)⁻¹ - u0 * d0) * (u1 * d2) + d1 * (-u0 * d2) * (u1 * d0) +
      d2 * ((2 * a)⁻¹ - u0 * d0) * (-(2 * a)⁻¹ + u1 * d1) -
      d2 * (-u0 * d1) * (u1 * d0))| = _
  rw [show a * (d0 * (-u0 * d1) * (u1 * d2) - d0 * (-u0 * d2) * (-(2 * a)⁻¹ + u1 * d1) -
      d1 * ((2 * a)⁻¹ - u0 * d0) * (u1 * d2) + d1 * (-u0 * d2) * (u1 * d0) +
      d2 * ((2 * a)⁻¹ - u0 * d0) * (-(2 * a)⁻¹ + u1 * d1) -
      d2 * (-u0 * d1) * (u1 * d0)) = -(d2 / (4 * a)) by field_simp [ha.ne']; ring,
    abs_neg, show d2 / (4 * a) = (8 * ‖r‖)⁻¹ by
      dsimp only [d2]; rw [hda2]; field_simp [ha.ne', hrpos.ne']; ring, abs_of_pos (by positivity)]

private lemma exists_ksChart_changeVar :
    let S := prodEuc3RealEquiv '' (ksChartDom ×ˢ Ioo 0 (2 * Real.pi))
    let Φ := ksChart ∘ prodEuc3RealEquiv.symm
    MeasurableSet S ∧ InjOn Φ S ∧ volume (Φ '' S)ᶜ = 0 ∧
      ∃ F' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
        ∀ v ∈ S, HasFDerivWithinAt Φ (F' v) S v ∧
          |(F' v).det| = (8 * ‖(prodEuc3RealEquiv.symm v).1‖)⁻¹ ∧
          ksMap (Φ v) = (prodEuc3RealEquiv.symm v).1 := by
  dsimp only
  set S := prodEuc3RealEquiv '' (ksChartDom ×ˢ Ioo 0 (2 * Real.pi))
  set Φ := ksChart ∘ prodEuc3RealEquiv.symm
  have hS_meas : MeasurableSet S :=
    (prodEuc3RealEquiv.toHomeomorph.isOpenMap _ (isOpen_ksChartDom.prod isOpen_Ioo)).measurableSet
  have hΦ_img : Φ '' S = ksChart '' (ksChartDom ×ˢ Ioo 0 (2 * Real.pi)) := by ext z; simp [Φ, S]
  have hΦ_inj : InjOn Φ S := fun _ ⟨_, hp, hpu⟩ _ ⟨_, hq, hqv⟩ huv ↦ by
    subst hpu; subst hqv; rw [injOn_ksChart hp hq (by simpa [Φ] using huv)]
  refine ⟨hS_meas, hΦ_inj, by rw [hΦ_img]; exact volume_compl_image_ksChart,
    fun v ↦ (ksRot (prodEuc3RealEquiv.symm v).2).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ksChartL0 (prodEuc3RealEquiv.symm v).1), fun v ⟨⟨r, θ⟩, ⟨hr, _⟩, hv⟩ ↦ ?_⟩
  subst hv
  have hsymm := prodEuc3RealEquiv.symm_apply_apply (r, θ)
  exact ⟨by simpa [hsymm] using (hasFDerivAt_ksChart hr θ).hasFDerivWithinAt,
    by simpa [hsymm] using abs_det_ksChart hr θ, by simp [Φ, hsymm, ksMap_ksChart hr]⟩

/-- **Exact Lebesgue coarea identity for the Kustaanheimo–Stiefel map**:
for every measurable function $f \colon \mathbb{R}^3 \to \mathbb{R}_{\ge 0}^\infty$,
$\int_{\mathbb{R}^4} f(\mathrm{KS}(z))\,dz = \frac{\pi}{4} \int_{\mathbb{R}^3} f(r) / \|r\|\,dr$. -/
theorem lintegral_comp_ksMap {f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : EuclideanSpace ℝ (Fin 4), f (ksMap z) =
      ENNReal.ofReal (Real.pi / 4) *
        ∫⁻ r : EuclideanSpace ℝ (Fin 3), f r / ENNReal.ofReal ‖r‖ := by
  set S := prodEuc3RealEquiv '' (ksChartDom ×ˢ Ioo 0 (2 * Real.pi))
  set Φ := ksChart ∘ prodEuc3RealEquiv.symm
  obtain ⟨hS_meas, hΦ_inj, hcompl_null, F', hF'⟩ := exists_ksChart_changeVar
  rw [← setLIntegral_univ, ← setLIntegral_congr (ae_eq_univ.mpr hcompl_null),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas (fun v hv ↦ (hF' v hv).1) hΦ_inj,
    setLIntegral_congr_fun hS_meas fun v hv ↦ by rw [(hF' v hv).2.1, (hF' v hv).2.2]]
  have hpull := measurePreserving_prodEuc3RealEquiv.setLIntegral_comp_preimage_emb
    prodEuc3RealEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun v ↦ ENNReal.ofReal (8 * ‖(prodEuc3RealEquiv.symm v).1‖)⁻¹ *
      f (prodEuc3RealEquiv.symm v).1) S
  rw [show prodEuc3RealEquiv ⁻¹' S = ksChartDom ×ˢ Ioo 0 (2 * Real.pi) from
    prodEuc3RealEquiv.preimage_image _] at hpull
  rw [show ∫⁻ v in S, ENNReal.ofReal (8 * ‖(prodEuc3RealEquiv.symm v).1‖)⁻¹ *
      f (prodEuc3RealEquiv.symm v).1 =
      ∫⁻ p in ksChartDom ×ˢ Ioo 0 (2 * Real.pi), ENNReal.ofReal (8 * ‖p.1‖)⁻¹ * f p.1 by
    simpa [prodEuc3RealEquiv.symm_apply_apply] using hpull.symm]
  change ∫⁻ p in ksChartDom ×ˢ Ioo 0 (2 * Real.pi),
      ENNReal.ofReal (8 * ‖p.1‖)⁻¹ * f p.1 ∂(volume.prod volume) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  rw [lintegral_mul_const _ (by fun_prop), mul_comm,
    show ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal (Real.pi / 4) * ENNReal.ofReal 8 by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring,
    mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
  congr 1
  rw [← setLIntegral_univ (f := fun r ↦ f r / ENNReal.ofReal ‖r‖),
    ← setLIntegral_congr (ae_eq_univ.mpr volume_compl_ksChartDom)]
  refine setLIntegral_congr_fun isOpen_ksChartDom.measurableSet fun r hr ↦ ?_
  have hrpos : 0 < ‖r‖ := norm_pos_iff.mpr fun h0 ↦ by simp [ksChartDom, h0] at hr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show (8 : ℝ) * (8 * ‖r‖)⁻¹ = ‖r‖⁻¹ by field_simp [hrpos.ne'],
    ENNReal.ofReal_inv_of_pos hrpos, div_eq_mul_inv, mul_comm]

/-- Bochner-integral version of the Kustaanheimo–Stiefel coarea identity. -/
theorem integral_comp_ksMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin 3) → E}
    (hf : Integrable (fun r : EuclideanSpace ℝ (Fin 3) ↦ ‖r‖⁻¹ • f r) volume) :
    ∫ z : EuclideanSpace ℝ (Fin 4), f (ksMap z) =
      (Real.pi / 4 : ℝ) • ∫ r : EuclideanSpace ℝ (Fin 3), ‖r‖⁻¹ • f r := by
  set S := prodEuc3RealEquiv '' (ksChartDom ×ˢ Ioo 0 (2 * Real.pi))
  set Φ := ksChart ∘ prodEuc3RealEquiv.symm
  obtain ⟨hS_meas, hΦ_inj, hcompl_null, F', hF'⟩ := exists_ksChart_changeVar
  rw [← setIntegral_univ, ← setIntegral_congr_set (ae_eq_univ.mpr hcompl_null),
    integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas (fun v hv ↦ (hF' v hv).1) hΦ_inj,
    setIntegral_congr_fun hS_meas fun v hv ↦ by rw [(hF' v hv).2.1, (hF' v hv).2.2]]
  have hpull := measurePreserving_prodEuc3RealEquiv.setIntegral_preimage_emb
    prodEuc3RealEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun v ↦ (8 * ‖(prodEuc3RealEquiv.symm v).1‖)⁻¹ • f (prodEuc3RealEquiv.symm v).1) S
  rw [show prodEuc3RealEquiv ⁻¹' S = ksChartDom ×ˢ Ioo 0 (2 * Real.pi) from
    prodEuc3RealEquiv.preimage_image _] at hpull
  rw [show ∫ v in S, (8 * ‖(prodEuc3RealEquiv.symm v).1‖)⁻¹ • f (prodEuc3RealEquiv.symm v).1 =
      ∫ p in ksChartDom ×ˢ Ioo 0 (2 * Real.pi), (8 * ‖p.1‖)⁻¹ • f p.1 by
    simpa [prodEuc3RealEquiv.symm_apply_apply] using hpull.symm]
  change ∫ p in ksChartDom ×ˢ Ioo 0 (2 * Real.pi),
      (8 * ‖p.1‖)⁻¹ • f p.1 ∂(volume.prod volume) = _
  have hint_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (8 * ‖p.1‖)⁻¹ • f p.1)
      (ksChartDom ×ˢ Ioo 0 (2 * Real.pi)) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    have hswap := (integrable_const (1 : ℝ) (μ := volume.restrict (Ioo 0 (2 * Real.pi)))).smul_prod
      ((hf.smul (8 : ℝ)⁻¹).restrict (s := ksChartDom))
    exact ((Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hswap).congr
      (ae_of_all _ fun ⟨r, _⟩ ↦ by
        dsimp only [Function.comp_def, Prod.swap]
        rw [one_smul, Pi.smul_apply, smul_smul, mul_inv, mul_comm])
  rw [setIntegral_prod _ hint_prod]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∫ _y in Ioo 0 (2 * Real.pi), (8 * ‖x‖)⁻¹ • f x = (2 * Real.pi) • ((8 * ‖x‖)⁻¹ • f x) :=
    fun x ↦ by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  simp_rw [hinner]
  rw [setIntegral_congr_set (ae_eq_univ.mpr volume_compl_ksChartDom), setIntegral_univ,
    ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun r ↦ by
    dsimp only; rw [smul_smul, smul_smul]; congr 1; ring)

end CoulombEigenfunction
