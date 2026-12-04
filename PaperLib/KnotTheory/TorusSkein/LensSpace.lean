module

public import PaperLib.KnotTheory.TorusSkein.LaurentModule
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Lens-Space Gluing Anti-Automorphisms and the Solid-Torus Annihilator

This module formalizes the orientation-reversing $\mathrm{GL}_2(\mathbb{Z})$ anti-automorphisms
of the Frohman–Gelca torus skein algebra $K_q(T^2)$ over a commutative ring $R$ at a unit
$q \in R^\times$, the canonical Bézout gluing matrices for genus-one Heegaard splittings of
three-dimensional lens spaces $L(p, s)$, and the Berest–Samuelson two-generator theorem identifying
the right annihilator of the empty link in the solid-torus module $R[y]$.

## Main declarations

- `KnotTheory.TorusSkein.gl2NegLinear`, `KnotTheory.TorusSkein.gl2NegLinear_mul`,
  `KnotTheory.TorusSkein.gl2NegAct`, `KnotTheory.TorusSkein.lensGluingA`,
  `KnotTheory.TorusSkein.lensGluingB`, `KnotTheory.TorusSkein.lensGluingMatrix`,
  `KnotTheory.TorusSkein.det_lensGluingMatrix`, `KnotTheory.TorusSkein.lensInvolutionMatrix`
- `KnotTheory.solidTorusEvalOne`, `KnotTheory.solidTorusAnnihilator`,
  `KnotTheory.solidTorusAct_chebyshev_S_curve`, `KnotTheory.meridianRelator`,
  `KnotTheory.twistRelator`, `KnotTheory.solidTorusAnnihilator_eq_rightSpan_two`
-/

public section

open Polynomial
open scoped BigOperators

namespace KnotTheory

/-! ### 1. Orientation-Reversing `GL₂(ℤ)` Anti-Automorphisms and Lens Gluing Matrices -/

namespace TorusSkein

section GL2NegAction
variable (R : Type*) [CommRing R] (q : Rˣ)

/-- Underlying `R`-linear endomorphism of `TorusSkein R q` induced by a `2 × 2` integer matrix `γ`
acting on curve slopes `(m, l)_T` by left matrix-vector multiplication. -/
noncomputable def gl2NegLinear (γ : Matrix (Fin 2) (Fin 2) ℤ) :
    TorusSkein R q →ₗ[R] TorusSkein R q :=
  liftLinear 1
    (fun m l ↦ curve R q (γ 0 0 * m + γ 0 1 * l) (γ 1 0 * m + γ 1 1 * l))
    (fun m l ↦ by rw [← curve_neg]; congr 1 <;> ring)
    (by simp [emptyLink_eq_one])

/-- Definitional formula for `TorusSkein.gl2NegLinear`. -/
theorem gl2NegLinear_def (γ : Matrix (Fin 2) (Fin 2) ℤ) :
    gl2NegLinear R q γ =
      liftLinear 1
        (fun m l ↦ curve R q (γ 0 0 * m + γ 0 1 * l) (γ 1 0 * m + γ 1 1 * l))
        (fun m l ↦ by rw [← curve_neg]; congr 1 <;> ring)
        (by simp [emptyLink_eq_one]) := by
  rfl

@[simp, grind =]
theorem gl2NegLinear_emptyLink (γ : Matrix (Fin 2) (Fin 2) ℤ) :
    gl2NegLinear R q γ (emptyLink R q) = 1 := by
  simp [gl2NegLinear]

@[simp, grind =]
theorem gl2NegLinear_one (γ : Matrix (Fin 2) (Fin 2) ℤ) :
    gl2NegLinear R q γ 1 = 1 :=
  gl2NegLinear_emptyLink R q γ

@[simp, grind =]
theorem gl2NegLinear_curve (γ : Matrix (Fin 2) (Fin 2) ℤ) (m l : ℤ) :
    gl2NegLinear R q γ (curve R q m l) =
      curve R q (γ 0 0 * m + γ 0 1 * l) (γ 1 0 * m + γ 1 1 * l) := by
  simp [gl2NegLinear]

/-- Composition law for `gl2NegLinear` under matrix multiplication. -/
@[simp, grind =]
theorem gl2NegLinear_mul_matrix (γ₁ γ₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    gl2NegLinear R q (γ₁ * γ₂) = gl2NegLinear R q γ₁ ∘ₗ gl2NegLinear R q γ₂ := by
  refine linearMap_ext (by simp [emptyLink_eq_one]) fun m l ↦ ?_
  simp only [LinearMap.comp_apply, gl2NegLinear_curve, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue]
  congr 1 <;> ring

@[simp, grind =]
theorem gl2NegLinear_one_matrix : gl2NegLinear R q 1 = LinearMap.id := by
  refine linearMap_ext (by simp [emptyLink_eq_one]) fun m l ↦ ?_
  simp

/-- A matrix `γ` of determinant `-1` induces an anti-multiplicative map on `TorusSkein R q`. -/
theorem gl2NegLinear_mul (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)
    (x y : TorusSkein R q) :
    gl2NegLinear R q γ (x * y) = gl2NegLinear R q γ y * gl2NegLinear R q γ x := by
  let L : TorusSkein R q →ₗ[R] TorusSkein R q →ₗ[R] TorusSkein R q :=
    LinearMap.mk₂ R (fun a b ↦ gl2NegLinear R q γ (mulBilin R q a b))
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  let Rmap : TorusSkein R q →ₗ[R] TorusSkein R q →ₗ[R] TorusSkein R q :=
    LinearMap.mk₂ R (fun a b ↦ mulBilin R q (gl2NegLinear R q γ b) (gl2NegLinear R q γ a))
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
      (fun _ _ _ ↦ by simp [map_add]) (fun _ _ _ ↦ by simp [map_smul])
  have hLR : L = Rmap := by
    refine linearMap_ext
      (linearMap_ext (by simp [L, Rmap]) fun _ _ ↦ by simp [L, Rmap])
      fun m l ↦ linearMap_ext (by simp [L, Rmap]) fun u v ↦ ?_
    simp only [L, Rmap, LinearMap.mk₂_apply, mulBilin_curve, gl2NegLinear_curve]
    rw [map_add, Units.smul_def, Units.smul_def, map_smul, map_smul, ← Units.smul_def,
      ← Units.smul_def, gl2NegLinear_curve, gl2NegLinear_curve]
    have hdet' :
        (γ 0 0 * u + γ 0 1 * v) * (γ 1 0 * m + γ 1 1 * l) -
          (γ 0 0 * m + γ 0 1 * l) * (γ 1 0 * u + γ 1 1 * v) =
          m * v - u * l := by
      have hg : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = -1 := by
        rw [← Matrix.det_fin_two]; exact hdet
      linear_combination -(m * v - u * l) * hg
    have hc1 :
        curve R q (γ 0 0 * (m + u) + γ 0 1 * (l + v)) (γ 1 0 * (m + u) + γ 1 1 * (l + v)) =
          curve R q ((γ 0 0 * u + γ 0 1 * v) + (γ 0 0 * m + γ 0 1 * l))
            ((γ 1 0 * u + γ 1 1 * v) + (γ 1 0 * m + γ 1 1 * l)) := by
      congr 1 <;> ring
    have hc2 :
        curve R q (γ 0 0 * (m - u) + γ 0 1 * (l - v)) (γ 1 0 * (m - u) + γ 1 1 * (l - v)) =
          curve R q ((γ 0 0 * u + γ 0 1 * v) - (γ 0 0 * m + γ 0 1 * l))
            ((γ 1 0 * u + γ 1 1 * v) - (γ 1 0 * m + γ 1 1 * l)) := by
      rw [← curve_neg]; congr 1 <;> ring
    rw [hdet', hc1, hc2]
  exact DFunLike.congr_fun (DFunLike.congr_fun hLR x) y

private def negAdjugate (γ : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![-γ 1 1, γ 0 1], ![γ 1 0, -γ 0 0]]

private theorem mul_negAdjugate (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    γ * negAdjugate γ = 1 := by
  have hg : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = -1 := by rw [← Matrix.det_fin_two]; exact hdet
  ext i j
  fin_cases i <;> fin_cases j
  · suffices γ 0 0 * (-γ 1 1) + γ 0 1 * γ 1 0 = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, negAdjugate] using this
    linear_combination -hg
  · suffices γ 0 0 * γ 0 1 + γ 0 1 * (-γ 0 0) = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, negAdjugate] using this
    ring
  · suffices γ 1 0 * (-γ 1 1) + γ 1 1 * γ 1 0 = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, negAdjugate] using this
    ring
  · suffices γ 1 0 * γ 0 1 + γ 1 1 * (-γ 0 0) = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, negAdjugate] using this
    linear_combination -hg

private theorem negAdjugate_mul (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    negAdjugate γ * γ = 1 := by
  have hg : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = -1 := by rw [← Matrix.det_fin_two]; exact hdet
  ext i j
  fin_cases i <;> fin_cases j
  · suffices (-γ 1 1) * γ 0 0 + γ 0 1 * γ 1 0 = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, negAdjugate] using this
    linear_combination -hg
  · suffices (-γ 1 1) * γ 0 1 + γ 0 1 * γ 1 1 = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, negAdjugate] using this
    ring
  · suffices γ 1 0 * γ 0 0 + (-γ 0 0) * γ 1 0 = 0 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, negAdjugate] using this
    ring
  · suffices γ 1 0 * γ 0 1 + (-γ 0 0) * γ 1 1 = 1 by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, negAdjugate] using this
    linear_combination -hg

private noncomputable def gl2NegAlgHom (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    TorusSkein R q →ₐ[R] (TorusSkein R q)ᵐᵒᵖ :=
  AlgHom.ofLinearMap
    ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ gl2NegLinear R q γ)
    (by simp [gl2NegLinear_one])
    (fun x y ↦ by
      change MulOpposite.op (gl2NegLinear R q γ (x * y)) =
        MulOpposite.op (gl2NegLinear R q γ x) * MulOpposite.op (gl2NegLinear R q γ y)
      rw [gl2NegLinear_mul R q γ hdet, MulOpposite.op_mul])

/-- Orientation-reversing `R`-algebra anti-automorphism
`TorusSkein R q ≃ₐ[R] (TorusSkein R q)ᵐᵒᵖ` induced by `γ ∈ GL₂(ℤ)` with `det γ = -1`. -/
noncomputable def gl2NegAct (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    TorusSkein R q ≃ₐ[R] (TorusSkein R q)ᵐᵒᵖ :=
  AlgEquiv.ofBijective (gl2NegAlgHom R q γ hdet)
    ⟨fun x y hxy ↦ by
      have h1 : gl2NegLinear R q γ x = gl2NegLinear R q γ y := MulOpposite.op_injective hxy
      have h2 := congrArg (gl2NegLinear R q (negAdjugate γ)) h1
      change (gl2NegLinear R q (negAdjugate γ) ∘ₗ gl2NegLinear R q γ) x =
        (gl2NegLinear R q (negAdjugate γ) ∘ₗ gl2NegLinear R q γ) y at h2
      rw [← gl2NegLinear_mul_matrix, negAdjugate_mul γ hdet, gl2NegLinear_one_matrix] at h2
      exact h2,
     fun y ↦ ⟨gl2NegLinear R q (negAdjugate γ) (MulOpposite.unop y), by
      change MulOpposite.op ((gl2NegLinear R q γ ∘ₗ gl2NegLinear R q (negAdjugate γ))
        (MulOpposite.unop y)) = y
      rw [← gl2NegLinear_mul_matrix, mul_negAdjugate γ hdet, gl2NegLinear_one_matrix,
        LinearMap.id_apply, MulOpposite.op_unop]⟩⟩

/-- Unwrapping `gl2NegAct R q γ hdet x` yields `gl2NegLinear R q γ x`. -/
@[grind =]
theorem unop_gl2NegAct (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) (x : TorusSkein R q) :
    MulOpposite.unop (gl2NegAct R q γ hdet x) = gl2NegLinear R q γ x := by
  rfl

@[simp, grind =]
theorem gl2NegAct_apply (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) (x : TorusSkein R q) :
    gl2NegAct R q γ hdet x = MulOpposite.op (gl2NegLinear R q γ x) := by
  rfl

@[grind =]
theorem gl2NegAct_emptyLink (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) :
    gl2NegAct R q γ hdet (emptyLink R q) = 1 := by
  rw [gl2NegAct_apply, gl2NegLinear_emptyLink, MulOpposite.op_one]

@[grind =]
theorem gl2NegAct_curve (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1) (m l : ℤ) :
    gl2NegAct R q γ hdet (curve R q m l) =
      MulOpposite.op (curve R q (γ 0 0 * m + γ 0 1 * l) (γ 1 0 * m + γ 1 1 * l)) := by
  rw [gl2NegAct_apply, gl2NegLinear_curve]

/-- Canonical lower-right Bézout entry `a ∈ [0, p)` (when `1 ≤ p`) of the lens-space gluing matrix
for `L(p, s)`, satisfying `s * a ≡ -1 (mod p)`. -/
def lensGluingA (p : ℕ) (s : ℤ) : ℤ := (-(Int.gcdB (p : ℤ) s)) % (p : ℤ)

/-- Canonical upper-right Bézout entry `b` of the lens-space gluing matrix for `L(p, s)`,
satisfying `s * lensGluingA p s - p * lensGluingB p s = -1`. -/
def lensGluingB (p : ℕ) (s : ℤ) : ℤ := (s * lensGluingA p s + 1) / (p : ℤ)

/-- Definitional formula for `TorusSkein.lensGluingA`. -/
theorem lensGluingA_def (p : ℕ) (s : ℤ) :
    lensGluingA p s = (-(Int.gcdB (p : ℤ) s)) % (p : ℤ) := by
  rfl

/-- Definitional formula for `TorusSkein.lensGluingB`. -/
theorem lensGluingB_def (p : ℕ) (s : ℤ) :
    lensGluingB p s = (s * lensGluingA p s + 1) / (p : ℤ) := by
  rfl

/-- Bézout identity `s * a - p * b = -1` for the canonical lens gluing entries. -/
theorem lensGluing_bezout (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    s * lensGluingA p s - (p : ℤ) * lensGluingB p s = -1 := by
  have hbez : (p : ℤ) * Int.gcdA (p : ℤ) s + s * Int.gcdB (p : ℤ) s = 1 := by
    have h := Int.gcd_eq_gcd_ab (p : ℤ) s
    rw [hcop, Nat.cast_one] at h
    exact h.symm
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [lensGluingA, lensGluingB, Nat.cast_zero, Int.emod_zero, Int.ediv_zero, mul_zero,
      sub_zero, mul_neg]
    simp only [Nat.cast_zero, zero_mul, zero_add] at hbez
    linarith
  · have hdvd : (p : ℤ) ∣ s * lensGluingA p s + 1 := by
      have hmod : (p : ℤ) ∣ lensGluingA p s - (-(Int.gcdB (p : ℤ) s)) := by
        rw [lensGluingA, Int.emod_def]
        exact ⟨-(-(Int.gcdB (p : ℤ) s) / (p : ℤ)), by ring⟩
      rcases hmod with ⟨k, hk⟩
      refine ⟨s * k + Int.gcdA (p : ℤ) s, ?_⟩
      linear_combination s * hk - hbez
    have hmul : (p : ℤ) * lensGluingB p s = s * lensGluingA p s + 1 :=
      Int.mul_ediv_cancel' hdvd
    linarith

/-- Nonnegativity of `lensGluingA p s` when `1 ≤ p`. -/
theorem lensGluingA_nonneg {p : ℕ} (hp : 1 ≤ p) (s : ℤ) : 0 ≤ lensGluingA p s :=
  Int.emod_nonneg _ (by omega)

/-- Strict upper bound `lensGluingA p s < p` when `1 ≤ p`. -/
theorem lensGluingA_lt {p : ℕ} (hp : 1 ≤ p) (s : ℤ) : lensGluingA p s < (p : ℤ) :=
  Int.emod_lt_of_pos _ (by omega)

/-- Coprimality `Int.gcd (lensGluingA p s) p = 1` whenever `Int.gcd p s = 1`. -/
theorem gcd_lensGluingA (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    Int.gcd (lensGluingA p s) (p : ℤ) = 1 := by
  have hbez := lensGluing_bezout p s hcop
  have h1 : ((Int.gcd (lensGluingA p s) (p : ℤ) : ℕ) : ℤ) ∣ -1 := by
    rw [← hbez]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  have h2 : Int.gcd (lensGluingA p s) (p : ℤ) ∣ 1 := by
    have := Int.natCast_dvd_natCast.mp (dvd_neg.mp h1)
    simpa using this
  exact Nat.eq_one_of_dvd_one h2

/-- Canonical orientation-reversing gluing matrix `[[s, b], [p, a]] ∈ GL₂(ℤ)` for the genus-one
Heegaard splitting of the lens space $L(p, s)$, sending `(1, 0) ↦ (s, p)`. -/
def lensGluingMatrix (p : ℕ) (s : ℤ) (_hcop : Int.gcd (p : ℤ) s = 1) :
    Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![s, lensGluingB p s], ![(p : ℤ), lensGluingA p s]]

/-- Definitional formula for `TorusSkein.lensGluingMatrix`. -/
theorem lensGluingMatrix_def (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    lensGluingMatrix p s hcop =
      Matrix.of ![![s, lensGluingB p s], ![(p : ℤ), lensGluingA p s]] := by
  rfl

@[simp, grind =]
theorem lensGluingMatrix_00 (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    lensGluingMatrix p s hcop 0 0 = s := by
  rfl

@[simp, grind =]
theorem lensGluingMatrix_01 (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    lensGluingMatrix p s hcop 0 1 = lensGluingB p s := by
  rfl

@[simp, grind =]
theorem lensGluingMatrix_10 (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    lensGluingMatrix p s hcop 1 0 = (p : ℤ) := by
  rfl

@[simp, grind =]
theorem lensGluingMatrix_11 (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    lensGluingMatrix p s hcop 1 1 = lensGluingA p s := by
  rfl

/-- The canonical lens gluing matrix has determinant `-1`. -/
@[simp, grind =]
theorem det_lensGluingMatrix (p : ℕ) (s : ℤ) (hcop : Int.gcd (p : ℤ) s = 1) :
    (lensGluingMatrix p s hcop).det = -1 := by
  rw [Matrix.det_fin_two, lensGluingMatrix_00, lensGluingMatrix_11, lensGluingMatrix_01,
    lensGluingMatrix_10, mul_comm (lensGluingB p s)]
  exact lensGluing_bezout p s hcop

/-- Involutive orientation-reversing gluing matrix `[[1, 0], [p, -1]]` for `L(p, 1)`, sending
`(1, n) ↦ (1, p - n)` and `(0, 1) ↦ (0, -1)`. -/
def lensInvolutionMatrix (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, 0], ![(p : ℤ), -1]]

/-- Definitional formula for `TorusSkein.lensInvolutionMatrix`. -/
theorem lensInvolutionMatrix_def (p : ℕ) :
    lensInvolutionMatrix p = Matrix.of ![![1, 0], ![(p : ℤ), -1]] := by
  rfl

@[simp, grind =]
theorem lensInvolutionMatrix_00 (p : ℕ) : lensInvolutionMatrix p 0 0 = 1 := by rfl

@[simp, grind =]
theorem lensInvolutionMatrix_01 (p : ℕ) : lensInvolutionMatrix p 0 1 = 0 := by rfl

@[simp, grind =]
theorem lensInvolutionMatrix_10 (p : ℕ) : lensInvolutionMatrix p 1 0 = (p : ℤ) := by rfl

@[simp, grind =]
theorem lensInvolutionMatrix_11 (p : ℕ) : lensInvolutionMatrix p 1 1 = -1 := by rfl

@[simp, grind =]
theorem det_lensInvolutionMatrix (p : ℕ) : (lensInvolutionMatrix p).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [lensInvolutionMatrix]

@[simp, grind =]
theorem lensInvolutionMatrix_mul_self (p : ℕ) :
    lensInvolutionMatrix p * lensInvolutionMatrix p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lensInvolutionMatrix]

end GL2NegAction

end TorusSkein

/-! ### 2. Right Annihilator of `1` in `TorusSkein R q` (Two-Generator Theorem) -/

section SolidTorusAnnihilator
variable (R : Type*) [CommRing R] (q : Rˣ)

/-- `R`-linear evaluation `a ↦ solidTorusAct R q 1 a` from `TorusSkein R q` to `Polynomial R`. -/
noncomputable def solidTorusEvalOne : TorusSkein R q →ₗ[R] Polynomial R :=
  laurentRetract R ∘ₗ (laurentRightAct R q).flip (deltaY R)

/-- Definitional formula for `solidTorusEvalOne`. -/
theorem solidTorusEvalOne_def :
    solidTorusEvalOne R q = laurentRetract R ∘ₗ (laurentRightAct R q).flip (deltaY R) := by
  rfl

@[simp, grind =]
theorem solidTorusEvalOne_apply (a : TorusSkein R q) :
    solidTorusEvalOne R q a = solidTorusAct R q 1 a := by
  rw [solidTorusEvalOne_def, LinearMap.comp_apply, LinearMap.flip_apply, solidTorusAct_def,
    laurentEmbed_one, op_smul_laurent_def]

/-- Right annihilator of the empty-link class `1 : Polynomial R` under the solid-torus action of
`TorusSkein R q`. -/
noncomputable def solidTorusAnnihilator : Submodule R (TorusSkein R q) :=
  LinearMap.ker (solidTorusEvalOne R q)

/-- Definitional formula for `solidTorusAnnihilator`. -/
theorem solidTorusAnnihilator_def :
    solidTorusAnnihilator R q = LinearMap.ker (solidTorusEvalOne R q) := by
  rfl

@[simp, grind =]
theorem mem_solidTorusAnnihilator_iff (a : TorusSkein R q) :
    a ∈ solidTorusAnnihilator R q ↔ solidTorusAct R q 1 a = 0 := by
  rw [solidTorusAnnihilator_def, LinearMap.mem_ker, solidTorusEvalOne_apply]

/-- Equivalence between vanishing of `solidTorusAct R q 1 a` and vanishing on `deltaY R` in
`LaurentSkeinModule R`. -/
theorem mem_solidTorusAnnihilator_iff_laurent (a : TorusSkein R q) :
    a ∈ solidTorusAnnihilator R q ↔ MulOpposite.op a • deltaY R = 0 := by
  rw [mem_solidTorusAnnihilator_iff]
  constructor
  · intro h
    have := congrArg (laurentEmbed R q) h
    rwa [laurentEmbed_solidTorusAct, laurentEmbed_one, map_zero] at this
  · intro h
    rw [solidTorusAct_def, laurentEmbed_one, h, map_zero]

/-- Explicit solid-torus action of a curve generator `(r, t)_T` on a shifted Chebyshev polynomial
`S_{n - 1}` for any `n : ℤ`. -/
theorem solidTorusAct_chebyshev_S_curve (n r t : ℤ) :
    solidTorusAct R q (Polynomial.Chebyshev.S R (n - 1)) (TorusSkein.curve R q r t) =
      ((-1 : Rˣ) ^ r * q ^ (-r * (t + 2 * n))) • Polynomial.Chebyshev.S R (n + t - 1) +
        ((-1 : Rˣ) ^ r * q ^ (r * (-t + 2 * n))) • Polynomial.Chebyshev.S R (n - t - 1) := by
  rw [solidTorusAct_def, laurentEmbed_chebyshev_S, sub_add_cancel]
  have hact : MulOpposite.op (TorusSkein.curve R q r t) • (basisY R n - basisY R (-n)) =
      ((-1 : Rˣ) ^ r * q ^ (-r * (t + 2 * n))) • (basisY R (n + t) - basisY R (-(n + t))) +
        ((-1 : Rˣ) ^ r * q ^ (r * (-t + 2 * n))) • (basisY R (n - t) - basisY R (-(n - t))) := by
    rw [smul_sub, op_curve_smul_laurent, op_curve_smul_laurent, quantumTorusOp_basisY,
      quantumTorusOp_basisY, quantumTorusOp_basisY, quantumTorusOp_basisY]
    have hsign : ((-1 : Rˣ) ^ (-r) : Rˣ) = (-1 : Rˣ) ^ r := by
      rw [zpow_neg, ← inv_zpow, show (-1 : Rˣ)⁻¹ = -1 by ext; simp]
    rw [hsign, show -(-r) * (-t + 2 * -n) = -r * (t + 2 * n) by ring,
      show -(-r) * (-t + 2 * n) = r * (-t + 2 * n) by ring,
      show -r * (t + 2 * -n) = r * (-t + 2 * n) by ring,
      show -n + -t = -(n + t) by ring, show n + -t = n - t by ring,
      show -n + t = -(n - t) by ring, smul_sub, smul_sub]
    abel
  rw [hact, map_add, Units.smul_def, Units.smul_def, map_smul, map_smul,
    laurentRetract_sub_basisY, laurentRetract_sub_basisY, ← Units.smul_def, ← Units.smul_def]

/-- Meridian relator $(1, 0)_T + (q^2 + q^{-2}) \cdot 1 \in K_q(T^2)$. -/
noncomputable def meridianRelator : TorusSkein R q :=
  TorusSkein.meridian R q + (((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) • 1

/-- Definitional formula for `meridianRelator`. -/
theorem meridianRelator_def :
    meridianRelator R q =
      TorusSkein.meridian R q + (((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) • 1 := by
  rfl

/-- Twist relator $(1, 1)_T + q^{-3} (0, 1)_T \in K_q(T^2)$. -/
noncomputable def twistRelator : TorusSkein R q :=
  TorusSkein.curve R q 1 1 + ((q ^ (-3 : ℤ) : Rˣ) : R) • TorusSkein.longitude R q

/-- Definitional formula for `twistRelator`. -/
theorem twistRelator_def :
    twistRelator R q =
      TorusSkein.curve R q 1 1 + ((q ^ (-3 : ℤ) : Rˣ) : R) • TorusSkein.longitude R q := by
  rfl

/-- `solidTorusAnnihilator R q` is a right ideal of `TorusSkein R q`. -/
theorem solidTorusAnnihilator_mul_right {a : TorusSkein R q}
    (ha : a ∈ solidTorusAnnihilator R q) (b : TorusSkein R q) :
    a * b ∈ solidTorusAnnihilator R q := by
  rw [mem_solidTorusAnnihilator_iff] at ha ⊢
  rw [solidTorusAct_mul, ha, solidTorusAct_def, map_zero, smul_zero, map_zero]

/-- `meridianRelator R q` lies in `solidTorusAnnihilator R q`. -/
theorem meridianRelator_mem_solidTorusAnnihilator :
    meridianRelator R q ∈ solidTorusAnnihilator R q := by
  rw [mem_solidTorusAnnihilator_iff, meridianRelator_def, ← solidTorusEvalOne_apply, map_add,
    map_smul, solidTorusEvalOne_apply, solidTorusEvalOne_apply, solidTorusAct_one,
    TorusSkein.meridian_def]
  have h1 : (1 : Polynomial R) = Polynomial.Chebyshev.S R ((1 : ℤ) - 1) := by simp
  conv_lhs =>
    arg 1
    rw [h1]
  rw [solidTorusAct_chebyshev_S_curve]
  norm_num [Units.smul_def, add_smul]

/-- `twistRelator R q` lies in `solidTorusAnnihilator R q`. -/
theorem twistRelator_mem_solidTorusAnnihilator :
    twistRelator R q ∈ solidTorusAnnihilator R q := by
  rw [mem_solidTorusAnnihilator_iff, twistRelator_def, ← solidTorusEvalOne_apply, map_add,
    map_smul, solidTorusEvalOne_apply, solidTorusEvalOne_apply, TorusSkein.longitude_def]
  have h1 : (1 : Polynomial R) = Polynomial.Chebyshev.S R ((1 : ℤ) - 1) := by simp
  rw [h1, solidTorusAct_chebyshev_S_curve, solidTorusAct_chebyshev_S_curve]
  norm_num [Units.smul_def]

/-- Two-generator theorem: `solidTorusAnnihilator R q` is the right ideal of `TorusSkein R q`
generated by `meridianRelator R q` and `twistRelator R q`. -/
theorem solidTorusAnnihilator_eq_rightSpan_two :
    solidTorusAnnihilator R q =
      Submodule.span R
        ((Set.range fun b : TorusSkein R q ↦ meridianRelator R q * b) ∪
          (Set.range fun b : TorusSkein R q ↦ twistRelator R q * b)) := by
  set I : Submodule R (TorusSkein R q) :=
    Submodule.span R
      ((Set.range fun b : TorusSkein R q ↦ meridianRelator R q * b) ∪
        (Set.range fun b : TorusSkein R q ↦ twistRelator R q * b))
  have hI_le : I ≤ solidTorusAnnihilator R q := by
    rw [Submodule.span_le]
    rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · exact solidTorusAnnihilator_mul_right R q (meridianRelator_mem_solidTorusAnnihilator R q) b
    · exact solidTorusAnnihilator_mul_right R q (twistRelator_mem_solidTorusAnnihilator R q) b
  refine le_antisymm ?_ hI_le
  set W : Submodule R (TorusSkein R q) :=
    LinearMap.range (Polynomial.aeval (TorusSkein.longitude R q)).toLinearMap
  have hI_mul (x : TorusSkein R q) (hx : x ∈ I) (b : TorusSkein R q) : x * b ∈ I := by
    refine Submodule.span_induction ?_ (by rw [zero_mul]; exact zero_mem I)
      (fun u v _ _ hu hv ↦ by rw [add_mul]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem I c hu) hx
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [mul_assoc]; exact Submodule.subset_span (Set.mem_union_left _ ⟨a * b, rfl⟩)
    · rw [mul_assoc]; exact Submodule.subset_span (Set.mem_union_right _ ⟨a * b, rfl⟩)
  have hWI_mul_lon (x : TorusSkein R q) (hx : x ∈ W ⊔ I) :
      x * TorusSkein.longitude R q ∈ W ⊔ I := by
    rcases Submodule.mem_sup.mp hx with ⟨w, hw, y, hy, rfl⟩
    rw [add_mul]
    refine Submodule.add_mem_sup ?_ (hI_mul y hy _)
    rcases hw with ⟨f, rfl⟩
    refine ⟨f * X, ?_⟩
    simp [AlgHom.toLinearMap_apply]
  have h_one : (1 : TorusSkein R q) ∈ W ⊔ I :=
    Submodule.mem_sup_left ⟨1, by simp⟩
  have h_r0 (s : ℤ) : TorusSkein.curve R q 0 s ∈ W ⊔ I := by
    refine Submodule.mem_sup_left ⟨Polynomial.Chebyshev.C R s, ?_⟩
    change Polynomial.aeval (TorusSkein.longitude R q) (Polynomial.Chebyshev.C R s) =
      TorusSkein.curve R q 0 s
    rw [TorusSkein.longitude_def, TorusSkein.aeval_chebyshev_C_curve, mul_zero, mul_one]
  have h_r1_0 : TorusSkein.curve R q 1 0 ∈ W ⊔ I := by
    have hmem : meridianRelator R q ∈ I := by
      have hm : meridianRelator R q * 1 ∈ I :=
        Submodule.subset_span (Set.mem_union_left _ ⟨1, rfl⟩)
      simpa using hm
    have heq : TorusSkein.curve R q 1 0 =
        meridianRelator R q - (((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) • 1 := by
      rw [meridianRelator_def, TorusSkein.meridian_def, add_sub_cancel_right]
    rw [heq]
    exact sub_mem (Submodule.mem_sup_right hmem) (Submodule.smul_mem _ _ h_one)
  have h_r1_1 : TorusSkein.curve R q 1 1 ∈ W ⊔ I := by
    have hmem : twistRelator R q ∈ I := by
      have ht : twistRelator R q * 1 ∈ I :=
        Submodule.subset_span (Set.mem_union_right _ ⟨1, rfl⟩)
      simpa using ht
    have heq : TorusSkein.curve R q 1 1 =
        twistRelator R q - ((q ^ (-3 : ℤ) : Rˣ) : R) • TorusSkein.curve R q 0 1 := by
      rw [twistRelator_def, TorusSkein.longitude_def, add_sub_cancel_right]
    rw [heq]
    exact sub_mem (Submodule.mem_sup_right hmem) (Submodule.smul_mem _ _ (h_r0 1))
  have h_r1 (s : ℤ) : TorusSkein.curve R q 1 s ∈ W ⊔ I := by
    induction s using Polynomial.Chebyshev.induct with
    | zero => exact h_r1_0
    | one => exact h_r1_1
    | add_two k ih1 ih0 =>
      have hmul := hWI_mul_lon _ ih1
      rw [TorusSkein.longitude_def, TorusSkein.curve_mul_curve] at hmul
      have heq : TorusSkein.curve R q 1 ((k : ℤ) + 2) =
          (q⁻¹ : Rˣ) • ((q ^ (1 * 1 - 0 * ((k : ℤ) + 1)) : Rˣ) •
            TorusSkein.curve R q (1 + 0) ((k : ℤ) + 1 + 1) +
            (q ^ (-(1 * 1 - 0 * ((k : ℤ) + 1))) : Rˣ) •
              TorusSkein.curve R q (1 - 0) ((k : ℤ) + 1 - 1)) -
          (q ^ (-2 : ℤ) : Rˣ) • TorusSkein.curve R q 1 k := by
        simp only [mul_one, zero_mul, sub_zero, zpow_one, add_zero, add_sub_cancel_right,
          smul_add, smul_smul, inv_mul_cancel, one_smul]
        rw [show ((k : ℤ) + 1 + 1) = (k : ℤ) + 2 by ring,
          show (q⁻¹ : Rˣ) * q ^ (-1 : ℤ) = q ^ (-2 : ℤ) by
            rw [← zpow_neg_one, ← zpow_add]; norm_num,
          add_sub_cancel_right]
      rw [heq]
      exact sub_mem (Submodule.smul_mem _ _ hmul) (Submodule.smul_mem _ _ ih0)
    | neg_add_one k ih0 ih1 =>
      have hmul := hWI_mul_lon _ ih0
      rw [TorusSkein.longitude_def, TorusSkein.curve_mul_curve] at hmul
      have heq : TorusSkein.curve R q 1 (-(k : ℤ) - 1) =
          q • ((q ^ (1 * 1 - 0 * (-(k : ℤ))) : Rˣ) •
            TorusSkein.curve R q (1 + 0) (-(k : ℤ) + 1) +
            (q ^ (-(1 * 1 - 0 * (-(k : ℤ)))) : Rˣ) •
              TorusSkein.curve R q (1 - 0) (-(k : ℤ) - 1)) -
          (q ^ (2 : ℤ) : Rˣ) • TorusSkein.curve R q 1 (-(k : ℤ) + 1) := by
        simp only [mul_one, zero_mul, sub_zero, zpow_one, add_zero, smul_add, smul_smul,
          zpow_neg_one, mul_inv_cancel, one_smul]
        rw [show q * q = q ^ (2 : ℤ) by rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add, zpow_one],
          add_sub_cancel_left]
      rw [heq]
      exact sub_mem (Submodule.smul_mem _ _ hmul) (Submodule.smul_mem _ _ ih1)
  have h_all (r s : ℤ) : TorusSkein.curve R q r s ∈ W ⊔ I := by
    induction r using Polynomial.Chebyshev.induct with
    | zero => exact h_r0 s
    | one => exact h_r1 s
    | add_two k ih1 ih0 =>
      have hmr : meridianRelator R q * TorusSkein.curve R q ((k : ℤ) + 1) s ∈ I :=
        Submodule.subset_span (Set.mem_union_left _ ⟨TorusSkein.curve R q ((k : ℤ) + 1) s, rfl⟩)
      have hmul : TorusSkein.curve R q 1 0 * TorusSkein.curve R q ((k : ℤ) + 1) s ∈ W ⊔ I := by
        have heq : TorusSkein.curve R q 1 0 * TorusSkein.curve R q ((k : ℤ) + 1) s =
            meridianRelator R q * TorusSkein.curve R q ((k : ℤ) + 1) s -
              (((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) •
                TorusSkein.curve R q ((k : ℤ) + 1) s := by
          rw [meridianRelator_def, TorusSkein.meridian_def, add_mul, smul_mul_assoc, one_mul,
            add_sub_cancel_right]
        rw [heq]
        exact sub_mem (Submodule.mem_sup_right hmr) (Submodule.smul_mem _ _ ih1)
      rw [TorusSkein.curve_mul_curve] at hmul
      have hsub : TorusSkein.curve R q (1 - ((k : ℤ) + 1)) (0 - s) =
          TorusSkein.curve R q k s := by
        rw [← TorusSkein.curve_neg]; congr 1 <;> ring
      have heq : TorusSkein.curve R q ((k : ℤ) + 2) s =
          (q ^ (-s) : Rˣ) • ((q ^ (1 * s - ((k : ℤ) + 1) * 0) : Rˣ) •
            TorusSkein.curve R q (1 + ((k : ℤ) + 1)) (0 + s) +
            (q ^ (-(1 * s - ((k : ℤ) + 1) * 0)) : Rˣ) •
              TorusSkein.curve R q (1 - ((k : ℤ) + 1)) (0 - s)) -
          (q ^ (-2 * s) : Rˣ) • TorusSkein.curve R q k s := by
        rw [hsub]
        simp only [one_mul, mul_zero, sub_zero, zero_add, smul_add, smul_smul, ← zpow_add]
        rw [show -s + s = 0 by ring, zpow_zero, one_smul,
          show (1 : ℤ) + ((k : ℤ) + 1) = (k : ℤ) + 2 by ring,
          show -s + -s = -2 * s by ring, add_sub_cancel_right]
      rw [heq]
      exact sub_mem (Submodule.smul_mem _ _ hmul) (Submodule.smul_mem _ _ ih0)
    | neg_add_one k ih0 ih1 =>
      have hmr : meridianRelator R q * TorusSkein.curve R q (-(k : ℤ)) s ∈ I :=
        Submodule.subset_span (Set.mem_union_left _ ⟨TorusSkein.curve R q (-(k : ℤ)) s, rfl⟩)
      have hmul : TorusSkein.curve R q 1 0 * TorusSkein.curve R q (-(k : ℤ)) s ∈ W ⊔ I := by
        have heq : TorusSkein.curve R q 1 0 * TorusSkein.curve R q (-(k : ℤ)) s =
            meridianRelator R q * TorusSkein.curve R q (-(k : ℤ)) s -
              (((q ^ 2 : Rˣ) : R) + ((q ^ (-2 : ℤ) : Rˣ) : R)) •
                TorusSkein.curve R q (-(k : ℤ)) s := by
          rw [meridianRelator_def, TorusSkein.meridian_def, add_mul, smul_mul_assoc, one_mul,
            add_sub_cancel_right]
        rw [heq]
        exact sub_mem (Submodule.mem_sup_right hmr) (Submodule.smul_mem _ _ ih0)
      rw [TorusSkein.curve_mul_curve] at hmul
      have hsub : TorusSkein.curve R q (1 - (-(k : ℤ))) (0 - s) =
          TorusSkein.curve R q (-(k : ℤ) - 1) s := by
        rw [← TorusSkein.curve_neg]; congr 1 <;> ring
      have heq : TorusSkein.curve R q (-(k : ℤ) - 1) s =
          (q ^ s : Rˣ) • ((q ^ (1 * s - (-(k : ℤ)) * 0) : Rˣ) •
            TorusSkein.curve R q (1 + (-(k : ℤ))) (0 + s) +
            (q ^ (-(1 * s - (-(k : ℤ)) * 0)) : Rˣ) •
              TorusSkein.curve R q (1 - (-(k : ℤ))) (0 - s)) -
          (q ^ (2 * s) : Rˣ) • TorusSkein.curve R q (-(k : ℤ) + 1) s := by
        rw [hsub]
        simp only [one_mul, mul_zero, sub_zero, zero_add, smul_add, smul_smul, ← zpow_add]
        rw [show s + -s = 0 by ring, zpow_zero, one_smul,
          show (1 : ℤ) + (-(k : ℤ)) = -(k : ℤ) + 1 by ring,
          show s + s = 2 * s by ring, add_sub_cancel_left]
      rw [heq]
      exact sub_mem (Submodule.smul_mem _ _ hmul) (Submodule.smul_mem _ _ ih1)
  have htop : W ⊔ I = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hq : (W ⊔ I).mkQ x = 0 := by
      have hzero : (W ⊔ I).mkQ = 0 := by
        refine TorusSkein.linearMap_ext ?_ fun r s ↦ ?_
        · change (W ⊔ I).mkQ 1 = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact h_one
        · change (W ⊔ I).mkQ (TorusSkein.curve R q r s) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact h_all r s
      rw [hzero, LinearMap.zero_apply]
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  intro x hx
  have hxWI : x ∈ W ⊔ I := by rw [htop]; trivial
  rcases Submodule.mem_sup.mp hxWI with ⟨_, ⟨f, rfl⟩, y, hy, rfl⟩
  have h0 : solidTorusAct R q 1 (Polynomial.aeval (TorusSkein.longitude R q) f + y) = 0 :=
    (mem_solidTorusAnnihilator_iff R q _).mp hx
  have hy0 : solidTorusAct R q 1 y = 0 := (mem_solidTorusAnnihilator_iff R q y).mp (hI_le hy)
  rw [← solidTorusEvalOne_apply, map_add, solidTorusEvalOne_apply, solidTorusEvalOne_apply,
    solidTorusAct_one_aeval_longitude, hy0, add_zero] at h0
  rw [h0, map_zero, zero_add]
  exact hy

end SolidTorusAnnihilator

end KnotTheory
