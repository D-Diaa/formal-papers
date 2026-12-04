/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Odd Riemann Theta Functions and the $A_{N-1}^{(1)}$ Elliptic Dynamical $R$-Matrix

This module develops the abstract algebraic interface `EllipticDynamicalRMatrix.IsOddRiemannTheta`
for odd functions satisfying Riemann's three-term theta addition identity over an arbitrary
commutative ring, derives the Weierstrass square identity and the characteristic-free four-term
Fay identity over arbitrary fields, and constructs the Jimbo--Miwa--Okado / Konno $A_{N-1}^{(1)}$
elliptic dynamical $R$-matrix $\overline{R}(u, s)$ together with its Boltzmann weights, leg-swap
and braid forms, Kronecker matrix-unit expansion, ice rule, weight conservation, translation
invariance, evaluation at $u = 0$, transpose-negation symmetry, and unitarity.

## Main declarations

* `EllipticDynamicalRMatrix.IsOddRiemannTheta`: typeclass for odd functions vanishing at $0$ and
  satisfying Riemann's three-term addition identity, with `isOddRiemannTheta_iff`,
  `IsOddRiemannTheta.weierstrass_sq`, `IsOddRiemannTheta.fay`, and scaling/dilation closure
  `IsOddRiemannTheta.const_mul_comp_mul`.
* `EllipticDynamicalRMatrix.instIsOddRiemannThetaId`,
  `EllipticDynamicalRMatrix.isOddRiemannTheta_real_sin`,
  `EllipticDynamicalRMatrix.isOddRiemannTheta_complex_sin`,
  `EllipticDynamicalRMatrix.not_isOddRiemannTheta_const_one`,
  `EllipticDynamicalRMatrix.not_isOddRiemannTheta_cube`: positive (rational/Yangian and
  trigonometric) and negative witnesses on nontrivial carriers.
* `EllipticDynamicalRMatrix.rCoeffB`, `EllipticDynamicalRMatrix.rCoeffBBar`,
  `EllipticDynamicalRMatrix.rCoeffC`, `EllipticDynamicalRMatrix.rCoeffCBar`: Boltzmann weights
  $b(u, t)$, $\bar{b}(u)$, $c(u, t)$, and $\bar{c}(u, t)$ with negation symmetries, $u = 0$
  evaluations, and scalar unitarity identities.
* `EllipticDynamicalRMatrix.flipMatrix`, `EllipticDynamicalRMatrix.swapLeg`: the tensor-factor
  permutation matrix $P$ and leg-swap involution $M \mapsto M^{(21)} = P M P$.
* `EllipticDynamicalRMatrix.rMatrixBar`, `EllipticDynamicalRMatrix.rMatrixBar21`,
  `EllipticDynamicalRMatrix.rMatrixBarCheck`: the normalized elliptic dynamical $R$-matrix
  $\overline{R}(u, s)$, its leg-swapped companion $\overline{R}^{(21)}(u, s)$, and its braid form
  $\check{R}(u, s) = P \overline{R}(u, s)$.
* `EllipticDynamicalRMatrix.rMatrixBar_eq_sum_kronecker`,
  `EllipticDynamicalRMatrix.rMatrixBar_ice_rule`,
  `EllipticDynamicalRMatrix.rMatrixBar_weight_conservation`,
  `EllipticDynamicalRMatrix.rMatrixBar_comm_diagonal_weight`,
  `EllipticDynamicalRMatrix.rMatrixBar_add_const`, `EllipticDynamicalRMatrix.rMatrixBar_zero`,
  `EllipticDynamicalRMatrix.rMatrixBarCheck_zero`, `EllipticDynamicalRMatrix.rMatrixBar_transpose`,
  `EllipticDynamicalRMatrix.rMatrixBar_unitarity`,
  `EllipticDynamicalRMatrix.rMatrixBarCheck_unitarity`: core algebraic properties of
  $\overline{R}(u, s)$ and $\check{R}(u, s)$.
-/

@[expose] public section

open scoped BigOperators Kronecker Matrix

namespace EllipticDynamicalRMatrix

/-! ### 1. Odd Riemann theta functions -/

section OddRiemannTheta

/-- An odd function $\theta : K \to K$ vanishing at $0$ and satisfying Riemann's three-term
theta addition identity over a commutative ring $K$. -/
class IsOddRiemannTheta {K : Type*} [CommRing K] (θ : K → K) : Prop where
  /-- Oddness $\theta(-u) = -\theta(u)$. -/
  neg : ∀ u, θ (-u) = -θ u
  /-- Vanishing at the origin $\theta(0) = 0$. -/
  zero : θ 0 = 0
  /-- Riemann's three-term theta addition identity. -/
  riemann : ∀ u v w z,
    θ (u + v) * θ (u - v) * θ (w + z) * θ (w - z) =
      θ (u + w) * θ (u - w) * θ (v + z) * θ (v - z) -
        θ (u + z) * θ (u - z) * θ (v + w) * θ (v - w)

section CommRingTheta

variable {K : Type*} [CommRing K]

@[simp, grind =]
theorem isOddRiemannTheta_iff (θ : K → K) :
    IsOddRiemannTheta θ ↔
      (∀ u, θ (-u) = -θ u) ∧ θ 0 = 0 ∧
        ∀ u v w z,
          θ (u + v) * θ (u - v) * θ (w + z) * θ (w - z) =
            θ (u + w) * θ (u - w) * θ (v + z) * θ (v - z) -
              θ (u + z) * θ (u - z) * θ (v + w) * θ (v - w) :=
  ⟨fun h ↦ ⟨h.neg, h.zero, h.riemann⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Oddness projection $\theta(-u) = -\theta(u)$ for an `IsOddRiemannTheta` function. -/
theorem IsOddRiemannTheta.map_neg (θ : K → K) [hθ : IsOddRiemannTheta θ] (u : K) :
    θ (-u) = -θ u :=
  hθ.neg u

/-- Origin vanishing $\theta(0) = 0$ for an `IsOddRiemannTheta` function. -/
theorem IsOddRiemannTheta.map_zero (θ : K → K) [hθ : IsOddRiemannTheta θ] :
    θ 0 = 0 :=
  hθ.zero

/-- Antisymmetry $\theta(u - v) = -\theta(v - u)$ of an `IsOddRiemannTheta` function. -/
theorem IsOddRiemannTheta.map_sub_swap (θ : K → K) [hθ : IsOddRiemannTheta θ] (u v : K) :
    θ (u - v) = -θ (v - u) := by
  rw [← neg_sub v u, hθ.neg]

/-- Weierstrass three-term square identity obtained from Riemann's addition identity at $z = 0$:
$\theta(u + v)\,\theta(u - v)\,\theta(w)^2 =
\theta(u + w)\,\theta(u - w)\,\theta(v)^2 - \theta(u)^2\,\theta(v + w)\,\theta(v - w)$. -/
theorem IsOddRiemannTheta.weierstrass_sq (θ : K → K) [hθ : IsOddRiemannTheta θ] (u v w : K) :
    θ (u + v) * θ (u - v) * θ w ^ 2 =
      θ (u + w) * θ (u - w) * θ v ^ 2 - θ u ^ 2 * θ (v + w) * θ (v - w) := by
  have h := hθ.riemann u v w 0
  simp only [add_zero, sub_zero] at h
  linear_combination h

/-- Closure of `IsOddRiemannTheta` under scalar multiplication and argument dilation
$u \mapsto c\,\theta(a u)$. -/
theorem IsOddRiemannTheta.const_mul_comp_mul {θ : K → K} [hθ : IsOddRiemannTheta θ] (c a : K) :
    IsOddRiemannTheta (fun u ↦ c * θ (a * u)) where
  neg u := by rw [mul_neg, hθ.neg, mul_neg]
  zero := by rw [mul_zero, hθ.zero, mul_zero]
  riemann u v w z := by
    have h := hθ.riemann (a * u) (a * v) (a * w) (a * z)
    simp only [← mul_add, ← mul_sub] at h
    linear_combination c ^ 4 * h

/-- Rational (Yangian) witness: the identity function on any commutative ring satisfies
`IsOddRiemannTheta`. -/
instance instIsOddRiemannThetaId : IsOddRiemannTheta (id : K → K) where
  neg _ := rfl
  zero := rfl
  riemann u v w z := by
    dsimp only [id]
    ring

end CommRingTheta

section FieldTheta

variable {K : Type*} [Field K]

/-- In characteristic $2$, Riemann's addition identity implies the three-term linear-product
relation $\theta(x)\,\theta(y + z) = \theta(x + y)\,\theta(z) + \theta(x + z)\,\theta(y)$. -/
private theorem IsOddRiemannTheta.fay_charTwo_aux (θ : K → K) [hθ : IsOddRiemannTheta θ]
    (h2 : (2 : K) = 0) (x y z : K) :
    θ x * θ (y + z) = θ (x + y) * θ z + θ (x + z) * θ y := by
  have hneg : ∀ a : K, -a = a := fun a ↦ by
    have h : a + a = 0 := by linear_combination a * h2
    exact neg_eq_of_add_eq_zero_right h
  have hsub : ∀ a b : K, a - b = a + b := fun a b ↦ by rw [sub_eq_add_neg, hneg]
  have hr := hθ.riemann x 0 y z
  simp only [add_zero, zero_add, hsub] at hr
  have hsq : (θ x * θ (y + z) - (θ (x + y) * θ z + θ (x + z) * θ y)) ^ 2 = 0 := by
    have hchar : ∀ a b : K, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
      linear_combination a * b * h2
    rw [hsub, hchar, hchar]
    have hneg_sq : -(θ (x + z) * θ (x + z) * θ y * θ y) =
        θ (x + z) * θ (x + z) * θ y * θ y := hneg _
    linear_combination hr - hneg_sq + θ (x + y) ^ 2 * θ z ^ 2 * h2
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Universal four-term Fay addition identity over an arbitrary field $K$ (including characteristic
$2$):
$\theta(a + b)\,\theta(c)\,\theta(d + a)\,\theta(c + d + b) =
\theta(b)\,\theta(d)\,\theta(c - a)\,\theta(c + d + a + b) +
\theta(a)\,\theta(c + d)\,\theta(c + b)\,\theta(d + a + b)$. -/
theorem IsOddRiemannTheta.fay (θ : K → K) [hθ : IsOddRiemannTheta θ] (a b c d : K) :
    θ (a + b) * θ c * θ (d + a) * θ (c + d + b) =
      θ b * θ d * θ (c - a) * θ (c + d + a + b) +
        θ a * θ (c + d) * θ (c + b) * θ (d + a + b) := by
  by_cases h2 : (2 : K) = 0
  · have hneg : ∀ x : K, -x = x := fun x ↦ by
      have h : x + x = 0 := by linear_combination x * h2
      exact neg_eq_of_add_eq_zero_right h
    have hsub : ∀ x y : K, x - y = x + y := fun x y ↦ by rw [sub_eq_add_neg, hneg]
    have hpair1 : θ (a + b) * θ c = θ b * θ (c + a) + θ a * θ (c + b) := by
      have h1 := IsOddRiemannTheta.fay_charTwo_aux θ h2 c a b
      linear_combination h1
    have hpair2 : θ (d + a) * θ (c + d + b) =
        θ d * θ (c + d + a + b) + θ a * θ (c + b) := by
      have ha := IsOddRiemannTheta.fay_charTwo_aux θ h2 (d + a) d (c + b)
      have e1 : d + a + d = a := by linear_combination d * h2
      have e2 : d + a + (c + b) = c + d + a + b := by ring
      have e3 : d + (c + b) = c + d + b := by ring
      rw [e1, e2, e3] at ha
      linear_combination ha
    have hpair3 : θ (d + a) * θ (c + d + b) =
        θ (c + d) * θ (d + a + b) + θ (c + a) * θ b := by
      have he := IsOddRiemannTheta.fay_charTwo_aux θ h2 (d + a) b (c + d)
      have m2 : d + a + (c + d) = c + a := by linear_combination d * h2
      have m3 : b + (c + d) = c + d + b := by ring
      rw [m2, m3] at he
      linear_combination he
    rw [hsub c a]
    have hmul : (θ (a + b) * θ c) * (θ (d + a) * θ (c + d + b)) =
        (θ b * θ (c + a)) * (θ d * θ (c + d + a + b) + θ a * θ (c + b)) +
          (θ a * θ (c + b)) * (θ (c + d) * θ (d + a + b) + θ (c + a) * θ b) := by
      calc
        (θ (a + b) * θ c) * (θ (d + a) * θ (c + d + b))
          = (θ b * θ (c + a)) * (θ (d + a) * θ (c + d + b)) +
              (θ a * θ (c + b)) * (θ (d + a) * θ (c + d + b)) := by rw [hpair1, add_mul]
        _ = (θ b * θ (c + a)) * (θ d * θ (c + d + a + b) + θ a * θ (c + b)) +
              (θ a * θ (c + b)) * (θ (c + d) * θ (d + a + b) + θ (c + a) * θ b) := by
            congr 1
            · rw [hpair2]
            · rw [hpair3]
    linear_combination hmul + (θ a * θ b * θ (c + a) * θ (c + b)) * h2
  · let u : K := (a + b + c) / 2
    let v : K := (a + b - c) / 2
    let w : K := (c + 2 * d + a + b) / 2
    let z : K := (c + b - a) / 2
    have h := hθ.riemann u v w z
    have e1 : u + v = a + b := by dsimp [u, v]; field_simp [h2]; ring
    have e2 : u - v = c := by dsimp [u, v]; field_simp [h2]; ring
    have e3 : w + z = c + d + b := by dsimp [w, z]; field_simp [h2]; ring
    have e4 : w - z = d + a := by dsimp [w, z]; field_simp [h2]; ring
    have e5 : u + w = c + d + a + b := by dsimp [u, w]; field_simp [h2]; ring
    have e6 : u - w = -d := by dsimp [u, w]; field_simp [h2]; ring
    have e7 : v + z = b := by dsimp [v, z]; field_simp [h2]; ring
    have e8 : v - z = -(c - a) := by dsimp [v, z]; field_simp [h2]; ring
    have e9 : u + z = c + b := by dsimp [u, z]; field_simp [h2]; ring
    have e10 : u - z = a := by dsimp [u, z]; field_simp [h2]; ring
    have e11 : v + w = d + a + b := by dsimp [v, w]; field_simp [h2]; ring
    have e12 : v - w = -(c + d) := by dsimp [v, w]; field_simp [h2]; ring
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
      hθ.neg d, hθ.neg (c - a), hθ.neg (c + d)] at h
    linear_combination h

end FieldTheta

section Witnesses

/-- Real trigonometric witness: `Real.sin` satisfies `IsOddRiemannTheta`. -/
theorem isOddRiemannTheta_real_sin : IsOddRiemannTheta Real.sin where
  neg := Real.sin_neg
  zero := Real.sin_zero
  riemann u v w z := by
    have hmul : ∀ x y : ℝ, Real.sin (x + y) * Real.sin (x - y) =
        Real.sin x ^ 2 - Real.sin y ^ 2 := fun x y ↦ by
      rw [Real.sin_add, Real.sin_sub]
      have hx := Real.sin_sq_add_cos_sq x
      have hy := Real.sin_sq_add_cos_sq y
      linear_combination Real.sin x ^ 2 * hy - Real.sin y ^ 2 * hx
    rw [mul_assoc (Real.sin (u + v) * Real.sin (u - v)),
      mul_assoc (Real.sin (u + w) * Real.sin (u - w)),
      mul_assoc (Real.sin (u + z) * Real.sin (u - z)),
      hmul u v, hmul w z, hmul u w, hmul v z, hmul u z, hmul v w]
    ring

/-- Complex trigonometric witness: `Complex.sin` satisfies `IsOddRiemannTheta`. -/
theorem isOddRiemannTheta_complex_sin : IsOddRiemannTheta Complex.sin where
  neg := Complex.sin_neg
  zero := Complex.sin_zero
  riemann u v w z := by
    have hmul : ∀ x y : ℂ, Complex.sin (x + y) * Complex.sin (x - y) =
        Complex.sin x ^ 2 - Complex.sin y ^ 2 := fun x y ↦ by
      rw [Complex.sin_add, Complex.sin_sub]
      have hx := Complex.sin_sq_add_cos_sq x
      have hy := Complex.sin_sq_add_cos_sq y
      linear_combination Complex.sin x ^ 2 * hy - Complex.sin y ^ 2 * hx
    rw [mul_assoc (Complex.sin (u + v) * Complex.sin (u - v)),
      mul_assoc (Complex.sin (u + w) * Complex.sin (u - w)),
      mul_assoc (Complex.sin (u + z) * Complex.sin (u - z)),
      hmul u v, hmul w z, hmul u w, hmul v z, hmul u z, hmul v w]
    ring

/-- Negative witness on $\mathbb{Q}$: the constant function $1$ does not satisfy
`IsOddRiemannTheta`. -/
theorem not_isOddRiemannTheta_const_one : ¬ IsOddRiemannTheta (fun _ : ℚ ↦ (1 : ℚ)) := by
  intro h
  have h0 : (1 : ℚ) = 0 := h.zero
  norm_num at h0

/-- Negative witness on $\mathbb{Q}$: the odd function $u \mapsto u^3$ vanishes at $0$ and is odd,
but violates Riemann's three-term addition identity. -/
theorem not_isOddRiemannTheta_cube : ¬ IsOddRiemannTheta (fun u : ℚ ↦ u ^ 3) := by
  intro h
  have hr := h.riemann 3 2 1 0
  norm_num at hr

end Witnesses

end OddRiemannTheta

/-! ### 2. Boltzmann weights of the $A_{N-1}^{(1)}$ elliptic dynamical $R$-matrix -/

section BoltzmannWeights

variable {K : Type*} [Field K]

/-- Diagonal Boltzmann weight
$b(u, t) = \frac{\theta(t + 1)\,\theta(t - 1)\,\theta(u)}{\theta(t)^2\,\theta(u + 1)}$. -/
def rCoeffB (θ : K → K) (u t : K) : K :=
  θ (t + 1) * θ (t - 1) * θ u / (θ t ^ 2 * θ (u + 1))

/-- Companion diagonal Boltzmann weight $\bar{b}(u) = \frac{\theta(u)}{\theta(u + 1)}$. -/
def rCoeffBBar (θ : K → K) (u : K) : K :=
  θ u / θ (u + 1)

/-- Off-diagonal Boltzmann weight
$c(u, t) = \frac{\theta(1)\,\theta(t + u)}{\theta(t)\,\theta(u + 1)}$. -/
def rCoeffC (θ : K → K) (u t : K) : K :=
  θ 1 * θ (t + u) / (θ t * θ (u + 1))

/-- Companion off-diagonal Boltzmann weight
$\bar{c}(u, t) = \frac{\theta(1)\,\theta(t - u)}{\theta(t)\,\theta(u + 1)}$. -/
def rCoeffCBar (θ : K → K) (u t : K) : K :=
  θ 1 * θ (t - u) / (θ t * θ (u + 1))

theorem rCoeffB_def (θ : K → K) (u t : K) :
    rCoeffB θ u t = θ (t + 1) * θ (t - 1) * θ u / (θ t ^ 2 * θ (u + 1)) := rfl

theorem rCoeffBBar_def (θ : K → K) (u : K) :
    rCoeffBBar θ u = θ u / θ (u + 1) := rfl

theorem rCoeffC_def (θ : K → K) (u t : K) :
    rCoeffC θ u t = θ 1 * θ (t + u) / (θ t * θ (u + 1)) := rfl

theorem rCoeffCBar_def (θ : K → K) (u t : K) :
    rCoeffCBar θ u t = θ 1 * θ (t - u) / (θ t * θ (u + 1)) := rfl

theorem rCoeffC_zero_left {θ : K → K} {t : K} (h1 : θ 1 ≠ 0) (ht : θ t ≠ 0) :
    rCoeffC θ 0 t = 1 := by
  simp only [rCoeffC_def, add_zero, zero_add]
  field_simp [h1, ht]

theorem rCoeffCBar_zero_left {θ : K → K} {t : K} (h1 : θ 1 ≠ 0) (ht : θ t ≠ 0) :
    rCoeffCBar θ 0 t = 1 := by
  simp only [rCoeffCBar_def, sub_zero, zero_add]
  field_simp [h1, ht]

section WeightProperties

variable {θ : K → K} [hθ : IsOddRiemannTheta θ]

/-- Evenness $b(u, -t) = b(u, t)$ in the dynamical parameter $t$. -/
@[simp, grind =]
theorem rCoeffB_neg_right (u t : K) : rCoeffB θ u (-t) = rCoeffB θ u t := by
  simp only [rCoeffB_def]
  have e1 : -t + 1 = -(t - 1) := by ring
  have e2 : -t - 1 = -(t + 1) := by ring
  rw [e1, e2, hθ.neg, hθ.neg, hθ.neg]
  ring

/-- Negation duality $c(u, -t) = \bar{c}(u, t)$ in the dynamical parameter $t$. -/
@[simp, grind =]
theorem rCoeffC_neg_right (u t : K) : rCoeffC θ u (-t) = rCoeffCBar θ u t := by
  simp only [rCoeffC_def, rCoeffCBar_def]
  have e1 : -t + u = -(t - u) := by ring
  rw [e1, hθ.neg, hθ.neg]
  ring

/-- Negation duality $\bar{c}(u, -t) = c(u, t)$ in the dynamical parameter $t$. -/
@[simp, grind =]
theorem rCoeffCBar_neg_right (u t : K) : rCoeffCBar θ u (-t) = rCoeffC θ u t := by
  simp only [rCoeffCBar_def, rCoeffC_def]
  have e1 : -t - u = -(t + u) := by ring
  rw [e1, hθ.neg, hθ.neg]
  ring

@[simp, grind =]
theorem rCoeffB_zero_left (t : K) : rCoeffB θ 0 t = 0 := by
  simp [rCoeffB_def, hθ.zero]

@[simp, grind =]
theorem rCoeffBBar_zero : rCoeffBBar θ 0 = 0 := by
  simp [rCoeffBBar_def, hθ.zero]

/-- First scalar diagonal unitarity identity
$b(u, t)\,\bar{b}(-u) + c(u, t)\,c(-u, t) = 1$. -/
theorem rCoeffB_mul_rCoeffBBar_neg_add_rCoeffC_mul_neg {u t : K}
    (hu_pos : θ (u + 1) ≠ 0) (hu_neg : θ (1 - u) ≠ 0) (ht : θ t ≠ 0) :
    rCoeffB θ u t * rCoeffBBar θ (-u) + rCoeffC θ u t * rCoeffC θ (-u) t = 1 := by
  simp only [rCoeffB_def, rCoeffBBar_def, rCoeffC_def, hθ.neg]
  have e1 : -u + 1 = 1 - u := by ring
  have e2 : t + -u = t - u := by ring
  rw [e1, e2]
  have hw := IsOddRiemannTheta.weierstrass_sq θ t u 1
  have e3 : u - 1 = -(1 - u) := by ring
  rw [e3, hθ.neg] at hw
  field_simp [hu_pos, hu_neg, ht]
  linear_combination hw

/-- Second scalar diagonal unitarity identity
$\bar{b}(u)\,b(-u, t) + \bar{c}(u, t)\,\bar{c}(-u, t) = 1$. -/
theorem rCoeffBBar_mul_rCoeffB_neg_add_rCoeffCBar_mul_neg {u t : K}
    (hu_pos : θ (u + 1) ≠ 0) (hu_neg : θ (1 - u) ≠ 0) (ht : θ t ≠ 0) :
    rCoeffBBar θ u * rCoeffB θ (-u) t + rCoeffCBar θ u t * rCoeffCBar θ (-u) t = 1 := by
  simp only [rCoeffB_def, rCoeffBBar_def, rCoeffCBar_def, hθ.neg]
  have e1 : -u + 1 = 1 - u := by ring
  have e2 : t - -u = t + u := by ring
  rw [e1, e2]
  have hw := IsOddRiemannTheta.weierstrass_sq θ t u 1
  have e3 : u - 1 = -(1 - u) := by ring
  rw [e3, hθ.neg] at hw
  field_simp [hu_pos, hu_neg, ht]
  linear_combination hw

/-- First scalar off-diagonal unitarity cancellation
$b(u, t)\,\bar{c}(-u, t) + c(u, t)\,b(-u, t) = 0$. -/
theorem rCoeffB_mul_rCoeffCBar_neg_add_rCoeffC_mul_rCoeffB_neg (u t : K) :
    rCoeffB θ u t * rCoeffCBar θ (-u) t + rCoeffC θ u t * rCoeffB θ (-u) t = 0 := by
  simp only [rCoeffB_def, rCoeffC_def, rCoeffCBar_def, hθ.neg]
  have e1 : t - -u = t + u := by ring
  rw [e1]
  ring

/-- Second scalar off-diagonal unitarity cancellation
$\bar{c}(u, t)\,\bar{b}(-u) + \bar{b}(u)\,c(-u, t) = 0$. -/
theorem rCoeffCBar_mul_rCoeffBBar_neg_add_rCoeffBBar_mul_rCoeffC_neg (u t : K) :
    rCoeffCBar θ u t * rCoeffBBar θ (-u) + rCoeffBBar θ u * rCoeffC θ (-u) t = 0 := by
  simp only [rCoeffBBar_def, rCoeffC_def, rCoeffCBar_def, hθ.neg]
  have e1 : t + -u = t - u := by ring
  rw [e1]
  ring

end WeightProperties

end BoltzmannWeights

/-! ### 3. Permutation matrix, leg swap, and the elliptic dynamical $R$-matrix -/

section MatrixOperators

section SwapLegBasic

variable {K : Type*}

/-- Leg-swap involution $M^{(21)}$ on $K^N \otimes K^N$, exchanging the two tensor factors on
both rows and columns. -/
def swapLeg {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p q ↦ M p.swap q.swap

theorem swapLeg_def {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    swapLeg M = Matrix.of fun p q ↦ M p.swap q.swap := rfl

@[simp, grind =]
theorem swapLeg_apply {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N) :
    swapLeg M p q = M p.swap q.swap := rfl

@[simp, grind =]
theorem swapLeg_swapLeg {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    swapLeg (swapLeg M) = M := by
  ext p q
  simp [swapLeg_apply]

@[simp, grind =]
theorem swapLeg_transpose {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    swapLeg Mᵀ = (swapLeg M)ᵀ := by
  ext p q
  simp [swapLeg_apply]

end SwapLegBasic

section SemiringOps

variable {K : Type*} [Semiring K]

/-- Tensor-factor permutation matrix $P$ on $K^N \otimes K^N$, with entries
$P_{(i, j), (k, l)} = \delta_{i, l}\,\delta_{j, k}$. -/
def flipMatrix (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p q ↦ if p = q.swap then 1 else 0

theorem flipMatrix_def (N : ℕ) :
    (flipMatrix N : Matrix (Fin N × Fin N) (Fin N × Fin N) K) =
      Matrix.of fun p q ↦ if p = q.swap then 1 else 0 := rfl

@[simp, grind =]
theorem flipMatrix_apply (N : ℕ) (p q : Fin N × Fin N) :
    (flipMatrix N : Matrix (Fin N × Fin N) (Fin N × Fin N) K) p q =
      if p = q.swap then 1 else 0 := rfl

/-- Left multiplication by `flipMatrix N` swaps the row tensor indices. -/
@[simp, grind =]
theorem flipMatrix_mul_apply {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N) :
    ((flipMatrix N : Matrix (Fin N × Fin N) (Fin N × Fin N) K) * M) p q = M p.swap q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p.swap]
  · simp [flipMatrix_apply]
  · intro r _ hr
    have hne : p ≠ r.swap := fun h ↦ hr (by rw [h, Prod.swap_swap])
    simp [flipMatrix_apply, hne]
  · intro hp; exact (hp (Finset.mem_univ _)).elim

/-- Right multiplication by `flipMatrix N` swaps the column tensor indices. -/
@[simp, grind =]
theorem mul_flipMatrix_apply {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N) :
    (M * (flipMatrix N : Matrix (Fin N × Fin N) (Fin N × Fin N) K)) p q = M p q.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single q.swap]
  · simp [flipMatrix_apply]
  · intro r _ hr
    simp [flipMatrix_apply, hr]
  · intro hq; exact (hq (Finset.mem_univ _)).elim

/-- Involutivity $P^2 = I$ of `flipMatrix N`. -/
@[simp, grind =]
theorem flipMatrix_mul_self (N : ℕ) :
    (flipMatrix N : Matrix (Fin N × Fin N) (Fin N × Fin N) K) * flipMatrix N = 1 := by
  ext p q
  rw [flipMatrix_mul_apply, flipMatrix_apply, Matrix.one_apply]
  simp [Prod.swap_injective.eq_iff]

/-- Symmetry $P^{\mathsf{T}} = P$ of `flipMatrix N`. -/
@[simp, grind =]
theorem flipMatrix_transpose (N : ℕ) :
    (flipMatrix N : Matrix (Fin N × Fin N) (Fin N × Fin N) K)ᵀ = flipMatrix N := by
  ext p q
  simp only [Matrix.transpose_apply, flipMatrix_apply]
  have h : q = p.swap ↔ p = q.swap := ⟨fun h ↦ by rw [h, Prod.swap_swap],
    fun h ↦ by rw [h, Prod.swap_swap]⟩
  simp [h]

@[simp, grind =]
theorem swapLeg_one (N : ℕ) :
    swapLeg (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) = 1 := by
  ext p q
  simp only [swapLeg_apply, Matrix.one_apply]
  simp [Prod.swap_injective.eq_iff]

theorem swapLeg_eq_flipMatrix_mul_mul_flipMatrix {N : ℕ}
    (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    swapLeg M = flipMatrix N * M * flipMatrix N := by
  ext p q
  rw [swapLeg_apply, mul_flipMatrix_apply, flipMatrix_mul_apply]

theorem swapLeg_mul {N : ℕ} (A B : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    swapLeg (A * B) = swapLeg A * swapLeg B := by
  simp only [swapLeg_eq_flipMatrix_mul_mul_flipMatrix, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (flipMatrix N) (flipMatrix N), flipMatrix_mul_self, Matrix.one_mul]

@[simp, grind =]
theorem swapLeg_smul {N : ℕ} (c : K) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    swapLeg (c • M) = c • swapLeg M := by
  ext p q
  simp [swapLeg_apply]

end SemiringOps

section RMatrixBar

variable {K : Type*} [Field K]

/-- Normalized Jimbo--Miwa--Okado / Konno $A_{N-1}^{(1)}$ elliptic dynamical $R$-matrix
$\overline{R}(u, s)$ on $K^N \otimes K^N$:
* diagonal $(j, j), (j, j) \mapsto 1$,
* for $j_1 < j_2$: $(j_1, j_2), (j_1, j_2) \mapsto b(u, s_{j_1} - s_{j_2})$,
  $(j_2, j_1), (j_2, j_1) \mapsto \bar{b}(u)$,
  $(j_1, j_2), (j_2, j_1) \mapsto c(u, s_{j_1} - s_{j_2})$,
  $(j_2, j_1), (j_1, j_2) \mapsto \bar{c}(u, s_{j_1} - s_{j_2})$,
* $0$ otherwise. -/
def rMatrixBar (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p q ↦
    if p = q then
      if p.1 = p.2 then 1
      else if p.1 < p.2 then rCoeffB θ u (s p.1 - s p.2)
      else rCoeffBBar θ u
    else if p = q.swap then
      if p.1 < p.2 then rCoeffC θ u (s p.1 - s p.2)
      else rCoeffCBar θ u (s p.2 - s p.1)
    else 0

theorem rMatrixBar_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rMatrixBar θ N u s = Matrix.of fun p q ↦
      if p = q then
        if p.1 = p.2 then 1
        else if p.1 < p.2 then rCoeffB θ u (s p.1 - s p.2)
        else rCoeffBBar θ u
      else if p = q.swap then
        if p.1 < p.2 then rCoeffC θ u (s p.1 - s p.2)
        else rCoeffCBar θ u (s p.2 - s p.1)
      else 0 := rfl

@[simp, grind =]
theorem rMatrixBar_apply_diag_same (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) (j : Fin N) :
    rMatrixBar θ N u s (j, j) (j, j) = 1 := by
  simp [rMatrixBar_def]

@[simp, grind =]
theorem rMatrixBar_apply_diag_lt (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    {j₁ j₂ : Fin N} (h : j₁ < j₂) :
    rMatrixBar θ N u s (j₁, j₂) (j₁, j₂) = rCoeffB θ u (s j₁ - s j₂) := by
  simp [rMatrixBar_def, ne_of_lt h, h]

@[simp, grind =]
theorem rMatrixBar_apply_diag_gt (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    {j₁ j₂ : Fin N} (h : j₂ < j₁) :
    rMatrixBar θ N u s (j₁, j₂) (j₁, j₂) = rCoeffBBar θ u := by
  simp [rMatrixBar_def, ne_of_gt h, not_lt_of_gt h]

@[simp, grind =]
theorem rMatrixBar_apply_swap_lt (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    {j₁ j₂ : Fin N} (h : j₁ < j₂) :
    rMatrixBar θ N u s (j₁, j₂) (j₂, j₁) = rCoeffC θ u (s j₁ - s j₂) := by
  have hne : (j₁, j₂) ≠ (j₂, j₁) := fun heq ↦ ne_of_lt h (congrArg Prod.fst heq)
  simp [rMatrixBar_def, hne, h]

@[simp, grind =]
theorem rMatrixBar_apply_swap_gt (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    {j₁ j₂ : Fin N} (h : j₂ < j₁) :
    rMatrixBar θ N u s (j₁, j₂) (j₂, j₁) = rCoeffCBar θ u (s j₂ - s j₁) := by
  have hne : (j₁, j₂) ≠ (j₂, j₁) := fun heq ↦ ne_of_gt h (congrArg Prod.fst heq)
  simp [rMatrixBar_def, hne, not_lt_of_gt h]

theorem rMatrixBar_apply_eq_zero (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    {p q : Fin N × Fin N} (h1 : p ≠ q) (h2 : p ≠ q.swap) :
    rMatrixBar θ N u s p q = 0 := by
  simp [rMatrixBar_def, h1, h2]

/-- Leg-swapped elliptic dynamical $R$-matrix $\overline{R}^{(21)}(u, s) =
P\,\overline{R}(u, s)\,P$. -/
def rMatrixBar21 (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  swapLeg (rMatrixBar θ N u s)

theorem rMatrixBar21_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rMatrixBar21 θ N u s = swapLeg (rMatrixBar θ N u s) := rfl

@[simp, grind =]
theorem rMatrixBar21_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N) :
    rMatrixBar21 θ N u s p q = rMatrixBar θ N u s p.swap q.swap := rfl

/-- Check/braid form $\check{R}(u, s) = P\,\overline{R}(u, s)$ of the elliptic dynamical
$R$-matrix. -/
def rMatrixBarCheck (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  flipMatrix N * rMatrixBar θ N u s

theorem rMatrixBarCheck_def (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rMatrixBarCheck θ N u s = flipMatrix N * rMatrixBar θ N u s := rfl

@[simp, grind =]
theorem rMatrixBarCheck_apply (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (p q : Fin N × Fin N) :
    rMatrixBarCheck θ N u s p q = rMatrixBar θ N u s p.swap q :=
  flipMatrix_mul_apply (rMatrixBar θ N u s) p q

/-- Helper for evaluating a filtered sum over ordered pairs $p_1 < p_2$ against a product of
Kronecker deltas. -/
private theorem sum_filter_lt_prod_ite {N : ℕ} (f : Fin N × Fin N → K)
    (P Q : Fin N × Fin N → Prop) [DecidablePred P] [DecidablePred Q]
    (C : Prop) [Decidable C] (x y : Fin N)
    (h : ∀ p, (P p ∧ Q p) ↔ (C ∧ p = (x, y))) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      f p * ((if P p then (1 : K) else 0) * (if Q p then 1 else 0))) =
      if C ∧ x < y then f (x, y) else 0 := by
  have hterm : ∀ p : Fin N × Fin N,
      f p * ((if P p then (1 : K) else 0) * (if Q p then 1 else 0)) =
        if C ∧ p = (x, y) then f p else 0 := fun p ↦ by
    by_cases hp : P p ∧ Q p
    · rw [ite_eq_left hp.1, ite_eq_left hp.2, ite_eq_left ((h p).mp hp), mul_one, mul_one]
    · rw [ite_eq_right (mt (h p).mpr hp)]
      by_cases h1 : P p
      · rw [ite_eq_right (fun h2 ↦ hp ⟨h1, h2⟩), mul_zero, mul_zero]
      · rw [ite_eq_right h1, zero_mul, mul_zero]
  simp_rw [hterm]
  by_cases hC : C ∧ x < y
  · rw [ite_eq_left hC, Finset.sum_eq_single (x, y)]
    · rw [ite_eq_left ⟨hC.1, rfl⟩]
    · intro p _ hp; rw [ite_eq_right (fun hc ↦ hp hc.2)]
    · intro hmem; exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC.2⟩)).elim
  · rw [ite_eq_right hC]
    refine Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun hc ↦ hC ⟨hc.1, ?_⟩
    have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rwa [hc.2] at hplt

/-- Kronecker matrix-unit expansion of $\overline{R}(u, s)$ into diagonal projectors
$E_{j, j} \otimes E_{j, j}$ and $2 \times 2$ Boltzmann blocks over ordered pairs $j_1 < j_2$. -/
theorem rMatrixBar_eq_sum_kronecker (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    rMatrixBar θ N u s =
      (∑ j : Fin N, Matrix.single j j (1 : K) ⊗ₖ Matrix.single j j (1 : K)) +
        ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          (rCoeffB θ u (s p.1 - s p.2) •
              (Matrix.single p.1 p.1 (1 : K) ⊗ₖ Matrix.single p.2 p.2 (1 : K)) +
            rCoeffBBar θ u •
              (Matrix.single p.2 p.2 (1 : K) ⊗ₖ Matrix.single p.1 p.1 (1 : K)) +
            rCoeffC θ u (s p.1 - s p.2) •
              (Matrix.single p.1 p.2 (1 : K) ⊗ₖ Matrix.single p.2 p.1 (1 : K)) +
            rCoeffCBar θ u (s p.1 - s p.2) •
              (Matrix.single p.2 p.1 (1 : K) ⊗ₖ Matrix.single p.1 p.2 (1 : K))) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.single, Matrix.of_apply, smul_eq_mul, Finset.sum_add_distrib]
  have h1 : (∑ x : Fin N, (if x = i ∧ x = k then (1 : K) else 0) *
      (if x = j ∧ x = l then 1 else 0)) =
      if (i, j) = (k, l) ∧ i = j then 1 else 0 := by
    by_cases hij : (i, j) = (k, l) ∧ i = j
    · rcases hij with ⟨heq, rfl⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hi; exact (hi (Finset.mem_univ _)).elim
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x = i ∧ x = k
      · have hy : ¬ (x = j ∧ x = l) := fun hy ↦ hij
          ⟨Prod.ext (hx.1.symm.trans hx.2) (hy.1.symm.trans hy.2), hx.1.symm.trans hy.1⟩
        rw [ite_eq_right hy, mul_zero]
      · rw [ite_eq_right hx, zero_mul]
  have h2 := sum_filter_lt_prod_ite (fun p : Fin N × Fin N ↦ rCoeffB θ u (s p.1 - s p.2))
    (fun p ↦ p.1 = i ∧ p.1 = k) (fun p ↦ p.2 = j ∧ p.2 = l) ((i, j) = (k, l)) i j fun p ↦
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Prod.ext (h1.symm.trans h2) (h3.symm.trans h4), Prod.ext h1 h3⟩,
      fun ⟨heq, hp⟩ ↦ by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [hp]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
  have h3 := sum_filter_lt_prod_ite (fun _ : Fin N × Fin N ↦ rCoeffBBar θ u)
    (fun p ↦ p.2 = i ∧ p.2 = k) (fun p ↦ p.1 = j ∧ p.1 = l) ((i, j) = (k, l)) j i fun p ↦
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Prod.ext (h1.symm.trans h2) (h3.symm.trans h4), Prod.ext h3 h1⟩,
      fun ⟨heq, hp⟩ ↦ by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [hp]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
  have h4 := sum_filter_lt_prod_ite (fun p : Fin N × Fin N ↦ rCoeffC θ u (s p.1 - s p.2))
    (fun p ↦ p.1 = i ∧ p.2 = k) (fun p ↦ p.2 = j ∧ p.1 = l) ((i, j) = (l, k)) i j fun p ↦
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Prod.ext (h1.symm.trans h4) (h3.symm.trans h2), Prod.ext h1 h3⟩,
      fun ⟨heq, hp⟩ ↦ by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [hp]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
  have h5 := sum_filter_lt_prod_ite (fun p : Fin N × Fin N ↦ rCoeffCBar θ u (s p.1 - s p.2))
    (fun p ↦ p.2 = i ∧ p.1 = k) (fun p ↦ p.1 = j ∧ p.2 = l) ((i, j) = (l, k)) j i fun p ↦
    ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨Prod.ext (h1.symm.trans h4) (h3.symm.trans h2), Prod.ext h3 h1⟩,
      fun ⟨heq, hp⟩ ↦ by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [hp]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
  rw [h1, h2, h3, h4, h5]
  by_cases hdiag : (i, j) = (k, l)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hsw : (i, j) ≠ (j, i) := fun heq ↦ ne_of_lt hlt (congrArg Prod.fst heq)
      simp [rMatrixBar_apply_diag_lt _ _ _ _ hlt, hlt, ne_of_lt hlt, not_lt_of_gt hlt, hsw]
    · simp
    · have hsw : (i, j) ≠ (j, i) := fun heq ↦ ne_of_gt hgt (congrArg Prod.fst heq)
      simp [rMatrixBar_apply_diag_gt _ _ _ _ hgt, hgt, ne_of_gt hgt, not_lt_of_gt hgt, hsw]
  · by_cases hsw : (i, j) = (l, k)
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [rMatrixBar_apply_swap_lt _ _ _ _ hlt, hdiag, hlt, not_lt_of_gt hlt]
      · exact (hdiag rfl).elim
      · simp [rMatrixBar_apply_swap_gt _ _ _ _ hgt, hdiag, hgt, not_lt_of_gt hgt]
    · simp [rMatrixBar_apply_eq_zero _ _ _ _ hdiag hsw, hdiag, hsw]

/-- Ice rule (support conservation) for $\overline{R}(u, s)$: every nonzero entry satisfies
$(i, j) = (k, l)$ or $(i, j) = (l, k)$. -/
theorem rMatrixBar_ice_rule {θ : K → K} {N : ℕ} {u : K} {s : Fin N → K}
    {i j k l : Fin N} (h : rMatrixBar θ N u s (i, j) (k, l) ≠ 0) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  by_contra hcon
  push Not at hcon
  have h1 : (i, j) ≠ (k, l) := fun heq ↦
    hcon.1 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  have h2 : (i, j) ≠ (k, l).swap := fun heq ↦
    hcon.2 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  exact h (rMatrixBar_apply_eq_zero θ N u s h1 h2)

/-- Weight conservation for $\overline{R}(u, s)$: every nonzero entry preserves additive
weights $\beta_i + \beta_j = \beta_k + \beta_l$ for any weight vector $\beta : \mathrm{Fin}\,N
\to K$. -/
theorem rMatrixBar_weight_conservation {θ : K → K} {N : ℕ} {u : K} {s : Fin N → K}
    {i j k l : Fin N} (h : rMatrixBar θ N u s (i, j) (k, l) ≠ 0) (β : Fin N → K) :
    β i + β j = β k + β l := by
  rcases rMatrixBar_ice_rule h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

/-- Matrix commutator form of weight conservation:
$[\overline{R}(u, s), \mathrm{diag}(\beta_i + \beta_j)] = 0$. -/
theorem rMatrixBar_comm_diagonal_weight (θ : K → K) (N : ℕ) (u : K) (s β : Fin N → K) :
    rMatrixBar θ N u s * Matrix.diagonal (fun p : Fin N × Fin N ↦ β p.1 + β p.2) =
      Matrix.diagonal (fun p : Fin N × Fin N ↦ β p.1 + β p.2) * rMatrixBar θ N u s := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : rMatrixBar θ N u s (i, j) (k, l) = 0
  · simp [h0]
  · rw [rMatrixBar_weight_conservation h0 β, mul_comm]

/-- Translation invariance $\overline{R}(u, s + c\,\mathbf{1}) = \overline{R}(u, s)$ under
uniform shifts of the dynamical coordinates. -/
@[simp]
theorem rMatrixBar_add_const (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) (c : K) :
    rMatrixBar θ N u (fun j ↦ s j + c) = rMatrixBar θ N u s := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [rMatrixBar_def, Matrix.of_apply, add_sub_add_right_eq_sub]

section OddRMatrixBar

variable {θ : K → K} [IsOddRiemannTheta θ]

/-- Initial condition $\overline{R}(0, s) = P$ at $u = 0$ away from zeros of $\theta(1)$ and
$\theta(s_a - s_b)$ ($a < b$). -/
theorem rMatrixBar_zero {N : ℕ} {s : Fin N → K}
    (h1 : θ 1 ≠ 0) (hs : ∀ a b : Fin N, a < b → θ (s a - s b) ≠ 0) :
    rMatrixBar θ N 0 s = flipMatrix N := by
  ext ⟨i, j⟩ ⟨k, l⟩
  by_cases hdiag : (i, j) = (k, l)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hsw : (i, j) ≠ (j, i) := fun heq ↦ ne_of_lt hlt (congrArg Prod.fst heq)
      simp [rMatrixBar_apply_diag_lt _ _ _ _ hlt, flipMatrix_apply, hsw]
    · simp
    · have hsw : (i, j) ≠ (j, i) := fun heq ↦ ne_of_gt hgt (congrArg Prod.fst heq)
      simp [rMatrixBar_apply_diag_gt _ _ _ _ hgt, flipMatrix_apply, hsw]
  · by_cases hsw : (i, j) = (k, l).swap
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [rMatrixBar_apply_swap_lt _ _ _ _ hlt, rCoeffC_zero_left h1 (hs i j hlt)]
      · exact (hdiag rfl).elim
      · simp [rMatrixBar_apply_swap_gt _ _ _ _ hgt, rCoeffCBar_zero_left h1 (hs j i hgt)]
    · rw [rMatrixBar_apply_eq_zero _ _ _ _ hdiag hsw, flipMatrix_apply, ite_eq_right hsw]

/-- Braid initial condition $\check{R}(0, s) = I$ at $u = 0$. -/
theorem rMatrixBarCheck_zero {N : ℕ} {s : Fin N → K}
    (h1 : θ 1 ≠ 0) (hs : ∀ a b : Fin N, a < b → θ (s a - s b) ≠ 0) :
    rMatrixBarCheck θ N 0 s = 1 := by
  rw [rMatrixBarCheck_def, rMatrixBar_zero h1 hs, flipMatrix_mul_self]

/-- Transpose-negation symmetry $\overline{R}(u, s)^{\mathsf{T}} = \overline{R}(u, -s)$ holding
unconditionally for all $u, s$. -/
theorem rMatrixBar_transpose (N : ℕ) (u : K) (s : Fin N → K) :
    (rMatrixBar θ N u s)ᵀ = rMatrixBar θ N u (-s) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.transpose_apply]
  by_cases hdiag : (i, j) = (k, l)
  · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [rMatrixBar_apply_diag_lt _ _ _ _ hlt, rMatrixBar_apply_diag_lt _ _ _ _ hlt]
      have e : (-s) i - (-s) j = -(s i - s j) := by simp; ring
      rw [e, rCoeffB_neg_right]
    · simp
    · simp [rMatrixBar_apply_diag_gt _ _ _ _ hgt]
  · by_cases hsw : (i, j) = (k, l).swap
    · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rw [rMatrixBar_apply_swap_gt _ _ _ _ hlt, rMatrixBar_apply_swap_lt _ _ _ _ hlt]
        have e : (-s) i - (-s) j = -(s i - s j) := by simp; ring
        rw [e, rCoeffC_neg_right]
      · exact (hdiag rfl).elim
      · rw [rMatrixBar_apply_swap_lt _ _ _ _ hgt, rMatrixBar_apply_swap_gt _ _ _ _ hgt]
        have e : (-s) j - (-s) i = -(s j - s i) := by simp; ring
        rw [e, rCoeffCBar_neg_right]
    · have hdiag' : (k, l) ≠ (i, j) := fun h ↦ hdiag h.symm
      have hsw' : (k, l) ≠ (i, j).swap := fun h ↦ hsw (by rw [h, Prod.swap_swap])
      rw [rMatrixBar_apply_eq_zero _ _ _ _ hdiag' hsw',
        rMatrixBar_apply_eq_zero _ _ _ _ hdiag hsw]

/-- Unitarity $\overline{R}(u, s)\,\overline{R}^{(21)}(-u, s) = I$ away from zeros of
$\theta(u + 1)$, $\theta(1 - u)$, and $\theta(s_a - s_b)$ ($a < b$). -/
theorem rMatrixBar_unitarity {N : ℕ} {u : K} {s : Fin N → K}
    (hu_pos : θ (u + 1) ≠ 0) (hu_neg : θ (1 - u) ≠ 0)
    (hs : ∀ a b : Fin N, a < b → θ (s a - s b) ≠ 0) :
    rMatrixBar θ N u s * rMatrixBar21 θ N (-u) s = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hij_ne : (i, j) ≠ (j, i) := fun h ↦ ne_of_lt hlt (congrArg Prod.fst h)
    rw [Finset.sum_eq_add (i, j) (j, i) hij_ne]
    · simp only [rMatrixBar21_apply, Prod.swap_prod_mk]
      by_cases hdiag : (i, j) = (k, l)
      · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
        simp only [↓reduceIte, rMatrixBar_apply_diag_lt _ _ _ _ hlt,
          rMatrixBar_apply_diag_gt _ _ _ _ hlt, rMatrixBar_apply_swap_lt _ _ _ _ hlt]
        exact rCoeffB_mul_rCoeffBBar_neg_add_rCoeffC_mul_neg hu_pos hu_neg (hs i j hlt)
      · rw [ite_eq_right hdiag]
        by_cases hsw : (i, j) = (l, k)
        · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
          simp only [rMatrixBar_apply_diag_lt _ _ _ _ hlt,
            rMatrixBar_apply_swap_gt _ _ _ _ hlt, rMatrixBar_apply_swap_lt _ _ _ _ hlt]
          exact rCoeffB_mul_rCoeffCBar_neg_add_rCoeffC_mul_rCoeffB_neg u (s i - s j)
        · have h1 : (j, i) ≠ (l, k) := fun h ↦ hdiag (by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          have h2 : (j, i) ≠ (l, k).swap := fun h ↦ hsw (by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          have h3 : (i, j) ≠ (l, k) := hsw
          have h4 : (i, j) ≠ (l, k).swap := hdiag
          rw [rMatrixBar_apply_eq_zero _ _ _ _ h1 h2, rMatrixBar_apply_eq_zero _ _ _ _ h3 h4]
          ring
    · intro p _ hp
      have h2 : (i, j) ≠ p.swap := fun h ↦ hp.2 (by rw [← Prod.swap_swap p, ← h]; rfl)
      rw [rMatrixBar_apply_eq_zero _ _ _ _ (Ne.symm hp.1) h2, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [Finset.sum_eq_single (i, i)]
    · simp only [rMatrixBar_apply_diag_same, one_mul, rMatrixBar21_apply, Prod.swap_prod_mk]
      by_cases h : (i, i) = (k, l)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have h1 : (i, i) ≠ (l, k) := fun heq ↦ h (by
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl)
        rw [ite_eq_right h, rMatrixBar_apply_eq_zero _ _ _ _ h1 h]
    · intro p _ hp
      have h2 : (i, i) ≠ p.swap := fun h ↦ hp (by rw [← Prod.swap_swap p, ← h]; rfl)
      rw [rMatrixBar_apply_eq_zero _ _ _ _ (Ne.symm hp) h2, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · have hij_ne : (i, j) ≠ (j, i) := fun h ↦ ne_of_gt hgt (congrArg Prod.fst h)
    rw [Finset.sum_eq_add (i, j) (j, i) hij_ne]
    · simp only [rMatrixBar21_apply, Prod.swap_prod_mk]
      by_cases hdiag : (i, j) = (k, l)
      · rcases Prod.mk.inj hdiag with ⟨rfl, rfl⟩
        simp only [↓reduceIte, rMatrixBar_apply_diag_gt _ _ _ _ hgt,
          rMatrixBar_apply_diag_lt _ _ _ _ hgt, rMatrixBar_apply_swap_gt _ _ _ _ hgt]
        exact rCoeffBBar_mul_rCoeffB_neg_add_rCoeffCBar_mul_neg hu_pos hu_neg (hs j i hgt)
      · rw [ite_eq_right hdiag]
        by_cases hsw : (i, j) = (l, k)
        · rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
          simp only [rMatrixBar_apply_diag_gt _ _ _ _ hgt,
            rMatrixBar_apply_swap_lt _ _ _ _ hgt, rMatrixBar_apply_swap_gt _ _ _ _ hgt]
          rw [add_comm]
          exact rCoeffCBar_mul_rCoeffBBar_neg_add_rCoeffBBar_mul_rCoeffC_neg u (s j - s i)
        · have h1 : (j, i) ≠ (l, k) := fun h ↦ hdiag (by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          have h2 : (j, i) ≠ (l, k).swap := fun h ↦ hsw (by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          have h3 : (i, j) ≠ (l, k) := hsw
          have h4 : (i, j) ≠ (l, k).swap := hdiag
          rw [rMatrixBar_apply_eq_zero _ _ _ _ h1 h2, rMatrixBar_apply_eq_zero _ _ _ _ h3 h4]
          ring
    · intro p _ hp
      have h2 : (i, j) ≠ p.swap := fun h ↦ hp.2 (by rw [← Prod.swap_swap p, ← h]; rfl)
      rw [rMatrixBar_apply_eq_zero _ _ _ _ (Ne.symm hp.1) h2, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Braid-form unitarity $\check{R}(u, s)\,\check{R}(-u, s) = I$. -/
theorem rMatrixBarCheck_unitarity {N : ℕ} {u : K} {s : Fin N → K}
    (hu_pos : θ (u + 1) ≠ 0) (hu_neg : θ (1 - u) ≠ 0)
    (hs : ∀ a b : Fin N, a < b → θ (s a - s b) ≠ 0) :
    rMatrixBarCheck θ N u s * rMatrixBarCheck θ N (-u) s = 1 := by
  have hu := rMatrixBar_unitarity (θ := θ) hu_pos hu_neg hs
  rw [rMatrixBar21_def, swapLeg_eq_flipMatrix_mul_mul_flipMatrix] at hu
  calc
    rMatrixBarCheck θ N u s * rMatrixBarCheck θ N (-u) s
      = flipMatrix N * rMatrixBar θ N u s * (flipMatrix N * rMatrixBar θ N (-u) s) := by
          simp only [rMatrixBarCheck_def]
    _ = flipMatrix N * (rMatrixBar θ N u s * (flipMatrix N * rMatrixBar θ N (-u) s *
          flipMatrix N)) * flipMatrix N := by
          simp only [Matrix.mul_assoc, flipMatrix_mul_self, Matrix.mul_one]
    _ = flipMatrix N * 1 * flipMatrix N := by rw [hu]
    _ = 1 := by rw [Matrix.mul_one, flipMatrix_mul_self]

end OddRMatrixBar

end RMatrixBar

end MatrixOperators

end EllipticDynamicalRMatrix
