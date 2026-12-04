module

public import PaperLib.NumericalAnalysis.Approximation.BivariateTaylor
public import PaperLib.NumericalAnalysis.Approximation.LagrangeHermiteError
public import PaperLib.NumericalAnalysis.IntervalArithmetic.Box2D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Tensor-Product Biquadratic Lagrange Interpolation and Error Bounds

Reusable bivariate approximation theory on `NumericalAnalysis.Box2D` for the nine-node
tensor-product biquadratic Lagrange interpolant `NumericalAnalysis.biquadLagrange2D`, establishing
its separable cardinal basis expansion, coordinate symmetry, unconditional smoothness, nine-node
grid interpolation, polynomial reproduction, exact centered degree-`(2, 2)` Taylor decomposition,
and the uniform remainder and partial-derivative error bounds of Mößner and Reif (2009), formalized
under standard Lean axioms.

## Main declarations

- `NumericalAnalysis.biquadLagrange2D`, `NumericalAnalysis.biquadLagrange2D_eq_basis_sum`,
  `NumericalAnalysis.biquadLagrange2D_comm`, `NumericalAnalysis.contDiff_biquadLagrange2D`,
  `NumericalAnalysis.continuous_biquadLagrange2D`, `NumericalAnalysis.biquadLagrange2D_mid`,
  `NumericalAnalysis.biquadLagrange2D_eq_of_mem_grid`,
  `NumericalAnalysis.biquadLagrange2D_of_rad_eq_zero`,
  `NumericalAnalysis.biquadLagrange2D_mul_quadratic_eq`,
  `NumericalAnalysis.partialDeriv2D_biquadLagrange2D_eq_basis_sum`,
  `NumericalAnalysis.partialDeriv2D_biquadLagrange2D_eq_zero`,
  `NumericalAnalysis.biquadLagrange2D_eq_centered_expansion`.
- `NumericalAnalysis.lagrangeOmega`, `NumericalAnalysis.lagrangeOmega_nonneg`,
  `NumericalAnalysis.lagrangeOmega_zero`, `NumericalAnalysis.abs_sub_biquadLagrange2D_le`,
  `NumericalAnalysis.abs_sub_biquadLagrange2D_le_of_isSquare`.
- `NumericalAnalysis.biquadLagrangeDerivConst`, `NumericalAnalysis.biquadLagrangeDerivConst_pos`,
  `NumericalAnalysis.abs_partialDeriv2D_sub_biquadLagrange2D_le`,
  `NumericalAnalysis.abs_partialDeriv2D_sub_biquadLagrange2D_le_of_isSquare`.
- `NumericalAnalysis.biquadLagrange2D_biquad_exact_unitBox`,
  `NumericalAnalysis.biquadLagrange2D_sharp_sum_cubes_unitBox`,
  `NumericalAnalysis.biquadLagrange2D_mixed_cubes_unitBox`.
-/

public section

open scoped ContDiff Topology

namespace NumericalAnalysis

noncomputable section

/-! ### Part 1: Tensor-product biquadratic Lagrange interpolant (`biquadLagrange2D`) -/

/-- Nine-node tensor-product biquadratic Lagrange interpolant of `f : ℝ × ℝ → ℝ` on `B : Box2D`
at `p : ℝ × ℝ`, interpolating on `{B.x.lo, B.x.mid, B.x.hi} × {B.y.lo, B.y.mid, B.y.hi}`. -/
def biquadLagrange2D (f : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) : ℝ :=
  quadLagrange1D (fun x ↦ quadLagrange1D (fun y ↦ f (x, y)) B.y p.2) B.x p.1

theorem biquadLagrange2D_def (f : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    biquadLagrange2D f B p =
      quadLagrange1D (fun x ↦ quadLagrange1D (fun y ↦ f (x, y)) B.y p.2) B.x p.1 := by rfl

/-- Nine-term separable cardinal basis expansion of `biquadLagrange2D` on any `B : Box2D`. -/
theorem biquadLagrange2D_eq_basis_sum (f : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    biquadLagrange2D f B p =
      f (B.x.lo, B.y.lo) * (quadLagrangeBasis0 B.x p.1 * quadLagrangeBasis0 B.y p.2) +
      f (B.x.lo, B.y.mid) * (quadLagrangeBasis0 B.x p.1 * quadLagrangeBasis1 B.y p.2) +
      f (B.x.lo, B.y.hi) * (quadLagrangeBasis0 B.x p.1 * quadLagrangeBasis2 B.y p.2) +
      f (B.x.mid, B.y.lo) * (quadLagrangeBasis1 B.x p.1 * quadLagrangeBasis0 B.y p.2) +
      f (B.x.mid, B.y.mid) * (quadLagrangeBasis1 B.x p.1 * quadLagrangeBasis1 B.y p.2) +
      f (B.x.mid, B.y.hi) * (quadLagrangeBasis1 B.x p.1 * quadLagrangeBasis2 B.y p.2) +
      f (B.x.hi, B.y.lo) * (quadLagrangeBasis2 B.x p.1 * quadLagrangeBasis0 B.y p.2) +
      f (B.x.hi, B.y.mid) * (quadLagrangeBasis2 B.x p.1 * quadLagrangeBasis1 B.y p.2) +
      f (B.x.hi, B.y.hi) * (quadLagrangeBasis2 B.x p.1 * quadLagrangeBasis2 B.y p.2) := by
  rw [biquadLagrange2D_def, quadLagrange1D_eq_basis_sum, quadLagrange1D_eq_basis_sum,
    quadLagrange1D_eq_basis_sum, quadLagrange1D_eq_basis_sum]
  ring

/-- Tensor-product commutation: interpolating first in `x` and then in `y` agrees identically with
`biquadLagrange2D f B p` for every function `f` and every box `B`. -/
theorem biquadLagrange2D_comm (f : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    quadLagrange1D (fun y ↦ quadLagrange1D (fun x ↦ f (x, y)) B.x p.1) B.y p.2 =
      biquadLagrange2D f B p := by
  rw [biquadLagrange2D_eq_basis_sum, quadLagrange1D_eq_basis_sum, quadLagrange1D_eq_basis_sum,
    quadLagrange1D_eq_basis_sum, quadLagrange1D_eq_basis_sum]
  ring

/-- Constant reproduction of `biquadLagrange2D` on any `B : Box2D`. -/
theorem biquadLagrange2D_const (c : ℝ) (B : Box2D) (p : ℝ × ℝ) :
    biquadLagrange2D (fun _ ↦ c) B p = c := by
  rw [biquadLagrange2D_def]; simp only [quadLagrange1D_const]

/-- Additivity of `biquadLagrange2D` in the interpolated function. -/
theorem biquadLagrange2D_add (f₁ f₂ : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    biquadLagrange2D (fun q ↦ f₁ q + f₂ q) B p =
      biquadLagrange2D f₁ B p + biquadLagrange2D f₂ B p := by
  rw [biquadLagrange2D_eq_basis_sum, biquadLagrange2D_eq_basis_sum, biquadLagrange2D_eq_basis_sum]
  ring

/-- Subtractivity of `biquadLagrange2D` in the interpolated function. -/
theorem biquadLagrange2D_sub (f₁ f₂ : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    biquadLagrange2D (fun q ↦ f₁ q - f₂ q) B p =
      biquadLagrange2D f₁ B p - biquadLagrange2D f₂ B p := by
  rw [biquadLagrange2D_eq_basis_sum, biquadLagrange2D_eq_basis_sum, biquadLagrange2D_eq_basis_sum]
  ring

/-- Homogeneous scalar linearity of `biquadLagrange2D` in the interpolated function. -/
theorem biquadLagrange2D_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    biquadLagrange2D (fun q ↦ c * f q) B p = c * biquadLagrange2D f B p := by
  rw [biquadLagrange2D_eq_basis_sum, biquadLagrange2D_eq_basis_sum]; ring

private lemma contDiff_sep_basis (c : ℝ) {bx by_ : ℝ → ℝ} {m : ℕ∞ω}
    (hbx : ContDiff ℝ m bx) (hby : ContDiff ℝ m by_) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ c * (bx p.1 * by_ p.2)) :=
  contDiff_const.mul ((hbx.comp contDiff_fst).mul (hby.comp contDiff_snd))

/-- Unconditional `C^m` smoothness of `biquadLagrange2D f B` on `ℝ × ℝ` for every `f` and `B`. -/
theorem contDiff_biquadLagrange2D (f : ℝ × ℝ → ℝ) (B : Box2D) {m : ℕ∞ω} :
    ContDiff ℝ m (biquadLagrange2D f B) := by
  rw [funext (biquadLagrange2D_eq_basis_sum f B)]
  have hx0 := contDiff_quadLagrangeBasis0 B.x (n := m)
  have hx1 := contDiff_quadLagrangeBasis1 B.x (n := m)
  have hx2 := contDiff_quadLagrangeBasis2 B.x (n := m)
  have hy0 := contDiff_quadLagrangeBasis0 B.y (n := m)
  have hy1 := contDiff_quadLagrangeBasis1 B.y (n := m)
  have hy2 := contDiff_quadLagrangeBasis2 B.y (n := m)
  exact ((((((((contDiff_sep_basis _ hx0 hy0).add (contDiff_sep_basis _ hx0 hy1)).add
    (contDiff_sep_basis _ hx0 hy2)).add (contDiff_sep_basis _ hx1 hy0)).add
    (contDiff_sep_basis _ hx1 hy1)).add (contDiff_sep_basis _ hx1 hy2)).add
    (contDiff_sep_basis _ hx2 hy0)).add (contDiff_sep_basis _ hx2 hy1)).add
    (contDiff_sep_basis _ hx2 hy2)

/-- Continuity of `biquadLagrange2D f B` on `ℝ × ℝ` for every `f` and `B`. -/
theorem continuous_biquadLagrange2D (f : ℝ × ℝ → ℝ) (B : Box2D) :
    Continuous (biquadLagrange2D f B) :=
  (contDiff_biquadLagrange2D f B (m := (0 : ℕ))).continuous

/-- Exact nodal interpolation of `biquadLagrange2D` at all nine tensor-product grid points
`{B.x.lo, B.x.mid, B.x.hi} × {B.y.lo, B.y.mid, B.y.hi}` for every `B : Box2D`. -/
theorem biquadLagrange2D_eq_of_mem_grid (f : ℝ × ℝ → ℝ) (B : Box2D) {p : ℝ × ℝ}
    (hx : p.1 = B.x.lo ∨ p.1 = B.x.mid ∨ p.1 = B.x.hi)
    (hy : p.2 = B.y.lo ∨ p.2 = B.y.mid ∨ p.2 = B.y.hi) :
    biquadLagrange2D f B p = f p := by
  rcases p with ⟨px, py⟩
  dsimp only at hx hy
  rw [biquadLagrange2D_def]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp [quadLagrange1D_lo, quadLagrange1D_mid, quadLagrange1D_hi]

/-- Nodal interpolation of `biquadLagrange2D` at the box midpoint `B.mid`. -/
@[simp] theorem biquadLagrange2D_mid (f : ℝ × ℝ → ℝ) (B : Box2D) :
    biquadLagrange2D f B B.mid = f B.mid :=
  biquadLagrange2D_eq_of_mem_grid f B (Or.inr (Or.inl B.mid_fst)) (Or.inr (Or.inl B.mid_snd))

/-- On a degenerate point-box (`B.x.rad = 0` and `B.y.rad = 0`), `biquadLagrange2D f B` reduces to
the constant function `f B.mid`. -/
theorem biquadLagrange2D_of_rad_eq_zero {B : Box2D} (hx : B.x.rad = 0) (hy : B.y.rad = 0)
    (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    biquadLagrange2D f B p = f B.mid := by
  simp only [biquadLagrange2D_def, quadLagrange1D_def, hx, hy, ↓reduceIte, ← B.mid_def]

/-- Exact reproduction of separable biquadratic products
`(c₀ + c₁ x + c₂ x^2) * (d₀ + d₁ y + d₂ y^2)` when `0 < B.x.rad` and `0 < B.y.rad`. -/
theorem biquadLagrange2D_mul_quadratic_eq {B : Box2D} (hx : 0 < B.x.rad) (hy : 0 < B.y.rad)
    (c₀ c₁ c₂ d₀ d₁ d₂ : ℝ) (p : ℝ × ℝ) :
    biquadLagrange2D (fun q ↦ (c₀ + c₁ * q.1 + c₂ * q.1 ^ 2) * (d₀ + d₁ * q.2 + d₂ * q.2 ^ 2))
      B p = (c₀ + c₁ * p.1 + c₂ * p.1 ^ 2) * (d₀ + d₁ * p.2 + d₂ * p.2 ^ 2) := by
  rw [biquadLagrange2D_def]
  have inner_eq : (fun x ↦ quadLagrange1D
      (fun y ↦ (c₀ + c₁ * x + c₂ * x ^ 2) * (d₀ + d₁ * y + d₂ * y ^ 2)) B.y p.2) =
      fun x ↦ (d₀ + d₁ * p.2 + d₂ * p.2 ^ 2) * (c₀ + c₁ * x + c₂ * x ^ 2) := by
    ext x; rw [quadLagrange1D_const_mul, quadLagrange1D_quadratic_eq hy, mul_comm]
  rw [inner_eq, quadLagrange1D_const_mul, quadLagrange1D_quadratic_eq hx, mul_comm]

private lemma iteratedDeriv_basis_eq_zero {k : ℕ} (hk : 3 ≤ k) (I : RealInterval) (x : ℝ) :
    iteratedDeriv k (quadLagrangeBasis0 I) x = 0 ∧
      iteratedDeriv k (quadLagrangeBasis1 I) x = 0 ∧
      iteratedDeriv k (quadLagrangeBasis2 I) x = 0 := by
  have hk0 : k ≠ 0 := by omega
  by_cases hr : I.rad = 0
  · have hb0 : quadLagrangeBasis0 I = fun _ ↦ 0 := funext fun t ↦ by
      simp [quadLagrangeBasis0_def, hr]
    have hb1 : quadLagrangeBasis1 I = fun _ ↦ 1 := funext fun t ↦ by
      simp [quadLagrangeBasis1_def, hr]
    have hb2 : quadLagrangeBasis2 I = fun _ ↦ 0 := funext fun t ↦ by
      simp [quadLagrangeBasis2_def, hr]
    simp [hb0, hb1, hb2, iteratedDeriv_const, hk0]
  · have hlm : I.lo ≠ I.mid := fun h ↦ hr (by linarith [I.lo_eq_mid_sub_rad])
    have hhm : I.hi ≠ I.mid := fun h ↦ hr (by linarith [I.hi_eq_mid_add_rad])
    have hlh : I.lo ≠ I.hi := fun h ↦ hr (by linarith [I.lo_eq_mid_sub_rad, I.hi_eq_mid_add_rad])
    have hb0 : quadLagrangeBasis0 I = quadLagrange1D (fun t ↦ if t = I.lo then 1 else 0) I := by
      ext t; rw [quadLagrange1D_eq_basis_sum]; simp [hlm.symm, hlh.symm]
    have hb1 : quadLagrangeBasis1 I = quadLagrange1D (fun t ↦ if t = I.mid then 1 else 0) I := by
      ext t; rw [quadLagrange1D_eq_basis_sum]; simp [hlm, hhm]
    have hb2 : quadLagrangeBasis2 I = quadLagrange1D (fun t ↦ if t = I.hi then 1 else 0) I := by
      ext t; rw [quadLagrange1D_eq_basis_sum]; simp [hlh, hhm.symm]
    rw [hb0, hb1, hb2]
    exact ⟨iteratedDeriv_quadLagrange1D_eq_zero hk _ _ x,
      iteratedDeriv_quadLagrange1D_eq_zero hk _ _ x,
      iteratedDeriv_quadLagrange1D_eq_zero hk _ _ x⟩

private lemma partialDeriv2D_sep_basis (k l : ℕ) (c : ℝ) (bx by_ : ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D k l (fun q : ℝ × ℝ ↦ c * (bx q.1 * by_ q.2)) p =
      c * (iteratedDeriv k bx p.1 * iteratedDeriv l by_ p.2) := by
  rw [partialDeriv2D_const_mul, partialDeriv2D_mul_sep]

/-- Separable nine-term basis derivative formula for `partialDeriv2D k l (biquadLagrange2D f B) p`
at any derivative orders `k, l : ℕ`. -/
theorem partialDeriv2D_biquadLagrange2D_eq_basis_sum (k l : ℕ) (f : ℝ × ℝ → ℝ) (B : Box2D)
    (p : ℝ × ℝ) :
    partialDeriv2D k l (biquadLagrange2D f B) p =
      f (B.x.lo, B.y.lo) * (iteratedDeriv k (quadLagrangeBasis0 B.x) p.1 *
        iteratedDeriv l (quadLagrangeBasis0 B.y) p.2) +
      f (B.x.lo, B.y.mid) * (iteratedDeriv k (quadLagrangeBasis0 B.x) p.1 *
        iteratedDeriv l (quadLagrangeBasis1 B.y) p.2) +
      f (B.x.lo, B.y.hi) * (iteratedDeriv k (quadLagrangeBasis0 B.x) p.1 *
        iteratedDeriv l (quadLagrangeBasis2 B.y) p.2) +
      f (B.x.mid, B.y.lo) * (iteratedDeriv k (quadLagrangeBasis1 B.x) p.1 *
        iteratedDeriv l (quadLagrangeBasis0 B.y) p.2) +
      f (B.x.mid, B.y.mid) * (iteratedDeriv k (quadLagrangeBasis1 B.x) p.1 *
        iteratedDeriv l (quadLagrangeBasis1 B.y) p.2) +
      f (B.x.mid, B.y.hi) * (iteratedDeriv k (quadLagrangeBasis1 B.x) p.1 *
        iteratedDeriv l (quadLagrangeBasis2 B.y) p.2) +
      f (B.x.hi, B.y.lo) * (iteratedDeriv k (quadLagrangeBasis2 B.x) p.1 *
        iteratedDeriv l (quadLagrangeBasis0 B.y) p.2) +
      f (B.x.hi, B.y.mid) * (iteratedDeriv k (quadLagrangeBasis2 B.x) p.1 *
        iteratedDeriv l (quadLagrangeBasis1 B.y) p.2) +
      f (B.x.hi, B.y.hi) * (iteratedDeriv k (quadLagrangeBasis2 B.x) p.1 *
        iteratedDeriv l (quadLagrangeBasis2 B.y) p.2) := by
  let m : ℕ := k + l
  have hc (c : ℝ) {bx by_ : ℝ → ℝ} (hbx : ContDiff ℝ (m : ℕ) bx) (hby : ContDiff ℝ (m : ℕ) by_) :
      ContDiffOn ℝ (m : ℕ) (fun q : ℝ × ℝ ↦ c * (bx q.1 * by_ q.2)) Set.univ :=
    (contDiff_sep_basis c hbx hby).contDiffOn
  have ht00 := hc (f (B.x.lo, B.y.lo)) (contDiff_quadLagrangeBasis0 B.x)
    (contDiff_quadLagrangeBasis0 B.y)
  have ht01 := hc (f (B.x.lo, B.y.mid)) (contDiff_quadLagrangeBasis0 B.x)
    (contDiff_quadLagrangeBasis1 B.y)
  have ht02 := hc (f (B.x.lo, B.y.hi)) (contDiff_quadLagrangeBasis0 B.x)
    (contDiff_quadLagrangeBasis2 B.y)
  have ht10 := hc (f (B.x.mid, B.y.lo)) (contDiff_quadLagrangeBasis1 B.x)
    (contDiff_quadLagrangeBasis0 B.y)
  have ht11 := hc (f (B.x.mid, B.y.mid)) (contDiff_quadLagrangeBasis1 B.x)
    (contDiff_quadLagrangeBasis1 B.y)
  have ht12 := hc (f (B.x.mid, B.y.hi)) (contDiff_quadLagrangeBasis1 B.x)
    (contDiff_quadLagrangeBasis2 B.y)
  have ht20 := hc (f (B.x.hi, B.y.lo)) (contDiff_quadLagrangeBasis2 B.x)
    (contDiff_quadLagrangeBasis0 B.y)
  have ht21 := hc (f (B.x.hi, B.y.mid)) (contDiff_quadLagrangeBasis2 B.x)
    (contDiff_quadLagrangeBasis1 B.y)
  have ht22 := hc (f (B.x.hi, B.y.hi)) (contDiff_quadLagrangeBasis2 B.x)
    (contDiff_quadLagrangeBasis2 B.y)
  have hp : p ∈ (Set.univ : Set (ℝ × ℝ)) := Set.mem_univ p
  rw [funext (biquadLagrange2D_eq_basis_sum f B),
    partialDeriv2D_add le_rfl isOpen_univ
      (((((((ht00.add ht01).add ht02).add ht10).add ht11).add ht12).add ht20).add ht21) ht22 hp,
    partialDeriv2D_add le_rfl isOpen_univ
      ((((((ht00.add ht01).add ht02).add ht10).add ht11).add ht12).add ht20) ht21 hp,
    partialDeriv2D_add le_rfl isOpen_univ
      (((((ht00.add ht01).add ht02).add ht10).add ht11).add ht12) ht20 hp,
    partialDeriv2D_add le_rfl isOpen_univ
      ((((ht00.add ht01).add ht02).add ht10).add ht11) ht12 hp,
    partialDeriv2D_add le_rfl isOpen_univ (((ht00.add ht01).add ht02).add ht10) ht11 hp,
    partialDeriv2D_add le_rfl isOpen_univ ((ht00.add ht01).add ht02) ht10 hp,
    partialDeriv2D_add le_rfl isOpen_univ (ht00.add ht01) ht02 hp,
    partialDeriv2D_add le_rfl isOpen_univ ht00 ht01 hp]
  simp only [partialDeriv2D_sep_basis]

/-- Vanishing of `partialDeriv2D k l (biquadLagrange2D f B)` whenever `3 ≤ k` or `3 ≤ l`. -/
theorem partialDeriv2D_biquadLagrange2D_eq_zero {k l : ℕ} (hkl : 3 ≤ k ∨ 3 ≤ l)
    (f : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    partialDeriv2D k l (biquadLagrange2D f B) p = 0 := by
  rw [partialDeriv2D_biquadLagrange2D_eq_basis_sum]
  rcases hkl with hk | hl
  · rcases iteratedDeriv_basis_eq_zero hk B.x p.1 with ⟨h0, h1, h2⟩; simp [h0, h1, h2]
  · rcases iteratedDeriv_basis_eq_zero hl B.y p.2 with ⟨h0, h1, h2⟩; simp [h0, h1, h2]

private lemma quad_taylor_two_eq {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (h3 : ∀ ξ : ℝ, iteratedDeriv 3 g ξ = 0) (u t : ℝ) :
    g t = g u + (t - u) * iteratedDeriv 1 g u + (1 / 2) * (t - u) ^ 2 * iteratedDeriv 2 g u := by
  rcases eq_or_ne u t with rfl | hut
  · ring
  · obtain ⟨ξ, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (n := 2) hut
      hg.contDiffOn
    have heval : taylorWithinEval g 2 (Set.uIcc u t) u t =
        g u + (t - u) * iteratedDeriv 1 g u + (1 / 2) * (t - u) ^ 2 * iteratedDeriv 2 g u := by
      rw [taylor_within_apply]
      have hterm : ∀ k ∈ Finset.range 3, ((k.factorial : ℝ)⁻¹ * (t - u) ^ k) •
          iteratedDerivWithin k g (Set.uIcc u t) u =
          ((k.factorial : ℝ)⁻¹ * (t - u) ^ k) * iteratedDeriv k g u := fun k hk ↦ by
        have hgk : ContDiffAt ℝ k g u := hg.contDiffAt.of_le
          (by have := Finset.mem_range.mp hk; norm_cast; omega)
        rw [smul_eq_mul, iteratedDeriv_eq_iteratedFDeriv,
          iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hut) hgk Set.left_mem_uIcc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [Nat.factorial, Nat.cast_one, Nat.cast_mul, iteratedDeriv_zero]; ring
    rw [heval, h3 ξ, zero_mul, zero_div] at hrem; linarith

/-- Exact nine-term centered bivariate Taylor expansion of `biquadLagrange2D f B` about any center
`u : ℝ × ℝ`, decomposing into the six quadratic Taylor terms (`a + b ≤ 2`) and the three higher
biquadratic remainder terms (`(2, 1)`, `(1, 2)`, `(2, 2)`). -/
theorem biquadLagrange2D_eq_centered_expansion (f : ℝ × ℝ → ℝ) (B : Box2D) (u p : ℝ × ℝ) :
    biquadLagrange2D f B p =
      let L := biquadLagrange2D f B
      let hx := p.1 - u.1
      let hy := p.2 - u.2
      (L u + hx * partialDeriv2D 1 0 L u + hy * partialDeriv2D 0 1 L u +
        (1 / 2) * hx ^ 2 * partialDeriv2D 2 0 L u +
        hx * hy * partialDeriv2D 1 1 L u +
        (1 / 2) * hy ^ 2 * partialDeriv2D 0 2 L u) +
      ((1 / 2) * hx ^ 2 * hy * partialDeriv2D 2 1 L u +
        (1 / 2) * hx * hy ^ 2 * partialDeriv2D 1 2 L u +
        (1 / 4) * hx ^ 2 * hy ^ 2 * partialDeriv2D 2 2 L u) := by
  set L := biquadLagrange2D f B
  let g : ℕ → ℝ → ℝ := fun b x ↦ iteratedDeriv b (fun y ↦ L (x, y)) u.2
  have hLy : ∀ x : ℝ, L (x, p.2) = g 0 x + (p.2 - u.2) * g 1 x +
      (1 / 2) * (p.2 - u.2) ^ 2 * g 2 x := fun x ↦ by
    have hcd : ContDiff ℝ 3 (fun y ↦ L (x, y)) :=
      (contDiff_biquadLagrange2D f B).comp (contDiff_const.prodMk contDiff_id)
    have h3 : ∀ η : ℝ, iteratedDeriv 3 (fun y ↦ L (x, y)) η = 0 := fun η ↦ by
      rw [← partialDeriv2D_snd_eq 3 L (x, η)]
      exact partialDeriv2D_biquadLagrange2D_eq_zero (Or.inr le_rfl) f B (x, η)
    simpa only [g, iteratedDeriv_zero] using quad_taylor_two_eq hcd h3 u.2 p.2
  have hLx : ∀ b : ℕ, g b p.1 = partialDeriv2D 0 b L u +
      (p.1 - u.1) * partialDeriv2D 1 b L u +
      (1 / 2) * (p.1 - u.1) ^ 2 * partialDeriv2D 2 b L u := fun b ↦ by
    have hgb_eq : g b = fun x ↦ partialDeriv2D 0 b L (x, u.2) :=
      funext fun x ↦ (partialDeriv2D_snd_eq b L (x, u.2)).symm
    have hcd2d : ContDiff ℝ 3 (partialDeriv2D 0 b L) := by
      simpa [show b + 3 - (0 + b) = 3 by omega] using contDiffOn_univ.mp
        (contDiffOn_partialDeriv2D (i := 0) (j := b) (m := b + 3) (by omega) isOpen_univ
          (contDiff_biquadLagrange2D f B).contDiffOn)
    have hcd : ContDiff ℝ 3 (g b) :=
      hgb_eq ▸ hcd2d.comp (contDiff_id.prodMk contDiff_const)
    have h3 : ∀ ξ : ℝ, iteratedDeriv 3 (g b) ξ = 0 := fun ξ ↦ by
      simpa only [g, partialDeriv2D_def] using
        partialDeriv2D_biquadLagrange2D_eq_zero (Or.inl le_rfl) f B (ξ, u.2)
    have hstep := quad_taylor_two_eq hcd h3 u.1 p.1
    have hu0 : g b u.1 = partialDeriv2D 0 b L u := by
      rw [← Prod.eta u, partialDeriv2D_snd_eq]
    have hu1 : iteratedDeriv 1 (g b) u.1 = partialDeriv2D 1 b L u := by
      rw [← Prod.eta u, partialDeriv2D_def]
    have hu2 : iteratedDeriv 2 (g b) u.1 = partialDeriv2D 2 b L u := by
      rw [← Prod.eta u, partialDeriv2D_def]
    rw [hu0, hu1, hu2] at hstep; exact hstep
  have hy_eq := hLy p.1
  rw [Prod.mk.eta] at hy_eq
  rw [hy_eq, hLx 0, hLx 1, hLx 2, partialDeriv2D_zero_zero L u]
  ring

/-! ### Part 2: Mößner–Reif (2009) Theorem 2.1 — Uniform biquadratic error bound -/

/-- Univariate three-node quadratic Lagrange error factor `Ω_L(r) = (√3 / 27) * r ^ 3`. -/
def lagrangeOmega (r : ℝ) : ℝ := (Real.sqrt 3 / 27) * r ^ 3

theorem lagrangeOmega_def (r : ℝ) : lagrangeOmega r = (Real.sqrt 3 / 27) * r ^ 3 := by rfl

/-- At zero radius `r = 0`, `lagrangeOmega 0 = 0`. -/
@[simp, grind =] theorem lagrangeOmega_zero : lagrangeOmega 0 = 0 := by
  rw [lagrangeOmega_def]; ring

/-- Nonnegativity of `lagrangeOmega r` for `0 ≤ r`. -/
theorem lagrangeOmega_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ lagrangeOmega r := by
  rw [lagrangeOmega_def]
  exact mul_nonneg (div_nonneg (Real.sqrt_nonneg 3) (by norm_num)) (pow_nonneg hr 3)

/-- Strict positivity of `lagrangeOmega r` for `0 < r`. -/
theorem lagrangeOmega_pos {r : ℝ} (hr : 0 < r) : 0 < lagrangeOmega r := by
  rw [lagrangeOmega_def]
  exact mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) (pow_pos hr 3)

/-- Monotonicity of `lagrangeOmega` on `[0, ∞)`. -/
theorem lagrangeOmega_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    lagrangeOmega r₁ ≤ lagrangeOmega r₂ := by
  rw [lagrangeOmega_def, lagrangeOmega_def]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hle 3)
    (div_nonneg (Real.sqrt_nonneg 3) (by norm_num))

/-- Width-cubed form `lagrangeOmega (w / 2) = (√3 / 216) * w ^ 3`. -/
theorem lagrangeOmega_div_two (w : ℝ) :
    lagrangeOmega (w / 2) = (Real.sqrt 3 / 216) * w ^ 3 := by
  rw [lagrangeOmega_def]; ring

private lemma mem_box_coords {B : Box2D} {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    p.1 ∈ B.x.toSet ∧ p.2 ∈ B.y.toSet := by
  rwa [B.toSet_def, Set.mem_prod] at hp

private lemma mk_mem_box {B : Box2D} {x y : ℝ} (hx : x ∈ B.x.toSet) (hy : y ∈ B.y.toSet) :
    (x, y) ∈ B.toSet := by
  rw [B.toSet_def]; exact Set.mk_mem_prod hx hy

private def interpX (g : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) : ℝ :=
  quadLagrange1D (fun x ↦ g (x, p.2)) B.x p.1

private def interpY (g : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) : ℝ :=
  quadLagrange1D (fun y ↦ g (p.1, y)) B.y p.2

private lemma sub_biquadLagrange2D_eq_split (f : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    f p - biquadLagrange2D f B p =
      (f p - interpX f B p) + (f p - interpY f B p) -
        ((f p - interpY f B p) - interpX (fun q ↦ f q - interpY f B q) B p) := by
  have hlin : interpX (fun q ↦ f q - interpY f B q) B p =
      interpX f B p - biquadLagrange2D f B p := by
    dsimp [interpX, interpY]; rw [quadLagrange1D_sub, biquadLagrange2D_def]
  rw [hlin]; ring

private lemma abs_sub_interpX_le {g : ℝ × ℝ → ℝ} {B : Box2D} {Ω : Set (ℝ × ℝ)} {M : ℝ}
    (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) (hg : ContDiffOn ℝ 3 g Ω) (hM0 : 0 ≤ M)
    (hM : ∀ q ∈ B.toSet, |partialDeriv2D 3 0 g q| ≤ M) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |g p - interpX g B p| ≤ lagrangeOmega B.x.rad * M := by
  rcases mem_box_coords hp with ⟨hpx, hpy⟩
  let Ωx : Set ℝ := {x : ℝ | (x, p.2) ∈ Ω}
  have hΩx : IsOpen Ωx := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hsubx : B.x.toSet ⊆ Ωx := fun x hx ↦ hB (mk_mem_box hx hpy)
  have hgx : ContDiffOn ℝ 3 (fun x ↦ g (x, p.2)) Ωx :=
    hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx ↦ hx
  have hMx : ∀ ξ ∈ B.x.toSet, |iteratedDeriv 3 (fun x ↦ g (x, p.2)) ξ| ≤ M := fun ξ hξ ↦ by
    rw [← partialDeriv2D_fst_eq 3 g (ξ, p.2)]; exact hM (ξ, p.2) (mk_mem_box hξ hpy)
  simpa only [interpX, lagrangeOmega_def] using
    abs_sub_quadLagrange1D_le hΩx hsubx hgx hM0 hMx hpx

private lemma abs_sub_interpY_le {g : ℝ × ℝ → ℝ} {B : Box2D} {Ω : Set (ℝ × ℝ)} {M : ℝ}
    (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) (hg : ContDiffOn ℝ 3 g Ω) (hM0 : 0 ≤ M)
    (hM : ∀ q ∈ B.toSet, |partialDeriv2D 0 3 g q| ≤ M) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |g p - interpY g B p| ≤ lagrangeOmega B.y.rad * M := by
  rcases mem_box_coords hp with ⟨hpx, hpy⟩
  let Ωy : Set ℝ := {y : ℝ | (p.1, y) ∈ Ω}
  have hΩy : IsOpen Ωy := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hsuby : B.y.toSet ⊆ Ωy := fun y hy ↦ hB (mk_mem_box hpx hy)
  have hgy : ContDiffOn ℝ 3 (fun y ↦ g (p.1, y)) Ωy :=
    hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ hy
  have hMy : ∀ η ∈ B.y.toSet, |iteratedDeriv 3 (fun y ↦ g (p.1, y)) η| ≤ M := fun η hη ↦ by
    rw [← partialDeriv2D_snd_eq 3 g (p.1, η)]; exact hM (p.1, η) (mk_mem_box hpx hη)
  simpa only [interpY, lagrangeOmega_def] using
    abs_sub_quadLagrange1D_le hΩy hsuby hgy hM0 hMy hpy

private abbrev openSliceY (Ω : Set (ℝ × ℝ)) (B : Box2D) : Set (ℝ × ℝ) :=
  Ω ∩ ({q | (q.1, B.y.lo) ∈ Ω} ∩ ({q | (q.1, B.y.mid) ∈ Ω} ∩ {q | (q.1, B.y.hi) ∈ Ω}))

private lemma isOpen_openSliceY {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (B : Box2D) :
    IsOpen (openSliceY Ω B) :=
  hΩ.inter ((hΩ.preimage (continuous_fst.prodMk continuous_const)).inter
    ((hΩ.preimage (continuous_fst.prodMk continuous_const)).inter
      (hΩ.preimage (continuous_fst.prodMk continuous_const))))

private lemma subset_openSliceY {Ω : Set (ℝ × ℝ)} {B : Box2D} (hB : B.toSet ⊆ Ω) :
    B.toSet ⊆ openSliceY Ω B := fun _ hq ↦
  have hqx := (mem_box_coords hq).1
  ⟨hB hq, hB (mk_mem_box hqx ((B.y.mem_toSet_iff _).mpr B.y.mem_lo)),
    hB (mk_mem_box hqx B.y.mem_mid), hB (mk_mem_box hqx ((B.y.mem_toSet_iff _).mpr B.y.mem_hi))⟩

private lemma contDiffOn_sliceY_term {m : ℕ} {Ω : Set (ℝ × ℝ)} {B : Box2D} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ (m : ℕ) g Ω) {y₀ : ℝ} {b : ℝ → ℝ} (hb : ContDiff ℝ (m : ℕ) b)
    (hy₀ : ∀ q ∈ openSliceY Ω B, (q.1, y₀) ∈ Ω) :
    ContDiffOn ℝ (m : ℕ) (fun q : ℝ × ℝ ↦ g (q.1, y₀) * b q.2) (openSliceY Ω B) :=
  (hg.comp (contDiff_fst.prodMk contDiff_const).contDiffOn hy₀).mul
    (hb.comp contDiff_snd).contDiffOn

private lemma contDiffOn_interpY {m : ℕ} {Ω : Set (ℝ × ℝ)} {B : Box2D} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ (m : ℕ) g Ω) :
    ContDiffOn ℝ (m : ℕ) (interpY g B) (openSliceY Ω B) := by
  rw [show interpY g B = fun q : ℝ × ℝ ↦
      g (q.1, B.y.lo) * quadLagrangeBasis0 B.y q.2 +
      g (q.1, B.y.mid) * quadLagrangeBasis1 B.y q.2 +
      g (q.1, B.y.hi) * quadLagrangeBasis2 B.y q.2 from
    funext fun q ↦ quadLagrange1D_eq_basis_sum (fun y ↦ g (q.1, y)) B.y q.2]
  exact ((contDiffOn_sliceY_term hg (contDiff_quadLagrangeBasis0 B.y) fun _ hq ↦ hq.2.1).add
    (contDiffOn_sliceY_term hg (contDiff_quadLagrangeBasis1 B.y) fun _ hq ↦ hq.2.2.1)).add
    (contDiffOn_sliceY_term hg (contDiff_quadLagrangeBasis2 B.y) fun _ hq ↦ hq.2.2.2)

private lemma partialDeriv2D_interpY_eq {k l m : ℕ} (hkl : k + l ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {B : Box2D} {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (m : ℕ) g Ω)
    {q : ℝ × ℝ} (hq : q ∈ openSliceY Ω B) :
    partialDeriv2D k l (interpY g B) q =
      iteratedDeriv l (quadLagrange1D (fun y ↦ partialDeriv2D k 0 g (q.1, y)) B.y) q.2 := by
  have hΩY := isOpen_openSliceY hΩ B
  have hc0 := contDiffOn_sliceY_term (B := B) (y₀ := B.y.lo) hg
    (contDiff_quadLagrangeBasis0 B.y) fun _ hr ↦ hr.2.1
  have hc1 := contDiffOn_sliceY_term (B := B) (y₀ := B.y.mid) hg
    (contDiff_quadLagrangeBasis1 B.y) fun _ hr ↦ hr.2.2.1
  have hc2 := contDiffOn_sliceY_term (B := B) (y₀ := B.y.hi) hg
    (contDiff_quadLagrangeBasis2 B.y) fun _ hr ↦ hr.2.2.2
  rw [show interpY g B = _ from
      funext fun r ↦ quadLagrange1D_eq_basis_sum (fun y ↦ g (r.1, y)) B.y r.2,
    partialDeriv2D_add hkl hΩY (hc0.add hc1) hc2 hq, partialDeriv2D_add hkl hΩY hc0 hc1 hq,
    partialDeriv2D_mul_sep k l (fun x ↦ g (x, B.y.lo)) (quadLagrangeBasis0 B.y) q,
    partialDeriv2D_mul_sep k l (fun x ↦ g (x, B.y.mid)) (quadLagrangeBasis1 B.y) q,
    partialDeriv2D_mul_sep k l (fun x ↦ g (x, B.y.hi)) (quadLagrangeBasis2 B.y) q,
    ← partialDeriv2D_fst_eq k g (q.1, B.y.lo), ← partialDeriv2D_fst_eq k g (q.1, B.y.mid),
    ← partialDeriv2D_fst_eq k g (q.1, B.y.hi), iteratedDeriv_quadLagrange1D_eq_basis_sum]

/-- Mößner–Reif (2009) Theorem 2.1 with explicit derivative bounds: if `f` is `C^6` on an open
neighborhood `Ω` of `B.toSet` with `|f^(3,0)| ≤ M₃₀`, `|f^(0,3)| ≤ M₀₃`, and `|f^(3,3)| ≤ M₃₃`
on `B.toSet`, then for every `p ∈ B.toSet` (including degenerate boxes with `rad = 0`),
`|f p - biquadLagrange2D f B p| ≤ Ω_L(r_x) * M₃₀ + Ω_L(r_y) * M₀₃ + Ω_L(r_x) * Ω_L(r_y) * M₃₃`. -/
theorem abs_sub_biquadLagrange2D_le_of_bounds {f : ℝ × ℝ → ℝ} {B : Box2D} {Ω : Set (ℝ × ℝ)}
    {M₃₀ M₀₃ M₃₃ : ℝ} (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) (hf : ContDiffOn ℝ 6 f Ω)
    (hM₃₀_0 : 0 ≤ M₃₀) (hM₃₀ : ∀ q ∈ B.toSet, |partialDeriv2D 3 0 f q| ≤ M₃₀)
    (hM₀₃_0 : 0 ≤ M₀₃) (hM₀₃ : ∀ q ∈ B.toSet, |partialDeriv2D 0 3 f q| ≤ M₀₃)
    (hM₃₃_0 : 0 ≤ M₃₃) (hM₃₃ : ∀ q ∈ B.toSet, |partialDeriv2D 3 3 f q| ≤ M₃₃)
    {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |f p - biquadLagrange2D f B p| ≤
      lagrangeOmega B.x.rad * M₃₀ + lagrangeOmega B.y.rad * M₀₃ +
        lagrangeOmega B.x.rad * lagrangeOmega B.y.rad * M₃₃ := by
  have hf3 : ContDiffOn ℝ 3 f Ω := hf.of_le (by norm_num)
  have hb1 := abs_sub_interpX_le hΩ hB hf3 hM₃₀_0 hM₃₀ hp
  have hb2 := abs_sub_interpY_le hΩ hB hf3 hM₀₃_0 hM₀₃ hp
  let h : ℝ × ℝ → ℝ := fun q ↦ f q - interpY f B q
  have hΩY := isOpen_openSliceY hΩ B
  have hsubY := subset_openSliceY hB
  have hh6 : ContDiffOn ℝ 6 h (openSliceY Ω B) :=
    (hf.mono Set.inter_subset_left).sub (contDiffOn_interpY hf)
  have hh_bd : ∀ q ∈ B.toSet, |partialDeriv2D 3 0 h q| ≤ lagrangeOmega B.y.rad * M₃₃ :=
    fun q hq ↦ by
      have hqY := hsubY hq
      rw [partialDeriv2D_sub (i := 3) (j := 0) (m := 6) (by omega) hΩY
          (hf.mono Set.inter_subset_left) (contDiffOn_interpY hf) hqY,
        partialDeriv2D_interpY_eq (m := 6) (by omega) hΩ hf hqY, iteratedDeriv_zero]
      have hg3 : ContDiffOn ℝ 3 (partialDeriv2D 3 0 f) Ω := by
        simpa using contDiffOn_partialDeriv2D (i := 3) (j := 0) (m := 6) (by omega) hΩ hf
      exact abs_sub_interpY_le hΩ hB hg3 hM₃₃_0 (fun r hr ↦ by
        rw [partialDeriv2D_comp (m := 6) (by omega) hΩ hf (hB hr)]; exact hM₃₃ r hr) hq
  have hb3 := abs_sub_interpX_le hΩY hsubY (hh6.of_le (by norm_num))
    (mul_nonneg (lagrangeOmega_nonneg B.y.rad_nonneg) hM₃₃_0) hh_bd hp
  rw [sub_biquadLagrange2D_eq_split f B p]
  linarith [abs_sub ((f p - interpX f B p) + (f p - interpY f B p)) (h p - interpX h B p),
    abs_add_le (f p - interpX f B p) (f p - interpY f B p)]

/-- Mößner–Reif (2009) Theorem 2.1 — Uniform Biquadratic Lagrange Error Bound on any box
`B : Box2D` (including degenerate boxes with `B.x.rad = 0` or `B.y.rad = 0`). -/
theorem abs_sub_biquadLagrange2D_le {f : ℝ × ℝ → ℝ} {B : Box2D} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) (hf : ContDiffOn ℝ 6 f Ω) {p : ℝ × ℝ}
    (hp : p ∈ B.toSet) :
    |f p - biquadLagrange2D f B p| ≤
      lagrangeOmega B.x.rad * supNormOn2D (partialDeriv2D 3 0 f) B +
      lagrangeOmega B.y.rad * supNormOn2D (partialDeriv2D 0 3 f) B +
      lagrangeOmega B.x.rad * lagrangeOmega B.y.rad *
        supNormOn2D (partialDeriv2D 3 3 f) B := by
  have hc30 := (continuousOn_partialDeriv2D (i := 3) (j := 0) (m := 6) (by omega) hΩ hf).mono hB
  have hc03 := (continuousOn_partialDeriv2D (i := 0) (j := 3) (m := 6) (by omega) hΩ hf).mono hB
  have hc33 := (continuousOn_partialDeriv2D (i := 3) (j := 3) (m := 6) (by omega) hΩ hf).mono hB
  exact abs_sub_biquadLagrange2D_le_of_bounds hΩ hB hf
    (supNormOn2D_nonneg hc30) (fun _ hq ↦ abs_le_supNormOn2D hc30 hq)
    (supNormOn2D_nonneg hc03) (fun _ hq ↦ abs_le_supNormOn2D hc03 hq)
    (supNormOn2D_nonneg hc33) (fun _ hq ↦ abs_le_supNormOn2D hc33 hq) hp

/-- Square-box specialization of Mößner–Reif (2009) Theorem 2.1 (`B.IsSquare`). -/
theorem abs_sub_biquadLagrange2D_le_of_isSquare {f : ℝ × ℝ → ℝ} {B : Box2D} {Ω : Set (ℝ × ℝ)}
    (hsq : B.IsSquare) (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) (hf : ContDiffOn ℝ 6 f Ω)
    {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |f p - biquadLagrange2D f B p| ≤
      lagrangeOmega B.x.rad *
        (supNormOn2D (partialDeriv2D 3 0 f) B + supNormOn2D (partialDeriv2D 0 3 f) B) +
      (lagrangeOmega B.x.rad) ^ 2 * supNormOn2D (partialDeriv2D 3 3 f) B := by
  have h := abs_sub_biquadLagrange2D_le hΩ hB hf hp
  rw [← (Box2D.isSquare_iff B).mp hsq] at h
  linarith [show lagrangeOmega B.x.rad * supNormOn2D (partialDeriv2D 3 0 f) B +
      lagrangeOmega B.x.rad * supNormOn2D (partialDeriv2D 0 3 f) B +
      lagrangeOmega B.x.rad * lagrangeOmega B.x.rad * supNormOn2D (partialDeriv2D 3 3 f) B =
    lagrangeOmega B.x.rad *
        (supNormOn2D (partialDeriv2D 3 0 f) B + supNormOn2D (partialDeriv2D 0 3 f) B) +
      (lagrangeOmega B.x.rad) ^ 2 * supNormOn2D (partialDeriv2D 3 3 f) B by ring]

/-! ### Part 3: Mößner–Reif (2009) Theorem 5.1 — Partial derivative error bounds -/

/-- Explicit positive width-scaled partial-derivative error constant `C_{k, l}` for
`biquadLagrange2D`, defined from the 1D constants `quadLagrangeDerivConst`. -/
def biquadLagrangeDerivConst (k l : ℕ) : ℝ :=
  Max.max (Max.max (quadLagrangeDerivConst k) (quadLagrangeDerivConst l))
    (quadLagrangeDerivConst k * quadLagrangeDerivConst l)

theorem biquadLagrangeDerivConst_def (k l : ℕ) :
    biquadLagrangeDerivConst k l =
      Max.max (Max.max (quadLagrangeDerivConst k) (quadLagrangeDerivConst l))
        (quadLagrangeDerivConst k * quadLagrangeDerivConst l) := by rfl

/-- Strict positivity of `biquadLagrangeDerivConst k l` for all `k, l : ℕ`. -/
theorem biquadLagrangeDerivConst_pos (k l : ℕ) : 0 < biquadLagrangeDerivConst k l :=
  lt_of_lt_of_le (quadLagrangeDerivConst_pos k)
    (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Symmetry of `biquadLagrangeDerivConst` in `(k, l)`. -/
theorem biquadLagrangeDerivConst_comm (k l : ℕ) :
    biquadLagrangeDerivConst k l = biquadLagrangeDerivConst l k := by
  rw [biquadLagrangeDerivConst_def, biquadLagrangeDerivConst_def,
    max_comm (quadLagrangeDerivConst k), mul_comm]

private abbrev openSliceX (Ω : Set (ℝ × ℝ)) (B : Box2D) : Set (ℝ × ℝ) :=
  Ω ∩ ({q | (B.x.lo, q.2) ∈ Ω} ∩ ({q | (B.x.mid, q.2) ∈ Ω} ∩ {q | (B.x.hi, q.2) ∈ Ω}))

private lemma isOpen_openSliceX {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (B : Box2D) :
    IsOpen (openSliceX Ω B) :=
  hΩ.inter ((hΩ.preimage (continuous_const.prodMk continuous_snd)).inter
    ((hΩ.preimage (continuous_const.prodMk continuous_snd)).inter
      (hΩ.preimage (continuous_const.prodMk continuous_snd))))

private lemma subset_openSliceX {Ω : Set (ℝ × ℝ)} {B : Box2D} (hB : B.toSet ⊆ Ω) :
    B.toSet ⊆ openSliceX Ω B := fun _ hq ↦
  have hqy := (mem_box_coords hq).2
  ⟨hB hq, hB (mk_mem_box ((B.x.mem_toSet_iff _).mpr B.x.mem_lo) hqy),
    hB (mk_mem_box B.x.mem_mid hqy), hB (mk_mem_box ((B.x.mem_toSet_iff _).mpr B.x.mem_hi) hqy)⟩

private lemma contDiffOn_sliceX_term {m : ℕ} {Ω : Set (ℝ × ℝ)} {B : Box2D} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ (m : ℕ) g Ω) {x₀ : ℝ} {b : ℝ → ℝ} (hb : ContDiff ℝ (m : ℕ) b)
    (hx₀ : ∀ q ∈ openSliceX Ω B, (x₀, q.2) ∈ Ω) :
    ContDiffOn ℝ (m : ℕ) (fun q : ℝ × ℝ ↦ b q.1 * g (x₀, q.2)) (openSliceX Ω B) :=
  (hb.comp contDiff_fst).contDiffOn.mul
    (hg.comp (contDiff_const.prodMk contDiff_snd).contDiffOn hx₀)

private lemma contDiffOn_interpX {m : ℕ} {Ω : Set (ℝ × ℝ)} {B : Box2D} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ (m : ℕ) g Ω) :
    ContDiffOn ℝ (m : ℕ) (interpX g B) (openSliceX Ω B) := by
  rw [show interpX g B = fun q : ℝ × ℝ ↦
      quadLagrangeBasis0 B.x q.1 * g (B.x.lo, q.2) +
      quadLagrangeBasis1 B.x q.1 * g (B.x.mid, q.2) +
      quadLagrangeBasis2 B.x q.1 * g (B.x.hi, q.2) from funext fun q ↦ by
    rw [interpX, quadLagrange1D_eq_basis_sum]; ring]
  exact ((contDiffOn_sliceX_term hg (contDiff_quadLagrangeBasis0 B.x) fun _ hq ↦ hq.2.1).add
    (contDiffOn_sliceX_term hg (contDiff_quadLagrangeBasis1 B.x) fun _ hq ↦ hq.2.2.1)).add
    (contDiffOn_sliceX_term hg (contDiff_quadLagrangeBasis2 B.x) fun _ hq ↦ hq.2.2.2)

private lemma partialDeriv2D_interpX_eq {k l m : ℕ} (hkl : k + l ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {B : Box2D} {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (m : ℕ) g Ω)
    {q : ℝ × ℝ} (hq : q ∈ openSliceX Ω B) :
    partialDeriv2D k l (interpX g B) q =
      iteratedDeriv k (quadLagrange1D (fun x ↦ partialDeriv2D 0 l g (x, q.2)) B.x) q.1 := by
  have hΩX := isOpen_openSliceX hΩ B
  have hc0 := contDiffOn_sliceX_term (B := B) (x₀ := B.x.lo) hg
    (contDiff_quadLagrangeBasis0 B.x) fun _ hr ↦ hr.2.1
  have hc1 := contDiffOn_sliceX_term (B := B) (x₀ := B.x.mid) hg
    (contDiff_quadLagrangeBasis1 B.x) fun _ hr ↦ hr.2.2.1
  have hc2 := contDiffOn_sliceX_term (B := B) (x₀ := B.x.hi) hg
    (contDiff_quadLagrangeBasis2 B.x) fun _ hr ↦ hr.2.2.2
  rw [show interpX g B = fun r : ℝ × ℝ ↦
      quadLagrangeBasis0 B.x r.1 * g (B.x.lo, r.2) +
      quadLagrangeBasis1 B.x r.1 * g (B.x.mid, r.2) +
      quadLagrangeBasis2 B.x r.1 * g (B.x.hi, r.2) from funext fun r ↦ by
      rw [interpX, quadLagrange1D_eq_basis_sum]; ring,
    partialDeriv2D_add hkl hΩX (hc0.add hc1) hc2 hq, partialDeriv2D_add hkl hΩX hc0 hc1 hq,
    partialDeriv2D_mul_sep k l (quadLagrangeBasis0 B.x) (fun y ↦ g (B.x.lo, y)) q,
    partialDeriv2D_mul_sep k l (quadLagrangeBasis1 B.x) (fun y ↦ g (B.x.mid, y)) q,
    partialDeriv2D_mul_sep k l (quadLagrangeBasis2 B.x) (fun y ↦ g (B.x.hi, y)) q,
    ← partialDeriv2D_snd_eq l g (B.x.lo, q.2), ← partialDeriv2D_snd_eq l g (B.x.mid, q.2),
    ← partialDeriv2D_snd_eq l g (B.x.hi, q.2), iteratedDeriv_quadLagrange1D_eq_basis_sum]
  ring

private lemma abs_partialDeriv2D_sub_interpX_le {k l : ℕ} (hk : k ≤ 2) (hl : l ≤ 2)
    {B : Box2D} (hrx : 0 < B.x.rad) {g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {M : ℝ}
    (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) (hg : ContDiffOn ℝ 6 g Ω) (hM0 : 0 ≤ M)
    (hM : ∀ q ∈ B.toSet, |partialDeriv2D 3 l g q| ≤ M) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |partialDeriv2D k l (fun q ↦ g q - interpX g B q) p| ≤
      quadLagrangeDerivConst k * B.x.wid ^ (3 - k) * M := by
  have hΩX := isOpen_openSliceX hΩ B
  have hpX := subset_openSliceX hB hp
  rw [partialDeriv2D_sub (m := 6) (by omega) hΩX (hg.mono Set.inter_subset_left)
    (contDiffOn_interpX hg) hpX, partialDeriv2D_interpX_eq (m := 6) (by omega) hΩ hg hpX]
  rcases mem_box_coords hp with ⟨hpx, hpy⟩
  let Ωx : Set ℝ := {x : ℝ | (x, p.2) ∈ Ω}
  have hΩx : IsOpen Ωx := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hsubx : B.x.toSet ⊆ Ωx := fun x hx ↦ hB (mk_mem_box hx hpy)
  have hgl := contDiffOn_partialDeriv2D (i := 0) (j := l) (m := 6) (by omega) hΩ hg
  have hslice : ContDiffOn ℝ 3 (fun x ↦ partialDeriv2D 0 l g (x, p.2)) Ωx :=
    (hgl.of_le (by norm_cast; omega)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ hx ↦ hx
  have hMx : ∀ ξ ∈ B.x.toSet,
      |iteratedDeriv 3 (fun x ↦ partialDeriv2D 0 l g (x, p.2)) ξ| ≤ M := fun ξ hξ ↦ by
    simpa only [partialDeriv2D_def, partialDeriv2D_snd_eq, iteratedDeriv_zero] using
      hM (ξ, p.2) (mk_mem_box hξ hpy)
  simpa only [partialDeriv2D_def, partialDeriv2D_snd_eq, iteratedDeriv_zero] using
    abs_iteratedDeriv_sub_quadLagrange1D_le hk hrx hΩx hsubx hslice hM0 hMx hpx

private lemma abs_partialDeriv2D_sub_interpY_le {k l : ℕ} (hk : k ≤ 3) (hl : l ≤ 2)
    {B : Box2D} (hry : 0 < B.y.rad) {g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {M : ℝ}
    (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) (hg : ContDiffOn ℝ 6 g Ω) (hM0 : 0 ≤ M)
    (hM : ∀ q ∈ B.toSet, |partialDeriv2D k 3 g q| ≤ M) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |partialDeriv2D k l (fun q ↦ g q - interpY g B q) p| ≤
      quadLagrangeDerivConst l * B.y.wid ^ (3 - l) * M := by
  have hΩY := isOpen_openSliceY hΩ B
  have hpY := subset_openSliceY hB hp
  rw [partialDeriv2D_sub (m := 6) (by omega) hΩY (hg.mono Set.inter_subset_left)
    (contDiffOn_interpY hg) hpY, partialDeriv2D_interpY_eq (m := 6) (by omega) hΩ hg hpY,
    partialDeriv2D_comm_iteratedDeriv (m := 6) (by omega) hΩ hg (hB hp)]
  rcases mem_box_coords hp with ⟨hpx, hpy⟩
  let Ωy : Set ℝ := {y : ℝ | (p.1, y) ∈ Ω}
  have hΩy : IsOpen Ωy := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hsuby : B.y.toSet ⊆ Ωy := fun y hy ↦ hB (mk_mem_box hpx hy)
  have hgk := contDiffOn_partialDeriv2D (i := k) (j := 0) (m := 6) (by omega) hΩ hg
  have hslice : ContDiffOn ℝ 3 (fun y ↦ partialDeriv2D k 0 g (p.1, y)) Ωy :=
    (hgk.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hy ↦ hy
  have hMy : ∀ η ∈ B.y.toSet,
      |iteratedDeriv 3 (fun y ↦ partialDeriv2D k 0 g (p.1, y)) η| ≤ M := fun η hη ↦ by
    have hq_mem := mk_mem_box hpx hη
    rw [← partialDeriv2D_snd_eq 3 (partialDeriv2D k 0 g) (p.1, η),
      partialDeriv2D_comp (m := 6) (by omega) hΩ hg (hB hq_mem)]
    simpa using hM (p.1, η) hq_mem
  simpa only [partialDeriv2D_fst_eq] using
    abs_iteratedDeriv_sub_quadLagrange1D_le hl hry hΩy hsuby hslice hM0 hMy hpy

/-- Mößner–Reif (2009) Theorem 5.1 — Partial Derivative Error Bound for `biquadLagrange2D` on any
non-degenerate rectangular box (`0 < B.x.rad`, `0 < B.y.rad`) and any orders `k ≤ 2`, `l ≤ 2`. -/
theorem abs_partialDeriv2D_sub_biquadLagrange2D_le {k l : ℕ} (hk : k ≤ 2) (hl : l ≤ 2)
    {B : Box2D} (hrx : 0 < B.x.rad) (hry : 0 < B.y.rad) {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) (hf : ContDiffOn ℝ 6 f Ω) {p : ℝ × ℝ}
    (hp : p ∈ B.toSet) :
    |partialDeriv2D k l f p - partialDeriv2D k l (biquadLagrange2D f B) p| ≤
      biquadLagrangeDerivConst k l *
        (B.x.wid ^ (3 - k) * supNormOn2D (partialDeriv2D 3 l f) B +
          B.y.wid ^ (3 - l) * supNormOn2D (partialDeriv2D k 3 f) B +
          B.x.wid ^ (3 - k) * B.y.wid ^ (3 - l) * supNormOn2D (partialDeriv2D 3 3 f) B) := by
  have hc3l := (continuousOn_partialDeriv2D (i := 3) (j := l) (m := 6) (by omega) hΩ hf).mono hB
  have hck3 := (continuousOn_partialDeriv2D (i := k) (j := 3) (m := 6) (by omega) hΩ hf).mono hB
  have hc33 := (continuousOn_partialDeriv2D (i := 3) (j := 3) (m := 6) (by omega) hΩ hf).mono hB
  set M₃l := supNormOn2D (partialDeriv2D 3 l f) B
  set Mk₃ := supNormOn2D (partialDeriv2D k 3 f) B
  set M₃₃ := supNormOn2D (partialDeriv2D 3 3 f) B
  have hM3l_0 : 0 ≤ M₃l := supNormOn2D_nonneg hc3l
  have hMk3_0 : 0 ≤ Mk₃ := supNormOn2D_nonneg hck3
  have hM33_0 : 0 ≤ M₃₃ := supNormOn2D_nonneg hc33
  have hΩY := isOpen_openSliceY hΩ B
  have hsubY := subset_openSliceY hB
  have hΩ' := isOpen_openSliceX hΩY B
  have hp' := subset_openSliceX hsubY hp
  let eX : ℝ × ℝ → ℝ := fun q ↦ f q - interpX f B q
  let eY : ℝ × ℝ → ℝ := fun q ↦ f q - interpY f B q
  let eXY : ℝ × ℝ → ℝ := fun q ↦ eY q - interpX eY B q
  have hsub_X : openSliceX (openSliceY Ω B) B ⊆ openSliceX Ω B :=
    fun _ (hq : _ ∈ openSliceX (openSliceY Ω B) B) ↦
      ⟨hq.1.1, hq.2.1.1, hq.2.2.1.1, hq.2.2.2.1⟩
  have heX_cd : ContDiffOn ℝ 6 eX (openSliceX (openSliceY Ω B) B) :=
    (hf.mono (Set.inter_subset_left.trans Set.inter_subset_left)).sub
      ((contDiffOn_interpX hf).mono hsub_X)
  have heY_Y : ContDiffOn ℝ 6 eY (openSliceY Ω B) :=
    (hf.mono Set.inter_subset_left).sub (contDiffOn_interpY hf)
  have heY_cd : ContDiffOn ℝ 6 eY (openSliceX (openSliceY Ω B) B) :=
    heY_Y.mono Set.inter_subset_left
  have heXY_cd : ContDiffOn ℝ 6 eXY (openSliceX (openSliceY Ω B) B) :=
    heY_cd.sub (contDiffOn_interpX heY_Y)
  have hder_eq : partialDeriv2D k l f p - partialDeriv2D k l (biquadLagrange2D f B) p =
      partialDeriv2D k l eX p + partialDeriv2D k l eY p - partialDeriv2D k l eXY p := by
    rw [← partialDeriv2D_sub (m := 6) (by omega) hΩ hf
      (contDiff_biquadLagrange2D f B).contDiffOn (hB hp),
      funext (sub_biquadLagrange2D_eq_split f B),
      partialDeriv2D_sub (m := 6) (by omega) hΩ' (heX_cd.add heY_cd) heXY_cd hp',
      partialDeriv2D_add (m := 6) (by omega) hΩ' heX_cd heY_cd hp']
  have hb1 := abs_partialDeriv2D_sub_interpX_le hk hl hrx hΩ hB hf hM3l_0
    (fun _ hq ↦ abs_le_supNormOn2D hc3l hq) hp
  have hb2 := abs_partialDeriv2D_sub_interpY_le (by omega) hl hry hΩ hB hf hMk3_0
    (fun _ hq ↦ abs_le_supNormOn2D hck3 hq) hp
  have hb3 := abs_partialDeriv2D_sub_interpX_le hk hl hrx hΩY hsubY heY_Y
    (mul_nonneg (mul_nonneg (quadLagrangeDerivConst_pos l).le (pow_nonneg B.y.wid_nonneg _))
      hM33_0)
    (fun _ hq ↦ abs_partialDeriv2D_sub_interpY_le le_rfl hl hry hΩ hB hf hM33_0
      (fun _ hr ↦ abs_le_supNormOn2D hc33 hr) hq) hp
  have hck_le : quadLagrangeDerivConst k ≤ biquadLagrangeDerivConst k l :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hcl_le : quadLagrangeDerivConst l ≤ biquadLagrangeDerivConst k l :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hckl_le : quadLagrangeDerivConst k * quadLagrangeDerivConst l ≤
      biquadLagrangeDerivConst k l := le_max_right _ _
  have hw1 : 0 ≤ B.x.wid ^ (3 - k) * M₃l := mul_nonneg (pow_nonneg B.x.wid_nonneg _) hM3l_0
  have hw2 : 0 ≤ B.y.wid ^ (3 - l) * Mk₃ := mul_nonneg (pow_nonneg B.y.wid_nonneg _) hMk3_0
  have hw3 : 0 ≤ B.x.wid ^ (3 - k) * B.y.wid ^ (3 - l) * M₃₃ :=
    mul_nonneg (mul_nonneg (pow_nonneg B.x.wid_nonneg _) (pow_nonneg B.y.wid_nonneg _)) hM33_0
  have ht1 : |partialDeriv2D k l eX p| ≤
      biquadLagrangeDerivConst k l * (B.x.wid ^ (3 - k) * M₃l) :=
    hb1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hck_le hw1)
  have ht2 : |partialDeriv2D k l eY p| ≤
      biquadLagrangeDerivConst k l * (B.y.wid ^ (3 - l) * Mk₃) :=
    hb2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcl_le hw2)
  have ht3 : |partialDeriv2D k l eXY p| ≤
      biquadLagrangeDerivConst k l * (B.x.wid ^ (3 - k) * B.y.wid ^ (3 - l) * M₃₃) :=
    hb3.trans (by
      rw [show quadLagrangeDerivConst k * B.x.wid ^ (3 - k) *
          (quadLagrangeDerivConst l * B.y.wid ^ (3 - l) * M₃₃) =
        (quadLagrangeDerivConst k * quadLagrangeDerivConst l) *
          (B.x.wid ^ (3 - k) * B.y.wid ^ (3 - l) * M₃₃) by ring]
      exact mul_le_mul_of_nonneg_right hckl_le hw3)
  rw [hder_eq]
  linarith [abs_sub (partialDeriv2D k l eX p + partialDeriv2D k l eY p) (partialDeriv2D k l eXY p),
    abs_add_le (partialDeriv2D k l eX p) (partialDeriv2D k l eY p)]

/-- Square-box specialization of Mößner–Reif (2009) Theorem 5.1 (`B.IsSquare`, `0 < B.x.rad`,
`k ≤ 2`, `l ≤ 2`), expressed in powers of `B.wid = 2 * B.x.rad`. -/
theorem abs_partialDeriv2D_sub_biquadLagrange2D_le_of_isSquare {k l : ℕ} (hk : k ≤ 2) (hl : l ≤ 2)
    {B : Box2D} (hsq : B.IsSquare) (hrx : 0 < B.x.rad) {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) (hf : ContDiffOn ℝ 6 f Ω) {p : ℝ × ℝ}
    (hp : p ∈ B.toSet) :
    |partialDeriv2D k l f p - partialDeriv2D k l (biquadLagrange2D f B) p| ≤
      biquadLagrangeDerivConst k l *
        (B.wid ^ (3 - k) * supNormOn2D (partialDeriv2D 3 l f) B +
          B.wid ^ (3 - l) * supNormOn2D (partialDeriv2D k 3 f) B +
          B.wid ^ (6 - k - l) * supNormOn2D (partialDeriv2D 3 3 f) B) := by
  have hry : 0 < B.y.rad := (Box2D.isSquare_iff B).mp hsq ▸ hrx
  have hwx : B.x.wid = B.wid := by rw [B.x.wid_eq_two_mul_rad, B.wid_of_isSquare hsq]
  have hwy : B.y.wid = B.wid := by
    rw [B.y.wid_eq_two_mul_rad, ← (Box2D.isSquare_iff B).mp hsq, B.wid_of_isSquare hsq]
  have h := abs_partialDeriv2D_sub_biquadLagrange2D_le hk hl hrx hry hΩ hB hf hp
  rwa [hwx, hwy, ← pow_add, show 3 - k + (3 - l) = 6 - k - l by omega] at h

/-! ### Part 4: Concrete exactness and sharpness witnesses on `Box2D.unitBox` -/

/-- Exactness witness: `biquadLagrange2D` reproduces the biquadratic polynomial
`(1 + 2 x - 3 x^2) * (4 - y + 5 y^2)` identically on `Box2D.unitBox = [-1, 1]^2`. -/
theorem biquadLagrange2D_biquad_exact_unitBox (p : ℝ × ℝ) :
    biquadLagrange2D (fun q ↦ (1 + 2 * q.1 - 3 * q.1 ^ 2) * (4 - q.2 + 5 * q.2 ^ 2))
      Box2D.unitBox p = (1 + 2 * p.1 - 3 * p.1 ^ 2) * (4 - p.2 + 5 * p.2 ^ 2) := by
  have hr : 0 < Box2D.unitBox.x.rad := by simp [RealInterval.rad_unitInterval]
  have hry : 0 < Box2D.unitBox.y.rad := by simp [RealInterval.rad_unitInterval]
  simpa only [sub_eq_add_neg, neg_mul, one_mul] using
    biquadLagrange2D_mul_quadratic_eq hr hry 1 2 (-3) 4 (-1) 5 p

private lemma quadLagrange1D_cube_unitInterval (t : ℝ) :
    quadLagrange1D (fun s ↦ s ^ 3) RealInterval.unitInterval t = t := by
  simp only [quadLagrange1D_def, RealInterval.rad_unitInterval, RealInterval.mid_unitInterval,
    RealInterval.unitInterval_lo, RealInterval.unitInterval_hi, one_ne_zero, ↓reduceIte]
  ring

/-- Sharpness witness for Mößner–Reif Theorem 2.1 (`abs_sub_biquadLagrange2D_le_of_isSquare`):
on `Box2D.unitBox = [-1, 1]^2` (`r = 1`), `f(x, y) = x^3 + y^3` (`|f^(3,0)| = |f^(0,3)| = 6`,
`f^(3,3) = 0`) attains exact equality at `p = (1 / √3, 1 / √3) ∈ [-1, 1]^2`. -/
theorem biquadLagrange2D_sharp_sum_cubes_unitBox :
    let a := 1 / Real.sqrt 3
    |(a ^ 3 + a ^ 3) - biquadLagrange2D (fun q ↦ q.1 ^ 3 + q.2 ^ 3) Box2D.unitBox (a, a)| =
      lagrangeOmega 1 * (6 + 6) + (lagrangeOmega 1) ^ 2 * 0 := by
  intro a
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hb : biquadLagrange2D (fun q : ℝ × ℝ ↦ q.1 ^ 3 + q.2 ^ 3) Box2D.unitBox (a, a) =
      a + a := by
    rw [biquadLagrange2D_add]
    have h1 : biquadLagrange2D (fun q : ℝ × ℝ ↦ q.1 ^ 3) Box2D.unitBox (a, a) = a := by
      rw [biquadLagrange2D_def, Box2D.unitBox_x, Box2D.unitBox_y]
      simp only [quadLagrange1D_const, quadLagrange1D_cube_unitInterval]
    have h2 : biquadLagrange2D (fun q : ℝ × ℝ ↦ q.2 ^ 3) Box2D.unitBox (a, a) = a := by
      rw [← biquadLagrange2D_comm, Box2D.unitBox_x, Box2D.unitBox_y]
      simp only [quadLagrange1D_const, quadLagrange1D_cube_unitInterval]
    rw [h1, h2]
  rw [hb, lagrangeOmega_def]
  have hval : (a ^ 3 + a ^ 3) - (a + a) = -(4 * Real.sqrt 3 / 9) := by
    dsimp [a]; field_simp [hs3_pos.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hval, abs_neg, abs_of_pos (div_pos (mul_pos (by norm_num) hs3_pos) (by norm_num))]
  ring

/-- Non-degenerate mixed-derivative witness on `Box2D.unitBox`: for `f(x, y) = x^3 * y^3`
(`f^(3,3) = 36 ≠ 0`), `biquadLagrange2D f Box2D.unitBox (x, y) = x * y` and at `(1 / √3, 1 / √3)`
the interpolation error equals `8 / 27`. -/
theorem biquadLagrange2D_mixed_cubes_unitBox :
    let a := 1 / Real.sqrt 3
    |(a ^ 3 * a ^ 3) - biquadLagrange2D (fun q ↦ q.1 ^ 3 * q.2 ^ 3) Box2D.unitBox (a, a)| =
      8 / 27 := by
  intro a
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hb : biquadLagrange2D (fun q : ℝ × ℝ ↦ q.1 ^ 3 * q.2 ^ 3) Box2D.unitBox (a, a) =
      a * a := by
    rw [biquadLagrange2D_def, Box2D.unitBox_x, Box2D.unitBox_y]
    have hin : (fun x : ℝ ↦ quadLagrange1D (fun y ↦ x ^ 3 * y ^ 3) RealInterval.unitInterval a) =
        fun x ↦ a * x ^ 3 := by
      ext x; rw [quadLagrange1D_const_mul, quadLagrange1D_cube_unitInterval, mul_comm]
    rw [hin, quadLagrange1D_const_mul, quadLagrange1D_cube_unitInterval]
  rw [hb]
  have ha2 : a ^ 2 = 1 / 3 := by dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hval : a ^ 3 * a ^ 3 - a * a = -(8 / 27 : ℝ) := by
    calc a ^ 3 * a ^ 3 - a * a = (a ^ 2) ^ 3 - a ^ 2 := by ring
      _ = (1 / 3 : ℝ) ^ 3 - 1 / 3 := by rw [ha2]
      _ = -(8 / 27 : ℝ) := by norm_num
  rw [hval, abs_neg]; norm_num

end

end NumericalAnalysis
