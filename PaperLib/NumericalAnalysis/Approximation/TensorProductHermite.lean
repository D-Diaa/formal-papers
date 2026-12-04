module

public import PaperLib.NumericalAnalysis.Approximation.BivariateTaylor
public import PaperLib.NumericalAnalysis.Approximation.LagrangeHermiteError
public import PaperLib.NumericalAnalysis.IntervalArithmetic.Box2D

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Tensor-Product Bicubic Hermite Interpolation and Derivative Error Bounds

Bicubic tensor-product Hermite interpolation (`NumericalAnalysis.bicubicHermite2D` and
`NumericalAnalysis.bicubicHermiteInterp2D`) on two-dimensional closed boxes
`NumericalAnalysis.Box2D`, with the 16-term separable cardinal basis expansion, operator-commutation
symmetry, corner value and mixed-derivative interpolation, bicubic polynomial reproduction, degree
truncation above order `3`, the Mößner–Reif uniform remainder bound (`hermiteOmega`), and
width-scaled mixed partial derivative error bounds (`bicubicHermiteDerivConst`), formalized under
standard Lean axioms.

## Main declarations

- `NumericalAnalysis.bicubicHermite2D`, `NumericalAnalysis.bicubicHermiteInterp2D`,
  `NumericalAnalysis.bicubicHermite2D_symm`, `NumericalAnalysis.bicubicHermite2D_eq_basis_sum`,
  `NumericalAnalysis.contDiff_bicubicHermite2D`, `NumericalAnalysis.continuous_bicubicHermite2D`,
  `NumericalAnalysis.bicubicHermite2D_of_rad_eq_zero`,
  `NumericalAnalysis.partialDeriv2D_bicubicHermite2D_eq_zero`.
- `NumericalAnalysis.bicubicHermite2D_corner_val`, `NumericalAnalysis.bicubicHermite2D_corner_fx`,
  `NumericalAnalysis.bicubicHermite2D_corner_fy`, `NumericalAnalysis.bicubicHermite2D_corner_fxy`,
  `NumericalAnalysis.bicubicHermiteInterp2D_sep_cubic_eq`.
- `NumericalAnalysis.hermiteOmega`, `NumericalAnalysis.hermiteOmega_nonneg`,
  `NumericalAnalysis.hermiteOmega_zero`, `NumericalAnalysis.abs_sub_bicubicHermiteInterp2D_le`,
  `NumericalAnalysis.abs_sub_bicubicHermiteInterp2D_le_of_isSquare`.
- `NumericalAnalysis.bicubicHermiteDerivConst`, `NumericalAnalysis.bicubicHermiteDerivConst_pos`,
  `NumericalAnalysis.abs_partialDeriv2D_sub_bicubicHermiteInterp2D_le`,
  `NumericalAnalysis.abs_partialDeriv2D_sub_bicubicHermiteInterp2D_le_of_isSquare`.
- `NumericalAnalysis.bicubicHermiteInterp2D_sharp_unitBox`,
  `NumericalAnalysis.bicubicHermiteInterp2D_mixed_octic_unitBox`,
  `NumericalAnalysis.bicubicHermiteInterp2D_bicubic_exact_unitBox`.
-/

public section

open scoped Topology ContDiff

namespace NumericalAnalysis

noncomputable section

/-! ### Part 1: Tensor-product bicubic Hermite operators and 16-term separable basis -/

/-- Tensor-product bicubic Hermite interpolant on a 2D box `B : Box2D` constructed from value data
`f`, first-derivative data `fx`, `fy`, and mixed-derivative data `fxy` at the four corners of `B`,
applying `cubicHermite1D` along `B.y` and then along `B.x`. -/
def bicubicHermite2D (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) : ℝ :=
  cubicHermite1D
    (fun x ↦ cubicHermite1D (fun y ↦ f (x, y)) (fun y ↦ fy (x, y)) B.y p.2)
    (fun x ↦ cubicHermite1D (fun y ↦ fx (x, y)) (fun y ↦ fxy (x, y)) B.y p.2)
    B.x p.1

theorem bicubicHermite2D_def (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    bicubicHermite2D f fx fy fxy B p =
      cubicHermite1D
        (fun x ↦ cubicHermite1D (fun y ↦ f (x, y)) (fun y ↦ fy (x, y)) B.y p.2)
        (fun x ↦ cubicHermite1D (fun y ↦ fx (x, y)) (fun y ↦ fxy (x, y)) B.y p.2)
        B.x p.1 := by rfl

/-- Tensor-product bicubic Hermite interpolant of `f : ℝ × ℝ → ℝ` on `B : Box2D` using analytic
partial derivatives `partialDeriv2D 1 0 f`, `partialDeriv2D 0 1 f`, and `partialDeriv2D 1 1 f`. -/
def bicubicHermiteInterp2D (f : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) : ℝ :=
  bicubicHermite2D f (partialDeriv2D 1 0 f) (partialDeriv2D 0 1 f) (partialDeriv2D 1 1 f) B p

theorem bicubicHermiteInterp2D_def (f : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    bicubicHermiteInterp2D f B p =
      bicubicHermite2D f (partialDeriv2D 1 0 f) (partialDeriv2D 0 1 f)
        (partialDeriv2D 1 1 f) B p := by rfl

private def hermiteBasis1D (I : RealInterval) : Fin 4 → ℝ → ℝ
  | 0 => cubicHermiteBasisVal0 I
  | 1 => cubicHermiteBasisVal1 I
  | 2 => cubicHermiteBasisDer0 I
  | 3 => cubicHermiteBasisDer1 I

private def hermiteNode1D (g g' : ℝ → ℝ) (I : RealInterval) : Fin 4 → ℝ
  | 0 => g I.lo
  | 1 => g I.hi
  | 2 => g' I.lo
  | 3 => g' I.hi

private lemma cubicHermite1D_eq_fin4_sum (g g' : ℝ → ℝ) (I : RealInterval) (x : ℝ) :
    cubicHermite1D g g' I x =
      ∑ a : Fin 4, hermiteNode1D g g' I a * hermiteBasis1D I a x := by
  rw [cubicHermite1D_eq_basis_sum, Fin.sum_univ_four]
  rfl

private def hermiteCornerCoeff (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D) :
    Fin 4 → Fin 4 → ℝ
  | 0, 0 => f (B.x.lo, B.y.lo)
  | 0, 1 => f (B.x.lo, B.y.hi)
  | 0, 2 => fy (B.x.lo, B.y.lo)
  | 0, 3 => fy (B.x.lo, B.y.hi)
  | 1, 0 => f (B.x.hi, B.y.lo)
  | 1, 1 => f (B.x.hi, B.y.hi)
  | 1, 2 => fy (B.x.hi, B.y.lo)
  | 1, 3 => fy (B.x.hi, B.y.hi)
  | 2, 0 => fx (B.x.lo, B.y.lo)
  | 2, 1 => fx (B.x.lo, B.y.hi)
  | 2, 2 => fxy (B.x.lo, B.y.lo)
  | 2, 3 => fxy (B.x.lo, B.y.hi)
  | 3, 0 => fx (B.x.hi, B.y.lo)
  | 3, 1 => fx (B.x.hi, B.y.hi)
  | 3, 2 => fxy (B.x.hi, B.y.lo)
  | 3, 3 => fxy (B.x.hi, B.y.hi)

private lemma bicubicHermite2D_eq_fin4_sum (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    bicubicHermite2D f fx fy fxy B p =
      ∑ a : Fin 4, ∑ b : Fin 4,
        hermiteCornerCoeff f fx fy fxy B a b *
          (hermiteBasis1D B.x a p.1 * hermiteBasis1D B.y b p.2) := by
  rw [bicubicHermite2D_def, cubicHermite1D_eq_basis_sum,
    cubicHermite1D_eq_basis_sum (fun y ↦ f (B.x.lo, y)),
    cubicHermite1D_eq_basis_sum (fun y ↦ f (B.x.hi, y)),
    cubicHermite1D_eq_basis_sum (fun y ↦ fx (B.x.lo, y)),
    cubicHermite1D_eq_basis_sum (fun y ↦ fx (B.x.hi, y)),
    Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, hermiteCornerCoeff, hermiteBasis1D]
  ring

/-- Explicit 16-term separable cardinal Hermite basis expansion of `bicubicHermite2D` on any
`B : Box2D`. -/
theorem bicubicHermite2D_eq_basis_sum (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    bicubicHermite2D f fx fy fxy B p =
      f (B.x.lo, B.y.lo) * (cubicHermiteBasisVal0 B.x p.1 * cubicHermiteBasisVal0 B.y p.2) +
      f (B.x.lo, B.y.hi) * (cubicHermiteBasisVal0 B.x p.1 * cubicHermiteBasisVal1 B.y p.2) +
      fy (B.x.lo, B.y.lo) * (cubicHermiteBasisVal0 B.x p.1 * cubicHermiteBasisDer0 B.y p.2) +
      fy (B.x.lo, B.y.hi) * (cubicHermiteBasisVal0 B.x p.1 * cubicHermiteBasisDer1 B.y p.2) +
      f (B.x.hi, B.y.lo) * (cubicHermiteBasisVal1 B.x p.1 * cubicHermiteBasisVal0 B.y p.2) +
      f (B.x.hi, B.y.hi) * (cubicHermiteBasisVal1 B.x p.1 * cubicHermiteBasisVal1 B.y p.2) +
      fy (B.x.hi, B.y.lo) * (cubicHermiteBasisVal1 B.x p.1 * cubicHermiteBasisDer0 B.y p.2) +
      fy (B.x.hi, B.y.hi) * (cubicHermiteBasisVal1 B.x p.1 * cubicHermiteBasisDer1 B.y p.2) +
      fx (B.x.lo, B.y.lo) * (cubicHermiteBasisDer0 B.x p.1 * cubicHermiteBasisVal0 B.y p.2) +
      fx (B.x.lo, B.y.hi) * (cubicHermiteBasisDer0 B.x p.1 * cubicHermiteBasisVal1 B.y p.2) +
      fxy (B.x.lo, B.y.lo) * (cubicHermiteBasisDer0 B.x p.1 * cubicHermiteBasisDer0 B.y p.2) +
      fxy (B.x.lo, B.y.hi) * (cubicHermiteBasisDer0 B.x p.1 * cubicHermiteBasisDer1 B.y p.2) +
      fx (B.x.hi, B.y.lo) * (cubicHermiteBasisDer1 B.x p.1 * cubicHermiteBasisVal0 B.y p.2) +
      fx (B.x.hi, B.y.hi) * (cubicHermiteBasisDer1 B.x p.1 * cubicHermiteBasisVal1 B.y p.2) +
      fxy (B.x.hi, B.y.lo) * (cubicHermiteBasisDer1 B.x p.1 * cubicHermiteBasisDer0 B.y p.2) +
      fxy (B.x.hi, B.y.hi) * (cubicHermiteBasisDer1 B.x p.1 * cubicHermiteBasisDer1 B.y p.2) := by
  rw [bicubicHermite2D_eq_fin4_sum, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, hermiteCornerCoeff, hermiteBasis1D]
  ring

/-- Tensor-product operator commutation (`P_x P_y = P_y P_x`): interpolating first in `y` then in
`x` yields the exact same bicubic polynomial as interpolating first in `x` then in `y`. -/
theorem bicubicHermite2D_symm (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    bicubicHermite2D f fx fy fxy B p =
      cubicHermite1D
        (fun y ↦ cubicHermite1D (fun x ↦ f (x, y)) (fun x ↦ fx (x, y)) B.x p.1)
        (fun y ↦ cubicHermite1D (fun x ↦ fy (x, y)) (fun x ↦ fxy (x, y)) B.x p.1)
        B.y p.2 := by
  rw [bicubicHermite2D_eq_basis_sum, cubicHermite1D_eq_basis_sum,
    cubicHermite1D_eq_basis_sum (fun x ↦ f (x, B.y.lo)),
    cubicHermite1D_eq_basis_sum (fun x ↦ f (x, B.y.hi)),
    cubicHermite1D_eq_basis_sum (fun x ↦ fy (x, B.y.lo)),
    cubicHermite1D_eq_basis_sum (fun x ↦ fy (x, B.y.hi))]
  ring

private lemma contDiff_hermiteBasis1D (I : RealInterval) (a : Fin 4) {m : ℕ∞ω} :
    ContDiff ℝ m (hermiteBasis1D I a) := by
  fin_cases a
  · exact contDiff_cubicHermiteBasisVal0 I
  · exact contDiff_cubicHermiteBasisVal1 I
  · exact contDiff_cubicHermiteBasisDer0 I
  · exact contDiff_cubicHermiteBasisDer1 I

private lemma iteratedDeriv_hermiteBasis1D_eq_zero {k : ℕ} (hk : 4 ≤ k) (I : RealInterval)
    (a : Fin 4) (x : ℝ) : iteratedDeriv k (hermiteBasis1D I a) x = 0 := by
  by_cases hr : I.rad = 0
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hconst : ∃ c : ℝ, hermiteBasis1D I a = fun _ ↦ c := by
      fin_cases a
      · exact ⟨1 / 2, funext fun t ↦ by simp [hermiteBasis1D, cubicHermiteBasisVal0_def, hr]⟩
      · exact ⟨1 / 2, funext fun t ↦ by simp [hermiteBasis1D, cubicHermiteBasisVal1_def, hr]⟩
      · exact ⟨0, funext fun t ↦ by simp [hermiteBasis1D, cubicHermiteBasisDer0_def, hr]⟩
      · exact ⟨0, funext fun t ↦ by simp [hermiteBasis1D, cubicHermiteBasisDer1_def, hr]⟩
    rcases hconst with ⟨c, hc⟩
    rw [hc]
    induction j generalizing x with
    | zero => simp
    | succ j ih => rw [Nat.succ_add, iteratedDeriv_succ', show deriv (fun _ : ℝ ↦ c) = fun _ ↦ 0
        from funext fun y ↦ deriv_const y c]; simp
  · let ind0 : ℝ → ℝ := fun t ↦ (I.hi - t) / (2 * I.rad)
    let ind1 : ℝ → ℝ := fun t ↦ (t - I.lo) / (2 * I.rad)
    have h0_lo : ind0 I.lo = 1 := by
      dsimp [ind0]; rw [show I.hi - I.lo = 2 * I.rad by linarith [I.rad_def]]; field_simp [hr]
    have h0_hi : ind0 I.hi = 0 := by dsimp [ind0]; simp
    have h1_lo : ind1 I.lo = 0 := by dsimp [ind1]; simp
    have h1_hi : ind1 I.hi = 1 := by
      dsimp [ind1]; rw [show I.hi - I.lo = 2 * I.rad by linarith [I.rad_def]]; field_simp [hr]
    fin_cases a
    · have heq : hermiteBasis1D I 0 = cubicHermite1D ind0 (fun _ ↦ 0) I := by
        ext t; rw [cubicHermite1D_eq_basis_sum, h0_lo, h0_hi]; simp [hermiteBasis1D]
      change iteratedDeriv k (hermiteBasis1D I 0) x = 0
      rw [heq]; exact iteratedDeriv_cubicHermite1D_eq_zero hk _ _ I x
    · have heq : hermiteBasis1D I 1 = cubicHermite1D ind1 (fun _ ↦ 0) I := by
        ext t; rw [cubicHermite1D_eq_basis_sum, h1_lo, h1_hi]; simp [hermiteBasis1D]
      change iteratedDeriv k (hermiteBasis1D I 1) x = 0
      rw [heq]; exact iteratedDeriv_cubicHermite1D_eq_zero hk _ _ I x
    · have heq : hermiteBasis1D I 2 = cubicHermite1D (fun _ ↦ 0) ind0 I := by
        ext t; rw [cubicHermite1D_eq_basis_sum, h0_lo, h0_hi]; simp [hermiteBasis1D]
      change iteratedDeriv k (hermiteBasis1D I 2) x = 0
      rw [heq]; exact iteratedDeriv_cubicHermite1D_eq_zero hk _ _ I x
    · have heq : hermiteBasis1D I 3 = cubicHermite1D (fun _ ↦ 0) ind1 I := by
        ext t; rw [cubicHermite1D_eq_basis_sum, h1_lo, h1_hi]; simp [hermiteBasis1D]
      change iteratedDeriv k (hermiteBasis1D I 3) x = 0
      rw [heq]; exact iteratedDeriv_cubicHermite1D_eq_zero hk _ _ I x

/-- Every `bicubicHermite2D f fx fy fxy B` is smooth (`ContDiff ℝ m` for all `m : ℕ∞ω`) on
`ℝ × ℝ`, with no smoothness assumptions required on `f, fx, fy, fxy`. -/
theorem contDiff_bicubicHermite2D (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D) {m : ℕ∞ω} :
    ContDiff ℝ m (bicubicHermite2D f fx fy fxy B) := by
  rw [funext (bicubicHermite2D_eq_fin4_sum f fx fy fxy B)]
  refine ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ contDiff_const.mul ?_
  exact ((contDiff_hermiteBasis1D B.x a).comp contDiff_fst).mul
    ((contDiff_hermiteBasis1D B.y b).comp contDiff_snd)

/-- Continuity of `bicubicHermite2D f fx fy fxy B` on `ℝ × ℝ`. -/
theorem continuous_bicubicHermite2D (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D) :
    Continuous (bicubicHermite2D f fx fy fxy B) :=
  (contDiff_bicubicHermite2D f fx fy fxy B (m := (0 : ℕ))).continuous

/-- Smoothness of `bicubicHermiteInterp2D f B` on `ℝ × ℝ`. -/
theorem contDiff_bicubicHermiteInterp2D (f : ℝ × ℝ → ℝ) (B : Box2D) {m : ℕ∞ω} :
    ContDiff ℝ m (bicubicHermiteInterp2D f B) :=
  contDiff_bicubicHermite2D _ _ _ _ B

/-- Continuity of `bicubicHermiteInterp2D f B` on `ℝ × ℝ`. -/
theorem continuous_bicubicHermiteInterp2D (f : ℝ × ℝ → ℝ) (B : Box2D) :
    Continuous (bicubicHermiteInterp2D f B) :=
  continuous_bicubicHermite2D _ _ _ _ B

/-- Joint linearity (addition) of `bicubicHermite2D` in `(f, fx, fy, fxy)`. -/
theorem bicubicHermite2D_add (f₁ fx₁ fy₁ fxy₁ f₂ fx₂ fy₂ fxy₂ : ℝ × ℝ → ℝ) (B : Box2D)
    (p : ℝ × ℝ) :
    bicubicHermite2D (fun q ↦ f₁ q + f₂ q) (fun q ↦ fx₁ q + fx₂ q)
        (fun q ↦ fy₁ q + fy₂ q) (fun q ↦ fxy₁ q + fxy₂ q) B p =
      bicubicHermite2D f₁ fx₁ fy₁ fxy₁ B p + bicubicHermite2D f₂ fx₂ fy₂ fxy₂ B p := by
  rw [bicubicHermite2D_eq_basis_sum, bicubicHermite2D_eq_basis_sum,
    bicubicHermite2D_eq_basis_sum]
  ring

/-- Joint linearity (subtraction) of `bicubicHermite2D` in `(f, fx, fy, fxy)`. -/
theorem bicubicHermite2D_sub (f₁ fx₁ fy₁ fxy₁ f₂ fx₂ fy₂ fxy₂ : ℝ × ℝ → ℝ) (B : Box2D)
    (p : ℝ × ℝ) :
    bicubicHermite2D (fun q ↦ f₁ q - f₂ q) (fun q ↦ fx₁ q - fx₂ q)
        (fun q ↦ fy₁ q - fy₂ q) (fun q ↦ fxy₁ q - fxy₂ q) B p =
      bicubicHermite2D f₁ fx₁ fy₁ fxy₁ B p - bicubicHermite2D f₂ fx₂ fy₂ fxy₂ B p := by
  rw [bicubicHermite2D_eq_basis_sum, bicubicHermite2D_eq_basis_sum,
    bicubicHermite2D_eq_basis_sum]
  ring

/-- Degenerate point-box evaluation: when `B.x.rad = 0` and `B.y.rad = 0`,
`bicubicHermite2D f fx fy fxy B p = f B.mid` for every `p : ℝ × ℝ`. -/
theorem bicubicHermite2D_of_rad_eq_zero (f fx fy fxy : ℝ × ℝ → ℝ) {B : Box2D}
    (hx : B.x.rad = 0) (hy : B.y.rad = 0) (p : ℝ × ℝ) :
    bicubicHermite2D f fx fy fxy B p = f B.mid := by
  rw [bicubicHermite2D_def, cubicHermite1D_def]
  simp only [hx, ↓reduceIte]
  rw [cubicHermite1D_def]
  simp only [hy, ↓reduceIte, Box2D.mid_def]

/-- Degenerate square evaluation: when `B.IsSquare` and `B.x.rad = 0`,
`bicubicHermiteInterp2D f B p = f B.mid` for every `p : ℝ × ℝ`. -/
theorem bicubicHermiteInterp2D_of_rad_eq_zero (f : ℝ × ℝ → ℝ) {B : Box2D}
    (hsq : B.IsSquare) (hx : B.x.rad = 0) (p : ℝ × ℝ) :
    bicubicHermiteInterp2D f B p = f B.mid :=
  bicubicHermite2D_of_rad_eq_zero _ _ _ _ hx (((Box2D.isSquare_iff B).mp hsq).symm.trans hx) p

/-- Corner value interpolation: `bicubicHermite2D f fx fy fxy B` matches `f` at all four corners
`{B.x.lo, B.x.hi} × {B.y.lo, B.y.hi}` for every `B : Box2D` (including degenerate boxes). -/
theorem bicubicHermite2D_corner_val (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D)
    {cx cy : ℝ} (hcx : cx = B.x.lo ∨ cx = B.x.hi) (hcy : cy = B.y.lo ∨ cy = B.y.hi) :
    bicubicHermite2D f fx fy fxy B (cx, cy) = f (cx, cy) := by
  rcases hcx with rfl | rfl <;> rcases hcy with rfl | rfl <;>
    simp [bicubicHermite2D_def]

/-- Corner `x`-derivative interpolation: when `0 < B.x.rad`, `partialDeriv2D 1 0` of
`bicubicHermite2D f fx fy fxy B` matches `fx` at all four corners of `B`. -/
theorem bicubicHermite2D_corner_fx (f fx fy fxy : ℝ × ℝ → ℝ) {B : Box2D} (hx : 0 < B.x.rad)
    {cx cy : ℝ} (hcx : cx = B.x.lo ∨ cx = B.x.hi) (hcy : cy = B.y.lo ∨ cy = B.y.hi) :
    partialDeriv2D 1 0 (bicubicHermite2D f fx fy fxy B) (cx, cy) = fx (cx, cy) := by
  rw [partialDeriv2D_one_zero]
  simp only [bicubicHermite2D_def]
  rcases hcx with rfl | rfl
  · rw [deriv_cubicHermite1D_lo hx]
    rcases hcy with rfl | rfl <;> simp
  · rw [deriv_cubicHermite1D_hi hx]
    rcases hcy with rfl | rfl <;> simp

/-- Corner `y`-derivative interpolation: when `0 < B.y.rad`, `partialDeriv2D 0 1` of
`bicubicHermite2D f fx fy fxy B` matches `fy` at all four corners of `B`. -/
theorem bicubicHermite2D_corner_fy (f fx fy fxy : ℝ × ℝ → ℝ) {B : Box2D} (hy : 0 < B.y.rad)
    {cx cy : ℝ} (hcx : cx = B.x.lo ∨ cx = B.x.hi) (hcy : cy = B.y.lo ∨ cy = B.y.hi) :
    partialDeriv2D 0 1 (bicubicHermite2D f fx fy fxy B) (cx, cy) = fy (cx, cy) := by
  rw [partialDeriv2D_zero_one,
    show (fun y ↦ bicubicHermite2D f fx fy fxy B (cx, y)) =
      cubicHermite1D
        (fun y ↦ cubicHermite1D (fun x ↦ f (x, y)) (fun x ↦ fx (x, y)) B.x cx)
        (fun y ↦ cubicHermite1D (fun x ↦ fy (x, y)) (fun x ↦ fxy (x, y)) B.x cx) B.y
      from funext fun y ↦ bicubicHermite2D_symm f fx fy fxy B (cx, y)]
  rcases hcy with rfl | rfl
  · rw [deriv_cubicHermite1D_lo hy]
    rcases hcx with rfl | rfl <;> simp
  · rw [deriv_cubicHermite1D_hi hy]
    rcases hcx with rfl | rfl <;> simp

/-- Corner mixed-derivative interpolation: when `0 < B.x.rad` and `0 < B.y.rad`,
`partialDeriv2D 1 1 (bicubicHermite2D f fx fy fxy B)` matches `fxy` at all four corners of `B`. -/
theorem bicubicHermite2D_corner_fxy (f fx fy fxy : ℝ × ℝ → ℝ) {B : Box2D}
    (hx : 0 < B.x.rad) (hy : 0 < B.y.rad) {cx cy : ℝ}
    (hcx : cx = B.x.lo ∨ cx = B.x.hi) (hcy : cy = B.y.lo ∨ cy = B.y.hi) :
    partialDeriv2D 1 1 (bicubicHermite2D f fx fy fxy B) (cx, cy) = fxy (cx, cy) := by
  have inner_eq : ∀ x : ℝ,
      iteratedDeriv 1 (fun y ↦ bicubicHermite2D f fx fy fxy B (x, y)) cy =
        cubicHermite1D (fun t ↦ fy (t, cy)) (fun t ↦ fxy (t, cy)) B.x x := fun x ↦ by
    rw [iteratedDeriv_one,
      show (fun y ↦ bicubicHermite2D f fx fy fxy B (x, y)) =
        cubicHermite1D
          (fun y ↦ cubicHermite1D (fun t ↦ f (t, y)) (fun t ↦ fx (t, y)) B.x x)
          (fun y ↦ cubicHermite1D (fun t ↦ fy (t, y)) (fun t ↦ fxy (t, y)) B.x x) B.y
        from funext fun y ↦ bicubicHermite2D_symm f fx fy fxy B (x, y)]
    rcases hcy with rfl | rfl
    · exact deriv_cubicHermite1D_lo hy _ _
    · exact deriv_cubicHermite1D_hi hy _ _
  rw [partialDeriv2D_def, funext inner_eq, iteratedDeriv_one]
  rcases hcx with rfl | rfl
  · exact deriv_cubicHermite1D_lo hx _ _
  · exact deriv_cubicHermite1D_hi hx _ _

/-- Exact reproduction of separable cubic products `(a₀ + a₁ x + a₂ x² + a₃ x³) *
(b₀ + b₁ y + b₂ y² + b₃ y³)` by `bicubicHermiteInterp2D` when `0 < B.x.rad` and `0 < B.y.rad`. -/
theorem bicubicHermiteInterp2D_sep_cubic_eq {B : Box2D} (hx : 0 < B.x.rad) (hy : 0 < B.y.rad)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) (p : ℝ × ℝ) :
    bicubicHermiteInterp2D
      (fun q ↦ (a₀ + a₁ * q.1 + a₂ * q.1 ^ 2 + a₃ * q.1 ^ 3) *
        (b₀ + b₁ * q.2 + b₂ * q.2 ^ 2 + b₃ * q.2 ^ 3)) B p =
      (a₀ + a₁ * p.1 + a₂ * p.1 ^ 2 + a₃ * p.1 ^ 3) *
        (b₀ + b₁ * p.2 + b₂ * p.2 ^ 2 + b₃ * p.2 ^ 3) := by
  let gx : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3
  let gy : ℝ → ℝ := fun y ↦ b₀ + b₁ * y + b₂ * y ^ 2 + b₃ * y ^ 3
  have h10 : ∀ q : ℝ × ℝ, partialDeriv2D 1 0 (fun r ↦ gx r.1 * gy r.2) q =
      deriv gx q.1 * gy q.2 := fun q ↦ by
    simpa [iteratedDeriv_one] using partialDeriv2D_mul_sep 1 0 gx gy q
  have h01 : ∀ q : ℝ × ℝ, partialDeriv2D 0 1 (fun r ↦ gx r.1 * gy r.2) q =
      gx q.1 * deriv gy q.2 := fun q ↦ by
    simpa [iteratedDeriv_one] using partialDeriv2D_mul_sep 0 1 gx gy q
  have h11 : ∀ q : ℝ × ℝ, partialDeriv2D 1 1 (fun r ↦ gx r.1 * gy r.2) q =
      deriv gx q.1 * deriv gy q.2 := fun q ↦ by
    simpa [iteratedDeriv_one] using partialDeriv2D_mul_sep 1 1 gx gy q
  change bicubicHermiteInterp2D (fun q ↦ gx q.1 * gy q.2) B p = gx p.1 * gy p.2
  rw [bicubicHermiteInterp2D_def, bicubicHermite2D_def]
  have hy_val : ∀ x : ℝ, cubicHermite1D (fun y ↦ gx x * gy y)
      (fun y ↦ partialDeriv2D 0 1 (fun r ↦ gx r.1 * gy r.2) (x, y)) B.y p.2 = gx x * gy p.2 :=
    fun x ↦ by
      simp only [h01]
      rw [cubicHermite1D_const_mul, cubicHermite1D_deriv_cubic_eq hy]
  have hy_der : ∀ x : ℝ, cubicHermite1D
      (fun y ↦ partialDeriv2D 1 0 (fun r ↦ gx r.1 * gy r.2) (x, y))
      (fun y ↦ partialDeriv2D 1 1 (fun r ↦ gx r.1 * gy r.2) (x, y)) B.y p.2 =
      deriv gx x * gy p.2 := fun x ↦ by
    simp only [h10, h11]
    rw [cubicHermite1D_const_mul, cubicHermite1D_deriv_cubic_eq hy]
  simp only [hy_val, hy_der]
  have hmul : ∀ (h h' : ℝ → ℝ) (c : ℝ),
      cubicHermite1D (fun x ↦ h x * c) (fun x ↦ h' x * c) B.x p.1 =
        c * cubicHermite1D h h' B.x p.1 := fun h h' c ↦ by
    simpa only [mul_comm _ c] using cubicHermite1D_const_mul c h h' B.x p.1
  rw [hmul, cubicHermite1D_deriv_cubic_eq hx, mul_comm]

private lemma partialDeriv2D_finset_sum {ι : Type*} (s : Finset ι) (k l : ℕ)
    (F : ι → ℝ × ℝ → ℝ) (hF : ∀ idx ∈ s, ContDiff ℝ (k + l : ℕ) (F idx)) (p : ℝ × ℝ) :
    partialDeriv2D k l (fun q ↦ ∑ idx ∈ s, F idx q) p =
      ∑ idx ∈ s, partialDeriv2D k l (F idx) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using partialDeriv2D_const_mul k l 0 (fun _ ↦ 0) p
  | insert a s ha ih =>
    have hsum_cd : ContDiff ℝ (k + l : ℕ) (fun q ↦ ∑ idx ∈ s, F idx q) :=
      ContDiff.sum fun idx hidx ↦ hF idx (Finset.mem_insert_of_mem hidx)
    have hadd := partialDeriv2D_add (m := k + l) le_rfl isOpen_univ
      (hF a (Finset.mem_insert_self a s)).contDiffOn hsum_cd.contDiffOn (Set.mem_univ p)
    simp only [Finset.sum_insert ha]
    rw [hadd, ih (fun idx hidx ↦ hF idx (Finset.mem_insert_of_mem hidx))]

/-- Degree truncation: every mixed partial derivative `partialDeriv2D k l` of
`bicubicHermite2D f fx fy fxy B` vanishes identically whenever `4 ≤ k ∨ 4 ≤ l`. -/
theorem partialDeriv2D_bicubicHermite2D_eq_zero {k l : ℕ} (hkl : 4 ≤ k ∨ 4 ≤ l)
    (f fx fy fxy : ℝ × ℝ → ℝ) (B : Box2D) (p : ℝ × ℝ) :
    partialDeriv2D k l (bicubicHermite2D f fx fy fxy B) p = 0 := by
  let term : Fin 4 × Fin 4 → ℝ × ℝ → ℝ := fun ab q ↦
    hermiteCornerCoeff f fx fy fxy B ab.1 ab.2 *
      (hermiteBasis1D B.x ab.1 q.1 * hermiteBasis1D B.y ab.2 q.2)
  have heq : bicubicHermite2D f fx fy fxy B =
      fun q ↦ ∑ ab ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), term ab q := by
    ext q; rw [bicubicHermite2D_eq_fin4_sum, ← Finset.sum_product']; rfl
  have hcd : ∀ ab ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), ContDiff ℝ (k + l : ℕ) (term ab) :=
    fun ab _ ↦ contDiff_const.mul
      (((contDiff_hermiteBasis1D B.x ab.1).comp contDiff_fst).mul
        ((contDiff_hermiteBasis1D B.y ab.2).comp contDiff_snd))
  rw [heq, partialDeriv2D_finset_sum _ k l term hcd p]
  refine Finset.sum_eq_zero fun ab _ ↦ ?_
  dsimp only [term]
  rw [partialDeriv2D_const_mul, partialDeriv2D_mul_sep]
  rcases hkl with hk | hl
  · rw [iteratedDeriv_hermiteBasis1D_eq_zero hk, zero_mul, mul_zero]
  · rw [iteratedDeriv_hermiteBasis1D_eq_zero hl, mul_zero, mul_zero]

/-! ### Part 2: Mößner–Reif Theorem 2.1 — uniform bicubic Hermite error bound -/

/-- Univariate Hermite remainder factor `Ω_H(r) = (1 / 24) * r ^ 4`. -/
def hermiteOmega (r : ℝ) : ℝ := (1 / 24) * r ^ 4

theorem hermiteOmega_def (r : ℝ) : hermiteOmega r = (1 / 24) * r ^ 4 := by rfl

/-- `hermiteOmega r` is nonnegative for every `r : ℝ`. -/
theorem hermiteOmega_nonneg (r : ℝ) : 0 ≤ hermiteOmega r := by
  rw [hermiteOmega_def]
  positivity

/-- At radius `0`, `hermiteOmega 0 = 0`. -/
@[simp, grind =] theorem hermiteOmega_zero : hermiteOmega 0 = 0 := by
  rw [hermiteOmega_def]; norm_num

private def extendedBoxNbhd (B : Box2D) (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q ∈ Ω ∧ (B.x.lo, q.2) ∈ Ω ∧ (B.x.hi, q.2) ∈ Ω ∧
    (q.1, B.y.lo) ∈ Ω ∧ (q.1, B.y.hi) ∈ Ω}

private lemma isOpen_extendedBoxNbhd (B : Box2D) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsOpen (extendedBoxNbhd B Ω) :=
  hΩ.inter ((hΩ.preimage (continuous_const.prodMk continuous_snd)).inter
    ((hΩ.preimage (continuous_const.prodMk continuous_snd)).inter
      ((hΩ.preimage (continuous_fst.prodMk continuous_const)).inter
        (hΩ.preimage (continuous_fst.prodMk continuous_const)))))

private lemma subset_extendedBoxNbhd {B : Box2D} {Ω : Set (ℝ × ℝ)} (hB : B.toSet ⊆ Ω) :
    B.toSet ⊆ extendedBoxNbhd B Ω := fun q hq ↦ by
  have hqx : q.1 ∈ B.x.toSet := (Set.mem_prod.mp (B.toSet_def ▸ hq)).1
  have hqy : q.2 ∈ B.y.toSet := (Set.mem_prod.mp (B.toSet_def ▸ hq)).2
  have hxlo : B.x.lo ∈ B.x.toSet := (B.x.mem_toSet_iff _).mpr B.x.mem_lo
  have hxhi : B.x.hi ∈ B.x.toSet := (B.x.mem_toSet_iff _).mpr B.x.mem_hi
  have hylo : B.y.lo ∈ B.y.toSet := (B.y.mem_toSet_iff _).mpr B.y.mem_lo
  have hyhi : B.y.hi ∈ B.y.toSet := (B.y.mem_toSet_iff _).mpr B.y.mem_hi
  have mkB {u v : ℝ} (hu : u ∈ B.x.toSet) (hv : v ∈ B.y.toSet) : (u, v) ∈ B.toSet := by
    rw [B.toSet_def]; exact Set.mk_mem_prod hu hv
  exact ⟨hB hq, hB (mkB hxlo hqy), hB (mkB hxhi hqy), hB (mkB hqx hylo), hB (mkB hqx hyhi)⟩

private lemma deriv_fst_eq_partialDeriv2D {i j m : ℕ} (hij : 1 + i + j ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) {x y : ℝ}
    (hxy : (x, y) ∈ Ω) :
    deriv (fun u ↦ partialDeriv2D i j f (u, y)) x = partialDeriv2D (i + 1) j f (x, y) := by
  simpa [partialDeriv2D_one_zero, Nat.add_comm 1 i] using
    partialDeriv2D_comp (i₁ := 1) (j₁ := 0) (i₂ := i) (j₂ := j) (by omega) hΩ hf hxy

private lemma deriv_snd_eq_partialDeriv2D {i j m : ℕ} (hij : i + (1 + j) ≤ m) {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω) {x y : ℝ}
    (hxy : (x, y) ∈ Ω) :
    deriv (fun v ↦ partialDeriv2D i j f (x, v)) y = partialDeriv2D i (j + 1) f (x, y) := by
  simpa [partialDeriv2D_zero_one, Nat.add_comm 1 j] using
    partialDeriv2D_comp (i₁ := 0) (j₁ := 1) (i₂ := i) (j₂ := j) (by omega) hΩ hf hxy

private lemma iteratedDeriv_fst_partialDeriv2D {k i j m : ℕ} (hij : k + i + j ≤ m)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) :
    iteratedDeriv k (fun u ↦ partialDeriv2D i j f (u, y)) x =
      partialDeriv2D (k + i) j f (x, y) := by
  simpa [partialDeriv2D_fst_eq] using
    partialDeriv2D_comp (i₁ := k) (j₁ := 0) (i₂ := i) (j₂ := j) (by omega) hΩ hf hxy

private lemma iteratedDeriv_snd_partialDeriv2D {l i j m : ℕ} (hij : i + (l + j) ≤ m)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (m : ℕ) f Ω)
    {x y : ℝ} (hxy : (x, y) ∈ Ω) :
    iteratedDeriv l (fun v ↦ partialDeriv2D i j f (x, v)) y =
      partialDeriv2D i (l + j) f (x, y) := by
  simpa [partialDeriv2D_snd_eq] using
    partialDeriv2D_comp (i₁ := 0) (j₁ := l) (i₂ := i) (j₂ := j) (by omega) hΩ hf hxy

private lemma cubicHermite1D_congr_lo_hi {g₁ g₁' g₂ g₂' : ℝ → ℝ} {I : RealInterval}
    (hmid : I.rad = 0 → g₁ I.mid = g₂ I.mid)
    (hlo : g₁ I.lo = g₂ I.lo) (hhi : g₁ I.hi = g₂ I.hi)
    (hdlo : g₁' I.lo = g₂' I.lo) (hdhi : g₁' I.hi = g₂' I.hi) :
    cubicHermite1D g₁ g₁' I = cubicHermite1D g₂ g₂' I := by
  ext x
  by_cases hr : I.rad = 0
  · simp [cubicHermite1D_def, hr, hmid hr]
  · rw [cubicHermite1D_eq_basis_sum, cubicHermite1D_eq_basis_sum, hlo, hhi, hdlo, hdhi]

private lemma yErrSlice_smooth_and_deriv (l : ℕ) (hl : l ≤ 3) {B : Box2D} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 8 f Ω) {y : ℝ} :
    let U := {u : ℝ | (u, y) ∈ extendedBoxNbhd B Ω}
    let hl_fn : ℝ → ℝ := fun u ↦ partialDeriv2D 0 l f (u, y) -
      iteratedDeriv l (cubicHermite1D (fun v ↦ f (u, v))
        (fun v ↦ partialDeriv2D 0 1 f (u, v)) B.y) y
    let hl'_fn : ℝ → ℝ := fun u ↦ partialDeriv2D 1 l f (u, y) -
      iteratedDeriv l (cubicHermite1D (fun v ↦ partialDeriv2D 1 0 f (u, v))
        (fun v ↦ partialDeriv2D 1 1 f (u, v)) B.y) y
    IsOpen U ∧ ContDiffOn ℝ 4 hl_fn U ∧ (∀ u ∈ U, deriv hl_fn u = hl'_fn u) ∧
      (∀ ξ ∈ U, iteratedDeriv 4 hl_fn ξ = partialDeriv2D 4 l f (ξ, y) -
        iteratedDeriv l (cubicHermite1D (fun v ↦ partialDeriv2D 4 0 f (ξ, v))
          (fun v ↦ partialDeriv2D 4 1 f (ξ, v)) B.y) y) := by
  intro U hl_fn hl'_fn
  have hU_open : IsOpen U :=
    (isOpen_extendedBoxNbhd B hΩ).preimage (continuous_id.prodMk continuous_const)
  set c0 := iteratedDeriv l (cubicHermiteBasisVal0 B.y) y
  set c1 := iteratedDeriv l (cubicHermiteBasisVal1 B.y) y
  set d0 := iteratedDeriv l (cubicHermiteBasisDer0 B.y) y
  set d1 := iteratedDeriv l (cubicHermiteBasisDer1 B.y) y
  have hhl_eq : ∀ u : ℝ, hl_fn u = partialDeriv2D 0 l f (u, y) -
      (f (u, B.y.lo) * c0 + f (u, B.y.hi) * c1 +
        partialDeriv2D 0 1 f (u, B.y.lo) * d0 + partialDeriv2D 0 1 f (u, B.y.hi) * d1) :=
    fun u ↦ by dsimp only [hl_fn, c0, c1, d0, d1]; rw [iteratedDeriv_cubicHermite1D_eq_basis_sum]
  have hslice_cd : ∀ {i j : ℕ}, i + j ≤ 4 → ∀ v : ℝ,
      (∀ u ∈ U, (u, v) ∈ Ω) → ContDiffOn ℝ 4 (fun u ↦ partialDeriv2D i j f (u, v)) U :=
    fun {i j} hij v hv ↦ ((contDiffOn_partialDeriv2D (i := i) (j := j) (m := 8)
      (by omega) hΩ hf).of_le (by norm_cast; omega)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn hv
  have hf_0l : ContDiffOn ℝ 4 (fun u ↦ partialDeriv2D 0 l f (u, y)) U :=
    hslice_cd (by omega) y (fun _ hu ↦ hu.1)
  have hf_lo : ContDiffOn ℝ 4 (fun u ↦ f (u, B.y.lo)) U := by
    simpa using hslice_cd (i := 0) (j := 0) (by omega) B.y.lo (fun _ hu ↦ hu.2.2.2.1)
  have hf_hi : ContDiffOn ℝ 4 (fun u ↦ f (u, B.y.hi)) U := by
    simpa using hslice_cd (i := 0) (j := 0) (by omega) B.y.hi (fun _ hu ↦ hu.2.2.2.2)
  have hfy_lo : ContDiffOn ℝ 4 (fun u ↦ partialDeriv2D 0 1 f (u, B.y.lo)) U :=
    hslice_cd (by omega) B.y.lo (fun _ hu ↦ hu.2.2.2.1)
  have hfy_hi : ContDiffOn ℝ 4 (fun u ↦ partialDeriv2D 0 1 f (u, B.y.hi)) U :=
    hslice_cd (by omega) B.y.hi (fun _ hu ↦ hu.2.2.2.2)
  have hsum_cd : ContDiffOn ℝ 4 (fun u ↦ f (u, B.y.lo) * c0 + f (u, B.y.hi) * c1 +
      partialDeriv2D 0 1 f (u, B.y.lo) * d0 + partialDeriv2D 0 1 f (u, B.y.hi) * d1) U :=
    (((hf_lo.mul contDiffOn_const).add (hf_hi.mul contDiffOn_const)).add
      (hfy_lo.mul contDiffOn_const)).add (hfy_hi.mul contDiffOn_const)
  have hhl_cd : ContDiffOn ℝ 4 hl_fn U := (funext hhl_eq) ▸ hf_0l.sub hsum_cd
  refine ⟨hU_open, hhl_cd, fun u hu ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hd_at : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 4 g U → HasDerivAt g (deriv g u) u := fun hg ↦
      ((hg.contDiffAt (hU_open.mem_nhds hu)).differentiableAt (by positivity)).hasDerivAt
    have hd_comb : HasDerivAt (fun x ↦ partialDeriv2D 0 l f (x, y) -
        (f (x, B.y.lo) * c0 + f (x, B.y.hi) * c1 +
          partialDeriv2D 0 1 f (x, B.y.lo) * d0 + partialDeriv2D 0 1 f (x, B.y.hi) * d1))
        (deriv (fun u ↦ partialDeriv2D 0 l f (u, y)) u -
          (deriv (fun u ↦ f (u, B.y.lo)) u * c0 + deriv (fun u ↦ f (u, B.y.hi)) u * c1 +
            deriv (fun u ↦ partialDeriv2D 0 1 f (u, B.y.lo)) u * d0 +
            deriv (fun u ↦ partialDeriv2D 0 1 f (u, B.y.hi)) u * d1)) u :=
      (hd_at hf_0l).sub
        (((((hd_at hf_lo).mul_const c0).add ((hd_at hf_hi).mul_const c1)).add
          ((hd_at hfy_lo).mul_const d0)).add ((hd_at hfy_hi).mul_const d1))
    rw [funext hhl_eq, hd_comb.deriv,
      deriv_fst_eq_partialDeriv2D (m := 8) (by omega) hΩ hf hu.1,
      show deriv (fun u ↦ f (u, B.y.lo)) u = partialDeriv2D 1 0 f (u, B.y.lo) from
        (partialDeriv2D_one_zero f (u, B.y.lo)).symm,
      show deriv (fun u ↦ f (u, B.y.hi)) u = partialDeriv2D 1 0 f (u, B.y.hi) from
        (partialDeriv2D_one_zero f (u, B.y.hi)).symm,
      deriv_fst_eq_partialDeriv2D (m := 8) (by omega) hΩ hf hu.2.2.2.1,
      deriv_fst_eq_partialDeriv2D (m := 8) (by omega) hΩ hf hu.2.2.2.2]
    dsimp only [hl'_fn, c0, c1, d0, d1]
    rw [iteratedDeriv_cubicHermite1D_eq_basis_sum]
  · have hmem : U ∈ 𝓝 ξ := hU_open.mem_nhds hξ
    have hat : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 4 g U → ContDiffAt ℝ 4 g ξ :=
      fun hg ↦ hg.contDiffAt hmem
    have t1 : ContDiffAt ℝ 4 (fun u ↦ f (u, B.y.lo) * c0) ξ :=
      (hat hf_lo).mul contDiffAt_const
    have t2 : ContDiffAt ℝ 4 (fun u ↦ f (u, B.y.hi) * c1) ξ :=
      (hat hf_hi).mul contDiffAt_const
    have t3 : ContDiffAt ℝ 4 (fun u ↦ partialDeriv2D 0 1 f (u, B.y.lo) * d0) ξ :=
      (hat hfy_lo).mul contDiffAt_const
    have t4 : ContDiffAt ℝ 4 (fun u ↦ partialDeriv2D 0 1 f (u, B.y.hi) * d1) ξ :=
      (hat hfy_hi).mul contDiffAt_const
    rw [funext hhl_eq, iteratedDeriv_fun_sub (hat hf_0l) (((t1.add t2).add t3).add t4),
      iteratedDeriv_fun_add ((t1.add t2).add t3) t4,
      iteratedDeriv_fun_add (t1.add t2) t3,
      iteratedDeriv_fun_add t1 t2,
      iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
      iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
      iteratedDeriv_fst_partialDeriv2D (k := 4) (i := 0) (j := l) (m := 8) (by omega) hΩ hf hξ.1,
      show iteratedDeriv 4 (fun u ↦ f (u, B.y.lo)) ξ = partialDeriv2D 4 0 f (ξ, B.y.lo) from
        (partialDeriv2D_fst_eq 4 f (ξ, B.y.lo)).symm,
      show iteratedDeriv 4 (fun u ↦ f (u, B.y.hi)) ξ = partialDeriv2D 4 0 f (ξ, B.y.hi) from
        (partialDeriv2D_fst_eq 4 f (ξ, B.y.hi)).symm,
      iteratedDeriv_fst_partialDeriv2D (k := 4) (i := 0) (j := 1) (m := 8)
        (by omega) hΩ hf hξ.2.2.2.1,
      iteratedDeriv_fst_partialDeriv2D (k := 4) (i := 0) (j := 1) (m := 8)
        (by omega) hΩ hf hξ.2.2.2.2]
    dsimp only [c0, c1, d0, d1]
    rw [iteratedDeriv_cubicHermite1D_eq_basis_sum]

private lemma mk_mem_toSet {B : Box2D} {u v : ℝ} (hu : u ∈ B.x.toSet) (hv : v ∈ B.y.toSet) :
    (u, v) ∈ B.toSet := by
  rw [B.toSet_def]; exact Set.mk_mem_prod hu hv

/-- Mößner–Reif Theorem 2.1 — Uniform Bicubic Hermite Error Bound on a general 2D box `B : Box2D`
(valid for all `B`, including degenerate boxes with `B.x.rad = 0` or `B.y.rad = 0`): if `Ω` is open
with `B.toSet ⊆ Ω`, `f` is `C^8` on `Ω`, and `p ∈ B.toSet`, then
`|f p - bicubicHermiteInterp2D f B p| ≤ Ω_H(r_x) ‖f^(4,0)‖_B + Ω_H(r_y) ‖f^(0,4)‖_B +
Ω_H(r_x) Ω_H(r_y) ‖f^(4,4)‖_B`. -/
theorem abs_sub_bicubicHermiteInterp2D_le {B : Box2D} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    (hB : B.toSet ⊆ Ω) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 8 f Ω) {p : ℝ × ℝ}
    (hp : p ∈ B.toSet) :
    |f p - bicubicHermiteInterp2D f B p| ≤
      hermiteOmega B.x.rad * supNormOn2D (partialDeriv2D 4 0 f) B +
        hermiteOmega B.y.rad * supNormOn2D (partialDeriv2D 0 4 f) B +
        hermiteOmega B.x.rad * hermiteOmega B.y.rad * supNormOn2D (partialDeriv2D 4 4 f) B := by
  rcases p with ⟨x, y⟩
  have hx : x ∈ B.x.toSet := (Set.mem_prod.mp (B.toSet_def ▸ hp)).1
  have hy : y ∈ B.y.toSet := (Set.mem_prod.mp (B.toSet_def ▸ hp)).2
  have hM40_0 : 0 ≤ supNormOn2D (partialDeriv2D 4 0 f) B :=
    supNormOn2D_nonneg ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
  have hM04_0 : 0 ≤ supNormOn2D (partialDeriv2D 0 4 f) B :=
    supNormOn2D_nonneg ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
  have hM44_0 : 0 ≤ supNormOn2D (partialDeriv2D 4 4 f) B :=
    supNormOn2D_nonneg ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
  -- Piece 1: (I - P_x) f at (x, y)
  let g₁ : ℝ → ℝ := fun u ↦ f (u, y)
  have hg₁_deriv : (fun u ↦ partialDeriv2D 1 0 f (u, y)) = deriv g₁ :=
    funext fun u ↦ partialDeriv2D_one_zero f (u, y)
  have hb₁ : |f (x, y) - cubicHermite1D g₁ (fun u ↦ partialDeriv2D 1 0 f (u, y)) B.x x| ≤
      hermiteOmega B.x.rad * supNormOn2D (partialDeriv2D 4 0 f) B := by
    rw [hg₁_deriv, hermiteOmega_def]
    refine abs_sub_cubicHermite1D_le (Ω := {u | (u, y) ∈ Ω})
      (hΩ.preimage (continuous_id.prodMk continuous_const))
      (fun u hu ↦ hB (mk_mem_toSet hu hy))
      ((hf.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hu ↦ hu)
      hM40_0 (fun ξ hξ ↦ ?_) hx
    change |iteratedDeriv 4 (fun u ↦ f (u, y)) ξ| ≤ _
    rw [← partialDeriv2D_fst_eq 4 f (ξ, y)]
    exact abs_le_supNormOn2D ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
      (mk_mem_toSet hξ hy)
  -- Piece 2: (I - P_y) f at (x, y)
  let g₂ : ℝ → ℝ := fun v ↦ f (x, v)
  have hg₂_deriv : (fun v ↦ partialDeriv2D 0 1 f (x, v)) = deriv g₂ :=
    funext fun v ↦ partialDeriv2D_zero_one f (x, v)
  have hb₂ : |f (x, y) - cubicHermite1D g₂ (fun v ↦ partialDeriv2D 0 1 f (x, v)) B.y y| ≤
      hermiteOmega B.y.rad * supNormOn2D (partialDeriv2D 0 4 f) B := by
    rw [hg₂_deriv, hermiteOmega_def]
    refine abs_sub_cubicHermite1D_le (Ω := {v | (x, v) ∈ Ω})
      (hΩ.preimage (continuous_const.prodMk continuous_id))
      (fun v hv ↦ hB (mk_mem_toSet hx hv))
      ((hf.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hv ↦ hv)
      hM04_0 (fun ζ hζ ↦ ?_) hy
    change |iteratedDeriv 4 (fun v ↦ f (x, v)) ζ| ≤ _
    rw [← partialDeriv2D_snd_eq 4 f (x, ζ)]
    exact abs_le_supNormOn2D ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
      (mk_mem_toSet hx hζ)
  -- Piece 3: (I - P_x)(I - P_y) f at (x, y)
  obtain ⟨hU_open, hh0_cd, hh0_deriv, hh0_4⟩ :=
    yErrSlice_smooth_and_deriv 0 (Nat.zero_le 3) hΩ hf (y := y)
  simp only [iteratedDeriv_zero, partialDeriv2D_zero_zero] at hh0_cd hh0_deriv hh0_4
  let h0 : ℝ → ℝ := fun u ↦ f (u, y) -
    cubicHermite1D (fun v ↦ f (u, v)) (fun v ↦ partialDeriv2D 0 1 f (u, v)) B.y y
  let h0' : ℝ → ℝ := fun u ↦ partialDeriv2D 1 0 f (u, y) -
    cubicHermite1D (fun v ↦ partialDeriv2D 1 0 f (u, v))
      (fun v ↦ partialDeriv2D 1 1 f (u, v)) B.y y
  have hsub_U : B.x.toSet ⊆ {u : ℝ | (u, y) ∈ extendedBoxNbhd B Ω} :=
    fun u hu ↦ subset_extendedBoxNbhd hB (mk_mem_toSet hu hy)
  have hcongr_x : cubicHermite1D h0 h0' B.x x = cubicHermite1D h0 (deriv h0) B.x x := by
    refine congrFun (cubicHermite1D_congr_lo_hi (fun _ ↦ rfl) rfl rfl ?_ ?_) x
    · exact (hh0_deriv B.x.lo (hsub_U ((B.x.mem_toSet_iff _).mpr B.x.mem_lo))).symm
    · exact (hh0_deriv B.x.hi (hsub_U ((B.x.mem_toSet_iff _).mpr B.x.mem_hi))).symm
  have hb₃ : |h0 x - cubicHermite1D h0 h0' B.x x| ≤
      hermiteOmega B.x.rad * hermiteOmega B.y.rad * supNormOn2D (partialDeriv2D 4 4 f) B := by
    rw [hcongr_x, hermiteOmega_def B.x.rad, mul_assoc]
    refine abs_sub_cubicHermite1D_le hU_open hsub_U hh0_cd
      (mul_nonneg (hermiteOmega_nonneg B.y.rad) hM44_0) (fun ξ hξ ↦ ?_) hx
    rw [hh0_4 ξ (hsub_U hξ), hermiteOmega_def]
    let g₃ : ℝ → ℝ := fun v ↦ partialDeriv2D 4 0 f (ξ, v)
    have hcongr_y : cubicHermite1D g₃ (fun v ↦ partialDeriv2D 4 1 f (ξ, v)) B.y y =
        cubicHermite1D g₃ (deriv g₃) B.y y := by
      refine congrFun (cubicHermite1D_congr_lo_hi (fun _ ↦ rfl) rfl rfl ?_ ?_) y
      · exact (deriv_snd_eq_partialDeriv2D (m := 8) (by omega) hΩ hf
          (hB (mk_mem_toSet hξ ((B.y.mem_toSet_iff _).mpr B.y.mem_lo)))).symm
      · exact (deriv_snd_eq_partialDeriv2D (m := 8) (by omega) hΩ hf
          (hB (mk_mem_toSet hξ ((B.y.mem_toSet_iff _).mpr B.y.mem_hi)))).symm
    rw [hcongr_y]
    refine abs_sub_cubicHermite1D_le (Ω := {v | (ξ, v) ∈ Ω})
      (hΩ.preimage (continuous_const.prodMk continuous_id))
      (fun v hv ↦ hB (mk_mem_toSet hξ hv))
      (((contDiffOn_partialDeriv2D (i := 4) (j := 0) (m := 8) (by omega) hΩ hf).of_le
        (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hv ↦ hv)
      hM44_0 (fun ζ hζ ↦ ?_) hy
    change |iteratedDeriv 4 (fun v ↦ partialDeriv2D 4 0 f (ξ, v)) ζ| ≤ _
    rw [iteratedDeriv_snd_partialDeriv2D (l := 4) (i := 4) (j := 0) (m := 8)
      (by omega) hΩ hf (hB (mk_mem_toSet hξ hζ))]
    exact abs_le_supNormOn2D ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
      (mk_mem_toSet hξ hζ)
  -- Recombine via (I - P_x P_y) = (I - P_x) + (I - P_y) - (I - P_x)(I - P_y)
  have hsplit : f (x, y) - bicubicHermiteInterp2D f B (x, y) =
      (f (x, y) - cubicHermite1D g₁ (fun u ↦ partialDeriv2D 1 0 f (u, y)) B.x x) +
        h0 x - (h0 x - cubicHermite1D h0 h0' B.x x) := by
    dsimp only [h0, h0', g₁]
    rw [cubicHermite1D_sub, bicubicHermiteInterp2D_def, bicubicHermite2D_def]
    ring
  rw [hsplit]
  have h12 : |(f (x, y) - cubicHermite1D g₁ (fun u ↦ partialDeriv2D 1 0 f (u, y)) B.x x) + h0 x| ≤
      hermiteOmega B.x.rad * supNormOn2D (partialDeriv2D 4 0 f) B +
        hermiteOmega B.y.rad * supNormOn2D (partialDeriv2D 0 4 f) B :=
    (abs_add_le _ _).trans (add_le_add hb₁ hb₂)
  exact (abs_sub _ _).trans (by linarith [h12, hb₃])

/-- Square-box specialization of Mößner–Reif Theorem 2.1 (`B.IsSquare`, common radius
`r = B.x.rad`): `|f p - bicubicHermiteInterp2D f B p| ≤
Ω_H(r) * (‖f^(4,0)‖_B + ‖f^(0,4)‖_B) + Ω_H(r)^2 * ‖f^(4,4)‖_B`. -/
theorem abs_sub_bicubicHermiteInterp2D_le_of_isSquare {B : Box2D} (hsq : B.IsSquare)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 8 f Ω) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |f p - bicubicHermiteInterp2D f B p| ≤
      hermiteOmega B.x.rad *
          (supNormOn2D (partialDeriv2D 4 0 f) B + supNormOn2D (partialDeriv2D 0 4 f) B) +
        hermiteOmega B.x.rad ^ 2 * supNormOn2D (partialDeriv2D 4 4 f) B := by
  have h := abs_sub_bicubicHermiteInterp2D_le hΩ hB hf hp
  rw [← (Box2D.isSquare_iff B).mp hsq] at h
  linarith [show hermiteOmega B.x.rad * hermiteOmega B.x.rad = hermiteOmega B.x.rad ^ 2 by ring]

/-! ### Part 3: Mößner–Reif Theorem 5.1 — mixed partial derivative error bounds -/

/-- Explicit positive width-scaled partial derivative error constant `C_{k, l}` for bicubic
tensor-product Hermite interpolation (`0 ≤ k, l ≤ 3`), built from the univariate constants
`cubicHermiteDerivConst`. -/
def bicubicHermiteDerivConst (k l : ℕ) : ℝ :=
  Max.max (Max.max (cubicHermiteDerivConst k) (cubicHermiteDerivConst l))
    (cubicHermiteDerivConst k * cubicHermiteDerivConst l)

theorem bicubicHermiteDerivConst_def (k l : ℕ) :
    bicubicHermiteDerivConst k l =
      Max.max (Max.max (cubicHermiteDerivConst k) (cubicHermiteDerivConst l))
        (cubicHermiteDerivConst k * cubicHermiteDerivConst l) := by rfl

/-- Strict positivity of `bicubicHermiteDerivConst k l` for all `k, l : ℕ`. -/
theorem bicubicHermiteDerivConst_pos (k l : ℕ) : 0 < bicubicHermiteDerivConst k l := by
  rw [bicubicHermiteDerivConst_def]
  exact lt_of_lt_of_le (cubicHermiteDerivConst_pos k)
    (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Mößner–Reif Theorem 5.1 — Mixed Partial Derivative Error Bound on a non-degenerate box `B`
(`k ≤ 3`, `l ≤ 3`, `0 < B.x.rad`, `0 < B.y.rad`). -/
theorem abs_partialDeriv2D_sub_bicubicHermiteInterp2D_le {k l : ℕ} (hk : k ≤ 3) (hl : l ≤ 3)
    {B : Box2D} (hx_rad : 0 < B.x.rad) (hy_rad : 0 < B.y.rad)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 8 f Ω) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |partialDeriv2D k l f p - partialDeriv2D k l (bicubicHermiteInterp2D f B) p| ≤
      bicubicHermiteDerivConst k l *
        (B.x.wid ^ (4 - k) * supNormOn2D (partialDeriv2D 4 l f) B +
          B.y.wid ^ (4 - l) * supNormOn2D (partialDeriv2D k 4 f) B +
          B.x.wid ^ (4 - k) * B.y.wid ^ (4 - l) * supNormOn2D (partialDeriv2D 4 4 f) B) := by
  rcases p with ⟨x, y⟩
  have hx : x ∈ B.x.toSet := (Set.mem_prod.mp (B.toSet_def ▸ hp)).1
  have hy : y ∈ B.y.toSet := (Set.mem_prod.mp (B.toSet_def ▸ hp)).2
  let Ω' := extendedBoxNbhd B Ω
  have hΩ' : IsOpen Ω' := isOpen_extendedBoxNbhd B hΩ
  have hB' : B.toSet ⊆ Ω' := subset_extendedBoxNbhd hB
  have hp' : (x, y) ∈ Ω' := hB' hp
  let Px : ℝ × ℝ → ℝ := fun q ↦
    cubicHermite1D (fun u ↦ f (u, q.2)) (fun u ↦ partialDeriv2D 1 0 f (u, q.2)) B.x q.1
  let Py : ℝ × ℝ → ℝ := fun q ↦
    cubicHermite1D (fun v ↦ f (q.1, v)) (fun v ↦ partialDeriv2D 0 1 f (q.1, v)) B.y q.2
  let Ey : ℝ × ℝ → ℝ := fun q ↦ f q - Py q
  let PxEy : ℝ × ℝ → ℝ := fun q ↦ Px q - bicubicHermiteInterp2D f B q
  have hPx_cd : ContDiffOn ℝ 7 Px Ω' := by
    have heq : Px = fun q ↦
        f (B.x.lo, q.2) * cubicHermiteBasisVal0 B.x q.1 +
        f (B.x.hi, q.2) * cubicHermiteBasisVal1 B.x q.1 +
        partialDeriv2D 1 0 f (B.x.lo, q.2) * cubicHermiteBasisDer0 B.x q.1 +
        partialDeriv2D 1 0 f (B.x.hi, q.2) * cubicHermiteBasisDer1 B.x q.1 :=
      funext fun q ↦ cubicHermite1D_eq_basis_sum _ _ B.x q.1
    rw [heq]
    have hf7 : ContDiffOn ℝ 7 f Ω := hf.of_le (by norm_num)
    have hfx7 : ContDiffOn ℝ 7 (partialDeriv2D 1 0 f) Ω :=
      contDiffOn_partialDeriv2D (i := 1) (j := 0) (m := 8) (by omega) hΩ hf
    have hsub_xlo : Set.MapsTo (fun q : ℝ × ℝ ↦ (B.x.lo, q.2)) Ω' Ω := fun _ hq ↦ hq.2.1
    have hsub_xhi : Set.MapsTo (fun q : ℝ × ℝ ↦ (B.x.hi, q.2)) Ω' Ω := fun _ hq ↦ hq.2.2.1
    refine ((((hf7.comp (contDiff_const.prodMk contDiff_snd).contDiffOn hsub_xlo).mul
          ((contDiff_cubicHermiteBasisVal0 B.x).comp contDiff_fst).contDiffOn).add
      ((hf7.comp (contDiff_const.prodMk contDiff_snd).contDiffOn hsub_xhi).mul
          ((contDiff_cubicHermiteBasisVal1 B.x).comp contDiff_fst).contDiffOn)).add
      ((hfx7.comp (contDiff_const.prodMk contDiff_snd).contDiffOn hsub_xlo).mul
          ((contDiff_cubicHermiteBasisDer0 B.x).comp contDiff_fst).contDiffOn)).add
      ((hfx7.comp (contDiff_const.prodMk contDiff_snd).contDiffOn hsub_xhi).mul
          ((contDiff_cubicHermiteBasisDer1 B.x).comp contDiff_fst).contDiffOn)
  have hPy_cd : ContDiffOn ℝ 7 Py Ω' := by
    have heq : Py = fun q ↦
        f (q.1, B.y.lo) * cubicHermiteBasisVal0 B.y q.2 +
        f (q.1, B.y.hi) * cubicHermiteBasisVal1 B.y q.2 +
        partialDeriv2D 0 1 f (q.1, B.y.lo) * cubicHermiteBasisDer0 B.y q.2 +
        partialDeriv2D 0 1 f (q.1, B.y.hi) * cubicHermiteBasisDer1 B.y q.2 :=
      funext fun q ↦ cubicHermite1D_eq_basis_sum _ _ B.y q.2
    rw [heq]
    have hf7 : ContDiffOn ℝ 7 f Ω := hf.of_le (by norm_num)
    have hfy7 : ContDiffOn ℝ 7 (partialDeriv2D 0 1 f) Ω :=
      contDiffOn_partialDeriv2D (i := 0) (j := 1) (m := 8) (by omega) hΩ hf
    have hsub_ylo : Set.MapsTo (fun q : ℝ × ℝ ↦ (q.1, B.y.lo)) Ω' Ω := fun _ hq ↦ hq.2.2.2.1
    have hsub_yhi : Set.MapsTo (fun q : ℝ × ℝ ↦ (q.1, B.y.hi)) Ω' Ω := fun _ hq ↦ hq.2.2.2.2
    refine ((((hf7.comp (contDiff_fst.prodMk contDiff_const).contDiffOn hsub_ylo).mul
          ((contDiff_cubicHermiteBasisVal0 B.y).comp contDiff_snd).contDiffOn).add
      ((hf7.comp (contDiff_fst.prodMk contDiff_const).contDiffOn hsub_yhi).mul
          ((contDiff_cubicHermiteBasisVal1 B.y).comp contDiff_snd).contDiffOn)).add
      ((hfy7.comp (contDiff_fst.prodMk contDiff_const).contDiffOn hsub_ylo).mul
          ((contDiff_cubicHermiteBasisDer0 B.y).comp contDiff_snd).contDiffOn)).add
      ((hfy7.comp (contDiff_fst.prodMk contDiff_const).contDiffOn hsub_yhi).mul
          ((contDiff_cubicHermiteBasisDer1 B.y).comp contDiff_snd).contDiffOn)
  have hf7' : ContDiffOn ℝ 7 f Ω' := (hf.of_le (by norm_num)).mono fun _ hq ↦ hq.1
  have hH7' : ContDiffOn ℝ 7 (bicubicHermiteInterp2D f B) Ω' :=
    (contDiff_bicubicHermiteInterp2D f B).contDiffOn
  have hE1_cd : ContDiffOn ℝ 7 (fun q ↦ f q - Px q) Ω' := hf7'.sub hPx_cd
  have hE2_cd : ContDiffOn ℝ 7 Ey Ω' := hf7'.sub hPy_cd
  have hE3_cd : ContDiffOn ℝ 7 (fun q ↦ Ey q - PxEy q) Ω' :=
    hE2_cd.sub (hPx_cd.sub hH7')
  have hdecomp : (fun q ↦ f q - bicubicHermiteInterp2D f B q) =
      fun q ↦ ((f q - Px q) + Ey q) - (Ey q - PxEy q) := by
    ext q; dsimp only [Ey, PxEy]; ring
  have hpd_split : partialDeriv2D k l f (x, y) -
      partialDeriv2D k l (bicubicHermiteInterp2D f B) (x, y) =
      partialDeriv2D k l (fun q ↦ f q - Px q) (x, y) + partialDeriv2D k l Ey (x, y) -
        partialDeriv2D k l (fun q ↦ Ey q - PxEy q) (x, y) := by
    rw [← partialDeriv2D_sub (m := 7) (by omega) hΩ' hf7' hH7' hp', hdecomp,
      partialDeriv2D_sub (m := 7) (by omega) hΩ' (hE1_cd.add hE2_cd) hE3_cd hp',
      partialDeriv2D_add (m := 7) (by omega) hΩ' hE1_cd hE2_cd hp']
  have hM4l_0 : 0 ≤ supNormOn2D (partialDeriv2D 4 l f) B :=
    supNormOn2D_nonneg ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
  have hMk4_0 : 0 ≤ supNormOn2D (partialDeriv2D k 4 f) B :=
    supNormOn2D_nonneg ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
  have hM44_0 : 0 ≤ supNormOn2D (partialDeriv2D 4 4 f) B :=
    supNormOn2D_nonneg ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
  -- Bound Term 1: |partialDeriv2D k l (f - Px) (x, y)|
  have hT1 : |partialDeriv2D k l (fun q ↦ f q - Px q) (x, y)| ≤
      cubicHermiteDerivConst k * B.x.wid ^ (4 - k) * supNormOn2D (partialDeriv2D 4 l f) B := by
    let g₁ : ℝ → ℝ := fun u ↦ partialDeriv2D 0 l f (u, y)
    have hev : (fun u ↦ iteratedDeriv l (fun v ↦ f (u, v) - Px (u, v)) y) =ᶠ[𝓝 x]
        fun u ↦ g₁ u - cubicHermite1D g₁ (deriv g₁) B.x u := by
      filter_upwards [(hΩ'.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp']
        with u hu
      change (u, y) ∈ Ω' at hu
      have hf_at : ContDiffAt ℝ l (fun v ↦ f (u, v)) y :=
        ((hf.contDiffAt (hΩ.mem_nhds hu.1)).of_le (by norm_cast; omega)).comp y
          (contDiff_const.prodMk contDiff_id).contDiffAt
      have hPx_at : ContDiffAt ℝ l (fun v ↦ Px (u, v)) y :=
        ((hPx_cd.contDiffAt (hΩ'.mem_nhds hu)).of_le (by norm_cast; omega)).comp y
          (contDiff_const.prodMk contDiff_id).contDiffAt
      rw [iteratedDeriv_fun_sub hf_at hPx_at, ← partialDeriv2D_snd_eq l f (u, y)]
      congr 1
      have hPx_basis : (fun v ↦ Px (u, v)) = fun v ↦
          f (B.x.lo, v) * cubicHermiteBasisVal0 B.x u +
          f (B.x.hi, v) * cubicHermiteBasisVal1 B.x u +
          partialDeriv2D 1 0 f (B.x.lo, v) * cubicHermiteBasisDer0 B.x u +
          partialDeriv2D 1 0 f (B.x.hi, v) * cubicHermiteBasisDer1 B.x u :=
        funext fun v ↦ cubicHermite1D_eq_basis_sum _ _ B.x u
      have hat_v : ∀ {h : ℝ × ℝ → ℝ}, ContDiffOn ℝ 7 h Ω → ∀ z : ℝ, (z, y) ∈ Ω →
          ∀ c : ℝ, ContDiffAt ℝ l (fun v ↦ h (z, v) * c) y := fun hh z hz c ↦
        (((hh.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast; omega)).comp y
          (contDiff_const.prodMk contDiff_id).contDiffAt).mul contDiffAt_const
      have hf7_Ω := hf.of_le (by norm_num : (7 : ℕ∞ω) ≤ (8 : ℕ))
      have hfx7_Ω := contDiffOn_partialDeriv2D (i := 1) (j := 0) (m := 8) (by omega) hΩ hf
      have a1 := hat_v hf7_Ω B.x.lo hu.2.1 (cubicHermiteBasisVal0 B.x u)
      have a2 := hat_v hf7_Ω B.x.hi hu.2.2.1 (cubicHermiteBasisVal1 B.x u)
      have a3 := hat_v hfx7_Ω B.x.lo hu.2.1 (cubicHermiteBasisDer0 B.x u)
      have a4 := hat_v hfx7_Ω B.x.hi hu.2.2.1 (cubicHermiteBasisDer1 B.x u)
      rw [hPx_basis, iteratedDeriv_fun_add ((a1.add a2).add a3) a4,
        iteratedDeriv_fun_add (a1.add a2) a3, iteratedDeriv_fun_add a1 a2,
        iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
        iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
        ← partialDeriv2D_snd_eq l f (B.x.lo, y), ← partialDeriv2D_snd_eq l f (B.x.hi, y),
        iteratedDeriv_snd_partialDeriv2D (m := 8) (by omega) hΩ hf hu.2.1,
        iteratedDeriv_snd_partialDeriv2D (m := 8) (by omega) hΩ hf hu.2.2.1, Nat.add_zero,
        ← deriv_fst_eq_partialDeriv2D (m := 8) (by omega) hΩ hf hu.2.1,
        ← deriv_fst_eq_partialDeriv2D (m := 8) (by omega) hΩ hf hu.2.2.1,
        ← cubicHermite1D_eq_basis_sum g₁ (deriv g₁) B.x u]
    have hg₁_cd : ContDiffOn ℝ 4 g₁ {u | (u, y) ∈ Ω} :=
      ((contDiffOn_partialDeriv2D (i := 0) (j := l) (m := 8) (by omega) hΩ hf).of_le
        (by norm_cast; omega)).comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hu ↦ hu
    rw [partialDeriv2D_def, hev.iteratedDeriv_eq k,
      iteratedDeriv_fun_sub ((hg₁_cd.contDiffAt
        ((hΩ.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp'.1)).of_le
          (by norm_cast; omega))
        (contDiff_cubicHermite1D g₁ (deriv g₁) B.x).contDiffAt]
    refine abs_iteratedDeriv_sub_cubicHermite1D_le hk hx_rad
      (hΩ.preimage (continuous_id.prodMk continuous_const))
      (fun u hu ↦ hB (mk_mem_toSet hu hy)) hg₁_cd hM4l_0 (fun ξ hξ ↦ ?_) hx
    rw [iteratedDeriv_fst_partialDeriv2D (m := 8) (by omega) hΩ hf (hB (mk_mem_toSet hξ hy))]
    exact abs_le_supNormOn2D ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
      (mk_mem_toSet hξ hy)
  -- Bound Term 2: |partialDeriv2D k l Ey (x, y)| via Clairaut–Schwarz
  have hT2 : |partialDeriv2D k l Ey (x, y)| ≤
      cubicHermiteDerivConst l * B.y.wid ^ (4 - l) * supNormOn2D (partialDeriv2D k 4 f) B := by
    rw [partialDeriv2D_comm_iteratedDeriv (m := 7) (by omega) hΩ' hE2_cd hp']
    let g₂ : ℝ → ℝ := fun v ↦ partialDeriv2D k 0 f (x, v)
    have hev : (fun v ↦ iteratedDeriv k (fun u ↦ Ey (u, v)) x) =ᶠ[𝓝 y]
        fun v ↦ g₂ v - cubicHermite1D g₂ (deriv g₂) B.y v := by
      filter_upwards [(hΩ'.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp']
        with v hv
      change (x, v) ∈ Ω' at hv
      have hf_at : ContDiffAt ℝ k (fun u ↦ f (u, v)) x :=
        ((hf.contDiffAt (hΩ.mem_nhds hv.1)).of_le (by norm_cast; omega)).comp x
          (contDiff_id.prodMk contDiff_const).contDiffAt
      have hPy_at : ContDiffAt ℝ k (fun u ↦ Py (u, v)) x :=
        ((hPy_cd.contDiffAt (hΩ'.mem_nhds hv)).of_le (by norm_cast; omega)).comp x
          (contDiff_id.prodMk contDiff_const).contDiffAt
      rw [iteratedDeriv_fun_sub hf_at hPy_at, ← partialDeriv2D_fst_eq k f (x, v)]
      congr 1
      have hPy_basis : (fun u ↦ Py (u, v)) = fun u ↦
          f (u, B.y.lo) * cubicHermiteBasisVal0 B.y v +
          f (u, B.y.hi) * cubicHermiteBasisVal1 B.y v +
          partialDeriv2D 0 1 f (u, B.y.lo) * cubicHermiteBasisDer0 B.y v +
          partialDeriv2D 0 1 f (u, B.y.hi) * cubicHermiteBasisDer1 B.y v :=
        funext fun u ↦ cubicHermite1D_eq_basis_sum _ _ B.y v
      have hat_u : ∀ {h : ℝ × ℝ → ℝ}, ContDiffOn ℝ 7 h Ω → ∀ z : ℝ, (x, z) ∈ Ω →
          ∀ c : ℝ, ContDiffAt ℝ k (fun u ↦ h (u, z) * c) x := fun hh z hz c ↦
        (((hh.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast; omega)).comp x
          (contDiff_id.prodMk contDiff_const).contDiffAt).mul contDiffAt_const
      have hf7_Ω := hf.of_le (by norm_num : (7 : ℕ∞ω) ≤ (8 : ℕ))
      have hfy7_Ω := contDiffOn_partialDeriv2D (i := 0) (j := 1) (m := 8) (by omega) hΩ hf
      have b1 := hat_u hf7_Ω B.y.lo hv.2.2.2.1 (cubicHermiteBasisVal0 B.y v)
      have b2 := hat_u hf7_Ω B.y.hi hv.2.2.2.2 (cubicHermiteBasisVal1 B.y v)
      have b3 := hat_u hfy7_Ω B.y.lo hv.2.2.2.1 (cubicHermiteBasisDer0 B.y v)
      have b4 := hat_u hfy7_Ω B.y.hi hv.2.2.2.2 (cubicHermiteBasisDer1 B.y v)
      rw [hPy_basis, iteratedDeriv_fun_add ((b1.add b2).add b3) b4,
        iteratedDeriv_fun_add (b1.add b2) b3, iteratedDeriv_fun_add b1 b2,
        iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
        iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
        ← partialDeriv2D_fst_eq k f (x, B.y.lo), ← partialDeriv2D_fst_eq k f (x, B.y.hi),
        iteratedDeriv_fst_partialDeriv2D (m := 8) (by omega) hΩ hf hv.2.2.2.1,
        iteratedDeriv_fst_partialDeriv2D (m := 8) (by omega) hΩ hf hv.2.2.2.2, Nat.add_zero,
        ← deriv_snd_eq_partialDeriv2D (m := 8) (by omega) hΩ hf hv.2.2.2.1,
        ← deriv_snd_eq_partialDeriv2D (m := 8) (by omega) hΩ hf hv.2.2.2.2,
        ← cubicHermite1D_eq_basis_sum g₂ (deriv g₂) B.y v]
    have hg₂_cd : ContDiffOn ℝ 4 g₂ {v | (x, v) ∈ Ω} :=
      ((contDiffOn_partialDeriv2D (i := k) (j := 0) (m := 8) (by omega) hΩ hf).of_le
        (by norm_cast; omega)).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hv ↦ hv
    rw [hev.iteratedDeriv_eq l,
      iteratedDeriv_fun_sub ((hg₂_cd.contDiffAt
        ((hΩ.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp'.1)).of_le
          (by norm_cast; omega))
        (contDiff_cubicHermite1D g₂ (deriv g₂) B.y).contDiffAt]
    refine abs_iteratedDeriv_sub_cubicHermite1D_le hl hy_rad
      (hΩ.preimage (continuous_const.prodMk continuous_id))
      (fun v hv ↦ hB (mk_mem_toSet hx hv)) hg₂_cd hMk4_0 (fun ζ hζ ↦ ?_) hy
    rw [iteratedDeriv_snd_partialDeriv2D (m := 8) (by omega) hΩ hf (hB (mk_mem_toSet hx hζ))]
    exact abs_le_supNormOn2D ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
      (mk_mem_toSet hx hζ)
  -- Bound Term 3: |partialDeriv2D k l (Ey - PxEy) (x, y)|
  obtain ⟨hU_open, hhl_cd, hhl_deriv, hhl_4⟩ := yErrSlice_smooth_and_deriv l hl hΩ hf (y := y)
  let hl_fn : ℝ → ℝ := fun u ↦ partialDeriv2D 0 l f (u, y) -
    iteratedDeriv l (cubicHermite1D (fun v ↦ f (u, v))
      (fun v ↦ partialDeriv2D 0 1 f (u, v)) B.y) y
  let hl'_fn : ℝ → ℝ := fun u ↦ partialDeriv2D 1 l f (u, y) -
    iteratedDeriv l (cubicHermite1D (fun v ↦ partialDeriv2D 1 0 f (u, v))
      (fun v ↦ partialDeriv2D 1 1 f (u, v)) B.y) y
  have hsub_U : B.x.toSet ⊆ {u : ℝ | (u, y) ∈ Ω'} :=
    fun u hu ↦ hB' (mk_mem_toSet hu hy)
  have hT3 : |partialDeriv2D k l (fun q ↦ Ey q - PxEy q) (x, y)| ≤
      cubicHermiteDerivConst k * cubicHermiteDerivConst l *
        B.x.wid ^ (4 - k) * B.y.wid ^ (4 - l) * supNormOn2D (partialDeriv2D 4 4 f) B := by
    have hPxEy_eq : ∀ u v : ℝ, PxEy (u, v) =
        cubicHermite1D (fun s ↦ Ey (s, v))
          (fun s ↦ partialDeriv2D 1 0 f (s, v) -
            cubicHermite1D (fun t ↦ partialDeriv2D 1 0 f (s, t))
              (fun t ↦ partialDeriv2D 1 1 f (s, t)) B.y v) B.x u := fun u v ↦ by
      dsimp only [PxEy, Px, Ey]
      rw [cubicHermite1D_sub, bicubicHermiteInterp2D_def, bicubicHermite2D_def]
    have hcongr_hl : cubicHermite1D hl_fn hl'_fn B.x = cubicHermite1D hl_fn (deriv hl_fn) B.x :=
      cubicHermite1D_congr_lo_hi (fun _ ↦ rfl) rfl rfl
        (hhl_deriv B.x.lo (hsub_U ((B.x.mem_toSet_iff _).mpr B.x.mem_lo))).symm
        (hhl_deriv B.x.hi (hsub_U ((B.x.mem_toSet_iff _).mpr B.x.mem_hi))).symm
    have hev : (fun u ↦ iteratedDeriv l (fun v ↦ Ey (u, v) - PxEy (u, v)) y) =ᶠ[𝓝 x]
        fun u ↦ hl_fn u - cubicHermite1D hl_fn (deriv hl_fn) B.x u := by
      filter_upwards [hU_open.mem_nhds hp'] with u hu
      have hEy_slice : ∀ z : ℝ, (z, y) ∈ Ω' →
          ContDiffAt ℝ l (fun v ↦ Ey (z, v)) y ∧
            iteratedDeriv l (fun v ↦ Ey (z, v)) y = hl_fn z := fun z hz ↦ by
        have hf_at : ContDiffAt ℝ l (fun v ↦ f (z, v)) y :=
          ((hf.contDiffAt (hΩ.mem_nhds hz.1)).of_le (by norm_cast; omega)).comp y
            (contDiff_const.prodMk contDiff_id).contDiffAt
        have hPy_at : ContDiffAt ℝ l (fun v ↦ Py (z, v)) y :=
          (contDiff_cubicHermite1D (fun v ↦ f (z, v))
            (fun v ↦ partialDeriv2D 0 1 f (z, v)) B.y).contDiffAt
        refine ⟨hf_at.sub hPy_at, ?_⟩
        rw [iteratedDeriv_fun_sub hf_at hPy_at, ← partialDeriv2D_snd_eq l f (z, y)]
      have hEyx_slice : ∀ z : ℝ, (z, y) ∈ Ω' →
          ContDiffAt ℝ l (fun v ↦ partialDeriv2D 1 0 f (z, v) -
            cubicHermite1D (fun t ↦ partialDeriv2D 1 0 f (z, t))
              (fun t ↦ partialDeriv2D 1 1 f (z, t)) B.y v) y ∧
          iteratedDeriv l (fun v ↦ partialDeriv2D 1 0 f (z, v) -
            cubicHermite1D (fun t ↦ partialDeriv2D 1 0 f (z, t))
              (fun t ↦ partialDeriv2D 1 1 f (z, t)) B.y v) y = hl'_fn z := fun z hz ↦ by
        have hfx_at : ContDiffAt ℝ l (fun v ↦ partialDeriv2D 1 0 f (z, v)) y :=
          (((contDiffOn_partialDeriv2D (i := 1) (j := 0) (m := 8) (by omega) hΩ hf).contDiffAt
            (hΩ.mem_nhds hz.1)).of_le (by norm_cast; omega)).comp y
            (contDiff_const.prodMk contDiff_id).contDiffAt
        have hH_at := (contDiff_cubicHermite1D (fun t ↦ partialDeriv2D 1 0 f (z, t))
          (fun t ↦ partialDeriv2D 1 1 f (z, t)) B.y (n := l)).contDiffAt (x := y)
        refine ⟨hfx_at.sub hH_at, ?_⟩
        rw [iteratedDeriv_fun_sub hfx_at hH_at,
          iteratedDeriv_snd_partialDeriv2D (m := 8) (by omega) hΩ hf hz.1, Nat.add_zero]
      have hPxEy_at : ContDiffAt ℝ l (fun v ↦ PxEy (u, v)) y :=
        (((hPx_cd.sub hH7').contDiffAt (hΩ'.mem_nhds hu)).of_le (by norm_cast; omega)).comp y
          (contDiff_const.prodMk contDiff_id).contDiffAt
      rw [iteratedDeriv_fun_sub (hEy_slice u hu).1 hPxEy_at, (hEy_slice u hu).2, ← hcongr_hl]
      congr 1
      have hlo' : (B.x.lo, y) ∈ Ω' := hsub_U ((B.x.mem_toSet_iff _).mpr B.x.mem_lo)
      have hhi' : (B.x.hi, y) ∈ Ω' := hsub_U ((B.x.mem_toSet_iff _).mpr B.x.mem_hi)
      have hPxEy_basis : (fun v ↦ PxEy (u, v)) = fun v ↦
          Ey (B.x.lo, v) * cubicHermiteBasisVal0 B.x u +
          Ey (B.x.hi, v) * cubicHermiteBasisVal1 B.x u +
          (partialDeriv2D 1 0 f (B.x.lo, v) -
            cubicHermite1D (fun t ↦ partialDeriv2D 1 0 f (B.x.lo, t))
              (fun t ↦ partialDeriv2D 1 1 f (B.x.lo, t)) B.y v) * cubicHermiteBasisDer0 B.x u +
          (partialDeriv2D 1 0 f (B.x.hi, v) -
            cubicHermite1D (fun t ↦ partialDeriv2D 1 0 f (B.x.hi, t))
              (fun t ↦ partialDeriv2D 1 1 f (B.x.hi, t)) B.y v) * cubicHermiteBasisDer1 B.x u :=
        funext fun v ↦ (hPxEy_eq u v).trans (cubicHermite1D_eq_basis_sum _ _ B.x u)
      have c1 : ContDiffAt ℝ l (fun v ↦ Ey (B.x.lo, v) * cubicHermiteBasisVal0 B.x u) y :=
        (hEy_slice B.x.lo hlo').1.mul contDiffAt_const
      have c2 : ContDiffAt ℝ l (fun v ↦ Ey (B.x.hi, v) * cubicHermiteBasisVal1 B.x u) y :=
        (hEy_slice B.x.hi hhi').1.mul contDiffAt_const
      have c3 : ContDiffAt ℝ l (fun v ↦ (partialDeriv2D 1 0 f (B.x.lo, v) -
          cubicHermite1D (fun t ↦ partialDeriv2D 1 0 f (B.x.lo, t))
            (fun t ↦ partialDeriv2D 1 1 f (B.x.lo, t)) B.y v) * cubicHermiteBasisDer0 B.x u) y :=
        (hEyx_slice B.x.lo hlo').1.mul contDiffAt_const
      have c4 : ContDiffAt ℝ l (fun v ↦ (partialDeriv2D 1 0 f (B.x.hi, v) -
          cubicHermite1D (fun t ↦ partialDeriv2D 1 0 f (B.x.hi, t))
            (fun t ↦ partialDeriv2D 1 1 f (B.x.hi, t)) B.y v) * cubicHermiteBasisDer1 B.x u) y :=
        (hEyx_slice B.x.hi hhi').1.mul contDiffAt_const
      rw [hPxEy_basis, iteratedDeriv_fun_add ((c1.add c2).add c3) c4,
        iteratedDeriv_fun_add (c1.add c2) c3, iteratedDeriv_fun_add c1 c2,
        iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
        iteratedDeriv_mul_const_field, iteratedDeriv_mul_const_field,
        (hEy_slice B.x.lo hlo').2, (hEy_slice B.x.hi hhi').2,
        (hEyx_slice B.x.lo hlo').2, (hEyx_slice B.x.hi hhi').2,
        ← cubicHermite1D_eq_basis_sum hl_fn hl'_fn B.x u]
    rw [partialDeriv2D_def, hev.iteratedDeriv_eq k,
      iteratedDeriv_fun_sub ((hhl_cd.contDiffAt (hU_open.mem_nhds hp')).of_le
        (by norm_cast; omega)) (contDiff_cubicHermite1D hl_fn (deriv hl_fn) B.x).contDiffAt]
    set M_y := cubicHermiteDerivConst l * B.y.wid ^ (4 - l) * supNormOn2D (partialDeriv2D 4 4 f) B
    have hMy_0 : 0 ≤ M_y := mul_nonneg (mul_nonneg (cubicHermiteDerivConst_pos l).le
      (pow_nonneg B.y.wid_nonneg _)) hM44_0
    refine (abs_iteratedDeriv_sub_cubicHermite1D_le hk hx_rad hU_open hsub_U hhl_cd hMy_0
      (fun ξ hξ ↦ ?_) hx).trans_eq (by dsimp only [M_y]; ring)
    rw [hhl_4 ξ (hsub_U hξ)]
    let g₃ : ℝ → ℝ := fun v ↦ partialDeriv2D 4 0 f (ξ, v)
    have h4l_eq : partialDeriv2D 4 l f (ξ, y) = iteratedDeriv l g₃ y := by
      simpa using (iteratedDeriv_snd_partialDeriv2D (i := 4) (j := 0) (l := l) (m := 8)
        (by omega) hΩ hf (hB (mk_mem_toSet hξ hy))).symm
    have hcongr_y : cubicHermite1D g₃ (fun v ↦ partialDeriv2D 4 1 f (ξ, v)) B.y =
        cubicHermite1D g₃ (deriv g₃) B.y :=
      cubicHermite1D_congr_lo_hi (fun _ ↦ rfl) rfl rfl
        (deriv_snd_eq_partialDeriv2D (m := 8) (by omega) hΩ hf
          (hB (mk_mem_toSet hξ ((B.y.mem_toSet_iff _).mpr B.y.mem_lo)))).symm
        (deriv_snd_eq_partialDeriv2D (m := 8) (by omega) hΩ hf
          (hB (mk_mem_toSet hξ ((B.y.mem_toSet_iff _).mpr B.y.mem_hi)))).symm
    rw [h4l_eq, hcongr_y]
    refine abs_iteratedDeriv_sub_cubicHermite1D_le hl hy_rad
      (hΩ.preimage (continuous_const.prodMk continuous_id))
      (fun v hv ↦ hB (mk_mem_toSet hξ hv))
      (((contDiffOn_partialDeriv2D (i := 4) (j := 0) (m := 8) (by omega) hΩ hf).of_le
        (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hv ↦ hv)
      hM44_0 (fun ζ hζ ↦ ?_) hy
    change |iteratedDeriv 4 (fun v ↦ partialDeriv2D 4 0 f (ξ, v)) ζ| ≤ _
    rw [iteratedDeriv_snd_partialDeriv2D (l := 4) (i := 4) (j := 0) (m := 8)
      (by omega) hΩ hf (hB (mk_mem_toSet hξ hζ))]
    exact abs_le_supNormOn2D ((continuousOn_partialDeriv2D (m := 8) (by omega) hΩ hf).mono hB)
      (mk_mem_toSet hξ hζ)
  -- Combine T1, T2, T3 under bicubicHermiteDerivConst k l
  have hc_k : cubicHermiteDerivConst k ≤ bicubicHermiteDerivConst k l :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hc_l : cubicHermiteDerivConst l ≤ bicubicHermiteDerivConst k l :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hc_kl : cubicHermiteDerivConst k * cubicHermiteDerivConst l ≤
      bicubicHermiteDerivConst k l := le_max_right _ _
  have h1' : |partialDeriv2D k l (fun q ↦ f q - Px q) (x, y)| ≤
      bicubicHermiteDerivConst k l *
        (B.x.wid ^ (4 - k) * supNormOn2D (partialDeriv2D 4 l f) B) := by
    refine hT1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hc_k (mul_nonneg (pow_nonneg B.x.wid_nonneg _) hM4l_0)
  have h2' : |partialDeriv2D k l Ey (x, y)| ≤
      bicubicHermiteDerivConst k l *
        (B.y.wid ^ (4 - l) * supNormOn2D (partialDeriv2D k 4 f) B) := by
    refine hT2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hc_l (mul_nonneg (pow_nonneg B.y.wid_nonneg _) hMk4_0)
  have h3' : |partialDeriv2D k l (fun q ↦ Ey q - PxEy q) (x, y)| ≤
      bicubicHermiteDerivConst k l *
        (B.x.wid ^ (4 - k) * B.y.wid ^ (4 - l) * supNormOn2D (partialDeriv2D 4 4 f) B) :=
    hT3.trans (by
      rw [show bicubicHermiteDerivConst k l *
          (B.x.wid ^ (4 - k) * B.y.wid ^ (4 - l) * supNormOn2D (partialDeriv2D 4 4 f) B) =
        bicubicHermiteDerivConst k l * B.x.wid ^ (4 - k) * B.y.wid ^ (4 - l) *
          supNormOn2D (partialDeriv2D 4 4 f) B by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc_kl (pow_nonneg B.x.wid_nonneg _))
          (pow_nonneg B.y.wid_nonneg _)) hM44_0)
  rw [hpd_split]
  have habs_add := abs_add_le (partialDeriv2D k l (fun q ↦ f q - Px q) (x, y))
    (partialDeriv2D k l Ey (x, y))
  exact (abs_sub _ _).trans (by linarith [habs_add, h1', h2', h3'])

/-- Square-box specialization of Mößner–Reif Theorem 5.1 (`k ≤ 3`, `l ≤ 3`, `B.IsSquare`,
`0 < B.x.rad`):
`|f^(k,l)(p) - H^(k,l)(p)| ≤ C_{k,l} * (w^{4-k} ‖f^(4,l)‖_B + w^{4-l} ‖f^(k,4)‖_B +
w^{8-k-l} ‖f^(4,4)‖_B)` where `w = B.wid = 2 * B.x.rad`. -/
theorem abs_partialDeriv2D_sub_bicubicHermiteInterp2D_le_of_isSquare {k l : ℕ}
    (hk : k ≤ 3) (hl : l ≤ 3) {B : Box2D} (hsq : B.IsSquare) (hx_rad : 0 < B.x.rad)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hB : B.toSet ⊆ Ω)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 8 f Ω) {p : ℝ × ℝ} (hp : p ∈ B.toSet) :
    |partialDeriv2D k l f p - partialDeriv2D k l (bicubicHermiteInterp2D f B) p| ≤
      bicubicHermiteDerivConst k l *
        (B.wid ^ (4 - k) * supNormOn2D (partialDeriv2D 4 l f) B +
          B.wid ^ (4 - l) * supNormOn2D (partialDeriv2D k 4 f) B +
          B.wid ^ (8 - k - l) * supNormOn2D (partialDeriv2D 4 4 f) B) := by
  have hy_rad : 0 < B.y.rad := (Box2D.isSquare_iff B).mp hsq ▸ hx_rad
  have h := abs_partialDeriv2D_sub_bicubicHermiteInterp2D_le hk hl hx_rad hy_rad hΩ hB hf hp
  have hwx : B.x.wid = B.wid := by rw [B.x.wid_eq_two_mul_rad, Box2D.wid_of_isSquare hsq]
  have hwy : B.y.wid = B.wid := by
    rw [B.y.wid_eq_two_mul_rad, ← (Box2D.isSquare_iff B).mp hsq, Box2D.wid_of_isSquare hsq]
  have hpow : B.wid ^ (4 - k) * B.wid ^ (4 - l) = B.wid ^ (8 - k - l) := by
    rw [← pow_add, show 4 - k + (4 - l) = 8 - k - l by omega]
  rwa [hwx, hwy, hpow] at h

/-! ### Part 4: Concrete sharpness and exactness witnesses on `Box2D.unitBox` -/

/-- Sharpness witness for `abs_sub_bicubicHermiteInterp2D_le` on `Box2D.unitBox = [-1, 1]^2` at
`(0, 0)` for `f(x, y) = x^4 + y^4`: the error equals `2 = Ω_H(1) * 24 + Ω_H(1) * 24 + 0`. -/
theorem bicubicHermiteInterp2D_sharp_unitBox :
    |(fun p : ℝ × ℝ ↦ p.1 ^ 4 + p.2 ^ 4) (0, 0) -
        bicubicHermiteInterp2D (fun p : ℝ × ℝ ↦ p.1 ^ 4 + p.2 ^ 4) Box2D.unitBox (0, 0)| =
      hermiteOmega 1 * 24 + hermiteOmega 1 * 24 + hermiteOmega 1 * hermiteOmega 1 * 0 := by
  let f : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 4 + p.2 ^ 4
  have hfx : partialDeriv2D 1 0 f = fun p ↦ 4 * p.1 ^ 3 := by
    ext p; rw [partialDeriv2D_one_zero]
    exact (((hasDerivAt_id' p.1).pow 4).add_const (p.2 ^ 4)).deriv.trans (by ring)
  have hfy : partialDeriv2D 0 1 f = fun p ↦ 4 * p.2 ^ 3 := by
    ext p; rw [partialDeriv2D_zero_one]
    exact (((hasDerivAt_id' p.2).pow 4).const_add (p.1 ^ 4)).deriv.trans (by ring)
  have hfxy : partialDeriv2D 1 1 f = fun _ ↦ 0 := by
    ext p; rw [partialDeriv2D_def, show (fun x ↦ iteratedDeriv 1 (fun y ↦ f (x, y)) p.2) =
      fun x ↦ partialDeriv2D 0 1 f (x, p.2) from funext fun x ↦
        (partialDeriv2D_snd_eq 1 f (x, p.2)).symm, hfy, iteratedDeriv_one]
    exact deriv_const p.1 (4 * p.2 ^ 3)
  change |f (0, 0) - bicubicHermiteInterp2D f Box2D.unitBox (0, 0)| = _
  rw [bicubicHermiteInterp2D_def, hfx, hfy, hfxy, bicubicHermite2D_eq_basis_sum]
  dsimp only [f]
  simp only [Box2D.unitBox_x, Box2D.unitBox_y, RealInterval.unitInterval_lo,
    RealInterval.unitInterval_hi, cubicHermiteBasisVal0_def, cubicHermiteBasisVal1_def,
    cubicHermiteBasisDer0_def, cubicHermiteBasisDer1_def, RealInterval.rad_unitInterval,
    RealInterval.mid_unitInterval, one_ne_zero, ↓reduceIte, hermiteOmega_def]
  norm_num

/-- Non-vacuity witness for the mixed cross-remainder term `Ω_H(r_x) Ω_H(r_y) ‖f^(4,4)‖_B` on
`Box2D.unitBox = [-1, 1]^2` at `(0, 0)` for `f(x, y) = x^4 * y^4`: both coordinate slices through
`(0, 0)` vanish identically, yet the error at `(0, 0)` equals `1 = Ω_H(1)^2 * 576`. -/
theorem bicubicHermiteInterp2D_mixed_octic_unitBox :
    |(fun p : ℝ × ℝ ↦ p.1 ^ 4 * p.2 ^ 4) (0, 0) -
        bicubicHermiteInterp2D (fun p : ℝ × ℝ ↦ p.1 ^ 4 * p.2 ^ 4) Box2D.unitBox (0, 0)| =
      hermiteOmega 1 * hermiteOmega 1 * 576 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 4
  have hg' : deriv g = fun t ↦ 4 * t ^ 3 :=
    funext fun t ↦ ((hasDerivAt_id' t).pow 4).deriv.trans (by ring)
  have h10 : partialDeriv2D 1 0 (fun p : ℝ × ℝ ↦ g p.1 * g p.2) =
      fun p ↦ 4 * p.1 ^ 3 * p.2 ^ 4 := by
    ext p; simpa [iteratedDeriv_one, hg', g] using partialDeriv2D_mul_sep 1 0 g g p
  have h01 : partialDeriv2D 0 1 (fun p : ℝ × ℝ ↦ g p.1 * g p.2) =
      fun p ↦ p.1 ^ 4 * (4 * p.2 ^ 3) := by
    ext p; simpa [iteratedDeriv_one, hg', g] using partialDeriv2D_mul_sep 0 1 g g p
  have h11 : partialDeriv2D 1 1 (fun p : ℝ × ℝ ↦ g p.1 * g p.2) =
      fun p ↦ (4 * p.1 ^ 3) * (4 * p.2 ^ 3) := by
    ext p; simpa [iteratedDeriv_one, hg', g] using partialDeriv2D_mul_sep 1 1 g g p
  change |(fun p : ℝ × ℝ ↦ g p.1 * g p.2) (0, 0) -
    bicubicHermiteInterp2D (fun p : ℝ × ℝ ↦ g p.1 * g p.2) Box2D.unitBox (0, 0)| = _
  rw [bicubicHermiteInterp2D_def, h10, h01, h11, bicubicHermite2D_eq_basis_sum]
  dsimp only [g]
  simp only [Box2D.unitBox_x, Box2D.unitBox_y, RealInterval.unitInterval_lo,
    RealInterval.unitInterval_hi, cubicHermiteBasisVal0_def, cubicHermiteBasisVal1_def,
    cubicHermiteBasisDer0_def, cubicHermiteBasisDer1_def, RealInterval.rad_unitInterval,
    RealInterval.mid_unitInterval, one_ne_zero, ↓reduceIte, hermiteOmega_def]
  norm_num

/-- Exact bicubic reproduction witness on `Box2D.unitBox = [-1, 1]^2` for the nontrivial bicubic
monomial `(x, y) ↦ x^3 * y^2`. -/
theorem bicubicHermiteInterp2D_bicubic_exact_unitBox (p : ℝ × ℝ) :
    bicubicHermiteInterp2D (fun q : ℝ × ℝ ↦ q.1 ^ 3 * q.2 ^ 2) Box2D.unitBox p =
      p.1 ^ 3 * p.2 ^ 2 := by
  have hx : 0 < Box2D.unitBox.x.rad := by simp [RealInterval.rad_unitInterval]
  have hy : 0 < Box2D.unitBox.y.rad := by simp [RealInterval.rad_unitInterval]
  simpa using bicubicHermiteInterp2D_sep_cubic_eq hx hy 0 0 0 1 0 0 1 0 p

end

end NumericalAnalysis
