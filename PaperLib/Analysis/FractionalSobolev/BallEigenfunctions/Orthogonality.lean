module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Fractional-Laplacian Ball Eigenfunctions: Definitions, Continuity, and Ball Orthogonality

Defines the radial fractional-Laplacian eigenfunctions on the unit ball `ball 0 1` in
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), their Dyda–Kuznetsov–Kwaśnicki eigenvalues, and the
one-dimensional Mao–Chen–Shen Jacobi eigenfunctions on `(-1, 1)`, and establishes global
continuity (for `s > 0`), `L¹` integrability, and exact unit-ball `L²` orthogonality against
radial Jacobi polynomials `P_q^{(s/2, n/2 - 1)}(2‖x‖^2 - 1)`.

## Main declarations

* `TauCeti.RealFracSobolev.fracBallEigenfun`, `TauCeti.RealFracSobolev.fracBallEigenvalue`,
  `TauCeti.RealFracSobolev.oneDJacobiEigenfun`, `TauCeti.RealFracSobolev.oneDJacobiEigenvalue`,
  `TauCeti.RealFracSobolev.oneDJacobiOddFun`.
* `TauCeti.RealFracSobolev.continuous_fracBallEigenfun`,
  `TauCeti.RealFracSobolev.continuous_oneDJacobiEigenfun`,
  `TauCeti.RealFracSobolev.continuous_oneDJacobiOddFun`,
  `TauCeti.RealFracSobolev.integrable_fracBallEigenfun`,
  `TauCeti.RealFracSobolev.integral_fracBallEigenfun_mul_jacobiPoly_eq`,
  `TauCeti.RealFracSobolev.integral_fracBallEigenfun_mul_jacobiPoly_eq_zero`,
  `TauCeti.RealFracSobolev.integral_fracBallEigenfun_mul_jacobiPoly_sq`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal Nat Real

/-! ### 1. Definitions and Basic Properties -/

section Definitions

/-- Radial fractional-Laplacian eigenfunction on the unit ball of `EuclideanSpace ℝ (Fin n)`:
`φ_{n,m}^{(s)}(x) = (1 - ‖x‖^2)^{s/2} P_m^{(s/2, n/2 - 1)}(2‖x‖^2 - 1)` for `‖x‖ < 1`, extended
by `0` outside `ball 0 1`. -/
def fracBallEigenfun (n m : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖x‖ < 1 then
    (1 - ‖x‖ ^ 2) ^ (s / 2) *
      (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * ‖x‖ ^ 2 - 1)
  else 0

/-- Definitional unfolding of `fracBallEigenfun`. -/
theorem fracBallEigenfun_def (n m : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    fracBallEigenfun n m s x =
      if ‖x‖ < 1 then
        (1 - ‖x‖ ^ 2) ^ (s / 2) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * ‖x‖ ^ 2 - 1)
      else 0 := rfl

/-- Evaluation of `fracBallEigenfun` inside `ball 0 1`. -/
@[simp, grind =]
theorem fracBallEigenfun_apply_of_norm_lt {n m : ℕ} {s : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    fracBallEigenfun n m s x =
      (1 - ‖x‖ ^ 2) ^ (s / 2) *
        (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * ‖x‖ ^ 2 - 1) := by
  simp [fracBallEigenfun_def, hx]

/-- Vanishing of `fracBallEigenfun` outside `ball 0 1`. -/
@[simp, grind =]
theorem fracBallEigenfun_apply_of_one_le_norm {n m : ℕ} {s : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : 1 ≤ ‖x‖) :
    fracBallEigenfun n m s x = 0 := by
  simp [fracBallEigenfun_def, not_lt.mpr hx]

/-- Dyda–Kuznetsov–Kwaśnicki eigenvalue
`μ_{n,m}^{(s)} = 2^s Γ(s/2 + m + 1) Γ((s + n)/2 + m) / (m! Γ(n/2 + m))`. -/
def fracBallEigenvalue (n m : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ s * Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + (n : ℝ)) / 2 + (m : ℝ)) /
    ((m ! : ℝ) * Real.Gamma ((n : ℝ) / 2 + (m : ℝ)))

/-- Definitional unfolding of `fracBallEigenvalue`. -/
theorem fracBallEigenvalue_def (n m : ℕ) (s : ℝ) :
    fracBallEigenvalue n m s =
      (2 : ℝ) ^ s * Real.Gamma (s / 2 + (m : ℝ) + 1) * Real.Gamma ((s + (n : ℝ)) / 2 + (m : ℝ)) /
        ((m ! : ℝ) * Real.Gamma ((n : ℝ) / 2 + (m : ℝ))) := rfl

/-- Positivity of `fracBallEigenvalue` for `n ≥ 1` and `s > -1` (or `s > -2` when `2 ≤ n` or
`m ≥ 1`). -/
theorem fracBallEigenvalue_pos {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {s : ℝ} (hs : -1 < s) :
    0 < fracBallEigenvalue n m s := by
  rw [fracBallEigenvalue_def]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < Real.Gamma (s / 2 + (m : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h2 : 0 < Real.Gamma ((s + (n : ℝ)) / 2 + (m : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h3 : 0 < Real.Gamma ((n : ℝ) / 2 + (m : ℝ)) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  positivity

/-- One-dimensional Mao–Chen–Shen eigenfunction
`J_m^{s/2}(t) = (1 - t^2)^{s/2} P_m^{(s/2, s/2)}(t)` for `|t| < 1`, extended by `0`. -/
def oneDJacobiEigenfun (m : ℕ) (s t : ℝ) : ℝ :=
  if |t| < 1 then
    (1 - t ^ 2) ^ (s / 2) * (jacobiPoly ℝ (s / 2) (s / 2) m).eval t
  else 0

/-- Definitional unfolding of `oneDJacobiEigenfun`. -/
theorem oneDJacobiEigenfun_def (m : ℕ) (s t : ℝ) :
    oneDJacobiEigenfun m s t =
      if |t| < 1 then
        (1 - t ^ 2) ^ (s / 2) * (jacobiPoly ℝ (s / 2) (s / 2) m).eval t
      else 0 := rfl

/-- Evaluation of `oneDJacobiEigenfun` on `(-1, 1)`. -/
@[simp, grind =]
theorem oneDJacobiEigenfun_apply_of_abs_lt {m : ℕ} {s t : ℝ} (ht : |t| < 1) :
    oneDJacobiEigenfun m s t =
      (1 - t ^ 2) ^ (s / 2) * (jacobiPoly ℝ (s / 2) (s / 2) m).eval t := by
  simp [oneDJacobiEigenfun_def, ht]

/-- Vanishing of `oneDJacobiEigenfun` outside `(-1, 1)`. -/
@[simp, grind =]
theorem oneDJacobiEigenfun_apply_of_one_le_abs {m : ℕ} {s t : ℝ} (ht : 1 ≤ |t|) :
    oneDJacobiEigenfun m s t = 0 := by
  simp [oneDJacobiEigenfun_def, not_lt.mpr ht]

/-- One-dimensional Mao–Chen–Shen eigenvalue `λ_m^{(s)} = Γ(m + s + 1) / m!`. -/
def oneDJacobiEigenvalue (m : ℕ) (s : ℝ) : ℝ :=
  Real.Gamma ((m : ℝ) + s + 1) / (m ! : ℝ)

/-- Definitional unfolding of `oneDJacobiEigenvalue`. -/
theorem oneDJacobiEigenvalue_def (m : ℕ) (s : ℝ) :
    oneDJacobiEigenvalue m s = Real.Gamma ((m : ℝ) + s + 1) / (m ! : ℝ) := rfl

/-- Positivity of `oneDJacobiEigenvalue` for `s > -1`. -/
theorem oneDJacobiEigenvalue_pos (m : ℕ) {s : ℝ} (hs : -1 < s) :
    0 < oneDJacobiEigenvalue m s := by
  rw [oneDJacobiEigenvalue_def]
  have h1 : 0 < Real.Gamma ((m : ℝ) + s + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
  positivity

/-- One-dimensional odd radial Jacobi function
`(1 - t^2)_+^{s/2} * t * P_m^{(s/2, 1/2)}(2t^2 - 1)` for odd-indexed 1D eigenfunctions. -/
def oneDJacobiOddFun (m : ℕ) (s t : ℝ) : ℝ :=
  if |t| < 1 then
    (1 - t ^ 2) ^ (s / 2) * t * (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * t ^ 2 - 1)
  else 0

/-- Definitional unfolding of `oneDJacobiOddFun`. -/
theorem oneDJacobiOddFun_def (m : ℕ) (s t : ℝ) :
    oneDJacobiOddFun m s t =
      if |t| < 1 then
        (1 - t ^ 2) ^ (s / 2) * t * (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * t ^ 2 - 1)
      else 0 := rfl

/-- Evaluation of `oneDJacobiOddFun` on `(-1, 1)`. -/
@[simp, grind =]
theorem oneDJacobiOddFun_apply_of_abs_lt {m : ℕ} {s t : ℝ} (ht : |t| < 1) :
    oneDJacobiOddFun m s t =
      (1 - t ^ 2) ^ (s / 2) * t * (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * t ^ 2 - 1) := by
  simp [oneDJacobiOddFun_def, ht]

/-- Vanishing of `oneDJacobiOddFun` outside `(-1, 1)`. -/
@[simp, grind =]
theorem oneDJacobiOddFun_apply_of_one_le_abs {m : ℕ} {s t : ℝ} (ht : 1 ≤ |t|) :
    oneDJacobiOddFun m s t = 0 := by
  simp [oneDJacobiOddFun_def, not_lt.mpr ht]

end Definitions

/-! ### 2. Continuity and Unit-Ball `L²` Orthogonality -/

section BallOrthogonality

/-- Global continuity of `fracBallEigenfun n m s` when `0 < s`. -/
theorem continuous_fracBallEigenfun (n m : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous (fracBallEigenfun n m s) := by
  have hs2 : s / 2 ≠ 0 := by positivity
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
      (max 0 (1 - ‖x‖ ^ 2)) ^ (s / 2) *
        (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * ‖x‖ ^ 2 - 1)) := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (max 0 (1 - ‖x‖ ^ 2)) ^ (s / 2)) :=
      (continuous_const.max (continuous_const.sub (continuous_norm.pow 2))).rpow_const
        fun _ ↦ Or.inr (by positivity)
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * ‖x‖ ^ 2 - 1)) :=
      (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).continuous.comp
        ((continuous_const.mul (continuous_norm.pow 2)).sub continuous_const)
    exact h1.mul h2
  refine hcont.congr fun x ↦ ?_
  by_cases hx : ‖x‖ < 1
  · have hnn : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [fracBallEigenfun_apply_of_norm_lt hx, max_eq_right hnn]
  · have hle : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith [not_lt.mp hx]
    rw [fracBallEigenfun_apply_of_one_le_norm (not_lt.mp hx), max_eq_left hle,
      Real.zero_rpow hs2, zero_mul]

/-- Global continuity of `oneDJacobiEigenfun m s` when `0 < s`. -/
theorem continuous_oneDJacobiEigenfun (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous (oneDJacobiEigenfun m s) := by
  have hs2 : s / 2 ≠ 0 := by positivity
  have hcont : Continuous (fun t : ℝ ↦
      (max 0 (1 - t ^ 2)) ^ (s / 2) * (jacobiPoly ℝ (s / 2) (s / 2) m).eval t) :=
    ((continuous_const.max (continuous_const.sub (continuous_pow 2))).rpow_const
      fun _ ↦ Or.inr (by positivity)).mul (jacobiPoly ℝ (s / 2) (s / 2) m).continuous
  refine hcont.congr fun t ↦ ?_
  by_cases ht : |t| < 1
  · have htsq : t ^ 2 < 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    rw [oneDJacobiEigenfun_apply_of_abs_lt ht, max_eq_right (by linarith)]
  · have htsq : 1 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [not_lt.mp ht]
    rw [oneDJacobiEigenfun_apply_of_one_le_abs (not_lt.mp ht), max_eq_left (by linarith),
      Real.zero_rpow hs2, zero_mul]

/-- Global continuity of `oneDJacobiOddFun m s` when `0 < s`. -/
theorem continuous_oneDJacobiOddFun (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Continuous (oneDJacobiOddFun m s) := by
  have hs2 : s / 2 ≠ 0 := by positivity
  have hcont : Continuous (fun t : ℝ ↦
      (max 0 (1 - t ^ 2)) ^ (s / 2) * t *
        (jacobiPoly ℝ (s / 2) (1 / 2) m).eval (2 * t ^ 2 - 1)) :=
    (((continuous_const.max (continuous_const.sub (continuous_pow 2))).rpow_const
      fun _ ↦ Or.inr (by positivity)).mul continuous_id).mul
      ((jacobiPoly ℝ (s / 2) (1 / 2) m).continuous.comp
        ((continuous_const.mul (continuous_pow 2)).sub continuous_const))
  refine hcont.congr fun t ↦ ?_
  by_cases ht : |t| < 1
  · have htsq : t ^ 2 < 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    rw [oneDJacobiOddFun_apply_of_abs_lt ht, max_eq_right (by linarith)]
  · have htsq : 1 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [not_lt.mp ht]
    rw [oneDJacobiOddFun_apply_of_one_le_abs (not_lt.mp ht), max_eq_left (by linarith),
      Real.zero_rpow hs2, zero_mul, zero_mul]

/-- Substitution `t = 2 * r ^ 2 - 1` on `Ioo 0 1` to `Ioo (-1) 1`. -/
theorem setIntegral_Ioo_two_mul_sq_sub_one {f : ℝ → ℝ} :
    ∫ r in Ioo (0 : ℝ) 1, f (2 * r ^ 2 - 1) * (4 * r) = ∫ t in Ioo (-1 : ℝ) 1, f t := by
  let psi : ℝ → ℝ := fun r ↦ 2 * r ^ 2 - 1
  have himg : psi '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioo, psi]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨ht1, ht2⟩
      refine ⟨Real.sqrt ((t + 1) / 2), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
      · rw [Real.sq_sqrt (by linarith)]; ring
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt psi (4 * r) (Ioo 0 1) r := fun r _ ↦
    ((((hasDerivAt_pow 2 r).const_mul 2).sub_const 1).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn psi (Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    dsimp only [psi] at h
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by linarith
    nlinarith [hr₁.1, hr₂.1]
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj f
  rw [himg] at hcov
  calc ∫ r in Ioo (0 : ℝ) 1, f (2 * r ^ 2 - 1) * (4 * r)
      = ∫ r in Ioo (0 : ℝ) 1, |4 * r| • f (psi r) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [smul_eq_mul, abs_of_pos (by linarith [hr.1]), mul_comm]
    _ = ∫ t in Ioo (-1 : ℝ) 1, f t := hcov.symm

/-- Integrability version of `t = 2 * r ^ 2 - 1` from `Ioo (-1) 1` to `Ioo 0 1`. -/
theorem integrableOn_Ioo_two_mul_sq_sub_one {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (-1 : ℝ) 1) volume) :
    IntegrableOn (fun r : ℝ ↦ f (2 * r ^ 2 - 1) * (4 * r)) (Ioo (0 : ℝ) 1) volume := by
  let psi : ℝ → ℝ := fun r ↦ 2 * r ^ 2 - 1
  have himg : psi '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 1 := by
    ext t
    simp only [mem_image, mem_Ioo, psi]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨ht1, ht2⟩
      refine ⟨Real.sqrt ((t + 1) / 2), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
      · rw [Real.sq_sqrt (by linarith)]; ring
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt psi (4 * r) (Ioo 0 1) r := fun r _ ↦
    ((((hasDerivAt_pow 2 r).const_mul 2).sub_const 1).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn psi (Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    dsimp only [psi] at h
    have hsq : r₁ ^ 2 = r₂ ^ 2 := by linarith
    nlinarith [hr₁.1, hr₂.1]
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj f
  rw [himg] at hiff
  refine (hiff.mp hf).congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [smul_eq_mul, abs_of_pos (by linarith [hr.1]), mul_comm]

/-- Substitution `u = r ^ 2` on `Ioo 0 1`:
`∫ r in Ioo 0 1, (2 * r) • f (r ^ 2) = ∫ u in Ioo 0 1, f u`. -/
theorem setIntegral_Ioo_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} :
    ∫ r in Ioo (0 : ℝ) 1, (2 * r) • f (r ^ 2) = ∫ u in Ioo (0 : ℝ) 1, f u := by
  let psi : ℝ → ℝ := fun r ↦ r ^ 2
  have himg : psi '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioo, psi]
    constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; exact ⟨sq_pos_of_pos hr0, by nlinarith⟩
    · rintro ⟨hu0, hu1⟩
      refine ⟨Real.sqrt u, ⟨Real.sqrt_pos.mpr hu0, ?_⟩, Real.sq_sqrt hu0.le⟩
      rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hu1
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt psi (2 * r) (Ioo 0 1) r := fun r _ ↦
    ((hasDerivAt_pow 2 r).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : InjOn psi (Ioo (0 : ℝ) 1) := fun r₁ hr₁ r₂ hr₂ h ↦ by
    dsimp only [psi] at h; nlinarith [hr₁.1, hr₂.1]
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj f
  rw [himg] at hcov
  calc ∫ r in Ioo (0 : ℝ) 1, (2 * r) • f (r ^ 2)
      = ∫ r in Ioo (0 : ℝ) 1, |2 * r| • f (psi r) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [abs_of_pos (by linarith [hr.1])]
    _ = ∫ u in Ioo (0 : ℝ) 1, f u := hcov.symm

private lemma nontrivial_euclideanFin {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)

private lemma integrableOn_ball_fracBallEigenfun_mul_jacobiPoly {n : ℕ} (hn : 1 ≤ n)
    (m q : ℕ) {s : ℝ} (hs : -2 < s) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      fracBallEigenfun n m s x *
        (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * ‖x‖ ^ 2 - 1))
      (ball 0 1) volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin hn
  have hα : -1 < s / 2 := by linarith
  have hβ : -1 < (n : ℝ) / 2 - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (s / 2) * (1 + t) ^ ((n : ℝ) / 2 - 1) *
    (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval t *
    (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval t
  have hg_int : IntegrableOn g (Ioo (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
      (intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi hα hβ m q)
  have hr_int : IntegrableOn (fun r : ℝ ↦
      (2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1) * (g (2 * r ^ 2 - 1) * (4 * r)))
      (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_Ioo_two_mul_sq_sub_one hg_int).const_mul ((2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1))
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * ((1 - r ^ 2) ^ (s / 2) *
      (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
      (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * r ^ 2 - 1))) (Ioo 0 1) volume := by
    refine hr_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    have hr0 : 0 < r := hr.1
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
    dsimp only [g]
    rw [show 1 - (2 * r ^ 2 - 1) = 2 * (1 - r ^ 2) by ring,
      show 1 + (2 * r ^ 2 - 1) = 2 * r ^ 2 by ring,
      Real.mul_rpow two_pos.le h1r2.le, Real.mul_rpow two_pos.le (sq_nonneg r),
      ← Real.rpow_natCast r (n - 1), ← Real.rpow_two r, ← Real.rpow_mul hr0.le,
      Real.rpow_two r]
    have hpow2 : (2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1) * (2 : ℝ) ^ (s / 2) *
        (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * 4 = 1 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      rw [h4, mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      have hexp : -((n : ℝ) + s) / 2 - 1 + s / 2 + ((n : ℝ) / 2 - 1 + 2) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hpowr : r ^ (2 * ((n : ℝ) / 2 - 1)) * r = r ^ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      calc r ^ (2 * ((n : ℝ) / 2 - 1)) * r
          = r ^ (2 * ((n : ℝ) / 2 - 1)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (2 * ((n : ℝ) / 2 - 1) + 1) := (Real.rpow_add hr0 _ _).symm
        _ = r ^ ((n : ℝ) - 1) := by congr 1; ring
    have heq : (2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1) *
        ((2 : ℝ) ^ (s / 2) * (1 - r ^ 2) ^ (s / 2) *
          ((2 : ℝ) ^ ((n : ℝ) / 2 - 1) * r ^ (2 * ((n : ℝ) / 2 - 1))) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * r ^ 2 - 1) * (4 * r)) =
        ((2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1) * (2 : ℝ) ^ (s / 2) *
          (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * 4) *
        ((r ^ (2 * ((n : ℝ) / 2 - 1)) * r) * ((1 - r ^ 2) ^ (s / 2) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * r ^ 2 - 1))) := by ring
    exact heq.trans (by rw [hpow2, one_mul, hpowr])
  have hball := (TauCeti.integrableOn_fun_norm_sub_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f := fun r : ℝ ↦ (1 - r ^ 2) ^ (s / 2) *
      (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
      (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * r ^ 2 - 1))
    (c := 0) (r := 1)).mpr (by simpa [finrank_euclideanSpace_fin, smul_eq_mul] using hrad_int)
  refine hball.congr_fun (fun x hx ↦ ?_) measurableSet_ball
  have hx1 : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  dsimp only
  simp_rw [sub_zero]
  rw [fracBallEigenfun_apply_of_norm_lt hx1, mul_assoc]

/-- Exact unit-ball pairing between `fracBallEigenfun n m s` and `P_q^{(s/2, n/2 - 1)}(2‖x‖^2 - 1)`
in terms of the 1D Jacobi inner product. -/
theorem integral_fracBallEigenfun_mul_jacobiPoly_eq {n : ℕ} (hn : 1 ≤ n) (m q : ℕ) {s : ℝ}
    (hs : -2 < s) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        fracBallEigenfun n m s x *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * ‖x‖ ^ 2 - 1) =
      (Real.pi ^ ((n : ℝ) / 2) / ((2 : ℝ) ^ (((n : ℝ) + s) / 2) * Real.Gamma ((n : ℝ) / 2))) *
        ∫ t in (-1 : ℝ)..1, (1 - t) ^ (s / 2) * (1 + t) ^ ((n : ℝ) / 2 - 1) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval t *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval t := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanFin hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΓ_pos : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hint := integrableOn_ball_fracBallEigenfun_mul_jacobiPoly hn m q hs
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin]
  have hsphere : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ (n - 1) • ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fracBallEigenfun n m s (r • (θ : EuclideanSpace ℝ (Fin n))) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval
            (2 * ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ 2 - 1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        (2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1)) *
        (((1 - (2 * r ^ 2 - 1)) ^ (s / 2) * (1 + (2 * r ^ 2 - 1)) ^ ((n : ℝ) / 2 - 1) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * r ^ 2 - 1)) * (4 * r)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
    have hconst : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        fracBallEigenfun n m s (r • (θ : EuclideanSpace ℝ (Fin n))) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval
            (2 * ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ ^ 2 - 1) =
        (1 - r ^ 2) ^ (s / 2) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * r ^ 2 - 1) := fun θ ↦ by
      rw [fracBallEigenfun_apply_of_norm_lt (by rw [hnorm θ]; exact hr.2), hnorm θ]
    simp_rw [hconst, integral_const, measureReal_def, TauCeti.toSphere_volume_apply_univ,
      finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg zero_le_two
        (Real.rpow_nonneg Real.pi_pos.le _)) hΓ_pos.le), smul_eq_mul]
    have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.2]
    rw [show 1 - (2 * r ^ 2 - 1) = 2 * (1 - r ^ 2) by ring,
      show 1 + (2 * r ^ 2 - 1) = 2 * r ^ 2 by ring,
      Real.mul_rpow two_pos.le h1r2.le, Real.mul_rpow two_pos.le (sq_nonneg r),
      ← Real.rpow_natCast r (n - 1), ← Real.rpow_two r, ← Real.rpow_mul hr0.le,
      Real.rpow_two r]
    have hpow2 : (2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1) * (2 : ℝ) ^ (s / 2) *
        (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * 4 = 1 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      rw [h4, mul_assoc, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      have hexp : -((n : ℝ) + s) / 2 - 1 + s / 2 + ((n : ℝ) / 2 - 1 + 2) = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hpowr : r ^ (2 * ((n : ℝ) / 2 - 1)) * r = r ^ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      calc r ^ (2 * ((n : ℝ) / 2 - 1)) * r
          = r ^ (2 * ((n : ℝ) / 2 - 1)) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (2 * ((n : ℝ) / 2 - 1) + 1) := (Real.rpow_add hr0 _ _).symm
        _ = r ^ ((n : ℝ) - 1) := by congr 1; ring
    calc r ^ ((n - 1 : ℕ) : ℝ) *
          ((2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
            ((1 - r ^ 2) ^ (s / 2) *
              (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
              (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * r ^ 2 - 1)))
        = (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) * 1 *
            (r ^ ((n - 1 : ℕ) : ℝ) * (1 - r ^ 2) ^ (s / 2) *
              (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
              (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * r ^ 2 - 1)) := by ring
      _ = (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)) *
            ((2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1) * (2 : ℝ) ^ (s / 2) *
              (2 : ℝ) ^ ((n : ℝ) / 2 - 1) * 4) *
            ((r ^ (2 * ((n : ℝ) / 2 - 1)) * r) * (1 - r ^ 2) ^ (s / 2) *
              (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * r ^ 2 - 1) *
              (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * r ^ 2 - 1)) := by
            rw [hpow2, hpowr]
      _ = _ := by ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioo hsphere, integral_const_mul,
    setIntegral_Ioo_two_mul_sq_sub_one (f := fun t : ℝ ↦
      (1 - t) ^ (s / 2) * (1 + t) ^ ((n : ℝ) / 2 - 1) *
        (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval t *
        (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval t),
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  congr 1
  have h2pow : 2 * (2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1) = (2 : ℝ) ^ (-(((n : ℝ) + s) / 2)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
    rw [← Real.rpow_add two_pos]
    congr 1; ring
  rw [Real.rpow_neg two_pos.le] at h2pow
  calc 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
        (2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1)
      = (2 * (2 : ℝ) ^ (-((n : ℝ) + s) / 2 - 1)) * Real.pi ^ ((n : ℝ) / 2) /
          Real.Gamma ((n : ℝ) / 2) := by ring
    _ = ((2 : ℝ) ^ (((n : ℝ) + s) / 2))⁻¹ * Real.pi ^ ((n : ℝ) / 2) /
          Real.Gamma ((n : ℝ) / 2) := by rw [h2pow]
    _ = _ := by ring

/-- **Ball orthogonality** for distinct degrees `m ≠ q` (`1 ≤ n`, `-2 < s`):
`∫ x in ball 0 1, φ_{n,m}^{(s)}(x) P_q^{(s/2, n/2 - 1)}(2‖x‖^2 - 1) = 0`. -/
theorem integral_fracBallEigenfun_mul_jacobiPoly_eq_zero {n : ℕ} (hn : 1 ≤ n) {m q : ℕ}
    (hmq : m ≠ q) {s : ℝ} (hs : -2 < s) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        fracBallEigenfun n m s x *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) q).eval (2 * ‖x‖ ^ 2 - 1) = 0 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [integral_fracBallEigenfun_mul_jacobiPoly_eq hn m q hs,
    integral_jacobiPoly_mul_eq_zero (by linarith) (by linarith) hmq, mul_zero]

/-- **Exact ball squared norm** for `m = q` (`1 ≤ n`, `-1 < s`):
`∫ x in ball 0 1, φ_{n,m}^{(s)}(x) P_m^{(s/2, n/2 - 1)}(2‖x‖^2 - 1)` equals the closed-form
Gamma ratio `(π^{n/2} / (2^{(n+s)/2} Γ(n/2))) * γ_m^{(s/2, n/2 - 1)}`. -/
theorem integral_fracBallEigenfun_mul_jacobiPoly_sq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {s : ℝ}
    (hs : -1 < s) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        fracBallEigenfun n m s x *
          (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval (2 * ‖x‖ ^ 2 - 1) =
      (Real.pi ^ ((n : ℝ) / 2) / ((2 : ℝ) ^ (((n : ℝ) + s) / 2) * Real.Gamma ((n : ℝ) / 2))) *
        ((2 : ℝ) ^ ((s + (n : ℝ)) / 2) / (2 * (m : ℝ) + (s + (n : ℝ)) / 2) *
          (Real.Gamma ((m : ℝ) + s / 2 + 1) * Real.Gamma ((m : ℝ) + (n : ℝ) / 2) /
            (Real.Gamma ((m : ℝ) + (s + (n : ℝ)) / 2) * (m ! : ℝ)))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcond : m ≠ 0 ∨ s / 2 + ((n : ℝ) / 2 - 1) + 1 ≠ 0 := Or.inr (by linarith)
  have hsq := integral_jacobiPoly_sq (α := s / 2) (β := (n : ℝ) / 2 - 1)
    (by linarith) (by linarith) m hcond
  have heq1 : (fun t : ℝ ↦ (1 - t) ^ (s / 2) * (1 + t) ^ ((n : ℝ) / 2 - 1) *
      (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval t *
      (jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval t) =
      fun t : ℝ ↦ (1 - t) ^ (s / 2) * (1 + t) ^ ((n : ℝ) / 2 - 1) *
        ((jacobiPoly ℝ (s / 2) ((n : ℝ) / 2 - 1) m).eval t) ^ 2 := by
    ext t; ring
  rw [integral_fracBallEigenfun_mul_jacobiPoly_eq hn m m (by linarith), heq1, hsq]
  congr 1
  have ha : s / 2 + ((n : ℝ) / 2 - 1) + 1 = (s + (n : ℝ)) / 2 := by ring
  have hb : 2 * (m : ℝ) + s / 2 + ((n : ℝ) / 2 - 1) + 1 = 2 * (m : ℝ) + (s + (n : ℝ)) / 2 := by
    ring
  have hc : (m : ℝ) + ((n : ℝ) / 2 - 1) + 1 = (m : ℝ) + (n : ℝ) / 2 := by ring
  have hd : (m : ℝ) + s / 2 + ((n : ℝ) / 2 - 1) + 1 = (m : ℝ) + (s + (n : ℝ)) / 2 := by ring
  rw [ha, hb, hc, hd]

/-- Global `L¹` integrability of `fracBallEigenfun n m s` on `EuclideanSpace ℝ (Fin n)` for
`1 ≤ n` and `-2 < s`. -/
theorem integrable_fracBallEigenfun {n : ℕ} (hn : 1 ≤ n) (m : ℕ) {s : ℝ} (hs : -2 < s) :
    Integrable (fracBallEigenfun n m s) volume := by
  have h0 : IntegrableOn (fracBallEigenfun n m s) (ball 0 1) volume := by
    simpa [jacobiPoly_zero, eval_one, mul_one] using
      integrableOn_ball_fracBallEigenfun_mul_jacobiPoly hn m 0 hs
  refine (h0.integrable_indicator measurableSet_ball).congr (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1
  · simp [indicator_of_mem hx]
  · have hge : 1 ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right] using hx
    simp [indicator_of_notMem hx, fracBallEigenfun_apply_of_one_le_norm hge]

end BallOrthogonality

end TauCeti.RealFracSobolev
