module

public import PaperLib.NumberTheory.ClassFieldHecke.CubicLocalDensity
public import PaperLib.NumberTheory.ClassFieldHecke.CubicTorsionAlgebra
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.NumberTheory.ClassFieldHecke.CubicLatticeCount
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced

/-!
# Geometry of Numbers for Binary Cubic Forms in the Fundamental Region

This module establishes the geometry-of-numbers counting estimates for integral binary cubic
forms `v : SymCubic ℤ` with `0 < v.a`, reduced Hessian form `v.hessianForm`, and positive
discriminant `0 < v.cubicDisc < N`:

1. Zero Lebesgue measure for zero sets of nonzero multivariate polynomials over `ℝ`, and 4D
   Jordan lattice counting in fixed congruence classes modulo `Q`.
2. Boundedness, null-boundary property, and exact Lebesgue volume `π² / 12 - π / (4 M)` of the
   truncated real fundamental region `realBody M` (`4 M² A² ≥ Δ`) via the polynomial change of
   variables `(θ, x, y, p) ↦ p³ Φ(x, y, θ)` with Jacobian determinant `-12 p¹¹ y⁴`.
3. Fixed-cutoff main-body asymptotic
   `#(symCubicLocalBody Y M N) / N → (π² / 12 - π / (4 M)) * ∏_{p ≤ Y} (1 - 1 / p²)²` as `N → ∞`.

## Main declarations

* `TauCeti.CubicGeometryCount.symCubicPosSet`, `symCubicPosCusp`, `symCubicPosBody`,
  `symCubicLocalSet`, `symCubicLocalBody`: integral cubic counting sets in the fundamental region.
* `TauCeti.CubicGeometryCount.coord_abs_le_of_mem_realBody`: uniform coordinate bound on `realBody`.
* `TauCeti.CubicGeometryCount.volume_realBody_toReal`: exact volume `π² / 12 - π / (4 M)`.
* `TauCeti.CubicGeometryCount.tendsto_symCubicLocalBody_div`: fixed-`(Y, M)` main-body density.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Real

namespace TauCeti.CubicGeometryCount

open TauCeti.CubicTorsionAlgebra TauCeti.CubicTorsionAlgebra.SymCubic
open TauCeti.CubicLocalDensity TauCeti.CubicLatticeCount

/-! ### Part 0: Counting Sets and Vector Conversions -/

/-- Integral symmetric binary cubic forms with `0 < a`, reduced Hessian, and `0 < Δ < N`. -/
@[expose] def symCubicPosSet (N : ℕ) : Set (SymCubic ℤ) :=
  {v | 0 < v.a ∧ IsReducedForm v.hessianForm ∧ 0 < v.cubicDisc ∧ v.cubicDisc < (N : ℤ)}

/-- Cusp subset of `symCubicPosSet N` defined by `4 M² A² < Δ`. -/
@[expose] def symCubicPosCusp (M N : ℕ) : Set (SymCubic ℤ) :=
  {v ∈ symCubicPosSet N | 4 * (M : ℤ) ^ 2 * v.hessianForm.a ^ 2 < v.cubicDisc}

/-- Main-body subset of `symCubicPosSet N` defined by `Δ ≤ 4 M² A²`. -/
@[expose] def symCubicPosBody (M N : ℕ) : Set (SymCubic ℤ) :=
  {v ∈ symCubicPosSet N | v.cubicDisc ≤ 4 * (M : ℤ) ^ 2 * v.hessianForm.a ^ 2}

/-- Subset of `symCubicPosSet N` satisfying the local conditions at `2` and all odd primes `≤ Y`. -/
@[expose] def symCubicLocalSet (Y N : ℕ) : Set (SymCubic ℤ) :=
  {v ∈ symCubicPosSet N | localCondTwo v ∧ ∀ p ∈ oddPrimesUpTo Y, localCondOdd p v}

/-- Main-body subset of `symCubicPosBody M N` satisfying the local conditions up to `Y`. -/
@[expose] def symCubicLocalBody (Y M N : ℕ) : Set (SymCubic ℤ) :=
  {v ∈ symCubicPosBody M N | localCondTwo v ∧ ∀ p ∈ oddPrimesUpTo Y, localCondOdd p v}

theorem symCubicPosSet_def (N : ℕ) :
    symCubicPosSet N =
      {v | 0 < v.a ∧ IsReducedForm v.hessianForm ∧ 0 < v.cubicDisc ∧ v.cubicDisc < (N : ℤ)} := by
  rfl

theorem symCubicPosCusp_def (M N : ℕ) :
    symCubicPosCusp M N =
      {v ∈ symCubicPosSet N | 4 * (M : ℤ) ^ 2 * v.hessianForm.a ^ 2 < v.cubicDisc} := by
  rfl

theorem symCubicPosBody_def (M N : ℕ) :
    symCubicPosBody M N =
      {v ∈ symCubicPosSet N | v.cubicDisc ≤ 4 * (M : ℤ) ^ 2 * v.hessianForm.a ^ 2} := by
  rfl

theorem symCubicLocalSet_def (Y N : ℕ) :
    symCubicLocalSet Y N =
      {v ∈ symCubicPosSet N | localCondTwo v ∧ ∀ p ∈ oddPrimesUpTo Y, localCondOdd p v} := by
  rfl

theorem symCubicLocalBody_def (Y M N : ℕ) :
    symCubicLocalBody Y M N =
      {v ∈ symCubicPosBody M N | localCondTwo v ∧ ∀ p ∈ oddPrimesUpTo Y, localCondOdd p v} := by
  rfl

/-- Convert a 4-tuple `Fin 4 → R` to a `SymCubic R`. -/
@[expose] def vecToCubic {R : Type*} (x : Fin 4 → R) : SymCubic R :=
  ⟨x 0, x 1, x 2, x 3⟩

/-- Convert a `SymCubic R` to a 4-tuple `Fin 4 → R`. -/
@[expose] def cubicToVec {R : Type*} (v : SymCubic R) : Fin 4 → R :=
  ![v.a, v.b, v.c, v.d]

@[simp]
theorem vecToCubic_cubicToVec {R : Type*} (v : SymCubic R) :
    vecToCubic (cubicToVec v) = v := by
  ext <;> rfl

@[simp]
theorem cubicToVec_vecToCubic {R : Type*} (x : Fin 4 → R) :
    cubicToVec (vecToCubic x) = x := by
  ext i; fin_cases i <;> rfl

theorem cubicToVec_injective {R : Type*} :
    Function.Injective (cubicToVec (R := R)) :=
  Function.LeftInverse.injective vecToCubic_cubicToVec

/-! ### Part 1: Real Fundamental Region and Exact Volume `π² / 12 - π / (4 M)` -/

/-- Truncated real fundamental region `R_M` (`0 < a`, `|B| ≤ A ≤ C`, `0 < Δ < 1`, `Δ ≤ 4 M² A²`). -/
def realBody (M : ℝ) : Set (Fin 4 → ℝ) :=
  {x | let v := vecToCubic x; let Q := v.hessianForm
    0 < v.a ∧ |Q.b| ≤ Q.a ∧ Q.a ≤ Q.c ∧ 0 < v.cubicDisc ∧ v.cubicDisc < 1 ∧
      v.cubicDisc ≤ 4 * M ^ 2 * Q.a ^ 2}

/-- Open interior of the truncated real fundamental region `R_M`. -/
def realBodyOpen (M : ℝ) : Set (Fin 4 → ℝ) :=
  {x | let v := vecToCubic x; let Q := v.hessianForm
    0 < v.a ∧ |Q.b| < Q.a ∧ Q.a < Q.c ∧ 0 < v.cubicDisc ∧ v.cubicDisc < 1 ∧
      v.cubicDisc < 4 * M ^ 2 * Q.a ^ 2}

private theorem realBodyOpen_subset_realBody (M : ℝ) : realBodyOpen M ⊆ realBody M := by
  intro x ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2.le, h3.le, h4, h5, h6.le⟩

private theorem continuous_hessian_a :
    Continuous (fun x : Fin 4 → ℝ ↦ (vecToCubic x).hessianForm.a) := by
  simp only [vecToCubic, hessianForm_a]
  fun_prop

private theorem continuous_hessian_b :
    Continuous (fun x : Fin 4 → ℝ ↦ (vecToCubic x).hessianForm.b) := by
  simp only [vecToCubic, hessianForm_b]
  fun_prop

private theorem continuous_hessian_c :
    Continuous (fun x : Fin 4 → ℝ ↦ (vecToCubic x).hessianForm.c) := by
  simp only [vecToCubic, hessianForm_c]
  fun_prop

private theorem continuous_cubicDisc :
    Continuous (fun x : Fin 4 → ℝ ↦ (vecToCubic x).cubicDisc) := by
  simp only [cubicDisc_eq, vecToCubic]
  fun_prop

private theorem isOpen_realBodyOpen (M : ℝ) : IsOpen (realBodyOpen M) := by
  have h1 : IsOpen {x : Fin 4 → ℝ | 0 < (vecToCubic x).a} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {x : Fin 4 → ℝ |
      |(vecToCubic x).hessianForm.b| < (vecToCubic x).hessianForm.a} :=
    isOpen_lt continuous_hessian_b.abs continuous_hessian_a
  have h3 : IsOpen {x : Fin 4 → ℝ |
      (vecToCubic x).hessianForm.a < (vecToCubic x).hessianForm.c} :=
    isOpen_lt continuous_hessian_a continuous_hessian_c
  have h4 : IsOpen {x : Fin 4 → ℝ | 0 < (vecToCubic x).cubicDisc} :=
    isOpen_lt continuous_const continuous_cubicDisc
  have h5 : IsOpen {x : Fin 4 → ℝ | (vecToCubic x).cubicDisc < 1} :=
    isOpen_lt continuous_cubicDisc continuous_const
  have h6 : IsOpen {x : Fin 4 → ℝ |
      (vecToCubic x).cubicDisc < 4 * M ^ 2 * (vecToCubic x).hessianForm.a ^ 2} :=
    isOpen_lt continuous_cubicDisc ((continuous_const.mul (continuous_hessian_a.pow 2)))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- Coordinate bound for any point in `realBody M` (`1 ≤ M`): every coordinate has
`|x i| ≤ 10 M²`. -/
theorem coord_abs_le_of_mem_realBody {M : ℝ} (hM : 1 ≤ M) {x : Fin 4 → ℝ}
    (hx : x ∈ realBody M) : ∀ i : Fin 4, |x i| ≤ 10 * M ^ 2 := by
  obtain ⟨ha, hBA, hAC, hΔpos, hΔ1, hΔM⟩ := hx
  set v := vecToCubic x
  set A := v.hessianForm.a
  set B := v.hessianForm.b
  set C := v.hessianForm.c
  set Δ := v.cubicDisc
  have hΔeq : Δ = 4 * A * C - B ^ 2 := cubicDisc_eq_four_mul_sub_sq v
  have hApos : 0 < A := by
    have hA0 : 0 ≤ A := le_trans (abs_nonneg B) hBA
    rcases eq_or_lt_of_le hA0 with h0 | hpos
    · have hB0 : B = 0 := abs_eq_zero.mp (le_antisymm (h0 ▸ hBA) (abs_nonneg B))
      rw [← h0, hB0] at hΔeq; linarith
    · exact hpos
  have hB2 : B ^ 2 ≤ A ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hApos]; exact hBA)
  have h3A2 : 3 * A ^ 2 ≤ Δ := by nlinarith
  have hA1 : A < 1 := by nlinarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hC : C ≤ 2 * M ^ 2 * A := by
    have : 4 * A * C ≤ 4 * M ^ 2 * A ^ 2 + A ^ 2 := by nlinarith
    nlinarith
  have hsyz := four_mul_hessian_a_cube v
  have ha2 : v.a < 2 := by
    have : 3 * A ^ 2 * v.a ^ 2 ≤ 4 * A ^ 3 := by nlinarith [sq_nonneg (2 * A * v.b - B * v.a)]
    have : 3 * v.a ^ 2 ≤ 4 * A := by nlinarith
    nlinarith
  have hb2 : |v.b| ≤ 2 := by
    have hX2 : (2 * A * v.b - B * v.a) ^ 2 ≤ 4 * A ^ 2 := by
      have : (2 * A * v.b - B * v.a) ^ 2 ≤ 4 * A ^ 3 := by nlinarith [sq_nonneg v.a]
      nlinarith
    have hXabs : |2 * A * v.b - B * v.a| ≤ 2 * A := by
      have hX2' : (2 * A * v.b - B * v.a) ^ 2 ≤ (2 * A) ^ 2 := by nlinarith
      have := sq_le_sq.mp hX2'
      rwa [abs_of_pos (by linarith : 0 < 2 * A)] at this
    have hBa : |B * v.a| ≤ 2 * A := by
      rw [abs_mul, abs_of_pos ha]; nlinarith
    have h2Ab : |2 * A * v.b| ≤ 4 * A := by
      have := abs_add_le (2 * A * v.b - B * v.a) (B * v.a)
      simpa only [sub_add_cancel] using this.trans (by linarith)
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * A)] at h2Ab
    nlinarith
  have hc2 : |v.c| ≤ 6 * M ^ 2 := by
    have hsc := hessian_syzygy_c v
    have hAc : A * |v.c| ≤ (2 + 4 * M ^ 2) * A := by
      have h1 : |A * v.c| = A * |v.c| := by rw [abs_mul, abs_of_pos hApos]
      rw [← h1, hsc]
      have htri := abs_sub (B * v.b) (C * v.a)
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos (lt_of_lt_of_le hApos hAC)] at htri
      have hBb : |B| * |v.b| ≤ A * 2 := by nlinarith [abs_nonneg v.b]
      have hCa : C * v.a ≤ 2 * M ^ 2 * A * 2 := by nlinarith
      linarith
    nlinarith
  have hd2 : |v.d| ≤ 10 * M ^ 2 := by
    have hsd := hessian_syzygy_d v
    have hAd : A * |v.d| ≤ 10 * M ^ 2 * A := by
      have h1 : |A * v.d| = A * |v.d| := by rw [abs_mul, abs_of_pos hApos]
      rw [← h1, hsd]
      have htri := abs_sub (B * v.c) (C * v.b)
      rw [abs_mul, abs_mul, abs_of_pos (lt_of_lt_of_le hApos hAC)] at htri
      have hBc : |B| * |v.c| ≤ A * (6 * M ^ 2) := by nlinarith [abs_nonneg v.c]
      have hCb : C * |v.b| ≤ (2 * M ^ 2 * A) * 2 := by nlinarith [abs_nonneg v.b]
      linarith
    nlinarith
  intro i
  fin_cases i
  · change |v.a| ≤ 10 * M ^ 2; rw [abs_of_pos ha]; linarith
  · change |v.b| ≤ 10 * M ^ 2; linarith
  · change |v.c| ≤ 10 * M ^ 2; linarith
  · change |v.d| ≤ 10 * M ^ 2; exact hd2

private theorem isBounded_realBody {M : ℝ} (hM : 1 ≤ M) : Bornology.IsBounded (realBody M) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 4 → ℝ)]
  refine ⟨10 * M ^ 2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
  intro i
  simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using coord_abs_le_of_mem_realBody hM hx i

/-- The 7 polynomial boundary hypersurfaces of `realBody M` have measure zero, covering
`realBody M \ realBodyOpen M`, `frontier (realBody M)`, and `frontier (realBodyOpen M)`. -/
private theorem volume_boundary_realBody_eq_zero (M : ℝ) :
    volume (realBody M \ realBodyOpen M) = 0 ∧
    volume (frontier (realBody M)) = 0 ∧
    volume (frontier (realBodyOpen M)) = 0 := by
  let X0 : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1
  let X2 : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
  let X3 : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3
  let pA : MvPolynomial (Fin 4) ℝ := X1 ^ 2 - X0 * X2
  let pB : MvPolynomial (Fin 4) ℝ := X1 * X2 - X0 * X3
  let pC : MvPolynomial (Fin 4) ℝ := X2 ^ 2 - X1 * X3
  let pΔ : MvPolynomial (Fin 4) ℝ := 4 * pA * pC - pB ^ 2
  let P1 : MvPolynomial (Fin 4) ℝ := X0
  let P2 : MvPolynomial (Fin 4) ℝ := pA - pB
  let P3 : MvPolynomial (Fin 4) ℝ := pA + pB
  let P4 : MvPolynomial (Fin 4) ℝ := pC - pA
  let P5 : MvPolynomial (Fin 4) ℝ := pΔ
  let P6 : MvPolynomial (Fin 4) ℝ := pΔ - 1
  let P7 : MvPolynomial (Fin 4) ℝ := MvPolynomial.C (4 * M ^ 2) * pA ^ 2 - pΔ
  have hevA : ∀ x : Fin 4 → ℝ, MvPolynomial.eval x pA = (vecToCubic x).hessianForm.a := fun x ↦ by
    simp [pA, X0, X1, X2, vecToCubic, hessianForm_a]
  have hevB : ∀ x : Fin 4 → ℝ, MvPolynomial.eval x pB = (vecToCubic x).hessianForm.b := fun x ↦ by
    simp [pB, X0, X1, X2, X3, vecToCubic, hessianForm_b]
  have hevC : ∀ x : Fin 4 → ℝ, MvPolynomial.eval x pC = (vecToCubic x).hessianForm.c := fun x ↦ by
    simp [pC, X1, X2, X3, vecToCubic, hessianForm_c]
  have hevΔ : ∀ x : Fin 4 → ℝ, MvPolynomial.eval x pΔ = (vecToCubic x).cubicDisc := fun x ↦ by
    rw [cubicDisc_eq_four_mul_sub_sq]; simp [pΔ, hevA, hevB, hevC]
  have hne : ∀ (P : MvPolynomial (Fin 4) ℝ) (x : Fin 4 → ℝ), MvPolynomial.eval x P ≠ 0 → P ≠ 0 :=
    fun P x hx h0 ↦ hx (by rw [h0, map_zero])
  have hP1 : P1 ≠ 0 := hne P1 ![1, 0, 0, 0] (by simp [P1, X0])
  have hP2 : P2 ≠ 0 := hne P2 ![1, 0, -1, 0] (by simp [P2, hevA, hevB, vecToCubic])
  have hP3 : P3 ≠ 0 := hne P3 ![1, 0, -1, 0] (by simp [P3, hevA, hevB, vecToCubic])
  have hP4 : P4 ≠ 0 := hne P4 ![1, 0, -2, 0] (by simp [P4, hevA, hevC, vecToCubic]; norm_num)
  have hP5 : P5 ≠ 0 := hne P5 ![1, 0, -1, 0] (by simp [P5, hevΔ, vecToCubic, cubicDisc_eq])
  have hP6 : P6 ≠ 0 := hne P6 ![1, 0, -1, 0] (by
    simp [P6, hevΔ, vecToCubic, cubicDisc_eq]; norm_num)
  have hP7 : P7 ≠ 0 := hne P7 ![1, 0, 0, 1] (by
    simp [P7, hevA, hevΔ, vecToCubic, cubicDisc_eq])
  let Z : Set (Fin 4 → ℝ) :=
    {x | MvPolynomial.eval x P1 = 0} ∪ {x | MvPolynomial.eval x P2 = 0} ∪
    {x | MvPolynomial.eval x P3 = 0} ∪ {x | MvPolynomial.eval x P4 = 0} ∪
    {x | MvPolynomial.eval x P5 = 0} ∪ {x | MvPolynomial.eval x P6 = 0} ∪
    {x | MvPolynomial.eval x P7 = 0}
  have hZ0 : volume Z = 0 := by
    have h1 := volume_mvPolynomial_zeroSet_eq_zero hP1
    have h2 := volume_mvPolynomial_zeroSet_eq_zero hP2
    have h3 := volume_mvPolynomial_zeroSet_eq_zero hP3
    have h4 := volume_mvPolynomial_zeroSet_eq_zero hP4
    have h5 := volume_mvPolynomial_zeroSet_eq_zero hP5
    have h6 := volume_mvPolynomial_zeroSet_eq_zero hP6
    have h7 := volume_mvPolynomial_zeroSet_eq_zero hP7
    exact measure_mono_null (subset_refl Z) (by
      repeat first | apply measure_union_null | assumption)
  have hnotZ : ∀ x ∉ Z, x ∈ realBodyOpen M ∨ x ∉ closure (realBody M) := by
    intro x hxZ
    simp only [Z, mem_union, mem_ofPred_eq, not_or] at hxZ
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hxZ
    simp only [P1, P2, P3, P4, P5, P6, P7, map_sub, map_add, map_mul, map_pow, map_one,
      MvPolynomial.eval_C, hevA, hevB, hevC, hevΔ, X0, MvPolynomial.eval_X] at h1 h2 h3 h4 h5 h6 h7
    set v := vecToCubic x
    set A := v.hessianForm.a
    set B := v.hessianForm.b
    set C := v.hessianForm.c
    set Δ := v.cubicDisc
    have hne_a : v.a ≠ 0 := h1
    have hne_ab1 : A - B ≠ 0 := h2
    have hne_ab2 : A + B ≠ 0 := h3
    have hne_ca : C - A ≠ 0 := h4
    have hne_Δ0 : Δ ≠ 0 := h5
    have hne_Δ1 : Δ - 1 ≠ 0 := h6
    have hne_ΔM : 4 * M ^ 2 * A ^ 2 - Δ ≠ 0 := h7
    by_cases hopen : x ∈ realBodyOpen M
    · exact Or.inl hopen
    · right
      have hdisj : ∃ U : Set (Fin 4 → ℝ), IsOpen U ∧ x ∈ U ∧ Disjoint U (realBody M) := by
        by_cases ha : 0 < v.a
        · by_cases hBA : |B| < A
          · by_cases hAC : A < C
            · by_cases hΔ0 : 0 < Δ
              · by_cases hΔ1 : Δ < 1
                · have hΔM : 4 * M ^ 2 * A ^ 2 < Δ := by
                    by_contra hle
                    exact hopen ⟨ha, hBA, hAC, hΔ0, hΔ1, lt_of_le_of_ne (not_lt.mp hle)
                      (sub_ne_zero.mp hne_ΔM).symm⟩
                  exact ⟨{y | 4 * M ^ 2 * (vecToCubic y).hessianForm.a ^ 2 <
                      (vecToCubic y).cubicDisc},
                    isOpen_lt (continuous_const.mul (continuous_hessian_a.pow 2))
                      continuous_cubicDisc,
                    hΔM, Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy2.2.2.2.2.2 hy1⟩
                · have hΔ1' : 1 < Δ := lt_of_le_of_ne (not_lt.mp hΔ1) (sub_ne_zero.mp hne_Δ1).symm
                  exact ⟨{y | 1 < (vecToCubic y).cubicDisc},
                    isOpen_lt continuous_const continuous_cubicDisc,
                    hΔ1', Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy2.2.2.2.2.1.le hy1⟩
              · have hΔ0' : Δ < 0 := lt_of_le_of_ne (not_lt.mp hΔ0) hne_Δ0
                exact ⟨{y | (vecToCubic y).cubicDisc < 0},
                  isOpen_lt continuous_cubicDisc continuous_const,
                  hΔ0', Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy2.2.2.2.1.le hy1⟩
            · have hAC' : C < A := lt_of_le_of_ne (not_lt.mp hAC) (sub_ne_zero.mp hne_ca)
              exact ⟨{y | (vecToCubic y).hessianForm.c < (vecToCubic y).hessianForm.a},
                isOpen_lt continuous_hessian_c continuous_hessian_a,
                hAC', Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy2.2.2.1 hy1⟩
          · have hBA' : A < |B| := by
              have hle : A ≤ |B| := not_lt.mp hBA
              rcases lt_or_eq_of_le hle with hlt | heq
              · exact hlt
              · rcases abs_cases B with ⟨hB, _⟩ | ⟨hB, _⟩
                · exact absurd (by linarith) hne_ab1
                · exact absurd (by linarith) hne_ab2
            exact ⟨{y | (vecToCubic y).hessianForm.a < |(vecToCubic y).hessianForm.b|},
              isOpen_lt continuous_hessian_a continuous_hessian_b.abs,
              hBA', Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy2.2.1 hy1⟩
        · have ha' : v.a < 0 := lt_of_le_of_ne (not_lt.mp ha) hne_a
          exact ⟨{y | (vecToCubic y).a < 0}, isOpen_lt (continuous_apply 0) continuous_const,
            ha', Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy2.1.le hy1⟩
      obtain ⟨U, hUopen, hxU, hUdisj⟩ := hdisj
      intro hxcl
      obtain ⟨y, hyU, hyR⟩ := mem_closure_iff.mp hxcl U hUopen hxU
      exact Set.disjoint_left.mp hUdisj hyU hyR
  refine ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_) hZ0,
    measure_mono_null (fun x ⟨hxcl, hxint⟩ ↦ ?_) hZ0,
    measure_mono_null (fun x ⟨hxcl, hxint⟩ ↦ ?_) hZ0⟩
  · by_contra hxZ
    rcases hnotZ x hxZ with hopen | hncl
    · exact hx2 hopen
    · exact hncl (subset_closure hx1)
  · by_contra hxZ
    rcases hnotZ x hxZ with hopen | hncl
    · exact hxint (interior_maximal (realBodyOpen_subset_realBody M) (isOpen_realBodyOpen M) hopen)
    · exact hncl hxcl
  · by_contra hxZ
    rcases hnotZ x hxZ with hopen | hncl
    · rw [(isOpen_realBodyOpen M).interior_eq] at hxint
      exact hxint hopen
    · exact hncl (closure_mono (realBodyOpen_subset_realBody M) hxcl)

/-- Polynomial parametrization `(θ, x, y, p) ↦ p³ Φ(x, y, θ)` of the open fundamental region. -/
private noncomputable def paramMap (u : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let θ := u 0; let x := u 1; let y := u 2; let p := u 3
  let s := Real.sin θ; let c := Real.cos θ
  ![p ^ 3 * s,
    p ^ 3 * (x * s + y * c),
    p ^ 3 * ((x ^ 2 - y ^ 2) * s + 2 * x * y * c),
    p ^ 3 * ((x ^ 3 - 3 * x * y ^ 2) * s + (3 * x ^ 2 * y - y ^ 3) * c)]

/-- Explicit `4 × 4` Jacobian matrix of `paramMap` at `u = (θ, x, y, p)`. -/
private noncomputable def paramJacMat (u : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let θ := u 0; let x := u 1; let y := u 2; let p := u 3
  let s := Real.sin θ; let c := Real.cos θ
  !![p ^ 3 * c, 0, 0, 3 * p ^ 2 * s;
     p ^ 3 * (x * c - y * s), p ^ 3 * s, p ^ 3 * c, 3 * p ^ 2 * (x * s + y * c);
     p ^ 3 * ((x ^ 2 - y ^ 2) * c - 2 * x * y * s),
       p ^ 3 * (2 * x * s + 2 * y * c),
       p ^ 3 * (-2 * y * s + 2 * x * c),
       3 * p ^ 2 * ((x ^ 2 - y ^ 2) * s + 2 * x * y * c);
     p ^ 3 * ((x ^ 3 - 3 * x * y ^ 2) * c - (3 * x ^ 2 * y - y ^ 3) * s),
       p ^ 3 * ((3 * x ^ 2 - 3 * y ^ 2) * s + 6 * x * y * c),
       p ^ 3 * (-6 * x * y * s + (3 * x ^ 2 - 3 * y ^ 2) * c),
       3 * p ^ 2 * ((x ^ 3 - 3 * x * y ^ 2) * s + (3 * x ^ 2 * y - y ^ 3) * c)]

/-- Continuous linear map corresponding to `paramJacMat u`. -/
private noncomputable def paramFDeriv (u : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (Matrix.toLin' (paramJacMat u)).toContinuousLinearMap

private theorem det_paramFDeriv (u : Fin 4 → ℝ) :
    (paramFDeriv u).det = -(12 * u 3 ^ 11 * u 2 ^ 4) := by
  have h1 : (paramFDeriv u).det = (paramJacMat u).det := by
    change LinearMap.det (Matrix.toLin' (paramJacMat u)) = (paramJacMat u).det
    exact LinearMap.det_toLin' (paramJacMat u)
  rw [h1, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have h01 : paramJacMat u 0 1 = 0 := rfl
  have h02 : paramJacMat u 0 2 = 0 := rfl
  rw [h01, h02, mul_zero, zero_mul, mul_zero, zero_mul, add_zero, add_zero]
  set s := Real.sin (u 0); set c := Real.cos (u 0)
  set x := u 1; set y := u 2; set p := u 3
  have hs3 : (3 : Fin 4) = Fin.last 3 := rfl
  rw [hs3]
  have hM0 : ((paramJacMat u).submatrix Fin.succ (Fin.succAbove 0)).det =
      (p ^ 3 * s) * ((p ^ 3 * (-2 * y * s + 2 * x * c)) *
          (3 * p ^ 2 * ((x ^ 3 - 3 * x * y ^ 2) * s + (3 * x ^ 2 * y - y ^ 3) * c)) -
        (3 * p ^ 2 * ((x ^ 2 - y ^ 2) * s + 2 * x * y * c)) *
          (p ^ 3 * (-6 * x * y * s + (3 * x ^ 2 - 3 * y ^ 2) * c))) -
      (p ^ 3 * c) * ((p ^ 3 * (2 * x * s + 2 * y * c)) *
          (3 * p ^ 2 * ((x ^ 3 - 3 * x * y ^ 2) * s + (3 * x ^ 2 * y - y ^ 3) * c)) -
        (3 * p ^ 2 * ((x ^ 2 - y ^ 2) * s + 2 * x * y * c)) *
          (p ^ 3 * ((3 * x ^ 2 - 3 * y ^ 2) * s + 6 * x * y * c))) +
      (3 * p ^ 2 * (x * s + y * c)) * ((p ^ 3 * (2 * x * s + 2 * y * c)) *
          (p ^ 3 * (-6 * x * y * s + (3 * x ^ 2 - 3 * y ^ 2) * c)) -
        (p ^ 3 * (-2 * y * s + 2 * x * c)) *
          (p ^ 3 * ((3 * x ^ 2 - 3 * y ^ 2) * s + 6 * x * y * c))) := by
    rw [Matrix.det_fin_three]
    change (p ^ 3 * s) * (p ^ 3 * (-2 * y * s + 2 * x * c)) *
          (3 * p ^ 2 * ((x ^ 3 - 3 * x * y ^ 2) * s + (3 * x ^ 2 * y - y ^ 3) * c)) -
        (p ^ 3 * s) * (3 * p ^ 2 * ((x ^ 2 - y ^ 2) * s + 2 * x * y * c)) *
          (p ^ 3 * (-6 * x * y * s + (3 * x ^ 2 - 3 * y ^ 2) * c)) -
        (p ^ 3 * c) * (p ^ 3 * (2 * x * s + 2 * y * c)) *
          (3 * p ^ 2 * ((x ^ 3 - 3 * x * y ^ 2) * s + (3 * x ^ 2 * y - y ^ 3) * c)) +
        (p ^ 3 * c) * (3 * p ^ 2 * ((x ^ 2 - y ^ 2) * s + 2 * x * y * c)) *
          (p ^ 3 * ((3 * x ^ 2 - 3 * y ^ 2) * s + 6 * x * y * c)) +
        (3 * p ^ 2 * (x * s + y * c)) * (p ^ 3 * (2 * x * s + 2 * y * c)) *
          (p ^ 3 * (-6 * x * y * s + (3 * x ^ 2 - 3 * y ^ 2) * c)) -
        (3 * p ^ 2 * (x * s + y * c)) * (p ^ 3 * (-2 * y * s + 2 * x * c)) *
          (p ^ 3 * ((3 * x ^ 2 - 3 * y ^ 2) * s + 6 * x * y * c)) = _
    ring
  have hM3 : ((paramJacMat u).submatrix Fin.succ (Fin.succAbove (Fin.last 3))).det =
      (p ^ 3 * (x * c - y * s)) * ((p ^ 3 * (2 * x * s + 2 * y * c)) *
          (p ^ 3 * (-6 * x * y * s + (3 * x ^ 2 - 3 * y ^ 2) * c)) -
        (p ^ 3 * (-2 * y * s + 2 * x * c)) *
          (p ^ 3 * ((3 * x ^ 2 - 3 * y ^ 2) * s + 6 * x * y * c))) -
      (p ^ 3 * s) * ((p ^ 3 * ((x ^ 2 - y ^ 2) * c - 2 * x * y * s)) *
          (p ^ 3 * (-6 * x * y * s + (3 * x ^ 2 - 3 * y ^ 2) * c)) -
        (p ^ 3 * (-2 * y * s + 2 * x * c)) *
          (p ^ 3 * ((x ^ 3 - 3 * x * y ^ 2) * c - (3 * x ^ 2 * y - y ^ 3) * s))) +
      (p ^ 3 * c) * ((p ^ 3 * ((x ^ 2 - y ^ 2) * c - 2 * x * y * s)) *
          (p ^ 3 * ((3 * x ^ 2 - 3 * y ^ 2) * s + 6 * x * y * c)) -
        (p ^ 3 * (2 * x * s + 2 * y * c)) *
          (p ^ 3 * ((x ^ 3 - 3 * x * y ^ 2) * c - (3 * x ^ 2 * y - y ^ 3) * s))) := by
    rw [Matrix.det_fin_three]
    change (p ^ 3 * (x * c - y * s)) * (p ^ 3 * (2 * x * s + 2 * y * c)) *
          (p ^ 3 * (-6 * x * y * s + (3 * x ^ 2 - 3 * y ^ 2) * c)) -
        (p ^ 3 * (x * c - y * s)) * (p ^ 3 * (-2 * y * s + 2 * x * c)) *
          (p ^ 3 * ((3 * x ^ 2 - 3 * y ^ 2) * s + 6 * x * y * c)) -
        (p ^ 3 * s) * (p ^ 3 * ((x ^ 2 - y ^ 2) * c - 2 * x * y * s)) *
          (p ^ 3 * (-6 * x * y * s + (3 * x ^ 2 - 3 * y ^ 2) * c)) +
        (p ^ 3 * s) * (p ^ 3 * (-2 * y * s + 2 * x * c)) *
          (p ^ 3 * ((x ^ 3 - 3 * x * y ^ 2) * c - (3 * x ^ 2 * y - y ^ 3) * s)) +
        (p ^ 3 * c) * (p ^ 3 * ((x ^ 2 - y ^ 2) * c - 2 * x * y * s)) *
          (p ^ 3 * ((3 * x ^ 2 - 3 * y ^ 2) * s + 6 * x * y * c)) -
        (p ^ 3 * c) * (p ^ 3 * (2 * x * s + 2 * y * c)) *
          (p ^ 3 * ((x ^ 3 - 3 * x * y ^ 2) * c - (3 * x ^ 2 * y - y ^ 3) * s)) = _
    ring
  have h00 : paramJacMat u 0 0 = p ^ 3 * c := rfl
  have h03 : paramJacMat u 0 (Fin.last 3) = 3 * p ^ 2 * s := rfl
  rw [hM0, hM3, h00, h03]
  simp only [Fin.val_zero, Fin.val_last, pow_zero, one_mul]
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (u 0)
  linear_combination (-12 * p ^ 11 * y ^ 4 * (s ^ 2 + c ^ 2 + 1)) * hsc

private theorem hasFDerivAt_paramMap (u : Fin 4 → ℝ) :
    HasFDerivAt paramMap (paramFDeriv u) u := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  let p0 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
  let p1 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1
  let p2 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2
  let p3 : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3
  have h0 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 0) p0 u := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 1) p1 u := p1.hasFDerivAt
  have h2 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 2) p2 u := p2.hasFDerivAt
  have h3 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 3) p3 u := p3.hasFDerivAt
  have hs : HasFDerivAt (fun w : Fin 4 → ℝ ↦ Real.sin (w 0)) (Real.cos (u 0) • p0) u := by
    have h := (Real.hasDerivAt_sin (u 0)).comp_hasFDerivAt u h0
    exact h
  have hc : HasFDerivAt (fun w : Fin 4 → ℝ ↦ Real.cos (w 0)) ((-Real.sin (u 0)) • p0) u := by
    have h := (Real.hasDerivAt_cos (u 0)).comp_hasFDerivAt u h0
    exact h
  have hp3 : HasFDerivAt (fun w : Fin 4 → ℝ ↦ w 3 ^ 3) ((3 * u 3 ^ 2) • p3) u := by
    simpa [Nat.cast_ofNat] using h3.pow 3
  fin_cases i
  · have h := hp3.mul hs
    convert h using 1
    · ext w; rfl
    · ext v
      simp [paramFDeriv, paramJacMat, Matrix.toLin'_apply, dotProduct,
        Fin.sum_univ_four, p0, p3]
      ring
  · have h := hp3.mul ((h1.mul hs).add (h2.mul hc))
    convert h using 1
    · ext w; rfl
    · ext v
      simp [paramFDeriv, paramJacMat, Matrix.toLin'_apply, dotProduct,
        Fin.sum_univ_four, p0, p1, p2, p3]
      ring
  · have h := hp3.mul ((((h1.pow 2).sub (h2.pow 2)).mul hs).add
      ((((hasFDerivAt_const (2 : ℝ) u).mul h1).mul h2).mul hc))
    convert h using 1
    · ext w; rfl
    · ext v
      simp [paramFDeriv, paramJacMat, Matrix.toLin'_apply, dotProduct,
        Fin.sum_univ_four, p0, p1, p2, p3]
      ring
  · have h := hp3.mul ((((h1.pow 3).sub (((hasFDerivAt_const (3 : ℝ) u).mul h1).mul
      (h2.pow 2))).mul hs).add
      (((((hasFDerivAt_const (3 : ℝ) u).mul (h1.pow 2)).mul h2).sub (h2.pow 3)).mul hc))
    convert h using 1
    · ext w; rfl
    · ext v
      simp [paramFDeriv, paramJacMat, Matrix.toLin'_apply, dotProduct,
        Fin.sum_univ_four, p0, p1, p2, p3]
      ring

/-- Open parameter domain `U_M` in `(θ, x, y, p)` coordinates. -/
private noncomputable def paramDomain (M : ℝ) : Set (Fin 4 → ℝ) :=
  {u | 0 < u 0 ∧ u 0 < Real.pi ∧
    -(1 / 2 : ℝ) < u 1 ∧ u 1 < 1 / 2 ∧
    Real.sqrt (1 - u 1 ^ 2) < u 2 ∧ u 2 < M ∧
    0 < u 3 ∧ u 3 < (4 * u 2 ^ 6) ^ (-(1 : ℝ) / 12)}

private theorem measurableSet_paramDomain (M : ℝ) : MeasurableSet (paramDomain M) := by
  have h1 : MeasurableSet {u : Fin 4 → ℝ | 0 < u 0} :=
    measurableSet_lt measurable_const (measurable_pi_apply 0)
  have h2 : MeasurableSet {u : Fin 4 → ℝ | u 0 < Real.pi} :=
    measurableSet_lt (measurable_pi_apply 0) measurable_const
  have h3 : MeasurableSet {u : Fin 4 → ℝ | -(1 / 2 : ℝ) < u 1} :=
    measurableSet_lt measurable_const (measurable_pi_apply 1)
  have h4 : MeasurableSet {u : Fin 4 → ℝ | u 1 < 1 / 2} :=
    measurableSet_lt (measurable_pi_apply 1) measurable_const
  have h5 : MeasurableSet {u : Fin 4 → ℝ | Real.sqrt (1 - u 1 ^ 2) < u 2} :=
    measurableSet_lt ((measurable_const.sub ((measurable_pi_apply 1).pow_const 2)).sqrt)
      (measurable_pi_apply 2)
  have h6 : MeasurableSet {u : Fin 4 → ℝ | u 2 < M} :=
    measurableSet_lt (measurable_pi_apply 2) measurable_const
  have h7 : MeasurableSet {u : Fin 4 → ℝ | 0 < u 3} :=
    measurableSet_lt measurable_const (measurable_pi_apply 3)
  have h8 : MeasurableSet {u : Fin 4 → ℝ | u 3 < (4 * u 2 ^ 6) ^ (-(1 : ℝ) / 12)} :=
    measurableSet_lt (measurable_pi_apply 3)
      ((measurable_const.mul ((measurable_pi_apply 2).pow_const 6)).pow_const _)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter h8))))))

private theorem hessian_paramMap (u : Fin 4 → ℝ) :
    let v := vecToCubic (paramMap u)
    v.hessianForm.a = u 3 ^ 6 * u 2 ^ 2 ∧
    v.hessianForm.b = 2 * u 3 ^ 6 * u 1 * u 2 ^ 2 ∧
    v.hessianForm.c = u 3 ^ 6 * u 2 ^ 2 * (u 1 ^ 2 + u 2 ^ 2) ∧
    v.cubicDisc = 4 * u 3 ^ 12 * u 2 ^ 6 := by
  have hsc : Real.sin (u 0) ^ 2 + Real.cos (u 0) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [vecToCubic, paramMap, hessianForm_a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination u 3 ^ 6 * u 2 ^ 2 * hsc
  · simp only [vecToCubic, paramMap, hessianForm_b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination 2 * u 3 ^ 6 * u 1 * u 2 ^ 2 * hsc
  · simp only [vecToCubic, paramMap, hessianForm_c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination u 3 ^ 6 * u 2 ^ 2 * (u 1 ^ 2 + u 2 ^ 2) * hsc
  · rw [cubicDisc_eq_four_mul_sub_sq]
    simp only [vecToCubic, paramMap, hessianForm_a, hessianForm_b, hessianForm_c,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (4 * u 3 ^ 12 * u 2 ^ 6 *
      (Real.sin (u 0) ^ 2 + Real.cos (u 0) ^ 2 + 1)) * hsc

private theorem paramMap_injOn (M : ℝ) : InjOn paramMap (paramDomain M) := by
  intro u hu v hv heq
  obtain ⟨hθu0, hθuπ, _, _, hyu0, _, hpu0, _⟩ := hu
  obtain ⟨hθv0, hθvπ, _, _, hyv0, _, hpv0, _⟩ := hv
  have hyu : 0 < u 2 := lt_of_le_of_lt (Real.sqrt_nonneg _) hyu0
  have hyv : 0 < v 2 := lt_of_le_of_lt (Real.sqrt_nonneg _) hyv0
  obtain ⟨hAu, hBu, _, hΔu⟩ := hessian_paramMap u
  obtain ⟨hAv, hBv, _, hΔv⟩ := hessian_paramMap v
  have hAeq : u 3 ^ 6 * u 2 ^ 2 = v 3 ^ 6 * v 2 ^ 2 := by
    rw [← hAu, ← hAv, heq]
  have hBeq : 2 * u 3 ^ 6 * u 1 * u 2 ^ 2 = 2 * v 3 ^ 6 * v 1 * v 2 ^ 2 := by
    rw [← hBu, ← hBv, heq]
  have hΔeq : 4 * u 3 ^ 12 * u 2 ^ 6 = 4 * v 3 ^ 12 * v 2 ^ 6 := by
    rw [← hΔu, ← hΔv, heq]
  have hApos : 0 < u 3 ^ 6 * u 2 ^ 2 := by positivity
  have hx : u 1 = v 1 := by
    have h1 : (2 * u 3 ^ 6 * u 2 ^ 2) * u 1 = (2 * u 3 ^ 6 * u 2 ^ 2) * v 1 := by
      calc (2 * u 3 ^ 6 * u 2 ^ 2) * u 1 = 2 * u 3 ^ 6 * u 1 * u 2 ^ 2 := by ring
        _ = 2 * v 3 ^ 6 * v 1 * v 2 ^ 2 := hBeq
        _ = 2 * (v 3 ^ 6 * v 2 ^ 2) * v 1 := by ring
        _ = 2 * (u 3 ^ 6 * u 2 ^ 2) * v 1 := by rw [← hAeq]
        _ = (2 * u 3 ^ 6 * u 2 ^ 2) * v 1 := by ring
    exact mul_left_cancel₀ (by positivity) h1
  have hy : u 2 = v 2 := by
    have hy2 : (4 * (u 3 ^ 6 * u 2 ^ 2) ^ 2) * u 2 ^ 2 =
        (4 * (u 3 ^ 6 * u 2 ^ 2) ^ 2) * v 2 ^ 2 := by
      calc (4 * (u 3 ^ 6 * u 2 ^ 2) ^ 2) * u 2 ^ 2 = 4 * u 3 ^ 12 * u 2 ^ 6 := by ring
        _ = 4 * v 3 ^ 12 * v 2 ^ 6 := hΔeq
        _ = (4 * (v 3 ^ 6 * v 2 ^ 2) ^ 2) * v 2 ^ 2 := by ring
        _ = (4 * (u 3 ^ 6 * u 2 ^ 2) ^ 2) * v 2 ^ 2 := by rw [← hAeq]
    have hsq : u 2 ^ 2 = v 2 ^ 2 := mul_left_cancel₀ (by positivity) hy2
    nlinarith
  have hp : u 3 = v 3 := by
    have hp6 : u 3 ^ 6 = v 3 ^ 6 := by
      rw [hy] at hAeq
      exact mul_right_cancel₀ (by positivity : v 2 ^ 2 ≠ 0) hAeq
    exact (pow_left_inj₀ hpu0.le hpv0.le (by norm_num : 6 ≠ 0)).mp hp6
  have hθ : u 0 = v 0 := by
    have h0 : u 3 ^ 3 * Real.sin (u 0) = v 3 ^ 3 * Real.sin (v 0) := congrFun heq 0
    have h1 : u 3 ^ 3 * (u 1 * Real.sin (u 0) + u 2 * Real.cos (u 0)) =
        v 3 ^ 3 * (v 1 * Real.sin (v 0) + v 2 * Real.cos (v 0)) := congrFun heq 1
    rw [hp] at h0
    rw [hp, hx, hy] at h1
    have hsin : Real.sin (u 0) = Real.sin (v 0) :=
      mul_left_cancel₀ (by positivity : v 3 ^ 3 ≠ 0) h0
    have hcos : Real.cos (u 0) = Real.cos (v 0) := by
      have h1' := mul_left_cancel₀ (by positivity : v 3 ^ 3 ≠ 0) h1
      rw [hsin] at h1'
      have : v 2 * Real.cos (u 0) = v 2 * Real.cos (v 0) := by linarith
      exact mul_left_cancel₀ hyv.ne' this
    exact Real.strictAntiOn_cos.injOn ⟨hθu0.le, hθuπ.le⟩ ⟨hθv0.le, hθvπ.le⟩ hcos
  ext i
  fin_cases i <;> assumption

private theorem image_paramDomain_eq {M : ℝ} (hM : 0 < M) :
    paramMap '' paramDomain M = realBodyOpen M := by
  ext z
  constructor
  · rintro ⟨u, ⟨hθ0, hθπ, hx1, hx2, hy1, hyM, hp0, hpmax⟩, rfl⟩
    have hy0 : 0 < u 2 := lt_of_le_of_lt (Real.sqrt_nonneg _) hy1
    have hsin : 0 < Real.sin (u 0) := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    obtain ⟨hA, hB, hC, hΔ⟩ := hessian_paramMap u
    have hp12 : 4 * u 3 ^ 12 * u 2 ^ 6 < 1 := by
      have hbase : 0 < 4 * u 2 ^ 6 := by positivity
      have hpow : u 3 ^ 12 < ((4 * u 2 ^ 6) ^ (-(1 : ℝ) / 12)) ^ 12 :=
        pow_lt_pow_left₀ hpmax hp0.le (by norm_num)
      have hrhs : ((4 * u 2 ^ 6) ^ (-(1 : ℝ) / 12)) ^ 12 = (4 * u 2 ^ 6)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le,
          show (-(1 : ℝ) / 12) * (12 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hrhs] at hpow
      have hmul := mul_lt_mul_of_pos_right hpow hbase
      rw [inv_mul_cancel₀ hbase.ne'] at hmul
      linarith
    have hxy : 1 < u 1 ^ 2 + u 2 ^ 2 := by
      have h1x : 0 ≤ 1 - u 1 ^ 2 := by nlinarith
      have hsq : 1 - u 1 ^ 2 < u 2 ^ 2 := by
        have := mul_lt_mul'' hy1 hy1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt h1x, ← sq] at this
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change 0 < u 3 ^ 3 * Real.sin (u 0); positivity
    · rw [hA, hB, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < u 3 ^ 6), abs_of_pos (by positivity : 0 < u 2 ^ 2)]
      have hxa : |u 1| < 1 / 2 := abs_lt.mpr ⟨hx1, hx2⟩
      nlinarith [show (0 : ℝ) < u 3 ^ 6 * u 2 ^ 2 by positivity]
    · rw [hA, hC]; nlinarith [show (0 : ℝ) < u 3 ^ 6 * u 2 ^ 2 by positivity]
    · rw [hΔ]; positivity
    · rw [hΔ]; exact hp12
    · rw [hA, hΔ]
      have hy2M2 : u 2 ^ 2 < M ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hy0, abs_of_pos (lt_trans hy0 hyM)]; exact hyM)
      have hpos : 0 < 4 * u 3 ^ 12 * u 2 ^ 4 := by positivity
      nlinarith
  · rintro ⟨ha, hBA, hAC, hΔ0, hΔ1, hΔM⟩
    set v := vecToCubic z
    set A := v.hessianForm.a
    set B := v.hessianForm.b
    set C := v.hessianForm.c
    set Δ := v.cubicDisc
    have hApos : 0 < A := lt_of_le_of_lt (abs_nonneg B) hBA
    have hΔeq : Δ = 4 * A * C - B ^ 2 := cubicDisc_eq_four_mul_sub_sq v
    let x : ℝ := B / (2 * A)
    let y : ℝ := Real.sqrt Δ / (2 * A)
    have hypos : 0 < y := div_pos (Real.sqrt_pos.mpr hΔ0) (by linarith)
    let p : ℝ := (A / y ^ 2) ^ ((1 : ℝ) / 6)
    have hppos : 0 < p := Real.rpow_pos_of_pos (by positivity) _
    have hp6 : p ^ 6 = A / y ^ 2 := by
      dsimp only [p]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((1 : ℝ) / 6) * (6 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hp3 : p ^ 3 = Real.sqrt A / y := by
      have hsq : (p ^ 3) ^ 2 = (Real.sqrt A / y) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hApos.le, ← pow_mul, hp6]
      have h1 : 0 < p ^ 3 := by positivity
      have h2 : 0 < Real.sqrt A / y := div_pos (Real.sqrt_pos.mpr hApos) hypos
      nlinarith
    let U : ℝ := (2 * A * v.b - B * v.a) / (2 * A * Real.sqrt A)
    let V : ℝ := Real.sqrt Δ * v.a / (2 * A * Real.sqrt A)
    have hVpos : 0 < V := div_pos (mul_pos (Real.sqrt_pos.mpr hΔ0) ha)
      (mul_pos (by linarith) (Real.sqrt_pos.mpr hApos))
    have hUV : U ^ 2 + V ^ 2 = 1 := by
      have hsyz := four_mul_hessian_a_cube v
      have hden : (2 * A * Real.sqrt A) ^ 2 = 4 * A ^ 3 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hApos.le]; ring
      have hV2 : V ^ 2 = Δ * v.a ^ 2 / (4 * A ^ 3) := by
        dsimp only [V]
        rw [div_pow, mul_pow, Real.sq_sqrt hΔ0.le, hden]
      have hU2 : U ^ 2 = (2 * A * v.b - B * v.a) ^ 2 / (4 * A ^ 3) := by
        dsimp only [U]
        rw [div_pow, hden]
      rw [hU2, hV2, ← add_div, ← hsyz, div_self (by positivity)]
    have hUlt1 : |U| < 1 := by
      have h1 : U ^ 2 < 1 := by nlinarith [sq_pos_of_pos hVpos]
      have h2 := sq_lt_sq.mp (by simpa using h1 : U ^ 2 < (1 : ℝ) ^ 2)
      simpa using h2
    let θ : ℝ := Real.arccos U
    have hθ0 : 0 < θ := Real.arccos_pos.mpr (abs_lt.mp hUlt1).2
    have hθπ : θ < Real.pi := Real.arccos_lt_pi.mpr (abs_lt.mp hUlt1).1
    have hcos : Real.cos θ = U := Real.cos_arccos (abs_lt.mp hUlt1).1.le (abs_lt.mp hUlt1).2.le
    have hsin : Real.sin θ = V := by
      rw [Real.sin_arccos, show 1 - U ^ 2 = V ^ 2 by linarith, Real.sqrt_sq hVpos.le]
    refine ⟨![θ, x, y, p], ?_, ?_⟩
    · refine ⟨hθ0, hθπ, ?_, ?_, ?_, ?_, hppos, ?_⟩
      · change -(1 / 2 : ℝ) < B / (2 * A)
        rw [lt_div_iff₀ (by linarith : 0 < 2 * A)]
        linarith [(abs_lt.mp hBA).1]
      · change B / (2 * A) < 1 / 2
        rw [div_lt_iff₀ (by linarith : 0 < 2 * A)]
        linarith [(abs_lt.mp hBA).2]
      · change Real.sqrt (1 - x ^ 2) < y
        have h1 : 1 - x ^ 2 < y ^ 2 := by
          have hxy2 : x ^ 2 + y ^ 2 = C / A := by
            dsimp only [x, y]
            rw [div_pow, div_pow, Real.sq_sqrt hΔ0.le, ← add_div, hΔeq]
            field_simp [hApos.ne']
            ring
          have hCA : 1 < C / A := (one_lt_div hApos).mpr hAC
          linarith
        have hsq : Real.sqrt (1 - x ^ 2) ^ 2 < y ^ 2 := by
          by_cases h0 : 0 ≤ 1 - x ^ 2
          · rwa [Real.sq_sqrt h0]
          · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h0), zero_pow two_ne_zero]
            positivity
        nlinarith [Real.sqrt_nonneg (1 - x ^ 2)]
      · change Real.sqrt Δ / (2 * A) < M
        rw [div_lt_iff₀ (by linarith : 0 < 2 * A)]
        have hsq : Real.sqrt Δ ^ 2 < (M * (2 * A)) ^ 2 := by
          rw [Real.sq_sqrt hΔ0.le]; nlinarith
        nlinarith [Real.sqrt_nonneg Δ, mul_pos hM (by linarith : 0 < 2 * A)]
      · change p < (4 * y ^ 6) ^ (-(1 : ℝ) / 12)
        have hbase : 0 < 4 * y ^ 6 := by positivity
        have hp12 : p ^ 12 < (4 * y ^ 6)⁻¹ := by
          have h4p12 : 4 * p ^ 12 * y ^ 6 = Δ := by
            have h1 : p ^ 12 = (A / y ^ 2) ^ 2 := by rw [← hp6]; ring
            rw [h1]
            have hy2 : y ^ 2 = Δ / (4 * A ^ 2) := by
              dsimp only [y]; rw [div_pow, Real.sq_sqrt hΔ0.le]; ring
            field_simp [hypos.ne', hApos.ne']
            rw [hy2]
            field_simp [hApos.ne']
          rw [inv_eq_one_div, lt_div_iff₀ hbase]
          linarith
        have hrhs : (4 * y ^ 6) ^ (-(1 : ℝ) / 12) = ((4 * y ^ 6)⁻¹) ^ ((1 : ℝ) / 12) := by
          rw [Real.inv_rpow hbase.le, ← Real.rpow_neg hbase.le]; ring_nf
        rw [hrhs]
        have hlt := Real.rpow_lt_rpow (by positivity : 0 ≤ p ^ 12) hp12
          (by norm_num : (0 : ℝ) < 1 / 12)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hppos.le,
          show (12 : ℕ) * ((1 : ℝ) / 12) = 1 by norm_num, Real.rpow_one] at hlt
    · have h0 : paramMap ![θ, x, y, p] 0 = z 0 := by
        change p ^ 3 * Real.sin θ = v.a
        rw [hsin]
        change p ^ 3 * (Real.sqrt Δ * v.a / (2 * A * Real.sqrt A)) = v.a
        rw [hp3]
        dsimp only [y]
        field_simp [hApos.ne', (Real.sqrt_pos.mpr hApos).ne', (Real.sqrt_pos.mpr hΔ0).ne']
      have h1 : paramMap ![θ, x, y, p] 1 = z 1 := by
        change p ^ 3 * (x * Real.sin θ + y * Real.cos θ) = v.b
        rw [hsin, hcos]
        have ha' : p ^ 3 * V = v.a := by
          have h0' : p ^ 3 * Real.sin θ = v.a := h0
          rwa [hsin] at h0'
        have hb' : p ^ 3 * (y * U) = v.b - x * v.a := by
          rw [hp3]
          dsimp only [x, U]
          field_simp [hypos.ne', hApos.ne', (Real.sqrt_pos.mpr hApos).ne']
        calc p ^ 3 * (x * V + y * U) = x * (p ^ 3 * V) + p ^ 3 * (y * U) := by ring
          _ = x * v.a + (v.b - x * v.a) := by rw [ha', hb']
          _ = v.b := by ring
      obtain ⟨hA', hB', _, _⟩ := hessian_paramMap ![θ, x, y, p]
      have hAeq' : (vecToCubic (paramMap ![θ, x, y, p])).hessianForm.a = A := by
        rw [hA']
        change p ^ 6 * y ^ 2 = A
        rw [hp6, div_mul_cancel₀ _ (by positivity)]
      have hBeq' : (vecToCubic (paramMap ![θ, x, y, p])).hessianForm.b = B := by
        rw [hB']
        change 2 * p ^ 6 * x * y ^ 2 = B
        rw [hp6]
        dsimp only [x]
        field_simp [hypos.ne', hApos.ne']
      have h2 : paramMap ![θ, x, y, p] 2 = z 2 := by
        simp only [vecToCubic, hessianForm_a] at hAeq'
        rw [h0, h1] at hAeq'
        have : z 0 * paramMap ![θ, x, y, p] 2 = z 0 * z 2 := by
          have hAdef : A = z 1 ^ 2 - z 0 * z 2 := by simp only [A, v, vecToCubic, hessianForm_a]
          linarith
        exact mul_left_cancel₀ ha.ne' this
      have h3 : paramMap ![θ, x, y, p] 3 = z 3 := by
        simp only [vecToCubic, hessianForm_b] at hBeq'
        rw [h0, h1, h2] at hBeq'
        have : z 0 * paramMap ![θ, x, y, p] 3 = z 0 * z 3 := by
          have hBdef : B = z 1 * z 2 - z 0 * z 3 := by simp only [B, v, vecToCubic, hessianForm_b]
          linarith
        exact mul_left_cancel₀ ha.ne' this
      ext i
      fin_cases i <;> assumption

private theorem lintegral_fin_four (f : (Fin 4 → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ u : Fin 4 → ℝ, f u =
      ∫⁻ θ : ℝ, ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ p : ℝ, f ![θ, x, y, p] := by
  let e3 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  let e0 := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h3 : MeasurePreserving e3 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 0
  have h2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h1 : MeasurePreserving e1 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  have h0 : MeasurePreserving e0 volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have step3 : ∫⁻ u : Fin 4 → ℝ, f u = ∫⁻ θ : ℝ, ∫⁻ v : Fin 3 → ℝ, f (e3.symm (θ, v)) := by
    calc ∫⁻ u : Fin 4 → ℝ, f u
        = ∫⁻ u : Fin 4 → ℝ, f (e3.symm (e3 u)) := by simp only [MeasurableEquiv.symm_apply_apply]
      _ = ∫⁻ z : ℝ × (Fin 3 → ℝ), f (e3.symm z) ∂(volume.prod volume) :=
          h3.lintegral_comp_emb e3.measurableEmbedding (fun z : ℝ × (Fin 3 → ℝ) ↦ f (e3.symm z))
      _ = ∫⁻ θ : ℝ, ∫⁻ v : Fin 3 → ℝ, f (e3.symm (θ, v)) :=
          lintegral_prod _ (hf.comp e3.symm.measurable).aemeasurable
  rw [step3]
  refine lintegral_congr fun θ ↦ ?_
  have hf3 : Measurable (fun v : Fin 3 → ℝ ↦ f (e3.symm (θ, v))) :=
    (hf.comp e3.symm.measurable).comp (measurable_const.prodMk measurable_id)
  have step2 : ∫⁻ v : Fin 3 → ℝ, f (e3.symm (θ, v)) =
      ∫⁻ x : ℝ, ∫⁻ w : Fin 2 → ℝ, f (e3.symm (θ, e2.symm (x, w))) := by
    calc ∫⁻ v : Fin 3 → ℝ, f (e3.symm (θ, v))
        = ∫⁻ v : Fin 3 → ℝ, f (e3.symm (θ, e2.symm (e2 v))) := by
            simp only [MeasurableEquiv.symm_apply_apply]
      _ = ∫⁻ z : ℝ × (Fin 2 → ℝ), f (e3.symm (θ, e2.symm z)) ∂(volume.prod volume) :=
          h2.lintegral_comp_emb e2.measurableEmbedding
            (fun z : ℝ × (Fin 2 → ℝ) ↦ f (e3.symm (θ, e2.symm z)))
      _ = ∫⁻ x : ℝ, ∫⁻ w : Fin 2 → ℝ, f (e3.symm (θ, e2.symm (x, w))) :=
          lintegral_prod _ (hf3.comp e2.symm.measurable).aemeasurable
  rw [step2]
  refine lintegral_congr fun x ↦ ?_
  have hf2 : Measurable (fun w : Fin 2 → ℝ ↦ f (e3.symm (θ, e2.symm (x, w)))) :=
    (hf3.comp e2.symm.measurable).comp (measurable_const.prodMk measurable_id)
  have step1 : ∫⁻ w : Fin 2 → ℝ, f (e3.symm (θ, e2.symm (x, w))) =
      ∫⁻ y : ℝ, ∫⁻ z : Fin 1 → ℝ, f (e3.symm (θ, e2.symm (x, e1.symm (y, z)))) := by
    calc ∫⁻ w : Fin 2 → ℝ, f (e3.symm (θ, e2.symm (x, w)))
        = ∫⁻ w : Fin 2 → ℝ, f (e3.symm (θ, e2.symm (x, e1.symm (e1 w)))) := by
            simp only [MeasurableEquiv.symm_apply_apply]
      _ = ∫⁻ z : ℝ × (Fin 1 → ℝ), f (e3.symm (θ, e2.symm (x, e1.symm z)))
            ∂(volume.prod volume) := h1.lintegral_comp_emb e1.measurableEmbedding
              (fun z : ℝ × (Fin 1 → ℝ) ↦ f (e3.symm (θ, e2.symm (x, e1.symm z))))
      _ = ∫⁻ y : ℝ, ∫⁻ z : Fin 1 → ℝ, f (e3.symm (θ, e2.symm (x, e1.symm (y, z)))) :=
          lintegral_prod _ (hf2.comp e1.symm.measurable).aemeasurable
  rw [step1]
  refine lintegral_congr fun y ↦ ?_
  calc ∫⁻ z : Fin 1 → ℝ, f (e3.symm (θ, e2.symm (x, e1.symm (y, z))))
      = ∫⁻ z : Fin 1 → ℝ, f (e3.symm (θ, e2.symm (x, e1.symm (y, e0.symm (e0 z))))) := by
          simp only [MeasurableEquiv.symm_apply_apply]
    _ = ∫⁻ p : ℝ, f (e3.symm (θ, e2.symm (x, e1.symm (y, e0.symm p)))) :=
        h0.lintegral_comp_emb e0.measurableEmbedding
          (fun p : ℝ ↦ f (e3.symm (θ, e2.symm (x, e1.symm (y, e0.symm p)))))
    _ = ∫⁻ p : ℝ, f ![θ, x, y, p] := by
        refine lintegral_congr fun p ↦ congrArg f ?_
        ext i
        fin_cases i <;> rfl

private theorem lintegral_Ioo_ofReal_eq_sub {a b : ℝ} (hab : a ≤ b)
    {F g : ℝ → ℝ} (hF : ∀ t ∈ Icc a b, HasDerivAt F (g t) t)
    (hg : ContinuousOn g (Icc a b)) (hgn : ∀ t ∈ Icc a b, 0 ≤ g t) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (g t) = ENNReal.ofReal (F b - F a) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn g (Ioc a b) volume := (hg.intervalIntegrable_of_Icc hab).1
  have hae : 0 ≤ᵐ[volume.restrict (Ioc a b)] g :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hgn t (Ioc_subset_Icc_self ht)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab])
      (hg.intervalIntegrable_of_Icc hab)]

private theorem volume_realBodyOpen {M : ℝ} (hM : 1 ≤ M) :
    volume (realBodyOpen M) = ENNReal.ofReal (Real.pi ^ 2 / 12 - Real.pi / (4 * M)) := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hchg := lintegral_abs_det_fderiv_eq_addHaar_image volume (measurableSet_paramDomain M)
    (fun u _ ↦ (hasFDerivAt_paramMap u).hasFDerivWithinAt) (paramMap_injOn M)
  rw [image_paramDomain_eq hMpos] at hchg
  rw [← hchg]
  have hdet_eq : ∫⁻ u in paramDomain M, ENNReal.ofReal |(paramFDeriv u).det| =
      ∫⁻ u : Fin 4 → ℝ,
        (paramDomain M).indicator (fun u ↦ ENNReal.ofReal (12 * u 3 ^ 11 * u 2 ^ 4)) u := by
    rw [← lintegral_indicator (measurableSet_paramDomain M)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ paramDomain M
    · simp only [indicator_of_mem hu]
      obtain ⟨_, _, _, _, hy, _, hp, _⟩ := hu
      have hy0 : 0 < u 2 := lt_of_le_of_lt (Real.sqrt_nonneg _) hy
      rw [det_paramFDeriv, abs_neg, abs_of_pos (by positivity)]
    · simp only [indicator_of_notMem hu]
  rw [hdet_eq]
  have hmeas : Measurable ((paramDomain M).indicator
      (fun u : Fin 4 → ℝ ↦ ENNReal.ofReal (12 * u 3 ^ 11 * u 2 ^ 4))) := by
    refine Measurable.indicator ?_ (measurableSet_paramDomain M)
    fun_prop
  rw [lintegral_fin_four _ hmeas]
  have hsplit : ∀ θ x y p : ℝ,
      (paramDomain M).indicator (fun u ↦ ENNReal.ofReal (12 * u 3 ^ 11 * u 2 ^ 4)) ![θ, x, y, p] =
      (Ioo 0 Real.pi).indicator (fun _ ↦
        (Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun x ↦
          (Ioo (Real.sqrt (1 - x ^ 2)) M).indicator (fun y ↦
            (Ioo 0 ((4 * y ^ 6) ^ (-(1 : ℝ) / 12))).indicator
              (fun p ↦ ENNReal.ofReal (12 * p ^ 11 * y ^ 4)) p) y) x) θ := by
    intro θ x y p
    have h0 : (![θ, x, y, p] : Fin 4 → ℝ) 0 = θ := rfl
    have h1 : (![θ, x, y, p] : Fin 4 → ℝ) 1 = x := rfl
    have h2 : (![θ, x, y, p] : Fin 4 → ℝ) 2 = y := rfl
    have h3 : (![θ, x, y, p] : Fin 4 → ℝ) 3 = p := rfl
    have hmem : (![θ, x, y, p] : Fin 4 → ℝ) ∈ paramDomain M ↔
        θ ∈ Ioo 0 Real.pi ∧ x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2) ∧
        y ∈ Ioo (Real.sqrt (1 - x ^ 2)) M ∧ p ∈ Ioo 0 ((4 * y ^ 6) ^ (-(1 : ℝ) / 12)) := by
      simp only [paramDomain, mem_ofPred_eq, h0, h1, h2, h3, mem_Ioo, and_assoc]
    by_cases hθ : θ ∈ Ioo 0 Real.pi
    · by_cases hx : x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
      · by_cases hy : y ∈ Ioo (Real.sqrt (1 - x ^ 2)) M
        · by_cases hp : p ∈ Ioo 0 ((4 * y ^ 6) ^ (-(1 : ℝ) / 12))
          · rw [indicator_of_mem (hmem.mpr ⟨hθ, hx, hy, hp⟩), indicator_of_mem hθ,
              indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hp, h2, h3]
          · rw [indicator_of_notMem (by rw [hmem]; tauto), indicator_of_mem hθ,
              indicator_of_mem hx, indicator_of_mem hy, indicator_of_notMem hp]
        · rw [indicator_of_notMem (by rw [hmem]; tauto), indicator_of_mem hθ,
            indicator_of_mem hx, indicator_of_notMem hy]
      · rw [indicator_of_notMem (by rw [hmem]; tauto), indicator_of_mem hθ,
          indicator_of_notMem hx]
    · rw [indicator_of_notMem (by rw [hmem]; tauto), indicator_of_notMem hθ]
  simp_rw [hsplit]
  have hpeel : (∫⁻ θ : ℝ, ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ p : ℝ,
      (Ioo 0 Real.pi).indicator (fun _ ↦
        (Ioo (-(1 / 2 : ℝ)) (1 / 2)).indicator (fun x ↦
          (Ioo (Real.sqrt (1 - x ^ 2)) M).indicator (fun y ↦
            (Ioo 0 ((4 * y ^ 6) ^ (-(1 : ℝ) / 12))).indicator
              (fun p ↦ ENNReal.ofReal (12 * p ^ 11 * y ^ 4)) p) y) x) θ) =
      ∫⁻ θ in Ioo 0 Real.pi, ∫⁻ x in Ioo (-(1 / 2 : ℝ)) (1 / 2),
        ∫⁻ y in Ioo (Real.sqrt (1 - x ^ 2)) M,
          ∫⁻ p in Ioo 0 ((4 * y ^ 6) ^ (-(1 : ℝ) / 12)), ENNReal.ofReal (12 * p ^ 11 * y ^ 4) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Ioo 0 Real.pi
    · simp only [indicator_of_mem hθ]
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)
      · simp only [indicator_of_mem hx]
        rw [← lintegral_indicator measurableSet_Ioo]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Ioo (Real.sqrt (1 - x ^ 2)) M
        · simp only [indicator_of_mem hy, lintegral_indicator measurableSet_Ioo]
        · simp only [indicator_of_notMem hy, lintegral_zero]
      · simp only [indicator_of_notMem hx, lintegral_zero]
    · simp only [indicator_of_notMem hθ, lintegral_zero]
  rw [hpeel]
  have hinner_p : ∀ x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2), ∀ y ∈ Ioo (Real.sqrt (1 - x ^ 2)) M,
      ∫⁻ p in Ioo 0 ((4 * y ^ 6) ^ (-(1 : ℝ) / 12)), ENNReal.ofReal (12 * p ^ 11 * y ^ 4) =
        ENNReal.ofReal (1 / (4 * y ^ 2)) := by
    intro x _ y hy
    have hy0 : 0 < y := lt_of_le_of_lt (Real.sqrt_nonneg _) hy.1
    set P : ℝ := (4 * y ^ 6) ^ (-(1 : ℝ) / 12)
    have hP0 : 0 ≤ P := Real.rpow_nonneg (by positivity) _
    have hF : ∀ p ∈ Icc 0 P,
        HasDerivAt (fun t : ℝ ↦ t ^ 12 * y ^ 4) (12 * p ^ 11 * y ^ 4) p := fun p _ ↦ by
      have h1 := (hasDerivAt_pow 12 p).mul_const (y ^ 4)
      convert h1 using 1
    rw [lintegral_Ioo_ofReal_eq_sub hP0 hF (by fun_prop) (fun p hp ↦ by
      have := hp.1; positivity)]
    congr 1
    have hP12 : P ^ 12 = (4 * y ^ 6)⁻¹ := by
      dsimp only [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (-(1 : ℝ) / 12) * (12 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hP12, zero_pow (by norm_num), zero_mul, sub_zero]
    field_simp [hy0.ne']
  have hinner_y : ∀ x ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2),
      ∫⁻ y in Ioo (Real.sqrt (1 - x ^ 2)) M,
        ∫⁻ p in Ioo 0 ((4 * y ^ 6) ^ (-(1 : ℝ) / 12)), ENNReal.ofReal (12 * p ^ 11 * y ^ 4) =
        ENNReal.ofReal (1 / (4 * Real.sqrt (1 - x ^ 2)) - 1 / (4 * M)) := by
    intro x hx
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun y hy ↦ hinner_p x hx y hy)]
    have h1x : (0 : ℝ) < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq0 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
    have hsq1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [sq_nonneg x]
    have hab : Real.sqrt (1 - x ^ 2) ≤ M := hsq1.trans hM
    have hF : ∀ y ∈ Icc (Real.sqrt (1 - x ^ 2)) M,
        HasDerivAt (fun t : ℝ ↦ -(1 / (4 * t))) (1 / (4 * y ^ 2)) y := fun y hy ↦ by
      have hy0 : y ≠ 0 := (lt_of_lt_of_le hsq0 hy.1).ne'
      have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / (4 : ℝ)) * t⁻¹) (-(1 / (4 : ℝ)) * (-(y ^ 2)⁻¹)) y :=
        (hasDerivAt_inv hy0).const_mul _
      convert h1 using 1
      · ext t; field_simp
      · field_simp [hy0]
    have hcont : ContinuousOn (fun y : ℝ ↦ 1 / (4 * y ^ 2)) (Icc (Real.sqrt (1 - x ^ 2)) M) := by
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) fun y hy ↦ ?_
      have hy0 : 0 < y := lt_of_lt_of_le hsq0 hy.1
      positivity
    rw [lintegral_Ioo_ofReal_eq_sub hab hF hcont (fun y hy ↦ by
      have hy0 : 0 < y := lt_of_lt_of_le hsq0 hy.1; positivity)]
    congr 1
    ring
  have hinner_x :
      ∫⁻ x in Ioo (-(1 / 2 : ℝ)) (1 / 2),
        ∫⁻ y in Ioo (Real.sqrt (1 - x ^ 2)) M,
          ∫⁻ p in Ioo 0 ((4 * y ^ 6) ^ (-(1 : ℝ) / 12)), ENNReal.ofReal (12 * p ^ 11 * y ^ 4) =
        ENNReal.ofReal (Real.pi / 12 - 1 / (4 * M)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ hinner_y x hx)]
    have hab : -(1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
    have hF : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
        HasDerivAt (fun t : ℝ ↦ Real.arcsin t / 4 - t / (4 * M))
          (1 / (4 * Real.sqrt (1 - x ^ 2)) - 1 / (4 * M)) x := fun x hx ↦ by
      have h1 : x ≠ -1 := by linarith [hx.1]
      have h2 : x ≠ 1 := by linarith [hx.2]
      have ha := (Real.hasDerivAt_arcsin h1 h2).div_const (4 : ℝ)
      have hb := (hasDerivAt_id x).div_const (4 * M)
      convert ha.sub hb using 1
      · ext t; rfl
      · ring
    have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (4 * Real.sqrt (1 - x ^ 2)) - 1 / (4 * M))
        (Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
      refine ContinuousOn.sub ?_ continuousOn_const
      refine continuousOn_const.div (continuousOn_const.mul ?_) fun x hx ↦ ?_
      · exact (continuousOn_const.sub (continuousOn_pow 2)).sqrt
      · have : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
        positivity
    have hgn : ∀ x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
        0 ≤ 1 / (4 * Real.sqrt (1 - x ^ 2)) - 1 / (4 * M) := fun x hx ↦ by
      have hsq0 : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
      have hsqM : Real.sqrt (1 - x ^ 2) ≤ M :=
        (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x])).trans hM
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [lintegral_Ioo_ofReal_eq_sub hab hF hcont hgn]
    congr 1
    have harc : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six,
        Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    rw [Real.arcsin_neg, harc]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioo (fun _ _ ↦ hinner_x), setLIntegral_const,
    Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul]
  · congr 1; ring
  · have hpi := Real.pi_gt_three
    have h1M : 1 / (4 * M) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

/-- Exact real Lebesgue volume of `realBody M` and `realBodyOpen M` for `1 ≤ M`:
`π² / 12 - π / (4 M)`. -/
theorem volume_realBody_toReal {M : ℝ} (hM : 1 ≤ M) :
    volume.real (realBody M) = Real.pi ^ 2 / 12 - Real.pi / (4 * M) ∧
    volume.real (realBodyOpen M) = Real.pi ^ 2 / 12 - Real.pi / (4 * M) := by
  have hvol_open := volume_realBodyOpen hM
  have hvol_eq : volume (realBody M) = volume (realBodyOpen M) := by
    refine le_antisymm ?_ (measure_mono (realBodyOpen_subset_realBody M))
    have hsub : realBody M ⊆ realBodyOpen M ∪ (realBody M \ realBodyOpen M) := fun x hx ↦
      by_cases (fun h : x ∈ realBodyOpen M ↦ Or.inl h) (fun h ↦ Or.inr ⟨hx, h⟩)
    calc volume (realBody M)
        ≤ volume (realBodyOpen M) + volume (realBody M \ realBodyOpen M) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = volume (realBodyOpen M) := by rw [(volume_boundary_realBody_eq_zero M).1, add_zero]
  have hnonneg : 0 ≤ Real.pi ^ 2 / 12 - Real.pi / (4 * M) := by
    have hpi := Real.pi_gt_three
    have h1M : 1 / (4 * M) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : Real.pi / (4 * M) = Real.pi * (1 / (4 * M)) := by ring
    nlinarith
  simp only [Measure.real, hvol_eq, hvol_open, ENNReal.toReal_ofReal hnonneg, and_self]

/-! ### Part 3: Scaling Equivalence and Fixed-`(Y, M)` Main-Body Asymptotic -/

private theorem scaled_hessian_eq {L : ℝ} (hL : L ≠ 0) (v : SymCubic ℤ) :
    let w : SymCubic ℝ := vecToCubic (fun i ↦ ((cubicToVec v i : ℤ) : ℝ) / L)
    w.a = (v.a : ℝ) / L ∧
    w.hessianForm.a = (v.hessianForm.a : ℝ) / L ^ 2 ∧
    w.hessianForm.b = (v.hessianForm.b : ℝ) / L ^ 2 ∧
    w.hessianForm.c = (v.hessianForm.c : ℝ) / L ^ 2 ∧
    w.cubicDisc = (v.cubicDisc : ℝ) / L ^ 4 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [vecToCubic, cubicToVec, hessianForm_a, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_sub, Int.cast_pow, Int.cast_mul]
    field_simp [hL]
  · simp only [vecToCubic, cubicToVec, hessianForm_b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_sub, Int.cast_mul]
    field_simp [hL]
  · simp only [vecToCubic, cubicToVec, hessianForm_c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_sub, Int.cast_pow, Int.cast_mul]
    field_simp [hL]
  · simp only [vecToCubic, cubicToVec, cubicDisc_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    field_simp [hL]

/-- Scaling a form `v ∈ symCubicPosBody M N` (`0 < N`) by `N^(-1/4)` lands inside `realBody M`. -/
theorem scaled_mem_realBody_of_mem_symCubicPosBody {M N : ℕ} (hN : 0 < N) {v : SymCubic ℤ}
    (hv : v ∈ symCubicPosBody M N) :
    (fun i ↦ ((cubicToVec v i : ℤ) : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ∈ realBody (M : ℝ) := by
  obtain ⟨⟨ha, hred, hΔ0, hΔN⟩, hΔM⟩ := hv
  rw [isReducedForm_iff] at hred
  set L : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hLpos : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hL4 : L ^ 4 = (N : ℝ) := by
    dsimp only [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
      show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  obtain ⟨hsa, hsA, hsB, hsC, hsΔ⟩ := scaled_hessian_eq hLpos.ne' v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsa]; exact div_pos (Int.cast_pos.mpr ha) hLpos
  · rw [hsB, hsA, abs_div, abs_of_pos (pow_pos hLpos 2)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hred.1) (pow_pos hLpos 2).le
  · rw [hsA, hsC]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hred.2.1) (pow_pos hLpos 2).le
  · rw [hsΔ]; exact div_pos (Int.cast_pos.mpr hΔ0) (pow_pos hLpos 4)
  · rw [hsΔ, hL4, div_lt_one (Nat.cast_pos.mpr hN)]
    exact_mod_cast hΔN
  · rw [hsΔ, hsA, div_pow, ← pow_mul]
    rw [show (4 : ℝ) * (M : ℝ) ^ 2 * ((v.hessianForm.a : ℝ) ^ 2 / L ^ (2 * 2)) =
      (4 * (M : ℝ) ^ 2 * (v.hessianForm.a : ℝ) ^ 2) / L ^ 4 by ring]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hΔM) (pow_pos hLpos 4).le

private theorem mem_symCubicPosBody_of_scaled_mem_realBodyOpen {M N : ℕ} (hN : 0 < N)
    {v : SymCubic ℤ}
    (hv : (fun i ↦ ((cubicToVec v i : ℤ) : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ∈
      realBodyOpen (M : ℝ)) :
    v ∈ symCubicPosBody M N := by
  obtain ⟨ha, hBA, hAC, hΔ0, hΔ1, hΔM⟩ := hv
  set L : ℝ := (N : ℝ) ^ ((1 : ℝ) / 4)
  have hLpos : 0 < L := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hL4 : L ^ 4 = (N : ℝ) := by
    dsimp only [L]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
      show ((1 : ℝ) / 4) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]
  obtain ⟨hsa, hsA, hsB, hsC, hsΔ⟩ := scaled_hessian_eq hLpos.ne' v
  rw [hsa] at ha
  rw [hsB, hsA, abs_div, abs_of_pos (pow_pos hLpos 2)] at hBA
  rw [hsA, hsC] at hAC
  rw [hsΔ] at hΔ0 hΔ1 hΔM
  rw [hsA, div_pow, ← pow_mul] at hΔM
  have ha' : 0 < v.a := Int.cast_pos.mp ((div_pos_iff_of_pos_right hLpos).mp ha)
  have hBA' : |v.hessianForm.b| < v.hessianForm.a := by
    have := (div_lt_div_iff_of_pos_right (pow_pos hLpos 2)).mp hBA
    exact_mod_cast this
  have hAC' : v.hessianForm.a < v.hessianForm.c := by
    have := (div_lt_div_iff_of_pos_right (pow_pos hLpos 2)).mp hAC
    exact_mod_cast this
  have hΔ0' : 0 < v.cubicDisc :=
    Int.cast_pos.mp ((div_pos_iff_of_pos_right (pow_pos hLpos 4)).mp hΔ0)
  have hΔN' : v.cubicDisc < (N : ℤ) := by
    rw [hL4, div_lt_one (Nat.cast_pos.mpr hN)] at hΔ1
    exact_mod_cast hΔ1
  have hΔM' : v.cubicDisc ≤ 4 * (M : ℤ) ^ 2 * v.hessianForm.a ^ 2 := by
    rw [show (4 : ℝ) * (M : ℝ) ^ 2 * ((v.hessianForm.a : ℝ) ^ 2 / L ^ (2 * 2)) =
      (4 * (M : ℝ) ^ 2 * (v.hessianForm.a : ℝ) ^ 2) / L ^ 4 by ring] at hΔM
    have := (div_lt_div_iff_of_pos_right (pow_pos hLpos 4)).mp hΔM
    exact le_of_lt (by exact_mod_cast this)
  refine ⟨⟨ha', ?_, hΔ0', hΔN'⟩, hΔM'⟩
  rw [isReducedForm_iff]
  exact ⟨hBA'.le, hAC'.le, fun h ↦ by omega⟩

private theorem ncard_biUnion_finset_eq {α β : Type*} (s : Finset α)
    (f : α → Set β) (hdisj : PairwiseDisjoint (s : Set α) f) (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hdisj_t : PairwiseDisjoint (t : Set α) f :=
      hdisj.subset (by simp [Set.subset_insert])
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a t)
    have hfin_t : ∀ b ∈ t, (f b).Finite := fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    have hdisj_at : Disjoint (f a) (⋃ b ∈ t, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ hat (h ▸ hb))
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj_at hfin_a
      (t.finite_toSet.biUnion hfin_t), Finset.sum_insert hat, ih hdisj_t hfin_t]

private theorem tendsto_sum_finset {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (L : α → ℝ)
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds (L a))) :
    Tendsto (fun N ↦ ∑ a ∈ s, f a N) atTop (nhds (∑ a ∈ s, L a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp only [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private theorem tendsto_local_region_div {Ω : Set (Fin 4 → ℝ)}
    (hbd : Bornology.IsBounded Ω) (hfr : volume (frontier Ω) = 0) {Y : ℕ} (hY : 2 ≤ Y) :
    let T (N : ℕ) : Set (SymCubic ℤ) :=
      {v | (localCondTwo v ∧ ∀ p ∈ oddPrimesUpTo Y, localCondOdd p v) ∧
        (fun i ↦ ((cubicToVec v i : ℤ) : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ∈ Ω}
    (∀ N : ℕ, 0 < N → (T N).Finite) ∧
    Tendsto (fun N : ℕ ↦ ((T N).ncard : ℝ) / (N : ℝ)) atTop
      (nhds (volume.real Ω * ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2) ^ 2)) := by
  intro T
  set Q := localModulus Y
  have hQ : 0 < Q := localModulus_pos Y
  let S (r : SymCubic (ZMod Q)) (N : ℕ) : Set (Fin 4 → ℤ) :=
    {z | (∀ i, (z i : ZMod Q) = cubicToVec r i) ∧
      (fun i ↦ (z i : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ∈ Ω}
  have hS_lat : ∀ r : SymCubic (ZMod Q), (∀ N, 0 < N → (S r N).Finite) ∧
      Tendsto (fun N : ℕ ↦ ((S r N).ncard : ℝ) / (N : ℝ)) atTop
        (nhds (volume.real Ω / (Q : ℝ) ^ 4)) := fun r ↦
    tendsto_lattice_count_mod hbd hfr hQ (cubicToVec r)
  have hdecomp : ∀ N : ℕ, T N = ⋃ r ∈ localGoodSet Y, vecToCubic '' S r N := by
    intro N
    ext v
    simp only [T, S, mem_ofPred_eq, mem_iUnion, mem_image, exists_prop]
    rw [← mem_localGoodSet_iff Y v]
    constructor
    · rintro ⟨hvgood, hvΩ⟩
      refine ⟨v.map (Int.castRingHom (ZMod Q)), hvgood, cubicToVec v, ⟨?_, hvΩ⟩,
        vecToCubic_cubicToVec v⟩
      intro i
      fin_cases i <;> simp [cubicToVec, map_a, map_b, map_c, map_d]
    · rintro ⟨r, hr, z, ⟨hzmod, hzΩ⟩, rfl⟩
      have hmap : (vecToCubic z).map (Int.castRingHom (ZMod Q)) = r := by
        ext
        · simpa [vecToCubic, cubicToVec] using hzmod 0
        · simpa [vecToCubic, cubicToVec] using hzmod 1
        · simpa [vecToCubic, cubicToVec] using hzmod 2
        · simpa [vecToCubic, cubicToVec] using hzmod 3
      rw [hmap]
      exact ⟨hr, by simpa only [cubicToVec_vecToCubic] using hzΩ⟩
  have hdisj : ∀ N : ℕ, PairwiseDisjoint (localGoodSet Y : Set (SymCubic (ZMod Q)))
      (fun r ↦ vecToCubic '' S r N) := by
    intro N r₁ _ r₂ _ hne
    change Disjoint (vecToCubic '' S r₁ N) (vecToCubic '' S r₂ N)
    rw [Set.disjoint_left]
    rintro v ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzeq⟩
    have hzv : z₁ = z₂ := by
      have := congrArg cubicToVec hzeq
      simpa only [cubicToVec_vecToCubic] using this.symm
    subst hzv
    apply hne
    ext
    · have h1 := hz₁.1 0; have h2 := hz₂.1 0; simpa [cubicToVec] using h1.symm.trans h2
    · have h1 := hz₁.1 1; have h2 := hz₂.1 1; simpa [cubicToVec] using h1.symm.trans h2
    · have h1 := hz₁.1 2; have h2 := hz₂.1 2; simpa [cubicToVec] using h1.symm.trans h2
    · have h1 := hz₁.1 3; have h2 := hz₂.1 3; simpa [cubicToVec] using h1.symm.trans h2
  have hfin : ∀ N : ℕ, 0 < N → (T N).Finite := fun N hN ↦ by
    rw [hdecomp N]
    exact (localGoodSet Y).finite_toSet.biUnion fun r _ ↦ ((hS_lat r).1 N hN).image vecToCubic
  refine ⟨hfin, ?_⟩
  have hcard_eq : ∀ N : ℕ, 0 < N →
      ((T N).ncard : ℝ) / (N : ℝ) = ∑ r ∈ localGoodSet Y, ((S r N).ncard : ℝ) / (N : ℝ) := by
    intro N hN
    have hnc : (T N).ncard = ∑ r ∈ localGoodSet Y, (S r N).ncard := by
      rw [hdecomp N, ncard_biUnion_finset_eq (localGoodSet Y) _ (hdisj N)
        (fun r _ ↦ ((hS_lat r).1 N hN).image vecToCubic)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact Set.ncard_image_of_injective _ (Function.LeftInverse.injective cubicToVec_vecToCubic)
    rw [hnc, Nat.cast_sum, Finset.sum_div]
  have hsum : Tendsto (fun N : ℕ ↦ ∑ r ∈ localGoodSet Y, ((S r N).ncard : ℝ) / (N : ℝ))
      atTop (nhds (∑ _r ∈ localGoodSet Y, volume.real Ω / (Q : ℝ) ^ 4)) :=
    tendsto_sum_finset (localGoodSet Y) _ _ fun r _ ↦ (hS_lat r).2
  have hlim : (∑ _r ∈ localGoodSet Y, volume.real Ω / (Q : ℝ) ^ 4) =
      volume.real Ω * ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← localGoodSet_density hY]
    ring
  rw [hlim] at hsum
  exact hsum.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ (hcard_eq N hN).symm⟩)

/-- Fixed-`(Y, M)` main-body Davenport–Heilbronn density: for `2 ≤ Y` and `1 ≤ M`,
`#(symCubicLocalBody Y M N) / N → (π² / 12 - π / (4 M)) * ∏_{p ≤ Y} (1 - 1 / p²)²`. -/
theorem tendsto_symCubicLocalBody_div {Y M : ℕ} (hY : 2 ≤ Y) (hM : 1 ≤ M) :
    (∀ N : ℕ, (symCubicLocalBody Y M N).Finite) ∧
    Tendsto (fun N : ℕ ↦ ((symCubicLocalBody Y M N).ncard : ℝ) / (N : ℝ)) atTop
      (nhds ((Real.pi ^ 2 / 12 - Real.pi / (4 * (M : ℝ))) *
        ∏ p ∈ primesUpTo Y, (1 - 1 / (p : ℝ) ^ 2) ^ 2)) := by
  have hM' : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hbd_cl : Bornology.IsBounded (realBody (M : ℝ)) := isBounded_realBody hM'
  have hbd_op : Bornology.IsBounded (realBodyOpen (M : ℝ)) :=
    hbd_cl.subset (realBodyOpen_subset_realBody (M : ℝ))
  have hfr_cl : volume (frontier (realBody (M : ℝ))) = 0 := (volume_boundary_realBody_eq_zero _).2.1
  have hfr_op : volume (frontier (realBodyOpen (M : ℝ))) = 0 :=
    (volume_boundary_realBody_eq_zero _).2.2
  obtain ⟨hfin_op, htend_op⟩ := tendsto_local_region_div hbd_op hfr_op hY
  obtain ⟨hfin_cl, htend_cl⟩ := tendsto_local_region_div hbd_cl hfr_cl hY
  obtain ⟨hvol_cl, hvol_op⟩ := volume_realBody_toReal hM'
  rw [hvol_op] at htend_op
  rw [hvol_cl] at htend_cl
  have hsub_op : ∀ N : ℕ, 0 < N →
      {v : SymCubic ℤ | (localCondTwo v ∧ ∀ p ∈ oddPrimesUpTo Y, localCondOdd p v) ∧
        (fun i ↦ ((cubicToVec v i : ℤ) : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ∈
          realBodyOpen (M : ℝ)} ⊆
      symCubicLocalBody Y M N := fun N hN v ⟨hloc, hv⟩ ↦
    ⟨mem_symCubicPosBody_of_scaled_mem_realBodyOpen hN hv, hloc⟩
  have hsub_cl : ∀ N : ℕ, 0 < N →
      symCubicLocalBody Y M N ⊆
      {v : SymCubic ℤ | (localCondTwo v ∧ ∀ p ∈ oddPrimesUpTo Y, localCondOdd p v) ∧
        (fun i ↦ ((cubicToVec v i : ℤ) : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4))) ∈
          realBody (M : ℝ)} :=
    fun N hN v ⟨hv, hloc⟩ ↦ ⟨hloc, scaled_mem_realBody_of_mem_symCubicPosBody hN hv⟩
  have hfin : ∀ N : ℕ, (symCubicLocalBody Y M N).Finite := fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hempty : symCubicLocalBody Y M 0 = ∅ := by
        ext v; simp only [symCubicLocalBody, symCubicPosBody, symCubicPosSet, mem_ofPred_eq,
          mem_empty_iff_false, iff_false, Nat.cast_zero]
        rintro ⟨⟨⟨_, _, h0, hlt⟩, _⟩, _⟩; omega
      rw [hempty]; exact Set.finite_empty
    · exact (hfin_cl N hN).subset (hsub_cl N hN)
  refine ⟨hfin, tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_op htend_cl ?_ ?_⟩
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard (hsub_op N hN) (hfin N))) (Nat.cast_nonneg N)
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard (hsub_cl N hN) (hfin_cl N hN))) (Nat.cast_nonneg N)

end TauCeti.CubicGeometryCount

end
