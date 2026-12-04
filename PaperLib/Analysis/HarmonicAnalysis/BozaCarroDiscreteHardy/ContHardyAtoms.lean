/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.LatticeCubes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Continuous Cubes, Polynomials, and `(p, q, s)`-Atoms on `ℝ^n`

Foundational continuous-cube geometry, multivariate polynomials, `(p, q, s)`-atoms, and
Taylor-pairing estimates on `ℝ^n` (`Fin n → ℝ`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Continuous cubes (`PaperLib.BozaCarroDiscreteHardy.contCube`,
   `PaperLib.BozaCarroDiscreteHardy.IsContCube`)**:
   axis-aligned half-open cubes `∏ l, [a l, a l + r)` in `ℝ^n`, Lebesgue volume, ball
   enclosures, and translation invariance.
2. **Continuous multivariate polynomials (`PaperLib.BozaCarroDiscreteHardy.contMultiPow`,
   `PaperLib.BozaCarroDiscreteHardy.contPolySubmodule`,
   `PaperLib.BozaCarroDiscreteHardy.IsContPolyOfDeg`)**:
   span of monomials `x^β` of total degree `≤ d`, closed under products and translations.
3. **Continuous `(p, q, s)`-atoms and Taylor-pairing estimates
   (`PaperLib.BozaCarroDiscreteHardy.IsContCubePQAtom`,
   `PaperLib.BozaCarroDiscreteHardy.IsContTestFun`,
   `PaperLib.BozaCarroDiscreteHardy.contTaylorPoly`)**: `L^q` normalization, `L^1`/integrability
   bounds, polynomial-moment annihilation, Taylor remainder bounds, and uniform test-function
   pairing bounds.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.contCube`, `PaperLib.BozaCarroDiscreteHardy.IsContCube`:
  axis-aligned half-open
  continuous cubes in `ℝ^n`.
* `PaperLib.BozaCarroDiscreteHardy.contMultiPow`,
  `PaperLib.BozaCarroDiscreteHardy.contPolySubmodule`,
  `PaperLib.BozaCarroDiscreteHardy.IsContPolyOfDeg`: multivariate monomials and degree-`≤ d`
  polynomials.
* `PaperLib.BozaCarroDiscreteHardy.IsContCubePQAtom`: continuous `(p, q, s)`-atoms on `ℝ^n`.
* `PaperLib.BozaCarroDiscreteHardy.IsContTestFun`, `PaperLib.BozaCarroDiscreteHardy.contTaylorPoly`:
  `C_c^{s+1}(ℝ^n)` test functions and radial Taylor polynomials.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.IsContCubePQAtom.mono`,
  `PaperLib.BozaCarroDiscreteHardy.IsContCubePQAtom.integrable`,
  `PaperLib.BozaCarroDiscreteHardy.IsContCubePQAtom.integral_norm_le_one`,
  `PaperLib.BozaCarroDiscreteHardy.IsContCubePQAtom.translate`.
* `PaperLib.BozaCarroDiscreteHardy.norm_sub_contTaylorPoly_le`,
  `PaperLib.BozaCarroDiscreteHardy.IsContCubePQAtom.norm_integral_mul_le_taylor`,
  `PaperLib.BozaCarroDiscreteHardy.IsContCubePQAtom.norm_integral_mul_le_of_global_bound`,
  `PaperLib.BozaCarroDiscreteHardy.IsContTestFun.exists_uniform_bound_atom_integral_mul`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
* J. García-Cuerva and J. L. Rubio de Francia, *Weighted Norm Inequalities and Related Topics*,
  North-Holland Math. Stud. **116**, North-Holland, 1985.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993.
-/

public section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.BozaCarroDiscreteHardy

variable {n : ℕ}

/-! ### 1. Continuous Cubes and Polynomials on `ℝ^n` -/

section ContCubes

/-- Axis-aligned half-open continuous cube `∏ l, [a l, a l + r)` in `ℝ^n`. -/
@[expose] def contCube (a : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun l ↦ Set.Ico (a l) (a l + r)

/-- Definitional expansion of `contCube`. -/
theorem contCube_def (a : Fin n → ℝ) (r : ℝ) :
    contCube a r = Set.pi Set.univ fun l ↦ Set.Ico (a l) (a l + r) := rfl

@[simp, grind =] theorem mem_contCube {a x : Fin n → ℝ} {r : ℝ} :
    x ∈ contCube a r ↔ ∀ l, a l ≤ x l ∧ x l < a l + r := by simp [contCube]

/-- Every continuous cube `contCube a r` is Lebesgue measurable. -/
@[measurability] theorem measurableSet_contCube (a : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (contCube a r) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- Lebesgue volume of `contCube a r` for `r ≥ 0` is `ENNReal.ofReal (r ^ n)`. -/
theorem volume_contCube (a : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (contCube a r) = ENNReal.ofReal (r ^ n) := by
  rw [contCube_def, Real.volume_pi_Ico]
  simp only [add_sub_cancel_left, prod_const, card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hr]

/-- Real Lebesgue volume of `contCube a r` for `r ≥ 0` is `r ^ n`. -/
theorem volume_real_contCube (a : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (contCube a r) = r ^ n := by
  rw [measureReal_def, volume_contCube a hr, ENNReal.toReal_ofReal (pow_nonneg hr n)]

/-- Every continuous cube `contCube a r` with `r > 0` is nonempty. -/
theorem contCube_nonempty (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r) : (contCube a r).Nonempty :=
  ⟨a, mem_contCube.mpr fun _ ↦ ⟨le_rfl, lt_add_of_pos_right _ hr⟩⟩

/-- Every continuous cube `contCube a r` is convex. -/
theorem contCube_convex (a : Fin n → ℝ) (r : ℝ) : Convex ℝ (contCube a r) :=
  convex_pi fun _ _ ↦ convex_Ico _ _

/-- `contCube a r` is contained in the `ℓ^∞` closed ball centered at `a + r / 2` of radius
`r / 2`. -/
theorem contCube_subset_closedBall (a : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    contCube a r ⊆ Metric.closedBall (fun l ↦ a l + r / 2) (r / 2) := by
  intro x hx; rw [mem_contCube] at hx
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (div_nonneg hr zero_le_two)]
  intro l; have hxl := hx l; rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- `contCube a r` is contained in the `ℓ^∞` open ball centered at `a + r / 2` of radius `r`. -/
theorem contCube_subset_ball (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    contCube a r ⊆ Metric.ball (fun l ↦ a l + r / 2) r :=
  (contCube_subset_closedBall a hr.le).trans (Metric.closedBall_subset_ball (half_lt_self hr))

/-- Lebesgue volume of an `ℓ^∞` ball of radius `r > 0` in `ℝ^n` is `(2 * r) ^ n`. -/
theorem volume_ball_fin (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball c r) = ENNReal.ofReal ((2 * r) ^ n) := by
  rw [ball_pi c hr]; simp_rw [Real.ball_eq_Ioo]; rw [Real.volume_pi_Ioo]
  have hsub : ∀ l : Fin n, ENNReal.ofReal (c l + r - (c l - r)) = ENNReal.ofReal (2 * r) :=
    fun _ ↦ by ring_nf
  simp only [hsub, prod_const, card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (mul_nonneg zero_le_two hr.le)]

/-- The enclosing `ℓ^∞` ball around `contCube a r` has volume `2 ^ n * volume (contCube a r)`. -/
theorem volume_ball_eq_two_pow_mul_volume_contCube (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (fun l ↦ a l + r / 2) r) = (2 : ℝ≥0∞) ^ n * volume (contCube a r) := by
  rw [volume_ball_fin _ hr, volume_contCube a hr.le, mul_pow,
    ENNReal.ofReal_mul (pow_nonneg zero_le_two n)]; norm_num [ENNReal.ofReal_pow zero_le_two]

/-- Preimage of `contCube a r` under translation `x ↦ x - v` equals `contCube (a + v) r`. -/
theorem preimage_sub_contCube (a v : Fin n → ℝ) (r : ℝ) :
    (fun x ↦ x - v) ⁻¹' contCube a r = contCube (a + v) r := by
  ext x; simp only [Set.mem_preimage, mem_contCube, Pi.sub_apply, Pi.add_apply]
  exact forall_congr' fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Predicate characterizing valid nonempty axis-aligned continuous cubes in `ℝ^n`. -/
@[expose] def IsContCube (Q : Set (Fin n → ℝ)) : Prop :=
  ∃ (a : Fin n → ℝ) (r : ℝ), 0 < r ∧ Q = contCube a r

/-- Equivalence unfolding `IsContCube`. -/
theorem isContCube_def (Q : Set (Fin n → ℝ)) :
    IsContCube Q ↔ ∃ (a : Fin n → ℝ) (r : ℝ), 0 < r ∧ Q = contCube a r := Iff.rfl

/-- `contCube a r` is a valid continuous cube whenever `r > 0`. -/
theorem isContCube_contCube (a : Fin n → ℝ) {r : ℝ} (hr : 0 < r) : IsContCube (contCube a r) :=
  ⟨a, r, hr, rfl⟩

/-- Every valid continuous cube is nonempty. -/
theorem IsContCube.nonempty {Q : Set (Fin n → ℝ)} (hQ : IsContCube Q) : Q.Nonempty := by
  rcases hQ with ⟨a, _, hr, rfl⟩; exact contCube_nonempty a hr

/-- Every valid continuous cube is Lebesgue measurable. -/
theorem IsContCube.measurableSet {Q : Set (Fin n → ℝ)} (hQ : IsContCube Q) : MeasurableSet Q := by
  rcases hQ with ⟨a, r, _, rfl⟩; exact measurableSet_contCube a r

/-- Every valid continuous cube has strictly positive Lebesgue volume. -/
theorem IsContCube.volume_pos {Q : Set (Fin n → ℝ)} (hQ : IsContCube Q) : 0 < volume Q := by
  rcases hQ with ⟨a, r, hr, rfl⟩; rw [volume_contCube a hr.le, ENNReal.ofReal_pos]
  exact pow_pos hr n

/-- Every valid continuous cube has finite Lebesgue volume. -/
theorem IsContCube.volume_lt_top {Q : Set (Fin n → ℝ)} (hQ : IsContCube Q) : volume Q < ∞ := by
  rcases hQ with ⟨a, r, hr, rfl⟩; rw [volume_contCube a hr.le]; exact ENNReal.ofReal_lt_top

/-- Every valid continuous cube has strictly positive real Lebesgue volume. -/
theorem IsContCube.volume_real_pos {Q : Set (Fin n → ℝ)} (hQ : IsContCube Q) :
    0 < volume.real Q := ENNReal.toReal_pos hQ.volume_pos.ne' hQ.volume_lt_top.ne

/-- Valid continuous cubes are invariant under spatial translation `x ↦ x - v`. -/
theorem IsContCube.translate {Q : Set (Fin n → ℝ)} (hQ : IsContCube Q) (v : Fin n → ℝ) :
    IsContCube ((fun x ↦ x - v) ⁻¹' Q) := by
  rcases hQ with ⟨a, r, hr, rfl⟩; exact ⟨a + v, r, hr, preimage_sub_contCube a v r⟩

end ContCubes

section ContPolynomials

/-- Multi-index monomial `x^β = ∏ l, (x l : ℂ) ^ (β l)` on `ℝ^n`. -/
@[expose] def contMultiPow (x : Fin n → ℝ) (β : Fin n → ℕ) : ℂ := ∏ l : Fin n, (x l : ℂ) ^ β l

/-- Definitional expansion of `contMultiPow`. -/
theorem contMultiPow_def (x : Fin n → ℝ) (β : Fin n → ℕ) :
    contMultiPow x β = ∏ l : Fin n, (x l : ℂ) ^ β l := rfl

@[simp] theorem contMultiPow_zero_exp (x : Fin n → ℝ) : contMultiPow x 0 = 1 := by
  simp [contMultiPow_def]

@[simp] theorem contMultiPow_add_exp (x : Fin n → ℝ) (β₁ β₂ : Fin n → ℕ) :
    contMultiPow x (β₁ + β₂) = contMultiPow x β₁ * contMultiPow x β₂ := by
  simp only [contMultiPow_def, Pi.add_apply, pow_add, prod_mul_distrib]

@[simp] theorem contMultiPow_single_exp (x : Fin n → ℝ) (l : Fin n) (k : ℕ) :
    contMultiPow x (Function.update 0 l k) = (x l : ℂ) ^ k := by
  rw [contMultiPow_def, prod_eq_single l] <;> simp +contextual

/-- Every monomial `x ↦ contMultiPow x β` is continuous on `ℝ^n`. -/
@[fun_prop] theorem continuous_contMultiPow (β : Fin n → ℕ) :
    Continuous fun x : Fin n → ℝ ↦ contMultiPow x β := by unfold contMultiPow; fun_prop

/-- Submodule of complex-valued multivariate polynomials on `ℝ^n` of total degree at most `d`. -/
@[expose] def contPolySubmodule (n d : ℕ) : Submodule ℂ ((Fin n → ℝ) → ℂ) :=
  Submodule.span ℂ
    ((fun β (x : Fin n → ℝ) ↦ contMultiPow x β) '' (polyIdxFinset n d : Set (Fin n → ℕ)))

/-- Definitional expansion of `contPolySubmodule`. -/
theorem contPolySubmodule_def (n d : ℕ) :
    contPolySubmodule n d = Submodule.span ℂ
      ((fun β (x : Fin n → ℝ) ↦ contMultiPow x β) '' (polyIdxFinset n d : Set (Fin n → ℕ))) :=
  rfl

/-- Predicate characterizing multivariate polynomials on `ℝ^n` of total degree at most `d`. -/
@[expose] def IsContPolyOfDeg (d : ℕ) (P : (Fin n → ℝ) → ℂ) : Prop := P ∈ contPolySubmodule n d

/-- Equivalence unfolding `IsContPolyOfDeg`. -/
theorem isContPolyOfDeg_def (d : ℕ) (P : (Fin n → ℝ) → ℂ) :
    IsContPolyOfDeg d P ↔ P ∈ contPolySubmodule n d := Iff.rfl

/-- Every monomial `x ↦ contMultiPow x β` of total degree `≤ d` lies in `contPolySubmodule n d`. -/
theorem contMultiPow_mem_contPolySubmodule {d : ℕ} {β : Fin n → ℕ} (hβ : ∑ l : Fin n, β l ≤ d) :
    (fun x : Fin n → ℝ ↦ contMultiPow x β) ∈ contPolySubmodule n d :=
  Submodule.subset_span ⟨β, mem_polyIdxFinset.mpr hβ, rfl⟩

/-- Explicit coefficient-sum characterization of `IsContPolyOfDeg d P`. -/
theorem isContPolyOfDeg_iff {d : ℕ} {P : (Fin n → ℝ) → ℂ} :
    IsContPolyOfDeg d P ↔ ∃ c : (Fin n → ℕ) → ℂ,
      P = fun x ↦ ∑ β ∈ polyIdxFinset n d, c β * contMultiPow x β := by
  classical
  constructor
  · intro hP; rw [isContPolyOfDeg_def, contPolySubmodule_def] at hP
    induction hP using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨β, hβ, rfl⟩; refine ⟨fun β' ↦ if β' = β then 1 else 0, ?_⟩
      ext y; rw [sum_eq_single β (fun _ _ hb ↦ by simp [hb]) (fun h ↦ (h hβ).elim)]; simp
    | zero => exact ⟨0, by ext; simp⟩
    | add _ _ _ _ ihx ihy =>
      rcases ihx with ⟨c₁, rfl⟩; rcases ihy with ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, by ext; simp [Pi.add_apply, add_mul, sum_add_distrib]⟩
    | smul r _ _ ihx =>
      rcases ihx with ⟨c, rfl⟩
      exact ⟨fun β ↦ r * c β, by ext; simp [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]⟩
  · rintro ⟨c, rfl⟩
    rw [isContPolyOfDeg_def, show (fun x : Fin n → ℝ ↦ ∑ β ∈ polyIdxFinset n d,
        c β * contMultiPow x β) = ∑ β ∈ polyIdxFinset n d, c β • fun x : Fin n → ℝ ↦
        contMultiPow x β from by ext; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    exact Submodule.sum_mem _ fun β hβ ↦
      Submodule.smul_mem _ (c β) (contMultiPow_mem_contPolySubmodule (mem_polyIdxFinset.mp hβ))

/-- Monotonicity of `contPolySubmodule n d` with respect to total degree `d`. -/
theorem contPolySubmodule_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    contPolySubmodule n d₁ ≤ contPolySubmodule n d₂ :=
  Submodule.span_le.mpr fun _ ⟨_, hβ, h⟩ ↦
    h ▸ contMultiPow_mem_contPolySubmodule ((mem_polyIdxFinset.mp hβ).trans hd)

/-- Constant functions belong to `contPolySubmodule n d` for every degree `d`. -/
theorem const_mem_contPolySubmodule {d : ℕ} (c : ℂ) :
    (fun _ : Fin n → ℝ ↦ c) ∈ contPolySubmodule n d := by
  convert Submodule.smul_mem (contPolySubmodule n d) c
    (contMultiPow_mem_contPolySubmodule (n := n) (d := d) (β := 0) (by simp)) using 1; ext; simp

/-- Coordinate functions `x ↦ (x l : ℂ)` belong to `contPolySubmodule n d` for `1 ≤ d`. -/
theorem coord_mem_contPolySubmodule {d : ℕ} (l : Fin n) (hd : 1 ≤ d) :
    (fun x : Fin n → ℝ ↦ (x l : ℂ)) ∈ contPolySubmodule n d := by
  have h1 : ∑ i : Fin n, Function.update (0 : Fin n → ℕ) l 1 i = 1 := by
    rw [sum_eq_single l] <;> simp_all
  simpa using contMultiPow_mem_contPolySubmodule (n := n) (d := d)
    (β := Function.update 0 l 1) (by omega)

/-- Product of polynomials in degrees `d₁` and `d₂` belongs to `contPolySubmodule n d` for
`d₁ + d₂ ≤ d`. -/
theorem mul_mem_contPolySubmodule {d₁ d₂ d : ℕ} (hd : d₁ + d₂ ≤ d) {P₁ P₂ : (Fin n → ℝ) → ℂ}
    (h₁ : P₁ ∈ contPolySubmodule n d₁) (h₂ : P₂ ∈ contPolySubmodule n d₂) :
    P₁ * P₂ ∈ contPolySubmodule n d := by
  obtain ⟨c₁, rfl⟩ := isContPolyOfDeg_iff.mp h₁; obtain ⟨c₂, rfl⟩ := isContPolyOfDeg_iff.mp h₂
  rw [show ((fun x : Fin n → ℝ ↦ ∑ β₁ ∈ polyIdxFinset n d₁, c₁ β₁ * contMultiPow x β₁) *
      (fun x : Fin n → ℝ ↦ ∑ β₂ ∈ polyIdxFinset n d₂, c₂ β₂ * contMultiPow x β₂)) =
      ∑ β₁ ∈ polyIdxFinset n d₁, ∑ β₂ ∈ polyIdxFinset n d₂,
        (c₁ β₁ * c₂ β₂) • fun x : Fin n → ℝ ↦ contMultiPow x (β₁ + β₂) from by
    ext x; simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    exact sum_congr rfl fun β₁ _ ↦ by
      rw [mul_sum]; exact sum_congr rfl fun β₂ _ ↦ by rw [contMultiPow_add_exp]; ring]
  refine Submodule.sum_mem _ fun β₁ hβ₁ ↦ Submodule.sum_mem _ fun β₂ hβ₂ ↦
    Submodule.smul_mem _ _ (contMultiPow_mem_contPolySubmodule ?_)
  rw [mem_polyIdxFinset] at hβ₁ hβ₂
  simpa [sum_add_distrib] using (Nat.add_le_add hβ₁ hβ₂).trans hd

/-- Shifted monomial `x ↦ contMultiPow (x + v) β` belongs to `contPolySubmodule n d` when
`∑ l, β l ≤ d`. -/
theorem contMultiPow_add_mem_contPolySubmodule {d : ℕ} {β : Fin n → ℕ}
    (hβ : ∑ l : Fin n, β l ≤ d) (v : Fin n → ℝ) :
    (fun x : Fin n → ℝ ↦ contMultiPow (x + v) β) ∈ contPolySubmodule n d := by
  suffices h : ∀ s : Finset (Fin n), (fun x : Fin n → ℝ ↦ ∏ l ∈ s,
      ((x l : ℂ) + (v l : ℂ)) ^ β l) ∈ contPolySubmodule n (∑ l ∈ s, β l) from
    (show (fun x : Fin n → ℝ ↦ contMultiPow (x + v) β) =
        fun x : Fin n → ℝ ↦ ∏ l ∈ univ, ((x l : ℂ) + (v l : ℂ)) ^ β l from by
      ext; simp [contMultiPow_def]) ▸ contPolySubmodule_mono hβ (h univ)
  intro s; classical induction s using Finset.induction_on with
  | empty => simpa using const_mem_contPolySubmodule (1 : ℂ)
  | @insert l s hl ih =>
    simp_rw [prod_insert hl, sum_insert hl]
    have hlin : (fun x : Fin n → ℝ ↦ (x l : ℂ) + (v l : ℂ)) ∈ contPolySubmodule n 1 :=
      Submodule.add_mem _ (coord_mem_contPolySubmodule l le_rfl) (const_mem_contPolySubmodule _)
    have hfac : (fun x : Fin n → ℝ ↦ ((x l : ℂ) + (v l : ℂ)) ^ β l) ∈
        contPolySubmodule n (β l) := by
      clear hl ih hβ; induction (β l) with
      | zero => simpa using const_mem_contPolySubmodule (1 : ℂ)
      | succ k ihk =>
        exact (show (fun x : Fin n → ℝ ↦ ((x l : ℂ) + (v l : ℂ)) ^ (k + 1)) =
          (fun x ↦ ((x l : ℂ) + (v l : ℂ)) ^ k) * (fun x ↦ (x l : ℂ) + (v l : ℂ)) by
            ext; simp [pow_succ]) ▸ mul_mem_contPolySubmodule le_rfl ihk hlin
    exact mul_mem_contPolySubmodule le_rfl hfac ih

/-- Translation invariance of `contPolySubmodule n d`. -/
theorem translate_mem_contPolySubmodule {d : ℕ} {P : (Fin n → ℝ) → ℂ}
    (hP : P ∈ contPolySubmodule n d) (v : Fin n → ℝ) :
    (fun x ↦ P (x + v)) ∈ contPolySubmodule n d := by
  induction hP using Submodule.span_induction with
  | mem _ hmem => rcases hmem with ⟨β, hβ, rfl⟩
                  exact contMultiPow_add_mem_contPolySubmodule (mem_polyIdxFinset.mp hβ) v
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => exact Submodule.smul_mem _ c hx

end ContPolynomials

/-! ### 2. Continuous `(p, q, s)`-Atoms and Taylor-Pairing Estimates -/

section ContAtoms

variable {p : ℝ} {q : ℝ≥0∞} {s : ℕ}

/-- Continuous `(p, q, s)`-atom supported on a continuous cube `Q` in `ℝ^n`. -/
structure IsContCubePQAtom (p : ℝ) (q : ℝ≥0∞) (s : ℕ) (Q : Set (Fin n → ℝ))
    (a : (Fin n → ℝ) → ℂ) : Prop where
  /-- The supporting set `Q` is a valid nonempty axis-aligned continuous cube. -/
  isContCube : IsContCube Q
  /-- The atom `a` is strongly measurable modulo null sets with respect to Lebesgue measure. -/
  aestronglyMeasurable : AEStronglyMeasurable a volume
  /-- The atom `a` vanishes pointwise outside `Q`. -/
  eq_zero_of_notMem : ∀ x, x ∉ Q → a x = 0
  /-- The `L^q` size condition `‖a‖_{L^q} ≤ |Q|^{1/q - 1/p}`. -/
  eLpNorm_le : eLpNorm a q volume ≤ ENNReal.ofReal ((volume.real Q) ^ (q.toReal⁻¹ - p⁻¹))
  /-- Polynomial-moment annihilation `∫ x in Q, x^β * a x = 0` for all `|β| ≤ s`. -/
  moment_eq_zero :
    ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∫ x in Q, contMultiPow x β * a x = 0

/-- Equivalence unfolding the fields of `IsContCubePQAtom`. -/
theorem isContCubePQAtom_def {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ} :
    IsContCubePQAtom p q s Q a ↔
      IsContCube Q ∧ AEStronglyMeasurable a volume ∧ (∀ x, x ∉ Q → a x = 0) ∧
      eLpNorm a q volume ≤ ENNReal.ofReal ((volume.real Q) ^ (q.toReal⁻¹ - p⁻¹)) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∫ x in Q, contMultiPow x β * a x = 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Characterization of continuous `(p, ∞, s)`-atoms. -/
theorem isContCubePQAtom_top_iff {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ} :
    IsContCubePQAtom p ∞ s Q a ↔
      IsContCube Q ∧ AEStronglyMeasurable a volume ∧ (∀ x, x ∉ Q → a x = 0) ∧
      eLpNorm a ∞ volume ≤ ENNReal.ofReal ((volume.real Q) ^ (-p⁻¹)) ∧
      (∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s → ∫ x in Q, contMultiPow x β * a x = 0) := by
  simp [isContCubePQAtom_def]

/-- The zero function is a continuous `(p, q, s)`-atom on any valid continuous cube `Q`. -/
theorem isContCubePQAtom_zero (p : ℝ) (q : ℝ≥0∞) (s : ℕ) {Q : Set (Fin n → ℝ)}
    (hQ : IsContCube Q) : IsContCubePQAtom p q s Q (0 : (Fin n → ℝ) → ℂ) where
  isContCube := hQ; aestronglyMeasurable := aestronglyMeasurable_zero
  eq_zero_of_notMem _ _ := rfl; eLpNorm_le := by simp
  moment_eq_zero _ _ := by simp

private lemma IsContCubePQAtom.support_subset {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q s Q a) : Function.support a ⊆ Q :=
  fun x hx ↦ Classical.byContradiction fun hxQ ↦ hx (ha.eq_zero_of_notMem x hxQ)

/-- Negation of a continuous `(p, q, s)`-atom is again a continuous `(p, q, s)`-atom. -/
theorem IsContCubePQAtom.neg {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q s Q a) : IsContCubePQAtom p q s Q (-a) where
  isContCube := ha.isContCube; aestronglyMeasurable := ha.aestronglyMeasurable.neg
  eq_zero_of_notMem x hx := by simp [ha.eq_zero_of_notMem x hx]
  eLpNorm_le := by simpa only [eLpNorm_neg] using ha.eLpNorm_le
  moment_eq_zero β hβ := by
    simp_rw [Pi.neg_apply, mul_neg, integral_neg, ha.moment_eq_zero β hβ, neg_zero]

/-- Scaling a continuous `(p, q, s)`-atom by `c` with `‖c‖ ≤ 1` preserves atomicity. -/
theorem IsContCubePQAtom.smul_of_norm_le_one {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q s Q a) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsContCubePQAtom p q s Q (c • a) where
  isContCube := ha.isContCube; aestronglyMeasurable := ha.aestronglyMeasurable.const_smul c
  eq_zero_of_notMem x hx := by simp [ha.eq_zero_of_notMem x hx]
  eLpNorm_le := by
    rw [eLpNorm_const_smul]
    exact (mul_le_of_le_one_left bot_le
      (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr hc)).trans ha.eLpNorm_le
  moment_eq_zero β hβ := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul,
      ha.moment_eq_zero β hβ, mul_zero]

/-- Antitonicity of continuous `(p, q, s)`-atoms in the integrability exponent `q` and moment
order `s`. -/
theorem IsContCubePQAtom.mono {q₁ q₂ : ℝ≥0∞} (hq₁ : 0 < q₁) (hq₁₂ : q₁ ≤ q₂) {s₁ s₂ : ℕ}
    (hs₁₂ : s₁ ≤ s₂) {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q₂ s₂ Q a) : IsContCubePQAtom p q₁ s₁ Q a := by
  refine ⟨ha.isContCube, ha.aestronglyMeasurable, ha.eq_zero_of_notMem, ?_,
    fun β hβ ↦ ha.moment_eq_zero β (hβ.trans hs₁₂)⟩
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict Q)
    (f := a) hq₁₂ hq₁
  simp_rw [Measure.restrict_apply_univ,
    eLpNorm_restrict_eq_of_support_subset ha.aestronglyMeasurable ha.support_subset] at hcmp
  have hrpow : ∀ α : ℝ, ENNReal.ofReal ((volume.real Q) ^ α) = (volume Q) ^ α := fun α ↦ by
    rw [← ENNReal.ofReal_rpow_of_pos ha.isContCube.volume_real_pos, measureReal_def,
      ENNReal.ofReal_toReal ha.isContCube.volume_lt_top.ne]
  have h1 : eLpNorm a q₂ volume * (volume Q) ^ (1 / q₁.toReal - 1 / q₂.toReal) ≤
      (volume Q) ^ (q₂.toReal⁻¹ - p⁻¹) * (volume Q) ^ (1 / q₁.toReal - 1 / q₂.toReal) :=
    mul_le_mul_of_nonneg_right (ha.eLpNorm_le.trans_eq (hrpow _)) bot_le
  refine hcmp.trans (h1.trans_eq ?_)
  rw [← ENNReal.rpow_add _ _ ha.isContCube.volume_pos.ne' ha.isContCube.volume_lt_top.ne, ← hrpow]
  congr 2; simp only [one_div]; ring

/-- `L¹` norm bound for a continuous `(p, q, s)`-atom when `1 ≤ q`. -/
theorem IsContCubePQAtom.eLpNorm_one_le (hq : 1 ≤ q) {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q s Q a) :
    eLpNorm a 1 volume ≤ ENNReal.ofReal ((volume.real Q) ^ (1 - p⁻¹)) := by
  simpa using (ha.mono zero_lt_one hq le_rfl).eLpNorm_le

/-- Unit `L¹` norm bound for a continuous `(1, q, s)`-atom when `1 ≤ q`. -/
theorem IsContCubePQAtom.eLpNorm_one_le_one (hq : 1 ≤ q) {Q : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom 1 q s Q a) : eLpNorm a 1 volume ≤ 1 := by
  simpa using ha.eLpNorm_one_le hq

/-- Unit `L^p` norm bound for a continuous `(p, q, s)`-atom when `0 < p` and `p ≤ q`. -/
theorem IsContCubePQAtom.eLpNorm_p_le_one (hp₀ : 0 < p) (hq : ENNReal.ofReal p ≤ q)
    {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom p q s Q a) :
    eLpNorm a (ENNReal.ofReal p) volume ≤ 1 := by
  simpa [ENNReal.toReal_ofReal hp₀.le] using
    (ha.mono (ENNReal.ofReal_pos.mpr hp₀) hq le_rfl).eLpNorm_le

/-- Every continuous `(p, q, s)`-atom with `1 ≤ q` is Lebesgue integrable on `ℝ^n`. -/
@[fun_prop] theorem IsContCubePQAtom.integrable (hq : 1 ≤ q) {Q : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom p q s Q a) : Integrable a volume :=
  memLp_one_iff_integrable.mp ((ha.eLpNorm_one_le hq).trans_lt ENNReal.ofReal_lt_top)

/-- Every continuous `(1, q, s)`-atom with `1 ≤ q` satisfies `∫ x, ‖a x‖ ≤ 1`. -/
theorem IsContCubePQAtom.integral_norm_le_one (hq : 1 ≤ q) {Q : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom 1 q s Q a) : ∫ x, ‖a x‖ ≤ 1 := by
  have h1 := ha.eLpNorm_one_le_one hq
  rw [eLpNorm_one_eq_lintegral_eNorm ha.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (ha.integrable hq)] at h1
  have htr := ENNReal.toReal_mono ENNReal.one_ne_top h1
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_one] at htr

/-- Every continuous `(p, q, s)`-atom has vanishing integral over `ℝ^n`. -/
theorem IsContCubePQAtom.integral_eq_zero {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q s Q a) : ∫ x, a x = 0 := by
  rw [← indicator_eq_self.mpr ha.support_subset, integral_indicator ha.isContCube.measurableSet]
  simpa using ha.moment_eq_zero 0 (by simp)

private lemma IsContCubePQAtom.integrableOn_continuous_mul (hq : 1 ≤ q) {Q : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom p q s Q a) {g : (Fin n → ℝ) → ℂ}
    (hg : Continuous g) : IntegrableOn (fun x ↦ g x * a x) Q volume := by
  rcases ha.isContCube with ⟨a₀, r, hr, rfl⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (fun l ↦ a₀ l + r / 2)
    (r / 2)).exists_bound_of_continuousOn hg.continuousOn
  refine (((ha.integrable hq).norm.integrableOn).const_mul (max M₀ 0)).mono'
    (hg.aestronglyMeasurable.restrict.mul ha.aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem (measurableSet_contCube a₀ r)] with x hx; simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM₀ x (contCube_subset_closedBall a₀ hr.le hx)).trans
    (le_max_left _ _)) (norm_nonneg _)

private lemma IsContCubePQAtom.setIntegral_norm_le (hq : 1 ≤ q) {a₀ : Fin n → ℝ} {r : ℝ}
    (hr : 0 < r) {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom p q s (contCube a₀ r) a) :
    ∫ x in contCube a₀ r, ‖a x‖ ≤ r ^ ((n : ℝ) * (1 - p⁻¹)) := by
  have h1 := ha.eLpNorm_one_le hq
  rw [eLpNorm_one_eq_lintegral_eNorm ha.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (ha.integrable hq), volume_real_contCube a₀ hr.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hr.le] at h1
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)] at htr
  exact (setIntegral_le_integral (ha.integrable hq).norm
    (.of_forall fun _ ↦ norm_nonneg _)).trans htr

/-- A continuous `(p, q, s)`-atom (`1 ≤ q`) annihilates `P` over `Q` for any polynomial
`P ∈ contPolySubmodule n d` with `d ≤ s`. -/
theorem IsContCubePQAtom.integral_poly_mul_eq_zero (hq : 1 ≤ q) {d : ℕ} (hd : d ≤ s)
    {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom p q s Q a)
    {P : (Fin n → ℝ) → ℂ} (hP : P ∈ contPolySubmodule n d) : ∫ x in Q, P x * a x = 0 := by
  obtain ⟨c, rfl⟩ := isContPolyOfDeg_iff.mp (contPolySubmodule_mono hd hP)
  rw [show (fun x : Fin n → ℝ ↦ (∑ β ∈ polyIdxFinset n s, c β * contMultiPow x β) * a x) =
      fun x ↦ ∑ β ∈ polyIdxFinset n s, c β * (contMultiPow x β * a x) from by
    ext; simp_rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
    integral_finsetSum _ fun β _ ↦
      (ha.integrableOn_continuous_mul hq (continuous_contMultiPow β)).const_mul _]
  exact sum_eq_zero fun β hβ ↦ by
    rw [integral_const_mul, ha.moment_eq_zero β (mem_polyIdxFinset.mp hβ), mul_zero]

/-- A continuous `(p, q, s)`-atom (`1 ≤ q`) satisfies `∫ x, a x * P x = 0` over `ℝ^n` for any
polynomial `P ∈ contPolySubmodule n d` with `d ≤ s`. -/
theorem IsContCubePQAtom.integral_mul_poly_eq_zero (hq : 1 ≤ q) {d : ℕ} (hd : d ≤ s)
    {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom p q s Q a)
    {P : (Fin n → ℝ) → ℂ} (hP : P ∈ contPolySubmodule n d) : ∫ x, a x * P x = 0 := by
  rw [← indicator_eq_self.mpr ((Function.support_mul_subset_left a P).trans ha.support_subset),
    integral_indicator ha.isContCube.measurableSet]
  simpa only [mul_comm] using ha.integral_poly_mul_eq_zero hq hd hP

/-- Spatial translation `x ↦ a (x - v)` of a continuous `(p, q, s)`-atom (`1 ≤ q`) is again a
continuous `(p, q, s)`-atom. -/
theorem IsContCubePQAtom.translate (hq : 1 ≤ q) {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q s Q a) (v : Fin n → ℝ) :
    IsContCubePQAtom p q s ((fun x ↦ x - v) ⁻¹' Q) (fun x ↦ a (x - v)) where
  isContCube := ha.isContCube.translate v
  aestronglyMeasurable := ha.aestronglyMeasurable.comp_quasiMeasurePreserving
    (measurePreserving_sub_right volume v).quasiMeasurePreserving
  eq_zero_of_notMem x hx := ha.eq_zero_of_notMem (x - v) hx
  eLpNorm_le := by
    have hmp := measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) v
    rw [show (fun x ↦ a (x - v)) = a ∘ (fun x ↦ x - v) from rfl,
      eLpNorm_comp_measurePreserving ha.aestronglyMeasurable hmp, measureReal_def,
      hmp.measure_preimage ha.isContCube.measurableSet.nullMeasurableSet]
    exact ha.eLpNorm_le
  moment_eq_zero β hβ := by
    have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) v
    have hmeas : AEStronglyMeasurable (fun x ↦ contMultiPow x β * a (x - v))
        (Measure.map (fun x ↦ x + v) volume) := by
      rw [hmp.map_eq]
      exact (continuous_contMultiPow β).aestronglyMeasurable.mul
        (ha.aestronglyMeasurable.comp_quasiMeasurePreserving
          (measurePreserving_sub_right volume v).quasiMeasurePreserving)
    have hset : ∫ x in (fun x ↦ x - v) ⁻¹' Q, contMultiPow x β * a (x - v) =
        ∫ y in Q, contMultiPow (y + v) β * a y := by
      conv_lhs => rw [← hmp.map_eq]
      rw [setIntegral_map (ha.isContCube.translate v).measurableSet hmeas hmp.aemeasurable,
        show (fun y ↦ y + v) ⁻¹' ((fun x ↦ x - v) ⁻¹' Q) = Q by ext; simp]; simp
    rw [hset]
    exact ha.integral_poly_mul_eq_zero hq le_rfl (contMultiPow_add_mem_contPolySubmodule hβ v)

/-! #### Taylor-Pairing Estimates on Continuous Atoms -/

/-- Test-function class `C_c^{s+1}(ℝ^n)` for continuous Hardy spaces. -/
@[expose] def IsContTestFun (n s : ℕ) (φ : (Fin n → ℝ) → ℂ) : Prop :=
  ContDiff ℝ (s + 1) φ ∧ HasCompactSupport φ

/-- Equivalence unfolding `IsContTestFun`. -/
theorem isContTestFun_def (n s : ℕ) (φ : (Fin n → ℝ) → ℂ) :
    IsContTestFun n s φ ↔ ContDiff ℝ (s + 1) φ ∧ HasCompactSupport φ := Iff.rfl

/-- Real-valued `C_c^{s+1}(ℝ^n)` functions lift to `IsContTestFun n s`. -/
theorem IsContTestFun.of_real_contDiff {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ (s + 1 : ℕ) g)
    (hsupp : HasCompactSupport g) : IsContTestFun n s (fun x ↦ (g x : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp hg, hsupp.comp_left Complex.ofReal_zero⟩

/-- Degree-`s` radial Taylor polynomial of `φ` centered at `a₀` evaluated at `x`. -/
@[expose] noncomputable def contTaylorPoly (φ : (Fin n → ℝ) → ℂ) (a₀ : Fin n → ℝ) (s : ℕ)
    (x : Fin n → ℝ) : ℂ :=
  taylorWithinEval (fun t : ℝ ↦ φ (a₀ + t • (x - a₀))) s (Set.Icc 0 1) 0 1

/-- Definitional expansion of `contTaylorPoly`. -/
theorem contTaylorPoly_def (φ : (Fin n → ℝ) → ℂ) (a₀ : Fin n → ℝ) (s : ℕ) (x : Fin n → ℝ) :
    contTaylorPoly φ a₀ s x =
      taylorWithinEval (fun t : ℝ ↦ φ (a₀ + t • (x - a₀))) s (Set.Icc 0 1) 0 1 := rfl

private lemma iteratedDeriv_line_comp {φ : (Fin n → ℝ) → ℂ} {k : ℕ} (hφ : ContDiff ℝ (s + 1) φ)
    (hk : k ≤ s + 1) (a₀ h : Fin n → ℝ) (t : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ φ (a₀ + u • h)) t =
      (iteratedFDeriv ℝ k φ (a₀ + t • h)) (fun _ : Fin k ↦ h) := by
  let L : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h
  have hψ : ContDiff ℝ (s + 1) (fun y : Fin n → ℝ ↦ φ (a₀ + y)) :=
    hφ.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, show (fun u : ℝ ↦ φ (a₀ + u • h)) =
      (fun y : Fin n → ℝ ↦ φ (a₀ + y)) ∘ L from funext fun _ ↦ by simp [L],
    ContinuousLinearMap.iteratedFDeriv_comp_right L hψ t (by exact_mod_cast hk)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, L,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
  rw [iteratedFDeriv_comp_add_left]

private lemma line_mem_contCube {a₀ x : Fin n → ℝ} {r : ℝ} (hr : 0 < r) (hx : x ∈ contCube a₀ r)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : a₀ + t • (x - a₀) ∈ contCube a₀ r := by
  have ha₀ : a₀ ∈ contCube a₀ r := mem_contCube.mpr fun _ ↦ ⟨le_rfl, lt_add_of_pos_right _ hr⟩
  convert (contCube_convex a₀ r) ha₀ hx (sub_nonneg.mpr ht.2) ht.1 (by ring) using 1
  ext; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private lemma contPolySubmodule_prod_linear {k : ℕ} (a₀ : Fin n → ℝ) (α : Fin k → Fin n) :
    (fun x : Fin n → ℝ ↦ ∏ i : Fin k, ((x (α i) - a₀ (α i) : ℝ) : ℂ)) ∈
      contPolySubmodule n k := by
  induction k with
  | zero => simpa using const_mem_contPolySubmodule (1 : ℂ)
  | succ m ihm =>
    have hmul : (fun x : Fin n → ℝ ↦ ∏ i : Fin (m + 1), ((x (α i) - a₀ (α i) : ℝ) : ℂ)) =
        (fun x ↦ ((x (α 0) - a₀ (α 0) : ℝ) : ℂ)) *
          (fun x ↦ ∏ i : Fin m, ((x (α i.succ) - a₀ (α i.succ) : ℝ) : ℂ)) := by
      ext; rw [Pi.mul_apply, Fin.prod_univ_succ]
    have hlin : (fun x : Fin n → ℝ ↦ ((x (α 0) - a₀ (α 0) : ℝ) : ℂ)) ∈ contPolySubmodule n 1 :=
      (show (fun x : Fin n → ℝ ↦ ((x (α 0) - a₀ (α 0) : ℝ) : ℂ)) =
        (fun x ↦ (x (α 0) : ℂ)) - fun _ ↦ (a₀ (α 0) : ℂ) by ext; simp) ▸ Submodule.sub_mem _
        (coord_mem_contPolySubmodule (α 0) le_rfl) (const_mem_contPolySubmodule _)
    exact hmul ▸ mul_mem_contPolySubmodule (d₁ := 1) (d₂ := m) (by omega) hlin
      (ihm fun i ↦ α i.succ)

/-- The radial Taylor polynomial `contTaylorPoly φ a₀ s` lies in `contPolySubmodule n s`. -/
theorem contTaylorPoly_mem_contPolySubmodule {φ : (Fin n → ℝ) → ℂ} (a₀ : Fin n → ℝ)
    (hφ : ContDiff ℝ (s + 1) φ) : contTaylorPoly φ a₀ s ∈ contPolySubmodule n s := by
  classical
  have hfun : contTaylorPoly φ a₀ s = ∑ k ∈ range (s + 1), (((Nat.factorial k : ℝ)⁻¹ : ℂ) •
      fun x : Fin n → ℝ ↦ (iteratedFDeriv ℝ k φ a₀) (fun _ : Fin k ↦ x - a₀)) := by
    ext x; rw [contTaylorPoly_def, taylor_within_apply]; simp only [Finset.sum_apply, Pi.smul_apply]
    refine sum_congr rfl fun k hk ↦ ?_; have hk_le : k ≤ s + 1 := (mem_range.mp hk).le
    have hline : ContDiff ℝ (s + 1) (fun t : ℝ ↦ φ (a₀ + t • (x - a₀))) :=
      hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hline.of_le (mod_cast hk_le)).contDiffAt (Set.left_mem_Icc.mpr zero_le_one),
      iteratedDeriv_line_comp hφ hk_le a₀ (x - a₀) 0]; simp [Complex.real_smul]
  rw [hfun]; refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
  let B := iteratedFDeriv ℝ k φ a₀
  have hB : (fun x : Fin n → ℝ ↦ B (fun _ : Fin k ↦ x - a₀)) =
      ∑ α : Fin k → Fin n, B (fun i ↦ Pi.single (M := fun _ ↦ ℝ) (α i) 1) •
        fun x : Fin n → ℝ ↦ ∏ i : Fin k, ((x (α i) - a₀ (α i) : ℝ) : ℂ) := by
    ext x; rw [show (fun _ : Fin k ↦ x - a₀) = fun _ : Fin k ↦ ∑ l : Fin n, (x - a₀) l •
      Pi.single (M := fun _ ↦ ℝ) l 1 from funext fun _ ↦ pi_eq_sum_univ' (x - a₀), B.map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, ContinuousMultilinearMap.map_smul_univ,
      Pi.sub_apply]
    exact sum_congr rfl fun α _ ↦ by simp [Complex.real_smul, mul_comm]
  rw [hB]; exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _
    (contPolySubmodule_mono (Nat.lt_succ_iff.mp (mem_range.mp hk))
      (contPolySubmodule_prod_linear a₀ α))

/-- Radial Taylor remainder bound `‖φ x - contTaylorPoly φ a₀ s x‖ ≤ M / s! * r ^ (s + 1)` on
`contCube a₀ r`. -/
theorem norm_sub_contTaylorPoly_le {φ : (Fin n → ℝ) → ℂ} {a₀ : Fin n → ℝ} {r M : ℝ}
    (hφ : ContDiff ℝ (s + 1) φ) (hr : 0 < r)
    (hM : ∀ x ∈ contCube a₀ r, ‖iteratedFDeriv ℝ (s + 1) φ x‖ ≤ M)
    {x : Fin n → ℝ} (hx : x ∈ contCube a₀ r) :
    ‖φ x - contTaylorPoly φ a₀ s x‖ ≤ (Nat.factorial s : ℝ)⁻¹ * M * r ^ (s + 1) := by
  let g : ℝ → ℂ := fun t ↦ φ (a₀ + t • (x - a₀))
  have hg : ContDiff ℝ (s + 1) g := hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hdiff_le : ‖x - a₀‖ ≤ r := (pi_norm_le_iff_of_nonneg hr.le).mpr fun l ↦ by
    have hxl := mem_contCube.mp hx l
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxl.1)]; linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM a₀ (mem_contCube.mpr fun _ ↦ ⟨le_rfl, lt_add_of_pos_right _ hr⟩))
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (s + 1) g (Set.Icc 0 1) t‖ ≤ M * r ^ (s + 1) := fun t ht ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hg.contDiffAt ht,
      iteratedDeriv_line_comp hφ le_rfl a₀ (x - a₀) t]
    have hcm := (iteratedFDeriv ℝ (s + 1) φ (a₀ + t • (x - a₀))).le_opNorm
      (fun _ : Fin (s + 1) ↦ x - a₀)
    simp only [prod_const, card_univ, Fintype.card_fin] at hcm
    exact hcm.trans (mul_le_mul (hM _ (line_mem_contCube hr hx ht))
      (pow_le_pow_left₀ (norm_nonneg _) hdiff_le _) (pow_nonneg (norm_nonneg _) _) hM0)
  rw [contTaylorPoly_def, show φ x = g 1 by simp [g]]
  refine (taylor_mean_remainder_bound hg.contDiffOn
    (Set.right_mem_Icc.mpr zero_le_one) hbound).trans_eq ?_
  simp only [sub_zero, one_pow, mul_one]; ring

private lemma IsContCubePQAtom.integrable_mul_continuous (hq : 1 ≤ q) {Q : Set (Fin n → ℝ)}
    {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom p q s Q a) {φ : (Fin n → ℝ) → ℂ}
    (hφ : Continuous φ) :
    IntegrableOn (fun x ↦ a x * φ x) Q volume ∧ Integrable (fun x ↦ a x * φ x) volume := by
  have hint_on : IntegrableOn (fun x ↦ a x * φ x) Q volume :=
    (ha.integrableOn_continuous_mul hq hφ).congr_fun (fun _ _ ↦ mul_comm _ _)
      ha.isContCube.measurableSet
  refine ⟨hint_on, ?_⟩
  rwa [← indicator_eq_self.mpr ((Function.support_mul_subset_left a φ).trans ha.support_subset),
    integrable_indicator_iff ha.isContCube.measurableSet]

/-- Zero-order atom pairing bound `‖∫ a * φ‖ ≤ M₀ * r ^ (n * (1 - p⁻¹))` for continuous `φ`
bounded by `M₀` on `contCube a₀ r`. -/
theorem IsContCubePQAtom.norm_integral_mul_le_zero_order (hq : 1 ≤ q) {φ : (Fin n → ℝ) → ℂ}
    (hφ : Continuous φ) {a₀ : Fin n → ℝ} {r M₀ : ℝ} (hr : 0 < r)
    (hM : ∀ x ∈ contCube a₀ r, ‖φ x‖ ≤ M₀) {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q s (contCube a₀ r) a) :
    Integrable (fun x ↦ a x * φ x) volume ∧
      ‖∫ x, a x * φ x‖ ≤ M₀ * r ^ ((n : ℝ) * (1 - p⁻¹)) := by
  obtain ⟨hint_on, hint⟩ := ha.integrable_mul_continuous hq hφ
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans
    (hM a₀ (mem_contCube.mpr fun _ ↦ ⟨le_rfl, lt_add_of_pos_right _ hr⟩))
  refine ⟨hint, ?_⟩
  rw [← indicator_eq_self.mpr ((Function.support_mul_subset_left a φ).trans ha.support_subset),
    integral_indicator (measurableSet_contCube a₀ r)]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint_on.norm
    ((ha.integrable hq).norm.integrableOn.const_mul M₀) (measurableSet_contCube a₀ r)
    fun x hx ↦ ?_).trans ?_)
  · simpa only [norm_mul, mul_comm] using mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg (a x))
  · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (ha.setIntegral_norm_le hq hr) hM0

/-- Taylor atom pairing bound `‖∫ a * φ‖ ≤ M / s! * r ^ (s + 1 + n * (1 - p⁻¹))` using
vanishing polynomial moments up to degree `s`. -/
theorem IsContCubePQAtom.norm_integral_mul_le_taylor (hq : 1 ≤ q) {φ : (Fin n → ℝ) → ℂ}
    (hφ : ContDiff ℝ (s + 1) φ) {a₀ : Fin n → ℝ} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ x ∈ contCube a₀ r, ‖iteratedFDeriv ℝ (s + 1) φ x‖ ≤ M)
    {a : (Fin n → ℝ) → ℂ} (ha : IsContCubePQAtom p q s (contCube a₀ r) a) :
    Integrable (fun x ↦ a x * φ x) volume ∧
      ‖∫ x, a x * φ x‖ ≤ (Nat.factorial s : ℝ)⁻¹ * M * r ^ (s + 1 + (n : ℝ) * (1 - p⁻¹)) := by
  obtain ⟨_, hint⟩ := ha.integrable_mul_continuous hq hφ.continuous; refine ⟨hint, ?_⟩
  let P := contTaylorPoly φ a₀ s
  have hP_poly : P ∈ contPolySubmodule n s := contTaylorPoly_mem_contPolySubmodule a₀ hφ
  have hP_cont : Continuous P := by
    obtain ⟨c, hc⟩ := isContPolyOfDeg_iff.mp hP_poly; rw [hc]
    have _ : ∀ β : Fin n → ℕ, Continuous fun x : Fin n → ℝ ↦ c β * contMultiPow x β :=
      fun β ↦ continuous_const.mul (continuous_contMultiPow β); fun_prop
  have hsub := ha.norm_integral_mul_le_zero_order hq (hφ.continuous.sub hP_cont) hr
    (fun x hx ↦ norm_sub_contTaylorPoly_le hφ hr hM hx)
  have hint_eq : ∫ x, a x * φ x = ∫ x, a x * (φ x - P x) := by
    rw [show (fun x ↦ a x * φ x) = fun x ↦ a x * (φ x - P x) + a x * P x from by ext; ring,
      integral_add (by simpa using hsub.1) (ha.integrable_mul_continuous hq hP_cont).2,
      ha.integral_mul_poly_eq_zero hq le_rfl hP_poly, add_zero]
  refine (hint_eq ▸ hsub.2).trans_eq ?_
  rw [mul_assoc ((Nat.factorial s : ℝ)⁻¹ * M), ← Real.rpow_natCast r (s + 1), ← Real.rpow_add hr]
  congr 2; push_cast; ring

/-- Combined small- and large-scale pairing bound for a test function `φ ∈ C_c^{s+1}(ℝ^n)`
against any continuous `(p, q, s)`-atom (`1 ≤ q`). -/
theorem IsContTestFun.exists_bound_atom_integral_mul (hq : 1 ≤ q) {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsContTestFun n s φ) :
    ∃ C ≥ 0, ∀ (a₀ : Fin n → ℝ) (r : ℝ), 0 < r → ∀ {a : (Fin n → ℝ) → ℂ},
      IsContCubePQAtom p q s (contCube a₀ r) a →
        ‖∫ x, a x * φ x‖ ≤
          C * min (r ^ ((n : ℝ) * (1 - p⁻¹))) (r ^ (s + 1 + (n : ℝ) * (1 - p⁻¹))) := by
  obtain ⟨M, hM0, hM⟩ := hφ.2.exists_bound_iteratedFDeriv_of_contDiff hφ.1
  refine ⟨M, hM0, fun a₀ r hr a ha ↦ ?_⟩
  have h0 := (ha.norm_integral_mul_le_zero_order hq hφ.1.continuous hr
    fun y _ ↦ by simpa using hM 0 (Nat.zero_le _) y).2
  have hs := (ha.norm_integral_mul_le_taylor hq hφ.1 hr (fun y _ ↦ hM (s + 1) le_rfl y)).2
  have hfact : (Nat.factorial s : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; exact_mod_cast Nat.factorial_pos s
  rw [mul_min_of_nonneg _ _ hM0]
  exact le_min h0 (hs.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hM0 hfact)
    (Real.rpow_nonneg hr.le _)))

/-- Uniform atom-pairing bound `‖∫ a * φ‖ ≤ M` for `0 < p ≤ 1 ≤ q` and `s ≥ ⌊n(p⁻¹ - 1)⌋` from
global bounds `‖φ‖ ≤ M` and `‖D^{s+1} φ‖ ≤ M`. -/
theorem IsContCubePQAtom.norm_integral_mul_le_of_global_bound (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hq : 1 ≤ q) (hs : discreteHardyOrder n p ≤ s) {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ}
    (ha : IsContCubePQAtom p q s Q a) {φ : (Fin n → ℝ) → ℂ} (hφ : ContDiff ℝ (s + 1) φ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM_zero : ∀ x, ‖φ x‖ ≤ M)
    (hM_top : ∀ x, ‖iteratedFDeriv ℝ (s + 1) φ x‖ ≤ M) : ‖∫ x, a x * φ x‖ ≤ M := by
  rcases ha.isContCube with ⟨a₀, r, hr, rfl⟩; rcases le_or_gt r 1 with hr1 | hr1
  · have h1 := (ha.norm_integral_mul_le_taylor hq hφ hr fun y _ ↦ hM_top y).2
    have hfact : (Nat.factorial s : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]; exact_mod_cast Nat.factorial_pos s
    have hexp : 0 ≤ (s : ℝ) + 1 + (n : ℝ) * (1 - p⁻¹) := by
      have hlt := lt_discreteHardyOrder_add_one n p
      have hs_c : (discreteHardyOrder n p : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs; linarith
    exact h1.trans ((mul_le_of_le_one_right (mul_nonneg (by positivity) hM0)
      (Real.rpow_le_one hr.le hr1 hexp)).trans (mul_le_of_le_one_left hM0 hfact))
  · exact (ha.norm_integral_mul_le_zero_order hq hφ.continuous hr fun y _ ↦
      hM_zero y).2.trans (mul_le_of_le_one_right hM0 (Real.rpow_le_one_of_one_le_of_nonpos
        hr1.le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
          (sub_nonpos.mpr ((one_le_inv₀ hp₀).mpr hp₁)))))

/-- Uniform pairing bound `‖∫ a * φ‖ ≤ C` for `φ ∈ C_c^{s+1}(ℝ^n)` over all continuous
`(p, q, s)`-atoms (`0 < p ≤ 1 ≤ q`, `s ≥ ⌊n(p⁻¹ - 1)⌋`). -/
theorem IsContTestFun.exists_uniform_bound_atom_integral_mul (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hq : 1 ≤ q) (hs : discreteHardyOrder n p ≤ s) {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsContTestFun n s φ) :
    ∃ C ≥ 0, ∀ {Q : Set (Fin n → ℝ)} {a : (Fin n → ℝ) → ℂ},
      IsContCubePQAtom p q s Q a → ‖∫ x, a x * φ x‖ ≤ C := by
  obtain ⟨M, hM0, hM⟩ := hφ.2.exists_bound_iteratedFDeriv_of_contDiff hφ.1
  exact ⟨M, hM0, fun ha ↦ ha.norm_integral_mul_le_of_global_bound hp₀ hp₁ hq hs hφ.1 hM0
    (fun y ↦ by simpa using hM 0 (Nat.zero_le _) y) (fun y ↦ hM (s + 1) le_rfl y)⟩

end ContAtoms

end PaperLib.BozaCarroDiscreteHardy
