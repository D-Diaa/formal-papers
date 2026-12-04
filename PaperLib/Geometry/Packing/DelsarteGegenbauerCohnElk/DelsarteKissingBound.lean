module

public import PaperLib.Geometry.SpherePacking.DelsarteBound
public import PaperLib.Geometry.SpherePacking.DensestLattice
public import PaperLib.Geometry.SpherePacking.KissingNumber
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Roots

import PaperLib.Geometry.SpherePacking.KissingLattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Module.ZLattice.RealModel

/-!
# Delsarte Spherical-Code LP Bound, Schoenberg PSD, and Kissing Numbers in Dimensions 8 and 24

Develops the Delsarte–Goethals–Seidel linear programming framework for Euclidean spherical codes and
the exact kissing numbers $\tau(8) = 240$ and $\tau(24) = 196560$ under standard Lean axioms.

## Main declarations

- `gegenbauerPoly`, `sphericalGegenbauerPoly`, `sphericalGegenbauerPoly_ode`,
  `normalizedTraceFreePoly_eq_sphericalGegenbauerPoly`: classical and normalized spherical
  Gegenbauer polynomials, bridging directly to the canonical compiling carrier
  `EuclideanGeometry.normalizedTraceFreePoly` (`PaperLib.Geometry.SpherePacking.DelsarteBound`).
- `gegenbauerPoly_positiveDefinite_schoenberg`: Schoenberg positive-semidefiniteness of Gegenbauer
  kernel matrices on unit spheres in $\mathbb{R}^n$ ($n \ge 2$).
- `delsarteGoethalsSeidel_sphericalCode_lpBound`, `rankin_simplex_bound`, `rankin_orthoplex_bound`:
  Delsarte–Goethals–Seidel LP bound and sharp Rankin simplex and orthoplex bounds with witnesses.
- `odlyzkoSloaneEightPoly_certificate`, `odlyzkoSloaneLeechPoly_certificate`,
  `delsarteKissing_e8Is240_leechIs196560_exact`: Odlyzko–Sloane / Levenshtein LP certificates and
  exact kissing numbers $\tau(8) = 240$ ($E_8$ root shell) and $\tau(24) = 196560$ (Leech lattice).
-/

public section

noncomputable section

open Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace KnotTheory.FaryMilnorVirtualDelsarte

/-! ### Section 0: Classical and Spherical Gegenbauer Polynomials -/

/-- Classical Gegenbauer polynomials $C_n^{(\lambda)}$ over a characteristic-zero field $K$. -/
@[expose]
def gegenbauerPoly (K : Type*) [Field K] [CharZero K] (lam : K) : ℕ → Polynomial K
  | 0 => 1
  | 1 => Polynomial.C (2 * lam) * Polynomial.X
  | n + 2 =>
    Polynomial.C ((2 * ((n : K) + lam + 1)) / ((n : K) + 2)) * Polynomial.X *
        gegenbauerPoly K lam (n + 1) -
      Polynomial.C (((n : K) + 2 * lam) / ((n : K) + 2)) * gegenbauerPoly K lam n

/-- Definitional three-term recurrence unfolding of `gegenbauerPoly`. -/
theorem gegenbauerPoly_def (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    gegenbauerPoly K lam n = match n with
      | 0 => 1 | 1 => Polynomial.C (2 * lam) * Polynomial.X
      | k + 2 => Polynomial.C ((2 * ((k : K) + lam + 1)) / ((k : K) + 2)) * Polynomial.X *
          gegenbauerPoly K lam (k + 1) -
        Polynomial.C (((k : K) + 2 * lam) / ((k : K) + 2)) * gegenbauerPoly K lam k := by
  cases n with | zero => rfl | succ m => cases m <;> rfl

/-- Base case `n = 0` of `gegenbauerPoly`. -/
@[simp] theorem gegenbauerPoly_zero (K : Type*) [Field K] [CharZero K] (lam : K) :
    gegenbauerPoly K lam 0 = 1 := rfl

/-- Base case `n = 1` of `gegenbauerPoly`. -/
@[simp] theorem gegenbauerPoly_one (K : Type*) [Field K] [CharZero K] (lam : K) :
    gegenbauerPoly K lam 1 = Polynomial.C (2 * lam) * Polynomial.X := rfl

/-- Recurrence step `n + 2` for `gegenbauerPoly`. -/
theorem gegenbauerPoly_add_two (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    gegenbauerPoly K lam (n + 2) =
      Polynomial.C ((2 * ((n : K) + lam + 1)) / ((n : K) + 2)) * Polynomial.X *
          gegenbauerPoly K lam (n + 1) -
        Polynomial.C (((n : K) + 2 * lam) / ((n : K) + 2)) * gegenbauerPoly K lam n := rfl

/-- Vanishing of `gegenbauerPoly K 0 (m + 1)` at parameter `lam = 0`. -/
@[simp] theorem gegenbauerPoly_zero_param_succ (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    gegenbauerPoly K 0 (m + 1) = 0 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [gegenbauerPoly_add_two, gegenbauerPoly_one, gegenbauerPoly_zero]; simp
  | more m ih0 ih1 => rw [gegenbauerPoly_add_two, ih0, ih1]; simp

private lemma eval_one_gegenbauerPoly_succ (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    ((n : K) + 1) * (gegenbauerPoly K lam (n + 1)).eval 1 =
      (2 * lam + (n : K)) * (gegenbauerPoly K lam n).eval 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm2 : (m : K) + 2 ≠ 0 := by rw [← Nat.cast_ofNat, ← Nat.cast_add, Nat.cast_ne_zero]; omega
    have hstep : ((m : K) + 2) * (gegenbauerPoly K lam (m + 2)).eval 1 =
        2 * ((m : K) + lam + 1) * (gegenbauerPoly K lam (m + 1)).eval 1 -
          ((m : K) + 2 * lam) * (gegenbauerPoly K lam m).eval 1 := by
      rw [gegenbauerPoly_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_one]; field_simp [hm2]
    push_cast; linear_combination hstep + ih

/-- Closed-form evaluation `(gegenbauerPoly K lam n).eval 1`. -/
theorem eval_one_gegenbauerPoly (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam n).eval 1 =
      (∏ j ∈ Finset.range n, (2 * lam + (j : K))) / (Nat.factorial n : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (n : K) + 1 ≠ 0 := by
      rw [← Nat.cast_succ, Nat.cast_ne_zero]; exact Nat.succ_ne_zero n
    have hfac : (Nat.factorial n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hs := congrArg (· / ((n : K) + 1)) (eval_one_gegenbauerPoly_succ K lam n)
    rw [ih, mul_div_cancel_left₀ _ hn1] at hs
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hs]
    field_simp [hn1, hfac]

/-- Positivity of `(gegenbauerPoly ℝ lam n).eval 1` for positive parameter `0 < lam`. -/
theorem eval_one_gegenbauerPoly_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    0 < (gegenbauerPoly ℝ lam n).eval 1 := by
  rw [eval_one_gegenbauerPoly]
  exact div_pos (Finset.prod_pos fun j _ ↦ by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n))

/-- Normalized spherical Gegenbauer polynomials $P_k^{(D)}$ with $P_k^{(D)}(1) = 1$. -/
@[expose]
def sphericalGegenbauerPoly (K : Type*) [Field K] [CharZero K] (D : ℕ) : ℕ → Polynomial K
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 =>
    Polynomial.C ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) * Polynomial.X *
        sphericalGegenbauerPoly K D (k + 1) -
      Polynomial.C (((k : K) + 1) / ((k : K) + (D : K) - 1)) * sphericalGegenbauerPoly K D k

/-- Definitional three-term recurrence unfolding of `sphericalGegenbauerPoly`. -/
theorem sphericalGegenbauerPoly_def (K : Type*) [Field K] [CharZero K] (D k : ℕ) :
    sphericalGegenbauerPoly K D k = match k with
      | 0 => 1 | 1 => Polynomial.X
      | m + 2 => Polynomial.C ((2 * (m : K) + (D : K)) / ((m : K) + (D : K) - 1)) *
          Polynomial.X * sphericalGegenbauerPoly K D (m + 1) -
        Polynomial.C (((m : K) + 1) / ((m : K) + (D : K) - 1)) *
          sphericalGegenbauerPoly K D m := by
  cases k with | zero => rfl | succ m => cases m <;> rfl

/-- Base case `k = 0` of `sphericalGegenbauerPoly`. -/
@[simp] theorem sphericalGegenbauerPoly_zero (K : Type*) [Field K] [CharZero K] (D : ℕ) :
    sphericalGegenbauerPoly K D 0 = 1 := rfl

/-- Base case `k = 1` of `sphericalGegenbauerPoly`. -/
@[simp] theorem sphericalGegenbauerPoly_one (K : Type*) [Field K] [CharZero K] (D : ℕ) :
    sphericalGegenbauerPoly K D 1 = Polynomial.X := rfl

/-- Recurrence step `k + 2` for `sphericalGegenbauerPoly`. -/
theorem sphericalGegenbauerPoly_add_two (K : Type*) [Field K] [CharZero K] (D k : ℕ) :
    sphericalGegenbauerPoly K D (k + 2) =
      Polynomial.C ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) * Polynomial.X *
          sphericalGegenbauerPoly K D (k + 1) -
        Polynomial.C (((k : K) + 1) / ((k : K) + (D : K) - 1)) * sphericalGegenbauerPoly K D k :=
          rfl

private lemma cast_sub_one_ne_zero (K : Type*) [Field K] [CharZero K] {D : ℕ} (hD : 2 ≤ D)
    (k : ℕ) : (k : K) + (D : K) - 1 ≠ 0 := by
  rw [show (k : K) + (D : K) - 1 = ((k + D - 1 : ℕ) : K) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring, Nat.cast_ne_zero]; omega

/-- Normalization `(sphericalGegenbauerPoly K D k).eval 1 = 1` for `2 ≤ D`. -/
@[simp] theorem eval_one_sphericalGegenbauerPoly (K : Type*) [Field K] [CharZero K]
    {D : ℕ} (hD : 2 ≤ D) (k : ℕ) : (sphericalGegenbauerPoly K D k).eval 1 = 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [sphericalGegenbauerPoly_add_two]; simp only [Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, ih0, ih1, mul_one]
    field_simp [cast_sub_one_ne_zero K hD k]; ring

/-- Exact degree `(sphericalGegenbauerPoly K D k).natDegree = k` for `2 ≤ D`. -/
theorem natDegree_sphericalGegenbauerPoly (K : Type*) [Field K] [CharZero K]
    {D : ℕ} (hD : 2 ≤ D) (k : ℕ) : (sphericalGegenbauerPoly K D k).natDegree = k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hnum : 2 * (k : K) + (D : K) ≠ 0 := by
      rw [show 2 * (k : K) + (D : K) = ((2 * k + D : ℕ) : K) by push_cast; ring,
        Nat.cast_ne_zero]; omega
    have hc1 := div_ne_zero hnum (cast_sub_one_ne_zero K hD k)
    have hP1 : sphericalGegenbauerPoly K D (k + 1) ≠ 0 := fun h0 ↦ by
      have := eval_one_sphericalGegenbauerPoly K hD (k + 1); rw [h0, Polynomial.eval_zero] at this
      exact zero_ne_one this
    have hdeg1 : (Polynomial.C ((2 * (k : K) + (D : K)) / ((k : K) + (D : K) - 1)) *
        Polynomial.X * sphericalGegenbauerPoly K D (k + 1)).natDegree = k + 2 := by
      rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc1) Polynomial.X_ne_zero)
        hP1, Polynomial.natDegree_C_mul_X _ hc1, ih1]; omega
    have hdeg0 : (Polynomial.C (((k : K) + 1) / ((k : K) + (D : K) - 1)) *
        sphericalGegenbauerPoly K D k).natDegree < k + 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [ih0]; omega)
    rw [sphericalGegenbauerPoly_add_two,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt (hdeg1 ▸ hdeg0), hdeg1]

private lemma sphericalGegenbauerPoly_deriv_rels (K : Type*) [Field K] [CharZero K]
    {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    ((1 - Polynomial.X ^ 2) * (sphericalGegenbauerPoly K D (k + 1)).derivative +
        Polynomial.C ((k : K) + 1) * Polynomial.X * sphericalGegenbauerPoly K D (k + 1) =
      Polynomial.C ((k : K) + 1) * sphericalGegenbauerPoly K D k) ∧
    (Polynomial.C ((k : K) + (D : K) - 2) *
        (Polynomial.X * (sphericalGegenbauerPoly K D (k + 1)).derivative -
          Polynomial.C ((k : K) + 1) * sphericalGegenbauerPoly K D (k + 1)) =
      Polynomial.C ((k : K) + 1) * (sphericalGegenbauerPoly K D k).derivative) := by
  induction k with
  | zero =>
    simp only [sphericalGegenbauerPoly_one, sphericalGegenbauerPoly_zero,
      Polynomial.derivative_X, Polynomial.derivative_one, Nat.cast_zero, zero_add, map_one]
    constructor <;> ring
  | succ k ih =>
    have hden := cast_sub_one_ne_zero K hD k
    have hrec : Polynomial.C ((k : K) + (D : K) - 1) * sphericalGegenbauerPoly K D (k + 2) =
        Polynomial.C (2 * (k : K) + (D : K)) * Polynomial.X *
            sphericalGegenbauerPoly K D (k + 1) -
          Polynomial.C ((k : K) + 1) * sphericalGegenbauerPoly K D k := by
      rw [sphericalGegenbauerPoly_add_two, mul_sub]
      simp only [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hden]
    have hrec_d := congrArg Polynomial.derivative hrec
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_X, mul_one] at hrec_d
    have hP2d : Polynomial.C ((k : K) + (D : K) - 1) *
          (sphericalGegenbauerPoly K D (k + 2)).derivative =
        Polynomial.C ((k : K) + 2) *
          (Polynomial.C ((k : K) + (D : K) - 1) * sphericalGegenbauerPoly K D (k + 1) +
            Polynomial.X * (sphericalGegenbauerPoly K D (k + 1)).derivative) := by
      have ih2' := ih.2
      simp only [map_add, map_sub, map_mul, map_ofNat, map_one, map_natCast] at hrec_d ih2' ⊢
      linear_combination hrec_d + ih2'
    have ih1' := ih.1
    have h1_scaled : Polynomial.C ((k : K) + (D : K) - 1) *
        ((1 - Polynomial.X ^ 2) * (sphericalGegenbauerPoly K D (k + 2)).derivative +
          Polynomial.C (((k + 1 : ℕ) : K) + 1) * Polynomial.X *
            sphericalGegenbauerPoly K D (k + 2) -
          Polynomial.C (((k + 1 : ℕ) : K) + 1) * sphericalGegenbauerPoly K D (k + 1)) = 0 := by
      push_cast
      simp only [map_add, map_sub, map_mul, map_ofNat, map_one, map_natCast] at hrec hP2d ih1' ⊢
      linear_combination (1 - Polynomial.X ^ 2) * hP2d +
        ((k : Polynomial K) + 2) * Polynomial.X * hrec +
        ((k : Polynomial K) + 2) * Polynomial.X * ih1'
    refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1_scaled).resolve_left
      (Polynomial.C_ne_zero.mpr hden)), ?_⟩
    push_cast
    simp only [map_add, map_sub, map_mul, map_ofNat, map_one, map_natCast] at hrec hP2d ih1' ⊢
    linear_combination Polynomial.X * hP2d - ((k : Polynomial K) + 2) * hrec -
      ((k : Polynomial K) + 2) * ih1'

/-- Second-order spherical Gegenbauer differential equation for `2 ≤ D`. -/
theorem sphericalGegenbauerPoly_ode (K : Type*) [Field K] [CharZero K]
    {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    (1 - Polynomial.X ^ 2) * (sphericalGegenbauerPoly K D k).derivative.derivative -
      Polynomial.C ((D : K) - 1) * Polynomial.X * (sphericalGegenbauerPoly K D k).derivative +
      Polynomial.C ((k : K) * ((k : K) + (D : K) - 2)) * sphericalGegenbauerPoly K D k = 0 := by
  rcases k with _ | m
  · simp
  · obtain ⟨h1, h2⟩ := sphericalGegenbauerPoly_deriv_rels K hD m
    have hd := congrArg Polynomial.derivative h1
    simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_one, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_mul, zero_add, zero_sub, mul_one] at hd
    push_cast; simp only [map_add, map_sub, map_mul, map_ofNat, map_one, map_natCast] at hd h2 ⊢
    linear_combination hd - h2

/-- Normalized conversion between `sphericalGegenbauerPoly K D k` and `gegenbauerPoly`
(`3 ≤ D`). -/
theorem sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly (K : Type*) [Field K] [CharZero K]
    {D : ℕ} (hD : 3 ≤ D) (k : ℕ) :
    sphericalGegenbauerPoly K D k =
      Polynomial.C ((gegenbauerPoly K (((D : K) - 2) / 2) k).eval 1)⁻¹ *
        gegenbauerPoly K (((D : K) - 2) / 2) k := by
  let lam : K := ((D : K) - 2) / 2
  have h2lam : 2 * lam = (D : K) - 2 := by dsimp only [lam]; ring
  have hv_ne : ∀ m : ℕ, (gegenbauerPoly K lam m).eval 1 ≠ 0 := fun m ↦ by
    rw [eval_one_gegenbauerPoly]
    refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    rw [h2lam, show (D : K) - 2 + (j : K) = ((D - 2 + j : ℕ) : K) by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring, Nat.cast_ne_zero]; omega
  have hmul : ∀ m : ℕ,
      Polynomial.C ((gegenbauerPoly K lam m).eval 1) * sphericalGegenbauerPoly K D m =
        gegenbauerPoly K lam m := by
    intro m; induction m using Nat.twoStepInduction with
    | zero => simp
    | one => simp [h2lam]
    | more m ih0 ih1 =>
      have hm2 : (m : K) + 2 ≠ 0 := by
        rw [← Nat.cast_ofNat, ← Nat.cast_add, Nat.cast_ne_zero]; omega
      have hden := cast_sub_one_ne_zero K (by omega : 2 ≤ D) m
      have hs0 := eval_one_gegenbauerPoly_succ K lam m
      have hs1 := eval_one_gegenbauerPoly_succ K lam (m + 1); push_cast at hs1
      have hv2 : ((m : K) + 2) * (gegenbauerPoly K lam (m + 2)).eval 1 =
          ((m : K) + (D : K) - 1) * (gegenbauerPoly K lam (m + 1)).eval 1 := by
        rw [show (m : K) + 2 = (m : K) + 1 + 1 by ring, hs1, h2lam]; ring
      have hA : (gegenbauerPoly K lam (m + 2)).eval 1 *
            ((2 * (m : K) + (D : K)) / ((m : K) + (D : K) - 1)) =
          (2 * ((m : K) + lam + 1) / ((m : K) + 2)) * (gegenbauerPoly K lam (m + 1)).eval 1 := by
        field_simp [hden, hm2]; rw [show 2 * ((m : K) + (D : K) - 1) * ((m : K) + lam + 1) =
          ((m : K) + (D : K) - 1) * (2 * (m : K) + (D : K)) by dsimp only [lam]; ring]
        linear_combination (2 * (m : K) + (D : K)) * hv2
      have hB : (gegenbauerPoly K lam (m + 2)).eval 1 * (((m : K) + 1) / ((m : K) + (D : K) - 1)) =
          (((m : K) + 2 * lam) / ((m : K) + 2)) * (gegenbauerPoly K lam m).eval 1 := by
        field_simp [hden, hm2]
        linear_combination ((m : K) + 1) * hv2 + ((m : K) + (D : K) - 1) * hs0
      nth_rw 2 [gegenbauerPoly_add_two]
      rw [sphericalGegenbauerPoly_add_two, mul_sub, ← ih0, ← ih1]
      simp only [← mul_assoc]; rw [← map_mul Polynomial.C, hA, ← map_mul Polynomial.C, hB]
      simp only [map_mul]; ring
  nth_rw 2 [← hmul k]
  rw [← mul_assoc, ← map_mul Polynomial.C, inv_mul_cancel₀ (hv_ne k), map_one, one_mul]

/-! ### Helper lemmas for the trace-free / spherical Gegenbauer ODE bridge -/

private def traceFreeTermCoeff (d k r : ℕ) : ℝ :=
  EuclideanGeometry.traceFreeCoeff d k r *
    ((EuclideanGeometry.partialMatchings (Finset.univ : Finset (Fin k)) r).card : ℝ)

private lemma traceFreeTermCoeff_step {d k s : ℕ} (hd : 2 ≤ d) (hs : 2 * (s + 1) ≤ k) :
    (k - 2 * s : ℕ) * (k - 2 * s - 1 : ℕ) * traceFreeTermCoeff d k s +
      2 * ((s : ℝ) + 1) * ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (s : ℝ)) *
        traceFreeTermCoeff d k (s + 1) = 0 := by
  have hpos : ∀ j ≤ s, (0 : ℝ) < (d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (j : ℝ) := fun j hj ↦ by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 2 * (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * j + 2 ≤ k)
    linarith
  have hprod : ∏ j ∈ Finset.range s, ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ (hpos j (Finset.mem_range.mp hj).le).ne'
  have hcoeff : EuclideanGeometry.traceFreeCoeff d k (s + 1) *
      ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (s : ℝ)) = -EuclideanGeometry.traceFreeCoeff d k s := by
    rw [EuclideanGeometry.traceFreeCoeff_def, EuclideanGeometry.traceFreeCoeff_def,
      Finset.prod_range_succ, pow_succ]; field_simp [hprod, (hpos s le_rfl).ne']
  let S : Finset (Fin k) := Finset.univ
  have hm0 := EuclideanGeometry.mul_card_partialMatchings s S (by simp [S]; omega)
  have hm1 := EuclideanGeometry.mul_card_partialMatchings (s + 1) S (by simp [S]; omega)
  simp only [S, Finset.card_univ, Fintype.card_fin] at hm0 hm1
  have hfac1 := Nat.mul_factorial_pred (by omega : k - 2 * s ≠ 0)
  have hfac2 := Nat.mul_factorial_pred (by omega : k - 2 * s - 1 ≠ 0)
  rw [show k - 2 * s - 1 - 1 = k - 2 * (s + 1) by omega] at hfac2
  have hcard : (2 * ((s : ℝ) + 1)) * ((EuclideanGeometry.partialMatchings S (s + 1)).card : ℝ) =
      ((k - 2 * s : ℕ) : ℝ) * ((k - 2 * s - 1 : ℕ) : ℝ) *
        ((EuclideanGeometry.partialMatchings S s).card : ℝ) := by
    exact_mod_cast Nat.eq_of_mul_eq_mul_left
      (by positivity : 0 < 2 ^ s * s.factorial * (k - 2 * (s + 1)).factorial) (by
        calc _ = 2 ^ (s + 1) * (s + 1).factorial * (k - 2 * (s + 1)).factorial *
              (EuclideanGeometry.partialMatchings S (s + 1)).card := by
                rw [pow_succ, Nat.factorial_succ]; ring
          _ = 2 ^ s * s.factorial * (k - 2 * s).factorial *
              (EuclideanGeometry.partialMatchings S s).card := by rw [hm1, hm0]
          _ = _ := by rw [← hfac1, ← hfac2]; ring)
  dsimp only [traceFreeTermCoeff]
  rw [show 2 * ((s : ℝ) + 1) * ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (s : ℝ)) *
      (EuclideanGeometry.traceFreeCoeff d k (s + 1) *
        ((EuclideanGeometry.partialMatchings S (s + 1)).card : ℝ)) =
      (EuclideanGeometry.traceFreeCoeff d k (s + 1) * ((d : ℝ) + 2 * (k : ℝ) - 4 - 2 * (s : ℝ))) *
        ((2 * ((s : ℝ) + 1)) * ((EuclideanGeometry.partialMatchings S (s + 1)).card : ℝ)) by ring,
    hcoeff, hcard]; ring

private lemma traceFreePoly_ode {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    (1 - Polynomial.X ^ 2) * (EuclideanGeometry.traceFreePoly d k).derivative.derivative -
      Polynomial.C ((d : ℝ) - 1) * Polynomial.X * (EuclideanGeometry.traceFreePoly d k).derivative +
      Polynomial.C ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 2)) *
        EuclideanGeometry.traceFreePoly d k = 0 := by
  let tc := traceFreeTermCoeff d k
  let cA (r : ℕ) : ℝ := tc r * (((k - 2 * r : ℕ) : ℝ) * (((k - 2 * r : ℕ) : ℝ) - 1))
  let cB (r : ℕ) : ℝ := tc r * (2 * (r : ℝ) * ((d : ℝ) + 2 * (k : ℝ) - 2 * (r : ℝ) - 2))
  have hmono : ∀ m : ℕ, ∀ a : ℝ,
      (1 - Polynomial.X ^ 2) * (Polynomial.C a * Polynomial.X ^ m).derivative.derivative -
        Polynomial.C ((d : ℝ) - 1) * Polynomial.X * (Polynomial.C a * Polynomial.X ^ m).derivative +
        Polynomial.C ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 2)) * (Polynomial.C a * Polynomial.X ^ m) =
        Polynomial.C (a * ((m : ℝ) * ((m : ℝ) - 1))) * Polynomial.X ^ (m - 2) +
          Polynomial.C (a * (-((m : ℝ) * ((m : ℝ) - 1)) - ((d : ℝ) - 1) * (m : ℝ) +
            (k : ℝ) * ((k : ℝ) + (d : ℝ) - 2))) * Polynomial.X ^ m := fun m a ↦ by
    have hd1 : Polynomial.X * (Polynomial.C a * Polynomial.X ^ m).derivative =
        Polynomial.C (a * (m : ℝ)) * Polynomial.X ^ m := by
      rcases m with _ | m'
      · simp
      · rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
          Nat.cast_add, Nat.cast_one, map_mul, pow_succ]; ring
    have hd2 : (Polynomial.C a * Polynomial.X ^ m).derivative.derivative =
        Polynomial.C (a * ((m : ℝ) * ((m : ℝ) - 1))) * Polynomial.X ^ (m - 2) := by
      rcases m with _ | _ | m'
      · simp
      · simp
      · rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul,
          Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
          show m' + 1 + 1 - 2 = m' by omega]
        push_cast; simp only [map_mul, map_add, map_sub, map_one]; ring
    have hx2d2 : Polynomial.X ^ 2 * (Polynomial.C a * Polynomial.X ^ m).derivative.derivative =
        Polynomial.C (a * ((m : ℝ) * ((m : ℝ) - 1))) * Polynomial.X ^ m := by
      rw [hd2]; rcases m with _ | _ | m'
      · simp
      · simp
      · rw [show m' + 1 + 1 - 2 = m' by omega, pow_succ, pow_succ]; ring
    rw [sub_mul (1 : Polynomial ℝ) (Polynomial.X ^ 2), one_mul,
      mul_assoc (Polynomial.C ((d : ℝ) - 1)), hd1, hx2d2, hd2]
    simp only [map_add, map_sub, map_mul, map_neg]; ring
  rw [show EuclideanGeometry.traceFreePoly d k = ∑ r ∈ Finset.range (k / 2 + 1),
      Polynomial.C (tc r) * Polynomial.X ^ (k - 2 * r) by
        rw [EuclideanGeometry.traceFreePoly_def]; rfl,
    Polynomial.derivative_sum, Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ r ∈ Finset.range (k / 2 + 1),
      (1 - Polynomial.X ^ 2) *
          (Polynomial.C (tc r) * Polynomial.X ^ (k - 2 * r)).derivative.derivative -
        Polynomial.C ((d : ℝ) - 1) * Polynomial.X *
          (Polynomial.C (tc r) * Polynomial.X ^ (k - 2 * r)).derivative +
        Polynomial.C ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 2)) *
          (Polynomial.C (tc r) * Polynomial.X ^ (k - 2 * r)) =
      Polynomial.C (cA r) * Polynomial.X ^ (k - 2 * r - 2) +
        Polynomial.C (cB r) * Polynomial.X ^ (k - 2 * r) := fun r hr ↦ by
    have hcast : ((k - 2 * r : ℕ) : ℝ) = (k : ℝ) - 2 * (r : ℝ) := by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hr; omega : 2 * r ≤ k)]; push_cast; ring
    rw [hmono]; dsimp only [cA, cB]; rw [show -(((k - 2 * r : ℕ) : ℝ) *
      (((k - 2 * r : ℕ) : ℝ) - 1)) - ((d : ℝ) - 1) * ((k - 2 * r : ℕ) : ℝ) +
      (k : ℝ) * ((k : ℝ) + (d : ℝ) - 2) = 2 * (r : ℝ) *
        ((d : ℝ) + 2 * (k : ℝ) - 2 * (r : ℝ) - 2) by rw [hcast]; ring]
  have hcA0 : cA (k / 2) = 0 := by
    dsimp only [cA]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k - 2 * (k / 2) ≤ 1) with h | h <;>
      simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_range_succ, hcA0, map_zero,
    zero_mul, add_zero, Finset.sum_range_succ', show cB 0 = 0 by simp [cB], map_zero, zero_mul,
    add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hs_le : 2 * (s + 1) ≤ k := by have := Finset.mem_range.mp hs; omega
  have hstep := traceFreeTermCoeff_step hd hs_le
  have hcast : (((k - 2 * s : ℕ) : ℝ) - 1) = ((k - 2 * s - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k - 2 * s)]; push_cast; ring
  rw [show k - 2 * s - 2 = k - 2 * (s + 1) by omega, ← add_mul, ← map_add,
    show cA s + cB (s + 1) = 0 by dsimp only [cA, cB, tc]; push_cast; rw [hcast]; linarith,
    map_zero, zero_mul]

private lemma eq_of_sphericalGegenbauer_ode {d k : ℕ} (hd : 2 ≤ d)
    {P Q : Polynomial ℝ} (hPdeg : P.natDegree ≤ k) (hQdeg : Q.natDegree = k)
    (hP1 : P.eval 1 = 1) (hQ1 : Q.eval 1 = 1)
    (hPode : (1 - Polynomial.X ^ 2) * P.derivative.derivative -
      Polynomial.C ((d : ℝ) - 1) * Polynomial.X * P.derivative +
      Polynomial.C ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 2)) * P = 0)
    (hQode : (1 - Polynomial.X ^ 2) * Q.derivative.derivative -
      Polynomial.C ((d : ℝ) - 1) * Polynomial.X * Q.derivative +
      Polynomial.C ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 2)) * Q = 0) : P = Q := by
  have hQk_ne : Q.coeff k ≠ 0 := by
    rw [← hQdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [h0] at hQ1; simp at hQ1
  let c : ℝ := P.coeff k / Q.coeff k
  let R : Polynomial ℝ := P - Polynomial.C c * Q
  have hR_zero : R = 0 := by
    by_contra hRne
    have hR_deg_lt : R.natDegree < k := lt_of_le_of_ne ((Polynomial.natDegree_sub_le _ _).trans
      (max_le hPdeg ((Polynomial.natDegree_C_mul_le _ _).trans hQdeg.le))) fun heq ↦ by
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hRne
      rw [Polynomial.leadingCoeff, heq] at hlc
      simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c, div_mul_cancel₀ _ hQk_ne,
        sub_self] at hlc; exact hlc rfl
    let m : ℕ := R.natDegree
    have hRode : (1 - Polynomial.X ^ 2) * R.derivative.derivative -
        Polynomial.C ((d : ℝ) - 1) * Polynomial.X * R.derivative +
        Polynomial.C ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 2)) * R = 0 := by
      simp only [R, Polynomial.derivative_sub, Polynomial.derivative_C_mul]
      linear_combination hPode - Polynomial.C c * hQode
    have hcoeff_m := congrArg (fun p : Polynomial ℝ ↦ p.coeff m) hRode
    have hd2_lt : R.derivative.derivative.coeff m = 0 := by
      rcases eq_or_ne m 0 with hm0 | hm0
      · rw [hm0, Polynomial.eq_C_of_natDegree_eq_zero hm0]; simp
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have := Polynomial.natDegree_derivative_le R
          have := Polynomial.natDegree_derivative_le R.derivative; omega)
    have hx2 : (Polynomial.X ^ 2 * R.derivative.derivative).coeff m =
        (m : ℝ) * ((m : ℝ) - 1) * R.coeff m := by
      rcases m with _ | _ | m'
      · simp
      · simp [Polynomial.coeff_X_pow_mul']
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
          show m' + 1 + 1 - 2 = m' by omega, Polynomial.coeff_derivative,
          Polynomial.coeff_derivative]; push_cast; ring
    have hx1 : (Polynomial.X * R.derivative).coeff m = (m : ℝ) * R.coeff m := by
      rcases m with _ | m'
      · simp
      · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
    rw [show (1 - Polynomial.X ^ 2) * R.derivative.derivative =
          R.derivative.derivative - Polynomial.X ^ 2 * R.derivative.derivative by ring,
      show Polynomial.C ((d : ℝ) - 1) * Polynomial.X * R.derivative =
          Polynomial.C ((d : ℝ) - 1) * (Polynomial.X * R.derivative) by ring] at hcoeff_m
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_zero, hd2_lt, hx2, hx1, zero_sub] at hcoeff_m
    have h1 : (0 : ℝ) < (k : ℝ) - (m : ℝ) := by
      have : (m : ℝ) < (k : ℝ) := (by exact_mod_cast hR_deg_lt); linarith
    have h2 : (0 : ℝ) < (k : ℝ) + (m : ℝ) + (d : ℝ) - 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ))]
    have hfac : (((k : ℝ) - (m : ℝ)) * ((k : ℝ) + (m : ℝ) + (d : ℝ) - 2)) * R.coeff m = 0 := by
      linear_combination hcoeff_m
    exact Polynomial.leadingCoeff_ne_zero.mpr hRne
      ((mul_eq_zero.mp hfac).resolve_left (mul_pos h1 h2).ne')
  have hP_eq : P = Polynomial.C c * Q := sub_eq_zero.mp hR_zero
  have hc1 : c = 1 := by
    simpa [hP1, hQ1] using (congrArg (fun p : Polynomial ℝ ↦ p.eval 1) hP_eq).symm
  rw [hP_eq, hc1, map_one, one_mul]

/-! ### Section 1: Schoenberg Positive Definiteness and Trace-Free / Gegenbauer Bridge -/

/-- Gram-type kernel matrix `(P.eval ⟪u i, u j⟫_ℝ)_{i,j}` for `u : ι → EuclideanSpace ℝ (Fin n)`. -/
@[expose]
def gegenbauerGramMatrix {n : ℕ} {ι : Type*} (P : Polynomial ℝ)
    (u : ι → EuclideanSpace ℝ (Fin n)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ P.eval ⟪u i, u j⟫_ℝ

/-- Definitional unfolding of `gegenbauerGramMatrix`. -/
theorem gegenbauerGramMatrix_def {n : ℕ} {ι : Type*} (P : Polynomial ℝ)
    (u : ι → EuclideanSpace ℝ (Fin n)) :
    gegenbauerGramMatrix P u = Matrix.of fun i j ↦ P.eval ⟪u i, u j⟫_ℝ := rfl

/-- Entry evaluation of `gegenbauerGramMatrix`. -/
@[simp, grind =]
theorem gegenbauerGramMatrix_apply {n : ℕ} {ι : Type*} (P : Polynomial ℝ)
    (u : ι → EuclideanSpace ℝ (Fin n)) (i j : ι) :
    gegenbauerGramMatrix P u i j = P.eval ⟪u i, u j⟫_ℝ := rfl

/-- **Trace-Free / Spherical Gegenbauer Equivalence**: for `2 ≤ n` and `k : ℕ`,
`normalizedTraceFreePoly n k = sphericalGegenbauerPoly ℝ n k`. -/
theorem normalizedTraceFreePoly_eq_sphericalGegenbauerPoly {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    EuclideanGeometry.normalizedTraceFreePoly n k = sphericalGegenbauerPoly ℝ n k := by
  have hdeg : (EuclideanGeometry.normalizedTraceFreePoly n k).natDegree ≤ k := by
    rw [EuclideanGeometry.normalizedTraceFreePoly_def, EuclideanGeometry.traceFreePoly_def]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sum_le _ _).trans
      (Finset.sup_le fun r _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le _).trans (by omega))))
  have hev1 : (EuclideanGeometry.normalizedTraceFreePoly n k).eval 1 = 1 := by
    rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.eval_mul, Polynomial.eval_C,
      inv_mul_cancel₀ (EuclideanGeometry.traceFreePoly_eval_one_pos hn k).ne']
  have hode : (1 - Polynomial.X ^ 2) *
      (EuclideanGeometry.normalizedTraceFreePoly n k).derivative.derivative -
      Polynomial.C ((n : ℝ) - 1) * Polynomial.X *
        (EuclideanGeometry.normalizedTraceFreePoly n k).derivative +
      Polynomial.C ((k : ℝ) * ((k : ℝ) + (n : ℝ) - 2)) *
        EuclideanGeometry.normalizedTraceFreePoly n k = 0 := by
    rw [EuclideanGeometry.normalizedTraceFreePoly_def, Polynomial.derivative_C_mul,
      Polynomial.derivative_C_mul]
    linear_combination
      Polynomial.C ((EuclideanGeometry.traceFreePoly n k).eval 1)⁻¹ * traceFreePoly_ode hn k
  exact eq_of_sphericalGegenbauer_ode hn hdeg (natDegree_sphericalGegenbauerPoly ℝ hn k)
    hev1 (eval_one_sphericalGegenbauerPoly ℝ hn k) hode (sphericalGegenbauerPoly_ode ℝ hn k)

/-- Bridge between `normalizedTraceFreePoly n k` and `gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k`
(`3 ≤ n`). -/
theorem normalizedTraceFreePoly_eq_C_mul_gegenbauerPoly {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    EuclideanGeometry.normalizedTraceFreePoly n k =
      Polynomial.C ((gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval 1)⁻¹ *
        gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k := by
  rw [normalizedTraceFreePoly_eq_sphericalGegenbauerPoly (by omega) k,
    sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn k]

/-- Schoenberg PSD for `sphericalGegenbauerPoly ℝ n k` on unit vectors (`2 ≤ n`). -/
theorem sphericalGegenbauerPoly_posSemidef {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, ‖x i‖ = 1) :
    (Matrix.of fun i j ↦ (sphericalGegenbauerPoly ℝ n k).eval ⟪x i, x j⟫_ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_submatrix_finset]; intro s
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [real_inner_comm], fun a ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply,
    Pi.star_apply, star_trivial, Finset.mul_sum]
  simpa [normalizedTraceFreePoly_eq_sphericalGegenbauerPoly hn k, mul_assoc, mul_comm,
    mul_left_comm] using EuclideanGeometry.sum_normalizedTraceFreePoly_nonneg hn k Finset.univ a
      (fun i : s ↦ x i) fun i _ ↦ hx i

/-- Schoenberg PSD for `gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k` on unit vectors (`2 ≤ n`). -/
theorem gegenbauerPoly_posSemidef {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, ‖x i‖ = 1) :
    (Matrix.of fun i j ↦
      (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval ⟪x i, x j⟫_ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_submatrix_finset]; intro s
  by_cases hn2 : n = 2
  · subst hn2; rw [show (((↑(2 : ℕ) : ℝ) - 2) / 2) = 0 by norm_num]
    rcases k with _ | m
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp, fun a ↦ ?_⟩
      simp only [gegenbauerPoly_zero, Polynomial.eval_one, dotProduct, Matrix.mulVec,
        Matrix.submatrix_apply, Matrix.of_apply, Pi.star_apply, star_trivial, one_mul]
      rw [show (∑ i : s, a i * ∑ j : s, a j) = (∑ i : s, a i) ^ 2 by rw [sq, Finset.sum_mul]]
      exact sq_nonneg _
    · simp only [gegenbauerPoly_zero_param_succ, Polynomial.eval_zero]; exact Matrix.PosSemidef.zero
  · have hn3 : 3 ≤ n := by omega
    have hlam : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    have hc_pos := eval_one_gegenbauerPoly_pos hlam k
    have hrel := sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn3 k
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [real_inner_comm], fun a ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply,
      Pi.star_apply, star_trivial, Finset.mul_sum]
    have hpsd := (sphericalGegenbauerPoly_posSemidef hn k (fun i : s ↦ x i)
      fun i ↦ hx i).dotProduct_mulVec_nonneg a
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum] at hpsd
    refine (mul_nonneg hc_pos.le hpsd).trans_eq ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hrel, Polynomial.eval_mul, Polynomial.eval_C]; field_simp [hc_pos.ne']

/-- `gegenbauerGramMatrix` of `sphericalGegenbauerPoly ℝ n k` is PSD on unit vectors. -/
theorem gegenbauerGramMatrix_spherical_posSemidef {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, ‖x i‖ = 1) :
    (gegenbauerGramMatrix (sphericalGegenbauerPoly ℝ n k) x).PosSemidef :=
  sphericalGegenbauerPoly_posSemidef hn k x hx

/-- `gegenbauerGramMatrix` of `gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k` is PSD on unit vectors. -/
theorem gegenbauerGramMatrix_classical_posSemidef {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, ‖x i‖ = 1) :
    (gegenbauerGramMatrix (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k) x).PosSemidef :=
  gegenbauerPoly_posSemidef hn k x hx

/-- **Schoenberg's Positive Definiteness Theorem**: for `2 ≤ n`, `k : ℕ`, and unit vectors
`x : ι → EuclideanSpace ℝ (Fin n)`, both spherical and classical Gegenbauer kernel matrices are
positive semidefinite and `normalizedTraceFreePoly n k = sphericalGegenbauerPoly ℝ n k`. -/
theorem gegenbauerPoly_positiveDefinite_schoenberg
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {ι : Type*}
    (x : ι → EuclideanSpace ℝ (Fin n)) (hx : ∀ i, ‖x i‖ = 1) :
    (Matrix.of fun i j ↦ (sphericalGegenbauerPoly ℝ n k).eval ⟪x i, x j⟫_ℝ).PosSemidef ∧
    (Matrix.of fun i j ↦
      (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k).eval ⟪x i, x j⟫_ℝ).PosSemidef ∧
    EuclideanGeometry.normalizedTraceFreePoly n k = sphericalGegenbauerPoly ℝ n k :=
  ⟨sphericalGegenbauerPoly_posSemidef hn k x hx,
   gegenbauerPoly_posSemidef hn k x hx,
   normalizedTraceFreePoly_eq_sphericalGegenbauerPoly hn k⟩

/-- Non-vacuity witness for Schoenberg positive semidefiniteness in `ℝ^3`. -/
theorem exists_unitSphere_gegenbauer_posSemidef_witness :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) ∧
      (Matrix.of fun i j ↦ (sphericalGegenbauerPoly ℝ 3 2).eval ⟪x i, x j⟫_ℝ).PosSemidef := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  have hx : ∀ i, ‖x i‖ = 1 := fun i ↦ by simp [x, PiLp.norm_single]
  exact ⟨x, hx, sphericalGegenbauerPoly_posSemidef (by omega) 2 x hx⟩

/-- Sharpness witness: the unit-sphere hypothesis `‖x i‖ = 1` cannot be dropped
(`x 0 = (1/2) • e_0` in `ℝ^3` yields `P_2^{(3)}(1/4) = -13/32 < 0`). -/
theorem exists_sphericalGegenbauer_not_posSemidef_off_sphere :
    ∃ x : Fin 1 → EuclideanSpace ℝ (Fin 3), x 0 ≠ 0 ∧
      ¬ (Matrix.of fun i j ↦ (sphericalGegenbauerPoly ℝ 3 2).eval ⟪x i, x j⟫_ℝ).PosSemidef := by
  let x : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hne : x 0 ≠ 0 := fun h0 ↦ by
    have := congrArg norm h0; simp [x, norm_smul, PiLp.norm_single] at this
  refine ⟨x, hne, fun hpsd ↦ ?_⟩
  have hinner : ⟪x 0, x 0⟫_ℝ = 1 / 4 := by
    simp [x, norm_smul, PiLp.norm_single]; norm_num
  have heval : (sphericalGegenbauerPoly ℝ 3 2).eval (1 / 4) = -(13 / 32) := by
    rw [sphericalGegenbauerPoly_add_two]; simp; norm_num
  have hquad : 0 ≤ (sphericalGegenbauerPoly ℝ 3 2).eval ⟪x 0, x 0⟫_ℝ := by
    simpa [dotProduct, Matrix.mulVec] using hpsd.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
  rw [hinner, heval] at hquad; norm_num at hquad

/-! ### Section 2: Delsarte–Goethals–Seidel LP Bound and Rankin Bounds -/

/-- Delsarte LP ratio `(∑ k, C (c k) * P_k^{(n)}).eval 1 / c 0`. -/
@[expose]
def sphericalCodeLPRatio {n d : ℕ} (c : Fin (d + 1) → ℝ) : ℝ :=
  (∑ k : Fin (d + 1), Polynomial.C (c k) * sphericalGegenbauerPoly ℝ n k.val).eval 1 / c 0

/-- Definitional unfolding of `sphericalCodeLPRatio`. -/
theorem sphericalCodeLPRatio_def {n d : ℕ} (c : Fin (d + 1) → ℝ) :
    sphericalCodeLPRatio (n := n) c =
      (∑ k : Fin (d + 1), Polynomial.C (c k) * sphericalGegenbauerPoly ℝ n k.val).eval 1 / c 0 :=
  rfl

/-- Simplified evaluation of `sphericalCodeLPRatio` for `2 ≤ n`: `(∑ k, c k) / c 0`. -/
@[simp, grind =]
theorem sphericalCodeLPRatio_eq_sum_div {n d : ℕ} (hn : 2 ≤ n) (c : Fin (d + 1) → ℝ) :
    sphericalCodeLPRatio (n := n) c = (∑ k : Fin (d + 1), c k) / c 0 := by
  rw [sphericalCodeLPRatio_def, Polynomial.eval_finsetSum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_one_sphericalGegenbauerPoly ℝ hn, mul_one]

/-- **Delsarte–Goethals–Seidel Linear Programming Bound**: for `2 ≤ n`, `s < 1`, and
`F = ∑ k, C (c k) * P_k^{(n)}` with `0 < c 0`, `0 ≤ c k`, and `F(t) ≤ 0` on `[-1, s]`, every
`IsSphericalCode n s C` satisfies `(C.ncard : ℝ) ≤ F.eval 1 / c 0` and
`(sphericalCodeMaxCard n s : ℝ) ≤ F.eval 1 / c 0`. -/
theorem delsarteGoethalsSeidel_sphericalCode_lpBound
    {n d : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s < 1) (c : Fin (d + 1) → ℝ)
    (hc0 : 0 < c 0) (hc : ∀ k, 0 ≤ c k)
    (hF : ∀ t ∈ Set.Icc (-1 : ℝ) s,
      (∑ k : Fin (d + 1), Polynomial.C (c k) * sphericalGegenbauerPoly ℝ n k.val).eval t ≤ 0) :
    (∀ C : Set (EuclideanSpace ℝ (Fin n)), EuclideanGeometry.IsSphericalCode n s C →
      (C.ncard : ℝ) ≤
        (∑ k : Fin (d + 1),
          Polynomial.C (c k) * sphericalGegenbauerPoly ℝ n k.val).eval 1 / c 0) ∧
    (EuclideanGeometry.sphericalCodeMaxCard n s : ℝ) ≤
      (∑ k : Fin (d + 1),
        Polynomial.C (c k) * sphericalGegenbauerPoly ℝ n k.val).eval 1 / c 0 := by
  let F := ∑ k : Fin (d + 1), Polynomial.C (c k) * sphericalGegenbauerPoly ℝ n k.val
  have hcode : ∀ C : Set (EuclideanSpace ℝ (Fin n)), EuclideanGeometry.IsSphericalCode n s C →
      (C.ncard : ℝ) ≤ F.eval 1 / c 0 := by
    intro C hC; have hfin := hC.finite hs; rw [EuclideanGeometry.isSphericalCode_iff] at hC
    let S := hfin.toFinset
    have hcard : (C.ncard : ℝ) = (S.card : ℝ) := by exact_mod_cast Set.ncard_eq_toFinset_card C hfin
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [hcard, h0, Nat.cast_zero]; refine div_nonneg ?_ hc0.le
      rw [Polynomial.eval_finsetSum]; exact Finset.sum_nonneg fun k _ ↦ by
        simp [eval_one_sphericalGegenbauerPoly ℝ hn, hc k]
    · have hswap : ∑ x ∈ S, ∑ y ∈ S, F.eval ⟪x, y⟫_ℝ = ∑ k : Fin (d + 1), c k *
          ∑ x ∈ S, ∑ y ∈ S, (EuclideanGeometry.normalizedTraceFreePoly n k.val).eval ⟪x, y⟫_ℝ := by
        simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          normalizedTraceFreePoly_eq_sphericalGegenbauerPoly hn]
        exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.mul_sum]))
      have hS_lb : (S.card : ℝ) ^ 2 * c 0 ≤ ∑ x ∈ S, ∑ y ∈ S, F.eval ⟪x, y⟫_ℝ := by
        rw [hswap, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (d + 1)))]
        have hn0 : EuclideanGeometry.normalizedTraceFreePoly n 0 = 1 := by
          simp [normalizedTraceFreePoly_eq_sphericalGegenbauerPoly hn 0]
        rw [show c 0 * ∑ x ∈ S, ∑ y ∈ S,
            (EuclideanGeometry.normalizedTraceFreePoly n (0 : Fin (d + 1)).val).eval ⟪x, y⟫_ℝ =
            (S.card : ℝ) ^ 2 * c 0 by
          simp only [Fin.val_zero, hn0, Polynomial.eval_one, Finset.sum_const, nsmul_eq_mul]; ring]
        refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) ?_)
        simpa using EuclideanGeometry.sum_normalizedTraceFreePoly_nonneg hn k.val S (fun _ ↦ 1) id
          fun x hx ↦ hC.1 x (hfin.mem_toFinset.mp hx)
      have hx_ub : ∀ x ∈ S, ∑ y ∈ S, F.eval ⟪x, y⟫_ℝ ≤ F.eval 1 := fun x hx ↦ by
        rw [← Finset.add_sum_erase S _ hx, real_inner_self_eq_norm_sq,
          hC.1 x (hfin.mem_toFinset.mp hx), one_pow]
        refine add_le_of_nonpos_right (Finset.sum_nonpos fun y hy ↦ ?_)
        have hy_m := Finset.mem_erase.mp hy; have habs := abs_real_inner_le_norm x y
        rw [hC.1 x (hfin.mem_toFinset.mp hx), hC.1 y (hfin.mem_toFinset.mp hy_m.2),
          mul_one] at habs
        exact hF ⟪x, y⟫_ℝ ⟨(abs_le.mp habs).1,
          hC.2 (hfin.mem_toFinset.mp hx) (hfin.mem_toFinset.mp hy_m.2) hy_m.1.symm⟩
      have hS_ub : ∑ x ∈ S, ∑ y ∈ S, F.eval ⟪x, y⟫_ℝ ≤ (S.card : ℝ) * F.eval 1 :=
        (Finset.sum_le_sum hx_ub).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
      rw [hcard]; exact (le_div_iff₀ hc0).mpr
        (le_of_mul_le_mul_left (by linarith [hS_lb, hS_ub]) (Nat.cast_pos.mpr hpos))
  obtain ⟨C, _, hcard, hC⟩ :=
    EuclideanGeometry.exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard n hs
  exact ⟨hcode, hcard ▸ hcode C hC⟩

/-- Classical Gegenbauer formulation of the Delsarte–Goethals–Seidel LP bound (`3 ≤ n`). -/
theorem delsarteGoethalsSeidel_sphericalCode_lpBound_gegenbauer
    {n d : ℕ} (hn : 3 ≤ n) {s : ℝ} (hs : s < 1) (c : Fin (d + 1) → ℝ)
    (hc0 : 0 < c 0) (hc : ∀ k, 0 ≤ c k)
    (hF : ∀ t ∈ Set.Icc (-1 : ℝ) s,
      (∑ k : Fin (d + 1),
        Polynomial.C (c k) * gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k.val).eval t ≤ 0) :
    (∀ C : Set (EuclideanSpace ℝ (Fin n)), EuclideanGeometry.IsSphericalCode n s C →
      (C.ncard : ℝ) ≤
        (∑ k : Fin (d + 1),
          Polynomial.C (c k) * gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k.val).eval 1 / c 0) ∧
    (EuclideanGeometry.sphericalCodeMaxCard n s : ℝ) ≤
      (∑ k : Fin (d + 1),
        Polynomial.C (c k) * gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k.val).eval 1 / c 0 := by
  have hlam : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := (by exact_mod_cast hn); linarith
  let a : Fin (d + 1) → ℝ := fun k ↦ c k * (gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k.val).eval 1
  have ha_sum :
      ∑ k : Fin (d + 1), Polynomial.C (a k) * sphericalGegenbauerPoly ℝ n k.val =
        ∑ k : Fin (d + 1),
          Polynomial.C (c k) * gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k.val := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ hn k.val]; dsimp only [a]
    rw [map_mul Polynomial.C, mul_assoc,
      ← mul_assoc (Polynomial.C ((gegenbauerPoly ℝ (((n : ℝ) - 2) / 2) k.val).eval 1)),
      ← map_mul Polynomial.C, mul_inv_cancel₀ (eval_one_gegenbauerPoly_pos hlam k.val).ne',
      map_one, one_mul]
  have hlp := delsarteGoethalsSeidel_sphericalCode_lpBound (by omega : 2 ≤ n) hs a
    (by simpa [a] using hc0)
    (fun k ↦ mul_nonneg (hc k) (eval_one_gegenbauerPoly_pos hlam k.val).le)
    (fun t ht ↦ by rw [ha_sum]; exact hF t ht)
  rw [ha_sum, show a 0 = c 0 by simp [a]] at hlp; exact hlp

/-- Trace-free formulation of the Delsarte–Goethals–Seidel LP bound for `2 ≤ n`. -/
theorem delsarteGoethalsSeidel_sphericalCode_lpBound_traceFree
    {n d : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : s < 1) (c : Fin (d + 1) → ℝ)
    (hc0 : 0 < c 0) (hc : ∀ k, 0 ≤ c k)
    (hF : ∀ t ∈ Set.Icc (-1 : ℝ) s,
      (∑ k : Fin (d + 1),
        Polynomial.C (c k) * EuclideanGeometry.normalizedTraceFreePoly n k.val).eval t ≤ 0) :
    (∀ C : Set (EuclideanSpace ℝ (Fin n)), EuclideanGeometry.IsSphericalCode n s C →
      (C.ncard : ℝ) ≤
        (∑ k : Fin (d + 1), Polynomial.C (c k) *
          EuclideanGeometry.normalizedTraceFreePoly n k.val).eval 1 / c 0) ∧
    (EuclideanGeometry.sphericalCodeMaxCard n s : ℝ) ≤
      (∑ k : Fin (d + 1),
        Polynomial.C (c k) * EuclideanGeometry.normalizedTraceFreePoly n k.val).eval 1 / c 0 := by
  have hsum :
      ∑ k : Fin (d + 1), Polynomial.C (c k) * EuclideanGeometry.normalizedTraceFreePoly n k.val =
        ∑ k : Fin (d + 1), Polynomial.C (c k) * sphericalGegenbauerPoly ℝ n k.val :=
    Finset.sum_congr rfl fun k _ ↦ by rw [normalizedTraceFreePoly_eq_sphericalGegenbauerPoly hn]
  have hlp := delsarteGoethalsSeidel_sphericalCode_lpBound hn hs c hc0 hc
    (fun t ht ↦ by rw [← hsum]; exact hF t ht)
  rw [← hsum] at hlp; exact hlp

private lemma sphericalCode_range_of_inner {n : ℕ} {ι : Type*} [Fintype ι] {s : ℝ} (hs : s < 1)
    (f : ι → EuclideanSpace ℝ (Fin n)) (hn : ∀ i, ‖f i‖ = 1)
    (hi : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ ≤ s) :
    EuclideanGeometry.IsSphericalCode n s (Set.range f) ∧
      (Set.range f).ncard = Fintype.card ι := by
  have hinj : Function.Injective f := fun i j heq ↦ by
    by_contra hij
    have := hi i j hij; rw [← heq, real_inner_self_eq_norm_sq, hn i, one_pow] at this; linarith
  exact ⟨EuclideanGeometry.isSphericalCode_iff.mpr ⟨by rintro _ ⟨i, rfl⟩; exact hn i,
    by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h; exact hi i j fun h' ↦ h (congrArg f h')⟩,
    by rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]⟩

private lemma sphericalCode_enum {n : ℕ} {s : ℝ} (hs : s < 1)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : EuclideanGeometry.IsSphericalCode n s C) :
    ∃ u : Fin C.ncard → EuclideanSpace ℝ (Fin n),
      (∀ i, ‖u i‖ = 1) ∧ (∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ ≤ s) := by
  have hfin := hC.finite hs; rw [EuclideanGeometry.isSphericalCode_iff] at hC
  let e := hfin.toFinset.equivFinOfCardEq (Set.ncard_eq_toFinset_card C hfin).symm
  refine ⟨fun i ↦ (e.symm i : EuclideanSpace ℝ (Fin n)),
    fun i ↦ hC.1 _ (hfin.mem_toFinset.mp (e.symm i).2), fun i j hij ↦
      hC.2 (hfin.mem_toFinset.mp (e.symm i).2) (hfin.mem_toFinset.mp (e.symm j).2)
        fun h ↦ hij (e.symm.injective (Subtype.ext h))⟩

private lemma linearIndependent_of_pairwise_neg_with_neg_pivot
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v : Fin k → E) (w : E)
    (hvv : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ < 0) (hvw : ∀ i, ⟪v i, w⟫_ℝ < 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let P := Finset.univ.filter fun i : Fin k ↦ 0 ≤ c i
  let N := Finset.univ.filter fun i : Fin k ↦ c i < 0
  let p : E := ∑ i ∈ P, c i • v i; let q : E := ∑ j ∈ N, (-c j) • v j
  have hpq : p = q := sub_eq_zero.mp (by
    rw [← hc, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i ↦ 0 ≤ c i)
      (f := fun i ↦ c i • v i), show Finset.univ.filter (fun i ↦ ¬ 0 ≤ c i) = N by
        ext i; simp [N, not_le], sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_smul, neg_neg])
  have hp0 : p = 0 := norm_eq_zero.mp (by
    have hle : ‖p‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq, show ⟪p, p⟫_ℝ = ⟪p, q⟫_ℝ by nth_rw 2 [hpq]]
      simp only [p, q, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos
        (by linarith [(Finset.mem_filter.mp hj).2]) (Finset.sum_nonpos fun i hi ↦
          mul_nonpos_of_nonneg_of_nonpos (Finset.mem_filter.mp hi).2 (hvv i j fun h ↦ by
            subst h; linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]).le)
    nlinarith [norm_nonneg p])
  have hPw : ∀ i ∈ P, c i * ⟪v i, w⟫_ℝ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos
      (Finset.mem_filter.mp hi).2 (hvw i).le).mp (by
      simpa [p, sum_inner, inner_smul_left] using congrArg (⟪·, w⟫_ℝ) hp0)
  have hNw : ∀ j ∈ N, (-c j) * ⟪v j, w⟫_ℝ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos
      (by linarith [(Finset.mem_filter.mp hj).2]) (hvw j).le).mp (by
      simpa [q, sum_inner, inner_smul_left] using congrArg (⟪·, w⟫_ℝ) (hpq.symm.trans hp0))
  intro i; by_cases hi : 0 ≤ c i
  · exact (mul_eq_zero.mp (hPw i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))).resolve_right
      (hvw i).ne
  · linarith [(mul_eq_zero.mp (hNw i (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, lt_of_not_ge hi⟩))).resolve_right (hvw i).ne]

private lemma rankin_nonpos_card_le :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E ≤ d → ∀ {m : ℕ} (u : Fin m → E), (∀ i, ‖u i‖ = 1) →
        (∀ i j, i ≠ j → ⟪u i, u j⟫_ℝ ≤ 0) → m ≤ 2 * d
  | 0, E, _, _, _, hd, m, u, hu, _ => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : Subsingleton E := Module.finrank_zero_iff.mp (Nat.le_zero.mp hd)
      have h0 := hu ⟨0, hm⟩; rw [Subsingleton.elim (u ⟨0, hm⟩) 0, norm_zero] at h0; norm_num at h0
  | d + 1, E, _, _, _, hd, m, u, hu, hpair => by
    classical
    rcases m with _ | m'
    · simp
    · let e0 : E := u 0
      have hfin_span : Module.finrank ℝ (ℝ ∙ e0) = 1 := finrank_span_singleton fun h0 ↦ by
        have h1 := hu 0; dsimp only [e0] at h0; rw [h0, norm_zero] at h1; norm_num at h1
      have hV_dim : Module.finrank ℝ ↥(ℝ ∙ e0)ᗮ ≤ d := by
        have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e0); omega
      let w : Fin m' → E := fun j ↦ u j.succ - ⟪u j.succ, e0⟫_ℝ • e0
      have he0_sq : ⟪e0, e0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu 0, one_pow]
      have hw_mem (j : Fin m') : w j ∈ (ℝ ∙ e0)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real, he0_sq, mul_one,
          sub_self]
      have hinj : Function.Injective u := fun i j heq ↦ by
        by_contra hij; have := hpair i j hij
        rw [← heq, real_inner_self_eq_norm_sq, hu i, one_pow] at this; linarith
      have hw_neg (j : Fin m') (hj : w j = 0) : u j.succ = -e0 := by
        have hsub : u j.succ = ⟪u j.succ, e0⟫_ℝ • e0 := sub_eq_zero.mp hj
        have hn1 : |⟪u j.succ, e0⟫_ℝ| = 1 := by
          have := congrArg norm hsub
          rw [hu j.succ, norm_smul, hu 0, Real.norm_eq_abs, mul_one] at this; exact this.symm
        have := hpair j.succ 0 (Fin.succ_ne_zero j)
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn1 with h | h <;>
          [linarith; rw [hsub, h, neg_one_smul]]
      have hzero_le : (Finset.univ.filter fun j : Fin m' ↦ w j = 0).card ≤ 1 :=
        Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ Fin.succ_injective _ (hinj
          ((hw_neg j₁ (Finset.mem_filter.mp hj₁).2).trans
            (hw_neg j₂ (Finset.mem_filter.mp hj₂).2).symm))
      let I := Finset.univ.filter fun j : Fin m' ↦ w j ≠ 0
      have hcard_split : I.card + (Finset.univ.filter fun j : Fin m' ↦ w j = 0).card = m' := by
        simpa [I] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun j : Fin m' ↦ w j ≠ 0)
      let eI := I.equivFin
      let v : Fin I.card → (ℝ ∙ e0)ᗮ :=
        fun t ↦ (‖w (eI.symm t).1‖)⁻¹ • ⟨w (eI.symm t).1, hw_mem _⟩
      have hv_norm (t : Fin I.card) : ‖v t‖ = 1 := by
        have hwpos := norm_pos_iff.mpr (Finset.mem_filter.mp (eI.symm t).2).2
        simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwpos.le)]
        exact inv_mul_cancel₀ hwpos.ne'
      have hv_pair (t₁ t₂ : Fin I.card) (ht : t₁ ≠ t₂) : ⟪v t₁, v t₂⟫_ℝ ≤ 0 := by
        let j₁ := (eI.symm t₁).1; let j₂ := (eI.symm t₂).1
        have hw_pair : ⟪w j₁, w j₂⟫_ℝ ≤ 0 := by
          have hu_le := hpair _ _
            ((Fin.succ_injective _).ne fun h ↦ ht (eI.symm.injective (Subtype.ext h)))
          have hcomp : ⟪w j₁, w j₂⟫_ℝ =
              ⟪u j₁.succ, u j₂.succ⟫_ℝ - ⟪u j₁.succ, e0⟫_ℝ * ⟪u j₂.succ, e0⟫_ℝ := by
            simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, he0_sq, real_inner_comm e0]; ring
          nlinarith [mul_nonneg_of_nonpos_of_nonpos (hpair j₁.succ 0 (Fin.succ_ne_zero _))
            (hpair j₂.succ 0 (Fin.succ_ne_zero _))]
        simp only [v, inner_smul_left, inner_smul_right, RCLike.conj_to_real, Submodule.coe_inner,
          ← mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hw_pair
      have hI_le := rankin_nonpos_card_le d hV_dim v hv_norm hv_pair; omega

/-- **Rankin's Simplex Bound**: if `s < 0` and `IsSphericalCode n s C`, then
`C.ncard ≤ n + 1` and `(C.ncard : ℝ) ≤ 1 - 1 / s`. -/
theorem rankin_simplex_bound {n : ℕ} {s : ℝ} (hs : s < 0)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : EuclideanGeometry.IsSphericalCode n s C) :
    C.ncard ≤ n + 1 ∧ (C.ncard : ℝ) ≤ 1 - 1 / s := by
  obtain ⟨u, hu_norm, hu_inner⟩ := sphericalCode_enum (by linarith : s < 1) hC
  refine ⟨?_, ?_⟩
  · cases hm : C.ncard with
    | zero => omega
    | succ k =>
      let u' : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ u (Fin.cast hm.symm i)
      have hli := linearIndependent_of_pairwise_neg_with_neg_pivot
        (fun i : Fin k ↦ u' i.castSucc) (u' (Fin.last k))
        (fun i j hij ↦ (hu_inner _ _ fun h ↦ hij (Fin.ext (by
          have := congrArg Fin.val h; simpa [u'] using this))).trans_lt hs)
        (fun i ↦ (hu_inner _ _ fun h ↦ by
          have hv := congrArg Fin.val h
          simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last] at hv
          exact i.isLt.ne hv).trans_lt hs)
      have hk_le := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hk_le; omega
  · rcases Nat.eq_zero_or_pos C.ncard with h0 | hm_pos
    · rw [h0, Nat.cast_zero]
      have : 0 < -(1 / s) := neg_pos.mpr (div_neg_of_pos_of_neg one_pos hs); linarith
    · have hi (i : Fin C.ncard) :
          ⟪u i, ∑ j : Fin C.ncard, u j⟫_ℝ ≤ 1 + ((C.ncard : ℝ) - 1) * s := by
        rw [inner_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          real_inner_self_eq_norm_sq, hu_norm i, one_pow]
        refine add_le_add le_rfl ((Finset.sum_le_sum fun j hj ↦
          hu_inner i j (Finset.mem_erase.mp hj).1.symm).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm_pos, Nat.cast_one]
      have hsum_le : ‖∑ i : Fin C.ncard, u i‖ ^ 2 ≤
          (C.ncard : ℝ) + (C.ncard : ℝ) * ((C.ncard : ℝ) - 1) * s := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        exact (Finset.sum_le_sum fun i _ ↦ hi i).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      have hm_r : (0 : ℝ) < (C.ncard : ℝ) := Nat.cast_pos.mpr hm_pos
      have hlin : 0 ≤ 1 + ((C.ncard : ℝ) - 1) * s := by
        nlinarith [sq_nonneg ‖∑ i : Fin C.ncard, u i‖]
      linarith [(le_div_iff₀ (by linarith : 0 < -s)).mpr
        (by linarith : ((C.ncard : ℝ) - 1) * (-s) ≤ 1), show (1 : ℝ) / (-s) = -1 / s by ring]

/-- Rankin's simplex bound stated for `EuclideanGeometry.sphericalCodeMaxCard n s` (`s < 0`). -/
theorem sphericalCodeMaxCard_rankin_simplex_le {n : ℕ} {s : ℝ} (hs : s < 0) :
    EuclideanGeometry.sphericalCodeMaxCard n s ≤ n + 1 ∧
      (EuclideanGeometry.sphericalCodeMaxCard n s : ℝ) ≤ 1 - 1 / s := by
  obtain ⟨C, _, hcard, hC⟩ :=
    EuclideanGeometry.exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard n (by linarith : s < 1)
  rw [← hcard]; exact rankin_simplex_bound hs hC

private def simplexOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)

private def regularSimplexVec (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  Fin.lastCases (-(Real.sqrt (n : ℝ))⁻¹ • simplexOnes n)
    (fun j ↦ Real.sqrt (((n : ℝ) + 1) / (n : ℝ)) • EuclideanSpace.single j 1 -
      ((Real.sqrt ((n : ℝ) + 1) - 1) / ((n : ℝ) * Real.sqrt (n : ℝ))) • simplexOnes n) i

private lemma regularSimplexVec_inner {n : ℕ} (hn : 1 ≤ n) (i₁ i₂ : Fin (n + 1)) :
    ⟪regularSimplexVec n i₁, regularSimplexVec n i₂⟫_ℝ =
      if i₁ = i₂ then 1 else -(1 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hr_pos := Real.sqrt_pos.mpr hn_pos
  have hr_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hs_sq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have ha_eq := Real.sqrt_div (by linarith : 0 ≤ (n : ℝ) + 1) (n : ℝ)
  have h11 : ⟪simplexOnes n, simplexOnes n⟫_ℝ = (n : ℝ) := by
    rw [PiLp.inner_apply]; simp [simplexOnes, Finset.sum_const, nsmul_eq_mul]
  have he1 (j : Fin n) : ⟪EuclideanSpace.single j (1 : ℝ), simplexOnes n⟫_ℝ = 1 := by
    simp [simplexOnes, EuclideanSpace.inner_single_left]
  have h1e (j : Fin n) : ⟪simplexOnes n, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 1 := by
    rw [real_inner_comm, he1 j]
  have hee (j₁ j₂ : Fin n) : ⟪EuclideanSpace.single j₁ (1 : ℝ),
      EuclideanSpace.single j₂ (1 : ℝ)⟫_ℝ = if j₁ = j₂ then 1 else 0 := by
    by_cases h : j₁ = j₂ <;> [subst h; simp [EuclideanSpace.inner_single_left, h]]
    simp [PiLp.norm_single]
  have hr4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hr_sq, sq]
  have hlc (j : Fin n) : ⟪regularSimplexVec n (Fin.last n), regularSimplexVec n j.castSucc⟫_ℝ =
      -(1 : ℝ) / (n : ℝ) := by
    simp only [regularSimplexVec, Fin.lastCases_last, Fin.lastCases_castSucc, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, h1e, h11, ha_eq]
    field_simp [hr_pos.ne', hn_pos.ne']; nlinarith [hr_sq]
  induction i₁ using Fin.lastCases with
  | last => induction i₂ using Fin.lastCases with
    | last =>
      simp only [regularSimplexVec, Fin.lastCases_last, ↓reduceIte, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, h11]
      field_simp [hr_pos.ne', hn_pos.ne']; nlinarith [hr_sq]
    | cast j₂ => simp only [(Fin.castSucc_ne_last j₂).symm, ↓reduceIte]; exact hlc j₂
  | cast j₁ => induction i₂ using Fin.lastCases with
    | last => simp only [Fin.castSucc_ne_last j₁, ↓reduceIte]; rw [real_inner_comm]; exact hlc j₁
    | cast j₂ =>
      simp only [regularSimplexVec, Fin.lastCases_castSucc, Fin.castSucc_inj, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hee, he1, h1e,
        h11, ha_eq]
      by_cases hj : j₁ = j₂ <;> [simp only [hj, ↓reduceIte]; simp only [hj, ↓reduceIte]] <;>
        (field_simp [hr_pos.ne', hn_pos.ne']; nlinarith [hr_sq, hs_sq, hr4])

/-- **Regular $n$-Simplex Sharpness Witness**: for `1 ≤ n`, vertices of a regular $n$-simplex on
$S^{n-1} \subset \mathbb{R}^n$ give `IsSphericalCode n (-1 / n) C` with `C.ncard = n + 1`. -/
theorem exists_regularSimplex_sphericalCode {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)),
      EuclideanGeometry.IsSphericalCode n (-(1 : ℝ) / (n : ℝ)) C ∧ C.ncard = n + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨hC, hcard⟩ := sphericalCode_range_of_inner (s := -(1 : ℝ) / (n : ℝ)) (by
    have := div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hn_pos; linarith)
    (regularSimplexVec n)
    (fun i ↦ by
      have hsq : ‖regularSimplexVec n i‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, regularSimplexVec_inner hn i i,
          ite_eq_left_iff.mpr (by simp)]
      nlinarith [norm_nonneg (regularSimplexVec n i)])
    (fun i j hij ↦ by
      rw [regularSimplexVec_inner hn i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij])
  exact ⟨Set.range (regularSimplexVec n), hC, by simpa using hcard⟩

/-- Exact spherical code maximum cardinality at `-1 / (n : ℝ)` (`1 ≤ n`). -/
theorem sphericalCodeMaxCard_regularSimplex_exact {n : ℕ} (hn : 1 ≤ n) :
    EuclideanGeometry.sphericalCodeMaxCard n (-(1 : ℝ) / (n : ℝ)) = n + 1 := by
  have hs_neg : -(1 : ℝ) / (n : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hn)
  obtain ⟨C, hC, hcard⟩ := exists_regularSimplex_sphericalCode hn
  exact le_antisymm (sphericalCodeMaxCard_rankin_simplex_le hs_neg).1
    (hcard ▸ hC.ncard_le_sphericalCodeMaxCard (by linarith))

/-- **Rankin's Orthoplex Bound**: for `n : ℕ`, `IsSphericalCode n 0 C` implies `C.ncard ≤ 2 * n`. -/
theorem rankin_orthoplex_bound {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : EuclideanGeometry.IsSphericalCode n 0 C) : C.ncard ≤ 2 * n := by
  obtain ⟨u, hu_norm, hu_inner⟩ := sphericalCode_enum (by norm_num : (0 : ℝ) < 1) hC
  exact rankin_nonpos_card_le n (by simp) u hu_norm hu_inner

/-- **Cross-Polytope Sharpness Witness**: spherical code of size `2 * n` at `0` (`{±e_i}`). -/
theorem exists_orthoplex_sphericalCode (n : ℕ) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)),
      EuclideanGeometry.IsSphericalCode n 0 C ∧ C.ncard = 2 * n := by
  let f : Fin n × Bool → EuclideanSpace ℝ (Fin n) := fun p ↦
    if p.2 then EuclideanSpace.single p.1 1 else -EuclideanSpace.single p.1 1
  obtain ⟨hC, hcard⟩ := sphericalCode_range_of_inner (s := 0) (by norm_num) f
    (fun ⟨i, b⟩ ↦ by cases b <;> simp [f, PiLp.norm_single])
    (fun ⟨i, b₁⟩ ⟨j, b₂⟩ hpq ↦ by
      by_cases hij : i = j
      · subst hij; cases b₁ <;> cases b₂ <;> simp_all [f, PiLp.norm_single]
      · cases b₁ <;> cases b₂ <;> simp [f, EuclideanSpace.inner_single_left, hij])
  exact ⟨Set.range f, hC, by simpa [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    mul_comm] using hcard⟩

/-- Exact orthoplex spherical code maximum cardinality: `sphericalCodeMaxCard n 0 = 2 * n`. -/
theorem sphericalCodeMaxCard_orthoplex_exact (n : ℕ) :
    EuclideanGeometry.sphericalCodeMaxCard n 0 = 2 * n := by
  obtain ⟨C, hC, hcard⟩ := exists_orthoplex_sphericalCode n
  obtain ⟨M, _, hMcard, hM⟩ :=
    EuclideanGeometry.exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard n (c := 0) (by norm_num)
  exact le_antisymm (hMcard ▸ rankin_orthoplex_bound hM)
    (hcard ▸ hC.ncard_le_sphericalCodeMaxCard (by norm_num))

/-! ### Section 3: Odlyzko–Sloane / Levenshtein Polynomials and $\tau(8) = 240$, $\tau(24) =
  196560$ -/

/-- Odlyzko–Sloane / Levenshtein degree-6 Delsarte LP polynomial for dimension `8`. -/
@[expose]
def odlyzkoSloaneEightPoly : Polynomial ℝ :=
  (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (1 / 2)) ^ 2 *
    Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 / 2))

/-- Definitional unfolding of `odlyzkoSloaneEightPoly`. -/
theorem odlyzkoSloaneEightPoly_def :
    odlyzkoSloaneEightPoly = (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (1 / 2)) ^ 2 *
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (1 / 2)) := rfl

/-- Pointwise evaluation of `odlyzkoSloaneEightPoly`. -/
@[simp, grind =]
theorem odlyzkoSloaneEightPoly_eval (t : ℝ) :
    odlyzkoSloaneEightPoly.eval t = (t + 1) * (t + 1 / 2) ^ 2 * t ^ 2 * (t - 1 / 2) := by
  simp [odlyzkoSloaneEightPoly_def]

/-- Odlyzko–Sloane / Levenshtein degree-10 Delsarte LP polynomial for dimension `24`. -/
@[expose]
def odlyzkoSloaneLeechPoly : Polynomial ℝ :=
  (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (1 / 2)) ^ 2 *
    (Polynomial.X + Polynomial.C (1 / 4)) ^ 2 * Polynomial.X ^ 2 *
    (Polynomial.X - Polynomial.C (1 / 4)) ^ 2 * (Polynomial.X - Polynomial.C (1 / 2))

/-- Definitional unfolding of `odlyzkoSloaneLeechPoly`. -/
theorem odlyzkoSloaneLeechPoly_def :
    odlyzkoSloaneLeechPoly = (Polynomial.X + 1) * (Polynomial.X + Polynomial.C (1 / 2)) ^ 2 *
      (Polynomial.X + Polynomial.C (1 / 4)) ^ 2 * Polynomial.X ^ 2 *
      (Polynomial.X - Polynomial.C (1 / 4)) ^ 2 * (Polynomial.X - Polynomial.C (1 / 2)) := rfl

/-- Pointwise evaluation of `odlyzkoSloaneLeechPoly`. -/
@[simp, grind =]
theorem odlyzkoSloaneLeechPoly_eval (t : ℝ) :
    odlyzkoSloaneLeechPoly.eval t =
      (t + 1) * (t + 1 / 2) ^ 2 * (t + 1 / 4) ^ 2 * t ^ 2 * (t - 1 / 4) ^ 2 * (t - 1 / 2) := by
  simp [odlyzkoSloaneLeechPoly_def]

private lemma eval_sg_step (D k : ℕ) (t p1 p0 : ℝ)
    (h1 : (sphericalGegenbauerPoly ℝ D (k + 1)).eval t = p1)
    (h0 : (sphericalGegenbauerPoly ℝ D k).eval t = p0) :
    (sphericalGegenbauerPoly ℝ D (k + 2)).eval t =
      ((2 * (k : ℝ) + (D : ℝ)) / ((k : ℝ) + (D : ℝ) - 1)) * t * p1 -
        (((k : ℝ) + 1) / ((k : ℝ) + (D : ℝ) - 1)) * p0 := by
  rw [sphericalGegenbauerPoly_add_two]; simp [h1, h0]

/-- Explicit spherical Gegenbauer, trace-free, and classical Gegenbauer certificate for
`odlyzkoSloaneEightPoly` in dimension `8`. -/
theorem odlyzkoSloaneEightPoly_certificate :
    let c : Fin 7 → ℝ := ![3 / 320, 3 / 40, 15 / 64, 39 / 80, 399 / 640, 9 / 16, 33 / 128]
    (0 < c 0 ∧ ∀ k, 0 ≤ c k) ∧
    (∑ k : Fin 7, Polynomial.C (c k) * sphericalGegenbauerPoly ℝ 8 k.val =
      odlyzkoSloaneEightPoly) ∧
    (∑ k : Fin 7, Polynomial.C (c k) * EuclideanGeometry.normalizedTraceFreePoly 8 k.val =
      odlyzkoSloaneEightPoly) ∧
    (∑ k : Fin 7,
      Polynomial.C (c k / ((gegenbauerPoly ℝ 3 k.val).eval 1)) *
        gegenbauerPoly ℝ 3 k.val = odlyzkoSloaneEightPoly) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2), odlyzkoSloaneEightPoly.eval t ≤ 0) ∧
    odlyzkoSloaneEightPoly.eval 1 / c 0 = 240 := by
  intro c
  have hsum : ∑ k : Fin 7, Polynomial.C (c k) * sphericalGegenbauerPoly ℝ 8 k.val =
      odlyzkoSloaneEightPoly := by
    apply Polynomial.funext; intro t
    have h2 : (sphericalGegenbauerPoly ℝ 8 2).eval t = (8 / 7) * t ^ 2 - 1 / 7 := by
      rw [eval_sg_step 8 0 t t 1 (by simp) (by simp)]; norm_num; ring
    have h3 : (sphericalGegenbauerPoly ℝ 8 3).eval t = (10 / 7) * t ^ 3 - (3 / 7) * t := by
      rw [eval_sg_step 8 1 t _ t h2 (by simp)]; norm_num; ring
    have h4 : (sphericalGegenbauerPoly ℝ 8 4).eval t =
        (40 / 21) * t ^ 4 - (20 / 21) * t ^ 2 + 1 / 21 := by
      rw [eval_sg_step 8 2 t _ _ h3 h2]; norm_num; ring
    have h5 : (sphericalGegenbauerPoly ℝ 8 5).eval t =
        (8 / 3) * t ^ 5 - (40 / 21) * t ^ 3 + (5 / 21) * t := by
      rw [eval_sg_step 8 3 t _ _ h4 h3]; norm_num; ring
    have h6 : (sphericalGegenbauerPoly ℝ 8 6).eval t =
        (128 / 33) * t ^ 6 - (40 / 11) * t ^ 4 + (60 / 77) * t ^ 2 - 5 / 231 := by
      rw [eval_sg_step 8 4 t _ _ h5 h4]; norm_num; ring
    rw [Polynomial.eval_finsetSum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_eq_zero, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, sphericalGegenbauerPoly_zero, sphericalGegenbauerPoly_one,
      Polynomial.eval_one, Polynomial.eval_X, c, Matrix.cons_val_zero, Matrix.cons_val_succ,
      odlyzkoSloaneEightPoly_eval]
    rw [h2, h3, h4, h5, h6]; ring
  have htf : ∑ k : Fin 7, Polynomial.C (c k) * EuclideanGeometry.normalizedTraceFreePoly 8 k.val =
      odlyzkoSloaneEightPoly := (Finset.sum_congr rfl fun k _ ↦ by
    rw [normalizedTraceFreePoly_eq_sphericalGegenbauerPoly (by omega) k.val]).trans hsum
  have hgeg : ∑ k : Fin 7, Polynomial.C (c k / ((gegenbauerPoly ℝ 3 k.val).eval 1)) *
      gegenbauerPoly ℝ 3 k.val = odlyzkoSloaneEightPoly := by
    rw [← hsum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ (by omega : 3 ≤ 8) k.val,
      show (((8 : ℕ) : ℝ) - 2) / 2 = 3 by norm_num, div_eq_mul_inv, map_mul Polynomial.C]; ring
  have hle : ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2), odlyzkoSloaneEightPoly.eval t ≤ 0 := by
    intro t ht
    rw [odlyzkoSloaneEightPoly_eval]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)) (sq_nonneg _))
      (by linarith [ht.2])
  refine ⟨⟨by norm_num [c], fun k ↦ by fin_cases k <;> norm_num [c]⟩, hsum, htf, hgeg, hle,
    by rw [odlyzkoSloaneEightPoly_eval]; norm_num [c]⟩

/-- Explicit spherical Gegenbauer, trace-free, and classical Gegenbauer certificate for
`odlyzkoSloaneLeechPoly` in dimension `24`. -/
theorem odlyzkoSloaneLeechPoly_certificate :
    let c : Fin 11 → ℝ :=
      ![15 / 1490944, 45 / 186368, 3795 / 1949696, 10005 / 905216, 3983025 / 101384192,
        56235 / 487424, 2040905 / 8716288, 270135 / 661504, 16675 / 34816,
        150075 / 330752, 310155 / 1323008]
    (0 < c 0 ∧ ∀ k, 0 ≤ c k) ∧
    (∑ k : Fin 11, Polynomial.C (c k) * sphericalGegenbauerPoly ℝ 24 k.val =
      odlyzkoSloaneLeechPoly) ∧
    (∑ k : Fin 11, Polynomial.C (c k) * EuclideanGeometry.normalizedTraceFreePoly 24 k.val =
      odlyzkoSloaneLeechPoly) ∧
    (∑ k : Fin 11,
      Polynomial.C (c k / ((gegenbauerPoly ℝ 11 k.val).eval 1)) *
        gegenbauerPoly ℝ 11 k.val = odlyzkoSloaneLeechPoly) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2), odlyzkoSloaneLeechPoly.eval t ≤ 0) ∧
    odlyzkoSloaneLeechPoly.eval 1 / c 0 = 196560 := by
  intro c
  have hsum : ∑ k : Fin 11, Polynomial.C (c k) * sphericalGegenbauerPoly ℝ 24 k.val =
      odlyzkoSloaneLeechPoly := by
    apply Polynomial.funext; intro t
    have h2 : (sphericalGegenbauerPoly ℝ 24 2).eval t = (24 / 23) * t ^ 2 - 1 / 23 := by
      rw [eval_sg_step 24 0 t t 1 (by simp) (by simp)]; norm_num; ring
    have h3 : (sphericalGegenbauerPoly ℝ 24 3).eval t = (26 / 23) * t ^ 3 - (3 / 23) * t := by
      rw [eval_sg_step 24 1 t _ t h2 (by simp)]; norm_num; ring
    have h4 : (sphericalGegenbauerPoly ℝ 24 4).eval t =
        (728 / 575) * t ^ 4 - (156 / 575) * t ^ 2 + 3 / 575 := by
      rw [eval_sg_step 24 2 t _ _ h3 h2]; norm_num; ring
    have h5 : (sphericalGegenbauerPoly ℝ 24 5).eval t =
        (168 / 115) * t ^ 5 - (56 / 115) * t ^ 3 + (3 / 115) * t := by
      rw [eval_sg_step 24 3 t _ _ h4 h3]; norm_num; ring
    have h6 : (sphericalGegenbauerPoly ℝ 24 6).eval t =
        (1792 / 1035) * t ^ 6 - (56 / 69) * t ^ 4 + (28 / 345) * t ^ 2 - 1 / 1035 := by
      rw [eval_sg_step 24 4 t _ _ h5 h4]; norm_num; ring
    have h7 : (sphericalGegenbauerPoly ℝ 24 7).eval t =
        (2176 / 1035) * t ^ 7 - (448 / 345) * t ^ 5 + (14 / 69) * t ^ 3 - (7 / 1035) * t := by
      rw [eval_sg_step 24 5 t _ _ h6 h5]; norm_num; ring
    have h8 : (sphericalGegenbauerPoly ℝ 24 8).eval t = (8704 / 3335) * t ^ 8 -
        (60928 / 30015) * t ^ 6 + (896 / 2001) * t ^ 4 - (56 / 2001) * t ^ 2 + 7 / 30015 := by
      rw [eval_sg_step 24 6 t _ _ h7 h6]; norm_num; ring
    have h9 : (sphericalGegenbauerPoly ℝ 24 9).eval t = (165376 / 50025) * t ^ 9 -
        (52224 / 16675) * t ^ 7 + (15232 / 16675) * t ^ 5 - (896 / 10005) * t ^ 3 +
        (7 / 3335) * t := by
      rw [eval_sg_step 24 7 t _ _ h8 h7]; norm_num; ring
    have h10 : (sphericalGegenbauerPoly ℝ 24 10).eval t = (1323008 / 310155) * t ^ 10 -
        (496128 / 103385) * t ^ 8 + (182784 / 103385) * t ^ 6 - (15232 / 62031) * t ^ 4 +
        (224 / 20677) * t ^ 2 - 7 / 103385 := by
      rw [eval_sg_step 24 8 t _ _ h9 h8]; norm_num; ring
    rw [Polynomial.eval_finsetSum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_eq_zero, zero_add, Polynomial.eval_mul,
      Polynomial.eval_C, sphericalGegenbauerPoly_zero, sphericalGegenbauerPoly_one,
      Polynomial.eval_one, Polynomial.eval_X, c, Matrix.cons_val_zero, Matrix.cons_val_succ,
      odlyzkoSloaneLeechPoly_eval]
    rw [h2, h3, h4, h5, h6, h7, h8, h9, h10]; ring
  have htf : ∑ k : Fin 11, Polynomial.C (c k) * EuclideanGeometry.normalizedTraceFreePoly 24 k.val =
      odlyzkoSloaneLeechPoly := (Finset.sum_congr rfl fun k _ ↦ by
    rw [normalizedTraceFreePoly_eq_sphericalGegenbauerPoly (by omega) k.val]).trans hsum
  have hgeg : ∑ k : Fin 11, Polynomial.C (c k / ((gegenbauerPoly ℝ 11 k.val).eval 1)) *
      gegenbauerPoly ℝ 11 k.val = odlyzkoSloaneLeechPoly := by
    rw [← hsum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sphericalGegenbauerPoly_eq_C_mul_gegenbauerPoly ℝ (by omega : 3 ≤ 24) k.val,
      show (((24 : ℕ) : ℝ) - 2) / 2 = 11 by norm_num, div_eq_mul_inv, map_mul Polynomial.C]; ring
  have hle : ∀ t ∈ Set.Icc (-1 : ℝ) (1 / 2), odlyzkoSloaneLeechPoly.eval t ≤ 0 := by
    intro t ht
    rw [odlyzkoSloaneLeechPoly_eval]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
        (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
      (by linarith [ht.2])
  refine ⟨⟨by norm_num [c], fun k ↦ by fin_cases k <;> norm_num [c]⟩, hsum, htf, hgeg, hle,
    by rw [odlyzkoSloaneLeechPoly_eval]; norm_num [c]⟩

/-- Delsarte LP upper bound `EuclideanGeometry.kissingNumber 8 ≤ 240`. -/
theorem kissingNumber_eight_le_delsarte : EuclideanGeometry.kissingNumber 8 ≤ 240 := by
  obtain ⟨⟨hc0, hc⟩, hsum, _, _, hle, hval⟩ := odlyzkoSloaneEightPoly_certificate
  have hlp := delsarteGoethalsSeidel_sphericalCode_lpBound (n := 8) (d := 6) (by omega)
    (s := 1 / 2) (by norm_num) _ hc0 hc (fun t ht ↦ by rw [hsum]; exact hle t ht)
  rw [hsum, hval] at hlp
  rw [EuclideanGeometry.kissingNumber_eq_sphericalCodeMaxCard_half 8]; exact_mod_cast hlp.2

/-- Delsarte LP upper bound `EuclideanGeometry.kissingNumber 24 ≤ 196560`. -/
theorem kissingNumber_twentyFour_le_delsarte : EuclideanGeometry.kissingNumber 24 ≤ 196560 := by
  obtain ⟨⟨hc0, hc⟩, hsum, _, _, hle, hval⟩ := odlyzkoSloaneLeechPoly_certificate
  have hlp := delsarteGoethalsSeidel_sphericalCode_lpBound (n := 24) (d := 10) (by omega)
    (s := 1 / 2) (by norm_num) _ hc0 hc (fun t ht ↦ by rw [hsum]; exact hle t ht)
  rw [hsum, hval] at hlp
  rw [EuclideanGeometry.kissingNumber_eq_sphericalCodeMaxCard_half 24]; exact_mod_cast hlp.2

/-- Realization of the `240` roots of `TauCeti.IntegralLattice.typeE₈RootLattice` as a
spherical code `IsSphericalCode 8 (1 / 2) C` with `C.ncard = 240`. -/
theorem exists_e8_kissing_sphericalCode :
    ∃ C : Set (EuclideanSpace ℝ (Fin 8)),
      EuclideanGeometry.IsSphericalCode 8 (1 / 2) C ∧ C.ncard = 240 := by
  let L := TauCeti.IntegralLattice.typeE₈RootLattice
  let hL := TauCeti.IntegralLattice.isPosDef_typeE₈RootLattice
  have hfin : Module.finrank ℝ (L.RealModelSpace hL) = 8 := by
    rw [TauCeti.IntegralLattice.RealModelSpace.finrank_eq, L.finrank_carrier,
      Module.finrank_fin_fun]
  let e : L.RealModelSpace hL ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) :=
    ((stdOrthonormalBasis ℝ (L.RealModelSpace hL)).reindex (finCongr hfin)).repr
  let r := TauCeti.IntegralLattice.typeE₈RootVector
  let u : Fin 240 → EuclideanSpace ℝ (Fin 8) := fun i ↦
    (Real.sqrt 2)⁻¹ • e ((r i : Fin 8 → ℚ) |> L.realModelMap hL)
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hC, hcard⟩ := sphericalCode_range_of_inner (s := 1 / 2) (by norm_num) u
    (fun i ↦ by
      have hsq : ‖u i‖ ^ 2 = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), e.norm_map,
          mul_pow, inv_pow, h2_sq, TauCeti.IntegralLattice.norm_sq_realModelMap,
          TauCeti.IntegralLattice.norm_typeE₈RootVector i]; norm_num
      nlinarith [norm_nonneg (u i)])
    (fun i j hij ↦ by
      have htwo := hL.two_le_integralNorm TauCeti.IntegralLattice.isEven_typeE₈RootLattice
        (sub_ne_zero.mpr fun h ↦ hij (TauCeti.IntegralLattice.typeE₈RootVector_injective h))
      have hform_sub : L.integralNorm (r i - r j) = 4 - 2 * L.integralForm (r i) (r j) := by
        have hni := TauCeti.IntegralLattice.integralNorm_typeE₈RootVector i
        have hnj := TauCeti.IntegralLattice.integralNorm_typeE₈RootVector j
        simp only [TauCeti.IntegralLattice.integralNorm_apply, map_sub,
          LinearMap.sub_apply] at hni hnj ⊢
        rw [L.isSymm_integralForm.eq (r j) (r i)]; linarith
      have hform_le : ((L.integralForm (r i) (r j) : ℤ) : ℝ) ≤ 1 :=
        by exact_mod_cast (by linarith : L.integralForm (r i) (r j) ≤ 1)
      have hinner_eq : ⟪u i, u j⟫_ℝ = (1 / 2 : ℝ) * ((L.integralForm (r i) (r j) : ℤ) : ℝ) := by
        dsimp only [u]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          e.inner_map_map, TauCeti.IntegralLattice.inner_realModelMap, ← L.integralForm_cast,
          Rat.cast_intCast, ← mul_assoc,
          show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 by rw [← sq, inv_pow, h2_sq]; norm_num]
      linarith)
  exact ⟨Set.range u, hC, by simpa using hcard⟩

/-- Exact kissing number in dimension `8`: `EuclideanGeometry.kissingNumber 8 = 240`. -/
theorem kissingNumber_eight_exact : EuclideanGeometry.kissingNumber 8 = 240 := by
  obtain ⟨C, hC, hcard⟩ := exists_e8_kissing_sphericalCode
  exact le_antisymm kissingNumber_eight_le_delsarte (by
    rw [EuclideanGeometry.kissingNumber_eq_sphericalCodeMaxCard_half 8, ← hcard]
    exact hC.ncard_le_sphericalCodeMaxCard (by norm_num))

/-- Exact bridge between `EuclideanGeometry.kissingNumber 8` and
`TauCeti.IntegralLattice.typeE₈RootLattice.kissingNumber`. -/
theorem kissingNumber_eight_eq_typeE8_kissingNumber :
    EuclideanGeometry.kissingNumber 8 =
      TauCeti.IntegralLattice.typeE₈RootLattice.kissingNumber := by
  rw [kissingNumber_eight_exact, TauCeti.IntegralLattice.kissingNumber_typeE₈RootLattice]

/-- Leech lattice unit-sphere kissing witness in `ℝ^24` of cardinality `196560`. -/
theorem leech_kissing_configuration_witness :
    EuclideanGeometry.IsKissingConfiguration 1 0
      (EuclideanGeometry.contactNeighbors 1
        (TauCeti.euclideanLeechLattice : Set (EuclideanSpace ℝ (Fin 24))) 0) ∧
    (EuclideanGeometry.contactNeighbors 1
      (TauCeti.euclideanLeechLattice : Set (EuclideanSpace ℝ (Fin 24))) 0).ncard = 196560 := by
  refine ⟨TauCeti.isKissingConfiguration_contactNeighbors_euclideanLeechLattice, ?_⟩
  rw [← EuclideanGeometry.contactDegree_def]; exact TauCeti.contactDegree_euclideanLeechLattice_zero

/-- Exact kissing number in dimension `24`: `EuclideanGeometry.kissingNumber 24 = 196560`. -/
theorem kissingNumber_twentyFour_exact : EuclideanGeometry.kissingNumber 24 = 196560 := by
  obtain ⟨hkiss, hcard⟩ := leech_kissing_configuration_witness
  exact le_antisymm kissingNumber_twentyFour_le_delsarte (hcard ▸ hkiss.ncard_le_kissingNumber)

/-- **Exact Kissing Numbers $\tau(8) = 240$ and $\tau(24) = 196560$** via Delsarte LP bounds,
$E_8$, and the Leech lattice under standard Lean axioms. -/
theorem delsarteKissing_e8Is240_leechIs196560_exact :
    EuclideanGeometry.kissingNumber 8 = 240 ∧
    EuclideanGeometry.kissingNumber 24 = 196560 :=
  ⟨kissingNumber_eight_exact, kissingNumber_twentyFour_exact⟩

/-- Sharpness witness for dimension `2`: `EuclideanGeometry.kissingNumber 2 = 6`. -/
theorem kissingNumber_two_exact : EuclideanGeometry.kissingNumber 2 = 6 :=
  EuclideanGeometry.kissingNumber_two

/-- Exact spherical code maximum cardinalities at angle `1/2` in dimensions `8` and `24`. -/
theorem sphericalCodeMaxCard_half_eight_twentyFour :
    EuclideanGeometry.sphericalCodeMaxCard 8 (1 / 2) = 240 ∧
    EuclideanGeometry.sphericalCodeMaxCard 24 (1 / 2) = 196560 := by
  rw [← EuclideanGeometry.kissingNumber_eq_sphericalCodeMaxCard_half 8,
    ← EuclideanGeometry.kissingNumber_eq_sphericalCodeMaxCard_half 24]
  exact delsarteKissing_e8Is240_leechIs196560_exact

/-- Sharpness separation: Rankin's orthoplex bound (`2 * n`) is strictly suboptimal for kissing
configurations in dimensions `8` (`16 < 240`) and `24` (`48 < 196560`). -/
theorem orthoplex_strictly_suboptimal_kissing_witness :
    2 * 8 < EuclideanGeometry.kissingNumber 8 ∧
    2 * 24 < EuclideanGeometry.kissingNumber 24 ∧
    EuclideanGeometry.sphericalCodeMaxCard 8 0 < EuclideanGeometry.kissingNumber 8 ∧
    EuclideanGeometry.sphericalCodeMaxCard 24 0 < EuclideanGeometry.kissingNumber 24 := by
  rw [kissingNumber_eight_exact, kissingNumber_twentyFour_exact,
    sphericalCodeMaxCard_orthoplex_exact 8, sphericalCodeMaxCard_orthoplex_exact 24]
  decide

end KnotTheory.FaryMilnorVirtualDelsarte

end
