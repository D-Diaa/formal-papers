/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invariant Orbit Pseudometric, Net Coloring, and Polynomial Peak Maps

For a finite unitary subgroup `G₀ ≤ Matrix.unitaryGroup (Fin n) ℂ` (`1 ≤ n`) with underlying finite
set `F`, this module develops the geometric and polynomial building blocks for the Løw–Lichtblau
invariant boundary-modulus construction:

1. **Unitary orbit pseudometric** (`PaperLib.ProperBallMap.unitaryOrbitDist`): the minimum
   Euclidean distance $\min_{U \in F} \|U x - y\|$, together with `G₀`-bi-invariance, symmetry,
   and the triangle inequality.
2. **Cube-grid packing, maximal spherical nets, and bounded-degree coloring**
   (`PaperLib.ProperBallMap.card_le_of_norm_sub_le_of_separated`,
   `PaperLib.ProperBallMap.card_orbitBall_le`,
   `PaperLib.ProperBallMap.exists_maximal_orbitSeparated_sphere_finset`,
   `PaperLib.ProperBallMap.exists_orbitSeparated_coloring`): elementary real-coordinate grid
   pigeonhole bounds on `r`-separated subsets of `EuclideanSpace ℂ (Fin n)`, existence of maximal
   `r`-separated spherical nets in the orbit pseudometric, polynomial shell growth, and
   scale-independent coloring into `(8 * n * Λ + 1) ^ (2 * n)` colors.
3. **Orthogonal linear isometric embeddings**
   (`PaperLib.ProperBallMap.exists_linearIsometry_orthogonal_single`): every vector
   `w ∈ EuclideanSpace ℂ (Fin (m + 1))` admits a `ℂ`-linear isometric embedding
   `EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1))` with image orthogonal to `w`.
4. **`G₀`-invariant vector-valued polynomial peak maps**
   (`PaperLib.ProperBallMap.unitaryOrbitPeakMap`): non-leading coefficients of
   $\prod_{U \in F} (T - (\frac{1 + \langle \zeta, U z \rangle}{2})^E)$ yield holomorphic
   `G₀`-invariant maps `EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin F.card)` that never
   cancel along `G₀`-orbits on `Metric.sphere 0 1` and decay rapidly away from the orbit.

## Main definitions

* `PaperLib.ProperBallMap.unitaryOrbitDist`: minimum Euclidean distance between `G₀`-orbits.
* `PaperLib.ProperBallMap.unitaryOrbitPeakMap`: `G₀`-invariant vector-valued polynomial peak map
  on `EuclideanSpace ℂ (Fin n)`.

## Main results

* `PaperLib.ProperBallMap.card_le_of_norm_sub_le_of_separated`,
  `PaperLib.ProperBallMap.card_orbitBall_le`: Euclidean and orbit-ball packing bounds on
  `EuclideanSpace ℂ (Fin n)`.
* `PaperLib.ProperBallMap.exists_maximal_orbitSeparated_sphere_finset`: maximal `r`-separated
  spherical orbit net.
* `PaperLib.ProperBallMap.exists_orbitSeparated_coloring`: scale-independent greedy coloring of
  `r`-separated orbit nets.
* `PaperLib.ProperBallMap.exists_linearIsometry_orthogonal_single`: linear isometric inclusion
  orthogonal to a given vector in `EuclideanSpace ℂ (Fin (m + 1))`.
* `PaperLib.ProperBallMap.differentiable_unitaryOrbitPeakMap`,
  `PaperLib.ProperBallMap.unitaryOrbitPeakMap_unitary_invariant`,
  `PaperLib.ProperBallMap.norm_unitaryOrbitPeakMap_le`,
  `PaperLib.ProperBallMap.le_norm_unitaryOrbitPeakMap_of_orbitDist_le`,
  `PaperLib.ProperBallMap.norm_unitaryOrbitPeakMap_le_of_le_orbitDist`: regularity, invariance,
  uniform bound, near-orbit lower bound, and far-orbit polynomial decay of
  `PaperLib.ProperBallMap.unitaryOrbitPeakMap`.
-/

public section

open Metric Set
open scoped Matrix

namespace PaperLib.ProperBallMap

/-! ### 1. Unitary orbit pseudometric -/

section OrbitPseudometric

/-- The minimum Euclidean distance $\min_{U \in F} \|U x - y\|$ from the `F`-orbit of `x` to `y`
in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def unitaryOrbitDist {n : ℕ} (F : Finset (Matrix.unitaryGroup (Fin n) ℂ))
    (hF : F.Nonempty) (x y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  F.inf' hF fun U ↦ ‖unitaryLinearIsometryEquiv U x - y‖

theorem unitaryOrbitDist_def {n : ℕ} (F : Finset (Matrix.unitaryGroup (Fin n) ℂ))
    (hF : F.Nonempty) (x y : EuclideanSpace ℂ (Fin n)) :
    unitaryOrbitDist F hF x y = F.inf' hF fun U ↦ ‖unitaryLinearIsometryEquiv U x - y‖ := by
  rfl

/-- `unitaryOrbitDist` is always nonnegative. -/
theorem unitaryOrbitDist_nonneg {n : ℕ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : F.Nonempty) (x y : EuclideanSpace ℂ (Fin n)) :
    0 ≤ unitaryOrbitDist F hF x y :=
  Finset.le_inf' hF _ fun _ _ ↦ norm_nonneg _

/-- Every element `U ∈ F` bounds `unitaryOrbitDist F hF x y` from above by `‖U x - y‖`. -/
theorem unitaryOrbitDist_le_of_mem {n : ℕ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : F.Nonempty) {U : Matrix.unitaryGroup (Fin n) ℂ} (hU : U ∈ F)
    (x y : EuclideanSpace ℂ (Fin n)) :
    unitaryOrbitDist F hF x y ≤ ‖unitaryLinearIsometryEquiv U x - y‖ :=
  Finset.inf'_le (fun V ↦ ‖unitaryLinearIsometryEquiv V x - y‖) hU

/-- `unitaryOrbitDist F hF x y` is attained at some `U ∈ F`. -/
theorem exists_mem_eq_unitaryOrbitDist {n : ℕ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : F.Nonempty) (x y : EuclideanSpace ℂ (Fin n)) :
    ∃ U ∈ F, ‖unitaryLinearIsometryEquiv U x - y‖ = unitaryOrbitDist F hF x y := by
  obtain ⟨U, hU, hEq⟩ :=
    Finset.exists_mem_eq_inf' hF (fun V ↦ ‖unitaryLinearIsometryEquiv V x - y‖)
  exact ⟨U, hU, hEq.symm⟩

/-- When `1 ∈ F`, `unitaryOrbitDist F hF x y ≤ ‖x - y‖`. -/
theorem unitaryOrbitDist_le_norm {n : ℕ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : F.Nonempty) (h1 : (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ F)
    (x y : EuclideanSpace ℂ (Fin n)) :
    unitaryOrbitDist F hF x y ≤ ‖x - y‖ := by
  simpa using unitaryOrbitDist_le_of_mem hF h1 x y

/-- When `1 ∈ F`, `unitaryOrbitDist F hF x x = 0`. -/
theorem unitaryOrbitDist_self {n : ℕ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : F.Nonempty) (h1 : (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ F)
    (x : EuclideanSpace ℂ (Fin n)) :
    unitaryOrbitDist F hF x x = 0 :=
  le_antisymm (by simpa using unitaryOrbitDist_le_norm hF h1 x x)
    (unitaryOrbitDist_nonneg hF x x)

/-- Left `G₀`-invariance of `unitaryOrbitDist` when `F` is the underlying Finset of `G₀`. -/
theorem unitaryOrbitDist_left_inv {n : ℕ} {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) {V : Matrix.unitaryGroup (Fin n) ℂ} (hV : V ∈ G₀)
    (x y : EuclideanSpace ℂ (Fin n)) :
    unitaryOrbitDist F hF (unitaryLinearIsometryEquiv V x) y = unitaryOrbitDist F hF x y := by
  apply le_antisymm
  · obtain ⟨U, hUF, hEq⟩ := exists_mem_eq_unitaryOrbitDist hF x y
    have hUV : U * V⁻¹ ∈ F := (hFG _).mpr (G₀.mul_mem ((hFG _).mp hUF) (G₀.inv_mem hV))
    calc
      unitaryOrbitDist F hF (unitaryLinearIsometryEquiv V x) y
        ≤ ‖unitaryLinearIsometryEquiv (U * V⁻¹) (unitaryLinearIsometryEquiv V x) - y‖ :=
          unitaryOrbitDist_le_of_mem hF hUV _ y
      _ = ‖unitaryLinearIsometryEquiv U x - y‖ := by
          rw [← unitaryLinearIsometryEquiv_mul_apply, inv_mul_cancel_right]
      _ = unitaryOrbitDist F hF x y := hEq
  · obtain ⟨U, hUF, hEq⟩ := exists_mem_eq_unitaryOrbitDist hF (unitaryLinearIsometryEquiv V x) y
    have hUV : U * V ∈ F := (hFG _).mpr (G₀.mul_mem ((hFG _).mp hUF) hV)
    calc
      unitaryOrbitDist F hF x y
        ≤ ‖unitaryLinearIsometryEquiv (U * V) x - y‖ := unitaryOrbitDist_le_of_mem hF hUV x y
      _ = ‖unitaryLinearIsometryEquiv U (unitaryLinearIsometryEquiv V x) - y‖ := by
          rw [unitaryLinearIsometryEquiv_mul_apply]
      _ = unitaryOrbitDist F hF (unitaryLinearIsometryEquiv V x) y := hEq

/-- Symmetry of `unitaryOrbitDist` when `F` is closed under inversion. -/
theorem unitaryOrbitDist_comm {n : ℕ} {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) (x y : EuclideanSpace ℂ (Fin n)) :
    unitaryOrbitDist F hF x y = unitaryOrbitDist F hF y x := by
  have hle : ∀ a b, unitaryOrbitDist F hF a b ≤ unitaryOrbitDist F hF b a := fun a b ↦ by
    obtain ⟨U, hUF, hEq⟩ := exists_mem_eq_unitaryOrbitDist hF b a
    have hUinv : U⁻¹ ∈ F := (hFG _).mpr (G₀.inv_mem ((hFG _).mp hUF))
    calc
      unitaryOrbitDist F hF a b
        ≤ ‖unitaryLinearIsometryEquiv U⁻¹ a - b‖ := unitaryOrbitDist_le_of_mem hF hUinv a b
      _ = ‖unitaryLinearIsometryEquiv U (unitaryLinearIsometryEquiv U⁻¹ a - b)‖ :=
          ((unitaryLinearIsometryEquiv U).norm_map _).symm
      _ = ‖a - unitaryLinearIsometryEquiv U b‖ := by
          rw [map_sub, ← unitaryLinearIsometryEquiv_mul_apply, mul_inv_cancel,
            unitaryLinearIsometryEquiv_one]
          rfl
      _ = ‖unitaryLinearIsometryEquiv U b - a‖ := norm_sub_rev _ _
      _ = unitaryOrbitDist F hF b a := hEq
  exact le_antisymm (hle x y) (hle y x)

/-- Right `G₀`-invariance of `unitaryOrbitDist`. -/
theorem unitaryOrbitDist_right_inv {n : ℕ} {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) {V : Matrix.unitaryGroup (Fin n) ℂ} (hV : V ∈ G₀)
    (x y : EuclideanSpace ℂ (Fin n)) :
    unitaryOrbitDist F hF x (unitaryLinearIsometryEquiv V y) = unitaryOrbitDist F hF x y := by
  rw [unitaryOrbitDist_comm hF hFG, unitaryOrbitDist_left_inv hF hFG hV,
    unitaryOrbitDist_comm hF hFG]

/-- Triangle inequality for `unitaryOrbitDist`. -/
theorem unitaryOrbitDist_triangle {n : ℕ} {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) (x y z : EuclideanSpace ℂ (Fin n)) :
    unitaryOrbitDist F hF x z ≤ unitaryOrbitDist F hF x y + unitaryOrbitDist F hF y z := by
  obtain ⟨U₁, hU₁, hEq₁⟩ := exists_mem_eq_unitaryOrbitDist hF x y
  obtain ⟨U₂, hU₂, hEq₂⟩ := exists_mem_eq_unitaryOrbitDist hF y z
  have hmul : U₂ * U₁ ∈ F := (hFG _).mpr (G₀.mul_mem ((hFG _).mp hU₂) ((hFG _).mp hU₁))
  calc
    unitaryOrbitDist F hF x z
      ≤ ‖unitaryLinearIsometryEquiv (U₂ * U₁) x - z‖ := unitaryOrbitDist_le_of_mem hF hmul x z
    _ = ‖unitaryLinearIsometryEquiv U₂ (unitaryLinearIsometryEquiv U₁ x) - z‖ := by
        rw [unitaryLinearIsometryEquiv_mul_apply]
    _ ≤ ‖unitaryLinearIsometryEquiv U₂ (unitaryLinearIsometryEquiv U₁ x) -
          unitaryLinearIsometryEquiv U₂ y‖ +
        ‖unitaryLinearIsometryEquiv U₂ y - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖unitaryLinearIsometryEquiv U₁ x - y‖ + ‖unitaryLinearIsometryEquiv U₂ y - z‖ := by
        rw [← map_sub, (unitaryLinearIsometryEquiv U₂).norm_map]
    _ = unitaryOrbitDist F hF x y + unitaryOrbitDist F hF y z := by rw [hEq₁, hEq₂]

/-- On `Metric.closedBall 0 1`, `unitaryOrbitDist F hF x y ≤ 2`. -/
theorem unitaryOrbitDist_le_two {n : ℕ} {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)}
    (hF : F.Nonempty) (h1 : (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ F)
    {x y : EuclideanSpace ℂ (Fin n)} (hx : x ∈ Metric.closedBall 0 1)
    (hy : y ∈ Metric.closedBall 0 1) :
    unitaryOrbitDist F hF x y ≤ 2 := by
  rw [mem_closedBall_zero_iff] at hx hy
  calc
    unitaryOrbitDist F hF x y ≤ ‖x - y‖ := unitaryOrbitDist_le_norm hF h1 x y
    _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 1 + 1 := add_le_add hx hy
    _ = 2 := by norm_num

end OrbitPseudometric

/-! ### 2. Cube-grid packing, maximal spherical nets, and bounded-degree coloring -/

section NetPackingAndColoring

private lemma norm_coord_le_norm {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    ‖v i‖ ≤ ‖v‖ := by
  have hsq : ‖v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (v i), norm_nonneg v]

/-- **Cube-grid packing bound**: any `r`-separated family indexed by `T` inside a closed Euclidean
ball of radius `R` in `EuclideanSpace ℂ (Fin n)` (`1 ≤ n`, `0 < r`) has cardinality at most
`(⌈4 n R / r⌉₊ + 1) ^ (2 n)`. -/
theorem card_le_of_norm_sub_le_of_separated {n : ℕ} {α : Type*} (hn : 1 ≤ n)
    {T : Finset α} {w : α → EuclideanSpace ℂ (Fin n)} {c : EuclideanSpace ℂ (Fin n)}
    {R r : ℝ} (hr : 0 < r)
    (hball : ∀ a ∈ T, ‖w a - c‖ ≤ R)
    (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → r ≤ ‖w a - w b‖) :
    T.card ≤ (Nat.ceil (4 * (n : ℝ) * R / r) + 1) ^ (2 * n) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let δ : ℝ := r / (2 * (n : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let G : ℕ := Nat.ceil (4 * (n : ℝ) * R / r) + 1
  let coordVal : EuclideanSpace ℂ (Fin n) → Fin n × Bool → ℝ :=
    fun v p ↦ if p.2 then (v p.1).im else (v p.1).re
  have hcoord_abs : ∀ (v : EuclideanSpace ℂ (Fin n)) (p : Fin n × Bool),
      |coordVal v p| ≤ ‖v‖ := fun v p ↦ by
    dsimp [coordVal]
    split_ifs
    · exact (Complex.abs_im_le_norm (v p.1)).trans (norm_coord_le_norm v p.1)
    · exact (Complex.abs_re_le_norm (v p.1)).trans (norm_coord_le_norm v p.1)
  have hbin_lt : ∀ (x : ↥T) (p : Fin n × Bool),
      Nat.floor ((coordVal (w x.1 - c) p + R) / δ) < G := fun x p ↦ by
    have habs : |coordVal (w x.1 - c) p| ≤ R :=
      (hcoord_abs (w x.1 - c) p).trans (hball x.1 x.2)
    have hupper : coordVal (w x.1 - c) p + R ≤ 2 * R := by linarith [(abs_le.mp habs).2]
    have hquot : (coordVal (w x.1 - c) p + R) / δ ≤ 4 * (n : ℝ) * R / r := by
      calc
        (coordVal (w x.1 - c) p + R) / δ ≤ (2 * R) / δ :=
          div_le_div_of_nonneg_right hupper hδ_pos.le
        _ = 4 * (n : ℝ) * R / r := by
          dsimp [δ]
          field_simp [hr.ne', hn_pos.ne']
          ring
    have hfl_le : Nat.floor ((coordVal (w x.1 - c) p + R) / δ) ≤
        Nat.ceil (4 * (n : ℝ) * R / r) :=
      (Nat.floor_le_ceil _).trans (Nat.ceil_mono hquot)
    exact Nat.lt_succ_of_le hfl_le
  let grid : ↥T → (Fin n × Bool → Fin G) :=
    fun x p ↦ ⟨Nat.floor ((coordVal (w x.1 - c) p + R) / δ), hbin_lt x p⟩
  have hinj : Function.Injective grid := by
    intro x y hxy
    by_contra hne
    have hne_val : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hcoord_diff : ∀ p : Fin n × Bool,
        |coordVal (w x.1 - c) p - coordVal (w y.1 - c) p| < δ := fun p ↦ by
      have heq_fl : Nat.floor ((coordVal (w x.1 - c) p + R) / δ) =
          Nat.floor ((coordVal (w y.1 - c) p + R) / δ) :=
        congrArg Fin.val (congrFun hxy p)
      have hx_nn : 0 ≤ (coordVal (w x.1 - c) p + R) / δ := by
        apply div_nonneg _ hδ_pos.le
        linarith [(abs_le.mp ((hcoord_abs _ p).trans (hball x.1 x.2))).1]
      have hy_nn : 0 ≤ (coordVal (w y.1 - c) p + R) / δ := by
        apply div_nonneg _ hδ_pos.le
        linarith [(abs_le.mp ((hcoord_abs _ p).trans (hball y.1 y.2))).1]
      have hx_lt := Nat.lt_floor_add_one ((coordVal (w x.1 - c) p + R) / δ)
      have hy_lt := Nat.lt_floor_add_one ((coordVal (w y.1 - c) p + R) / δ)
      have hx_ge := Nat.floor_le hx_nn
      have hy_ge := Nat.floor_le hy_nn
      rw [heq_fl] at hx_lt hx_ge
      have hdiv_abs : |(coordVal (w x.1 - c) p + R) / δ -
          (coordVal (w y.1 - c) p + R) / δ| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      have hrew : (coordVal (w x.1 - c) p + R) / δ - (coordVal (w y.1 - c) p + R) / δ =
          (coordVal (w x.1 - c) p - coordVal (w y.1 - c) p) / δ := by ring
      rw [hrew, abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at hdiv_abs
      exact hdiv_abs
    have hcomp_lt : ∀ i : Fin n, ‖(w x.1 - w y.1) i‖ ^ 2 < 2 * δ ^ 2 := fun i ↦ by
      have hre : |(w x.1 i - w y.1 i).re| < δ := by
        simpa [coordVal, sub_sub_sub_cancel_right] using hcoord_diff (i, false)
      have him : |(w x.1 i - w y.1 i).im| < δ := by
        simpa [coordVal, sub_sub_sub_cancel_right] using hcoord_diff (i, true)
      have hre_sq : (w x.1 i - w y.1 i).re ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ_pos])
      have him_sq : (w x.1 i - w y.1 i).im ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ_pos])
      have hnorm_sq : ‖(w x.1 - w y.1) i‖ ^ 2 =
          (w x.1 i - w y.1 i).re ^ 2 + (w x.1 i - w y.1 i).im ^ 2 := by
        change ‖w x.1 i - w y.1 i‖ ^ 2 = _
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      linarith
    have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsum_lt : ‖w x.1 - w y.1‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin n, ‖(w x.1 - w y.1) i‖ ^ 2
          < ∑ _i : Fin n, (2 * δ ^ 2) :=
            Finset.sum_lt_sum_of_nonempty huniv_ne fun i _ ↦ hcomp_lt i
        _ = 2 * (n : ℝ) * δ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ = r ^ 2 / (2 * (n : ℝ)) := by
            dsimp [δ]
            field_simp [hn_pos.ne']
        _ ≤ r ^ 2 := div_le_self (sq_nonneg r) (by linarith)
    have hge : r ≤ ‖w x.1 - w y.1‖ := hsep x.1 x.2 y.1 y.2 hne_val
    nlinarith [norm_nonneg (w x.1 - w y.1)]
  have hcard_le := Fintype.card_le_of_injective grid hinj
  simpa [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.mul_comm] using hcard_le

/-- **Orbit-ball cardinality bound**: for `1 ≤ n`, a finite subgroup `G₀ ≤ U(n)` with Finset `F`,
`0 < r`, `k : ℕ`, any `r`-separated Finset `J` in `unitaryOrbitDist F hF`, and any center `z`,
the subset of points `ξ ∈ J` with `unitaryOrbitDist F hF z ξ ≤ k * r` has cardinality at most
`(4 * n * k + 1) ^ (2 * n)`. -/
theorem card_orbitBall_le {n : ℕ} (hn : 1 ≤ n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) {r : ℝ} (hr : 0 < r) (k : ℕ)
    {J : Finset (EuclideanSpace ℂ (Fin n))}
    (hsep : ∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ → r ≤ unitaryOrbitDist F hF ξ₁ ξ₂)
    (z : EuclideanSpace ℂ (Fin n)) {S : Finset (EuclideanSpace ℂ (Fin n))}
    (hSJ : S ⊆ J) (hSball : ∀ ξ ∈ S, unitaryOrbitDist F hF z ξ ≤ (k : ℝ) * r) :
    S.card ≤ (4 * n * k + 1) ^ (2 * n) := by
  classical
  have hex : ∀ ξ : ↥S, ∃ U ∈ F, ‖unitaryLinearIsometryEquiv U ξ.1 - z‖ ≤ (k : ℝ) * r := fun ξ ↦ by
    obtain ⟨U, hU, hEq⟩ := exists_mem_eq_unitaryOrbitDist hF ξ.1 z
    refine ⟨U, hU, ?_⟩
    rw [hEq, unitaryOrbitDist_comm hF hFG]
    exact hSball ξ.1 ξ.2
  choose Uof hUof_mem hUof_le using hex
  let w : ↥S → EuclideanSpace ℂ (Fin n) := fun ξ ↦ unitaryLinearIsometryEquiv (Uof ξ) ξ.1
  have hsep_w : ∀ a ∈ (Finset.univ : Finset ↥S), ∀ b ∈ (Finset.univ : Finset ↥S),
      a ≠ b → r ≤ ‖w a - w b‖ := by
    intro a _ b _ hab
    have hab_val : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have hUa : Uof a ∈ G₀ := (hFG _).mp (hUof_mem a)
    have hUb : Uof b ∈ G₀ := (hFG _).mp (hUof_mem b)
    have h1 : (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ F := (hFG _).mpr G₀.one_mem
    calc
      r ≤ unitaryOrbitDist F hF a.1 b.1 := hsep a.1 (hSJ a.2) b.1 (hSJ b.2) hab_val
      _ = unitaryOrbitDist F hF (w a) (w b) := by
          dsimp [w]
          rw [unitaryOrbitDist_left_inv hF hFG hUa, unitaryOrbitDist_right_inv hF hFG hUb]
      _ ≤ ‖w a - w b‖ := unitaryOrbitDist_le_norm hF h1 (w a) (w b)
  have hbound := card_le_of_norm_sub_le_of_separated hn hr
    (T := (Finset.univ : Finset ↥S)) (w := w) (c := z)
    (fun a _ ↦ hUof_le a) hsep_w
  have hceil : Nat.ceil (4 * (n : ℝ) * ((k : ℝ) * r) / r) = 4 * n * k := by
    have hrew : 4 * (n : ℝ) * ((k : ℝ) * r) / r = ((4 * n * k : ℕ) : ℝ) := by
      field_simp [hr.ne']
      push_cast
      ring
    rw [hrew, Nat.ceil_natCast]
  simpa [hceil] using hbound

/-- **Maximal `r`-separated spherical net**: for `1 ≤ n`, a finite subgroup `G₀ ≤ U(n)` with Finset
`F`, and `0 < r`, there exists `J : Finset (EuclideanSpace ℂ (Fin n))` contained in
`Metric.sphere 0 1` that is `r`-separated in `unitaryOrbitDist F hF` and `r`-covers
`Metric.sphere 0 1` in `unitaryOrbitDist F hF`. -/
theorem exists_maximal_orbitSeparated_sphere_finset {n : ℕ} (hn : 1 ≤ n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) {r : ℝ} (hr : 0 < r) :
    ∃ J : Finset (EuclideanSpace ℂ (Fin n)),
      (∀ ξ ∈ J, ξ ∈ Metric.sphere 0 1) ∧
      (∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ → r ≤ unitaryOrbitDist F hF ξ₁ ξ₂) ∧
      ∀ ζ ∈ Metric.sphere 0 1, ∃ ξ ∈ J, unitaryOrbitDist F hF ζ ξ < r := by
  classical
  have h1 : (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ F := (hFG _).mpr G₀.one_mem
  let Bmax : ℕ := (Nat.ceil (4 * (n : ℝ) * 1 / r) + 1) ^ (2 * n)
  have hcard_cap : ∀ J : Finset (EuclideanSpace ℂ (Fin n)),
      (∀ ξ ∈ J, ξ ∈ Metric.sphere 0 1) →
      (∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ → r ≤ unitaryOrbitDist F hF ξ₁ ξ₂) →
      J.card ≤ Bmax := fun J hJsp hJsep ↦
    card_le_of_norm_sub_le_of_separated hn hr (w := id) (c := 0)
      (fun ξ hξ ↦ by simp [mem_sphere_zero_iff_norm.mp (hJsp ξ hξ)])
      (fun ξ₁ h₁ ξ₂ h₂ hne ↦ (hJsep ξ₁ h₁ ξ₂ h₂ hne).trans
        (unitaryOrbitDist_le_norm hF h1 ξ₁ ξ₂))
  have hstep : ∀ (rem : ℕ) (J : Finset (EuclideanSpace ℂ (Fin n))),
      (∀ ξ ∈ J, ξ ∈ Metric.sphere 0 1) →
      (∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ → r ≤ unitaryOrbitDist F hF ξ₁ ξ₂) →
      Bmax - J.card ≤ rem →
      ∃ J' : Finset (EuclideanSpace ℂ (Fin n)),
        (∀ ξ ∈ J', ξ ∈ Metric.sphere 0 1) ∧
        (∀ ξ₁ ∈ J', ∀ ξ₂ ∈ J', ξ₁ ≠ ξ₂ → r ≤ unitaryOrbitDist F hF ξ₁ ξ₂) ∧
        ∀ ζ ∈ Metric.sphere 0 1, ∃ ξ ∈ J', unitaryOrbitDist F hF ζ ξ < r := by
    intro rem
    induction rem with
    | zero =>
      intro J hJsp hJsep hrem
      by_cases hcov : ∀ ζ ∈ Metric.sphere 0 1, ∃ ξ ∈ J, unitaryOrbitDist F hF ζ ξ < r
      · exact ⟨J, hJsp, hJsep, hcov⟩
      · push Not at hcov
        obtain ⟨ζ, hζ_sp, hζ_far⟩ := hcov
        have hζ_notMem : ζ ∉ J := fun hmem ↦ by
          have := hζ_far ζ hmem
          rw [unitaryOrbitDist_self hF h1 ζ] at this
          linarith
        have hJ'_sp : ∀ ξ ∈ insert ζ J, ξ ∈ Metric.sphere 0 1 := by
          intro ξ hξ
          rcases Finset.mem_insert.mp hξ with rfl | hξJ
          · exact hζ_sp
          · exact hJsp ξ hξJ
        have hJ'_sep : ∀ ξ₁ ∈ insert ζ J, ∀ ξ₂ ∈ insert ζ J,
            ξ₁ ≠ ξ₂ → r ≤ unitaryOrbitDist F hF ξ₁ ξ₂ := by
          intro ξ₁ h₁ ξ₂ h₂ hne
          rcases Finset.mem_insert.mp h₁ with rfl | h₁J <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂J
          · exact False.elim (hne rfl)
          · exact hζ_far ξ₂ h₂J
          · rw [unitaryOrbitDist_comm hF hFG]
            exact hζ_far ξ₁ h₁J
          · exact hJsep ξ₁ h₁J ξ₂ h₂J hne
        have hcap := hcard_cap (insert ζ J) hJ'_sp hJ'_sep
        rw [Finset.card_insert_of_notMem hζ_notMem] at hcap
        omega
    | succ rem ih =>
      intro J hJsp hJsep hrem
      by_cases hcov : ∀ ζ ∈ Metric.sphere 0 1, ∃ ξ ∈ J, unitaryOrbitDist F hF ζ ξ < r
      · exact ⟨J, hJsp, hJsep, hcov⟩
      · push Not at hcov
        obtain ⟨ζ, hζ_sp, hζ_far⟩ := hcov
        have hζ_notMem : ζ ∉ J := fun hmem ↦ by
          have := hζ_far ζ hmem
          rw [unitaryOrbitDist_self hF h1 ζ] at this
          linarith
        have hJ'_sp : ∀ ξ ∈ insert ζ J, ξ ∈ Metric.sphere 0 1 := by
          intro ξ hξ
          rcases Finset.mem_insert.mp hξ with rfl | hξJ
          · exact hζ_sp
          · exact hJsp ξ hξJ
        have hJ'_sep : ∀ ξ₁ ∈ insert ζ J, ∀ ξ₂ ∈ insert ζ J,
            ξ₁ ≠ ξ₂ → r ≤ unitaryOrbitDist F hF ξ₁ ξ₂ := by
          intro ξ₁ h₁ ξ₂ h₂ hne
          rcases Finset.mem_insert.mp h₁ with rfl | h₁J <;>
            rcases Finset.mem_insert.mp h₂ with rfl | h₂J
          · exact False.elim (hne rfl)
          · exact hζ_far ξ₂ h₂J
          · rw [unitaryOrbitDist_comm hF hFG]
            exact hζ_far ξ₁ h₁J
          · exact hJsep ξ₁ h₁J ξ₂ h₂J hne
        have hcap := hcard_cap (insert ζ J) hJ'_sp hJ'_sep
        rw [Finset.card_insert_of_notMem hζ_notMem] at hcap
        exact ih (insert ζ J) hJ'_sp hJ'_sep (by
          rw [Finset.card_insert_of_notMem hζ_notMem]
          omega)
  exact hstep Bmax ∅ (by simp) (by simp) (by simp)

/-- **Scale-independent greedy coloring of `r`-separated orbit nets**: any `r`-separated Finset `J`
can be colored with `K = (8 * n * Λ + 1) ^ (2 * n)` colors so that distinct elements of the same
color have `unitaryOrbitDist` at least `(2 * Λ : ℝ) * r`. -/
theorem exists_orbitSeparated_coloring {n : ℕ} (hn : 1 ≤ n)
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    (hFG : ∀ U, U ∈ F ↔ U ∈ G₀) {r : ℝ} (hr : 0 < r) (Λ : ℕ)
    {J : Finset (EuclideanSpace ℂ (Fin n))}
    (hsep : ∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ → r ≤ unitaryOrbitDist F hF ξ₁ ξ₂) :
    ∃ col : EuclideanSpace ℂ (Fin n) → Fin ((8 * n * Λ + 1) ^ (2 * n)),
      ∀ ξ₁ ∈ J, ∀ ξ₂ ∈ J, ξ₁ ≠ ξ₂ → col ξ₁ = col ξ₂ →
        (2 * (Λ : ℝ)) * r ≤ unitaryOrbitDist F hF ξ₁ ξ₂ := by
  classical
  have h1 : (1 : Matrix.unitaryGroup (Fin n) ℂ) ∈ F := (hFG _).mpr G₀.one_mem
  let K : ℕ := (8 * n * Λ + 1) ^ (2 * n)
  have hK_pos : 1 ≤ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨fun _ ↦ ⟨0, hK_pos⟩, by simp⟩
  | @insert a J' ha ih =>
    have hsep' : ∀ ξ₁ ∈ J', ∀ ξ₂ ∈ J', ξ₁ ≠ ξ₂ → r ≤ unitaryOrbitDist F hF ξ₁ ξ₂ :=
      fun ξ₁ h₁ ξ₂ h₂ ↦ hsep ξ₁ (Finset.mem_insert_of_mem h₁) ξ₂ (Finset.mem_insert_of_mem h₂)
    obtain ⟨col', hcol'⟩ := ih hsep'
    let Nbr : Finset (EuclideanSpace ℂ (Fin n)) :=
      J'.filter fun b ↦ unitaryOrbitDist F hF a b < (2 * (Λ : ℝ)) * r
    have hSub : insert a Nbr ⊆ insert a J' :=
      Finset.insert_subset_insert a (Finset.filter_subset _ J')
    have hBall : ∀ b ∈ insert a Nbr, unitaryOrbitDist F hF a b ≤ ((2 * Λ : ℕ) : ℝ) * r := by
      intro b hb
      rcases Finset.mem_insert.mp hb with hba | hbN
      · rw [hba, unitaryOrbitDist_self hF h1 a]
        positivity
      · have hlt := (Finset.mem_filter.mp hbN).2
        push_cast
        exact hlt.le
    have hcard_ins := card_orbitBall_le hn hF hFG hr (2 * Λ) hsep a hSub hBall
    have hNbr_notMem : a ∉ Nbr := fun hmem ↦ ha (Finset.mem_filter.mp hmem).1
    have hNbr_lt : Nbr.card < K := by
      rw [Finset.card_insert_of_notMem hNbr_notMem] at hcard_ins
      have heqK : (4 * n * (2 * Λ) + 1) ^ (2 * n) = K := by
        dsimp [K]
        ring_nf
      rw [heqK] at hcard_ins
      omega
    have himg_lt : (Nbr.image col').card < (Finset.univ : Finset (Fin K)).card := by
      calc
        (Nbr.image col').card ≤ Nbr.card := Finset.card_image_le
        _ < K := hNbr_lt
        _ = (Finset.univ : Finset (Fin K)).card := by simp
    have hex_col : ∃ c₀ : Fin K, c₀ ∉ Nbr.image col' := by
      by_contra! hall
      have heq := Finset.eq_univ_of_forall hall
      rw [heq] at himg_lt
      exact lt_irrefl _ himg_lt
    obtain ⟨c₀, hc₀⟩ := hex_col
    refine ⟨fun x ↦ if x = a then c₀ else col' x, ?_⟩
    intro ξ₁ h₁ ξ₂ h₂ hne hceq
    rcases Finset.mem_insert.mp h₁ with rfl | h₁J <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂J
    · exact False.elim (hne rfl)
    · simp only [↓reduceIte, hne.symm] at hceq
      by_contra! hlt
      exact hc₀ (Finset.mem_image.mpr ⟨ξ₂, Finset.mem_filter.mpr ⟨h₂J, hlt⟩, hceq.symm⟩)
    · simp only [hne, ↓reduceIte] at hceq
      rw [unitaryOrbitDist_comm hF hFG]
      by_contra! hlt
      exact hc₀ (Finset.mem_image.mpr ⟨ξ₁, Finset.mem_filter.mpr ⟨h₁J, hlt⟩, hceq⟩)
    · have h₁a : ξ₁ ≠ a := fun h ↦ ha (h ▸ h₁J)
      have h₂a : ξ₂ ≠ a := fun h ↦ ha (h ▸ h₂J)
      simp only [h₁a, h₂a, ↓reduceIte] at hceq
      exact hcol' ξ₁ h₁J ξ₂ h₂J hne hceq

end NetPackingAndColoring

/-! ### 3. Orthogonal linear isometric embeddings -/

section OrthogonalIsometry

private noncomputable def euclideanCastLEIsometry {a b : ℕ} (hab : a ≤ b) :
    EuclideanSpace ℂ (Fin a) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin b) where
  toFun v := WithLp.toLp 2 fun j : Fin b ↦ if hj : j.1 < a then v ⟨j.1, hj⟩ else 0
  map_add' x y := by
    ext j
    change (if hj : j.1 < a then (x + y) ⟨j.1, hj⟩ else 0) =
      (if hj : j.1 < a then x ⟨j.1, hj⟩ else 0) + (if hj : j.1 < a then y ⟨j.1, hj⟩ else 0)
    split_ifs <;> simp
  map_smul' c x := by
    ext j
    change (if hj : j.1 < a then (c • x) ⟨j.1, hj⟩ else 0) =
      c * (if hj : j.1 < a then x ⟨j.1, hj⟩ else 0)
    split_ifs <;> simp
  norm_map' v := by
    dsimp only
    let u : EuclideanSpace ℂ (Fin b) :=
      WithLp.toLp 2 fun j : Fin b ↦ if hj : j.1 < a then v ⟨j.1, hj⟩ else 0
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq v]
      let emb : Fin a ↪ Fin b := Fin.castLEEmb hab
      have hmap : ∑ i : Fin a, ‖v i‖ ^ 2 = ∑ j ∈ Finset.univ.map emb, ‖u j‖ ^ 2 := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [u, emb]
      rw [hmap]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
      have hnotlt : ¬ j.1 < a := by
        intro hlt
        exact hj_not (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [u, hnotlt]
    change ‖u‖ = ‖v‖
    nlinarith [norm_nonneg u, norm_nonneg v]

/-- For every `m : ℕ` and every `w : EuclideanSpace ℂ (Fin (m + 1))`, there exists a `ℂ`-linear
isometric embedding `ι : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1))` such that
`inner ℂ w (ι v) = 0` for all `v`. -/
theorem exists_linearIsometry_orthogonal_single (m : ℕ)
    (w : EuclideanSpace ℂ (Fin (m + 1))) :
    ∃ ι : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)),
      ∀ v : EuclideanSpace ℂ (Fin m), inner ℂ w (ι v) = 0 := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin (m + 1))) := Submodule.span ℂ {w}
  have hW_le : Module.finrank ℂ W ≤ 1 := by
    simpa using finrank_span_le_card ({w} : Set (EuclideanSpace ℂ (Fin (m + 1))))
  have hsum : Module.finrank ℂ W + Module.finrank ℂ ↥Wᗮ = m + 1 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal W
  have hmd : m ≤ Module.finrank ℂ ↥Wᗮ := by omega
  let b := stdOrthonormalBasis ℂ ↥Wᗮ
  let ι : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)) :=
    (Wᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry).comp (euclideanCastLEIsometry hmd)
  refine ⟨ι, fun v ↦ ?_⟩
  let u : ↥Wᗮ := b.repr.symm (euclideanCastLEIsometry hmd v)
  have hu : (ι v : EuclideanSpace ℂ (Fin (m + 1))) = u.1 := rfl
  rw [hu]
  exact inner_eq_zero_symm.mp
    ((W.mem_orthogonal' u.1).mp u.2 w (Submodule.subset_span (Set.mem_singleton w)))

end OrthogonalIsometry

/-! ### 4. `G₀`-invariant vector-valued polynomial peak maps -/

section OrbitPeakMaps

private noncomputable def halfInnerPow {n : ℕ} (ζ : EuclideanSpace ℂ (Fin n))
    (U : Matrix.unitaryGroup (Fin n) ℂ) (E : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ((1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) / 2) ^ E

private noncomputable def orbitPeakPoly {n : ℕ} (F : Finset (Matrix.unitaryGroup (Fin n) ℂ))
    (ζ : EuclideanSpace ℂ (Fin n)) (E : ℕ) (z : EuclideanSpace ℂ (Fin n)) : Polynomial ℂ :=
  ∏ U ∈ F, (Polynomial.X - Polynomial.C (halfInnerPow ζ U E z))

/-- The `G₀`-invariant vector-valued polynomial peak map
`EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin F.card)` whose `j`-th coordinate is the degree-`j`
coefficient of $\prod_{U \in F} \bigl(T - (\frac{1 + \langle \zeta, U z \rangle}{2})^E\bigr)$. -/
noncomputable def unitaryOrbitPeakMap {n : ℕ} (F : Finset (Matrix.unitaryGroup (Fin n) ℂ))
    (ζ : EuclideanSpace ℂ (Fin n)) (E : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin F.card) :=
  WithLp.toLp 2 fun j : Fin F.card ↦ (orbitPeakPoly F ζ E z).coeff j.1

theorem unitaryOrbitPeakMap_def {n : ℕ} (F : Finset (Matrix.unitaryGroup (Fin n) ℂ))
    (ζ : EuclideanSpace ℂ (Fin n)) (E : ℕ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin F.card) :
    unitaryOrbitPeakMap F ζ E z j =
      (∏ U ∈ F,
        (Polynomial.X -
          Polynomial.C
            (((1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) / 2) ^ E))).coeff j.1 := by
  rfl

private lemma differentiable_coeff_prod_X_sub_C {α E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℂ E'] (S : Finset α) (q : α → E' → ℂ)
    (hq : ∀ a ∈ S, Differentiable ℂ (q a)) :
    ∀ d : ℕ, Differentiable ℂ
      (fun z ↦ (∏ a ∈ S, (Polynomial.X - Polynomial.C (q a z))).coeff d) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro d
    simpa only [Finset.prod_empty] using
      differentiable_const ((1 : Polynomial ℂ).coeff d)
  | @insert a S' ha ih =>
    intro d
    have hqa : Differentiable ℂ (q a) := hq a (Finset.mem_insert_self a S')
    have ih' := ih (fun b hb ↦ hq b (Finset.mem_insert_of_mem hb))
    rcases d with _ | d
    · have heq : (fun z ↦ (∏ b ∈ insert a S', (Polynomial.X - Polynomial.C (q b z))).coeff 0) =
          fun z ↦ -q a z * (∏ b ∈ S', (Polynomial.X - Polynomial.C (q b z))).coeff 0 := by
        ext z
        rw [Finset.prod_insert ha, sub_mul]
        simp
      rw [heq]
      exact hqa.neg.mul (ih' 0)
    · have heq :
          (fun z ↦ (∏ b ∈ insert a S', (Polynomial.X - Polynomial.C (q b z))).coeff (d + 1)) =
            fun z ↦ (∏ b ∈ S', (Polynomial.X - Polynomial.C (q b z))).coeff d -
              q a z * (∏ b ∈ S', (Polynomial.X - Polynomial.C (q b z))).coeff (d + 1) := by
        ext z
        rw [Finset.prod_insert ha, Polynomial.coeff_X_sub_C_mul]
      rw [heq]
      exact (ih' d).sub (hqa.mul (ih' (d + 1)))

/-- `unitaryOrbitPeakMap F ζ E` is complex differentiable everywhere on
`EuclideanSpace ℂ (Fin n)`. -/
theorem differentiable_unitaryOrbitPeakMap {n : ℕ} (F : Finset (Matrix.unitaryGroup (Fin n) ℂ))
    (ζ : EuclideanSpace ℂ (Fin n)) (E : ℕ) :
    Differentiable ℂ (unitaryOrbitPeakMap F ζ E) := by
  refine (differentiable_piLp 2).mpr fun j ↦ ?_
  refine differentiable_coeff_prod_X_sub_C F (fun U z ↦ halfInnerPow ζ U E z) (fun U _ ↦ ?_) j.1
  have hlin : Differentiable ℂ (fun z ↦ inner ℂ ζ (unitaryLinearIsometryEquiv U z)) :=
    (innerSL ℂ ζ).differentiable.comp (unitaryLinearIsometryEquiv U).differentiable
  have heq : (fun z ↦ halfInnerPow ζ U E z) =
      fun z ↦ ((1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) * (2⁻¹ : ℂ)) ^ E := by
    ext z
    simp [halfInnerPow, div_eq_mul_inv]
  rw [heq]
  exact (((differentiable_const (1 : ℂ)).add hlin).mul_const (2⁻¹ : ℂ)).pow E

/-- `unitaryOrbitPeakMap F ζ E` is invariant under every `V ∈ G₀` when `F` is the underlying
Finset of `G₀`. -/
theorem unitaryOrbitPeakMap_unitary_invariant {n : ℕ}
    {G₀ : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hFG : ∀ U, U ∈ F ↔ U ∈ G₀)
    (ζ : EuclideanSpace ℂ (Fin n)) (E : ℕ) {V : Matrix.unitaryGroup (Fin n) ℂ} (hV : V ∈ G₀)
    (z : EuclideanSpace ℂ (Fin n)) :
    unitaryOrbitPeakMap F ζ E (unitaryLinearIsometryEquiv V z) =
      unitaryOrbitPeakMap F ζ E z := by
  have hpoly : orbitPeakPoly F ζ E (unitaryLinearIsometryEquiv V z) = orbitPeakPoly F ζ E z := by
    dsimp only [orbitPeakPoly, halfInnerPow]
    refine Finset.prod_bij (fun U _ ↦ U * V) ?_ ?_ ?_ ?_
    · intro U hUF
      exact (hFG _).mpr (G₀.mul_mem ((hFG _).mp hUF) hV)
    · intro U₁ _ U₂ _ hmul
      exact mul_right_cancel hmul
    · intro W hWF
      refine ⟨W * V⁻¹, (hFG _).mpr (G₀.mul_mem ((hFG _).mp hWF) (G₀.inv_mem hV)), ?_⟩
      group
    · intro U _
      rw [unitaryLinearIsometryEquiv_mul_apply]
  ext j
  change (orbitPeakPoly F ζ E (unitaryLinearIsometryEquiv V z)).coeff j.1 =
    (orbitPeakPoly F ζ E z).coeff j.1
  rw [hpoly]

private lemma norm_halfInner_sq_le {n : ℕ} {ζ w : EuclideanSpace ℂ (Fin n)}
    (hζ : ζ ∈ Metric.sphere 0 1) (hw : w ∈ Metric.closedBall 0 1) :
    ‖(1 + inner ℂ ζ w) / 2‖ ^ 2 ≤ 1 - ‖w - ζ‖ ^ 2 / 4 := by
  rw [mem_sphere_zero_iff_norm] at hζ
  rw [mem_closedBall_zero_iff] at hw
  let c : ℂ := inner ℂ ζ w
  have hc_norm : ‖c‖ ≤ ‖w‖ := by
    calc
      ‖inner ℂ ζ w‖ ≤ ‖ζ‖ * ‖w‖ := norm_inner_le_norm ζ w
      _ = ‖w‖ := by rw [hζ, one_mul]
  have hc_sq : c.re ^ 2 + c.im ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg c, norm_nonneg w]
  have hsub_sq : ‖w - ζ‖ ^ 2 = 1 - 2 * c.re + ‖w‖ ^ 2 := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hζ]
    simp [c]
  have h1_sq : ‖1 + c‖ ^ 2 = 1 + 2 * c.re + (c.re ^ 2 + c.im ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have hdiv : ‖(1 + c) / 2‖ ^ 2 = ‖1 + c‖ ^ 2 / 4 := by
    rw [norm_div, Complex.norm_ofNat]
    ring
  rw [hdiv]
  nlinarith [norm_nonneg w]

private lemma le_norm_halfInner_of_sphere {n : ℕ} {ζ w : EuclideanSpace ℂ (Fin n)}
    (hζ : ζ ∈ Metric.sphere 0 1) (hw : w ∈ Metric.sphere 0 1) :
    1 - ‖w - ζ‖ ^ 2 / 4 ≤ ‖(1 + inner ℂ ζ w) / 2‖ := by
  rw [mem_sphere_zero_iff_norm] at hζ hw
  have hsub_sq : ‖w - ζ‖ ^ 2 = 2 - 2 * (inner ℂ ζ w).re := by
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hζ, hw]
    ring_nf
    rfl
  have hre : ((1 + inner ℂ ζ w) / 2).re = 1 - ‖w - ζ‖ ^ 2 / 4 := by
    simp only [div_eq_mul_inv, Complex.mul_re, Complex.add_re, Complex.one_re]
    norm_num
    linarith
  rw [← hre]
  exact Complex.re_le_norm _

private lemma sum_norm_coeff_prod_X_sub_C_le {α : Type*} (S : Finset α) (x : α → ℂ)
    {ρ : ℝ} (hx1 : ∀ a ∈ S, ‖x a‖ ≤ 1) (hxρ : ∀ a ∈ S, ‖x a‖ ≤ ρ) :
    ∑ d ∈ Finset.range S.card,
      ‖(∏ a ∈ S, (Polynomial.X - Polynomial.C (x a))).coeff d‖ ≤
        ((2 : ℝ) ^ S.card - 1) * ρ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    let P : Polynomial ℂ := ∏ b ∈ S', (Polynomial.X - Polynomial.C (x b))
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic S' _ fun b _ ↦ Polynomial.monic_X_sub_C (x b)
    have hP_deg : P.natDegree = S'.card := by
      rw [Polynomial.natDegree_prod_of_monic S' _ fun b _ ↦ Polynomial.monic_X_sub_C (x b)]
      simp
    have hP_top : P.coeff S'.card = 1 := hP_deg ▸ hP_monic.coeff_natDegree
    have hxa1 : ‖x a‖ ≤ 1 := hx1 a (Finset.mem_insert_self a S')
    have hxaρ : ‖x a‖ ≤ ρ := hxρ a (Finset.mem_insert_self a S')
    have ih' := ih (fun b hb ↦ hx1 b (Finset.mem_insert_of_mem hb))
      (fun b hb ↦ hxρ b (Finset.mem_insert_of_mem hb))
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
    have hshift :
        ∑ d ∈ Finset.range (S'.card + 1), ‖((Polynomial.X - Polynomial.C (x a)) * P).coeff d‖ ≤
          (∑ d ∈ Finset.range S'.card, ‖P.coeff d‖) + ‖x a‖ * (∑ d ∈ Finset.range S'.card,
            ‖P.coeff d‖) + ‖x a‖ := by
      rw [Finset.sum_range_succ']
      have h0 : ‖((Polynomial.X - Polynomial.C (x a)) * P).coeff 0‖ = ‖x a‖ * ‖P.coeff 0‖ := by
        have h0_eq : ((Polynomial.X - Polynomial.C (x a)) * P).coeff 0 = -x a * P.coeff 0 := by
          rw [sub_mul]
          simp
        rw [h0_eq, norm_mul, norm_neg]
      have hsucc : ∀ k ∈ Finset.range S'.card,
          ‖((Polynomial.X - Polynomial.C (x a)) * P).coeff (k + 1)‖ ≤
            ‖P.coeff k‖ + ‖x a‖ * ‖P.coeff (k + 1)‖ := fun k _ ↦ by
        rw [Polynomial.coeff_X_sub_C_mul]
        exact (norm_sub_le _ _).trans (by rw [norm_mul])
      have hsum_eq :
          (∑ k ∈ Finset.range S'.card, ‖P.coeff (k + 1)‖) + ‖P.coeff 0‖ =
            (∑ d ∈ Finset.range S'.card, ‖P.coeff d‖) + ‖P.coeff S'.card‖ :=
        (Finset.sum_range_succ' (fun d ↦ ‖P.coeff d‖) S'.card).symm.trans
          (Finset.sum_range_succ (fun d ↦ ‖P.coeff d‖) S'.card)
      calc
        (∑ k ∈ Finset.range S'.card, ‖((Polynomial.X - Polynomial.C (x a)) * P).coeff (k + 1)‖) +
            ‖((Polynomial.X - Polynomial.C (x a)) * P).coeff 0‖
          ≤ (∑ k ∈ Finset.range S'.card, (‖P.coeff k‖ + ‖x a‖ * ‖P.coeff (k + 1)‖)) +
              ‖x a‖ * ‖P.coeff 0‖ :=
            add_le_add (Finset.sum_le_sum hsucc) (le_of_eq h0)
        _ = (∑ k ∈ Finset.range S'.card, ‖P.coeff k‖) +
              ‖x a‖ * ((∑ k ∈ Finset.range S'.card, ‖P.coeff (k + 1)‖) + ‖P.coeff 0‖) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
        _ = (∑ k ∈ Finset.range S'.card, ‖P.coeff k‖) +
              ‖x a‖ * ((∑ d ∈ Finset.range S'.card, ‖P.coeff d‖) + ‖P.coeff S'.card‖) := by
            rw [hsum_eq]
        _ = (∑ d ∈ Finset.range S'.card, ‖P.coeff d‖) +
              ‖x a‖ * (∑ d ∈ Finset.range S'.card, ‖P.coeff d‖) + ‖x a‖ := by
            rw [hP_top, norm_one]
            ring
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.range S'.card, ‖P.coeff d‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc
      ∑ d ∈ Finset.range (S'.card + 1), ‖((Polynomial.X - Polynomial.C (x a)) * P).coeff d‖
        ≤ (1 + ‖x a‖) * (∑ d ∈ Finset.range S'.card, ‖P.coeff d‖) + ‖x a‖ := by linarith
      _ ≤ 2 * (((2 : ℝ) ^ S'.card - 1) * ρ) + ρ := by nlinarith
      _ = ((2 : ℝ) ^ (S'.card + 1) - 1) * ρ := by ring

private lemma norm_euclidean_le_sum_norm {m : ℕ} (v : EuclideanSpace ℂ (Fin m)) :
    ‖v‖ ≤ ∑ j : Fin m, ‖v j‖ := by
  have hsum_nn : 0 ≤ ∑ j : Fin m, ‖v j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hsq : ‖v‖ ^ 2 ≤ (∑ j : Fin m, ‖v j‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Fin m, ‖v j‖ ^ 2
        ≤ ∑ j : Fin m, ‖v j‖ * (∑ k : Fin m, ‖v k‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun k _ ↦ norm_nonneg (v k)) (Finset.mem_univ j))
            (norm_nonneg (v j))
      _ = (∑ j : Fin m, ‖v j‖) ^ 2 := by rw [← Finset.sum_mul, sq]
  nlinarith [norm_nonneg v]

/-- **Global upper bound**: for `ζ ∈ Metric.sphere 0 1` and `z ∈ Metric.closedBall 0 1`,
`‖unitaryOrbitPeakMap F ζ E z‖ ≤ 2 ^ F.card`. -/
theorem norm_unitaryOrbitPeakMap_le {n : ℕ} (F : Finset (Matrix.unitaryGroup (Fin n) ℂ))
    {ζ : EuclideanSpace ℂ (Fin n)} (hζ : ζ ∈ Metric.sphere 0 1) (E : ℕ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.closedBall 0 1) :
    ‖unitaryOrbitPeakMap F ζ E z‖ ≤ (2 : ℝ) ^ F.card := by
  have hx1 : ∀ U ∈ F, ‖halfInnerPow ζ U E z‖ ≤ 1 := fun U _ ↦ by
    have hUz : unitaryLinearIsometryEquiv U z ∈ Metric.closedBall 0 1 :=
      mapsTo_unitaryLinearIsometryEquiv_closedBall U hz
    have hsq := norm_halfInner_sq_le hζ hUz
    have hle1 : ‖(1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) / 2‖ ≤ 1 := by
      have _hsub_nn : 0 ≤ ‖unitaryLinearIsometryEquiv U z - ζ‖ ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg ((1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) / 2)]
    rw [halfInnerPow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hle1
  calc
    ‖unitaryOrbitPeakMap F ζ E z‖
      ≤ ∑ j : Fin F.card, ‖unitaryOrbitPeakMap F ζ E z j‖ := norm_euclidean_le_sum_norm _
    _ = ∑ d ∈ Finset.range F.card, ‖(orbitPeakPoly F ζ E z).coeff d‖ :=
        Fin.sum_univ_eq_sum_range (fun d ↦ ‖(orbitPeakPoly F ζ E z).coeff d‖) F.card
    _ ≤ ((2 : ℝ) ^ F.card - 1) * 1 := sum_norm_coeff_prod_X_sub_C_le F _ hx1 hx1
    _ ≤ (2 : ℝ) ^ F.card := by linarith

/-- **Near-orbit lower bound**: for `ζ, z ∈ Metric.sphere 0 1`, `1 ≤ p`, `1 ≤ N`, and
`unitaryOrbitDist F hF z ζ ≤ 1 / √(8 p N)`, the peak map with exponent `2 * p * N` satisfies
`1 / (F.card * 2 ^ F.card) ≤ ‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖`. -/
theorem le_norm_unitaryOrbitPeakMap_of_orbitDist_le {n : ℕ}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    {ζ z : EuclideanSpace ℂ (Fin n)} (hζ : ζ ∈ Metric.sphere 0 1) (hz : z ∈ Metric.sphere 0 1)
    {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N)
    (hdist : unitaryOrbitDist F hF z ζ ≤ 1 / Real.sqrt (8 * (p : ℝ) * (N : ℝ))) :
    1 / ((F.card : ℝ) * (2 : ℝ) ^ F.card) ≤ ‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖ := by
  obtain ⟨U₀, hU₀, hEq⟩ := exists_mem_eq_unitaryOrbitDist hF z ζ
  have hU₀z : unitaryLinearIsometryEquiv U₀ z ∈ Metric.sphere 0 1 :=
    mapsTo_unitaryLinearIsometryEquiv_sphere U₀ hz
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden_pos : 0 < 8 * (p : ℝ) * (N : ℝ) := by positivity
  have hdist_sq : ‖unitaryLinearIsometryEquiv U₀ z - ζ‖ ^ 2 ≤ 1 / (8 * (p : ℝ) * (N : ℝ)) := by
    have hle : ‖unitaryLinearIsometryEquiv U₀ z - ζ‖ ≤ 1 / Real.sqrt (8 * (p : ℝ) * (N : ℝ)) :=
      hEq.trans_le hdist
    calc
      ‖unitaryLinearIsometryEquiv U₀ z - ζ‖ ^ 2
        ≤ (1 / Real.sqrt (8 * (p : ℝ) * (N : ℝ))) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (unitaryLinearIsometryEquiv U₀ z - ζ)]) hle
      _ = 1 / (8 * (p : ℝ) * (N : ℝ)) := by
          rw [div_pow, one_pow, Real.sq_sqrt hden_pos.le]
  let w₀ : ℂ := halfInnerPow ζ U₀ (2 * p * N) z
  have hw₀_ge : 1 / 2 ≤ ‖w₀‖ := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h32_ge1 : (1 : ℝ) ≤ 32 * (p : ℝ) * (N : ℝ) := by nlinarith
    have hfrac_le1 : 1 / (32 * (p : ℝ) * (N : ℝ)) ≤ 1 :=
      div_le_one_of_le₀ h32_ge1 (by positivity)
    have hdiv4 : ‖unitaryLinearIsometryEquiv U₀ z - ζ‖ ^ 2 / 4 ≤
        1 / (32 * (p : ℝ) * (N : ℝ)) := by
      calc
        ‖unitaryLinearIsometryEquiv U₀ z - ζ‖ ^ 2 / 4
          ≤ (1 / (8 * (p : ℝ) * (N : ℝ))) / 4 := by linarith
        _ = 1 / (32 * (p : ℝ) * (N : ℝ)) := by ring
    have hbase := le_norm_halfInner_of_sphere hζ hU₀z
    have hbase_ge : 1 - 1 / (32 * (p : ℝ) * (N : ℝ)) ≤
        ‖(1 + inner ℂ ζ (unitaryLinearIsometryEquiv U₀ z)) / 2‖ := by linarith
    have ha_ge : (-2 : ℝ) ≤ -(1 / (32 * (p : ℝ) * (N : ℝ))) := by linarith
    have hbern := one_add_mul_le_pow ha_ge (2 * p * N)
    have hnn : 0 ≤ 1 - 1 / (32 * (p : ℝ) * (N : ℝ)) := by linarith
    calc
      (1 / 2 : ℝ) ≤ 1 - ((2 * p * N : ℕ) : ℝ) * (1 / (32 * (p : ℝ) * (N : ℝ))) := by
        push_cast
        field_simp [hp_pos.ne', hN_pos.ne']
        norm_num
      _ ≤ (1 + -(1 / (32 * (p : ℝ) * (N : ℝ)))) ^ (2 * p * N) := by linarith
      _ = (1 - 1 / (32 * (p : ℝ) * (N : ℝ))) ^ (2 * p * N) := by ring_nf
      _ ≤ ‖(1 + inner ℂ ζ (unitaryLinearIsometryEquiv U₀ z)) / 2‖ ^ (2 * p * N) :=
        pow_le_pow_left₀ hnn hbase_ge _
      _ = ‖w₀‖ := by rw [← norm_pow]; rfl
  have hw₀_le : ‖w₀‖ ≤ 1 := by
    have hsq := norm_halfInner_sq_le hζ (sphere_subset_closedBall hU₀z)
    have h1 : ‖(1 + inner ℂ ζ (unitaryLinearIsometryEquiv U₀ z)) / 2‖ ≤ 1 := by
      nlinarith [sq_nonneg ‖unitaryLinearIsometryEquiv U₀ z - ζ‖,
        norm_nonneg ((1 + inner ℂ ζ (unitaryLinearIsometryEquiv U₀ z)) / 2)]
    rw [show w₀ = ((1 + inner ℂ ζ (unitaryLinearIsometryEquiv U₀ z)) / 2) ^ (2 * p * N) from rfl,
      norm_pow]
    exact pow_le_one₀ (norm_nonneg _) h1
  let P : Polynomial ℂ := orbitPeakPoly F ζ (2 * p * N) z
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic F _ fun U _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = F.card := by
    dsimp only [P, orbitPeakPoly]
    rw [Polynomial.natDegree_prod_of_monic F _ fun U _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hev0 : Polynomial.eval w₀ P = 0 := by
    dsimp [P, orbitPeakPoly]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hU₀ (by simp [w₀])
  have hP_top : P.coeff F.card = 1 := hP_deg ▸ hP_monic.coeff_natDegree
  have hev_expand : Polynomial.eval w₀ P =
      w₀ ^ F.card + ∑ j : Fin F.card, P.coeff j.1 * w₀ ^ j.1 := by
    rw [Polynomial.eval_eq_sum_range, hP_deg, Finset.sum_range_succ, hP_top, one_mul, add_comm,
      ← Fin.sum_univ_eq_sum_range (fun d ↦ P.coeff d * w₀ ^ d) F.card]
  have hw₀_eq : w₀ ^ F.card = -(∑ j : Fin F.card, P.coeff j.1 * w₀ ^ j.1) := by
    linear_combination hev0 - hev_expand
  have hpow_le_sum :
      (1 / 2 : ℝ) ^ F.card ≤ (F.card : ℝ) * ‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖ := by
    calc
      (1 / 2 : ℝ) ^ F.card ≤ ‖w₀‖ ^ F.card := pow_le_pow_left₀ (by positivity) hw₀_ge _
      _ = ‖w₀ ^ F.card‖ := (norm_pow w₀ F.card).symm
      _ = ‖∑ j : Fin F.card, P.coeff j.1 * w₀ ^ j.1‖ := by rw [hw₀_eq, norm_neg]
      _ ≤ ∑ j : Fin F.card, ‖P.coeff j.1 * w₀ ^ j.1‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin F.card, ‖unitaryOrbitPeakMap F ζ (2 * p * N) z j‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw₀_le)
      _ ≤ ∑ _j : Fin F.card, ‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖ :=
          Finset.sum_le_sum fun j _ ↦ norm_coord_le_norm _ j
      _ = (F.card : ℝ) * ‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖ := by simp
  have _hcard_pos : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hF
  have hden2_pos : 0 < (F.card : ℝ) * (2 : ℝ) ^ F.card := by positivity
  rw [div_le_iff₀ hden2_pos]
  calc
    (1 : ℝ) = (2 : ℝ) ^ F.card * (1 / 2 : ℝ) ^ F.card := by
      rw [← mul_pow]
      norm_num
    _ ≤ (2 : ℝ) ^ F.card * ((F.card : ℝ) * ‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖) :=
      mul_le_mul_of_nonneg_left hpow_le_sum (by positivity)
    _ = ‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖ * ((F.card : ℝ) * (2 : ℝ) ^ F.card) := by ring

private lemma one_sub_pow_le_inv_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    (1 - x) ^ N ≤ 1 / ((N : ℝ) * x) := by
  have hNx_pos : 0 < (N : ℝ) * x := mul_pos (by exact_mod_cast hN) hx0
  rw [le_div_iff₀ hNx_pos]
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · rw [sub_self, zero_pow (Nat.ne_of_gt hN), zero_mul]
    exact zero_le_one
  · have h1x_pos : 0 < 1 - x := sub_pos.mpr hlt
    have hbern : (N : ℝ) * x ≤ (1 + x / (1 - x)) ^ N := by
      have ha : (-2 : ℝ) ≤ x / (1 - x) := by
        have : 0 ≤ x / (1 - x) := div_nonneg hx0.le h1x_pos.le
        linarith
      have h1 := one_add_mul_le_pow ha N
      have hx_le : x ≤ x / (1 - x) := le_div_self hx0.le h1x_pos (by linarith)
      have hmul_le : (N : ℝ) * x ≤ (N : ℝ) * (x / (1 - x)) :=
        mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg N)
      linarith
    have hprod1 : (1 - x) * (1 + x / (1 - x)) = 1 := by
      field_simp [h1x_pos.ne']
      ring
    calc
      (1 - x) ^ N * ((N : ℝ) * x)
        ≤ (1 - x) ^ N * (1 + x / (1 - x)) ^ N :=
          mul_le_mul_of_nonneg_left hbern (pow_nonneg h1x_pos.le N)
      _ = ((1 - x) * (1 + x / (1 - x))) ^ N := (mul_pow _ _ N).symm
      _ = 1 := by rw [hprod1, one_pow]

/-- **Far-orbit polynomial decay**: for `ζ ∈ Metric.sphere 0 1`, `z ∈ Metric.closedBall 0 1`,
`1 ≤ p`, `1 ≤ N`, `1 ≤ k`, and `(k : ℝ) / √(8 p N) ≤ unitaryOrbitDist F hF z ζ`,
`‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖ ≤ 2 ^ F.card * (32 * p / k ^ 2) ^ p`. -/
theorem norm_unitaryOrbitPeakMap_le_of_le_orbitDist {n : ℕ}
    {F : Finset (Matrix.unitaryGroup (Fin n) ℂ)} (hF : F.Nonempty)
    {ζ z : EuclideanSpace ℂ (Fin n)} (hζ : ζ ∈ Metric.sphere 0 1) (hz : z ∈ Metric.closedBall 0 1)
    {p N k : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hdist : (k : ℝ) / Real.sqrt (8 * (p : ℝ) * (N : ℝ)) ≤ unitaryOrbitDist F hF z ζ) :
    ‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖ ≤
      (2 : ℝ) ^ F.card * (32 * (p : ℝ) / (k : ℝ) ^ 2) ^ p := by
  let ρ : ℝ := (32 * (p : ℝ) / (k : ℝ) ^ 2) ^ p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden_pos : 0 < 8 * (p : ℝ) * (N : ℝ) := by positivity
  have hx1 : ∀ U ∈ F, ‖halfInnerPow ζ U (2 * p * N) z‖ ≤ 1 := fun U _ ↦ by
    have hUz : unitaryLinearIsometryEquiv U z ∈ Metric.closedBall 0 1 :=
      mapsTo_unitaryLinearIsometryEquiv_closedBall U hz
    have hsq := norm_halfInner_sq_le hζ hUz
    have hle1 : ‖(1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) / 2‖ ≤ 1 := by
      nlinarith [sq_nonneg ‖unitaryLinearIsometryEquiv U z - ζ‖,
        norm_nonneg ((1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) / 2)]
    rw [halfInnerPow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hle1
  have hxρ : ∀ U ∈ F, ‖halfInnerPow ζ U (2 * p * N) z‖ ≤ ρ := fun U hUF ↦ by
    have hUz : unitaryLinearIsometryEquiv U z ∈ Metric.closedBall 0 1 :=
      mapsTo_unitaryLinearIsometryEquiv_closedBall U hz
    have hdistU : (k : ℝ) / Real.sqrt (8 * (p : ℝ) * (N : ℝ)) ≤
        ‖unitaryLinearIsometryEquiv U z - ζ‖ :=
      hdist.trans (unitaryOrbitDist_le_of_mem hF hUF z ζ)
    have hsq_ge : (k : ℝ) ^ 2 / (8 * (p : ℝ) * (N : ℝ)) ≤
        ‖unitaryLinearIsometryEquiv U z - ζ‖ ^ 2 := by
      calc
        (k : ℝ) ^ 2 / (8 * (p : ℝ) * (N : ℝ))
          = ((k : ℝ) / Real.sqrt (8 * (p : ℝ) * (N : ℝ))) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hden_pos.le]
        _ ≤ ‖unitaryLinearIsometryEquiv U z - ζ‖ ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (unitaryLinearIsometryEquiv U z - ζ),
              (show 0 ≤ (k : ℝ) / Real.sqrt (8 * (p : ℝ) * (N : ℝ)) by positivity)]) hdistU
    let x : ℝ := ‖unitaryLinearIsometryEquiv U z - ζ‖ ^ 2 / 4
    have hx_ge : (k : ℝ) ^ 2 / (32 * (p : ℝ) * (N : ℝ)) ≤ x := by
      calc
        (k : ℝ) ^ 2 / (32 * (p : ℝ) * (N : ℝ))
          = ((k : ℝ) ^ 2 / (8 * (p : ℝ) * (N : ℝ))) / 4 := by ring
        _ ≤ x := by dsimp [x]; linarith
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
    have hsq_le := norm_halfInner_sq_le hζ hUz
    have hx_le1 : x ≤ 1 := by
      have : 0 ≤ ‖(1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) / 2‖ ^ 2 := sq_nonneg _
      dsimp [x]
      linarith
    have hNx_le : 1 / ((N : ℝ) * x) ≤ 32 * (p : ℝ) / (k : ℝ) ^ 2 := by
      have hNx_ge : (k : ℝ) ^ 2 / (32 * (p : ℝ)) ≤ (N : ℝ) * x := by
        calc
          (k : ℝ) ^ 2 / (32 * (p : ℝ)) =
              (N : ℝ) * ((k : ℝ) ^ 2 / (32 * (p : ℝ) * (N : ℝ))) := by
            field_simp [hN_pos.ne']
          _ ≤ (N : ℝ) * x := mul_le_mul_of_nonneg_left hx_ge hN_pos.le
      have h1 : 0 < (k : ℝ) ^ 2 / (32 * (p : ℝ)) := by positivity
      calc
        1 / ((N : ℝ) * x) ≤ 1 / ((k : ℝ) ^ 2 / (32 * (p : ℝ))) :=
          one_div_le_one_div_of_le h1 hNx_ge
        _ = 32 * (p : ℝ) / (k : ℝ) ^ 2 := by field_simp [hk_pos.ne', hp_pos.ne']
    have hpow_rewrite : ‖halfInnerPow ζ U (2 * p * N) z‖ =
        ((‖(1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) / 2‖ ^ 2) ^ N) ^ p := by
      rw [halfInnerPow, norm_pow, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hpow_rewrite]
    have hstep1 : (‖(1 + inner ℂ ζ (unitaryLinearIsometryEquiv U z)) / 2‖ ^ 2) ^ N ≤
        32 * (p : ℝ) / (k : ℝ) ^ 2 :=
      (pow_le_pow_left₀ (sq_nonneg _) hsq_le N).trans
        ((one_sub_pow_le_inv_mul hx_pos hx_le1 hN).trans hNx_le)
    exact pow_le_pow_left₀ (pow_nonneg (sq_nonneg _) N) hstep1 p
  calc
    ‖unitaryOrbitPeakMap F ζ (2 * p * N) z‖
      ≤ ∑ j : Fin F.card, ‖unitaryOrbitPeakMap F ζ (2 * p * N) z j‖ := norm_euclidean_le_sum_norm _
    _ = ∑ d ∈ Finset.range F.card, ‖(orbitPeakPoly F ζ (2 * p * N) z).coeff d‖ :=
        Fin.sum_univ_eq_sum_range (fun d ↦ ‖(orbitPeakPoly F ζ (2 * p * N) z).coeff d‖) F.card
    _ ≤ ((2 : ℝ) ^ F.card - 1) * ρ := sum_norm_coeff_prod_X_sub_C_le F _ hx1 hxρ
    _ ≤ (2 : ℝ) ^ F.card * ρ := by
        have hρ_nn : 0 ≤ ρ := by positivity
        nlinarith

end OrbitPeakMaps

end PaperLib.ProperBallMap
