/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PlanarPolynomial.GlobalEquivalence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Poincaré Sphere, Compactified Vector Fields, and Hyperbolic Sectors at Infinity

Develops the global Poincaré compactification on the unit sphere
`poincareSphere ⊆ EuclideanSpace ℝ (Fin 3)`, hemisphere projections and lifts, integral curves
and equator invariance, hyperbolic sectors at infinite equilibria, and the common-fiber part of
the Hamiltonian separatrix theorem (Braun–Filho–Machado–Sabatini, Proposition 3.6) under standard
Lean axioms:

1. **Poincaré sphere, hemispheres, and compactified vector fields**:
   `Dynamics.poincareSphere`, `Dynamics.poincareNorth`, `Dynamics.poincareSouth`,
   `Dynamics.poincareEquator`, `Dynamics.poincareNorthProj`, `Dynamics.poincareSouthProj`,
   `Dynamics.poincareProjInv`, `Dynamics.poincareNorthLift`, `Dynamics.poincareSouthLift`,
   `Dynamics.homogS2`, `Dynamics.poincareSphereVF`, `Dynamics.hamiltonianSphereDeg`, and
   `Dynamics.hamiltonianSphereVF`.
2. **Integral curves on the Poincaré sphere and Hamiltonian invariance**:
   `Dynamics.IsSphereIntegralCurve`, `Dynamics.isSphereIntegralCurve_poincareEquator_or_disjoint`,
   `Dynamics.eval_poincareSphereVF_hamiltonian_at_equator`,
   `Dynamics.eval_const_along_hamiltonianSphere_integralCurve`, and
   `Dynamics.exists_isSphereIntegralCurve_poincareNorthLift_of_ode`.
3. **Hyperbolic sectors at infinity and common-fiber theorem**:
   `Dynamics.canonicalHyperbolicDomain`, `Dynamics.PoincareHyperbolicSector`,
   `Dynamics.PoincareHyperbolicSector.IsDegenerate`,
   `Dynamics.hamiltonian_sector_edges_not_equator`,
   `Dynamics.hamiltonian_sector_constant_hemisphere_sign`,
   `Dynamics.hamiltonian_nondegenerate_hyperbolic_sector_same_fiber`, and
   `Dynamics.PoincareHyperbolicSector.same_fiber`.

## Main declarations

* `Dynamics.poincareSphere`, `Dynamics.poincareEquator`, `Dynamics.poincareNorth`,
  `Dynamics.poincareSouth`, `Dynamics.poincareNorthProj`, `Dynamics.poincareSouthProj`,
  `Dynamics.poincareProjInv`, `Dynamics.poincareNorthLift`, `Dynamics.poincareSouthLift`,
  `Dynamics.homogS2`, `Dynamics.poincareSphereVF`, `Dynamics.hamiltonianSphereDeg`,
  `Dynamics.hamiltonianSphereVF`.
* `Dynamics.IsSphereIntegralCurve`, `Dynamics.isSphereIntegralCurve_poincareEquator_or_disjoint`,
  `Dynamics.eval_poincareSphereVF_hamiltonian_at_equator`,
  `Dynamics.eval_const_along_hamiltonianSphere_integralCurve`,
  `Dynamics.exists_isSphereIntegralCurve_poincareNorthLift_of_ode`.
* `Dynamics.canonicalHyperbolicDomain`, `Dynamics.PoincareHyperbolicSector`,
  `Dynamics.PoincareHyperbolicSector.IsDegenerate`,
  `Dynamics.hamiltonian_sector_edges_not_equator`,
  `Dynamics.hamiltonian_sector_constant_hemisphere_sign`,
  `Dynamics.hamiltonian_nondegenerate_hyperbolic_sector_same_fiber`,
  `Dynamics.PoincareHyperbolicSector.same_fiber`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Dynamics

/-! ### 1. Poincaré sphere, hemisphere projections, and compactified vector fields -/

section SphereGeometry

/-- The Euclidean unit sphere `𝕊² ⊆ EuclideanSpace ℝ (Fin 3)` (`y₀² + y₁² + y₂² = 1`). -/
@[expose] def poincareSphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1}

/-- The equator `𝕊¹ ⊆ 𝕊²` (`y₂ = 0`). -/
@[expose] def poincareEquator : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y ∈ poincareSphere | y 2 = 0}

/-- The open northern hemisphere `𝕊²₊ ⊆ 𝕊²` (`y₂ > 0`). -/
@[expose] def poincareNorth : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y ∈ poincareSphere | 0 < y 2}

/-- The open southern hemisphere `𝕊²₋ ⊆ 𝕊²` (`y₂ < 0`). -/
@[expose] def poincareSouth : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y ∈ poincareSphere | y 2 < 0}

/-- Central projection from `poincareNorth` onto `ℝ × ℝ`: `(y₀ / y₂, y₁ / y₂)`. -/
@[expose] noncomputable def poincareNorthProj (y : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (y 0 / y 2, y 1 / y 2)

/-- Central projection from `poincareSouth` onto `ℝ × ℝ`: `(y₀ / y₂, y₁ / y₂)`. -/
@[expose] noncomputable def poincareSouthProj (y : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (y 0 / y 2, y 1 / y 2)

/-- Unified central projection `(y₀ / y₂, y₁ / y₂)` on `poincareSphere \ poincareEquator`. -/
@[expose] noncomputable def poincareProjInv (y : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (y 0 / y 2, y 1 / y 2)

/-- Inverse central projection `f⁺ : ℝ² → 𝕊²₊`, sending `(x, y)` to
`(x, y, 1) / √(x² + y² + 1)`. -/
@[expose] noncomputable def poincareNorthLift (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1)
  !₂[p.1 / r, p.2 / r, 1 / r]

/-- Inverse central projection `f⁻ : ℝ² → 𝕊²₋`, sending `(x, y)` to
`-(x, y, 1) / √(x² + y² + 1)`. -/
@[expose] noncomputable def poincareSouthLift (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let r := Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1)
  !₂[-p.1 / r, -p.2 / r, -1 / r]

@[simp] theorem poincareNorthLift_zero (p : ℝ × ℝ) :
    poincareNorthLift p 0 = p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) := rfl

@[simp] theorem poincareNorthLift_one (p : ℝ × ℝ) :
    poincareNorthLift p 1 = p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) := rfl

@[simp] theorem poincareNorthLift_two (p : ℝ × ℝ) :
    poincareNorthLift p 2 = 1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) := rfl

@[simp] theorem poincareSouthLift_zero (p : ℝ × ℝ) :
    poincareSouthLift p 0 = -p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) := rfl

@[simp] theorem poincareSouthLift_one (p : ℝ × ℝ) :
    poincareSouthLift p 1 = -p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) := rfl

@[simp] theorem poincareSouthLift_two (p : ℝ × ℝ) :
    poincareSouthLift p 2 = -1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) := rfl

theorem poincareSphere_eq_metric_sphere :
    poincareSphere = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [EuclideanSpace.sphere_zero_eq _ zero_le_one]
  ext y; simp [poincareSphere, Fin.sum_univ_three, add_assoc]

theorem poincareNorthLift_mem (p : ℝ × ℝ) : poincareNorthLift p ∈ poincareNorth := by
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 + 1 := by positivity
  have hr : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2 = p.1 ^ 2 + p.2 ^ 2 + 1 :=
    Real.sq_sqrt hpos.le
  refine ⟨?_, by rw [poincareNorthLift_two]; positivity⟩
  change poincareNorthLift p 0 ^ 2 + poincareNorthLift p 1 ^ 2 + poincareNorthLift p 2 ^ 2 = 1
  simp only [poincareNorthLift_zero, poincareNorthLift_one, poincareNorthLift_two]
  field_simp [hr.ne']
  rw [hsq]

theorem poincareSouthLift_mem (p : ℝ × ℝ) : poincareSouthLift p ∈ poincareSouth := by
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 + 1 := by positivity
  have hr : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) ^ 2 = p.1 ^ 2 + p.2 ^ 2 + 1 :=
    Real.sq_sqrt hpos.le
  refine ⟨?_, by rw [poincareSouthLift_two]; exact div_neg_of_neg_of_pos (by norm_num) hr⟩
  change poincareSouthLift p 0 ^ 2 + poincareSouthLift p 1 ^ 2 + poincareSouthLift p 2 ^ 2 = 1
  simp only [poincareSouthLift_zero, poincareSouthLift_one, poincareSouthLift_two]
  field_simp [hr.ne']
  rw [hsq]

@[simp] theorem poincareProjInv_poincareNorthLift (p : ℝ × ℝ) :
    poincareProjInv (poincareNorthLift p) = p := by
  have hr : Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  ext <;> simp only [poincareProjInv, poincareNorthLift_zero, poincareNorthLift_one,
    poincareNorthLift_two] <;> field_simp [hr]

@[simp] theorem poincareProjInv_poincareSouthLift (p : ℝ × ℝ) :
    poincareProjInv (poincareSouthLift p) = p := by
  have hr : Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  ext <;> simp only [poincareProjInv, poincareSouthLift_zero, poincareSouthLift_one,
    poincareSouthLift_two] <;> field_simp [hr]

theorem poincareNorthLift_poincareProjInv {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ poincareNorth) : poincareNorthLift (poincareProjInv y) = y := by
  have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := hy.1
  have hy2 : 0 < y 2 := hy.2
  have hr : Real.sqrt ((y 0 / y 2) ^ 2 + (y 1 / y 2) ^ 2 + 1) = (y 2)⁻¹ := by
    have heq : (y 0 / y 2) ^ 2 + (y 1 / y 2) ^ 2 + 1 = (y 2)⁻¹ ^ 2 := by
      field_simp [hy2.ne']; exact hsq
    rw [heq, Real.sqrt_sq (inv_pos.mpr hy2).le]
  ext i; fin_cases i
  · rw [Fin.zero_eta, poincareNorthLift_zero]; dsimp only [poincareProjInv]
    rw [hr]; field_simp [hy2.ne']
  · rw [Fin.mk_one, poincareNorthLift_one]; dsimp only [poincareProjInv]
    rw [hr]; field_simp [hy2.ne']
  · change poincareNorthLift (poincareProjInv y) 2 = y 2
    rw [poincareNorthLift_two]; dsimp only [poincareProjInv]
    rw [hr]; field_simp [hy2.ne']

theorem poincareSouthLift_poincareProjInv {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ poincareSouth) : poincareSouthLift (poincareProjInv y) = y := by
  have hsq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := hy.1
  have hy2 : y 2 < 0 := hy.2
  have hr : Real.sqrt ((y 0 / y 2) ^ 2 + (y 1 / y 2) ^ 2 + 1) = -(y 2)⁻¹ := by
    have heq : (y 0 / y 2) ^ 2 + (y 1 / y 2) ^ 2 + 1 = (-(y 2)⁻¹) ^ 2 := by
      field_simp [hy2.ne]; exact hsq
    rw [heq, Real.sqrt_sq (neg_pos.mpr (inv_lt_zero.mpr hy2)).le]
  ext i; fin_cases i
  · rw [Fin.zero_eta, poincareSouthLift_zero]; dsimp only [poincareProjInv]
    rw [hr]; field_simp [hy2.ne]
  · rw [Fin.mk_one, poincareSouthLift_one]; dsimp only [poincareProjInv]
    rw [hr]; field_simp [hy2.ne]
  · change poincareSouthLift (poincareProjInv y) 2 = y 2
    rw [poincareSouthLift_two]; dsimp only [poincareProjInv]
    rw [hr]; field_simp [hy2.ne]

private def euclid3CLE : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) where
  __ := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  continuous_toFun := (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).continuous
  continuous_invFun := (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous

theorem continuous_poincareNorthLift : Continuous poincareNorthLift := by
  have hcont : Continuous fun p : ℝ × ℝ ↦
      ![p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1),
        p.2 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1),
        1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1)] := by
    refine continuous_pi fun i ↦ ?_
    have hr : Continuous fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2) |>.add continuous_const).sqrt
    have hne : ∀ p : ℝ × ℝ, Real.sqrt (p.1 ^ 2 + p.2 ^ 2 + 1) ≠ 0 := fun p ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
    fin_cases i
    · exact continuous_fst.div hr hne
    · exact continuous_snd.div hr hne
    · exact continuous_const.div hr hne
  exact euclid3CLE.symm.continuous.comp hcont

theorem continuousOn_poincareProjInv :
    ContinuousOn poincareProjInv {y : EuclideanSpace ℝ (Fin 3) | y 2 ≠ 0} := by
  have hcomp : ∀ i : Fin 3, Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y i := fun i ↦
    (continuous_apply i).comp euclid3CLE.continuous
  exact ((hcomp 0).continuousOn.div (hcomp 2).continuousOn fun _ hy ↦ hy).prodMk
    ((hcomp 1).continuousOn.div (hcomp 2).continuousOn fun _ hy ↦ hy)

/-- Degree-`d` homogenization of `P : MvPolynomial (Fin 2) ℝ` on `ℝ³` (`y₀, y₁, y₂`). -/
noncomputable def homogS2 (d : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ m ∈ P.support, if m 0 + m 1 ≤ d then
    P.coeff m * y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ (d - (m 0 + m 1)) else 0

theorem continuous_homogS2 (d : ℕ) (P : MvPolynomial (Fin 2) ℝ) : Continuous (homogS2 d P) := by
  classical
  have hcoord : ∀ i : Fin 3, Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y i := fun i ↦
    (continuous_apply i).comp euclid3CLE.continuous
  have hterm : ∀ m : Fin 2 →₀ ℕ, Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
      if m 0 + m 1 ≤ d then
        P.coeff m * y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ (d - (m 0 + m 1))
      else 0 := fun m ↦ by
    by_cases h : m 0 + m 1 ≤ d
    · simp only [h, ↓reduceIte]
      exact ((continuous_const.mul ((hcoord 0).pow (m 0))).mul ((hcoord 1).pow (m 1))).mul
        ((hcoord 2).pow (d - (m 0 + m 1)))
    · simp only [h, ↓reduceIte]; exact continuous_const
  suffices h : ∀ s : Finset (Fin 2 →₀ ℕ), Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦
      ∑ m ∈ s, if m 0 + m 1 ≤ d then
        P.coeff m * y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ (d - (m 0 + m 1)) else 0 from h P.support
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert m s hm ih =>
    have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ∑ x ∈ insert m s,
        if x 0 + x 1 ≤ d then
          P.coeff x * y 0 ^ x 0 * y 1 ^ x 1 * y 2 ^ (d - (x 0 + x 1)) else 0) =
        (fun y ↦ if m 0 + m 1 ≤ d then
          P.coeff m * y 0 ^ m 0 * y 1 ^ m 1 * y 2 ^ (d - (m 0 + m 1)) else 0) +
        (fun y ↦ ∑ x ∈ s, if x 0 + x 1 ≤ d then
          P.coeff x * y 0 ^ x 0 * y 1 ^ x 1 * y 2 ^ (d - (x 0 + x 1)) else 0) :=
      funext fun y ↦ Finset.sum_insert hm
    rw [heq]; exact (hterm m).add ih

private lemma fin2_sum_eq (m : Fin 2 →₀ ℕ) : (m.sum fun _ e ↦ e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]

theorem eval_homogS2_of_totalDegree_le {d : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP : P.totalDegree ≤ d) {y : EuclideanSpace ℝ (Fin 3)} (hy2 : y 2 ≠ 0) :
    homogS2 d P y = y 2 ^ d * MvPolynomial.eval ![y 0 / y 2, y 1 / y 2] P := by
  classical
  rw [homogS2, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m 0 + m 1 ≤ d := (fin2_sum_eq m ▸ MvPolynomial.le_totalDegree hm).trans hP
  simp only [hle, ↓reduceIte, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    div_pow]
  rw [show y 2 ^ d = y 2 ^ (m 0 + m 1) * y 2 ^ (d - (m 0 + m 1)) by
    rw [← pow_add, Nat.add_sub_of_le hle], pow_add]
  field_simp [hy2]

theorem eval_homogS2_at_equator (d : ℕ) (P : MvPolynomial (Fin 2) ℝ)
    {y : EuclideanSpace ℝ (Fin 3)} (hy2 : y 2 = 0) :
    homogS2 d P y = MvPolynomial.eval ![y 0, y 1] (MvPolynomial.homogeneousComponent d P) := by
  classical
  rw [homogS2, MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show Finsupp.degree m = m 0 + m 1 from fin2_sum_eq m]
  by_cases h : m 0 + m 1 = d
  · simp [h, MvPolynomial.eval_monomial, Fin.prod_univ_two, mul_assoc]
  · have hlt : ∀ hle : m 0 + m 1 ≤ d, d - (m 0 + m 1) ≠ 0 := fun hle ↦ by omega
    split_ifs with hle
    · simp [hy2, zero_pow (hlt hle)]
    · simp

/-- The degree-`d` Poincaré compactification vector field `p(P, Q)` on `𝕊²`. -/
noncomputable def poincareSphereVF (P Q : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let p := homogS2 d P y
  let q := homogS2 d Q y
  !₂[(1 - y 0 ^ 2) * p - y 0 * y 1 * q,
     -y 0 * y 1 * p + (1 - y 1 ^ 2) * q,
     -y 2 * (y 0 * p + y 1 * q)]

theorem poincareSphereVF_zero (P Q : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    poincareSphereVF P Q d y 0 =
      (1 - y 0 ^ 2) * homogS2 d P y - y 0 * y 1 * homogS2 d Q y := by
  unfold poincareSphereVF; rfl

theorem poincareSphereVF_one (P Q : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    poincareSphereVF P Q d y 1 =
      -(y 0 * y 1 * homogS2 d P y) + (1 - y 1 ^ 2) * homogS2 d Q y := by
  have h : poincareSphereVF P Q d y 1 =
      -y 0 * y 1 * homogS2 d P y + (1 - y 1 ^ 2) * homogS2 d Q y := by
    unfold poincareSphereVF; rfl
  rw [h]; ring

theorem poincareSphereVF_two (P Q : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    poincareSphereVF P Q d y 2 =
      -y 2 * (y 0 * homogS2 d P y + y 1 * homogS2 d Q y) := by
  unfold poincareSphereVF; rfl

/-- Compactification degree `H.totalDegree - 1` of the Hamiltonian field `(-H_y, H_x)`. -/
@[expose] noncomputable def hamiltonianSphereDeg (H : MvPolynomial (Fin 2) ℝ) : ℕ :=
  H.totalDegree - 1

/-- Poincaré compactification of the Hamiltonian vector field `∇H^⊥ = (-H_y, H_x)` on `𝕊²`. -/
noncomputable def hamiltonianSphereVF (H : MvPolynomial (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  poincareSphereVF (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H) (hamiltonianSphereDeg H)

theorem hamiltonianSphereVF_def (H : MvPolynomial (Fin 2) ℝ) :
    hamiltonianSphereVF H =
      poincareSphereVF (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
        (hamiltonianSphereDeg H) := by
  unfold hamiltonianSphereVF; rfl

private lemma homogS2_neg (d : ℕ) (P : MvPolynomial (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    homogS2 d (-P) y = -homogS2 d P y := by
  classical
  have hcoeff : ∀ m : Fin 2 →₀ ℕ, (-P).coeff m = -P.coeff m := fun m ↦ by simp
  have hsupp : (-P).support = P.support := by
    ext m; simp [MvPolynomial.mem_support_iff]
  simp only [homogS2, hsupp, hcoeff, neg_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> ring

end SphereGeometry

/-! ### 2. Sphere integral curves, equator invariance, and Hamiltonian first integrals -/

section SphereIntegralCurves

/-- An integral curve `(γ, I)` of `poincareSphereVF P Q d` remaining on `poincareSphere`. -/
@[expose] def IsSphereIntegralCurve (P Q : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) : Prop :=
  IsOpen I ∧ Convex ℝ I ∧
    ∀ t ∈ I, γ t ∈ poincareSphere ∧ HasDerivAt γ (poincareSphereVF P Q d (γ t)) t

private lemma hasDerivAt_euclid3_coord {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : HasDerivAt γ v t) (i : Fin 3) :
    HasDerivAt (fun s ↦ γ s i) (v i) t :=
  ((ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (euclid3CLE.hasFDerivAt.comp_hasDerivAt t h))

private lemma hasDerivAt_euclid3_mk {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun s ↦ γ s i) (v i) t) : HasDerivAt γ v t := by
  have hpi : HasDerivAt (fun s ↦ euclid3CLE (γ s)) (euclid3CLE v) t := hasDerivAt_pi.mpr h
  exact (euclid3CLE.symm.hasFDerivAt.comp_hasDerivAt t hpi).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp)

/-- Coordinate-wise characterization of `IsSphereIntegralCurve` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isSphereIntegralCurve_of_coords {P Q : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ} (hIo : IsOpen I) (hIc : Convex ℝ I)
    (hm : ∀ t ∈ I, γ t ∈ poincareSphere)
    (hd : ∀ t ∈ I, ∀ i : Fin 3, HasDerivAt (fun s ↦ γ s i) (poincareSphereVF P Q d (γ t) i) t) :
    IsSphereIntegralCurve P Q d γ I :=
  ⟨hIo, hIc, fun t ht ↦ ⟨hm t ht, hasDerivAt_euclid3_mk (hd t ht)⟩⟩

/-- Along any sphere integral curve `(γ, I)` of `poincareSphereVF`, either `(γ t) 2 = 0` on all of
`I` (equator), or `0 < (γ t) 2` on all of `I` (north), or `(γ t) 2 < 0` on all of `I` (south). -/
theorem isSphereIntegralCurve_poincareEquator_or_disjoint {P Q : MvPolynomial (Fin 2) ℝ}
    {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hγ : IsSphereIntegralCurve P Q d γ I) :
    (∀ t ∈ I, γ t ∈ poincareEquator) ∨
      (∀ t ∈ I, γ t ∈ poincareNorth) ∨
      (∀ t ∈ I, γ t ∈ poincareSouth) := by
  have hcont_γ : ContinuousOn γ I := fun t ht ↦ (hγ.2.2 t ht).2.continuousAt.continuousWithinAt
  have hcont_coord : ∀ i : Fin 3, ContinuousOn (fun t ↦ γ t i) I := fun i ↦
    ((continuous_apply i).comp euclid3CLE.continuous).comp_continuousOn hcont_γ
  let g : ℝ → ℝ := fun t ↦ γ t 0 * homogS2 d P (γ t) + γ t 1 * homogS2 d Q (γ t)
  have hg_cont : ContinuousOn g I :=
    ((hcont_coord 0).mul ((continuous_homogS2 d P).comp_continuousOn hcont_γ)).add
      ((hcont_coord 1).mul ((continuous_homogS2 d Q).comp_continuousOn hcont_γ))
  have hzero_all : ∀ t₀ ∈ I, γ t₀ 2 = 0 → ∀ t ∈ I, γ t 2 = 0 := by
    intro t₀ ht₀ hz₀ t ht
    have hint : ∀ b ∈ I, IntervalIntegrable g MeasureTheory.volume t₀ b := fun b hb ↦
      (hg_cont.mono ((hγ.2.1 : Convex ℝ I).ordConnected.uIcc_subset ht₀ hb)).intervalIntegrable
    have hA : ∀ b ∈ I, HasDerivAt (fun s ↦ ∫ r in t₀..s, g r) (g b) b := fun b hb ↦
      intervalIntegral.integral_hasDerivAt_right (hint b hb)
        (hg_cont.stronglyMeasurableAtFilter hγ.1 b hb) (hg_cont.continuousAt (hγ.1.mem_nhds hb))
    let F : ℝ → ℝ := fun s ↦ γ s 2 * Real.exp (∫ r in t₀..s, g r)
    have hF_deriv : ∀ s ∈ I, HasDerivAt F 0 s := fun s hs ↦ by
      have hy2 : HasDerivAt (fun r ↦ γ r 2) (-(γ s 2 * g s)) s := by
        simpa [poincareSphereVF_two, g, neg_mul] using
          hasDerivAt_euclid3_coord (hγ.2.2 s hs).2 2
      have hE : HasDerivAt (fun r ↦ Real.exp (∫ w in t₀..r, g w))
          (Real.exp (∫ w in t₀..s, g w) * g s) s :=
        (Real.hasDerivAt_exp _).comp s (hA s hs)
      convert hy2.mul hE using 1; ring
    have hconst := hγ.1.is_const_of_deriv_eq_zero hγ.2.1.isPreconnected
      (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hF_deriv s hs).deriv) ht ht₀
    have hFt0 : F t₀ = 0 := by simp [F, hz₀]
    rw [hFt0] at hconst
    exact (mul_eq_zero.mp hconst).resolve_right (Real.exp_pos _).ne'
  by_cases hex : ∃ t₀ ∈ I, γ t₀ 2 = 0
  · obtain ⟨t₀, ht₀, hz₀⟩ := hex
    exact Or.inl fun t ht ↦ ⟨(hγ.2.2 t ht).1, hzero_all t₀ ht₀ hz₀ t ht⟩
  · push Not at hex
    have hconn2 : IsPreconnected ((fun s ↦ γ s 2) '' I) :=
      hγ.2.1.isPreconnected.image _ (hcont_coord 2)
    by_cases hI : I.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hI
      rcases lt_or_gt_of_ne (hex t₀ ht₀) with hlt | hgt
      · refine Or.inr (Or.inr fun t ht ↦ ⟨(hγ.2.2 t ht).1, ?_⟩)
        by_contra hge; push Not at hge
        have h0mem : (0 : ℝ) ∈ (fun s ↦ γ s 2) '' I :=
          hconn2.Icc_subset ⟨t₀, ht₀, rfl⟩ ⟨t, ht, rfl⟩ ⟨hlt.le, hge⟩
        obtain ⟨u, huI, hu0⟩ := h0mem
        exact hex u huI hu0
      · refine Or.inr (Or.inl fun t ht ↦ ⟨(hγ.2.2 t ht).1, ?_⟩)
        by_contra hle; push Not at hle
        have h0mem : (0 : ℝ) ∈ (fun s ↦ γ s 2) '' I :=
          hconn2.Icc_subset ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩ ⟨hle, hgt.le⟩
        obtain ⟨u, huI, hu0⟩ := h0mem
        exact hex u huI hu0
    · rw [Set.not_nonempty_iff_eq_empty] at hI
      exact Or.inl fun t ht ↦ False.elim (by rw [hI] at ht; exact ht)

/-- On `poincareEquator`, `hamiltonianSphereVF H y` evaluates to
`(-m * y₁ * H_m(y₀, y₁), m * y₀ * H_m(y₀, y₁), 0)` where `m = H.totalDegree` (`1 ≤ m`). -/
theorem eval_poincareSphereVF_hamiltonian_at_equator {H : MvPolynomial (Fin 2) ℝ}
    (hm : 1 ≤ H.totalDegree) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ poincareEquator) :
    let m := H.totalDegree
    let Hm := MvPolynomial.eval ![y 0, y 1] (MvPolynomial.homogeneousComponent m H)
    hamiltonianSphereVF H y = !₂[-(m : ℝ) * y 1 * Hm, (m : ℝ) * y 0 * Hm, 0] := by
  intro m Hm
  have hsq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    have h : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := hy.1
    rw [hy.2] at h; simpa using h
  have hd : hamiltonianSphereDeg H + 1 = m := by simp [hamiltonianSphereDeg, m]; omega
  have hp : homogS2 (hamiltonianSphereDeg H) (-MvPolynomial.pderiv 1 H) y =
      -MvPolynomial.eval ![y 0, y 1]
        (MvPolynomial.pderiv 1 (MvPolynomial.homogeneousComponent m H)) := by
    rw [homogS2_neg, eval_homogS2_at_equator _ _ hy.2, MvPolynomial.homogeneousComponent_pderiv, hd]
  have hq : homogS2 (hamiltonianSphereDeg H) (MvPolynomial.pderiv 0 H) y =
      MvPolynomial.eval ![y 0, y 1]
        (MvPolynomial.pderiv 0 (MvPolynomial.homogeneousComponent m H)) := by
    rw [eval_homogS2_at_equator _ _ hy.2, MvPolynomial.homogeneousComponent_pderiv, hd]
  have heuler := congrArg (MvPolynomial.eval ![y 0, y 1])
    (MvPolynomial.euler_bivariate_homogeneousComponent m H)
  simp only [map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    MvPolynomial.smul_eval] at heuler
  ext i; fin_cases i
  · change hamiltonianSphereVF H y 0 = _
    rw [hamiltonianSphereVF_def, poincareSphereVF_zero, hp, hq]
    have hy01 : 1 - y 0 ^ 2 = y 1 ^ 2 := by linarith
    rw [hy01]
    calc y 1 ^ 2 * (-MvPolynomial.eval ![y 0, y 1]
            (MvPolynomial.pderiv 1 (MvPolynomial.homogeneousComponent m H))) -
          y 0 * y 1 * MvPolynomial.eval ![y 0, y 1]
            (MvPolynomial.pderiv 0 (MvPolynomial.homogeneousComponent m H))
        = -y 1 * (y 0 * MvPolynomial.eval ![y 0, y 1]
            (MvPolynomial.pderiv 0 (MvPolynomial.homogeneousComponent m H)) +
            y 1 * MvPolynomial.eval ![y 0, y 1]
            (MvPolynomial.pderiv 1 (MvPolynomial.homogeneousComponent m H))) := by ring
      _ = -y 1 * ((m : ℝ) * Hm) := by rw [heuler]
      _ = -(m : ℝ) * y 1 * Hm := by ring
  · change hamiltonianSphereVF H y 1 = _
    rw [hamiltonianSphereVF_def, poincareSphereVF_one, hp, hq]
    have hy10 : 1 - y 1 ^ 2 = y 0 ^ 2 := by linarith
    rw [hy10]
    calc -(y 0 * y 1 * -MvPolynomial.eval ![y 0, y 1]
            (MvPolynomial.pderiv 1 (MvPolynomial.homogeneousComponent m H))) +
          y 0 ^ 2 * MvPolynomial.eval ![y 0, y 1]
            (MvPolynomial.pderiv 0 (MvPolynomial.homogeneousComponent m H))
        = y 0 * (y 0 * MvPolynomial.eval ![y 0, y 1]
            (MvPolynomial.pderiv 0 (MvPolynomial.homogeneousComponent m H)) +
            y 1 * MvPolynomial.eval ![y 0, y 1]
            (MvPolynomial.pderiv 1 (MvPolynomial.homogeneousComponent m H))) := by ring
      _ = y 0 * ((m : ℝ) * Hm) := by rw [heuler]
      _ = (m : ℝ) * y 0 * Hm := by ring
  · change hamiltonianSphereVF H y 2 = 0
    rw [hamiltonianSphereVF_def, poincareSphereVF_two, hy.2]; ring

theorem hamiltonianSphereVF_eq_zero_at_equator_iff {H : MvPolynomial (Fin 2) ℝ}
    (hm : 1 ≤ H.totalDegree) {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ poincareEquator) :
    hamiltonianSphereVF H y = 0 ↔
      MvPolynomial.eval ![y 0, y 1] (MvPolynomial.homogeneousComponent H.totalDegree H) = 0 := by
  rw [eval_poincareSphereVF_hamiltonian_at_equator hm hy]
  have hm0 : (H.totalDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsq : y 0 ^ 2 + y 1 ^ 2 = 1 := by
    have h : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := hy.1
    rw [hy.2] at h; simpa using h
  have hne01 : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra h0; push Not at h0; rw [h0.1, h0.2] at hsq; norm_num at hsq
  constructor
  · intro hz
    have h0 : -(H.totalDegree : ℝ) * y 1 *
        MvPolynomial.eval ![y 0, y 1] (MvPolynomial.homogeneousComponent H.totalDegree H) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    have h1 : (H.totalDegree : ℝ) * y 0 *
        MvPolynomial.eval ![y 0, y 1] (MvPolynomial.homogeneousComponent H.totalDegree H) = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
    rcases hne01 with hy0 | hy1
    · exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hm0 hy0)
    · exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (neg_ne_zero.mpr hm0) hy1)
  · intro hev
    ext i; fin_cases i <;> simp [hev]

private lemma hasDerivAt_poincareProjInv_of_hasDerivAt {P Q : MvPolynomial (Fin 2) ℝ}
    {d : ℕ} (hdP : P.totalDegree ≤ d) (hdQ : Q.totalDegree ≤ d)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hγ : HasDerivAt γ (poincareSphereVF P Q d (γ t)) t) (hy2 : γ t 2 ≠ 0) :
    HasDerivAt (fun s ↦ poincareProjInv (γ s))
      ((γ t 2 ^ d / γ t 2) * MvPolynomial.eval ![γ t 0 / γ t 2, γ t 1 / γ t 2] P,
       (γ t 2 ^ d / γ t 2) * MvPolynomial.eval ![γ t 0 / γ t 2, γ t 1 / γ t 2] Q) t := by
  have h0 := hasDerivAt_euclid3_coord hγ 0
  have h1 := hasDerivAt_euclid3_coord hγ 1
  have h2 := hasDerivAt_euclid3_coord hγ 2
  have hp := eval_homogS2_of_totalDegree_le hdP hy2
  have hq := eval_homogS2_of_totalDegree_le hdQ hy2
  refine ((h0.div h2 hy2).prodMk (h1.div h2 hy2) : HasDerivAt _ _ t).congr_deriv ?_
  ext
  · simp only [poincareSphereVF_zero, poincareSphereVF_two]
    rw [hp]; field_simp [hy2]; ring
  · simp only [poincareSphereVF_one, poincareSphereVF_two]
    rw [hq]; field_simp [hy2]; ring

private lemma hasFDerivAt_eval_fin2 (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] P)
      (MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 P) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 P) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  let e : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
    { toLinearEquiv :=
        { toFun := fun q ↦ ![q.1, q.2]
          invFun := fun v ↦ (v 0, v 1)
          map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun v ↦ by ext i; fin_cases i <;> rfl }
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd]
      continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
  have h1 := (P.hasFDerivAt_eval ![z.1, z.2]).comp z e.hasFDerivAt
  have hEq : (MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 0 P) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
        MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv 1 P) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) =
      (∑ j, MvPolynomial.eval ![z.1, z.2] (MvPolynomial.pderiv j P) •
        (ContinuousLinearMap.proj j : (Fin 2 → ℝ) →L[ℝ] ℝ)).comp
        e.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro v; simp [Fin.sum_univ_two, e]
  exact hEq ▸ h1

/-- Along any off-equator sphere integral curve `(γ, I)` of `hamiltonianSphereVF H`, the pulled-back
polynomial `H ∘ poincareProjInv` is constant. -/
theorem eval_const_along_hamiltonianSphere_integralCurve {H : MvPolynomial (Fin 2) ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hγ : IsSphereIntegralCurve (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) γ I)
    (hne : ∀ t ∈ I, γ t ∉ poincareEquator) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    MvPolynomial.eval ![(poincareProjInv (γ t₁)).1, (poincareProjInv (γ t₁)).2] H =
      MvPolynomial.eval ![(poincareProjInv (γ t₂)).1, (poincareProjInv (γ t₂)).2] H := by
  have hdP : (-MvPolynomial.pderiv 1 H).totalDegree ≤ hamiltonianSphereDeg H := by
    rw [MvPolynomial.totalDegree_neg]; exact MvPolynomial.totalDegree_pderiv_le 1 H
  have hdQ : (MvPolynomial.pderiv 0 H).totalDegree ≤ hamiltonianSphereDeg H :=
    MvPolynomial.totalDegree_pderiv_le 0 H
  have hd0 : ∀ t ∈ I, HasDerivAt
      (fun s ↦ MvPolynomial.eval ![(poincareProjInv (γ s)).1, (poincareProjInv (γ s)).2] H)
      0 t := fun t ht ↦ by
    have hy2 : γ t 2 ≠ 0 := fun h0 ↦ hne t ht ⟨(hγ.2.2 t ht).1, h0⟩
    have hcomp := (hasFDerivAt_eval_fin2 H (poincareProjInv (γ t))).comp_hasDerivAt t
      (hasDerivAt_poincareProjInv_of_hasDerivAt hdP hdQ (hγ.2.2 t ht).2 hy2)
    refine hcomp.congr_deriv ?_
    simp only [poincareProjInv, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_neg]
    ring
  exact hγ.1.is_const_of_deriv_eq_zero hγ.2.1.isPreconnected
    (fun t ht ↦ (hd0 t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd0 t ht).deriv) ht₁ ht₂

/-- Reparametrize any global planar trajectory `(x r, y r)` satisfying
`(x'(r), y'(r)) = c₀ * (P(x, y), Q(x, y))` (`c₀ > 0`) without singular points into a global
non-singular sphere integral curve of `poincareSphereVF P Q d` on `poincareNorth`. -/
theorem exists_isSphereIntegralCurve_poincareNorthLift_of_ode
    {P Q : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hdP : P.totalDegree ≤ d) (hdQ : Q.totalDegree ≤ d)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {x y : ℝ → ℝ}
    (hx : ∀ r : ℝ, HasDerivAt x (c₀ * MvPolynomial.eval ![x r, y r] P) r)
    (hy : ∀ r : ℝ, HasDerivAt y (c₀ * MvPolynomial.eval ![x r, y r] Q) r)
    (hns : ∀ r : ℝ, MvPolynomial.eval ![x r, y r] P ≠ 0 ∨ MvPolynomial.eval ![x r, y r] Q ≠ 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      IsSphereIntegralCurve P Q d γ Set.univ ∧
      (∀ t : ℝ, poincareSphereVF P Q d (γ t) ≠ 0) ∧
      ∀ r : ℝ, poincareNorthLift (x r, y r) ∈ Set.range γ := by
  let Δ : ℝ → ℝ := fun r ↦ Real.sqrt (x r ^ 2 + y r ^ 2 + 1)
  have hΔ_pos : ∀ r, 0 < Δ r := fun r ↦ Real.sqrt_pos.mpr (by positivity)
  have hΔ_sq : ∀ r, Δ r ^ 2 = x r ^ 2 + y r ^ 2 + 1 := fun r ↦ Real.sq_sqrt (by positivity)
  have hΔ_ge : ∀ r, 1 ≤ Δ r := fun r ↦
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg (x r), sq_nonneg (y r)])
  let f : ℝ → ℝ := fun r ↦ c₀ * Δ r ^ (d - 1)
  have hf_ge : ∀ r, c₀ ≤ f r := fun r ↦
    le_mul_of_one_le_right hc₀.le (one_le_pow₀ (hΔ_ge r))
  have hf_pos : ∀ r, 0 < f r := fun r ↦ lt_of_lt_of_le hc₀ (hf_ge r)
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun r ↦ (hx r).continuousAt
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun r ↦ (hy r).continuousAt
  have hΔ_cont : Continuous Δ := ((hx_cont.pow 2).add (hy_cont.pow 2) |>.add continuous_const).sqrt
  have hf_cont : Continuous f := continuous_const.mul (hΔ_cont.pow (d - 1))
  let T : ℝ → ℝ := fun r ↦ ∫ w in (0 : ℝ)..r, f w
  have hT_deriv : ∀ r, HasDerivAt T (f r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable 0 r) (hf_cont.stronglyMeasurableAtFilter _ _)
      hf_cont.continuousAt
  have hT_strict : StrictMono T := strictMono_of_deriv_pos fun r ↦ by
    rw [(hT_deriv r).deriv]; exact hf_pos r
  have hT_cont : Continuous T := continuous_iff_continuousAt.mpr fun r ↦ (hT_deriv r).continuousAt
  have hT_surj : Function.Surjective T := fun z ↦ by
    have hT_ge : ∀ r ≥ 0, c₀ * r ≤ T r := fun r hr ↦ by
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hr
        (continuous_const.intervalIntegrable 0 r) (hf_cont.intervalIntegrable 0 r)
        fun w _ ↦ hf_ge w
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      change r * c₀ ≤ T r at hmono; linarith
    have hT_le : ∀ r ≤ 0, T r ≤ c₀ * r := fun r hr ↦ by
      have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hr
        (continuous_const.intervalIntegrable r 0) (hf_cont.intervalIntegrable r 0)
        fun w _ ↦ hf_ge w
      have hflip : ∫ w in r..0, f w = -T r := intervalIntegral.integral_symm 0 r
      simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hmono
      rw [hflip] at hmono; linarith
    let a := min (-1) (z / c₀ - 1)
    let b := max 1 (z / c₀ + 1)
    have ha_le : a ≤ 0 := (min_le_left _ _).trans (by norm_num)
    have hb_ge : 0 ≤ b := le_trans (by norm_num) (le_max_left _ _)
    have hTa : T a ≤ z := (hT_le a ha_le).trans (by
      have h1 : a ≤ z / c₀ - 1 := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hc₀.le
      rw [mul_sub, mul_div_cancel₀ _ hc₀.ne'] at h2; linarith)
    have hTb : z ≤ T b := le_trans (by
      have h1 : z / c₀ + 1 ≤ b := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hc₀.le
      rw [mul_add, mul_div_cancel₀ _ hc₀.ne'] at h2; linarith) (hT_ge b hb_ge)
    obtain ⟨r, _, hr⟩ := intermediate_value_Icc (ha_le.trans hb_ge) hT_cont.continuousOn ⟨hTa, hTb⟩
    exact ⟨r, hr⟩
  let e : ℝ ≃o ℝ := hT_strict.orderIsoOfSurjective T hT_surj
  let rfn : ℝ → ℝ := e.symm
  have hrfn_cont : Continuous rfn := e.toHomeomorph.symm.continuous
  have hrfn_deriv : ∀ t : ℝ, HasDerivAt rfn (f (rfn t))⁻¹ t := fun t ↦
    (hT_deriv (rfn t)).of_local_left_inverse hrfn_cont.continuousAt (hf_pos _).ne'
      (Eventually.of_forall e.apply_symm_apply)
  let η : ℝ → EuclideanSpace ℝ (Fin 3) := fun r ↦ poincareNorthLift (x r, y r)
  have hη_deriv : ∀ r : ℝ,
      HasDerivAt η (f r • poincareSphereVF P Q d (η r)) r := fun r ↦ by
    have hproj : poincareProjInv (η r) = (x r, y r) := poincareProjInv_poincareNorthLift _
    have hx0 : η r 0 / η r 2 = x r := congrArg Prod.fst hproj
    have hy0 : η r 1 / η r 2 = y r := congrArg Prod.snd hproj
    have hP_eval : MvPolynomial.eval ![x r, y r] P =
        Δ r ^ d * homogS2 d P (η r) := by
      have hy2 : η r 2 ≠ 0 := (poincareNorthLift_mem (x r, y r)).2.ne'
      have hhom := eval_homogS2_of_totalDegree_le hdP hy2
      rw [hx0, hy0, poincareNorthLift_two] at hhom
      dsimp only at hhom
      rw [hhom, one_div, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ (hΔ_pos r).ne')]
    have hQ_eval : MvPolynomial.eval ![x r, y r] Q =
        Δ r ^ d * homogS2 d Q (η r) := by
      have hy2 : η r 2 ≠ 0 := (poincareNorthLift_mem (x r, y r)).2.ne'
      have hhom := eval_homogS2_of_totalDegree_le hdQ hy2
      rw [hx0, hy0, poincareNorthLift_two] at hhom
      dsimp only at hhom
      rw [hhom, one_div, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ (hΔ_pos r).ne')]
    have hrad : HasDerivAt (fun s ↦ x s ^ 2 + y s ^ 2 + 1)
        (2 * c₀ * (x r * MvPolynomial.eval ![x r, y r] P +
          y r * MvPolynomial.eval ![x r, y r] Q)) r := by
      convert (((hx r).pow 2).add ((hy r).pow 2)).add (hasDerivAt_const r 1) using 1
      ring
    have hΔ_d : HasDerivAt Δ
        (c₀ * (x r * MvPolynomial.eval ![x r, y r] P +
          y r * MvPolynomial.eval ![x r, y r] Q) / Δ r) r := by
      have hs := hrad.sqrt (by positivity : x r ^ 2 + y r ^ 2 + 1 ≠ 0)
      refine hs.congr_deriv ?_; rw [div_eq_mul_inv]; ring
    have hd_pow : Δ r ^ d = Δ r ^ (d - 1) * Δ r := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hη_coords : ∀ i : Fin 3,
        HasDerivAt (fun s ↦ η s i) ((f r • poincareSphereVF P Q d (η r)) i) r := by
      intro i
      have hΔ0 : Δ r ≠ 0 := (hΔ_pos r).ne'
      fin_cases i
      · refine ((hx r).div hΔ_d hΔ0).congr_deriv ?_
        change (c₀ * MvPolynomial.eval ![x r, y r] P * Δ r -
            x r * (c₀ * (x r * MvPolynomial.eval ![x r, y r] P +
              y r * MvPolynomial.eval ![x r, y r] Q) / Δ r)) / Δ r ^ 2 =
          f r * poincareSphereVF P Q d (η r) 0
        rw [poincareSphereVF_zero, hP_eval, hQ_eval, hd_pow]
        change _ = (c₀ * Δ r ^ (d - 1)) * ((1 - (x r / Δ r) ^ 2) * homogS2 d P (η r) -
          (x r / Δ r) * (y r / Δ r) * homogS2 d Q (η r))
        field_simp [hΔ0]; ring
      · refine ((hy r).div hΔ_d hΔ0).congr_deriv ?_
        change (c₀ * MvPolynomial.eval ![x r, y r] Q * Δ r -
            y r * (c₀ * (x r * MvPolynomial.eval ![x r, y r] P +
              y r * MvPolynomial.eval ![x r, y r] Q) / Δ r)) / Δ r ^ 2 =
          f r * poincareSphereVF P Q d (η r) 1
        rw [poincareSphereVF_one, hP_eval, hQ_eval, hd_pow]
        change _ = (c₀ * Δ r ^ (d - 1)) * (-(x r / Δ r * (y r / Δ r) * homogS2 d P (η r)) +
          (1 - (y r / Δ r) ^ 2) * homogS2 d Q (η r))
        field_simp [hΔ0]; ring
      · refine ((hasDerivAt_const r (1 : ℝ)).div hΔ_d hΔ0).congr_deriv ?_
        change (0 * Δ r - 1 * (c₀ * (x r * MvPolynomial.eval ![x r, y r] P +
            y r * MvPolynomial.eval ![x r, y r] Q) / Δ r)) / Δ r ^ 2 =
          f r * poincareSphereVF P Q d (η r) 2
        rw [poincareSphereVF_two, hP_eval, hQ_eval, hd_pow]
        change _ = (c₀ * Δ r ^ (d - 1)) * (-(1 / Δ r) * (x r / Δ r * homogS2 d P (η r) +
          y r / Δ r * homogS2 d Q (η r)))
        field_simp [hΔ0]; ring
    exact hasDerivAt_euclid3_mk hη_coords
  refine ⟨η ∘ rfn, ⟨isOpen_univ, convex_univ, fun t _ ↦
    ⟨(poincareNorthLift_mem _).1, ?_⟩⟩, fun t hz ↦ ?_,
    fun r ↦ ⟨T r, ?_⟩⟩
  · have hc := (hη_deriv (rfn t)).scomp t (hrfn_deriv t)
    simpa [smul_smul, inv_mul_cancel₀ (hf_pos (rfn t)).ne'] using hc
  · set w := η (rfn t)
    have hw_sph : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := (poincareNorthLift_mem _).1
    have hw2 : w 2 ≠ 0 := (poincareNorthLift_mem _).2.ne'
    have hz0 : (1 - w 0 ^ 2) * homogS2 d P w - w 0 * w 1 * homogS2 d Q w = 0 := by
      simpa [poincareSphereVF_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    have hz1 : -(w 0 * w 1 * homogS2 d P w) + (1 - w 1 ^ 2) * homogS2 d Q w = 0 := by
      simpa [poincareSphereVF_one] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hz
    have hp0 : homogS2 d P w = 0 := by
      have hm : w 2 ^ 2 * homogS2 d P w = 0 := by
        linear_combination (1 - w 1 ^ 2) * hz0 + (w 0 * w 1) * hz1 + homogS2 d P w * hw_sph
      exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hw2)
    have hq0 : homogS2 d Q w = 0 := by
      have hm : w 2 ^ 2 * homogS2 d Q w = 0 := by
        linear_combination (w 0 * w 1) * hz0 + (1 - w 0 ^ 2) * hz1 + homogS2 d Q w * hw_sph
      exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 hw2)
    rw [eval_homogS2_of_totalDegree_le hdP hw2, mul_eq_zero] at hp0
    rw [eval_homogS2_of_totalDegree_le hdQ hw2, mul_eq_zero] at hq0
    have hP0 := hp0.resolve_left (pow_ne_zero d hw2)
    have hQ0 := hq0.resolve_left (pow_ne_zero d hw2)
    have hproj : poincareProjInv w = (x (rfn t), y (rfn t)) := poincareProjInv_poincareNorthLift _
    have hx0 : w 0 / w 2 = x (rfn t) := congrArg Prod.fst hproj
    have hy0 : w 1 / w 2 = y (rfn t) := congrArg Prod.snd hproj
    rw [hx0, hy0] at hP0 hQ0
    exact (hns (rfn t)).elim (fun h ↦ h hP0) (fun h ↦ h hQ0)
  · have hinv : rfn (T r) = r := by change e.symm (e r) = r; exact e.symm_apply_apply r
    change η (rfn (T r)) = poincareNorthLift (x r, y r); rw [hinv]

end SphereIntegralCurves

/-! ### 3. Hyperbolic sectors at infinity and common-fiber theorem (`[BFM_S, Prop. 3.6]`) -/

section HyperbolicSectorsAndCommonFiber

/-- Canonical unit square `[0, 1] × [0, 1]` parametrizing a hyperbolic sector. -/
@[expose] def canonicalHyperbolicDomain : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

theorem origin_mem_canonicalHyperbolicDomain :
    ((0 : ℝ), (0 : ℝ)) ∈ canonicalHyperbolicDomain :=
  ⟨Set.left_mem_Icc.mpr zero_le_one, Set.left_mem_Icc.mpr zero_le_one⟩

theorem left_edge_mem_canonicalHyperbolicDomain {v : ℝ} (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    ((0 : ℝ), v) ∈ canonicalHyperbolicDomain :=
  ⟨Set.left_mem_Icc.mpr zero_le_one, Set.Ioc_subset_Icc_self hv⟩

theorem bottom_edge_mem_canonicalHyperbolicDomain {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) :
    (u, (0 : ℝ)) ∈ canonicalHyperbolicDomain :=
  ⟨Set.Ioc_subset_Icc_self hu, Set.left_mem_Icc.mpr zero_le_one⟩

theorem interior_mem_canonicalHyperbolicDomain {u v : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) 1) (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    (u, v) ∈ canonicalHyperbolicDomain :=
  ⟨Set.Ioc_subset_Icc_self hu, Set.Ioc_subset_Icc_self hv⟩

theorem hyperbola_mem_canonicalHyperbolicDomain {s u : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) 1) (hu : u ∈ Set.Icc s 1) :
    (u, s / u) ∈ canonicalHyperbolicDomain :=
  ⟨⟨hs.1.le.trans hu.1, hu.2⟩,
    ⟨div_nonneg hs.1.le (hs.1.le.trans hu.1), (div_le_one (hs.1.trans_le hu.1)).mpr hu.1⟩⟩

/-- A hyperbolic sector of `poincareSphereVF P Q d` at an infinite equilibrium
`q ∈ poincareEquator`: a topological embedding `toFun : [0, 1] × [0, 1] → 𝕊²` sending `(0, 0)` to
`q`, mapping the two boundary edges `{0} × (0, 1]` and `(0, 1] × {0}` into non-singular sphere
integral curves (separatrices), keeping `(0, 1] × (0, 1]` off `poincareEquator`, and mapping every
interior hyperbola `u * v = s` (`s ∈ (0, 1]`) into a non-singular sphere integral curve. -/
structure PoincareHyperbolicSector (P Q : MvPolynomial (Fin 2) ℝ) (d : ℕ)
    (q : EuclideanSpace ℝ (Fin 3)) : Type where
  /-- Embedding map `[0, 1] × [0, 1] → 𝕊²` parametrizing the hyperbolic sector. -/
  toFun : canonicalHyperbolicDomain → EuclideanSpace ℝ (Fin 3)
  /-- Continuity of the parametrization on `[0, 1] × [0, 1]`. -/
  continuous_toFun : Continuous toFun
  /-- Injectivity of the parametrization on `[0, 1] × [0, 1]`. -/
  injective_toFun : Function.Injective toFun
  /-- Image of the parametrization lies in `poincareSphere`. -/
  mapsTo_sphere : ∀ z, toFun z ∈ poincareSphere
  /-- Origin `(0, 0)` maps to the infinite equilibrium `q`. -/
  toFun_origin : toFun ⟨(0, 0), origin_mem_canonicalHyperbolicDomain⟩ = q
  /-- Base point `q` lies on `poincareEquator`. -/
  q_mem_equator : q ∈ poincareEquator
  /-- `q` is a singular point of `poincareSphereVF P Q d`. -/
  q_singular : poincareSphereVF P Q d q = 0
  /-- The open-edge interior `(0, 1] × (0, 1]` avoids `poincareEquator`. -/
  interior_not_mem_equator : ∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1) v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
    toFun ⟨(u, v), interior_mem_canonicalHyperbolicDomain hu hv⟩ ∉ poincareEquator
  /-- Left edge `{0} × (0, 1]` lies inside a non-singular sphere integral curve. -/
  left_separatrix : ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
    IsSphereIntegralCurve P Q d γ I ∧ (∀ t ∈ I, poincareSphereVF P Q d (γ t) ≠ 0) ∧
    ∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
      toFun ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩ ∈ γ '' I
  /-- Bottom edge `(0, 1] × {0}` lies inside a non-singular sphere integral curve. -/
  bottom_separatrix : ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
    IsSphereIntegralCurve P Q d γ I ∧ (∀ t ∈ I, poincareSphereVF P Q d (γ t) ≠ 0) ∧
    ∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
      toFun ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩ ∈ γ '' I
  /-- Each interior hyperbola `u * v = s` (`s ∈ (0, 1]`) lies in a non-singular integral curve. -/
  interior_hyperbolas : ∀ s (hs : s ∈ Set.Ioc (0 : ℝ) 1),
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (I : Set ℝ),
      IsSphereIntegralCurve P Q d γ I ∧ (∀ t ∈ I, poincareSphereVF P Q d (γ t) ≠ 0) ∧
      ∀ u (hu : u ∈ Set.Icc s 1),
        toFun ⟨(u, s / u), hyperbola_mem_canonicalHyperbolicDomain hs hu⟩ ∈ γ '' I

instance {P Q : MvPolynomial (Fin 2) ℝ} {d : ℕ} {q : EuclideanSpace ℝ (Fin 3)} :
    CoeFun (PoincareHyperbolicSector P Q d q)
      (fun _ ↦ canonicalHyperbolicDomain → EuclideanSpace ℝ (Fin 3)) :=
  ⟨PoincareHyperbolicSector.toFun⟩

/-- A hyperbolic sector at infinity is degenerate if both of its boundary separatrices are
contained in the equator `poincareEquator`. -/
@[expose] def PoincareHyperbolicSector.IsDegenerate {P Q : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    {q : EuclideanSpace ℝ (Fin 3)} (h : PoincareHyperbolicSector P Q d q) : Prop :=
  (∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
    h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩ ∈ poincareEquator) ∧
  (∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
    h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩ ∈ poincareEquator)

private lemma hamiltonian_sector_one_le_totalDegree {H : MvPolynomial (Fin 2) ℝ}
    {q : EuclideanSpace ℝ (Fin 3)}
    (h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q) : 1 ≤ H.totalDegree := by
  by_contra h0; push Not at h0
  have hd0 : H.totalDegree = 0 := by omega
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
  have hp0 : MvPolynomial.pderiv 0 H = 0 := by rw [hc]; simp
  have hp1 : MvPolynomial.pderiv 1 H = 0 := by rw [hc]; simp
  obtain ⟨γ, I, _, hns, hcov⟩ := h.left_separatrix
  obtain ⟨t, ht, _⟩ := hcov 1 (Set.right_mem_Ioc.mpr zero_lt_one)
  apply hns t ht
  have hs : ∀ P : MvPolynomial (Fin 2) ℝ, P = 0 →
      homogS2 (hamiltonianSphereDeg H) P (γ t) = 0 := by
    rintro _ rfl; simp [homogS2]
  ext i; fin_cases i
  · change poincareSphereVF _ _ _ (γ t) 0 = 0
    rw [poincareSphereVF_zero, hs _ (by simp [hp1]), hs _ hp0]; ring
  · change poincareSphereVF _ _ _ (γ t) 1 = 0
    rw [poincareSphereVF_one, hs _ (by simp [hp1]), hs _ hp0]; ring
  · change poincareSphereVF _ _ _ (γ t) 2 = 0
    rw [poincareSphereVF_two, hs _ (by simp [hp1]), hs _ hp0]; ring

/-- On any non-degenerate hyperbolic sector at infinity of `∇H^⊥`, both boundary separatrices avoid
`poincareEquator`. -/
theorem hamiltonian_sector_edges_not_equator {H : MvPolynomial (Fin 2) ℝ}
    {q : EuclideanSpace ℝ (Fin 3)}
    (h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q)
    (hnd : ¬ h.IsDegenerate) :
    (∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
      h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩ ∉ poincareEquator) ∧
    (∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
      h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩ ∉ poincareEquator) := by
  have hm : 1 ≤ H.totalDegree := hamiltonian_sector_one_le_totalDegree h
  have h1_dich : (∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩ ∈ poincareEquator) ∨
      (∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩ ∉ poincareEquator) := by
    obtain ⟨γ₁, I₁, hγ₁, _, hcov₁⟩ := h.left_separatrix
    rcases isSphereIntegralCurve_poincareEquator_or_disjoint hγ₁ with heq | hn | hs
    · exact Or.inl fun v hv ↦ let ⟨t, ht, htv⟩ := hcov₁ v hv; htv ▸ heq t ht
    · exact Or.inr fun v hv hmem ↦ by
        obtain ⟨t, ht, htv⟩ := hcov₁ v hv
        have hn' := hn t ht; rw [htv] at hn'; exact hn'.2.ne' hmem.2
    · exact Or.inr fun v hv hmem ↦ by
        obtain ⟨t, ht, htv⟩ := hcov₁ v hv
        have hs' := hs t ht; rw [htv] at hs'; exact hs'.2.ne hmem.2
  have h2_dich : (∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩ ∈ poincareEquator) ∨
      (∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩ ∉ poincareEquator) := by
    obtain ⟨γ₂, I₂, hγ₂, _, hcov₂⟩ := h.bottom_separatrix
    rcases isSphereIntegralCurve_poincareEquator_or_disjoint hγ₂ with heq | hn | hs
    · exact Or.inl fun u hu ↦ let ⟨t, ht, htu⟩ := hcov₂ u hu; htu ▸ heq t ht
    · exact Or.inr fun u hu hmem ↦ by
        obtain ⟨t, ht, htu⟩ := hcov₂ u hu
        have hn' := hn t ht; rw [htu] at hn'; exact hn'.2.ne' hmem.2
    · exact Or.inr fun u hu hmem ↦ by
        obtain ⟨t, ht, htu⟩ := hcov₂ u hu
        have hs' := hs t ht; rw [htu] at hs'; exact hs'.2.ne hmem.2
  have hH_const_s : ∀ s (hs : s ∈ Set.Ioc (0 : ℝ) 1),
      MvPolynomial.eval
          ![(poincareProjInv (h ⟨(s, 1), interior_mem_canonicalHyperbolicDomain hs
              (Set.right_mem_Ioc.mpr zero_lt_one)⟩)).1,
            (poincareProjInv (h ⟨(s, 1), interior_mem_canonicalHyperbolicDomain hs
              (Set.right_mem_Ioc.mpr zero_lt_one)⟩)).2] H =
        MvPolynomial.eval
          ![(poincareProjInv (h ⟨(1, s), interior_mem_canonicalHyperbolicDomain
              (Set.right_mem_Ioc.mpr zero_lt_one) hs⟩)).1,
            (poincareProjInv (h ⟨(1, s), interior_mem_canonicalHyperbolicDomain
              (Set.right_mem_Ioc.mpr zero_lt_one) hs⟩)).2] H := by
    intro s hs
    obtain ⟨γ, I, hγ, _, hcov⟩ := h.interior_hyperbolas s hs
    have hne : ∀ t ∈ I, γ t ∉ poincareEquator := by
      rcases isSphereIntegralCurve_poincareEquator_or_disjoint hγ with heq | hn | hs'
      · exfalso
        obtain ⟨t, ht, hts⟩ := hcov s ⟨le_rfl, hs.2⟩
        have hmem := heq t ht; rw [hts] at hmem
        have heq_z : (⟨(s, s / s), hyperbola_mem_canonicalHyperbolicDomain hs ⟨le_rfl, hs.2⟩⟩ :
            canonicalHyperbolicDomain) = ⟨(s, 1), interior_mem_canonicalHyperbolicDomain hs
              (Set.right_mem_Ioc.mpr zero_lt_one)⟩ := Subtype.ext (Prod.ext rfl (div_self hs.1.ne'))
        rw [heq_z] at hmem
        exact h.interior_not_mem_equator s hs 1 (Set.right_mem_Ioc.mpr zero_lt_one) hmem
      · exact fun t ht hmem ↦ (hn t ht).2.ne' hmem.2
      · exact fun t ht hmem ↦ (hs' t ht).2.ne hmem.2
    obtain ⟨t₁, ht₁, h1⟩ := hcov s ⟨le_rfl, hs.2⟩
    obtain ⟨t₂, ht₂, h2⟩ := hcov 1 ⟨hs.2, le_rfl⟩
    have heq1 : (⟨(s, s / s), hyperbola_mem_canonicalHyperbolicDomain hs ⟨le_rfl, hs.2⟩⟩ :
        canonicalHyperbolicDomain) = ⟨(s, 1), interior_mem_canonicalHyperbolicDomain hs
          (Set.right_mem_Ioc.mpr zero_lt_one)⟩ := Subtype.ext (Prod.ext rfl (div_self hs.1.ne'))
    have heq2 : (⟨(1, s / 1), hyperbola_mem_canonicalHyperbolicDomain hs ⟨hs.2, le_rfl⟩⟩ :
        canonicalHyperbolicDomain) = ⟨(1, s), interior_mem_canonicalHyperbolicDomain
          (Set.right_mem_Ioc.mpr zero_lt_one) hs⟩ := Subtype.ext (Prod.ext rfl (div_one s))
    rw [heq1] at h1; rw [heq2] at h2; rw [← h1, ← h2]
    exact eval_const_along_hamiltonianSphere_integralCurve hγ hne ht₁ ht₂
  have hcoord : ∀ i : Fin 3, Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y i := fun i ↦
    (continuous_apply i).comp euclid3CLE.continuous
  rcases h1_dich with h1eq | h1off <;> rcases h2_dich with h2eq | h2off
  · exact False.elim (hnd ⟨h1eq, h2eq⟩)
  · exfalso
    let p₀ := h ⟨(0, 1), left_edge_mem_canonicalHyperbolicDomain
      (Set.right_mem_Ioc.mpr zero_lt_one)⟩
    let q₀ := h ⟨(1, 0), bottom_edge_mem_canonicalHyperbolicDomain
      (Set.right_mem_Ioc.mpr zero_lt_one)⟩
    have hp₀_eq : p₀ ∈ poincareEquator := h1eq 1 (Set.right_mem_Ioc.mpr zero_lt_one)
    have hq₀_off : q₀ ∉ poincareEquator := h2off 1 (Set.right_mem_Ioc.mpr zero_lt_one)
    have hq₀_y2 : q₀ 2 ≠ 0 := fun hz ↦ hq₀_off ⟨h.mapsTo_sphere _, hz⟩
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      h ⟨(1, max 0 (min t 1)), ⟨Set.right_mem_Icc.mpr zero_le_one,
        ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩⟩
    have hg_cont : Continuous g := h.continuous_toFun.comp
      ((continuous_const.prodMk
        (continuous_const.max (continuous_id.min continuous_const))).subtype_mk _)
    have hg0 : g 0 = q₀ := by dsimp [g, q₀]; congr 1; apply Subtype.ext; ext <;> simp
    have hlim_rhs : Tendsto
        (fun t ↦ MvPolynomial.eval ![(poincareProjInv (g t)).1, (poincareProjInv (g t)).2] H)
        (𝓝[>] 0)
        (𝓝 (MvPolynomial.eval ![(poincareProjInv q₀).1, (poincareProjInv q₀).2] H)) := by
      have h1 : ContinuousAt (fun t ↦ poincareProjInv (g t)) 0 :=
        (continuousOn_poincareProjInv.continuousAt ((isOpen_ne.preimage (hcoord 2)).mem_nhds
          (by rw [hg0]; exact hq₀_y2))).comp hg_cont.continuousAt
      have hc : ContinuousAt
          ((fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] H) ∘ (fun t ↦ poincareProjInv (g t)))
          0 :=
        (hasFDerivAt_eval_fin2 H _).continuousAt.comp h1
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      change Tendsto
          (fun t ↦ MvPolynomial.eval ![(poincareProjInv (g t)).1, (poincareProjInv (g t)).2] H)
          (𝓝[>] 0)
          (𝓝 (MvPolynomial.eval ![(poincareProjInv (g 0)).1, (poincareProjInv (g 0)).2] H))
        at hlim
      rwa [hg0] at hlim
    let f₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      h ⟨(max 0 (min t 1), 1), ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
        Set.right_mem_Icc.mpr zero_le_one⟩⟩
    have hf₁_cont : Continuous f₁ := h.continuous_toFun.comp
      (((continuous_const.max (continuous_id.min continuous_const)).prodMk
        continuous_const).subtype_mk _)
    have hf₁0 : f₁ 0 = p₀ := by dsimp [f₁, p₀]; congr 1; apply Subtype.ext; ext <;> simp
    have hlim_zero : Tendsto (fun t ↦ homogS2 H.totalDegree H (f₁ t)) (𝓝[>] 0) (𝓝 0) := by
      have hy2_zero : Tendsto (fun t ↦ f₁ t 2 ^ H.totalDegree) (𝓝[>] 0) (𝓝 0) := by
        have h0 : f₁ 0 2 = 0 := by rw [hf₁0]; exact hp₀_eq.2
        have ht : ContinuousAt (fun t ↦ f₁ t 2 ^ H.totalDegree) 0 :=
          ((hcoord 2).comp hf₁_cont).pow H.totalDegree |>.continuousAt
        have hlim := ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        have h0pow : f₁ 0 2 ^ H.totalDegree = 0 := by
          rw [h0, zero_pow (by omega : H.totalDegree ≠ 0)]
        change Tendsto (fun t ↦ f₁ t 2 ^ H.totalDegree) (𝓝[>] 0) (𝓝 (f₁ 0 2 ^ H.totalDegree))
          at hlim
        rwa [h0pow] at hlim
      have hmul : Tendsto (fun t ↦ f₁ t 2 ^ H.totalDegree *
          MvPolynomial.eval ![(poincareProjInv (g t)).1, (poincareProjInv (g t)).2] H)
          (𝓝[>] 0) (𝓝 0) := by
        have h' := hy2_zero.mul hlim_rhs
        rwa [zero_mul] at h'
      refine hmul.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have hft : f₁ t = h ⟨(t, 1), interior_mem_canonicalHyperbolicDomain hmem
          (Set.right_mem_Ioc.mpr zero_lt_one)⟩ := by
        dsimp [f₁]; congr 1; apply Subtype.ext; ext <;> simp [ht.1.le, ht.2.le]
      have hgt : g t = h ⟨(1, t), interior_mem_canonicalHyperbolicDomain
          (Set.right_mem_Ioc.mpr zero_lt_one) hmem⟩ := by
        dsimp [g]; congr 1; apply Subtype.ext; ext <;> simp [ht.1.le, ht.2.le]
      have hy2 : f₁ t 2 ≠ 0 := fun hz ↦
        h.interior_not_mem_equator t hmem 1 (Set.right_mem_Ioc.mpr zero_lt_one)
          ⟨h.mapsTo_sphere _, hft ▸ hz⟩
      rw [hgt, ← hH_const_s t hmem, ← hft]
      exact (eval_homogS2_of_totalDegree_le le_rfl hy2).symm
    have hlim_p0 : Tendsto (fun t ↦ homogS2 H.totalDegree H (f₁ t)) (𝓝[>] 0)
        (𝓝 (homogS2 H.totalDegree H p₀)) := by
      have hlim := (((continuous_homogS2 H.totalDegree H).comp
        hf₁_cont).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      change Tendsto (fun t ↦ homogS2 H.totalDegree H (f₁ t)) (𝓝[>] 0)
          (𝓝 (homogS2 H.totalDegree H (f₁ 0))) at hlim
      rwa [hf₁0] at hlim
    have hHm0 : MvPolynomial.eval ![p₀ 0, p₀ 1]
        (MvPolynomial.homogeneousComponent H.totalDegree H) = 0 := by
      rw [← eval_homogS2_at_equator H.totalDegree H hp₀_eq.2]
      exact tendsto_nhds_unique hlim_p0 hlim_zero
    obtain ⟨γ₁, I₁, _, hns₁, hcov₁⟩ := h.left_separatrix
    obtain ⟨t₁, ht₁, htp0⟩ := hcov₁ 1 (Set.right_mem_Ioc.mpr zero_lt_one)
    apply hns₁ t₁ ht₁; rw [htp0]
    exact (hamiltonianSphereVF_eq_zero_at_equator_iff hm hp₀_eq).mpr hHm0
  · exfalso
    let p₀ := h ⟨(0, 1), left_edge_mem_canonicalHyperbolicDomain
      (Set.right_mem_Ioc.mpr zero_lt_one)⟩
    let q₀ := h ⟨(1, 0), bottom_edge_mem_canonicalHyperbolicDomain
      (Set.right_mem_Ioc.mpr zero_lt_one)⟩
    have hp₀_off : p₀ ∉ poincareEquator := h1off 1 (Set.right_mem_Ioc.mpr zero_lt_one)
    have hq₀_eq : q₀ ∈ poincareEquator := h2eq 1 (Set.right_mem_Ioc.mpr zero_lt_one)
    have hp₀_y2 : p₀ 2 ≠ 0 := fun hz ↦ hp₀_off ⟨h.mapsTo_sphere _, hz⟩
    let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      h ⟨(max 0 (min t 1), 1), ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
        Set.right_mem_Icc.mpr zero_le_one⟩⟩
    have hg_cont : Continuous g := h.continuous_toFun.comp
      (((continuous_const.max (continuous_id.min continuous_const)).prodMk
        continuous_const).subtype_mk _)
    have hg0 : g 0 = p₀ := by dsimp [g, p₀]; congr 1; apply Subtype.ext; ext <;> simp
    have hlim_lhs : Tendsto
        (fun t ↦ MvPolynomial.eval ![(poincareProjInv (g t)).1, (poincareProjInv (g t)).2] H)
        (𝓝[>] 0)
        (𝓝 (MvPolynomial.eval ![(poincareProjInv p₀).1, (poincareProjInv p₀).2] H)) := by
      have h1 : ContinuousAt (fun t ↦ poincareProjInv (g t)) 0 :=
        (continuousOn_poincareProjInv.continuousAt ((isOpen_ne.preimage (hcoord 2)).mem_nhds
          (by rw [hg0]; exact hp₀_y2))).comp hg_cont.continuousAt
      have hc : ContinuousAt
          ((fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] H) ∘ (fun t ↦ poincareProjInv (g t)))
          0 :=
        (hasFDerivAt_eval_fin2 H _).continuousAt.comp h1
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      change Tendsto
          (fun t ↦ MvPolynomial.eval ![(poincareProjInv (g t)).1, (poincareProjInv (g t)).2] H)
          (𝓝[>] 0)
          (𝓝 (MvPolynomial.eval ![(poincareProjInv (g 0)).1, (poincareProjInv (g 0)).2] H))
        at hlim
      rwa [hg0] at hlim
    let f₂ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      h ⟨(1, max 0 (min t 1)), ⟨Set.right_mem_Icc.mpr zero_le_one,
        ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩⟩
    have hf₂_cont : Continuous f₂ := h.continuous_toFun.comp
      ((continuous_const.prodMk
        (continuous_const.max (continuous_id.min continuous_const))).subtype_mk _)
    have hf₂0 : f₂ 0 = q₀ := by dsimp [f₂, q₀]; congr 1; apply Subtype.ext; ext <;> simp
    have hlim_zero : Tendsto (fun t ↦ homogS2 H.totalDegree H (f₂ t)) (𝓝[>] 0) (𝓝 0) := by
      have hy2_zero : Tendsto (fun t ↦ f₂ t 2 ^ H.totalDegree) (𝓝[>] 0) (𝓝 0) := by
        have h0 : f₂ 0 2 = 0 := by rw [hf₂0]; exact hq₀_eq.2
        have ht : ContinuousAt (fun t ↦ f₂ t 2 ^ H.totalDegree) 0 :=
          ((hcoord 2).comp hf₂_cont).pow H.totalDegree |>.continuousAt
        have hlim := ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        have h0pow : f₂ 0 2 ^ H.totalDegree = 0 := by
          rw [h0, zero_pow (by omega : H.totalDegree ≠ 0)]
        change Tendsto (fun t ↦ f₂ t 2 ^ H.totalDegree) (𝓝[>] 0) (𝓝 (f₂ 0 2 ^ H.totalDegree))
          at hlim
        rwa [h0pow] at hlim
      have hmul : Tendsto (fun t ↦ f₂ t 2 ^ H.totalDegree *
          MvPolynomial.eval ![(poincareProjInv (g t)).1, (poincareProjInv (g t)).2] H)
          (𝓝[>] 0) (𝓝 0) := by
        have h' := hy2_zero.mul hlim_lhs
        rwa [zero_mul] at h'
      refine hmul.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      have hft : f₂ t = h ⟨(1, t), interior_mem_canonicalHyperbolicDomain
          (Set.right_mem_Ioc.mpr zero_lt_one) hmem⟩ := by
        dsimp [f₂]; congr 1; apply Subtype.ext; ext <;> simp [ht.1.le, ht.2.le]
      have hgt : g t = h ⟨(t, 1), interior_mem_canonicalHyperbolicDomain
          hmem (Set.right_mem_Ioc.mpr zero_lt_one)⟩ := by
        dsimp [g]; congr 1; apply Subtype.ext; ext <;> simp [ht.1.le, ht.2.le]
      have hy2 : f₂ t 2 ≠ 0 := fun hz ↦
        h.interior_not_mem_equator 1 (Set.right_mem_Ioc.mpr zero_lt_one) t hmem
          ⟨h.mapsTo_sphere _, hft ▸ hz⟩
      rw [hgt, hH_const_s t hmem, ← hft]
      exact (eval_homogS2_of_totalDegree_le le_rfl hy2).symm
    have hlim_q0 : Tendsto (fun t ↦ homogS2 H.totalDegree H (f₂ t)) (𝓝[>] 0)
        (𝓝 (homogS2 H.totalDegree H q₀)) := by
      have hlim := (((continuous_homogS2 H.totalDegree H).comp
        hf₂_cont).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      change Tendsto (fun t ↦ homogS2 H.totalDegree H (f₂ t)) (𝓝[>] 0)
          (𝓝 (homogS2 H.totalDegree H (f₂ 0))) at hlim
      rwa [hf₂0] at hlim
    have hHm0 : MvPolynomial.eval ![q₀ 0, q₀ 1]
        (MvPolynomial.homogeneousComponent H.totalDegree H) = 0 := by
      rw [← eval_homogS2_at_equator H.totalDegree H hq₀_eq.2]
      exact tendsto_nhds_unique hlim_q0 hlim_zero
    obtain ⟨γ₂, I₂, _, hns₂, hcov₂⟩ := h.bottom_separatrix
    obtain ⟨t₂, ht₂, htq0⟩ := hcov₂ 1 (Set.right_mem_Ioc.mpr zero_lt_one)
    apply hns₂ t₂ ht₂; rw [htq0]
    exact (hamiltonianSphereVF_eq_zero_at_equator_iff hm hq₀_eq).mpr hHm0
  · exact ⟨h1off, h2off⟩

/-- A non-degenerate hyperbolic sector of `∇H^⊥` maps `[0, 1]² \ {(0, 0)}` into a single open
hemisphere (`y₂ > 0` or `y₂ < 0`). -/
theorem hamiltonian_sector_constant_hemisphere_sign {H : MvPolynomial (Fin 2) ℝ}
    {q : EuclideanSpace ℝ (Fin 3)}
    (h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q)
    (hnd : ¬ h.IsDegenerate) :
    ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧
      ∀ z : canonicalHyperbolicDomain, z.1 ≠ (0, 0) → 0 < s₀ * h z 2 := by
  obtain ⟨h1off, h2off⟩ := hamiltonian_sector_edges_not_equator h hnd
  have hcoord : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 :=
    (continuous_apply 2).comp euclid3CLE.continuous
  let intDom : Set canonicalHyperbolicDomain :=
    {z | z.1.1 ∈ Set.Ioc (0 : ℝ) 1 ∧ z.1.2 ∈ Set.Ioc (0 : ℝ) 1}
  have hint_conn : IsConnected (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1) :=
    (isConnected_Ioc zero_lt_one).prod (isConnected_Ioc zero_lt_one)
  have hint_pre : IsPreconnected intDom := by
    have heq : Subtype.val '' intDom = Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1 := by
      ext p; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hp; exact ⟨⟨p, interior_mem_canonicalHyperbolicDomain hp.1 hp.2⟩, hp, rfl⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, heq]
    exact hint_conn.isPreconnected
  have hz_ne_int : ∀ z ∈ intDom, h z 2 ≠ 0 := fun z hz h0 ↦
    h.interior_not_mem_equator z.1.1 hz.1 z.1.2 hz.2 ⟨h.mapsTo_sphere z, h0⟩
  have h1_mem : (⟨((1 : ℝ), 1), interior_mem_canonicalHyperbolicDomain
      (Set.right_mem_Ioc.mpr zero_lt_one) (Set.right_mem_Ioc.mpr zero_lt_one)⟩ :
      canonicalHyperbolicDomain) ∈ intDom :=
    ⟨Set.right_mem_Ioc.mpr zero_lt_one, Set.right_mem_Ioc.mpr zero_lt_one⟩
  have hcont : Continuous fun z : canonicalHyperbolicDomain ↦ h z 2 :=
    hcoord.comp h.continuous_toFun
  have hs_int : ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧ ∀ z ∈ intDom, 0 < s₀ * h z 2 := by
    have hval_ne := hz_ne_int _ h1_mem
    rcases lt_or_gt_of_ne hval_ne with hneg | hpos
    · refine ⟨-1, Or.inr rfl, fun z hz ↦ ?_⟩
      have hneg_z : h z 2 < 0 := by
        by_contra hge; push Not at hge
        have h0mem : (0 : ℝ) ∈ (fun w : canonicalHyperbolicDomain ↦ h w 2) '' intDom :=
          (hint_pre.image (fun w ↦ h w 2) hcont.continuousOn).Icc_subset
            ⟨_, h1_mem, rfl⟩ ⟨z, hz, rfl⟩ ⟨hneg.le, hge⟩
        obtain ⟨w, hw, hw0⟩ := h0mem
        exact hz_ne_int w hw hw0
      linarith
    · refine ⟨1, Or.inl rfl, fun z hz ↦ ?_⟩
      have hpos_z : 0 < h z 2 := by
        by_contra hle; push Not at hle
        have h0mem : (0 : ℝ) ∈ (fun w : canonicalHyperbolicDomain ↦ h w 2) '' intDom :=
          (hint_pre.image (fun w ↦ h w 2) hcont.continuousOn).Icc_subset
            ⟨z, hz, rfl⟩ ⟨_, h1_mem, rfl⟩ ⟨hle, hpos.le⟩
        obtain ⟨w, hw, hw0⟩ := h0mem
        exact hz_ne_int w hw hw0
      linarith
  obtain ⟨s₀, hs₀, hs_int⟩ := hs_int
  refine ⟨s₀, hs₀, fun ⟨⟨u, v⟩, huv⟩ hne0 ↦ ?_⟩
  have hnneg : ∀ z : canonicalHyperbolicDomain, 0 ≤ s₀ * h z 2 := fun z ↦ by
    have hcl : z ∈ closure intDom := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min 1 (ε / 2)
      have hδpos : 0 < δ := lt_min zero_lt_one (half_pos hε)
      let u' := if z.1.1 = 0 then δ else z.1.1
      let v' := if z.1.2 = 0 then δ else z.1.2
      have hu' : u' ∈ Set.Ioc (0 : ℝ) 1 := by
        dsimp [u']; split_ifs with h0
        · exact ⟨hδpos, min_le_left _ _⟩
        · exact ⟨lt_of_le_of_ne z.2.1.1 (Ne.symm h0), z.2.1.2⟩
      have hv' : v' ∈ Set.Ioc (0 : ℝ) 1 := by
        dsimp [v']; split_ifs with h0
        · exact ⟨hδpos, min_le_left _ _⟩
        · exact ⟨lt_of_le_of_ne z.2.2.1 (Ne.symm h0), z.2.2.2⟩
      refine ⟨⟨(u', v'), interior_mem_canonicalHyperbolicDomain hu' hv'⟩, ⟨hu', hv'⟩, ?_⟩
      change dist (z.1 : ℝ × ℝ) (u', v') < ε
      rw [Prod.dist_eq]
      have hd1 : dist z.1.1 u' < ε := by
        dsimp [u']; split_ifs with h0
        · rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hδpos]
          exact (min_le_right _ _).trans_lt (half_lt_self hε)
        · simpa using hε
      have hd2 : dist z.1.2 v' < ε := by
        dsimp [v']; split_ifs with h0
        · rw [h0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hδpos]
          exact (min_le_right _ _).trans_lt (half_lt_self hε)
        · simpa using hε
      exact max_lt hd1 hd2
    have hcont_s : Continuous fun w : canonicalHyperbolicDomain ↦ s₀ * h w 2 :=
      continuous_const.mul hcont
    exact (isClosed_Ici.preimage hcont_s).closure_subset_iff.mpr
      (fun w hw ↦ (hs_int w hw).le) hcl
  have hle0 := hnneg ⟨(u, v), huv⟩
  refine lt_of_le_of_ne hle0 (Ne.symm ?_)
  intro h0
  have hy2 : h ⟨(u, v), huv⟩ 2 = 0 := by
    rcases hs₀ with rfl | rfl <;> linarith
  have hmem : h ⟨(u, v), huv⟩ ∈ poincareEquator := ⟨h.mapsTo_sphere _, hy2⟩
  rcases eq_or_lt_of_le huv.1.1 with hu0 | hu_pos <;>
    rcases eq_or_lt_of_le huv.2.1 with hv0 | hv_pos
  · exact hne0 (Prod.ext hu0.symm hv0.symm)
  · have hu0' : u = 0 := hu0.symm; subst hu0'
    exact h1off v ⟨hv_pos, huv.2.2⟩ hmem
  · have hv0' : v = 0 := hv0.symm; subst hv0'
    exact h2off u ⟨hu_pos, huv.1.2⟩ hmem
  · exact h.interior_not_mem_equator u ⟨hu_pos, huv.1.2⟩ v ⟨hv_pos, huv.2.2⟩ hmem

/-- **Proposition 3.6 of `[BFM_S]` (Part 1 — Same Fiber)**:
Let `H : MvPolynomial (Fin 2) ℝ` be a planar polynomial and `h` a non-degenerate hyperbolic sector
of an infinite equilibrium `q ∈ poincareEquator` of `∇H^⊥`. Then both boundary separatrices of `h`
avoid `poincareEquator` and project under `poincareProjInv` into a single fiber `H ⁻¹' {c}`. -/
theorem hamiltonian_nondegenerate_hyperbolic_sector_same_fiber {H : MvPolynomial (Fin 2) ℝ}
    {q : EuclideanSpace ℝ (Fin 3)}
    (h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q)
    (hnd : ¬ h.IsDegenerate) :
    ∃ c : ℝ,
      (∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩ ∉ poincareEquator ∧
        MvPolynomial.eval ![(poincareProjInv
          (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).1,
          (poincareProjInv
          (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).2] H = c) ∧
      (∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩ ∉ poincareEquator ∧
        MvPolynomial.eval ![(poincareProjInv
          (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).1,
          (poincareProjInv
          (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).2] H = c) := by
  obtain ⟨h1off, h2off⟩ := hamiltonian_sector_edges_not_equator h hnd
  obtain ⟨γ₁, I₁, hγ₁, _, hcov₁⟩ := h.left_separatrix
  obtain ⟨γ₂, I₂, hγ₂, _, hcov₂⟩ := h.bottom_separatrix
  have hne₁ : ∀ t ∈ I₁, γ₁ t ∉ poincareEquator := by
    rcases isSphereIntegralCurve_poincareEquator_or_disjoint hγ₁ with heq | hn | hs
    · exfalso
      obtain ⟨t, ht, htv⟩ := hcov₁ 1 (Set.right_mem_Ioc.mpr zero_lt_one)
      exact h1off 1 (Set.right_mem_Ioc.mpr zero_lt_one) (htv ▸ heq t ht)
    · exact fun t ht hm ↦ (hn t ht).2.ne' hm.2
    · exact fun t ht hm ↦ (hs t ht).2.ne hm.2
  have hne₂ : ∀ t ∈ I₂, γ₂ t ∉ poincareEquator := by
    rcases isSphereIntegralCurve_poincareEquator_or_disjoint hγ₂ with heq | hn | hs
    · exfalso
      obtain ⟨t, ht, htu⟩ := hcov₂ 1 (Set.right_mem_Ioc.mpr zero_lt_one)
      exact h2off 1 (Set.right_mem_Ioc.mpr zero_lt_one) (htu ▸ heq t ht)
    · exact fun t ht hm ↦ (hn t ht).2.ne' hm.2
    · exact fun t ht hm ↦ (hs t ht).2.ne hm.2
  let p₀ := h ⟨(0, 1), left_edge_mem_canonicalHyperbolicDomain
    (Set.right_mem_Ioc.mpr zero_lt_one)⟩
  let q₀ := h ⟨(1, 0), bottom_edge_mem_canonicalHyperbolicDomain
    (Set.right_mem_Ioc.mpr zero_lt_one)⟩
  let c₁ := MvPolynomial.eval ![(poincareProjInv p₀).1, (poincareProjInv p₀).2] H
  let c₂ := MvPolynomial.eval ![(poincareProjInv q₀).1, (poincareProjInv q₀).2] H
  have hc₁_all : ∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
      MvPolynomial.eval ![(poincareProjInv
        (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).1,
        (poincareProjInv
        (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).2] H = c₁ := by
    intro v hv
    obtain ⟨t, ht, htv⟩ := hcov₁ v hv
    obtain ⟨t₀, ht₀, htp⟩ := hcov₁ 1 (Set.right_mem_Ioc.mpr zero_lt_one)
    simpa only [c₁, htv, htp] using
      eval_const_along_hamiltonianSphere_integralCurve hγ₁ hne₁ ht ht₀
  have hc₂_all : ∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
      MvPolynomial.eval ![(poincareProjInv
        (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).1,
        (poincareProjInv
        (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).2] H = c₂ := by
    intro u hu
    obtain ⟨t, ht, htu⟩ := hcov₂ u hu
    obtain ⟨t₀, ht₀, htq⟩ := hcov₂ 1 (Set.right_mem_Ioc.mpr zero_lt_one)
    simpa only [c₂, htu, htq] using
      eval_const_along_hamiltonianSphere_integralCurve hγ₂ hne₂ ht ht₀
  have hc₁_eq_c₂ : c₁ = c₂ := by
    have hp₀_y2 : p₀ 2 ≠ 0 := fun hz ↦
      h1off 1 (Set.right_mem_Ioc.mpr zero_lt_one) ⟨h.mapsTo_sphere _, hz⟩
    have hq₀_y2 : q₀ 2 ≠ 0 := fun hz ↦
      h2off 1 (Set.right_mem_Ioc.mpr zero_lt_one) ⟨h.mapsTo_sphere _, hz⟩
    have hcoord2 : Continuous fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 :=
      (continuous_apply 2).comp euclid3CLE.continuous
    let f₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      h ⟨(max 0 (min t 1), 1), ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
        Set.right_mem_Icc.mpr zero_le_one⟩⟩
    let f₂ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      h ⟨(1, max 0 (min t 1)), ⟨Set.right_mem_Icc.mpr zero_le_one,
        ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩⟩
    have hf₁ : Continuous f₁ := h.continuous_toFun.comp
      (((continuous_const.max (continuous_id.min continuous_const)).prodMk
        continuous_const).subtype_mk _)
    have hf₂ : Continuous f₂ := h.continuous_toFun.comp
      ((continuous_const.prodMk
        (continuous_const.max (continuous_id.min continuous_const))).subtype_mk _)
    have h0eq₁ : f₁ 0 = p₀ := by dsimp [f₁, p₀]; congr 1; apply Subtype.ext; ext <;> simp
    have h0eq₂ : f₂ 0 = q₀ := by dsimp [f₂, q₀]; congr 1; apply Subtype.ext; ext <;> simp
    have hlim₁ : Tendsto (fun t ↦
        MvPolynomial.eval ![(poincareProjInv (f₁ t)).1, (poincareProjInv (f₁ t)).2] H)
        (𝓝[>] 0) (𝓝 c₁) := by
      have h1 : ContinuousAt (fun t ↦ poincareProjInv (f₁ t)) 0 :=
        (continuousOn_poincareProjInv.continuousAt
          ((isOpen_ne.preimage hcoord2).mem_nhds (by rw [h0eq₁]; exact hp₀_y2))).comp
            hf₁.continuousAt
      have hc : ContinuousAt
          ((fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] H) ∘ (fun t ↦ poincareProjInv (f₁ t)))
          0 :=
        (hasFDerivAt_eval_fin2 H _).continuousAt.comp h1
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      change Tendsto
          (fun t ↦ MvPolynomial.eval ![(poincareProjInv (f₁ t)).1, (poincareProjInv (f₁ t)).2] H)
          (𝓝[>] 0)
          (𝓝 (MvPolynomial.eval ![(poincareProjInv (f₁ 0)).1, (poincareProjInv (f₁ 0)).2] H))
        at hlim
      rwa [h0eq₁] at hlim
    have hlim₂ : Tendsto (fun t ↦
        MvPolynomial.eval ![(poincareProjInv (f₂ t)).1, (poincareProjInv (f₂ t)).2] H)
        (𝓝[>] 0) (𝓝 c₂) := by
      have h1 : ContinuousAt (fun t ↦ poincareProjInv (f₂ t)) 0 :=
        (continuousOn_poincareProjInv.continuousAt
          ((isOpen_ne.preimage hcoord2).mem_nhds (by rw [h0eq₂]; exact hq₀_y2))).comp
            hf₂.continuousAt
      have hc : ContinuousAt
          ((fun x : ℝ × ℝ ↦ MvPolynomial.eval ![x.1, x.2] H) ∘ (fun t ↦ poincareProjInv (f₂ t)))
          0 :=
        (hasFDerivAt_eval_fin2 H _).continuousAt.comp h1
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      change Tendsto
          (fun t ↦ MvPolynomial.eval ![(poincareProjInv (f₂ t)).1, (poincareProjInv (f₂ t)).2] H)
          (𝓝[>] 0)
          (𝓝 (MvPolynomial.eval ![(poincareProjInv (f₂ 0)).1, (poincareProjInv (f₂ 0)).2] H))
        at hlim
      rwa [h0eq₂] at hlim
    have heq_ev : (fun t ↦ MvPolynomial.eval ![(poincareProjInv (f₁ t)).1,
          (poincareProjInv (f₁ t)).2] H) =ᶠ[𝓝[>] 0]
        (fun t ↦ MvPolynomial.eval ![(poincareProjInv (f₂ t)).1,
          (poincareProjInv (f₂ t)).2] H) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
      obtain ⟨γ, I, hγ, _, hcov⟩ := h.interior_hyperbolas t hmem
      have hne : ∀ s ∈ I, γ s ∉ poincareEquator := by
        rcases isSphereIntegralCurve_poincareEquator_or_disjoint hγ with heq | hn | hs'
        · exfalso
          obtain ⟨s, hs, hst⟩ := hcov t ⟨le_rfl, hmem.2⟩
          have hm := heq s hs; rw [hst] at hm
          have heq_z : (⟨(t, t / t), hyperbola_mem_canonicalHyperbolicDomain hmem
              ⟨le_rfl, hmem.2⟩⟩ : canonicalHyperbolicDomain) =
              ⟨(t, 1), interior_mem_canonicalHyperbolicDomain hmem
                (Set.right_mem_Ioc.mpr zero_lt_one)⟩ :=
            Subtype.ext (Prod.ext rfl (div_self ht.1.ne'))
          rw [heq_z] at hm
          exact h.interior_not_mem_equator t hmem 1 (Set.right_mem_Ioc.mpr zero_lt_one) hm
        · exact fun s hs hm ↦ (hn s hs).2.ne' hm.2
        · exact fun s hs hm ↦ (hs' s hs).2.ne hm.2
      obtain ⟨s₁, hs₁, h1⟩ := hcov t ⟨le_rfl, hmem.2⟩
      obtain ⟨s₂, hs₂, h2⟩ := hcov 1 ⟨hmem.2, le_rfl⟩
      have hf₁t : f₁ t = γ s₁ := by
        dsimp [f₁]; rw [h1]; congr 1; apply Subtype.ext; ext <;>
          simp [ht.1.le, ht.2.le, div_self ht.1.ne']
      have hf₂t : f₂ t = γ s₂ := by
        dsimp [f₂]; rw [h2]; congr 1; apply Subtype.ext; ext <;>
          simp [ht.1.le, ht.2.le]
      rw [hf₁t, hf₂t]
      exact eval_const_along_hamiltonianSphere_integralCurve hγ hne hs₁ hs₂
    exact tendsto_nhds_unique (hlim₁.congr' heq_ev) hlim₂
  exact ⟨c₁, fun v hv ↦ ⟨h1off v hv, hc₁_all v hv⟩,
    fun u hu ↦ ⟨h2off u hu, (hc₂_all u hu).trans hc₁_eq_c₂.symm⟩⟩

/-- Dot-notation alias for `hamiltonian_nondegenerate_hyperbolic_sector_same_fiber`. -/
theorem PoincareHyperbolicSector.same_fiber {H : MvPolynomial (Fin 2) ℝ}
    {q : EuclideanSpace ℝ (Fin 3)}
    (h : PoincareHyperbolicSector (-MvPolynomial.pderiv 1 H) (MvPolynomial.pderiv 0 H)
      (hamiltonianSphereDeg H) q)
    (hnd : ¬ h.IsDegenerate) :
    ∃ c : ℝ,
      (∀ v (hv : v ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩ ∉ poincareEquator ∧
        MvPolynomial.eval ![(poincareProjInv
          (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).1,
          (poincareProjInv
          (h ⟨(0, v), left_edge_mem_canonicalHyperbolicDomain hv⟩)).2] H = c) ∧
      (∀ u (hu : u ∈ Set.Ioc (0 : ℝ) 1),
        h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩ ∉ poincareEquator ∧
        MvPolynomial.eval ![(poincareProjInv
          (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).1,
          (poincareProjInv
          (h ⟨(u, 0), bottom_edge_mem_canonicalHyperbolicDomain hu⟩)).2] H = c) :=
  hamiltonian_nondegenerate_hyperbolic_sector_same_fiber h hnd

end HyperbolicSectorsAndCommonFiber

end Dynamics
