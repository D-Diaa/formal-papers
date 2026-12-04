/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.BoothbyWang
public import TauCeti.Analysis.Matrix.SymplecticGroup.ConleyZehnder
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Geometry.Contact.Sphere

import Mathlib.Algebra.Ring.Periodic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Homotopy.Product
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.HermitianSignature.Basic
import TauCeti.Analysis.Matrix.SymplecticGroup.Graph
import TauCeti.Analysis.Matrix.SymplecticGroup.Maslov
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov
import TauCeti.Analysis.Matrix.UnitaryGroup.Maslov.Localization
import TauCeti.Basic.Real.Sign
import TauCeti.Geometry.Contact.Reeb
import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Manifold.DifferentialForm.Plane.XDy
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.LinearAlgebra.Matrix.Signature
import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.TotallyReal.Euclidean
import TauCeti.Topology.Algebra.Matrix.Realify
import TauCeti.Topology.Algebra.SymplecticGroup
import TauCeti.Topology.Circle.Degree

/-!
# Robbin–Salamon Index Calculus and Circle-Bundle Reeb Iterate Indices

This module develops the Robbin–Salamon Maslov index calculus on `TauCeti.GLSymplectic n ℝ`,
its applications to Boothby–Wang / prequantization circle bundles and Kwon–van Koert / McLean
adjunction discrepancy asymptotics, and symplectic trivialization comparison at common orbit
multiples. All theorems are proved under standard Lean axioms. Positive non-vacuity witnesses
for sphere, hypersurface-complement, and Boothby–Wang fiber Reeb orbits are verified as
`private` theorems, while negative sharpness witnesses are exposed as public theorems.

## Main definitions

* `PaperLib.LowDimTopology.Contact.robbinSalamonIndex`: Robbin–Salamon path index
  `-conleyZehnderIndex Ψ` on `TauCeti.GLSymplectic n ℝ`.
* `PaperLib.LowDimTopology.Contact.upperShear`, `PaperLib.LowDimTopology.Contact.lowerShear`,
  `PaperLib.LowDimTopology.Contact.upperShearPath`,
  `PaperLib.LowDimTopology.Contact.lowerShearPath`: upper and lower symplectic shear matrices
  and continuous paths from `1`.
* `PaperLib.LowDimTopology.Contact.unitaryDiagonalAnglePath`,
  `PaperLib.LowDimTopology.Contact.unitaryIterateLoop`,
  `PaperLib.LowDimTopology.Contact.symplecticIterateLoop`,
  `PaperLib.LowDimTopology.Contact.iterateUnitaryLoop`,
  `PaperLib.LowDimTopology.Contact.iterateSymplecticLoop`: diagonal unitary angle paths,
  `k`-fold return loops, and iterated path concatenations.
* `PaperLib.LowDimTopology.Contact.stdComplexSymplecticForm`,
  `PaperLib.LowDimTopology.Contact.hopfReebCurve`,
  `PaperLib.LowDimTopology.Contact.detShiftLoop`,
  `PaperLib.LowDimTopology.Contact.meridianRotationWeights`: standard complex symplectic form on
  `ℂ^{n+1}`, Hopf Reeb orbits on `S^{2n+1}`, determinant-shift loops, and meridian weights.

## Main results

* `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_catenation_loopShift`: fixed-endpoint
  homotopy invariance, path catenation additivity, symplectic direct-sum additivity, and
  left/right symplectic and unitary loop-winding shift laws.
* `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_map_ofUnitary_diagonal`,
  `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_map_ofUnitary_rotation`,
  `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_map_ofUnitary_halfTurn`,
  `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_map_ofUnitary_fullTurn`,
  `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_map_ofUnitary_arctan`: diagonal unitary
  path, rotation, half/full-turn, and arctangent index formulas.
* `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_map_ofUnitary_iterate_angle`,
  `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_map_ofUnitary_iterate_turns`,
  `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_map_ofUnitary_iterate_turns_of_int`:
  iterated unitary rotation index formulas.
* `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_upperShearPath`,
  `PaperLib.LowDimTopology.Contact.robbinSalamonIndex_lowerShearPath`: crossing-form shear
  normalizations via the Souriau–Cayley Maslov signature formula.
* `PaperLib.LowDimTopology.Contact.unitaryCircleBundle_iterateReebIndex_linear`,
  `PaperLib.LowDimTopology.Contact.boothbyWang_iterateFiberCurve_action`,
  `PaperLib.LowDimTopology.Contact.sphereReeb_iterateIndex_eq`: linear iterate index laws on
  unitary circle bundles, Boothby–Wang contactizations, and odd-dimensional spheres.
* `PaperLib.LowDimTopology.Contact.adjunctionDiscrepancy_iterateReebIndex`,
  `PaperLib.LowDimTopology.Contact.adjunctionDiscrepancy_iterateReebIndex_of_dvd`,
  `PaperLib.LowDimTopology.Contact.projHypersurface_iterateReebIndex`: Kwon–van Koert / McLean
  adjunction and discrepancy index formulas and projective hypersurface specializations.
* `PaperLib.LowDimTopology.Contact.trivializationChange_commonMultiple_indexEq`,
  `PaperLib.LowDimTopology.Contact.trivializationChange_lcm_indexEq`: symplectic trivialization
  comparison at common orbit multiples and least common multiples.
* `PaperLib.LowDimTopology.Contact.not_robbinSalamonIndex_mul_eq_of_nonzero_degree`,
  `PaperLib.LowDimTopology.Contact.not_robbinSalamonIndex_iterate_linear_of_non_int`: negative
  sharpness witnesses for nonzero-degree trivialization shifts and non-integer turns.

## References

* J. Robbin and D. Salamon, *The Maslov index for paths*, Topology **32** (1993), no. 4,
  827–844, `doi:10.1016/0040-9383(93)90052-w`.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Communications on Pure and Applied Mathematics **45** (1992), no. 10,
  1303–1360, `doi:10.1002/cpa.3160451004`.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford Mathematical Monographs,
  Oxford University Press, New York, 1995, Chapter 2, §§2.2–2.3,
  `doi:10.1093/oso/9780198511779.001.0001`.
* Y. Long, *Index Theory for Symplectic Paths with Applications*, Progress in Mathematics **207**,
  Birkhäuser Verlag, Basel, 2002, `doi:10.1007/978-3-0348-8175-3`.
* F. Bourgeois, *A Morse-Bott approach to contact homology*, in *Symplectic and Contact Topology:
  Interactions and Perspectives* (Toronto, ON/Montreal, QC, 2001), Fields Institute
  Communications **35**, American Mathematical Society, Providence, RI, 2003, 55–77,
  `doi:10.1090/fic/035/03`.
* M. Kwon and O. van Koert, *Brieskorn manifolds in contact topology*, Bulletin of the London
  Mathematical Society **48** (2016), no. 2, 173–241, `doi:10.1112/blms/bdv088`.
* M. McLean, *Reeb orbits and the minimal discrepancy of an isolated singularity*, Inventiones
  mathematicae **204** (2016), no. 2, 505–594, `doi:10.1007/s00222-015-0620-x`.
-/

public section

namespace PaperLib.LowDimTopology.Contact

open Complex Filter Matrix Matrix.UnitaryGroup TauCeti TauCeti.GLSymplectic
open scoped Topology unitInterval

/-! ### 1. Robbin–Salamon Path Index Calculus -/

section RobbinSalamonCalculus

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The **Robbin–Salamon index** of a path `Ψ : Path A B` of symplectic matrices, defined with
the Robbin–Salamon (Topology 1993) sign convention `-TauCeti.GLSymplectic.conleyZehnderIndex Ψ`,
so that small counterclockwise rotations `t ↦ e^{i α t}` (`0 < α < 2π`) on `ℝ²` have index
`+1`, half-turns `e^{i π t}` on `ℝ^{2n}` have index `+n`, and full turns `e^{2π i t}` have
index `+2n`. -/
noncomputable def robbinSalamonIndex {A B : GLSymplectic n ℝ} (Ψ : Path A B) : ℝ :=
  -conleyZehnderIndex Ψ

/-- Definitional unfolding of `robbinSalamonIndex`. -/
theorem robbinSalamonIndex_def {A B : GLSymplectic n ℝ} (Ψ : Path A B) :
    robbinSalamonIndex Ψ = -conleyZehnderIndex Ψ :=
  (rfl)

/-- The constant path has Robbin–Salamon index zero. -/
@[simp]
theorem robbinSalamonIndex_refl (A : GLSymplectic n ℝ) :
    robbinSalamonIndex (Path.refl A) = 0 := by
  rw [robbinSalamonIndex_def, conleyZehnderIndex_refl, neg_zero]

/-- **Catenation.** The Robbin–Salamon index is additive under path concatenation. -/
@[simp]
theorem robbinSalamonIndex_trans {A B C : GLSymplectic n ℝ} (Ψ₁ : Path A B) (Ψ₂ : Path B C) :
    robbinSalamonIndex (Ψ₁.trans Ψ₂) = robbinSalamonIndex Ψ₁ + robbinSalamonIndex Ψ₂ := by
  rw [robbinSalamonIndex_def, conleyZehnderIndex_trans, robbinSalamonIndex_def,
    robbinSalamonIndex_def]
  ring

/-- Reversing a path negates its Robbin–Salamon index. -/
@[simp]
theorem robbinSalamonIndex_symm {A B : GLSymplectic n ℝ} (Ψ : Path A B) :
    robbinSalamonIndex Ψ.symm = -robbinSalamonIndex Ψ := by
  rw [robbinSalamonIndex_def, conleyZehnderIndex_symm, robbinSalamonIndex_def, neg_neg]

/-- Congruence of the Robbin–Salamon index under pointwise equality of paths. -/
theorem robbinSalamonIndex_congr {A B A' B' : GLSymplectic n ℝ} (Ψ : Path A B)
    (Ψ' : Path A' B') (h : ∀ t, Ψ t = Ψ' t) :
    robbinSalamonIndex Ψ = robbinSalamonIndex Ψ' := by
  rw [robbinSalamonIndex_def, robbinSalamonIndex_def, conleyZehnderIndex_congr Ψ Ψ' h]

/-- Casting the endpoints of a path preserves its Robbin–Salamon index. -/
@[simp]
theorem robbinSalamonIndex_cast {A B A' B' : GLSymplectic n ℝ} (Ψ : Path A B)
    (hA : A' = A) (hB : B' = B) :
    robbinSalamonIndex (Ψ.cast hA hB) = robbinSalamonIndex Ψ :=
  robbinSalamonIndex_congr (Ψ.cast hA hB) Ψ fun _ ↦ rfl

/-- **Homotopy invariance.** Paths of symplectic matrices homotopic relative to fixed endpoints
have the same Robbin–Salamon index. -/
theorem robbinSalamonIndex_eq_of_homotopic {A B : GLSymplectic n ℝ} {Ψ₀ Ψ₁ : Path A B}
    (h : Ψ₀.Homotopic Ψ₁) : robbinSalamonIndex Ψ₀ = robbinSalamonIndex Ψ₁ := by
  rw [robbinSalamonIndex_def, robbinSalamonIndex_def, conleyZehnderIndex_eq_of_homotopic h]

/-- **Symplectic direct-sum additivity.** The Robbin–Salamon index of `Ψ₁ ⊕ Ψ₂` is the sum of
the Robbin–Salamon indices of `Ψ₁` and `Ψ₂`. -/
theorem robbinSalamonIndex_sum {A B : GLSymplectic n ℝ} {C D : GLSymplectic m ℝ}
    (Ψ₁ : Path A B) (Ψ₂ : Path C D) :
    robbinSalamonIndex ((Ψ₁.prod Ψ₂).map continuous_sum) =
      robbinSalamonIndex Ψ₁ + robbinSalamonIndex Ψ₂ := by
  rw [robbinSalamonIndex_def, conleyZehnderIndex_sum, robbinSalamonIndex_def,
    robbinSalamonIndex_def]
  ring

/-- **Loop evaluation.** On a closed loop `Φ : Path A A`, the Robbin–Salamon index equals
`2 * maslovIndex Φ`. -/
theorem robbinSalamonIndex_loop_eq_two_mul_maslovIndex {A : GLSymplectic n ℝ}
    (Φ : Path A A) :
    robbinSalamonIndex Φ = 2 * (GLSymplectic.maslovIndex Φ : ℝ) := by
  rw [robbinSalamonIndex_def, conleyZehnderIndex_eq_neg_two_mul_maslovIndex]
  ring

/-- **Unitary loop evaluation.** On a closed loop `U : Path U₀ U₀` in `U(n)`, the
Robbin–Salamon index of its realification equals `2 * Circle.degree (U.map continuous_detCircle)`.
-/
theorem robbinSalamonIndex_eq_two_mul_degree_detCircle {U₀ : unitaryGroup n ℂ}
    (U : Path U₀ U₀) :
    robbinSalamonIndex (U.map continuous_ofUnitary) =
      2 * (Circle.degree (U.map continuous_detCircle) : ℝ) := by
  rw [robbinSalamonIndex_loop_eq_two_mul_maslovIndex, maslovIndex_map_ofUnitary]

/-- **Left loop-winding shift.** Multiplying a path `Ψ` on the left by a loop `Φ` based at `1`
shifts its Robbin–Salamon index by `+2 * maslovIndex Φ`. -/
theorem robbinSalamonIndex_mul (Φ : Path (1 : GLSymplectic n ℝ) 1)
    {A B : GLSymplectic n ℝ} (Ψ : Path A B) :
    robbinSalamonIndex (Φ.mul Ψ) = robbinSalamonIndex Ψ + 2 * (GLSymplectic.maslovIndex Φ : ℝ) := by
  rw [robbinSalamonIndex_def, conleyZehnderIndex_mul, robbinSalamonIndex_def]
  ring

/-- **Right loop-winding shift.** Multiplying a path `Ψ` on the right by a loop `Φ` based at `1`
shifts its Robbin–Salamon index by `+2 * maslovIndex Φ`. -/
theorem robbinSalamonIndex_mul_right {A B : GLSymplectic n ℝ} (Ψ : Path A B)
    (Φ : Path (1 : GLSymplectic n ℝ) 1) :
    robbinSalamonIndex (Ψ.mul Φ) = robbinSalamonIndex Ψ + 2 * (GLSymplectic.maslovIndex Φ : ℝ) := by
  have h : (Ψ.mul Φ).Homotopic ((Ψ.mul (Path.refl 1)).trans ((Path.refl B).mul Φ)) := by
    have H := (Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl Ψ).symm
      (Path.Homotopy.reflTrans Φ).symm).map ⟨_, continuous_mul⟩
    rw [← Path.trans_prod_eq_prod_trans, Path.map_trans] at H
    exact ⟨H⟩
  rw [robbinSalamonIndex_eq_of_homotopic h, robbinSalamonIndex_trans,
    robbinSalamonIndex_congr (Ψ.mul (Path.refl 1)) Ψ fun t ↦ by simp,
    robbinSalamonIndex_loop_eq_two_mul_maslovIndex ((Path.refl B).mul Φ),
    GLSymplectic.maslovIndex_mul, GLSymplectic.maslovIndex_refl, zero_add]

/-- **Unitary left loop-winding shift.** Multiplying `Ψ` on the left by a unitary loop
`U : Path 1 1` shifts its Robbin–Salamon index by
`2 * Circle.degree (U.map continuous_detCircle)`. -/
theorem robbinSalamonIndex_mul_unitary (U : Path (1 : unitaryGroup n ℂ) 1)
    {A B : GLSymplectic n ℝ} (Ψ : Path A B) :
    robbinSalamonIndex
        (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
          (map_one ofUnitary).symm).mul Ψ) =
      robbinSalamonIndex Ψ + 2 * (Circle.degree (U.map continuous_detCircle) : ℝ) := by
  have h := robbinSalamonIndex_mul
    ((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm (map_one ofUnitary).symm) Ψ
  rw [h, GLSymplectic.maslovIndex_def,
    Circle.degree_congr
      (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
        (map_one ofUnitary).symm).map continuous_maslovPhase)
      ((U.map continuous_ofUnitary).map continuous_maslovPhase)
      (fun _ ↦ rfl), ← GLSymplectic.maslovIndex_def, maslovIndex_map_ofUnitary]

/-- **Robbin–Salamon catenation and loop-shift package.** Combines fixed-endpoint homotopy
invariance, path catenation additivity, symplectic direct-sum additivity, and both symplectic and
unitary left/right loop-winding shift laws. -/
theorem robbinSalamonIndex_catenation_loopShift :
    (∀ {A B : GLSymplectic n ℝ} {Ψ₀ Ψ₁ : Path A B},
      Ψ₀.Homotopic Ψ₁ → robbinSalamonIndex Ψ₀ = robbinSalamonIndex Ψ₁) ∧
    (∀ {A B C : GLSymplectic n ℝ} (Ψ₁ : Path A B) (Ψ₂ : Path B C),
      robbinSalamonIndex (Ψ₁.trans Ψ₂) = robbinSalamonIndex Ψ₁ + robbinSalamonIndex Ψ₂) ∧
    (∀ {A B : GLSymplectic n ℝ} {C D : GLSymplectic m ℝ} (Ψ₁ : Path A B) (Ψ₂ : Path C D),
      robbinSalamonIndex ((Ψ₁.prod Ψ₂).map continuous_sum) =
        robbinSalamonIndex Ψ₁ + robbinSalamonIndex Ψ₂) ∧
    (∀ (Φ : Path (1 : GLSymplectic n ℝ) 1) {A B : GLSymplectic n ℝ} (Ψ : Path A B),
      robbinSalamonIndex (Φ.mul Ψ) =
        robbinSalamonIndex Ψ + 2 * (GLSymplectic.maslovIndex Φ : ℝ)) ∧
    (∀ {A B : GLSymplectic n ℝ} (Ψ : Path A B) (Φ : Path (1 : GLSymplectic n ℝ) 1),
      robbinSalamonIndex (Ψ.mul Φ) =
        robbinSalamonIndex Ψ + 2 * (GLSymplectic.maslovIndex Φ : ℝ)) ∧
    (∀ (U : Path (1 : unitaryGroup n ℂ) 1) {A B : GLSymplectic n ℝ} (Ψ : Path A B),
      robbinSalamonIndex
          (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
            (map_one ofUnitary).symm).mul Ψ) =
        robbinSalamonIndex Ψ + 2 * (Circle.degree (U.map continuous_detCircle) : ℝ)) :=
  ⟨fun h ↦ robbinSalamonIndex_eq_of_homotopic h,
   fun Ψ₁ Ψ₂ ↦ robbinSalamonIndex_trans Ψ₁ Ψ₂,
   fun Ψ₁ Ψ₂ ↦ robbinSalamonIndex_sum Ψ₁ Ψ₂,
   fun Φ _ _ Ψ ↦ robbinSalamonIndex_mul Φ Ψ,
   fun Ψ Φ ↦ robbinSalamonIndex_mul_right Ψ Φ,
   fun U _ _ Ψ ↦ robbinSalamonIndex_mul_unitary U Ψ⟩

/-- **General diagonal unitary angle path theorem.** For `γ t = diag (e^{i θ_j t})` with
continuous angles `θ_j`, the Robbin–Salamon index is
`∑ j, ((⌊θ_j 1 / (2π)⌋ + ⌈θ_j 1 / (2π)⌉) - (⌊θ_j 0 / (2π)⌋ + ⌈θ_j 0 / (2π)⌉))`. -/
theorem robbinSalamonIndex_map_ofUnitary_diagonal {U V : unitaryGroup n ℂ} (γ : Path U V)
    {θ : n → I → ℝ} (hθ : ∀ j, Continuous (θ j))
    (hγ : ∀ t, (γ t : Matrix n n ℂ) = diagonal fun j ↦ Complex.exp (θ j t * Complex.I)) :
    robbinSalamonIndex (γ.map continuous_ofUnitary) =
      ∑ j, (((⌊θ j 1 / (2 * Real.pi)⌋ + ⌈θ j 1 / (2 * Real.pi)⌉ : ℤ) : ℝ) -
        ((⌊θ j 0 / (2 * Real.pi)⌋ + ⌈θ j 0 / (2 * Real.pi)⌉ : ℤ) : ℝ)) := by
  rw [robbinSalamonIndex_def, conleyZehnderIndex_map_ofUnitary_eq_neg_sum_of_diagonal γ hθ hγ,
    neg_neg]

/-- **Small rotation normalization.** For `γ t = diag (e^{i α_j t})` with `|α_j| < 2π`, the
Robbin–Salamon index is `∑ j, Real.sign (α j)`. In particular, a small counterclockwise rotation
on `ℝ²` (`0 < α < 2π`) has index `+1`. -/
theorem robbinSalamonIndex_map_ofUnitary_rotation {U V : unitaryGroup n ℂ} (γ : Path U V)
    {α : n → ℝ} (hα : ∀ j, |α j| < 2 * Real.pi)
    (hγ : ∀ t : I, (γ t : Matrix n n ℂ) = diagonal fun j ↦ Complex.exp (α j * t * Complex.I)) :
    robbinSalamonIndex (γ.map continuous_ofUnitary) = ∑ j, Real.sign (α j) := by
  rw [robbinSalamonIndex_def,
    conleyZehnderIndex_map_ofUnitary_eq_neg_sum_sign_of_rotation γ hα hγ, neg_neg]

/-- **Half-turn normalization.** The half-turn `t ↦ e^{i π t} • 1` in `U(n)` has Robbin–Salamon
index `+card n`. -/
theorem robbinSalamonIndex_map_ofUnitary_halfTurn {U V : unitaryGroup n ℂ} (γ : Path U V)
    (hγ : ∀ t : I, (γ t : Matrix n n ℂ) = Complex.exp (↑(Real.pi * t) * Complex.I) • 1) :
    robbinSalamonIndex (γ.map continuous_ofUnitary) = Fintype.card n := by
  have hα : ∀ _ : n, |Real.pi| < 2 * Real.pi := fun _ ↦ by
    rw [abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  rw [robbinSalamonIndex_map_ofUnitary_rotation γ hα (fun t ↦ by
    rw [hγ t, smul_one_eq_diagonal]
    push_cast
    rfl)]
  simp [Real.sign_of_pos Real.pi_pos]

/-- **Full-turn normalization.** The full turn `t ↦ e^{2π i t} • 1` in `U(n)` has Robbin–Salamon
index `+2 * card n`. -/
theorem robbinSalamonIndex_map_ofUnitary_fullTurn :
    robbinSalamonIndex ((scalarRotationLoop n).map continuous_ofUnitary) = 2 * Fintype.card n := by
  rw [robbinSalamonIndex_loop_eq_two_mul_maslovIndex, maslovIndex_scalarRotationLoop]
  push_cast
  ring

/-- **Diagonal arctan path formula.** For `γ t = diag (e^{i arctan (a_j t)})`, the
Robbin–Salamon index is `∑ j, (Real.sign (a_j 1) - Real.sign (a_j 0))`. -/
theorem robbinSalamonIndex_map_ofUnitary_arctan {U V : unitaryGroup n ℂ} (γ : Path U V)
    {a : n → I → ℝ} (ha : ∀ j, Continuous (a j))
    (hγ : ∀ t, (γ t : Matrix n n ℂ) =
      diagonal fun j ↦ Complex.exp (Real.arctan (a j t) * Complex.I)) :
    robbinSalamonIndex (γ.map continuous_ofUnitary) =
      ∑ j, (Real.sign (a j 1) - Real.sign (a j 0)) := by
  rw [robbinSalamonIndex_map_ofUnitary_diagonal γ (fun j ↦ Real.continuous_arctan.comp (ha j)) hγ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt (r : ℝ) : |Real.arctan r| < 2 * Real.pi := abs_lt.2
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan r, Real.pi_pos],
     by linarith [Real.arctan_lt_pi_div_two r, Real.pi_pos]⟩
  have key (r : ℝ) :
      ((⌊Real.arctan r / (2 * Real.pi)⌋ + ⌈Real.arctan r / (2 * Real.pi)⌉ : ℤ) : ℝ) =
        Real.sign r := by
    rw [TauCeti.floor_add_ceil_div_eq_sign_of_abs_lt (hlt r)]
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [Real.sign_of_neg hr, Real.sign_of_neg (Real.arctan_lt_zero.2 hr)]
    · simp
    · rw [Real.sign_of_pos hr, Real.sign_of_pos (Real.arctan_pos.2 hr)]
  simp only [Function.comp_apply, key]

/-- **`k`-fold unitary rotation iterate (angular frequencies `α_j`).** -/
theorem robbinSalamonIndex_map_ofUnitary_iterate_angle {U V : unitaryGroup n ℂ} (γ : Path U V)
    (k : ℕ) (α : n → ℝ)
    (hγ : ∀ t : I,
      (γ t : Matrix n n ℂ) = diagonal fun j ↦ Complex.exp (((k : ℝ) * α j) * t * Complex.I)) :
    robbinSalamonIndex (γ.map continuous_ofUnitary) =
      ∑ j, ((⌊(k : ℝ) * α j / (2 * Real.pi)⌋ + ⌈(k : ℝ) * α j / (2 * Real.pi)⌉ : ℤ) : ℝ) := by
  rw [robbinSalamonIndex_map_ofUnitary_diagonal γ (θ := fun j t ↦ ((k : ℝ) * α j) * t)
    (fun j ↦ continuous_const.mul continuous_subtype_val) (fun t ↦ by
      rw [hγ t]
      push_cast
      rfl)]
  simp only [Set.Icc.coe_one, mul_one, Set.Icc.coe_zero, mul_zero, zero_div, Int.floor_zero,
    Int.ceil_zero, add_zero, Int.cast_zero, sub_zero]

/-- **`k`-fold unitary rotation iterate (normalized turns `w_j`, `e^{2π i k w_j t}`).**
Gives the exact step-floor formula for all `k : ℕ`, simplifying to `2 * k * ∑ j, w_j` whenever
`k * w_j ∈ ℤ` for all `j`. -/
theorem robbinSalamonIndex_map_ofUnitary_iterate_turns {U V : unitaryGroup n ℂ} (γ : Path U V)
    (k : ℕ) (w : n → ℝ)
    (hγ : ∀ t : I,
      (γ t : Matrix n n ℂ) =
        diagonal fun j ↦ Complex.exp (2 * Real.pi * ((k : ℝ) * w j) * t * Complex.I)) :
    robbinSalamonIndex (γ.map continuous_ofUnitary) =
      ∑ j, ((⌊(k : ℝ) * w j⌋ + ⌈(k : ℝ) * w j⌉ : ℤ) : ℝ) := by
  rw [robbinSalamonIndex_map_ofUnitary_iterate_angle γ k (fun j ↦ 2 * Real.pi * w j) (fun t ↦ by
    rw [hγ t]
    congr 1
    funext j
    congr 1
    push_cast
    ring)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (k : ℝ) * (2 * Real.pi * w j) / (2 * Real.pi) = (k : ℝ) * w j by
    field_simp [Real.pi_ne_zero]]

/-- Exact linear formula `2 * k * ∑ j, w_j` when every `k * w_j` is an integer. -/
theorem robbinSalamonIndex_map_ofUnitary_iterate_turns_of_int {U V : unitaryGroup n ℂ}
    (γ : Path U V) (k : ℕ) (w : n → ℝ)
    (hγ : ∀ t : I,
      (γ t : Matrix n n ℂ) =
        diagonal fun j ↦ Complex.exp (2 * Real.pi * ((k : ℝ) * w j) * t * Complex.I))
    (hint : ∀ j, ∃ m : ℤ, (k : ℝ) * w j = m) :
    robbinSalamonIndex (γ.map continuous_ofUnitary) = 2 * (k : ℝ) * ∑ j, w j := by
  rw [robbinSalamonIndex_map_ofUnitary_iterate_turns γ k w hγ]
  calc ∑ j : n, ((⌊(k : ℝ) * w j⌋ + ⌈(k : ℝ) * w j⌉ : ℤ) : ℝ)
      = ∑ j : n, 2 * ((k : ℝ) * w j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          obtain ⟨m, hm⟩ := hint j
          rw [hm, Int.floor_intCast, Int.ceil_intCast]
          push_cast
          ring
    _ = 2 * (k : ℝ) * ∑ j : n, w j := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]

/-! #### Shear / crossing-form normalization -/

/-- Upper block symplectic shear `[[1, B], [0, 1]]` in `GLSymplectic n ℝ` for symmetric `B`. -/
noncomputable def upperShear {B : Matrix n n ℝ} (hB : Bᵀ = B) : GLSymplectic n ℝ :=
  symplecticGroupContinuousMulEquiv n ℝ
    ⟨fromBlocks 1 B 0 1, SymplecticGroup.fromBlocks_upper_mem hB⟩

/-- Underlying matrix entries of `upperShear hB`. -/
theorem coe_upperShear {B : Matrix n n ℝ} (hB : Bᵀ = B) :
    ((upperShear hB : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = fromBlocks 1 B 0 1 := by
  rw [upperShear, coe_symplecticGroupContinuousMulEquiv, coe_ofSymplecticGroup]

/-- Lower block symplectic shear `[[1, 0], [C, 1]]` in `GLSymplectic n ℝ` for symmetric `C`. -/
noncomputable def lowerShear {C : Matrix n n ℝ} (hC : Cᵀ = C) : GLSymplectic n ℝ :=
  symplecticGroupContinuousMulEquiv n ℝ
    ⟨fromBlocks 1 0 C 1, SymplecticGroup.fromBlocks_lower_mem hC⟩

/-- Underlying matrix entries of `lowerShear hC`. -/
theorem coe_lowerShear {C : Matrix n n ℝ} (hC : Cᵀ = C) :
    ((lowerShear hC : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = fromBlocks 1 0 C 1 := by
  rw [lowerShear, coe_symplecticGroupContinuousMulEquiv, coe_ofSymplecticGroup]

omit [Fintype n] [DecidableEq n] in
private theorem isSymm_smul_aux {B : Matrix n n ℝ} (hB : Bᵀ = B) (t : ℝ) : (t • B)ᵀ = t • B := by
  rw [transpose_smul, hB]

/-- Continuous symplectic upper shear path `t ↦ [[1, t • B], [0, 1]]` from `1` to `upperShear hB`.
-/
noncomputable def upperShearPath {B : Matrix n n ℝ} (hB : Bᵀ = B) :
    Path (1 : GLSymplectic n ℝ) (upperShear hB) where
  toFun t := upperShear (isSymm_smul_aux hB t)
  continuous_toFun := by
    refine (symplecticGroupContinuousMulEquiv n ℝ).continuous.comp (Continuous.subtype_mk ?_ _)
    refine Continuous.matrix_fromBlocks continuous_const
      (continuous_subtype_val.smul continuous_const) continuous_const continuous_const
  source' := by
    rw [upperShear, ← map_one (symplecticGroupContinuousMulEquiv n ℝ)]
    apply congrArg (symplecticGroupContinuousMulEquiv n ℝ)
    ext i j
    simp [fromBlocks_one]
  target' := by
    simp [upperShear]

/-- Matrix formula for `upperShearPath hB` at time `t : I`. -/
theorem coe_upperShearPath_apply {B : Matrix n n ℝ} (hB : Bᵀ = B) (t : I) :
    ((upperShearPath hB t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      fromBlocks 1 ((t : ℝ) • B) 0 1 := by
  change ((upperShear (isSymm_smul_aux hB t) : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = _
  rw [coe_upperShear]

/-- Continuous symplectic lower shear path `t ↦ [[1, 0], [t • C, 1]]` from `1` to `lowerShear hC`.
-/
noncomputable def lowerShearPath {C : Matrix n n ℝ} (hC : Cᵀ = C) :
    Path (1 : GLSymplectic n ℝ) (lowerShear hC) where
  toFun t := lowerShear (isSymm_smul_aux hC t)
  continuous_toFun := by
    refine (symplecticGroupContinuousMulEquiv n ℝ).continuous.comp (Continuous.subtype_mk ?_ _)
    refine Continuous.matrix_fromBlocks continuous_const continuous_const
      (continuous_subtype_val.smul continuous_const) continuous_const
  source' := by
    rw [lowerShear, ← map_one (symplecticGroupContinuousMulEquiv n ℝ)]
    apply congrArg (symplecticGroupContinuousMulEquiv n ℝ)
    ext i j
    simp [fromBlocks_one]
  target' := by
    simp [lowerShear]

/-- Matrix formula for `lowerShearPath hC` at time `t : I`. -/
theorem coe_lowerShearPath_apply {C : Matrix n n ℝ} (hC : Cᵀ = C) (t : I) :
    ((lowerShearPath hC t : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) =
      fromBlocks 1 0 ((t : ℝ) • C) 1 := by
  change ((lowerShear (isSymm_smul_aux hC t) : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = _
  rw [coe_lowerShear]

private theorem realImage_diagonalStraightening_mul_graphFrame_upperShear (M : Matrix n n ℝ) :
    (diagonalStraightening n * graphFrame (fromBlocks 1 M 0 1)).realImage =
      (1 + Complex.I • (fromBlocks 0 0 0 (-(2⁻¹ : ℝ) • M)).map ((↑) : ℝ → ℂ)).realImage := by
  set R : Matrix (n ⊕ n) (n ⊕ n) ℝ := (√2 / 2 : ℝ) • fromBlocks 1 (-(2⁻¹ : ℝ) • M) 0 1 with hRdef
  set Rinv : Matrix (n ⊕ n) (n ⊕ n) ℝ := (√2 : ℝ) • fromBlocks 1 ((2⁻¹ : ℝ) • M) 0 1 with hRinv
  have hsqrt2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hR_unit : IsUnit R := by
    refine ⟨⟨R, Rinv, ?_, ?_⟩, rfl⟩
    · rw [hRdef, hRinv, smul_mul_smul, fromBlocks_multiply]
      have hsc : (√2 / 2 : ℝ) * √2 = 1 := by linear_combination (1 / 2 : ℝ) * hsqrt2
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, neg_smul, add_neg_cancel, fromBlocks_one, hsc, one_smul]
    · rw [hRdef, hRinv, smul_mul_smul, fromBlocks_multiply]
      have hsc : (√2 : ℝ) * (√2 / 2 : ℝ) = 1 := by linear_combination (1 / 2 : ℝ) * hsqrt2
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, neg_smul, neg_add_cancel, fromBlocks_one, hsc, one_smul]
  have hprod : diagonalStraightening n * graphFrame (fromBlocks 1 M 0 1) * R.map ((↑) : ℝ → ℂ) =
      1 + Complex.I • (fromBlocks 0 0 0 (-(2⁻¹ : ℝ) • M)).map ((↑) : ℝ → ℂ) := by
    rw [diagonalStraightening_mul_graphFrame]
    have h1A : (1 + fromBlocks (1 : Matrix n n ℝ) M 0 (1 : Matrix n n ℝ)).map ((↑) : ℝ → ℂ) =
        fromBlocks ((2 : ℂ) • (1 : Matrix n n ℂ)) (M.map (↑)) 0 ((2 : ℂ) • 1) := by
      rw [← fromBlocks_one, fromBlocks_add, add_zero, zero_add]
      ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [fromBlocks, hij] <;> norm_num
    have hJA : Complex.I • (J n ℝ * (1 - fromBlocks (1 : Matrix n n ℝ) M 0
        (1 : Matrix n n ℝ))).map ((↑) : ℝ → ℂ) =
        fromBlocks 0 0 0 (-(Complex.I • M.map ((↑) : ℝ → ℂ))) := by
      ext (i | i) (j | j) <;> simp [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hRmap : R.map ((↑) : ℝ → ℂ) =
        ((√2 / 2 : ℝ) : ℂ) • fromBlocks 1 (-(2⁻¹ : ℂ) • M.map (↑)) 0 1 := by
      ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hRdef, hij]
    rw [h1A, hJA, hRmap, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsc : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      have hne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
      push_cast; field_simp [hne]
    rw [hsc, fromBlocks_add, fromBlocks_multiply]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [fromBlocks, hij] <;> ring
  rw [← realImage_mul_map_ofReal _ hR_unit, hprod]

private theorem realImage_diagonalStraightening_mul_graphFrame_lowerShear (M : Matrix n n ℝ) :
    (diagonalStraightening n * graphFrame (fromBlocks 1 0 M 1)).realImage =
      (1 + Complex.I • (fromBlocks ((2⁻¹ : ℝ) • M) 0 0 0).map ((↑) : ℝ → ℂ)).realImage := by
  set R : Matrix (n ⊕ n) (n ⊕ n) ℝ := (√2 / 2 : ℝ) • fromBlocks 1 0 (-(2⁻¹ : ℝ) • M) 1 with hRdef
  set Rinv : Matrix (n ⊕ n) (n ⊕ n) ℝ := (√2 : ℝ) • fromBlocks 1 0 ((2⁻¹ : ℝ) • M) 1 with hRinv
  have hsqrt2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hR_unit : IsUnit R := by
    refine ⟨⟨R, Rinv, ?_, ?_⟩, rfl⟩
    · rw [hRdef, hRinv, smul_mul_smul, fromBlocks_multiply]
      have hsc : (√2 / 2 : ℝ) * √2 = 1 := by linear_combination (1 / 2 : ℝ) * hsqrt2
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, neg_smul, neg_add_cancel, fromBlocks_one, hsc, one_smul]
    · rw [hRdef, hRinv, smul_mul_smul, fromBlocks_multiply]
      have hsc : (√2 : ℝ) * (√2 / 2 : ℝ) = 1 := by linear_combination (1 / 2 : ℝ) * hsqrt2
      simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, neg_smul, add_neg_cancel, fromBlocks_one, hsc, one_smul]
  have hprod : diagonalStraightening n * graphFrame (fromBlocks 1 0 M 1) * R.map ((↑) : ℝ → ℂ) =
      1 + Complex.I • (fromBlocks ((2⁻¹ : ℝ) • M) 0 0 0).map ((↑) : ℝ → ℂ) := by
    rw [diagonalStraightening_mul_graphFrame]
    have h1A : (1 + fromBlocks (1 : Matrix n n ℝ) 0 M (1 : Matrix n n ℝ)).map ((↑) : ℝ → ℂ) =
        fromBlocks ((2 : ℂ) • (1 : Matrix n n ℂ)) 0 (M.map (↑)) ((2 : ℂ) • 1) := by
      rw [← fromBlocks_one, fromBlocks_add, add_zero, zero_add]
      ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [fromBlocks, hij] <;> norm_num
    have hJA : Complex.I • (J n ℝ * (1 - fromBlocks (1 : Matrix n n ℝ) 0 M
        (1 : Matrix n n ℝ))).map ((↑) : ℝ → ℂ) =
        fromBlocks (Complex.I • M.map ((↑) : ℝ → ℂ)) 0 0 0 := by
      ext (i | i) (j | j) <;> simp [J, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    have hRmap : R.map ((↑) : ℝ → ℂ) =
        ((√2 / 2 : ℝ) : ℂ) • fromBlocks 1 0 (-(2⁻¹ : ℂ) • M.map (↑)) 1 := by
      ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [hRdef, hij]
    rw [h1A, hJA, hRmap, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hsc : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      have hne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
      push_cast; field_simp [hne]
    rw [hsc, fromBlocks_add, fromBlocks_multiply]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [fromBlocks, hij] <;> ring
  rw [← realImage_mul_map_ofReal _ hR_unit, hprod]

/-- **Shear / crossing-form normalization (upper shear).** For any real symmetric matrix `B`,
the upper shear path `t ↦ [[1, t • B], [0, 1]]` has Robbin–Salamon index
`-(2 : ℝ)⁻¹ * ∑ j, Real.sign (hBh.eigenvalues j)` (minus half the signature of `B`). -/
theorem robbinSalamonIndex_upperShearPath {B : Matrix n n ℝ} (hB : Bᵀ = B)
    (hBh : B.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hB]) :
    robbinSalamonIndex (upperShearPath hB) =
      -(2 : ℝ)⁻¹ * ∑ j, Real.sign (hBh.eigenvalues j) := by
  let A : I → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun t ↦ fromBlocks 0 0 0 (-(2⁻¹ : ℝ) • ((t : ℝ) • B))
  have hAc : Continuous A :=
    Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
      ((continuous_const (y := -(2⁻¹ : ℝ))).smul (continuous_subtype_val.smul continuous_const))
  have hA (t : I) : (A t).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_zero,
      transpose_smul, transpose_smul, hB]
  obtain ⟨U, V, δ, hδ⟩ := exists_path_realImage_eq_and_souriau_eq_cayley hAc hA
  have hcz := conleyZehnderIndex_eq_neg_maslovIndex (upperShearPath hB) δ fun t ↦ by
    rw [(hδ t).1, coe_upperShearPath_apply]
    exact (realImage_diagonalStraightening_mul_graphFrame_upperShear ((t : ℝ) • B)).symm
  have hmas := maslovIndex_eq_signature_sub_of_souriau_eq_cayley δ hAc hA fun t ↦ (hδ t).2
  have hs0 : Matrix.signature (A 0) = 0 := by
    have h0 : A 0 = 0 := by simp [A]
    rw [h0, Matrix.signature_zero]
  have hs1 : Matrix.signature (A 1) = -hBh.signature := by
    have hBmap : B.map ((↑) : ℝ → ℝ) = B := by ext i j; simp
    have hsig_B : Matrix.signature B = hBh.signature := by
      rw [← IsHermitian.signature_map_ofReal (𝕜 := ℝ) (hBmap.symm ▸ hBh)]
      cases hBmap
      rfl
    have h1 : A 1 = fromBlocks 0 0 0 (-(2⁻¹ : ℝ) • B) := by simp [A]
    rw [h1, Matrix.signature_fromBlocks_zero, Matrix.signature_zero, zero_add, neg_smul,
      Matrix.signature_neg, Matrix.signature_smul_of_pos (by positivity), hsig_B]
  rw [robbinSalamonIndex_def, hcz, neg_neg, hmas, hs0, hs1, Int.cast_zero, sub_zero,
    IsHermitian.signature_def]
  push_cast
  rw [neg_div, div_eq_inv_mul, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (hBh.eigenvalues j) 0 with hc | hc | hc
  · simp [hc, hc.not_gt, Real.sign_of_neg]
  · simp [hc]
  · simp [hc, Real.sign_of_pos]

/-- **Diagonal upper shear normalization.** For `B = diagonal c`, the upper shear path has
Robbin–Salamon index `-(2 : ℝ)⁻¹ * ∑ j, Real.sign (c j)`. -/
theorem robbinSalamonIndex_upperShearPath_diagonal (c : n → ℝ) :
    robbinSalamonIndex (upperShearPath (Matrix.diagonal_transpose c)) =
      -(2 : ℝ)⁻¹ * ∑ j, Real.sign (c j) := by
  have hdiag : (diagonal c).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint c (by ext i; simp)
  have hsig : hdiag.signature =
      ∑ j, if 0 < c j then (1 : ℤ) else if c j < 0 then -1 else 0 := by
    simp
  have hsum : ∑ j, Real.sign (hdiag.eigenvalues j) = ∑ j, Real.sign (c j) := by
    have hs1 : (hdiag.signature : ℝ) = ∑ j, Real.sign (hdiag.eigenvalues j) := by
      rw [IsHermitian.signature_def]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (hdiag.eigenvalues j) 0 with hc | hc | hc
      · simp [hc, hc.not_gt, Real.sign_of_neg]
      · simp [hc]
      · simp [hc, Real.sign_of_pos]
    have hs2 : (hdiag.signature : ℝ) = ∑ j, Real.sign (c j) := by
      rw [hsig]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (c j) 0 with hc | hc | hc
      · simp [hc, hc.not_gt, Real.sign_of_neg]
      · simp [hc]
      · simp [hc, Real.sign_of_pos]
    linarith
  rw [robbinSalamonIndex_upperShearPath (Matrix.diagonal_transpose c) hdiag, hsum]

/-- **Shear / crossing-form normalization (lower shear).** For any real symmetric matrix `C`,
the lower shear path `t ↦ [[1, 0], [t • C, 1]]` has Robbin–Salamon index
`+(2 : ℝ)⁻¹ * ∑ j, Real.sign (hCh.eigenvalues j)` (half the signature of `C`). -/
theorem robbinSalamonIndex_lowerShearPath {C : Matrix n n ℝ} (hC : Cᵀ = C)
    (hCh : C.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hC]) :
    robbinSalamonIndex (lowerShearPath hC) =
      (2 : ℝ)⁻¹ * ∑ j, Real.sign (hCh.eigenvalues j) := by
  let A : I → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun t ↦ fromBlocks ((2⁻¹ : ℝ) • ((t : ℝ) • C)) 0 0 0
  have hAc : Continuous A :=
    Continuous.matrix_fromBlocks
      ((continuous_const (y := (2⁻¹ : ℝ))).smul (continuous_subtype_val.smul continuous_const))
      continuous_const continuous_const continuous_const
  have hA (t : I) : (A t).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, transpose_zero,
      transpose_smul, transpose_smul, hC]
  obtain ⟨U, V, δ, hδ⟩ := exists_path_realImage_eq_and_souriau_eq_cayley hAc hA
  have hcz := conleyZehnderIndex_eq_neg_maslovIndex (lowerShearPath hC) δ fun t ↦ by
    rw [(hδ t).1, coe_lowerShearPath_apply]
    exact (realImage_diagonalStraightening_mul_graphFrame_lowerShear ((t : ℝ) • C)).symm
  have hmas := maslovIndex_eq_signature_sub_of_souriau_eq_cayley δ hAc hA fun t ↦ (hδ t).2
  have hs0 : Matrix.signature (A 0) = 0 := by
    have h0 : A 0 = 0 := by simp [A]
    rw [h0, Matrix.signature_zero]
  have hs1 : Matrix.signature (A 1) = hCh.signature := by
    have hCmap : C.map ((↑) : ℝ → ℝ) = C := by ext i j; simp
    have hsig_C : Matrix.signature C = hCh.signature := by
      rw [← IsHermitian.signature_map_ofReal (𝕜 := ℝ) (hCmap.symm ▸ hCh)]
      cases hCmap
      rfl
    have h1 : A 1 = fromBlocks ((2⁻¹ : ℝ) • C) 0 0 0 := by simp [A]
    rw [h1, Matrix.signature_fromBlocks_zero, Matrix.signature_zero, add_zero,
      Matrix.signature_smul_of_pos (by positivity), hsig_C]
  rw [robbinSalamonIndex_def, hcz, neg_neg, hmas, hs0, hs1, Int.cast_zero, sub_zero,
    IsHermitian.signature_def]
  push_cast
  rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (hCh.eigenvalues j) 0 with hc | hc | hc
  · simp [hc, hc.not_gt, Real.sign_of_neg]
  · simp [hc]
  · simp [hc, Real.sign_of_pos]

/-- **Diagonal lower shear normalization.** For `C = diagonal c`, the lower shear path has
Robbin–Salamon index `(2 : ℝ)⁻¹ * ∑ j, Real.sign (c j)`. -/
theorem robbinSalamonIndex_lowerShearPath_diagonal (c : n → ℝ) :
    robbinSalamonIndex (lowerShearPath (Matrix.diagonal_transpose c)) =
      (2 : ℝ)⁻¹ * ∑ j, Real.sign (c j) := by
  have hdiag : (diagonal c).IsHermitian :=
    isHermitian_diagonal_of_self_adjoint c (by ext i; simp)
  have hsig : hdiag.signature =
      ∑ j, if 0 < c j then (1 : ℤ) else if c j < 0 then -1 else 0 := by
    simp
  have hsum : ∑ j, Real.sign (hdiag.eigenvalues j) = ∑ j, Real.sign (c j) := by
    have hs1 : (hdiag.signature : ℝ) = ∑ j, Real.sign (hdiag.eigenvalues j) := by
      rw [IsHermitian.signature_def]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (hdiag.eigenvalues j) 0 with hc | hc | hc
      · simp [hc, hc.not_gt, Real.sign_of_neg]
      · simp [hc]
      · simp [hc, Real.sign_of_pos]
    have hs2 : (hdiag.signature : ℝ) = ∑ j, Real.sign (c j) := by
      rw [hsig]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (c j) 0 with hc | hc | hc
      · simp [hc, hc.not_gt, Real.sign_of_neg]
      · simp [hc]
      · simp [hc, Real.sign_of_pos]
    linarith
  rw [robbinSalamonIndex_lowerShearPath (Matrix.diagonal_transpose c) hdiag, hsum]

end RobbinSalamonCalculus

/-! ### 2. Unitary Circle-Bundle Return Paths and Linear Iterate Index -/

section UnitaryCircleBundlePaths

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Continuous diagonal unitary path `t ↦ diag (e^{i θ_j t})` in `U(n)` starting at `1`. -/
noncomputable def unitaryDiagonalAnglePath (θ : n → ℝ) :
    Path (1 : unitaryGroup n ℂ) (unitaryTorusHom n fun j ↦ Circle.exp (θ j)) where
  toFun t := unitaryTorusHom n fun j ↦ Circle.exp (θ j * (t : ℝ))
  continuous_toFun := continuous_unitaryTorusHom.comp <| continuous_pi fun j ↦
    Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by
    simp only [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
    exact map_one (unitaryTorusHom n)
  target' := by
    simp

/-- Entrywise matrix formula for `unitaryDiagonalAnglePath θ t`. -/
@[simp]
theorem coe_unitaryDiagonalAnglePath_apply (θ : n → ℝ) (t : I) :
    (unitaryDiagonalAnglePath θ t : Matrix n n ℂ) =
      diagonal fun j ↦ Complex.exp ((θ j * (t : ℝ)) * Complex.I) := by
  change (unitaryTorusHom n (fun j ↦ Circle.exp (θ j * (t : ℝ))) : Matrix n n ℂ) = _
  rw [coe_unitaryTorusHom]
  congr 1
  funext j
  rw [Circle.coe_exp]
  push_cast
  rfl

/-- Robbin–Salamon index of any diagonal unitary angle path `t ↦ diag (e^{i θ_j t})`. -/
theorem robbinSalamonIndex_unitaryDiagonalAnglePath (θ : n → ℝ) :
    robbinSalamonIndex ((unitaryDiagonalAnglePath θ).map continuous_ofUnitary) =
      ∑ j, ((⌊θ j / (2 * Real.pi)⌋ + ⌈θ j / (2 * Real.pi)⌉ : ℤ) : ℝ) := by
  rw [robbinSalamonIndex_map_ofUnitary_diagonal (unitaryDiagonalAnglePath θ)
    (θ := fun j t ↦ θ j * (t : ℝ)) (fun j ↦ continuous_const.mul continuous_subtype_val)
    (fun t ↦ by rw [coe_unitaryDiagonalAnglePath_apply]; push_cast; rfl)]
  simp only [Set.Icc.coe_one, mul_one, Set.Icc.coe_zero, mul_zero, zero_div, Int.floor_zero,
    Int.ceil_zero, add_zero, Int.cast_zero, sub_zero]

/-- Continuous `k`-fold diagonal unitary return loop `t ↦ diag (e^{2π i k w_j t})` in `U(n)`
when `k * w_j ∈ ℤ` for all `j`. -/
noncomputable def unitaryIterateLoop (k : ℕ) (w : n → ℝ)
    (hkw : ∀ j, ∃ r : ℤ, (k : ℝ) * w j = r) :
    Path (1 : unitaryGroup n ℂ) 1 where
  toFun t := unitaryTorusHom n fun j ↦ Circle.exp (2 * Real.pi * ((k : ℝ) * w j) * (t : ℝ))
  continuous_toFun := continuous_unitaryTorusHom.comp <| continuous_pi fun j ↦
    Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by
    simp only [Set.Icc.coe_zero, mul_zero, Circle.exp_zero]
    exact map_one (unitaryTorusHom n)
  target' := by
    have h1 : (fun j ↦ Circle.exp (2 * Real.pi * ((k : ℝ) * w j) * (1 : I))) = 1 := by
      funext j
      obtain ⟨r, hr⟩ := hkw j
      simp only [Set.Icc.coe_one, mul_one, hr, Pi.one_apply]
      exact Circle.exp_two_pi_mul_int r
    rw [h1]
    exact map_one (unitaryTorusHom n)

/-- Entrywise matrix formula for `unitaryIterateLoop k w hkw t`. -/
@[simp]
theorem coe_unitaryIterateLoop_apply (k : ℕ) (w : n → ℝ)
    (hkw : ∀ j, ∃ r : ℤ, (k : ℝ) * w j = r) (t : I) :
    (unitaryIterateLoop k w hkw t : Matrix n n ℂ) =
      diagonal fun j ↦ Complex.exp (2 * Real.pi * ((k : ℝ) * w j) * (t : ℝ) * Complex.I) := by
  change (unitaryTorusHom n (fun j ↦ Circle.exp (2 * Real.pi * ((k : ℝ) * w j) * (t : ℝ))) :
      Matrix n n ℂ) = _
  rw [coe_unitaryTorusHom]
  congr 1
  funext j
  rw [Circle.coe_exp]
  push_cast
  rfl

/-- Realification of `unitaryIterateLoop k w hkw` as a closed symplectic loop based at `1` in
`GLSymplectic n ℝ`. -/
noncomputable def symplecticIterateLoop (k : ℕ) (w : n → ℝ)
    (hkw : ∀ j, ∃ r : ℤ, (k : ℝ) * w j = r) :
    Path (1 : GLSymplectic n ℝ) 1 :=
  ((unitaryIterateLoop k w hkw).map continuous_ofUnitary).cast
    (map_one ofUnitary).symm (map_one ofUnitary).symm

/-- Exact linear Robbin–Salamon index `2 * k * ∑ j, w_j` for `symplecticIterateLoop`. -/
@[simp]
theorem robbinSalamonIndex_symplecticIterateLoop (k : ℕ) (w : n → ℝ)
    (hkw : ∀ j, ∃ r : ℤ, (k : ℝ) * w j = r) :
    robbinSalamonIndex (symplecticIterateLoop k w hkw) = 2 * (k : ℝ) * ∑ j, w j := by
  rw [symplecticIterateLoop, robbinSalamonIndex_cast]
  exact robbinSalamonIndex_map_ofUnitary_iterate_turns_of_int
    (unitaryIterateLoop k w hkw) k w (fun t ↦ by rw [coe_unitaryIterateLoop_apply]) hkw

/-- `k`-fold path concatenation of a unitary loop `U : Path (1 : unitaryGroup n ℂ) 1`. -/
noncomputable def iterateUnitaryLoop (U : Path (1 : unitaryGroup n ℂ) 1) :
    ℕ → Path (1 : unitaryGroup n ℂ) 1
  | 0 => Path.refl 1
  | k + 1 => (iterateUnitaryLoop U k).trans U

/-- Determinant winding degree of `iterateUnitaryLoop U k` scales linearly in `k`. -/
@[simp]
theorem degree_detCircle_iterateUnitaryLoop (U : Path (1 : unitaryGroup n ℂ) 1) (k : ℕ) :
    Circle.degree ((iterateUnitaryLoop U k).map continuous_detCircle) =
      (k : ℤ) * Circle.degree (U.map continuous_detCircle) := by
  induction k with
  | zero => simp [iterateUnitaryLoop, Circle.degree_refl]
  | succ k ih =>
      rw [iterateUnitaryLoop, Path.map_trans, Circle.degree_trans, ih]; push_cast; ring

/-- `k`-fold path concatenation of a symplectic loop `Φ : Path A A`. -/
noncomputable def iterateSymplecticLoop {A : GLSymplectic n ℝ} (Φ : Path A A) : ℕ → Path A A
  | 0 => Path.refl A
  | k + 1 => (iterateSymplecticLoop Φ k).trans Φ

/-- The Maslov index of `iterateSymplecticLoop Φ k` equals `k * maslovIndex Φ`. -/
@[simp]
theorem maslovIndex_iterateSymplecticLoop {A : GLSymplectic n ℝ} (Φ : Path A A) (k : ℕ) :
    GLSymplectic.maslovIndex (iterateSymplecticLoop Φ k) =
      (k : ℤ) * GLSymplectic.maslovIndex Φ := by
  induction k with
  | zero => simp [iterateSymplecticLoop, GLSymplectic.maslovIndex_refl]
  | succ k ih => rw [iterateSymplecticLoop, GLSymplectic.maslovIndex_trans, ih]; push_cast; ring

/-- The Robbin–Salamon index of `iterateSymplecticLoop Φ k` equals `2 * k * maslovIndex Φ`. -/
@[simp]
theorem robbinSalamonIndex_iterateSymplecticLoop {A : GLSymplectic n ℝ} (Φ : Path A A) (k : ℕ) :
    robbinSalamonIndex (iterateSymplecticLoop Φ k) =
      2 * (k : ℝ) * (GLSymplectic.maslovIndex Φ : ℝ) := by
  rw [robbinSalamonIndex_loop_eq_two_mul_maslovIndex, maslovIndex_iterateSymplecticLoop]
  push_cast; ring

/-- Shifting `symplecticIterateLoop k w hkw` by a unitary trivialization loop `U` adds
`2 * Circle.degree (U.map continuous_detCircle)`. -/
theorem robbinSalamonIndex_unitary_mul_symplecticIterateLoop
    (U : Path (1 : unitaryGroup n ℂ) 1) (k : ℕ) (w : n → ℝ)
    (hkw : ∀ j, ∃ r : ℤ, (k : ℝ) * w j = r) :
    robbinSalamonIndex
        (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
          (map_one ofUnitary).symm).mul (symplecticIterateLoop k w hkw)) =
      2 * (k : ℝ) * ∑ j, w j + 2 * (Circle.degree (U.map continuous_detCircle) : ℝ) := by
  rw [robbinSalamonIndex_mul_unitary, robbinSalamonIndex_symplecticIterateLoop]

/-- **Unitary circle-bundle linear iterate index formula.** For any finite rank `n`, rotation
weights `w : n → ℝ` satisfying `k * w_j ∈ ℤ`, and unitary trivialization-change loop `U`:
1. the `k`-fold return loop has Robbin–Salamon index `2 * k * ∑ j, w_j`;
2. left multiplication by `U` shifts the index by `2 * deg (detCircle ∘ U)`;
3. left multiplication by `iterateUnitaryLoop U k` gives
   `2 * k * (∑ j, w_j + deg (detCircle ∘ U))`. -/
theorem unitaryCircleBundle_iterateReebIndex_linear (k : ℕ) (w : n → ℝ)
    (hkw : ∀ j, ∃ r : ℤ, (k : ℝ) * w j = r) (U : Path (1 : unitaryGroup n ℂ) 1) :
    robbinSalamonIndex (symplecticIterateLoop k w hkw) = 2 * (k : ℝ) * ∑ j, w j ∧
      robbinSalamonIndex
          (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
            (map_one ofUnitary).symm).mul (symplecticIterateLoop k w hkw)) =
        2 * (k : ℝ) * ∑ j, w j + 2 * (Circle.degree (U.map continuous_detCircle) : ℝ) ∧
      robbinSalamonIndex
          ((((iterateUnitaryLoop U k).map continuous_ofUnitary).cast (map_one ofUnitary).symm
            (map_one ofUnitary).symm).mul (symplecticIterateLoop k w hkw)) =
        2 * (k : ℝ) * (∑ j, w j + (Circle.degree (U.map continuous_detCircle) : ℝ)) := by
  refine ⟨robbinSalamonIndex_symplecticIterateLoop k w hkw,
    robbinSalamonIndex_unitary_mul_symplecticIterateLoop U k w hkw, ?_⟩
  rw [robbinSalamonIndex_unitary_mul_symplecticIterateLoop (iterateUnitaryLoop U k) k w hkw,
    degree_detCircle_iterateUnitaryLoop]
  push_cast; ring

end UnitaryCircleBundlePaths

/-! ### 3. Boothby–Wang Circle Bundles, Sphere Reeb Orbits, and Adjunction Discrepancy -/

section BoothbyWangAndAdjunction

open Bundle Metric Module TauCeti.SmoothForm
open scoped InnerProductSpace Manifold

/-- **Iterated Boothby–Wang circle-bundle fiber orbit action.** For the circle contactization
`θ.circleContactization T` with nondegenerate curvature `-dθ`, the fiber curve
`t ↦ (w, (t : AddCircle T))` is a `k * T`-periodic integral curve of the Reeb vector field whose
contact action over `[0, k * T]` equals `k * T`. -/
theorem boothbyWang_iterateFiberCurve_action {E H W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold IM (⊤ : WithTop ℕ∞) W]
    (T : ℝ) [Fact (0 < T)] {θ : SmoothForm IM W ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (-mextDerivₗ IM 1 θ)) (w : W) (k : ℕ) :
    (θ.circleContactization T).IsContactForm ∧
      Function.Periodic (fun t : ℝ ↦ (w, (t : AddCircle T))) ((k : ℝ) * T) ∧
      IsMIntegralCurve (fun t : ℝ ↦ (w, (t : AddCircle T)))
        (θ.circleContactization T).reebVectorField ∧
      pathIntegral (θ.circleContactization T).1
        (fun t : ℝ ↦ (w, (t : AddCircle T))) 0 ((k : ℝ) * T) = (k : ℝ) * T := by
  refine ⟨(isContactForm_circleContactization_iff T).2 hθ,
    (periodic_fiberCurve T w).nat_mul k,
    isMIntegralCurve_fiberCurve_reebVectorField T hθ w, ?_⟩
  rw [pathIntegral_circleContactization_fiberCurve, sub_zero]

/-- Along any integral curve `γ` of the Reeb vector field of a contact form `α`, the line
integral `pathIntegral α.1 γ a b` equals `b - a`. -/
theorem pathIntegral_isMIntegralCurve_reebVectorField {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM (⊤ : WithTop ℕ∞) M]
    {α : SmoothForm IM M ℝ 1} (hα : α.IsContactForm) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ α.reebVectorField) (a b : ℝ) :
    pathIntegral α.1 γ a b = b - a := by
  rw [pathIntegral_def]
  have hint (t : ℝ) : α.1 (γ t) (fun _ ↦ Manifold.curveVelocity IM γ t) = (1 : ℝ) := by
    rw [(TauCeti.Manifold.isMIntegralCurve_iff_curveVelocity_eq.1 hγ t).2]
    have hvec : (fun _ : Fin 1 ↦ α.reebVectorField (γ t)) = ![α.reebVectorField (γ t)] := by
      ext i; fin_cases i; rfl
    rw [hvec]; exact hα.apply_reebVectorField (γ t)
  simp_rw [hint]
  exact (intervalIntegral.integral_const (1 : ℝ)).trans (by simp)

private def complexMulILinearIsometry (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) where
  toLinearMap :=
    { toFun v := Complex.I • v
      map_add' := smul_add Complex.I
      map_smul' r v := by
        rw [RingHom.id_apply, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm,
          ← smul_smul] }
  norm_map' v := by change ‖Complex.I • v‖ = ‖v‖; rw [norm_smul, Complex.norm_I, one_mul]

/-- Canonical linear symplectic form `ω₀(u, v) = ⟪i • u, v⟫_ℝ` on `EuclideanSpace ℂ (Fin (n + 1))`.
-/
noncomputable def stdComplexSymplecticForm (n : ℕ) :
    SymplecticForm (EuclideanSpace ℂ (Fin (n + 1))) :=
  let J := complexMulILinearIsometry n
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℂ (Fin (n + 1))) :=
    { toFun u :=
        { toFun v := inner ℝ (Complex.I • u) v
          map_add' := inner_add_right _
          map_smul' r v := by simp [real_inner_smul_right] }
      map_add' u₁ u₂ := by ext v; simp [smul_add, inner_add_left]
      map_smul' r u := by
        ext v; simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, smul_eq_mul]
        rw [← Complex.coe_smul, smul_smul, mul_comm, ← smul_smul, Complex.coe_smul,
          real_inner_smul_left] }
  have halt : B.IsAlt := fun u ↦ by
    change inner ℝ (Complex.I • u) u = 0
    have h := J.inner_map_map (Complex.I • u) u
    change inner ℝ (Complex.I • (Complex.I • u)) (Complex.I • u) = inner ℝ (Complex.I • u) u at h
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, inner_neg_left, real_inner_comm] at h; linarith
  { toBilinForm := B
    isAlt := halt
    nondegenerate := halt.isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ by
      have h0 : inner ℝ (Complex.I • u) (-(Complex.I • u)) = 0 := hu (-(Complex.I • u))
      rw [inner_neg_right, real_inner_self_eq_norm_sq, neg_eq_zero, sq_eq_zero_iff, norm_smul,
        Complex.norm_I, one_mul, norm_eq_zero] at h0
      exact h0 }

/-- Evaluation formula for `stdComplexSymplecticForm`. -/
@[simp]
theorem stdComplexSymplecticForm_apply (n : ℕ) (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    stdComplexSymplecticForm n u v = inner ℝ (Complex.I • u) v := by
  unfold stdComplexSymplecticForm; rfl

/-- Compatibility of `stdComplexSymplecticForm n` with scalar multiplication by `Complex.I`. -/
theorem stdComplexSymplecticForm_apply_I_right (n : ℕ) (u v : EuclideanSpace ℂ (Fin (n + 1))) :
    stdComplexSymplecticForm n u (Complex.I • v) = inner ℝ u v := by
  rw [stdComplexSymplecticForm_apply]; exact (complexMulILinearIsometry n).inner_map_map u v

private theorem norm_cexp_two_mul_I_smul {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (t : ℝ) :
    Complex.exp (2 * (t : ℂ) * Complex.I) • (x : EuclideanSpace ℂ (Fin (n + 1))) ∈
      Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul,
    show 2 * (t : ℂ) * Complex.I = (((2 * t : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_eq_of_mem_sphere]

/-- The Hopf Reeb orbit `t ↦ e^{2 i t} • x` on `S^{2n+1} ⊂ ℂ^{n+1}`. -/
noncomputable def hopfReebCurve {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (t : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
  ⟨Complex.exp (2 * (t : ℂ) * Complex.I) • (x : EuclideanSpace ℂ (Fin (n + 1))),
    norm_cexp_two_mul_I_smul x t⟩

/-- Ambient Euclidean value of `hopfReebCurve x t`. -/
@[simp]
theorem coe_hopfReebCurve {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (t : ℝ) :
    (hopfReebCurve x t : EuclideanSpace ℂ (Fin (n + 1))) =
      Complex.exp (2 * (t : ℂ) * Complex.I) • (x : EuclideanSpace ℂ (Fin (n + 1))) := by
  unfold hopfReebCurve; rfl

/-- `hopfReebCurve x` is `(k * π)`-periodic for every iterate `k : ℕ`. -/
theorem periodic_hopfReebCurve {n : ℕ}
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (k : ℕ) :
    Function.Periodic (hopfReebCurve x) ((k : ℝ) * Real.pi) := by
  have hpi : Function.Periodic (hopfReebCurve x) Real.pi := fun t ↦ by
    apply Subtype.ext; rw [coe_hopfReebCurve, coe_hopfReebCurve]; congr 1; push_cast
    rw [mul_add, add_mul, Complex.exp_add,
      show 2 * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  exact hpi.nat_mul k

/-- `hopfReebCurve x` is an integral curve of the Reeb vector field of `ω.sphereContactForm`. -/
theorem isMIntegralCurve_hopfReebCurve {n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * n + 1 + 1)]
    (ω : SymplecticForm (EuclideanSpace ℂ (Fin (n + 1))))
    (hω : ∀ u v, ω u (Complex.I • v) = inner ℝ u v)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    IsMIntegralCurve (hopfReebCurve x) ((ω.sphereContactForm (2 * n + 1)).reebVectorField) := by
  let E := EuclideanSpace ℂ (Fin (n + 1))
  let γamb : ℝ → E := fun t ↦ Complex.exp (2 * (t : ℂ) * Complex.I) • (x : E)
  have hexp_smooth : ContDiff ℝ ⊤ (fun t : ℝ ↦ Complex.exp (2 * (t : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp (((contDiff_const (c := (2 : ℂ))).mul
      Complex.ofRealCLM.contDiff).mul (contDiff_const (c := Complex.I)))
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (2 * n + 1)) 1 (hopfReebCurve x) :=
    ((hexp_smooth.smul contDiff_const).of_le (by simp)).contMDiff.codRestrict_sphere
      (n := 2 * n + 1) (norm_cexp_two_mul_I_smul x)
  rw [TauCeti.Manifold.isMIntegralCurve_iff_curveVelocity_eq]
  intro t
  have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (2 * n + 1)) (hopfReebCurve x) t :=
    hγ_smooth.mdifferentiable one_ne_zero t
  refine ⟨hdiff, ?_⟩
  apply injective_mvfderiv_subtypeVal_sphere (n := 2 * n + 1) (hopfReebCurve x t)
  rw [SymplecticForm.mvfderiv_reebVectorField_sphereContactForm ω hω (hopfReebCurve x t)]
  have hcoe_diff : MDifferentiableAt (𝓡 (2 * n + 1)) 𝓘(ℝ, E)
      ((↑) : Metric.sphere (0 : E) 1 → E) (hopfReebCurve x t) :=
    (contMDiff_coe_sphere (n := 2 * n + 1) (m := 1) (hopfReebCurve x t)).mdifferentiableAt
      one_ne_zero
  have hc := TauCeti.Manifold.hasDerivAt_comp_curve hcoe_diff
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hdiff)
  have heq_fn : ((↑) : Metric.sphere (0 : E) 1 → E) ∘ hopfReebCurve x = γamb :=
    funext (coe_hopfReebCurve x)
  rw [heq_fn] at hc
  have hderiv : HasDerivAt γamb ((2 : ℝ) • (Complex.I • (hopfReebCurve x t : E))) t := by
    have harg : HasDerivAt (fun s : ℝ ↦ 2 * (s : ℂ) * Complex.I) ((2 : ℂ) * Complex.I) t := by
      simpa [mul_assoc] using (Complex.ofRealCLM.hasDerivAt.const_mul (2 : ℂ)).mul_const Complex.I
    convert harg.cexp.smul_const (x : E) using 1
    rw [coe_hopfReebCurve, ← Complex.coe_smul, smul_smul, smul_smul]; congr 1; push_cast; ring
  exact hc.unique hderiv

/-- **Sphere Reeb orbit iterate index theorem.** On `S^{2n+1} ⊂ ℂ^{n+1}` with
`ω.sphereContactForm (2 * n + 1)` for a compatible linear symplectic form `ω`, `hopfReebCurve x`
is a `(k * π)`-periodic Reeb integral curve of action `k * π`, matching `t ↦ e^{2π i k t} • 1`
in `U(n + 1)` with exact Robbin–Salamon index `2 * k * (n + 1)`. -/
theorem sphereReeb_iterateIndex_eq {n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin (n + 1))) = 2 * n + 1 + 1)]
    (ω : SymplecticForm (EuclideanSpace ℂ (Fin (n + 1))))
    (hω : ∀ u v, ω u (Complex.I • v) = inner ℝ u v)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) (k : ℕ) :
    let w : Fin (n + 1) → ℝ := fun _ ↦ 1
    let hw : ∀ j, ∃ r : ℤ, (k : ℝ) * w j = r := fun _ ↦ ⟨k, by simp [w]⟩
    IsMIntegralCurve (hopfReebCurve x) ((ω.sphereContactForm (2 * n + 1)).reebVectorField) ∧
      Function.Periodic (hopfReebCurve x) ((k : ℝ) * Real.pi) ∧
      pathIntegral (ω.sphereContactForm (2 * n + 1)).1 (hopfReebCurve x) 0 ((k : ℝ) * Real.pi) =
        (k : ℝ) * Real.pi ∧
      (∀ t : I,
        (hopfReebCurve x ((k : ℝ) * Real.pi * (t : ℝ)) : EuclideanSpace ℂ (Fin (n + 1))) =
          Complex.exp (2 * Real.pi * (k : ℝ) * (t : ℝ) * Complex.I) •
            (x : EuclideanSpace ℂ (Fin (n + 1)))) ∧
      robbinSalamonIndex (symplecticIterateLoop k w hw) =
        2 * (k : ℝ) * ((n + 1 : ℕ) : ℝ) ∧
      robbinSalamonIndex
          (((iterateUnitaryLoop (scalarRotationLoop (Fin (n + 1))) k).map
            continuous_ofUnitary).cast (map_one ofUnitary).symm (map_one ofUnitary).symm) =
        2 * (k : ℝ) * ((n + 1 : ℕ) : ℝ) := by
  intro w hw
  have hint := isMIntegralCurve_hopfReebCurve ω hω x
  refine ⟨hint, periodic_hopfReebCurve x k, ?_, fun t ↦ ?_, ?_, ?_⟩
  · rw [pathIntegral_isMIntegralCurve_reebVectorField
      (ω.isContactForm_sphereContactForm (n := 2 * n + 1)) hint, sub_zero]
  · rw [coe_hopfReebCurve]; congr 1; congr 1; push_cast; ring
  · rw [robbinSalamonIndex_symplecticIterateLoop]; simp [w]
  · rw [robbinSalamonIndex_cast, robbinSalamonIndex_eq_two_mul_degree_detCircle,
      degree_detCircle_iterateUnitaryLoop, ← maslovIndex_map_ofUnitary,
      maslovIndex_scalarRotationLoop]
    push_cast; simp [Fintype.card_fin]; ring

private noncomputable def detShiftAngles (n : ℕ) (deg : ℤ) : Fin (n + 1) → ℝ :=
  Fin.cases (2 * Real.pi * (deg : ℝ)) (fun _ ↦ 0)

/-- Canonical unitary loop in `U(n + 1)` with determinant winding degree `deg : ℤ`. -/
noncomputable def detShiftLoop (n : ℕ) (deg : ℤ) :
    Path (1 : unitaryGroup (Fin (n + 1)) ℂ) 1 :=
  (unitaryDiagonalAnglePath (detShiftAngles n deg)).cast rfl (by
    have harg : (fun j ↦ Circle.exp (detShiftAngles n deg j)) = 1 := by
      funext j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨_, rfl⟩
      · simpa [detShiftAngles] using Circle.exp_two_pi_mul_int deg
      · simp [detShiftAngles]
    rw [harg, map_one])

/-- Determinant winding degree of `detShiftLoop n deg` equals `deg`. -/
@[simp]
theorem degree_detCircle_detShiftLoop (n : ℕ) (deg : ℤ) :
    Circle.degree ((detShiftLoop n deg).map continuous_detCircle) = deg := by
  refine Circle.degree_eq_of_sub_eq _ (θ := fun t : I ↦ 2 * Real.pi * (deg : ℝ) * (t : ℝ))
    (continuous_const.mul continuous_subtype_val) (fun t ↦ ?_) (by simp [mul_comm])
  apply Subtype.ext; rw [Circle.coe_exp]; symm
  change (detCircle (detShiftLoop n deg t) : ℂ) = _; rw [coe_detCircle]
  change (unitaryDiagonalAnglePath (detShiftAngles n deg) t :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).det = _
  rw [coe_unitaryDiagonalAnglePath_apply, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [detShiftAngles]

/-- Local meridian normal-plus-tangential rotation weights `(-1, 0, ..., 0)` on `Fin (n + 1)`. -/
def meridianRotationWeights (n : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cases (-1 : ℝ) (fun _ ↦ 0)

/-- The meridian rotation weights sum to `-1`. -/
@[simp]
theorem meridianRotationWeights_sum (n : ℕ) :
    ∑ j : Fin (n + 1), meridianRotationWeights n j = -1 := by
  rw [Fin.sum_univ_succ]; simp [meridianRotationWeights]

/-- Every multiple `(k : ℝ) * meridianRotationWeights n j` is an integer. -/
theorem meridianRotationWeights_int_mul (n k : ℕ) (j : Fin (n + 1)) :
    ∃ r : ℤ, (k : ℝ) * meridianRotationWeights n j = r := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨_, rfl⟩
  · exact ⟨-(k : ℤ), by simp [meridianRotationWeights]⟩
  · exact ⟨0, by simp [meridianRotationWeights]⟩

/-- **Kwon–van Koert / McLean adjunction and discrepancy formula.** Let `(X, Y)` have ambient
complex dimension `n + 1`, normal bundle degree `d > 0`, canonical Chern class `cK : ℤ`
(`c₁(K_X)`), adjunction class `cY := cK + d` (`c₁(K_Y)`), and discrepancy `a := -cK / d - 1`.
For `k = m * d`, shifting the `k`-fold meridian loop (`-k` local normal winding) by a canonical
trivialization loop `U` of degree `-m * cK` gives Robbin–Salamon index
`2 * k * a = 2 * m * (-cK - d)`. -/
theorem adjunctionDiscrepancy_iterateReebIndex (n d m : ℕ) (hd : 0 < d) (cK : ℤ)
    (U : Path (1 : unitaryGroup (Fin (n + 1)) ℂ) 1)
    (hU : Circle.degree (U.map continuous_detCircle) = -(m : ℤ) * cK) :
    let a : ℝ := -(cK : ℝ) / (d : ℝ) - 1
    let cY : ℤ := cK + (d : ℤ)
    (cK : ℝ) + (1 + a) * (d : ℝ) = 0 ∧
      (cY : ℝ) + a * (d : ℝ) = 0 ∧
      robbinSalamonIndex
          (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
            (map_one ofUnitary).symm).mul
            (symplecticIterateLoop (m * d) (meridianRotationWeights n)
              (meridianRotationWeights_int_mul n (m * d)))) =
        2 * ((m * d : ℕ) : ℝ) * a ∧
      robbinSalamonIndex
          (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
            (map_one ofUnitary).symm).mul
            (symplecticIterateLoop (m * d) (meridianRotationWeights n)
              (meridianRotationWeights_int_mul n (m * d)))) =
        2 * (m : ℝ) * (-(cK : ℝ) - (d : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hrs :
      robbinSalamonIndex
          (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
            (map_one ofUnitary).symm).mul (symplecticIterateLoop (m * d)
              (meridianRotationWeights n) (meridianRotationWeights_int_mul n (m * d)))) =
        2 * (m : ℝ) * (-(cK : ℝ) - (d : ℝ)) := by
    rw [robbinSalamonIndex_unitary_mul_symplecticIterateLoop, meridianRotationWeights_sum, hU]
    push_cast; ring
  refine ⟨?_, ?_, ?_, hrs⟩
  · field_simp [hd_ne]; ring
  · push_cast; field_simp [hd_ne]; ring
  · rw [hrs]; push_cast; field_simp [hd_ne]

/-- Divisibility variant (`d ∣ k`) of `adjunctionDiscrepancy_iterateReebIndex`. -/
theorem adjunctionDiscrepancy_iterateReebIndex_of_dvd (n d k : ℕ) (hd : 0 < d) (hdk : d ∣ k)
    (cK : ℤ) (U : Path (1 : unitaryGroup (Fin (n + 1)) ℂ) 1)
    (hU : Circle.degree (U.map continuous_detCircle) = -((k / d : ℕ) : ℤ) * cK) :
    let a : ℝ := -(cK : ℝ) / (d : ℝ) - 1
    robbinSalamonIndex
        (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
          (map_one ofUnitary).symm).mul
          (symplecticIterateLoop k (meridianRotationWeights n)
            (meridianRotationWeights_int_mul n k))) =
      2 * (k : ℝ) * a := by
  obtain ⟨m, rfl⟩ := hdk; have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  rw [Nat.mul_div_right m hd] at hU
  rw [robbinSalamonIndex_unitary_mul_symplecticIterateLoop, meridianRotationWeights_sum, hU]
  push_cast; field_simp [hd_ne]; ring

/-- **Degree-`d` projective hypersurface specialization (`Y_d ⊂ ℂP^{n+1}`, `cK = -(n + 2)`).**
At multiplicity `k = m * d`, `a = (n + 2) / d - 1`, giving index `2 * k * ((n + 2) / d - 1)`,
specializing to `2 * k * (n + 1)` (`d = 1`) and `k * n` (`d = 2`). -/
theorem projHypersurface_iterateReebIndex (n d m : ℕ) (hd : 0 < d) :
    let U := detShiftLoop n ((m : ℤ) * (n + 2 : ℤ))
    let idx := robbinSalamonIndex
      (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
        (map_one ofUnitary).symm).mul
        (symplecticIterateLoop (m * d) (meridianRotationWeights n)
          (meridianRotationWeights_int_mul n (m * d))))
    idx = 2 * ((m * d : ℕ) : ℝ) * ((n + 2 : ℝ) / (d : ℝ) - 1) ∧
      (d = 1 → idx = 2 * ((m * d : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ∧
      (d = 2 → idx = ((m * d : ℕ) : ℝ) * (n : ℝ)) := by
  intro U idx
  have hU : Circle.degree (U.map continuous_detCircle) = -(m : ℤ) * (-(n + 2 : ℤ)) := by
    rw [degree_detCircle_detShiftLoop]; ring
  have hidx : idx = 2 * ((m * d : ℕ) : ℝ) * ((n + 2 : ℝ) / (d : ℝ) - 1) := by
    simpa [idx] using (adjunctionDiscrepancy_iterateReebIndex n d m hd (-(n + 2 : ℤ)) U hU).2.2.1
  refine ⟨hidx, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; rw [hidx]; push_cast; ring
  · subst h; rw [hidx]; push_cast; ring

end BoothbyWangAndAdjunction

/-! ### 4. Symplectic Trivialization Comparison and Positive/Negative Witnesses -/

section TrivializationComparisonAndWitnesses

open scoped Manifold

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Difference of Robbin–Salamon indices for two trivializations of a path `Ψ : Path A B`
differing by symplectic loops `Φ₁, Φ₂ : Path 1 1`. -/
theorem robbinSalamonIndex_trivialization_diff {A B : GLSymplectic n ℝ} (Ψ : Path A B)
    (Φ₁ Φ₂ : Path (1 : GLSymplectic n ℝ) 1) :
    robbinSalamonIndex (Φ₁.mul Ψ) - robbinSalamonIndex (Φ₂.mul Ψ) =
      2 * ((GLSymplectic.maslovIndex Φ₁ : ℝ) - (GLSymplectic.maslovIndex Φ₂ : ℝ)) := by
  rw [robbinSalamonIndex_mul, robbinSalamonIndex_mul]; ring

/-- Difference of Robbin–Salamon indices for two unitary trivialization shifts `U₁, U₂`. -/
theorem robbinSalamonIndex_unitary_trivialization_diff {A B : GLSymplectic n ℝ} (Ψ : Path A B)
    (U₁ U₂ : Path (1 : unitaryGroup n ℂ) 1) :
    robbinSalamonIndex
        (((U₁.map continuous_ofUnitary).cast (map_one ofUnitary).symm
          (map_one ofUnitary).symm).mul Ψ) -
      robbinSalamonIndex
        (((U₂.map continuous_ofUnitary).cast (map_one ofUnitary).symm
          (map_one ofUnitary).symm).mul Ψ) =
      2 * ((Circle.degree (U₁.map continuous_detCircle) : ℝ) -
        (Circle.degree (U₂.map continuous_detCircle) : ℝ)) := by
  rw [robbinSalamonIndex_mul_unitary, robbinSalamonIndex_mul_unitary]; ring

/-- **Symplectic trivialization comparison at common orbit multiples.**
1. Two trivializations of a symplectic path `Ψ` differing by loops `Φ₁, Φ₂` have index difference
   `2 * (maslovIndex Φ₁ - maslovIndex Φ₂)` and agree iff `maslovIndex Φ₁ = maslovIndex Φ₂`.
2. Given two rational trivialization slopes `(p₁, r₁)` and `(p₂, r₂)` (`r₁ ≠ 0`, `r₂ ≠ 0`,
   `p₁ / r₁ = p₂ / r₂`) realized by unitary loops `U₁, U₂` of degrees `p₁, p₂`, at any common
   multiple `k` (`r₁ ∣ k`, `r₂ ∣ k`) of a unitary rotation loop, the `k`-fold trivialized indices
   coincide identically and equal `2 * k * (∑ j, w_j + p₁ / r₁)`. -/
theorem trivializationChange_commonMultiple_indexEq :
    (∀ {A B : GLSymplectic n ℝ} (Ψ : Path A B) (Φ₁ Φ₂ : Path (1 : GLSymplectic n ℝ) 1),
      robbinSalamonIndex (Φ₁.mul Ψ) - robbinSalamonIndex (Φ₂.mul Ψ) =
        2 * ((GLSymplectic.maslovIndex Φ₁ : ℝ) - (GLSymplectic.maslovIndex Φ₂ : ℝ)) ∧
      (robbinSalamonIndex (Φ₁.mul Ψ) = robbinSalamonIndex (Φ₂.mul Ψ) ↔
        GLSymplectic.maslovIndex Φ₁ = GLSymplectic.maslovIndex Φ₂)) ∧
    (∀ (p₁ p₂ : ℤ) (r₁ r₂ k : ℕ) (_hr₁ : r₁ ≠ 0) (_hr₂ : r₂ ≠ 0)
      (_hslope : (p₁ : ℝ) / (r₁ : ℝ) = (p₂ : ℝ) / (r₂ : ℝ))
      (_h1 : r₁ ∣ k) (_h2 : r₂ ∣ k) (w : n → ℝ) (hkw : ∀ j, ∃ c : ℤ, (k : ℝ) * w j = c)
      (U₁ U₂ : Path (1 : unitaryGroup n ℂ) 1),
      Circle.degree (U₁.map continuous_detCircle) = p₁ →
      Circle.degree (U₂.map continuous_detCircle) = p₂ →
      robbinSalamonIndex
          ((((iterateUnitaryLoop U₁ (k / r₁)).map continuous_ofUnitary).cast
            (map_one ofUnitary).symm (map_one ofUnitary).symm).mul
            (symplecticIterateLoop k w hkw)) =
        robbinSalamonIndex
          ((((iterateUnitaryLoop U₂ (k / r₂)).map continuous_ofUnitary).cast
            (map_one ofUnitary).symm (map_one ofUnitary).symm).mul
            (symplecticIterateLoop k w hkw)) ∧
      robbinSalamonIndex
          ((((iterateUnitaryLoop U₁ (k / r₁)).map continuous_ofUnitary).cast
            (map_one ofUnitary).symm (map_one ofUnitary).symm).mul
            (symplecticIterateLoop k w hkw)) =
        2 * (k : ℝ) * (∑ j, w j + (p₁ : ℝ) / (r₁ : ℝ))) := by
  refine ⟨fun Ψ Φ₁ Φ₂ ↦ ⟨robbinSalamonIndex_trivialization_diff Ψ Φ₁ Φ₂, ?_⟩, ?_⟩
  · refine ⟨fun h ↦ Int.cast_injective (α := ℝ) ?_,
      fun h ↦ sub_eq_zero.1 (by rw [robbinSalamonIndex_trivialization_diff, h, sub_self, mul_zero])⟩
    have hsub : 2 * ((GLSymplectic.maslovIndex Φ₁ : ℝ) - (GLSymplectic.maslovIndex Φ₂ : ℝ)) = 0 :=
      (robbinSalamonIndex_trivialization_diff Ψ Φ₁ Φ₂).symm.trans (sub_eq_zero.2 h)
    linarith
  · intro p₁ p₂ r₁ r₂ k hr₁ hr₂ hslope h1 h2 w hkw U₁ U₂ hU₁ hU₂
    have hdiv (r : ℕ) (hr : r ≠ 0) (hdvd : r ∣ k) : ((k / r : ℕ) : ℝ) = (k : ℝ) / (r : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.2 hr)]; exact_mod_cast Nat.div_mul_cancel hdvd
    have hidx (p : ℤ) (r : ℕ) (hr : r ≠ 0) (hdvd : r ∣ k) (U : Path (1 : unitaryGroup n ℂ) 1)
        (hU : Circle.degree (U.map continuous_detCircle) = p) :
        robbinSalamonIndex ((((iterateUnitaryLoop U (k / r)).map continuous_ofUnitary).cast
            (map_one ofUnitary).symm (map_one ofUnitary).symm).mul
            (symplecticIterateLoop k w hkw)) = 2 * (k : ℝ) * (∑ j, w j + (p : ℝ) / (r : ℝ)) := by
      rw [robbinSalamonIndex_unitary_mul_symplecticIterateLoop,
        degree_detCircle_iterateUnitaryLoop, hU, Int.cast_mul, Int.cast_natCast, hdiv r hr hdvd]
      ring
    have hidx₁ := hidx p₁ r₁ hr₁ h1 U₁ hU₁
    have hidx₂ := hidx p₂ r₂ hr₂ h2 U₂ hU₂
    exact ⟨hidx₁.trans (by rw [hslope, ← hidx₂]), hidx₁⟩

/-- Specialization of `trivializationChange_commonMultiple_indexEq` to `k = m * Nat.lcm r₁ r₂`. -/
theorem trivializationChange_lcm_indexEq (p₁ p₂ : ℤ) (r₁ r₂ m : ℕ) (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (hslope : (p₁ : ℝ) / (r₁ : ℝ) = (p₂ : ℝ) / (r₂ : ℝ)) (w : n → ℝ)
    (hkw : ∀ j, ∃ c : ℤ, ((m * Nat.lcm r₁ r₂ : ℕ) : ℝ) * w j = c)
    (U₁ U₂ : Path (1 : unitaryGroup n ℂ) 1)
    (hU₁ : Circle.degree (U₁.map continuous_detCircle) = p₁)
    (hU₂ : Circle.degree (U₂.map continuous_detCircle) = p₂) :
    robbinSalamonIndex
        ((((iterateUnitaryLoop U₁ (m * Nat.lcm r₁ r₂ / r₁)).map continuous_ofUnitary).cast
          (map_one ofUnitary).symm (map_one ofUnitary).symm).mul
          (symplecticIterateLoop (m * Nat.lcm r₁ r₂) w hkw)) =
      robbinSalamonIndex
        ((((iterateUnitaryLoop U₂ (m * Nat.lcm r₁ r₂ / r₂)).map continuous_ofUnitary).cast
          (map_one ofUnitary).symm (map_one ofUnitary).symm).mul
          (symplecticIterateLoop (m * Nat.lcm r₁ r₂) w hkw)) :=
  (trivializationChange_commonMultiple_indexEq.2 p₁ p₂ r₁ r₂ (m * Nat.lcm r₁ r₂) hr₁ hr₂ hslope
    (dvd_mul_of_dvd_right (Nat.dvd_lcm_left r₁ r₂) m)
    (dvd_mul_of_dvd_right (Nat.dvd_lcm_right r₁ r₂) m) w hkw U₁ U₂ hU₁ hU₂).1

private instance instFactOnePosReal : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

private def planeXDy : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1 :=
  ⟨_root_.Prod.realPlaneXDy,
    (TauCeti.isSmoothForm_modelSpace_iff.2 _root_.Prod.contDiff_realPlaneXDy).mem_smoothBundleForms⟩

private theorem isNondegenerate_neg_mextDerivₗ_planeXDy :
    TauCeti.SmoothTwoForm.IsNondegenerate (-TauCeti.mextDerivₗ 𝓘(ℝ, ℝ × ℝ) 1 planeXDy) := by
  rw [TauCeti.SmoothTwoForm.isNondegenerate_iff_separatingLeft]
  intro p v hv
  have h₁ := hv ((1, 0) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
  have h₂ := hv ((0, 1) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
  have hd : mextDeriv planeXDy.1 =
      fun q ↦ (_root_.Prod.realPlaneDx q).wedge (_root_.Prod.realPlaneDy q) :=
    TauCeti.Prod.mextDeriv_realPlaneXDy
  erw [TauCeti.SmoothBundleForm.eval₂_apply] at h₁ h₂
  rw [TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
    TauCeti.mextDerivₗ_apply, hd] at h₁ h₂
  let v' : ℝ × ℝ := v
  change -(p.realPlaneDx.wedge p.realPlaneDy) ![v', (1, 0)] = 0 at h₁
  change -(p.realPlaneDx.wedge p.realPlaneDy) ![v', (0, 1)] = 0 at h₂
  simp only [ContinuousAlternatingMap.wedge_apply_one_one, _root_.Prod.realPlaneDx_apply,
    _root_.Prod.realPlaneDy_apply, Matrix.cons_val_zero] at h₁ h₂
  exact Prod.ext (show v'.1 = 0 by linarith) (show v'.2 = 0 by linarith)

/-- **Positive circle-bundle and Reeb-index non-vacuity witnesses.**
1. On `S^3 ⊂ ℂ^2`, the primitive Hopf Reeb orbit has action `π` and unitary index `4`.
2. On `Q^2 ⊂ ℂP^3` (`d = 2`, `n = 2`, `k = 2`), the `2`-fold meridian-plus-shift loop has index `4`.
3. On `(ℝ × ℝ) × AddCircle 1`, `dt₁ - x dy` admits a `2`-periodic fiber Reeb orbit of action `2`.
-/
private theorem exists_unitaryCircleBundle_positiveS1Index_witness :
    (∃ (ω : SymplecticForm (EuclideanSpace ℂ (Fin 2)))
      (hfact : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 2 * 1 + 1 + 1))
      (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
      (γ : ℝ → Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      let _ := hfact
      γ 0 = x ∧
      IsMIntegralCurve γ ((ω.sphereContactForm 3).reebVectorField) ∧
      Function.Periodic γ Real.pi ∧
      pathIntegral (ω.sphereContactForm 3).1 γ 0 Real.pi = Real.pi ∧
      robbinSalamonIndex ((scalarRotationLoop (Fin 2)).map continuous_ofUnitary) = 4) ∧
    (∃ U : Path (1 : unitaryGroup (Fin 3) ℂ) 1,
      Circle.degree (U.map continuous_detCircle) = 4 ∧
      robbinSalamonIndex
          (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
            (map_one ofUnitary).symm).mul
            (symplecticIterateLoop 2 (meridianRotationWeights 2)
              (meridianRotationWeights_int_mul 2 2))) = 4) ∧
    (∃ θ : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ℝ 1,
      (θ.circleContactization 1).IsContactForm ∧
      IsMIntegralCurve (fun t : ℝ ↦ (((0 : ℝ), (0 : ℝ)), (t : AddCircle (1 : ℝ))))
        (θ.circleContactization 1).reebVectorField ∧
      Function.Periodic (fun t : ℝ ↦ (((0 : ℝ), (0 : ℝ)), (t : AddCircle (1 : ℝ)))) 2 ∧
      pathIntegral (θ.circleContactization 1).1
        (fun t : ℝ ↦ (((0 : ℝ), (0 : ℝ)), (t : AddCircle (1 : ℝ)))) 0 2 = 2) := by
  refine ⟨?_, ?_, ?_⟩
  · let instFact := TauCeti.factFinrankEuclideanSpaceComplex 1
    let x0 : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
      ⟨PiLp.single 2 0 (1 : ℂ), by
        rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
    have hsp := sphereReeb_iterateIndex_eq (n := 1) (stdComplexSymplecticForm 1)
      (stdComplexSymplecticForm_apply_I_right 1) x0 1
    refine ⟨stdComplexSymplecticForm 1, instFact, x0, hopfReebCurve x0,
      Subtype.ext (by simp [coe_hopfReebCurve]), hsp.1, ?_, ?_, ?_⟩
    · simpa using hsp.2.1
    · simpa using hsp.2.2.1
    · rw [robbinSalamonIndex_map_ofUnitary_fullTurn]; norm_num
  · have hq := projHypersurface_iterateReebIndex 2 2 1 (by decide)
    exact ⟨detShiftLoop 2 4, by simp, (hq.2.2 rfl).trans (by norm_num)⟩
  · have hbw := boothbyWang_iterateFiberCurve_action (T := 1)
      isNondegenerate_neg_mextDerivₗ_planeXDy ((0 : ℝ), (0 : ℝ)) 2
    exact ⟨planeXDy, hbw.1, hbw.2.2.1, by simpa using hbw.2.1, by simpa using hbw.2.2.2⟩

/-- **Negative sharpness witness (nontrivial trivialization shift).** Multiplying a symplectic
path `Ψ : Path A B` by any unitary loop `U : Path 1 1` of nonzero determinant degree strictly
changes its Robbin–Salamon index; in particular `scalarRotationLoop n` shifts the index strictly
whenever `n` is nonempty. -/
theorem not_robbinSalamonIndex_mul_eq_of_nonzero_degree {A B : GLSymplectic n ℝ} (Ψ : Path A B) :
    (∀ U : Path (1 : unitaryGroup n ℂ) 1,
      Circle.degree (U.map continuous_detCircle) ≠ 0 →
      robbinSalamonIndex
          (((U.map continuous_ofUnitary).cast (map_one ofUnitary).symm
            (map_one ofUnitary).symm).mul Ψ) ≠
        robbinSalamonIndex Ψ) ∧
    (Nonempty n →
      robbinSalamonIndex
          ((((scalarRotationLoop n).map continuous_ofUnitary).cast (map_one ofUnitary).symm
            (map_one ofUnitary).symm).mul Ψ) ≠
        robbinSalamonIndex Ψ) := by
  refine ⟨fun U hdeg heq ↦ ?_, fun _ heq ↦ ?_⟩
  · rw [robbinSalamonIndex_mul_unitary] at heq
    have h0 : (Circle.degree (U.map continuous_detCircle) : ℝ) = 0 := by linarith
    exact hdeg (Int.cast_injective (α := ℝ) (by simpa using h0))
  · rw [robbinSalamonIndex_mul_unitary, ← maslovIndex_map_ofUnitary,
      maslovIndex_scalarRotationLoop] at heq
    push_cast at heq
    have hpos : (0 : ℝ) < (Fintype.card n : ℝ) := by exact_mod_cast Fintype.card_pos
    linarith

/-- **Negative sharpness witness (non-integer rotation turns).** For `w = 1 / 3` on `Fin 1` at
multiplicity `k = 1`, `k * w 0 ∉ ℤ`: the Robbin–Salamon index of `t ↦ e^{2π i (1/3) t}` equals
`1`, which strictly differs from the linear formula `2 * k * ∑ j, w_j = 2 / 3`. -/
theorem not_robbinSalamonIndex_iterate_linear_of_non_int :
    let w : Fin 1 → ℝ := fun _ ↦ (1 : ℝ) / 3
    let γ := unitaryDiagonalAnglePath fun j ↦ 2 * Real.pi * (((1 : ℕ) : ℝ) * w j)
    robbinSalamonIndex (γ.map continuous_ofUnitary) = 1 ∧
      robbinSalamonIndex (γ.map continuous_ofUnitary) ≠ 2 * ((1 : ℕ) : ℝ) * ∑ j : Fin 1, w j := by
  intro w γ
  have hidx : robbinSalamonIndex (γ.map continuous_ofUnitary) = 1 := by
    rw [robbinSalamonIndex_unitaryDiagonalAnglePath]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, w, Nat.cast_one,
      one_mul]
    rw [show 2 * Real.pi * ((1 : ℝ) / 3) / (2 * Real.pi) = (1 : ℝ) / 3 by
      field_simp [Real.pi_ne_zero]]
    have hfl : ⌊(1 : ℝ) / 3⌋ = 0 := Int.floor_eq_iff.2 ⟨by norm_num, by norm_num⟩
    have hcl : ⌈(1 : ℝ) / 3⌉ = 1 := Int.ceil_eq_iff.2 ⟨by norm_num, by norm_num⟩
    rw [hfl, hcl]; norm_num
  exact ⟨hidx, by rw [hidx]; norm_num [w]⟩

end TrivializationComparisonAndWitnesses

end PaperLib.LowDimTopology.Contact
