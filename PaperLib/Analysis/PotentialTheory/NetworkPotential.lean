/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Interval.Finset.Defs
public import TauCeti.Analysis.SpringSystem.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Nonlinear Geometric Spring Networks, Conservation Laws, and Stiffness Linearization

This module lifts `TauCeti.springPotential` and `TauCeti.springForce` from a single spring to a
finite ensemble `V` of particles in a real seminormed, normed, or inner product space, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Self-pairs (`j = i`)
contribute zero energy and force, and inactive pairs (`κ i j = 0`) require no non-collision
hypothesis in differentiability and linearization theorems.

## Main definitions

- `PaperLib.PotentialTheory.networkSpringPotential`: nonlinear pair-spring potential energy of a
  finite particle configuration `q : V → E`.
- `PaperLib.PotentialTheory.networkSpringForce`: net internal spring force on particle `i : V`.
- `PaperLib.PotentialTheory.networkLinearMomentum`,
  `PaperLib.PotentialTheory.networkAngularMomentum`,
  `PaperLib.PotentialTheory.networkMechanicalEnergy`: linear momentum, skew-adjoint angular
  momentum, and total mechanical energy.
- `PaperLib.PotentialTheory.IsInfinitesimalRigidMotion`: infinitesimal rigid motion predicate
  `u i = c + Ω (p i)` with skew-symmetric linear map `Ω`.
- `PaperLib.PotentialTheory.stiffnessOperator`: geometric stiffness operator
  `(V → F) →L[ℝ] (V → F)` at reference configuration `p`.

## Main results

- `PaperLib.PotentialTheory.springPotential_zero_stiffness`,
  `PaperLib.PotentialTheory.springPotential_self_norm`,
  `PaperLib.PotentialTheory.springPotential_linearIsometry`,
  `PaperLib.PotentialTheory.springForce_zero_stiffness`,
  `PaperLib.PotentialTheory.springForce_zero`,
  `PaperLib.PotentialTheory.springForce_self_norm`,
  `PaperLib.PotentialTheory.springForce_linearIsometry`: invariance and vanishing properties of
  `TauCeti.springPotential` and `TauCeti.springForce`.
- `PaperLib.PotentialTheory.networkSpringPotential_eq_quarter_sum`,
  `PaperLib.PotentialTheory.networkSpringPotential_eq_sum_erase`,
  `PaperLib.PotentialTheory.networkSpringPotential_eq_sum_lt`,
  `PaperLib.PotentialTheory.networkSpringPotential_eq_sum_Ioi`,
  `PaperLib.PotentialTheory.networkSpringPotential_fin_two`,
  `PaperLib.PotentialTheory.networkSpringPotential_nonneg`,
  `PaperLib.PotentialTheory.networkSpringPotential_eq_zero_iff`,
  `PaperLib.PotentialTheory.networkSpringForce_eq_sum`,
  `PaperLib.PotentialTheory.networkSpringForce_eq_sum_erase`,
  `PaperLib.PotentialTheory.networkSpringForce_fin_two_zero`,
  `PaperLib.PotentialTheory.networkSpringForce_fin_two_one`: sum decompositions, two-body
  specializations, and nonnegativity/zero-energy characterizations.
- `PaperLib.PotentialTheory.networkSpringPotential_add_const`,
  `PaperLib.PotentialTheory.networkSpringForce_add_const`,
  `PaperLib.PotentialTheory.networkSpringPotential_comp_linearIsometry`,
  `PaperLib.PotentialTheory.networkSpringForce_comp_linearIsometry`,
  `PaperLib.PotentialTheory.sum_networkSpringForce_eq_zero`,
  `PaperLib.PotentialTheory.sum_inner_networkSpringForce_skew_eq_zero`: Euclidean invariance,
  Newton's third law, and skew-adjoint torque balance.
- `PaperLib.PotentialTheory.hasFDerivAt_networkSpringPotential`,
  `PaperLib.PotentialTheory.fderiv_networkSpringPotential_apply`,
  `PaperLib.PotentialTheory.hasDerivAt_networkLinearMomentum_eq_zero`,
  `PaperLib.PotentialTheory.networkLinearMomentum_eq_of_newton`,
  `PaperLib.PotentialTheory.hasDerivAt_networkAngularMomentum_eq_zero`,
  `PaperLib.PotentialTheory.networkAngularMomentum_eq_of_newton`,
  `PaperLib.PotentialTheory.hasDerivAt_networkMechanicalEnergy_eq_zero`,
  `PaperLib.PotentialTheory.networkMechanicalEnergy_eq_of_newton`: Fréchet gradient of the
  network potential and Noether conservation laws along Newton trajectories.
- `PaperLib.PotentialTheory.isInfinitesimalRigidMotion_zero`,
  `PaperLib.PotentialTheory.isInfinitesimalRigidMotion_const`,
  `PaperLib.PotentialTheory.IsInfinitesimalRigidMotion.add`,
  `PaperLib.PotentialTheory.IsInfinitesimalRigidMotion.neg`,
  `PaperLib.PotentialTheory.IsInfinitesimalRigidMotion.sub`,
  `PaperLib.PotentialTheory.IsInfinitesimalRigidMotion.smul`,
  `PaperLib.PotentialTheory.IsInfinitesimalRigidMotion.inner_sub_eq_zero`: subspace structure and
  first-order bar preservation of infinitesimal rigid motions.
- `PaperLib.PotentialTheory.sum_inner_stiffnessOperator_eq`,
  `PaperLib.PotentialTheory.sum_inner_stiffnessOperator_comm`,
  `PaperLib.PotentialTheory.sum_inner_stiffnessOperator_self_eq`,
  `PaperLib.PotentialTheory.sum_inner_stiffnessOperator_self_nonneg`,
  `PaperLib.PotentialTheory.stiffnessOperator_eq_zero_tfae`,
  `PaperLib.PotentialTheory.stiffnessOperator_eq_zero_iff`,
  `PaperLib.PotentialTheory.stiffnessOperator_eq_zero_iff_sum_inner_eq_zero`,
  `PaperLib.PotentialTheory.IsInfinitesimalRigidMotion.stiffnessOperator_eq_zero`,
  `PaperLib.PotentialTheory.networkSpringForce_rest_eq_zero`,
  `PaperLib.PotentialTheory.hasFDerivAt_networkSpringForce_rest`,
  `PaperLib.PotentialTheory.fderiv_networkSpringForce_rest_apply`: symmetry, positive
  semidefiniteness, infinitesimal bar-rigidity kernel equivalence, and exact Fréchet
  linearization at rest.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics, vol. 60, Springer, 1989, DOI `10.1007/978-1-4757-2063-1`.
- P. Hartman, *Ordinary Differential Equations*, Classics in Applied Mathematics, vol. 38,
  SIAM, 2002, DOI `10.1137/1.9780898719222`.
- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, 2nd ed.,
  Grundlehren der mathematischen Wissenschaften, vol. 250, Springer, 1988,
  DOI `10.1007/978-1-4612-1037-5`.
- A. M. Perelomov, *Integrable Systems of Classical Mechanics and Lie Algebras*, Birkhäuser,
  1990, DOI `10.1007/978-3-0348-9257-5`.
- M. Fabrizio and A. Morro, *Mathematical Problems in Linear Viscoelasticity*, SIAM Studies in
  Applied Mathematics, vol. 12, SIAM, 1992, DOI `10.1137/1.9781611970807`.
-/

public section

open scoped InnerProductSpace RealInnerProductSpace

namespace PaperLib.PotentialTheory

open TauCeti

private lemma sum_sum_add_swap {V M : Type*} [Fintype V] [AddCommMonoid M] (g : V → V → M) :
    (∑ i : V, ∑ j : V, g i j) + (∑ i : V, ∑ j : V, g i j) =
      ∑ i : V, ∑ j : V, (g i j + g j i) := by
  nth_rw 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_add_distrib.symm

private lemma sum_sum_eq_zero_of_swap_neg {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {g : V → V → E} (hg : ∀ i j, g j i = -g i j) :
    ∑ i : V, ∑ j : V, g i j = 0 := by
  have htwo : ((2 : ℝ) • ∑ i : V, ∑ j : V, g i j) = 0 := by
    rw [two_smul, sum_sum_add_swap]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hg i j]; exact add_neg_cancel (g i j)
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

section SingleSpringHelpers

variable {E E' : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup E']

/-- A single spring of zero stiffness has zero potential energy. -/
theorem springPotential_zero_stiffness (ℓ₀ : ℝ) (w : E) : springPotential 0 ℓ₀ w = 0 := by
  simp [springPotential_def]

/-- A single spring whose rest length equals `‖w‖` has zero potential energy at `w`. -/
theorem springPotential_self_norm (κ : ℝ) (w : E) : springPotential κ ‖w‖ w = 0 := by
  simp [springPotential_def]

variable [NormedSpace ℝ E] [NormedSpace ℝ E']

/-- `TauCeti.springPotential` is invariant under any linear isometry `T : E →ₗᵢ[ℝ] E'`. -/
theorem springPotential_linearIsometry (κ ℓ₀ : ℝ) (T : E →ₗᵢ[ℝ] E') (w : E) :
    springPotential κ ℓ₀ (T w) = springPotential κ ℓ₀ w := by
  simp [springPotential_def]

/-- A single spring of zero stiffness exerts zero force. -/
theorem springForce_zero_stiffness (ℓ₀ : ℝ) (w : E) : springForce 0 ℓ₀ w = 0 := by
  simp [springForce_def]

/-- At zero separation vector `0 : E`, `TauCeti.springForce` vanishes. -/
theorem springForce_zero (κ ℓ₀ : ℝ) : springForce κ ℓ₀ (0 : E) = 0 := by
  simp [springForce_def]

/-- A single spring whose rest length equals `‖w‖` exerts zero force at `w`. -/
theorem springForce_self_norm (κ : ℝ) (w : E) : springForce κ ‖w‖ w = 0 := by
  simp [springForce_def]

/-- `TauCeti.springForce` is equivariant under any linear isometry `T : E →ₗᵢ[ℝ] E'`. -/
theorem springForce_linearIsometry (κ ℓ₀ : ℝ) (T : E →ₗᵢ[ℝ] E') (w : E) :
    springForce κ ℓ₀ (T w) = T (springForce κ ℓ₀ w) := by
  simp [springForce_def]

end SingleSpringHelpers

section NetworkPotential

variable {V E : Type*} [Fintype V] [SeminormedAddCommGroup E]

/-- Nonlinear spring potential energy of `q : V → E`, guarding diagonal pairs `j = i` to `0`. -/
noncomputable def networkSpringPotential (κ ℓ₀ : V → V → ℝ) (q : V → E) : ℝ :=
  (1 / 2) * ∑ i : V, ∑ j : V,
    (have := Classical.propDecidable (j = i);
      if j = i then 0 else springPotential (κ i j) (ℓ₀ i j) (q j - q i))

/-- Definitional unfolding of `networkSpringPotential` as half the off-diagonal pairwise spring
potential sum. -/
theorem networkSpringPotential_def (κ ℓ₀ : V → V → ℝ) (q : V → E) :
    networkSpringPotential κ ℓ₀ q = (1 / 2) * ∑ i : V, ∑ j : V,
      (have := Classical.propDecidable (j = i);
        if j = i then 0 else springPotential (κ i j) (ℓ₀ i j) (q j - q i)) :=
  (rfl)

/-- For zero stiffnesses, `networkSpringPotential` vanishes on every configuration. -/
@[simp, grind =]
theorem networkSpringPotential_zero_stiffness (ℓ₀ : V → V → ℝ) (q : V → E) :
    networkSpringPotential 0 ℓ₀ q = 0 := by
  simp [networkSpringPotential_def, springPotential_zero_stiffness]

/-- Explicit quarter-sum expansion of `networkSpringPotential` in squared length deviations. -/
theorem networkSpringPotential_eq_quarter_sum (κ ℓ₀ : V → V → ℝ) (q : V → E) :
    networkSpringPotential κ ℓ₀ q = (1 / 4) * ∑ i : V, ∑ j : V,
      (have := Classical.propDecidable (j = i);
        if j = i then 0 else κ i j * (‖q j - q i‖ - ℓ₀ i j) ^ 2) := by
  rw [networkSpringPotential_def, show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_assoc]
  congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte, springPotential_def]; ring

/-- Off-diagonal `Finset.univ.erase` representation of `networkSpringPotential`. -/
theorem networkSpringPotential_eq_sum_erase [DecidableEq V] (κ ℓ₀ : V → V → ℝ) (q : V → E) :
    networkSpringPotential κ ℓ₀ q =
      (1 / 2) * ∑ i : V, ∑ j ∈ Finset.univ.erase i,
        springPotential (κ i j) (ℓ₀ i j) (q j - q i) := by
  rw [networkSpringPotential_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]; simp only [↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

/-- Two-particle specialization of `networkSpringPotential` on `Fin 2` for symmetric `κ, ℓ₀`. -/
theorem networkSpringPotential_fin_two {κ ℓ₀ : Fin 2 → Fin 2 → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i) (q : Fin 2 → E) :
    networkSpringPotential κ ℓ₀ q = springPotential (κ 0 1) (ℓ₀ 0 1) (q 1 - q 0) := by
  rw [networkSpringPotential_eq_sum_erase, Fin.sum_univ_two]
  have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [h0, h1, Finset.sum_singleton, Finset.sum_singleton, hκ 1 0, hℓ 1 0, ← neg_sub (q 1) (q 0),
    springPotential_neg]
  ring

/-- Nonnegativity of `networkSpringPotential` when off-diagonal stiffnesses are nonnegative. -/
theorem networkSpringPotential_nonneg {κ : V → V → ℝ} (hκ : ∀ i j, i ≠ j → 0 ≤ κ i j)
    (ℓ₀ : V → V → ℝ) (q : V → E) : 0 ≤ networkSpringPotential κ ℓ₀ q := by
  rw [networkSpringPotential_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte]; exact springPotential_nonneg (hκ i j (Ne.symm hji)) _ _

/-- Zero-energy characterization of `networkSpringPotential` under nonnegative off-diagonal `κ`. -/
theorem networkSpringPotential_eq_zero_iff {κ : V → V → ℝ} (hκ : ∀ i j, i ≠ j → 0 ≤ κ i j)
    (ℓ₀ : V → V → ℝ) (q : V → E) :
    networkSpringPotential κ ℓ₀ q = 0 ↔ ∀ i j, i ≠ j → 0 < κ i j → ‖q j - q i‖ = ℓ₀ i j := by
  have hnn : ∀ i j : V, 0 ≤ (have := Classical.propDecidable (j = i);
      if j = i then (0 : ℝ) else springPotential (κ i j) (ℓ₀ i j) (q j - q i)) := fun i j ↦ by
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte]; exact springPotential_nonneg (hκ i j (Ne.symm hji)) _ _
  rw [networkSpringPotential_def, mul_eq_zero, or_iff_right (by norm_num),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j]
  constructor
  · intro h i j hij hpos
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn i k).mp
      (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simp only [hij.symm, ↓reduceIte] at hrow
    exact (springPotential_eq_zero_iff hpos.ne' _ _).mp hrow
  · intro h i _
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn i j).mpr fun j _ ↦ ?_
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte]
      rcases (hκ i j (Ne.symm hji)).eq_or_lt with hzero | hpos
      · rw [← hzero, springPotential_zero_stiffness]
      · exact (springPotential_eq_zero_iff hpos.ne' _ _).mpr (h i j (Ne.symm hji) hpos)

/-- Translation invariance of `networkSpringPotential` under a uniform shift `c : E`. -/
@[simp]
theorem networkSpringPotential_add_const (κ ℓ₀ : V → V → ℝ) (q : V → E) (c : E) :
    networkSpringPotential κ ℓ₀ (fun i ↦ q i + c) = networkSpringPotential κ ℓ₀ q := by
  simp only [networkSpringPotential_def, add_sub_add_right_eq_sub]

/-- Total nonlinear mechanical energy `(1 / 2) * ∑ i, m i * ‖v i‖ ^ 2 + networkSpringPotential`. -/
noncomputable def networkMechanicalEnergy (κ ℓ₀ : V → V → ℝ) (m : V → ℝ) (q v : V → E) : ℝ :=
  (1 / 2) * ∑ i : V, m i * ‖v i‖ ^ 2 + networkSpringPotential κ ℓ₀ q

/-- Definitional unfolding of `networkMechanicalEnergy` as kinetic energy plus
`networkSpringPotential`. -/
theorem networkMechanicalEnergy_def (κ ℓ₀ : V → V → ℝ) (m : V → ℝ) (q v : V → E) :
    networkMechanicalEnergy κ ℓ₀ m q v =
      (1 / 2) * ∑ i : V, m i * ‖v i‖ ^ 2 + networkSpringPotential κ ℓ₀ q :=
  (rfl)

/-- At zero velocity, `networkMechanicalEnergy` reduces to `networkSpringPotential`. -/
@[simp, grind =]
theorem networkMechanicalEnergy_zero_vel (κ ℓ₀ : V → V → ℝ) (m : V → ℝ) (q : V → E) :
    networkMechanicalEnergy κ ℓ₀ m q 0 = networkSpringPotential κ ℓ₀ q := by
  simp [networkMechanicalEnergy_def]

/-- For zero particle masses, `networkMechanicalEnergy` reduces to `networkSpringPotential`. -/
@[simp, grind =]
theorem networkMechanicalEnergy_zero_mass (κ ℓ₀ : V → V → ℝ) (q v : V → E) :
    networkMechanicalEnergy κ ℓ₀ 0 q v = networkSpringPotential κ ℓ₀ q := by
  simp [networkMechanicalEnergy_def]

/-- Nonnegativity of `networkMechanicalEnergy` for nonnegative masses and stiffnesses. -/
theorem networkMechanicalEnergy_nonneg {κ : V → V → ℝ} (hκ : ∀ i j, i ≠ j → 0 ≤ κ i j)
    (ℓ₀ : V → V → ℝ) {m : V → ℝ} (hm : ∀ i, 0 ≤ m i) (q v : V → E) :
    0 ≤ networkMechanicalEnergy κ ℓ₀ m q v := by
  rw [networkMechanicalEnergy_def]
  exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hm i) (sq_nonneg _))) (networkSpringPotential_nonneg hκ ℓ₀ q)

end NetworkPotential

section OrderedNetworkPotential

variable {V E : Type*} [Fintype V] [LinearOrder V] [SeminormedAddCommGroup E]

/-- Strict upper-triangular sum representation of `networkSpringPotential` for symmetric `κ, ℓ₀`. -/
theorem networkSpringPotential_eq_sum_lt {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i) (q : V → E) :
    networkSpringPotential κ ℓ₀ q =
      ∑ i : V, ∑ j : V with i < j, springPotential (κ i j) (ℓ₀ i j) (q j - q i) := by
  rw [networkSpringPotential_def]
  have hsplit : ∀ i j : V, (have := Classical.propDecidable (j = i);
      if j = i then (0 : ℝ) else springPotential (κ i j) (ℓ₀ i j) (q j - q i)) =
      (if i < j then springPotential (κ i j) (ℓ₀ i j) (q j - q i) else 0) +
        (if j < i then springPotential (κ i j) (ℓ₀ i j) (q j - q i) else 0) := fun i j ↦ by
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp [hji, hji.ne, hji.not_gt]
    · simp
    · simp [hij, hij.ne', hij.not_gt]
  have hswap :
      (∑ i : V, ∑ j : V, if j < i then springPotential (κ i j) (ℓ₀ i j) (q j - q i) else 0) =
      ∑ i : V, ∑ j : V, if i < j then springPotential (κ i j) (ℓ₀ i j) (q j - q i) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [hκ i j, hℓ i j, ← neg_sub (q i) (q j), springPotential_neg]
  simp_rw [hsplit, Finset.sum_add_distrib, hswap, Finset.sum_filter]; ring

/-- Ordered-pair `Finset.Ioi` sum representation of `networkSpringPotential`. -/
theorem networkSpringPotential_eq_sum_Ioi [LocallyFiniteOrderTop V] {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i) (q : V → E) :
    networkSpringPotential κ ℓ₀ q =
      ∑ i : V, ∑ j ∈ Finset.Ioi i, springPotential (κ i j) (ℓ₀ i j) (q j - q i) := by
  rw [networkSpringPotential_eq_sum_lt hκ hℓ]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

end OrderedNetworkPotential

section NetworkForce

variable {V E E' : Type*} [Fintype V]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup E'] [NormedSpace ℝ E']

/-- Net internal spring force on particle `i : V` at configuration `q : V → E`. -/
noncomputable def networkSpringForce (κ ℓ₀ : V → V → ℝ) (q : V → E) (i : V) : E :=
  ∑ j : V, (have := Classical.propDecidable (j = i);
    if j = i then 0 else springForce (κ i j) (ℓ₀ i j) (q j - q i))

/-- Definitional unfolding of `networkSpringForce` as the off-diagonal sum of pairwise spring
forces. -/
theorem networkSpringForce_def (κ ℓ₀ : V → V → ℝ) (q : V → E) (i : V) :
    networkSpringForce κ ℓ₀ q i = ∑ j : V, (have := Classical.propDecidable (j = i);
      if j = i then 0 else springForce (κ i j) (ℓ₀ i j) (q j - q i)) :=
  (rfl)

/-- Since `springForce` vanishes at `0`, `networkSpringForce` equals the unguarded sum over `V`. -/
theorem networkSpringForce_eq_sum (κ ℓ₀ : V → V → ℝ) (q : V → E) (i : V) :
    networkSpringForce κ ℓ₀ q i = ∑ j : V, springForce (κ i j) (ℓ₀ i j) (q j - q i) := by
  rw [networkSpringForce_def]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji, springForce_zero]

/-- When `V` has decidable equality, `networkSpringForce` sums over `Finset.univ.erase i`. -/
theorem networkSpringForce_eq_sum_erase [DecidableEq V] (κ ℓ₀ : V → V → ℝ) (q : V → E) (i : V) :
    networkSpringForce κ ℓ₀ q i =
      ∑ j ∈ Finset.univ.erase i, springForce (κ i j) (ℓ₀ i j) (q j - q i) := by
  rw [networkSpringForce_def, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, add_zero]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]

/-- For zero stiffnesses, `networkSpringForce` vanishes on every configuration. -/
@[simp, grind =]
theorem networkSpringForce_zero_stiffness (ℓ₀ : V → V → ℝ) (q : V → E) :
    networkSpringForce 0 ℓ₀ q = 0 := by
  ext i; simp [networkSpringForce_eq_sum, springForce_zero_stiffness]

/-- At any rest configuration `p` with `ℓ₀ i j = ‖p j - p i‖`, the net internal force vanishes. -/
@[simp, grind =]
theorem networkSpringForce_rest_eq_zero (κ : V → V → ℝ) (p : V → E) :
    networkSpringForce κ (fun i j ↦ ‖p j - p i‖) p = 0 := by
  ext i; simp [networkSpringForce_eq_sum, springForce_self_norm]

/-- On `Fin 2`, the internal force on particle `0` is `springForce (κ 0 1) (ℓ₀ 0 1) (q 1 - q 0)`. -/
theorem networkSpringForce_fin_two_zero (κ ℓ₀ : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → E) :
    networkSpringForce κ ℓ₀ q 0 = springForce (κ 0 1) (ℓ₀ 0 1) (q 1 - q 0) := by
  rw [networkSpringForce_eq_sum, Fin.sum_univ_two]; simp [springForce_zero]

/-- On `Fin 2`, the internal force on particle `1` is
`-springForce (κ 1 0) (ℓ₀ 1 0) (q 1 - q 0)`. -/
theorem networkSpringForce_fin_two_one (κ ℓ₀ : Fin 2 → Fin 2 → ℝ) (q : Fin 2 → E) :
    networkSpringForce κ ℓ₀ q 1 = -springForce (κ 1 0) (ℓ₀ 1 0) (q 1 - q 0) := by
  rw [networkSpringForce_eq_sum, Fin.sum_univ_two, sub_self, springForce_zero, add_zero,
    ← neg_sub (q 1) (q 0), springForce_neg]

/-- Translation invariance of `networkSpringForce` under a uniform shift `c : E`. -/
@[simp]
theorem networkSpringForce_add_const (κ ℓ₀ : V → V → ℝ) (q : V → E) (c : E) :
    networkSpringForce κ ℓ₀ (fun i ↦ q i + c) = networkSpringForce κ ℓ₀ q := by
  ext i; simp only [networkSpringForce_eq_sum, add_sub_add_right_eq_sub]

/-- Linear-isometry invariance of `networkSpringPotential` under `T : E →ₗᵢ[ℝ] E'`. -/
@[simp, grind =]
theorem networkSpringPotential_comp_linearIsometry (κ ℓ₀ : V → V → ℝ) (T : E →ₗᵢ[ℝ] E')
    (q : V → E) : networkSpringPotential κ ℓ₀ (T ∘ q) = networkSpringPotential κ ℓ₀ q := by
  simp only [networkSpringPotential_def, Function.comp_apply, ← T.map_sub,
    springPotential_linearIsometry]

/-- Linear-isometry equivariance of `networkSpringForce` under `T : E →ₗᵢ[ℝ] E'`. -/
@[simp, grind =]
theorem networkSpringForce_comp_linearIsometry (κ ℓ₀ : V → V → ℝ) (T : E →ₗᵢ[ℝ] E')
    (q : V → E) (i : V) : networkSpringForce κ ℓ₀ (T ∘ q) i = T (networkSpringForce κ ℓ₀ q i) := by
  simp only [networkSpringForce_eq_sum, Function.comp_apply, ← T.map_sub,
    springForce_linearIsometry, map_sum]

/-- **Newton's third law**: for symmetric `κ` and `ℓ₀`, `∑ i, networkSpringForce κ ℓ₀ q i = 0`. -/
theorem sum_networkSpringForce_eq_zero {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i) (q : V → E) :
    ∑ i : V, networkSpringForce κ ℓ₀ q i = 0 := by
  simp_rw [networkSpringForce_eq_sum]
  refine sum_sum_eq_zero_of_swap_neg fun i j ↦ ?_
  rw [hκ j i, hℓ j i, ← neg_sub (q j) (q i), springForce_neg]

end NetworkForce

section LinearMomentum

variable {V E : Type*} [Fintype V] [AddCommMonoid E] [Module ℝ E]

/-- Total linear momentum `∑ i, m i • v i` of an ensemble with masses `m` and velocities `v`. -/
def networkLinearMomentum (m : V → ℝ) (v : V → E) : E := ∑ i : V, m i • v i

/-- Definitional unfolding of `networkLinearMomentum m v` as `∑ i, m i • v i`. -/
theorem networkLinearMomentum_def (m : V → ℝ) (v : V → E) :
    networkLinearMomentum m v = ∑ i : V, m i • v i := (rfl)

/-- At zero velocity, `networkLinearMomentum` vanishes. -/
@[simp, grind =]
theorem networkLinearMomentum_zero_right (m : V → ℝ) :
    networkLinearMomentum m (0 : V → E) = 0 := by simp [networkLinearMomentum_def]

/-- For zero particle masses, `networkLinearMomentum` vanishes. -/
@[simp, grind =]
theorem networkLinearMomentum_zero_left (v : V → E) :
    networkLinearMomentum (0 : V → ℝ) v = 0 := by simp [networkLinearMomentum_def]

end LinearMomentum

section LinearMomentumConservation

variable {V E : Type*} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along any Newton trajectory of a symmetric spring network, `networkLinearMomentum` has zero
time derivative. -/
theorem hasDerivAt_networkLinearMomentum_eq_zero {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i) {m : V → ℝ}
    {q v v' : ℝ → V → E} {t : ℝ} (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' t i) t)
    (hnewton : ∀ i, m i • v' t i = networkSpringForce κ ℓ₀ (q t) i) :
    HasDerivAt (fun s ↦ networkLinearMomentum m (v s)) 0 t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : V, m i • v s i) (∑ i : V, m i • v' t i) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hv i).const_smul (m i)
  simpa only [networkLinearMomentum_def, hnewton, sum_networkSpringForce_eq_zero hκ hℓ (q t)] using
    hsum

/-- Conservation of total linear momentum along Newton trajectories of a symmetric network. -/
theorem networkLinearMomentum_eq_of_newton {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i) {m : V → ℝ}
    {q v v' : ℝ → V → E} (hv : ∀ t i, HasDerivAt (fun s ↦ v s i) (v' t i) t)
    (hnewton : ∀ t i, m i • v' t i = networkSpringForce κ ℓ₀ (q t) i) (t t₀ : ℝ) :
    networkLinearMomentum m (v t) = networkLinearMomentum m (v t₀) := by
  have hd := fun s ↦ hasDerivAt_networkLinearMomentum_eq_zero hκ hℓ (hv s) (hnewton s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t t₀

end LinearMomentumConservation

private lemma inner_skew_self_eq_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ω : F →ₗ[ℝ] F} (hΩ : ∀ x y : F, ⟪Ω x, y⟫_ℝ + ⟪x, Ω y⟫_ℝ = 0) (x : F) : ⟪x, Ω x⟫_ℝ = 0 := by
  have h := hΩ x x
  rw [real_inner_comm x (Ω x), ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

section InnerProductConservation

variable {V F : Type*} [Fintype V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Coordinate-free skew-adjoint torque balance**: for symmetric `κ` and `ℓ₀` and any
skew-symmetric `Ω : F →ₗ[ℝ] F`, `∑ i, ⟪networkSpringForce κ ℓ₀ q i, Ω (q i)⟫_ℝ = 0`. -/
theorem sum_inner_networkSpringForce_skew_eq_zero {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i)
    {Ω : F →ₗ[ℝ] F} (hΩ : ∀ x y : F, ⟪Ω x, y⟫_ℝ + ⟪x, Ω y⟫_ℝ = 0) (q : V → F) :
    ∑ i : V, ⟪networkSpringForce κ ℓ₀ q i, Ω (q i)⟫_ℝ = 0 := by
  simp_rw [networkSpringForce_eq_sum, sum_inner]
  have htwo := sum_sum_add_swap fun i j ↦ ⟪springForce (κ i j) (ℓ₀ i j) (q j - q i), Ω (q i)⟫_ℝ
  have hzero : (∑ i : V, ∑ j : V, (⟪springForce (κ i j) (ℓ₀ i j) (q j - q i), Ω (q i)⟫_ℝ +
      ⟪springForce (κ j i) (ℓ₀ j i) (q i - q j), Ω (q j)⟫_ℝ)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      have hsub : q i - q j = -(q j - q i) := (neg_sub (q j) (q i)).symm
      rw [hκ j i, hℓ j i, hsub, springForce_neg, inner_neg_left, ← sub_eq_add_neg,
        ← inner_sub_right, ← map_sub, hsub, map_neg, inner_neg_right, springForce_def,
        real_inner_smul_left, inner_skew_self_eq_zero hΩ, mul_zero, neg_zero]
  linarith

/-- The `Ω`-angular momentum `∑ i, m i * ⟪v i, Ω (q i)⟫_ℝ` for `Ω : F →L[ℝ] F`. -/
noncomputable def networkAngularMomentum (m : V → ℝ) (Ω : F →L[ℝ] F) (q v : V → F) : ℝ :=
  ∑ i : V, m i * ⟪v i, Ω (q i)⟫_ℝ

/-- Definitional unfolding of `networkAngularMomentum m Ω q v` as
`∑ i, m i * ⟪v i, Ω (q i)⟫_ℝ`. -/
theorem networkAngularMomentum_def (m : V → ℝ) (Ω : F →L[ℝ] F) (q v : V → F) :
    networkAngularMomentum m Ω q v = ∑ i : V, m i * ⟪v i, Ω (q i)⟫_ℝ := (rfl)

/-- For zero particle masses, `networkAngularMomentum` vanishes. -/
@[simp, grind =]
theorem networkAngularMomentum_zero_mass (Ω : F →L[ℝ] F) (q v : V → F) :
    networkAngularMomentum 0 Ω q v = 0 := by simp [networkAngularMomentum_def]

/-- For the zero operator `Ω = 0`, `networkAngularMomentum` vanishes. -/
@[simp, grind =]
theorem networkAngularMomentum_zero_op (m : V → ℝ) (q v : V → F) :
    networkAngularMomentum m 0 q v = 0 := by simp [networkAngularMomentum_def]

/-- At zero position `q = 0`, `networkAngularMomentum` vanishes. -/
@[simp, grind =]
theorem networkAngularMomentum_zero_pos (m : V → ℝ) (Ω : F →L[ℝ] F) (v : V → F) :
    networkAngularMomentum m Ω 0 v = 0 := by simp [networkAngularMomentum_def]

/-- At zero velocity `v = 0`, `networkAngularMomentum` vanishes. -/
@[simp, grind =]
theorem networkAngularMomentum_zero_vel (m : V → ℝ) (Ω : F →L[ℝ] F) (q : V → F) :
    networkAngularMomentum m Ω q 0 = 0 := by simp [networkAngularMomentum_def]

/-- **Fréchet derivative of the nonlinear network potential**: when `κ` and `ℓ₀` are symmetric and
active off-diagonal pairs (`i ≠ j`, `κ i j ≠ 0`) satisfy `q i ≠ q j`, `networkSpringPotential κ ℓ₀`
has Fréchet derivative `h ↦ -∑ i, ⟪networkSpringForce κ ℓ₀ q i, h i⟫_ℝ` at `q`. -/
theorem hasFDerivAt_networkSpringPotential {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i)
    {q : V → F} (hcol : ∀ i j, i ≠ j → κ i j ≠ 0 → q i ≠ q j) :
    HasFDerivAt (networkSpringPotential κ ℓ₀) (-∑ i : V,
      (innerSL ℝ (networkSpringForce κ ℓ₀ q i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) i)) q := by
  have hterm : ∀ i j : V, HasFDerivAt (fun x : V → F ↦ (have := Classical.propDecidable (j = i);
      if j = i then (0 : ℝ) else springPotential (κ i j) (ℓ₀ i j) (x j - x i)))
      ((innerSL ℝ (springForce (κ i j) (ℓ₀ i j) (q j - q i))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) j -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) i)) q := fun i j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using hasFDerivAt_const (0 : ℝ) q
    · rw [show (fun x : V → F ↦ (have := Classical.propDecidable (j = i);
          if j = i then (0 : ℝ) else springPotential (κ i j) (ℓ₀ i j) (x j - x i))) =
          fun x : V → F ↦ springPotential (κ i j) (ℓ₀ i j) (x j - x i) from
        funext fun x ↦ by simp [hji]]
      by_cases hκ0 : κ i j = 0
      · simpa [hκ0, springPotential_zero_stiffness, springForce_zero_stiffness] using
          hasFDerivAt_const (0 : ℝ) q
      · have hw : q j - q i ≠ 0 := sub_ne_zero.mpr (hcol i j (Ne.symm hji) hκ0).symm
        let δ : (V → F) →L[ℝ] F := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) j -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) i
        exact (hasFDerivAt_springPotential (κ i j) (ℓ₀ i j) hw).comp q δ.hasFDerivAt
  have hsum : HasFDerivAt (networkSpringPotential κ ℓ₀) ((1 / 2 : ℝ) • ∑ i : V, ∑ j : V,
      (innerSL ℝ (springForce (κ i j) (ℓ₀ i j) (q j - q i))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) j -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) i)) q := by
    rw [show networkSpringPotential κ ℓ₀ = fun x : V → F ↦ (1 / 2) * ∑ i : V, ∑ j : V,
        (have := Classical.propDecidable (j = i);
          if j = i then 0 else springPotential (κ i j) (ℓ₀ i j) (x j - x i)) from
      funext (networkSpringPotential_def κ ℓ₀)]
    exact (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j).const_mul (1 / 2)
  refine hsum.congr_fderiv ?_; ext h
  simp only [smul_apply, sum_apply, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.proj_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_right,
    Finset.sum_sub_distrib, networkSpringForce_eq_sum, sum_inner]
  have hswap : (∑ i : V, ∑ j : V, ⟪springForce (κ i j) (ℓ₀ i j) (q j - q i), h j⟫_ℝ) =
      -∑ i : V, ∑ j : V, ⟪springForce (κ i j) (ℓ₀ i j) (q j - q i), h i⟫_ℝ := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hκ i j, hℓ i j, ← neg_sub (q i) (q j), springForce_neg, inner_neg_left]
  rw [hswap]; ring

/-- Evaluation of `fderiv ℝ (networkSpringPotential κ ℓ₀) q` on a perturbation `h : V → F`. -/
theorem fderiv_networkSpringPotential_apply {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i)
    {q : V → F} (hcol : ∀ i j, i ≠ j → κ i j ≠ 0 → q i ≠ q j) (h : V → F) :
    (fderiv ℝ (networkSpringPotential κ ℓ₀) q) h =
      -∑ i : V, ⟪networkSpringForce κ ℓ₀ q i, h i⟫_ℝ := by
  rw [(hasFDerivAt_networkSpringPotential hκ hℓ hcol).fderiv]; simp

/-- Along any Newton trajectory of a symmetric spring network, the time derivative of the
`Ω`-angular momentum vanishes for every skew-symmetric `Ω : F →L[ℝ] F`. -/
theorem hasDerivAt_networkAngularMomentum_eq_zero {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i)
    {Ω : F →L[ℝ] F} (hΩ : ∀ x y : F, ⟪Ω x, y⟫_ℝ + ⟪x, Ω y⟫_ℝ = 0) {m : V → ℝ}
    {q v v' : ℝ → V → F} {t : ℝ} (hq : ∀ i, HasDerivAt (fun s ↦ q s i) (v t i) t)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' t i) t)
    (hnewton : ∀ i, m i • v' t i = networkSpringForce κ ℓ₀ (q t) i) :
    HasDerivAt (fun s ↦ networkAngularMomentum m Ω (q s) (v s)) 0 t := by
  have hterm : ∀ i : V, HasDerivAt (fun s ↦ m i * ⟪v s i, Ω (q s i)⟫_ℝ)
      ⟪networkSpringForce κ ℓ₀ (q t) i, Ω (q t i)⟫_ℝ t := fun i ↦ by
    have hΩq : HasDerivAt (fun s ↦ Ω (q s i)) (Ω (v t i)) t :=
      Ω.hasFDerivAt.comp_hasDerivAt t (hq i)
    refine ((HasDerivAt.inner ℝ (hv i) hΩq).const_mul (m i)).congr_deriv ?_
    have hskew : ⟪v t i, Ω (v t i)⟫_ℝ = 0 := inner_skew_self_eq_zero (Ω := Ω.toLinearMap) hΩ (v t i)
    rw [hskew, zero_add, ← real_inner_smul_left, hnewton i]
  have hsum : HasDerivAt (fun s ↦ networkAngularMomentum m Ω (q s) (v s))
      (∑ i : V, ⟪networkSpringForce κ ℓ₀ (q t) i, Ω (q t i)⟫_ℝ) t := by
    rw [show (fun s ↦ networkAngularMomentum m Ω (q s) (v s)) =
        fun s ↦ ∑ i : V, m i * ⟪v s i, Ω (q s i)⟫_ℝ from
      funext fun s ↦ networkAngularMomentum_def m Ω (q s) (v s)]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  exact hsum.congr_deriv
    (sum_inner_networkSpringForce_skew_eq_zero hκ hℓ (Ω := Ω.toLinearMap) hΩ (q t))

/-- Conservation of `Ω`-angular momentum along Newton trajectories for skew-symmetric `Ω`. -/
theorem networkAngularMomentum_eq_of_newton {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i)
    {Ω : F →L[ℝ] F} (hΩ : ∀ x y : F, ⟪Ω x, y⟫_ℝ + ⟪x, Ω y⟫_ℝ = 0) {m : V → ℝ}
    {q v v' : ℝ → V → F} (hq : ∀ t i, HasDerivAt (fun s ↦ q s i) (v t i) t)
    (hv : ∀ t i, HasDerivAt (fun s ↦ v s i) (v' t i) t)
    (hnewton : ∀ t i, m i • v' t i = networkSpringForce κ ℓ₀ (q t) i) (t t₀ : ℝ) :
    networkAngularMomentum m Ω (q t) (v t) = networkAngularMomentum m Ω (q t₀) (v t₀) := by
  have hd := fun s ↦ hasDerivAt_networkAngularMomentum_eq_zero hκ hℓ hΩ (hq s) (hv s) (hnewton s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t t₀

/-- Along any collision-free Newton trajectory of a symmetric spring network, the time derivative
of the total nonlinear mechanical energy vanishes. -/
theorem hasDerivAt_networkMechanicalEnergy_eq_zero {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i) {m : V → ℝ}
    {q v v' : ℝ → V → F} {t : ℝ} (hq : ∀ i, HasDerivAt (fun s ↦ q s i) (v t i) t)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i) (v' t i) t)
    (hnewton : ∀ i, m i • v' t i = networkSpringForce κ ℓ₀ (q t) i)
    (hcol : ∀ i j, i ≠ j → κ i j ≠ 0 → q t i ≠ q t j) :
    HasDerivAt (fun s ↦ networkMechanicalEnergy κ ℓ₀ m (q s) (v s)) 0 t := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2) * ∑ i : V, m i * ‖v s i‖ ^ 2)
      (∑ i : V, ⟪networkSpringForce κ ℓ₀ (q t) i, v t i⟫_ℝ) t := by
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hv i).norm_sq).const_mul (m i)).const_mul (1 / 2)).congr_deriv ?_
    have hterm : ∀ i : V,
        m i * (2 * ⟪v t i, v' t i⟫_ℝ) = 2 * ⟪networkSpringForce κ ℓ₀ (q t) i, v t i⟫_ℝ := fun i ↦ by
      rw [← mul_assoc, mul_comm (m i) 2, mul_assoc, real_inner_comm (v' t i) (v t i),
        ← real_inner_smul_left, hnewton i]
    simp_rw [hterm, ← Finset.mul_sum]; ring
  have hpot : HasDerivAt (fun s ↦ networkSpringPotential κ ℓ₀ (q s))
      (-∑ i : V, ⟪networkSpringForce κ ℓ₀ (q t) i, v t i⟫_ℝ) t :=
    ((hasFDerivAt_networkSpringPotential hκ hℓ hcol).comp_hasDerivAt t
      (hasDerivAt_pi.mpr hq)).congr_deriv (by simp)
  rw [show (fun s ↦ networkMechanicalEnergy κ ℓ₀ m (q s) (v s)) =
      fun s ↦ (1 / 2) * ∑ i : V, m i * ‖v s i‖ ^ 2 + networkSpringPotential κ ℓ₀ (q s) from
    funext fun s ↦ networkMechanicalEnergy_def κ ℓ₀ m (q s) (v s)]
  exact (hkin.add hpot).congr_deriv (add_neg_cancel _)

/-- Conservation of total nonlinear mechanical energy along collision-free Newton trajectories. -/
theorem networkMechanicalEnergy_eq_of_newton {κ ℓ₀ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hℓ : ∀ i j, ℓ₀ i j = ℓ₀ j i) {m : V → ℝ}
    {q v v' : ℝ → V → F} (hq : ∀ t i, HasDerivAt (fun s ↦ q s i) (v t i) t)
    (hv : ∀ t i, HasDerivAt (fun s ↦ v s i) (v' t i) t)
    (hnewton : ∀ t i, m i • v' t i = networkSpringForce κ ℓ₀ (q t) i)
    (hcol : ∀ t i j, i ≠ j → κ i j ≠ 0 → q t i ≠ q t j) (t t₀ : ℝ) :
    networkMechanicalEnergy κ ℓ₀ m (q t) (v t) = networkMechanicalEnergy κ ℓ₀ m (q t₀) (v t₀) := by
  have hd := fun s ↦
    hasDerivAt_networkMechanicalEnergy_eq_zero hκ hℓ (hq s) (hv s) (hnewton s) (hcol s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t t₀

end InnerProductConservation

section InfinitesimalRigidMotion

variable {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A displacement `u : V → F` is an infinitesimal rigid motion at `p` if `u i = c + Ω (p i)` for
some translation `c : F` and skew-symmetric linear map `Ω : F →ₗ[ℝ] F`. -/
def IsInfinitesimalRigidMotion (p u : V → F) : Prop :=
  ∃ (c : F) (Ω : F →ₗ[ℝ] F),
    (∀ x y : F, ⟪Ω x, y⟫_ℝ + ⟪x, Ω y⟫_ℝ = 0) ∧ ∀ i : V, u i = c + Ω (p i)

/-- Definitional equality for `IsInfinitesimalRigidMotion p u`. -/
theorem isInfinitesimalRigidMotion_def (p u : V → F) :
    IsInfinitesimalRigidMotion p u = ∃ (c : F) (Ω : F →ₗ[ℝ] F),
      (∀ x y : F, ⟪Ω x, y⟫_ℝ + ⟪x, Ω y⟫_ℝ = 0) ∧ ∀ i : V, u i = c + Ω (p i) := (rfl)

/-- Characterization of `IsInfinitesimalRigidMotion p u` via a translation `c` and skew-symmetric
linear map `Ω`. -/
@[grind =]
theorem isInfinitesimalRigidMotion_iff {p u : V → F} :
    IsInfinitesimalRigidMotion p u ↔ ∃ (c : F) (Ω : F →ₗ[ℝ] F),
      (∀ x y : F, ⟪Ω x, y⟫_ℝ + ⟪x, Ω y⟫_ℝ = 0) ∧ ∀ i : V, u i = c + Ω (p i) := Iff.rfl

/-- Zero is an infinitesimal rigid motion at any configuration `p`. -/
theorem isInfinitesimalRigidMotion_zero (p : V → F) : IsInfinitesimalRigidMotion p 0 :=
  ⟨0, 0, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Any uniform translation `fun _ ↦ c` is an infinitesimal rigid motion at `p`. -/
theorem isInfinitesimalRigidMotion_const (p : V → F) (c : F) :
    IsInfinitesimalRigidMotion p (fun _ ↦ c) :=
  ⟨c, 0, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- Infinitesimal rigid motions at `p` are closed under addition. -/
theorem IsInfinitesimalRigidMotion.add {p u w : V → F}
    (hu : IsInfinitesimalRigidMotion p u) (hw : IsInfinitesimalRigidMotion p w) :
    IsInfinitesimalRigidMotion p (u + w) := by
  rcases hu with ⟨c₁, Ω₁, hΩ₁, hu⟩
  rcases hw with ⟨c₂, Ω₂, hΩ₂, hw⟩
  refine ⟨c₁ + c₂, Ω₁ + Ω₂, fun x y ↦ ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.add_apply, inner_add_left, inner_add_right]; linarith [hΩ₁ x y, hΩ₂ x y]
  · simp only [Pi.add_apply, hu i, hw i, LinearMap.add_apply]; abel

/-- Infinitesimal rigid motions at `p` are closed under negation. -/
theorem IsInfinitesimalRigidMotion.neg {p u : V → F} (hu : IsInfinitesimalRigidMotion p u) :
    IsInfinitesimalRigidMotion p (-u) := by
  rcases hu with ⟨c, Ω, hΩ, hu⟩
  refine ⟨-c, -Ω, fun x y ↦ ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right]; linarith [hΩ x y]
  · simp only [Pi.neg_apply, hu i, LinearMap.neg_apply]; abel

/-- Infinitesimal rigid motions at `p` are closed under subtraction. -/
theorem IsInfinitesimalRigidMotion.sub {p u w : V → F}
    (hu : IsInfinitesimalRigidMotion p u) (hw : IsInfinitesimalRigidMotion p w) :
    IsInfinitesimalRigidMotion p (u - w) := by rw [sub_eq_add_neg]; exact hu.add hw.neg

/-- Infinitesimal rigid motions at `p` are closed under real scalar multiplication. -/
theorem IsInfinitesimalRigidMotion.smul {p u : V → F}
    (hu : IsInfinitesimalRigidMotion p u) (a : ℝ) : IsInfinitesimalRigidMotion p (a • u) := by
  rcases hu with ⟨c, Ω, hΩ, hu⟩
  refine ⟨a • c, a • Ω, fun x y ↦ ?_, fun i ↦ ?_⟩
  · simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, ← mul_add,
      hΩ x y, mul_zero]
  · simp only [Pi.smul_apply, hu i, LinearMap.smul_apply, smul_add]

/-- Every infinitesimal rigid motion preserves all pairwise bar lengths to first order. -/
theorem IsInfinitesimalRigidMotion.inner_sub_eq_zero {p u : V → F}
    (hu : IsInfinitesimalRigidMotion p u) (i j : V) : ⟪p j - p i, u j - u i⟫_ℝ = 0 := by
  rcases hu with ⟨c, Ω, hΩ, hu⟩
  rw [hu j, hu i, add_sub_add_left_eq_sub, ← map_sub]
  exact inner_skew_self_eq_zero hΩ (p j - p i)

end InfinitesimalRigidMotion

private lemma starProjection_span_sub_comm {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x y z : F) :
    (ℝ ∙ (x - y)).starProjection z = (ℝ ∙ (y - x)).starProjection z := by
  simp only [Submodule.starProjection_singleton]
  rw [← neg_sub y x, inner_neg_left, norm_neg, neg_div, neg_smul, smul_neg, neg_neg]

private lemma inner_starProjection_eq_self {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (K : Submodule ℝ F) [K.HasOrthogonalProjection] (x y : F) :
    ⟪K.starProjection x, y⟫_ℝ = ⟪K.starProjection x, K.starProjection y⟫_ℝ := by
  have hidem : K.starProjection (K.starProjection x) = K.starProjection x :=
    DFunLike.congr_fun K.isIdempotentElem_starProjection.eq x
  rw [← Submodule.inner_starProjection_left_eq_right, hidem]

private lemma starProjection_singleton_eq_zero_iff {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (v w : F) : (ℝ ∙ v).starProjection w = 0 ↔ ⟪v, w⟫_ℝ = 0 := by
  by_cases hv : v = 0
  · subst hv; simp
  · simp [Submodule.starProjection_singleton, hv, pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]

section StiffnessOperator

variable {V F : Type*} [Fintype V] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Continuous linear geometric stiffness operator `(V → F) →L[ℝ] (V → F)` at configuration `p`. -/
noncomputable def stiffnessOperator (κ : V → V → ℝ) (p : V → F) : (V → F) →L[ℝ] (V → F) :=
  ContinuousLinearMap.pi fun i ↦ ∑ j : V, (have := Classical.propDecidable (j = i);
    if j = i then (0 : (V → F) →L[ℝ] F)
    else κ i j • (ℝ ∙ (p j - p i)).starProjection.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) i -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) j))

/-- Definitional unfolding of `stiffnessOperator κ p` as a continuous linear map via
`ContinuousLinearMap.pi`. -/
theorem stiffnessOperator_def (κ : V → V → ℝ) (p : V → F) :
    stiffnessOperator κ p = ContinuousLinearMap.pi fun i ↦ ∑ j : V,
      (have := Classical.propDecidable (j = i);
        if j = i then (0 : (V → F) →L[ℝ] F)
        else κ i j • (ℝ ∙ (p j - p i)).starProjection.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) i -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) j)) := (rfl)

/-- Componentwise evaluation of `stiffnessOperator κ p u` at particle `i`, guarding `j = i` to
`0`. -/
theorem stiffnessOperator_apply (κ : V → V → ℝ) (p u : V → F) (i : V) :
    stiffnessOperator κ p u i = ∑ j : V, (have := Classical.propDecidable (j = i);
      if j = i then 0 else κ i j • (ℝ ∙ (p j - p i)).starProjection (u i - u j)) := by
  rw [stiffnessOperator_def, ContinuousLinearMap.pi_apply, sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji]

/-- Since `u i - u i = 0`, `stiffnessOperator κ p u i` equals the unguarded sum over all `j : V`. -/
@[simp, grind =]
theorem stiffnessOperator_apply_eq_sum (κ : V → V → ℝ) (p u : V → F) (i : V) :
    stiffnessOperator κ p u i = ∑ j : V, κ i j • (ℝ ∙ (p j - p i)).starProjection (u i - u j) := by
  rw [stiffnessOperator_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji]

/-- For zero stiffnesses, `stiffnessOperator` is the zero continuous linear map. -/
@[simp, grind =]
theorem stiffnessOperator_zero_stiffness (p : V → F) :
    stiffnessOperator (0 : V → V → ℝ) p = 0 := by ext u i; simp

/-- **Directional strain bilinear identity** for `stiffnessOperator` with symmetric `κ`. -/
theorem sum_inner_stiffnessOperator_eq {κ : V → V → ℝ} (hκ : ∀ i j, κ i j = κ j i)
    (p u w : V → F) :
    ∑ i : V, ⟪stiffnessOperator κ p u i, w i⟫_ℝ = (1 / 2) * ∑ i : V, ∑ j : V,
      (have := Classical.propDecidable (j = i);
        if j = i then 0 else κ i j * ⟪(ℝ ∙ (p j - p i)).starProjection (u i - u j),
          (ℝ ∙ (p j - p i)).starProjection (w i - w j)⟫_ℝ) := by
  simp_rw [stiffnessOperator_apply_eq_sum, sum_inner]
  have htwo := sum_sum_add_swap fun i j ↦
    ⟪κ i j • (ℝ ∙ (p j - p i)).starProjection (u i - u j), w i⟫_ℝ
  have hsum : (∑ i : V, ∑ j : V, (⟪κ i j • (ℝ ∙ (p j - p i)).starProjection (u i - u j), w i⟫_ℝ +
      ⟪κ j i • (ℝ ∙ (p i - p j)).starProjection (u j - u i), w j⟫_ℝ)) =
      ∑ i : V, ∑ j : V, (have := Classical.propDecidable (j = i);
        if j = i then 0 else κ i j * ⟪(ℝ ∙ (p j - p i)).starProjection (u i - u j),
          (ℝ ∙ (p j - p i)).starProjection (w i - w j)⟫_ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp
      · simp only [hji, ↓reduceIte]
        rw [hκ j i, starProjection_span_sub_comm (p i) (p j) (u j - u i), ← neg_sub (u i) (u j),
          map_neg, smul_neg, inner_neg_left, real_inner_smul_left, real_inner_smul_left,
          ← sub_eq_add_neg, ← mul_sub, ← inner_sub_right, inner_starProjection_eq_self]
  linarith

/-- **Symmetry of `stiffnessOperator`** when `κ` is symmetric. -/
theorem sum_inner_stiffnessOperator_comm {κ : V → V → ℝ} (hκ : ∀ i j, κ i j = κ j i)
    (p u w : V → F) :
    ∑ i : V, ⟪stiffnessOperator κ p u i, w i⟫_ℝ = ∑ i : V, ⟪u i, stiffnessOperator κ p w i⟫_ℝ := by
  have huw := sum_inner_stiffnessOperator_eq hκ p u w
  have hwu := sum_inner_stiffnessOperator_eq hκ p w u
  have hsymm : (∑ i : V, ∑ j : V, (have := Classical.propDecidable (j = i);
      if j = i then (0 : ℝ) else κ i j * ⟪(ℝ ∙ (p j - p i)).starProjection (u i - u j),
        (ℝ ∙ (p j - p i)).starProjection (w i - w j)⟫_ℝ)) =
      ∑ i : V, ∑ j : V, (have := Classical.propDecidable (j = i);
        if j = i then 0 else κ i j * ⟪(ℝ ∙ (p j - p i)).starProjection (w i - w j),
          (ℝ ∙ (p j - p i)).starProjection (u i - u j)⟫_ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hji : j = i <;> simp [hji, real_inner_comm]
  have hcomm : (∑ i : V, ⟪stiffnessOperator κ p w i, u i⟫_ℝ) =
      ∑ i : V, ⟪u i, stiffnessOperator κ p w i⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  linarith

/-- Quadratic form identity for `stiffnessOperator` when `κ` is symmetric. -/
theorem sum_inner_stiffnessOperator_self_eq {κ : V → V → ℝ} (hκ : ∀ i j, κ i j = κ j i)
    (p u : V → F) :
    ∑ i : V, ⟪stiffnessOperator κ p u i, u i⟫_ℝ = (1 / 2) * ∑ i : V, ∑ j : V,
      (have := Classical.propDecidable (j = i);
        if j = i then 0 else κ i j * ‖(ℝ ∙ (p j - p i)).starProjection (u i - u j)‖ ^ 2) := by
  rw [sum_inner_stiffnessOperator_eq hκ p u u]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte, real_inner_self_eq_norm_sq]

/-- **Positive semidefiniteness of `stiffnessOperator`** for symmetric nonnegative `κ`. -/
theorem sum_inner_stiffnessOperator_self_nonneg {κ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hκ_nonneg : ∀ i j, i ≠ j → 0 ≤ κ i j) (p u : V → F) :
    0 ≤ ∑ i : V, ⟪stiffnessOperator κ p u i, u i⟫_ℝ := by
  rw [sum_inner_stiffnessOperator_self_eq hκ p u]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ↓reduceIte]; exact mul_nonneg (hκ_nonneg i j (Ne.symm hji)) (sq_nonneg _)

/-- **Three-way infinitesimal bar-rigidity kernel equivalence** for symmetric nonnegative `κ`. -/
theorem stiffnessOperator_eq_zero_tfae {κ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hκ_nonneg : ∀ i j, i ≠ j → 0 ≤ κ i j) (p u : V → F) :
    List.TFAE [stiffnessOperator κ p u = 0, ∑ i : V, ⟪stiffnessOperator κ p u i, u i⟫_ℝ = 0,
      ∀ i j : V, i ≠ j → 0 < κ i j → ⟪p j - p i, u j - u i⟫_ℝ = 0] := by
  tfae_have 1 → 2 := fun h ↦ by rw [h]; simp
  tfae_have 2 → 3 := by
    intro hq i j hij hpos
    have hnn : ∀ r s : V, 0 ≤ (have := Classical.propDecidable (s = r);
        if s = r then (0 : ℝ) else κ r s * ‖(ℝ ∙ (p s - p r)).starProjection (u r - u s)‖ ^ 2) :=
      fun r s ↦ by
        by_cases hsr : s = r
        · simp [hsr]
        · simp only [hsr, ↓reduceIte]; exact mul_nonneg (hκ_nonneg r s (Ne.symm hsr)) (sq_nonneg _)
    rw [sum_inner_stiffnessOperator_self_eq hκ p u, mul_eq_zero, or_iff_right (by norm_num)] at hq
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      Finset.sum_nonneg fun s _ ↦ hnn r s).mp hq i (Finset.mem_univ i)
    have hij_eq := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ hnn i s).mp hall j
      (Finset.mem_univ j)
    simp only [hij.symm, ↓reduceIte, mul_eq_zero, hpos.ne', false_or, sq_eq_zero_iff,
      norm_eq_zero] at hij_eq
    rw [← neg_sub (u i) (u j), inner_neg_right,
      (starProjection_singleton_eq_zero_iff (p j - p i) (u i - u j)).mp hij_eq, neg_zero]
  tfae_have 3 → 1 := by
    intro hbar; ext i; rw [Pi.zero_apply, stiffnessOperator_apply_eq_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · rcases (hκ_nonneg i j (Ne.symm hji)).eq_or_lt with hzero | hpos
      · rw [← hzero, zero_smul]
      · have horth : ⟪p j - p i, u i - u j⟫_ℝ = 0 := by
          rw [← neg_sub (u j) (u i), inner_neg_right, hbar i j (Ne.symm hji) hpos, neg_zero]
        rw [(starProjection_singleton_eq_zero_iff (p j - p i) (u i - u j)).mpr horth, smul_zero]
  tfae_finish

/-- Equivalence between `stiffnessOperator κ p u = 0` and bar orthogonality on active edges. -/
theorem stiffnessOperator_eq_zero_iff {κ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hκ_nonneg : ∀ i j, i ≠ j → 0 ≤ κ i j) (p u : V → F) :
    stiffnessOperator κ p u = 0 ↔
      ∀ i j : V, i ≠ j → 0 < κ i j → ⟪p j - p i, u j - u i⟫_ℝ = 0 :=
  (stiffnessOperator_eq_zero_tfae hκ hκ_nonneg p u).out 1 3

/-- Equivalence between `stiffnessOperator κ p u = 0` and vanishing of its quadratic form. -/
theorem stiffnessOperator_eq_zero_iff_sum_inner_eq_zero {κ : V → V → ℝ}
    (hκ : ∀ i j, κ i j = κ j i) (hκ_nonneg : ∀ i j, i ≠ j → 0 ≤ κ i j) (p u : V → F) :
    stiffnessOperator κ p u = 0 ↔ ∑ i : V, ⟪stiffnessOperator κ p u i, u i⟫_ℝ = 0 :=
  (stiffnessOperator_eq_zero_tfae hκ hκ_nonneg p u).out 1 2

/-- Every infinitesimal rigid motion at `p` lies in `ker (stiffnessOperator κ p)`. -/
theorem IsInfinitesimalRigidMotion.stiffnessOperator_eq_zero {p u : V → F}
    (hu : IsInfinitesimalRigidMotion p u) (κ : V → V → ℝ) : stiffnessOperator κ p u = 0 := by
  ext i; rw [Pi.zero_apply, stiffnessOperator_apply_eq_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have horth : ⟪p j - p i, u i - u j⟫_ℝ = 0 := by
    rw [← neg_sub (u j) (u i), inner_neg_right, hu.inner_sub_eq_zero i j, neg_zero]
  rw [(starProjection_singleton_eq_zero_iff (p j - p i) (u i - u j)).mpr horth, smul_zero]

/-- **Exact Fréchet linearization of the network spring force at rest**: when every active
off-diagonal pair (`i ≠ j`, `κ i j ≠ 0`) satisfies `p i ≠ p j`, the shifted force map
`u ↦ networkSpringForce κ (fun i j ↦ ‖p j - p i‖) (p + u)` has Fréchet derivative
`-stiffnessOperator κ p` at `u = 0`. -/
theorem hasFDerivAt_networkSpringForce_rest {κ : V → V → ℝ} {p : V → F}
    (hcol : ∀ i j, i ≠ j → κ i j ≠ 0 → p i ≠ p j) :
    HasFDerivAt (fun u : V → F ↦ networkSpringForce κ (fun i j ↦ ‖p j - p i‖) (p + u))
      (-stiffnessOperator κ p) 0 := by
  have hterm : ∀ i j : V, HasFDerivAt
      (fun u : V → F ↦ springForce (κ i j) ‖p j - p i‖ ((p + u) j - (p + u) i))
      (-(κ i j • (ℝ ∙ (p j - p i)).starProjection.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) j))) 0 := fun i j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [springForce_zero] using hasFDerivAt_const (0 : F) (0 : V → F)
    · by_cases hκ0 : κ i j = 0
      · simpa [hκ0, springForce_zero_stiffness] using hasFDerivAt_const (0 : F) (0 : V → F)
      · have hv : p j - p i ≠ 0 := sub_ne_zero.mpr (hcol i j (Ne.symm hji) hκ0).symm
        let δ : (V → F) →L[ℝ] F := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) j -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) i
        have hbase : HasFDerivAt (springForce (κ i j) ‖p j - p i‖)
            (κ i j • (ℝ ∙ (p j - p i)).starProjection) ((p j - p i) + δ 0) := by
          simpa [δ] using hasFDerivAt_springForce_norm (κ i j) hv
        have hcomp := hbase.comp (0 : V → F) (δ.hasFDerivAt.const_add (p j - p i))
        rw [show (fun u : V → F ↦ springForce (κ i j) ‖p j - p i‖ ((p + u) j - (p + u) i)) =
            (springForce (κ i j) ‖p j - p i‖) ∘ fun u : V → F ↦ (p j - p i) + δ u from by
          ext u
          simp only [Function.comp_apply, Pi.add_apply, δ, sub_apply,
            ContinuousLinearMap.proj_apply]
          abel_nf]
        refine hcomp.congr_fderiv ?_; ext h
        simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_apply, δ, sub_apply,
          ContinuousLinearMap.proj_apply, map_sub, smul_sub]
        abel
  have hpi : HasFDerivAt (fun u : V → F ↦ fun i ↦
        ∑ j : V, springForce (κ i j) ‖p j - p i‖ ((p + u) j - (p + u) i))
      (ContinuousLinearMap.pi fun i ↦ ∑ j : V, -(κ i j • (ℝ ∙ (p j - p i)).starProjection.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ F) j))) 0 :=
    hasFDerivAt_pi'.mpr fun i ↦ HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm i j
  rw [show (fun u : V → F ↦ networkSpringForce κ (fun i j ↦ ‖p j - p i‖) (p + u)) =
      fun u : V → F ↦ fun i ↦ ∑ j : V, springForce (κ i j) ‖p j - p i‖ ((p + u) j - (p + u) i) from
    funext fun u ↦ funext fun i ↦ networkSpringForce_eq_sum κ _ (p + u) i]
  refine hpi.congr_fderiv ?_; ext h i
  rw [neg_apply, Pi.neg_apply, stiffnessOperator_apply_eq_sum]
  simp only [ContinuousLinearMap.pi_apply, sum_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.proj_apply,
    Finset.sum_neg_distrib]

/-- Evaluation formula for `fderiv` of the shifted force map at rest. -/
theorem fderiv_networkSpringForce_rest_apply {κ : V → V → ℝ} {p : V → F}
    (hcol : ∀ i j, i ≠ j → κ i j ≠ 0 → p i ≠ p j) (h : V → F) (i : V) :
    (fderiv ℝ (fun u : V → F ↦ networkSpringForce κ (fun r s ↦ ‖p s - p r‖) (p + u)) 0) h i =
      -stiffnessOperator κ p h i := by
  rw [(hasFDerivAt_networkSpringForce_rest hcol).fderiv]; rfl

end StiffnessOperator

section Witnesses

private noncomputable def planarSkewRot :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[-x 1, x 0]
  map_add' x y := by ext k; fin_cases k <;> [simp [add_comm]; simp]
  map_smul' c x := by ext k; fin_cases k <;> simp

private lemma planarSkewRot_skew (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪planarSkewRot x, y⟫_ℝ + ⟪x, planarSkewRot y⟫_ℝ = 0 := by
  simp [planarSkewRot, PiLp.inner_apply, Fin.sum_univ_two]

private lemma unitRestBar_ne_zero :
    (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0] ≠ 0 := fun h ↦ by
  have h0 : ((!₂[1, 0] - !₂[0, 0] : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ) 0 = 0 := congr($h 0)
  simp at h0

/-- Non-zero, non-constant rotational positive witness for `IsInfinitesimalRigidMotion` on
`Fin 2 → EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_isInfinitesimalRigidMotion_fin_two :
    ∃ p u : Fin 2 → EuclideanSpace ℝ (Fin 2),
      u ≠ 0 ∧ u 0 ≠ u 1 ∧ IsInfinitesimalRigidMotion p u := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0]]
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ planarSkewRot (p i)
  refine ⟨p, u, ?_, ?_, ⟨0, planarSkewRot, planarSkewRot_skew, fun i ↦ by simp [u]⟩⟩
  · intro h0; have h1 : u 1 1 = 0 := by simpa using congr($(congr_fun h0 1) 1)
    simp [u, p, planarSkewRot] at h1
  · intro h01; have h1 : u 0 1 = u 1 1 := congr($h01 1); simp [u, p, planarSkewRot] at h1

/-- Longitudinal bar-stretching negative witness for `IsInfinitesimalRigidMotion` on
`Fin 2 → EuclideanSpace ℝ (Fin 2)`. -/
private theorem exists_not_isInfinitesimalRigidMotion_fin_two :
    ∃ p u : Fin 2 → EuclideanSpace ℝ (Fin 2),
      p 0 ≠ p 1 ∧ ¬ IsInfinitesimalRigidMotion p u := by
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0]]
  refine ⟨p, p, ?_, ?_⟩
  · intro hp; have h0 : p 0 0 = p 1 0 := congr($hp 0); simp [p] at h0
  · intro hm; have horth := hm.inner_sub_eq_zero 0 1
    rw [inner_self_eq_zero] at horth; exact unitRestBar_ne_zero horth

/-- Active two-particle witness in `Fin 2 → EuclideanSpace ℝ (Fin 2)` satisfying symmetry, strict
off-diagonal positivity, and collision-freeness while exhibiting both a nonzero stretching mode and
a nonzero rotational zero mode of `stiffnessOperator`. -/
private theorem exists_stiffnessOperator_fin_two_witness :
    ∃ (κ : Fin 2 → Fin 2 → ℝ) (p u w : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i j, κ i j = κ j i) ∧ (∀ i j, i ≠ j → 0 < κ i j) ∧ (∀ i j, i ≠ j → p i ≠ p j) ∧
      stiffnessOperator κ p u ≠ 0 ∧ w ≠ 0 ∧ stiffnessOperator κ p w = 0 := by
  let κ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
  let p : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0]]
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ planarSkewRot (p i)
  have hκ : ∀ i j, κ i j = κ j i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · simp [κ, hij, Ne.symm hij]
  have hκ_pos : ∀ i j, i ≠ j → 0 < κ i j := fun i j hij ↦ by simp [κ, hij]
  have hp_ne : ∀ i j, i ≠ j → p i ≠ p j := by
    intro i j hij hp
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h0 := congr(($hp : Fin 2 → ℝ) 0); simp [p] at h0
    · have h0 := congr(($hp : Fin 2 → ℝ) 0); simp [p] at h0
    · exact hij rfl
  refine ⟨κ, p, p, w, hκ, hκ_pos, hp_ne, ?_, ?_, ?_⟩
  · intro hzero
    have horth := (stiffnessOperator_eq_zero_iff hκ (fun i j h ↦ (hκ_pos i j h).le) p p).mp
      hzero 0 1 (by decide) (hκ_pos 0 1 (by decide))
    rw [inner_self_eq_zero] at horth; exact unitRestBar_ne_zero horth
  · intro hw0; have h1 : w 1 1 = 0 := by simpa using congr($(congr_fun hw0 1) 1)
    simp [w, p, planarSkewRot] at h1
  · have hw_rig : IsInfinitesimalRigidMotion p w :=
      ⟨0, planarSkewRot, planarSkewRot_skew, fun i ↦ by simp [w]⟩
    exact hw_rig.stiffnessOperator_eq_zero κ

end Witnesses

end PaperLib.PotentialTheory
