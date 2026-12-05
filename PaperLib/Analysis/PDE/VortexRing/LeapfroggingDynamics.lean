/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic
public import PaperLib.Analysis.PDE.VortexRing.AxisymmetricFiveDim
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Reduced $k$-Vortex-Ring Leapfrogging Hamiltonian ODE System

The reduced $k$-vortex-ring leapfrogging dynamical system on the meridional plane $\mathbb{R}^2$,
its logarithmic-quadratic Hamiltonian $H_k$, collisionless and uniformly separated trajectory
predicates, exact symplectic-gradient energy identity, conservation of Hamiltonian energy and
radial center of mass, linear axial center-of-mass drift, two-ring antipodal symmetric reduction,
and explicit relative-equilibrium non-vacuity witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* `VortexRing.meridionalRadiusSq`, `VortexRing.meridionalRadius_sq_eq`,
  `VortexRing.log_meridionalRadius_eq_half_log_sq`.
* `VortexRing.leapfroggingRHS`, `VortexRing.leapfroggingHamiltonian`,
  `VortexRing.leapfroggingHamiltonian_translateZ`.
* `VortexRing.IsCollisionlessConfig`, `VortexRing.IsUniformlySeparatedOn`,
  `VortexRing.isCollisionlessConfig_of_isUniformlySeparatedOn`,
  `VortexRing.isUniformlySeparatedOn_iff_pos_sInf`, `VortexRing.IsLeapfroggingSolutionOn`.
* `VortexRing.hasDerivAt_leapfroggingHamiltonian`,
  `VortexRing.hasDerivAt_leapfroggingHamiltonian_eq_zero`,
  `VortexRing.leapfroggingHamiltonian_const_on_Icc`.
* `VortexRing.sum_leapfroggingRHS_fst`, `VortexRing.sum_leapfroggingRHS_snd`,
  `VortexRing.hasDerivAt_sum_radial_eq_zero`, `VortexRing.sum_radial_const_on_Icc`,
  `VortexRing.hasDerivAt_sum_axial`, `VortexRing.sum_axial_on_Icc`.
* `VortexRing.twoRingSymmetricRHS`, `VortexRing.twoRingSymmetricHamiltonian`,
  `VortexRing.leapfroggingRHS_twoRing_zero`, `VortexRing.leapfroggingRHS_twoRing_one`,
  `VortexRing.leapfroggingHamiltonian_twoRing`, `VortexRing.isLeapfroggingSolutionOn_twoRing`,
  `VortexRing.twoRingSymmetricRHS_equilibrium`,
  `VortexRing.isLeapfroggingSolutionOn_twoRing_equilibrium`.
-/

public section

noncomputable section

namespace VortexRing

open Finset Set TauCeti.PDE

/-! ### 1. Euclidean squared radius and logarithmic identities on `ℝ × ℝ` -/

/-- Squared Euclidean norm $|v|^2 = v_1^2 + v_2^2$ on the meridional plane $\mathbb{R}^2$. -/
def meridionalRadiusSq (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

theorem meridionalRadiusSq_def :
    meridionalRadiusSq = fun v : ℝ × ℝ ↦ v.1 ^ 2 + v.2 ^ 2 := by rfl

theorem meridionalRadiusSq_apply (v : ℝ × ℝ) :
    meridionalRadiusSq v = v.1 ^ 2 + v.2 ^ 2 := by rfl

theorem meridionalRadiusSq_nonneg (v : ℝ × ℝ) : 0 ≤ meridionalRadiusSq v := by
  rw [meridionalRadiusSq_apply]; positivity

theorem meridionalRadiusSq_eq_zero_iff (v : ℝ × ℝ) :
    meridionalRadiusSq v = 0 ↔ v = 0 := by
  rw [meridionalRadiusSq_apply, Prod.ext_iff]
  constructor
  · intro h
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]

theorem meridionalRadiusSq_pos_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < meridionalRadiusSq v :=
  lt_of_le_of_ne (meridionalRadiusSq_nonneg v)
    (Ne.symm (mt (meridionalRadiusSq_eq_zero_iff v).mp hv))

theorem meridionalRadiusSq_ne_zero_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) :
    meridionalRadiusSq v ≠ 0 := (meridionalRadiusSq_pos_of_ne_zero hv).ne'

@[simp] theorem meridionalRadiusSq_zero : meridionalRadiusSq (0 : ℝ × ℝ) = 0 := by
  rw [meridionalRadiusSq_apply]; simp

@[simp] theorem meridionalRadiusSq_neg (v : ℝ × ℝ) :
    meridionalRadiusSq (-v) = meridionalRadiusSq v := by
  rw [meridionalRadiusSq_apply, meridionalRadiusSq_apply]; simp

theorem meridionalRadiusSq_sub_comm (u v : ℝ × ℝ) :
    meridionalRadiusSq (u - v) = meridionalRadiusSq (v - u) := by
  rw [← neg_sub v u, meridionalRadiusSq_neg]

@[simp] theorem meridionalRadiusSq_smul (c : ℝ) (v : ℝ × ℝ) :
    meridionalRadiusSq (c • v) = c ^ 2 * meridionalRadiusSq v := by
  rw [meridionalRadiusSq_apply, meridionalRadiusSq_apply]
  simp [Prod.smul_fst, Prod.smul_snd]; ring

@[simp] theorem meridionalRadiusSq_perpVec (v : ℝ × ℝ) :
    meridionalRadiusSq (perpVec v) = meridionalRadiusSq v := by
  rw [meridionalRadiusSq_apply, meridionalRadiusSq_apply, perpVec_fst, perpVec_snd]; ring

theorem meridionalRadius_sq_eq (v : ℝ × ℝ) : meridionalRadius v ^ 2 = meridionalRadiusSq v := by
  rw [meridionalRadius_sq, meridionalRadiusSq_apply]

theorem meridionalRadius_eq_zero_iff (v : ℝ × ℝ) : meridionalRadius v = 0 ↔ v = 0 := by
  rw [← sq_eq_zero_iff, meridionalRadius_sq_eq, meridionalRadiusSq_eq_zero_iff]

theorem meridionalRadius_pos_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < meridionalRadius v :=
  lt_of_le_of_ne (meridionalRadius_nonneg v)
    (Ne.symm (mt (meridionalRadius_eq_zero_iff v).mp hv))

theorem meridionalRadius_neg (v : ℝ × ℝ) :
    meridionalRadius (-v) = meridionalRadius v := by
  rw [meridionalRadius_def, meridionalRadius_def]; simp

theorem meridionalRadius_sub_comm (u v : ℝ × ℝ) :
    meridionalRadius (u - v) = meridionalRadius (v - u) := by
  rw [← neg_sub v u, meridionalRadius_neg]

theorem meridionalRadius_smul (c : ℝ) (v : ℝ × ℝ) :
    meridionalRadius (c • v) = |c| * meridionalRadius v := by
  rw [meridionalRadius_def, meridionalRadius_def]
  have h : (c • v).1 ^ 2 + (c • v).2 ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by
    simp [Prod.smul_fst, Prod.smul_snd]; ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Exact logarithmic identity $\log |v| = \frac{1}{2} \log(|v|^2)$ on $\mathbb{R}^2$. -/
theorem log_meridionalRadius_eq_half_log_sq (v : ℝ × ℝ) :
    Real.log (meridionalRadius v) = (1 / 2) * Real.log (meridionalRadiusSq v) := by
  rw [meridionalRadius_def, meridionalRadiusSq_apply, Real.log_sqrt (by positivity)]; ring

/-! ### 2. Reduced $k$-vortex-ring ODE system, Hamiltonian, and solution predicates -/

/-- Right-hand side of the reduced $k$-vortex-ring leapfrogging ODE system at index $j$:
$$
  \mathrm{RHS}_j(q) = \Bigl(-4 \sum_{\ell \ne j} \frac{(q_j - q_\ell)^\perp}{|q_j - q_\ell|^2}\Bigr)
    + \Bigl(0,\; \frac{2 q_j^1}{r_0^2}\Bigr).
$$ -/
def leapfroggingRHS {k : ℕ} (r₀ : ℝ) (q : Fin k → ℝ × ℝ) (j : Fin k) : ℝ × ℝ :=
  ((-4 : ℝ) • ∑ l ∈ Finset.univ.erase j,
    (meridionalRadiusSq (q j - q l))⁻¹ • perpVec (q j - q l)) +
    (0, 2 * (q j).1 / r₀ ^ 2)

theorem leapfroggingRHS_def {k : ℕ} :
    @leapfroggingRHS k = fun r₀ q j ↦
      ((-4 : ℝ) • ∑ l ∈ Finset.univ.erase j,
        (meridionalRadiusSq (q j - q l))⁻¹ • perpVec (q j - q l)) +
        (0, 2 * (q j).1 / r₀ ^ 2) := by rfl

theorem leapfroggingRHS_apply {k : ℕ} (r₀ : ℝ) (q : Fin k → ℝ × ℝ) (j : Fin k) :
    leapfroggingRHS r₀ q j =
      ((-4 : ℝ) • ∑ l ∈ Finset.univ.erase j,
        (meridionalRadiusSq (q j - q l))⁻¹ • perpVec (q j - q l)) +
        (0, 2 * (q j).1 / r₀ ^ 2) := by rfl

@[simp]
theorem leapfroggingRHS_fst {k : ℕ} (r₀ : ℝ) (q : Fin k → ℝ × ℝ) (j : Fin k) :
    (leapfroggingRHS r₀ q j).1 =
      4 * ∑ l ∈ Finset.univ.erase j, (q j - q l).2 / meridionalRadiusSq (q j - q l) := by
  rw [leapfroggingRHS_apply]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sum, perpVec_fst, add_zero]
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

@[simp]
theorem leapfroggingRHS_snd {k : ℕ} (r₀ : ℝ) (q : Fin k → ℝ × ℝ) (j : Fin k) :
    (leapfroggingRHS r₀ q j).2 =
      -4 * ∑ l ∈ Finset.univ.erase j,
        (q j - q l).1 / meridionalRadiusSq (q j - q l) + 2 * (q j).1 / r₀ ^ 2 := by
  rw [leapfroggingRHS_apply]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sum, perpVec_snd]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Axial translation invariance of the leapfrogging vector field. -/
theorem leapfroggingRHS_translateZ {k : ℕ} (r₀ z₀ : ℝ) (q : Fin k → ℝ × ℝ) (j : Fin k) :
    leapfroggingRHS r₀ (fun i ↦ ((q i).1, (q i).2 + z₀)) j = leapfroggingRHS r₀ q j := by
  have hsub : ∀ l : Fin k,
      ((q j).1, (q j).2 + z₀) - ((q l).1, (q l).2 + z₀) = q j - q l := fun l ↦ by ext <;> simp
  rw [leapfroggingRHS_apply, leapfroggingRHS_apply]; simp only [hsub]

/-- Hamiltonian energy of the reduced $k$-vortex-ring leapfrogging system:
$$
  H_k(q) = 2 \sum_{i} \sum_{\ell \ne i} \log |q_i - q_\ell|
    - \frac{1}{r_0^2} \sum_{j} (q_j^1)^2.
$$ -/
def leapfroggingHamiltonian {k : ℕ} (r₀ : ℝ) (q : Fin k → ℝ × ℝ) : ℝ :=
  2 * ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i, Real.log (meridionalRadius (q i - q l)) -
    (1 / r₀ ^ 2) * ∑ j : Fin k, (q j).1 ^ 2

theorem leapfroggingHamiltonian_def {k : ℕ} :
    @leapfroggingHamiltonian k = fun r₀ q ↦
      2 * ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i, Real.log (meridionalRadius (q i - q l)) -
        (1 / r₀ ^ 2) * ∑ j : Fin k, (q j).1 ^ 2 := by rfl

theorem leapfroggingHamiltonian_apply {k : ℕ} (r₀ : ℝ) (q : Fin k → ℝ × ℝ) :
    leapfroggingHamiltonian r₀ q =
      2 * ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i, Real.log (meridionalRadius (q i - q l)) -
        (1 / r₀ ^ 2) * ∑ j : Fin k, (q j).1 ^ 2 := by rfl

/-- Axial translation invariance of the leapfrogging Hamiltonian. -/
theorem leapfroggingHamiltonian_translateZ {k : ℕ} (r₀ z₀ : ℝ) (q : Fin k → ℝ × ℝ) :
    leapfroggingHamiltonian r₀ (fun i ↦ ((q i).1, (q i).2 + z₀)) =
      leapfroggingHamiltonian r₀ q := by
  have hsub : ∀ i l : Fin k,
      ((q i).1, (q i).2 + z₀) - ((q l).1, (q l).2 + z₀) = q i - q l := fun i l ↦ by ext <;> simp
  rw [leapfroggingHamiltonian_apply, leapfroggingHamiltonian_apply]; simp only [hsub]

/-- A configuration $q : \mathrm{Fin}\,k \to \mathbb{R}^2$ is collisionless if all vortex-ring
centers are pairwise distinct. -/
def IsCollisionlessConfig {k : ℕ} (q : Fin k → ℝ × ℝ) : Prop :=
  ∀ i j : Fin k, i ≠ j → q i ≠ q j

theorem IsCollisionlessConfig_def {k : ℕ} :
    @IsCollisionlessConfig k = fun q ↦ ∀ i j : Fin k, i ≠ j → q i ≠ q j := by rfl

@[simp] theorem isCollisionlessConfig_iff {k : ℕ} (q : Fin k → ℝ × ℝ) :
    IsCollisionlessConfig q ↔ ∀ i j : Fin k, i ≠ j → q i ≠ q j := Iff.rfl

/-- A trajectory $q : \mathrm{Fin}\,k \to \mathbb{R} \to \mathbb{R}^2$ is uniformly separated on
$I \subseteq \mathbb{R}$ if there is $\delta > 0$ such that $|q_i(\tau) - q_j(\tau)| \ge \delta$
for all $\tau \in I$ and $i \ne j$. -/
def IsUniformlySeparatedOn {k : ℕ} (I : Set ℝ) (q : Fin k → ℝ → ℝ × ℝ) : Prop :=
  ∃ δ > 0, ∀ τ ∈ I, ∀ i j : Fin k, i ≠ j → δ ≤ meridionalRadius (q i τ - q j τ)

theorem IsUniformlySeparatedOn_def {k : ℕ} :
    @IsUniformlySeparatedOn k = fun I q ↦
      ∃ δ > 0, ∀ τ ∈ I, ∀ i j : Fin k, i ≠ j → δ ≤ meridionalRadius (q i τ - q j τ) := by rfl

theorem isUniformlySeparatedOn_iff {k : ℕ} (I : Set ℝ) (q : Fin k → ℝ → ℝ × ℝ) :
    IsUniformlySeparatedOn I q ↔
      ∃ δ > 0, ∀ τ ∈ I, ∀ i j : Fin k, i ≠ j → δ ≤ meridionalRadius (q i τ - q j τ) := Iff.rfl

/-- Every time slice of a uniformly separated trajectory is a collisionless configuration. -/
theorem isCollisionlessConfig_of_isUniformlySeparatedOn {k : ℕ} {I : Set ℝ}
    {q : Fin k → ℝ → ℝ × ℝ} (hsep : IsUniformlySeparatedOn I q) {τ : ℝ} (hτ : τ ∈ I) :
    IsCollisionlessConfig (fun i ↦ q i τ) := by
  rcases (isUniformlySeparatedOn_iff I q).mp hsep with ⟨δ, hδ, h⟩
  intro i j hij heq
  dsimp only at heq
  have hle := h τ hτ i j hij
  rw [heq, sub_self, meridionalRadius_def] at hle
  norm_num at hle; linarith

/-- For $k \ge 2$ and nonempty $I$, uniform separation is equivalent to positivity of the infimum
of pairwise Euclidean distances over $I$. -/
theorem isUniformlySeparatedOn_iff_pos_sInf {k : ℕ} {I : Set ℝ}
    {q : Fin k → ℝ → ℝ × ℝ} (hk : 2 ≤ k) (hI : I.Nonempty) :
    IsUniformlySeparatedOn I q ↔
      0 < sInf {d : ℝ | ∃ τ ∈ I, ∃ i j : Fin k,
        i ≠ j ∧ d = meridionalRadius (q i τ - q j τ)} := by
  set S : Set ℝ := {d : ℝ | ∃ τ ∈ I, ∃ i j : Fin k,
    i ≠ j ∧ d = meridionalRadius (q i τ - q j τ)}
  have hS_ne : S.Nonempty := by
    rcases hI with ⟨τ, hτ⟩
    refine ⟨meridionalRadius (q ⟨0, by omega⟩ τ - q ⟨1, by omega⟩ τ),
      τ, hτ, ⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl⟩
    intro h; exact absurd (congrArg Fin.val h) (by norm_num)
  have hS_bdd : BddBelow S := ⟨0, by rintro d ⟨_, _, _, _, _, rfl⟩; exact meridionalRadius_nonneg _⟩
  constructor
  · intro hsep
    rcases (isUniformlySeparatedOn_iff I q).mp hsep with ⟨δ, hδ, h⟩
    have hle : δ ≤ sInf S :=
      le_csInf hS_ne (by rintro d ⟨τ, hτ, i, j, hij, rfl⟩; exact h τ hτ i j hij)
    linarith
  · intro hpos
    exact (isUniformlySeparatedOn_iff I q).mpr
      ⟨sInf S, hpos, fun τ hτ i j hij ↦ csInf_le hS_bdd ⟨τ, hτ, i, j, hij, rfl⟩⟩

/-- A uniformly separated classical solution of the reduced $k$-vortex-ring leapfrogging ODE system
on $I \subseteq \mathbb{R}$. -/
def IsLeapfroggingSolutionOn {k : ℕ} (r₀ : ℝ) (I : Set ℝ) (q : Fin k → ℝ → ℝ × ℝ) : Prop :=
  (∀ j, ∀ τ ∈ I, HasDerivAt (q j) (leapfroggingRHS r₀ (fun i ↦ q i τ) j) τ) ∧
    IsUniformlySeparatedOn I q

theorem IsLeapfroggingSolutionOn_def {k : ℕ} :
    @IsLeapfroggingSolutionOn k = fun r₀ I q ↦
      (∀ j, ∀ τ ∈ I, HasDerivAt (q j) (leapfroggingRHS r₀ (fun i ↦ q i τ) j) τ) ∧
        IsUniformlySeparatedOn I q := by rfl

theorem isLeapfroggingSolutionOn_iff {k : ℕ} (r₀ : ℝ) (I : Set ℝ) (q : Fin k → ℝ → ℝ × ℝ) :
    IsLeapfroggingSolutionOn r₀ I q ↔
      (∀ j, ∀ τ ∈ I, HasDerivAt (q j) (leapfroggingRHS r₀ (fun i ↦ q i τ) j) τ) ∧
        IsUniformlySeparatedOn I q := Iff.rfl

/-! ### 3. Hamiltonian structure and conserved quantities -/

private lemma sum_erase_eq_sum_univ_of_diag_zero {k : ℕ} (F : Fin k → Fin k → ℝ)
    (hdiag : ∀ i, F i i = 0) (i : Fin k) :
    ∑ l ∈ Finset.univ.erase i, F i l = ∑ l : Fin k, F i l := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hdiag i, sub_zero]

private lemma sum_erase_antisymm {k : ℕ} (F : Fin k → Fin k → ℝ) (hF : ∀ i j, F j i = -F i j) :
    ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i, F i l = 0 := by
  have hdiag : ∀ i, F i i = 0 := fun i ↦ by linarith [hF i i]
  rw [Finset.sum_congr rfl fun i _ ↦ sum_erase_eq_sum_univ_of_diag_zero F hdiag i]
  have hswap : ∑ i : Fin k, ∑ l : Fin k, F i l = -(∑ i : Fin k, ∑ l : Fin k, F i l) := by
    calc ∑ i : Fin k, ∑ l : Fin k, F i l
        = ∑ l : Fin k, ∑ i : Fin k, F i l := Finset.sum_comm
      _ = ∑ l : Fin k, ∑ i : Fin k, (-F l i) :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by linarith [hF i l]
      _ = -(∑ l : Fin k, ∑ i : Fin k, F l i) := by simp only [Finset.sum_neg_distrib]
  linarith

private lemma sum_erase_antisymm_mul_sub {k : ℕ} (A : Fin k → Fin k → ℝ) (u : Fin k → ℝ)
    (hA : ∀ i j, A j i = -A i j) :
    ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i, A i l * (u i - u l) =
      2 * ∑ j : Fin k, (∑ l ∈ Finset.univ.erase j, A j l) * u j := by
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by linarith [hA i i]
  have h1 : ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i, A i l * (u i - u l) =
      ∑ i : Fin k, ∑ l : Fin k, (A i l * u i - A i l * u l) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_erase_eq_sum_univ_of_diag_zero (fun a b ↦ A a b * (u a - u b))
      (fun a ↦ by simp [hdiag a])]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1]; simp only [Finset.sum_sub_distrib]
  have hsecond : ∑ i : Fin k, ∑ l : Fin k, A i l * u l =
      -(∑ i : Fin k, ∑ l : Fin k, A i l * u i) := by
    calc ∑ i : Fin k, ∑ l : Fin k, A i l * u l
        = ∑ l : Fin k, ∑ i : Fin k, A i l * u l := Finset.sum_comm
      _ = ∑ l : Fin k, ∑ i : Fin k, -(A l i * u l) :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hA l i]; ring
      _ = -(∑ l : Fin k, ∑ i : Fin k, A l i * u l) := by simp only [Finset.sum_neg_distrib]
  rw [hsecond, sub_neg_eq_add, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_erase_eq_sum_univ_of_diag_zero A hdiag j, Finset.sum_mul]

private lemma hasDerivAt_log_meridionalRadius_sub {p q : ℝ → ℝ × ℝ} {p' q' : ℝ × ℝ} {τ : ℝ}
    (hp : HasDerivAt p p' τ) (hq : HasDerivAt q q' τ) (hne : p τ ≠ q τ) :
    HasDerivAt (fun s ↦ Real.log (meridionalRadius (p s - q s)))
      (((p τ - q τ).1 * (p' - q').1 + (p τ - q τ).2 * (p' - q').2) /
        meridionalRadiusSq (p τ - q τ)) τ := by
  have hsub : HasDerivAt (fun s ↦ p s - q s) (p' - q') τ := hp.sub hq
  have h1 : HasDerivAt (fun s ↦ (p s - q s).1) (p' - q').1 τ := hsub.fst
  have h2 : HasDerivAt (fun s ↦ (p s - q s).2) (p' - q').2 τ := hsub.snd
  have hsq : HasDerivAt (fun s ↦ meridionalRadiusSq (p s - q s))
      (2 * (p τ - q τ).1 * (p' - q').1 + 2 * (p τ - q τ).2 * (p' - q').2) τ := by
    have hpow1 : HasDerivAt (fun s ↦ (p s - q s).1 ^ 2)
        (2 * (p τ - q τ).1 * (p' - q').1) τ := by simpa [pow_one] using h1.fun_pow 2
    have hpow2 : HasDerivAt (fun s ↦ (p s - q s).2 ^ 2)
        (2 * (p τ - q τ).2 * (p' - q').2) τ := by simpa [pow_one] using h2.fun_pow 2
    simpa only [meridionalRadiusSq_apply] using hpow1.fun_add hpow2
  have hne0 := meridionalRadiusSq_ne_zero_of_ne_zero (sub_ne_zero.mpr hne)
  have hlog := (hsq.log hne0).const_mul (1 / 2 : ℝ)
  have hfun : (fun s ↦ Real.log (meridionalRadius (p s - q s))) =
      fun s ↦ (1 / 2 : ℝ) * Real.log (meridionalRadiusSq (p s - q s)) :=
    funext fun s ↦ log_meridionalRadius_eq_half_log_sq (p s - q s)
  rw [hfun]; convert hlog using 1; ring

private lemma eq_add_mul_of_hasDerivAt_on_Icc {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f c s) :
    ∀ τ ∈ Set.Icc a b, f τ = f a + c * (τ - a) := by
  intro τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hlt
  · simp
  · have hsub : Set.Icc a τ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hτ.2
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ c) hlt
      (fun s hs ↦ (hf s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hf s (hsub (Set.Ioo_subset_Icc_self hs)))
    have hmul : c * (τ - a) = f τ - f a := by
      have := congrArg (fun x ↦ x * (τ - a)) hξ
      simpa [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] using this
    linarith

/-- Exact symplectic-gradient chain rule for the leapfrogging Hamiltonian along any
differentiable collisionless curve:
$$
  \frac{d}{d\tau} H_k(q(\tau))
  = \sum_{j=1}^k \Bigl(-\mathrm{RHS}_j(q(\tau))^2\,\dot q_j^1(\tau)
    + \mathrm{RHS}_j(q(\tau))^1\,\dot q_j^2(\tau)\Bigr).
$$ -/
theorem hasDerivAt_leapfroggingHamiltonian {k : ℕ} (r₀ : ℝ) {q : Fin k → ℝ → ℝ × ℝ}
    {q' : Fin k → ℝ × ℝ} {τ : ℝ}
    (hcoll : IsCollisionlessConfig (fun i ↦ q i τ))
    (hq : ∀ j : Fin k, HasDerivAt (q j) (q' j) τ) :
    HasDerivAt (fun s ↦ leapfroggingHamiltonian r₀ (fun i ↦ q i s))
      (∑ j : Fin k,
        (-(leapfroggingRHS r₀ (fun i ↦ q i τ) j).2 * (q' j).1 +
          (leapfroggingRHS r₀ (fun i ↦ q i τ) j).1 * (q' j).2)) τ := by
  have hlog_sum : HasDerivAt
      (fun s ↦ 2 * ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i,
        Real.log (meridionalRadius (q i s - q l s)))
      (2 * ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i,
        (((q i τ - q l τ).1 * (q' i - q' l).1 + (q i τ - q l τ).2 * (q' i - q' l).2) /
          meridionalRadiusSq (q i τ - q l τ))) τ :=
    (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun l hl ↦
      hasDerivAt_log_meridionalRadius_sub (hq i) (hq l)
        (hcoll i l (Finset.ne_of_mem_erase hl).symm)).const_mul 2
  have hquad : HasDerivAt
      (fun s ↦ (1 / r₀ ^ 2) * ∑ j : Fin k, (q j s).1 ^ 2)
      ((1 / r₀ ^ 2) * ∑ j : Fin k, (2 * (q j τ).1 * (q' j).1)) τ := by
    refine (HasDerivAt.fun_sum fun j _ ↦ ?_).const_mul (1 / r₀ ^ 2)
    have hj : HasDerivAt (fun s ↦ (q j s).1) (q' j).1 τ := (hq j).fst
    simpa [pow_one] using hj.fun_pow 2
  have hfun : (fun s ↦ leapfroggingHamiltonian r₀ (fun i ↦ q i s)) =
      fun s ↦ 2 * ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i,
          Real.log (meridionalRadius (q i s - q l s)) -
        (1 / r₀ ^ 2) * ∑ j : Fin k, (q j s).1 ^ 2 :=
    funext fun s ↦ leapfroggingHamiltonian_apply r₀ (fun i ↦ q i s)
  rw [hfun]; convert hlog_sum.sub hquad using 1
  let A : Fin k → Fin k → ℝ := fun i l ↦ (q i τ - q l τ).1 / meridionalRadiusSq (q i τ - q l τ)
  let B : Fin k → Fin k → ℝ := fun i l ↦ (q i τ - q l τ).2 / meridionalRadiusSq (q i τ - q l τ)
  have hA : ∀ i l, A l i = -A i l := fun i l ↦ by
    dsimp only [A]
    rw [meridionalRadiusSq_sub_comm (q l τ) (q i τ), ← neg_sub (q i τ) (q l τ), Prod.fst_neg,
      neg_div]
  have hB : ∀ i l, B l i = -B i l := fun i l ↦ by
    dsimp only [B]
    rw [meridionalRadiusSq_sub_comm (q l τ) (q i τ), ← neg_sub (q i τ) (q l τ), Prod.snd_neg,
      neg_div]
  have hsplit : ∑ i : Fin k, ∑ l ∈ Finset.univ.erase i,
      (((q i τ - q l τ).1 * (q' i - q' l).1 + (q i τ - q l τ).2 * (q' i - q' l).2) /
        meridionalRadiusSq (q i τ - q l τ)) =
      (∑ i : Fin k, ∑ l ∈ Finset.univ.erase i, A i l * ((q' i).1 - (q' l).1)) +
        (∑ i : Fin k, ∑ l ∈ Finset.univ.erase i, B i l * ((q' i).2 - (q' l).2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by simp only [A, B, Prod.fst_sub, Prod.snd_sub]; ring
  rw [hsplit, sum_erase_antisymm_mul_sub A (fun j ↦ (q' j).1) hA,
    sum_erase_antisymm_mul_sub B (fun j ↦ (q' j).2) hB]
  simp only [leapfroggingRHS_fst, leapfroggingRHS_snd]
  rw [mul_add, ← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [A, B]; ring

/-- Along any collisionless curve solving the leapfrogging ODE at $\tau$, the time derivative of
the Hamiltonian vanishes. -/
theorem hasDerivAt_leapfroggingHamiltonian_eq_zero {k : ℕ} (r₀ : ℝ) {q : Fin k → ℝ → ℝ × ℝ}
    {τ : ℝ} (hcoll : IsCollisionlessConfig (fun i ↦ q i τ))
    (hode : ∀ j : Fin k, HasDerivAt (q j) (leapfroggingRHS r₀ (fun i ↦ q i τ) j) τ) :
    HasDerivAt (fun s ↦ leapfroggingHamiltonian r₀ (fun i ↦ q i s)) 0 τ := by
  convert hasDerivAt_leapfroggingHamiltonian r₀ hcoll hode using 1
  exact (Finset.sum_eq_zero fun j _ ↦ by ring).symm

/-- Conservation of Hamiltonian energy along any leapfrogging solution on $[0, T]$. -/
theorem leapfroggingHamiltonian_const_on_Icc {k : ℕ} {r₀ T : ℝ} {q : Fin k → ℝ → ℝ × ℝ}
    (hsol : IsLeapfroggingSolutionOn r₀ (Set.Icc 0 T) q) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    leapfroggingHamiltonian r₀ (fun i ↦ q i τ) =
      leapfroggingHamiltonian r₀ (fun i ↦ q i 0) := by
  rcases (isLeapfroggingSolutionOn_iff r₀ (Set.Icc 0 T) q).mp hsol with ⟨hode, hsep⟩
  simpa using eq_add_mul_of_hasDerivAt_on_Icc (a := 0) (b := T) (c := 0)
    (f := fun s ↦ leapfroggingHamiltonian r₀ (fun i ↦ q i s)) (fun s hs ↦
      hasDerivAt_leapfroggingHamiltonian_eq_zero r₀
        (isCollisionlessConfig_of_isUniformlySeparatedOn hsep hs)
        (fun j ↦ hode j s hs)) τ hτ

/-- The radial components of the leapfrogging vector field sum identically to zero. -/
theorem sum_leapfroggingRHS_fst {k : ℕ} (r₀ : ℝ) (q : Fin k → ℝ × ℝ) :
    ∑ j : Fin k, (leapfroggingRHS r₀ q j).1 = 0 := by
  simp only [leapfroggingRHS_fst, ← Finset.mul_sum]
  rw [sum_erase_antisymm (fun j l ↦ (q j - q l).2 / meridionalRadiusSq (q j - q l)) fun j l ↦ by
    rw [meridionalRadiusSq_sub_comm (q l) (q j), ← neg_sub (q j) (q l), Prod.snd_neg, neg_div],
    mul_zero]

/-- The axial components of the leapfrogging vector field sum to
$(2 / r_0^2) \sum_j q_j^1$. -/
theorem sum_leapfroggingRHS_snd {k : ℕ} (r₀ : ℝ) (q : Fin k → ℝ × ℝ) :
    ∑ j : Fin k, (leapfroggingRHS r₀ q j).2 = (2 / r₀ ^ 2) * ∑ j : Fin k, (q j).1 := by
  simp only [leapfroggingRHS_snd, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_erase_antisymm (fun j l ↦ (q j - q l).1 / meridionalRadiusSq (q j - q l)) fun j l ↦ by
    rw [meridionalRadiusSq_sub_comm (q l) (q j), ← neg_sub (q j) (q l), Prod.fst_neg, neg_div],
    mul_zero, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Instantaneous vanishing of the derivative of the total radial coordinate along the ODE. -/
theorem hasDerivAt_sum_radial_eq_zero {k : ℕ} (r₀ : ℝ) {q : Fin k → ℝ → ℝ × ℝ} {τ : ℝ}
    (hode : ∀ j : Fin k, HasDerivAt (q j) (leapfroggingRHS r₀ (fun i ↦ q i τ) j) τ) :
    HasDerivAt (fun s ↦ ∑ j : Fin k, (q j s).1) 0 τ := by
  have h : HasDerivAt (fun s ↦ ∑ j : Fin k, (q j s).1)
      (∑ j : Fin k, (leapfroggingRHS r₀ (fun i ↦ q i τ) j).1) τ :=
    HasDerivAt.fun_sum fun j _ ↦ (hode j).fst
  rwa [sum_leapfroggingRHS_fst] at h

/-- Conservation of the radial center of mass along any leapfrogging solution on $[0, T]$. -/
theorem sum_radial_const_on_Icc {k : ℕ} {r₀ T : ℝ} {q : Fin k → ℝ → ℝ × ℝ}
    (hsol : IsLeapfroggingSolutionOn r₀ (Set.Icc 0 T) q) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    ∑ j : Fin k, (q j τ).1 = ∑ j : Fin k, (q j 0).1 := by
  rcases (isLeapfroggingSolutionOn_iff r₀ (Set.Icc 0 T) q).mp hsol with ⟨hode, _⟩
  simpa using eq_add_mul_of_hasDerivAt_on_Icc (a := 0) (b := T) (c := 0)
    (f := fun s ↦ ∑ j : Fin k, (q j s).1)
    (fun s hs ↦ hasDerivAt_sum_radial_eq_zero r₀ fun j ↦ hode j s hs) τ hτ

/-- Instantaneous velocity of the total axial coordinate along the leapfrogging ODE. -/
theorem hasDerivAt_sum_axial {k : ℕ} (r₀ : ℝ) {q : Fin k → ℝ → ℝ × ℝ} {τ : ℝ}
    (hode : ∀ j : Fin k, HasDerivAt (q j) (leapfroggingRHS r₀ (fun i ↦ q i τ) j) τ) :
    HasDerivAt (fun s ↦ ∑ j : Fin k, (q j s).2)
      ((2 / r₀ ^ 2) * ∑ j : Fin k, (q j τ).1) τ := by
  have h : HasDerivAt (fun s ↦ ∑ j : Fin k, (q j s).2)
      (∑ j : Fin k, (leapfroggingRHS r₀ (fun i ↦ q i τ) j).2) τ :=
    HasDerivAt.fun_sum fun j _ ↦ (hode j).snd
  rwa [sum_leapfroggingRHS_snd] at h

/-- Exact linear evolution of the axial center of mass along any leapfrogging solution on
$[0, T]$. -/
theorem sum_axial_on_Icc {k : ℕ} {r₀ T : ℝ} {q : Fin k → ℝ → ℝ × ℝ}
    (hsol : IsLeapfroggingSolutionOn r₀ (Set.Icc 0 T) q) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 T) :
    ∑ j : Fin k, (q j τ).2 =
      ∑ j : Fin k, (q j 0).2 + ((2 / r₀ ^ 2) * ∑ j : Fin k, (q j 0).1) * τ := by
  have hode := ((isLeapfroggingSolutionOn_iff r₀ (Set.Icc 0 T) q).mp hsol).1
  simpa using eq_add_mul_of_hasDerivAt_on_Icc (a := 0) (b := T)
    (c := (2 / r₀ ^ 2) * ∑ j : Fin k, (q j 0).1)
    (f := fun s ↦ ∑ j : Fin k, (q j s).2)
    (fun s hs ↦ by
      have h := hasDerivAt_sum_axial r₀ fun j ↦ hode j s hs
      rwa [sum_radial_const_on_Icc hsol hs] at h) τ hτ

/-! ### 4. Two-ring symmetric reduction and relative-equilibrium witness -/

/-- Reduced vector field for two antipodally symmetric vortex rings $q_0 = p$, $q_1 = -p$:
$$
  \mathrm{RHS}_{\mathrm{sym}}(p) = \frac{-2}{|p|^2}\,p^\perp + \Bigl(0,\; \frac{2 p_1}{r_0^2}\Bigr).
$$ -/
def twoRingSymmetricRHS (r₀ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-2 / meridionalRadiusSq p) • perpVec p + (0, 2 * p.1 / r₀ ^ 2)

theorem twoRingSymmetricRHS_def :
    twoRingSymmetricRHS = fun r₀ p ↦
      (-2 / (p.1 ^ 2 + p.2 ^ 2)) • perpVec p + (0, 2 * p.1 / r₀ ^ 2) := by rfl

theorem twoRingSymmetricRHS_apply (r₀ : ℝ) (p : ℝ × ℝ) :
    twoRingSymmetricRHS r₀ p =
      (-2 / (p.1 ^ 2 + p.2 ^ 2)) • perpVec p + (0, 2 * p.1 / r₀ ^ 2) := by rfl

@[simp] theorem twoRingSymmetricRHS_fst (r₀ : ℝ) (p : ℝ × ℝ) :
    (twoRingSymmetricRHS r₀ p).1 = 2 * p.2 / (p.1 ^ 2 + p.2 ^ 2) := by
  rw [twoRingSymmetricRHS_apply]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, perpVec_fst, add_zero]; ring

@[simp] theorem twoRingSymmetricRHS_snd (r₀ : ℝ) (p : ℝ × ℝ) :
    (twoRingSymmetricRHS r₀ p).2 =
      -2 * p.1 / (p.1 ^ 2 + p.2 ^ 2) + 2 * p.1 / r₀ ^ 2 := by
  rw [twoRingSymmetricRHS_apply]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, perpVec_snd]; ring

/-- Reduced Hamiltonian for two antipodally symmetric vortex rings $q_0 = p$, $q_1 = -p$:
$$
  H_{\mathrm{sym}}(p) = 4 \log(2 |p|) - \frac{2 p_1^2}{r_0^2}.
$$ -/
def twoRingSymmetricHamiltonian (r₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  4 * Real.log (2 * meridionalRadius p) - 2 * p.1 ^ 2 / r₀ ^ 2

theorem twoRingSymmetricHamiltonian_def :
    twoRingSymmetricHamiltonian = fun r₀ p ↦
      4 * Real.log (2 * meridionalRadius p) - 2 * p.1 ^ 2 / r₀ ^ 2 := by rfl

theorem twoRingSymmetricHamiltonian_apply (r₀ : ℝ) (p : ℝ × ℝ) :
    twoRingSymmetricHamiltonian r₀ p =
      4 * Real.log (2 * meridionalRadius p) - 2 * p.1 ^ 2 / r₀ ^ 2 := by rfl

/-- First-component bridge between the $k = 2$ leapfrogging vector field at `![p, -p]` and
`twoRingSymmetricRHS`. -/
theorem leapfroggingRHS_twoRing_zero (r₀ : ℝ) (p : ℝ × ℝ) :
    leapfroggingRHS r₀ ![p, -p] 0 = twoRingSymmetricRHS r₀ p := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (p.1 + p.1) ^ 2 + (p.2 + p.2) ^ 2 = 4 * (p.1 ^ 2 + p.2 ^ 2) := by ring
  ext
  · rw [leapfroggingRHS_fst, herase, Finset.sum_singleton, twoRingSymmetricRHS_fst]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add,
      meridionalRadiusSq_apply, Prod.fst_add, Prod.snd_add, h1, div_eq_mul_inv, mul_inv]; ring
  · rw [leapfroggingRHS_snd, herase, Finset.sum_singleton, twoRingSymmetricRHS_snd]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_neg_eq_add,
      meridionalRadiusSq_apply, Prod.fst_add, Prod.snd_add, h1, div_eq_mul_inv, mul_inv]; ring

/-- Second-component bridge between the $k = 2$ leapfrogging vector field at `![p, -p]` and
`-twoRingSymmetricRHS`. -/
theorem leapfroggingRHS_twoRing_one (r₀ : ℝ) (p : ℝ × ℝ) :
    leapfroggingRHS r₀ ![p, -p] 1 = -twoRingSymmetricRHS r₀ p := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have h1 : (-p.1 - p.1) ^ 2 + (-p.2 - p.2) ^ 2 = 4 * (p.1 ^ 2 + p.2 ^ 2) := by ring
  ext
  · rw [leapfroggingRHS_fst, herase, Finset.sum_singleton, Prod.fst_neg, twoRingSymmetricRHS_fst]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, meridionalRadiusSq_apply,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, h1, div_eq_mul_inv, mul_inv]; ring
  · rw [leapfroggingRHS_snd, herase, Finset.sum_singleton, Prod.snd_neg, twoRingSymmetricRHS_snd]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, meridionalRadiusSq_apply,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, h1, div_eq_mul_inv, mul_inv]; ring

/-- Exact bridge between the $k = 2$ leapfrogging Hamiltonian at `![p, -p]` and
`twoRingSymmetricHamiltonian`. -/
theorem leapfroggingHamiltonian_twoRing (r₀ : ℝ) (p : ℝ × ℝ) :
    leapfroggingHamiltonian r₀ ![p, -p] = twoRingSymmetricHamiltonian r₀ p := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have h2p : meridionalRadius (p - -p) = 2 * meridionalRadius p := by
    have h : p - -p = (2 : ℝ) • p := by ext <;> simp <;> ring
    rw [h, meridionalRadius_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm2p : meridionalRadius (-p - p) = 2 * meridionalRadius p := by
    rw [meridionalRadius_sub_comm, h2p]
  rw [leapfroggingHamiltonian_apply, twoRingSymmetricHamiltonian_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2p, hm2p, Prod.fst_neg]; ring

/-- Any uniformly nonzero solution of the reduced two-ring symmetric ODE lifts to a
$k = 2$ leapfrogging solution `![p, fun τ ↦ -p τ]`. -/
theorem isLeapfroggingSolutionOn_twoRing {r₀ : ℝ} {I : Set ℝ} {p : ℝ → ℝ × ℝ}
    (hode : ∀ τ ∈ I, HasDerivAt p (twoRingSymmetricRHS r₀ (p τ)) τ)
    (hsep : ∃ δ > 0, ∀ τ ∈ I, δ ≤ meridionalRadius (p τ)) :
    IsLeapfroggingSolutionOn r₀ I ![p, fun τ ↦ -p τ] := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rw [isLeapfroggingSolutionOn_iff]
  constructor
  · intro j τ hτ
    have hslice : (fun i : Fin 2 ↦ (![p, fun s ↦ -p s] : Fin 2 → ℝ → ℝ × ℝ) i τ) =
        ![p τ, -p τ] := by funext i; rcases hfin2 i with rfl | rfl <;> rfl
    rw [hslice]
    rcases hfin2 j with rfl | rfl
    · simpa only [Matrix.cons_val_zero, leapfroggingRHS_twoRing_zero] using hode τ hτ
    · simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, leapfroggingRHS_twoRing_one] using
        (hode τ hτ).fun_neg
  · rcases hsep with ⟨δ, hδ, hp⟩
    refine (isUniformlySeparatedOn_iff I _).mpr ⟨2 * δ, by linarith, fun τ hτ i j hij ↦ ?_⟩
    have h2p : meridionalRadius (p τ - -p τ) = 2 * meridionalRadius (p τ) := by
      have h : p τ - -p τ = (2 : ℝ) • p τ := by ext <;> simp <;> ring
      rw [h, meridionalRadius_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm2p : meridionalRadius (-p τ - p τ) = 2 * meridionalRadius (p τ) := by
      rw [meridionalRadius_sub_comm, h2p]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact absurd rfl hij
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2p]; linarith [hp τ hτ]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hm2p]; linarith [hp τ hτ]
    · exact absurd rfl hij

/-- The antipodal configuration $p = (r_0, 0)$ is an exact equilibrium of `twoRingSymmetricRHS`
for every $r_0 \ne 0$. -/
theorem twoRingSymmetricRHS_equilibrium {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    twoRingSymmetricRHS r₀ (r₀, 0) = 0 := by
  ext
  · rw [twoRingSymmetricRHS_fst]; simp
  · rw [twoRingSymmetricRHS_snd]
    have hr2 : r₀ ^ 2 ≠ 0 := pow_ne_zero 2 hr₀
    simp only [Prod.snd_zero]; field_simp [hr2]; ring

/-- Explicit non-vacuity witness: for every $r_0 > 0$ and every $I \subseteq \mathbb{R}$, the
constant antipodal relative equilibrium `![fun _ ↦ (r₀, 0), fun _ ↦ (-r₀, 0)]` solves the
$k = 2$ leapfrogging system on $I$. -/
theorem isLeapfroggingSolutionOn_twoRing_equilibrium {r₀ : ℝ} (hr₀ : 0 < r₀) (I : Set ℝ) :
    IsLeapfroggingSolutionOn r₀ I ![fun _ ↦ (r₀, 0), fun _ ↦ (-r₀, 0)] := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have heq : (![fun _ ↦ (r₀, 0), fun _ ↦ (-r₀, 0)] : Fin 2 → ℝ → ℝ × ℝ) =
      ![fun _ ↦ (r₀, 0), fun τ ↦ -((fun _ : ℝ ↦ (r₀, 0)) τ)] := by
    funext i τ
    rcases hfin2 i with rfl | rfl
    · rfl
    · simp
  rw [heq]
  refine isLeapfroggingSolutionOn_twoRing (fun τ _ ↦ ?_) ⟨r₀, hr₀, fun _ _ ↦ ?_⟩
  · rw [twoRingSymmetricRHS_equilibrium hr₀.ne']; exact hasDerivAt_const τ (r₀, 0)
  · rw [meridionalRadius_def]; simp [Real.sqrt_sq hr₀.le]

end VortexRing

end

end
