/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Periodic Cells and Homogeneous Neumann Domains in Euclidean Space

Foundational geometric and boundary-condition carriers on finite-dimensional Euclidean space
`ℝ^d = EuclideanSpace ℝ (Fin d)` for elliptic and parabolic boundary-value problems under periodic
or homogeneous Neumann boundary conditions. All results are proved unconditionally under standard
Lean axioms.

## Main definitions

* `PaperLib.SpatialDomain.PeriodicCell`: axis-aligned periodic cell `∏ i, (0, L i)` with positive
  periods `L i > 0`, together with `PeriodicCell.closedBox`, `PeriodicCell.openBox`,
  `PeriodicCell.IsPeriodic`, `PeriodicCell.cube`, and `PaperLib.SpatialDomain.periodicCell2Pi`.
* `PaperLib.SpatialDomain.NeumannDomain`,
  `PaperLib.SpatialDomain.NeumannDomain.HasHomogeneousNeumann`,
  `PaperLib.SpatialDomain.neumannBall`: smooth bounded open domains `Ω ⊂ ℝ^d` equipped with an
  outward unit normal `ν`, a `C^2` boundary-normal barrier `ρ`, and the inward normal-segment
  property, together with the concrete Euclidean ball instantiation `Metric.ball y R`.
* `PaperLib.SpatialDomain.DomainSetting`, `PaperLib.SpatialDomain.DomainSetting.openDomain`,
  `PaperLib.SpatialDomain.DomainSetting.closedDomain`,
  `PaperLib.SpatialDomain.IsBoundaryCompatible`: unified periodic / homogeneous-Neumann domain
  configuration and `C^2` boundary-compatibility predicate for fields valued in a real normed
  space.

## Main results

* `PaperLib.SpatialDomain.PeriodicCell.isCompact_closedBox`,
  `PaperLib.SpatialDomain.PeriodicCell.isOpen_openBox`,
  `PaperLib.SpatialDomain.PeriodicCell.closure_openBox_eq`,
  `PaperLib.SpatialDomain.PeriodicCell.interior_closedBox_eq`,
  `PaperLib.SpatialDomain.PeriodicCell.IsPeriodic.exists_mem_closedBox`: topological properties of
  fundamental period boxes and lattice-period reduction into the closed cell.
* `PaperLib.SpatialDomain.DomainSetting.isCompact_closedDomain`,
  `PaperLib.SpatialDomain.DomainSetting.isOpen_openDomain`,
  `PaperLib.SpatialDomain.DomainSetting.closure_openDomain_eq`,
  `PaperLib.SpatialDomain.isBoundaryCompatible_const`,
  `PaperLib.SpatialDomain.isBoundaryCompatible_neg`,
  `PaperLib.SpatialDomain.isBoundaryCompatible_add`,
  `PaperLib.SpatialDomain.isBoundaryCompatible_sub`,
  `PaperLib.SpatialDomain.isBoundaryCompatible_smul`: topological properties of unified domain
  settings and vector-space closure of `C^2` boundary-compatible fields.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (2001),
  Classics in Mathematics, Chapters 3 and 6, ISBN 978-3-540-41160-4.
* L. C. Evans, *Partial Differential Equations* (2010), Graduate Studies in Mathematics 19, Chapters
  5--6, ISBN 978-0-8218-4974-3.

## Tags

periodic cell, Neumann boundary condition, Euclidean space, domain setting, barrier function
-/

namespace PaperLib.SpatialDomain

open scoped InnerProductSpace

public section

/-! ### Periodic Cells on $\mathbb{R}^d$ -/

/-- Periodicity on an axis-aligned cell $\prod_{i=1}^d (0, L_i)$ with positive side lengths
$L_i > 0$. -/
@[ext]
structure PeriodicCell (d : ℕ) where
  /-- Period vector $L \in (0, \infty)^d$. -/
  period : Fin d → ℝ
  /-- Positivity of each period length. -/
  period_pos : ∀ i, 0 < period i

/-- Closed fundamental period box $\prod_{i=1}^d [0, L_i]$ in $\mathbb{R}^d$. -/
@[expose] def PeriodicCell.closedBox {d : ℕ} (P : PeriodicCell d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ P.period i}

/-- Membership characterization for `PeriodicCell.closedBox`. -/
theorem PeriodicCell.mem_closedBox {d : ℕ} (P : PeriodicCell d)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ P.closedBox ↔ ∀ i, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ P.period i :=
  Iff.rfl

/-- Open fundamental period box $\prod_{i=1}^d (0, L_i)$ in $\mathbb{R}^d$. -/
@[expose] def PeriodicCell.openBox {d : ℕ} (P : PeriodicCell d) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, 0 < x.ofLp i ∧ x.ofLp i < P.period i}

/-- Membership characterization for `PeriodicCell.openBox`. -/
theorem PeriodicCell.mem_openBox {d : ℕ} (P : PeriodicCell d)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ P.openBox ↔ ∀ i, 0 < x.ofLp i ∧ x.ofLp i < P.period i :=
  Iff.rfl

/-- Predicate that a field $u : \mathbb{R}^d \to \alpha$ is $L$-periodic along every coordinate
axis. -/
@[expose] def PeriodicCell.IsPeriodic {d : ℕ} {α : Type*} (P : PeriodicCell d)
    (u : EuclideanSpace ℝ (Fin d) → α) : Prop :=
  ∀ (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
    u (x + P.period i • EuclideanSpace.single i 1) = u x

/-- Characterization of `PeriodicCell.IsPeriodic` via Mathlib's `Function.Periodic` along each
coordinate axis. -/
theorem PeriodicCell.isPeriodic_iff_periodic {d : ℕ} {α : Type*} (P : PeriodicCell d)
    (u : EuclideanSpace ℝ (Fin d) → α) :
    P.IsPeriodic u ↔
      ∀ i : Fin d, Function.Periodic u (P.period i • EuclideanSpace.single i 1) :=
  Iff.rfl

/-- Uniform cubic periodic cell $(0, L)^d$ with side length $L > 0$. -/
@[expose] def PeriodicCell.cube (d : ℕ) {L : ℝ} (hL : 0 < L) : PeriodicCell d where
  period _ := L
  period_pos _ := hL

/-- Period length of the uniform cubic periodic cell $(0, L)^d$. -/
@[simp]
theorem PeriodicCell.cube_period (d : ℕ) {L : ℝ} (hL : 0 < L) (i : Fin d) :
    (PeriodicCell.cube d hL).period i = L :=
  rfl

instance (d : ℕ) : Inhabited (PeriodicCell d) :=
  ⟨PeriodicCell.cube d one_pos⟩

/-- Standard one-dimensional periodic cell $(0, 2\pi)$. -/
@[expose] noncomputable def periodicCell2Pi : PeriodicCell 1 :=
  PeriodicCell.cube 1 Real.two_pi_pos

/-- Period length of the standard one-dimensional periodic cell $(0, 2\pi)$. -/
@[simp]
theorem periodicCell2Pi_period (i : Fin 1) :
    periodicCell2Pi.period i = 2 * Real.pi :=
  rfl

private theorem closedBox_eq_preimage {d : ℕ} (P : PeriodicCell d) :
    P.closedBox =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
        (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (0 : ℝ) (P.period i)) := by
  ext x
  simp only [PeriodicCell.mem_closedBox, Set.mem_preimage,
    ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc]
  rfl

private theorem openBox_eq_preimage {d : ℕ} (P : PeriodicCell d) :
    P.openBox =
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
        (Set.pi Set.univ fun i : Fin d ↦ Set.Ioo (0 : ℝ) (P.period i)) := by
  ext x
  simp only [PeriodicCell.mem_openBox, Set.mem_preimage,
    ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Ioo]
  rfl

/-- Compactness of the closed fundamental period box $\prod_{i=1}^d [0, L_i]$. -/
theorem PeriodicCell.isCompact_closedBox {d : ℕ} (P : PeriodicCell d) :
    IsCompact P.closedBox := by
  have hpi : IsCompact (Set.pi Set.univ fun i : Fin d ↦ Set.Icc (0 : ℝ) (P.period i)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  rw [closedBox_eq_preimage P]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr hpi

/-- Closedness of the closed fundamental period box $\prod_{i=1}^d [0, L_i]$. -/
theorem PeriodicCell.isClosed_closedBox {d : ℕ} (P : PeriodicCell d) :
    IsClosed P.closedBox :=
  P.isCompact_closedBox.isClosed

/-- Boundedness of the closed fundamental period box $\prod_{i=1}^d [0, L_i]$. -/
theorem PeriodicCell.isBounded_closedBox {d : ℕ} (P : PeriodicCell d) :
    Bornology.IsBounded P.closedBox :=
  P.isCompact_closedBox.isBounded

/-- Openness of the open fundamental period box $\prod_{i=1}^d (0, L_i)$. -/
theorem PeriodicCell.isOpen_openBox {d : ℕ} (P : PeriodicCell d) :
    IsOpen P.openBox := by
  have hpi : IsOpen (Set.pi Set.univ fun i : Fin d ↦ Set.Ioo (0 : ℝ) (P.period i)) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  rw [openBox_eq_preimage P]
  exact hpi.preimage (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.continuous

/-- The origin belongs to the closed fundamental period box. -/
theorem PeriodicCell.zero_mem_closedBox {d : ℕ} (P : PeriodicCell d) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ P.closedBox :=
  fun i ↦ ⟨le_rfl, (P.period_pos i).le⟩

/-- Nonemptiness of the closed fundamental period box. -/
theorem PeriodicCell.nonempty_closedBox {d : ℕ} (P : PeriodicCell d) :
    P.closedBox.Nonempty :=
  ⟨0, P.zero_mem_closedBox⟩

/-- Nonemptiness of the open fundamental period box (witnessed by its midpoint). -/
theorem PeriodicCell.nonempty_openBox {d : ℕ} (P : PeriodicCell d) :
    P.openBox.Nonempty := by
  refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ P.period i / 2), fun i ↦ ?_⟩
  have hpos : 0 < P.period i := P.period_pos i
  change 0 < P.period i / 2 ∧ P.period i / 2 < P.period i
  exact ⟨half_pos hpos, half_lt_self hpos⟩

/-- Inclusion of the open period box inside the closed period box. -/
theorem PeriodicCell.openBox_subset_closedBox {d : ℕ} (P : PeriodicCell d) :
    P.openBox ⊆ P.closedBox :=
  fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

/-- Boundedness of the open fundamental period box $\prod_{i=1}^d (0, L_i)$. -/
theorem PeriodicCell.isBounded_openBox {d : ℕ} (P : PeriodicCell d) :
    Bornology.IsBounded P.openBox :=
  P.isBounded_closedBox.subset P.openBox_subset_closedBox

/-- Closure identity $\overline{\prod_{i=1}^d (0, L_i)} = \prod_{i=1}^d [0, L_i]$. -/
theorem PeriodicCell.closure_openBox_eq {d : ℕ} (P : PeriodicCell d) :
    closure P.openBox = P.closedBox := by
  rw [openBox_eq_preimage P, closedBox_eq_preimage P,
    ← (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_closure, closure_pi_set]
  congr 1
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, closure_Ioo (P.period_pos _).ne]

/-- Interior identity $\mathrm{int}(\prod_{i=1}^d [0, L_i]) = \prod_{i=1}^d (0, L_i)$. -/
theorem PeriodicCell.interior_closedBox_eq {d : ℕ} (P : PeriodicCell d) :
    interior P.closedBox = P.openBox := by
  rw [closedBox_eq_preimage P, openBox_eq_preimage P,
    ← (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_interior,
    interior_pi_set Set.finite_univ]
  congr 1
  ext x
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, interior_Icc]

/-- Constant functions are periodic on every `PeriodicCell`. -/
theorem PeriodicCell.IsPeriodic.const {d : ℕ} {α : Type*} (P : PeriodicCell d) (c : α) :
    P.IsPeriodic (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  fun _ _ ↦ rfl

/-- Pointwise negation preserves periodicity. -/
theorem PeriodicCell.IsPeriodic.neg {d : ℕ} {α : Type*} [Neg α] {P : PeriodicCell d}
    {u : EuclideanSpace ℝ (Fin d) → α} (hu : P.IsPeriodic u) :
    P.IsPeriodic (-u) :=
  fun i x ↦ congrArg Neg.neg (hu i x)

/-- Pointwise addition preserves periodicity. -/
theorem PeriodicCell.IsPeriodic.add {d : ℕ} {α : Type*} [Add α] {P : PeriodicCell d}
    {u v : EuclideanSpace ℝ (Fin d) → α} (hu : P.IsPeriodic u) (hv : P.IsPeriodic v) :
    P.IsPeriodic (u + v) :=
  fun i ↦ Function.Periodic.add (hu i) (hv i)

/-- Pointwise subtraction preserves periodicity. -/
theorem PeriodicCell.IsPeriodic.sub {d : ℕ} {α : Type*} [Sub α] {P : PeriodicCell d}
    {u v : EuclideanSpace ℝ (Fin d) → α} (hu : P.IsPeriodic u) (hv : P.IsPeriodic v) :
    P.IsPeriodic (u - v) :=
  fun i ↦ Function.Periodic.sub (hu i) (hv i)

/-- Scalar multiplication preserves periodicity. -/
theorem PeriodicCell.IsPeriodic.smul {d : ℕ} {R α : Type*} [SMul R α] {P : PeriodicCell d}
    (c : R) {u : EuclideanSpace ℝ (Fin d) → α} (hu : P.IsPeriodic u) :
    P.IsPeriodic (c • u) :=
  fun i ↦ Function.Periodic.smul (hu i) c

/-- Natural-number period translation invariance along coordinate `i`. -/
theorem PeriodicCell.IsPeriodic.shift_nat {d : ℕ} {α : Type*} {P : PeriodicCell d}
    {u : EuclideanSpace ℝ (Fin d) → α} (hper : P.IsPeriodic u) (i : Fin d)
    (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    u (x + ((n : ℝ) * P.period i) • EuclideanSpace.single i 1) = u x := by
  rw [← smul_smul, Nat.cast_smul_eq_nsmul ℝ]
  exact Function.Periodic.nsmul (hper i) n x

/-- Integer period translation invariance along coordinate `i`. -/
theorem PeriodicCell.IsPeriodic.shift_int {d : ℕ} {α : Type*} {P : PeriodicCell d}
    {u : EuclideanSpace ℝ (Fin d) → α} (hper : P.IsPeriodic u) (i : Fin d) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    u (x + ((k : ℝ) * P.period i) • EuclideanSpace.single i 1) = u x := by
  rw [← smul_smul, Int.cast_smul_eq_zsmul ℝ]
  exact Function.Periodic.zsmul (hper i) k x

private theorem PeriodicCell.IsPeriodic.shift_finset {d : ℕ} {α : Type*} {P : PeriodicCell d}
    {u : EuclideanSpace ℝ (Fin d) → α} (hper : P.IsPeriodic u) (k : Fin d → ℤ) :
    ∀ (s : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)),
      u (x + ∑ i ∈ s, ((k i : ℝ) * P.period i) • EuclideanSpace.single i 1) = u x := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x
    simp only [Finset.sum_empty, add_zero]
  | @insert a s ha ih =>
    intro x
    rw [Finset.sum_insert ha, ← add_assoc, ih, hper.shift_int a (k a) x]

/-- Full integer-lattice period translation invariance on a `PeriodicCell`. -/
theorem PeriodicCell.IsPeriodic.shift_lattice {d : ℕ} {α : Type*} {P : PeriodicCell d}
    {u : EuclideanSpace ℝ (Fin d) → α} (hper : P.IsPeriodic u) (k : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    u (x + ∑ i : Fin d, ((k i : ℝ) * P.period i) • EuclideanSpace.single i 1) = u x :=
  hper.shift_finset k Finset.univ x

/-- Every point $y \in \mathbb{R}^d$ has a period-equivalent representative inside
`P.closedBox`. -/
theorem PeriodicCell.IsPeriodic.exists_mem_closedBox {d : ℕ} {α : Type*} {P : PeriodicCell d}
    {u : EuclideanSpace ℝ (Fin d) → α} (hper : P.IsPeriodic u)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃ y' ∈ P.closedBox, u y' = u y := by
  let k : Fin d → ℤ := fun i ↦ -⌊y.ofLp i / P.period i⌋
  refine ⟨y + ∑ i : Fin d, ((k i : ℝ) * P.period i) • EuclideanSpace.single i 1, ?_,
    hper.shift_lattice k y⟩
  intro i
  have hcoord :
      (y + ∑ j : Fin d, ((k j : ℝ) * P.period j) • EuclideanSpace.single j 1).ofLp i =
        y.ofLp i - (⌊y.ofLp i / P.period i⌋ : ℝ) * P.period i := by
    simp [k, EuclideanSpace.single, Pi.single_apply, sub_eq_add_neg]
  rw [hcoord]
  have hL : 0 < P.period i := P.period_pos i
  have hlo : (⌊y.ofLp i / P.period i⌋ : ℝ) * P.period i ≤ y.ofLp i :=
    (le_div_iff₀ hL).mp (Int.floor_le _)
  have hhi : y.ofLp i < ((⌊y.ofLp i / P.period i⌋ : ℝ) + 1) * P.period i :=
    (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  exact ⟨by linarith, by linarith⟩

/-! ### Smooth Bounded Homogeneous-Neumann Domains on $\mathbb{R}^d$ -/

/-- Smooth bounded domain $\Omega \subset \mathbb{R}^d$ supporting homogeneous Neumann boundary
conditions with an outward unit normal $\nu$ and smooth boundary-normal barrier $\rho$. -/
structure NeumannDomain (d : ℕ) where
  /-- Open spatial domain $\Omega \subset \mathbb{R}^d$. -/
  carrier : Set (EuclideanSpace ℝ (Fin d))
  /-- Openness of $\Omega$. -/
  isOpen : IsOpen carrier
  /-- Nonemptiness of $\Omega$. -/
  nonempty : carrier.Nonempty
  /-- Compactness of the closure $\overline{\Omega}$. -/
  isCompact_closure : IsCompact (closure carrier)
  /-- Outward unit normal vector field on $\partial\Omega$. -/
  outerNormal : frontier carrier → EuclideanSpace ℝ (Fin d)
  /-- Unit norm property $\|\nu(x)\| = 1$ on $\partial\Omega$. -/
  outerNormal_norm : ∀ x : frontier carrier, ‖outerNormal x‖ = 1
  /-- Smooth boundary-normal barrier function $\rho \in C^2(\mathbb{R}^d)$. -/
  barrier : EuclideanSpace ℝ (Fin d) → ℝ
  /-- $C^2$ regularity of the barrier $\rho$. -/
  barrier_contDiff : ContDiff ℝ 2 barrier
  /-- Strict outward normal derivative $\partial_\nu \rho(x) > 0$ on $\partial\Omega$. -/
  barrier_normal_pos : ∀ x : frontier carrier,
    0 < fderiv ℝ barrier x.1 (outerNormal x)
  /-- Inward normal segment remains inside $\Omega$ near $\partial\Omega$. -/
  inward_segment : ∀ x : frontier carrier,
    ∃ r : ℝ, 0 < r ∧ ∀ h ∈ Set.Ioo (-r) 0, x.1 + h • outerNormal x ∈ carrier

/-- Boundedness of the open carrier domain $\Omega \subset \mathbb{R}^d$ of a `NeumannDomain`. -/
theorem NeumannDomain.isBounded_carrier {d : ℕ} (D : NeumannDomain d) :
    Bornology.IsBounded D.carrier :=
  D.isCompact_closure.isBounded.subset subset_closure

/-- Homogeneous Neumann boundary condition $\partial_\nu u = 0$ on $\partial\Omega$ for fields
valued in a real normed space. -/
@[expose] def NeumannDomain.HasHomogeneousNeumann {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : NeumannDomain d)
    (u : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  ∀ x : frontier D.carrier,
    HasDerivWithinAt (fun h : ℝ ↦ u (x.1 + h • D.outerNormal x)) 0 (Set.Iic 0) 0

/-- Constant functions satisfy the homogeneous Neumann boundary condition. -/
theorem NeumannDomain.HasHomogeneousNeumann.const {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (D : NeumannDomain d) (c : E) :
    D.HasHomogeneousNeumann (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) :=
  fun _ ↦ hasDerivWithinAt_const 0 (Set.Iic 0) c

/-- Negation preserves the homogeneous Neumann boundary condition. -/
theorem NeumannDomain.HasHomogeneousNeumann.neg {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : NeumannDomain d}
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : D.HasHomogeneousNeumann u) :
    D.HasHomogeneousNeumann (-u) :=
  fun x ↦ by simpa using (hu x).fun_neg

/-- Addition preserves the homogeneous Neumann boundary condition. -/
theorem NeumannDomain.HasHomogeneousNeumann.add {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : NeumannDomain d}
    {u v : EuclideanSpace ℝ (Fin d) → E}
    (hu : D.HasHomogeneousNeumann u) (hv : D.HasHomogeneousNeumann v) :
    D.HasHomogeneousNeumann (u + v) :=
  fun x ↦ by simpa using (hu x).fun_add (hv x)

/-- Subtraction preserves the homogeneous Neumann boundary condition. -/
theorem NeumannDomain.HasHomogeneousNeumann.sub {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : NeumannDomain d}
    {u v : EuclideanSpace ℝ (Fin d) → E}
    (hu : D.HasHomogeneousNeumann u) (hv : D.HasHomogeneousNeumann v) :
    D.HasHomogeneousNeumann (u - v) :=
  fun x ↦ by simpa using (hu x).fun_sub (hv x)

/-- Scalar multiplication preserves the homogeneous Neumann boundary condition. -/
theorem NeumannDomain.HasHomogeneousNeumann.smul {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : NeumannDomain d} (c : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → E} (hu : D.HasHomogeneousNeumann u) :
    D.HasHomogeneousNeumann (c • u) :=
  fun x ↦ by simpa [Pi.smul_def] using (hu x).const_smul c

/-- Euclidean ball $B(y, R) \subset \mathbb{R}^d$ ($R > 0$) as a concrete `NeumannDomain d` with
quadratic barrier $\rho(x) = \|x - y\|^2$. -/
@[expose] noncomputable def neumannBall (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) : NeumannDomain d where
  carrier := Metric.ball y R
  isOpen := Metric.isOpen_ball
  nonempty := ⟨y, Metric.mem_ball_self hR⟩
  isCompact_closure := isCompact_closedBall y R |>.of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall
  outerNormal x := R⁻¹ • (x.1 - y)
  outerNormal_norm x := by
    have hmem : x.1 ∈ Metric.sphere y R := frontier_ball y hR.ne' ▸ x.2
    rw [mem_sphere_iff_norm] at hmem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hmem, inv_mul_cancel₀ hR.ne']
  barrier x := ⟪x - y, x - y⟫_ℝ
  barrier_contDiff := by
    have hsub : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ x - y) :=
      contDiff_id.sub contDiff_const
    exact hsub.inner ℝ hsub
  barrier_normal_pos x := by
    have hmem : x.1 ∈ Metric.sphere y R := frontier_ball y hR.ne' ▸ x.2
    rw [mem_sphere_iff_norm] at hmem
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x.1 :=
      (hasFDerivAt_id x.1).sub_const y
    have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z - y, z - y⟫_ℝ)
        (2 • (innerSL ℝ (x.1 - y))) x.1 := by
      have hi := hsub.inner ℝ hsub
      convert hi using 1
      ext v
      simp only [smul_apply, innerSL_apply_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply]
      rw [real_inner_comm (x.1 - y) v, two_nsmul]
    rw [hf.fderiv]
    simp only [smul_apply, innerSL_apply_apply,
      inner_smul_right, real_inner_self_eq_norm_sq, hmem]
    positivity
  inward_segment x := by
    have hmem : x.1 ∈ Metric.sphere y R := frontier_ball y hR.ne' ▸ x.2
    rw [mem_sphere_iff_norm] at hmem
    refine ⟨R, hR, fun h hh ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hvec : x.1 + h • (R⁻¹ • (x.1 - y)) - y = (1 + h * R⁻¹) • (x.1 - y) := by
      rw [add_sub_right_comm, smul_smul, add_smul, one_smul]
    have hpos : 0 < 1 + h * R⁻¹ := by
      have : -1 < h * R⁻¹ := by
        rw [lt_mul_inv_iff₀ hR]
        linarith [hh.1]
      linarith
    rw [hvec, norm_smul, Real.norm_of_nonneg hpos.le, hmem, add_mul, one_mul,
      inv_mul_cancel_right₀ hR.ne']
    linarith [hh.2]

/-- Carrier set of `neumannBall`. -/
@[simp]
theorem neumannBall_carrier (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (neumannBall d y hR).carrier = Metric.ball y R :=
  rfl

/-- Outward unit normal of `neumannBall`. -/
@[simp]
theorem neumannBall_outerNormal (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (x : frontier (neumannBall d y hR).carrier) :
    (neumannBall d y hR).outerNormal x = R⁻¹ • (x.1 - y) :=
  rfl

/-- Quadratic barrier function of `neumannBall`. -/
@[simp]
theorem neumannBall_barrier (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin d)) :
    (neumannBall d y hR).barrier x = ⟪x - y, x - y⟫_ℝ :=
  rfl

noncomputable instance (d : ℕ) : Inhabited (NeumannDomain d) :=
  ⟨neumannBall d 0 one_pos⟩

/-! ### Unified Boundary-Condition Domain Settings and $C^2$ Compatibility -/

/-- Boundary-condition setting on $\mathbb{R}^d$: periodic cell or homogeneous Neumann domain. -/
inductive DomainSetting (d : ℕ) where
  /-- Periodic cell boundary setting. -/
  | periodic : PeriodicCell d → DomainSetting d
  /-- Smooth bounded homogeneous Neumann domain setting. -/
  | neumann : NeumannDomain d → DomainSetting d

instance (d : ℕ) : Inhabited (DomainSetting d) :=
  ⟨.periodic default⟩

/-- Open spatial domain $\Omega$ associated with a `DomainSetting`. -/
@[expose] def DomainSetting.openDomain {d : ℕ} :
    DomainSetting d → Set (EuclideanSpace ℝ (Fin d))
  | .periodic P => P.openBox
  | .neumann D => D.carrier

/-- Open domain of a periodic cell setting. -/
@[simp]
theorem DomainSetting.openDomain_periodic {d : ℕ} (P : PeriodicCell d) :
    (DomainSetting.periodic P).openDomain = P.openBox :=
  rfl

/-- Open domain of a homogeneous Neumann domain setting. -/
@[simp]
theorem DomainSetting.openDomain_neumann {d : ℕ} (D : NeumannDomain d) :
    (DomainSetting.neumann D).openDomain = D.carrier :=
  rfl

/-- Closed spatial domain $\overline{\Omega}$ associated with a `DomainSetting`. -/
@[expose] def DomainSetting.closedDomain {d : ℕ} :
    DomainSetting d → Set (EuclideanSpace ℝ (Fin d))
  | .periodic P => P.closedBox
  | .neumann D => closure D.carrier

/-- Closed domain of a periodic cell setting. -/
@[simp]
theorem DomainSetting.closedDomain_periodic {d : ℕ} (P : PeriodicCell d) :
    (DomainSetting.periodic P).closedDomain = P.closedBox :=
  rfl

/-- Closed domain of a homogeneous Neumann domain setting. -/
@[simp]
theorem DomainSetting.closedDomain_neumann {d : ℕ} (D : NeumannDomain d) :
    (DomainSetting.neumann D).closedDomain = closure D.carrier :=
  rfl

/-- Compactness of `B.closedDomain` for any `DomainSetting d`. -/
theorem DomainSetting.isCompact_closedDomain {d : ℕ} (B : DomainSetting d) :
    IsCompact B.closedDomain := by
  cases B with
  | periodic P => exact P.isCompact_closedBox
  | neumann D => exact D.isCompact_closure

/-- Closedness of `B.closedDomain` for any `DomainSetting d`. -/
theorem DomainSetting.isClosed_closedDomain {d : ℕ} (B : DomainSetting d) :
    IsClosed B.closedDomain :=
  B.isCompact_closedDomain.isClosed

/-- Nonemptiness of `B.closedDomain` for any `DomainSetting d`. -/
theorem DomainSetting.nonempty_closedDomain {d : ℕ} (B : DomainSetting d) :
    B.closedDomain.Nonempty := by
  cases B with
  | periodic P => exact P.nonempty_closedBox
  | neumann D => exact D.nonempty.mono subset_closure

/-- Openness of `B.openDomain` for any `DomainSetting d`. -/
theorem DomainSetting.isOpen_openDomain {d : ℕ} (B : DomainSetting d) :
    IsOpen B.openDomain := by
  cases B with
  | periodic P => exact P.isOpen_openBox
  | neumann D => exact D.isOpen

/-- Nonemptiness of `B.openDomain` for any `DomainSetting d`. -/
theorem DomainSetting.nonempty_openDomain {d : ℕ} (B : DomainSetting d) :
    B.openDomain.Nonempty := by
  cases B with
  | periodic P => exact P.nonempty_openBox
  | neumann D => exact D.nonempty

/-- Inclusion `B.openDomain ⊆ B.closedDomain` for any `DomainSetting d`. -/
theorem DomainSetting.openDomain_subset_closedDomain {d : ℕ} (B : DomainSetting d) :
    B.openDomain ⊆ B.closedDomain := by
  cases B with
  | periodic P => exact P.openBox_subset_closedBox
  | neumann _ => exact subset_closure

/-- Closure identity `closure B.openDomain = B.closedDomain` for any `DomainSetting d`. -/
theorem DomainSetting.closure_openDomain_eq {d : ℕ} (B : DomainSetting d) :
    closure B.openDomain = B.closedDomain := by
  cases B with
  | periodic P => exact P.closure_openBox_eq
  | neumann _ => rfl

/-- $C^2$ regularity and boundary-condition compatibility of a spatial field $u$ with respect to
`B : DomainSetting d`. -/
@[expose] def IsBoundaryCompatible {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : DomainSetting d) (u : EuclideanSpace ℝ (Fin d) → E) : Prop :=
  match B with
  | .periodic P => ContDiff ℝ 2 u ∧ P.IsPeriodic u
  | .neumann D => ContDiff ℝ 2 u ∧ D.HasHomogeneousNeumann u

/-- Boundary compatibility characterization on a periodic cell. -/
theorem isBoundaryCompatible_periodic {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : PeriodicCell d) (u : EuclideanSpace ℝ (Fin d) → E) :
    IsBoundaryCompatible (.periodic P) u ↔ ContDiff ℝ 2 u ∧ P.IsPeriodic u :=
  Iff.rfl

/-- Boundary compatibility characterization on a homogeneous Neumann domain. -/
theorem isBoundaryCompatible_neumann {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (D : NeumannDomain d) (u : EuclideanSpace ℝ (Fin d) → E) :
    IsBoundaryCompatible (.neumann D) u ↔ ContDiff ℝ 2 u ∧ D.HasHomogeneousNeumann u :=
  Iff.rfl

/-- Spatial $C^2$ regularity projection from `IsBoundaryCompatible`. -/
@[fun_prop]
theorem IsBoundaryCompatible.contDiff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : DomainSetting d} {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsBoundaryCompatible B u) :
    ContDiff ℝ 2 u := by
  cases B with
  | periodic _ => exact hu.1
  | neumann _ => exact hu.1

/-- Continuity projection from `IsBoundaryCompatible`. -/
@[fun_prop]
theorem IsBoundaryCompatible.continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : DomainSetting d} {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsBoundaryCompatible B u) :
    Continuous u :=
  hu.contDiff.continuous

/-- Coordinate periodicity projection from `IsBoundaryCompatible` on a periodic cell. -/
theorem IsBoundaryCompatible.periodic {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : PeriodicCell d} {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsBoundaryCompatible (.periodic P) u) :
    P.IsPeriodic u :=
  hu.2

/-- Homogeneous Neumann condition projection from `IsBoundaryCompatible` on a Neumann domain. -/
theorem IsBoundaryCompatible.hasHomogeneousNeumann {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : NeumannDomain d} {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsBoundaryCompatible (.neumann D) u) :
    D.HasHomogeneousNeumann u :=
  hu.2

/-- Constant fields are boundary-compatible for every `DomainSetting`. -/
theorem isBoundaryCompatible_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : DomainSetting d) (c : E) :
    IsBoundaryCompatible B (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  cases B with
  | periodic P => exact ⟨contDiff_const, PeriodicCell.IsPeriodic.const P c⟩
  | neumann D => exact ⟨contDiff_const, NeumannDomain.HasHomogeneousNeumann.const D c⟩

/-- Negation preserves boundary compatibility. -/
theorem isBoundaryCompatible_neg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : DomainSetting d} {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsBoundaryCompatible B u) :
    IsBoundaryCompatible B (-u) := by
  cases B with
  | periodic P => exact ⟨hu.1.neg, hu.2.neg⟩
  | neumann D => exact ⟨hu.1.neg, hu.2.neg⟩

/-- Addition preserves boundary compatibility. -/
theorem isBoundaryCompatible_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : DomainSetting d} {u v : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsBoundaryCompatible B u) (hv : IsBoundaryCompatible B v) :
    IsBoundaryCompatible B (u + v) := by
  cases B with
  | periodic P => exact ⟨hu.1.add hv.1, hu.2.add hv.2⟩
  | neumann D => exact ⟨hu.1.add hv.1, hu.2.add hv.2⟩

/-- Subtraction preserves boundary compatibility. -/
theorem isBoundaryCompatible_sub {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : DomainSetting d} {u v : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsBoundaryCompatible B u) (hv : IsBoundaryCompatible B v) :
    IsBoundaryCompatible B (u - v) := by
  cases B with
  | periodic P => exact ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩
  | neumann D => exact ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩

/-- Scalar multiplication preserves boundary compatibility. -/
theorem isBoundaryCompatible_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : DomainSetting d} (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → E}
    (hu : IsBoundaryCompatible B u) :
    IsBoundaryCompatible B (c • u) := by
  cases B with
  | periodic P => exact ⟨hu.1.const_smul c, hu.2.smul c⟩
  | neumann D => exact ⟨hu.1.const_smul c, hu.2.smul c⟩

end

/-! ### Non-degenerate sanity witnesses -/

example :
    ∃ P : PeriodicCell 2,
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ P.closedBox ∧ P.openBox.Nonempty :=
  ⟨⟨![1, 2], fun i ↦ by fin_cases i <;> norm_num⟩,
    PeriodicCell.zero_mem_closedBox _, PeriodicCell.nonempty_openBox _⟩

example :
    (PeriodicCell.cube 2 Real.two_pi_pos).IsPeriodic
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (x.ofLp 0)) := by
  intro i x
  fin_cases i
  · simp [Real.cos_add_two_pi]
  · simp

example (y : EuclideanSpace ℝ (Fin 2)) :
    IsBoundaryCompatible (.neumann (neumannBall 2 y one_pos))
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) :=
  isBoundaryCompatible_const _ 1

end PaperLib.SpatialDomain
