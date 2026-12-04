/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.MeasureTheory.Group.Circle
public import TauCeti.Algebra.AlgebraicGroup.UpperUnitriangular.Coordinate.Bialgebra
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.LinearAlgebra.Matrix.Exponential.UpperTriangular

/-!
# Unipotent Zariski Density and Base-Case Lattice Equivalences

This module defines polynomial coordinate evaluation `PaperLib.UpperUnitriangularGroup.evalCoord`
on the upper-unitriangular matrix group `U_n(R)` and unipotent Zariski density
`PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense` for subgroups of topological groups, then
establishes unconditional base cases and hypothesis-sharpness counterexamples under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) for Raghunathan's equivalence in simply
connected nilpotent Lie groups:

1. **Coordinate evaluation and unipotent Zariski density**:
   `PaperLib.UpperUnitriangularGroup.evalCoord` and
   `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense`, with evaluation and continuity APIs,
   equivalence transport along `ContinuousMulEquiv`, density inheritance, and the whole-group
   case `⊤`.
2. **Trivial-group base case (`PUnit`)**:
   `PaperLib.GroupTheory.Nilpotent.raghunathan_tfae_punit` establishes the four-way equivalence
   unconditionally on `PUnit` for any Haar measure `μ` and subgroup `Γ ≤ PUnit`.
3. **Abelian Euclidean base cases (`Multiplicative (Fin d → ℝ)` and `Multiplicative ℝ`)**:
   for `PaperLib.GroupTheory.Nilpotent.intSubgroupPi d ≅ ℤ^d` inside
   `Multiplicative (Fin d → ℝ)` (and `ℤ` inside `Multiplicative ℝ`), we establish
   `PaperLib.GroupTheory.Nilpotent.instIsFiniteDimRealLieGroupMultiplicativePi`, latticehood,
   cocompactness, unipotent Zariski density (via continuous one-parameter subgroup classification
   into `U_n(ℝ)` and `MvPolynomial.funext_set`), absence of proper closed connected supergroups
   (via unit-sphere compactness and closedness of finite-dimensional subspaces), and the full
   `List.TFAE` theorems `PaperLib.GroupTheory.Nilpotent.raghunathan_tfae_multiplicative_pi` and
   `PaperLib.GroupTheory.Nilpotent.raghunathan_witness_multiplicative_real`.
4. **Sharpness counterexamples**:
   - `PaperLib.GroupTheory.Nilpotent.circle_bot_isLattice_and_not_noProperConnected`: in the compact
     connected abelian Lie group `Circle` (which fails only `SimplyConnectedSpace`), `⊥` is a
     discrete uniform lattice and unipotent Zariski dense (as torsion is dense in `Circle` while
     `U_n(ℝ)` is torsion-free), yet `H = ⊥` is a proper closed connected subgroup containing `⊥`.
   - `PaperLib.GroupTheory.Nilpotent.rat_multiplicativeReal_isCocompact_and_not_isLattice`: in
     `Multiplicative ℝ` (a simply connected nilpotent real Lie group), the rational subgroup `Γ_ℚ`
     (which fails only discreteness) is unipotent Zariski dense, cocompact, and lies in no proper
     closed connected subgroup, yet is neither a lattice nor a uniform lattice.

## Main definitions

* `PaperLib.UpperUnitriangularGroup.evalCoord`: polynomial coordinate evaluation `R[U_n] → R` at a
  matrix `g : TauCeti.upperUnitriangularGroup (Fin n) R`.
* `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense`: unipotent Zariski density predicate for
  subgroups of topological groups.
* `PaperLib.GroupTheory.Nilpotent.intSubgroupPi`: standard integer lattice `ℤ^d` inside
  `Multiplicative (Fin d → ℝ)`.

## Main results

* `PaperLib.UpperUnitriangularGroup.evalCoord_def`,
  `PaperLib.UpperUnitriangularGroup.evalCoord_C`,
  `PaperLib.UpperUnitriangularGroup.evalCoord_X`,
  `PaperLib.UpperUnitriangularGroup.evalCoord_add`,
  `PaperLib.UpperUnitriangularGroup.evalCoord_mul`,
  `PaperLib.UpperUnitriangularGroup.evalCoord_zero`,
  `PaperLib.UpperUnitriangularGroup.evalCoord_one`,
  `PaperLib.UpperUnitriangularGroup.evalCoord_sub`,
  `PaperLib.UpperUnitriangularGroup.evalCoord_neg`,
  `PaperLib.UpperUnitriangularGroup.evalCoord_pow`,
  `PaperLib.UpperUnitriangularGroup.continuous_evalCoord`: ring-homomorphism and continuity API
  for coordinate evaluation on `U_n(R)`.
* `PaperLib.GroupTheory.Nilpotent.isUnipotentZariskiDense_def`,
  `PaperLib.GroupTheory.Nilpotent.isUnipotentZariskiDense_iff`,
  `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense.of_continuousMulEquiv`,
  `PaperLib.GroupTheory.Nilpotent.isUnipotentZariskiDense_congr`,
  `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense.mono`,
  `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense.top`,
  `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense.of_dense`: permanence properties of
  unipotent Zariski density.
* `PaperLib.GroupTheory.Nilpotent.raghunathan_tfae_punit`: Raghunathan's equivalence on `PUnit`.
* `PaperLib.GroupTheory.Nilpotent.instIsFiniteDimRealLieGroupMultiplicativePi`,
  `PaperLib.GroupTheory.Nilpotent.intSubgroupPi_def`,
  `PaperLib.GroupTheory.Nilpotent.mem_intSubgroupPi_iff`,
  `PaperLib.GroupTheory.Nilpotent.isUniformLattice_intSubgroupPi`,
  `PaperLib.GroupTheory.Nilpotent.isLattice_intSubgroupPi`,
  `PaperLib.GroupTheory.Nilpotent.isUnipotentZariskiDense_intSubgroupPi`,
  `PaperLib.GroupTheory.Nilpotent.noProperConnected_intSubgroupPi`,
  `PaperLib.GroupTheory.Nilpotent.raghunathan_tfae_multiplicative_pi`,
  `PaperLib.GroupTheory.Nilpotent.raghunathan_witness_multiplicative_real`: Euclidean Lie-group
  structure, integer-lattice properties, and base-case equivalences.
* `PaperLib.GroupTheory.Nilpotent.circle_bot_isLattice_and_not_noProperConnected`,
  `PaperLib.GroupTheory.Nilpotent.rat_multiplicativeReal_isCocompact_and_not_isLattice`:
  hypothesis-sharpness counterexamples on `Circle` and `ℚ ≤ Multiplicative ℝ`.

## References

* A. I. Mal'cev, *On a class of homogeneous spaces*, Izv. Akad. Nauk SSSR Ser. Mat. **13**
  (1949), 9–32.
* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **68**, Springer-Verlag, Berlin–New York, 1972, Ch. II.
* [N. Bourbaki, *Lie groups and Lie algebras. Chapters 1--3*][bourbaki1975] (1998), Springer-Verlag,
  Berlin, Ch. II–III, ISBN 3-540-64242-0, MR1728312.
* [N. Bourbaki, *Topologie Générale. Chapitres 5 à 10*][bourbaki1974] (2007), Springer Berlin,
  Heidelberg, Ch. VII, doi:10.1007/978-3-540-34486-5, ISBN 978-3-540-34399-8.
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups* (2012), Springer Monographs in
  Mathematics, Springer, New York, Ch. 9 & Ch. 11, MR3025417.

## Tags

unipotent Zariski density, upper-unitriangular group, lattice, nilpotent Lie group,
Raghunathan equivalence
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Manifold Pointwise

namespace PaperLib

/-! ### 1. Upper-unitriangular coordinate evaluation -/

namespace UpperUnitriangularGroup

/-- Evaluate a polynomial in the upper-unitriangular coordinate ring `CoordinateRing R (Fin n)`
at an element `g : upperUnitriangularGroup (Fin n) R`. -/
noncomputable def evalCoord {R : Type*} [CommRing R] {n : ℕ}
    (g : TauCeti.upperUnitriangularGroup (Fin n) R)
    (f : TauCeti.UpperUnitriangular.CoordinateRing R (Fin n)) : R :=
  MvPolynomial.eval
    (fun ij : TauCeti.UpperUnitriangular.Index (Fin n) ↦
      ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ij.1.1 ij.1.2)
    f

/-- Definitional unfolding of `PaperLib.UpperUnitriangularGroup.evalCoord`. -/
theorem evalCoord_def {R : Type*} [CommRing R] {n : ℕ}
    (g : TauCeti.upperUnitriangularGroup (Fin n) R)
    (f : TauCeti.UpperUnitriangular.CoordinateRing R (Fin n)) :
    evalCoord g f = MvPolynomial.eval
      (fun ij : TauCeti.UpperUnitriangular.Index (Fin n) ↦
        ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ij.1.1 ij.1.2)
      f := by
  rw [evalCoord]

section EvalSimp

variable {R : Type*} [CommRing R] {n : ℕ}
  (g : TauCeti.upperUnitriangularGroup (Fin n) R)

/-- Evaluating a constant coordinate polynomial yields the constant. -/
@[simp, grind =]
theorem evalCoord_C (c : R) : evalCoord g (MvPolynomial.C c) = c := by
  rw [evalCoord_def, MvPolynomial.eval_C]

/-- Evaluating a coordinate indeterminate yields the corresponding strict-upper matrix entry. -/
@[simp, grind =]
theorem evalCoord_X (ij : TauCeti.UpperUnitriangular.Index (Fin n)) :
    evalCoord g (MvPolynomial.X ij) =
      ((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ij.1.1 ij.1.2 := by
  rw [evalCoord_def, MvPolynomial.eval_X]

/-- Coordinate evaluation is additive. -/
@[simp, grind =]
theorem evalCoord_add (f₁ f₂ : TauCeti.UpperUnitriangular.CoordinateRing R (Fin n)) :
    evalCoord g (f₁ + f₂) = evalCoord g f₁ + evalCoord g f₂ := by
  rw [evalCoord_def, evalCoord_def, evalCoord_def, map_add]

/-- Coordinate evaluation is multiplicative. -/
@[simp, grind =]
theorem evalCoord_mul (f₁ f₂ : TauCeti.UpperUnitriangular.CoordinateRing R (Fin n)) :
    evalCoord g (f₁ * f₂) = evalCoord g f₁ * evalCoord g f₂ := by
  rw [evalCoord_def, evalCoord_def, evalCoord_def, map_mul]

/-- Coordinate evaluation maps `0` to `0`. -/
@[simp, grind =]
theorem evalCoord_zero : evalCoord g 0 = 0 := by rw [evalCoord_def, map_zero]

/-- Coordinate evaluation maps `1` to `1`. -/
@[simp, grind =]
theorem evalCoord_one : evalCoord g 1 = 1 := by rw [evalCoord_def, map_one]

/-- Coordinate evaluation preserves subtraction. -/
@[simp, grind =]
theorem evalCoord_sub (f₁ f₂ : TauCeti.UpperUnitriangular.CoordinateRing R (Fin n)) :
    evalCoord g (f₁ - f₂) = evalCoord g f₁ - evalCoord g f₂ := by
  rw [evalCoord_def, evalCoord_def, evalCoord_def, map_sub]

/-- Coordinate evaluation preserves negation. -/
@[simp, grind =]
theorem evalCoord_neg (f : TauCeti.UpperUnitriangular.CoordinateRing R (Fin n)) :
    evalCoord g (-f) = -evalCoord g f := by
  rw [evalCoord_def, evalCoord_def, map_neg]

/-- Coordinate evaluation preserves powers. -/
@[simp, grind =]
theorem evalCoord_pow (f : TauCeti.UpperUnitriangular.CoordinateRing R (Fin n)) (k : ℕ) :
    evalCoord g (f ^ k) = evalCoord g f ^ k := by
  rw [evalCoord_def, evalCoord_def, map_pow]

end EvalSimp

/-- Coordinate evaluation at a fixed polynomial `f` is continuous on `U_n(R)` when `R` is a
topological ring. -/
@[fun_prop]
theorem continuous_evalCoord {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] {n : ℕ}
    (f : TauCeti.UpperUnitriangular.CoordinateRing R (Fin n)) :
    Continuous fun g : TauCeti.upperUnitriangularGroup (Fin n) R ↦ evalCoord g f := by
  induction f using MvPolynomial.induction_on with
  | C c => simpa only [evalCoord_C] using continuous_const
  | add f₁ f₂ ih₁ ih₂ =>
    have heq : (fun g : TauCeti.upperUnitriangularGroup (Fin n) R ↦ evalCoord g (f₁ + f₂)) =
        fun g ↦ evalCoord g f₁ + evalCoord g f₂ :=
      funext fun g ↦ evalCoord_add g f₁ f₂
    rw [heq]
    exact ih₁.add ih₂
  | mul_X f₁ ij ih =>
    have heq : (fun g : TauCeti.upperUnitriangularGroup (Fin n) R ↦
        evalCoord g (f₁ * MvPolynomial.X ij)) =
        fun g ↦ evalCoord g f₁ *
          (((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) ij.1.1 ij.1.2) :=
      funext fun g ↦ by rw [evalCoord_mul, evalCoord_X]
    rw [heq]
    exact ih.mul ((continuous_id.matrix_elem ij.1.1 ij.1.2).comp
      (Units.continuous_val.comp continuous_subtype_val))

end UpperUnitriangularGroup

/-! ### 2. Unipotent Zariski density -/

namespace GroupTheory.Nilpotent

/-- A subgroup `Γ` of a topological group `G` is *unipotent Zariski dense* if for every `n : ℕ`,
every continuous homomorphism `ρ : G →* U_n(ℝ)`, and every regular function `f` on `U_n(ℝ)`,
vanishing of `f ∘ ρ` on `Γ` implies vanishing of `f ∘ ρ` on all of `G`. -/
def IsUnipotentZariskiDense {G : Type*} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) : Prop :=
  ∀ (n : ℕ) (ρ : G →* TauCeti.upperUnitriangularGroup (Fin n) ℝ), Continuous ρ →
    ∀ f : TauCeti.UpperUnitriangular.CoordinateRing ℝ (Fin n),
      (∀ γ ∈ Γ, UpperUnitriangularGroup.evalCoord (ρ γ) f = 0) →
        ∀ g : G, UpperUnitriangularGroup.evalCoord (ρ g) f = 0

/-- Definitional unfolding of `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense`. -/
theorem isUnipotentZariskiDense_def {G : Type*} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) :
    IsUnipotentZariskiDense Γ =
      (∀ (n : ℕ) (ρ : G →* TauCeti.upperUnitriangularGroup (Fin n) ℝ), Continuous ρ →
        ∀ f : TauCeti.UpperUnitriangular.CoordinateRing ℝ (Fin n),
          (∀ γ ∈ Γ, UpperUnitriangularGroup.evalCoord (ρ γ) f = 0) →
            ∀ g : G, UpperUnitriangularGroup.evalCoord (ρ g) f = 0) := by
  rw [IsUnipotentZariskiDense]

/-- Logical characterization of `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense`. -/
theorem isUnipotentZariskiDense_iff {G : Type*} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) :
    IsUnipotentZariskiDense Γ ↔
      ∀ (n : ℕ) (ρ : G →* TauCeti.upperUnitriangularGroup (Fin n) ℝ), Continuous ρ →
        ∀ f : TauCeti.UpperUnitriangular.CoordinateRing ℝ (Fin n),
          (∀ γ ∈ Γ, UpperUnitriangularGroup.evalCoord (ρ γ) f = 0) →
            ∀ g : G, UpperUnitriangularGroup.evalCoord (ρ g) f = 0 := by
  rw [isUnipotentZariskiDense_def]

/-- Transporting `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense` forward along a
`ContinuousMulEquiv`. -/
theorem IsUnipotentZariskiDense.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {Γ : Subgroup G} (hΓ : IsUnipotentZariskiDense Γ)
    (e : G ≃ₜ* H) : IsUnipotentZariskiDense (Γ.map e.toMonoidHom) := by
  rw [isUnipotentZariskiDense_iff] at hΓ ⊢
  intro n ρ hρ f hf h
  have hev := hΓ n (ρ.comp e.toMonoidHom) (hρ.comp e.continuous) f
    (fun γ hγ ↦ hf (e γ) ⟨γ, hγ, rfl⟩) (e.symm h)
  change UpperUnitriangularGroup.evalCoord (ρ (e (e.symm h))) f = 0 at hev
  rwa [e.apply_symm_apply] at hev

/-- Invariance of `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense` under continuous
multiplicative equivalences. -/
theorem isUnipotentZariskiDense_congr {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (Γ : Subgroup G) :
    IsUnipotentZariskiDense (Γ.map e.toMonoidHom) ↔ IsUnipotentZariskiDense Γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_continuousMulEquiv e⟩
  have hmap : (Γ.map e.toMonoidHom).map e.symm.toMonoidHom = Γ := by
    ext x
    simp only [Subgroup.mem_map]
    refine ⟨?_, fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
    rintro ⟨y, ⟨z, hz, rfl⟩, hxz⟩
    rw [← hxz]
    change e.symm (e z) ∈ Γ
    rwa [e.symm_apply_apply]
  exact hmap ▸ h.of_continuousMulEquiv e.symm

/-- Upward monotonicity of `PaperLib.GroupTheory.Nilpotent.IsUnipotentZariskiDense`. -/
theorem IsUnipotentZariskiDense.mono {G : Type*} [Group G] [TopologicalSpace G]
    {Γ Δ : Subgroup G} (hΓΔ : Γ ≤ Δ) (hΓ : IsUnipotentZariskiDense Γ) :
    IsUnipotentZariskiDense Δ := by
  rw [isUnipotentZariskiDense_iff] at hΓ ⊢
  exact fun n ρ hρ f hf g ↦ hΓ n ρ hρ f (fun γ hγ ↦ hf γ (hΓΔ hγ)) g

/-- The whole ambient group `⊤ : Subgroup G` is always unipotent Zariski dense. -/
theorem IsUnipotentZariskiDense.top (G : Type*) [Group G] [TopologicalSpace G] :
    IsUnipotentZariskiDense (⊤ : Subgroup G) := by
  rw [isUnipotentZariskiDense_iff]
  exact fun _ _ _ _ hf g ↦ hf g (Subgroup.mem_top g)

/-- Every topologically dense subgroup of a topological group is unipotent Zariski dense. -/
theorem IsUnipotentZariskiDense.of_dense {G : Type*} [Group G] [TopologicalSpace G]
    {Γ : Subgroup G} (hΓ : Dense (Γ : Set G)) : IsUnipotentZariskiDense Γ := by
  rw [isUnipotentZariskiDense_iff]
  intro n ρ hρ f hf g
  have hclosed : IsClosed {x : G | UpperUnitriangularGroup.evalCoord (ρ x) f = 0} :=
    isClosed_singleton.preimage ((UpperUnitriangularGroup.continuous_evalCoord f).comp hρ)
  exact (hΓ.closure_eq ▸ hclosed.closure_subset_iff.mpr fun γ hγ ↦ hf γ hγ) (Set.mem_univ g)

/-! ### 3. Base case on `PUnit` -/

/-- **Raghunathan's equivalence on `PUnit`.** On the trivial one-point group, all four conditions
hold unconditionally for every Haar measure `μ` and every subgroup `Γ`. -/
theorem raghunathan_tfae_punit (μ : MeasureTheory.Measure PUnit) [μ.IsHaarMeasure]
    (Γ : Subgroup PUnit) :
    List.TFAE
      [Γ.IsLattice μ,
       IsUnipotentZariskiDense Γ,
       (∀ H : Subgroup PUnit, IsClosed (H : Set PUnit) → IsConnected (H : Set PUnit) →
         Γ ≤ H → H = ⊤),
       Γ.IsUniformLattice] := by
  have h1 : Γ.IsLattice μ := by
    rw [Subgroup.isLattice_iff, MeasureTheory.covolume_of_subsingleton μ]
    exact ⟨inferInstance, inferInstance, isCompact_univ.measure_lt_top⟩
  have h2 : IsUnipotentZariskiDense Γ := by
    rw [isUnipotentZariskiDense_iff]
    intro n ρ _ f hf g
    exact hf g (Subsingleton.elim g 1 ▸ Γ.one_mem)
  have h3 : ∀ H : Subgroup PUnit, IsClosed (H : Set PUnit) → IsConnected (H : Set PUnit) →
      Γ ≤ H → H = ⊤ := fun H _ _ _ ↦ eq_top_iff.mpr fun x _ ↦
    Subsingleton.elim x 1 ▸ H.one_mem
  have h4 : Γ.IsUniformLattice := by
    rw [Subgroup.isUniformLattice_iff]
    exact ⟨inferInstance, inferInstance⟩
  tfae_have 1 ↔ 2 := iff_of_true h1 h2
  tfae_have 1 ↔ 3 := iff_of_true h1 h3
  tfae_have 1 ↔ 4 := iff_of_true h1 h4
  tfae_finish

/-! ### 4. Lie structure and lattice equivalence on `Multiplicative (Fin d → ℝ)` and `ℝ` -/

private def mulPiHomeomorphEuclidean (d : ℕ) :
    Multiplicative (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (Multiplicative.toAdd x)
  invFun y := Multiplicative.ofAdd y.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_toAdd
  continuous_invFun := continuous_ofAdd.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))

/-- `Multiplicative (Fin d → ℝ)` is a Hausdorff finite-dimensional smooth real Lie group. -/
theorem instIsFiniteDimRealLieGroupMultiplicativePi (d : ℕ) :
    TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative (Fin d → ℝ)) := by
  let e := mulPiHomeomorphEuclidean d
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) (Multiplicative (Fin d → ℝ)) :=
    e.pullbackChartedSpace
  let _ := e.pullback_isManifold (𝓡 d) ∞
  let φ := e.pullbackDiffeomorph (𝓡 d) ∞
  have hmul : ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞
      (fun p : Multiplicative (Fin d → ℝ) × Multiplicative (Fin d → ℝ) ↦ p.1 * p.2) := by
    have heq : (fun p : Multiplicative (Fin d → ℝ) × Multiplicative (Fin d → ℝ) ↦ p.1 * p.2) =
        fun p ↦ φ.symm (φ p.1 + φ p.2) := by
      ext p i
      simp only [φ, Homeomorph.coe_pullbackDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm]
      rfl
    rw [heq]
    exact φ.symm.contMDiff.comp ((φ.contMDiff.comp contMDiff_fst).add
      (φ.contMDiff.comp contMDiff_snd))
  have hinv : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun x : Multiplicative (Fin d → ℝ) ↦ x⁻¹) := by
    have heq : (fun x : Multiplicative (Fin d → ℝ) ↦ x⁻¹) = fun x ↦ φ.symm (-φ x) := by
      ext x i
      simp only [φ, Homeomorph.coe_pullbackDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm]
      rfl
    rw [heq]
    exact φ.symm.contMDiff.comp φ.contMDiff.neg
  have hlie : TopologicalGroup.HasSmoothRealLieStructure d (Multiplicative (Fin d → ℝ))
      e.pullbackChartedSpace :=
    { ‹IsManifold (𝓡 d) ∞ (Multiplicative (Fin d → ℝ))› with
      contMDiff_mul := hmul
      contMDiff_inv := hinv }
  exact ⟨inferInstance, d, e.pullbackChartedSpace, hlie⟩

/-- The standard integer lattice `ℤ^d` inside `Multiplicative (Fin d → ℝ)`, generated by the
standard basis vectors. -/
def intSubgroupPi (d : ℕ) : Subgroup (Multiplicative (Fin d → ℝ)) :=
  Subgroup.closure (Set.range fun i : Fin d ↦ Multiplicative.ofAdd (Pi.single i (1 : ℝ)))

/-- Definitional unfolding of `PaperLib.GroupTheory.Nilpotent.intSubgroupPi`. -/
theorem intSubgroupPi_def (d : ℕ) :
    intSubgroupPi d =
      Subgroup.closure (Set.range fun i : Fin d ↦ Multiplicative.ofAdd (Pi.single i (1 : ℝ))) := by
  rw [intSubgroupPi]

/-- Membership in `PaperLib.GroupTheory.Nilpotent.intSubgroupPi d` holds iff every coordinate is
an integer. -/
theorem mem_intSubgroupPi_iff {d : ℕ} {x : Multiplicative (Fin d → ℝ)} :
    x ∈ intSubgroupPi d ↔ ∀ i : Fin d, ∃ m : ℤ, Multiplicative.toAdd x i = m := by
  let S : Subgroup (Multiplicative (Fin d → ℝ)) :=
    { carrier := {y | ∀ i : Fin d, ∃ m : ℤ, Multiplicative.toAdd y i = m}
      one_mem' := fun _ ↦ ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ha hb i
        obtain ⟨m, hm⟩ := ha i
        obtain ⟨n, hn⟩ := hb i
        exact ⟨m + n, by rw [toAdd_mul, Pi.add_apply, hm, hn, Int.cast_add]⟩
      inv_mem' := by
        rintro a ha i
        obtain ⟨m, hm⟩ := ha i
        exact ⟨-m, by rw [toAdd_inv, Pi.neg_apply, hm, Int.cast_neg]⟩ }
  constructor
  · intro hx
    have hle : intSubgroupPi d ≤ S := by
      rw [intSubgroupPi_def, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩ j
      by_cases hij : j = i
      · subst hij
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.single_eq_of_ne hij]⟩
    exact hle hx
  · intro hx
    choose m hm using hx
    have hprod : x = ∏ i : Fin d, (Multiplicative.ofAdd (Pi.single i (1 : ℝ))) ^ (m i) := by
      apply Multiplicative.toAdd.injective
      ext j
      simp [Pi.single_apply, hm]
    rw [hprod]
    exact Subgroup.prod_mem _ fun i _ ↦
      Subgroup.zpow_mem (intSubgroupPi d) (Subgroup.subset_closure ⟨i, rfl⟩) (m i)

/-- The standard integer subgroup `PaperLib.GroupTheory.Nilpotent.intSubgroupPi d` is a uniform
lattice in `Multiplicative (Fin d → ℝ)`. -/
theorem isUniformLattice_intSubgroupPi (d : ℕ) :
    (intSubgroupPi d).IsUniformLattice := by
  have hdisc : DiscreteTopology (intSubgroupPi d) := by
    let U : Set (Multiplicative (Fin d → ℝ)) :=
      Multiplicative.toAdd ⁻¹' (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2))
    have hsing : ({(1 : intSubgroupPi d)} : Set (intSubgroupPi d)) = Subtype.val ⁻¹' U := by
      ext ⟨x, hx⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Subtype.ext_iff, Subgroup.coe_one, U,
        Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies]
      refine ⟨fun h ↦ by subst h; intro _; norm_num, fun h ↦ ?_⟩
      apply Multiplicative.toAdd.injective
      ext i
      obtain ⟨m, hm⟩ := (mem_intSubgroupPi_iff.mp hx) i
      have hmi := hm ▸ h i
      have hlt1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hmi.1] : (-1 : ℝ) < m)
      have hlt2 : m < (1 : ℤ) := by exact_mod_cast (by linarith [hmi.2] : (m : ℝ) < 1)
      have hm0 : m = 0 := by omega
      simp [hm, hm0]
    exact discreteTopology_of_isOpen_singleton_one <| hsing ▸
      ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
        continuous_toAdd).preimage continuous_subtype_val
  have hcomp : (intSubgroupPi d).IsCocompact := by
    let K : Set (Multiplicative (Fin d → ℝ)) :=
      Multiplicative.ofAdd '' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
    have hK_comp : IsCompact K :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).image continuous_ofAdd
    have hcov : ((intSubgroupPi d : Set (Multiplicative (Fin d → ℝ))) * K) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      refine ⟨Multiplicative.ofAdd fun i ↦ (⌊Multiplicative.toAdd x i⌋ : ℝ),
        mem_intSubgroupPi_iff.mpr fun i ↦ ⟨⌊Multiplicative.toAdd x i⌋, rfl⟩,
        Multiplicative.ofAdd fun i ↦ Int.fract (Multiplicative.toAdd x i),
        ⟨_, fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      ext i
      simp [Int.floor_add_fract]
    exact Subgroup.IsCocompact.of_isCompact_coe_mul_eq_univ hK_comp hcov
  exact { toIsCocompact := hcomp, discreteTopology := hdisc }

/-- The standard integer subgroup `PaperLib.GroupTheory.Nilpotent.intSubgroupPi d` is a lattice in
`Multiplicative (Fin d → ℝ)` for every locally finite left-invariant measure (in particular any
Haar measure, including Lebesgue product measure). -/
theorem isLattice_intSubgroupPi (d : ℕ)
    (μ : MeasureTheory.Measure (Multiplicative (Fin d → ℝ)))
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] :
    (intSubgroupPi d).IsLattice μ :=
  have := isUniformLattice_intSubgroupPi d
  Subgroup.IsUniformLattice.isLattice (intSubgroupPi d) μ

private lemma exp_smul_eq_sum_of_pow_eq_zero {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N ^ n = 0) (t : ℝ) :
    IsNilpotent.exp (t • N) =
      ∑ k ∈ Finset.range n, (t ^ k) • (((k.factorial : ℚ)⁻¹ : ℝ) • (N ^ k)) := by
  rw [IsNilpotent.exp_eq_sum (by rw [smul_pow, hN, smul_zero])]
  ext a b
  simp [Matrix.sum_apply, Matrix.smul_apply, smul_pow, Rat.smul_def, mul_left_comm]

private theorem continuousMonoidHom_upperUnitriangular_eq_exp {n : ℕ}
    (γ : Multiplicative ℝ →* TauCeti.upperUnitriangularGroup (Fin n) ℝ) (hγ : Continuous γ) :
    ∃ N : Matrix (Fin n) (Fin n) ℝ, N ^ n = 0 ∧
      ∀ t : ℝ, ((γ (Multiplicative.ofAdd t) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        IsNilpotent.exp (t • N) := by
  -- Step 1: Extract the nilpotent generator `N = log (γ 1)`
  let mat : TauCeti.upperUnitriangularGroup (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun u ↦ ((u : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  let N : Matrix (Fin n) (Fin n) ℝ := IsNilpotent.log (mat (γ (Multiplicative.ofAdd 1)))
  have h1_u : (mat (γ (Multiplicative.ofAdd 1))).IsUpperUnitriangular :=
    TauCeti.UpperUnitriangularGroup.isUpperUnitriangular _
  have hN_pow : N ^ n = 0 := by
    simpa only [Fintype.card_fin] using
      Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
        h1_u.isUpperTriangular.isUpperTriangular_log h1_u.log_apply_diag
  have hN_nil : _root_.IsNilpotent N := ⟨n, hN_pow⟩
  refine ⟨N, hN_pow, ?_⟩
  -- Step 2: Establish `γ(q) = exp (q • N)` for all `q : ℚ` via integer powers
  have hrat : ∀ q : ℚ, mat (γ (Multiplicative.ofAdd (q : ℝ))) = IsNilpotent.exp ((q : ℝ) • N) := by
    intro q
    let u : GL (Fin n) ℝ := γ (Multiplicative.ofAdd (q : ℝ))
    let u₁ : GL (Fin n) ℝ := γ (Multiplicative.ofAdd 1)
    have hq_pow : (Multiplicative.ofAdd (q : ℝ)) ^ q.den =
        (Multiplicative.ofAdd (1 : ℝ)) ^ q.num := by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul, zsmul_eq_mul, mul_one]
      rw [mul_comm]
      exact_mod_cast q.mul_den_eq_num
    have hu_pow : u ^ (q.den : ℤ) = u₁ ^ q.num := by
      simpa only [map_pow, map_zpow, Subgroup.coe_pow, Subgroup.coe_zpow, zpow_natCast] using
        congrArg (fun x ↦ (γ x : GL (Fin n) ℝ)) hq_pow
    have hu_nil : _root_.IsNilpotent ((u : Matrix (Fin n) (Fin n) ℝ) - 1) :=
      (TauCeti.UpperUnitriangularGroup.isUpperUnitriangular
        (γ (Multiplicative.ofAdd (q : ℝ)))).isNilpotent_sub_one
    have hexp_eq :
        IsNilpotent.exp ((q.den : ℤ) • IsNilpotent.log (u : Matrix (Fin n) (Fin n) ℝ)) =
          IsNilpotent.exp (q.num • N) := by
      have hL := Units.exp_zsmul_log u hu_nil (q.den : ℤ)
      have hR := Units.exp_zsmul_log u₁ h1_u.isNilpotent_sub_one q.num
      change IsNilpotent.exp ((q.den : ℤ) • IsNilpotent.log (u : Matrix (Fin n) (Fin n) ℝ)) =
          ((u ^ (q.den : ℤ) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) at hL
      change IsNilpotent.exp (q.num • N) =
          ((u₁ ^ q.num : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) at hR
      rw [hL, hR, hu_pow]
    have hnilL : _root_.IsNilpotent
        ((q.den : ℤ) • IsNilpotent.log (u : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact (IsNilpotent.isNilpotent_log hu_nil).smul _
    have hnilR : _root_.IsNilpotent (q.num • N) := by
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact hN_nil.smul _
    have hlog := congrArg IsNilpotent.log hexp_eq
    rw [IsNilpotent.log_exp hnilL, IsNilpotent.log_exp hnilR,
      ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at hlog
    have hlog_smul : IsNilpotent.log (u : Matrix (Fin n) (Fin n) ℝ) = (q : ℝ) • N := by
      have hinv := congrArg (fun M ↦ (q.den : ℝ)⁻¹ • M) hlog
      rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz), one_smul, smul_smul,
        ← div_eq_inv_mul, ← Rat.cast_def] at hinv
    calc
      mat (γ (Multiplicative.ofAdd (q : ℝ))) = (u : Matrix (Fin n) (Fin n) ℝ) := rfl
      _ = IsNilpotent.exp (IsNilpotent.log (u : Matrix (Fin n) (Fin n) ℝ)) :=
          (IsNilpotent.exp_log hu_nil).symm
      _ = IsNilpotent.exp ((q : ℝ) • N) := by rw [hlog_smul]
  -- Step 3: Extend from `ℚ` to `ℝ` by continuity of both sides
  have hcontL : Continuous fun t : ℝ ↦ mat (γ (Multiplicative.ofAdd t)) :=
    (Units.continuous_val.comp continuous_subtype_val).comp (hγ.comp continuous_ofAdd)
  have hcontR : Continuous fun t : ℝ ↦ IsNilpotent.exp (t • N) := by
    simp_rw [exp_smul_eq_sum_of_pow_eq_zero hN_pow]
    fun_prop
  exact fun t ↦ congrFun
    (hcontL.ext_on Rat.denseRange_cast hcontR (by rintro _ ⟨q, rfl⟩; exact hrat q)) t

/-- The standard integer lattice `PaperLib.GroupTheory.Nilpotent.intSubgroupPi d` is unipotent
Zariski dense in `Multiplicative (Fin d → ℝ)`. -/
theorem isUnipotentZariskiDense_intSubgroupPi (d : ℕ) :
    IsUnipotentZariskiDense (intSubgroupPi d) := by
  rw [isUnipotentZariskiDense_iff]
  intro n ρ hρ f hf g
  -- Step 1: Parameterize each 1-parameter coordinate restriction as `exp (t • N i)`
  have hcoord : ∀ i : Fin d, ∃ N : Matrix (Fin n) (Fin n) ℝ, N ^ n = 0 ∧
      ∀ t : ℝ, ((ρ (Multiplicative.ofAdd (Pi.single i t)) : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) = IsNilpotent.exp (t • N) := by
    intro i
    let γ : Multiplicative ℝ →* TauCeti.upperUnitriangularGroup (Fin n) ℝ :=
      { toFun := fun t ↦ ρ (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd t)))
        map_one' := by simp
        map_mul' := fun a b ↦ by
          simp only [toAdd_mul, Pi.single_add, ofAdd_add, map_mul] }
    have hγ_cont : Continuous γ := by
      have hsingle : Continuous fun t : Multiplicative ℝ ↦
          Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd t) : Fin d → ℝ) := by
        refine continuous_ofAdd.comp (continuous_pi fun j ↦ ?_)
        by_cases hij : j = i
        · subst hij
          simpa using (continuous_toAdd : Continuous (Multiplicative.toAdd : Multiplicative ℝ → ℝ))
        · simpa [Pi.single_eq_of_ne hij] using continuous_const
      exact hρ.comp hsingle
    exact continuousMonoidHom_upperUnitriangular_eq_exp γ hγ_cont
  choose N hN_pow hN_exp using hcoord
  -- Step 2: Assemble the polynomial matrix `E` over `ℝ[X₁, ..., X_d]` evaluating to `ρ x`
  let E_i : Fin d → Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) ℝ) := fun i ↦
    ∑ k ∈ Finset.range n,
      (MvPolynomial.X (R := ℝ) i ^ k) •
        ((((k.factorial : ℚ)⁻¹ : ℝ) • (N i ^ k)).map MvPolynomial.C)
  let E : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) ℝ) :=
    ((List.finRange d).map E_i).prod
  have hE_eval : ∀ x : Fin d → ℝ,
      ((MvPolynomial.eval x).mapMatrix E) =
        ((ρ (Multiplicative.ofAdd x) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    intro x
    have hx_prod : Multiplicative.ofAdd x =
        ((List.finRange d).map fun i ↦ Multiplicative.ofAdd (Pi.single i (x i))).prod := by
      rw [← Fin.prod_univ_def]
      apply Multiplicative.toAdd.injective
      ext j
      simp [Pi.single_apply]
    let toMat : TauCeti.upperUnitriangularGroup (Fin n) ℝ →* Matrix (Fin n) (Fin n) ℝ :=
      { toFun := fun u ↦ ((u : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hρx : ((ρ (Multiplicative.ofAdd x) : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        ((List.finRange d).map fun i ↦ IsNilpotent.exp (x i • N i)).prod := by
      change toMat (ρ (Multiplicative.ofAdd x)) = _
      rw [hx_prod, map_list_prod, map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun i _ ↦ hN_exp i (x i))
    have hE_i_eval : ∀ i : Fin d,
        (MvPolynomial.eval x).mapMatrix (E_i i) = IsNilpotent.exp (x i • N i) := fun i ↦ by
      rw [exp_smul_eq_sum_of_pow_eq_zero (hN_pow i)]
      ext a b
      simp [E_i, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply,
        Matrix.smul_apply]
    rw [hρx]
    change (MvPolynomial.eval x).mapMatrix.toMonoidHom E = _
    dsimp only [E]
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ ↦ hE_i_eval i)
  -- Step 3: Pull `f` back to `Q ∈ ℝ[X₁, ..., X_d]` and conclude vanishing via `funext_set`
  let Q : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C
      (fun ij : TauCeti.UpperUnitriangular.Index (Fin n) ↦ E ij.1.1 ij.1.2) f
  have hQ_eval : ∀ (f' : TauCeti.UpperUnitriangular.CoordinateRing ℝ (Fin n)) (x : Fin d → ℝ),
      MvPolynomial.eval x
        (MvPolynomial.eval₂ MvPolynomial.C
          (fun ij : TauCeti.UpperUnitriangular.Index (Fin n) ↦ E ij.1.1 ij.1.2) f') =
        UpperUnitriangularGroup.evalCoord (ρ (Multiplicative.ofAdd x)) f' := by
    intro f' x
    rw [UpperUnitriangularGroup.evalCoord_def]
    induction f' using MvPolynomial.induction_on with
    | C c => simp
    | add f₁ f₂ ih₁ ih₂ => simp only [MvPolynomial.eval₂_add, map_add, ih₁, ih₂]
    | mul_X f₁ ij ih =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval_X, ih]
      congr 1
      have hmem := congrFun (congrFun (hE_eval x) ij.1.1) ij.1.2
      simpa only [RingHom.mapMatrix_apply, Matrix.map_apply] using hmem
  have hQ_zero : Q = 0 :=
    MvPolynomial.funext_set (fun _ ↦ Set.range (Int.cast : ℤ → ℝ))
      (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) fun x hx ↦ by
        rw [hQ_eval f x]
        refine hf _ (mem_intSubgroupPi_iff.mpr fun i ↦ ?_)
        obtain ⟨m, hm⟩ := hx i (Set.mem_univ i)
        exact ⟨m, hm.symm⟩
  have hfinal := hQ_eval f (Multiplicative.toAdd g)
  change MvPolynomial.eval (Multiplicative.toAdd g) Q =
      UpperUnitriangularGroup.evalCoord (ρ g) f at hfinal
  rw [hQ_zero, map_zero] at hfinal
  exact hfinal.symm

private theorem smul_mem_of_isClosed_isConnected_addSubgroup {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : AddSubgroup E} (hH_closed : IsClosed (H : Set E))
    (hH_conn : IsConnected (H : Set E)) {v : E} (hv : v ∈ H) (t : ℝ) : t • v ∈ H := by
  -- Step 1: Form the maximal `ℝ`-subspace `V ⊆ H` and a complementary subspace `W`
  let V : Submodule ℝ E :=
    { carrier := {w : E | ∀ s : ℝ, s • w ∈ H}
      zero_mem' := fun _ ↦ by simp [H.zero_mem]
      add_mem' := fun {a b} ha hb s ↦ by simpa [smul_add] using H.add_mem (ha s) (hb s)
      smul_mem' := fun c {a} ha s ↦ by simpa [smul_smul] using ha (s * c) }
  have hVH : V.toAddSubgroup ≤ H := fun w hw ↦ by simpa using hw 1
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  have hW_closed : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
  -- Step 2: Show `0` is isolated in `H ∩ W` by unit-sphere compactness
  have hHW_isolated : ∃ r > 0, ∀ w ∈ H, w ∈ W → ‖w‖ < r → w = 0 := by
    by_contra! hnot
    choose w hwH hwW hw_norm hw_ne using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
    let u : ℕ → E := fun n ↦ (‖w n‖⁻¹) • w n
    have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne n))]
    obtain ⟨u₀, hu₀_mem, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : E) 1).tendsto_subseq hu_sphere
    have hu₀_W : u₀ ∈ W :=
      hW_closed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ W.smul_mem _ (hwW (φ k)))
    have hu₀_V : u₀ ∈ V := fun s ↦ by
      let m : ℕ → ℤ := fun k ↦ ⌊s / ‖w (φ k)‖⌋
      have hw_tendsto : Tendsto (fun k ↦ ‖w (φ k)‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun k ↦ (hw_norm (φ k)).le)
      have hcoeff_tendsto : Tendsto (fun k ↦ (m k : ℝ) * ‖w (φ k)‖) atTop (𝓝 s) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw_tendsto
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
        have hpos : 0 < ‖w (φ k)‖ := norm_pos_iff.mpr (hw_ne (φ k))
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (s / ‖w (φ k)‖))],
          by linarith [(le_div_iff₀ hpos).mp (Int.floor_le (s / ‖w (φ k)‖))]⟩
      have hlim_seq : Tendsto (fun k ↦ m k • w (φ k)) atTop (𝓝 (s • u₀)) := by
        have heq : (fun k ↦ m k • w (φ k)) = fun k ↦ ((m k : ℝ) * ‖w (φ k)‖) • u (φ k) := by
          ext k
          rw [← Int.cast_smul_eq_zsmul ℝ]
          dsimp only [u]
          rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hw_ne (φ k))), mul_one]
        rw [heq]
        exact hcoeff_tendsto.smul hφ_lim
      exact hH_closed.mem_of_tendsto hlim_seq
        (Eventually.of_forall fun k ↦ H.zsmul_mem (hwH (φ k)) (m k))
    have hu₀_zero : u₀ = 0 :=
      (Submodule.mem_bot ℝ).mp (hVW.disjoint.eq_bot ▸ (⟨hu₀_V, hu₀_W⟩ : u₀ ∈ V ⊓ W))
    rw [Metric.mem_sphere, dist_zero_right, hu₀_zero, norm_zero] at hu₀_mem
    norm_num at hu₀_mem
  -- Step 3: Project `H` onto `W` and use connectedness to force `H ⊆ V`
  obtain ⟨r, hr_pos, hr_iso⟩ := hHW_isolated
  let pW : E →L[ℝ] W :=
    { toLinearMap := W.projectionOnto V hVW.symm
      cont := (W.projectionOnto V hVW.symm).continuous_of_finiteDimensional }
  let HW : AddSubgroup W := H.comap W.subtype.toAddMonoidHom
  have hpW_img : pW '' (H : Set E) = (HW : Set W) := by
    ext w
    refine ⟨?_, fun hwH ↦ ⟨(w : E), hwH, Submodule.projectionOnto_apply_left hVW.symm w⟩⟩
    rintro ⟨h, hhH, rfl⟩
    have hdiff : (pW h : E) = h - V.projection W hVW h :=
      eq_sub_of_add_eq' (Submodule.projection_add_projection_eq_self hVW h)
    change (pW h : E) ∈ H
    rw [hdiff]
    exact H.sub_mem hhH (hVH (Submodule.projection_apply_mem hVW h))
  have himg_conn : IsConnected (HW : Set W) := hpW_img ▸ hH_conn.image pW pW.continuous.continuousOn
  have h0_open : IsOpen ({(0 : HW)} : Set HW) := by
    have hpre : ({(0 : HW)} : Set HW) =
        (Subtype.val : HW → W) ⁻¹' ((Subtype.val : W → E) ⁻¹' Metric.ball (0 : E) r) := by
      ext ⟨w, hw⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        Subtype.ext_iff, AddSubgroup.coe_zero]
      exact ⟨fun h ↦ by simp [h, hr_pos], fun h ↦ hr_iso (w : E) hw w.2 h⟩
    rw [hpre]
    exact (Metric.isOpen_ball.preimage continuous_subtype_val).preimage continuous_subtype_val
  have _ : PreconnectedSpace HW := Subtype.preconnectedSpace himg_conn.isPreconnected
  have h0_univ : ({(0 : HW)} : Set HW) = Set.univ := by
    rcases isClopen_iff.mp ⟨isClosed_singleton, h0_open⟩ with hemp | huniv
    · exact False.elim (Set.notMem_empty (0 : HW) (hemp ▸ Set.mem_singleton 0))
    · exact huniv
  have hv_pW : pW v = 0 := by
    have hmem : (⟨pW v, by
        change pW v ∈ (HW : Set W); rw [← hpW_img]; exact ⟨v, hv, rfl⟩⟩ : HW) ∈ Set.univ :=
      Set.mem_univ _
    rw [← h0_univ, Set.mem_singleton_iff, Subtype.ext_iff] at hmem
    exact hmem
  exact (Submodule.projectionOnto_apply_eq_zero_iff hVW.symm).mp hv_pW t

/-- Every closed connected subgroup of `Multiplicative (Fin d → ℝ)` containing
`PaperLib.GroupTheory.Nilpotent.intSubgroupPi d` is the whole group `⊤`. -/
theorem noProperConnected_intSubgroupPi (d : ℕ) :
    ∀ H : Subgroup (Multiplicative (Fin d → ℝ)),
      IsClosed (H : Set (Multiplicative (Fin d → ℝ))) →
      IsConnected (H : Set (Multiplicative (Fin d → ℝ))) →
      intSubgroupPi d ≤ H → H = ⊤ := fun H hH_closed hH_conn hle ↦ by
  rw [eq_top_iff]
  intro x _
  let H_add : AddSubgroup (Fin d → ℝ) := (AddSubgroup.toSubgroup (A := Fin d → ℝ)).symm H
  have hsum : Multiplicative.toAdd x =
      ∑ i : Fin d, (Multiplicative.toAdd x i) • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  change Multiplicative.toAdd x ∈ H_add
  rw [hsum]
  exact H_add.sum_mem fun i _ ↦
    smul_mem_of_isClosed_isConnected_addSubgroup hH_closed hH_conn
      (hle (Subgroup.subset_closure ⟨i, rfl⟩)) (Multiplicative.toAdd x i)

/-- **Raghunathan's equivalence on `Multiplicative (Fin d → ℝ)` for `ℤ^d`.** All four conditions
hold unconditionally for `PaperLib.GroupTheory.Nilpotent.intSubgroupPi d` under any Haar
measure `μ`. -/
theorem raghunathan_tfae_multiplicative_pi (d : ℕ)
    (μ : MeasureTheory.Measure (Multiplicative (Fin d → ℝ))) [μ.IsHaarMeasure] :
    List.TFAE
      [(intSubgroupPi d).IsLattice μ,
       IsUnipotentZariskiDense (intSubgroupPi d),
       (∀ H : Subgroup (Multiplicative (Fin d → ℝ)),
         IsClosed (H : Set (Multiplicative (Fin d → ℝ))) →
         IsConnected (H : Set (Multiplicative (Fin d → ℝ))) →
         intSubgroupPi d ≤ H → H = ⊤),
       (intSubgroupPi d).IsUniformLattice] := by
  have h1 : (intSubgroupPi d).IsLattice μ := isLattice_intSubgroupPi d μ
  have h2 : IsUnipotentZariskiDense (intSubgroupPi d) := isUnipotentZariskiDense_intSubgroupPi d
  have h3 := noProperConnected_intSubgroupPi d
  have h4 : (intSubgroupPi d).IsUniformLattice := isUniformLattice_intSubgroupPi d
  tfae_have 1 ↔ 2 := iff_of_true h1 h2
  tfae_have 1 ↔ 3 := iff_of_true h1 h3
  tfae_have 1 ↔ 4 := iff_of_true h1 h4
  tfae_finish

private def mulRealContinuousMulEquivFinOne :
    Multiplicative ℝ ≃ₜ* Multiplicative (Fin 1 → ℝ) where
  toFun x := Multiplicative.ofAdd (fun _ : Fin 1 ↦ Multiplicative.toAdd x)
  invFun y := Multiplicative.ofAdd (Multiplicative.toAdd y 0)
  left_inv _ := rfl
  right_inv y := by
    apply Multiplicative.toAdd.injective
    ext i
    rw [Fin.eq_zero i]
    rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_ofAdd.comp (continuous_pi fun _ ↦ continuous_toAdd)
  continuous_invFun := continuous_ofAdd.comp ((continuous_apply 0).comp continuous_toAdd)

private theorem map_zmultiples_one_eq_intSubgroupPi_one :
    (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup.map mulRealContinuousMulEquivFinOne.toMonoidHom =
      intSubgroupPi 1 := by
  ext y
  rw [Subgroup.mem_map, mem_intSubgroupPi_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hx' : Multiplicative.toAdd x ∈ AddSubgroup.zmultiples (1 : ℝ) := hx
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx'
    refine ⟨m, ?_⟩
    change Multiplicative.toAdd x = (m : ℝ)
    rw [← hm, zsmul_one]
  · intro hy
    obtain ⟨m, hm⟩ := hy 0
    refine ⟨Multiplicative.ofAdd (m : ℝ), ?_, ?_⟩
    · change (m : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ)
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, zsmul_one m⟩
    · apply Multiplicative.toAdd.injective
      ext i
      rw [Fin.eq_zero i]
      exact hm.symm

private theorem isFiniteDimRealLieGroup_multiplicative_real :
    TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative ℝ) :=
  (instIsFiniteDimRealLieGroupMultiplicativePi 1).of_continuousMulEquiv
    mulRealContinuousMulEquivFinOne

private theorem simplyConnectedSpace_multiplicative_real :
    SimplyConnectedSpace (Multiplicative ℝ) :=
  (⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩ :
    Multiplicative ℝ ≃ₜ ℝ).toHomotopyEquiv.simplyConnectedSpace

/-- **Concrete `d = 1` equivalence on `Multiplicative ℝ` with `ℤ`.** The ambient group
`Multiplicative ℝ` is a nontrivial simply connected nilpotent finite-dimensional real Lie group,
and `(AddSubgroup.zmultiples (1 : ℝ)).toSubgroup` satisfies all four properties in Raghunathan's
equivalence for Lebesgue measure `(volume : Measure ℝ)`. -/
theorem raghunathan_witness_multiplicative_real :
    let Γ : Subgroup (Multiplicative ℝ) := (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup
    let μ : MeasureTheory.Measure (Multiplicative ℝ) := (volume : MeasureTheory.Measure ℝ)
    Nontrivial (Multiplicative ℝ) ∧
      TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative ℝ) ∧
      SimplyConnectedSpace (Multiplicative ℝ) ∧
      Group.IsNilpotent (Multiplicative ℝ) ∧
      Γ.IsLattice μ ∧
      IsUnipotentZariskiDense Γ ∧
      (∀ H : Subgroup (Multiplicative ℝ),
        IsClosed (H : Set (Multiplicative ℝ)) →
        IsConnected (H : Set (Multiplicative ℝ)) →
        Γ ≤ H → H = ⊤) ∧
      Γ.IsUniformLattice ∧
      List.TFAE
        [Γ.IsLattice μ,
         IsUnipotentZariskiDense Γ,
         (∀ H : Subgroup (Multiplicative ℝ),
           IsClosed (H : Set (Multiplicative ℝ)) →
           IsConnected (H : Set (Multiplicative ℝ)) →
           Γ ≤ H → H = ⊤),
         Γ.IsUniformLattice] := by
  dsimp only
  let Γ : Subgroup (Multiplicative ℝ) := (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup
  let μ : MeasureTheory.Measure (Multiplicative ℝ) := (volume : MeasureTheory.Measure ℝ)
  let e := mulRealContinuousMulEquivFinOne
  have huni : Γ.IsUniformLattice := by
    rw [← Subgroup.isUniformLattice_map_continuousMulEquiv_iff e,
      map_zmultiples_one_eq_intSubgroupPi_one]
    exact isUniformLattice_intSubgroupPi 1
  have hlat : Γ.IsLattice μ := Subgroup.IsUniformLattice.isLattice Γ μ
  have hzar : IsUnipotentZariskiDense Γ := by
    rw [← isUnipotentZariskiDense_congr e Γ, map_zmultiples_one_eq_intSubgroupPi_one]
    exact isUnipotentZariskiDense_intSubgroupPi 1
  have hnop : ∀ H : Subgroup (Multiplicative ℝ),
      IsClosed (H : Set (Multiplicative ℝ)) → IsConnected (H : Set (Multiplicative ℝ)) →
      Γ ≤ H → H = ⊤ := fun H hH_closed hH_conn hΓH ↦ by
    have hmap_eq : H.map e.toMonoidHom = ⊤ :=
      noProperConnected_intSubgroupPi 1 _
        (e.toHomeomorph.isClosed_image.mpr hH_closed)
        (hH_conn.image e e.continuous.continuousOn)
        (map_zmultiples_one_eq_intSubgroupPi_one ▸ Subgroup.map_mono hΓH)
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hyx⟩ : e x ∈ H.map e.toMonoidHom := hmap_eq ▸ Subgroup.mem_top (e x)
    exact e.injective hyx ▸ hy
  refine ⟨inferInstance, isFiniteDimRealLieGroup_multiplicative_real,
    simplyConnectedSpace_multiplicative_real, inferInstance, hlat, hzar, hnop, huni, ?_⟩
  tfae_have 1 ↔ 2 := iff_of_true hlat hzar
  tfae_have 1 ↔ 3 := iff_of_true hlat hnop
  tfae_have 1 ↔ 4 := iff_of_true hlat huni
  tfae_finish

/-! ### 5. Hypothesis-sharpness counterexamples -/

private theorem eq_one_of_pow_eq_one_upperUnitriangular {n : ℕ}
    {g : TauCeti.upperUnitriangularGroup (Fin n) ℝ} {m : ℕ} (hm : 1 ≤ m) (hg : g ^ m = 1) :
    g = 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := ((g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have hM_nil : _root_.IsNilpotent (M - 1) :=
    (TauCeti.UpperUnitriangularGroup.isUpperUnitriangular g).isNilpotent_sub_one
  have hM_pow : ((g : GL (Fin n) ℝ) ^ (m : ℤ) : GL (Fin n) ℝ) = 1 := by
    rw [zpow_natCast, ← Subgroup.coe_pow, hg, Subgroup.coe_one]
  have hexp : IsNilpotent.exp ((m : ℤ) • IsNilpotent.log M) =
      IsNilpotent.exp (0 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Units.exp_zsmul_log (g : GL (Fin n) ℝ) hM_nil (m : ℤ), hM_pow, Units.val_one,
      IsNilpotent.exp_zero]
  have hnil_m : _root_.IsNilpotent ((m : ℤ) • IsNilpotent.log M) := by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact (IsNilpotent.isNilpotent_log hM_nil).smul _
  have hlog := congrArg IsNilpotent.log hexp
  rw [IsNilpotent.log_exp hnil_m, IsNilpotent.log_exp _root_.IsNilpotent.zero,
    ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at hlog
  have hlog0 : IsNilpotent.log M = 0 := by
    have hinv := congrArg (fun A ↦ (m : ℝ)⁻¹ • A) hlog
    simpa [smul_smul, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)] using hinv
  have hM1 : M = 1 := by rw [← IsNilpotent.exp_log hM_nil, hlog0, IsNilpotent.exp_zero]
  exact Subtype.ext (Units.ext hM1)

private theorem dense_torsion_circle :
    Dense {z : Circle | ∃ m : ℕ, 1 ≤ m ∧ z ^ m = 1} := by
  let e : ℝ → Circle := fun t ↦ Circle.exp (2 * Real.pi * t)
  have he_surj : Function.Surjective e := fun z ↦ ⟨Complex.arg z / (2 * Real.pi), by
    dsimp only [e]
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Circle.exp_arg]⟩
  have hdense : Dense (Set.range fun q : ℚ ↦ e (q : ℝ)) := by
    change Dense (Set.range (e ∘ (Rat.cast : ℚ → ℝ)))
    rw [Set.range_comp]
    exact he_surj.denseRange.dense_image (Circle.exp.continuous.comp (continuous_const_mul _))
      Rat.denseRange_cast
  refine hdense.mono ?_
  rintro _ ⟨q, rfl⟩
  refine ⟨q.den, q.den_pos, ?_⟩
  apply Circle.ext
  rw [Circle.coe_pow, Circle.coe_exp, ← Complex.exp_nat_mul, Circle.coe_one]
  have hmul : (q.den : ℂ) * (↑(2 * Real.pi * (q : ℝ)) * Complex.I) =
      (q.num : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    have hq : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
      rw [mul_comm]
      exact_mod_cast q.mul_den_eq_num
    have hqc : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by exact_mod_cast hq
    calc
      (q.den : ℂ) * (2 * ↑Real.pi * (q : ℂ) * Complex.I)
          = ((q.den : ℂ) * (q : ℂ)) * (2 * ↑Real.pi * Complex.I) := by ring
      _ = (q.num : ℂ) * (2 * ↑Real.pi * Complex.I) := by rw [hqc]
  rw [hmul, Complex.exp_int_mul_two_pi_mul_I]

/-- **Sharpness counterexample for simple connectedness (`Circle`).** The compact connected
abelian Lie group `Circle` satisfies `TopologicalGroup.IsFiniteDimRealLieGroup` and
`Group.IsNilpotent`, failing only `SimplyConnectedSpace`. Its trivial subgroup `⊥` is discrete,
a lattice for every Haar measure, unipotent Zariski dense, and a uniform lattice, yet fails the
no-proper-closed-connected-supergroup condition (witnessed by `H = ⊥`). -/
theorem circle_bot_isLattice_and_not_noProperConnected :
    TopologicalGroup.IsFiniteDimRealLieGroup Circle ∧
      Group.IsNilpotent Circle ∧
      ¬ SimplyConnectedSpace Circle ∧
      DiscreteTopology (⊥ : Subgroup Circle) ∧
      (∀ (μ : MeasureTheory.Measure Circle) [μ.IsHaarMeasure],
        (⊥ : Subgroup Circle).IsLattice μ) ∧
      IsUnipotentZariskiDense (⊥ : Subgroup Circle) ∧
      (⊥ : Subgroup Circle).IsUniformLattice ∧
      ¬ (∀ H : Subgroup Circle,
        IsClosed (H : Set Circle) → IsConnected (H : Set Circle) →
        (⊥ : Subgroup Circle) ≤ H → H = ⊤) := by
  refine ⟨TopologicalGroup.isFiniteDimRealLieGroup_circle, inferInstance,
    Circle.not_simplyConnectedSpace, inferInstance,
    fun μ _ ↦ (Subgroup.isLattice_bot_iff μ).mpr isCompact_univ.measure_lt_top, ?_, inferInstance,
    ?_⟩
  · rw [isUnipotentZariskiDense_iff]
    intro n ρ hρ f hf z
    have htor : ∀ w ∈ {w : Circle | ∃ m : ℕ, 1 ≤ m ∧ w ^ m = 1}, ρ w = 1 := by
      rintro w ⟨m, hm, hwm⟩
      exact eq_one_of_pow_eq_one_upperUnitriangular hm (by rw [← map_pow, hwm, map_one])
    have hρ1 : ρ z = 1 := congrFun (hρ.ext_on dense_torsion_circle continuous_const htor) z
    have h1 := hf 1 (Subgroup.one_mem _)
    rw [map_one] at h1
    rwa [hρ1]
  · intro hnop
    have hmem : (-1 : Circle) ∈ (⊥ : Subgroup Circle) :=
      (hnop ⊥ isClosed_singleton isConnected_singleton le_rfl).symm ▸ Subgroup.mem_top (-1)
    rw [Subgroup.mem_bot] at hmem
    have hc := congrArg (Subtype.val : Circle → ℂ) hmem
    norm_num at hc

/-- **Sharpness counterexample for discreteness (`ℚ ≤ Multiplicative ℝ`).** The ambient group
`Multiplicative ℝ` is a simply connected nilpotent finite-dimensional real Lie group, and the
rational subgroup `Γ_ℚ` is unipotent Zariski dense, cocompact, and contained in no proper closed
connected subgroup, yet fails discreteness and is therefore neither a lattice for Lebesgue measure
nor a uniform lattice. -/
theorem rat_multiplicativeReal_isCocompact_and_not_isLattice :
    let Γ_ℚ : Subgroup (Multiplicative ℝ) := ((Rat.castHom ℝ).toAddMonoidHom.range).toSubgroup
    let μ : MeasureTheory.Measure (Multiplicative ℝ) := (volume : MeasureTheory.Measure ℝ)
    TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative ℝ) ∧
      SimplyConnectedSpace (Multiplicative ℝ) ∧
      Group.IsNilpotent (Multiplicative ℝ) ∧
      IsUnipotentZariskiDense Γ_ℚ ∧
      (∀ H : Subgroup (Multiplicative ℝ),
        IsClosed (H : Set (Multiplicative ℝ)) → IsConnected (H : Set (Multiplicative ℝ)) →
        Γ_ℚ ≤ H → H = ⊤) ∧
      Γ_ℚ.IsCocompact ∧
      ¬ DiscreteTopology Γ_ℚ ∧
      ¬ Γ_ℚ.IsLattice μ ∧
      ¬ Γ_ℚ.IsUniformLattice := by
  dsimp only
  let Γ_ℚ : Subgroup (Multiplicative ℝ) := ((Rat.castHom ℝ).toAddMonoidHom.range).toSubgroup
  have hdense : Dense (Γ_ℚ : Set (Multiplicative ℝ)) := by
    have heq : (Γ_ℚ : Set (Multiplicative ℝ)) =
        Multiplicative.ofAdd '' Set.range (Rat.cast : ℚ → ℝ) := by ext x; simp [Γ_ℚ]
    rw [heq]
    exact Multiplicative.ofAdd.surjective.denseRange.dense_image continuous_ofAdd
      Rat.denseRange_cast
  have hnop : ∀ H : Subgroup (Multiplicative ℝ),
      IsClosed (H : Set (Multiplicative ℝ)) → IsConnected (H : Set (Multiplicative ℝ)) →
      Γ_ℚ ≤ H → H = ⊤ := fun H hH_closed _ hle ↦
    Subgroup.coe_eq_univ.mp <| Set.eq_univ_iff_forall.mpr fun x ↦
      (hH_closed.closure_subset_iff.mpr hle) (hdense.closure_eq ▸ Set.mem_univ x)
  have hcocomp : Γ_ℚ.IsCocompact := by
    have hz : (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup ≤ Γ_ℚ := by
      rintro x hx
      have hx' : Multiplicative.toAdd x ∈ AddSubgroup.zmultiples (1 : ℝ) := hx
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hx'
      refine ⟨(m : ℚ), ?_⟩
      change (m : ℝ) = Multiplicative.toAdd x
      rw [← hm, zsmul_one]
    have hz_co : (AddSubgroup.zmultiples (1 : ℝ)).toSubgroup.IsCocompact := by
      rw [← Subgroup.isCocompact_map_continuousMulEquiv_iff mulRealContinuousMulEquivFinOne,
        map_zmultiples_one_eq_intSubgroupPi_one]
      exact (isUniformLattice_intSubgroupPi 1).toIsCocompact
    exact hz_co.mono hz
  have hnot_disc : ¬ DiscreteTopology Γ_ℚ := fun _ ↦ by
    have hclosed : IsClosed (Γ_ℚ : Set (Multiplicative ℝ)) :=
      Subgroup.isClosed_of_discreteTopology
    have huniv : (Γ_ℚ : Set (Multiplicative ℝ)) = Set.univ :=
      hclosed.closure_eq ▸ hdense.closure_eq
    exact irrational_sqrt_two (show Real.sqrt 2 ∈ (Γ_ℚ : Set (Multiplicative ℝ)) from
      huniv ▸ Set.mem_univ _)
  exact ⟨isFiniteDimRealLieGroup_multiplicative_real, simplyConnectedSpace_multiplicative_real,
    inferInstance, IsUnipotentZariskiDense.of_dense hdense, hnop, hcocomp, hnot_disc,
    fun h ↦ hnot_disc h.discreteTopology, fun h ↦ hnot_disc h.discreteTopology⟩

end GroupTheory.Nilpotent

end PaperLib

end

