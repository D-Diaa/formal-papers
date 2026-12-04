/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.OrbitEquivalence.FullGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Giordano–Putnam–Skau Orbital Index Theorem

We formalize the Giordano–Putnam–Skau orbital index homomorphism and locally constant coboundary
decomposition for topological full groups of continuous `ℤ`-actions (`Multiplicative ℤ`) on compact
topological spaces in namespace `PaperLib.Dynamics.Flow.OrbitEquivalence`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All constructions and
local identities are developed at the natural generality of topologically free actions
(`MulAction.IsTopologicallyFree (Multiplicative ℤ) X`), which holds automatically for every free
action (`IsCancelSMul (Multiplicative ℤ) X`).

## Main definitions

* `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle`: additive integer-valued locally
  constant orbit cocycle `X → ℤ` for elements of
  `MulAction.topologicalFullGroup (Multiplicative ℤ) X`.
* `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacementEquiv`: orbit displacement bijection
  `ψ_x^g : ℤ → ℤ` sending `n ↦ n + intOrbitCocycle g (Multiplicative.ofAdd n • x)`.
* `PaperLib.Dynamics.Flow.OrbitEquivalence.posCrossings`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.negCrossings`: finite sets of upward and downward
  origin crossings of `orbitDisplacement g x`.
* `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndexFn`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex`: locally constant local orbital
  index `x ↦ #(posCrossings g x) - #(negCrossings g x)`.
* `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalCoboundaryFn`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalCoboundary`: locally constant integer coboundary
  map `f_g : LocallyConstant X ℤ`.
* `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndex`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndexHom`: global orbital index on a nonempty
  compact space and its bundled group homomorphism
  `topologicalFullGroup (Multiplicative ℤ) X →* Multiplicative ℤ`.

## Main results

* `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle_mul`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle_inv`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement_mul`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement_bijective`: cocycle laws and
  bijectivity of orbit displacement.
* `PaperLib.Dynamics.Flow.OrbitEquivalence.finite_posCrossingsSet`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.finite_negCrossingsSet`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.isLocallyConstant_localOrbitalIndexFn`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.isLocallyConstant_orbitalCoboundaryFn`: finiteness of
  crossing sets and local constancy of the local index and coboundary on compact spaces.
* `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex_smul`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex_mul`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle_sub_localOrbitalIndex`: `ℤ`-invariance,
  full-group additivity, and the pointwise coboundary identity.
* `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex_eq`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndexHom_comp_toTopologicalFullGroup`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndex_surjective`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle_sub_orbitalIndex`: constancy under
  minimality, split surjectivity, and the global coboundary identity.
* `PaperLib.Dynamics.Flow.OrbitEquivalence.integrable_intOrbitCocycle`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.integrable_orbitalCoboundary`,
  `PaperLib.Dynamics.Flow.OrbitEquivalence.integral_intOrbitCocycle_eq_orbitalIndex`: Bochner
  integrability for finite Borel measures and the invariant-measure integral formula
  `∫ x, (intOrbitCocycle g x : ℝ) ∂μ = (orbitalIndex g : ℝ)`.

## References

* T. Giordano, I. F. Putnam, and C. F. Skau, *Full groups of Cantor minimal systems*, Israel J.
  Math. **111** (1999), 285–320.
* [R. Engelking, *General Topology*][engelking1989] (1989), Heldermann Verlag, Berlin, Chapter 3,
  ISBN 3-88538-006-4, MR1039321.
* [V. I. Bogachev, *Measure theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  I, Ch. 2 & Ch. 4, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.

## Tags

topological full group, orbital index, orbit cocycle, Cantor minimal system, coboundary
-/

public section

open scoped Pointwise Topology
open TopologicalSpace MulAction

namespace PaperLib.Dynamics.Flow.OrbitEquivalence

/-! ### Integer orbit cocycle and orbit displacement bijection -/

section IntOrbitCocycle

variable {X : Type*} [TopologicalSpace X] [MulAction (Multiplicative ℤ) X]
  [IsTopologicallyFree (Multiplicative ℤ) X]

/-- The additive integer-valued locally constant orbit cocycle associated to an element of
`MulAction.topologicalFullGroup (Multiplicative ℤ) X` under a topologically free action. -/
noncomputable def intOrbitCocycle (g : topologicalFullGroup (Multiplicative ℤ) X) :
    LocallyConstant X ℤ :=
  (orbitCocycle g).map Multiplicative.toAdd

/-- Definitional unfolding of `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle`. -/
theorem intOrbitCocycle_def (g : topologicalFullGroup (Multiplicative ℤ) X) :
    intOrbitCocycle g = (orbitCocycle g).map Multiplicative.toAdd := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle` via
`Multiplicative.toAdd`. -/
theorem intOrbitCocycle_eq_toAdd_orbitCocycle (g : topologicalFullGroup (Multiplicative ℤ) X)
    (x : X) :
    intOrbitCocycle g x = Multiplicative.toAdd (orbitCocycle g x) := by
  rfl

/-- Acting by `Multiplicative.ofAdd (intOrbitCocycle g x)` reproduces `(g : X ≃ₜ X) x`. -/
@[simp, grind =]
theorem ofAdd_intOrbitCocycle_smul (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    Multiplicative.ofAdd (intOrbitCocycle g x) • x = (g : X ≃ₜ X) x :=
  orbitCocycle_smul g x

/-- The integer orbit cocycle of the identity element `1` is `0`. -/
@[simp, grind =]
theorem intOrbitCocycle_one :
    intOrbitCocycle (1 : topologicalFullGroup (Multiplicative ℤ) X) = 0 := by
  ext x
  rw [intOrbitCocycle_eq_toAdd_orbitCocycle, orbitCocycle_one]
  rfl

/-- Point-free `1`-cocycle identity for `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle`
on a product. -/
theorem intOrbitCocycle_mul_eq (g h : topologicalFullGroup (Multiplicative ℤ) X) :
    intOrbitCocycle (g * h) = (intOrbitCocycle g).comap (h : X ≃ₜ X) + intOrbitCocycle h := by
  ext x
  change Multiplicative.toAdd (orbitCocycle (g * h) x) =
    Multiplicative.toAdd (orbitCocycle g ((h : X ≃ₜ X) x)) +
      Multiplicative.toAdd (orbitCocycle h x)
  rw [orbitCocycle_mul, toAdd_mul]

/-- Pointwise `1`-cocycle identity for `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle`
on a product. -/
@[simp, grind =]
theorem intOrbitCocycle_mul (g h : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    intOrbitCocycle (g * h) x = intOrbitCocycle g ((h : X ≃ₜ X) x) + intOrbitCocycle h x :=
  congr($(intOrbitCocycle_mul_eq g h) x)

/-- Point-free inversion identity for `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle`. -/
theorem intOrbitCocycle_inv_eq (g : topologicalFullGroup (Multiplicative ℤ) X) :
    intOrbitCocycle g⁻¹ = -(intOrbitCocycle g).comap (g : X ≃ₜ X).symm := by
  ext x
  change Multiplicative.toAdd (orbitCocycle g⁻¹ x) =
    -Multiplicative.toAdd (orbitCocycle g ((g : X ≃ₜ X).symm x))
  rw [orbitCocycle_inv, toAdd_inv]

/-- Pointwise inversion identity for `PaperLib.Dynamics.Flow.OrbitEquivalence.intOrbitCocycle`. -/
theorem intOrbitCocycle_inv (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    intOrbitCocycle g⁻¹ x = -intOrbitCocycle g ((g : X ≃ₜ X).symm x) :=
  congr($(intOrbitCocycle_inv_eq g) x)

/-- The integer orbit cocycle of `MulAction.toTopologicalFullGroup γ` is constantly
`Multiplicative.toAdd γ`. -/
@[simp, grind =]
theorem intOrbitCocycle_toTopologicalFullGroup [ContinuousConstSMul (Multiplicative ℤ) X]
    (γ : Multiplicative ℤ) (x : X) :
    intOrbitCocycle (toTopologicalFullGroup γ) x = Multiplicative.toAdd γ := by
  rw [intOrbitCocycle_eq_toAdd_orbitCocycle, orbitCocycle_toTopologicalFullGroup]

/-- The orbit displacement map `ψ_x^g : ℤ → ℤ` associated to `g` at `x`, sending
`n ↦ n + intOrbitCocycle g (Multiplicative.ofAdd n • x)`. -/
noncomputable def orbitDisplacement (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X)
    (n : ℤ) : ℤ :=
  n + intOrbitCocycle g (Multiplicative.ofAdd n • x)

/-- Definitional unfolding of `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement`. -/
theorem orbitDisplacement_def (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    orbitDisplacement g x = fun n ↦ n + intOrbitCocycle g (Multiplicative.ofAdd n • x) := by
  rfl

/-- Pointwise formula for `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement`. -/
theorem orbitDisplacement_apply (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) (n : ℤ) :
    orbitDisplacement g x n = n + intOrbitCocycle g (Multiplicative.ofAdd n • x) := by
  rfl

/-- Evaluating `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement g x` at `0` recovers
`intOrbitCocycle g x`. -/
@[simp, grind =]
theorem orbitDisplacement_zero (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    orbitDisplacement g x 0 = intOrbitCocycle g x := by
  rw [orbitDisplacement_apply, zero_add, ofAdd_zero, one_smul]

/-- Acting by `Multiplicative.ofAdd (orbitDisplacement g x n)` on `x` equals
`(g : X ≃ₜ X) (Multiplicative.ofAdd n • x)`. -/
@[simp, grind =]
theorem ofAdd_orbitDisplacement_smul (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X)
    (n : ℤ) :
    Multiplicative.ofAdd (orbitDisplacement g x n) • x =
      (g : X ≃ₜ X) (Multiplicative.ofAdd n • x) := by
  calc
    Multiplicative.ofAdd (orbitDisplacement g x n) • x
      = Multiplicative.ofAdd (intOrbitCocycle g (Multiplicative.ofAdd n • x) + n) • x := by
        rw [orbitDisplacement_apply, add_comm]
    _ = Multiplicative.ofAdd (intOrbitCocycle g (Multiplicative.ofAdd n • x)) •
          (Multiplicative.ofAdd n • x) := by
        rw [ofAdd_add, mul_smul]
    _ = (g : X ≃ₜ X) (Multiplicative.ofAdd n • x) :=
        ofAdd_intOrbitCocycle_smul g (Multiplicative.ofAdd n • x)

/-- The orbit displacement of the identity element `1` is the identity on `ℤ`. -/
@[simp, grind =]
theorem orbitDisplacement_one (x : X) (n : ℤ) :
    orbitDisplacement (1 : topologicalFullGroup (Multiplicative ℤ) X) x n = n := by
  simp [orbitDisplacement_apply]

/-- Composition law `ψ_x^{g * h} = ψ_x^g ∘ ψ_x^h` for
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement`. -/
theorem orbitDisplacement_mul (g h : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    orbitDisplacement (g * h) x = orbitDisplacement g x ∘ orbitDisplacement h x := by
  funext n
  calc
    orbitDisplacement (g * h) x n
      = n + (intOrbitCocycle g ((h : X ≃ₜ X) (Multiplicative.ofAdd n • x)) +
          intOrbitCocycle h (Multiplicative.ofAdd n • x)) := by
        rw [orbitDisplacement_apply, intOrbitCocycle_mul]
    _ = (n + intOrbitCocycle h (Multiplicative.ofAdd n • x)) +
          intOrbitCocycle g (Multiplicative.ofAdd (orbitDisplacement h x n) • x) := by
        rw [ofAdd_orbitDisplacement_smul]
        omega
    _ = (orbitDisplacement g x ∘ orbitDisplacement h x) n := by
        rw [Function.comp_apply, orbitDisplacement_apply, orbitDisplacement_apply]

/-- Pointwise composition law for `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement`. -/
@[simp, grind =]
theorem orbitDisplacement_mul_apply (g h : topologicalFullGroup (Multiplicative ℤ) X) (x : X)
    (n : ℤ) :
    orbitDisplacement (g * h) x n = orbitDisplacement g x (orbitDisplacement h x n) :=
  congr($(orbitDisplacement_mul g h x) n)

private lemma orbitDisplacement_inv_self (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X)
    (n : ℤ) :
    orbitDisplacement g⁻¹ x (orbitDisplacement g x n) = n := by
  rw [← orbitDisplacement_mul_apply, inv_mul_cancel, orbitDisplacement_one]

private lemma orbitDisplacement_self_inv (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X)
    (n : ℤ) :
    orbitDisplacement g x (orbitDisplacement g⁻¹ x n) = n := by
  rw [← orbitDisplacement_mul_apply, mul_inv_cancel, orbitDisplacement_one]

/-- Bundled permutation of `ℤ` induced by
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement g x`, with explicit inverse
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement g⁻¹ x`. -/
noncomputable def orbitDisplacementEquiv (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    Equiv.Perm ℤ where
  toFun := orbitDisplacement g x
  invFun := orbitDisplacement g⁻¹ x
  left_inv := orbitDisplacement_inv_self g x
  right_inv := orbitDisplacement_self_inv g x

/-- Pointwise evaluation of
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacementEquiv`. -/
@[simp, grind =]
theorem orbitDisplacementEquiv_apply (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X)
    (n : ℤ) :
    orbitDisplacementEquiv g x n = orbitDisplacement g x n := by
  rfl

/-- The inverse permutation of
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacementEquiv g x` is
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacementEquiv g⁻¹ x`. -/
@[simp, grind =]
theorem orbitDisplacementEquiv_symm (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    (orbitDisplacementEquiv g x).symm = orbitDisplacementEquiv g⁻¹ x := by
  rfl

/-- For every `g` in the topological full group and `x : X`, the orbit displacement map
`orbitDisplacement g x : ℤ → ℤ` is bijective. -/
theorem orbitDisplacement_bijective (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    Function.Bijective (orbitDisplacement g x) :=
  (orbitDisplacementEquiv g x).bijective

/-- Shifting the basepoint by `Multiplicative.ofAdd 1` conjugates
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitDisplacement` by unit translation on `ℤ`. -/
theorem orbitDisplacement_smul_one (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X)
    (k : ℤ) :
    orbitDisplacement g (Multiplicative.ofAdd (1 : ℤ) • x) k =
      orbitDisplacement g x (k + 1) - 1 := by
  have hsmul :
      Multiplicative.ofAdd k • (Multiplicative.ofAdd (1 : ℤ) • x) =
        Multiplicative.ofAdd (k + 1) • x := by
    rw [← mul_smul, ← ofAdd_add]
  rw [orbitDisplacement_apply, orbitDisplacement_apply, hsmul]
  omega

private def unitShiftEmbedding : ℤ ↪ ℤ where
  toFun k := k + 1
  inj' a b (h : a + 1 = b + 1) := by omega

@[simp]
private lemma unitShiftEmbedding_apply (k : ℤ) : unitShiftEmbedding k = k + 1 := by
  rfl

private lemma sum_map_unitShift_orbitDisplacement (g : topologicalFullGroup (Multiplicative ℤ) X)
    (x : X) (A : Finset ℤ) :
    (∑ k ∈ A, orbitDisplacement g (Multiplicative.ofAdd (1 : ℤ) • x) k) =
      (∑ n ∈ A.map unitShiftEmbedding, orbitDisplacement g x n) - (A.card : ℤ) := by
  have hmap :
      (∑ n ∈ A.map unitShiftEmbedding, (orbitDisplacement g x n - 1)) =
        ∑ k ∈ A, orbitDisplacement g (Multiplicative.ofAdd (1 : ℤ) • x) k := by
    simp only [Finset.sum_map, unitShiftEmbedding_apply, orbitDisplacement_smul_one]
  rw [← hmap, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_map]
  simp

/-- The orbit displacement of `MulAction.toTopologicalFullGroup γ` translates `ℤ` by
`Multiplicative.toAdd γ`. -/
@[simp, grind =]
theorem orbitDisplacement_toTopologicalFullGroup [ContinuousConstSMul (Multiplicative ℤ) X]
    (γ : Multiplicative ℤ) (x : X) (n : ℤ) :
    orbitDisplacement (toTopologicalFullGroup γ) x n = n + Multiplicative.toAdd γ := by
  rw [orbitDisplacement_apply, intOrbitCocycle_toTopologicalFullGroup]

end IntOrbitCocycle

/-! ### Crossing finsets, local orbital index, and locally constant coboundary -/

section LocalOrbitalIndex

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private noncomputable def cocycleBound (c : LocallyConstant X ℤ) : ℕ :=
  c.range_finite.toFinset.sup Int.natAbs

private lemma abs_apply_le_cocycleBound (c : LocallyConstant X ℤ) (y : X) :
    -(cocycleBound c : ℤ) ≤ c y ∧ c y ≤ cocycleBound c := by
  have hmem : c y ∈ c.range_finite.toFinset := c.range_finite.mem_toFinset.mpr ⟨y, rfl⟩
  have hle : (c y).natAbs ≤ cocycleBound c := Finset.le_sup (f := Int.natAbs) hmem
  omega

variable [MulAction (Multiplicative ℤ) X] [IsTopologicallyFree (Multiplicative ℤ) X]

/-- On a compact space, the set of upward origin crossings
`{n : ℤ | n < 0 ∧ 0 ≤ orbitDisplacement g x n}` is finite. -/
theorem finite_posCrossingsSet (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    {n : ℤ | n < 0 ∧ 0 ≤ orbitDisplacement g x n}.Finite := by
  let M : ℕ := cocycleBound (intOrbitCocycle g)
  refine (Finset.finite_toSet (Finset.Icc (-(M : ℤ)) (-1))).subset fun n hn ↦ ?_
  rcases hn with ⟨hn_lt, hn_ge⟩
  rw [orbitDisplacement_apply] at hn_ge
  have hb := abs_apply_le_cocycleBound (intOrbitCocycle g) (Multiplicative.ofAdd n • x)
  rw [Finset.mem_coe, Finset.mem_Icc]
  omega

/-- On a compact space, the set of downward origin crossings
`{n : ℤ | 0 ≤ n ∧ orbitDisplacement g x n < 0}` is finite. -/
theorem finite_negCrossingsSet (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    {n : ℤ | 0 ≤ n ∧ orbitDisplacement g x n < 0}.Finite := by
  let M : ℕ := cocycleBound (intOrbitCocycle g)
  refine (Finset.finite_toSet (Finset.Icc 0 (M : ℤ))).subset fun n hn ↦ ?_
  rcases hn with ⟨hn_ge, hn_lt⟩
  rw [orbitDisplacement_apply] at hn_lt
  have hb := abs_apply_le_cocycleBound (intOrbitCocycle g) (Multiplicative.ofAdd n • x)
  rw [Finset.mem_coe, Finset.mem_Icc]
  omega

/-- The `Finset ℤ` of upward origin crossings `{n < 0 | 0 ≤ orbitDisplacement g x n}`. -/
noncomputable def posCrossings (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    Finset ℤ :=
  (finite_posCrossingsSet g x).toFinset

/-- Definitional unfolding of `PaperLib.Dynamics.Flow.OrbitEquivalence.posCrossings`. -/
theorem posCrossings_def (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    posCrossings g x = (finite_posCrossingsSet g x).toFinset := by
  rfl

/-- Membership characterization for `PaperLib.Dynamics.Flow.OrbitEquivalence.posCrossings g x`. -/
@[simp, grind =]
theorem mem_posCrossings {g : topologicalFullGroup (Multiplicative ℤ) X} {x : X} {n : ℤ} :
    n ∈ posCrossings g x ↔ n < 0 ∧ 0 ≤ orbitDisplacement g x n :=
  (finite_posCrossingsSet g x).mem_toFinset

/-- The `Finset ℤ` of downward origin crossings `{0 ≤ n | orbitDisplacement g x n < 0}`. -/
noncomputable def negCrossings (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    Finset ℤ :=
  (finite_negCrossingsSet g x).toFinset

/-- Definitional unfolding of `PaperLib.Dynamics.Flow.OrbitEquivalence.negCrossings`. -/
theorem negCrossings_def (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    negCrossings g x = (finite_negCrossingsSet g x).toFinset := by
  rfl

/-- Membership characterization for `PaperLib.Dynamics.Flow.OrbitEquivalence.negCrossings g x`. -/
@[simp, grind =]
theorem mem_negCrossings {g : topologicalFullGroup (Multiplicative ℤ) X} {x : X} {n : ℤ} :
    n ∈ negCrossings g x ↔ 0 ≤ n ∧ orbitDisplacement g x n < 0 :=
  (finite_negCrossingsSet g x).mem_toFinset

/-- The identity element `1` has no upward origin crossings. -/
@[simp, grind =]
theorem posCrossings_one (x : X) :
    posCrossings (1 : topologicalFullGroup (Multiplicative ℤ) X) x = ∅ := by
  ext n
  simp only [mem_posCrossings, orbitDisplacement_one, Finset.notMem_empty, iff_false]
  omega

/-- The identity element `1` has no downward origin crossings. -/
@[simp, grind =]
theorem negCrossings_one (x : X) :
    negCrossings (1 : topologicalFullGroup (Multiplicative ℤ) X) x = ∅ := by
  ext n
  simp only [mem_negCrossings, orbitDisplacement_one, Finset.notMem_empty, iff_false]
  omega

/-- Underlying function `x ↦ #(posCrossings g x) - #(negCrossings g x)` of the local orbital
index. -/
noncomputable def localOrbitalIndexFn (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    ℤ :=
  ((posCrossings g x).card : ℤ) - ((negCrossings g x).card : ℤ)

/-- Definitional unfolding of `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndexFn`. -/
theorem localOrbitalIndexFn_def (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    localOrbitalIndexFn g x = ((posCrossings g x).card : ℤ) - ((negCrossings g x).card : ℤ) := by
  rfl

/-- Underlying function of the locally constant integer coboundary `f_g`. -/
noncomputable def orbitalCoboundaryFn (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    ℤ :=
  (∑ n ∈ posCrossings g x, orbitDisplacement g x n) -
    (∑ n ∈ negCrossings g x, orbitDisplacement g x n)

/-- Definitional unfolding of `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalCoboundaryFn`. -/
theorem orbitalCoboundaryFn_def (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    orbitalCoboundaryFn g x =
      (∑ n ∈ posCrossings g x, orbitDisplacement g x n) -
        (∑ n ∈ negCrossings g x, orbitDisplacement g x n) := by
  rfl

private lemma mem_map_unitShift_posCrossings (g : topologicalFullGroup (Multiplicative ℤ) X)
    (x : X) (n : ℤ) :
    n ∈ (posCrossings g (Multiplicative.ofAdd (1 : ℤ) • x)).map unitShiftEmbedding ↔
      n ≤ 0 ∧ 1 ≤ orbitDisplacement g x n := by
  simp only [Finset.mem_map, unitShiftEmbedding_apply, mem_posCrossings, orbitDisplacement_smul_one]
  refine ⟨fun ⟨k, hk, hkn⟩ ↦ ?_, fun ⟨hn1, hn2⟩ ↦ ⟨n - 1, ?_, sub_add_cancel n 1⟩⟩
  · subst hkn
    omega
  · rw [sub_add_cancel]
    omega

private lemma mem_map_unitShift_negCrossings (g : topologicalFullGroup (Multiplicative ℤ) X)
    (x : X) (n : ℤ) :
    n ∈ (negCrossings g (Multiplicative.ofAdd (1 : ℤ) • x)).map unitShiftEmbedding ↔
      1 ≤ n ∧ orbitDisplacement g x n ≤ 0 := by
  simp only [Finset.mem_map, unitShiftEmbedding_apply, mem_negCrossings, orbitDisplacement_smul_one]
  refine ⟨fun ⟨k, hk, hkn⟩ ↦ ?_, fun ⟨hn1, hn2⟩ ↦ ⟨n - 1, ?_, sub_add_cancel n 1⟩⟩
  · subst hkn
    omega
  · rw [sub_add_cancel]
    omega

private lemma posCrossings_subset_Icc (g : topologicalFullGroup (Multiplicative ℤ) X) (z : X) :
    posCrossings g z ⊆
      Finset.Icc (-(cocycleBound (intOrbitCocycle g) : ℤ) - 1)
        ((cocycleBound (intOrbitCocycle g) : ℤ) + 1) := by
  intro n hn
  rcases mem_posCrossings.mp hn with ⟨hn_lt, hn_ge⟩
  rw [orbitDisplacement_apply] at hn_ge
  have hb := abs_apply_le_cocycleBound (intOrbitCocycle g) (Multiplicative.ofAdd n • z)
  rw [Finset.mem_Icc]
  omega

private lemma negCrossings_subset_Icc (g : topologicalFullGroup (Multiplicative ℤ) X) (z : X) :
    negCrossings g z ⊆
      Finset.Icc (-(cocycleBound (intOrbitCocycle g) : ℤ) - 1)
        ((cocycleBound (intOrbitCocycle g) : ℤ) + 1) := by
  intro n hn
  rcases mem_negCrossings.mp hn with ⟨hn_ge, hn_lt⟩
  rw [orbitDisplacement_apply] at hn_lt
  have hb := abs_apply_le_cocycleBound (intOrbitCocycle g) (Multiplicative.ofAdd n • z)
  rw [Finset.mem_Icc]
  omega

section ContinuousAction

variable [ContinuousConstSMul (Multiplicative ℤ) X]

private lemma eventually_crossings_and_displacement_eq
    (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    ∀ᶠ y in 𝓝 x, posCrossings g y = posCrossings g x ∧
      negCrossings g y = negCrossings g x ∧
      (∀ n ∈ posCrossings g x, orbitDisplacement g y n = orbitDisplacement g x n) ∧
      (∀ n ∈ negCrossings g x, orbitDisplacement g y n = orbitDisplacement g x n) := by
  let M : ℕ := cocycleBound (intOrbitCocycle g)
  let I : Finset ℤ := Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)
  have hev : ∀ᶠ y in 𝓝 x, ∀ n ∈ I, orbitDisplacement g y n = orbitDisplacement g x n := by
    rw [Finset.eventually_all]
    intro n _
    have hlc : IsLocallyConstant fun z : X ↦ intOrbitCocycle g (Multiplicative.ofAdd n • z) :=
      (intOrbitCocycle g).isLocallyConstant.comp_continuous
        (continuous_const_smul (Multiplicative.ofAdd n))
    exact (hlc.eventually_eq x).mono fun y hy ↦ by
      rw [orbitDisplacement_apply, orbitDisplacement_apply, hy]
  refine hev.mono fun y hy ↦ ?_
  have hp : posCrossings g y = posCrossings g x := by
    ext n
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · have hni := posCrossings_subset_Icc g y hn
      rw [mem_posCrossings] at hn ⊢
      rwa [← hy n hni]
    · have hni := posCrossings_subset_Icc g x hn
      rw [mem_posCrossings] at hn ⊢
      rwa [hy n hni]
  have hn : negCrossings g y = negCrossings g x := by
    ext n
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · have hni := negCrossings_subset_Icc g y hm
      rw [mem_negCrossings] at hm ⊢
      rwa [← hy n hni]
    · have hni := negCrossings_subset_Icc g x hm
      rw [mem_negCrossings] at hm ⊢
      rwa [hy n hni]
  exact ⟨hp, hn, fun n hnp ↦ hy n (posCrossings_subset_Icc g x hnp),
    fun n hnn ↦ hy n (negCrossings_subset_Icc g x hnn)⟩

/-- On a compact space with continuous `ℤ`-action,
`PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndexFn g` is locally constant. -/
theorem isLocallyConstant_localOrbitalIndexFn (g : topologicalFullGroup (Multiplicative ℤ) X) :
    IsLocallyConstant (localOrbitalIndexFn g) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
    (eventually_crossings_and_displacement_eq g x).mono fun y ⟨hp, hn, _, _⟩ ↦ by
      rw [localOrbitalIndexFn_def, localOrbitalIndexFn_def, hp, hn]

/-- The locally constant local orbital index `I_x(g) = #(posCrossings g x) - #(negCrossings g x)`
associated to `g ∈ topologicalFullGroup (Multiplicative ℤ) X`. -/
noncomputable def localOrbitalIndex (g : topologicalFullGroup (Multiplicative ℤ) X) :
    LocallyConstant X ℤ where
  toFun := localOrbitalIndexFn g
  isLocallyConstant := isLocallyConstant_localOrbitalIndexFn g

/-- Underlying function of `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex`. -/
theorem localOrbitalIndex_def (g : topologicalFullGroup (Multiplicative ℤ) X) :
    (localOrbitalIndex g : X → ℤ) = localOrbitalIndexFn g := by
  rfl

/-- Explicit crossing-cardinality formula for
`PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex`. -/
theorem localOrbitalIndex_eq_card_sub_card (g : topologicalFullGroup (Multiplicative ℤ) X)
    (x : X) :
    localOrbitalIndex g x = ((posCrossings g x).card : ℤ) - ((negCrossings g x).card : ℤ) := by
  rfl

/-- On a compact space with continuous `ℤ`-action,
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalCoboundaryFn g` is locally constant. -/
theorem isLocallyConstant_orbitalCoboundaryFn (g : topologicalFullGroup (Multiplicative ℤ) X) :
    IsLocallyConstant (orbitalCoboundaryFn g) :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦
    (eventually_crossings_and_displacement_eq g x).mono fun y ⟨hp, hn, hsp, hsn⟩ ↦ by
      rw [orbitalCoboundaryFn_def, orbitalCoboundaryFn_def, Finset.sum_congr hp hsp,
        Finset.sum_congr hn hsn]

/-- The locally constant integer coboundary `f_g : LocallyConstant X ℤ` whose difference along the
generator shift equals `intOrbitCocycle g - localOrbitalIndex g`. -/
noncomputable def orbitalCoboundary (g : topologicalFullGroup (Multiplicative ℤ) X) :
    LocallyConstant X ℤ where
  toFun := orbitalCoboundaryFn g
  isLocallyConstant := isLocallyConstant_orbitalCoboundaryFn g

/-- Underlying function of `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalCoboundary`. -/
theorem orbitalCoboundary_def (g : topologicalFullGroup (Multiplicative ℤ) X) :
    (orbitalCoboundary g : X → ℤ) = orbitalCoboundaryFn g := by
  rfl

/-- Pointwise evaluation formula for
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalCoboundary`. -/
theorem orbitalCoboundary_apply (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    orbitalCoboundary g x =
      (∑ n ∈ posCrossings g x, orbitDisplacement g x n) -
        (∑ n ∈ negCrossings g x, orbitDisplacement g x n) := by
  rfl

/-- The local orbital index of the identity element `1` is `0`. -/
@[simp, grind =]
theorem localOrbitalIndex_one :
    localOrbitalIndex (1 : topologicalFullGroup (Multiplicative ℤ) X) = 0 := by
  ext x
  rw [localOrbitalIndex_eq_card_sub_card, posCrossings_one, negCrossings_one]
  rfl

private lemma sum_ite_mem_eq_card {S A : Finset ℤ} (hA : A ⊆ S) :
    (∑ n ∈ S, (if n ∈ A then (1 : ℤ) else 0)) = (A.card : ℤ) := by
  simp [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]

private lemma sum_ite_mem_weight_eq {S A : Finset ℤ} (hA : A ⊆ S) (w : ℤ → ℤ) :
    (∑ n ∈ S, (if n ∈ A then w n else 0)) = ∑ n ∈ A, w n := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]

/-- Shift invariance of `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex` under the
generator `Multiplicative.ofAdd 1`, proved by splitting the shifted crossing finsets at `n = 0` and
at the unique zero of the bijection `orbitDisplacement g x`. -/
theorem localOrbitalIndex_ofAdd_one_smul (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    localOrbitalIndex g (Multiplicative.ofAdd (1 : ℤ) • x) = localOrbitalIndex g x := by
  classical
  -- Step 1: Identify the unique zero `n₀` of `orbitDisplacement g x` and shift the crossing sets.
  let x' : X := Multiplicative.ofAdd (1 : ℤ) • x
  let n₀ : ℤ := orbitDisplacement g⁻¹ x 0
  have hn₀ : ∀ n : ℤ, orbitDisplacement g x n = 0 ↔ n = n₀ := by
    intro n
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg (orbitDisplacement g⁻¹ x) h
      rwa [orbitDisplacement_inv_self] at h'
    · subst h
      exact orbitDisplacement_self_inv g x 0
  let P' : Finset ℤ := (posCrossings g x').map unitShiftEmbedding
  let N' : Finset ℤ := (negCrossings g x').map unitShiftEmbedding
  let S : Finset ℤ := P' ∪ N' ∪ posCrossings g x ∪ negCrossings g x ∪ {0, n₀}
  have hP'_sub : P' ⊆ S := fun n hn ↦ by simp [S, hn]
  have hN'_sub : N' ⊆ S := fun n hn ↦ by simp [S, hn]
  have hP_sub : posCrossings g x ⊆ S := fun n hn ↦ by simp [S, hn]
  have hN_sub : negCrossings g x ⊆ S := fun n hn ↦ by simp [S, hn]
  have h0_mem : (0 : ℤ) ∈ S := by simp [S]
  have hn₀_mem : n₀ ∈ S := by simp [S]
  -- Step 2: Compare crossing indicators pointwise on `S` and sum to cancel `{0}` against `{n₀}`.
  have hpt : ∀ n ∈ S,
      ((if n ∈ P' then (1 : ℤ) else 0) - (if n ∈ N' then 1 else 0)) -
        ((if n ∈ posCrossings g x then 1 else 0) - (if n ∈ negCrossings g x then 1 else 0)) =
      (if n = 0 then 1 else 0) - (if n = n₀ then 1 else 0) := by
    intro n _
    simp only [P', N', x', mem_map_unitShift_posCrossings, mem_map_unitShift_negCrossings,
      mem_posCrossings, mem_negCrossings]
    have h0_iff : orbitDisplacement g x n = 0 ↔ n = n₀ := hn₀ n
    split_ifs <;> omega
  have hsum := Finset.sum_congr rfl hpt
  have hsum0 : (∑ n ∈ S, (if n = 0 then (1 : ℤ) else 0)) = 1 := by simp [h0_mem]
  have hsumn₀ : (∑ n ∈ S, (if n = n₀ then (1 : ℤ) else 0)) = 1 := by simp [hn₀_mem]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sum_ite_mem_eq_card hP'_sub, sum_ite_mem_eq_card hN'_sub,
    sum_ite_mem_eq_card hP_sub, sum_ite_mem_eq_card hN_sub, hsum0, hsumn₀, sub_self] at hsum
  have hcards : ((P'.card : ℤ) - (N'.card : ℤ)) =
      (((posCrossings g x).card : ℤ) - ((negCrossings g x).card : ℤ)) := sub_eq_zero.mp hsum
  simpa only [P', N', Finset.card_map, localOrbitalIndex_eq_card_sub_card, x'] using hcards

/-- Invariance of `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex` under the entire
`Multiplicative ℤ`-action. -/
@[simp, grind =]
theorem localOrbitalIndex_smul (g : topologicalFullGroup (Multiplicative ℤ) X)
    (c : Multiplicative ℤ) (x : X) :
    localOrbitalIndex g (c • x) = localOrbitalIndex g x := by
  have hnat : ∀ (k : ℕ) (z : X),
      localOrbitalIndex g (Multiplicative.ofAdd (k : ℤ) • z) = localOrbitalIndex g z := by
    intro k
    induction k with
    | zero =>
      intro z
      rw [Nat.cast_zero, ofAdd_zero, one_smul]
    | succ k ih =>
      intro z
      have hsplit : Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ) • z =
          Multiplicative.ofAdd (k : ℤ) • (Multiplicative.ofAdd (1 : ℤ) • z) := by
        rw [← mul_smul, ← ofAdd_add, Nat.cast_add, Nat.cast_one]
      rw [hsplit, ih, localOrbitalIndex_ofAdd_one_smul]
  rcases Multiplicative.ofAdd.surjective c with ⟨n, rfl⟩
  cases n with
  | ofNat k => exact hnat k x
  | negSucc k =>
    let z : X := Multiplicative.ofAdd (Int.negSucc k) • x
    have hz : Multiplicative.ofAdd ((k + 1 : ℕ) : ℤ) • z = x := by
      dsimp only [z]
      rw [← mul_smul, ← ofAdd_add]
      have hzero : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
      rw [hzero, ofAdd_zero, one_smul]
    exact (hnat (k + 1) z).symm.trans (by rw [hz])

/-- Additivity of `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex` under composition
in the topological full group, proved via the relative cardinality cocycle
`χ(W, U) = χ(W, V) + χ(V, U)`. -/
@[simp, grind =]
theorem localOrbitalIndex_mul (g h : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    localOrbitalIndex (g * h) x = localOrbitalIndex g x + localOrbitalIndex h x := by
  classical
  -- Step 1: Pull back the crossings of `g` along `orbitDisplacement h⁻¹ x` and characterize them.
  let e : ℤ ↪ ℤ := ⟨orbitDisplacement h⁻¹ x, (orbitDisplacement_bijective h⁻¹ x).injective⟩
  let WV : Finset ℤ := (posCrossings g x).map e
  let VW : Finset ℤ := (negCrossings g x).map e
  have hmem_WV : ∀ n : ℤ,
      n ∈ WV ↔ orbitDisplacement h x n < 0 ∧ 0 ≤ orbitDisplacement (g * h) x n := by
    intro n
    simp only [WV, e, Finset.mem_map, Function.Embedding.coeFn_mk, mem_posCrossings]
    refine ⟨fun ⟨m, hm, hmn⟩ ↦ ?_, fun hn ↦ ⟨orbitDisplacement h x n, ?_, ?_⟩⟩
    · subst hmn
      rwa [orbitDisplacement_mul_apply, orbitDisplacement_self_inv]
    · rwa [← orbitDisplacement_mul_apply]
    · exact orbitDisplacement_inv_self h x n
  have hmem_VW : ∀ n : ℤ,
      n ∈ VW ↔ 0 ≤ orbitDisplacement h x n ∧ orbitDisplacement (g * h) x n < 0 := by
    intro n
    simp only [VW, e, Finset.mem_map, Function.Embedding.coeFn_mk, mem_negCrossings]
    refine ⟨fun ⟨m, hm, hmn⟩ ↦ ?_, fun hn ↦ ⟨orbitDisplacement h x n, ?_, ?_⟩⟩
    · subst hmn
      rwa [orbitDisplacement_mul_apply, orbitDisplacement_self_inv]
    · rwa [← orbitDisplacement_mul_apply]
    · exact orbitDisplacement_inv_self h x n
  -- Step 2: Sum the pointwise cocycle identity on a finite superset `S` of all crossing finsets.
  let S : Finset ℤ :=
    posCrossings (g * h) x ∪ negCrossings (g * h) x ∪ WV ∪ VW ∪ posCrossings h x ∪ negCrossings h x
  have h1 : posCrossings (g * h) x ⊆ S := fun n hn ↦ by simp [S, hn]
  have h2 : negCrossings (g * h) x ⊆ S := fun n hn ↦ by simp [S, hn]
  have h3 : WV ⊆ S := fun n hn ↦ by simp [S, hn]
  have h4 : VW ⊆ S := fun n hn ↦ by simp [S, hn]
  have h5 : posCrossings h x ⊆ S := fun n hn ↦ by simp [S, hn]
  have h6 : negCrossings h x ⊆ S := fun n hn ↦ by simp [S, hn]
  have hpt : ∀ n ∈ S,
      ((if n ∈ posCrossings (g * h) x then (1 : ℤ) else 0) -
          (if n ∈ negCrossings (g * h) x then 1 else 0)) =
        ((if n ∈ WV then 1 else 0) - (if n ∈ VW then 1 else 0)) +
          ((if n ∈ posCrossings h x then 1 else 0) - (if n ∈ negCrossings h x then 1 else 0)) := by
    intro n _
    simp only [hmem_WV, hmem_VW, mem_posCrossings, mem_negCrossings]
    split_ifs <;> omega
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sum_ite_mem_eq_card h1, sum_ite_mem_eq_card h2,
    sum_ite_mem_eq_card h3, sum_ite_mem_eq_card h4, sum_ite_mem_eq_card h5,
    sum_ite_mem_eq_card h6] at hsum
  simpa only [WV, VW, Finset.card_map, localOrbitalIndex_eq_card_sub_card] using hsum

/-- Point-free additivity of `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex` on
products in the topological full group. -/
theorem localOrbitalIndex_mul_eq (g h : topologicalFullGroup (Multiplicative ℤ) X) :
    localOrbitalIndex (g * h) = localOrbitalIndex g + localOrbitalIndex h := by
  ext x
  exact localOrbitalIndex_mul g h x

/-- Inversion negates `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex`. -/
@[simp, grind =]
theorem localOrbitalIndex_inv (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    localOrbitalIndex g⁻¹ x = -localOrbitalIndex g x := by
  have h0 : localOrbitalIndex (g⁻¹ * g) x = 0 := by simp
  rw [localOrbitalIndex_mul] at h0
  omega

/-- The generator `toTopologicalFullGroup (Multiplicative.ofAdd 1)` has local orbital index `1` at
every point `x : X`. -/
theorem localOrbitalIndex_toTopologicalFullGroup_one (x : X) :
    localOrbitalIndex (toTopologicalFullGroup (Multiplicative.ofAdd (1 : ℤ))) x = 1 := by
  let φ : topologicalFullGroup (Multiplicative ℤ) X :=
    toTopologicalFullGroup (Multiplicative.ofAdd (1 : ℤ))
  have hp : posCrossings φ x = {-1} := by
    ext n
    simp only [mem_posCrossings, φ, orbitDisplacement_toTopologicalFullGroup, toAdd_ofAdd,
      Finset.mem_singleton]
    omega
  have hn : negCrossings φ x = ∅ := by
    ext n
    simp only [mem_negCrossings, φ, orbitDisplacement_toTopologicalFullGroup, toAdd_ofAdd,
      Finset.notMem_empty, iff_false]
    omega
  rw [localOrbitalIndex_eq_card_sub_card, hp, hn, Finset.card_singleton, Finset.card_empty]
  rfl

/-- `MulAction.toTopologicalFullGroup (Multiplicative.ofAdd k)` has local orbital index `k` at
every point `x : X`. -/
@[simp, grind =]
theorem localOrbitalIndex_toTopologicalFullGroup (k : ℤ) (x : X) :
    localOrbitalIndex (toTopologicalFullGroup (Multiplicative.ofAdd k)) x = k := by
  let hom : Multiplicative ℤ →* Multiplicative ℤ :=
    { toFun := fun γ ↦ Multiplicative.ofAdd (localOrbitalIndex (toTopologicalFullGroup γ) x)
      map_one' := by simp
      map_mul' := fun γ₁ γ₂ ↦ by rw [map_mul, localOrbitalIndex_mul, ofAdd_add] }
  have hk : Multiplicative.ofAdd k = Multiplicative.ofAdd (1 : ℤ) ^ k := by
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hmap : hom (Multiplicative.ofAdd k) = Multiplicative.ofAdd k := by
    nth_rw 1 [hk]
    rw [map_zpow]
    change (Multiplicative.ofAdd
      (localOrbitalIndex (toTopologicalFullGroup (Multiplicative.ofAdd (1 : ℤ))) x)) ^ k = _
    rw [localOrbitalIndex_toTopologicalFullGroup_one, ← hk]
  exact Multiplicative.ofAdd.injective hmap

/-- Pointwise integer coboundary identity:
`intOrbitCocycle g x - localOrbitalIndex g x` equals the shift difference
`orbitalCoboundary g (Multiplicative.ofAdd 1 • x) - orbitalCoboundary g x`. -/
theorem intOrbitCocycle_sub_localOrbitalIndex (g : topologicalFullGroup (Multiplicative ℤ) X)
    (x : X) :
    intOrbitCocycle g x - localOrbitalIndex g x =
      orbitalCoboundary g (Multiplicative.ofAdd (1 : ℤ) • x) - orbitalCoboundary g x := by
  classical
  -- Step 1: Express the shifted coboundary sums in terms of `P'` and `N'`.
  let x' : X := Multiplicative.ofAdd (1 : ℤ) • x
  let P' : Finset ℤ := (posCrossings g x').map unitShiftEmbedding
  let N' : Finset ℤ := (negCrossings g x').map unitShiftEmbedding
  have hsum_P' :
      (∑ k ∈ posCrossings g x', orbitDisplacement g x' k) =
        (∑ n ∈ P', orbitDisplacement g x n) - ((posCrossings g x').card : ℤ) :=
    sum_map_unitShift_orbitDisplacement g x (posCrossings g x')
  have hsum_N' :
      (∑ k ∈ negCrossings g x', orbitDisplacement g x' k) =
        (∑ n ∈ N', orbitDisplacement g x n) - ((negCrossings g x').card : ℤ) :=
    sum_map_unitShift_orbitDisplacement g x (negCrossings g x')
  -- Step 2: Compare weighted crossing indicators pointwise on a finite superset `S`.
  let S : Finset ℤ := P' ∪ N' ∪ posCrossings g x ∪ negCrossings g x ∪ {0}
  have hP'_sub : P' ⊆ S := fun n hn ↦ by simp [S, hn]
  have hN'_sub : N' ⊆ S := fun n hn ↦ by simp [S, hn]
  have hP_sub : posCrossings g x ⊆ S := fun n hn ↦ by simp [S, hn]
  have hN_sub : negCrossings g x ⊆ S := fun n hn ↦ by simp [S, hn]
  have h0_mem : (0 : ℤ) ∈ S := by simp [S]
  have hpt : ∀ n ∈ S,
      ((if n ∈ P' then orbitDisplacement g x n else 0) -
          (if n ∈ N' then orbitDisplacement g x n else 0)) -
        ((if n ∈ posCrossings g x then orbitDisplacement g x n else 0) -
          (if n ∈ negCrossings g x then orbitDisplacement g x n else 0)) =
      if n = 0 then orbitDisplacement g x 0 else 0 := by
    intro n _
    by_cases hn0 : n = 0
    · subst hn0
      simp only [ite_true, P', N', x', mem_map_unitShift_posCrossings,
        mem_map_unitShift_negCrossings, mem_posCrossings, mem_negCrossings]
      split_ifs <;> omega
    · simp only [hn0, ite_false, P', N', x', mem_map_unitShift_posCrossings,
        mem_map_unitShift_negCrossings, mem_posCrossings, mem_negCrossings]
      split_ifs <;> omega
  -- Step 3: Sum over `S` and combine with shift invariance of `localOrbitalIndex`.
  have hsum := Finset.sum_congr rfl hpt
  have hsum0 : (∑ n ∈ S, (if n = 0 then orbitDisplacement g x 0 else 0)) =
      orbitDisplacement g x 0 := by
    simp [h0_mem]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_ite_mem_weight_eq hP'_sub, sum_ite_mem_weight_eq hN'_sub,
    sum_ite_mem_weight_eq hP_sub, sum_ite_mem_weight_eq hN_sub, hsum0,
    orbitDisplacement_zero] at hsum
  have hidx : localOrbitalIndex g x' = localOrbitalIndex g x :=
    localOrbitalIndex_ofAdd_one_smul g x
  rw [localOrbitalIndex_eq_card_sub_card] at hidx
  rw [orbitalCoboundary_apply, orbitalCoboundary_apply, hsum_P', hsum_N']
  omega

end ContinuousAction

end LocalOrbitalIndex

/-! ### Global orbital index homomorphism, splitting, and integral formula -/

section GlobalOrbitalIndex

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MulAction (Multiplicative ℤ) X] [ContinuousConstSMul (Multiplicative ℤ) X]
  [IsTopologicallyFree (Multiplicative ℤ) X]

/-- Under a minimal continuous topologically free `ℤ`-action on a compact space, the local orbital
index `localOrbitalIndex g` is constant on `X`. -/
theorem localOrbitalIndex_eq [IsMinimal (Multiplicative ℤ) X]
    (g : topologicalFullGroup (Multiplicative ℤ) X) (x y : X) :
    localOrbitalIndex g x = localOrbitalIndex g y := by
  let s : Set X := ((localOrbitalIndex g).fiberClopens (localOrbitalIndex g y) : Set X)
  have hs_closed : IsClosed s :=
    ((localOrbitalIndex g).fiberClopens (localOrbitalIndex g y)).isClosed
  have hs_inv : ∀ c : Multiplicative ℤ, c • s ⊆ s := by
    rintro c _ ⟨z, hz, rfl⟩
    simp only [s, SetLike.mem_coe, LocallyConstant.mem_fiberClopens] at hz ⊢
    rw [localOrbitalIndex_smul, hz]
  have hy : y ∈ s := by simp [s]
  rcases eq_empty_or_univ_of_smul_invariant_closed (Multiplicative ℤ) hs_closed hs_inv with
      h_emp | h_univ
  · exact False.elim (Set.notMem_empty y (h_emp ▸ hy))
  · have hx : x ∈ s := h_univ ▸ Set.mem_univ x
    simpa only [s, SetLike.mem_coe, LocallyConstant.mem_fiberClopens] using hx

section NonemptySpace

variable [Nonempty X]

/-- The global Giordano–Putnam–Skau orbital index `I(g) : ℤ` of an element `g` of the topological
full group on a nonempty compact space (independent of basepoint when the action is minimal). -/
noncomputable def orbitalIndex (g : topologicalFullGroup (Multiplicative ℤ) X) : ℤ :=
  localOrbitalIndex g (Classical.arbitrary X)

/-- Definitional unfolding of `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndex`. -/
theorem orbitalIndex_def (g : topologicalFullGroup (Multiplicative ℤ) X) :
    orbitalIndex g = localOrbitalIndex g (Classical.arbitrary X) := by
  rfl

section NonemptyMinimal

variable [IsMinimal (Multiplicative ℤ) X]

/-- Under a minimal action, `PaperLib.Dynamics.Flow.OrbitEquivalence.localOrbitalIndex g x` equals
the global `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndex g`. -/
@[simp, grind =]
theorem localOrbitalIndex_eq_orbitalIndex (g : topologicalFullGroup (Multiplicative ℤ) X)
    (x : X) :
    localOrbitalIndex g x = orbitalIndex g :=
  localOrbitalIndex_eq g x (Classical.arbitrary X)

end NonemptyMinimal

/-- The global orbital index of the identity element `1` is `0`. -/
@[simp, grind =]
theorem orbitalIndex_one :
    orbitalIndex (1 : topologicalFullGroup (Multiplicative ℤ) X) = 0 := by
  rw [orbitalIndex_def, localOrbitalIndex_one]
  rfl

/-- Additivity of `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndex` under composition in the
topological full group. -/
@[simp, grind =]
theorem orbitalIndex_mul (g h : topologicalFullGroup (Multiplicative ℤ) X) :
    orbitalIndex (g * h) = orbitalIndex g + orbitalIndex h := by
  rw [orbitalIndex_def, localOrbitalIndex_mul, ← orbitalIndex_def, ← orbitalIndex_def]

/-- Inversion negates `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndex`. -/
@[simp, grind =]
theorem orbitalIndex_inv (g : topologicalFullGroup (Multiplicative ℤ) X) :
    orbitalIndex g⁻¹ = -orbitalIndex g := by
  rw [orbitalIndex_def, localOrbitalIndex_inv, ← orbitalIndex_def]

/-- Bundled group homomorphism `topologicalFullGroup (Multiplicative ℤ) X →* Multiplicative ℤ`
given by `g ↦ Multiplicative.ofAdd (orbitalIndex g)`. -/
noncomputable def orbitalIndexHom :
    topologicalFullGroup (Multiplicative ℤ) X →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (orbitalIndex g)
  map_one' := by simp
  map_mul' g h := by rw [orbitalIndex_mul, ofAdd_add]

/-- Definitional unfolding of `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndexHom` as a
function. -/
theorem orbitalIndexHom_def :
    ⇑(orbitalIndexHom (X := X)) = fun g ↦ Multiplicative.ofAdd (orbitalIndex g) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndexHom`. -/
@[simp, grind =]
theorem orbitalIndexHom_apply (g : topologicalFullGroup (Multiplicative ℤ) X) :
    orbitalIndexHom g = Multiplicative.ofAdd (orbitalIndex g) := by
  rfl

/-- `MulAction.toTopologicalFullGroup (Multiplicative.ofAdd k)` has global orbital index `k`. -/
@[simp, grind =]
theorem orbitalIndex_toTopologicalFullGroup (k : ℤ) :
    orbitalIndex (toTopologicalFullGroup (X := X) (Multiplicative.ofAdd k)) = k := by
  rw [orbitalIndex_def, localOrbitalIndex_toTopologicalFullGroup]

/-- The generator `toTopologicalFullGroup (Multiplicative.ofAdd 1)` has global orbital index `1`. -/
theorem orbitalIndex_toTopologicalFullGroup_one :
    orbitalIndex (toTopologicalFullGroup (X := X) (Multiplicative.ofAdd (1 : ℤ))) = 1 :=
  orbitalIndex_toTopologicalFullGroup 1

/-- On any element `γ : Multiplicative ℤ`, `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndex`
of `MulAction.toTopologicalFullGroup γ` recovers `Multiplicative.toAdd γ`. -/
theorem orbitalIndex_toTopologicalFullGroup_eq_toAdd (γ : Multiplicative ℤ) :
    orbitalIndex (toTopologicalFullGroup (X := X) γ) = Multiplicative.toAdd γ := by
  rcases Multiplicative.ofAdd.surjective γ with ⟨k, rfl⟩
  rw [orbitalIndex_toTopologicalFullGroup, toAdd_ofAdd]

/-- `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndexHom` is a left inverse to
`MulAction.toTopologicalFullGroup`. -/
theorem orbitalIndexHom_toTopologicalFullGroup (γ : Multiplicative ℤ) :
    orbitalIndexHom (toTopologicalFullGroup (X := X) γ) = γ := by
  rw [orbitalIndexHom_apply, orbitalIndex_toTopologicalFullGroup_eq_toAdd, ofAdd_toAdd]

/-- `MulAction.toTopologicalFullGroup` splits
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndexHom`: their composition is the identity
homomorphism on `Multiplicative ℤ`. -/
@[simp]
theorem orbitalIndexHom_comp_toTopologicalFullGroup :
    (orbitalIndexHom (X := X)).comp toTopologicalFullGroup = MonoidHom.id (Multiplicative ℤ) :=
  MonoidHom.ext orbitalIndexHom_toTopologicalFullGroup

/-- The integer orbital index `PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndex` is
surjective onto `ℤ`. -/
theorem orbitalIndex_surjective : Function.Surjective (orbitalIndex (X := X)) :=
  fun k ↦ ⟨toTopologicalFullGroup (Multiplicative.ofAdd k), orbitalIndex_toTopologicalFullGroup k⟩

/-- The bundled orbital index homomorphism
`PaperLib.Dynamics.Flow.OrbitEquivalence.orbitalIndexHom` is surjective onto `Multiplicative ℤ`. -/
theorem orbitalIndexHom_surjective : Function.Surjective (orbitalIndexHom (X := X)) :=
  fun γ ↦ ⟨toTopologicalFullGroup γ, orbitalIndexHom_toTopologicalFullGroup γ⟩

/-- Global integer coboundary identity: under a minimal action,
`intOrbitCocycle g x - orbitalIndex g` equals the shift difference
`orbitalCoboundary g (Multiplicative.ofAdd 1 • x) - orbitalCoboundary g x`. -/
theorem intOrbitCocycle_sub_orbitalIndex [IsMinimal (Multiplicative ℤ) X]
    (g : topologicalFullGroup (Multiplicative ℤ) X) (x : X) :
    intOrbitCocycle g x - orbitalIndex g =
      orbitalCoboundary g (Multiplicative.ofAdd (1 : ℤ) • x) - orbitalCoboundary g x := by
  rw [← localOrbitalIndex_eq_orbitalIndex g x, intOrbitCocycle_sub_localOrbitalIndex]

end NonemptySpace

end GlobalOrbitalIndex

section IntegralFormula

private lemma integrable_cast_real_of_locallyConstant {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] (c : LocallyConstant X ℤ) :
    MeasureTheory.Integrable (fun x ↦ (c x : ℝ)) μ := by
  have hcont : Continuous fun x : X ↦ (c x : ℝ) :=
    (c.isLocallyConstant.comp ((↑) : ℤ → ℝ)).continuous
  refine ⟨hcont.measurable.aestronglyMeasurable,
    MeasureTheory.HasFiniteIntegral.of_bounded (C := (cocycleBound c : ℝ)) <|
      Filter.Eventually.of_forall fun x ↦ ?_⟩
  have hb := abs_apply_le_cocycleBound c x
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On a compact Borel space with a finite measure `μ`, the real-cast integer orbit cocycle of any
`g ∈ topologicalFullGroup (Multiplicative ℤ) X` is Bochner integrable. -/
theorem integrable_intOrbitCocycle [MulAction (Multiplicative ℤ) X]
    [IsTopologicallyFree (Multiplicative ℤ) X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsFiniteMeasure μ] (g : topologicalFullGroup (Multiplicative ℤ) X) :
    MeasureTheory.Integrable (fun x ↦ (intOrbitCocycle g x : ℝ)) μ :=
  integrable_cast_real_of_locallyConstant μ (intOrbitCocycle g)

/-- On a compact Borel space with a finite measure `μ`, the real-cast orbital coboundary of any
`g ∈ topologicalFullGroup (Multiplicative ℤ) X` is Bochner integrable. -/
theorem integrable_orbitalCoboundary [MulAction (Multiplicative ℤ) X]
    [ContinuousConstSMul (Multiplicative ℤ) X] [IsTopologicallyFree (Multiplicative ℤ) X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μ]
    (g : topologicalFullGroup (Multiplicative ℤ) X) :
    MeasureTheory.Integrable (fun x ↦ (orbitalCoboundary g x : ℝ)) μ :=
  integrable_cast_real_of_locallyConstant μ (orbitalCoboundary g)

/-- Integral formula for the Giordano–Putnam–Skau orbital index: for every `ℤ`-invariant Borel
probability measure `μ` on a nonempty compact space `X` with a minimal continuous topologically
free `ℤ`-action, the integral of `intOrbitCocycle g` with respect to `μ` equals `orbitalIndex g`. -/
theorem integral_intOrbitCocycle_eq_orbitalIndex [MulAction (Multiplicative ℤ) X]
    [ContinuousConstSMul (Multiplicative ℤ) X] [IsTopologicallyFree (Multiplicative ℤ) X]
    [Nonempty X] [IsMinimal (Multiplicative ℤ) X] (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.SMulInvariantMeasure (Multiplicative ℤ) X μ]
    (g : topologicalFullGroup (Multiplicative ℤ) X) :
    ∫ x, (intOrbitCocycle g x : ℝ) ∂μ = (orbitalIndex g : ℝ) := by
  -- Step 1: Use `ℤ`-invariance of `μ` to equate the integrals of the coboundary and its shift.
  let γ : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hmp_homeo : MeasureTheory.MeasurePreserving (Homeomorph.smul γ) μ μ :=
    (IsOrbitCocycle.smul γ (X := X)).measurePreserving
  have hmp : MeasureTheory.MeasurePreserving (Homeomorph.smul γ).toMeasurableEquiv μ μ :=
    hmp_homeo
  have hshift_int :
      ∫ x, (orbitalCoboundary g (γ • x) : ℝ) ∂μ = ∫ x, (orbitalCoboundary g x : ℝ) ∂μ :=
    hmp.integral_comp' (fun x ↦ (orbitalCoboundary g x : ℝ))
  have hfg : MeasureTheory.Integrable (fun x ↦ (orbitalCoboundary g x : ℝ)) μ :=
    integrable_orbitalCoboundary μ g
  have hfg_shift : MeasureTheory.Integrable (fun x ↦ (orbitalCoboundary g (γ • x) : ℝ)) μ :=
    (hmp.integrable_comp_emb (Homeomorph.smul γ).toMeasurableEquiv.measurableEmbedding).mpr hfg
  -- Step 2: Integrate the global coboundary decomposition and cancel the coboundary integrals.
  have hpt : ∀ x : X,
      (intOrbitCocycle g x : ℝ) =
        (orbitalIndex g : ℝ) +
          ((orbitalCoboundary g (γ • x) : ℝ) - (orbitalCoboundary g x : ℝ)) := by
    intro x
    have h := intOrbitCocycle_sub_orbitalIndex g x
    have h' : intOrbitCocycle g x =
        orbitalIndex g + (orbitalCoboundary g (γ • x) - orbitalCoboundary g x) := by
      dsimp only [γ]
      omega
    exact_mod_cast h'
  have hadd := MeasureTheory.integral_add (μ := μ)
    (MeasureTheory.integrable_const (orbitalIndex g : ℝ)) (hfg_shift.sub hfg)
  have hsub := MeasureTheory.integral_sub hfg_shift hfg
  calc
    ∫ x, (intOrbitCocycle g x : ℝ) ∂μ
      = ∫ x, ((orbitalIndex g : ℝ) +
          ((orbitalCoboundary g (γ • x) : ℝ) - (orbitalCoboundary g x : ℝ))) ∂μ :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ _, (orbitalIndex g : ℝ) ∂μ) +
          ∫ x, ((orbitalCoboundary g (γ • x) : ℝ) - (orbitalCoboundary g x : ℝ)) ∂μ := hadd
    _ = (orbitalIndex g : ℝ) := by
        rw [hsub, hshift_int, sub_self, add_zero, MeasureTheory.integral_const,
          MeasureTheory.probReal_univ, one_smul]

end IntegralFormula

section Examples

/-! ### Non-vacuity and sharpness examples -/

-- Joint non-vacuity on irrational circle rotation by `√2` on `UnitAddCircle`.
example :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (_ : MulAction (Multiplicative ℤ) X)
      (_ : ContinuousConstSMul (Multiplicative ℤ) X) (_ : IsTopologicallyFree (Multiplicative ℤ) X)
      (_ : Nonempty X) (_ : IsMinimal (Multiplicative ℤ) X)
      (μ : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure μ)
      (_ : MeasureTheory.SMulInvariantMeasure (Multiplicative ℤ) X μ), True := by
  let α : UnitAddCircle := (Real.sqrt 2 : ℝ)
  let _instMul : MulAction (Multiplicative ℤ) UnitAddCircle :=
    { smul := fun γ x ↦ (Multiplicative.toAdd γ : ℤ) • α + x
      one_smul := fun x ↦ by
        change (0 : ℤ) • α + x = x
        simp
      mul_smul := fun γ₁ γ₂ x ↦ by
        change (Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂ : ℤ) • α + x =
          (Multiplicative.toAdd γ₁ : ℤ) • α + ((Multiplicative.toAdd γ₂ : ℤ) • α + x)
        rw [add_zsmul, add_assoc] }
  have hcont : ContinuousConstSMul (Multiplicative ℤ) UnitAddCircle :=
    { continuous_const_smul := fun _ ↦ continuous_const_add _ }
  have hcancel : IsCancelSMul (Multiplicative ℤ) UnitAddCircle :=
    { right_cancel' := fun γ₁ γ₂ x h ↦ by
        have h' : (Multiplicative.toAdd γ₁ - Multiplicative.toAdd γ₂ : ℤ) • α = 0 := by
          rw [sub_zsmul]
          exact sub_eq_zero.mpr (add_right_cancel h)
        have hcoe : (((Multiplicative.toAdd γ₁ - Multiplicative.toAdd γ₂ : ℤ) * Real.sqrt 2 : ℝ) :
            UnitAddCircle) = 0 := by
          have hcoe' : ((Multiplicative.toAdd γ₁ - Multiplicative.toAdd γ₂ : ℤ) •
              QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) (Real.sqrt 2)) = 0 := h'
          rw [← map_zsmul, zsmul_eq_mul] at hcoe'
          exact hcoe'
        rw [AddCircle.coe_eq_zero_iff] at hcoe
        rcases hcoe with ⟨k, hk⟩
        simp only [zsmul_eq_mul, mul_one] at hk
        have hsub0 : Multiplicative.toAdd γ₁ - Multiplicative.toAdd γ₂ = 0 := by
          by_contra hne
          have hneR : ((Multiplicative.toAdd γ₁ - Multiplicative.toAdd γ₂ : ℤ) : ℝ) ≠ 0 :=
            Int.cast_ne_zero.mpr hne
          refine irrational_sqrt_two.ne_rational k
            (Multiplicative.toAdd γ₁ - Multiplicative.toAdd γ₂) ?_
          exact eq_div_of_mul_eq hneR (mul_comm _ (Real.sqrt 2) ▸ hk.symm)
        exact Multiplicative.toAdd.injective (sub_eq_zero.mp hsub0) }
  have hmin : IsMinimal (Multiplicative ℤ) UnitAddCircle :=
    { dense_orbit := fun x ↦ by
        have hd : DenseRange (fun n : ℤ ↦ n • (Real.sqrt 2 : UnitAddCircle)) :=
          AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
        have hd' : DenseRange (fun n : ℤ ↦ n • α + x) :=
          (Homeomorph.addRight x).surjective.denseRange.comp hd (Homeomorph.addRight x).continuous
        have heq : orbit (Multiplicative ℤ) x = Set.range (fun n : ℤ ↦ n • α + x) := by
          ext y
          simp only [mem_orbit_iff, Set.mem_range]
          exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨Multiplicative.toAdd γ, hγ⟩,
            fun ⟨n, hn⟩ ↦ ⟨Multiplicative.ofAdd n, hn⟩⟩
        rw [heq]
        exact hd' }
  have hprob : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume :
      MeasureTheory.Measure UnitAddCircle) :=
    ⟨by simp [AddCircle.measure_univ]⟩
  have hinv : MeasureTheory.SMulInvariantMeasure (Multiplicative ℤ) UnitAddCircle
      MeasureTheory.volume :=
    { measure_preimage_smul := fun γ s _ ↦ MeasureTheory.measure_preimage_add _ _ s }
  exact ⟨UnitAddCircle, inferInstance, inferInstance, inferInstance, inferInstance, _instMul,
    hcont, instIsTopologicallyFreeOfIsCancelSMul, inferInstance, hmin, MeasureTheory.volume,
    hprob, hinv, trivial⟩

-- Sharpness: the shift action of `Multiplicative ℤ` on discrete `ZMod 2` fails topological
-- freeness despite being continuous, compact, and minimal.
example :
    ∃ (τ : TopologicalSpace (ZMod 2)) (inst : MulAction (Multiplicative ℤ) (ZMod 2)),
      @ContinuousConstSMul (Multiplicative ℤ) (ZMod 2) τ inst.toSMul ∧
      @IsMinimal (Multiplicative ℤ) (ZMod 2) _ τ inst ∧
      ¬ @IsTopologicallyFree (Multiplicative ℤ) (ZMod 2) _ τ inst := by
  let τ : TopologicalSpace (ZMod 2) := ⊥
  let _instMul : MulAction (Multiplicative ℤ) (ZMod 2) :=
    { smul := fun (γ : Multiplicative ℤ) (x : ZMod 2) ↦
        ((Multiplicative.toAdd γ : ℤ) : ZMod 2) + x
      one_smul := fun x ↦ by
        change ((0 : ℤ) : ZMod 2) + x = x
        simp
      mul_smul := fun γ₁ γ₂ x ↦ by
        change ((Multiplicative.toAdd γ₁ + Multiplicative.toAdd γ₂ : ℤ) : ZMod 2) + x =
          ((Multiplicative.toAdd γ₁ : ℤ) : ZMod 2) +
            (((Multiplicative.toAdd γ₂ : ℤ) : ZMod 2) + x)
        simp [Int.cast_add, add_assoc] }
  have hcont : @ContinuousConstSMul (Multiplicative ℤ) (ZMod 2) τ _instMul.toSMul :=
    { continuous_const_smul := fun _ ↦ @continuous_bot (ZMod 2) (ZMod 2) _ τ }
  have hmin : @IsMinimal (Multiplicative ℤ) (ZMod 2) _ τ _instMul :=
    { dense_orbit := fun x ↦ by
        have hsurj : Function.Surjective (fun γ : Multiplicative ℤ ↦
            @HSMul.hSMul _ _ _ (@instHSMul _ _ _instMul.toSMul) γ x) := fun y ↦ by
          refine ⟨Multiplicative.ofAdd ((y - x).val : ℤ), ?_⟩
          change (((y - x).val : ℤ) : ZMod 2) + x = y
          simp
        have horb : @orbit (Multiplicative ℤ) (ZMod 2) _instMul.toSMul x = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun y ↦ hsurj y
        rw [horb]
        exact @dense_univ _ τ }
  have hnot : ¬ @IsTopologicallyFree (Multiplicative ℤ) (ZMod 2) _ τ _instMul := by
    intro htf
    have h2 : Multiplicative.ofAdd (2 : ℤ) ≠ (1 : Multiplicative ℤ) := by decide
    have hfix :
        @fixedBy (Multiplicative ℤ) (ZMod 2) _ _instMul (Multiplicative.ofAdd (2 : ℤ)) =
          Set.univ := by
      ext x
      simp only [mem_fixedBy, Set.mem_univ, iff_true]
      change ((2 : ℤ) : ZMod 2) + x = x
      have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [h2z, zero_add]
    have hmem : (0 : ZMod 2) ∈
        @interior (ZMod 2) τ
          (@fixedBy (Multiplicative ℤ) (ZMod 2) _ _instMul (Multiplicative.ofAdd (2 : ℤ))) := by
      rw [hfix, @interior_univ _ τ]
      trivial
    rw [@IsTopologicallyFree.interior_fixedBy_eq_empty _ _ _ τ _instMul htf _ h2] at hmem
    exact Set.notMem_empty _ hmem
  exact ⟨τ, _instMul, hcont, hmin, hnot⟩

end Examples

end PaperLib.Dynamics.Flow.OrbitEquivalence

end
