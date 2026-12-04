module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Compactification.StoneCech

import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Basic
import Mathlib.Data.PNat.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Basic

/-!
# Stone-Cech Ultrafilter Semigroups, the Ellis-Numakura Lemma, and Hindman's Theorem

This module develops the algebraic-topological theory of ultrafilter semigroups on discrete
semigroups via the Stone-Cech compactification, proves the Ellis-Numakura idempotent lemma for
compact Hausdorff right-topological semigroups, and derives the Galvin-Glazer proof of Hindman's
finite-sums theorem together with its Ramsey-type partition corollaries.

## Main Definitions

* `PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupMul` and
  `PaperLib.SetTheory.Ultrafilter.ultrafilterRightSemigroupAdd`: the right-topological semigroup
  operations on `Ultrafilter S` extending multiplication and addition on `S`.
* `PaperLib.SetTheory.Ultrafilter.ultrafilterHomeomorphStoneCech`: the canonical homeomorphism
  `Ultrafilter S ≃ₜ StoneCech S` for any discrete topological space `S`, carrying `pure x` to
  `stoneCechUnit x`.
* `PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupMul` and
  `PaperLib.SetTheory.Ultrafilter.stoneCechRightSemigroupAdd`: the transported right-topological
  semigroup operations on `StoneCech S`.
* `PaperLib.SetTheory.Ultrafilter.pnatFinsetSum` and
  `PaperLib.SetTheory.Ultrafilter.finiteSumSet`: nonempty finite sums of a sequence `x : ℕ → ℕ+`
  and the associated IP-set `FS(x) ⊆ ℕ+`.

## Main Results

* `PaperLib.SetTheory.Ultrafilter.ellisNumakura_compactSubsemigroup_idempotent` and
  `PaperLib.SetTheory.Ultrafilter.ellisNumakura_compactRightTopo_idempotent`: every nonempty
  compact Hausdorff right-topological semigroup (and every nonempty compact subsemigroup of a
  Hausdorff right-topological semigroup) contains an idempotent.
* `PaperLib.SetTheory.Ultrafilter.exists_ultrafilterRightSemigroupMul_idempotent` and
  `PaperLib.SetTheory.Ultrafilter.exists_ultrafilterRightSemigroupAdd_idempotent`: existence of
  idempotent ultrafilters on any nonempty semigroup or additive semigroup, with nonprincipality
  and cofinite-tail membership for additive idempotents on `ℕ+`.
* `PaperLib.SetTheory.Ultrafilter.galvinGlazer_extract_finiteSumSet_of_idempotent` and
  `PaperLib.SetTheory.Ultrafilter.galvinGlazer_hindman_finiteSumsTheorem`: the Galvin-Glazer
  extraction of monochromatic strictly increasing sequences of finite sums, yielding Hindman's
  finite-sums theorem on `ℕ+` and `ℕ`.
* `PaperLib.SetTheory.Ultrafilter.schur_monochromatic_sum_distinct`,
  `PaperLib.SetTheory.Ultrafilter.folkman_finite_monochromatic_sums`,
  `PaperLib.SetTheory.Ultrafilter.exists_idempotent_mem_iff_exists_finiteSumSet`, and
  `PaperLib.SetTheory.Ultrafilter.hindman_partition_regular_finiteSumSet`: Schur's theorem,
  Folkman's finite-sums theorem, the ultrafilter characterization of IP-sets, and partition
  regularity of finite-sum sets.
* Non-vacuity and sharpness witnesses for principal vs. nonprincipal idempotents, parity
  separation of finite-sum sets, and the necessity of compactness in the Ellis-Numakura lemma.

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.SetTheory.Ultrafilter

/-! ### Section 1: Stone-Cech Ultrafilter Semigroup -/

/-- The right-topological semigroup multiplication on `Ultrafilter S` extending a binary
multiplication on `S`, defined by `p * q = p.bind (fun x => q.map (fun y => x * y))`. -/
def ultrafilterRightSemigroupMul {S : Type*} [Mul S] (p q : Ultrafilter S) : Ultrafilter S :=
  p.bind fun x => q.map fun y => x * y

/-- Definitional unfolding of `ultrafilterRightSemigroupMul`. -/
theorem ultrafilterRightSemigroupMul_def {S : Type*} [Mul S] (p q : Ultrafilter S) :
    ultrafilterRightSemigroupMul p q = p.bind fun x => q.map fun y => x * y := by
  rfl

/-- The right-topological semigroup addition on `Ultrafilter S` extending a binary addition on `S`,
defined by `p + q = p.bind (fun x => q.map (fun y => x + y))`. -/
def ultrafilterRightSemigroupAdd {S : Type*} [Add S] (p q : Ultrafilter S) : Ultrafilter S :=
  p.bind fun x => q.map fun y => x + y

/-- Definitional unfolding of `ultrafilterRightSemigroupAdd`. -/
theorem ultrafilterRightSemigroupAdd_def {S : Type*} [Add S] (p q : Ultrafilter S) :
    ultrafilterRightSemigroupAdd p q = p.bind fun x => q.map fun y => x + y := by
  rfl

/-- Membership characterization for `ultrafilterRightSemigroupMul`. -/
@[simp, grind =]
theorem mem_ultrafilterRightSemigroupMul_iff {S : Type*} [Mul S]
    (p q : Ultrafilter S) (A : Set S) :
    A ∈ ultrafilterRightSemigroupMul p q ↔ {x : S | {y : S | x * y ∈ A} ∈ q} ∈ p :=
  Iff.rfl

/-- Membership characterization for `ultrafilterRightSemigroupAdd`. -/
@[simp, grind =]
theorem mem_ultrafilterRightSemigroupAdd_iff {S : Type*} [Add S]
    (p q : Ultrafilter S) (A : Set S) :
    A ∈ ultrafilterRightSemigroupAdd p q ↔ {x : S | {y : S | x + y ∈ A} ∈ q} ∈ p :=
  Iff.rfl

/-- Filter-eventually characterization for `ultrafilterRightSemigroupMul`. -/
theorem eventually_ultrafilterRightSemigroupMul_iff {S : Type*} [Mul S]
    (p q : Ultrafilter S) (P : S → Prop) :
    (∀ᶠ z in (ultrafilterRightSemigroupMul p q : Filter S), P z) ↔
      ∀ᶠ x in (p : Filter S), ∀ᶠ y in (q : Filter S), P (x * y) :=
  Iff.rfl

/-- Filter-eventually characterization for `ultrafilterRightSemigroupAdd`. -/
theorem eventually_ultrafilterRightSemigroupAdd_iff {S : Type*} [Add S]
    (p q : Ultrafilter S) (P : S → Prop) :
    (∀ᶠ z in (ultrafilterRightSemigroupAdd p q : Filter S), P z) ↔
      ∀ᶠ x in (p : Filter S), ∀ᶠ y in (q : Filter S), P (x + y) :=
  Iff.rfl

/-- Left multiplication by a principal ultrafilter acts as left translation. -/
@[simp, grind =]
theorem ultrafilterRightSemigroupMul_pure_left {S : Type*} [Mul S] (x : S) (q : Ultrafilter S) :
    ultrafilterRightSemigroupMul (pure x) q = q.map (x * ·) := by
  ext A
  simp [Ultrafilter.mem_map, Ultrafilter.mem_pure]
  rfl

/-- Right multiplication by a principal ultrafilter acts as right translation. -/
@[simp, grind =]
theorem ultrafilterRightSemigroupMul_pure_right {S : Type*} [Mul S] (p : Ultrafilter S) (y : S) :
    ultrafilterRightSemigroupMul p (pure y) = p.map (· * y) := by
  ext A
  simp [Ultrafilter.mem_map, Ultrafilter.mem_pure]
  rfl

/-- Multiplication of principal ultrafilters agrees with the multiplication on `S`. -/
theorem ultrafilterRightSemigroupMul_pure_pure {S : Type*} [Mul S] (x y : S) :
    ultrafilterRightSemigroupMul (pure x) (pure y) = pure (x * y) := by
  rw [ultrafilterRightSemigroupMul_pure_left, Ultrafilter.map_pure]

/-- Left addition by a principal ultrafilter acts as left translation. -/
@[simp, grind =]
theorem ultrafilterRightSemigroupAdd_pure_left {S : Type*} [Add S] (x : S) (q : Ultrafilter S) :
    ultrafilterRightSemigroupAdd (pure x) q = q.map (x + ·) := by
  ext A
  simp [Ultrafilter.mem_map, Ultrafilter.mem_pure]
  rfl

/-- Right addition by a principal ultrafilter acts as right translation. -/
@[simp, grind =]
theorem ultrafilterRightSemigroupAdd_pure_right {S : Type*} [Add S] (p : Ultrafilter S) (y : S) :
    ultrafilterRightSemigroupAdd p (pure y) = p.map (· + y) := by
  ext A
  simp [Ultrafilter.mem_map, Ultrafilter.mem_pure]
  rfl

/-- Addition of principal ultrafilters agrees with the addition on `S`. -/
theorem ultrafilterRightSemigroupAdd_pure_pure {S : Type*} [Add S] (x y : S) :
    ultrafilterRightSemigroupAdd (pure x) (pure y) = pure (x + y) := by
  rw [ultrafilterRightSemigroupAdd_pure_left, Ultrafilter.map_pure]

/-- Left identity law for `ultrafilterRightSemigroupMul` on a `MulOneClass`. -/
theorem ultrafilterRightSemigroupMul_one_left {S : Type*} [MulOneClass S] (q : Ultrafilter S) :
    ultrafilterRightSemigroupMul (pure 1) q = q := by
  rw [ultrafilterRightSemigroupMul_pure_left]
  simp [one_mul, Ultrafilter.map_id']

/-- Right identity law for `ultrafilterRightSemigroupMul` on a `MulOneClass`. -/
theorem ultrafilterRightSemigroupMul_one_right {S : Type*} [MulOneClass S] (p : Ultrafilter S) :
    ultrafilterRightSemigroupMul p (pure 1) = p := by
  rw [ultrafilterRightSemigroupMul_pure_right]
  simp [mul_one, Ultrafilter.map_id']

/-- Left identity law for `ultrafilterRightSemigroupAdd` on an `AddZeroClass`. -/
theorem ultrafilterRightSemigroupAdd_zero_left {S : Type*} [AddZeroClass S] (q : Ultrafilter S) :
    ultrafilterRightSemigroupAdd (pure 0) q = q := by
  rw [ultrafilterRightSemigroupAdd_pure_left]
  simp [zero_add, Ultrafilter.map_id']

/-- Right identity law for `ultrafilterRightSemigroupAdd` on an `AddZeroClass`. -/
theorem ultrafilterRightSemigroupAdd_zero_right {S : Type*} [AddZeroClass S] (p : Ultrafilter S) :
    ultrafilterRightSemigroupAdd p (pure 0) = p := by
  rw [ultrafilterRightSemigroupAdd_pure_right]
  simp [add_zero, Ultrafilter.map_id']

/-- Associativity of `ultrafilterRightSemigroupMul` for any semigroup `S`. -/
theorem ultrafilterRightSemigroupMul_assoc {S : Type*} [Semigroup S] (p q r : Ultrafilter S) :
    ultrafilterRightSemigroupMul (ultrafilterRightSemigroupMul p q) r =
      ultrafilterRightSemigroupMul p (ultrafilterRightSemigroupMul q r) := by
  ext A
  simp only [mem_ultrafilterRightSemigroupMul_iff, Set.mem_ofPred_eq, mul_assoc]

/-- Associativity of `ultrafilterRightSemigroupAdd` for any additive semigroup `S`. -/
theorem ultrafilterRightSemigroupAdd_assoc {S : Type*} [AddSemigroup S] (p q r : Ultrafilter S) :
    ultrafilterRightSemigroupAdd (ultrafilterRightSemigroupAdd p q) r =
      ultrafilterRightSemigroupAdd p (ultrafilterRightSemigroupAdd q r) := by
  ext A
  simp only [mem_ultrafilterRightSemigroupAdd_iff, Set.mem_ofPred_eq, add_assoc]

/-- Functoriality of `ultrafilterRightSemigroupMul` under multiplicative homomorphisms. -/
theorem map_ultrafilterRightSemigroupMul {S T : Type*} [Mul S] [Mul T] (f : S → T)
    (hf : ∀ x y : S, f (x * y) = f x * f y) (p q : Ultrafilter S) :
    (ultrafilterRightSemigroupMul p q).map f =
      ultrafilterRightSemigroupMul (p.map f) (q.map f) := by
  ext A
  simp only [Ultrafilter.mem_map, mem_ultrafilterRightSemigroupMul_iff]
  have hEq :
      {x : S | {y : S | x * y ∈ f ⁻¹' A} ∈ q} =
        f ⁻¹' {w : T | f ⁻¹' {z : T | w * z ∈ A} ∈ q} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hf]
    rfl
  rw [hEq]

/-- Functoriality of `ultrafilterRightSemigroupAdd` under additive homomorphisms. -/
theorem map_ultrafilterRightSemigroupAdd {S T : Type*} [Add S] [Add T] (f : S → T)
    (hf : ∀ x y : S, f (x + y) = f x + f y) (p q : Ultrafilter S) :
    (ultrafilterRightSemigroupAdd p q).map f =
      ultrafilterRightSemigroupAdd (p.map f) (q.map f) := by
  ext A
  simp only [Ultrafilter.mem_map, mem_ultrafilterRightSemigroupAdd_iff]
  have hEq :
      {x : S | {y : S | x + y ∈ f ⁻¹' A} ∈ q} =
        f ⁻¹' {w : T | f ⁻¹' {z : T | w + z ∈ A} ∈ q} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hf]
    rfl
  rw [hEq]

/-- Pushing ultrafilters forward along any map is continuous in the Stone-Cech topology. -/
theorem continuous_ultrafilter_map {S T : Type*} (f : S → T) :
    Continuous (Ultrafilter.map f) := by
  rw [ultrafilterBasis_is_basis.continuous_iff]
  rintro U ⟨A, rfl⟩
  have hpre : Ultrafilter.map f ⁻¹' {u : Ultrafilter T | A ∈ u} =
      {u : Ultrafilter S | f ⁻¹' A ∈ u} := by
    ext u
    simp [Ultrafilter.mem_map]
  rw [hpre]
  exact ultrafilter_isOpen_basic (f ⁻¹' A)

/-- Right-topological continuity of `ultrafilterRightSemigroupMul`: for every fixed `q`, the
map `p ↦ ultrafilterRightSemigroupMul p q` is continuous. -/
theorem continuous_ultrafilterRightSemigroupMul_left {S : Type*} [Mul S] (q : Ultrafilter S) :
    Continuous fun p : Ultrafilter S => ultrafilterRightSemigroupMul p q := by
  rw [ultrafilterBasis_is_basis.continuous_iff]
  rintro U ⟨A, rfl⟩
  have hpre : (fun p : Ultrafilter S => ultrafilterRightSemigroupMul p q) ⁻¹'
      {u : Ultrafilter S | A ∈ u} =
      {p : Ultrafilter S | {x : S | {y : S | x * y ∈ A} ∈ q} ∈ p} := by
    ext p
    simp [mem_ultrafilterRightSemigroupMul_iff]
  rw [hpre]
  exact ultrafilter_isOpen_basic _

/-- Right-topological continuity of `ultrafilterRightSemigroupAdd`: for every fixed `q`, the
map `p ↦ ultrafilterRightSemigroupAdd p q` is continuous. -/
theorem continuous_ultrafilterRightSemigroupAdd_left {S : Type*} [Add S] (q : Ultrafilter S) :
    Continuous fun p : Ultrafilter S => ultrafilterRightSemigroupAdd p q := by
  rw [ultrafilterBasis_is_basis.continuous_iff]
  rintro U ⟨A, rfl⟩
  have hpre : (fun p : Ultrafilter S => ultrafilterRightSemigroupAdd p q) ⁻¹'
      {u : Ultrafilter S | A ∈ u} =
      {p : Ultrafilter S | {x : S | {y : S | x + y ∈ A} ∈ q} ∈ p} := by
    ext p
    simp [mem_ultrafilterRightSemigroupAdd_iff]
  rw [hpre]
  exact ultrafilter_isOpen_basic _

/-- Left multiplication by a principal ultrafilter is continuous on `Ultrafilter S`. -/
theorem continuous_ultrafilterRightSemigroupMul_pure_left {S : Type*} [Mul S] (x : S) :
    Continuous fun q : Ultrafilter S => ultrafilterRightSemigroupMul (pure x) q := by
  have hfun : (fun q : Ultrafilter S => ultrafilterRightSemigroupMul (pure x) q) =
      Ultrafilter.map (x * ·) := by
    funext q
    exact ultrafilterRightSemigroupMul_pure_left x q
  rw [hfun]
  exact continuous_ultrafilter_map (x * ·)

/-- Left addition by a principal ultrafilter is continuous on `Ultrafilter S`. -/
theorem continuous_ultrafilterRightSemigroupAdd_pure_left {S : Type*} [Add S] (x : S) :
    Continuous fun q : Ultrafilter S => ultrafilterRightSemigroupAdd (pure x) q := by
  have hfun : (fun q : Ultrafilter S => ultrafilterRightSemigroupAdd (pure x) q) =
      Ultrafilter.map (x + ·) := by
    funext q
    exact ultrafilterRightSemigroupAdd_pure_left x q
  rw [hfun]
  exact continuous_ultrafilter_map (x + ·)

/-- Canonical homeomorphism `Ultrafilter S ≃ₜ StoneCech S` for any discrete topological space `S`,
mapping each principal ultrafilter `pure x` to `stoneCechUnit x`. -/
noncomputable def ultrafilterHomeomorphStoneCech {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] : Ultrafilter S ≃ₜ StoneCech S where
  toFun := Ultrafilter.extend (stoneCechUnit : S → StoneCech S)
  invFun := stoneCechExtend (continuous_of_discreteTopology (f := (pure : S → Ultrafilter S)))
  left_inv := by
    let hpure : Continuous (pure : S → Ultrafilter S) := continuous_of_discreteTopology
    have hcomp :
        (stoneCechExtend hpure ∘ Ultrafilter.extend (stoneCechUnit : S → StoneCech S)) = id := by
      apply denseRange_pure.equalizer
      · exact (continuous_stoneCechExtend hpure).comp (continuous_ultrafilter_extend _)
      · exact continuous_id
      · funext x
        simp [ultrafilter_extend_pure, stoneCechExtend_stoneCechUnit]
    intro u
    exact congrFun hcomp u
  right_inv := by
    let hpure : Continuous (pure : S → Ultrafilter S) := continuous_of_discreteTopology
    have hcomp :
        (Ultrafilter.extend (stoneCechUnit : S → StoneCech S) ∘ stoneCechExtend hpure) = id := by
      apply stoneCech_hom_ext
      · exact (continuous_ultrafilter_extend _).comp (continuous_stoneCechExtend hpure)
      · exact continuous_id
      · funext x
        simp [stoneCechExtend_stoneCechUnit, ultrafilter_extend_pure]
    intro p
    exact congrFun hcomp p
  continuous_toFun := continuous_ultrafilter_extend _
  continuous_invFun := continuous_stoneCechExtend _

/-- Definitional unfolding of the forward map of `ultrafilterHomeomorphStoneCech`. -/
theorem ultrafilterHomeomorphStoneCech_apply_def {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] (u : Ultrafilter S) :
    ultrafilterHomeomorphStoneCech u = Ultrafilter.extend (stoneCechUnit : S → StoneCech S) u := by
  rfl

/-- `ultrafilterHomeomorphStoneCech` sends `pure x` to `stoneCechUnit x`. -/
@[simp, grind =]
theorem ultrafilterHomeomorphStoneCech_pure {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] (x : S) :
    ultrafilterHomeomorphStoneCech (pure x) = stoneCechUnit x :=
  ultrafilter_extend_pure stoneCechUnit x

/-- The inverse of `ultrafilterHomeomorphStoneCech` sends `stoneCechUnit x` to `pure x`. -/
@[simp, grind =]
theorem ultrafilterHomeomorphStoneCech_symm_stoneCechUnit {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] (x : S) :
    ultrafilterHomeomorphStoneCech.symm (stoneCechUnit x) = pure x :=
  stoneCechExtend_stoneCechUnit (continuous_of_discreteTopology (f := (pure : S → Ultrafilter S))) x

/-- The right-topological semigroup multiplication on `StoneCech S` transported from
`Ultrafilter S` along `ultrafilterHomeomorphStoneCech`. -/
noncomputable def stoneCechRightSemigroupMul {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [Mul S] (p q : StoneCech S) : StoneCech S :=
  ultrafilterHomeomorphStoneCech
    (ultrafilterRightSemigroupMul
      (ultrafilterHomeomorphStoneCech.symm p)
      (ultrafilterHomeomorphStoneCech.symm q))

/-- Definitional unfolding of `stoneCechRightSemigroupMul`. -/
theorem stoneCechRightSemigroupMul_def {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [Mul S] (p q : StoneCech S) :
    stoneCechRightSemigroupMul p q =
      ultrafilterHomeomorphStoneCech
        (ultrafilterRightSemigroupMul
          (ultrafilterHomeomorphStoneCech.symm p)
          (ultrafilterHomeomorphStoneCech.symm q)) := by
  rfl

/-- The right-topological semigroup addition on `StoneCech S` transported from
`Ultrafilter S` along `ultrafilterHomeomorphStoneCech`. -/
noncomputable def stoneCechRightSemigroupAdd {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [Add S] (p q : StoneCech S) : StoneCech S :=
  ultrafilterHomeomorphStoneCech
    (ultrafilterRightSemigroupAdd
      (ultrafilterHomeomorphStoneCech.symm p)
      (ultrafilterHomeomorphStoneCech.symm q))

/-- Definitional unfolding of `stoneCechRightSemigroupAdd`. -/
theorem stoneCechRightSemigroupAdd_def {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [Add S] (p q : StoneCech S) :
    stoneCechRightSemigroupAdd p q =
      ultrafilterHomeomorphStoneCech
        (ultrafilterRightSemigroupAdd
          (ultrafilterHomeomorphStoneCech.symm p)
          (ultrafilterHomeomorphStoneCech.symm q)) := by
  rfl

/-- `stoneCechRightSemigroupMul` extends multiplication on the embedded copy of `S`. -/
@[simp, grind =]
theorem stoneCechRightSemigroupMul_unit {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [Mul S] (x y : S) :
    stoneCechRightSemigroupMul (stoneCechUnit x) (stoneCechUnit y) = stoneCechUnit (x * y) := by
  simp [stoneCechRightSemigroupMul_def]

/-- `stoneCechRightSemigroupAdd` extends addition on the embedded copy of `S`. -/
@[simp, grind =]
theorem stoneCechRightSemigroupAdd_unit {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [Add S] (x y : S) :
    stoneCechRightSemigroupAdd (stoneCechUnit x) (stoneCechUnit y) = stoneCechUnit (x + y) := by
  simp [stoneCechRightSemigroupAdd_def]

/-- Associativity of `stoneCechRightSemigroupMul` for a discrete semigroup `S`. -/
theorem stoneCechRightSemigroupMul_assoc {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [Semigroup S] (p q r : StoneCech S) :
    stoneCechRightSemigroupMul (stoneCechRightSemigroupMul p q) r =
      stoneCechRightSemigroupMul p (stoneCechRightSemigroupMul q r) := by
  simp only [stoneCechRightSemigroupMul_def, Homeomorph.symm_apply_apply,
    ultrafilterRightSemigroupMul_assoc]

/-- Associativity of `stoneCechRightSemigroupAdd` for a discrete additive semigroup `S`. -/
theorem stoneCechRightSemigroupAdd_assoc {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [AddSemigroup S] (p q r : StoneCech S) :
    stoneCechRightSemigroupAdd (stoneCechRightSemigroupAdd p q) r =
      stoneCechRightSemigroupAdd p (stoneCechRightSemigroupAdd q r) := by
  simp only [stoneCechRightSemigroupAdd_def, Homeomorph.symm_apply_apply,
    ultrafilterRightSemigroupAdd_assoc]

/-- Right-topological continuity of `stoneCechRightSemigroupMul`. -/
theorem continuous_stoneCechRightSemigroupMul_left {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] [Mul S] (q : StoneCech S) :
    Continuous fun p : StoneCech S => stoneCechRightSemigroupMul p q := by
  unfold stoneCechRightSemigroupMul
  exact ultrafilterHomeomorphStoneCech.continuous.comp
    ((continuous_ultrafilterRightSemigroupMul_left _).comp
      ultrafilterHomeomorphStoneCech.symm.continuous)

/-- Right-topological continuity of `stoneCechRightSemigroupAdd`. -/
theorem continuous_stoneCechRightSemigroupAdd_left {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] [Add S] (q : StoneCech S) :
    Continuous fun p : StoneCech S => stoneCechRightSemigroupAdd p q := by
  unfold stoneCechRightSemigroupAdd
  exact ultrafilterHomeomorphStoneCech.continuous.comp
    ((continuous_ultrafilterRightSemigroupAdd_left _).comp
      ultrafilterHomeomorphStoneCech.symm.continuous)

/-- Left multiplication by `stoneCechUnit x` is continuous on `StoneCech S`. -/
theorem continuous_stoneCechRightSemigroupMul_unit_left {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] [Mul S] (x : S) :
    Continuous fun q : StoneCech S => stoneCechRightSemigroupMul (stoneCechUnit x) q := by
  have hfun :
      (fun q : StoneCech S => stoneCechRightSemigroupMul (stoneCechUnit x) q) =
        fun q : StoneCech S =>
          ultrafilterHomeomorphStoneCech
            (ultrafilterRightSemigroupMul (pure x) (ultrafilterHomeomorphStoneCech.symm q)) := by
    funext q
    simp [stoneCechRightSemigroupMul_def]
  rw [hfun]
  exact ultrafilterHomeomorphStoneCech.continuous.comp
    ((continuous_ultrafilterRightSemigroupMul_pure_left x).comp
      ultrafilterHomeomorphStoneCech.symm.continuous)

/-- Left addition by `stoneCechUnit x` is continuous on `StoneCech S`. -/
theorem continuous_stoneCechRightSemigroupAdd_unit_left {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] [Add S] (x : S) :
    Continuous fun q : StoneCech S => stoneCechRightSemigroupAdd (stoneCechUnit x) q := by
  have hfun :
      (fun q : StoneCech S => stoneCechRightSemigroupAdd (stoneCechUnit x) q) =
        fun q : StoneCech S =>
          ultrafilterHomeomorphStoneCech
            (ultrafilterRightSemigroupAdd (pure x) (ultrafilterHomeomorphStoneCech.symm q)) := by
    funext q
    simp [stoneCechRightSemigroupAdd_def]
  rw [hfun]
  exact ultrafilterHomeomorphStoneCech.continuous.comp
    ((continuous_ultrafilterRightSemigroupAdd_pure_left x).comp
      ultrafilterHomeomorphStoneCech.symm.continuous)

/-! ### Section 2: Ellis-Numakura Idempotent Lemma -/

/-- The Ellis-Numakura lemma for compact subsemigroups: any nonempty compact subset `K` of a
Hausdorff space that is closed under an associative right-topological binary operation `op`
contains an idempotent element `e ∈ K` satisfying `op e e = e`. -/
theorem ellisNumakura_compactSubsemigroup_idempotent {T : Type*} [TopologicalSpace T] [T2Space T]
    (op : T → T → T) (hop_assoc : ∀ x y z : T, op (op x y) z = op x (op y z))
    (hop_cont : ∀ q : T, Continuous fun p : T => op p q)
    {K : Set T} (hK_ne : K.Nonempty) (hK_compact : IsCompact K)
    (hK_sub : ∀ p ∈ K, ∀ q ∈ K, op p q ∈ K) :
    ∃ e ∈ K, op e e = e := by
  let S : Set (Set T) :=
    {M : Set T | M ⊆ K ∧ M.Nonempty ∧ IsClosed M ∧ ∀ p ∈ M, ∀ q ∈ M, op p q ∈ M}
  have hK_mem : K ∈ S := ⟨Set.Subset.rfl, hK_ne, hK_compact.isClosed, hK_sub⟩
  have hchain :
      ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ M ∈ c, lb ⊆ M := by
    intro c hc_sub hc_chain hc_ne
    refine ⟨⋂₀ c, ?_, fun M hM => Set.sInter_subset_of_mem hM⟩
    obtain ⟨M₀, hM₀⟩ := hc_ne
    have hL_sub_K : ⋂₀ c ⊆ K := (Set.sInter_subset_of_mem hM₀).trans (hc_sub hM₀).1
    have hL_closed : IsClosed (⋂₀ c) := isClosed_sInter fun M hM => (hc_sub hM).2.2.1
    have hL_sub_op : ∀ p ∈ ⋂₀ c, ∀ q ∈ ⋂₀ c, op p q ∈ ⋂₀ c := by
      intro p hp q hq M hM
      exact (hc_sub hM).2.2.2 p (hp M hM) q (hq M hM)
    have hdir : DirectedOn (· ⊇ ·) c := by
      intro M₁ hM₁ M₂ hM₂
      by_cases hEq : M₁ = M₂
      · exact ⟨M₁, hM₁, Set.Subset.rfl, hEq ▸ Set.Subset.rfl⟩
      · rcases hc_chain hM₁ hM₂ hEq with h12 | h21
        · exact ⟨M₁, hM₁, Set.Subset.rfl, h12⟩
        · exact ⟨M₂, hM₂, h21, Set.Subset.rfl⟩
    have : Nonempty c := ⟨⟨M₀, hM₀⟩⟩
    have hL_ne : (⋂₀ c).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir
        (fun M hM => (hc_sub hM).2.1)
        (fun M hM => hK_compact.of_isClosed_subset (hc_sub hM).2.2.1 (hc_sub hM).1)
        (fun M hM => (hc_sub hM).2.2.1)
    exact ⟨hL_sub_K, hL_ne, hL_closed, hL_sub_op⟩
  obtain ⟨M, -, hM_mem, hM_min⟩ := zorn_superset_nonempty S hchain K hK_mem
  have hM_sub_K : M ⊆ K := hM_mem.1
  have hM_ne : M.Nonempty := hM_mem.2.1
  have hM_closed : IsClosed M := hM_mem.2.2.1
  have hM_op : ∀ p ∈ M, ∀ q ∈ M, op p q ∈ M := hM_mem.2.2.2
  have hM_compact : IsCompact M := hK_compact.of_isClosed_subset hM_closed hM_sub_K
  obtain ⟨e, heM⟩ := hM_ne
  let M₁ : Set T := (fun p => op p e) '' M
  have hM₁_sub_M : M₁ ⊆ M := by
    rintro _ ⟨p, hpM, rfl⟩
    exact hM_op p hpM e heM
  have hM₁_mem : M₁ ∈ S := by
    refine ⟨hM₁_sub_M.trans hM_sub_K, ⟨op e e, e, heM, rfl⟩,
      (hM_compact.image (hop_cont e)).isClosed, ?_⟩
    rintro _ ⟨a, haM, rfl⟩ _ ⟨b, hbM, rfl⟩
    refine ⟨op (op a e) b, hM_op (op a e) (hM_op a haM e heM) b hbM, ?_⟩
    exact hop_assoc (op a e) b e
  have hM₁_eq : M₁ = M := Set.Subset.antisymm hM₁_sub_M (hM_min hM₁_mem hM₁_sub_M)
  have he_in_M₁ : e ∈ M₁ := hM₁_eq.symm ▸ heM
  obtain ⟨x, hxM, hxe⟩ := he_in_M₁
  let M₂ : Set T := {p ∈ M | op p e = e}
  have hM₂_sub_M : M₂ ⊆ M := fun _ hp => hp.1
  have hM₂_closed : IsClosed M₂ :=
    hM_closed.inter (isClosed_singleton.preimage (hop_cont e))
  have hM₂_op : ∀ p ∈ M₂, ∀ q ∈ M₂, op p q ∈ M₂ := by
    intro p hp q hq
    refine ⟨hM_op p hp.1 q hq.1, ?_⟩
    rw [hop_assoc, hq.2, hp.2]
  have hM₂_mem : M₂ ∈ S :=
    ⟨hM₂_sub_M.trans hM_sub_K, ⟨x, hxM, hxe⟩, hM₂_closed, hM₂_op⟩
  have hM₂_eq : M₂ = M := Set.Subset.antisymm hM₂_sub_M (hM_min hM₂_mem hM₂_sub_M)
  have he_in_M₂ : e ∈ M₂ := hM₂_eq.symm ▸ heM
  exact ⟨e, hM_sub_K heM, he_in_M₂.2⟩

/-- The Ellis-Numakura idempotent lemma for compact Hausdorff right-topological semigroups. -/
theorem ellisNumakura_compactRightTopo_idempotent {T : Type*} [TopologicalSpace T] [T2Space T]
    [CompactSpace T] [Nonempty T] [Semigroup T]
    (hcont : ∀ q : T, Continuous fun p : T => p * q) :
    ∃ e : T, e * e = e := by
  obtain ⟨e, -, he⟩ :=
    ellisNumakura_compactSubsemigroup_idempotent (· * ·) mul_assoc hcont
      Set.univ_nonempty isCompact_univ (fun _ _ _ _ => trivial)
  exact ⟨e, he⟩

/-- Additive counterpart of the Ellis-Numakura idempotent lemma. -/
theorem ellisNumakura_compactRightTopo_add_idempotent {T : Type*} [TopologicalSpace T] [T2Space T]
    [CompactSpace T] [Nonempty T] [AddSemigroup T]
    (hcont : ∀ q : T, Continuous fun p : T => p + q) :
    ∃ e : T, e + e = e := by
  obtain ⟨e, -, he⟩ :=
    ellisNumakura_compactSubsemigroup_idempotent (· + ·) add_assoc hcont
      Set.univ_nonempty isCompact_univ (fun _ _ _ _ => trivial)
  exact ⟨e, he⟩

/-- Every nonempty semigroup `S` admits a multiplicative idempotent ultrafilter in `Ultrafilter S`.
-/
theorem exists_ultrafilterRightSemigroupMul_idempotent {S : Type*} [Semigroup S] [Nonempty S] :
    ∃ e : Ultrafilter S, ultrafilterRightSemigroupMul e e = e := by
  obtain ⟨e, -, he⟩ :=
    ellisNumakura_compactSubsemigroup_idempotent (T := Ultrafilter S) ultrafilterRightSemigroupMul
      ultrafilterRightSemigroupMul_assoc continuous_ultrafilterRightSemigroupMul_left
      Set.univ_nonempty isCompact_univ (fun _ _ _ _ => trivial)
  exact ⟨e, he⟩

/-- Every nonempty additive semigroup `S` admits an additive idempotent ultrafilter in
`Ultrafilter S`. -/
theorem exists_ultrafilterRightSemigroupAdd_idempotent {S : Type*} [AddSemigroup S] [Nonempty S] :
    ∃ e : Ultrafilter S, ultrafilterRightSemigroupAdd e e = e := by
  obtain ⟨e, -, he⟩ :=
    ellisNumakura_compactSubsemigroup_idempotent (T := Ultrafilter S) ultrafilterRightSemigroupAdd
      ultrafilterRightSemigroupAdd_assoc continuous_ultrafilterRightSemigroupAdd_left
      Set.univ_nonempty isCompact_univ (fun _ _ _ _ => trivial)
  exact ⟨e, he⟩

/-- Every nonempty discrete semigroup `S` admits an idempotent in `StoneCech S`. -/
theorem exists_stoneCechRightSemigroupMul_idempotent {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] [Semigroup S] [Nonempty S] :
    ∃ e : StoneCech S, stoneCechRightSemigroupMul e e = e := by
  obtain ⟨e, he⟩ := exists_ultrafilterRightSemigroupMul_idempotent (S := S)
  refine ⟨ultrafilterHomeomorphStoneCech e, ?_⟩
  simp [stoneCechRightSemigroupMul_def, he]

/-- Every nonempty discrete additive semigroup `S` admits an idempotent in `StoneCech S`. -/
theorem exists_stoneCechRightSemigroupAdd_idempotent {S : Type*} [TopologicalSpace S]
    [DiscreteTopology S] [AddSemigroup S] [Nonempty S] :
    ∃ e : StoneCech S, stoneCechRightSemigroupAdd e e = e := by
  obtain ⟨e, he⟩ := exists_ultrafilterRightSemigroupAdd_idempotent (S := S)
  refine ⟨ultrafilterHomeomorphStoneCech e, ?_⟩
  simp [stoneCechRightSemigroupAdd_def, he]

/-- Every additive idempotent ultrafilter on `ℕ+` is nonprincipal. -/
theorem idempotent_pnat_not_pure (e : Ultrafilter ℕ+)
    (he : ultrafilterRightSemigroupAdd e e = e) (n : ℕ+) :
    e ≠ pure n := by
  intro hEq
  rw [hEq, ultrafilterRightSemigroupAdd_pure_pure] at he
  have hadd : n + n = n := Ultrafilter.pure_injective he
  exact (PNat.lt_add_right n n).ne' hadd

/-- Every additive idempotent ultrafilter on `ℕ+` refines the cofinite filter. -/
theorem idempotent_pnat_le_cofinite (e : Ultrafilter ℕ+)
    (he : ultrafilterRightSemigroupAdd e e = e) :
    (e : Filter ℕ+) ≤ Filter.cofinite := by
  rcases Ultrafilter.le_cofinite_or_eq_pure e with hcof | ⟨n, hn⟩
  · exact hcof
  · exact (idempotent_pnat_not_pure e he n hn).elim

/-- No finite subset of `ℕ+` belongs to an additive idempotent ultrafilter on `ℕ+`. -/
theorem idempotent_pnat_notMem_of_finite (e : Ultrafilter ℕ+)
    (he : ultrafilterRightSemigroupAdd e e = e) {s : Set ℕ+} (hs : s.Finite) :
    s ∉ e := by
  have hcompl : sᶜ ∈ e := idempotent_pnat_le_cofinite e he (by
    rw [Filter.mem_cofinite, compl_compl]
    exact hs)
  exact Ultrafilter.compl_mem_iff_notMem.mp hcompl

/-- Every cofinite upper tail `{n : ℕ+ | N < n}` belongs to every additive idempotent ultrafilter
on `ℕ+`. -/
theorem idempotent_pnat_tail_mem (e : Ultrafilter ℕ+)
    (he : ultrafilterRightSemigroupAdd e e = e) (N : ℕ+) :
    {n : ℕ+ | N < n} ∈ e := by
  apply idempotent_pnat_le_cofinite e he
  rw [Filter.mem_cofinite]
  have hcompl : {n : ℕ+ | N < n}ᶜ = Set.Iic N := by
    ext n
    simp [Set.mem_Iic]
  rw [hcompl]
  have hsub : Set.Iic N ⊆ (fun k : ℕ => Nat.succPNat k) '' (Set.Iic (N : ℕ)) := by
    intro n hn
    refine ⟨n.natPred, ?_, ?_⟩
    · have h1 : n.natPred < (n : ℕ) := by
        have := PNat.natPred_add_one n
        omega
      exact le_trans h1.le hn
    · apply PNat.coe_inj.mp
      have := PNat.natPred_add_one n
      simp [Nat.succPNat, this]
  exact ((Set.finite_Iic (N : ℕ)).image Nat.succPNat).subset hsub

/-! ### Section 3: Galvin-Glazer Proof of Hindman's Finite-Sums Theorem -/

/-- The positive-integer sum of a sequence `x : ℕ → ℕ+` over a nonempty finite index set `F`. -/
def pnatFinsetSum (x : ℕ → ℕ+) (F : Finset ℕ) (hF : F.Nonempty) : ℕ+ :=
  ⟨∑ i ∈ F, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hF⟩

/-- Definitional unfolding of `pnatFinsetSum`. -/
theorem pnatFinsetSum_def (x : ℕ → ℕ+) (F : Finset ℕ) (hF : F.Nonempty) :
    pnatFinsetSum x F hF = ⟨∑ i ∈ F, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hF⟩ := by
  rfl

/-- Coercion of `pnatFinsetSum` to `ℕ`. -/
@[simp, grind =]
theorem coe_pnatFinsetSum (x : ℕ → ℕ+) (F : Finset ℕ) (hF : F.Nonempty) :
    (pnatFinsetSum x F hF : ℕ) = ∑ i ∈ F, (x i : ℕ) := by
  rfl

/-- `pnatFinsetSum` over a singleton finset evaluates to that term. -/
@[simp, grind =]
theorem pnatFinsetSum_singleton (x : ℕ → ℕ+) (i : ℕ) :
    pnatFinsetSum x {i} (Finset.singleton_nonempty i) = x i := by
  apply PNat.coe_inj.mp
  simp

/-- `pnatFinsetSum` over `insert i F` splits off `x i` when `i ∉ F` and `F` is nonempty. -/
theorem pnatFinsetSum_insert (x : ℕ → ℕ+) {i : ℕ} {F : Finset ℕ}
    (hi : i ∉ F) (hF : F.Nonempty) :
    pnatFinsetSum x (insert i F) (Finset.insert_nonempty i F) = x i + pnatFinsetSum x F hF := by
  apply PNat.coe_inj.mp
  simp [Finset.sum_insert hi, PNat.add_coe]

/-- `pnatFinsetSum` over a disjoint union of nonempty finsets equals the sum of the two sums. -/
theorem pnatFinsetSum_union_disjoint (x : ℕ → ℕ+) {F G : Finset ℕ}
    (hFG : Disjoint F G) (hF : F.Nonempty) (hG : G.Nonempty) :
    pnatFinsetSum x (F ∪ G) (hF.mono Finset.subset_union_left) =
      pnatFinsetSum x F hF + pnatFinsetSum x G hG := by
  apply PNat.coe_inj.mp
  simp [Finset.sum_union hFG, PNat.add_coe]

/-- Congruence of `pnatFinsetSum` for sequences agreeing on `F`. -/
theorem pnatFinsetSum_congr {x y : ℕ → ℕ+} {F : Finset ℕ} (hF : F.Nonempty)
    (hxy : ∀ i ∈ F, x i = y i) :
    pnatFinsetSum x F hF = pnatFinsetSum y F hF := by
  apply PNat.coe_inj.mp
  simp only [coe_pnatFinsetSum]
  exact Finset.sum_congr rfl fun i hi => congrArg (fun n : ℕ+ => (n : ℕ)) (hxy i hi)

/-- Index-shifting identity for `pnatFinsetSum`. -/
theorem pnatFinsetSum_shift (x : ℕ → ℕ+) (k : ℕ) (F : Finset ℕ) (hF : F.Nonempty) :
    pnatFinsetSum (fun i => x (k + i)) F hF =
      pnatFinsetSum x (F.image (k + ·)) (hF.image (k + ·)) := by
  apply PNat.coe_inj.mp
  simp only [coe_pnatFinsetSum]
  rw [Finset.sum_image]
  intro a _ b _ hab
  exact Nat.add_left_cancel hab

/-- The set `FS(x) ⊆ ℕ+` of all nonempty finite sums of a sequence `x : ℕ → ℕ+`. -/
def finiteSumSet (x : ℕ → ℕ+) : Set ℕ+ :=
  {s : ℕ+ | ∃ (F : Finset ℕ) (hF : F.Nonempty), pnatFinsetSum x F hF = s}

/-- Definitional unfolding of `finiteSumSet`. -/
theorem finiteSumSet_def (x : ℕ → ℕ+) :
    finiteSumSet x = {s : ℕ+ | ∃ (F : Finset ℕ) (hF : F.Nonempty), pnatFinsetSum x F hF = s} := by
  rfl

/-- Membership characterization for `finiteSumSet`. -/
@[grind =]
theorem mem_finiteSumSet_iff (x : ℕ → ℕ+) (s : ℕ+) :
    s ∈ finiteSumSet x ↔ ∃ (F : Finset ℕ) (hF : F.Nonempty), pnatFinsetSum x F hF = s :=
  Iff.rfl

/-- Every term `x i` belongs to `finiteSumSet x`. -/
theorem apply_mem_finiteSumSet (x : ℕ → ℕ+) (i : ℕ) : x i ∈ finiteSumSet x :=
  ⟨{i}, Finset.singleton_nonempty i, pnatFinsetSum_singleton x i⟩

/-- Every nonempty finite sum of `x` belongs to `finiteSumSet x`. -/
theorem pnatFinsetSum_mem_finiteSumSet (x : ℕ → ℕ+) (F : Finset ℕ) (hF : F.Nonempty) :
    pnatFinsetSum x F hF ∈ finiteSumSet x :=
  ⟨F, hF, rfl⟩

/-- Private helper: from `B ∈ e` for an additive idempotent `e : Ultrafilter ℕ+` and any lower
bound `bound`, extract an element `n ∈ B` strictly above `bound` together with a shrinking set
`B' ∈ e` such that `B' ⊆ B` and `n + m ∈ B` for all `m ∈ B'`. -/
private theorem galvinGlazer_step_above {e : Ultrafilter ℕ+}
    (he : ultrafilterRightSemigroupAdd e e = e) {B : Set ℕ+} (hB : B ∈ e) (bound : ℕ+) :
    ∃ (n : ℕ+) (B' : Set ℕ+),
      bound < n ∧ n ∈ B ∧ B' ∈ e ∧ B' ⊆ B ∧ ∀ m ∈ B', n + m ∈ B := by
  let Bstar : Set ℕ+ := {n : ℕ+ | {m : ℕ+ | n + m ∈ B} ∈ e}
  have hBstar : Bstar ∈ e := by
    have hmem : B ∈ ultrafilterRightSemigroupAdd e e := he.symm ▸ hB
    exact (mem_ultrafilterRightSemigroupAdd_iff e e B).mp hmem
  have htail : {n : ℕ+ | bound < n} ∈ e := idempotent_pnat_tail_mem e he bound
  have hinter : (B ∩ Bstar ∩ {n : ℕ+ | bound < n}) ∈ e :=
    Filter.inter_mem (Filter.inter_mem hB hBstar) htail
  obtain ⟨n, ⟨hnB, hnStar⟩, hnGt⟩ := Ultrafilter.nonempty_of_mem hinter
  refine ⟨n, B ∩ {m : ℕ+ | n + m ∈ B}, hnGt, hnB, Filter.inter_mem hB hnStar,
    Set.inter_subset_left, fun m hm => hm.2⟩

/-- Private helper: initial Galvin-Glazer extraction step without lower bound. -/
private theorem galvinGlazer_step_init {e : Ultrafilter ℕ+}
    (he : ultrafilterRightSemigroupAdd e e = e) {B : Set ℕ+} (hB : B ∈ e) :
    ∃ (n : ℕ+) (B' : Set ℕ+),
      n ∈ B ∧ B' ∈ e ∧ B' ⊆ B ∧ ∀ m ∈ B', n + m ∈ B := by
  let Bstar : Set ℕ+ := {n : ℕ+ | {m : ℕ+ | n + m ∈ B} ∈ e}
  have hBstar : Bstar ∈ e := by
    have hmem : B ∈ ultrafilterRightSemigroupAdd e e := he.symm ▸ hB
    exact (mem_ultrafilterRightSemigroupAdd_iff e e B).mp hmem
  obtain ⟨n, hnB, hnStar⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hB hBstar)
  exact ⟨n, B ∩ {m : ℕ+ | n + m ∈ B}, hnB, Filter.inter_mem hB hnStar,
    Set.inter_subset_left, fun m hm => hm.2⟩

/-- Private state carried along the Galvin-Glazer inductive construction. -/
private structure GalvinGlazerState (e : Ultrafilter ℕ+) where
  term : ℕ+
  nextSet : Set ℕ+
  hnext : nextSet ∈ e

/-- The Galvin-Glazer inductive extraction lemma: every member `A` of an additive idempotent
ultrafilter `e : Ultrafilter ℕ+` contains the finite-sum set `finiteSumSet x` of a strictly
increasing sequence `x : ℕ → ℕ+`. -/
theorem galvinGlazer_extract_finiteSumSet_of_idempotent {e : Ultrafilter ℕ+}
    (he : ultrafilterRightSemigroupAdd e e = e) {A : Set ℕ+} (hA : A ∈ e) :
    ∃ x : ℕ → ℕ+, StrictMono x ∧ finiteSumSet x ⊆ A := by
  let initChoice := galvinGlazer_step_init he hA
  let s0 : GalvinGlazerState e :=
    ⟨Classical.choose initChoice,
      Classical.choose (Classical.choose_spec initChoice),
      (Classical.choose_spec (Classical.choose_spec initChoice)).2.1⟩
  let step : GalvinGlazerState e → GalvinGlazerState e := fun st =>
    let hstep := galvinGlazer_step_above he st.hnext st.term
    ⟨Classical.choose hstep,
      Classical.choose (Classical.choose_spec hstep),
      (Classical.choose_spec (Classical.choose_spec hstep)).2.2.1⟩
  let seq : ℕ → GalvinGlazerState e := fun k => Nat.rec s0 (fun _ st => step st) k
  let x : ℕ → ℕ+ := fun k => (seq k).term
  let Aseq : ℕ → Set ℕ+ := fun k =>
    match k with
    | 0 => A
    | k + 1 => (seq k).nextSet
  have hx_lt : ∀ k : ℕ, x k < x (k + 1) := fun k => by
    have hspec := Classical.choose_spec
      (Classical.choose_spec (galvinGlazer_step_above he (seq k).hnext (seq k).term))
    exact hspec.1
  have hx_mem : ∀ k : ℕ, x k ∈ Aseq k := by
    intro k
    cases k with
    | zero =>
      exact (Classical.choose_spec (Classical.choose_spec initChoice)).1
    | succ k =>
      have hspec := Classical.choose_spec
        (Classical.choose_spec (galvinGlazer_step_above he (seq k).hnext (seq k).term))
      exact hspec.2.1
  have hAseq_sub : ∀ k : ℕ, Aseq (k + 1) ⊆ Aseq k := by
    intro k
    cases k with
    | zero =>
      exact (Classical.choose_spec (Classical.choose_spec initChoice)).2.2.1
    | succ k =>
      have hspec := Classical.choose_spec
        (Classical.choose_spec (galvinGlazer_step_above he (seq k).hnext (seq k).term))
      exact hspec.2.2.2.1
  have hAseq_add : ∀ k : ℕ, ∀ m ∈ Aseq (k + 1), x k + m ∈ Aseq k := by
    intro k
    cases k with
    | zero =>
      exact (Classical.choose_spec (Classical.choose_spec initChoice)).2.2.2
    | succ k =>
      have hspec := Classical.choose_spec
        (Classical.choose_spec (galvinGlazer_step_above he (seq k).hnext (seq k).term))
      exact hspec.2.2.2.2
  have hAseq_anti : Antitone Aseq := antitone_nat_of_succ_le hAseq_sub
  have hx_strict : StrictMono x := strictMono_nat_of_lt_succ hx_lt
  have hsum_mem : ∀ (n : ℕ) (F : Finset ℕ) (hF : F.Nonempty),
      F.card = n → pnatFinsetSum x F hF ∈ Aseq (F.min' hF) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro F hF hcard
      let m := F.min' hF
      have hmF : m ∈ F := Finset.min'_mem F hF
      let G := F.erase m
      by_cases hG : G.Nonempty
      · have hG_card_lt : G.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hmF
        have hG_mem : pnatFinsetSum x G hG ∈ Aseq (G.min' hG) := ih G.card hG_card_lt G hG rfl
        have hm_lt_Gmin : m < G.min' hG := by
          have hmemG : G.min' hG ∈ G := Finset.min'_mem G hG
          have hne : G.min' hG ≠ m := Finset.ne_of_mem_erase hmemG
          have hle : m ≤ G.min' hG := Finset.min'_le F _ (Finset.mem_of_mem_erase hmemG)
          exact lt_of_le_of_ne hle hne.symm
        have hG_in_succ : pnatFinsetSum x G hG ∈ Aseq (m + 1) :=
          hAseq_anti (Nat.succ_le_of_lt hm_lt_Gmin) hG_mem
        have hF_eq : insert m G = F := Finset.insert_erase hmF
        have hsum_eq : pnatFinsetSum x F hF = x m + pnatFinsetSum x G hG := by
          have h1 : pnatFinsetSum x (insert m G) (Finset.insert_nonempty m G) =
              x m + pnatFinsetSum x G hG :=
            pnatFinsetSum_insert x (Finset.notMem_erase m F) hG
          simpa [hF_eq] using h1
        rw [hsum_eq]
        exact hAseq_add m _ hG_in_succ
      · have hG_empty : G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hG
        have hF_eq : F = {m} := by
          have h1 := Finset.insert_erase hmF
          rw [← h1, show F.erase m = ∅ from hG_empty]
          rfl
        have hsum_eq : pnatFinsetSum x F hF = x m := by
          apply PNat.coe_inj.mp
          simp [hF_eq]
        rw [hsum_eq]
        exact hx_mem m
  refine ⟨x, hx_strict, ?_⟩
  rintro s ⟨F, hF, rfl⟩
  exact hAseq_anti (Nat.zero_le (F.min' hF)) (hsum_mem F.card F hF rfl)

/-- Hindman's finite-sums theorem on `ℕ+` via the Galvin-Glazer ultrafilter proof: every finite
coloring of `ℕ+` admits a strictly increasing sequence whose nonempty finite sums are all
monochromatic. -/
theorem galvinGlazer_hindman_finiteSumsTheorem {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ (col : κ) (x : ℕ → ℕ+), StrictMono x ∧
      ∀ (F : Finset ℕ) (hF : F.Nonempty), c (pnatFinsetSum x F hF) = col := by
  obtain ⟨e, he⟩ := exists_ultrafilterRightSemigroupAdd_idempotent (S := ℕ+)
  have hev : ∀ᶠ n in (e : Filter ℕ+), ∃ col : κ, c n = col :=
    Filter.Eventually.of_forall fun n => ⟨c n, rfl⟩
  obtain ⟨col, hcol⟩ := Ultrafilter.eventually_exists_iff.mp hev
  have hmem : c ⁻¹' {col} ∈ e := hcol
  obtain ⟨x, hx_strict, hx_sub⟩ := galvinGlazer_extract_finiteSumSet_of_idempotent he hmem
  refine ⟨col, x, hx_strict, fun F hF => ?_⟩
  exact hx_sub (pnatFinsetSum_mem_finiteSumSet x F hF)

/-- Hindman's finite-sums theorem formulated directly for positive integers in `ℕ`. -/
theorem galvinGlazer_hindman_nat_finiteSums {κ : Type*} [Finite κ] (c : ℕ → κ) :
    ∃ (col : κ) (x : ℕ → ℕ), StrictMono x ∧ (∀ i : ℕ, 0 < x i) ∧
      ∀ (F : Finset ℕ), F.Nonempty → c (∑ i ∈ F, x i) = col := by
  obtain ⟨col, x, hx_strict, hx_col⟩ :=
    galvinGlazer_hindman_finiteSumsTheorem (fun n : ℕ+ => c (n : ℕ))
  refine ⟨col, fun i => (x i : ℕ), fun i j hij => hx_strict hij, fun i => (x i).pos,
    fun F hF => ?_⟩
  simpa [coe_pnatFinsetSum] using hx_col F hF

/-! ### Section 4: Schur's Theorem and Ramsey-Type Partition Corollaries -/

/-- Schur's theorem on `ℕ+` with distinct summands: every finite coloring of `ℕ+` admits `a < b`
such that `a`, `b`, and `a + b` have the same color. -/
theorem schur_monochromatic_sum_distinct {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ a b : ℕ+, a < b ∧ c a = c b ∧ c (a + b) = c a := by
  obtain ⟨col, x, hx_strict, hx_col⟩ := galvinGlazer_hindman_finiteSumsTheorem c
  have h0 : c (x 0) = col := by
    simpa [pnatFinsetSum_singleton] using hx_col {0} (Finset.singleton_nonempty 0)
  have h1 : c (x 1) = col := by
    simpa [pnatFinsetSum_singleton] using hx_col {1} (Finset.singleton_nonempty 1)
  have h01 : c (x 0 + x 1) = col := by
    have hnot : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
    have hsum :
        pnatFinsetSum x (insert 0 {1}) (Finset.insert_nonempty 0 {1}) = x 0 + x 1 := by
      rw [pnatFinsetSum_insert x hnot (Finset.singleton_nonempty 1), pnatFinsetSum_singleton]
    simpa [hsum] using hx_col (insert 0 {1}) (Finset.insert_nonempty 0 {1})
  exact ⟨x 0, x 1, hx_strict (by decide : 0 < 1), h0.trans h1.symm, h01.trans h0.symm⟩

/-- Schur's theorem on `ℕ` for positive integers with distinct summands. -/
theorem schur_monochromatic_sum_distinct_nat {κ : Type*} [Finite κ] (c : ℕ → κ) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ c a = c b ∧ c (a + b) = c a := by
  obtain ⟨a, b, hab, h1, h2⟩ := schur_monochromatic_sum_distinct (fun n : ℕ+ => c (n : ℕ))
  exact ⟨a, b, a.pos, hab, h1, by simpa [PNat.add_coe] using h2⟩

/-- Folkman's finite-sums theorem: for every `m : ℕ` and every finite coloring of `ℕ+`, there is a
strictly increasing `m`-tuple whose nonempty finite sums are monochromatic. -/
theorem folkman_finite_monochromatic_sums {κ : Type*} [Finite κ] (m : ℕ) (c : ℕ+ → κ) :
    ∃ (col : κ) (x : Fin m → ℕ+), StrictMono x ∧
      ∀ (F : Finset (Fin m)) (hF : F.Nonempty),
        c ⟨∑ i ∈ F, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hF⟩ = col := by
  obtain ⟨col, y, hy_strict, hy_col⟩ := galvinGlazer_hindman_finiteSumsTheorem c
  refine ⟨col, fun i => y i.val, hy_strict.comp Fin.val_strictMono, fun F hF => ?_⟩
  let G : Finset ℕ := F.image Fin.val
  have hG : G.Nonempty := hF.image Fin.val
  have hEq :
      (⟨∑ i ∈ F, (y i.val : ℕ), Finset.sum_pos (fun i _ => (y i.val).pos) hF⟩ : ℕ+) =
        pnatFinsetSum y G hG := by
    apply PNat.coe_inj.mp
    simp only [coe_pnatFinsetSum, G]
    rw [Finset.sum_image (fun a _ b _ hab => Fin.val_injective hab)]
    rfl
  rw [hEq]
  exact hy_col G hG

/-- Every finite-sum set `finiteSumSet y` belongs to an additive idempotent ultrafilter on `ℕ+`.
The proof applies the Ellis-Numakura lemma to the compact subsemigroup of ultrafilters
concentrating on all tail finite-sum sets `finiteSumSet (fun k => y (n + k))`. -/
theorem exists_idempotent_mem_finiteSumSet (y : ℕ → ℕ+) :
    ∃ e : Ultrafilter ℕ+, ultrafilterRightSemigroupAdd e e = e ∧ finiteSumSet y ∈ e := by
  classical
  let tailFS : ℕ → Set ℕ+ := fun n => finiteSumSet (fun k => y (n + k))
  let K : Set (Ultrafilter ℕ+) := ⋂ n : ℕ, {p : Ultrafilter ℕ+ | tailFS n ∈ p}
  have htail_anti : Antitone tailFS := by
    apply antitone_nat_of_succ_le
    intro n s hs
    obtain ⟨F, hF, rfl⟩ := hs
    refine ⟨F.image (1 + ·), hF.image (1 + ·), ?_⟩
    have h1 := pnatFinsetSum_shift (fun k => y (n + k)) 1 F hF
    rw [← h1]
    apply pnatFinsetSum_congr hF
    intro i _
    congr 1
    omega
  have hK_closed : IsClosed K :=
    isClosed_iInter fun n => ultrafilter_isClosed_basic (tailFS n)
  have hK_compact : IsCompact K := hK_closed.isCompact
  have hK_ne : K.Nonempty := by
    let fam : Set (Set ℕ+) := Set.range tailFS
    have hfin : ∀ T : Finset (Set ℕ+), (↑T : Set (Set ℕ+)) ⊆ fam →
        (⋂₀ (↑T : Set (Set ℕ+))).Nonempty := by
      intro T hT
      let idx : Set ℕ+ → ℕ := fun S =>
        if h : S ∈ fam then Classical.choose h else 0
      let N : ℕ := T.sup idx
      refine ⟨y N, ?_⟩
      intro S hST
      have hSfam : S ∈ fam := hT hST
      have hSeq : tailFS (idx S) = S := by
        dsimp only [idx]
        split_ifs
        exact Classical.choose_spec hSfam
      have hle : idx S ≤ N := Finset.le_sup (f := idx) hST
      rw [← hSeq]
      exact htail_anti hle ⟨{0}, Finset.singleton_nonempty 0, by simp⟩
    obtain ⟨p, hp⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty fam hfin
    refine ⟨p, ?_⟩
    rw [Set.mem_iInter]
    intro n
    exact hp ⟨n, rfl⟩
  have hK_sub : ∀ p ∈ K, ∀ q ∈ K, ultrafilterRightSemigroupAdd p q ∈ K := by
    intro p hp q hq
    rw [Set.mem_iInter]
    intro n
    change tailFS n ∈ ultrafilterRightSemigroupAdd p q
    rw [mem_ultrafilterRightSemigroupAdd_iff]
    have hp_n : tailFS n ∈ p := (Set.mem_iInter.mp hp) n
    apply Filter.mem_of_superset hp_n
    intro a ha
    obtain ⟨F, hF, rfl⟩ := ha
    let M : ℕ := F.max' hF + 1
    have hq_M : tailFS (n + M) ∈ q := (Set.mem_iInter.mp hq) (n + M)
    apply Filter.mem_of_superset hq_M
    intro b hb
    obtain ⟨G, hG, rfl⟩ := hb
    let G' : Finset ℕ := G.image (M + ·)
    have hG' : G'.Nonempty := hG.image (M + ·)
    have hdisj : Disjoint F G' := by
      rw [Finset.disjoint_left]
      intro i hiF hiG'
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hiG'
      have hle : i ≤ F.max' hF := Finset.le_max' F i hiF
      omega
    have hshift :
        pnatFinsetSum (fun k => y (n + M + k)) G hG =
          pnatFinsetSum (fun k => y (n + k)) G' hG' := by
      have h1 := pnatFinsetSum_shift (fun k => y (n + k)) M G hG
      rw [← h1]
      apply pnatFinsetSum_congr hG
      intro j _
      congr 1
      omega
    refine ⟨F ∪ G', hF.mono Finset.subset_union_left, ?_⟩
    rw [pnatFinsetSum_union_disjoint _ hdisj hF hG', ← hshift]
  obtain ⟨e, heK, he_idem⟩ :=
    ellisNumakura_compactSubsemigroup_idempotent ultrafilterRightSemigroupAdd
      ultrafilterRightSemigroupAdd_assoc continuous_ultrafilterRightSemigroupAdd_left
      hK_ne hK_compact hK_sub
  have h0 : tailFS 0 ∈ e := (Set.mem_iInter.mp heK) 0
  have htail0 : tailFS 0 = finiteSumSet y := by
    ext s
    simp only [tailFS, mem_finiteSumSet_iff, Nat.zero_add]
  exact ⟨e, he_idem, htail0 ▸ h0⟩

/-- Ultrafilter characterization of IP-sets on `ℕ+`: a subset `A ⊆ ℕ+` belongs to an additive
idempotent ultrafilter if and only if `A` contains `finiteSumSet x` for some strictly increasing
sequence `x : ℕ → ℕ+`. -/
theorem exists_idempotent_mem_iff_exists_finiteSumSet (A : Set ℕ+) :
    (∃ e : Ultrafilter ℕ+, ultrafilterRightSemigroupAdd e e = e ∧ A ∈ e) ↔
      ∃ x : ℕ → ℕ+, StrictMono x ∧ finiteSumSet x ⊆ A := by
  constructor
  · rintro ⟨e, he, hA⟩
    exact galvinGlazer_extract_finiteSumSet_of_idempotent he hA
  · rintro ⟨x, -, hxA⟩
    obtain ⟨e, he, hFS⟩ := exists_idempotent_mem_finiteSumSet x
    exact ⟨e, he, Filter.mem_of_superset hFS hxA⟩

/-- Partition regularity of finite-sum sets (IP-sets) on `ℕ+`: for every sequence `y : ℕ → ℕ+`
and every finite coloring of `ℕ+`, there is a strictly increasing sequence `x : ℕ → ℕ+` whose
finite-sum set is a monochromatic subset of `finiteSumSet y`. -/
theorem hindman_partition_regular_finiteSumSet {κ : Type*} [Finite κ]
    (y : ℕ → ℕ+) (c : ℕ+ → κ) :
    ∃ (col : κ) (x : ℕ → ℕ+), StrictMono x ∧ finiteSumSet x ⊆ finiteSumSet y ∧
      ∀ (F : Finset ℕ) (hF : F.Nonempty), c (pnatFinsetSum x F hF) = col := by
  obtain ⟨e, he, hFS⟩ := exists_idempotent_mem_finiteSumSet y
  have hev : ∀ᶠ n in (e : Filter ℕ+), ∃ col : κ, c n = col :=
    Filter.Eventually.of_forall fun n => ⟨c n, rfl⟩
  obtain ⟨col, hcol⟩ := Ultrafilter.eventually_exists_iff.mp hev
  have hinter : (finiteSumSet y ∩ c ⁻¹' {col}) ∈ e := Filter.inter_mem hFS hcol
  obtain ⟨x, hx_strict, hx_sub⟩ := galvinGlazer_extract_finiteSumSet_of_idempotent he hinter
  refine ⟨col, x, hx_strict, hx_sub.trans Set.inter_subset_left, fun F hF => ?_⟩
  exact (hx_sub (pnatFinsetSum_mem_finiteSumSet x F hF)).2

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

/-- Principal idempotent witness on `(ℕ, +)`: `pure 0` is an additive idempotent. -/
theorem pure_zero_add_idempotent :
    ultrafilterRightSemigroupAdd (pure (0 : ℕ)) (pure 0) = pure 0 := by
  simp

/-- Principal non-idempotent witness on `(ℕ, +)`: `pure 1` is not an additive idempotent. -/
theorem pure_one_add_not_idempotent :
    ultrafilterRightSemigroupAdd (pure (1 : ℕ)) (pure 1) ≠ pure 1 := by
  intro h
  rw [ultrafilterRightSemigroupAdd_pure_pure] at h
  have h1 : (1 : ℕ) + 1 = 1 := Ultrafilter.pure_injective h
  omega

/-- Principal idempotent witness on `(ℕ, *)`: `pure 1` is a multiplicative idempotent. -/
theorem pure_one_mul_idempotent :
    ultrafilterRightSemigroupMul (pure (1 : ℕ)) (pure 1) = pure 1 := by
  simp

/-- Non-principal idempotent witness on `(ℕ+, +)`: there exists an additive idempotent ultrafilter
on `ℕ+`, and it is necessarily nonprincipal. -/
theorem exists_nonprincipal_pnat_add_idempotent :
    ∃ e : Ultrafilter ℕ+, ultrafilterRightSemigroupAdd e e = e ∧ ∀ n : ℕ+, e ≠ pure n := by
  obtain ⟨e, he⟩ := exists_ultrafilterRightSemigroupAdd_idempotent (S := ℕ+)
  exact ⟨e, he, idempotent_pnat_not_pure e he⟩

/-- Parity separation (positive side): the set of even positive integers contains `finiteSumSet x`
for a strictly increasing sequence `x : ℕ → ℕ+`. -/
theorem even_contains_finiteSumSet :
    ∃ x : ℕ → ℕ+, StrictMono x ∧ finiteSumSet x ⊆ {n : ℕ+ | Even (n : ℕ)} := by
  let x : ℕ → ℕ+ := fun k => ⟨2 * (k + 1), by omega⟩
  have hx_strict : StrictMono x := by
    intro i j hij
    change 2 * (i + 1) < 2 * (j + 1)
    omega
  refine ⟨x, hx_strict, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  simp only [Set.mem_ofPred_eq, coe_pnatFinsetSum]
  refine ⟨∑ i ∈ F, (i + 1), ?_⟩
  rw [← two_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- Parity separation (negative side): no sequence `x : ℕ → ℕ+` has `finiteSumSet x` contained in
the set of odd positive integers. -/
theorem odd_not_contains_finiteSumSet (x : ℕ → ℕ+) :
    ¬ finiteSumSet x ⊆ {n : ℕ+ | Odd (n : ℕ)} := by
  intro hsub
  have h0 : Odd (x 0 : ℕ) := hsub (apply_mem_finiteSumSet x 0)
  have h1 : Odd (x 1 : ℕ) := hsub (apply_mem_finiteSumSet x 1)
  have hnot : (0 : ℕ) ∉ ({1} : Finset ℕ) := by decide
  have h01_mem : x 0 + x 1 ∈ finiteSumSet x := by
    refine ⟨insert 0 {1}, Finset.insert_nonempty 0 {1}, ?_⟩
    rw [pnatFinsetSum_insert x hnot (Finset.singleton_nonempty 1), pnatFinsetSum_singleton]
  have h01 : Odd ((x 0 + x 1 : ℕ+) : ℕ) := hsub h01_mem
  have heven : Even ((x 0 : ℕ) + (x 1 : ℕ)) := h0.add_odd h1
  rw [PNat.add_coe] at h01
  exact (Nat.not_odd_iff_even.mpr heven) h01

/-- `(ℕ+, +)` has no idempotent element. -/
theorem pnat_add_no_idempotent : ¬ ∃ e : ℕ+, e + e = e := by
  rintro ⟨e, he⟩
  exact (PNat.lt_add_right e e).ne' he

/-- Sharpness of compactness in the Ellis-Numakura lemma: `(ℕ+, +)` carries a Hausdorff
right-topological (in fact discrete) semigroup topology with nonempty carrier yet admits no
idempotent. -/
theorem ellisNumakura_compactness_sharp :
    ∃ (_ : TopologicalSpace ℕ+), T2Space ℕ+ ∧
      (∀ q : ℕ+, Continuous fun p : ℕ+ => p + q) ∧ ¬ ∃ e : ℕ+, e + e = e := by
  let _ : TopologicalSpace ℕ+ := ⊥
  have _ : DiscreteTopology ℕ+ := ⟨rfl⟩
  exact ⟨⊥, inferInstance, fun _ => continuous_of_discreteTopology, pnat_add_no_idempotent⟩

end PaperLib.SetTheory.Ultrafilter
