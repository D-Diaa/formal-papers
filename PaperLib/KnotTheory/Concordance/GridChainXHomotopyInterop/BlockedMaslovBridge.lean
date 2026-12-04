/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.KnotTheory.Grid.Grading.Unblocked.Complex
public import TauCeti.KnotTheory.Grid.Homology.Basic
public import TauCeti.KnotTheory.Grid.Homology.EulerCharacteristic
public import TauCeti.KnotTheory.Grid.Homology.ExactSequence
public import TauCeti.KnotTheory.Grid.Homology.Series.SimplyBlocked
public import TauCeti.KnotTheory.Grid.TorusLink.Basic
public import TauCeti.KnotTheory.Grid.XHomotopy.SimplyBlocked

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import TauCeti.KnotTheory.Grid.BasicCycles
import TauCeti.KnotTheory.Grid.BlockedRectangle
import TauCeti.KnotTheory.Grid.Chain.Basic
import TauCeti.KnotTheory.Grid.Chain.Complex
import TauCeti.KnotTheory.Grid.Diagram.Basic
import TauCeti.KnotTheory.Grid.Diagram.Components
import TauCeti.KnotTheory.Grid.EulerCharacteristic
import TauCeti.KnotTheory.Grid.Grading.Complex
import TauCeti.KnotTheory.Grid.Grading.Integer
import TauCeti.KnotTheory.Grid.Grading.MarkingCount
import TauCeti.KnotTheory.Grid.Grading.Parity
import TauCeti.KnotTheory.Grid.Grading.SimplyBlocked
import TauCeti.KnotTheory.Grid.Grading.Unblocked.Chain
import TauCeti.KnotTheory.Grid.Gradings
import TauCeti.KnotTheory.Grid.Homology.SimplyBlocked.Basic
import TauCeti.KnotTheory.Grid.Homology.SimplyBlocked.Intertwining
import TauCeti.KnotTheory.Grid.Homology.Unblocked
import TauCeti.KnotTheory.Grid.SimplyBlocked.Basic
import TauCeti.KnotTheory.Grid.SimplyBlocked.Transpose
import TauCeti.KnotTheory.Grid.SmallGrid.Gradings
import TauCeti.KnotTheory.Grid.SmallGrid.SimplyBlocked.Series
import TauCeti.KnotTheory.Grid.TorusLink.EulerCharacteristic
import TauCeti.KnotTheory.Grid.Unblocked
import TauCeti.KnotTheory.Grid.Unknot.Basic
import TauCeti.KnotTheory.Grid.Unknot.Homology
import TauCeti.KnotTheory.Grid.XHomotopy.Basic
import TauCeti.KnotTheory.Grid.XHomotopy.Complex

/-!
# Grid Blocked Complex, X-Marking Homotopy, and Maslov Grading Bridge

This module establishes the interoperability bridge among the fully blocked, simply blocked, and
unblocked grid chain complexes under standard Lean axioms:

1. **Blocked / simply blocked / unblocked specialization bridge**:
   categorical differential compatibility for `fullyBlockedComplex`, `unblockedComplex`, and
   `simplyBlockedComplex` via `simplyBlockedChainEquiv`; constant-coefficient specialization
   `simplyBlockedToFullyBlocked` from `GridChainHat (ZMod 2) n i` to `GridChain (ZMod 2) n`;
   factorization through `simplyBlockedSpecialization`; differential intertwining; cycle/boundary
   preservation; and the induced `ZMod 2`-linear map `simplyBlockedToFullyBlockedHomologyMap`.
2. **`X`-action chain homotopies and bigrading shifts**:
   unification of `XHomotopyRectangles`, `XHomotopyCoefficient`, `XHomotopy`, and
   `XHomotopyDecompositions`; the Maslov--Alexander shift `xHomotopy_maslov_alexander_shift`;
   the bidegree `(-1, -1)` shift theorems `xHomotopy_mem_bigradedChainMinusPiece` and
   `simplyBlockedXHomotopy_mem_bigradedChainHatPiece`; off-diagonal decomposition cancellation
   `xHomotopyDecompositions_offDiag_sum_zero`; commutator identity
   `xHomotopy_commutator_unblockedDifferential`; homology-level nullhomotopy
   `xHomotopy_nullhomotopic_on_homology`; and knot specialization
   `xHomotopy_isKnot_homology_action`.
3. **Maslov drop by 1 and Ch. 4 short-exact filtration**:
   `fullyBlockedDiff_maslovDrop_one` (and its rectangle-level and `OddComponentGridDiagram`
   counterparts) together with `unblocked_simplyBlocked_shortExact_and_triangle` packaging the
   short exact sequence of complexes, the three homology exact-triangle identities, and the
   bigraded chain-level short exact sequence.
4. **Graded Euler-characteristic compatibility, transpose invariance, and witnesses**:
   `simplyBlockedChainEquiv_eulerChar_eq` and `simplyBlockedChainEquiv_poincareSeries_eq`;
   transpose invariance `bigradedSimplyBlockedHomologyPoincareSeries_transpose` and
   `gradedSimplyBlockedHomologyEulerChar_transpose` via `simplyBlockedTransposeEquiv`;
   `gradedFullyBlockedComplex_eulerChar_compat`; and concrete witnesses on `GridDiagram.twoByTwo`,
   `GridDiagram.unknot 1`, and `GridDiagram.torusLink 1 2`.

## References

* P. Ozsváth, A. Stipsicz, and Z. Szabó, *Grid Homology for Knots and Links*, Mathematical
  Surveys and Monographs 208, AMS, 2015, Chapters 3 and 4 (§§4.3–4.6).
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial MvPolynomial
open TauCeti TauCeti.GridDiagram TauCeti.OddComponentGridDiagram

namespace KnotTheory.GridXHomotopyKhovanovInterop

/-! ### Section 1: Blocked, simply blocked, and unblocked complex specialization bridge -/

section SpecializationBridge

variable {n : ℕ}

/-- Categorical chain equivalence identifying the unique object of `G.fullyBlockedComplex` with
the explicit fully blocked grid chain module `GridChain (ZMod 2) n`. -/
def fullyBlockedChainEquiv (G : GridDiagram n) :
    G.fullyBlockedComplex.X () ≃ₗ[ZMod 2] GridChain (ZMod 2) n :=
  (eqToIso (G.fullyBlockedComplex_X ())).toLinearEquiv

/-- Categorical chain equivalence identifying the unique object of `G.unblockedComplex R` with
the explicit unblocked grid chain module `GridChainMinus R n`. -/
def unblockedChainEquiv (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2] :
    (G.unblockedComplex R).X () ≃ₗ[MvPolynomial (Fin n) R] GridChainMinus R n :=
  (eqToIso (G.unblockedComplex_X R ())).toLinearEquiv

/-- The categorical differential of `G.fullyBlockedComplex` corresponds under
`fullyBlockedChainEquiv` to `G.fullyBlockedDifferential`. -/
theorem fullyBlockedComplex_d_via_chainEquiv (G : GridDiagram n)
    (c : G.fullyBlockedComplex.X ()) :
    fullyBlockedChainEquiv G (G.fullyBlockedComplex.d () () c) =
      G.fullyBlockedDifferential (fullyBlockedChainEquiv G c) := by
  have hcompat : ∀ {A B : ModuleCat (ZMod 2)} (e : A = B) (f : B ⟶ B) (x : A),
      (eqToIso e).toLinearEquiv ((eqToHom e ≫ f ≫ eqToHom e.symm) x) =
        f ((eqToIso e).toLinearEquiv x) := by
    intro A B e f x
    subst e
    rfl
  rw [G.fullyBlockedComplex_d]
  exact hcompat (G.fullyBlockedComplex_X ()) (ModuleCat.ofHom G.fullyBlockedDifferential) c

/-- The categorical differential of `G.fullyBlockedComplex` on a single generator agrees with
`G.fullyBlockedDifferentialOnGenerator`. -/
theorem fullyBlockedComplex_d_single (G : GridDiagram n) (x : GridState n) :
    fullyBlockedChainEquiv G
        (G.fullyBlockedComplex.d () ()
          ((fullyBlockedChainEquiv G).symm (Finsupp.single x 1))) =
      G.fullyBlockedDifferentialOnGenerator x := by
  rw [fullyBlockedComplex_d_via_chainEquiv, LinearEquiv.apply_symm_apply,
    G.fullyBlockedDifferential_single]

/-- The categorical differential of `G.unblockedComplex R` corresponds under `unblockedChainEquiv`
to `G.unblockedDifferential R`. -/
theorem unblockedComplex_d_via_chainEquiv (G : GridDiagram n) (R : Type*) [CommRing R]
    [CharP R 2] (c : (G.unblockedComplex R).X ()) :
    unblockedChainEquiv G R ((G.unblockedComplex R).d () () c) =
      G.unblockedDifferential R (unblockedChainEquiv G R c) := by
  have hcompat : ∀ {A B : ModuleCat (MvPolynomial (Fin n) R)} (e : A = B) (f : B ⟶ B) (x : A),
      (eqToIso e).toLinearEquiv ((eqToHom e ≫ f ≫ eqToHom e.symm) x) =
        f ((eqToIso e).toLinearEquiv x) := by
    intro A B e f x
    subst e
    rfl
  rw [G.unblockedComplex_d R]
  exact hcompat (G.unblockedComplex_X R ()) (ModuleCat.ofHom (G.unblockedDifferential R)) c

/-- The categorical differential of `G.simplyBlockedComplex R i` corresponds under
`G.simplyBlockedChainEquiv R i` to `G.simplyBlockedDifferential R i`. -/
theorem simplyBlockedComplex_d_via_chainEquiv (G : GridDiagram n) (R : Type*) [CommRing R]
    [CharP R 2] (i : Fin n) (c : (G.simplyBlockedComplex R i).X ()) :
    G.simplyBlockedChainEquiv R i ((G.simplyBlockedComplex R i).d () () c) =
      G.simplyBlockedDifferential R i (G.simplyBlockedChainEquiv R i c) :=
  G.simplyBlockedChainEquiv_d R i c

/-- Applying `G.simplyBlockedChainEquiv R i` in reverse intertwines
`G.simplyBlockedDifferential R i` with the categorical differential of
`G.simplyBlockedComplex R i`. -/
theorem simplyBlockedChainEquiv_symm_differential (G : GridDiagram n) (R : Type*) [CommRing R]
    [CharP R 2] (i : Fin n) (c : GridChainHat R n i) :
    (G.simplyBlockedComplex R i).d () () ((G.simplyBlockedChainEquiv R i).symm c) =
      (G.simplyBlockedChainEquiv R i).symm (G.simplyBlockedDifferential R i c) := by
  apply (G.simplyBlockedChainEquiv R i).injective
  rw [G.simplyBlockedChainEquiv_d, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Specialization `simplyBlockedSpecialization` intertwines the categorical differentials of
`G.unblockedComplex R` and `G.simplyBlockedComplex R i` via `unblockedChainEquiv` and
`simplyBlockedChainEquiv`. -/
theorem simplyBlockedSpecialization_comm_complex_d (G : GridDiagram n) (R : Type*) [CommRing R]
    [CharP R 2] (i : Fin n) (c : (G.unblockedComplex R).X ()) :
    simplyBlockedSpecialization R i (unblockedChainEquiv G R ((G.unblockedComplex R).d () () c)) =
      G.simplyBlockedChainEquiv R i
        ((G.simplyBlockedComplex R i).d () ()
          ((G.simplyBlockedChainEquiv R i).symm
            (simplyBlockedSpecialization R i (unblockedChainEquiv G R c)))) := by
  rw [unblockedComplex_d_via_chainEquiv, simplyBlockedComplex_d_via_chainEquiv,
    LinearEquiv.apply_symm_apply, G.simplyBlockedSpecialization_unblockedDifferential]

/-- Setting every remaining variable `V_c` (`c ≠ i`) to zero maps the simply blocked chain module
`GridChainHat (ZMod 2) n i` semilinearly along `MvPolynomial.constantCoeff` onto the fully
blocked chain module `GridChain (ZMod 2) n`. -/
def simplyBlockedToFullyBlocked (i : Fin n) :
    GridChainHat (ZMod 2) n i →ₛₗ[
      (MvPolynomial.constantCoeff :
        MvPolynomial {c : Fin n // c ≠ i} (ZMod 2) →+* ZMod 2)]
      GridChain (ZMod 2) n :=
  Finsupp.mapRange.linearMap
    (MvPolynomial.constantCoeff :
      MvPolynomial {c : Fin n // c ≠ i} (ZMod 2) →+* ZMod 2).toSemilinearMap

/-- Definitional expansion of `simplyBlockedToFullyBlocked`. -/
theorem simplyBlockedToFullyBlocked_def (i : Fin n) :
    simplyBlockedToFullyBlocked i =
      Finsupp.mapRange.linearMap
        (MvPolynomial.constantCoeff :
          MvPolynomial {c : Fin n // c ≠ i} (ZMod 2) →+* ZMod 2).toSemilinearMap := by
  unfold simplyBlockedToFullyBlocked
  rfl

/-- Evaluating `simplyBlockedToFullyBlocked i c` at a grid state `x` takes the constant term of
the polynomial coefficient `c x`. -/
@[simp]
theorem simplyBlockedToFullyBlocked_apply (i : Fin n) (c : GridChainHat (ZMod 2) n i)
    (x : GridState n) :
    simplyBlockedToFullyBlocked i c x = MvPolynomial.constantCoeff (c x) := by
  rw [simplyBlockedToFullyBlocked_def, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
    RingHom.coe_toSemilinearMap]

/-- `simplyBlockedToFullyBlocked i` maps a single generator `Finsupp.single x p` to
`Finsupp.single x (MvPolynomial.constantCoeff p)`. -/
@[simp]
theorem simplyBlockedToFullyBlocked_single (i : Fin n) (x : GridState n)
    (p : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)) :
    simplyBlockedToFullyBlocked i (Finsupp.single x p) =
      Finsupp.single x (MvPolynomial.constantCoeff p) := by
  classical
  rw [simplyBlockedToFullyBlocked_def, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
    RingHom.coe_toSemilinearMap]

/-- `simplyBlockedToFullyBlocked i` is surjective onto `GridChain (ZMod 2) n`. -/
theorem simplyBlockedToFullyBlocked_surjective (i : Fin n) :
    Function.Surjective (simplyBlockedToFullyBlocked i) := by
  intro c
  refine ⟨c.mapRange MvPolynomial.C (map_zero _), ?_⟩
  ext x
  rw [simplyBlockedToFullyBlocked_apply, Finsupp.mapRange_apply, MvPolynomial.constantCoeff_C]

/-- Every surviving polynomial variable `V_j` (`j ≠ i`) acts by zero after applying
`simplyBlockedToFullyBlocked i`. -/
theorem simplyBlockedToFullyBlocked_X_smul (i : Fin n) (j : {c : Fin n // c ≠ i})
    (c : GridChainHat (ZMod 2) n i) :
    simplyBlockedToFullyBlocked i
      ((MvPolynomial.X j : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)) • c) = 0 := by
  rw [map_smulₛₗ, MvPolynomial.constantCoeff_X, zero_smul]

private theorem constantCoeff_killCompl_eq {R : Type*} [CommSemiring R] (i : Fin n)
    (p : MvPolynomial (Fin n) R) :
    MvPolynomial.constantCoeff
        (MvPolynomial.killCompl (f := (Subtype.val : {c : Fin n // c ≠ i} → Fin n))
          Subtype.val_injective p) =
      MvPolynomial.constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp =>
    rw [map_mul, map_mul, map_mul, hp]
    by_cases hci : c = i
    · have hnot : c ∉ Set.range (Subtype.val : {d : Fin n // d ≠ i} → Fin n) := by
        simpa using hci
      rw [MvPolynomial.killCompl_X_of_notMem_range Subtype.val_injective hnot,
        map_zero, MvPolynomial.constantCoeff_X, mul_zero]
    · have hX : (MvPolynomial.X c : MvPolynomial (Fin n) R) =
          MvPolynomial.rename Subtype.val (MvPolynomial.X (⟨c, hci⟩ : {d : Fin n // d ≠ i})) := by
        simp
      rw [hX, MvPolynomial.killCompl_rename_app, MvPolynomial.constantCoeff_X,
        MvPolynomial.constantCoeff_rename, MvPolynomial.constantCoeff_X]

/-- Composing `simplyBlockedToFullyBlocked i` with `simplyBlockedSpecialization (ZMod 2) i`
equals coefficientwise constant-coefficient reduction on `GridChainMinus (ZMod 2) n`. -/
theorem simplyBlockedToFullyBlocked_comp_simplyBlockedSpecialization (i : Fin n)
    (c : GridChainMinus (ZMod 2) n) :
    simplyBlockedToFullyBlocked i (simplyBlockedSpecialization (ZMod 2) i c) =
      c.mapRange MvPolynomial.constantCoeff (map_zero _) := by
  ext x
  rw [simplyBlockedToFullyBlocked_apply, simplyBlockedSpecialization_apply,
    Finsupp.mapRange_apply, constantCoeff_killCompl_eq]

/-- `simplyBlockedToFullyBlocked i` intertwines the simply blocked differential
`G.simplyBlockedDifferential (ZMod 2) i` with the fully blocked differential
`G.fullyBlockedDifferential`. -/
theorem simplyBlockedToFullyBlocked_comm_differential (G : GridDiagram n) (i : Fin n)
    (c : GridChainHat (ZMod 2) n i) :
    G.fullyBlockedDifferential (simplyBlockedToFullyBlocked i c) =
      simplyBlockedToFullyBlocked i (G.simplyBlockedDifferential (ZMod 2) i c) := by
  obtain ⟨b, rfl⟩ := simplyBlockedSpecialization_surjective (ZMod 2) i c
  rw [simplyBlockedToFullyBlocked_comp_simplyBlockedSpecialization,
    ← G.simplyBlockedSpecialization_unblockedDifferential (ZMod 2) i b,
    simplyBlockedToFullyBlocked_comp_simplyBlockedSpecialization,
    G.fullyBlockedDifferential_mapRange_constantCoeff]

/-- The fully blocked differential on a generator `x` is the constant-coefficient specialization of
the simply blocked differential on `x`. -/
theorem fullyBlockedDifferentialOnGenerator_eq_constantCoeff_simplyBlocked (G : GridDiagram n)
    (i : Fin n) (x : GridState n) :
    G.fullyBlockedDifferentialOnGenerator x =
      simplyBlockedToFullyBlocked i (G.simplyBlockedDifferentialOnGenerator (ZMod 2) i x) := by
  have h := simplyBlockedToFullyBlocked_comm_differential G i (Finsupp.single x 1)
  simpa only [simplyBlockedToFullyBlocked_single, map_one, G.fullyBlockedDifferential_single,
    G.simplyBlockedDifferential_single] using h

/-- `simplyBlockedToFullyBlocked i` sends cycles of `G.simplyBlockedDifferential (ZMod 2) i` to
fully blocked cycles `G.fullyBlockedCycles`. -/
theorem simplyBlockedToFullyBlocked_mem_fullyBlockedCycles (G : GridDiagram n) (i : Fin n)
    {c : GridChainHat (ZMod 2) n i}
    (hc : c ∈ LinearMap.ker (G.simplyBlockedDifferential (ZMod 2) i)) :
    simplyBlockedToFullyBlocked i c ∈ G.fullyBlockedCycles := by
  rw [G.mem_fullyBlockedCycles, simplyBlockedToFullyBlocked_comm_differential G i c,
    LinearMap.mem_ker.mp hc, map_zero]

/-- `simplyBlockedToFullyBlocked i` sends boundaries of `G.simplyBlockedDifferential (ZMod 2) i`
to fully blocked boundaries `G.fullyBlockedBoundaries`. -/
theorem simplyBlockedToFullyBlocked_mem_fullyBlockedBoundaries (G : GridDiagram n) (i : Fin n)
    {c : GridChainHat (ZMod 2) n i}
    (hc : c ∈ LinearMap.range (G.simplyBlockedDifferential (ZMod 2) i)) :
    simplyBlockedToFullyBlocked i c ∈ G.fullyBlockedBoundaries := by
  obtain ⟨b, rfl⟩ := hc
  rw [G.mem_fullyBlockedBoundaries]
  exact ⟨simplyBlockedToFullyBlocked i b,
    simplyBlockedToFullyBlocked_comm_differential G i b⟩

/-- Categorical differential compatibility between `G.simplyBlockedComplex (ZMod 2) i` and
`G.fullyBlockedComplex` under `simplyBlockedChainEquiv`, `simplyBlockedToFullyBlocked i`, and
`fullyBlockedChainEquiv`. -/
theorem simplyBlockedComplex_d_to_fullyBlockedComplex_d (G : GridDiagram n) (i : Fin n)
    (c : (G.simplyBlockedComplex (ZMod 2) i).X ()) :
    simplyBlockedToFullyBlocked i
        (G.simplyBlockedChainEquiv (ZMod 2) i
          ((G.simplyBlockedComplex (ZMod 2) i).d () () c)) =
      fullyBlockedChainEquiv G
        (G.fullyBlockedComplex.d () ()
          ((fullyBlockedChainEquiv G).symm
            (simplyBlockedToFullyBlocked i (G.simplyBlockedChainEquiv (ZMod 2) i c)))) := by
  rw [simplyBlockedComplex_d_via_chainEquiv, fullyBlockedComplex_d_via_chainEquiv,
    LinearEquiv.apply_symm_apply, simplyBlockedToFullyBlocked_comm_differential]

private def simplyBlockedCyclesRestrictHom (G : GridDiagram n) (i : Fin n)
    [Module (ZMod 2) (LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom)]
    (hsmul : ∀ (r : ZMod 2)
      (z : LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom),
      r • z = (MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)) • z) :
    LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom →ₗ[ZMod 2]
      (ModuleCat.restrictScalars
          (MvPolynomial.C : ZMod 2 →+* MvPolynomial {c : Fin n // c ≠ i} (ZMod 2))).obj
        ((G.simplyBlockedComplex (ZMod 2) i).homology ()) where
  toFun := G.oneVariableSpecializationHomologyClass (ZMod 2) i
  map_add' := map_add _
  map_smul' r z := by
    change G.oneVariableSpecializationHomologyClass (ZMod 2) i (r • z) =
      (MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)) •
        G.oneVariableSpecializationHomologyClass (ZMod 2) i z
    rw [hsmul r z, map_smul]

private def simplyBlockedCyclesToFullyBlockedHomology (G : GridDiagram n) (i : Fin n)
    [Module (ZMod 2) (LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom)]
    (hsmul : ∀ (r : ZMod 2)
      (z : LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom),
      r • z = (MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)) • z) :
    LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom →ₗ[ZMod 2]
      G.fullyBlockedHomology where
  toFun z := Submodule.Quotient.mk
    ⟨simplyBlockedToFullyBlocked i (G.simplyBlockedChainEquiv (ZMod 2) i z),
      simplyBlockedToFullyBlocked_mem_fullyBlockedCycles G i
        ((G.mem_ker_simplyBlockedComplex_d_iff (ZMod 2) i z).mp z.2)⟩
  map_add' x y := by
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add]
  map_smul' r x := by
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul]
    rw [hsmul r x, SetLike.val_smul, map_smul, map_smulₛₗ, MvPolynomial.constantCoeff_C]

private theorem ker_simplyBlockedCyclesRestrictHom_le (G : GridDiagram n) (i : Fin n)
    [Module (ZMod 2) (LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom)]
    (hsmul : ∀ (r : ZMod 2)
      (z : LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom),
      r • z = (MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)) • z) :
    LinearMap.ker (simplyBlockedCyclesRestrictHom G i hsmul) ≤
      LinearMap.ker (simplyBlockedCyclesToFullyBlockedHomology G i hsmul) := by
  intro z hz
  rw [LinearMap.mem_ker] at hz ⊢
  have hz' : G.oneVariableSpecializationHomologyClass (ZMod 2) i z = 0 := hz
  rw [G.oneVariableSpecializationHomologyClass_eq_zero_iff,
    G.mem_range_moduleCatToCycles_simplyBlockedComplex_iff] at hz'
  change (Submodule.Quotient.mk
      (⟨simplyBlockedToFullyBlocked i (G.simplyBlockedChainEquiv (ZMod 2) i z),
        simplyBlockedToFullyBlocked_mem_fullyBlockedCycles G i
          ((G.mem_ker_simplyBlockedComplex_d_iff (ZMod 2) i z).mp z.2)⟩ :
        G.fullyBlockedCycles) : G.fullyBlockedHomology) = 0
  rw [G.fullyBlockedHomology_mk_eq_zero_iff]
  exact simplyBlockedToFullyBlocked_mem_fullyBlockedBoundaries G i hz'

/-- The `ZMod 2`-linear homology map from the one-variable specialization homology of
`G.simplyBlockedComplex (ZMod 2) i` (with scalars restricted to `ZMod 2`) to the fully blocked
homology `G.fullyBlockedHomology`, induced by `simplyBlockedToFullyBlocked i`. -/
def simplyBlockedToFullyBlockedHomologyMap (G : GridDiagram n) (i : Fin n) :
    (ModuleCat.restrictScalars
        (MvPolynomial.C : ZMod 2 →+* MvPolynomial {c : Fin n // c ≠ i} (ZMod 2))).obj
      ((G.simplyBlockedComplex (ZMod 2) i).homology ()) →ₗ[ZMod 2]
      G.fullyBlockedHomology :=
  let _ : Module (ZMod 2) (LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom) :=
    Module.compHom _ (MvPolynomial.C : ZMod 2 →+* MvPolynomial {c : Fin n // c ≠ i} (ZMod 2))
  let hsmul : ∀ (r : ZMod 2)
      (z : LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom),
      r • z = (MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)) • z :=
    fun _ _ => rfl
  (Submodule.liftQ (LinearMap.ker (simplyBlockedCyclesRestrictHom G i hsmul))
    (simplyBlockedCyclesToFullyBlockedHomology G i hsmul)
    (ker_simplyBlockedCyclesRestrictHom_le G i hsmul)).comp
    ((simplyBlockedCyclesRestrictHom G i hsmul).quotKerEquivOfSurjective
      (G.oneVariableSpecializationHomologyClass_surjective (ZMod 2) i)).symm.toLinearMap

/-- On the homology class of a cycle `z`, `simplyBlockedToFullyBlockedHomologyMap` returns the
fully blocked homology class of `simplyBlockedToFullyBlocked i (G.simplyBlockedChainEquiv _ i z)`.
-/
@[simp]
theorem simplyBlockedToFullyBlockedHomologyMap_oneVariableSpecializationHomologyClass
    (G : GridDiagram n) (i : Fin n)
    (z : LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom) :
    simplyBlockedToFullyBlockedHomologyMap G i
        (G.oneVariableSpecializationHomologyClass (ZMod 2) i z) =
      Submodule.Quotient.mk
        ⟨simplyBlockedToFullyBlocked i (G.simplyBlockedChainEquiv (ZMod 2) i z),
          simplyBlockedToFullyBlocked_mem_fullyBlockedCycles G i
            ((G.mem_ker_simplyBlockedComplex_d_iff (ZMod 2) i z).mp z.2)⟩ := by
  let _ : Module (ZMod 2) (LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom) :=
    Module.compHom _ (MvPolynomial.C : ZMod 2 →+* MvPolynomial {c : Fin n // c ≠ i} (ZMod 2))
  let hsmul : ∀ (r : ZMod 2)
      (z : LinearMap.ker ((G.simplyBlockedComplex (ZMod 2) i).d () ()).hom),
      r • z = (MvPolynomial.C r : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)) • z :=
    fun _ _ => rfl
  have hq :
      ((simplyBlockedCyclesRestrictHom G i hsmul).quotKerEquivOfSurjective
          (G.oneVariableSpecializationHomologyClass_surjective (ZMod 2) i)).symm
        (simplyBlockedCyclesRestrictHom G i hsmul z) = Submodule.Quotient.mk z := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  change Submodule.liftQ (LinearMap.ker (simplyBlockedCyclesRestrictHom G i hsmul))
      (simplyBlockedCyclesToFullyBlockedHomology G i hsmul)
      (ker_simplyBlockedCyclesRestrictHom_le G i hsmul)
      (((simplyBlockedCyclesRestrictHom G i hsmul).quotKerEquivOfSurjective
          (G.oneVariableSpecializationHomologyClass_surjective (ZMod 2) i)).symm
        (simplyBlockedCyclesRestrictHom G i hsmul z)) = _
  rw [hq, Submodule.liftQ_apply]
  rfl

/-- Polynomial scalar action on the homology of `G.simplyBlockedComplex (ZMod 2) i` is mapped
by `simplyBlockedToFullyBlockedHomologyMap` to multiplication by `MvPolynomial.constantCoeff`. -/
theorem simplyBlockedToFullyBlockedHomologyMap_smul (G : GridDiagram n) (i : Fin n)
    (p : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2))
    (x : (G.simplyBlockedComplex (ZMod 2) i).homology ()) :
    simplyBlockedToFullyBlockedHomologyMap G i (p • x) =
      MvPolynomial.constantCoeff p • simplyBlockedToFullyBlockedHomologyMap G i x := by
  obtain ⟨z, rfl⟩ := G.oneVariableSpecializationHomologyClass_surjective (ZMod 2) i x
  rw [← map_smul, simplyBlockedToFullyBlockedHomologyMap_oneVariableSpecializationHomologyClass,
    simplyBlockedToFullyBlockedHomologyMap_oneVariableSpecializationHomologyClass]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp only [SetLike.val_smul, map_smul, map_smulₛₗ]

/-- Any surviving variable `V_j` (`j ≠ i`) acts by zero under
`simplyBlockedToFullyBlockedHomologyMap`. -/
@[simp]
theorem simplyBlockedToFullyBlockedHomologyMap_X_smul (G : GridDiagram n) (i : Fin n)
    (j : {c : Fin n // c ≠ i}) (x : (G.simplyBlockedComplex (ZMod 2) i).homology ()) :
    simplyBlockedToFullyBlockedHomologyMap G i
        ((MvPolynomial.X j : MvPolynomial {c : Fin n // c ≠ i} (ZMod 2)) • x) =
      0 := by
  rw [simplyBlockedToFullyBlockedHomologyMap_smul, MvPolynomial.constantCoeff_X, zero_smul]

end SpecializationBridge

/-! ### Section 2: X-action chain homotopies, bigrading shift (-1, -1), and nullhomotopy -/

section XHomotopyBridge

variable {n : ℕ}

/-- Membership in `G.XHomotopyRectangles k x y` means `r` is empty and its covered squares meet
`G.XSet` solely at `(k, G.X k)`. -/
theorem xHomotopyRectangles_mem_iff (G : GridDiagram n) (k : Fin n) {x y : GridState n}
    (r : GridRectangleBetween x y) :
    r ∈ G.XHomotopyRectangles k x y ↔
      r.IsEmpty ∧ r.toGridRectangle.coveredSquares ∩ G.XSet = {(k, G.X k)} :=
  G.mem_XHomotopyRectangles k r

/-- No rectangle is counted by both `G.unblockedRectangles x y` and
`G.XHomotopyRectangles k x y`. -/
theorem xHomotopyRectangles_disjoint_unblocked (G : GridDiagram n) (k : Fin n)
    (x y : GridState n) :
    Disjoint (G.unblockedRectangles x y) (G.XHomotopyRectangles k x y) :=
  G.disjoint_unblockedRectangles_XHomotopyRectangles k x y

/-- The matrix entry `G.XHomotopyCoefficient R k x y` equals the sum of `O`-monomials over
`G.XHomotopyRectangles k x y`. -/
theorem xHomotopyCoefficient_eq_sum (G : GridDiagram n) (R : Type*) [CommSemiring R]
    (k : Fin n) (x y : GridState n) :
    G.XHomotopyCoefficient R k x y =
      ∑ r ∈ G.XHomotopyRectangles k x y, G.OMonomial R r.toGridRectangle :=
  G.XHomotopyCoefficient_def R k x y

/-- Matrix entry evaluation of `G.XHomotopy R k` on a generator. -/
theorem xHomotopy_single_apply (G : GridDiagram n) (R : Type*) [CommSemiring R]
    (k : Fin n) (x y : GridState n) :
    G.XHomotopy R k (Finsupp.single x 1) y = G.XHomotopyCoefficient R k x y :=
  G.XHomotopy_single_apply R k x y

/-- Evaluation of `G.XHomotopy R k` on an arbitrary chain `c`. -/
theorem xHomotopy_apply_apply (G : GridDiagram n) (R : Type*) [CommSemiring R]
    (k : Fin n) (c : GridChainMinus R n) (y : GridState n) :
    G.XHomotopy R k c y = c.sum fun x a => a * G.XHomotopyCoefficient R k x y :=
  G.XHomotopy_apply_apply R k c y

/-- Membership in `G.XHomotopyDecompositions k x z` characterizes pairs of empty rectangles where
one is unblocked and the other is counted by `H_k`. -/
theorem xHomotopyDecompositions_mem_iff (G : GridDiagram n) (k : Fin n) {x z : GridState n}
    (D : GridRectangleDecomposition x z) :
    D ∈ G.XHomotopyDecompositions k x z ↔
      D.first ∈ G.unblockedRectangles x D.middle ∧
          D.second ∈ G.XHomotopyRectangles k D.middle z ∨
        D.first ∈ G.XHomotopyRectangles k x D.middle ∧
          D.second ∈ G.unblockedRectangles D.middle z :=
  G.mem_XHomotopyDecompositions k D

/-- Every rectangle `r ∈ G.XHomotopyRectangles k x y` shifts the `O`-Maslov grading by `-1` and
the Alexander grading by `-1`, once each covered `O`-column variable `V_c` is weighted by
`(-2, -1)`. -/
theorem xHomotopy_maslov_alexander_shift (G : GridDiagram n) (k : Fin n) {x y : GridState n}
    {r : GridRectangleBetween x y} (hr : r ∈ G.XHomotopyRectangles k x y) :
    G.maslovO y - 2 * ((G.OColumns r.toGridRectangle).card : ℚ) = G.maslovO x - 1 ∧
      G.alexander y - ((G.OColumns r.toGridRectangle).card : ℚ) = G.alexander x - 1 := by
  have he : r.IsEmpty := ((G.mem_XHomotopyRectangles k r).mp hr).1
  exact ⟨G.maslovO_sub_two_mul_card_OColumns_eq_maslovO_sub_one he,
    G.alexander_sub_card_OColumns_eq_alexander_sub_one hr⟩

/-- Multiplying a basis monomial `V^e · x` by the `O`-monomial of `r ∈ G.1.XHomotopyRectangles`
shifts its `(O-Maslov, Alexander)` bidegree by `(-1, -1)`. -/
theorem xHomotopy_monomialBidegree_shift (G : OddComponentGridDiagram n) (k : Fin n)
    {x y : GridState n} {r : GridRectangleBetween x y}
    (hr : r ∈ G.1.XHomotopyRectangles k x y) (e : Fin n →₀ ℕ) :
    G.monomialBidegree y (e + ∑ c ∈ G.1.OColumns r.toGridRectangle, Finsupp.single c 1) =
      G.monomialBidegree x e - (1, 1) := by
  have hr_mem := (G.1.mem_XHomotopyRectangles k r).mp hr
  have hM := G.1.maslovOℤ_sub_two_mul_card_OColumns hr_mem.1
  have hXcard : (G.1.XSet ∩ r.toGridRectangle.coveredSquares).card = 1 := by
    rw [Finset.inter_comm, hr_mem.2, Finset.card_singleton]
  have hA := G.alexanderℤ_sub_card_OColumns_eq_sub_card r
  rw [hXcard, Nat.cast_one] at hA
  have hsum : ((e + ∑ c ∈ G.1.OColumns r.toGridRectangle,
      Finsupp.single (M := ℕ) c 1).degree : ℤ) =
      (e.degree : ℤ) + ((G.1.OColumns r.toGridRectangle).card : ℤ) := by
    rw [map_add, map_sum]
    simp
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, monomialBidegree_fst]
    rw [hsum]
    omega
  · simp only [Prod.snd_sub, monomialBidegree_snd]
    rw [hsum]
    omega

/-- **Unblocked `X`-homotopy bidegree shift**: `H_k` maps the homogeneous piece
`G.bigradedChainMinusPiece R g` into `G.bigradedChainMinusPiece R (g - (1, 1))`. -/
theorem xHomotopy_mem_bigradedChainMinusPiece (G : OddComponentGridDiagram n) (R : Type*)
    [CommSemiring R] (k : Fin n) {g : ℤ × ℤ} {c : GridChainMinus R n}
    (hc : c ∈ G.bigradedChainMinusPiece R g) :
    G.1.XHomotopy R k c ∈ G.bigradedChainMinusPiece R (g - (1, 1)) := by
  rw [sub_eq_add_neg]
  refine G.matrixMap_mem_bigradedChainMinusPiece_add R G 1 (G.1.XHomotopyCoefficient R k)
    (G.1.XHomotopy R k) ?_ (-(1, 1)) ?_ hc
  · intro c' y
    simp only [G.1.XHomotopy_apply_apply, Equiv.Perm.coe_one, id_eq, MvPolynomial.rename_id,
      AlgHom.coe_id]
  · intro x y w hw d
    obtain ⟨r, hr, rfl⟩ :=
      G.1.exists_mem_XHomotopyRectangles_of_mem_support_XHomotopyCoefficient R hw
    simpa only [Finsupp.mapDomain_id, Equiv.Perm.coe_one, sub_eq_add_neg] using
      xHomotopy_monomialBidegree_shift G k hr d

/-- **Simply blocked `X`-homotopy bidegree shift**: the specialized homotopy
`G.1.simplyBlockedXHomotopy R i k` maps `G.bigradedChainHatPiece R i g` into
`G.bigradedChainHatPiece R i (g - (1, 1))`. -/
theorem simplyBlockedXHomotopy_mem_bigradedChainHatPiece (G : OddComponentGridDiagram n)
    (R : Type*) [CommSemiring R] (i k : Fin n) {g : ℤ × ℤ} {c : GridChainHat R n i}
    (hc : c ∈ G.bigradedChainHatPiece R i g) :
    G.1.simplyBlockedXHomotopy R i k c ∈ G.bigradedChainHatPiece R i (g - (1, 1)) := by
  obtain ⟨b, hb, rfl⟩ := G.mem_bigradedChainHatPiece_iff_exists.mp hc
  rw [← G.1.simplyBlockedSpecialization_XHomotopy R i k b]
  exact G.simplyBlockedSpecialization_mem_bigradedChainHatPiece i
    (xHomotopy_mem_bigradedChainMinusPiece G R k hb)

/-- In characteristic two, every off-diagonal two-step decomposition sum for
`∂⁻ ∘ H_k + H_k ∘ ∂⁻` vanishes by pairing commuting and recut decompositions. -/
theorem xHomotopyDecompositions_offDiag_sum_zero (G : GridDiagram n) (R : Type*)
    [CommSemiring R] [CharP R 2] (k : Fin n) {x z : GridState n} (hzx : z ≠ x) :
    ∑ D ∈ G.XHomotopyDecompositions k x z, G.unblockedDecompositionWeight R D = 0 :=
  G.sum_XHomotopyDecompositions_eq_zero R k hzx

/-- In characteristic two, the anticommutator `∂⁻ ∘ H_k + H_k ∘ ∂⁻` on `GC⁻` equals
multiplication by `V_k + V_j`, where `O_j` is the `O`-marking in the row of `X_k`. -/
theorem xHomotopy_commutator_unblockedDifferential (G : GridDiagram n) (R : Type*)
    [CommSemiring R] [CharP R 2] (k : Fin n) :
    G.unblockedDifferential R ∘ₗ G.XHomotopy R k +
        G.XHomotopy R k ∘ₗ G.unblockedDifferential R =
      (MvPolynomial.X k + MvPolynomial.X (G.O.transpose (G.X k)) :
        MvPolynomial (Fin n) R) • LinearMap.id :=
  G.unblockedDifferential_comp_XHomotopy_add_XHomotopy_comp R k

/-- Chain homotopy between `V_c • 𝟙` and `V_c' • 𝟙` on `G.unblockedComplex R` when `c` and `c'`
lie on the same cycle of `G.componentPerm`. -/
theorem xHomotopy_unblocked_homotopy_of_sameCycle (G : GridDiagram n) (R : Type*) [CommRing R]
    [CharP R 2] {c c' : Fin n} (hcc' : G.componentPerm.SameCycle c c') :
    Nonempty (Homotopy
      ((MvPolynomial.X c : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R))
      ((MvPolynomial.X c' : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R))) := by
  obtain ⟨m, hm⟩ := hcc'.exists_nat_pow_eq
  exact G.nonempty_homotopy_X_smul_of_pow_componentPerm_apply R m hm

/-- Variables `V_c` and `V_c'` on the same link component induce equal maps on unblocked homology
and equal scalar actions on `G.unblockedHomology R`. -/
theorem xHomotopy_unblocked_homology_eq_of_sameCycle (G : GridDiagram n) (R : Type*) [CommRing R]
    [CharP R 2] {c c' : Fin n} (hcc' : G.componentPerm.SameCycle c c') :
    HomologicalComplex.homologyMap
        ((MvPolynomial.X c : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R)) () =
      HomologicalComplex.homologyMap
        ((MvPolynomial.X c' : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R)) () ∧
      ∀ x : G.unblockedHomology R,
        (MvPolynomial.X c : MvPolynomial (Fin n) R) • x =
          (MvPolynomial.X c' : MvPolynomial (Fin n) R) • x := by
  obtain ⟨m, hm⟩ := hcc'.exists_nat_pow_eq
  exact ⟨G.homologyMap_X_smul_eq_of_pow_componentPerm_apply R m hm,
    fun x => G.X_smul_unblockedHomology_eq_of_sameCycle hcc' x⟩

/-- **Homology-level nullhomotopy of the `X`-homotopy bridge**: for any grid diagram `G`,
variables on the same link component are chain homotopic on `G.unblockedComplex R`, induce
identical maps and actions on `G.unblockedHomology R`, and every variable on the component of the
blocked marking `i` induces the zero map on the homology of `G.simplyBlockedComplex R i`. -/
theorem xHomotopy_nullhomotopic_on_homology (G : GridDiagram n) (R : Type*) [CommRing R]
    [CharP R 2] :
    (∀ {c c' : Fin n}, G.componentPerm.SameCycle c c' →
      Nonempty (Homotopy
        ((MvPolynomial.X c : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R))
        ((MvPolynomial.X c' : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R))) ∧
      HomologicalComplex.homologyMap
          ((MvPolynomial.X c : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R)) () =
        HomologicalComplex.homologyMap
          ((MvPolynomial.X c' : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R)) () ∧
      ∀ x : G.unblockedHomology R,
        (MvPolynomial.X c : MvPolynomial (Fin n) R) • x =
          (MvPolynomial.X c' : MvPolynomial (Fin n) R) • x) ∧
    (∀ (i : Fin n) {c : {c : Fin n // c ≠ i}}, G.componentPerm.SameCycle i c →
      HomologicalComplex.homologyMap
        ((MvPolynomial.X c : MvPolynomial {c : Fin n // c ≠ i} R) •
          𝟙 (G.simplyBlockedComplex R i)) () = 0) := by
  refine ⟨fun hcc' => ?_, fun i c hc =>
    G.homologyMap_X_smul_simplyBlockedComplex_eq_zero_of_sameCycle R hc⟩
  exact ⟨xHomotopy_unblocked_homotopy_of_sameCycle G R hcc',
    xHomotopy_unblocked_homology_eq_of_sameCycle G R hcc'⟩

/-- **Knot specialization of `X`-homotopy homology actions**: on a knot grid `hG : G.IsKnot`,
all polynomial variables are chain homotopic on `GC⁻`, agree with `U` on `GH⁻`, and act by zero
(via constant coefficient) on simply blocked homology `G-hat`. -/
theorem xHomotopy_isKnot_homology_action {G : GridDiagram n} (hG : G.IsKnot) (R : Type*)
    [CommRing R] [CharP R 2] :
    (∀ c c' : Fin n,
      Nonempty (Homotopy
        ((MvPolynomial.X c : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R))
        ((MvPolynomial.X c' : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R))) ∧
      HomologicalComplex.homologyMap
          ((MvPolynomial.X c : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R)) () =
        HomologicalComplex.homologyMap
          ((MvPolynomial.X c' : MvPolynomial (Fin n) R) • 𝟙 (G.unblockedComplex R)) () ∧
      ∀ x : G.unblockedHomology R,
        let _ := hG.unblockedHomologyModule R
        (Polynomial.X : Polynomial R) • x = (MvPolynomial.X c : MvPolynomial (Fin n) R) • x) ∧
    (∀ (i : Fin n) (c : {c : Fin n // c ≠ i}) (p : MvPolynomial {c : Fin n // c ≠ i} R)
      (y : hG.simplyBlockedHomology R i),
      (MvPolynomial.X c : MvPolynomial {c : Fin n // c ≠ i} R) • y = 0 ∧
      p • y =
        (MvPolynomial.C (MvPolynomial.constantCoeff p) :
          MvPolynomial {c : Fin n // c ≠ i} R) • y) :=
  ⟨fun c c' => ⟨hG.nonempty_homotopy_X_smul R c c', hG.homologyMap_X_smul_eq R c c',
      fun x => hG.X_smul_unblockedHomology c x⟩,
    fun _ c p y => ⟨hG.X_smul_simplyBlockedHomology R c y,
      hG.smul_simplyBlockedHomology R p y⟩⟩

end XHomotopyBridge

/-! ### Section 3: Maslov drop by 1 and Ozsváth–Stipsicz–Szabó Ch. 4 short-exact filtration -/

section MaslovDropAndFiltration

variable {n : ℕ}

/-- Rectangle-level Maslov drop by `1` and Alexander preservation: any fully blocked empty
rectangle `r ∈ G.fullyBlockedRectangles x y` lowers `maslovO`, `maslovOℤ`, `maslovX`, and
`maslovXℤ` by `1`, and preserves `alexander` and `alexanderTwoℤ`. -/
theorem fullyBlockedRectangles_maslovDrop_one (G : GridDiagram n) {x y : GridState n}
    {r : GridRectangleBetween x y} (hr : r ∈ G.fullyBlockedRectangles x y) :
    G.maslovO y = G.maslovO x - 1 ∧
      G.maslovOℤ y = G.maslovOℤ x - 1 ∧
      G.maslovX y = G.maslovX x - 1 ∧
      G.maslovXℤ y = G.maslovXℤ x - 1 ∧
      G.alexander y = G.alexander x ∧
      G.alexanderTwoℤ y = G.alexanderTwoℤ x := by
  obtain ⟨he, ha⟩ := (G.mem_fullyBlockedRectangles x y r).mp hr
  have hO := r.disjoint_coveredSquares_OSet_of_avoidsMarkings ha
  have hX := r.disjoint_coveredSquares_XSet_of_avoidsMarkings ha
  have hMO : G.maslovO y = G.maslovO x - 1 := by
    have h := G.maslovO_sub_maslovO_eq_one_of_disjoint_coveredSquares r he hO
    linarith
  have hMX : G.maslovX y = G.maslovX x - 1 := by
    have h := G.maslovX_sub_maslovX_eq_one_of_disjoint_coveredSquares r he hX
    linarith
  have hA : G.alexander y = G.alexander x :=
    (G.alexander_eq_alexander_of_disjoint_coveredSquares r
      (Finset.disjoint_union_right.mpr ⟨hO, hX⟩)).symm
  have hMOZ : G.maslovOℤ y = G.maslovOℤ x - 1 := by
    have hq := hMO
    rw [G.maslovO_eq_intCast, G.maslovO_eq_intCast] at hq
    exact_mod_cast hq
  have hMXZ : G.maslovXℤ y = G.maslovXℤ x - 1 := by
    have hq := hMX
    rw [G.maslovX_eq_intCast, G.maslovX_eq_intCast] at hq
    exact_mod_cast hq
  have hAZ : G.alexanderTwoℤ y = G.alexanderTwoℤ x := by
    have hq : 2 * G.alexander y = 2 * G.alexander x := by rw [hA]
    rw [G.two_mul_alexander_eq_intCast, G.two_mul_alexander_eq_intCast] at hq
    exact_mod_cast hq
  exact ⟨hMO, hMOZ, hMX, hMXZ, hA, hAZ⟩

/-- **Maslov drop by 1 for the fully blocked differential**: if
`G.fullyBlockedDifferentialOnGenerator x y ≠ 0`, then `y` has both `O`-Maslov and `X`-Maslov
gradings one less than `x` (over `ℚ` and `ℤ`) and the same Alexander grading (`alexander` and
`alexanderTwoℤ`). -/
theorem fullyBlockedDiff_maslovDrop_one (G : GridDiagram n) {x y : GridState n}
    (h : G.fullyBlockedDifferentialOnGenerator x y ≠ 0) :
    G.maslovO y = G.maslovO x - 1 ∧
      G.maslovOℤ y = G.maslovOℤ x - 1 ∧
      G.maslovX y = G.maslovX x - 1 ∧
      G.maslovXℤ y = G.maslovXℤ x - 1 ∧
      G.alexander y = G.alexander x ∧
      G.alexanderTwoℤ y = G.alexanderTwoℤ x := by
  rw [G.fullyBlockedDifferentialOnGenerator_apply, G.fullyBlockedRectangleCount_def] at h
  have hcard : (G.fullyBlockedRectangles x y).card ≠ 0 := by
    intro h0
    simp [h0] at h
  obtain ⟨r, hr⟩ := Finset.card_ne_zero.mp hcard
  exact fullyBlockedRectangles_maslovDrop_one G hr

/-- On an odd-component grid diagram, any rectangle `r ∈ G.1.fullyBlockedRectangles x y` drops
`G.bidegree` by `(1, 0)`. -/
theorem oddComponent_fullyBlockedRectangles_bidegree_drop (G : OddComponentGridDiagram n)
    {x y : GridState n} {r : GridRectangleBetween x y}
    (hr : r ∈ G.1.fullyBlockedRectangles x y) :
    G.bidegree y = G.bidegree x - (1, 0) :=
  G.bidegree_eq_sub_of_mem_fullyBlockedRectangles hr

/-- On an odd-component grid diagram, any nonzero matrix entry of the fully blocked differential
drops `G.bidegree` by `(1, 0)`. -/
theorem oddComponent_fullyBlockedDiff_bidegree_drop (G : OddComponentGridDiagram n)
    {x y : GridState n} (h : G.1.fullyBlockedDifferentialOnGenerator x y ≠ 0) :
    G.bidegree y = G.bidegree x - (1, 0) := by
  rw [G.1.fullyBlockedDifferentialOnGenerator_apply] at h
  exact G.bidegree_eq_sub_of_fullyBlockedRectangleCount_ne_zero h

/-- **Ozsváth–Stipsicz–Szabó Ch. 4 short-exact filtration and exact triangle**: packages
1. `(G.1.simplyBlockedShortComplex R i).ShortExact`,
2. the three exactness properties of the induced homology triangle (`X_i • ·`,
   `simplyBlockedHomologyMap`, `simplyBlockedHomologyδ`), and
3. the bigraded chain-level short exact sequence (`gradedUnblockedX` injective, exact with
   `gradedSimplyBlockedSpecialization`, which is surjective). -/
theorem unblocked_simplyBlocked_shortExact_and_triangle (G : OddComponentGridDiagram n)
    (R : Type*) [CommRing R] [CharP R 2] (i : Fin n) :
    (G.1.simplyBlockedShortComplex R i).ShortExact ∧
      Function.Exact
        (fun x : G.1.unblockedHomology R => (MvPolynomial.X i : MvPolynomial (Fin n) R) • x)
        (G.1.simplyBlockedHomologyMap R i).hom ∧
      Function.Exact (G.1.simplyBlockedHomologyMap R i).hom
        (G.1.simplyBlockedHomologyδ R i).hom ∧
      Function.Exact (G.1.simplyBlockedHomologyδ R i).hom
        (fun x : G.1.unblockedHomology R => (MvPolynomial.X i : MvPolynomial (Fin n) R) • x) ∧
      (∀ g : ℤ × ℤ,
        Function.Injective (G.gradedUnblockedX R i g) ∧
          Function.Exact (G.gradedUnblockedX R i g)
            (G.gradedSimplyBlockedSpecialization R i (g - (2, 1))) ∧
          Function.Surjective (G.gradedSimplyBlockedSpecialization R i (g - (2, 1)))) :=
  ⟨G.1.simplyBlockedShortComplex_shortExact R i,
    G.1.exact_X_smul_simplyBlockedHomologyMap R i,
    G.1.exact_simplyBlockedHomologyMap_δ R i,
    G.1.exact_simplyBlockedHomologyδ_X_smul R i,
    fun g => ⟨G.gradedUnblockedX_injective R i g,
      G.exact_gradedUnblockedX_gradedSimplyBlockedSpecialization R i g,
      G.gradedSimplyBlockedSpecialization_surjective R i (g - (2, 1))⟩⟩

/-- Knot-grid specialization of the exact homology triangle relating `GH⁻` (as an `R[U]`-module)
to `G-hat` via `simplyBlockedHomologyMap` and `simplyBlockedHomologyδ`. -/
theorem isKnot_unblocked_simplyBlocked_triangle {G : GridDiagram n} (hG : G.IsKnot) (R : Type*)
    [CommRing R] [CharP R 2] (i : Fin n) :
    (G.simplyBlockedShortComplex R i).ShortExact ∧
      (let _ := hG.unblockedHomologyModule R
      Function.Exact
        (fun x : G.unblockedHomology R => (Polynomial.X : Polynomial R) • x)
        ((G.simplyBlockedHomologyMap R i).hom :
          G.unblockedHomology R → hG.simplyBlockedHomology R i)) ∧
      Function.Exact (G.simplyBlockedHomologyMap R i).hom
        (G.simplyBlockedHomologyδ R i).hom ∧
      (let _ := hG.unblockedHomologyModule R
      Function.Exact
        ((G.simplyBlockedHomologyδ R i).hom :
          hG.simplyBlockedHomology R i → G.unblockedHomology R)
        (fun x : G.unblockedHomology R => (Polynomial.X : Polynomial R) • x)) :=
  ⟨G.simplyBlockedShortComplex_shortExact R i,
    hG.exact_X_smul_simplyBlockedHomologyMap i,
    G.exact_simplyBlockedHomologyMap_δ R i,
    hG.exact_simplyBlockedHomologyδ_X_smul i⟩

end MaslovDropAndFiltration

/-! ### Section 4: Graded Euler-characteristic compatibility, transpose invariance, and witnesses
-/

section EulerCharAndTranspose

variable {n : ℕ}

private def explicitEquivOfComplexEquiv {G G' : GridDiagram n} {K : Type*} [Field K] [CharP K 2]
    {i j : Fin n}
    {σ : MvPolynomial {c : Fin n // c ≠ i} K →+* MvPolynomial {c : Fin n // c ≠ j} K}
    {σ' : MvPolynomial {c : Fin n // c ≠ j} K →+* MvPolynomial {c : Fin n // c ≠ i} K}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (E : (G.simplyBlockedComplex K i).X () ≃ₛₗ[σ] (G'.simplyBlockedComplex K j).X ()) :
    GridChainHat K n i ≃ₛₗ[σ] GridChainHat K n j :=
  (G.simplyBlockedChainEquiv K i).symm.trans (E.trans (G'.simplyBlockedChainEquiv K j))

private theorem explicitEquivOfComplexEquiv_intertwines {G G' : GridDiagram n} {K : Type*}
    [Field K] [CharP K 2] {i j : Fin n}
    {σ : MvPolynomial {c : Fin n // c ≠ i} K →+* MvPolynomial {c : Fin n // c ≠ j} K}
    {σ' : MvPolynomial {c : Fin n // c ≠ j} K →+* MvPolynomial {c : Fin n // c ≠ i} K}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (E : (G.simplyBlockedComplex K i).X () ≃ₛₗ[σ] (G'.simplyBlockedComplex K j).X ())
    (hE : ∀ c : (G.simplyBlockedComplex K i).X (),
      (G'.simplyBlockedComplex K j).d () () (E c) =
        E ((G.simplyBlockedComplex K i).d () () c))
    (c : GridChainHat K n i) :
    G'.simplyBlockedDifferential K j (explicitEquivOfComplexEquiv E c) =
      explicitEquivOfComplexEquiv E (G.simplyBlockedDifferential K i c) := by
  let z := (G.simplyBlockedChainEquiv K i).symm c
  have hz : G.simplyBlockedChainEquiv K i z = c :=
    (G.simplyBlockedChainEquiv K i).apply_symm_apply c
  rw [← hz]
  simp only [explicitEquivOfComplexEquiv, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  rw [← G'.simplyBlockedChainEquiv_d K j (E z), hE z, ← G.simplyBlockedChainEquiv_d K i z,
    LinearEquiv.symm_apply_apply]

private theorem explicitEquivOfComplexEquiv_mem_piece {G G' : GridDiagram n} (hG : G.IsKnot)
    (hG' : G'.IsKnot) {K : Type*} [Field K] [CharP K 2] {i j : Fin n}
    {σ : MvPolynomial {c : Fin n // c ≠ i} K →+* MvPolynomial {c : Fin n // c ≠ j} K}
    {σ' : MvPolynomial {c : Fin n // c ≠ j} K →+* MvPolynomial {c : Fin n // c ≠ i} K}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (E : (G.simplyBlockedComplex K i).X () ≃ₛₗ[σ] (G'.simplyBlockedComplex K j).X ())
    (hpiece : ∀ (g : ℤ × ℤ) (c : (G.simplyBlockedComplex K i).X ()),
      G.simplyBlockedChainEquiv K i c ∈
          hG.toOddComponentGridDiagram.bigradedChainHatPiece K i g →
        G'.simplyBlockedChainEquiv K j (E c) ∈
          hG'.toOddComponentGridDiagram.bigradedChainHatPiece K j g)
    (g : ℤ × ℤ) (c : GridChainHat K n i)
    (hc : c ∈ hG.toOddComponentGridDiagram.bigradedChainHatPiece K i g) :
    explicitEquivOfComplexEquiv E c ∈
      hG'.toOddComponentGridDiagram.bigradedChainHatPiece K j g := by
  let z := (G.simplyBlockedChainEquiv K i).symm c
  have hz : G.simplyBlockedChainEquiv K i z = c :=
    (G.simplyBlockedChainEquiv K i).apply_symm_apply c
  simpa only [explicitEquivOfComplexEquiv, LinearEquiv.trans_apply, z] using
    hpiece g z (hz.symm ▸ hc)

/-- A categorical chain equivalence `E` between `(G.simplyBlockedComplex K i).X ()` and
`(G'.simplyBlockedComplex K j).X ()` intertwining the differentials, fixing ground scalars `K`,
and preserving bigraded pieces via `simplyBlockedChainEquiv` identifies the bigraded Poincaré
series of `G-hat`. -/
theorem simplyBlockedChainEquiv_poincareSeries_eq {G G' : GridDiagram n} (hG : G.IsKnot)
    (hG' : G'.IsKnot) (K : Type*) [Field K] [CharP K 2] (i j : Fin n)
    {σ : MvPolynomial {c : Fin n // c ≠ i} K →+* MvPolynomial {c : Fin n // c ≠ j} K}
    {σ' : MvPolynomial {c : Fin n // c ≠ j} K →+* MvPolynomial {c : Fin n // c ≠ i} K}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (E : (G.simplyBlockedComplex K i).X () ≃ₛₗ[σ] (G'.simplyBlockedComplex K j).X ())
    (hE : ∀ c : (G.simplyBlockedComplex K i).X (),
      (G'.simplyBlockedComplex K j).d () () (E c) =
        E ((G.simplyBlockedComplex K i).d () () c))
    (hσ : ∀ r : K, σ (MvPolynomial.C r) = MvPolynomial.C r)
    (hpiece : ∀ (g : ℤ × ℤ) (c : (G.simplyBlockedComplex K i).X ()),
      G.simplyBlockedChainEquiv K i c ∈
          hG.toOddComponentGridDiagram.bigradedChainHatPiece K i g →
        G'.simplyBlockedChainEquiv K j (E c) ∈
          hG'.toOddComponentGridDiagram.bigradedChainHatPiece K j g) :
    hG'.bigradedSimplyBlockedHomologyPoincareSeries K j =
      hG.bigradedSimplyBlockedHomologyPoincareSeries K i :=
  hG.bigradedSimplyBlockedHomologyPoincareSeries_eq_of_intertwining K hG'
    (explicitEquivOfComplexEquiv E) (explicitEquivOfComplexEquiv_intertwines E hE) hσ
    (explicitEquivOfComplexEquiv_mem_piece hG hG' E hpiece)

/-- **Euler-characteristic compatibility via categorical chain equivalence**: a semilinear
equivalence `E : (G.simplyBlockedComplex K i).X () ≃ₛₗ[σ] (G'.simplyBlockedComplex K j).X ()`
intertwining the categorical complex differentials, fixing `K`, and preserving bigraded pieces via
`simplyBlockedChainEquiv` identifies the graded simply blocked homology Euler characteristics. -/
theorem simplyBlockedChainEquiv_eulerChar_eq {G G' : GridDiagram n} (hG : G.IsKnot)
    (hG' : G'.IsKnot) (K : Type*) [Field K] [CharP K 2] (i j : Fin n)
    {σ : MvPolynomial {c : Fin n // c ≠ i} K →+* MvPolynomial {c : Fin n // c ≠ j} K}
    {σ' : MvPolynomial {c : Fin n // c ≠ j} K →+* MvPolynomial {c : Fin n // c ≠ i} K}
    [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (E : (G.simplyBlockedComplex K i).X () ≃ₛₗ[σ] (G'.simplyBlockedComplex K j).X ())
    (hE : ∀ c : (G.simplyBlockedComplex K i).X (),
      (G'.simplyBlockedComplex K j).d () () (E c) =
        E ((G.simplyBlockedComplex K i).d () () c))
    (hσ : ∀ r : K, σ (MvPolynomial.C r) = MvPolynomial.C r)
    (hpiece : ∀ (g : ℤ × ℤ) (c : (G.simplyBlockedComplex K i).X ()),
      G.simplyBlockedChainEquiv K i c ∈
          hG.toOddComponentGridDiagram.bigradedChainHatPiece K i g →
        G'.simplyBlockedChainEquiv K j (E c) ∈
          hG'.toOddComponentGridDiagram.bigradedChainHatPiece K j g) :
    hG'.gradedSimplyBlockedHomologyEulerChar K j =
      hG.gradedSimplyBlockedHomologyEulerChar K i :=
  hG.gradedSimplyBlockedHomologyEulerChar_eq_of_intertwining K hG'
    (explicitEquivOfComplexEquiv E) (explicitEquivOfComplexEquiv_intertwines E hE) hσ
    (explicitEquivOfComplexEquiv_mem_piece hG hG' E hpiece)

private theorem simplyBlockedTransposeEquiv_mem_bigradedChainHatPiece
    (G : OddComponentGridDiagram n) (R : Type*) [CommSemiring R] (i : Fin n) {g : ℤ × ℤ}
    {c : GridChainHat R n i} (hc : c ∈ G.bigradedChainHatPiece R i g) :
    G.1.simplyBlockedTransposeEquiv R i c ∈ G.transpose.bigradedChainHatPiece R (G.1.O i) g := by
  classical
  rw [mem_bigradedChainHatPiece] at hc ⊢
  intro x e he
  let σ : {c : Fin n // c ≠ i} ≃ {c : Fin n // c ≠ G.1.O i} :=
    G.1.O.toPerm.subtypeEquiv fun c =>
      not_congr (G.1.O.toPerm.injective.eq_iff (a := c) (b := i)).symm
  rw [GridDiagram.simplyBlockedTransposeEquiv_apply, simplyBlockedRenameEquiv_apply,
    MvPolynomial.support_rename_of_injective σ.injective, Finset.mem_image] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  have hM := G.1.maslovOℤ_transpose x.transpose
  have hA := G.alexanderℤ_transpose x.transpose
  rw [GridState.transpose_transpose] at hM hA
  have hdeg : ((Finsupp.mapDomain σ e₀).degree : ℤ) = (e₀.degree : ℤ) := by
    rw [Finsupp.degree_mapDomain]
  have hbi : G.transpose.bidegree x = G.bidegree x.transpose := by
    apply Prod.ext
    · simp only [bidegree_fst, hM]
    · simp only [bidegree_snd, hA]
  rw [hbi, hdeg]
  exact hc x.transpose e₀ he₀

private def simplyBlockedTransposeComplexEquiv (G : GridDiagram n) (K : Type*) [Field K]
    [CharP K 2] (i : Fin n) :
    (G.simplyBlockedComplex K i).X () ≃ₛₗ[
        ((simplyBlockedRenameEquiv K G.O.toPerm i).toRingEquiv :
          MvPolynomial {c : Fin n // c ≠ i} K →+*
            MvPolynomial {c : Fin n // c ≠ G.O i} K)]
      (G.transpose.simplyBlockedComplex K (G.O i)).X () :=
  (G.simplyBlockedChainEquiv K i).trans
    ((G.simplyBlockedTransposeEquiv K i).trans
      (G.transpose.simplyBlockedChainEquiv K (G.O i)).symm)

private theorem simplyBlockedTransposeComplexEquiv_d (G : GridDiagram n) (K : Type*) [Field K]
    [CharP K 2] (i : Fin n) (c : (G.simplyBlockedComplex K i).X ()) :
    (G.transpose.simplyBlockedComplex K (G.O i)).d () ()
        (simplyBlockedTransposeComplexEquiv G K i c) =
      simplyBlockedTransposeComplexEquiv G K i ((G.simplyBlockedComplex K i).d () () c) := by
  apply (G.transpose.simplyBlockedChainEquiv K (G.O i)).injective
  simp only [simplyBlockedTransposeComplexEquiv, LinearEquiv.trans_apply,
    simplyBlockedChainEquiv_d, LinearEquiv.apply_symm_apply,
    simplyBlockedDifferential_transpose_simplyBlockedTransposeEquiv]

/-- **Diagonal reflection invariance of the simply blocked Poincaré series**: for a knot grid
`hG : G.IsKnot`, diagonal reflection `G.transpose` (moving the blocked column from `i` to
`G.O i`) preserves `bigradedSimplyBlockedHomologyPoincareSeries`. -/
theorem bigradedSimplyBlockedHomologyPoincareSeries_transpose {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] (i : Fin n) :
    (G.isKnot_transpose.mpr hG).bigradedSimplyBlockedHomologyPoincareSeries K (G.O i) =
      hG.bigradedSimplyBlockedHomologyPoincareSeries K i := by
  refine simplyBlockedChainEquiv_poincareSeries_eq hG (G.isKnot_transpose.mpr hG) K i (G.O i)
    (simplyBlockedTransposeComplexEquiv G K i)
    (simplyBlockedTransposeComplexEquiv_d G K i)
    (fun r => (simplyBlockedRenameEquiv K G.O.toPerm i).commutes r)
    (fun g c hc => ?_)
  have htr : (G.isKnot_transpose.mpr hG).toOddComponentGridDiagram =
      hG.toOddComponentGridDiagram.transpose :=
    Subtype.ext (hG.toOddComponentGridDiagram.val_transpose).symm
  rw [htr]
  simp only [simplyBlockedTransposeComplexEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact simplyBlockedTransposeEquiv_mem_bigradedChainHatPiece hG.toOddComponentGridDiagram K i hc

/-- **Diagonal reflection invariance of the simply blocked Euler characteristic**: for a knot grid
`hG : G.IsKnot`, diagonal reflection `G.transpose` (moving the blocked column from `i` to
`G.O i`) preserves `gradedSimplyBlockedHomologyEulerChar`. -/
theorem gradedSimplyBlockedHomologyEulerChar_transpose {G : GridDiagram n} (hG : G.IsKnot)
    (K : Type*) [Field K] [CharP K 2] (i : Fin n) :
    (G.isKnot_transpose.mpr hG).gradedSimplyBlockedHomologyEulerChar K (G.O i) =
      hG.gradedSimplyBlockedHomologyEulerChar K i := by
  refine simplyBlockedChainEquiv_eulerChar_eq hG (G.isKnot_transpose.mpr hG) K i (G.O i)
    (simplyBlockedTransposeComplexEquiv G K i)
    (simplyBlockedTransposeComplexEquiv_d G K i)
    (fun r => (simplyBlockedRenameEquiv K G.O.toPerm i).commutes r)
    (fun g c hc => ?_)
  have htr : (G.isKnot_transpose.mpr hG).toOddComponentGridDiagram =
      hG.toOddComponentGridDiagram.transpose :=
    Subtype.ext (hG.toOddComponentGridDiagram.val_transpose).symm
  rw [htr]
  simp only [simplyBlockedTransposeComplexEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact simplyBlockedTransposeEquiv_mem_bigradedChainHatPiece hG.toOddComponentGridDiagram K i hc

/-- **Graded fully blocked Euler-characteristic compatibility**: for any odd-component grid
diagram `G`, the chain-complex Euler characteristic of `G.gradedFullyBlockedComplex a`, the
homology Euler characteristic `G.alexanderHomologyEulerChar a`, and the Alexander Euler
characteristic `G.alexanderEulerChar (ZMod 2) a` all coincide, and `G.gradedHomologyEulerChar`
equals the alternating grid state sum `G.1.stateSum`. -/
theorem gradedFullyBlockedComplex_eulerChar_compat (G : OddComponentGridDiagram n) (a : ℤ) :
    (G.gradedFullyBlockedComplex a).eulerChar = G.alexanderEulerChar (ZMod 2) a ∧
      G.alexanderHomologyEulerChar a = G.alexanderEulerChar (ZMod 2) a ∧
      G.gradedHomologyEulerChar = G.1.stateSum :=
  ⟨G.eulerChar_gradedFullyBlockedComplex a,
    G.alexanderHomologyEulerChar_eq_alexanderEulerChar a,
    G.gradedHomologyEulerChar_eq_gradedEulerChar.trans (G.gradedEulerChar_eq_stateSum (ZMod 2))⟩

/-- Concrete non-vacuity witness on `GridDiagram.twoByTwo`: its simply blocked Poincaré series and
graded Euler characteristic equal `1` (both directly at column `0` and after transpose at
`twoByTwo.O 0`), and its fully blocked homology has `ZMod 2`-dimension `2`. -/
theorem twoByTwo_simplyBlocked_eulerChar_witness (K : Type*) [Field K] [CharP K 2] :
    GridDiagram.twoByTwo.isKnot_of_two.bigradedSimplyBlockedHomologyPoincareSeries K 0 = 1 ∧
      GridDiagram.twoByTwo.isKnot_of_two.gradedSimplyBlockedHomologyEulerChar K 0 = 1 ∧
      (GridDiagram.twoByTwo.isKnot_transpose.mpr
          GridDiagram.twoByTwo.isKnot_of_two).gradedSimplyBlockedHomologyEulerChar K
          (GridDiagram.twoByTwo.O 0) = 1 ∧
      Module.finrank (ZMod 2) GridDiagram.twoByTwo.fullyBlockedHomology = 2 := by
  refine ⟨bigradedSimplyBlockedHomologyPoincareSeries_twoByTwo K,
    gradedSimplyBlockedHomologyEulerChar_twoByTwo K, ?_,
    finrank_fullyBlockedHomology_of_two GridDiagram.twoByTwo⟩
  rw [gradedSimplyBlockedHomologyEulerChar_transpose GridDiagram.twoByTwo.isKnot_of_two K 0,
    gradedSimplyBlockedHomologyEulerChar_twoByTwo K]

/-- Concrete non-vacuity witness on `GridDiagram.unknot 1`: the subdiagonal state
`x = GridState.subdiagonal 3` and its column swap `y = x.swapColumns 0 1` satisfy
`(unknot 1).fullyBlockedDifferentialOnGenerator x y = 1 ≠ 0`, and `y` drops every Maslov grading
by `1` while preserving the Alexander grading. -/
theorem unknotOne_fullyBlockedDiff_maslovDrop_witness :
    let x := GridState.subdiagonal 3
    let y := x.swapColumns 0 1
    (unknot 1).fullyBlockedDifferentialOnGenerator x y = 1 ∧
      (unknot 1).fullyBlockedDifferentialOnGenerator x y ≠ 0 ∧
      (unknot 1).maslovO y = (unknot 1).maslovO x - 1 ∧
      (unknot 1).maslovOℤ y = (unknot 1).maslovOℤ x - 1 ∧
      (unknot 1).maslovX y = (unknot 1).maslovX x - 1 ∧
      (unknot 1).maslovXℤ y = (unknot 1).maslovXℤ x - 1 ∧
      (unknot 1).alexander y = (unknot 1).alexander x ∧
      (unknot 1).alexanderTwoℤ y = (unknot 1).alexanderTwoℤ x := by
  intro x y
  have hcount : (unknot 1).fullyBlockedDifferentialOnGenerator x y = 1 := by
    rw [fullyBlockedDifferentialOnGenerator_apply]
    simpa only [x, y, show (0 : Fin 3) + 1 = 1 by decide] using
      fullyBlockedRectangleCount_unknot_one_subdiagonal (0 : Fin 3)
  have hne : (unknot 1).fullyBlockedDifferentialOnGenerator x y ≠ 0 := by
    rw [hcount]
    exact one_ne_zero
  exact ⟨hcount, hne, fullyBlockedDiff_maslovDrop_one (unknot 1) hne⟩

/-- Concrete non-vacuity witness on `GridDiagram.torusLink 1 2` (right-handed/left-handed
trefoil grid): its graded homology Euler characteristic equals its state sum and factors as
`(1 - T (-2)) ^ 4 * (T 2 - 1 + T (-2))`, compatible with `gradedFullyBlockedComplex`. -/
theorem torusLinkOneTwo_gridEulerChar_witness (a : ℤ) :
    let G := GridDiagram.isKnot_torusLink_one_two.toOddComponentGridDiagram
    (G.gradedFullyBlockedComplex a).eulerChar = G.alexanderEulerChar (ZMod 2) a ∧
      G.alexanderHomologyEulerChar a = G.alexanderEulerChar (ZMod 2) a ∧
      G.gradedHomologyEulerChar = G.1.stateSum ∧
      G.gradedHomologyEulerChar = (1 - T (-2)) ^ 4 * (T 2 - 1 + T (-2)) := by
  intro G
  obtain ⟨h1, h2, h3⟩ := gradedFullyBlockedComplex_eulerChar_compat G a
  exact ⟨h1, h2, h3, OddComponentGridDiagram.gradedHomologyEulerChar_torusLink_one_two⟩

end EulerCharAndTranspose

end KnotTheory.GridXHomotopyKhovanovInterop
