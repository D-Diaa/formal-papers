/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Bialgebra.Quotient
public import PaperLib.Algebra.HopfAlgebra.Antipode
public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.ChordSplitting
public import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.DiagramConnectedSum
public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import all PaperLib.Combinatorics.ChordDiagram.WeightSystem
import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.ChordSplittingCoassoc
import PaperLib.KnotTheory.Vassiliev.ChmutovDuzhinHopfLie.FourTermSplit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Bialgebra.Quotient
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Coalgebra.Quotient
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TwoSidedIdeal.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Coalgebra.Cocommutative
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.RingTheory.GradedAlgebra.Quotient

/-!
# Bar-Natan's Chord Diagram Hopf Algebra and its Deframed Quotient

This module constructs Bar-Natan's connected graded commutative and cocommutative Hopf algebra
`ChordDiagramAlgebra R` on chord diagrams modulo `(4T)`, together with its framing ideal
`framingIdeal R` and deframed quotient Hopf algebra `DeframedChordDiagramAlgebra R`, using
standard Lean axioms.

## Main definitions

* `KnotTheory.Vassiliev.vassilievMul`, `KnotTheory.Vassiliev.castVassiliev`: connected-sum
  multiplication and degree transport on `VassilievModule`.
* `KnotTheory.Vassiliev.ChordDiagramAlgebra`, `KnotTheory.Vassiliev.chordDiagramOf`,
  `KnotTheory.Vassiliev.chordGrade`, `KnotTheory.Vassiliev.chordComul`,
  `KnotTheory.Vassiliev.chordCounit`: graded commutative cocommutative chord-diagram bialgebra.
* `KnotTheory.Vassiliev.framingCoideal`, `KnotTheory.Vassiliev.framingIdeal`,
  `KnotTheory.Vassiliev.DeframedChordDiagramAlgebra`,
  `KnotTheory.Vassiliev.deframedQuotientBialgHom`, `KnotTheory.Vassiliev.deframedGrade`:
  framing ideal and deframed quotient algebra.
* `KnotTheory.Vassiliev.primTwo`, `KnotTheory.Vassiliev.deframedPrimTwo`: degree-`2` primitive
  elements surviving deframing.

## Main results

* `KnotTheory.Vassiliev.vassilievMul_comm`, `KnotTheory.Vassiliev.vassilievMul_assoc`,
  `KnotTheory.Vassiliev.chordComul_mul`, `KnotTheory.Vassiliev.chordCounit_mul`: graded
  commutative bialgebra laws on `ChordDiagramAlgebra R`.
* `KnotTheory.Vassiliev.instIsConnectedGradedChordGrade`,
  `KnotTheory.Vassiliev.instHopfAlgebraChordDiagramAlgebra`,
  `KnotTheory.Vassiliev.antipode_chordDiagramAlgebra_apply`: connected graded Hopf structure and
  Takeuchi antipode identification on `ChordDiagramAlgebra R`.
* `KnotTheory.Vassiliev.framingIdeal_eq_span`, `KnotTheory.Vassiliev.framingIdeal_isHomogeneous`,
  `KnotTheory.Vassiliev.instIsConnectedGradedDeframedGrade`,
  `KnotTheory.Vassiliev.instHopfAlgebraDeframedChordDiagramAlgebra`,
  `KnotTheory.Vassiliev.antipode_deframedChordDiagramAlgebra_apply`: principal homogeneity of the
  framing ideal and connected graded Hopf structure on `DeframedChordDiagramAlgebra R`.
* `KnotTheory.Vassiliev.isPrimitiveElem_primTwo`,
  `KnotTheory.Vassiliev.isPrimitiveElem_deframedPrimTwo`,
  `KnotTheory.Vassiliev.deframedPrimTwo_ne_zero`, `KnotTheory.Vassiliev.primTwo_ne_zero`:
  primitivity and nonvanishing over any nontrivial commutative ring.

## References

* D. Bar-Natan, *On the Vassiliev knot invariants*, Topology **34** (1995), 423--472,
  doi:10.1016/0040-9383(95)93237-2.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants*, Cambridge
  University Press, 2012, doi:10.1017/cbo9781139107846.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics **155**, Springer-Verlag, 1995,
  doi:10.1007/978-1-4612-0783-2.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics **82**, AMS, 1993, doi:10.1090/cbms/082.
-/

public section

open scoped TensorProduct BigOperators DirectSum
open Combinatorics PaperLib.KnotTheory.Vassiliev TauCeti

namespace KnotTheory.Vassiliev

/-! ### 1. Bilinear Multiplication on `VassilievModule` -/

private noncomputable def leftMulChord {m : ℕ} (n : ℕ) (p : PerfectMatching (Fin (2 * m)))
    (R : Type*) [CommRing R] : ChordDiagram n → VassilievModule (m + n) R :=
  Quotient.lift (fun q ↦ VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)))
    (fun _ _ hq ↦ (of_connectedSum_cyclicEquiv_right p hq R).symm)

private theorem leftMulChord_fourTerm {m : ℕ} (n : ℕ) (p : PerfectMatching (Fin (2 * m)))
    (R : Type*) [CommRing R] : SatisfiesFourTerm (leftMulChord n p R) := by
  intro c₁ c₂ c₃ c₄ h4T
  obtain ⟨q₁, hq₁⟩ := ChordDiagram.mk_surjective n c₁
  obtain ⟨q₂, hq₂⟩ := ChordDiagram.mk_surjective n c₂
  obtain ⟨q₃, hq₃⟩ := ChordDiagram.mk_surjective n c₃
  obtain ⟨q₄, hq₄⟩ := ChordDiagram.mk_surjective n c₄
  subst hq₁ hq₂ hq₃ hq₄
  exact of_connectedSum_fourTerm_right p h4T q₁ q₂ q₃ q₄ rfl rfl rfl rfl R

private noncomputable def leftMulLinear {m : ℕ} (n : ℕ) (p : PerfectMatching (Fin (2 * m)))
    (R : Type*) [CommRing R] : VassilievModule n R →ₗ[R] VassilievModule (m + n) R :=
  vassilievLift (leftMulChord n p R) (leftMulChord_fourTerm n p R)

private theorem leftMulLinear_of {m n : ℕ} (p : PerfectMatching (Fin (2 * m)))
    (q : PerfectMatching (Fin (2 * n))) (R : Type*) [CommRing R] :
    leftMulLinear n p R (VassilievModule.of n R (ChordDiagram.mk q)) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) :=
  vassilievLift_of (leftMulChord n p R) (leftMulChord_fourTerm n p R) (ChordDiagram.mk q)

private noncomputable def mulLinearChord (m n : ℕ) (R : Type*) [CommRing R] :
    ChordDiagram m → (VassilievModule n R →ₗ[R] VassilievModule (m + n) R) :=
  Quotient.lift (fun p ↦ leftMulLinear n p R) fun p p' hp ↦
    vassilievLinearMap_ext fun c ↦ by
      obtain ⟨q, rfl⟩ := ChordDiagram.mk_surjective n c
      rw [leftMulLinear_of, leftMulLinear_of]
      exact (of_connectedSum_cyclicEquiv_left hp q R).symm

private theorem mulLinearChord_fourTerm (m n : ℕ) (R : Type*) [CommRing R] :
    SatisfiesFourTerm (mulLinearChord m n R) := by
  intro c₁ c₂ c₃ c₄ h4T
  obtain ⟨p₁, hp₁⟩ := ChordDiagram.mk_surjective m c₁
  obtain ⟨p₂, hp₂⟩ := ChordDiagram.mk_surjective m c₂
  obtain ⟨p₃, hp₃⟩ := ChordDiagram.mk_surjective m c₃
  obtain ⟨p₄, hp₄⟩ := ChordDiagram.mk_surjective m c₄
  subst hp₁ hp₂ hp₃ hp₄
  exact vassilievLinearMap_ext fun c ↦ by
    obtain ⟨q, rfl⟩ := ChordDiagram.mk_surjective n c
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    dsimp only [mulLinearChord]
    rw [ChordDiagram.mk_def p₁, ChordDiagram.mk_def p₂,
      ChordDiagram.mk_def p₃, ChordDiagram.mk_def p₄,
      Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk,
      leftMulLinear_of, leftMulLinear_of, leftMulLinear_of, leftMulLinear_of]
    exact of_connectedSum_fourTerm_left h4T p₁ p₂ p₃ p₄ rfl rfl rfl rfl q R

/-- Bilinear connected-sum multiplication on `VassilievModule`. -/
noncomputable def vassilievMul (m n : ℕ) (R : Type*) [CommRing R] :
    VassilievModule m R →ₗ[R] VassilievModule n R →ₗ[R] VassilievModule (m + n) R :=
  vassilievLift (mulLinearChord m n R) (mulLinearChord_fourTerm m n R)

/-- Evaluation of `vassilievMul` on chord diagram generators. -/
@[simp]
theorem vassilievMul_of {m n : ℕ} (R : Type*) [CommRing R]
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    vassilievMul m n R (VassilievModule.of m R (ChordDiagram.mk p))
      (VassilievModule.of n R (ChordDiagram.mk q)) =
      VassilievModule.of (m + n) R (ChordDiagram.mk (p.connectedSum q)) := by
  rw [vassilievMul, vassilievLift_of]
  exact leftMulLinear_of p q R

/-- Linear equivalence transporting `VassilievModule a R` along a degree equality `a = b`. -/
def castVassiliev {a b : ℕ} (h : a = b) (R : Type*) [CommRing R] :
    VassilievModule a R ≃ₗ[R] VassilievModule b R where
  toFun x := h ▸ x
  invFun y := h.symm ▸ y
  left_inv x := by subst h; rfl
  right_inv y := by subst h; rfl
  map_add' x y := by subst h; rfl
  map_smul' r x := by subst h; rfl

/-- Definitional expansion of `castVassiliev`. -/
theorem castVassiliev_def {a b : ℕ} (h : a = b) (R : Type*) [CommRing R] (x : VassilievModule a R) :
    castVassiliev h R x = h ▸ x :=
  (rfl)

/-- Action of `castVassiliev` on a chord diagram generator. -/
@[simp]
theorem castVassiliev_of {a b : ℕ} (h : a = b) (R : Type*) [CommRing R]
    (p : PerfectMatching (Fin (2 * a))) :
    castVassiliev h R (VassilievModule.of a R (ChordDiagram.mk p)) =
      VassilievModule.of b R (ChordDiagram.mk (castMatching h p)) := by
  subst h
  have hp : castMatching rfl p = p := by
    apply PerfectMatching.ext; intro i; apply Fin.ext; exact castMatching_val rfl p i
  rw [hp]
  rfl

private theorem castVassiliev_heq {a b : ℕ} (h : a = b) (R : Type*) [CommRing R]
    (x : VassilievModule a R) :
    HEq (castVassiliev h R x) x := by
  subst h; rfl

/-- Connected-sum multiplication on `VassilievModule` is graded-commutative. -/
theorem vassilievMul_comm {m n : ℕ} (R : Type*) [CommRing R]
    (x : VassilievModule m R) (y : VassilievModule n R) :
    castVassiliev (Nat.add_comm m n) R (vassilievMul m n R x y) = vassilievMul n m R y x := by
  have hx : ∀ p : PerfectMatching (Fin (2 * m)), ∀ y' : VassilievModule n R,
      castVassiliev (Nat.add_comm m n) R
        (vassilievMul m n R (VassilievModule.of m R (ChordDiagram.mk p)) y') =
      vassilievMul n m R y' (VassilievModule.of m R (ChordDiagram.mk p)) := by
    intro p y'
    have hy := vassilievLinearMap_ext (R := R) (k := n) (M := VassilievModule (n + m) R)
      (φ := (castVassiliev (Nat.add_comm m n) R).toLinearMap.comp
        (vassilievMul m n R (VassilievModule.of m R (ChordDiagram.mk p))))
      (ψ := (vassilievMul n m R).flip (VassilievModule.of m R (ChordDiagram.mk p))) fun d ↦ by
        obtain ⟨q, rfl⟩ := ChordDiagram.mk_surjective n d
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply,
          vassilievMul_of, castVassiliev_of]
        exact congrArg (VassilievModule.of (n + m) R) (connectedSum_cyclic_comm_matching p q)
    exact congrArg (fun f ↦ f y') hy
  have hL := vassilievLinearMap_ext (R := R) (k := m) (M := VassilievModule (n + m) R)
    (φ := (castVassiliev (Nat.add_comm m n) R).toLinearMap.comp
      ((vassilievMul m n R).flip y))
    (ψ := vassilievMul n m R y) fun c ↦ by
      obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective m c
      exact hx p y
  exact congrArg (fun f ↦ f x) hL

/-- Connected-sum multiplication on `VassilievModule` is graded-associative. -/
theorem vassilievMul_assoc {m n k : ℕ} (R : Type*) [CommRing R]
    (x : VassilievModule m R) (y : VassilievModule n R) (z : VassilievModule k R) :
    castVassiliev (Nat.add_assoc m n k) R (vassilievMul (m + n) k R (vassilievMul m n R x y) z) =
      vassilievMul m (n + k) R x (vassilievMul n k R y z) := by
  have h1 : ∀ (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n)))
      (z' : VassilievModule k R),
      castVassiliev (Nat.add_assoc m n k) R
        (vassilievMul (m + n) k R (vassilievMul m n R
          (VassilievModule.of m R (ChordDiagram.mk p))
          (VassilievModule.of n R (ChordDiagram.mk q))) z') =
      vassilievMul m (n + k) R (VassilievModule.of m R (ChordDiagram.mk p))
        (vassilievMul n k R (VassilievModule.of n R (ChordDiagram.mk q)) z') := by
    intro p q z'
    have hz := vassilievLinearMap_ext (R := R) (k := k) (M := VassilievModule (m + (n + k)) R)
      (φ := (castVassiliev (Nat.add_assoc m n k) R).toLinearMap.comp
        (vassilievMul (m + n) k R (vassilievMul m n R
          (VassilievModule.of m R (ChordDiagram.mk p))
          (VassilievModule.of n R (ChordDiagram.mk q)))))
      (ψ := (vassilievMul m (n + k) R (VassilievModule.of m R (ChordDiagram.mk p))).comp
        (vassilievMul n k R (VassilievModule.of n R (ChordDiagram.mk q)))) fun d ↦ by
        obtain ⟨r, rfl⟩ := ChordDiagram.mk_surjective k d
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, vassilievMul_of,
          castVassiliev_of]
        rw [connectedSum_assoc_matching p q r]
    exact congrArg (fun f ↦ f z') hz
  have h2 : ∀ (p : PerfectMatching (Fin (2 * m))) (y' : VassilievModule n R)
      (z' : VassilievModule k R),
      castVassiliev (Nat.add_assoc m n k) R
        (vassilievMul (m + n) k R (vassilievMul m n R
          (VassilievModule.of m R (ChordDiagram.mk p)) y') z') =
      vassilievMul m (n + k) R (VassilievModule.of m R (ChordDiagram.mk p))
        (vassilievMul n k R y' z') := by
    intro p y' z'
    have hy := vassilievLinearMap_ext (R := R) (k := n) (M := VassilievModule (m + (n + k)) R)
      (φ := ((castVassiliev (Nat.add_assoc m n k) R).toLinearMap.comp
        ((vassilievMul (m + n) k R).flip z')).comp
          (vassilievMul m n R (VassilievModule.of m R (ChordDiagram.mk p))))
      (ψ := ((vassilievMul m (n + k) R (VassilievModule.of m R (ChordDiagram.mk p))).comp
        ((vassilievMul n k R).flip z'))) fun d ↦ by
        obtain ⟨q, rfl⟩ := ChordDiagram.mk_surjective n d
        exact h1 p q z'
    exact congrArg (fun f ↦ f y') hy
  have h3 := vassilievLinearMap_ext (R := R) (k := m) (M := VassilievModule (m + (n + k)) R)
    (φ := ((castVassiliev (Nat.add_assoc m n k) R).toLinearMap.comp
      ((vassilievMul (m + n) k R).flip z)).comp ((vassilievMul m n R).flip y))
    (ψ := ((vassilievMul m (n + k) R).flip (vassilievMul n k R y z))) fun c ↦ by
      obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective m c
      exact h2 p y z
  exact congrArg (fun f ↦ f x) h3

/-- Multiplication by `emptyChord` on the left acts as the identity up to grade cast. -/
theorem vassilievMul_empty_left {n : ℕ} (R : Type*) [CommRing R] (y : VassilievModule n R) :
    castVassiliev (Nat.zero_add n) R (vassilievMul 0 n R (VassilievModule.of 0 R emptyChord) y) =
      y := by
  have h := vassilievLinearMap_ext (R := R) (k := n) (M := VassilievModule n R)
    (φ := (castVassiliev (Nat.zero_add n) R).toLinearMap.comp
      (vassilievMul 0 n R (VassilievModule.of 0 R emptyChord)))
    (ψ := LinearMap.id) fun c ↦ by
      obtain ⟨q, rfl⟩ := ChordDiagram.mk_surjective n c
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
        emptyChord_def, vassilievMul_of, castVassiliev_of, connectedSum_empty_left q]
  exact congrArg (fun f ↦ f y) h

/-- Multiplication by `emptyChord` on the right acts as the identity up to grade cast. -/
theorem vassilievMul_empty_right {m : ℕ} (R : Type*) [CommRing R] (x : VassilievModule m R) :
    castVassiliev (Nat.add_zero m) R (vassilievMul m 0 R x (VassilievModule.of 0 R emptyChord)) =
      x := by
  have h := vassilievLinearMap_ext (R := R) (k := m) (M := VassilievModule m R)
    (φ := (castVassiliev (Nat.add_zero m) R).toLinearMap.comp
      ((vassilievMul m 0 R).flip (VassilievModule.of 0 R emptyChord)))
    (ψ := LinearMap.id) fun c ↦ by
      obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective m c
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply,
        LinearMap.id_apply, emptyChord_def, vassilievMul_of, castVassiliev_of,
        connectedSum_empty_right p]
  exact congrArg (fun f ↦ f x) h

/-- Squaring `singleChord` yields `nonIntersectingTwo`. -/
@[simp]
theorem vassilievMul_singleChord_singleChord (R : Type*) [CommRing R] :
    vassilievMul 1 1 R (VassilievModule.of 1 R singleChord)
      (VassilievModule.of 1 R singleChord) =
      VassilievModule.of 2 R nonIntersectingTwo := by
  rw [singleChord_def, vassilievMul_of, nonIntersectingTwo_def]
  have hd := congrArg ChordDiagram.mk singleChord_connectedSum_singleChord
  rw [castMatching_chordDiagram (rfl : 1 + 1 = 2)] at hd
  exact congrArg (VassilievModule.of 2 R) (eq_of_heq
    ((eqRec_heq (rfl : 1 + 1 = 2)
      (ChordDiagram.mk (singleChordMatching.connectedSum singleChordMatching))).symm.trans
      (heq_of_eq hd)))

/-! ### 2. Graded Commutative Ring and Algebra `ChordDiagramAlgebra R` -/

/-- Graded unit `GradedMonoid.GOne` on `VassilievModule · R` via `[emptyChord]`. -/
noncomputable instance instGOneVassilievModule (R : Type*) [CommRing R] :
    GradedMonoid.GOne (fun k : ℕ ↦ VassilievModule k R) where
  one := VassilievModule.of 0 R emptyChord

/-- Graded multiplication `GradedMonoid.GMul` on `VassilievModule · R` via `vassilievMul`. -/
noncomputable instance instGMulVassilievModule (R : Type*) [CommRing R] :
    GradedMonoid.GMul (fun k : ℕ ↦ VassilievModule k R) where
  mul x y := vassilievMul _ _ R x y

/-- Graded commutative ring `DirectSum.GCommRing` on `VassilievModule · R`. -/
noncomputable instance instGCommRingVassilievModule (R : Type*) [CommRing R] :
    DirectSum.GCommRing (fun k : ℕ ↦ VassilievModule k R) where
  mul_zero _ := map_zero _
  zero_mul _ := by simp only [GradedMonoid.GMul.mul, LinearMap.zero_apply, map_zero]
  mul_add _ _ _ := map_add _ _ _
  add_mul _ _ _ := by simp only [GradedMonoid.GMul.mul, LinearMap.add_apply, map_add]
  one_mul a := by
    rcases a with ⟨n, x⟩
    refine Sigma.ext (Nat.zero_add n) ?_
    change HEq (vassilievMul 0 n R (VassilievModule.of 0 R emptyChord) x) x
    exact (castVassiliev_heq (Nat.zero_add n) R _).symm.trans
      (heq_of_eq (vassilievMul_empty_left R x))
  mul_one a := by
    rcases a with ⟨m, x⟩
    refine Sigma.ext (Nat.add_zero m) ?_
    change HEq (vassilievMul m 0 R x (VassilievModule.of 0 R emptyChord)) x
    exact (castVassiliev_heq (Nat.add_zero m) R _).symm.trans
      (heq_of_eq (vassilievMul_empty_right R x))
  mul_assoc a b c := by
    rcases a with ⟨m, x⟩; rcases b with ⟨n, y⟩; rcases c with ⟨k, z⟩
    refine Sigma.ext (Nat.add_assoc m n k) ?_
    change HEq (vassilievMul (m + n) k R (vassilievMul m n R x y) z)
      (vassilievMul m (n + k) R x (vassilievMul n k R y z))
    exact (castVassiliev_heq (Nat.add_assoc m n k) R _).symm.trans
      (heq_of_eq (vassilievMul_assoc R x y z))
  mul_comm a b := by
    rcases a with ⟨m, x⟩; rcases b with ⟨n, y⟩
    refine Sigma.ext (Nat.add_comm m n) ?_
    change HEq (vassilievMul m n R x y) (vassilievMul n m R y x)
    exact (castVassiliev_heq (Nat.add_comm m n) R _).symm.trans
      (heq_of_eq (vassilievMul_comm R x y))
  natCast n := (n : R) • VassilievModule.of 0 R emptyChord
  natCast_zero := by simp
  natCast_succ n := by simp [GradedMonoid.GOne.one, add_smul]
  intCast z := (z : R) • VassilievModule.of 0 R emptyChord
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by
    rw [← neg_smul]
    congr 1
    rw [Int.cast_negSucc]

/-- Graded `R`-algebra `DirectSum.GAlgebra` on `VassilievModule · R`. -/
noncomputable instance instGAlgebraVassilievModule (R : Type*) [CommRing R] :
    DirectSum.GAlgebra R (fun k : ℕ ↦ VassilievModule k R) where
  toFun :=
    { toFun := fun r ↦ r • VassilievModule.of 0 R emptyChord
      map_zero' := zero_smul R _
      map_add' := fun r s ↦ add_smul r s _ }
  map_one := one_smul R _
  map_mul r s := by
    refine Sigma.ext rfl ?_
    change HEq ((r * s) • VassilievModule.of 0 R emptyChord)
      (vassilievMul 0 0 R (r • VassilievModule.of 0 R emptyChord)
        (s • VassilievModule.of 0 R emptyChord))
    refine heq_of_eq ?_
    have h00 : vassilievMul 0 0 R (VassilievModule.of 0 R emptyChord)
        (VassilievModule.of 0 R emptyChord) = VassilievModule.of 0 R emptyChord :=
      (eq_of_heq (castVassiliev_heq (Nat.zero_add 0) R _)).symm.trans
        (vassilievMul_empty_left R (VassilievModule.of 0 R emptyChord))
    have hmul : vassilievMul 0 0 R (r • VassilievModule.of 0 R emptyChord)
        (s • VassilievModule.of 0 R emptyChord) =
        (r * s) • VassilievModule.of 0 R emptyChord := by
      rw [map_smul, LinearMap.map_smul (vassilievMul 0 0 R), LinearMap.smul_apply,
        h00, smul_smul, mul_comm s r]
    exact hmul.symm
  commutes r x := by
    rcases x with ⟨n, y⟩
    refine Sigma.ext (by change 0 + n = n + 0; omega) ?_
    have h1 : castVassiliev (Nat.zero_add n) R
        (vassilievMul 0 n R (r • VassilievModule.of 0 R emptyChord) y) = r • y := by
      rw [map_smul, LinearMap.smul_apply, map_smul, vassilievMul_empty_left]
    have h2 : castVassiliev (Nat.add_zero n) R
        (vassilievMul n 0 R y (r • VassilievModule.of 0 R emptyChord)) = r • y := by
      rw [map_smul, map_smul, vassilievMul_empty_right]
    have hheq1 : HEq (vassilievMul 0 n R (r • VassilievModule.of 0 R emptyChord) y) (r • y) :=
      (castVassiliev_heq _ R _).symm.trans (heq_of_eq h1)
    have hheq2 : HEq (vassilievMul n 0 R y (r • VassilievModule.of 0 R emptyChord)) (r • y) :=
      (castVassiliev_heq _ R _).symm.trans (heq_of_eq h2)
    exact hheq1.trans hheq2.symm
  smul_def r x := by
    rcases x with ⟨n, y⟩
    refine Sigma.ext (by change n = 0 + n; omega) ?_
    have h1 : castVassiliev (Nat.zero_add n) R
        (vassilievMul 0 n R (r • VassilievModule.of 0 R emptyChord) y) = r • y := by
      rw [map_smul, LinearMap.smul_apply, map_smul, vassilievMul_empty_left]
    exact ((castVassiliev_heq _ R _).symm.trans (heq_of_eq h1)).symm

/-- Bar-Natan's graded algebra of unoriented chord diagrams modulo `(4T)`. -/
abbrev ChordDiagramAlgebra (R : Type*) [CommRing R] : Type _ :=
  ⨁ k : ℕ, VassilievModule k R

/-- Right scalar tower instance for `ChordDiagramAlgebra R`. -/
noncomputable instance instIsScalarTowerChordDiagramAlgebra (R : Type*) [CommRing R] :
    IsScalarTower R (ChordDiagramAlgebra R) (ChordDiagramAlgebra R) :=
  @IsScalarTower.right R (ChordDiagramAlgebra R) _ _ _

/-- Commuting scalar multiplication instance for `ChordDiagramAlgebra R`. -/
noncomputable instance instSMulCommClassChordDiagramAlgebra (R : Type*) [CommRing R] :
    SMulCommClass R (ChordDiagramAlgebra R) (ChordDiagramAlgebra R) :=
  @Algebra.to_smulCommClass R (ChordDiagramAlgebra R) _ _ _

/-- Canonical image of a chord diagram of degree `k` in `ChordDiagramAlgebra R`. -/
noncomputable def chordDiagramOf (R : Type*) [CommRing R] {k : ℕ} (c : ChordDiagram k) :
    ChordDiagramAlgebra R :=
  DirectSum.of (fun m ↦ VassilievModule m R) k (VassilievModule.of k R c)

/-- Definitional expansion of `chordDiagramOf`. -/
theorem chordDiagramOf_def (R : Type*) [CommRing R] {k : ℕ} (c : ChordDiagram k) :
    chordDiagramOf R c = DirectSum.of (fun m ↦ VassilievModule m R) k (VassilievModule.of k R c) :=
  (rfl)

/-- Image of `emptyChord` in `ChordDiagramAlgebra R` is the unit `1`. -/
@[simp]
theorem chordDiagramOf_empty (R : Type*) [CommRing R] :
    chordDiagramOf R emptyChord = 1 :=
  (rfl)

/-- Product of two chord diagram classes in `ChordDiagramAlgebra R` equals their connected sum. -/
theorem chordDiagramOf_mul (R : Type*) [CommRing R] {m n : ℕ}
    (p : PerfectMatching (Fin (2 * m))) (q : PerfectMatching (Fin (2 * n))) :
    chordDiagramOf R (ChordDiagram.mk p) * chordDiagramOf R (ChordDiagram.mk q) =
      chordDiagramOf R (ChordDiagram.mk (p.connectedSum q)) := by
  rw [chordDiagramOf_def, chordDiagramOf_def,
    DirectSum.of_mul_of (A := fun k ↦ VassilievModule k R)]
  change DirectSum.of (fun k ↦ VassilievModule k R) (m + n) (vassilievMul m n R _ _) = _
  rw [vassilievMul_of, chordDiagramOf_def]

/-- Square of `chordDiagramOf R singleChord` equals `chordDiagramOf R nonIntersectingTwo`. -/
@[simp]
theorem chordDiagramOf_singleChord_sq (R : Type*) [CommRing R] :
    chordDiagramOf R singleChord * chordDiagramOf R singleChord =
      chordDiagramOf R nonIntersectingTwo := by
  rw [chordDiagramOf_def, chordDiagramOf_def,
    DirectSum.of_mul_of (A := fun k ↦ VassilievModule k R)]
  change DirectSum.of (fun k ↦ VassilievModule k R) (1 + 1) (vassilievMul 1 1 R _ _) = _
  rw [vassilievMul_singleChord_singleChord]

/-- Four-term `(4T)` relation holds for `chordDiagramOf R` in `ChordDiagramAlgebra R`. -/
theorem chordDiagramOf_fourTerm (R : Type*) [CommRing R] {k : ℕ}
    {c₁ c₂ c₃ c₄ : ChordDiagram k} (h : IsFourTermTuple c₁ c₂ c₃ c₄) :
    chordDiagramOf R c₁ - chordDiagramOf R c₂ +
      chordDiagramOf R c₃ - chordDiagramOf R c₄ = 0 := by
  simp only [chordDiagramOf_def, ← map_sub, ← map_add, VassilievModule.fourTerm h, map_zero]

/-- Degree-`k` homogeneous submodule of `ChordDiagramAlgebra R`. -/
noncomputable def chordGrade (R : Type*) [CommRing R] (k : ℕ) :
    Submodule R (ChordDiagramAlgebra R) :=
  LinearMap.range (DirectSum.lof R ℕ (fun m ↦ VassilievModule m R) k)

/-- Definitional expansion of `chordGrade`. -/
theorem chordGrade_def (R : Type*) [CommRing R] (k : ℕ) :
    chordGrade R k = LinearMap.range (DirectSum.lof R ℕ (fun m ↦ VassilievModule m R) k) :=
  (rfl)

/-- Membership characterization for `chordGrade R k`. -/
theorem mem_chordGrade_iff (R : Type*) [CommRing R] (k : ℕ) (x : ChordDiagramAlgebra R) :
    x ∈ chordGrade R k ↔ ∃ v : VassilievModule k R, DirectSum.of _ k v = x :=
  Iff.rfl

/-- Every degree-`k` chord diagram lies in `chordGrade R k`. -/
@[simp]
theorem chordDiagramOf_mem_chordGrade (R : Type*) [CommRing R] {k : ℕ} (c : ChordDiagram k) :
    chordDiagramOf R c ∈ chordGrade R k :=
  ⟨VassilievModule.of k R c, rfl⟩

/-- Graded monoid structure on `chordGrade R`. -/
noncomputable instance instGradedMonoidChordGrade (R : Type*) [CommRing R] :
    SetLike.GradedMonoid (chordGrade R) where
  one_mem := (mem_chordGrade_iff R 0 _).mpr ⟨VassilievModule.of 0 R emptyChord, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact (mem_chordGrade_iff R (i + j) _).mpr ⟨vassilievMul i j R x y,
      (DirectSum.of_mul_of (A := fun m ↦ VassilievModule m R) x y).symm⟩

/-- Graded algebra structure on `chordGrade R`. -/
noncomputable instance instGradedAlgebraChordGrade (R : Type*) [CommRing R] :
    GradedAlgebra (chordGrade R) :=
  let decMap : (k : ℕ) → VassilievModule k R →ₗ[R] ⨁ m : ℕ, ↥(chordGrade R m) :=
    fun k ↦ (DirectSum.lof R ℕ (fun m ↦ ↥(chordGrade R m)) k).comp
      ((DirectSum.lof R ℕ (fun m ↦ VassilievModule m R) k).codRestrict (chordGrade R k)
        fun v ↦ (mem_chordGrade_iff R k _).mpr ⟨v, rfl⟩)
  let hone : decMap 0 (GradedMonoid.GOne.one (A := fun m ↦ VassilievModule m R)) = 1 := rfl
  let hmul : ∀ {i j : ℕ} (ai : VassilievModule i R) (aj : VassilievModule j R),
      decMap (i + j) (GradedMonoid.GMul.mul (A := fun m ↦ VassilievModule m R) ai aj) =
        decMap i ai * decMap j aj := fun {i j} ai aj ↦ by
    simp only [decMap, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_mul_of]
    exact congrArg (DirectSum.of (fun m ↦ ↥(chordGrade R m)) (i + j))
      (Subtype.ext (DirectSum.of_mul_of (A := fun m ↦ VassilievModule m R) ai aj).symm)
  let dec : ChordDiagramAlgebra R →ₐ[R] ⨁ m : ℕ, ↥(chordGrade R m) :=
    DirectSum.toAlgebra R (fun m ↦ VassilievModule m R) decMap hone @hmul
  let hone' : (decMap 0).toAddMonoidHom
      (GradedMonoid.GOne.one (A := fun m ↦ VassilievModule m R)) = 1 :=
    hone
  let hmul' : ∀ {i j : ℕ} (ai : VassilievModule i R) (aj : VassilievModule j R),
      (decMap (i + j)).toAddMonoidHom
          (GradedMonoid.GMul.mul (A := fun m ↦ VassilievModule m R) ai aj) =
        (decMap i).toAddMonoidHom ai * (decMap j).toAddMonoidHom aj :=
    @hmul
  GradedAlgebra.ofAlgHom (chordGrade R) dec
    (by
      apply DirectSum.algHom_ext
      intro k x
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      change DirectSum.coeAlgHom (chordGrade R)
        (DirectSum.toSemiring (fun i ↦ (decMap i).toAddMonoidHom) hone' @hmul'
          (DirectSum.of (fun m ↦ VassilievModule m R) k x)) =
        DirectSum.of (fun m ↦ VassilievModule m R) k x
      rw [DirectSum.toSemiring_of]
      change DirectSum.coeAlgHom (chordGrade R) (decMap k x) =
        DirectSum.of (fun m ↦ VassilievModule m R) k x
      dsimp only [decMap]
      rw [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeAlgHom_of,
        LinearMap.codRestrict_apply, DirectSum.lof_eq_of])
    (fun i y ↦ by
      rcases y with ⟨_, ⟨x, rfl⟩⟩
      change DirectSum.toSemiring (fun i ↦ (decMap i).toAddMonoidHom) hone' @hmul'
          (DirectSum.of (fun m ↦ VassilievModule m R) i x) =
        DirectSum.of (fun m ↦ ↥(chordGrade R m)) i
          ⟨DirectSum.of (fun m ↦ VassilievModule m R) i x, ⟨x, rfl⟩⟩
      rw [DirectSum.toSemiring_of]
      change decMap i x = DirectSum.of (fun m ↦ ↥(chordGrade R m)) i
        ⟨DirectSum.of (fun m ↦ VassilievModule m R) i x, ⟨x, rfl⟩⟩
      dsimp only [decMap]
      rw [LinearMap.comp_apply, DirectSum.lof_eq_of]
      exact congrArg (DirectSum.of (fun m ↦ ↥(chordGrade R m)) i) (Subtype.ext rfl))

/-! ### 3. Cocommutative Bialgebra and Connected Graded Hopf Algebra -/

private noncomputable def chordSplitMap (R : Type*) [CommRing R] {m n : ℕ}
    (c₁ : ChordDiagram m) (c₂ : ChordDiagram n) :
    ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
  chordDiagramOf R c₁ ⊗ₜ[R] chordDiagramOf R c₂

private theorem chordSplitMap_fourTerm_left (R : Type*) [CommRing R] {m n : ℕ}
    (c : ChordDiagram n) :
    SatisfiesFourTerm (fun x : ChordDiagram m ↦ chordSplitMap R x c) := by
  intro c₁ c₂ c₃ c₄ h4T
  dsimp only [chordSplitMap]
  rw [← TensorProduct.sub_tmul, ← TensorProduct.add_tmul, ← TensorProduct.sub_tmul]
  rw [chordDiagramOf_fourTerm R h4T, TensorProduct.zero_tmul]

private theorem chordSplitMap_fourTerm_right (R : Type*) [CommRing R] {m n : ℕ}
    (c : ChordDiagram m) :
    SatisfiesFourTerm (fun y : ChordDiagram n ↦ chordSplitMap R c y) := by
  intro c₁ c₂ c₃ c₄ h4T
  dsimp only [chordSplitMap]
  rw [← TensorProduct.tmul_sub, ← TensorProduct.tmul_add, ← TensorProduct.tmul_sub]
  rw [chordDiagramOf_fourTerm R h4T, TensorProduct.tmul_zero]

private noncomputable def chordComulChord (k : ℕ) (R : Type*) [CommRing R] :
    ChordDiagram k → ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
  Quotient.lift (fun p ↦ splitEval (fun {m n} ↦ chordSplitMap (m := m) (n := n) R) p)
    fun _ _ hp ↦ splitEval_cyclicEquiv _ hp

private theorem chordComulChord_mk (k : ℕ) (R : Type*) [CommRing R]
    (p : PerfectMatching (Fin (2 * k))) :
    chordComulChord k R (ChordDiagram.mk p) =
      splitEval (fun {m n} ↦ chordSplitMap (m := m) (n := n) R) p := by
  rw [chordComulChord, ChordDiagram.mk_def, Quotient.lift_mk]

private theorem chordComulChord_fourTerm (k : ℕ) (R : Type*) [CommRing R] :
    SatisfiesFourTerm (chordComulChord k R) := by
  rw [satisfiesFourTerm_iff]
  intro c₁ c₂ c₃ c₄ h
  rcases (isFourTermTuple_def c₁ c₂ c₃ c₄).mp h with ⟨n, hk, cfg, h1, h2, h3, h4⟩
  subst hk h1 h2 h3 h4
  simp only [FourTermConfig.chordDiagram_def, chordComulChord_mk]
  exact splitEval_fourTerm (fun {m n} ↦ chordSplitMap (m := m) (n := n) R)
    (fun c ↦ chordSplitMap_fourTerm_left R c) (fun c ↦ chordSplitMap_fourTerm_right R c) cfg

private noncomputable def chordComulDeg (k : ℕ) (R : Type*) [CommRing R] :
    VassilievModule k R →ₗ[R] ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
  vassilievLift (chordComulChord k R) (chordComulChord_fourTerm k R)

/-- Chord-subset splitting comultiplication on `ChordDiagramAlgebra R`. -/
noncomputable def chordComul (R : Type*) [CommRing R] :
    ChordDiagramAlgebra R →ₗ[R] ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
  DirectSum.toModule R ℕ _ fun k ↦ chordComulDeg k R

private theorem chordComul_def (R : Type*) [CommRing R] :
    chordComul R = DirectSum.toModule R ℕ _ fun k ↦ chordComulDeg k R :=
  (rfl)

/-- Evaluation of `chordComul` on a chord diagram generator. -/
@[simp]
theorem chordComul_of (R : Type*) [CommRing R] {k : ℕ} (p : PerfectMatching (Fin (2 * k))) :
    chordComul R (chordDiagramOf R (ChordDiagram.mk p)) =
      splitEval (fun {_ _} c₁ c₂ ↦ chordDiagramOf R c₁ ⊗ₜ[R] chordDiagramOf R c₂) p := by
  rw [chordComul_def, chordDiagramOf_def, ← DirectSum.lof_eq_of R ℕ (fun m ↦ VassilievModule m R),
    DirectSum.toModule_lof, chordComulDeg, vassilievLift_of, chordComulChord_mk]
  rfl

/-- Comultiplication of the unit `1` in `ChordDiagramAlgebra R`. -/
@[simp]
theorem chordComul_empty (R : Type*) [CommRing R] :
    chordComul R (1 : ChordDiagramAlgebra R) = 1 ⊗ₜ[R] 1 := by
  rw [← chordDiagramOf_empty R, emptyChord_def, chordComul_of, splitEval_empty,
    ← emptyChord_def, chordDiagramOf_empty]

/-- The single-chord diagram `singleChord` is primitive under `chordComul`. -/
@[simp]
theorem chordComul_singleChord (R : Type*) [CommRing R] :
    chordComul R (chordDiagramOf R singleChord) =
      1 ⊗ₜ[R] chordDiagramOf R singleChord + chordDiagramOf R singleChord ⊗ₜ[R] 1 := by
  conv_lhs => rw [singleChord_def, chordComul_of, splitEval_singleChord, chordDiagramOf_empty]

private theorem chordComul_of_mul_of (R : Type*) [CommRing R] {m n : ℕ}
    (v : VassilievModule m R) (w : VassilievModule n R) :
    chordComul R (DirectSum.of (fun k ↦ VassilievModule k R) m v *
        DirectSum.of (fun k ↦ VassilievModule k R) n w) =
      chordComul R (DirectSum.of _ m v) * chordComul R (DirectSum.of _ n w) := by
  have h1 : ∀ (c₁ : ChordDiagram m) (w' : VassilievModule n R),
      chordComul R (DirectSum.of (fun k ↦ VassilievModule k R) m (VassilievModule.of m R c₁) *
          DirectSum.of (fun k ↦ VassilievModule k R) n w') =
        chordComul R (DirectSum.of _ m (VassilievModule.of m R c₁)) *
          chordComul R (DirectSum.of _ n w') := fun c₁ w' ↦ by
    let φ₁ : VassilievModule n R →ₗ[R] ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
      ((chordComul R).comp (Algebra.lmul R (ChordDiagramAlgebra R)
        (DirectSum.of _ m (VassilievModule.of m R c₁)))).comp
        (DirectSum.lof R ℕ (fun k ↦ VassilievModule k R) n)
    let ψ₁ : VassilievModule n R →ₗ[R] ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
      (Algebra.lmul R (ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R)
        (chordComul R (DirectSum.of _ m (VassilievModule.of m R c₁)))).comp
        ((chordComul R).comp (DirectSum.lof R ℕ (fun k ↦ VassilievModule k R) n))
    have heq : φ₁ = ψ₁ := vassilievLinearMap_ext
      (M := ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R) (φ := φ₁) (ψ := ψ₁) fun c₂ ↦ by
      obtain ⟨p, hp⟩ := ChordDiagram.mk_surjective m c₁
      obtain ⟨q, hq⟩ := ChordDiagram.mk_surjective n c₂
      change chordComul R (chordDiagramOf R c₁ * chordDiagramOf R c₂) =
        chordComul R (chordDiagramOf R c₁) * chordComul R (chordDiagramOf R c₂)
      rw [← hp, ← hq, chordDiagramOf_mul, chordComul_of, chordComul_of, chordComul_of]
      let m₁ := Algebra.lmul R (ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R)
      let g : (ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R) →+
          (ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R) →+
          (ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R) :=
        { toFun := fun a ↦ (m₁ a).toAddMonoidHom
          map_zero' := by ext b; change (m₁ 0) b = 0; rw [map_zero]; rfl
          map_add' := fun a₁ a₂ ↦ by
            ext b; change (m₁ (a₁ + a₂)) b = (m₁ a₁) b + (m₁ a₂) b; rw [map_add]; rfl }
      exact splitEval_connectedSum (fun {a b} c₁ c₂ ↦ chordDiagramOf R c₁ ⊗ₜ[R] chordDiagramOf R c₂)
        g (fun p₁ q₁ p₂ q₂ ↦ by
          change chordDiagramOf R (ChordDiagram.mk (p₁.connectedSum q₁)) ⊗ₜ[R]
              chordDiagramOf R (ChordDiagram.mk (p₂.connectedSum q₂)) =
            (chordDiagramOf R (ChordDiagram.mk p₁) ⊗ₜ[R] chordDiagramOf R (ChordDiagram.mk p₂)) *
              (chordDiagramOf R (ChordDiagram.mk q₁) ⊗ₜ[R] chordDiagramOf R (ChordDiagram.mk q₂))
          rw [Algebra.TensorProduct.tmul_mul_tmul, chordDiagramOf_mul, chordDiagramOf_mul]) p q
    exact congrArg (fun f ↦ f w') heq
  let φ₂ : VassilievModule m R →ₗ[R] ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
    ((chordComul R).comp ((Algebra.lmul R (ChordDiagramAlgebra R)).toLinearMap.flip
      (DirectSum.of _ n w))).comp (DirectSum.lof R ℕ (fun k ↦ VassilievModule k R) m)
  let ψ₂ : VassilievModule m R →ₗ[R] ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R :=
    ((Algebra.lmul R (ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R)).toLinearMap.flip
      (chordComul R (DirectSum.of _ n w))).comp
      ((chordComul R).comp (DirectSum.lof R ℕ (fun k ↦ VassilievModule k R) m))
  have heq2 : φ₂ = ψ₂ := vassilievLinearMap_ext
    (M := ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R) (φ := φ₂) (ψ := ψ₂) fun c₁ ↦ by
    change chordComul R (DirectSum.of (fun k ↦ VassilievModule k R) m (VassilievModule.of m R c₁) *
        DirectSum.of (fun k ↦ VassilievModule k R) n w) =
      chordComul R (DirectSum.of _ m (VassilievModule.of m R c₁)) *
        chordComul R (DirectSum.of _ n w)
    exact h1 c₁ w
  exact congrArg (fun f ↦ f v) heq2

/-- `chordComul` is multiplicative on `ChordDiagramAlgebra R`. -/
theorem chordComul_mul (R : Type*) [CommRing R] (x y : ChordDiagramAlgebra R) :
    chordComul R (x * y) = chordComul R x * chordComul R y := by
  induction x using DirectSum.induction_on with
  | zero => rw [zero_mul, map_zero]; ring
  | of m v =>
    induction y using DirectSum.induction_on with
    | zero => rw [mul_zero, map_zero]; ring
    | of n w => exact chordComul_of_mul_of R v w
    | add y₁ y₂ hy₁ hy₂ => rw [mul_add, map_add, hy₁, hy₂, map_add]; ring
  | add x₁ x₂ hx₁ hx₂ => rw [add_mul, map_add, hx₁, hx₂, map_add]; ring

private theorem chordCounitDeg_fourTerm {k : ℕ} (hk : k = 0) (R : Type*) [CommRing R] :
    SatisfiesFourTerm (fun _ : ChordDiagram k ↦ (1 : R)) := by
  intro c₁ c₂ c₃ c₄ h
  exfalso
  rcases (isFourTermTuple_def c₁ c₂ c₃ c₄).mp h with ⟨n, hn, _⟩
  omega

private noncomputable def chordCounitDeg (k : ℕ) (R : Type*) [CommRing R] :
    VassilievModule k R →ₗ[R] R :=
  if hk : k = 0 then
    vassilievLift (fun _ : ChordDiagram k ↦ (1 : R)) (chordCounitDeg_fourTerm hk R)
  else 0

/-- Degree-`0` projection counit on `ChordDiagramAlgebra R`. -/
noncomputable def chordCounit (R : Type*) [CommRing R] :
    ChordDiagramAlgebra R →ₗ[R] R :=
  DirectSum.toModule R ℕ R fun k ↦ chordCounitDeg k R

private theorem chordCounit_def (R : Type*) [CommRing R] :
    chordCounit R = DirectSum.toModule R ℕ R fun k ↦ chordCounitDeg k R :=
  (rfl)

/-- Evaluation of `chordCounit` on a chord diagram generator. -/
@[simp]
theorem chordCounit_of (R : Type*) [CommRing R] {k : ℕ} (c : ChordDiagram k) :
    chordCounit R (chordDiagramOf R c) = if k = 0 then 1 else 0 := by
  rw [chordCounit_def, chordDiagramOf_def, ← DirectSum.lof_eq_of R ℕ (fun m ↦ VassilievModule m R),
    DirectSum.toModule_lof, chordCounitDeg]
  split_ifs with hk
  · exact vassilievLift_of (fun _ : ChordDiagram k ↦ (1 : R)) (chordCounitDeg_fourTerm hk R) c
  · rfl

/-- Counit of the unit `1` in `ChordDiagramAlgebra R` is `1`. -/
@[simp]
theorem chordCounit_one (R : Type*) [CommRing R] :
    chordCounit R (1 : ChordDiagramAlgebra R) = 1 := by
  rw [← chordDiagramOf_empty R, chordCounit_of]
  simp

private theorem chordCounit_of_mul_of (R : Type*) [CommRing R] {m n : ℕ}
    (v : VassilievModule m R) (w : VassilievModule n R) :
    chordCounit R (DirectSum.of (fun k ↦ VassilievModule k R) m v *
        DirectSum.of (fun k ↦ VassilievModule k R) n w) =
      chordCounit R (DirectSum.of _ m v) * chordCounit R (DirectSum.of _ n w) := by
  have h1 : ∀ (c₁ : ChordDiagram m) (w' : VassilievModule n R),
      chordCounit R (DirectSum.of (fun k ↦ VassilievModule k R) m (VassilievModule.of m R c₁) *
          DirectSum.of (fun k ↦ VassilievModule k R) n w') =
        chordCounit R (DirectSum.of _ m (VassilievModule.of m R c₁)) *
          chordCounit R (DirectSum.of _ n w') := fun c₁ w' ↦ by
    let φ₁ : VassilievModule n R →ₗ[R] R :=
      ((chordCounit R).comp (Algebra.lmul R (ChordDiagramAlgebra R)
        (DirectSum.of _ m (VassilievModule.of m R c₁)))).comp
        (DirectSum.lof R ℕ (fun k ↦ VassilievModule k R) n)
    let ψ₁ : VassilievModule n R →ₗ[R] R :=
      (Algebra.lmul R R (chordCounit R (DirectSum.of _ m (VassilievModule.of m R c₁)))).comp
        ((chordCounit R).comp (DirectSum.lof R ℕ (fun k ↦ VassilievModule k R) n))
    have heq := vassilievLinearMap_ext (φ := φ₁) (ψ := ψ₁) fun c₂ ↦ by
      obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective m c₁
      obtain ⟨q, rfl⟩ := ChordDiagram.mk_surjective n c₂
      change chordCounit R (chordDiagramOf R (ChordDiagram.mk p) *
          chordDiagramOf R (ChordDiagram.mk q)) =
        chordCounit R (chordDiagramOf R (ChordDiagram.mk p)) *
          chordCounit R (chordDiagramOf R (ChordDiagram.mk q))
      rw [chordDiagramOf_mul, chordCounit_of, chordCounit_of, chordCounit_of]
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
    exact congrArg (fun f ↦ f w') heq
  let φ₂ : VassilievModule m R →ₗ[R] R :=
    ((chordCounit R).comp ((Algebra.lmul R (ChordDiagramAlgebra R)).toLinearMap.flip
      (DirectSum.of _ n w))).comp (DirectSum.lof R ℕ (fun k ↦ VassilievModule k R) m)
  let ψ₂ : VassilievModule m R →ₗ[R] R :=
    ((Algebra.lmul R R).toLinearMap.flip (chordCounit R (DirectSum.of _ n w))).comp
      ((chordCounit R).comp (DirectSum.lof R ℕ (fun k ↦ VassilievModule k R) m))
  have heq2 := vassilievLinearMap_ext (φ := φ₂) (ψ := ψ₂) fun c₁ ↦ by
    change chordCounit R (DirectSum.of (fun k ↦ VassilievModule k R) m (VassilievModule.of m R c₁) *
        DirectSum.of (fun k ↦ VassilievModule k R) n w) =
      chordCounit R (DirectSum.of _ m (VassilievModule.of m R c₁)) *
        chordCounit R (DirectSum.of _ n w)
    exact h1 c₁ w
  exact congrArg (fun f ↦ f v) heq2

/-- `chordCounit` is multiplicative on `ChordDiagramAlgebra R`. -/
theorem chordCounit_mul (R : Type*) [CommRing R] (x y : ChordDiagramAlgebra R) :
    chordCounit R (x * y) = chordCounit R x * chordCounit R y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m v =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | of n w => exact chordCounit_of_mul_of R v w
    | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]

/-- Coalgebra structure `CoalgebraStruct` on `ChordDiagramAlgebra R`. -/
noncomputable instance instCoalgebraStructChordDiagramAlgebra (R : Type*) [CommRing R] :
    CoalgebraStruct R (ChordDiagramAlgebra R) where
  comul := chordComul R
  counit := chordCounit R

private theorem vassilievMap_ext {k : ℕ} {R M : Type*} [CommRing R]
    [AddCommMonoid M] [Module R M] {φ ψ : VassilievModule k R →ₗ[R] M}
    (h : ∀ c : ChordDiagram k, φ (VassilievModule.of k R c) = ψ (VassilievModule.of k R c)) :
    φ = ψ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with | _ f =>
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [Submodule.Quotient.mk_add, map_add, hf, hg]
  | single c r =>
    have hmk : (Submodule.Quotient.mk (Finsupp.single c r) :
        (ChordDiagram k →₀ R) ⧸ fourTermSubmodule k R) = r • VassilievModule.of k R c := by
      change Submodule.Quotient.mk (Finsupp.single c r) =
        r • Submodule.Quotient.mk (Finsupp.single c (1 : R))
      rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hmk, map_smul, map_smul, h c]

private theorem chordComul_coassoc (R : Type*) [CommRing R] :
    TensorProduct.assoc R (ChordDiagramAlgebra R) (ChordDiagramAlgebra R) (ChordDiagramAlgebra R) ∘ₗ
      (chordComul R).rTensor (ChordDiagramAlgebra R) ∘ₗ chordComul R =
      (chordComul R).lTensor (ChordDiagramAlgebra R) ∘ₗ chordComul R := by
  apply DirectSum.linearMap_ext
  intro k
  apply vassilievMap_ext
  intro c
  obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective k c
  change (TensorProduct.assoc R _ _ _)
      ((chordComul R).rTensor _ (chordComul R (chordDiagramOf R (ChordDiagram.mk p)))) =
    (chordComul R).lTensor _ (chordComul R (chordDiagramOf R (ChordDiagram.mk p)))
  rw [chordComul_of, splitEval_def]
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  have hL : ∀ S : SplitSet p,
      TensorProduct.assoc R (ChordDiagramAlgebra R) (ChordDiagramAlgebra R) (ChordDiagramAlgebra R)
          (chordComul R (chordDiagramOf R (ChordDiagram.mk (restrictMatching p S.1 S.2))) ⊗ₜ[R]
            chordDiagramOf R (ChordDiagram.mk (restrictMatching p S.1ᶜ (splitCompl_inv S.2)))) =
        splitEval (fun {_ _} c₁ c₂ ↦ chordDiagramOf R c₁ ⊗ₜ[R]
          (chordDiagramOf R c₂ ⊗ₜ[R]
            chordDiagramOf R (ChordDiagram.mk (restrictMatching p S.1ᶜ (splitCompl_inv S.2)))))
          (restrictMatching p S.1 S.2) := fun S ↦ by
    rw [chordComul_of, splitEval_def, splitEval_def, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [TensorProduct.assoc_tmul]
  have hR : ∀ S : SplitSet p,
      chordDiagramOf R (ChordDiagram.mk (restrictMatching p S.1 S.2)) ⊗ₜ[R]
          chordComul R (chordDiagramOf R
            (ChordDiagram.mk (restrictMatching p S.1ᶜ (splitCompl_inv S.2)))) =
        splitEval (fun {_ _} c₂ c₃ ↦
          chordDiagramOf R (ChordDiagram.mk (restrictMatching p S.1 S.2)) ⊗ₜ[R]
            (chordDiagramOf R c₂ ⊗ₜ[R] chordDiagramOf R c₃))
          (restrictMatching p S.1ᶜ (splitCompl_inv S.2)) := fun S ↦ by
    rw [chordComul_of, splitEval_def, splitEval_def, TensorProduct.tmul_sum]
  rw [Finset.sum_congr rfl fun S _ ↦ hL S, Finset.sum_congr rfl fun S _ ↦ hR S]
  exact splitEval_coassoc
    (fun {a b c} c₁ c₂ c₃ ↦ chordDiagramOf R c₁ ⊗ₜ[R]
      (chordDiagramOf R c₂ ⊗ₜ[R] chordDiagramOf R c₃))
    p

private theorem heq_of_eq_rec {F : ℕ → Type*} {a b : ℕ} (h : a = b) {x : F a} {y : F b}
    (hxy : h ▸ x = y) : HEq x y := by
  subst h
  exact heq_of_eq hxy

private theorem chordDiagramOf_eq_of_heq (R : Type*) [CommRing R] {a b : ℕ} (h : a = b)
    {c₁ : ChordDiagram a} {c₂ : ChordDiagram b} (hc : HEq c₁ c₂) :
    chordDiagramOf R c₁ = chordDiagramOf R c₂ := by
  subst h
  cases eq_of_heq hc
  rfl

private theorem chordCounit_rTensor_comul (R : Type*) [CommRing R] :
    (chordCounit R).rTensor (ChordDiagramAlgebra R) ∘ₗ chordComul R =
      TensorProduct.mk R R (ChordDiagramAlgebra R) 1 := by
  apply DirectSum.linearMap_ext
  intro k
  apply vassilievMap_ext
  intro c
  obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective k c
  change ((chordCounit R).rTensor _ (chordComul R (chordDiagramOf R (ChordDiagram.mk p)))) =
    (1 : R) ⊗ₜ[R] chordDiagramOf R (ChordDiagram.mk p)
  rw [chordComul_of, splitEval_def]
  simp only [map_sum, LinearMap.rTensor_tmul, chordCounit_of]
  let S₀ : SplitSet p := ⟨∅, fun _ ↦ by simp⟩
  have huniq : ∀ S : SplitSet p, S ≠ S₀ → S.1.card / 2 ≠ 0 := fun S hne ↦ by
    have hne' : S.1 ≠ ∅ := fun h ↦ hne (Subtype.ext h)
    have hpos : 0 < S.1.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne')
    have h2 := two_mul_half_card S.2
    omega
  rw [Fintype.sum_eq_single S₀ (fun S hS ↦ by simp [huniq S hS])]
  have h0 : S₀.1.card / 2 = 0 := by simp [S₀]
  simp only [h0, ↓reduceIte]
  have hcompl : (S₀.1ᶜ : Finset (Fin (2 * k))) = Finset.univ := Finset.compl_empty
  have hcard : S₀.1ᶜ.card / 2 = k := by
    rw [hcompl, Finset.card_univ, Fintype.card_fin]
    omega
  have hheq1 := restrictChord_set_heq p (splitCompl_inv S₀.2) (fun _ ↦ by simp) hcompl
  have hu := congrArg ChordDiagram.mk (restrictMatching_univ p)
  rw [castMatching_chordDiagram] at hu
  have hheq2 := heq_of_eq_rec (F := ChordDiagram) _ hu
  rw [chordDiagramOf_eq_of_heq R hcard (hheq1.trans hheq2)]

private theorem chordCounit_lTensor_comul (R : Type*) [CommRing R] :
    (chordCounit R).lTensor (ChordDiagramAlgebra R) ∘ₗ chordComul R =
      (TensorProduct.mk R (ChordDiagramAlgebra R) R).flip 1 := by
  apply DirectSum.linearMap_ext
  intro k
  apply vassilievMap_ext
  intro c
  obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective k c
  change ((chordCounit R).lTensor _ (chordComul R (chordDiagramOf R (ChordDiagram.mk p)))) =
    chordDiagramOf R (ChordDiagram.mk p) ⊗ₜ[R] (1 : R)
  rw [chordComul_of, splitEval_def]
  simp only [map_sum, LinearMap.lTensor_tmul, chordCounit_of]
  let S₁ : SplitSet p := ⟨Finset.univ, fun _ ↦ by simp⟩
  have huniq : ∀ S : SplitSet p, S ≠ S₁ → S.1ᶜ.card / 2 ≠ 0 := fun S hne ↦ by
    have hne' : S.1ᶜ ≠ ∅ := fun h ↦ hne (Subtype.ext (Finset.eq_univ_iff_forall.mpr fun x ↦ by
      have hm := Finset.notMem_empty x
      rw [← h, Finset.mem_compl] at hm
      exact not_not.mp hm))
    have hpos : 0 < S.1ᶜ.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne')
    have h2 := two_mul_half_card (splitCompl_inv S.2)
    omega
  rw [Fintype.sum_eq_single S₁ (fun S hS ↦ by simp [huniq S hS])]
  have h0 : S₁.1ᶜ.card / 2 = 0 := by simp [S₁]
  simp only [h0, ↓reduceIte]
  have hcard : S₁.1.card / 2 = k := by
    have hS1 : (S₁.1 : Finset (Fin (2 * k))) = Finset.univ := rfl
    rw [hS1, Finset.card_univ, Fintype.card_fin]
    omega
  have hu := congrArg ChordDiagram.mk (restrictMatching_univ p)
  rw [castMatching_chordDiagram] at hu
  have hheq := heq_of_eq_rec (F := ChordDiagram) _ hu
  rw [chordDiagramOf_eq_of_heq R hcard hheq]

/-- Coalgebra instance on `ChordDiagramAlgebra R`. -/
noncomputable instance instCoalgebraChordDiagramAlgebra (R : Type*) [CommRing R] :
    Coalgebra R (ChordDiagramAlgebra R) where
  coassoc := by exact chordComul_coassoc R
  rTensor_counit_comp_comul := by exact chordCounit_rTensor_comul R
  lTensor_counit_comp_comul := by exact chordCounit_lTensor_comul R

/-- Bialgebra instance on `ChordDiagramAlgebra R`. -/
noncomputable instance instBialgebraChordDiagramAlgebra (R : Type*) [CommRing R] :
    Bialgebra R (ChordDiagramAlgebra R) :=
  Bialgebra.mk' R (ChordDiagramAlgebra R) (chordCounit_one R)
    (fun {a b} ↦ chordCounit_mul R a b) (chordComul_empty R) (fun {a b} ↦ chordComul_mul R a b)

/-- `ChordDiagramAlgebra R` is cocommutative. -/
noncomputable instance instIsCocommChordDiagramAlgebra (R : Type*) [CommRing R] :
    Coalgebra.IsCocomm R (ChordDiagramAlgebra R) where
  comm_comp_comul := by
    apply DirectSum.linearMap_ext
    intro k
    apply vassilievMap_ext
    intro c
    obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective k c
    change TensorProduct.comm R (ChordDiagramAlgebra R) (ChordDiagramAlgebra R)
        (chordComul R (chordDiagramOf R (ChordDiagram.mk p))) =
      chordComul R (chordDiagramOf R (ChordDiagram.mk p))
    have hsymm : splitEval
        (fun {_ _} c₁ c₂ ↦ chordDiagramOf R c₂ ⊗ₜ[R] chordDiagramOf R c₁) p =
      splitEval (fun {_ _} c₁ c₂ ↦ chordDiagramOf R c₁ ⊗ₜ[R] chordDiagramOf R c₂) p :=
      splitEval_cocomm (fun {_ _} c₁ c₂ ↦ chordDiagramOf R c₁ ⊗ₜ[R] chordDiagramOf R c₂) p
    conv_lhs => rw [chordComul_of, splitEval_def]
    conv_rhs => rw [chordComul_of, ← hsymm, splitEval_def]
    rw [map_sum]
    simp only [TensorProduct.comm_tmul]

private theorem submodule_le_sum {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (s : Finset ι) (F : ι → Submodule R M) {i : ι} (hi : i ∈ s) :
    F i ≤ ∑ j ∈ s, F j := by
  classical
  induction s using Finset.induction with
  | empty => simp at hi
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact le_sup_left
    · exact (ih hi').trans le_sup_right

private theorem vassilievZero_eq_smul_empty (R : Type*) [CommRing R] (v : VassilievModule 0 R) :
    v = chordCounitDeg 0 R v • VassilievModule.of 0 R emptyChord := by
  have h : (LinearMap.id : VassilievModule 0 R →ₗ[R] VassilievModule 0 R) =
      (LinearMap.toSpanSingleton R (VassilievModule 0 R)
        (VassilievModule.of 0 R emptyChord)).comp (chordCounitDeg 0 R) := by
    apply vassilievLinearMap_ext
    intro c
    rw [chordDiagram_zero_unique c, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply]
    have hc : chordCounitDeg 0 R (VassilievModule.of 0 R emptyChord) = 1 := by
      dsimp only [chordCounitDeg]
      split_ifs with h
      · exact vassilievLift_of _ _ _
      · exact absurd rfl h
    rw [hc, one_smul]
  exact congrArg (fun f ↦ f v) h

/-- Connected-graded bialgebra instance on `chordGrade R`. -/
noncomputable instance instIsConnectedGradedChordGrade (R : Type*) [CommRing R] :
    Bialgebra.IsConnectedGraded R (chordGrade R) where
  grade_zero_le_range := by
    intro x hx
    obtain ⟨v, rfl⟩ := (mem_chordGrade_iff R 0 x).mp hx
    refine ⟨chordCounitDeg 0 R v, ?_⟩
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, ← chordDiagramOf_empty R,
      chordDiagramOf_def, ← DirectSum.of_smul, ← vassilievZero_eq_smul_empty R v]
  counit_eq_zero_of_mem_pos := by
    intro n hn x hx
    obtain ⟨v, rfl⟩ := (mem_chordGrade_iff R n x).mp hx
    let P : Submodule R (VassilievModule n R) :=
      LinearMap.ker ((Coalgebra.counit (R := R) (A := ChordDiagramAlgebra R)).comp
        (DirectSum.lof R ℕ (fun m ↦ VassilievModule m R) n))
    have htop : P.mkQ = 0 := vassilievLinearMap_ext fun c ↦ by
      rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change Coalgebra.counit (R := R) (chordDiagramOf R c) = 0
      change chordCounit R (chordDiagramOf R c) = 0
      rw [chordCounit_of]
      simp [show n ≠ 0 by omega]
    have hv : P.mkQ v = 0 := by rw [htop, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero P).mp hv
  comul_mem_antidiagonal := by
    intro n x hx
    obtain ⟨v, rfl⟩ := (mem_chordGrade_iff R n x).mp hx
    let T : Submodule R (ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R) :=
      ∑ ij ∈ Finset.antidiagonal n,
        LinearMap.range (_root_.TensorProduct.map (chordGrade R ij.1).subtype
          (chordGrade R ij.2).subtype)
    let P : Submodule R (VassilievModule n R) :=
      T.comap ((Coalgebra.comul (R := R) (A := ChordDiagramAlgebra R)).comp
        (DirectSum.lof R ℕ (fun m ↦ VassilievModule m R) n))
    have htop : P.mkQ = 0 := vassilievLinearMap_ext fun c ↦ by
      obtain ⟨p, rfl⟩ := ChordDiagram.mk_surjective n c
      rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change Coalgebra.comul (R := R) (chordDiagramOf R (ChordDiagram.mk p)) ∈ T
      change chordComul R (chordDiagramOf R (ChordDiagram.mk p)) ∈ T
      rw [chordComul_of, splitEval_def]
      refine Submodule.sum_mem T fun S _ ↦ ?_
      have hij : (S.1.card / 2, S.1ᶜ.card / 2) ∈ Finset.antidiagonal n :=
        Finset.mem_antidiagonal.mpr (splitCompl_half_card_add S.2)
      refine submodule_le_sum (Finset.antidiagonal n) _ hij ?_
      refine ⟨⟨_, chordDiagramOf_mem_chordGrade R _⟩ ⊗ₜ[R]
        ⟨_, chordDiagramOf_mem_chordGrade R _⟩, rfl⟩
    have hv : P.mkQ v = 0 := by rw [htop, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero P).mp hv

/-- Hopf algebra instance on `ChordDiagramAlgebra R` via Takeuchi's antipode. -/
noncomputable instance instHopfAlgebraChordDiagramAlgebra (R : Type*) [CommRing R] :
    HopfAlgebra R (ChordDiagramAlgebra R) :=
  Bialgebra.hopfAlgebraOfConnectedGraded (R := R) (chordGrade R)

/-- Pointwise evaluation of the antipode on `ChordDiagramAlgebra R` coincides with
`Bialgebra.takeuchiAntipode`. -/
theorem antipode_chordDiagramAlgebra_apply (R : Type*) [CommRing R]
    (x : ChordDiagramAlgebra R) :
    HopfAlgebra.antipode R (A := ChordDiagramAlgebra R) x =
      @Bialgebra.takeuchiAntipode R (ChordDiagramAlgebra R) _ _ _
        (Bialgebra.IsConnectedGraded.isTakeuchiConilpotent (R := R) (chordGrade R)) x :=
  Bialgebra.hopfAlgebraOfConnectedGraded_antipode_apply (R := R) (chordGrade R) x

/-! ### 4. Framing Ideal and Deframed Quotient Hopf Algebra -/

/-- The `R`-linear span of `singleChord`, forming a coideal of `ChordDiagramAlgebra R`. -/
noncomputable def framingCoideal (R : Type*) [CommRing R] :
    Submodule R (ChordDiagramAlgebra R) :=
  Submodule.span R {chordDiagramOf R singleChord}

/-- Definitional expansion of `framingCoideal`. -/
theorem framingCoideal_def (R : Type*) [CommRing R] :
    framingCoideal R = Submodule.span R {chordDiagramOf R singleChord} :=
  (rfl)

/-- `framingCoideal R` is a coideal of `ChordDiagramAlgebra R`. -/
noncomputable instance instIsCoidealFramingCoideal (R : Type*) [CommRing R] :
    (framingCoideal R).IsCoideal where
  counit_eq_zero := by
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    change chordCounit R (r • chordDiagramOf R singleChord) = 0
    rw [map_smul, chordCounit_of]
    simp
  map_mkQ_comul_eq_zero := by
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hmem : chordDiagramOf R singleChord ∈ framingCoideal R :=
      Submodule.subset_span (Set.mem_singleton _)
    have hmk : (framingCoideal R).mkQ (chordDiagramOf R singleChord) = 0 :=
      (Submodule.Quotient.mk_eq_zero (framingCoideal R)).mpr hmem
    change TensorProduct.map (framingCoideal R).mkQ (framingCoideal R).mkQ
        (chordComul R (r • chordDiagramOf R singleChord)) = 0
    rw [map_smul, chordComul_singleChord, map_smul, map_add,
      TensorProduct.map_tmul, TensorProduct.map_tmul, hmk,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, smul_zero]

/-- Two-sided framing ideal generated by the single-chord diagram `singleChord`. -/
noncomputable def framingIdeal (R : Type*) [CommRing R] : Ideal (ChordDiagramAlgebra R) :=
  (TwoSidedIdeal.span (framingCoideal R : Set (ChordDiagramAlgebra R))).asIdeal

/-- Definitional expansion of `framingIdeal`. -/
theorem framingIdeal_def (R : Type*) [CommRing R] :
    framingIdeal R =
      (TwoSidedIdeal.span (framingCoideal R : Set (ChordDiagramAlgebra R))).asIdeal :=
  (rfl)

/-- `framingIdeal R` coincides with the ideal generated by `[singleChord]`. -/
theorem framingIdeal_eq_span (R : Type*) [CommRing R] :
    framingIdeal R = Ideal.span {chordDiagramOf R singleChord} := by
  rw [framingIdeal_def, PaperLib.TwoSidedIdeal.asIdeal_span_eq_twoSidedSpan]
  apply le_antisymm
  · rw [PaperLib.Ideal.twoSidedSpan_le_iff]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [@Algebra.smul_def R (ChordDiagramAlgebra R) _ _ _ r _]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact PaperLib.Ideal.subset_twoSidedSpan (Submodule.subset_span (Set.mem_singleton _))

/-- `framingIdeal R` is a two-sided ideal. -/
noncomputable instance instIsTwoSidedFramingIdeal (R : Type*) [CommRing R] :
    (framingIdeal R).IsTwoSided := by
  rw [framingIdeal_def]
  infer_instance

/-- `framingIdeal R` is a coideal over `R`. -/
noncomputable instance instIsCoidealFramingIdeal (R : Type*) [CommRing R] :
    ((framingIdeal R).restrictScalars R).IsCoideal := by
  rw [framingIdeal_def]
  infer_instance

/-- `framingIdeal R` is homogeneous with respect to `chordGrade R`. -/
theorem framingIdeal_isHomogeneous (R : Type*) [CommRing R] :
    (framingIdeal R).IsHomogeneous (chordGrade R) := by
  rw [framingIdeal_eq_span]
  refine Ideal.homogeneous_span _ _ ?_
  rintro x rfl
  exact ⟨1, chordDiagramOf_mem_chordGrade R singleChord⟩

/-- Deframed chord diagram Hopf algebra `ChordDiagramAlgebra R ⧸ framingIdeal R`. -/
abbrev DeframedChordDiagramAlgebra (R : Type*) [CommRing R] : Type _ :=
  ChordDiagramAlgebra R ⧸ framingIdeal R

/-- Canonical quotient bialgebra homomorphism from `ChordDiagramAlgebra R` onto
`DeframedChordDiagramAlgebra R`. -/
noncomputable def deframedQuotientBialgHom (R : Type*) [CommRing R] :
    ChordDiagramAlgebra R →ₐc[R] DeframedChordDiagramAlgebra R :=
  Bialgebra.Quotient.mkBialgHom (framingIdeal R)

/-- Definitional expansion of `deframedQuotientBialgHom`. -/
theorem deframedQuotientBialgHom_def (R : Type*) [CommRing R] :
    deframedQuotientBialgHom R = Bialgebra.Quotient.mkBialgHom (framingIdeal R) :=
  (rfl)

/-- Pointwise evaluation of `deframedQuotientBialgHom` as ideal quotient projection. -/
theorem deframedQuotientBialgHom_apply (R : Type*) [CommRing R] (x : ChordDiagramAlgebra R) :
    deframedQuotientBialgHom R x = Ideal.Quotient.mk (framingIdeal R) x :=
  (rfl)

/-- `deframedQuotientBialgHom R` is surjective. -/
theorem deframedQuotientBialgHom_surjective (R : Type*) [CommRing R] :
    Function.Surjective (deframedQuotientBialgHom R) := by
  rw [deframedQuotientBialgHom_def]
  exact Bialgebra.Quotient.mkBialgHom_surjective (framingIdeal R)

/-- `deframedQuotientBialgHom R` annihilates `singleChord`. -/
@[simp]
theorem deframedQuotientBialgHom_singleChord (R : Type*) [CommRing R] :
    deframedQuotientBialgHom R (chordDiagramOf R singleChord) = 0 := by
  rw [deframedQuotientBialgHom_apply, Ideal.Quotient.eq_zero_iff_mem, framingIdeal_eq_span]
  exact Ideal.mem_span_singleton_self _

/-- `DeframedChordDiagramAlgebra R` is cocommutative. -/
noncomputable instance instIsCocommDeframedChordDiagramAlgebra (R : Type*) [CommRing R] :
    Coalgebra.IsCocomm R (DeframedChordDiagramAlgebra R) :=
  TauCeti.Coalgebra.IsCocomm.of_surjective (deframedQuotientBialgHom R)
    (deframedQuotientBialgHom_surjective R)

/-- Degree-`k` homogeneous piece of `DeframedChordDiagramAlgebra R`. -/
@[expose]
noncomputable def deframedGrade (R : Type*) [CommRing R] (k : ℕ) :
    Submodule R (DeframedChordDiagramAlgebra R) :=
  TauCeti.GradedAlgebra.quotientPiece (chordGrade R) (framingIdeal R) k

/-- Definitional expansion of `deframedGrade`. -/
theorem deframedGrade_def (R : Type*) [CommRing R] (k : ℕ) :
    deframedGrade R k = TauCeti.GradedAlgebra.quotientPiece (chordGrade R) (framingIdeal R) k :=
  (rfl)

/-- Membership characterization for `deframedGrade R k`. -/
theorem mem_deframedGrade_iff (R : Type*) [CommRing R] (k : ℕ)
    (y : DeframedChordDiagramAlgebra R) :
    y ∈ deframedGrade R k ↔
      ∃ x ∈ chordGrade R k, deframedQuotientBialgHom R x = y := by
  rw [deframedGrade_def]
  simp_rw [deframedQuotientBialgHom_apply]
  exact TauCeti.GradedAlgebra.mem_quotientPiece_iff (chordGrade R) (framingIdeal R)

/-- Graded algebra structure on `deframedGrade R`. -/
noncomputable instance instGradedAlgebraDeframedGrade (R : Type*) [CommRing R] :
    GradedAlgebra (deframedGrade R) :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (chordGrade R) (framingIdeal R)
    (framingIdeal_isHomogeneous R)

/-- Connected-graded bialgebra instance on `deframedGrade R`. -/
noncomputable instance instIsConnectedGradedDeframedGrade (R : Type*) [CommRing R] :
    Bialgebra.IsConnectedGraded R (deframedGrade R) where
  grade_zero_le_range := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_deframedGrade_iff R 0 y).mp hy
    obtain ⟨r, rfl⟩ := Bialgebra.IsConnectedGraded.grade_zero_le_range (ℬ := chordGrade R) hx
    exact ⟨r, (deframedQuotientBialgHom R).toAlgHom.commutes r⟩
  counit_eq_zero_of_mem_pos := by
    intro n hn y hy
    obtain ⟨x, hx, rfl⟩ := (mem_deframedGrade_iff R n y).mp hy
    rw [deframedQuotientBialgHom_apply, Bialgebra.Quotient.counit_mk]
    exact Bialgebra.IsConnectedGraded.counit_eq_zero_of_mem_pos hn hx
  comul_mem_antidiagonal := by
    intro n y hy
    obtain ⟨x, hx, rfl⟩ := (mem_deframedGrade_iff R n y).mp hy
    rw [deframedQuotientBialgHom_apply, Bialgebra.Quotient.comul_mk]
    have hcx := Bialgebra.IsConnectedGraded.comul_mem_antidiagonal (ℬ := chordGrade R) hx
    let T : Submodule R (DeframedChordDiagramAlgebra R ⊗[R] DeframedChordDiagramAlgebra R) :=
      ∑ ij ∈ Finset.antidiagonal n,
        LinearMap.range (_root_.TensorProduct.map (deframedGrade R ij.1).subtype
          (deframedGrade R ij.2).subtype)
    have hle : (∑ ij ∈ Finset.antidiagonal n,
          LinearMap.range (_root_.TensorProduct.map (chordGrade R ij.1).subtype
            (chordGrade R ij.2).subtype)).map
          (TensorProduct.map (Ideal.Quotient.mkₐ R (framingIdeal R)).toLinearMap
            (Ideal.Quotient.mkₐ R (framingIdeal R)).toLinearMap) ≤ T := by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hz
      let M : Submodule R (ChordDiagramAlgebra R ⊗[R] ChordDiagramAlgebra R) :=
        T.comap (TensorProduct.map (Ideal.Quotient.mkₐ R (framingIdeal R)).toLinearMap
          (Ideal.Quotient.mkₐ R (framingIdeal R)).toLinearMap)
      have hsum : ∑ ij ∈ Finset.antidiagonal n,
            LinearMap.range (_root_.TensorProduct.map (chordGrade R ij.1).subtype
              (chordGrade R ij.2).subtype) ≤ M := by
        refine Finset.sum_induction _ (· ≤ M) (fun _ _ h₁ h₂ ↦ sup_le h₁ h₂) bot_le ?_
        rintro ⟨i, j⟩ hij _ ⟨t, rfl⟩
        change (TensorProduct.map (Ideal.Quotient.mkₐ R (framingIdeal R)).toLinearMap
          (Ideal.Quotient.mkₐ R (framingIdeal R)).toLinearMap)
            ((_root_.TensorProduct.map (chordGrade R i).subtype
              (chordGrade R j).subtype) t) ∈ T
        induction t using TensorProduct.inductionOn with
        | tmul p q =>
          refine submodule_le_sum (Finset.antidiagonal n) _ hij ?_
          refine ⟨⟨_, (mem_deframedGrade_iff R i _).mpr ⟨p.1, p.2, rfl⟩⟩ ⊗ₜ[R]
            ⟨_, (mem_deframedGrade_iff R j _).mpr ⟨q.1, q.2, rfl⟩⟩, rfl⟩
        | add t₁ t₂ ht₁ ht₂ =>
          simp only [map_add]
          exact Submodule.add_mem T ht₁ ht₂
      exact hsum hw
    exact hle (Submodule.mem_map_of_mem hcx)

/-- Hopf algebra instance on `DeframedChordDiagramAlgebra R` via Takeuchi's antipode. -/
noncomputable instance instHopfAlgebraDeframedChordDiagramAlgebra (R : Type*) [CommRing R] :
    HopfAlgebra R (DeframedChordDiagramAlgebra R) :=
  Bialgebra.hopfAlgebraOfConnectedGraded (R := R) (deframedGrade R)

/-- Pointwise evaluation of the antipode on `DeframedChordDiagramAlgebra R` coincides with
`Bialgebra.takeuchiAntipode`. -/
theorem antipode_deframedChordDiagramAlgebra_apply (R : Type*) [CommRing R]
    (x : DeframedChordDiagramAlgebra R) :
    HopfAlgebra.antipode R (A := DeframedChordDiagramAlgebra R) x =
      @Bialgebra.takeuchiAntipode R (DeframedChordDiagramAlgebra R) _ _ _
        (Bialgebra.IsConnectedGraded.isTakeuchiConilpotent (R := R) (deframedGrade R)) x :=
  Bialgebra.hopfAlgebraOfConnectedGraded_antipode_apply (R := R) (deframedGrade R) x

/-! ### 5. Primitive Degree-Two Witness Surviving Deframing -/

/-- Canonical degree-`2` primitive element `intersectingTwo - nonIntersectingTwo`. -/
noncomputable def primTwo (R : Type*) [CommRing R] : ChordDiagramAlgebra R :=
  chordDiagramOf R intersectingTwo - chordDiagramOf R nonIntersectingTwo

/-- Definitional expansion of `primTwo`. -/
theorem primTwo_def (R : Type*) [CommRing R] :
    primTwo R = chordDiagramOf R intersectingTwo - chordDiagramOf R nonIntersectingTwo :=
  (rfl)

/-- `primTwo R` lies in homogeneous degree `2`. -/
theorem primTwo_mem_chordGrade (R : Type*) [CommRing R] :
    primTwo R ∈ chordGrade R 2 :=
  Submodule.sub_mem _ (chordDiagramOf_mem_chordGrade R _) (chordDiagramOf_mem_chordGrade R _)

/-- `primTwo R` is primitive in `ChordDiagramAlgebra R`. -/
theorem isPrimitiveElem_primTwo (R : Type*) [CommRing R] :
    Bialgebra.IsPrimitiveElem R (primTwo R) := by
  rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]
  change chordComul R (chordDiagramOf R intersectingTwo - chordDiagramOf R nonIntersectingTwo) =
    1 ⊗ₜ[R] (chordDiagramOf R intersectingTwo - chordDiagramOf R nonIntersectingTwo) +
      (chordDiagramOf R intersectingTwo - chordDiagramOf R nonIntersectingTwo) ⊗ₜ[R] 1
  rw [map_sub, intersectingTwo_def, nonIntersectingTwo_def, chordComul_of, chordComul_of,
    splitEval_intersectingTwo, splitEval_nonIntersectingTwo]
  rw [← intersectingTwo_def, ← nonIntersectingTwo_def, ← chordDiagramOf_empty R]
  simp only [TensorProduct.tmul_sub, TensorProduct.sub_tmul]
  abel

/-- Image of `primTwo R` in `DeframedChordDiagramAlgebra R`. -/
noncomputable def deframedPrimTwo (R : Type*) [CommRing R] : DeframedChordDiagramAlgebra R :=
  deframedQuotientBialgHom R (primTwo R)

/-- Definitional expansion of `deframedPrimTwo`. -/
theorem deframedPrimTwo_def (R : Type*) [CommRing R] :
    deframedPrimTwo R = deframedQuotientBialgHom R (primTwo R) :=
  (rfl)

/-- `deframedPrimTwo R` coincides with the quotient image of `intersectingTwo`. -/
theorem deframedPrimTwo_eq_mk_intersectingTwo (R : Type*) [CommRing R] :
    deframedPrimTwo R = deframedQuotientBialgHom R (chordDiagramOf R intersectingTwo) := by
  rw [deframedPrimTwo_def, primTwo_def, map_sub, ← chordDiagramOf_singleChord_sq,
    map_mul, deframedQuotientBialgHom_singleChord, mul_zero, sub_zero]

/-- `deframedPrimTwo R` lies in homogeneous degree `2`. -/
theorem deframedPrimTwo_mem_deframedGrade (R : Type*) [CommRing R] :
    deframedPrimTwo R ∈ deframedGrade R 2 :=
  (mem_deframedGrade_iff R 2 _).mpr ⟨primTwo R, primTwo_mem_chordGrade R, rfl⟩

/-- `deframedPrimTwo R` is primitive in `DeframedChordDiagramAlgebra R`. -/
theorem isPrimitiveElem_deframedPrimTwo (R : Type*) [CommRing R] :
    Bialgebra.IsPrimitiveElem R (deframedPrimTwo R) := by
  rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul]
  rw [deframedPrimTwo_def, deframedQuotientBialgHom_apply, Bialgebra.Quotient.comul_mk]
  have hp := (Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul (R := R)).mp
    (isPrimitiveElem_primTwo R)
  change TensorProduct.map (Ideal.Quotient.mkₐ R (framingIdeal R)).toLinearMap
      (Ideal.Quotient.mkₐ R (framingIdeal R)).toLinearMap (Coalgebra.comul (R := R) (primTwo R)) = _
  rw [hp, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp

private theorem vassilievOne_eq_smul_single (R : Type*) [CommRing R] (v : VassilievModule 1 R) :
    ∃ r : R, v = r • VassilievModule.of 1 R singleChord := by
  let ψ : VassilievModule 1 R →ₗ[R] R :=
    vassilievLift (fun _ : ChordDiagram 1 ↦ (1 : R)) fun c₁ c₂ c₃ c₄ h ↦ by
      exfalso; rcases (isFourTermTuple_def c₁ c₂ c₃ c₄).mp h with ⟨n, hn, _⟩; omega
  have hid : (LinearMap.id : VassilievModule 1 R →ₗ[R] VassilievModule 1 R) =
      (LinearMap.toSpanSingleton R (VassilievModule 1 R)
        (VassilievModule.of 1 R singleChord)).comp ψ := by
    apply vassilievLinearMap_ext
    intro c
    rw [chordDiagram_one_unique c, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply]
    have hc : ψ (VassilievModule.of 1 R singleChord) = 1 := vassilievLift_of _ _ _
    rw [hc, one_smul]
  exact ⟨ψ v, congrArg (fun f ↦ f v) hid⟩

private noncomputable def deframedDegTwoFunctional (R : Type*) [CommRing R] :
    ChordDiagramAlgebra R →ₗ[R] R :=
  let w₂ : VassilievModule 2 R →ₗ[R] R :=
    vassilievLift (fun c : ChordDiagram 2 ↦ if c = intersectingTwo then (1 : R) else 0)
      (satisfiesFourTerm_two _)
  w₂.comp (DirectSum.component R ℕ (fun m ↦ VassilievModule m R) 2)

private theorem deframedDegTwoFunctional_eq_zero_of_mem_framingIdeal (R : Type*) [CommRing R]
    {z : ChordDiagramAlgebra R} (hz : z ∈ framingIdeal R) :
    deframedDegTwoFunctional R z = 0 := by
  rw [framingIdeal_eq_span, Ideal.mem_span_singleton'] at hz
  obtain ⟨a, rfl⟩ := hz
  induction a using DirectSum.induction_on with
  | zero => simp
  | of k v =>
    by_cases hk : k = 1
    · subst hk
      obtain ⟨r, rfl⟩ := vassilievOne_eq_smul_single R v
      rw [DirectSum.of_smul, smul_mul_assoc, map_smul, smul_eq_mul]
      change r * deframedDegTwoFunctional R
          (chordDiagramOf R singleChord * chordDiagramOf R singleChord) = 0
      rw [chordDiagramOf_singleChord_sq]
      simp only [deframedDegTwoFunctional, LinearMap.comp_apply, chordDiagramOf_def,
        ← DirectSum.lof_eq_of R ℕ (fun m ↦ VassilievModule m R), DirectSum.component.of,
        ↓reduceDIte, vassilievLift_of, ite_eq_right nonIntersectingTwo_ne_intersectingTwo,
        mul_zero]
    · simp only [deframedDegTwoFunctional, LinearMap.comp_apply]
      rw [chordDiagramOf_def, DirectSum.of_mul_of (A := fun m ↦ VassilievModule m R),
        ← DirectSum.lof_eq_of R ℕ (fun m ↦ VassilievModule m R)]
      have hne : k + 1 ≠ 2 := fun h ↦ hk (by omega)
      rw [DirectSum.component.of, dite_eq_right hne, map_zero]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [add_mul, map_add, ha₁, ha₂, add_zero]

/-- `deframedPrimTwo R` is nonzero over any nontrivial commutative ring `R`. -/
theorem deframedPrimTwo_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    deframedPrimTwo R ≠ 0 := by
  intro h0
  rw [deframedPrimTwo_def, deframedQuotientBialgHom_apply] at h0
  change Ideal.Quotient.mk (framingIdeal R) (primTwo R) = 0 at h0
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  have hval := deframedDegTwoFunctional_eq_zero_of_mem_framingIdeal R h0
  rw [primTwo_def, map_sub] at hval
  simp only [deframedDegTwoFunctional, LinearMap.comp_apply, chordDiagramOf_def,
    ← DirectSum.lof_eq_of R ℕ (fun m ↦ VassilievModule m R), DirectSum.component.of,
    ↓reduceDIte, vassilievLift_of, ↓reduceIte, ite_eq_right nonIntersectingTwo_ne_intersectingTwo,
    sub_zero] at hval
  exact one_ne_zero hval

/-- `primTwo R` is nonzero over any nontrivial commutative ring `R`. -/
theorem primTwo_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    primTwo R ≠ 0 :=
  fun h ↦ deframedPrimTwo_ne_zero R (by rw [deframedPrimTwo_def, h, map_zero])

end KnotTheory.Vassiliev

