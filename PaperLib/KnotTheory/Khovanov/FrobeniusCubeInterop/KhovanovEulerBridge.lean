module

public import PaperLib.KnotTheory.Diagram.PDGaussGridInterop.DiagramCodeBridge
public import PaperLib.KnotTheory.FloerHomology.KhovanovLee
public import PaperLib.KnotTheory.Khovanov.Reduced
public import TauCeti.KnotTheory.Khovanov.DisjointUnion
public import TauCeti.KnotTheory.Khovanov.GradedMaps

import PaperLib.Algebra.Coalgebra.Duality
import PaperLib.Algebra.DualNumber.Basic
import PaperLib.Algebra.DualNumber.Grading
import PaperLib.Algebra.QuadraticAlgebra.Ideal
import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
import PaperLib.KnotTheory.FloerHomology.TrefoilKhovanov
import PaperLib.KnotTheory.Khovanov.BaseChange
import PaperLib.KnotTheory.Khovanov.MirrorDuality
import PaperLib.KnotTheory.Khovanov.Skein
import PaperLib.KnotTheory.PDCode.Alternating
import PaperLib.KnotTheory.PDCode.DisjointUnion
import TauCeti.Algebra.Homology.EulerCharacteristic.GradedDimension
import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
import TauCeti.Algebra.Module.GradedModule.DirectSum
import TauCeti.Algebra.Module.GradedModule.HomogeneousBasis
import TauCeti.Algebra.Module.GradedModule.KoszulTwist.Algebra
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
import TauCeti.Algebra.QuadraticAlgebra.Square
import TauCeti.Algebra.QuadraticAlgebra.Star
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.KnotTheory.BraidWord.Kink
import TauCeti.KnotTheory.Khovanov.Parity
import TauCeti.KnotTheory.Khovanov.Total
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Basic
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Circle.Orientation
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence
import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Symmetry

/-!
# Khovanov–Lee Frobenius Algebras, Cube Differentials, and Graded Euler–Jones Bridge

This module unifies the four structural pillars of Khovanov homology over planar oriented PD-codes:

1. **Frobenius handle operators and Bar-Natan / Lee / dual-number bridge**:
   `barNatanHandleOp` on `QuadraticAlgebra R a b` and `khovanovHandleOp` on `R[ε]`, their explicit
   evaluations on generators and Lee eigenclasses, the handle-square law
   `H_{a,b}^2 = (b^2 + 4a) · id`, the Frobenius equivalence
   `QuadraticAlgebra R 0 0 ≃ₗc[R] R[ε]` intertwining `barNatanHandleOp R 0 0` with
   `khovanovHandleOp R`, compatibility with scalar base change (`baseChangeCoalgEquiv`),
   Frobenius duality and conjugation identities, characteristic-`2` split-complex equivalences, and
   the Lee (`a = 1, b = 0`) vs. Khovanov (`a = 0, b = 0`) handle-square and algebra-isomorphism
   dichotomy across `ℚ`, `ℤ`, and `ZMod 2`.
2. **Quantum grading homogeneity**:
   Exact `TauCeti.LinearMap.IsHomogeneous` degrees for multiplication (`-1`), comultiplication
   (`-1`), unit (`1`), counit (`1`), and handle operator (`-2`) on `R[ε]`, generator tables for
   `quantumMul`, `quantumComul`, `quantumUnit`, and `quantumCounit`, degree-`-1` homogeneity of
   cube saddle edge maps `resolutionEdgeMap` with vertex quantum shift `(j - #S)`, degree-`0`
   disjoint-union tensor splitting `disjointUnionCircleTensorEquiv`, and dual-number graded
   structures with Koszul twists.
3. **Cube-face commutativity, Koszul signs, and `d² = 0`**:
   Differential square-zero on `khovanovComplex`, `khovanovBracket`, `reducedKhovanovComplex`,
   the total complex `GradedObject.total`, and Shumakovitch's characteristic-`2` operator
   `khovanovComplexNu`, together with cube-face saddle commutativity, the Koszul-signed vertex
   expansion, and skein rank subadditivity across crossing resolutions.
4. **Unnormalized Jones polynomial and graded Euler bridge**:
   The direct Kauffman/Jones definition `unnormalizedJones`, its unconditional identification with
   `enhancedStateSum` and `khovanovEulerChar` over any Noetherian commutative ring satisfying
   `HasRankNullity`, exact computations on `empty`, `unknot`, `rightHandedTrefoilPDCode`,
   `rightHandedTrefoilPDCode.mirror`, `hopfLinkCode`, and `hopfLinkCode.mirror`, structural laws
   (`adjoinCircle`, `disjointUnion`, `mirror`, `reverse`, `ReidemeisterEquiv`, universal `-1`
   evaluation `(-2)^c`), field-characteristic invariance, mirror Betti duality, finite quantum
   support, the `reducedKhovanovEulerChar` bridge, and non-degenerate witnesses under standard
   Lean axioms.

## Main declarations

- `KnotTheory.DiagramKhovanovInterop.barNatanHandleOp`,
  `KnotTheory.DiagramKhovanovInterop.khovanovHandleOp`,
  `KnotTheory.DiagramKhovanovInterop.khovanovFrobenius_to_barNatanLee`
- `KnotTheory.DiagramKhovanovInterop.khovanovFrobenius_mult_comult_degree`,
  `KnotTheory.DiagramKhovanovInterop.disjointUnionCircleTensorEquiv_quantum_degree_zero`
- `KnotTheory.DiagramKhovanovInterop.cubeSmoothing_differential_sq_zero`,
  `KnotTheory.DiagramKhovanovInterop.khovanovComplex_ι_d_comp_d`,
  `KnotTheory.DiagramKhovanovInterop.khovanovTotalComplex_differential_sq_zero`,
  `KnotTheory.DiagramKhovanovInterop.khovanovHomology_skein_rank_bound`
- `KnotTheory.DiagramKhovanovInterop.unnormalizedJones`,
  `KnotTheory.DiagramKhovanovInterop.unnormalizedJones_eval_neg_one`,
  `KnotTheory.DiagramKhovanovInterop.khovanovGradedEuler_eq_unnormalizedJones`
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Finset HomologicalComplex LaurentPolynomial
  DualNumber TrivSqZeroExt TensorProduct
open TauCeti TauCeti.Khovanov
open scoped QuadraticAlgebra.BarNatan

namespace KnotTheory.DiagramKhovanovInterop

universe u v

/-! ### 1. Handle Operators, Bar-Natan / Khovanov Equivalence, and Lee Dichotomy -/

section HandleOperators

/-- The Bar-Natan handle operator `μ ∘ Δ_{a,b}` on `QuadraticAlgebra R a b`. -/
def barNatanHandleOp (R : Type u) [CommRing R] (a b : R) :
    QuadraticAlgebra R a b →ₗ[R] QuadraticAlgebra R a b :=
  LinearMap.mul' R (QuadraticAlgebra R a b) ∘ₗ QuadraticAlgebra.barNatanComul a b

/-- Defining composition formula for `barNatanHandleOp`. -/
theorem barNatanHandleOp_def (R : Type u) [CommRing R] (a b : R) :
    barNatanHandleOp R a b =
      LinearMap.mul' R (QuadraticAlgebra R a b) ∘ₗ QuadraticAlgebra.barNatanComul a b := by rfl

/-- Applying `barNatanHandleOp R a b` evaluates `μ ∘ Δ_{a,b}`. -/
@[grind =]
theorem barNatanHandleOp_apply (R : Type u) [CommRing R] (a b : R) (z : QuadraticAlgebra R a b) :
    barNatanHandleOp R a b z =
      LinearMap.mul' R (QuadraticAlgebra R a b) (QuadraticAlgebra.barNatanComul a b z) := by rfl

/-- `barNatanHandleOp` on the multiplicative unit `1`: `H_{a,b}(1) = 2 • ω - b • 1`. -/
@[simp, grind =]
theorem barNatanHandleOp_one (R : Type u) [CommRing R] (a b : R) :
    barNatanHandleOp R a b 1 =
      (2 : R) • (QuadraticAlgebra.omega : QuadraticAlgebra R a b) - b • 1 := by
  rw [barNatanHandleOp_apply, QuadraticAlgebra.barNatanComul_one, map_sub, map_add, map_smul,
    LinearMap.mul'_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, mul_one, mul_one,
    two_smul]

/-- `barNatanHandleOp` on the generator `ω`: `H_{a,b}(ω) = (2 * a) • 1 + b • ω`. -/
@[simp, grind =]
theorem barNatanHandleOp_omega (R : Type u) [CommRing R] (a b : R) :
    barNatanHandleOp R a b QuadraticAlgebra.omega =
      (2 * a) • 1 + b • (QuadraticAlgebra.omega : QuadraticAlgebra R a b) := by
  rw [barNatanHandleOp_apply, QuadraticAlgebra.barNatanComul_omega, map_add, map_smul,
    LinearMap.mul'_apply, LinearMap.mul'_apply, mul_one]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, two_mul]

/-- Universal handle-square law on `QuadraticAlgebra R a b`: `H_{a,b}² = (b² + 4a) · id`. -/
@[simp, grind =]
theorem barNatanHandleOp_comp_self (R : Type u) [CommRing R] (a b : R) :
    barNatanHandleOp R a b ∘ₗ barNatanHandleOp R a b = (b ^ 2 + 4 * a) • LinearMap.id := by
  refine QuadraticAlgebra.linearMap_ext ?_ ?_
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      barNatanHandleOp_one, map_sub, map_smul, barNatanHandleOp_omega]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      barNatanHandleOp_omega, map_add, map_smul, barNatanHandleOp_one]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

/-- In the Lee algebra `(1, 0)`, `barNatanHandleOp` scales `leePos R = 1 + ω` by `2`. -/
@[simp, grind =]
theorem barNatanHandleOp_leePos (R : Type u) [CommRing R] :
    barNatanHandleOp R 1 0 (QuadraticAlgebra.leePos R) = (2 : R) • QuadraticAlgebra.leePos R := by
  rw [barNatanHandleOp_apply, QuadraticAlgebra.barNatanComul_leePos, LinearMap.mul'_apply,
    QuadraticAlgebra.leePos_mul_self]

/-- In the Lee algebra `(1, 0)`, `barNatanHandleOp` scales `leeNeg R = 1 - ω` by `-2`. -/
@[simp, grind =]
theorem barNatanHandleOp_leeNeg (R : Type u) [CommRing R] :
    barNatanHandleOp R 1 0 (QuadraticAlgebra.leeNeg R) =
      (-2 : R) • QuadraticAlgebra.leeNeg R := by
  rw [barNatanHandleOp_apply, QuadraticAlgebra.barNatanComul_leeNeg, map_neg, LinearMap.mul'_apply,
    QuadraticAlgebra.leeNeg_mul_self, neg_smul]

/-- In the Lee algebra `(1, 0)`, the handle operator squares to `4 • id`. -/
@[grind =]
theorem barNatanHandleOp_lee_comp_self (R : Type u) [CommRing R] :
    barNatanHandleOp R 1 0 ∘ₗ barNatanHandleOp R 1 0 = (4 : R) • LinearMap.id := by
  rw [barNatanHandleOp_comp_self]; norm_num

/-- The Khovanov handle operator `μ ∘ Δ` on the dual-number Frobenius algebra `R[ε]`. -/
def khovanovHandleOp (R : Type u) [CommRing R] : R[ε] →ₗ[R] R[ε] :=
  LinearMap.mul' R R[ε] ∘ₗ Coalgebra.comul (R := R)

/-- Defining composition formula for `khovanovHandleOp`. -/
theorem khovanovHandleOp_def (R : Type u) [CommRing R] :
    khovanovHandleOp R = LinearMap.mul' R R[ε] ∘ₗ Coalgebra.comul (R := R) := by rfl

/-- Applying `khovanovHandleOp R` evaluates `μ ∘ Δ`. -/
@[grind =]
theorem khovanovHandleOp_apply (R : Type u) [CommRing R] (x : R[ε]) :
    khovanovHandleOp R x = LinearMap.mul' R R[ε] (Coalgebra.comul (R := R) x) := by rfl

/-- On `1 : R[ε]`, `khovanovHandleOp R 1 = 2 • ε`. -/
@[simp, grind =]
theorem khovanovHandleOp_one (R : Type u) [CommRing R] :
    khovanovHandleOp R 1 = (2 : R) • (ε : R[ε]) := by
  rw [khovanovHandleOp_apply, TauCeti.Khovanov.comul_one, map_add, LinearMap.mul'_apply,
    LinearMap.mul'_apply, one_mul, mul_one, two_smul]

/-- On `ε : R[ε]`, `khovanovHandleOp R ε = 0`. -/
@[simp, grind =]
theorem khovanovHandleOp_eps (R : Type u) [CommRing R] : khovanovHandleOp R ε = 0 := by
  rw [khovanovHandleOp_apply, TauCeti.Khovanov.comul_eps, LinearMap.mul'_apply, eps_mul_eps]

private theorem dualNumber_linearMap_ext {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
    {f g : R[ε] →ₗ[R] M} (h1 : f 1 = g 1) (hε : f ε = g ε) : f = g := by
  refine LinearMap.ext fun x ↦ ?_
  have hx : x = x.fst • (1 : R[ε]) + x.snd • (ε : R[ε]) := by ext <;> simp
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, hε]

/-- The Khovanov handle operator squares to zero (`H² = 0`) over every commutative ring `R`. -/
@[simp, grind =]
theorem khovanovHandleOp_comp_self (R : Type u) [CommRing R] :
    khovanovHandleOp R ∘ₗ khovanovHandleOp R = 0 := by
  refine dualNumber_linearMap_ext ?_ ?_
  · rw [LinearMap.comp_apply, LinearMap.zero_apply, khovanovHandleOp_one, map_smul,
      khovanovHandleOp_eps, smul_zero]
  · rw [LinearMap.comp_apply, LinearMap.zero_apply, khovanovHandleOp_eps, map_zero]

/-- **Khovanov–Bar-Natan–Lee Frobenius equivalence**:
`QuadraticAlgebra.barNatanCoalgEquivDualNumber : QuadraticAlgebra R 0 0 ≃ₗc[R] R[ε]` is a
multiplicative, unital, coalgebraic equivalence preserving `mul`, `1`, `Coalgebra.comul`, and
`Coalgebra.counit`, intertwining `barNatanHandleOp R 0 0` with `khovanovHandleOp R`, and
exhibiting the handle-square dichotomy between Khovanov (`0`) and Lee (`4 • id`). -/
theorem khovanovFrobenius_to_barNatanLee (R : Type u) [CommRing R] :
    (∀ x y : QuadraticAlgebra R 0 0,
      QuadraticAlgebra.barNatanCoalgEquivDualNumber (x * y) =
        QuadraticAlgebra.barNatanCoalgEquivDualNumber x *
          QuadraticAlgebra.barNatanCoalgEquivDualNumber y) ∧
    QuadraticAlgebra.barNatanCoalgEquivDualNumber (1 : QuadraticAlgebra R 0 0) = (1 : R[ε]) ∧
    (∀ z : QuadraticAlgebra R 0 0,
      TensorProduct.map
        (QuadraticAlgebra.barNatanCoalgEquivDualNumber (R := R)).toLinearMap
        (QuadraticAlgebra.barNatanCoalgEquivDualNumber (R := R)).toLinearMap
        (QuadraticAlgebra.barNatanComul 0 0 z) =
        Coalgebra.comul (R := R) (QuadraticAlgebra.barNatanCoalgEquivDualNumber z)) ∧
    (∀ z : QuadraticAlgebra R 0 0,
      Coalgebra.counit (R := R) (QuadraticAlgebra.barNatanCoalgEquivDualNumber z) =
        QuadraticAlgebra.barNatanCounit 0 0 z) ∧
    (∀ z : QuadraticAlgebra R 0 0,
      QuadraticAlgebra.barNatanCoalgEquivDualNumber (barNatanHandleOp R 0 0 z) =
        khovanovHandleOp R (QuadraticAlgebra.barNatanCoalgEquivDualNumber z)) ∧
    (khovanovHandleOp R ∘ₗ khovanovHandleOp R = 0 ∧
      barNatanHandleOp R 1 0 ∘ₗ barNatanHandleOp R 1 0 = (4 : R) • LinearMap.id) := by
  refine ⟨fun x y ↦ by simp [map_mul], by simp, fun z ↦ ?_, fun z ↦ by simp, fun z ↦ ?_,
    ⟨khovanovHandleOp_comp_self R, barNatanHandleOp_lee_comp_self R⟩⟩
  · have hlin : (QuadraticAlgebra.barNatanCoalgEquivDualNumber (R := R)).toLinearMap =
        (QuadraticAlgebra.algEquivDualNumber (R := R)).toLinearMap := by ext w <;> simp
    rw [hlin, QuadraticAlgebra.barNatanCoalgEquivDualNumber_apply,
      QuadraticAlgebra.map_algEquivDualNumber_barNatanComul z]
  · rw [← QuadraticAlgebra.re_smul_add_im_smul z]
    simp only [map_add, map_smul, barNatanHandleOp_one, barNatanHandleOp_omega, map_sub,
      khovanovHandleOp_eps, mul_zero, zero_smul, zero_add,
      QuadraticAlgebra.barNatanCoalgEquivDualNumber_apply,
      QuadraticAlgebra.algEquivDualNumber_omega]
    simp [two_smul]

/-- Both `R[ε]` and the Bar-Natan `(0, 0)` coalgebra satisfy `Coalgebra.IsFrobenius`. -/
theorem khovanovFrobenius_isFrobenius (R : Type u) [CommRing R] :
    Coalgebra.IsFrobenius R R[ε] ∧
      @Coalgebra.IsFrobenius R (QuadraticAlgebra R 0 0) _ _ _ _ _
        (QuadraticAlgebra.barNatanCoalgebra 0 0).toCoalgebraStruct :=
  ⟨TauCeti.Khovanov.isFrobenius R, QuadraticAlgebra.barNatanIsFrobenius 0 0⟩

/-- Compatibility of `QuadraticAlgebra.barNatanCoalgEquivDualNumber` with scalar base change
`TauCeti.Khovanov.baseChangeCoalgEquiv`. -/
theorem barNatanCoalgEquivDualNumber_baseChange (R : Type u) (S : Type v) [CommRing R]
    [CommRing S] [Algebra R S] (s : S) (z : QuadraticAlgebra R 0 0) :
    TauCeti.Khovanov.baseChangeCoalgEquiv R S
        (s ⊗ₜ[R] QuadraticAlgebra.barNatanCoalgEquivDualNumber z) =
      s • QuadraticAlgebra.barNatanCoalgEquivDualNumber
        (⟨algebraMap R S z.re, algebraMap R S z.im⟩ : QuadraticAlgebra S 0 0) := by
  rw [TauCeti.Khovanov.coe_baseChangeCoalgEquiv]
  ext <;> simp [TauCeti.dualNumberAlgebraTensorAlgEquiv_tmul_fst,
    TauCeti.dualNumberAlgebraTensorAlgEquiv_tmul_snd]

private theorem khovanovHandleOp_eq_smul_eps {A : Type*} [CommRing A] (y : A[ε]) :
    khovanovHandleOp A y = (2 * y.fst) • (ε : A[ε]) := by
  have hy : y = y.fst • (1 : A[ε]) + y.snd • (ε : A[ε]) := by ext <;> simp
  conv_lhs => rw [hy]
  rw [map_add, map_smul, map_smul, khovanovHandleOp_one, khovanovHandleOp_eps, smul_zero,
    add_zero, smul_smul, mul_comm y.fst 2]

/-- `TauCeti.Khovanov.baseChangeCoalgEquiv` intertwines `(khovanovHandleOp R).baseChange S`
with `khovanovHandleOp S`. -/
theorem baseChangeCoalgEquiv_comp_khovanovHandleOp (R : Type u) (S : Type v) [CommRing R]
    [CommRing S] [Algebra R S] :
    (TauCeti.Khovanov.baseChangeCoalgEquiv R S).toLinearMap ∘ₗ
        (khovanovHandleOp R).baseChange S =
      khovanovHandleOp S ∘ₗ (TauCeti.Khovanov.baseChangeCoalgEquiv R S).toLinearMap := by
  refine LinearMap.ext fun t ↦ ?_
  induction t using TensorProduct.inductionOn with
  | tmul s x =>
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
    change (TauCeti.Khovanov.baseChangeCoalgEquiv R S) (s ⊗ₜ[R] khovanovHandleOp R x) =
      khovanovHandleOp S ((TauCeti.Khovanov.baseChangeCoalgEquiv R S) (s ⊗ₜ[R] x))
    rw [TauCeti.Khovanov.coe_baseChangeCoalgEquiv, khovanovHandleOp_eq_smul_eps x,
      khovanovHandleOp_eq_smul_eps]
    ext
    · rw [TauCeti.dualNumberAlgebraTensorAlgEquiv_tmul_fst]; simp
    · rw [TauCeti.dualNumberAlgebraTensorAlgEquiv_tmul_snd]
      simp [TauCeti.dualNumberAlgebraTensorAlgEquiv_tmul_fst, map_ofNat]; ring
  | add x y hx hy => simp only [LinearMap.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

/-- **Lee vs. Khovanov algebra-isomorphism dichotomy**: `R[ε]` is non-isomorphic to the Lee
algebra `QuadraticAlgebra R 1 0` over `ℚ` and `ℤ`, whereas over `ZMod 2` they are isomorphic. -/
theorem lee_vs_khovanov_algEquiv_dichotomy :
    IsEmpty (ℚ[ε] ≃ₐ[ℚ] QuadraticAlgebra ℚ 1 0) ∧
    IsEmpty (ℤ[ε] ≃ₐ[ℤ] QuadraticAlgebra ℤ 1 0) ∧
    Nonempty ((ZMod 2)[ε] ≃ₐ[ZMod 2] QuadraticAlgebra (ZMod 2) 1 0) :=
  ⟨QuadraticAlgebra.isEmpty_algEquiv_dualNumber_rat_lee,
    QuadraticAlgebra.isEmpty_algEquiv_dualNumber_int_lee,
    QuadraticAlgebra.nonempty_algEquiv_dualNumber_zmod_two_lee⟩

/-- **Frobenius trace pairing, conjugation, and characteristic-`2` split equivalence**:
the Bar-Natan pairing on `QuadraticAlgebra R 0 0` agrees with the Khovanov trace pairing on
`R[ε]`, conjugation `star` corresponds to `ε ↦ -ε` and is involutive, any ring with `2 = 0`
admits `R[ε] ≃ₐ[R] QuadraticAlgebra R 1 0`, and over a field `K` the counit kernel is a
coideal (`(mkQ ⊗ mkQ) ∘ Δ = 0` on `ker ε`). -/
theorem khovanovFrobenius_tracePairing_and_conjugation (R : Type u) [CommRing R] (a b : R) :
    (∀ x y : QuadraticAlgebra R 0 0,
      Coalgebra.counit (R := R)
          (QuadraticAlgebra.barNatanCoalgEquivDualNumber x *
            QuadraticAlgebra.barNatanCoalgEquivDualNumber y) =
        QuadraticAlgebra.barNatanPairing 0 0 x y) ∧
    (∃ e : R[ε] ≃ₐ[R] R[ε], e ε = -ε ∧
      ∀ z : QuadraticAlgebra R 0 0,
        e (QuadraticAlgebra.barNatanCoalgEquivDualNumber z) =
          QuadraticAlgebra.barNatanCoalgEquivDualNumber (star z)) ∧
    ((QuadraticAlgebra.starAlgEquiv :
        QuadraticAlgebra R a b ≃ₐ[R] QuadraticAlgebra R a b).symm =
      QuadraticAlgebra.starAlgEquiv) ∧
    ((2 : R) = 0 → Nonempty (R[ε] ≃ₐ[R] QuadraticAlgebra R 1 0)) ∧
    (∀ {K : Type v} [Field K] (x : K[ε]),
      x ∈ LinearMap.ker (Coalgebra.counit (R := K) (A := K[ε])) →
        TensorProduct.map
          (LinearMap.ker (Coalgebra.counit (R := K) (A := K[ε]))).mkQ
          (LinearMap.ker (Coalgebra.counit (R := K) (A := K[ε]))).mkQ
          (Coalgebra.comul (R := K) x) = 0) := by
  refine ⟨fun x y ↦ ?_, ?_, QuadraticAlgebra.starAlgEquiv_symm,
    fun h2 ↦ ⟨(SplitComplex.algEquivDualNumberOfTwoEqZero h2).symm⟩,
    fun _ hx ↦ Submodule.IsCoideal.map_mkQ_comul_eq_zero hx⟩
  · rw [QuadraticAlgebra.barNatanCoalgEquivDualNumber_apply,
      QuadraticAlgebra.barNatanCoalgEquivDualNumber_apply, ← map_mul,
      QuadraticAlgebra.khovanov_counit_algEquivDualNumber,
      QuadraticAlgebra.barNatanPairing_apply]
  · refine ⟨DualNumber.conjAlgEquiv R R,
      by ext <;> simp [DualNumber.conjAlgEquiv_apply, DualNumber.conj_def],
      fun z ↦ by ext <;> simp [DualNumber.conjAlgEquiv_apply, DualNumber.conj_def]⟩

/-- **Discriminant norm nonnegativity, squareness, and quotient compatibility**:
nonpositive discriminant `b² + 4a ≤ 0` forces `0 ≤ QuadraticAlgebra.norm z`, every element of
`QuadraticAlgebra K (-1) 0` is a square over a field where nonnegative elements are squares, and
scalar-ideal quotients commute with forming `QuadraticAlgebra`. -/
theorem barNatanQuadratic_discriminant_norm_and_quotient :
    (∀ {S : Type v} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S] {a b : S},
      b ^ 2 + 4 * a ≤ 0 → ∀ z : QuadraticAlgebra S a b,
        0 ≤ QuadraticAlgebra.norm z) ∧
    (∀ {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (∀ {a : K}, 0 ≤ a → IsSquare a) →
        ∀ z : QuadraticAlgebra K (-1) 0, IsSquare z) ∧
    (∀ {S : Type v} [CommRing S] (I : Ideal S) (a b : S),
      Nonempty
        ((QuadraticAlgebra S a b ⧸ I.map (algebraMap S (QuadraticAlgebra S a b))) ≃ₐ[S]
          QuadraticAlgebra (S ⧸ I) (Ideal.Quotient.mk I a) (Ideal.Quotient.mk I b))) :=
  ⟨fun {_ _ _ _ _ _} h z ↦
      QuadraticAlgebra.norm_nonneg_of_discr_nonpos (by rwa [QuadraticAlgebra.discr_def]) z,
    fun {_ _ _ _} hsq z ↦ QuadraticAlgebra.isSquare_of_forall_nonneg_isSquare z hsq,
    fun I a b ↦ ⟨QuadraticAlgebra.quotientMapIdealEquiv I a b⟩⟩

end HandleOperators

/-! ### 2. Quantum Grading Homogeneity of Frobenius Operations and Cube Edge Maps -/

section QuantumGradingHomogeneity

/-- **Quantum grading degrees of all four Khovanov Frobenius structure maps**:
multiplication and comultiplication have degree `-1`, while unit and counit have degree `+1`. -/
theorem khovanovFrobenius_mult_comult_degree (R : Type u) [CommRing R] :
    TauCeti.LinearMap.IsHomogeneous (LinearMap.mul' R R[ε])
      ((quantumGrading R).tensorProduct (quantumGrading R)).piece
      (quantumGrading R).piece (-1) ∧
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := R[ε]))
      (quantumGrading R).piece
      ((quantumGrading R).tensorProduct (quantumGrading R)).piece (-1) ∧
    TauCeti.LinearMap.IsHomogeneous (Algebra.linearMap R R[ε])
      (trivialGrading R R) (quantumGrading R).piece 1 ∧
    TauCeti.LinearMap.IsHomogeneous (Coalgebra.counit (R := R) (A := R[ε]))
      (quantumGrading R).piece (trivialGrading R R) 1 :=
  ⟨TauCeti.Khovanov.isHomogeneous_mul', TauCeti.Khovanov.isHomogeneous_comul,
    TauCeti.Khovanov.isHomogeneous_algebraLinearMap, TauCeti.Khovanov.isHomogeneous_counit⟩

/-- `khovanovHandleOp R` is homogeneous of quantum degree `-2`. -/
theorem isHomogeneous_khovanovHandleOp (R : Type u) [CommRing R] :
    TauCeti.LinearMap.IsHomogeneous (khovanovHandleOp R)
      (quantumGrading R).piece (quantumGrading R).piece (-2) := by
  rw [khovanovHandleOp_def]
  have h := (TauCeti.Khovanov.isHomogeneous_mul' (R := R)).comp
    (TauCeti.Khovanov.isHomogeneous_comul (R := R))
  simpa only [show (-1 : ℤ) + (-1 : ℤ) = -2 by norm_num] using h

/-- Explicit generator table for `TauCeti.Khovanov.quantumMul` on `quantumOne` and `quantumX`. -/
theorem quantumMul_generators (R : Type u) [CommRing R] :
    (quantumMul R 2 (quantumTensor R (by norm_num) (quantumOne R) (quantumOne R)) :
        (quantumGrading R).piece 1).val = (1 : R[ε]) ∧
    (quantumMul R 0 (quantumTensor R (by norm_num) (quantumOne R) (quantumX R)) :
        (quantumGrading R).piece (-1)).val = (ε : R[ε]) ∧
    (quantumMul R 0 (quantumTensor R (by norm_num) (quantumX R) (quantumOne R)) :
        (quantumGrading R).piece (-1)).val = (ε : R[ε]) ∧
    quantumMul R (-2) (quantumTensor R (by norm_num) (quantumX R) (quantumX R)) = 0 :=
  ⟨by simp, by simp, by simp, Subtype.ext (by simp [eps_mul_eps])⟩

/-- Explicit generator formulas for `TauCeti.Khovanov.quantumComul`. -/
theorem quantumComul_generators (R : Type u) [CommRing R] :
    quantumComul R 1 (quantumOne R) =
      quantumTensor R (by norm_num) (quantumOne R) (quantumX R) +
        quantumTensor R (by norm_num) (quantumX R) (quantumOne R) ∧
    quantumComul R (-1) (quantumX R) =
      quantumTensor R (by norm_num) (quantumX R) (quantumX R) ∧
    (∀ p : ℤ, p ≠ 1 → p ≠ -1 → quantumComul R p = 0) :=
  ⟨quantumComul_quantumOne R, quantumComul_quantumX R,
    fun _ hp hm ↦ quantumComul_eq_zero R hp hm⟩

/-- Explicit generator formulas for `TauCeti.Khovanov.quantumUnit` and
`TauCeti.Khovanov.quantumCounit`. -/
theorem quantumUnit_counit_generators (R : Type u) [CommRing R] :
    quantumUnit R 0 (quantumScalar R (1 : R)) = quantumOne R ∧
    quantumCounit R (-1) (quantumX R) = quantumScalar R (1 : R) ∧
    quantumCounit R 1 (quantumOne R) = 0 :=
  ⟨quantumUnit_quantumScalar_one R, quantumCounit_quantumX R,
    by rw [quantumCounit_eq_zero R (by norm_num)]; rfl⟩

/-- Every saddle edge map `D.resolutionEdgeMap` has quantum degree `-1`, matching the vertex
quantum shift `j - #S` in `D.resolutionCube hD R j`. -/
theorem resolutionCube_edge_quantumGrading {n : ℕ} (D : PDCode n) (hD : D.IsPlanar)
    (R : Type u) [CommRing R] (j : ℤ) :
    (∀ {s t : Fin n → Bool} {c : Fin n} (hst : ∀ k, k ≠ c → s k = t k) (hc : s c ≠ t c)
      (h : #(D.circlesAt s c) = 2 ∨ #(D.circlesAt t c) = 2),
      TauCeti.LinearMap.IsHomogeneous (D.resolutionEdgeMap hst hc h R)
        (circleQuantumGrading R (D.ResolvedCircle s)).piece
        (circleQuantumGrading R (D.ResolvedCircle t)).piece (-1)) ∧
    (∀ S : Finset (Fin n),
      (D.resolutionCube hD R j).obj S =
        ModuleCat.of R
          ((circleQuantumGrading R (D.ResolvedCircle (PDCode.cubeState S))).piece
            (j - #S))) ∧
    (∀ {S : Finset (Fin n)} {a : Fin n} (ha : a ∉ S),
      (D.resolutionCube hD R j).map (homOfLE (subset_insert a S)) ≫
          D.resolutionCubeι hD R j (insert a S) =
        D.resolutionCubeι hD R j S ≫
          ModuleCat.ofHom
            (D.resolutionEdgeMap
              (PDCode.cubeState_eq_of_covBy (Finset.covBy_insert ha) ha (mem_insert_self a S))
              (PDCode.cubeState_ne_of_notMem_of_mem ha (mem_insert_self a S))
              (hD.card_circlesAt_eq_two_or_card_circlesAt_eq_two
                (PDCode.cubeState_eq_of_covBy (Finset.covBy_insert ha) ha (mem_insert_self a S))
                (PDCode.cubeState_ne_of_notMem_of_mem ha (mem_insert_self a S)))
              R)) :=
  ⟨fun hst hc h ↦ D.isHomogeneous_resolutionEdgeMap hst hc h R,
    fun S ↦ D.resolutionCube_obj hD R j S,
    fun ha ↦ D.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι hD R j ha⟩

/-- Disjoint-union tensor splitting preserves the `circleQuantumGrading` with degree `0`. -/
theorem disjointUnionCircleTensorEquiv_quantum_degree_zero {n m : ℕ} (D : PDCode n)
    (E : PDCode m) (s : Fin (n + m) → Bool) (R : Type u) [CommRing R] :
    TauCeti.LinearMap.IsHomogeneous (D.disjointUnionCircleTensorEquiv E s R).toLinearMap
      (circleQuantumGrading R ((D.disjointUnion E).ResolvedCircle s)).piece
      ((circleQuantumGrading R (D.ResolvedCircle (s ∘ Fin.castAdd m))).tensorProduct
        (circleQuantumGrading R (E.ResolvedCircle (s ∘ Fin.natAdd n)))).piece 0 :=
  D.isHomogeneous_disjointUnionCircleTensorEquiv E s R

/-- **Dual-number grading, Koszul twist, direct-sum internal grading, and homogeneous basis**:
`R[ε]` carries a `ℕ`-graded algebra structure, the Koszul twist automorphism fixes `1` and sends
`ε ↦ -ε`, indexed families of `InternalGrading` pieces induce an internal grading on their direct
sum, and finitely generated torsion-free `ℤ`-graded `k[X]`-modules admit homogeneous bases. -/
theorem dualNumber_unitGrading_and_koszulTwist (R : Type u) [CommRing R] :
    (∃ 𝒜 : ℕ → Submodule R R[ε],
      Nonempty (GradedAlgebra 𝒜) ∧ (1 : R[ε]) ∈ 𝒜 0 ∧ (ε : R[ε]) ∈ 𝒜 1) ∧
    (∃ φ : R[ε] ≃ₐ[R] R[ε], φ 1 = 1 ∧ φ ε = -ε) ∧
    (∀ {ι : Type*} {M : ι → Type*} [∀ i : ι, AddCommMonoid (M i)] [∀ i : ι, Module R (M i)]
      (G : ∀ i, TauCeti.InternalGrading R (M i) ℤ),
      ∃ ℳ : ℤ → Submodule R (DirectSum ι M),
        DirectSum.IsInternal ℳ ∧ ∀ p x, x ∈ ℳ p ↔ ∀ i, x i ∈ (G i).piece p) ∧
    (∀ {k : Type u} [Field k] {M : Type v} [AddCommGroup M] [Module k M]
      [Module (Polynomial k) M] [IsScalarTower k (Polynomial k) M]
      [Module.Finite (Polynomial k) M] [Module.IsTorsionFree (Polynomial k) M]
      (G : TauCeti.InternalGrading k M ℤ) {d : ℕ},
      d ≠ 0 →
      (∀ ⦃p : ℤ⦄ ⦃x : M⦄, x ∈ G.piece p → (Polynomial.X : Polynomial k) • x ∈ G.piece (p - d)) →
      ∃ (ι : Type v) (b : Module.Basis ι (Polynomial k) M) (deg : ι → ℤ),
        ∀ i, b i ∈ G.piece (deg i)) := by
  refine ⟨⟨DualNumber.unitGrade R, ⟨DualNumber.unitGradedAlgebra R⟩,
      by rw [DualNumber.mem_unitGrade_zero]; rfl, DualNumber.eps_mem_unitGrade_one R⟩, ?_,
    fun G ↦ ⟨TauCeti.InternalGrading.directSumPiece G,
      TauCeti.InternalGrading.isInternal_directSumPiece G,
      TauCeti.InternalGrading.mem_directSumPiece_iff G⟩,
    fun {k} _ {M} _ _ _ _ _ _ G {d} hd hX ↦
      TauCeti.InternalGrading.exists_homogeneous_basis (G := G) hd hX⟩
  let _ : GradedAlgebra (DualNumber.unitIntegerGrade R) := DualNumber.unitIntegerGradedAlgebra R
  refine ⟨TauCeti.InternalGrading.koszulTwistAlgEquiv (DualNumber.unitIntegerGrade R) 1,
    by rw [TauCeti.InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ 1
      SetLike.GradedOne.one_mem]; simp,
    by rw [TauCeti.InternalGrading.koszulTwistAlgEquiv_apply_of_mem _ 1
      (DualNumber.eps_mem_unitIntegerGrade_one R)]; simp⟩

end QuantumGradingHomogeneity

/-! ### 3. Cube-Face Commutativity, Koszul Signs, and `d² = 0` -/

section CubeDifferentials

/-- **Differential square-zero on the normalized Khovanov complex**:
`d^{i} ≫ d^{i+1} = 0` in every quantum degree `j`. -/
theorem cubeSmoothing_differential_sq_zero {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (j i : ℤ) :
    (D.khovanovComplex hD R j).d i (i + 1) ≫
      (D.khovanovComplex hD R j).d (i + 1) (i + 2) = 0 :=
  (D.khovanovComplex hD R j).d_comp_d i (i + 1) (i + 2)

/-- General square-zero differential `d i k ≫ d k l = 0` on `D.khovanovComplex`. -/
theorem khovanovComplex_d_comp_d {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (j i k l : ℤ) :
    (D.khovanovComplex hD R j).d i k ≫ (D.khovanovComplex hD R j).d k l = 0 :=
  (D.khovanovComplex hD R j).d_comp_d i k l

/-- General square-zero differential `d i k ≫ d k l = 0` on the unnormalized bracket
`D.khovanovBracket`. -/
theorem khovanovBracket_d_comp_d {n : ℕ} (D : PDCode n) (hD : D.IsPlanar) (R : Type u)
    [CommRing R] (j i k l : ℤ) :
    (D.khovanovBracket hD R j).d i k ≫ (D.khovanovBracket hD R j).d k l = 0 :=
  (D.khovanovBracket hD R j).d_comp_d i k l

/-- **Cube-face commutativity**: any two 2-step edge paths around a square face of the
smoothing cube commute. -/
theorem cubeFace_resolutionEdgeMap_comm {n : ℕ} (D : PDCode n) {s t₁ t₂ u : Fin n → Bool}
    {c₁ c₂ : Fin n}
    (hst₁ : ∀ k, k ≠ c₁ → s k = t₁ k) (hc₁ : s c₁ ≠ t₁ c₁)
    (ht₁u : ∀ k, k ≠ c₂ → t₁ k = u k) (hc₁' : t₁ c₂ ≠ u c₂)
    (hst₂ : ∀ k, k ≠ c₂ → s k = t₂ k) (hc₂ : s c₂ ≠ t₂ c₂)
    (ht₂u : ∀ k, k ≠ c₁ → t₂ k = u k) (hc₂' : t₂ c₁ ≠ u c₁)
    (h₁ : #(D.circlesAt s c₁) = 2 ∨ #(D.circlesAt t₁ c₁) = 2)
    (h₁' : #(D.circlesAt t₁ c₂) = 2 ∨ #(D.circlesAt u c₂) = 2)
    (h₂ : #(D.circlesAt s c₂) = 2 ∨ #(D.circlesAt t₂ c₂) = 2)
    (h₂' : #(D.circlesAt t₂ c₁) = 2 ∨ #(D.circlesAt u c₁) = 2)
    (R : Type u) [CommRing R] :
    D.resolutionEdgeMap ht₁u hc₁' h₁' R ∘ₗ D.resolutionEdgeMap hst₁ hc₁ h₁ R =
      D.resolutionEdgeMap ht₂u hc₂' h₂' R ∘ₗ D.resolutionEdgeMap hst₂ hc₂ h₂ R :=
  D.resolutionEdgeMap_comp_resolutionEdgeMap_comm hst₁ hc₁ ht₁u hc₁' hst₂ hc₂ ht₂u hc₂'
    h₁ h₁' h₂ h₂' R

/-- **Koszul-signed vertex expansion** of the normalized Khovanov differential on vertex `S`. -/
theorem khovanovComplex_ι_d_expansion {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (j : ℤ) {i : ℤ}
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD R j S ≫ (D.khovanovComplex hD R j).d i (i + 1) =
      ∑ a : (S.1ᶜ : Finset (Fin n)), ((-1 : ℤ) ^ #{b ∈ S.1 | b < a.1}) •
        (D.toPDCode.resolutionCube hD R
          (j - D.positiveCrossingCount + 2 * D.negativeCrossingCount)).map
          (homOfLE (S.1.subset_insert a.1)) ≫
        D.khovanovComplexι hD R j ⟨insert a.1 S.1, by
          rw [card_insert_of_notMem (mem_compl.1 a.2), Nat.cast_succ, S.2]; ring⟩ :=
  D.ι_khovanovComplex_d hD R j S

/-- Vertexwise `d² = 0` on `D.khovanovComplex hD R j`. -/
theorem khovanovComplex_ι_d_comp_d {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (j i : ℤ)
    (S : {S : Finset (Fin n) // (#S : ℤ) = i + D.negativeCrossingCount}) :
    D.khovanovComplexι hD R j S ≫
      (D.khovanovComplex hD R j).d i (i + 1) ≫
      (D.khovanovComplex hD R j).d (i + 1) (i + 2) = 0 := by
  rw [cubeSmoothing_differential_sq_zero D hD R j i, Limits.comp_zero]

/-- Differential square-zero on the marked reduced Khovanov complex. -/
theorem reducedKhovanovComplex_d_comp_d {n : ℕ} (D : OrientedPDCode n) (p : D.toPDCode.Mark)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (j i k l : ℤ) :
    (D.reducedKhovanovComplex p hD R j).d i k ≫
      (D.reducedKhovanovComplex p hD R j).d k l = 0 :=
  (D.reducedKhovanovComplex p hD R j).d_comp_d i k l

/-- In characteristic `2`, Shumakovitch's `ν`-operator is a cochain map (`d ∘ ν = ν ∘ d`) that
squares to zero (`ν² = 0`). -/
theorem khovanovComplexNu_sq_zero_charTwo {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (h2 : (2 : R) = 0)
    {j j' j'' : ℤ} (hj : j' = j + 2) (hj' : j'' = j' + 2) (i k : ℤ) :
    (D.khovanovComplexNu hD R h2 hj ≫ D.khovanovComplexNu hD R h2 hj' = 0) ∧
    ((D.khovanovComplexNu hD R h2 hj).f i ≫ (D.khovanovComplex hD R j').d i k =
      (D.khovanovComplex hD R j).d i k ≫ (D.khovanovComplexNu hD R h2 hj).f k) :=
  ⟨D.khovanovComplexNu_comp_self hD R h2 hj hj',
    (D.khovanovComplexNu hD R h2 hj).comm i k⟩

/-- **Total Khovanov complex `d² = 0` and biproduct exactness**:
the totalization `(GradedObject.total ℤ _).obj (D.khovanovComplex hD R)` satisfies `d² = 0`, and
biproducts of quantum-graded Khovanov complexes are exact at degree `i` iff both summands are. -/
theorem khovanovTotalComplex_differential_sq_zero {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] (i k l j j' : ℤ) :
    (((GradedObject.total ℤ (CochainComplex (ModuleCat.{u} R) ℤ)).obj
        (D.khovanovComplex hD R)).d i k ≫
      ((GradedObject.total ℤ (CochainComplex (ModuleCat.{u} R) ℤ)).obj
        (D.khovanovComplex hD R)).d k l = 0) ∧
    ((D.khovanovComplex hD R j ⊞ D.khovanovComplex hD R j').ExactAt i ↔
      (D.khovanovComplex hD R j).ExactAt i ∧ (D.khovanovComplex hD R j').ExactAt i) := by
  refine ⟨?_, HomologicalComplex.exactAt_biprod_iff _ _ i⟩
  rw [← D.khovanovTotalComplex_def hD R]
  exact (D.khovanovTotalComplex hD R).d_comp_d i k l

/-- **Khovanov skein rank subadditivity across crossing resolutions on `positiveKink`**:
resolving the crossing of `OrientedPDCode.positiveKink` to its $A$-resolution (`2`-component
crossingless diagram `D_A`) and $B$-resolution (`1`-component crossingless diagram `D_B`) bounds
`dim_K Kh^{i,j}(positiveKink; K)` by the sum of the shifted `D_A` and `D_B` ranks. -/
theorem khovanovHomology_skein_rank_bound
    (hK : OrientedPDCode.positiveKink.toPDCode.IsPlanar) :
    ∃ (D_A D_B : OrientedPDCode 0) (hA : D_A.toPDCode.IsPlanar) (hB : D_B.toPDCode.IsPlanar),
      D_A.crossinglessComponentCount = 2 ∧
      D_B.crossinglessComponentCount = 1 ∧
      ∀ (K : Type u) [Field K] (i j : ℤ),
        Module.finrank K (OrientedPDCode.positiveKink.khovanovHomology hK K i j) ≤
          Module.finrank K (D_A.khovanovHomology hA K i (j - 1)) +
            Module.finrank K (D_B.khovanovHomology hB K (i - 1) (j - 2)) := by
  have hsign : OrientedPDCode.positiveKink.crossingSign 0 = 1 :=
    OrientedPDCode.crossingSign_positiveKink 0
  let D_A := OrientedPDCode.positiveKink.resolveOrientedCrossing 0
  let D_B := OrientedPDCode.unknot true
  have hA : D_A.toPDCode = OrientedPDCode.positiveKink.toPDCode.resolveCrossing 0 true :=
    OrientedPDCode.positiveKink.toPDCode_resolveOrientedCrossing_of_pos 0 hsign
  have hB : D_B.toPDCode = OrientedPDCode.positiveKink.toPDCode.resolveCrossing 0 false := by
    refine PDCode.ext (Equiv.ext (·.elim0)) (Subtype.ext (Equiv.ext (·.elim0))) ?_
      (funext (·.elim0))
    rw [← D_B.card_crossinglessComponents, OrientedPDCode.crossinglessComponents_unknot,
      Multiset.card_singleton, OrientedPDCode.toPDCode_positiveKink]
    exact PDCode.crossinglessComponentCount_resolveCrossing_kink_false.symm
  have hDA_planar : D_A.toPDCode.IsPlanar :=
    OrientedPDCode.positiveKink.isPlanar_resolveOrientedCrossing 0 hK
  have hDB_planar : D_B.toPDCode.IsPlanar :=
    OrientedPDCode.positiveKink.isPlanar_of_toPDCode_eq_resolve 0 false hK hB
  have hcA : D_A.crossinglessComponentCount = 2 := by
    rw [hA, OrientedPDCode.toPDCode_positiveKink,
      PDCode.crossinglessComponentCount_resolveCrossing_kink_true]
  have hcB : D_B.crossinglessComponentCount = 1 := by
    rw [← D_B.card_crossinglessComponents, OrientedPDCode.crossinglessComponents_unknot,
      Multiset.card_singleton]
  refine ⟨D_A, D_B, hDA_planar, hDB_planar, hcA, hcB, fun K _ i j ↦ ?_⟩
  have hle := OrientedPDCode.positiveKink.finrank_khovanovHomology_le_add_skein_ofEq
    0 hK hA hB K i j
  have ha1 := OrientedPDCode.positiveKink.skeinCochainShiftA_resolveOrientedCrossing_of_pos hsign
  have hq1 := OrientedPDCode.positiveKink.skeinQuantumShiftA_resolveOrientedCrossing_of_pos hsign
  have ha2 : OrientedPDCode.positiveKink.skeinCochainShiftB D_B = 0 := by
    rw [OrientedPDCode.positiveKink.skeinCochainShiftB_def D_B]
    simp [D_B, OrientedPDCode.negativeCrossingCount_def]
  have hq2 : OrientedPDCode.positiveKink.skeinQuantumShiftB D_B = -2 := by
    rw [OrientedPDCode.positiveKink.skeinQuantumShiftB_def D_B]
    simp [D_B, OrientedPDCode.positiveCrossingCount_def, OrientedPDCode.negativeCrossingCount_def]
  rw [ha1, hq1, ha2, hq2, add_zero, add_zero, ← sub_eq_add_neg, ← sub_eq_add_neg] at hle
  exact hle

end CubeDifferentials

/-! ### 4. Unnormalized Jones Polynomial, Graded Euler Bridge, and Witnesses -/

section UnnormalizedJonesAndEuler

/-- The **unnormalized Jones polynomial** of an oriented PD-code `D`, defined directly from
`D.jonesPolynomial` (evaluating `t^(1/2) ↦ -q` and multiplying by the unknot factor `q + q⁻¹`
when nonempty, and `1` on empty diagrams). -/
def unnormalizedJones {n : ℕ} (D : OrientedPDCode n) : ℤ[T;T⁻¹] :=
  if D.toPDCode.componentCount = 0 then 1
  else (T 1 + T (-1)) *
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-LaurentPolynomial.genericUnit ℤ)
      D.jonesPolynomial

/-- Defining equation for `unnormalizedJones`. -/
theorem unnormalizedJones_def {n : ℕ} (D : OrientedPDCode n) :
    unnormalizedJones D =
      if D.toPDCode.componentCount = 0 then 1
      else (T 1 + T (-1)) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-LaurentPolynomial.genericUnit ℤ)
          D.jonesPolynomial := by
  rfl

/-- Evaluation of `unnormalizedJones` when `D.toPDCode.componentCount = 0`. -/
@[simp, grind =]
theorem unnormalizedJones_of_componentCount_eq_zero {n : ℕ} (D : OrientedPDCode n)
    (h : D.toPDCode.componentCount = 0) : unnormalizedJones D = 1 := by
  rw [unnormalizedJones_def]; exact ite_eq_left_iff.mpr fun hne ↦ absurd h hne

/-- Evaluation of `unnormalizedJones` when `0 < D.toPDCode.componentCount`. -/
@[grind =]
theorem unnormalizedJones_of_componentCount_pos {n : ℕ} (D : OrientedPDCode n)
    (h : 0 < D.toPDCode.componentCount) :
    unnormalizedJones D =
      (T 1 + T (-1)) *
        LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-LaurentPolynomial.genericUnit ℤ)
          D.jonesPolynomial := by
  rw [unnormalizedJones_def]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h.ne'

/-- **Universal identity between the unnormalized Jones polynomial and the enhanced state sum**,
holding for every `OrientedPDCode n` (including `componentCount = 0`). -/
theorem unnormalizedJones_eq_enhancedStateSum {n : ℕ} (D : OrientedPDCode n) :
    unnormalizedJones D = D.enhancedStateSum := by
  by_cases hpos : 0 < D.toPDCode.componentCount
  · rw [unnormalizedJones_of_componentCount_pos D hpos,
      D.enhancedStateSum_eq_mul_eval₂_jonesPolynomial hpos]
  · have hzero : D.toPDCode.componentCount = 0 := Nat.eq_zero_of_not_pos hpos
    have hn : n = 0 := by by_contra hn0; exact hpos (D.toPDCode.componentCount_pos hn0)
    subst hn
    have hc0 : D.crossinglessComponentCount = 0 := by
      simpa [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero] using hzero
    rw [unnormalizedJones_of_componentCount_eq_zero D hzero,
      D.enhancedStateSum_eq_pow, hc0, pow_zero]

/-- The empty diagram has `unnormalizedJones empty = 1`. -/
@[simp]
theorem unnormalizedJones_empty : unnormalizedJones OrientedPDCode.empty = 1 := by
  rw [unnormalizedJones_eq_enhancedStateSum, OrientedPDCode.enhancedStateSum_empty]

/-- Every crossing-free unknot has `unnormalizedJones (unknot o) = T 1 + T (-1)`. -/
@[simp]
theorem unnormalizedJones_unknot (o : Bool) :
    unnormalizedJones (OrientedPDCode.unknot o) = T 1 + T (-1) := by
  rw [unnormalizedJones_eq_enhancedStateSum, OrientedPDCode.enhancedStateSum_unknot]

/-- Explicit unnormalized Jones polynomial of the right-handed trefoil:
`J_un(T_{2,3}) = q + q³ + q⁵ - q⁹`. -/
@[simp]
theorem unnormalizedJones_rightHandedTrefoil :
    unnormalizedJones rightHandedTrefoilPDCode = T 1 + T 3 + T 5 - T 9 := by
  rw [unnormalizedJones_eq_enhancedStateSum, enhancedStateSum_rightHandedTrefoilPDCode]

private theorem eval₂_neg_genericUnit_T_odd {k : ℤ} (hk : Odd k) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-LaurentPolynomial.genericUnit ℤ)
      (T k : ℤ[T;T⁻¹]) = -T k := by
  rw [eval₂_T, hk.neg_zpow, Units.val_neg, genericUnit_zpow_val]

/-- Adjoining a crossing-free circle multiplies `unnormalizedJones` by `q + q⁻¹`. -/
@[simp]
theorem unnormalizedJones_adjoinCircle {n : ℕ} (D : OrientedPDCode n) (o : Bool) :
    unnormalizedJones (D.adjoinCircle o) = (T 1 + T (-1)) * unnormalizedJones D := by
  by_cases hpos : 0 < D.toPDCode.componentCount
  · have hpos' : 0 < (D.adjoinCircle o).toPDCode.componentCount := by
      rw [OrientedPDCode.toPDCode_adjoinCircle, PDCode.componentCount_adjoinCircle]; omega
    rw [unnormalizedJones_of_componentCount_pos _ hpos',
      unnormalizedJones_of_componentCount_pos D hpos,
      OrientedPDCode.jonesPolynomial_adjoinCircle D o hpos, map_mul, map_neg, map_add,
      eval₂_neg_genericUnit_T_odd (by decide : Odd (1 : ℤ)),
      eval₂_neg_genericUnit_T_odd (by decide : Odd (-1 : ℤ))]
    ring
  · have hzero : D.toPDCode.componentCount = 0 := Nat.eq_zero_of_not_pos hpos
    have hn : n = 0 := by by_contra hn0; exact hpos (D.toPDCode.componentCount_pos hn0)
    subst hn
    have hc0 : D.crossinglessComponentCount = 0 := by
      simpa [PDCode.componentCount_eq, PDCode.crossingComponentCount_eq_zero] using hzero
    have hm0 : D.crossinglessComponents = 0 := by
      rwa [← Multiset.card_eq_zero, OrientedPDCode.card_crossinglessComponents]
    have hpos' : 0 < (D.adjoinCircle o).toPDCode.componentCount := by
      rw [OrientedPDCode.toPDCode_adjoinCircle, PDCode.componentCount_adjoinCircle]; omega
    have hc1 : (D.adjoinCircle o).crossinglessComponentCount = 1 := by
      simp [← OrientedPDCode.card_crossinglessComponents, hm0]
    rw [unnormalizedJones_of_componentCount_pos _ hpos',
      unnormalizedJones_of_componentCount_eq_zero D hzero,
      OrientedPDCode.jonesPolynomial_eq_pow, hc1, Nat.sub_self, pow_zero, map_one, mul_one]

/-- `unnormalizedJones` is multiplicative on arbitrary disjoint unions. -/
@[simp]
theorem unnormalizedJones_disjointUnion {n m : ℕ} (D : OrientedPDCode n)
    (E : OrientedPDCode m) :
    unnormalizedJones (D.disjointUnion E) = unnormalizedJones D * unnormalizedJones E := by
  by_cases hD : 0 < D.toPDCode.componentCount
  · by_cases hE : 0 < E.toPDCode.componentCount
    · have hDE : 0 < (D.disjointUnion E).toPDCode.componentCount := by
        rw [OrientedPDCode.toPDCode_disjointUnion, PDCode.componentCount_disjointUnion]; omega
      rw [unnormalizedJones_of_componentCount_pos _ hDE,
        unnormalizedJones_of_componentCount_pos D hD,
        unnormalizedJones_of_componentCount_pos E hE,
        _root_.KnotTheory.OrientedPDCode.jonesPolynomial_disjointUnion hD hE,
        map_mul, map_mul, map_neg, map_add,
        eval₂_neg_genericUnit_T_odd (by decide : Odd (1 : ℤ)),
        eval₂_neg_genericUnit_T_odd (by decide : Odd (-1 : ℤ))]
      ring
    · have hE0 : E.toPDCode.componentCount = 0 := Nat.eq_zero_of_not_pos hE
      have hDE : 0 < (D.disjointUnion E).toPDCode.componentCount := by
        rw [OrientedPDCode.toPDCode_disjointUnion, PDCode.componentCount_disjointUnion]; omega
      have hj :=
        KnotTheory.OrientedPDCode.jonesPolynomial_disjointUnion_of_componentCount_eq_zero_right
          D hE0
      rw [unnormalizedJones_of_componentCount_eq_zero E hE0, mul_one,
        unnormalizedJones_of_componentCount_pos _ hDE,
        unnormalizedJones_of_componentCount_pos D hD, hj]
  · have hD0 : D.toPDCode.componentCount = 0 := Nat.eq_zero_of_not_pos hD
    have hj :=
      KnotTheory.OrientedPDCode.jonesPolynomial_disjointUnion_of_componentCount_eq_zero_left E hD0
    rw [unnormalizedJones_of_componentCount_eq_zero D hD0, one_mul, unnormalizedJones_def,
      unnormalizedJones_def, OrientedPDCode.toPDCode_disjointUnion,
      PDCode.componentCount_disjointUnion, hD0, zero_add, hj]

/-- Mirror reflection applies `LaurentPolynomial.invert` (`q ↦ q⁻¹`) to `unnormalizedJones`. -/
@[simp]
theorem unnormalizedJones_mirror {n : ℕ} (D : OrientedPDCode n) :
    unnormalizedJones D.mirror = LaurentPolynomial.invert (unnormalizedJones D) := by
  rw [unnormalizedJones_eq_enhancedStateSum, unnormalizedJones_eq_enhancedStateSum,
    OrientedPDCode.enhancedStateSum_mirror]

/-- Reversing all link orientations preserves `unnormalizedJones`. -/
@[simp]
theorem unnormalizedJones_reverse {n : ℕ} (D : OrientedPDCode n) :
    unnormalizedJones D.reverse = unnormalizedJones D := by
  rw [unnormalizedJones_def, unnormalizedJones_def, OrientedPDCode.reverse_toPDCode,
    OrientedPDCode.jonesPolynomial_reverse]

/-- **Reidemeister invariance of `unnormalizedJones`**. -/
theorem unnormalizedJones_reidemeisterEquiv {n m : ℕ} {D : OrientedPDCode n}
    {D' : OrientedPDCode m} (h : D.ReidemeisterEquiv D') :
    unnormalizedJones D = unnormalizedJones D' := by
  rw [unnormalizedJones_def, unnormalizedJones_def, h.componentCount_eq, h.jonesPolynomial_eq]

/-- **Congruence of `unnormalizedJones` under disjoint unions and mirror symmetry**. -/
theorem unnormalizedJones_disjointUnion_and_mirror_reidemeisterEquiv {n₁ n₂ m₁ m₂ : ℕ}
    {D₁ : OrientedPDCode n₁} {D₂ : OrientedPDCode n₂} {E₁ : OrientedPDCode m₁}
    {E₂ : OrientedPDCode m₂} (hD : D₁.ReidemeisterEquiv D₂) (hE : E₁.ReidemeisterEquiv E₂) :
    unnormalizedJones (D₁.disjointUnion E₁) = unnormalizedJones (D₂.disjointUnion E₂) ∧
    unnormalizedJones D₁.mirror = unnormalizedJones D₂.mirror :=
  ⟨unnormalizedJones_reidemeisterEquiv
      (_root_.KnotTheory.OrientedPDCode.ReidemeisterEquiv.disjointUnion hD hE),
    unnormalizedJones_reidemeisterEquiv hD.mirror⟩

private theorem perfectMatching_conj_zpow {α : Type*} {τ e : Equiv.Perm α}
    (hτ : IsPerfectMatching τ) (he : IsPerfectMatching e) (k : ℤ) :
    τ * (τ * e) ^ k * τ = (τ * e) ^ (-k) := by
  obtain ⟨hτ2, _⟩ := isPerfectMatching_iff.mp hτ
  obtain ⟨he2, _⟩ := isPerfectMatching_iff.mp he
  have hτ_sq : τ * τ = 1 := Equiv.ext hτ2
  have he_sq : e * e = 1 := Equiv.ext he2
  have hτ_inv : τ⁻¹ = τ := (eq_inv_of_mul_eq_one_left hτ_sq).symm
  have he_inv : e⁻¹ = e := (eq_inv_of_mul_eq_one_left he_sq).symm
  have h1 : τ * (τ * e) * τ = (τ * e)⁻¹ := by
    rw [mul_inv_rev, hτ_inv, he_inv, ← mul_assoc, hτ_sq, one_mul]
  have hc : (τ * (τ * e) * τ⁻¹) ^ k = τ * (τ * e) ^ k * τ⁻¹ := conj_zpow
  calc τ * (τ * e) ^ k * τ = (τ * (τ * e) * τ) ^ k := by simpa [hτ_inv] using hc.symm
    _ = ((τ * e)⁻¹) ^ k := by rw [h1]
    _ = (τ * e) ^ (-k) := by rw [inv_zpow, zpow_neg]

private theorem not_sameCycle_mul_perfectMatching {α : Type*} {τ e : Equiv.Perm α}
    (hτ : IsPerfectMatching τ) (he : IsPerfectMatching e) (x : α) :
    ¬ (τ * e).SameCycle x (τ x) := by
  obtain ⟨hτ2, hτne⟩ := isPerfectMatching_iff.mp hτ
  obtain ⟨_, hene⟩ := isPerfectMatching_iff.mp he
  have hconj (k : ℤ) (y : α) : τ (((τ * e) ^ k) y) = ((τ * e) ^ (-k)) (τ y) := by
    simpa [Equiv.Perm.mul_apply, hτ2] using
      Equiv.Perm.ext_iff.mp (perfectMatching_conj_zpow hτ he k) (τ y)
  rintro ⟨k, hk⟩
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine hτne (((τ * e) ^ m) x) ?_
    rw [hconj m x, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add, show -m + (m + m) = m by ring]
  · refine hene (((τ * e) ^ m) x) ?_
    have hstep : e (((τ * e) ^ m) x) = τ (((τ * e) ^ (1 + m)) x) := by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hτ2]
    rw [hstep, hconj (1 + m) x, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add,
      show -(1 + m) + (2 * m + 1) = m by ring]

private theorem orbitCount_crossing_split {α : Type*} [Finite α] [DecidableEq α]
    {τ e : Equiv.Perm α} (hτ : IsPerfectMatching τ) (he : IsPerfectMatching e)
    {x₀ x₁ x₂ x₃ : α} (h01 : x₀ ≠ x₁) (h03 : x₀ ≠ x₃) (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃)
    (hτ0 : τ x₀ = x₂) (hτ1 : τ x₁ = x₃)
    (hevenA : Even (orbitCount ((Equiv.swap x₁ x₂ * Equiv.swap x₀ x₃) * τ * e)))
    (hevenB : Even (orbitCount ((Equiv.swap x₀ x₁ * Equiv.swap x₂ x₃) * τ * e))) :
    (-2 : ℤ) ^ (orbitCount ((Equiv.swap x₁ x₂ * Equiv.swap x₀ x₃) * τ * e) / 2) +
      (-2 : ℤ) ^ (orbitCount ((Equiv.swap x₀ x₁ * Equiv.swap x₂ x₃) * τ * e) / 2) =
      -((-2 : ℤ) ^ (orbitCount (τ * e) / 2)) := by
  let p : Equiv.Perm α := τ * e
  obtain ⟨hτ2, _⟩ := isPerfectMatching_iff.mp hτ
  have hτ2' : τ x₂ = x₀ := by rw [← hτ0, hτ2]
  have hdual (a b : α) : p.SameCycle a b ↔ p.SameCycle (τ a) (τ b) := by
    have hzk := perfectMatching_conj_zpow hτ he
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨-k, by simpa [p, Equiv.Perm.mul_apply, hτ2, hk] using
        (Equiv.Perm.ext_iff.mp (hzk k) (τ a)).symm⟩
    · refine ⟨-k, ?_⟩
      have ha : τ ((p ^ k) (τ a)) = (p ^ (-k)) a := by
        simpa [p, Equiv.Perm.mul_apply] using Equiv.Perm.ext_iff.mp (hzk k) a
      rw [← ha, hk, hτ2]
  have h02nc : ¬ p.SameCycle x₀ x₂ := hτ0 ▸ not_sameCycle_mul_perfectMatching hτ he x₀
  have hsame12_iff : p.SameCycle x₁ x₂ ↔ p.SameCycle x₀ x₃ := by
    rw [hdual x₁ x₂, hτ1, hτ2']; exact ⟨Equiv.Perm.SameCycle.symm, Equiv.Perm.SameCycle.symm⟩
  have hsame01_iff : p.SameCycle x₀ x₁ ↔ p.SameCycle x₂ x₃ := by rw [hdual x₀ x₁, hτ0, hτ1]
  have hdisj (u v a b : α) (hua : ¬ p.SameCycle u a) (hva : ¬ p.SameCycle v a) :
      (Equiv.swap u v * p).SameCycle a b ↔ p.SameCycle a b := by
    have hpow (m : ℕ) : ((Equiv.swap u v * p) ^ m) a = (p ^ m) a := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, pow_succ',
          Equiv.Perm.mul_apply]
        have hne (w : α) (hw : ¬ p.SameCycle w a) : p ((p ^ m) a) ≠ w := fun h ↦ by
          have hsc : p.SameCycle a w :=
            ⟨(m + 1 : ℕ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply]; exact h⟩
          exact hw hsc.symm
        exact Equiv.swap_apply_of_ne_of_ne (hne u hua) (hne v hva)
    constructor <;> (intro h; obtain ⟨m, hm⟩ := h.exists_nat_pow_eq)
    · rw [hpow m] at hm; exact ⟨m, by simpa using hm⟩
    · rw [← hpow m] at hm; exact ⟨m, by simpa using hm⟩
  have hmerge (u v a b : α) (huv : ¬ p.SameCycle u v) (ha : p.SameCycle a u)
      (hb : p.SameCycle b v) : (Equiv.swap u v * p).SameCycle a b := by
    have hsc : (Equiv.swap u v * p).SameCycle u v :=
      sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (p.injective.mem_periodicPts v) huv
    exact (hsc.swap_mul_of_sameCycle ha).trans (hsc.trans (hsc.swap_mul_of_sameCycle hb).symm)
  have hAeq : (Equiv.swap x₁ x₂ * Equiv.swap x₀ x₃) * τ * e =
      Equiv.swap x₀ x₃ * (Equiv.swap x₁ x₂ * p) := by
    have hcomm : Equiv.swap x₁ x₂ * Equiv.swap x₀ x₃ = Equiv.swap x₀ x₃ * Equiv.swap x₁ x₂ :=
      Equiv.ext fun y ↦ by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; grind
    rw [hcomm, mul_assoc, mul_assoc]
  have hBeq : (Equiv.swap x₀ x₁ * Equiv.swap x₂ x₃) * τ * e =
      Equiv.swap x₂ x₃ * (Equiv.swap x₀ x₁ * p) := by
    have hcomm : Equiv.swap x₀ x₁ * Equiv.swap x₂ x₃ = Equiv.swap x₂ x₃ * Equiv.swap x₀ x₁ :=
      Equiv.ext fun y ↦ by simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; grind
    rw [hcomm, mul_assoc, mul_assoc]
  rw [hAeq] at hevenA ⊢; rw [hBeq] at hevenB ⊢
  obtain ⟨k, hk⟩ := hτ.even_orbitCount_mul he
  have hk' : orbitCount p = k + k := hk
  obtain ⟨kA, hkA⟩ := hevenA
  obtain ⟨kB, hkB⟩ := hevenB
  have hdiv (m : ℕ) : (m + m) / 2 = m := by omega
  change (-2 : ℤ) ^ (orbitCount (Equiv.swap x₀ x₃ * (Equiv.swap x₁ x₂ * p)) / 2) +
      (-2 : ℤ) ^ (orbitCount (Equiv.swap x₂ x₃ * (Equiv.swap x₀ x₁ * p)) / 2) =
      -((-2 : ℤ) ^ (orbitCount p / 2))
  rw [hk', hkA, hkB, hdiv, hdiv, hdiv]
  by_cases h12c : p.SameCycle x₁ x₂
  · have h03c : p.SameCycle x₀ x₃ := hsame12_iff.mp h12c
    have h01nc : ¬ p.SameCycle x₀ x₁ := fun h ↦ h02nc (h.trans h12c)
    have h1 := orbitCount_swap_mul_of_sameCycle h12 h12c
    have h03' := (hdisj x₁ x₂ x₀ x₃ (fun h ↦ h01nc h.symm) (fun h ↦ h02nc h.symm)).mpr h03c
    have h2 := orbitCount_swap_mul_of_sameCycle h03 h03'
    have h3 := orbitCount_swap_mul_add_one_of_not_sameCycle h01nc
    have h23' := (hmerge x₀ x₁ x₃ x₂ h01nc h03c.symm h12c.symm).symm
    have h4 := orbitCount_swap_mul_of_sameCycle h23 h23'
    rw [show kA = k + 1 by omega, show kB = k by omega, pow_succ]; ring
  · have h03nc : ¬ p.SameCycle x₀ x₃ := fun h ↦ h12c (hsame12_iff.mpr h)
    by_cases h01c : p.SameCycle x₀ x₁
    · have h23c : p.SameCycle x₂ x₃ := hsame01_iff.mp h01c
      have h1 := orbitCount_swap_mul_of_sameCycle h01 h01c
      have h23' := (hdisj x₀ x₁ x₂ x₃ h02nc h12c).mpr h23c
      have h2 := orbitCount_swap_mul_of_sameCycle h23 h23'
      have h3 := orbitCount_swap_mul_add_one_of_not_sameCycle h12c
      have h03' := hmerge x₁ x₂ x₀ x₃ h12c h01c h23c.symm
      have h4 := orbitCount_swap_mul_of_sameCycle h03 h03'
      rw [show kA = k by omega, show kB = k + 1 by omega, pow_succ]; ring
    · have h23nc : ¬ p.SameCycle x₂ x₃ := fun h ↦ h01c (hsame01_iff.mpr h)
      have h1 := orbitCount_swap_mul_add_one_of_not_sameCycle h12c
      have h03' : ¬ (Equiv.swap x₁ x₂ * p).SameCycle x₀ x₃ := by
        rw [hdisj x₁ x₂ x₀ x₃ (fun h ↦ h01c h.symm) (fun h ↦ h02nc h.symm)]; exact h03nc
      have h2 := orbitCount_swap_mul_add_one_of_not_sameCycle h03'
      have h3 := orbitCount_swap_mul_add_one_of_not_sameCycle h01c
      have h23' : ¬ (Equiv.swap x₀ x₁ * p).SameCycle x₂ x₃ := by
        rw [hdisj x₀ x₁ x₂ x₃ h02nc h12c]; exact h23nc
      have h4 := orbitCount_swap_mul_add_one_of_not_sameCycle h23'
      rw [show k = kA + 1 by omega, show kB = kA by omega, pow_succ]; ring

/-- **Universal `-1` evaluation of `unnormalizedJones`**: for every oriented PD-code `D`
(planar or non-planar), evaluating `unnormalizedJones D` at `q = -1` yields `(-2)^c`, where
`c = D.toPDCode.componentCount`. -/
theorem unnormalizedJones_eval_neg_one {n : ℕ} (D : OrientedPDCode n) :
    LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ) (unnormalizedJones D) =
      (-2 : ℤ) ^ D.toPDCode.componentCount := by
  rw [unnormalizedJones_eq_enhancedStateSum, OrientedPDCode.enhancedStateSum_eq_sum, map_sum]
  have hloop : LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ)
      (T 1 + T (-1) : ℤ[T;T⁻¹]) = -2 := by rw [map_add, eval₂_T, eval₂_T]; decide
  have hnegNat (m : ℕ) : ((m : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ m := by
    induction m with
    | zero => rfl
    | succ k ih => rw [Nat.cast_succ, Int.negOnePow_succ, Units.val_neg, ih, pow_succ']; ring
  have hterm (s : Fin n → Bool) :
      LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ)
        ((D.stateCochainDegree s).negOnePow • T (D.stateQuantumShift s) *
          (T 1 + T (-1)) ^ D.toPDCode.stateLoopCount s) =
      (-1 : ℤ) ^ n * (-2 : ℤ) ^ (orbitCount (D.toPDCode.statePerm s) / 2) *
        (-2 : ℤ) ^ D.toPDCode.crossinglessComponentCount := by
    rw [map_mul, map_pow, hloop, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, Int.cast_id,
      eval₂_T, show (((-1 : ℤˣ) ^ D.stateQuantumShift s : ℤˣ) : ℤ) =
          ((D.stateQuantumShift s).negOnePow : ℤ) from rfl,
      ← Units.val_mul, ← Int.negOnePow_add, PDCode.stateLoopCount_def, pow_add]
    have hsum := D.positiveCrossingCount_add_negativeCrossingCount
    have hr : D.stateCochainDegree s + D.stateQuantumShift s =
        (n : ℤ) + 2 * ((#{i | s i = false} : ℤ) - 2 * D.negativeCrossingCount) := by
      rw [OrientedPDCode.stateCochainDegree_def, OrientedPDCode.stateQuantumShift_def]; omega
    rw [hr, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one, hnegNat]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  let mixedTurn (k : ℕ) (f : Fin k → Bool) : Equiv.Perm (Fin (4 * n)) :=
    D.toPDCode.halfEdge.permCongr ((PDCode.crossingSlotEquiv n).permCongr
      (Equiv.prodCongrRight fun i : Fin n ↦
        if hi : i.val < k then PDCode.slotSmoothing (f ⟨i.val, hi⟩)
        else PDCode.oppositeCrossingSlot))
  have hmixed_apply (k : ℕ) (f : Fin k → Bool) (i : Fin n) (sl : Fin 4) :
      mixedTurn k f (D.toPDCode.crossing i sl) =
        D.toPDCode.crossing i (if hi : i.val < k then PDCode.slotSmoothing (f ⟨i.val, hi⟩) sl
          else PDCode.oppositeCrossingSlot sl) := by
    simp only [mixedTurn, PDCode.crossing_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
      Equiv.prodCongrRight_apply]
    split_ifs <;> rfl
  have hsurj (x : Fin (4 * n)) : ∃ i sl, D.toPDCode.crossing i sl = x := by
    obtain ⟨⟨i, sl⟩, rfl⟩ := ((PDCode.crossingSlotEquiv n).trans D.toPDCode.halfEdge).surjective x
    exact ⟨i, sl, PDCode.crossing_apply _ _ _⟩
  have hpm (k : ℕ) (f : Fin k → Bool) : IsPerfectMatching (mixedTurn k f) := by
    rw [isPerfectMatching_iff]
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨i, sl, rfl⟩ := hsurj x
      rw [hmixed_apply, hmixed_apply]; split_ifs
      · rw [PDCode.slotSmoothing_apply_apply]
      · rw [PDCode.oppositeCrossingSlot_apply_oppositeCrossingSlot]
    · obtain ⟨i, sl, rfl⟩ := hsurj x
      rw [hmixed_apply, D.toPDCode.crossing_eq_crossing_iff] at hx
      split_ifs at hx
      · exact PDCode.slotSmoothing_ne _ _ hx.2
      · exact Fin.oppositeCrossingSlot_ne _ hx.2
  have hind : ∀ k : ℕ, (hk : k ≤ n) →
      ∑ f : Fin k → Bool, (-2 : ℤ) ^ (orbitCount (mixedTurn k f * D.toPDCode.edgePair.val) / 2) =
        (-1 : ℤ) ^ k * (-2 : ℤ) ^ D.toPDCode.crossingComponentCount := by
    intro k hk
    induction k with
    | zero =>
      rw [Finset.univ_unique, Finset.sum_singleton, pow_zero, one_mul,
        PDCode.crossingComponentCount_def, PDCode.componentPerm_def]
      refine congrArg (fun σ ↦ (-2 : ℤ) ^ (orbitCount (σ * D.toPDCode.edgePair.val) / 2)) ?_
      refine Equiv.ext fun x ↦ ?_
      obtain ⟨i, sl, rfl⟩ := hsurj x
      rw [hmixed_apply, PDCode.crossingTurn_def]
      simp [PDCode.crossing_apply]
    | succ k ih =>
      have hsplit : (∑ f : Fin (k + 1) → Bool,
          (-2 : ℤ) ^ (orbitCount (mixedTurn (k + 1) f * D.toPDCode.edgePair.val) / 2)) =
          ∑ f : Fin k → Bool,
            ((-2 : ℤ) ^ (orbitCount (mixedTurn (k + 1) (Fin.snoc f true) *
                D.toPDCode.edgePair.val) / 2) +
             (-2 : ℤ) ^ (orbitCount (mixedTurn (k + 1) (Fin.snoc f false) *
                D.toPDCode.edgePair.val) / 2)) := by
        let eFin : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
          { toFun := fun p ↦ Fin.snoc p.1 p.2
            invFun := fun f ↦ (Fin.init f, f (Fin.last k))
            left_inv := fun ⟨f, b⟩ ↦ by ext i <;> simp [Fin.init_snoc, Fin.snoc_last]
            right_inv := fun f ↦ Fin.snoc_init_self f }
        rw [← Fintype.sum_equiv eFin (fun p ↦ (-2 : ℤ) ^
            (orbitCount (mixedTurn (k + 1) (Fin.snoc p.1 p.2) * D.toPDCode.edgePair.val) / 2))
            _ (fun _ ↦ rfl), Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun f _ ↦ Fintype.sum_bool _
      rw [hsplit]
      have hstep (f : Fin k → Bool) :
          (-2 : ℤ) ^ (orbitCount (mixedTurn (k + 1) (Fin.snoc f true) *
              D.toPDCode.edgePair.val) / 2) +
          (-2 : ℤ) ^ (orbitCount (mixedTurn (k + 1) (Fin.snoc f false) *
              D.toPDCode.edgePair.val) / 2) =
          -((-2 : ℤ) ^ (orbitCount (mixedTurn k f * D.toPDCode.edgePair.val) / 2)) := by
        let c : Fin n := ⟨k, hk⟩
        have hstep_eq (b : Bool) (a₁ a₂ b₁ b₂ : Fin 4)
            (hσ_c : ∀ sl : Fin 4,
              (Equiv.swap (D.toPDCode.crossing c a₁) (D.toPDCode.crossing c a₂) *
                Equiv.swap (D.toPDCode.crossing c b₁) (D.toPDCode.crossing c b₂))
                (D.toPDCode.crossing c (PDCode.oppositeCrossingSlot sl)) =
                D.toPDCode.crossing c (PDCode.slotSmoothing b sl)) :
            mixedTurn (k + 1) (Fin.snoc f b) =
              (Equiv.swap (D.toPDCode.crossing c a₁) (D.toPDCode.crossing c a₂) *
                Equiv.swap (D.toPDCode.crossing c b₁) (D.toPDCode.crossing c b₂)) *
              mixedTurn k f := by
          refine Equiv.ext fun h ↦ ?_
          obtain ⟨i, sl, rfl⟩ := hsurj h
          rw [Equiv.Perm.mul_apply, hmixed_apply, hmixed_apply]
          by_cases hic : i = c
          · subst hic
            simp only [c, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceDIte]
            rw [show (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k from Fin.ext rfl,
              Fin.snoc_last, hσ_c]
          · have hne_c (s₁ s₂ : Fin 4) : D.toPDCode.crossing i s₁ ≠ D.toPDCode.crossing c s₂ :=
              fun heq ↦ hic (D.toPDCode.crossing_eq_crossing_iff.mp heq).1
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (hne_c _ _) (hne_c _ _),
              Equiv.swap_apply_of_ne_of_ne (hne_c _ _) (hne_c _ _)]
            have hne_val : i.val ≠ k := fun h ↦ hic (Fin.ext h)
            by_cases hi : i.val < k
            · have hi' : i.val < k + 1 := Nat.lt_succ_of_lt hi
              simp only [hi, hi', ↓reduceDIte]
              rw [show (⟨i.val, hi'⟩ : Fin (k + 1)) = (⟨i.val, hi⟩ : Fin k).castSucc from rfl,
                Fin.snoc_castSucc]
            · simp only [hi, show ¬ i.val < k + 1 by omega, ↓reduceDIte]
        have hT : mixedTurn (k + 1) (Fin.snoc f true) =
            (Equiv.swap (D.toPDCode.crossing c 1) (D.toPDCode.crossing c 2) *
              Equiv.swap (D.toPDCode.crossing c 0) (D.toPDCode.crossing c 3)) * mixedTurn k f :=
          hstep_eq true 1 2 0 3 fun sl ↦ by
            rw [Equiv.Perm.mul_apply, PDCode.oppositeCrossingSlot_apply, PDCode.slotSmoothing_true]
            fin_cases sl <;> simp [Equiv.swap_apply_def]
        have hF : mixedTurn (k + 1) (Fin.snoc f false) =
            (Equiv.swap (D.toPDCode.crossing c 0) (D.toPDCode.crossing c 1) *
              Equiv.swap (D.toPDCode.crossing c 2) (D.toPDCode.crossing c 3)) * mixedTurn k f :=
          hstep_eq false 0 1 2 3 fun sl ↦ by
            rw [Equiv.Perm.mul_apply, PDCode.oppositeCrossingSlot_apply, PDCode.slotSmoothing_false]
            fin_cases sl <;> simp [Equiv.swap_apply_def]
        rw [hT, hF]
        exact orbitCount_crossing_split (hpm k f) D.toPDCode.edgePair.property
          (fun h ↦ by simpa using (D.toPDCode.crossing_eq_crossing_iff.mp h).2)
          (fun h ↦ by simpa using (D.toPDCode.crossing_eq_crossing_iff.mp h).2)
          (fun h ↦ by simpa using (D.toPDCode.crossing_eq_crossing_iff.mp h).2)
          (fun h ↦ by simpa using (D.toPDCode.crossing_eq_crossing_iff.mp h).2)
          (by rw [hmixed_apply]; simp [c, PDCode.oppositeCrossingSlot_apply])
          (by rw [hmixed_apply]; simp [c, PDCode.oppositeCrossingSlot_apply])
          (hT ▸ (hpm (k + 1) _).even_orbitCount_mul D.toPDCode.edgePair.property)
          (hF ▸ (hpm (k + 1) _).even_orbitCount_mul D.toPDCode.edgePair.property)
      simp_rw [hstep, Finset.sum_neg_distrib, ih (Nat.le_of_succ_le hk)]; ring
  have hmain : ∑ s : Fin n → Bool, (-2 : ℤ) ^ (orbitCount (D.toPDCode.statePerm s) / 2) =
      (-1 : ℤ) ^ n * (-2 : ℤ) ^ D.toPDCode.crossingComponentCount := by
    have hsm : ∑ s : Fin n → Bool, (-2 : ℤ) ^ (orbitCount (D.toPDCode.statePerm s) / 2) =
        ∑ f : Fin n → Bool,
          (-2 : ℤ) ^ (orbitCount (mixedTurn n f * D.toPDCode.edgePair.val) / 2) := by
      refine Fintype.sum_equiv (D.toPDCode.smoothingChoice_involutive.toPerm) _ _ fun s ↦ ?_
      congr 3; rw [PDCode.statePerm_def]; congr 1
      refine Equiv.ext fun x ↦ ?_
      obtain ⟨i, sl, rfl⟩ := hsurj x
      rw [Function.Involutive.coe_toPerm, hmixed_apply, PDCode.smoothingTurn_def]
      simp [PDCode.crossing_apply, i.isLt]
    rw [hsm]; exact hind n le_rfl
  rw [hmain, PDCode.componentCount_eq, pow_add]
  have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by rw [← mul_pow]; simp
  calc (-1 : ℤ) ^ n * ((-1 : ℤ) ^ n * (-2 : ℤ) ^ D.toPDCode.crossingComponentCount) *
        (-2 : ℤ) ^ D.toPDCode.crossinglessComponentCount
      = ((-1 : ℤ) ^ n * (-1 : ℤ) ^ n) * ((-2 : ℤ) ^ D.toPDCode.crossingComponentCount *
          (-2 : ℤ) ^ D.toPDCode.crossinglessComponentCount) := by ring
    _ = (-2 : ℤ) ^ D.toPDCode.crossingComponentCount *
          (-2 : ℤ) ^ D.toPDCode.crossinglessComponentCount := by rw [hsq, one_mul]

/-- Explicit unnormalized Jones polynomial of the left-handed trefoil:
`J_un(T_{2,3}^*) = q⁻¹ + q⁻³ + q⁻⁵ - q⁻⁹`. -/
theorem unnormalizedJones_leftHandedTrefoil :
    unnormalizedJones rightHandedTrefoilPDCode.mirror = T (-1) + T (-3) + T (-5) - T (-9) := by
  rw [unnormalizedJones_mirror, unnormalizedJones_rightHandedTrefoil]; simp [map_add, map_sub]

/-- Explicit unnormalized Jones polynomial of the positive Hopf link:
`J_un(hopfLinkCode) = 1 + q² + q⁴ + q⁶`. -/
@[simp]
theorem unnormalizedJones_hopfLink :
    unnormalizedJones hopfLinkCode = 1 + T 2 + T 4 + T 6 := by
  have h01 : hopfLinkCode.crossingSign 0 = 1 ∧ hopfLinkCode.crossingSign 1 = 1 := by
    have hw := writhe_hopfLinkCode
    rw [OrientedPDCode.writhe_def, Fin.sum_univ_two] at hw
    have h0 := hopfLinkCode.crossingSign_eq_one_or_neg_one 0
    have h1 := hopfLinkCode.crossingSign_eq_one_or_neg_one 1
    omega
  have hall : ∀ i : Fin 2, hopfLinkCode.crossingSign i = 1
    | 0 => h01.1
    | 1 => h01.2
  have hpos2 : hopfLinkCode.positiveCrossingCount = 2 := by
    rw [OrientedPDCode.positiveCrossingCount_def]; simp [hall]
  have hneg0 : hopfLinkCode.negativeCrossingCount = 0 := by
    rw [OrientedPDCode.negativeCrossingCount_def]; simp [hall]
  have hs00 : hopfLinkCode.toPDCode.stateLoopCount ![true, true] = 2 := by
    rw [show (![true, true] : Fin 2 → Bool) = fun _ ↦ true by ext i; fin_cases i <;> rfl,
      ← PDCode.allALoopCount_def, allALoopCount_hopfLinkCode]
  have hs11 : hopfLinkCode.toPDCode.stateLoopCount ![false, false] = 2 := by
    rw [show (![false, false] : Fin 2 → Bool) = fun _ ↦ false by ext i; fin_cases i <;> rfl,
      ← PDCode.allBLoopCount_def, allBLoopCount_hopfLinkCode]
  have hs01_step : hopfLinkCode.toPDCode.stateLoopCount ![true, false] = 1 ∨
      hopfLinkCode.toPDCode.stateLoopCount ![true, false] = 3 := by
    have h := pdCode_saddle_loopCount_step isPlanar_hopfLinkCode
      (s := ![true, true]) (t := ![true, false]) (c := 1)
      (fun j hj ↦ by fin_cases j <;> simp_all) (by decide)
    rw [hs00] at h; omega
  have hs10_step : hopfLinkCode.toPDCode.stateLoopCount ![false, true] = 1 ∨
      hopfLinkCode.toPDCode.stateLoopCount ![false, true] = 3 := by
    have h := pdCode_saddle_loopCount_step isPlanar_hopfLinkCode
      (s := ![true, true]) (t := ![false, true]) (c := 0)
      (fun j hj ↦ by fin_cases j <;> simp_all) (by decide)
    rw [hs00] at h; omega
  have hsum4 {M : Type} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
      ∑ s : Fin 2 → Bool, f s =
        f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
    let e : Bool × Bool ≃ (Fin 2 → Bool) :=
      { toFun := fun p ↦ ![p.1, p.2]
        invFun := fun s ↦ (s 0, s 1)
        left_inv := fun ⟨a, b⟩ ↦ rfl
        right_inv := fun s ↦ by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e (fun p ↦ f ![p.1, p.2]) f (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, add_assoc]
  have hcard00 : #{i : Fin 2 | (![true, true] : Fin 2 → Bool) i = false} = 0 := by decide
  have hcard01 : #{i : Fin 2 | (![true, false] : Fin 2 → Bool) i = false} = 1 := by decide
  have hcard10 : #{i : Fin 2 | (![false, true] : Fin 2 → Bool) i = false} = 1 := by decide
  have hcard11 : #{i : Fin 2 | (![false, false] : Fin 2 → Bool) i = false} = 2 := by decide
  have hev := unnormalizedJones_eval_neg_one hopfLinkCode
  have hloop : LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ)
      (T 1 + T (-1) : ℤ[T;T⁻¹]) = -2 := by rw [map_add, eval₂_T, eval₂_T]; decide
  rw [componentCount_hopfLinkCode, unnormalizedJones_eq_enhancedStateSum,
    OrientedPDCode.enhancedStateSum_eq_sum, map_sum, hsum4 (M := ℤ)] at hev
  simp only [OrientedPDCode.stateCochainDegree_def, OrientedPDCode.stateQuantumShift_def,
    hpos2, hneg0, hs00, hs11, hcard00, hcard01, hcard10, hcard11, map_mul, map_pow, hloop,
    Units.smul_def, zsmul_eq_mul, map_intCast, eval₂_T] at hev
  have hs01 : hopfLinkCode.toPDCode.stateLoopCount ![true, false] = 1 := by
    rcases hs01_step with h | h <;> rcases hs10_step with h' | h' <;> simp [h, h'] at hev ⊢
  have hs10 : hopfLinkCode.toPDCode.stateLoopCount ![false, true] = 1 := by
    rcases hs01_step with h | h <;> rcases hs10_step with h' | h' <;> simp [h, h'] at hev ⊢
  rw [unnormalizedJones_eq_enhancedStateSum, OrientedPDCode.enhancedStateSum_eq_sum, hsum4]
  simp only [OrientedPDCode.stateCochainDegree_def, OrientedPDCode.stateQuantumShift_def,
    hpos2, hneg0, hcard00, hcard01, hcard10, hcard11, hs00, hs01, hs10, hs11]
  have hpow2 : (T 1 + T (-1) : ℤ[T;T⁻¹]) ^ 2 = T 2 + 2 + T (-2) := by
    rw [sq]; simp only [add_mul, mul_add, ← T_add]; norm_num; ring
  have hneg2 : (2 : ℤ).negOnePow = 1 := by decide
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, sub_zero, zero_add,
    pow_one, hpow2, Int.negOnePow_zero, Int.negOnePow_one, hneg2, one_smul, Units.smul_def]
  norm_num; simp only [add_mul, ← T_add]; norm_num; ring

/-- Explicit unnormalized Jones polynomial of the negative Hopf link `hopfLinkCode.mirror`:
`J_un(hopfLinkCode.mirror) = 1 + q⁻² + q⁻⁴ + q⁻⁶`. -/
theorem unnormalizedJones_hopfLink_mirror :
    unnormalizedJones hopfLinkCode.mirror = 1 + T (-2) + T (-4) + T (-6) := by
  rw [unnormalizedJones_mirror, unnormalizedJones_hopfLink]; simp [map_add]

/-- **Main Bridge Theorem (Khovanov Graded Euler Characteristic = Unnormalized Jones
Polynomial)**: for every planar oriented PD-code `D` and every Noetherian commutative ring `R`
satisfying `HasRankNullity`, `D.khovanovEulerChar hD R = unnormalizedJones D`. -/
theorem khovanovGradedEuler_eq_unnormalizedJones {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] [IsNoetherianRing R]
    [HasRankNullity.{u} R] :
    D.khovanovEulerChar hD R = unnormalizedJones D := by
  rw [D.khovanovEulerChar_eq_enhancedStateSum hD R, unnormalizedJones_eq_enhancedStateSum]

/-- Coefficientwise Betti alternating-sum identity for `unnormalizedJones D` over any nontrivial
Noetherian commutative ring `R` with `HasRankNullity`. -/
theorem coeff_unnormalizedJones_eq_betti_sum {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R]
    [HasRankNullity.{u} R] (j : ℤ) :
    (unnormalizedJones D).coeff j =
      ∑ i ∈ Finset.Icc (-(D.negativeCrossingCount : ℤ)) D.positiveCrossingCount,
        (i.negOnePow : ℤ) * Module.finrank R (D.khovanovHomology hD R i j) := by
  rw [← khovanovGradedEuler_eq_unnormalizedJones D hD R, D.coeff_khovanovEulerChar_eq_sum hD R j]

/-- Universal ring specialization: `khovanovEulerChar` over `ℤ`, `ℚ`, any field `K`, and `ZMod p`
(for prime `p`) all agree with `unnormalizedJones D`. -/
theorem khovanovGradedEuler_specializations {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (K : Type u) [Field K] (p : ℕ) [Fact p.Prime] :
    D.khovanovEulerChar hD ℤ = unnormalizedJones D ∧
    D.khovanovEulerChar hD ℚ = unnormalizedJones D ∧
    D.khovanovEulerChar hD K = unnormalizedJones D ∧
    D.khovanovEulerChar hD (ZMod p) = unnormalizedJones D :=
  ⟨khovanovGradedEuler_eq_unnormalizedJones D hD ℤ,
    khovanovGradedEuler_eq_unnormalizedJones D hD ℚ,
    khovanovGradedEuler_eq_unnormalizedJones D hD K,
    khovanovGradedEuler_eq_unnormalizedJones D hD (ZMod p)⟩

/-- **Field-characteristic invariance of Khovanov Betti numbers**:
in characteristic zero `dim_K Kh^{i,j}(D; K) = rk_ℤ Kh^{i,j}(D; ℤ)`, and in prime
characteristic `p` it equals `dim_{𝔽_p} Kh^{i,j}(D; 𝔽_p)`. -/
theorem khovanovBetti_field_characteristic_invariance {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (i j : ℤ) :
    (∀ (K : Type u) [Field K] [CharZero K],
      Module.finrank K (D.khovanovHomology hD K i j) =
        Module.finrank ℤ (D.khovanovHomology hD ℤ i j)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p],
      Module.finrank K (D.khovanovHomology hD K i j) =
        Module.finrank (ZMod p) (D.khovanovHomology hD (ZMod p) i j)) :=
  ⟨fun _ _ _ ↦ D.finrank_khovanovHomology_charZero_eq_int hD i j,
    fun p _ _ _ _ ↦ D.finrank_khovanovHomology_charP hD p i j⟩

/-- **Reduced Khovanov Euler characteristic bridge**: multiplying `reducedKhovanovEulerChar` by
`q + q⁻¹` yields `unnormalizedJones D` independently of the mark `p`. -/
theorem mul_reducedKhovanovEulerChar_eq_unnormalizedJones {n : ℕ} (D : OrientedPDCode n)
    (p : D.toPDCode.Mark) (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R]
    [IsNoetherianRing R] [HasRankNullity.{u} R] :
    (T 1 + T (-1)) * D.reducedKhovanovEulerChar p hD R = unnormalizedJones D := by
  rw [D.mul_reducedKhovanovEulerChar_eq_khovanovEulerChar p hD R,
    khovanovGradedEuler_eq_unnormalizedJones D hD R]

/-- **Reidemeister-I invariance** of `khovanovEulerChar` and `unnormalizedJones` for both
`reidemeisterOne` and `adjoinKink`. -/
theorem khovanovGradedEuler_reidemeisterOne_and_kink {n : ℕ} (D : OrientedPDCode n)
    (R : Type u) [CommRing R] [IsNoetherianRing R] [HasRankNullity.{u} R] :
    (∀ (h : Fin (4 * n)) (b : Bool) (hD1 : (D.reidemeisterOne h b).toPDCode.IsPlanar),
      (D.reidemeisterOne h b).khovanovEulerChar hD1 R = unnormalizedJones D) ∧
    (∀ (o b : Bool) (hDk : (D.adjoinKink o b).toPDCode.IsPlanar),
      (D.adjoinKink o b).khovanovEulerChar hDk R = (T 1 + T (-1)) * unnormalizedJones D) := by
  refine ⟨fun h b hD1 ↦ ?_, fun o b hDk ↦ ?_⟩
  · rw [khovanovGradedEuler_eq_unnormalizedJones,
      unnormalizedJones_reidemeisterEquiv (D.reidemeisterEquiv_reidemeisterOne h b).symm]
  · rw [khovanovGradedEuler_eq_unnormalizedJones,
      unnormalizedJones_reidemeisterEquiv (D.reidemeisterEquiv_adjoinKink o b).symm,
      unnormalizedJones_adjoinCircle]

/-- **Diagram symmetries, disjoint-union multiplicativity, and trefoil chirality**:
relabelling, crossing rotation, and disjoint union respect `khovanovEulerChar = unnormalizedJones`,
and the right-handed trefoil differs from its mirror at the Khovanov Euler level. -/
theorem khovanovGradedEuler_diagram_symmetries {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (R : Type u) [CommRing R] [Nontrivial R] [IsNoetherianRing R]
    [HasRankNullity.{u} R] :
    (∀ {k : ℕ} (half : Fin (4 * n) ≃ Fin (4 * k)) (cross : Fin n ≃ Fin k),
      (D.relabel half cross).khovanovEulerChar (by simpa using hD) R = unnormalizedJones D) ∧
    (∀ c : Fin n,
      (D.rotateCrossing c).khovanovEulerChar (by simpa using hD) R = unnormalizedJones D) ∧
    (∀ {m : ℕ} (E : OrientedPDCode m) (hDE : (D.disjointUnion E).toPDCode.IsPlanar),
      (D.disjointUnion E).khovanovEulerChar hDE R = unnormalizedJones D * unnormalizedJones E) ∧
    (∃ hT : rightHandedTrefoilPDCode.toPDCode.IsPlanar,
      ∃ hTm : rightHandedTrefoilPDCode.mirror.toPDCode.IsPlanar,
        rightHandedTrefoilPDCode.khovanovEulerChar hT R ≠
          rightHandedTrefoilPDCode.mirror.khovanovEulerChar hTm R) := by
  refine ⟨fun half cross ↦ ?_, fun c ↦ ?_, fun E hDE ↦ ?_,
    ⟨isPlanar_rightHandedTrefoilPDCode, isPlanar_mirror_rightHandedTrefoilPDCode,
      OrientedPDCode.khovanovEulerChar_rightHandedTrefoilPDCode_ne_mirror R⟩⟩
  · rw [khovanovGradedEuler_eq_unnormalizedJones,
      unnormalizedJones_reidemeisterEquiv (D.reidemeisterEquiv_relabel half cross).symm]
  · rw [khovanovGradedEuler_eq_unnormalizedJones,
      unnormalizedJones_reidemeisterEquiv (D.reidemeisterEquiv_rotateCrossing c).symm]
  · rw [khovanovGradedEuler_eq_unnormalizedJones, unnormalizedJones_disjointUnion]

/-- **Symmetry, base-change, and mirror duality compatibility** for Khovanov Euler
characteristics and field Betti numbers. -/
theorem khovanovGradedEuler_symmetries_and_mirrorDuality {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (hDm : D.mirror.toPDCode.IsPlanar) (K : Type u) [Field K]
    (i j : ℤ) :
    D.khovanovEulerChar hD K = D.khovanovEulerChar hD ℤ ∧
    D.reverse.khovanovEulerChar (by simpa using hD) K = unnormalizedJones D ∧
    D.mirror.khovanovEulerChar hDm K = LaurentPolynomial.invert (unnormalizedJones D) ∧
    Module.finrank K (D.mirror.khovanovHomology hDm K i j) =
      Module.finrank K (D.khovanovHomology hD K (-i) (-j)) := by
  refine ⟨D.khovanovEulerChar_eq_int hD, ?_, ?_,
    D.finrank_khovanovHomology_mirror_field hD hDm K i j⟩
  · rw [khovanovGradedEuler_eq_unnormalizedJones, unnormalizedJones_reverse]
  · rw [khovanovGradedEuler_eq_unnormalizedJones D.mirror hDm K, unnormalizedJones_mirror]

/-- **Finite quantum support of Khovanov homology in each cochain degree**:
over any field `K` and for any cochain degree `i`, only finitely many quantum degrees `j` carry
nonzero Khovanov homology. -/
theorem khovanovHomology_finite_quantum_support {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (K : Type u) [Field K] (i : ℤ) :
    ∃ s : Finset ℤ, ∀ j ∉ s, Module.finrank K (D.khovanovHomology hD K i j) = 0 := by
  let s : Finset ℤ :=
    (Finset.Icc
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount -
        D.toPDCode.stateLoopCount (PDCode.cubeState ∅))
      ((D.positiveCrossingCount : ℤ) - 2 * D.negativeCrossingCount + n +
        D.toPDCode.stateLoopCount (PDCode.cubeState Finset.univ)))
  have hsup : HasFiniteLaurentSupport K (fun j ↦ D.khovanovHomology hD K i j) :=
    HasFiniteLaurentSupport.of_finset inferInstance s fun j hj ↦ by
      have hz := D.isZero_khovanovHomology_of_quantum_notMem_Icc hD K (by simpa [s] using hj) i
      exact ⟨fun x y ↦ by
        have h0 : (x : D.khovanovHomology hD K i j) = 0 := by
          simpa using ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) x
        have h1 : (y : D.khovanovHomology hD K i j) = 0 := by
          simpa using ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) y
        exact h0.trans h1.symm⟩
  obtain ⟨t, ht⟩ := hsup.exists_finset
  exact ⟨t, fun j hj ↦ by let _ := ht j hj; exact Module.finrank_zero_of_subsingleton⟩

/-- **Quantum-degree parity** on planar diagrams: every enhanced state has quantum degree
congruent to `D.componentCount` modulo `2`, and wrong-parity circle pieces vanish. -/
theorem enhancedQuantumDegree_parity_witness {n : ℕ} (D : OrientedPDCode n)
    (hD : D.toPDCode.IsPlanar) (e : D.toPDCode.EnhancedState) (s : Fin n → Bool) {j : ℤ}
    (hj : j % 2 ≠ (D.componentCount : ℤ) % 2) :
    D.enhancedQuantumDegree e % 2 = (D.componentCount : ℤ) % 2 ∧
    (circleQuantumGrading ℤ (D.toPDCode.ResolvedCircle s)).piece
      (j - D.stateQuantumShift s) = ⊥ :=
  ⟨D.enhancedQuantumDegree_mod_two hD e,
    D.circleQuantumGrading_piece_eq_bot_of_mod_two_ne hD ℤ s hj⟩

/-- **Comprehensive non-degenerate witness package**: verifies explicit non-trivial values on
`hopfLinkCode` and its mirror, `rightHandedTrefoilPDCode` and its mirror, `positiveKink`,
`twoComponentUnlink = (unknot true).adjoinCircle true`, and the `ZMod 2` vs. `ℚ` Lee algebra
separation. -/
theorem witness_hopfLink_trefoil_positiveKink_twoComponentUnlink :
    (hopfLinkCode.khovanovEulerChar isPlanar_hopfLinkCode ℤ = 1 + T 2 + T 4 + T 6) ∧
    (hopfLinkCode.mirror.khovanovEulerChar
        (by simpa using isPlanar_hopfLinkCode) ℤ = 1 + T (-2) + T (-4) + T (-6)) ∧
    (∃ hT : rightHandedTrefoilPDCode.toPDCode.IsPlanar,
      rightHandedTrefoilPDCode.khovanovEulerChar hT ℤ = T 1 + T 3 + T 5 - T 9) ∧
    (∃ hTm : rightHandedTrefoilPDCode.mirror.toPDCode.IsPlanar,
      rightHandedTrefoilPDCode.mirror.khovanovEulerChar hTm ℤ =
        T (-1) + T (-3) + T (-5) - T (-9)) ∧
    (unnormalizedJones OrientedPDCode.positiveKink = T 1 + T (-1)) ∧
    (∃ hK : OrientedPDCode.positiveKink.toPDCode.IsPlanar,
      Module.finrank ℚ (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 0 (-1)) = 1 ∧
      Nontrivial (OrientedPDCode.positiveKink.khovanovHomology hK ℚ 0 (-1))) ∧
    (∀ hDa : ((OrientedPDCode.unknot true).adjoinCircle true).toPDCode.IsPlanar,
      ((OrientedPDCode.unknot true).adjoinCircle true).khovanovEulerChar hDa ℤ =
        (T 1 + T (-1)) ^ 2) ∧
    (IsEmpty (ℚ[ε] ≃ₐ[ℚ] QuadraticAlgebra ℚ 1 0) ∧
      Nonempty ((ZMod 2)[ε] ≃ₐ[ZMod 2] QuadraticAlgebra (ZMod 2) 1 0)) := by
  refine ⟨by rw [khovanovGradedEuler_eq_unnormalizedJones, unnormalizedJones_hopfLink],
    by rw [khovanovGradedEuler_eq_unnormalizedJones, unnormalizedJones_hopfLink_mirror],
    ⟨isPlanar_rightHandedTrefoilPDCode,
      by rw [khovanovGradedEuler_eq_unnormalizedJones, unnormalizedJones_rightHandedTrefoil]⟩,
    ⟨isPlanar_mirror_rightHandedTrefoilPDCode,
      by rw [khovanovGradedEuler_eq_unnormalizedJones, unnormalizedJones_leftHandedTrefoil]⟩,
    ?_, OrientedPDCode.nontrivial_khovanovHomology_positiveKink_rat,
    fun hDa ↦ by rw [khovanovGradedEuler_eq_unnormalizedJones, unnormalizedJones_adjoinCircle,
      unnormalizedJones_unknot, sq],
    ⟨lee_vs_khovanov_algEquiv_dichotomy.1, lee_vs_khovanov_algEquiv_dichotomy.2.2⟩⟩
  rw [unnormalizedJones_eq_enhancedStateSum, OrientedPDCode.enhancedStateSum_eq_sum]
  have hpos : OrientedPDCode.positiveKink.positiveCrossingCount = 1 := by
    rw [OrientedPDCode.positiveCrossingCount_def]; simp [OrientedPDCode.crossingSign_positiveKink]
  have hneg : OrientedPDCode.positiveKink.negativeCrossingCount = 0 := by
    rw [OrientedPDCode.negativeCrossingCount_def]; simp [OrientedPDCode.crossingSign_positiveKink]
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ true, fun _ ↦ false} := by decide
  have hcT : #{i : Fin 1 | (fun _ : Fin 1 ↦ true) i = false} = 0 := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [OrientedPDCode.stateCochainDegree_def, OrientedPDCode.stateQuantumShift_def,
    OrientedPDCode.toPDCode_positiveKink, PDCode.stateLoopCount_kink_true,
    PDCode.stateLoopCount_kink_false, hpos, hneg, hcT, Finset.filter_true, Finset.card_univ,
    Fintype.card_fin]
  have hpow2 : (T 1 + T (-1) : ℤ[T;T⁻¹]) ^ 2 = T 2 + 2 + T (-2) := by
    rw [sq]; simp only [add_mul, mul_add, ← T_add]; norm_num; ring
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, zero_add, pow_one, hpow2,
    Int.negOnePow_zero, Int.negOnePow_one, one_smul, Units.smul_def]
  norm_num; simp only [add_mul, ← T_add]; norm_num; ring

end UnnormalizedJonesAndEuler

end KnotTheory.DiagramKhovanovInterop
