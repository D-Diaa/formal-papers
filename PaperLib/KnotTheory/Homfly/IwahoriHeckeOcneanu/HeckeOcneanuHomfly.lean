/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace
public import TauCeti.KnotTheory.Hecke.Trace
public import TauCeti.KnotTheory.Homfly.Reduced

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.TypeAHeckeAlgebra.Basis
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.GroupTheory.SpecificGroups.Braid.HeckeSkein
import TauCeti.KnotTheory.Hecke
import TauCeti.KnotTheory.Homfly.Specialization
import TauCeti.KnotTheory.Jimbo.Enhancement.Basic
import TauCeti.KnotTheory.Markov.Skein

/-!
# Type-A Iwahori–Hecke Algebras, the Jones–Ocneanu Trace, and the HOMFLY–PT Polynomial

This module develops textbook results on the type-$A_{n-1}$ Iwahori–Hecke algebra, finite-stage
restrictions of the Jones–Ocneanu Markov trace, braid mirror/reversal/sum operations, the
universal integral HOMFLY–PT polynomial in $\mathbb{Z}[z^{\pm 1}][a^{\pm 1}]$, the Ocneanu–Hecke
trace bridge, connected-sum/disjoint-union/mirror/reversal symmetries, and classical knot
evaluations, extending `TauCeti` carriers directly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.KnotTheory.Homfly.typeAHeckeStageTrace`: restriction of the Jones–Ocneanu trace
  `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace` to the finite stage
  `TauCeti.TypeAHeckeAlgebra R q n`.
* `PaperLib.KnotTheory.Homfly.braidMirror`, `PaperLib.KnotTheory.Homfly.braidReverse`: crossing-sign
  mirror endomorphism and generator-order reversal anti-automorphism on `TauCeti.BraidGroup n`.
* `PaperLib.KnotTheory.Homfly.markovMirror`, `PaperLib.KnotTheory.Homfly.markovReverse`,
  `PaperLib.KnotTheory.Homfly.markovConnectedSum`,
  `PaperLib.KnotTheory.Homfly.markovDisjointUnion`: mirror reflection, orientation reversal,
  connected sum, and disjoint union on `TauCeti.MarkovBraid`.
* `PaperLib.KnotTheory.Homfly.twoStrandBraid`, `PaperLib.KnotTheory.Homfly.figureEightBraid`:
  two-strand torus braids and the three-strand figure-eight braid.
* `PaperLib.KnotTheory.Homfly.homflyMirrorEquiv`: the HOMFLY–PT mirror involution
  $a \mapsto a^{-1}$, $z \mapsto -z$ on $R[z^{\pm 1}][a^{\pm 1}]$.
* `PaperLib.KnotTheory.Homfly.homflyMapRingHom`: coefficientwise ring homomorphism on
  $R[z^{\pm 1}][a^{\pm 1}]$ induced by a ring homomorphism $R \to S$.
* `PaperLib.KnotTheory.Homfly.intHomflyUnknot`, `PaperLib.KnotTheory.Homfly.intHomflyPoly`: the
  integral unknot factor $(a - a^{-1}) z^{-1}$ and the universal integral unknot-normalized
  HOMFLY–PT invariant of closed braids in $\mathbb{Z}[z^{\pm 1}][a^{\pm 1}]$.

## Main results

* `PaperLib.KnotTheory.Homfly.heckeAlgebra_finrank_eq_factorial`: free rank $n!$ of
  `TauCeti.TypeAHeckeAlgebra R q n` over any nontrivial commutative ring.
* `PaperLib.KnotTheory.Homfly.eq_typeAHeckeStageTrace_of_markov`: finite-stage tower uniqueness
  of the Jones–Ocneanu Markov trace.
* `PaperLib.KnotTheory.Homfly.existsUnique_homflyMapRingHom_eq_reducedHomfly_rat`,
  `PaperLib.KnotTheory.Homfly.homflyMapRingHom_intHomflyPoly`: unique integral lift of
  `TauCeti.MarkovBraid.reducedHomfly ℚ` and characteristic-free base change to every field $K$.
* `PaperLib.KnotTheory.Homfly.eval₂_reducedHomfly_eq_heckeTrace_ocneanuTrace`,
  `PaperLib.KnotTheory.Homfly.eval₂_intHomflyPoly_eq_heckeTrace_ocneanuTrace`: bridge equating
  specialized field and integral HOMFLY–PT polynomials with `TauCeti.MarkovBraid.heckeTrace` at
  `TauCeti.InfiniteTypeAHeckeAlgebra.ocneanuTrace`.
* `PaperLib.KnotTheory.Homfly.reducedHomfly_connectedSum`,
  `PaperLib.KnotTheory.Homfly.reducedHomfly_disjointUnion`,
  `PaperLib.KnotTheory.Homfly.reducedHomfly_mirror`,
  `PaperLib.KnotTheory.Homfly.reducedHomfly_reverse` (and their `intHomflyPoly_*` integral
  counterparts): connected-sum, disjoint-union, mirror, and orientation-reversal symmetries.
* `PaperLib.KnotTheory.Homfly.reducedHomfly_rightTrefoil`,
  `PaperLib.KnotTheory.Homfly.reducedHomfly_leftTrefoil`,
  `PaperLib.KnotTheory.Homfly.reducedHomfly_figureEight`,
  `PaperLib.KnotTheory.Homfly.reducedHomfly_figureEight_mirror`,
  `PaperLib.KnotTheory.Homfly.not_markovEquiv_rightTrefoil_leftTrefoil`: exact evaluations of
  the trefoils and figure-eight knot, amphicheirality of $4_1$, and chirality separation of $3_1$.

## References

* P. Freyd, D. Yetter, J. Hoste, W. B. R. Lickorish, K. Millett, and A. Ocneanu, *A new polynomial
  invariant of knots and links*, Bull. Amer. Math. Soc. **12** (1985), no. 2, 239–246,
  doi:10.1090/S0273-0979-1985-15361-3.
* V. F. R. Jones, *Hecke algebra representations of braid groups and link polynomials*, Ann. of
  Math. **126** (1987), no. 2, 335–388, doi:10.2307/1971403.
* W. B. R. Lickorish and K. C. Millett, *A polynomial invariant of oriented links*, Topology
  **26** (1987), no. 1, 107–141, doi:10.1016/0040-9383(87)90025-5.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics **29**, Cambridge University Press (1990), Chapter 7,
  doi:10.1017/CBO9780511623646.
* C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics **247**, Springer (2008),
  Chapter 4, doi:10.1007/978-0-387-68548-9.

## Tags

Iwahori-Hecke algebra, Jones-Ocneanu trace, Markov trace, braid group, HOMFLY-PT polynomial,
skein relation, trefoil, figure-eight knot
-/

public section

noncomputable section

namespace PaperLib.KnotTheory.Homfly

open TauCeti
open scoped LaurentPolynomial MonoidAlgebra

/-! ## Section 1: Free Rank and Finite-Stage Jones–Ocneanu Trace -/

section IwahoriHeckeStageTrace

/-- **Free rank of the type-$A_{n-1}$ Iwahori–Hecke algebra.** Over every nontrivial commutative
ring $R$ and unit $q \in R^\times$, `TypeAHeckeAlgebra R q n` has free rank $n!$ via the
Matsumoto reduced-word basis `TypeAHeckeAlgebra.basisTw q (permCoxeterSystem n)`. -/
theorem heckeAlgebra_finrank_eq_factorial (R : Type*) [CommRing R] [Nontrivial R]
    (q : Rˣ) (n : ℕ) :
    Module.finrank R (TypeAHeckeAlgebra R q n) = n.factorial := by
  rw [TypeAHeckeAlgebra.finrank_eq_natCard (R := R) (q := q) (cs := permCoxeterSystem n),
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Finite-stage restriction of `InfiniteTypeAHeckeAlgebra.ocneanuTrace` to
`TypeAHeckeAlgebra R q n`. -/
def typeAHeckeStageTrace (R : Type*) [CommRing R] (q : Rˣ) (ζ : R) (n : ℕ) :
    TypeAHeckeAlgebra R q n →ₗ[R] R :=
  (InfiniteTypeAHeckeAlgebra.ocneanuTrace R q ζ).comp
    (TypeAHeckeAlgebra.toInfinite R q n).toLinearMap

/-- Evaluation of the finite-stage Jones–Ocneanu trace via `TypeAHeckeAlgebra.toInfinite`. -/
theorem typeAHeckeStageTrace_apply (R : Type*) [CommRing R] (q : Rˣ) (ζ : R) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    typeAHeckeStageTrace R q ζ n x =
      InfiniteTypeAHeckeAlgebra.ocneanuTrace R q ζ (TypeAHeckeAlgebra.toInfinite R q n x) := by
  rfl

/-- Normalization of the finite-stage Jones–Ocneanu trace at the unit `1`. -/
@[simp]
theorem typeAHeckeStageTrace_one (R : Type*) [CommRing R] (q : Rˣ) (ζ : R) (n : ℕ) :
    typeAHeckeStageTrace R q ζ n 1 = 1 := by
  rw [typeAHeckeStageTrace_apply, map_one, InfiniteTypeAHeckeAlgebra.ocneanuTrace_one]

/-- Compatibility of `typeAHeckeStageTrace` with the strand inclusion `strandIncl`. -/
@[simp]
theorem typeAHeckeStageTrace_strandIncl (R : Type*) [CommRing R] (q : Rˣ) (ζ : R) (n : ℕ)
    (x : TypeAHeckeAlgebra R q n) :
    typeAHeckeStageTrace R q ζ (n + 1) (TypeAHeckeAlgebra.strandIncl R q n x) =
      typeAHeckeStageTrace R q ζ n x := by
  rw [typeAHeckeStageTrace_apply, typeAHeckeStageTrace_apply,
    TypeAHeckeAlgebra.toInfinite_strandIncl]

/-- Traciality of `typeAHeckeStageTrace` on every finite stage `TypeAHeckeAlgebra R q n`. -/
theorem typeAHeckeStageTrace_mul_comm (R : Type*) [CommRing R] (q : Rˣ) (ζ : R) (n : ℕ)
    (x y : TypeAHeckeAlgebra R q n) :
    typeAHeckeStageTrace R q ζ n (x * y) = typeAHeckeStageTrace R q ζ n (y * x) := by
  rw [typeAHeckeStageTrace_apply, typeAHeckeStageTrace_apply,
    map_mul (TypeAHeckeAlgebra.toInfinite R q n), map_mul (TypeAHeckeAlgebra.toInfinite R q n)]
  exact (InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace ζ).map_mul_comm _ _

/-- **Tower-family uniqueness of the Jones–Ocneanu trace.** Any compatible family of tracial
$R$-linear functionals $\varphi_n : \mathcal{H}_n(R, q) \to R$ normalized by $\varphi_0(1) = 1$
and satisfying the finite-stage Markov rule coincides with `typeAHeckeStageTrace R q ζ`. -/
theorem eq_typeAHeckeStageTrace_of_markov {R : Type*} [CommRing R] {q : Rˣ} {ζ : R}
    (φ : ∀ n, TypeAHeckeAlgebra R q n →ₗ[R] R)
    (h_one : φ 0 1 = 1)
    (h_incl : ∀ n x, φ (n + 1) (TypeAHeckeAlgebra.strandIncl R q n x) = φ n x)
    (h_comm : ∀ n x y, φ n (x * y) = φ n (y * x))
    (h_markov : ∀ n x,
      φ (n + 2) (TypeAHeckeAlgebra.strandIncl R q (n + 1) x *
          TypeAHeckeAlgebra.T q (Fin.last n)) =
        ζ * φ (n + 1) x)
    (n : ℕ) (x : TypeAHeckeAlgebra R q n) :
    φ n x = typeAHeckeStageTrace R q ζ n x :=
  TypeAHeckeAlgebra.eq_ocneanuTrace_toInfinite φ h_one h_incl h_comm h_markov n x

end IwahoriHeckeStageTrace

/-! ## Section 2: Braid Operations, Mirror Involution, and Coefficient Functoriality -/

section BraidAndPolynomialOps

/-- Crossing-sign mirror endomorphism on `BraidGroup n` sending `σᵢ ↦ σᵢ⁻¹`. -/
def braidMirror {n : ℕ} : BraidGroup n →* BraidGroup n :=
  BraidGroup.lift (fun i ↦ (BraidGroup.sigma i)⁻¹)
    (fun h ↦ by
      simpa only [mul_inv_rev] using congrArg Inv.inv (BraidGroup.sigma_mul_sigma_comm h.symm))
    (fun h ↦ by
      simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv (BraidGroup.sigma_braid h))

/-- Action of `braidMirror` on an Artin generator: `σᵢ ↦ σᵢ⁻¹`. -/
@[simp] theorem braidMirror_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidMirror (BraidGroup.sigma i) = (BraidGroup.sigma i)⁻¹ :=
  BraidGroup.lift_sigma _ _ _ i

/-- `braidMirror` is an involution on `BraidGroup n`. -/
@[simp] theorem braidMirror_braidMirror {n : ℕ} (b : BraidGroup n) :
    braidMirror (braidMirror b) = b :=
  DFunLike.congr_fun
    (BraidGroup.hom_ext fun i ↦ by simp :
      (braidMirror (n := n)).comp braidMirror = MonoidHom.id (BraidGroup n)) b

/-- `braidMirror` commutes with `BraidGroup.strandIncl`. -/
@[simp] theorem braidMirror_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidMirror (BraidGroup.strandIncl b) = BraidGroup.strandIncl (braidMirror b) :=
  DFunLike.congr_fun
    (BraidGroup.hom_ext fun i ↦ by simp :
      (braidMirror (n := n + 2)).comp BraidGroup.strandIncl =
        BraidGroup.strandIncl.comp braidMirror) b

private def braidReverseOp {n : ℕ} : BraidGroup n →* (BraidGroup n)ᵐᵒᵖ :=
  BraidGroup.lift (fun i ↦ MulOpposite.op (BraidGroup.sigma i))
    (fun h ↦ MulOpposite.unop_injective (BraidGroup.sigma_mul_sigma_comm h.symm))
    (fun h ↦ MulOpposite.unop_injective <| by
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using
        BraidGroup.sigma_braid h)

/-- Generator-order reversal on `BraidGroup n` (`(b * c) ↦ reverse c * reverse b`). -/
def braidReverse {n : ℕ} (b : BraidGroup n) : BraidGroup n := (braidReverseOp b).unop

/-- `braidReverse` preserves the trivial braid `1`. -/
@[simp] theorem braidReverse_one {n : ℕ} : braidReverse (1 : BraidGroup n) = 1 := by
  simp [braidReverse]

/-- `braidReverse` fixes each Artin generator `σᵢ`. -/
@[simp] theorem braidReverse_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidReverse (BraidGroup.sigma i) = BraidGroup.sigma i := by
  simp [braidReverse, braidReverseOp, BraidGroup.lift_sigma]

/-- `braidReverse` reverses multiplication in `BraidGroup n`. -/
@[simp] theorem braidReverse_mul {n : ℕ} (a b : BraidGroup n) :
    braidReverse (a * b) = braidReverse b * braidReverse a := by
  simp [braidReverse]

/-- `braidReverse` commutes with braid inversion. -/
@[simp] theorem braidReverse_inv {n : ℕ} (b : BraidGroup n) :
    braidReverse b⁻¹ = (braidReverse b)⁻¹ := by
  simp [braidReverse]

/-- `braidReverse` is an involution on `BraidGroup n`. -/
@[simp] theorem braidReverse_braidReverse {n : ℕ} (b : BraidGroup n) :
    braidReverse (braidReverse b) = b := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => rw [braidReverse_mul, braidReverse_mul, ha, hb]
  | inv b hb => rw [braidReverse_inv, braidReverse_inv, hb]

/-- `braidReverse` commutes with `BraidGroup.strandIncl`. -/
@[simp] theorem braidReverse_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    braidReverse (BraidGroup.strandIncl b) = BraidGroup.strandIncl (braidReverse b) := by
  induction b using BraidGroup.sigma_induction_on with
  | sigma i => simp
  | one => simp
  | mul a b ha hb => rw [map_mul, braidReverse_mul, braidReverse_mul, map_mul, ha, hb]
  | inv b hb => rw [map_inv, braidReverse_inv, braidReverse_inv, map_inv, hb]

/-- Mirror reflection of a Markov braid, inverting every crossing sign. -/
@[expose] def markovMirror (β : MarkovBraid) : MarkovBraid := ⟨β.predStrands, braidMirror β.braid⟩

/-- Strand-count predecessor of `markovMirror β`. -/
@[simp] theorem predStrands_markovMirror (β : MarkovBraid) :
    (markovMirror β).predStrands = β.predStrands := rfl

/-- Underlying braid of `markovMirror β`. -/
@[simp] theorem braid_markovMirror (β : MarkovBraid) :
    (markovMirror β).braid = braidMirror β.braid := rfl

/-- Evaluation of `markovMirror` on `⟨n, b⟩`. -/
@[simp] theorem markovMirror_mk (n : ℕ) (b : BraidGroup (n + 1)) :
    markovMirror ⟨n, b⟩ = ⟨n, braidMirror b⟩ := rfl

/-- `markovMirror` is an involution on `MarkovBraid`. -/
@[simp] theorem markovMirror_markovMirror (β : MarkovBraid) :
    markovMirror (markovMirror β) = β := by
  rcases β with ⟨n, b⟩; simp

/-- Orientation reversal of a Markov braid, reversing the braid generator order. -/
@[expose] def markovReverse (β : MarkovBraid) : MarkovBraid :=
  ⟨β.predStrands, braidReverse β.braid⟩

/-- Strand-count predecessor of `markovReverse β`. -/
@[simp] theorem predStrands_markovReverse (β : MarkovBraid) :
    (markovReverse β).predStrands = β.predStrands := rfl

/-- Underlying braid of `markovReverse β`. -/
@[simp] theorem braid_markovReverse (β : MarkovBraid) :
    (markovReverse β).braid = braidReverse β.braid := rfl

/-- Evaluation of `markovReverse` on `⟨n, b⟩`. -/
@[simp] theorem markovReverse_mk (n : ℕ) (b : BraidGroup (n + 1)) :
    markovReverse ⟨n, b⟩ = ⟨n, braidReverse b⟩ := rfl

/-- `markovReverse` is an involution on `MarkovBraid`. -/
@[simp] theorem markovReverse_markovReverse (β : MarkovBraid) :
    markovReverse (markovReverse β) = β := by
  rcases β with ⟨n, b⟩; simp

/-- Connected sum $\beta_1 \# \beta_2$ of two Markov braids on a shared middle strand. -/
@[expose] def markovConnectedSum (β₁ β₂ : MarkovBraid) : MarkovBraid :=
  ⟨β₁.predStrands + β₂.predStrands,
    BraidGroup.castAdd β₂.predStrands β₁.braid * BraidGroup.natAdd β₁.predStrands β₂.braid⟩

/-- Strand-count predecessor of `markovConnectedSum β₁ β₂`. -/
@[simp] theorem predStrands_markovConnectedSum (β₁ β₂ : MarkovBraid) :
    (markovConnectedSum β₁ β₂).predStrands = β₁.predStrands + β₂.predStrands := rfl

/-- Underlying braid of `markovConnectedSum β₁ β₂`. -/
@[simp] theorem braid_markovConnectedSum (β₁ β₂ : MarkovBraid) :
    (markovConnectedSum β₁ β₂).braid =
      BraidGroup.castAdd β₂.predStrands β₁.braid * BraidGroup.natAdd β₁.predStrands β₂.braid := rfl

/-- Evaluation of `markovConnectedSum` on explicit pairs `⟨n, b₁⟩` and `⟨m, b₂⟩`. -/
@[simp] theorem markovConnectedSum_mk (n m : ℕ) (b₁ : BraidGroup (n + 1))
    (b₂ : BraidGroup (m + 1)) :
    markovConnectedSum ⟨n, b₁⟩ ⟨m, b₂⟩ =
      ⟨n + m, BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂⟩ := rfl

/-- Disjoint union $\beta_1 \sqcup \beta_2$ of two Markov braids on disjoint strand blocks. -/
@[expose] def markovDisjointUnion (β₁ β₂ : MarkovBraid) : MarkovBraid :=
  ⟨(β₁.predStrands + 1) + β₂.predStrands,
    BraidGroup.castAdd β₂.predStrands (BraidGroup.strandIncl β₁.braid) *
      BraidGroup.natAdd (β₁.predStrands + 1) β₂.braid⟩

/-- Strand-count predecessor of `markovDisjointUnion β₁ β₂`. -/
@[simp] theorem predStrands_markovDisjointUnion (β₁ β₂ : MarkovBraid) :
    (markovDisjointUnion β₁ β₂).predStrands = (β₁.predStrands + 1) + β₂.predStrands := rfl

/-- Underlying braid of `markovDisjointUnion β₁ β₂`. -/
@[simp] theorem braid_markovDisjointUnion (β₁ β₂ : MarkovBraid) :
    (markovDisjointUnion β₁ β₂).braid =
      BraidGroup.castAdd β₂.predStrands (BraidGroup.strandIncl β₁.braid) *
        BraidGroup.natAdd (β₁.predStrands + 1) β₂.braid := rfl

/-- Evaluation of `markovDisjointUnion` on explicit pairs `⟨n, b₁⟩` and `⟨m, b₂⟩`. -/
@[simp] theorem markovDisjointUnion_mk (n m : ℕ) (b₁ : BraidGroup (n + 1))
    (b₂ : BraidGroup (m + 1)) :
    markovDisjointUnion ⟨n, b₁⟩ ⟨m, b₂⟩ =
      ⟨(n + 1) + m,
        BraidGroup.castAdd m (BraidGroup.strandIncl b₁) * BraidGroup.natAdd (n + 1) b₂⟩ := rfl

/-- The two-strand torus braid `(1, σ₀^m)` with integer crossing exponent `m : ℤ`. -/
@[expose] def twoStrandBraid (m : ℤ) : MarkovBraid := ⟨1, BraidGroup.sigma 0 ^ m⟩

/-- Strand-count predecessor of `twoStrandBraid m`. -/
@[simp] theorem predStrands_twoStrandBraid (m : ℤ) :
    (twoStrandBraid m).predStrands = 1 := rfl

/-- Underlying braid of `twoStrandBraid m`. -/
@[simp] theorem braid_twoStrandBraid (m : ℤ) :
    (twoStrandBraid m).braid = BraidGroup.sigma (n := 2) 0 ^ m := rfl

/-- The three-strand figure-eight knot Markov braid `⟨2, σ₀ σ₁⁻¹ σ₀ σ₁⁻¹⟩`. -/
@[expose] def figureEightBraid : MarkovBraid :=
  ⟨2, BraidGroup.sigma 0 * (BraidGroup.sigma 1)⁻¹ * BraidGroup.sigma 0 *
    (BraidGroup.sigma 1)⁻¹⟩

/-- Strand-count predecessor of `figureEightBraid`. -/
@[simp] theorem predStrands_figureEightBraid : figureEightBraid.predStrands = 2 := rfl

/-- Underlying braid of `figureEightBraid`. -/
@[simp] theorem braid_figureEightBraid :
    figureEightBraid.braid =
      BraidGroup.sigma (n := 3) 0 * (BraidGroup.sigma (n := 3) 1)⁻¹ *
        BraidGroup.sigma (n := 3) 0 * (BraidGroup.sigma (n := 3) 1)⁻¹ := rfl

/-- Mirror reflection negates the crossing exponent of `twoStrandBraid m`. -/
@[simp] theorem markovMirror_twoStrandBraid (m : ℤ) :
    markovMirror (twoStrandBraid m) = twoStrandBraid (-m) := by
  change markovMirror ⟨1, BraidGroup.sigma 0 ^ m⟩ = ⟨1, BraidGroup.sigma 0 ^ (-m)⟩
  rw [markovMirror_mk, map_zpow, braidMirror_sigma, inv_zpow, ← zpow_neg]

/-- `markovMirror` preserves `MarkovEquiv`. -/
theorem markovEquiv_mirror {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovEquiv (markovMirror β) (markovMirror γ) := by
  refine MarkovEquiv.induction (motive := fun x y ↦ MarkovEquiv (markovMirror x) (markovMirror y))
    (fun {x y} hm ↦ ?_) (fun _ ↦ MarkovEquiv.refl _)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) h
  cases hm with
  | conj b c =>
    simpa only [markovMirror_mk, map_mul, map_inv] using
      (IsMarkovMove.conj (braidMirror b) (braidMirror c)).markovEquiv
  | stabilize b =>
    simpa only [markovMirror_mk, map_mul, braidMirror_strandIncl, braidMirror_sigma] using
      (IsMarkovMove.stabilizeInv (braidMirror b)).markovEquiv
  | stabilizeInv b =>
    simpa only [markovMirror_mk, map_mul, map_inv, braidMirror_strandIncl, braidMirror_sigma,
      inv_inv] using (IsMarkovMove.stabilize (braidMirror b)).markovEquiv

/-- `markovReverse` preserves `MarkovEquiv`. -/
theorem markovEquiv_reverse {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    MarkovEquiv (markovReverse β) (markovReverse γ) := by
  refine MarkovEquiv.induction (motive := fun x y ↦ MarkovEquiv (markovReverse x) (markovReverse y))
    (fun {x y} hm ↦ ?_) (fun _ ↦ MarkovEquiv.refl _)
    (fun _ ih ↦ ih.symm) (fun _ _ ih₁ ih₂ ↦ ih₁.trans ih₂) h
  cases hm with
  | conj b c =>
    have hc := (IsMarkovMove.conj (braidReverse b) (braidReverse c)⁻¹).markovEquiv
    have heq : (braidReverse c)⁻¹ * braidReverse b * ((braidReverse c)⁻¹)⁻¹ =
        braidReverse (c * b * c⁻¹) := by simp [mul_assoc]
    simpa only [markovReverse_mk, ← heq] using hc
  | stabilize b =>
    have hc := (IsMarkovMove.conj
      (BraidGroup.strandIncl (braidReverse b) * BraidGroup.sigma (Fin.last _))
      (BraidGroup.sigma (Fin.last _))).markovEquiv
    rw [show BraidGroup.sigma (Fin.last _) *
        (BraidGroup.strandIncl (braidReverse b) * BraidGroup.sigma (Fin.last _)) *
        (BraidGroup.sigma (Fin.last _))⁻¹ =
        BraidGroup.sigma (Fin.last _) * BraidGroup.strandIncl (braidReverse b) by group] at hc
    simpa only [markovReverse_mk, braidReverse_mul, braidReverse_sigma,
      braidReverse_strandIncl] using hc.trans (IsMarkovMove.stabilize (braidReverse b)).markovEquiv
  | stabilizeInv b =>
    have hc := (IsMarkovMove.conj
      (BraidGroup.strandIncl (braidReverse b) * (BraidGroup.sigma (Fin.last _))⁻¹)
      (BraidGroup.sigma (Fin.last _))⁻¹).markovEquiv
    rw [show (BraidGroup.sigma (Fin.last _))⁻¹ *
        (BraidGroup.strandIncl (braidReverse b) * (BraidGroup.sigma (Fin.last _))⁻¹) *
        ((BraidGroup.sigma (Fin.last _))⁻¹)⁻¹ =
        (BraidGroup.sigma (Fin.last _))⁻¹ * BraidGroup.strandIncl (braidReverse b) by group] at hc
    simpa only [markovReverse_mk, braidReverse_mul, braidReverse_inv, braidReverse_sigma,
      braidReverse_strandIncl] using
      hc.trans (IsMarkovMove.stabilizeInv (braidReverse b)).markovEquiv

private theorem markovEquiv_reverse_mul_sigma {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    MarkovEquiv ⟨n, braidReverse c * BraidGroup.sigma (n := n + 1) i⟩
      ⟨n, BraidGroup.sigma (n := n + 1) i * braidReverse c⟩ := by
  simpa [mul_assoc] using (IsMarkovMove.conj
    (BraidGroup.sigma (n := n + 1) i * braidReverse c) (BraidGroup.sigma (n :=
      n + 1) i)⁻¹).markovEquiv

private theorem markovEquiv_reverse_mul_sigma_inv {n : ℕ} (c : BraidGroup (n + 1)) (i : Fin n) :
    MarkovEquiv ⟨n, braidReverse c * (BraidGroup.sigma (n := n + 1) i)⁻¹⟩
      ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * braidReverse c⟩ := by
  simpa [mul_assoc] using (IsMarkovMove.conj
    ((BraidGroup.sigma (n := n + 1) i)⁻¹ * braidReverse c) (BraidGroup.sigma (n :=
      n + 1) i)).markovEquiv

private theorem markovEquiv_strandIncl_mul_sigma_last_mul_strandIncl {n : ℕ}
    (b c : BraidGroup (n + 1)) :
    MarkovEquiv ⟨n + 1, BraidGroup.strandIncl b * BraidGroup.sigma (Fin.last n) *
        BraidGroup.strandIncl c⟩ ⟨n, c * b⟩ := by
  have hc := (IsMarkovMove.conj (BraidGroup.strandIncl b * BraidGroup.sigma (Fin.last n) *
      BraidGroup.strandIncl c) (BraidGroup.strandIncl c)).markovEquiv
  rw [show BraidGroup.strandIncl c * (BraidGroup.strandIncl b * BraidGroup.sigma (Fin.last n) *
        BraidGroup.strandIncl c) * (BraidGroup.strandIncl c)⁻¹ =
      BraidGroup.strandIncl (c * b) * BraidGroup.sigma (Fin.last n) by
    rw [map_mul]; group] at hc
  exact hc.symm.trans (IsMarkovMove.stabilize (c * b)).markovEquiv

private theorem coeff_rescale {A : Type*} [CommSemiring A] (u : Aˣ) (p : A[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.rescale A u p).coeff k = ((u ^ k : Aˣ) : A) * p.coeff k := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq, ← mul_add]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.rescale_C, LaurentPolynomial.rescale_T, ← mul_assoc, ← map_mul,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : n = k
    · subst k; simp [mul_comm]
    · simp [h]

private theorem units_neg_one_zpow_val {A : Type*} [Ring A] (k : ℤ) :
    (((-1 : Aˣ) ^ k : Aˣ) : A) = (-1 : A) ^ k.natAbs := by
  cases k <;> simp [zpow_negSucc]

section HomflyMirrorAndMap

open LaurentPolynomial

variable (R : Type*) [CommRing R]

private def homflyMirrorAlgHom : R[T;T⁻¹][T;T⁻¹] →ₐ[R] R[T;T⁻¹][T;T⁻¹] :=
  (AlgEquiv.restrictScalars R (invert (R := R[T;T⁻¹]))).toAlgHom.comp
    (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)))

private theorem coeff_homflyMirrorAlgHom (P : R[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    ((homflyMirrorAlgHom R P).coeff j).coeff k = (-1 : R) ^ k.natAbs * (P.coeff (-j)).coeff k := by
  change ((invert (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P)).coeff j).coeff k = _
  rw [invert_apply,
    show (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P).coeff (-j) =
      rescale R (-1 : Rˣ) (P.coeff (-j)) from rfl,
    coeff_rescale, units_neg_one_zpow_val]

private theorem homflyMirrorAlgHom_comp_self :
    (homflyMirrorAlgHom R).comp (homflyMirrorAlgHom R) = AlgHom.id R _ := by
  refine AlgHom.ext fun P ↦ ?_; ext j k
  rw [AlgHom.comp_apply, AlgHom.id_apply, coeff_homflyMirrorAlgHom, coeff_homflyMirrorAlgHom,
    neg_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- The **HOMFLY–PT mirror involution** $\mu_R$ on $R[z, z^{-1}][a, a^{-1}]$, sending
$a \mapsto a^{-1}$ and $z \mapsto -z$. -/
def homflyMirrorEquiv : R[T;T⁻¹][T;T⁻¹] ≃ₐ[R] R[T;T⁻¹][T;T⁻¹] :=
  AlgEquiv.ofAlgHom (homflyMirrorAlgHom R) (homflyMirrorAlgHom R)
    (homflyMirrorAlgHom_comp_self R) (homflyMirrorAlgHom_comp_self R)

private theorem homflyMirrorEquiv_def (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyMirrorEquiv R P = invert (AddMonoidAlgebra.mapAlgHom ℤ (rescale R (-1 : Rˣ)) P) := rfl

/-- `homflyMirrorEquiv R` is self-inverse. -/
@[simp] theorem homflyMirrorEquiv_symm : (homflyMirrorEquiv R).symm = homflyMirrorEquiv R :=
  AlgEquiv.ext fun _ ↦ rfl

/-- `homflyMirrorEquiv R` is an involution. -/
@[simp, grind =] theorem homflyMirrorEquiv_apply_apply (P : R[T;T⁻¹][T;T⁻¹]) :
    homflyMirrorEquiv R (homflyMirrorEquiv R P) = P :=
  (homflyMirrorEquiv R).symm_apply_apply P

/-- Action of `homflyMirrorEquiv R` on outer Laurent monomials $a^j$. -/
@[simp, grind =] theorem homflyMirrorEquiv_T (j : ℤ) :
    homflyMirrorEquiv R (T j) = T (-j) := by
  rw [homflyMirrorEquiv_def, mapAlgHom_T, invert_T]

/-- Action of `homflyMirrorEquiv R` on inner Laurent polynomials ($z \mapsto -z$). -/
theorem homflyMirrorEquiv_C (p : R[T;T⁻¹]) :
    homflyMirrorEquiv R (C p) = C (rescale R (-1 : Rˣ) p) := by
  rw [homflyMirrorEquiv_def, mapAlgHom_C, invert_C]

/-- Action of `homflyMirrorEquiv R` on inner Laurent monomials $z^k$. -/
@[simp, grind =] theorem homflyMirrorEquiv_C_T (k : ℤ) :
    homflyMirrorEquiv R (C (T k)) = (-1) ^ k.natAbs * C (T k) := by
  rw [homflyMirrorEquiv_C, rescale_T, units_neg_one_zpow_val]
  simp only [map_mul, map_pow, map_neg, map_one]

/-- Coefficient formula for `homflyMirrorEquiv R`. -/
theorem coeff_homflyMirrorEquiv (P : R[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    ((homflyMirrorEquiv R P).coeff j).coeff k = (-1 : R) ^ k.natAbs * (P.coeff (-j)).coeff k :=
  coeff_homflyMirrorAlgHom R P j k

end HomflyMirrorAndMap

private theorem homflyMirrorEquiv_homflyUnknot (K : Type*) [Field K] :
    homflyMirrorEquiv K (TauCeti.KnotTheory.homflyUnknot K) =
      TauCeti.KnotTheory.homflyUnknot K := by
  rw [TauCeti.KnotTheory.homflyUnknot_def, map_mul, map_sub, homflyMirrorEquiv_T,
    homflyMirrorEquiv_T, homflyMirrorEquiv_C_T]; norm_num; ring

section CoefficientMap

open LaurentPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficientwise ring homomorphism on $R[z, z^{-1}][a, a^{-1}]$ induced by $f : R \to S$. -/
def homflyMapRingHom (f : R →+* S) : R[T;T⁻¹][T;T⁻¹] →+* S[T;T⁻¹][T;T⁻¹] :=
  AddMonoidAlgebra.mapRingHom ℤ (AddMonoidAlgebra.mapRingHom ℤ f)

private theorem homflyMapRingHom_def (f : R →+* S) :
    homflyMapRingHom f = AddMonoidAlgebra.mapRingHom ℤ (AddMonoidAlgebra.mapRingHom ℤ f) := rfl

/-- Coefficientwise action of `homflyMapRingHom f`. -/
@[simp, grind =] theorem coeff_homflyMapRingHom (f : R →+* S) (P : R[T;T⁻¹][T;T⁻¹]) (j k : ℤ) :
    ((homflyMapRingHom f P).coeff j).coeff k = f ((P.coeff j).coeff k) := by
  simp [homflyMapRingHom]

/-- `homflyMapRingHom` preserves the identity ring homomorphism. -/
@[simp] theorem homflyMapRingHom_id :
    homflyMapRingHom (RingHom.id R) = RingHom.id (R[T;T⁻¹][T;T⁻¹]) :=
  RingHom.ext fun P ↦ by ext j k; simp

/-- `homflyMapRingHom` is functorial under composition of ring homomorphisms. -/
theorem homflyMapRingHom_comp {U : Type*} [CommSemiring U] (g : S →+* U) (f : R →+* S) :
    homflyMapRingHom (g.comp f) = (homflyMapRingHom g).comp (homflyMapRingHom f) :=
  RingHom.ext fun P ↦ by ext j k; simp

/-- `homflyMapRingHom f` fixes outer Laurent monomials $a^j$. -/
@[simp, grind =] theorem homflyMapRingHom_T (f : R →+* S) (j : ℤ) :
    homflyMapRingHom f (T j) = T j := by
  rw [T, homflyMapRingHom_def, AddMonoidAlgebra.mapRingHom_single, map_one, T]

/-- Action of `homflyMapRingHom f` on outer constants `C p`. -/
theorem homflyMapRingHom_C (f : R →+* S) (p : R[T;T⁻¹]) :
    homflyMapRingHom f (C p) = C (AddMonoidAlgebra.mapRingHom ℤ f p) := by
  rw [← single_eq_C, homflyMapRingHom_def, AddMonoidAlgebra.mapRingHom_single, single_eq_C]

/-- `homflyMapRingHom f` fixes inner Laurent monomials $z^k$. -/
@[simp, grind =] theorem homflyMapRingHom_C_T (f : R →+* S) (k : ℤ) :
    homflyMapRingHom f (C (T k)) = C (T k) := by
  rw [homflyMapRingHom_C, T, AddMonoidAlgebra.mapRingHom_single, map_one, T]

/-- Injectivity of `homflyMapRingHom f` when $f$ is injective. -/
theorem homflyMapRingHom_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (homflyMapRingHom f) :=
  AddMonoidAlgebra.map_injective _ (AddMonoidAlgebra.map_injective _ hf)

/-- `homflyMapRingHom` commutes with `homflyMirrorEquiv`. -/
@[simp] theorem homflyMapRingHom_homflyMirrorEquiv {R' S' : Type*} [CommRing R'] [CommRing S']
    (f : R' →+* S') (P : R'[T;T⁻¹][T;T⁻¹]) :
    homflyMapRingHom f (homflyMirrorEquiv R' P) = homflyMirrorEquiv S' (homflyMapRingHom f P) := by
  ext j k
  rw [coeff_homflyMapRingHom, coeff_homflyMirrorEquiv, coeff_homflyMirrorEquiv, map_mul,
    map_pow, map_neg, map_one, coeff_homflyMapRingHom]

end CoefficientMap

/-- The integral HOMFLY–PT unknot factor $(a - a^{-1}) z^{-1}$ in
$\mathbb{Z}[z, z^{-1}][a, a^{-1}]$. -/
def intHomflyUnknot : ℤ[T;T⁻¹][T;T⁻¹] :=
  (LaurentPolynomial.T 1 -
    LaurentPolynomial.T (-1)) * LaurentPolynomial.C (LaurentPolynomial.T (-1))

private theorem intHomflyUnknot_def :
    intHomflyUnknot = (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) *
      LaurentPolynomial.C (LaurentPolynomial.T (-1)) := rfl

/-- Clearing the $z^{-1}$ factor in `intHomflyUnknot` yields $a - a^{-1}$. -/
theorem intHomflyUnknot_mul_C_T :
    intHomflyUnknot * LaurentPolynomial.C (LaurentPolynomial.T 1) =
      LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) := by
  rw [intHomflyUnknot_def, mul_assoc, ← map_mul, ← LaurentPolynomial.T_add]
  norm_num

/-- `intHomflyUnknot` is fixed by the mirror involution `homflyMirrorEquiv ℤ`. -/
@[simp] theorem homflyMirrorEquiv_intHomflyUnknot :
    homflyMirrorEquiv ℤ intHomflyUnknot = intHomflyUnknot := by
  rw [intHomflyUnknot_def, map_mul, map_sub, homflyMirrorEquiv_T, homflyMirrorEquiv_T,
    homflyMirrorEquiv_C_T]
  norm_num; ring

/-- Reducing `intHomflyUnknot` into any field $K$ yields `TauCeti.KnotTheory.homflyUnknot K`. -/
@[simp] theorem homflyMapRingHom_intHomflyUnknot (K : Type*) [Field K] :
    homflyMapRingHom (Int.castRingHom K) intHomflyUnknot = TauCeti.KnotTheory.homflyUnknot K := by
  rw [intHomflyUnknot_def, TauCeti.KnotTheory.homflyUnknot_def, map_mul, map_sub,
    homflyMapRingHom_T, homflyMapRingHom_T, homflyMapRingHom_C_T]

end BraidAndPolynomialOps

/-! ## Section 3: Hecke Trace Factorization, Skein Uniqueness, and Integral Lift -/

section SkeinAndIntegralMachinery

open BraidGroup LaurentPolynomial
open TauCeti.KnotTheory (homflyUnknot homflyUnknot_def homflySpecialization
  homflySpecialization_def homflySpecialization_jointly_injective jimboWeight_sum
  jimboWeight_sum_X_ne_zero)

private theorem exponentSum_castAdd {n : ℕ} (m : ℕ) (b : BraidGroup (n + 1)) :
    ArtinGroup.exponentSum _ (castAdd m b) = ArtinGroup.exponentSum _ b :=
  DFunLike.congr_fun (hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, castAdd_sigma, exponentSum_sigma, exponentSum_sigma] :
    (ArtinGroup.exponentSum (CoxeterMatrix.A (n + m + 1 - 1))).comp (castAdd m) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (n + 1 - 1))) b

private theorem exponentSum_natAdd (n : ℕ) {m : ℕ} (b : BraidGroup (m + 1)) :
    ArtinGroup.exponentSum _ (natAdd n b) = ArtinGroup.exponentSum _ b :=
  DFunLike.congr_fun (hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, natAdd_sigma, exponentSum_sigma, exponentSum_sigma] :
    (ArtinGroup.exponentSum (CoxeterMatrix.A (n + m + 1 - 1))).comp (natAdd n) =
      ArtinGroup.exponentSum (CoxeterMatrix.A (m + 1 - 1))) b

private theorem braidHom_castAdd {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ} (m : ℕ)
    (b : BraidGroup (n + 1)) :
    InfiniteTypeAHeckeAlgebra.braidHom R q (n + m + 1) (castAdd m b) =
      InfiniteTypeAHeckeAlgebra.braidHom R q (n + 1) b :=
  DFunLike.congr_fun (hom_ext fun i ↦ by simp :
    (InfiniteTypeAHeckeAlgebra.braidHom R q (n + m + 1)).comp (castAdd m) =
      InfiniteTypeAHeckeAlgebra.braidHom R q (n + 1)) b

private theorem coe_braidHom_natAdd {R : Type*} [CommRing R] {q : Rˣ} (n : ℕ) {m : ℕ}
    (b : BraidGroup (m + 1)) :
    (InfiniteTypeAHeckeAlgebra.braidHom R q (n + m + 1) (natAdd n b) :
        InfiniteTypeAHeckeAlgebra R q) =
      InfiniteTypeAHeckeAlgebra.shift R q n (InfiniteTypeAHeckeAlgebra.braidHom R q (m + 1) b) :=
  congrArg Units.val <| DFunLike.congr_fun (hom_ext fun i ↦ Units.ext (by simp [Nat.add_comm]) :
    (InfiniteTypeAHeckeAlgebra.braidHom R q (n + m + 1)).comp (natAdd n) =
      (Units.map (InfiniteTypeAHeckeAlgebra.shift R q n).toMonoidHom).comp
        (InfiniteTypeAHeckeAlgebra.braidHom R q (m + 1))) b

private theorem map_mul_shift_of_mem_stage_succ {R : Type*} [CommRing R] {q : Rˣ} {z : R}
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R}
    (hτ : InfiniteTypeAHeckeAlgebra.IsMarkovTrace z τ) {n : ℕ}
    {x : InfiniteTypeAHeckeAlgebra R q} (hx : x ∈ InfiniteTypeAHeckeAlgebra.stage R q (n + 1))
    (y : InfiniteTypeAHeckeAlgebra R q) :
    τ (x * InfiniteTypeAHeckeAlgebra.shift R q n y) = τ x * τ y := by
  let f : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R :=
    τ ∘ₗ LinearMap.mulLeft R x ∘ₗ (InfiniteTypeAHeckeAlgebra.shift R q n).toLinearMap
  have hf : ∀ w, f w = τ (x * InfiniteTypeAHeckeAlgebra.shift R q n w) := fun _ ↦ rfl
  refine (hf y).symm.trans <| LinearMap.mem_eqLocus.1 <| Submodule.eq_top_iff'.1
    (InfiniteTypeAHeckeAlgebra.eq_top_of_algebraMap_mem_of_mul_T_mul_mem
      (P := LinearMap.eqLocus f (τ x • τ))
      (fun r ↦ LinearMap.mem_eqLocus.2 (by
        simp [hf, Algebra.algebraMap_eq_smul_one, hτ.map_one, mul_comm]))
      (fun m ih d hd e he ↦ LinearMap.mem_eqLocus.2 ?_)) y
  have hd' : InfiniteTypeAHeckeAlgebra.shift R q n d ∈
      InfiniteTypeAHeckeAlgebra.stage R q (m + n + 1) :=
    InfiniteTypeAHeckeAlgebra.stage_mono (by omega)
      (InfiniteTypeAHeckeAlgebra.shift_mem_stage n hd)
  have he' : InfiniteTypeAHeckeAlgebra.shift R q n e ∈
      InfiniteTypeAHeckeAlgebra.stage R q (m + n + 1) :=
    InfiniteTypeAHeckeAlgebra.stage_mono (by omega)
      (InfiniteTypeAHeckeAlgebra.shift_mem_stage n he)
  have hde : τ (x * InfiniteTypeAHeckeAlgebra.shift R q n (d * e)) = τ x * τ (d * e) :=
    LinearMap.mem_eqLocus.1 (ih ((Subalgebra.mem_toSubmodule _).2 (mul_mem hd he)))
  rw [hf, LinearMap.smul_apply, smul_eq_mul]
  calc τ (x * InfiniteTypeAHeckeAlgebra.shift R q n (d * InfiniteTypeAHeckeAlgebra.T q m * e))
      = τ ((x * InfiniteTypeAHeckeAlgebra.shift R q n d) * InfiniteTypeAHeckeAlgebra.T q (m + n) *
          InfiniteTypeAHeckeAlgebra.shift R q n e) := by
        simp only [map_mul (InfiniteTypeAHeckeAlgebra.shift R q n),
          InfiniteTypeAHeckeAlgebra.shift_T, mul_assoc]
    _ = z * τ (InfiniteTypeAHeckeAlgebra.shift R q n e *
          (x * InfiniteTypeAHeckeAlgebra.shift R q n d)) :=
        hτ.map_mul_T_mul (mul_mem (InfiniteTypeAHeckeAlgebra.stage_mono (by omega) hx) hd') he'
    _ = z * τ (x * InfiniteTypeAHeckeAlgebra.shift R q n (d * e)) := by
        rw [hτ.map_mul_comm, mul_assoc, ← map_mul (InfiniteTypeAHeckeAlgebra.shift R q n)]
    _ = τ x * τ (d * InfiniteTypeAHeckeAlgebra.T q m * e) := by
        rw [hde, hτ.map_mul_comm d e, hτ.map_mul_T_mul hd he, mul_left_comm]

private theorem heckeTrace_connectedSum {R : Type*} [CommRing R] {q : Rˣ} {z : R}
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R}
    (hτ : InfiniteTypeAHeckeAlgebra.IsMarkovTrace z τ) (C : R) (l : Rˣ)
    (β₁ β₂ : MarkovBraid) :
    (markovConnectedSum β₁ β₂).heckeTrace τ C l = β₁.heckeTrace τ C l * β₂.heckeTrace τ C l := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  simp only [markovConnectedSum_mk, MarkovBraid.heckeTrace_def, map_mul, exponentSum_castAdd,
    exponentSum_natAdd, toAdd_mul, zpow_add, Units.val_mul, pow_add, braidHom_castAdd,
    coe_braidHom_natAdd]
  rw [map_mul_shift_of_mem_stage_succ hτ (InfiniteTypeAHeckeAlgebra.braidHom_mem_stage b₁)]; ring

private theorem heckeTrace_disjointUnion {R : Type*} [CommRing R] {q : Rˣ} {z : R}
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R}
    (hτ : InfiniteTypeAHeckeAlgebra.IsMarkovTrace z τ) (C : R) (l : Rˣ)
    (β₁ β₂ : MarkovBraid) :
    (markovDisjointUnion β₁ β₂).heckeTrace τ C l =
      C * β₁.heckeTrace τ C l * β₂.heckeTrace τ C l := by
  rcases β₁ with ⟨n, b₁⟩; rcases β₂ with ⟨m, b₂⟩
  simp only [markovDisjointUnion_mk, MarkovBraid.heckeTrace_def, map_mul, exponentSum_castAdd,
    exponentSum_strandIncl, exponentSum_natAdd, toAdd_mul, zpow_add, Units.val_mul, pow_add,
    pow_one, braidHom_castAdd, InfiniteTypeAHeckeAlgebra.braidHom_strandIncl, coe_braidHom_natAdd]
  rw [hτ.map_mul_shift (InfiniteTypeAHeckeAlgebra.braidHom_mem_stage b₁)]; ring

private theorem eq_reducedHomfly_of_skein {K : Type*} [Field K]
    {F : MarkovBraid → K[T;T⁻¹][T;T⁻¹]} (hF : ∀ β γ, MarkovEquiv β γ → F β = F γ)
    (hFs : ∀ n (c : BraidGroup (n + 1)) (i : Fin n),
      T 1 * F ⟨n, sigma (n := n + 1) i * c⟩ - T (-1) * F ⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ =
        C (T 1) * F ⟨n, c⟩)
    (hFι : ∀ n (b : BraidGroup (n + 1)), F ⟨n + 1, strandIncl b⟩ = homflyUnknot K * F ⟨n, b⟩)
    (h₁ : F ⟨0, 1⟩ = 1) : F = fun β ↦ β.reducedHomfly K :=
  MarkovBraid.eq_of_skein (genericUnit K[T;T⁻¹]) (C (T 1)) (homflyUnknot K) hF
    (fun _ _ h ↦ h.reducedHomfly_eq K)
    (fun n c i ↦ by simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv] using hFs n c i)
    (fun n c i ↦ by
      simpa only [smul_eq_mul, genericUnit_val, genericUnit_inv, one_mul] using
        MarkovBraid.reducedHomfly_skein K 1 c i)
    (fun n b ↦ by simpa only [smul_eq_mul] using hFι n b)
    (fun n b ↦ by simpa only [smul_eq_mul] using MarkovBraid.reducedHomfly_strandIncl K b)
    (h₁.trans (by rw [MarkovBraid.reducedHomfly_one, pow_zero]))

/-- General unit-parameter non-vacuity of the Ocneanu normalization equations: whenever
$u = q - q^{-1}$ and $v = a - a^{-1}$ are units, the parameters $\zeta = a u v^{-1}$,
$C = v u^{-1}$, and $l = a^{-1}$ satisfy $C l \zeta = 1$ and
$C l^{-1} (\zeta - (q - q^{-1})) = 1$. -/
theorem ocneanu_normalization_of_units {R : Type*} [CommRing R] (q a u v : Rˣ)
    (hu : (u : R) = (q : R) - ↑q⁻¹) (hv : (v : R) = (a : R) - ↑a⁻¹) :
    ((v : R) * ↑u⁻¹) * (↑(a⁻¹) : R) * ((a : R) * (u : R) * ↑v⁻¹) = 1 ∧
      ((v : R) * ↑u⁻¹) * (↑(a⁻¹)⁻¹ : R) *
        (((a : R) * (u : R) * ↑v⁻¹) - ((q : R) - ↑q⁻¹)) = 1 := by
  constructor
  · linear_combination ((v : R) * ↑v⁻¹) * ((u : R) * ↑u⁻¹) * a.mul_inv +
      ((v : R) * ↑v⁻¹) * u.mul_inv + v.mul_inv
  · rw [inv_inv, ← hu]
    have hv' : (a : R) - (v : R) = ↑a⁻¹ := by linear_combination -hv
    linear_combination (a : R) * (a : R) * ((v : R) * ↑v⁻¹) * u.mul_inv +
      (a : R) * (a : R) * v.mul_inv - (a : R) * (v : R) * u.mul_inv + (a : R) * hv' + a.mul_inv

/-- **Bridge between `MarkovBraid.reducedHomfly` and the Jones–Ocneanu Hecke trace.** Evaluating
`β.reducedHomfly K` at $(z, a) = (u, a)$ with $u = q - q^{-1}$ and $v = a - a^{-1}$ equals
`β.heckeTrace (InfiniteTypeAHeckeAlgebra.ocneanuTrace R q (a * u * v⁻¹)) (v * u⁻¹) a⁻¹`. -/
theorem eval₂_reducedHomfly_eq_heckeTrace_ocneanuTrace {K R : Type*}
    [Field K] [CommRing R] (β : MarkovBraid) (φ : K →+* R) (q a u v : Rˣ)
    (hu : (u : R) = (q : R) - ↑q⁻¹) (hv : (v : R) = (a : R) - ↑a⁻¹) :
    eval₂ (eval₂ φ u) a (β.reducedHomfly K) =
      β.heckeTrace (InfiniteTypeAHeckeAlgebra.ocneanuTrace R q ((a : R) * (u : R) * ↑v⁻¹))
        ((v : R) * ↑u⁻¹) a⁻¹ := by
  obtain ⟨hpos, hneg⟩ := ocneanu_normalization_of_units q a u v hu hv
  let ev : K[T;T⁻¹][T;T⁻¹] →+* R := eval₂ (eval₂ φ u) a
  have hevU : ev (homflyUnknot K) = (v : R) * ↑u⁻¹ := by
    simp only [ev, homflyUnknot_def, map_mul, map_sub, eval₂_T, eval₂_C, zpow_one,
      zpow_neg_one, ← hv]
  refine congrFun (MarkovBraid.eq_heckeTrace_of_skein
    (InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace ((a : R) * (u : R) * ↑v⁻¹)) hpos hneg
    (F := fun γ ↦ ev (γ.reducedHomfly K)) (fun _ _ h ↦ congrArg ev (h.reducedHomfly_eq K))
    (fun n c i ↦ ?_) (fun n b ↦ by simp only [MarkovBraid.reducedHomfly_strandIncl, map_mul, hevU])
    (by simp [ev, MarkovBraid.reducedHomfly_one])) β
  simpa only [ev, one_mul, inv_inv, ← hu, map_sub, map_mul, eval₂_T, eval₂_C, zpow_one,
    zpow_neg_one] using congrArg ev (MarkovBraid.reducedHomfly_skein K 1 c i)

private theorem ratFunc_X_pow_succ_sub_inv_ne_zero (K : Type*) [Field K] (N : ℕ) :
    (((Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero ^ (N + 1) : (RatFunc K)ˣ) :
        RatFunc K) -
      ↑(Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero ^ (N + 1))⁻¹) ≠ 0 := by
  let q : (RatFunc K)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hsum := jimboWeight_sum (N := N + 1) q
  rw [inv_pow] at hsum; rw [← hsum]
  exact mul_ne_zero (by simpa [q] using (transcendental_ratFunc_X_sub_inv K).ne_zero)
    (jimboWeight_sum_X_ne_zero N)

private theorem homflySpecialization_reducedHomfly_eq_heckeTrace (K : Type*) [Field K] (N : ℕ)
    (β : MarkovBraid) :
    let q : (RatFunc K)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let a : (RatFunc K)ˣ := q ^ (N + 1)
    let u : (RatFunc K)ˣ :=
      Units.mk0 (RatFunc.X - RatFunc.X⁻¹) (transcendental_ratFunc_X_sub_inv K).ne_zero
    let v : (RatFunc K)ˣ := Units.mk0 ((a : RatFunc K) - ↑a⁻¹)
      (ratFunc_X_pow_succ_sub_inv_ne_zero K N)
    homflySpecialization K (N + 1) (β.reducedHomfly K) =
      β.heckeTrace (InfiniteTypeAHeckeAlgebra.ocneanuTrace (RatFunc K) q
          ((a : RatFunc K) * (u : RatFunc K) * ↑v⁻¹))
        ((v : RatFunc K) * ↑u⁻¹) a⁻¹ := by
  intro q a u v; rw [homflySpecialization_def]
  exact eval₂_reducedHomfly_eq_heckeTrace_ocneanuTrace β (algebraMap K (RatFunc K)) q a u v
    (by simp [q, u]) rfl

private def intLiftMap (n : ℕ) :
    MonoidAlgebra (ℤ[T;T⁻¹]) (BraidGroup (n + 1)) →+ ℚ[T;T⁻¹][T;T⁻¹] :=
  MonoidAlgebra.liftNC
    (C.comp (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ))).toAddMonoidHom
    fun g : BraidGroup (n + 1) ↦
      T (Multiplicative.toAdd (ArtinGroup.exponentSum _ g)) * MarkovBraid.reducedHomfly ℚ ⟨n, g⟩

private theorem intLiftMap_single (n : ℕ) (g : BraidGroup (n + 1)) (r : ℤ[T;T⁻¹]) :
    intLiftMap n (MonoidAlgebra.single g r) =
      C (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) r) *
        (T (Multiplicative.toAdd (ArtinGroup.exponentSum _ g)) *
          MarkovBraid.reducedHomfly ℚ ⟨n, g⟩) := by
  rw [intLiftMap, MonoidAlgebra.liftNC_single]; rfl

private theorem intLiftMap_smul (n : ℕ) (r : ℤ[T;T⁻¹])
    (x : MonoidAlgebra (ℤ[T;T⁻¹]) (BraidGroup (n + 1))) :
    intLiftMap n (r • x) =
      C (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) r) * intLiftMap n x := by
  induction x using MonoidAlgebra.induction_on generalizing r with
  | of g =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', intLiftMap_single, intLiftMap_single,
      map_mul, map_mul, mul_assoc]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]
  | smul s x hx => rw [smul_smul, hx, hx, map_mul, map_mul, mul_assoc]

private def intRealizable (n : ℕ) :
    Submodule (ℤ[T;T⁻¹]) (MonoidAlgebra (ℤ[T;T⁻¹]) (BraidGroup (n + 1))) where
  carrier := {x | intLiftMap n x ∈ Set.range (homflyMapRingHom (Int.castRingHom ℚ))}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro x y ⟨P, hP⟩ ⟨Q, hQ⟩; exact ⟨P + Q, by rw [map_add, map_add, hP, hQ]⟩
  smul_mem' := by
    rintro r x ⟨P, hP⟩
    exact ⟨C r * P, by rw [intLiftMap_smul, ← hP, map_mul, homflyMapRingHom_C]⟩

private theorem T_writhe_mul_reducedHomfly_rat_mem_range :
    ∀ (n : ℕ) (g : BraidGroup (n + 1)),
      T (Multiplicative.toAdd (ArtinGroup.exponentSum _ g)) * MarkovBraid.reducedHomfly ℚ ⟨n, g⟩ ∈
        Set.range (homflyMapRingHom (Int.castRingHom ℚ))
  | 0, g => by
    rw [eq_one_of_le_one le_rfl g, map_one, toAdd_one, T_zero, one_mul,
      MarkovBraid.reducedHomfly_one, pow_zero]
    exact ⟨1, map_one _⟩
  | n + 1, g => by
    -- Step 1: Reduce to containment of the strand-inclusion span and Hecke skein submodule.
    suffices h : strandSpan (ℤ[T;T⁻¹]) n ⊔ heckeSkein (ℤ[T;T⁻¹]) (T 1) (n + 2) ≤
        intRealizable (n + 1) by
      rw [strandSpan_sup_heckeSkein_eq_top] at h
      have hg : intLiftMap (n + 1) (MonoidAlgebra.single g (1 : ℤ[T;T⁻¹])) ∈
          Set.range (homflyMapRingHom (Int.castRingHom ℚ)) := h Submodule.mem_top
      rwa [intLiftMap_single, map_one, map_one, one_mul] at hg
    refine sup_le ((strandSpan_le_iff _).mpr ⟨fun d ↦ ?_, fun d e ↦ ?_⟩)
      ((heckeSkein_le_iff _ _).mpr fun b c i ↦ ?_)
    -- Step 2: Strand-included generators `strandIncl d` and `strandIncl d * σ_n * strandIncl e`.
    · obtain ⟨P, hP⟩ := T_writhe_mul_reducedHomfly_rat_mem_range n d
      refine ⟨intHomflyUnknot * P, ?_⟩; change _ = intLiftMap (n + 1) _
      rw [intLiftMap_single, map_one, map_one, one_mul, exponentSum_strandIncl,
        MarkovBraid.reducedHomfly_strandIncl, mul_left_comm, ← hP, map_mul,
        homflyMapRingHom_intHomflyUnknot]
    · obtain ⟨P, hP⟩ := T_writhe_mul_reducedHomfly_rat_mem_range n (e * d)
      refine ⟨T 1 * P, ?_⟩; change _ = intLiftMap (n + 1) _
      rw [intLiftMap_single, map_one, map_one, one_mul]
      have hmeq := markovEquiv_strandIncl_mul_sigma_last_mul_strandIncl d e
      have hw : Multiplicative.toAdd (ArtinGroup.exponentSum _
          (strandIncl d * sigma (n := n + 2) (Fin.last n) * strandIncl e)) =
          1 + Multiplicative.toAdd (ArtinGroup.exponentSum _ (e * d)) := by
        simp only [map_mul, toAdd_mul, exponentSum_strandIncl, exponentSum_sigma, toAdd_ofAdd]; ring
      rw [hmeq.reducedHomfly_eq ℚ, hw, T_add, mul_assoc, ← hP, map_mul, homflyMapRingHom_T]
    -- Step 3: Hecke skein relators map to zero via the HOMFLY–PT skein relation.
    · refine ⟨0, ?_⟩; change _ = intLiftMap (n + 1) _
      rw [map_zero, heckeRelator_def, map_sub, map_sub, intLiftMap_single, intLiftMap_single,
        intLiftMap_single, map_one, map_one, one_mul, one_mul]
      have hCT : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (T 1) = T 1 := by
        rw [T, AddMonoidAlgebra.mapRingHom_single, map_one, T]
      have hwp : Multiplicative.toAdd (ArtinGroup.exponentSum _
          (b * sigma (n := n + 2) i * c)) =
          Multiplicative.toAdd (ArtinGroup.exponentSum _ (b * c)) + 1 := by
        simp only [map_mul, toAdd_mul, exponentSum_sigma, toAdd_ofAdd]; ring
      have hwn : Multiplicative.toAdd (ArtinGroup.exponentSum _
          (b * (sigma (n := n + 2) i)⁻¹ * c)) =
          Multiplicative.toAdd (ArtinGroup.exponentSum _ (b * c)) + (-1) := by
        simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, exponentSum_sigma, toAdd_ofAdd]; ring
      rw [hCT, hwp, hwn, T_add, T_add]
      linear_combination -T (Multiplicative.toAdd (ArtinGroup.exponentSum _ (b * c))) *
        MarkovBraid.reducedHomfly_skein ℚ b c i

/-- Existence and uniqueness of an integral lift in $\mathbb{Z}[z, z^{-1}][a, a^{-1}]$ of the
rational HOMFLY–PT polynomial `β.reducedHomfly ℚ`. -/
theorem existsUnique_homflyMapRingHom_eq_reducedHomfly_rat (β : MarkovBraid) :
    ∃! P : ℤ[T;T⁻¹][T;T⁻¹], homflyMapRingHom (Int.castRingHom ℚ) P = β.reducedHomfly ℚ := by
  rcases β with ⟨n, g⟩
  obtain ⟨Q, hQ⟩ := T_writhe_mul_reducedHomfly_rat_mem_range n g
  refine ⟨T (-Multiplicative.toAdd (ArtinGroup.exponentSum _ g)) * Q, ?_, fun P hP ↦ ?_⟩
  · dsimp only
    rw [map_mul, homflyMapRingHom_T, hQ, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]
  · apply homflyMapRingHom_injective (f := Int.castRingHom ℚ) Int.cast_injective
    rw [hP, map_mul, homflyMapRingHom_T, hQ, ← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul]

end SkeinAndIntegralMachinery

/-! ## Section 4: Universal Integral HOMFLY–PT Polynomial and Symmetries -/

section HomflyPolynomial

open BraidGroup LaurentPolynomial
open TauCeti.KnotTheory (homflyUnknot homflyUnknot_def homflySpecialization
  homflySpecialization_def homflySpecialization_jointly_injective)

/-- The universal integral unknot-normalized HOMFLY–PT polynomial of a Markov braid, valued in
$\mathbb{Z}[z, z^{-1}][a, a^{-1}]$. -/
def intHomflyPoly (β : MarkovBraid) : ℤ[T;T⁻¹][T;T⁻¹] :=
  (existsUnique_homflyMapRingHom_eq_reducedHomfly_rat β).choose

/-- Base change of `intHomflyPoly β` along `ℤ → ℚ` recovers `β.reducedHomfly ℚ`. -/
theorem homflyMapRingHom_intHomflyPoly_rat (β : MarkovBraid) :
    homflyMapRingHom (Int.castRingHom ℚ) (intHomflyPoly β) = β.reducedHomfly ℚ :=
  (existsUnique_homflyMapRingHom_eq_reducedHomfly_rat β).choose_spec.1

/-- Characterization of `intHomflyPoly β` as the unique integral lift of `β.reducedHomfly ℚ`. -/
theorem intHomflyPoly_eq_iff_rat {β : MarkovBraid} {P : ℤ[T;T⁻¹][T;T⁻¹]} :
    intHomflyPoly β = P ↔ homflyMapRingHom (Int.castRingHom ℚ) P = β.reducedHomfly ℚ := by
  rw [← homflyMapRingHom_intHomflyPoly_rat β,
    (homflyMapRingHom_injective Int.cast_injective).eq_iff, eq_comm]

/-- Markov-equivalence invariance of `intHomflyPoly`. -/
theorem intHomflyPoly_eq_of_markovEquiv {β γ : MarkovBraid} (h : MarkovEquiv β γ) :
    intHomflyPoly β = intHomflyPoly γ := by
  rw [intHomflyPoly_eq_iff_rat, homflyMapRingHom_intHomflyPoly_rat, h.reducedHomfly_eq ℚ]

/-- Universal integral HOMFLY–PT skein identity $a P(L_+) - a^{-1} P(L_-) = z P(L_0)$ for
`intHomflyPoly`. -/
theorem intHomflyPoly_skein {n : ℕ} (b c : BraidGroup (n + 1)) (i : Fin n) :
    T 1 * intHomflyPoly ⟨n, b * sigma (n := n + 1) i * c⟩ -
        T (-1) * intHomflyPoly ⟨n, b * (sigma (n := n + 1) i)⁻¹ * c⟩ =
      C (T 1) * intHomflyPoly ⟨n, b * c⟩ := by
  apply homflyMapRingHom_injective (f := Int.castRingHom ℚ) Int.cast_injective
  simpa only [map_sub, map_mul, homflyMapRingHom_T, homflyMapRingHom_C_T,
    homflyMapRingHom_intHomflyPoly_rat] using MarkovBraid.reducedHomfly_skein ℚ b c i

/-- Adding a disjoint uncrossed strand multiplies `intHomflyPoly` by `intHomflyUnknot`. -/
theorem intHomflyPoly_strandIncl {n : ℕ} (b : BraidGroup (n + 1)) :
    intHomflyPoly ⟨n + 1, strandIncl b⟩ = intHomflyUnknot * intHomflyPoly ⟨n, b⟩ := by
  rw [intHomflyPoly_eq_iff_rat, map_mul, homflyMapRingHom_intHomflyUnknot,
    homflyMapRingHom_intHomflyPoly_rat, MarkovBraid.reducedHomfly_strandIncl]

/-- Integral HOMFLY–PT polynomial of the `(n + 1)`-component trivial braid `⟨n, 1⟩`. -/
theorem intHomflyPoly_one (n : ℕ) : intHomflyPoly ⟨n, 1⟩ = intHomflyUnknot ^ n := by
  rw [intHomflyPoly_eq_iff_rat, map_pow, homflyMapRingHom_intHomflyUnknot,
    MarkovBraid.reducedHomfly_one]

/-- Integral HOMFLY–PT polynomial of any $1$-strand braid is $1$. -/
theorem intHomflyPoly_one_strand (b : BraidGroup 1) : intHomflyPoly ⟨0, b⟩ = 1 := by
  rw [eq_one_of_le_one le_rfl b, intHomflyPoly_one, pow_zero]

/-- Coefficient functoriality from $\mathbb{Z}$ to any field $K$. -/
theorem homflyMapRingHom_intHomflyPoly (K : Type*) [Field K] (β : MarkovBraid) :
    homflyMapRingHom (Int.castRingHom K) (intHomflyPoly β) = β.reducedHomfly K := by
  refine congrFun (eq_reducedHomfly_of_skein
    (K := K) (F := fun γ ↦ homflyMapRingHom (Int.castRingHom K) (intHomflyPoly γ))
    (fun _ _ h ↦ congrArg _ (intHomflyPoly_eq_of_markovEquiv h))
    (fun n c i ↦ by
      simpa only [one_mul, map_sub, map_mul, homflyMapRingHom_T, homflyMapRingHom_C_T] using
        congrArg (homflyMapRingHom (Int.castRingHom K)) (intHomflyPoly_skein 1 c i))
    (fun n b ↦ by rw [intHomflyPoly_strandIncl, map_mul, homflyMapRingHom_intHomflyUnknot])
    (by rw [intHomflyPoly_one_strand, map_one])) β

/-- **Integral Ocneanu–Hecke bridge over an arbitrary commutative ring $R$.** Evaluating
`intHomflyPoly β` at $(z, a) = (u, a)$ with $u = q - q^{-1}$ and $v = a - a^{-1}$ equals
`β.heckeTrace (InfiniteTypeAHeckeAlgebra.ocneanuTrace R q (a * u * v⁻¹)) (v * u⁻¹) a⁻¹`. -/
theorem eval₂_intHomflyPoly_eq_heckeTrace_ocneanuTrace {R : Type*} [CommRing R]
    (β : MarkovBraid) (q a u v : Rˣ)
    (hu : (u : R) = (q : R) - ↑q⁻¹) (hv : (v : R) = (a : R) - ↑a⁻¹) :
    eval₂ (eval₂ (Int.castRingHom R) u) a (intHomflyPoly β) =
      β.heckeTrace (InfiniteTypeAHeckeAlgebra.ocneanuTrace R q ((a : R) * (u : R) * ↑v⁻¹))
        ((v : R) * ↑u⁻¹) a⁻¹ := by
  obtain ⟨hpos, hneg⟩ := ocneanu_normalization_of_units q a u v hu hv
  let ev : ℤ[T;T⁻¹][T;T⁻¹] →+* R := eval₂ (eval₂ (Int.castRingHom R) u) a
  have hevU : ev intHomflyUnknot = (v : R) * ↑u⁻¹ := by
    simp only [ev, intHomflyUnknot_def, map_mul, map_sub, eval₂_T, eval₂_C, zpow_one,
      zpow_neg_one, ← hv]
  refine congrFun (MarkovBraid.eq_heckeTrace_of_skein
    (InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace ((a : R) * (u : R) * ↑v⁻¹)) hpos hneg
    (F := fun γ ↦ ev (intHomflyPoly γ))
    (fun _ _ h ↦ congrArg ev (intHomflyPoly_eq_of_markovEquiv h)) (fun n c i ↦ ?_)
    (fun n b ↦ by simp only [intHomflyPoly_strandIncl, map_mul, hevU])
    (by simp [ev, intHomflyPoly_one_strand])) β
  simpa only [ev, one_mul, inv_inv, ← hu, map_sub, map_mul, eval₂_T, eval₂_C, zpow_one,
    zpow_neg_one] using congrArg ev (intHomflyPoly_skein 1 c i)

/-! ### Multiplicativity and symmetries under knot operations -/

/-- Multiplicativity of `MarkovBraid.reducedHomfly` under connected sum of Markov braids. -/
theorem reducedHomfly_connectedSum (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    (markovConnectedSum β₁ β₂).reducedHomfly K = β₁.reducedHomfly K * β₂.reducedHomfly K := by
  apply homflySpecialization_jointly_injective K; funext N
  change homflySpecialization K (N + 1) ((markovConnectedSum β₁ β₂).reducedHomfly K) =
    homflySpecialization K (N + 1) (β₁.reducedHomfly K * β₂.reducedHomfly K)
  rw [map_mul, homflySpecialization_reducedHomfly_eq_heckeTrace,
    homflySpecialization_reducedHomfly_eq_heckeTrace,
    homflySpecialization_reducedHomfly_eq_heckeTrace]
  exact heckeTrace_connectedSum (InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace _) _ _ β₁ β₂

/-- Multiplicativity of `intHomflyPoly` under connected sum of Markov braids. -/
theorem intHomflyPoly_connectedSum (β₁ β₂ : MarkovBraid) :
    intHomflyPoly (markovConnectedSum β₁ β₂) = intHomflyPoly β₁ * intHomflyPoly β₂ := by
  rw [intHomflyPoly_eq_iff_rat, map_mul, homflyMapRingHom_intHomflyPoly_rat,
    homflyMapRingHom_intHomflyPoly_rat]
  exact (reducedHomfly_connectedSum ℚ β₁ β₂).symm

/-- Disjoint-union formula for `MarkovBraid.reducedHomfly`. -/
theorem reducedHomfly_disjointUnion (K : Type*) [Field K] (β₁ β₂ : MarkovBraid) :
    (markovDisjointUnion β₁ β₂).reducedHomfly K =
      homflyUnknot K * β₁.reducedHomfly K * β₂.reducedHomfly K := by
  apply homflySpecialization_jointly_injective K; funext N
  change homflySpecialization K (N + 1) ((markovDisjointUnion β₁ β₂).reducedHomfly K) =
    homflySpecialization K (N + 1) (homflyUnknot K * β₁.reducedHomfly K * β₂.reducedHomfly K)
  have hU : homflySpecialization K (N + 1) (homflyUnknot K) =
      ((Units.mk0 _ (ratFunc_X_pow_succ_sub_inv_ne_zero K N) : (RatFunc K)ˣ) : RatFunc K) *
        ↑(Units.mk0 (RatFunc.X - RatFunc.X⁻¹)
          (transcendental_ratFunc_X_sub_inv K).ne_zero)⁻¹ := by
    rw [homflySpecialization_def, homflyUnknot_def, map_mul, map_sub, eval₂_T, eval₂_T,
      eval₂_C, eval₂_T, zpow_one, zpow_neg_one, zpow_neg_one]
    rfl
  rw [map_mul, map_mul, hU, homflySpecialization_reducedHomfly_eq_heckeTrace,
    homflySpecialization_reducedHomfly_eq_heckeTrace,
    homflySpecialization_reducedHomfly_eq_heckeTrace]
  exact heckeTrace_disjointUnion (InfiniteTypeAHeckeAlgebra.isMarkovTrace_ocneanuTrace _) _ _ β₁ β₂

/-- Disjoint-union formula for `intHomflyPoly`. -/
theorem intHomflyPoly_disjointUnion (β₁ β₂ : MarkovBraid) :
    intHomflyPoly (markovDisjointUnion β₁ β₂) =
      intHomflyUnknot * intHomflyPoly β₁ * intHomflyPoly β₂ := by
  rw [intHomflyPoly_eq_iff_rat, map_mul, map_mul, homflyMapRingHom_intHomflyUnknot,
    homflyMapRingHom_intHomflyPoly_rat, homflyMapRingHom_intHomflyPoly_rat]
  exact (reducedHomfly_disjointUnion ℚ β₁ β₂).symm

/-- Mirror-reflection identity for `MarkovBraid.reducedHomfly`:
$a \mapsto a^{-1}$, $z \mapsto -z$. -/
theorem reducedHomfly_mirror (K : Type*) [Field K] (β : MarkovBraid) :
    (markovMirror β).reducedHomfly K = homflyMirrorEquiv K (β.reducedHomfly K) := by
  have h := eq_reducedHomfly_of_skein
    (F := fun γ ↦ homflyMirrorEquiv K ((markovMirror γ).reducedHomfly K))
    (fun _ _ h ↦ congrArg (homflyMirrorEquiv K) ((markovEquiv_mirror h).reducedHomfly_eq K))
    (fun n c i ↦ ?_)
    (fun n b ↦ by
      rw [markovMirror_mk, braidMirror_strandIncl, MarkovBraid.reducedHomfly_strandIncl,
        map_mul, homflyMirrorEquiv_homflyUnknot, markovMirror_mk])
    (by simp [MarkovBraid.reducedHomfly_one])
  · simpa only [homflyMirrorEquiv_apply_apply] using congrArg (homflyMirrorEquiv K) (congrFun h β)
  · have hsk := congrArg (homflyMirrorEquiv K)
      (MarkovBraid.reducedHomfly_skein K 1 (braidMirror c) i)
    rw [one_mul, one_mul, one_mul, map_sub, map_mul, map_mul, map_mul, homflyMirrorEquiv_T,
      homflyMirrorEquiv_T, homflyMirrorEquiv_C_T] at hsk
    norm_num at hsk; simp only [markovMirror_mk, map_mul, map_inv, braidMirror_sigma, inv_inv]
    linear_combination -hsk

/-- Mirror-reflection identity for `intHomflyPoly`. -/
theorem intHomflyPoly_mirror (β : MarkovBraid) :
    intHomflyPoly (markovMirror β) = homflyMirrorEquiv ℤ (intHomflyPoly β) := by
  rw [intHomflyPoly_eq_iff_rat, homflyMapRingHom_homflyMirrorEquiv,
    homflyMapRingHom_intHomflyPoly_rat]
  exact (reducedHomfly_mirror ℚ β).symm

/-- Orientation-reversal invariance of `MarkovBraid.reducedHomfly`. -/
theorem reducedHomfly_reverse (K : Type*) [Field K] (β : MarkovBraid) :
    (markovReverse β).reducedHomfly K = β.reducedHomfly K := by
  exact congrFun (eq_reducedHomfly_of_skein (F := fun γ ↦ (markovReverse γ).reducedHomfly K)
    (fun _ _ h ↦ (markovEquiv_reverse h).reducedHomfly_eq K)
    (fun n c i ↦ by
      rw [markovReverse_mk, markovReverse_mk, markovReverse_mk, braidReverse_mul,
        braidReverse_mul, braidReverse_inv, braidReverse_sigma,
        (markovEquiv_reverse_mul_sigma c i).reducedHomfly_eq K,
        (markovEquiv_reverse_mul_sigma_inv c i).reducedHomfly_eq K]
      simpa only [one_mul] using MarkovBraid.reducedHomfly_skein K 1 (braidReverse c) i)
    (fun n b ↦ by
      rw [markovReverse_mk, braidReverse_strandIncl, MarkovBraid.reducedHomfly_strandIncl,
        markovReverse_mk])
    (by simp [MarkovBraid.reducedHomfly_one])) β

/-- Orientation-reversal invariance of `intHomflyPoly`. -/
theorem intHomflyPoly_reverse (β : MarkovBraid) :
    intHomflyPoly (markovReverse β) = intHomflyPoly β := by
  rw [intHomflyPoly_eq_iff_rat, homflyMapRingHom_intHomflyPoly_rat]
  exact (reducedHomfly_reverse ℚ β).symm

end HomflyPolynomial

/-! ## Section 5: Concrete Computations and Chirality Separation -/

section ConcreteComputations

open BraidGroup LaurentPolynomial
open TauCeti.KnotTheory (homflyUnknot homflyUnknot_def)

/-- The integral HOMFLY–PT polynomial of the unknot is $1$. -/
@[simp] theorem intHomflyPoly_unknot : intHomflyPoly ⟨0, 1⟩ = 1 :=
  intHomflyPoly_one_strand 1

/-- Reduced HOMFLY–PT polynomial of the right-handed trefoil:
$P(3_1) = a^{-2} z^2 + 2 a^{-2} - a^{-4}$. -/
theorem reducedHomfly_rightTrefoil (K : Type*) [Field K] :
    (twoStrandBraid 3).reducedHomfly K = T (-2) * C (T 2) + 2 * T (-2) - T (-4) := by
  change (⟨1, sigma 0 ^ (3 : ℤ)⟩ : MarkovBraid).reducedHomfly K = _
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast,
    MarkovBraid.reducedHomfly_sigma_pow_three]

/-- Reduced HOMFLY–PT polynomial of the left-handed trefoil:
$P(\overline{3_1}) = a^2 z^2 + 2 a^2 - a^4$. -/
theorem reducedHomfly_leftTrefoil (K : Type*) [Field K] :
    (twoStrandBraid (-3)).reducedHomfly K = T 2 * C (T 2) + 2 * T 2 - T 4 := by
  rw [← markovMirror_twoStrandBraid, reducedHomfly_mirror, reducedHomfly_rightTrefoil]
  simp only [map_sub, map_add, map_mul, map_ofNat, homflyMirrorEquiv_T, homflyMirrorEquiv_C_T]
  norm_num

/-- Reduced HOMFLY–PT polynomial of the figure-eight knot $4_1$:
$P(4_1) = a^2 + a^{-2} - z^2 - 1$. -/
theorem reducedHomfly_figureEight (K : Type*) [Field K] :
    figureEightBraid.reducedHomfly K = T 2 + T (-2) - C (T 2) - 1 := by
  -- Step 1: Apply the HOMFLY–PT skein relation at the first negative crossing `σ₁⁻¹`.
  have hsk := MarkovBraid.reducedHomfly_skein K (sigma (n := 3) 0) (sigma 0 * (sigma 1)⁻¹) 1
  have hs : strandIncl (sigma (n := 2) 0) = sigma (n := 3) 0 := strandIncl_sigma 0
  have hl : sigma (n := 3) (Fin.last 1) = sigma 1 := rfl
  -- Step 2: Identify the positive resolution with the unknot via braid relation + stabilization.
  have hpos_eq : sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹) =
      sigma 1 * (strandIncl (sigma (n := 2) 0) * sigma (Fin.last 1)) * (sigma 1)⁻¹ := by
    rw [hs, hl, ← mul_assoc (sigma 0 * sigma 1) (sigma 0), sigma_braid (Or.inl rfl)]; group
  have hpos : MarkovBraid.reducedHomfly K
      ⟨2, sigma (n := 3) 0 * sigma 1 * (sigma 0 * (sigma 1)⁻¹)⟩ = 1 := by
    rw [hpos_eq, ((IsMarkovMove.conj _ _).markovEquiv.trans
      (IsMarkovMove.stabilize _).markovEquiv).reducedHomfly_eq K, MarkovBraid.reducedHomfly_sigma]
  have hneg : MarkovBraid.reducedHomfly K
      ⟨2, sigma (n := 3) 0 * (sigma 1)⁻¹ * (sigma 0 * (sigma 1)⁻¹)⟩ =
      figureEightBraid.reducedHomfly K := by
    change MarkovBraid.reducedHomfly K ⟨2, _⟩ = MarkovBraid.reducedHomfly K ⟨2, _⟩
    congr 2; group
  -- Step 3: Destabilize the zero resolution to the Hopf link `σ₀^2` and solve for `P(4₁)`.
  have hzero : MarkovBraid.reducedHomfly K ⟨2, sigma (n := 3) 0 * (sigma 0 * (sigma 1)⁻¹)⟩ =
      T (-1) * C (T 1) + T (-2) * homflyUnknot K := by
    have hzero_eq : sigma (n := 3) 0 * (sigma 0 * (sigma 1)⁻¹) =
        strandIncl (sigma (n := 2) 0 ^ 2) * (sigma (Fin.last 1))⁻¹ := by
      rw [map_pow, hs, hl, sq, mul_assoc]
    rw [hzero_eq, (IsMarkovMove.stabilizeInv _).markovEquiv.reducedHomfly_eq K,
      MarkovBraid.reducedHomfly_sigma_pow_two]
  rw [hpos, hneg, hzero, homflyUnknot_def] at hsk
  have hz : (C (T 1) : K[T;T⁻¹][T;T⁻¹]) * C (T (-1)) = 1 := by
    rw [← map_mul, ← T_add]; norm_num
  have hz₂ : (C (T 1) : K[T;T⁻¹][T;T⁻¹]) * C (T 1) = C (T 2) := by
    rw [← map_mul, ← T_add]; norm_num
  apply mul_left_cancel₀ (isUnit_T (R := K[T;T⁻¹]) (-1)).ne_zero
  simp only [mul_add, mul_sub, sub_mul, mul_one, ← mul_assoc, ← T_add] at hsk ⊢
  norm_num at hsk ⊢; linear_combination -hsk - T (-1) * hz₂ - (T (-1) - T (-3)) * hz

/-- Integral HOMFLY–PT polynomial of the right-handed trefoil. -/
theorem intHomflyPoly_rightTrefoil :
    intHomflyPoly (twoStrandBraid 3) = T (-2) * C (T 2) + 2 * T (-2) - T (-4) := by
  rw [intHomflyPoly_eq_iff_rat, reducedHomfly_rightTrefoil]
  simp only [map_sub, map_add, map_mul, map_ofNat, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Integral HOMFLY–PT polynomial of the left-handed trefoil. -/
theorem intHomflyPoly_leftTrefoil :
    intHomflyPoly (twoStrandBraid (-3)) = T 2 * C (T 2) + 2 * T 2 - T 4 := by
  rw [intHomflyPoly_eq_iff_rat, reducedHomfly_leftTrefoil]
  simp only [map_sub, map_add, map_mul, map_ofNat, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Integral HOMFLY–PT polynomial of the figure-eight knot. -/
theorem intHomflyPoly_figureEight :
    intHomflyPoly figureEightBraid = T 2 + T (-2) - C (T 2) - 1 := by
  rw [intHomflyPoly_eq_iff_rat, reducedHomfly_figureEight]
  simp only [map_sub, map_add, map_one, homflyMapRingHom_T, homflyMapRingHom_C_T]

/-- Amphicheirality of the figure-eight knot: $P(\overline{4_1}) = P(4_1)$ over every field $K$. -/
theorem reducedHomfly_figureEight_mirror (K : Type*) [Field K] :
    (markovMirror figureEightBraid).reducedHomfly K = figureEightBraid.reducedHomfly K := by
  rw [reducedHomfly_mirror, reducedHomfly_figureEight]
  simp only [map_sub, map_add, map_one, homflyMirrorEquiv_T, homflyMirrorEquiv_C_T]
  norm_num; ring

/-- **Chirality separation of the trefoils over every field.** -/
theorem reducedHomfly_rightTrefoil_ne_leftTrefoil (K : Type*) [Field K] :
    (twoStrandBraid 3).reducedHomfly K ≠ (twoStrandBraid (-3)).reducedHomfly K := by
  intro h
  rw [reducedHomfly_rightTrefoil, reducedHomfly_leftTrefoil] at h
  have hc := congrArg (fun P ↦ (P.coeff 2).coeff 2) h
  have h2C : (2 : K[T;T⁻¹][T;T⁻¹]) = C (C 2) := by rw [map_ofNat, map_ofNat]
  have h1 : ((T (-2) * C (T 2) + 2 * T (-2) - T (-4) : K[T;T⁻¹][T;T⁻¹]).coeff 2).coeff 2 = 0 := by
    rw [h2C]; simp [coeff_C_mul]
  have h2 : ((T 2 * C (T 2) + 2 * T 2 - T 4 : K[T;T⁻¹][T;T⁻¹]).coeff 2).coeff 2 = 1 := by
    rw [h2C]; simp [coeff_C_mul]
  rw [h1, h2] at hc; exact zero_ne_one hc

/-- Integral chirality separation of the right-handed and left-handed trefoils. -/
theorem intHomflyPoly_rightTrefoil_ne_leftTrefoil :
    intHomflyPoly (twoStrandBraid 3) ≠ intHomflyPoly (twoStrandBraid (-3)) := by
  intro h
  have hq := congrArg (homflyMapRingHom (Int.castRingHom ℚ)) h
  rw [homflyMapRingHom_intHomflyPoly, homflyMapRingHom_intHomflyPoly] at hq
  exact reducedHomfly_rightTrefoil_ne_leftTrefoil ℚ hq

/-- Topological consequence: the right-handed and left-handed trefoil braids are not
Markov-equivalent. -/
theorem not_markovEquiv_rightTrefoil_leftTrefoil :
    ¬ MarkovEquiv (twoStrandBraid 3) (twoStrandBraid (-3)) :=
  fun h ↦ reducedHomfly_rightTrefoil_ne_leftTrefoil ℚ (h.reducedHomfly_eq ℚ)

/-- Non-vacuity sanity check for `ocneanu_normalization_of_units` and
`eval₂_reducedHomfly_eq_heckeTrace_ocneanuTrace` at $q = 2$, $a = 3$ over $\mathbb{Q}$. -/
private theorem ocneanuTrace_rat_nonvacuity_witness :
    ∃ (q l : ℚˣ) (ζ C : ℚ),
      C * (l : ℚ) * ζ = 1 ∧
      C * (↑l⁻¹ : ℚ) * (ζ - ((q : ℚ) - ↑q⁻¹)) = 1 ∧
      (⟨0, 1⟩ : MarkovBraid).heckeTrace
        (InfiniteTypeAHeckeAlgebra.ocneanuTrace ℚ q ζ) C l = 1 ∧
      (twoStrandBraid 3).heckeTrace
        (InfiniteTypeAHeckeAlgebra.ocneanuTrace ℚ q ζ) C l = 149 / 324 := by
  let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  let a : ℚˣ := Units.mk0 (3 : ℚ) (by norm_num)
  let u : ℚˣ := Units.mk0 (3 / 2 : ℚ) (by norm_num)
  let v : ℚˣ := Units.mk0 (8 / 3 : ℚ) (by norm_num)
  have hu : (u : ℚ) = (q : ℚ) - ↑q⁻¹ := by norm_num [q, u]
  have hv : (v : ℚ) = (a : ℚ) - ↑a⁻¹ := by norm_num [a, v]
  obtain ⟨hpos, hneg⟩ := ocneanu_normalization_of_units q a u v hu hv
  refine ⟨q, a⁻¹, (a : ℚ) * (u : ℚ) * ↑v⁻¹, (v : ℚ) * ↑u⁻¹, hpos, hneg, ?_, ?_⟩
  · exact MarkovBraid.heckeTrace_one_strand (InfiniteTypeAHeckeAlgebra.ocneanuTrace_one _) _ _ 1
  · rw [← eval₂_reducedHomfly_eq_heckeTrace_ocneanuTrace (twoStrandBraid 3)
      (RingHom.id ℚ) q a u v hu hv, reducedHomfly_rightTrefoil]
    simp only [map_sub, map_add, map_mul, map_ofNat, eval₂_T, eval₂_C]
    norm_num [a, u]

end ConcreteComputations

end PaperLib.KnotTheory.Homfly

end
end
