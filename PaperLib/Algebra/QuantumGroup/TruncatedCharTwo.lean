/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.BraidedModule
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.DualNumber.Basic

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.CharP.Two

/-!
# Characteristic-2 Truncated Polynomial Hopf Algebra `DualNumber R` and the Verlinde Category

Over a commutative ring $R$ of characteristic $2$ (`[CommRing R] [CharP R 2]`), the truncated
polynomial algebra $R[t]/(t^2)$ (`DualNumber R`) admits a canonical cocommutative Hopf algebra
structure in which $\varepsilon$ is primitive ($\Delta(\varepsilon) = 1 \otimes \varepsilon +
\varepsilon \otimes 1$, $\epsilon(\varepsilon) = 0$) and $S = \mathrm{id}$, together with a
nontrivial triangular universal $R$-matrix $\mathcal{R} = 1 \otimes 1 + \varepsilon \otimes
\varepsilon$. Over a field $K$ of characteristic $2$, this induces the symmetric monoidal Verlinde
category structure $\mathrm{Ver}_4^+$ on `TauCeti.FiniteHopfModuleCat K (DualNumber K)`. All
definitions and theorems in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `DualNumber.counitAlgHom`, `DualNumber.comulAlgHom`: counit and primitive comultiplication
  algebra homomorphisms on `DualNumber R` (the latter for `[CharP R 2]`).
* `DualNumber.instBialgebraCharTwo`, `DualNumber.instHopfAlgebraCharTwo`,
  `DualNumber.instIsCocommCharTwo`: bialgebra, Hopf algebra (`antipode = LinearMap.id`), and
  cocommutativity instances on `DualNumber R` in characteristic `2`.
* `DualNumber.triangularRElem`, `DualNumber.triangularRUnit`, `DualNumber.triangularRMatrix`:
  the element `1 ⊗ 1 + ε ⊗ ε`, its involutive unit, and the resulting universal $R$-matrix on
  `DualNumber R` in characteristic `2`.
* `DualNumber.verlindeBraidedCategory`, `DualNumber.verlindeSymmetricCategory`: braided and
  symmetric monoidal category structures (`Ver_4^+`) on
  `TauCeti.FiniteHopfModuleCat K (DualNumber K)`.

## Main results

* `DualNumber.counitAlgHom_def`, `DualNumber.counitAlgHom_eps`, `DualNumber.counitAlgHom_apply`,
  `PaperLib.DualNumber.one_tmul_eps_add_eps_tmul_one_sq_iff`,
  `DualNumber.one_tmul_eps_add_eps_tmul_one_sq`, `DualNumber.comulAlgHom_def`,
  `DualNumber.comulAlgHom_eps`, `DualNumber.comulAlgHom_apply`, `DualNumber.comul_eps`,
  `DualNumber.counit_eps`, `DualNumber.antipode_eq_id`, `DualNumber.antipode_apply`,
  `DualNumber.comul_apply`, `DualNumber.counit_apply`, `DualNumber.isPrimitiveElem_eps`,
  `DualNumber.cocommutative`: explicit Hopf-algebra API lemmas on `DualNumber R`.
* `PaperLib.DualNumber.exists_algHom_comul_eps_iff`,
  `DualNumber.not_exists_algHom_comul_eps_of_two_ne_zero`:
  exact `(2 : R) = 0` equivalence and necessity of characteristic `2` for `DualNumber.eps` to
  admit a primitive algebra-homomorphism coproduct.
* `DualNumber.triangularRElem_def`, `DualNumber.triangularRElem_mul_self`,
  `DualNumber.coe_triangularRUnit`, `DualNumber.coe_inv_triangularRUnit`,
  `DualNumber.isUniversalRMatrix_triangularRUnit`, `DualNumber.triangularRMatrix_def`,
  `DualNumber.triangularRMatrix_rElem`, `DualNumber.triangularRMatrix_invElem`,
  `DualNumber.isTriangular_triangularRMatrix`, `DualNumber.triangularRMatrix_ne_trivialOfCocomm`:
  triangularity and nontriviality of `1 ⊗ 1 + ε ⊗ ε` on `DualNumber R`.
* `DualNumber.tensorEquiv_braidEquiv_triangularRMatrix_tmul`,
  `DualNumber.verlindeBraidedCategory_tensorEquiv_braiding_hom_tmul`,
  `DualNumber.dualEquiv_eps_smul`, `DualNumber.tensorEquiv_eps_smul_tmul`: explicit braiding,
  dual, and tensor-action formulas for `Ver_4^+`.
* `DualNumber.braidEquiv_zmodTwo_witness`, `DualNumber.verlinde_braiding_zmodTwo_witness`,
  `DualNumber.not_exists_algHom_comul_eps_rat`: concrete `ZMod 2` and `ℚ` witnesses.

## References

* P. Etingof, S. Gelaki, D. Nikshych, and V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs, vol. 205, American Mathematical Society, Providence, RI, 2015,
  `ISBN 978-1-4704-3441-0`.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings*, CBMS Regional Conference Series in
  Mathematics, no. 82, American Mathematical Society, 1993, `doi:10.1090/cbms/082`,
  `ISBN 978-0-8218-0738-5`.
* V. Ostrik, *On symmetric fusion categories in positive characteristic*, Selecta Math. (N.S.)
  **26** (2020), no. 3, `doi:10.1007/s00029-020-00567-5`.
* S. Venkatesh, *Hilbert Basis Theorem and Finite Generation of Invariants in Symmetric Tensor
  Categories in Positive Characteristic*, Int. Math. Res. Not. IMRN **2016**, no. 16, 5106–5133,
  `doi:10.1093/imrn/rnv305`.

## Tags

Hopf algebra, dual numbers, characteristic two, triangular R-matrix, Verlinde category
-/

public section

open scoped DualNumber TensorProduct
open CategoryTheory MonoidalCategory BraidedCategory TrivSqZeroExt

section CharTwoEquivalence

open DualNumber

namespace PaperLib.DualNumber

private theorem one_tmul_eps_add_eps_tmul_one_mul_self (R : Type*) [CommRing R] :
    ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) *
        ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) =
      (2 : R) • ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by
  let S : Semiring (R[ε] ⊗[R] R[ε]) := inferInstance
  let a : R[ε] ⊗[R] R[ε] := (1 : R[ε]) ⊗ₜ[R] (ε : R[ε])
  let b : R[ε] ⊗[R] R[ε] := (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])
  calc
    (a + b) * (a + b)
      = a * a + a * b + (b * a + b * b) := by
          rw [S.right_distrib a b (a + b), S.left_distrib a a b, S.left_distrib b a b]
    _ = ((1 : R[ε]) * 1) ⊗ₜ[R] ((ε : R[ε]) * ε) +
          ((1 : R[ε]) * ε) ⊗ₜ[R] ((ε : R[ε]) * 1) +
          (((ε : R[ε]) * 1) ⊗ₜ[R] ((1 : R[ε]) * ε) +
            ((ε : R[ε]) * ε) ⊗ₜ[R] ((1 : R[ε]) * 1)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    _ = (ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) := by
          rw [one_mul (1 : R[ε]), eps_mul_eps, _root_.TensorProduct.tmul_zero,
            _root_.TensorProduct.zero_tmul, one_mul (ε : R[ε]), mul_one (ε : R[ε]),
            zero_add, add_zero]
    _ = (2 : R) • ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by
          rw [two_smul]

private noncomputable def sndEval (R : Type*) [CommRing R] : R[ε] ⊗[R] R[ε] →ₗ[R] R :=
  (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
    _root_.TensorProduct.map (TrivSqZeroExt.sndHom R R) (TrivSqZeroExt.sndHom R R)

private theorem sndEval_tmul {R : Type*} [CommRing R] (a b : R[ε]) :
    sndEval R (a ⊗ₜ[R] b) = a.snd * b.snd := by
  simp [sndEval, smul_eq_mul]

/-- Over a commutative ring `R`, `(1 ⊗ ε + ε ⊗ 1)^2 = 0` in `DualNumber R ⊗[R] DualNumber R`
if and only if `(2 : R) = 0`. -/
theorem one_tmul_eps_add_eps_tmul_one_sq_iff {R : Type*} [CommRing R] :
    ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) *
        ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) = 0 ↔
      (2 : R) = 0 := by
  rw [one_tmul_eps_add_eps_tmul_one_mul_self]
  constructor
  · intro h
    have hev := congrArg (sndEval R) h
    rw [map_smul, sndEval_tmul, snd_eps, mul_one, smul_eq_mul, mul_one, map_zero] at hev
    exact hev
  · intro h2
    rw [h2, zero_smul]

/-- **Characteristic-2 equivalence**: over an arbitrary commutative ring `R`, an `R`-algebra
homomorphism `f : DualNumber R →ₐ[R] DualNumber R ⊗[R] DualNumber R` sending
`ε ↦ 1 ⊗ₜ ε + ε ⊗ₜ 1` exists if and only if `(2 : R) = 0`. -/
theorem exists_algHom_comul_eps_iff {R : Type*} [CommRing R] :
    (∃ f : R[ε] →ₐ[R] R[ε] ⊗[R] R[ε],
        f (ε : R[ε]) = (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) ↔
      (2 : R) = 0 := by
  constructor
  · rintro ⟨f, hf⟩
    have hsq : f (ε : R[ε]) * f (ε : R[ε]) = 0 := by
      rw [← map_mul, eps_mul_eps, map_zero]
    rw [hf, one_tmul_eps_add_eps_tmul_one_sq_iff] at hsq
    exact hsq
  · intro h2
    refine ⟨lift ⟨(Algebra.ofId R (R[ε] ⊗[R] R[ε]),
          (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])),
        one_tmul_eps_add_eps_tmul_one_sq_iff.mpr h2,
        fun r ↦ (Algebra.commutes r ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) +
          (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]))).symm⟩, ?_⟩
    exact lift_apply_eps _

end PaperLib.DualNumber

end CharTwoEquivalence

namespace DualNumber

/-! ### 1. Characteristic-2 Hopf algebra structure on `DualNumber R` -/

section HopfStructure

section Counit

variable (R : Type*) [CommRing R]

/-- Counit `R`-algebra homomorphism `DualNumber R →ₐ[R] R` sending `a + b ε ↦ a`. -/
@[expose] def counitAlgHom : R[ε] →ₐ[R] R :=
  TrivSqZeroExt.fstHom R R R

variable {R}

/-- Definitional formula for `DualNumber.counitAlgHom`. -/
theorem counitAlgHom_def : counitAlgHom R = TrivSqZeroExt.fstHom R R R :=
  rfl

@[simp, grind =]
theorem counitAlgHom_eps : counitAlgHom R (ε : R[ε]) = 0 :=
  rfl

@[simp, grind =]
theorem counitAlgHom_apply (z : R[ε]) : counitAlgHom R z = z.fst :=
  rfl

end Counit

section CharTwoHopf

variable (R : Type*) [CommRing R] [CharP R 2]

/-- In characteristic `2`, `(1 ⊗ ε + ε ⊗ 1)^2 = 0` in `DualNumber R ⊗[R] DualNumber R`. -/
theorem one_tmul_eps_add_eps_tmul_one_sq :
    ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) *
      ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) = 0 :=
  PaperLib.DualNumber.one_tmul_eps_add_eps_tmul_one_sq_iff.mpr (CharTwo.two_eq_zero)

/-- Comultiplication `R`-algebra homomorphism `DualNumber R →ₐ[R] DualNumber R ⊗[R] DualNumber R`
in characteristic `2`, sending `ε ↦ 1 ⊗ ε + ε ⊗ 1`. -/
@[expose] noncomputable def comulAlgHom : R[ε] →ₐ[R] R[ε] ⊗[R] R[ε] :=
  DualNumber.lift ⟨(Algebra.ofId R (R[ε] ⊗[R] R[ε]),
      (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])),
    one_tmul_eps_add_eps_tmul_one_sq R,
    fun r ↦ (Algebra.commutes r ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) +
      (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]))).symm⟩

variable {R}

/-- Definitional formula for `DualNumber.comulAlgHom`. -/
theorem comulAlgHom_def :
    comulAlgHom R =
      DualNumber.lift ⟨(Algebra.ofId R (R[ε] ⊗[R] R[ε]),
          (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])),
        one_tmul_eps_add_eps_tmul_one_sq R,
        fun r ↦ (Algebra.commutes r ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) +
          (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]))).symm⟩ :=
  rfl

/-- Evaluation of `DualNumber.comulAlgHom` on `ε`. -/
theorem comulAlgHom_eps :
    comulAlgHom R (ε : R[ε]) = (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) := by
  rw [comulAlgHom_def, DualNumber.lift_apply_eps]

@[simp, grind =]
theorem comulAlgHom_apply (z : R[ε]) :
    comulAlgHom R z =
      z.fst • ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε])) +
        z.snd • ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) := by
  have hz : z = z.fst • (1 : R[ε]) + z.snd • (ε : R[ε]) := by
    ext <;> simp
  have h1 : comulAlgHom R (1 : R[ε]) = (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) := by
    rw [← Algebra.TensorProduct.one_def]
    exact (comulAlgHom R).toRingHom.map_one
  conv_lhs => rw [hz]
  rw [map_add (comulAlgHom R), map_smul (comulAlgHom R), map_smul (comulAlgHom R),
    h1, comulAlgHom_eps]

variable (R)

/-- Characteristic-`2` `R`-bialgebra structure on `DualNumber R` with primitive generator `ε`. -/
noncomputable instance instBialgebraCharTwo : Bialgebra R R[ε] :=
  Bialgebra.ofAlgHom (comulAlgHom R) (counitAlgHom R)
    (DualNumber.algHom_ext <| by
      change Algebra.TensorProduct.assoc R R R R[ε] R[ε] R[ε]
          (Algebra.TensorProduct.map (comulAlgHom R) (AlgHom.id R R[ε]) (comulAlgHom R ε)) =
        Algebra.TensorProduct.map (AlgHom.id R R[ε]) (comulAlgHom R) (comulAlgHom R ε)
      let fL := Algebra.TensorProduct.map (comulAlgHom R) (AlgHom.id R R[ε])
      let fR := Algebra.TensorProduct.map (AlgHom.id R R[ε]) (comulAlgHom R)
      have h1 : comulAlgHom R (1 : R[ε]) = (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) := by
        rw [← Algebra.TensorProduct.one_def]
        exact (comulAlgHom R).toRingHom.map_one
      rw [comulAlgHom_eps, map_add fL, map_add fR,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        h1, AlgHom.id_apply, AlgHom.id_apply, comulAlgHom_eps,
        _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add,
        map_add (Algebra.TensorProduct.assoc R R R R[ε] R[ε] R[ε]),
        map_add (Algebra.TensorProduct.assoc R R R R[ε] R[ε] R[ε]),
        Algebra.TensorProduct.assoc_tmul,
        Algebra.TensorProduct.assoc_tmul,
        Algebra.TensorProduct.assoc_tmul]
      abel)
    (DualNumber.algHom_ext <| by
      change Algebra.TensorProduct.map (counitAlgHom R) (AlgHom.id R R[ε]) (comulAlgHom R ε) =
        (Algebra.TensorProduct.lid R R[ε]).symm ε
      let f := Algebra.TensorProduct.map (counitAlgHom R) (AlgHom.id R R[ε])
      rw [comulAlgHom_eps, map_add f,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        counitAlgHom_eps, map_one (counitAlgHom R), AlgHom.id_apply, AlgHom.id_apply,
        _root_.TensorProduct.zero_tmul, add_zero]
      rfl)
    (DualNumber.algHom_ext <| by
      change Algebra.TensorProduct.map (AlgHom.id R R[ε]) (counitAlgHom R) (comulAlgHom R ε) =
        (Algebra.TensorProduct.rid R R R[ε]).symm ε
      let f := Algebra.TensorProduct.map (AlgHom.id R R[ε]) (counitAlgHom R)
      rw [comulAlgHom_eps, map_add f,
        Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, AlgHom.id_apply, map_one (counitAlgHom R), counitAlgHom_eps,
        _root_.TensorProduct.tmul_zero, zero_add]
      rfl)

/-- Characteristic-`2` `R`-Hopf algebra structure on `DualNumber R` with `antipode = LinearMap.id`
(since `S(ε) = -ε = ε` in characteristic `2`). -/
noncomputable instance instHopfAlgebraCharTwo : HopfAlgebra R R[ε] where
  antipode := LinearMap.id
  mul_antipode_rTensor_comul := by
    refine TauCeti.dualNumber_linearMap_ext ?_ ?_
    · change LinearMap.mul' R R[ε] ((LinearMap.id : R[ε] →ₗ[R] R[ε]).rTensor R[ε]
        (comulAlgHom R 1)) = algebraMap R R[ε] (counitAlgHom R 1)
      simp
    · change LinearMap.mul' R R[ε] ((LinearMap.id : R[ε] →ₗ[R] R[ε]).rTensor R[ε]
        (comulAlgHom R ε)) = algebraMap R R[ε] (counitAlgHom R ε)
      simp only [comulAlgHom_eps, counitAlgHom_eps, map_add, LinearMap.rTensor_tmul,
        LinearMap.id_apply, LinearMap.mul'_apply, one_mul, mul_one, map_zero]
      exact TauCeti.add_self_eq_zero_of_charTwo R (ε : R[ε])
  mul_antipode_lTensor_comul := by
    refine TauCeti.dualNumber_linearMap_ext ?_ ?_
    · change LinearMap.mul' R R[ε] ((LinearMap.id : R[ε] →ₗ[R] R[ε]).lTensor R[ε]
        (comulAlgHom R 1)) = algebraMap R R[ε] (counitAlgHom R 1)
      simp
    · change LinearMap.mul' R R[ε] ((LinearMap.id : R[ε] →ₗ[R] R[ε]).lTensor R[ε]
        (comulAlgHom R ε)) = algebraMap R R[ε] (counitAlgHom R ε)
      simp only [comulAlgHom_eps, counitAlgHom_eps, map_add, LinearMap.lTensor_tmul,
        LinearMap.id_apply, LinearMap.mul'_apply, one_mul, mul_one, map_zero]
      exact TauCeti.add_self_eq_zero_of_charTwo R (ε : R[ε])

/-- In characteristic `2`, `DualNumber R` is a cocommutative coalgebra. -/
noncomputable instance instIsCocommCharTwo : Coalgebra.IsCocomm R R[ε] where
  comm_comp_comul := congrArg AlgHom.toLinearMap <|
    (show (Algebra.TensorProduct.comm R R[ε] R[ε]).toAlgHom.comp (Bialgebra.comulAlgHom R R[ε]) =
        Bialgebra.comulAlgHom R R[ε] from DualNumber.algHom_ext <| by
      change Algebra.TensorProduct.comm R R[ε] R[ε] (comulAlgHom R ε) = comulAlgHom R ε
      rw [comulAlgHom_eps, map_add, Algebra.TensorProduct.comm_tmul,
        Algebra.TensorProduct.comm_tmul, add_comm])

variable {R}

/-- Evaluation of `Coalgebra.comul` on `DualNumber.eps` in characteristic `2`. -/
theorem comul_eps :
    Coalgebra.comul (R := R) (ε : R[ε]) =
      (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) :=
  comulAlgHom_eps

@[simp, grind =]
theorem counit_eps : Coalgebra.counit (R := R) (ε : R[ε]) = 0 :=
  counitAlgHom_eps

@[simp, grind =]
theorem antipode_eq_id : HopfAlgebra.antipode R (A := R[ε]) = LinearMap.id :=
  rfl

@[simp, grind =]
theorem antipode_apply (z : R[ε]) : HopfAlgebra.antipode R z = z :=
  rfl

@[simp, grind =]
theorem comul_apply (z : R[ε]) :
    Coalgebra.comul (R := R) z =
      z.fst • ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε])) +
        z.snd • ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) :=
  comulAlgHom_apply z

@[simp, grind =]
theorem counit_apply (z : R[ε]) : Coalgebra.counit (R := R) z = z.fst :=
  rfl

/-- In characteristic `2`, `DualNumber.eps` is a primitive element of `DualNumber R`. -/
theorem isPrimitiveElem_eps : Bialgebra.IsPrimitiveElem R (ε : R[ε]) :=
  ⟨counit_eps, comul_eps⟩

/-- In characteristic `2`, `DualNumber R` is cocommutative: `comm (comul x) = comul x`. -/
theorem cocommutative (x : R[ε]) :
    _root_.TensorProduct.comm R R[ε] R[ε] (Coalgebra.comul (R := R) x) =
      Coalgebra.comul (R := R) x :=
  Coalgebra.comm_comul R x

end CharTwoHopf

end HopfStructure

section CharTwoNecessity

/-- **Characteristic-2 necessity**: if `(2 : R) ≠ 0`, there is no `R`-algebra homomorphism
`f : DualNumber R →ₐ[R] DualNumber R ⊗[R] DualNumber R` with `f ε = 1 ⊗ₜ ε + ε ⊗ₜ 1`, because
`(f ε)^2 = f (ε^2) = 0` whereas `(1 ⊗ₜ ε + ε ⊗ₜ 1)^2 = 2 • (ε ⊗ₜ ε)` evaluates to `2 ≠ 0` under
`sndHom ⊗ sndHom`. -/
theorem not_exists_algHom_comul_eps_of_two_ne_zero {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ ∃ f : R[ε] →ₐ[R] R[ε] ⊗[R] R[ε],
        f (ε : R[ε]) = (1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) :=
  mt PaperLib.DualNumber.exists_algHom_comul_eps_iff.mp h2

end CharTwoNecessity

/-! ### 2. Triangular universal $R$-matrix `1 ⊗ 1 + ε ⊗ ε` -/

section TriangularRMatrix

section Elem

variable (R : Type*) [CommRing R]

/-- The element `1 ⊗ 1 + ε ⊗ ε` in `DualNumber R ⊗[R] DualNumber R`. -/
@[expose] noncomputable def triangularRElem : R[ε] ⊗[R] R[ε] :=
  (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (ε : R[ε])

/-- Definitional formula for `DualNumber.triangularRElem`. -/
theorem triangularRElem_def :
    triangularRElem R = (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) :=
  rfl

end Elem

variable (R : Type*) [CommRing R] [CharP R 2]

/-- In characteristic `2`, `(1 ⊗ 1 + ε ⊗ ε)^2 = 1`. -/
theorem triangularRElem_mul_self : triangularRElem R * triangularRElem R = 1 := by
  let S : Semiring (R[ε] ⊗[R] R[ε]) := inferInstance
  let a : R[ε] ⊗[R] R[ε] := (1 : R[ε]) ⊗ₜ[R] (1 : R[ε])
  let b : R[ε] ⊗[R] R[ε] := (ε : R[ε]) ⊗ₜ[R] (ε : R[ε])
  calc
    triangularRElem R * triangularRElem R
      = (a + b) * (a + b) := by rw [triangularRElem_def]
    _ = a * a + a * b + (b * a + b * b) := by
          rw [S.right_distrib a b (a + b), S.left_distrib a a b, S.left_distrib b a b]
    _ = ((1 : R[ε]) * 1) ⊗ₜ[R] ((1 : R[ε]) * 1) +
          ((1 : R[ε]) * ε) ⊗ₜ[R] ((1 : R[ε]) * ε) +
          (((ε : R[ε]) * 1) ⊗ₜ[R] ((ε : R[ε]) * 1) +
            ((ε : R[ε]) * ε) ⊗ₜ[R] ((ε : R[ε]) * ε)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    _ = (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) +
          ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) := by
          rw [one_mul (1 : R[ε]), one_mul (ε : R[ε]), mul_one (ε : R[ε]), eps_mul_eps,
            _root_.TensorProduct.zero_tmul, add_zero, add_assoc]
    _ = 1 := by
          rw [TauCeti.add_self_eq_zero_of_charTwo R, add_zero, ← Algebra.TensorProduct.one_def]

/-- The element `1 ⊗ 1 + ε ⊗ ε` as an involutive unit in `(DualNumber R ⊗[R] DualNumber R)ˣ`. -/
@[expose] noncomputable def triangularRUnit : (R[ε] ⊗[R] R[ε])ˣ where
  val := triangularRElem R
  inv := triangularRElem R
  val_inv := triangularRElem_mul_self R
  inv_val := triangularRElem_mul_self R

@[simp, grind =]
theorem coe_triangularRUnit : (triangularRUnit R : R[ε] ⊗[R] R[ε]) = triangularRElem R :=
  rfl

@[simp, grind =]
theorem coe_inv_triangularRUnit : ((triangularRUnit R)⁻¹ : (R[ε] ⊗[R] R[ε])ˣ).val =
    triangularRElem R :=
  rfl

/-- Over a commutative ring `R` of characteristic `2`, `1 ⊗ 1 + ε ⊗ ε` satisfies
`Bialgebra.IsUniversalRMatrix`. -/
theorem isUniversalRMatrix_triangularRUnit :
    Bialgebra.IsUniversalRMatrix (triangularRUnit R) := by
  rw [Bialgebra.isUniversalRMatrix_iff, coe_triangularRUnit, triangularRElem_def]
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · rw [Coalgebra.comm_comul]
    exact mul_comm (Coalgebra.comul (R := R) x) _
  · simp only [map_add, Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply,
      AlgHom.id_apply, Bialgebra.comul_one, comul_eps, Algebra.TensorProduct.one_def,
      _root_.TensorProduct.add_tmul, Algebra.TensorProduct.assoc_tmul,
      PaperLib.Algebra.TensorProduct.include13_tmul, PaperLib.Algebra.TensorProduct.include23_tmul,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, eps_mul_eps,
      _root_.TensorProduct.tmul_zero, add_zero]
    abel
  · simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Bialgebra.comulAlgHom_apply, Bialgebra.comul_one, comul_eps, Algebra.TensorProduct.one_def,
      PaperLib.Algebra.TensorProduct.include13_tmul, PaperLib.Algebra.TensorProduct.include12_tmul,
      add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, eps_mul_eps,
      _root_.TensorProduct.zero_tmul, add_zero, _root_.TensorProduct.tmul_add]
    abel

/-- The nontrivial triangular universal $R$-matrix `1 ⊗ 1 + ε ⊗ ε` on `DualNumber R` in
characteristic `2`. -/
@[expose] noncomputable def triangularRMatrix : Bialgebra.UniversalRMatrix R R[ε] :=
  Bialgebra.UniversalRMatrix.ofIsUniversalRMatrix (triangularRUnit R)
    (isUniversalRMatrix_triangularRUnit R)

/-- Definitional formula for `DualNumber.triangularRMatrix`. -/
theorem triangularRMatrix_def :
    triangularRMatrix R =
      Bialgebra.UniversalRMatrix.ofIsUniversalRMatrix (triangularRUnit R)
        (isUniversalRMatrix_triangularRUnit R) :=
  rfl

@[simp, grind =]
theorem triangularRMatrix_rElem :
    (triangularRMatrix R).rElem =
      (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) :=
  rfl

@[simp, grind =]
theorem triangularRMatrix_invElem :
    (triangularRMatrix R).invElem =
      (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) :=
  rfl

/-- `DualNumber.triangularRMatrix R` is triangular (`ℛ₂₁ * ℛ = 1`). -/
theorem isTriangular_triangularRMatrix : (triangularRMatrix R).IsTriangular := by
  rw [Bialgebra.UniversalRMatrix.isTriangular_iff_comm_rElem_mul_rElem, triangularRMatrix_rElem]
  have hcomm :
      _root_.TensorProduct.comm R R[ε] R[ε]
          ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) =
        (1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) := by
    simp only [map_add, _root_.TensorProduct.comm_tmul]
  rw [hcomm]
  exact triangularRElem_mul_self R

/-- Over any nontrivial commutative ring `R` of characteristic `2`, `DualNumber.triangularRMatrix R`
is distinct from the trivial universal $R$-matrix `1 ⊗ 1`. -/
theorem triangularRMatrix_ne_trivialOfCocomm [Nontrivial R] :
    triangularRMatrix R ≠ Bialgebra.UniversalRMatrix.trivialOfCocomm R R[ε] := by
  intro h
  have hr : (triangularRMatrix R).rElem =
      (Bialgebra.UniversalRMatrix.trivialOfCocomm R R[ε]).rElem :=
    congrArg Bialgebra.UniversalRMatrix.rElem h
  rw [triangularRMatrix_rElem, Bialgebra.UniversalRMatrix.trivialOfCocomm_rElem,
    Algebra.TensorProduct.one_def] at hr
  have hev := congrArg (PaperLib.DualNumber.sndEval R) hr
  simp [PaperLib.DualNumber.sndEval_tmul] at hev

end TriangularRMatrix

/-! ### 3. The symmetric monoidal Verlinde category `Ver₄⁺` on `DualNumber K`-modules -/

section VerlindeCategory

open TauCeti

variable (K : Type*) [Field K] [CharP K 2]

/-- Braided monoidal category structure on `TauCeti.FiniteHopfModuleCat K (DualNumber K)`
induced by `DualNumber.triangularRMatrix K` (the Verlinde category `Ver₄⁺`). -/
@[expose, instance_reducible]
noncomputable def verlindeBraidedCategory :
    BraidedCategory (FiniteHopfModuleCat K K[ε]) :=
  FiniteHopfModuleCat.braidedCategory (triangularRMatrix K)

/-- Symmetric monoidal category structure on `TauCeti.FiniteHopfModuleCat K (DualNumber K)`
induced by `DualNumber.triangularRMatrix K` (the Verlinde category `Ver₄⁺`). -/
@[expose, instance_reducible]
noncomputable def verlindeSymmetricCategory :
    SymmetricCategory (FiniteHopfModuleCat K K[ε]) :=
  FiniteHopfModuleCat.symmetricCategoryOfIsTriangular (triangularRMatrix K)
    (isTriangular_triangularRMatrix K)

variable {K}

/-- Explicit braiding formula on pure tensors in `BialgebraModule.Tensor K K[ε] M N` under
`DualNumber.triangularRMatrix K`: `β(v ⊗ w) = w ⊗ v + (ε • w) ⊗ (ε • v)`. -/
theorem tensorEquiv_braidEquiv_triangularRMatrix_tmul
    {M N : Type*} [AddCommMonoid M] [Module K M] [Module K[ε] M] [IsScalarTower K K[ε] M]
    [AddCommMonoid N] [Module K N] [Module K[ε] N] [IsScalarTower K K[ε] N]
    (v : M) (w : N) :
    BialgebraModule.tensorEquiv K K[ε] N M
        (BialgebraModule.braidEquiv (triangularRMatrix K) M N (BialgebraModule.tmul K K[ε] v w)) =
      w ⊗ₜ[K] v + ((ε : K[ε]) • w) ⊗ₜ[K] ((ε : K[ε]) • v) := by
  simp [BialgebraModule.tensorEquiv_braidEquiv_apply, BialgebraModule.tensorPairAction_tmul]

/-- Explicit braiding formula in `TauCeti.FiniteHopfModuleCat K (DualNumber K)` equipped with
`DualNumber.verlindeBraidedCategory K`: `(β_ M N).hom(v ⊗ w) = w ⊗ v + (ε • w) ⊗ (ε • v)`. -/
theorem verlindeBraidedCategory_tensorEquiv_braiding_hom_tmul
    (M N : FiniteHopfModuleCat K K[ε]) (v : M) (w : N) :
    let _ := verlindeBraidedCategory K
    BialgebraModule.tensorEquiv K K[ε] N M
        ((β_ M N).hom.hom.hom (BialgebraModule.tmul K K[ε] v w)) =
      w ⊗ₜ[K] v + ((ε : K[ε]) • w) ⊗ₜ[K] ((ε : K[ε]) • v) := by
  let _ := verlindeBraidedCategory K
  exact (FiniteHopfModuleCat.tensorEquiv_braiding_hom_apply (triangularRMatrix K) M N
    (BialgebraModule.tmul K K[ε] v w)).trans (by
      simp [BialgebraModule.tensorPairAction_tmul])

/-- Contragredient `DualNumber R`-module action of `ε` on `BialgebraModule.Dual R R[ε] M`:
`(ε • φ)(m) = φ(ε • m)` (since `S(ε) = ε` in characteristic `2`). -/
@[grind =]
theorem dualEquiv_eps_smul {R : Type*} [CommRing R] [CharP R 2] {M : Type*}
    [AddCommMonoid M] [Module R M] [Module R[ε] M] [IsScalarTower R R[ε] M]
    (φ : BialgebraModule.Dual R R[ε] M) (m : M) :
    BialgebraModule.dualEquiv R R[ε] M ((ε : R[ε]) • φ) m =
      BialgebraModule.dualEquiv R R[ε] M φ ((ε : R[ε]) • m) := by
  rw [BialgebraModule.dualEquiv_smul_apply, antipode_apply]

/-- Coproduct tensor-product action of `ε` on `BialgebraModule.Tensor R R[ε] M N`:
`ε • (v ⊗ w) = (ε • v) ⊗ w + v ⊗ (ε • w)`. -/
theorem tensorEquiv_eps_smul_tmul {R : Type*} [CommRing R] [CharP R 2] {M N : Type*}
    [AddCommMonoid M] [Module R M] [Module R[ε] M] [IsScalarTower R R[ε] M]
    [AddCommMonoid N] [Module R N] [Module R[ε] N] [IsScalarTower R R[ε] N]
    (v : M) (w : N) :
    BialgebraModule.tensorEquiv R R[ε] M N ((ε : R[ε]) • BialgebraModule.tmul R R[ε] v w) =
      ((ε : R[ε]) • v) ⊗ₜ[R] w + v ⊗ₜ[R] ((ε : R[ε]) • w) := by
  simp [BialgebraModule.tensorEquiv_smul, BialgebraModule.tensorAction_apply, add_comm]

end VerlindeCategory

/-! ### 4. Concrete `[Nontrivial]` witnesses over `ZMod 2` and `ℚ` -/

section Witnesses

open TauCeti

private local instance instFactPrimeTwoTruncatedCharTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Positive `[Nontrivial]` witness over `ZMod 2`: on `(ZMod 2)[ε]` as a left module over itself,
`BialgebraModule.braidEquiv (triangularRMatrix (ZMod 2))` sends `1 ⊗ 1` to `1 ⊗ 1 + ε ⊗ ε ≠ 1 ⊗ 1`,
separating the Verlinde braiding from the ordinary tensor flip. -/
theorem braidEquiv_zmodTwo_witness :
    Nontrivial (ZMod 2)[ε] ∧
      BialgebraModule.tensorEquiv (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε] (ZMod 2)[ε]
          (BialgebraModule.braidEquiv (triangularRMatrix (ZMod 2)) (ZMod 2)[ε] (ZMod 2)[ε]
            (BialgebraModule.tmul (ZMod 2) (ZMod 2)[ε] (1 : (ZMod 2)[ε]) (1 : (ZMod 2)[ε]))) =
        (1 : (ZMod 2)[ε]) ⊗ₜ[ZMod 2] (1 : (ZMod 2)[ε]) +
          (ε : (ZMod 2)[ε]) ⊗ₜ[ZMod 2] (ε : (ZMod 2)[ε]) ∧
      BialgebraModule.braidEquiv (triangularRMatrix (ZMod 2)) (ZMod 2)[ε] (ZMod 2)[ε]
          (BialgebraModule.tmul (ZMod 2) (ZMod 2)[ε] (1 : (ZMod 2)[ε]) (1 : (ZMod 2)[ε])) ≠
        BialgebraModule.tmul (ZMod 2) (ZMod 2)[ε] (1 : (ZMod 2)[ε]) (1 : (ZMod 2)[ε]) := by
  have hbraid :
      BialgebraModule.tensorEquiv (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε] (ZMod 2)[ε]
          (BialgebraModule.braidEquiv (triangularRMatrix (ZMod 2)) (ZMod 2)[ε] (ZMod 2)[ε]
            (BialgebraModule.tmul (ZMod 2) (ZMod 2)[ε] (1 : (ZMod 2)[ε]) (1 : (ZMod 2)[ε]))) =
        (1 : (ZMod 2)[ε]) ⊗ₜ[ZMod 2] (1 : (ZMod 2)[ε]) +
          (ε : (ZMod 2)[ε]) ⊗ₜ[ZMod 2] (ε : (ZMod 2)[ε]) := by
    rw [tensorEquiv_braidEquiv_triangularRMatrix_tmul]
    simp [smul_eq_mul]
  refine ⟨inferInstance, hbraid, fun h ↦ ?_⟩
  have ht := congrArg (BialgebraModule.tensorEquiv (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε] (ZMod 2)[ε]) h
  rw [hbraid, BialgebraModule.tensorEquiv_tmul] at ht
  have hev := congrArg (PaperLib.DualNumber.sndEval (ZMod 2)) ht
  simp [PaperLib.DualNumber.sndEval_tmul] at hev

/-- Positive `[Nontrivial]` witness over `ZMod 2`: on the regular module `(ZMod 2)[ε]` in
`FiniteHopfModuleCat (ZMod 2) (ZMod 2)[ε]`, the Verlinde braiding sends `1 ⊗ 1` to
`1 ⊗ 1 + ε ⊗ ε ≠ 1 ⊗ 1`, separating `verlindeBraidedCategory (ZMod 2)` from the flip braiding. -/
theorem verlinde_braiding_zmodTwo_witness :
    let _ := verlindeBraidedCategory (ZMod 2)
    let M : FiniteHopfModuleCat (ZMod 2) (ZMod 2)[ε] :=
      FiniteHopfModuleCat.ofShrink (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε]
    let e : M ≃ₗ[(ZMod 2)[ε]] (ZMod 2)[ε] :=
      FiniteHopfModuleCat.ofShrinkEquiv (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε]
    let u₁ : M := e.symm 1
    let uε : M := e.symm ε
    Nontrivial (ZMod 2)[ε] ∧
      BialgebraModule.tensorEquiv (ZMod 2) (ZMod 2)[ε] M M
          ((β_ M M).hom.hom.hom (BialgebraModule.tmul (ZMod 2) (ZMod 2)[ε] u₁ u₁)) =
        u₁ ⊗ₜ[ZMod 2] u₁ + uε ⊗ₜ[ZMod 2] uε ∧
      (β_ M M).hom.hom.hom (BialgebraModule.tmul (ZMod 2) (ZMod 2)[ε] u₁ u₁) ≠
        BialgebraModule.tmul (ZMod 2) (ZMod 2)[ε] u₁ u₁ := by
  let _ := verlindeBraidedCategory (ZMod 2)
  let M : FiniteHopfModuleCat (ZMod 2) (ZMod 2)[ε] :=
    FiniteHopfModuleCat.ofShrink (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε]
  let e : M ≃ₗ[(ZMod 2)[ε]] (ZMod 2)[ε] :=
    FiniteHopfModuleCat.ofShrinkEquiv (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε]
  let ek : M ≃ₗ[ZMod 2] (ZMod 2)[ε] :=
    FiniteHopfModuleCat.ofShrinkLinearEquiv (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε]
  let u₁ : M := e.symm 1
  let uε : M := e.symm ε
  have heps : (ε : (ZMod 2)[ε]) • u₁ = uε := by
    apply e.injective
    rw [e.map_smul]
    simp [u₁, uε, smul_eq_mul]
  have hbraid :
      BialgebraModule.tensorEquiv (ZMod 2) (ZMod 2)[ε] M M
          ((β_ M M).hom.hom.hom (BialgebraModule.tmul (ZMod 2) (ZMod 2)[ε] u₁ u₁)) =
        u₁ ⊗ₜ[ZMod 2] u₁ + uε ⊗ₜ[ZMod 2] uε := by
    rw [verlindeBraidedCategory_tensorEquiv_braiding_hom_tmul (K := ZMod 2) M M u₁ u₁, heps]
  refine ⟨inferInstance, hbraid, fun h ↦ ?_⟩
  have ht := congrArg (BialgebraModule.tensorEquiv (ZMod 2) (ZMod 2)[ε] M M) h
  rw [hbraid, BialgebraModule.tensorEquiv_tmul] at ht
  change u₁ ⊗ₜ[ZMod 2] u₁ + uε ⊗ₜ[ZMod 2] uε = u₁ ⊗ₜ[ZMod 2] u₁ at ht
  have hev := congrArg
    ((PaperLib.DualNumber.sndEval (ZMod 2)) ∘ₗ (_root_.TensorProduct.congr ek ek).toLinearMap) ht
  have hk1 : ek u₁ = 1 :=
    (FiniteHopfModuleCat.ofShrinkLinearEquiv_apply (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε] u₁).trans
      (e.apply_symm_apply 1)
  have hkε : ek uε = ε :=
    (FiniteHopfModuleCat.ofShrinkLinearEquiv_apply (ZMod 2) (ZMod 2)[ε] (ZMod 2)[ε] uε).trans
      (e.apply_symm_apply ε)
  simp [PaperLib.DualNumber.sndEval_tmul, hk1, hkε] at hev

/-- Negative `[Nontrivial]` characteristic-`≠ 2` witness over `ℚ`: `ℚ[ε]` admits no `ℚ`-algebra
homomorphism `f : ℚ[ε] →ₐ[ℚ] ℚ[ε] ⊗[ℚ] ℚ[ε]` sending `ε ↦ 1 ⊗ ε + ε ⊗ 1`. -/
theorem not_exists_algHom_comul_eps_rat :
    Nontrivial ℚ[ε] ∧
      ¬ ∃ f : ℚ[ε] →ₐ[ℚ] ℚ[ε] ⊗[ℚ] ℚ[ε],
          f (ε : ℚ[ε]) = (1 : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε]) + (ε : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε]) :=
  ⟨inferInstance, not_exists_algHom_comul_eps_of_two_ne_zero (by norm_num)⟩

end Witnesses

end DualNumber
