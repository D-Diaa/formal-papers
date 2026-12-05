/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.SpecialLinearTwo.Automorphisms

import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Macbeath Triples in `SL(2, R)`

This module develops Macbeath's theory of triples `(X, Y, Z)` in `SL(2, R)` satisfying
`X * Y * Z = 1` with prescribed traces `(a, b, c)`, singularity via the Fricke discriminant and
Macbeath's ternary quadratic form, nonemptiness over every finite field, and `GL(2, F)`- and
`SL(2, F)`-conjugacy classification in the nonsingular regime.

## Main declarations

* `Matrix.SpecialLinearGroup.SL2Triple`, `Matrix.SpecialLinearGroup.SL2Triple.map`,
  `Matrix.SpecialLinearGroup.SL2Triple.invTriple`, `Matrix.SpecialLinearGroup.traceTripleSet`:
  triples `(X, Y, Z)` in `SL(2, R)` with `X * Y * Z = 1`, conjugation actions of `GL(2, R)` and
  `SL(2, R)`, and the trace fiber `traceTripleSet R a b c`.
* `Matrix.SpecialLinearGroup.frickeDisc`, `Matrix.SpecialLinearGroup.macbeathQuadForm`,
  `Matrix.SpecialLinearGroup.macbeathPolar`, `Matrix.SpecialLinearGroup.IsSingularMacbeathForm`,
  `Matrix.SpecialLinearGroup.isSingularMacbeathForm_iff_frickeDisc_eq_zero`,
  `Matrix.SpecialLinearGroup.SL2Triple.IsSingular`: equivalence between singularity of Macbeath's
  quadratic form and vanishing of `a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 4` over arbitrary fields.
* `Matrix.SpecialLinearGroup.nonempty_traceTripleSet`: nonemptiness of `traceTripleSet F a b c`
  for every finite field `F` of arbitrary characteristic.
* `Matrix.SpecialLinearGroup.SL2Triple.traceGramMatrix`,
  `Matrix.SpecialLinearGroup.det_traceGramMatrix`,
  `Matrix.SpecialLinearGroup.SL2Triple.linearIndependent_basisFamily`,
  `Matrix.SpecialLinearGroup.SL2Triple.basis`: the trace Gram determinant `-(frickeDisc a b c) ^ 2`
  and the `F`-basis `{1, X, Y, X * Y}` of `Matrix (Fin 2) (Fin 2) F` for nonsingular triples.
* `Matrix.SpecialLinearGroup.exists_gl2_conj_of_mem_traceTripleSet`,
  `Matrix.SpecialLinearGroup.stabilizer_gl2_sl2Triple`,
  `Matrix.SpecialLinearGroup.exists_sl2_algClosure_conj_of_mem_traceTripleSet`,
  `Matrix.SpecialLinearGroup.natCard_orbit_traceTripleSet_of_two_ne_zero`,
  `Matrix.SpecialLinearGroup.natCard_orbit_traceTripleSet_of_char_two`: transitivity of `GL(2, F)`
  via Skolem–Noether, `SL(2, AlgebraicClosure F)`-conjugacy, and exact `SL(2, F)`-orbit counts.
-/

@[expose] public section

open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

section SL2Triples

private def sl2Mat {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) : SL(2, R) :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d, by rw [Matrix.det_fin_two]; exact h⟩

@[simp] private theorem coe_sl2Mat {R : Type*} [CommRing R] (a b c d : R)
    (h : a * d - b * c = 1) : (sl2Mat a b c d h : Matrix (Fin 2) (Fin 2) R) =
      Matrix.of fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := rfl

private theorem trace_sl2Mat {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    (sl2Mat a b c d h : Matrix (Fin 2) (Fin 2) R).trace = a + d := by
  rw [Matrix.trace_fin_two, coe_sl2Mat]; rfl

/-- Conjugation by the identity in `GL(2, R)` fixes every element of `SL(2, R)`. -/
@[simp] theorem conjGL_one {R : Type*} [CommRing R] (M : SL(2, R)) :
    conjGL (1 : GL (Fin 2) R) M = M := by apply Subtype.ext; simp [coe_conjGL]

/-- Inversion in `SL(2, R)` preserves the matrix trace. -/
theorem trace_coe_inv {R : Type*} [CommRing R] (M : SL(2, R)) :
    ((M⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (M : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]

/-- Conjugation of `SL(2, R)` by `GL(2, R)` preserves the matrix trace. -/
theorem trace_coe_conjGL {R : Type*} [CommRing R] (P : GL (Fin 2) R) (M : SL(2, R)) :
    (conjGL P M : Matrix (Fin 2) (Fin 2) R).trace = (M : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [coe_conjGL, Matrix.trace_mul_cycle]
  have hinv : (((P⁻¹ : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
      (P : Matrix (Fin 2) (Fin 2) R)) = 1 := Units.inv_mul P
  rw [hinv, Matrix.one_mul]

/-- Base change of an `SL(2, R)` matrix along a ring homomorphism preserves traces. -/
theorem trace_coe_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (M : SL(2, R)) :
    ((Matrix.SpecialLinearGroup.map f M : SL(2, S)) : Matrix (Fin 2) (Fin 2) S).trace =
      f (M : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add]; simp [map_apply_coe]

/-- A triple `(X, Y, Z)` of matrices in `SL(2, R)` satisfying `X * Y * Z = 1`. -/
@[ext] structure SL2Triple (R : Type*) [CommRing R] where
  /-- The first matrix in the triple. -/
  X : SL(2, R)
  /-- The second matrix in the triple. -/
  Y : SL(2, R)
  /-- The third matrix in the triple. -/
  Z : SL(2, R)
  /-- The product relation `X * Y * Z = 1`. -/
  mul_eq_one : X * Y * Z = 1

/-- In an `SL2Triple R`, `Z = (X * Y)⁻¹`. -/
theorem SL2Triple.z_eq_inv_mul {R : Type*} [CommRing R] (t : SL2Triple R) : t.Z = (t.X * t.Y)⁻¹ :=
  eq_inv_of_mul_eq_one_right t.mul_eq_one

/-- In an `SL2Triple R`, `X * Y = Z⁻¹`. -/
theorem SL2Triple.mul_xy_eq_z_inv {R : Type*} [CommRing R] (t : SL2Triple R) : t.X * t.Y = t.Z⁻¹ :=
  (inv_eq_of_mul_eq_one_left t.mul_eq_one).symm

/-- In an `SL2Triple R`, `tr (X * Y) = tr Z`. -/
theorem SL2Triple.trace_coe_mul_xy {R : Type*} [CommRing R] (t : SL2Triple R) :
    ((t.X * t.Y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace =
      (t.Z : Matrix (Fin 2) (Fin 2) R).trace := by rw [t.mul_xy_eq_z_inv, trace_coe_inv]

/-- Functorial base change of an `SL2Triple R` along a ring homomorphism `f : R →+* S`. -/
def SL2Triple.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : SL2Triple R) :
    SL2Triple S where
  X := Matrix.SpecialLinearGroup.map f t.X; Y := Matrix.SpecialLinearGroup.map f t.Y
  Z := Matrix.SpecialLinearGroup.map f t.Z
  mul_eq_one := by rw [← map_mul, ← map_mul, t.mul_eq_one, map_one]

@[simp] theorem SL2Triple.map_X {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : SL2Triple R) : (t.map f).X = Matrix.SpecialLinearGroup.map f t.X := rfl

@[simp] theorem SL2Triple.map_Y {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : SL2Triple R) : (t.map f).Y = Matrix.SpecialLinearGroup.map f t.Y := rfl

@[simp] theorem SL2Triple.map_Z {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : SL2Triple R) : (t.map f).Z = Matrix.SpecialLinearGroup.map f t.Z := rfl

@[simp] theorem SL2Triple.map_id {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.map (RingHom.id R) = t := by ext1 <;> simp

@[simp] theorem SL2Triple.map_comp {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) (t : SL2Triple R) :
    (t.map f).map g = t.map (g.comp f) := by ext1 <;> simp [← MonoidHom.comp_apply]

/-- The inverse triple `(X⁻¹, Y⁻¹, Y * X)` attached to `(X, Y, Z)` with `X * Y * Z = 1`. -/
def SL2Triple.invTriple {R : Type*} [CommRing R] (t : SL2Triple R) : SL2Triple R where
  X := t.X⁻¹; Y := t.Y⁻¹; Z := t.Y * t.X; mul_eq_one := by group

@[simp] theorem SL2Triple.invTriple_X {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.invTriple.X = t.X⁻¹ := rfl

@[simp] theorem SL2Triple.invTriple_Y {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.invTriple.Y = t.Y⁻¹ := rfl

@[simp] theorem SL2Triple.invTriple_Z {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.invTriple.Z = t.Y * t.X := rfl

@[simp] theorem SL2Triple.invTriple_invTriple {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.invTriple.invTriple = t := by ext1 <;> simp [t.z_eq_inv_mul]

/-- The third entry `Y * X` of `t.invTriple` has the same trace as `t.Z`. -/
theorem SL2Triple.trace_invTriple_Z {R : Type*} [CommRing R] (t : SL2Triple R) :
    (t.invTriple.Z : Matrix (Fin 2) (Fin 2) R).trace =
      (t.Z : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [invTriple_Z, coe_mul, Matrix.trace_mul_comm, ← coe_mul, t.trace_coe_mul_xy]

/-- Simultaneous conjugation action of `GL(2, R)` on `SL2Triple R`. -/
instance instMulActionGLSL2Triple {R : Type*} [CommRing R] :
    MulAction (GL (Fin 2) R) (SL2Triple R) where
  smul P t := { X := conjGL P t.X, Y := conjGL P t.Y, Z := conjGL P t.Z
                mul_eq_one := by rw [← map_mul, ← map_mul, t.mul_eq_one, map_one] }
  one_smul t := by ext1 <;> exact conjGL_one _
  mul_smul P Q t := by ext1 <;> exact conjGL_mul P Q _

@[simp] theorem SL2Triple.smul_X {R : Type*} [CommRing R] (P : GL (Fin 2) R) (t : SL2Triple R) :
    (P • t).X = conjGL P t.X := rfl

@[simp] theorem SL2Triple.smul_Y {R : Type*} [CommRing R] (P : GL (Fin 2) R) (t : SL2Triple R) :
    (P • t).Y = conjGL P t.Y := rfl

@[simp] theorem SL2Triple.smul_Z {R : Type*} [CommRing R] (P : GL (Fin 2) R) (t : SL2Triple R) :
    (P • t).Z = conjGL P t.Z := rfl

/-- Simultaneous conjugation action of `SL(2, R)` on `SL2Triple R`, compatible with `toGL`. -/
instance instMulActionSLSL2Triple {R : Type*} [CommRing R] : MulAction SL(2, R) (SL2Triple R) :=
  MulAction.compHom (SL2Triple R) (toGL (n := Fin 2) (R := R))

/-- Compatibility between `GL(2, R)` and `SL(2, R)` actions on `SL2Triple R`. -/
theorem SL2Triple.toGL_smul {R : Type*} [CommRing R] (g : SL(2, R)) (t : SL2Triple R) :
    toGL g • t = g • t := rfl

@[simp] theorem SL2Triple.sl_smul_X {R : Type*} [CommRing R] (g : SL(2, R)) (t : SL2Triple R) :
    (g • t).X = g * t.X * g⁻¹ := conjGL_toGL g t.X

@[simp] theorem SL2Triple.sl_smul_Y {R : Type*} [CommRing R] (g : SL(2, R)) (t : SL2Triple R) :
    (g • t).Y = g * t.Y * g⁻¹ := conjGL_toGL g t.Y

@[simp] theorem SL2Triple.sl_smul_Z {R : Type*} [CommRing R] (g : SL(2, R)) (t : SL2Triple R) :
    (g • t).Z = g * t.Z * g⁻¹ := conjGL_toGL g t.Z

/-- Conjugation by `GL(2, R)` commutes with `SL2Triple.invTriple`. -/
theorem SL2Triple.smul_invTriple {R : Type*} [CommRing R] (P : GL (Fin 2) R) (t : SL2Triple R) :
    P • t.invTriple = (P • t).invTriple := by ext1 <;> simp

/-- Base change along `f : R →+* S` commutes with `SL2Triple.invTriple`. -/
theorem SL2Triple.map_invTriple {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (t : SL2Triple R) : (t.invTriple).map f = (t.map f).invTriple := by ext1 <;> simp

/-- The set `E(a, b, c)` of triples `(X, Y, Z)` in `SL(2, R)` with `X * Y * Z = 1` and traces
`(a, b, c)`. -/
def traceTripleSet (R : Type*) [CommRing R] (a b c : R) : Set (SL2Triple R) :=
  {t | (t.X : Matrix (Fin 2) (Fin 2) R).trace = a ∧
    (t.Y : Matrix (Fin 2) (Fin 2) R).trace = b ∧ (t.Z : Matrix (Fin 2) (Fin 2) R).trace = c}

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.traceTripleSet`. -/
theorem traceTripleSet_def (R : Type*) [CommRing R] (a b c : R) :
    traceTripleSet R a b c = {t : SL2Triple R | (t.X : Matrix (Fin 2) (Fin 2) R).trace = a ∧
      (t.Y : Matrix (Fin 2) (Fin 2) R).trace = b ∧ (t.Z : Matrix (Fin 2) (Fin 2) R).trace = c} :=
  rfl

@[simp] theorem mem_traceTripleSet_iff {R : Type*} [CommRing R] {a b c : R} {t : SL2Triple R} :
    t ∈ traceTripleSet R a b c ↔ (t.X : Matrix (Fin 2) (Fin 2) R).trace = a ∧
      (t.Y : Matrix (Fin 2) (Fin 2) R).trace = b ∧ (t.Z : Matrix (Fin 2) (Fin 2) R).trace = c :=
  Iff.rfl

theorem invTriple_mem_traceTripleSet_iff {R : Type*} [CommRing R] {a b c : R} {t : SL2Triple R} :
    t.invTriple ∈ traceTripleSet R a b c ↔ t ∈ traceTripleSet R a b c := by
  rw [mem_traceTripleSet_iff, SL2Triple.invTriple_X, SL2Triple.invTriple_Y, trace_coe_inv,
    trace_coe_inv, SL2Triple.trace_invTriple_Z, mem_traceTripleSet_iff]

/-- `SL2Triple.invTriple` preserves `traceTripleSet R a b c`. -/
theorem invTriple_mem_traceTripleSet {R : Type*} [CommRing R] {a b c : R} {t : SL2Triple R}
    (ht : t ∈ traceTripleSet R a b c) : t.invTriple ∈ traceTripleSet R a b c :=
  invTriple_mem_traceTripleSet_iff.mpr ht

theorem smul_mem_traceTripleSet_iff {R : Type*} [CommRing R] {a b c : R} (P : GL (Fin 2) R)
    {t : SL2Triple R} : P • t ∈ traceTripleSet R a b c ↔ t ∈ traceTripleSet R a b c := by
  simp only [mem_traceTripleSet_iff, SL2Triple.smul_X, SL2Triple.smul_Y, SL2Triple.smul_Z,
    trace_coe_conjGL]

/-- Base change along `f : R →+* S` carries `traceTripleSet R a b c` into
`traceTripleSet S (f a) (f b) (f c)`. -/
theorem map_mem_traceTripleSet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a b c : R} {t : SL2Triple R} (ht : t ∈ traceTripleSet R a b c) :
    t.map f ∈ traceTripleSet S (f a) (f b) (f c) := by
  rw [mem_traceTripleSet_iff] at ht ⊢
  simp only [SL2Triple.map_X, SL2Triple.map_Y, SL2Triple.map_Z, trace_coe_map, ht.1, ht.2.1,
    ht.2.2, and_self]

/-- Induced conjugation action of `GL(2, R)` on `traceTripleSet R a b c`. -/
instance instMulActionGLTraceTripleSet {R : Type*} [CommRing R] (a b c : R) :
    MulAction (GL (Fin 2) R) (traceTripleSet R a b c) where
  smul P t := ⟨P • t.1, (smul_mem_traceTripleSet_iff P).mpr t.2⟩
  one_smul t := Subtype.ext (one_smul _ t.1)
  mul_smul P Q t := Subtype.ext (mul_smul P Q t.1)

@[simp] theorem coe_gl_smul_traceTripleSet {R : Type*} [CommRing R] {a b c : R}
    (P : GL (Fin 2) R) (t : traceTripleSet R a b c) :
    ((P • t : traceTripleSet R a b c) : SL2Triple R) = P • (t : SL2Triple R) := rfl

/-- Induced conjugation action of `SL(2, R)` on `traceTripleSet R a b c`. -/
instance instMulActionSLTraceTripleSet {R : Type*} [CommRing R] (a b c : R) :
    MulAction SL(2, R) (traceTripleSet R a b c) :=
  MulAction.compHom (traceTripleSet R a b c) (toGL (n := Fin 2) (R := R))

/-- Compatibility between `GL(2, R)` and `SL(2, R)` actions on `traceTripleSet R a b c`. -/
theorem toGL_smul_traceTripleSet {R : Type*} [CommRing R] {a b c : R}
    (g : SL(2, R)) (t : traceTripleSet R a b c) : toGL g • t = g • t := rfl

@[simp] theorem coe_sl_smul_traceTripleSet {R : Type*} [CommRing R] {a b c : R}
    (g : SL(2, R)) (t : traceTripleSet R a b c) :
    ((g • t : traceTripleSet R a b c) : SL2Triple R) = g • (t : SL2Triple R) := rfl

end SL2Triples

/-! ### 2. Fricke discriminant, Macbeath's quadratic form, and singularity -/

section Singularity

/-- The Fricke discriminant `a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 4` of `(a, b, c)`. -/
def frickeDisc {R : Type*} [CommRing R] (a b c : R) : R := a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 4

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.frickeDisc`. -/
theorem frickeDisc_def {R : Type*} [CommRing R] (a b c : R) :
    frickeDisc a b c = a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 4 := rfl

@[simp] theorem map_frickeDisc {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b c : R) :
    frickeDisc (f a) (f b) (f c) = f (frickeDisc a b c) := by
  simp only [frickeDisc_def, map_sub, map_add, map_pow, map_mul, map_ofNat]

/-- Macbeath's ternary quadratic form
`v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + a * v 1 * v 2 + b * v 2 * v 0 + c * v 0 * v 1`. -/
def macbeathQuadForm {R : Type*} [CommRing R] (a b c : R) (v : Fin 3 → R) : R :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + a * v 1 * v 2 + b * v 2 * v 0 + c * v 0 * v 1

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.macbeathQuadForm`. -/
theorem macbeathQuadForm_def {R : Type*} [CommRing R] (a b c : R) (v : Fin 3 → R) :
    macbeathQuadForm a b c v =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + a * v 1 * v 2 + b * v 2 * v 0 + c * v 0 * v 1 := rfl

/-- The polarization bilinear form `Q(v + w) - Q(v) - Q(w)` of `macbeathQuadForm a b c`. -/
def macbeathPolar {R : Type*} [CommRing R] (a b c : R) (v w : Fin 3 → R) : R :=
  macbeathQuadForm a b c (v + w) - macbeathQuadForm a b c v - macbeathQuadForm a b c w

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.macbeathPolar`. -/
theorem macbeathPolar_def {R : Type*} [CommRing R] (a b c : R) (v w : Fin 3 → R) :
    macbeathPolar a b c v w =
      macbeathQuadForm a b c (v + w) - macbeathQuadForm a b c v - macbeathQuadForm a b c w := rfl

private theorem macbeathPolar_eq {R : Type*} [CommRing R] (a b c : R) (v w : Fin 3 → R) :
    macbeathPolar a b c v w = (2 * v 0 + c * v 1 + b * v 2) * w 0 +
      (c * v 0 + 2 * v 1 + a * v 2) * w 1 + (b * v 0 + a * v 1 + 2 * v 2) * w 2 := by
  simp only [macbeathPolar_def, macbeathQuadForm_def, Pi.add_apply]; ring

/-- Singularity of Macbeath's ternary quadratic form: existence of a nonzero vector in the radical
of both `macbeathQuadForm a b c` and its polar bilinear form `macbeathPolar a b c`. -/
def IsSingularMacbeathForm {R : Type*} [CommRing R] (a b c : R) : Prop :=
  ∃ v : Fin 3 → R, v ≠ 0 ∧ macbeathQuadForm a b c v = 0 ∧ ∀ w, macbeathPolar a b c v w = 0

/-- Characterization of `Matrix.SpecialLinearGroup.IsSingularMacbeathForm`. -/
theorem isSingularMacbeathForm_iff {R : Type*} [CommRing R] (a b c : R) :
    IsSingularMacbeathForm a b c ↔ ∃ v : Fin 3 → R, v ≠ 0 ∧ macbeathQuadForm a b c v = 0 ∧
      ∀ w, macbeathPolar a b c v w = 0 := Iff.rfl

private theorem forall_macbeathPolar_eq_zero_iff {R : Type*} [CommRing R]
    (a b c : R) (v : Fin 3 → R) :
    (∀ w, macbeathPolar a b c v w = 0) ↔ 2 * v 0 + c * v 1 + b * v 2 = 0 ∧
      c * v 0 + 2 * v 1 + a * v 2 = 0 ∧ b * v 0 + a * v 1 + 2 * v 2 = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ w ↦ by rw [macbeathPolar_eq, h0, h1, h2]; ring⟩
  · simpa [macbeathPolar_eq] using h ![1, 0, 0]
  · simpa [macbeathPolar_eq] using h ![0, 1, 0]
  · simpa [macbeathPolar_eq] using h ![0, 0, 1]

private theorem frickeDisc_eq_zero_of_two_eq_zero_of_ne {F : Type*} [Field F]
    (h2 : (2 : F) = 0) {a b c x y z : F} (ha : a ≠ 0) (hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h1 : a * y = b * x) (h2p : a * z = c * x)
    (hQ : x ^ 2 + y ^ 2 + z ^ 2 + a * y * z + b * z * x + c * x * y = 0) :
    frickeDisc a b c = 0 := by
  have hx : x ≠ 0 := fun hx0 ↦ by
    subst hx0
    rcases hnz with h | h | h
    · exact h rfl
    · exact h ((mul_eq_zero.mp (by simpa using h1)).resolve_left ha)
    · exact h ((mul_eq_zero.mp (by simpa using h2p)).resolve_left ha)
  have hQ' : a ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + a * y * z + b * z * x + c * x * y) =
      a ^ 2 * x ^ 2 + (a * y) ^ 2 + (a * z) ^ 2 +
        a * (a * y) * (a * z) + b * x * a * (a * z) + c * x * a * (a * y) := by ring
  rw [hQ, mul_zero, h1, h2p] at hQ'
  exact (mul_eq_zero.mp (show x ^ 2 * frickeDisc a b c = 0 by
    rw [frickeDisc_def]; linear_combination -hQ' - (2 * a * b * c * x ^ 2 + 2 * x ^ 2) * h2)
    ).resolve_left (pow_ne_zero 2 hx)

private theorem isSingularMacbeathForm_iff_of_two_eq_zero {F : Type*} [Field F]
    (h2 : (2 : F) = 0) (a b c : F) : IsSingularMacbeathForm a b c ↔ frickeDisc a b c = 0 := by
  rw [isSingularMacbeathForm_iff]; constructor
  · rintro ⟨v, hv, hQ, hP⟩
    obtain ⟨h0, h1, h2p⟩ := (forall_macbeathPolar_eq_zero_iff a b c v).mp hP
    simp only [h2, zero_mul, zero_add, add_zero] at h0 h1 h2p
    have h0' : c * v 1 = b * v 2 := by linear_combination h0 - b * v 2 * h2
    have h1' : a * v 2 = c * v 0 := by linear_combination h1 - c * v 0 * h2
    have h2' : a * v 1 = b * v 0 := by linear_combination h2p - b * v 0 * h2
    have hnz : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra! h; apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2]
    rw [macbeathQuadForm_def] at hQ
    by_cases ha : a ≠ 0
    · exact frickeDisc_eq_zero_of_two_eq_zero_of_ne h2 ha hnz h2' h1' hQ
    · by_cases hb : b ≠ 0
      · have := frickeDisc_eq_zero_of_two_eq_zero_of_ne h2 hb (by tauto) h0'.symm h2'.symm
          (by linear_combination hQ)
        rw [frickeDisc_def] at this ⊢; linear_combination this
      · by_cases hc : c ≠ 0
        · have := frickeDisc_eq_zero_of_two_eq_zero_of_ne h2 hc (by tauto) h1'.symm h0'
            (by linear_combination hQ)
          rw [frickeDisc_def] at this ⊢; linear_combination this
        · push Not at ha hb hc; rw [frickeDisc_def, ha, hb, hc]; linear_combination -2 * h2
  · intro hdisc
    by_cases habc : a = 0 ∧ b = 0 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := habc
      refine ⟨![1, 1, 0], fun h ↦ by simpa using congrFun h 0,
        by rw [macbeathQuadForm_def]; simp; linear_combination h2,
        (forall_macbeathPolar_eq_zero_iff 0 0 0 _).mpr ⟨by simp [h2], by simp [h2], by simp [h2]⟩⟩
    · refine ⟨![a, b, c], fun h ↦ habc ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, ?_, ?_⟩
      · rw [macbeathQuadForm_def]; rw [frickeDisc_def] at hdisc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination hdisc + (2 * a * b * c + 2) * h2
      · rw [forall_macbeathPolar_eq_zero_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨by linear_combination (a + b * c) * h2, by linear_combination (b + a * c) * h2,
          by linear_combination (c + a * b) * h2⟩

private theorem isSingularMacbeathForm_iff_of_two_ne_zero {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (a b c : F) : IsSingularMacbeathForm a b c ↔ frickeDisc a b c = 0 := by
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => c | 0, 2 => b | 1, 0 => c | 1, 1 => 2 | 1, 2 => a
    | 2, 0 => b | 2, 1 => a | 2, 2 => 2
  have hMdet : M.det = -2 * frickeDisc a b c := by
    rw [Matrix.det_fin_three, frickeDisc_def]; simp only [M, Matrix.of_apply]; ring
  have hMmul : ∀ v : Fin 3 → F, M *ᵥ v = 0 ↔ ∀ w, macbeathPolar a b c v w = 0 := fun v ↦ by
    rw [forall_macbeathPolar_eq_zero_iff]
    refine ⟨fun hv ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2p⟩ ↦ by ext i; fin_cases i <;>
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using ‹_›⟩
    · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 0
    · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 1
    · simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv 2
  have hQ_of_polar : ∀ v : Fin 3 → F,
      (∀ w, macbeathPolar a b c v w = 0) → macbeathQuadForm a b c v = 0 := fun v hv ↦ by
    have hvv := hv v; rw [macbeathPolar_eq] at hvv
    exact (mul_eq_zero.mp (by rw [macbeathQuadForm_def]; linear_combination hvv)).resolve_left h2
  rw [isSingularMacbeathForm_iff]; constructor
  · rintro ⟨v, hv, _, hP⟩
    have hdet0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, (hMmul v).mpr hP⟩
    rw [hMdet] at hdet0; exact (mul_eq_zero.mp hdet0).resolve_left (neg_ne_zero.mpr h2)
  · intro hdisc
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [hMdet, hdisc, mul_zero])
    exact ⟨v, hv, hQ_of_polar v ((hMmul v).mp hv0), (hMmul v).mp hv0⟩

/-- Over any field `F` (of arbitrary characteristic, including `2`), Macbeath's ternary quadratic
form `macbeathQuadForm a b c` is singular if and only if `frickeDisc a b c = 0`. -/
theorem isSingularMacbeathForm_iff_frickeDisc_eq_zero {F : Type*} [Field F] (a b c : F) :
    IsSingularMacbeathForm a b c ↔ frickeDisc a b c = 0 := by
  by_cases h2 : (2 : F) = 0
  · exact isSingularMacbeathForm_iff_of_two_eq_zero h2 a b c
  · exact isSingularMacbeathForm_iff_of_two_ne_zero h2 a b c

/-- Singularity of an `SL2Triple R`: vanishing of the Fricke discriminant of its trace triple. -/
def SL2Triple.IsSingular {R : Type*} [CommRing R] (t : SL2Triple R) : Prop :=
  frickeDisc (t.X : Matrix (Fin 2) (Fin 2) R).trace
    (t.Y : Matrix (Fin 2) (Fin 2) R).trace (t.Z : Matrix (Fin 2) (Fin 2) R).trace = 0

/-- Characterization of `SL2Triple.IsSingular`. -/
theorem SL2Triple.isSingular_iff {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.IsSingular ↔ frickeDisc (t.X : Matrix (Fin 2) (Fin 2) R).trace
      (t.Y : Matrix (Fin 2) (Fin 2) R).trace (t.Z : Matrix (Fin 2) (Fin 2) R).trace = 0 :=
  Iff.rfl

@[simp] theorem SL2Triple.isSingular_smul_iff {R : Type*} [CommRing R]
    (P : GL (Fin 2) R) (t : SL2Triple R) : (P • t).IsSingular ↔ t.IsSingular := by
  simp only [isSingular_iff, smul_X, smul_Y, smul_Z, trace_coe_conjGL]

@[simp] theorem SL2Triple.isSingular_sl_smul_iff {R : Type*} [CommRing R]
    (g : SL(2, R)) (t : SL2Triple R) : (g • t).IsSingular ↔ t.IsSingular := by
  rw [← SL2Triple.toGL_smul, SL2Triple.isSingular_smul_iff]

@[simp] theorem SL2Triple.isSingular_invTriple_iff {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.invTriple.IsSingular ↔ t.IsSingular := by
  simp only [isSingular_iff, invTriple_X, invTriple_Y, trace_coe_inv, trace_invTriple_Z]

/-- Base change along an injective ring homomorphism preserves and reflects singularity. -/
theorem SL2Triple.isSingular_map_iff {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) (t : SL2Triple R) : (t.map f).IsSingular ↔ t.IsSingular := by
  simp only [isSingular_iff, map_X, map_Y, map_Z, trace_coe_map, map_frickeDisc]
  exact map_eq_zero_iff f hf

end Singularity

/-! ### 3. Nonemptiness of `traceTripleSet` over finite fields -/

section Nonemptiness

private theorem exists_sq_eq_of_two_eq_zero {F : Type*} [Field F] [Finite F]
    (h2 : (2 : F) = 0) (y : F) : ∃ x : F, x ^ 2 = y := by
  let frob : F →+* F :=
    { toFun := fun x ↦ x ^ 2, map_one' := one_pow 2, map_mul' := fun x z ↦ mul_pow x z 2,
      map_zero' := zero_pow (by decide),
      map_add' := fun x z ↦ by
        have h : (x + z) ^ 2 = x ^ 2 + 2 * x * z + z ^ 2 := by ring
        rw [h, h2, zero_mul, zero_mul, add_zero] }
  exact (Finite.injective_iff_surjective.mp frob.injective) y

private theorem exists_sq_add_mul_sq_eq {F : Type*} [Field F] [Finite F]
    {a : F} (ha : a ≠ 0) (b : F) : ∃ x y : F, x ^ 2 + a * y ^ 2 = b := by
  classical
  have : Fintype F := Fintype.ofFinite F
  let S : Finset F := Finset.univ.image (fun x : F ↦ x ^ 2)
  have h0S : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by ring⟩
  have hfib : ∀ s ∈ S, (Finset.univ.filter (fun x : F ↦ x ^ 2 = s)).card ≤
      if s = 0 then 1 else 2 := fun s hs ↦ by
    split_ifs with hs0
    · subst hs0; refine (Finset.card_le_card (t := {0}) fun x hx ↦ ?_).trans (by simp)
      simpa [sq_eq_zero_iff] using hx
    · obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp hs
      refine (Finset.card_le_card (t := {x₀, -x₀}) fun x hx ↦ ?_).trans Finset.card_le_two
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases mul_eq_zero.mp (show (x - x₀) * (x + x₀) = 0 by linear_combination hx - hx₀) with
        h1 | h2
      · simp [sub_eq_zero.mp h1]
      · simp [eq_neg_of_add_eq_zero_left h2]
  have hcardF : Fintype.card F ≤ 2 * S.card - 1 := by
    have hsum : Fintype.card F = ∑ s ∈ S, (Finset.univ.filter (fun x : F ↦ x ^ 2 = s)).card := by
      simpa [S] using Finset.card_eq_sum_card_fiberwise
        (f := fun x : F ↦ x ^ 2) (s := Finset.univ) (t := S)
        fun x _ ↦ Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    have hsum_if : (∑ s ∈ S, if s = 0 then 1 else 2) = 2 * S.card - 1 := by
      rw [← Finset.add_sum_erase S _ h0S]; simp only [↓reduceIte]
      have hrest : (∑ s ∈ S.erase 0, if s = 0 then 1 else 2) = 2 * (S.card - 1) := by
        rw [Finset.sum_congr rfl (fun s hs ↦ ite_eq_right (Finset.ne_of_mem_erase hs)),
          Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0S, mul_comm]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩; omega
    have hle := Finset.sum_le_sum hfib; omega
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
  let T : Finset F := S.image (fun s ↦ b - a * s)
  have hT_card : T.card = S.card := Finset.card_image_of_injective S fun u v huv ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (show a * (u - v) = 0 by linear_combination -huv)).resolve_left
      ha)
  have hnot_disj : ¬ Disjoint S T := fun hdisj ↦ by
    have hle := Finset.card_le_univ (S ∪ T)
    rw [Finset.card_union_of_disjoint hdisj, hT_card] at hle; omega
  obtain ⟨u, huS, huT⟩ := Finset.not_disjoint_iff.mp hnot_disj
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp huS
  obtain ⟨s, hsS, hs⟩ := Finset.mem_image.mp huT
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hsS
  exact ⟨x, y, by linear_combination hx + a * hy - hs⟩

private theorem nonempty_traceTripleSet_of_companion {F : Type*} [Field F]
    {a b c u v : F} (hdet : u * (b - u) - v * (v + c - a * u) = 1) :
    (traceTripleSet F a b c).Nonempty := by
  let X : SL(2, F) := sl2Mat a 1 (-1) 0 (by ring)
  let Y : SL(2, F) := sl2Mat u v (v + c - a * u) (b - u) hdet
  refine ⟨⟨X, Y, (X * Y)⁻¹, by simp⟩, ?_⟩; rw [mem_traceTripleSet_iff]
  refine ⟨by rw [trace_sl2Mat, add_zero], by rw [trace_sl2Mat]; ring, ?_⟩
  rw [trace_coe_inv, coe_mul, Matrix.trace_fin_two]
  simp only [X, Y, coe_sl2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]; ring

private theorem nonempty_traceTripleSet_of_unipotent {F : Type*} [Field F]
    {a b c s d : F} (hs : s ^ 2 = 1) (hd : d ≠ 0) (ha : s + s = a) (hc : d + s * b = c) :
    (traceTripleSet F a b c).Nonempty := by
  let X : SL(2, F) := sl2Mat s 1 0 s (by linear_combination hs)
  let Y : SL(2, F) := sl2Mat 0 (-d⁻¹) d b (by simp [hd])
  refine ⟨⟨X, Y, (X * Y)⁻¹, by simp⟩, ?_⟩; rw [mem_traceTripleSet_iff]
  refine ⟨by rw [trace_sl2Mat, ha], by rw [trace_sl2Mat, zero_add], ?_⟩
  rw [trace_coe_inv, coe_mul, Matrix.trace_fin_two]
  simp only [X, Y, coe_sl2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
  linear_combination hc

/-- **Macbeath's nonemptiness theorem**: over every finite field `F` (of arbitrary characteristic),
the trace triple fiber `traceTripleSet F a b c` is nonempty for all `a b c : F`. -/
theorem nonempty_traceTripleSet (F : Type*) [Field F] [Finite F] (a b c : F) :
    (traceTripleSet F a b c).Nonempty := by
  by_cases ha2 : a = 2
  · subst ha2; by_cases hbc : b = c
    · subst hbc; let Y : SL(2, F) := sl2Mat b 1 (-1) 0 (by ring)
      exact ⟨⟨1, Y, Y⁻¹, by simp⟩, by rw [mem_traceTripleSet_iff]; exact ⟨by simp,
        by rw [trace_sl2Mat, add_zero], by rw [trace_coe_inv, trace_sl2Mat, add_zero]⟩⟩
    · exact nonempty_traceTripleSet_of_unipotent (s := 1) (d := c - b) (by ring)
        (sub_ne_zero.mpr (Ne.symm hbc)) (by ring) (by ring)
  · by_cases ha_neg2 : a = -2
    · subst ha_neg2; by_cases hbc : b = -c
      · let Y : SL(2, F) := sl2Mat b 1 (-1) 0 (by ring)
        refine ⟨⟨-1, Y, (-1 * Y)⁻¹, by simp⟩, ?_⟩; rw [mem_traceTripleSet_iff]
        refine ⟨by simp, by rw [trace_sl2Mat, add_zero], ?_⟩
        rw [trace_coe_inv, coe_mul, coe_neg, coe_one, Matrix.neg_mul, Matrix.one_mul,
          Matrix.trace_neg, trace_sl2Mat, add_zero]
        linear_combination -hbc
      · exact nonempty_traceTripleSet_of_unipotent (s := -1) (d := b + c) (by ring)
          (fun h ↦ hbc (eq_neg_of_add_eq_zero_left h)) (by ring) (by ring)
    · by_cases h2 : (2 : F) = 0
      · have ha0 : a ≠ 0 := fun h ↦ ha2 (by linear_combination h - h2)
        let v : F := b * a⁻¹
        obtain ⟨u, hu⟩ := exists_sq_eq_of_two_eq_zero h2 (v ^ 2 + c * v + 1)
        refine nonempty_traceTripleSet_of_companion (a := a) (b := b) (c := c) (u := u) (v := v) ?_
        have hav : a * v = b := by dsimp [v]; rw [mul_comm, inv_mul_cancel_right₀ ha0]
        linear_combination -hu + u * (-hav) + (u * a * v - v ^ 2 - c * v - 1) * h2
      · have hd : 4 - a ^ 2 ≠ 0 := by
          rw [show 4 - a ^ 2 = (2 - a) * (2 + a) by ring]
          exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha2)) fun h ↦
            ha_neg2 (by linear_combination h)
        obtain ⟨u', w', huw⟩ := exists_sq_add_mul_sq_eq hd (frickeDisc a b c * (4 - a ^ 2)⁻¹)
        let v : F := 2 * w' - (2 * c - a * b) * (4 - a ^ 2)⁻¹
        let u : F := u' + (b + a * v) * (2 : F)⁻¹
        refine nonempty_traceTripleSet_of_companion (a := a) (b := b) (c := c) (u := u) (v := v) ?_
        have hid : u * (b - u) - v * (v + c - a * u) - 1 =
            -(u' ^ 2 + (4 - a ^ 2) * w' ^ 2 - frickeDisc a b c * (4 - a ^ 2)⁻¹) := by
          dsimp only [u, v]; rw [frickeDisc_def]; field_simp [h2, hd]; ring
        linear_combination hid - huw

end Nonemptiness

/-! ### 4. Basis `{1, X, Y, X * Y}`, Skolem–Noether conjugacy, and orbit counts -/

section ConjugacyAndOrbits

/-- The canonical quadruple `![1, X, Y, X * Y]` associated to an `SL2Triple R`. -/
def SL2Triple.basisFamily {R : Type*} [CommRing R] (t : SL2Triple R) :
    Fin 4 → Matrix (Fin 2) (Fin 2) R := fun i ↦ match i with
  | 0 => 1 | 1 => (t.X : Matrix (Fin 2) (Fin 2) R)
  | 2 => (t.Y : Matrix (Fin 2) (Fin 2) R) | 3 => ((t.X * t.Y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)

@[simp] theorem SL2Triple.basisFamily_zero {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.basisFamily 0 = 1 := rfl

@[simp] theorem SL2Triple.basisFamily_one {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.basisFamily 1 = (t.X : Matrix (Fin 2) (Fin 2) R) := rfl

@[simp] theorem SL2Triple.basisFamily_two {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.basisFamily 2 = (t.Y : Matrix (Fin 2) (Fin 2) R) := rfl

@[simp] theorem SL2Triple.basisFamily_three {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.basisFamily 3 = ((t.X * t.Y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := rfl

/-- The `4 × 4` trace Gram matrix `G i j = tr (E i * E j)` for `E = ![1, X, Y, X * Y]`. -/
def SL2Triple.traceGramMatrix {R : Type*} [CommRing R] (t : SL2Triple R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j : Fin 4 ↦ (t.basisFamily i * t.basisFamily j).trace

/-- Definitional unfolding of `SL2Triple.traceGramMatrix`. -/
theorem SL2Triple.traceGramMatrix_def {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.traceGramMatrix = Matrix.of fun i j : Fin 4 ↦ (t.basisFamily i * t.basisFamily j).trace :=
  rfl

@[simp] theorem SL2Triple.traceGramMatrix_apply {R : Type*} [CommRing R] (t : SL2Triple R)
    (i j : Fin 4) : t.traceGramMatrix i j = (t.basisFamily i * t.basisFamily j).trace := rfl

private theorem coe_sq_eq_trace_smul_sub_one {R : Type*} [CommRing R] (M : SL(2, R)) :
    (M : Matrix (Fin 2) (Fin 2) R) * M =
      (M : Matrix (Fin 2) (Fin 2) R).trace • (M : Matrix (Fin 2) (Fin 2) R) - 1 := by
  rw [← sq, Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two, M.det_coe, one_smul]

private theorem coe_inv_eq_trace_smul_one_sub {R : Type*} [CommRing R] (M : SL(2, R)) :
    ((M⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (M : Matrix (Fin 2) (Fin 2) R).trace • 1 - (M : Matrix (Fin 2) (Fin 2) R) := by
  rw [coe_inv, Matrix.adjugate_fin_two_eq_trace_smul_one_sub]

private theorem trace_sq_coe {R : Type*} [CommRing R] (M : SL(2, R)) :
    ((M : Matrix (Fin 2) (Fin 2) R) * M).trace = (M : Matrix (Fin 2) (Fin 2) R).trace ^ 2 - 2 := by
  rw [coe_sq_eq_trace_smul_sub_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_one, Fintype.card_fin]; push_cast; ring

private theorem trace_mul_sq_left {R : Type*} [CommRing R] (A B : SL(2, R)) :
    ((A : Matrix (Fin 2) (Fin 2) R) * A * B).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace * ((A : Matrix (Fin 2) (Fin 2) R) * B).trace -
        (B : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [coe_sq_eq_trace_smul_sub_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

private theorem trace_mul_sq_right {R : Type*} [CommRing R] (A B : SL(2, R)) :
    ((A : Matrix (Fin 2) (Fin 2) R) * (B * B)).trace =
      (B : Matrix (Fin 2) (Fin 2) R).trace * ((A : Matrix (Fin 2) (Fin 2) R) * B).trace -
        (A : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [coe_sq_eq_trace_smul_sub_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

private theorem coe_yx_eq {R : Type*} [CommRing R] (t : SL2Triple R) :
    (t.Y : Matrix (Fin 2) (Fin 2) R) * t.X =
      ((t.Z : Matrix (Fin 2) (Fin 2) R).trace -
          (t.X : Matrix (Fin 2) (Fin 2) R).trace * (t.Y : Matrix (Fin 2) (Fin 2) R).trace) • 1 +
        (t.Y : Matrix (Fin 2) (Fin 2) R).trace • (t.X : Matrix (Fin 2) (Fin 2) R) +
        (t.X : Matrix (Fin 2) (Fin 2) R).trace • (t.Y : Matrix (Fin 2) (Fin 2) R) -
        ((t.X * t.Y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) := by
  set a := (t.X : Matrix (Fin 2) (Fin 2) R).trace
  set b := (t.Y : Matrix (Fin 2) (Fin 2) R).trace
  set c := (t.Z : Matrix (Fin 2) (Fin 2) R).trace
  have hxy : ((t.X * t.Y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) +
      (((t.X * t.Y)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) = c • 1 := by
    rw [coe_inv_eq_trace_smul_one_sub, t.trace_coe_mul_xy]; abel
  have hinv_sl : (t.X * t.Y)⁻¹ = t.Y⁻¹ * t.X⁻¹ := _root_.mul_inv_rev t.X t.Y
  have hinv_prod : (((t.X * t.Y)⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (b • 1 - (t.Y : Matrix (Fin 2) (Fin 2) R)) * (a • 1 - (t.X : Matrix (Fin 2) (Fin 2) R)) := by
    rw [hinv_sl, coe_mul, coe_inv_eq_trace_smul_one_sub, coe_inv_eq_trace_smul_one_sub]
  have hexp : (b • 1 - (t.Y : Matrix (Fin 2) (Fin 2) R)) *
      (a • 1 - (t.X : Matrix (Fin 2) (Fin 2) R)) =
      (a * b) • 1 - b • (t.X : Matrix (Fin 2) (Fin 2) R) -
        a • (t.Y : Matrix (Fin 2) (Fin 2) R) +
        (t.Y : Matrix (Fin 2) (Fin 2) R) * (t.X : Matrix (Fin 2) (Fin 2) R) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]; abel
  rw [hinv_prod, hexp] at hxy; rw [sub_smul]
  calc (t.Y : Matrix (Fin 2) (Fin 2) R) * t.X
      = c • 1 - ((t.X * t.Y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) - (a * b) • 1 +
          b • (t.X : Matrix (Fin 2) (Fin 2) R) + a • (t.Y : Matrix (Fin 2) (Fin 2) R) := by
        rw [← hxy]; abel
    _ = _ := by abel

/-- The determinant of the `4 × 4` trace Gram matrix of `![1, X, Y, X * Y]` equals
`-(frickeDisc tr(X) tr(Y) tr(Z)) ^ 2`. -/
theorem det_traceGramMatrix {R : Type*} [CommRing R] (t : SL2Triple R) :
    t.traceGramMatrix.det =
      -(frickeDisc (t.X : Matrix (Fin 2) (Fin 2) R).trace
        (t.Y : Matrix (Fin 2) (Fin 2) R).trace (t.Z : Matrix (Fin 2) (Fin 2) R).trace) ^ 2 := by
  set a := (t.X : Matrix (Fin 2) (Fin 2) R).trace
  set b := (t.Y : Matrix (Fin 2) (Fin 2) R).trace
  set c := (t.Z : Matrix (Fin 2) (Fin 2) R).trace
  let G₀ : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j : Fin 4 ↦ match i, j with
    | 0, 0 => 2     | 0, 1 => a         | 0, 2 => b         | 0, 3 => c
    | 1, 0 => a     | 1, 1 => a ^ 2 - 2 | 1, 2 => c         | 1, 3 => a * c - b
    | 2, 0 => b     | 2, 1 => c         | 2, 2 => b ^ 2 - 2 | 2, 3 => b * c - a
    | 3, 0 => c     | 3, 1 => a * c - b | 3, 2 => b * c - a | 3, 3 => c ^ 2 - 2
  have hXY : ((t.X : Matrix (Fin 2) (Fin 2) R) * t.Y).trace = c := by
    rw [← coe_mul]; exact t.trace_coe_mul_xy
  have hYX : ((t.Y : Matrix (Fin 2) (Fin 2) R) * t.X).trace = c := by
    rw [Matrix.trace_mul_comm]; exact hXY
  have h13 : ((t.X : Matrix (Fin 2) (Fin 2) R) * ((t.X : Matrix (Fin 2) (Fin 2) R) * t.Y)).trace =
      a * c - b := by rw [← Matrix.mul_assoc, trace_mul_sq_left, hXY]
  have h23 : ((t.Y : Matrix (Fin 2) (Fin 2) R) * ((t.X : Matrix (Fin 2) (Fin 2) R) * t.Y)).trace =
      b * c - a := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc, trace_mul_sq_right, hXY]
  have h31 : (((t.X : Matrix (Fin 2) (Fin 2) R) * t.Y) * t.X).trace = a * c - b := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, trace_mul_sq_left, hXY]
  have h32 : (((t.X : Matrix (Fin 2) (Fin 2) R) * t.Y) * t.Y).trace = b * c - a := by
    rw [Matrix.mul_assoc, trace_mul_sq_right, hXY]
  have h33 : (((t.X : Matrix (Fin 2) (Fin 2) R) * t.Y) *
      ((t.X : Matrix (Fin 2) (Fin 2) R) * t.Y)).trace = c ^ 2 - 2 := by
    rw [← coe_mul]; have h := trace_sq_coe (t.X * t.Y); rwa [t.trace_coe_mul_xy] at h
  have hG : t.traceGramMatrix = G₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G₀, a, b, c, hXY, hYX, h13, h23, h31, h32, h33, trace_sq_coe]
  rw [hG, frickeDisc_def, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue, G₀, Matrix.of_apply, Fin.succAbove]
  norm_num; ring

/-- Determinant of the `4 × 4` trace Gram matrix for `t ∈ traceTripleSet R a b c`. -/
theorem det_traceGramMatrix_of_mem_traceTripleSet {R : Type*} [CommRing R]
    {a b c : R} {t : SL2Triple R} (ht : t ∈ traceTripleSet R a b c) :
    t.traceGramMatrix.det = -(frickeDisc a b c) ^ 2 := by
  rw [mem_traceTripleSet_iff] at ht; rw [det_traceGramMatrix, ht.1, ht.2.1, ht.2.2]

/-- For a nonsingular triple `t : SL2Triple F` over a field `F`, the quadruple
`![1, t.X, t.Y, t.X * t.Y]` is linearly independent over `F`. -/
theorem SL2Triple.linearIndependent_basisFamily {F : Type*} [Field F] {t : SL2Triple F}
    (ht : ¬ t.IsSingular) : LinearIndependent F t.basisFamily := by
  rw [Fintype.linearIndependent_iff]; intro f hf
  have hmulVec : t.traceGramMatrix *ᵥ f = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, SL2Triple.traceGramMatrix_apply, Pi.zero_apply]
    calc ∑ j : Fin 4, (t.basisFamily i * t.basisFamily j).trace * f j
        = ∑ j : Fin 4, (f j • (t.basisFamily i * t.basisFamily j)).trace :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.trace_smul, smul_eq_mul, mul_comm]
      _ = (t.basisFamily i * ∑ j : Fin 4, f j • t.basisFamily j).trace := by
          rw [← Matrix.trace_sum, Matrix.mul_sum]; simp_rw [Matrix.mul_smul]
      _ = 0 := by rw [hf, Matrix.mul_zero, Matrix.trace_zero]
  have hdet : t.traceGramMatrix.det ≠ 0 := by
    rw [det_traceGramMatrix, neg_ne_zero]
    exact pow_ne_zero 2 (by simpa [SL2Triple.isSingular_iff] using ht)
  have hinv := Matrix.nonsing_inv_mul t.traceGramMatrix (isUnit_iff_ne_zero.mpr hdet)
  have hf0 : f = 0 := by
    rw [← Matrix.one_mulVec f, ← hinv, ← Matrix.mulVec_mulVec, hmulVec, Matrix.mulVec_zero]
  simp [hf0]

/-- For a nonsingular triple `t : SL2Triple F` over a field `F`, the quadruple
`![1, t.X, t.Y, t.X * t.Y]` forms an `F`-basis of `Matrix (Fin 2) (Fin 2) F`. -/
noncomputable def SL2Triple.basis {F : Type*} [Field F] {t : SL2Triple F} (ht : ¬ t.IsSingular) :
    Module.Basis (Fin 4) F (Matrix (Fin 2) (Fin 2) F) :=
  basisOfLinearIndependentOfCardEqFinrank (t.linearIndependent_basisFamily ht) (by
    rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, Fintype.card_fin, mul_one])

@[simp] theorem SL2Triple.basis_apply {F : Type*} [Field F] {t : SL2Triple F} (ht : ¬ t.IsSingular)
    (i : Fin 4) : t.basis ht i = t.basisFamily i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank
    (t.linearIndependent_basisFamily ht) _) i

private def tripleProdExpr {R : Type*} [CommRing R] (a b c : R)
    (E : Fin 4 → Matrix (Fin 2) (Fin 2) R) (i j : Fin 4) : Matrix (Fin 2) (Fin 2) R :=
  match i.1, j.1 with
  | 0, _ => E j | _, 0 => E i | 1, 1 => a • E 1 - E 0 | 1, 2 => E 3 | 1, 3 => a • E 3 - E 2
  | 2, 1 => (c - a * b) • E 0 + b • E 1 + a • E 2 - E 3 | 2, 2 => b • E 2 - E 0
  | 2, 3 => (-a) • E 0 + E 1 + c • E 2 | 3, 1 => (-b) • E 0 + c • E 1 + E 2
  | 3, 2 => b • E 3 - E 1 | 3, 3 => c • E 3 - E 0 | _, _ => 0

private theorem basisFamily_mul_eq_tripleProdExpr {R : Type*} [CommRing R] {a b c : R}
    {t : SL2Triple R} (ht : t ∈ traceTripleSet R a b c) (i j : Fin 4) :
    t.basisFamily i * t.basisFamily j = tripleProdExpr a b c t.basisFamily i j := by
  rw [mem_traceTripleSet_iff] at ht; obtain ⟨ha, hb, hc⟩ := ht
  set X : Matrix (Fin 2) (Fin 2) R := (t.X : Matrix (Fin 2) (Fin 2) R)
  set Y : Matrix (Fin 2) (Fin 2) R := (t.Y : Matrix (Fin 2) (Fin 2) R)
  set XY : Matrix (Fin 2) (Fin 2) R := ((t.X * t.Y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)
  have hXY : X * Y = XY := (coe_mul t.X t.Y).symm
  have hX2 : X * X = a • X - 1 := by have h := coe_sq_eq_trace_smul_sub_one t.X; rwa [ha] at h
  have hY2 : Y * Y = b • Y - 1 := by have h := coe_sq_eq_trace_smul_sub_one t.Y; rwa [hb] at h
  have hXY2 : XY * XY = c • XY - 1 := by
    have h := coe_sq_eq_trace_smul_sub_one (t.X * t.Y); rwa [t.trace_coe_mul_xy, hc] at h
  have hYX : Y * X = (c - a * b) • 1 + b • X + a • Y - XY := by
    have h := coe_yx_eq t; rwa [ha, hb, hc] at h
  fin_cases i <;> fin_cases j <;> dsimp [tripleProdExpr, SL2Triple.basisFamily] <;>
    try first | exact Matrix.one_mul _ | exact Matrix.mul_one _ | exact hX2 | exact hXY |
      exact hYX | exact hY2 | exact hXY2
  · calc X * XY = (X * X) * Y := by rw [← hXY, Matrix.mul_assoc]
      _ = (a • X - 1) * Y := by rw [hX2]
      _ = a • XY - Y := by rw [Matrix.sub_mul, Matrix.smul_mul, hXY, Matrix.one_mul]
  · calc Y * XY = (Y * X) * Y := by rw [← hXY, Matrix.mul_assoc]
      _ = (c - a * b) • Y + b • XY + a • (Y * Y) - X * (Y * Y) := by
          rw [hYX]; simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hXY]
          rw [← hXY, Matrix.mul_assoc]
      _ = (-a) • 1 + X + c • Y := by
          rw [hY2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hXY]
          simp only [smul_sub, smul_smul, sub_smul, neg_smul]; abel
  · calc XY * X = X * (Y * X) := by rw [← hXY, Matrix.mul_assoc]
      _ = (c - a * b) • X + b • (X * X) + a • XY - (X * X) * Y := by
          rw [hYX]; simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hXY]
          rw [← hXY, Matrix.mul_assoc]
      _ = (-b) • 1 + c • X + Y := by
          rw [hX2, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hXY, sub_smul]
          simp only [smul_sub, smul_smul, neg_smul]; rw [mul_comm a b]; abel
  · calc XY * Y = X * (Y * Y) := by rw [← hXY, Matrix.mul_assoc]
      _ = X * (b • Y - 1) := by rw [hY2]
      _ = b • XY - X := by rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hXY]

private theorem map_tripleProdExpr {F : Type*} [Field F] (a b c : F)
    (L : Matrix (Fin 2) (Fin 2) F →ₗ[F] Matrix (Fin 2) (Fin 2) F)
    (E₁ E₂ : Fin 4 → Matrix (Fin 2) (Fin 2) F) (hE : ∀ k, L (E₁ k) = E₂ k) (i j : Fin 4) :
    L (tripleProdExpr a b c E₁ i j) = tripleProdExpr a b c E₂ i j := by
  fin_cases i <;> fin_cases j <;> simp [tripleProdExpr, hE]

private theorem basis_equiv_apply {F : Type*} [Field F] {t₁ t₂ : SL2Triple F}
    (hs₁ : ¬ t₁.IsSingular) (hs₂ : ¬ t₂.IsSingular) (i : Fin 4) :
    ((t₁.basis hs₁).equiv (t₂.basis hs₂) (Equiv.refl _)) (t₁.basisFamily i) = t₂.basisFamily i := by
  rw [← SL2Triple.basis_apply hs₁ i, Module.Basis.equiv_apply, Equiv.refl_apply,
    SL2Triple.basis_apply]

private noncomputable def algEquivOfMemTraceTripleSet {F : Type*} [Field F] {a b c : F}
    (hdisc : frickeDisc a b c ≠ 0) {t₁ t₂ : SL2Triple F}
    (ht₁ : t₁ ∈ traceTripleSet F a b c) (ht₂ : t₂ ∈ traceTripleSet F a b c) :
    Matrix (Fin 2) (Fin 2) F ≃ₐ[F] Matrix (Fin 2) (Fin 2) F :=
  let hs₁ : ¬ t₁.IsSingular := by
    rw [SL2Triple.isSingular_iff, ht₁.1, ht₁.2.1, ht₁.2.2]; exact hdisc
  let hs₂ : ¬ t₂.IsSingular := by
    rw [SL2Triple.isSingular_iff, ht₂.1, ht₂.2.1, ht₂.2.2]; exact hdisc
  let L := (t₁.basis hs₁).equiv (t₂.basis hs₂) (Equiv.refl _)
  have hL : ∀ i : Fin 4, L (t₁.basisFamily i) = t₂.basisFamily i := basis_equiv_apply hs₁ hs₂
  have hL_mul (A B : Matrix (Fin 2) (Fin 2) F) : L (A * B) = L A * L B := by
    have hleft : ∀ i : Fin 4, ∀ Y : Matrix (Fin 2) (Fin 2) F,
        L (t₁.basisFamily i * Y) = t₂.basisFamily i * L Y := fun i Y ↦ by
      have hcomp : L.toLinearMap.comp (LinearMap.mulLeft F (t₁.basisFamily i)) =
          (LinearMap.mulLeft F (t₂.basisFamily i)).comp L.toLinearMap := by
        apply (t₁.basis hs₁).ext; intro j
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply,
          SL2Triple.basis_apply]
        rw [basisFamily_mul_eq_tripleProdExpr ht₁, hL j, basisFamily_mul_eq_tripleProdExpr ht₂]
        exact map_tripleProdExpr a b c L.toLinearMap t₁.basisFamily t₂.basisFamily hL i j
      exact DFunLike.congr_fun hcomp Y
    have hcomp : L.toLinearMap.comp (LinearMap.mulRight F B) =
        (LinearMap.mulRight F (L B)).comp L.toLinearMap := by
      apply (t₁.basis hs₁).ext; intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulRight_apply,
        SL2Triple.basis_apply, hL]
      exact hleft i B
    exact DFunLike.congr_fun hcomp A
  AlgEquiv.ofLinearEquiv L (by simpa using hL 0) hL_mul

/-- **Skolem–Noether transitivity on nonsingular trace triples**: over any field `F`, if
`frickeDisc a b c ≠ 0`, then `GL(2, F)` acts transitively on `traceTripleSet F a b c`. -/
theorem exists_gl2_conj_of_mem_traceTripleSet {F : Type*} [Field F] {a b c : F}
    (hdisc : frickeDisc a b c ≠ 0) {t₁ t₂ : SL2Triple F}
    (ht₁ : t₁ ∈ traceTripleSet F a b c) (ht₂ : t₂ ∈ traceTripleSet F a b c) :
    ∃ P : GL (Fin 2) F, P • t₁ = t₂ := by
  have hs₁ : ¬ t₁.IsSingular := by
    rw [SL2Triple.isSingular_iff, ht₁.1, ht₁.2.1, ht₁.2.2]; exact hdisc
  have hs₂ : ¬ t₂.IsSingular := by
    rw [SL2Triple.isSingular_iff, ht₂.1, ht₂.2.1, ht₂.2.2]; exact hdisc
  let e := algEquivOfMemTraceTripleSet hdisc ht₁ ht₂
  have he (i : Fin 4) : e (t₁.basisFamily i) = t₂.basisFamily i := basis_equiv_apply hs₁ hs₂ i
  obtain ⟨u, hu⟩ := TauCeti.exists_unit_conj_of_algEquiv F e
  have hX : conjGL u t₁.X = t₂.X := Subtype.ext <| by rw [coe_conjGL, ← hu t₁.X]; simpa using he 1
  have hY : conjGL u t₁.Y = t₂.Y := Subtype.ext <| by rw [coe_conjGL, ← hu t₁.Y]; simpa using he 2
  refine ⟨u, ?_⟩
  ext1 <;> [exact hX; exact hY;
    rw [SL2Triple.smul_Z, t₂.z_eq_inv_mul, t₁.z_eq_inv_mul, map_inv, map_mul, hX, hY]]

private theorem mul_eq_mul_of_conjGL_eq {F : Type*} [Field F] {P : GL (Fin 2) F} {M : SL(2, F)}
    (h : conjGL P M = M) : (P : Matrix (Fin 2) (Fin 2) F) * M = M * P := by
  have hm := congrArg (fun u : SL(2, F) ↦ (u : Matrix (Fin 2) (Fin 2) F)) h
  rw [coe_conjGL] at hm
  calc (P : Matrix (Fin 2) (Fin 2) F) * M
      = ((P : Matrix (Fin 2) (Fin 2) F) * M *
          ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) * P := by
        rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    _ = (M : Matrix (Fin 2) (Fin 2) F) * P := by rw [hm]

/-- The `GL(2, F)`-stabilizer of any nonsingular triple `t : SL2Triple F` equals
`Subgroup.center (GL (Fin 2) F)`. -/
theorem stabilizer_gl2_sl2Triple {F : Type*} [Field F] {t : SL2Triple F} (ht : ¬ t.IsSingular) :
    MulAction.stabilizer (GL (Fin 2) F) t = Subgroup.center (GL (Fin 2) F) := by
  ext P; rw [MulAction.mem_stabilizer_iff]; constructor
  · intro hPt
    have hX := mul_eq_mul_of_conjGL_eq (congrArg SL2Triple.X hPt)
    have hY := mul_eq_mul_of_conjGL_eq (congrArg SL2Triple.Y hPt)
    have hbasis : ∀ i : Fin 4, (P : Matrix (Fin 2) (Fin 2) F) * t.basisFamily i =
        t.basisFamily i * P := fun i ↦ by
      fin_cases i
      · simp
      · exact hX
      · exact hY
      · change (P : Matrix (Fin 2) (Fin 2) F) *
            ((t.X * t.Y : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
          ((t.X * t.Y : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) * P
        rw [coe_mul, ← Matrix.mul_assoc, hX, Matrix.mul_assoc, hY, Matrix.mul_assoc]
    have hf : LinearMap.mulLeft F (P : Matrix (Fin 2) (Fin 2) F) =
        LinearMap.mulRight F (P : Matrix (Fin 2) (Fin 2) F) :=
      (t.basis ht).ext fun i ↦ by simpa using hbasis i
    exact Subgroup.mem_center_iff.mpr fun Q ↦
      Units.ext (DFunLike.congr_fun hf (Q : Matrix _ _ F)).symm
  · intro hP
    have hconj : ∀ M : SL(2, F), conjGL P M = M := fun M ↦ Subtype.ext <| by
      have hcomm : (P : Matrix (Fin 2) (Fin 2) F) * (M : Matrix (Fin 2) (Fin 2) F) =
          (M : Matrix (Fin 2) (Fin 2) F) * P := by
        simpa [Units.ext_iff] using (Subgroup.mem_center_iff.mp hP (toGL M)).symm
      rw [coe_conjGL, hcomm, Matrix.mul_assoc, Units.mul_inv P, Matrix.mul_one]
    ext1 <;> simp [hconj]

private def slOfGLDetOne {F : Type*} [Field F] (Q : GL (Fin 2) F)
    (hdet : GeneralLinearGroup.det Q = 1) : SL(2, F) :=
  ⟨(Q : Matrix (Fin 2) (Fin 2) F), congrArg Units.val hdet⟩

private theorem toGL_slOfGLDetOne {F : Type*} [Field F] (Q : GL (Fin 2) F)
    (hdet : GeneralLinearGroup.det Q = 1) : toGL (slOfGLDetOne Q hdet) = Q := Units.ext rfl

private theorem scalar_smul_eq_self {F : Type*} [Field F] {t : SL2Triple F} (ht : ¬ t.IsSingular)
    (u : Fˣ) : GeneralLinearGroup.scalar (Fin 2) u • t = t := by
  rw [← MulAction.mem_stabilizer_iff, stabilizer_gl2_sl2Triple ht,
    GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨u, rfl⟩

/-- **Macbeath's algebraic-closure conjugacy theorem**: over any field `F`, any two triples in a
nonsingular trace fiber `traceTripleSet F a b c` (`frickeDisc a b c ≠ 0`) become conjugate in
`SL(2, AlgebraicClosure F)`. -/
theorem exists_sl2_algClosure_conj_of_mem_traceTripleSet {F : Type*} [Field F] {a b c : F}
    (hdisc : frickeDisc a b c ≠ 0) {t₁ t₂ : SL2Triple F}
    (ht₁ : t₁ ∈ traceTripleSet F a b c) (ht₂ : t₂ ∈ traceTripleSet F a b c) :
    ∃ g : SL(2, AlgebraicClosure F),
      g • t₁.map (algebraMap F (AlgebraicClosure F)) =
        t₂.map (algebraMap F (AlgebraicClosure F)) := by
  let K := AlgebraicClosure F; let ι : F →+* K := algebraMap F K
  have hdiscK : frickeDisc (ι a) (ι b) (ι c) ≠ 0 := by
    rw [map_frickeDisc]; exact (map_ne_zero ι).mpr hdisc
  obtain ⟨P, hP⟩ := exists_gl2_conj_of_mem_traceTripleSet hdiscK
    (map_mem_traceTripleSet ι ht₁) (map_mem_traceTripleSet ι ht₂)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (GeneralLinearGroup.det P : K) two_pos
  have hr0 : r ≠ 0 := fun h0 ↦ (GeneralLinearGroup.det P).ne_zero (by rw [← hr, h0]; norm_num)
  let u : Kˣ := Units.mk0 r⁻¹ (inv_ne_zero hr0)
  let Q : GL (Fin 2) K := GeneralLinearGroup.scalar (Fin 2) u * P
  have hdetQ : GeneralLinearGroup.det Q = 1 := by
    simp only [Q, map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin]
    apply Units.ext; change (r⁻¹) ^ 2 * ((GeneralLinearGroup.det P : Kˣ) : K) = 1
    rw [← hr]; field_simp [hr0]
  have ht₂_ns : ¬ (t₂.map ι).IsSingular := by
    rw [SL2Triple.isSingular_iff, (map_mem_traceTripleSet ι ht₂).1,
      (map_mem_traceTripleSet ι ht₂).2.1, (map_mem_traceTripleSet ι ht₂).2.2]
    exact hdiscK
  exact ⟨slOfGLDetOne Q hdetQ, by
    rw [← SL2Triple.toGL_smul, toGL_slOfGLDetOne,
      show Q = GeneralLinearGroup.scalar (Fin 2) u * P from rfl, mul_smul, hP,
      scalar_smul_eq_self ht₂_ns u]⟩

private def sqUnitsHom (F : Type*) [Field F] : Fˣ →* Fˣ where
  toFun u := u ^ 2; map_one' := one_pow 2; map_mul' u v := mul_pow u v 2

private def diagDetGL {F : Type*} [Field F] (u : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (u : F) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1)
    (by rw [Matrix.det_fin_two]; simp [u.ne_zero])

private theorem det_diagDetGL {F : Type*} [Field F] (u : Fˣ) :
    GeneralLinearGroup.det (diagDetGL u) = u := by
  apply Units.ext; simp [diagDetGL, Matrix.det_fin_two]

private theorem exists_sl2_conj_of_det_div_sq {F : Type*} [Field F] {a b c : F}
    {t₀ : traceTripleSet F a b c} (ht₀ : ¬ t₀.1.IsSingular) {P₁ P₂ : GL (Fin 2) F} {u : Fˣ}
    (hdet : GeneralLinearGroup.det P₁ * (GeneralLinearGroup.det P₂)⁻¹ = u ^ 2) :
    ∃ g : SL(2, F), g • (P₁ • t₀) = P₂ • t₀ := by
  let Q : GL (Fin 2) F := P₂ * GeneralLinearGroup.scalar (Fin 2) u * P₁⁻¹
  have hdetQ : GeneralLinearGroup.det Q = 1 := by
    simp only [Q, map_mul, map_inv, GeneralLinearGroup.det_scalar, Fintype.card_fin, ← hdet]
    simp [mul_left_comm]
  have hsc : GeneralLinearGroup.scalar (Fin 2) u • t₀ = t₀ :=
    Subtype.ext (scalar_smul_eq_self ht₀ u)
  exact ⟨slOfGLDetOne Q hdetQ, by
    rw [← toGL_smul_traceTripleSet, toGL_slOfGLDetOne,
      show Q = P₂ * GeneralLinearGroup.scalar (Fin 2) u * P₁⁻¹ from rfl, mul_smul, mul_smul,
      inv_smul_smul, hsc]⟩

private noncomputable def orbitQuotientEquiv {F : Type*} [Field F] {a b c : F}
    (hdisc : frickeDisc a b c ≠ 0) (t₀ : traceTripleSet F a b c) :
    MulAction.orbitRel.Quotient SL(2, F) (traceTripleSet F a b c) ≃ Fˣ ⧸ (sqUnitsHom F).range :=
  let ht₀ : ¬ t₀.1.IsSingular := by
    rw [SL2Triple.isSingular_iff, t₀.2.1, t₀.2.2.1, t₀.2.2.2]; exact hdisc
  let chooseGL (t : traceTripleSet F a b c) : GL (Fin 2) F :=
    (exists_gl2_conj_of_mem_traceTripleSet hdisc t₀.2 t.2).choose
  have hchooseGL (t : traceTripleSet F a b c) : chooseGL t • t₀ = t :=
    Subtype.ext (exists_gl2_conj_of_mem_traceTripleSet hdisc t₀.2 t.2).choose_spec
  have hdet_eq (P₁ P₂ : GL (Fin 2) F) (h : P₁ • t₀ = P₂ • t₀) :
      (QuotientGroup.mk (GeneralLinearGroup.det P₁) : Fˣ ⧸ (sqUnitsHom F).range) =
        QuotientGroup.mk (GeneralLinearGroup.det P₂) := by
    have hstab : P₂⁻¹ * P₁ ∈ MulAction.stabilizer (GL (Fin 2) F) t₀.1 := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← coe_gl_smul_traceTripleSet, h,
        ← coe_gl_smul_traceTripleSet, inv_smul_smul]
    rw [stabilizer_gl2_sl2Triple ht₀, GeneralLinearGroup.center_eq_range_scalar] at hstab
    obtain ⟨u, hu⟩ := hstab
    have hdetu := congrArg GeneralLinearGroup.det hu
    simp only [map_mul, map_inv, GeneralLinearGroup.det_scalar, Fintype.card_fin] at hdetu
    symm; rw [QuotientGroup.eq]; exact ⟨u, hdetu⟩
  { toFun := fun q ↦ q.liftOn' (fun t ↦ QuotientGroup.mk (GeneralLinearGroup.det (chooseGL t)))
      fun t₁ t₂ hrel ↦ by
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel; obtain ⟨g, hgt⟩ := hrel
        have hq := hdet_eq (toGL g * chooseGL t₂) (chooseGL t₁) (by
          rw [mul_smul, hchooseGL t₂, hchooseGL t₁, toGL_smul_traceTripleSet, hgt])
        have hdetg : GeneralLinearGroup.det (toGL g) = 1 :=
          Units.ext (show (toGL g : Matrix (Fin 2) (Fin 2) F).det = 1 from g.det_coe)
        simpa [map_mul, hdetg, one_mul] using hq.symm
    invFun := fun q ↦ q.liftOn' (fun u ↦ Quotient.mk'' (diagDetGL u • t₀)) fun u₁ u₂ hrel ↦ by
      rw [QuotientGroup.leftRel_apply] at hrel; obtain ⟨v, hv⟩ := hrel
      obtain ⟨g, hg⟩ := exists_sl2_conj_of_det_div_sq ht₀ (P₁ := diagDetGL u₂)
        (P₂ := diagDetGL u₁) (u := v) (by
          rw [det_diagDetGL, det_diagDetGL, mul_comm]; exact hv.symm)
      exact Quotient.sound' ⟨g, hg⟩
    left_inv := fun q ↦ q.inductionOn' fun t ↦ by
      obtain ⟨g, hg⟩ := exists_sl2_conj_of_det_div_sq ht₀ (P₁ := chooseGL t)
        (P₂ := diagDetGL (GeneralLinearGroup.det (chooseGL t))) (u := 1) (by
          rw [det_diagDetGL, mul_inv_cancel, one_pow])
      rw [hchooseGL t] at hg; exact Quotient.sound' ⟨g, hg⟩
    right_inv := fun q ↦ q.inductionOn' fun u ↦ by
      change QuotientGroup.mk (GeneralLinearGroup.det (chooseGL (diagDetGL u • t₀))) =
        QuotientGroup.mk u
      rw [hdet_eq (chooseGL (diagDetGL u • t₀)) (diagDetGL u) (hchooseGL (diagDetGL u • t₀)),
        det_diagDetGL] }

private theorem natCard_units_quot_sq_eq_ker {F : Type*} [Field F] [Finite F] :
    Nat.card (Fˣ ⧸ (sqUnitsHom F).range) = Nat.card (sqUnitsHom F).ker := by
  have hlagRange := Subgroup.card_mul_index (sqUnitsHom F).range
  rw [Subgroup.index_eq_card] at hlagRange
  have hlagKer := Subgroup.card_mul_index (sqUnitsHom F).ker
  have hfirst : Nat.card (Fˣ ⧸ (sqUnitsHom F).ker) = Nat.card (sqUnitsHom F).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (sqUnitsHom F)).toEquiv
  rw [Subgroup.index_eq_card, hfirst] at hlagKer
  exact Nat.mul_left_cancel Nat.card_pos (hlagRange.trans (hlagKer.symm.trans (mul_comm _ _)))

private theorem ker_sqUnitsHom_eq {F : Type*} [Field F] :
    ((sqUnitsHom F).ker : Set Fˣ) = {1, -1} := by
  ext u
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, sqUnitsHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [Units.ext_iff, Units.ext_iff, Units.ext_iff]; simpa [sq] using sq_eq_one_iff (a := (u : F))

/-- **Macbeath's orbit theorem (odd characteristic)**: over a finite field `F` with `(2 : F) ≠ 0`,
any nonsingular trace fiber `traceTripleSet F a b c` (`frickeDisc a b c ≠ 0`) splits into
exactly `2` orbits under `SL(2, F)`. -/
theorem natCard_orbit_traceTripleSet_of_two_ne_zero {F : Type*} [Field F] [Finite F]
    [NeZero (2 : F)] {a b c : F} (hdisc : frickeDisc a b c ≠ 0) :
    Nat.card (MulAction.orbitRel.Quotient SL(2, F) (traceTripleSet F a b c)) = 2 := by
  obtain ⟨t₀, ht₀⟩ := nonempty_traceTripleSet F a b c
  rw [Nat.card_congr (orbitQuotientEquiv hdisc ⟨t₀, ht₀⟩), natCard_units_quot_sq_eq_ker]
  have hne : (1 : Fˣ) ≠ -1 := fun h ↦
    NeZero.ne (2 : F) (by linear_combination (by simpa using congrArg Units.val h : (1 : F) = -1))
  change Nat.card ((sqUnitsHom F).ker : Set Fˣ) = 2
  rw [Nat.card_coe_set_eq, ker_sqUnitsHom_eq, Set.ncard_pair hne]

/-- **Macbeath's orbit theorem (characteristic `2`)**: over a finite field `F` of characteristic
`2`, `SL(2, F)` acts transitively on every nonsingular trace fiber `traceTripleSet F a b c`
(`frickeDisc a b c ≠ 0`), i.e., there is exactly `1` orbit. -/
theorem natCard_orbit_traceTripleSet_of_char_two {F : Type*} [Field F] [Finite F] [CharP F 2]
    {a b c : F} (hdisc : frickeDisc a b c ≠ 0) :
    Nat.card (MulAction.orbitRel.Quotient SL(2, F) (traceTripleSet F a b c)) = 1 := by
  obtain ⟨t₀, ht₀⟩ := nonempty_traceTripleSet F a b c
  rw [Nat.card_congr (orbitQuotientEquiv hdisc ⟨t₀, ht₀⟩), natCard_units_quot_sq_eq_ker]
  have heq : (1 : Fˣ) = -1 := Units.ext <| by
    have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
    change (1 : F) = -1; linear_combination h2
  change Nat.card ((sqUnitsHom F).ker : Set Fˣ) = 1
  rw [Nat.card_coe_set_eq, ker_sqUnitsHom_eq, ← heq, Set.pair_eq_singleton, Set.ncard_singleton]

end ConjugacyAndOrbits

/-! ### 5. Concrete witnesses over `ZMod 3`, `ZMod 2`, and singular `(2, 2, 2)` -/

section ConcreteWitnesses

/-- Explicit nonsingular triple in `traceTripleSet (ZMod 3) 1 1 1`. -/
def witnessZMod3 : SL2Triple (ZMod 3) where
  X := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 0, by rw [Matrix.det_fin_two]; decide⟩
  Y := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 2 | 1, 1 => 2, by rw [Matrix.det_fin_two]; decide⟩
  Z := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 1, by rw [Matrix.det_fin_two]; decide⟩
  mul_eq_one := by
    apply Subtype.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide

/-- `witnessZMod3` lies in `traceTripleSet (ZMod 3) 1 1 1`. -/
theorem witnessZMod3_mem : witnessZMod3 ∈ traceTripleSet (ZMod 3) 1 1 1 := by
  rw [mem_traceTripleSet_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [witnessZMod3, Matrix.trace_fin_two, Matrix.of_apply] <;> decide

/-- `witnessZMod3` is nonsingular. -/
theorem not_isSingular_witnessZMod3 : ¬ witnessZMod3.IsSingular := by
  rw [SL2Triple.isSingular_iff, witnessZMod3_mem.1, witnessZMod3_mem.2.1, witnessZMod3_mem.2.2,
    frickeDisc_def]
  decide

/-- Over `ZMod 3`, the nonsingular trace fiber `(1, 1, 1)` decomposes into `2` orbits under
`SL(2, ZMod 3)`. -/
theorem natCard_orbit_traceTripleSet_zmod3 :
    Nat.card (MulAction.orbitRel.Quotient SL(2, ZMod 3) (traceTripleSet (ZMod 3) 1 1 1)) = 2 := by
  have : NeZero (2 : ZMod 3) := ⟨by decide⟩
  exact natCard_orbit_traceTripleSet_of_two_ne_zero (F := ZMod 3) (a := 1) (b := 1) (c := 1)
    (by rw [frickeDisc_def]; decide)

/-- Second explicit witness in `traceTripleSet (ZMod 3) 1 1 1` lying in the other
`SL(2, ZMod 3)`-orbit from `witnessZMod3`. -/
def witnessZMod3Alt : SL2Triple (ZMod 3) :=
  GeneralLinearGroup.mkOfDetNeZero (Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 : Fin 2 → Fin 2 → ZMod 3))
    (by rw [Matrix.det_fin_two]; decide) • witnessZMod3

/-- `witnessZMod3Alt` lies in `traceTripleSet (ZMod 3) 1 1 1`. -/
theorem witnessZMod3Alt_mem : witnessZMod3Alt ∈ traceTripleSet (ZMod 3) 1 1 1 := by
  rw [witnessZMod3Alt, smul_mem_traceTripleSet_iff]; exact witnessZMod3_mem

/-- `witnessZMod3` and `witnessZMod3Alt` lie in distinct `SL(2, ZMod 3)`-orbits. -/
theorem not_sl2_orbit_witnessZMod3_witnessZMod3Alt :
    ¬ ∃ g : SL(2, ZMod 3), g • witnessZMod3 = witnessZMod3Alt := by
  rintro ⟨g, hg⟩
  let P : GL (Fin 2) (ZMod 3) := GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of (fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 : Fin 2 → Fin 2 → ZMod 3))
    (by rw [Matrix.det_fin_two]; decide)
  have hstab : P⁻¹ * toGL g ∈ MulAction.stabilizer (GL (Fin 2) (ZMod 3)) witnessZMod3 := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, SL2Triple.toGL_smul, hg, witnessZMod3Alt]
    change P⁻¹ • (P • witnessZMod3) = witnessZMod3; rw [inv_smul_smul]
  rw [stabilizer_gl2_sl2Triple not_isSingular_witnessZMod3,
    GeneralLinearGroup.center_eq_range_scalar] at hstab
  obtain ⟨u, hu⟩ := hstab
  have hdet := congrArg (fun Q : GL (Fin 2) (ZMod 3) ↦
    ((GeneralLinearGroup.det Q : (ZMod 3)ˣ) : ZMod 3)) hu
  simp only [map_mul, map_inv, GeneralLinearGroup.det_scalar, Fintype.card_fin,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at hdet
  have hdetP : ((GeneralLinearGroup.det P : (ZMod 3)ˣ) : ZMod 3) = 2 := by
    simp [P, Matrix.det_fin_two]
  have hdetg : ((GeneralLinearGroup.det (toGL g) : (ZMod 3)ˣ) : ZMod 3) = 1 := g.det_coe
  have h2inv : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  rw [hdetP, hdetg, mul_one, h2inv] at hdet
  exact (by decide : ∀ x : ZMod 3, x ^ 2 ≠ 2) u hdet

/-- Explicit nonsingular triple in `traceTripleSet (ZMod 2) 0 0 1`. -/
def witnessZMod2 : SL2Triple (ZMod 2) where
  X := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0, by rw [Matrix.det_fin_two]; decide⟩
  Y := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1, by rw [Matrix.det_fin_two]; decide⟩
  Z := ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0, by rw [Matrix.det_fin_two]; decide⟩
  mul_eq_one := by
    apply Subtype.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide

/-- `witnessZMod2` lies in `traceTripleSet (ZMod 2) 0 0 1`. -/
theorem witnessZMod2_mem : witnessZMod2 ∈ traceTripleSet (ZMod 2) 0 0 1 := by
  rw [mem_traceTripleSet_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [witnessZMod2, Matrix.trace_fin_two, Matrix.of_apply] <;> decide

/-- `witnessZMod2` is nonsingular. -/
theorem not_isSingular_witnessZMod2 : ¬ witnessZMod2.IsSingular := by
  rw [SL2Triple.isSingular_iff, witnessZMod2_mem.1, witnessZMod2_mem.2.1, witnessZMod2_mem.2.2,
    frickeDisc_def]
  decide

/-- Over `ZMod 2`, the nonsingular trace fiber `(0, 0, 1)` forms a single `SL(2, ZMod 2)`-orbit. -/
theorem natCard_orbit_traceTripleSet_zmod2 :
    Nat.card (MulAction.orbitRel.Quotient SL(2, ZMod 2) (traceTripleSet (ZMod 2) 0 0 1)) = 1 :=
  natCard_orbit_traceTripleSet_of_char_two (F := ZMod 2) (a := 0) (b := 0) (c := 1)
    (by rw [frickeDisc_def]; decide)

/-- The identity singular witness `(1, 1, 1)` in `traceTripleSet R 2 2 2`. -/
def singularWitness (R : Type*) [CommRing R] : SL2Triple R where
  X := 1; Y := 1; Z := 1; mul_eq_one := by simp

/-- `singularWitness R` lies in `traceTripleSet R 2 2 2`. -/
theorem singularWitness_mem (R : Type*) [CommRing R] :
    singularWitness R ∈ traceTripleSet R 2 2 2 := by
  rw [mem_traceTripleSet_iff]; simp [singularWitness]

/-- `singularWitness R` is singular. -/
theorem isSingular_singularWitness (R : Type*) [CommRing R] : (singularWitness R).IsSingular := by
  rw [SL2Triple.isSingular_iff, (singularWitness_mem R).1, (singularWitness_mem R).2.1,
    (singularWitness_mem R).2.2, frickeDisc_def]
  ring

/-- A non-central singular triple `(1, u(1), u(-1))` in `traceTripleSet R 2 2 2`, showing that
nonsingularity is sharp for `GL(2, F)`-transitivity on `traceTripleSet F a b c`. -/
def singularWitnessAlt (R : Type*) [CommRing R] : SL2Triple R where
  X := 1; Y := transvection (zero_ne_one' (Fin 2)) 1; Z := transvection (zero_ne_one' (Fin 2)) (-1)
  mul_eq_one := by rw [one_mul, ← transvection_add, add_neg_cancel, transvection_coeff_zero]

/-- `singularWitnessAlt R` lies in `traceTripleSet R 2 2 2`. -/
theorem singularWitnessAlt_mem (R : Type*) [CommRing R] :
    singularWitnessAlt R ∈ traceTripleSet R 2 2 2 := by
  rw [mem_traceTripleSet_iff]
  refine ⟨by simp [singularWitnessAlt], ?_, ?_⟩ <;> simp [singularWitnessAlt, transvection_coe]

/-- `singularWitnessAlt R` is singular. -/
theorem isSingular_singularWitnessAlt (R : Type*) [CommRing R] :
    (singularWitnessAlt R).IsSingular := by
  rw [SL2Triple.isSingular_iff, (singularWitnessAlt_mem R).1, (singularWitnessAlt_mem R).2.1,
    (singularWitnessAlt_mem R).2.2, frickeDisc_def]
  ring

/-- `singularWitness R` and `singularWitnessAlt R` are not `GL(2, R)`-conjugate over any
nontrivial commutative ring `R`. -/
theorem not_gl2_conj_singularWitness_singularWitnessAlt {R : Type*} [CommRing R] [Nontrivial R]
    (P : GL (Fin 2) R) : P • singularWitness R ≠ singularWitnessAlt R := by
  intro h
  have hY := congrArg (fun t : SL2Triple R ↦ ((t.Y : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) 0 1) h
  simp only [SL2Triple.smul_Y, singularWitness, map_one, coe_one, Matrix.one_apply_ne
    (zero_ne_one' (Fin 2)), singularWitnessAlt, transvection_coe, Matrix.add_apply,
    Matrix.single_apply_same, zero_add] at hY
  exact zero_ne_one hY

end ConcreteWitnesses

end Matrix.SpecialLinearGroup
