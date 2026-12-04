/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.InformationTheory.Coding.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases

/-!
# Evaluation Codes and Forney Coset Codes

This module develops textbook algebraic coding-theory infrastructure for general evaluation codes
and Forney coset codes with canonical direct-sum message extraction and quotient equivalences,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Evaluation codes (`PaperLib.InformationTheory.Coding.evalCode`)**:
   the `R`-linear code `V.map (LinearMap.funLeft R R X) ≤ ι → R` obtained by evaluating a
   function submodule `V ≤ (Ω → R)` along an arbitrary coordinate family `X : ι → Ω`, together
   with monotonicity, lattice operations, rank–nullity dimension formulas over division rings, and
   compatibility with coordinatewise Schur multiplication (`Submodule` multiplication in `ι → R`).
2. **Forney coset codes (`PaperLib.InformationTheory.Coding.CosetCode`)**:
   internal direct-sum decompositions `C_amb = C_msg ⊕ C_mask` of linear codes (Forney 1988),
   unique message-plus-mask decomposition, canonical linear message-extraction projection
   `CosetCode.extract`, quotient isomorphism `(C_amb ⧸ C_mask) ≃ₗ[R] C_msg`, coset cardinality
   formulas, and a concrete existence theorem over `ZMod 5` showing that the Schur square
   `C_amb * C_amb` can strictly contain `C_amb`.

## Main definitions

* `PaperLib.InformationTheory.Coding.evalCode`: evaluation code of a function submodule along a
  coordinate family `X : ι → Ω`.
* `PaperLib.InformationTheory.Coding.CosetCode`: Forney coset code given by an internal direct sum
  `msgCode ⊔ maskCode = ambientCode` with `Disjoint msgCode maskCode`.
* `PaperLib.InformationTheory.Coding.CosetCode.extract`: canonical linear message-extraction
  projection `ambientCode →ₗ[R] msgCode` along `maskCode`.
* `PaperLib.InformationTheory.Coding.CosetCode.quotientEquiv`: canonical linear equivalence
  `(ambientCode ⧸ maskCode.comap ambientCode.subtype) ≃ₗ[R] msgCode`.

## Main results

* `PaperLib.InformationTheory.Coding.mem_evalCode`,
  `PaperLib.InformationTheory.Coding.evalCode_mono`,
  `PaperLib.InformationTheory.Coding.evalCode_bot`,
  `PaperLib.InformationTheory.Coding.evalCode_sup`,
  `PaperLib.InformationTheory.Coding.evalCode_span`,
  `PaperLib.InformationTheory.Coding.finrank_evalCode`,
  `PaperLib.InformationTheory.Coding.finrank_evalCode_eq_of_injective`,
  `PaperLib.InformationTheory.Coding.finrank_evalCode_eq_iff_injective`,
  `PaperLib.InformationTheory.Coding.evalCode_mul`,
  `PaperLib.InformationTheory.Coding.evalCode_pow`:
  membership, lattice, rank–nullity dimension, and Schur-product laws for evaluation codes.
* `PaperLib.InformationTheory.Coding.CosetCode.msgCode_le`,
  `PaperLib.InformationTheory.Coding.CosetCode.maskCode_le`,
  `PaperLib.InformationTheory.Coding.CosetCode.finrank_ambientCode`,
  `PaperLib.InformationTheory.Coding.CosetCode.existsUnique_decomp`,
  `PaperLib.InformationTheory.Coding.CosetCode.ker_extract`,
  `PaperLib.InformationTheory.Coding.CosetCode.extract_msgCode`,
  `PaperLib.InformationTheory.Coding.CosetCode.extract_maskCode`,
  `PaperLib.InformationTheory.Coding.CosetCode.extract_add_mask`,
  `PaperLib.InformationTheory.Coding.CosetCode.sub_extract_mem_maskCode`,
  `PaperLib.InformationTheory.Coding.CosetCode.quotientEquiv_apply_mk`,
  `PaperLib.InformationTheory.Coding.CosetCode.quotientEquiv_symm_apply`,
  `PaperLib.InformationTheory.Coding.CosetCode.card_quotient`:
  structural, extraction, quotient, and cardinality properties of Forney coset codes.
* `PaperLib.InformationTheory.Coding.exists_cosetCode_ambientCode_lt_mul_self`:
  existence of a finite-field coset code whose ambient Schur square strictly enlarges the ambient
  code.

## References

* G. D. Forney, *Coset codes. II. Binary lattices and related codes*, IEEE Transactions on
  Information Theory **34**(5) (1988), 1152–1187, `doi:10.1109/18.21246`.
* H. Randriambololona, *On products and powers of linear codes under componentwise multiplication*,
  Contemporary Mathematics **637** (2015), 3–78, `doi:10.1090/conm/637/12749`.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, 2003, `doi:10.1017/cbo9780511807077`, `ISBN 0-521-78280-5`.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, `ISBN 0-444-85193-3`.

## Tags

coding theory, evaluation code, coset code, Schur product, direct sum
-/

public section

namespace PaperLib.InformationTheory.Coding

section EvaluationCodes

/-- The **evaluation code** `evalCode R X V ≤ ι → R` obtained as the image of an `R`-submodule
`V ≤ (Ω → R)` under pointwise evaluation `f ↦ f ∘ X` along `X : ι → Ω`. -/
def evalCode (R : Type*) [Semiring R] {Ω ι : Type*}
    (X : ι → Ω) (V : Submodule R (Ω → R)) : TauCeti.LinearCode R ι :=
  V.map (LinearMap.funLeft R R X)

/-- Membership in `evalCode R X V` characterizes vectors of the form `f ∘ X` for `f ∈ V`. -/
theorem mem_evalCode {R Ω ι : Type*} [Semiring R]
    {X : ι → Ω} {V : Submodule R (Ω → R)} {x : ι → R} :
    x ∈ evalCode R X V ↔ ∃ f ∈ V, f ∘ X = x :=
  Submodule.mem_map

/-- Evaluation codes are monotone with respect to inclusion of function submodules. -/
@[gcongr]
theorem evalCode_mono {R Ω ι : Type*} [Semiring R] {X : ι → Ω}
    {U V : Submodule R (Ω → R)} (h : U ≤ V) :
    evalCode R X U ≤ evalCode R X V :=
  Submodule.map_mono h

/-- The evaluation code of the zero submodule is the zero code. -/
@[simp]
theorem evalCode_bot (R : Type*) [Semiring R] {Ω ι : Type*} (X : ι → Ω) :
    evalCode R X ⊥ = ⊥ :=
  Submodule.map_bot _

/-- Evaluation preserves joins of function submodules. -/
theorem evalCode_sup (R : Type*) [Semiring R] {Ω ι : Type*}
    (X : ι → Ω) (U V : Submodule R (Ω → R)) :
    evalCode R X (U ⊔ V) = evalCode R X U ⊔ evalCode R X V :=
  Submodule.map_sup U V _

/-- Evaluation of the submodule spanned by a set `S` equals the span of the evaluated images. -/
theorem evalCode_span (R : Type*) [Semiring R] {Ω ι : Type*}
    (X : ι → Ω) (S : Set (Ω → R)) :
    evalCode R X (Submodule.span R S) = Submodule.span R ((fun f ↦ f ∘ X) '' S) :=
  Submodule.map_span (LinearMap.funLeft R R X) S

/-- Rank–nullity identity for the evaluation code of a finite-dimensional function subspace `V`
over a division ring `F`. -/
theorem finrank_evalCode (F : Type*) [DivisionRing F] {Ω ι : Type*}
    (X : ι → Ω) (V : Submodule F (Ω → F)) [Module.Finite F V] :
    Module.finrank F (evalCode F X V) +
      Module.finrank F (LinearMap.ker ((LinearMap.funLeft F F X).domRestrict V)) =
      Module.finrank F V := by
  rw [evalCode, ← LinearMap.range_domRestrict]
  exact ((LinearMap.funLeft F F X).domRestrict V).finrank_range_add_finrank_ker

/-- When evaluation along `X` is injective on `V`, `evalCode F X V` has the same dimension as `V`.
-/
theorem finrank_evalCode_eq_of_injective {F Ω ι : Type*} [DivisionRing F]
    {X : ι → Ω} {V : Submodule F (Ω → F)}
    (hinj : Function.Injective ((LinearMap.funLeft F F X).domRestrict V)) :
    Module.finrank F (evalCode F X V) = Module.finrank F V := by
  rw [evalCode, ← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj hinj

/-- Evaluation along `X` is injective on a finite-dimensional subspace `V` if and only if
`evalCode F X V` has the same dimension as `V`. -/
theorem finrank_evalCode_eq_iff_injective {F Ω ι : Type*} [DivisionRing F]
    {X : ι → Ω} {V : Submodule F (Ω → F)} [Module.Finite F V] :
    Module.finrank F (evalCode F X V) = Module.finrank F V ↔
      Function.Injective ((LinearMap.funLeft F F X).domRestrict V) := by
  refine ⟨fun hdim ↦ ?_, finrank_evalCode_eq_of_injective⟩
  have hrn := finrank_evalCode F X V
  have hker0 : Module.finrank F (LinearMap.ker ((LinearMap.funLeft F F X).domRestrict V)) = 0 := by
    omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp hker0

private def evalAlgHom (R : Type*) [CommSemiring R] {Ω ι : Type*}
    (X : ι → Ω) : (Ω → R) →ₐ[R] (ι → R) :=
  AlgHom.pi fun i ↦ Pi.evalAlgHom R (fun _ ↦ R) (X i)

/-- The coordinatewise Schur product of two evaluation codes equals the evaluation code of the
product submodule `U * V` in `Ω → R`. -/
theorem evalCode_mul (R : Type*) [CommSemiring R] {Ω ι : Type*}
    (X : ι → Ω) (U V : Submodule R (Ω → R)) :
    evalCode R X U * evalCode R X V = evalCode R X (U * V) :=
  (Submodule.map_mul U V (evalAlgHom R X)).symm

/-- Schur powers of an evaluation code correspond to taking powers of the function submodule in
`Ω → R`. -/
theorem evalCode_pow (R : Type*) [CommSemiring R] {Ω ι : Type*}
    (X : ι → Ω) (U : Submodule R (Ω → R)) (n : ℕ) :
    evalCode R X U ^ n = evalCode R X (U ^ n) :=
  (Submodule.map_pow U (evalAlgHom R X) n).symm

end EvaluationCodes

section CosetCodes

/-- A **Forney coset code** on coordinate set `ι` over a semiring `R`, consisting of an ambient
linear code `ambientCode`, a message representative subcode `msgCode`, and a mask subcode
`maskCode` forming an internal direct sum `msgCode ⊔ maskCode = ambientCode` with
`Disjoint msgCode maskCode`. -/
@[ext]
structure CosetCode (R : Type*) [Semiring R] (ι : Type*) where
  /-- The message representative subcode `C_msg ≤ ι → R`. -/
  msgCode : TauCeti.LinearCode R ι
  /-- The ambient linear code `C_amb ≤ ι → R`. -/
  ambientCode : TauCeti.LinearCode R ι
  /-- The mask (subcode) component `C_mask ≤ ι → R`. -/
  maskCode : TauCeti.LinearCode R ι
  /-- Internal spanning condition `msgCode ⊔ maskCode = ambientCode`. -/
  sup_eq : msgCode ⊔ maskCode = ambientCode
  /-- Internal direct-sum disjointness `Disjoint msgCode maskCode`. -/
  disjoint : Disjoint msgCode maskCode

namespace CosetCode

instance (R : Type*) [Semiring R] (ι : Type*) : Inhabited (CosetCode R ι) :=
  ⟨{ msgCode := ⊥
     ambientCode := ⊥
     maskCode := ⊥
     sup_eq := sup_idem _
     disjoint := disjoint_bot_left }⟩

section Semiring

variable {R ι : Type*} [Semiring R] (C : CosetCode R ι)

/-- The message subcode is contained in the ambient code. -/
theorem msgCode_le : C.msgCode ≤ C.ambientCode :=
  C.sup_eq ▸ le_sup_left

/-- The mask subcode is contained in the ambient code. -/
theorem maskCode_le : C.maskCode ≤ C.ambientCode :=
  C.sup_eq ▸ le_sup_right

end Semiring

section DivisionRing

variable {F ι : Type*} [DivisionRing F] (C : CosetCode F ι)

/-- The dimension of the ambient code equals the sum of the dimensions of `msgCode` and
`maskCode`. -/
theorem finrank_ambientCode [Module.Finite F C.msgCode] [Module.Finite F C.maskCode] :
    Module.finrank F C.ambientCode =
      Module.finrank F C.msgCode + Module.finrank F C.maskCode := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq C.msgCode C.maskCode
  rw [C.sup_eq, C.disjoint.eq_bot, finrank_bot, add_zero] at h
  exact h

end DivisionRing

section Ring

variable {R ι : Type*} [Ring R] (C : CosetCode R ι)

private theorem isCompl_comap :
    IsCompl (C.msgCode.comap C.ambientCode.subtype)
      (C.maskCode.comap C.ambientCode.subtype) := by
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro ⟨x, hx⟩ ⟨hx_msg, hx_mask⟩
    exact Subtype.ext (C.disjoint.le_bot ⟨hx_msg, hx_mask⟩)
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, hx⟩ _
    rw [← C.sup_eq] at hx
    obtain ⟨m, hm, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    exact Submodule.add_mem_sup (show (⟨m, C.msgCode_le hm⟩ : C.ambientCode) ∈
        C.msgCode.comap C.ambientCode.subtype from hm)
      (show (⟨z, C.maskCode_le hz⟩ : C.ambientCode) ∈
        C.maskCode.comap C.ambientCode.subtype from hz)

/-- Every word in `C.ambientCode` decomposes uniquely as `m + z` with `m ∈ C.msgCode` and
`z ∈ C.maskCode`. -/
theorem existsUnique_decomp {x : ι → R} (hx : x ∈ C.ambientCode) :
    ∃! p : C.msgCode × C.maskCode, (p.1 : ι → R) + p.2 = x := by
  obtain ⟨⟨u, v⟩, huv, huniq⟩ :=
    Submodule.existsUnique_add_of_isCompl_prod C.isCompl_comap ⟨x, hx⟩
  refine ⟨(⟨u.1.1, u.2⟩, ⟨v.1.1, v.2⟩), congrArg Subtype.val huv, ?_⟩
  rintro ⟨m, z⟩ hmz
  have hpair :
      (⟨⟨m.1, C.msgCode_le m.2⟩, m.2⟩, ⟨⟨z.1, C.maskCode_le z.2⟩, z.2⟩) = (u, v) :=
    huniq _ (Subtype.ext hmz)
  exact Prod.ext
    (Subtype.ext (congrArg (fun p ↦ p.1.1.1) hpair))
    (Subtype.ext (congrArg (fun p ↦ p.2.1.1) hpair))

/-- Canonical linear message-extraction projection `C.ambientCode →ₗ[R] C.msgCode` along
`C.maskCode`. -/
noncomputable def extract : C.ambientCode →ₗ[R] C.msgCode :=
  let toMsg : C.msgCode.comap C.ambientCode.subtype ≃ₗ[R] C.msgCode :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun m ↦ ⟨⟨m.1, C.msgCode_le m.2⟩, m.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  toMsg.toLinearMap.comp (Submodule.projectionOnto _ _ C.isCompl_comap)

/-- The kernel of `C.extract` is `C.maskCode` viewed inside `C.ambientCode`. -/
@[simp]
theorem ker_extract :
    LinearMap.ker C.extract = C.maskCode.comap C.ambientCode.subtype := by
  rw [extract, LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot,
    Submodule.ker_projectionOnto]

/-- Extracting the message component from a word in `C.msgCode` returns that word. -/
theorem extract_msgCode {x : ι → R} (hx : x ∈ C.msgCode) :
    C.extract ⟨x, C.msgCode_le hx⟩ = ⟨x, hx⟩ := by
  rw [extract, LinearMap.comp_apply]
  have hmem : (⟨x, C.msgCode_le hx⟩ : C.ambientCode) ∈
      C.msgCode.comap C.ambientCode.subtype := hx
  rw [Submodule.projectionOnto_apply_of_mem_left C.isCompl_comap hmem]
  rfl

/-- Extracting the message component from a word in `C.maskCode` yields zero. -/
theorem extract_maskCode {x : ι → R} (hx : x ∈ C.maskCode) :
    C.extract ⟨x, C.maskCode_le hx⟩ = 0 := by
  rw [extract, LinearMap.comp_apply]
  have hmem : (⟨x, C.maskCode_le hx⟩ : C.ambientCode) ∈
      C.maskCode.comap C.ambientCode.subtype := hx
  rw [Submodule.projectionOnto_apply_of_mem_right C.isCompl_comap hmem, map_zero]

/-- Extracting from `m + z` (`m ∈ C.msgCode`, `z ∈ C.maskCode`) returns `m`. -/
theorem extract_add_mask {m z : ι → R} (hm : m ∈ C.msgCode) (hz : z ∈ C.maskCode) :
    C.extract ⟨m + z, add_mem (C.msgCode_le hm) (C.maskCode_le hz)⟩ = ⟨m, hm⟩ := by
  have hsplit :
      (⟨m + z, add_mem (C.msgCode_le hm) (C.maskCode_le hz)⟩ : C.ambientCode) =
        ⟨m, C.msgCode_le hm⟩ + ⟨z, C.maskCode_le hz⟩ := rfl
  rw [hsplit, map_add, C.extract_msgCode hm, C.extract_maskCode hz, add_zero]

/-- Subtracting the extracted message representative from `x : C.ambientCode` yields a word in
`C.maskCode`. -/
theorem sub_extract_mem_maskCode (x : C.ambientCode) :
    (x : ι → R) - C.extract x ∈ C.maskCode := by
  obtain ⟨⟨m, z⟩, hmz, -⟩ := C.existsUnique_decomp x.2
  have hx : x = ⟨m.1 + z.1, add_mem (C.msgCode_le m.2) (C.maskCode_le z.2)⟩ :=
    Subtype.ext hmz.symm
  rw [hx, C.extract_add_mask m.2 z.2]
  simp only [add_sub_cancel_left]
  exact z.2

/-- Canonical linear equivalence
`(C.ambientCode ⧸ C.maskCode.comap C.ambientCode.subtype) ≃ₗ[R] C.msgCode`
identifying cosets of the mask code with canonical message representatives. -/
noncomputable def quotientEquiv :
    (C.ambientCode ⧸ C.maskCode.comap C.ambientCode.subtype) ≃ₗ[R] C.msgCode :=
  (Submodule.quotEquivOfEq _ _ C.ker_extract.symm).trans
    (C.extract.quotKerEquivOfSurjective fun m ↦
      ⟨⟨m.1, C.msgCode_le m.2⟩, C.extract_msgCode m.2⟩)

/-- Applying `C.quotientEquiv` to a coset representative `x : C.ambientCode` yields
`C.extract x`. -/
@[simp]
theorem quotientEquiv_apply_mk (x : C.ambientCode) :
    C.quotientEquiv (Submodule.Quotient.mk x) = C.extract x := by
  rw [quotientEquiv]
  rfl

/-- Applying `C.quotientEquiv.symm` to `m : C.msgCode` yields the coset of `m` modulo
`C.maskCode`. -/
@[simp]
theorem quotientEquiv_symm_apply (m : C.msgCode) :
    C.quotientEquiv.symm m = Submodule.Quotient.mk ⟨m.1, C.msgCode_le m.2⟩ := by
  apply C.quotientEquiv.injective
  rw [LinearEquiv.apply_symm_apply, quotientEquiv_apply_mk, C.extract_msgCode m.2]

end Ring

/-- Over a finite-dimensional message subcode over a division ring `F`, the number of cosets of
`C.maskCode` in `C.ambientCode` is `Nat.card F ^ Module.finrank F C.msgCode`. -/
theorem card_quotient {F ι : Type*} [DivisionRing F] (C : CosetCode F ι)
    [Module.Finite F C.msgCode] :
    Nat.card (C.ambientCode ⧸ C.maskCode.comap C.ambientCode.subtype) =
      Nat.card F ^ Module.finrank F C.msgCode := by
  rw [Nat.card_congr C.quotientEquiv.toEquiv, Module.natCard_eq_pow_finrank (K := F)]

end CosetCode

end CosetCodes

section SchurGrowth

private def zmodFiveMsgVec : Fin 4 → ZMod 5 := ![1, 1, 1, 1]

private def zmodFiveMaskVec : Fin 4 → ZMod 5 := ![0, 1, 2, 3]

private noncomputable def zmodFiveCosetCode : CosetCode (ZMod 5) (Fin 4) where
  msgCode := Submodule.span (ZMod 5) {zmodFiveMsgVec}
  maskCode := Submodule.span (ZMod 5) {zmodFiveMaskVec}
  ambientCode :=
    Submodule.span (ZMod 5) {zmodFiveMsgVec} ⊔ Submodule.span (ZMod 5) {zmodFiveMaskVec}
  sup_eq := rfl
  disjoint := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hx_msg, hx_mask⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx_msg
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx_mask
    have h0 : b * 0 = a * 1 := congrFun hb 0
    have ha0 : a = 0 := by simpa [zmodFiveMsgVec, zmodFiveMaskVec] using h0.symm
    simp [ha0]

private lemma zmodFive_two_ne_four : (2 : ZMod 5) ≠ 2 * 2 := by decide

/-- There exists a finite-field coset code whose ambient Schur square
`C.ambientCode * C.ambientCode` strictly contains `C.ambientCode`, realized explicitly over
`ZMod 5` in block length `4`. -/
theorem exists_cosetCode_ambientCode_lt_mul_self :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (n : ℕ) (C : CosetCode F (Fin n)),
      C.ambientCode < C.ambientCode * C.ambientCode := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨ZMod 5, inferInstance, inferInstance, 4, zmodFiveCosetCode, lt_of_le_not_ge ?_ ?_⟩
  · intro x hx
    have h1 : zmodFiveMsgVec ∈ zmodFiveCosetCode.ambientCode :=
      Submodule.mem_sup_left (Submodule.subset_span rfl)
    have hmul : zmodFiveMsgVec * x = x := by
      ext i
      fin_cases i <;> simp [zmodFiveMsgVec]
    rw [← hmul]
    exact Submodule.mul_mem_mul h1 hx
  · intro hle
    have hmask : zmodFiveMaskVec ∈ zmodFiveCosetCode.ambientCode :=
      Submodule.mem_sup_right (Submodule.subset_span rfl)
    have hsq : zmodFiveMaskVec * zmodFiveMaskVec ∈ zmodFiveCosetCode.ambientCode :=
      hle (Submodule.mul_mem_mul hmask hmask)
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hsq
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have e0 : a = 0 := by simpa [zmodFiveMsgVec, zmodFiveMaskVec] using congrFun huv 0
    have e1 : a + b = 1 := by simpa [zmodFiveMsgVec, zmodFiveMaskVec] using congrFun huv 1
    have e2 : a + b * 2 = 2 * 2 := by simpa [zmodFiveMsgVec, zmodFiveMaskVec] using congrFun huv 2
    subst e0
    rw [zero_add] at e1 e2
    rw [e1, one_mul] at e2
    exact zmodFive_two_ne_four e2

end SchurGrowth

end PaperLib.InformationTheory.Coding
