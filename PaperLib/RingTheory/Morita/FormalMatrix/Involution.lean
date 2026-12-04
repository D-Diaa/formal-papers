module

public import PaperLib.RingTheory.Idempotents.InvolutionClean
public import PaperLib.RingTheory.Morita.FormalMatrix.Block

import PaperLib.RingTheory.Noetherian.FormalTriangularIdeals

/-!
# The Involution Property for Triangular, Morita Context, and Formal Matrix Rings

This module develops the theory of involution elements and the involution property (every element
is a sum of a unit and an involution `v ^ 2 = 1`) for `2 × 2` formal triangular matrix rings
(`FormalTriangular`), lower-triangular and general Morita context rings
(`Algebra.MoritaPairing.MatrixRing`), Krylov--Tuganbaev formal matrix rings of arbitrary finite
order (`Ring.FormalMatrix`), and ordinary finite matrix rings (`Matrix`).

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.FormalTriangular.isInvolutionElem_iff`,
  `PaperLib.FormalTriangular.isInvolutionElem_mk_iff`,
  `PaperLib.FormalTriangular.isInvolutionElem_fst`,
  `PaperLib.FormalTriangular.isInvolutionElem_snd`,
  `PaperLib.FormalTriangular.fst_smul_offDiag_of_isInvolutionElem`,
  `PaperLib.FormalTriangular.isInvolutionElem_diagInl`,
  `PaperLib.FormalTriangular.isInvolutionElem_diagInl_iff`: characterization and coordinate
  projections of involutions in `FormalTriangular A B M`.
* `PaperLib.FormalTriangular.hasInvolutionDecomp_iff`,
  `PaperLib.FormalTriangular.hasInvolutionProperty_iff`,
  `PaperLib.FormalTriangular.instHasInvolutionProperty`: elementwise involution-decomposition
  splitting and necessary-and-sufficient criterion for `FormalTriangular A B M` to have the
  involution property.
* `PaperLib.Algebra.MoritaPairing.hasInvolutionProperty_lowerTriangular_iff`,
  `PaperLib.Algebra.MoritaPairing.isInvolutionElem_diag`,
  `PaperLib.Algebra.MoritaPairing.isInvolutionElem_diag_iff`,
  `PaperLib.Algebra.MoritaPairing.isUnit_upperTriangular`,
  `PaperLib.Algebra.MoritaPairing.isUnit_lowerTriangular`,
  `PaperLib.Algebra.MoritaPairing.isUnit_of_isUnit_schurComplement`,
  `PaperLib.Algebra.MoritaPairing.hasInvolutionProperty_matrixRing`,
  `PaperLib.Algebra.MoritaPairing.instHasInvolutionPropertyMatrixRing`: triangular and
  Schur-complement unit criteria, lower-triangular involution property, and involution lifting for
  general `2 × 2` Morita context rings.
* `PaperLib.Ring.FormalMatrix.fin_hasInvolutionProperty`,
  `PaperLib.Ring.FormalMatrix.hasInvolutionProperty`,
  `PaperLib.Ring.FormalMatrix.instHasInvolutionProperty`: induction on finite order establishing the
  involution property for formal matrix rings whenever all diagonal rings have the involution
  property.
* `PaperLib.Matrix.hasInvolutionProperty`, `PaperLib.Matrix.instHasInvolutionProperty`:
  specialization to full matrix rings `Matrix ι ι A` over a finite index type `ι`.

## References

* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Graduate Texts in Mathematics,
  doi:10.1007/978-1-4612-0525-8.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, ISBN
  1-85233-587-4, Zbl 1003.00001.

## Tags

involution property, formal triangular ring, Morita context, formal matrix ring, matrix ring,
Schur complement
-/

public section

open MulOpposite

namespace PaperLib

/-! ### 1. Involutions and the Involution Property in Formal Triangular Rings -/

namespace FormalTriangular

open _root_.FormalTriangular (diagInl ext_iff fstHom fstHom_surjective isUnit_mk_iff mul_fst
  mul_offDiag mul_snd one_fst one_offDiag one_snd sndHom sndHom_surjective)

section InvolutionElem

variable {A B M : Type*} [Semiring A] [Semiring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- An element `x` of `FormalTriangular A B M` is an involution (`x ^ 2 = 1`) if and only if
both diagonal entries `x.fst` and `x.snd` are involutions and
`x.fst • x.offDiag = -(op x.snd • x.offDiag)`. -/
@[grind =]
theorem isInvolutionElem_iff {x : _root_.FormalTriangular A B M} :
    Ring.IsInvolutionElem x ↔
      Ring.IsInvolutionElem x.fst ∧ Ring.IsInvolutionElem x.snd ∧
        x.fst • x.offDiag = -(op x.snd • x.offDiag) := by
  rw [Ring.isInvolutionElem_iff, sq, ext_iff, mul_fst, mul_offDiag, mul_snd,
    one_fst, one_offDiag, one_snd, ← sq, ← sq, ← Ring.isInvolutionElem_iff,
    ← Ring.isInvolutionElem_iff, add_eq_zero_iff_eq_neg]
  tauto

/-- Constructor form of `PaperLib.FormalTriangular.isInvolutionElem_iff`. -/
theorem isInvolutionElem_mk_iff (a : A) (m : M) (b : B) :
    Ring.IsInvolutionElem (⟨a, m, b⟩ : _root_.FormalTriangular A B M) ↔
      Ring.IsInvolutionElem a ∧ Ring.IsInvolutionElem b ∧ a • m = -(op b • m) :=
  isInvolutionElem_iff

/-- The top-left entry of an involution in `FormalTriangular A B M` is an involution. -/
theorem isInvolutionElem_fst {x : _root_.FormalTriangular A B M}
    (hx : Ring.IsInvolutionElem x) : Ring.IsInvolutionElem x.fst :=
  (isInvolutionElem_iff.mp hx).1

/-- The bottom-right entry of an involution in `FormalTriangular A B M` is an involution. -/
theorem isInvolutionElem_snd {x : _root_.FormalTriangular A B M}
    (hx : Ring.IsInvolutionElem x) : Ring.IsInvolutionElem x.snd :=
  (isInvolutionElem_iff.mp hx).2.1

/-- An involution `x` in `FormalTriangular A B M` satisfies
`x.fst • x.offDiag = -(op x.snd • x.offDiag)`. -/
theorem fst_smul_offDiag_of_isInvolutionElem {x : _root_.FormalTriangular A B M}
    (hx : Ring.IsInvolutionElem x) : x.fst • x.offDiag = -(op x.snd • x.offDiag) :=
  (isInvolutionElem_iff.mp hx).2.2

/-- Diagonal matrices `⟨a, 0, b⟩` with involution diagonal entries are involutions in
`FormalTriangular A B M`. -/
theorem isInvolutionElem_diagInl {a : A} {b : B}
    (ha : Ring.IsInvolutionElem a) (hb : Ring.IsInvolutionElem b) :
    Ring.IsInvolutionElem (diagInl A B M (a, b)) :=
  isInvolutionElem_iff.mpr ⟨ha, hb, by simp⟩

/-- A diagonal matrix `diagInl A B M (a, b)` is an involution if and only if both `a` and `b` are
involutions. -/
theorem isInvolutionElem_diagInl_iff {a : A} {b : B} :
    Ring.IsInvolutionElem (diagInl A B M (a, b)) ↔
      Ring.IsInvolutionElem a ∧ Ring.IsInvolutionElem b :=
  ⟨fun h ↦ ⟨isInvolutionElem_fst h, isInvolutionElem_snd h⟩,
    fun ⟨ha, hb⟩ ↦ isInvolutionElem_diagInl ha hb⟩

end InvolutionElem

section InvolutionProperty

variable {A B M : Type*} [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- An element `x` of `FormalTriangular A B M` admits an involution decomposition if and only if
both diagonal entries `x.fst` and `x.snd` admit involution decompositions. -/
theorem hasInvolutionDecomp_iff {x : _root_.FormalTriangular A B M} :
    Ring.HasInvolutionDecomp x ↔
      Ring.HasInvolutionDecomp x.fst ∧ Ring.HasInvolutionDecomp x.snd := by
  constructor
  · intro hx
    exact ⟨hx.map (fstHom A B M), hx.map (sndHom A B M)⟩
  · rintro ⟨⟨u₁, v₁, hu₁, hv₁, hsum₁⟩, ⟨u₂, v₂, hu₂, hv₂, hsum₂⟩⟩
    exact ⟨⟨u₁, x.offDiag, u₂⟩, ⟨v₁, 0, v₂⟩,
      (isUnit_mk_iff u₁ x.offDiag u₂).mpr ⟨hu₁, hu₂⟩,
      isInvolutionElem_diagInl hv₁ hv₂,
      by ext <;> simp [hsum₁, hsum₂]⟩

/-- The `2 × 2` formal upper-triangular matrix ring `FormalTriangular A B M` has the involution
property if and only if both `A` and `B` have the involution property. -/
theorem hasInvolutionProperty_iff :
    Ring.HasInvolutionProperty (_root_.FormalTriangular A B M) ↔
      Ring.HasInvolutionProperty A ∧ Ring.HasInvolutionProperty B := by
  constructor
  · intro _
    exact ⟨Ring.HasInvolutionProperty.of_surjective (fstHom A B M) fstHom_surjective,
      Ring.HasInvolutionProperty.of_surjective (sndHom A B M) sndHom_surjective⟩
  · rintro ⟨_, _⟩
    refine ⟨fun x ↦ hasInvolutionDecomp_iff.mpr ?_⟩
    exact ⟨Ring.hasInvolutionDecomp_of_hasInvolutionProperty x.fst,
      Ring.hasInvolutionDecomp_of_hasInvolutionProperty x.snd⟩

/-- Whenever `A` and `B` have the involution property, so does `FormalTriangular A B M`. -/
instance instHasInvolutionProperty [Ring.HasInvolutionProperty A]
    [Ring.HasInvolutionProperty B] : Ring.HasInvolutionProperty (_root_.FormalTriangular A B M) :=
  hasInvolutionProperty_iff.mpr ⟨‹_›, ‹_›⟩

end InvolutionProperty

end FormalTriangular

/-! ### 2. Lower-Triangular and General Morita Context Rings -/

namespace Algebra.MoritaPairing

open _root_.Algebra.MoritaPairing (matrixRingSymmRingEquiv ofTriangular triangularMatrixRingEquiv)
open _root_.Algebra.MoritaPairing.MatrixRing (ext_iff mul_bl mul_br mul_tl mul_tr one_bl one_tr)

section LowerTriangular

variable {R A B N : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup N] [Module R N] [Module B N] [Module Aᵐᵒᵖ N] [SMulCommClass B Aᵐᵒᵖ N]

/-- The `2 × 2` lower-triangular formal matrix ring `(ofTriangular R B A N).symm.MatrixRing` has
the involution property if and only if both `A` and `B` have the involution property. -/
theorem hasInvolutionProperty_lowerTriangular_iff :
    Ring.HasInvolutionProperty (ofTriangular R B A N).symm.MatrixRing ↔
      Ring.HasInvolutionProperty A ∧ Ring.HasInvolutionProperty B := by
  let heq : (ofTriangular R B A N).symm.MatrixRing ≃+* _root_.FormalTriangular B A N :=
    (matrixRingSymmRingEquiv (ofTriangular R B A N)).symm.trans
      (triangularMatrixRingEquiv R B A N)
  rw [heq.hasInvolutionProperty_iff, FormalTriangular.hasInvolutionProperty_iff, and_comm]

end LowerTriangular

section MoritaMatrixRing

variable {R A B P Q : Type*} [CommSemiring R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]

/-- A diagonal element `⟨a, 0, 0, b⟩` of a Morita matrix ring `C.MatrixRing` is an involution
whenever `a` and `b` are involutions in `A` and `B`, respectively. -/
theorem isInvolutionElem_diag (C : _root_.Algebra.MoritaPairing R A B P Q) {a : A} {b : B}
    (ha : Ring.IsInvolutionElem a) (hb : Ring.IsInvolutionElem b) :
    Ring.IsInvolutionElem (⟨a, 0, 0, b⟩ : C.MatrixRing) := by
  rw [Ring.isInvolutionElem_iff, sq]
  ext <;> simp [ha.mul_self, hb.mul_self]

/-- Characterization of involutions among diagonal elements `⟨a, 0, 0, b⟩` of `C.MatrixRing`. -/
theorem isInvolutionElem_diag_iff (C : _root_.Algebra.MoritaPairing R A B P Q) {a : A} {b : B} :
    Ring.IsInvolutionElem (⟨a, 0, 0, b⟩ : C.MatrixRing) ↔
      Ring.IsInvolutionElem a ∧ Ring.IsInvolutionElem b := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ isInvolutionElem_diag C ha hb⟩
  rw [Ring.isInvolutionElem_iff, sq, ext_iff] at h
  simp only [mul_tl, mul_br, map_zero, add_zero, zero_add] at h
  exact ⟨Ring.isInvolutionElem_iff_mul_self.mpr h.1,
    Ring.isInvolutionElem_iff_mul_self.mpr h.2.2.2⟩

/-- An upper-triangular matrix `⟨a, p, 0, b⟩` in a Morita matrix ring `C.MatrixRing` is a unit
whenever both diagonal entries `a` and `b` are units. -/
theorem isUnit_upperTriangular (C : _root_.Algebra.MoritaPairing R A B P Q)
    {a : A} (p : P) {b : B} (ha : IsUnit a) (hb : IsUnit b) :
    IsUnit (⟨a, p, 0, b⟩ : C.MatrixRing) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  let m : C.MatrixRing := ⟨(u : A), p, 0, (v : B)⟩
  let q : C.MatrixRing :=
    ⟨(↑u⁻¹ : A), -((↑u⁻¹ : A) • (op (↑v⁻¹ : B) • p)), 0, (↑v⁻¹ : B)⟩
  have hmq : m * q = 1 := by
    ext
    · simp [m, q]
    · simp only [mul_tr, m, q, smul_neg, ← mul_smul, Units.mul_inv, one_smul, neg_add_cancel,
        one_tr]
    · simp [m, q]
    · simp [m, q]
  have hqm : q * m = 1 := by
    ext
    · simp [m, q]
    · simp only [mul_tr, m, q, smul_neg, ← smul_comm (↑u⁻¹ : A) (op (v : B)),
        ← mul_smul, ← op_mul, Units.inv_mul, op_one, one_smul, add_neg_cancel, one_tr]
    · simp [m, q]
    · simp [m, q]
  exact ⟨⟨m, q, hmq, hqm⟩, rfl⟩

/-- A lower-triangular matrix `⟨a, 0, q, b⟩` in a Morita matrix ring `C.MatrixRing` is a unit
whenever both diagonal entries `a` and `b` are units. -/
theorem isUnit_lowerTriangular (C : _root_.Algebra.MoritaPairing R A B P Q)
    {a : A} (q : Q) {b : B} (ha : IsUnit a) (hb : IsUnit b) :
    IsUnit (⟨a, 0, q, b⟩ : C.MatrixRing) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  let m : C.MatrixRing := ⟨(u : A), 0, q, (v : B)⟩
  let r : C.MatrixRing :=
    ⟨(↑u⁻¹ : A), 0, -((↑v⁻¹ : B) • (op (↑u⁻¹ : A) • q)), (↑v⁻¹ : B)⟩
  have hmr : m * r = 1 := by
    ext
    · simp [m, r]
    · simp [m, r]
    · simp only [mul_bl, m, r, smul_neg, ← mul_smul, Units.mul_inv, one_smul, add_neg_cancel,
        one_bl]
    · simp [m, r]
  have hrm : r * m = 1 := by
    ext
    · simp [m, r]
    · simp [m, r]
    · simp only [mul_bl, m, r, smul_neg, ← smul_comm (↑v⁻¹ : B) (op (u : A)),
        ← mul_smul, ← op_mul, Units.inv_mul, op_one, one_smul, neg_add_cancel, one_bl]
    · simp [m, r]
  exact ⟨⟨m, r, hmr, hrm⟩, rfl⟩

/-- **Schur-complement unit criterion** in a `2 × 2` Morita matrix ring `C.MatrixRing`: if the
top-left entry of `m` is a unit `u : Aˣ` and the Schur complement
`m.br - C.sndPairing (op (↑u⁻¹ : A) • m.bl) m.tr` is a unit in `B`, then `m` is a unit in
`C.MatrixRing`. -/
theorem isUnit_of_isUnit_schurComplement (C : _root_.Algebra.MoritaPairing R A B P Q)
    {m : C.MatrixRing} {u : Aˣ} (hm : m.tl = u)
    (hschur : IsUnit (m.br - C.sndPairing (op (↑u⁻¹ : A) • m.bl) m.tr)) :
    IsUnit m := by
  -- Step 1: Form the unit lower-triangular row-elimination pair `(Pmat, Pinv)`.
  let s : Q := op (↑u⁻¹ : A) • m.bl
  let Pmat : C.MatrixRing := ⟨1, 0, -s, 1⟩
  let Pinv : C.MatrixRing := ⟨1, 0, s, 1⟩
  have hPinv_Pmat : Pinv * Pmat = 1 := by ext <;> simp [Pmat, Pinv]
  have hPinv_unit : IsUnit Pinv := isUnit_lowerTriangular C s isUnit_one isUnit_one
  -- Step 2: Eliminate the `(2, 1)` entry to obtain an upper-triangular matrix with diagonal
  -- entries `u` and the Schur complement `m.br - C.sndPairing s m.tr`.
  have hPm : Pmat * m = ⟨(u : A), m.tr, 0, m.br - C.sndPairing s m.tr⟩ := by
    ext
    · simp [Pmat, hm]
    · simp [Pmat]
    · simp only [mul_bl, Pmat, hm, smul_neg, one_smul]
      rw [← mul_smul, ← op_mul, Units.inv_mul, op_one, one_smul, neg_add_cancel]
    · rw [mul_br]
      dsimp only [Pmat]
      rw [map_neg, LinearMap.neg_apply, one_mul, sub_eq_neg_add]
  -- Step 3: Conclude that `Pmat * m` is a unit and recover `m = Pinv * (Pmat * m)`.
  have hPm_unit : IsUnit (Pmat * m) := by
    rw [hPm]
    exact isUnit_upperTriangular C m.tr u.isUnit hschur
  have hm_eq : m = Pinv * (Pmat * m) := by rw [← mul_assoc, hPinv_Pmat, one_mul]
  exact hm_eq ▸ hPinv_unit.mul hPm_unit

/-- Every generalized `2 × 2` Morita context ring `C.MatrixRing` has the involution property
whenever both diagonal rings `A` and `B` have the involution property, via Schur-complement unit
lifting (`PaperLib.Algebra.MoritaPairing.isUnit_of_isUnit_schurComplement`). -/
theorem hasInvolutionProperty_matrixRing (C : _root_.Algebra.MoritaPairing R A B P Q)
    [Ring.HasInvolutionProperty A] [Ring.HasInvolutionProperty B] :
    Ring.HasInvolutionProperty C.MatrixRing where
  hasInvolutionDecomp M := by
    -- Step 1: Decompose `M.tl = U + D` in `A`.
    obtain ⟨U, D, hU, hD, htl⟩ := Ring.hasInvolutionDecomp_of_hasInvolutionProperty M.tl
    obtain ⟨Uunit, rfl⟩ := hU
    -- Step 2: Form the Schur-complement shift `a` and decompose `M.br - a = u + v` in `B`.
    let a : B := C.sndPairing (op (↑Uunit⁻¹ : A) • M.bl) M.tr
    obtain ⟨u, v, hu, hv, hbr⟩ := Ring.hasInvolutionDecomp_of_hasInvolutionProperty (M.br - a)
    obtain ⟨uUnit, rfl⟩ := hu
    -- Step 3: Split `M = V + W` with diagonal involution `W` and Schur-invertible `V`.
    let V : C.MatrixRing := ⟨(Uunit : A), M.tr, M.bl, a + (uUnit : B)⟩
    let W : C.MatrixRing := ⟨D, 0, 0, v⟩
    have hsum : M = V + W := by
      ext
      · exact htl
      · exact (add_zero M.tr).symm
      · exact (add_zero M.bl).symm
      · have hbr' : M.br = a + (uUnit : B) + v := by
          rw [sub_eq_iff_eq_add.mp hbr, add_comm ((uUnit : B) + v) a, add_assoc]
        exact hbr'
    have hW : Ring.IsInvolutionElem W := isInvolutionElem_diag C hD hv
    have hV : IsUnit V := by
      refine isUnit_of_isUnit_schurComplement C (u := Uunit) rfl ?_
      change IsUnit (a + (uUnit : B) - a)
      rw [add_sub_cancel_left]
      exact uUnit.isUnit
    exact ⟨V, W, hV, hW, hsum⟩

/-- Instance form of `PaperLib.Algebra.MoritaPairing.hasInvolutionProperty_matrixRing`. -/
instance instHasInvolutionPropertyMatrixRing (C : _root_.Algebra.MoritaPairing R A B P Q)
    [Ring.HasInvolutionProperty A] [Ring.HasInvolutionProperty B] :
    Ring.HasInvolutionProperty C.MatrixRing :=
  hasInvolutionProperty_matrixRing C

end MoritaMatrixRing

end Algebra.MoritaPairing

/-! ### 3. Arbitrary Finite Formal Matrix Rings and Ordinary Matrix Rings -/

namespace Ring.FormalMatrix

open _root_.Ring (FormalMatrix FormalMatrixPairing castSuccEmb_ne_finLastEmb finLastEmb)
open _root_.Ring.FormalMatrix (finSuccBlockRingEquiv reindexRingEquiv uniqueRingEquiv)

universe u v

/-- A formal matrix ring indexed by `Fin n` has the involution property whenever all of its
diagonal rings `R i` have the involution property. -/
theorem fin_hasInvolutionProperty :
    ∀ {n : ℕ} {R : Fin n → Type u} [∀ i, Ring (R i)] {M : Fin n → Fin n → Type v}
      [∀ i j, AddCommGroup (M i j)] [∀ i j, Module (R i) (M i j)]
      [∀ i j, Module (R j)ᵐᵒᵖ (M i j)] [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)]
      (C : FormalMatrixPairing R M) [∀ i, Ring.HasInvolutionProperty (R i)],
      Ring.HasInvolutionProperty (FormalMatrix C)
  | 0, _, _, _, _, _, _, _, _, _ => Ring.instHasInvolutionPropertyOfSubsingleton
  | n + 1, R, _, M, _, _, _, _, C, hR => by
    -- Step 1: Apply induction to the `n × n` upper-left restriction and identify the `(n + 1)`-th
    -- corner with `R (Fin.last n)`.
    have instCast : ∀ i : Fin n, Ring.HasInvolutionProperty (R (Fin.castSuccEmb i)) :=
      fun i ↦ hR (Fin.castSuccEmb i)
    have instTopLeft : Ring.HasInvolutionProperty (FormalMatrix (C.restrict Fin.castSuccEmb)) :=
      fin_hasInvolutionProperty (C.restrict Fin.castSuccEmb)
    have instLastRing : Ring.HasInvolutionProperty (R (finLastEmb n ())) := hR (finLastEmb n ())
    have instBotRight : Ring.HasInvolutionProperty (FormalMatrix (C.restrict (finLastEmb n))) :=
      (uniqueRingEquiv (C.restrict (finLastEmb n))).hasInvolutionProperty_iff.mpr instLastRing
    -- Step 2: Lift across the `2 × 2` Morita block decomposition.
    exact (finSuccBlockRingEquiv C).hasInvolutionProperty_iff.mpr
      (Algebra.MoritaPairing.hasInvolutionProperty_matrixRing
        (C.sumMoritaPairing castSuccEmb_ne_finLastEmb))

/-- Any formal matrix ring `Ring.FormalMatrix C` over a finite index type `ι` has the involution
property whenever all diagonal rings `R i` (`i : ι`) have the involution property. -/
theorem hasInvolutionProperty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type u} [∀ i, Ring (R i)] {M : ι → ι → Type v} [∀ i j, AddCommGroup (M i j)]
    [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
    [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] (C : FormalMatrixPairing R M)
    [hR : ∀ i, Ring.HasInvolutionProperty (R i)] :
    Ring.HasInvolutionProperty (FormalMatrix C) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have instReindexDiag : ∀ k : Fin (Fintype.card ι), Ring.HasInvolutionProperty (R (e k)) :=
    fun k ↦ hR (e k)
  have instReindex : Ring.HasInvolutionProperty (FormalMatrix (C.reindex e)) :=
    @fin_hasInvolutionProperty _ _ _ _ _ _ _ _ (C.reindex e) instReindexDiag
  exact (reindexRingEquiv e C).hasInvolutionProperty_iff.mp instReindex

/-- Instance form of `PaperLib.Ring.FormalMatrix.hasInvolutionProperty`. -/
instance instHasInvolutionProperty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type u} [∀ i, Ring (R i)] {M : ι → ι → Type v} [∀ i j, AddCommGroup (M i j)]
    [∀ i j, Module (R i) (M i j)] [∀ i j, Module (R j)ᵐᵒᵖ (M i j)]
    [∀ i j, SMulCommClass (R i) (R j)ᵐᵒᵖ (M i j)] (C : FormalMatrixPairing R M)
    [∀ i, Ring.HasInvolutionProperty (R i)] :
    Ring.HasInvolutionProperty (FormalMatrix C) :=
  hasInvolutionProperty C

end Ring.FormalMatrix

namespace Matrix

/-- If `A` has the involution property, then the full matrix ring `Matrix ι ι A` over any finite
index type `ι` has the involution property. -/
theorem hasInvolutionProperty {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A]
    [Ring.HasInvolutionProperty A] : Ring.HasInvolutionProperty (_root_.Matrix ι ι A) :=
  (_root_.Ring.FormalMatrix.matrixRingEquiv (ι := ι) (A := A)).hasInvolutionProperty_iff.mp
    inferInstance

/-- Instance form of `PaperLib.Matrix.hasInvolutionProperty`. -/
instance instHasInvolutionProperty {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A]
    [Ring.HasInvolutionProperty A] : Ring.HasInvolutionProperty (_root_.Matrix ι ι A) :=
  hasInvolutionProperty

end Matrix

/-! ### 4. Sanity and Sharpness Checks -/

section Examples

open scoped _root_.Ring.FormalMatrix

-- Non-degenerate noncommutative matrix and block formal matrix examples over `ZMod 3` and `ℚ`.
example : Ring.HasInvolutionProperty (_root_.Matrix (Fin 2) (Fin 2) ℚ) :=
  inferInstance

example : Ring.HasInvolutionProperty (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  inferInstance

example : Ring.HasInvolutionProperty
    (_root_.Ring.FormalMatrix (_root_.Ring.FormalMatrixPairing.ofBlockMatrix ![1, 2] (ZMod 3))) :=
  inferInstance

example : Ring.HasInvolutionProperty
    (_root_.FormalTriangular (_root_.Matrix (Fin 1) (Fin 1) (ZMod 3))
      (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3))
      (_root_.Matrix (Fin 1) (Fin 2) (ZMod 3))) :=
  inferInstance

example : Ring.HasInvolutionProperty
    (_root_.Algebra.MoritaPairing.ofTriangular (ZMod 3)
      (_root_.Matrix (Fin 2) (Fin 2) (ZMod 3)) (_root_.Matrix (Fin 1) (Fin 1) (ZMod 3))
      (_root_.Matrix (Fin 2) (Fin 1) (ZMod 3))).symm.MatrixRing :=
  Algebra.MoritaPairing.hasInvolutionProperty_lowerTriangular_iff.mpr
    ⟨inferInstance, inferInstance⟩

-- Sharpness: if either diagonal ring fails the involution property, so does `FormalTriangular`.
example : ¬ Ring.HasInvolutionProperty (_root_.FormalTriangular (ZMod 2) (ZMod 3) PUnit) := by
  intro h
  exact ZMod.not_hasInvolutionProperty_two (FormalTriangular.hasInvolutionProperty_iff.mp h).1

example : ¬ Ring.HasInvolutionProperty (_root_.FormalTriangular ℚ ℤ PUnit) := by
  intro h
  exact Int.not_hasInvolutionProperty (FormalTriangular.hasInvolutionProperty_iff.mp h).2

end Examples

end PaperLib
