module

public import PaperLib.GroupTheory.Reidemeister.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import TauCeti.LinearAlgebra.FreeModule.CardQuotient

/-!
# Reidemeister Numbers on Finitely Generated Free Abelian Groups

For a finitely generated free abelian group `Multiplicative (Fin r → ℤ)`, every group automorphism
corresponds canonically via the standard basis to an invertible integer matrix in `GL (Fin r) ℤ`,
and for any integer matrix `M : Matrix (Fin r) (Fin r) ℤ` acting via
`AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom`, `M`-twisted conjugacy identifies the
pointed set `MonoidHom.TwistedConjClasses` with the cokernel quotient
`(Fin r → ℤ) ⧸ (LinearMap.range (1 - M).mulVecLin).toAddSubgroup`.

Combining `TauCeti.LinearAlgebra.FreeModule.CardQuotient` with determinant and eigenspace theory
yields the complete classification of Reidemeister numbers on `Multiplicative (Fin r → ℤ)`:
`R(φ) = ⊤` if and only if `(M - 1).det = 0`, equivalently `1` is an eigenvalue of `M` over `ℤ`,
and otherwise `R(φ) = ((M - 1).det.natAbs : ℕ∞)`. In particular, `-1 : GL (Fin r) ℤ` has finite
Reidemeister number `2 ^ r`, so `Multiplicative (Fin r → ℤ)` fails Property $R_\infty$ and has
$R_\infty$-nilpotency degree `⊤` for every `r : ℕ`.

## Main declarations

- `Multiplicative.mulAutFinIntEquivGL`, `Multiplicative.mulAutFinIntEquivGL_def`,
  `Multiplicative.mulAutFinIntEquivGL_mulVec`, `Multiplicative.mulAutFinIntEquivGL_symm_apply`,
  `Multiplicative.toAdd_mulAutFinIntEquivGL_symm_apply`, `Multiplicative.mulAutFinIntEquivGL_col`,
  `Multiplicative.mulAutFinIntEquivGL_apply_entry`,
  `Multiplicative.toMonoidHom_mulAutFinIntEquivGL_symm`:
  group isomorphism `MulAut (Multiplicative (Fin r → ℤ)) ≃* GL (Fin r) ℤ` and matrix-action /
  column compatibility lemmas.
- `Multiplicative.twistedConj_matrix_fin_int_eq`, `Multiplicative.twistedConj_fin_int_eq`,
  `Multiplicative.isTwistedConj_matrix_fin_int_iff`, `Multiplicative.isTwistedConj_fin_int_iff`,
  `Multiplicative.twistedConjClassesMatrixEquivQuotientRange`,
  `Multiplicative.twistedConjClassesEquivQuotientRange`,
  `Multiplicative.reidemeisterNumber_matrix_fin_int_eq_card_quotient`,
  `Multiplicative.reidemeisterNumber_fin_int_eq_card_quotient`,
  `Multiplicative.reidemeisterNumber_mulAut_fin_int_eq_card_quotient`:
  identification of `M`-twisted conjugacy classes on `Multiplicative (Fin r → ℤ)` with the
  cokernel `(Fin r → ℤ) ⧸ (LinearMap.range (1 - M).mulVecLin).toAddSubgroup` and of `R(M)` with
  its extended cardinality.
- `Matrix.natCard_quotient_range_mulVecLin_int`,
  `Matrix.finite_quotient_range_mulVecLin_int`,
  `Matrix.finite_quotient_range_mulVecLin_int_iff`,
  `Matrix.infinite_quotient_range_mulVecLin_iff_det_eq_zero`,
  `Matrix.det_one_sub_eq_zero_iff`, `Matrix.natAbs_det_one_sub`,
  `Matrix.hasEigenvalue_toLin'_iff`, `Matrix.hasEigenvalue_toLin'_one_iff`,
  `Matrix.det_sub_one_eq_zero_iff_exists_mulVec_eq`,
  `Matrix.det_sub_one_eq_zero_iff_hasEigenvalue_one`:
  cokernel index `|det A|` for integer matrices, finiteness/infiniteness dichotomy, and
  determinant/eigenvalue-`1` characterizations.
- `Multiplicative.reidemeisterNumber_matrix_fin_int_eq_natAbs_det`,
  `Multiplicative.reidemeisterNumber_gl_fin_int_eq_natAbs_det`,
  `Multiplicative.reidemeisterNumber_fin_int_eq_natAbs_det`,
  `Multiplicative.reidemeisterNumber_matrix_fin_int_tfae`,
  `Multiplicative.reidemeisterNumber_fin_int_tfae`:
  exact Reidemeister number formula `|(M - 1).det|` when `(M - 1).det ≠ 0` and five-way `TFAE`
  characterization of `R(φ) = ⊤`.
- `Multiplicative.reidemeisterNumber_neg_one_fin_int`,
  `Multiplicative.reidemeisterNumber_inv_fin_int`,
  `Multiplicative.not_hasPropertyRInfty_fin_int`,
  `Multiplicative.rInftyNilpotencyDegree_fin_int_eq_top`:
  `R(-1) = 2 ^ r` and failure of Property $R_\infty$ for `Multiplicative (Fin r → ℤ)`.
- `Multiplicative.shearFinTwo`, `Multiplicative.shearFinTwo_def`,
  `Multiplicative.coe_shearFinTwo`, `Multiplicative.hasEigenvalue_one_shearFinTwo`,
  `Multiplicative.reidemeisterNumber_shearFinTwo`,
  `Multiplicative.reidemeisterNumber_shear_fin_two_witness`,
  `Multiplicative.reidemeisterNumber_neg_one_fin_two_witness`:
  concrete `r = 2` witnesses (shear matrix with eigenvalue `1` and `R = ⊤`; negation `-1` with
  `R = 4`).
-/

@[expose] public section

open scoped Matrix

namespace Multiplicative

section AutMatrixEquiv

/-- Canonical group isomorphism identifying `MulAut (Multiplicative (Fin r → ℤ))` with
`GL (Fin r) ℤ` via the standard basis of `Fin r → ℤ`. -/
def mulAutFinIntEquivGL (r : ℕ) :
    MulAut (Multiplicative (Fin r → ℤ)) ≃* GL (Fin r) ℤ :=
  ({ toFun := fun φ ↦ (AddEquiv.toMultiplicative.symm φ).toIntLinearEquiv
     invFun := fun e ↦ AddEquiv.toMultiplicative e.toAddEquiv
     left_inv := fun _ ↦ MulEquiv.ext fun _ ↦ by simp
     right_inv := fun _ ↦ LinearEquiv.ext fun _ ↦ by simp
     map_mul' := fun _ _ ↦ LinearEquiv.ext fun _ ↦ rfl } :
      MulAut (Multiplicative (Fin r → ℤ)) ≃* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))).trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin r → ℤ)).symm.trans
      Matrix.GeneralLinearGroup.toLin.symm)

/-- Definitional unfolding of `Multiplicative.mulAutFinIntEquivGL`. -/
theorem mulAutFinIntEquivGL_def (r : ℕ) :
    mulAutFinIntEquivGL r =
      ({ toFun := fun φ ↦ (AddEquiv.toMultiplicative.symm φ).toIntLinearEquiv
         invFun := fun e ↦ AddEquiv.toMultiplicative e.toAddEquiv
         left_inv := fun _ ↦ MulEquiv.ext fun _ ↦ by simp
         right_inv := fun _ ↦ LinearEquiv.ext fun _ ↦ by simp
         map_mul' := fun _ _ ↦ LinearEquiv.ext fun _ ↦ rfl } :
          MulAut (Multiplicative (Fin r → ℤ)) ≃* ((Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ))).trans
        ((LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ (Fin r → ℤ)).symm.trans
          Matrix.GeneralLinearGroup.toLin.symm) :=
  rfl

/-- Action compatibility for `Multiplicative.mulAutFinIntEquivGL`: evaluating `φ` on
`Multiplicative.ofAdd v` corresponds additively to left multiplication by the matrix
`mulAutFinIntEquivGL r φ`. -/
@[grind =]
theorem mulAutFinIntEquivGL_mulVec (r : ℕ) (φ : MulAut (Multiplicative (Fin r → ℤ)))
    (v : Fin r → ℤ) :
    Multiplicative.toAdd (φ (Multiplicative.ofAdd v)) =
      (mulAutFinIntEquivGL r φ : Matrix (Fin r) (Fin r) ℤ) *ᵥ v := by
  have hsymm : (mulAutFinIntEquivGL r).symm (mulAutFinIntEquivGL r φ) = φ :=
    (mulAutFinIntEquivGL r).symm_apply_apply φ
  conv_lhs => rw [← hsymm]
  rfl

/-- Inverse evaluation of `Multiplicative.mulAutFinIntEquivGL` on `Multiplicative.ofAdd v`:
`(mulAutFinIntEquivGL r).symm M` sends `Multiplicative.ofAdd v` to `Multiplicative.ofAdd (M *ᵥ v)`.
-/
@[simp, grind =]
theorem mulAutFinIntEquivGL_symm_apply (r : ℕ) (M : GL (Fin r) ℤ) (v : Fin r → ℤ) :
    (mulAutFinIntEquivGL r).symm M (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd ((M : Matrix (Fin r) (Fin r) ℤ) *ᵥ v) :=
  rfl

/-- Additive evaluation of `(mulAutFinIntEquivGL r).symm M` on an arbitrary element
`x : Multiplicative (Fin r → ℤ)`. -/
@[simp, grind =]
theorem toAdd_mulAutFinIntEquivGL_symm_apply (r : ℕ) (M : GL (Fin r) ℤ)
    (x : Multiplicative (Fin r → ℤ)) :
    Multiplicative.toAdd ((mulAutFinIntEquivGL r).symm M x) =
      (M : Matrix (Fin r) (Fin r) ℤ) *ᵥ Multiplicative.toAdd x :=
  rfl

/-- Column evaluation for `Multiplicative.mulAutFinIntEquivGL`: `φ` maps the `j`-th standard
basis element `Multiplicative.ofAdd (Pi.single j 1)` to the `j`-th column of
`mulAutFinIntEquivGL r φ`. -/
theorem mulAutFinIntEquivGL_col (r : ℕ) (φ : MulAut (Multiplicative (Fin r → ℤ))) (j : Fin r) :
    φ (Multiplicative.ofAdd (Pi.single j 1)) =
      Multiplicative.ofAdd (fun i ↦ (mulAutFinIntEquivGL r φ : Matrix (Fin r) (Fin r) ℤ) i j) := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd, mulAutFinIntEquivGL_mulVec, Matrix.mulVec_single_one]
  rfl

/-- Entry formula for the matrix `mulAutFinIntEquivGL r φ`: the `(i, j)`-entry equals the `i`-th
coordinate of `Multiplicative.toAdd (φ (Multiplicative.ofAdd (Pi.single j 1)))`. -/
theorem mulAutFinIntEquivGL_apply_entry (r : ℕ) (φ : MulAut (Multiplicative (Fin r → ℤ)))
    (i j : Fin r) :
    (mulAutFinIntEquivGL r φ : Matrix (Fin r) (Fin r) ℤ) i j =
      Multiplicative.toAdd (φ (Multiplicative.ofAdd (Pi.single j 1))) i := by
  have hcol := congrArg (fun x : Multiplicative (Fin r → ℤ) ↦ Multiplicative.toAdd x i)
    (mulAutFinIntEquivGL_col r φ j)
  simpa only [toAdd_ofAdd] using hcol.symm

/-- The monoid endomorphism underlying `(mulAutFinIntEquivGL r).symm M` equals
`AddMonoidHom.toMultiplicative (M : Matrix (Fin r) (Fin r) ℤ).mulVecLin.toAddMonoidHom`. -/
theorem toMonoidHom_mulAutFinIntEquivGL_symm (r : ℕ) (M : GL (Fin r) ℤ) :
    ((mulAutFinIntEquivGL r).symm M).toMonoidHom =
      AddMonoidHom.toMultiplicative (M : Matrix (Fin r) (Fin r) ℤ).mulVecLin.toAddMonoidHom :=
  MonoidHom.ext fun _ ↦ rfl

end AutMatrixEquiv

section CokernelBijection

/-- Formula for `M`-twisted conjugation on `Multiplicative (Fin r → ℤ)` for an arbitrary square
integer matrix `M : Matrix (Fin r) (Fin r) ℤ`: `twistedConj` adds `(1 - M) *ᵥ toAdd g` to
`toAdd x`. -/
theorem twistedConj_matrix_fin_int_eq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (g x : Multiplicative (Fin r → ℤ)) :
    MonoidHom.twistedConj (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) g x =
      Multiplicative.ofAdd (Multiplicative.toAdd x + (1 - M) *ᵥ Multiplicative.toAdd g) := by
  rw [MonoidHom.twistedConj_def]
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, AddMonoidHom.coe_toMultiplicative,
    Function.comp_apply, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

/-- Formula for `M`-twisted conjugation on `Multiplicative (Fin r → ℤ)` for an invertible matrix
`M : GL (Fin r) ℤ`. -/
theorem twistedConj_fin_int_eq {r : ℕ} (M : GL (Fin r) ℤ)
    (g x : Multiplicative (Fin r → ℤ)) :
    MonoidHom.twistedConj (((mulAutFinIntEquivGL r).symm M).toMonoidHom) g x =
      Multiplicative.ofAdd
        (Multiplicative.toAdd x +
          (1 - (M : Matrix (Fin r) (Fin r) ℤ)) *ᵥ Multiplicative.toAdd g) := by
  rw [toMonoidHom_mulAutFinIntEquivGL_symm, twistedConj_matrix_fin_int_eq]

/-- Characterization of `M`-twisted conjugacy on `Multiplicative (Fin r → ℤ)` for any matrix
`M : Matrix (Fin r) (Fin r) ℤ`: `x` and `y` are `M`-twisted conjugate if and only if
`toAdd y - toAdd x` lies in `LinearMap.range (1 - M).mulVecLin`. -/
@[grind =]
theorem isTwistedConj_matrix_fin_int_iff {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    {x y : Multiplicative (Fin r → ℤ)} :
    MonoidHom.IsTwistedConj (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) x y ↔
      Multiplicative.toAdd y - Multiplicative.toAdd x ∈ LinearMap.range (1 - M).mulVecLin := by
  rw [MonoidHom.isTwistedConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    rw [twistedConj_matrix_fin_int_eq] at hg
    have hadd := congrArg Multiplicative.toAdd hg
    simp only [toAdd_ofAdd] at hadd
    refine ⟨Multiplicative.toAdd g, ?_⟩
    rw [Matrix.mulVecLin_apply, ← hadd]
    abel
  · rintro ⟨v, hv⟩
    refine ⟨Multiplicative.ofAdd v, ?_⟩
    rw [twistedConj_matrix_fin_int_eq]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    rw [← Matrix.mulVecLin_apply (1 - M) v, hv]
    abel

/-- Characterization of `M`-twisted conjugacy on `Multiplicative (Fin r → ℤ)` for
`M : GL (Fin r) ℤ`: `x` and `y` are `M`-twisted conjugate if and only if `toAdd y - toAdd x` lies
in `LinearMap.range (1 - (M : Matrix (Fin r) (Fin r) ℤ)).mulVecLin`. -/
@[grind =]
theorem isTwistedConj_fin_int_iff {r : ℕ} (M : GL (Fin r) ℤ)
    {x y : Multiplicative (Fin r → ℤ)} :
    MonoidHom.IsTwistedConj (((mulAutFinIntEquivGL r).symm M).toMonoidHom) x y ↔
      Multiplicative.toAdd y - Multiplicative.toAdd x ∈
        LinearMap.range (1 - (M : Matrix (Fin r) (Fin r) ℤ)).mulVecLin := by
  rw [toMonoidHom_mulAutFinIntEquivGL_symm, isTwistedConj_matrix_fin_int_iff]

/-- Canonical bijection between `M`-twisted conjugacy classes on `Multiplicative (Fin r → ℤ)` and
the cokernel quotient `(Fin r → ℤ) ⧸ (LinearMap.range (1 - M).mulVecLin).toAddSubgroup` for any
matrix `M : Matrix (Fin r) (Fin r) ℤ`. -/
def twistedConjClassesMatrixEquivQuotientRange (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) :
    MonoidHom.TwistedConjClasses (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) ≃
      (Fin r → ℤ) ⧸ (LinearMap.range (1 - M).mulVecLin).toAddSubgroup where
  toFun := Quotient.lift
    (s := MonoidHom.twistedConjSetoid (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom))
    (fun x ↦ QuotientAddGroup.mk (Multiplicative.toAdd x))
    fun x y h ↦ by
      have h' : MonoidHom.IsTwistedConj
          (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) x y := h
      rw [isTwistedConj_matrix_fin_int_iff] at h'
      exact QuotientAddGroup.eq.mpr (by simpa [sub_eq_add_neg, add_comm] using h')
  invFun := Quotient.lift
    (s := QuotientAddGroup.leftRel (LinearMap.range (1 - M).mulVecLin).toAddSubgroup)
    (fun v ↦ MonoidHom.TwistedConjClasses.mk
      (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) (Multiplicative.ofAdd v))
    fun u v h ↦ by
      rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, isTwistedConj_matrix_fin_int_iff]
      have hrel := QuotientAddGroup.leftRel_apply.mp h
      simpa [sub_eq_add_neg, add_comm] using hrel
  left_inv q := by
    induction q using MonoidHom.TwistedConjClasses.induction_on with
    | h x => rfl
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H v => rfl

/-- Definitional unfolding of `Multiplicative.twistedConjClassesMatrixEquivQuotientRange`. -/
theorem twistedConjClassesMatrixEquivQuotientRange_def (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) :
    twistedConjClassesMatrixEquivQuotientRange r M =
      { toFun := Quotient.lift
          (s := MonoidHom.twistedConjSetoid
            (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom))
          (fun x ↦ QuotientAddGroup.mk (Multiplicative.toAdd x))
          fun x y h ↦ by
            have h' : MonoidHom.IsTwistedConj
                (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) x y := h
            rw [isTwistedConj_matrix_fin_int_iff] at h'
            exact QuotientAddGroup.eq.mpr (by simpa [sub_eq_add_neg, add_comm] using h')
        invFun := Quotient.lift
          (s := QuotientAddGroup.leftRel (LinearMap.range (1 - M).mulVecLin).toAddSubgroup)
          (fun v ↦ MonoidHom.TwistedConjClasses.mk
            (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) (Multiplicative.ofAdd v))
          fun u v h ↦ by
            rw [MonoidHom.TwistedConjClasses.mk_eq_mk_iff, isTwistedConj_matrix_fin_int_iff]
            have hrel := QuotientAddGroup.leftRel_apply.mp h
            simpa [sub_eq_add_neg, add_comm] using hrel
        left_inv := fun q ↦ by
          induction q using MonoidHom.TwistedConjClasses.induction_on with
          | h x => rfl
        right_inv := fun q ↦ by
          induction q using QuotientAddGroup.induction_on with
          | H v => rfl } :=
  rfl

/-- `Multiplicative.twistedConjClassesMatrixEquivQuotientRange` sends `[x]_M` to the coset
`QuotientAddGroup.mk (Multiplicative.toAdd x)`. -/
@[simp, grind =]
theorem twistedConjClassesMatrixEquivQuotientRange_mk (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ)
    (x : Multiplicative (Fin r → ℤ)) :
    twistedConjClassesMatrixEquivQuotientRange r M
        (MonoidHom.TwistedConjClasses.mk
          (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) x) =
      QuotientAddGroup.mk (Multiplicative.toAdd x) :=
  rfl

/-- `(Multiplicative.twistedConjClassesMatrixEquivQuotientRange r M).symm` sends the coset
`QuotientAddGroup.mk v` to `[Multiplicative.ofAdd v]_M`. -/
@[simp, grind =]
theorem twistedConjClassesMatrixEquivQuotientRange_symm_mk (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ)
    (v : Fin r → ℤ) :
    (twistedConjClassesMatrixEquivQuotientRange r M).symm (QuotientAddGroup.mk v) =
      MonoidHom.TwistedConjClasses.mk
        (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) (Multiplicative.ofAdd v) :=
  rfl

/-- `Multiplicative.twistedConjClassesMatrixEquivQuotientRange` preserves the basepoint `1 ↦ 0`.
-/
@[simp, grind =]
theorem twistedConjClassesMatrixEquivQuotientRange_one (r : ℕ) (M : Matrix (Fin r) (Fin r) ℤ) :
    twistedConjClassesMatrixEquivQuotientRange r M 1 = 0 :=
  rfl

/-- `(Multiplicative.twistedConjClassesMatrixEquivQuotientRange r M).symm` preserves the
basepoint `0 ↦ 1`. -/
@[simp, grind =]
theorem twistedConjClassesMatrixEquivQuotientRange_symm_zero (r : ℕ)
    (M : Matrix (Fin r) (Fin r) ℤ) :
    (twistedConjClassesMatrixEquivQuotientRange r M).symm 0 = 1 :=
  rfl

/-- Canonical bijection between `M`-twisted conjugacy classes on `Multiplicative (Fin r → ℤ)` and
the cokernel quotient
`(Fin r → ℤ) ⧸ (LinearMap.range (1 - (M : Matrix (Fin r) (Fin r) ℤ)).mulVecLin).toAddSubgroup`
for `M : GL (Fin r) ℤ`. -/
def twistedConjClassesEquivQuotientRange (r : ℕ) (M : GL (Fin r) ℤ) :
    MonoidHom.TwistedConjClasses (((mulAutFinIntEquivGL r).symm M).toMonoidHom) ≃
      (Fin r → ℤ) ⧸
        (LinearMap.range (1 - (M : Matrix (Fin r) (Fin r) ℤ)).mulVecLin).toAddSubgroup :=
  ((MulEquiv.refl (Multiplicative (Fin r → ℤ))).twistedConjClassesEquiv
      (F := ((mulAutFinIntEquivGL r).symm M).toMonoidHom)
      (F' := AddMonoidHom.toMultiplicative
        (M : Matrix (Fin r) (Fin r) ℤ).mulVecLin.toAddMonoidHom)
      (MonoidHom.ext fun _ ↦ rfl)).trans
    (twistedConjClassesMatrixEquivQuotientRange r (M : Matrix (Fin r) (Fin r) ℤ))

/-- Definitional unfolding of `Multiplicative.twistedConjClassesEquivQuotientRange`. -/
theorem twistedConjClassesEquivQuotientRange_def (r : ℕ) (M : GL (Fin r) ℤ) :
    twistedConjClassesEquivQuotientRange r M =
      ((MulEquiv.refl (Multiplicative (Fin r → ℤ))).twistedConjClassesEquiv
          (F := ((mulAutFinIntEquivGL r).symm M).toMonoidHom)
          (F' := AddMonoidHom.toMultiplicative
            (M : Matrix (Fin r) (Fin r) ℤ).mulVecLin.toAddMonoidHom)
          (MonoidHom.ext fun _ ↦ rfl)).trans
        (twistedConjClassesMatrixEquivQuotientRange r (M : Matrix (Fin r) (Fin r) ℤ)) :=
  rfl

/-- `Multiplicative.twistedConjClassesEquivQuotientRange` sends `[x]_M` to the coset
`QuotientAddGroup.mk (Multiplicative.toAdd x)`. -/
@[grind =]
theorem twistedConjClassesEquivQuotientRange_mk (r : ℕ) (M : GL (Fin r) ℤ)
    (x : Multiplicative (Fin r → ℤ)) :
    twistedConjClassesEquivQuotientRange r M
        (MonoidHom.TwistedConjClasses.mk (((mulAutFinIntEquivGL r).symm M).toMonoidHom) x) =
      QuotientAddGroup.mk (Multiplicative.toAdd x) :=
  rfl

/-- `(Multiplicative.twistedConjClassesEquivQuotientRange r M).symm` sends the coset
`QuotientAddGroup.mk v` to `[Multiplicative.ofAdd v]_M`. -/
@[grind =]
theorem twistedConjClassesEquivQuotientRange_symm_mk (r : ℕ) (M : GL (Fin r) ℤ) (v : Fin r → ℤ) :
    (twistedConjClassesEquivQuotientRange r M).symm (QuotientAddGroup.mk v) =
      MonoidHom.TwistedConjClasses.mk
        (((mulAutFinIntEquivGL r).symm M).toMonoidHom) (Multiplicative.ofAdd v) :=
  rfl

/-- `Multiplicative.twistedConjClassesEquivQuotientRange` preserves the basepoint `1 ↦ 0`. -/
@[grind =]
theorem twistedConjClassesEquivQuotientRange_one (r : ℕ) (M : GL (Fin r) ℤ) :
    twistedConjClassesEquivQuotientRange r M 1 = 0 :=
  rfl

/-- `(Multiplicative.twistedConjClassesEquivQuotientRange r M).symm` preserves the basepoint
`0 ↦ 1`. -/
@[grind =]
theorem twistedConjClassesEquivQuotientRange_symm_zero (r : ℕ) (M : GL (Fin r) ℤ) :
    (twistedConjClassesEquivQuotientRange r M).symm 0 = 1 :=
  rfl

/-- For any matrix `M : Matrix (Fin r) (Fin r) ℤ`, the Reidemeister number of
`AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom` equals the extended cardinality of
`(Fin r → ℤ) ⧸ (LinearMap.range (1 - M).mulVecLin).toAddSubgroup`. -/
theorem reidemeisterNumber_matrix_fin_int_eq_card_quotient {r : ℕ}
    (M : Matrix (Fin r) (Fin r) ℤ) :
    MonoidHom.reidemeisterNumber (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) =
      ENat.card ((Fin r → ℤ) ⧸ (LinearMap.range (1 - M).mulVecLin).toAddSubgroup) := by
  rw [MonoidHom.reidemeisterNumber_def]
  exact ENat.card_congr (twistedConjClassesMatrixEquivQuotientRange r M)

/-- For `M : GL (Fin r) ℤ`, the Reidemeister number of
`((mulAutFinIntEquivGL r).symm M).toMonoidHom` equals the extended cardinality of
`(Fin r → ℤ) ⧸ (LinearMap.range (1 - (M : Matrix (Fin r) (Fin r) ℤ)).mulVecLin).toAddSubgroup`.
-/
theorem reidemeisterNumber_fin_int_eq_card_quotient {r : ℕ} (M : GL (Fin r) ℤ) :
    MonoidHom.reidemeisterNumber (((mulAutFinIntEquivGL r).symm M).toMonoidHom) =
      ENat.card
        ((Fin r → ℤ) ⧸
          (LinearMap.range (1 - (M : Matrix (Fin r) (Fin r) ℤ)).mulVecLin).toAddSubgroup) := by
  rw [MonoidHom.reidemeisterNumber_def]
  exact ENat.card_congr (twistedConjClassesEquivQuotientRange r M)

/-- For any automorphism `φ : MulAut (Multiplicative (Fin r → ℤ))`, its Reidemeister number
equals the extended cardinality of the cokernel quotient for
`1 - (mulAutFinIntEquivGL r φ : Matrix (Fin r) (Fin r) ℤ)`. -/
theorem reidemeisterNumber_mulAut_fin_int_eq_card_quotient {r : ℕ}
    (φ : MulAut (Multiplicative (Fin r → ℤ))) :
    MonoidHom.reidemeisterNumber φ.toMonoidHom =
      ENat.card
        ((Fin r → ℤ) ⧸
          (LinearMap.range
            (1 - (mulAutFinIntEquivGL r φ :
              Matrix (Fin r) (Fin r) ℤ)).mulVecLin).toAddSubgroup) := by
  have hsymm : (mulAutFinIntEquivGL r).symm (mulAutFinIntEquivGL r φ) = φ :=
    (mulAutFinIntEquivGL r).symm_apply_apply φ
  conv_lhs => rw [← hsymm]
  exact reidemeisterNumber_fin_int_eq_card_quotient (mulAutFinIntEquivGL r φ)

end CokernelBijection

end Multiplicative

namespace Matrix

section QuotientAndEigenvalue

private def quotientSubmoduleEquivAddSubgroup {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (p : Submodule R M) :
    (M ⧸ p) ≃ (M ⧸ p.toAddSubgroup) where
  toFun := Quotient.lift (s := p.quotientRel) QuotientAddGroup.mk
    fun _ _ h ↦ QuotientAddGroup.eq.mpr (QuotientAddGroup.leftRel_apply.mp h)
  invFun := Quotient.lift (s := QuotientAddGroup.leftRel p.toAddSubgroup) Submodule.Quotient.mk
    fun _ _ h ↦ (Submodule.Quotient.eq' p).mpr (QuotientAddGroup.leftRel_apply.mp h)
  left_inv q := by
    induction q using Submodule.Quotient.induction_on with
    | H _ => rfl
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H _ => rfl

/-- For an integer square matrix `A : Matrix ι ι ℤ` with nonzero determinant, the cokernel
quotient `(ι → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup` has cardinality `A.det.natAbs`.
-/
theorem natCard_quotient_range_mulVecLin_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    Nat.card ((ι → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup) = A.det.natAbs := by
  rw [← Nat.card_congr (quotientSubmoduleEquivAddSubgroup (LinearMap.range A.mulVecLin)),
    Matrix.card_quotient_range_mulVecLin_eq_card_quotient_span_det hA,
    Nat.card_congr (Int.quotientSpanEquivZMod A.det).toEquiv, Nat.card_zmod]

/-- For an integer square matrix `A : Matrix ι ι ℤ` with nonzero determinant, the cokernel
quotient `(ι → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup` is finite. -/
theorem finite_quotient_range_mulVecLin_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} (hA : A.det ≠ 0) :
    Finite ((ι → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [natCard_quotient_range_mulVecLin_int hA]
  exact Int.natAbs_ne_zero.mpr hA

/-- For an integer square matrix `A : Matrix ι ι ℤ`, the cokernel quotient
`(ι → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup` is infinite if and only if
`A.det = 0`. -/
theorem infinite_quotient_range_mulVecLin_iff_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) :
    Infinite ((ι → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup) ↔ A.det = 0 := by
  constructor
  · intro hinf
    by_contra hne
    exact not_finite_iff_infinite.mpr hinf (finite_quotient_range_mulVecLin_int hne)
  · intro hdet
    have hlin : LinearMap.det A.toLin' = 0 := by rwa [LinearMap.det_toLin']
    have hinf := LinearMap.infinite_quotient_range_of_det_eq_zero hlin
    rw [Matrix.toLin'_apply'] at hinf
    exact (Equiv.infinite_iff
      (quotientSubmoduleEquivAddSubgroup (LinearMap.range A.mulVecLin))).mp hinf

/-- For an integer square matrix `A : Matrix ι ι ℤ`, the cokernel quotient
`(ι → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup` is finite if and only if
`A.det ≠ 0`. -/
theorem finite_quotient_range_mulVecLin_int_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) :
    Finite ((ι → ℤ) ⧸ (LinearMap.range A.mulVecLin).toAddSubgroup) ↔ A.det ≠ 0 := by
  rw [← not_infinite_iff_finite, infinite_quotient_range_mulVecLin_iff_det_eq_zero]

/-- `(1 - M).det = 0` if and only if `(M - 1).det = 0`. -/
theorem det_one_sub_eq_zero_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) :
    (1 - M).det = 0 ↔ (M - 1).det = 0 := by
  rw [show (1 - M : Matrix ι ι R) = -(M - 1) from (neg_sub M 1).symm, Matrix.det_neg]
  have hsq : (-1 : R) ^ Fintype.card ι * (-1 : R) ^ Fintype.card ι = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  constructor
  · intro h
    have h1 := congrArg (fun x ↦ (-1 : R) ^ Fintype.card ι * x) h
    rwa [← mul_assoc, hsq, one_mul, mul_zero] at h1
  · intro h
    rw [h, mul_zero]

/-- `(1 - M).det.natAbs = (M - 1).det.natAbs` for any integer square matrix `M`. -/
theorem natAbs_det_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    (1 - M).det.natAbs = (M - 1).det.natAbs := by
  rw [show (1 - M : Matrix ι ι ℤ) = -(M - 1) from (neg_sub M 1).symm, Matrix.det_neg,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]

/-- Characterization of `Module.End.HasEigenvalue M.toLin' μ` in terms of nonzero eigenvectors
`M *ᵥ v = μ • v`. -/
theorem hasEigenvalue_toLin'_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (μ : R) :
    Module.End.HasEigenvalue M.toLin' μ ↔ ∃ v : ι → R, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine exists_congr fun v ↦ ?_
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply', Matrix.mulVecLin_apply, and_comm]

/-- Characterization of `Module.End.HasEigenvalue M.toLin' 1` in terms of fixed nonzero vectors
`M *ᵥ v = v`. -/
theorem hasEigenvalue_toLin'_one_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) :
    Module.End.HasEigenvalue M.toLin' (1 : R) ↔ ∃ v : ι → R, v ≠ 0 ∧ M *ᵥ v = v := by
  simpa only [one_smul] using hasEigenvalue_toLin'_iff M (1 : R)

/-- Over an integral domain `R`, `(M - 1).det = 0` if and only if there exists a nonzero vector
`v : ι → R` fixed by `M`. -/
theorem det_sub_one_eq_zero_iff_exists_mulVec_eq {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] (M : Matrix ι ι R) :
    (M - 1).det = 0 ↔ ∃ v : ι → R, v ≠ 0 ∧ M *ᵥ v = v := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]

/-- Over an integral domain `R`, `(M - 1).det = 0` if and only if `1` is an eigenvalue of
`M.toLin'`. -/
theorem det_sub_one_eq_zero_iff_hasEigenvalue_one {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] (M : Matrix ι ι R) :
    (M - 1).det = 0 ↔ Module.End.HasEigenvalue M.toLin' (1 : R) :=
  (det_sub_one_eq_zero_iff_exists_mulVec_eq M).trans (hasEigenvalue_toLin'_one_iff M).symm

end QuotientAndEigenvalue

end Matrix

namespace Multiplicative

section ReidemeisterClassification

/-- Exact Reidemeister number formula for an integer matrix `M : Matrix (Fin r) (Fin r) ℤ` with
`(M - 1).det ≠ 0`: `R(M) = ((M - 1).det.natAbs : ℕ∞)`. -/
theorem reidemeisterNumber_matrix_fin_int_eq_natAbs_det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : (M - 1).det ≠ 0) :
    MonoidHom.reidemeisterNumber (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) =
      ((M - 1).det.natAbs : ℕ∞) := by
  have h1M : (1 - M).det ≠ 0 := (Matrix.det_one_sub_eq_zero_iff M).not.mpr hM
  have hfin : Finite ((Fin r → ℤ) ⧸ (LinearMap.range (1 - M).mulVecLin).toAddSubgroup) :=
    Matrix.finite_quotient_range_mulVecLin_int h1M
  rw [reidemeisterNumber_matrix_fin_int_eq_card_quotient, @ENat.card_eq_coe_natCard _ hfin,
    Matrix.natCard_quotient_range_mulVecLin_int h1M, Matrix.natAbs_det_one_sub]

/-- Exact Reidemeister number formula for `M : GL (Fin r) ℤ` with `((M : Matrix ...) - 1).det ≠ 0`:
`R(M) = (((M : Matrix (Fin r) (Fin r) ℤ) - 1).det.natAbs : ℕ∞)`. -/
theorem reidemeisterNumber_gl_fin_int_eq_natAbs_det {r : ℕ} (M : GL (Fin r) ℤ)
    (hM : ((M : Matrix (Fin r) (Fin r) ℤ) - 1).det ≠ 0) :
    MonoidHom.reidemeisterNumber (((mulAutFinIntEquivGL r).symm M).toMonoidHom) =
      (((M : Matrix (Fin r) (Fin r) ℤ) - 1).det.natAbs : ℕ∞) := by
  rw [toMonoidHom_mulAutFinIntEquivGL_symm]
  exact reidemeisterNumber_matrix_fin_int_eq_natAbs_det (M : Matrix (Fin r) (Fin r) ℤ) hM

/-- Exact Reidemeister number formula for an automorphism `φ : MulAut (Multiplicative (Fin r → ℤ))`
whose matrix `M = (mulAutFinIntEquivGL r φ : Matrix (Fin r) (Fin r) ℤ)` satisfies `(M - 1).det ≠ 0`:
`R(φ) = ((M - 1).det.natAbs : ℕ∞)`. -/
theorem reidemeisterNumber_fin_int_eq_natAbs_det {r : ℕ}
    (φ : MulAut (Multiplicative (Fin r → ℤ)))
    (hφ : ((mulAutFinIntEquivGL r φ : Matrix (Fin r) (Fin r) ℤ) - 1).det ≠ 0) :
    MonoidHom.reidemeisterNumber φ.toMonoidHom =
      (((mulAutFinIntEquivGL r φ : Matrix (Fin r) (Fin r) ℤ) - 1).det.natAbs : ℕ∞) := by
  have hsymm : (mulAutFinIntEquivGL r).symm (mulAutFinIntEquivGL r φ) = φ :=
    (mulAutFinIntEquivGL r).symm_apply_apply φ
  calc MonoidHom.reidemeisterNumber φ.toMonoidHom
      = MonoidHom.reidemeisterNumber
          (((mulAutFinIntEquivGL r).symm (mulAutFinIntEquivGL r φ)).toMonoidHom) := by
            rw [hsymm]
    _ = (((mulAutFinIntEquivGL r φ : Matrix (Fin r) (Fin r) ℤ) - 1).det.natAbs : ℕ∞) :=
          reidemeisterNumber_gl_fin_int_eq_natAbs_det (mulAutFinIntEquivGL r φ) hφ

/-- Five-way equivalence for infinite Reidemeister number of an integer matrix
`M : Matrix (Fin r) (Fin r) ℤ`: `R(M) = ⊤`, infinite cokernel `(Fin r → ℤ) ⧸ im(1 - M)`,
`(M - 1).det = 0`, `1` being an eigenvalue of `M.toLin'`, and existence of a nonzero fixed vector
`M *ᵥ v = v`. -/
theorem reidemeisterNumber_matrix_fin_int_tfae {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) :
    List.TFAE
      [ MonoidHom.reidemeisterNumber (AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom) =
          ⊤,
        Infinite ((Fin r → ℤ) ⧸ (LinearMap.range (1 - M).mulVecLin).toAddSubgroup),
        (M - 1).det = 0,
        Module.End.HasEigenvalue M.toLin' (1 : ℤ),
        ∃ v : Fin r → ℤ, v ≠ 0 ∧ M *ᵥ v = v ] := by
  tfae_have 1 ↔ 2 := by
    rw [reidemeisterNumber_matrix_fin_int_eq_card_quotient, ENat.card_eq_top]
  tfae_have 2 ↔ 3 := by
    rw [Matrix.infinite_quotient_range_mulVecLin_iff_det_eq_zero, Matrix.det_one_sub_eq_zero_iff]
  tfae_have 3 ↔ 4 := Matrix.det_sub_one_eq_zero_iff_hasEigenvalue_one M
  tfae_have 4 ↔ 5 := Matrix.hasEigenvalue_toLin'_one_iff M
  tfae_finish

/-- Five-way equivalence for infinite Reidemeister number of an automorphism
`φ : MulAut (Multiplicative (Fin r → ℤ))` with matrix
`M := (mulAutFinIntEquivGL r φ : Matrix (Fin r) (Fin r) ℤ)`. -/
theorem reidemeisterNumber_fin_int_tfae {r : ℕ} (φ : MulAut (Multiplicative (Fin r → ℤ))) :
    let M : Matrix (Fin r) (Fin r) ℤ := mulAutFinIntEquivGL r φ
    List.TFAE
      [ MonoidHom.reidemeisterNumber φ.toMonoidHom = ⊤,
        Infinite ((Fin r → ℤ) ⧸ (LinearMap.range (1 - M).mulVecLin).toAddSubgroup),
        (M - 1).det = 0,
        Module.End.HasEigenvalue M.toLin' (1 : ℤ),
        ∃ v : Fin r → ℤ, v ≠ 0 ∧ M *ᵥ v = v ] := by
  intro M
  have hhom : φ.toMonoidHom = AddMonoidHom.toMultiplicative M.mulVecLin.toAddMonoidHom := by
    rw [← toMonoidHom_mulAutFinIntEquivGL_symm, MulEquiv.symm_apply_apply]
  rw [hhom]
  exact reidemeisterNumber_matrix_fin_int_tfae M

end ReidemeisterClassification

section FailurePropertyRInfty

/-- The negation automorphism `-1 : GL (Fin r) ℤ` on `Multiplicative (Fin r → ℤ)` has finite
Reidemeister number `2 ^ r`. -/
theorem reidemeisterNumber_neg_one_fin_int (r : ℕ) :
    MonoidHom.reidemeisterNumber (((mulAutFinIntEquivGL r).symm (-1)).toMonoidHom) = 2 ^ r := by
  have hmat : ((-1 : GL (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ) - 1 =
      (-2 : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ) := by
    rw [Units.val_neg, Matrix.GeneralLinearGroup.coe_one]
    ext i j
    by_cases h : i = j <;> simp [h]
  have hdet : (((-1 : GL (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ) - 1).det = (-2 : ℤ) ^ r := by
    rw [hmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hne : (((-1 : GL (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℤ) - 1).det ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero r (by decide)
  rw [reidemeisterNumber_gl_fin_int_eq_natAbs_det (-1) hne, hdet, Int.natAbs_pow]
  have habs : (-2 : ℤ).natAbs = 2 := by decide
  rw [habs]
  push_cast
  rfl

/-- The inversion endomorphism `invMonoidHom` on `Multiplicative (Fin r → ℤ)` has finite
Reidemeister number `2 ^ r`. -/
theorem reidemeisterNumber_inv_fin_int (r : ℕ) :
    MonoidHom.reidemeisterNumber
      (invMonoidHom : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ℤ)) = 2 ^ r := by
  have heq : (invMonoidHom : Multiplicative (Fin r → ℤ) →* Multiplicative (Fin r → ℤ)) =
      ((mulAutFinIntEquivGL r).symm (-1)).toMonoidHom := by
    refine MonoidHom.ext fun x ↦ ?_
    apply Multiplicative.toAdd.injective
    rw [invMonoidHom_apply, toAdd_inv, MulEquiv.coe_toMonoidHom,
      toAdd_mulAutFinIntEquivGL_symm_apply, Units.val_neg,
      Matrix.GeneralLinearGroup.coe_one, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [heq, reidemeisterNumber_neg_one_fin_int]

/-- Every finitely generated free abelian group `Multiplicative (Fin r → ℤ)` fails Property
$R_\infty$. -/
theorem not_hasPropertyRInfty_fin_int (r : ℕ) :
    ¬ Group.HasPropertyRInfty (Multiplicative (Fin r → ℤ)) := by
  intro hR
  have h := hR ((mulAutFinIntEquivGL r).symm (-1))
  rw [reidemeisterNumber_neg_one_fin_int] at h
  have hlt : ((2 ^ r : ℕ) : ℕ∞) < ⊤ := ENat.natCast_lt_top (2 ^ r)
  push_cast at hlt
  exact hlt.ne h

/-- Every finitely generated free abelian group `Multiplicative (Fin r → ℤ)` has
$R_\infty$-nilpotency degree `⊤`. -/
theorem rInftyNilpotencyDegree_fin_int_eq_top (r : ℕ) :
    Group.rInftyNilpotencyDegree (Multiplicative (Fin r → ℤ)) = ⊤ :=
  Group.rInftyNilpotencyDegree_eq_top_of_not_hasPropertyRInfty (not_hasPropertyRInfty_fin_int r)

end FailurePropertyRInfty

section Witnesses

/-- The unipotent upper-triangular shear matrix `Matrix.of ![![1, 1], ![0, 1]]` in `GL (Fin 2) ℤ`.
-/
def shearFinTwo : GL (Fin 2) ℤ where
  val := Matrix.of ![![1, 1], ![0, 1]]
  inv := Matrix.of ![![1, -1], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Definitional unfolding of `Multiplicative.shearFinTwo`. -/
theorem shearFinTwo_def :
    shearFinTwo =
      { val := Matrix.of ![![1, 1], ![0, 1]]
        inv := Matrix.of ![![1, -1], ![0, 1]]
        val_inv := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
        inv_val := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] } :=
  rfl

/-- Underlying matrix of `Multiplicative.shearFinTwo`. -/
@[simp, grind =]
theorem coe_shearFinTwo :
    (shearFinTwo : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![0, 1]] :=
  rfl

/-- `1` is an eigenvalue of `Multiplicative.shearFinTwo`. -/
theorem hasEigenvalue_one_shearFinTwo :
    Module.End.HasEigenvalue (shearFinTwo : Matrix (Fin 2) (Fin 2) ℤ).toLin' (1 : ℤ) := by
  refine (Matrix.hasEigenvalue_toLin'_one_iff _).mpr ⟨![1, 0], ?_, ?_⟩
  · decide
  · ext i
    fin_cases i <;> simp [Matrix.mulVec]

/-- The shear automorphism `(mulAutFinIntEquivGL 2).symm shearFinTwo` on
`Multiplicative (Fin 2 → ℤ)` has infinite Reidemeister number `⊤`. -/
theorem reidemeisterNumber_shearFinTwo :
    MonoidHom.reidemeisterNumber
      (((mulAutFinIntEquivGL 2).symm shearFinTwo).toMonoidHom) = ⊤ := by
  have htfae := reidemeisterNumber_fin_int_tfae ((mulAutFinIntEquivGL 2).symm shearFinTwo)
  have hequiv := htfae.out 1 4
  rw [MulEquiv.apply_symm_apply] at hequiv
  exact hequiv.mpr hasEigenvalue_one_shearFinTwo

/-- Concrete `r = 2` shear witness: the invertible shear matrix `Matrix.of ![![1, 1], ![0, 1]]`
has eigenvalue `1` and Reidemeister number `⊤`. -/
theorem reidemeisterNumber_shear_fin_two_witness :
    ∃ M : GL (Fin 2) ℤ,
      (M : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![0, 1]] ∧
        Module.End.HasEigenvalue (M : Matrix (Fin 2) (Fin 2) ℤ).toLin' (1 : ℤ) ∧
        MonoidHom.reidemeisterNumber (((mulAutFinIntEquivGL 2).symm M).toMonoidHom) = ⊤ :=
  ⟨shearFinTwo, coe_shearFinTwo, hasEigenvalue_one_shearFinTwo, reidemeisterNumber_shearFinTwo⟩

/-- Concrete `r = 2` negation witness: `-1 : GL (Fin 2) ℤ` on `Multiplicative (Fin 2 → ℤ)` has
Reidemeister number `4`. -/
theorem reidemeisterNumber_neg_one_fin_two_witness :
    MonoidHom.reidemeisterNumber (((mulAutFinIntEquivGL 2).symm (-1)).toMonoidHom) = 4 := by
  rw [reidemeisterNumber_neg_one_fin_int 2]
  rfl

end Witnesses

end Multiplicative
