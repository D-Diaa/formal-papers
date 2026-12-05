module

public import PaperLib.RingTheory.Idempotents.CentralBoolean
public import PaperLib.RingTheory.Jacobson.Semiregular
public import Mathlib.Algebra.Quaternion
public import TauCeti.Algebra.Module.Submodule.Essential

import PaperLib.RingTheory.Idempotents.Peirce
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Idempotents.Matrix

/-!
# Semicentral Idempotents, Left Minimal Idempotents, MELT Rings, and Left Quasi-Duo Rings

We develop left and right semicentral elements and idempotents, Birkenmeier's TFAE and corner ring
quotients, left minimal idempotents and the Schur--Brauer corner division-ring theorem, and the
Wei--Meng characterization of Lam--Dugas left quasi-duo rings via MELT and left min-abel rings,
together with sharp `[Nontrivial]` separation witnesses on `U_2(ℚ)`, `Matrix (Fin 2) (Fin 2) ℚ`, and
`Quaternion ℤ`.

## Main definitions

* `PaperLib.Ring.IsLeftSemicentralElem`, `PaperLib.Ring.IsRightSemicentralElem`: left
  (`r * e = e * r * e`) and right (`e * r = e * r * e`) semicentral elements in a multiplicative
  structure.
* `PaperLib.IsIdempotentElem.leftSemicentralCornerHom`: Birkenmeier's surjective compression ring
  homomorphism `R →+* he.Corner` for a left semicentral idempotent `e`.
* `PaperLib.Ring.IsLeftMinimalIdempotent`, `PaperLib.Ring.leftMinimalIdempotents`: left minimal
  idempotents (idempotents generating atomic principal left ideals).
* `PaperLib.Ring.IsLeftMinAbel`, `PaperLib.Ring.IsMELT`: left min-abel rings and MELT rings
  (every essential maximal left ideal is two-sided).
* `PaperLib.Matrix.upperTriIntRatDiagSnd`, `PaperLib.Matrix.upperTriIntRatDiagSndCornerRingEquiv`:
  the diagonal idempotent `E_{2,2}` in `U_2(ℚ)` and its corner ring isomorphism to `ℚ`.

## Main results

* `PaperLib.Ring.isLeftSemicentralElem_op_iff`, `PaperLib.MulEquiv.isLeftSemicentralElem_iff`,
  `PaperLib.RingEquiv.isLeftSemicentralElem_iff`, `PaperLib.Prod.isLeftSemicentralElem_iff`,
  `PaperLib.Pi.isLeftSemicentralElem_iff`,
  `PaperLib.Ring.isLeftSemicentralElem_iff_isRightSemicentralElem_one_sub`: permanence and
  complement duality for semicentral elements.
* `PaperLib.IsIdempotentElem.isLeftSemicentralElem_tfae`,
  `PaperLib.IsIdempotentElem.corner_mul_compress_eq_iff`,
  `PaperLib.IsIdempotentElem.mem_center_iff_isLeftSemicentralElem_and_isRightSemicentralElem`:
  Birkenmeier's five-way characterization and centrality criterion.
* `PaperLib.Ring.IsLeftMinimalIdempotent.nontrivial_and_forall_isUnit_corner`,
  `PaperLib.Ring.IsLeftMinimalIdempotent.isPrimitiveIdempotent`,
  `PaperLib.Ring.IsLeftMinimalIdempotent.isMaximal_span_one_sub`,
  `PaperLib.IsIdempotentElem.isLeftMinimalIdempotent_iff_of_isLeftSemicentralElem`,
  `PaperLib.Matrix.not_isAtom_span_upperTriIntRatDiagSnd`: Schur--Brauer corner division-ring
  theorem, semicentral converse, and `U_2(ℚ)` sharpness witness.
* `PaperLib.RingEquiv.isLeftMinAbel_iff`, `PaperLib.RingEquiv.isMELT_iff`,
  `PaperLib.Ring.isLeftQuasiDuo_iff_isMELT_and_isLeftMinAbel`: ring-isomorphism invariance and
  the Wei--Meng characterization of left quasi-duo rings.
* `PaperLib.Ring.isLeftQuasiDuo_blockTriangular_fin_two_rat`,
  `PaperLib.Ring.not_isIdempotentCentral_blockTriangular_fin_two_rat`,
  `PaperLib.Ring.isMELT_matrix_fin_two_rat`,
  `PaperLib.Ring.not_isLeftMinAbel_matrix_fin_two_rat`,
  `PaperLib.Ring.not_isLeftQuasiDuo_matrix_fin_two_rat`,
  `PaperLib.Ring.isLeftMinAbel_quaternion_int`,
  `PaperLib.Ring.not_isMELT_quaternion_int`, `PaperLib.Ring.not_isLeftQuasiDuo_quaternion_int`:
  separation witnesses on `U_2(ℚ)`, `Matrix (Fin 2) (Fin 2) ℚ`, and `Quaternion ℤ`.

## References

* G. F. Birkenmeier, *Idempotents and completely semiprime ideals*, Comm. Algebra (1983),
  DOI `10.1080/00927878308822865`.
* H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. (1995),
  DOI `10.1017/s0017089500030342`.
* T. Y. Lam and A. S. Dugas, *Quasi-duo rings and stable range descent*, J. Pure Appl. Algebra
(2004),
  DOI `10.1016/j.jpaa.2004.08.011`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Springer (2001),
  DOI `10.1007/978-1-4419-8616-0`.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, Springer (1992),
  DOI `10.1007/978-1-4612-4418-9`.
-/

public section

/-! ### 1. Left and Right Semicentral Elements -/

namespace PaperLib.Ring
section Mul
variable {R : Type*} [Mul R]
/-- An element `e : R` is *left semicentral* if `r * e = e * r * e` for all `r : R`. -/
@[expose] def IsLeftSemicentralElem (e : R) : Prop := ∀ r : R, r * e = e * r * e

/-- An element `e : R` is *right semicentral* if `e * r = e * r * e` for all `r : R`. -/
@[expose] def IsRightSemicentralElem (e : R) : Prop := ∀ r : R, e * r = e * r * e

/-- Definitional unfolding of `PaperLib.Ring.IsLeftSemicentralElem`. -/
theorem isLeftSemicentralElem_def (e : R) :
    IsLeftSemicentralElem e = ∀ r : R, r * e = e * r * e := rfl

/-- Definitional unfolding of `PaperLib.Ring.IsRightSemicentralElem`. -/
theorem isRightSemicentralElem_def (e : R) :
    IsRightSemicentralElem e = ∀ r : R, e * r = e * r * e := rfl

-- Untagged by `@[simp]` so the normal-form simp lemmas (`zero`, `one`, `op`, `Prod`) pass
-- `simpNF`.
/-- Characterization of `PaperLib.Ring.IsLeftSemicentralElem e`: `r * e = e * r * e` for every
`r : R`. -/
@[grind =] theorem isLeftSemicentralElem_iff {e : R} :
    IsLeftSemicentralElem e ↔ ∀ r : R, r * e = e * r * e := Iff.rfl

/-- Characterization of `PaperLib.Ring.IsRightSemicentralElem e`: `e * r = e * r * e` for every
`r : R`. -/
@[grind =] theorem isRightSemicentralElem_iff {e : R} :
    IsRightSemicentralElem e ↔ ∀ r : R, e * r = e * r * e := Iff.rfl

/-- Every left semicentral element satisfies `r * e = e * r * e`. -/
theorem IsLeftSemicentralElem.mul_eq {e : R} (he : IsLeftSemicentralElem e) (r : R) :
    r * e = e * r * e := he r

/-- Every right semicentral element satisfies `e * r = e * r * e`. -/
theorem IsRightSemicentralElem.eq_mul {e : R} (he : IsRightSemicentralElem e) (r : R) :
    e * r = e * r * e := he r
end Mul

section MulZeroOne
/-- In any `MulZeroClass`, `0` is left semicentral. -/
@[simp, grind =] theorem isLeftSemicentralElem_zero {R : Type*} [MulZeroClass R] :
    IsLeftSemicentralElem (0 : R) := fun r ↦ by simp

/-- In any `MulZeroClass`, `0` is right semicentral. -/
@[simp, grind =] theorem isRightSemicentralElem_zero {R : Type*} [MulZeroClass R] :
    IsRightSemicentralElem (0 : R) := fun r ↦ by simp

/-- In any `MulOneClass`, `1` is left semicentral. -/
@[simp, grind =] theorem isLeftSemicentralElem_one {R : Type*} [MulOneClass R] :
    IsLeftSemicentralElem (1 : R) := fun r ↦ by simp

/-- In any `MulOneClass`, `1` is right semicentral. -/
@[simp, grind =] theorem isRightSemicentralElem_one {R : Type*} [MulOneClass R] :
    IsRightSemicentralElem (1 : R) := fun r ↦ by simp

/-- Any left semicentral element of a `MulOneClass` is idempotent. -/
theorem IsLeftSemicentralElem.isIdempotentElem {R : Type*} [MulOneClass R] {e : R}
    (he : IsLeftSemicentralElem e) : IsIdempotentElem e := by
  rw [IsIdempotentElem]; simpa only [one_mul, mul_one] using (he 1).symm

/-- Any right semicentral element of a `MulOneClass` is idempotent. -/
theorem IsRightSemicentralElem.isIdempotentElem {R : Type*} [MulOneClass R] {e : R}
    (he : IsRightSemicentralElem e) : IsIdempotentElem e := by
  rw [IsIdempotentElem]; simpa only [mul_one, one_mul] using (he 1).symm
end MulZeroOne

section Opposite
variable {R : Type*} [Semigroup R]
/-- `MulOpposite.op e` is left semicentral in `Rᵐᵒᵖ` iff `e` is right semicentral in `R`. -/
@[simp, grind =] theorem isLeftSemicentralElem_op_iff {e : R} :
    IsLeftSemicentralElem (MulOpposite.op e) ↔ IsRightSemicentralElem e := by
  simp only [isLeftSemicentralElem_iff, isRightSemicentralElem_iff, MulOpposite.forall]
  refine forall_congr' fun r ↦ ?_
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    MulOpposite.op_inj, mul_assoc]

/-- `MulOpposite.op e` is right semicentral in `Rᵐᵒᵖ` iff `e` is left semicentral in `R`. -/
@[simp, grind =] theorem isRightSemicentralElem_op_iff {e : R} :
    IsRightSemicentralElem (MulOpposite.op e) ↔ IsLeftSemicentralElem e := by
  simp only [isRightSemicentralElem_iff, isLeftSemicentralElem_iff, MulOpposite.forall]
  refine forall_congr' fun r ↦ ?_
  change MulOpposite.op (r * e) = MulOpposite.op (e * (r * e)) ↔ r * e = e * r * e
  rw [MulOpposite.op_inj, mul_assoc]
end Opposite

section RingComplement
variable {R : Type*} [Ring R]
/-- In an associative ring `R`, `e` is left semicentral iff `1 - e` is right semicentral. -/
theorem isLeftSemicentralElem_iff_isRightSemicentralElem_one_sub {e : R} :
    IsLeftSemicentralElem e ↔ IsRightSemicentralElem (1 - e) := by
  rw [isLeftSemicentralElem_iff, isRightSemicentralElem_iff]
  refine forall_congr' fun r ↦ ?_
  rw [← sub_eq_zero (a := r * e), ← sub_eq_zero (a := (1 - e) * r)]
  have hdiff : (1 - e) * r - (1 - e) * r * (1 - e) = r * e - e * r * e := by noncomm_ring
  rw [hdiff]

/-- In an associative ring `R`, `e` is right semicentral iff `1 - e` is left semicentral. -/
theorem isRightSemicentralElem_iff_isLeftSemicentralElem_one_sub {e : R} :
    IsRightSemicentralElem e ↔ IsLeftSemicentralElem (1 - e) := by
  simpa only [sub_sub_cancel] using
    (isLeftSemicentralElem_iff_isRightSemicentralElem_one_sub (e := 1 - e)).symm
end RingComplement
end PaperLib.Ring

namespace PaperLib
section EquivAndProducts
/-- Multiplicative equivalences preserve and reflect `PaperLib.Ring.IsLeftSemicentralElem`. -/
theorem MulEquiv.isLeftSemicentralElem_iff {R S : Type*} [Mul R] [Mul S] (σ : R ≃* S) {e : R} :
    Ring.IsLeftSemicentralElem (σ e) ↔ Ring.IsLeftSemicentralElem e := by
  rw [Ring.isLeftSemicentralElem_iff, Ring.isLeftSemicentralElem_iff]
  refine ⟨fun h r ↦ σ.injective ?_, fun h s ↦ ?_⟩
  · simpa only [map_mul] using h (σ r)
  · simpa only [map_mul, σ.apply_symm_apply] using congrArg σ (h (σ.symm s))

/-- Multiplicative equivalences preserve and reflect `PaperLib.Ring.IsRightSemicentralElem`. -/
theorem MulEquiv.isRightSemicentralElem_iff {R S : Type*} [Mul R] [Mul S] (σ : R ≃* S) {e : R} :
    Ring.IsRightSemicentralElem (σ e) ↔ Ring.IsRightSemicentralElem e := by
  rw [Ring.isRightSemicentralElem_iff, Ring.isRightSemicentralElem_iff]
  refine ⟨fun h r ↦ σ.injective ?_, fun h s ↦ ?_⟩
  · simpa only [map_mul] using h (σ r)
  · simpa only [map_mul, σ.apply_symm_apply] using congrArg σ (h (σ.symm s))

/-- Ring equivalences preserve and reflect `PaperLib.Ring.IsLeftSemicentralElem`. -/
theorem RingEquiv.isLeftSemicentralElem_iff {R S : Type*} [Mul R] [Add R] [Mul S] [Add S]
    (σ : R ≃+* S) {e : R} :
    Ring.IsLeftSemicentralElem (σ e) ↔ Ring.IsLeftSemicentralElem e :=
  MulEquiv.isLeftSemicentralElem_iff σ.toMulEquiv

/-- Ring equivalences preserve and reflect `PaperLib.Ring.IsRightSemicentralElem`. -/
theorem RingEquiv.isRightSemicentralElem_iff {R S : Type*} [Mul R] [Add R] [Mul S] [Add S]
    (σ : R ≃+* S) {e : R} :
    Ring.IsRightSemicentralElem (σ e) ↔ Ring.IsRightSemicentralElem e :=
  MulEquiv.isRightSemicentralElem_iff σ.toMulEquiv

/-- An element `p : R × S` is left semicentral iff both coordinates are left semicentral. -/
@[simp, grind =] theorem Prod.isLeftSemicentralElem_iff {R S : Type*} [Mul R] [Mul S]
    {p : R × S} : Ring.IsLeftSemicentralElem p ↔
      Ring.IsLeftSemicentralElem p.1 ∧ Ring.IsLeftSemicentralElem p.2 := by
  rw [Ring.isLeftSemicentralElem_iff, Ring.isLeftSemicentralElem_iff,
    Ring.isLeftSemicentralElem_iff]
  refine ⟨fun h ↦ ⟨fun r₁ ↦ congrArg _root_.Prod.fst (h (r₁, p.2)),
    fun r₂ ↦ congrArg _root_.Prod.snd (h (p.1, r₂))⟩,
    fun ⟨h₁, h₂⟩ r ↦ _root_.Prod.ext (h₁ r.1) (h₂ r.2)⟩

/-- An element `p : R × S` is right semicentral iff both coordinates are right semicentral. -/
@[simp, grind =] theorem Prod.isRightSemicentralElem_iff {R S : Type*} [Mul R] [Mul S]
    {p : R × S} : Ring.IsRightSemicentralElem p ↔
      Ring.IsRightSemicentralElem p.1 ∧ Ring.IsRightSemicentralElem p.2 := by
  rw [Ring.isRightSemicentralElem_iff, Ring.isRightSemicentralElem_iff,
    Ring.isRightSemicentralElem_iff]
  refine ⟨fun h ↦ ⟨fun r₁ ↦ congrArg _root_.Prod.fst (h (r₁, p.2)),
    fun r₂ ↦ congrArg _root_.Prod.snd (h (p.1, r₂))⟩,
    fun ⟨h₁, h₂⟩ r ↦ _root_.Prod.ext (h₁ r.1) (h₂ r.2)⟩

/-- A tuple `f : ∀ i, A i` is left semicentral iff every coordinate `f i` is left semicentral. -/
@[grind =] theorem Pi.isLeftSemicentralElem_iff {ι : Type*} {A : ι → Type*} [∀ i, Mul (A i)]
    {f : ∀ i, A i} :
    Ring.IsLeftSemicentralElem f ↔ ∀ i, Ring.IsLeftSemicentralElem (f i) := by
  classical
  rw [Ring.isLeftSemicentralElem_iff]
  refine ⟨fun h i r ↦ ?_, fun h g ↦ funext fun i ↦ h i (g i)⟩
  simpa [Function.update_self] using congr_fun (h (Function.update f i r)) i

/-- A tuple `f : ∀ i, A i` is right semicentral iff every coordinate `f i` is right semicentral. -/
@[grind =] theorem Pi.isRightSemicentralElem_iff {ι : Type*} {A : ι → Type*} [∀ i, Mul (A i)]
    {f : ∀ i, A i} :
    Ring.IsRightSemicentralElem f ↔ ∀ i, Ring.IsRightSemicentralElem (f i) := by
  classical
  rw [Ring.isRightSemicentralElem_iff]
  refine ⟨fun h i r ↦ ?_, fun h g ↦ funext fun i ↦ h i (g i)⟩
  simpa [Function.update_self] using congr_fun (h (Function.update f i r)) i
end EquivAndProducts
end PaperLib

/-! ### 2. Birkenmeier's TFAE, Corner Ring Homomorphism, and Centrality -/

namespace PaperLib.IsIdempotentElem
section Birkenmeier
variable {R : Type*} [Ring R] {e : R}
/-- For a left semicentral idempotent `e : R`, `r ↦ ⟨e * r * e, ...⟩` is a unital ring
homomorphism `R →+* he.Corner`. -/
@[expose] def leftSemicentralCornerHom (he : IsIdempotentElem e)
    (hl : Ring.IsLeftSemicentralElem e) :
    R →+* he.Corner where
  toFun := he.compress
  map_one' := Subtype.ext (by simp [he.eq])
  map_mul' a b := Subtype.ext <| by
    simp only [_root_.IsIdempotentElem.val_compress, _root_.IsIdempotentElem.Corner.val_mul]
    calc
      e * (a * b) * e = e * a * (b * e) := by simp only [mul_assoc]
      _ = e * a * (e * b * e) := by rw [hl b]
      _ = e * a * ((e * e) * b * e) := by rw [he.eq]
      _ = (e * a * e) * (e * b * e) := by simp only [mul_assoc]
  map_zero' := he.compress_zero
  map_add' := he.compress_add

/-- Definitional unfolding of `PaperLib.IsIdempotentElem.leftSemicentralCornerHom`. -/
theorem leftSemicentralCornerHom_def (he : IsIdempotentElem e)
    (hl : Ring.IsLeftSemicentralElem e) :
    (leftSemicentralCornerHom he hl : R → he.Corner) = he.compress := rfl

/-- Evaluation formula for `PaperLib.IsIdempotentElem.leftSemicentralCornerHom`. -/
@[simp, grind =] theorem leftSemicentralCornerHom_apply (he : IsIdempotentElem e)
    (hl : Ring.IsLeftSemicentralElem e) (r : R) :
    leftSemicentralCornerHom he hl r = he.compress r := rfl

/-- Underlying ambient ring element of `PaperLib.IsIdempotentElem.leftSemicentralCornerHom`. -/
@[grind =] theorem val_leftSemicentralCornerHom (he : IsIdempotentElem e)
    (hl : Ring.IsLeftSemicentralElem e) (r : R) :
    (leftSemicentralCornerHom he hl r).1 = e * r * e := he.val_compress r

/-- The corner ring homomorphism `PaperLib.IsIdempotentElem.leftSemicentralCornerHom` is
surjective. -/
theorem leftSemicentralCornerHom_surjective (he : IsIdempotentElem e)
    (hl : Ring.IsLeftSemicentralElem e) :
    Function.Surjective (leftSemicentralCornerHom he hl) := fun x ↦ ⟨x.1, by simp⟩

/-- The kernel of `PaperLib.IsIdempotentElem.leftSemicentralCornerHom` is `Ideal.span {1 - e}`. -/
theorem ker_leftSemicentralCornerHom (he : IsIdempotentElem e)
    (hl : Ring.IsLeftSemicentralElem e) :
    RingHom.ker (leftSemicentralCornerHom he hl) = Ideal.span ({1 - e} : Set R) := by
  ext r
  rw [RingHom.mem_ker, TauCeti.mem_span_singleton_iff_mul_eq_self he.one_sub]
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext ?_⟩
  · have hval : e * r * e = 0 := by
      simpa only [val_leftSemicentralCornerHom, _root_.IsIdempotentElem.Corner.val_zero] using
        congrArg Subtype.val h
    rw [← hl r] at hval; rw [mul_sub, mul_one, hval, sub_zero]
  · rw [_root_.IsIdempotentElem.Corner.val_zero, val_leftSemicentralCornerHom, ← hl r]
    simpa only [mul_sub, mul_one, sub_eq_self] using h

/-- **Birkenmeier's Characterization of Left Semicentral Idempotents** in an associative
ring `R`. -/
theorem isLeftSemicentralElem_tfae (he : IsIdempotentElem e) :
    List.TFAE
      [Ring.IsLeftSemicentralElem e,
       ∀ r : R, (1 - e) * r * e = 0,
       (Ideal.span ({1 - e} : Set R) : Ideal R).IsTwoSided,
       (∀ a b : R, (e * a * e) * (e * b * e) = e * (a * b) * e) ∧
         (∀ r : R, e * r * e = 0 → r * e = 0),
       ∃ φ : R →+* he.Corner, Function.Surjective φ ∧
         (∀ r : R, (φ r).1 = e * r * e) ∧
         RingHom.ker φ = Ideal.span ({1 - e} : Set R)] := by
  tfae_have 1 ↔ 2 := by
    rw [Ring.isLeftSemicentralElem_iff]
    refine forall_congr' fun r ↦ ?_
    rw [← sub_eq_zero (a := r * e), show r * e - e * r * e = (1 - e) * r * e by noncomm_ring]
  tfae_have 2 ↔ 3 := by
    rw [he.one_sub.isTwoSided_span_singleton_iff_forall]; simp only [sub_sub_cancel]
  tfae_have 1 → 4 := fun hl ↦ ⟨fun a b ↦ by
    simpa only [_root_.IsIdempotentElem.Corner.val_mul, leftSemicentralCornerHom_apply,
      _root_.IsIdempotentElem.val_compress] using
      congrArg Subtype.val ((leftSemicentralCornerHom he hl).map_mul a b).symm,
    fun r hr ↦ by rw [hl r, hr]⟩
  tfae_have 4 → 2 := fun ⟨_, hker⟩ r ↦ by
    apply hker ((1 - e) * r)
    calc e * ((1 - e) * r) * e = (e * (1 - e)) * r * e := by simp only [mul_assoc]
      _ = 0 := by rw [he.mul_one_sub_self, zero_mul, zero_mul]
  tfae_have 1 → 5 := fun hl ↦ ⟨leftSemicentralCornerHom he hl,
    leftSemicentralCornerHom_surjective he hl, val_leftSemicentralCornerHom he hl,
    ker_leftSemicentralCornerHom he hl⟩
  tfae_have 5 → 2 := fun ⟨φ, _, hval, hker⟩ r ↦ by
    have hmem : (1 - e) * r ∈ Ideal.span ({1 - e} : Set R) := by
      rw [← hker, RingHom.mem_ker]; apply Subtype.ext
      rw [_root_.IsIdempotentElem.Corner.val_zero, hval ((1 - e) * r)]
      calc e * ((1 - e) * r) * e = (e * (1 - e)) * r * e := by simp only [mul_assoc]
        _ = 0 := by rw [he.mul_one_sub_self, zero_mul, zero_mul]
    have hmul : (1 - e) * r * (1 - e) = (1 - e) * r :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self he.one_sub).mp hmem
    simpa only [mul_sub, mul_one, sub_eq_self] using hmul
  tfae_finish

/-- An idempotent `e : R` is left semicentral iff `(1 - e) * r * e = 0` for all `r : R`. -/
theorem isLeftSemicentralElem_iff_forall_one_sub_mul_mul (he : IsIdempotentElem e) :
    Ring.IsLeftSemicentralElem e ↔ ∀ r : R, (1 - e) * r * e = 0 :=
  isLeftSemicentralElem_tfae he |>.out 1 2

/-- An idempotent `e : R` is left semicentral iff `Ideal.span ({1 - e} : Set R)` is two-sided. -/
theorem isLeftSemicentralElem_iff_isTwoSided_span_one_sub (he : IsIdempotentElem e) :
    Ring.IsLeftSemicentralElem e ↔ (Ideal.span ({1 - e} : Set R) : Ideal R).IsTwoSided :=
  isLeftSemicentralElem_tfae he |>.out 1 3

/-- An idempotent `e : R` is left semicentral iff there exists a surjective unital ring
homomorphism `R →+* he.Corner` given by `r ↦ e * r * e` with kernel `Ideal.span {1 - e}`. -/
theorem isLeftSemicentralElem_iff_exists_cornerHom (he : IsIdempotentElem e) :
    Ring.IsLeftSemicentralElem e ↔
      ∃ φ : R →+* he.Corner, Function.Surjective φ ∧
        (∀ r : R, (φ r).1 = e * r * e) ∧
        RingHom.ker φ = Ideal.span ({1 - e} : Set R) :=
  isLeftSemicentralElem_tfae he |>.out 1 5

/-- For an idempotent `e : R`, `(e * a * e) * (e * b * e) = e * (a * b) * e` for all `a, b` iff
`e * a * (1 - e) * b * e = 0` for all `a, b`. -/
theorem corner_mul_compress_eq_iff (he : IsIdempotentElem e) :
    (∀ a b : R, (e * a * e) * (e * b * e) = e * (a * b) * e) ↔
      ∀ a b : R, e * a * (1 - e) * b * e = 0 := by
  refine forall₂_congr fun a b ↦ ?_
  rw [eq_comm, ← sub_eq_zero]
  have hid : e * (a * b) * e - (e * a * e) * (e * b * e) = e * a * (1 - e) * b * e := by
    calc e * (a * b) * e - (e * a * e) * (e * b * e)
        = e * a * b * e - e * a * (e * e) * b * e := by simp only [mul_assoc]
      _ = e * a * b * e - e * a * e * b * e := by rw [he.eq]
      _ = e * a * (1 - e) * b * e := by noncomm_ring
  rw [hid]

/-- An idempotent `e : R` lies in `Subring.center R` iff it is both left and right semicentral. -/
theorem mem_center_iff_isLeftSemicentralElem_and_isRightSemicentralElem
    (he : IsIdempotentElem e) :
    e ∈ Subring.center R ↔
      Ring.IsLeftSemicentralElem e ∧ Ring.IsRightSemicentralElem e := by
  rw [Subring.mem_center_iff, Ring.isLeftSemicentralElem_iff, Ring.isRightSemicentralElem_iff]
  refine ⟨fun hc ↦ ⟨fun r ↦ ?_, fun r ↦ ?_⟩, fun ⟨hl, hr⟩ r ↦ ?_⟩
  · rw [← hc r, mul_assoc, he.eq]
  · calc e * r = (e * e) * r := by rw [he.eq]
      _ = e * (r * e) := by rw [mul_assoc, hc r]
      _ = e * r * e := (mul_assoc _ _ _).symm
  · exact (hl r).trans (hr r).symm
end Birkenmeier
end PaperLib.IsIdempotentElem

namespace PaperLib.Ring
/-- In an abelian ring `R`, every idempotent is left semicentral. -/
theorem IsIdempotentCentral.isLeftSemicentralElem {R : Type*} [Ring R]
    [_root_.Ring.IsIdempotentCentral R] {e : R} (he : IsIdempotentElem e) :
    IsLeftSemicentralElem e :=
  (PaperLib.IsIdempotentElem.mem_center_iff_isLeftSemicentralElem_and_isRightSemicentralElem
    he |>.mp (_root_.Ring.IsIdempotentCentral.mem_subring_center he)).1

/-- In an abelian ring `R`, every idempotent is right semicentral. -/
theorem IsIdempotentCentral.isRightSemicentralElem {R : Type*} [Ring R]
    [_root_.Ring.IsIdempotentCentral R] {e : R} (he : IsIdempotentElem e) :
    IsRightSemicentralElem e :=
  (PaperLib.IsIdempotentElem.mem_center_iff_isLeftSemicentralElem_and_isRightSemicentralElem
    he |>.mp (_root_.Ring.IsIdempotentCentral.mem_subring_center he)).2
end PaperLib.Ring

/-! ### 3. Left Minimal Idempotents and the Schur--Brauer Corner Division Ring -/

namespace PaperLib.Ring
section LeftMinimalDefs
variable {R : Type*} [Semiring R]
/-- An element `e : R` is a *left minimal idempotent* if `e` is idempotent and
`Ideal.span ({e} : Set R)` is an atom in `Ideal R`. -/
@[expose] def IsLeftMinimalIdempotent (e : R) : Prop :=
  IsIdempotentElem e ∧ IsAtom (Ideal.span ({e} : Set R))

variable (R) in
/-- The set `ME_l(R)` of all left minimal idempotents of `R`. -/
@[expose] def leftMinimalIdempotents : Set R :=
  {e : R | IsLeftMinimalIdempotent e}

/-- Definitional unfolding of `PaperLib.Ring.IsLeftMinimalIdempotent`. -/
theorem isLeftMinimalIdempotent_def (e : R) :
    IsLeftMinimalIdempotent e = (IsIdempotentElem e ∧ IsAtom (Ideal.span ({e} : Set R))) := rfl

/-- Characterization of `PaperLib.Ring.IsLeftMinimalIdempotent e`. -/
@[grind =] theorem isLeftMinimalIdempotent_iff {e : R} :
    IsLeftMinimalIdempotent e ↔ IsIdempotentElem e ∧ IsAtom (Ideal.span ({e} : Set R)) := Iff.rfl

variable (R) in
/-- Definitional unfolding of `PaperLib.Ring.leftMinimalIdempotents`. -/
theorem leftMinimalIdempotents_def :
    leftMinimalIdempotents R = {e : R | IsLeftMinimalIdempotent e} := rfl

/-- Membership characterization for `PaperLib.Ring.leftMinimalIdempotents`. -/
@[simp, grind =] theorem mem_leftMinimalIdempotents_iff {e : R} :
    e ∈ leftMinimalIdempotents R ↔ IsLeftMinimalIdempotent e := Iff.rfl

/-- A left minimal idempotent is idempotent. -/
theorem IsLeftMinimalIdempotent.isIdempotentElem {e : R} (h : IsLeftMinimalIdempotent e) :
    IsIdempotentElem e := h.1

/-- The principal left ideal generated by a left minimal idempotent is an atom in `Ideal R`. -/
theorem IsLeftMinimalIdempotent.isAtom {e : R} (h : IsLeftMinimalIdempotent e) :
    IsAtom (Ideal.span ({e} : Set R)) := h.2

/-- Every left minimal idempotent is nonzero. -/
theorem IsLeftMinimalIdempotent.ne_zero {e : R} (h : IsLeftMinimalIdempotent e) : e ≠ 0 := by
  rintro rfl; exact h.2.1 (by simp)

/-- The corner `h.1.Corner` of a left minimal idempotent is nontrivial. -/
theorem IsLeftMinimalIdempotent.nontrivial_corner {e : R} (h : IsLeftMinimalIdempotent e) :
    Nontrivial h.1.Corner := ⟨⟨1, 0, fun h10 ↦ h.ne_zero (congrArg Subtype.val h10)⟩⟩
end LeftMinimalDefs

section SchurBrauer
variable {R : Type*} [Ring R]
/-- **Schur--Brauer Corner Division-Ring Theorem**: for a left minimal idempotent `e : R`,
`h.1.Corner` is nontrivial and every nonzero element is a two-sided unit. -/
theorem IsLeftMinimalIdempotent.nontrivial_and_forall_isUnit_corner {e : R}
    (h : IsLeftMinimalIdempotent e) :
    Nontrivial h.1.Corner ∧ ∀ x : h.1.Corner, x ≠ 0 → IsUnit x := by
  have hnt := h.nontrivial_corner
  have hleft : ∀ x : h.1.Corner, x ≠ 0 → ∃ y : h.1.Corner, y * x = 1 := by
    intro x hx0
    have hxval : x.1 ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
    let J : Ideal R := Ideal.span ({x.1} : Set R)
    have hJle : J ≤ Ideal.span ({e} : Set R) := Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr ((TauCeti.mem_span_singleton_iff_mul_eq_self h.1).mpr
        (h.1.corner_val_mul x)))
    have hJne : J ≠ ⊥ := fun hbot ↦
      hxval (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self x.1))
    have hJeq : J = Ideal.span ({e} : Set R) := (h.2.le_iff.mp hJle).resolve_left hJne
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hJeq ▸ Ideal.mem_span_singleton_self e)
    refine ⟨h.1.compress a, Subtype.ext ?_⟩
    rw [_root_.IsIdempotentElem.Corner.val_mul, _root_.IsIdempotentElem.val_compress]
    calc e * a * e * x.1 = e * (a * (e * x.1)) := by simp only [mul_assoc]
      _ = e * (a * x.1) := by rw [h.1.mul_corner_val x]
      _ = e * e := by rw [ha]
      _ = (1 : h.1.Corner).1 := h.1.eq
  refine ⟨hnt, fun x hx0 ↦ ?_⟩
  obtain ⟨y, hyx⟩ := hleft x hx0
  have hy0 : y ≠ 0 := fun hy ↦ one_ne_zero (α := h.1.Corner) (by simpa [hy] using hyx.symm)
  obtain ⟨z, hzy⟩ := hleft y hy0
  have hzx : z = x := calc z = z * (y * x) := by rw [hyx, mul_one]
    _ = (z * y) * x := (mul_assoc z y x).symm
    _ = x := by rw [hzy, one_mul]
  exact ⟨⟨x, y, hzx ▸ hzy, hyx⟩, rfl⟩

/-- Every nonzero element in the corner ring of a left minimal idempotent is a unit. -/
theorem IsLeftMinimalIdempotent.isUnit_corner {e : R} (h : IsLeftMinimalIdempotent e)
    {x : h.1.Corner} (hx : x ≠ 0) : IsUnit x :=
  h.nontrivial_and_forall_isUnit_corner.2 x hx

/-- The corner ring of a left minimal idempotent has no zero divisors. -/
theorem IsLeftMinimalIdempotent.noZeroDivisors_corner {e : R} (h : IsLeftMinimalIdempotent e) :
    NoZeroDivisors h.1.Corner where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_cases ha : a = 0
    · exact Or.inl ha
    · exact Or.inr ((h.isUnit_corner ha).mul_right_eq_zero.mp hab)

/-- The corner ring of a left minimal idempotent is a domain. -/
theorem IsLeftMinimalIdempotent.isDomain_corner {e : R} (h : IsLeftMinimalIdempotent e) :
    IsDomain h.1.Corner :=
  @NoZeroDivisors.to_isDomain _ _ h.nontrivial_corner h.noZeroDivisors_corner

/-- The corner ring of a left minimal idempotent is reduced. -/
theorem IsLeftMinimalIdempotent.isReduced_corner {e : R} (h : IsLeftMinimalIdempotent e) :
    IsReduced h.1.Corner := by
  let _ := h.noZeroDivisors_corner
  refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
  induction n with
  | zero =>
    have hnt := h.nontrivial_corner
    simp only [pow_zero] at hn; exact absurd hn one_ne_zero
  | succ n ih => rw [pow_succ] at hn; exact (mul_eq_zero.mp hn).elim ih id

/-- The corner ring of a left minimal idempotent is symmetric. -/
theorem IsLeftMinimalIdempotent.isSymmetric_corner {e : R} (h : IsLeftMinimalIdempotent e) :
    _root_.Ring.IsSymmetric h.1.Corner := by
  let _ := h.isReduced_corner; exact inferInstance

/-- Every left minimal idempotent is primitive in the sense of `TauCeti.IsPrimitiveIdempotent`. -/
theorem IsLeftMinimalIdempotent.isPrimitiveIdempotent {e : R} (h : IsLeftMinimalIdempotent e) :
    TauCeti.IsPrimitiveIdempotent e := by
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq h.1 h.ne_zero fun f hf hef hfe ↦ ?_
  let _ := h.isDomain_corner
  let fc : h.1.Corner := ⟨f, (Subsemigroup.mem_corner_iff h.1).mpr ⟨hef, hfe⟩⟩
  by_cases hfc : fc = 0
  · exact Or.inl (congrArg Subtype.val hfc)
  · have hfc_idem : IsIdempotentElem fc := Subtype.ext hf.eq
    exact Or.inr (congrArg Subtype.val ((_root_.IsIdempotentElem.iff_eq_zero_or_one.mp
      hfc_idem).elim (fun h0 ↦ absurd h0 hfc) id))
end SchurBrauer
end PaperLib.Ring

namespace PaperLib.IsIdempotentElem
/-- Converse to the Schur--Brauer corner theorem under left semicentrality. -/
theorem isLeftMinimalIdempotent_iff_of_isLeftSemicentralElem {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) (hl : Ring.IsLeftSemicentralElem e) :
    Ring.IsLeftMinimalIdempotent e ↔
      Nontrivial he.Corner ∧ ∀ x : he.Corner, x ≠ 0 → IsUnit x := by
  refine ⟨fun h ↦ h.nontrivial_and_forall_isUnit_corner, fun ⟨hnt, hdiv⟩ ↦ ?_⟩
  have he0 : e ≠ 0 := fun h0 ↦ by
    have h10 : (1 : he.Corner) = 0 := Subtype.ext h0
    exact one_ne_zero h10
  refine ⟨he, isAtom_iff_le_of_ge.mpr ⟨fun hbot ↦ he0 (Ideal.mem_bot.mp
    (hbot ▸ Ideal.mem_span_singleton_self e)), fun J hJbot hJle ↦ ?_⟩⟩
  obtain ⟨a, haJ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJbot
  have hacor : e * a * e = a := by
    rw [← hl a, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp (hJle haJ)]
  let ac : he.Corner := he.compress a
  have hac_val : ac.1 = a := (he.val_compress a).trans hacor
  obtain ⟨u, hu⟩ := hdiv ac (fun h0 ↦ ha0 (hac_val ▸ congrArg Subtype.val h0))
  have he_mem : e ∈ J := by
    have hmul : (↑u⁻¹ : he.Corner).1 * a = e := by
      have hu' := congrArg Subtype.val u.inv_mul
      simpa only [_root_.IsIdempotentElem.Corner.val_mul, hu, hac_val,
        _root_.IsIdempotentElem.Corner.val_one] using hu'
    exact hmul ▸ J.mul_mem_left (↑u⁻¹ : he.Corner).1 haJ
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he_mem)
end PaperLib.IsIdempotentElem

namespace PaperLib.Matrix
local notation "U₂ℚ" => _root_.Matrix.blockTriangularSubalgebra ℤ ℚ (id : Fin 2 → Fin 2)
/-- The lower-right diagonal matrix unit `E_{2,2}` in `U_2(ℚ)`. -/
@[expose] def upperTriIntRatDiagSnd :
    _root_.Matrix.blockTriangularSubalgebra ℤ ℚ (id : Fin 2 → Fin 2) :=
  ⟨_root_.Matrix.single (1 : Fin 2) 1 1, _root_.Matrix.blockTriangular_single (by decide) 1⟩

/-- Underlying matrix of `PaperLib.Matrix.upperTriIntRatDiagSnd`. -/
@[simp, grind =] theorem coe_upperTriIntRatDiagSnd :
    (upperTriIntRatDiagSnd : _root_.Matrix (Fin 2) (Fin 2) ℚ) = _root_.Matrix.single 1 1 1 := rfl

/-- `PaperLib.Matrix.upperTriIntRatDiagSnd` (`E_{2,2}`) is idempotent in `U_2(ℚ)`. -/
theorem isIdempotentElem_upperTriIntRatDiagSnd : IsIdempotentElem upperTriIntRatDiagSnd := by
  apply Subtype.ext; simp [Subalgebra.coe_mul]

/-- The corner ring of `E_{2,2}` inside `U_2(ℚ)` is canonically ring-isomorphic to `ℚ`. -/
@[expose] def upperTriIntRatDiagSndCornerRingEquiv :
    isIdempotentElem_upperTriIntRatDiagSnd.Corner ≃+* ℚ where
  toFun M := (M.1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 1
  invFun q :=
    ⟨⟨_root_.Matrix.single (1 : Fin 2) 1 q, _root_.Matrix.blockTriangular_single (by decide) q⟩,
      (Subsemigroup.mem_corner_iff isIdempotentElem_upperTriIntRatDiagSnd).mpr
        ⟨Subtype.ext (by simp [Subalgebra.coe_mul]),
          Subtype.ext (by simp [Subalgebra.coe_mul])⟩⟩
  left_inv M := by
    apply Subtype.ext; apply Subtype.ext; ext i j
    have hM := congrArg (fun X : U₂ℚ ↦ (X : _root_.Matrix (Fin 2) (Fin 2) ℚ))
      (isIdempotentElem_upperTriIntRatDiagSnd.mul_corner_val M)
    have hM2 := congrArg (fun X : U₂ℚ ↦ (X : _root_.Matrix (Fin 2) (Fin 2) ℚ))
      (isIdempotentElem_upperTriIntRatDiagSnd.corner_val_mul M)
    simp only [Subalgebra.coe_mul, coe_upperTriIntRatDiagSnd] at hM hM2
    have hmat : (M.1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) =
        _root_.Matrix.single (1 : Fin 2) 1 (1 : ℚ) * (M.1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) *
          _root_.Matrix.single (1 : Fin 2) 1 (1 : ℚ) := by rw [hM, hM2]
    have hval := fun p q ↦ congrFun (congrFun hmat p) q
    fin_cases i <;> fin_cases j
    · simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using (hval 0 0).symm
    · simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using (hval 0 1).symm
    · simpa [_root_.Matrix.mul_apply, Fin.sum_univ_two] using (hval 1 0).symm
    · simp
  right_inv q := _root_.Matrix.single_apply_same (1 : Fin 2) 1 q
  map_mul' A B := by
    have hA10 : (A.1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
      A.1.2 (by decide : (0 : Fin 2) < 1)
    simp [Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hA10]
  map_add' A B := by simp

/-- Evaluation formula for `PaperLib.Matrix.upperTriIntRatDiagSndCornerRingEquiv`. -/
@[simp, grind =] theorem upperTriIntRatDiagSndCornerRingEquiv_apply
    (M : isIdempotentElem_upperTriIntRatDiagSnd.Corner) :
    upperTriIntRatDiagSndCornerRingEquiv M =
      (M.1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 1 := rfl

/-- Inverse formula for `PaperLib.Matrix.upperTriIntRatDiagSndCornerRingEquiv`. -/
@[simp, grind =] theorem coe_upperTriIntRatDiagSndCornerRingEquiv_symm_apply (q : ℚ) :
    ((upperTriIntRatDiagSndCornerRingEquiv.symm q).1 : _root_.Matrix (Fin 2) (Fin 2) ℚ) =
      _root_.Matrix.single 1 1 q := rfl

/-- Sharpness witness (positive corner half): the corner ring of `E_{2,2}` in `U_2(ℚ)` is
nontrivial and every nonzero element is a unit. -/
theorem nontrivial_and_forall_isUnit_corner_upperTriIntRatDiagSnd :
    Nontrivial isIdempotentElem_upperTriIntRatDiagSnd.Corner ∧
      ∀ x : isIdempotentElem_upperTriIntRatDiagSnd.Corner, x ≠ 0 → IsUnit x := by
  let e := upperTriIntRatDiagSndCornerRingEquiv
  refine ⟨e.symm.injective.nontrivial, fun x hx ↦ ?_⟩
  have hqx : e x ≠ 0 := fun h0 ↦ hx (e.injective (h0.trans (map_zero e).symm))
  simpa using (IsUnit.mk0 (e x) hqx).map (e.symm.toRingHom)

/-- Sharpness witness (negative minimal-ideal half): `Ideal.span {E_{2,2}}` in `U_2(ℚ)` is not an
atom. -/
theorem not_isAtom_span_upperTriIntRatDiagSnd :
    ¬ IsAtom (Ideal.span ({upperTriIntRatDiagSnd} : Set U₂ℚ)) := by
  intro hatom
  let E₁₂ : U₂ℚ := ⟨_root_.Matrix.single 0 1 1, _root_.Matrix.blockTriangular_single (by decide) 1⟩
  let J : Ideal U₂ℚ := Ideal.span ({E₁₂} : Set U₂ℚ)
  have hmul : E₁₂ * upperTriIntRatDiagSnd = E₁₂ := Subtype.ext <| by
    simp [E₁₂, Subalgebra.coe_mul, _root_.Matrix.single_mul_single_same]
  have hJle : J ≤ Ideal.span ({upperTriIntRatDiagSnd} : Set U₂ℚ) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      ((TauCeti.mem_span_singleton_iff_mul_eq_self
        isIdempotentElem_upperTriIntRatDiagSnd).mpr hmul))
  have hE₁₂_ne : E₁₂ ≠ 0 := fun h0 ↦ one_ne_zero (α := ℚ) <| by
    simpa [E₁₂] using congrFun (congrFun (congrArg Subtype.val h0) 0) 1
  have hJne : J ≠ ⊥ := fun hbot ↦
    hE₁₂_ne (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self E₁₂))
  have hJeq : J = Ideal.span ({upperTriIntRatDiagSnd} : Set U₂ℚ) :=
    (hatom.le_iff.mp hJle).resolve_left hJne
  obtain ⟨X, hX⟩ := Ideal.mem_span_singleton'.mp (hJeq ▸ Ideal.mem_span_singleton_self _)
  have hX10 : (X : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := X.2 (by decide : (0 : Fin 2) < 1)
  have h11 := congrFun (congrFun (congrArg Subtype.val hX) 1) 1
  simp [E₁₂, Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hX10] at h11

/-- `E_{2,2}` is not a left minimal idempotent of `U_2(ℚ)`. -/
theorem not_isLeftMinimalIdempotent_upperTriIntRatDiagSnd :
    ¬ Ring.IsLeftMinimalIdempotent upperTriIntRatDiagSnd :=
  fun h ↦ not_isAtom_span_upperTriIntRatDiagSnd h.2

/-- In `U_2(ℚ)`, `E_{2,2}` satisfies `(e * a * e) * (e * b * e) = e * (a * b) * e`. -/
theorem corner_mul_compress_eq_upperTriIntRatDiagSnd :
    ∀ a b : U₂ℚ,
      (upperTriIntRatDiagSnd * a * upperTriIntRatDiagSnd) *
        (upperTriIntRatDiagSnd * b * upperTriIntRatDiagSnd) =
        upperTriIntRatDiagSnd * (a * b) * upperTriIntRatDiagSnd := by
  intro a b; apply Subtype.ext; ext i j
  have ha10 : (a : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := a.2 (by decide : (0 : Fin 2) < 1)
  have hb10 : (b : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := b.2 (by decide : (0 : Fin 2) < 1)
  fin_cases i <;> fin_cases j <;>
    simp [Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, ha10, hb10]

/-- In `U_2(ℚ)`, `E_{2,2}` is not left semicentral (`E_{1,2} * E_{2,2} = E_{1,2} ≠ 0`). -/
theorem not_isLeftSemicentralElem_upperTriIntRatDiagSnd :
    ¬ Ring.IsLeftSemicentralElem upperTriIntRatDiagSnd := by
  intro hl
  let E₁₂ : U₂ℚ := ⟨_root_.Matrix.single 0 1 1, _root_.Matrix.blockTriangular_single (by decide) 1⟩
  have h01 := congrFun (congrFun (congrArg Subtype.val (hl E₁₂)) 0) 1
  simp [E₁₂, Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h01
end PaperLib.Matrix

/-! ### 4. Left Min-Abelian, MELT, and Lam--Dugas Quasi-Duo Rings and Wei--Meng Theorem -/

namespace PaperLib.Ring
section QuasiDuoClasses
variable (R : Type*) [Semiring R]
/-- A unital semiring `R` is *left min-abel* if every left minimal idempotent is left
semicentral. -/
class IsLeftMinAbel : Prop where
  /-- Every left minimal idempotent of `R` is left semicentral. -/
  isLeftSemicentralElem_of_isLeftMinimalIdempotent :
    ∀ ⦃e : R⦄, IsLeftMinimalIdempotent e → IsLeftSemicentralElem e

/-- A unital semiring `R` is *MELT* if every essential maximal left ideal is two-sided. -/
class IsMELT : Prop where
  /-- Every essential maximal left ideal of `R` is a two-sided ideal. -/
  isTwoSided_of_isMaximal_of_isEssential :
    ∀ ⦃M : Ideal R⦄, M.IsMaximal → TauCeti.IsEssential M → M.IsTwoSided
end QuasiDuoClasses

section QuasiDuoAPI
variable {R : Type*} [Semiring R]
/-- Unfolding characterization of `PaperLib.Ring.IsLeftMinAbel R`. -/
@[grind =] theorem isLeftMinAbel_iff :
    IsLeftMinAbel R ↔ ∀ ⦃e : R⦄, IsLeftMinimalIdempotent e → IsLeftSemicentralElem e :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `PaperLib.Ring.IsMELT R`. -/
@[grind =] theorem isMELT_iff :
    IsMELT R ↔ ∀ ⦃M : Ideal R⦄, M.IsMaximal → TauCeti.IsEssential M → M.IsTwoSided :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- In a left min-abel semiring, every left minimal idempotent is left semicentral. -/
theorem IsLeftMinAbel.isLeftSemicentralElem [IsLeftMinAbel R] {e : R}
    (he : IsLeftMinimalIdempotent e) : IsLeftSemicentralElem e :=
  IsLeftMinAbel.isLeftSemicentralElem_of_isLeftMinimalIdempotent he

/-- In a MELT semiring, every essential maximal left ideal is two-sided. -/
theorem IsMELT.isTwoSided [IsMELT R] {M : Ideal R} (hM : M.IsMaximal)
    (hess : TauCeti.IsEssential M) : M.IsTwoSided :=
  IsMELT.isTwoSided_of_isMaximal_of_isEssential hM hess
end QuasiDuoAPI
end PaperLib.Ring

namespace PaperLib
section RingEquivTransfers
variable {R S : Type*} [Semiring R] [Semiring S]
private def idealOrderIsoOfRingEquiv (σ : R ≃+* S) : Ideal R ≃o Ideal S where
  toFun I := I.map (σ : R →+* S)
  invFun J := J.comap (σ : R →+* S)
  left_inv I := by
    ext x; dsimp only; rw [Ideal.mem_comap]
    exact ⟨fun hx ↦ by
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective (σ : R →+* S) σ.surjective).mp hx
      exact σ.injective hyx ▸ hy, fun hx ↦ Ideal.mem_map_of_mem (σ : R →+* S) hx⟩
  right_inv J := Ideal.map_comap_of_surjective (σ : R →+* S) σ.surjective J
  map_rel_iff' {I₁ I₂} := by
    refine ⟨fun h x hx ↦ ?_, Ideal.map_mono⟩
    have hx' : σ x ∈ I₂.map (σ : R →+* S) := h (Ideal.mem_map_of_mem _ hx)
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective (σ : R →+* S) σ.surjective).mp hx'
    exact σ.injective hyx ▸ hy

private theorem isLeftMinimalIdempotent_map_iff (σ : R ≃+* S) {e : R} :
    Ring.IsLeftMinimalIdempotent (σ e) ↔ Ring.IsLeftMinimalIdempotent e := by
  have hidem : IsIdempotentElem (σ e) ↔ IsIdempotentElem e := by
    simp only [IsIdempotentElem, ← map_mul, σ.injective.eq_iff]
  have hspan : (Ideal.span ({σ e} : Set S) : Ideal S) =
      idealOrderIsoOfRingEquiv σ (Ideal.span ({e} : Set R)) := by
    change Ideal.span ({σ e} : Set S) = (Ideal.span ({e} : Set R)).map (σ : R →+* S)
    rw [Ideal.map_span, Set.image_singleton, _root_.RingEquiv.coe_toRingHom]
  rw [Ring.isLeftMinimalIdempotent_iff, Ring.isLeftMinimalIdempotent_iff, hidem, hspan,
    (idealOrderIsoOfRingEquiv σ).isAtom_iff]

/-- Ring equivalences preserve and reflect `PaperLib.Ring.IsLeftMinAbel`. -/
theorem RingEquiv.isLeftMinAbel_iff (σ : R ≃+* S) :
    Ring.IsLeftMinAbel R ↔ Ring.IsLeftMinAbel S := by
  rw [Ring.isLeftMinAbel_iff, Ring.isLeftMinAbel_iff]
  refine ⟨fun h f hf ↦ ?_, fun h e he ↦ ?_⟩
  · have hf' : Ring.IsLeftMinimalIdempotent (σ.symm f) :=
      (isLeftMinimalIdempotent_map_iff σ.symm).mpr hf
    simpa only [σ.apply_symm_apply] using (RingEquiv.isLeftSemicentralElem_iff σ).mpr (h hf')
  · exact (RingEquiv.isLeftSemicentralElem_iff σ).mp
      (h ((isLeftMinimalIdempotent_map_iff σ).mpr he))

private theorem isEssential_comap_ringEquiv_iff (σ : R ≃+* S) {N : Ideal S} :
    TauCeti.IsEssential (N.comap (σ : R →+* S)) ↔ TauCeti.IsEssential N := by
  rw [TauCeti.isEssential_iff_forall_exists_smul, TauCeti.isEssential_iff_forall_exists_smul]
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨r, hrN, hr0⟩ := h (σ.symm y) fun h0 ↦ hy (σ.symm.injective (by simpa using h0))
    refine ⟨σ r, ?_, fun h0 ↦ hr0 (σ.injective (by simpa [smul_eq_mul] using h0))⟩
    simpa [smul_eq_mul, Ideal.mem_comap] using hrN
  · obtain ⟨s, hsN, hs0⟩ := h (σ x) fun h0 ↦ hx (σ.injective (by simpa using h0))
    refine ⟨σ.symm s, ?_, fun h0 ↦ hs0 (σ.symm.injective (by simpa [smul_eq_mul] using h0))⟩
    simpa [smul_eq_mul, Ideal.mem_comap] using hsN

private theorem isTwoSided_comap_ringEquiv_iff (σ : R ≃+* S) {N : Ideal S} :
    (N.comap (σ : R →+* S)).IsTwoSided ↔ N.IsTwoSided := by
  rw [Ideal.isTwoSided_iff, Ideal.isTwoSided_iff]
  refine ⟨fun h a b ha ↦ ?_, fun h a b ha ↦ ?_⟩
  · have ha' : σ.symm a ∈ N.comap (σ : R →+* S) := by
      rw [Ideal.mem_comap, _root_.RingEquiv.coe_toRingHom, σ.apply_symm_apply]; exact ha
    have hmem := h (σ.symm b) ha'
    rw [Ideal.mem_comap, _root_.RingEquiv.coe_toRingHom, map_mul, σ.apply_symm_apply,
      σ.apply_symm_apply] at hmem
    exact hmem
  · simpa [Ideal.mem_comap] using h (σ b) (by simpa [Ideal.mem_comap] using ha)

/-- Ring equivalences preserve and reflect `PaperLib.Ring.IsMELT`. -/
theorem RingEquiv.isMELT_iff (σ : R ≃+* S) : Ring.IsMELT R ↔ Ring.IsMELT S := by
  rw [Ring.isMELT_iff, Ring.isMELT_iff]
  have himg : ∀ N : Ideal S, N.IsMaximal ↔ (N.comap (σ : R →+* S)).IsMaximal := fun N ↦ by
    rw [Ideal.isMaximal_def, Ideal.isMaximal_def]
    exact ((idealOrderIsoOfRingEquiv σ).symm.isCoatom_iff N).symm
  refine ⟨fun h N hN hess ↦ ?_, fun h M hM hess ↦ ?_⟩
  · exact (isTwoSided_comap_ringEquiv_iff σ).mp
      (h ((himg N).mp hN) ((isEssential_comap_ringEquiv_iff σ).mpr hess))
  · have hcom : (M.map (σ : R →+* S)).comap (σ : R →+* S) = M :=
      (idealOrderIsoOfRingEquiv σ).left_inv M
    have hM' : (M.map (σ : R →+* S)).IsMaximal := (himg _).mpr (by rwa [hcom])
    have hess' : TauCeti.IsEssential (M.map (σ : R →+* S)) :=
      (isEssential_comap_ringEquiv_iff σ).mp (by rwa [hcom])
    exact hcom ▸ (isTwoSided_comap_ringEquiv_iff σ).mpr (h hM' hess')
end RingEquivTransfers
end PaperLib

namespace PaperLib.Ring

section InstancesAndPermanence
/-- Every division semiring is left quasi-duo, since its only maximal left ideal is `⊥`. -/
instance instIsLeftQuasiDuoOfDivisionSemiring (K : Type*) [DivisionSemiring K] :
    _root_.Ring.IsLeftQuasiDuo K := by
  refine ⟨fun M hM ↦ ?_⟩
  have hbot : M = ⊥ := eq_bot_iff.mpr fun x hx ↦ by_contra fun hx0 ↦
    hM.ne_top (M.eq_top_of_isUnit_mem hx (IsUnit.mk0 x hx0))
  rw [hbot]; exact inferInstance

/-- Every left quasi-duo semiring is MELT. -/
instance instIsMELTOfIsLeftQuasiDuo (R : Type*) [Semiring R] [_root_.Ring.IsLeftQuasiDuo R] :
    IsMELT R :=
  ⟨fun M _ _ ↦ _root_.Ring.IsLeftQuasiDuo.isTwoSided_of_isMaximal M⟩

/-- Every abelian semiring is left min-abel. -/
instance instIsLeftMinAbelOfIsIdempotentCentral (R : Type*) [Semiring R]
    [_root_.Ring.IsIdempotentCentral R] : IsLeftMinAbel R :=
  ⟨fun {e} he r ↦ by
    have hcomm : r * e = e * r :=
      (_root_.Ring.IsIdempotentCentral.commute_of_isIdempotentElem he.1 r).symm.eq
    rw [mul_assoc, hcomm, ← mul_assoc, he.1.eq]⟩

/-- Every semisimple ring is vacuously MELT, since maximal left ideals are not essential. -/
theorem isMELT_of_isSemisimpleRing (R : Type*) [Ring R] [IsSemisimpleRing R] : IsMELT R := by
  refine ⟨fun M hM hess ↦ False.elim ?_⟩
  obtain ⟨K, hMK⟩ := exists_isCompl M
  have hK : K ≠ ⊥ := fun hbot ↦ hM.ne_top (by simpa [hbot] using hMK.sup_eq_top)
  exact hK (TauCeti.isEssential_iff.mp hess K hMK.inf_eq_bot)
end InstancesAndPermanence

section WeiMeng
variable {R : Type*} [Ring R]
/-- For every left minimal idempotent `e : R`, `Ideal.span ({1 - e} : Set R)` is maximal. -/
theorem IsLeftMinimalIdempotent.isMaximal_span_one_sub {e : R}
    (h : IsLeftMinimalIdempotent e) : (Ideal.span ({1 - e} : Set R) : Ideal R).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J b hJ hbnot hbJ ↦ ?_⟩
  · have hmul : (1 : R) * (1 - e) = 1 :=
      (TauCeti.mem_span_singleton_iff_mul_eq_self h.1.one_sub).mp h1
    rw [one_mul, sub_eq_self] at hmul; exact h.ne_zero hmul
  · have hb_sub : b * (1 - e) ∈ J := hJ (Ideal.mem_span_singleton'.mpr ⟨b, rfl⟩)
    have hbe : b * e = b - b * (1 - e) := by noncomm_ring
    have hbe_mem : b * e ∈ J ⊓ Ideal.span ({e} : Set R) :=
      ⟨hbe ▸ J.sub_mem hbJ hb_sub, Ideal.mem_span_singleton'.mpr ⟨b, rfl⟩⟩
    have hbe_ne : b * e ≠ 0 := fun h0 ↦ hbnot <|
      (TauCeti.mem_span_singleton_iff_mul_eq_self h.1.one_sub).mpr <| by
        rw [mul_sub, mul_one, h0, sub_zero]
    have hinf_eq : J ⊓ Ideal.span ({e} : Set R) = Ideal.span ({e} : Set R) :=
      (h.2.le_iff.mp inf_le_right).resolve_left fun hbot ↦
        hbe_ne (Ideal.mem_bot.mp (hbot ▸ hbe_mem))
    have heJ : e ∈ J := (hinf_eq ▸ Ideal.mem_span_singleton_self e).1
    simpa only [sub_add_cancel] using J.add_mem (hJ (Ideal.mem_span_singleton_self (1 - e))) heJ

/-- Every left quasi-duo ring is left min-abel. -/
instance (priority := 100) IsLeftQuasiDuo.toIsLeftMinAbel [_root_.Ring.IsLeftQuasiDuo R] :
    IsLeftMinAbel R :=
  ⟨fun {_} h ↦ (PaperLib.IsIdempotentElem.isLeftSemicentralElem_iff_isTwoSided_span_one_sub
    h.1).mpr (have :=
      h.isMaximal_span_one_sub; _root_.Ring.IsLeftQuasiDuo.isTwoSided_of_isMaximal _)⟩

variable (R) in
/-- **Wei--Meng Characterization of Left Quasi-Duo Rings**: an associative ring `R` is left
quasi-duo iff `R` is both MELT and left min-abel. -/
theorem isLeftQuasiDuo_iff_isMELT_and_isLeftMinAbel :
    _root_.Ring.IsLeftQuasiDuo R ↔ IsMELT R ∧ IsLeftMinAbel R := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨hmelt, hmin⟩ ↦ ⟨fun M hM ↦ ?_⟩⟩
  by_cases hess : TauCeti.IsEssential M
  · exact hmelt.isTwoSided hM hess
  · rw [TauCeti.isEssential_iff] at hess; push Not at hess
    obtain ⟨K, hMK_inf, hKne⟩ := hess
    have hMK_sup : M ⊔ K = ⊤ := by
      have hnotle : ¬ K ≤ M := fun hle ↦ hKne (by rwa [← inf_eq_right.mpr hle])
      exact hM.out.2 _
        (lt_of_le_of_ne le_sup_left fun heq ↦ hnotle (le_sup_right.trans_eq heq.symm))
    obtain ⟨m, hmM, e, heK, hme⟩ :=
      Submodule.mem_sup.mp (hMK_sup ▸ Submodule.mem_top : (1 : R) ∈ M ⊔ K)
    have hm_eq : m = 1 - e := eq_sub_of_add_eq hme
    have he_idem : IsIdempotentElem e := by
      have h1 : e - e * e ∈ M := by
        rw [show e - e * e = e * m by rw [hm_eq]; noncomm_ring]; exact M.mul_mem_left e hmM
      have h2 : e - e * e ∈ K := by
        rw [show e - e * e = m * e by rw [hm_eq]; noncomm_ring]; exact Ideal.mul_mem_left K m heK
      exact (sub_eq_zero.mp (Ideal.mem_bot.mp (hMK_inf ▸ (⟨h1, h2⟩ : e - e * e ∈ M ⊓ K)))).symm
    have hK_eq : K = Ideal.span ({e} : Set R) := by
      refine le_antisymm (fun k hk ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr heK))
      rw [TauCeti.mem_span_singleton_iff_mul_eq_self he_idem]
      have h1 : k - k * e ∈ M := by
        rw [show k - k * e = k * m by rw [hm_eq]; noncomm_ring]; exact M.mul_mem_left k hmM
      have h2 : k - k * e ∈ K := Ideal.sub_mem K hk (Ideal.mul_mem_left K k heK)
      exact (sub_eq_zero.mp (Ideal.mem_bot.mp (hMK_inf ▸ (⟨h1, h2⟩ : k - k * e ∈ M ⊓ K)))).symm
    have hM_eq : M = Ideal.span ({1 - e} : Set R) := by
      refine le_antisymm (fun x hx ↦ ?_)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hm_eq ▸ hmM)))
      rw [TauCeti.mem_span_singleton_iff_mul_eq_self he_idem.one_sub]
      have h1 : x - x * (1 - e) ∈ M := M.sub_mem hx (M.mul_mem_left x (hm_eq ▸ hmM))
      have h2 : x - x * (1 - e) ∈ K := by
        rw [show x - x * (1 - e) = x * e by noncomm_ring]; exact Ideal.mul_mem_left K x heK
      exact (sub_eq_zero.mp
        (Ideal.mem_bot.mp (hMK_inf ▸ (⟨h1, h2⟩ : x - x * (1 - e) ∈ M ⊓ K)))).symm
    have hK_atom : IsAtom K := by
      refine isAtom_iff_le_of_ge.mpr ⟨hKne, fun J hJne hJK ↦ ?_⟩
      have hnotle : ¬ J ≤ M := fun hle ↦
        hJne (le_bot_iff.mp (le_trans (le_inf hle hJK) hMK_inf.le))
      have hMJ_sup : M ⊔ J = ⊤ :=
        hM.out.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ hnotle (le_sup_right.trans_eq heq.symm))
      have hmod : (M ⊔ J) ⊓ K = (M ⊓ K) ⊔ J := by
        rw [sup_comm M J, sup_comm (M ⊓ K) J]; exact sup_inf_assoc_of_le M hJK
      rw [hMJ_sup, top_inf_eq, hMK_inf, bot_sup_eq] at hmod; exact hmod.le
    rw [hM_eq]
    exact (PaperLib.IsIdempotentElem.isLeftSemicentralElem_iff_isTwoSided_span_one_sub
      he_idem).mp (hmin.isLeftSemicentralElem ⟨he_idem, hK_eq ▸ hK_atom⟩)
end WeiMeng

/-! ### 5. Concrete Domain-Authentic Separation Witnesses -/

section Witnesses
local notation "U₂ℚ" => _root_.Matrix.blockTriangularSubalgebra ℤ ℚ (id : Fin 2 → Fin 2)

/-- The `2 × 2` rational upper-triangular matrix ring `U_2(ℚ)` is left quasi-duo. -/
theorem isLeftQuasiDuo_blockTriangular_fin_two_rat :
    _root_.Ring.IsLeftQuasiDuo
      (_root_.Matrix.blockTriangularSubalgebra ℤ ℚ (id : Fin 2 → Fin 2)) := by
  refine ⟨fun M hM ↦ ?_⟩
  let N : Set U₂ℚ := {X | (X : _root_.Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 0 ∧
    (X : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0}
  have hN_sq : ∀ X ∈ N, X * X = 0 := fun X hX ↦ Subtype.ext <| by
    ext i j
    have h10 : (X : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := X.2 (by decide : (0 : Fin 2) < 1)
    fin_cases i <;> fin_cases j <;>
      simp [Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hX.1, hX.2, h10]
  have hN_left : ∀ (R X : U₂ℚ), X ∈ N → R * X ∈ N := fun R X hX ↦ by
    have hR10 : (R : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := R.2 (by decide : (0 : Fin 2) < 1)
    have hX10 : (X : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := X.2 (by decide : (0 : Fin 2) < 1)
    exact ⟨by simp [Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hX.1, hX10],
      by simp [Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hX.2, hR10]⟩
  have hN_le : ∀ X ∈ N, X ∈ M := fun X hX ↦ by_contra fun hXM ↦ by
    have htop := hM.out.2 (M ⊔ Ideal.span {X}) (lt_of_le_of_ne le_sup_left fun heq ↦
      hXM (heq ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self X)))
    obtain ⟨m, hm, y, hy, hmy⟩ :=
      Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : U₂ℚ) ∈ _)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    have hrX : r * X ∈ N := hN_left r X hX
    have hm_eq : m = 1 - r * X := eq_sub_of_add_eq hmy
    have hmul : (1 + r * X) * m = 1 := by
      rw [hm_eq, add_mul, mul_sub, mul_sub, one_mul, mul_one, hN_sq _ hrX, sub_zero,
        one_mul, sub_add_cancel]
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (hmul ▸ M.mul_mem_left (1 + r * X) hm))
  refine ⟨fun {A} B hA ↦ ?_⟩
  have hcomm : A * B - B * A ∈ N := by
    have hA10 : (A : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := A.2 (by decide : (0 : Fin 2) < 1)
    have hB10 : (B : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := B.2 (by decide : (0 : Fin 2) < 1)
    refine ⟨?_, ?_⟩ <;>
      simp [Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10, mul_comm]
  simpa only [sub_add_cancel] using M.add_mem (hN_le _ hcomm) (M.mul_mem_left B hA)

/-- The `2 × 2` rational upper-triangular matrix ring `U_2(ℚ)` is right quasi-duo. -/
theorem isRightQuasiDuo_blockTriangular_fin_two_rat :
    _root_.Ring.IsRightQuasiDuo
      (_root_.Matrix.blockTriangularSubalgebra ℤ ℚ (id : Fin 2 → Fin 2)) := by
  let σ : U₂ℚᵐᵒᵖ ≃+* U₂ℚ :=
    { toFun := fun M ↦ ⟨_root_.Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (M.unop : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 1
        else if i = 0 ∧ j = 1 then (M.unop : _root_.Matrix (Fin 2) (Fin 2) ℚ) 0 1
        else if i = 1 ∧ j = 1 then (M.unop : _root_.Matrix (Fin 2) (Fin 2) ℚ) 0 0
        else 0, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      invFun := fun M ↦ MulOpposite.op ⟨_root_.Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (M : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 1
        else if i = 0 ∧ j = 1 then (M : _root_.Matrix (Fin 2) (Fin 2) ℚ) 0 1
        else if i = 1 ∧ j = 1 then (M : _root_.Matrix (Fin 2) (Fin 2) ℚ) 0 0
        else 0, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
      left_inv := fun M ↦ MulOpposite.unop_injective <| Subtype.ext <| by
        ext i j
        have h10 : (M.unop : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
          M.unop.2 (by decide : (0 : Fin 2) < 1)
        fin_cases i <;> fin_cases j <;> simp [h10]
      right_inv := fun M ↦ Subtype.ext <| by
        ext i j
        have h10 : (M : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
          M.2 (by decide : (0 : Fin 2) < 1)
        fin_cases i <;> fin_cases j <;> simp [h10]
      map_mul' := fun A B ↦ Subtype.ext <| by
        ext i j
        have hA10 : (A.unop : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
          A.unop.2 (by decide : (0 : Fin 2) < 1)
        have hB10 : (B.unop : _root_.Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
          B.unop.2 (by decide : (0 : Fin 2) < 1)
        fin_cases i <;> fin_cases j <;>
          simp [Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two, hA10, hB10, add_comm,
            mul_comm]
      map_add' := fun A B ↦ Subtype.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp }
  rw [_root_.Ring.isRightQuasiDuo_iff]
  exact
    (σ.isLeftQuasiDuo_iff.mpr isLeftQuasiDuo_blockTriangular_fin_two_rat).isTwoSided_of_isMaximal

/-- The `2 × 2` rational upper-triangular matrix ring `U_2(ℚ)` is not abelian (`E_{1,1}` is not
central). -/
theorem not_isIdempotentCentral_blockTriangular_fin_two_rat :
    ¬ _root_.Ring.IsIdempotentCentral
      (_root_.Matrix.blockTriangularSubalgebra ℤ ℚ (id : Fin 2 → Fin 2)) := by
  intro hab
  let E₁₁ : U₂ℚ := ⟨_root_.Matrix.single 0 0 1, _root_.Matrix.blockTriangular_single (by decide) 1⟩
  let E₁₂ : U₂ℚ := ⟨_root_.Matrix.single 0 1 1, _root_.Matrix.blockTriangular_single (by decide) 1⟩
  have hE11 : IsIdempotentElem E₁₁ := Subtype.ext (by simp [E₁₁, Subalgebra.coe_mul])
  have h01 := congrFun (congrFun (congrArg Subtype.val
    (hab.commute_of_isIdempotentElem hE11 E₁₂).eq) 0) 1
  simp [E₁₁, E₁₂, Subalgebra.coe_mul, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- The full `2 × 2` rational matrix ring `Matrix (Fin 2) (Fin 2) ℚ` is vacuously MELT (being
semisimple). -/
theorem isMELT_matrix_fin_two_rat : IsMELT (_root_.Matrix (Fin 2) (Fin 2) ℚ) :=
  isMELT_of_isSemisimpleRing _

/-- `Matrix (Fin 2) (Fin 2) ℚ` is not left min-abel, witnessed by `E_{1,1}`. -/
theorem not_isLeftMinAbel_matrix_fin_two_rat :
    ¬ IsLeftMinAbel (_root_.Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hmin
  let E₁₁ : _root_.Matrix (Fin 2) (Fin 2) ℚ := _root_.Matrix.single 0 0 1
  have hminE : IsLeftMinimalIdempotent E₁₁ := by
    refine ⟨_root_.Matrix.isIdempotentElem_single_one 0,
      isAtom_iff_le_of_ge.mpr ⟨fun hbot ↦ ?_, ?_⟩⟩
    · have hE0 : E₁₁ = 0 := Submodule.span_singleton_eq_bot.mp hbot
      have h0 : E₁₁ 0 0 = 0 := congrFun (congrFun hE0 0) 0
      simp [E₁₁] at h0
    · intro J hJbot hJle
      obtain ⟨A, hAJ, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJbot
      have hAE : A * E₁₁ = A :=
        (TauCeti.mem_span_singleton_iff_mul_eq_self
          (_root_.Matrix.isIdempotentElem_single_one 0)).mp (hJle hAJ)
      have hA01 : A 0 1 = 0 := by
        simpa [E₁₁, _root_.Matrix.mul_apply, Fin.sum_univ_two] using
          (congrFun (congrFun hAE 0) 1).symm
      have hA11 : A 1 1 = 0 := by
        simpa [E₁₁, _root_.Matrix.mul_apply, Fin.sum_univ_two] using
          (congrFun (congrFun hAE 1) 1).symm
      have hEmem : E₁₁ ∈ J := by
        by_cases h00 : A 0 0 = 0
        · have h10 : A 1 0 ≠ 0 := fun h10 ↦ hA0 <| by
            ext i j; fin_cases i <;> fin_cases j <;> simp [h00, hA01, h10, hA11]
          have hmul : _root_.Matrix.single 0 1 (A 1 0)⁻¹ * A = E₁₁ := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [E₁₁, _root_.Matrix.mul_apply, Fin.sum_univ_two, h00, hA01, h10, hA11]
          exact hmul ▸ J.mul_mem_left _ hAJ
        · have hmul : _root_.Matrix.single 0 0 (A 0 0)⁻¹ * A = E₁₁ := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [E₁₁, _root_.Matrix.mul_apply, Fin.sum_univ_two, h00, hA01, hA11]
          exact hmul ▸ J.mul_mem_left _ hAJ
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hEmem)
  have h10 := congrFun (congrFun (hmin.isLeftSemicentralElem hminE
    (_root_.Matrix.single 1 0 1)) 1) 0
  simp [E₁₁, _root_.Matrix.mul_apply, Fin.sum_univ_two] at h10

/-- `Matrix (Fin 2) (Fin 2) ℚ` is not left quasi-duo. -/
theorem not_isLeftQuasiDuo_matrix_fin_two_rat :
    ¬ _root_.Ring.IsLeftQuasiDuo (_root_.Matrix (Fin 2) (Fin 2) ℚ) :=
  fun _ ↦ not_isLeftMinAbel_matrix_fin_two_rat inferInstance

/-- The Lipschitz integer quaternion ring `Quaternion ℤ` is left min-abel (being an abelian
domain). -/
theorem isLeftMinAbel_quaternion_int : IsLeftMinAbel (Quaternion ℤ) := by
  have hab : _root_.Ring.IsIdempotentCentral (Quaternion ℤ) :=
    ⟨fun {e} he ↦ (_root_.IsIdempotentElem.iff_eq_zero_or_one.mp he).elim
      (fun h ↦ h ▸ Subsemiring.zero_mem _) (fun h ↦ h ▸ Subsemiring.one_mem _)⟩
  exact inferInstance

private def quatIntToZMod3 : Quaternion ℤ →+* Quaternion (ZMod 3) where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

private theorem quatIntToZMod3_surjective : Function.Surjective quatIntToZMod3 := fun q ↦ by
  refine ⟨⟨q.re.val, q.imI.val, q.imJ.val, q.imK.val⟩, ?_⟩; ext <;> simp [quatIntToZMod3]

/-- The Lipschitz integer quaternion ring `Quaternion ℤ` is not MELT, witnessed by the essential
maximal left ideal `{q | quatIntToZMod3 q * (1 - i - j) = 0}`. -/
theorem not_isMELT_quaternion_int : ¬ IsMELT (Quaternion ℤ) := by
  intro hmelt
  let v : Quaternion (ZMod 3) := ⟨1, -1, -1, 0⟩
  let M₀ : Ideal (Quaternion (ZMod 3)) :=
    { carrier := {x | x * v = 0}
      zero_mem' := zero_mul v
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq, add_mul] at hx hy ⊢; rw [hx, hy, add_zero]
      smul_mem' := fun r {x} hx ↦ by
        simp only [smul_eq_mul, Set.mem_ofPred_eq, mul_assoc] at hx ⊢; rw [hx, mul_zero] }
  have hM₀_max : M₀.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ one_ne_zero (α := ZMod 3) (congrArg QuaternionAlgebra.re
      (by simpa [M₀] using h1 : v = 0)), fun J a hJ hanot haJ ↦ ?_⟩
    have ha_mul : a * v = ⟨a.re - a.imJ + a.imK, a.imI - a.imJ - a.imK, 0, 0⟩ * v := by
      ext <;> simp [v] <;> ring_nf <;> simp only [show (2 : ZMod 3) = -1 from rfl] <;> ring
    let c₁ : ZMod 3 := a.re - a.imJ + a.imK
    let c₂ : ZMod 3 := a.imI - a.imJ - a.imK
    have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra hboth; push Not at hboth; apply hanot
      change a * v = 0; rw [ha_mul]
      have h0 : (⟨c₁, c₂, 0, 0⟩ : Quaternion (ZMod 3)) = 0 := by
        ext <;> simp [hboth.1, hboth.2]
      change (⟨c₁, c₂, 0, 0⟩ : Quaternion (ZMod 3)) * v = 0; rw [h0, zero_mul]
    have hd : (c₁ * c₁ + c₂ * c₂) * (c₁ * c₁ + c₂ * c₂) = 1 := by
      have hz : ∀ x y : ZMod 3, (x ≠ 0 ∨ y ≠ 0) → (x * x + y * y) * (x * x + y * y) = 1 := by
        decide
      exact hz c₁ c₂ hc_ne
    let d : ZMod 3 := c₁ * c₁ + c₂ * c₂
    let u : Quaternion (ZMod 3) := ⟨d * c₁, -(d * c₂), 0, 0⟩
    have huc : u * ⟨c₁, c₂, 0, 0⟩ = 1 := by
      ext
      · calc (u * ⟨c₁, c₂, 0, 0⟩).re = d * (c₁ * c₁ + c₂ * c₂) := by simp [u]; ring
          _ = 1 := hd
      · simp [u]; ring
      · simp [u]
      · simp [u]
    have hdiff_mem : u * a - 1 ∈ M₀ := by
      change (u * a - 1) * v = 0
      rw [sub_mul, one_mul, mul_assoc, ha_mul, ← mul_assoc u, huc, one_mul, sub_self]
    simpa using J.sub_mem (J.mul_mem_left u haJ) (hJ hdiff_mem)
  let M : Ideal (Quaternion ℤ) := M₀.comap quatIntToZMod3
  have hM_max : M.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective quatIntToZMod3 quatIntToZMod3_surjective
  have hM_ess : TauCeti.IsEssential M := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]; intro x hx; refine ⟨3, ?_, ?_⟩
    · change quatIntToZMod3 (3 * x) * v = 0
      have h3 : quatIntToZMod3 3 = 0 := by ext <;> decide
      rw [map_mul, h3, zero_mul, zero_mul]
    · simp only [smul_eq_mul]
      exact mul_ne_zero (fun h3 ↦ (by decide : (3 : ℤ) ≠ 0) (congrArg QuaternionAlgebra.re h3)) hx
  have hM_two : M.IsTwoSided := hmelt.isTwoSided hM_max hM_ess
  let q : Quaternion ℤ := ⟨1, 1, 1, 0⟩
  let i : Quaternion ℤ := ⟨0, 1, 0, 0⟩
  have hqM : q ∈ M := by change quatIntToZMod3 q * v = 0; ext <;> decide
  have hqiM : q * i ∈ M := @Ideal.IsTwoSided.mul_mem_of_left _ _ _ hM_two q i hqM
  have him : (quatIntToZMod3 (q * i) * v).imI = 0 := by
    rw [show quatIntToZMod3 (q * i) * v = 0 from hqiM]; rfl
  simp [q, i, v, quatIntToZMod3] at him

/-- The Lipschitz integer quaternion ring `Quaternion ℤ` is not left quasi-duo. -/
theorem not_isLeftQuasiDuo_quaternion_int : ¬ _root_.Ring.IsLeftQuasiDuo (Quaternion ℤ) :=
  fun _ ↦ not_isMELT_quaternion_int inferInstance

end Witnesses
end PaperLib.Ring
end
