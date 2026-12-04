module

public import PaperLib.RingTheory.Localization.Amalgamation.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.LocalRing.Pullback

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Ideal
import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism

/-!
# Pullback Characterizations of Amalgamations and Bi-Amalgamations

This module establishes the quotient and pullback theory for general ring-theoretic amalgamations
and bi-amalgamations along two-sided ideals
(`PaperLib.RingTheory.Localization.Amalgamation.Defs`), over arbitrary associative unital rings
`A`, `B`, and `C`:

1. **Quotient structure on `amalgamatedRange f J`**: the well-defined surjective homomorphism
   `PaperLib.RingHom.amalgamatedRangeQuotientHom` from `amalgamatedRange f J` to
   `A ⧸ J.comap f.toNonUnitalRingHom` sending `f a + j` to `a + J.comap f`, its kernel
   `PaperLib.RingHom.ker_amalgamatedRangeQuotientHom` identifying with `amalgamatedRangeIdeal f J`,
   and the induced First Isomorphism equivalence `PaperLib.RingHom.amalgamatedRangeQuotientEquiv`.
2. **Pullback characterizations of `twoSidedAmalgamation f J`**: equality and ring isomorphism
   `PaperLib.RingHom.twoSidedAmalgamationPullbackEquiv` with the pullback of
   `(mkRingHom J).comp f` and `mkRingHom J` over `B ⧸ J`, the second pullback isomorphism
   `PaperLib.RingHom.twoSidedAmalgamationRangePullbackEquiv` over `A ⧸ J.comap f`, and the
   corresponding universal property `PaperLib.RingHom.twoSidedAmalgamation_universal`.
3. **Pullback and universal property of `biAmalgamation f g J J'`**: under
   `hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`, the canonical ring
   isomorphism `PaperLib.RingHom.biAmalgamationPullbackEquiv` identifying
   `biAmalgamation f g J J'` with `(amalgamatedRangeQuotientHom f J).pullback` of the
   quotient-aligned map
   `(TwoSidedIdeal.quotEquivOfEq hI.symm).toRingHom.comp (amalgamatedRangeQuotientHom g J')`,
   together with `PaperLib.RingHom.biAmalgamationLift` and
   `PaperLib.RingHom.biAmalgamation_universal`.
4. **Noncommutative matrix and upper-triangular witnesses**: concrete positive and sharpness
   witnesses over `ZMod 2`, `Matrix (Fin 2) (Fin 2) (ZMod 2)`, `2 × 2` upper-triangular matrices
   over `ZMod 2`, and `Matrix (Fin 2) (Fin 2) (ZMod 4)`.

## Main definitions

* `PaperLib.RingHom.amalgamatedRangeQuotientHom`,
  `PaperLib.RingHom.amalgamatedRangeQuotientEquiv`.
* `PaperLib.RingHom.twoSidedAmalgamationPullbackEquiv`,
  `PaperLib.RingHom.twoSidedAmalgamationLift`,
  `PaperLib.RingHom.twoSidedAmalgamationRangePullbackEquiv`.
* `PaperLib.RingHom.biAmalgamationPullbackEquiv`, `PaperLib.RingHom.biAmalgamationLift`.
* `PaperLib.RingHom.upperTriangularTwoZMod2`, `PaperLib.RingHom.upperTriZMod2RowZeroIdeal`,
  `PaperLib.RingHom.upperTriZMod2ColOneIdeal`, `PaperLib.RingHom.scalarMatrixZMod2`,
  `PaperLib.RingHom.scalarUpperTriZMod2`, `PaperLib.RingHom.modTwoMatrixIdeal`,
  `PaperLib.RingHom.modTwoMatrixMap`.

## Main results

* `PaperLib.RingHom.amalgamatedRangeQuotientHom_surjective`,
  `PaperLib.RingHom.ker_amalgamatedRangeQuotientHom`.
* `PaperLib.RingHom.twoSidedAmalgamation_eq_pullback`,
  `PaperLib.RingHom.twoSidedAmalgamation_universal`,
  `PaperLib.RingHom.twoSidedAmalgamation_comm_sq`.
* `PaperLib.RingHom.biAmalgamation_comm_sq`, `PaperLib.RingHom.biAmalgamation_universal`.
* `PaperLib.RingHom.not_comm_amalgamation_scalarUpperTriZMod2_rowZero`,
  `PaperLib.RingHom.not_comm_biAmalgamation_matrixZMod2_upperTriZMod2`,
  `PaperLib.RingHom.not_comm_biAmalgamation_scalarUpperTriZMod2`,
  `PaperLib.RingHom.not_comm_biAmalgamation_modTwoMatrix`,
  `PaperLib.RingHom.ker_biAmalgamationFst_ne_zeroProd_when_comap_ne`.

## References

* Marco D'Anna, Carmelo Antonio Finocchiaro, and Marco Fontana, *Amalgamated algebras along an
  ideal*, in *Commutative Algebra and its Applications*, De Gruyter, 2009, pp. 155–172.
  DOI: `10.1515/9783110213188.155`.
* Samir Kabbaj, Khalid Louartiti, and Mohammed Tamekkante, *Bi-amalgamated algebras along ideals*,
  Journal of Commutative Algebra **9** (2017), no. 1, 65–87.
  DOI: `10.1216/jca-2017-9-1-65`.
-/

public section

namespace PaperLib.RingHom

/-! ### 1. Quotient homomorphism on the amalgamated range -/

section AmalgamatedRangeQuotient

variable {A B : Type*} [Ring A] [Ring B]

private lemma amalgamatedRangeQuotient_wellDef (f : A →+* B) (J : TwoSidedIdeal B)
    {a₁ a₂ : A} {j₁ j₂ : B} (hj₁ : j₁ ∈ J) (hj₂ : j₂ ∈ J) (heq : f a₁ + j₁ = f a₂ + j₂) :
    TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) a₁ =
      TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) a₂ := by
  rw [TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq,
    TwoSidedIdeal.mem_comap]
  change f (a₁ - a₂) ∈ J
  rw [map_sub, sub_eq_sub_iff_add_eq_add.mpr (heq.trans (add_comm _ _))]
  exact J.sub_mem hj₂ hj₁

/-- Canonical ring homomorphism `amalgamatedRange f J →+* A ⧸ J.comap f.toNonUnitalRingHom`
sending `f a + j` (`j ∈ J`) to the coset of `a`. -/
noncomputable def amalgamatedRangeQuotientHom (f : A →+* B) (J : TwoSidedIdeal B) :
    amalgamatedRange f J →+* A ⧸ J.comap f.toNonUnitalRingHom where
  toFun x :=
    TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom)
      (Classical.choose ((mem_amalgamatedRange f J).mp x.2))
  map_one' := by
    obtain ⟨j, hj, h⟩ := Classical.choose_spec ((mem_amalgamatedRange f J).mp
      (1 : amalgamatedRange f J).2)
    rw [← map_one (TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom))]
    exact amalgamatedRangeQuotient_wellDef f J hj J.zero_mem
      (by rw [h, Subring.coe_one, map_one, add_zero])
  map_mul' x y := by
    let ax := Classical.choose ((mem_amalgamatedRange f J).mp x.2)
    let ay := Classical.choose ((mem_amalgamatedRange f J).mp y.2)
    let axy := Classical.choose ((mem_amalgamatedRange f J).mp (x * y).2)
    obtain ⟨jx, hjx, hx⟩ := Classical.choose_spec ((mem_amalgamatedRange f J).mp x.2)
    obtain ⟨jy, hjy, hy⟩ := Classical.choose_spec ((mem_amalgamatedRange f J).mp y.2)
    obtain ⟨jxy, hjxy, hxy⟩ := Classical.choose_spec ((mem_amalgamatedRange f J).mp (x * y).2)
    change TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) axy =
      TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) ax *
        TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) ay
    rw [← map_mul]
    refine amalgamatedRangeQuotient_wellDef f J (a₂ := ax * ay)
      (j₂ := f ax * jy + jx * f ay + jx * jy) hjxy
      (J.add_mem (J.add_mem (J.mul_mem_left _ _ hjy) (J.mul_mem_right _ _ hjx))
        (J.mul_mem_left _ _ hjy)) ?_
    have hx' : (x : B) = f ax + jx := hx.symm
    have hy' : (y : B) = f ay + jy := hy.symm
    rw [hxy, Subring.coe_mul, hx', hy', map_mul, add_mul, mul_add, mul_add, add_assoc,
      ← add_assoc (f ax * jy)]
  map_zero' := by
    obtain ⟨j, hj, h⟩ := Classical.choose_spec ((mem_amalgamatedRange f J).mp
      (0 : amalgamatedRange f J).2)
    rw [← map_zero (TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom))]
    exact amalgamatedRangeQuotient_wellDef f J hj J.zero_mem
      (by rw [h, Subring.coe_zero, map_zero, add_zero])
  map_add' x y := by
    let ax := Classical.choose ((mem_amalgamatedRange f J).mp x.2)
    let ay := Classical.choose ((mem_amalgamatedRange f J).mp y.2)
    let axy := Classical.choose ((mem_amalgamatedRange f J).mp (x + y).2)
    obtain ⟨jx, hjx, hx⟩ := Classical.choose_spec ((mem_amalgamatedRange f J).mp x.2)
    obtain ⟨jy, hjy, hy⟩ := Classical.choose_spec ((mem_amalgamatedRange f J).mp y.2)
    obtain ⟨jxy, hjxy, hxy⟩ := Classical.choose_spec ((mem_amalgamatedRange f J).mp (x + y).2)
    change TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) axy =
      TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) ax +
        TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) ay
    rw [← map_add]
    refine amalgamatedRangeQuotient_wellDef f J (a₂ := ax + ay) (j₂ := jx + jy)
      hjxy (J.add_mem hjx hjy) ?_
    have hx' : (x : B) = f ax + jx := hx.symm
    have hy' : (y : B) = f ay + jy := hy.symm
    rw [hxy, Subring.coe_add, hx', hy', map_add]
    exact add_add_add_comm _ _ _ _

/-- Evaluating `amalgamatedRangeQuotientHom f J` on any representation `f a + j = x.1` returns
the coset of `a` modulo `J.comap f.toNonUnitalRingHom`. -/
theorem amalgamatedRangeQuotientHom_mk (f : A →+* B) (J : TwoSidedIdeal B)
    (x : amalgamatedRange f J) {a : A} {j : B} (hj : j ∈ J) (h : f a + j = x.1) :
    amalgamatedRangeQuotientHom f J x =
      TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) a := by
  obtain ⟨j₀, hj₀, h₀⟩ := Classical.choose_spec ((mem_amalgamatedRange f J).mp x.2)
  exact amalgamatedRangeQuotient_wellDef f J hj₀ hj (h₀.trans h.symm)

/-- Simplification of `amalgamatedRangeQuotientHom f J` on `⟨f a + j, ...⟩`. -/
@[simp, grind =]
theorem amalgamatedRangeQuotientHom_apply (f : A →+* B) (J : TwoSidedIdeal B)
    (a : A) {j : B} (hj : j ∈ J) :
    amalgamatedRangeQuotientHom f J ⟨f a + j, (mem_amalgamatedRange f J).mpr ⟨a, j, hj, rfl⟩⟩ =
      TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) a :=
  amalgamatedRangeQuotientHom_mk f J _ hj rfl

/-- Evaluating `amalgamatedRangeQuotientHom f J` on `amalgamatedRangeLift f J a` yields the
coset of `a`. -/
@[simp]
theorem amalgamatedRangeQuotientHom_amalgamatedRangeLift (f : A →+* B) (J : TwoSidedIdeal B)
    (a : A) :
    amalgamatedRangeQuotientHom f J (amalgamatedRangeLift f J a) =
      TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) a :=
  amalgamatedRangeQuotientHom_mk f J _ J.zero_mem (by simp)

/-- Composing `amalgamatedRangeQuotientHom f J` with `amalgamatedRangeLift f J` yields the
canonical quotient homomorphism `A →+* A ⧸ J.comap f.toNonUnitalRingHom`. -/
@[simp]
theorem amalgamatedRangeQuotientHom_comp_amalgamatedRangeLift (f : A →+* B) (J : TwoSidedIdeal B) :
    (amalgamatedRangeQuotientHom f J).comp (amalgamatedRangeLift f J) =
      TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom) := by
  ext a
  simp

/-- The quotient homomorphism `amalgamatedRangeQuotientHom f J` is surjective. -/
theorem amalgamatedRangeQuotientHom_surjective (f : A →+* B) (J : TwoSidedIdeal B) :
    Function.Surjective (amalgamatedRangeQuotientHom f J) := by
  intro q
  obtain ⟨a, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective (J.comap f.toNonUnitalRingHom) q
  exact ⟨amalgamatedRangeLift f J a, by simp⟩

/-- The two-sided kernel of `amalgamatedRangeQuotientHom f J` equals `amalgamatedRangeIdeal f J`.
-/
@[simp]
theorem ker_amalgamatedRangeQuotientHom (f : A →+* B) (J : TwoSidedIdeal B) :
    TwoSidedIdeal.ker (amalgamatedRangeQuotientHom f J) = amalgamatedRangeIdeal f J := by
  ext x
  obtain ⟨a, j, hj, h⟩ := (mem_amalgamatedRange f J).mp x.2
  rw [TwoSidedIdeal.mem_ker, amalgamatedRangeQuotientHom_mk f J x hj h,
    TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
    TwoSidedIdeal.mem_comap, mem_amalgamatedRangeIdeal f J]
  change f a ∈ J ↔ (x : B) ∈ J
  rw [← h]
  exact ⟨fun hfa ↦ J.add_mem hfa hj, fun hsum ↦ by
    have hsub : f a + j - j ∈ J := J.sub_mem hsum hj
    rwa [add_sub_cancel_right] at hsub⟩

/-- First Isomorphism equivalence `(f(A) + J) ⧸ J ≃+* A ⧸ J.comap f.toNonUnitalRingHom`. -/
noncomputable def amalgamatedRangeQuotientEquiv (f : A →+* B) (J : TwoSidedIdeal B) :
    amalgamatedRange f J ⧸ amalgamatedRangeIdeal f J ≃+* A ⧸ J.comap f.toNonUnitalRingHom :=
  (TwoSidedIdeal.quotEquivOfEq (by
    rw [← ker_amalgamatedRangeQuotientHom f J]
    ext x
    rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker]
    rfl)).trans
    (TwoSidedIdeal.quotientKerEquivOfSurjective
      (amalgamatedRangeQuotientHom f J).toNonUnitalRingHom
      (amalgamatedRangeQuotientHom_surjective f J))

/-- Evaluating `amalgamatedRangeQuotientEquiv f J` on a coset of `x` yields
`amalgamatedRangeQuotientHom f J x`. -/
@[simp, grind =]
theorem amalgamatedRangeQuotientEquiv_mk (f : A →+* B) (J : TwoSidedIdeal B)
    (x : amalgamatedRange f J) :
    amalgamatedRangeQuotientEquiv f J (TwoSidedIdeal.Quotient.mk (amalgamatedRangeIdeal f J) x) =
      amalgamatedRangeQuotientHom f J x := by
  rw [amalgamatedRangeQuotientEquiv, RingEquiv.trans_apply, TwoSidedIdeal.quotEquivOfEq_mk,
    TwoSidedIdeal.quotientKerEquivOfSurjective_mk]
  rfl

/-- Evaluating `(amalgamatedRangeQuotientEquiv f J).symm` on the coset of `a` yields the coset
of `amalgamatedRangeLift f J a`. -/
@[simp, grind =]
theorem amalgamatedRangeQuotientEquiv_symm_mk (f : A →+* B) (J : TwoSidedIdeal B) (a : A) :
    (amalgamatedRangeQuotientEquiv f J).symm
        (TwoSidedIdeal.Quotient.mk (J.comap f.toNonUnitalRingHom) a) =
      TwoSidedIdeal.Quotient.mk (amalgamatedRangeIdeal f J) (amalgamatedRangeLift f J a) := by
  apply (amalgamatedRangeQuotientEquiv f J).injective
  simp

end AmalgamatedRangeQuotient

/-! ### 2. Pullback characterizations of `twoSidedAmalgamation f J` -/

section AmalgamationPullback

variable {A B : Type*} [Ring A] [Ring B]

/-- As subrings of `A × B`, `twoSidedAmalgamation f J` equals the pullback of
`(TwoSidedIdeal.Quotient.mkRingHom J).comp f` and `TwoSidedIdeal.Quotient.mkRingHom J`. -/
theorem twoSidedAmalgamation_eq_pullback (f : A →+* B) (J : TwoSidedIdeal B) :
    twoSidedAmalgamation f J =
      ((TwoSidedIdeal.Quotient.mkRingHom J).comp f).pullback
        (TwoSidedIdeal.Quotient.mkRingHom J) := by
  ext p
  rw [mem_twoSidedAmalgamation_iff_sub_mem f J, _root_.RingHom.mem_eqLocus]
  simp only [_root_.RingHom.comp_apply, _root_.RingHom.coe_fst, _root_.RingHom.coe_snd,
    TwoSidedIdeal.Quotient.coe_mkRingHom]
  rw [TwoSidedIdeal.Quotient.eq, ← neg_mem_iff, neg_sub]

/-- Ring equivalence identifying `twoSidedAmalgamation f J` with the pullback
`((TwoSidedIdeal.Quotient.mkRingHom J).comp f).pullback (TwoSidedIdeal.Quotient.mkRingHom J)`.
-/
def twoSidedAmalgamationPullbackEquiv (f : A →+* B) (J : TwoSidedIdeal B) :
    twoSidedAmalgamation f J ≃+*
      ((TwoSidedIdeal.Quotient.mkRingHom J).comp f).pullback
        (TwoSidedIdeal.Quotient.mkRingHom J) :=
  RingEquiv.subringCongr (twoSidedAmalgamation_eq_pullback f J)

/-- Coercion to `A × B` of `twoSidedAmalgamationPullbackEquiv f J x`. -/
@[simp, grind =]
theorem coe_twoSidedAmalgamationPullbackEquiv (f : A →+* B) (J : TwoSidedIdeal B)
    (x : twoSidedAmalgamation f J) :
    (twoSidedAmalgamationPullbackEquiv f J x : A × B) = x := by rfl

/-- Coercion to `A × B` of `(twoSidedAmalgamationPullbackEquiv f J).symm y`. -/
@[simp, grind =]
theorem coe_twoSidedAmalgamationPullbackEquiv_symm (f : A →+* B) (J : TwoSidedIdeal B)
    (y : ((TwoSidedIdeal.Quotient.mkRingHom J).comp f).pullback
      (TwoSidedIdeal.Quotient.mkRingHom J)) :
    ((twoSidedAmalgamationPullbackEquiv f J).symm y : A × B) = y := by rfl

/-- Canonical universal lift into `twoSidedAmalgamation f J` from compatible homomorphisms
`φ₁ : X →+* A` and `φ₂ : X →+* B`. -/
def twoSidedAmalgamationLift (f : A →+* B) (J : TwoSidedIdeal B) {X : Type*} [Ring X]
    (φ₁ : X →+* A) (φ₂ : X →+* B)
    (hcomm : (TwoSidedIdeal.Quotient.mkRingHom J).comp (f.comp φ₁) =
      (TwoSidedIdeal.Quotient.mkRingHom J).comp φ₂) :
    X →+* twoSidedAmalgamation f J :=
  (φ₁.prod φ₂).codRestrict (twoSidedAmalgamation f J) fun x ↦ by
    rw [mem_twoSidedAmalgamation_iff_sub_mem f J]
    have hx := _root_.RingHom.congr_fun hcomm x
    simp only [_root_.RingHom.comp_apply, TwoSidedIdeal.Quotient.coe_mkRingHom] at hx
    exact TwoSidedIdeal.Quotient.eq.mp hx.symm

/-- Coercion to `A × B` of `twoSidedAmalgamationLift f J φ₁ φ₂ hcomm x`. -/
@[simp, grind =]
theorem coe_twoSidedAmalgamationLift (f : A →+* B) (J : TwoSidedIdeal B) {X : Type*} [Ring X]
    (φ₁ : X →+* A) (φ₂ : X →+* B)
    (hcomm : (TwoSidedIdeal.Quotient.mkRingHom J).comp (f.comp φ₁) =
      (TwoSidedIdeal.Quotient.mkRingHom J).comp φ₂) (x : X) :
    (twoSidedAmalgamationLift f J φ₁ φ₂ hcomm x : A × B) = (φ₁ x, φ₂ x) := by rfl

/-- Universal pullback property of `twoSidedAmalgamation f J` relative to `A` and `B` over
`B ⧸ J`. -/
theorem twoSidedAmalgamation_universal (f : A →+* B) (J : TwoSidedIdeal B) {X : Type*} [Ring X]
    (φ₁ : X →+* A) (φ₂ : X →+* B)
    (hcomm : (TwoSidedIdeal.Quotient.mkRingHom J).comp (f.comp φ₁) =
      (TwoSidedIdeal.Quotient.mkRingHom J).comp φ₂) :
    ∃! θ : X →+* twoSidedAmalgamation f J,
      (twoSidedAmalgamationFst f J).comp θ = φ₁ ∧
      ((_root_.RingHom.snd A B).comp (twoSidedAmalgamation f J).subtype).comp θ = φ₂ := by
  refine ⟨twoSidedAmalgamationLift f J φ₁ φ₂ hcomm, ⟨by ext x; simp, by ext x; simp⟩, ?_⟩
  intro θ ⟨h₁, h₂⟩
  ext x
  · simpa [twoSidedAmalgamationFst_apply] using _root_.RingHom.congr_fun h₁ x
  · exact (_root_.RingHom.congr_fun h₂ x)

/-- Commutativity of the pullback square connecting `A`, `amalgamatedRange f J`, and
`A ⧸ J.comap f.toNonUnitalRingHom`. -/
theorem twoSidedAmalgamation_comm_sq (f : A →+* B) (J : TwoSidedIdeal B) :
    (TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom)).comp
        (twoSidedAmalgamationFst f J) =
      (amalgamatedRangeQuotientHom f J).comp (twoSidedAmalgamationSnd f J) := by
  ext x
  simp only [_root_.RingHom.comp_apply, twoSidedAmalgamationFst_apply]
  have hx : f x.1.1 + (x.1.2 - f x.1.1) = (twoSidedAmalgamationSnd f J x : B) := by
    rw [coe_twoSidedAmalgamationSnd]
    abel
  have hsub : x.1.2 - f x.1.1 ∈ J := (mem_twoSidedAmalgamation_iff_sub_mem f J).mp x.2
  exact (amalgamatedRangeQuotientHom_mk f J (twoSidedAmalgamationSnd f J x) hsub hx).symm

/-- Second pullback characterization identifying `twoSidedAmalgamation f J` with the pullback of
`TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom)` and
`amalgamatedRangeQuotientHom f J`. -/
noncomputable def twoSidedAmalgamationRangePullbackEquiv (f : A →+* B) (J : TwoSidedIdeal B) :
    twoSidedAmalgamation f J ≃+*
      (TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom)).pullback
        (amalgamatedRangeQuotientHom f J) where
  toFun x := ⟨(twoSidedAmalgamationFst f J x, twoSidedAmalgamationSnd f J x), by
    rw [_root_.RingHom.mem_eqLocus, _root_.RingHom.comp_apply, _root_.RingHom.comp_apply,
      _root_.RingHom.coe_fst, _root_.RingHom.coe_snd]
    exact _root_.RingHom.congr_fun (twoSidedAmalgamation_comm_sq f J) x⟩
  invFun y :=
    ⟨(y.1.1, (y.1.2 : B)), by
      rw [mem_twoSidedAmalgamation_iff_sub_mem f J]
      have hy := _root_.RingHom.mem_eqLocus.mp y.2
      simp only [_root_.RingHom.comp_apply, _root_.RingHom.coe_fst, _root_.RingHom.coe_snd] at hy
      obtain ⟨a, j, hj, ha⟩ := (mem_amalgamatedRange f J).mp y.1.2.2
      rw [amalgamatedRangeQuotientHom_mk f J y.1.2 hj ha] at hy
      simp only [TwoSidedIdeal.Quotient.coe_mkRingHom] at hy
      rw [TwoSidedIdeal.Quotient.eq, TwoSidedIdeal.mem_comap] at hy
      change f (y.1.1 - a) ∈ J at hy
      rw [map_sub] at hy
      have hdiff : (y.1.2 : B) - f y.1.1 = j - (f y.1.1 - f a) := by
        rw [← ha]
        abel
      rw [hdiff]
      exact J.sub_mem hj hy⟩
  left_inv x := Subtype.ext (Prod.ext (twoSidedAmalgamationFst_apply f J x)
    (coe_twoSidedAmalgamationSnd f J x))
  right_inv _ := Subtype.ext (Prod.ext (twoSidedAmalgamationFst_apply f J _)
    (Subtype.ext (coe_twoSidedAmalgamationSnd f J _)))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul _ x y) (map_mul _ x y))
  map_add' x y := Subtype.ext (Prod.ext (map_add _ x y) (map_add _ x y))

/-- Evaluating `twoSidedAmalgamationRangePullbackEquiv f J x` yields
`(twoSidedAmalgamationFst f J x, twoSidedAmalgamationSnd f J x)`. -/
@[simp, grind =]
theorem coe_twoSidedAmalgamationRangePullbackEquiv (f : A →+* B) (J : TwoSidedIdeal B)
    (x : twoSidedAmalgamation f J) :
    (twoSidedAmalgamationRangePullbackEquiv f J x).1 =
      (twoSidedAmalgamationFst f J x, twoSidedAmalgamationSnd f J x) := by rfl

/-- Coercion to `A × B` of `(twoSidedAmalgamationRangePullbackEquiv f J).symm y`. -/
@[simp, grind =]
theorem coe_twoSidedAmalgamationRangePullbackEquiv_symm (f : A →+* B) (J : TwoSidedIdeal B)
    (y : (TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom)).pullback
      (amalgamatedRangeQuotientHom f J)) :
    ((twoSidedAmalgamationRangePullbackEquiv f J).symm y : A × B) = (y.1.1, (y.1.2 : B)) := by rfl

/-- First projection compatibility for `twoSidedAmalgamationRangePullbackEquiv f J`. -/
@[simp]
theorem pullbackFst_comp_twoSidedAmalgamationRangePullbackEquiv (f : A →+* B)
    (J : TwoSidedIdeal B) :
    (_root_.RingHom.pullbackFst
        (TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom))
        (amalgamatedRangeQuotientHom f J)).comp
      (twoSidedAmalgamationRangePullbackEquiv f J : _ →+* _) = twoSidedAmalgamationFst f J := by
  ext x
  simp

/-- Second projection compatibility for `twoSidedAmalgamationRangePullbackEquiv f J`. -/
@[simp]
theorem pullbackSnd_comp_twoSidedAmalgamationRangePullbackEquiv (f : A →+* B)
    (J : TwoSidedIdeal B) :
    (_root_.RingHom.pullbackSnd
        (TwoSidedIdeal.Quotient.mkRingHom (J.comap f.toNonUnitalRingHom))
        (amalgamatedRangeQuotientHom f J)).comp
      (twoSidedAmalgamationRangePullbackEquiv f J : _ →+* _) = twoSidedAmalgamationSnd f J := by
  ext x
  simp

end AmalgamationPullback

/-! ### 3. Pullback identification and universal property of `biAmalgamation` -/

section BiAmalgamationPullback

variable {A B C : Type*} [Ring A] [Ring B] [Ring C]

/-- Commutativity of the pullback square for `biAmalgamation f g J J'` under
`hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`. -/
theorem biAmalgamation_comm_sq (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom) :
    (amalgamatedRangeQuotientHom f J).comp (biAmalgamationFst f g J J') =
      ((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp
        (amalgamatedRangeQuotientHom g J')).comp (biAmalgamationSnd f g J J') := by
  ext x
  obtain ⟨a, j, j', hj, hj', hpair⟩ := (mem_biAmalgamation f g J J').mp x.2
  have hfst : f a + j = (biAmalgamationFst f g J J' x : B) := by
    rw [coe_biAmalgamationFst]
    exact (congrArg Prod.fst hpair).symm
  have hsnd : g a + j' = (biAmalgamationSnd f g J J' x : C) := by
    rw [coe_biAmalgamationSnd]
    exact (congrArg Prod.snd hpair).symm
  change amalgamatedRangeQuotientHom f J (biAmalgamationFst f g J J' x) =
    (TwoSidedIdeal.quotEquivOfEq hI.symm)
      (amalgamatedRangeQuotientHom g J' (biAmalgamationSnd f g J J' x))
  rw [amalgamatedRangeQuotientHom_mk f J (biAmalgamationFst f g J J' x) hj hfst,
    amalgamatedRangeQuotientHom_mk g J' (biAmalgamationSnd f g J J' x) hj' hsnd,
    TwoSidedIdeal.Quotient.coe_mkRingHom, TwoSidedIdeal.Quotient.coe_mkRingHom,
    TwoSidedIdeal.quotEquivOfEq_mk]

/-- Canonical ring isomorphism identifying `biAmalgamation f g J J'` with the pullback of
`amalgamatedRangeQuotientHom f J` and the quotient-aligned map
`((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp (amalgamatedRangeQuotientHom g J'))`
when `hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`. -/
noncomputable def biAmalgamationPullbackEquiv (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom) :
    biAmalgamation f g J J' ≃+*
      (amalgamatedRangeQuotientHom f J).pullback
        ((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp
          (amalgamatedRangeQuotientHom g J')) where
  toFun x := ⟨(biAmalgamationFst f g J J' x, biAmalgamationSnd f g J J' x), by
    rw [_root_.RingHom.mem_eqLocus, _root_.RingHom.comp_apply, _root_.RingHom.comp_apply,
      _root_.RingHom.coe_fst, _root_.RingHom.coe_snd]
    exact _root_.RingHom.congr_fun (biAmalgamation_comm_sq f g hI) x⟩
  invFun y :=
    ⟨((y.1.1 : B), (y.1.2 : C)), by
      have hy := _root_.RingHom.mem_eqLocus.mp y.2
      simp only [_root_.RingHom.comp_apply, _root_.RingHom.coe_fst, _root_.RingHom.coe_snd] at hy
      obtain ⟨a₁, j₁, hj₁, ha₁⟩ := (mem_amalgamatedRange f J).mp y.1.1.2
      obtain ⟨a₂, j₂', hj₂', ha₂⟩ := (mem_amalgamatedRange g J').mp y.1.2.2
      rw [amalgamatedRangeQuotientHom_mk f J y.1.1 hj₁ ha₁,
        amalgamatedRangeQuotientHom_mk g J' y.1.2 hj₂' ha₂] at hy
      simp only [TwoSidedIdeal.Quotient.coe_mkRingHom, RingEquiv.coe_toRingHom,
        TwoSidedIdeal.quotEquivOfEq_mk] at hy
      rw [TwoSidedIdeal.Quotient.eq, TwoSidedIdeal.mem_comap] at hy
      change f (a₁ - a₂) ∈ J at hy
      rw [map_sub] at hy
      refine (mem_biAmalgamation f g J J').mpr
        ⟨a₂, (f a₁ - f a₂) + j₁, j₂', J.add_mem hy hj₁, hj₂', Prod.ext ?_ ?_⟩
      · dsimp only
        rw [← ha₁]
        abel
      · dsimp only
        exact ha₂.symm⟩
  left_inv x := Subtype.ext (Prod.ext (coe_biAmalgamationFst f g J J' x)
    (coe_biAmalgamationSnd f g J J' x))
  right_inv _ := Subtype.ext (Prod.ext (Subtype.ext (coe_biAmalgamationFst f g J J' _))
    (Subtype.ext (coe_biAmalgamationSnd f g J J' _)))
  map_mul' x y := Subtype.ext (Prod.ext (map_mul _ x y) (map_mul _ x y))
  map_add' x y := Subtype.ext (Prod.ext (map_add _ x y) (map_add _ x y))

/-- Coordinate evaluation of `biAmalgamationPullbackEquiv f g hI`. -/
@[simp, grind =]
theorem coe_biAmalgamationPullbackEquiv (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    (x : biAmalgamation f g J J') :
    (biAmalgamationPullbackEquiv f g hI x).1 =
      (biAmalgamationFst f g J J' x, biAmalgamationSnd f g J J' x) := by rfl

/-- Coercion to `B × C` of `(biAmalgamationPullbackEquiv f g hI).symm y`. -/
@[simp, grind =]
theorem coe_biAmalgamationPullbackEquiv_symm (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    (y : (amalgamatedRangeQuotientHom f J).pullback
      ((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp
        (amalgamatedRangeQuotientHom g J'))) :
    ((biAmalgamationPullbackEquiv f g hI).symm y : B × C) = ((y.1.1 : B), (y.1.2 : C)) := by rfl

/-- First projection compatibility for `biAmalgamationPullbackEquiv`. -/
@[simp]
theorem pullbackFst_comp_biAmalgamationPullbackEquiv (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom) :
    (_root_.RingHom.pullbackFst (amalgamatedRangeQuotientHom f J)
        ((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp
          (amalgamatedRangeQuotientHom g J'))).comp
      (biAmalgamationPullbackEquiv f g hI : _ →+* _) = biAmalgamationFst f g J J' := by
  ext x
  rw [_root_.RingHom.comp_apply]
  change ((biAmalgamationPullbackEquiv f g hI x).1.1 : B) = (biAmalgamationFst f g J J' x : B)
  rw [coe_biAmalgamationPullbackEquiv]

/-- Second projection compatibility for `biAmalgamationPullbackEquiv`. -/
@[simp]
theorem pullbackSnd_comp_biAmalgamationPullbackEquiv (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom) :
    (_root_.RingHom.pullbackSnd (amalgamatedRangeQuotientHom f J)
        ((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp
          (amalgamatedRangeQuotientHom g J'))).comp
      (biAmalgamationPullbackEquiv f g hI : _ →+* _) = biAmalgamationSnd f g J J' := by
  ext x
  rw [_root_.RingHom.comp_apply]
  change ((biAmalgamationPullbackEquiv f g hI x).1.2 : C) = (biAmalgamationSnd f g J J' x : C)
  rw [coe_biAmalgamationPullbackEquiv]

/-- Canonical universal lift into `biAmalgamation f g J J'` from compatible homomorphisms
`φ₁ : X →+* amalgamatedRange f J` and `φ₂ : X →+* amalgamatedRange g J'`. -/
noncomputable def biAmalgamationLift (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    {X : Type*} [Ring X]
    (φ₁ : X →+* amalgamatedRange f J) (φ₂ : X →+* amalgamatedRange g J')
    (hcomm : (amalgamatedRangeQuotientHom f J).comp φ₁ =
      ((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp
        (amalgamatedRangeQuotientHom g J')).comp φ₂) :
    X →+* biAmalgamation f g J J' :=
  (biAmalgamationPullbackEquiv f g hI).symm.toRingHom.comp
    ((φ₁.prod φ₂).codRestrict _ fun x ↦ by
      rw [_root_.RingHom.mem_eqLocus, _root_.RingHom.comp_apply, _root_.RingHom.comp_apply,
        _root_.RingHom.coe_fst, _root_.RingHom.coe_snd]
      exact _root_.RingHom.congr_fun hcomm x)

/-- First projection of `biAmalgamationLift` recovers `φ₁`. -/
@[simp]
theorem biAmalgamationFst_comp_biAmalgamationLift (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    {X : Type*} [Ring X]
    (φ₁ : X →+* amalgamatedRange f J) (φ₂ : X →+* amalgamatedRange g J')
    (hcomm : (amalgamatedRangeQuotientHom f J).comp φ₁ =
      ((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp
        (amalgamatedRangeQuotientHom g J')).comp φ₂) :
    (biAmalgamationFst f g J J').comp (biAmalgamationLift f g hI φ₁ φ₂ hcomm) = φ₁ := by
  ext x
  rw [_root_.RingHom.comp_apply, coe_biAmalgamationFst, biAmalgamationLift,
    _root_.RingHom.comp_apply]
  change ((biAmalgamationPullbackEquiv f g hI).symm _ : B × C).1 = (φ₁ x : B)
  rw [coe_biAmalgamationPullbackEquiv_symm]
  rfl

/-- Second projection of `biAmalgamationLift` recovers `φ₂`. -/
@[simp]
theorem biAmalgamationSnd_comp_biAmalgamationLift (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    {X : Type*} [Ring X]
    (φ₁ : X →+* amalgamatedRange f J) (φ₂ : X →+* amalgamatedRange g J')
    (hcomm : (amalgamatedRangeQuotientHom f J).comp φ₁ =
      ((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp
        (amalgamatedRangeQuotientHom g J')).comp φ₂) :
    (biAmalgamationSnd f g J J').comp (biAmalgamationLift f g hI φ₁ φ₂ hcomm) = φ₂ := by
  ext x
  rw [_root_.RingHom.comp_apply, coe_biAmalgamationSnd, biAmalgamationLift,
    _root_.RingHom.comp_apply]
  change ((biAmalgamationPullbackEquiv f g hI).symm _ : B × C).2 = (φ₂ x : C)
  rw [coe_biAmalgamationPullbackEquiv_symm]
  rfl

/-- Universal pullback property of `biAmalgamation f g J J'` under
`hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom`. -/
theorem biAmalgamation_universal (f : A →+* B) (g : A →+* C)
    {J : TwoSidedIdeal B} {J' : TwoSidedIdeal C}
    (hI : J.comap f.toNonUnitalRingHom = J'.comap g.toNonUnitalRingHom)
    {X : Type*} [Ring X]
    (φ₁ : X →+* amalgamatedRange f J) (φ₂ : X →+* amalgamatedRange g J')
    (hcomm : (amalgamatedRangeQuotientHom f J).comp φ₁ =
      ((TwoSidedIdeal.quotEquivOfEq hI.symm : _ →+* _).comp
        (amalgamatedRangeQuotientHom g J')).comp φ₂) :
    ∃! θ : X →+* biAmalgamation f g J J',
      (biAmalgamationFst f g J J').comp θ = φ₁ ∧
      (biAmalgamationSnd f g J J').comp θ = φ₂ := by
  refine ⟨biAmalgamationLift f g hI φ₁ φ₂ hcomm, ⟨by simp, by simp⟩, ?_⟩
  intro θ ⟨h₁, h₂⟩
  ext x
  · rw [← coe_biAmalgamationFst f g J J', ← coe_biAmalgamationFst f g J J']
    exact (congrArg Subtype.val (_root_.RingHom.congr_fun h₁ x)).trans
      (congrArg Subtype.val (_root_.RingHom.congr_fun
        (biAmalgamationFst_comp_biAmalgamationLift f g hI φ₁ φ₂ hcomm) x)).symm
  · rw [← coe_biAmalgamationSnd f g J J', ← coe_biAmalgamationSnd f g J J']
    exact (congrArg Subtype.val (_root_.RingHom.congr_fun h₂ x)).trans
      (congrArg Subtype.val (_root_.RingHom.congr_fun
        (biAmalgamationSnd_comp_biAmalgamationLift f g hI φ₁ φ₂ hcomm) x)).symm

end BiAmalgamationPullback

/-! ### 4. Concrete noncommutative witnesses -/

section Witnesses

/-- The noncommutative ring `T_2(𝔽₂)` of `2 × 2` upper-triangular matrices over `ZMod 2`. -/
def upperTriangularTwoZMod2 : Subring (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change (A * B) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hA' : A 1 0 = 0 := hA
    have hB' : B 1 0 = 0 := hB
    rw [hA', hB', zero_mul, mul_zero, add_zero]
  one_mem' := Matrix.one_apply_ne (by decide)
  add_mem' {A B} hA hB := by
    change A 1 0 + B 1 0 = 0
    rw [hA, hB, add_zero]
  zero_mem' := rfl
  neg_mem' {A} hA := by
    change -(A 1 0) = 0
    rw [hA, neg_zero]

/-- Membership in `upperTriangularTwoZMod2` holds iff the bottom-left entry vanishes. -/
@[simp, grind =]
theorem mem_upperTriangularTwoZMod2 {M : Matrix (Fin 2) (Fin 2) (ZMod 2)} :
    M ∈ upperTriangularTwoZMod2 ↔ M 1 0 = 0 := Iff.rfl

/-- Two-sided ideal `{M ∈ T_2(𝔽₂) | M 1 1 = 0}` supported on row `0`. -/
def upperTriZMod2RowZeroIdeal : TwoSidedIdeal upperTriangularTwoZMod2 :=
  TwoSidedIdeal.mk' {M : upperTriangularTwoZMod2 | M.1 1 1 = 0}
    rfl
    (fun {A B} hA hB ↦ by change A.1 1 1 + B.1 1 1 = 0; rw [hA, hB, add_zero])
    (fun {A} hA ↦ by change -(A.1 1 1) = 0; rw [hA, neg_zero])
    (fun {R' A} hA ↦ by
      change (R'.1 * A.1) 1 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two,
        mem_upperTriangularTwoZMod2.mp R'.2, hA, zero_mul, mul_zero, add_zero])
    (fun {A R'} hA ↦ by
      change (A.1 * R'.1) 1 1 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two,
        mem_upperTriangularTwoZMod2.mp A.2, hA, zero_mul, zero_mul, add_zero])

/-- Membership in `upperTriZMod2RowZeroIdeal` holds iff the bottom-right entry vanishes. -/
@[simp, grind =]
theorem mem_upperTriZMod2RowZeroIdeal {M : upperTriangularTwoZMod2} :
    M ∈ upperTriZMod2RowZeroIdeal ↔ M.1 1 1 = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ M

/-- Two-sided ideal `{M ∈ T_2(𝔽₂) | M 0 0 = 0}` supported on column `1`. -/
def upperTriZMod2ColOneIdeal : TwoSidedIdeal upperTriangularTwoZMod2 :=
  TwoSidedIdeal.mk' {M : upperTriangularTwoZMod2 | M.1 0 0 = 0}
    rfl
    (fun {A B} hA hB ↦ by change A.1 0 0 + B.1 0 0 = 0; rw [hA, hB, add_zero])
    (fun {A} hA ↦ by change -(A.1 0 0) = 0; rw [hA, neg_zero])
    (fun {R' A} hA ↦ by
      change (R'.1 * A.1) 0 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two,
        hA, mem_upperTriangularTwoZMod2.mp A.2, mul_zero, mul_zero, add_zero])
    (fun {A R'} hA ↦ by
      change (A.1 * R'.1) 0 0 = 0
      rw [Matrix.mul_apply, Fin.sum_univ_two,
        hA, mem_upperTriangularTwoZMod2.mp R'.2, zero_mul, mul_zero, add_zero])

/-- Membership in `upperTriZMod2ColOneIdeal` holds iff the top-left entry vanishes. -/
@[simp, grind =]
theorem mem_upperTriZMod2ColOneIdeal {M : upperTriangularTwoZMod2} :
    M ∈ upperTriZMod2ColOneIdeal ↔ M.1 0 0 = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ M

/-- Scalar diagonal inclusion `ZMod 2 →+* Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
def scalarMatrixZMod2 : ZMod 2 →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  Matrix.scalar (Fin 2)

/-- Scalar diagonal inclusion `ZMod 2 →+* upperTriangularTwoZMod2`. -/
def scalarUpperTriZMod2 : ZMod 2 →+* upperTriangularTwoZMod2 :=
  scalarMatrixZMod2.codRestrict upperTriangularTwoZMod2 fun x ↦ by
    rw [mem_upperTriangularTwoZMod2]
    change Matrix.scalar (Fin 2) x 1 0 = 0
    simp

/-- Coercion to `Matrix (Fin 2) (Fin 2) (ZMod 2)` of `scalarUpperTriZMod2 x`. -/
@[simp]
theorem coe_scalarUpperTriZMod2 (x : ZMod 2) :
    (scalarUpperTriZMod2 x : Matrix (Fin 2) (Fin 2) (ZMod 2)) = Matrix.scalar (Fin 2) x := by rfl

/-- `upperTriZMod2RowZeroIdeal` is a nontrivial proper two-sided ideal of
`upperTriangularTwoZMod2`. -/
theorem upperTriZMod2RowZeroIdeal_ne_bot_and_ne_top :
    upperTriZMod2RowZeroIdeal ≠ ⊥ ∧ upperTriZMod2RowZeroIdeal ≠ ⊤ := by
  constructor
  · intro hbot
    let e₀₀ : upperTriangularTwoZMod2 :=
      ⟨Matrix.single (0 : Fin 2) 0 (1 : ZMod 2), by simp [mem_upperTriangularTwoZMod2]⟩
    have he : e₀₀ ∈ upperTriZMod2RowZeroIdeal := by simp [e₀₀]
    rw [hbot, TwoSidedIdeal.mem_bot] at he
    have h00 : (e₀₀.1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0 = 0 := congr(($he).1 0 0)
    simp [e₀₀] at h00
  · intro htop
    have h1 : (1 : upperTriangularTwoZMod2) ∈ upperTriZMod2RowZeroIdeal :=
      htop ▸ TwoSidedIdeal.mem_top _
    rw [mem_upperTriZMod2RowZeroIdeal] at h1
    simp at h1

/-- Pulling `⊥` back along `scalarMatrixZMod2` gives `⊥`. -/
@[simp]
theorem comap_bot_scalarMatrixZMod2 :
    TwoSidedIdeal.ker scalarMatrixZMod2.toNonUnitalRingHom = ⊥ := by
  refine le_bot_iff.mp fun x hx ↦ ?_
  rw [TwoSidedIdeal.mem_ker] at hx
  change Matrix.scalar (Fin 2) x = 0 at hx
  simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 0) hx

/-- Pulling `upperTriZMod2RowZeroIdeal` back along `scalarUpperTriZMod2` gives `⊥`. -/
@[simp]
theorem comap_upperTriZMod2RowZeroIdeal_scalar :
    upperTriZMod2RowZeroIdeal.comap scalarUpperTriZMod2.toNonUnitalRingHom = ⊥ := by
  refine le_bot_iff.mp fun x hx ↦ ?_
  rw [TwoSidedIdeal.mem_comap] at hx
  change scalarUpperTriZMod2 x ∈ upperTriZMod2RowZeroIdeal at hx
  simpa using hx

/-- Pulling `upperTriZMod2ColOneIdeal` back along `scalarUpperTriZMod2` gives `⊥`. -/
@[simp]
theorem comap_upperTriZMod2ColOneIdeal_scalar :
    upperTriZMod2ColOneIdeal.comap scalarUpperTriZMod2.toNonUnitalRingHom = ⊥ := by
  refine le_bot_iff.mp fun x hx ↦ ?_
  rw [TwoSidedIdeal.mem_comap] at hx
  change scalarUpperTriZMod2 x ∈ upperTriZMod2ColOneIdeal at hx
  simpa using hx

/-- The amalgamated range of `scalarUpperTriZMod2` along `upperTriZMod2RowZeroIdeal` is all of
`upperTriangularTwoZMod2`. -/
theorem amalgamatedRange_scalarUpperTriZMod2_rowZero :
    amalgamatedRange scalarUpperTriZMod2 upperTriZMod2RowZeroIdeal = ⊤ := by
  refine eq_top_iff.mpr fun M _ ↦ ?_
  let d : ZMod 2 := M.1 1 1
  refine (mem_amalgamatedRange scalarUpperTriZMod2 upperTriZMod2RowZeroIdeal).mpr
    ⟨d, M - scalarUpperTriZMod2 d, ?_, add_sub_cancel _ _⟩
  rw [mem_upperTriZMod2RowZeroIdeal]
  change M.1 1 1 - Matrix.scalar (Fin 2) (M.1 1 1) 1 1 = 0
  simp

/-- Positive noncommutative witness: the amalgamation
`twoSidedAmalgamation scalarUpperTriZMod2 upperTriZMod2RowZeroIdeal` is noncommutative (and
isomorphic to `upperTriangularTwoZMod2` via `twoSidedAmalgamationOfComapEqBotEquiv`). -/
theorem not_comm_amalgamation_scalarUpperTriZMod2_rowZero :
    ∃ x y : twoSidedAmalgamation scalarUpperTriZMod2 upperTriZMod2RowZeroIdeal,
      x * y ≠ y * x := by
  let e₀₀M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let e₀₁M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let e₀₀ : upperTriangularTwoZMod2 := ⟨e₀₀M, by simp [e₀₀M, mem_upperTriangularTwoZMod2]⟩
  let e₀₁ : upperTriangularTwoZMod2 := ⟨e₀₁M, by simp [e₀₁M, mem_upperTriangularTwoZMod2]⟩
  let x : twoSidedAmalgamation scalarUpperTriZMod2 upperTriZMod2RowZeroIdeal :=
    ⟨(0, e₀₀), (mem_twoSidedAmalgamation scalarUpperTriZMod2 _).mpr
      ⟨e₀₀, by simp [e₀₀, e₀₀M], by simp⟩⟩
  let y : twoSidedAmalgamation scalarUpperTriZMod2 upperTriZMod2RowZeroIdeal :=
    ⟨(0, e₀₁), (mem_twoSidedAmalgamation scalarUpperTriZMod2 _).mpr
      ⟨e₀₁, by simp [e₀₁, e₀₁M], by simp⟩⟩
  refine ⟨x, y, fun h ↦ ?_⟩
  have h01 : (x * y).1.2.1 0 1 = (y * x).1.2.1 0 1 := congrArg (fun z ↦ z.1.2.1 0 1) h
  change (e₀₀M * e₀₁M) 0 1 = (e₀₁M * e₀₀M) 0 1 at h01
  simp [e₀₀M, e₀₁M] at h01

/-- Positive noncommutative witness on `M₂(𝔽₂)` and `T₂(𝔽₂)`: the bi-amalgamation
`biAmalgamation scalarMatrixZMod2 scalarUpperTriZMod2 ⊥ upperTriZMod2RowZeroIdeal` satisfies
the pullback compatibility condition and is noncommutative. -/
theorem not_comm_biAmalgamation_matrixZMod2_upperTriZMod2 :
    (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2))).comap
        scalarMatrixZMod2.toNonUnitalRingHom =
      upperTriZMod2RowZeroIdeal.comap scalarUpperTriZMod2.toNonUnitalRingHom ∧
    ∃ x y : biAmalgamation scalarMatrixZMod2 scalarUpperTriZMod2
        ⊥ upperTriZMod2RowZeroIdeal, x * y ≠ y * x := by
  refine ⟨by simp, ?_⟩
  let e₀₀M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let e₀₁M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let e₀₀ : upperTriangularTwoZMod2 := ⟨e₀₀M, by simp [e₀₀M, mem_upperTriangularTwoZMod2]⟩
  let e₀₁ : upperTriangularTwoZMod2 := ⟨e₀₁M, by simp [e₀₁M, mem_upperTriangularTwoZMod2]⟩
  let x : biAmalgamation scalarMatrixZMod2 scalarUpperTriZMod2 ⊥ upperTriZMod2RowZeroIdeal :=
    ⟨(0, e₀₀), (mem_biAmalgamation _ _ _ _).mpr
      ⟨0, 0, e₀₀, rfl, by simp [e₀₀, e₀₀M], by simp⟩⟩
  let y : biAmalgamation scalarMatrixZMod2 scalarUpperTriZMod2 ⊥ upperTriZMod2RowZeroIdeal :=
    ⟨(0, e₀₁), (mem_biAmalgamation _ _ _ _).mpr
      ⟨0, 0, e₀₁, rfl, by simp [e₀₁, e₀₁M], by simp⟩⟩
  refine ⟨x, y, fun h ↦ ?_⟩
  have h01 : (x * y).1.2.1 0 1 = (y * x).1.2.1 0 1 := congrArg (fun z ↦ z.1.2.1 0 1) h
  change (e₀₀M * e₀₁M) 0 1 = (e₀₁M * e₀₀M) 0 1 at h01
  simp [e₀₀M, e₀₁M] at h01

/-- Positive noncommutative proper-subring witness on `T₂(𝔽₂)`: the bi-amalgamation along
`upperTriZMod2RowZeroIdeal` and `upperTriZMod2ColOneIdeal` is noncommutative and strictly
smaller than `⊤` even though both amalgamated ranges equal `⊤`. -/
theorem not_comm_biAmalgamation_scalarUpperTriZMod2 :
    biAmalgamation scalarUpperTriZMod2 scalarUpperTriZMod2
        upperTriZMod2RowZeroIdeal upperTriZMod2ColOneIdeal ≠ ⊤ ∧
    ∃ x y : biAmalgamation scalarUpperTriZMod2 scalarUpperTriZMod2
        upperTriZMod2RowZeroIdeal upperTriZMod2ColOneIdeal, x * y ≠ y * x := by
  let e₀₀M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let e₀₁M : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let e₀₀ : upperTriangularTwoZMod2 := ⟨e₀₀M, by simp [e₀₀M, mem_upperTriangularTwoZMod2]⟩
  let e₀₁ : upperTriangularTwoZMod2 := ⟨e₀₁M, by simp [e₀₁M, mem_upperTriangularTwoZMod2]⟩
  constructor
  · intro htop
    have hmem : ((1 : upperTriangularTwoZMod2), (0 : upperTriangularTwoZMod2)) ∈
        biAmalgamation scalarUpperTriZMod2 scalarUpperTriZMod2
          upperTriZMod2RowZeroIdeal upperTriZMod2ColOneIdeal := htop ▸ Subring.mem_top _
    obtain ⟨a, j, j', hj, hj', hpair⟩ := (mem_biAmalgamation _ _ _ _).mp hmem
    have ha1 : (1 : ZMod 2) = a := by
      have h11 := congrArg (fun p : upperTriangularTwoZMod2 × upperTriangularTwoZMod2 ↦
        p.1.1 1 1) hpair
      simpa [mem_upperTriZMod2RowZeroIdeal.mp hj] using h11
    have ha0 : (0 : ZMod 2) = a := by
      have h00 := congrArg (fun p : upperTriangularTwoZMod2 × upperTriangularTwoZMod2 ↦
        p.2.1 0 0) hpair
      simpa [mem_upperTriZMod2ColOneIdeal.mp hj'] using h00
    exact one_ne_zero (ha1.trans ha0.symm)
  · let x : biAmalgamation scalarUpperTriZMod2 scalarUpperTriZMod2
        upperTriZMod2RowZeroIdeal upperTriZMod2ColOneIdeal :=
      ⟨(e₀₀, 0), (mem_biAmalgamation _ _ _ _).mpr
        ⟨0, e₀₀, 0, by simp [e₀₀, e₀₀M], by simp, by simp⟩⟩
    let y : biAmalgamation scalarUpperTriZMod2 scalarUpperTriZMod2
        upperTriZMod2RowZeroIdeal upperTriZMod2ColOneIdeal :=
      ⟨(e₀₁, 0), (mem_biAmalgamation _ _ _ _).mpr
        ⟨0, e₀₁, 0, by simp [e₀₁, e₀₁M], by simp, by simp⟩⟩
    refine ⟨x, y, fun h ↦ ?_⟩
    have h01 : (x * y).1.1.1 0 1 = (y * x).1.1.1 0 1 := congrArg (fun z ↦ z.1.1.1 0 1) h
    change (e₀₀M * e₀₁M) 0 1 = (e₀₁M * e₀₀M) 0 1 at h01
    simp [e₀₀M, e₀₁M] at h01

/-- The two-sided ideal `M₂(2 · ZMod 4)` inside `Matrix (Fin 2) (Fin 2) (ZMod 4)`. -/
def modTwoMatrixIdeal : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 4)) :=
  (Ideal.span {(2 : ZMod 4)}).toTwoSided.matrix (Fin 2)

/-- Entrywise reduction map `Matrix (Fin 2) (Fin 2) (ZMod 4) →+* Matrix (Fin 2) (Fin 2) (ZMod 2)`.
-/
def modTwoMatrixMap :
    Matrix (Fin 2) (Fin 2) (ZMod 4) →+* Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  _root_.RingHom.mapMatrix (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))

private lemma mem_span_two_zmod4_iff {x : ZMod 4} :
    x ∈ Ideal.span {(2 : ZMod 4)} ↔ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x = 0 := by
  rw [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left]
  constructor
  · rintro ⟨k, rfl⟩
    have h2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0 := by decide
    rw [map_mul, h2, mul_zero]
  · intro h
    fin_cases x
    · exact ⟨0, rfl⟩
    · exfalso
      change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 1 = 0 at h
      rw [map_one] at h
      exact one_ne_zero h
    · exact ⟨1, rfl⟩
    · exfalso
      have h3 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 3 = 1 := rfl
      exact one_ne_zero (h3 ▸ h)

/-- Positive noncommutative witness with nontrivial shared contraction ideal `⊥ < I₀ < ⊤` on
`Matrix (Fin 2) (Fin 2) (ZMod 4)` and `Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem not_comm_biAmalgamation_modTwoMatrix :
    modTwoMatrixIdeal.comap (_root_.RingHom.id _).toNonUnitalRingHom =
      (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2))).comap
        modTwoMatrixMap.toNonUnitalRingHom ∧
    ⊥ < modTwoMatrixIdeal.comap (_root_.RingHom.id _).toNonUnitalRingHom ∧
    modTwoMatrixIdeal.comap (_root_.RingHom.id _).toNonUnitalRingHom < ⊤ ∧
    ∃ x y : biAmalgamation (_root_.RingHom.id _) modTwoMatrixMap modTwoMatrixIdeal ⊥,
      x * y ≠ y * x := by
  have hI : modTwoMatrixIdeal.comap (_root_.RingHom.id _).toNonUnitalRingHom =
      (⊥ : TwoSidedIdeal (Matrix (Fin 2) (Fin 2) (ZMod 2))).comap
        modTwoMatrixMap.toNonUnitalRingHom := by
    ext M
    simp only [TwoSidedIdeal.mem_comap, modTwoMatrixIdeal, TwoSidedIdeal.mem_matrix,
      Ideal.mem_toTwoSided, TwoSidedIdeal.mem_bot]
    change (∀ i j, M i j ∈ Ideal.span {(2 : ZMod 4)}) ↔ modTwoMatrixMap M = 0
    rw [show (modTwoMatrixMap M = 0) ↔ ∀ i j, modTwoMatrixMap M i j = 0 from Matrix.ext_iff.symm]
    refine forall₂_congr fun i j ↦ ?_
    simpa [modTwoMatrixMap] using mem_span_two_zmod4_iff
  refine ⟨hI, ?_, ?_, ?_⟩
  · refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
    let M : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.single (0 : Fin 2) 0 (2 : ZMod 4)
    have hM : M ∈ modTwoMatrixIdeal.comap (_root_.RingHom.id _).toNonUnitalRingHom := by
      rw [hI, TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot]
      change modTwoMatrixMap M = 0
      ext i j
      fin_cases i <;> fin_cases j
      · change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) 2 = 0
        decide
      · simp [M, modTwoMatrixMap]
      · simp [M, modTwoMatrixMap]
      · simp [M, modTwoMatrixMap]
    rw [hbot, TwoSidedIdeal.mem_bot] at hM
    have h00 : (2 : ZMod 4) = 0 := by
      simpa [M] using congrArg (fun N : Matrix (Fin 2) (Fin 2) (ZMod 4) ↦ N 0 0) hM
    exact absurd h00 (by decide)
  · refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have h1 : (1 : Matrix (Fin 2) (Fin 2) (ZMod 4)) ∈
        modTwoMatrixIdeal.comap (_root_.RingHom.id _).toNonUnitalRingHom :=
      htop ▸ TwoSidedIdeal.mem_top _
    rw [hI, TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_bot] at h1
    change modTwoMatrixMap 1 = 0 at h1
    rw [map_one] at h1
    exact one_ne_zero h1
  · let e₀₀ : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.single 0 0 1
    let e₀₁ : Matrix (Fin 2) (Fin 2) (ZMod 4) := Matrix.single 0 1 1
    let x : biAmalgamation (_root_.RingHom.id _) modTwoMatrixMap modTwoMatrixIdeal ⊥ :=
      ⟨(e₀₀, modTwoMatrixMap e₀₀), (mem_biAmalgamation _ _ _ _).mpr
        ⟨e₀₀, 0, 0, modTwoMatrixIdeal.zero_mem, rfl, by simp⟩⟩
    let y : biAmalgamation (_root_.RingHom.id _) modTwoMatrixMap modTwoMatrixIdeal ⊥ :=
      ⟨(e₀₁, modTwoMatrixMap e₀₁), (mem_biAmalgamation _ _ _ _).mpr
        ⟨e₀₁, 0, 0, modTwoMatrixIdeal.zero_mem, rfl, by simp⟩⟩
    refine ⟨x, y, fun h ↦ ?_⟩
    have h01 : (x * y).1.1 0 1 = (y * x).1.1 0 1 := congrArg (fun z ↦ z.1.1 0 1) h
    change (e₀₀ * e₀₁) 0 1 = (e₀₁ * e₀₀) 0 1 at h01
    have h1 : (e₀₀ * e₀₁) 0 1 = 1 := by
      simp only [e₀₀, e₀₁, Matrix.single_mul_single_same, one_mul]
      simp
    have h0 : (e₀₁ * e₀₀) 0 1 = 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [e₀₁, e₀₀]
    rw [h1, h0] at h01
    exact absurd h01 (by decide)

/-- Negative / sharpness witness: when
`J.comap f.toNonUnitalRingHom ≠ J'.comap g.toNonUnitalRingHom`, the kernel of `biAmalgamationFst`
can strictly exceed `biAmalgamationZeroProdIdeal` (`{0} × J'`). -/
theorem ker_biAmalgamationFst_ne_zeroProd_when_comap_ne :
    upperTriZMod2RowZeroIdeal.comap (_root_.RingHom.id upperTriangularTwoZMod2).toNonUnitalRingHom ≠
      upperTriZMod2ColOneIdeal.comap
        (_root_.RingHom.id upperTriangularTwoZMod2).toNonUnitalRingHom ∧
    TwoSidedIdeal.ker (biAmalgamationFst (_root_.RingHom.id upperTriangularTwoZMod2)
      (_root_.RingHom.id upperTriangularTwoZMod2) upperTriZMod2RowZeroIdeal
      upperTriZMod2ColOneIdeal) ≠
      biAmalgamationZeroProdIdeal (_root_.RingHom.id upperTriangularTwoZMod2)
        (_root_.RingHom.id upperTriangularTwoZMod2) upperTriZMod2RowZeroIdeal
        upperTriZMod2ColOneIdeal := by
  let e₀₀ : upperTriangularTwoZMod2 :=
    ⟨Matrix.single (0 : Fin 2) 0 (1 : ZMod 2), by simp [mem_upperTriangularTwoZMod2]⟩
  have he₀₀_row : e₀₀ ∈ upperTriZMod2RowZeroIdeal := by simp [e₀₀]
  have he₀₀_col : e₀₀ ∉ upperTriZMod2ColOneIdeal := by simp [e₀₀]
  refine ⟨fun heq ↦ he₀₀_col ?_, fun hker ↦ he₀₀_col ?_⟩
  · have hmem : e₀₀ ∈ upperTriZMod2RowZeroIdeal.comap
        (_root_.RingHom.id upperTriangularTwoZMod2).toNonUnitalRingHom := by
      rw [TwoSidedIdeal.mem_comap]
      exact he₀₀_row
    rw [heq, TwoSidedIdeal.mem_comap] at hmem
    exact hmem
  · have hle := (ker_biAmalgamationFst_eq_iff (_root_.RingHom.id upperTriangularTwoZMod2)
      (_root_.RingHom.id upperTriangularTwoZMod2) upperTriZMod2RowZeroIdeal
      upperTriZMod2ColOneIdeal).mp hker
    have hmem : e₀₀ ∈ upperTriZMod2RowZeroIdeal.comap
        (_root_.RingHom.id upperTriangularTwoZMod2).toNonUnitalRingHom := by
      rw [TwoSidedIdeal.mem_comap]
      exact he₀₀_row
    have hmem' := hle hmem
    rw [TwoSidedIdeal.mem_comap] at hmem'
    exact hmem'

end Witnesses

end PaperLib.RingHom
