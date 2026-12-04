/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Ring.FormallyRealSign
public import Mathlib.Algebra.DualNumber

import Mathlib.Algebra.Field.ZMod
import TauCeti.Algebra.Ring.IsFormallyReal

/-!
# Lam's Level Invariance and Semireal Dual-Number Extensions

This module establishes invariance of Lam's level `Ring.level` (`Stufe`) under ring equivalences
on subrings, multiplicative opposites, and self-endomorphism rings `Module.End R R`, together with
the separation between semireality (`Ring.level = ⊤`) and formal reality via dual-number rings.

## Main results

- **Level invariance**: `PaperLib.Algebra.Ring.ringLevel_subring_map_ringEquiv`,
  `PaperLib.Algebra.Ring.ringLevel_subring_comap_ringEquiv`,
  `PaperLib.Algebra.Ring.ringLevel_mulOpposite`,
  `PaperLib.Algebra.Ring.ringLevel_end_self`,
  `PaperLib.Algebra.Ring.isSemireal_end_self_iff`, and
  `PaperLib.Algebra.Ring.ringLevel_eq_top_of_isFormallyReal`.
- **Dual-number separation of semireality from formal reality**:
  `PaperLib.Algebra.Ring.not_isFormallyReal_of_exists_sq_zero_ne_zero`,
  `PaperLib.Algebra.Ring.isSemireal_dualNumber`,
  `PaperLib.Algebra.Ring.ringLevel_dualNumber_eq_top`, and
  `PaperLib.Algebra.Ring.not_isFormallyReal_dualNumber`.

## References

- T. Y. Lam, *An introduction to real algebra*, Rocky Mountain Journal of Mathematics 14 (1984),
  767–814.
- T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer,
  New York, 1999.

## Tags

formally real ring, semireal ring, Lam's level, Stufe, dual numbers
-/

public section

namespace PaperLib.Algebra.Ring

section LevelInvariance

/-- Mapping a subring $T \le R$ along a ring isomorphism $e : R \simeq+* S$ preserves
`Ring.level`. -/
@[simp]
theorem ringLevel_subring_map_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (T : Subring R) :
    Ring.level (T.map (e : R →+* S)) = Ring.level T :=
  (RingEquiv.level_eq (T.equivMapOfInjective (e : R →+* S) e.injective)).symm

/-- Pulling back a subring $U \le S$ along a ring isomorphism $e : R \simeq+* S$ preserves
`Ring.level`. -/
@[simp]
theorem ringLevel_subring_comap_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (U : Subring S) :
    Ring.level (U.comap (e : R →+* S)) = Ring.level U := by
  have hmap : (U.comap (e : R →+* S)).map (e : R →+* S) = U := by
    ext y
    simp only [Subring.mem_map, Subring.mem_comap, RingEquiv.coe_toRingHom]
    exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨e.symm y, by simpa using hy,
      e.apply_symm_apply y⟩⟩
  rw [← ringLevel_subring_map_ringEquiv e (U.comap (e : R →+* S)), hmap]

private lemma ringLevel_le_of_addEquiv {A B : Type*} [NonAssocRing A] [NonAssocRing B] (e : A ≃+ B)
    (hsq : ∀ a : A, e (a * a) = e a * e a) (hneg : e (-1) = -1) :
    Ring.level B ≤ Ring.level A := by
  rw [Ring.level_def]
  refine le_sInf ?_
  rintro _ ⟨n, ⟨hn, f, hf⟩, rfl⟩
  refine Ring.level_le_of_sum_eq_neg_one hn (fun i ↦ e (f i)) ?_
  calc
    ∑ i : Fin n, e (f i) * e (f i) = ∑ i : Fin n, e (f i * f i) := by
      refine Finset.sum_congr rfl fun i _ ↦ (hsq (f i)).symm
    _ = e (∑ i : Fin n, f i * f i) := (map_sum e _ _).symm
    _ = -1 := by rw [hf, hneg]

/-- Taking the multiplicative opposite preserves Lam's level `Ring.level`. -/
@[simp]
theorem ringLevel_mulOpposite (R : Type*) [NonAssocRing R] :
    Ring.level Rᵐᵒᵖ = Ring.level R :=
  le_antisymm
    (ringLevel_le_of_addEquiv (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ)
      (fun a ↦ (MulOpposite.op_mul a a).symm) rfl)
    (ringLevel_le_of_addEquiv (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ).symm
      (fun a ↦ (MulOpposite.unop_mul a a).symm) rfl)

/-- Lam's level of `Module.End R R` equals `Ring.level R` for every associative ring `R`, via
`RingEquiv.moduleEndSelf : Rᵐᵒᵖ ≃+* Module.End R R`. -/
@[simp, grind =]
theorem ringLevel_end_self (R : Type*) [Ring R] :
    Ring.level (Module.End R R) = Ring.level R := by
  rw [← RingEquiv.level_eq (RingEquiv.moduleEndSelf R), ringLevel_mulOpposite]

/-- `Module.End R R` is semireal if and only if `R` is semireal. -/
theorem isSemireal_end_self_iff (R : Type*) [Ring R] :
    IsSemireal (Module.End R R) ↔ IsSemireal R := by
  rw [← Ring.level_eq_top_iff_isSemireal, ringLevel_end_self, Ring.level_eq_top_iff_isSemireal]

/-- Every nontrivial formally real unital ring has infinite level `Ring.level R = ⊤`. -/
theorem ringLevel_eq_top_of_isFormallyReal {R : Type*} [NonAssocRing R] [Nontrivial R]
    [IsFormallyReal R] : Ring.level R = ⊤ :=
  Ring.level_eq_top_iff_isSemireal.mpr IsFormallyReal.toIsSemireal

end LevelInvariance

section DualNumberSeparation

/-- Every ring admitting a nonzero square-zero element fails to be formally real. -/
theorem not_isFormallyReal_of_exists_sq_zero_ne_zero {S : Type*} [NonAssocRing S]
    (h : ∃ x : S, x ≠ 0 ∧ x * x = 0) : ¬ IsFormallyReal S := fun hfr ↦ by
  rcases h with ⟨x, hx0, hxsq⟩
  exact hx0 (IsFormallyReal.eq_zero_of_mul_self_eq_zero hxsq)

/-- The dual-number ring `DualNumber R` over any semireal commutative ring `R` is semireal, via
the projection retraction `TrivSqZeroExt.fstHom R R R`. -/
theorem isSemireal_dualNumber {R : Type*} [CommRing R] [IsSemireal R] :
    IsSemireal (DualNumber R) :=
  IsSemireal.comap (TrivSqZeroExt.fstHom R R R).toRingHom

/-- Over any semireal commutative ring `R`, `DualNumber R` has infinite level `⊤`. -/
theorem ringLevel_dualNumber_eq_top {R : Type*} [CommRing R] [IsSemireal R] :
    Ring.level (DualNumber R) = ⊤ :=
  Ring.level_eq_top_iff_isSemireal.mpr isSemireal_dualNumber

/-- Over any nontrivial commutative ring `R`, `DualNumber R` is not formally real because
`DualNumber.eps` is a nonzero square-zero element. -/
theorem not_isFormallyReal_dualNumber {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsFormallyReal (DualNumber R) := by
  have hne : (DualNumber.eps : DualNumber R) ≠ 0 := fun h ↦ by
    have hsnd : (DualNumber.eps : DualNumber R).snd = (0 : DualNumber R).snd :=
      congrArg (·.snd) h
    rw [DualNumber.snd_eps] at hsnd
    exact one_ne_zero hsnd
  exact not_isFormallyReal_of_exists_sq_zero_ne_zero ⟨DualNumber.eps, hne, DualNumber.eps_mul_eps⟩

end DualNumberSeparation

end PaperLib.Algebra.Ring

end
