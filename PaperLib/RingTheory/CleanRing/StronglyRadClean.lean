module

public import PaperLib.RingTheory.Idempotents.CleanExchange
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson

import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Strongly Rad-Clean Elements, Rings, and Endomorphisms

This module develops strongly rad-clean (`PaperLib.Ring.IsStronglyRadCleanElem`,
`PaperLib.Ring.IsStronglyRadCleanRing`) elements and rings over arbitrary associative unital rings:

1. **Definitions and Jacobson-corner equivalences**: `a : R` is strongly rad-clean when there
   exists an idempotent `e : R` commuting with `a` such that `a - e` is a unit and
   `he.compress a ∈ Ring.jacobson he.Corner`, equivalently `e * a * e ∈ Ring.jacobson R`
   (`PaperLib.Ring.isStronglyRadCleanElem_iff_mem_jacobson`).
2. **Hierarchy, permanence, and local rings**: every strongly rad-clean element is strongly clean;
   units and Jacobson radical elements are strongly rad-clean; strong rad-cleanness is preserved
   under negation, conjugation, opposite rings, ring isomorphisms, and surjective homomorphisms;
   and every local ring is strongly rad-clean.
3. **Endomorphism AB-decomposition and kernel splitting**: `α : Module.End R M` is strongly
   rad-clean iff `M = P ⊕ Q` for `α`-invariant submodules with `α|_P` bijective and
   `α|_Q ∈ Ring.jacobson (Module.End R Q)` (`PaperLib.Module.End.isStronglyRadCleanElem_iff`),
   with dual-multiplier kernel splitting
   `PaperLib.Module.End.isCompl_ker_of_mul_add_mul_eq_one`.
4. **Matrix Jacobson radical and witnesses**: `PaperLib.Matrix.mem_jacobson_iff`, diagonal `2 × 2`
   unit/Jacobson criteria, and concrete witnesses over `ZMod 4` and `ℤ`.

## Main definitions

* `PaperLib.Ring.IsStronglyRadCleanElem`: strongly rad-clean element predicate.
* `PaperLib.Ring.IsStronglyRadCleanRing`: strongly rad-clean ring typeclass.
* `PaperLib.Matrix.zmodFourStronglyCleanNotRadCleanWitness`: concrete `2 × 2` matrix over `ZMod 4`
  separating strongly clean from strongly rad-clean elements.

## Main results

* `PaperLib.Ring.isStronglyRadCleanElem_iff_mem_jacobson`: equivalence between the corner Jacobson
  condition `he.compress a ∈ Ring.jacobson he.Corner` and `e * a * e ∈ Ring.jacobson R`.
* `PaperLib.Ring.IsStronglyRadCleanElem.isStronglyCleanElem`,
  `PaperLib.Ring.IsStronglyRadCleanElem.isCleanElem`,
  `PaperLib.Ring.IsStronglyRadCleanElem.exists_isUnit_add_and_mul_mem_jacobson`,
  `PaperLib.Ring.IsStronglyRadCleanElem.neg`, `PaperLib.Ring.isStronglyRadCleanElem_neg_iff`,
  `PaperLib.Ring.IsStronglyRadCleanElem.map_of_surjective`,
  `PaperLib.RingEquiv.isStronglyRadCleanElem_iff`, `PaperLib.Ring.IsStronglyRadCleanElem.conj`,
  `PaperLib.Ring.IsStronglyRadCleanRing.of_surjective`,
  `PaperLib.Ring.IsStronglyRadCleanElem.op_iff`,
  `PaperLib.IsLocalRing.isStronglyRadCleanRing`.
* `PaperLib.Module.End.isStronglyRadCleanElem_iff`,
  `PaperLib.Module.End.isStronglyRadCleanElem_op_iff`,
  `PaperLib.Module.End.isCompl_ker_of_mul_add_mul_eq_one`,
  `PaperLib.Module.End.isCompl_ker_of_comp_add_comp_eq_one`.
* `PaperLib.Matrix.mem_jacobson_iff`, `PaperLib.Matrix.isUnit_diagonal_fin_two_iff`,
  `PaperLib.Matrix.mem_jacobson_diagonal_fin_two_iff`,
  `PaperLib.Matrix.exists_isStronglyCleanElem_and_not_isStronglyRadCleanElem_zmod_four`,
  `PaperLib.Int.not_isStronglyRadCleanElem_three`,
  `PaperLib.Int.isStronglyRadCleanElem_neg_one_and_not_one_sub`.

## References

* H. Chen, *Rings Related to Stable Range Conditions*, World Scientific, 2011,
  DOI `10.1142/8006`.
* W. K. Nicholson, *Strongly clean rings and Fitting's lemma*, Comm. Algebra **27** (1999),
  no. 8, 3583--3592, DOI `10.1080/00927879908826649`.
* A. J. Diesl, *Nil clean rings*, J. Algebra **383** (2013), 197--211,
  DOI `10.1016/j.jalgebra.2013.02.020`.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Springer, 2001,
  DOI `10.1007/978-1-4419-8616-0`.
* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., Springer, 1992,
  DOI `10.1007/978-1-4612-4418-9`.
-/

public section

namespace PaperLib

namespace Ring

open _root_.Ring

/-! ### 1. Strongly Rad-Clean Definitions -/

section Defs

variable {R : Type*} [Ring R]

/-- An element `a` of an associative ring `R` is *strongly rad-clean* if there exists an
idempotent `e : R` commuting with `a` such that `a - e` is a unit and `e a e ∈ J(e R e)`. -/
@[expose] def IsStronglyRadCleanElem (a : R) : Prop :=
  ∃ e : R, ∃ he : IsIdempotentElem e,
    IsUnit (a - e) ∧ Commute a e ∧ he.compress a ∈ _root_.Ring.jacobson he.Corner

/-- Definitional equality for `PaperLib.Ring.IsStronglyRadCleanElem`. -/
theorem isStronglyRadCleanElem_def (a : R) : IsStronglyRadCleanElem a =
    (∃ e : R, ∃ he : IsIdempotentElem e,
      IsUnit (a - e) ∧ Commute a e ∧ he.compress a ∈ _root_.Ring.jacobson he.Corner) := rfl

/-- Unfolding equivalence for `PaperLib.Ring.IsStronglyRadCleanElem`. -/
@[grind =] theorem isStronglyRadCleanElem_iff {a : R} : IsStronglyRadCleanElem a ↔
    ∃ e : R, ∃ he : IsIdempotentElem e,
      IsUnit (a - e) ∧ Commute a e ∧ he.compress a ∈ _root_.Ring.jacobson he.Corner := Iff.rfl

/-- Characterization of `PaperLib.Ring.IsStronglyRadCleanElem` via membership in
`Ring.jacobson R`. -/
theorem isStronglyRadCleanElem_iff_mem_jacobson {a : R} : IsStronglyRadCleanElem a ↔
    ∃ e : R, IsIdempotentElem e ∧ IsUnit (a - e) ∧ Commute a e ∧
      e * a * e ∈ _root_.Ring.jacobson R := by
  simp only [isStronglyRadCleanElem_iff, IsIdempotentElem.mem_jacobson_corner_iff,
    IsIdempotentElem.val_compress]
  exact ⟨fun ⟨e, he, hu, hc, hj⟩ ↦ ⟨e, he, hu, hc, hj⟩,
    fun ⟨e, he, hu, hc, hj⟩ ↦ ⟨e, he, hu, hc, hj⟩⟩

variable (R) in
/-- A ring `R` is *strongly rad-clean* if every element of `R` is strongly rad-clean. -/
class IsStronglyRadCleanRing : Prop where
  /-- Every element of `R` admits a strongly rad-clean decomposition. -/
  isStronglyRadCleanElem : ∀ a : R, IsStronglyRadCleanElem a

/-- Characterization of `PaperLib.Ring.IsStronglyRadCleanRing`. -/
@[grind =]
theorem isStronglyRadCleanRing_iff :
    IsStronglyRadCleanRing R ↔ ∀ a : R, IsStronglyRadCleanElem a :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

end Defs

/-! ### 2. Hierarchy, Elementary Properties, Preservation, and Local Rings -/

section Hierarchy

variable {R S : Type*} [Ring R] [Ring S]

private theorem mul_self_mul_eq_mul_of_commute {a e : R} (he : IsIdempotentElem e)
    (hcomm : Commute a e) : e * a * e = a * e := by
  calc
    e * a * e = e * (a * e) := mul_assoc e a e
    _ = (e * e) * a := by rw [hcomm.eq, ← mul_assoc]
    _ = e * a := by rw [he.eq]
    _ = a * e := hcomm.eq.symm

private theorem isUnit_add_of_radClean_data {a e : R} (he : IsIdempotentElem e)
    (hu : IsUnit (a - e)) (hcomm : Commute a e) (hj : e * a * e ∈ _root_.Ring.jacobson R) :
    IsUnit (a + e) := by
  have hae_j : a * e ∈ _root_.Ring.jacobson R := by
    rwa [← mul_self_mul_eq_mul_of_commute he hcomm]
  obtain ⟨v, hv⟩ := show IsUnit (1 + a * e) by
    simpa only [mul_one] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hae_j 1
  obtain ⟨u, hu'⟩ := hu
  have hcomm_ue : Commute (u : R) e := hu' ▸ Commute.sub_left hcomm (Commute.refl e)
  have hcomm_uinv_e : Commute (↑u⁻¹ : R) e := Commute.units_inv_left hcomm_ue
  have hcomm_ve : Commute (v : R) e :=
    hv ▸ Commute.add_left (Commute.one_left e) (Commute.mul_left hcomm (Commute.refl e))
  have hcomm_vinv_e : Commute (↑v⁻¹ : R) e := Commute.units_inv_left hcomm_ve
  have hcomm_uinv_1e : Commute (↑u⁻¹ : R) (1 - e) :=
    Commute.sub_right (Commute.one_right (↑u⁻¹ : R)) hcomm_uinv_e
  have hcomm_u_1e : Commute (u : R) (1 - e) :=
    Commute.sub_right (Commute.one_right (u : R)) hcomm_ue
  have hve : (a + e) * e = (v : R) * e := by
    rw [add_mul, he.eq, hv, add_mul, one_mul, mul_assoc, he.eq, add_comm]
  have hev : e * (a + e) = (v : R) * e := by
    rw [mul_add, he.eq, hv, add_mul, one_mul, mul_assoc, he.eq, hcomm.eq, add_comm]
  have hu1e : (a + e) * (1 - e) = (u : R) * (1 - e) := by
    rw [add_mul, he.mul_one_sub_self, add_zero, hu', sub_mul, he.mul_one_sub_self, sub_zero]
  have h1eu : (1 - e) * (a + e) = (1 - e) * (u : R) := by
    rw [mul_add, he.one_sub_mul_self, add_zero, hu', mul_sub, he.one_sub_mul_self, sub_zero]
  let w : R := (↑v⁻¹ : R) * e + (↑u⁻¹ : R) * (1 - e)
  refine isUnit_iff_exists.mpr ⟨w, ?_, ?_⟩
  · have h1 : (a + e) * ((↑v⁻¹ : R) * e) = e := by
      rw [hcomm_vinv_e.eq, ← mul_assoc, hve, mul_assoc, ← hcomm_vinv_e.eq, ← mul_assoc,
        v.mul_inv, one_mul]
    have h2 : (a + e) * ((↑u⁻¹ : R) * (1 - e)) = 1 - e := by
      rw [hcomm_uinv_1e.eq, ← mul_assoc, hu1e, mul_assoc, ← hcomm_uinv_1e.eq, ← mul_assoc,
        u.mul_inv, one_mul]
    rw [mul_add, h1, h2, add_sub_cancel]
  · have h1 : (↑v⁻¹ : R) * e * (a + e) = e := by
      rw [mul_assoc, hev, ← mul_assoc, v.inv_mul, one_mul]
    have h2 : (↑u⁻¹ : R) * (1 - e) * (a + e) = 1 - e := by
      rw [mul_assoc, h1eu, ← hcomm_u_1e.eq, ← mul_assoc, u.inv_mul, one_mul]
    rw [add_mul, h1, h2, add_sub_cancel]

/-- Every strongly rad-clean element is strongly clean. -/
theorem IsStronglyRadCleanElem.isStronglyCleanElem {a : R} (ha : IsStronglyRadCleanElem a) :
    IsStronglyCleanElem a := by
  obtain ⟨e, he, hu, hcomm, _⟩ := isStronglyRadCleanElem_iff_mem_jacobson.mp ha
  exact isStronglyCleanElem_iff_commute_self.mpr ⟨e, he, hu, hcomm.symm⟩

/-- Every strongly rad-clean element is clean. -/
theorem IsStronglyRadCleanElem.isCleanElem {a : R} (ha : IsStronglyRadCleanElem a) :
    IsCleanElem a :=
  ha.isStronglyCleanElem.isCleanElem

/-- Every strongly rad-clean ring is strongly clean. -/
instance (priority := 100) IsStronglyRadCleanRing.toIsStronglyCleanRing
    [IsStronglyRadCleanRing R] : IsStronglyCleanRing R :=
  ⟨fun a ↦ (IsStronglyRadCleanRing.isStronglyRadCleanElem a).isStronglyCleanElem⟩

/-- A strongly rad-clean element `a` admits an idempotent `e` commuting with `a` such that both
`a - e` and `a + e` are units and `a * e ∈ Ring.jacobson R`. -/
theorem IsStronglyRadCleanElem.exists_isUnit_add_and_mul_mem_jacobson {a : R}
    (ha : IsStronglyRadCleanElem a) :
    ∃ e : R, IsIdempotentElem e ∧ Commute a e ∧ IsUnit (a - e) ∧ IsUnit (a + e) ∧
      a * e ∈ _root_.Ring.jacobson R := by
  obtain ⟨e, he, hu, hcomm, hj⟩ := isStronglyRadCleanElem_iff_mem_jacobson.mp ha
  have hae : a * e ∈ _root_.Ring.jacobson R := by rwa [← mul_self_mul_eq_mul_of_commute he hcomm]
  exact ⟨e, he, hcomm, hu, isUnit_add_of_radClean_data he hu hcomm hj, hae⟩

end Hierarchy

section HierarchyCont

variable {R S : Type*} [Ring R] [Ring S]

/-- Every unit of a ring `R` is strongly rad-clean (witnessed by `e = 0`). -/
theorem isStronglyRadCleanElem_of_isUnit {a : R} (ha : IsUnit a) : IsStronglyRadCleanElem a :=
  isStronglyRadCleanElem_iff_mem_jacobson.mpr ⟨0, IsIdempotentElem.zero, by simpa using ha,
    Commute.zero_right a, by simp only [zero_mul]; exact (_root_.Ring.jacobson R).zero_mem⟩

/-- Every element of `Ring.jacobson R` is strongly rad-clean (witnessed by `e = 1`). -/
theorem isStronglyRadCleanElem_of_mem_jacobson {a : R} (ha : a ∈ _root_.Ring.jacobson R) :
    IsStronglyRadCleanElem a := by
  have h1a : IsUnit (1 - a) := by
    simpa [sub_eq_add_neg] using TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp ha (-1)
  exact isStronglyRadCleanElem_iff_mem_jacobson.mpr ⟨1, IsIdempotentElem.one,
    (neg_sub 1 a) ▸ h1a.neg, Commute.one_right a, by simpa using ha⟩

/-- Zero is strongly rad-clean in every ring. -/
theorem isStronglyRadCleanElem_zero : IsStronglyRadCleanElem (0 : R) :=
  isStronglyRadCleanElem_of_mem_jacobson (_root_.Ring.jacobson R).zero_mem

/-- One is strongly rad-clean in every ring. -/
theorem isStronglyRadCleanElem_one : IsStronglyRadCleanElem (1 : R) :=
  isStronglyRadCleanElem_of_isUnit isUnit_one

/-- `PaperLib.Ring.IsStronglyRadCleanElem` is preserved under negation `a ↦ -a`. -/
theorem IsStronglyRadCleanElem.neg {a : R} (ha : IsStronglyRadCleanElem a) :
    IsStronglyRadCleanElem (-a) := by
  obtain ⟨e, he, hu, hcomm, hj⟩ := isStronglyRadCleanElem_iff_mem_jacobson.mp ha
  have hu_neg : IsUnit (-a - e) := by
    rw [show -a - e = -(a + e) by abel]
    exact (isUnit_add_of_radClean_data he hu hcomm hj).neg
  have hj_neg : e * (-a) * e ∈ _root_.Ring.jacobson R := by
    rw [mul_neg, neg_mul]; exact (_root_.Ring.jacobson R).neg_mem hj
  exact isStronglyRadCleanElem_iff_mem_jacobson.mpr ⟨e, he, hu_neg, hcomm.neg_left, hj_neg⟩

/-- Equivalence of `PaperLib.Ring.IsStronglyRadCleanElem` at `-a` and `a`. -/
theorem isStronglyRadCleanElem_neg_iff {a : R} :
    IsStronglyRadCleanElem (-a) ↔ IsStronglyRadCleanElem a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, IsStronglyRadCleanElem.neg⟩

private def conjRingEquiv (u : Rˣ) : R ≃+* R where
  toFun x := (u : R) * x * ↑u⁻¹
  invFun x := (↑u⁻¹ : R) * x * u
  left_inv x := by dsimp only; simp [mul_assoc]
  right_inv x := by dsimp only; simp [mul_assoc]
  map_mul' x y := by
    calc (u : R) * (x * y) * ↑u⁻¹ = ((u : R) * x) * (↑u⁻¹ * u) * (y * ↑u⁻¹) := by
          rw [u.inv_mul, mul_one]; simp only [mul_assoc]
      _ = ((u : R) * x * ↑u⁻¹) * ((u : R) * y * ↑u⁻¹) := by simp only [mul_assoc]
  map_add' x y := by rw [mul_add, add_mul]

/-- Surjective ring homomorphisms preserve strongly rad-clean elements. -/
theorem IsStronglyRadCleanElem.map_of_surjective (φ : R →+* S) (hφ : Function.Surjective φ)
    {a : R} (ha : IsStronglyRadCleanElem a) : IsStronglyRadCleanElem (φ a) := by
  obtain ⟨e, he, hu, hcomm, hj⟩ := isStronglyRadCleanElem_iff_mem_jacobson.mp ha
  have _ : RingHomSurjective φ := ⟨hφ⟩
  refine isStronglyRadCleanElem_iff_mem_jacobson.mpr ⟨φ e, he.map φ, ?_, hcomm.map φ, ?_⟩
  · rw [← map_sub]; exact hu.map φ
  · rw [← map_mul, ← map_mul]; exact _root_.Ring.map_jacobson_le φ (Submodule.mem_map_of_mem hj)

/-- Surjective ring homomorphisms preserve `PaperLib.Ring.IsStronglyRadCleanRing`. -/
theorem IsStronglyRadCleanRing.of_surjective [IsStronglyRadCleanRing R] (φ : R →+* S)
    (hφ : Function.Surjective φ) : IsStronglyRadCleanRing S :=
  ⟨fun b ↦ let ⟨a, ha⟩ := hφ b
    ha ▸ (IsStronglyRadCleanRing.isStronglyRadCleanElem a).map_of_surjective φ hφ⟩

end HierarchyCont

end Ring

namespace RingEquiv

section RadClean

variable {R S : Type*} [Ring R] [Ring S]

/-- Ring isomorphisms preserve and reflect strongly rad-clean elements. -/
@[grind =] theorem isStronglyRadCleanElem_iff (σ : R ≃+* S) {a : R} :
    PaperLib.Ring.IsStronglyRadCleanElem (σ a) ↔ PaperLib.Ring.IsStronglyRadCleanElem a :=
  ⟨fun h ↦ by simpa using h.map_of_surjective σ.symm.toRingHom σ.symm.surjective,
    fun h ↦ h.map_of_surjective σ.toRingHom σ.surjective⟩

/-- Ring isomorphisms preserve and reflect `PaperLib.Ring.IsStronglyRadCleanRing`. -/
theorem isStronglyRadCleanRing_iff (σ : R ≃+* S) :
    PaperLib.Ring.IsStronglyRadCleanRing R ↔ PaperLib.Ring.IsStronglyRadCleanRing S :=
  ⟨fun _ ↦ PaperLib.Ring.IsStronglyRadCleanRing.of_surjective σ.toRingHom σ.surjective,
    fun _ ↦ PaperLib.Ring.IsStronglyRadCleanRing.of_surjective σ.symm.toRingHom σ.symm.surjective⟩

end RadClean

end RingEquiv

namespace Ring

section ConjugationAndOpposite

variable {R S : Type*} [Ring R] [Ring S]

/-- Unit conjugation preserves strongly rad-clean elements. -/
theorem IsStronglyRadCleanElem.conj (u : Rˣ) {a : R} (ha : IsStronglyRadCleanElem a) :
    IsStronglyRadCleanElem ((u : R) * a * ↑u⁻¹) :=
  (PaperLib.RingEquiv.isStronglyRadCleanElem_iff (conjRingEquiv u)).mpr ha

/-- Passing to the opposite ring preserves and reflects strongly rad-clean elements. -/
theorem IsStronglyRadCleanElem.op_iff {a : R} :
    IsStronglyRadCleanElem (MulOpposite.op a) ↔ IsStronglyRadCleanElem a := by
  rw [isStronglyRadCleanElem_iff_mem_jacobson, isStronglyRadCleanElem_iff_mem_jacobson]
  constructor
  · rintro ⟨E, hE, hU, hcomm, hJ⟩
    refine ⟨E.unop, congrArg MulOpposite.unop hE.eq, ?_,
      congrArg MulOpposite.unop hcomm.eq.symm, ?_⟩
    · rw [← MulOpposite.op_unop E, ← MulOpposite.op_sub] at hU
      exact isUnit_op.mp hU
    · have hJ' := TauCeti.Ring.mem_jacobson_mulOpposite_iff.mp hJ
      simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using hJ'
  · rintro ⟨e, he, hu, hcomm, hj⟩
    refine ⟨MulOpposite.op e, congrArg MulOpposite.op he.eq, ?_,
      congrArg MulOpposite.op hcomm.eq.symm, ?_⟩
    · rw [← MulOpposite.op_sub]; exact hu.op
    · simpa only [MulOpposite.op_mul, mul_assoc] using
        TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj

end ConjugationAndOpposite

end Ring

namespace IsLocalRing

/-- Every associative local ring is strongly rad-clean. -/
instance (priority := 100) isStronglyRadCleanRing {R : Type*} [Ring R] [IsLocalRing R] :
    PaperLib.Ring.IsStronglyRadCleanRing R where
  isStronglyRadCleanElem a := by
    by_cases hu : IsUnit a
    · exact PaperLib.Ring.isStronglyRadCleanElem_of_isUnit hu
    · exact PaperLib.Ring.isStronglyRadCleanElem_of_mem_jacobson
        (TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hu)

end IsLocalRing

/-! ### 3. Endomorphism AB-Decomposition and Kernel Complementation -/

namespace Module.End

open _root_.Module.End

section KernelSplitting

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- If endomorphisms `x, y, a, b : Module.End R M` satisfy `a ∘ₗ x + b ∘ₗ y = 1`,
`y ∘ₗ x = 0`, `x ∘ₗ y = 0`, `y ∘ₗ a = a ∘ₗ y`, and `b ∘ₗ x = x ∘ₗ b`, then
`M = LinearMap.ker x ⊕ LinearMap.ker y`. -/
theorem isCompl_ker_of_comp_add_comp_eq_one {x y a b : _root_.Module.End R M}
    (hxyab : a ∘ₗ x + b ∘ₗ y = 1) (hyx : y ∘ₗ x = 0) (hxy : x ∘ₗ y = 0)
    (hay : y ∘ₗ a = a ∘ₗ y) (hxb : b ∘ₗ x = x ∘ₗ b) :
    IsCompl (LinearMap.ker x) (LinearMap.ker y) := by
  refine ⟨Submodule.disjoint_def.mpr fun m hmx hmy ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun m _ ↦ ?_)⟩
  · have hm : a (x m) + b (y m) = m := by
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, one_eq_id,
        LinearMap.id_apply] using DFunLike.congr_fun hxyab m
    rw [LinearMap.mem_ker.mp hmx, LinearMap.mem_ker.mp hmy, map_zero, map_zero, add_zero] at hm
    exact hm.symm
  · have h1 : b (y m) ∈ LinearMap.ker x := by
      rw [LinearMap.mem_ker]
      calc x (b (y m)) = (b ∘ₗ x) (y m) := by rw [← LinearMap.comp_apply, hxb]
        _ = b ((x ∘ₗ y) m) := rfl
        _ = 0 := by rw [hxy, LinearMap.zero_apply, map_zero]
    have h2 : a (x m) ∈ LinearMap.ker y := by
      rw [LinearMap.mem_ker]
      calc y (a (x m)) = (a ∘ₗ y) (x m) := by rw [← LinearMap.comp_apply, hay]
        _ = a ((y ∘ₗ x) m) := rfl
        _ = 0 := by rw [hyx, LinearMap.zero_apply, map_zero]
    have hm : b (y m) + a (x m) = m := by
      rw [add_comm]
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, one_eq_id,
        LinearMap.id_apply] using DFunLike.congr_fun hxyab m
    exact hm ▸ Submodule.add_mem_sup h1 h2

/-- Opposite-ring multiplier formulation of
`PaperLib.Module.End.isCompl_ker_of_comp_add_comp_eq_one`: if `x, y, a, b : (Module.End R M)ᵐᵒᵖ`
satisfy `x * a + y * b = 1`, `x * y = 0`, `y * x = 0`, `a * y = y * a`, and `x * b = b * x`, then
`IsCompl (LinearMap.ker x.unop) (LinearMap.ker y.unop)`. -/
theorem isCompl_ker_of_mul_add_mul_eq_one {x y a b : (_root_.Module.End R M)ᵐᵒᵖ}
    (hxyab : x * a + y * b = 1) (hxy : x * y = 0) (hyx : y * x = 0)
    (hay : a * y = y * a) (hxb : x * b = b * x) :
    IsCompl (LinearMap.ker x.unop) (LinearMap.ker y.unop) :=
  isCompl_ker_of_comp_add_comp_eq_one
    (by simpa only [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_one, mul_eq_comp]
      using congrArg MulOpposite.unop hxyab)
    (by simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, mul_eq_comp]
      using congrArg MulOpposite.unop hxy)
    (by simpa only [MulOpposite.unop_mul, MulOpposite.unop_zero, mul_eq_comp]
      using congrArg MulOpposite.unop hyx)
    (by simpa only [MulOpposite.unop_mul, mul_eq_comp] using congrArg MulOpposite.unop hay)
    (by simpa only [MulOpposite.unop_mul, mul_eq_comp] using congrArg MulOpposite.unop hxb)

end KernelSplitting

section ABDecomposition

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private def cornerRingEquivEndRange {e : _root_.Module.End R M} (he : IsIdempotentElem e) :
    he.Corner ≃+* _root_.Module.End R (LinearMap.range e) where
  toFun c := c.1.restrict fun x _ ↦
    (LinearMap.IsIdempotentElem.mem_range_iff he).mpr <| by
      simpa only [mul_eq_comp, LinearMap.comp_apply] using
        DFunLike.congr_fun (he.mul_corner_val c) x
  invFun g :=
    ⟨(LinearMap.range e).subtype ∘ₗ g ∘ₗ e.codRestrict (LinearMap.range e)
        (LinearMap.mem_range_self e),
      (Subsemigroup.mem_corner_iff he).mpr ⟨LinearMap.ext fun m ↦ by
        simp only [mul_eq_comp, LinearMap.comp_apply, Submodule.coe_subtype]
        exact (LinearMap.IsIdempotentElem.mem_range_iff he).mp
          (g (e.codRestrict (LinearMap.range e) (LinearMap.mem_range_self e) m)).2,
      LinearMap.ext fun m ↦ by
        simp only [mul_eq_comp, LinearMap.comp_apply, Submodule.coe_subtype]
        congr 2; exact Subtype.ext (DFunLike.congr_fun he.eq m)⟩⟩
  left_inv c := Subtype.ext <| LinearMap.ext fun m ↦ by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.coe_restrict_apply,
      LinearMap.codRestrict_apply]
    exact DFunLike.congr_fun (he.corner_val_mul c) m
  right_inv g := LinearMap.ext fun x ↦ Subtype.ext <| by
    have hx : e.codRestrict (LinearMap.range e) (LinearMap.mem_range_self e) x = x :=
      Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff he).mp x.2)
    simp only [LinearMap.coe_restrict_apply, LinearMap.comp_apply, Submodule.coe_subtype, hx]
  map_mul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl

private theorem mem_jacobson_corner_iff_restrict {e : _root_.Module.End R M}
    (he : IsIdempotentElem e) {α : _root_.Module.End R M}
    (hQ : ∀ x ∈ LinearMap.range e, α x ∈ LinearMap.range e) :
    he.compress α ∈ _root_.Ring.jacobson he.Corner ↔
      α.restrict hQ ∈ _root_.Ring.jacobson (_root_.Module.End R (LinearMap.range e)) := by
  let σ := cornerRingEquivEndRange he
  have hσ : σ (he.compress α) = α.restrict hQ := by
    ext x
    have hx : e x = x := (LinearMap.IsIdempotentElem.mem_range_iff he).mp x.2
    have hαx : e (α x) = α x := (LinearMap.IsIdempotentElem.mem_range_iff he).mp (hQ x x.2)
    have hval : ((σ (he.compress α)) x : M) = e (α (e x)) := by
      change ((he.compress α).1 x : M) = _
      rw [IsIdempotentElem.val_compress]; rfl
    rw [hval, hx, hαx, LinearMap.coe_restrict_apply]
  rw [← hσ]
  have _ : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have _ : RingHomSurjective σ.symm.toRingHom := ⟨σ.symm.surjective⟩
  refine ⟨fun h ↦ _root_.Ring.map_jacobson_le σ.toRingHom (Submodule.mem_map_of_mem h),
    fun h ↦ ?_⟩
  have hmem : σ.symm (σ (he.compress α)) ∈ _root_.Ring.jacobson he.Corner :=
    _root_.Ring.map_jacobson_le σ.symm.toRingHom (Submodule.mem_map_of_mem h)
  rwa [σ.symm_apply_apply] at hmem

private def endEquivOfSubmoduleEq {P Q : Submodule R M} (hPQ : P = Q) :
    _root_.Module.End R P ≃+* _root_.Module.End R Q where
  toFun f := (LinearEquiv.ofEq P Q hPQ).toLinearMap ∘ₗ f ∘ₗ
    (LinearEquiv.ofEq P Q hPQ).symm.toLinearMap
  invFun g := (LinearEquiv.ofEq P Q hPQ).symm.toLinearMap ∘ₗ g ∘ₗ
    (LinearEquiv.ofEq P Q hPQ).toLinearMap
  left_inv _ := LinearMap.ext fun _ ↦ Subtype.ext rfl
  right_inv _ := LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- **AB-decomposition theorem for endomorphisms**: `α : Module.End R M` is strongly rad-clean if
and only if `M` splits as `P ⊕ Q` into `α`-invariant submodules such that `α|_P` is bijective and
`α|_Q ∈ Ring.jacobson (Module.End R Q)`. -/
theorem isStronglyRadCleanElem_iff {α : _root_.Module.End R M} :
    PaperLib.Ring.IsStronglyRadCleanElem α ↔
      ∃ (P Q : Submodule R M) (hP : ∀ x ∈ P, α x ∈ P) (hQ : ∀ x ∈ Q, α x ∈ Q),
        IsCompl P Q ∧ Function.Bijective (α.restrict hP) ∧
          α.restrict hQ ∈ _root_.Ring.jacobson (_root_.Module.End R Q) := by
  constructor
  · intro ha
    obtain ⟨e, he, hu, hcomm, hj⟩ := PaperLib.Ring.isStronglyRadCleanElem_iff.mp ha
    have hinv := (LinearMap.IsIdempotentElem.commute_iff he).mp hcomm.symm
    have hP : ∀ x ∈ LinearMap.ker e, α x ∈ LinearMap.ker e := hinv.2
    have hQ : ∀ x ∈ LinearMap.range e, α x ∈ LinearMap.range e := hinv.1
    refine ⟨LinearMap.ker e, LinearMap.range e, hP, hQ,
      (LinearMap.IsIdempotentElem.isCompl he).symm, ?_,
      (mem_jacobson_corner_iff_restrict he hQ).mp hj⟩
    obtain ⟨u, hu'⟩ := hu
    have hcomm_u : Commute (u : _root_.Module.End R M) e :=
      hu' ▸ Commute.sub_left hcomm (Commute.refl e)
    have hP_inv : ∀ x ∈ LinearMap.ker e, (↑u⁻¹ : _root_.Module.End R M) x ∈ LinearMap.ker e :=
      ((LinearMap.IsIdempotentElem.commute_iff he).mp (Commute.units_inv_left hcomm_u).symm).2
    refine ⟨fun a b hab ↦ Subtype.ext ?_, fun b ↦
      ⟨⟨(↑u⁻¹ : _root_.Module.End R M) b.1, hP_inv b.1 b.2⟩, Subtype.ext ?_⟩⟩
    · have hab' : (u : _root_.Module.End R M) a.1 = (u : _root_.Module.End R M) b.1 := by
        simpa only [Subtype.ext_iff, LinearMap.coe_restrict_apply, hu', LinearMap.sub_apply,
          LinearMap.mem_ker.mp a.2, LinearMap.mem_ker.mp b.2, sub_zero] using hab
      simpa only [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self] using
        congrArg (↑u⁻¹ : _root_.Module.End R M) hab'
    · have hb0 : e ((↑u⁻¹ : _root_.Module.End R M) b.1) = 0 := LinearMap.mem_ker.mp (hP_inv b.1 b.2)
      have huv : α ((↑u⁻¹ : _root_.Module.End R M) b.1) - e ((↑u⁻¹ : _root_.Module.End R M) b.1) =
          b.1 := by
        change ((α - e) * ↑u⁻¹) b.1 = b.1
        rw [← hu', u.mul_inv, one_apply_eq_self]
      simpa only [LinearMap.coe_restrict_apply, hb0, sub_zero] using huv
  · rintro ⟨P, Q, hP, hQ, hPQ, hbij, hJ⟩
    let e : _root_.Module.End R M := Q.projection P hPQ.symm
    have he : IsIdempotentElem e := Submodule.isIdempotentElem_projection hPQ.symm
    have hrange : LinearMap.range e = Q := Submodule.range_projection hPQ.symm
    have hker : LinearMap.ker e = P := Submodule.ker_projection hPQ.symm
    have hcomm : Commute α e :=
      ((LinearMap.IsIdempotentElem.commute_iff he).mpr ⟨hrange.symm ▸ hQ, hker.symm ▸ hP⟩).symm
    let eP : P ≃ₗ[R] P := LinearEquiv.ofBijective (α.restrict hP) hbij
    have h1sub : IsUnit ((1 : _root_.Module.End R Q) - α.restrict hQ) := by
      have h1 : IsUnit (1 + (-1 : _root_.Module.End R Q) * α.restrict hQ) :=
        TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hJ (-1)
      have heq : (1 : _root_.Module.End R Q) + (-1 : _root_.Module.End R Q) * α.restrict hQ =
          (1 : _root_.Module.End R Q) - α.restrict hQ :=
        LinearMap.ext fun q ↦ by simp [sub_eq_add_neg]
      exact heq ▸ h1
    obtain ⟨vQ, hvQ⟩ := (neg_sub (1 : _root_.Module.End R Q) (α.restrict hQ)) ▸ h1sub.neg
    let invMap : _root_.Module.End R M :=
      LinearMap.ofIsCompl hPQ (P.subtype ∘ₗ eP.symm.toLinearMap)
        (Q.subtype ∘ₗ (↑vQ⁻¹ : _root_.Module.End R Q))
    have hright : (α - e) * invMap = 1 := by
      ext m
      obtain ⟨p, q, hpq, _⟩ := Submodule.existsUnique_add_of_isCompl hPQ m
      have hp_eq : (α - e) (invMap p) = (p : M) := by
        have he0 : e (eP.symm p : M) = 0 := by rw [← LinearMap.mem_ker, hker]; exact (eP.symm p).2
        have hαp : α (eP.symm p : M) = (p : M) := by
          simpa only [eP, LinearEquiv.ofBijective_apply, LinearMap.coe_restrict_apply] using
            congrArg Subtype.val (eP.apply_symm_apply p)
        simp [invMap, LinearMap.ofIsCompl_apply_left, hαp, he0]
      have hq_eq : (α - e) (invMap q) = (q : M) := by
        have heq : e ((↑vQ⁻¹ : _root_.Module.End R Q) q : M) =
            ((↑vQ⁻¹ : _root_.Module.End R Q) q : M) :=
          Submodule.projection_apply_of_mem_left hPQ.symm ((↑vQ⁻¹ : _root_.Module.End R Q) q).2
        have hv1 : ((α.restrict hQ - 1) ((↑vQ⁻¹ : _root_.Module.End R Q) q) : M) = (q : M) := by
          have hmul := congrArg Subtype.val (DFunLike.congr_fun
            (show (vQ : _root_.Module.End R Q) * ↑vQ⁻¹ = 1 from vQ.mul_inv) q)
          simpa only [← hvQ, mul_apply_eq_comp, LinearMap.comp_apply, one_apply_eq_self] using hmul
        simp only [invMap, LinearMap.ofIsCompl_apply_right, LinearMap.comp_apply,
          Submodule.coe_subtype, LinearMap.sub_apply, heq]
        exact hv1
      rw [mul_apply_eq_comp, one_apply_eq_self, ← hpq, map_add, map_add, hp_eq, hq_eq]
    have hleft : invMap * (α - e) = 1 := by
      ext m
      obtain ⟨p, q, hpq, _⟩ := Submodule.existsUnique_add_of_isCompl hPQ m
      have hp_eq : invMap ((α - e) p) = (p : M) := by
        have hep : e (p : M) = 0 := by rw [← LinearMap.mem_ker, hker]; exact p.2
        have hαp : (α - e) p = ((eP p : P) : M) := by simp [eP, hep]
        rw [hαp]
        simp only [invMap, LinearMap.ofIsCompl_apply_left, LinearMap.comp_apply,
          Submodule.coe_subtype, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      have hq_eq : invMap ((α - e) q) = (q : M) := by
        have heq : e (q : M) = (q : M) := Submodule.projection_apply_of_mem_left hPQ.symm q.2
        have hαq : (α - e) q = (((vQ : _root_.Module.End R Q) q : Q) : M) := by
          rw [hvQ, LinearMap.sub_apply, heq]; rfl
        rw [hαq]
        have hmul := congrArg Subtype.val (DFunLike.congr_fun
          (show (↑vQ⁻¹ : _root_.Module.End R Q) * vQ = 1 from vQ.inv_mul) q)
        simpa only [invMap, LinearMap.ofIsCompl_apply_right, LinearMap.comp_apply,
          Submodule.coe_subtype, mul_apply_eq_comp, one_apply_eq_self] using hmul
      rw [mul_apply_eq_comp, one_apply_eq_self, ← hpq, map_add, map_add, hp_eq, hq_eq]
    refine PaperLib.Ring.isStronglyRadCleanElem_iff.mpr
      ⟨e, he, isUnit_iff_exists.mpr ⟨invMap, hright, hleft⟩, hcomm, ?_⟩
    have hQ' : ∀ x ∈ LinearMap.range e, α x ∈ LinearMap.range e := hrange.symm ▸ hQ
    rw [mem_jacobson_corner_iff_restrict he hQ']
    let τ := endEquivOfSubmoduleEq hrange
    have hτ : τ (α.restrict hQ') = α.restrict hQ := LinearMap.ext fun _ ↦ Subtype.ext rfl
    have _ : RingHomSurjective τ.symm.toRingHom := ⟨τ.symm.surjective⟩
    have hpre : τ.symm (τ (α.restrict hQ')) ∈
        _root_.Ring.jacobson (_root_.Module.End R (LinearMap.range e)) :=
      hτ ▸ _root_.Ring.map_jacobson_le τ.symm.toRingHom (Submodule.mem_map_of_mem hJ)
    rwa [τ.symm_apply_apply] at hpre

/-- Opposite-ring AB-decomposition characterization of `PaperLib.Ring.IsStronglyRadCleanElem` for
`MulOpposite.op α : (Module.End R M)ᵐᵒᵖ`. -/
theorem isStronglyRadCleanElem_op_iff {α : _root_.Module.End R M} :
    PaperLib.Ring.IsStronglyRadCleanElem (MulOpposite.op α) ↔
      ∃ (P Q : Submodule R M) (hP : ∀ x ∈ P, α x ∈ P) (hQ : ∀ x ∈ Q, α x ∈ Q),
        IsCompl P Q ∧ Function.Bijective (α.restrict hP) ∧
          α.restrict hQ ∈ _root_.Ring.jacobson (_root_.Module.End R Q) :=
  PaperLib.Ring.IsStronglyRadCleanElem.op_iff.trans isStronglyRadCleanElem_iff

end ABDecomposition

end Module.End

/-! ### 4. Matrix Jacobson Radical and Concrete Separation Witnesses -/

namespace Matrix

open _root_.Matrix

/-- An `n × n` matrix over an associative ring `R` lies in `Ring.jacobson (Matrix n n R)` if
and only if all of its entries lie in `Ring.jacobson R`. -/
theorem mem_jacobson_iff {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    {A : _root_.Matrix n n R} :
    A ∈ _root_.Ring.jacobson (_root_.Matrix n n R) ↔ ∀ i j, A i j ∈ _root_.Ring.jacobson R := by
  have hbotR : (⊥ : TwoSidedIdeal R).jacobson.asIdeal = _root_.Ring.jacobson R := by
    rw [TwoSidedIdeal.asIdeal_jacobson, ← Ideal.jacobson_bot]; congr 1
  have hbotM : (⊥ : TwoSidedIdeal (_root_.Matrix n n R)).jacobson.asIdeal =
      _root_.Ring.jacobson (_root_.Matrix n n R) := by
    rw [TwoSidedIdeal.asIdeal_jacobson, ← Ideal.jacobson_bot]; congr 1
  rw [← hbotM, TwoSidedIdeal.mem_asIdeal, ← TwoSidedIdeal.matrix_jacobson_bot,
    TwoSidedIdeal.mem_matrix]
  simp_rw [← TwoSidedIdeal.mem_asIdeal, hbotR]

/-- A `2 × 2` diagonal matrix over a commutative ring `R` is a unit if and only if both diagonal
entries are units. -/
theorem isUnit_diagonal_fin_two_iff {R : Type*} [CommRing R] (α β : R) :
    IsUnit (diagonal ![α, β]) ↔ IsUnit α ∧ IsUnit β := by
  rw [_root_.Matrix.isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
  exact IsUnit.mul_iff

/-- A `2 × 2` diagonal matrix over a ring `R` lies in `Ring.jacobson (Matrix (Fin 2) (Fin 2) R)`
if and only if both diagonal entries lie in `Ring.jacobson R`. -/
theorem mem_jacobson_diagonal_fin_two_iff {R : Type*} [Ring R] (α β : R) :
    diagonal ![α, β] ∈ _root_.Ring.jacobson (_root_.Matrix (Fin 2) (Fin 2) R) ↔
      α ∈ _root_.Ring.jacobson R ∧ β ∈ _root_.Ring.jacobson R := by
  rw [mem_jacobson_iff]
  refine ⟨fun h ↦ ⟨by simpa using h 0 0, by simpa using h 1 1⟩, fun ⟨hα, hβ⟩ i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [hα, hβ]

/-- The `2 × 2` matrix `[[2, 3], [0, 2]]` over `ZMod 4`, which is strongly clean yet not strongly
rad-clean. -/
@[expose] def zmodFourStronglyCleanNotRadCleanWitness : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  _root_.Matrix.of fun | 0, 0 => 2 | 0, 1 => 3 | 1, 0 => 0 | 1, 1 => 2

/-- Definitional equality for `PaperLib.Matrix.zmodFourStronglyCleanNotRadCleanWitness`. -/
theorem zmodFourStronglyCleanNotRadCleanWitness_def :
    zmodFourStronglyCleanNotRadCleanWitness =
      _root_.Matrix.of (fun | (0 : Fin 2), 0 => (2 : ZMod 4) | 0, 1 => 3 | 1, 0 => 0 | 1, 1 => 2) :=
  rfl

/-- `PaperLib.Matrix.zmodFourStronglyCleanNotRadCleanWitness` is strongly clean in
`Matrix (Fin 2) (Fin 2) (ZMod 4)`. -/
theorem isStronglyCleanElem_zmodFourStronglyCleanNotRadCleanWitness :
    _root_.Ring.IsStronglyCleanElem zmodFourStronglyCleanNotRadCleanWitness := by
  let U := zmodFourStronglyCleanNotRadCleanWitness - 1
  have hdet : U.det = 1 := by rw [_root_.Matrix.det_fin_two]; decide
  have hU : IsUnit U := (_root_.Matrix.isUnit_iff_isUnit_det U).mpr (hdet ▸ isUnit_one)
  exact _root_.Ring.isStronglyCleanElem_iff.mpr
    ⟨1, U, IsIdempotentElem.one, hU, Commute.one_left U, (add_sub_cancel 1 _).symm⟩

/-- `PaperLib.Matrix.zmodFourStronglyCleanNotRadCleanWitness` is not strongly rad-clean in
`Matrix (Fin 2) (Fin 2) (ZMod 4)`. -/
theorem not_isStronglyRadCleanElem_zmodFourStronglyCleanNotRadCleanWitness :
    ¬ PaperLib.Ring.IsStronglyRadCleanElem zmodFourStronglyCleanNotRadCleanWitness := by
  rw [PaperLib.Ring.isStronglyRadCleanElem_iff_mem_jacobson]
  rintro ⟨E, hE, hu, hcomm, hj⟩
  obtain ⟨u, hu'⟩ := hu
  let A := zmodFourStronglyCleanNotRadCleanWitness
  have hsq : A ^ 2 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcomm_u : Commute A (u : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) :=
    hu' ▸ Commute.sub_right (Commute.refl A) hcomm
  have hnil : IsNilpotent ((↑u⁻¹ : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) * A) :=
    ⟨2, by rw [(Commute.units_inv_right hcomm_u).symm.mul_pow, hsq, mul_zero]⟩
  have hE_unit : IsUnit E := by
    have hEq : -(u : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) *
        (1 - (↑u⁻¹ : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) * A) = E := by
      rw [mul_sub, mul_one, neg_mul, sub_neg_eq_add, ← mul_assoc, u.mul_inv, one_mul, hu']
      abel
    exact hEq ▸ u.isUnit.neg.mul hnil.isUnit_one_sub
  have hE1 : E = 1 := by
    obtain ⟨v, hv⟩ := hE_unit
    have hmul := congrArg (· * (↑v⁻¹ : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4))) hE.eq
    simpa only [← hv, mul_assoc, v.mul_inv, mul_one] using hmul
  rw [hE1, one_mul, mul_one, mem_jacobson_iff] at hj
  have h0 : IsUnit (1 + 1 * (3 : ZMod 4)) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hj 0 1) 1
  exact (by decide : ¬ IsUnit (1 + 1 * (3 : ZMod 4))) h0

/-- Concrete `[Nontrivial]` separation of strongly clean and strongly rad-clean elements in
`Matrix (Fin 2) (Fin 2) (ZMod 4)`. -/
theorem exists_isStronglyCleanElem_and_not_isStronglyRadCleanElem_zmod_four :
    Nontrivial (_root_.Matrix (Fin 2) (Fin 2) (ZMod 4)) ∧
      ∃ A : _root_.Matrix (Fin 2) (Fin 2) (ZMod 4),
        _root_.Ring.IsStronglyCleanElem A ∧ ¬ PaperLib.Ring.IsStronglyRadCleanElem A :=
  ⟨nontrivial_of_ne 0 1 (by decide), zmodFourStronglyCleanNotRadCleanWitness,
    isStronglyCleanElem_zmodFourStronglyCleanNotRadCleanWitness,
    not_isStronglyRadCleanElem_zmodFourStronglyCleanNotRadCleanWitness⟩

end Matrix

namespace Int

/-- In `ℤ`, `3` is not strongly rad-clean. -/
theorem not_isStronglyRadCleanElem_three : ¬ PaperLib.Ring.IsStronglyRadCleanElem (3 : ℤ) := by
  rw [PaperLib.Ring.isStronglyRadCleanElem_iff_mem_jacobson]
  rintro ⟨e, he, hu, _, hj⟩
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl | rfl
  · rw [sub_zero, _root_.Int.isUnit_iff] at hu; omega
  · rw [one_mul, mul_one] at hj
    have h4 : IsUnit (1 + (3 : ℤ) * 1) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hj 1
    rw [_root_.Int.isUnit_iff] at h4; omega

/-- In `ℤ`, `-1` is strongly rad-clean while `1 - (-1) = 2` is not, showing that strong
rad-cleanness is not invariant under `a ↦ 1 - a`. -/
theorem isStronglyRadCleanElem_neg_one_and_not_one_sub :
    PaperLib.Ring.IsStronglyRadCleanElem (-1 : ℤ) ∧
      ¬ PaperLib.Ring.IsStronglyRadCleanElem (1 - (-1 : ℤ)) := by
  refine ⟨PaperLib.Ring.isStronglyRadCleanElem_of_isUnit isUnit_one.neg, fun h ↦ ?_⟩
  rw [show (1 - (-1 : ℤ)) = 2 by norm_num,
    PaperLib.Ring.isStronglyRadCleanElem_iff_mem_jacobson] at h
  obtain ⟨e, he, hu, _, hj⟩ := h
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl | rfl
  · rw [sub_zero, _root_.Int.isUnit_iff] at hu; omega
  · rw [one_mul, mul_one] at hj
    have h3 : IsUnit (1 + (2 : ℤ) * 1) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hj 1
    rw [_root_.Int.isUnit_iff] at h3; omega

end Int

end PaperLib
