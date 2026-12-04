module

public import PaperLib.RingTheory.Valuation.Ramification.Ostrowski
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Smooth.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LaurentSeries
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.LaurentSeries.LocalField

/-!
# Unramified, Tame, and Purely Wild Valuation Extensions; Étale and Smooth Structure

Defines unramified, tamely ramified, and purely wildly ramified finite extensions of Henselian
valued fields, establishes their tower laws, equivalence invariance, and separability, and proves
that finite unramified extensions admit a primitive integral generator whose valuation subring is
monogenic, standard étale, and smooth.

## Main declarations

* `ValuationSubring.IsUnramifiedValExt`, `ValuationSubring.IsTameValExt`,
  `ValuationSubring.IsPurelyWildValExt`: classification predicates for finite valuation extensions,
  with named accessors (`extRamificationIndex_eq_one`, `coprime`,
  `exists_extRamificationIndex_eq_pow`, `isSeparable_residueField`,
  `isPurelyInseparable_residueField`, `finrank_eq_inertiaDegree`, `finrank_eq_mul`,
  `finiteDimensional`).
* `ValuationSubring.isTameValExt_tower`, `ValuationSubring.isUnramifiedValExt_tower`,
  `ValuationSubring.isPurelyWildValExt_tower`: tower laws over Henselian base rings.
* `ValuationSubring.IsTameValExt.isSeparable`, `ValuationSubring.IsUnramifiedValExt.isSeparable`,
  `ValuationSubring.finrank_eq_one_of_isSeparable_of_isPurelyInseparable`: separability of finite
  tame and unramified extensions.
* `ValuationSubring.exists_hensel_lift_of_isSeparable_residue`: Hensel lifting of separable residue
  elements to unramified subextensions.
* `ValuationSubring.exists_primitive_integral_generator_of_isUnramifiedValExt`,
  `ValuationSubring.isStandardEtale_of_isUnramifiedValExt`,
  `ValuationSubring.etale_of_isUnramifiedValExt`,
  `ValuationSubring.smooth_of_isUnramifiedValExt`: monogenicity, standard étaleness, and smoothness
  of finite unramified valuation subring extensions.
-/

@[expose] public section

open IsLocalRing Polynomial WithZero
open scoped IntermediateField LaurentSeries PowerSeries

namespace ValuationSubring

/-! ### 1. Unramified, Tame, and Purely Wild Extensions -/

section Predicates

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}

/-- A valuation extension `hAB` is *unramified* if `L / K` is finite, `e(B / A) = 1`,
`ResidueField B / ResidueField A` is separable, and `[L : K] = f(B / A)`. -/
def IsUnramifiedValExt (hAB : B.comap (algebraMap K L) = A) : Prop :=
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  extRamificationIndex hAB = 1 ∧ Algebra.IsSeparable (ResidueField A) (ResidueField B) ∧
    Module.finrank K L = inertiaDegree hAB ∧ FiniteDimensional K L

/-- Defining formula for `ValuationSubring.IsUnramifiedValExt`. -/
theorem isUnramifiedValExt_def (hAB : B.comap (algebraMap K L) = A) : IsUnramifiedValExt hAB ↔
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    extRamificationIndex hAB = 1 ∧ Algebra.IsSeparable (ResidueField A) (ResidueField B) ∧
      Module.finrank K L = inertiaDegree hAB ∧ FiniteDimensional K L := Iff.rfl

/-- An unramified valuation extension has ramification index `1`. -/
theorem IsUnramifiedValExt.extRamificationIndex_eq_one {hAB : B.comap (algebraMap K L) = A}
    (h : IsUnramifiedValExt hAB) : extRamificationIndex hAB = 1 := h.1

/-- An unramified valuation extension has separable residue field extension. -/
theorem IsUnramifiedValExt.isSeparable_residueField {hAB : B.comap (algebraMap K L) = A}
    (h : IsUnramifiedValExt hAB) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    Algebra.IsSeparable (ResidueField A) (ResidueField B) := h.2.1

/-- An unramified valuation extension satisfies `[L : K] = f(B / A)`. -/
theorem IsUnramifiedValExt.finrank_eq_inertiaDegree {hAB : B.comap (algebraMap K L) = A}
    (h : IsUnramifiedValExt hAB) : Module.finrank K L = inertiaDegree hAB := h.2.2.1

/-- An unramified valuation extension is finite-dimensional. -/
theorem IsUnramifiedValExt.finiteDimensional {hAB : B.comap (algebraMap K L) = A}
    (h : IsUnramifiedValExt hAB) : FiniteDimensional K L := h.2.2.2

/-- A valuation extension `hAB` is *tamely ramified* if `L / K` is finite, `gcd(p, e(B / A)) = 1`,
`ResidueField B / ResidueField A` is separable, and `[L : K] = e(B / A) * f(B / A)`. -/
def IsTameValExt (hAB : B.comap (algebraMap K L) = A) : Prop :=
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  Nat.Coprime (ringExpChar (ResidueField A)) (extRamificationIndex hAB) ∧
    Algebra.IsSeparable (ResidueField A) (ResidueField B) ∧
    Module.finrank K L = extRamificationIndex hAB * inertiaDegree hAB ∧ FiniteDimensional K L

/-- Defining formula for `ValuationSubring.IsTameValExt`. -/
theorem isTameValExt_def (hAB : B.comap (algebraMap K L) = A) : IsTameValExt hAB ↔
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    Nat.Coprime (ringExpChar (ResidueField A)) (extRamificationIndex hAB) ∧
      Algebra.IsSeparable (ResidueField A) (ResidueField B) ∧
      Module.finrank K L = extRamificationIndex hAB * inertiaDegree hAB ∧
      FiniteDimensional K L := Iff.rfl

/-- A tamely ramified extension has ramification index coprime to residue exponential
characteristic. -/
theorem IsTameValExt.coprime {hAB : B.comap (algebraMap K L) = A}
    (h : IsTameValExt hAB) :
    Nat.Coprime (ringExpChar (ResidueField A)) (extRamificationIndex hAB) := h.1

/-- A tamely ramified extension has separable residue field extension. -/
theorem IsTameValExt.isSeparable_residueField {hAB : B.comap (algebraMap K L) = A}
    (h : IsTameValExt hAB) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    Algebra.IsSeparable (ResidueField A) (ResidueField B) := h.2.1

/-- A tamely ramified extension is defectless: `[L : K] = e(B / A) * f(B / A)`. -/
theorem IsTameValExt.finrank_eq_mul {hAB : B.comap (algebraMap K L) = A}
    (h : IsTameValExt hAB) :
    Module.finrank K L = extRamificationIndex hAB * inertiaDegree hAB := h.2.2.1

/-- A tamely ramified valuation extension is finite-dimensional. -/
theorem IsTameValExt.finiteDimensional {hAB : B.comap (algebraMap K L) = A}
    (h : IsTameValExt hAB) : FiniteDimensional K L := h.2.2.2

/-- A valuation extension `hAB` is *purely wildly ramified* if `L / K` is finite, `e(B / A)` is a
power of `ringExpChar (ResidueField A)`, and `ResidueField B / ResidueField A` is purely
inseparable. -/
def IsPurelyWildValExt (hAB : B.comap (algebraMap K L) = A) : Prop :=
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  (∃ n : ℕ, extRamificationIndex hAB = (ringExpChar (ResidueField A)) ^ n) ∧
    IsPurelyInseparable (ResidueField A) (ResidueField B) ∧ FiniteDimensional K L

/-- Defining formula for `ValuationSubring.IsPurelyWildValExt`. -/
theorem isPurelyWildValExt_def (hAB : B.comap (algebraMap K L) = A) : IsPurelyWildValExt hAB ↔
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    (∃ n : ℕ, extRamificationIndex hAB = (ringExpChar (ResidueField A)) ^ n) ∧
      IsPurelyInseparable (ResidueField A) (ResidueField B) ∧ FiniteDimensional K L := Iff.rfl

/-- A purely wildly ramified extension has ramification index a power of the residue exponent
characteristic. -/
theorem IsPurelyWildValExt.exists_extRamificationIndex_eq_pow {hAB : B.comap (algebraMap K L) = A}
    (h : IsPurelyWildValExt hAB) :
    ∃ n : ℕ, extRamificationIndex hAB = (ringExpChar (ResidueField A)) ^ n := h.1

/-- A purely wildly ramified extension has purely inseparable residue field extension. -/
theorem IsPurelyWildValExt.isPurelyInseparable_residueField {hAB : B.comap (algebraMap K L) = A}
    (h : IsPurelyWildValExt hAB) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    IsPurelyInseparable (ResidueField A) (ResidueField B) := h.2.1

/-- A purely wildly ramified valuation extension is finite-dimensional. -/
theorem IsPurelyWildValExt.finiteDimensional {hAB : B.comap (algebraMap K L) = A}
    (h : IsPurelyWildValExt hAB) : FiniteDimensional K L := h.2.2

/-- `IsUnramifiedValExt hAB` is equivalent to `IsTameValExt hAB ∧ extRamificationIndex hAB = 1`. -/
theorem isUnramifiedValExt_iff_isTameValExt_and_extRamificationIndex_eq_one
    (hAB : B.comap (algebraMap K L) = A) :
    IsUnramifiedValExt hAB ↔ IsTameValExt hAB ∧ extRamificationIndex hAB = 1 :=
  ⟨fun ⟨he, hs, hd, hfin⟩ ↦ ⟨⟨he ▸ Nat.coprime_one_right _, hs, by rw [he, one_mul, hd], hfin⟩, he⟩,
   fun ⟨⟨_, hs, hd, hfin⟩, he⟩ ↦ ⟨he, hs, by rw [he, one_mul] at hd; exact hd, hfin⟩⟩

/-- Every unramified valuation extension is tamely ramified. -/
theorem IsUnramifiedValExt.isTameValExt {hAB : B.comap (algebraMap K L) = A}
    (h : IsUnramifiedValExt hAB) : IsTameValExt hAB :=
  ((isUnramifiedValExt_iff_isTameValExt_and_extRamificationIndex_eq_one hAB).mp h).1

/-- Over Henselian `A` and finite `L / K`, `IsTameValExt hAB` is equivalent to `gcd(p, e) = 1`,
separable residue extension, and `henselianDefect hAB = 1`. -/
theorem isTameValExt_iff_henselianDefect_eq_one [FiniteDimensional K L] [HenselianLocalRing A]
    (hAB : B.comap (algebraMap K L) = A) :
    IsTameValExt hAB ↔
      let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
      Nat.Coprime (ringExpChar (ResidueField A)) (extRamificationIndex hAB) ∧
        Algebra.IsSeparable (ResidueField A) (ResidueField B) ∧ henselianDefect hAB = 1 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hmul := finrank_eq_henselianDefect_mul hAB
  have hpos := Nat.mul_pos (extRamificationIndex_pos hAB) (inertiaDegree_pos hAB)
  exact ⟨fun ⟨hd, _⟩ ↦ Nat.eq_of_mul_eq_mul_right hpos (by rw [one_mul, ← mul_assoc, ← hmul, hd]),
    fun hd ↦ ⟨by rw [hmul, hd, one_mul], inferInstance⟩⟩

/-- When `inertiaDegree hAB = 1`, the residue field extension is separable. -/
theorem isSeparable_residueField_of_inertiaDegree_eq_one
    (hAB : B.comap (algebraMap K L) = A) (hf1 : inertiaDegree hAB = 1) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    Algebra.IsSeparable (ResidueField A) (ResidueField B) := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  change Algebra.IsSeparable (ResidueField A) (ResidueField B)
  exact Algebra.IsSeparable.of_algHom _ _ (AlgEquiv.ofBijective
    (Algebra.ofId (ResidueField A) (ResidueField B))
    ⟨(algebraMap (ResidueField A) (ResidueField B)).injective,
      (inertiaDegree_eq_one_iff_surjective hAB).mp hf1⟩).symm.toAlgHom

/-- When `inertiaDegree hAB = 1`, the residue field extension is purely inseparable. -/
theorem isPurelyInseparable_residueField_of_inertiaDegree_eq_one
    (hAB : B.comap (algebraMap K L) = A) (hf1 : inertiaDegree hAB = 1) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    IsPurelyInseparable (ResidueField A) (ResidueField B) := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  change IsPurelyInseparable (ResidueField A) (ResidueField B)
  rw [isPurelyInseparable_iff_pow_mem _ (ringExpChar (ResidueField A))]
  intro r; obtain ⟨x, hx⟩ := (inertiaDegree_eq_one_iff_surjective hAB).mp hf1 r
  exact ⟨0, x, by rw [pow_zero, pow_one]; exact hx⟩

/-- The trivial extension `A / A` is unramified. -/
@[simp] theorem isUnramifiedValExt_self (A : ValuationSubring K)
    (hAA : A.comap (algebraMap K K) = A := comap_algebraMap_self A) : IsUnramifiedValExt hAA :=
  ⟨extRamificationIndex_self A hAA,
   isSeparable_residueField_of_inertiaDegree_eq_one hAA (inertiaDegree_self A hAA),
   by rw [inertiaDegree_self A hAA, Module.finrank_self], inferInstance⟩

/-- The trivial extension `A / A` is tamely ramified. -/
@[simp] theorem isTameValExt_self (A : ValuationSubring K)
    (hAA : A.comap (algebraMap K K) = A := comap_algebraMap_self A) : IsTameValExt hAA :=
  (isUnramifiedValExt_self A hAA).isTameValExt

/-- The trivial extension `A / A` is purely wildly ramified. -/
@[simp] theorem isPurelyWildValExt_self (A : ValuationSubring K)
    (hAA : A.comap (algebraMap K K) = A := comap_algebraMap_self A) : IsPurelyWildValExt hAA :=
  ⟨⟨0, by rw [extRamificationIndex_self A hAA, pow_zero]⟩,
   isPurelyInseparable_residueField_of_inertiaDegree_eq_one hAA (inertiaDegree_self A hAA),
   inferInstance⟩

private theorem comap_symm_eq [Algebra K M] {C : ValuationSubring M} (σ : L ≃ₐ[K] M)
    (hBC : C.comap σ.toRingHom = B) : B.comap σ.symm.toRingHom = C := by
  ext x; rw [mem_comap, ← hBC, mem_comap]; simp

private theorem isTameValExt_of_algEquiv [Algebra K M] {C : ValuationSubring M}
    (hAB : B.comap (algebraMap K L) = A) (hAC : C.comap (algebraMap K M) = A)
    (σ : L ≃ₐ[K] M) (hBC : C.comap σ.toRingHom = B) (h : IsTameValExt hAB) : IsTameValExt hAC := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField C) := (residueFieldMap hAC).toAlgebra
  have := h.isSeparable_residueField; have := h.finiteDimensional
  let e := residueFieldEquivOfAlgEquiv hAB hAC σ hBC
  exact ⟨(extRamificationIndex_eq_of_algEquiv hAB hAC σ hBC) ▸ h.coprime,
    Algebra.IsSeparable.of_algHom (ResidueField A) (ResidueField B) e.symm.toAlgHom,
    by rw [← σ.toLinearEquiv.finrank_eq, h.finrank_eq_mul,
      extRamificationIndex_eq_of_algEquiv hAB hAC σ hBC,
      inertiaDegree_eq_of_algEquiv hAB hAC σ hBC],
    σ.toLinearEquiv.finiteDimensional⟩

/-- Equivalence of `IsTameValExt` across a valuation-preserving `K`-algebra equivalence. -/
theorem isTameValExt_iff_of_algEquiv [Algebra K M] {C : ValuationSubring M}
    (hAB : B.comap (algebraMap K L) = A) (hAC : C.comap (algebraMap K M) = A)
    (σ : L ≃ₐ[K] M) (hBC : C.comap σ.toRingHom = B) : IsTameValExt hAB ↔ IsTameValExt hAC :=
  ⟨isTameValExt_of_algEquiv hAB hAC σ hBC,
   isTameValExt_of_algEquiv hAC hAB σ.symm (comap_symm_eq σ hBC)⟩

/-- Equivalence of `IsUnramifiedValExt` across a valuation-preserving `K`-algebra equivalence. -/
theorem isUnramifiedValExt_iff_of_algEquiv [Algebra K M] {C : ValuationSubring M}
    (hAB : B.comap (algebraMap K L) = A) (hAC : C.comap (algebraMap K M) = A)
    (σ : L ≃ₐ[K] M) (hBC : C.comap σ.toRingHom = B) :
    IsUnramifiedValExt hAB ↔ IsUnramifiedValExt hAC := by
  rw [isUnramifiedValExt_iff_isTameValExt_and_extRamificationIndex_eq_one hAB,
    isUnramifiedValExt_iff_isTameValExt_and_extRamificationIndex_eq_one hAC,
    isTameValExt_iff_of_algEquiv hAB hAC σ hBC, extRamificationIndex_eq_of_algEquiv hAB hAC σ hBC]

private theorem isPurelyWildValExt_of_algEquiv [Algebra K M] {C : ValuationSubring M}
    (hAB : B.comap (algebraMap K L) = A) (hAC : C.comap (algebraMap K M) = A)
    (σ : L ≃ₐ[K] M) (hBC : C.comap σ.toRingHom = B) (h : IsPurelyWildValExt hAB) :
    IsPurelyWildValExt hAC := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField C) := (residueFieldMap hAC).toAlgebra
  let e := residueFieldEquivOfAlgEquiv hAB hAC σ hBC
  have hpi := h.isPurelyInseparable_residueField; have := h.finiteDimensional
  refine ⟨(extRamificationIndex_eq_of_algEquiv hAB hAC σ hBC) ▸ h.1, ?_,
    σ.toLinearEquiv.finiteDimensional⟩
  rw [isPurelyInseparable_iff_pow_mem _ (ringExpChar (ResidueField A))] at hpi ⊢
  intro c; obtain ⟨n, a, ha⟩ := hpi (e.symm c)
  exact ⟨n, a, by simpa [AlgEquiv.commutes] using congrArg e ha⟩

/-- Equivalence of `IsPurelyWildValExt` across a valuation-preserving `K`-algebra equivalence. -/
theorem isPurelyWildValExt_iff_of_algEquiv [Algebra K M] {C : ValuationSubring M}
    (hAB : B.comap (algebraMap K L) = A) (hAC : C.comap (algebraMap K M) = A)
    (σ : L ≃ₐ[K] M) (hBC : C.comap σ.toRingHom = B) :
    IsPurelyWildValExt hAB ↔ IsPurelyWildValExt hAC :=
  ⟨isPurelyWildValExt_of_algEquiv hAB hAC σ hBC,
   isPurelyWildValExt_of_algEquiv hAC hAB σ.symm (comap_symm_eq σ hBC)⟩

/-- **Tower characterization of tamely ramified extensions** over Henselian `A`. -/
theorem isTameValExt_tower [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional L M] [HenselianLocalRing A]
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A) :
    IsTameValExt hAC ↔ IsTameValExt hAB ∧ IsTameValExt hBC := by
  have := FiniteDimensional.trans K L M; have := henselianLocalRing_of_comap_eq A hAB
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra (ResidueField B) (ResidueField C) := (residueFieldMap hBC).toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField C) := (residueFieldMap hAC).toAlgebra
  have _ : IsScalarTower (ResidueField A) (ResidueField B) (ResidueField C) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (residueFieldMap_apply_residueFieldMap hAB hBC hAC x).symm
  have hsep : Algebra.IsSeparable (ResidueField A) (ResidueField C) ↔
      Algebra.IsSeparable (ResidueField A) (ResidueField B) ∧
        Algebra.IsSeparable (ResidueField B) (ResidueField C) :=
    ⟨fun _ ↦ ⟨Algebra.isSeparable_tower_bot_of_isSeparable (ResidueField A) (ResidueField B)
        (ResidueField C), Algebra.isSeparable_tower_top_of_isSeparable (ResidueField A)
        (ResidueField B) (ResidueField C)⟩,
      fun ⟨_, _⟩ ↦ Algebra.IsSeparable.trans (ResidueField A) (ResidueField B) (ResidueField C)⟩
  rw [isTameValExt_iff_henselianDefect_eq_one hAC, isTameValExt_iff_henselianDefect_eq_one hAB,
    isTameValExt_iff_henselianDefect_eq_one hBC, extRamificationIndex_tower hAB hBC hAC,
    Nat.coprime_mul_iff_right, ringExpChar_residueField_eq hAB,
    henselianDefect_tower hAB hBC hAC, mul_eq_one]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4, h5⟩ ↦
      ⟨⟨h1, (hsep.mp h3).1, h4⟩, ⟨h2, (hsep.mp h3).2, h5⟩⟩,
    fun ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ ↦ ⟨⟨h1, h4⟩, hsep.mpr ⟨h2, h5⟩, h3, h6⟩⟩

/-- **Tower characterization of unramified extensions** over Henselian `A`. -/
theorem isUnramifiedValExt_tower [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [FiniteDimensional K L] [FiniteDimensional L M] [HenselianLocalRing A]
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A) :
    IsUnramifiedValExt hAC ↔ IsUnramifiedValExt hAB ∧ IsUnramifiedValExt hBC := by
  rw [isUnramifiedValExt_iff_isTameValExt_and_extRamificationIndex_eq_one hAC,
    isUnramifiedValExt_iff_isTameValExt_and_extRamificationIndex_eq_one hAB,
    isUnramifiedValExt_iff_isTameValExt_and_extRamificationIndex_eq_one hBC,
    isTameValExt_tower hAB hBC hAC, extRamificationIndex_tower hAB hBC hAC, mul_eq_one]; tauto

/-- **Tower characterization of purely wildly ramified extensions.** -/
theorem isPurelyWildValExt_tower [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {C : ValuationSubring M} (hAB : B.comap (algebraMap K L) = A)
    (hBC : C.comap (algebraMap L M) = B) (hAC : C.comap (algebraMap K M) = A) :
    IsPurelyWildValExt hAC ↔ IsPurelyWildValExt hAB ∧ IsPurelyWildValExt hBC := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra (ResidueField B) (ResidueField C) := (residueFieldMap hBC).toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField C) := (residueFieldMap hAC).toAlgebra
  have _ : IsScalarTower (ResidueField A) (ResidueField B) (ResidueField C) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (residueFieldMap_apply_residueFieldMap hAB hBC hAC x).symm
  have hpi : IsPurelyInseparable (ResidueField A) (ResidueField C) ↔
      IsPurelyInseparable (ResidueField A) (ResidueField B) ∧
        IsPurelyInseparable (ResidueField B) (ResidueField C) :=
    ⟨fun _ ↦ ⟨IsPurelyInseparable.tower_bot (ResidueField A) (ResidueField B) (ResidueField C),
      IsPurelyInseparable.tower_top (ResidueField A) (ResidueField B) (ResidueField C)⟩,
      fun ⟨_, _⟩ ↦ IsPurelyInseparable.trans (ResidueField A) (ResidueField B) (ResidueField C)⟩
  rw [isPurelyWildValExt_def hAC, isPurelyWildValExt_def hAB, isPurelyWildValExt_def hBC,
    extRamificationIndex_tower hAB hBC hAC, ringExpChar_residueField_eq hAB]
  have hpow : (∃ n : ℕ, extRamificationIndex hAB * extRamificationIndex hBC =
      (ringExpChar (ResidueField A)) ^ n) ↔
      (∃ a : ℕ, extRamificationIndex hAB = (ringExpChar (ResidueField A)) ^ a) ∧
        (∃ b : ℕ, extRamificationIndex hBC = (ringExpChar (ResidueField A)) ^ b) := by
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a + b, by rw [ha, hb, pow_add]⟩⟩
    rcases ringExpChar_cases (ResidueField A) with ⟨h1, _⟩ | ⟨hp, _⟩
    · rw [h1, one_pow, mul_eq_one] at hn
      exact ⟨⟨0, by rw [hn.1, pow_zero]⟩, ⟨0, by rw [hn.2, pow_zero]⟩⟩
    · obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).mp ⟨extRamificationIndex hBC, hn.symm⟩
      obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp ⟨_, by rw [mul_comm, hn]⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  exact ⟨fun ⟨h1, h2, hfin⟩ ↦
      ⟨⟨(hpow.mp h1).1, (hpi.mp h2).1, FiniteDimensional.left K L M⟩,
       ⟨(hpow.mp h1).2, (hpi.mp h2).2, FiniteDimensional.right K L M⟩⟩,
    fun ⟨⟨h1, h2, hfin1⟩, ⟨h3, h4, hfin2⟩⟩ ↦
      ⟨hpow.mpr ⟨h1, h3⟩, hpi.mpr ⟨h2, h4⟩, FiniteDimensional.trans K L M⟩⟩

/-- Every subextension of a finite tamely ramified extension over Henselian `A` is tame. -/
theorem isTameValExt_of_le [HenselianLocalRing A] (hAB : B.comap (algebraMap K L) = A)
    {F E : IntermediateField K L} [FiniteDimensional K E] (hFE : F ≤ E)
    (hE : IsTameValExt (comap_intermediateField hAB E)) :
    IsTameValExt (comap_intermediateField hAB F) := by
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  have _ : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := FiniteDimensional.left K F E; have := FiniteDimensional.right K F E
  exact ((isTameValExt_tower (comap_intermediateField hAB F) (by ext w; rfl) _).mp hE).1

/-- Every subextension of a finite unramified extension over Henselian `A` is unramified. -/
theorem isUnramifiedValExt_of_le [HenselianLocalRing A] (hAB : B.comap (algebraMap K L) = A)
    {F E : IntermediateField K L} [FiniteDimensional K E] (hFE : F ≤ E)
    (hE : IsUnramifiedValExt (comap_intermediateField hAB E)) :
    IsUnramifiedValExt (comap_intermediateField hAB F) := by
  let _ : Algebra F E := (IntermediateField.inclusion hFE).toAlgebra
  have _ : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := FiniteDimensional.left K F E; have := FiniteDimensional.right K F E
  exact ((isUnramifiedValExt_tower (comap_intermediateField hAB F) (by ext w; rfl) _).mp hE).1

/-- A field extension that is both separable and purely inseparable has degree `1`. -/
theorem finrank_eq_one_of_isSeparable_of_isPurelyInseparable (F E : Type*) [Field F]
    [Field E] [Algebra F E] [Algebra.IsSeparable F E] [IsPurelyInseparable F E] :
    Module.finrank F E = 1 :=
  (AlgEquiv.ofBijective (Algebra.ofId F E) ⟨(algebraMap F E).injective,
    fun x ↦ (isPurelyInseparable_iff.mp ‹_› x).2 (Algebra.IsSeparable.isSeparable F x)⟩
    ).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self F)

private theorem expChar_residueField_of_prime (A : ValuationSubring K) (hq : (ringExpChar K).Prime)
    [CharP K (ringExpChar K)] : ExpChar (ResidueField A) (ringExpChar K) :=
  have : CharP (ResidueField A) (ringExpChar K) := (CharP.charP_iff_prime_eq_zero hq).mpr
    (by rw [← map_natCast (residue A), (Subtype.ext (by simp) : ((ringExpChar K : ℕ) : A) = 0),
      map_zero])
  ExpChar.prime hq

/-- A finite purely inseparable field extension induces a purely inseparable residue extension. -/
theorem isPurelyInseparable_residueField_of_isPurelyInseparable [FiniteDimensional K L]
    [IsPurelyInseparable K L] (hAB : B.comap (algebraMap K L) = A) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    IsPurelyInseparable (ResidueField A) (ResidueField B) := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  rcases ringExpChar_cases K with ⟨hq1, _⟩ | ⟨hq_prime, _⟩
  · obtain ⟨k, hk⟩ := IsPurelyInseparable.finrank_eq_pow K L (ringExpChar K)
    exact isPurelyInseparable_residueField_of_inertiaDegree_eq_one hAB
      (le_antisymm ((by simpa [hq1] using hk : Module.finrank K L = 1) ▸
        inertiaDegree_le_finrank hAB) (inertiaDegree_pos hAB))
  · have := expChar_residueField_of_prime A hq_prime
    rw [isPurelyInseparable_iff_pow_mem _ (ringExpChar K)]; intro r
    obtain ⟨y, rfl⟩ := residue_surjective r
    obtain ⟨m, z, hz⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) y.1
    refine ⟨m, residue A ⟨z, by rw [← hAB, mem_comap, hz]; exact B.pow_mem y.2 _⟩, ?_⟩
    change residueFieldMap hAB _ = (residue B y) ^ (ringExpChar K ^ m)
    rw [residueFieldMap_residue, ← map_pow]; congr 1; ext; exact hz

/-- The degree of a finite purely inseparable extension `L / K` is a power of
`ringExpChar (ResidueField A)`. -/
theorem exists_finrank_eq_pow_ringExpChar_of_isPurelyInseparable [FiniteDimensional K L]
    [IsPurelyInseparable K L] (A : ValuationSubring K) :
    ∃ k : ℕ, Module.finrank K L = (ringExpChar (ResidueField A)) ^ k := by
  obtain ⟨k, hk⟩ := IsPurelyInseparable.finrank_eq_pow K L (ringExpChar K)
  rcases ringExpChar_cases K with ⟨hq1, _⟩ | ⟨hq_prime, _⟩
  · exact ⟨0, by rw [pow_zero, hk, hq1, one_pow]⟩
  · have := expChar_residueField_of_prime A hq_prime
    exact ⟨k, by rw [ringExpChar.eq (ResidueField A) (ringExpChar K), hk]⟩

/-- Every finite tamely ramified extension of Henselian valued fields is separable. -/
theorem IsTameValExt.isSeparable [FiniteDimensional K L] [HenselianLocalRing A]
    {hAB : B.comap (algebraMap K L) = A} (htame : IsTameValExt hAB) : Algebra.IsSeparable K L := by
  let L₀ := separableClosure K L; let B₀ : ValuationSubring L₀ := B.comap (algebraMap L₀ L)
  have hB₀ : B.comap (algebraMap L₀ L) = B₀ := rfl
  have hAB₀ : B₀.comap (algebraMap K L₀) = A := comap_intermediateField hAB L₀
  have htame_top := ((isTameValExt_tower hAB₀ hB₀ hAB).mp htame).2
  have := henselianLocalRing_of_comap_eq A hAB₀
  have := isPurelyInseparable_residueField_of_isPurelyInseparable hB₀
  have hf1 : inertiaDegree hB₀ = 1 := by
    let _ : Algebra (ResidueField B₀) (ResidueField B) := (residueFieldMap hB₀).toAlgebra
    have := htame_top.isSeparable_residueField; rw [inertiaDegree_def]
    exact finrank_eq_one_of_isSeparable_of_isPurelyInseparable _ _
  obtain ⟨k, hk⟩ := exists_finrank_eq_pow_ringExpChar_of_isPurelyInseparable (L := L) B₀
  have hdeg_e : Module.finrank L₀ L = extRamificationIndex hB₀ := by
    rw [htame_top.finrank_eq_mul, hf1, mul_one]
  have he1 : extRamificationIndex hB₀ = 1 :=
    (Nat.coprime_self _).1 (by simpa [← hk, hdeg_e] using htame_top.coprime.pow_left k)
  have htop : L₀ = ⊤ := intermediateField_eq_top_of_finrank_eq
    (by rw [← Module.finrank_mul_finrank K L₀ L, hdeg_e, he1, mul_one])
  exact Algebra.IsSeparable.of_algHom K L₀
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq htop.symm)).toAlgHom

/-- Every finite unramified extension of Henselian valued fields is separable. -/
theorem IsUnramifiedValExt.isSeparable [FiniteDimensional K L] [HenselianLocalRing A]
    {hAB : B.comap (algebraMap K L) = A} (hunr : IsUnramifiedValExt hAB) :
    Algebra.IsSeparable K L := hunr.isTameValExt.isSeparable

/-- For finite Galois `L / K` over Henselian `A`, `inertiaField B K / K` is unramified. -/
theorem isUnramifiedValExt_inertiaField [FiniteDimensional K L] [IsGalois K L]
    [HenselianLocalRing A] (hAB : B.comap (algebraMap K L) = A) :
    IsUnramifiedValExt (comap_intermediateField hAB (inertiaField B K)) :=
  ⟨inertiaField_extRamificationIndex_eq_one hAB,
   inertiaField_residueField_isSeparable hAB, (inertiaField_inertiaDegree_eq_finrank hAB).symm,
   inferInstance⟩

/-- For finite Galois `L / K` over Henselian `A`, `ramificationField B K / K` is tame. -/
theorem isTameValExt_ramificationField [FiniteDimensional K L] [IsGalois K L]
    [HenselianLocalRing A] (hAB : B.comap (algebraMap K L) = A) :
    IsTameValExt (comap_intermediateField hAB (ramificationField B K)) := by
  let Ki := inertiaField B K; let Kr := ramificationField B K
  let _ : Algebra Ki Kr :=
    (IntermediateField.inclusion (inertiaField_le_ramificationField B K)).toAlgebra
  have _ : IsScalarTower K Ki Kr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower Ki Kr L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := FiniteDimensional.left Ki Kr L
  have hcop := coprime_ringExpChar_extRamificationIndex_ramificationField hAB
  rw [← ringExpChar_residueField_eq (comap_intermediateField hAB Ki)] at hcop
  exact (isTameValExt_tower (comap_intermediateField hAB Ki)
    (comap_ramificationField_eq_inertiaField B K) (comap_intermediateField hAB Kr)).mpr
    ⟨(isUnramifiedValExt_inertiaField hAB).isTameValExt,
     ⟨hcop, isSeparable_residueField_of_inertiaDegree_eq_one _
        (ramificationField_inertiaDegree_eq_one hAB),
      by rw [ramificationField_extRamificationIndex_eq_finrank hAB,
        ramificationField_inertiaDegree_eq_one hAB, mul_one], inferInstance⟩⟩

end Predicates

/-! ### 2. Hensel Lifting, Monogenicity, and Standard Étale Structure of Unramified Extensions -/

section UnramifiedEtale

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}

private theorem exists_monic_map_residue_eq (A : ValuationSubring K) (g : (ResidueField A)[X])
    (hg : g.Monic) : ∃ f : A[X], f.Monic ∧ f.map (residue A) = g := by
  obtain ⟨f₀, hf₀⟩ := Polynomial.map_surjective (residue A) residue_surjective g
  let d := g.natDegree; let s : A[X] := ∑ i ∈ Finset.range d, C (f₀.coeff i) * X ^ i
  have hs_coeff : ∀ j, s.coeff j = if j < d then f₀.coeff j else 0 := fun j ↦ by
    change (Polynomial.lcoeff A j) s = _; rw [map_sum]; simp [coeff_C_mul, coeff_X_pow]
  have hs_deg : s.degree < (X ^ d : A[X]).degree := by
    rw [degree_X_pow]; by_cases hs0 : s = 0
    · rw [hs0, degree_zero]; exact WithBot.bot_lt_coe d
    · rw [degree_eq_natDegree hs0, Nat.cast_lt]; by_contra hge
      exact leadingCoeff_ne_zero.mpr hs0
        (by rw [leadingCoeff, hs_coeff, ite_eq_right_iff.mpr fun h ↦ absurd h hge])
  refine ⟨X ^ d + s, (monic_X_pow d).add_of_left hs_deg, ?_⟩
  ext i; rw [coeff_map, coeff_add, coeff_X_pow, hs_coeff]
  rcases lt_trichotomy i d with hi | rfl | hi
  · simp [hi, hi.ne, ← coeff_map, hf₀]
  · simp only [↓reduceIte, lt_self_iff_false, add_zero, map_one]; exact hg.coeff_natDegree.symm
  · simp [hi.ne', hi.not_gt, coeff_eq_zero_of_natDegree_lt hi]

/-- **Hensel lifting of a separable residue element.** -/
theorem exists_hensel_lift_of_isSeparable_residue [FiniteDimensional K L] [HenselianLocalRing A]
    (hAB : B.comap (algebraMap K L) = A) (β : ResidueField B)
    (hβ : let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
      IsSeparable (ResidueField A) β) :
    let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
    let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
    ∃ (θ : B) (f : A[X]),
      f.Monic ∧ f.map (residue A) = minpoly (ResidueField A) β ∧ aeval θ f = 0 ∧
      IsUnit (aeval θ f.derivative) ∧ residue B θ = β ∧ minpoly K (θ : L) = f.map A.subtype ∧
      IsUnramifiedValExt (comap_intermediateField hAB K⟮(θ : L)⟯) ∧
      Module.finrank K K⟮(θ : L)⟯ = (minpoly (ResidueField A) β).natDegree := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
  have := finiteDimensional_residueField_of_comap_eq hAB
  have := henselianLocalRing_of_comap_eq A hAB
  set g := minpoly (ResidueField A) β
  have hg_mon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ResidueField A) β)
  obtain ⟨f, hf_mon, hf_red⟩ := exists_monic_map_residue_eq A g hg_mon
  let fB : B[X] := f.map (restrictAlgebraMap hAB)
  have hfB_red : fB.map (residue B) = g.map (residueFieldMap hAB) := by
    simp only [fB, ← hf_red, Polynomial.map_map]; congr 1
  obtain ⟨a₀, ha₀⟩ := residue_surjective β
  have ha₀_eval : fB.eval a₀ ∈ maximalIdeal B := by
    rw [← residue_eq_zero_iff, ← eval_map_apply, hfB_red, ha₀, ← eval₂_eq_eval_map]
    exact minpoly.aeval _ β
  have ha₀_der : IsUnit (fB.derivative.eval a₀) := by
    rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply, ← derivative_map, hfB_red, ha₀]; intro h0
    obtain ⟨u, v, huv⟩ := Polynomial.Separable.map (f := residueFieldMap hAB) hβ
    have h1 := congrArg (Polynomial.eval β) huv
    have hg0 : eval₂ (residueFieldMap hAB) β g = 0 := minpoly.aeval _ β
    rw [eval_add, eval_mul, eval_mul, eval_one, ← eval₂_eq_eval_map] at h1
    change eval β u * eval₂ (residueFieldMap hAB) β g +
      eval β v * eval β (derivative (g.map (residueFieldMap hAB))) = 1 at h1
    rw [hg0, h0, mul_zero, mul_zero, add_zero] at h1; exact zero_ne_one h1
  obtain ⟨θ, hθ_root, hθ_mod⟩ :=
    HenselianLocalRing.is_henselian fB (hf_mon.map _) a₀ ha₀_eval ha₀_der
  have hθ_res : residue B θ = β := (Ideal.Quotient.eq.mpr hθ_mod).trans ha₀
  have hθ_aeval : aeval θ f = 0 := by rwa [aeval_def, eval₂_eq_eval_map]
  have hθ_der : IsUnit (aeval θ f.derivative) := (residue_ne_zero_iff_isUnit _).mp
    ((by rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, ← eval_map_apply, ← eval_map_apply,
           hθ_res, ha₀]; rfl :
      residue B (aeval θ f.derivative) = residue B (fB.derivative.eval a₀)) ▸
      (residue_ne_zero_iff_isUnit _).mpr ha₀_der)
  have hθ_aevalK : aeval (θ : L) (f.map A.subtype) = 0 := by
    have h := congrArg B.subtype hθ_aeval
    rw [map_zero, aeval_def, Polynomial.hom_eval₂] at h; rw [aeval_def, eval₂_map]; exact h
  let E := K⟮(θ : L)⟯; let BE : ValuationSubring E := B.comap (algebraMap E L)
  have hBE : B.comap (algebraMap E L) = BE := rfl
  have hABE : BE.comap (algebraMap K E) = A := comap_intermediateField hAB E
  let _ : Algebra (ResidueField A) (ResidueField BE) := (residueFieldMap hABE).toAlgebra
  let _ : Algebra (ResidueField BE) (ResidueField B) := (residueFieldMap hBE).toAlgebra
  have _ : IsScalarTower (ResidueField A) (ResidueField BE) (ResidueField B) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (residueFieldMap_apply_residueFieldMap hABE hBE hAB x).symm
  let θE_res : ResidueField BE :=
    residue BE ⟨⟨θ.1, IntermediateField.mem_adjoin_simple_self K (θ : L)⟩, θ.2⟩
  have hmin_res_eq : minpoly (ResidueField A) θE_res = g :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible (Algebra.IsIntegral.isIntegral β))
      ((residueFieldMap hBE).injective <| by
        rw [map_zero]; have hφ := (aeval_algHom_apply
          (IsScalarTower.toAlgHom (ResidueField A) (ResidueField BE) (ResidueField B))
          θE_res g).symm
        change IsScalarTower.toAlgHom (ResidueField A) (ResidueField BE) (ResidueField B)
          (aeval θE_res g) = 0
        rw [hφ]; change aeval (residueFieldMap hBE θE_res) g = 0
        rw [(residueFieldMap_residue hBE _).trans hθ_res]; exact minpoly.aeval _ β) hg_mon).symm
  have hdeg_f : (f.map A.subtype).natDegree = g.natDegree := by
    rw [hf_mon.natDegree_map, ← hf_red, hf_mon.natDegree_map]
  have := finiteDimensional_residueField_of_comap_eq hABE
  have hle1 : g.natDegree ≤ inertiaDegree hABE := by
    rw [← hmin_res_eq, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θE_res),
      inertiaDegree_def]
    exact Submodule.finrank_le (IntermediateField.adjoin (ResidueField A) {θE_res}).toSubmodule
  have hle3 : Module.finrank K E ≤ g.natDegree := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (θ : L)), ← hdeg_f]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K (θ : L) hθ_aevalK) (hf_mon.map _).ne_zero
  have hdeg_eq : Module.finrank K E = g.natDegree :=
    le_antisymm hle3 (hle1.trans (inertiaDegree_le_finrank hABE))
  have hf_eq : inertiaDegree hABE = g.natDegree :=
    le_antisymm ((inertiaDegree_le_finrank hABE).trans hle3) hle1
  have he1 : extRamificationIndex hABE = 1 := by
    have hineq := extRamificationIndex_mul_inertiaDegree_le_finrank hABE
    have := extRamificationIndex_pos hABE; have := inertiaDegree_pos hABE
    rw [hf_eq, hdeg_eq] at hineq; exact le_antisymm (by nlinarith) ‹_›
  have hminK : minpoly K (θ : L) = f.map A.subtype := by
    have hdeg_min : (minpoly K (θ : L)).natDegree = (f.map A.subtype).natDegree := by
      rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (θ : L)), hdeg_eq,
        hdeg_f]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral _)) (hf_mon.map _)
      (minpoly.dvd K (θ : L) hθ_aevalK) hdeg_min.ge).symm
  have hres_sep : Algebra.IsSeparable (ResidueField A) (ResidueField BE) := by
    have hres_top : IntermediateField.adjoin (ResidueField A) {θE_res} = ⊤ :=
      intermediateField_eq_top_of_finrank_eq (by
        rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θE_res), hmin_res_eq,
          ← inertiaDegree_def, hf_eq])
    have : Algebra.IsSeparable (ResidueField A)
        (IntermediateField.adjoin (ResidueField A) {θE_res}) :=
      (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).mpr (by
        change (minpoly _ θE_res).Separable; rw [hmin_res_eq]; exact hβ)
    exact Algebra.IsSeparable.of_algHom (ResidueField A) _
      (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hres_top.symm)).toAlgHom
  exact ⟨θ, f, hf_mon, hf_red, hθ_aeval, hθ_der, hθ_res, hminK,
    ⟨he1, hres_sep, hdeg_eq.trans hf_eq.symm, inferInstance⟩, hdeg_eq⟩

/-- **Primitive element and monogenicity of finite unramified extensions.** -/
theorem exists_primitive_integral_generator_of_isUnramifiedValExt [FiniteDimensional K L]
    [HenselianLocalRing A] (hAB : B.comap (algebraMap K L) = A) (hunr : IsUnramifiedValExt hAB) :
    let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
    ∃ (θ : B) (f : A[X]),
      f.Monic ∧ aeval (θ : L) (f.map A.subtype) = 0 ∧ aeval θ f = 0 ∧
      IsUnit (aeval θ f.derivative) ∧ Algebra.adjoin K {(θ : L)} = ⊤ ∧
      Algebra.adjoin A {θ} = ⊤ ∧ ∃ e : B ≃ₐ[A] AdjoinRoot f, e θ = AdjoinRoot.root f := by
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
  have := finiteDimensional_residueField_of_comap_eq hAB; have := hunr.isSeparable_residueField
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element (ResidueField A) (ResidueField B)
  obtain ⟨θ, f, hf_mon, hf_red, hθ_aeval, hθ_der, hθ_res, hminK, -, hdegE⟩ :=
    exists_hensel_lift_of_isSeparable_residue hAB β (Algebra.IsSeparable.isSeparable _ β)
  have hE_top : K⟮(θ : L)⟯ = ⊤ := intermediateField_eq_top_of_finrank_eq (by
    rw [hdegE, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hβ,
      IntermediateField.finrank_top', ← inertiaDegree_def, hunr.finrank_eq_inertiaDegree])
  have hadjK_top : Algebra.adjoin K {(θ : L)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (θ : L)), hE_top]; rfl
  let pbK : PowerBasis K L :=
    (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (θ : L))).map
      ((IntermediateField.equivOfEq hE_top).trans IntermediateField.topEquiv)
  set n := pbK.dim
  have hminK_deg : (minpoly K (θ : L)).natDegree = n := by
    change _ = (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (θ : L))).dim
    rw [IntermediateField.adjoin.powerBasis_dim]
  have hf_deg : f.natDegree = n := by rw [← hminK_deg, hminK, hf_mon.natDegree_map]
  have hβ_li : LinearIndependent (ResidueField A) (fun j : Fin n ↦ β ^ (j : ℕ)) := by
    let pbβ : PowerBasis (ResidueField A) (ResidueField B) :=
      (IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral β)).map
        ((IntermediateField.equivOfEq hβ).trans IntermediateField.topEquiv)
    have hdim : pbβ.dim = n := by
      change (IntermediateField.adjoin.powerBasis
        (Algebra.IsIntegral.isIntegral (R := ResidueField A) β)).dim = n
      rw [IntermediateField.adjoin.powerBasis_dim, ← hf_red, hf_mon.natDegree_map, hf_deg]
    have hcomp := pbβ.basis.linearIndependent.comp (Fin.cast hdim.symm) (Fin.cast_injective _)
    rwa [show (pbβ.basis ∘ Fin.cast hdim.symm) = (fun j : Fin n ↦ β ^ (j : ℕ)) from
      funext fun j ↦ by simp only [Function.comp_apply, PowerBasis.basis_eq_pow]; simp [pbβ]]
      at hcomp
  have hadjA_top : Algebra.adjoin A {θ} = ⊤ := by
    refine le_antisymm _root_.le_top fun x _ ↦ ?_
    let a : Fin n → K := fun j ↦ pbK.basis.repr (x : L) j
    have hx_sum : (x : L) = ∑ j : Fin n, algebraMap K L (a j) * (θ : L) ^ (j : ℕ) := by
      conv_lhs => rw [← pbK.basis.sum_repr (x : L)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [PowerBasis.basis_eq_pow, Algebra.smul_def]; simp [a, pbK]
    have ha_mem : ∀ j : Fin n, a j ∈ A := by
      by_contra hnot; push Not at hnot; obtain ⟨j₁, hj₁⟩ := hnot
      obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image Finset.univ
        (fun j ↦ A.valuation (a j)) ⟨j₁, Finset.mem_univ _⟩
      have hgt1 : 1 < A.valuation (a j₀) :=
        (lt_of_not_ge fun hle ↦ hj₁ ((A.valuation_le_one_iff _).mp hle)).trans_le
          (hj₀_max j₁ (Finset.mem_univ _))
      have haj₀_ne : a j₀ ≠ 0 := fun h0 ↦
        not_lt_of_ge (zero_le : (0 : A.ValueGroup) ≤ 1) (by rwa [h0, map_zero] at hgt1)
      have hinv_lt : A.valuation (a j₀)⁻¹ < 1 := by
        rwa [map_inv₀, inv_lt_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr haj₀_ne))]
      have hinv_mem : (a j₀)⁻¹ ∈ A := (A.valuation_le_one_iff _).mp hinv_lt.le
      let b : Fin n → A := fun j ↦ ⟨(a j₀)⁻¹ * a j, (A.valuation_le_one_iff _).mp (by
        rw [map_mul, map_inv₀]
        exact (inv_mul_le_iff₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr haj₀_ne))).mpr
          (by rw [mul_one]; exact hj₀_max j (Finset.mem_univ _)))⟩
      have hb_sum : (∑ j : Fin n, restrictAlgebraMap hAB (b j) * θ ^ (j : ℕ)) =
          restrictAlgebraMap hAB ⟨(a j₀)⁻¹, hinv_mem⟩ * x := B.subtype_injective (by
        simp only [map_sum, map_mul, map_pow]
        change (∑ j : Fin n, algebraMap K L ((a j₀)⁻¹ * a j) * (θ : L) ^ (j : ℕ)) =
          algebraMap K L (a j₀)⁻¹ * (x : L)
        rw [hx_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc])
      have hres_sum : residue B (∑ j : Fin n, restrictAlgebraMap hAB (b j) * θ ^ (j : ℕ)) =
          ∑ j : Fin n, residue A (b j) • β ^ (j : ℕ) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, map_pow, hθ_res]; change residueFieldMap hAB (residue A (b j)) * _ = _
        rw [Algebra.smul_def]; rfl
      have hinv_res : residue B (restrictAlgebraMap hAB ⟨(a j₀)⁻¹, hinv_mem⟩) = 0 := by
        change residueFieldMap hAB (residue A ⟨(a j₀)⁻¹, hinv_mem⟩) = 0
        rw [(residue_eq_zero_iff _).mpr (coe_mem_nonunits_iff.mp (A.mem_nonunits_iff.mpr hinv_lt)),
          map_zero]
      have hc := Fintype.linearIndependent_iff.mp hβ_li (fun j ↦ residue A (b j))
        (by rw [← hres_sum, hb_sum, map_mul, hinv_res, zero_mul]) j₀
      rw [show b j₀ = 1 from Subtype.ext (inv_mul_cancel₀ haj₀_ne), map_one] at hc
      exact one_ne_zero hc
    rw [show x = ∑ j : Fin n, restrictAlgebraMap hAB ⟨a j, ha_mem j⟩ * θ ^ (j : ℕ) from
      B.subtype_injective (by simp only [map_sum, map_mul, map_pow]; exact hx_sum)]
    exact Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton θ)) _)
  let φ : AdjoinRoot f →ₐ[A] B := AdjoinRoot.liftAlgHom f (Algebra.ofId A B) θ hθ_aeval
  have hφ_surj : Function.Surjective φ := fun b ↦
    ((le_antisymm _root_.le_top (by
      rw [← hadjA_top, Algebra.adjoin_le_iff]; intro y hy; rw [Set.mem_singleton_iff.mp hy]
      exact ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root _ _ _ _⟩) : φ.range = ⊤) ▸
      Algebra.mem_top : b ∈ φ.range)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro z hz
    obtain ⟨p, hp_deg, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq hf_mon z
    have hp_evalK : aeval (θ : L) (p.map A.subtype) = 0 := by
      have h1 : aeval θ p = 0 := by
        change φ (AdjoinRoot.mk f p) = 0 at hz
        rwa [show φ (AdjoinRoot.mk f p) = aeval θ p from AdjoinRoot.liftAlgHom_mk _ _ _ _ _] at hz
      have h2 := congrArg B.subtype h1
      rw [map_zero, aeval_def, Polynomial.hom_eval₂] at h2; rw [aeval_def, eval₂_map]; exact h2
    have hp_zeroK : p.map A.subtype = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd K (θ : L) hp_evalK) hne
      have hlt_deg : (p.map A.subtype).degree < f.degree := degree_map_le.trans_lt hp_deg
      rw [degree_eq_natDegree hne, degree_eq_natDegree hf_mon.ne_zero, Nat.cast_lt] at hlt_deg
      rw [hminK_deg, ← hf_deg] at hle; omega
    have hp0 : p = 0 := Polynomial.map_injective A.subtype A.subtype_injective
      (by simpa only [Polynomial.map_zero] using hp_zeroK)
    rw [hp0, map_zero]
  let e : AdjoinRoot f ≃ₐ[A] B := AlgEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  exact ⟨θ, f, hf_mon, hminK ▸ minpoly.aeval K (θ : L), hθ_aeval, hθ_der, hadjK_top, hadjA_top,
    e.symm, e.injective <| by
      rw [e.apply_symm_apply]; change θ = φ (AdjoinRoot.root f)
      exact (AdjoinRoot.liftAlgHom_root _ _ _ _).symm⟩

/-- Every finite unramified valuation subring extension over Henselian `A` is standard étale. -/
theorem isStandardEtale_of_isUnramifiedValExt [FiniteDimensional K L] [HenselianLocalRing A]
    (hAB : B.comap (algebraMap K L) = A) (hunr : IsUnramifiedValExt hAB) :
    let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
    Algebra.IsStandardEtale A B := by
  let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
  obtain ⟨θ, f, hf_mon, -, hθ_aeval, hθ_der, -, hadjA_top, e, heθ⟩ :=
    exists_primitive_integral_generator_of_isUnramifiedValExt hAB hunr
  have he_aeval : ∀ p : A[X], e (aeval θ p) = AdjoinRoot.mk f p := fun p ↦
    DFunLike.congr_fun (by ext; simp [heθ] : e.toAlgHom.comp (aeval θ) = AdjoinRoot.mkₐ f) p
  obtain ⟨u, hu⟩ := (he_aeval f.derivative ▸ hθ_der.map e.toRingHom).exists_right_inv
  obtain ⟨p₁, rfl⟩ := AdjoinRoot.mk_surjective u
  obtain ⟨p₂, hp₂⟩ := AdjoinRoot.mk_eq_zero.mp (show AdjoinRoot.mk f (f.derivative * p₁ - 1) = 0 by
    rw [map_sub, map_mul, map_one, hu, sub_self])
  let P : StandardEtalePair A :=
    ⟨f, hf_mon, 1, p₁, -p₂, 1, by rw [pow_one, mul_neg, ← sub_eq_add_neg, ← hp₂]; ring⟩
  have hmap : P.HasMap θ := ⟨hθ_aeval, by simp [P]⟩
  have hPX_root : eval₂ (Algebra.ofId A P.Ring) P.X f = 0 := by simpa [aeval_def] using P.hasMap_X.1
  let ψ : B →ₐ[A] P.Ring :=
    (AdjoinRoot.liftAlgHom f (Algebra.ofId A P.Ring) P.X hPX_root).comp e.toAlgHom
  have hψθ : ψ θ = P.X := by
    change AdjoinRoot.liftAlgHom f _ P.X hPX_root (e θ) = P.X; rw [heθ, AdjoinRoot.liftAlgHom_root]
  have hleft : Function.LeftInverse ψ (P.lift θ hmap) := fun y ↦
    DFunLike.congr_fun (P.hom_ext (f := ψ.comp (P.lift θ hmap)) (g := AlgHom.id A P.Ring)
      (by change ψ (P.lift θ hmap P.X) = P.X; rw [P.lift_X, hψθ])) y
  have hright : Function.RightInverse ψ (P.lift θ hmap) := fun b ↦
    (hadjA_top ▸ (Algebra.adjoin_le_iff.mpr fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]; change P.lift θ hmap (ψ θ) = θ; rw [hψθ, P.lift_X] :
      Algebra.adjoin A {θ} ≤ AlgHom.equalizer ((P.lift θ hmap).comp ψ) (AlgHom.id A B)))
      (Algebra.mem_top : b ∈ (⊤ : Subalgebra A B))
  exact ⟨⟨⟨P, θ, hmap, hleft.injective, hright.surjective⟩⟩⟩

/-- Every finite unramified valuation subring extension over Henselian `A` is étale. -/
theorem etale_of_isUnramifiedValExt [FiniteDimensional K L] [HenselianLocalRing A]
    (hAB : B.comap (algebraMap K L) = A) (hunr : IsUnramifiedValExt hAB) :
    let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
    Algebra.Etale A B :=
  let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
  have := isStandardEtale_of_isUnramifiedValExt hAB hunr; inferInstance

/-- Every finite unramified valuation subring extension over Henselian `A` is smooth. -/
theorem smooth_of_isUnramifiedValExt [FiniteDimensional K L] [HenselianLocalRing A]
    (hAB : B.comap (algebraMap K L) = A) (hunr : IsUnramifiedValExt hAB) :
    let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
    Algebra.Smooth A B :=
  let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
  have := etale_of_isUnramifiedValExt hAB hunr; inferInstance

end UnramifiedEtale

/-! ### 3. Concrete Nontrivial Witnesses -/

section Witnesses

/-- **Nontrivial unramified & smooth witness (`e = 1, f = 2, p = 3`).** -/
theorem exists_unramified_smooth_witness :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (A : ValuationSubring K) (_ : HenselianLocalRing A) (B : ValuationSubring L)
      (hAB : B.comap (algebraMap K L) = A),
      let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
      IsUnramifiedValExt hAB ∧ Algebra.IsStandardEtale A B ∧ Algebra.Smooth A B ∧
        Module.finrank K L = 2 := by
  obtain ⟨K, L, _, _, _, _, A, _, B, hAB, hp3, hdeg, he1, hf2, -⟩ :=
    exists_henselian_charPos_ostrowski_witness
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  have hsep : Algebra.IsSeparable (ResidueField A) (ResidueField B) := by
    have := finiteDimensional_residueField_of_comap_eq hAB
    let S := separableClosure (ResidueField A) (ResidueField B)
    have : ExpChar S (ringExpChar (ResidueField A)) :=
      expChar_of_injective_ringHom (algebraMap (ResidueField A) S).injective _
    obtain ⟨k, hk⟩ := IsPurelyInseparable.finrank_eq_pow S (ResidueField B)
      (ringExpChar (ResidueField A))
    have hk0 : k = 0 := by
      have hmul := (Module.finrank_mul_finrank (ResidueField A) S (ResidueField B)).symm
      rw [← inertiaDegree_def, hf2, hk, hp3] at hmul
      rcases k with _ | k; · rfl
      have : 3 ∣ 2 := ⟨Module.finrank (ResidueField A) S * 3 ^ k, by rw [hmul, pow_succ']; ring⟩
      omega
    have htop : S = ⊤ := intermediateField_eq_top_of_finrank_eq
      (by rw [← Module.finrank_mul_finrank (ResidueField A) S (ResidueField B), hk, hk0, pow_zero,
        mul_one])
    exact ⟨fun x ↦ (mem_separableClosure_iff (F := ResidueField A) (E := ResidueField B)).mp (by
      have hxS : x ∈ S := by rw [htop]; trivial
      exact hxS)⟩
  have hunr : IsUnramifiedValExt hAB := ⟨he1, hsep, by rw [hdeg, hf2], inferInstance⟩
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance, A, inferInstance, B, hAB,
    hunr, isStandardEtale_of_isUnramifiedValExt hAB hunr,
    smooth_of_isUnramifiedValExt hAB hunr, hdeg⟩

/-- **Nontrivial tamely ramified (non-unramified, non-purely-wild) witness (`e = 2, f = 1`).** -/
theorem exists_ramified_tame_witness :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (A : ValuationSubring K) (_ : HenselianLocalRing A) (B : ValuationSubring L)
      (hAB : B.comap (algebraMap K L) = A),
      IsTameValExt hAB ∧ ¬ IsUnramifiedValExt hAB ∧ ¬ IsPurelyWildValExt hAB := by
  obtain ⟨K, L, _, _, _, _, A, _, B, hAB, hp1, hdeg, he2, hf1, -⟩ :=
    exists_henselian_charZero_ostrowski_witness
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, inferInstance, A, inferInstance, B, hAB,
    ⟨by rw [hp1]; exact Nat.coprime_one_left _,
      isSeparable_residueField_of_inertiaDegree_eq_one hAB hf1, by rw [hdeg, he2, hf1],
      inferInstance⟩,
    fun h ↦ by have := h.1; omega, fun ⟨⟨n, hn⟩, _, _⟩ ↦ by rw [hp1, one_pow] at hn; omega⟩

/-- **Nontrivial purely wild (non-tame) witness (`[L : K] = 2, p = 2` over `(ZMod 2)⸨X⸩`).** -/
theorem exists_purely_wild_witness :
    ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (A : ValuationSubring K) (_ : HenselianLocalRing A) (B : ValuationSubring L)
      (hAB : B.comap (algebraMap K L) = A),
      IsPurelyWildValExt hAB ∧ ¬ IsTameValExt hAB ∧ Module.finrank K L = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := (ZMod 2)⸨X⸩; let A : ValuationSubring K := (Valued.v (R := K)).valuationSubring
  let T : (ZMod 2)⸨X⸩ := HahnSeries.single 1 1
  have hdeg : (X ^ 2 - C T : K[X]).natDegree = 2 := by compute_degree!
  have hirr : Irreducible (X ^ 2 - C T : K[X]) :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun q hq ↦ by
      rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hq
      have hord : (Valued.v : Valuation (ZMod 2)⸨X⸩ ℤᵐ⁰) (q ^ 2) = exp (-1 : ℤ) := by
        rw [hq]; simp [T, LaurentSeries.valuation_single_zpow]
      rw [map_pow] at hord
      induction hq0 : (Valued.v : Valuation (ZMod 2)⸨X⸩ ℤᵐ⁰) q using WithZero.recZeroCoe with
      | zero => rw [hq0, zero_pow (by decide : 2 ≠ 0)] at hord; exact WithZero.exp_ne_zero hord.symm
      | coe a =>
        rw [hq0] at hord; change exp (2 * Multiplicative.toAdd a) = exp (-1 : ℤ) at hord
        have := exp_injective hord; omega
  let _ : Fact (Irreducible (X ^ 2 - C T : K[X])) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ 2 - C T : K[X]); let hpb := AdjoinRoot.powerBasis hirr.ne_zero
  have hfin : FiniteDimensional K L := hpb.finite
  have hrank : Module.finrank K L = 2 := by rw [hpb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  let B : ValuationSubring L := A.algebraicExtension L
  have hAB : B.comap (algebraMap K L) = A := comap_algebraicExtension A
  have : CharP K 2 := charP_of_injective_ringHom (algebraMap (ZMod 2) K).injective 2
  have : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have : CharP L 2 := charP_of_injective_ringHom (algebraMap K L).injective 2
  have hpi : IsPurelyInseparable K L := by
    rw [isPurelyInseparable_iff_pow_mem K 2]; intro x
    let S : Subalgebra K L :=
      { carrier := {y : L | ∃ c : K, algebraMap K L c = y ^ 2}
        mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by rw [map_mul, ha, hb, mul_pow]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb, add_pow_char]⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun r ↦ ⟨r ^ 2, by rw [map_pow]⟩ }
    have hπ : AdjoinRoot.root (X ^ 2 - C T : K[X]) ∈ S := ⟨T, by
      have h := AdjoinRoot.eval₂_root (X ^ 2 - C T : K[X])
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h; exact h.symm⟩
    have hxS : x ∈ S := by
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [← AdjoinRoot.aeval_eq]
      exact Polynomial.induction_on' f
        (fun p q hp hq ↦ by rw [map_add]; exact S.add_mem hp hq)
        (fun n a ↦ by rw [aeval_monomial]; exact S.mul_mem (S.algebraMap_mem a) (S.pow_mem hπ n))
    obtain ⟨c, hc⟩ := hxS; exact ⟨1, c, by simpa using hc⟩
  have hp2 : ringExpChar (ResidueField A) = 2 := by
    have : CharP (ResidueField A) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
      (by rw [← map_natCast (residue A),
        (Subtype.ext (CharP.cast_eq_zero K 2) : ((2 : ℕ) : A) = 0), map_zero])
    have : ExpChar (ResidueField A) 2 := ExpChar.prime Nat.prime_two
    exact ringExpChar.eq (ResidueField A) 2
  have he_pow : ∃ n : ℕ, extRamificationIndex hAB = (ringExpChar (ResidueField A)) ^ n := by
    have hdvd : extRamificationIndex hAB * inertiaDegree hAB ∣ 2 ^ 1 := by
      have h1 := extRamificationIndex_mul_inertiaDegree_dvd_finrank hAB
      rw [hrank] at h1; simpa using h1
    obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ((dvd_mul_right _ _).trans hdvd)
    exact ⟨n, by rw [hp2, hn]⟩
  exact ⟨K, L, inferInstance, inferInstance, inferInstance, hfin, A, inferInstance, B, hAB,
    ⟨he_pow, isPurelyInseparable_residueField_of_isPurelyInseparable hAB, hfin⟩,
    fun ht ↦ by
      have := ht.isSeparable
      have := finrank_eq_one_of_isSeparable_of_isPurelyInseparable K L; omega, hrank⟩

end Witnesses

end ValuationSubring
