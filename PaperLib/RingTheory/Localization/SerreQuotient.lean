/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Bounded $\pi$-Torsion and Serre Quotient Homomorphism Localization

This module develops bounded $\pi$-torsion morphisms, $\pi$-torsion objects, $\pi$-torsion-free
modules, square-zero endomorphisms on exact module sequences, and the universal localization and
scalar-extension isomorphisms for Serre quotient homomorphism modules away from an element
$\pi \in R$, all proved unconditionally under standard Lean axioms:

1. **Square-Zero Endomorphisms on Exact Sequences**:
   Any linear endomorphism `h : X₂ →ₗ[R] X₂` on the middle term of an exact sequence
   `X₁ →[f] X₂ →[g] X₃` satisfying `g ∘ₗ h = 0` and `h ∘ₗ f = 0` has square zero
   (`PaperLib.LinearMap.comp_self_eq_zero_of_exact`,
   `PaperLib.LinearMap.comp_self_eq_zero_of_range_eq_ker`).
2. **Bounded $\pi$-Torsion Morphisms and Submodule Bridge**:
   Bounded $\pi$-torsion linear maps (`PaperLib.LinearMap.IsPiTorsionMorphism`), closure under
   module operations and two-sided composition, transfer across linear equivalences, and the
   submodule `PaperLib.LinearMap.piTorsionSubmodule X Y π` bridged directly to Mathlib's
   `Submodule.torsion'` at `Submonoid.powers π`
   (`PaperLib.LinearMap.piTorsionSubmodule_eq_torsion'`).
3. **Bounded $\pi$-Torsion Objects and $\pi$-Torsion-Free Modules**:
   Bounded $\pi$-torsion modules (`PaperLib.Module.IsPiTorsionObject`), absorption of incoming and
   outgoing morphisms, $\pi$-torsion-free modules (`PaperLib.Module.IsPiTorsionFree`), equivalence
   with `IsSMulRegular` and arbitrary-power torsion-freeness
   (`PaperLib.Module.isPiTorsionFree_iff_isSMulRegular`,
   `PaperLib.Module.isPiTorsionFree_iff_pow_smul_eq_zero`), and concrete benchmark examples on `ℤ`
   and `ℤ ⧸ Ideal.span {(2 : ℤ)}`.
4. **Serre Quotient Hom Localization, Scalar Extension, and `PaperLib.LocalizedModule.mapEquiv`**:
   Identification of `LinearMap.ker ψ` with `PaperLib.LinearMap.piTorsionSubmodule X Y π` for any
   localization `ψ : (X →ₗ[R] Y) →ₗ[R] H` away from `π`, the injective localization lift
   `PaperLib.IsLocalizedModule.serreQuotientHomLift`, universal `A`-linear scalar-extension
   isomorphisms `PaperLib.IsLocalizedModule.serreQuotientHomScalarExtensionEquiv` and
   `PaperLib.IsLocalizedModule.serreQuotientHomTensorEquiv`, and functoriality of `LocalizedModule`
   on linear equivalences (`PaperLib.LocalizedModule.mapEquiv`).

## Main definitions

* `PaperLib.LinearMap.IsPiTorsionMorphism`, `PaperLib.LinearMap.piTorsionSubmodule`: bounded
  $\pi$-torsion morphisms and their `R`-submodule in `X →ₗ[R] Y`.
* `PaperLib.Module.IsPiTorsionObject`, `PaperLib.Module.IsPiTorsionFree`: bounded $\pi$-torsion
  modules and $\pi$-torsion-free modules.
* `PaperLib.IsLocalizedModule.serreQuotientHomLift`: injective localization lift out of the Serre
  quotient homomorphism module `(X →ₗ[R] Y) ⧸ PaperLib.LinearMap.piTorsionSubmodule X Y π`.
* `PaperLib.IsLocalizedModule.serreQuotientHomScalarExtensionEquiv`,
  `PaperLib.IsLocalizedModule.serreQuotientHomTensorEquiv`: universal `A`-linear scalar-extension
  isomorphisms over any localization `A` of `R` away from `π`.
* `PaperLib.LocalizedModule.mapEquiv`: canonical `Localization S`-linear equivalence
  `LocalizedModule S X ≃ₗ[Localization S] LocalizedModule S Y` induced by `X ≃ₗ[R] Y`.

## Main results

* `PaperLib.LinearMap.comp_self_eq_zero_of_exact`,
  `PaperLib.LinearMap.comp_self_eq_zero_of_range_eq_ker`: square-zero linear endomorphisms on
  exact three-term sequences.
* `PaperLib.LinearMap.piTorsionSubmodule_eq_torsion'`,
  `PaperLib.Module.isPiTorsionObject_iff_isTorsionBy`,
  `PaperLib.Module.isPiTorsionFree_iff_isSMulRegular`: bridges from bounded $\pi$-torsion and
  $\pi$-torsion-freeness to Mathlib's `Submodule.torsion'`, `Module.IsTorsionBy`, and
  `IsSMulRegular`.
* `PaperLib.IsLocalizedModule.ker_eq_piTorsionSubmodule`,
  `PaperLib.IsLocalizedModule.isLocalizedModule_serreQuotientHomLift`: kernel identification and
  induced localization structure on the Serre quotient homomorphism module.
* `PaperLib.IsLocalizedModule.serreQuotientHomScalarExtensionEquiv_apply`,
  `PaperLib.IsLocalizedModule.serreQuotientHomTensorEquiv_tmul`,
  `PaperLib.LocalizedModule.mapEquiv_mk`: explicit evaluations and functoriality identities.

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, Mass.-London-Don Mills, Ont, Ch. 3, MR242802.
* [B. Stenström, *Rings of quotients*][stenstrom1975] (1975), Die Grundlehren der mathematischen
  Wissenschaften 217, Ch. VI & Ch. IX--X, MR389953.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, Ch. II, §2, ISBN 3-540-19371-5.
* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge Studies in Advanced
  Mathematics 38, Ch. 1 & Ch. 10 (§10.3), doi:10.1017/cbo9781139644136, ISBN 0-521-43500-5,
  MR1269324.

## Tags

Serre quotient, pi-torsion, localization, module localization, scalar extension, exact sequence
-/

public section

namespace PaperLib

/-! ### Square-zero endomorphisms on exact sequences -/

namespace LinearMap

section ExactEndomorphism

variable {R X₁ X₂ X₃ : Type*} [Semiring R] [AddCommMonoid X₁] [Module R X₁]
  [AddCommMonoid X₂] [Module R X₂] [AddCommMonoid X₃] [Module R X₃]

/-- If `X₁ →[f] X₂ →[g] X₃` is an exact sequence of left `R`-modules over a semiring `R` and
`h : X₂ →ₗ[R] X₂` satisfies `g.comp h = 0` and `h.comp f = 0`, then `h.comp h = 0`. -/
theorem comp_self_eq_zero_of_exact (f : X₁ →ₗ[R] X₂) (g : X₂ →ₗ[R] X₃) (h : X₂ →ₗ[R] X₂)
    (hexact : Function.Exact f g) (hgf : g.comp h = 0) (hhf : h.comp f = 0) :
    h.comp h = 0 := by
  ext x
  obtain ⟨y, hy⟩ := (hexact (h x)).mp (_root_.LinearMap.congr_fun hgf x)
  rw [_root_.LinearMap.comp_apply, ← hy]
  exact _root_.LinearMap.congr_fun hhf y

/-- If `f : X₁ →ₗ[R] X₂` and `g : X₂ →ₗ[R] X₃` satisfy `LinearMap.range f = LinearMap.ker g` over
a semiring `R`, then any endomorphism `h : X₂ →ₗ[R] X₂` with `g.comp h = 0` and `h.comp f = 0`
satisfies `h.comp h = 0`. -/
theorem comp_self_eq_zero_of_range_eq_ker (f : X₁ →ₗ[R] X₂) (g : X₂ →ₗ[R] X₃) (h : X₂ →ₗ[R] X₂)
    (hrange : _root_.LinearMap.range f = _root_.LinearMap.ker g)
    (hgf : g.comp h = 0) (hhf : h.comp f = 0) :
    h.comp h = 0 :=
  comp_self_eq_zero_of_exact f g h (_root_.LinearMap.exact_iff.mpr hrange.symm) hgf hhf

end ExactEndomorphism

/-! ### Bounded $\pi$-torsion morphisms and the $\pi$-torsion Hom submodule -/

section PiTorsionSemiring

variable {R X Y : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- An `R`-linear map `f : X →ₗ[R] Y` over a commutative semiring `R` is a $\pi$-torsion morphism if
`(π ^ n) • f = 0` for some `n : ℕ`. -/
def IsPiTorsionMorphism (π : R) (f : X →ₗ[R] Y) : Prop :=
  ∃ n : ℕ, (π ^ n) • f = 0

/-- Defining equivalence for `PaperLib.LinearMap.IsPiTorsionMorphism`. -/
@[grind =]
theorem isPiTorsionMorphism_iff (π : R) (f : X →ₗ[R] Y) :
    IsPiTorsionMorphism π f ↔ ∃ n : ℕ, (π ^ n) • f = 0 :=
  Iff.rfl

/-- The zero `R`-linear map `0 : X →ₗ[R] Y` is a $\pi$-torsion morphism for every `π : R`. -/
theorem IsPiTorsionMorphism.zero (π : R) : IsPiTorsionMorphism π (0 : X →ₗ[R] Y) :=
  ⟨0, smul_zero _⟩

/-- The sum of two $\pi$-torsion `R`-linear maps `f, g : X →ₗ[R] Y` is a $\pi$-torsion morphism. -/
theorem IsPiTorsionMorphism.add {π : R} {f g : X →ₗ[R] Y}
    (hf : IsPiTorsionMorphism π f) (hg : IsPiTorsionMorphism π g) :
    IsPiTorsionMorphism π (f + g) := by
  rcases hf with ⟨m, hm⟩
  rcases hg with ⟨n, hn⟩
  refine ⟨m + n, ?_⟩
  calc
    (π ^ (m + n)) • (f + g)
      = (π ^ n) • ((π ^ m) • f) + (π ^ m) • ((π ^ n) • g) := by
        rw [smul_add, pow_add, mul_smul, mul_smul, smul_comm (π ^ m) (π ^ n) f]
    _ = 0 := by rw [hm, hn, smul_zero, smul_zero, add_zero]

/-- Scalar multiplication by any `r : R` preserves $\pi$-torsion `R`-linear maps. -/
theorem IsPiTorsionMorphism.smul {π : R} (r : R) {f : X →ₗ[R] Y}
    (hf : IsPiTorsionMorphism π f) : IsPiTorsionMorphism π (r • f) := by
  rcases hf with ⟨n, hn⟩
  exact ⟨n, by rw [smul_comm, hn, smul_zero]⟩

/-- Postcomposing a $\pi$-torsion morphism `f : X →ₗ[R] Y` with any `R`-linear map `g : Y →ₗ[R] Z`
yields a $\pi$-torsion morphism. -/
theorem IsPiTorsionMorphism.comp_left {Z : Type*} [AddCommMonoid Z] [Module R Z]
    {π : R} (g : Y →ₗ[R] Z) {f : X →ₗ[R] Y}
    (hf : IsPiTorsionMorphism π f) : IsPiTorsionMorphism π (g.comp f) := by
  rcases hf with ⟨n, hn⟩
  exact ⟨n, by rw [← _root_.LinearMap.comp_smul, hn, _root_.LinearMap.comp_zero]⟩

/-- Precomposing a $\pi$-torsion morphism `g : Y →ₗ[R] Z` with any `R`-linear map `f : X →ₗ[R] Y`
yields a $\pi$-torsion morphism. -/
theorem IsPiTorsionMorphism.comp_right {Z : Type*} [AddCommMonoid Z] [Module R Z]
    {π : R} {g : Y →ₗ[R] Z} (hg : IsPiTorsionMorphism π g) (f : X →ₗ[R] Y) :
    IsPiTorsionMorphism π (g.comp f) := by
  rcases hg with ⟨n, hn⟩
  exact ⟨n, by rw [← _root_.LinearMap.smul_comp, hn, _root_.LinearMap.zero_comp]⟩

/-- Transporting a $\pi$-torsion morphism along `R`-linear equivalences `eX : X ≃ₗ[R] FX` and
`eY : Y ≃ₗ[R] FY` preserves `PaperLib.LinearMap.IsPiTorsionMorphism`. -/
theorem IsPiTorsionMorphism.congr {FX FY : Type*} [AddCommMonoid FX] [Module R FX]
    [AddCommMonoid FY] [Module R FY] {π : R} {f : X →ₗ[R] Y}
    (hf : IsPiTorsionMorphism π f) (eX : X ≃ₗ[R] FX) (eY : Y ≃ₗ[R] FY) :
    IsPiTorsionMorphism π (eX.arrowCongr eY f) :=
  (hf.comp_right eX.symm.toLinearMap).comp_left eY.toLinearMap

/-- Any `R`-linear equivalence `e : (X →ₗ[R] Y) ≃ₗ[R] (FX →ₗ[R] FY)` of homomorphism modules
preserves and reflects $\pi$-torsion morphisms. -/
theorem isPiTorsionMorphism_iff_of_linearEquiv {FX FY : Type*} [AddCommMonoid FX] [Module R FX]
    [AddCommMonoid FY] [Module R FY] (π : R) (e : (X →ₗ[R] Y) ≃ₗ[R] (FX →ₗ[R] FY))
    (f : X →ₗ[R] Y) : IsPiTorsionMorphism π (e f) ↔ IsPiTorsionMorphism π f := by
  simp only [isPiTorsionMorphism_iff, ← map_smul, LinearEquiv.map_eq_zero_iff]

/-- Arrow congruence along `eX : X ≃ₗ[R] FX` and `eY : Y ≃ₗ[R] FY` preserves and reflects
$\pi$-torsion morphisms. -/
theorem isPiTorsionMorphism_arrowCongr_iff {FX FY : Type*} [AddCommMonoid FX] [Module R FX]
    [AddCommMonoid FY] [Module R FY] (π : R) (eX : X ≃ₗ[R] FX) (eY : Y ≃ₗ[R] FY)
    (f : X →ₗ[R] Y) :
    IsPiTorsionMorphism π (eX.arrowCongr eY f) ↔ IsPiTorsionMorphism π f :=
  isPiTorsionMorphism_iff_of_linearEquiv π (eX.arrowCongr eY) f

variable (X Y) in
/-- The `R`-submodule of `X →ₗ[R] Y` consisting of all $\pi$-torsion morphisms. -/
def piTorsionSubmodule (π : R) : Submodule R (X →ₗ[R] Y) where
  carrier := {f : X →ₗ[R] Y | IsPiTorsionMorphism π f}
  zero_mem' := IsPiTorsionMorphism.zero π
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

variable (X Y) in
/-- Underlying carrier identity for `PaperLib.LinearMap.piTorsionSubmodule`. -/
theorem piTorsionSubmodule_def (π : R) :
    (piTorsionSubmodule X Y π : Set (X →ₗ[R] Y)) = {f : X →ₗ[R] Y | IsPiTorsionMorphism π f} := by
  rfl

/-- Membership characterization for `PaperLib.LinearMap.piTorsionSubmodule`. -/
@[simp, grind =]
theorem mem_piTorsionSubmodule_iff (π : R) (f : X →ₗ[R] Y) :
    f ∈ piTorsionSubmodule X Y π ↔ IsPiTorsionMorphism π f :=
  Iff.rfl

variable (X Y) in
/-- `PaperLib.LinearMap.piTorsionSubmodule X Y π` coincides with Mathlib's `Submodule.torsion'` of
`X →ₗ[R] Y` with respect to the multiplicative submonoid `Submonoid.powers π`. -/
theorem piTorsionSubmodule_eq_torsion' (π : R) :
    piTorsionSubmodule X Y π = Submodule.torsion' R (X →ₗ[R] Y) (Submonoid.powers π) := by
  ext f
  simp only [mem_piTorsionSubmodule_iff, isPiTorsionMorphism_iff, Submodule.mem_torsion'_iff,
    Submonoid.smul_def, Subtype.exists, Submonoid.mem_powers_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨π ^ n, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩⟩

end PiTorsionSemiring

section PiTorsionRing

variable {R X Y : Type*} [CommRing R] [AddCommMonoid X] [Module R X]
  [AddCommGroup Y] [Module R Y]

/-- Negation preserves $\pi$-torsion `R`-linear maps into an additive abelian group module. -/
theorem IsPiTorsionMorphism.neg {π : R} {f : X →ₗ[R] Y}
    (hf : IsPiTorsionMorphism π f) : IsPiTorsionMorphism π (-f) := by
  simpa only [neg_one_smul] using hf.smul (-1 : R)

/-- Negating an `R`-linear map preserves and reflects `PaperLib.LinearMap.IsPiTorsionMorphism`. -/
theorem isPiTorsionMorphism_neg_iff (π : R) (f : X →ₗ[R] Y) :
    IsPiTorsionMorphism π (-f) ↔ IsPiTorsionMorphism π f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, fun h ↦ h.neg⟩

/-- The difference of two $\pi$-torsion `R`-linear maps is a $\pi$-torsion morphism. -/
theorem IsPiTorsionMorphism.sub {π : R} {f g : X →ₗ[R] Y}
    (hf : IsPiTorsionMorphism π f) (hg : IsPiTorsionMorphism π g) :
    IsPiTorsionMorphism π (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end PiTorsionRing

section PiTorsionWitnesses

/-- Positive benchmark: the identity map on `ℤ ⧸ Ideal.span {(2 : ℤ)}` is a `2`-torsion
morphism. -/
theorem isPiTorsionMorphism_id_quotient_two_int :
    IsPiTorsionMorphism (2 : ℤ)
      (_root_.LinearMap.id : (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) →ₗ[ℤ]
        (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ))) := by
  refine ⟨1, _root_.LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [pow_one, _root_.LinearMap.smul_apply, _root_.LinearMap.id_apply,
    _root_.LinearMap.zero_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mul_mem_right a _ (Ideal.subset_span (Set.mem_singleton (2 : ℤ))))

/-- Negative benchmark: the identity map on `ℤ` is not a `2`-torsion morphism. -/
theorem not_isPiTorsionMorphism_id_int :
    ¬ IsPiTorsionMorphism (2 : ℤ) (_root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ) := by
  rintro ⟨n, hn⟩
  have h1 : ((2 : ℤ) ^ n • (_root_.LinearMap.id : ℤ →ₗ[ℤ] ℤ)) 1 = 0 := by
    rw [hn, _root_.LinearMap.zero_apply]
  simp only [_root_.LinearMap.smul_apply, _root_.LinearMap.id_apply, smul_eq_mul, mul_one] at h1
  exact pow_ne_zero n (by decide) h1

end PiTorsionWitnesses

end LinearMap

/-! ### Bounded $\pi$-torsion objects and $\pi$-torsion-free modules -/

namespace Module

section PiTorsionObject

variable {R X Y : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

variable (X) in
/-- An `R`-module `X` over a commutative semiring `R` is a bounded $\pi$-torsion object if its
identity endomorphism `LinearMap.id : X →ₗ[R] X` is a $\pi$-torsion morphism. -/
def IsPiTorsionObject (π : R) : Prop :=
  LinearMap.IsPiTorsionMorphism π (_root_.LinearMap.id : X →ₗ[R] X)

variable (X) in
/-- Defining equivalence for `PaperLib.Module.IsPiTorsionObject`. -/
@[grind =]
theorem isPiTorsionObject_iff (π : R) :
    IsPiTorsionObject X π ↔ ∃ n : ℕ, (π ^ n) • (_root_.LinearMap.id : X →ₗ[R] X) = 0 :=
  Iff.rfl

variable (X) in
/-- `PaperLib.Module.IsPiTorsionObject X π` holds if and only if `X` satisfies Mathlib's
`Module.IsTorsionBy R X (π ^ n)` for some exponent `n : ℕ`. -/
theorem isPiTorsionObject_iff_isTorsionBy (π : R) :
    IsPiTorsionObject X π ↔ ∃ n : ℕ, _root_.Module.IsTorsionBy R X (π ^ n) := by
  rw [isPiTorsionObject_iff]
  refine exists_congr fun n ↦ ⟨fun h x ↦ ?_, fun h ↦ _root_.LinearMap.ext fun x ↦ ?_⟩
  · exact _root_.LinearMap.congr_fun h x
  · exact @h x

/-- Every `R`-linear morphism `f : X →ₗ[R] Y` out of a bounded $\pi$-torsion object `X` is a
$\pi$-torsion morphism. -/
theorem IsPiTorsionObject.morphism_out_isPiTorsion {π : R} (hX : IsPiTorsionObject X π)
    (f : X →ₗ[R] Y) : LinearMap.IsPiTorsionMorphism π f := by
  rw [← _root_.LinearMap.comp_id f]
  exact LinearMap.IsPiTorsionMorphism.comp_left f hX

/-- Every `R`-linear morphism `f : X →ₗ[R] Y` into a bounded $\pi$-torsion object `Y` is a
$\pi$-torsion morphism. -/
theorem IsPiTorsionObject.morphism_in_isPiTorsion {π : R} (hY : IsPiTorsionObject Y π)
    (f : X →ₗ[R] Y) : LinearMap.IsPiTorsionMorphism π f := by
  rw [← _root_.LinearMap.id_comp f]
  exact LinearMap.IsPiTorsionMorphism.comp_right hY f

/-- An `R`-linear equivalence `e : X ≃ₗ[R] Y` transfers `PaperLib.Module.IsPiTorsionObject` from
`X` to `Y`. -/
theorem IsPiTorsionObject.congr {π : R} (hX : IsPiTorsionObject X π) (e : X ≃ₗ[R] Y) :
    IsPiTorsionObject Y π := by
  have he : e.arrowCongr e (_root_.LinearMap.id : X →ₗ[R] X) = _root_.LinearMap.id := by
    ext y
    simp
  rw [IsPiTorsionObject, ← he]
  exact LinearMap.IsPiTorsionMorphism.congr hX e e

/-- Isomorphic `R`-modules `X ≃ₗ[R] Y` are simultaneously bounded $\pi$-torsion objects. -/
theorem isPiTorsionObject_congr (π : R) (e : X ≃ₗ[R] Y) :
    IsPiTorsionObject X π ↔ IsPiTorsionObject Y π :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

end PiTorsionObject

section PiTorsionObjectWitnesses

/-- Positive benchmark: `ℤ ⧸ Ideal.span {(2 : ℤ)}` is a bounded `2`-torsion object. -/
theorem isPiTorsionObject_quotient_two_int :
    IsPiTorsionObject (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) (2 : ℤ) :=
  LinearMap.isPiTorsionMorphism_id_quotient_two_int

/-- Negative benchmark: `ℤ` is not a bounded `2`-torsion object. -/
theorem not_isPiTorsionObject_two_int : ¬ IsPiTorsionObject ℤ (2 : ℤ) :=
  LinearMap.not_isPiTorsionMorphism_id_int

end PiTorsionObjectWitnesses

section PiTorsionFree

variable {R X Y : Type*} [Ring R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

variable (X) in
/-- A left `R`-module `X` over a ring `R` is $\pi$-torsion-free if scalar multiplication by
`π : R` on `X` has trivial kernel (`∀ x : X, π • x = 0 → x = 0`). -/
def IsPiTorsionFree (π : R) : Prop :=
  ∀ x : X, π • x = 0 → x = 0

variable (X) in
/-- Unfolding characterization of `PaperLib.Module.IsPiTorsionFree`. -/
theorem isPiTorsionFree_iff (π : R) :
    IsPiTorsionFree X π ↔ ∀ x : X, π • x = 0 → x = 0 :=
  Iff.rfl

variable (X) in
/-- A left `R`-module `X` over a ring `R` is $\pi$-torsion-free if and only if scalar
multiplication by `π` on `X` is regular (`IsSMulRegular X π`). -/
@[simp, grind =]
theorem isPiTorsionFree_iff_isSMulRegular (π : R) :
    IsPiTorsionFree X π ↔ IsSMulRegular X π := by
  refine ⟨fun h x y hxy ↦ sub_eq_zero.mp (h (x - y) ?_), fun h x hx ↦ h ?_⟩
  · dsimp only at hxy
    rw [smul_sub, hxy, sub_self]
  · dsimp only
    rw [hx, smul_zero]

/-- For a $\pi$-torsion-free module `X`, `(π ^ n) • x = 0` holds if and only if `x = 0` for every
`n : ℕ`. -/
theorem IsPiTorsionFree.pow_smul_eq_zero_iff {π : R} (hX : IsPiTorsionFree X π) (n : ℕ) (x : X) :
    (π ^ n) • x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ', mul_smul] at h
    exact ih (hX ((π ^ n) • x) h)

variable (X) in
/-- A left `R`-module `X` is $\pi$-torsion-free if and only if `(π ^ n) • x = 0 → x = 0` for all
`n : ℕ` and `x : X`. -/
theorem isPiTorsionFree_iff_pow_smul_eq_zero (π : R) :
    IsPiTorsionFree X π ↔ ∀ (n : ℕ) (x : X), (π ^ n) • x = 0 → x = 0 :=
  ⟨fun hX n x hx ↦ (hX.pow_smul_eq_zero_iff n x).mp hx, fun h x hx ↦ h 1 x (by simpa using hx)⟩

/-- An `R`-linear equivalence `e : X ≃ₗ[R] Y` transfers `PaperLib.Module.IsPiTorsionFree` from
`X` to `Y`. -/
theorem IsPiTorsionFree.congr {π : R} (hX : IsPiTorsionFree X π) (e : X ≃ₗ[R] Y) :
    IsPiTorsionFree Y π := by
  rw [isPiTorsionFree_iff] at hX ⊢
  intro y hy
  apply e.symm.injective
  rw [map_zero]
  exact hX (e.symm y) (by rw [← map_smul, hy, map_zero])

/-- Isomorphic `R`-modules `X ≃ₗ[R] Y` are simultaneously $\pi$-torsion-free. -/
theorem isPiTorsionFree_congr (π : R) (e : X ≃ₗ[R] Y) :
    IsPiTorsionFree X π ↔ IsPiTorsionFree Y π :=
  ⟨fun h ↦ h.congr e, fun h ↦ h.congr e.symm⟩

end PiTorsionFree

section PiTorsionFreeWitnesses

/-- Positive benchmark: `ℤ` is `2`-torsion-free. -/
theorem isPiTorsionFree_two_int : IsPiTorsionFree ℤ (2 : ℤ) := by
  intro x hx
  rw [smul_eq_mul] at hx
  omega

/-- Negative benchmark: `ℤ ⧸ Ideal.span {(2 : ℤ)}` is not `2`-torsion-free. -/
theorem not_isPiTorsionFree_two_quotient_int :
    ¬ IsPiTorsionFree (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) (2 : ℤ) := by
  rw [isPiTorsionFree_iff]
  intro h
  have h2 : (2 : ℤ) • (Submodule.Quotient.mk 1 : ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) = 0 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Ideal.Quotient.mk_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton (2 : ℤ))
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (h 1 h2))
  omega

end PiTorsionFreeWitnesses

end Module

/-! ### Serre quotient Hom localization and scalar extension -/

namespace IsLocalizedModule

open scoped TensorProduct

section KerSemiring

variable {R X Y : Type*} [CommSemiring R] [AddCommMonoid X] [Module R X]
  [AddCommMonoid Y] [Module R Y]

/-- For any localization `ψ : (X →ₗ[R] Y) →ₗ[R] H` of `X →ₗ[R] Y` away from `π : R`, the kernel of
`ψ` equals `PaperLib.LinearMap.piTorsionSubmodule X Y π`. -/
theorem ker_eq_piTorsionSubmodule (π : R)
    {H : Type*} [AddCommMonoid H] [Module R H] (ψ : (X →ₗ[R] Y) →ₗ[R] H)
    [_root_.IsLocalizedModule (Submonoid.powers π) ψ] :
    _root_.LinearMap.ker ψ = LinearMap.piTorsionSubmodule X Y π := by
  ext f
  rw [_root_.LinearMap.mem_ker, _root_.IsLocalizedModule.eq_zero_iff (Submonoid.powers π) ψ,
    LinearMap.mem_piTorsionSubmodule_iff, LinearMap.isPiTorsionMorphism_iff]
  exact ⟨fun ⟨⟨_, n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨⟨π ^ n, n, rfl⟩, hn⟩⟩

/-- For any localization `ψ : (X →ₗ[R] Y) →ₗ[R] H` away from `π : R`, an `R`-linear map `f` belongs
to `LinearMap.ker ψ` if and only if `f` is a $\pi$-torsion morphism. -/
theorem mem_ker_iff_isPiTorsionMorphism (π : R)
    {H : Type*} [AddCommMonoid H] [Module R H] (ψ : (X →ₗ[R] Y) →ₗ[R] H)
    [_root_.IsLocalizedModule (Submonoid.powers π) ψ] (f : X →ₗ[R] Y) :
    f ∈ _root_.LinearMap.ker ψ ↔ LinearMap.IsPiTorsionMorphism π f := by
  rw [ker_eq_piTorsionSubmodule π ψ, LinearMap.mem_piTorsionSubmodule_iff]

/-- An `R`-linear map `f : X →ₗ[R] Y` belongs to the kernel of the canonical localization map into
`LocalizedModule (Submonoid.powers π) (X →ₗ[R] Y)` if and only if `f` is a $\pi$-torsion
morphism. -/
theorem mem_ker_localizedModuleAway_iff_isPiTorsionMorphism (π : R) (f : X →ₗ[R] Y) :
    f ∈ _root_.LinearMap.ker
        (_root_.LocalizedModule.mkLinearMap (Submonoid.powers π) (X →ₗ[R] Y)) ↔
      LinearMap.IsPiTorsionMorphism π f :=
  mem_ker_iff_isPiTorsionMorphism π _ f

end KerSemiring

section SerreQuotientLift

variable {R X Y : Type*} [CommRing R] [AddCommMonoid X] [Module R X]
  [AddCommGroup Y] [Module R Y]

/-- For any localization `ψ : (X →ₗ[R] Y) →ₗ[R] H` away from `π : R`, the canonical `R`-linear lift
from the Serre quotient homomorphism module
`(X →ₗ[R] Y) ⧸ PaperLib.LinearMap.piTorsionSubmodule X Y π` into `H`. -/
noncomputable def serreQuotientHomLift (π : R)
    {H : Type*} [AddCommGroup H] [Module R H] (ψ : (X →ₗ[R] Y) →ₗ[R] H)
    [_root_.IsLocalizedModule (Submonoid.powers π) ψ] :
    ((X →ₗ[R] Y) ⧸ LinearMap.piTorsionSubmodule X Y π) →ₗ[R] H :=
  (LinearMap.piTorsionSubmodule X Y π).liftQ ψ
    (le_of_eq (ker_eq_piTorsionSubmodule π ψ).symm)

/-- Unfolding identity for `PaperLib.IsLocalizedModule.serreQuotientHomLift`. -/
theorem serreQuotientHomLift_def (π : R)
    {H : Type*} [AddCommGroup H] [Module R H] (ψ : (X →ₗ[R] Y) →ₗ[R] H)
    [_root_.IsLocalizedModule (Submonoid.powers π) ψ] :
    serreQuotientHomLift π ψ =
      (LinearMap.piTorsionSubmodule X Y π).liftQ ψ
        (le_of_eq (ker_eq_piTorsionSubmodule π ψ).symm) := by
  rfl

/-- Under `PaperLib.IsLocalizedModule.serreQuotientHomLift`, the residue class of `f : X →ₗ[R] Y`
maps to `ψ f`. -/
@[simp, grind =]
theorem serreQuotientHomLift_mk (π : R)
    {H : Type*} [AddCommGroup H] [Module R H] (ψ : (X →ₗ[R] Y) →ₗ[R] H)
    [_root_.IsLocalizedModule (Submonoid.powers π) ψ] (f : X →ₗ[R] Y) :
    serreQuotientHomLift π ψ (Submodule.Quotient.mk f) = ψ f := by
  rfl

/-- The induced map `PaperLib.IsLocalizedModule.serreQuotientHomLift π ψ` out of the Serre quotient
Hom module is injective. -/
theorem serreQuotientHomLift_injective (π : R)
    {H : Type*} [AddCommGroup H] [Module R H] (ψ : (X →ₗ[R] Y) →ₗ[R] H)
    [_root_.IsLocalizedModule (Submonoid.powers π) ψ] :
    Function.Injective (serreQuotientHomLift π ψ) := by
  rw [← _root_.LinearMap.ker_eq_bot, serreQuotientHomLift_def, Submodule.ker_liftQ,
    ker_eq_piTorsionSubmodule π ψ, Submodule.mkQ_map_self]

/-- The injective lift `PaperLib.IsLocalizedModule.serreQuotientHomLift π ψ` exhibits `H` as a
localization of the Serre quotient Hom module
`(X →ₗ[R] Y) ⧸ PaperLib.LinearMap.piTorsionSubmodule X Y π` away from `π`. -/
theorem isLocalizedModule_serreQuotientHomLift (π : R)
    {H : Type*} [AddCommGroup H] [Module R H] (ψ : (X →ₗ[R] Y) →ₗ[R] H)
    [_root_.IsLocalizedModule (Submonoid.powers π) ψ] :
    _root_.IsLocalizedModule (Submonoid.powers π) (serreQuotientHomLift π ψ) where
  map_units := _root_.IsLocalizedModule.map_units ψ
  surj y := by
    obtain ⟨⟨f, s⟩, hfs⟩ := _root_.IsLocalizedModule.surj (Submonoid.powers π) ψ y
    exact ⟨⟨Submodule.Quotient.mk f, s⟩, hfs⟩
  exists_of_eq h := ⟨1, congrArg (1 • ·) (serreQuotientHomLift_injective π ψ h)⟩

/-- Given any localization `A` of `R` away from `π` and any localization `ψ : (X →ₗ[R] Y) →ₗ[R] H`
with compatible `A`-module structure, the universal `A`-linear isomorphism between `H` and the
scalar extension `A ⊗[R] ((X →ₗ[R] Y) ⧸ PaperLib.LinearMap.piTorsionSubmodule X Y π)`. -/
noncomputable def serreQuotientHomScalarExtensionEquiv
    (A : Type*) [CommRing A] [Algebra R A] (π : R) [IsLocalization.Away π A]
    {H : Type*} [AddCommGroup H] [Module R H] [Module A H] [IsScalarTower R A H]
    (ψ : (X →ₗ[R] Y) →ₗ[R] H) [_root_.IsLocalizedModule (Submonoid.powers π) ψ] :
    H ≃ₗ[A] A ⊗[R] ((X →ₗ[R] Y) ⧸ LinearMap.piTorsionSubmodule X Y π) :=
  ((isLocalizedModule_iff_isBaseChange (Submonoid.powers π) A (serreQuotientHomLift π ψ)).mp
    (isLocalizedModule_serreQuotientHomLift π ψ)).equiv.symm

/-- Unfolding identity for `PaperLib.IsLocalizedModule.serreQuotientHomScalarExtensionEquiv`. -/
theorem serreQuotientHomScalarExtensionEquiv_def
    (A : Type*) [CommRing A] [Algebra R A] (π : R) [IsLocalization.Away π A]
    {H : Type*} [AddCommGroup H] [Module R H] [Module A H] [IsScalarTower R A H]
    (ψ : (X →ₗ[R] Y) →ₗ[R] H) [_root_.IsLocalizedModule (Submonoid.powers π) ψ] :
    serreQuotientHomScalarExtensionEquiv A π ψ =
      ((isLocalizedModule_iff_isBaseChange (Submonoid.powers π) A (serreQuotientHomLift π ψ)).mp
        (isLocalizedModule_serreQuotientHomLift π ψ)).equiv.symm := by
  rfl

/-- `PaperLib.IsLocalizedModule.serreQuotientHomScalarExtensionEquiv` maps `ψ f` to `1 ⊗ₜ [f]`. -/
@[simp, grind =]
theorem serreQuotientHomScalarExtensionEquiv_apply
    (A : Type*) [CommRing A] [Algebra R A] (π : R) [IsLocalization.Away π A]
    {H : Type*} [AddCommGroup H] [Module R H] [Module A H] [IsScalarTower R A H]
    (ψ : (X →ₗ[R] Y) →ₗ[R] H) [_root_.IsLocalizedModule (Submonoid.powers π) ψ]
    (f : X →ₗ[R] Y) :
    serreQuotientHomScalarExtensionEquiv A π ψ (ψ f) =
      (1 : A) ⊗ₜ[R]
        (Submodule.Quotient.mk f : (X →ₗ[R] Y) ⧸ LinearMap.piTorsionSubmodule X Y π) := by
  rw [← serreQuotientHomLift_mk π ψ f, serreQuotientHomScalarExtensionEquiv_def]
  exact ((isLocalizedModule_iff_isBaseChange (Submonoid.powers π) A (serreQuotientHomLift π ψ)).mp
    (isLocalizedModule_serreQuotientHomLift π ψ)).equiv_symm_apply (Submodule.Quotient.mk f)

/-- The inverse of `PaperLib.IsLocalizedModule.serreQuotientHomScalarExtensionEquiv` maps
`a ⊗ₜ [f]` to `a • ψ f`. -/
@[simp, grind =]
theorem serreQuotientHomScalarExtensionEquiv_symm_tmul
    (A : Type*) [CommRing A] [Algebra R A] (π : R) [IsLocalization.Away π A]
    {H : Type*} [AddCommGroup H] [Module R H] [Module A H] [IsScalarTower R A H]
    (ψ : (X →ₗ[R] Y) →ₗ[R] H) [_root_.IsLocalizedModule (Submonoid.powers π) ψ]
    (a : A) (f : X →ₗ[R] Y) :
    (serreQuotientHomScalarExtensionEquiv A π ψ).symm
      (a ⊗ₜ[R]
        (Submodule.Quotient.mk f : (X →ₗ[R] Y) ⧸ LinearMap.piTorsionSubmodule X Y π)) =
      a • ψ f := by
  simp only [serreQuotientHomScalarExtensionEquiv_def, LinearEquiv.symm_symm,
    IsBaseChange.equiv_tmul, serreQuotientHomLift_mk]

variable (X Y) in
/-- Canonical `A`-linear isomorphism between the scalar-extended Serre quotient Hom module
`A ⊗[R] ((X →ₗ[R] Y) ⧸ PaperLib.LinearMap.piTorsionSubmodule X Y π)` and `A ⊗[R] (X →ₗ[R] Y)`
over any localization `A` of `R` away from `π`. -/
noncomputable def serreQuotientHomTensorEquiv
    (A : Type*) [CommRing A] [Algebra R A] (π : R) [IsLocalization.Away π A] :
    A ⊗[R] ((X →ₗ[R] Y) ⧸ LinearMap.piTorsionSubmodule X Y π) ≃ₗ[A] A ⊗[R] (X →ₗ[R] Y) :=
  (serreQuotientHomScalarExtensionEquiv A π (TensorProduct.mk R A (X →ₗ[R] Y) 1)).symm

variable (X Y) in
/-- Unfolding identity for `PaperLib.IsLocalizedModule.serreQuotientHomTensorEquiv`. -/
theorem serreQuotientHomTensorEquiv_def
    (A : Type*) [CommRing A] [Algebra R A] (π : R) [IsLocalization.Away π A] :
    serreQuotientHomTensorEquiv X Y A π =
      (serreQuotientHomScalarExtensionEquiv A π (TensorProduct.mk R A (X →ₗ[R] Y) 1)).symm := by
  rfl

variable (X Y) in
/-- `PaperLib.IsLocalizedModule.serreQuotientHomTensorEquiv` maps `a ⊗ₜ [f]` to `a ⊗ₜ f`. -/
@[simp, grind =]
theorem serreQuotientHomTensorEquiv_tmul
    (A : Type*) [CommRing A] [Algebra R A] (π : R) [IsLocalization.Away π A]
    (a : A) (f : X →ₗ[R] Y) :
    serreQuotientHomTensorEquiv X Y A π
      (a ⊗ₜ[R]
        (Submodule.Quotient.mk f : (X →ₗ[R] Y) ⧸ LinearMap.piTorsionSubmodule X Y π)) =
      a ⊗ₜ[R] f := by
  simp only [serreQuotientHomTensorEquiv_def, serreQuotientHomScalarExtensionEquiv_symm_tmul,
    TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

variable (X Y) in
/-- The inverse of `PaperLib.IsLocalizedModule.serreQuotientHomTensorEquiv` maps `a ⊗ₜ f` to
`a ⊗ₜ [f]`. -/
@[simp, grind =]
theorem serreQuotientHomTensorEquiv_symm_tmul
    (A : Type*) [CommRing A] [Algebra R A] (π : R) [IsLocalization.Away π A]
    (a : A) (f : X →ₗ[R] Y) :
    (serreQuotientHomTensorEquiv X Y A π).symm (a ⊗ₜ[R] f) =
      a ⊗ₜ[R]
        (Submodule.Quotient.mk f : (X →ₗ[R] Y) ⧸ LinearMap.piTorsionSubmodule X Y π) := by
  have h1 : (a ⊗ₜ[R] f : A ⊗[R] (X →ₗ[R] Y)) =
      a • TensorProduct.mk R A (X →ₗ[R] Y) 1 f := by
    simp only [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h1, map_smul, serreQuotientHomTensorEquiv_def, LinearEquiv.symm_symm,
    serreQuotientHomScalarExtensionEquiv_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end SerreQuotientLift

end IsLocalizedModule

/-! ### Functoriality of `LocalizedModule` on linear equivalences -/

namespace LocalizedModule

variable {R X Y Z : Type*} [CommSemiring R]
  [AddCommMonoid X] [Module R X] [AddCommMonoid Y] [Module R Y] [AddCommMonoid Z] [Module R Z]

/-- Canonical `Localization S`-linear equivalence between `LocalizedModule S X` and
`LocalizedModule S Y` induced by an `R`-linear equivalence `e : X ≃ₗ[R] Y`. -/
noncomputable def mapEquiv (S : Submonoid R) (e : X ≃ₗ[R] Y) :
    _root_.LocalizedModule S X ≃ₗ[Localization S] _root_.LocalizedModule S Y :=
  _root_.IsLocalizedModule.mapEquiv S
    (_root_.LocalizedModule.mkLinearMap S X) (_root_.LocalizedModule.mkLinearMap S Y)
    (Localization S) e

/-- Unfolding identity for `PaperLib.LocalizedModule.mapEquiv`. -/
theorem mapEquiv_def (S : Submonoid R) (e : X ≃ₗ[R] Y) :
    mapEquiv S e =
      _root_.IsLocalizedModule.mapEquiv S
        (_root_.LocalizedModule.mkLinearMap S X) (_root_.LocalizedModule.mkLinearMap S Y)
        (Localization S) e := by
  rfl

/-- The underlying `Localization S`-linear map of `PaperLib.LocalizedModule.mapEquiv S e` equals
`LocalizedModule.map S e.toLinearMap`. -/
theorem toLinearMap_mapEquiv (S : Submonoid R) (e : X ≃ₗ[R] Y) :
    (mapEquiv S e).toLinearMap = _root_.LocalizedModule.map S e.toLinearMap := by
  rfl

/-- `PaperLib.LocalizedModule.mapEquiv` commutes with `LinearEquiv.symm`. -/
theorem mapEquiv_symm (S : Submonoid R) (e : X ≃ₗ[R] Y) :
    (mapEquiv S e).symm = mapEquiv S e.symm := by
  rfl

/-- `PaperLib.LocalizedModule.mapEquiv S e` sends a fraction `LocalizedModule.mk m s` to
`LocalizedModule.mk (e m) s`. -/
@[simp, grind =]
theorem mapEquiv_mk (S : Submonoid R) (e : X ≃ₗ[R] Y) (m : X) (s : S) :
    mapEquiv S e (_root_.LocalizedModule.mk m s) = _root_.LocalizedModule.mk (e m) s :=
  _root_.LocalizedModule.map_mk S e.toLinearMap m s

/-- The inverse of `PaperLib.LocalizedModule.mapEquiv S e` sends `LocalizedModule.mk n s` to
`LocalizedModule.mk (e.symm n) s`. -/
@[simp, grind =]
theorem mapEquiv_symm_mk (S : Submonoid R) (e : X ≃ₗ[R] Y) (n : Y) (s : S) :
    (mapEquiv S e).symm (_root_.LocalizedModule.mk n s) =
      _root_.LocalizedModule.mk (e.symm n) s :=
  _root_.LocalizedModule.map_mk S e.symm.toLinearMap n s

/-- `PaperLib.LocalizedModule.mapEquiv` sends `LinearEquiv.refl R X` to
`LinearEquiv.refl (Localization S) (LocalizedModule S X)`. -/
@[simp]
theorem mapEquiv_refl (S : Submonoid R) :
    mapEquiv S (LinearEquiv.refl R X) =
      LinearEquiv.refl (Localization S) (_root_.LocalizedModule S X) := by
  ext x
  induction x using _root_.LocalizedModule.induction_on with
  | h m s => simp only [mapEquiv_mk, LinearEquiv.refl_apply]

/-- `PaperLib.LocalizedModule.mapEquiv` preserves composition (`LinearEquiv.trans`) of `R`-linear
equivalences. -/
theorem mapEquiv_trans (S : Submonoid R) (e₁ : X ≃ₗ[R] Y) (e₂ : Y ≃ₗ[R] Z) :
    mapEquiv S (e₁.trans e₂) = (mapEquiv S e₁).trans (mapEquiv S e₂) := by
  ext x
  induction x using _root_.LocalizedModule.induction_on with
  | h m s => simp only [mapEquiv_mk, LinearEquiv.trans_apply]

end LocalizedModule

end PaperLib
