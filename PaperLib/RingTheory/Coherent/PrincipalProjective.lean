module

public import PaperLib.RingTheory.Coherent.Semihereditary
public import PaperLib.RingTheory.Flat.MinimalGeneratorDim
public import PaperLib.RingTheory.MultiplicativeIdeal.PruferRing
public import PaperLib.RingTheory.Polynomial.Gaussian

import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# PF Rings and Principal-Projective (PP) Rings

This module develops the theory of commutative PF rings (`Ring.IsPFRing`, every principal ideal is
flat) and commutative PP rings (`Ring.IsPPRing`, every principal ideal is projective; also called
weak Baer or Rickart commutative rings), following Glaz (1989, Theorem 4.2.2(3); 2005):

1. **Definitions and hierarchy**: `Ring.IsPFRing` (`Ring.isPFRing_iff`), `Ring.IsPPRing`
   (`Ring.isPPRing_iff`), `Ring.IsSemihereditary.toIsPPRing`, `Ring.IsPPRing.toIsPFRing`,
   `Ring.isPPRing_of_isDomain`, and `Ring.isPFRing_of_weakGlobalDimension_le_one`, together with
   invariance under ring equivalences (`RingEquiv.isPFRing_iff`, `RingEquiv.isPPRing_iff`).
2. **Glaz Theorem 4.2.2(3) — local and global characterizations of PF rings**:
   - Local criterion: over a commutative local ring `R`, `Ring.IsPFRing R ↔ IsDomain R`
     (`Ring.isPFRing_iff_isDomain`).
   - Global stalk criteria and reducedness: `Ring.isPFRing_iff_forall_isMaximal_isDomain`,
     `Ring.isPFRing_iff_forall_isPrime_isDomain`, and `Ring.IsPFRing.isReduced`, together with
     localization permanence (`Localization.instIsPFRing`, `Ring.IsPFRing.of_isLocalization`).
3. **Glaz (2005) — PP and PF equivalences over Gaussian rings**:
   - `Ring.isPFRing_iff_weakGlobalDimension_le_one_of_isGaussian`: over a Gaussian commutative ring
     `R`, `Ring.IsPFRing R ↔ Ring.weakGlobalDimension R ≤ 1`.
   - `Ring.isPPRing_iff_isSemihereditary_of_isGaussian`: over a Gaussian commutative ring `R`,
     `Ring.IsPPRing R ↔ Ring.IsSemihereditary R`.
4. **Concrete benchmarks**:
   - `Polynomial.isPPRing_int_and_not_isSemihereditary`: `ℤ[X]` is a PP ring (being an integral
     domain) that is not semihereditary.
   - `ZMod.isGaussian_four_and_not_isPFRing`: `ZMod 4` is a Gaussian ring that is not a PF ring.

## Main declarations

- `Ring.IsPFRing`, `Ring.isPFRing_iff`, `Ring.IsPPRing`, `Ring.isPPRing_iff`.
- `Ring.IsSemihereditary.toIsPPRing`, `Ring.IsPPRing.toIsPFRing`, `Ring.isPPRing_of_isDomain`,
  `Ring.isPFRing_of_weakGlobalDimension_le_one`.
- `RingEquiv.isPFRing_iff`, `RingEquiv.isPPRing_iff`, `Ring.IsPFRing.of_isLocalization`,
  `Localization.instIsPFRing`, `Localization.AtPrime.instIsPFRing`.
- `Ring.isPFRing_iff_isDomain`, `Ring.isPFRing_iff_forall_isMaximal_isDomain`,
  `Ring.isPFRing_iff_forall_isPrime_isDomain`, `Ring.IsPFRing.isReduced`.
- `Ring.isPFRing_iff_weakGlobalDimension_le_one_of_isGaussian`,
  `Ring.isPPRing_iff_isSemihereditary_of_isGaussian`.
- `Polynomial.isPPRing_int_and_not_isSemihereditary`, `ZMod.isGaussian_four_and_not_isPFRing`.

## References

- S. Glaz, *Commutative Coherent Rings*, Lecture Notes in Math. 1371, Springer, Berlin, 1989
  (Theorem 4.2.2).
- S. Glaz, *The weak global dimension of Gaussian rings*, Proc. Amer. Math. Soc. 133 (2005),
  2507–2513.
-/

public section

universe u v

/-! ### Definitions and basic hierarchy of PF and PP rings -/

namespace Ring

section Defs

variable (R : Type u) [CommRing R]

/-- A commutative ring `R` is a *PF ring* (principally flat ring) if every principal ideal
`Ideal.span ({a} : Set R)` is flat as an `R`-module. -/
class IsPFRing : Prop where
  /-- Every principal ideal of `R` is flat as an `R`-module. -/
  flat_span_singleton : ∀ a : R, Module.Flat R (Ideal.span ({a} : Set R))

/-- Equivalence characterization of `Ring.IsPFRing`. -/
@[grind =]
theorem isPFRing_iff :
    IsPFRing R ↔ ∀ a : R, Module.Flat R (Ideal.span ({a} : Set R)) :=
  ⟨fun h ↦ h.flat_span_singleton, fun h ↦ ⟨h⟩⟩

/-- A commutative ring `R` is a *PP ring* (principally projective ring, also known as a weak Baer
or Rickart commutative ring) if every principal ideal `Ideal.span ({a} : Set R)` is projective as an
`R`-module. -/
class IsPPRing : Prop where
  /-- Every principal ideal of `R` is projective as an `R`-module. -/
  projective_span_singleton : ∀ a : R, Module.Projective R (Ideal.span ({a} : Set R))

/-- Equivalence characterization of `Ring.IsPPRing`. -/
@[grind =]
theorem isPPRing_iff :
    IsPPRing R ↔ ∀ a : R, Module.Projective R (Ideal.span ({a} : Set R)) :=
  ⟨fun h ↦ h.projective_span_singleton, fun h ↦ ⟨h⟩⟩

end Defs

section Hierarchy

variable {R : Type u} [CommRing R]

/-- Every commutative semihereditary ring is a PP ring. -/
instance (priority := 100) IsSemihereditary.toIsPPRing [Ring.IsSemihereditary R] : IsPPRing R where
  projective_span_singleton a :=
    Ring.IsSemihereditary.projective_of_fg_submodule (Submodule.fg_span_singleton a)

/-- Every commutative PP ring is a PF ring. -/
instance (priority := 100) IsPPRing.toIsPFRing [IsPPRing R] : IsPFRing R where
  flat_span_singleton a :=
    have : Module.Projective R (Ideal.span ({a} : Set R)) :=
      IsPPRing.projective_span_singleton a
    Module.Flat.of_projective

private theorem projective_span_singleton_of_isDomain {D : Type*} [CommRing D] [IsDomain D]
    (a : D) : Module.Projective D (Ideal.span ({a} : Set D)) := by
  by_cases ha : a = 0
  · subst ha
    have heq : (Ideal.span ({(0 : D)} : Set D) : Ideal D) = ⊥ := by simp
    have : Module.Free D (⊥ : Ideal D) := inferInstance
    exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ heq.symm)
  · let f : D →ₗ[D] Ideal.span ({a} : Set D) :=
      LinearMap.toSpanSingleton D _ ⟨a, Ideal.mem_span_singleton_self a⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y hxy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have heq : x * a = y * a := by
          simpa [f, LinearMap.toSpanSingleton_apply, smul_eq_mul] using congrArg Subtype.val hxy
        exact mul_right_cancel₀ ha heq
      · obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
        exact ⟨r, Subtype.ext (by simp [f, LinearMap.toSpanSingleton_apply, smul_eq_mul])⟩
    exact Module.Projective.of_equiv (LinearEquiv.ofBijective f hbij)

/-- Every commutative integral domain is a PP ring (and hence a PF ring). -/
instance (priority := 100) isPPRing_of_isDomain [IsDomain R] : IsPPRing R where
  projective_span_singleton := projective_span_singleton_of_isDomain

/-- Every commutative ring of weak global dimension at most `1` is a PF ring. -/
theorem isPFRing_of_weakGlobalDimension_le_one (h : Ring.weakGlobalDimension R ≤ 1) :
    IsPFRing R where
  flat_span_singleton _ := Ring.weakGlobalDimension_le_one_iff_forall_ideal_flat.mp h _

end Hierarchy

end Ring

/-! ### Ring equivalence invariance and localization stability -/

section EquivAndLocalization

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

private theorem flat_comap_ringEquiv (e : R ≃+* S) {J : Ideal S}
    (hI : Module.Flat R (Ideal.comap e.toRingHom J)) : Module.Flat S J := by
  let _ : Algebra R S := RingHom.toAlgebra e.toRingHom
  let _ : Module R J := Module.compHom J e.toRingHom
  have : IsScalarTower R S J := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let toJ : Ideal.comap e.toRingHom J →ₗ[R] J :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (e.map_mul r x.1) }
  let lift : TensorProduct R S (Ideal.comap e.toRingHom J) →ₗ[S] J :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun s ↦
          { toFun := fun x ↦ s • toJ x
            map_add' := fun x y ↦ by rw [map_add, smul_add]
            map_smul' := fun r x ↦ by
              change s • toJ (r • x) = (RingHom.id R r) • (s • toJ x)
              rw [toJ.map_smul, RingHom.id_apply, smul_comm] }
        map_add' := fun s₁ s₂ ↦ by
          ext x
          exact add_smul s₁ s₂ (e x.1)
        map_smul' := fun s₁ s₂ ↦ by
          ext x
          change (s₁ * s₂) * e x.1 = s₁ * (s₂ * e x.1)
          ring }
  let inv : J →ₗ[S] TensorProduct R S (Ideal.comap e.toRingHom J) :=
    { toFun := fun y ↦ (1 : S) ⊗ₜ[R] ⟨e.symm y.1, by
        change e (e.symm y.1) ∈ J; rw [e.apply_symm_apply]; exact y.2⟩
      map_add' := fun y₁ y₂ ↦ by
        rw [← TensorProduct.tmul_add]
        congr 1
        exact Subtype.ext (e.symm.map_add y₁.1 y₂.1)
      map_smul' := fun s y ↦ by
        let y' : Ideal.comap e.toRingHom J :=
          ⟨e.symm y.1, by change e (e.symm y.1) ∈ J; rw [e.apply_symm_apply]; exact y.2⟩
        let sy' : Ideal.comap e.toRingHom J :=
          ⟨e.symm (s * y.1), by
            change e (e.symm (s * y.1)) ∈ J; rw [e.apply_symm_apply]; exact J.mul_mem_left s y.2⟩
        change (1 : S) ⊗ₜ[R] sy' = s • ((1 : S) ⊗ₜ[R] y')
        have hs : s = algebraMap R S (e.symm s) := (e.apply_symm_apply s).symm
        calc (1 : S) ⊗ₜ[R] sy'
          _ = (1 : S) ⊗ₜ[R] (e.symm s • y') := by
              congr 1; exact Subtype.ext (e.symm.map_mul s y.1)
          _ = (e.symm s • (1 : S)) ⊗ₜ[R] y' := by
              rw [TensorProduct.smul_tmul]
          _ = s ⊗ₜ[R] y' := by
              congr 1; rw [Algebra.smul_def, mul_one, ← hs]
          _ = s • ((1 : S) ⊗ₜ[R] y') := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] }
  let eqv : TensorProduct R S (Ideal.comap e.toRingHom J) ≃ₗ[S] J :=
    LinearEquiv.ofLinearMap lift inv
      (by
        ext ⟨y, hy⟩
        change (lift ((1 : S) ⊗ₜ[R] ⟨e.symm y, _⟩) : S) = y
        simp only [lift, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
          AddHom.coe_mk, one_smul, toJ]
        exact e.apply_symm_apply y)
      (by
        apply LinearMap.restrictScalars_injective R
        apply TensorProduct.ext'
        intro s ⟨x, hx⟩
        change inv (lift (s ⊗ₜ[R] (⟨x, hx⟩ : Ideal.comap e.toRingHom J))) =
          s ⊗ₜ[R] (⟨x, hx⟩ : Ideal.comap e.toRingHom J)
        have hlift : lift (s ⊗ₜ[R] (⟨x, hx⟩ : Ideal.comap e.toRingHom J)) =
            ⟨s * e x, J.mul_mem_left s hx⟩ := rfl
        rw [hlift]
        let sx' : Ideal.comap e.toRingHom J :=
          ⟨e.symm (s * e x), by
            change e (e.symm (s * e x)) ∈ J
            rw [e.apply_symm_apply]
            exact J.mul_mem_left s hx⟩
        change (1 : S) ⊗ₜ[R] sx' = s ⊗ₜ[R] (⟨x, hx⟩ : Ideal.comap e.toRingHom J)
        have hmul : sx' = e.symm s • (⟨x, hx⟩ : Ideal.comap e.toRingHom J) := Subtype.ext (by
          change e.symm (s * e x) = e.symm s * x
          rw [map_mul, e.symm_apply_apply])
        rw [hmul, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        congr 1
        exact e.apply_symm_apply s)
  have : Module.Flat S (TensorProduct R S (Ideal.comap e.toRingHom J)) :=
    Module.Flat.baseChange R S (Ideal.comap e.toRingHom J)
  exact Module.Flat.of_linearEquiv eqv.symm

private theorem projective_comap_ringEquiv (e : R ≃+* S) {J : Ideal S}
    (hI : Module.Projective R (Ideal.comap e.toRingHom J)) : Module.Projective S J := by
  have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨RingHom.ext e.symm_apply_apply, RingHom.ext e.apply_symm_apply⟩
  have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨RingHom.ext e.apply_symm_apply, RingHom.ext e.symm_apply_apply⟩
  let eqv : Ideal.comap e.toRingHom J ≃ₛₗ[e.toRingHom] J :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦
        ⟨e.symm y.1, by change e (e.symm y.1) ∈ J; rw [e.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (e.map_mul r x.1) }
  exact Module.Projective.of_equiv eqv

private theorem isPFRing_of_ringEquiv {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A ≃+* B) (hA : Ring.IsPFRing A) : Ring.IsPFRing B where
  flat_span_singleton b := by
    have hcomap : Ideal.comap f.toRingHom (Ideal.span ({b} : Set B)) =
        Ideal.span ({f.symm b} : Set A) := by
      ext x
      rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨f.symm c, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨f a, ?_⟩⟩
      · have h1 := congrArg f.symm hc
        simpa [map_mul, f.symm_apply_apply] using h1
      · have h1 := congrArg f ha
        simpa [map_mul, f.apply_symm_apply] using h1
    have hflat : Module.Flat A (Ideal.comap f.toRingHom (Ideal.span ({b} : Set B))) :=
      hcomap ▸ hA.flat_span_singleton (f.symm b)
    exact flat_comap_ringEquiv f hflat

private theorem isPPRing_of_ringEquiv {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A ≃+* B) (hA : Ring.IsPPRing A) : Ring.IsPPRing B where
  projective_span_singleton b := by
    have hcomap : Ideal.comap f.toRingHom (Ideal.span ({b} : Set B)) =
        Ideal.span ({f.symm b} : Set A) := by
      ext x
      rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      refine ⟨fun ⟨c, hc⟩ ↦ ⟨f.symm c, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨f a, ?_⟩⟩
      · have h1 := congrArg f.symm hc
        simpa [map_mul, f.symm_apply_apply] using h1
      · have h1 := congrArg f ha
        simpa [map_mul, f.apply_symm_apply] using h1
    have hproj : Module.Projective A (Ideal.comap f.toRingHom (Ideal.span ({b} : Set B))) :=
      hcomap ▸ hA.projective_span_singleton (f.symm b)
    exact projective_comap_ringEquiv f hproj

/-- Being a PF ring is invariant under ring equivalences. -/
theorem RingEquiv.isPFRing_iff (e : R ≃+* S) : Ring.IsPFRing R ↔ Ring.IsPFRing S :=
  ⟨isPFRing_of_ringEquiv e, isPFRing_of_ringEquiv e.symm⟩

/-- Being a PP ring is invariant under ring equivalences. -/
theorem RingEquiv.isPPRing_iff (e : R ≃+* S) : Ring.IsPPRing R ↔ Ring.IsPPRing S :=
  ⟨isPPRing_of_ringEquiv e, isPPRing_of_ringEquiv e.symm⟩

namespace Ring

private theorem flat_span_singleton_of_isLocalization [IsPFRing R] (W : Submonoid R)
    (A : Type*) [CommRing A] [Algebra R A] [IsLocalization W A] (x : A) :
    Module.Flat A (Ideal.span ({x} : Set A)) := by
  obtain ⟨⟨r, s⟩, hr⟩ := IsLocalization.surj W x
  have hs : IsUnit (algebraMap R A s) := IsLocalization.map_units A s
  have hx_span : Ideal.span ({x} : Set A) = Ideal.span ({algebraMap R A r} : Set A) := by
    rw [← hr]
    exact (Ideal.span_singleton_mul_right_unit hs x).symm
  have hloc_eq : Ideal.span ({x} : Set A) =
      (Ideal.span ({r} : Set R)).localized' A W (Algebra.linearMap R A) := by
    rw [Submodule.localized'_span, Set.image_singleton]
    exact hx_span
  have : Module.Flat R (Ideal.span ({r} : Set R)) := IsPFRing.flat_span_singleton r
  have : Module.Flat A
      ((Ideal.span ({r} : Set R)).localized' A W (Algebra.linearMap R A)) :=
    Module.Flat.of_isLocalizedModule A W
      ((Ideal.span ({r} : Set R)).toLocalized' A W (Algebra.linearMap R A))
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofEq _ _ hloc_eq)

/-- Every localization `A` of a PF ring `R` at a multiplicative submonoid `W` is a PF ring. -/
theorem IsPFRing.of_isLocalization [IsPFRing R] (W : Submonoid R) (A : Type*) [CommRing A]
    [Algebra R A] [IsLocalization W A] : IsPFRing A where
  flat_span_singleton := flat_span_singleton_of_isLocalization W A

end Ring

end EquivAndLocalization

namespace Localization

/-- The canonical localization `Localization W` of a PF ring `R` is a PF ring. -/
instance instIsPFRing {R : Type u} [CommRing R] [Ring.IsPFRing R] (W : Submonoid R) :
    Ring.IsPFRing (Localization W) :=
  Ring.IsPFRing.of_isLocalization W (Localization W)

namespace AtPrime

/-- The localization `Localization.AtPrime P` of a PF ring `R` at a prime ideal `P` is a PF
ring. -/
instance instIsPFRing {R : Type u} [CommRing R] [Ring.IsPFRing R] (P : Ideal R) [P.IsPrime] :
    Ring.IsPFRing (Localization.AtPrime P) :=
  Ring.IsPFRing.of_isLocalization P.primeCompl (Localization.AtPrime P)

end AtPrime

end Localization

/-! ### Glaz Theorem 4.2.2(3): local and global characterizations of PF rings -/

namespace Ring

section GlazPFRing

variable {R : Type u} [CommRing R]

private theorem noZeroDivisors_of_isLocalRing_of_isPFRing [IsLocalRing R] [IsPFRing R] :
    NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    have : Module.Flat R (Ideal.span ({a} : Set R)) := IsPFRing.flat_span_singleton a
    let x : Fin 1 → Ideal.span ({a} : Set R) := fun _ ↦ ⟨a, Ideal.mem_span_singleton_self a⟩
    let f : Fin 1 → R := fun _ ↦ b
    have hrel : ∑ i : Fin 1, f i • x i = 0 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, f, x]
      exact Subtype.ext (by simp [smul_eq_mul, mul_comm, hab])
    obtain ⟨k, c, y, hxy, hfc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
    choose d hd using fun j : Fin k ↦ Ideal.mem_span_singleton'.mp (y j).2
    have ha_sum : a = (∑ j : Fin k, c 0 j * d j) * a := by
      have h0 := congrArg Subtype.val (hxy 0)
      change (x 0 : R) = ((∑ j : Fin k, c 0 j • y j : Ideal.span ({a} : Set R)) : R) at h0
      rw [Submodule.coe_sum] at h0
      have hsum : (∑ j : Fin k, ((c 0 j • y j : Ideal.span ({a} : Set R)) : R)) =
          (∑ j : Fin k, c 0 j * d j) * a := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change c 0 j * (y j).1 = c 0 j * d j * a
        rw [← hd j, mul_assoc]
      exact h0.trans hsum
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one
        (sub_add_cancel (1 : R) (∑ j : Fin k, c 0 j * d j)) with hunit | hsum_unit
    · left
      have hzero : (1 - ∑ j : Fin k, c 0 j * d j) * a = 0 := by
        rw [sub_mul, one_mul, ← ha_sum, sub_self]
      exact hunit.mul_right_eq_zero.mp hzero
    · have hex : ∃ j : Fin k, IsUnit (c 0 j) := by
        by_contra hnone
        push Not at hnone
        have hmem : ∑ j : Fin k, c 0 j * d j ∈ IsLocalRing.maximalIdeal R :=
          Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_right _ _
            ((IsLocalRing.mem_maximalIdeal (c 0 j)).mpr (hnone j))
        exact (IsLocalRing.notMem_maximalIdeal.mpr hsum_unit) hmem
      obtain ⟨j, hj⟩ := hex
      right
      have hbc : c 0 j * b = 0 := by
        simpa [f, mul_comm] using hfc j
      exact hj.mul_right_eq_zero.mp hbc

/-- **Glaz Theorem 4.2.2(3) (local form)**: a commutative local ring `R` is a PF ring if and only
if `R` is an integral domain. -/
theorem isPFRing_iff_isDomain [IsLocalRing R] : IsPFRing R ↔ IsDomain R :=
  ⟨fun _ ↦ @NoZeroDivisors.to_isDomain R _ inferInstance noZeroDivisors_of_isLocalRing_of_isPFRing,
    fun _ ↦ inferInstance⟩

private theorem flat_span_singleton_of_forall_isMaximal_isPFRing
    (h : ∀ (M : Ideal R) [M.IsMaximal], IsPFRing (Localization.AtPrime M)) (a : R) :
    Module.Flat R (Ideal.span ({a} : Set R)) := by
  refine Module.flat_of_localized_maximal _ fun M hM ↦ ?_
  have : M.IsPrime := hM.isPrime
  let S := Localization.AtPrime M
  have hS : IsPFRing S := h M
  let f := (Ideal.span ({a} : Set R)).toLocalized' S M.primeCompl (Algebra.linearMap R S)
  have heq : (Ideal.span ({a} : Set R)).localized' S M.primeCompl (Algebra.linearMap R S) =
      Ideal.span ({algebraMap R S a} : Set S) := by
    rw [Submodule.localized'_span, Set.image_singleton]
    rfl
  have hflatS : Module.Flat S
      ((Ideal.span ({a} : Set R)).localized' S M.primeCompl (Algebra.linearMap R S)) := by
    have : Module.Flat S (Ideal.span ({algebraMap R S a} : Set S)) :=
      hS.flat_span_singleton (algebraMap R S a)
    exact Module.Flat.of_linearEquiv (LinearEquiv.ofEq _ _ heq)
  let _ : IsScalarTower R S
      ((Ideal.span ({a} : Set R)).localized' S M.primeCompl (Algebra.linearMap R S)) :=
    inferInstance
  have hflat_res : Module.Flat R
      ((Ideal.span ({a} : Set R)).localized' S M.primeCompl (Algebra.linearMap R S)) :=
    (Module.flat_iff_of_isLocalization S M.primeCompl _).mp hflatS
  let e : LocalizedModule M.primeCompl (Ideal.span ({a} : Set R)) ≃ₗ[R]
      ((Ideal.span ({a} : Set R)).localized' S M.primeCompl (Algebra.linearMap R S)) :=
    ((IsLocalizedModule.iso M.primeCompl f).symm.trans
      (IsLocalizedModule.iso M.primeCompl
        (LocalizedModule.mkLinearMap M.primeCompl (Ideal.span ({a} : Set R))))).symm.restrictScalars
      R
  exact Module.Flat.of_linearEquiv e

/-- **Glaz Theorem 4.2.2(3) (maximal local-global form)**: a commutative ring `R` is a PF ring if
and only if `Localization.AtPrime M` is an integral domain for every maximal ideal `M` of `R`. -/
theorem isPFRing_iff_forall_isMaximal_isDomain :
    IsPFRing R ↔ ∀ (M : Ideal R) [M.IsMaximal], IsDomain (Localization.AtPrime M) := by
  refine ⟨fun _ M hM ↦ ?_, fun h ↦ ⟨flat_span_singleton_of_forall_isMaximal_isPFRing fun M hM ↦ ?_⟩⟩
  · have : M.IsPrime := hM.isPrime
    exact isPFRing_iff_isDomain.mp inferInstance
  · have : M.IsPrime := hM.isPrime
    exact isPFRing_iff_isDomain.mpr (h M)

/-- **Glaz Theorem 4.2.2(3) (prime local-global form)**: a commutative ring `R` is a PF ring if and
only if `Localization.AtPrime P` is an integral domain for every prime ideal `P` of `R`. -/
theorem isPFRing_iff_forall_isPrime_isDomain :
    IsPFRing R ↔ ∀ (P : Ideal R) [P.IsPrime], IsDomain (Localization.AtPrime P) :=
  ⟨fun _ _ _ ↦ isPFRing_iff_isDomain.mp inferInstance,
    fun h ↦ isPFRing_iff_forall_isMaximal_isDomain.mpr fun M hM ↦
      have : M.IsPrime := hM.isPrime
      h M⟩

/-- Every commutative PF ring is reduced. -/
theorem IsPFRing.isReduced [IsPFRing R] : IsReduced R :=
  isReduced_ofLocalizationMaximal R fun M hM ↦ by
    have : M.IsPrime := hM.isPrime
    have : IsDomain (Localization.AtPrime M) :=
      isPFRing_iff_forall_isMaximal_isDomain.mp ‹_› M
    infer_instance

end GlazPFRing

section GlazGaussianEquiv

variable {R : Type u} [CommRing R]

/-- **Glaz (2005) — weak global dimension criterion for Gaussian PF rings**: over a Gaussian
commutative ring `R`, `R` is a PF ring if and only if `Ring.weakGlobalDimension R ≤ 1`. -/
theorem isPFRing_iff_weakGlobalDimension_le_one_of_isGaussian [Ring.IsGaussian R] :
    IsPFRing R ↔ Ring.weakGlobalDimension R ≤ 1 := by
  refine ⟨fun hPF ↦ ?_, isPFRing_of_weakGlobalDimension_le_one⟩
  rw [Ring.weakGlobalDimension_le_one_iff_preValuationRing_and_isReduced]
  refine ⟨fun M hM ↦ ?_, IsPFRing.isReduced⟩
  have : M.IsPrime := hM.isPrime
  have : IsDomain (Localization.AtPrime M) :=
    isPFRing_iff_forall_isMaximal_isDomain.mp hPF M
  have hval : ValuationRing (Localization.AtPrime M) :=
    Ring.isGaussian_iff_valuationRing.mp inferInstance
  infer_instance

private theorem exists_idempotent_annihilator_of_isPPRing [IsPPRing R] (a : R) :
    ∃ e : R, IsIdempotentElem e ∧ ∀ x : R, x * a = 0 ↔ x = x * e := by
  have : Module.Projective R (Ideal.span ({a} : Set R)) :=
    IsPPRing.projective_span_singleton a
  let π : R →ₗ[R] Ideal.span ({a} : Set R) :=
    LinearMap.toSpanSingleton R _ ⟨a, Ideal.mem_span_singleton_self a⟩
  have hπ : Function.Surjective π := by
    rintro ⟨y, hy⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    exact ⟨r, Subtype.ext (by simp [π, LinearMap.toSpanSingleton_apply, smul_eq_mul])⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let u : R := s ⟨a, Ideal.mem_span_singleton_self a⟩
  have hua : u * a = a := by
    have h1 := congrArg Subtype.val (DFunLike.congr_fun hs ⟨a, Ideal.mem_span_singleton_self a⟩)
    simpa [π, u, LinearMap.toSpanSingleton_apply, smul_eq_mul] using h1
  let e : R := 1 - u
  have he_ann : e * a = 0 := by
    rw [sub_mul, one_mul, hua, sub_self]
  have he_iff : ∀ x : R, x * a = 0 ↔ x = x * e := by
    intro x
    constructor
    · intro hxa
      have h0 : x • (⟨a, Ideal.mem_span_singleton_self a⟩ : Ideal.span ({a} : Set R)) = 0 :=
        Subtype.ext (by simp [smul_eq_mul, hxa])
      have hxu : x * u = 0 := by
        let ax : Ideal.span ({a} : Set R) := ⟨a, Ideal.mem_span_singleton_self a⟩
        have h1 : s (x • ax) = 0 := by
          rw [h0, map_zero]
        rw [s.map_smul, smul_eq_mul] at h1
        exact h1
      change x = x * (1 - u)
      rw [mul_sub, mul_one, hxu, sub_zero]
    · intro hxe
      rw [hxe, mul_assoc, he_ann, mul_zero]
  have he_idem : IsIdempotentElem e := ((he_iff e).mp he_ann).symm
  exact ⟨e, he_idem, he_iff⟩

private theorem exists_idempotent_and_regular_witness_of_list [IsPPRing R] :
    ∀ l : List R, ∃ E r : R,
      IsIdempotentElem E ∧
      r ∈ Ideal.span ({x : R | x ∈ l} : Set R) ∧
      (∀ a ∈ l, a * E = 0) ∧
      (∀ x : R, x * r = 0 → x = x * E)
  | [] => ⟨1, 0, IsIdempotentElem.one, zero_mem _, by simp, fun x _ ↦ (mul_one x).symm⟩
  | a :: t => by
    obtain ⟨e, he_idem, he_iff⟩ := exists_idempotent_annihilator_of_isPPRing a
    obtain ⟨Et, rt, hEt_idem, hrt_mem, hEt_ann, hrt_iff⟩ :=
      exists_idempotent_and_regular_witness_of_list t
    refine ⟨e * Et, a + e * rt, he_idem.mul hEt_idem, ?_, ?_, ?_⟩
    · refine add_mem ?_ ?_
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ e
          (Ideal.span_mono (fun y hy ↦ List.mem_cons_of_mem a hy) hrt_mem)
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbt
      · have heb : e * b = 0 := (he_iff e).mpr he_idem.eq.symm
        calc
          b * (e * Et) = (e * b) * Et := by ring
          _ = 0 * Et := by rw [heb]
          _ = 0 := zero_mul Et
      · calc
          b * (e * Et) = e * (b * Et) := by ring
          _ = e * 0 := by rw [hEt_ann b hbt]
          _ = 0 := mul_zero e
    · intro x hxr
      have hxEt : x * (e * rt) = 0 := by
        calc
          x * (e * rt) = (x * (a + e * rt)) * e := by
            have hae : a * e = 0 := by rw [mul_comm]; exact (he_iff e).mpr he_idem.eq.symm
            calc
              x * (e * rt) = x * (e * e * rt) := by rw [he_idem.eq]
              _ = x * ((a + e * rt) * e) := by rw [add_mul, hae, zero_add]; ring
              _ = (x * (a + e * rt)) * e := by ring
          _ = 0 * e := by rw [hxr]
          _ = 0 := zero_mul e
      have hxe : x * e = x * e * Et := hrt_iff (x * e) (by rw [mul_assoc, hxEt])
      have hxa : x * a = 0 := by
        calc
          x * a = x * (a + e * rt) - x * (e * rt) := by ring
          _ = 0 - 0 := by rw [hxr, hxEt]
          _ = 0 := sub_zero 0
      have hxxe : x = x * e := (he_iff x).mp hxa
      calc
        x = x * e := hxxe
        _ = x * e * Et := hxe
        _ = x * (e * Et) := mul_assoc x e Et

private theorem ideal_comap_ringEquiv_projective {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) {I : Ideal A} (hB : Module.Projective B (Ideal.map e.toRingHom I)) :
    Module.Projective A I := by
  have hcomap : Ideal.comap e.symm.toRingHom I = Ideal.map e.toRingHom I := by
    ext b
    rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · intro hb
      rw [← e.apply_symm_apply b]
      exact Ideal.mem_map_of_mem _ hb
    · intro hb
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp hb
      simpa using ha
  have hB' : Module.Projective B (Ideal.comap e.symm.toRingHom I) := hcomap ▸ hB
  exact projective_comap_ringEquiv e.symm hB'

private theorem ideal_projective_of_prod {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal (A × B)} (h₁ : Module.Projective A (Ideal.map (RingHom.fst A B) I))
    (h₂ : Module.Projective B (Ideal.map (RingHom.snd A B) I)) :
    Module.Projective (A × B) I := by
  have hI := Ideal.ideal_prod_eq I
  let J₁ := Ideal.map (RingHom.fst A B) I
  let J₂ := Ideal.map (RingHom.snd A B) I
  obtain ⟨σ₁, hσ₁⟩ := Module.projective_def.mp h₁
  obtain ⟨σ₂, hσ₂⟩ := Module.projective_def.mp h₂
  let inl : A →+ A × B :=
    { toFun := fun a ↦ (a, 0), map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp }
  let inr : B →+ A × B :=
    { toFun := fun b ↦ (0, b), map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp }
  let lift₁ : (J₁ →₀ A) →+ ((J₁ ⊕ J₂) →₀ A × B) :=
    (Finsupp.mapRange.addMonoidHom inl).comp (Finsupp.mapDomain.addMonoidHom Sum.inl)
  let lift₂ : (J₂ →₀ B) →+ ((J₁ ⊕ J₂) →₀ A × B) :=
    (Finsupp.mapRange.addMonoidHom inr).comp (Finsupp.mapDomain.addMonoidHom Sum.inr)
  have hlift₁_smul : ∀ (ab : A × B) (v : J₁ →₀ A), lift₁ (ab.1 • v) = ab • lift₁ v := by
    intro ab v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [smul_add, map_add, map_add, smul_add, hu, hw]
    | single x a =>
      ext k <;>
        simp only [lift₁, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
          Finsupp.mapRange.addMonoidHom_apply, Finsupp.smul_single, smul_eq_mul,
          Finsupp.mapDomain_single, Finsupp.mapRange_single, inl, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk] <;>
        by_cases hk : (Sum.inl x : J₁ ⊕ J₂) = k <;> simp [hk]
  have hlift₂_smul : ∀ (ab : A × B) (v : J₂ →₀ B), lift₂ (ab.2 • v) = ab • lift₂ v := by
    intro ab v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [smul_add, map_add, map_add, smul_add, hu, hw]
    | single y b =>
      ext k <;>
        simp only [lift₂, AddMonoidHom.comp_apply, Finsupp.mapDomain.addMonoidHom_apply,
          Finsupp.mapRange.addMonoidHom_apply, Finsupp.smul_single, smul_eq_mul,
          Finsupp.mapDomain_single, Finsupp.mapRange_single, inr, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk] <;>
        by_cases hk : (Sum.inr y : J₁ ⊕ J₂) = k <;> simp [hk]
  let ι : Ideal.prod J₁ J₂ →ₗ[A × B] ((J₁ ⊕ J₂) →₀ A × B) :=
    { toFun := fun p ↦ lift₁ (σ₁ ⟨p.1.1, p.2.1⟩) + lift₂ (σ₂ ⟨p.1.2, p.2.2⟩)
      map_add' := fun p q ↦ by
        change lift₁ (σ₁ (⟨p.1.1, p.2.1⟩ + ⟨q.1.1, q.2.1⟩)) +
            lift₂ (σ₂ (⟨p.1.2, p.2.2⟩ + ⟨q.1.2, q.2.2⟩)) = _
        simp only [map_add]
        abel
      map_smul' := fun ab p ↦ by
        change lift₁ (σ₁ (ab.1 • ⟨p.1.1, p.2.1⟩)) + lift₂ (σ₂ (ab.2 • ⟨p.1.2, p.2.2⟩)) = _
        rw [RingHom.id_apply, σ₁.map_smul, σ₂.map_smul, hlift₁_smul, hlift₂_smul, smul_add] }
  let π : ((J₁ ⊕ J₂) →₀ A × B) →ₗ[A × B] Ideal.prod J₁ J₂ :=
    Finsupp.linearCombination (A × B) (Sum.elim
      (fun x : J₁ ↦ ⟨(x.1, 0), x.2, zero_mem J₂⟩)
      (fun y : J₂ ↦ ⟨(0, y.1), zero_mem J₁, y.2⟩))
  have hπ₁ : ∀ v : J₁ →₀ A, π (lift₁ v) =
      ⟨((Finsupp.linearCombination A id v : J₁).1, 0),
        (Finsupp.linearCombination A id v : J₁).2, zero_mem J₂⟩ := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => ext <;> simp
    | add u w hu hw =>
      rw [map_add, map_add, map_add, hu, hw]
      ext <;> simp
    | single x a =>
      ext <;> simp [lift₁, π, inl, Finsupp.mapDomain_single]
  have hπ₂ : ∀ v : J₂ →₀ B, π (lift₂ v) =
      ⟨(0, (Finsupp.linearCombination B id v : J₂).1),
        zero_mem J₁, (Finsupp.linearCombination B id v : J₂).2⟩ := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => ext <;> simp
    | add u w hu hw =>
      rw [map_add, map_add, map_add, hu, hw]
      ext <;> simp
    | single y b =>
      ext <;> simp [lift₂, π, inr, Finsupp.mapDomain_single]
  have hprod : Module.Projective (A × B) (Ideal.prod J₁ J₂) := by
    refine Module.Projective.of_split ι π ?_
    ext p
    · change (π (lift₁ (σ₁ ⟨p.1.1, p.2.1⟩) + lift₂ (σ₂ ⟨p.1.2, p.2.2⟩))).1.1 = p.1.1
      rw [map_add, hπ₁, hπ₂]
      simpa using congrArg Subtype.val (hσ₁ ⟨p.1.1, p.2.1⟩)
    · change (π (lift₁ (σ₁ ⟨p.1.1, p.2.1⟩) + lift₂ (σ₂ ⟨p.1.2, p.2.2⟩))).1.2 = p.1.2
      rw [map_add, hπ₁, hπ₂]
      simpa using congrArg Subtype.val (hσ₂ ⟨p.1.2, p.2.2⟩)
  exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ hI.symm)

/-- **Glaz (2005) — semihereditary criterion for Gaussian PP rings**: over a Gaussian commutative
ring `R`, `R` is a PP ring if and only if `R` is semihereditary. -/
theorem isPPRing_iff_isSemihereditary_of_isGaussian [Ring.IsGaussian R] :
    IsPPRing R ↔ Ring.IsSemihereditary R := by
  refine ⟨fun hPP ↦ ?_, fun _ ↦ inferInstance⟩
  rw [Ring.isSemihereditary_iff_forall_fg_ideal_projective]
  intro I hI
  classical
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨E, r, hE, hr_mem, hE_ann, hr_iff⟩ :=
    exists_idempotent_and_regular_witness_of_list s.toList
  have hset_eq : ({x : R | x ∈ s.toList} : Set R) = (s : Set R) := by
    ext x
    simp
  have hI_kill : ∀ y ∈ Ideal.span (s : Set R), y * E = 0 := by
    intro y hy
    refine Submodule.span_induction (fun z hz ↦ hE_ann z (Finset.mem_toList.mpr hz))
      (zero_mul E) (fun u v _ _ hu hv ↦ by rw [add_mul, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [smul_eq_mul, mul_assoc, hu, mul_zero]) hy
  have hrI : r ∈ Ideal.span (s : Set R) := hset_eq ▸ hr_mem
  let S₁ := R ⧸ Ideal.span ({E} : Set R)
  let S₂ := R ⧸ Ideal.span ({1 - E} : Set R)
  let algEq : R ≃ₐ[R] S₁ × S₂ :=
    AlgEquiv.prodQuotientOfIsIdempotentElem R hE hE.one_sub
      (add_sub_cancel E 1) hE.mul_one_sub_self
  let heq : R ≃+* S₁ × S₂ := algEq.toRingEquiv
  let q₁ : R →+* S₁ := Ideal.Quotient.mk (Ideal.span ({E} : Set R))
  let I' : Ideal (S₁ × S₂) := Ideal.map (heq : R →+* S₁ × S₂) (Ideal.span (s : Set R))
  have hS₁_gauss : Ring.IsGaussian S₁ := inferInstance
  have hS₁_prufer : Ring.IsPrufer S₁ := Ring.IsGaussian.toIsPrufer
  let J₁ : Ideal S₁ := Ideal.map (RingHom.fst S₁ S₂) I'
  let J₂ : Ideal S₂ := Ideal.map (RingHom.snd S₁ S₂) I'
  have hJ₁_eq : J₁ = Ideal.map q₁ (Ideal.span (s : Set R)) := by
    dsimp [J₁, I']
    rw [Ideal.map_map]
    exact congrArg (fun φ ↦ Ideal.map φ (Ideal.span (s : Set R))) (by
      ext x
      change (algEq x).1 = q₁ x
      rw [AlgEquiv.prodQuotientOfIsIdempotentElem_apply])
  have hJ₁_fg : J₁.FG := by
    rw [hJ₁_eq]
    refine ⟨s.image q₁, ?_⟩
    rw [Finset.coe_image, Ideal.map_span]
  have hJ₁_reg : J₁.IsRegular := by
    rw [Ideal.isRegular_iff]
    refine ⟨q₁ r, ?_, ?_⟩
    · rw [hJ₁_eq]
      exact Ideal.mem_map_of_mem q₁ hrI
    · rw [mem_nonZeroDivisors_iff_left]
      intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [← map_mul, mul_comm] at hz
      change q₁ (x * r) = 0 at hz
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
      obtain ⟨t, ht⟩ := hz
      have hmul : (x - x * E) * r = 0 := by
        calc
          (x - x * E) * r = x * r * (1 - E) := by ring
          _ = (E * t) * (1 - E) := by rw [ht]
          _ = t * (E * (1 - E)) := by ring
          _ = t * 0 := by rw [hE.mul_one_sub_self]
          _ = 0 := mul_zero t
      have hxxE := hr_iff (x - x * E) hmul
      have hxE : x = x * E := by
        have hzero : (x - x * E) * E = 0 := by
          calc
            (x - x * E) * E = x * E - x * (E * E) := by ring
            _ = x * E - x * E := by rw [hE.eq]
            _ = 0 := sub_self (x * E)
        rw [hzero] at hxxE
        exact sub_eq_zero.mp hxxE
      change q₁ x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨x, by rw [mul_comm, ← hxE]⟩
  have hJ₁_proj : Module.Projective S₁ J₁ :=
    (Ring.isPrufer_iff_forall_fg_isRegular_projective.mp hS₁_prufer) hJ₁_fg hJ₁_reg
  have hJ₂_bot : J₂ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Ideal.mem_bot]
    obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Prod.snd_surjective).mp hy
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ heq.surjective).mp hp
    change (algEq z).2 = 0
    rw [AlgEquiv.prodQuotientOfIsIdempotentElem_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨z, ?_⟩
    have hzE : z * E = 0 := hI_kill z hz
    calc
      z = z * 1 - z * E := by rw [mul_one, hzE, sub_zero]
      _ = (1 - E) * z := by ring
  have hJ₂_proj : Module.Projective S₂ J₂ := by
    have : Module.Free S₂ (⊥ : Ideal S₂) := inferInstance
    exact Module.Projective.of_equiv (LinearEquiv.ofEq _ _ hJ₂_bot.symm)
  exact ideal_comap_ringEquiv_projective heq (ideal_projective_of_prod hJ₁_proj hJ₂_proj)

end GlazGaussianEquiv

end Ring

/-! ### Concrete benchmarks separating PP, semihereditary, Gaussian, and PF rings -/

section SeparationWitnesses

/-- The polynomial ring `ℤ[X]` is a PP ring (since it is an integral domain), yet it is not
semihereditary. -/
theorem Polynomial.isPPRing_int_and_not_isSemihereditary :
    Ring.IsPPRing (Polynomial ℤ) ∧ ¬ Ring.IsSemihereditary (Polynomial ℤ) := by
  refine ⟨inferInstance, fun hsemi ↦ ?_⟩
  exact Polynomial.not_isPruferDomain_int (isPruferDomain_iff_isSemihereditary.mpr hsemi)

/-- `ZMod 4` is a Gaussian commutative ring that is not a PF ring (hence neither a PP ring nor
reduced). -/
theorem ZMod.isGaussian_four_and_not_isPFRing :
    Ring.IsGaussian (ZMod 4) ∧ ¬ Ring.IsPFRing (ZMod 4) := by
  refine ⟨ZMod.isGaussian_four_and_not_isReduced.1, fun hPF ↦ ?_⟩
  exact ZMod.isGaussian_four_and_not_isReduced.2 hPF.isReduced

end SeparationWitnesses

