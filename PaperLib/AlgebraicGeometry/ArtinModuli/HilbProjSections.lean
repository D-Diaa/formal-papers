module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbPointsGlue
public import PaperLib.AlgebraicGeometry.FlagVariety.PluckerImmersion
public import PaperLib.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.BaseChange
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
public import TauCeti.RingTheory.MvPolynomial.Finrank

import PaperLib.LinearAlgebra.Determinant.Compound
import Mathlib.Algebra.Field.IsField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Projective Section Maps and Surjectivity for `Hilb^n(ℙ^N_R)`

This module develops:
1. Projectivity of the Grassmannian scheme `Module.Grassmannian.toSpec k M n` over a field `k`
   for any finite-dimensional `k`-vector space `M`, and quasi-projectivity of immersions into
   quasi-projective `k`-schemes.
2. Coprime-degree twisted section maps `projSectionMap` on homogeneous localizations
   `Away (ProjHomog R N) (F₁ * F₂)` (`F₁ ∈ ProjHomog R N D`, `F₂ ∈ ProjHomog R N (D + 1)`),
   their overlap unit compatibility, and exact localization `IsLocalization.Away` along a linear
   ratio `(L * F₁^2) / (F₁ * F₂)`.
3. Uniform surjectivity of
   `A ⊗[R] ProjHomog R N (m + 1) → (A ⊗[R] Away (ProjHomog R N) (F₁ * F₂)) ⧸ N` for every
   length-`(m + 1)` affine Hilbert point `N`, via infinite-field subspace avoidance,
   homogeneous-localization base change, and Nakayama's lemma.

## Main declarations

- `TauCeti.AlgebraicGeometry.isProjective_grassmannian_toSpec`: projectivity of the Grassmannian
  over `Spec k` for a finite-dimensional vector space `M` over a field `k`.
- `TauCeti.AlgebraicGeometry.isQuasiProjective_comp_immersion_of_field`: permanence of
  quasi-projectivity under locally closed immersions over a field `k`.
- `TauCeti.AlgebraicGeometry.projSectionMap`: the `R`-linear twisted section map
  `ProjHomog R N r →ₗ[R] Away (ProjHomog R N) (F₁ * F₂)` for a coprime-degree pair `(F₁, F₂)`.
- `TauCeti.AlgebraicGeometry.isLocalization_away_projLinearRatio`: exact `IsLocalization.Away`
  identification of `Away (ProjHomog R N) ((F₁ * F₂) * L)` by inverting the linear ratio.
- `TauCeti.AlgebraicGeometry.exists_linearForm_unit_and_surj_over_infinite_subfield`:
  infinite-field linear-form avoidance and surjectivity on finite-dimensional quotients.
- `TauCeti.AlgebraicGeometry.awayBaseChangeEquiv`: graded base-change equivalence
  `S ⊗[R] Away (ProjHomog R N) F ≃ₐ[S] Away (ProjHomog S N) F'`.
- `TauCeti.AlgebraicGeometry.surjective_projSectionMap_quotient`: uniform global surjectivity of
  the twisted section map onto every length-`(m + 1)` affine Hilbert quotient.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct HomogeneousLocalization
open scoped ExteriorAlgebra Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

/-! ### 1. Grassmannian Projectivity and Immersion Permanence over a Field -/

section GrassmannianProjective

/-- Over a field `k`, the Grassmannian scheme of a finite-dimensional `k`-vector space `M` is
projective over `Spec k`, via the global Plücker closed immersion into `ℙ(⋀^n M)`. -/
theorem isProjective_grassmannian_toSpec {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module k M] [Module.Finite k M] (n : ℕ) :
    IsProjective (Module.Grassmannian.toSpec k M n) := by
  rw [isProjective_iff_exists_proj_symmetricAlgebra]
  have hfin : Module.Finite k (⋀[k]^n M) :=
    Module.Finite.of_basis ((Module.finBasis k M).exteriorPower n)
  exact ⟨⋀[k]^n M, inferInstance, inferInstance, hfin,
    Module.Grassmannian.projPluckerHom k M n,
    Module.Grassmannian.isClosedImmersion_projPluckerHom k M n,
    Module.Grassmannian.projPluckerHom_toSpec k M n⟩

/-- Over a field `k`, any immersion `g : Z ⟶ X` into a quasi-projective `k`-scheme `X` is
automatically quasi-compact (since `X` is Noetherian), so `g ≫ f` is quasi-projective. -/
theorem isQuasiProjective_comp_immersion_of_field {k : Type u} [Field k] {Z X : Scheme.{u}}
    (g : Z ⟶ X) (f : X ⟶ Spec (.of k)) [IsImmersion g] [IsQuasiProjective f] :
    IsQuasiProjective (g ≫ f) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace Z :=
    Topology.IsInducing.noetherianSpace g.isEmbedding.isInducing
  exact IsQuasiProjective.comp_immersion g f

end GrassmannianProjective

/-! ### 2. Coprime-Degree Section Maps on `Away 𝒜_R (F₁ * F₂)` -/

section CoprimeSectionMaps

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Abbreviation for the degree-`d` homogeneous polynomials in `N + 1` variables over `R`. -/
abbrev ProjHomog (R : Type u) [CommRing R] (N d : ℕ) :
    Submodule R (MvPolynomial (Fin (N + 1)) R) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R d

/-- The product of homogeneous polynomials of degrees `d₁` and `d₂` in `N + 1` variables over `R`
is homogeneous of degree `d₁ + d₂`. -/
lemma mul_mem_projHomog {R : Type u} [CommRing R] {N d₁ d₂ : ℕ}
    {P Q : MvPolynomial (Fin (N + 1)) R}
    (hP : P ∈ ProjHomog R N d₁) (hQ : Q ∈ ProjHomog R N d₂) :
    P * Q ∈ ProjHomog R N (d₁ + d₂) :=
  SetLike.mul_mem_graded hP hQ

/-- The `r`-th power of a degree-`d` homogeneous polynomial in `N + 1` variables over `R` is
homogeneous of degree `r * d`. -/
lemma pow_mem_projHomog {R : Type u} [CommRing R] {N d : ℕ}
    {P : MvPolynomial (Fin (N + 1)) R} (r : ℕ) (hP : P ∈ ProjHomog R N d) :
    P ^ r ∈ ProjHomog R N (r * d) := by
  simpa only [smul_eq_mul] using SetLike.pow_mem_graded r hP

/-- The product `F₁ * F₂` of homogeneous polynomials of degrees `D` and `D + 1` is homogeneous of
degree `2 * D + 1`. -/
lemma coprime_mul_deg {R : Type u} [CommRing R] {N D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    F₁ * F₂ ∈ ProjHomog R N (2 * D + 1) := by
  have h := mul_mem_projHomog hF₁ hF₂
  rwa [show D + (D + 1) = 2 * D + 1 by omega] at h

private lemma localization_mk_pow {A : Type*} [CommRing A] {S : Submonoid A}
    (a : A) (s : S) (k : ℕ) :
    (Localization.mk a s : Localization S) ^ k = Localization.mk (a ^ k) (s ^ k) := by
  induction k with
  | zero => simp [Localization.mk_one]
  | succ j ih =>
    rw [pow_succ, ih, Localization.mk_mul, pow_succ, pow_succ]

private lemma awayLift_mk_mul_left {A : Type*} [CommRing A] {f g : A}
    (hf : IsUnit (algebraMap A (Localization.Away (f * g)) f)) (P : A) (k : ℕ) :
    Localization.awayLift (algebraMap A (Localization.Away (f * g))) f hf
        (Localization.mk P (⟨f ^ k, k, rfl⟩ : Submonoid.powers f)) =
      Localization.mk (P * g ^ k) (⟨(f * g) ^ k, k, rfl⟩ : Submonoid.powers (f * g)) := by
  have hv : algebraMap A (Localization.Away (f * g)) f *
      Localization.mk g (⟨f * g, 1, pow_one _⟩ : Submonoid.powers (f * g)) = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  have h := Localization.awayLift_mk (algebraMap A (Localization.Away (f * g))) f P _ hv k
  rw [h, ← Localization.mk_one_eq_algebraMap, localization_mk_pow, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

private lemma awayLift_mk_mul_right {A : Type*} [CommRing A] {f g : A}
    (hg : IsUnit (algebraMap A (Localization.Away (f * g)) g)) (P : A) (k : ℕ) :
    Localization.awayLift (algebraMap A (Localization.Away (f * g))) g hg
        (Localization.mk P (⟨g ^ k, k, rfl⟩ : Submonoid.powers g)) =
      Localization.mk (P * f ^ k) (⟨(f * g) ^ k, k, rfl⟩ : Submonoid.powers (f * g)) := by
  have hv : algebraMap A (Localization.Away (f * g)) g *
      Localization.mk f (⟨f * g, 1, pow_one _⟩ : Submonoid.powers (f * g)) = 1 := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  have h := Localization.awayLift_mk (algebraMap A (Localization.Away (f * g))) g P _ hv k
  rw [h, ← Localization.mk_one_eq_algebraMap, localization_mk_pow, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp⟩

/-- For a coprime-degree pair `F₁ ∈ 𝒜_R D`, `F₂ ∈ 𝒜_R (D + 1)`, the `R`-linear twisted section map
`𝒜_R r →ₗ[R] Away 𝒜_R (F₁ * F₂)` sending `P` to `(P * F₁^(2*r)) / (F₁ * F₂)^r`. -/
noncomputable def projSectionMap (R : Type u) [CommRing R] (N r : ℕ) {D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    ProjHomog R N r →ₗ[R] Away (ProjHomog R N) (F₁ * F₂) where
  toFun P :=
    Away.mk (ProjHomog R N) (coprime_mul_deg hF₁ hF₂) r (P.1 * F₁ ^ (2 * r)) (by
      have h := mul_mem_projHomog P.2 (pow_mem_projHomog (2 * r) hF₁)
      have heq : r + 2 * r * D = r • (2 * D + 1) := by simp only [smul_eq_mul]; ring
      exact heq ▸ h)
  map_add' P Q := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, val_add, Submodule.coe_add, add_mul]
    exact (Localization.add_mk_self _ _ _).symm
  map_smul' c P := by
    apply HomogeneousLocalization.val_injective
    simp only [Away.val_mk, val_smul, Submodule.coe_smul, RingHom.id_apply, smul_mul_assoc]
    exact (Localization.smul_mk (S := Submonoid.powers (F₁ * F₂)) c (P.1 * F₁ ^ (2 * r)) _).symm

/-- Underlying localization fraction of `projSectionMap R N r hF₁ hF₂ P`, given by
`(P * F₁^(2 * r)) / (F₁ * F₂)^r`. -/
@[simp]
theorem val_projSectionMap {R : Type u} [CommRing R] {N r D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (P : ProjHomog R N r) :
    (projSectionMap R N r hF₁ hF₂ P).val =
      Localization.mk (P.1 * F₁ ^ (2 * r))
        (⟨(F₁ * F₂) ^ r, pow_mem (Submonoid.mem_powers _) r⟩ :
          Submonoid.powers (F₁ * F₂)) := by
  simp only [projSectionMap, LinearMap.coe_mk, AddHom.coe_mk, Away.val_mk]

/-- In degree `0`, `projSectionMap` sends `1` to `1` in `Away (ProjHomog R N) (F₁ * F₂)`. -/
theorem projSectionMap_one_zero {R : Type u} [CommRing R] {N D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    projSectionMap R N 0 hF₁ hF₂ ⟨1, SetLike.one_mem_graded (ProjHomog R N)⟩ = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [val_projSectionMap, val_one, Nat.mul_zero, pow_zero, mul_one]
  exact Localization.mk_one

/-- Multiplicativity of `projSectionMap` across homogeneous degrees `r` and `s`. -/
theorem projSectionMap_mul {R : Type u} [CommRing R] {N r s D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (P : ProjHomog R N r) (Q : ProjHomog R N s) :
    projSectionMap R N (r + s) hF₁ hF₂ ⟨P.1 * Q.1, mul_mem_projHomog P.2 Q.2⟩ =
      projSectionMap R N r hF₁ hF₂ P * projSectionMap R N s hF₁ hF₂ Q := by
  apply HomogeneousLocalization.val_injective
  simp only [val_projSectionMap, val_mul, Localization.mk_mul]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, ← pow_add, mul_add]
  ring

/-- For the degree-`(0, 1)` pair `(1, L)`, `projSectionMap R N r` sends `P` to the fraction
`P / (1 * L)^r` in `Away (ProjHomog R N) (1 * L)`. -/
theorem projSectionMap_one_L_apply {R : Type u} [CommRing R] {N r : ℕ}
    {L : MvPolynomial (Fin (N + 1)) R} (hL : L ∈ ProjHomog R N 1) (P : ProjHomog R N r) :
    (projSectionMap R N r (D := 0) (SetLike.one_mem_graded (ProjHomog R N)) hL P).val =
      Localization.mk P.1
        (⟨(1 * L) ^ r, pow_mem (Submonoid.mem_powers _) r⟩ :
          Submonoid.powers (1 * L)) := by
  simp only [val_projSectionMap, one_pow, mul_one]

/-- The fundamental unit `a = F₁^(2D+1) / (F₁*F₂)^D` in `Away 𝒜_R (F₁ * F₂)`. -/
noncomputable def projDiagUnitA {R : Type u} [CommRing R] {N D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    Away (ProjHomog R N) (F₁ * F₂) :=
  Away.mk (ProjHomog R N) (coprime_mul_deg hF₁ hF₂) D (F₁ ^ (2 * D + 1)) (by
    have h := pow_mem_projHomog (2 * D + 1) hF₁
    have heq : (2 * D + 1) * D = D • (2 * D + 1) := by simp only [smul_eq_mul]; ring
    exact heq ▸ h)

/-- The explicit inverse `b = F₂^(2D+1) / (F₁*F₂)^(D+1)` of `projDiagUnitA` in
`Away 𝒜_R (F₁ * F₂)`. -/
noncomputable def projDiagUnitB {R : Type u} [CommRing R] {N D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    Away (ProjHomog R N) (F₁ * F₂) :=
  Away.mk (ProjHomog R N) (coprime_mul_deg hF₁ hF₂) (D + 1) (F₂ ^ (2 * D + 1)) (by
    have h := pow_mem_projHomog (2 * D + 1) hF₂
    have heq : (2 * D + 1) * (D + 1) = (D + 1) • (2 * D + 1) := by simp only [smul_eq_mul]; ring
    exact heq ▸ h)

/-- The product `projDiagUnitA hF₁ hF₂ * projDiagUnitB hF₁ hF₂` equals `1` in
`Away (ProjHomog R N) (F₁ * F₂)`. -/
theorem projDiagUnitA_mul_B {R : Type u} [CommRing R] {N D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    projDiagUnitA hF₁ hF₂ * projDiagUnitB hF₁ hF₂ = 1 := by
  apply HomogeneousLocalization.val_injective
  simp only [projDiagUnitA, projDiagUnitB, val_mul, Away.val_mk, val_one, Localization.mk_mul,
    ← Localization.mk_one]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, ← pow_add, ← mul_pow]
  rw [show D + (D + 1) = 2 * D + 1 by omega]

/-- `projDiagUnitA hF₁ hF₂` is a unit in `Away (ProjHomog R N) (F₁ * F₂)`. -/
theorem isUnit_projDiagUnitA {R : Type u} [CommRing R] {N D : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1)) :
    IsUnit (projDiagUnitA hF₁ hF₂) :=
  isUnit_iff_exists_inv.mpr ⟨projDiagUnitB hF₁ hF₂, projDiagUnitA_mul_B hF₁ hF₂⟩

/-- In degree `t * (2 * D + 1)`, `projSectionMap` differs from `Away.mk` at denominator power `t`
by multiplication with `(projDiagUnitA hF₁ hF₂) ^ (2 * t)`. -/
theorem projSectionMap_mul_pow_eq {R : Type u} [CommRing R] {N D t : ℕ}
    {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (P : ProjHomog R N (t * (2 * D + 1))) :
    projSectionMap R N (t * (2 * D + 1)) hF₁ hF₂ P =
      Away.mk (ProjHomog R N) (coprime_mul_deg hF₁ hF₂) t P.1 (by
        simpa only [smul_eq_mul] using P.2) * (projDiagUnitA hF₁ hF₂) ^ (2 * t) := by
  apply HomogeneousLocalization.val_injective
  simp only [val_projSectionMap, val_mul, val_pow, Away.val_mk, projDiagUnitA]
  rw [localization_mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow,
    ← pow_mul, ← pow_add]
  have he1 : 2 * (t * (2 * D + 1)) = (2 * D + 1) * (2 * t) := by ring
  have he2 : t + D * (2 * t) = t * (2 * D + 1) := by ring
  rw [he1, he2]

/-- Overlap unit `w = (G₁ * F₂)^2 / (F₁ * F₂ * G₁ * G₂)` on `Away 𝒜_R ((F₁ * F₂) * (G₁ * G₂))`. -/
noncomputable def projOverlapUnit {R : Type u} [CommRing R] {N D₁ D₂ : ℕ}
    {F₁ F₂ G₁ G₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D₁) (hF₂ : F₂ ∈ ProjHomog R N (D₁ + 1))
    (hG₁ : G₁ ∈ ProjHomog R N D₂) (hG₂ : G₂ ∈ ProjHomog R N (D₂ + 1)) :
    Away (ProjHomog R N) ((F₁ * F₂) * (G₁ * G₂)) :=
  Away.mk (ProjHomog R N)
    (mul_mem_projHomog (coprime_mul_deg hF₁ hF₂) (coprime_mul_deg hG₁ hG₂))
    1 ((G₁ * F₂) ^ 2) (by
      have h := pow_mem_projHomog 2 (mul_mem_projHomog hG₁ hF₂)
      have heq : 2 * (D₂ + (D₁ + 1)) = 1 • (2 * D₁ + 1 + (2 * D₂ + 1)) := by
        simp only [one_smul]; omega
      exact heq ▸ h)

/-- The overlap transition element `projOverlapUnit hF₁ hF₂ hG₁ hG₂` is a unit in
`Away (ProjHomog R N) ((F₁ * F₂) * (G₁ * G₂))`. -/
theorem isUnit_projOverlapUnit {R : Type u} [CommRing R] {N D₁ D₂ : ℕ}
    {F₁ F₂ G₁ G₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D₁) (hF₂ : F₂ ∈ ProjHomog R N (D₁ + 1))
    (hG₁ : G₁ ∈ ProjHomog R N D₂) (hG₂ : G₂ ∈ ProjHomog R N (D₂ + 1)) :
    IsUnit (projOverlapUnit hF₁ hF₂ hG₁ hG₂) := by
  let invW : Away (ProjHomog R N) ((F₁ * F₂) * (G₁ * G₂)) :=
    Away.mk (ProjHomog R N)
      (mul_mem_projHomog (coprime_mul_deg hF₁ hF₂) (coprime_mul_deg hG₁ hG₂))
      1 ((F₁ * G₂) ^ 2) (by
        have h := pow_mem_projHomog 2 (mul_mem_projHomog hF₁ hG₂)
        have heq : 2 * (D₁ + (D₂ + 1)) = 1 • (2 * D₁ + 1 + (2 * D₂ + 1)) := by
          simp only [one_smul]; omega
        exact heq ▸ h)
  refine isUnit_iff_exists_inv.mpr ⟨invW, ?_⟩
  apply HomogeneousLocalization.val_injective
  simp only [projOverlapUnit, invW, val_mul, Away.val_mk, val_one, Localization.mk_mul,
    ← Localization.mk_one]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, pow_one]
  ring

/-- On the common localization `Away (ProjHomog R N) ((F₁ * F₂) * (G₁ * G₂))`, multiplying the
image of `projSectionMap` for `(F₁, F₂)` in degree `r` by `projOverlapUnit ^ r` yields the image
of `projSectionMap` for `(G₁, G₂)`. -/
theorem projOverlapUnit_pow_mul_awayMap {R : Type u} [CommRing R] {N r D₁ D₂ : ℕ}
    {F₁ F₂ G₁ G₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D₁) (hF₂ : F₂ ∈ ProjHomog R N (D₁ + 1))
    (hG₁ : G₁ ∈ ProjHomog R N D₂) (hG₂ : G₂ ∈ ProjHomog R N (D₂ + 1))
    (P : ProjHomog R N r) :
    (projOverlapUnit hF₁ hF₂ hG₁ hG₂) ^ r *
        awayMap (ProjHomog R N) (coprime_mul_deg hG₁ hG₂) rfl
          (projSectionMap R N r hF₁ hF₂ P) =
      awayMap (ProjHomog R N) (coprime_mul_deg hF₁ hF₂) (mul_comm _ _)
        (projSectionMap R N r hG₁ hG₂ P) := by
  apply HomogeneousLocalization.val_injective
  simp only [val_mul, val_pow, val_awayMap, val_projSectionMap, projOverlapUnit, Away.val_mk]
  rw [localization_mk_pow, awayLift_mk_mul_left, awayLift_mk_mul_right, Localization.mk_mul,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one,
    mul_pow, ← pow_mul]
  ring

/-- For `F₁ ∈ 𝒜_R D`, `F₂ ∈ 𝒜_R (D + 1)`, and any linear form `L ∈ 𝒜_R 1`, the homogeneous
localization `Away 𝒜_R ((F₁ * F₂) * L)` is the localization of `Away 𝒜_R (F₁ * F₂)` away from
the single element `projSectionMap R N 1 hF₁ hF₂ ⟨L, hL⟩ = (L * F₁^2) / (F₁ * F₂)`. -/
theorem isLocalization_away_projLinearRatio {R : Type u} [CommRing R] {N D : ℕ}
    {F₁ F₂ L : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (hL : L ∈ ProjHomog R N 1) :
    let φ : Away (ProjHomog R N) (F₁ * F₂) →+* Away (ProjHomog R N) ((F₁ * F₂) * L) :=
      awayMap (ProjHomog R N) hL rfl
    @IsLocalization.Away (Away (ProjHomog R N) (F₁ * F₂)) _
      (projSectionMap R N 1 hF₁ hF₂ ⟨L, hL⟩)
      (Away (ProjHomog R N) ((F₁ * F₂) * L)) _ φ.toAlgebra := by
  intro φ
  let _ : Algebra (Away (ProjHomog R N) (F₁ * F₂)) (Away (ProjHomog R N) ((F₁ * F₂) * L)) :=
    φ.toAlgebra
  let u := projSectionMap R N 1 hF₁ hF₂ ⟨L, hL⟩
  have hdeg : (F₁ * F₂) * L ∈ ProjHomog R N (2 * D + 2) := by
    have h := mul_mem_projHomog (coprime_mul_deg hF₁ hF₂) hL
    rwa [show 2 * D + 1 + 1 = 2 * D + 2 by omega] at h
  have hphi_u : IsUnit (φ u) := by
    let v : Away (ProjHomog R N) ((F₁ * F₂) * L) :=
      Away.mk (ProjHomog R N) hdeg 1 (F₂ ^ 2) (by
        have h := pow_mem_projHomog 2 hF₂
        have heq : 2 * (D + 1) = 1 • (2 * D + 2) := by simp only [one_smul]; omega
        exact heq ▸ h)
    refine isUnit_iff_exists_inv.mpr ⟨v, ?_⟩
    apply HomogeneousLocalization.val_injective
    simp only [φ, u, v, val_mul, val_awayMap, val_projSectionMap, Away.val_mk, val_one,
      ← Localization.mk_one]
    rw [awayLift_mk_mul_left, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, pow_one]
    ring
  refine IsLocalization.Away.mk u hphi_u ?_ ?_
  · intro z
    obtain ⟨k, P, hP, rfl⟩ := Away.mk_surjective (ProjHomog R N) hdeg z
    let y : Away (ProjHomog R N) (F₁ * F₂) :=
      Away.mk (ProjHomog R N) (coprime_mul_deg hF₁ hF₂) (2 * k) (P * F₁ ^ (2 * k)) (by
        have h := mul_mem_projHomog hP (pow_mem_projHomog (2 * k) hF₁)
        have heq : k • (2 * D + 2) + 2 * k * D = (2 * k) • (2 * D + 1) := by
          simp only [smul_eq_mul]; ring
        exact heq ▸ h)
    refine ⟨k, y, ?_⟩
    change Away.mk (ProjHomog R N) hdeg k P hP * φ u ^ k = φ y
    apply HomogeneousLocalization.val_injective
    simp only [φ, u, y, val_mul, val_pow, val_awayMap, val_projSectionMap, Away.val_mk]
    rw [awayLift_mk_mul_left, awayLift_mk_mul_left, localization_mk_pow, Localization.mk_mul,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one,
      Nat.mul_one, mul_pow, ← pow_mul]
    ring
  · intro x₁ x₂ hx
    obtain ⟨k₁, P₁, hP₁, rfl⟩ := Away.mk_surjective (ProjHomog R N) (coprime_mul_deg hF₁ hF₂) x₁
    obtain ⟨k₂, P₂, hP₂, rfl⟩ := Away.mk_surjective (ProjHomog R N) (coprime_mul_deg hF₁ hF₂) x₂
    have hv := congrArg HomogeneousLocalization.val hx
    change (φ _).val = (φ _).val at hv
    simp only [φ, val_awayMap, Away.val_mk] at hv
    rw [awayLift_mk_mul_left, awayLift_mk_mul_left, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists] at hv
    obtain ⟨⟨_, ⟨r, rfl⟩⟩, hr⟩ := hv
    let e := r + k₁ + k₂
    refine ⟨e, ?_⟩
    apply HomogeneousLocalization.val_injective
    simp only [u, val_mul, val_pow, val_projSectionMap, Away.val_mk]
    rw [localization_mk_pow, Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    refine ⟨⟨(F₁ * F₂) ^ r, ⟨r, rfl⟩⟩, ?_⟩
    simp only [Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_one, Nat.mul_one] at hr ⊢
    have hpowL : L ^ e = L ^ r * L ^ k₁ * L ^ k₂ := by simp only [e, pow_add]
    have hr2 := congrArg (fun z ↦ (F₁ ^ 2) ^ e * (F₁ * F₂) ^ e * z) hr
    have hL1 : (F₁ ^ 2) ^ e * (F₁ * F₂) ^ e *
          (((F₁ * F₂) * L) ^ r * (((F₁ * F₂) * L) ^ k₂ * (P₁ * L ^ k₁))) =
        (F₁ * F₂) ^ r * ((F₁ * F₂) ^ k₂ * (F₁ * F₂) ^ e * (P₁ * (L * F₁ ^ 2) ^ e)) := by
      simp only [mul_pow, hpowL]; ring
    have hL2 : (F₁ ^ 2) ^ e * (F₁ * F₂) ^ e *
          (((F₁ * F₂) * L) ^ r * (((F₁ * F₂) * L) ^ k₁ * (P₂ * L ^ k₂))) =
        (F₁ * F₂) ^ r * ((F₁ * F₂) ^ k₁ * (F₁ * F₂) ^ e * (P₂ * (L * F₁ ^ 2) ^ e)) := by
      simp only [mul_pow, hpowL]; ring
    rw [hL1, hL2] at hr2
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hr2

end CoprimeSectionMaps

/-! ### 3. Surjectivity of `projSectionMap` on Finite Length-`(m + 1)` Quotients -/

section Surjectivity

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Over an infinite field `K`, a finite collection of proper `K`-subspaces cannot cover `M`. -/
lemma exists_notMem_finset_submodules {K M : Type*} [Field K] [Infinite K]
    [AddCommGroup M] [Module K M] {ι : Type*} (s : Finset ι) (W : ι → Submodule K M)
    (hW : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ v : M, ∀ i ∈ s, v ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a t ha ih =>
    obtain ⟨u, hu⟩ := ih fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)
    by_cases hua : u ∉ W a
    · refine ⟨u, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hit
      · exact hua
      · exact hu i hit
    · push Not at hua
      have hw_ex : ∃ w : M, w ∉ W a := by
        by_contra hall; push Not at hall
        exact hW a (Finset.mem_insert_self _ _) (eq_top_iff.2 fun x _ ↦ hall x)
      obtain ⟨w, hw⟩ := hw_ex
      let badVal (i : ι) : K :=
        if h : ∃ c : K, u + c • w ∈ W i then h.choose else 0
      let bad : Finset K := insert 0 (t.image badVal)
      obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
      refine ⟨u + c • w, fun i hi hmem ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hit
      · have hcw : c • w ∈ W i := by
          have := (W i).sub_mem hmem hua
          rwa [add_sub_cancel_left] at this
        have hc0 : c = 0 := by
          by_contra hne
          have := (W i).smul_mem c⁻¹ hcw
          rw [inv_smul_smul₀ hne] at this
          exact hw this
        exact hc (Finset.mem_insert.mpr (Or.inl hc0))
      · have hex : ∃ c' : K, u + c' • w ∈ W i := ⟨c, hmem⟩
        have hbad_eq : badVal i = hex.choose := by simp [badVal, hex]
        have hmem' : u + badVal i • w ∈ W i := hbad_eq ▸ hex.choose_spec
        have hceq : c = badVal i := by
          by_contra hne
          have hsub : (c - badVal i) • w ∈ W i := by
            rw [sub_smul]
            have := (W i).sub_mem hmem hmem'
            rwa [add_sub_add_left_eq_sub] at this
          have hw_i : w ∈ W i := by
            have := (W i).smul_mem (c - badVal i)⁻¹ hsub
            rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at this
          have hu_i : u ∈ W i := by
            have := (W i).sub_mem hmem ((W i).smul_mem c hw_i)
            rwa [add_sub_cancel_right] at this
          exact hu i hit hu_i
        exact hc (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hit, hceq.symm⟩))

/-- Every degree-`r + 1` homogeneous polynomial is a linear combination of `X i * H` with `H` of
degree `r`. -/
private lemma projHomog_succ_eq_span {R : Type u} [CommRing R] {N r : ℕ} :
    Submodule.span R
      {P : ProjHomog R N (r + 1) |
        ∃ (i : Fin (N + 1)) (H : ProjHomog R N r), P.1 = MvPolynomial.X i * H.1} = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro ⟨P, hP⟩ _
  have hmem : ∀ (s : Fin (N + 1) →₀ ℕ) (hs : s.degree = r + 1) (c : R),
      (⟨MvPolynomial.monomial s c, by
        rw [ProjHomog, MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_monomial c hs⟩ :
          ProjHomog R N (r + 1)) ∈
        Submodule.span R
          {Q : ProjHomog R N (r + 1) |
            ∃ (i : Fin (N + 1)) (H : ProjHomog R N r), Q.1 = MvPolynomial.X i * H.1} := by
    intro s hs c
    have hex : ∃ i : Fin (N + 1), 0 < s i := by
      by_contra h; push Not at h
      have hs0 : s = 0 := Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (h i)
      rw [hs0, Finsupp.degree_eq_weight_one, map_zero] at hs; omega
    obtain ⟨i, hi⟩ := hex
    let s' : Fin (N + 1) →₀ ℕ := s - Finsupp.single i 1
    have hs_eq : Finsupp.single i 1 + s' = s := by
      ext j
      by_cases hji : j = i
      · subst hji; simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji,
          zero_add, Nat.sub_zero]
    have hs'_deg : s'.degree = r := by
      have := congrArg Finsupp.degree hs_eq
      rw [Finsupp.degree_eq_weight_one, map_add, Finsupp.weight_apply, Finsupp.sum_single_index
        (by simp)] at this
      simp only [smul_eq_mul, mul_one, ← Finsupp.degree_eq_weight_one, hs] at this
      omega
    let H : ProjHomog R N r :=
      ⟨MvPolynomial.monomial s' c, by
        rw [ProjHomog, MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_monomial c hs'_deg⟩
    refine Submodule.subset_span ⟨i, H, ?_⟩
    change MvPolynomial.monomial s c = MvPolynomial.X i * MvPolynomial.monomial s' c
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hs_eq]
  have hdeg_of_mem : ∀ s ∈ P.support, s.degree = r + 1 := fun s hs ↦ by
    have hhom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hP
    have hnz : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    rw [Finsupp.degree_eq_weight_one]
    exact hhom hnz
  have hP_eq : (⟨P, hP⟩ : ProjHomog R N (r + 1)) =
      ∑ s ∈ P.support.attach, ⟨MvPolynomial.monomial s.1 (P.coeff s.1), by
        rw [ProjHomog, MvPolynomial.mem_homogeneousSubmodule]
        exact MvPolynomial.isHomogeneous_monomial (P.coeff s.1) (hdeg_of_mem s.1 s.2)⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa only [Finset.sum_attach P.support (fun s ↦ MvPolynomial.monomial s (P.coeff s))] using
      P.as_sum
  rw [hP_eq]
  refine Submodule.sum_mem _ fun s _ ↦ hmem s.1 (hdeg_of_mem s.1 s.2) (P.coeff s.1)

/-- Key field-level linear-form avoidance and surjectivity theorem:
given an infinite field `K`, a field extension `E / K`, a coprime-degree pair `(F₁, F₂)` over `K`,
and a finite-dimensional `E`-algebra `Q` of dimension `m + 1` receiving a surjective `E`-algebra
map `π : E ⊗[K] Away 𝒜_K (F₁ * F₂) →ₐ[E] Q`, there exists a linear form `L ∈ 𝒜_K 1` (with
coefficients in `K`) such that:
1. `u := π (1 ⊗ₜ projSectionMap K N 1 hF₁ hF₂ L)` is a unit in `Q`;
2. the `E`-linear map `E ⊗[K] 𝒜_K m →ₗ[E] Q` induced by `projSectionMap K N m hF₁ hF₂` is
   surjective (and consequently so is `E ⊗[K] 𝒜_K (m + 1) →ₗ[E] Q`). -/
theorem exists_linearForm_unit_and_surj_over_infinite_subfield
    {K E Q : Type u} [Field K] [Infinite K] [Field E] [Algebra K E]
    [CommRing Q] [Algebra K Q] [Algebra E Q] [IsScalarTower K E Q]
    {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) K}
    (hF₁ : F₁ ∈ ProjHomog K N D) (hF₂ : F₂ ∈ ProjHomog K N (D + 1))
    (π : E ⊗[K] Away (ProjHomog K N) (F₁ * F₂) →ₐ[E] Q) (hπ : Function.Surjective π)
    (hdim : Module.finrank E Q = m + 1) :
    ∃ L : ProjHomog K N 1,
      IsUnit (π (1 ⊗ₜ[K] projSectionMap K N 1 hF₁ hF₂ L)) ∧
      Function.Surjective
        (π.toLinearMap ∘ₗ LinearMap.baseChange E (projSectionMap K N m hF₁ hF₂)) ∧
      Function.Surjective
        (π.toLinearMap ∘ₗ LinearMap.baseChange E (projSectionMap K N (m + 1) hF₁ hF₂)) := by
  classical
  have hfinQ : Module.Finite E Q := Module.finite_of_finrank_pos (by omega)
  have : IsArtinianRing Q := isArtinian_of_tower E inferInstance
  have : Finite (PrimeSpectrum Q) := by
    have : Algebra.QuasiFinite E Q := inferInstance
    exact Algebra.QuasiFinite.finite_primeSpectrum (R := E) (S := Q)
  let _ : Fintype (PrimeSpectrum Q) := Fintype.ofFinite (PrimeSpectrum Q)
  let toQ : Away (ProjHomog K N) (F₁ * F₂) →ₐ[K] Q :=
    (π.restrictScalars K).comp Algebra.TensorProduct.includeRight
  let ψ (r : ℕ) : ProjHomog K N r →ₗ[K] Q := toQ.toLinearMap ∘ₗ projSectionMap K N r hF₁ hF₂
  have hψ_mul : ∀ {r s : ℕ} (P : ProjHomog K N r) (P' : ProjHomog K N s),
      ψ (r + s) ⟨P.1 * P'.1, mul_mem_projHomog P.2 P'.2⟩ = ψ r P * ψ s P' := by
    intro r s P P'
    change toQ (projSectionMap K N (r + s) hF₁ hF₂ _) =
      toQ (projSectionMap K N r hF₁ hF₂ P) * toQ (projSectionMap K N s hF₁ hF₂ P')
    rw [projSectionMap_mul, map_mul]
  have ha2 : projSectionMap K N (2 * D + 1) hF₁ hF₂ ⟨F₁ * F₂, coprime_mul_deg hF₁ hF₂⟩ =
      (projDiagUnitA hF₁ hF₂) ^ 2 := by
    apply HomogeneousLocalization.val_injective
    simp only [val_projSectionMap, val_pow, projDiagUnitA, Away.val_mk]
    rw [localization_mk_pow, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, ← pow_mul]
    have he1 : 2 * (2 * D + 1) = (2 * D + 1) * 2 := mul_comm _ _
    have he2 : D * 2 + 1 = 2 * D + 1 := by ring
    rw [he1, ← he2, pow_succ]
    ring
  -- Step 1: For each prime `𝔭` of `Q`, `{ L ∈ 𝒜_K 1 | ψ 1 L ∈ 𝔭 }` is a proper `K`-subspace.
  let W (𝔭 : PrimeSpectrum Q) : Submodule K (ProjHomog K N 1) :=
    (𝔭.asIdeal.restrictScalars K).comap (ψ 1)
  have hW_ne_top : ∀ 𝔭 : PrimeSpectrum Q, W 𝔭 ≠ ⊤ := by
    intro 𝔭 htop
    have hX : ∀ i : Fin (N + 1),
        ψ 1 ⟨MvPolynomial.X i, by
          rw [ProjHomog, MvPolynomial.mem_homogeneousSubmodule]
          exact MvPolynomial.isHomogeneous_X K i⟩ ∈ 𝔭.asIdeal := fun i ↦ by
      have : (⟨MvPolynomial.X i, by
          rw [ProjHomog, MvPolynomial.mem_homogeneousSubmodule]
          exact MvPolynomial.isHomogeneous_X K i⟩ : ProjHomog K N 1) ∈ W 𝔭 := by
        rw [htop]; trivial
      exact this
    have hall : ∀ (r : ℕ), 0 < r → ∀ P : ProjHomog K N r, ψ r P ∈ 𝔭.asIdeal := by
      intro r hr
      induction r with
      | zero => omega
      | succ k ih =>
        intro P
        have hPmem : P ∈ Submodule.span K
            {Q' : ProjHomog K N (k + 1) |
              ∃ (i : Fin (N + 1)) (H : ProjHomog K N k), Q'.1 = MvPolynomial.X i * H.1} := by
          rw [projHomog_succ_eq_span]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hPmem
        · rintro Q' ⟨i, H, hQ'⟩
          let Xi : ProjHomog K N 1 := ⟨MvPolynomial.X i, by
            rw [ProjHomog, MvPolynomial.mem_homogeneousSubmodule]
            exact MvPolynomial.isHomogeneous_X K i⟩
          have hQ'_eq : Q' = ⟨H.1 * Xi.1, mul_mem_projHomog H.2 Xi.2⟩ :=
            Subtype.ext (hQ'.trans (mul_comm _ _))
          rw [hQ'_eq, hψ_mul]
          exact Ideal.mul_mem_left _ _ (hX i)
        · simp [map_zero]
        · intro x y _ _ hx hy; rw [map_add]; exact 𝔭.asIdeal.add_mem hx hy
        · intro c x _ hx; rw [map_smul]; exact (𝔭.asIdeal.restrictScalars K).smul_mem c hx
    have hF_in : ψ (2 * D + 1) ⟨F₁ * F₂, coprime_mul_deg hF₁ hF₂⟩ ∈ 𝔭.asIdeal :=
      hall (2 * D + 1) (by omega) ⟨F₁ * F₂, coprime_mul_deg hF₁ hF₂⟩
    have hu_in : toQ (projDiagUnitA hF₁ hF₂) ^ 2 ∈ 𝔭.asIdeal := by
      have : ψ (2 * D + 1) ⟨F₁ * F₂, coprime_mul_deg hF₁ hF₂⟩ =
          toQ (projDiagUnitA hF₁ hF₂) ^ 2 := by
        change toQ (projSectionMap K N (2 * D + 1) hF₁ hF₂ _) = _
        rw [ha2, map_pow]
      rwa [← this]
    have h1_in : (1 : Q) ∈ 𝔭.asIdeal := by
      have hu := ((isUnit_projDiagUnitA hF₁ hF₂).pow 2).map toQ.toRingHom
      rw [map_pow] at hu
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      rw [← hv]
      exact Ideal.mul_mem_right v _ hu_in
    exact 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_in isUnit_one)
  -- Step 2: Pick `L ∈ 𝒜_K 1` avoiding every `W 𝔭`, so `u = ψ 1 L` is a unit in `Q`.
  obtain ⟨L, hL⟩ := exists_notMem_finset_submodules (Finset.univ : Finset (PrimeSpectrum Q)) W
    (fun 𝔭 _ ↦ hW_ne_top 𝔭)
  have hu_unit : IsUnit (ψ 1 L) := by
    by_contra hnu
    obtain ⟨𝔪, h𝔪_max, h𝔪_mem⟩ := Ideal.exists_le_maximal (Ideal.span {ψ 1 L})
      (Ideal.span_singleton_ne_top hnu)
    exact hL ⟨𝔪, h𝔪_max.isPrime⟩ (Finset.mem_univ _) (h𝔪_mem (Ideal.subset_span rfl))
  obtain ⟨u, hu_eq⟩ := hu_unit
  -- Step 3: Build the filtration `V r = range (u^{-r} • (π ∘ lTensor E (projSectionMap r)))`.
  let φ (r : ℕ) : E ⊗[K] ProjHomog K N r →ₗ[E] Q :=
    π.toLinearMap ∘ₗ LinearMap.baseChange E (projSectionMap K N r hF₁ hF₂)
  let vMap (r : ℕ) : E ⊗[K] ProjHomog K N r →ₗ[E] Q :=
    (LinearMap.mulLeft E ((u⁻¹ : Qˣ) ^ r : Q)) ∘ₗ φ r
  let V (r : ℕ) : Submodule E Q := LinearMap.range (vMap r)
  have hvMap_tmul : ∀ (r : ℕ) (e : E) (P : ProjHomog K N r),
      vMap r (e ⊗ₜ[K] P) = e • (((u⁻¹ : Qˣ) ^ r : Q) * ψ r P) := fun r e P ↦ by
    simp only [vMap, φ, LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply]
    have hpe : π (e ⊗ₜ[K] projSectionMap K N r hF₁ hF₂ P) = e • ψ r P := by
      have : e ⊗ₜ[K] projSectionMap K N r hF₁ hF₂ P =
          e • ((1 : E) ⊗ₜ[K] projSectionMap K N r hF₁ hF₂ P) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, map_smul]; rfl
    rw [hpe, mul_smul_comm]
  have h1_V0 : (1 : Q) ∈ V 0 := by
    refine ⟨(1 : E) ⊗ₜ[K] ⟨1, SetLike.one_mem_graded (ProjHomog K N)⟩, ?_⟩
    rw [hvMap_tmul]
    simp only [pow_zero, one_mul, one_smul]
    change toQ (projSectionMap K N 0 hF₁ hF₂ ⟨1, SetLike.one_mem_graded (ProjHomog K N)⟩) = 1
    rw [projSectionMap_one_zero, map_one]
  have hV_mono : ∀ r : ℕ, V r ≤ V (r + 1) := by
    rintro r _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul e P =>
      refine ⟨e ⊗ₜ[K] ⟨P.1 * L.1, mul_mem_projHomog P.2 L.2⟩, ?_⟩
      rw [hvMap_tmul, hvMap_tmul, hψ_mul, ← hu_eq]
      congr 1
      simp only [pow_succ]
      calc ((u⁻¹ : Qˣ) : Q) ^ r * ((u⁻¹ : Qˣ) : Q) * (ψ r P * (u : Q))
          = ((u⁻¹ : Qˣ) : Q) ^ r * ψ r P * (((u⁻¹ : Qˣ) : Q) * (u : Q)) := by ring
        _ = ((u⁻¹ : Qˣ) : Q) ^ r * ψ r P := by rw [Units.inv_mul, mul_one]
    | add x y hx hy =>
      rw [map_add]; exact (V (r + 1)).add_mem hx hy
  have hV_step : ∀ {r : ℕ}, V (r + 1) ≤ V r → ∀ k : ℕ, V (r + k) ≤ V r := by
    intro r hle k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add]; exact (V r).add_mem hx hy
      | tmul e P =>
        have hPmem : P ∈ Submodule.span K
            {Q' : ProjHomog K N (r + k + 1) |
              ∃ (i : Fin (N + 1)) (H : ProjHomog K N (r + k)), Q'.1 = MvPolynomial.X i * H.1} := by
          rw [projHomog_succ_eq_span]; trivial
        have hgen : ∀ P' : ProjHomog K N (r + k + 1),
            P' ∈ Submodule.span K
              {Q' : ProjHomog K N (r + k + 1) |
                ∃ (i : Fin (N + 1)) (H : ProjHomog K N (r + k)),
                  Q'.1 = MvPolynomial.X i * H.1} →
              vMap (r + k + 1) (e ⊗ₜ[K] P') ∈ V r := by
          intro P' hP'
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hP'
          · rintro Q' ⟨i, H, hQ'⟩
            have hH : vMap (r + k) ((1 : E) ⊗ₜ[K] H) ∈ V r := ih ⟨(1 : E) ⊗ₜ[K] H, rfl⟩
            obtain ⟨w, hw⟩ := hH
            let Xi : ProjHomog K N 1 := ⟨MvPolynomial.X i, by
              rw [ProjHomog, MvPolynomial.mem_homogeneousSubmodule]
              exact MvPolynomial.isHomogeneous_X K i⟩
            have hQ'_eq : Q' = ⟨H.1 * Xi.1, mul_mem_projHomog H.2 Xi.2⟩ :=
              Subtype.ext (hQ'.trans (mul_comm _ _))
            have hsplit : vMap (r + k + 1) (e ⊗ₜ[K] Q') =
                e • (((u⁻¹ : Qˣ) : Q) * ψ 1 Xi * vMap (r + k) ((1 : E) ⊗ₜ[K] H)) := by
              rw [hQ'_eq, hvMap_tmul, hvMap_tmul, one_smul, hψ_mul]
              congr 1
              simp only [pow_succ]
              ring
            rw [hsplit, ← hw]
            refine (V r).smul_mem e ?_
            clear hw
            induction w using TensorProduct.inductionOn with
            | add x y hx hy => rw [map_add, mul_add]; exact (V r).add_mem hx hy
            | tmul e' G =>
              refine hle ⟨e' ⊗ₜ[K] ⟨G.1 * Xi.1, mul_mem_projHomog G.2 Xi.2⟩, ?_⟩
              rw [hvMap_tmul, hvMap_tmul, hψ_mul, mul_smul_comm]
              congr 1
              simp only [pow_succ]
              ring
          · simp [TensorProduct.tmul_zero, map_zero]
          · intro x y _ _ hx hy
            rw [TensorProduct.tmul_add, map_add]; exact (V r).add_mem hx hy
          · intro c x _ hx
            rw [← TensorProduct.smul_tmul,
              show c • e = algebraMap K E c • e by rw [Algebra.smul_def, smul_eq_mul],
              ← TensorProduct.smul_tmul', map_smul]
            exact (V r).smul_mem _ hx
        exact hgen P hPmem
  -- Step 4: `⨆ r, V r = ⊤` via the unit `c = vMap (2*D+1) (1 ⊗ₜ (F₁*F₂))`.
  let Vsup : Submodule E Q := ⨆ r : ℕ, V r
  have hV_mul : ∀ {r s : ℕ} {x y : Q}, x ∈ V r → y ∈ V s → x * y ∈ V (r + s) := by
    rintro r s _ _ ⟨zx, rfl⟩ ⟨zy, rfl⟩
    induction zx using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, add_mul]; exact (V (r + s)).add_mem ha hb
    | tmul e₁ P₁ =>
      induction zy using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, mul_add]; exact (V (r + s)).add_mem ha hb
      | tmul e₂ P₂ =>
        refine ⟨(e₁ * e₂) ⊗ₜ[K] ⟨P₁.1 * P₂.1, mul_mem_projHomog P₁.2 P₂.2⟩, ?_⟩
        rw [hvMap_tmul, hvMap_tmul, hvMap_tmul, hψ_mul, smul_mul_smul_comm]
        congr 1
        simp only [pow_add]
        ring
  have hVsup_mul : ∀ {x y : Q}, x ∈ Vsup → y ∈ Vsup → x * y ∈ Vsup := by
    intro x y hx hy
    have hchain : Directed (· ≤ ·) V := fun i j ↦ ⟨max i j, by
      have hmono : Monotone V := monotone_nat_of_le_succ hV_mono
      exact ⟨hmono (le_max_left i j), hmono (le_max_right i j)⟩⟩
    obtain ⟨r, hr⟩ := (Submodule.mem_iSup_of_directed V hchain).mp hx
    obtain ⟨s, hs⟩ := (Submodule.mem_iSup_of_directed V hchain).mp hy
    exact Submodule.mem_iSup_of_mem (r + s) (hV_mul hr hs)
  have hVsup_one : (1 : Q) ∈ Vsup := Submodule.mem_iSup_of_mem 0 h1_V0
  let c : Q := vMap (2 * D + 1) ((1 : E) ⊗ₜ[K] ⟨F₁ * F₂, coprime_mul_deg hF₁ hF₂⟩)
  have hc_mem : c ∈ Vsup := Submodule.mem_iSup_of_mem (2 * D + 1) ⟨_, rfl⟩
  have hc_eq : c = (((u⁻¹ : Qˣ) ^ (2 * D + 1) : Q)) * toQ (projDiagUnitA hF₁ hF₂) ^ 2 := by
    simp only [c, hvMap_tmul, one_smul]
    congr 1
    change toQ (projSectionMap K N (2 * D + 1) hF₁ hF₂ _) = _
    rw [ha2, map_pow]
  have hc_unit : IsUnit c := by
    rw [hc_eq]
    exact ((u⁻¹ ^ (2 * D + 1)).isUnit).mul
      (((isUnit_projDiagUnitA hF₁ hF₂).map toQ.toRingHom).pow 2)
  -- Left multiplication by `c` on the finite-dimensional `E`-space `Vsup` is injective hence
  -- surjective, giving `c⁻¹ ∈ Vsup`.
  let mulC : Vsup →ₗ[E] Vsup :=
    { toFun := fun x ↦ ⟨c * x.1, hVsup_mul hc_mem x.2⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add c x.1 y.1)
      map_smul' := fun e x ↦ Subtype.ext (mul_smul_comm e c x.1) }
  have hmulC_inj : Function.Injective mulC := fun x y hxy ↦ Subtype.ext <|
    hc_unit.mul_left_cancel (congrArg Subtype.val hxy)
  have : Module.Finite E Vsup := inferInstance
  obtain ⟨⟨d, hd_mem⟩, hd_eq⟩ := LinearMap.surjective_of_injective hmulC_inj ⟨1, hVsup_one⟩
  have hcd : c * d = 1 := congrArg Subtype.val hd_eq
  have hdt_mem : ∀ t : ℕ, d ^ t ∈ Vsup := fun t ↦ by
    induction t with
    | zero => simpa only [pow_zero] using hVsup_one
    | succ k ih => rw [pow_succ]; exact hVsup_mul ih hd_mem
  have hVsup_top : Vsup = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨z, rfl⟩ := hπ q
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add]; exact Vsup.add_mem hx hy
    | tmul e w =>
      obtain ⟨t, P, hP, rfl⟩ := Away.mk_surjective (ProjHomog K N) (coprime_mul_deg hF₁ hF₂) w
      have hP' : P ∈ ProjHomog K N (t * (2 * D + 1)) := by simpa only [smul_eq_mul] using hP
      have hpe : π (e ⊗ₜ[K] Away.mk (ProjHomog K N) (coprime_mul_deg hF₁ hF₂) t P hP) =
          e • toQ (Away.mk (ProjHomog K N) (coprime_mul_deg hF₁ hF₂) t P hP) := by
        have : e ⊗ₜ[K] Away.mk (ProjHomog K N) (coprime_mul_deg hF₁ hF₂) t P hP =
            e • ((1 : E) ⊗ₜ[K] Away.mk (ProjHomog K N) (coprime_mul_deg hF₁ hF₂) t P hP) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [this, map_smul]; rfl
      rw [hpe]
      refine Vsup.smul_mem e ?_
      have hrel : vMap (t * (2 * D + 1)) ((1 : E) ⊗ₜ[K] ⟨P, hP'⟩) =
          toQ (Away.mk (ProjHomog K N) (coprime_mul_deg hF₁ hF₂) t P hP) * c ^ t := by
        rw [hvMap_tmul, one_smul, hc_eq]
        change (((u⁻¹ : Qˣ) ^ (t * (2 * D + 1)) : Q)) *
            toQ (projSectionMap K N (t * (2 * D + 1)) hF₁ hF₂ ⟨P, hP'⟩) = _
        rw [projSectionMap_mul_pow_eq hF₁ hF₂ ⟨P, hP'⟩, map_mul, map_pow]
        simp only [mul_pow, ← pow_mul]
        have h1 : (2 * D + 1) * t = t * (2 * D + 1) := mul_comm _ _
        rw [h1]; ring
      have hq_eq : toQ (Away.mk (ProjHomog K N) (coprime_mul_deg hF₁ hF₂) t P hP) =
          vMap (t * (2 * D + 1)) ((1 : E) ⊗ₜ[K] ⟨P, hP'⟩) * d ^ t := by
        rw [hrel, mul_assoc, ← mul_pow, hcd, one_pow, mul_one]
      rw [hq_eq]
      exact hVsup_mul (Submodule.mem_iSup_of_mem (t * (2 * D + 1)) ⟨_, rfl⟩) (hdt_mem t)
  -- Step 5: Ascending dimension bound `1 ≤ finrank V 0 < finrank V 1 < ...` forces `V m = ⊤`.
  have hVm_top : V m = ⊤ := by
    by_contra hne
    have hstrict : ∀ j ≤ m, V j < V (j + 1) := by
      intro j hj
      refine lt_of_le_of_ne (hV_mono j) fun heq ↦ ?_
      have hsup_le : Vsup ≤ V j := iSup_le fun s ↦ by
        by_cases hs : s ≤ j
        · exact monotone_nat_of_le_succ hV_mono hs
        · push Not at hs
          have hsub : j + (s - j) = s := Nat.add_sub_of_le hs.le
          rw [← hsub]
          exact hV_step heq.ge (s - j)
      have hVj_top : V j = ⊤ := top_unique (hVsup_top ▸ hsup_le)
      exact hne (top_unique (hVj_top ▸ monotone_nat_of_le_succ hV_mono hj))
    have hV0_pos : 1 ≤ Module.finrank E (V 0) := by
      have hnt : Nontrivial Q := Module.nontrivial_of_finrank_pos (R := E) (M := Q) (by omega)
      have h1ne : (⟨1, h1_V0⟩ : V 0) ≠ 0 := fun h ↦ one_ne_zero (congrArg Subtype.val h)
      have : Nontrivial (V 0) := ⟨⟨⟨1, h1_V0⟩, 0, h1ne⟩⟩
      exact Module.finrank_pos
    have hgrow : ∀ j ≤ m + 1, j + 1 ≤ Module.finrank E (V j) := by
      intro j
      induction j with
      | zero => intro _; exact hV0_pos
      | succ k ih =>
        intro hk
        have hlt : Module.finrank E (V k) < Module.finrank E (V (k + 1)) :=
          Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
        have := ih (by omega)
        omega
    have hbound : Module.finrank E (V (m + 1)) ≤ Module.finrank E Q :=
      Submodule.finrank_le (V (m + 1))
    have := hgrow (m + 1) le_rfl
    omega
  have hVm1_top : V (m + 1) = ⊤ := top_unique (hVm_top ▸ hV_mono m)
  have hsurj_of_V : ∀ r : ℕ, V r = ⊤ → Function.Surjective (φ r) := by
    intro r hVr q
    have hmem : ((u⁻¹ : Qˣ) ^ r : Q) * q ∈ V r := hVr ▸ trivial
    obtain ⟨z, hz⟩ := hmem
    refine ⟨z, ?_⟩
    have hz' : ((u⁻¹ : Qˣ) ^ r : Q) * φ r z = ((u⁻¹ : Qˣ) ^ r : Q) * q := hz
    exact ((u⁻¹ ^ r).isUnit).mul_left_cancel hz'
  exact ⟨L, ⟨u, hu_eq⟩, hsurj_of_V m hVm_top, hsurj_of_V (m + 1) hVm1_top⟩

/-- Auxiliary descent of vanishing of a finitely generated `A`-module `C` from
`K ⊗[A] C = 0` for all algebraically closed fields `K` over `A`. -/
private lemma subsingleton_of_forall_algClosed_tensor
    {A C : Type u} [CommRing A] [AddCommGroup C] [Module A C] [Module.Finite A C]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K], Subsingleton (K ⊗[A] C)) :
    Subsingleton C := by
  let I : Ideal A :=
    { carrier := {r : A | ∀ c : C, r • c = 0}
      zero_mem' := fun c ↦ zero_smul A c
      add_mem' := fun {a b} ha hb c ↦ by rw [add_smul, ha c, hb c, add_zero]
      smul_mem' := fun a {b} hb c ↦ by rw [smul_eq_mul, mul_smul, hb c, smul_zero] }
  have hI : I = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hI𝔪⟩ := Ideal.exists_le_maximal I hne
    let _ : Field (A ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    let κ := A ⧸ 𝔪
    let L := AlgebraicClosure κ
    have hLsub : Subsingleton (L ⊗[A] C) := h L
    have hκsub : Subsingleton (κ ⊗[A] C) := by
      have h1ne : (1 : L) ≠ 0 := one_ne_zero
      let bL := Module.Basis.ofVectorSpace κ L
      have hex : ∃ i, bL.repr 1 i ≠ 0 := by
        by_contra hall; push Not at hall
        exact h1ne (bL.repr.injective (Finsupp.ext fun i ↦ by simp [hall i]))
      obtain ⟨i₀, hi₀⟩ := hex
      let proj : L →ₗ[κ] κ := (bL.repr 1 i₀)⁻¹ • (bL.coord i₀)
      have hproj1 : proj 1 = 1 := by
        simp only [proj, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hi₀
      let e : L ⊗[κ] (κ ⊗[A] C) ≃ₗ[κ] L ⊗[A] C :=
        AlgebraTensorModule.cancelBaseChange A κ κ L C
      refine ⟨fun x y ↦ ?_⟩
      have hxy : (1 : L) ⊗ₜ[κ] x = (1 : L) ⊗ₜ[κ] y :=
        e.injective (Subsingleton.elim _ _)
      have hmap := congrArg
        ((TensorProduct.lid κ (κ ⊗[A] C)).toLinearMap ∘ₗ LinearMap.rTensor (κ ⊗[A] C) proj) hxy
      simpa only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hproj1, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, one_smul] using hmap
    have hle : (⊤ : Submodule A C) ≤ 𝔪 • (⊤ : Submodule A C) := by
      let qEquiv : (A ⧸ 𝔪) ⊗[A] C ≃ₗ[A] C ⧸ (𝔪 • (⊤ : Submodule A C)) :=
        TensorProduct.quotTensorEquivQuotSMul C 𝔪
      intro c _
      have h0 : Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule A C)) c = 0 :=
        qEquiv.symm.injective (Subsingleton.elim _ _)
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    have hfg : (⊤ : Submodule A C).FG := Module.Finite.fg_top
    obtain ⟨r, hr1, hr0⟩ :=
      Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul 𝔪 (⊤ : Submodule A C) hfg hle
    have hrI : r ∈ I := fun c ↦ hr0 c trivial
    have hr𝔪 : r ∈ 𝔪 := hI𝔪 hrI
    have h1𝔪 : (1 : A) ∈ 𝔪 := by
      have := 𝔪.sub_mem hr𝔪 hr1
      rwa [sub_sub_cancel] at this
    exact h𝔪.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 h1𝔪 isUnit_one)
  have h1I : (1 : A) ∈ I := hI ▸ trivial
  exact ⟨fun x y ↦ by
    have hx := h1I x; have hy := h1I y
    rw [one_smul] at hx hy
    exact hx.trans hy.symm⟩

/-- Base change of homogeneous polynomials of degree `r`:
`S ⊗[R] ProjHomog R N r ≃ₗ[S] ProjHomog S N r`. -/
noncomputable def projHomogBaseChangeEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N r : ℕ) : S ⊗[R] ProjHomog R N r ≃ₗ[S] ProjHomog S N r :=
  ((TauCeti.homogeneousMonomialBasis (σ := Fin (N + 1)) (R := R) r).baseChange S).equiv
    (TauCeti.homogeneousMonomialBasis (σ := Fin (N + 1)) (R := S) r) (Equiv.refl _)

/-- Action of `projHomogBaseChangeEquiv R S N r` on a pure tensor `s ⊗ₜ[R] P`, mapping it to
`MvPolynomial.C s * MvPolynomial.map (algebraMap R S) P`. -/
@[simp]
theorem projHomogBaseChangeEquiv_tmul (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N r : ℕ) (s : S) (P : ProjHomog R N r) :
    (projHomogBaseChangeEquiv R S N r (s ⊗ₜ[R] P)).1 =
      MvPolynomial.C s * MvPolynomial.map (algebraMap R S) P.1 := by
  let bR := TauCeti.homogeneousMonomialBasis (σ := Fin (N + 1)) (R := R) r
  let bS := TauCeti.homogeneousMonomialBasis (σ := Fin (N + 1)) (R := S) r
  have hrepr : P = ∑ i ∈ (bR.repr P).support, (bR.repr P i) • bR i := by
    have h := (bR.linearCombination_repr P).symm
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using h
  rw [hrepr, TensorProduct.tmul_sum, map_sum, Submodule.coe_sum, Submodule.coe_sum, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← TensorProduct.smul_tmul,
    show bR.repr P i • s = (algebraMap R S (bR.repr P i) * s) • (1 : S) by
      rw [Algebra.smul_def, smul_eq_mul, mul_one],
    ← TensorProduct.smul_tmul', map_smul, SetLike.val_smul, Algebra.smul_def]
  have hb : projHomogBaseChangeEquiv R S N r ((1 : S) ⊗ₜ[R] bR i) = bS i := by
    rw [← Module.Basis.baseChange_apply S bR i]
    exact Module.Basis.equiv_apply (b := bR.baseChange S) (b' := bS) (e := Equiv.refl _) i
  rw [hb, TauCeti.coe_homogeneousMonomialBasis, SetLike.val_smul, Algebra.smul_def,
    TauCeti.coe_homogeneousMonomialBasis]
  simp only [MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C, MvPolynomial.map_monomial,
    map_one]
  ring

/-- The canonical graded `S`-algebra equivalence
`S ⊗[R] MvPolynomial (Fin (N + 1)) R ≃ₐ[S] MvPolynomial (Fin (N + 1)) S`. -/
noncomputable def mvPolyBaseChangeEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) :
    S ⊗[R] MvPolynomial (Fin (N + 1)) R ≃ₐ[S] MvPolynomial (Fin (N + 1)) S :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId S _)
      (MvPolynomial.mapAlgHom (Algebra.ofId R S))
      (fun _ _ ↦ Commute.all _ _))
    (MvPolynomial.aeval fun i ↦ (1 : S) ⊗ₜ[R] MvPolynomial.X i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp)
    (by
      apply Algebra.TensorProduct.ext
      · apply AlgHom.ext; intro s; simp
      · apply MvPolynomial.algHom_ext
        intro i; simp)

/-- Action of `mvPolyBaseChangeEquiv R S N` on a pure tensor `s ⊗ₜ[R] P`, mapping it to
`MvPolynomial.C s * MvPolynomial.map (algebraMap R S) P`. -/
@[simp]
theorem mvPolyBaseChangeEquiv_tmul (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) (s : S) (P : MvPolynomial (Fin (N + 1)) R) :
    mvPolyBaseChangeEquiv R S N (s ⊗ₜ[R] P) =
      MvPolynomial.C s * MvPolynomial.map (algebraMap R S) P := by
  simp [mvPolyBaseChangeEquiv]

/-- Graded forward hom `(fun i ↦ (ProjHomog R N i).baseChange S) →+*ᵍ ProjHomog S N`. -/
private noncomputable def mvPolyBaseChangeGradedFwd (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (N : ℕ) :
    (fun i ↦ (ProjHomog R N i).baseChange S) →+*ᵍ ProjHomog S N where
  toRingHom := (mvPolyBaseChangeEquiv R S N).toRingHom
  map_mem {d x} hx := by
    have hmem : ∀ y ∈ Submodule.span S
        ((fun p : ProjHomog R N d ↦ (1 : S) ⊗ₜ[R] (p : MvPolynomial (Fin (N + 1)) R)) ''
          Set.univ),
        mvPolyBaseChangeEquiv R S N y ∈ ProjHomog S N d := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨p, -, rfl⟩
        rw [mvPolyBaseChangeEquiv_tmul, map_one, one_mul]
        exact p.2.map (algebraMap R S)
      · rw [map_zero]; exact zero_mem _
      · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
    refine hmem x ?_
    rw [Submodule.baseChange_eq_span] at hx
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, trivial, rfl⟩

/-- Graded backward hom `ProjHomog S N →+*ᵍ (fun i ↦ (ProjHomog R N i).baseChange S)`. -/
private noncomputable def mvPolyBaseChangeGradedBwd (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (N : ℕ) :
    ProjHomog S N →+*ᵍ (fun i ↦ (ProjHomog R N i).baseChange S) where
  toRingHom := (mvPolyBaseChangeEquiv R S N).symm.toRingHom
  map_mem {d P} hP := by
    classical
    rw [P.as_sum, map_sum]
    refine sum_mem fun e he ↦ ?_
    have hedeg : e.degree = d := by
      have hhom := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hP
      have hnz : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
      rw [Finsupp.degree_eq_weight_one]
      exact hhom hnz
    have hmon : (mvPolyBaseChangeEquiv R S N).symm (MvPolynomial.monomial e (P.coeff e)) =
        P.coeff e ⊗ₜ[R] MvPolynomial.monomial e (1 : R) := by
      apply (mvPolyBaseChangeEquiv R S N).injective
      rw [AlgEquiv.apply_symm_apply, mvPolyBaseChangeEquiv_tmul, MvPolynomial.map_monomial,
        map_one, MvPolynomial.C_mul_monomial, mul_one]
    change (mvPolyBaseChangeEquiv R S N).symm (MvPolynomial.monomial e (P.coeff e)) ∈ _
    rw [hmon]
    refine Submodule.tmul_mem_baseChange_of_mem (P.coeff e) ?_
    rw [ProjHomog, MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_monomial 1 hedeg

/-- Base change equivalence `S ⊗[R] Away 𝒜_R F ≃ₐ[S] Away 𝒜_S F'` for any homogeneous `F` and
`F' = MvPolynomial.map (algebraMap R S) F`. -/
noncomputable def awayBaseChangeEquiv (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d)
    {F' : MvPolynomial (Fin (N + 1)) S} (hF' : F' = MvPolynomial.map (algebraMap R S) F) :
    S ⊗[R] Away (ProjHomog R N) F ≃ₐ[S] Away (ProjHomog S N) F' :=
  let fwd := mvPolyBaseChangeGradedFwd R S N
  let bwd := mvPolyBaseChangeGradedBwd R S N
  have hfwdF : fwd (1 ⊗ₜ[R] F) = F' := by
    change mvPolyBaseChangeEquiv R S N (1 ⊗ₜ[R] F) = F'
    rw [mvPolyBaseChangeEquiv_tmul, map_one, one_mul, hF']
  have hbwdF : bwd F' = 1 ⊗ₜ[R] F := by
    rw [← hfwdF]
    exact (mvPolyBaseChangeEquiv R S N).symm_apply_apply (1 ⊗ₜ[R] F)
  let mapFwd : Away (fun i ↦ (ProjHomog R N i).baseChange S) (1 ⊗ₜ[R] F) →+*
      Away (ProjHomog S N) F' :=
    HomogeneousLocalization.map fwd (Submonoid.powers_le.mpr
      (by rw [Submonoid.mem_comap, hfwdF]; exact Submonoid.mem_powers F'))
  let mapBwd : Away (ProjHomog S N) F' →+*
      Away (fun i ↦ (ProjHomog R N i).baseChange S) (1 ⊗ₜ[R] F) :=
    HomogeneousLocalization.map bwd (Submonoid.powers_le.mpr
      (by rw [Submonoid.mem_comap, hbwdF]; exact Submonoid.mem_powers (1 ⊗ₜ[R] F)))
  have hFB : ∀ z, mapFwd (mapBwd z) = z := fun z ↦ by
    obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
    apply HomogeneousLocalization.val_injective
    simp only [mapFwd, mapBwd, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
    congr 1
    · exact (mvPolyBaseChangeEquiv R S N).apply_symm_apply _
    · apply Subtype.ext; exact (mvPolyBaseChangeEquiv R S N).apply_symm_apply _
  have hBF : ∀ z, mapBwd (mapFwd z) = z := fun z ↦ by
    obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
    apply HomogeneousLocalization.val_injective
    simp only [mapFwd, mapBwd, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
    congr 1
    · exact (mvPolyBaseChangeEquiv R S N).symm_apply_apply _
    · apply Subtype.ext; exact (mvPolyBaseChangeEquiv R S N).symm_apply_apply _
  let eRing : Away (fun i ↦ (ProjHomog R N i).baseChange S) (1 ⊗ₜ[R] F) ≃+*
      Away (ProjHomog S N) F' :=
    { toFun := mapFwd
      invFun := mapBwd
      left_inv := hBF
      right_inv := hFB
      map_mul' := mapFwd.map_mul
      map_add' := mapFwd.map_add }
  let eTot : S ⊗[R] Away (ProjHomog R N) F ≃+* Away (ProjHomog S N) F' :=
    (Away.baseChangeEquiv (ProjHomog R N) S F hF).toRingEquiv.trans eRing
  AlgEquiv.ofRingEquiv (f := eTot) fun s ↦ by
    change mapFwd (Away.baseChangeEquiv (ProjHomog R N) S F hF (s ⊗ₜ[R] 1)) =
      algebraMap S (Away (ProjHomog S N) F') s
    have h1_mem : (1 : MvPolynomial (Fin (N + 1)) R) ∈ ProjHomog R N (0 • d) := by
      rw [zero_smul]
      exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_one _ _)
    have h1_eq : (1 : Away (ProjHomog R N) F) = Away.mk (ProjHomog R N) hF 0 1 h1_mem := by
      apply HomogeneousLocalization.val_injective
      rw [val_one, Away.val_mk]
      have hden0 : (⟨F ^ 0, pow_mem (Submonoid.mem_powers F) 0⟩ : Submonoid.powers F) = 1 :=
        Subtype.ext (pow_zero F)
      rw [hden0, Localization.mk_one_eq_algebraMap, map_one]
    rw [h1_eq, Away.baseChangeEquiv_apply, Away.baseChangeHom_tmul_mk]
    apply HomogeneousLocalization.val_injective
    simp only [mapFwd, Away.mk, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
      val_algebraMap]
    have hnum : fwd (s ⊗ₜ[R] 1) = MvPolynomial.C s :=
      (mvPolyBaseChangeEquiv_tmul R S N s 1).trans (by rw [map_one, mul_one])
    have hden_eq : fwd ((1 : S) ⊗ₜ[R] F ^ 0) = 1 := by
      rw [pow_zero]
      exact (mvPolyBaseChangeEquiv_tmul R S N 1 1).trans (by rw [map_one, map_one, one_mul])
    have hden_mem : fwd ((1 : S) ⊗ₜ[R] F ^ 0) ∈ Submonoid.powers F' := by
      rw [hden_eq]; exact Submonoid.one_mem _
    have hden : (⟨fwd ((1 : S) ⊗ₜ[R] F ^ 0), hden_mem⟩ : Submonoid.powers F') = 1 :=
      Subtype.ext hden_eq
    rw [show Localization.mk (fwd (s ⊗ₜ[R] 1)) _ =
        Localization.mk (MvPolynomial.C s) (1 : Submonoid.powers F') from
      congrArg₂ Localization.mk hnum hden]
    exact (Localization.mk_one_eq_algebraMap (MvPolynomial.C s)).trans
      (IsScalarTower.algebraMap_apply S (MvPolynomial (Fin (N + 1)) S)
        (Localization.Away F') s).symm

/-- Underlying localization fraction of `awayBaseChangeEquiv R S hF hF'` evaluated on a pure
tensor `s ⊗ₜ[R] Away.mk ... k P hP`. -/
theorem val_awayBaseChangeEquiv_tmul_mk (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d)
    {F' : MvPolynomial (Fin (N + 1)) S} (hF' : F' = MvPolynomial.map (algebraMap R S) F)
    (s : S) (k : ℕ) (P : MvPolynomial (Fin (N + 1)) R) (hP : P ∈ ProjHomog R N (k • d)) :
    (awayBaseChangeEquiv R S hF hF' (s ⊗ₜ[R] Away.mk (ProjHomog R N) hF k P hP)).val =
      Localization.mk (MvPolynomial.C s * MvPolynomial.map (algebraMap R S) P)
        (⟨F' ^ k, pow_mem (Submonoid.mem_powers _) k⟩ : Submonoid.powers F') := by
  have hle : Submonoid.powers ((1 : S) ⊗ₜ[R] F) ≤
      Submonoid.comap (mvPolyBaseChangeGradedFwd R S N) (Submonoid.powers F') :=
    Submonoid.powers_le.mpr <| by
      rw [Submonoid.mem_comap]
      change mvPolyBaseChangeEquiv R S N ((1 : S) ⊗ₜ[R] F) ∈ Submonoid.powers F'
      rw [mvPolyBaseChangeEquiv_tmul, map_one, one_mul, ← hF']
      exact Submonoid.mem_powers F'
  change (HomogeneousLocalization.map (mvPolyBaseChangeGradedFwd R S N) hle
    (Away.baseChangeEquiv (ProjHomog R N) S F hF
      (s ⊗ₜ[R] Away.mk (ProjHomog R N) hF k P hP))).val = _
  rw [Away.baseChangeEquiv_apply, Away.baseChangeHom_tmul_mk]
  simp only [Away.mk, HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  have hnum : mvPolyBaseChangeGradedFwd R S N (s ⊗ₜ[R] P) =
      MvPolynomial.C s * MvPolynomial.map (algebraMap R S) P :=
    mvPolyBaseChangeEquiv_tmul R S N s P
  have hden : (⟨mvPolyBaseChangeGradedFwd R S N (((1 : S) ⊗ₜ[R] F) ^ k),
      hle (pow_mem (Submonoid.mem_powers _) k)⟩ : Submonoid.powers F') =
      ⟨F' ^ k, pow_mem (Submonoid.mem_powers _) k⟩ := by
    apply Subtype.ext
    change mvPolyBaseChangeGradedFwd R S N (((1 : S) ⊗ₜ[R] F) ^ k) = F' ^ k
    rw [map_pow]
    congr 1
    change mvPolyBaseChangeEquiv R S N ((1 : S) ⊗ₜ[R] F) = F'
    rw [mvPolyBaseChangeEquiv_tmul, map_one, one_mul, ← hF']
  exact congrArg₂ Localization.mk hnum hden

/-- Mapping coefficients along a ring homomorphism `f : R →+* S` preserves degree-`d`
homogeneity in `ProjHomog`. -/
lemma map_mem_projHomog {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {N d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) :
    MvPolynomial.map f F ∈ ProjHomog S N d :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (((MvPolynomial.mem_homogeneousSubmodule _ _).mp hF).map f)

/-- Compatibility of `awayBaseChangeEquiv` with `projSectionMap` and `projHomogBaseChangeEquiv`
on pure tensors `s ⊗ₜ[R] projSectionMap R N r hF₁ hF₂ P`. -/
theorem awayBaseChangeEquiv_tmul_projSectionMap (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {N r D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (s : S) (P : ProjHomog R N r) :
    awayBaseChangeEquiv R S (coprime_mul_deg hF₁ hF₂)
        (map_mul (MvPolynomial.map (algebraMap R S)) F₁ F₂).symm
        (s ⊗ₜ[R] projSectionMap R N r hF₁ hF₂ P) =
      projSectionMap S N r (map_mem_projHomog (algebraMap R S) hF₁)
        (map_mem_projHomog (algebraMap R S) hF₂)
        (projHomogBaseChangeEquiv R S N r (s ⊗ₜ[R] P)) := by
  apply HomogeneousLocalization.val_injective
  have h1 : projSectionMap R N r hF₁ hF₂ P =
      Away.mk (ProjHomog R N) (coprime_mul_deg hF₁ hF₂) r (P.1 * F₁ ^ (2 * r))
        (by
          have hmem := mul_mem_projHomog P.2 (pow_mem_projHomog (2 * r) hF₁)
          have hdeg : r + 2 * r * D = r • (2 * D + 1) := by
            simp only [smul_eq_mul]; ring
          exact hdeg ▸ hmem) := by
    apply HomogeneousLocalization.val_injective
    rw [val_projSectionMap, Away.val_mk]
  rw [h1, val_awayBaseChangeEquiv_tmul_mk, val_projSectionMap, projHomogBaseChangeEquiv_tmul]
  congr 1
  rw [map_mul, map_pow, mul_assoc]

private lemma eQ_mk_tmul {R S A K : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing A] [Algebra R A] [CommRing K] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
    {k : ℕ} (Nsub : G(k, A ⊗[R] S; A)) (hN : Nsub.hilbIdealLocus = ⊥) (c : K) (s : S) :
    ((Module.Grassmannian.quotHilbIdealMapAlgEquiv (B := K) hN).toLinearEquiv.trans
      ((Module.Grassmannian.quotHilbIdealLinearEquiv Nsub hN).baseChange A K _ _))
      (Ideal.Quotient.mk
        ((Module.Grassmannian.map (IsScalarTower.toAlgHom R A K) Nsub).hilbIdeal
          (Module.Grassmannian.hilbIdealLocus_map_eq_bot hN _)) (c ⊗ₜ[R] s)) =
      c ⊗ₜ[A] Submodule.Quotient.mk ((1 : A) ⊗ₜ[R] s) := by
  rw [LinearEquiv.trans_apply, AlgEquiv.toLinearEquiv_apply,
    Module.Grassmannian.quotHilbIdealMapAlgEquiv_mk_tmul,
    LinearEquiv.baseChange_tmul, Module.Grassmannian.quotHilbIdealLinearEquiv_mk]

private lemma surjective_lTensor_projSectionMap_of_algClosed
    {R A K : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Field K] [IsAlgClosed K] [Algebra R K] [Algebra A K] [IsScalarTower R A K]
    {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (Nsub : G(m + 1, A ⊗[R] Away (ProjHomog R N) (F₁ * F₂); A))
    (hN : Nsub.hilbIdealLocus = ⊥) :
    Function.Surjective
      (LinearMap.lTensor K
        (Nsub.toSubmodule.mkQ ∘ₗ
          LinearMap.baseChange A (projSectionMap R N (m + 1) hF₁ hF₂))) := by
  let S_R := Away (ProjHomog R N) (F₁ * F₂)
  let M_R := ProjHomog R N (m + 1)
  let ψ : M_R →ₗ[R] S_R := projSectionMap R N (m + 1) hF₁ hF₂
  let φ : A ⊗[R] M_R →ₗ[A] (A ⊗[R] S_R) ⧸ Nsub.toSubmodule :=
    Nsub.toSubmodule.mkQ ∘ₗ LinearMap.baseChange A ψ
  let Q := (A ⊗[R] S_R) ⧸ Nsub.toSubmodule
  let N_K := Module.Grassmannian.map (IsScalarTower.toAlgHom R A K) Nsub
  have hN_K : N_K.hilbIdealLocus = ⊥ :=
    Module.Grassmannian.hilbIdealLocus_map_eq_bot hN _
  let Q_K := (K ⊗[R] S_R) ⧸ N_K.hilbIdeal hN_K
  have hfinQ : Module.finrank K Q_K = m + 1 := by
    have h1 := Module.Grassmannian.rankAtStalk_quotient_hilbIdeal N_K hN_K ⟨⊥, Ideal.isPrime_bot⟩
    rw [Module.rankAtStalk_eq_of_equiv (Module.finBasis K Q_K).equivFun,
      Module.rankAtStalk_fin_fun] at h1
    exact h1
  let F₁' := MvPolynomial.map (algebraMap R K) F₁
  let F₂' := MvPolynomial.map (algebraMap R K) F₂
  have hF₁' : F₁' ∈ ProjHomog K N D := hF₁.map (algebraMap R K)
  have hF₂' : F₂' ∈ ProjHomog K N (D + 1) := hF₂.map (algebraMap R K)
  let eAway : K ⊗[R] S_R ≃ₐ[K] Away (ProjHomog K N) (F₁' * F₂') :=
    awayBaseChangeEquiv R K (coprime_mul_deg hF₁ hF₂)
      (map_mul (MvPolynomial.map (algebraMap R K)) F₁ F₂).symm
  let π : K ⊗[K] Away (ProjHomog K N) (F₁' * F₂') →ₐ[K] Q_K :=
    (Ideal.Quotient.mkₐ K (N_K.hilbIdeal hN_K)).comp
      (eAway.symm.toAlgHom.comp (Algebra.TensorProduct.lid K _).toAlgHom)
  have hπ : Function.Surjective π :=
    (Ideal.Quotient.mk_surjective).comp
      (eAway.symm.surjective.comp (Algebra.TensorProduct.lid K _).surjective)
  obtain ⟨_, _, _, hsurjK⟩ :=
    exists_linearForm_unit_and_surj_over_infinite_subfield (K := K) (E := K)
      hF₁' hF₂' π hπ hfinQ
  let eQ : Q_K ≃ₗ[K] K ⊗[A] Q :=
    (Module.Grassmannian.quotHilbIdealMapAlgEquiv (B := K) hN).toLinearEquiv.trans
      ((Module.Grassmannian.quotHilbIdealLinearEquiv Nsub hN).baseChange A K _ _)
  intro w
  obtain ⟨z, hz⟩ := hsurjK (eQ.symm w)
  let eM : K ⊗[A] (A ⊗[R] M_R) ≃ₗ[K] K ⊗[K] ProjHomog K N (m + 1) :=
    (AlgebraTensorModule.cancelBaseChange R A K K M_R).trans
      ((projHomogBaseChangeEquiv R K N (m + 1)).trans
        (TensorProduct.lid K (ProjHomog K N (m + 1))).symm)
  refine ⟨eM.symm z, ?_⟩
  apply eQ.symm.injective
  rw [← hz]
  have hcomm : ∀ x : K ⊗[A] (A ⊗[R] M_R),
      eQ.symm (LinearMap.lTensor K φ x) =
        π (LinearMap.baseChange K (projSectionMap K N (m + 1) hF₁' hF₂') (eM x)) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
    | tmul c u =>
      induction u using TensorProduct.inductionOn with
      | add a b ha hb =>
        simp only [TensorProduct.tmul_add, map_add] at ha hb ⊢
        rw [ha, hb]
      | tmul a P =>
        apply eQ.injective
        rw [LinearEquiv.apply_symm_apply]
        have h1 : LinearMap.lTensor K φ (c ⊗ₜ[A] (a ⊗ₜ[R] P)) =
            (c * algebraMap A K a) ⊗ₜ[A] Submodule.Quotient.mk ((1 : A) ⊗ₜ[R] ψ P) := by
          simp only [LinearMap.lTensor_tmul, φ, LinearMap.comp_apply,
            LinearMap.baseChange_tmul, Submodule.mkQ_apply]
          rw [show a ⊗ₜ[R] ψ P = a • ((1 : A) ⊗ₜ[R] ψ P) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
            Submodule.Quotient.mk_smul, ← TensorProduct.smul_tmul, Algebra.smul_def,
            mul_comm (algebraMap A K a) c]
        have hac : a • c = c * algebraMap A K a := by rw [Algebra.smul_def, mul_comm]
        have heM : eM (c ⊗ₜ[A] (a ⊗ₜ[R] P)) =
            (1 : K) ⊗ₜ[K] projHomogBaseChangeEquiv R K N (m + 1)
              ((c * algebraMap A K a) ⊗ₜ[R] P) := by
          dsimp only [eM]
          rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
            AlgebraTensorModule.cancelBaseChange_tmul, hac, TensorProduct.lid_symm_apply]
        have hsec : eAway.symm (projSectionMap K N (m + 1) hF₁' hF₂'
            (projHomogBaseChangeEquiv R K N (m + 1) ((c * algebraMap A K a) ⊗ₜ[R] P))) =
            (c * algebraMap A K a) ⊗ₜ[R] ψ P := by
          rw [← awayBaseChangeEquiv_tmul_projSectionMap R K hF₁ hF₂ (c * algebraMap A K a) P]
          exact eAway.symm_apply_apply _
        have hrhs : π (LinearMap.baseChange K (projSectionMap K N (m + 1) hF₁' hF₂')
              (eM (c ⊗ₜ[A] (a ⊗ₜ[R] P)))) =
            Ideal.Quotient.mk (N_K.hilbIdeal hN_K) ((c * algebraMap A K a) ⊗ₜ[R] ψ P) := by
          rw [heM, LinearMap.baseChange_tmul]
          simp only [π, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk,
            Algebra.TensorProduct.lid_tmul, one_smul]
          rw [hsec]
        rw [h1, hrhs]
        exact (eQ_mk_tmul Nsub hN (c * algebraMap A K a) (ψ P)).symm
  rw [hcomm, LinearEquiv.apply_symm_apply]; rfl

/-- **Uniform global surjectivity on `Away 𝒜_R (F₁ * F₂)`**: for any `R`-algebra `A`, any
coprime-degree homogeneous pair `(F₁, F₂)` of degrees `(D, D + 1)`, and any length-`(m + 1)`
affine Hilbert point `Nsub` of `Away 𝒜_R (F₁ * F₂)` over `A`, the induced `A`-linear map
`A ⊗[R] ProjHomog R N (m + 1) → (A ⊗[R] Away 𝒜_R (F₁ * F₂)) ⧸ Nsub` is surjective. -/
theorem surjective_projSectionMap_quotient {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {N m D : ℕ} {F₁ F₂ : MvPolynomial (Fin (N + 1)) R}
    (hF₁ : F₁ ∈ ProjHomog R N D) (hF₂ : F₂ ∈ ProjHomog R N (D + 1))
    (Nsub : G(m + 1, A ⊗[R] Away (ProjHomog R N) (F₁ * F₂); A))
    (hN : Nsub.hilbIdealLocus = ⊥) :
    Function.Surjective
      (Nsub.toSubmodule.mkQ ∘ₗ
        LinearMap.baseChange A (projSectionMap R N (m + 1) hF₁ hF₂)) := by
  let S_R := Away (ProjHomog R N) (F₁ * F₂)
  let M_R := ProjHomog R N (m + 1)
  let ψ : M_R →ₗ[R] S_R := projSectionMap R N (m + 1) hF₁ hF₂
  let φ : A ⊗[R] M_R →ₗ[A] (A ⊗[R] S_R) ⧸ Nsub.toSubmodule :=
    Nsub.toSubmodule.mkQ ∘ₗ LinearMap.baseChange A ψ
  change Function.Surjective φ
  let Q := (A ⊗[R] S_R) ⧸ Nsub.toSubmodule
  let C := Q ⧸ LinearMap.range φ
  have _ : Module.Finite A Q := Nsub.finite_quotient
  have _ : Module.Finite A C :=
    Module.Finite.of_surjective (LinearMap.range φ).mkQ (Submodule.mkQ_surjective _)
  have hsub : Subsingleton C := by
    refine subsingleton_of_forall_algClosed_tensor (A := A) (C := C) fun K _ _ _ ↦ ?_
    let _ : Algebra R K := RingHom.toAlgebra ((algebraMap A K).comp (algebraMap R A))
    have _ : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hsurj_lTensor : Function.Surjective (LinearMap.lTensor K φ) :=
      surjective_lTensor_projSectionMap_of_algClosed hF₁ hF₂ Nsub hN
    have hsurjC : Function.Surjective (LinearMap.lTensor K (LinearMap.range φ).mkQ) :=
      LinearMap.lTensor_surjective K (Submodule.mkQ_surjective _)
    refine ⟨fun x y ↦ ?_⟩
    have hzero : ∀ v : K ⊗[A] C, v = 0 := fun v ↦ by
      obtain ⟨q, rfl⟩ := hsurjC v
      obtain ⟨w, rfl⟩ := hsurj_lTensor q
      change (LinearMap.lTensor K (LinearMap.range φ).mkQ ∘ₗ LinearMap.lTensor K φ) w = 0
      rw [← LinearMap.lTensor_comp]
      have hcomp : (LinearMap.range φ).mkQ ∘ₗ φ = 0 :=
        LinearMap.ext fun u ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
      rw [hcomp, LinearMap.lTensor_zero, LinearMap.zero_apply]
    rw [hzero x, hzero y]
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hsub)

end Surjectivity

end TauCeti.AlgebraicGeometry
