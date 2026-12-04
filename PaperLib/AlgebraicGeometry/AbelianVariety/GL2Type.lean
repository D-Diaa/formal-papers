/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.AlgebraicGeometry.AbelianVariety.HondaTate
public import Mathlib.Algebra.Quaternion
public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.BaseChange

import TauCeti.Algebra.Quaternion.CentralSimple
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# Abelian Varieties of $\mathrm{GL}_2$-Type and Albert Classification

An abelian variety $A$ of dimension $g$ over a field $K$ is of **$\mathrm{GL}_2$-type** with
respect to a number field $F$ if $[F : \mathbb{Q}] = g$ and $F$ embeds into
$\mathrm{End}^0_K(A) = \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{End}_K(A)$; it has **full
endomorphism field** $F$ when $F \simeq_{\mathbb{Q}} \mathrm{End}^0_K(A)$. This module develops
the theory under standard Lean axioms directly on `TauCeti.AlgebraicGeometry.AbelianVariety`:

1. Base change `RatEnd.baseChange` and geometric simplicity `IsGeometricallySimple`.
2. Canonical $\mathrm{GL}_2$-type predicates `IsGL2TypeWith`, `IsGL2Type`,
   `HasFullEndomorphismField`, isogeny invariance, and Ribet's dimension-divisibility criterion.
3. Albert classification predicates `Algebra.IsAlbertTypeI`, `Algebra.IsAlbertTypeIIOrIII`,
   `Algebra.IsAlbertTypeIV`, pairwise disjointness, and concrete witnesses ($\mathbb{Q}$,
   $\mathbb{Q}(\zeta_4)$, $\mathbb{H}_{\mathbb{Q}}$).
4. The $\mathrm{GL}_2$-type endomorphism trichotomy `gl2Type_endomorphism_trichotomy`.
5. Scheme-theoretic `[Nontrivial]` witnesses, including an injective matrix embedding
   `matrixRatEndHom : M₂(ℚ) →ₐ[ℚ] RatEnd (A.prod A)` showing on $E \times E$ ($E : Y^2 = X^3 - X$)
   that $\mathrm{GL}_2$-type with respect to $\mathbb{Q}(\zeta_4)$ does not imply full endomorphism
   field $\mathbb{Q}(\zeta_4)$.

## Main declarations

* In `PaperLib.AlgebraicGeometry.AbelianVariety`:
  `IsGeometricallySimple`, `isGeometricallySimple_def`, `isGeometricallySimple_iff`,
  `IsGeometricallySimple.dim_ne_zero`, `isGeometricallySimple_toAbelianVariety`,
  `not_isGeometricallySimple_trivial`, `not_isGeometricallySimple_prod_of_dim_ne_zero`,
  `RatEnd.baseChange`, `RatEnd.baseChange_def`, `RatEnd.baseChange_tmul`,
  `RatEnd.baseChange_toRatEnd`, `nontrivial_ratEnd_of_dim_ne_zero`,
  `IsGL2TypeWith`, `IsGL2Type`, `HasFullEndomorphismField`, `IsGL2TypeWith.dim_ne_zero`,
  `IsGL2TypeWith.isGL2Type`, `HasFullEndomorphismField.isGL2TypeWith`,
  `AreIsogenous.isGL2TypeWith`, `AreIsogenous.isGL2Type`, `AreIsogenous.hasFullEndomorphismField`,
  `IsGL2TypeWith.hasFullEndomorphismField_of_finrank_dvd`, `gl2Type_endomorphism_trichotomy`,
  `matrixRatEndHom`, `matrixRatEndHom_injective`, `isGL2TypeWith_toAbelianVariety_rat`,
  `isGL2Type_toAbelianVariety`, `not_isGL2Type_trivial`,
  `exists_elliptic_prod_isGL2TypeWith_not_hasFullEndomorphismField`.
* In `PaperLib.Algebra`:
  `IsAlbertTypeI`, `IsAlbertTypeIIOrIII`, `IsAlbertTypeIV`,
  `not_isAlbertTypeI_and_typeIIOrIII`, `not_isAlbertTypeI_and_typeIV`,
  `not_isAlbertTypeIIOrIII_and_typeIV`, `isAlbertTypeI_rat_one`,
  `isAlbertTypeIV_cyclotomicField_four_one`, `isAlbertTypeIIOrIII_quaternion_rat_two`.

## References

* K. A. Ribet, *Galois action on division points of Abelian varieties with real multiplications*,
  Amer. J. Math. 98 (1976), 751–804, doi:10.2307/2373815.
* K. A. Ribet, *Abelian varieties over Q and modular forms*, in *Modular Curves and Abelian
  Varieties*, Progress in Mathematics 224, Birkhäuser (2004), 241–261,
  doi:10.1007/978-3-0348-7919-4_15.
* J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
  eds.), Springer (1986), 103–150, doi:10.1007/978-1-4613-8655-1_5.
* C. Birkenhake and H. Lange, *Complex Abelian Varieties*, Grundlehren der mathematischen
  Wissenschaften 302, Springer (2004), doi:10.1007/978-3-662-06307-1.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

universe u v

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open scoped Hom

noncomputable section

/-! ### Geometric simplicity -/

section GeometricSimplicity

variable {K : Type u} [Field K]

private lemma dim_baseChange_eq (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L] :
    (A.baseChange L).dim = A.dim := by
  rw [baseChange_dim, dim_def]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field A.toOver.hom

/-- An abelian variety `A` over `K` is **geometrically simple** if its base change to
`AlgebraicClosure K` is simple. -/
def IsGeometricallySimple (A : AbelianVariety K) : Prop :=
  IsSimple (A.baseChange (AlgebraicClosure K))

/-- Definitional equality for `IsGeometricallySimple`. -/
theorem isGeometricallySimple_def (A : AbelianVariety K) :
    IsGeometricallySimple A = IsSimple (A.baseChange (AlgebraicClosure K)) := by
  rw [IsGeometricallySimple]

@[simp, grind =]
theorem isGeometricallySimple_iff (A : AbelianVariety K) :
    IsGeometricallySimple A ↔ IsSimple (A.baseChange (AlgebraicClosure K)) := Iff.rfl

/-- Every geometrically simple abelian variety has nonzero dimension. -/
theorem IsGeometricallySimple.dim_ne_zero {A : AbelianVariety K} (hA : IsGeometricallySimple A) :
    A.dim ≠ 0 := by
  rw [← dim_baseChange_eq A (AlgebraicClosure K)]
  exact IsSimple.dim_ne_zero ((isGeometricallySimple_iff A).mp hA)

/-- Every elliptic curve `W.toAbelianVariety` over any field `K` is geometrically simple. -/
theorem isGeometricallySimple_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    IsGeometricallySimple W.toAbelianVariety := by
  rw [isGeometricallySimple_iff]
  exact (isSimple_toAbelianVariety (W.map (algebraMap K (AlgebraicClosure K)))).of_iso
    (W.toAbelianVarietyBaseChangeIso (AlgebraicClosure K))

variable (K) in
/-- The trivial zero-dimensional abelian variety `trivial K` is not geometrically simple. -/
theorem not_isGeometricallySimple_trivial : ¬ IsGeometricallySimple (trivial K) :=
  fun h ↦ h.dim_ne_zero (dim_trivial K)

/-- The product `A.prod B` of two positive-dimensional abelian varieties is never geometrically
simple. -/
theorem not_isGeometricallySimple_prod_of_dim_ne_zero {A B : AbelianVariety K}
    (hA : A.dim ≠ 0) (hB : B.dim ≠ 0) : ¬ IsGeometricallySimple (A.prod B) := by
  intro hgs
  let L := AlgebraicClosure K
  let i : A.baseChange L ⟶ (A.prod B).baseChange L := Hom.baseChange (prod.inl A B) L
  let p : (A.prod B).baseChange L ⟶ A.baseChange L := Hom.baseChange (prod.fst A B) L
  have hsec : Hom.toSchemeHom i ≫ Hom.toSchemeHom p = 𝟙 (A.baseChange L).toScheme := by
    rw [← Hom.toSchemeHom_comp, ← Hom.baseChange_comp, prod.inl_fst, Hom.baseChange_id,
      Hom.toSchemeHom_id]
  have hci : IsClosedImmersion (Hom.toSchemeHom i) :=
    (Hom.toSchemeHom i).isClosedImmersion_of_comp_eq_id hsec
  rcases ((isSimple_iff _).mp ((isGeometricallySimple_iff _).mp hgs)).2 (A.baseChange L) i hci
    with h0 | hiso
  · rw [dim_baseChange_eq] at h0; exact hA h0
  · have hdim : (A.baseChange L).dim = ((A.prod B).baseChange L).dim := dim_eq_of_iso (asIso i)
    rw [dim_baseChange_eq, dim_baseChange_eq, dim_prod, ← finrank_tangentSpace_eq_dim A,
      ← finrank_tangentSpace_eq_dim B] at hdim
    have hnat : Module.finrank K A.TangentSpace =
        Module.finrank K A.TangentSpace + Module.finrank K B.TangentSpace := by exact_mod_cast hdim
    have hB0 : Module.finrank K B.TangentSpace = 0 := by omega
    exact hB (by rw [← finrank_tangentSpace_eq_dim B, hB0]; rfl)

end GeometricSimplicity

/-! ### Base change of `RatEnd` -/

section BaseChangeAndGeometricSimplicity

variable {K : Type u} [Field K]

section RatEndBaseChange

variable (A : AbelianVariety K) (L : Type u) [Field L] [Algebra K L]

/-- Base change of endomorphism `ℚ`-algebras along a field extension `K → L`, constructed from
`End.baseChange A L` via `Algebra.TensorProduct.map`. -/
def RatEnd.baseChange : RatEnd A →ₐ[ℚ] RatEnd (A.baseChange L) where
  toRingHom :=
    (Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) (End.baseChange A L).toIntAlgHom).toRingHom
  commutes' q := by
    change Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) (End.baseChange A L).toIntAlgHom
        (q ⊗ₜ[ℤ] (1 : AbelianVariety.End A)) =
      q ⊗ₜ[ℤ] (1 : AbelianVariety.End (A.baseChange L))
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

/-- Defining formula for `RatEnd.baseChange` via `Algebra.TensorProduct.map`. -/
theorem RatEnd.baseChange_def (x : RatEnd A) :
    RatEnd.baseChange A L x =
      Algebra.TensorProduct.map (AlgHom.id ℤ ℚ) (End.baseChange A L).toIntAlgHom x := by
  rw [RatEnd.baseChange]; rfl

@[simp, grind =]
theorem RatEnd.baseChange_tmul (q : ℚ) (x : AbelianVariety.End A) :
    RatEnd.baseChange A L (q ⊗ₜ[ℤ] x) = q ⊗ₜ[ℤ] End.baseChange A L x := by
  rw [RatEnd.baseChange_def, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; rfl

@[grind =]
theorem RatEnd.baseChange_toRatEnd (x : AbelianVariety.End A) :
    RatEnd.baseChange A L (toRatEnd A x) = toRatEnd (A.baseChange L) (End.baseChange A L x) := by
  simp

end RatEndBaseChange

/-- In characteristic zero, every positive-dimensional abelian variety has a nontrivial
endomorphism `ℚ`-algebra `RatEnd A`. -/
theorem nontrivial_ratEnd_of_dim_ne_zero [CharZero K] {A : AbelianVariety K} (hA : A.dim ≠ 0) :
    Nontrivial (RatEnd A) := by
  refine nontrivial_iff.mpr ⟨1, 0, fun h10 ↦ hA ?_⟩
  have h10' : (1 : Module.End K A.TangentSpace) = 0 := by
    simpa only [map_one, map_zero] using congrArg (RatEnd.tangentAlgHom A) h10
  have hsub : Subsingleton A.TangentSpace :=
    ⟨fun x y ↦ by
      have hx : x = 0 := by simpa [one_apply_eq_self] using LinearMap.congr_fun h10' x
      have hy : y = 0 := by simpa [one_apply_eq_self] using LinearMap.congr_fun h10' y
      rw [hx, hy]⟩
  rw [← finrank_tangentSpace_eq_dim A, Module.finrank_zero_of_subsingleton]; rfl

end BaseChangeAndGeometricSimplicity

/-! ### Abelian varieties of $\mathrm{GL}_2$-type and full endomorphism fields -/

section GL2Type

variable {K : Type u} [Field K]

/-- An abelian variety `A` over `K` is of **$\mathrm{GL}_2$-type with respect to a number field
`F`** if `A.dim = [F : ℚ]` and there exists a `ℚ`-algebra homomorphism `F →ₐ[ℚ] RatEnd A`. -/
def IsGL2TypeWith (A : AbelianVariety K) (F : Type v) [Field F] [NumberField F] : Prop :=
  A.dim = (Module.finrank ℚ F : ℕ) ∧ Nonempty (F →ₐ[ℚ] RatEnd A)

/-- Definitional equality for `IsGL2TypeWith`. -/
theorem isGL2TypeWith_def (A : AbelianVariety K) (F : Type v) [Field F] [NumberField F] :
    IsGL2TypeWith A F = (A.dim = (Module.finrank ℚ F : ℕ) ∧ Nonempty (F →ₐ[ℚ] RatEnd A)) := by
  rw [IsGL2TypeWith]

@[grind =]
theorem isGL2TypeWith_iff (A : AbelianVariety K) (F : Type v) [Field F] [NumberField F] :
    IsGL2TypeWith A F ↔ A.dim = (Module.finrank ℚ F : ℕ) ∧ Nonempty (F →ₐ[ℚ] RatEnd A) := Iff.rfl

/-- An abelian variety `A` over `K` is of **$\mathrm{GL}_2$-type** if it is of $\mathrm{GL}_2$-type
with respect to some number field `F`. -/
def IsGL2Type (A : AbelianVariety K) : Prop :=
  ∃ (F : Type u) (_ : Field F) (_ : NumberField F), IsGL2TypeWith A F

/-- Definitional equality for `IsGL2Type`. -/
theorem isGL2Type_def (A : AbelianVariety K) :
    IsGL2Type A = (∃ (F : Type u) (_ : Field F) (_ : NumberField F), IsGL2TypeWith A F) := by
  rw [IsGL2Type]

@[grind =]
theorem isGL2Type_iff (A : AbelianVariety K) :
    IsGL2Type A ↔ ∃ (F : Type u) (_ : Field F) (_ : NumberField F), IsGL2TypeWith A F := Iff.rfl

/-- An abelian variety `A` over `K` has **full endomorphism field `F`** (for a number field `F`) if
`A.dim = [F : ℚ]` and `F ≃ₐ[ℚ] RatEnd A`. -/
def HasFullEndomorphismField (A : AbelianVariety K) (F : Type v) [Field F] [NumberField F] :
    Prop :=
  A.dim = (Module.finrank ℚ F : ℕ) ∧ Nonempty (F ≃ₐ[ℚ] RatEnd A)

/-- Definitional equality for `HasFullEndomorphismField`. -/
theorem hasFullEndomorphismField_def (A : AbelianVariety K) (F : Type v) [Field F]
    [NumberField F] :
    HasFullEndomorphismField A F =
      (A.dim = (Module.finrank ℚ F : ℕ) ∧ Nonempty (F ≃ₐ[ℚ] RatEnd A)) := by
  rw [HasFullEndomorphismField]

@[grind =]
theorem hasFullEndomorphismField_iff (A : AbelianVariety K) (F : Type v) [Field F]
    [NumberField F] :
    HasFullEndomorphismField A F ↔
      A.dim = (Module.finrank ℚ F : ℕ) ∧ Nonempty (F ≃ₐ[ℚ] RatEnd A) := Iff.rfl

private def LiftFinRat (n : ℕ) : Type u :=
  ULift.{u} (Fin n → ℚ)

section GL2TypeAPI

variable {A B : AbelianVariety K} {F : Type v} [Field F] [NumberField F]

/-- Every abelian variety of $\mathrm{GL}_2$-type with respect to `F` has nonzero dimension. -/
theorem IsGL2TypeWith.dim_ne_zero (h : IsGL2TypeWith A F) : A.dim ≠ 0 := by
  rw [h.1]
  exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'

/-- In characteristic zero, every abelian variety of $\mathrm{GL}_2$-type has nontrivial
endomorphism `ℚ`-algebra. -/
theorem IsGL2TypeWith.nontrivial_ratEnd [CharZero K] (h : IsGL2TypeWith A F) :
    Nontrivial (RatEnd A) :=
  nontrivial_ratEnd_of_dim_ne_zero h.dim_ne_zero

/-- In characteristic zero, any base change of an abelian variety of $\mathrm{GL}_2$-type has
nontrivial endomorphism `ℚ`-algebra. -/
theorem IsGL2TypeWith.nontrivial_ratEnd_baseChange [CharZero K] (h : IsGL2TypeWith A F)
    (L : Type u) [Field L] [Algebra K L] : Nontrivial (RatEnd (A.baseChange L)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact nontrivial_ratEnd_of_dim_ne_zero (by rw [dim_baseChange_eq]; exact h.dim_ne_zero)

/-- Every abelian variety of $\mathrm{GL}_2$-type with respect to a number field `F` satisfies
`IsGL2Type`, transporting `F` across universes when needed. -/
theorem IsGL2TypeWith.isGL2Type (h : IsGL2TypeWith A F) : IsGL2Type A := by
  let F' : Type u := LiftFinRat.{u} (Module.finrank ℚ F)
  let e : F' ≃ F := Equiv.ulift.trans (Module.finBasis ℚ F).equivFun.toEquiv.symm
  let _ : Field F' := e.field
  let eRing : F' ≃+* F :=
    { toEquiv := e
      map_mul' := fun _ _ ↦ e.apply_symm_apply _
      map_add' := fun _ _ ↦ e.apply_symm_apply _ }
  have : CharZero F' := ⟨fun _ _ hmn ↦ by simpa [map_natCast] using congrArg eRing hmn⟩
  let eAlg : F' ≃ₐ[ℚ] F :=
    { eRing with commutes' := fun q ↦ RingHom.map_rat_algebraMap eRing.toRingHom q }
  have : Module.Finite ℚ F' := Module.Finite.equiv eAlg.symm.toLinearEquiv
  obtain ⟨φ⟩ := h.2
  exact ⟨F', inferInstance, ⟨⟩, by rw [h.1, eAlg.toLinearEquiv.finrank_eq], ⟨φ.comp eAlg.toAlgHom⟩⟩

/-- An abelian variety with full endomorphism field `F` is of $\mathrm{GL}_2$-type with respect to
`F`. -/
theorem HasFullEndomorphismField.isGL2TypeWith (h : HasFullEndomorphismField A F) :
    IsGL2TypeWith A F :=
  ⟨h.1, let ⟨e⟩ := h.2; ⟨e.toAlgHom⟩⟩

/-- `IsGL2TypeWith F` is preserved along any isogeny `A ⟶ B`. -/
theorem AreIsogenous.isGL2TypeWith (hAB : AreIsogenous A B) (hA : IsGL2TypeWith A F) :
    IsGL2TypeWith B F := by
  obtain ⟨f, hf⟩ := (areIsogenous_iff A B).mp hAB
  obtain ⟨hdim, ⟨φ⟩⟩ := hA
  exact ⟨(IsIsogeny.dim_eq hf).symm.trans hdim, ⟨(IsIsogeny.ratEndAlgEquiv hf).toAlgHom.comp φ⟩⟩

/-- `IsGL2TypeWith F` is an isogeny invariant. -/
theorem AreIsogenous.isGL2TypeWith_iff (hAB : AreIsogenous A B) :
    IsGL2TypeWith A F ↔ IsGL2TypeWith B F := by
  refine ⟨hAB.isGL2TypeWith, fun hB ↦ ?_⟩
  obtain ⟨f, hf⟩ := (areIsogenous_iff A B).mp hAB
  obtain ⟨hdim, ⟨φ⟩⟩ := hB
  exact ⟨(IsIsogeny.dim_eq hf).trans hdim, ⟨(IsIsogeny.ratEndAlgEquiv hf).symm.toAlgHom.comp φ⟩⟩

/-- `HasFullEndomorphismField F` is preserved along any isogeny `A ⟶ B`. -/
theorem AreIsogenous.hasFullEndomorphismField (hAB : AreIsogenous A B)
    (hA : HasFullEndomorphismField A F) : HasFullEndomorphismField B F := by
  obtain ⟨f, hf⟩ := (areIsogenous_iff A B).mp hAB
  obtain ⟨hdim, ⟨e⟩⟩ := hA
  exact ⟨(IsIsogeny.dim_eq hf).symm.trans hdim, ⟨e.trans (IsIsogeny.ratEndAlgEquiv hf)⟩⟩

/-- `HasFullEndomorphismField F` is an isogeny invariant. -/
theorem AreIsogenous.hasFullEndomorphismField_iff (hAB : AreIsogenous A B) :
    HasFullEndomorphismField A F ↔ HasFullEndomorphismField B F := by
  refine ⟨hAB.hasFullEndomorphismField, fun hB ↦ ?_⟩
  obtain ⟨f, hf⟩ := (areIsogenous_iff A B).mp hAB
  obtain ⟨hdim, ⟨e⟩⟩ := hB
  exact ⟨(IsIsogeny.dim_eq hf).trans hdim, ⟨e.trans (IsIsogeny.ratEndAlgEquiv hf).symm⟩⟩

/-- **Ribet's dimension-divisibility criterion**: if `A` is of $\mathrm{GL}_2$-type with respect to
a number field `F`, `RatEnd A` is nontrivial and finite-dimensional over `ℚ`, and
`dim_ℚ (RatEnd A) ∣ [F : ℚ]`, then every `ℚ`-algebra homomorphism `ι : F →ₐ[ℚ] RatEnd A` is
bijective and `A` has full endomorphism field `F`. -/
theorem IsGL2TypeWith.hasFullEndomorphismField_of_finrank_dvd (h : IsGL2TypeWith A F)
    [Nontrivial (RatEnd A)] [Module.Finite ℚ (RatEnd A)]
    (hdvd : Module.finrank ℚ (RatEnd A) ∣ Module.finrank ℚ F) :
    (∀ ι : F →ₐ[ℚ] RatEnd A, Function.Bijective ι) ∧ HasFullEndomorphismField A F := by
  have hle_right : Module.finrank ℚ (RatEnd A) ≤ Module.finrank ℚ F :=
    Nat.le_of_dvd Module.finrank_pos hdvd
  have hbij : ∀ ι : F →ₐ[ℚ] RatEnd A, Function.Bijective ι := fun ι ↦ by
    have hinj : Function.Injective ι := ι.toRingHom.injective
    have heq : Module.finrank ℚ F = Module.finrank ℚ (RatEnd A) :=
      le_antisymm (LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) hinj) hle_right
    have hsurj : Function.Surjective ι.toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
    exact ⟨hinj, hsurj⟩
  obtain ⟨ι₀⟩ := h.2
  exact ⟨hbij, h.1, ⟨AlgEquiv.ofBijective ι₀ (hbij ι₀)⟩⟩

end GL2TypeAPI

/-- `IsGL2Type` is preserved along any isogeny `A ⟶ B`. -/
theorem AreIsogenous.isGL2Type {A B : AbelianVariety K} (hAB : AreIsogenous A B)
    (hA : IsGL2Type A) : IsGL2Type B :=
  let ⟨_, _, _, hF⟩ := hA
  (hAB.isGL2TypeWith hF).isGL2Type

/-- `IsGL2Type` is an isogeny invariant. -/
theorem AreIsogenous.isGL2Type_iff {A B : AbelianVariety K} (hAB : AreIsogenous A B) :
    IsGL2Type A ↔ IsGL2Type B :=
  ⟨hAB.isGL2Type, fun ⟨F, _, _, hF⟩ ↦ ((hAB.isGL2TypeWith_iff (F := F)).mpr hF).isGL2Type⟩

end GL2Type

end

end PaperLib.AlgebraicGeometry.AbelianVariety

/-! ### Albert classification predicates on finite-dimensional $\mathbb{Q}$-division algebras -/

namespace PaperLib.Algebra

noncomputable section

section AlbertClassification

private lemma center_eq_top_of_field_algEquiv {D E : Type u} [DivisionRing D] [Algebra ℚ D]
    [Field E] [Algebra ℚ E] (e : E ≃ₐ[ℚ] D) : Subalgebra.center ℚ D = ⊤ := by
  ext x
  simp only [Subalgebra.mem_center_iff, Algebra.mem_top, iff_true]
  intro y
  calc
    y * x = e (e.symm y * e.symm x) := by simp
    _ = e (e.symm x * e.symm y) := by rw [mul_comm]
    _ = x * y := by simp

private lemma not_isTotallyReal_and_isCMField (Z : Type u) [Field Z] [NumberField Z]
    (htr : NumberField.IsTotallyReal Z) (hcm : NumberField.IsCMField Z) : False := by
  have : NumberField.IsTotallyComplex Z := NumberField.IsCMField.isTotallyComplex Z
  have h0 : Module.finrank ℚ Z = 0 := by
    rw [NumberField.IsTotallyReal.finrank, NumberField.IsTotallyComplex.nrRealPlaces_eq_zero]
  exact (Module.finrank_pos (R := ℚ) (M := Z)).ne' h0

section Predicates

variable (D : Type u) [DivisionRing D] [Algebra ℚ D] (g : ℕ)

/-- **Albert Type I**: a $\mathbb{Q}$-division algebra `D` is of Albert Type I for dimension `g` if
`D` is isomorphic as a $\mathbb{Q}$-algebra to a totally real number field `E` with
`dim_ℚ D ∣ g`. -/
def IsAlbertTypeI : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : NumberField E),
    NumberField.IsTotallyReal E ∧ Nonempty (E ≃ₐ[ℚ] D) ∧ Module.finrank ℚ D ∣ g

/-- Definitional equality for `PaperLib.Algebra.IsAlbertTypeI`. -/
theorem isAlbertTypeI_def :
    IsAlbertTypeI D g =
      (∃ (E : Type u) (_ : Field E) (_ : NumberField E),
        NumberField.IsTotallyReal E ∧ Nonempty (E ≃ₐ[ℚ] D) ∧ Module.finrank ℚ D ∣ g) := by
  rw [IsAlbertTypeI]

@[grind =]
theorem isAlbertTypeI_iff :
    IsAlbertTypeI D g ↔
      ∃ (E : Type u) (_ : Field E) (_ : NumberField E),
        NumberField.IsTotallyReal E ∧ Nonempty (E ≃ₐ[ℚ] D) ∧ Module.finrank ℚ D ∣ g := Iff.rfl

/-- **Albert Type II or III**: a $\mathbb{Q}$-division algebra `D` is of Albert Type II or III for
dimension `g` if its center is isomorphic to a totally real number field `Z` with
`dim_ℚ D = 4 [Z : ℚ]` and `2 [Z : ℚ] ∣ g`. -/
def IsAlbertTypeIIOrIII : Prop :=
  ∃ (Z : Type u) (_ : Field Z) (_ : NumberField Z),
    NumberField.IsTotallyReal Z ∧ Nonempty (Z ≃ₐ[ℚ] Subalgebra.center ℚ D) ∧
      Module.finrank ℚ D = 4 * Module.finrank ℚ Z ∧ 2 * Module.finrank ℚ Z ∣ g

/-- Definitional equality for `PaperLib.Algebra.IsAlbertTypeIIOrIII`. -/
theorem isAlbertTypeIIOrIII_def :
    IsAlbertTypeIIOrIII D g =
      (∃ (Z : Type u) (_ : Field Z) (_ : NumberField Z),
        NumberField.IsTotallyReal Z ∧ Nonempty (Z ≃ₐ[ℚ] Subalgebra.center ℚ D) ∧
          Module.finrank ℚ D = 4 * Module.finrank ℚ Z ∧ 2 * Module.finrank ℚ Z ∣ g) := by
  rw [IsAlbertTypeIIOrIII]

@[grind =]
theorem isAlbertTypeIIOrIII_iff :
    IsAlbertTypeIIOrIII D g ↔
      ∃ (Z : Type u) (_ : Field Z) (_ : NumberField Z),
        NumberField.IsTotallyReal Z ∧ Nonempty (Z ≃ₐ[ℚ] Subalgebra.center ℚ D) ∧
          Module.finrank ℚ D = 4 * Module.finrank ℚ Z ∧ 2 * Module.finrank ℚ Z ∣ g := Iff.rfl

/-- **Albert Type IV**: a $\mathbb{Q}$-division algebra `D` is of Albert Type IV for dimension `g`
if its center is isomorphic to a CM number field `Z` and there exists `d ≥ 1` with
`dim_ℚ D = d² [Z : ℚ]` and `d² [Z : ℚ] ∣ 2g`. -/
def IsAlbertTypeIV : Prop :=
  ∃ (Z : Type u) (_ : Field Z) (_ : NumberField Z) (d : ℕ),
    1 ≤ d ∧ NumberField.IsCMField Z ∧ Nonempty (Z ≃ₐ[ℚ] Subalgebra.center ℚ D) ∧
      Module.finrank ℚ D = d ^ 2 * Module.finrank ℚ Z ∧ d ^ 2 * Module.finrank ℚ Z ∣ 2 * g

/-- Definitional equality for `PaperLib.Algebra.IsAlbertTypeIV`. -/
theorem isAlbertTypeIV_def :
    IsAlbertTypeIV D g =
      (∃ (Z : Type u) (_ : Field Z) (_ : NumberField Z) (d : ℕ),
        1 ≤ d ∧ NumberField.IsCMField Z ∧ Nonempty (Z ≃ₐ[ℚ] Subalgebra.center ℚ D) ∧
          Module.finrank ℚ D = d ^ 2 * Module.finrank ℚ Z ∧
          d ^ 2 * Module.finrank ℚ Z ∣ 2 * g) := by
  rw [IsAlbertTypeIV]

@[grind =]
theorem isAlbertTypeIV_iff :
    IsAlbertTypeIV D g ↔
      ∃ (Z : Type u) (_ : Field Z) (_ : NumberField Z) (d : ℕ),
        1 ≤ d ∧ NumberField.IsCMField Z ∧ Nonempty (Z ≃ₐ[ℚ] Subalgebra.center ℚ D) ∧
          Module.finrank ℚ D = d ^ 2 * Module.finrank ℚ Z ∧
          d ^ 2 * Module.finrank ℚ Z ∣ 2 * g := Iff.rfl

/-- Albert Type I and Albert Type II/III are mutually exclusive. -/
theorem not_isAlbertTypeI_and_typeIIOrIII : ¬ (IsAlbertTypeI D g ∧ IsAlbertTypeIIOrIII D g) := by
  rintro ⟨⟨E, _, _, -, ⟨eE⟩, -⟩, ⟨Z, _, _, -, ⟨eZ⟩, hdim4, -⟩⟩
  have eCenter : Subalgebra.center ℚ D ≃ₐ[ℚ] D :=
    (Subalgebra.equivOfEq _ _ (center_eq_top_of_field_algEquiv eE)).trans Subalgebra.topEquiv
  have hfin : Module.finrank ℚ Z = Module.finrank ℚ D := (eZ.trans eCenter).toLinearEquiv.finrank_eq
  have hpos : 0 < Module.finrank ℚ Z := Module.finrank_pos
  omega

/-- Albert Type I and Albert Type IV are mutually exclusive. -/
theorem not_isAlbertTypeI_and_typeIV : ¬ (IsAlbertTypeI D g ∧ IsAlbertTypeIV D g) := by
  rintro ⟨⟨E, _, _, htrE, ⟨eE⟩, -⟩, ⟨Z, _, _, _, -, hcmZ, ⟨eZ⟩, -, -⟩⟩
  have eCenter : Subalgebra.center ℚ D ≃ₐ[ℚ] D :=
    (Subalgebra.equivOfEq _ _ (center_eq_top_of_field_algEquiv eE)).trans Subalgebra.topEquiv
  have htrZ : NumberField.IsTotallyReal Z :=
    @NumberField.IsTotallyReal.ofRingEquiv E _ Z _ htrE
      ((eE.trans eCenter.symm).trans eZ.symm).toRingEquiv
  exact not_isTotallyReal_and_isCMField Z htrZ hcmZ

/-- Albert Type II/III and Albert Type IV are mutually exclusive. -/
theorem not_isAlbertTypeIIOrIII_and_typeIV : ¬ (IsAlbertTypeIIOrIII D g ∧ IsAlbertTypeIV D g) := by
  rintro ⟨⟨Z₁, _, _, htr₁, ⟨e₁⟩, -, -⟩, ⟨Z₂, _, _, _, -, hcm₂, ⟨e₂⟩, -, -⟩⟩
  have htr₂ : NumberField.IsTotallyReal Z₂ :=
    @NumberField.IsTotallyReal.ofRingEquiv Z₁ _ Z₂ _ htr₁ (e₁.trans e₂.symm).toRingEquiv
  exact not_isTotallyReal_and_isCMField Z₂ htr₂ hcm₂

end Predicates

/-! ### Concrete witnesses for the Albert classification types -/

/-- Concrete Albert Type I witness: `ℚ` is of Albert Type I for dimension `1`. -/
theorem isAlbertTypeI_rat_one : IsAlbertTypeI ℚ 1 :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, ⟨AlgEquiv.refl⟩, by simp⟩

/-- Non-tautology witness: `ℚ` is not of Albert Type II/III for dimension `1`. -/
theorem not_isAlbertTypeIIOrIII_rat_one : ¬ IsAlbertTypeIIOrIII ℚ 1 :=
  fun h ↦ not_isAlbertTypeI_and_typeIIOrIII ℚ 1 ⟨isAlbertTypeI_rat_one, h⟩

/-- Non-tautology witness: `ℚ` is not of Albert Type IV for dimension `1`. -/
theorem not_isAlbertTypeIV_rat_one : ¬ IsAlbertTypeIV ℚ 1 :=
  fun h ↦ not_isAlbertTypeI_and_typeIV ℚ 1 ⟨isAlbertTypeI_rat_one, h⟩

/-- Concrete Albert Type IV witness: the Gaussian rational field `CyclotomicField 4 ℚ` is of Albert
Type IV for dimension `1`. -/
theorem isAlbertTypeIV_cyclotomicField_four_one : IsAlbertTypeIV (CyclotomicField 4 ℚ) 1 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hcm : NumberField.IsCMField (CyclotomicField 4 ℚ) :=
    IsCyclotomicExtension.Rat.isCMField (CyclotomicField 4 ℚ) (S := {4}) ⟨4, rfl, by decide⟩
  have hfin : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide))]
    decide
  have htop : Subalgebra.center ℚ (CyclotomicField 4 ℚ) = ⊤ :=
    center_eq_top_of_field_algEquiv (AlgEquiv.refl : CyclotomicField 4 ℚ ≃ₐ[ℚ] _)
  have eCenter : CyclotomicField 4 ℚ ≃ₐ[ℚ] Subalgebra.center ℚ (CyclotomicField 4 ℚ) :=
    Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq ⊤ _ htop.symm)
  exact ⟨CyclotomicField 4 ℚ, inferInstance, inferInstance, 1, le_rfl, hcm, ⟨eCenter⟩, by simp,
    by rw [hfin]; decide⟩

/-- Non-tautology witness: `CyclotomicField 4 ℚ` is not of Albert Type I for dimension `1`. -/
theorem not_isAlbertTypeI_cyclotomicField_four_one : ¬ IsAlbertTypeI (CyclotomicField 4 ℚ) 1 :=
  fun h ↦ not_isAlbertTypeI_and_typeIV (CyclotomicField 4 ℚ) 1
    ⟨h, isAlbertTypeIV_cyclotomicField_four_one⟩

/-- Non-tautology witness: `CyclotomicField 4 ℚ` is not of Albert Type II/III for dimension `1`. -/
theorem not_isAlbertTypeIIOrIII_cyclotomicField_four_one :
    ¬ IsAlbertTypeIIOrIII (CyclotomicField 4 ℚ) 1 :=
  fun h ↦ not_isAlbertTypeIIOrIII_and_typeIV (CyclotomicField 4 ℚ) 1
    ⟨h, isAlbertTypeIV_cyclotomicField_four_one⟩

/-- Concrete Albert Type II/III witness: Hamilton's rational quaternion division algebra
`QuaternionAlgebra ℚ (-1) 0 (-1)` (`Quaternion ℚ`) is of Albert Type II/III for dimension `2`. -/
theorem isAlbertTypeIIOrIII_quaternion_rat_two : IsAlbertTypeIIOrIII (Quaternion ℚ) 2 := by
  have hcentral : Algebra.IsCentral ℚ (Quaternion ℚ) :=
    TauCeti.QuaternionAlgebra.isCentral_of_j_sq_ne_zero_or_discr_ne_zero
      (K := ℚ) (a := (-1 : ℚ)) (b := 0) (c := (-1 : ℚ)) (Or.inl (by norm_num))
  have hbot : Subalgebra.center ℚ (Quaternion ℚ) = ⊥ := Algebra.IsCentral.center_eq_bot ℚ _
  have eCenter : ℚ ≃ₐ[ℚ] Subalgebra.center ℚ (Quaternion ℚ) :=
    (Algebra.botEquiv ℚ (Quaternion ℚ)).symm.trans (Subalgebra.equivOfEq ⊥ _ hbot.symm)
  refine ⟨ℚ, inferInstance, inferInstance, inferInstance, ⟨eCenter⟩, ?_, ?_⟩
  · rw [Quaternion.finrank_eq_four, Module.finrank_self, mul_one]
  · rw [Module.finrank_self, mul_one]

/-- Non-tautology witness: `Quaternion ℚ` is not of Albert Type I for dimension `2`. -/
theorem not_isAlbertTypeI_quaternion_rat_two : ¬ IsAlbertTypeI (Quaternion ℚ) 2 :=
  fun h ↦ not_isAlbertTypeI_and_typeIIOrIII (Quaternion ℚ) 2
    ⟨h, isAlbertTypeIIOrIII_quaternion_rat_two⟩

/-- Non-tautology witness: `Quaternion ℚ` is not of Albert Type IV for dimension `2`. -/
theorem not_isAlbertTypeIV_quaternion_rat_two : ¬ IsAlbertTypeIV (Quaternion ℚ) 2 :=
  fun h ↦ not_isAlbertTypeIIOrIII_and_typeIV (Quaternion ℚ) 2
    ⟨isAlbertTypeIIOrIII_quaternion_rat_two, h⟩

end AlbertClassification

end

end PaperLib.Algebra

/-! ### The $\mathrm{GL}_2$-type endomorphism trichotomy and scheme-theoretic witnesses -/

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open scoped Hom

noncomputable section

section Trichotomy

/-- **$\mathrm{GL}_2$-type endomorphism trichotomy**: let `A` be an abelian variety over `ℚ` of
$\mathrm{GL}_2$-type with respect to a number field `F`, and write
`D := RatEnd (A.baseChange (AlgebraicClosure ℚ))`. Assuming base change `RatEnd A →ₐ[ℚ] D` is
injective, that when `A` is geometrically simple `D` is a division ring classified by Albert's
list, and that Albert Type IV is excluded (e.g. by Shimura's theorem for `[F : ℚ] ≥ 2`), then one
of three mutually exclusive alternatives holds:
1. `A` is not geometrically simple;
2. `A` is geometrically simple and `D` is of Albert Type II or III;
3. `A` is geometrically simple, `D` is of Albert Type I, `F` is totally real, `A` has full
   endomorphism field `F`, and `RatEnd A ≃ₐ[ℚ] D`. -/
theorem gl2Type_endomorphism_trichotomy (A : AbelianVariety ℚ)
    (F : Type v) [Field F] [NumberField F] (hgl2 : IsGL2TypeWith A F)
    (hbc : Function.Injective (RatEnd.baseChange A (AlgebraicClosure ℚ)))
    (hdiv : IsGeometricallySimple A →
      ∀ x : RatEnd (A.baseChange (AlgebraicClosure ℚ)), IsUnit x ∨ x = 0)
    (halbert : ∀ (hgs : IsGeometricallySimple A),
      let _ := @DivisionRing.ofIsUnitOrEqZero _
        (hgl2.nontrivial_ratEnd_baseChange (AlgebraicClosure ℚ)) inferInstance (hdiv hgs)
      PaperLib.Algebra.IsAlbertTypeI
        (RatEnd (A.baseChange (AlgebraicClosure ℚ))) (Module.finrank ℚ F) ∨
      PaperLib.Algebra.IsAlbertTypeIIOrIII
        (RatEnd (A.baseChange (AlgebraicClosure ℚ))) (Module.finrank ℚ F) ∨
      PaperLib.Algebra.IsAlbertTypeIV
        (RatEnd (A.baseChange (AlgebraicClosure ℚ))) (Module.finrank ℚ F))
    (hnoIV : ∀ (hgs : IsGeometricallySimple A),
      let _ := @DivisionRing.ofIsUnitOrEqZero _
        (hgl2.nontrivial_ratEnd_baseChange (AlgebraicClosure ℚ)) inferInstance (hdiv hgs)
      ¬ PaperLib.Algebra.IsAlbertTypeIV
        (RatEnd (A.baseChange (AlgebraicClosure ℚ))) (Module.finrank ℚ F)) :
    ¬ IsGeometricallySimple A ∨
    (∃ (hgs : IsGeometricallySimple A),
      let _ := @DivisionRing.ofIsUnitOrEqZero _
        (hgl2.nontrivial_ratEnd_baseChange (AlgebraicClosure ℚ)) inferInstance (hdiv hgs)
      PaperLib.Algebra.IsAlbertTypeIIOrIII
        (RatEnd (A.baseChange (AlgebraicClosure ℚ))) (Module.finrank ℚ F)) ∨
    (∃ (hgs : IsGeometricallySimple A),
      let _ := @DivisionRing.ofIsUnitOrEqZero _
        (hgl2.nontrivial_ratEnd_baseChange (AlgebraicClosure ℚ)) inferInstance (hdiv hgs)
      PaperLib.Algebra.IsAlbertTypeI
        (RatEnd (A.baseChange (AlgebraicClosure ℚ))) (Module.finrank ℚ F) ∧
        NumberField.IsTotallyReal F ∧ HasFullEndomorphismField A F ∧
        Nonempty (RatEnd A ≃ₐ[ℚ] RatEnd (A.baseChange (AlgebraicClosure ℚ)))) := by
  by_cases hgs : IsGeometricallySimple A
  · let D := RatEnd (A.baseChange (AlgebraicClosure ℚ))
    let bc : RatEnd A →ₐ[ℚ] D := RatEnd.baseChange A (AlgebraicClosure ℚ)
    let _ := @DivisionRing.ofIsUnitOrEqZero _
      (hgl2.nontrivial_ratEnd_baseChange (AlgebraicClosure ℚ)) inferInstance (hdiv hgs)
    rcases halbert hgs with hI | hII | hIV
    · right; right
      refine ⟨hgs, hI, ?_⟩
      obtain ⟨E, _, _, htrE, ⟨eE⟩, hdvdD⟩ := hI
      have hfinD : Module.Finite ℚ D := Module.Finite.equiv eE.toLinearEquiv
      have hle_DF : Module.finrank ℚ D ≤ Module.finrank ℚ F :=
        Nat.le_of_dvd Module.finrank_pos hdvdD
      have hntA : Nontrivial (RatEnd A) := hgl2.nontrivial_ratEnd
      have hfinA : Module.Finite ℚ (RatEnd A) := Module.Finite.of_injective bc.toLinearMap hbc
      obtain ⟨ι⟩ := hgl2.2
      have hι_inj : Function.Injective ι := ι.toRingHom.injective
      have hle_FA := LinearMap.finrank_le_finrank_of_injective (f := ι.toLinearMap) hι_inj
      have hle_AD := LinearMap.finrank_le_finrank_of_injective (f := bc.toLinearMap) hbc
      have heq_FA : Module.finrank ℚ F = Module.finrank ℚ (RatEnd A) := by omega
      have heq_AD : Module.finrank ℚ (RatEnd A) = Module.finrank ℚ D := by omega
      let eFA : F ≃ₐ[ℚ] RatEnd A := AlgEquiv.ofBijective ι
        ⟨hι_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := ι.toLinearMap) heq_FA).mp hι_inj⟩
      let eAD : RatEnd A ≃ₐ[ℚ] D := AlgEquiv.ofBijective bc
        ⟨hbc, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := bc.toLinearMap) heq_AD).mp hbc⟩
      have htrF : NumberField.IsTotallyReal F :=
        @NumberField.IsTotallyReal.ofRingEquiv E _ F _ htrE
          ((eE.trans eAD.symm).trans eFA.symm).toRingEquiv
      exact ⟨htrF, ⟨hgl2.1, ⟨eFA⟩⟩, ⟨eAD⟩⟩
    · exact Or.inr (Or.inl ⟨hgs, hII⟩)
    · exact False.elim (hnoIV hgs hIV)
  · exact Or.inl hgs

end Trichotomy

/-! ### Matrix endomorphisms on `A.prod A` and genuine scheme-theoretic witnesses -/

section MatrixEndomorphismsAndWitnesses

variable {K : Type u} [Field K]

private def prodProj (A : AbelianVariety K) : Fin 2 → (A.prod A ⟶ A)
  | ⟨0, _⟩ => prod.fst A A
  | ⟨1, _⟩ => prod.snd A A

private def prodIncl (A : AbelianVariety K) : Fin 2 → (A ⟶ A.prod A)
  | ⟨0, _⟩ => prod.inl A A
  | ⟨1, _⟩ => prod.inr A A

private lemma prodIncl_comp_prodProj (A : AbelianVariety K) (i j : Fin 2) :
    prodIncl A i ≫ prodProj A j = if i = j then 𝟙 A else 1 := by
  fin_cases i <;> fin_cases j <;>
    simp [prodIncl, prodProj, prod.inl_fst, prod.inl_snd, prod.inr_fst, prod.inr_snd]

private def prodMatrixUnit (A : AbelianVariety K) (i j : Fin 2) : AbelianVariety.End (A.prod A) :=
  End.ofHom (prodProj A j ≫ prodIncl A i)

private lemma prodMatrixUnit_mul (A : AbelianVariety K) (i j k l : Fin 2) :
    prodMatrixUnit A i j * prodMatrixUnit A k l =
      if j = k then prodMatrixUnit A i l else 0 := by
  apply AbelianVariety.End.ext
  rw [End.toHom_mul]
  dsimp only [prodMatrixUnit]
  rw [End.toHom_ofHom, End.toHom_ofHom, Category.assoc, ← Category.assoc (prodIncl A k),
    prodIncl_comp_prodProj]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hkj : k ≠ j := Ne.symm hjk; simp [hjk, hkj]

private lemma prodMatrixUnit_diag_sum (A : AbelianVariety K) :
    prodMatrixUnit A 0 0 + prodMatrixUnit A 1 1 = 1 := by
  apply AbelianVariety.End.ext
  rw [End.toHom_add, End.toHom_one]
  dsimp only [prodMatrixUnit, prodProj, prodIncl]
  rw [End.toHom_ofHom, End.toHom_ofHom]
  apply prod.hom_ext <;> simp

/-- Canonical `ℚ`-algebra homomorphism `M₂(ℚ) →ₐ[ℚ] RatEnd (A.prod A)` sending a `2 × 2` rational
matrix `M` to `∑ i j, M i j ⊗ₜ e_{i, j}` in `RatEnd (A.prod A)`. -/
def matrixRatEndHom (A : AbelianVariety K) :
    Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] RatEnd (A.prod A) where
  toFun M := ∑ i : Fin 2, ∑ j : Fin 2, M i j ⊗ₜ[ℤ] prodMatrixUnit A i j
  map_one' := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne h01,
      Matrix.one_apply_ne h10, zero_tmul, add_zero, zero_add, ← tmul_add, prodMatrixUnit_diag_sum]
    rfl
  map_mul' M N := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, Matrix.mul_apply, add_tmul, add_mul, mul_add,
      Algebra.TensorProduct.tmul_mul_tmul, prodMatrixUnit_mul]
    simp only [↓reduceIte, h01, h10, tmul_zero, add_zero, zero_add]
    abel
  map_zero' := by simp
  map_add' _ _ := by simp only [Matrix.add_apply, add_tmul, Finset.sum_add_distrib]
  commutes' q := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.one_apply_eq, Matrix.one_apply_ne h01, Matrix.one_apply_ne h10, mul_one, mul_zero,
      zero_tmul, add_zero, zero_add, ← tmul_add, prodMatrixUnit_diag_sum]
    change q ⊗ₜ[ℤ] (1 : AbelianVariety.End (A.prod A)) =
      q • ((1 : ℚ) ⊗ₜ[ℤ] (1 : AbelianVariety.End (A.prod A)))
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Defining formula for `matrixRatEndHom`. -/
theorem matrixRatEndHom_def (A : AbelianVariety K) (M : Matrix (Fin 2) (Fin 2) ℚ) :
    matrixRatEndHom A M =
      (M 0 0 ⊗ₜ[ℤ] End.ofHom (prod.fst A A ≫ prod.inl A A) +
        M 0 1 ⊗ₜ[ℤ] End.ofHom (prod.snd A A ≫ prod.inl A A)) +
      (M 1 0 ⊗ₜ[ℤ] End.ofHom (prod.fst A A ≫ prod.inr A A) +
        M 1 1 ⊗ₜ[ℤ] End.ofHom (prod.snd A A ≫ prod.inr A A)) := by
  rw [matrixRatEndHom]
  simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Fin.sum_univ_two]
  rfl

private def coordEndLinear (A : AbelianVariety K) (i j : Fin 2) :
    AbelianVariety.End (A.prod A) →ₗ[ℤ] AbelianVariety.End A :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun g ↦ End.ofHom (prodIncl A j ≫ g.toHom ≫ prodProj A i)
      map_zero' := by apply AbelianVariety.End.ext; simp
      map_add' := fun _ _ ↦ by apply AbelianVariety.End.ext; simp [Hom.mul_comp, Hom.comp_mul] }

private lemma coordEndLinear_prodMatrixUnit (A : AbelianVariety K) (i j a b : Fin 2) :
    coordEndLinear A i j (prodMatrixUnit A a b) = if a = i ∧ b = j then 1 else 0 := by
  apply AbelianVariety.End.ext
  dsimp only [coordEndLinear, prodMatrixUnit, AddMonoidHom.toIntLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [End.toHom_ofHom, End.toHom_ofHom, Category.assoc,
    ← Category.assoc (prodIncl A j), prodIncl_comp_prodProj, prodIncl_comp_prodProj]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

/-- Whenever `RatEnd A` is nontrivial, the matrix embedding `matrixRatEndHom A` is injective. -/
theorem matrixRatEndHom_injective (A : AbelianVariety K) [Nontrivial (RatEnd A)] :
    Function.Injective (matrixRatEndHom A) := by
  rw [injective_iff_map_eq_zero]
  intro M hM
  ext i j
  let coord : RatEnd (A.prod A) →ₗ[ℚ] RatEnd A :=
    TensorProduct.AlgebraTensorModule.map LinearMap.id (coordEndLinear A i j)
  have hzero : coord (matrixRatEndHom A M) = 0 := by rw [hM, map_zero]
  have hcalc : coord (matrixRatEndHom A M) = algebraMap ℚ (RatEnd A) (M i j) := by
    change coord (∑ a : Fin 2, ∑ b : Fin 2, M a b ⊗ₜ[ℤ] prodMatrixUnit A a b) = _
    rw [map_sum]
    simp_rw [map_sum]
    have hterm : ∀ a b : Fin 2,
        coord (M a b ⊗ₜ[ℤ] prodMatrixUnit A a b) =
          if a = i ∧ b = j then M a b ⊗ₜ[ℤ] (1 : AbelianVariety.End A) else 0 := fun a b ↦ by
      change M a b ⊗ₜ[ℤ] coordEndLinear A i j (prodMatrixUnit A a b) = _
      rw [coordEndLinear_prodMatrixUnit]
      split_ifs <;> simp
    simp_rw [hterm]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  rw [hcalc] at hzero
  exact (algebraMap ℚ (RatEnd A)).injective (hzero.trans (map_zero _).symm)

/-- Every elliptic curve `W.toAbelianVariety` over any field `K` is of $\mathrm{GL}_2$-type with
respect to `ℚ`. -/
theorem isGL2TypeWith_toAbelianVariety_rat (W : WeierstrassCurve K) [W.IsElliptic] :
    IsGL2TypeWith W.toAbelianVariety ℚ :=
  ⟨by rw [W.dim_toAbelianVariety, Module.finrank_self]; rfl,
    ⟨Algebra.ofId ℚ (RatEnd W.toAbelianVariety)⟩⟩

/-- Every elliptic curve `W.toAbelianVariety` over any field `K` is of $\mathrm{GL}_2$-type. -/
theorem isGL2Type_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    IsGL2Type W.toAbelianVariety :=
  (isGL2TypeWith_toAbelianVariety_rat W).isGL2Type

variable (K) in
/-- The trivial zero-dimensional abelian variety `trivial K` is not of $\mathrm{GL}_2$-type. -/
theorem not_isGL2Type_trivial : ¬ IsGL2Type (trivial K) :=
  fun ⟨_, _, _, hF⟩ ↦ hF.dim_ne_zero (dim_trivial K)

/-- **Genuine scheme-theoretic separation witness on $E \times E$ over $\mathbb{Q}$**: for the
elliptic curve $W : Y^2 = X^3 - X$ over $\mathbb{Q}$ with $E = W^{\mathrm{ab}}$, the abelian
surface $E \times E$ has dimension $2$, is not geometrically simple, admits an injective
$\mathbb{Q}$-algebra homomorphism $M_2(\mathbb{Q}) \hookrightarrow \mathrm{End}^0_{\mathbb{Q}}(E
\times E)$, and is of $\mathrm{GL}_2$-type with respect to $\mathbb{Q}(\zeta_4)$ yet does **not**
have full endomorphism field $\mathbb{Q}(\zeta_4)$ (because
$\mathrm{End}^0_{\mathbb{Q}}(E \times E)$ is noncommutative). -/
theorem exists_elliptic_prod_isGL2TypeWith_not_hasFullEndomorphismField :
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
    ∃ (hW : W.IsElliptic),
      let E : AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
      (E.prod E).dim = 2 ∧
      ¬ IsGeometricallySimple (E.prod E) ∧
      (∃ φ : Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] RatEnd (E.prod E), Function.Injective φ) ∧
      IsGL2TypeWith (E.prod E) (CyclotomicField 4 ℚ) ∧
      ¬ HasFullEndomorphismField (E.prod E) (CyclotomicField 4 ℚ) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ ≠ 0 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hW : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  let E : AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
  have hdimE : E.dim = 1 := @WeierstrassCurve.dim_toAbelianVariety ℚ _ W hW
  have hdim2 : (E.prod E).dim = 2 := by rw [dim_prod, hdimE]; rfl
  have hnotgs : ¬ IsGeometricallySimple (E.prod E) :=
    not_isGeometricallySimple_prod_of_dim_ne_zero (by rw [hdimE]; exact one_ne_zero)
      (by rw [hdimE]; exact one_ne_zero)
  have hntE : Nontrivial (RatEnd E) := @nontrivial_ratEnd_toAbelianVariety ℚ _ W hW
  have hinjMat : Function.Injective (matrixRatEndHom E) := matrixRatEndHom_injective E
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hfinCyc : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide))]
    decide
  let J : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  have hJsq : J ^ 2 + 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, sq, Matrix.mul_apply]
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  let pb := hζ.powerBasis ℚ
  have hmin : minpoly ℚ pb.gen = Polynomial.X ^ 2 + 1 := by
    rw [IsPrimitiveRoot.powerBasis_gen,
      ← hζ.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat (by decide))]
    have h4 : Polynomial.cyclotomic (2 ^ (1 + 1)) ℚ =
        ∑ i ∈ Finset.range 2, (Polynomial.X ^ 2) ^ i := by
      simpa using Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) Nat.prime_two (n := 1)
    simpa [Finset.sum_range_succ, add_comm] using h4
  have haevalJ : Polynomial.aeval J (minpoly ℚ pb.gen) = 0 := by
    rw [hmin, map_add, map_pow, Polynomial.aeval_X, map_one]; exact hJsq
  let ψ : CyclotomicField 4 ℚ →ₐ[ℚ] RatEnd (E.prod E) :=
    (matrixRatEndHom E).comp (pb.lift J haevalJ)
  have hgl2 : IsGL2TypeWith (E.prod E) (CyclotomicField 4 ℚ) :=
    ⟨by rw [hdim2, hfinCyc]; rfl, ⟨ψ⟩⟩
  have hnotFull : ¬ HasFullEndomorphismField (E.prod E) (CyclotomicField 4 ℚ) := by
    rintro ⟨-, ⟨e⟩⟩
    let A0 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let B0 : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    have hcomm : matrixRatEndHom E A0 * matrixRatEndHom E B0 =
        matrixRatEndHom E B0 * matrixRatEndHom E A0 := by
      calc
        matrixRatEndHom E A0 * matrixRatEndHom E B0 =
            e (e.symm (matrixRatEndHom E A0) * e.symm (matrixRatEndHom E B0)) := by simp
        _ = e (e.symm (matrixRatEndHom E B0) * e.symm (matrixRatEndHom E A0)) := by rw [mul_comm]
        _ = matrixRatEndHom E B0 * matrixRatEndHom E A0 := by simp
    have hAB : A0 * B0 = B0 * A0 := hinjMat (by rw [map_mul, map_mul, hcomm])
    have h00 := congrFun (congrFun hAB 0) 0
    simp [A0, B0, Matrix.mul_apply] at h00
  exact ⟨hW, hdim2, hnotgs, ⟨matrixRatEndHom E, hinjMat⟩, hgl2, hnotFull⟩

end MatrixEndomorphismsAndWitnesses

end

end PaperLib.AlgebraicGeometry.AbelianVariety
