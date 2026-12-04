/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Kaehler.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts

import PaperLib.AlgebraicGeometry.IntersectionNumber.Bezout.Hypersurface
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality

/-!
# Standard Affine Charts, Overlap Transitions, and Laurent Kähler Pullbacks on `ℙ²_K`

Over a field `K`, this module constructs the standard affine open charts `Uᵢ = D₊(Zᵢ)`
(`i : Fin 3`) on `projectiveSpace K 2` via the isomorphism
`Proj (Sym_K K³) ≅ projectiveSpace K 2`, identifies their coordinate rings with `K[T₀, T₁]`
and the overlap `U₀ ∩ U₁` with the principal localization `D_{U₁}(x) = D_{U₀}(u)`, establishes
the chart transition identities `u · x = 1` and `v = y · u`, and provides the formal Laurent
derivative derivation `d/dT` on `K[T, T⁻¹]` and Kähler differential pullback used to detect
nonvanishing residues on `ℙ²_K` under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.projTwoSymSubmodule`, `PaperLib.AlgebraicGeometry.projTwoSym`,
  `PaperLib.AlgebraicGeometry.projTwoSymIso`, `PaperLib.AlgebraicGeometry.projTwoSymCoord`,
  `PaperLib.AlgebraicGeometry.projTwoSymBasicOpen`,
  `PaperLib.AlgebraicGeometry.projPlaneChartOpen`,
  `PaperLib.AlgebraicGeometry.projPlaneChartAffineOpen`,
  `PaperLib.AlgebraicGeometry.projPlaneChartOverlap`,
  `PaperLib.AlgebraicGeometry.projPlaneChartOverlapAffineOpen`.
- `PaperLib.AlgebraicGeometry.projPlaneChartPullbackRingEquiv`,
  `PaperLib.AlgebraicGeometry.projPlaneChartRingEquiv`,
  `PaperLib.AlgebraicGeometry.projPlaneChartAlgEquiv`,
  `PaperLib.AlgebraicGeometry.projTwoSymChartSection`,
  `PaperLib.AlgebraicGeometry.projPlaneCoordU₀`, `PaperLib.AlgebraicGeometry.projPlaneCoordV₀`,
  `PaperLib.AlgebraicGeometry.projPlaneCoordX₁`, `PaperLib.AlgebraicGeometry.projPlaneCoordY₁`.
- `PaperLib.AlgebraicGeometry.laurentDeriv`, `PaperLib.AlgebraicGeometry.laurentPullbackMap`.

## Main results

- `PaperLib.AlgebraicGeometry.projPlaneChartOverlap_eq_basicOpen_X₁`,
  `PaperLib.AlgebraicGeometry.projPlaneChartOverlap_eq_basicOpen_U₀`,
  `PaperLib.AlgebraicGeometry.isLocalization_projPlaneChartOverlap_X₁`,
  `PaperLib.AlgebraicGeometry.res_projPlaneCoordU₀_mul_res_projPlaneCoordX₁`,
  `PaperLib.AlgebraicGeometry.res_projPlaneCoordV₀_eq`.
- `PaperLib.AlgebraicGeometry.kaehler_chart_basis_decomp`,
  `PaperLib.AlgebraicGeometry.laurentPullbackMap_smul_D`,
  `PaperLib.AlgebraicGeometry.coeff_neg_of_aeval_T_one`,
  `PaperLib.AlgebraicGeometry.coeff_neg_one_T_neg_two_mul_aeval`.

## References

- R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer (1977),
  Ch. II, §§2, 5, 8, doi:10.1007/978-1-4757-3849-0.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry HomogeneousLocalization

universe u

namespace PaperLib.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

section ProjSymCharts

/-- The graded symmetric algebra `Sym_K (Fin 3 → K)` underlying `Proj (Sym_K K³)`. -/
abbrev projTwoSymSubmodule (K : Type u) [Field K] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 3 → K)

/-- The scheme `Proj (Sym_K (Fin 3 → K))` isomorphic to `projectiveSpace K 2`. -/
abbrev projTwoSym (K : Type u) [Field K] : Scheme.{u} := Proj (projTwoSymSubmodule K)

/-- Canonical isomorphism `Proj (Sym_K (Fin 3 → K)) ≅ projectiveSpace K 2`. -/
abbrev projTwoSymIso (K : Type u) [Field K] : projTwoSym K ≅ projectiveSpace K 2 :=
  projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 3))

/-- The `i`-th homogeneous coordinate `Zᵢ` in `Sym_K (Fin 3 → K)`. -/
def projTwoSymCoord (K : Type u) [Field K] (i : Fin 3) : SymmetricAlgebra K (Fin 3 → K) :=
  SymmetricAlgebra.ι K (Fin 3 → K) (Pi.basisFun K (Fin 3) i)

/-- Each coordinate `projTwoSymCoord K i` is homogeneous of degree `1`. -/
theorem projTwoSymCoord_mem (K : Type u) [Field K] (i : Fin 3) :
    projTwoSymCoord K i ∈ projTwoSymSubmodule K 1 :=
  TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule K (Fin 3 → K) _

private noncomputable def symToMvGraded (K : Type u) [Field K] :
    projTwoSymSubmodule K →+*ᵍ MvPolynomial.homogeneousSubmodule (Fin 3) K where
  toRingHom := (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3))).toRingHom
  map_mem {d x} hx := (MvPolynomial.mem_homogeneousSubmodule d _).mpr
    ((SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Fin 3 → K)
      (Pi.basisFun K (Fin 3)) d x).mpr hx)

private lemma symToMvGraded_symCoord (K : Type u) [Field K] (i : Fin 3) :
    symToMvGraded K (projTwoSymCoord K i) = MvPolynomial.X i := by
  change SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3))
    (SymmetricAlgebra.ι K (Fin 3 → K) (Pi.basisFun K (Fin 3) i)) = MvPolynomial.X i
  rw [← SymmetricAlgebra.equivMvPolynomial_symm_X (Pi.basisFun K (Fin 3)) i,
    AlgEquiv.apply_symm_apply]

private lemma symToMvGraded_bijective (K : Type u) [Field K] :
    Function.Bijective (symToMvGraded K) :=
  (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3))).bijective

private noncomputable def symAwayMapToMv (K : Type u) [Field K] (i : Fin 3) :
    Away (projTwoSymSubmodule K) (projTwoSymCoord K i) →+*
      Away (MvPolynomial.homogeneousSubmodule (Fin 3) K)
        (symToMvGraded K (projTwoSymCoord K i)) :=
  Away.map (symToMvGraded K) (projTwoSymCoord K i)

private lemma symAwayMapToMv_bijective (K : Type u) [Field K] (i : Fin 3) :
    Function.Bijective (symAwayMapToMv K i) := by
  let hf := projTwoSymCoord_mem K i
  let hf' : symToMvGraded K (projTwoSymCoord K i) ∈
      MvPolynomial.homogeneousSubmodule (Fin 3) K 1 :=
    Graded.map_mem (symToMvGraded K) hf
  refine ⟨fun z₁ z₂ hz ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨m₁, p₁, hp₁, rfl⟩ := Away.mk_surjective _ hf z₁
    obtain ⟨m₂, p₂, hp₂, rfl⟩ := Away.mk_surjective _ hf z₂
    have hv := congrArg val ((Away.map_mk _ _ hf m₁ p₁ hp₁).symm.trans
      (hz.trans (Away.map_mk _ _ hf m₂ p₂ hp₂)))
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hv
    obtain ⟨⟨_, k, rfl⟩, hc⟩ := hv
    apply val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨projTwoSymCoord K i ^ k, k, rfl⟩, ?_⟩
    exact (symToMvGraded_bijective K).1 (by simpa only [map_mul, map_pow] using hc)
  · obtain ⟨m, q, hq, rfl⟩ := Away.mk_surjective _ hf' w
    obtain ⟨p, rfl⟩ := (symToMvGraded_bijective K).2 q
    have hp : p ∈ projTwoSymSubmodule K (m • 1) := by
      have hm := (MvPolynomial.mem_homogeneousSubmodule (m • 1) _).mp hq
      exact (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Fin 3 → K)
        (Pi.basisFun K (Fin 3)) (m • 1) p).mp hm
    exact ⟨Away.mk _ hf m p hp, Away.map_mk _ _ hf _ _ _⟩

private def awayEqEquiv {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {f g : A} (hfg : f = g) :
    Away 𝒜 f ≃+* Away 𝒜 g := by
  subst hfg; exact RingEquiv.refl _

private lemma awayEqEquiv_mk {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {f g : A} (hfg : f = g)
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) {m : ℕ} {p q : A} (hpq : p = q)
    (hp : p ∈ 𝒜 (m • 1)) (hq : q ∈ 𝒜 (m • 1)) :
    awayEqEquiv hfg (Away.mk 𝒜 hf m p hp) = Away.mk 𝒜 hg m q hq := by
  subst hfg; subst hpq; rfl

private noncomputable def symAwayEquivMv (K : Type u) [Field K] (i : Fin 3) :
    Away (projTwoSymSubmodule K) (projTwoSymCoord K i) ≃ₐ[K] MvPolynomial (Fin 2) K :=
  let e1 := RingEquiv.ofBijective (symAwayMapToMv K i) (symAwayMapToMv_bijective K i)
  let e2 := awayEqEquiv (𝒜 := MvPolynomial.homogeneousSubmodule (Fin 3) K)
    (symToMvGraded_symCoord K i)
  let e3 := (_root_.TauCeti.AlgebraicGeometry.projectiveHypersurface.awayEquivDehomogenize
    (R := K) (n := 2) i).toRingEquiv
  AlgEquiv.ofRingEquiv (f := (e1.trans e2).trans e3) fun r ↦ by
    have hr : algebraMap K (Away (projTwoSymSubmodule K) (projTwoSymCoord K i)) r =
        Away.mk (projTwoSymSubmodule K) (projTwoSymCoord_mem K i) 0
          ((algebraMap K (projTwoSymSubmodule K 0) r : projTwoSymSubmodule K 0) :
            SymmetricAlgebra K (Fin 3 → K))
          (algebraMap K (projTwoSymSubmodule K 0) r).2 := by
      apply val_injective
      change ((fromZeroRingHom (projTwoSymSubmodule K) (Submonoid.powers (projTwoSymCoord K i)))
        (algebraMap K (projTwoSymSubmodule K 0) r)).val = _
      rw [val_fromZeroRingHom, Away.val_mk, ← Localization.mk_one_eq_algebraMap]
      exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
    have h1 : e1 (Away.mk (projTwoSymSubmodule K) (projTwoSymCoord_mem K i) 0
          ((algebraMap K (projTwoSymSubmodule K 0) r : projTwoSymSubmodule K 0) :
            SymmetricAlgebra K (Fin 3 → K))
          (algebraMap K (projTwoSymSubmodule K 0) r).2) =
        Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) K)
          (Graded.map_mem (symToMvGraded K) (projTwoSymCoord_mem K i)) 0
          (MvPolynomial.C r) ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_C _ r)) := by
      refine (Away.map_mk (symToMvGraded K) (projTwoSymCoord K i)
        (projTwoSymCoord_mem K i) 0 _ _).trans ?_
      apply val_injective; rw [Away.val_mk, Away.val_mk]
      congr 1
      change (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3)))
        (algebraMap K (SymmetricAlgebra K (Fin 3 → K)) r) = MvPolynomial.C r
      rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
    have h2 : e2 (Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) K)
          (Graded.map_mem (symToMvGraded K) (projTwoSymCoord_mem K i)) 0
          (MvPolynomial.C r) ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_C _ r))) =
        Away.mk (MvPolynomial.homogeneousSubmodule (Fin 3) K)
          ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).mpr
            (MvPolynomial.isHomogeneous_X K i)) 0
          (MvPolynomial.C r) ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_C _ r)) :=
      awayEqEquiv_mk (symToMvGraded_symCoord K i) _ _ rfl _ _
    change e3 (e2 (e1 (algebraMap K _ r))) = algebraMap K _ r
    rw [hr, h1, h2]
    change _root_.TauCeti.AlgebraicGeometry.projectiveHypersurface.awayEquivDehomogenize i _ = _
    rw [_root_.TauCeti.AlgebraicGeometry.projectiveHypersurface.awayEquivDehomogenize_mk]
    change TauCeti.dehomogenize i (algebraMap K (MvPolynomial (Fin 3) K) r) =
      algebraMap K (MvPolynomial (Fin 2) K) r
    exact AlgHom.commutes (TauCeti.dehomogenize i) r

private lemma symAwayEquivMv_symm_X (K : Type u) [Field K] (i : Fin 3) (j : Fin 2) :
    (symAwayEquivMv K i).symm (MvPolynomial.X j) =
      Away.mk (projTwoSymSubmodule K) (projTwoSymCoord_mem K i) 1
        (projTwoSymCoord K (i.succAbove j))
        (by simpa only [one_smul] using projTwoSymCoord_mem K (i.succAbove j)) := by
  apply (symAwayEquivMv K i).injective
  refine (AlgEquiv.apply_symm_apply _ _).trans (Eq.symm ?_)
  change (_root_.TauCeti.AlgebraicGeometry.projectiveHypersurface.awayEquivDehomogenize i)
      (awayEqEquiv (symToMvGraded_symCoord K i)
        (Away.map (symToMvGraded K) (projTwoSymCoord K i)
          (Away.mk (projTwoSymSubmodule K) (projTwoSymCoord_mem K i) 1
            (projTwoSymCoord K (i.succAbove j))
            (by simpa only [one_smul] using projTwoSymCoord_mem K (i.succAbove j))))) =
    MvPolynomial.X j
  rw [Away.map_mk, awayEqEquiv_mk (symToMvGraded_symCoord K i)
    (Graded.map_mem (symToMvGraded K) (projTwoSymCoord_mem K i))
    ((MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i)).mpr
      (MvPolynomial.isHomogeneous_X K i))
    (symToMvGraded_symCoord K (i.succAbove j)) _
    ((MvPolynomial.mem_homogeneousSubmodule (1 • 1) (MvPolynomial.X (i.succAbove j))).mpr
      (MvPolynomial.isHomogeneous_X K (i.succAbove j))),
    _root_.TauCeti.AlgebraicGeometry.projectiveHypersurface.awayEquivDehomogenize_mk,
    TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove]

/-- The standard basic open `D₊(Zᵢ)` on `projTwoSym K`. -/
abbrev projTwoSymBasicOpen (K : Type u) [Field K] (i : Fin 3) : (projTwoSym K).Opens :=
  Proj.basicOpen (projTwoSymSubmodule K) (projTwoSymCoord K i)

/-- The `i`-th standard affine chart `Uᵢ` on `projectiveSpace K 2`, obtained by pulling back
`D₊(Zᵢ)` along `(projTwoSymIso K).inv`. -/
abbrev projPlaneChartOpen (K : Type u) [Field K] (i : Fin 3) : (projectiveSpace K 2).Opens :=
  (projTwoSymIso K).inv ⁻¹ᵁ projTwoSymBasicOpen K i

/-- Ring equivalence `Γ(ℙ²_K, e⁻¹(V)) ≃+* Γ(Proj(Sym_K K³), V)` induced by `projTwoSymIso K`. -/
def projPlaneChartPullbackRingEquiv (K : Type u) [Field K] (V : (projTwoSym K).Opens) :
    Γ(projectiveSpace K 2, (projTwoSymIso K).inv ⁻¹ᵁ V) ≃+* Γ(projTwoSym K, V) := by
  let U : (projectiveSpace K 2).Opens := (projTwoSymIso K).inv ⁻¹ᵁ V
  have hpre : (projTwoSymIso K).hom ⁻¹ᵁ U = V := by
    dsimp only [U]; rw [← Scheme.Hom.comp_preimage, (projTwoSymIso K).hom_inv_id]; rfl
  let f : Γ(projectiveSpace K 2, U) →+* Γ(projTwoSym K, V) :=
    ((projTwoSymIso K).hom.appLE U V hpre.ge).hom
  let g : Γ(projTwoSym K, V) →+* Γ(projectiveSpace K 2, U) :=
    ((projTwoSymIso K).inv.appLE V U le_rfl).hom
  have hfg : ∀ x, g (f x) = x := fun x ↦ by
    have hcomp := (Scheme.Hom.appLE_comp_appLE (projTwoSymIso K).inv (projTwoSymIso K).hom
      U V U hpre.ge le_rfl).symm
    have hid : ∀ {φ : projectiveSpace K 2 ⟶ projectiveSpace K 2} (hφ : φ = 𝟙 _)
        (e : U ≤ φ ⁻¹ᵁ U), φ.appLE U U e = 𝟙 _ := by
      intro φ hφ e; subst hφ; exact (Scheme.Hom.appLE_eq_app (𝟙 _)).trans (Scheme.Hom.id_app U)
    rw [hid (projTwoSymIso K).inv_hom_id] at hcomp
    exact ConcreteCategory.congr_hom hcomp.symm x
  have hgf : ∀ y, f (g y) = y := fun y ↦ by
    have hcomp := (Scheme.Hom.appLE_comp_appLE (projTwoSymIso K).hom (projTwoSymIso K).inv
      V U V le_rfl hpre.ge).symm
    have hid : ∀ {φ : projTwoSym K ⟶ projTwoSym K} (hφ : φ = 𝟙 _)
        (e : V ≤ φ ⁻¹ᵁ V), φ.appLE V V e = 𝟙 _ := by
      intro φ hφ e; subst hφ; exact (Scheme.Hom.appLE_eq_app (𝟙 _)).trans (Scheme.Hom.id_app V)
    rw [hid (projTwoSymIso K).hom_inv_id] at hcomp
    exact ConcreteCategory.congr_hom hcomp.symm y
  exact
    { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf
      map_mul' := fun x y ↦ map_mul f x y, map_add' := fun x y ↦ map_add f x y }

/-- Forward evaluation of `projPlaneChartPullbackRingEquiv K V` as `appLE`. -/
theorem projPlaneChartPullbackRingEquiv_apply (K : Type u) [Field K] (V : (projTwoSym K).Opens)
    (x : Γ(projectiveSpace K 2, (projTwoSymIso K).inv ⁻¹ᵁ V)) :
    projPlaneChartPullbackRingEquiv K V x =
      ((projTwoSymIso K).hom.appLE ((projTwoSymIso K).inv ⁻¹ᵁ V) V (by
        rw [← Scheme.Hom.comp_preimage, (projTwoSymIso K).hom_inv_id]; rfl)).hom x := by
  dsimp only [projPlaneChartPullbackRingEquiv]; rfl

/-- Inverse evaluation of `projPlaneChartPullbackRingEquiv K V` as `appLE`. -/
theorem projPlaneChartPullbackRingEquiv_symm_apply (K : Type u) [Field K]
    (V : (projTwoSym K).Opens) (y : Γ(projTwoSym K, V)) :
    (projPlaneChartPullbackRingEquiv K V).symm y =
      ((projTwoSymIso K).inv.appLE V ((projTwoSymIso K).inv ⁻¹ᵁ V) le_rfl).hom y := by
  dsimp only [projPlaneChartPullbackRingEquiv]; rfl

private lemma chartPullbackRingEquiv_commutes (K : Type u) [Field K] (V : (projTwoSym K).Opens)
    (r : K) :
    projPlaneChartPullbackRingEquiv K V
      (((projectiveSpace K 2).baseRingToStructurePresheaf K).app
        (op ((projTwoSymIso K).inv ⁻¹ᵁ V)) r) =
      ((projTwoSym K).baseRingToStructurePresheaf K).app (op V) r := by
  let U : (projectiveSpace K 2).Opens := (projTwoSymIso K).inv ⁻¹ᵁ V
  have hpre : (projTwoSymIso K).hom ⁻¹ᵁ U = V := by
    dsimp only [U]; rw [← Scheme.Hom.comp_preimage, (projTwoSymIso K).hom_inv_id]; rfl
  have hover : (projTwoSymIso K).hom ≫ (projectiveSpace K 2 ↘ Spec (.of K)) =
      (projTwoSym K ↘ Spec (.of K)) :=
    comp_over (projTwoSymIso K).hom (Spec (.of K))
  change ((projTwoSymIso K).hom.appLE U V hpre.ge)
    (((projectiveSpace K 2).baseRingToStructurePresheaf K).app (op U) r) =
    ((projTwoSym K).baseRingToStructurePresheaf K).app (op V) r
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE,
    Scheme.baseRingToStructurePresheaf_app_eq_appLE]
  have hc1 := Scheme.Hom.appLE_comp_appLE (projTwoSymIso K).hom
    (projectiveSpace K 2 ↘ Spec (.of K)) ⊤ U V
    (le_top.trans (projectiveSpace K 2 ↘ Spec (.of K)).preimage_top.ge) hpre.ge
  have hc2 : ∀ {f₁ f₂ : projTwoSym K ⟶ Spec (.of K)} (hf : f₁ = f₂)
      (e₁ : V ≤ f₁ ⁻¹ᵁ ⊤) (e₂ : V ≤ f₂ ⁻¹ᵁ ⊤), f₁.appLE ⊤ V e₁ = f₂.appLE ⊤ V e₂ := by
    intro f₁ f₂ hf e₁ e₂; subst hf; rfl
  have hc : (projectiveSpace K 2 ↘ Spec (.of K)).appLE ⊤ U
        (le_top.trans (projectiveSpace K 2 ↘ Spec (.of K)).preimage_top.ge) ≫
      (projTwoSymIso K).hom.appLE U V hpre.ge =
      (projTwoSym K ↘ Spec (.of K)).appLE ⊤ V
        (le_top.trans (projTwoSym K ↘ Spec (.of K)).preimage_top.ge) :=
    hc1.trans (hc2 hover _ _)
  exact ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso (.of K)).inv ≫ ·) hc) r

private noncomputable def projChartRingEquiv (K : Type u) [Field K] (i : Fin 3) :
    Γ(projTwoSym K, projTwoSymBasicOpen K i) ≃+* MvPolynomial (Fin 2) K :=
  let eIso := Proj.basicOpenIsoAway (projTwoSymSubmodule K) (projTwoSymCoord K i)
    (projTwoSymCoord_mem K i) Nat.one_pos
  eIso.commRingCatIsoToRingEquiv.symm.trans (symAwayEquivMv K i).toRingEquiv

private lemma projChartRingEquiv_commutes (K : Type u) [Field K] (i : Fin 3) (r : K) :
    projChartRingEquiv K i
        (((projTwoSym K).baseRingToStructurePresheaf K).app (op (projTwoSymBasicOpen K i)) r) =
      algebraMap K (MvPolynomial (Fin 2) K) r := by
  let eIso := Proj.basicOpenIsoAway (projTwoSymSubmodule K) (projTwoSymCoord K i)
    (projTwoSymCoord_mem K i) Nat.one_pos
  have hval : ((projTwoSym K).baseRingToStructurePresheaf K).app (op (projTwoSymBasicOpen K i)) r =
      eIso.hom (algebraMap K (Away (projTwoSymSubmodule K) (projTwoSymCoord K i)) r) := by
    have hhom : eIso.hom (algebraMap K (Away (projTwoSymSubmodule K) (projTwoSymCoord K i)) r) =
        Proj.awayToSection (projTwoSymSubmodule K) (projTwoSymCoord K i)
          (algebraMap K (Away (projTwoSymSubmodule K) (projTwoSymCoord K i)) r) :=
      ConcreteCategory.congr_hom
        (Proj.basicOpenIsoAway_hom (projTwoSymSubmodule K) (projTwoSymCoord K i)
          (projTwoSymCoord_mem K i) Nat.one_pos) _
    rw [hhom]
    refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
    have hL : ((((projTwoSym K).baseRingToStructurePresheaf K).app
          (op (projTwoSymBasicOpen K i)) r).1 x).val =
        Localization.mk (algebraMap K (SymmetricAlgebra K (Fin 3 → K)) r) 1 := by
      rw [Scheme.baseRingToStructurePresheaf_app]
      exact TauCeti.SymmetricAlgebra.val_baseRingToGlobalSections_apply r
        (⟨x.1, trivial⟩ : (⊤ : (projTwoSym K).Opens))
    have hmk : algebraMap K (Away (projTwoSymSubmodule K) (projTwoSymCoord K i)) r =
        Away.mk (projTwoSymSubmodule K) (projTwoSymCoord_mem K i) 0
          ((algebraMap K (projTwoSymSubmodule K 0) r : projTwoSymSubmodule K 0) :
            SymmetricAlgebra K (Fin 3 → K))
          (algebraMap K (projTwoSymSubmodule K 0) r).2 := by
      apply val_injective
      change ((fromZeroRingHom (projTwoSymSubmodule K) (Submonoid.powers (projTwoSymCoord K i)))
        (algebraMap K (projTwoSymSubmodule K 0) r)).val = _
      rw [val_fromZeroRingHom, Away.val_mk, ← Localization.mk_one_eq_algebraMap]
      exact congrArg (Localization.mk _) (Subtype.ext (pow_zero _).symm)
    have hR : ((Proj.awayToSection (projTwoSymSubmodule K) (projTwoSymCoord K i)
          (algebraMap K (Away (projTwoSymSubmodule K) (projTwoSymCoord K i)) r)).1 x).val =
        Localization.mk (algebraMap K (SymmetricAlgebra K (Fin 3 → K)) r) 1 := by
      rw [hmk]
      exact (Proj.val_awayToSection_mk_apply (projTwoSymCoord_mem K i) 0 _ _
        ⟨x.1, x.2⟩).trans (congrArg (Localization.mk _) (Subtype.ext (pow_zero _)))
    exact hL.trans hR.symm
  dsimp only [projChartRingEquiv, RingEquiv.trans_apply]
  change (symAwayEquivMv K i) (eIso.commRingCatIsoToRingEquiv.symm _) = _
  rw [hval]
  have hid : eIso.commRingCatIsoToRingEquiv.symm (eIso.hom (algebraMap K _ r)) =
      algebraMap K _ r := eIso.commRingCatIsoToRingEquiv.symm_apply_apply _
  rw [hid, AlgEquiv.commutes]

/-- Ring equivalence `Γ(ℙ²_K, projPlaneChartOpen K i) ≃+* MvPolynomial (Fin 2) K` identifying
the `i`-th standard affine chart of `projectiveSpace K 2` with the affine plane `𝔸²_K`. -/
def projPlaneChartRingEquiv (K : Type u) [Field K] (i : Fin 3) :
    Γ(projectiveSpace K 2, projPlaneChartOpen K i) ≃+* MvPolynomial (Fin 2) K :=
  (projPlaneChartPullbackRingEquiv K (projTwoSymBasicOpen K i)).trans (projChartRingEquiv K i)

/-- Compatibility of `projPlaneChartRingEquiv K i` with the `K`-algebra structure map. -/
theorem projPlaneChartRingEquiv_commutes (K : Type u) [Field K] (i : Fin 3) (r : K) :
    projPlaneChartRingEquiv K i
        (((projectiveSpace K 2).baseRingToStructurePresheaf K).app
          (op (projPlaneChartOpen K i)) r) =
      algebraMap K (MvPolynomial (Fin 2) K) r := by
  dsimp only [projPlaneChartRingEquiv, RingEquiv.trans_apply]
  rw [chartPullbackRingEquiv_commutes, projChartRingEquiv_commutes]

/-- The ratio section `Z_{i.succAbove j} / Zᵢ` on `D₊(Zᵢ) ⊆ projTwoSym K`. -/
def projTwoSymChartSection (K : Type u) [Field K] (i : Fin 3) (j : Fin 2) :
    Γ(projTwoSym K, projTwoSymBasicOpen K i) :=
  Proj.awayToSection (projTwoSymSubmodule K) (projTwoSymCoord K i)
    (Away.mk (projTwoSymSubmodule K) (projTwoSymCoord_mem K i) 1
      (projTwoSymCoord K (i.succAbove j))
      (by simpa only [one_smul] using projTwoSymCoord_mem K (i.succAbove j)))

/-- Pointwise homogeneous-localization formula for `projTwoSymChartSection`. -/
theorem val_projTwoSymChartSection_apply (K : Type u) [Field K] (i : Fin 3) (j : Fin 2)
    (x : projTwoSymBasicOpen K i) :
    ((projTwoSymChartSection K i j).1 x).val =
      Localization.mk (projTwoSymCoord K (i.succAbove j)) ⟨projTwoSymCoord K i, x.2⟩ :=
  (Proj.val_awayToSection_mk_apply (projTwoSymCoord_mem K i) 1 _ _ x).trans
    (by simp only [pow_one])

/-- `projPlaneChartRingEquiv` sends the `j`-th polynomial indeterminate to the pullback of
`projTwoSymChartSection K i j`. -/
theorem projPlaneChartRingEquiv_symm_X (K : Type u) [Field K] (i : Fin 3) (j : Fin 2) :
    (projPlaneChartRingEquiv K i).symm (MvPolynomial.X j) =
      (projPlaneChartPullbackRingEquiv K (projTwoSymBasicOpen K i)).symm
        (projTwoSymChartSection K i j) := by
  dsimp only [projPlaneChartRingEquiv, projChartRingEquiv, projTwoSymChartSection]
  rw [RingEquiv.symm_trans_apply]
  congr 1
  rw [RingEquiv.symm_trans_apply]
  change (Proj.basicOpenIsoAway (projTwoSymSubmodule K) (projTwoSymCoord K i)
      (projTwoSymCoord_mem K i) Nat.one_pos).commRingCatIsoToRingEquiv
      ((symAwayEquivMv K i).symm (MvPolynomial.X j)) = _
  rw [symAwayEquivMv_symm_X]
  exact ConcreteCategory.congr_hom
    (Proj.basicOpenIsoAway_hom (projTwoSymSubmodule K) (projTwoSymCoord K i)
      (projTwoSymCoord_mem K i) Nat.one_pos) _

end ProjSymCharts

section ProjPlaneChartsAndOverlap

/-- Each standard chart `projPlaneChartOpen K i` of `projectiveSpace K 2` is affine. -/
theorem isAffineOpen_projPlaneChartOpen (K : Type u) [Field K] (i : Fin 3) :
    IsAffineOpen (projPlaneChartOpen K i) :=
  (Proj.isAffineOpen_basicOpen (projTwoSymSubmodule K) (projTwoSymCoord K i)
    (projTwoSymCoord_mem K i) Nat.one_pos).preimage_of_isIso (projTwoSymIso K).inv

/-- The `i`-th standard chart `projPlaneChartOpen K i` bundled as an element of
`(projectiveSpace K 2).affineOpens`. -/
abbrev projPlaneChartAffineOpen (K : Type u) [Field K] (i : Fin 3) :
    (projectiveSpace K 2).affineOpens :=
  ⟨projPlaneChartOpen K i, isAffineOpen_projPlaneChartOpen K i⟩

/-- `K`-algebra equivalence `Γ(ℙ²_K, projPlaneChartOpen K i) ≃ₐ[K] MvPolynomial (Fin 2) K`. -/
def projPlaneChartAlgEquiv (K : Type u) [Field K] (i : Fin 3) :
    @AlgEquiv K Γ(projectiveSpace K 2, projPlaneChartOpen K i) (MvPolynomial (Fin 2) K) _ _ _
      (((projectiveSpace K 2).baseRingToStructurePresheaf K).app
        (op (projPlaneChartOpen K i))).hom.toAlgebra _ :=
  let : Algebra K Γ(projectiveSpace K 2, projPlaneChartOpen K i) :=
    (((projectiveSpace K 2).baseRingToStructurePresheaf K).app
      (op (projPlaneChartOpen K i))).hom.toAlgebra
  AlgEquiv.ofRingEquiv (f := projPlaneChartRingEquiv K i)
    (projPlaneChartRingEquiv_commutes K i)

/-- The underlying ring equivalence of `projPlaneChartAlgEquiv K i` is
`projPlaneChartRingEquiv K i`. -/
@[simp] theorem projPlaneChartAlgEquiv_toRingEquiv (K : Type u) [Field K] (i : Fin 3) :
    @AlgEquiv.toRingEquiv K Γ(projectiveSpace K 2, projPlaneChartOpen K i)
        (MvPolynomial (Fin 2) K) _ _ _
        (((projectiveSpace K 2).baseRingToStructurePresheaf K).app
          (op (projPlaneChartOpen K i))).hom.toAlgebra _
        (projPlaneChartAlgEquiv K i) =
      projPlaneChartRingEquiv K i := by
  dsimp only [projPlaneChartAlgEquiv]; rfl

/-- The coordinate ring `Γ(ℙ²_K, projPlaneChartOpen K i)` is an integral domain. -/
theorem isDomain_projPlaneChartOpen (K : Type u) [Field K] (i : Fin 3) :
    IsDomain Γ(projectiveSpace K 2, projPlaneChartOpen K i) :=
  (projPlaneChartRingEquiv K i).injective.isDomain (projPlaneChartRingEquiv K i).toRingHom

/-- The first affine coordinate `u = Z₁ / Z₀` on `U₀ = projPlaneChartOpen K 0`. -/
def projPlaneCoordU₀ (K : Type u) [Field K] :
    Γ(projectiveSpace K 2, projPlaneChartOpen K 0) :=
  (projPlaneChartRingEquiv K 0).symm (MvPolynomial.X 0)

/-- The second affine coordinate `v = Z₂ / Z₀` on `U₀ = projPlaneChartOpen K 0`. -/
def projPlaneCoordV₀ (K : Type u) [Field K] :
    Γ(projectiveSpace K 2, projPlaneChartOpen K 0) :=
  (projPlaneChartRingEquiv K 0).symm (MvPolynomial.X 1)

/-- The first affine coordinate `x = Z₀ / Z₁` on `U₁ = projPlaneChartOpen K 1`. -/
def projPlaneCoordX₁ (K : Type u) [Field K] :
    Γ(projectiveSpace K 2, projPlaneChartOpen K 1) :=
  (projPlaneChartRingEquiv K 1).symm (MvPolynomial.X 0)

/-- The second affine coordinate `y = Z₂ / Z₁` on `U₁ = projPlaneChartOpen K 1`. -/
def projPlaneCoordY₁ (K : Type u) [Field K] :
    Γ(projectiveSpace K 2, projPlaneChartOpen K 1) :=
  (projPlaneChartRingEquiv K 1).symm (MvPolynomial.X 1)

/-- `projPlaneChartRingEquiv K 0` sends `projPlaneCoordU₀ K` to `X 0`. -/
@[simp] theorem projPlaneChartRingEquiv_coordU₀ (K : Type u) [Field K] :
    projPlaneChartRingEquiv K 0 (projPlaneCoordU₀ K) = MvPolynomial.X 0 :=
  (projPlaneChartRingEquiv K 0).apply_symm_apply _

/-- `projPlaneChartRingEquiv K 0` sends `projPlaneCoordV₀ K` to `X 1`. -/
@[simp] theorem projPlaneChartRingEquiv_coordV₀ (K : Type u) [Field K] :
    projPlaneChartRingEquiv K 0 (projPlaneCoordV₀ K) = MvPolynomial.X 1 :=
  (projPlaneChartRingEquiv K 0).apply_symm_apply _

/-- `projPlaneChartRingEquiv K 1` sends `projPlaneCoordX₁ K` to `X 0`. -/
@[simp] theorem projPlaneChartRingEquiv_coordX₁ (K : Type u) [Field K] :
    projPlaneChartRingEquiv K 1 (projPlaneCoordX₁ K) = MvPolynomial.X 0 :=
  (projPlaneChartRingEquiv K 1).apply_symm_apply _

/-- `projPlaneChartRingEquiv K 1` sends `projPlaneCoordY₁ K` to `X 1`. -/
@[simp] theorem projPlaneChartRingEquiv_coordY₁ (K : Type u) [Field K] :
    projPlaneChartRingEquiv K 1 (projPlaneCoordY₁ K) = MvPolynomial.X 1 :=
  (projPlaneChartRingEquiv K 1).apply_symm_apply _

/-- `(projPlaneChartRingEquiv K 0).symm (X 0) = projPlaneCoordU₀ K`. -/
theorem projPlaneChartRingEquiv_symm_X_zero_zero (K : Type u) [Field K] :
    (projPlaneChartRingEquiv K 0).symm (MvPolynomial.X 0) = projPlaneCoordU₀ K := by
  dsimp only [projPlaneCoordU₀]

/-- `(projPlaneChartRingEquiv K 0).symm (X 1) = projPlaneCoordV₀ K`. -/
theorem projPlaneChartRingEquiv_symm_X_zero_one (K : Type u) [Field K] :
    (projPlaneChartRingEquiv K 0).symm (MvPolynomial.X 1) = projPlaneCoordV₀ K := by
  dsimp only [projPlaneCoordV₀]

/-- `(projPlaneChartRingEquiv K 1).symm (X 0) = projPlaneCoordX₁ K`. -/
theorem projPlaneChartRingEquiv_symm_X_one_zero (K : Type u) [Field K] :
    (projPlaneChartRingEquiv K 1).symm (MvPolynomial.X 0) = projPlaneCoordX₁ K := by
  dsimp only [projPlaneCoordX₁]

/-- `(projPlaneChartRingEquiv K 1).symm (X 1) = projPlaneCoordY₁ K`. -/
theorem projPlaneChartRingEquiv_symm_X_one_one (K : Type u) [Field K] :
    (projPlaneChartRingEquiv K 1).symm (MvPolynomial.X 1) = projPlaneCoordY₁ K := by
  dsimp only [projPlaneCoordY₁]

/-- The chart coordinate `projPlaneCoordX₁ K` is nonzero. -/
theorem projPlaneCoordX₁_ne_zero (K : Type u) [Field K] : projPlaneCoordX₁ K ≠ 0 := fun h ↦
  MvPolynomial.X_ne_zero (0 : Fin 2) (by
    have h1 := congrArg (projPlaneChartRingEquiv K 1) h
    rw [projPlaneCoordX₁, RingEquiv.apply_symm_apply, map_zero] at h1; exact h1)

/-- The overlap open `U₀₁ = U₀ ⊓ U₁` of the zeroth and first standard charts on `ℙ²_K`. -/
abbrev projPlaneChartOverlap (K : Type u) [Field K] : (projectiveSpace K 2).Opens :=
  projPlaneChartOpen K 0 ⊓ projPlaneChartOpen K 1

/-- The overlap `U₀₁ = U₀ ⊓ U₁` coincides with the basic open `D_{U₁}(x)` of `x = Z₀ / Z₁`. -/
theorem projPlaneChartOverlap_eq_basicOpen_X₁ (K : Type u) [Field K] :
    projPlaneChartOverlap K = (projectiveSpace K 2).basicOpen (projPlaneCoordX₁ K) := by
  have hcoord : projPlaneCoordX₁ K =
      ((projTwoSymIso K).inv.app (projTwoSymBasicOpen K 1)) (projTwoSymChartSection K 1 0) := by
    rw [projPlaneCoordX₁, projPlaneChartRingEquiv_symm_X]
    change ((projTwoSymIso K).inv.appLE (projTwoSymBasicOpen K 1)
      (projPlaneChartOpen K 1) le_rfl) _ = _
    rw [Scheme.Hom.appLE_eq_app]
  rw [hcoord, ← Scheme.Hom.preimage_basicOpen, projTwoSymChartSection,
    Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]
  change (projTwoSymIso K).inv ⁻¹ᵁ (projTwoSymBasicOpen K 0) ⊓
      (projTwoSymIso K).inv ⁻¹ᵁ (projTwoSymBasicOpen K 1) =
    (projTwoSymIso K).inv ⁻¹ᵁ (projTwoSymBasicOpen K 1 ⊓ projTwoSymBasicOpen K 0)
  rw [inf_comm]; rfl

/-- The overlap `U₀₁ = U₀ ⊓ U₁` coincides with the basic open `D_{U₀}(u)` of `u = Z₁ / Z₀`. -/
theorem projPlaneChartOverlap_eq_basicOpen_U₀ (K : Type u) [Field K] :
    projPlaneChartOverlap K = (projectiveSpace K 2).basicOpen (projPlaneCoordU₀ K) := by
  have hcoord : projPlaneCoordU₀ K =
      ((projTwoSymIso K).inv.app (projTwoSymBasicOpen K 0)) (projTwoSymChartSection K 0 0) := by
    rw [projPlaneCoordU₀, projPlaneChartRingEquiv_symm_X]
    change ((projTwoSymIso K).inv.appLE (projTwoSymBasicOpen K 0)
      (projPlaneChartOpen K 0) le_rfl) _ = _
    rw [Scheme.Hom.appLE_eq_app]
  rw [hcoord, ← Scheme.Hom.preimage_basicOpen, projTwoSymChartSection,
    Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]; rfl

/-- The overlap `projPlaneChartOverlap K` is affine. -/
theorem isAffineOpen_projPlaneChartOverlap (K : Type u) [Field K] :
    IsAffineOpen (projPlaneChartOverlap K) :=
  (projPlaneChartOverlap_eq_basicOpen_X₁ K).symm ▸
    (isAffineOpen_projPlaneChartOpen K 1).basicOpen (projPlaneCoordX₁ K)

/-- The overlap `projPlaneChartOverlap K` bundled in `(projectiveSpace K 2).affineOpens`. -/
abbrev projPlaneChartOverlapAffineOpen (K : Type u) [Field K] :
    (projectiveSpace K 2).affineOpens :=
  ⟨projPlaneChartOverlap K, isAffineOpen_projPlaneChartOverlap K⟩

/-- `Γ(ℙ²_K, U₀₁)` is the localization of `Γ(ℙ²_K, U₁)` away from `projPlaneCoordX₁ K`. -/
theorem isLocalization_projPlaneChartOverlap_X₁ (K : Type u) [Field K] :
    let : Algebra Γ(projectiveSpace K 2, projPlaneChartOpen K 1)
        Γ(projectiveSpace K 2, projPlaneChartOverlap K) :=
      ((projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_right : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1).op).hom.toAlgebra
    IsLocalization.Away (projPlaneCoordX₁ K)
      Γ(projectiveSpace K 2, projPlaneChartOverlap K) := by
  have hsub : projPlaneChartOverlap K = (projectiveSpace K 2).basicOpen (projPlaneCoordX₁ K) :=
    projPlaneChartOverlap_eq_basicOpen_X₁ K
  let U : (projectiveSpace K 2).Opens := projPlaneChartOpen K 1
  have hU : IsAffineOpen U := isAffineOpen_projPlaneChartOpen K 1
  have : ∀ (W : (projectiveSpace K 2).Opens)
      (hW : W = (projectiveSpace K 2).basicOpen (projPlaneCoordX₁ K)) (hle : W ≤ U),
      let : Algebra Γ(projectiveSpace K 2, U) Γ(projectiveSpace K 2, W) :=
        ((projectiveSpace K 2).presheaf.map (homOfLE hle).op).hom.toAlgebra
      IsLocalization.Away (projPlaneCoordX₁ K) Γ(projectiveSpace K 2, W) := by
    intro W hW hle; subst hW; exact hU.isLocalization_basicOpen (projPlaneCoordX₁ K)
  exact this (projPlaneChartOverlap K) hsub inf_le_right

private noncomputable abbrev overlapAlgFromChartOne (K : Type u) [Field K] :
    Algebra Γ(projectiveSpace K 2, projPlaneChartOpen K 1)
      Γ(projectiveSpace K 2, projPlaneChartOverlap K) :=
  ((projectiveSpace K 2).presheaf.map
    (homOfLE inf_le_right : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1).op).hom.toAlgebra

/-- The overlap coordinate ring `Γ(ℙ²_K, projPlaneChartOverlap K)` is an integral domain. -/
theorem isDomain_projPlaneChartOverlap (K : Type u) [Field K] :
    IsDomain Γ(projectiveSpace K 2, projPlaneChartOverlap K) := by
  let _ : IsDomain Γ(projectiveSpace K 2, projPlaneChartOpen K 1) :=
    isDomain_projPlaneChartOpen K 1
  let _ := overlapAlgFromChartOne K
  have _ : IsLocalization.Away (projPlaneCoordX₁ K)
      Γ(projectiveSpace K 2, projPlaneChartOverlap K) :=
    isLocalization_projPlaneChartOverlap_X₁ K
  refine IsLocalization.isDomain_of_le_nonZeroDivisors
    (R := Γ(projectiveSpace K 2, projPlaneChartOpen K 1))
    (M := Submonoid.powers (projPlaneCoordX₁ K)) _ ?_
  rintro _ ⟨n, rfl⟩
  exact pow_mem (mem_nonZeroDivisors_of_ne_zero (projPlaneCoordX₁_ne_zero K)) n

/-- Restriction from `U₁` to `U₀₁ = U₀ ⊓ U₁` is injective on regular functions. -/
theorem projPlaneChartOverlap_resRight_injective (K : Type u) [Field K] :
    Function.Injective ((projectiveSpace K 2).presheaf.map
      (homOfLE inf_le_right : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1).op).hom := by
  let _ : IsDomain Γ(projectiveSpace K 2, projPlaneChartOpen K 1) :=
    isDomain_projPlaneChartOpen K 1
  let _ := overlapAlgFromChartOne K
  have _ : IsLocalization.Away (projPlaneCoordX₁ K)
      Γ(projectiveSpace K 2, projPlaneChartOverlap K) :=
    isLocalization_projPlaneChartOverlap_X₁ K
  refine IsLocalization.injective (M := Submonoid.powers (projPlaneCoordX₁ K)) _ ?_
  rintro _ ⟨n, rfl⟩
  exact pow_mem (mem_nonZeroDivisors_of_ne_zero (projPlaneCoordX₁_ne_zero K)) n

/-- Restriction of a standard polynomial coordinate `(projPlaneChartRingEquiv K i).symm (X j)`
to an open `W ≤ Uᵢ` agrees with pulling back the restriction of `projTwoSymChartSection K i j`. -/
theorem pullback_projTwoSymChartSection_res (K : Type u) [Field K] (i : Fin 3) (j : Fin 2)
    {V : (projTwoSym K).Opens} (hV : V ≤ projTwoSymBasicOpen K i)
    {W : (projectiveSpace K 2).Opens} (hW : W ≤ (projTwoSymIso K).inv ⁻¹ᵁ V)
    (hWi : W ≤ projPlaneChartOpen K i) :
    (projectiveSpace K 2).presheaf.map (homOfLE hWi : W ⟶ projPlaneChartOpen K i).op
        ((projPlaneChartRingEquiv K i).symm (MvPolynomial.X j)) =
      ((projTwoSymIso K).inv.appLE V W hW).hom
        ((projTwoSym K).presheaf.map (homOfLE hV).op (projTwoSymChartSection K i j)) := by
  rw [projPlaneChartRingEquiv_symm_X]
  have h1 : (projTwoSymIso K).inv.appLE (projTwoSymBasicOpen K i) (projPlaneChartOpen K i)
        le_rfl ≫ (projectiveSpace K 2).presheaf.map (homOfLE hWi).op =
      (projTwoSym K).presheaf.map (homOfLE hV).op ≫ (projTwoSymIso K).inv.appLE V W hW := by
    rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  exact ConcreteCategory.congr_hom h1 (projTwoSymChartSection K i j)

/-- On `U₀₁ = U₀ ⊓ U₁`, the chart coordinates satisfy `u|_{U₀₁} · x|_{U₀₁} = 1`. -/
theorem res_projPlaneCoordU₀_mul_res_projPlaneCoordX₁ (K : Type u) [Field K] :
    (projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_left : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 0).op
        (projPlaneCoordU₀ K) *
      (projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_right : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1).op
        (projPlaneCoordX₁ K) = 1 := by
  have h0 := pullback_projTwoSymChartSection_res K 0 0
    (inf_le_left : projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ≤ _)
    (fun _ hx ↦ hx :
      projPlaneChartOverlap K ≤ (projTwoSymIso K).inv ⁻¹ᵁ
        (projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1))
    inf_le_left
  have h1 := pullback_projTwoSymChartSection_res K 1 0
    (inf_le_right : projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ≤ _)
    (fun _ hx ↦ hx :
      projPlaneChartOverlap K ≤ (projTwoSymIso K).inv ⁻¹ᵁ
        (projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1))
    inf_le_right
  have hmul : (projTwoSym K).presheaf.map (homOfLE inf_le_left :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
        (projTwoSymChartSection K 0 0) *
      (projTwoSym K).presheaf.map (homOfLE inf_le_right :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 1).op
        (projTwoSymChartSection K 1 0) = 1 := by
    refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
    have hm : (((((projTwoSym K).presheaf.map (homOfLE inf_le_left :
          projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
          (projTwoSymChartSection K 0 0) *
        (projTwoSym K).presheaf.map (homOfLE inf_le_right :
          projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 1).op
          (projTwoSymChartSection K 1 0))).1 x).val) =
        (((projTwoSym K).presheaf.map (homOfLE inf_le_left :
          projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
          (projTwoSymChartSection K 0 0)).1 x).val *
        (((projTwoSym K).presheaf.map (homOfLE inf_le_right :
          projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 1).op
          (projTwoSymChartSection K 1 0)).1 x).val := HomogeneousLocalization.val_mul _ _
    have h0v : (((projTwoSym K).presheaf.map (homOfLE inf_le_left :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
        (projTwoSymChartSection K 0 0)).1 x).val =
        Localization.mk (projTwoSymCoord K 1) ⟨projTwoSymCoord K 0, x.2.1⟩ :=
      (val_projTwoSymChartSection_apply K 0 0 ⟨x.1, x.2.1⟩).trans (by simp [Fin.succAbove])
    have h1v : (((projTwoSym K).presheaf.map (homOfLE inf_le_right :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 1).op
        (projTwoSymChartSection K 1 0)).1 x).val =
        Localization.mk (projTwoSymCoord K 0) ⟨projTwoSymCoord K 1, x.2.2⟩ :=
      (val_projTwoSymChartSection_apply K 1 0 ⟨x.1, x.2.2⟩).trans (by simp [Fin.succAbove])
    rw [hm, h0v, h1v, Localization.mk_mul]
    change Localization.mk _ _ = Localization.mk 1 1
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by
      simp only [OneMemClass.coe_one, Submonoid.coe_mul]; ring))
  change (projectiveSpace K 2).presheaf.map _
      ((projPlaneChartRingEquiv K 0).symm (MvPolynomial.X 0)) *
    (projectiveSpace K 2).presheaf.map _
      ((projPlaneChartRingEquiv K 1).symm (MvPolynomial.X 0)) = 1
  rw [h0, h1, ← map_mul, hmul, map_one]

/-- On `U₀₁ = U₀ ⊓ U₁`, the chart coordinates satisfy `v|_{U₀₁} = y|_{U₀₁} · u|_{U₀₁}`. -/
theorem res_projPlaneCoordV₀_eq (K : Type u) [Field K] :
    (projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_left : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 0).op
        (projPlaneCoordV₀ K) =
      (projectiveSpace K 2).presheaf.map
          (homOfLE inf_le_right : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1).op
          (projPlaneCoordY₁ K) *
        (projectiveSpace K 2).presheaf.map
          (homOfLE inf_le_left : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 0).op
          (projPlaneCoordU₀ K) := by
  have h01 := pullback_projTwoSymChartSection_res K 0 1
    (inf_le_left : projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ≤ _)
    (fun _ hx ↦ hx :
      projPlaneChartOverlap K ≤ (projTwoSymIso K).inv ⁻¹ᵁ
        (projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1))
    inf_le_left
  have h11 := pullback_projTwoSymChartSection_res K 1 1
    (inf_le_right : projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ≤ _)
    (fun _ hx ↦ hx :
      projPlaneChartOverlap K ≤ (projTwoSymIso K).inv ⁻¹ᵁ
        (projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1))
    inf_le_right
  have h00 := pullback_projTwoSymChartSection_res K 0 0
    (inf_le_left : projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ≤ _)
    (fun _ hx ↦ hx :
      projPlaneChartOverlap K ≤ (projTwoSymIso K).inv ⁻¹ᵁ
        (projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1))
    inf_le_left
  have heq : (projTwoSym K).presheaf.map (homOfLE inf_le_left :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
        (projTwoSymChartSection K 0 1) =
      (projTwoSym K).presheaf.map (homOfLE inf_le_right :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 1).op
        (projTwoSymChartSection K 1 1) *
      (projTwoSym K).presheaf.map (homOfLE inf_le_left :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
        (projTwoSymChartSection K 0 0) := by
    refine Subtype.ext (funext fun x ↦ HomogeneousLocalization.val_injective _ ?_)
    have hm : (((((projTwoSym K).presheaf.map (homOfLE inf_le_right :
          projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 1).op
          (projTwoSymChartSection K 1 1) *
        (projTwoSym K).presheaf.map (homOfLE inf_le_left :
          projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
          (projTwoSymChartSection K 0 0))).1 x).val) =
        (((projTwoSym K).presheaf.map (homOfLE inf_le_right :
          projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 1).op
          (projTwoSymChartSection K 1 1)).1 x).val *
        (((projTwoSym K).presheaf.map (homOfLE inf_le_left :
          projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
          (projTwoSymChartSection K 0 0)).1 x).val := HomogeneousLocalization.val_mul _ _
    have h01v : (((projTwoSym K).presheaf.map (homOfLE inf_le_left :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
        (projTwoSymChartSection K 0 1)).1 x).val =
        Localization.mk (projTwoSymCoord K 2) ⟨projTwoSymCoord K 0, x.2.1⟩ :=
      (val_projTwoSymChartSection_apply K 0 1 ⟨x.1, x.2.1⟩).trans (by simp [Fin.succAbove])
    have h11v : (((projTwoSym K).presheaf.map (homOfLE inf_le_right :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 1).op
        (projTwoSymChartSection K 1 1)).1 x).val =
        Localization.mk (projTwoSymCoord K 2) ⟨projTwoSymCoord K 1, x.2.2⟩ :=
      (val_projTwoSymChartSection_apply K 1 1 ⟨x.1, x.2.2⟩).trans (by simp [Fin.succAbove])
    have h00v : (((projTwoSym K).presheaf.map (homOfLE inf_le_left :
        projTwoSymBasicOpen K 0 ⊓ projTwoSymBasicOpen K 1 ⟶ projTwoSymBasicOpen K 0).op
        (projTwoSymChartSection K 0 0)).1 x).val =
        Localization.mk (projTwoSymCoord K 1) ⟨projTwoSymCoord K 0, x.2.1⟩ :=
      (val_projTwoSymChartSection_apply K 0 0 ⟨x.1, x.2.1⟩).trans (by simp [Fin.succAbove])
    rw [hm, h01v, h11v, h00v, Localization.mk_mul]
    exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by
      simp only [Submonoid.coe_mul]; ring))
  change (projectiveSpace K 2).presheaf.map _
      ((projPlaneChartRingEquiv K 0).symm (MvPolynomial.X 1)) =
    (projectiveSpace K 2).presheaf.map _
      ((projPlaneChartRingEquiv K 1).symm (MvPolynomial.X 1)) *
    (projectiveSpace K 2).presheaf.map _
      ((projPlaneChartRingEquiv K 0).symm (MvPolynomial.X 0))
  rw [h01, h11, h00, ← map_mul, heq]

end ProjPlaneChartsAndOverlap

section LaurentAndKaehlerStep

/-- Every Kähler differential `ω : Ω[R⁄K]` on a polynomial algebra `e : R ≃ₐ[K] K[X₀, X₁]`
decomposes as `α • d(e⁻¹ X₀) + β • d(e⁻¹ X₁)`. -/
theorem kaehler_chart_basis_decomp {K R : Type u} [Field K] [CommRing R] [Algebra K R]
    (e : R ≃ₐ[K] MvPolynomial (Fin 2) K) (ω : Ω[R⁄K]) :
    ∃ α β : R,
      ω = α • KaehlerDifferential.D K R (e.symm (MvPolynomial.X 0)) +
        β • KaehlerDifferential.D K R (e.symm (MvPolynomial.X 1)) := by
  let x₀ := KaehlerDifferential.D K R (e.symm (MvPolynomial.X 0))
  let x₁ := KaehlerDifferential.D K R (e.symm (MvPolynomial.X 1))
  let S : Submodule R Ω[R⁄K] := Submodule.span R ({x₀, x₁} : Set Ω[R⁄K])
  have hmem : ∀ p : MvPolynomial (Fin 2) K, KaehlerDifferential.D K R (e.symm p) ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Derivation.map_algebraMap]
      exact S.zero_mem
    | add p q hp hq => rw [map_add, map_add]; exact S.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, Derivation.leibniz]
      refine S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ hp)
      fin_cases j
      · exact Submodule.subset_span (Set.mem_insert x₀ {x₁})
      · exact Submodule.subset_span (Set.mem_insert_of_mem x₀ rfl)
  have htop : S = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation K R, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact (AlgEquiv.symm_apply_apply e a) ▸ hmem (e a)
  obtain ⟨α, z, hz, rfl⟩ := Submodule.mem_span_insert.mp (htop ▸ Submodule.mem_top : ω ∈ S)
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨α, β, rfl⟩

private lemma coeff_T_eq_single {K : Type u} [Field K] (k : ℤ) :
    (LaurentPolynomial.T k : LaurentPolynomial K).coeff = Finsupp.single k (1 : K) := by
  rw [show (LaurentPolynomial.T k : LaurentPolynomial K) = AddMonoidAlgebra.single k 1 from by
      rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul],
    AddMonoidAlgebra.coeff_single]

/-- Multiplying a Laurent polynomial `f` by `T^k` shifts its coefficients by `k`. -/
theorem laurent_coeff_mul_T {K : Type u} [Field K] (f : LaurentPolynomial K) (k m : ℤ) :
    (f * LaurentPolynomial.T k).coeff m = f.coeff (m - k) := by
  rw [AddMonoidAlgebra.coeff_mul, coeff_T_eq_single]
  have hsum : ∀ m₁ : ℤ,
      (Finsupp.single k (1 : K)).sum
        (fun m₂ r₂ ↦ if m₁ + m₂ = m then f.coeff m₁ * r₂ else 0) =
      if m₁ + k = m then f.coeff m₁ else 0 := fun m₁ ↦ by
    rw [Finsupp.sum_single_index (by simp)]; simp only [mul_one]
  trans f.coeff.sum (fun m₁ r₁ ↦ if m₁ + k = m then r₁ else 0)
  · exact Finsupp.sum_congr fun m₁ _ ↦ hsum m₁
  · by_cases hmem : m - k ∈ f.coeff.support
    · rw [Finsupp.sum, Finset.sum_eq_single (m - k)]
      · simp
      · intro b _ hb
        split_ifs with heq
        · exact absurd (eq_sub_of_add_eq heq) hb
        · rfl
      · intro hnot; exact absurd hmem hnot
    · rw [Finsupp.notMem_support_iff.mp hmem, Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      split_ifs with heq
      · subst heq; exact absurd (by simpa using hb) hmem
      · rfl

private noncomputable def laurentDerivFun {K : Type u} [Field K]
    (f : LaurentPolynomial K) : LaurentPolynomial K :=
  f.coeff.sum fun n a ↦ LaurentPolynomial.C ((n : K) * a) * LaurentPolynomial.T (n - 1)

private lemma laurentDerivFun_add {K : Type u} [Field K] (f g : LaurentPolynomial K) :
    laurentDerivFun (f + g) = laurentDerivFun f + laurentDerivFun g := by
  dsimp only [laurentDerivFun]; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index (fun _ _ ↦ by simp) fun _ _ _ _ ↦ by rw [mul_add, map_add, add_mul]

private lemma laurentDerivFun_single {K : Type u} [Field K] (n : ℤ) (a : K) :
    laurentDerivFun (AddMonoidAlgebra.single n a) =
      LaurentPolynomial.C ((n : K) * a) * LaurentPolynomial.T (n - 1) := by
  dsimp only [laurentDerivFun]; rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

private lemma laurentDerivFun_C {K : Type u} [Field K] (a : K) :
    laurentDerivFun (LaurentPolynomial.C a) = 0 := by
  rw [show (LaurentPolynomial.C a : LaurentPolynomial K) = AddMonoidAlgebra.single 0 a from by
      rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_zero, mul_one],
    laurentDerivFun_single, Int.cast_zero, zero_mul, map_zero, zero_mul]

private lemma laurentDerivFun_leibniz {K : Type u} [Field K] (f g : LaurentPolynomial K) :
    laurentDerivFun (f * g) = f * laurentDerivFun g + g * laurentDerivFun f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ =>
    rw [add_mul, laurentDerivFun_add, h₁, h₂, laurentDerivFun_add, add_mul]; ring
  | C_mul_T n a =>
    induction g using LaurentPolynomial.induction_on' with
    | add g₁ g₂ h₁ h₂ =>
      rw [mul_add, laurentDerivFun_add, h₁, h₂, laurentDerivFun_add, mul_add]; ring
    | C_mul_T m b =>
      have hCT : ∀ (c : K) (k : ℤ),
          LaurentPolynomial.C c * LaurentPolynomial.T k = AddMonoidAlgebra.single k c :=
        fun c k ↦ (LaurentPolynomial.single_eq_C_mul_T c k).symm
      rw [hCT a n, hCT b m]
      have hmul : (AddMonoidAlgebra.single n a : LaurentPolynomial K) *
            AddMonoidAlgebra.single m b = AddMonoidAlgebra.single (n + m) (a * b) := by
        rw [← hCT, ← hCT, ← hCT, mul_assoc, ← mul_assoc (LaurentPolynomial.T n),
          LaurentPolynomial.commute_T, mul_assoc, LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
      rw [hmul, laurentDerivFun_single, laurentDerivFun_single, laurentDerivFun_single,
        ← hCT, ← hCT]
      simp only [Int.cast_add, map_add, map_mul]
      have hT1 : (LaurentPolynomial.T (n + m - 1) : LaurentPolynomial K) =
          LaurentPolynomial.T n * LaurentPolynomial.T (m - 1) := by
        rw [← LaurentPolynomial.T_add (R := K)]; congr 1; ring
      have hT2 : (LaurentPolynomial.T (n + m - 1) : LaurentPolynomial K) =
          LaurentPolynomial.T m * LaurentPolynomial.T (n - 1) := by
        rw [← LaurentPolynomial.T_add (R := K)]; congr 1; ring
      have hA : LaurentPolynomial.C (n : K) * (LaurentPolynomial.C a * LaurentPolynomial.C b) *
            LaurentPolynomial.T (n + m - 1) =
          LaurentPolynomial.C b * LaurentPolynomial.T m *
            (LaurentPolynomial.C (n : K) * LaurentPolynomial.C a * LaurentPolynomial.T (n -
              1)) := by
        rw [hT2]; ring
      have hB : LaurentPolynomial.C (m : K) * (LaurentPolynomial.C a * LaurentPolynomial.C b) *
            LaurentPolynomial.T (n + m - 1) =
          LaurentPolynomial.C a * LaurentPolynomial.T n *
            (LaurentPolynomial.C (m : K) * LaurentPolynomial.C b * LaurentPolynomial.T (m -
              1)) := by
        rw [hT1]; ring
      calc (LaurentPolynomial.C (n : K) + LaurentPolynomial.C (m : K)) *
            (LaurentPolynomial.C a * LaurentPolynomial.C b) * LaurentPolynomial.T (n + m - 1)
          = LaurentPolynomial.C (m : K) * (LaurentPolynomial.C a * LaurentPolynomial.C b) *
              LaurentPolynomial.T (n + m - 1) +
            LaurentPolynomial.C (n : K) * (LaurentPolynomial.C a * LaurentPolynomial.C b) *
              LaurentPolynomial.T (n + m - 1) := by ring
        _ = _ := by rw [hA, hB]

/-- The formal derivative `K`-derivation `d/dT` on `LaurentPolynomial K`. -/
def laurentDeriv (K : Type u) [Field K] :
    Derivation K (LaurentPolynomial K) (LaurentPolynomial K) where
  toFun := laurentDerivFun
  map_add' := laurentDerivFun_add
  map_smul' r f := by
    change laurentDerivFun (r • f) = r • laurentDerivFun f
    rw [LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.smul_eq_C_mul,
      laurentDerivFun_leibniz, laurentDerivFun_C, mul_zero, add_zero]
  map_one_eq_zero' := by
    change laurentDerivFun 1 = 0
    rw [← (LaurentPolynomial.C : K →+* LaurentPolynomial K).map_one]; exact laurentDerivFun_C 1
  leibniz' := laurentDerivFun_leibniz

/-- On monomials `T^n`, `laurentDeriv K (T^n) = C n * T^(n - 1)`. -/
theorem laurentDeriv_T (K : Type u) [Field K] (n : ℤ) :
    laurentDeriv K (LaurentPolynomial.T n) =
      LaurentPolynomial.C (n : K) * LaurentPolynomial.T (n - 1) := by
  change laurentDerivFun (LaurentPolynomial.T n) = _
  rw [show (LaurentPolynomial.T n : LaurentPolynomial K) = AddMonoidAlgebra.single n 1 from by
      rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul],
    laurentDerivFun_single, mul_one]

/-- `laurentDeriv K (T 1) = 1`. -/
theorem laurentDeriv_T_one (K : Type u) [Field K] :
    laurentDeriv K (LaurentPolynomial.T 1) = 1 := by
  rw [laurentDeriv_T, Int.cast_one, map_one, one_mul, sub_self, LaurentPolynomial.T_zero]

/-- `laurentDeriv K (T (-1)) = -T (-2)`. -/
theorem laurentDeriv_T_neg_one (K : Type u) [Field K] :
    laurentDeriv K (LaurentPolynomial.T (-1)) = -LaurentPolynomial.T (-2) := by
  rw [laurentDeriv_T, Int.cast_neg, Int.cast_one, map_neg, map_one, neg_mul, one_mul]; norm_num

private noncomputable def derivationCompAlgHom {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (φ : A →ₐ[K] B) (D : Derivation K B B) :
    let : Algebra A B := φ.toRingHom.toAlgebra
    Derivation K A B :=
  let : Algebra A B := φ.toRingHom.toAlgebra
  { toFun := fun a ↦ D (φ a)
    map_add' := fun a₁ a₂ ↦ by rw [map_add, D.map_add]
    map_smul' := fun r a ↦ by
      change D (φ (r • a)) = r • D (φ a); rw [map_smul, D.map_smul]
    map_one_eq_zero' := by change D (φ 1) = 0; rw [map_one, D.map_one_eq_zero]
    leibniz' := fun a₁ a₂ ↦ by
      change D (φ (a₁ * a₂)) = a₁ • D (φ a₂) + a₂ • D (φ a₁); rw [map_mul, D.leibniz]; rfl }

/-- Pullback of Kähler differentials `Ω[A⁄K] →ₗ[K] K[T, T⁻¹]` along `φ : A →ₐ[K] K[T, T⁻¹]`
composed with the formal Laurent derivative `laurentDeriv K`. -/
def laurentPullbackMap {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (φ : A →ₐ[K] LaurentPolynomial K) : Ω[A⁄K] →ₗ[K] LaurentPolynomial K :=
  let : Algebra A (LaurentPolynomial K) := φ.toRingHom.toAlgebra
  let : IsScalarTower K A (LaurentPolynomial K) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (φ.commutes k).symm
  (derivationCompAlgHom φ (laurentDeriv K)).liftKaehlerDifferential.restrictScalars K

/-- Evaluation of `laurentPullbackMap φ` on `a • d b` equals `φ a * laurentDeriv K (φ b)`. -/
theorem laurentPullbackMap_smul_D {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    (φ : A →ₐ[K] LaurentPolynomial K) (a b : A) :
    laurentPullbackMap φ (a • KaehlerDifferential.D K A b) = φ a * laurentDeriv K (φ b) := by
  let : Algebra A (LaurentPolynomial K) := φ.toRingHom.toAlgebra
  let : IsScalarTower K A (LaurentPolynomial K) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ (φ.commutes k).symm
  dsimp only [laurentPullbackMap]
  rw [LinearMap.coe_restrictScalars, map_smul, Derivation.liftKaehlerDifferential_comp_D]; rfl

/-- Evaluating a `2`-variable polynomial at `(T, 0)` yields zero coefficients in negative
degrees. -/
theorem coeff_neg_of_aeval_T_one {K : Type u} [Field K] (p : MvPolynomial (Fin 2) K) :
    ∀ n : ℤ, n < 0 →
      (MvPolynomial.aeval ![LaurentPolynomial.T 1, (0 : LaurentPolynomial K)] p).coeff n = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro n hn
    rw [MvPolynomial.aeval_C, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
    split_ifs with h
    · exact absurd h (ne_of_lt hn)
    · rfl
  | add p q hp hq =>
    intro n hn; rw [map_add, AddMonoidAlgebra.coeff_add]
    exact (Finsupp.add_apply _ _ n).trans (by rw [hp n hn, hq n hn, add_zero])
  | mul_X p j hp =>
    intro n hn; rw [map_mul, MvPolynomial.aeval_X]
    fin_cases j
    · change ((MvPolynomial.aeval ![LaurentPolynomial.T 1, (0 : LaurentPolynomial K)] p) *
          LaurentPolynomial.T 1).coeff n = 0
      rw [laurent_coeff_mul_T]; exact hp (n - 1) (by omega)
    · change ((MvPolynomial.aeval ![LaurentPolynomial.T 1, (0 : LaurentPolynomial K)] p) *
          0).coeff n = 0
      rw [mul_zero]; rfl

/-- Multiplying the evaluation of a `2`-variable polynomial at `(T⁻¹, 0)` by `T⁻²` leaves zero
coefficient at `T⁻¹`. -/
theorem coeff_neg_one_T_neg_two_mul_aeval {K : Type u} [Field K]
    (p : MvPolynomial (Fin 2) K) :
    (LaurentPolynomial.T (-2) *
        MvPolynomial.aeval ![LaurentPolynomial.T (-1), (0 : LaurentPolynomial K)] p).coeff (-1) =
      0 := by
  have hpos : ∀ (q : MvPolynomial (Fin 2) K) (n : ℤ), 0 < n →
      (MvPolynomial.aeval ![LaurentPolynomial.T (-1), (0 : LaurentPolynomial K)] q).coeff n =
        0 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      intro n hn
      rw [MvPolynomial.aeval_C, ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.C_apply]
      split_ifs with h
      · exact absurd h (ne_of_gt hn)
      · rfl
    | add q₁ q₂ h₁ h₂ =>
      intro n hn; rw [map_add, AddMonoidAlgebra.coeff_add]
      exact (Finsupp.add_apply _ _ n).trans (by rw [h₁ n hn, h₂ n hn, add_zero])
    | mul_X q j hq =>
      intro n hn; rw [map_mul, MvPolynomial.aeval_X]
      fin_cases j
      · change ((MvPolynomial.aeval ![LaurentPolynomial.T (-1), (0 : LaurentPolynomial K)] q) *
            LaurentPolynomial.T (-1)).coeff n = 0
        rw [laurent_coeff_mul_T]; exact hq (n - (-1)) (by omega)
      · change ((MvPolynomial.aeval ![LaurentPolynomial.T (-1), (0 : LaurentPolynomial K)] q) *
            0).coeff n = 0
        rw [mul_zero]; rfl
  rw [mul_comm, laurent_coeff_mul_T]; exact hpos p 1 (by decide)

private noncomputable def projPlaneChartOneLaurentRingHom (K : Type u) [Field K] :
    Γ(projectiveSpace K 2, projPlaneChartOpen K 1) →+* LaurentPolynomial K :=
  (MvPolynomial.eval₂Hom LaurentPolynomial.C
      ![LaurentPolynomial.T 1, (0 : LaurentPolynomial K)]).comp
    (projPlaneChartRingEquiv K 1).toRingHom

private lemma projPlaneChartOneLaurentRingHom_X₁ (K : Type u) [Field K] :
    projPlaneChartOneLaurentRingHom K (projPlaneCoordX₁ K) = LaurentPolynomial.T 1 := by
  dsimp only [projPlaneChartOneLaurentRingHom]
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    projPlaneChartRingEquiv_coordX₁, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]; rfl

/-- Canonical ring homomorphism `Γ(ℙ²_K, projPlaneChartOverlap K) →+* K[T, T⁻¹]` sending
`(x, y) ↦ (T, 0)` on `U₁` and `(u, v) ↦ (T⁻¹, 0)` on `U₀`. -/
def projPlaneOverlapLaurentRingHom (K : Type u) [Field K] :
    Γ(projectiveSpace K 2, projPlaneChartOverlap K) →+* LaurentPolynomial K :=
  let : Algebra Γ(projectiveSpace K 2, projPlaneChartOpen K 1)
      Γ(projectiveSpace K 2, projPlaneChartOverlap K) :=
    ((projectiveSpace K 2).presheaf.map
      (homOfLE inf_le_right : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1).op).hom.toAlgebra
  have _ : IsLocalization.Away (projPlaneCoordX₁ K)
      Γ(projectiveSpace K 2, projPlaneChartOverlap K) :=
    isLocalization_projPlaneChartOverlap_X₁ K
  IsLocalization.Away.lift (S := Γ(projectiveSpace K 2, projPlaneChartOverlap K))
    (projPlaneCoordX₁ K)
    ((projPlaneChartOneLaurentRingHom_X₁ K) ▸ LaurentPolynomial.isUnit_T 1)

/-- Evaluation of `projPlaneOverlapLaurentRingHom K` on sections restricted from `U₁`. -/
theorem projPlaneOverlapLaurentRingHom_res₁ (K : Type u) [Field K]
    (a : Γ(projectiveSpace K 2, projPlaneChartOpen K 1)) :
    projPlaneOverlapLaurentRingHom K ((projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_right : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1).op a) =
      MvPolynomial.aeval ![LaurentPolynomial.T 1, (0 : LaurentPolynomial K)]
        (projPlaneChartRingEquiv K 1 a) := by
  let _ := overlapAlgFromChartOne K
  have _ : IsLocalization.Away (projPlaneCoordX₁ K)
      Γ(projectiveSpace K 2, projPlaneChartOverlap K) :=
    isLocalization_projPlaneChartOverlap_X₁ K
  have hl := IsLocalization.Away.lift_eq (S := Γ(projectiveSpace K 2, projPlaneChartOverlap K))
    (projPlaneCoordX₁ K)
    ((projPlaneChartOneLaurentRingHom_X₁ K) ▸ LaurentPolynomial.isUnit_T 1) a
  change projPlaneOverlapLaurentRingHom K (algebraMap _ _ a) = _
  dsimp only [projPlaneOverlapLaurentRingHom]
  rw [hl]
  dsimp only [projPlaneChartOneLaurentRingHom]
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def,
    show (LaurentPolynomial.C : K →+* LaurentPolynomial K) = algebraMap K _ from
      RingHom.ext LaurentPolynomial.C_eq_algebraMap]

/-- `K`-linearity of `projPlaneOverlapLaurentRingHom K`. -/
theorem projPlaneOverlapLaurentRingHom_commutes (K : Type u) [Field K] (r : K) :
    projPlaneOverlapLaurentRingHom K ((((projectiveSpace K 2).baseRingToStructurePresheaf K).app
        (op (projPlaneChartOverlap K))).hom r) =
      algebraMap K (LaurentPolynomial K) r := by
  let j₁ : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1 := homOfLE inf_le_right
  have hnat : (((projectiveSpace K 2).baseRingToStructurePresheaf K).app
        (op (projPlaneChartOverlap K))).hom r =
      (projectiveSpace K 2).presheaf.map j₁.op
        ((((projectiveSpace K 2).baseRingToStructurePresheaf K).app
          (op (projPlaneChartOpen K 1))).hom r) :=
    ConcreteCategory.congr_hom
      (((projectiveSpace K 2).baseRingToStructurePresheaf K).naturality j₁.op) r
  rw [hnat, projPlaneOverlapLaurentRingHom_res₁, projPlaneChartRingEquiv_commutes,
    MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]

/-- Evaluation of `projPlaneOverlapLaurentRingHom K` on `x|_{U₀₁}` is `T`. -/
@[simp] theorem projPlaneOverlapLaurentRingHom_res₁_X₁ (K : Type u) [Field K] :
    projPlaneOverlapLaurentRingHom K ((projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_right : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1).op
        (projPlaneCoordX₁ K)) =
      LaurentPolynomial.T 1 := by
  rw [projPlaneOverlapLaurentRingHom_res₁, projPlaneChartRingEquiv_coordX₁, MvPolynomial.aeval_X]
  rfl

/-- Evaluation of `projPlaneOverlapLaurentRingHom K` on `y|_{U₀₁}` is `0`. -/
@[simp] theorem projPlaneOverlapLaurentRingHom_res₁_Y₁ (K : Type u) [Field K] :
    projPlaneOverlapLaurentRingHom K ((projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_right : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 1).op
        (projPlaneCoordY₁ K)) =
      0 := by
  rw [projPlaneOverlapLaurentRingHom_res₁, projPlaneChartRingEquiv_coordY₁, MvPolynomial.aeval_X]
  rfl

/-- Evaluation of `projPlaneOverlapLaurentRingHom K` on `u|_{U₀₁}` is `T⁻¹`. -/
@[simp] theorem projPlaneOverlapLaurentRingHom_res₀_U₀ (K : Type u) [Field K] :
    projPlaneOverlapLaurentRingHom K ((projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_left : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 0).op
        (projPlaneCoordU₀ K)) =
      LaurentPolynomial.T (-1) := by
  let u₀₁ := (projectiveSpace K 2).presheaf.map
    (homOfLE inf_le_left : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 0).op
    (projPlaneCoordU₀ K)
  have hmul : projPlaneOverlapLaurentRingHom K u₀₁ * LaurentPolynomial.T 1 = 1 := by
    rw [← projPlaneOverlapLaurentRingHom_res₁_X₁ K, ← map_mul,
      res_projPlaneCoordU₀_mul_res_projPlaneCoordX₁, map_one]
  calc projPlaneOverlapLaurentRingHom K u₀₁
      = (projPlaneOverlapLaurentRingHom K u₀₁ * LaurentPolynomial.T 1) *
          LaurentPolynomial.T (-1) := by
          rw [mul_assoc, ← LaurentPolynomial.T_add (R := K)]; simp
    _ = LaurentPolynomial.T (-1) := by rw [hmul, one_mul]

/-- Evaluation of `projPlaneOverlapLaurentRingHom K` on `v|_{U₀₁}` is `0`. -/
@[simp] theorem projPlaneOverlapLaurentRingHom_res₀_V₀ (K : Type u) [Field K] :
    projPlaneOverlapLaurentRingHom K ((projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_left : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 0).op
        (projPlaneCoordV₀ K)) =
      0 := by
  rw [res_projPlaneCoordV₀_eq K, map_mul, projPlaneOverlapLaurentRingHom_res₁_Y₁, zero_mul]

/-- Evaluation of `projPlaneOverlapLaurentRingHom K` on sections restricted from `U₀`. -/
theorem projPlaneOverlapLaurentRingHom_res₀ (K : Type u) [Field K]
    (a : Γ(projectiveSpace K 2, projPlaneChartOpen K 0)) :
    projPlaneOverlapLaurentRingHom K ((projectiveSpace K 2).presheaf.map
        (homOfLE inf_le_left : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 0).op a) =
      MvPolynomial.aeval ![LaurentPolynomial.T (-1), (0 : LaurentPolynomial K)]
        (projPlaneChartRingEquiv K 0 a) := by
  obtain ⟨p, rfl⟩ := (projPlaneChartRingEquiv K 0).symm.surjective a
  rw [RingEquiv.apply_symm_apply]
  induction p using MvPolynomial.induction_on with
  | C r =>
    have hc : (projPlaneChartRingEquiv K 0).symm (MvPolynomial.C r) =
        (((projectiveSpace K 2).baseRingToStructurePresheaf K).app
          (op (projPlaneChartOpen K 0))).hom r :=
      (projPlaneChartRingEquiv K 0).symm_apply_eq.mpr
        (by rw [projPlaneChartRingEquiv_commutes, MvPolynomial.algebraMap_eq])
    have hnat : (projectiveSpace K 2).presheaf.map (homOfLE inf_le_left :
          projPlaneChartOverlap K ⟶ projPlaneChartOpen K 0).op
          ((((projectiveSpace K 2).baseRingToStructurePresheaf K).app
            (op (projPlaneChartOpen K 0))).hom r) =
        (((projectiveSpace K 2).baseRingToStructurePresheaf K).app
          (op (projPlaneChartOverlap K))).hom r :=
      ConcreteCategory.congr_hom
        (((projectiveSpace K 2).baseRingToStructurePresheaf K).naturality
          (homOfLE inf_le_left : projPlaneChartOverlap K ⟶ projPlaneChartOpen K 0).op).symm r
    rw [hc, hnat, projPlaneOverlapLaurentRingHom_commutes, MvPolynomial.aeval_C]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, map_mul]
    congr 1
    fin_cases i
    · rw [show (⟨0, _⟩ : Fin 2) = 0 from rfl, projPlaneChartRingEquiv_symm_X_zero_zero,
        projPlaneOverlapLaurentRingHom_res₀_U₀, MvPolynomial.aeval_X]; rfl
    · rw [show (⟨1, _⟩ : Fin 2) = 1 from rfl, projPlaneChartRingEquiv_symm_X_zero_one,
        projPlaneOverlapLaurentRingHom_res₀_V₀, MvPolynomial.aeval_X]; rfl

end LaurentAndKaehlerStep

end PaperLib.AlgebraicGeometry

end
