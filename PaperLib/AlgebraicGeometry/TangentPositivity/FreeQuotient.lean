/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.TangentPositivity.FanoCoverTrivial
public import PaperLib.AlgebraicGeometry.TangentPositivity.LinearSectionBound

import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
import PaperLib.AlgebraicGeometry.LineBundle.SymmetricPower.Trivialization
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections

/-!
# Graded Evaluation Maps and Equivariant Section Ring Actions

This module develops graded evaluation maps for projective closed immersions, diagonal
automorphisms of polynomial rings, induced graded group actions on pullback global section rings,
and scalar rigidity for endomorphisms of invertible sheaves, all proved under standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.evalPieceToNpow`: degree-`t` $K$-linear evaluation map
  $K[X_0, \dots, X_k]_t \to \Gamma(X, L^{\otimes t})$ induced by a tuple of global sections of an
  invertible sheaf $L$.
* `PaperLib.AlgebraicGeometry.diagMvPolyEquiv`: diagonal $K$-algebra automorphism of
  $K[X_0, \dots, X_k]$ scaling $X_i \mapsto \mu_i X_i$ for nonzero $\mu_i \in K$.
* `PaperLib.AlgebraicGeometry.actGlobalSectionRing`: graded ring endomorphism of the global section
  ring of $p^* L_X$ induced by a group action $\sigma$ on $W$ over $p : W \to X$.
* `PaperLib.AlgebraicGeometry.actDegLinear`: degree-`d` $K$-linear endomorphism of
  $\Gamma(W, \mathrm{Sym}^d(p^* L_X))$ induced by `actGlobalSectionRing`.

## Main results

* `PaperLib.AlgebraicGeometry.evalPieceToNpow_apply`,
  `PaperLib.AlgebraicGeometry.evalPieceToNpow_eq_zero_iff`: explicit evaluation formula and kernel
  characterization of `evalPieceToNpow`.
* `PaperLib.AlgebraicGeometry.restrictGradedSections_eval_eq_polynomial`: local trivialization
  formula for restricting graded polynomial evaluations to a standard nonvanishing locus.
* `PaperLib.AlgebraicGeometry.surjective_projectiveSpaceChartHom_of_isClosedImmersion`:
  surjectivity of affine chart ring homomorphisms for a projective closed immersion.
* `PaperLib.AlgebraicGeometry.surjective_evalPieceToNpow_of_toProjectiveSpace_closedImmersion`:
  surjectivity of `evalPieceToNpow` in all sufficiently large degrees for a closed immersion into
  $\mathbb{P}^k_K$ ($k \ge 1$).
* `PaperLib.AlgebraicGeometry.diagMvPolyEquiv_apply_X`,
  `PaperLib.AlgebraicGeometry.diagMvPolyEquiv_isHomogeneous`,
  `PaperLib.AlgebraicGeometry.diagMvPolyEquiv_iterate_eq_self`: basic degree and order properties
  of `diagMvPolyEquiv`.
* `PaperLib.AlgebraicGeometry.actGlobalSectionRing_apply`,
  `PaperLib.AlgebraicGeometry.actGlobalSectionRing_mem_grade`,
  `PaperLib.AlgebraicGeometry.actGlobalSectionRing_globalSectionRingEvalGradedHom`,
  `PaperLib.AlgebraicGeometry.actDegLinear_apply`,
  `PaperLib.AlgebraicGeometry.actGlobalSectionRing_of_eq`: degree preservation and intertwining of
  `actGlobalSectionRing` with `diagMvPolyEquiv` on an eigenfamily of global sections.
* `PaperLib.AlgebraicGeometry.exists_eq_smul_of_endo_invertible`: every $\mathcal{O}_W$-module
  endomorphism of an invertible sheaf on an integral proper scheme over an algebraically closed
  field $K$ acts on global sections as multiplication by a scalar in $K$.

## References

* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977.
* J. Kollár, *Rational Curves on Algebraic Varieties*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 32, Springer, 1996.
* M. Andreatta and J. A. Wiśniewski, *On manifolds whose tangent bundle contains an ample
  subbundle*, Invent. Math. 146 (2001), 209–217.
-/

public section

open CategoryTheory Opposite Limits MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Polynomial

universe u

namespace PaperLib.AlgebraicGeometry

noncomputable section

section EvalPiece

/-- Degree-`t` evaluation piece `K[X_0, …, X_k]_t →ₗ[K] Γ(L^{⊗ t}, ⊤)`. -/
def evalPieceToNpow (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) {k : ℕ} (s : Fin (k + 1) → Γ(L.obj, ⊤)) (t : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K t →ₗ[K] Γ((L.npow t).obj, ⊤) :=
  let e1 : Γ(L.gradedSymmetricAlgebra.obj.X t, ⊤) ≃ₗ[Γ(X, ⊤)]
      Γ((L.symmetricPower t).obj, ⊤) := L.gradedSectionRingComponentEquiv ⊤ t
  let e2 : Γ((L.symmetricPower t).obj, ⊤) ≃ₗ[Γ(X, ⊤)] Γ((L.npow t).obj, ⊤) :=
    Scheme.Modules.sectionsLinearEquiv
      ((SheafOfModules.isInvertible X).ι.mapIso (L.symmetricPowerIsoNpow t)) ⊤
  let e12 : Γ(L.gradedSymmetricAlgebra.obj.X t, ⊤) ≃ₗ[Γ(X, ⊤)] Γ((L.npow t).obj, ⊤) :=
    e1.trans e2
  { toFun := fun p ↦ e12 ((globalSectionRingEvalGradedHom K L s p.1) t)
    map_add' := fun p q ↦ by
      change e12 ((globalSectionRingEvalGradedHom K L s (p.1 + q.1)) t) = _
      rw [map_add, DirectSum.add_apply, map_add]
    map_smul' := fun c p ↦ by
      change e12 ((globalSectionRingEvalGradedHom K L s (c • p.1)) t) =
        c • e12 ((globalSectionRingEvalGradedHom K L s p.1) t)
      rw [MvPolynomial.smul_eq_C_mul, map_mul, globalSectionRingEvalGradedHom_C,
        ← Algebra.smul_def, DirectSum.smul_apply, map_smul,
        Scheme.Modules.base_smul_globalSections] }

/-- Explicit evaluation formula for `evalPieceToNpow`. -/
lemma evalPieceToNpow_apply (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) {k : ℕ} (s : Fin (k + 1) → Γ(L.obj, ⊤)) (t : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K t) :
    evalPieceToNpow K L s t p =
      ((L.gradedSectionRingComponentEquiv ⊤ t).trans
        (Scheme.Modules.sectionsLinearEquiv
          ((SheafOfModules.isInvertible X).ι.mapIso (L.symmetricPowerIsoNpow t)) ⊤))
        ((globalSectionRingEvalGradedHom K L s p.1) t) := by
  rfl

/-- A degree-`t` homogeneous polynomial lies in the kernel of `evalPieceToNpow` if and only if
its image under `globalSectionRingEvalGradedHom` vanishes. -/
lemma evalPieceToNpow_eq_zero_iff (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) (t : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K t) :
    evalPieceToNpow K L s t p = 0 ↔ globalSectionRingEvalGradedHom K L s p.1 = 0 := by
  let e12 := (L.gradedSectionRingComponentEquiv ⊤ t).trans (Scheme.Modules.sectionsLinearEquiv
    ((SheafOfModules.isInvertible X).ι.mapIso (L.symmetricPowerIsoNpow t)) ⊤)
  change e12 ((globalSectionRingEvalGradedHom K L s p.1) t) = 0 ↔ _
  rw [map_eq_zero_iff e12 e12.injective]
  have hmem : globalSectionRingEvalGradedHom K L s p.1 ∈ L.globalSectionRingGrading t :=
    (globalSectionRingEvalGradedHom K L s).map_mem p.2
  obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hmem
  rw [← ha, DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, ⊤))]
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    have h' := congrArg (fun z : L.globalSectionRing ↦ z t) h
    simpa only [DirectSum.of_eq_same (β := fun m ↦ Γ(L.gradedSymmetricAlgebra.obj.X m, ⊤)),
      DirectSum.zero_apply] using h'

private lemma eval₂Hom_C_mul_X_of_isHomogeneous' {K R : Type u} [CommRing K] [CommRing R]
    {k d : ℕ} (α : K →+* R) (r : Fin (k + 1) → R)
    {f : MvPolynomial (Fin (k + 1)) K} (hf : f.IsHomogeneous d) :
    MvPolynomial.eval₂Hom (Polynomial.C.comp α) (fun i ↦ Polynomial.C (r i) * Polynomial.X) f =
      Polynomial.C (MvPolynomial.eval₂Hom α r f) * Polynomial.X ^ d := by
  rw [MvPolynomial.as_sum f, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmd : m.sum (fun _ e ↦ e) = d := by
    simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      hf (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply,
    Finsupp.prod, Finsupp.prod]
  have hprod : ∏ i ∈ m.support, (Polynomial.C (r i) * Polynomial.X) ^ m i =
      Polynomial.C (∏ i ∈ m.support, r i ^ m i) *
        Polynomial.X ^ (∑ i ∈ m.support, m i) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
      Finset.prod_pow_eq_pow_sum]
  rw [hprod, show ∑ i ∈ m.support, m i = d from hmd, map_mul, mul_assoc]

/-- Restricting the graded evaluation of a homogeneous degree-`d` polynomial to the nonvanishing
locus `U = nonvanishingLocus (s i₀)` corresponds under the polynomial trivialization to
`C (σ f) * X ^ d`, where `σ` evaluates at the section ratios `s i / s i₀`. -/
lemma restrictGradedSections_eval_eq_polynomial {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (L : InvertibleSheaf X) {k : ℕ}
    (s : Fin (k + 1) → Γ(L.obj, ⊤)) {i₀ : Fin (k + 1)} (d : ℕ)
    {f : MvPolynomial (Fin (k + 1)) K} (hf : f.IsHomogeneous d) :
    let U := L.obj.nonvanishingLocus (s i₀)
    let e₀ : Γ(L.obj, U) := L.obj.presheaf.map U.leTop.op (s i₀)
    let he₀ : L.obj.nonvanishingLocus e₀ = U := by
      dsimp only [e₀]; rw [Scheme.Modules.nonvanishingLocus_map]; exact inf_idem U
    let Φ := L.polynomialGradedSectionRingAlgEquiv e₀ he₀
    let r_sec : Fin (k + 1) → Γ(X, U) := fun i ↦ L.sectionRatio (s i₀) (s i) le_rfl
    let σ : MvPolynomial (Fin (k + 1)) K →+* Γ(X, U) :=
      MvPolynomial.eval₂Hom ((X.baseRingToStructurePresheaf K).app (op U)).hom r_sec
    L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop
        (globalSectionRingEvalGradedHom K L s f) =
      Φ (Polynomial.C (σ f) * Polynomial.X ^ d) := by
  intro U e₀ he₀ Φ r_sec σ
  let ψ_poly : MvPolynomial (Fin (k + 1)) K →+* Polynomial Γ(X, U) :=
    MvPolynomial.eval₂Hom
      (Polynomial.C.comp ((X.baseRingToStructurePresheaf K).app (op U)).hom)
      (fun i ↦ Polynomial.C (r_sec i) * Polynomial.X)
  have hcomp_eq : (L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop).comp
        (globalSectionRingEvalGradedHom K L s).toRingHom =
      Φ.toRingHom.comp ψ_poly := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp only [RingHom.comp_apply, ψ_poly, MvPolynomial.eval₂Hom_C]
      change L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop
          (globalSectionRingEvalGradedHom K L s (MvPolynomial.C c)) =
        Φ (Polynomial.C (((X.baseRingToStructurePresheaf K).app (op U)).hom c))
      rw [globalSectionRingEvalGradedHom_C,
        CategoryTheory.CommMon.restrictGradedSections_algebraMap,
        InvertibleSheaf.polynomialGradedSectionRingAlgEquiv_apply, Polynomial.aeval_C,
        Scheme.baseRingToStructurePresheaf_app]
      rfl
    · simp only [RingHom.comp_apply, ψ_poly, MvPolynomial.eval₂Hom_X']
      change L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop
          (globalSectionRingEvalGradedHom K L s (MvPolynomial.X i)) =
        Φ (Polynomial.C (r_sec i) * Polynomial.X)
      rw [globalSectionRingEvalGradedHom_X, InvertibleSheaf.toGlobalDegreeOneSection_apply,
        L.restrictGradedSections_toDegreeOneSection U.leTop (s i),
        ← InvertibleSheaf.sectionRatio_smul L (s i₀) (s i) le_rfl, LinearMap.map_smul,
        InvertibleSheaf.polynomialGradedSectionRingAlgEquiv_apply, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.smul_def]
  have h1 := congrArg (fun h : MvPolynomial (Fin (k + 1)) K →+* L.gradedSectionRing U ↦ h f)
    hcomp_eq
  change L.gradedSymmetricAlgebra.obj.restrictGradedSections U.leTop
      (globalSectionRingEvalGradedHom K L s f) = Φ (ψ_poly f) at h1
  rw [h1, eval₂Hom_C_mul_X_of_isHomogeneous' _ _ hf]

private lemma eqToHom_val_heq' {X : Scheme.{u}} {M N : X.Modules} (h : M = N)
    (U : X.Opens) (s : Γ(M, U)) :
    HEq ((eqToHom h).val.app (op U) s) s := by
  subst h; rw [eqToHom_refl]; rfl

private lemma gradedSectionRingAlgEquivOfIso_toDegreeOneSection {X : Scheme.{u}}
    {L M : InvertibleSheaf X} (e : L ≅ M) (U : X.Opens) (s : Γ(L.obj, U)) :
    InvertibleSheaf.gradedSectionRingAlgEquivOfIso e U (L.toDegreeOneSection U s) =
      M.toDegreeOneSection U (e.hom.hom.app U s) := by
  let eQC : L.toQuasicoherent ≅ M.toQuasicoherent :=
    ObjectProperty.isoMk _ ((SheafOfModules.isInvertible X).ι.mapIso e)
  let eAlg : L.gradedSymmetricAlgebra ≅ M.gradedSymmetricAlgebra :=
    (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra X).mapIso eQC
  change CommMon.gradedSectionsMap eAlg.hom.hom U (L.toDegreeOneSection U s) = _
  rw [InvertibleSheaf.toDegreeOneSection_apply, CommMon.gradedSectionsMap_of,
    InvertibleSheaf.toDegreeOneSection_apply]
  congr 1
  have hnat := (gradedSymmetricAlgebraDegreeOneIso X).inv.naturality eQC.hom
  have hcomp : (eQC.hom ≫ (gradedSymmetricAlgebraDegreeOneIso X).inv.app
        M.toQuasicoherent).hom.val.app (op U) s =
      ((gradedSymmetricAlgebraDegreeOneIso X).inv.app L.toQuasicoherent ≫
        (GradedQuasicoherentAlgebra.degree 1).map eAlg.hom).hom.val.app (op U) s :=
    congrArg (fun α : L.toQuasicoherent ⟶
        GradedQuasicoherentAlgebra.degreeOne.obj M.gradedSymmetricAlgebra ↦
        α.hom.val.app (op U) s) hnat
  have hL_heq : HEq
      (((gradedSymmetricAlgebraDegreeOneIso X).inv.app L.toQuasicoherent ≫
        (GradedQuasicoherentAlgebra.degree 1).map eAlg.hom).hom.val.app (op U) s)
      ((eAlg.hom.hom.hom.hom 1).val.app (op U)
        (L.degreeOneComponentIso.hom.val.app (op U) s)) := by
    change HEq
      (((GradedQuasicoherentAlgebra.degree 1).map eAlg.hom).hom.val.app (op U)
        (((gradedSymmetricAlgebraDegreeOneIso X).inv.app L.toQuasicoherent).hom.val.app
          (op U) s)) _
    rw [GradedQuasicoherentAlgebra.degree_map_hom eAlg.hom 1]
    refine (eqToHom_val_heq' (GradedQuasicoherentAlgebra.degree_obj_obj
      M.gradedSymmetricAlgebra 1).symm U _).trans ?_
    have hinner : HEq
        ((eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj L.gradedSymmetricAlgebra 1)).val.app
          (op U) (((gradedSymmetricAlgebraDegreeOneIso X).inv.app
            L.toQuasicoherent).hom.val.app (op U) s))
        (L.degreeOneComponentIso.hom.val.app (op U) s) := by
      refine (eqToHom_val_heq' (GradedQuasicoherentAlgebra.degree_obj_obj
        L.gradedSymmetricAlgebra 1) U _).trans ?_
      rw [gradedSymmetricAlgebraDegreeOneIso_inv_app_hom]
      refine (eqToHom_val_heq' _ U _).trans ?_
      exact (eqToHom_val_heq' (L.gradedSymmetricAlgebra_obj_X 1).symm U _).symm
    exact heq_of_eq (congrArg ((eAlg.hom.hom.hom.hom 1).val.app (op U)) (eq_of_heq hinner))
  have hR_heq : HEq
      ((eQC.hom ≫ (gradedSymmetricAlgebraDegreeOneIso X).inv.app
        M.toQuasicoherent).hom.val.app (op U) s)
      (M.degreeOneComponentIso.hom.val.app (op U) (e.hom.hom.val.app (op U) s)) := by
    change HEq
      (((gradedSymmetricAlgebraDegreeOneIso X).inv.app M.toQuasicoherent).hom.val.app (op U)
        (e.hom.hom.val.app (op U) s)) _
    rw [gradedSymmetricAlgebraDegreeOneIso_inv_app_hom]
    refine (eqToHom_val_heq' _ U _).trans ?_
    exact (eqToHom_val_heq' (M.gradedSymmetricAlgebra_obj_X 1).symm U _).symm
  exact eq_of_heq (hL_heq.symm.trans ((heq_of_eq hcomp.symm).trans hR_heq))

/-- For a closed immersion `L.toProjectiveSpace K b hb`, every standard affine chart ring
homomorphism `L.projectiveSpaceChartHom K b i₀` is surjective. -/
lemma surjective_projectiveSpaceChartHom_of_isClosedImmersion (K : Type u) [Field K]
    {W : Scheme.{u}} [W.Over (Spec (.of K))] (L : InvertibleSheaf W) {k : ℕ}
    (b : Fin (k + 1) → Γ(L.obj, ⊤)) (hb : L.IsGeneratingSectionFamily b)
    (hi : IsClosedImmersion (L.toProjectiveSpace K b hb)) (i₀ : Fin (k + 1)) :
    Function.Surjective (L.projectiveSpaceChartHom K b i₀) := by
  let U := L.obj.nonvanishingLocus (b i₀)
  have hpre : L.toProjectiveSpace K b hb ⁻¹ᵁ projectiveSpaceBasicOpen K k i₀ = U :=
    L.toProjectiveSpace_preimage_basicOpen b hb i₀
  have hres : IsClosedImmersion ((L.toProjectiveSpace K b hb).resLE
      (projectiveSpaceBasicOpen K k i₀) U hpre.ge) := by
    have heq_ι : ∀ {W₁ W₂ : W.Opens} (e : W₁ = W₂),
        (eqToIso (congrArg Scheme.Opens.toScheme e)).hom ≫ W₂.ι = W₁.ι := by
      rintro W₁ W₂ rfl; simp
    have heq : (L.toProjectiveSpace K b hb).resLE (projectiveSpaceBasicOpen K k i₀) U hpre.ge =
        (eqToIso (congrArg Scheme.Opens.toScheme hpre.symm)).hom ≫
          ((L.toProjectiveSpace K b hb) ∣_ projectiveSpaceBasicOpen K k i₀) := by
      rw [← cancel_mono (projectiveSpaceBasicOpen K k i₀).ι, Category.assoc,
        morphismRestrict_ι, Scheme.Hom.resLE_comp_ι, ← Category.assoc, heq_ι hpre.symm]
    rw [heq]
    infer_instance
  have haffU : IsAffineOpen U := by
    let _ : IsAffine (projectiveSpaceBasicOpen K k i₀).toScheme :=
      isAffineOpen_projectiveSpaceBasicOpen K k i₀
    have haff_pre : IsAffineOpen
        (L.toProjectiveSpace K b hb ⁻¹ᵁ projectiveSpaceBasicOpen K k i₀) :=
      isAffine_of_isAffineHom ((L.toProjectiveSpace K b hb) ∣_ projectiveSpaceBasicOpen K k i₀)
    exact hpre ▸ haff_pre
  have hcl1 : IsClosedImmersion (U.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K b i₀))) := by
    rw [← L.resLE_toProjectiveSpace_comp_chartIsoSpec b hb i₀]
    infer_instance
  have _ : IsIso U.toSpecΓ := by rw [← haffU.isoSpec_hom]; infer_instance
  have hcl2 : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K b i₀))) := by
    have hcomp : Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K b i₀)) =
        inv U.toSpecΓ ≫ (U.toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K b i₀))) := by
      simp
    rw [hcomp]
    infer_instance
  have htop := (IsClosedImmersion.isAffine_surjective_of_isAffine
    (Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K b i₀)))).2
  intro y
  let eR := (Scheme.ΓSpecIso (.of (MvPolynomial (Fin k) K))).commRingCatIsoToRingEquiv
  let eS := (Scheme.ΓSpecIso (.of Γ(W, U))).commRingCatIsoToRingEquiv
  obtain ⟨x, hx⟩ := htop (eS.symm y)
  refine ⟨eR x, ?_⟩
  have hnat : eS ((Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom K b i₀))).appTop x) =
      L.projectiveSpaceChartHom K b i₀ (eR x) :=
    congr($(Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (L.projectiveSpaceChartHom K b i₀))) x)
  rw [← hnat, hx, RingEquiv.apply_symm_apply]

private lemma projectiveSpace_toProjectiveSpace_universal_eq_id (K : Type u) [Field K] (k : ℕ) :
    (projectiveSpaceTwistingOne K k).toProjectiveSpace K (projectiveSpaceCoordSection K k)
      (isGeneratingSectionFamily_projectiveSpaceCoordSection K k) =
      𝟙 (projectiveSpace K k) := by
  let P := projectiveSpace K k
  let O1 := projectiveSpaceTwistingOne K k
  let Z := projectiveSpaceCoordSection K k
  let hZ := isGeneratingSectionFamily_projectiveSpaceCoordSection K k
  let UP := projectiveSpaceUniversalFamily K k
  let Sf := UP.pullback (𝟙 P)
  let φ : Sf.lineBundle ≅ O1 := invIsoMk ((Scheme.Modules.pullbackId P).app O1.obj)
  have hφ : ∀ i : Fin (k + 1), φ.hom.hom.app ⊤ (Sf.sections i) = Z i := fun i ↦ by
    change ((Scheme.Modules.pullbackId P).hom.app O1.obj).app ⊤
      (Scheme.Hom.pullbackSectionsLE (𝟙 P) O1.obj ⊤ ⊤ (Scheme.Hom.preimage_top (𝟙 P)).ge
        (Z i)) = Z i
    exact pullbackId_hom_app_pullbackSectionsLE O1.obj (Z i) (Scheme.Hom.preimage_top (𝟙 P)).ge
  rw [← InvertibleSheaf.toProjectiveSpace_eq_of_iso Sf.isGeneratingSectionFamily hZ φ hφ]
  exact InvertibleSheaf.toProjectiveSpace_pullback_universalFamily (𝟙 P)

private lemma injective_projectiveSpace_chartHom (K : Type u) [Field K] (k : ℕ)
    (i₀ : Fin (k + 1)) :
    Function.Injective ((projectiveSpaceTwistingOne K k).projectiveSpaceChartHom K
      (projectiveSpaceCoordSection K k) i₀) := by
  let P := projectiveSpace K k
  let O1 := projectiveSpaceTwistingOne K k
  let Z := projectiveSpaceCoordSection K k
  let hZ := isGeneratingSectionFamily_projectiveSpaceCoordSection K k
  let V₀ := O1.obj.nonvanishingLocus (Z i₀)
  have hpre : O1.toProjectiveSpace K Z hZ ⁻¹ᵁ projectiveSpaceBasicOpen K k i₀ = V₀ :=
    O1.toProjectiveSpace_preimage_basicOpen Z hZ i₀
  have hid : O1.toProjectiveSpace K Z hZ = 𝟙 P :=
    projectiveSpace_toProjectiveSpace_universal_eq_id K k
  have hV_eq : V₀ = projectiveSpaceBasicOpen K k i₀ := by
    rw [← hpre, hid]
    rfl
  have heq : (O1.toProjectiveSpace K Z hZ).resLE (projectiveSpaceBasicOpen K k i₀) V₀ hpre.ge =
      (eqToIso (congrArg Scheme.Opens.toScheme hV_eq)).hom := by
    have heq_ι : ∀ {U₁ U₂ : P.Opens} (e : U₁ = U₂),
        (eqToIso (congrArg Scheme.Opens.toScheme e)).hom ≫ U₂.ι = U₁.ι := by
      rintro U₁ U₂ rfl; simp
    rw [← cancel_mono (projectiveSpaceBasicOpen K k i₀).ι, Scheme.Hom.resLE_comp_ι, hid,
      Category.comp_id, heq_ι hV_eq]
  have hiso_res : IsIso ((O1.toProjectiveSpace K Z hZ).resLE
      (projectiveSpaceBasicOpen K k i₀) V₀ hpre.ge) := by
    rw [heq]; infer_instance
  have hcomp := O1.resLE_toProjectiveSpace_comp_chartIsoSpec (R := K) Z hZ i₀
  have haffV₀ : IsAffineOpen V₀ := by
    rw [hV_eq]
    exact isAffineOpen_projectiveSpaceBasicOpen K k i₀
  have _ : IsIso V₀.toSpecΓ := by rw [← haffV₀.isoSpec_hom]; infer_instance
  have hiso_spec : IsIso (Spec.map (CommRingCat.ofHom (O1.projectiveSpaceChartHom K Z i₀))) := by
    have heq2 : Spec.map (CommRingCat.ofHom (O1.projectiveSpaceChartHom K Z i₀)) =
        inv V₀.toSpecΓ ≫ ((O1.toProjectiveSpace K Z hZ).resLE
          (projectiveSpaceBasicOpen K k i₀) V₀ hpre.ge ≫
          (projectiveSpaceChartIsoSpec K k i₀).hom) := by
      rw [hcomp, IsIso.inv_hom_id_assoc]
    rw [heq2]
    infer_instance
  let iso_spec := asIso (Spec.map (CommRingCat.ofHom (O1.projectiveSpaceChartHom K Z i₀)))
  have hiso_app :
      IsIso (Spec.map (CommRingCat.ofHom (O1.projectiveSpaceChartHom K Z i₀))).appTop :=
    ⟨iso_spec.inv.appTop,
      by rw [← Scheme.Hom.comp_appTop, show iso_spec.inv ≫ Spec.map _ = 𝟙 _ from
          iso_spec.inv_hom_id, Scheme.Hom.id_appTop],
      by rw [← Scheme.Hom.comp_appTop, show Spec.map _ ≫ iso_spec.inv = 𝟙 _ from
          iso_spec.hom_inv_id, Scheme.Hom.id_appTop]⟩
  have hiso_hom : IsIso (CommRingCat.ofHom (O1.projectiveSpaceChartHom K Z i₀)) := by
    have h1 : CommRingCat.ofHom (O1.projectiveSpaceChartHom K Z i₀) =
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin k) K))).inv ≫
          (Spec.map (CommRingCat.ofHom (O1.projectiveSpaceChartHom K Z i₀))).appTop ≫
          (Scheme.ΓSpecIso (.of Γ(P, V₀))).hom := by
      rw [eq_comm, Iso.inv_comp_eq]
      exact Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (O1.projectiveSpaceChartHom K Z i₀))
    rw [h1]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective
    (CommRingCat.ofHom (O1.projectiveSpaceChartHom K Z i₀))).mp hiso_hom |>.1

private lemma dehomog_inj_of_isHomogeneous {K : Type u} [Field K] {k d : ℕ}
    {f : MvPolynomial (Fin (k + 1)) K} (hf : f.IsHomogeneous d)
    (h0 : MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial (Fin k) K)
      (Fin.cases 1 MvPolynomial.X) f = 0) : f = 0 := by
  let ψ := MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial (Fin k) K)
    (Fin.cases (1 : MvPolynomial (Fin k) K) MvPolynomial.X)
  have hcoeff : ∀ m : Fin (k + 1) →₀ ℕ, m ∈ f.support →
      (ψ f).coeff (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ m j.succ) = f.coeff m := by
    intro m hm
    conv_lhs => rw [MvPolynomial.as_sum f, map_sum, MvPolynomial.coeff_sum]
    have hterm (m' : Fin (k + 1) →₀ ℕ) (hm' : m' ∈ f.support) :
        (ψ (MvPolynomial.monomial m' (f.coeff m'))).coeff
            (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ m j.succ) =
          if m' = m then f.coeff m else 0 := by
      have hψm : ψ (MvPolynomial.monomial m' (f.coeff m')) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ m' j.succ)
            (f.coeff m') := by
        rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_of_support_subset _
          (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
        rw [Fin.prod_univ_succ]
        simp only [Fin.cases_zero, one_pow, one_mul, Fin.cases_succ]
        have hfin : (∏ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) K) ^ m' j.succ) =
            MvPolynomial.monomial
              (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ m' j.succ) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
            (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
          refine Finset.prod_congr rfl fun j _ ↦ rfl
        rw [hfin, MvPolynomial.C_mul_monomial, mul_one]
      rw [hψm, MvPolynomial.coeff_monomial]
      by_cases heq : (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ m' j.succ) =
          (Finsupp.equivFunOnFinite.symm fun j : Fin k ↦ m j.succ)
      · simp only [heq, ↓reduceIte]
        have hm_deg : m.sum (fun _ e ↦ e) = d := by
          simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
            hf (MvPolynomial.mem_support_iff.mp hm)
        have hm'_deg : m'.sum (fun _ e ↦ e) = d := by
          simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using
            hf (MvPolynomial.mem_support_iff.mp hm')
        have hsuc : ∀ j : Fin k, m' j.succ = m j.succ := fun j ↦ by
          have h2 := congrArg (fun g : Fin k →₀ ℕ ↦ g j) heq
          simpa using h2
        have hsum_eq : (∑ i : Fin (k + 1), m' i) = ∑ i : Fin (k + 1), m i := by
          have h1 : (∑ i : Fin (k + 1), m' i) = m'.sum (fun _ e ↦ e) :=
            (Finsupp.sum_fintype m' (fun _ e ↦ e) (fun _ ↦ rfl)).symm
          have h2 : (∑ i : Fin (k + 1), m i) = m.sum (fun _ e ↦ e) :=
            (Finsupp.sum_fintype m (fun _ e ↦ e) (fun _ ↦ rfl)).symm
          rw [h1, h2, hm'_deg, hm_deg]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum_eq
        have hsum_s : (∑ j : Fin k, m' j.succ) = ∑ j : Fin k, m j.succ :=
          Finset.sum_congr rfl fun j _ ↦ hsuc j
        have h0' : m' 0 = m 0 := by omega
        have hm'_eq : m' = m := by
          ext i
          refine Fin.cases h0' hsuc i
        simp only [hm'_eq, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
        symm
        rw [ite_eq_right_iff]
        intro hmeq
        subst hmeq
        exact (heq rfl).elim
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hm]
  ext m
  by_cases hm : m ∈ f.support
  · have h1 := hcoeff m hm
    rw [h0, AddMonoidAlgebra.coeff_zero] at h1
    exact h1.symm
  · exact MvPolynomial.notMem_support_iff.mp hm

private lemma injective_evalPieceToNpow_projectiveSpace (K : Type u) [Field K] (k d : ℕ) :
    Function.Injective (evalPieceToNpow K (projectiveSpaceTwistingOne K k)
      (projectiveSpaceCoordSection K k) d) := by
  let P := projectiveSpace K k
  let O1 := projectiveSpaceTwistingOne K k
  let Z := projectiveSpaceCoordSection K k
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [evalPieceToNpow_eq_zero_iff] at hp
  let V₀ := O1.obj.nonvanishingLocus (Z 0)
  have h1 := restrictGradedSections_eval_eq_polynomial (K := K) O1 Z (i₀ := 0) d p.2
  dsimp only at h1
  rw [hp, map_zero] at h1
  let e₀ : Γ(O1.obj, V₀) := O1.obj.presheaf.map V₀.leTop.op (Z 0)
  have he₀ : O1.obj.nonvanishingLocus e₀ = V₀ := by
    dsimp only [e₀]; rw [Scheme.Modules.nonvanishingLocus_map]; exact inf_idem V₀
  let Φ := O1.polynomialGradedSectionRingAlgEquiv e₀ he₀
  have hpoly0 : Polynomial.C (MvPolynomial.eval₂Hom
      ((P.baseRingToStructurePresheaf K).app (op V₀)).hom
      (fun i ↦ O1.sectionRatio (Z 0) (Z i) le_rfl) p.1) * Polynomial.X ^ d = 0 :=
    Φ.injective (h1.symm.trans (map_zero Φ).symm)
  have hσ0 : MvPolynomial.eval₂Hom ((P.baseRingToStructurePresheaf K).app (op V₀)).hom
      (fun i ↦ O1.sectionRatio (Z 0) (Z i) le_rfl) p.1 = 0 := by
    have hcoeff := congrArg (fun q : Polynomial Γ(P, V₀) ↦ q.coeff d) hpoly0
    simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
  let dehomog : MvPolynomial (Fin (k + 1)) K →+* MvPolynomial (Fin k) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.cases 1 MvPolynomial.X)
  have hcomp : (O1.projectiveSpaceChartHom K Z 0).comp dehomog =
      MvPolynomial.eval₂Hom ((P.baseRingToStructurePresheaf K).app (op V₀)).hom
        (fun i ↦ O1.sectionRatio (Z 0) (Z i) le_rfl) := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · dsimp only [P, V₀, O1, Z]
      simp [dehomog, InvertibleSheaf.projectiveSpaceChartHom_C]
    · refine Fin.cases ?_ ?_ i
      · simp only [RingHom.comp_apply, dehomog, MvPolynomial.eval₂Hom_X', Fin.cases_zero,
          map_one]
        exact (O1.sectionRatio_self (Z 0) le_rfl).symm
      · intro j
        simp only [RingHom.comp_apply, dehomog, MvPolynomial.eval₂Hom_X', Fin.cases_succ,
          InvertibleSheaf.projectiveSpaceChartHom_X]
        rfl
  have hchart0 : O1.projectiveSpaceChartHom K Z 0 (dehomog p.1) = 0 := by
    rw [← RingHom.comp_apply, hcomp, hσ0]
  have hdehom0 : dehomog p.1 = 0 := injective_projectiveSpace_chartHom K k 0 hchart0
  exact Subtype.ext (dehomog_inj_of_isHomogeneous p.2 hdehom0)

private lemma pullbackSectionsLE_top_linearMap_rightInv {X Y : Scheme.{u}}
    (e : X ≅ Y) (M : Y.Modules) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullbackId Y).hom.app M).app ⊤
      (((Scheme.Modules.pullbackCongr e.inv_hom_id).hom.app M).app ⊤
        (((Scheme.Modules.pullbackComp e.inv e.hom).hom.app M).app ⊤
          (e.inv.pullbackSectionsLE ((Scheme.Modules.pullback e.hom).obj M) ⊤ ⊤
            e.inv.preimage_top.ge
            (e.hom.pullbackSectionsLE M ⊤ ⊤ e.hom.preimage_top.ge s)))) = s := by
  have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom e.hom M (⊤ : Y.Opens) e.inv
    (⊤ : X.Opens) e.hom.preimage_top.ge e.inv.preimage_top.ge s
  have h2 := Scheme.Hom.pullbackSectionsLE_congr (g := e.inv ≫ e.hom) (M := M)
    (U := (⊤ : Y.Opens)) (V := (⊤ : Y.Opens))
    (hV := (e.inv ≫ e.hom).preimage_top.ge) e.inv_hom_id s
  rw [h1, h2]
  exact pullbackId_hom_app_pullbackSectionsLE M s (Scheme.Hom.preimage_top (𝟙 Y)).ge

private lemma pullbackSectionsLE_top_injective_of_iso {X Y : Scheme.{u}}
    (e : X ≅ Y) (M : Y.Modules) :
    Function.Injective (e.hom.pullbackSectionsLE M ⊤ ⊤ e.hom.preimage_top.ge) := by
  intro a b hab
  rw [← pullbackSectionsLE_top_linearMap_rightInv e M a,
    ← pullbackSectionsLE_top_linearMap_rightInv e M b, hab]

private def pullbackSectionsLE_top_linearMap {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (M : Y.Modules) :
    Γ(M, ⊤) →ₗ[K] Γ((Scheme.Modules.pullback f).obj M, ⊤) where
  toFun := f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge
  map_add' _ _ := map_add _ _ _
  map_smul' c s := by
    change f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge (c • s) =
      c • f.pullbackSectionsLE M ⊤ ⊤ f.preimage_top.ge s
    rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections,
      map_smulₛₗ]
    congr 1
    rw [Scheme.Modules.baseRingToGlobalSections_apply K Y c,
      Scheme.Modules.baseRingToGlobalSections_apply K X c,
      show f.appLE ⊤ ⊤ f.preimage_top.ge = f.appTop from (Scheme.Hom.app_eq_appLE f).symm,
      ← ConcreteCategory.comp_apply (Y ↘ Spec (.of K)).appTop f.appTop,
      ← Scheme.Hom.comp_appTop, comp_over f (Spec (.of K))]

private def pullbackIso_sectionsLinearEquiv {K : Type u} [Field K]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    (e : X ≅ Y) [Scheme.Hom.IsOver e.hom (Spec (.of K))]
    (M : Y.Modules) :
    Γ((Scheme.Modules.pullback e.hom).obj M, ⊤) ≃ₗ[K] Γ(M, ⊤) :=
  (LinearEquiv.ofBijective (pullbackSectionsLE_top_linearMap e.hom M) ⟨by
    exact pullbackSectionsLE_top_injective_of_iso e M, by
    intro s
    let N := (Scheme.Modules.pullback e.hom).obj M
    let Φ := ((Scheme.Modules.pullbackId Y).hom.app M).app ⊤ ∘
      ((Scheme.Modules.pullbackCongr e.inv_hom_id).hom.app M).app ⊤ ∘
      ((Scheme.Modules.pullbackComp e.inv e.hom).hom.app M).app ⊤
    have hΦ_inj : Function.Injective Φ :=
      (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullbackId Y).hom.app M).app ⊤)).1.comp
        ((ConcreteCategory.bijective_of_isIso
          (((Scheme.Modules.pullbackCongr e.inv_hom_id).hom.app M).app ⊤)).1.comp
          (ConcreteCategory.bijective_of_isIso
            (((Scheme.Modules.pullbackComp e.inv e.hom).hom.app M).app ⊤)).1)
    let ψ : Γ(N, ⊤) → Γ(M, ⊤) :=
      fun x ↦ Φ (e.inv.pullbackSectionsLE N ⊤ ⊤ e.inv.preimage_top.ge x)
    have hψ_right : ∀ t, ψ (e.hom.pullbackSectionsLE M ⊤ ⊤ e.hom.preimage_top.ge t) = t :=
      pullbackSectionsLE_top_linearMap_rightInv e M
    have hψ_inj : Function.Injective ψ :=
      hΦ_inj.comp (pullbackSectionsLE_top_injective_of_iso e.symm N)
    refine ⟨ψ s, hψ_inj ?_⟩
    exact hψ_right (ψ s)⟩).symm

private def sectionsLinearEquivOfInvertibleIso {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] {L₁ L₂ : InvertibleSheaf X}
    (e : L₁ ≅ L₂) : Γ(L₁.obj, ⊤) ≃ₗ[K] Γ(L₂.obj, ⊤) :=
  let eMod := (SheafOfModules.isInvertible X).ι.mapIso e
  { toAddEquiv := (Scheme.Modules.sectionsLinearEquiv eMod ⊤).toAddEquiv
    map_smul' := fun c x ↦ by
      rw [Scheme.Modules.base_smul_globalSections, Scheme.Modules.base_smul_globalSections]
      exact (Scheme.Modules.sectionsLinearEquiv eMod ⊤).map_smul _ x }

private def equiv_projectiveSpace_npow_aux (K : Type u) [Field K] (k : ℕ)
    [Nontrivial (Fin (k + 1))] (d : ℕ) :
    Γ(((projectiveSpaceTwistingOne K k).npow d).obj, ⊤) ≃ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d :=
  let b := Pi.basisFun K (Fin (k + 1))
  let e := projSymmetricAlgebraIsoProjectiveSpace b
  let _ : e.symm.hom.IsOver (Spec (.of K)) :=
    (inferInstance : e.inv.IsOver (Spec (.of K)))
  let O1_sym := symTwistingOne K (Fin (k + 1) → K)
  let eq1 := sectionsLinearEquivOfInvertibleIso (pullbackNpowIso e.inv O1_sym d).symm
  let eq2 := pullbackIso_sectionsLinearEquiv e.symm (O1_sym.npow d).obj
  let eq3 := sectionsLinearEquivOfInvertibleIso (symTwistingOneNpowIso K (Fin (k + 1) → K) d)
  let eq4 := (TauCeti.SymmetricAlgebra.homogeneousSubmoduleLinearEquivTwistingSheafTop d b).symm
  let eq5 :=
    TauCeti.SymmetricAlgebra.homogeneousSubmoduleEquivMvPolynomial K (Fin (k + 1) → K) b d
  eq1.trans (eq2.trans (eq3.trans (eq4.trans eq5)))

private def equiv_projectiveSpace_npow (K : Type u) [Field K] {k : ℕ} (hk : 1 ≤ k)
    (d : ℕ) :
    Γ(((projectiveSpaceTwistingOne K k).npow d).obj, ⊤) ≃ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d :=
  have : Nontrivial (Fin (k + 1)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  equiv_projectiveSpace_npow_aux K k d

private lemma surjective_evalPieceToNpow_projectiveSpace (K : Type u) [Field K] {k : ℕ}
    (hk : 1 ≤ k) (d : ℕ) :
    Function.Surjective (evalPieceToNpow K (projectiveSpaceTwistingOne K k)
      (projectiveSpaceCoordSection K k) d) := by
  let eqv := equiv_projectiveSpace_npow K hk d
  have _ : Module.Finite K (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K d) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin (k + 1)) K d)
  have _ : Module.Finite K Γ(((projectiveSpaceTwistingOne K k).npow d).obj, ⊤) :=
    Module.Finite.equiv eqv.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eqv.finrank_eq.symm).mp
    (injective_evalPieceToNpow_projectiveSpace K k d)

/-- If `L.toProjectiveSpace K b hb` is a closed immersion into `ℙ^k_K` (`k ≥ 1`), then the
degree-`d` evaluation map `evalPieceToNpow K L b d` is surjective for all sufficiently large `d`. -/
lemma surjective_evalPieceToNpow_of_toProjectiveSpace_closedImmersion (K : Type u) [Field K]
    {W : Scheme.{u}} [W.Over (Spec (.of K))]
    (L : InvertibleSheaf W) {k : ℕ} (hk : 1 ≤ k)
    (b : Fin (k + 1) → Γ(L.obj, ⊤)) (hb : L.IsGeneratingSectionFamily b)
    (hi : IsClosedImmersion (L.toProjectiveSpace K b hb)) :
    ∃ D : ℕ, ∀ d ≥ D, Function.Surjective (evalPieceToNpow K L b d) := by
  obtain ⟨D, hD⟩ := surjective_toProjectiveSpace_pullbackSections_npow K L b hb hi
  refine ⟨D, fun d hd ↦ ?_⟩
  let P := projectiveSpace K k
  let O1 := projectiveSpaceTwistingOne K k
  let Z := projectiveSpaceCoordSection K k
  let i := L.toProjectiveSpace K b hb
  let η := L.pullbackTwistingIsoOfToProjectiveSpace K b hb
  let Φ : O1.globalSectionRing →+* L.globalSectionRing :=
    (InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤).toRingHom.comp
      ((CommMon.restrictGradedSections _ (homOfLE i.preimage_top.ge)).comp
        (InvertibleSheaf.pullbackGradedSectionRingGradedHom i O1 ⊤).toRingHom)
  have hΦ_eval : ∀ p : MvPolynomial (Fin (k + 1)) K,
      Φ (globalSectionRingEvalGradedHom K O1 Z p) = globalSectionRingEvalGradedHom K L b p := by
    intro p
    have hcomp : Φ.comp (globalSectionRingEvalGradedHom K O1 Z).toRingHom =
        (globalSectionRingEvalGradedHom K L b).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_)
      · change (InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤)
            (CommMon.restrictGradedSections _ (homOfLE i.preimage_top.ge)
              (InvertibleSheaf.pullbackGradedSectionRingGradedHom i O1 ⊤
                (globalSectionRingEvalGradedHom K O1 Z (MvPolynomial.C c)))) =
          globalSectionRingEvalGradedHom K L b (MvPolynomial.C c)
        rw [globalSectionRingEvalGradedHom_C, globalSectionRingEvalGradedHom_C,
          InvertibleSheaf.pullbackGradedSectionRingGradedHom_algebraMap,
          CommMon.restrictGradedSections_algebraMap, AlgEquiv.commutes]
        congr 1
        rw [Scheme.Modules.baseRingToGlobalSections_apply K P c,
          Scheme.Modules.baseRingToGlobalSections_apply K W c]
        change (i.appLE ⊤ ⊤ i.preimage_top.ge)
          ((P ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) = _
        have hi_app : (i.appLE ⊤ ⊤ i.preimage_top.ge)
            ((P ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) =
            i.appTop ((P ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) := by
          rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
          have hpre_eq : homOfLE i.preimage_top.ge =
              eqToHom (rfl : (⊤ : W.Opens) = i ⁻¹ᵁ ⊤) :=
            Subsingleton.elim _ _
          rw [hpre_eq, eqToHom_refl]
          erw [op_id, W.presheaf.map_id, ConcreteCategory.id_apply]
        rw [hi_app, ← ConcreteCategory.comp_apply (P ↘ Spec (.of K)).appTop i.appTop,
          ← Scheme.Hom.comp_appTop, comp_over i (Spec (.of K))]
      · change (InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤)
            (CommMon.restrictGradedSections _ (homOfLE i.preimage_top.ge)
              (InvertibleSheaf.pullbackGradedSectionRingGradedHom i O1 ⊤
                (globalSectionRingEvalGradedHom K O1 Z (MvPolynomial.X j)))) =
          globalSectionRingEvalGradedHom K L b (MvPolynomial.X j)
        rw [globalSectionRingEvalGradedHom_X, globalSectionRingEvalGradedHom_X,
          InvertibleSheaf.toGlobalDegreeOneSection_apply,
          InvertibleSheaf.pullbackGradedSectionRingGradedHom_toDegreeOneSection]
        erw [InvertibleSheaf.restrictGradedSections_toDegreeOneSection]
        rw [gradedSectionRingAlgEquivOfIso_toDegreeOneSection,
          InvertibleSheaf.toGlobalDegreeOneSection_apply]
        congr 1
        erw [← Scheme.Hom.pullbackSectionsLE_apply]
        exact L.pullbackTwistingIsoOfToProjectiveSpace_hom_app_top b hb j
    exact congrArg (fun h : MvPolynomial (Fin (k + 1)) K →+* L.globalSectionRing ↦ h p) hcomp
  let e12_O1 : Γ(O1.gradedSymmetricAlgebra.obj.X d, ⊤) ≃ₗ[Γ(P, ⊤)]
      Γ((O1.npow d).obj, ⊤) :=
    (O1.gradedSectionRingComponentEquiv ⊤ d).trans (Scheme.Modules.sectionsLinearEquiv
      ((SheafOfModules.isInvertible P).ι.mapIso (O1.symmetricPowerIsoNpow d)) ⊤)
  let e12_L : Γ(L.gradedSymmetricAlgebra.obj.X d, ⊤) ≃ₗ[Γ(W, ⊤)]
      Γ((L.npow d).obj, ⊤) :=
    (L.gradedSectionRingComponentEquiv ⊤ d).trans (Scheme.Modules.sectionsLinearEquiv
      ((SheafOfModules.isInvertible W).ι.mapIso (L.symmetricPowerIsoNpow d)) ⊤)
  let iso_O1 : O1.gradedSymmetricAlgebra.obj.X d ≅ (O1.npow d).obj :=
    eqToIso (O1.gradedSymmetricAlgebra_obj_X d) ≪≫
      (SheafOfModules.isInvertible P).ι.mapIso (O1.symmetricPowerIsoNpow d)
  have hsurj_pb : Function.Surjective (i.pullbackSectionsLE
      (O1.gradedSymmetricAlgebra.obj.X d) ⊤ ⊤ i.preimage_top.ge) := by
    intro y
    obtain ⟨t, ht⟩ := hD d hd (((Scheme.Modules.pullback i).mapIso iso_O1).hom.app ⊤ y)
    refine ⟨iso_O1.inv.app ⊤ t, ?_⟩
    have hnat := i.pullbackSectionsLE_naturality (O1.gradedSymmetricAlgebra.obj.X d)
      ⊤ ⊤ i.preimage_top.ge iso_O1.hom (iso_O1.inv.app ⊤ t)
    have hid : iso_O1.hom.app ⊤ (iso_O1.inv.app ⊤ t) = t := hom_app_inv_app iso_O1 ⊤ t
    rw [hid] at hnat
    have hinj : Function.Injective (((Scheme.Modules.pullback i).mapIso iso_O1).hom.app ⊤) :=
      (ConcreteCategory.bijective_of_isIso _).1
    exact hinj (hnat.trans ht)
  let φ_deg : Γ(O1.gradedSymmetricAlgebra.obj.X d, ⊤) →
      Γ(L.gradedSymmetricAlgebra.obj.X d, ⊤) :=
    fun x ↦ (Φ (DirectSum.of (fun n ↦ Γ(O1.gradedSymmetricAlgebra.obj.X n, ⊤)) d x)) d
  have hΦ_of : ∀ x : Γ(O1.gradedSymmetricAlgebra.obj.X d, ⊤),
      Φ (DirectSum.of _ d x) = DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d
        (φ_deg x) := by
    intro x
    have hmem : DirectSum.of (fun n ↦ Γ(O1.gradedSymmetricAlgebra.obj.X n, ⊤)) d x ∈
        O1.gradedSectionRingGrading ⊤ d :=
      O1.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading d x
    have hmem1 := (InvertibleSheaf.pullbackGradedSectionRingGradedHom i O1 ⊤).map_mem hmem
    have hmem2 : CommMon.restrictGradedSections
        (((InvertibleSheaf.pullback i).obj O1).gradedSymmetricAlgebra.obj)
        (homOfLE i.preimage_top.ge)
        (InvertibleSheaf.pullbackGradedSectionRingGradedHom i O1 ⊤ (DirectSum.of _ d x)) ∈
        ((InvertibleSheaf.pullback i).obj O1).gradedSectionRingGrading ⊤ d := by
      have hm2 := (CommMon.restrictGradedSectionsGradedHom
        (((InvertibleSheaf.pullback i).obj O1).gradedSymmetricAlgebra.obj)
        (homOfLE i.preimage_top.ge)).map_mem hmem1
      simpa only [← GradedRingHom.coe_toRingHom,
        CommMon.restrictGradedSectionsGradedHom_toRingHom] using hm2
    have hmem3 : Φ (DirectSum.of _ d x) ∈ L.gradedSectionRingGrading ⊤ d :=
      (InvertibleSheaf.gradedSectionRingAlgEquivOfIso_mem_grade_iff η ⊤ d _).mpr hmem2
    obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hmem3
    have ha' : a = φ_deg x := by
      have h1 := congrArg (fun z : L.globalSectionRing ↦ z d) ha
      simpa [φ_deg] using h1
    exact ha'.symm ▸ ha.symm
  have hsurj_φ : Function.Surjective φ_deg := by
    intro y
    let y_ring := (InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤).symm
      (DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d y)
    have hy_mem : y_ring ∈ ((InvertibleSheaf.pullback i).obj O1).gradedSectionRingGrading ⊤ d :=
      (InvertibleSheaf.gradedSectionRingAlgEquivOfIso_mem_grade_iff η ⊤ d y_ring).mp (by
        rw [AlgEquiv.apply_symm_apply]
        exact L.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading d y)
    obtain ⟨y₁, hy₁⟩ := DirectSum.mem_summand.mp hy_mem
    have hy₁_eq : InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤ (DirectSum.of _ d y₁) =
        DirectSum.of _ d y := by
      rw [hy₁]
      exact (InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤).apply_symm_apply _
    let M := ((InvertibleSheaf.pullback i).obj O1).gradedSymmetricAlgebra.obj.X d
    let y₂ : Γ(M, i ⁻¹ᵁ ⊤) := M.presheaf.map (eqToHom i.preimage_top).op y₁
    have hy₂_res : M.presheaf.map (homOfLE i.preimage_top.ge).op y₂ = y₁ := by
      dsimp only [y₂]
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      have hcomp : homOfLE i.preimage_top.ge ≫ eqToHom i.preimage_top = 𝟙 (⊤ : W.Opens) :=
        Subsingleton.elim _ _
      rw [hcomp, op_id, M.presheaf.map_id, ConcreteCategory.id_apply]
    let e_pb := InvertibleSheaf.pullbackGradedSymmetricAlgebraIso i O1
    let N := (GradedQuasicoherentAlgebra.pullback i).obj O1.gradedSymmetricAlgebra
    let y₃ : Γ(N.obj.X d, i ⁻¹ᵁ ⊤) := (e_pb.inv.hom.hom.hom d).app (i ⁻¹ᵁ ⊤) y₂
    let y₄ : Γ((Scheme.Modules.pullback i).obj (O1.gradedSymmetricAlgebra.obj.X d), ⊤) :=
      ((eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X i
        O1.gradedSymmetricAlgebra d)).hom.app ⊤)
        ((N.obj.X d).presheaf.map (homOfLE i.preimage_top.ge).op y₃)
    obtain ⟨x, hx⟩ := hsurj_pb y₄
    refine ⟨x, ?_⟩
    have hx_pb : ((eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X i
        O1.gradedSymmetricAlgebra d)).inv.app ⊤)
        (i.pullbackSectionsLE (O1.gradedSymmetricAlgebra.obj.X d) ⊤ ⊤ i.preimage_top.ge x) =
        (N.obj.X d).presheaf.map (homOfLE i.preimage_top.ge).op y₃ := by
      rw [hx]
      exact inv_app_hom_app (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X i
        O1.gradedSymmetricAlgebra d)) ⊤ _
    have hx_pb' : (eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X i
        O1.gradedSymmetricAlgebra d)).inv.app (i ⁻¹ᵁ ⊤)
        (i.pullbackSections (O1.gradedSymmetricAlgebra.obj.X d) ⊤ x) = y₃ := by
      let f_map := (N.obj.X d).presheaf.map (homOfLE i.preimage_top.ge).op
      have hinj_res : Function.Injective f_map := by
        have hcomp2 :
            eqToHom i.preimage_top ≫ homOfLE i.preimage_top.ge = 𝟙 (i ⁻¹ᵁ ⊤) :=
          Subsingleton.elim _ _
        intro a b hab
        have ha := congrArg ((N.obj.X d).presheaf.map (eqToHom i.preimage_top).op) hab
        dsimp only [f_map] at ha
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← op_comp, hcomp2, op_id, (N.obj.X d).presheaf.map_id, ConcreteCategory.id_apply] at ha
        exact ha
      apply hinj_res
      change (N.obj.X d).presheaf.map (homOfLE i.preimage_top.ge).op
        (((eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X i
          O1.gradedSymmetricAlgebra d)).inv.app (i ⁻¹ᵁ ⊤))
          (i.pullbackSections (O1.gradedSymmetricAlgebra.obj.X d) ⊤ x)) =
        (N.obj.X d).presheaf.map (homOfLE i.preimage_top.ge).op y₃
      rw [← hx_pb, Scheme.Hom.pullbackSectionsLE_apply]
      exact ((eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X i
        O1.gradedSymmetricAlgebra d)).inv.mapPresheaf.naturality_apply
        (homOfLE i.preimage_top.ge).op _).symm
    have hstep1 : InvertibleSheaf.pullbackGradedSectionRingGradedHom i O1 ⊤ (DirectSum.of _ d x) =
        DirectSum.of (fun n ↦
          Γ(((InvertibleSheaf.pullback i).obj O1).gradedSymmetricAlgebra.obj.X n, i ⁻¹ᵁ ⊤))
          d y₂ := by
      rw [InvertibleSheaf.pullbackGradedSectionRingGradedHom_def, GradedRingHom.comp_apply,
        GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
        GradedQuasicoherentAlgebra.pullbackGradedSections_of,
        Scheme.Hom.pullbackSectionsLE_self,
        CommMon.gradedSectionsGradedHom_apply, CommMon.gradedSectionsMap_of]
      congr 1
      change (e_pb.hom.hom.hom.hom d).app (i ⁻¹ᵁ ⊤)
        (((eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X i
          O1.gradedSymmetricAlgebra d)).inv.app (i ⁻¹ᵁ ⊤))
          (i.pullbackSections (O1.gradedSymmetricAlgebra.obj.X d) ⊤ x)) = y₂
      rw [hx_pb']
      dsimp only [y₃]
      have hcomp : (e_pb.inv.hom.hom.hom d ≫ e_pb.hom.hom.hom.hom d) = 𝟙 _ :=
        congrArg (fun α ↦ α.hom.hom.hom d) e_pb.inv_hom_id
      have hcomp_app := congrArg (fun α :
          (((InvertibleSheaf.pullback i).obj O1).gradedSymmetricAlgebra.obj.toMon.X d) ⟶
          (((InvertibleSheaf.pullback i).obj O1).gradedSymmetricAlgebra.obj.toMon.X d) ↦
          α.app (i ⁻¹ᵁ ⊤) y₂) hcomp
      erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hcomp_app
      exact hcomp_app
    have hstep2 : Φ (DirectSum.of _ d x) =
        DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d y := by
      dsimp only [Φ]
      rw [RingHom.comp_apply, RingHom.comp_apply]
      change (InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤)
        (CommMon.restrictGradedSections _ (homOfLE i.preimage_top.ge)
          (InvertibleSheaf.pullbackGradedSectionRingGradedHom i O1 ⊤ (DirectSum.of _ d x))) = _
      rw [hstep1, CommMon.restrictGradedSections_of, hy₂_res, hy₁_eq]
    dsimp only [φ_deg]
    rw [hstep2, DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤))]
  intro s
  obtain ⟨x, hx⟩ := hsurj_φ (e12_L.symm s)
  obtain ⟨p, hp⟩ := surjective_evalPieceToNpow_projectiveSpace K hk d (e12_O1 x)
  refine ⟨p, ?_⟩
  have hev_p : globalSectionRingEvalGradedHom K O1 Z p.1 = DirectSum.of _ d x := by
    have hmem : globalSectionRingEvalGradedHom K O1 Z p.1 ∈ O1.globalSectionRingGrading d :=
      (globalSectionRingEvalGradedHom K O1 Z).map_mem p.2
    obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hmem
    have ha' : e12_O1 a = e12_O1 x := by
      have hcomp : (globalSectionRingEvalGradedHom K O1 Z p.1) d = a := by
        rw [← ha,
          DirectSum.of_eq_same (β := fun n ↦ Γ(O1.gradedSymmetricAlgebra.obj.X n, ⊤))]
      change e12_O1 ((globalSectionRingEvalGradedHom K O1 Z p.1) d) = e12_O1 x at *
      rwa [← hcomp]
    rw [← ha, e12_O1.injective ha']
  change e12_L ((globalSectionRingEvalGradedHom K L b p.1) d) = s
  rw [← hΦ_eval p.1, hev_p, hΦ_of x,
    DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)), hx,
    e12_L.apply_symm_apply]

end EvalPiece

section GradedPullback

/-- Diagonal `K`-algebra automorphism of `K[X_0, …, X_k]` scaling `X i ↦ μ i * X i`. -/
def diagMvPolyEquiv (K : Type u) [Field K] {k : ℕ} (μ : Fin (k + 1) → K)
    (hμ : ∀ i, μ i ≠ 0) :
    MvPolynomial (Fin (k + 1)) K ≃ₐ[K] MvPolynomial (Fin (k + 1)) K :=
  let toAlg : MvPolynomial (Fin (k + 1)) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.C (μ i) * MvPolynomial.X i
  let invAlg : MvPolynomial (Fin (k + 1)) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    MvPolynomial.aeval fun i ↦ MvPolynomial.C (μ i)⁻¹ * MvPolynomial.X i
  AlgEquiv.ofAlgHom toAlg invAlg
    (MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toAlg, invAlg, MvPolynomial.aeval_X,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [mul_left_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hμ i), map_one, one_mul])
    (MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toAlg, invAlg, MvPolynomial.aeval_X,
        map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [mul_left_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hμ i), map_one, one_mul])

/-- Action of `diagMvPolyEquiv` on the coordinate indeterminate `X i`. -/
@[simp]
lemma diagMvPolyEquiv_apply_X (K : Type u) [Field K] {k : ℕ} (μ : Fin (k + 1) → K)
    (hμ : ∀ i, μ i ≠ 0) (i : Fin (k + 1)) :
    diagMvPolyEquiv K μ hμ (MvPolynomial.X i) = MvPolynomial.C (μ i) * MvPolynomial.X i := by
  simp [diagMvPolyEquiv]

/-- `diagMvPolyEquiv` sends each coordinate indeterminate `X i` to a homogeneous polynomial of
degree `1`. -/
lemma diagMvPolyEquiv_isHomogeneous (K : Type u) [Field K] {k : ℕ} (μ : Fin (k + 1) → K)
    (hμ : ∀ i, μ i ≠ 0) (i : Fin (k + 1)) :
    (diagMvPolyEquiv K μ hμ (MvPolynomial.X i)).IsHomogeneous 1 := by
  rw [diagMvPolyEquiv_apply_X]
  simpa only [zero_add] using
    (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (μ i)).mul
      (MvPolynomial.isHomogeneous_X K i)

/-- If every diagonal eigenvalue `μ i` satisfies `(μ i) ^ e = 1`, then the `e`-th iterate of
`diagMvPolyEquiv` is the identity. -/
lemma diagMvPolyEquiv_iterate_eq_self (K : Type u) [Field K] {k : ℕ} (μ : Fin (k + 1) → K)
    (hμ : ∀ i, μ i ≠ 0) {e : ℕ} (he : ∀ i, μ i ^ e = 1)
    (p : MvPolynomial (Fin (k + 1)) K) :
    ((diagMvPolyEquiv K μ hμ)^[e]) p = p := by
  have hpow (m : ℕ) (q : MvPolynomial (Fin (k + 1)) K) :
      ((diagMvPolyEquiv K μ hμ)^[m]) q =
        MvPolynomial.aeval (fun i ↦ MvPolynomial.C (μ i ^ m) * MvPolynomial.X i) q := by
    induction m generalizing q with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, map_one, one_mul]
      exact (MvPolynomial.aeval_X_left_apply q).symm
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      have hcomp : (diagMvPolyEquiv K μ hμ).toAlgHom.comp
          (MvPolynomial.aeval fun i ↦ MvPolynomial.C (μ i ^ m) * MvPolynomial.X i) =
          MvPolynomial.aeval fun i ↦ MvPolynomial.C (μ i ^ (m + 1)) * MvPolynomial.X i := by
        refine MvPolynomial.algHom_ext fun i ↦ ?_
        change (diagMvPolyEquiv K μ hμ)
            (MvPolynomial.aeval (fun j ↦ MvPolynomial.C (μ j ^ m) * MvPolynomial.X j)
              (MvPolynomial.X i)) = _
        rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul, diagMvPolyEquiv_apply_X]
        change (diagMvPolyEquiv K μ hμ)
            (algebraMap K (MvPolynomial (Fin (k + 1)) K) (μ i ^ m)) * _ = _
        rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, ← pow_succ]
      exact congrArg (fun φ : MvPolynomial (Fin (k + 1)) K →ₐ[K]
          MvPolynomial (Fin (k + 1)) K ↦ φ q) hcomp
  rw [hpow e p]
  simp only [he, map_one, one_mul]
  exact MvPolynomial.aeval_X_left_apply p

/-- Graded ring endomorphism of `(p^* L_X).globalSectionRing` induced by `g : G`. -/
def actGlobalSectionRing {X W : Scheme.{u}} {p : W ⟶ X}
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) :
    ((InvertibleSheaf.pullback p).obj L_X).globalSectionRing →+*
      ((InvertibleSheaf.pullback p).obj L_X).globalSectionRing :=
  let f := (σ g⁻¹).asIso.hom
  let L := (InvertibleSheaf.pullback p).obj L_X
  let η : (InvertibleSheaf.pullback f).obj L ≅ L := invIsoMk (pullbackActIso hσp L_X.obj g)
  (InvertibleSheaf.gradedSectionRingAlgEquivOfIso η ⊤).toRingHom.comp
    ((CommMon.restrictGradedSectionsGradedHom
        (((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj)
        (homOfLE f.preimage_top.ge)).toRingHom.comp
      (InvertibleSheaf.pullbackGradedSectionRingGradedHom f L ⊤).toRingHom)

/-- Explicit formula for `actGlobalSectionRing` on a graded global section. -/
lemma actGlobalSectionRing_apply {X W : Scheme.{u}} {p : W ⟶ X}
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G)
    (x : ((InvertibleSheaf.pullback p).obj L_X).globalSectionRing) :
    actGlobalSectionRing hσp L_X g x =
      InvertibleSheaf.gradedSectionRingAlgEquivOfIso
        (invIsoMk (pullbackActIso hσp L_X.obj g)) ⊤
        (CommMon.restrictGradedSections
          (((InvertibleSheaf.pullback (σ g⁻¹).asIso.hom).obj
            ((InvertibleSheaf.pullback p).obj L_X)).gradedSymmetricAlgebra.obj)
          (homOfLE (σ g⁻¹).asIso.hom.preimage_top.ge)
          (InvertibleSheaf.pullbackGradedSectionRingGradedHom (σ g⁻¹).asIso.hom
            ((InvertibleSheaf.pullback p).obj L_X) ⊤ x)) := by
  simp only [actGlobalSectionRing, RingHom.comp_apply,
    ← GradedRingHom.coe_toRingHom, CommMon.restrictGradedSectionsGradedHom_toRingHom]
  rfl

/-- `actGlobalSectionRing` preserves the degree-`d` homogeneous piece of the global section ring. -/
lemma actGlobalSectionRing_mem_grade {X W : Scheme.{u}} {p : W ⟶ X}
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) (d : ℕ)
    {x : ((InvertibleSheaf.pullback p).obj L_X).globalSectionRing}
    (hx : x ∈ ((InvertibleSheaf.pullback p).obj L_X).globalSectionRingGrading d) :
    actGlobalSectionRing hσp L_X g x ∈
      ((InvertibleSheaf.pullback p).obj L_X).globalSectionRingGrading d := by
  let f := (σ g⁻¹).asIso.hom
  let L := (InvertibleSheaf.pullback p).obj L_X
  let η : (InvertibleSheaf.pullback f).obj L ≅ L := invIsoMk (pullbackActIso hσp L_X.obj g)
  have hmem1 := (InvertibleSheaf.pullbackGradedSectionRingGradedHom f L ⊤).map_mem hx
  have hmem2 : CommMon.restrictGradedSections
      (((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj)
      (homOfLE f.preimage_top.ge)
      (InvertibleSheaf.pullbackGradedSectionRingGradedHom f L ⊤ x) ∈
      ((InvertibleSheaf.pullback f).obj L).gradedSectionRingGrading ⊤ d := by
    have hm2 := (CommMon.restrictGradedSectionsGradedHom
      (((InvertibleSheaf.pullback f).obj L).gradedSymmetricAlgebra.obj)
      (homOfLE f.preimage_top.ge)).map_mem hmem1
    simpa only [← GradedRingHom.coe_toRingHom,
      CommMon.restrictGradedSectionsGradedHom_toRingHom] using hm2
  rw [actGlobalSectionRing_apply]
  exact (InvertibleSheaf.gradedSectionRingAlgEquivOfIso_mem_grade_iff η ⊤ d _).mpr hmem2

/-- If `b i` are eigenvectors for the pullback action of `g` with nonzero eigenvalues `μ i`, then
`actGlobalSectionRing` intertwines `globalSectionRingEvalGradedHom` with `diagMvPolyEquiv`. -/
lemma actGlobalSectionRing_globalSectionRingEvalGradedHom {K : Type u} [Field K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) {k : ℕ}
    (b : Fin (k + 1) → Γ(((InvertibleSheaf.pullback p).obj L_X).obj, ⊤))
    (μ : Fin (k + 1) → K) (hμ : ∀ i, μ i ≠ 0)
    (hEig : ∀ i, pullbackSectionsAct hσp L_X.obj (Scheme.Opens.IsInvariant.top σ) g (b i) =
      μ i • b i)
    (q : MvPolynomial (Fin (k + 1)) K) :
    actGlobalSectionRing hσp L_X g
        (globalSectionRingEvalGradedHom K ((InvertibleSheaf.pullback p).obj L_X) b q) =
      globalSectionRingEvalGradedHom K ((InvertibleSheaf.pullback p).obj L_X) b
        (diagMvPolyEquiv K μ hμ q) := by
  let f := (σ g⁻¹).asIso.hom
  let L := (InvertibleSheaf.pullback p).obj L_X
  let η : (InvertibleSheaf.pullback f).obj L ≅ L := invIsoMk (pullbackActIso hσp L_X.obj g)
  have _ : f.IsOver (Spec (.of K)) := isOver_of_comp_eq (hσp g⁻¹)
  have hcomp : (actGlobalSectionRing hσp L_X g).comp
        (globalSectionRingEvalGradedHom K L b).toRingHom =
      (globalSectionRingEvalGradedHom K L b).toRingHom.comp
        (diagMvPolyEquiv K μ hμ).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun j ↦ ?_)
    · change actGlobalSectionRing hσp L_X g
          (globalSectionRingEvalGradedHom K L b (MvPolynomial.C c)) =
        globalSectionRingEvalGradedHom K L b (diagMvPolyEquiv K μ hμ (MvPolynomial.C c))
      rw [actGlobalSectionRing_apply]
      have hcomm : diagMvPolyEquiv K μ hμ (MvPolynomial.C c) = MvPolynomial.C c :=
        (diagMvPolyEquiv K μ hμ).commutes c
      rw [hcomm, globalSectionRingEvalGradedHom_C,
        InvertibleSheaf.pullbackGradedSectionRingGradedHom_algebraMap,
        CommMon.restrictGradedSections_algebraMap, AlgEquiv.commutes]
      congr 1
      rw [Scheme.Modules.baseRingToGlobalSections_apply K W c]
      change (f.appLE ⊤ ⊤ f.preimage_top.ge)
        ((W ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) = _
      have hf_app : (f.appLE ⊤ ⊤ f.preimage_top.ge)
          ((W ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) =
          f.appTop ((W ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) := by
        rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
        have hpre_eq : homOfLE f.preimage_top.ge =
            eqToHom (rfl : (⊤ : W.Opens) = f ⁻¹ᵁ ⊤) :=
          Subsingleton.elim _ _
        rw [hpre_eq, eqToHom_refl]
        erw [op_id, W.presheaf.map_id, ConcreteCategory.id_apply]
      rw [hf_app, ← ConcreteCategory.comp_apply (W ↘ Spec (.of K)).appTop f.appTop,
        ← Scheme.Hom.comp_appTop, comp_over f (Spec (.of K))]
    · change actGlobalSectionRing hσp L_X g
          (globalSectionRingEvalGradedHom K L b (MvPolynomial.X j)) =
        globalSectionRingEvalGradedHom K L b (diagMvPolyEquiv K μ hμ (MvPolynomial.X j))
      rw [actGlobalSectionRing_apply]
      rw [diagMvPolyEquiv_apply_X, map_mul, globalSectionRingEvalGradedHom_C,
        globalSectionRingEvalGradedHom_X,
        InvertibleSheaf.toGlobalDegreeOneSection_apply,
        InvertibleSheaf.pullbackGradedSectionRingGradedHom_toDegreeOneSection]
      erw [InvertibleSheaf.restrictGradedSections_toDegreeOneSection]
      rw [gradedSectionRingAlgEquivOfIso_toDegreeOneSection]
      have hact_eq : η.hom.hom.app ⊤ (f.pullbackSections L.obj ⊤ (b j) |>
          ((Scheme.Modules.pullback f).obj L.obj).presheaf.map (homOfLE f.preimage_top.ge).op) =
          μ j • b j := by
        rw [← Scheme.Hom.pullbackSectionsLE_apply]
        exact hEig j
      change L.toDegreeOneSection ⊤ (η.hom.hom.app ⊤
          (((Scheme.Modules.pullback f).obj L.obj).presheaf.map (homOfLE f.preimage_top.ge).op
            (f.pullbackSections L.obj ⊤ (b j)))) = _
      rw [hact_eq, Scheme.Modules.base_smul_globalSections, map_smul, Algebra.smul_def]
  exact RingHom.congr_fun hcomp q

/-- Degree-`d` `K`-linear endomorphism of `Γ(L.gradedSymmetricAlgebra.obj.X d, ⊤)` induced by
`actGlobalSectionRing hσp L_X g`. -/
def actDegLinear (K : Type u) [Field K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) (d : ℕ) :
    Γ(((InvertibleSheaf.pullback p).obj L_X).gradedSymmetricAlgebra.obj.X d, ⊤) →ₗ[K]
      Γ(((InvertibleSheaf.pullback p).obj L_X).gradedSymmetricAlgebra.obj.X d, ⊤) :=
  let L := (InvertibleSheaf.pullback p).obj L_X
  { toFun := fun x ↦ (actGlobalSectionRing hσp L_X g (DirectSum.of _ d x)) d
    map_add' := fun x y ↦ by
      rw [map_add (DirectSum.of (fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤)) d) x y,
        map_add, DirectSum.add_apply]
    map_smul' := fun c x ↦ by
      let f := (σ g⁻¹).asIso.hom
      have _ : f.IsOver (Spec (.of K)) := isOver_of_comp_eq (hσp g⁻¹)
      have hc_fix : (f.appLE ⊤ ⊤ f.preimage_top.ge)
          (Scheme.Modules.baseRingToGlobalSections K W c) =
          Scheme.Modules.baseRingToGlobalSections K W c := by
        rw [Scheme.Modules.baseRingToGlobalSections_apply K W c]
        have hf_app : (f.appLE ⊤ ⊤ f.preimage_top.ge)
            ((W ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) =
            f.appTop ((W ↘ Spec (.of K)).appTop ((Scheme.ΓSpecIso (.of K)).inv c)) := by
          rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
          have hpre_eq : homOfLE f.preimage_top.ge =
              eqToHom (rfl : (⊤ : W.Opens) = f ⁻¹ᵁ ⊤) :=
            Subsingleton.elim _ _
          rw [hpre_eq, eqToHom_refl]
          erw [op_id, W.presheaf.map_id, ConcreteCategory.id_apply]
        rw [hf_app, ← ConcreteCategory.comp_apply (W ↘ Spec (.of K)).appTop f.appTop,
          ← Scheme.Hom.comp_appTop, comp_over f (Spec (.of K))]
      have hact_base : actGlobalSectionRing hσp L_X g
          (algebraMap Γ(W, ⊤) L.globalSectionRing
            (Scheme.Modules.baseRingToGlobalSections K W c)) =
          algebraMap Γ(W, ⊤) L.globalSectionRing
            (Scheme.Modules.baseRingToGlobalSections K W c) := by
        rw [actGlobalSectionRing_apply,
          InvertibleSheaf.pullbackGradedSectionRingGradedHom_algebraMap,
          CommMon.restrictGradedSections_algebraMap, AlgEquiv.commutes]
        change (algebraMap Γ(W, ⊤) L.globalSectionRing)
          ((f.appLE ⊤ ⊤ f.preimage_top.ge)
            (Scheme.Modules.baseRingToGlobalSections K W c)) = _
        rw [hc_fix]
      change (actGlobalSectionRing hσp L_X g (DirectSum.of _ d (c • x))) d =
        c • (actGlobalSectionRing hσp L_X g (DirectSum.of _ d x)) d
      rw [Scheme.Modules.base_smul_globalSections, DirectSum.of_smul, Algebra.smul_def,
        map_mul, hact_base, ← Algebra.smul_def, DirectSum.smul_apply,
        Scheme.Modules.base_smul_globalSections] }

/-- Explicit evaluation formula for `actDegLinear` on a degree-`d` global section. -/
lemma actDegLinear_apply (K : Type u) [Field K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) (d : ℕ)
    (x : Γ(((InvertibleSheaf.pullback p).obj L_X).gradedSymmetricAlgebra.obj.X d, ⊤)) :
    actDegLinear K hσp L_X g d x =
      (actGlobalSectionRing hσp L_X g
        (DirectSum.of (fun n ↦
          Γ(((InvertibleSheaf.pullback p).obj L_X).gradedSymmetricAlgebra.obj.X n, ⊤)) d x)) d := by
  rfl

/-- Applying `actGlobalSectionRing` to a degree-`d` summand `DirectSum.of _ d x` lands in degree
`d` with component `actDegLinear K hσp L_X g d x`. -/
lemma actGlobalSectionRing_of_eq (K : Type u) [Field K]
    {X W : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [Scheme.Over W (Spec (.of K))]
    {p : W ⟶ X} [p.IsOver (Spec (.of K))]
    {G : Type*} [Group G] {σ : G →* Aut W}
    (hσp : ∀ g : G, (σ g).asIso.hom ≫ p = p)
    (L_X : InvertibleSheaf X) (g : G) (d : ℕ)
    (x : Γ(((InvertibleSheaf.pullback p).obj L_X).gradedSymmetricAlgebra.obj.X d, ⊤)) :
    actGlobalSectionRing hσp L_X g (DirectSum.of _ d x) =
      DirectSum.of (fun n ↦
          Γ(((InvertibleSheaf.pullback p).obj L_X).gradedSymmetricAlgebra.obj.X n, ⊤)) d
        (actDegLinear K hσp L_X g d x) := by
  let L := (InvertibleSheaf.pullback p).obj L_X
  have hmem := actGlobalSectionRing_mem_grade hσp L_X g d
    (L.gradedSymmetricAlgebra.obj.of_mem_gradedSectionsGrading d x)
  obtain ⟨a, ha⟩ := DirectSum.mem_summand.mp hmem
  have ha' : a = actDegLinear K hσp L_X g d x := by
    have h1 := congrArg (fun z : L.globalSectionRing ↦ z d) ha
    rw [DirectSum.of_eq_same (β := fun n ↦ Γ(L.gradedSymmetricAlgebra.obj.X n, ⊤))] at h1
    change a = actDegLinear K hσp L_X g d x at h1
    exact h1
  exact ha'.symm ▸ ha.symm

open MonoidalClosed in
/-- Every `𝒪_W`-module endomorphism of an invertible sheaf `M` on an integral proper scheme `W`
over an algebraically closed field `K` acts on global sections `Γ(M, ⊤)` by multiplication by a
scalar `c : K`. -/
lemma exists_eq_smul_of_endo_invertible (K : Type u) [Field K]
    {W : Scheme.{u}} [W.Over (Spec (.of K))] [IsIntegral W] [IsProper (W ↘ Spec (.of K))]
    [IsAlgClosed K] (M : InvertibleSheaf W) (u : M.obj ⟶ M.obj) :
    ∃ c : K, ∀ s : Γ(M.obj, ⊤), u.app ⊤ s = c • s := by
  have hbijApp : Function.Bijective (W ↘ Spec (.of K)).appTop :=
    W.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace K
  have hbijΓ : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K W) := by
    have hcomp : Scheme.Modules.baseRingToGlobalSections K W =
        (W ↘ Spec (.of K)).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom := by
      ext c
      exact Scheme.Modules.baseRingToGlobalSections_apply K W c
    rw [hcomp]
    exact hbijApp.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv)
  let eΓ : K ≃+* Γ(W, ⊤) := RingEquiv.ofBijective _ hbijΓ
  let MF := (InvertibleSheaf.toFiniteLocallyFree W).obj M
  have _ : M.obj.IsLocallyFree := MF.property.1
  have _ : M.obj.IsFiniteType :=
    let F : _root_.SheafOfModules W.ringCatSheaf := M.obj
    have : F.IsFinitePresentation := MF.property.2
    inferInstanceAs F.IsFiniteType
  have _ : IsIso (TauCeti.dualTensorIhom (C := W.Modules) M.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree M.obj
  let algHomEnd : K →+* CategoryTheory.End M.obj :=
    (Scheme.Modules.globalSectionsAction M.obj).comp eΓ.toRingHom
  have halg_asHom : ∀ c : K,
      (algHomEnd c).asHom = Scheme.Modules.globalSectionsSmul M.obj (eΓ c) :=
    fun c ↦ congrArg End.asHom (Scheme.Modules.globalSectionsAction_apply M.obj (eΓ c))
  let _ : Algebra K (CategoryTheory.End M.obj) := algHomEnd.toAlgebra' fun c φ ↦ by
    ext1
    rw [End.mul_asHom, End.mul_asHom, halg_asHom]
    exact (Scheme.Modules.globalSectionsSmul_naturality φ.asHom (eΓ c)).symm
  have hsmul_end : ∀ (c : K) (φ : CategoryTheory.End M.obj),
      (c • φ).asHom =
        Scheme.Modules.globalSectionsSmul M.obj (eΓ c) ≫ φ.asHom := fun c φ ↦ by
    change ((algHomEnd c) * φ).asHom = _
    rw [End.mul_asHom, halg_asHom, Scheme.Modules.globalSectionsSmul_naturality]
  let eIhomUnit : (ihom M.obj).obj M.obj ≅ 𝟙_ W.Modules :=
    ((asIso (TauCeti.dualTensorIhom (C := W.Modules) M.obj)).app M.obj).symm ≪≫
      (β_ ((ihom M.obj).obj (𝟙_ W.Modules)) M.obj) ≪≫
      InvertibleSheaf.evaluationDualIsoSheaf M
  let uEquiv : (𝟙_ W.Modules ⟶ 𝟙_ W.Modules) ≃ Γ(𝟙_ W.Modules, ⊤) :=
    Scheme.Modules.unitHomEquivTop (𝟙_ W.Modules)
  have huEquiv_add : ∀ f g : 𝟙_ W.Modules ⟶ 𝟙_ W.Modules,
      uEquiv (f + g) = uEquiv f + uEquiv g := fun f g ↦
    (Scheme.Modules.unitHomEquivTop_apply (𝟙_ W.Modules) (f + g)).trans
      ((Scheme.Modules.unitHomEquivTop_apply (𝟙_ W.Modules) f).symm ▸
        (Scheme.Modules.unitHomEquivTop_apply (𝟙_ W.Modules) g).symm ▸ rfl)
  have huEquiv_comp : ∀ (f : 𝟙_ W.Modules ⟶ 𝟙_ W.Modules)
      (p : 𝟙_ W.Modules ⟶ 𝟙_ W.Modules),
      uEquiv (f ≫ p) = p.app ⊤ (uEquiv f) := fun f p ↦
    Scheme.Modules.unitHomEquivTop_comp _ f p
  let ΦtoFun : CategoryTheory.End M.obj → Γ(𝟙_ W.Modules, ⊤) := fun φ ↦
    uEquiv (curry ((ρ_ M.obj).hom ≫ φ.asHom) ≫ eIhomUnit.hom)
  let hΦ_lin : CategoryTheory.End M.obj ≃ₗ[K] Γ(𝟙_ W.Modules, ⊤) :=
    { toFun := ΦtoFun
      invFun := fun s ↦ End.of ((ρ_ M.obj).inv ≫ uncurry (uEquiv.symm s ≫ eIhomUnit.inv))
      left_inv := fun φ ↦ by
        ext1
        dsimp only [ΦtoFun]
        rw [Equiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          uncurry_curry, Iso.inv_hom_id_assoc]
      right_inv := fun s ↦ by
        dsimp only [ΦtoFun]
        rw [Iso.hom_inv_id_assoc, curry_uncurry, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Equiv.apply_symm_apply]
      map_add' := fun φ ψ ↦ by
        dsimp only [ΦtoFun]
        have hadd : curry ((ρ_ M.obj).hom ≫ (φ + ψ).asHom) =
            curry ((ρ_ M.obj).hom ≫ φ.asHom) + curry ((ρ_ M.obj).hom ≫ ψ.asHom) := by
          let _ : MonoidalPreadditive W.Modules :=
            TauCeti.SheafOfModules.monoidalPreadditive W.sheaf
          apply uncurry_injective
          rw [uncurry_curry, End.add_asHom, Preadditive.comp_add, uncurry_eq,
            MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, ← uncurry_eq,
            ← uncurry_eq, uncurry_curry, uncurry_curry]
        rw [hadd, Preadditive.add_comp, huEquiv_add]
      map_smul' := fun c φ ↦ by
        dsimp only [ΦtoFun, RingHom.id_apply]
        rw [hsmul_end, ← Scheme.Modules.globalSectionsSmul_naturality_assoc (ρ_ M.obj).hom]
        have hwl : M.obj ◁ Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (eΓ c) =
            Scheme.Modules.globalSectionsSmul (M.obj ⊗ 𝟙_ W.Modules) (eΓ c) := by
          apply curry_injective
          have hcoev : curry (𝟙 (M.obj ⊗ 𝟙_ W.Modules)) =
              (ihom.coev M.obj).app (𝟙_ W.Modules) := by
            rw [curry_eq]; simp
          have h1 : curry (M.obj ◁ Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (eΓ c)) =
              Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (eΓ c) ≫
                (ihom.coev M.obj).app (𝟙_ W.Modules) := by
            rw [← Category.comp_id
              (M.obj ◁ Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (eΓ c)),
              curry_natural_left, hcoev]
          have h2 : curry (Scheme.Modules.globalSectionsSmul (M.obj ⊗ 𝟙_ W.Modules) (eΓ c)) =
              (ihom.coev M.obj).app (𝟙_ W.Modules) ≫
                Scheme.Modules.globalSectionsSmul
                  ((ihom M.obj).obj (M.obj ⊗ 𝟙_ W.Modules)) (eΓ c) :=
            (curry_eq _).trans (congrArg ((ihom.coev M.obj).app (𝟙_ W.Modules) ≫ ·)
              (Scheme.Modules.ihom_map_globalSectionsSmul M.obj
                (M.obj ⊗ 𝟙_ W.Modules) (eΓ c)))
          exact h1.trans
            ((Scheme.Modules.globalSectionsSmul_naturality
              ((ihom.coev M.obj).app (𝟙_ W.Modules)) (eΓ c)).trans h2.symm)
        rw [← hwl, curry_natural_left, Category.assoc,
          Scheme.Modules.globalSectionsSmul_naturality, huEquiv_comp]
        have h_app := ConcreteCategory.congr_hom
          (Scheme.Modules.globalSectionsSmul_app (𝟙_ W.Modules) (eΓ c) ⊤) (ΦtoFun φ)
        change ((Scheme.Modules.globalSectionsSmul (𝟙_ W.Modules) (eΓ c)).app ⊤)
          (ΦtoFun φ) = c • ΦtoFun φ
        rw [h_app, Scheme.Modules.base_smul_globalSections]
        change (W.presheaf.map (⊤ : W.Opens).leTop.op (eΓ c)) • ΦtoFun φ =
          eΓ c • ΦtoFun φ
        have hmap : W.presheaf.map (⊤ : W.Opens).leTop.op (eΓ c) = eΓ c := by
          change (W.presheaf.map (𝟙 (op ⊤))) (eΓ c) = eΓ c
          rw [W.presheaf.map_id, ConcreteCategory.id_apply]
        rw [hmap] }
  let eLin : K ≃ₗ[K] Γ(𝟙_ W.Modules, ⊤) :=
    { toFun := fun c ↦ (Scheme.Modules.baseRingToGlobalSections K W c : Γ(W, ⊤))
      invFun := eΓ.symm
      left_inv := eΓ.symm_apply_apply
      right_inv := eΓ.apply_symm_apply
      map_add' := fun a b ↦ map_add (Scheme.Modules.baseRingToGlobalSections K W) a b
      map_smul' := fun a b ↦ by
        change Scheme.Modules.baseRingToGlobalSections K W (a * b) =
          Scheme.Modules.baseRingToGlobalSections K W a *
            Scheme.Modules.baseRingToGlobalSections K W b
        exact map_mul (Scheme.Modules.baseRingToGlobalSections K W) a b }
  have _ : Module.Finite K Γ(𝟙_ W.Modules, ⊤) := LinearEquiv.finiteDimensional eLin
  have _ : Module.Finite K (CategoryTheory.End M.obj) := LinearEquiv.finiteDimensional hΦ_lin.symm
  have hfinEnd : Module.finrank K (CategoryTheory.End M.obj) = 1 := by
    rw [hΦ_lin.finrank_eq, ← eLin.finrank_eq, Module.finrank_self]
  have h1ne0 : (1 : CategoryTheory.End M.obj) ≠ 0 := by
    intro h0
    obtain ⟨x⟩ := (inferInstance : Nonempty W)
    obtain ⟨V, tr, hxV⟩ := Scheme.Modules.exists_mem_trivialization M.obj x
    have h10_V : (1 : Γ(W, V)) ≠ 0 := fun hzero ↦
      (one_ne_zero : (1 : W.presheaf.stalk x) ≠ 0)
        (by rw [← map_one (W.presheaf.germ V x hxV).hom, hzero, map_zero])
    let eV := (Scheme.Modules.trivializationCoordinate M.obj tr (𝟙 V)).symm (1 : Γ(W, V))
    have heV : eV ≠ 0 := by
      intro hzero
      have h10 := congrArg (Scheme.Modules.trivializationCoordinate M.obj tr (𝟙 V)) hzero
      rw [LinearEquiv.apply_symm_apply, map_zero] at h10
      exact h10_V h10
    have happ := congrArg (fun φ : CategoryTheory.End M.obj ↦ φ.asHom.app V eV) h0
    exact heV happ
  have hspan : Submodule.span K {(1 : CategoryTheory.End M.obj)} = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton h1ne0).trans hfinEnd.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top :
    (End.of u : CategoryTheory.End M.obj) ∈ Submodule.span K {(1 : CategoryTheory.End M.obj)})
  refine ⟨c, fun s ↦ ?_⟩
  have h1 := congrArg (fun φ : CategoryTheory.End M.obj ↦ φ.asHom.app ⊤ s) hc.symm
  change u.app ⊤ s = (c • (1 : CategoryTheory.End M.obj)).asHom.app ⊤ s at h1
  rw [h1, hsmul_end, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, End.one_asHom,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have h_app := ConcreteCategory.congr_hom
    (Scheme.Modules.globalSectionsSmul_app M.obj (eΓ c) ⊤) s
  rw [h_app, Scheme.Modules.base_smul_globalSections]
  have hmap : W.presheaf.map (⊤ : W.Opens).leTop.op (eΓ c) = eΓ c := by
    change (W.presheaf.map (𝟙 (op ⊤))) (eΓ c) = eΓ c
    rw [W.presheaf.map_id, ConcreteCategory.id_apply]
  rw [hmap]
  rfl

end GradedPullback

end

end PaperLib.AlgebraicGeometry
