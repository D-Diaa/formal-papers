module

public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjSym
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveProjective
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveWeil
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import PaperLib.AlgebraicGeometry.Picard.Ample
import PaperLib.AlgebraicGeometry.Variety.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.AlgebraicGeometry.AffineScheme
import TauCeti.AlgebraicGeometry.CartierDivisor.Degree
import TauCeti.AlgebraicGeometry.CartierDivisor.Representation
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Scheme-Level Weil Reciprocity on Proper Integral Curves

Constructs `[s₀ : s₁] : Z ⟶ ℙ¹_R` for any base-point-free pair `(s₀, s₁)` on a line
bundle `L` over any `R`-scheme `Z` (identifying `π^* 𝒪(1) ≅ L`), proves finiteness and
transcendence over
a field when `U₀ ≠ ⊤`, and deduces scheme-level Weil reciprocity for arbitrary line bundles on
proper integral `k`-curves from `CurveWeil.weil_algebraic_core`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace AlgebraicGeometry.CurveWeilCurve

section ProjectiveLineMap

/-- The standard homogeneous grading on `SymmetricAlgebra R (Fin 2 → R)`. -/
abbrev plGrading (R : Type u) [CommRing R] :=
  TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

private lemma coord_pow_add_mem {R : Type u} [CommRing R] (n : ℕ) (r : plGrading R n) :
    (r : _root_.SymmetricAlgebra R (Fin 2 → R)) ∈ plGrading R n := r.2

private lemma nonvanishingLocus_res_le {Z : Scheme.{u}} (L : InvertibleSheaf Z)
    (s : Γ(L.obj, ⊤)) {V : Z.Opens} (hV : V ≤ L.obj.nonvanishingLocus s) :
    V ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map V.leTop.op s) := by
  rw [Scheme.Modules.nonvanishingLocus_map]
  exact le_inf le_rfl hV

private def pairTransitionRatio {Z : Scheme.{u}} (L : InvertibleSheaf Z)
    (s₀ s₁ : Γ(L.obj, ⊤)) : Γ(Z, L.obj.nonvanishingLocus s₀) :=
  let U₀ := L.obj.nonvanishingLocus s₀
  (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (nonvanishingLocus_res_le L s₀ le_rfl) (L.obj.presheaf.map U₀.leTop.op s₁)).choose

private lemma pairTransitionRatio_smul {Z : Scheme.{u}} (L : InvertibleSheaf Z)
    (s₀ s₁ : Γ(L.obj, ⊤)) :
    pairTransitionRatio L s₀ s₁ •
        L.obj.presheaf.map (L.obj.nonvanishingLocus s₀).leTop.op s₀ =
      L.obj.presheaf.map (L.obj.nonvanishingLocus s₀).leTop.op s₁ :=
  (Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
    (nonvanishingLocus_res_le L s₀ le_rfl)
    (L.obj.presheaf.map (L.obj.nonvanishingLocus s₀).leTop.op s₁)).choose_spec

private lemma pairTransitionRatio_mul_symm_on_inf {Z : Scheme.{u}} (L : InvertibleSheaf Z)
    (s₀ s₁ : Γ(L.obj, ⊤)) :
    Z.presheaf.map (Opens.infLELeft (L.obj.nonvanishingLocus s₀)
        (L.obj.nonvanishingLocus s₁)).op (pairTransitionRatio L s₀ s₁) *
      Z.presheaf.map (Opens.infLERight (L.obj.nonvanishingLocus s₀)
        (L.obj.nonvanishingLocus s₁)).op (pairTransitionRatio L s₁ s₀) = 1 := by
  let U₀ := L.obj.nonvanishingLocus s₀
  let U₁ := L.obj.nonvanishingLocus s₁
  let i₀ : U₀ ⊓ U₁ ⟶ U₀ := Opens.infLELeft U₀ U₁
  let i₁ : U₀ ⊓ U₁ ⟶ U₁ := Opens.infLERight U₀ U₁
  have hU : U₀ ⊓ U₁ ≤
      L.obj.nonvanishingLocus (L.obj.presheaf.map (U₀ ⊓ U₁).leTop.op s₀) :=
    nonvanishingLocus_res_le L s₀ inf_le_left
  refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hU ?_
  have hs₀ : L.obj.presheaf.map (U₀ ⊓ U₁).leTop.op s₀ =
      L.obj.presheaf.map i₀.op (L.obj.presheaf.map U₀.leTop.op s₀) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hs₀' : L.obj.presheaf.map (U₀ ⊓ U₁).leTop.op s₀ =
      L.obj.presheaf.map i₁.op (L.obj.presheaf.map U₁.leTop.op s₀) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hs₁ : L.obj.presheaf.map (U₀ ⊓ U₁).leTop.op s₁ =
      L.obj.presheaf.map i₁.op (L.obj.presheaf.map U₁.leTop.op s₁) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hs₁' : L.obj.presheaf.map (U₀ ⊓ U₁).leTop.op s₁ =
      L.obj.presheaf.map i₀.op (L.obj.presheaf.map U₀.leTop.op s₁) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have h0 := congrArg (L.obj.presheaf.map i₀.op) (pairTransitionRatio_smul L s₀ s₁)
  have h1 := congrArg (L.obj.presheaf.map i₁.op) (pairTransitionRatio_smul L s₁ s₀)
  rw [Scheme.Modules.map_smul, ← hs₀, ← hs₁'] at h0
  rw [Scheme.Modules.map_smul, ← hs₁, ← hs₀'] at h1
  dsimp only
  rw [mul_comm, mul_smul, h0, h1, one_smul]

private def chartRingHom (R : Type u) [CommRing R] {W : Scheme.{u}} [W.Over (Spec (.of R))]
    (t : Γ(W, ⊤)) : Polynomial R →+* Γ(W, ⊤) :=
  Polynomial.eval₂RingHom
    (((W ↘ Spec (.of R)).appTop.hom).comp (Scheme.ΓSpecIso (.of R)).inv.hom) t

private def pairChartMorph (R : Type u) [CommRing R] {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
    (L : InvertibleSheaf Z) (s₀ s₁ : Γ(L.obj, ⊤)) (i : Fin 2) :
    (![L.obj.nonvanishingLocus s₀, L.obj.nonvanishingLocus s₁] i).toScheme ⟶
      projectiveLine R :=
  match i with
  | ⟨0, _⟩ =>
    let U₀ := L.obj.nonvanishingLocus s₀
    U₀.toScheme.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (chartRingHom R (U₀.topIso.inv (pairTransitionRatio L s₀ s₁)))) ≫
      polynomialChartι R 0
  | ⟨1, _⟩ =>
    let U₁ := L.obj.nonvanishingLocus s₁
    U₁.toScheme.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (chartRingHom R (U₁.topIso.inv (pairTransitionRatio L s₁ s₀)))) ≫
      polynomialChartι R 1

private lemma pairChartMorph_over (R : Type u) [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] (L : InvertibleSheaf Z) (s₀ s₁ : Γ(L.obj, ⊤)) (i : Fin 2) :
    pairChartMorph R L s₀ s₁ i ≫ (projectiveLine R ↘ Spec (.of R)) =
      (![L.obj.nonvanishingLocus s₀, L.obj.nonvanishingLocus s₁] i).toScheme ↘
        Spec (.of R) := by
  have haux {W : Scheme.{u}} [W.Over (Spec (.of R))] (t : Γ(W, ⊤)) (j : Fin 2) :
      (W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartRingHom R t)) ≫
        polynomialChartι R j) ≫ (projectiveLine R ↘ Spec (.of R)) =
      W ↘ Spec (.of R) := by
    have hcomp : CommRingCat.ofHom ((chartRingHom R t).comp (algebraMap R (Polynomial R))) =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (W ↘ Spec (.of R)).appTop := by
      apply CommRingCat.hom_ext
      ext r
      simp [chartRingHom, Polynomial.algebraMap_eq]
    have hnat : W.toSpecΓ ≫ Spec.map (W ↘ Spec (.of R)).appTop =
        (W ↘ Spec (.of R)) ≫ (Spec (.of R)).toSpecΓ :=
      (Scheme.toSpecΓ_naturality (W ↘ Spec (.of R))).symm
    rw [Category.assoc, Category.assoc, polynomialChartι_over, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hcomp, Spec.map_comp, ← Category.assoc, hnat, Category.assoc,
      ← Scheme.isoSpec_Spec_inv, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
  fin_cases i
  · exact haux _ 0
  · exact haux _ 1

private def symmAlgPairHom (R : Type u) [CommRing R] {P : Scheme.{u}} [P.Over (Spec (.of R))]
    (t₀ t₁ : Γ(P, ⊤)) : _root_.SymmetricAlgebra R (Fin 2 → R) →+* Γ(P, ⊤) :=
  let b : R →+* Γ(P, ⊤) :=
    ((P ↘ Spec (.of R)).appTop.hom).comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let _ : Algebra R Γ(P, ⊤) := b.toAlgebra
  (_root_.SymmetricAlgebra.lift
    ((Pi.basisFun R (Fin 2)).constr R ![t₀, t₁])).toRingHom

private lemma symmAlgPairHom_coord (R : Type u) [CommRing R] {P : Scheme.{u}}
    [P.Over (Spec (.of R))] (t₀ t₁ : Γ(P, ⊤)) (i : Fin 2) :
    symmAlgPairHom R t₀ t₁ (coord R i) = ![t₀, t₁] i := by
  let b : R →+* Γ(P, ⊤) :=
    ((P ↘ Spec (.of R)).appTop.hom).comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let _ : Algebra R Γ(P, ⊤) := b.toAlgebra
  have hcoord : coord R i = _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1) := by
    have h := (ι_eq_smul_coord_add_smul_coord R i (Pi.single i (1 : R))).symm
    fin_cases i <;> simpa using h
  rw [hcoord]
  dsimp only [symmAlgPairHom]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.SymmetricAlgebra.lift_ι_apply,
    ← Pi.basisFun_apply R (Fin 2) i, Module.Basis.constr_basis]

private lemma pullback_chart_eq_fromOfGlobalSections (R : Type u) [CommRing R]
    {W P : Scheme.{u}} [Scheme.Over W (Spec (.of R))] [Scheme.Over P (Spec (.of R))]
    (q : P ⟶ W) [q.IsOver (Spec (.of R))]
    (t : Γ(W, ⊤)) (j : Fin 2)
    (t₀ t₁ : Γ(P, ⊤))
    (hj : match j with
      | ⟨0, _⟩ => t₀ = 1 ∧ t₁ = q.appTop t
      | ⟨1, _⟩ => t₀ = q.appTop t ∧ t₁ = 1)
    (hmap : (HomogeneousIdeal.irrelevant (plGrading R)).toIdeal.map
      (symmAlgPairHom R t₀ t₁) = ⊤) :
    q ≫ W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (chartRingHom R t)) ≫
        polynomialChartι R j =
      Proj.fromOfGlobalSections (plGrading R) (symmAlgPairHom R t₀ t₁) hmap := by
  have hu : IsUnit (symmAlgPairHom R t₀ t₁ (coord R j)) := by
    fin_cases j <;> simp only [symmAlgPairHom_coord]
    · rw [hj.1]; exact isUnit_one
    · rw [hj.2]; exact isUnit_one
  rw [Proj.fromOfGlobalSections_eq_toSpecΓ_awayLift
    (symmAlgPairHom R t₀ t₁) hmap one_pos (coord_mem R j) hu]
  have hspec : q ≫ W.toSpecΓ = P.toSpecΓ ≫ Spec.map q.appTop :=
    Scheme.toSpecΓ_naturality q
  rw [← Category.assoc q, hspec, Category.assoc P.toSpecΓ, polynomialChartι_def]
  congr 1
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  apply CommRingCat.hom_ext
  ext x
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (plGrading R)
    (coord_mem R j) x
  have heqv : HomogeneousLocalization.Away.lift (plGrading R) (symmAlgPairHom R t₀ t₁) hu
      (HomogeneousLocalization.Away.mk (plGrading R) (coord_mem R j) n a ha) =
      q.appTop ((chartRingHom R t)
        (awayEquivPolynomial R j
          (HomogeneousLocalization.Away.mk (plGrading R) (coord_mem R j) n a ha))) := by
    rw [HomogeneousLocalization.Away.lift_mk, awayEquivPolynomial_mk]
    have hpow : (symmAlgPairHom R t₀ t₁ (coord R j ^ n)) = 1 := by
      rw [map_pow, symmAlgPairHom_coord]
      fin_cases j
      · simp [hj.1]
      · simp [hj.2]
    have hinv : (↑(hu.unit ^ n)⁻¹ : Γ(P, ⊤)) = 1 := by
      apply Units.val_eq_one.mpr
      rw [inv_eq_one]
      apply Units.val_inj.mp
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← map_pow, hpow, Units.val_one]
    rw [hinv, mul_one]
    let _ : Algebra R Γ(P, ⊤) :=
      (((P ↘ Spec (.of R)).appTop.hom).comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
    let f₁ : _root_.SymmetricAlgebra R (Fin 2 → R) →ₐ[R] Γ(P, ⊤) :=
      { symmAlgPairHom R t₀ t₁ with
        commutes' := fun r ↦ by
          dsimp only [symmAlgPairHom]
          exact AlgHom.commutes _ r }
    let f₂ : _root_.SymmetricAlgebra R (Fin 2 → R) →ₐ[R] Γ(P, ⊤) :=
      { ((q.appTop.hom.comp (chartRingHom R t)).comp (dehomogenize R j).toRingHom) with
        commutes' := fun r ↦ by
          simp only [RingHom.toFun_eq_coe, RingHom.coe_comp, Function.comp_apply,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
          rw [Polynomial.algebraMap_eq]
          dsimp only [chartRingHom]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          have hq : q ≫ (W ↘ Spec (.of R)) = P ↘ Spec (.of R) := by simp
          have hq_app := congrArg Scheme.Hom.appTop hq
          rw [Scheme.Hom.comp_appTop] at hq_app
          exact ConcreteCategory.congr_hom hq_app ((Scheme.ΓSpecIso (.of R)).inv r) }
    change f₁ a = f₂ a
    refine AlgHom.congr_fun (_root_.SymmetricAlgebra.algHom_ext (LinearMap.ext fun v ↦ ?_)) a
    dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [ι_eq_smul_coord_add_smul_coord R j v, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul]
    change v j • f₁ (coord R j) + v j.rev • f₁ (coord R j.rev) =
      v j • f₂ (coord R j) + v j.rev • f₂ (coord R j.rev)
    have hself : f₁ (coord R j) = f₂ (coord R j) := by
      change symmAlgPairHom R t₀ t₁ (coord R j) =
        q.appTop ((chartRingHom R t) (dehomogenize R j (coord R j)))
      rw [symmAlgPairHom_coord, dehomogenize_coord_self, map_one, map_one]
      fin_cases j
      · simp [hj.1]
      · simp [hj.2]
    have hrev : f₁ (coord R j.rev) = f₂ (coord R j.rev) := by
      change symmAlgPairHom R t₀ t₁ (coord R j.rev) =
        q.appTop ((chartRingHom R t) (dehomogenize R j (coord R j.rev)))
      rw [symmAlgPairHom_coord, dehomogenize_coord_rev]
      fin_cases j
      · simp [hj.2, chartRingHom]
      · simp [hj.1, chartRingHom]
    rw [hself, hrev]
  exact heqv.symm

/-- The `R`-linear map `(Fin 2 → R) →ₗ[R] Γ(L.obj, ⊤)` mapping the basis to `(s₀, s₁)`. -/
def pairLinearMap (R : Type u) [CommRing R] {Z : Scheme.{u}} [Z.Over (Spec (.of R))]
    (L : InvertibleSheaf Z) (s₀ s₁ : Γ(L.obj, ⊤)) : (Fin 2 → R) →ₗ[R] Γ(L.obj, ⊤) :=
  (Pi.basisFun R (Fin 2)).constr R ![s₀, s₁]

lemma pairLinearMap_isGenerating (R : Type u) [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] (L : InvertibleSheaf Z) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤) :
    L.IsGeneratingLinearMap R (pairLinearMap R L s₀ s₁) := by
  dsimp only [pairLinearMap]
  rw [InvertibleSheaf.isGeneratingLinearMap_constr_iff,
    InvertibleSheaf.isGeneratingSectionFamily_iff_forall]
  intro z
  have hz : z ∈ L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ := by
    rw [hcov]; trivial
  rcases hz with h0 | h1
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩

/-- The `R`-morphism `Z ⟶ projectiveLine R` defined by a generating pair `(s₀, s₁)`. -/
def pairToProjectiveLine (R : Type u) [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] (L : InvertibleSheaf Z) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤) :
    Z ⟶ projectiveLine R :=
  L.toProjSym R (pairLinearMap R L s₀ s₁) (pairLinearMap_isGenerating R L s₀ s₁ hcov)

@[simp, reassoc]
lemma pairToProjectiveLine_over (R : Type u) [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] (L : InvertibleSheaf Z) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤) :
    pairToProjectiveLine R L s₀ s₁ hcov ≫ (projectiveLine R ↘ Spec (.of R)) =
      Z ↘ Spec (.of R) := by
  dsimp only [pairToProjectiveLine]
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  exact L.toProjSym_projToSpec _ _

lemma pairToProjectiveLine_preimage_basicOpen (R : Type u) [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] (L : InvertibleSheaf Z) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤) (i : Fin 2) :
    pairToProjectiveLine R L s₀ s₁ hcov ⁻¹ᵁ Proj.basicOpen (plGrading R) (coord R i) =
      L.obj.nonvanishingLocus (![s₀, s₁] i) := by
  have hc : coord R i = SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1) := by
    have h := (ι_eq_smul_coord_add_smul_coord R i (Pi.single i (1 : R))).symm
    fin_cases i <;> simpa using h
  rw [hc, pairToProjectiveLine, L.toProjSym_preimage_basicOpen_ι]
  congr 1
  dsimp only [pairLinearMap]
  rw [← Pi.basisFun_apply R (Fin 2) i, Module.Basis.constr_basis]

/-- The canonical isomorphism pulling `𝒪(1)` back to `L` along `pairToProjectiveLine`. -/
def pullbackTwistingIsoOfPair (R : Type u) [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] (L : InvertibleSheaf Z) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤) :
    (InvertibleSheaf.pullback (pairToProjectiveLine R L s₀ s₁ hcov)).obj
      ⟨Proj.twistingSheaf (plGrading R) 1, inferInstance⟩ ≅ L :=
  L.pullbackTwistingIsoOfToProjSym R (pairLinearMap R L s₀ s₁)
    (pairLinearMap_isGenerating R L s₀ s₁ hcov)

private lemma awayToSection_sectionRatio_transport (R : Type u) [CommRing R] {Z : Scheme.{u}}
    [Z.Over (Spec (.of R))] (L : InvertibleSheaf Z) (v : (Fin 2 → R) →ₗ[R] Γ(L.obj, ⊤))
    (hv : L.IsGeneratingLinearMap R v) (a₁ a₂ b₁ b₂ : SymmetricAlgebra R (Fin 2 → R))
    (ha₁ : a₁ ∈ plGrading R 1) (ha₂ : a₂ ∈ plGrading R 1)
    (hb₁ : b₁ ∈ plGrading R 1) (hb₂ : b₂ ∈ plGrading R 1)
    (s₁ s₂ t₁ t₂ : Γ(L.obj, ⊤))
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hs : s₁ = s₂) (ht : t₁ = t₂)
    (hle₁ : L.obj.nonvanishingLocus s₁ ≤
      (L.toProjSym R v hv) ⁻¹ᵁ Proj.basicOpen (plGrading R) a₁)
    (hle₂ : L.obj.nonvanishingLocus s₂ ≤
      (L.toProjSym R v hv) ⁻¹ᵁ Proj.basicOpen (plGrading R) a₂)
    (heq : (Proj.awayToSection (plGrading R) a₂ ≫
        (L.toProjSym R v hv).appLE (Proj.basicOpen (plGrading R) a₂)
          (L.obj.nonvanishingLocus s₂) hle₂).hom
        (HomogeneousLocalization.Away.mk (plGrading R) ha₂ 1 b₂ (by simpa using hb₂)) =
      InvertibleSheaf.sectionRatio L s₂ t₂ le_rfl) :
    (Proj.awayToSection (plGrading R) a₁ ≫
        (L.toProjSym R v hv).appLE (Proj.basicOpen (plGrading R) a₁)
          (L.obj.nonvanishingLocus s₁) hle₁).hom
        (HomogeneousLocalization.Away.mk (plGrading R) ha₁ 1 b₁ (by simpa using hb₁)) =
      InvertibleSheaf.sectionRatio L s₁ t₁ le_rfl := by
  subst ha hb hs ht
  exact heq

lemma awayToSection_comp_pairToProjectiveLine_appLE (R : Type u) [CommRing R]
    {Z : Scheme.{u}} [Z.Over (Spec (.of R))] (L : InvertibleSheaf Z)
    (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤) (i : Fin 2) :
    (Proj.awayToSection (plGrading R) (coord R i) ≫
      (pairToProjectiveLine R L s₀ s₁ hcov).appLE
        (Proj.basicOpen (plGrading R) (coord R i))
        (L.obj.nonvanishingLocus (![s₀, s₁] i))
        (pairToProjectiveLine_preimage_basicOpen R L s₀ s₁ hcov i).ge).hom
      (HomogeneousLocalization.Away.mk (plGrading R) (coord_mem R i) 1 (coord R i.rev)
        (by simpa using coord_mem R i.rev)) =
      InvertibleSheaf.sectionRatio L (![s₀, s₁] i) (![s₀, s₁] i.rev) le_rfl := by
  have hmap := RingHom.congr_fun
    (L.awayToSection_comp_toProjSym_appLE (pairLinearMap R L s₀ s₁)
      (pairLinearMap_isGenerating R L s₀ s₁ hcov) (Pi.single i 1))
    (HomogeneousLocalization.Away.mk (plGrading R)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin 2 → R) (Pi.single i 1)) 1
      (SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i.rev 1)) (by simp))
  rw [InvertibleSheaf.chartAwayHom_mk_ι] at hmap
  have hv (j : Fin 2) :
      pairLinearMap R L s₀ s₁ (Pi.single j 1) = ![s₀, s₁] j := by
    dsimp only [pairLinearMap]
    rw [← Pi.basisFun_apply R (Fin 2) j, Module.Basis.constr_basis]
  have hc (j : Fin 2) :
      coord R j = SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single j 1) := by
    have h := (ι_eq_smul_coord_add_smul_coord R j (Pi.single j (1 : R))).symm
    fin_cases j <;> simpa using h
  exact awayToSection_sectionRatio_transport R L (pairLinearMap R L s₀ s₁)
    (pairLinearMap_isGenerating R L s₀ s₁ hcov)
    (coord R i) (SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1))
    (coord R i.rev) (SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i.rev 1))
    (coord_mem R i)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin 2 → R) (Pi.single i 1))
    (coord_mem R i.rev)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R (Fin 2 → R) (Pi.single i.rev 1))
    (![s₀, s₁] i) (pairLinearMap R L s₀ s₁ (Pi.single i 1))
    (![s₀, s₁] i.rev) (pairLinearMap R L s₀ s₁ (Pi.single i.rev 1))
    (hc i) (hc i.rev) (hv i).symm (hv i.rev).symm _ _ hmap

private lemma homogenization_mem_plGrading {k : Type u} [CommRing k]
    (f : Polynomial k) (d : ℕ) :
    (∑ i ∈ Finset.range (d + 1),
        f.coeff i • (coord k 1 ^ i * coord k 0 ^ (d - i))) ∈ plGrading k d := by
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : coord k 1 ^ i ∈ plGrading k i := by
    simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded i (coord_mem k 1)
  have h0 : coord k 0 ^ (d - i) ∈ plGrading k (d - i) := by
    simpa [smul_eq_mul, mul_one] using SetLike.pow_mem_graded (d - i) (coord_mem k 0)
  have hsum : coord k 1 ^ i * coord k 0 ^ (d - i) ∈ plGrading k (i + (d - i)) :=
    SetLike.mul_mem_graded h1 h0
  convert hsum using 2
  omega

private lemma dehomogenize_zero_homogenization {k : Type u} [CommRing k]
    (f : Polynomial k) :
    dehomogenize k 0
      (∑ i ∈ Finset.range (f.natDegree + 1),
        f.coeff i • (coord k 1 ^ i * coord k 0 ^ (f.natDegree - i))) = f := by
  rw [map_sum]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, map_mul, map_pow, map_pow, dehomogenize_coord_self,
    show (1 : Fin 2) = (0 : Fin 2).rev from (Fin.rev_zero 1).symm,
    dehomogenize_coord_rev, one_pow, mul_one, Polynomial.smul_eq_C_mul]

private lemma dehomogenize_one_homogenization {k : Type u} [CommRing k]
    (f : Polynomial k) :
    (dehomogenize k 1
      (∑ i ∈ Finset.range (f.natDegree + 1),
        f.coeff i • (coord k 1 ^ i * coord k 0 ^ (f.natDegree - i)))).coeff 0 =
      f.leadingCoeff := by
  rw [map_sum]
  change (Polynomial.lcoeff k 0)
      (∑ i ∈ Finset.range (f.natDegree + 1),
        dehomogenize k 1 (f.coeff i • (coord k 1 ^ i * coord k 0 ^ (f.natDegree - i)))) =
    f.leadingCoeff
  rw [map_sum, Polynomial.leadingCoeff]
  rw [Finset.sum_eq_single f.natDegree]
  · change (dehomogenize k 1
        (f.coeff f.natDegree • (coord k 1 ^ f.natDegree *
          coord k 0 ^ (f.natDegree - f.natDegree)))).coeff 0 = f.coeff f.natDegree
    rw [AlgHom.map_smul_of_tower, map_mul, map_pow, map_pow, dehomogenize_coord_self, one_pow,
      one_mul, tsub_self, pow_zero, Algebra.smul_def, mul_one, Polynomial.algebraMap_eq]
    simp [Polynomial.coeff_C]
  · intro i hi hne
    have hi_lt : i < f.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    have hpow : 1 ≤ f.natDegree - i := Nat.sub_pos_of_lt hi_lt
    change (dehomogenize k 1
        (f.coeff i • (coord k 1 ^ i * coord k 0 ^ (f.natDegree - i)))).coeff 0 = 0
    rw [AlgHom.map_smul_of_tower, map_mul, map_pow, map_pow, dehomogenize_coord_self, one_pow,
      one_mul, show (0 : Fin 2) = (1 : Fin 2).rev from (Fin.rev_last 1).symm,
      dehomogenize_coord_rev, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

lemma pairToProjectiveLine_genericPoint {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of k))]
    (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (hs₀ : s₀ ≠ 0) (hU₀ : L.obj.nonvanishingLocus s₀ ≠ ⊤) :
    pairToProjectiveLine k L s₀ s₁ hcov (genericPoint C) = genericPoint (projectiveLine k) := by
  let π := pairToProjectiveLine k L s₀ s₁ hcov
  have hgen_mem : genericPoint C ∈ L.obj.nonvanishingLocus s₀ := by
    by_contra hnot
    obtain ⟨V, t, hgenV⟩ := Scheme.Modules.exists_mem_trivialization L.obj (genericPoint C)
    let i : V ⟶ ⊤ := homOfLE le_top
    let r : Γ(C, V) :=
      Scheme.Modules.trivializationCoordinate L.obj t (𝟙 V) (L.obj.presheaf.map i.op s₀)
    have hnot_mem : genericPoint C ∉ C.basicOpen r := by
      rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen t (𝟙 V),
        Scheme.Modules.nonvanishingLocus_map]
      exact fun ⟨_, h⟩ ↦ hnot h
    have hnu : ¬ IsUnit (C.presheaf.germ V (genericPoint C) hgenV r) :=
      (C.mem_basicOpen r (genericPoint C) hgenV).not.mp hnot_mem
    have hgerm0 : C.presheaf.germ V (genericPoint C) hgenV r = 0 := by
      by_contra hne
      have hres_ne : (C.residue (genericPoint C)).hom
          (C.presheaf.germ V (genericPoint C) hgenV r) ≠ 0 := by
        intro h0
        exact hne
          ((RingHom.injective (C.residue (genericPoint C)).hom) (h0.trans (map_zero _).symm))
      have hnot_max : C.presheaf.germ V (genericPoint C) hgenV r ∉
          IsLocalRing.maximalIdeal (C.presheaf.stalk (genericPoint C)) :=
        fun hm ↦ hres_ne <| RingHom.mem_ker.mp
          (by erw [IsLocalRing.ker_residue]; exact hm)
      exact hnu (IsLocalRing.notMem_maximalIdeal.mp hnot_max)
    have hr0 : r = 0 :=
      AlgebraicGeometry.germ_injective_of_isIntegral C (genericPoint C) hgenV
        (hgerm0.trans (map_zero _).symm)
    have hsV0 : L.obj.presheaf.map i.op s₀ = 0 :=
      (Scheme.Modules.trivializationCoordinate L.obj t (𝟙 V)).injective
        (hr0.trans (map_zero _).symm)
    let _ : Nonempty V := ⟨⟨genericPoint C, hgenV⟩⟩
    exact hs₀ (L.map_injective_of_isIntegral i (hsV0.trans (map_zero _).symm))
  have hmem_range : π (genericPoint C) ∈ Set.range (polynomialChartι k 0) := by
    rw [← Scheme.Hom.coe_opensRange, opensRange_polynomialChartι]
    have hgen_mem' : genericPoint C ∈ L.obj.nonvanishingLocus (![s₀, s₁] 0) := hgen_mem
    rw [← pairToProjectiveLine_preimage_basicOpen k L s₀ s₁ hcov 0] at hgen_mem'
    exact hgen_mem'
  obtain ⟨q, hq⟩ := hmem_range
  have hq_bot : q.asIdeal = ⊥ := by
    by_contra hne
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hfd_pos : 0 < f.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      have hC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hlc : f.coeff 0 ≠ 0 := by
        intro hc
        apply hf_ne
        rw [hC, hc, map_zero]
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hf_mem
        (hC ▸ ((isUnit_iff_ne_zero.mpr hlc).map Polynomial.C)))
    let d := f.natDegree
    let F : SymmetricAlgebra k (Fin 2 → k) :=
      ∑ i ∈ Finset.range (d + 1), f.coeff i • (coord k 1 ^ i * coord k 0 ^ (d - i))
    have hF : F ∈ plGrading k d := homogenization_mem_plGrading f d
    have hpre_eq (i : Fin 2) :
        polynomialChartι k i ⁻¹ᵁ Proj.basicOpen (plGrading k) F =
          PrimeSpectrum.basicOpen (dehomogenize k i F) := by
      rw [polynomialChartι_def]
      change Spec.map (awayEquivPolynomial k i).toRingEquiv.toCommRingCatIso.hom ⁻¹ᵁ
          (awayι k i ⁻¹ᵁ Proj.basicOpen (plGrading k) F) = _
      rw [Proj.awayι_preimage_basicOpen (plGrading k) (coord_mem k i) one_pos hF hfd_pos,
        SpecMap_preimage_basicOpen]
      congr 1
      simp only [RingEquiv.toCommRingCatIso_hom, CommRingCat.hom_ofHom, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_toRingEquiv, pow_one, awayEquivPolynomial_mk]
    have hnot_q : π (genericPoint C) ∉ Proj.basicOpen (plGrading k) F := by
      rw [← hq]
      suffices ¬ (q ∈ polynomialChartι k 0 ⁻¹ᵁ Proj.basicOpen (plGrading k) F) by
        exact this
      rw [hpre_eq 0]
      change ¬ (dehomogenize k 0 F ∉ q.asIdeal)
      rw [not_not, dehomogenize_zero_homogenization]
      exact hf_mem
    have hne_top : ∃ z₀ : C, z₀ ∉ L.obj.nonvanishingLocus s₀ := by
      by_contra h
      push Not at h
      exact hU₀ (Opens.ext (Set.eq_univ_iff_forall.mpr h))
    obtain ⟨z₀, hz₀⟩ := hne_top
    have hz₀_inf : π z₀ = infinity k := by
      have hz₀_not : π z₀ ∉ Set.range (polynomialChartι k 0) := by
        rw [← Scheme.Hom.coe_opensRange, opensRange_polynomialChartι, SetLike.mem_coe,
          ← Scheme.Hom.mem_preimage, pairToProjectiveLine_preimage_basicOpen k L s₀ s₁ hcov 0]
        exact hz₀
      have hz₀_compl : π z₀ ∈ (Set.range (polynomialChartι k 0))ᶜ := hz₀_not
      rw [compl_range_polynomialChartι] at hz₀_compl
      exact hz₀_compl
    have hinf_mem : infinity k ∈ Proj.basicOpen (plGrading k) F := by
      let q_inf : Spec (.of (Polynomial k)) :=
        (⟨Ideal.span {Polynomial.X},
          (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩ :
          PrimeSpectrum (Polynomial k))
      have hp_not : polynomialChartι k 1 q_inf ∉ Set.range (polynomialChartι k 0) := by
        rw [show (0 : Fin 2) = (1 : Fin 2).rev from (Fin.rev_last 1).symm,
          polynomialChartι_mem_range_iff, not_not]
        exact Ideal.mem_span_singleton_self Polynomial.X
      have hp_compl :
          polynomialChartι k 1 q_inf ∈ (Set.range (polynomialChartι k 0))ᶜ := hp_not
      rw [compl_range_polynomialChartι, Set.mem_singleton_iff] at hp_compl
      rw [← hp_compl]
      suffices q_inf ∈ polynomialChartι k 1 ⁻¹ᵁ Proj.basicOpen (plGrading k) F by exact this
      rw [hpre_eq 1]
      change dehomogenize k 1 F ∉ q_inf.asIdeal
      intro hm
      have hdvd : Polynomial.X ∣ dehomogenize k 1 F :=
        Ideal.mem_span_singleton.mp hm
      have h0 : (dehomogenize k 1 F).coeff 0 = 0 := by
        rw [Polynomial.X_dvd_iff] at hdvd
        exact hdvd
      rw [dehomogenize_one_homogenization] at h0
      exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne h0
    have hspec : π (genericPoint C) ⤳ π z₀ :=
      (genericPoint_specializes z₀).map π.continuous
    rw [hz₀_inf] at hspec
    exact hnot_q (hspec.mem_open (Proj.basicOpen (plGrading k) F).isOpen hinf_mem)
  have hcl_q : closure ({q} : Set (Spec (.of (Polynomial k)))) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
    refine specializes_iff_mem_closure.mp
      ((PrimeSpectrum.le_iff_specializes (q : PrimeSpectrum (Polynomial k)) p).mp ?_)
    change q.asIdeal ≤ p.asIdeal
    rw [hq_bot]
    exact bot_le
  have hcl_img : Set.range (polynomialChartι k 0) ⊆
      closure ({π (genericPoint C)} : Set (projectiveLine k)) := by
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ closure ({q} : Set (Spec (.of (Polynomial k)))) := hcl_q ▸ Set.mem_univ p
    rw [← hq, ← Set.image_singleton]
    exact image_closure_subset_closure_image (polynomialChartι k 0).continuous ⟨p, hp, rfl⟩
  have hd_range : Dense (Set.range (polynomialChartι k 0)) :=
    (polynomialChartι k 0).isOpenEmbedding.isOpen_range.dense
      ⟨polynomialChartι k 0 q, q, rfl⟩
  have hcl_univ : closure ({π (genericPoint C)} : Set (projectiveLine k)) = Set.univ :=
    Set.univ_subset_iff.mp (hd_range.closure_eq ▸ closure_minimal hcl_img isClosed_closure)
  exact (inseparable_iff_closure_eq.mpr
    (hcl_univ.trans (genericPoint_spec (projectiveLine k)).symm)).eq

private lemma finite_of_isClosed_ne_univ_of_dim_one {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) {Z : Set C} (hZc : IsClosed Z) (hZu : Z ≠ Set.univ) :
    Z.Finite := by
  have _ : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (C ↘ Spec (.of k))
  have _ : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (C ↘ Spec (.of k))
  have _ : IsNoetherian C := IsNoetherian.mk
  have _ : NoetherianSpace C := inferInstance
  have _ : NoetherianSpace Z := inferInstance
  have hfin_comp : (irreducibleComponents Z).Finite :=
    NoetherianSpace.finite_irreducibleComponents
  have hunion : Z = ⋃ c ∈ irreducibleComponents Z, ((↑) '' c : Set C) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · intro hx
      have hsu : (⟨x, hx⟩ : Z) ∈ ⋃₀ irreducibleComponents Z := by
        rw [sUnion_irreducibleComponents]; exact Set.mem_univ _
      obtain ⟨c, hc, hx_c⟩ := Set.mem_sUnion.mp hsu
      exact ⟨c, hc, hx, hx_c⟩
    · rintro ⟨_, _, hx, _⟩
      exact hx
  rw [hunion]
  refine hfin_comp.biUnion fun c hc ↦ ?_
  have hc_irr : IsIrreducible c := hc.1
  have hc_clZ : IsClosed c := (hc.eq_of_le hc_irr.closure subset_closure) ▸ isClosed_closure
  let cC : Set C := (↑) '' c
  have hcC_irr : IsIrreducible cC := hc_irr.image _ continuous_subtype_val.continuousOn
  have hcC_cl : IsClosed cC := hZc.isClosedEmbedding_subtypeVal.isClosedMap c hc_clZ
  have hcC_ne : cC ≠ Set.univ := fun heq ↦ hZu <| Set.eq_univ_iff_forall.mpr fun x ↦ by
    have : x ∈ cC := heq ▸ Set.mem_univ x
    obtain ⟨y, _, rfl⟩ := this
    exact y.2
  have hlt : topologicalKrullDim cC < topologicalKrullDim C :=
    hcC_cl.topologicalKrullDim_lt hcC_ne (Scheme.topologicalKrullDim_ne_top k)
  rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim] at hlt
  have _ : IrreducibleSpace cC := Subtype.irreducibleSpace hcC_irr
  obtain ⟨t, ht⟩ := hcC_irr.nonempty
  have hne_irr : Nonempty (IrreducibleCloseds cC) :=
    ⟨⟨closure {⟨t, ht⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have hnonneg : 0 ≤ topologicalKrullDim cC := Order.krullDim_nonneg_iff.mpr hne_irr
  have hle0 : topologicalKrullDim cC ≤ 0 := by
    cases h : topologicalKrullDim cC with
    | bot => exact bot_le
    | coe x =>
      cases hx : x with
      | top => simp [h, hx] at hlt
      | coe m =>
        have hlt_m : (m : ℕ) < 1 := by
          rw [h, hx] at hlt
          exact Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
        have hm0 : m = 0 := by omega
        rw [hm0]; rfl
  have h0 : topologicalKrullDim cC = 0 := le_antisymm hle0 hnonneg
  have hsub : Subsingleton cC := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp h0
  exact Set.Subsingleton.finite fun a ha b hb ↦
    congrArg Subtype.val (hsub.elim ⟨a, ha⟩ ⟨b, hb⟩)

private lemma residueFieldCongr_algebraMap {k : Type u} [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] {y₁ y₂ : Y} (h : y₁ = y₂) (c : k) :
    (Y.residueFieldCongr h).hom.hom (algebraMap k (Y.residueField y₁) c) =
      algebraMap k (Y.residueField y₂) c := by
  subst h
  simp

lemma isFinite_pairToProjectiveLine {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (hs₀ : s₀ ≠ 0) (hU₀ : L.obj.nonvanishingLocus s₀ ≠ ⊤) :
    IsFinite (pairToProjectiveLine k L s₀ s₁ hcov) := by
  let π := pairToProjectiveLine k L s₀ s₁ hcov
  have _ : π.IsOver (Spec (.of k)) := ⟨pairToProjectiveLine_over k L s₀ s₁ hcov⟩
  have hcomp_proper : IsProper (π ≫ (projectiveLine k ↘ Spec (.of k))) := by
    rw [pairToProjectiveLine_over]
    infer_instance
  have hproper : IsProper π := IsProper.of_comp π (projectiveLine k ↘ Spec (.of k))
  have hqf : LocallyQuasiFinite π := by
    refine locallyQuasiFinite_iff_finite_preimage_singleton.mpr fun y ↦ ?_
    by_cases hy : y = genericPoint (projectiveLine k)
    · subst hy
      refine Set.Finite.subset (Set.finite_singleton (genericPoint C)) fun x hx ↦ ?_
      rw [Set.mem_singleton_iff]
      by_contra hx_ne
      have hcl_ne : closure ({x} : Set C) ≠ Set.univ := fun heq ↦ hx_ne <|
        inseparable_iff_closure_eq.mpr (heq.trans (genericPoint_spec C).symm) |>.eq
      have _ : LocallyOfFiniteType (C ↘ Spec (.of k)) := inferInstance
      have hcl_irr : IsIrreducible (closure ({x} : Set C)) := isIrreducible_singleton.closure
      have _ : IrreducibleSpace (closure ({x} : Set C)) := Subtype.irreducibleSpace hcl_irr
      have hcl_dim0 : topologicalKrullDim (closure ({x} : Set C)) = 0 := by
        have hlt : topologicalKrullDim (closure ({x} : Set C)) < topologicalKrullDim C :=
          isClosed_closure.topologicalKrullDim_lt hcl_ne (Scheme.topologicalKrullDim_ne_top k)
        rw [Scheme.topologicalKrullDim_eq_varietyDim k, hdim] at hlt
        have hne_irr : Nonempty (IrreducibleCloseds (closure ({x} : Set C))) :=
          ⟨⟨closure {⟨x, subset_closure rfl⟩},
            isIrreducible_singleton.closure, isClosed_closure⟩⟩
        have hnonneg : 0 ≤ topologicalKrullDim (closure ({x} : Set C)) :=
          Order.krullDim_nonneg_iff.mpr hne_irr
        have hle0 : topologicalKrullDim (closure ({x} : Set C)) ≤ 0 := by
          cases h : topologicalKrullDim (closure ({x} : Set C)) with
          | bot => exact bot_le
          | coe z =>
            cases hz : z with
            | top => simp [h, hz] at hlt
            | coe m =>
              have hlt_m : (m : ℕ) < 1 := by
                rw [h, hz] at hlt
                exact Nat.cast_lt.mp (WithBot.coe_lt_coe.mp hlt)
              have hm0 : m = 0 := by omega
              rw [hm0]; rfl
        exact le_antisymm hle0 hnonneg
      have hsub_cl : Subsingleton (closure ({x} : Set C)) :=
        TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp hcl_dim0
      have hx_closed : IsClosed ({x} : Set C) := by
        have hEq : closure ({x} : Set C) = {x} := Set.eq_singleton_iff_unique_mem.mpr
          ⟨subset_closure rfl, fun z hz ↦ congrArg Subtype.val
            (hsub_cl.elim ⟨z, hz⟩ ⟨x, subset_closure rfl⟩)⟩
        exact hEq ▸ isClosed_closure
      have _ := isClosed_singleton_iff_isClosedImmersion.mp hx_closed
      have hfin_map : IsFinite (C.fromSpecResidueField x ≫ (C ↘ Spec (.of k))) :=
        isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
      let e_gen : (projectiveLine k).functionField ≃+*
          (projectiveLine k).residueField (genericPoint (projectiveLine k)) :=
        RingEquiv.ofBijective ((projectiveLine k).residue (genericPoint (projectiveLine k))).hom
          ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩
      let e_congr := (projectiveLine k).residueFieldCongr hx.symm
      let φ_ring : RatFunc k →+* C.residueField x :=
        ((π.residueFieldMap x).hom.comp e_congr.hom.hom).comp
          (e_gen.toRingHom.comp (functionFieldEquiv k).symm.toRingHom)
      have hφ_comm : ∀ c : k, φ_ring (algebraMap k (RatFunc k) c) =
          algebraMap k (C.residueField x) c := fun c ↦ by
        have h1 : (functionFieldEquiv k).symm (algebraMap k (RatFunc k) c) =
            algebraMap k (projectiveLine k).functionField c :=
          AlgEquiv.commutes (functionFieldEquiv k).symm c
        have h2 : e_gen (algebraMap k (projectiveLine k).functionField c) =
            algebraMap k ((projectiveLine k).residueField (genericPoint (projectiveLine k)))
              c := by
          change ((projectiveLine k).residue (genericPoint _)).hom
              (Scheme.baseRingToFunctionField k (projectiveLine k) c) =
            algebraMap k _ c
          rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply]
          congr 1
          rw [Scheme.baseRingToFunctionField_apply, Scheme.baseRingToStalk_apply]
        have h3 : e_congr.hom.hom (algebraMap k
            ((projectiveLine k).residueField (genericPoint (projectiveLine k))) c) =
            algebraMap k ((projectiveLine k).residueField (π x)) c :=
          residueFieldCongr_algebraMap (projectiveLine k) hx.symm c
        have h4 : (π.residueFieldMap x).hom
            (algebraMap k ((projectiveLine k).residueField (π x)) c) =
            algebraMap k (C.residueField x) c :=
          π.residueFieldMap_algebraMap k x c
        have h12 : e_gen ((functionFieldEquiv k).symm (algebraMap k (RatFunc k) c)) =
            algebraMap k ((projectiveLine k).residueField (genericPoint (projectiveLine k))) c :=
          (congrArg e_gen h1).trans h2
        have h123 : e_congr.hom.hom
            (e_gen ((functionFieldEquiv k).symm (algebraMap k (RatFunc k) c))) =
            algebraMap k ((projectiveLine k).residueField (π x)) c :=
          (congrArg e_congr.hom.hom h12).trans h3
        exact (congrArg (π.residueFieldMap x).hom h123).trans h4
      have hint_ring : (algebraMap k (C.residueField x)).IsIntegral := by
        rw [Scheme.fromSpecResidueField_comp_over k C x] at hfin_map
        exact ((IsFinite.SpecMap_iff _).mp hfin_map).to_isIntegral
      obtain ⟨p, hp_monic, hp_eval⟩ := hint_ring (φ_ring RatFunc.X)
      have hp_eval_rf :
          φ_ring (Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p) = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hp_eval
        rw [Polynomial.eval₂_eq_sum_range, map_sum, ← hp_eval]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, hφ_comm]
      have hrf0 : Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p = 0 := by
        by_contra hne0
        have h1 : (1 : C.residueField x) = 0 := by
          calc (1 : C.residueField x)
              = φ_ring ((Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p) *
                  (Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p)⁻¹) := by
                    rw [mul_inv_cancel₀ hne0, map_one]
            _ = φ_ring (Polynomial.eval₂ (algebraMap k (RatFunc k)) RatFunc.X p) * _ :=
                  map_mul _ _ _
            _ = 0 := by rw [hp_eval_rf, zero_mul]
        exact one_ne_zero h1
      exact (RatFunc.transcendental_X : Transcendental k (RatFunc.X : RatFunc k))
        ⟨p, hp_monic.ne_zero, hrf0⟩
    · let Z : Set C := π ⁻¹' closure ({y} : Set (projectiveLine k))
      have hZc : IsClosed Z := isClosed_closure.preimage π.continuous
      have hZu : Z ≠ Set.univ := fun heq ↦ hy <| by
        have hmem : genericPoint C ∈ Z := heq ▸ Set.mem_univ _
        have hspec : y ⤳ π (genericPoint C) :=
          specializes_iff_mem_closure.mpr hmem
        have hπ_gen : π (genericPoint C) = genericPoint (projectiveLine k) :=
          pairToProjectiveLine_genericPoint L s₀ s₁ hcov hs₀ hU₀
        rw [hπ_gen] at hspec
        have hcl_y : closure ({y} : Set (projectiveLine k)) = Set.univ :=
          Set.univ_subset_iff.mp <| (genericPoint_spec (projectiveLine k)).symm ▸
            closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hspec))
              isClosed_closure
        exact (inseparable_iff_closure_eq.mpr
          (hcl_y.trans (genericPoint_spec (projectiveLine k)).symm)).eq
      refine (finite_of_isClosed_ne_univ_of_dim_one hdim hZc hZu).subset fun x hx ↦ ?_
      exact subset_closure hx
  exact IsFinite.of_isProper_of_locallyQuasiFinite π

lemma isAmple_of_basepointFree_pair {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (hs₀ : s₀ ≠ 0) (hU₀ : L.obj.nonvanishingLocus s₀ ≠ ⊤) :
    (LineBundleClass.mk L).IsAmple := by
  have _ : IsFinite (pairToProjectiveLine k L s₀ s₁ hcov) :=
    isFinite_pairToProjectiveLine hdim L s₀ s₁ hcov hs₀ hU₀
  have hamp := (projectiveLine.isAmple_twistingSheaf_one k).pullback_of_isFinite
    (pairToProjectiveLine k L s₀ s₁ hcov)
  have hmk : LineBundleClass.pullback (pairToProjectiveLine k L s₀ s₁ hcov)
      (LineBundleClass.mk ⟨Proj.twistingSheaf (plGrading k) 1, inferInstance⟩) =
      LineBundleClass.mk L := by
    rw [LineBundleClass.pullback_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C).ι.mapIso
        (pullbackTwistingIsoOfPair k L s₀ s₁ hcov)⟩
  exact hmk ▸ hamp

end ProjectiveLineMap

section SchemeWeilReciprocity

private lemma genericPoint_mem_nonvanishingLocus_of_ne_zero {C : Scheme.{u}}
    [IsIntegral C] (L : InvertibleSheaf C) {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    genericPoint C ∈ L.obj.nonvanishingLocus s := by
  by_contra hnot
  obtain ⟨V, t, hgenV⟩ := Scheme.Modules.exists_mem_trivialization L.obj (genericPoint C)
  let i : V ⟶ ⊤ := homOfLE le_top
  let r : Γ(C, V) :=
    Scheme.Modules.trivializationCoordinate L.obj t (𝟙 V) (L.obj.presheaf.map i.op s)
  have hnot_mem : genericPoint C ∉ C.basicOpen r := by
    rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen t (𝟙 V),
      Scheme.Modules.nonvanishingLocus_map]
    exact fun ⟨_, h⟩ ↦ hnot h
  have hnu : ¬ IsUnit (C.presheaf.germ V (genericPoint C) hgenV r) :=
    (C.mem_basicOpen r (genericPoint C) hgenV).not.mp hnot_mem
  have hgerm0 : C.presheaf.germ V (genericPoint C) hgenV r = 0 := by
    by_contra hne
    have hres_ne : (C.residue (genericPoint C)).hom
        (C.presheaf.germ V (genericPoint C) hgenV r) ≠ 0 := by
      intro h0
      exact hne
        ((RingHom.injective (C.residue (genericPoint C)).hom) (h0.trans (map_zero _).symm))
    have hnot_max : C.presheaf.germ V (genericPoint C) hgenV r ∉
        IsLocalRing.maximalIdeal (C.presheaf.stalk (genericPoint C)) :=
      fun hm ↦ hres_ne <| RingHom.mem_ker.mp
        (by erw [IsLocalRing.ker_residue]; exact hm)
    exact hnu (IsLocalRing.notMem_maximalIdeal.mp hnot_max)
  have hr0 : r = 0 :=
    AlgebraicGeometry.germ_injective_of_isIntegral C (genericPoint C) hgenV
      (hgerm0.trans (map_zero _).symm)
  have hsV0 : L.obj.presheaf.map i.op s = 0 :=
    (Scheme.Modules.trivializationCoordinate L.obj t (𝟙 V)).injective
      (hr0.trans (map_zero _).symm)
  let _ : Nonempty V := ⟨⟨genericPoint C, hgenV⟩⟩
  exact hs (L.map_injective_of_isIntegral i (hsV0.trans (map_zero _).symm))

private lemma chart_nonempty_of_ne_top {C : Scheme.{u}} [IsIntegral C] (L : InvertibleSheaf C)
    (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (hs₀ : s₀ ≠ 0) (hU₀ : L.obj.nonvanishingLocus s₀ ≠ ⊤) (i : Fin 2) :
    Nonempty ((L.obj.nonvanishingLocus (![s₀, s₁] i)) : Set C) := by
  fin_cases i
  · exact ⟨⟨genericPoint C, genericPoint_mem_nonvanishingLocus_of_ne_zero L hs₀⟩⟩
  · have hne : ∃ z₀ : C, z₀ ∉ L.obj.nonvanishingLocus s₀ := by
      by_contra h
      push Not at h
      exact hU₀ (Opens.ext (Set.eq_univ_iff_forall.mpr h))
    obtain ⟨z₀, hz₀⟩ := hne
    have hz₀_cov : z₀ ∈ L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ := by
      rw [hcov]; trivial
    exact ⟨⟨z₀, hz₀_cov.resolve_left hz₀⟩⟩

private lemma chart_isAffineOpen_and_finite (k : Type u) [Field k] {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (hs₀ : s₀ ≠ 0) (hU₀ : L.obj.nonvanishingLocus s₀ ≠ ⊤) (i : Fin 2) :
    let π := pairToProjectiveLine k L s₀ s₁ hcov
    let W := Proj.basicOpen (plGrading k) (coord k i)
    let U := L.obj.nonvanishingLocus (![s₀, s₁] i)
    IsAffineOpen U ∧
      (π.appLE W U
        (pairToProjectiveLine_preimage_basicOpen k L s₀ s₁ hcov i).ge).hom.Finite := by
  intro π W U
  have hfin : IsFinite π := isFinite_pairToProjectiveLine hdim L s₀ s₁ hcov hs₀ hU₀
  have hW_aff : IsAffineOpen W := by
    have h0 : ((polynomialChartι k i).opensRange : (projectiveLine k).Opens) = W :=
      opensRange_polynomialChartι k i
    rw [← h0]
    exact isAffineOpen_opensRange (polynomialChartι k i)
  have _ : IsAffine W.toScheme := hW_aff
  have _ : IsAffine (π ⁻¹ᵁ W).toScheme := isAffine_of_isAffineHom (π ∣_ W)
  have hpre_eq : π ⁻¹ᵁ W = U := pairToProjectiveLine_preimage_basicOpen k L s₀ s₁ hcov i
  have hU_aff : IsAffineOpen U := by
    rw [← hpre_eq]
    exact (inferInstance : IsAffine (π ⁻¹ᵁ W).toScheme)
  refine ⟨hU_aff, ?_⟩
  have _ : IsFinite (π ∣_ W) := inferInstance
  have htop : (π ∣_ W).appTop.hom.Finite := (π ∣_ W).finite_appTop
  have hres : (π ∣_ W).appTop =
      W.topIso.hom ≫ π.appLE W (π ⁻¹ᵁ W) le_rfl ≫ (π ⁻¹ᵁ W).topIso.inv := by
    have h1 := π.resLE_app_top (U := W) (V := π ⁻¹ᵁ W) le_rfl
    have heq : π.resLE W (π ⁻¹ᵁ W) le_rfl = π ∣_ W := π.resLE_eq_morphismRestrict
    have hcongr : ∀ {g₁ g₂ : (π ⁻¹ᵁ W).toScheme ⟶ W.toScheme},
        g₁ = g₂ → g₁.appTop = g₂.appTop := by rintro g _ rfl; rfl
    exact (hcongr heq).symm.trans h1
  have hle_eq : π.appLE W (π ⁻¹ᵁ W) le_rfl =
      π.appLE W U hpre_eq.ge ≫ C.presheaf.map (eqToHom hpre_eq).op := by
    rw [Scheme.Hom.appLE_map]
  have hfac : W.topIso.inv ≫ (π ∣_ W).appTop ≫ (π ⁻¹ᵁ W).topIso.hom ≫
      C.presheaf.map (eqToHom hpre_eq.symm).op = π.appLE W U hpre_eq.ge := by
    simp only [hres, hle_eq, Category.assoc, Iso.inv_hom_id_assoc,
      ← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl,
      op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← hfac]
  have hf1 : W.topIso.inv.hom.Finite :=
    RingHom.Finite.of_surjective _ W.topIso.symm.commRingCatIsoToRingEquiv.surjective
  have hf2 : (π ⁻¹ᵁ W).topIso.hom.hom.Finite :=
    RingHom.Finite.of_surjective _ (π ⁻¹ᵁ W).topIso.commRingCatIsoToRingEquiv.surjective
  have hf3 : (C.presheaf.map (eqToHom hpre_eq.symm).op).hom.Finite :=
    RingHom.Finite.of_surjective _
      (C.presheaf.mapIso (eqToIso hpre_eq.symm).op).commRingCatIsoToRingEquiv.surjective
  exact (((hf3.comp hf2).comp htop).comp hf1)

private noncomputable def chartPolyHom (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤) (i : Fin 2) :
    Polynomial k →+* Γ(C, L.obj.nonvanishingLocus (![s₀, s₁] i)) :=
  let π := pairToProjectiveLine k L s₀ s₁ hcov
  let W := Proj.basicOpen (plGrading k) (coord k i)
  let U := L.obj.nonvanishingLocus (![s₀, s₁] i)
  ((π.appLE W U (pairToProjectiveLine_preimage_basicOpen k L s₀ s₁ hcov i).ge).hom.comp
    ((projectiveLine k).presheaf.map (eqToHom (image_awayι_top k i).symm).op).hom).comp
      (chartSectionsEquiv k i).symm.toRingHom

private lemma chartPolyHom_C (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (i : Fin 2) (c : k) :
    chartPolyHom k L s₀ s₁ hcov i (Polynomial.C c) =
      (C ↘ Spec (.of k)).appLE ⊤
        (L.obj.nonvanishingLocus (![s₀, s₁] i)) le_top
        ((Scheme.ΓSpecIso (.of k)).inv c) := by
  let π := pairToProjectiveLine k L s₀ s₁ hcov
  let W := Proj.basicOpen (plGrading k) (coord k i)
  let U := L.obj.nonvanishingLocus (![s₀, s₁] i)
  have h1 : (chartSectionsEquiv k i).symm (Polynomial.C c) =
      (projectiveLine k ↘ Spec (.of k)).appLE ⊤ (awayι k i ''ᵁ ⊤) le_top
        ((Scheme.ΓSpecIso (.of k)).inv c) := by
    apply (chartSectionsEquiv k i).injective
    rw [RingEquiv.apply_symm_apply, chartSectionsEquiv_appLE, Iso.inv_hom_id_apply]
  have h2 : (projectiveLine k).presheaf.map (eqToHom (image_awayι_top k i).symm).op
      ((projectiveLine k ↘ Spec (.of k)).appLE ⊤ (awayι k i ''ᵁ ⊤) le_top
        ((Scheme.ΓSpecIso (.of k)).inv c)) =
      (projectiveLine k ↘ Spec (.of k)).appLE ⊤ W le_top
        ((Scheme.ΓSpecIso (.of k)).inv c) := by
    simp only [Scheme.Hom.appLE, ← ConcreteCategory.comp_apply, Category.assoc,
      ← CategoryTheory.Functor.map_comp, ← op_comp]
    rfl
  have h3 : π.appLE W U (pairToProjectiveLine_preimage_basicOpen k L s₀ s₁ hcov i).ge
      ((projectiveLine k ↘ Spec (.of k)).appLE ⊤ W le_top
        ((Scheme.ΓSpecIso (.of k)).inv c)) =
      (C ↘ Spec (.of k)).appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of k)).inv c) := by
    have hcomp := Scheme.Hom.appLE_comp_appLE π (projectiveLine k ↘ Spec (.of k))
      ⊤ W U (by exact le_top) (pairToProjectiveLine_preimage_basicOpen k L s₀ s₁ hcov i).ge
    rw [← ConcreteCategory.comp_apply]
    have hcomp_c := ConcreteCategory.congr_hom hcomp ((Scheme.ΓSpecIso (.of k)).inv c)
    refine hcomp_c.trans ?_
    exact congrArg (fun φ : C ⟶ Spec (.of k) =>
      φ.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of k)).inv c))
      (pairToProjectiveLine_over k L s₀ s₁ hcov)
  dsimp only [chartPolyHom]
  change (π.appLE W U _).hom ((projectiveLine k).presheaf.map _
    ((chartSectionsEquiv k i).symm (Polynomial.C c))) = _
  rw [h1, h2, h3]

private lemma chartPolyHom_X (k : Type u) [Field k] {C : Scheme.{u}}
    [C.Over (Spec (.of k))] (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤) (i : Fin 2) :
    chartPolyHom k L s₀ s₁ hcov i Polynomial.X =
      InvertibleSheaf.sectionRatio L (![s₀, s₁] i) (![s₀, s₁] i.rev) le_rfl := by
  let a := HomogeneousLocalization.Away.mk (plGrading k) (coord_mem k i) 1 (coord k i.rev)
    (by simpa using coord_mem k i.rev)
  have ha : (awayEquivPolynomial k i) a = Polynomial.X := by
    change (awayEquivPolynomial k i)
      (HomogeneousLocalization.Away.mk (plGrading k) (coord_mem k i) 1 (coord k i.rev) _) = _
    rw [awayEquivPolynomial_mk]
    simp [dehomogenize_coord_rev k i]
  have hcs : (chartSectionsEquiv k i).symm Polynomial.X =
      (projectiveLine k).presheaf.map (eqToHom (image_awayι_top k i)).op
        (Proj.awayToSection (plGrading k) (coord k i) a) := by
    apply (chartSectionsEquiv k i).injective
    rw [RingEquiv.apply_symm_apply, chartSectionsEquiv_awayToSection, ha]
  dsimp only [chartPolyHom]
  change ((pairToProjectiveLine k L s₀ s₁ hcov).appLE _ _ _).hom
    ((projectiveLine k).presheaf.map (eqToHom (image_awayι_top k i).symm).op
      ((chartSectionsEquiv k i).symm Polynomial.X)) = _
  rw [hcs, ← CategoryTheory.Functor.map_comp_apply, ← op_comp, eqToHom_trans,
    eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  exact awayToSection_comp_pairToProjectiveLine_appLE k L s₀ s₁ hcov i

private lemma chartPolyHom_finite (k : Type u) [Field k] {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (hs₀ : s₀ ≠ 0) (hU₀ : L.obj.nonvanishingLocus s₀ ≠ ⊤) (i : Fin 2) :
    (chartPolyHom k L s₀ s₁ hcov i).Finite := by
  have hfin := (chart_isAffineOpen_and_finite k hdim L s₀ s₁ hcov hs₀ hU₀ i).2
  have heq : RingHom.Finite (chartSectionsEquiv k i).symm.toRingHom :=
    RingHom.Finite.of_surjective _ (chartSectionsEquiv k i).symm.surjective
  have hres : RingHom.Finite
      ((projectiveLine k).presheaf.map (eqToHom (image_awayι_top k i).symm).op).hom :=
    RingHom.Finite.of_surjective _
      ((projectiveLine k).presheaf.mapIso
        (eqToIso (image_awayι_top k i).symm).op).commRingCatIsoToRingEquiv.surjective
  exact (hfin.comp hres).comp heq

private lemma chartPolyHom_injective (k : Type u) [Field k] {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of k))]
    (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (hs₀ : s₀ ≠ 0) (hU₀ : L.obj.nonvanishingLocus s₀ ≠ ⊤) (i : Fin 2) :
    Function.Injective (chartPolyHom k L s₀ s₁ hcov i) := by
  let π := pairToProjectiveLine k L s₀ s₁ hcov
  let W := Proj.basicOpen (plGrading k) (coord k i)
  let U := L.obj.nonvanishingLocus (![s₀, s₁] i)
  have _ : Nonempty U := chart_nonempty_of_ne_top L s₀ s₁ hcov hs₀ hU₀ i
  have _ : Nonempty W := by
    have h0 : ((polynomialChartι k i).opensRange : (projectiveLine k).Opens) = W :=
      opensRange_polynomialChartι k i
    rw [← h0]
    exact ⟨⟨polynomialChartι k i (PrimeSpectrum.mk ⊥ Ideal.isPrime_bot),
      PrimeSpectrum.mk ⊥ Ideal.isPrime_bot, rfl⟩⟩
  have hπ_gen : π (genericPoint C) = genericPoint (projectiveLine k) :=
    pairToProjectiveLine_genericPoint L s₀ s₁ hcov hs₀ hU₀
  have _ : IsDominant π := ⟨by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro x
    exact closure_mono
      (Set.singleton_subset_iff.mpr
        (show genericPoint (projectiveLine k) ∈ Set.range π from ⟨genericPoint C, hπ_gen⟩))
      ((genericPoint_spec (projectiveLine k)).symm ▸ Set.mem_univ x)⟩
  have hW_dom : Function.Injective ((projectiveLine k).germToFunctionField W).hom :=
    Scheme.germToFunctionField_injective (projectiveLine k) W
  have hpre := (pairToProjectiveLine_preimage_basicOpen k L s₀ s₁ hcov i).ge
  have happ : Function.Injective (π.appLE W U hpre).hom := by
    intro a b hab
    apply hW_dom
    apply π.functionFieldMap.hom.injective
    have hc (x : Γ(projectiveLine k, W)) :
        π.functionFieldMap.hom ((projectiveLine k).germToFunctionField W x) =
          C.germToFunctionField U (π.appLE W U hpre x) := by
      have hg := ConcreteCategory.congr_hom (Scheme.Hom.germToFunctionField_functionFieldMap π W) x
      rw [← ConcreteCategory.comp_apply, hg, Scheme.Hom.appLE,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      have hres := C.presheaf.germ_res (homOfLE hpre) (genericPoint C)
        ((genericPoint_spec C).mem_open_set_iff U.isOpen |>.mpr (by simpa using ‹Nonempty U›))
      exact (ConcreteCategory.congr_hom hres (π.app W x)).symm
    rw [hc a, hc b, hab]
  have hres_inj : Function.Injective
      ((projectiveLine k).presheaf.map (eqToHom (image_awayι_top k i).symm).op).hom :=
    ((projectiveLine k).presheaf.mapIso
      (eqToIso (image_awayι_top k i).symm).op).commRingCatIsoToRingEquiv.injective
  exact (happ.comp hres_inj).comp (chartSectionsEquiv k i).symm.injective

private lemma isUnit_quot_of_basicOpen_sup_eq {C : Scheme.{u}} {U : C.Opens}
    (hU : IsAffineOpen U) {f g : Γ(C, U)} (hsup : C.basicOpen f ⊔ C.basicOpen g = U) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {f}) g) := by
  have hspan : Ideal.span ({f, g} : Set Γ(C, U)) = ⊤ := by
    rw [← hU.iSup_basicOpen_eq_self_iff (s := ({f, g} : Set Γ(C, U)))]
    refine le_antisymm (iSup_le fun x ↦ C.basicOpen_le x.1) ?_
    conv_lhs => rw [← hsup]
    refine sup_le ?_ ?_
    · exact le_iSup_of_le ⟨f, Set.mem_insert f {g}⟩ le_rfl
    · exact le_iSup_of_le ⟨g, Set.mem_insert_of_mem f (Set.mem_singleton g)⟩ le_rfl
  have h1 : (1 : Γ(C, U)) ∈ Ideal.span ({f, g} : Set Γ(C, U)) := hspan ▸ Submodule.mem_top
  rw [Set.pair_comm, ← Set.singleton_union, Ideal.span_union, Submodule.mem_sup] at h1
  obtain ⟨u, hu, v, hv, huv⟩ := h1
  rw [Ideal.mem_span_singleton] at hu hv
  obtain ⟨c, rfl⟩ := hu
  obtain ⟨d, rfl⟩ := hv
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk (Ideal.span {f}) c) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {f})), Ideal.Quotient.eq]
  change g * c - 1 ∈ Ideal.span {f}
  have heq : g * c - 1 = -(f * d) := by linear_combination huv
  rw [heq]
  exact neg_mem (Ideal.mem_span_singleton.mpr ⟨d, rfl⟩)

/-- **Scheme-Level Weil Reciprocity on Proper Integral Curves**:
Given a proper integral `k`-curve `C`, a basepoint-free pair `(s₀, s₁)` on a line bundle `L`
with `s₀ ≠ 0`, `U₀ ≠ ⊤`, and nonzero sections `a, b` of `L^{⊗ m}` (`m ≥ 1`) not
vanishing at any zero of `s₀` or `s₁`, the algebraic Weil reciprocity determinant identity holds
over `k` on the affine charts `U₀ = D(s₀)` and `U₁ = D(s₁)`. -/
theorem scheme_weil_reciprocity {k : Type u} [Field k] {C : Scheme.{u}}
    [IsIntegral C] [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
    (hdim : C.varietyDim k = 1) (L : InvertibleSheaf C) (s₀ s₁ : Γ(L.obj, ⊤))
    (hcov : L.obj.nonvanishingLocus s₀ ⊔ L.obj.nonvanishingLocus s₁ = ⊤)
    (hs₀ : s₀ ≠ 0) (hU₀ : L.obj.nonvanishingLocus s₀ ≠ ⊤)
    {m : ℕ} (hm : 0 < m)
    (a b : Γ((InvertibleSheaf.npow L m).obj, ⊤))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha_cov₀ : L.obj.nonvanishingLocus s₀ ⊔
      (InvertibleSheaf.npow L m).obj.nonvanishingLocus a = ⊤)
    (ha_cov₁ : L.obj.nonvanishingLocus s₁ ⊔
      (InvertibleSheaf.npow L m).obj.nonvanishingLocus a = ⊤)
    (hb_cov₀ : L.obj.nonvanishingLocus s₀ ⊔
      (InvertibleSheaf.npow L m).obj.nonvanishingLocus b = ⊤)
    (hb_cov₁ : L.obj.nonvanishingLocus s₁ ⊔
      (InvertibleSheaf.npow L m).obj.nonvanishingLocus b = ⊤) :
    let U₀ := L.obj.nonvanishingLocus s₀
    let U₁ := L.obj.nonvanishingLocus s₁
    let B₀ := Γ(C, U₀)
    let B₁ := Γ(C, U₁)
    let _ : Algebra k B₀ :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (C ↘ Spec (.of k)).appLE ⊤ U₀ le_top).hom.toAlgebra
    let _ : Algebra k B₁ :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (C ↘ Spec (.of k)).appLE ⊤ U₁ le_top).hom.toAlgebra
    let t₀ : B₀ := InvertibleSheaf.sectionRatio L s₀ s₁ le_rfl
    let t₁ : B₁ := InvertibleSheaf.sectionRatio L s₁ s₀ le_rfl
    let sm₀ := InvertibleSheaf.npowSection L m ⊤ s₀
    let sm₁ := InvertibleSheaf.npowSection L m ⊤ s₁
    have hm₀ : U₀ ≤ (InvertibleSheaf.npow L m).obj.nonvanishingLocus sm₀ :=
      (InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L hm ⊤ s₀).ge
    have hm₁ : U₁ ≤ (InvertibleSheaf.npow L m).obj.nonvanishingLocus sm₁ :=
      (InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L hm ⊤ s₁).ge
    let a₀ : B₀ := InvertibleSheaf.sectionRatio (InvertibleSheaf.npow L m) sm₀ a hm₀
    let b₀ : B₀ := InvertibleSheaf.sectionRatio (InvertibleSheaf.npow L m) sm₀ b hm₀
    let a₁ : B₁ := InvertibleSheaf.sectionRatio (InvertibleSheaf.npow L m) sm₁ a hm₁
    let b₁ : B₁ := InvertibleSheaf.sectionRatio (InvertibleSheaf.npow L m) sm₁ b hm₁
    let J₀ : Ideal B₀ := Ideal.span {t₀}
    let J₁ : Ideal B₁ := Ideal.span {t₁}
    let I_a₀ : Ideal B₀ := Ideal.span {a₀}
    let I_b₀ : Ideal B₀ := Ideal.span {b₀}
    Module.Finite k (B₀ ⧸ J₀) ∧
    Module.Finite k (B₁ ⧸ J₁) ∧
    Module.Finite k (B₀ ⧸ I_a₀) ∧
    Module.Finite k (B₀ ⧸ I_b₀) ∧
    (LinearMap.mulLeft k (Ideal.Quotient.mk J₀ a₀) :
        (B₀ ⧸ J₀) →ₗ[k] (B₀ ⧸ J₀)).det *
      (LinearMap.mulLeft k (Ideal.Quotient.mk J₁ b₁) :
        (B₁ ⧸ J₁) →ₗ[k] (B₁ ⧸ J₁)).det *
      (LinearMap.mulLeft k (Ideal.Quotient.mk I_b₀ t₀) :
        (B₀ ⧸ I_b₀) →ₗ[k] (B₀ ⧸ I_b₀)).det =
    (LinearMap.mulLeft k (Ideal.Quotient.mk J₀ b₀) :
        (B₀ ⧸ J₀) →ₗ[k] (B₀ ⧸ J₀)).det *
      (LinearMap.mulLeft k (Ideal.Quotient.mk J₁ a₁) :
        (B₁ ⧸ J₁) →ₗ[k] (B₁ ⧸ J₁)).det *
      (LinearMap.mulLeft k (Ideal.Quotient.mk I_a₀ t₀) :
        (B₀ ⧸ I_a₀) →ₗ[k] (B₀ ⧸ I_a₀)).det := by
  classical
  intro U₀ U₁ B₀ B₁ _ _ t₀ t₁ sm₀ sm₁ hm₀ hm₁ a₀ b₀ a₁ b₁ J₀ J₁
    I_a₀ I_b₀
  let E := C.functionField
  have hs₁ : s₁ ≠ 0 := by
    intro h0
    apply hU₀
    conv_rhs => rw [← hcov, h0, Scheme.Modules.nonvanishingLocus_zero, sup_bot_eq]
  have _ : Nonempty U₀ := chart_nonempty_of_ne_top L s₀ s₁ hcov hs₀ hU₀ 0
  have _ : Nonempty U₁ := chart_nonempty_of_ne_top L s₀ s₁ hcov hs₀ hU₀ 1
  have _ : Nonempty (U₀ ⊓ U₁ : C.Opens) := ⟨⟨genericPoint C,
    genericPoint_mem_nonvanishingLocus_of_ne_zero L hs₀,
    genericPoint_mem_nonvanishingLocus_of_ne_zero L hs₁⟩⟩
  have hU₀_aff : IsAffineOpen U₀ :=
    (chart_isAffineOpen_and_finite k hdim L s₀ s₁ hcov hs₀ hU₀ 0).1
  have hU₁_aff : IsAffineOpen U₁ :=
    (chart_isAffineOpen_and_finite k hdim L s₀ s₁ hcov hs₀ hU₀ 1).1
  have _ : IsFractionRing B₀ E := functionField_isFractionRing_of_isAffineOpen C U₀ hU₀_aff
  have _ : IsFractionRing B₁ E := functionField_isFractionRing_of_isAffineOpen C U₁ hU₁_aff
  have _ : IsDomain B₀ :=
    Function.Injective.isDomain _ (IsFractionRing.injective B₀ E)
  have _ : IsDomain B₁ :=
    Function.Injective.isDomain _ (IsFractionRing.injective B₁ E)
  have _ : IsScalarTower k B₀ E :=
    IsScalarTower.of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k C U₀)
  have _ : IsScalarTower k B₁ E :=
    IsScalarTower.of_algebraMap_eq' (Scheme.baseRingToFunctionField_eq_comp_appLE k C U₁)
  let _ : Algebra (Polynomial k) B₀ := (chartPolyHom k L s₀ s₁ hcov 0).toAlgebra
  let _ : Algebra (Polynomial k) B₁ := (chartPolyHom k L s₀ s₁ hcov 1).toAlgebra
  have _ : IsScalarTower k (Polynomial k) B₀ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change (C ↘ Spec (.of k)).appLE ⊤ U₀ le_top ((Scheme.ΓSpecIso (.of k)).inv c) =
      chartPolyHom k L s₀ s₁ hcov 0 (Polynomial.C c)
    exact (chartPolyHom_C k L s₀ s₁ hcov 0 c).symm
  have _ : IsScalarTower k (Polynomial k) B₁ := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change (C ↘ Spec (.of k)).appLE ⊤ U₁ le_top ((Scheme.ΓSpecIso (.of k)).inv c) =
      chartPolyHom k L s₀ s₁ hcov 1 (Polynomial.C c)
    exact (chartPolyHom_C k L s₀ s₁ hcov 1 c).symm
  have ht₀_alg : algebraMap (Polynomial k) B₀ Polynomial.X = t₀ :=
    chartPolyHom_X k L s₀ s₁ hcov 0
  have ht₁_alg : algebraMap (Polynomial k) B₁ Polynomial.X = t₁ :=
    chartPolyHom_X k L s₀ s₁ hcov 1
  have _ : Module.Finite (Polynomial k) B₀ :=
    chartPolyHom_finite k hdim L s₀ s₁ hcov hs₀ hU₀ 0
  have _ : Module.Finite (Polynomial k) B₁ :=
    chartPolyHom_finite k hdim L s₀ s₁ hcov hs₀ hU₀ 1
  have htf₀ : Module.IsTorsionFree (Polynomial k) B₀ := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro p x hpx
    rw [Algebra.smul_def, mul_eq_zero] at hpx
    rcases hpx with hp | hx
    · left
      exact chartPolyHom_injective k L s₀ s₁ hcov hs₀ hU₀ 0 (hp.trans (map_zero _).symm)
    · right; exact hx
  have htf₁ : Module.IsTorsionFree (Polynomial k) B₁ := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro p x hpx
    rw [Algebra.smul_def, mul_eq_zero] at hpx
    rcases hpx with hp | hx
    · left
      exact chartPolyHom_injective k L s₀ s₁ hcov hs₀ hU₀ 1 (hp.trans (map_zero _).symm)
    · right; exact hx
  have _ : Module.Free (Polynomial k) B₀ := Module.free_of_finite_type_torsion_free'
  have _ : Module.Free (Polynomial k) B₁ := Module.free_of_finite_type_torsion_free'
  let b₀_basis_raw := Module.Free.chooseBasis (Polynomial k) B₀
  let b₁_basis_raw := Module.Free.chooseBasis (Polynomial k) B₁
  let idx₀ := Module.Free.ChooseBasisIndex (Polynomial k) B₀
  let idx₁ := Module.Free.ChooseBasisIndex (Polynomial k) B₁
  let e₀ : Fin (Fintype.card idx₀) ≃ idx₀ := (Fintype.equivFin idx₀).symm
  let e₁ : Fin (Fintype.card idx₁) ≃ idx₁ := (Fintype.equivFin idx₁).symm
  let b₀_basis : Module.Basis (Fin (Fintype.card idx₀)) (Polynomial k) B₀ :=
    b₀_basis_raw.reindex e₀.symm
  let b₁_basis : Module.Basis (Fin (Fintype.card idx₁)) (Polynomial k) B₁ :=
    b₁_basis_raw.reindex e₁.symm
  have ht₀_E_ne : algebraMap B₀ E t₀ ≠ 0 := by
    intro h0
    have ht0 : t₀ = 0 := IsFractionRing.injective B₀ E (h0.trans (map_zero _).symm)
    have hX0 : Polynomial.X = (0 : Polynomial k) :=
      chartPolyHom_injective k L s₀ s₁ hcov hs₀ hU₀ 0
        (ht₀_alg.trans (ht0.trans (map_zero _).symm))
    exact Polynomial.X_ne_zero hX0
  let t : Eˣ := Units.mk0 (algebraMap B₀ E t₀) ht₀_E_ne
  have ht₀_inv : C.presheaf.map (Opens.infLELeft U₀ U₁).op t₀ *
      C.presheaf.map (Opens.infLERight U₀ U₁).op t₁ = 1 := by
    rw [InvertibleSheaf.sectionRatio_res, InvertibleSheaf.sectionRatio_res]
    have hUinf : U₀ ⊓ U₁ ≤ L.obj.nonvanishingLocus s₀ := inf_le_left
    refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus
      (nonvanishingLocus_res_le L s₀ hUinf) ?_
    dsimp only
    rw [mul_comm, mul_smul, InvertibleSheaf.sectionRatio_smul,
      InvertibleSheaf.sectionRatio_smul]
    exact (one_smul _ _).symm
  have hgerm₀ : ∀ x : B₀, algebraMap B₀ E x = C.germToFunctionField (U₀ ⊓ U₁)
      (C.presheaf.map (Opens.infLELeft U₀ U₁).op x) := fun x ↦ by
    change C.germToFunctionField U₀ x = _
    exact (ConcreteCategory.congr_hom
      (C.presheaf.germ_res (Opens.infLELeft U₀ U₁) (genericPoint C) _) x).symm
  have hgerm₁ : ∀ x : B₁, algebraMap B₁ E x = C.germToFunctionField (U₀ ⊓ U₁)
      (C.presheaf.map (Opens.infLERight U₀ U₁).op x) := fun x ↦ by
    change C.germToFunctionField U₁ x = _
    exact (ConcreteCategory.congr_hom
      (C.presheaf.germ_res (Opens.infLERight U₀ U₁) (genericPoint C) _) x).symm
  have ht₁_E : algebraMap B₁ E t₁ = ((t⁻¹ : Eˣ) : E) := by
    apply mul_left_cancel₀ ht₀_E_ne
    conv_lhs => rw [hgerm₀ t₀, hgerm₁ t₁, ← map_mul, ht₀_inv, map_one]
    exact (Units.mul_inv t).symm
  have ht_trans : ∀ p : Polynomial k, Polynomial.aeval (t : E) p = 0 → p = 0 := by
    intro p hp
    have hpoly : algebraMap B₀ E (chartPolyHom k L s₀ s₁ hcov 0 p) =
        Polynomial.aeval (t : E) p := by
      have hp_sum := congrArg (chartPolyHom k L s₀ s₁ hcov 0)
        (Polynomial.as_sum_range_C_mul_X_pow p)
      rw [map_sum] at hp_sum
      have hp_E := congrArg (algebraMap B₀ E) hp_sum
      have hms : algebraMap B₀ E (∑ x ∈ Finset.range (p.natDegree + 1),
          chartPolyHom k L s₀ s₁ hcov 0 (Polynomial.C (p.coeff x) * Polynomial.X ^ x)) =
          ∑ x ∈ Finset.range (p.natDegree + 1), algebraMap B₀ E
            (chartPolyHom k L s₀ s₁ hcov 0 (Polynomial.C (p.coeff x) * Polynomial.X ^ x)) :=
        map_sum (algebraMap B₀ E) _ _
      rw [hp_E.trans hms, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc algebraMap B₀ E (chartPolyHom k L s₀ s₁ hcov 0
            (Polynomial.C (p.coeff j) * Polynomial.X ^ j))
          = algebraMap B₀ E (chartPolyHom k L s₀ s₁ hcov 0 (Polynomial.C (p.coeff j)) *
              (chartPolyHom k L s₀ s₁ hcov 0 Polynomial.X) ^ j) := by
            rw [map_mul, map_pow]
        _ = algebraMap B₀ E (chartPolyHom k L s₀ s₁ hcov 0 (Polynomial.C (p.coeff j))) *
              (algebraMap B₀ E (chartPolyHom k L s₀ s₁ hcov 0 Polynomial.X)) ^ j :=
            (map_mul (algebraMap B₀ E) _ _).trans
              (congrArg _ (map_pow (algebraMap B₀ E) _ _))
        _ = algebraMap k E (p.coeff j) * (t : E) ^ j := by
            rw [chartPolyHom_C, chartPolyHom_X]
            exact congrArg₂ (· * ·)
              (RingHom.congr_fun
                (Scheme.baseRingToFunctionField_eq_comp_appLE k C U₀)
                (p.coeff j)).symm rfl
    have hz : (chartPolyHom k L s₀ s₁ hcov 0 p : B₀) = (0 : B₀) :=
      IsFractionRing.injective B₀ E ((hpoly.trans hp).trans (map_zero (algebraMap B₀ E)).symm)
    exact chartPolyHom_injective k L s₀ s₁ hcov hs₀ hU₀ 0 (hz.trans (map_zero _).symm)
  have ha₀_ne : a₀ ≠ 0 := by
    intro h0
    have hs : (InvertibleSheaf.npow L m).obj.presheaf.map U₀.leTop.op a = 0 := by
      have hsm := InvertibleSheaf.sectionRatio_smul (InvertibleSheaf.npow L m) sm₀ a hm₀
      dsimp only [a₀] at h0
      rw [h0, zero_smul] at hsm
      exact hsm.symm
    exact ha ((InvertibleSheaf.npow L m).map_injective_of_isIntegral U₀.leTop
      (hs.trans (map_zero _).symm))
  have hb₀_ne : b₀ ≠ 0 := by
    intro h0
    have hs : (InvertibleSheaf.npow L m).obj.presheaf.map U₀.leTop.op b = 0 := by
      have hsm := InvertibleSheaf.sectionRatio_smul (InvertibleSheaf.npow L m) sm₀ b hm₀
      dsimp only [b₀] at h0
      rw [h0, zero_smul] at hsm
      exact hsm.symm
    exact hb ((InvertibleSheaf.npow L m).map_injective_of_isIntegral U₀.leTop
      (hs.trans (map_zero _).symm))
  have hpow_ratio : ∀ (c : Γ((InvertibleSheaf.npow L m).obj, ⊤))
      (c₀ : B₀) (c₁ : B₁)
      (hc₀ : c₀ = InvertibleSheaf.sectionRatio (InvertibleSheaf.npow L m) sm₀ c hm₀)
      (hc₁ : c₁ = InvertibleSheaf.sectionRatio (InvertibleSheaf.npow L m) sm₁ c hm₁),
      algebraMap B₁ E c₁ = ((t⁻¹ : Eˣ) : E) ^ m * algebraMap B₀ E c₀ := by
    intro c c₀ c₁ hc₀ hc₁
    let U₀₁ := U₀ ⊓ U₁
    let i₀ : U₀₁ ⟶ U₀ := Opens.infLELeft U₀ U₁
    let i₁ : U₀₁ ⟶ U₁ := Opens.infLERight U₀ U₁
    have hnpow_smul : ∀ (k : ℕ) (U : C.Opens) (r : Γ(C, U)) (s : Γ(L.obj, U)),
        L.npowSection k U (r • s) = (r ^ k) • L.npowSection k U s := by
      intro k U r s
      induction k with
      | zero =>
        rw [InvertibleSheaf.npowSection_zero, InvertibleSheaf.npowSection_zero, pow_zero]
        exact (one_smul Γ(C, U) _).symm
      | succ k ih =>
        rw [InvertibleSheaf.npowSection_succ, InvertibleSheaf.npowSection_succ, ih,
          InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
          smul_smul, pow_succ]
        rfl
    have hsm_rel : (InvertibleSheaf.npow L m).obj.presheaf.map U₀₁.leTop.op sm₁ =
        C.presheaf.map i₀.op (t₀ ^ m) •
          (InvertibleSheaf.npow L m).obj.presheaf.map U₀₁.leTop.op sm₀ := by
      have h1 : t₀ • L.obj.presheaf.map U₀.leTop.op s₀ =
          L.obj.presheaf.map U₀.leTop.op s₁ :=
        InvertibleSheaf.sectionRatio_smul L s₀ s₁ le_rfl
      have h1' := congrArg (L.obj.presheaf.map i₀.op) h1
      rw [L.obj.map_smul, ← L.obj.presheaf.map_comp_apply, ← L.obj.presheaf.map_comp_apply,
        ← op_comp, Subsingleton.elim (i₀ ≫ U₀.leTop) U₀₁.leTop] at h1'
      have hnp := congrArg (L.npowSection m U₀₁) h1'
      rw [hnpow_smul, ← L.map_npowSection m U₀₁.leTop s₀,
        ← L.map_npowSection m U₀₁.leTop s₁, ← map_pow] at hnp
      exact hnp.symm
    have hr_eq : C.presheaf.map i₀.op (t₀ ^ m) * C.presheaf.map i₁.op c₁ =
        C.presheaf.map i₀.op c₀ := by
      have hm₀₁ : U₀₁ ≤ (InvertibleSheaf.npow L m).obj.nonvanishingLocus sm₀ :=
        i₀.le.trans hm₀
      have hc₀_res : C.presheaf.map i₀.op c₀ =
          InvertibleSheaf.sectionRatio (InvertibleSheaf.npow L m) sm₀ c hm₀₁ := by
        rw [hc₀, InvertibleSheaf.sectionRatio_res]
      have hc₁_res : C.presheaf.map i₁.op c₁ = InvertibleSheaf.sectionRatio
          (InvertibleSheaf.npow L m) sm₁ c (i₁.le.trans hm₁) := by
        rw [hc₁, InvertibleSheaf.sectionRatio_res]
      refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus
        (s := (InvertibleSheaf.npow L m).obj.presheaf.map U₀₁.leTop.op sm₀)
        (by rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hm₀₁) ?_
      dsimp only
      rw [mul_comm, mul_smul, ← hsm_rel, hc₀_res, hc₁_res,
        InvertibleSheaf.sectionRatio_smul, InvertibleSheaf.sectionRatio_smul]
    have hE_eq : algebraMap B₀ E (t₀ ^ m) * algebraMap B₁ E c₁ =
        algebraMap B₀ E c₀ := by
      rw [hgerm₀ (t₀ ^ m), hgerm₀ c₀, hgerm₁ c₁, ← map_mul, hr_eq]
    have hpow_ne : ((t : E) ^ m) ≠ 0 := pow_ne_zero m (Units.ne_zero t)
    apply mul_left_cancel₀ hpow_ne
    rw [← mul_assoc, ← mul_pow]
    have hmul1 : (t : E) * ((t⁻¹ : Eˣ) : E) = 1 := Units.mul_inv t
    rw [hmul1, one_pow, one_mul]
    rw [map_pow] at hE_eq
    exact hE_eq
  have ha₁_rel : algebraMap B₁ E a₁ = ((t⁻¹ : Eˣ) : E) ^ m * algebraMap B₀ E a₀ :=
    hpow_ratio a a₀ a₁ rfl rfl
  have hb₁_rel : algebraMap B₁ E b₁ = ((t⁻¹ : Eˣ) : E) ^ m * algebraMap B₀ E b₀ :=
    hpow_ratio b b₀ b₁ rfl rfl
  have hunit_a₀ : IsUnit (Ideal.Quotient.mk (Ideal.span {a₀})
      (algebraMap (Polynomial k) B₀ Polynomial.X)) := by
    rw [ht₀_alg]
    refine isUnit_quot_of_basicOpen_sup_eq hU₀_aff ?_
    rw [InvertibleSheaf.basicOpen_sectionRatio, InvertibleSheaf.basicOpen_sectionRatio,
      ← inf_sup_left, sup_comm, ha_cov₁, inf_top_eq]
  have hunit_b₀ : IsUnit (Ideal.Quotient.mk (Ideal.span {b₀})
      (algebraMap (Polynomial k) B₀ Polynomial.X)) := by
    rw [ht₀_alg]
    refine isUnit_quot_of_basicOpen_sup_eq hU₀_aff ?_
    rw [InvertibleSheaf.basicOpen_sectionRatio, InvertibleSheaf.basicOpen_sectionRatio,
      ← inf_sup_left, sup_comm, hb_cov₁, inf_top_eq]
  have hunit_a₁ : IsUnit (Ideal.Quotient.mk (Ideal.span {a₁})
      (algebraMap (Polynomial k) B₁ Polynomial.X)) := by
    rw [ht₁_alg]
    refine isUnit_quot_of_basicOpen_sup_eq hU₁_aff ?_
    rw [InvertibleSheaf.basicOpen_sectionRatio, InvertibleSheaf.basicOpen_sectionRatio,
      ← inf_sup_left, sup_comm, ha_cov₀, inf_top_eq]
  have hunit_b₁ : IsUnit (Ideal.Quotient.mk (Ideal.span {b₁})
      (algebraMap (Polynomial k) B₁ Polynomial.X)) := by
    rw [ht₁_alg]
    refine isUnit_quot_of_basicOpen_sup_eq hU₁_aff ?_
    rw [InvertibleSheaf.basicOpen_sectionRatio, InvertibleSheaf.basicOpen_sectionRatio,
      ← inf_sup_left, sup_comm, hb_cov₀, inf_top_eq]
  have ht₀_E_val : algebraMap B₀ E (algebraMap (Polynomial k) B₀ Polynomial.X) = (t : E) :=
    congrArg (algebraMap B₀ E) ht₀_alg
  have ht₁_E_val :
      algebraMap B₁ E (algebraMap (Polynomial k) B₁ Polynomial.X) = ((t⁻¹ : Eˣ) : E) :=
    (congrArg (algebraMap B₁ E) ht₁_alg).trans ht₁_E
  have hcore := CurveWeil.weil_algebraic_core t ht_trans ht₀_E_val ht₁_E_val
    b₀_basis b₁_basis m a₀ b₀ ha₀_ne hb₀_ne a₁ b₁ ha₁_rel hb₁_rel
    hunit_a₀ hunit_b₀ hunit_a₁ hunit_b₁
  have h_transport : ∀ (x₀ : B₀) (x₁ : B₁),
      algebraMap (Polynomial k) B₀ Polynomial.X = x₀ →
      algebraMap (Polynomial k) B₁ Polynomial.X = x₁ →
      Module.Finite k (B₀ ⧸ Ideal.span {x₀}) ∧
      Module.Finite k (B₁ ⧸ Ideal.span {x₁}) ∧
      Module.Finite k (B₀ ⧸ I_a₀) ∧
      Module.Finite k (B₀ ⧸ I_b₀) ∧
      (LinearMap.mulLeft k (Ideal.Quotient.mk (Ideal.span {x₀}) a₀) :
        (B₀ ⧸ Ideal.span {x₀}) →ₗ[k] (B₀ ⧸ Ideal.span {x₀})).det *
      (LinearMap.mulLeft k (Ideal.Quotient.mk (Ideal.span {x₁}) b₁) :
        (B₁ ⧸ Ideal.span {x₁}) →ₗ[k] (B₁ ⧸ Ideal.span {x₁})).det *
      (LinearMap.mulLeft k (Ideal.Quotient.mk I_b₀ x₀) :
        (B₀ ⧸ I_b₀) →ₗ[k] (B₀ ⧸ I_b₀)).det =
      (LinearMap.mulLeft k (Ideal.Quotient.mk (Ideal.span {x₀}) b₀) :
        (B₀ ⧸ Ideal.span {x₀}) →ₗ[k] (B₀ ⧸ Ideal.span {x₀})).det *
      (LinearMap.mulLeft k (Ideal.Quotient.mk (Ideal.span {x₁}) a₁) :
        (B₁ ⧸ Ideal.span {x₁}) →ₗ[k] (B₁ ⧸ Ideal.span {x₁})).det *
      (LinearMap.mulLeft k (Ideal.Quotient.mk I_a₀ x₀) :
        (B₀ ⧸ I_a₀) →ₗ[k] (B₀ ⧸ I_a₀)).det := by
    intro x₀ x₁ hx₀ hx₁
    cases hx₀
    cases hx₁
    exact hcore
  exact h_transport t₀ t₁ ht₀_alg ht₁_alg

end SchemeWeilReciprocity

end AlgebraicGeometry.CurveWeilCurve
