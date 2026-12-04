/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cohomology.Reduced
public import TauCeti.Topology.MappingTorus.Basic

import PaperLib.AlgebraicTopology.Cohomology.RelativeCoefficient
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
import TauCeti.AlgebraicTopology.Singular.MappingTorus.CyclicCover

/-!
# Cohomological Wang Sequence, Bijectivity, and Sharpness for Mapping Tori

This module develops the cohomological Wang exact sequence of a mapping torus
`TauCeti.MappingTorus φ` for an arbitrary topological space `F` and homeomorphism `φ : F ≃ₜ F`,
establishes bijectivity of `𝟙 - φ^*` on positive-degree and reduced integral singular cohomology
when `F` is path-connected and `M_φ` has the integral cohomology of a circle, and proves sharpness
of the path-connectedness hypothesis on the discrete two-point swap `boolSwap`.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.MappingTorus.cylinderCohomologyIso`: cylinder homotopy isomorphism
  `H^q(F; R, k, M) ≅ H^q(F × ℝ; R, k, M)`.
- `PaperLib.MappingTorus.cohomologicalWangIncl`: fiber-inclusion pullback
  `i^* : H^q(M_φ; R, k, M) ⟶ H^q(F; R, k, M)`.
- `PaperLib.MappingTorus.cohomologicalWangEndo`: monodromy variation endomorphism
  `𝟙 - φ^* : H^q(F; R, k, M) ⟶ H^q(F; R, k, M)`.
- `PaperLib.MappingTorus.cohomologicalWangδ`: connecting coboundary
  `δ^q : H^q(F; R, k, M) ⟶ H^{q+1}(M_φ; R, k, M)` of the infinite cyclic cover.
- `PaperLib.MappingTorus.boolSwap`: the swap homeomorphism `τ(b) = !b` on discrete `Bool`.

## Main results

- `PaperLib.MappingTorus.mono_cohomologicalWangIncl_zero`,
  `PaperLib.MappingTorus.cohomologicalWangIncl_comp_endo`,
  `PaperLib.MappingTorus.cohomologicalWangEndo_comp_δ`,
  `PaperLib.MappingTorus.cohomologicalWangδ_comp_incl`,
  `PaperLib.MappingTorus.cohomologicalWang_exact₁`,
  `PaperLib.MappingTorus.cohomologicalWang_exact₂`,
  `PaperLib.MappingTorus.cohomologicalWang_exact₃`,
  `PaperLib.MappingTorus.id_sub_singularCohomologyMap_zero_eq_zero`: exactness of the
  cohomological Wang sequence and vanishing of `𝟙 - φ^*` in degree `0` on path-connected fibers.
- `PaperLib.MappingTorus.isAddTorsionFree_singularCohomology_one_uliftInt`,
  `PaperLib.MappingTorus.singularCohomology_zero_iso_of_pathConnectedSpace`,
  `PaperLib.MappingTorus.isIso_id_sub_singularCohomologyMap_of_mappingTorus`,
  `PaperLib.MappingTorus.isIso_id_sub_reducedSingularCohomologyMap_of_mappingTorus`:
  torsion-freeness of `H^1(F; ℤ)` and bijectivity of `𝟙 - φ^*` on `H^q(F; ℤ)` (`q ≥ 1`) and
  `H̃^q(F; ℤ)` (`q ≥ 0`) for path-connected fibers over circle-cohomology mapping tori.
- `PaperLib.MappingTorus.not_pathConnectedSpace_bool`,
  `PaperLib.MappingTorus.singularCohomology_zero_mappingTorus_boolSwap`,
  `PaperLib.MappingTorus.singularCohomology_one_mappingTorus_boolSwap`,
  `PaperLib.MappingTorus.isZero_singularCohomology_mappingTorus_boolSwap_of_ge_two`,
  `PaperLib.MappingTorus.not_isIso_id_sub_reducedSingularCohomologyMap_boolSwap_zero`:
  sharpness of the path-connectedness hypothesis on `boolSwap`.

## References

- H.-C. Wang, *The homology groups of the fibre bundles over a sphere*, Duke Math. J. 16 (1949),
  no. 1, 33–38, doi:10.1215/s0012-7094-49-01603-8.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN 0-521-79540-0,
  Example 2.48 and Section 3.1.
- J. Milnor, *Singular Points of Complex Hypersurfaces*, Annals of Mathematics Studies 61,
  Princeton University Press, 1969, doi:10.1515/9781400881819, Section 8.

## Tags

algebraic topology, singular cohomology, reduced cohomology, mapping torus, Wang sequence
-/

public section

open CategoryTheory Limits Set Topology

namespace PaperLib.MappingTorus

open TauCeti
open TauCeti.MappingTorus

/-! ### 1. Mapping-torus cohomological Wang sequence -/

section CohomologicalWangSequence

universe w v u

variable {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)
  {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

private noncomputable abbrev cyclicCoverCochainSC :
    ShortComplex (CochainComplex (ModuleCat.{v} k) ℕ) :=
  ShortComplex.mk
    (X₁ := (TopCat.of (MappingTorus φ)).singularCochainComplex R k M)
    (X₂ := (TopCat.of (F × ℝ)).singularCochainComplex R k M)
    (X₃ := (TopCat.of (F × ℝ)).singularCochainComplex R k M)
    (TopCat.singularCochainComplexMap (TopCat.ofHom (coverMap φ)))
    (𝟙 _ - TopCat.singularCochainComplexMap (TopCat.ofHom (deck φ : C(F × ℝ, F × ℝ))))
    (by
      rw [Preadditive.comp_sub, Category.comp_id, ← TopCat.singularCochainComplexMap_comp,
        sub_eq_zero]
      exact congrArg TopCat.singularCochainComplexMap (TopCat.ext fun p ↦ (coverMap_deck φ p).symm))

private lemma cyclicCoverCochainSC_shortExact :
    (cyclicCoverCochainSC φ R k M).ShortExact := by
  have (i : ℕ) : IsSplitMono ((cyclicCoverShortComplex φ R).f.f i) :=
    isSplitMono_id_sub_deckChainMap_f φ R i
  have hSE := TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor k M
    (cyclicCoverShortComplex_shortExact φ R)
  let e1 : ((cyclicCoverShortComplex φ R).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor k M)).X₁ ≅ (cyclicCoverCochainSC φ R k M).X₁ :=
    { hom := 𝟙 _, inv := 𝟙 _ }
  let e2 : ((cyclicCoverShortComplex φ R).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor k M)).X₂ ≅ (cyclicCoverCochainSC φ R k M).X₂ :=
    { hom := 𝟙 _, inv := 𝟙 _ }
  let e3 : ((cyclicCoverShortComplex φ R).op.map
      (TauCeti.ChainComplex.linearYonedaFunctor k M)).X₃ ≅ (cyclicCoverCochainSC φ R k M).X₃ :=
    { hom := 𝟙 _, inv := 𝟙 _ }
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk e1 e2 e3 ?_ ?_) hSE
  · refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun ψ ↦ ?_)
    have h1 : ((e1.hom ≫ (cyclicCoverCochainSC φ R k M).f).f n) ψ =
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (coverMap φ))) R).f n ≫ ψ := rfl
    have h2 : ((((cyclicCoverShortComplex φ R).op.map
        (TauCeti.ChainComplex.linearYonedaFunctor k M)).f ≫ e2.hom).f n) ψ =
        (coverChainMap φ R).f n ≫ ψ := rfl
    rw [h1, h2, coverChainMap_def]; rfl
  · refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun ψ ↦ ?_)
    let Xc := ((AlgebraicTopology.singularChainComplexFunctor C).obj R).obj (TopCat.of (F × ℝ))
    let ψ' : Xc.X n ⟶ M := ψ
    let d' : Xc.X n ⟶ Xc.X n :=
      (((AlgebraicTopology.singularChainComplexFunctor C).obj R).map
        (TopCat.ofHom (deck φ : C(F × ℝ, F × ℝ)))).f n
    have h1 : ((e2.hom ≫ (cyclicCoverCochainSC φ R k M).g).f n) ψ = ψ' - d' ≫ ψ' := rfl
    have h2 : ((((cyclicCoverShortComplex φ R).op.map
        (TauCeti.ChainComplex.linearYonedaFunctor k M)).g ≫ e3.hom).f n) ψ =
        (𝟙 Xc - deckChainMap φ R).f n ≫ ψ' := rfl
    have hsub : (𝟙 Xc - deckChainMap φ R).f n ≫ ψ' = ψ' - d' ≫ ψ' := by
      rw [deckChainMap_def, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
        Preadditive.sub_comp, Category.id_comp]
    exact h1.trans (hsub.symm.trans h2.symm)

variable (F) in
/-- Isomorphism `H^q(F) ≅ H^q(F × ℝ)` induced by `cylinderHomotopyEquiv F`. -/
noncomputable def cylinderCohomologyIso (q : ℕ) :
    (TopCat.of F).singularCohomology R k M q ≅ (TopCat.of (F × ℝ)).singularCohomology R k M q :=
  { hom := TopCat.singularCohomologyMap (TopCat.ofHom (cylinderHomotopyEquiv F).toFun) q
    inv := TopCat.singularCohomologyMap (TopCat.ofHom (cylinderHomotopyEquiv F).invFun) q
    hom_inv_id := (TopCat.singularCohomologyMap_comp _ _ q).symm.trans
      ((TopCat.Homotopy.congr_singularCohomologyMap (cylinderHomotopyEquiv F).right_inv.some
        R k M q).trans (TopCat.singularCohomologyMap_id _ q))
    inv_hom_id := (TopCat.singularCohomologyMap_comp _ _ q).symm.trans
      ((TopCat.Homotopy.congr_singularCohomologyMap (cylinderHomotopyEquiv F).left_inv.some
        R k M q).trans (TopCat.singularCohomologyMap_id _ q)) }

/-- Fibre-inclusion pullback `i^* : H^q(M_φ) ⟶ H^q(F)` in the cohomological Wang sequence. -/
noncomputable def cohomologicalWangIncl (q : ℕ) :
    (TopCat.of (MappingTorus φ)).singularCohomology R k M q ⟶
      (TopCat.of F).singularCohomology R k M q :=
  TopCat.singularCohomologyMap (TopCat.ofHom (incl φ)) q

/-- Definitional unfolding of `cohomologicalWangIncl`. -/
theorem cohomologicalWangIncl_def (q : ℕ) :
    cohomologicalWangIncl φ R k M q =
      TopCat.singularCohomologyMap (TopCat.ofHom (incl φ)) q := by rfl

/-- Monodromy variation endomorphism `𝟙 - φ^* : H^q(F) ⟶ H^q(F)`. -/
noncomputable def cohomologicalWangEndo (q : ℕ) :
    (TopCat.of F).singularCohomology R k M q ⟶ (TopCat.of F).singularCohomology R k M q :=
  𝟙 _ - TopCat.singularCohomologyMap (TopCat.ofHom (φ : C(F, F))) q

/-- Definitional unfolding of `cohomologicalWangEndo`. -/
theorem cohomologicalWangEndo_def (q : ℕ) :
    cohomologicalWangEndo φ R k M q =
      𝟙 _ - TopCat.singularCohomologyMap (TopCat.ofHom (φ : C(F, F))) q := by rfl

/-- Connecting coboundary morphism `δ^q : H^q(F) ⟶ H^{q+1}(M_φ)`. -/
noncomputable def cohomologicalWangδ (q : ℕ) :
    (TopCat.of F).singularCohomology R k M q ⟶
      (TopCat.of (MappingTorus φ)).singularCohomology R k M (q + 1) :=
  (cylinderCohomologyIso F R k M q).hom ≫
    (cyclicCoverCochainSC_shortExact φ R k M).δ q (q + 1) (by simp)

private lemma cohomologyMap_cover_comp_inv (q : ℕ) :
    HomologicalComplex.homologyMap (cyclicCoverCochainSC φ R k M).f q ≫
        (cylinderCohomologyIso F R k M q).inv = cohomologicalWangIncl φ R k M q := by
  change TopCat.singularCohomologyMap (TopCat.ofHom (coverMap φ)) q ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (cylinderHomotopyEquiv F).invFun) q =
    TopCat.singularCohomologyMap (TopCat.ofHom (incl φ)) q
  rw [← TopCat.singularCohomologyMap_comp]
  exact congrArg (TopCat.singularCohomologyMap · q) (TopCat.ext fun x ↦ by simp)

private lemma cohomologyMap_cover_eq (q : ℕ) :
    HomologicalComplex.homologyMap (cyclicCoverCochainSC φ R k M).f q =
      cohomologicalWangIncl φ R k M q ≫ (cylinderCohomologyIso F R k M q).hom := by
  rw [← cohomologyMap_cover_comp_inv φ R k M q, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma hom_comp_cohomologyMap_id_sub_deck (q : ℕ) :
    (cylinderCohomologyIso F R k M q).hom ≫
        HomologicalComplex.homologyMap (cyclicCoverCochainSC φ R k M).g q =
      cohomologicalWangEndo φ R k M q ≫ (cylinderCohomologyIso F R k M q).hom := by
  change (cylinderCohomologyIso F R k M q).hom ≫ HomologicalComplex.homologyMap
      (𝟙 _ - TopCat.singularCochainComplexMap (TopCat.ofHom (deck φ : C(F × ℝ, F × ℝ)))) q = _
  rw [HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_id,
    cohomologicalWangEndo_def, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
    Category.id_comp]; congr 1
  change TopCat.singularCohomologyMap (TopCat.ofHom (cylinderHomotopyEquiv F).toFun) q ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (deck φ : C(F × ℝ, F × ℝ))) q =
    TopCat.singularCohomologyMap (TopCat.ofHom (φ : C(F, F))) q ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (cylinderHomotopyEquiv F).toFun) q
  rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
  exact congrArg (TopCat.singularCohomologyMap · q) (TopCat.ext fun p ↦ by simp)

/-- In degree `0`, the fibre-inclusion pullback `H^0(M_φ) ⟶ H^0(F)` is a monomorphism. -/
instance mono_cohomologicalWangIncl_zero : Mono (cohomologicalWangIncl φ R k M 0) := by
  have : Mono (cyclicCoverCochainSC φ R k M).f := (cyclicCoverCochainSC_shortExact φ R k M).mono_f
  let _ : Mono ((cyclicCoverCochainSC φ R k M).f.f 0) :=
    Functor.map_mono (HomologicalComplex.eval (ModuleCat.{v} k) (ComplexShape.up ℕ) 0)
      (cyclicCoverCochainSC φ R k M).f
  have hmono : Mono (HomologicalComplex.homologyMap (cyclicCoverCochainSC φ R k M).f 0) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel
      (cyclicCoverCochainSC φ R k M).f 0 fun i h ↦ by rw [ComplexShape.up_Rel] at h; omega
  have : Mono (cohomologicalWangIncl φ R k M 0 ≫ (cylinderCohomologyIso F R k M 0).hom) :=
    cohomologyMap_cover_eq φ R k M 0 ▸ hmono
  exact mono_of_mono (cohomologicalWangIncl φ R k M 0) (cylinderCohomologyIso F R k M 0).hom

/-- Composite vanishing `(i^*) ≫ (𝟙 - φ^*) = 0` in the cohomological Wang sequence. -/
@[reassoc] theorem cohomologicalWangIncl_comp_endo (q : ℕ) :
    cohomologicalWangIncl φ R k M q ≫ cohomologicalWangEndo φ R k M q = 0 := by
  rw [← cancel_mono (cylinderCohomologyIso F R k M q).hom, zero_comp, Category.assoc,
    ← hom_comp_cohomologyMap_id_sub_deck, ← Category.assoc, ← cohomologyMap_cover_eq,
    ← HomologicalComplex.homologyMap_comp, (cyclicCoverCochainSC φ R k M).zero,
    HomologicalComplex.homologyMap_zero]

/-- Composite vanishing `(𝟙 - φ^*) ≫ δ^q = 0` in the cohomological Wang sequence. -/
@[reassoc] theorem cohomologicalWangEndo_comp_δ (q : ℕ) :
    cohomologicalWangEndo φ R k M q ≫ cohomologicalWangδ φ R k M q = 0 := by
  rw [cohomologicalWangδ, ← Category.assoc, ← hom_comp_cohomologyMap_id_sub_deck,
    Category.assoc, (cyclicCoverCochainSC_shortExact φ R k M).comp_δ q (q + 1) (by simp), comp_zero]

/-- Composite vanishing `δ^q ≫ i^* = 0` in the cohomological Wang sequence. -/
@[reassoc] theorem cohomologicalWangδ_comp_incl (q : ℕ) :
    cohomologicalWangδ φ R k M q ≫ cohomologicalWangIncl φ R k M (q + 1) = 0 := by
  rw [← cohomologyMap_cover_comp_inv φ R k M (q + 1), cohomologicalWangδ, Category.assoc,
    ← Category.assoc ((cyclicCoverCochainSC_shortExact φ R k M).δ q (q + 1) (by simp)),
    (cyclicCoverCochainSC_shortExact φ R k M).δ_comp q (q + 1) (by simp), zero_comp, comp_zero]

/-- **Cohomological Wang exactness at `H^{q+1}(M_φ)`**. -/
theorem cohomologicalWang_exact₁ (q : ℕ) :
    (ShortComplex.mk _ _ (cohomologicalWangδ_comp_incl φ R k M q)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((cyclicCoverCochainSC_shortExact φ R k M).homology_exact₁ q (q + 1) (by simp))
  exact ShortComplex.isoMk (cylinderCohomologyIso F R k M q).symm (Iso.refl _)
    (cylinderCohomologyIso F R k M (q + 1)).symm (by simp [cohomologicalWangδ])
    (by dsimp; exact (cohomologyMap_cover_comp_inv φ R k M (q + 1)).symm)

private lemma symm_hom_comp_endo (q : ℕ) :
    (cylinderCohomologyIso F R k M q).symm.hom ≫ cohomologicalWangEndo φ R k M q =
      HomologicalComplex.homologyMap (cyclicCoverCochainSC φ R k M).g q ≫
        (cylinderCohomologyIso F R k M q).symm.hom := by
  rw [Iso.symm_hom, ← cancel_epi (cylinderCohomologyIso F R k M q).hom, Iso.hom_inv_id_assoc,
    ← Category.assoc, hom_comp_cohomologyMap_id_sub_deck, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- **Cohomological Wang exactness at the first `H^q(F)`**. -/
theorem cohomologicalWang_exact₂ (q : ℕ) :
    (ShortComplex.mk _ _ (cohomologicalWangIncl_comp_endo φ R k M q)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((cyclicCoverCochainSC_shortExact φ R k M).homology_exact₂ q)
  exact ShortComplex.isoMk (Iso.refl _) (cylinderCohomologyIso F R k M q).symm
    (cylinderCohomologyIso F R k M q).symm
    (by dsimp; rw [Category.id_comp, cohomologyMap_cover_comp_inv])
    (symm_hom_comp_endo φ R k M q)

/-- **Cohomological Wang exactness at the second `H^q(F)`**. -/
theorem cohomologicalWang_exact₃ (q : ℕ) :
    (ShortComplex.mk _ _ (cohomologicalWangEndo_comp_δ φ R k M q)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((cyclicCoverCochainSC_shortExact φ R k M).homology_exact₃ q (q + 1) (by simp))
  exact ShortComplex.isoMk (cylinderCohomologyIso F R k M q).symm
    (cylinderCohomologyIso F R k M q).symm (Iso.refl _)
    (symm_hom_comp_endo φ R k M q) (by simp [cohomologicalWangδ])

/-- On a path-connected fibre `F`, `𝟙 - φ^* = 0` in degree `0`. -/
theorem id_sub_singularCohomologyMap_zero_eq_zero [PathConnectedSpace F] :
    𝟙 ((TopCat.of F).singularCohomology R k M 0) -
      TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom (φ : C(F, F))) 0 = 0 := by
  rw [sub_eq_zero]; symm
  rw [← cancel_epi ((TopCat.of F).singularCohomology₀η R k M),
    TopCat.singularCohomology₀η_naturality, Category.comp_id]

end CohomologicalWangSequence

/-! ### 2. Mapping-torus Wang bijectivity on circle-cohomology total spaces -/

section WangBijectivity

universe w

private noncomputable def homUliftIntEquivSelf :
    (ModuleCat.of ℤ (ULift.{w} ℤ) ⟶ ModuleCat.of ℤ (ULift.{w} ℤ)) ≃ₗ[ℤ] ULift.{w} ℤ where
  toFun f := f (ULift.up 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m := ModuleCat.ofHom
    { toFun x := ⟨x.down * m.down⟩, map_add' x y := ULift.ext (add_mul x.down y.down m.down),
      map_smul' r x := ULift.ext (mul_assoc r x.down m.down) }
  left_inv f := ModuleCat.hom_ext (LinearMap.ext fun x ↦ ULift.ext (by
    have hx : x = x.down • ULift.up (1 : ℤ) := ULift.ext (by simp)
    conv_rhs => rw [hx, map_zsmul]
    change x.down * (f (ULift.up 1)).down = (x.down • f (ULift.up 1)).down; simp [zsmul_eq_mul]))
  right_inv m := ULift.ext (one_mul m.down)

/-- For every topological space `F : Type w`, `H^1(F; ℤ)` is torsion-free (`IsAddTorsionFree`). -/
theorem isAddTorsionFree_singularCohomology_one_uliftInt (F : Type w) [TopologicalSpace F] :
    let Z := ModuleCat.of ℤ (ULift.{w} ℤ)
    IsAddTorsionFree ((TopCat.of F).singularCohomology Z ℤ Z 1) := by
  intro Z
  have : Module.Projective ℤ Z :=
    Module.Projective.of_equiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm
  have : Projective Z := inferInstance
  let S := TopCat.toSSet.obj (TopCat.of F); let X := S.chainComplex Z
  have (q : ℕ) : Projective (X.X q) := SSet.projective_chainComplex_X_of_projective S Z q
  have hproj0 : Projective (X.homology 0) := Projective.of_iso
    ((TopCat.of F).singularHomology₀Iso Z).symm
    ⟨fun f e _ ↦ ⟨Sigma.desc fun c ↦ Projective.factorThru (Sigma.ι (fun _ ↦ Z) c ≫ f) e,
      Sigma.hom_ext _ _ fun c ↦ by rw [Sigma.ι_comp_desc_assoc, Projective.factorThru_comp]⟩⟩
  have hbij : Function.Bijective ((TopCat.of F).singularKronecker (R := Z) (M := Z) ℤ 1) := by
    rw [TopCat.singularKronecker_def]
    exact TauCeti.ChainComplex.kronecker_bijective_of_projective_homology_lt (k := ℤ) (X := X)
      (Y := Z) 1 fun j hj ↦ Nat.lt_one_iff.mp hj ▸ hproj0
  refine ⟨fun m hm a b _ hab ↦ hbij.1 (ModuleCat.hom_ext (LinearMap.ext fun c ↦ ULift.ext ?_))⟩
  have h1 := congrArg (fun g : X.homology 1 ⟶ Z ↦ (g c).down)
    (congrArg ((TopCat.of F).singularKronecker (R := Z) (M := Z) ℤ 1) hab)
  simp only [map_nsmul] at h1
  change m • (((TopCat.of F).singularKronecker ℤ 1 a) c).down =
    m • (((TopCat.of F).singularKronecker ℤ 1 b) c).down at h1
  exact nsmul_right_injective hm h1

/-- On a path-connected fibre `F`, `H^0(M_φ; ℤ) ≅ ℤ`. -/
theorem singularCohomology_zero_iso_of_pathConnectedSpace {F : Type w} [TopologicalSpace F]
    [PathConnectedSpace F] (φ : F ≃ₜ F) :
    let Z := ModuleCat.of ℤ (ULift.{w} ℤ)
    Nonempty ((TopCat.of (MappingTorus φ)).singularCohomology Z ℤ Z 0 ≅ Z) := by
  intro Z
  have : Epi (cohomologicalWangIncl φ Z ℤ Z 0) :=
    (cohomologicalWang_exact₂ φ Z ℤ Z 0).epi_f (id_sub_singularCohomologyMap_zero_eq_zero φ Z ℤ Z)
  have : IsIso (cohomologicalWangIncl φ Z ℤ Z 0) :=
    isIso_of_mono_of_epi (cohomologicalWangIncl φ Z ℤ Z 0)
  exact ⟨asIso (cohomologicalWangIncl φ Z ℤ Z 0) ≪≫
    (asIso ((TopCat.of F).singularCohomology₀η Z ℤ Z)).symm ≪≫ homUliftIntEquivSelf.toModuleIso⟩

/-- **Mapping-torus cohomological Wang bijectivity** (positive degrees `q ≥ 1`). -/
theorem isIso_id_sub_singularCohomologyMap_of_mappingTorus {F : Type w} [TopologicalSpace F]
    [PathConnectedSpace F] (φ : F ≃ₜ F)
    (h1 : Nonempty ((TopCat.of (MappingTorus φ)).singularCohomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) 1 ≅
      ModuleCat.of ℤ (ULift.{w} ℤ)))
    (hk : ∀ k ≥ 2, IsZero ((TopCat.of (MappingTorus φ)).singularCohomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) k))
    {q : ℕ} (hq : 1 ≤ q) :
    let Z := ModuleCat.of ℤ (ULift.{w} ℤ)
    IsIso (𝟙 ((TopCat.of F).singularCohomology Z ℤ Z q) -
      TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) (TopCat.ofHom (φ : C(F, F))) q) := by
  intro Z; change IsIso (cohomologicalWangEndo φ Z ℤ Z q)
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = r + 1 := ⟨q - 1, by omega⟩
  cases r with
  | zero =>
    have hmono_δ0 : Mono (cohomologicalWangδ φ Z ℤ Z 0) :=
      (cohomologicalWang_exact₃ φ Z ℤ Z 0).mono_g
        (id_sub_singularCohomologyMap_zero_eq_zero φ Z ℤ Z)
    have hinj_δ0 := (ModuleCat.mono_iff_injective (cohomologicalWangδ φ Z ℤ Z 0)).mp hmono_δ0
    let e0 : ℤ ≃ₗ[ℤ] (TopCat.of F).singularCohomology Z ℤ Z 0 :=
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.trans (homUliftIntEquivSelf.symm.trans
        (asIso ((TopCat.of F).singularCohomology₀η Z ℤ Z)).toLinearEquiv)
    let e1 : (TopCat.of (MappingTorus φ)).singularCohomology Z ℤ Z 1 ≃ₗ[ℤ] ℤ :=
      h1.some.toLinearEquiv.trans (ULift.moduleEquiv (R := ℤ) (M := ℤ))
    let m : ℤ := e1 (cohomologicalWangδ φ Z ℤ Z 0 (e0 1))
    have hm_ne : m ≠ 0 := fun hm0 ↦ one_ne_zero (e0.map_eq_zero_iff.mp
      (hinj_δ0 ((e1.map_eq_zero_iff.mp hm0).trans (map_zero _).symm)))
    have := isAddTorsionFree_singularCohomology_one_uliftInt F
    have hincl1_zero : cohomologicalWangIncl φ Z ℤ Z 1 = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun y ↦ by
        have hmy : m • y = cohomologicalWangδ φ Z ℤ Z 0 (e0 (e1 y)) := e1.injective (by
          have he0y : e0 (e1 y) = e1 y • e0 1 := by simpa using map_zsmul e0 (e1 y) (1 : ℤ)
          rw [he0y, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
          exact mul_comm m (e1 y))
        have hmz : m • (cohomologicalWangIncl φ Z ℤ Z 1 y) = 0 := by
          rw [← map_zsmul, hmy]
          exact ConcreteCategory.congr_hom (cohomologicalWangδ_comp_incl φ Z ℤ Z 0) (e0 (e1 y))
        exact (IsAddTorsionFree.zsmul_eq_zero_iff_right hm_ne).mp hmz)
    have : Mono (cohomologicalWangEndo φ Z ℤ Z 1) :=
      (cohomologicalWang_exact₂ φ Z ℤ Z 1).mono_g hincl1_zero
    have : Epi (cohomologicalWangEndo φ Z ℤ Z 1) :=
      (cohomologicalWang_exact₃ φ Z ℤ Z 1).epi_f ((hk 2 le_rfl).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi (cohomologicalWangEndo φ Z ℤ Z 1)
  | succ s =>
    have : Mono (cohomologicalWangEndo φ Z ℤ Z (s + 2)) :=
      (cohomologicalWang_exact₂ φ Z ℤ Z (s + 2)).mono_g ((hk (s + 2) (by omega)).eq_of_src _ _)
    have : Epi (cohomologicalWangEndo φ Z ℤ Z (s + 2)) :=
      (cohomologicalWang_exact₃ φ Z ℤ Z (s + 2)).epi_f ((hk (s + 3) (by omega)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi (cohomologicalWangEndo φ Z ℤ Z (s + 2))

/-- **Mapping-torus cohomological Wang bijectivity** (reduced cohomology in all degrees `q : ℕ`). -/
theorem isIso_id_sub_reducedSingularCohomologyMap_of_mappingTorus {F : Type w}
    [TopologicalSpace F] [PathConnectedSpace F] (φ : F ≃ₜ F)
    (h1 : Nonempty ((TopCat.of (MappingTorus φ)).singularCohomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) 1 ≅
      ModuleCat.of ℤ (ULift.{w} ℤ)))
    (hk : ∀ k ≥ 2, IsZero ((TopCat.of (MappingTorus φ)).singularCohomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) k)) (q : ℕ) :
    let Z := ModuleCat.of ℤ (ULift.{w} ℤ)
    IsIso (𝟙 ((TopCat.of F).reducedSingularCohomology Z ℤ Z q) -
      TopCat.reducedSingularCohomologyMap (R := Z) (k := ℤ) (M := Z)
        (TopCat.ofHom (φ : C(F, F))) q) := by
  intro Z; cases q with
  | zero =>
    have hz := TauCeti.isZero_reducedSingularCohomology_zero Z ℤ Z (TopCat.of F)
    rw [hz.eq_of_src (𝟙 _ - _) (𝟙 _)]; infer_instance
  | succ r => exact isIso_id_sub_singularCohomologyMap_of_mappingTorus φ h1 hk (Nat.succ_pos r)

end WangBijectivity

/-! ### 3. Sharpness of path-connectedness on the discrete two-point swap -/

section BoolSwapCounterexample

private abbrev Z₀ : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- The swap homeomorphism `τ(b) = !b` on the two-point discrete space `Bool`. -/
def boolSwap : Bool ≃ₜ Bool where
  toEquiv := { toFun := not, invFun := not, left_inv := Bool.not_not, right_inv := Bool.not_not }
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Evaluation of `boolSwap` is boolean negation. -/
@[simp, grind =] theorem boolSwap_apply (b : Bool) : boolSwap b = !b := by rfl

/-- Inverse evaluation of `boolSwap` is boolean negation. -/
@[simp, grind =] theorem boolSwap_symm_apply (b : Bool) : boolSwap.symm b = !b := by rfl

/-- The two-point discrete space `Bool` is not path-connected. -/
theorem not_pathConnectedSpace_bool : ¬ PathConnectedSpace Bool := fun h ↦ by
  let γ := h.somePath false true
  have hclopen : IsClopen (γ ⁻¹' ({false} : Set Bool)) :=
    ⟨(isClosed_discrete _).preimage γ.continuous, (isOpen_discrete _).preimage γ.continuous⟩
  have huniv : γ ⁻¹' ({false} : Set Bool) = univ := hclopen.eq_univ ⟨0, by simp⟩
  have h1 : γ 1 = false := mem_preimage.mp (huniv ▸ mem_univ 1)
  exact absurd (γ.target.symm.trans h1) (by decide)

private lemma zerothHomotopy_mk_bool_injective :
    Function.Injective (ZerothHomotopy.mk : TopCat.of Bool → ZerothHomotopy (TopCat.of Bool)) := by
  intro b₁ b₂ h; obtain ⟨γ⟩ := Quotient.exact h
  have hclopen : IsClopen (γ ⁻¹' ({b₁} : Set Bool)) :=
    ⟨(isClosed_discrete _).preimage γ.continuous, (isOpen_discrete _).preimage γ.continuous⟩
  have huniv : γ ⁻¹' ({b₁} : Set Bool) = univ := hclopen.eq_univ ⟨0, by simp⟩
  have h1 : γ 1 = b₁ := mem_preimage.mp (huniv ▸ mem_univ 1)
  exact h1.symm.trans γ.target

private noncomputable def zerothHomotopyBoolEquiv : Bool ≃ ZerothHomotopy (TopCat.of Bool) :=
  Equiv.ofBijective ZerothHomotopy.mk
    ⟨zerothHomotopy_mk_bool_injective, ZerothHomotopy.mk_surjective⟩

private noncomputable def cohomologyZeroBoolEquiv :
    (TopCat.of Bool).singularCohomology Z₀ ℤ Z₀ 0 ≃ₗ[ℤ] (Bool → ℤ) :=
  (((TopCat.of Bool).singularCohomology₀Equiv Z₀ ℤ Z₀).trans
    (LinearEquiv.piCongrLeft' ℤ (fun _ ↦ (Z₀ ⟶ Z₀)) zerothHomotopyBoolEquiv.symm)).trans
    (LinearEquiv.piCongrRight fun _ ↦
      homUliftIntEquivSelf.{0}.trans (ULift.moduleEquiv (R := ℤ) (M := ℤ)))

private lemma cohomologyZeroBoolEquiv_apply
    (α : (TopCat.of Bool).singularCohomology Z₀ ℤ Z₀ 0) (b : Bool) :
    cohomologyZeroBoolEquiv α b =
      (((TopCat.of Bool).singularCohomology₀Eval Z₀ ℤ Z₀ b α) (ULift.up 1)).down := by
  have hb : zerothHomotopyBoolEquiv (b : TopCat.of Bool) =
      ZerothHomotopy.mk (b : TopCat.of Bool) := rfl
  simp only [cohomologyZeroBoolEquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
    LinearEquiv.piCongrLeft'_apply, Equiv.symm_symm]
  have hmk := (TopCat.of Bool).singularCohomology₀Equiv_apply_mk Z₀ ℤ Z₀ α b
  have hev := (TopCat.of Bool).singularCohomology₀Eval_apply Z₀ ℤ Z₀ b α
  rw [hb, hmk, ← hev]; rfl

private lemma cohomologyZeroBoolEquiv_endo
    (α : (TopCat.of Bool).singularCohomology Z₀ ℤ Z₀ 0) (b : Bool) :
    cohomologyZeroBoolEquiv (cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 α) b =
      cohomologyZeroBoolEquiv α b - cohomologyZeroBoolEquiv α (!b) := by
  have hsub : cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 α =
      α - TopCat.singularCohomologyMap (R := Z₀) (k := ℤ) (M := Z₀)
        (TopCat.ofHom (boolSwap : C(Bool, Bool))) 0 α := rfl
  rw [hsub, map_sub, Pi.sub_apply, cohomologyZeroBoolEquiv_apply, cohomologyZeroBoolEquiv_apply,
    cohomologyZeroBoolEquiv_apply]; congr 1
  have hcomp : (TopCat.of Bool).singularCohomology₀Eval Z₀ ℤ Z₀ b
      (TopCat.singularCohomologyMap (TopCat.ofHom (boolSwap : C(Bool, Bool))) 0 α) =
    (TopCat.of Bool).singularCohomology₀Eval Z₀ ℤ Z₀ (!b) α := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_comp_singularCohomology₀Eval
        (R := Z₀) (k := ℤ) (M := Z₀) (TopCat.ofHom (boolSwap : C(Bool, Bool))) b) α
  exact congrArg (fun g : Z₀ ⟶ Z₀ ↦ (g (ULift.up 1)).down) hcomp

private lemma isZero_singularCohomology_bool_succ (q : ℕ) :
    IsZero ((TopCat.of Bool).singularCohomology Z₀ ℤ Z₀ (q + 1)) := by
  let X : Bool → TopCat.{0} := fun _ ↦ TopCat.of PUnit.{1}
  have hlim := TauCeti.isLimitFanSingularCohomology X (ModuleCat.{0} ℤ) Z₀ ℤ Z₀ (q + 1)
  have hzero_sigma : IsZero ((TopCat.of (Σ b, X b)).singularCohomology Z₀ ℤ Z₀ (q + 1)) := by
    rw [IsZero.iff_id_eq_zero]
    exact Fan.IsLimit.hom_ext hlim _ _ fun b ↦
      (TauCeti.isZero_singularCohomology_of_contractibleSpace Z₀ ℤ Z₀ (X b)
        q.succ_ne_zero).eq_of_tgt _ _
  let e : (Σ b : Bool, X b) ≃ₜ Bool :=
    { toEquiv := { toFun := fun p ↦ p.1, invFun := fun b ↦ ⟨b, PUnit.unit⟩,
                   left_inv := fun ⟨_, ⟨⟩⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact hzero_sigma.of_iso
    ((TauCeti.singularCohomologyFunctor Z₀ ℤ Z₀ (q + 1)).mapIso (TopCat.isoOfHomeo e).op)

/-- The mapping torus `M_{boolSwap}` has `H^0(M_{boolSwap}; ℤ) ≅ ℤ`. -/
theorem singularCohomology_zero_mappingTorus_boolSwap :
    Nonempty ((TopCat.of (MappingTorus boolSwap)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 0 ≅
      ModuleCat.of ℤ (ULift.{0} ℤ)) := by
  have hex := (ShortComplex.moduleCat_exact_iff _).mp (cohomologicalWang_exact₂ boolSwap Z₀ ℤ Z₀ 0)
  have hinj : Function.Injective (cohomologicalWangIncl boolSwap Z₀ ℤ Z₀ 0).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  let f : (TopCat.of (MappingTorus boolSwap)).singularCohomology Z₀ ℤ Z₀ 0 →ₗ[ℤ] ℤ :=
    (LinearMap.proj (R := ℤ) (false : Bool)).comp
      (cohomologyZeroBoolEquiv.toLinearMap.comp (cohomologicalWangIncl boolSwap Z₀ ℤ Z₀ 0).hom)
  have hbij : Function.Bijective f := by
    refine ⟨fun x y hxy ↦ hinj (cohomologyZeroBoolEquiv.injective ?_), fun m ↦ ?_⟩
    · let ix := cohomologicalWangIncl boolSwap Z₀ ℤ Z₀ 0 x
      let iy := cohomologicalWangIncl boolSwap Z₀ ℤ Z₀ 0 y
      have hxt := cohomologyZeroBoolEquiv_endo ix true
      have hyt := cohomologyZeroBoolEquiv_endo iy true
      have hx0 : cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 ix = 0 :=
        ConcreteCategory.congr_hom (cohomologicalWangIncl_comp_endo boolSwap Z₀ ℤ Z₀ 0) x
      have hy0 : cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 iy = 0 :=
        ConcreteCategory.congr_hom (cohomologicalWangIncl_comp_endo boolSwap Z₀ ℤ Z₀ 0) y
      rw [hx0, map_zero] at hxt; rw [hy0, map_zero] at hyt
      have hxt' : 0 = cohomologyZeroBoolEquiv ix true - cohomologyZeroBoolEquiv ix false := hxt
      have hyt' : 0 = cohomologyZeroBoolEquiv iy true - cohomologyZeroBoolEquiv iy false := hyt
      have hxy' : cohomologyZeroBoolEquiv ix false = cohomologyZeroBoolEquiv iy false := hxy
      ext b; cases b <;> [exact hxy'; linarith]
    · let α := cohomologyZeroBoolEquiv.symm (fun _ ↦ m)
      obtain ⟨x, hx⟩ := hex α (cohomologyZeroBoolEquiv.injective (funext fun b ↦ by
        simpa [α] using cohomologyZeroBoolEquiv_endo α b))
      exact ⟨x, by
        change cohomologyZeroBoolEquiv (cohomologicalWangIncl boolSwap Z₀ ℤ Z₀ 0 x) false = m
        rw [hx]; simp [α]⟩
  exact ⟨((LinearEquiv.ofBijective f hbij).trans
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm).toModuleIso⟩

/-- The mapping torus `M_{boolSwap}` has `H^1(M_{boolSwap}; ℤ) ≅ ℤ`. -/
theorem singularCohomology_one_mappingTorus_boolSwap :
    Nonempty ((TopCat.of (MappingTorus boolSwap)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 ≅
      ModuleCat.of ℤ (ULift.{0} ℤ)) := by
  have hepi_δ0 : Epi (cohomologicalWangδ boolSwap Z₀ ℤ Z₀ 0) :=
    (cohomologicalWang_exact₁ boolSwap Z₀ ℤ Z₀ 0).epi_f
      ((isZero_singularCohomology_bool_succ 0).eq_of_tgt _ _)
  have hsurj_δ0 := (ModuleCat.epi_iff_surjective _).mp hepi_δ0
  have hex3 := (ShortComplex.moduleCat_exact_iff _).mp (cohomologicalWang_exact₃ boolSwap Z₀ ℤ Z₀ 0)
  let sumLin : (Bool → ℤ) →ₗ[ℤ] ℤ :=
    { toFun f := f false + f true, map_add' _ _ := by dsimp; ring, map_smul' _ _ := by dsimp; ring }
  let S := sumLin.comp cohomologyZeroBoolEquiv.toLinearMap
  have hS_surj : Function.Surjective S := fun m ↦
    ⟨cohomologyZeroBoolEquiv.symm (fun b ↦ if b then 0 else m), by simp [S, sumLin]⟩
  have hker_eq : LinearMap.ker S = LinearMap.ker (cohomologicalWangδ boolSwap Z₀ ℤ Z₀ 0).hom := by
    ext α; simp only [LinearMap.mem_ker]; refine ⟨fun hS0 ↦ ?_, fun hδ0 ↦ ?_⟩
    · let c := cohomologyZeroBoolEquiv α false
      have htrue : cohomologyZeroBoolEquiv α true = -c := by
        have : c + cohomologyZeroBoolEquiv α true = 0 := hS0; omega
      let β := cohomologyZeroBoolEquiv.symm (fun b ↦ if b then 0 else c)
      have hβα : cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 β = α :=
        cohomologyZeroBoolEquiv.injective (funext fun b ↦ by
          have hb := cohomologyZeroBoolEquiv_endo β b
          cases b <;> [simpa [β, c] using hb; simpa [β, htrue] using hb])
      exact hβα ▸ ConcreteCategory.congr_hom (cohomologicalWangEndo_comp_δ boolSwap Z₀ ℤ Z₀ 0) β
    · obtain ⟨β, rfl⟩ := hex3 α hδ0
      have hf := cohomologyZeroBoolEquiv_endo β false
      have ht := cohomologyZeroBoolEquiv_endo β true
      simp only [Bool.not_false, Bool.not_true] at hf ht
      change cohomologyZeroBoolEquiv (cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 β) false +
        cohomologyZeroBoolEquiv (cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 β) true = 0
      omega
  let eQuot := ((cohomologicalWangδ boolSwap Z₀ ℤ Z₀ 0).hom.quotKerEquivOfSurjective
    hsurj_δ0).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker_eq.symm).trans (S.quotKerEquivOfSurjective hS_surj))
  exact ⟨(eQuot.trans (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm).toModuleIso⟩

/-- `M_{boolSwap}` has vanishing singular cohomology `H^k(M_{boolSwap}; ℤ) = 0` for `k ≥ 2`. -/
theorem isZero_singularCohomology_mappingTorus_boolSwap_of_ge_two {k : ℕ} (hk : 2 ≤ k) :
    IsZero ((TopCat.of (MappingTorus boolSwap)).singularCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  have hincl0 : cohomologicalWangIncl boolSwap Z₀ ℤ Z₀ (m + 2) = 0 :=
    (isZero_singularCohomology_bool_succ (m + 1)).eq_of_tgt _ _
  have : Mono (cohomologicalWangIncl boolSwap Z₀ ℤ Z₀ (m + 2)) :=
    (cohomologicalWang_exact₁ boolSwap Z₀ ℤ Z₀ (m + 1)).mono_g
      ((isZero_singularCohomology_bool_succ m).eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (cohomologicalWangIncl boolSwap Z₀ ℤ Z₀ (m + 2)),
    Category.id_comp, zero_comp, hincl0]

/-- **Sharpness of path-connectedness**: `𝟙 - boolSwap^*` on `H̃^0(Bool; ℤ)` is not invertible. -/
theorem not_isIso_id_sub_reducedSingularCohomologyMap_boolSwap_zero :
    let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
    ¬ IsIso (𝟙 ((TopCat.of Bool).reducedSingularCohomology Z ℤ Z 0) -
      TopCat.reducedSingularCohomologyMap (R := Z) (k := ℤ) (M := Z)
        (TopCat.ofHom (boolSwap : C(Bool, Bool))) 0) := by
  intro _ hiso
  let diffStep : (Bool → ℤ) →ₗ[ℤ] ℤ :=
    { toFun f := f true - f false, map_add' _ _ := by dsimp; ring, map_smul' _ _ := by dsimp; ring }
  let diffHom : (TopCat.of Bool).singularCohomology Z₀ ℤ Z₀ 0 ⟶ Z₀ := ModuleCat.ofHom
    ((ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toLinearMap.comp
      (diffStep.comp cohomologyZeroBoolEquiv.toLinearMap))
  have hη_zero : (TopCat.of Bool).singularCohomology₀η Z₀ ℤ Z₀ ≫ diffHom = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun e ↦ ULift.ext ?_)
    have ht : (TopCat.of Bool).singularCohomology₀Eval Z₀ ℤ Z₀ true
        ((TopCat.of Bool).singularCohomology₀η Z₀ ℤ Z₀ e) = e := ConcreteCategory.congr_hom
      ((TopCat.of Bool).singularCohomology₀η_comp_singularCohomology₀Eval Z₀ ℤ Z₀ true) e
    have hf : (TopCat.of Bool).singularCohomology₀Eval Z₀ ℤ Z₀ false
        ((TopCat.of Bool).singularCohomology₀η Z₀ ℤ Z₀ e) = e := ConcreteCategory.congr_hom
      ((TopCat.of Bool).singularCohomology₀η_comp_singularCohomology₀Eval Z₀ ℤ Z₀ false) e
    change cohomologyZeroBoolEquiv ((TopCat.of Bool).singularCohomology₀η Z₀ ℤ Z₀ e) true -
      cohomologyZeroBoolEquiv ((TopCat.of Bool).singularCohomology₀η Z₀ ℤ Z₀ e) false = 0
    rw [cohomologyZeroBoolEquiv_apply, cohomologyZeroBoolEquiv_apply, ht, hf, sub_self]
  let diffRed : (TopCat.of Bool).reducedSingularCohomology Z₀ ℤ Z₀ 0 ⟶ Z₀ :=
    cokernel.desc ((TopCat.of Bool).singularCohomology₀η Z₀ ℤ Z₀) diffHom hη_zero
  have hπ_diffRed : (TopCat.of Bool).reducedSingularCohomologyπ Z₀ ℤ Z₀ 0 ≫ diffRed = diffHom :=
    cokernel.π_desc _ _ _
  let T : (TopCat.of Bool).reducedSingularCohomology Z₀ ℤ Z₀ 0 ⟶
      (TopCat.of Bool).reducedSingularCohomology Z₀ ℤ Z₀ 0 :=
    𝟙 _ - TopCat.reducedSingularCohomologyMap (R := Z₀) (k := ℤ) (M := Z₀)
      (TopCat.ofHom (boolSwap : C(Bool, Bool))) 0
  have hT_two : T ≫ diffRed = (2 : ℤ) • diffRed := by
    rw [← cancel_epi ((TopCat.of Bool).reducedSingularCohomologyπ Z₀ ℤ Z₀ 0)]
    have hnat : (TopCat.of Bool).reducedSingularCohomologyπ Z₀ ℤ Z₀ 0 ≫ T =
        cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 ≫
          (TopCat.of Bool).reducedSingularCohomologyπ Z₀ ℤ Z₀ 0 := by
      simp [T, cohomologicalWangEndo_def, Preadditive.comp_sub, Preadditive.sub_comp,
        TopCat.reducedSingularCohomologyπ_naturality]
    rw [← Category.assoc, hnat, Category.assoc, hπ_diffRed, Linear.comp_smul, hπ_diffRed]
    refine ModuleCat.hom_ext (LinearMap.ext fun α ↦ ULift.ext ?_)
    have ht := cohomologyZeroBoolEquiv_endo α true; have hf := cohomologyZeroBoolEquiv_endo α false
    simp only [Bool.not_true, Bool.not_false] at ht hf
    change cohomologyZeroBoolEquiv (cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 α) true -
      cohomologyZeroBoolEquiv (cohomologicalWangEndo boolSwap Z₀ ℤ Z₀ 0 α) false =
      2 * (cohomologyZeroBoolEquiv α true - cohomologyZeroBoolEquiv α false)
    omega
  let α₁ := cohomologyZeroBoolEquiv.symm (fun b ↦ if b then 1 else 0)
  obtain ⟨β, hβ⟩ := ((ModuleCat.epi_iff_surjective T).mp (inferInstanceAs (Epi T)))
    ((TopCat.of Bool).reducedSingularCohomologyπ Z₀ ℤ Z₀ 0 α₁)
  have h1 : (diffRed ((TopCat.of Bool).reducedSingularCohomologyπ Z₀ ℤ Z₀ 0 α₁)).down = 1 := by
    have heq : diffRed ((TopCat.of Bool).reducedSingularCohomologyπ Z₀ ℤ Z₀ 0 α₁) = diffHom α₁ :=
      ConcreteCategory.congr_hom hπ_diffRed α₁
    rw [heq]; change cohomologyZeroBoolEquiv α₁ true - cohomologyZeroBoolEquiv α₁ false = 1
    simp [α₁]
  have h2 := congrArg ULift.down (ConcreteCategory.congr_hom hT_two β)
  change (diffRed (T β)).down = 2 * (diffRed β).down at h2
  rw [hβ] at h2; omega

end BoolSwapCounterexample

end PaperLib.MappingTorus
