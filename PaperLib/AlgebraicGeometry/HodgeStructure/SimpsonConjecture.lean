/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.ComplexAnalyticSpace
public import PaperLib.AlgebraicGeometry.HodgeStructure.PeriodDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.AlgebraicGeometry.Analytification.HolomorphicRigidity
import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraic Analytic Loci, Bi-Algebraicity, and Integral Polarized Monodromy

This module develops the analytic-versus-algebraic locus comparison API over `Spec ℂ`, integral
polarized variation of Hodge structure monodromy isotriviality via period domains, bi-algebraic
analytic loci over a complex base scheme with topological finiteness consequences, and
unconditional base cases alongside a transcendental exponential-graph counterexample under standard
Lean axioms.

## Main declarations

* `PaperLib.AlgebraicGeometry.IsComplexAnalyticComparison`: complex-analytic comparison structure
  combining Grothendieck's universal analytification property over complex analytic spaces with the
  topological comparison homeomorphism `X_an.carrier ≃ₜ X.Analytification ℂ`.
* `PaperLib.AlgebraicGeometry.IsAlgebraicAnalyticMorphism`,
  `PaperLib.AlgebraicGeometry.IsAlgebraicAnalyticLocus`: criteria asserting that a holomorphic
  morphism or analytic subspace `Z ⟶ M_an` over a universal complex analytification is induced by a
  finite-type `ℂ`-scheme `N` (via an immersion `N ⟶ M` over `Spec ℂ`) under an isomorphism
  `Z ≅ N_an`.
* `PaperLib.AlgebraicGeometry.IsAlgebraicAnalyticLocus.exists_noetherian_topology`: Zariski
  Noetherianity, compactness, finiteness of Zariski irreducible and connected components,
  finiteness of connected components of `closedPoints N`, and topological identification of any
  algebraic analytic locus.
* `PaperLib.AlgebraicGeometry.HodgeStructure.IsIntegralPolarizedMonodromy`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.IsIsotrivialPVHSRepresentation`,
  `PaperLib.AlgebraicGeometry.HodgeStructure.IsIsotrivialPVHSRepresentation.finite_range`,
  and `stdWeightOneShearMonoidHom_isIntegralPolarizedMonodromy_not_isIsotrivial` (under
  `PaperLib.AlgebraicGeometry.HodgeStructure`):
  integral polarized monodromy representations, period-point isotriviality yielding finite monodromy
  image via `PeriodDomain.Point.finite_stabilizer`, and symplectic shear separation on
  `StandardWeightOne (Fin 1)`.
* `PaperLib.AlgebraicGeometry.IsBialgebraicAnalyticLocus`: simultaneous algebraicity of a complex
  analytic space `Z` embedded over `S_an` into two complex analytic models `M₁_an` and `M₂_an`
  along a single finite-type `ℂ`-scheme `N` over `S`, with component-finiteness and compactness
  consequences, unconditional base cases (`Spec PUnit`, `Spec ℂ`, `Spec (ℂ × ℂ)`), and the
  negative exponential-graph theorem `not_isAlgebraicAnalyticLocus_expGraph` /
  `not_isBialgebraicAnalyticLocus_expGraph`.

## References

* C. Simpson, *Higgs bundles and local systems*, Publ. Math. IHÉS **75** (1992), 5–95.
  DOI: `10.1007/bf02699491`.
* C. Simpson, *Moduli of representations of the fundamental group of a smooth projective
  variety I*, Publ. Math. IHÉS **79** (1994), 47–129. DOI: `10.1007/bf02698887`.
* C. Simpson, *The Hodge filtration on nonabelian cohomology*, Proc. Sympos. Pure Math. **62**,
  Part 2 (1997), 217–281. DOI: `10.1090/pspum/062.2/1492538`.
* P. Griffiths, *Periods of integrals on algebraic manifolds, III*, Publ. Math. IHÉS **38** (1970),
  125–180. DOI: `10.1007/bf02684654`.
* J. A. Carlson, S. J. Müller-Stach, and C. A. M. Peters, *Period Mappings and Period Domains*,
  2nd ed., Cambridge University Press, 2017. DOI: `10.1017/9781316995846`.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge University Press, 2002.
  DOI: `10.1017/cbo9780511615344`.
* A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Math.
  **224**, Springer, 1971, Exposé XII. DOI: `10.1007/bfb0058656`.
-/

public section

open CategoryTheory Opposite TopologicalSpace Topology
open scoped ContDiff Manifold

namespace PaperLib

open _root_.AlgebraicGeometry

namespace AlgebraicGeometry

/-! ### 1. Complex Analytic Comparison and Algebraic-Locus Criteria -/

section AlgebraicLocusAPI

/-- Minimal complex-analytic comparison data for a `ℂ`-scheme `X`: `(X_an, ι_X)` is a
`ComplexAnalyticSpace` satisfying both Grothendieck's universal analytification property over all
complex analytic spaces and the topological comparison homeomorphism
`X_an.carrier ≃ₜ X.Analytification ℂ` compatible with `ι_X.base`. -/
structure IsComplexAnalyticComparison (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (X_an : ComplexAnalyticSpace) (ι_X : X_an.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace) :
    Prop where
  /-- Universal factorization property over all complex analytic spaces over `Spec ℂ`. -/
  toIsUniversal : ComplexAnalyticSpace.IsUniversalAnalytification X X_an ι_X
  /-- Compatibility of `X_an.carrier` with the topological analytification `X.Analytification ℂ`. -/
  topComparison :
    Nonempty { e : X_an.carrier ≃ₜ X.Analytification ℂ // ∀ z : X_an, ι_X.base z = (e z).toScheme }

/-- Equivalence characterization for `IsComplexAnalyticComparison`. -/
theorem isComplexAnalyticComparison_iff (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    (X_an : ComplexAnalyticSpace) (ι_X : X_an.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace) :
    IsComplexAnalyticComparison X X_an ι_X ↔
      ComplexAnalyticSpace.IsUniversalAnalytification X X_an ι_X ∧
        Nonempty { e : X_an.carrier ≃ₜ X.Analytification ℂ //
          ∀ z : X_an, ι_X.base z = (e z).toScheme } :=
  ⟨fun h ↦ ⟨h.toIsUniversal, h.topComparison⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Any full analytic-space analytification (`IsAnalyticSpaceAnalytification`) supplies
`IsComplexAnalyticComparison`. -/
theorem ComplexAnalyticSpace.IsAnalyticSpaceAnalytification.toIsComplexAnalyticComparison
    {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {X_an : ComplexAnalyticSpace} {ι_X : X_an.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    (h : ComplexAnalyticSpace.IsAnalyticSpaceAnalytification X X_an ι_X) :
    IsComplexAnalyticComparison X X_an ι_X :=
  ⟨h.toIsUniversal, h.toIsComplexAnalytification.topComparison⟩

/-- A holomorphic morphism `f_an : X_an ⟶ Y_an` between complex analytic comparisons `(X_an, ι_X)`
and `(Y_an, ι_Y)` of complex schemes `X` and `Y` is **algebraic over `Spec ℂ`** if it is induced
by a `Spec ℂ`-scheme morphism `f : X ⟶ Y` satisfying `f_an.toLRSHom ≫ ι_Y = ι_X ≫ f.toLRSHom`. -/
def IsAlgebraicAnalyticMorphism
    (X Y : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (X_an Y_an : ComplexAnalyticSpace)
    (ι_X : X_an.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace)
    (ι_Y : Y_an.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace)
    (_ : IsComplexAnalyticComparison X X_an ι_X)
    (_ : IsComplexAnalyticComparison Y Y_an ι_Y)
    (f_an : X_an ⟶ Y_an) : Prop :=
  ∃ f : X ⟶ Y, f.IsOver (Spec (.of ℂ)) ∧ f_an.toLRSHom ≫ ι_Y = ι_X ≫ f.toLRSHom

/-- Characterization equivalence for `IsAlgebraicAnalyticMorphism`. -/
theorem isAlgebraicAnalyticMorphism_iff
    (X Y : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (X_an Y_an : ComplexAnalyticSpace)
    (ι_X : X_an.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace)
    (ι_Y : Y_an.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace)
    (hX : IsComplexAnalyticComparison X X_an ι_X)
    (hY : IsComplexAnalyticComparison Y Y_an ι_Y)
    (f_an : X_an ⟶ Y_an) :
    IsAlgebraicAnalyticMorphism X Y X_an Y_an ι_X ι_Y hX hY f_an ↔
      ∃ f : X ⟶ Y, f.IsOver (Spec (.of ℂ)) ∧ f_an.toLRSHom ≫ ι_Y = ι_X ≫ f.toLRSHom :=
  Iff.rfl

/-- Characterization of `IsAlgebraicAnalyticMorphism` via Grothendieck's analytification functor
`ComplexAnalyticSpace.analytifyHom`. -/
theorem isAlgebraicAnalyticMorphism_iff_eq_analytifyHom
    (X Y : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    (X_an Y_an : ComplexAnalyticSpace)
    (ι_X : X_an.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace)
    (ι_Y : Y_an.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace)
    (hX : IsComplexAnalyticComparison X X_an ι_X)
    (hY : IsComplexAnalyticComparison Y Y_an ι_Y)
    (f_an : X_an ⟶ Y_an) :
    IsAlgebraicAnalyticMorphism X Y X_an Y_an ι_X ι_Y hX hY f_an ↔
      ∃ (f : X ⟶ Y) (_ : f.IsOver (Spec (.of ℂ))),
        f_an = ComplexAnalyticSpace.analytifyHom hX.toIsUniversal hY.toIsUniversal f := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hfO, hcomm⟩
    refine ⟨f, hfO, hY.toIsUniversal.hom_ext ?_⟩
    rw [hcomm, ComplexAnalyticSpace.analytifyHom_comp_ι]
  · rintro ⟨f, hfO, rfl⟩
    exact ⟨f, hfO, ComplexAnalyticSpace.analytifyHom_comp_ι hX.toIsUniversal hY.toIsUniversal f⟩

/-- The identity morphism on a complex analytic comparison space is algebraic. -/
@[simp]
theorem isAlgebraicAnalyticMorphism_id
    (X : Scheme.{0}) [Scheme.Over X (Spec (.of ℂ))]
    (X_an : ComplexAnalyticSpace)
    (ι_X : X_an.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace)
    (hX : IsComplexAnalyticComparison X X_an ι_X) :
    IsAlgebraicAnalyticMorphism X X X_an X_an ι_X ι_X hX hX (𝟙 X_an) :=
  ⟨𝟙 X, inferInstance, by
    rw [show (𝟙 X : X ⟶ X).toLRSHom = 𝟙 X.toLocallyRingedSpace from
      Scheme.forgetToLocallyRingedSpace.map_id X]
    simp [ComplexAnalyticSpace.id_toLRSHom]⟩

/-- Algebraic analytic morphisms are closed under composition. -/
theorem IsAlgebraicAnalyticMorphism.comp
    {X Y Z : Scheme.{0}} [Scheme.Over X (Spec (.of ℂ))] [Scheme.Over Y (Spec (.of ℂ))]
    [Scheme.Over Z (Spec (.of ℂ))] {X_an Y_an Z_an : ComplexAnalyticSpace}
    {ι_X : X_an.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace}
    {ι_Y : Y_an.toLocallyRingedSpace ⟶ Y.toLocallyRingedSpace}
    {ι_Z : Z_an.toLocallyRingedSpace ⟶ Z.toLocallyRingedSpace}
    {hX : IsComplexAnalyticComparison X X_an ι_X}
    {hY : IsComplexAnalyticComparison Y Y_an ι_Y}
    {hZ : IsComplexAnalyticComparison Z Z_an ι_Z}
    {f_an : X_an ⟶ Y_an} {g_an : Y_an ⟶ Z_an}
    (hf : IsAlgebraicAnalyticMorphism X Y X_an Y_an ι_X ι_Y hX hY f_an)
    (hg : IsAlgebraicAnalyticMorphism Y Z Y_an Z_an ι_Y ι_Z hY hZ g_an) :
    IsAlgebraicAnalyticMorphism X Z X_an Z_an ι_X ι_Z hX hZ (f_an ≫ g_an) := by
  obtain ⟨f, hfO, hf_eq⟩ := hf
  obtain ⟨g, hgO, hg_eq⟩ := hg
  refine ⟨f ≫ g, inferInstance, ?_⟩
  rw [ComplexAnalyticSpace.comp_toLRSHom, Category.assoc, hg_eq, reassoc_of% hf_eq,
    Scheme.Hom.comp_toLRSHom]

/-- A locally ringed space `Z` with an analytic morphism `i : Z ⟶ M_an.toLocallyRingedSpace` into
a complex analytic comparison `(M_an, ι_M)` of a complex scheme `M` is an **algebraic analytic
locus** if there exist a finite-type `ℂ`-scheme `N`, an immersion `g : N ⟶ M` over `Spec ℂ`, a
complex analytic comparison `(N_an, ι_N)` of `N`, and an isomorphism
`e : Z ≅ N_an.toLocallyRingedSpace` identifying `i ≫ ι_M` with `e.hom ≫ ι_N ≫ g.toLRSHom`. -/
def IsAlgebraicAnalyticLocus
    (M : Scheme.{0}) [M.Over (Spec (.of ℂ))]
    (M_an : ComplexAnalyticSpace) (ι_M : M_an.toLocallyRingedSpace ⟶ M.toLocallyRingedSpace)
    (_ : IsComplexAnalyticComparison M M_an ι_M)
    (Z : LocallyRingedSpace.{0}) (i : Z ⟶ M_an.toLocallyRingedSpace) : Prop :=
  ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
    (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
    (g : N ⟶ M) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g)
    (N_an : ComplexAnalyticSpace) (ι_N : N_an.toLocallyRingedSpace ⟶ N.toLocallyRingedSpace)
    (_ : IsComplexAnalyticComparison N N_an ι_N)
    (e : Z ≅ N_an.toLocallyRingedSpace), e.hom ≫ ι_N ≫ g.toLRSHom = i ≫ ι_M

/-- Characterization equivalence for `IsAlgebraicAnalyticLocus`. -/
theorem isAlgebraicAnalyticLocus_iff
    (M : Scheme.{0}) [M.Over (Spec (.of ℂ))]
    (M_an : ComplexAnalyticSpace) (ι_M : M_an.toLocallyRingedSpace ⟶ M.toLocallyRingedSpace)
    (hM : IsComplexAnalyticComparison M M_an ι_M)
    (Z : LocallyRingedSpace.{0}) (i : Z ⟶ M_an.toLocallyRingedSpace) :
    IsAlgebraicAnalyticLocus M M_an ι_M hM Z i ↔
      ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
        (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
        (g : N ⟶ M) (_ : g.IsOver (Spec (.of ℂ))) (_ : IsImmersion g)
        (N_an : ComplexAnalyticSpace) (ι_N : N_an.toLocallyRingedSpace ⟶ N.toLocallyRingedSpace)
        (_ : IsComplexAnalyticComparison N N_an ι_N)
        (e : Z ≅ N_an.toLocallyRingedSpace), e.hom ≫ ι_N ≫ g.toLRSHom = i ≫ ι_M :=
  Iff.rfl

/-- Precomposing an analytic map with an isomorphism of locally ringed spaces preserves
`IsAlgebraicAnalyticLocus`. -/
theorem isAlgebraicAnalyticLocus_iso_comp_iff
    {M : Scheme.{0}} [M.Over (Spec (.of ℂ))]
    {M_an : ComplexAnalyticSpace} {ι_M : M_an.toLocallyRingedSpace ⟶ M.toLocallyRingedSpace}
    {hM : IsComplexAnalyticComparison M M_an ι_M}
    {Z Z' : LocallyRingedSpace.{0}} (φ : Z' ≅ Z) (i : Z ⟶ M_an.toLocallyRingedSpace) :
    IsAlgebraicAnalyticLocus M M_an ι_M hM Z' (φ.hom ≫ i) ↔
      IsAlgebraicAnalyticLocus M M_an ι_M hM Z i := by
  refine ⟨?_, ?_⟩
  · rintro ⟨N, hO, hLFT, hQC, g, hgO, hgI, N_an, ι_N, hN, e, he⟩
    refine ⟨N, hO, hLFT, hQC, g, hgO, hgI, N_an, ι_N, hN, φ.symm ≪≫ e, ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at he ⊢
    rw [he, ← Category.assoc, φ.inv_hom_id, Category.id_comp]
  · rintro ⟨N, hO, hLFT, hQC, g, hgO, hgI, N_an, ι_N, hN, e, he⟩
    refine ⟨N, hO, hLFT, hQC, g, hgO, hgI, N_an, ι_N, hN, φ ≪≫ e, ?_⟩
    simp only [Iso.trans_hom, Category.assoc, he]

/-- Any finite-type `ℂ`-scheme equipped with a complex analytic comparison `(M_an, ι_M)` is an
algebraic analytic locus inside itself via `𝟙 M_an.toLocallyRingedSpace`. -/
theorem isAlgebraicAnalyticLocus_self
    (M : Scheme.{0}) [M.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (M ↘ Spec (.of ℂ))] [QuasiCompact (M ↘ Spec (.of ℂ))]
    (M_an : ComplexAnalyticSpace) (ι_M : M_an.toLocallyRingedSpace ⟶ M.toLocallyRingedSpace)
    (hM : IsComplexAnalyticComparison M M_an ι_M) :
    IsAlgebraicAnalyticLocus M M_an ι_M hM M_an.toLocallyRingedSpace
      (𝟙 M_an.toLocallyRingedSpace) :=
  ⟨M, inferInstance, inferInstance, inferInstance, 𝟙 M, inferInstance, inferInstance,
    M_an, ι_M, hM, Iso.refl _, by
      rw [show (𝟙 M : M ⟶ M).toLRSHom = 𝟙 M.toLocallyRingedSpace from
        Scheme.forgetToLocallyRingedSpace.map_id M]
      simp⟩

/-- Composition of an algebraic analytic locus with a scheme immersion preserves
`IsAlgebraicAnalyticLocus`. -/
theorem IsAlgebraicAnalyticLocus.comp_immersion
    {M M' : Scheme.{0}} [Scheme.Over M (Spec (.of ℂ))] [Scheme.Over M' (Spec (.of ℂ))]
    {M_an M'_an : ComplexAnalyticSpace}
    {ι_M : M_an.toLocallyRingedSpace ⟶ M.toLocallyRingedSpace}
    {ι_M' : M'_an.toLocallyRingedSpace ⟶ M'.toLocallyRingedSpace}
    {hM : IsComplexAnalyticComparison M M_an ι_M}
    {hM' : IsComplexAnalyticComparison M' M'_an ι_M'}
    {Z : LocallyRingedSpace.{0}} {i : Z ⟶ M_an.toLocallyRingedSpace}
    (hZ : IsAlgebraicAnalyticLocus M M_an ι_M hM Z i)
    (k : M ⟶ M') [Scheme.Hom.IsOver k (Spec (.of ℂ))] [IsImmersion k]
    (i' : Z ⟶ M'_an.toLocallyRingedSpace) (hi' : i' ≫ ι_M' = i ≫ ι_M ≫ k.toLRSHom) :
    IsAlgebraicAnalyticLocus M' M'_an ι_M' hM' Z i' := by
  obtain ⟨N, hO, hLFT, hQC, g, hgO, hgI, N_an, ι_N, hN, e, he⟩ := hZ
  refine ⟨N, hO, hLFT, hQC, g ≫ k, inferInstance, inferInstance, N_an, ι_N, hN, e, ?_⟩
  have he' := congrArg (· ≫ k.toLRSHom) he
  simp only [Category.assoc] at he' ⊢
  rw [Scheme.Hom.comp_toLRSHom, he', hi']

private lemma finite_connectedComponents_of_noetherianSpace (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] : Finite (ConnectedComponents X) := by
  have hfin : (Set.range (irreducibleComponent : X → Set X)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset <| by
      rintro _ ⟨x, rfl⟩
      exact irreducibleComponent_mem_irreducibleComponents x
  have : Finite (Set.range (irreducibleComponent : X → Set X)) := hfin.to_subtype
  let f : Set.range (irreducibleComponent : X → Set X) → ConnectedComponents X := fun Z ↦
    ConnectedComponents.mk Z.2.choose
  refine Finite.of_surjective f fun c ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let Z : Set.range (irreducibleComponent : X → Set X) := ⟨irreducibleComponent x, x, rfl⟩
  refine ⟨Z, ConnectedComponents.coe_eq_coe.mpr ?_⟩
  have hx : Z.2.choose ∈ irreducibleComponent Z.2.choose := mem_irreducibleComponent
  rw [Z.2.choose_spec] at hx
  exact (connectedComponent_eq (irreducibleComponent_subset_connectedComponent hx)).symm

/-- Every algebraic analytic locus `Z` is realized by a Noetherian scheme `N` of finite type over
`Spec ℂ`, giving Zariski compactness, Noetherianity, finiteness of Zariski irreducible and
connected components, finiteness of connected components of `closedPoints N`, and a homeomorphism
between `Z.carrier` and `N.Analytification ℂ`. -/
theorem IsAlgebraicAnalyticLocus.exists_noetherian_topology
    {M : Scheme.{0}} [M.Over (Spec (.of ℂ))]
    {M_an : ComplexAnalyticSpace} {ι_M : M_an.toLocallyRingedSpace ⟶ M.toLocallyRingedSpace}
    {hM : IsComplexAnalyticComparison M M_an ι_M}
    {Z : LocallyRingedSpace.{0}} {i : Z ⟶ M_an.toLocallyRingedSpace}
    (hZ : IsAlgebraicAnalyticLocus M M_an ι_M hM Z i) :
    ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ))),
      IsNoetherian N ∧ CompactSpace N ∧ TopologicalSpace.NoetherianSpace N ∧
      (irreducibleComponents N).Finite ∧ Finite (ConnectedComponents N) ∧
      Finite (ConnectedComponents (closedPoints N)) ∧
      Nonempty (Z.carrier ≃ₜ N.Analytification ℂ) ∧
      Nonempty (Z.carrier ≃ closedPoints N) := by
  obtain ⟨N, hO, hLFT, hQC, _, _, _, N_an, ι_N, hN, e, _⟩ := hZ
  have : IsNoetherian (Spec (.of ℂ)) := inferInstance
  have hLocNoeth : IsLocallyNoetherian N :=
    LocallyOfFiniteType.isLocallyNoetherian (N ↘ Spec (.of ℂ))
  have hComp : CompactSpace N :=
    QuasiCompact.compactSpace_of_compactSpace (N ↘ Spec (.of ℂ))
  have hNoeth : IsNoetherian N :=
    { toIsLocallyNoetherian := hLocNoeth
      toCompactSpace := hComp }
  have hNoethSp : TopologicalSpace.NoetherianSpace N := inferInstance
  have hNoethClosed : TopologicalSpace.NoetherianSpace (closedPoints N) :=
    TopologicalSpace.NoetherianSpace.set (closedPoints N)
  obtain ⟨hTop⟩ := hN.topComparison
  let eTop : Z.carrier ≃ₜ N.Analytification ℂ :=
    (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso e)).trans hTop.1
  let eClosed : Z.carrier ≃ closedPoints N :=
    eTop.toEquiv.trans (Scheme.Analytification.toClosedPointsEquiv (K := ℂ) (X := N))
  exact ⟨N, hO, hNoeth, hComp, hNoethSp,
    _root_.AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian,
    finite_connectedComponents_of_noetherianSpace N,
    finite_connectedComponents_of_noetherianSpace (closedPoints N),
    ⟨eTop⟩, ⟨eClosed⟩⟩

end AlgebraicLocusAPI

end AlgebraicGeometry

/-! ### 2. Integral Polarized Monodromy and Period-Point Isotropy -/

namespace AlgebraicGeometry.HodgeStructure

open TauCeti.Hodge

section PVHSMonodromy

universe u v w

variable {G : Type u} [Group G]
variable {V : Type v} {Vℂ : Type w} [AddCommGroup V] [Module.Free ℤ V] [Module.Finite ℤ V]
variable [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℂ : V →ₗ[ℤ] Vℂ}

/-- An integral group representation `ρ : G →* (V ≃ₗ[ℤ] V)` underlies a polarized integral
variation of Hodge structure at a basepoint if there exists a period-domain point
`D : PeriodDomain.Point hℂ n Qint htype` and every monodromy operator `ρ γ` preserves the
polarizing integral bilinear form `Qint`. -/
def IsIntegralPolarizedMonodromy (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ)
    (Qint : LinearMap.BilinForm ℤ V) (htype : HodgeType) (ρ : G →* (V ≃ₗ[ℤ] V)) : Prop :=
  Nonempty (PeriodDomain.Point hℂ n Qint htype) ∧
    ∀ γ : G, (ρ γ : V ≃ₗ[ℤ] V) ∈ LinearMap.BilinForm.isometryGroup Qint

/-- Characterization equivalence for `IsIntegralPolarizedMonodromy`. -/
theorem isIntegralPolarizedMonodromy_iff (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ)
    (Qint : LinearMap.BilinForm ℤ V) (htype : HodgeType) (ρ : G →* (V ≃ₗ[ℤ] V)) :
    IsIntegralPolarizedMonodromy hℂ n Qint htype ρ ↔
      Nonempty (PeriodDomain.Point hℂ n Qint htype) ∧
        ∀ γ : G, (ρ γ : V ≃ₗ[ℤ] V) ∈ LinearMap.BilinForm.isometryGroup Qint :=
  Iff.rfl

/-- The trivial representation is an integral polarized monodromy whenever the period domain is
nonempty. -/
@[simp]
theorem isIntegralPolarizedMonodromy_one_iff (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ)
    (Qint : LinearMap.BilinForm ℤ V) (htype : HodgeType) :
    IsIntegralPolarizedMonodromy hℂ n Qint htype (1 : G →* (V ≃ₗ[ℤ] V)) ↔
      Nonempty (PeriodDomain.Point hℂ n Qint htype) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ Submonoid.one_mem _⟩⟩

/-- An integral representation `ρ : G →* (V ≃ₗ[ℤ] V)` is **isotrivial** for `(hℂ, n, Qint, htype)`
if it lands inside the arithmetic isotropy group
`MulAction.stabilizer (LinearMap.BilinForm.isometryGroup Qint) D` of some period-domain point
`D`. -/
def IsIsotrivialPVHSRepresentation (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ)
    (Qint : LinearMap.BilinForm ℤ V) (htype : HodgeType) (ρ : G →* (V ≃ₗ[ℤ] V)) : Prop :=
  ∃ D : PeriodDomain.Point hℂ n Qint htype,
    ∀ γ : G, ∃ g ∈ MulAction.stabilizer (LinearMap.BilinForm.isometryGroup Qint) D,
      (g : V ≃ₗ[ℤ] V) = ρ γ

/-- Characterization equivalence for `IsIsotrivialPVHSRepresentation`. -/
theorem isIsotrivialPVHSRepresentation_iff (hℂ : IsBaseChange ℂ ιℂ) (n : ℤ)
    (Qint : LinearMap.BilinForm ℤ V) (htype : HodgeType) (ρ : G →* (V ≃ₗ[ℤ] V)) :
    IsIsotrivialPVHSRepresentation hℂ n Qint htype ρ ↔
      ∃ D : PeriodDomain.Point hℂ n Qint htype,
        ∀ γ : G, ∃ g ∈ MulAction.stabilizer (LinearMap.BilinForm.isometryGroup Qint) D,
          (g : V ≃ₗ[ℤ] V) = ρ γ :=
  Iff.rfl

/-- Every isotrivial PVHS representation is an integral polarized monodromy representation. -/
theorem IsIsotrivialPVHSRepresentation.isIntegralPolarizedMonodromy
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    {ρ : G →* (V ≃ₗ[ℤ] V)}
    (hiso : IsIsotrivialPVHSRepresentation hℂ n Qint htype ρ) :
    IsIntegralPolarizedMonodromy hℂ n Qint htype ρ := by
  obtain ⟨D, hD⟩ := hiso
  refine ⟨⟨D⟩, fun γ ↦ ?_⟩
  obtain ⟨g, _, hg⟩ := hD γ
  rw [← hg]
  exact g.2

/-- **Finite monodromy of isotrivial PVHS**: by `PeriodDomain.Point.finite_stabilizer`, any
isotrivial PVHS representation has finite image in `GL(V)`. -/
theorem IsIsotrivialPVHSRepresentation.finite_range
    {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ} {Qint : LinearMap.BilinForm ℤ V} {htype : HodgeType}
    {ρ : G →* (V ≃ₗ[ℤ] V)}
    (hiso : IsIsotrivialPVHSRepresentation hℂ n Qint htype ρ) :
    (Set.range ρ).Finite := by
  obtain ⟨D, hD⟩ := hiso
  have : Finite (MulAction.stabilizer (LinearMap.BilinForm.isometryGroup Qint) D) :=
    PeriodDomain.Point.finite_stabilizer D
  let φ : MulAction.stabilizer (LinearMap.BilinForm.isometryGroup Qint) D → (V ≃ₗ[ℤ] V) :=
    fun g ↦ (g.1 : V ≃ₗ[ℤ] V)
  refine (Set.finite_range φ).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨g, hg, hEq⟩ := hD γ
  exact ⟨⟨g, hg⟩, hEq⟩

/-- Symplectic shear automorphism `(a, b) ↦ (a + k * b, b)` on the standard rank-`2` integral
symplectic lattice `StandardWeightOne.Lattice (Fin 1)`. -/
@[expose] noncomputable def stdWeightOneShearEquiv (k : ℤ) :
    StandardWeightOne.Lattice (Fin 1) ≃ₗ[ℤ] StandardWeightOne.Lattice (Fin 1) where
  toFun x := Sum.elim (fun i ↦ x (.inl i) + k * x (.inr i)) (fun i ↦ x (.inr i))
  invFun x := Sum.elim (fun i ↦ x (.inl i) - k * x (.inr i)) (fun i ↦ x (.inr i))
  map_add' x y := by
    ext j; rcases j with j | j <;> simp; ring
  map_smul' c x := by
    ext j; rcases j with j | j <;> simp; ring
  left_inv x := by
    ext j; rcases j with j | j <;> simp
  right_inv x := by
    ext j; rcases j with j | j <;> simp

/-- Action of `stdWeightOneShearEquiv k` on a lattice vector. -/
@[simp]
theorem stdWeightOneShearEquiv_apply (k : ℤ) (x : StandardWeightOne.Lattice (Fin 1)) :
    stdWeightOneShearEquiv k x =
      Sum.elim (fun i ↦ x (.inl i) + k * x (.inr i)) (fun i ↦ x (.inr i)) := rfl

/-- Infinite-order symplectic shear representation `Multiplicative ℤ →* GL₂(ℤ)` on
`StandardWeightOne (Fin 1)`. -/
@[expose] noncomputable def stdWeightOneShearMonoidHom :
    Multiplicative ℤ →*
      (StandardWeightOne.Lattice (Fin 1) ≃ₗ[ℤ] StandardWeightOne.Lattice (Fin 1)) where
  toFun k := stdWeightOneShearEquiv (Multiplicative.toAdd k)
  map_one' := by
    ext x j; rcases j with j | j <;> simp [stdWeightOneShearEquiv]
  map_mul' k₁ k₂ := by
    ext x j; rcases j with j | j
    · simp only [toAdd_mul, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        stdWeightOneShearEquiv, mul_apply_eq_comp, Sum.elim_inl, Sum.elim_inr]
      ring
    · simp [stdWeightOneShearEquiv]

/-- Action of `stdWeightOneShearMonoidHom` on an element `k : Multiplicative ℤ`. -/
@[simp]
theorem stdWeightOneShearMonoidHom_apply (k : Multiplicative ℤ) :
    stdWeightOneShearMonoidHom k = stdWeightOneShearEquiv (Multiplicative.toAdd k) := rfl

/-- On `StandardWeightOne (Fin 1)`, the trivial representation is isotrivial, whereas the
infinite-order symplectic shear `Multiplicative ℤ →* GL₂(ℤ)` is an integral polarized monodromy
representation that is not isotrivial. -/
theorem stdWeightOneShearMonoidHom_isIntegralPolarizedMonodromy_not_isIsotrivial :
    IsIsotrivialPVHSRepresentation (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)) 1
        (StandardWeightOne.riemannForm (Fin 1))
        (StandardWeightOne.hodgeStructure (Fin 1)).hodgeType
        (1 : Multiplicative ℤ →*
          (StandardWeightOne.Lattice (Fin 1) ≃ₗ[ℤ] StandardWeightOne.Lattice (Fin 1))) ∧
    IsIntegralPolarizedMonodromy (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)) 1
        (StandardWeightOne.riemannForm (Fin 1))
        (StandardWeightOne.hodgeStructure (Fin 1)).hodgeType
        stdWeightOneShearMonoidHom ∧
    ¬ IsIsotrivialPVHSRepresentation (StandardWeightOne.isBaseChange_latticeToComplex (Fin 1)) 1
        (StandardWeightOne.riemannForm (Fin 1))
        (StandardWeightOne.hodgeStructure (Fin 1)).hodgeType
        stdWeightOneShearMonoidHom := by
  refine ⟨⟨StandardWeightOne.point (Fin 1), fun _ ↦ ⟨1, Submonoid.one_mem _, rfl⟩⟩, ?_, ?_⟩
  · refine ⟨⟨StandardWeightOne.point (Fin 1)⟩, fun k ↦ ?_⟩
    rw [LinearMap.BilinForm.mem_isometryGroup_iff]
    intro x y
    simp [StandardWeightOne.riemannForm_apply]
    ring
  · intro hiso
    have hfin := hiso.finite_range
    have hinj : Function.Injective stdWeightOneShearMonoidHom := fun k₁ k₂ hk ↦ by
      have hv : Multiplicative.toAdd k₁ = Multiplicative.toAdd k₂ := by
        simpa using
          congrArg (fun e ↦ (e : StandardWeightOne.Lattice (Fin 1) ≃ₗ[ℤ]
            StandardWeightOne.Lattice (Fin 1)) (Sum.elim 0 1) (.inl 0)) hk
      exact Multiplicative.toAdd.injective hv
    exact (Set.infinite_range_of_injective hinj).not_finite hfin

end PVHSMonodromy

end AlgebraicGeometry.HodgeStructure

/-! ### 3. Bi-Algebraic Analytic Loci and Topological Finiteness Consequences -/

namespace AlgebraicGeometry

section BialgebraicLocus

/-- Simultaneous (**bi-algebraic**) algebraicity of a complex analytic space `Z` embedded over a
base complex analytic comparison `(S_an, ι_S)` into two ambient complex analytic comparisons
`(M₁_an, ι₁)` and `(M₂_an, ι₂)` of `ℂ`-schemes `p₁ : M₁ ⟶ S` and `p₂ : M₂ ⟶ S`.

It holds when there exist a single finite-type `ℂ`-scheme `N` over `S`, scheme immersions
`g₁ : N ⟶ M₁` and `g₂ : N ⟶ M₂` over `S` (`g₁ ≫ p₁ = p_N = g₂ ≫ p₂`), a complex analytic
comparison `(N_an, ι_N)` of `N`, and an isomorphism `e : Z.toLocallyRingedSpace ≅
N_an.toLocallyRingedSpace` identifying `p_Z`, `i₁`, and `i₂` with `p_N`, `g₁`, and `g₂` along
the comparison morphisms. -/
def IsBialgebraicAnalyticLocus
    (S : Scheme.{0}) [Scheme.Over S (Spec (.of ℂ))]
    (S_an : ComplexAnalyticSpace) (ι_S : S_an.toLocallyRingedSpace ⟶ S.toLocallyRingedSpace)
    (_ : IsComplexAnalyticComparison S S_an ι_S)
    (M₁ M₂ : Scheme.{0}) [Scheme.Over M₁ (Spec (.of ℂ))] [Scheme.Over M₂ (Spec (.of ℂ))]
    (p₁ : M₁ ⟶ S) (p₂ : M₂ ⟶ S)
    (M₁_an M₂_an : ComplexAnalyticSpace)
    (ι₁ : M₁_an.toLocallyRingedSpace ⟶ M₁.toLocallyRingedSpace)
    (ι₂ : M₂_an.toLocallyRingedSpace ⟶ M₂.toLocallyRingedSpace)
    (_ : IsComplexAnalyticComparison M₁ M₁_an ι₁)
    (_ : IsComplexAnalyticComparison M₂ M₂_an ι₂)
    (Z : ComplexAnalyticSpace)
    (p_Z : Z ⟶ S_an) (i₁ : Z ⟶ M₁_an) (i₂ : Z ⟶ M₂_an) : Prop :=
  ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
    (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
    (p_N : N ⟶ S) (_ : p_N.IsOver (Spec (.of ℂ)))
    (g₁ : N ⟶ M₁) (_ : g₁.IsOver (Spec (.of ℂ))) (_ : IsImmersion g₁)
    (g₂ : N ⟶ M₂) (_ : g₂.IsOver (Spec (.of ℂ))) (_ : IsImmersion g₂)
    (N_an : ComplexAnalyticSpace) (ι_N : N_an.toLocallyRingedSpace ⟶ N.toLocallyRingedSpace)
    (_ : IsComplexAnalyticComparison N N_an ι_N)
    (e : Z.toLocallyRingedSpace ≅ N_an.toLocallyRingedSpace),
    g₁ ≫ p₁ = p_N ∧ g₂ ≫ p₂ = p_N ∧
    e.hom ≫ ι_N ≫ p_N.toLRSHom = p_Z.toLRSHom ≫ ι_S ∧
    e.hom ≫ ι_N ≫ g₁.toLRSHom = i₁.toLRSHom ≫ ι₁ ∧
    e.hom ≫ ι_N ≫ g₂.toLRSHom = i₂.toLRSHom ≫ ι₂

/-- Characterization equivalence for `IsBialgebraicAnalyticLocus`. -/
theorem isBialgebraicAnalyticLocus_iff
    (S : Scheme.{0}) [Scheme.Over S (Spec (.of ℂ))]
    (S_an : ComplexAnalyticSpace) (ι_S : S_an.toLocallyRingedSpace ⟶ S.toLocallyRingedSpace)
    (hS : IsComplexAnalyticComparison S S_an ι_S)
    (M₁ M₂ : Scheme.{0}) [Scheme.Over M₁ (Spec (.of ℂ))] [Scheme.Over M₂ (Spec (.of ℂ))]
    (p₁ : M₁ ⟶ S) (p₂ : M₂ ⟶ S)
    (M₁_an M₂_an : ComplexAnalyticSpace)
    (ι₁ : M₁_an.toLocallyRingedSpace ⟶ M₁.toLocallyRingedSpace)
    (ι₂ : M₂_an.toLocallyRingedSpace ⟶ M₂.toLocallyRingedSpace)
    (hM₁ : IsComplexAnalyticComparison M₁ M₁_an ι₁)
    (hM₂ : IsComplexAnalyticComparison M₂ M₂_an ι₂)
    (Z : ComplexAnalyticSpace)
    (p_Z : Z ⟶ S_an) (i₁ : Z ⟶ M₁_an) (i₂ : Z ⟶ M₂_an) :
    IsBialgebraicAnalyticLocus S S_an ι_S hS M₁ M₂ p₁ p₂ M₁_an M₂_an ι₁ ι₂ hM₁ hM₂
        Z p_Z i₁ i₂ ↔
      ∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ)))
        (_ : LocallyOfFiniteType (N ↘ Spec (.of ℂ))) (_ : QuasiCompact (N ↘ Spec (.of ℂ)))
        (p_N : N ⟶ S) (_ : p_N.IsOver (Spec (.of ℂ)))
        (g₁ : N ⟶ M₁) (_ : g₁.IsOver (Spec (.of ℂ))) (_ : IsImmersion g₁)
        (g₂ : N ⟶ M₂) (_ : g₂.IsOver (Spec (.of ℂ))) (_ : IsImmersion g₂)
        (N_an : ComplexAnalyticSpace) (ι_N : N_an.toLocallyRingedSpace ⟶ N.toLocallyRingedSpace)
        (_ : IsComplexAnalyticComparison N N_an ι_N)
        (e : Z.toLocallyRingedSpace ≅ N_an.toLocallyRingedSpace),
        g₁ ≫ p₁ = p_N ∧ g₂ ≫ p₂ = p_N ∧
        e.hom ≫ ι_N ≫ p_N.toLRSHom = p_Z.toLRSHom ≫ ι_S ∧
        e.hom ≫ ι_N ≫ g₁.toLRSHom = i₁.toLRSHom ≫ ι₁ ∧
        e.hom ≫ ι_N ≫ g₂.toLRSHom = i₂.toLRSHom ≫ ι₂ :=
  Iff.rfl

section BialgebraicConsequences

variable {S : Scheme.{0}} [Scheme.Over S (Spec (.of ℂ))]
variable {S_an : ComplexAnalyticSpace} {ι_S : S_an.toLocallyRingedSpace ⟶ S.toLocallyRingedSpace}
variable {hS : IsComplexAnalyticComparison S S_an ι_S}
variable {M₁ M₂ : Scheme.{0}} [Scheme.Over M₁ (Spec (.of ℂ))] [Scheme.Over M₂ (Spec (.of ℂ))]
variable {p₁ : M₁ ⟶ S} {p₂ : M₂ ⟶ S}
variable {M₁_an M₂_an : ComplexAnalyticSpace}
variable {ι₁ : M₁_an.toLocallyRingedSpace ⟶ M₁.toLocallyRingedSpace}
variable {ι₂ : M₂_an.toLocallyRingedSpace ⟶ M₂.toLocallyRingedSpace}
variable {hM₁ : IsComplexAnalyticComparison M₁ M₁_an ι₁}
variable {hM₂ : IsComplexAnalyticComparison M₂ M₂_an ι₂}
variable {Z : ComplexAnalyticSpace} {p_Z : Z ⟶ S_an} {i₁ : Z ⟶ M₁_an} {i₂ : Z ⟶ M₂_an}

/-- Projection of a bi-algebraic analytic locus onto its first ambient complex scheme. -/
theorem IsBialgebraicAnalyticLocus.isAlgebraicAnalyticLocus_left
    (hbi : IsBialgebraicAnalyticLocus S S_an ι_S hS M₁ M₂ p₁ p₂ M₁_an M₂_an ι₁ ι₂ hM₁ hM₂
      Z p_Z i₁ i₂) :
    IsAlgebraicAnalyticLocus M₁ M₁_an ι₁ hM₁ Z.toLocallyRingedSpace i₁.toLRSHom := by
  obtain ⟨N, hO, hLFT, hQC, _, _, g₁, hgO, hgI, _, _, _, N_an, ι_N, hN, e,
    _, _, _, hi₁, _⟩ := hbi
  exact ⟨N, hO, hLFT, hQC, g₁, hgO, hgI, N_an, ι_N, hN, e, hi₁⟩

/-- Projection of a bi-algebraic analytic locus onto its second ambient complex scheme. -/
theorem IsBialgebraicAnalyticLocus.isAlgebraicAnalyticLocus_right
    (hbi : IsBialgebraicAnalyticLocus S S_an ι_S hS M₁ M₂ p₁ p₂ M₁_an M₂_an ι₁ ι₂ hM₁ hM₂
      Z p_Z i₁ i₂) :
    IsAlgebraicAnalyticLocus M₂ M₂_an ι₂ hM₂ Z.toLocallyRingedSpace i₂.toLRSHom := by
  obtain ⟨N, hO, hLFT, hQC, _, _, _, _, _, g₂, hgO, hgI, N_an, ι_N, hN, e,
    _, _, _, _, hi₂⟩ := hbi
  exact ⟨N, hO, hLFT, hQC, g₂, hgO, hgI, N_an, ι_N, hN, e, hi₂⟩

/-- Topological finiteness and compactness reduction for a bi-algebraic analytic locus: `Z` is
realized by a Noetherian `ℂ`-scheme `N` of finite type over `Spec ℂ` with finitely many Zariski
irreducible and connected components, finitely many connected components on `closedPoints N`, and a
homeomorphism `Z.carrier ≃ₜ N.Analytification ℂ`. Moreover, if `p_Z` is topologically proper and
`S_an.carrier` is compact, then `Z.carrier` is compact. -/
theorem IsBialgebraicAnalyticLocus.exists_noetherian_topology
    (hbi : IsBialgebraicAnalyticLocus S S_an ι_S hS M₁ M₂ p₁ p₂ M₁_an M₂_an ι₁ ι₂ hM₁ hM₂
      Z p_Z i₁ i₂) :
    (∃ (N : Scheme.{0}) (_ : N.Over (Spec (.of ℂ))),
      IsNoetherian N ∧ CompactSpace N ∧ TopologicalSpace.NoetherianSpace N ∧
      (irreducibleComponents N).Finite ∧ Finite (ConnectedComponents N) ∧
      Finite (ConnectedComponents (closedPoints N)) ∧
      Nonempty (Z.carrier ≃ₜ N.Analytification ℂ) ∧
      Nonempty (Z.carrier ≃ closedPoints N)) ∧
    (IsProperMap p_Z.toLRSHom.base → CompactSpace S_an.carrier → CompactSpace Z.carrier) := by
  refine ⟨hbi.isAlgebraicAnalyticLocus_left.exists_noetherian_topology, fun hp _ ↦ ?_⟩
  rw [← isCompact_univ_iff]
  simpa using hp.isCompact_preimage isCompact_univ

end BialgebraicConsequences

end BialgebraicLocus

/-! ### 4. Unconditional Analytification Base Cases and Exponential Graph Counterexample -/

section BaseCasesAndWitnesses

private noncomputable def specLRSHomEquiv (X : LocallyRingedSpace.{0}) (R : CommRingCat.{0}) :
    (R ⟶ X.presheaf.obj (op ⊤)) ≃ (X ⟶ (Spec R).toLocallyRingedSpace) where
  toFun φ := ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R) (op φ)
  invFun ψ := ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).symm ψ).unop
  left_inv φ := congrArg Quiver.Hom.unop
    ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).left_inv (op φ))
  right_inv ψ := (ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).right_inv ψ

private lemma specLRSHomEquiv_naturality_left_symm {X' X : LocallyRingedSpace.{0}}
    {R : CommRingCat.{0}} (α : X' ⟶ X) (ψ : X ⟶ (Spec R).toLocallyRingedSpace) :
    (specLRSHomEquiv X' R).symm (α ≫ ψ) =
      (specLRSHomEquiv X R).symm ψ ≫ LocallyRingedSpace.Γ.map α.op :=
  congrArg Quiver.Hom.unop (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_left_symm α
    (ψ : X ⟶ Spec.toLocallyRingedSpace.obj (op R)))

private lemma specLRSHomEquiv_naturality_right_symm {X : LocallyRingedSpace.{0}}
    {R' R : CommRingCat.{0}} (ψ : X ⟶ (Spec R).toLocallyRingedSpace) (f : R' ⟶ R) :
    (specLRSHomEquiv X R').symm (ψ ≫ (Spec.map f).toLRSHom) =
      f ≫ (specLRSHomEquiv X R).symm ψ :=
  congrArg Quiver.Hom.unop (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_right_symm
    (ψ : X ⟶ Spec.toLocallyRingedSpace.obj (op R)) f.op)

private lemma specLRSHomEquiv_symm_eq {X : LocallyRingedSpace.{0}} {R : CommRingCat.{0}}
    (ψ : X ⟶ (Spec R).toLocallyRingedSpace) :
    (specLRSHomEquiv X R).symm ψ = (Scheme.ΓSpecIso R).inv ≫ ψ.c.app (op ⊤) := by
  let ψ' : X ⟶ Spec.toLocallyRingedSpace.obj (op R) := ψ
  change ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv X (op R)).symm ψ').unop =
    (Scheme.ΓSpecIso R).inv ≫ ψ'.c.app (op ⊤)
  rw [Adjunction.homEquiv_symm_apply]
  change (ΓSpec.locallyRingedSpaceAdjunction.counit.app (op R)).unop ≫
    LocallyRingedSpace.Γ.map ψ'.op = (Scheme.ΓSpecIso R).inv ≫ ψ'.c.app (op ⊤)
  rw [← ΓSpec.adjunction_counit_app', ΓSpec.adjunction_counit_app]
  rfl

private noncomputable def modulePushforwardIdIso (X : Scheme.{0}) :
    modulePushforward (𝟙 X.toLocallyRingedSpace) ≅ 𝟭 X.Modules :=
  SheafOfModules.pushforwardCongr
    (CategoryTheory.Sheaf.hom_ext <| by
      rw [LocallyRingedSpace.Hom.toRingCatSheafHom_def]
      exact NatTrans.ext (funext fun U ↦
        (forget₂ CommRingCat RingCat.{0}).map_id (X.presheaf.obj U))) ≪≫
    SheafOfModules.pushforwardId X.ringCatSheaf

private noncomputable def modulePullbackIdIso (X : Scheme.{0}) :
    modulePullback (𝟙 X.toLocallyRingedSpace) ≅ 𝟭 X.Modules :=
  Adjunction.leftAdjointUniq (modulePullbackPushforwardAdjunction (𝟙 X.toLocallyRingedSpace))
    (Adjunction.id.ofNatIsoRight (modulePushforwardIdIso X).symm)

private lemma isEquivalence_modulePullback_id (X : Scheme.{0}) :
    (modulePullback (𝟙 X.toLocallyRingedSpace)).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _ (modulePullbackIdIso X).symm
    (CategoryTheory.Equivalence.refl (C := X.Modules)).isEquivalence_functor

private lemma isComplexAnalytification_id_of_topComparison (X : Scheme.{0})
    [X.Over (Spec (.of ℂ))] [IsNoetherian X]
    (htop : Nonempty { e : X.carrier ≃ₜ X.Analytification ℂ //
      ∀ z : X.carrier,
        (𝟙 X.toLocallyRingedSpace : X.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace).base z =
          (e z).toScheme }) :
    IsComplexAnalytification X X.toLocallyRingedSpace (𝟙 X.toLocallyRingedSpace) where
  topComparison := htop
  universalProperty E M _ _ _ _ _ _ ψ _ :=
    ⟨ψ, Category.comp_id ψ, fun _ hφ ↦ (Category.comp_id _).symm.trans hφ⟩
  okaCoherent := (Scheme.isOkaCoherent_iff_lrs X).mp inferInstance
  exactPullback S hS := by
    have : (modulePullback (𝟙 X.toLocallyRingedSpace)).IsEquivalence :=
      isEquivalence_modulePullback_id X
    exact hS.map_of_exact (modulePullback (𝟙 X.toLocallyRingedSpace))
  preservesCoherent F hF :=
    (Scheme.Modules.isCoherent_iff_lrs
      ((modulePullback (𝟙 X.toLocallyRingedSpace)).obj F)).mp <|
      @_root_.AlgebraicGeometry.Scheme.Modules.IsCoherent.of_iso _ _ _
        ((modulePullbackIdIso X).app F).symm hF

/-- Complex analytification comparison for the empty complex scheme `Spec PUnit`. -/
theorem isComplexAnalytification_spec_punit :
    IsComplexAnalytification (Spec (.of PUnit))
      (Spec (.of PUnit)).toLocallyRingedSpace
      (𝟙 (Spec (.of PUnit)).toLocallyRingedSpace) := by
  have : IsEmpty (Spec (.of PUnit)).carrier := by
    refine ⟨fun p ↦ p.isPrime.ne_top ?_⟩
    exact Subsingleton.elim _ _
  have : IsEmpty ((Spec (.of PUnit)).Analytification ℂ) := by
    refine ⟨fun p ↦ ?_⟩
    have h01 := congrArg (fun x : PUnit ↦ (Spec.analytificationEquivAlgHom p) x)
      (Subsingleton.elim (0 : PUnit) 1)
    simp only [map_zero, map_one, zero_ne_one] at h01
  refine isComplexAnalytification_id_of_topComparison (Spec (.of PUnit)) ?_
  let e : (Spec (.of PUnit)).carrier ≃ₜ (Spec (.of PUnit)).Analytification ℂ :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact ⟨⟨e, fun z ↦ IsEmpty.elim inferInstance z⟩⟩

/-- Canonical `ComplexAnalyticSpace` structure on the empty complex scheme `Spec PUnit`. -/
@[expose] noncomputable def specPUnitAnalytic : ComplexAnalyticSpace where
  toLocallyRingedSpace := (Spec (.of PUnit)).toLocallyRingedSpace
  toSpecComplex := ((Spec (.of PUnit)) ↘ Spec (.of ℂ)).toLRSHom
  isComplexAnalytic := (LocallyRingedSpace.isComplexAnalytic_iff _ _).mpr fun x ↦ by
    exfalso
    exact x.isPrime.ne_top (Subsingleton.elim _ _)

/-- Full analytic-space analytification for the empty complex scheme `Spec PUnit`. -/
theorem isAnalyticSpaceAnalytification_spec_punit :
    ComplexAnalyticSpace.IsAnalyticSpaceAnalytification (Spec (.of PUnit))
      specPUnitAnalytic (𝟙 specPUnitAnalytic.toLocallyRingedSpace) where
  toIsUniversal :=
    { over_spec := Category.id_comp _
      universalProperty := fun _ ψ hψ ↦
        ⟨⟨ψ, hψ⟩, Category.comp_id _,
          fun _ hφ ↦ ComplexAnalyticSpace.Hom.ext ((Category.comp_id _).symm.trans hφ)⟩ }
  toIsComplexAnalytification := isComplexAnalytification_spec_punit

private lemma primeSpectrum_prod_complex_mem_or (p : PrimeSpectrum (ℂ × ℂ)) :
    p.asIdeal = RingHom.ker (RingHom.fst ℂ ℂ) ∨ p.asIdeal = RingHom.ker (RingHom.snd ℂ ℂ) := by
  have hmul : ((1, 0) : ℂ × ℂ) * (0, 1) ∈ p.asIdeal := by
    rw [show ((1, 0) : ℂ × ℂ) * (0, 1) = 0 by ext <;> simp]; exact p.asIdeal.zero_mem
  have hsum : ((1, 0) : ℂ × ℂ) + (0, 1) = 1 := by ext <;> simp
  rcases p.isPrime.mem_or_mem hmul with h10 | h01
  · right; refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [RingHom.mem_ker, RingHom.coe_snd]; by_contra hx2
      have hunit : ((0, 1) : ℂ × ℂ) ∈ p.asIdeal := by
        have h : ((0, x.2⁻¹) : ℂ × ℂ) * ((1, 0) * x + (0, 1) * x) ∈ p.asIdeal :=
          p.asIdeal.mul_mem_left _
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_right _ h10) (p.asIdeal.mul_mem_left _ hx))
        rwa [show ((0, x.2⁻¹) : ℂ × ℂ) * ((1, 0) * x + (0, 1) * x) = (0, 1) by
          ext <;> simp [inv_mul_cancel₀ hx2]] at h
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hsum ▸ p.asIdeal.add_mem h10 hunit))
    · rw [RingHom.mem_ker, RingHom.coe_snd] at hx
      rw [show x = (x.1, 0) * (1, 0) by ext <;> simp [hx]]
      exact p.asIdeal.mul_mem_left _ h10
  · left; refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [RingHom.mem_ker, RingHom.coe_fst]; by_contra hx1
      have hunit : ((1, 0) : ℂ × ℂ) ∈ p.asIdeal := by
        have h : ((x.1⁻¹, 0) : ℂ × ℂ) * ((1, 0) * x + (0, 1) * x) ∈ p.asIdeal :=
          p.asIdeal.mul_mem_left _
            (p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ hx) (p.asIdeal.mul_mem_right _ h01))
        rwa [show ((x.1⁻¹, 0) : ℂ × ℂ) * ((1, 0) * x + (0, 1) * x) = (1, 0) by
          ext <;> simp [inv_mul_cancel₀ hx1]] at h
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hsum ▸ p.asIdeal.add_mem hunit h01))
    · rw [RingHom.mem_ker, RingHom.coe_fst] at hx
      rw [show x = (0, x.2) * (0, 1) by ext <;> simp [hx]]
      exact p.asIdeal.mul_mem_left _ h01

private lemma algHom_prod_complex_eq_fst_or_snd (φ : ℂ × ℂ →ₐ[ℂ] ℂ) :
    φ = AlgHom.fst ℂ ℂ ℂ ∨ φ = AlgHom.snd ℂ ℂ ℂ := by
  have h01 : φ (0, 1) = 1 - φ (1, 0) := by
    have h1 := congrArg φ (show ((1, 0) : ℂ × ℂ) + (0, 1) = 1 by ext <;> simp)
    rw [map_add, map_one] at h1; linear_combination h1
  have hidem : φ (1, 0) * (1 - φ (1, 0)) = 0 := by
    have h : φ (((1, 0) : ℂ × ℂ) * (0, 1)) = 0 := by
      rw [show ((1, 0) : ℂ × ℂ) * (0, 1) = 0 by ext <;> simp, map_zero]
    rwa [map_mul, h01] at h
  rcases mul_eq_zero.mp hidem with h10 | h01'
  · right; ext x
    rw [show x = algebraMap ℂ (ℂ × ℂ) x.2 + algebraMap ℂ (ℂ × ℂ) (x.1 - x.2) * (1, 0) by
      ext <;> simp, map_add, map_mul, AlgHom.commutes, h10, mul_zero, add_zero]; simp
  · left; have h01'' : φ (0, 1) = 0 := by rw [h01, ← sub_eq_zero.mp h01', sub_self]
    ext x
    rw [show x = algebraMap ℂ (ℂ × ℂ) x.1 + algebraMap ℂ (ℂ × ℂ) (x.2 - x.1) * (0, 1) by
      ext <;> simp, map_add, map_mul, AlgHom.commutes, h01'', mul_zero, add_zero]; simp

/-- Complex analytification comparison for the two-point complex scheme `Spec (ℂ × ℂ)`. -/
theorem isComplexAnalytification_spec_prod_complex :
    IsComplexAnalytification (Spec (.of (ℂ × ℂ)))
      (Spec (.of (ℂ × ℂ))).toLocallyRingedSpace
      (𝟙 (Spec (.of (ℂ × ℂ))).toLocallyRingedSpace) := by
  classical
  let p₁ : PrimeSpectrum (ℂ × ℂ) := ⟨RingHom.ker (RingHom.fst ℂ ℂ), RingHom.ker_isPrime _⟩
  let p₂ : PrimeSpectrum (ℂ × ℂ) := ⟨RingHom.ker (RingHom.snd ℂ ℂ), RingHom.ker_isPrime _⟩
  have hp_ne : p₁ ≠ p₂ := fun h ↦ by
    have hmem : ((0, 1) : ℂ × ℂ) ∈ p₁.asIdeal := by simp [p₁]
    rw [h] at hmem; simp [p₂] at hmem
  have hAlgNe : AlgHom.snd ℂ ℂ ℂ ≠ AlgHom.fst ℂ ℂ ℂ := fun h ↦ by
    simpa using congrArg (fun f : ℂ × ℂ →ₐ[ℂ] ℂ ↦ f (1, 0)) h
  let eSpec : Bool ≃ (Spec (.of (ℂ × ℂ))).carrier :=
    { toFun := fun b ↦ if b then p₁ else p₂
      invFun := fun p ↦ if p = p₁ then true else false
      left_inv := fun b ↦ by
        cases b
        · change (if p₂ = p₁ then true else false) = false
          exact ite_eq_right (fun h ↦ absurd h hp_ne.symm)
        · change (if p₁ = p₁ then true else false) = true; exact ite_eq_left rfl
      right_inv := fun p ↦ by
        rcases primeSpectrum_prod_complex_mem_or p with h1 | h2
        · have hp : p = p₁ := PrimeSpectrum.ext h1; subst hp
          change (if (if p₁ = p₁ then true else false) = true then p₁ else p₂) = p₁
          rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hp : p = p₂ := PrimeSpectrum.ext h2; subst hp
          change (if (if p₂ = p₁ then true else false) = true then p₁ else p₂) = p₂
          rw [ite_eq_right (fun h ↦ absurd h hp_ne.symm),
            ite_eq_right (fun h ↦ absurd h Bool.false_ne_true)] }
  let eAn : Bool ≃ (Spec (.of (ℂ × ℂ))).Analytification ℂ :=
    { toFun := fun b ↦ Spec.analytificationEquivAlgHom.symm
        (if b then AlgHom.fst ℂ ℂ ℂ else AlgHom.snd ℂ ℂ ℂ)
      invFun := fun x ↦
        if Spec.analytificationEquivAlgHom x = AlgHom.fst ℂ ℂ ℂ then true else false
      left_inv := fun b ↦ by cases b <;> simp [hAlgNe]
      right_inv := fun x ↦ by
        rcases algHom_prod_complex_eq_fst_or_snd (Spec.analytificationEquivAlgHom x) with h1 | h2
        · apply Spec.analytificationEquivAlgHom.injective; simp [h1]
        · apply Spec.analytificationEquivAlgHom.injective; simp [h2, hAlgNe] }
  have hFin1 : Finite (Spec (.of (ℂ × ℂ))).carrier := Finite.of_equiv Bool eSpec
  have hFin2 : Finite ((Spec (.of (ℂ × ℂ))).Analytification ℂ) := Finite.of_equiv Bool eAn
  have hT1_1 : T1Space (Spec (.of (ℂ × ℂ))).carrier := ⟨fun p ↦
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr <| by
      rcases primeSpectrum_prod_complex_mem_or p with h1 | h2
      · exact h1 ▸ RingHom.ker_isMaximal_of_surjective _ Prod.fst_surjective
      · exact h2 ▸ RingHom.ker_isMaximal_of_surjective _ Prod.snd_surjective⟩
  have hT1_2 : T1Space ((Spec (.of (ℂ × ℂ))).Analytification ℂ) :=
    (Spec.isEmbedding_analytificationEquivAlgHom (K := ℂ) (A := ℂ × ℂ)).t1Space
  let e : (Spec (.of (ℂ × ℂ))).carrier ≃ₜ (Spec (.of (ℂ × ℂ))).Analytification ℂ :=
    ⟨eSpec.symm.trans eAn, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  refine isComplexAnalytification_id_of_topComparison (Spec (.of (ℂ × ℂ))) ⟨⟨e, fun z ↦ ?_⟩⟩
  change z = (e z).toScheme
  rcases primeSpectrum_prod_complex_mem_or z with hz | hz
  · have hz1 : z = p₁ := PrimeSpectrum.ext hz; subst hz1
    have he1 : e p₁ = Spec.analytificationEquivAlgHom.symm (AlgHom.fst ℂ ℂ ℂ) := by
      change eAn (if p₁ = p₁ then true else false) = _
      rw [ite_eq_left rfl]; rfl
    rw [he1]; apply PrimeSpectrum.ext
    rw [Spec.asIdeal_toScheme_analytificationEquivAlgHom_symm]; rfl
  · have hz2 : z = p₂ := PrimeSpectrum.ext hz; subst hz2
    have he2 : e p₂ = Spec.analytificationEquivAlgHom.symm (AlgHom.snd ℂ ℂ ℂ) := by
      change eAn (if p₂ = p₁ then true else false) = _
      rw [ite_eq_right (fun h ↦ absurd h hp_ne.symm)]; rfl
    rw [he2]; apply PrimeSpectrum.ext
    rw [Spec.asIdeal_toScheme_analytificationEquivAlgHom_symm]; rfl

private lemma isOpenImmersion_specMap_fst :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (RingHom.fst ℂ ℂ))) := by
  let _ : Algebra (ℂ × ℂ) ℂ := (RingHom.fst ℂ ℂ).toAlgebra
  have hloc : IsLocalization.Away ((1, 0) : ℂ × ℂ) ℂ :=
    IsLocalization.Away.mk (1, 0)
      (by simp [RingHom.algebraMap_toAlgebra])
      (fun z ↦ ⟨0, (z, 0), by simp [RingHom.algebraMap_toAlgebra]⟩)
      (fun x y h ↦ ⟨1, by
        have hxy : x.1 = y.1 := by simpa [RingHom.algebraMap_toAlgebra] using h
        ext <;> simp [hxy]⟩)
  exact IsOpenImmersion.of_isLocalization ((1, 0) : ℂ × ℂ)

private lemma isOpenImmersion_specMap_snd :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (RingHom.snd ℂ ℂ))) := by
  let _ : Algebra (ℂ × ℂ) ℂ := (RingHom.snd ℂ ℂ).toAlgebra
  have hloc : IsLocalization.Away ((0, 1) : ℂ × ℂ) ℂ :=
    IsLocalization.Away.mk (0, 1)
      (by simp [RingHom.algebraMap_toAlgebra])
      (fun z ↦ ⟨0, (0, z), by simp [RingHom.algebraMap_toAlgebra]⟩)
      (fun x y h ↦ ⟨1, by
        have hxy : x.2 = y.2 := by simpa [RingHom.algebraMap_toAlgebra] using h
        ext <;> simp [hxy]⟩)
  exact IsOpenImmersion.of_isLocalization ((0, 1) : ℂ × ℂ)

private lemma isComplexAnalytic_spec_complex_id :
    (Spec (.of ℂ)).toLocallyRingedSpace.IsComplexAnalytic
      (𝟙 (Spec (.of ℂ)).toLocallyRingedSpace) := by
  let S0 := ComplexAnalyticSpace.specComplexAnalytic
  let φ := S0.toSpecComplex
  have hbase : IsIso φ.base := by
    refine ⟨⟨TopCat.ofHom ⟨fun _ ↦ 0, continuous_const⟩, ?_, ?_⟩⟩
    · ext x
      exact Subsingleton.elim (α := Fin 0 → ℂ) _ _
    · ext p
      exact Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
  have hc : IsIso φ.c := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    by_cases hU : ((unop U : Opens (Spec (.of ℂ)).carrier) : Set (Spec (.of ℂ)).carrier).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hU
      rw [show U = op ⊤ from congrArg op <| Opens.ext <| Set.eq_univ_iff_forall.mpr fun p ↦
        Subsingleton.elim (α := PrimeSpectrum ℂ) p p₀ ▸ hp₀]
      rw [show φ.c.app (op ⊤) =
          (Scheme.ΓSpecIso (.of ℂ)).hom ≫ holomorphicConstSectionHom (Fin 0 → ℂ) (Fin 0 → ℂ) from
        holomorphicToSpecComplex_c_app_top]
      have hconst : IsIso (holomorphicConstSectionHom (Fin 0 → ℂ) (Fin 0 → ℂ)) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr bijective_holomorphicConstSectionHom
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hconst
    · rw [show U = op ⊥ from congrArg op <| Opens.ext <| Set.not_nonempty_iff_eq_empty.mp hU]
      have tSrc : Limits.IsTerminal ((Spec (.of ℂ)).presheaf.obj (op ⊥)) :=
        TopCat.Sheaf.isTerminalOfEmpty (Spec (.of ℂ)).sheaf
      have tTgt : Limits.IsTerminal
          (((TopCat.Presheaf.pushforward CommRingCat φ.base).obj S0.presheaf).obj (op ⊥)) :=
        TopCat.Sheaf.isTerminalOfEmpty
          (holomorphicLocallyRingedSpace (Fin 0 → ℂ) (Fin 0 → ℂ)).sheaf
      exact ⟨⟨tSrc.from _, tSrc.hom_ext _ _, tTgt.hom_ext _ _⟩⟩
  have hpre : IsIso ((LocallyRingedSpace.forgetToSheafedSpace ⋙
      SheafedSpace.forgetToPresheafedSpace).map φ) :=
    @PresheafedSpace.isIso_of_components _ _ _ _
      ((LocallyRingedSpace.forgetToSheafedSpace ⋙
        SheafedSpace.forgetToPresheafedSpace).map φ) hbase hc
  have hIso : IsIso S0.toSpecComplex :=
    @isIso_of_reflects_iso _ _ _ _ _ _ φ
      (LocallyRingedSpace.forgetToSheafedSpace ⋙ SheafedSpace.forgetToPresheafedSpace)
      hpre inferInstance
  exact S0.isComplexAnalytic.of_iso (asIso S0.toSpecComplex).symm (by simp)

private lemma isComplexAnalytic_of_openImmersion_specComplex
    {X : Scheme.{0}} (π : X.toLocallyRingedSpace ⟶ (Spec (.of ℂ)).toLocallyRingedSpace)
    (f : Spec (.of ℂ) ⟶ X) [IsOpenImmersion f] (hf : f.toLRSHom ≫ π = 𝟙 _)
    (x : X.carrier) (hx : x ∈ (f.opensRange : Opens X.carrier)) :
    ∃ (U : Opens X.carrier) (_ : x ∈ U) (n : ℕ) (M : LocalModelSpace n)
      (e : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅ M.toLocallyRingedSpace),
      e.hom ≫ M.toSpecComplex = X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding ≫ π := by
  let U : Opens X.carrier := f.opensRange
  let g : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ⟶ X.toLocallyRingedSpace :=
    X.toLocallyRingedSpace.ofRestrict U.isOpenEmbedding
  have hgOpen : LocallyRingedSpace.IsOpenImmersion g :=
    LocallyRingedSpace.IsOpenImmersion.ofRestrict _ U.isOpenEmbedding
  have hrange : Set.range g.base = Set.range f.toLRSHom.base := by
    ext y; exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun ⟨z, hz⟩ ↦ ⟨⟨y, z, hz⟩, rfl⟩⟩
  let e₁ : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
      (Spec (.of ℂ)).toLocallyRingedSpace :=
    { hom := LocallyRingedSpace.IsOpenImmersion.lift f.toLRSHom g hrange.le
      inv := LocallyRingedSpace.IsOpenImmersion.lift g f.toLRSHom hrange.symm.le
      hom_inv_id := by
        rw [← cancel_mono g, Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac,
          LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono f.toLRSHom, Category.assoc, LocallyRingedSpace.IsOpenImmersion.lift_fac,
          LocallyRingedSpace.IsOpenImmersion.lift_fac, Category.id_comp] }
  have he₁ : e₁.hom ≫ f.toLRSHom = g :=
    LocallyRingedSpace.IsOpenImmersion.lift_fac f.toLRSHom g hrange.le
  let p₀ : PrimeSpectrum ℂ := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨V, hVmem, n, M, eM, heM⟩ :=
    (LocallyRingedSpace.isComplexAnalytic_iff _ _).mp isComplexAnalytic_spec_complex_id p₀
  have hV : V = ⊤ := Opens.ext <| Set.eq_univ_iff_forall.mpr fun p ↦
    Subsingleton.elim (α := PrimeSpectrum ℂ) p p₀ ▸ hVmem
  subst hV
  let eC : (Spec (.of ℂ)).toLocallyRingedSpace ≅ M.toLocallyRingedSpace :=
    (Spec (.of ℂ)).toLocallyRingedSpace.restrictTopIso.symm ≪≫ eM
  refine ⟨U, hx, n, M, e₁ ≪≫ eC, ?_⟩
  have heC : eC.hom ≫ M.toSpecComplex = 𝟙 (Spec (.of ℂ)).toLocallyRingedSpace := by
    change ((Spec (.of ℂ)).toLocallyRingedSpace.restrictTopIso.inv ≫ eM.hom) ≫ M.toSpecComplex = _
    rw [Category.assoc, heM, Category.comp_id]
    exact (Spec (.of ℂ)).toLocallyRingedSpace.restrictTopIso.inv_hom_id
  rw [Iso.trans_hom, Category.assoc, heC, Category.comp_id, ← Category.comp_id e₁.hom, ← hf,
    ← Category.assoc, he₁]

private lemma specProdComplexAnalytic_chart (ρ : ℂ × ℂ →+* ℂ)
    (hρ : ∀ c, ρ (algebraMap ℂ (ℂ × ℂ) c) = c)
    (hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom ρ)))
    (x : (Spec (.of (ℂ × ℂ))).carrier) (hx : x.asIdeal = RingHom.ker ρ) :
    ∃ (U : Opens (Spec (.of (ℂ × ℂ))).carrier) (_ : x ∈ U) (n : ℕ) (M : LocalModelSpace n)
      (e : (Spec (.of (ℂ × ℂ))).toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
        M.toLocallyRingedSpace),
      e.hom ≫ M.toSpecComplex =
        (Spec (.of (ℂ × ℂ))).toLocallyRingedSpace.ofRestrict U.isOpenEmbedding ≫
          ((Spec (.of (ℂ × ℂ))) ↘ Spec (.of ℂ)).toLRSHom := by
  let q₀ : (Spec (.of ℂ)).carrier := ⟨⊥, Ideal.isPrime_bot⟩
  refine isComplexAnalytic_of_openImmersion_specComplex _
    (Spec.map (CommRingCat.ofHom ρ)) ?_ x ⟨q₀, ?_⟩
  · rw [← Scheme.Hom.comp_toLRSHom]
    change (Spec.map (CommRingCat.ofHom ρ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (ℂ × ℂ)))).toLRSHom = _
    rw [← Spec.map_comp,
      show CommRingCat.ofHom (algebraMap ℂ (ℂ × ℂ)) ≫ CommRingCat.ofHom ρ =
        𝟙 (CommRingCat.of ℂ) from CommRingCat.hom_ext (RingHom.ext hρ), Spec.map_id]
    exact Scheme.forgetToLocallyRingedSpace.map_id _
  · apply PrimeSpectrum.ext
    rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, hx]
    ext a
    simp [RingHom.mem_ker]

/-- Canonical `ComplexAnalyticSpace` structure on `Spec (ℂ × ℂ)`. -/
@[expose] noncomputable def specProdComplexAnalytic : ComplexAnalyticSpace where
  toLocallyRingedSpace := (Spec (.of (ℂ × ℂ))).toLocallyRingedSpace
  toSpecComplex := ((Spec (.of (ℂ × ℂ))) ↘ Spec (.of ℂ)).toLRSHom
  isComplexAnalytic := (LocallyRingedSpace.isComplexAnalytic_iff _ _).mpr fun x ↦ by
    rcases primeSpectrum_prod_complex_mem_or x with hx | hx
    · exact specProdComplexAnalytic_chart (RingHom.fst ℂ ℂ) (fun _ ↦ rfl)
        isOpenImmersion_specMap_fst x hx
    · exact specProdComplexAnalytic_chart (RingHom.snd ℂ ℂ) (fun _ ↦ rfl)
        isOpenImmersion_specMap_snd x hx

/-- Full analytic-space analytification for `Spec (ℂ × ℂ)`. -/
theorem isAnalyticSpaceAnalytification_spec_prod_complex :
    ComplexAnalyticSpace.IsAnalyticSpaceAnalytification (Spec (.of (ℂ × ℂ)))
      specProdComplexAnalytic (𝟙 specProdComplexAnalytic.toLocallyRingedSpace) where
  toIsUniversal :=
    { over_spec := Category.id_comp _
      universalProperty := fun _ ψ hψ ↦
        ⟨⟨ψ, hψ⟩, Category.comp_id _,
          fun _ hφ ↦ ComplexAnalyticSpace.Hom.ext ((Category.comp_id _).symm.trans hφ)⟩ }
  toIsComplexAnalytification := isComplexAnalytification_spec_prod_complex

/-- Unconditional complex analytic comparison for `Spec (MvPolynomial (Fin n) ℂ)` via
`ComplexAnalyticSpace.ofManifold (Fin n → ℂ) (Fin n → ℂ)`. -/
theorem isComplexAnalyticComparison_spec_mvPolynomial (n : ℕ) :
    IsComplexAnalyticComparison (Spec (.of (MvPolynomial (Fin n) ℂ)))
      (ComplexAnalyticSpace.ofManifold (Fin n → ℂ) (Fin n → ℂ))
      (complexAffineSpaceComparison n) where
  toIsUniversal := ComplexAnalyticSpace.isUniversalAnalytification_specMvPolynomial n
  topComparison :=
    ⟨⟨(Spec.mvPolynomialAnalytificationHomeomorph ℂ (Fin n)).symm,
      fun z ↦ complexAffineSpaceComparison_base_eq_toScheme n z⟩⟩

private theorem bialgebraic_self_of_isAnalytic
    (S : Scheme.{0}) [S.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (S ↘ Spec (.of ℂ))] [QuasiCompact (S ↘ Spec (.of ℂ))]
    (S_an : ComplexAnalyticSpace) (ι_S : S_an.toLocallyRingedSpace ⟶ S.toLocallyRingedSpace)
    (hS : IsComplexAnalyticComparison S S_an ι_S) :
    IsBialgebraicAnalyticLocus S S_an ι_S hS S S (𝟙 S) (𝟙 S) S_an S_an ι_S ι_S hS hS
      S_an (𝟙 S_an) (𝟙 S_an) (𝟙 S_an) := by
  have hidS : (𝟙 S : S ⟶ S).toLRSHom = 𝟙 S.toLocallyRingedSpace := rfl
  have hidAn : (𝟙 S_an : S_an ⟶ S_an).toLRSHom = 𝟙 S_an.toLocallyRingedSpace := rfl
  exact ⟨S, inferInstance, inferInstance, inferInstance, 𝟙 S, inferInstance,
    𝟙 S, inferInstance, inferInstance, 𝟙 S, inferInstance, inferInstance,
    S_an, ι_S, hS, Iso.refl S_an.toLocallyRingedSpace, by simp, by simp,
    by simp [hidS, hidAn], by simp [hidS, hidAn], by simp [hidS, hidAn]⟩

/-- **Empty base case** under standard Lean axioms: `IsBialgebraicAnalyticLocus` holds
unconditionally for `Spec PUnit`. -/
theorem isBialgebraicAnalyticLocus_spec_punit :
    let hS := isAnalyticSpaceAnalytification_spec_punit.toIsComplexAnalyticComparison
    IsBialgebraicAnalyticLocus (Spec (.of PUnit)) specPUnitAnalytic
      (𝟙 specPUnitAnalytic.toLocallyRingedSpace) hS
      (Spec (.of PUnit)) (Spec (.of PUnit)) (𝟙 _) (𝟙 _)
      specPUnitAnalytic specPUnitAnalytic (𝟙 _) (𝟙 _) hS hS
      specPUnitAnalytic (𝟙 _) (𝟙 _) (𝟙 _) :=
  bialgebraic_self_of_isAnalytic (Spec (.of PUnit)) specPUnitAnalytic _ _

/-- **Singleton base case** under standard Lean axioms: `IsBialgebraicAnalyticLocus` holds
unconditionally for `Spec ℂ`. -/
theorem isBialgebraicAnalyticLocus_spec_complex :
    let hS :=
      ComplexAnalyticSpace.isAnalyticSpaceAnalytification_specComplex.toIsComplexAnalyticComparison
    IsBialgebraicAnalyticLocus (Spec (.of ℂ)) ComplexAnalyticSpace.specComplexAnalytic
      ComplexAnalyticSpace.specComplexAnalytic.toSpecComplex hS
      (Spec (.of ℂ)) (Spec (.of ℂ)) (𝟙 _) (𝟙 _)
      ComplexAnalyticSpace.specComplexAnalytic ComplexAnalyticSpace.specComplexAnalytic
      ComplexAnalyticSpace.specComplexAnalytic.toSpecComplex
      ComplexAnalyticSpace.specComplexAnalytic.toSpecComplex hS hS
      ComplexAnalyticSpace.specComplexAnalytic (𝟙 _) (𝟙 _) (𝟙 _) :=
  bialgebraic_self_of_isAnalytic (Spec (.of ℂ)) ComplexAnalyticSpace.specComplexAnalytic _ _

/-- **Two-point `[Nontrivial]` base case** under standard Lean axioms: `Spec (ℂ × ℂ)` has
`Nontrivial` carrier and analytification and satisfies `IsBialgebraicAnalyticLocus`. -/
theorem isBialgebraicAnalyticLocus_spec_prod_complex :
    let hS := isAnalyticSpaceAnalytification_spec_prod_complex.toIsComplexAnalyticComparison
    Nontrivial (Spec (.of (ℂ × ℂ))).carrier ∧
    Nontrivial ((Spec (.of (ℂ × ℂ))).Analytification ℂ) ∧
    IsBialgebraicAnalyticLocus (Spec (.of (ℂ × ℂ))) specProdComplexAnalytic
      (𝟙 specProdComplexAnalytic.toLocallyRingedSpace) hS
      (Spec (.of (ℂ × ℂ))) (Spec (.of (ℂ × ℂ))) (𝟙 _) (𝟙 _)
      specProdComplexAnalytic specProdComplexAnalytic (𝟙 _) (𝟙 _) hS hS
      specProdComplexAnalytic (𝟙 _) (𝟙 _) (𝟙 _) := by
  have hLFT : LocallyOfFiniteType (Spec (.of (ℂ × ℂ)) ↘ Spec (.of ℂ)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (Module.Finite.finiteType (R := ℂ) (A := ℂ × ℂ)))
  refine ⟨?_, nontrivial_analytification_spec_prod_complex,
    bialgebraic_self_of_isAnalytic (Spec (.of (ℂ × ℂ))) specProdComplexAnalytic _ _⟩
  let p₁ : PrimeSpectrum (ℂ × ℂ) := ⟨RingHom.ker (RingHom.fst ℂ ℂ),
    RingHom.ker_isPrime (RingHom.fst ℂ ℂ)⟩
  let p₂ : PrimeSpectrum (ℂ × ℂ) := ⟨RingHom.ker (RingHom.snd ℂ ℂ),
    RingHom.ker_isPrime (RingHom.snd ℂ ℂ)⟩
  refine ⟨p₁, p₂, fun h ↦ ?_⟩
  have hmem : ((0, 1) : ℂ × ℂ) ∈ p₁.asIdeal := by simp [p₁]
  rw [h] at hmem
  simp [p₂] at hmem

private noncomputable def mvPolyFin1RingEquiv : MvPolynomial (Fin 1) ℂ ≃+* Polynomial ℂ where
  toFun := MvPolynomial.eval₂Hom Polynomial.C (fun _ : Fin 1 ↦ Polynomial.X)
  invFun := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  left_inv p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [Subsingleton.elim i 0]
      simp only [map_mul, hp, MvPolynomial.eval₂Hom_X']
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  right_inv q := by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul, map_pow,
        MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Polynomial.C_mul_X_pow_eq_monomial]
  map_mul' := map_mul _
  map_add' := map_add _

private lemma eval_mvPolyFin1RingEquiv (c : ℂ) (q : MvPolynomial (Fin 1) ℂ) :
    (mvPolyFin1RingEquiv q).eval c = MvPolynomial.eval ![c] q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [mvPolyFin1RingEquiv]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [Subsingleton.elim i 0]
    simp only [map_mul, Polynomial.eval_mul, MvPolynomial.eval_X, hp]
    simp [mvPolyFin1RingEquiv]

private lemma mvPolynomial_eval_exp_eq_zero {P : MvPolynomial (Fin 2) ℂ}
    (hP : ∀ z : ℂ, MvPolynomial.eval ![z, Complex.exp z] P = 0) : P = 0 := by
  let Q : Polynomial (MvPolynomial (Fin 1) ℂ) := (MvPolynomial.finSuccEquiv ℂ 1) P
  have hQ_coeff : ∀ j : ℕ, Q.coeff j = 0 := by
    let Cj : ℕ → Polynomial ℂ := fun j ↦ mvPolyFin1RingEquiv (Q.coeff j)
    have hCj_zero : ∀ j : ℕ, Cj j = 0 := by
      have hEval : ∀ w : ℂ, (∑ j ∈ Q.support,
          Polynomial.C ((Cj j).eval (Complex.exp w)) * Polynomial.X ^ j) = 0 := fun w ↦ by
        let Rw : Polynomial ℂ :=
          ∑ j ∈ Q.support, Polynomial.C ((Cj j).eval (Complex.exp w)) * Polynomial.X ^ j
        let f : ℕ → ℂ := fun k ↦ w + ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
        have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
          have him := congrArg Complex.im hk
          simp only [f, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one] at him
          have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
          exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hpi (by linarith))
        let S : Finset ℂ := (Finset.range (Rw.natDegree + 1)).image f
        apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Rw S
        · intro z hz
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
          simp only [Rw, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          have hexp : Complex.exp (f k) = Complex.exp w := by
            simp only [f, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
              Complex.ofReal_natCast, show (2 : ℂ) * ↑Real.pi * ↑k * Complex.I =
                ↑k * (2 * Real.pi * Complex.I) by ring, Complex.exp_nat_mul,
              Complex.exp_two_pi_mul_I, one_pow, mul_one]
          have hP' := hP (f k)
          rw [hexp] at hP'; rw [← hP']
          have hvec : (Fin.cons (f k) ![Complex.exp w] : Fin 2 → ℂ) = ![f k, Complex.exp w] := by
            ext i; fin_cases i <;> rfl
          have hfin : MvPolynomial.eval ![f k, Complex.exp w] P =
              Polynomial.eval (f k) (Polynomial.map (MvPolynomial.eval ![Complex.exp w]) Q) := by
            rw [← hvec]; exact MvPolynomial.eval_eq_eval_mv_eval' ![Complex.exp w] (f k) P
          rw [hfin, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [eval_mvPolyFin1RingEquiv (Complex.exp w) (Q.coeff j)]
        · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
          exact Nat.lt_succ_self Rw.natDegree
      intro j
      let g : ℕ → ℂ := fun k ↦ Complex.exp (k : ℂ)
      have hg_inj : Function.Injective g := fun k₁ k₂ hk ↦ by
        have hre := congrArg Complex.re hk
        simp only [g, ← Complex.ofReal_natCast, Complex.exp_ofReal_re] at hre
        exact Nat.cast_injective (Real.exp_injective hre)
      let T : Finset ℂ := (Finset.range ((Cj j).natDegree + 1)).image g
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (Cj j) T ?_ ?_
      · intro z hz
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
        have hk := congrArg (fun f : Polynomial ℂ ↦ f.coeff j) (hEval (k : ℂ))
        simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul_X_pow] at hk
        by_cases hj : j ∈ Q.support
        · simpa [hj, g] using hk
        · simp [Cj, Polynomial.notMem_support_iff.mp hj]
      · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_range]
        exact Nat.lt_succ_self (Cj j).natDegree
    intro j
    exact mvPolyFin1RingEquiv.injective ((hCj_zero j).trans (map_zero mvPolyFin1RingEquiv).symm)
  apply (MvPolynomial.finSuccEquiv ℂ 1).injective
  exact AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ by simpa [Q] using hQ_coeff j)

/-- Coordinate map `z ↦ ![z, exp z]` from `ℂ` to `ℂ²`. -/
@[expose] noncomputable def expGraphMap : ℂ → Fin 2 → ℂ :=
  fun z ↦ ![z, Complex.exp z]

/-- Complex smoothness of `expGraphMap`. -/
lemma contMDiff_expGraphMap :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ expGraphMap := by
  rw [contMDiff_pi_module_iff]
  intro i
  fin_cases i
  · exact contMDiff_id
  · simpa [expGraphMap] using Complex.contDiff_exp.contMDiff

/-- Complex analytic embedding `ℂ ⟶ ℂ²` given by the exponential graph `z ↦ (z, exp z)`. -/
@[expose] noncomputable def complexExpGraphHom :
    holomorphicLocallyRingedSpace ℂ ℂ ⟶
      holomorphicLocallyRingedSpace (Fin 2 → ℂ) (Fin 2 → ℂ) :=
  ChartedSpace.locallyRingedSpaceMap expGraphMap contMDiff_expGraphMap

/-- `complexExpGraphHom` as a morphism of `ComplexAnalyticSpace`s. -/
@[expose] noncomputable def complexExpGraphAnalyticHom :
    ComplexAnalyticSpace.ofManifold ℂ ℂ ⟶
      ComplexAnalyticSpace.ofManifold (Fin 2 → ℂ) (Fin 2 → ℂ) where
  toLRSHom := complexExpGraphHom
  over_spec := _root_.AlgebraicGeometry.locallyRingedSpaceMap_comp_holomorphicToSpecComplex
    expGraphMap contMDiff_expGraphMap

/-- The underlying map `expGraphMap` of `complexExpGraphAnalyticHom` is a topological embedding. -/
theorem isEmbedding_expGraphMap : Topology.IsEmbedding expGraphMap := by
  refine Function.LeftInverse.isEmbedding (f := fun v : Fin 2 → ℂ ↦ v 0)
    (fun _ ↦ rfl) (continuous_apply 0) ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact Complex.continuous_exp]

@[simp]
private lemma complexExpGraphHom_base_apply (z : ℂ) :
    complexExpGraphHom.base z = expGraphMap z := rfl

private lemma dense_range_expGraph :
    Dense (Set.range (complexExpGraphHom ≫ complexAffineSpaceComparison 2).base) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  obtain ⟨_, ⟨P, rfl⟩, hxP, hPU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU x hxU
  have hP0 : P ≠ 0 := fun h0 ↦ by
    subst h0; dsimp only at hxP; rw [PrimeSpectrum.basicOpen_zero] at hxP; exact hxP
  have hex : ∃ z : ℂ, MvPolynomial.eval ![z, Complex.exp z] P ≠ 0 := by
    by_contra hAll; push Not at hAll; exact hP0 (mvPolynomial_eval_exp_eq_zero hAll)
  obtain ⟨z, hz⟩ := hex
  refine ⟨(complexExpGraphHom ≫ complexAffineSpaceComparison 2).base z, hPU ?_, ⟨z, rfl⟩⟩
  change P ∉ ((complexAffineSpaceComparison 2).base (expGraphMap z)).asIdeal
  rwa [mem_asIdeal_complexAffineSpaceComparison_base]

private lemma eval_eval₂_fin2 (a t : ℂ) (H : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.C a, Polynomial.X] H).eval t =
      MvPolynomial.eval ![a, t] H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
  | mul_X p i hp => fin_cases i <;> simp [hp]

private lemma exists_eval_ne_zero_and_ne_exp {H : MvPolynomial (Fin 2) ℂ} (hH : H ≠ 0) :
    ∃ a b : ℂ, MvPolynomial.eval ![a, b] H ≠ 0 ∧ b ≠ Complex.exp a := by
  have ha : ∃ a : ℂ, MvPolynomial.eval ![a, Complex.exp a] H ≠ 0 := by
    by_contra hAll; push Not at hAll; exact hH (mvPolynomial_eval_exp_eq_zero hAll)
  obtain ⟨a, ha_ne⟩ := ha
  let q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.C a, Polynomial.X] H
  have hq0 : q ≠ 0 := fun h0 ↦ ha_ne <| by
    have h1 := eval_eval₂_fin2 a (Complex.exp a) H
    change q.eval (Complex.exp a) = MvPolynomial.eval ![a, Complex.exp a] H at h1
    rw [h0, Polynomial.eval_zero] at h1; exact h1.symm
  have hinf : (Set.univ \ (↑q.roots.toFinset ∪ {Complex.exp a} : Set ℂ)).Infinite :=
    Set.infinite_univ.sdiff ((q.roots.toFinset.finite_toSet).union (Set.finite_singleton _))
  obtain ⟨b, hb⟩ := hinf.nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots', ne_eq, Set.mem_singleton_iff, not_or, not_and, true_and] at hb
  exact ⟨a, b, fun h0 ↦ hb.1 hq0 ((eval_eval₂_fin2 a b H).trans h0), hb.2⟩

/-- **Negative `[Nontrivial]` Theorem (`y = exp(x)` on `ℂ²`)**: the holomorphic graph embedding
`z ↦ (z, exp z)` inside `𝔸²_ℂ` is NOT an algebraic analytic locus in `Spec ℂ[X, Y]`. -/
theorem not_isAlgebraicAnalyticLocus_expGraph :
    ¬ IsAlgebraicAnalyticLocus
      (Spec (.of (MvPolynomial (Fin 2) ℂ)))
      (ComplexAnalyticSpace.ofManifold (Fin 2 → ℂ) (Fin 2 → ℂ))
      (complexAffineSpaceComparison 2)
      (isComplexAnalyticComparison_spec_mvPolynomial 2)
      (holomorphicLocallyRingedSpace ℂ ℂ)
      complexExpGraphHom := by
  rintro ⟨N, _, _, _, g, _, hgI, N_an, ι_N, hN, e, he⟩
  have hsub :
      Set.range (complexExpGraphHom ≫ complexAffineSpaceComparison 2).base ⊆ Set.range g.base := by
    rintro _ ⟨z, rfl⟩
    exact ⟨ι_N.base (e.hom.base z), congrArg (fun φ : holomorphicLocallyRingedSpace ℂ ℂ ⟶
      (Spec (.of (MvPolynomial (Fin 2) ℂ))).toLocallyRingedSpace ↦ φ.base z) he⟩
  have hdense : Dense (Set.range g.base) := dense_range_expGraph.mono hsub
  have hOpen : IsOpen (Set.range g.base) := by
    rw [← coborder_inter_closure (s := Set.range g.base), hdense.closure_eq, Set.inter_univ]
    exact hgI.isLocallyClosed_range.isOpen_coborder
  obtain ⟨x₀, hx₀⟩ : (Set.range g.base).Nonempty := ⟨_, hsub ⟨(0 : ℂ), rfl⟩⟩
  obtain ⟨_, ⟨H, rfl⟩, hx₀H, hHU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hOpen x₀ hx₀
  have hH0 : H ≠ 0 := fun h0 ↦ by
    subst h0; dsimp only at hx₀H; rw [PrimeSpectrum.basicOpen_zero] at hx₀H; exact hx₀H
  obtain ⟨a, b, hab_ne, hb_ne⟩ := exists_eval_ne_zero_and_ne_exp hH0
  let xPt : Spec (.of (MvPolynomial (Fin 2) ℂ)) := (complexAffineSpaceComparison 2).base ![a, b]
  obtain ⟨n, hn⟩ : xPt ∈ Set.range g.base := hHU <| by
    change H ∉ xPt.asIdeal; rwa [mem_asIdeal_complexAffineSpaceComparison_base]
  have hxPt_max : xPt.asIdeal.IsMaximal := by
    rw [show xPt.asIdeal = RingHom.ker (MvPolynomial.eval ![a, b]) from
      Ideal.ext (mem_asIdeal_complexAffineSpaceComparison_base 2 ![a, b])]
    exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨MvPolynomial.C c, MvPolynomial.eval_C c⟩
  have hn_closed : n ∈ closedPoints N := by
    rw [mem_closedPoints_iff, show ({n} : Set N) = g.base ⁻¹' {xPt} from Set.ext fun m ↦ by
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨fun hm ↦ hm ▸ hn, fun hm ↦ hgI.isEmbedding.injective (hm.trans hn.symm)⟩]
    exact ((PrimeSpectrum.isClosed_singleton_iff_isMaximal xPt).mpr hxPt_max).preimage g.continuous
  obtain ⟨⟨topEquiv, htop_eq⟩⟩ := hN.topComparison
  let y : N_an.carrier :=
    topEquiv.symm ((Scheme.Analytification.toClosedPointsEquiv (K := ℂ) (X := N)).symm
      ⟨n, hn_closed⟩)
  have hy_base : ι_N.base y = n := (htop_eq y).trans <| by
    rw [Homeomorph.apply_symm_apply]
    exact Scheme.Analytification.toScheme_toClosedPointsEquiv_symm ⟨n, hn_closed⟩
  let z : ℂ := e.inv.base y
  have hz_pt : (complexExpGraphHom ≫ complexAffineSpaceComparison 2).base z = xPt := by
    refine (congrArg (fun φ : holomorphicLocallyRingedSpace ℂ ℂ ⟶
      (Spec (.of (MvPolynomial (Fin 2) ℂ))).toLocallyRingedSpace ↦ φ.base z) he.symm).trans ?_
    have hey : e.hom.base z = y := congrArg (fun φ : N_an.toLocallyRingedSpace ⟶
      N_an.toLocallyRingedSpace ↦ φ.base y) e.inv_hom_id
    change g.base (ι_N.base (e.hom.base z)) = xPt
    rw [hey, hy_base, hn]
  have hmem0 : (MvPolynomial.X 0 - MvPolynomial.C z : MvPolynomial (Fin 2) ℂ) ∈ xPt.asIdeal := by
    rw [← hz_pt]; change MvPolynomial.X 0 - MvPolynomial.C z ∈
      ((complexAffineSpaceComparison 2).base (complexExpGraphHom.base z)).asIdeal
    rw [complexExpGraphHom_base_apply, mem_asIdeal_complexAffineSpaceComparison_base]
    simp [expGraphMap]
  have hmem1 : (MvPolynomial.X 1 - MvPolynomial.C (Complex.exp z) :
      MvPolynomial (Fin 2) ℂ) ∈ xPt.asIdeal := by
    rw [← hz_pt]; change MvPolynomial.X 1 - MvPolynomial.C (Complex.exp z) ∈
      ((complexAffineSpaceComparison 2).base (complexExpGraphHom.base z)).asIdeal
    rw [complexExpGraphHom_base_apply, mem_asIdeal_complexAffineSpaceComparison_base]
    simp [expGraphMap]
  rw [mem_asIdeal_complexAffineSpaceComparison_base] at hmem0 hmem1
  exact hb_ne ((sub_eq_zero.mp (by simpa using hmem1)).trans
    (congrArg Complex.exp (sub_eq_zero.mp (by simpa using hmem0)).symm))

/-- Inclusion `ℂ[X₀] →+* ℂ[X₀, X₁]` sending the unique variable to `X₀`. -/
@[expose] noncomputable def projFirstRingHom :
    CommRingCat.of (MvPolynomial (Fin 1) ℂ) ⟶ CommRingCat.of (MvPolynomial (Fin 2) ℂ) :=
  CommRingCat.ofHom (MvPolynomial.rename Fin.castSucc).toRingHom

/-- Projection `Spec ℂ[X₀, X₁] ⟶ Spec ℂ[X₀]` onto the first coordinate over `Spec ℂ`. -/
@[expose] noncomputable def affineTwoToOneProj :
    Spec (.of (MvPolynomial (Fin 2) ℂ)) ⟶ Spec (.of (MvPolynomial (Fin 1) ℂ)) :=
  Spec.map projFirstRingHom

/-- `affineTwoToOneProj` is a morphism over `Spec ℂ`. -/
instance instIsOverAffineTwoToOneProj : affineTwoToOneProj.IsOver (Spec (.of ℂ)) where
  comp_over := by
    rw [specOverSpec_over, specOverSpec_over]
    change Spec.map projFirstRingHom ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) =
      Spec.map (CommRingCat.ofHom MvPolynomial.C)
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext c : 1
    simp [projFirstRingHom]

/-- Holomorphic identification `ℂ ⟶ ℂ¹` (`z ↦ ![z]`) used as the proper base projection for the
exponential graph counterexample. -/
@[expose] noncomputable def complexExpProjHom :
    holomorphicLocallyRingedSpace ℂ ℂ ⟶
      holomorphicLocallyRingedSpace (Fin 1 → ℂ) (Fin 1 → ℂ) :=
  ChartedSpace.locallyRingedSpaceMap (fun z : ℂ ↦ ![z])
    (by
      rw [contMDiff_pi_module_iff]
      intro i
      rw [Subsingleton.elim i 0]
      exact contMDiff_id)

/-- `complexExpProjHom` as a morphism of `ComplexAnalyticSpace`s. -/
@[expose] noncomputable def complexExpProjAnalyticHom :
    ComplexAnalyticSpace.ofManifold ℂ ℂ ⟶
      ComplexAnalyticSpace.ofManifold (Fin 1 → ℂ) (Fin 1 → ℂ) where
  toLRSHom := complexExpProjHom
  over_spec := _root_.AlgebraicGeometry.locallyRingedSpaceMap_comp_holomorphicToSpecComplex _ _

private lemma isProperMap_complexExpProjHom : IsProperMap complexExpProjHom.base := by
  let h : ℂ ≃ₜ (Fin 1 → ℂ) :=
    { toFun := fun z ↦ ![z]
      invFun := fun v ↦ v 0
      left_inv := fun z ↦ rfl
      right_inv := fun v ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
      continuous_toFun := continuous_pi fun i ↦ by
        rw [Subsingleton.elim i 0]; exact continuous_id
      continuous_invFun := continuous_apply 0 }
  change IsProperMap h
  exact h.isProperMap

private lemma inv_comp_complexAffineSpaceComparison_c_app_top (n : ℕ) :
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ))).inv ≫
      (complexAffineSpaceComparison n).c.app (op ⊤) = mvPolynomialEvalSectionHom n :=
  (Iso.inv_comp_eq (Scheme.ΓSpecIso (.of (MvPolynomial (Fin n) ℂ)))).mpr
    (complexAffineSpaceComparison_c_app_top n)

private lemma complexExpGraphHom_comp_projFirst :
    complexExpGraphHom ≫ complexAffineSpaceComparison 2 ≫ affineTwoToOneProj.toLRSHom =
      complexExpProjHom ≫ complexAffineSpaceComparison 1 := by
  let Z : LocallyRingedSpace.{0} := holomorphicLocallyRingedSpace ℂ ℂ
  apply (specLRSHomEquiv Z (.of (MvPolynomial (Fin 1) ℂ))).symm.injective
  rw [← Category.assoc]
  change (specLRSHomEquiv Z (.of (MvPolynomial (Fin 1) ℂ))).symm
      ((complexExpGraphHom ≫ complexAffineSpaceComparison 2) ≫
        (Spec.map projFirstRingHom).toLRSHom) =
    (specLRSHomEquiv Z (.of (MvPolynomial (Fin 1) ℂ))).symm
      (complexExpProjHom ≫ complexAffineSpaceComparison 1)
  rw [specLRSHomEquiv_naturality_right_symm, specLRSHomEquiv_naturality_left_symm,
    specLRSHomEquiv_naturality_left_symm, specLRSHomEquiv_symm_eq, specLRSHomEquiv_symm_eq]
  refine CommRingCat.hom_ext (RingHom.ext fun Q ↦ Subtype.ext (funext fun ⟨z, _⟩ ↦ ?_))
  have h2 := congrArg (fun φ : CommRingCat.of (MvPolynomial (Fin 2) ℂ) ⟶
      (holomorphicLocallyRingedSpace (Fin 2 → ℂ) (Fin 2 → ℂ)).presheaf.obj (op ⊤) ↦
        (φ.hom (projFirstRingHom.hom Q)).1 ⟨expGraphMap z, trivial⟩)
    (inv_comp_complexAffineSpaceComparison_c_app_top 2)
  have h1 := congrArg (fun φ : CommRingCat.of (MvPolynomial (Fin 1) ℂ) ⟶
      (holomorphicLocallyRingedSpace (Fin 1 → ℂ) (Fin 1 → ℂ)).presheaf.obj (op ⊤) ↦
        (φ.hom Q).1 ⟨![z], trivial⟩)
    (inv_comp_complexAffineSpaceComparison_c_app_top 1)
  refine h2.trans (Eq.trans ?_ h1.symm)
  rw [mvPolynomialEvalSectionHom_apply, mvPolynomialEvalSectionHom_apply]
  change MvPolynomial.eval (expGraphMap z) (MvPolynomial.rename Fin.castSucc Q) =
    MvPolynomial.eval ![z] Q
  rw [MvPolynomial.eval_rename]
  exact congrArg (fun v ↦ MvPolynomial.eval v Q)
    (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)

/-- **Negative `[Nontrivial]` Bi-Algebraicity Counterexample (`y = exp(x)` over `𝔸¹_ℂ`)**:
for `S = 𝔸¹_ℂ` and `M₁ = M₂ = 𝔸²_ℂ`, the holomorphic graph embedding `complexExpGraphAnalyticHom`
is a proper-over-`𝔸¹_ℂ` topological embedding commuting with `affineTwoToOneProj` that is NOT a
bi-algebraic analytic locus. -/
theorem not_isBialgebraicAnalyticLocus_expGraph :
    Nontrivial (Spec (.of (MvPolynomial (Fin 1) ℂ))).carrier ∧
    IsEmbedding complexExpGraphAnalyticHom.toLRSHom.base ∧
    IsProperMap complexExpProjAnalyticHom.toLRSHom.base ∧
    complexExpGraphAnalyticHom.toLRSHom ≫ complexAffineSpaceComparison 2 ≫
        affineTwoToOneProj.toLRSHom =
      complexExpProjAnalyticHom.toLRSHom ≫ complexAffineSpaceComparison 1 ∧
    ¬ IsBialgebraicAnalyticLocus
      (Spec (.of (MvPolynomial (Fin 1) ℂ)))
      (ComplexAnalyticSpace.ofManifold (Fin 1 → ℂ) (Fin 1 → ℂ))
      (complexAffineSpaceComparison 1)
      (isComplexAnalyticComparison_spec_mvPolynomial 1)
      (Spec (.of (MvPolynomial (Fin 2) ℂ)))
      (Spec (.of (MvPolynomial (Fin 2) ℂ)))
      affineTwoToOneProj affineTwoToOneProj
      (ComplexAnalyticSpace.ofManifold (Fin 2 → ℂ) (Fin 2 → ℂ))
      (ComplexAnalyticSpace.ofManifold (Fin 2 → ℂ) (Fin 2 → ℂ))
      (complexAffineSpaceComparison 2)
      (complexAffineSpaceComparison 2)
      (isComplexAnalyticComparison_spec_mvPolynomial 2)
      (isComplexAnalyticComparison_spec_mvPolynomial 2)
      (ComplexAnalyticSpace.ofManifold ℂ ℂ)
      complexExpProjAnalyticHom complexExpGraphAnalyticHom complexExpGraphAnalyticHom := by
  refine ⟨?_, isEmbedding_expGraphMap, isProperMap_complexExpProjHom,
    complexExpGraphHom_comp_projFirst, fun hbi ↦ ?_⟩
  · let q₀ : PrimeSpectrum (MvPolynomial (Fin 1) ℂ) :=
      ⟨RingHom.ker (MvPolynomial.eval ![0]), RingHom.ker_isPrime _⟩
    let q₁ : PrimeSpectrum (MvPolynomial (Fin 1) ℂ) :=
      ⟨RingHom.ker (MvPolynomial.eval ![1]), RingHom.ker_isPrime _⟩
    refine ⟨q₀, q₁, fun h ↦ ?_⟩
    have hmem : MvPolynomial.X 0 ∈ q₀.asIdeal := by simp [q₀]
    rw [h] at hmem
    simp [q₁] at hmem
  · exact not_isAlgebraicAnalyticLocus_expGraph hbi.isAlgebraicAnalyticLocus_left

end BaseCasesAndWitnesses

end AlgebraicGeometry

end PaperLib
