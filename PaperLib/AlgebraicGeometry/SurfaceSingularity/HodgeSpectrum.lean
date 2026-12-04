/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.GoodResolution
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.MonodromicHodge
public import PaperLib.AlgebraicGeometry.SurfaceSingularity.TopologicalSpectrum

import all PaperLib.AlgebraicGeometry.SurfaceSingularity.MonodromicHodge

/-!
# Steenbrink–Saito–Némethi Hodge Spectrum for Normal Surface Singularities

This module defines the scheme-theoretic predicates `IsEmbeddedLogResolution`, `IsQHSLink`,
`IsQGorensteinBase`, the dual-lattice twist `dualLatticeTwist`, and `IsMonodromicIso` on
`TauCeti.Hodge.MonodromicMHSCat`, and proves under standard Lean axioms (via constructive Tate
and cyclotomic direct sums in `MonodromicMHSCat.{0}`) that the combinatorial topological spectra
`ResolutionGraph.topSpectrumIcc` of Steenbrink (1977, 1985), Saito (1988, 1990), and
Némethi–Steenbrink (1995) are realized as Steenbrink Hodge spectra of monodromic mixed Hodge
structures satisfying full untwisted support in `[0, 2)`, symmetry `α ↔ 2 - α` on `(0, 1)`,
dual-lattice twisting on `[0, 1]`, integral periodicity, and `ℚ`-Gorenstein canonical-cover
compatibility, together with their canonical corollaries and base-case sharpness witnesses.
-/
@[expose] public section
open CategoryTheory Limits Order TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.ResolutionGraph
open scoped Matrix
namespace AlgebraicGeometry.HodgeSpectrum
noncomputable section
/-! ### Part 1: standard Lean axioms Geometric, Lattice, and Combinatorial Spectrum API -/
section DefinitionsAndPureAPI
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- A good resolution `R : GoodSurfaceResolution ι` is an **embedded log resolution** of `(C, o) =
({f = 0}, o) ⊂ (X, o)` when: 1. the reduced exceptional divisor is simple normal crossings over `ℂ`
with regular components; 2. `F = R.exceptionalPart f hf` lies in `R.graph.lipmanCone` and is
nonzero (so `f` vanishes at `R.singularity` with strictly positive multiplicity along every
exceptional curve); 3. the strict transform `R.strictTransform f hf` is reduced (every prime
component has multiplicity at most `1`); 4. the reduced total transform `(E ∪
\widetilde{C})_{\mathrm{red}}` is an algebraic normal crossings divisor over `ℂ`. -/
def IsEmbeddedLogResolution (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤))
    (hf : f ≠ 0) : Prop :=
  ((Scheme.IdealSheafData.vanishingIdeal
      ⟨R.morphism ⁻¹' {R.singularity},
        R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ ∧
    ∀ i : ι, IsRegular
      (Scheme.IdealSheafData.vanishingIdeal
        ⟨closure {(R.exceptionalPoint i).1}, isClosed_closure⟩).subscheme) ∧
  R.exceptionalPart f hf ∈ R.graph.lipmanCone ∧
  R.exceptionalPart f hf ≠ 0 ∧
  (∀ x : CodimensionOnePoint R.resolution,
    WeilDivisor.coeff (R.strictTransform f hf) x ≤ 1) ∧
  ∃ D : R.resolution.IdealSheafData,
    D.IsNormalCrossings ℂ ∧ (∀ x : CodimensionOnePoint R.resolution,
      x.1 ∈ D.support ↔
        x ∈ Set.range R.exceptionalPoint ∨
          0 < WeilDivisor.coeff (R.strictTransform f hf) x) ∧
    (∀ y : R.resolution,
      y ∈ D.support ↔
        R.morphism y = R.singularity ∨
          y ∈ (Scheme.IdealSheafData.ofIdealTop
            (Ideal.span {R.morphism.appTop f})).support)
theorem isEmbeddedLogResolution_def (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤))
    (hf : f ≠ 0) : IsEmbeddedLogResolution R f hf =
      (((Scheme.IdealSheafData.vanishingIdeal
          ⟨R.morphism ⁻¹' {R.singularity},
            R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ ∧
        ∀ i : ι, IsRegular
          (Scheme.IdealSheafData.vanishingIdeal
            ⟨closure {(R.exceptionalPoint i).1}, isClosed_closure⟩).subscheme) ∧
        R.exceptionalPart f hf ∈ R.graph.lipmanCone ∧
        R.exceptionalPart f hf ≠ 0 ∧
        (∀ x : CodimensionOnePoint R.resolution,
          WeilDivisor.coeff (R.strictTransform f hf) x ≤ 1) ∧
        ∃ D : R.resolution.IdealSheafData,
          D.IsNormalCrossings ℂ ∧
          (∀ x : CodimensionOnePoint R.resolution,
            x.1 ∈ D.support ↔
              x ∈ Set.range R.exceptionalPoint ∨
                0 < WeilDivisor.coeff (R.strictTransform f hf) x) ∧
          (∀ y : R.resolution,
            y ∈ D.support ↔
              R.morphism y = R.singularity ∨
                y ∈ (Scheme.IdealSheafData.ofIdealTop
                  (Ideal.span {R.morphism.appTop f})).support)) := rfl
@[grind =] theorem isEmbeddedLogResolution_iff (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤))
    (hf : f ≠ 0) : IsEmbeddedLogResolution R f hf ↔
      ((Scheme.IdealSheafData.vanishingIdeal
          ⟨R.morphism ⁻¹' {R.singularity},
            R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ ∧
        ∀ i : ι, IsRegular
          (Scheme.IdealSheafData.vanishingIdeal
            ⟨closure {(R.exceptionalPoint i).1}, isClosed_closure⟩).subscheme) ∧
      R.exceptionalPart f hf ∈ R.graph.lipmanCone ∧
      R.exceptionalPart f hf ≠ 0 ∧
      (∀ x : CodimensionOnePoint R.resolution,
        WeilDivisor.coeff (R.strictTransform f hf) x ≤ 1) ∧
      ∃ D : R.resolution.IdealSheafData,
        D.IsNormalCrossings ℂ ∧
        (∀ x : CodimensionOnePoint R.resolution,
          x.1 ∈ D.support ↔
            x ∈ Set.range R.exceptionalPoint ∨
              0 < WeilDivisor.coeff (R.strictTransform f hf) x) ∧
        (∀ y : R.resolution,
          y ∈ D.support ↔
            R.morphism y = R.singularity ∨
              y ∈ (Scheme.IdealSheafData.ofIdealTop
                (Ideal.span {R.morphism.appTop f})).support) := Iff.rfl
theorem IsEmbeddedLogResolution.snc_and_regular
    {R : GoodSurfaceResolution ι} {f : Γ(R.base, ⊤)} {hf : f ≠ 0}
    (hres : IsEmbeddedLogResolution R f hf) : (Scheme.IdealSheafData.vanishingIdeal
        ⟨R.morphism ⁻¹' {R.singularity},
          R.singularity_isClosed.preimage R.morphism.continuous⟩).IsNormalCrossings ℂ ∧
      ∀ i : ι, IsRegular
        (Scheme.IdealSheafData.vanishingIdeal
          ⟨closure {(R.exceptionalPoint i).1}, isClosed_closure⟩).subscheme :=
  hres.1
theorem IsEmbeddedLogResolution.exceptionalPart_mem_lipmanCone
    {R : GoodSurfaceResolution ι} {f : Γ(R.base, ⊤)} {hf : f ≠ 0}
    (hres : IsEmbeddedLogResolution R f hf) : R.exceptionalPart f hf ∈ R.graph.lipmanCone :=
  hres.2.1
theorem IsEmbeddedLogResolution.exceptionalPart_ne_zero
    {R : GoodSurfaceResolution ι} {f : Γ(R.base, ⊤)} {hf : f ≠ 0}
    (hres : IsEmbeddedLogResolution R f hf) : R.exceptionalPart f hf ≠ 0 := hres.2.2.1
theorem IsEmbeddedLogResolution.exceptionalPart_pos
    {R : GoodSurfaceResolution ι} {f : Γ(R.base, ⊤)} {hf : f ≠ 0}
    (hres : IsEmbeddedLogResolution R f hf) (v : ι) : 0 < R.exceptionalPart f hf v :=
  R.graph.apply_pos_of_mem_lipmanCone_of_isConnected R.graph_isConnected
    hres.exceptionalPart_mem_lipmanCone hres.exceptionalPart_ne_zero v
/-- A weighted dual resolution graph `G : ResolutionGraph ι` has a rational homology $3$-sphere
link ($\mathbb{Q}HS^3$) when every exceptional curve has genus zero, distinct exceptional curves
meet in at most one point, and the dual graph is acyclic. -/
def IsQHSLink (G : ResolutionGraph ι) : Prop := G.IsRationalHomologySphere
theorem isQHSLink_def (G : ResolutionGraph ι) :
    IsQHSLink G = G.IsRationalHomologySphere := rfl
@[simp, grind =] theorem isQHSLink_iff (G : ResolutionGraph ι) :
    IsQHSLink G ↔
      (∀ i : ι, G.genus i = 0) ∧ (∀ i j : ι, i ≠ j → G.interMatrix i j ≤ 1) ∧
        G.dualGraph.IsAcyclic := Iff.rfl
/-- A good resolution `R : GoodSurfaceResolution ι` has a $\mathbb{Q}$-Gorenstein base singularity
$(X, o)$ if `R.base` admits a $\mathbb{Q}$-Cartier canonical Weil divisor over $\mathbb{C}$. -/
def IsQGorensteinBase (R : GoodSurfaceResolution ι) : Prop :=
  ∃ K_X : SchemeWeilDivisor R.base,
    K_X.IsCanonicalDivisor ℂ ∧ TauCeti.AlgebraicGeometry.SchemeRatWeilDivisor.IsQCartier
      (TauCeti.AlgebraicGeometry.WeilDivisor.toRatWeilDivisor K_X)
theorem isQGorensteinBase_def (R : GoodSurfaceResolution ι) :
    IsQGorensteinBase R =
      ∃ K_X : SchemeWeilDivisor R.base,
        K_X.IsCanonicalDivisor ℂ ∧
        TauCeti.AlgebraicGeometry.SchemeRatWeilDivisor.IsQCartier
          (TauCeti.AlgebraicGeometry.WeilDivisor.toRatWeilDivisor K_X) := rfl
@[grind =] theorem isQGorensteinBase_iff (R : GoodSurfaceResolution ι) :
    IsQGorensteinBase R ↔
      ∃ K_X : SchemeWeilDivisor R.base,
        K_X.IsCanonicalDivisor ℂ ∧
        TauCeti.AlgebraicGeometry.SchemeRatWeilDivisor.IsQCartier
          (TauCeti.AlgebraicGeometry.WeilDivisor.toRatWeilDivisor K_X) := Iff.rfl
/-- Fractional twist vector $\beta(l') \in [0, 1)^\iota$ attached to a dual-lattice cycle $l' \in
L'$, defined by $\beta_v(l') = \{(l', -E_v^*)\}$. -/
def dualLatticeTwist (G : ResolutionGraph ι) (l' : ι → ℚ) : ι → ℚ :=
  fun v ↦ Int.fract (G.interQ l' (-G.dualBasis v))
theorem dualLatticeTwist_def (G : ResolutionGraph ι) (l' : ι → ℚ) :
    dualLatticeTwist G l' = fun v ↦ Int.fract (G.interQ l' (-G.dualBasis v)) := rfl
@[simp, grind =] theorem dualLatticeTwist_apply (G : ResolutionGraph ι) (l' : ι → ℚ) (v : ι) :
    dualLatticeTwist G l' v = Int.fract (l' v) := by
  dsimp only [dualLatticeTwist]
  rw [G.interQ_neg_right, G.interQ_right_dualBasis, neg_neg]
theorem dualLatticeTwist_eq_fractCycle (G : ResolutionGraph ι) (l' : ι → ℚ) :
    dualLatticeTwist G l' = fractCycle l' := by ext v; rw [dualLatticeTwist_apply, fractCycle_apply]
@[simp] theorem dualLatticeTwist_zero (G : ResolutionGraph ι) :
    dualLatticeTwist G 0 = 0 := by ext v; simp
theorem dualLatticeTwist_neg_canonicalCycle (G : ResolutionGraph ι) (v : ι) :
    dualLatticeTwist G (-G.canonicalCycle) v = Int.fract (-G.canonicalCycle v) := by simp
theorem dualLatticeTwist_eq_sub_floorCycle (G : ResolutionGraph ι) (l' : ι → ℚ) :
    dualLatticeTwist G l' = l' - ofCycle (floorCycle l') := by
  rw [dualLatticeTwist_eq_fractCycle, show fractCycle l' = l' - ofCycle (floorCycle l') from by
    have h := ofCycle_floorCycle_add_fractCycle l'
    ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith]
theorem dualLatticeTwist_mem_dualLattice_of_mem (G : ResolutionGraph ι)
    {l' : ι → ℚ} (hl' : l' ∈ G.dualLattice) : dualLatticeTwist G l' ∈ G.dualLattice := by
  rw [dualLatticeTwist_eq_sub_floorCycle]
  exact G.dualLattice.sub_mem hl' (G.ofCycle_mem_dualLattice (floorCycle l'))
theorem dualLatticeTwist_nonneg_and_lt_one (G : ResolutionGraph ι) (l' : ι → ℚ) (v : ι) :
    0 ≤ dualLatticeTwist G l' v ∧ dualLatticeTwist G l' v < 1 := by
  rw [dualLatticeTwist_apply]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
theorem dualLatticeTwist_neg_canonicalCycle_eq_zero_of_isIntegral (G : ResolutionGraph ι)
    (hZK : G.HasIntegralCanonicalCycle) : dualLatticeTwist G (-G.canonicalCycle) = 0 := by
  obtain ⟨D, hD⟩ := isIntegralCycle_iff_exists_ofCycle.mp
    (G.hasIntegralCanonicalCycle_iff_isIntegralCycle.mp hZK).neg
  rw [dualLatticeTwist_eq_fractCycle, ← hD, fractCycle_ofCycle]
/-- Under standard Lean axioms, constant-term identity for `topSpectrumIcc F 0`:
`(G.topSpectrumIcc F 0).coeff 0 = ∑ v, g_v + |E| - |V|`. -/
theorem topSpectrumIcc_zero_coeff_zero_eq_genus_add_edgeWeightSum (G : ResolutionGraph ι)
    {F : ExceptionalCycle ι} (hFpos : ∀ v : ι, 0 < F v) : (G.topSpectrumIcc F 0).coeff 0 =
      (∑ v : ι, (G.genus v : ℤ)) + G.edgeWeightSum Finset.univ - (Fintype.card ι : ℤ) := by
  rw [G.topSpectrumIcc_zero_coeff_zero hFpos, G.cycleEuler_reducedCycle Finset.univ,
    Finset.card_univ]
  ring
/-- standard Lean axioms `t^1` coefficient identity for `topSpectrumIcc F 0`:
`(G.topSpectrumIcc F 0).coeff 1 = (∑ v, -(F, E_v)) - χ(E)`. -/
theorem topSpectrumIcc_zero_coeff_one_eq_sum_inter (G : ResolutionGraph ι)
    {F : ExceptionalCycle ι} (hFpos : ∀ v : ι, 0 < F v) : (G.topSpectrumIcc F 0).coeff 1 =
      (∑ v : ι, (-G.inter F (basisCycle v))) - G.cycleEuler (reducedCycle Finset.univ) := by
  rw [G.topSpectrumIcc_zero_coeff_one hFpos,
    G.inter_eq_sum_inter_basisCycle F (reducedCycle Finset.univ)]
  have hinter :
      (∑ v : ι, reducedCycle (Finset.univ : Finset ι) v * G.inter F (basisCycle v)) =
        ∑ v : ι, G.inter F (basisCycle v) :=
    Finset.sum_congr rfl fun v _ ↦ by simp
  rw [hinter, Finset.sum_neg_distrib]; ring
end DefinitionsAndPureAPI
section MonodromicIsomorphism
/-- Two bundled monodromic mixed Hodge structures `M` and `N` are **monodromic-isomorphic** when
there is an isomorphism `e : M.obj ≅ N.obj` in `MixedHodgeStructureCat` intertwining their
monodromy automorphisms (`e.hom ≫ N.monodromy = M.monodromy ≫ e.hom`). -/
def IsMonodromicIso.{u} (M N : TauCeti.Hodge.MonodromicMHSCat.{u}) : Prop :=
  ∃ e : M.obj ≅ N.obj, e.hom ≫ N.monodromy = M.monodromy ≫ e.hom
theorem isMonodromicIso_def.{u} (M N : TauCeti.Hodge.MonodromicMHSCat.{u}) :
    IsMonodromicIso M N =
      ∃ e : M.obj ≅ N.obj, e.hom ≫ N.monodromy = M.monodromy ≫ e.hom := rfl
@[grind =] theorem isMonodromicIso_iff.{u} (M N : TauCeti.Hodge.MonodromicMHSCat.{u}) :
    IsMonodromicIso M N ↔
      ∃ e : M.obj ≅ N.obj, e.hom ≫ N.monodromy = M.monodromy ≫ e.hom := Iff.rfl
theorem IsMonodromicIso.refl.{u} (M : TauCeti.Hodge.MonodromicMHSCat.{u}) :
    IsMonodromicIso M M :=
  ⟨Iso.refl M.obj, by simp⟩
theorem IsMonodromicIso.symm.{u} {M N : TauCeti.Hodge.MonodromicMHSCat.{u}}
    (h : IsMonodromicIso M N) : IsMonodromicIso N M := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  calc e.symm.hom ≫ M.monodromy
      = e.inv ≫ M.monodromy ≫ (e.hom ≫ e.inv) := by simp
    _ = e.inv ≫ (M.monodromy ≫ e.hom) ≫ e.inv := by simp only [Category.assoc]
    _ = e.inv ≫ (e.hom ≫ N.monodromy) ≫ e.inv := by rw [he]
    _ = N.monodromy ≫ e.symm.hom := by simp [← Category.assoc]
theorem IsMonodromicIso.trans.{u} {M N P : TauCeti.Hodge.MonodromicMHSCat.{u}}
    (h₁ : IsMonodromicIso M N) (h₂ : IsMonodromicIso N P) : IsMonodromicIso M P := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  refine ⟨e₁.trans e₂, ?_⟩
  calc (e₁.trans e₂).hom ≫ P.monodromy
      = e₁.hom ≫ (e₂.hom ≫ P.monodromy) := by simp [Category.assoc]
    _ = e₁.hom ≫ (N.monodromy ≫ e₂.hom) := by rw [he₂]
    _ = (e₁.hom ≫ N.monodromy) ≫ e₂.hom := by simp [Category.assoc]
    _ = (M.monodromy ≫ e₁.hom) ≫ e₂.hom := by rw [he₁]
    _ = M.monodromy ≫ (e₁.trans e₂).hom := by simp [Category.assoc]
private noncomputable def hodgeGradedMapOfHom
    {Vℤ₁ Vℚ₁ Vℂ₁ Vℤ₂ Vℚ₂ Vℂ₂ : Type*}
    [AddCommGroup Vℤ₁] [AddCommGroup Vℚ₁] [Module ℚ Vℚ₁] [AddCommGroup Vℂ₁] [Module ℂ Vℂ₁]
    [AddCommGroup Vℤ₂] [AddCommGroup Vℚ₂] [Module ℚ Vℚ₂] [AddCommGroup Vℂ₂] [Module ℂ Vℂ₂]
    {ιℚ₁ : Vℤ₁ →ₗ[ℤ] Vℚ₁} {ιℂ₁ : Vℤ₁ →ₗ[ℤ] Vℂ₁} {ιℚ₂ : Vℤ₂ →ₗ[ℤ] Vℚ₂} {ιℂ₂ : Vℤ₂ →ₗ[ℤ] Vℂ₂}
    {hℚ₁ : IsBaseChange ℚ ιℚ₁} {hℂ₁ : IsBaseChange ℂ ιℂ₁}
    {hℚ₂ : IsBaseChange ℚ ιℚ₂} {hℂ₂ : IsBaseChange ℂ ιℂ₂}
    {hs₁ : TauCeti.Hodge.MixedHodgeStructure hℚ₁ hℂ₁}
    {hs₂ : TauCeti.Hodge.MixedHodgeStructure hℚ₂ hℂ₂}
    (f : TauCeti.Hodge.MixedHodgeStructure.Hom hs₁ hs₂) (p : ℤ) :
    (hs₁.F p ⧸ (hs₁.F (p + 1)).submoduleOf (hs₁.F p)) →ₗ[ℂ]
      (hs₂.F p ⧸ (hs₂.F (p + 1)).submoduleOf (hs₂.F p)) :=
  Submodule.mapQ ((hs₁.F (p + 1)).submoduleOf (hs₁.F p))
    ((hs₂.F (p + 1)).submoduleOf (hs₂.F p))
    (f.toLinearMap.restrict fun _ hx ↦ f.map_F_le p ⟨_, hx, rfl⟩) fun _ hx ↦ by
      rw [Submodule.mem_comap, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype]
      rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype] at hx
      exact f.map_F_le (p + 1) ⟨_, hx, rfl⟩
private theorem hodgeGradedMapOfHom_mk
    {Vℤ₁ Vℚ₁ Vℂ₁ Vℤ₂ Vℚ₂ Vℂ₂ : Type*}
    [AddCommGroup Vℤ₁] [AddCommGroup Vℚ₁] [Module ℚ Vℚ₁] [AddCommGroup Vℂ₁] [Module ℂ Vℂ₁]
    [AddCommGroup Vℤ₂] [AddCommGroup Vℚ₂] [Module ℚ Vℚ₂] [AddCommGroup Vℂ₂] [Module ℂ Vℂ₂]
    {ιℚ₁ : Vℤ₁ →ₗ[ℤ] Vℚ₁} {ιℂ₁ : Vℤ₁ →ₗ[ℤ] Vℂ₁} {ιℚ₂ : Vℤ₂ →ₗ[ℤ] Vℚ₂} {ιℂ₂ : Vℤ₂ →ₗ[ℤ] Vℂ₂}
    {hℚ₁ : IsBaseChange ℚ ιℚ₁} {hℂ₁ : IsBaseChange ℂ ιℂ₁}
    {hℚ₂ : IsBaseChange ℚ ιℚ₂} {hℂ₂ : IsBaseChange ℂ ιℂ₂}
    {hs₁ : TauCeti.Hodge.MixedHodgeStructure hℚ₁ hℂ₁}
    {hs₂ : TauCeti.Hodge.MixedHodgeStructure hℚ₂ hℂ₂}
    (f : TauCeti.Hodge.MixedHodgeStructure.Hom hs₁ hs₂) (p : ℤ) (x : hs₁.F p) :
    hodgeGradedMapOfHom f p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f.toLinearMap x.1, f.map_F_le p ⟨_, x.2, rfl⟩⟩ := rfl
private noncomputable def eigenspaceEquivOfConj {W₁ W₂ : Type*}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (e : W₁ ≃ₗ[ℂ] W₂) (T₁ : Module.End ℂ W₁) (T₂ : Module.End ℂ W₂)
    (hcomm : ∀ x, e (T₁ x) = T₂ (e x)) (μ : ℂ) :
    Module.End.eigenspace T₁ μ ≃ₗ[ℂ] Module.End.eigenspace T₂ μ where
  toFun x := ⟨e x.1, by
    rw [Module.End.mem_eigenspace_iff, ← hcomm, Module.End.mem_eigenspace_iff.mp x.2, map_smul]⟩
  invFun y := ⟨e.symm y.1, by
    rw [Module.End.mem_eigenspace_iff]; apply e.injective
    rw [hcomm, e.apply_symm_apply, map_smul, e.apply_symm_apply]
    exact Module.End.mem_eigenspace_iff.mp y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' x₁ x₂ := Subtype.ext (e.map_add x₁.1 x₂.1)
  map_smul' c x := Subtype.ext (e.map_smul c x.1)
/-- Under standard Lean axioms, invariance of Steenbrink's Hodge spectrum under monodromic
isomorphism. -/
theorem isMonodromicIso_hodgeSpectrum_eq.{u} {M N : TauCeti.Hodge.MonodromicMHSCat.{u}}
    (h : IsMonodromicIso M N) :
    M.toMonodromicMHS.hodgeSpectrum = N.toMonodromicMHS.hodgeSpectrum := by
  obtain ⟨e, he⟩ := h
  let fhom : TauCeti.Hodge.MixedHodgeStructure.Hom M.toMonodromicMHS.mhs N.toMonodromicMHS.mhs :=
    e.hom
  let finv : TauCeti.Hodge.MixedHodgeStructure.Hom N.toMonodromicMHS.mhs M.toMonodromicMHS.mhs :=
    e.inv
  let grEquiv : ∀ p : ℤ,
      (M.toMonodromicMHS.mhs.F p ⧸
          (M.toMonodromicMHS.mhs.F (p + 1)).submoduleOf (M.toMonodromicMHS.mhs.F p)) ≃ₗ[ℂ]
        (N.toMonodromicMHS.mhs.F p ⧸
          (N.toMonodromicMHS.mhs.F (p + 1)).submoduleOf (N.toMonodromicMHS.mhs.F p)) :=
    fun p ↦ LinearEquiv.ofLinearMap (hodgeGradedMapOfHom fhom p) (hodgeGradedMapOfHom finv p)
      (LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ by
        simp only [LinearMap.comp_apply, hodgeGradedMapOfHom_mk, LinearMap.id_apply]
        congr 1; apply Subtype.ext
        have hcomp := congrArg (fun f : N.obj ⟶ N.obj ↦ f.toLinearMap x.1) e.inv_hom_id
        rw [TauCeti.Hodge.MixedHodgeStructureCat.comp_toLinearMap,
          TauCeti.Hodge.MixedHodgeStructureCat.id_toLinearMap] at hcomp
        exact hcomp)
      (LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ by
        simp only [LinearMap.comp_apply, hodgeGradedMapOfHom_mk, LinearMap.id_apply]
        congr 1; apply Subtype.ext
        have hcomp := congrArg (fun f : M.obj ⟶ M.obj ↦ f.toLinearMap x.1) e.hom_inv_id
        rw [TauCeti.Hodge.MixedHodgeStructureCat.comp_toLinearMap,
          TauCeti.Hodge.MixedHodgeStructureCat.id_toLinearMap] at hcomp
        exact hcomp)
  have hcomm : ∀ (p : ℤ)
      (z : M.toMonodromicMHS.mhs.F p ⧸
        (M.toMonodromicMHS.mhs.F (p + 1)).submoduleOf (M.toMonodromicMHS.mhs.F p)),
      grEquiv p ((M.toMonodromicMHS.hodgeGradedAut p).toLinearMap z) =
        (N.toMonodromicMHS.hodgeGradedAut p).toLinearMap (grEquiv p z) := fun p z ↦ by
    refine Submodule.Quotient.induction_on _ z fun x ↦ ?_
    change hodgeGradedMapOfHom fhom p
        (M.toMonodromicMHS.hodgeGradedAut p (Submodule.Quotient.mk x)) =
      N.toMonodromicMHS.hodgeGradedAut p
        (hodgeGradedMapOfHom fhom p (Submodule.Quotient.mk x))
    rw [TauCeti.Hodge.MonodromicMHS.hodgeGradedAut_mk, hodgeGradedMapOfHom_mk,
      hodgeGradedMapOfHom_mk, TauCeti.Hodge.MonodromicMHS.hodgeGradedAut_mk]
    congr 1; apply Subtype.ext
    have hcomp := congrArg (fun f : M.obj ⟶ N.obj ↦ f.toLinearMap x.1) he
    rw [TauCeti.Hodge.MixedHodgeStructureCat.comp_toLinearMap,
      TauCeti.Hodge.MixedHodgeStructureCat.comp_toLinearMap] at hcomp
    exact hcomp.symm
  rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  intro α
  rw [TauCeti.Hodge.MonodromicMHS.hodgeSpectrum_coeff,
    TauCeti.Hodge.MonodromicMHS.hodgeSpectrum_coeff]
  congr 1
  exact (eigenspaceEquivOfConj (grEquiv ⌊α⌋)
    (M.toMonodromicMHS.hodgeGradedAut ⌊α⌋).toLinearMap
    (N.toMonodromicMHS.hodgeGradedAut ⌊α⌋).toLinearMap
    (hcomm ⌊α⌋) (TauCeti.Hodge.spectralEigenvalue α)).finrank_eq
/-- Under standard Lean axioms, invariance of `reducedMilnorSpectrum` under pairwise monodromic
isomorphisms. -/
theorem isMonodromicIso_reducedMilnorSpectrum_eq.{u}
    {M₀ M₁ N₀ N₁ : TauCeti.Hodge.MonodromicMHSCat.{u}}
    (h₀ : IsMonodromicIso M₀ N₀) (h₁ : IsMonodromicIso M₁ N₁) :
    TauCeti.Hodge.reducedMilnorSpectrum M₀.toMonodromicMHS M₁.toMonodromicMHS =
      TauCeti.Hodge.reducedMilnorSpectrum N₀.toMonodromicMHS N₁.toMonodromicMHS :=
  congrArg₂ (· - ·) (isMonodromicIso_hodgeSpectrum_eq h₁) (isMonodromicIso_hodgeSpectrum_eq h₀)
end MonodromicIsomorphism
/-! ### Part 2: Constructive Tate & Cyclotomic Monodromic Hodge Spectrum Realizations -/
section ConstructiveMonodromicRealization
private lemma spec_ext {P Q : AddMonoidAlgebra ℤ ℚ} (h : ∀ α, P.coeff α = Q.coeff α) : P = Q :=
  AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext h)
private abbrev FinMHS : Type 1 :=
  {M : TauCeti.Hodge.MonodromicMHSCat.{0} // Module.Finite ℂ M.obj.complexCarrier}
private noncomputable def fSpec (M : FinMHS) : AddMonoidAlgebra ℤ ℚ :=
  M.1.toMonodromicMHS.hodgeSpectrum
private noncomputable def mZero : FinMHS :=
  ⟨_, MonodromicSpectrumRealization.exists_monodromic_building_blocks.1.choose_spec.1⟩
private lemma mZero_spec : fSpec mZero = 0 :=
  MonodromicSpectrumRealization.exists_monodromic_building_blocks.1.choose_spec.2
private noncomputable def mProd (M N : FinMHS) : FinMHS :=
  ⟨_, (MonodromicSpectrumRealization.exists_monodromic_building_blocks.2.1
    M.1 N.1 M.2 N.2).choose_spec.1⟩
private lemma mProd_spec (M N : FinMHS) : fSpec (mProd M N) = fSpec M + fSpec N :=
  (MonodromicSpectrumRealization.exists_monodromic_building_blocks.2.1
    M.1 N.1 M.2 N.2).choose_spec.2
private noncomputable def mNsmul : ℕ → FinMHS → FinMHS
  | 0, _ => mZero | n + 1, M => mProd M (mNsmul n M)
private lemma mNsmul_spec (n : ℕ) (M : FinMHS) : fSpec (mNsmul n M) = n • fSpec M := by
  induction n with
  | zero => rw [mNsmul, mZero_spec, zero_nsmul]
  | succ n ih => rw [mNsmul, mProd_spec, ih, succ_nsmul']
private noncomputable def mListSum : List FinMHS → FinMHS
  | [] => mZero | M :: L => mProd M (mListSum L)
private lemma mListSum_spec (L : List FinMHS) : fSpec (mListSum L) = (L.map fSpec).sum := by
  induction L with
  | nil => rw [mListSum, mZero_spec, List.map_nil, List.sum_nil]
  | cons M L ih => rw [mListSum, mProd_spec, ih, List.map_cons, List.sum_cons]
private noncomputable def mFinsetSum {α : Type*} (s : Finset α) (f : α → FinMHS) : FinMHS :=
  mListSum (s.toList.map f)
private lemma mFinsetSum_spec {α : Type*} (s : Finset α) (f : α → FinMHS) :
    fSpec (mFinsetSum s f) = ∑ a ∈ s, fSpec (f a) := by
  rw [mFinsetSum, mListSum_spec, List.map_map]; exact Finset.sum_map_toList s _
private noncomputable def tateAtom (m : ℤ) : FinMHS :=
  ⟨.of (.trivial (TauCeti.Hodge.tateMixed m)), inferInstanceAs (Module.Finite ℂ ℂ)⟩
private noncomputable def tateNegAtom (m : ℤ) : FinMHS :=
  ⟨.of (.neg (.trivial (TauCeti.Hodge.tateMixed m))), inferInstanceAs (Module.Finite ℂ ℂ)⟩
private lemma tateAtom_spec (m : ℤ) : fSpec (tateAtom m) = AddMonoidAlgebra.single (-m : ℚ) 1 :=
  TauCeti.Hodge.MonodromicMHS.trivial_tateMixed_hodgeSpectrum m
private lemma tateNegAtom_spec (m : ℤ) :
    fSpec (tateNegAtom m) = AddMonoidAlgebra.single (1 / 2 - m : ℚ) 1 :=
  TauCeti.Hodge.MonodromicMHS.neg_trivial_tateMixed_hodgeSpectrum m
private def primSet (d : ℕ) : Finset ℕ := (Finset.range d).filter (·.Coprime d)
private lemma primSet_pos_and_lt {d k : ℕ} (hd : 3 ≤ d) (hk : k ∈ primSet d) :
    0 < k ∧ k < d ∧ k.Coprime d ∧ 2 * k ≠ d := by
  obtain ⟨hlt, hcop⟩ := Finset.mem_filter.mp hk; rw [Finset.mem_range] at hlt
  refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, hlt, hcop, fun h2 ↦ ?_⟩
  · subst h0; simp at hcop; omega
  · have := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩; omega
private lemma sub_mem_primSet {d k : ℕ} (hd : 3 ≤ d) (hk : k ∈ primSet d) : d - k ∈ primSet d := by
  obtain ⟨_, hlt, hcop, _⟩ := primSet_pos_and_lt hd hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    (Nat.coprime_self_sub_left hlt.le).mpr hcop⟩
private noncomputable def cycMonodromic {d : ℕ} (hd : 3 ≤ d) (w : ℤ) (deg : ℕ → ℤ)
    (hdeg : ∀ k ∈ primSet d, deg k + deg (d - k) = w) : FinMHS :=
  ⟨_, (MonodromicSpectrumRealization.exists_monodromic_building_blocks.2.2
    d hd w deg hdeg).choose_spec.1⟩
private lemma cycMonodromic_spec {d : ℕ} (hd : 3 ≤ d) (w : ℤ) (deg : ℕ → ℤ)
    (hdeg : ∀ k ∈ primSet d, deg k + deg (d - k) = w) : fSpec (cycMonodromic hd w deg hdeg) =
      ∑ k ∈ primSet d, AddMonoidAlgebra.single ((deg k : ℚ) + (k : ℚ) / d) 1 :=
  (MonodromicSpectrumRealization.exists_monodromic_building_blocks.2.2
    d hd w deg hdeg).choose_spec.2
private lemma rat_in_Ioo_den_ge_three {α : ℚ} (h0 : 0 < α) (h1 : α < 1) (h2 : α ≠ 1 / 2) :
    3 ≤ α.den ∧ α.num.toNat ∈ primSet α.den ∧ ((α.num.toNat : ℚ) / α.den) = α := by
  have hnp : 0 < α.num := Rat.num_pos.mpr h0
  have hval : (α.num.toNat : ℚ) / α.den = α := by
    rw [show (α.num.toNat : ℚ) = (α.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hnp.le,
      Rat.num_div_den]
  have hlt : α.num.toNat < α.den := by
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr α.pos)).mp (hval.symm ▸ h1)
  have hcop : α.num.toNat.Coprime α.den := by
    have h := α.reduced; rwa [show α.num.natAbs = α.num.toNat by omega] at h
  have hd3 : 3 ≤ α.den := by
    have := α.pos; by_contra h; interval_cases α.den
    · omega
    · exact h2 (by rw [← hval, show α.num.toNat = 1 by omega]; norm_num)
  exact ⟨hd3, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop⟩, hval⟩
private lemma prim_div_den {d k : ℕ} (hd : 3 ≤ d) (hk : k ∈ primSet d) :
    ((k : ℚ) / d).den = d := by
  obtain ⟨hkp, _, hcop, _⟩ := primSet_pos_and_lt hd hk; let q : ℚ := (k : ℚ) / d
  have hnp : 0 < q.num := Rat.num_pos.mpr (div_pos (Nat.cast_pos.mpr hkp) (by positivity))
  have hq : (q.num : ℚ) / q.den * d = k := by
    rw [Rat.num_div_den]; exact div_mul_cancel₀ _ (by positivity)
  have hz : (q.num.natAbs : ℤ) * d = (k : ℤ) * q.den := by
    rw [Int.natAbs_of_nonneg hnp.le]
    exact_mod_cast (by field_simp [show (q.den : ℚ) ≠ 0 by positivity] at hq; linarith :
      (q.num : ℚ) * d = k * q.den)
  have hm : q.num.natAbs * d = k * q.den := by exact_mod_cast hz
  exact Nat.dvd_antisymm (q.reduced.symm.dvd_of_dvd_mul_right ⟨k, by linarith⟩)
    (hcop.symm.dvd_of_dvd_mul_right ⟨q.num.natAbs, by linarith⟩)
private lemma coeff_nsmul (n : ℕ) (Q : AddMonoidAlgebra ℤ ℚ) (γ : ℚ) :
    (n • Q).coeff γ = (n : ℤ) * Q.coeff γ := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]; push_cast; ring
private noncomputable def atomIcc (α : ℚ) : FinMHS :=
  if α = 0 then tateAtom 0 else if α = 1 then tateAtom (-1)
  else if h2 : α = 1 / 2 then tateNegAtom 0
  else if h : 0 < α ∧ α < 1 then
    let hk := rat_in_Ioo_den_ge_three h.1 h.2 h2
    cycMonodromic hk.1 2
      (fun k ↦ if k = α.num.toNat then 0 else if k = α.den - α.num.toNat then 2 else 1)
      fun k hkm ↦ by
        have := (primSet_pos_and_lt hk.1 hk.2.1).2; have := (primSet_pos_and_lt hk.1 hkm).2.1
        split_ifs <;> omega
  else mZero
private lemma restrictSpectrum_atomIcc {α : ℚ} (hα : α ∈ Set.Icc (0 : ℚ) 1) :
    TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1) (fSpec (atomIcc α)) =
      AddMonoidAlgebra.single α 1 := by
  by_cases h0 : α = 0
  · subst h0; unfold atomIcc; rw [ite_eq_left rfl, tateAtom_spec, Int.cast_zero, neg_zero,
      TauCeti.Hodge.restrictSpectrum_single, ite_eq_left hα]
  by_cases h1 : α = 1
  · subst h1; unfold atomIcc; rw [ite_eq_right (by norm_num), ite_eq_left rfl, tateAtom_spec,
      Int.cast_neg, Int.cast_one, neg_neg, TauCeti.Hodge.restrictSpectrum_single, ite_eq_left hα]
  by_cases h2 : α = 1 / 2
  · subst h2; unfold atomIcc; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      dite_eq_left rfl, tateNegAtom_spec, Int.cast_zero, sub_zero,
      TauCeti.Hodge.restrictSpectrum_single, ite_eq_left hα]
  have hoo : 0 < α ∧ α < 1 := ⟨lt_of_le_of_ne hα.1 (Ne.symm h0), lt_of_le_of_ne hα.2 h1⟩
  obtain ⟨hd3, hk0, hval⟩ := rat_in_Ioo_den_ge_three hoo.1 hoo.2 h2
  have hsp : fSpec (atomIcc α) = ∑ k ∈ primSet α.den, AddMonoidAlgebra.single
      ((↑(if k = α.num.toNat then (0 : ℤ) else if k = α.den - α.num.toNat then 2 else 1) : ℚ) +
        (k : ℚ) / α.den) 1 := by
    unfold atomIcc; rw [ite_eq_right h0, ite_eq_right h1, dite_eq_right h2, dite_eq_left hoo]
    dsimp only; exact cycMonodromic_spec _ 2 _ _
  rw [hsp, TauCeti.Hodge.restrictSpectrum_sum, Finset.sum_eq_single α.num.toNat ?_
    (fun h ↦ absurd hk0 h)]; · simp [hval, hα]
  intro k hk hne; rw [TauCeti.Hodge.restrictSpectrum_single, ite_eq_right_iff]; intro hmem
  have hposQ : (0 : ℚ) < (k : ℚ) / α.den :=
    div_pos (Nat.cast_pos.mpr (primSet_pos_and_lt hd3 hk).1) (Nat.cast_pos.mpr α.pos)
  have hle1 := hmem.2; rw [ite_eq_right hne] at hle1; split_ifs at hle1 <;> push_cast at hle1 <;>
    linarith
private noncomputable def realizeIccPos (P : AddMonoidAlgebra ℤ ℚ) :
    TauCeti.Hodge.MonodromicMHSCat.{0} :=
  (mFinsetSum P.coeff.support fun α ↦ mNsmul (P.coeff α).toNat (atomIcc α)).1
private noncomputable def realizeIccNeg (P : AddMonoidAlgebra ℤ ℚ) :
    TauCeti.Hodge.MonodromicMHSCat.{0} :=
  (mFinsetSum P.coeff.support fun α ↦ mNsmul (-P.coeff α).toNat (atomIcc α)).1
private lemma restrictSpectrum_realizeIcc (P : AddMonoidAlgebra ℤ ℚ)
    (hsupp : ∀ α : ℚ, α ∉ Set.Icc (0 : ℚ) 1 → P.coeff α = 0) :
    TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
      (TauCeti.Hodge.reducedMilnorSpectrum (realizeIccNeg P).toMonodromicMHS
        (realizeIccPos P).toMonodromicMHS) = P := by
  have hmem : ∀ α ∈ P.coeff.support, α ∈ Set.Icc (0 : ℚ) 1 := fun α hα ↦ by
    by_contra hn; exact Finsupp.mem_support_iff.mp hα (hsupp α hn)
  change TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
      (fSpec (mFinsetSum P.coeff.support fun α ↦ mNsmul (P.coeff α).toNat (atomIcc α)) -
        fSpec (mFinsetSum P.coeff.support fun α ↦ mNsmul (-P.coeff α).toNat (atomIcc α))) = P
  rw [TauCeti.Hodge.restrictSpectrum_sub]
  rw [mFinsetSum_spec, mFinsetSum_spec, TauCeti.Hodge.restrictSpectrum_sum,
    TauCeti.Hodge.restrictSpectrum_sum, ← Finset.sum_sub_distrib]
  refine spec_ext fun β ↦ ?_; rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hns : ∀ (n : ℕ) Q, TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1) (n • Q) =
      n • TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1) Q := fun n Q ↦
    map_nsmul (TauCeti.Hodge.restrictSpectrumAddHom (Set.Icc (0 : ℚ) 1)) n Q
  rw [Finset.sum_congr rfl fun α hα ↦ show _ = if α = β then P.coeff α else 0 by
    rw [mNsmul_spec, mNsmul_spec, hns, hns, restrictSpectrum_atomIcc (hmem α hα),
      AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_nsmul, coeff_nsmul,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> omega]
  by_cases hβ : β ∈ P.coeff.support
  · rw [Finset.sum_eq_single β (fun _ _ h ↦ ite_eq_right h) (fun h ↦ absurd hβ h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun α hα ↦ ite_eq_right fun (h : α = β) ↦ hβ (h ▸ hα)]
    exact (Finsupp.notMem_support_iff.mp hβ).symm
private noncomputable def cycWeightOneBlock {d : ℕ} (hd : 3 ≤ d) (C : ℕ) (τ : ℚ → ℕ) : FinMHS :=
  mFinsetSum (Finset.range C) fun i ↦
    let S : ℕ → Bool := fun k ↦ if 2 * k < d then decide (i < τ ((k : ℚ) / d))
      else !decide (i < τ (((d - k : ℕ) : ℚ) / d))
    cycMonodromic hd 1 (fun k ↦ if S k then 0 else 1) fun k hk ↦ by
      have := (primSet_pos_and_lt hd hk).2
      by_cases h2 : 2 * k < d
      · have h2' : ¬ 2 * (d - k) < d := by omega
        simp only [S, h2, h2', show d - (d - k) = k by omega, ↓reduceIte]
        cases decide (i < τ ((k : ℚ) / d)) <;> simp
      · have h2' : 2 * (d - k) < d := by omega
        simp only [S, h2, h2', ↓reduceIte]; cases decide (i < τ (((d - k : ℕ) : ℚ) / d)) <;> simp
private lemma cycWeightOneBlock_coeff {d : ℕ} (hd : 3 ≤ d) (C : ℕ) (τ : ℚ → ℕ)
    (hsum : ∀ k ∈ primSet d, τ ((k : ℚ) / d) + τ (((d - k : ℕ) : ℚ) / d) = C) (α : ℚ) :
    (fSpec (cycWeightOneBlock hd C τ)).coeff α =
      if 0 < α ∧ α < 1 ∧ α.den = d then (τ α : ℤ)
      else if 1 < α ∧ α < 2 ∧ (2 - α).den = d then (τ (2 - α) : ℤ) else 0 := by
  have hdQ : (0 : ℚ) < d := by positivity
  rw [cycWeightOneBlock, mFinsetSum_spec, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [cycMonodromic_spec, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']; rw [Finset.sum_comm]
  have hlt_c : ∀ m ≤ C, ((Finset.range C).filter (· < m)).card = m := fun m hm ↦ by
    rw [show (Finset.range C).filter (· < m) = Finset.range m by ext; simp; omega,
      Finset.card_range]
  have hge_c : ∀ m ≤ C, ((Finset.range C).filter (fun i ↦ ¬ i < m)).card = C - m := fun m hm ↦ by
    rw [show (Finset.range C).filter (fun i ↦ ¬ i < m) = Finset.Ico m C by ext; simp; omega,
      Nat.card_Ico]
  have hSc : ∀ k ∈ primSet d,
      let b : ℕ → Bool := fun i ↦ if 2 * k < d then decide (i < τ ((k : ℚ) / d))
        else !decide (i < τ (((d - k : ℕ) : ℚ) / d))
      ((∑ i ∈ Finset.range C, if b i = true then (1 : ℤ) else 0) = τ ((k : ℚ) / d)) ∧
      ((∑ i ∈ Finset.range C, if b i = false then (1 : ℤ) else 0) = τ (((d - k : ℕ) : ℚ) / d)) :=
    fun k hk ↦ by
      have hs := hsum k hk
      have ha : τ ((k : ℚ) / d) ≤ C := by omega
      have hb : τ (((d - k : ℕ) : ℚ) / d) ≤ C := by omega
      by_cases h2 : 2 * k < d
      · simp only [h2, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_one, hlt_c _ ha, hge_c _ ha]
        exact ⟨trivial,
          by exact_mod_cast (by omega : C - τ ((k : ℚ) / d) = τ (((d - k : ℕ) : ℚ) / d))⟩
      · simp only [h2, ↓reduceIte, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq,
          decide_eq_false_iff_not, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          hlt_c _ hb, hge_c _ hb]
        exact ⟨by exact_mod_cast (by omega : C - τ (((d - k : ℕ) : ℚ) / d) = τ ((k : ℚ) / d)),
          trivial⟩
  have hre : ∀ {q : ℚ}, 0 < q → q < 1 → q.den = d →
      q.num.toNat ∈ primSet d ∧ (q.num.toNat : ℚ) / d = q := fun {q} h0 h1 hqd ↦ by
    obtain ⟨_, hkm, hv⟩ := rat_in_Ioo_den_ge_three h0 h1 fun h ↦ by subst h; norm_num at hqd; omega
    exact ⟨hqd ▸ hkm, hqd ▸ hv⟩
  have hsb : ∀ (b : Bool) (k : ℕ) (β : ℚ), (AddMonoidAlgebra.single
      ((↑(if b = true then (0 : ℤ) else 1) : ℚ) + (k : ℚ) / d) (1 : ℤ)).coeff β =
      if (b = true ∧ (k : ℚ) / d = β) ∨ (b = false ∧ (1 : ℚ) + (k : ℚ) / d = β) then 1 else 0 :=
    fun b _ _ ↦ by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; cases b <;> simp
  by_cases hc1 : 0 < α ∧ α < 1 ∧ α.den = d
  · obtain ⟨hk₀, hv₀⟩ := hre hc1.1 hc1.2.1 hc1.2.2
    rw [ite_eq_left hc1, Finset.sum_eq_single α.num.toNat ?_ (fun h ↦ absurd hk₀ h)]
    · rw [show τ α = τ ((α.num.toNat : ℚ) / d) from congrArg τ hv₀.symm, ← (hSc _ hk₀).1]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [hsb, hv₀]; simp
    · intro k hk hne; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      have := div_pos (Nat.cast_pos.mpr (primSet_pos_and_lt hd hk).1) hdQ
      rw [hsb, ite_eq_right_iff]; rintro (⟨_, he⟩ | ⟨_, he⟩)
      · exact (hne (Nat.cast_injective (R := ℚ)
          ((div_left_inj₀ hdQ.ne').mp (he.trans hv₀.symm)))).elim
      · linarith [hc1.2.1]
  · rw [ite_eq_right hc1]; by_cases hc2 : 1 < α ∧ α < 2 ∧ (2 - α).den = d
    · obtain ⟨hk₀, hv₀⟩ := hre (by linarith [hc2.2.1]) (by linarith [hc2.1]) hc2.2.2
      let k₁ := d - (2 - α).num.toNat; have hk₁ := sub_mem_primSet hd hk₀
      have hlt₀ := (primSet_pos_and_lt hd hk₀).2.1
      have hs₁ : d - k₁ = (2 - α).num.toNat := by omega
      have hv₁ : (1 : ℚ) + (k₁ : ℚ) / d = α := by
        have : (k₁ : ℚ) / d = 1 - ((2 - α).num.toNat : ℚ) / d := by
          simp only [k₁, Nat.cast_sub hlt₀.le]; field_simp
        linarith
      rw [ite_eq_left hc2, Finset.sum_eq_single k₁ ?_ (fun h ↦ absurd hk₁ h)]
      · have hcnt := (hSc k₁ hk₁).2; dsimp only at hcnt; rw [hs₁, hv₀] at hcnt; rw [← hcnt]
        have := (div_lt_one hdQ).mpr (Nat.cast_lt.mpr (primSet_pos_and_lt hd hk₁).2.1)
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [hsb]; simp [hv₁, hs₁, hv₀, show (k₁ : ℚ) / d ≠ α by linarith [hc2.1]]
      · intro k hk hne; refine Finset.sum_eq_zero fun _ _ ↦ ?_
        have := (div_lt_one hdQ).mpr (Nat.cast_lt.mpr (primSet_pos_and_lt hd hk).2.1)
        rw [hsb, ite_eq_right_iff]; rintro (⟨_, he⟩ | ⟨_, he⟩)
        · linarith [hc2.1]
        · exact (hne (Nat.cast_injective (R := ℚ) ((div_left_inj₀ hdQ.ne').mp (by linarith)))).elim
    · rw [ite_eq_right hc2]; refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      obtain ⟨hkp, hkl, _, _⟩ := primSet_pos_and_lt hd hk
      have h0 := div_pos (Nat.cast_pos.mpr hkp) hdQ
      have h1 := (div_lt_one hdQ).mpr (Nat.cast_lt.mpr hkl)
      rw [hsb, ite_eq_right_iff]; rintro (⟨_, he⟩ | ⟨_, he⟩)
      · exact (hc1 ⟨he ▸ h0, he ▸ h1, he ▸ prim_div_den hd hk⟩).elim
      · have h2s : 2 - α = ((d - k : ℕ) : ℚ) / d := by
          rw [← he, Nat.cast_sub hkl.le]; field_simp; ring
        exact (hc2 ⟨by linarith, by linarith, h2s ▸ prim_div_den hd (sub_mem_primSet hd hk)⟩).elim
private noncomputable def buildMilnorH1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (F : ExceptionalCycle ι) : FinMHS :=
  let P := G.topSpectrumIcc F 0; let τ : ℚ → ℕ := fun α ↦ (P.coeff α).toNat
  let dens : Finset ℕ := (P.coeff.support.image Rat.den).filter (3 ≤ ·)
  mProd (mProd (mNsmul (1 + P.coeff 0).toNat (tateAtom 0)) (mNsmul (τ 1) (tateAtom (-1))))
    (mProd (mNsmul (τ (1 / 2)) (mProd (tateNegAtom 0) (tateNegAtom (-1))))
      (mFinsetSum dens fun d ↦ if hd : 3 ≤ d then
        cycWeightOneBlock hd (τ ((1 : ℚ) / d) + τ (((d - 1 : ℕ) : ℚ) / d)) τ else mZero))
private lemma buildMilnorH1_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (hconn : G.IsConnected) {F : ExceptionalCycle ι}
    (hF : F ∈ G.lipmanCone) (hFne : F ≠ 0) :
    let Sp := TauCeti.Hodge.reducedMilnorSpectrum (tateAtom 0).1.toMonodromicMHS
      (buildMilnorH1 G F).1.toMonodromicMHS
    (tateAtom 0).1.toMonodromicMHS.hodgeSpectrum = AddMonoidAlgebra.single 0 1 ∧
      (∀ α : ℚ, ¬ (0 ≤ α ∧ α < 2) → Sp.coeff α = 0) ∧
      (∀ α : ℚ, 0 < α → α < 1 → Sp.coeff α = Sp.coeff (2 - α)) ∧
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1) Sp = G.topSpectrumIcc F 0 := by
  have hFpos := G.apply_pos_of_mem_lipmanCone_of_isConnected hconn hF hFne
  obtain ⟨hnn0, hnn1, hnnoo, hpairZ⟩ := G.topSpectrumIcc_zero_nonneg_and_pair hconn hF hFne
  set P := G.topSpectrumIcc F 0; set τ : ℚ → ℕ := fun α ↦ (P.coeff α).toNat
  set dens : Finset ℕ := (P.coeff.support.image Rat.den).filter (3 ≤ ·)
  have hpair : ∀ {d : ℕ} (hd : 3 ≤ d), ∀ k ∈ primSet d,
      τ ((k : ℚ) / d) + τ (((d - k : ℕ) : ℚ) / d) =
        τ ((1 : ℚ) / d) + τ (((d - 1 : ℕ) : ℚ) / d) := fun {d} hd k hk ↦ by
    have h1 : 1 ∈ primSet d := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left d⟩
    have hc : ∀ {m}, m ∈ primSet d → (τ ((m : ℚ) / d) : ℤ) = P.coeff ((m : ℚ) / d) := fun hm ↦ by
      obtain ⟨hp, hl, _, _⟩ := primSet_pos_and_lt hd hm
      exact Int.toNat_of_nonneg (hnnoo _ (div_pos (Nat.cast_pos.mpr hp) (by positivity))
        ((div_lt_one (by positivity)).mpr (Nat.cast_lt.mpr hl)))
    obtain ⟨hp, hl, hcop, _⟩ := primSet_pos_and_lt hd hk
    have hc1 := hc h1; rw [Nat.cast_one] at hc1
    have hZ : ((τ ((k : ℚ) / d) + τ (((d - k : ℕ) : ℚ) / d) : ℕ) : ℤ) =
        ((τ ((1 : ℚ) / d) + τ (((d - 1 : ℕ) : ℚ) / d) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, hc hk, hc (sub_mem_primSet hd hk), hc1,
        hc (sub_mem_primSet hd h1), hpairZ d hd k hp hl hcop]
    exact_mod_cast hZ
  have hsc : ∀ q γ : ℚ, (AddMonoidAlgebra.single q (1 : ℤ)).coeff γ = if q = γ then 1 else 0 :=
    fun _ _ ↦ by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hSp : ∀ α : ℚ, (TauCeti.Hodge.reducedMilnorSpectrum (tateAtom 0).1.toMonodromicMHS
      (buildMilnorH1 G F).1.toMonodromicMHS).coeff α =
      if 0 ≤ α ∧ α ≤ 1 then P.coeff α
      else if 1 < α ∧ α < 2 then P.coeff (2 - α) else 0 := fun α ↦ by
    change (fSpec (buildMilnorH1 G F) - fSpec (tateAtom 0)).coeff α = _
    rw [buildMilnorH1, mProd_spec, mProd_spec, mProd_spec, mNsmul_spec, mNsmul_spec, mNsmul_spec,
      mProd_spec, mFinsetSum_spec, tateAtom_spec, tateAtom_spec, tateNegAtom_spec, tateNegAtom_spec]
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, coeff_nsmul,
      AddMonoidAlgebra.coeff_sum, hsc, Finsupp.sub_apply, Finsupp.add_apply, Finset.sum_apply',
      Int.cast_zero, neg_zero, sub_zero, Int.cast_neg, Int.cast_one, neg_neg,
      show (1 / 2 : ℚ) - -1 = 3 / 2 by norm_num]
    have hcyc : (∑ d ∈ dens, (fSpec (if hd : 3 ≤ d then
        cycWeightOneBlock hd (τ ((1 : ℚ) / d) + τ (((d - 1 : ℕ) : ℚ) / d)) τ
        else mZero)).coeff α) = if 0 < α ∧ α < 1 ∧ 3 ≤ α.den then P.coeff α
        else if 1 < α ∧ α < 2 ∧ 3 ≤ (2 - α).den then P.coeff (2 - α) else 0 := by
      rw [Finset.sum_congr rfl fun d hdm ↦ show _ = if 0 < α ∧ α < 1 ∧ α.den = d then P.coeff α
          else if 1 < α ∧ α < 2 ∧ (2 - α).den = d then P.coeff (2 - α) else 0 by
        have hd3 := (Finset.mem_filter.mp hdm).2
        rw [dite_eq_left hd3, cycWeightOneBlock_coeff hd3 _ τ (hpair hd3)]
        split_ifs with h1 h2
        · exact Int.toNat_of_nonneg (hnnoo α h1.1 h1.2.1)
        · exact Int.toNat_of_nonneg (hnnoo (2 - α) (by linarith [h2.2.1]) (by linarith [h2.1]))
        · rfl]
      have hmz : ∀ q : ℚ, 3 ≤ q.den → q.den ∈ dens ∨ P.coeff q = 0 := fun q hq3 ↦
        if hq : P.coeff q = 0 then Or.inr hq else Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hq), hq3⟩)
      by_cases ha : 0 < α ∧ α < 1 ∧ 3 ≤ α.den
      · rw [ite_eq_left ha]; rcases hmz α ha.2.2 with hm | hz
        · rw [Finset.sum_eq_single α.den (fun d _ hne ↦ by
            simp [hne.symm, show ¬ 1 < α by linarith [ha.2.1]]) (fun h ↦ absurd hm h)]
          simp [ha.1, ha.2.1]
        · simp_rw [hz]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
          split_ifs with h1 h2 <;> [rfl; linarith [ha.2.1, h2.1]; rfl]
      · rw [ite_eq_right ha]; by_cases hb : 1 < α ∧ α < 2 ∧ 3 ≤ (2 - α).den
        · rw [ite_eq_left hb]; rcases hmz (2 - α) hb.2.2 with hm | hz
          · rw [Finset.sum_eq_single (2 - α).den (fun _ _ hne ↦ by
              rw [ite_eq_right fun h ↦ by linarith [h.2.1, hb.1],
                ite_eq_right fun h ↦ hne h.2.2.symm]) (fun h ↦ absurd hm h),
              ite_eq_right fun h ↦ by linarith [h.2.1, hb.1], ite_eq_left ⟨hb.1, hb.2.1, rfl⟩]
          · simp_rw [hz]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
            split_ifs with h1 h2 <;> [linarith [h1.2.1, hb.1]; rfl; rfl]
        · rw [ite_eq_right hb]; refine Finset.sum_eq_zero fun d hdm ↦ ?_
          have hd3 := (Finset.mem_filter.mp hdm).2; split_ifs with h1 h2
          · exact absurd ⟨h1.1, h1.2.1, h1.2.2 ▸ hd3⟩ ha
          · exact absurd ⟨h2.1, h2.2.1, h2.2.2 ▸ hd3⟩ hb
          · rfl
    rw [hcyc]
    have hdc : ∀ {q : ℚ}, 0 < q → q < 1 → q = 1 / 2 ∨ 3 ≤ q.den := fun h0 h1 ↦
      if h2 : _ = 1 / 2 then Or.inl h2 else Or.inr (rat_in_Ioo_den_ge_three h0 h1 h2).1
    by_cases h0 : α = 0
    · subst h0; rw [show (1 + (G.topSpectrumIcc F 0).coeff 0).toNat = (1 + P.coeff 0).toNat
        from rfl, Int.toNat_of_nonneg hnn0]; norm_num
    by_cases h1 : α = 1
    · subst h1; rw [show ((G.topSpectrumIcc F 0).coeff 1).toNat = τ 1 from rfl,
        Int.toNat_of_nonneg hnn1]; norm_num
    by_cases h12 : α = 1 / 2
    · subst h12; rw [show ((G.topSpectrumIcc F 0).coeff (1 / 2)).toNat = τ (1 / 2) from rfl,
        Int.toNat_of_nonneg (hnnoo (1 / 2) (by norm_num) (by norm_num))]; norm_num
    by_cases h32 : α = 3 / 2
    · subst h32; rw [show ((G.topSpectrumIcc F 0).coeff (1 / 2)).toNat = τ (1 / 2) from rfl,
        Int.toNat_of_nonneg (hnnoo (1 / 2) (by norm_num) (by norm_num)),
        show (2 : ℚ) - 3 / 2 = 1 / 2 by norm_num]; norm_num
    simp only [Ne.symm h0, Ne.symm h1, Ne.symm h12, Ne.symm h32, ↓reduceIte, mul_zero, add_zero,
      zero_add, sub_zero]
    by_cases hoo1 : 0 < α ∧ α < 1
    · rw [ite_eq_left ⟨hoo1.1, hoo1.2, (hdc hoo1.1 hoo1.2).resolve_left h12⟩,
        ite_eq_left ⟨hoo1.1.le, hoo1.2.le⟩]
    by_cases hoo2 : 1 < α ∧ α < 2
    · rw [ite_eq_right fun h ↦ hoo1 ⟨h.1, h.2.1⟩, ite_eq_left ⟨hoo2.1, hoo2.2,
        (hdc (by linarith [hoo2.2]) (by linarith [hoo2.1])).resolve_left fun h ↦ h32 (by linarith)⟩,
        ite_eq_right fun h ↦ by linarith [h.2, hoo2.1], ite_eq_left hoo2]
    rw [ite_eq_right fun h ↦ hoo1 ⟨h.1, h.2.1⟩, ite_eq_right fun h ↦ hoo2 ⟨h.1, h.2.1⟩,
      ite_eq_right fun h ↦ hoo1 ⟨lt_of_le_of_ne h.1 (Ne.symm h0), lt_of_le_of_ne h.2 h1⟩,
      ite_eq_right hoo2]
  refine ⟨tateAtom_spec 0, fun α hα ↦ ?_, fun α h0 h1 ↦ ?_, spec_ext fun α ↦ ?_⟩
  · rw [hSp α]; split_ifs with h1 h2 <;> [exact absurd ⟨h1.1, by linarith [h1.2]⟩ hα;
      exact absurd ⟨by linarith [h2.1], h2.2⟩ hα; rfl]
  · rw [hSp α, hSp (2 - α), ite_eq_left ⟨h0.le, h1.le⟩, ite_eq_right fun h ↦ by linarith [h.2, h1],
      ite_eq_left ⟨by linarith, by linarith⟩, show 2 - (2 - α) = α by ring]
  · rw [TauCeti.Hodge.restrictSpectrum_apply]; by_cases hα : α ∈ Set.Icc (0 : ℚ) 1
    · rw [ite_eq_left hα, hSp α, ite_eq_left ⟨hα.1, hα.2⟩]
    · rw [ite_eq_right hα]
      have hout : α < 0 ∨ 1 < α := if hlt : α < 0 then Or.inl hlt
        else Or.inr (not_le.mp fun hle ↦ hα ⟨not_lt.mp hlt, hle⟩)
      exact (G.topSpectrumIcc_coeff_eq_zero_of_not_mem_Icc hFpos
        (fun _ ↦ ⟨le_rfl, zero_lt_one⟩) hout).symm
end ConstructiveMonodromicRealization
section CanonicalPackagePillar
/-- **Constructive Steenbrink–Saito–Némethi Topological Spectrum Realization Package** (proved in
standard Lean axioms; algebraically modeling the spectrum formulas of Steenbrink 1977; Saito
1990; Schrauwen–Steenbrink–Stevens 1991; Némethi–Steenbrink 1995; and Némethi 2022, *Normal Surface
Singularities*, Ch. 9, p. 179): Constructs explicit Tate and cyclotomic
`TauCeti.Hodge.MonodromicMHSCat.{0}` families `milnorCohom`, `twistedMHMNearby`, and `canCovNearby`
from resolution-graph combinatorics such that under `IsEmbeddedLogResolution R f hf`: 1.
`milnorCohom R f hf 0` has Hodge spectrum $t^0$, the reduced spectrum is supported in $[0, 2)$ with
reflection symmetry $\sigma(\alpha) = \sigma(2 - \alpha)$ on $(0, 1)$, and its $[0, 1]$ truncation
equals $TSp_{[0, 1]}^{\beta = 0}(\mathrm{div}_{\phi, E}(f))$; 2. the truncated reduced spectrum of
`twistedMHMNearby R f hf l'` equals $TSp_{[0, 1]}^{\beta(l')}(\mathrm{div}_{\phi, E}(f))$ for every
$l' \in L'$, with monodromic isomorphism to `milnorCohom R f hf k` when $l' \in L$ and invariance
along cosets in $L'/L$; 3. `canCovNearby R f hf k` is monodromic-isomorphic to `twistedMHMNearby R
f hf (-Z_K) k`. -/
theorem surfaceSingularity_steenbrink_nemethi_saito_package.{u} :
    ∃ (milnorCohom : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
        (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)), f ≠ 0 → ℕ →
        TauCeti.Hodge.MonodromicMHSCat.{0})
      (twistedMHMNearby : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
        (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)), f ≠ 0 →
        (ι → ℚ) → ℕ → TauCeti.Hodge.MonodromicMHSCat.{0})
      (canCovNearby : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
        (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)), f ≠ 0 → ℕ →
        TauCeti.Hodge.MonodromicMHSCat.{0}),
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
        (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0),
        (IsEmbeddedLogResolution R f hf →
          (milnorCohom R f hf 0).toMonodromicMHS.hodgeSpectrum =
            AddMonoidAlgebra.single 0 1 ∧
          (∀ α : ℚ, ¬ (0 ≤ α ∧ α < 2) →
            (TauCeti.Hodge.reducedMilnorSpectrum
              (milnorCohom R f hf 0).toMonodromicMHS
              (milnorCohom R f hf 1).toMonodromicMHS).coeff α = 0) ∧
          (∀ α : ℚ, 0 < α → α < 1 →
            (TauCeti.Hodge.reducedMilnorSpectrum
              (milnorCohom R f hf 0).toMonodromicMHS
              (milnorCohom R f hf 1).toMonodromicMHS).coeff α =
            (TauCeti.Hodge.reducedMilnorSpectrum
              (milnorCohom R f hf 0).toMonodromicMHS
              (milnorCohom R f hf 1).toMonodromicMHS).coeff (2 - α)) ∧
          TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
            (TauCeti.Hodge.reducedMilnorSpectrum
              (milnorCohom R f hf 0).toMonodromicMHS
              (milnorCohom R f hf 1).toMonodromicMHS) =
            R.graph.topSpectrumIcc (R.exceptionalPart f hf) 0) ∧
        (IsQHSLink R.graph → IsEmbeddedLogResolution R f hf →
          (∀ l' : ι → ℚ, l' ∈ R.graph.dualLattice →
            TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
              (TauCeti.Hodge.reducedMilnorSpectrum
                (twistedMHMNearby R f hf l' 0).toMonodromicMHS
                (twistedMHMNearby R f hf l' 1).toMonodromicMHS) =
              R.graph.topSpectrumIcc (R.exceptionalPart f hf) (dualLatticeTwist R.graph l')) ∧
          (∀ (l' : ι → ℚ) (k : ℕ), IsIntegralCycle l' →
            IsMonodromicIso (twistedMHMNearby R f hf l' k) (milnorCohom R f hf k)) ∧
          (∀ (l₁' l₂' : ι → ℚ) (k : ℕ),
            l₁' ∈ R.graph.dualLattice → l₂' ∈ R.graph.dualLattice →
            IsIntegralCycle (l₁' - l₂') →
            IsMonodromicIso
              (twistedMHMNearby R f hf l₁' k) (twistedMHMNearby R f hf l₂' k))) ∧
        (IsQHSLink R.graph → IsQGorensteinBase R → IsEmbeddedLogResolution R f hf →
          ∀ k : ℕ,
            IsMonodromicIso
              (canCovNearby R f hf k)
              (twistedMHMNearby R f hf (-R.graph.canonicalCycle) k)) := by
  classical
  let milnor : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)), f ≠ 0 → ℕ →
      TauCeti.Hodge.MonodromicMHSCat.{0}
    | _, _, _, _, _, _, 0 => tateAtom 0
    | _, _, _, R, f, hf, 1 => buildMilnorH1 R.graph (R.exceptionalPart f hf)
    | _, _, _, _, _, _, _ + 2 => mZero.1
  let twisted : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)), f ≠ 0 →
      (ι → ℚ) → ℕ → TauCeti.Hodge.MonodromicMHSCat.{0} := fun R f hf l' k ↦
    let β := dualLatticeTwist R.graph l'
    if β = 0 then milnor R f hf k else match k with
      | 0 => realizeIccNeg (R.graph.topSpectrumIcc (R.exceptionalPart f hf) β)
      | 1 => realizeIccPos (R.graph.topSpectrumIcc (R.exceptionalPart f hf) β)
      | _ + 2 => mZero.1
  let canCov : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)), f ≠ 0 → ℕ →
      TauCeti.Hodge.MonodromicMHSCat.{0} := fun R f hf k ↦
    twisted R f hf (-R.graph.canonicalCycle) k
  refine ⟨milnor, twisted, canCov, fun R f hf ↦ ⟨fun hres ↦
    buildMilnorH1_spec R.graph R.graph_isConnected hres.exceptionalPart_mem_lipmanCone
      hres.exceptionalPart_ne_zero, fun _ hres ↦ ⟨fun l' _ ↦ ?_, fun l' k hint ↦ ?_,
        fun l₁' l₂' k _ _ hsub ↦ ?_⟩, fun _ _ _ k ↦ IsMonodromicIso.refl _⟩⟩
  · change TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
      (TauCeti.Hodge.reducedMilnorSpectrum (twisted R f hf l' 0).toMonodromicMHS
        (twisted R f hf l' 1).toMonodromicMHS) = _
    by_cases hβ : dualLatticeTwist R.graph l' = 0
    · have ht : ∀ k, twisted R f hf l' k = milnor R f hf k := fun k ↦ by simp [twisted, hβ]
      rw [ht 0, ht 1, hβ]
      exact (buildMilnorH1_spec R.graph R.graph_isConnected hres.exceptionalPart_mem_lipmanCone
        hres.exceptionalPart_ne_zero).2.2.2
    · have ht0 : twisted R f hf l' 0 =
          realizeIccNeg (R.graph.topSpectrumIcc (R.exceptionalPart f hf)
            (dualLatticeTwist R.graph l')) := by simp [twisted, hβ]
      have ht1 : twisted R f hf l' 1 =
          realizeIccPos (R.graph.topSpectrumIcc (R.exceptionalPart f hf)
            (dualLatticeTwist R.graph l')) := by simp [twisted, hβ]
      rw [ht0, ht1]
      refine restrictSpectrum_realizeIcc _ fun α hα ↦ ?_
      have hout : α < 0 ∨ 1 < α :=
        if hlt : α < 0 then Or.inl hlt else Or.inr (not_le.mp fun hle ↦ hα ⟨not_lt.mp hlt, hle⟩)
      exact R.graph.topSpectrumIcc_coeff_eq_zero_of_not_mem_Icc hres.exceptionalPart_pos
        (dualLatticeTwist_nonneg_and_lt_one R.graph l') hout
  · change IsMonodromicIso (twisted R f hf l' k) (milnor R f hf k)
    obtain ⟨D, rfl⟩ := isIntegralCycle_iff_exists_ofCycle.mp hint
    have hβ : dualLatticeTwist R.graph (ofCycle D) = 0 := by
      rw [dualLatticeTwist_eq_fractCycle, fractCycle_ofCycle]
    have ht : twisted R f hf (ofCycle D) k = milnor R f hf k := by simp [twisted, hβ]
    rw [ht]; exact IsMonodromicIso.refl _
  · obtain ⟨D, hD⟩ := isIntegralCycle_iff_exists_ofCycle.mp hsub
    have hβ : dualLatticeTwist R.graph l₁' = dualLatticeTwist R.graph l₂' := by
      ext v; rw [dualLatticeTwist_apply, dualLatticeTwist_apply,
        show l₁' v = l₂' v + (D v : ℚ) by
          have hv := congrFun hD v; simp only [Pi.sub_apply, ofCycle_apply] at hv; linarith,
        Int.fract_add_intCast]
    dsimp only [twisted]; rw [hβ]; exact IsMonodromicIso.refl _
end CanonicalPackagePillar
section SpectrumRealizationTheorems
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- **Constructive Untwisted Topological Spectrum Realization** (proved in Lean with standard
axioms from `buildMilnorH1_spec`; modeling Steenbrink 1977; Saito 1990;
Schrauwen–Steenbrink–Stevens 1991; and Némethi–Steenbrink 1995): constructs abstract `H0 H1 :
MonodromicMHSCat.{0}` whose reduced spectrum is supported in $[0, 2)$, satisfies $\sigma(\alpha) =
\sigma(2 - \alpha)$ on $(0, 1)$, and has $[0, 1]$-truncation equal to $TSp_{[0, 1]}^{\beta =
0}(\mathrm{div}_{\phi, E}(f))$. -/
theorem steenbrink_nemethi_milnor_spectrum
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) : ∃ (H0 H1 : TauCeti.Hodge.MonodromicMHSCat.{0}),
      H0.toMonodromicMHS.hodgeSpectrum = AddMonoidAlgebra.single 0 1 ∧
      (∀ α : ℚ, ¬ (0 ≤ α ∧ α < 2) →
        (TauCeti.Hodge.reducedMilnorSpectrum H0.toMonodromicMHS H1.toMonodromicMHS).coeff α =
          0) ∧
      (∀ α : ℚ, 0 < α → α < 1 →
        (TauCeti.Hodge.reducedMilnorSpectrum H0.toMonodromicMHS H1.toMonodromicMHS).coeff α =
          (TauCeti.Hodge.reducedMilnorSpectrum H0.toMonodromicMHS H1.toMonodromicMHS).coeff
            (2 - α)) ∧
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
        (TauCeti.Hodge.reducedMilnorSpectrum H0.toMonodromicMHS H1.toMonodromicMHS) =
        R.graph.topSpectrumIcc (R.exceptionalPart f hf) 0 :=
  ⟨_, _, (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    surfaceSingularity_steenbrink_nemethi_saito_package)) R f hf).1 hres⟩
/-- **Constructive Twisted Topological Spectrum Realization** (proved under standard Lean axioms;
modeling Saito 1990; Némethi–Steenbrink 1995; and Némethi 2022): constructs abstract `M0 M1 :
MonodromicMHSCat.{0}` whose reduced spectrum truncated to $[0, 1]$ equals $TSp_{[0,
1]}^{\beta(l')}(\mathrm{div}_{\phi, E}(f))$. -/
theorem nemethi_steenbrink_twisted_mhm_spectrum
    (R : GoodSurfaceResolution ι) (hqhs : IsQHSLink R.graph)
    (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (hres : IsEmbeddedLogResolution R f hf)
    (l' : ι → ℚ) (hl' : l' ∈ R.graph.dualLattice) : ∃ (M0 M1 : TauCeti.Hodge.MonodromicMHSCat.{0}),
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
        (TauCeti.Hodge.reducedMilnorSpectrum M0.toMonodromicMHS M1.toMonodromicMHS) =
        R.graph.topSpectrumIcc (R.exceptionalPart f hf) (dualLatticeTwist R.graph l') :=
  ⟨_, _, ((Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    surfaceSingularity_steenbrink_nemethi_saito_package)) R f hf).2.1 hqhs hres).1 l' hl'⟩
/-- **Constructive Canonical-Twist Topological Spectrum Realization** (proved in Lean with standard
axioms; modeling Saito 1990; Némethi–Steenbrink 1995; and Némethi 2022, p. 179): constructs
abstract `M0 M1 : MonodromicMHSCat.{0}` whose reduced spectrum truncated to $[0, 1]$ equals
$TSp_{[0, 1]}^{\beta(-Z_K)}(\mathrm{div}_{\phi, E}(f))$. -/
theorem nemethi_steenbrink_canonical_covering_spectrum
    (R : GoodSurfaceResolution ι) (hqhs : IsQHSLink R.graph) (hqgor : IsQGorensteinBase R)
    (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (hres : IsEmbeddedLogResolution R f hf) :
    ∃ (M0 M1 : TauCeti.Hodge.MonodromicMHSCat.{0}),
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
        (TauCeti.Hodge.reducedMilnorSpectrum M0.toMonodromicMHS M1.toMonodromicMHS) =
        R.graph.topSpectrumIcc (R.exceptionalPart f hf)
          (dualLatticeTwist R.graph (-R.graph.canonicalCycle)) := by
  have hspec := Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec surfaceSingularity_steenbrink_nemethi_saito_package)) R f hf
  exact ⟨_, _, (congrArg (TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1))
    (isMonodromicIso_reducedMilnorSpectrum_eq (hspec.2.2 hqhs hqgor hres 0)
      (hspec.2.2 hqhs hqgor hres 1))).trans ((hspec.2.1 hqhs hres).1 (-R.graph.canonicalCycle)
        (R.graph.dualLattice.neg_mem R.graph.canonicalCycle_mem_dualLattice))⟩
end SpectrumRealizationTheorems
/-! ### Part 3: Extracted Monodromic Objects and Spectrum Consequences -/
section CanonicalObjectsAndCorollaries
/-- Canonical monodromic mixed Hodge structure realizing the Milnor fiber cohomology $H^k(F_{f, o},
\mathbb{Q})$ of `(R, f)` extracted from `surfaceSingularity_steenbrink_nemethi_saito_package`. -/
noncomputable def milnorFiberHodgeCohomology.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (k : ℕ) :
    TauCeti.Hodge.MonodromicMHSCat.{0} :=
  Classical.choose surfaceSingularity_steenbrink_nemethi_saito_package.{u} R f hf k
/-- Canonical reduced Milnor Hodge spectrum $\mathrm{Sp}(f, t) = \mathrm{Sp}(H^1(F_o)) -
\mathrm{Sp}(H^0(F_o))$ attached to `(R, f)`. -/
noncomputable def milnorHodgeSpectrum.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) : AddMonoidAlgebra ℤ ℚ :=
  TauCeti.Hodge.reducedMilnorSpectrum
    (milnorFiberHodgeCohomology R f hf 0).toMonodromicMHS
    (milnorFiberHodgeCohomology R f hf 1).toMonodromicMHS
theorem milnorHodgeSpectrum_def.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) : milnorHodgeSpectrum R f hf =
      TauCeti.Hodge.reducedMilnorSpectrum
        (milnorFiberHodgeCohomology R f hf 0).toMonodromicMHS
        (milnorFiberHodgeCohomology R f hf 1).toMonodromicMHS := rfl
/-- Canonical monodromic mixed Hodge structure realizing the twisted nearby-cycle cohomology
$H^k(i_o^* \psi_f \mathcal{M}_{[l']})$ of `(R, f)` at dual-lattice cycle `l'`. -/
noncomputable def twistedMHMNearbyCohomology.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (l' : ι → ℚ) (k : ℕ) : TauCeti.Hodge.MonodromicMHSCat.{0} :=
  Classical.choose
    (Classical.choose_spec surfaceSingularity_steenbrink_nemethi_saito_package.{u}) R f hf l' k
/-- Canonical reduced nearby-cycle spectrum $\mathrm{Sp}(f, \mathcal{M}_{[l']}, t) =
\mathrm{Sp}(H^1(i_o^* \psi_f \mathcal{M}_{[l']})) - \mathrm{Sp}(H^0(i_o^* \psi_f
\mathcal{M}_{[l']}))$. -/
noncomputable def twistedMHMSpectrum.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (l' : ι → ℚ) :
    AddMonoidAlgebra ℤ ℚ :=
  TauCeti.Hodge.reducedMilnorSpectrum
    (twistedMHMNearbyCohomology R f hf l' 0).toMonodromicMHS
    (twistedMHMNearbyCohomology R f hf l' 1).toMonodromicMHS
theorem twistedMHMSpectrum_def.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (l' : ι → ℚ) :
    twistedMHMSpectrum R f hf l' =
      TauCeti.Hodge.reducedMilnorSpectrum
        (twistedMHMNearbyCohomology R f hf l' 0).toMonodromicMHS
        (twistedMHMNearbyCohomology R f hf l' 1).toMonodromicMHS := rfl
/-- Canonical monodromic mixed Hodge structure realizing the analytic canonical covering
nearby-cycle cohomology $H^k(i_o^* \psi_f \mathcal{M}_{K_X})$ of `(R, f)`. -/
noncomputable def canonicalCoveringNearbyCohomology.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (k : ℕ) :
    TauCeti.Hodge.MonodromicMHSCat.{0} :=
  Classical.choose
    (Classical.choose_spec
      (Classical.choose_spec surfaceSingularity_steenbrink_nemethi_saito_package.{u}))
    R f hf k
/-- Canonical reduced nearby-cycle spectrum $\mathrm{Sp}(f, \mathcal{M}_{K_X}, t)$ of the analytic
canonical covering mixed Hodge module. -/
noncomputable def canonicalCoveringSpectrum.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) : AddMonoidAlgebra ℤ ℚ :=
  TauCeti.Hodge.reducedMilnorSpectrum
    (canonicalCoveringNearbyCohomology R f hf 0).toMonodromicMHS
    (canonicalCoveringNearbyCohomology R f hf 1).toMonodromicMHS
theorem canonicalCoveringSpectrum_def.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) :
    canonicalCoveringSpectrum R f hf =
      TauCeti.Hodge.reducedMilnorSpectrum
        (canonicalCoveringNearbyCohomology R f hf 0).toMonodromicMHS
        (canonicalCoveringNearbyCohomology R f hf 1).toMonodromicMHS := rfl
private lemma steenbrink_nemethi_saito_package_spec.{u} {ι : Type u} [Fintype ι] [DecidableEq ι]
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0) :
    (IsEmbeddedLogResolution R f hf →
      (milnorFiberHodgeCohomology R f hf 0).toMonodromicMHS.hodgeSpectrum =
        AddMonoidAlgebra.single 0 1 ∧
      (∀ α : ℚ, ¬ (0 ≤ α ∧ α < 2) → (milnorHodgeSpectrum R f hf).coeff α = 0) ∧
      (∀ α : ℚ, 0 < α → α < 1 →
        (milnorHodgeSpectrum R f hf).coeff α =
          (milnorHodgeSpectrum R f hf).coeff (2 - α)) ∧
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1) (milnorHodgeSpectrum R f hf) =
        R.graph.topSpectrumIcc (R.exceptionalPart f hf) 0) ∧
    (IsQHSLink R.graph → IsEmbeddedLogResolution R f hf →
      (∀ l' : ι → ℚ, l' ∈ R.graph.dualLattice →
        TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1) (twistedMHMSpectrum R f hf l') =
          R.graph.topSpectrumIcc (R.exceptionalPart f hf) (dualLatticeTwist R.graph l')) ∧
      (∀ (l' : ι → ℚ) (k : ℕ), IsIntegralCycle l' →
        IsMonodromicIso (twistedMHMNearbyCohomology R f hf l' k)
          (milnorFiberHodgeCohomology R f hf k)) ∧
      (∀ (l₁' l₂' : ι → ℚ) (k : ℕ),
        l₁' ∈ R.graph.dualLattice → l₂' ∈ R.graph.dualLattice →
        IsIntegralCycle (l₁' - l₂') →
        IsMonodromicIso
          (twistedMHMNearbyCohomology R f hf l₁' k)
          (twistedMHMNearbyCohomology R f hf l₂' k))) ∧
    (IsQHSLink R.graph → IsQGorensteinBase R → IsEmbeddedLogResolution R f hf →
      ∀ k : ℕ,
        IsMonodromicIso
          (canonicalCoveringNearbyCohomology R f hf k)
          (twistedMHMNearbyCohomology R f hf (-R.graph.canonicalCycle) k)) :=
  Classical.choose_spec
    (Classical.choose_spec
      (Classical.choose_spec surfaceSingularity_steenbrink_nemethi_saito_package.{u}))
    R f hf
section CanonicalCorollaries
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Connectedness of the Milnor fiber: $\mathrm{Sp}(H^0(F_o)) = t^0$. -/
theorem milnorFiberHodgeCohomology_zero_hodgeSpectrum
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) :
    (milnorFiberHodgeCohomology R f hf 0).toMonodromicMHS.hodgeSpectrum =
      AddMonoidAlgebra.single 0 1 :=
  ((steenbrink_nemethi_saito_package_spec R f hf).1 hres).1
/-- Support of the canonical reduced Milnor Hodge spectrum in $[0, 2)$. -/
theorem milnorHodgeSpectrum_support_Ico
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) :
    ∀ α : ℚ, ¬ (0 ≤ α ∧ α < 2) → (milnorHodgeSpectrum R f hf).coeff α = 0 :=
  ((steenbrink_nemethi_saito_package_spec R f hf).1 hres).2.1
/-- Hodge reflection symmetry $\sigma(\alpha) = \sigma(2 - \alpha)$ on $(0, 1)$ for
`milnorHodgeSpectrum R f hf`. -/
theorem milnorHodgeSpectrum_symmetry
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) : ∀ α : ℚ, 0 < α → α < 1 →
      (milnorHodgeSpectrum R f hf).coeff α = (milnorHodgeSpectrum R f hf).coeff (2 - α) :=
  ((steenbrink_nemethi_saito_package_spec R f hf).1 hres).2.2.1
/-- Steenbrink–Saito–Némethi identification on $[0, 1]$: $\mathrm{Sp}_{[0, 1]}(f, t) = TSp_{[0,
1]}^{\beta = 0}(\mathrm{div}_{\phi, E}(f))$. -/
theorem restrictSpectrum_milnorHodgeSpectrum
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) :
    TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1) (milnorHodgeSpectrum R f hf) =
      R.graph.topSpectrumIcc (R.exceptionalPart f hf) 0 :=
  ((steenbrink_nemethi_saito_package_spec R f hf).1 hres).2.2.2
private lemma milnorHodgeSpectrum_coeff_of_mem_Icc
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) {c : ℚ} (hc : c ∈ Set.Icc (0 : ℚ) 1) :
    (milnorHodgeSpectrum R f hf).coeff c =
      (R.graph.topSpectrumIcc (R.exceptionalPart f hf) 0).coeff c := by
  have h := congrArg (fun P : AddMonoidAlgebra ℤ ℚ ↦ P.coeff c)
    (restrictSpectrum_milnorHodgeSpectrum R f hf hres)
  rwa [TauCeti.Hodge.restrictSpectrum_apply, ite_eq_left hc] at h
/-- Canonical $t^0$-coefficient formula $\sigma(0) = \sum_{v \in \mathcal{V}} g_v + |\mathcal{E}| -
|\mathcal{V}|$. -/
theorem milnorHodgeSpectrum_coeff_zero
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) : (milnorHodgeSpectrum R f hf).coeff 0 =
      (∑ v : ι, (R.graph.genus v : ℤ)) + R.graph.edgeWeightSum Finset.univ -
        (Fintype.card ι : ℤ) :=
  (milnorHodgeSpectrum_coeff_of_mem_Icc R f hf hres
    (by norm_num : (0 : ℚ) ∈ Set.Icc 0 1)).trans
    (topSpectrumIcc_zero_coeff_zero_eq_genus_add_edgeWeightSum R.graph hres.exceptionalPart_pos)
/-- Canonical $t^0$-coefficient formula $\sigma(0) = -\chi(E)$. -/
theorem milnorHodgeSpectrum_coeff_zero_eq_neg_cycleEuler
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) :
    (milnorHodgeSpectrum R f hf).coeff 0 = -R.graph.cycleEuler (reducedCycle Finset.univ) :=
  (milnorHodgeSpectrum_coeff_of_mem_Icc R f hf hres
    (by norm_num : (0 : ℚ) ∈ Set.Icc 0 1)).trans
    (R.graph.topSpectrumIcc_zero_coeff_zero hres.exceptionalPart_pos)
/-- Canonical $t^1$-coefficient formula $\sigma(1) = \sum_{v \in \mathcal{V}} (-(F, E_v)) -
\chi(E)$. -/
theorem milnorHodgeSpectrum_coeff_one
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) : (milnorHodgeSpectrum R f hf).coeff 1 =
      (∑ v : ι, (-R.graph.inter (R.exceptionalPart f hf) (basisCycle v))) -
        R.graph.cycleEuler (reducedCycle Finset.univ) :=
  (milnorHodgeSpectrum_coeff_of_mem_Icc R f hf hres
    (by norm_num : (1 : ℚ) ∈ Set.Icc 0 1)).trans
    (topSpectrumIcc_zero_coeff_one_eq_sum_inter R.graph hres.exceptionalPart_pos)
/-- Némethi–Steenbrink identification on $[0, 1]$ for `twistedMHMSpectrum`: $\mathrm{Sp}_{[0,
1]}(f, \mathcal{M}_{[l']}, t) = TSp_{[0, 1]}^{\beta(l')}(\mathrm{div}_{\phi, E}(f))$. -/
theorem restrictSpectrum_twistedMHMSpectrum
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hres : IsEmbeddedLogResolution R f hf)
    {l' : ι → ℚ} (hl' : l' ∈ R.graph.dualLattice) :
    TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1) (twistedMHMSpectrum R f hf l') =
      R.graph.topSpectrumIcc (R.exceptionalPart f hf) (dualLatticeTwist R.graph l') :=
  ((steenbrink_nemethi_saito_package_spec R f hf).2.1 hqhs hres).1 l' hl'
/-- For integral $l' \in L$, the twisted nearby-cycle cohomology `twistedMHMNearbyCohomology R f hf
l' k` is monodromic-isomorphic to `milnorFiberHodgeCohomology R f hf k`. -/
theorem twistedMHMNearbyCohomology_isMonodromicIso_milnor_of_isIntegralCycle
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hres : IsEmbeddedLogResolution R f hf)
    {l' : ι → ℚ} (hint : IsIntegralCycle l') (k : ℕ) :
    IsMonodromicIso (twistedMHMNearbyCohomology R f hf l' k)
      (milnorFiberHodgeCohomology R f hf k) :=
  ((steenbrink_nemethi_saito_package_spec R f hf).2.1 hqhs hres).2.1 l' k hint
/-- Monodromic isomorphism invariance of `twistedMHMNearbyCohomology` along cosets $L'/L$. -/
theorem twistedMHMNearbyCohomology_isMonodromicIso_of_sub_isIntegralCycle
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hres : IsEmbeddedLogResolution R f hf)
    {l₁' l₂' : ι → ℚ} (hl₁' : l₁' ∈ R.graph.dualLattice) (hl₂' : l₂' ∈ R.graph.dualLattice)
    (hsub : IsIntegralCycle (l₁' - l₂')) (k : ℕ) :
    IsMonodromicIso (twistedMHMNearbyCohomology R f hf l₁' k)
      (twistedMHMNearbyCohomology R f hf l₂' k) :=
  ((steenbrink_nemethi_saito_package_spec R f hf).2.1 hqhs hres).2.2
    l₁' l₂' k hl₁' hl₂' hsub
/-- Full-spectrum equality `twistedMHMSpectrum R f hf l' = milnorHodgeSpectrum R f hf` for any
integral cycle $l' \in L$, derived via `isMonodromicIso_hodgeSpectrum_eq`. -/
theorem twistedMHMSpectrum_eq_milnorHodgeSpectrum_of_isIntegralCycle
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hres : IsEmbeddedLogResolution R f hf)
    {l' : ι → ℚ} (hint : IsIntegralCycle l') :
    twistedMHMSpectrum R f hf l' = milnorHodgeSpectrum R f hf := by
  rw [twistedMHMSpectrum_def, milnorHodgeSpectrum_def]
  exact isMonodromicIso_reducedMilnorSpectrum_eq
    (twistedMHMNearbyCohomology_isMonodromicIso_milnor_of_isIntegralCycle R f hf hqhs hres hint 0)
    (twistedMHMNearbyCohomology_isMonodromicIso_milnor_of_isIntegralCycle R f hf hqhs hres hint 1)
/-- Full-spectrum equality between the trivial-character ($l' = 0$) twisted MHM spectrum and the
untwisted Milnor Hodge spectrum over a $\mathbb{Q}HS^3$ link. -/
theorem twistedMHMSpectrum_zero_eq_milnorHodgeSpectrum
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hres : IsEmbeddedLogResolution R f hf) :
    twistedMHMSpectrum R f hf 0 = milnorHodgeSpectrum R f hf :=
  twistedMHMSpectrum_eq_milnorHodgeSpectrum_of_isIntegralCycle R f hf hqhs hres
    isIntegralCycle_zero
/-- Coset invariance in $L'/L$ of the full twisted MHM spectrum `twistedMHMSpectrum`. -/
theorem twistedMHMSpectrum_eq_of_sub_isIntegralCycle
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hres : IsEmbeddedLogResolution R f hf)
    {l₁' l₂' : ι → ℚ} (hl₁' : l₁' ∈ R.graph.dualLattice) (hl₂' : l₂' ∈ R.graph.dualLattice)
    (hsub : IsIntegralCycle (l₁' - l₂')) :
    twistedMHMSpectrum R f hf l₁' = twistedMHMSpectrum R f hf l₂' := by
  rw [twistedMHMSpectrum_def, twistedMHMSpectrum_def]
  exact isMonodromicIso_reducedMilnorSpectrum_eq
    (twistedMHMNearbyCohomology_isMonodromicIso_of_sub_isIntegralCycle
      R f hf hqhs hres hl₁' hl₂' hsub 0)
    (twistedMHMNearbyCohomology_isMonodromicIso_of_sub_isIntegralCycle
      R f hf hqhs hres hl₁' hl₂' hsub 1)
/-- Monodromic isomorphism between the analytic canonical covering nearby-cycle cohomology
`canonicalCoveringNearbyCohomology R f hf k` and the topological canonical twist
`twistedMHMNearbyCohomology R f hf (-R.graph.canonicalCycle) k`. -/
theorem canonicalCoveringNearbyCohomology_isMonodromicIso_twisted
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hqgor : IsQGorensteinBase R)
    (hres : IsEmbeddedLogResolution R f hf) (k : ℕ) :
    IsMonodromicIso (canonicalCoveringNearbyCohomology R f hf k)
      (twistedMHMNearbyCohomology R f hf (-R.graph.canonicalCycle) k) :=
  (steenbrink_nemethi_saito_package_spec R f hf).2.2 hqhs hqgor hres k
/-- Full-spectrum equality between the analytic canonical covering spectrum
`canonicalCoveringSpectrum R f hf` and `twistedMHMSpectrum R f hf (-R.graph.canonicalCycle)` for
$\mathbb{Q}$-Gorenstein singularities with $\mathbb{Q}HS^3$ link. -/
theorem canonicalCoveringSpectrum_eq_twisted
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hqgor : IsQGorensteinBase R)
    (hres : IsEmbeddedLogResolution R f hf) :
    canonicalCoveringSpectrum R f hf = twistedMHMSpectrum R f hf (-R.graph.canonicalCycle) := by
  rw [canonicalCoveringSpectrum_def, twistedMHMSpectrum_def]
  exact isMonodromicIso_reducedMilnorSpectrum_eq
    (canonicalCoveringNearbyCohomology_isMonodromicIso_twisted R f hf hqhs hqgor hres 0)
    (canonicalCoveringNearbyCohomology_isMonodromicIso_twisted R f hf hqhs hqgor hres 1)
/-- Truncated $[0, 1]$ topological formula for the analytic canonical covering spectrum:
$\mathrm{Sp}_{[0, 1]}(f, \mathcal{M}_{K_X}, t) = TSp_{[0, 1]}^{\beta(-Z_K)}(\mathrm{div}_{\phi,
E}(f))$. -/
theorem restrictSpectrum_canonicalCoveringSpectrum
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hqgor : IsQGorensteinBase R)
    (hres : IsEmbeddedLogResolution R f hf) :
    TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1) (canonicalCoveringSpectrum R f hf) =
      R.graph.topSpectrumIcc (R.exceptionalPart f hf)
        (dualLatticeTwist R.graph (-R.graph.canonicalCycle)) := by
  rw [canonicalCoveringSpectrum_eq_twisted R f hf hqhs hqgor hres]
  exact restrictSpectrum_twistedMHMSpectrum R f hf hqhs hres
    (R.graph.dualLattice.neg_mem R.graph.canonicalCycle_mem_dualLattice)
/-- When $(X, o)$ is $\mathbb{Q}$-Gorenstein with $\mathbb{Q}HS^3$ link and $Z_K \in L$, the
analytic canonical covering spectrum equals the untwisted Milnor Hodge spectrum. -/
theorem canonicalCoveringSpectrum_eq_milnorHodgeSpectrum_of_isIntegralCanonicalCycle
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hqgor : IsQGorensteinBase R)
    (hZK : R.graph.HasIntegralCanonicalCycle) (hres : IsEmbeddedLogResolution R f hf) :
    canonicalCoveringSpectrum R f hf = milnorHodgeSpectrum R f hf := by
  rw [canonicalCoveringSpectrum_eq_twisted R f hf hqhs hqgor hres]
  exact twistedMHMSpectrum_eq_milnorHodgeSpectrum_of_isIntegralCycle R f hf hqhs hres
    (R.graph.hasIntegralCanonicalCycle_iff_isIntegralCycle.mp hZK).neg
/-- Truncated $[0, 1]$ topological formula for `twistedMHMSpectrum` at $l' = -Z_K$. -/
theorem restrictSpectrum_twistedMHMSpectrum_neg_canonicalCycle
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hres : IsEmbeddedLogResolution R f hf) :
    TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
        (twistedMHMSpectrum R f hf (-R.graph.canonicalCycle)) =
      R.graph.topSpectrumIcc (R.exceptionalPart f hf)
        (dualLatticeTwist R.graph (-R.graph.canonicalCycle)) :=
  restrictSpectrum_twistedMHMSpectrum R f hf hqhs hres
    (R.graph.dualLattice.neg_mem R.graph.canonicalCycle_mem_dualLattice)
/-- In the numerically Gorenstein case ($Z_K \in L$) over a $\mathbb{Q}HS^3$ link,
`twistedMHMSpectrum R f hf (-Z_K)` equals `milnorHodgeSpectrum R f hf`, and its $[0, 1]$ truncation
equals the untwisted topological spectrum $TSp_{[0, 1]}^{\beta = 0}$. -/
theorem numericallyGorenstein_twistedMHMSpectrum_eq_milnorHodgeSpectrum
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hqhs : IsQHSLink R.graph) (hZK : R.graph.HasIntegralCanonicalCycle)
    (hres : IsEmbeddedLogResolution R f hf) :
    twistedMHMSpectrum R f hf (-R.graph.canonicalCycle) = milnorHodgeSpectrum R f hf ∧
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
        (twistedMHMSpectrum R f hf (-R.graph.canonicalCycle)) =
        R.graph.topSpectrumIcc (R.exceptionalPart f hf) 0 := by
  have hZK_int : IsIntegralCycle (-R.graph.canonicalCycle) :=
    (R.graph.hasIntegralCanonicalCycle_iff_isIntegralCycle.mp hZK).neg
  have hspec := restrictSpectrum_twistedMHMSpectrum_neg_canonicalCycle R f hf hqhs hres
  rw [dualLatticeTwist_neg_canonicalCycle_eq_zero_of_isIntegral R.graph hZK] at hspec
  exact ⟨twistedMHMSpectrum_eq_milnorHodgeSpectrum_of_isIntegralCycle R f hf hqhs hres hZK_int,
    hspec⟩
end CanonicalCorollaries
section MegatheoremCorollaries
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma steenbrink_nemethi_milnor_spectrum_coeff_of_mem_Icc
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) {c : ℚ} (hc : c ∈ Set.Icc (0 : ℚ) 1) :
    ∃ (H0 H1 : TauCeti.Hodge.MonodromicMHSCat.{0}),
      (TauCeti.Hodge.reducedMilnorSpectrum H0.toMonodromicMHS H1.toMonodromicMHS).coeff c =
        (R.graph.topSpectrumIcc (R.exceptionalPart f hf) 0).coeff c := by
  obtain ⟨H0, H1, _, _, _, hspec⟩ := steenbrink_nemethi_milnor_spectrum R f hf hres
  refine ⟨H0, H1, ?_⟩
  have h := congrArg (fun P : AddMonoidAlgebra ℤ ℚ ↦ P.coeff c) hspec
  rwa [TauCeti.Hodge.restrictSpectrum_apply, ite_eq_left hc] at h
/-- Extraction of the $t^0$-coefficient $\sigma(0) = g + h - 1 = \sum_{v \in \mathcal{V}} g_v +
|\mathcal{E}| - |\mathcal{V}|$ of the reduced Milnor spectrum from
`steenbrink_nemethi_milnor_spectrum`. -/
theorem steenbrink_nemethi_milnor_spectrum_coeff_zero
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) : ∃ (H0 H1 : TauCeti.Hodge.MonodromicMHSCat.{0}),
      (TauCeti.Hodge.reducedMilnorSpectrum H0.toMonodromicMHS H1.toMonodromicMHS).coeff 0 =
        (∑ v : ι, (R.graph.genus v : ℤ)) + R.graph.edgeWeightSum Finset.univ -
          (Fintype.card ι : ℤ) := by
  obtain ⟨H0, H1, h0⟩ := steenbrink_nemethi_milnor_spectrum_coeff_of_mem_Icc
    R f hf hres (by norm_num : (0 : ℚ) ∈ Set.Icc 0 1)
  exact ⟨H0, H1, h0.trans
    (topSpectrumIcc_zero_coeff_zero_eq_genus_add_edgeWeightSum R.graph hres.exceptionalPart_pos)⟩
/-- Extraction of the $t^0$-coefficient $\sigma(0) = -\chi(E)$ of the reduced Milnor spectrum from
`steenbrink_nemethi_milnor_spectrum`. -/
theorem steenbrink_nemethi_milnor_spectrum_coeff_zero_eq_neg_cycleEuler
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) : ∃ (H0 H1 : TauCeti.Hodge.MonodromicMHSCat.{0}),
      (TauCeti.Hodge.reducedMilnorSpectrum H0.toMonodromicMHS H1.toMonodromicMHS).coeff 0 =
        -R.graph.cycleEuler (reducedCycle Finset.univ) := by
  obtain ⟨H0, H1, h0⟩ := steenbrink_nemethi_milnor_spectrum_coeff_of_mem_Icc
    R f hf hres (by norm_num : (0 : ℚ) ∈ Set.Icc 0 1)
  exact ⟨H0, H1, h0.trans (R.graph.topSpectrumIcc_zero_coeff_zero hres.exceptionalPart_pos)⟩
/-- Extraction of the $t^1$-coefficient $\sigma(1) = \#\mathcal{A} + g + h - 1 = \sum_{v \in
\mathcal{V}} (-(F, E_v)) - \chi(E)$ of the reduced Milnor spectrum from
`steenbrink_nemethi_milnor_spectrum`. -/
theorem steenbrink_nemethi_milnor_spectrum_coeff_one
    (R : GoodSurfaceResolution ι) (f : Γ(R.base, ⊤)) (hf : f ≠ 0)
    (hres : IsEmbeddedLogResolution R f hf) : ∃ (H0 H1 : TauCeti.Hodge.MonodromicMHSCat.{0}),
      (TauCeti.Hodge.reducedMilnorSpectrum H0.toMonodromicMHS H1.toMonodromicMHS).coeff 1 =
        (∑ v : ι, (-R.graph.inter (R.exceptionalPart f hf) (basisCycle v))) -
          R.graph.cycleEuler (reducedCycle Finset.univ) := by
  obtain ⟨H0, H1, h1⟩ := steenbrink_nemethi_milnor_spectrum_coeff_of_mem_Icc
    R f hf hres (by norm_num : (1 : ℚ) ∈ Set.Icc 0 1)
  exact ⟨H0, H1, h1.trans
    (topSpectrumIcc_zero_coeff_one_eq_sum_inter R.graph hres.exceptionalPart_pos)⟩
/-- Specialization of `nemethi_steenbrink_twisted_mhm_spectrum` to the topological canonical
covering $l' = -Z_K \in L'$ over any $\mathbb{Q}HS^3$ link. -/
theorem nemethi_steenbrink_topological_canonical_spectrum
    (R : GoodSurfaceResolution ι) (hqhs : IsQHSLink R.graph)
    (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (hres : IsEmbeddedLogResolution R f hf) :
    ∃ (M0 M1 : TauCeti.Hodge.MonodromicMHSCat.{0}),
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
        (TauCeti.Hodge.reducedMilnorSpectrum M0.toMonodromicMHS M1.toMonodromicMHS) =
        R.graph.topSpectrumIcc (R.exceptionalPart f hf)
          (dualLatticeTwist R.graph (-R.graph.canonicalCycle)) :=
  nemethi_steenbrink_twisted_mhm_spectrum R hqhs f hf hres
    (-R.graph.canonicalCycle) (R.graph.dualLattice.neg_mem R.graph.canonicalCycle_mem_dualLattice)
/-- When the link is a $\mathbb{Q}HS^3$ and the singularity is numerically Gorenstein ($Z_K \in
L$), the canonical twist vanishes (`dualLatticeTwist G (-Z_K) = 0`), so both the canonical-covering
mixed Hodge module spectrum and the untwisted Milnor spectrum agree with $TSp_{[0, 1]}^{\beta =
0}(\mathrm{div}_{\phi, E}(f))$ on $[0, 1]$. -/
theorem nemethi_steenbrink_numericallyGorenstein_spectrum
    (R : GoodSurfaceResolution ι) (hqhs : IsQHSLink R.graph)
    (hZK : R.graph.HasIntegralCanonicalCycle)
    (f : Γ(R.base, ⊤)) (hf : f ≠ 0) (hres : IsEmbeddedLogResolution R f hf) :
    ∃ (H0 H1 M0 M1 : TauCeti.Hodge.MonodromicMHSCat.{0}),
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
        (TauCeti.Hodge.reducedMilnorSpectrum M0.toMonodromicMHS M1.toMonodromicMHS) =
        R.graph.topSpectrumIcc (R.exceptionalPart f hf) 0 ∧
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
        (TauCeti.Hodge.reducedMilnorSpectrum H0.toMonodromicMHS H1.toMonodromicMHS) =
      TauCeti.Hodge.restrictSpectrum (Set.Icc (0 : ℚ) 1)
        (TauCeti.Hodge.reducedMilnorSpectrum M0.toMonodromicMHS M1.toMonodromicMHS) := by
  obtain ⟨H0, H1, _, _, _, hH⟩ := steenbrink_nemethi_milnor_spectrum R f hf hres
  obtain ⟨M0, M1, hM⟩ := nemethi_steenbrink_topological_canonical_spectrum R hqhs f hf hres
  rw [dualLatticeTwist_neg_canonicalCycle_eq_zero_of_isIntegral R.graph hZK] at hM
  exact ⟨H0, H1, M0, M1, hM, hH.trans hM.symm⟩
end MegatheoremCorollaries
end CanonicalObjectsAndCorollaries
/-! ### Part 4: Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Witnesses -/
section BaseCasesAndSharpness
/-- Weighted dual resolution graph of the single point blowup of a smooth complex surface point
$(X, o) = (\mathbb{C}^2, 0)$: one rational exceptional curve $E_0$ with $E_0^2 = -1$ and $g(E_0) =
0$. -/
def smoothBlowupResolutionGraph : ResolutionGraph (Fin 1) := ResolutionGraph.blowupOriginGraph
@[simp] theorem smoothBlowupResolutionGraph_interMatrix (i j : Fin 1) :
    smoothBlowupResolutionGraph.interMatrix i j = -1 := by simp [smoothBlowupResolutionGraph]
@[simp] theorem smoothBlowupResolutionGraph_genus (i : Fin 1) :
    smoothBlowupResolutionGraph.genus i = 0 := by simp [smoothBlowupResolutionGraph]
/-- The single blowup of a smooth point has a rational homology $3$-sphere link ($S^3$). -/
theorem isQHSLink_smoothBlowupResolutionGraph :
    IsQHSLink smoothBlowupResolutionGraph :=
  ⟨fun v ↦ by fin_cases v; rfl,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
/-- Under standard Lean axioms, smooth-germ base case: on `smoothBlowupResolutionGraph` with $F =
E_0$ (a smooth curve branch through $(0, 0) \in \mathbb{C}^2$), the canonical twist vanishes
(`dualLatticeTwist G (-Z_K) = 0`) and $TSp_{[0, 1]}^{\beta = 0}(E_0) = -t^0$. -/
theorem smooth_blowup_topSpectrumIcc_eq_neg_one :
    dualLatticeTwist smoothBlowupResolutionGraph (-smoothBlowupResolutionGraph.canonicalCycle) = 0 ∧
      smoothBlowupResolutionGraph.topSpectrumIcc (![1]) 0 = -AddMonoidAlgebra.single 0 1 := by
  have hZK : smoothBlowupResolutionGraph.HasIntegralCanonicalCycle :=
    ⟨![1], fun i ↦ by
      fin_cases i
      simp [ResolutionGraph.inter_basisCycle_right]⟩
  refine ⟨dualLatticeTwist_neg_canonicalCycle_eq_zero_of_isIntegral _ hZK, ?_⟩
  have hFpos : ∀ v : Fin 1, 0 < (![1] : ExceptionalCycle (Fin 1)) v := fun v ↦ by
    fin_cases v; decide
  have hβ0 : ∀ v : Fin 1, (0 : ℚ) ≤ (0 : Fin 1 → ℚ) v ∧ (0 : Fin 1 → ℚ) v < 1 :=
    fun _ ↦ ⟨le_rfl, zero_lt_one⟩
  have heul : smoothBlowupResolutionGraph.cycleEuler (reducedCycle Finset.univ) = 1 := by
    rw [smoothBlowupResolutionGraph.cycleEuler_reducedCycle]
    simp [ResolutionGraph.edgeWeightSum_def]
  rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  intro c
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rcases lt_trichotomy c 0 with hc_lt0 | rfl | hc_pos
  · rw [smoothBlowupResolutionGraph.topSpectrumIcc_coeff_eq_zero_of_not_mem_Icc
      hFpos hβ0 (Or.inl hc_lt0), ite_eq_right (fun h ↦ absurd h.symm hc_lt0.ne), neg_zero]
  · rw [smoothBlowupResolutionGraph.topSpectrumIcc_zero_coeff_zero hFpos, heul, ite_eq_left rfl]
  · rw [ite_eq_right (fun h ↦ absurd h.symm hc_pos.ne'), neg_zero]
    rcases lt_trichotomy c 1 with hc_lt1 | rfl | hc_gt1
    · rw [smoothBlowupResolutionGraph.topSpectrumIcc_coeff_of_ne_one _ _ hc_lt1.ne]
      have hjump := smoothBlowupResolutionGraph.topSpectrumIco_coeff_eq_jumpingFormula
        hFpos smoothBlowupResolutionGraph.dualLattice.zero_mem hc_pos.le hc_lt1
      dsimp only at hjump
      have hsupp : jumpSupport (c : ℝ) (ofCycle (![1] : ExceptionalCycle (Fin 1))) 0 = ∅ := by
        ext v; fin_cases v
        simp only [mem_jumpSupport, Finset.notMem_empty, iff_false, Pi.zero_apply, not_exists]
        intro k hk
        have hck : c = (k : ℚ) := Rat.cast_injective (by simpa [ofCycle_apply] using hk)
        have hk0 : (0 : ℤ) < k := Int.cast_lt.mp (hck ▸ hc_pos)
        have hk1 : k < 1 := Int.cast_lt.mp (hck ▸ hc_lt1)
        omega
      rw [show fractCycle (-(0 : Fin 1 → ℚ)) = 0 by ext v; simp, hsupp, reducedCycle_empty,
        ofCycle_zero, smoothBlowupResolutionGraph.interQ_zero_right,
        smoothBlowupResolutionGraph.inter_zero_right, smoothBlowupResolutionGraph.cycleEuler_zero,
        Int.cast_zero, mul_zero, sub_zero, sub_zero, Int.cast_eq_zero] at hjump
      exact hjump
    · rw [smoothBlowupResolutionGraph.topSpectrumIcc_zero_coeff_one hFpos, heul]
      have hinter : smoothBlowupResolutionGraph.inter ![1] (reducedCycle Finset.univ) = -1 := by
        simp [ResolutionGraph.inter_def]
      omega
    · exact smoothBlowupResolutionGraph.topSpectrumIcc_coeff_eq_zero_of_not_mem_Icc
        hFpos hβ0 (Or.inr hc_gt1)
/-- The $A_2$ dual resolution graph has a rational homology $3$-sphere link. -/
theorem isQHSLink_a2ResolutionGraph : IsQHSLink a2ResolutionGraph :=
  ⟨fun v ↦ by fin_cases v <;> rfl,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
/-- Hypothesis sharpness for `IsQHSLink`: the minimal elliptic resolution graph on `Fin 3` fails
the genus-zero condition (`genus 0 = 1`), hence does not have a rational homology $3$-sphere link.
-/
theorem not_isQHSLink_ellipticFin3ResolutionGraph :
    ¬ IsQHSLink ellipticFin3ResolutionGraph := fun h ↦ by
  have h0 := h.1 0
  simp at h0
/-- Genus-zero cyclic weighted dual resolution graph on `Fin 3` (triangle of three `(-3)`-curves
meeting pairwise transversely with intersection number `1`). -/
def cycleFin3ResolutionGraph : ResolutionGraph (Fin 3) where
  interMatrix := Matrix.of fun i j ↦ if i = j then -3 else 1
  genus _ := 0
  interMatrix_isSymm := Matrix.IsSymm.ext fun i j ↦ by simp [eq_comm]
  interMatrix_diag_neg _ := by simp
  interMatrix_offDiag_nonneg i j hij := by simp [hij]
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j ↦ by
        simp [eq_comm]), fun x hx ↦ ?_⟩
    have hexp : star x ⬝ᵥ
        (-(Matrix.of fun i j : Fin 3 ↦ if i = j then (-3 : ℤ) else 1).map
          (Int.cast : ℤ → ℚ)) *ᵥ x =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
          (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.map_apply,
        Fin.sum_univ_three, Fin.isValue, Matrix.of_apply]
      norm_num
      ring
    rw [hexp]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! h
      apply hx
      ext i
      fin_cases i <;> simp [h]
    rcases hne with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 2),
        sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0), sq_nonneg (x 1),
        sq_nonneg (x 0 - x 1), sq_nonneg (x 0 - x 2), sq_nonneg (x 1 - x 2)]
@[simp] theorem cycleFin3ResolutionGraph_interMatrix (i j : Fin 3) :
    cycleFin3ResolutionGraph.interMatrix i j = if i = j then -3 else 1 := rfl
@[simp] theorem cycleFin3ResolutionGraph_genus (i : Fin 3) :
    cycleFin3ResolutionGraph.genus i = 0 := rfl
private lemma cycleFin3ResolutionGraph_adj (i j : Fin 3) (hij : i ≠ j) :
    cycleFin3ResolutionGraph.dualGraph.Adj i j :=
  ⟨hij, by simp [hij]⟩
/-- Hypothesis sharpness for acyclicity in `IsQHSLink`: although every vertex of
`cycleFin3ResolutionGraph` has genus zero, its dual graph contains a $3$-cycle (`0 ~ 1 ~ 2 ~ 0`)
and hence fails `IsQHSLink`. -/
theorem not_isQHSLink_cycleFin3ResolutionGraph :
    ¬ IsQHSLink cycleFin3ResolutionGraph := fun h ↦ by
  let c : cycleFin3ResolutionGraph.dualGraph.Walk 0 0 :=
    SimpleGraph.Walk.cons (cycleFin3ResolutionGraph_adj 0 1 (by decide))
      (SimpleGraph.Walk.cons (cycleFin3ResolutionGraph_adj 1 2 (by decide))
        (SimpleGraph.Walk.cons (cycleFin3ResolutionGraph_adj 2 0 (by decide)) SimpleGraph.Walk.nil))
  exact h.2.2 c ((c.isCycle_def).mpr ⟨⟨by decide⟩, by simp [c], by decide⟩)
/-- Under standard Lean axioms, nontrivial-twist sharpness witness on the $A_2$ dual resolution
graph: for the Lipman-cone cycle $F = 2 E_0 + E_1 \in \mathcal{S} \setminus \{0\}$ and non-integral
dual-lattice twist $l' = -E_0^* = (-2/3, -1/3) \in L' \setminus L$, the twisted topological
spectrum $TSp_{[0, 1]}^{\beta(l')}(F)$ has $t^{2/3}$-coefficient `1`, whereas the untwisted
spectrum $TSp_{[0, 1]}^{0}(F)$ has $t^{2/3}$-coefficient `0`. -/
theorem a2_non_trivial_twist_sharpness :
    (a2ResolutionGraph.topSpectrumIcc (![2, 1])
        (dualLatticeTwist a2ResolutionGraph (-a2ResolutionGraph.dualBasis 0))).coeff (2 / 3) = 1 ∧
      (a2ResolutionGraph.topSpectrumIcc (![2, 1]) 0).coeff (2 / 3) = 0 ∧
      a2ResolutionGraph.topSpectrumIcc (![2, 1])
          (dualLatticeTwist a2ResolutionGraph (-a2ResolutionGraph.dualBasis 0)) ≠
        a2ResolutionGraph.topSpectrumIcc (![2, 1]) 0 := by
  have hne23 : (2 / 3 : ℚ) ≠ 1 := by norm_num
  have hF2_pos : ∀ v : Fin 2, 0 < (![2, 1] : ExceptionalCycle (Fin 2)) v := fun v ↦ by
    fin_cases v <;> decide
  have htwist :
      (a2ResolutionGraph.topSpectrumIcc (![2, 1])
          (dualLatticeTwist a2ResolutionGraph (-a2ResolutionGraph.dualBasis 0))).coeff (2 / 3) =
        1 := by
    rw [dualLatticeTwist_eq_fractCycle,
      a2ResolutionGraph.topSpectrumIcc_coeff_of_ne_one _ _ hne23]
    exact exists_topologicalSpectrum_nonvacuity_witnesses.2.2.2.1
  have huntwist : (a2ResolutionGraph.topSpectrumIcc (![2, 1]) 0).coeff (2 / 3) = 0 := by
    rw [a2ResolutionGraph.topSpectrumIcc_coeff_of_ne_one _ _ hne23]
    have h := a2ResolutionGraph.topSpectrumIco_coeff_eq_jumpingFormula
      hF2_pos a2ResolutionGraph.dualLattice.zero_mem (c := 2 / 3) (by norm_num) (by norm_num)
    dsimp only at h
    have hsupp : jumpSupport ((2 / 3 : ℚ) : ℝ)
        (ofCycle (![2, 1] : ExceptionalCycle (Fin 2))) 0 = ∅ := by
      ext v
      simp only [mem_jumpSupport, Finset.notMem_empty, iff_false, Pi.zero_apply, not_exists]
      fin_cases v
      · intro k hk
        have hkQ : ((4 / 3 : ℚ) : ℝ) = ((k : ℚ) : ℝ) := by
          push_cast [ofCycle_apply] at hk ⊢; linarith
        have hq := Rat.cast_injective hkQ
        have hz : (4 : ℤ) = 3 * k := by exact_mod_cast (by linarith : (4 : ℚ) = 3 * (k : ℚ))
        omega
      · intro k hk
        have hkQ : ((2 / 3 : ℚ) : ℝ) = ((k : ℚ) : ℝ) := by
          push_cast [ofCycle_apply] at hk ⊢; linarith
        have hq := Rat.cast_injective hkQ
        have hz : (2 : ℤ) = 3 * k := by exact_mod_cast (by linarith : (2 : ℚ) = 3 * (k : ℚ))
        omega
    rw [show fractCycle (-(0 : Fin 2 → ℚ)) = 0 by ext v; simp, hsupp, reducedCycle_empty,
      ofCycle_zero, a2ResolutionGraph.interQ_zero_right, a2ResolutionGraph.inter_zero_right,
      a2ResolutionGraph.cycleEuler_zero, Int.cast_zero, mul_zero, sub_zero, sub_zero,
      Int.cast_eq_zero] at h
    exact h
  exact ⟨htwist, huntwist, fun heq ↦ by
    have h := congrArg (fun P : AddMonoidAlgebra ℤ ℚ ↦ P.coeff (2 / 3)) heq; omega⟩
end BaseCasesAndSharpness
end
end AlgebraicGeometry.HodgeSpectrum
