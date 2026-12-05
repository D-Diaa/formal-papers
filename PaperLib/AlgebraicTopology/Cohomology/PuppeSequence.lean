module

public import PaperLib.AlgebraicTopology.Cohomology.Reduced
public import PaperLib.AlgebraicTopology.SingularHomology.PuppeSequence

import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# Cohomological Cylinder Collapse and Mapping-Cone Puppe Sequence

For any continuous map $f \colon X \to Y$ and objects $R, M$ in a $k$-linear abelian category
$\mathcal{C}$ with small coproducts, collapsing the source face $A_f \subseteq \mathrm{M}_f$ to
the cone apex $v_f \in \mathrm{C}_f$ induces natural $k$-linear isomorphisms
$\widetilde{H}^n(\mathrm{C}_f; R, M) \xleftarrow{\sim} H^n(\mathrm{C}_f, \{v_f\}; R, M)
\xrightarrow{\sim} H^n(\mathrm{M}_f, A_f; R, M)$ in every degree $n \in \mathbb{N}$. Transporting
the pair cohomology sequence of $(\mathrm{M}_f, A_f)$ along $\mathrm{M}_f \simeq_{\mathrm{h}} Y$
and $X \simeq_{\mathrm{t}} A_f$ produces the natural Puppe long exact cohomology sequence and
characterizes cohomological equivalences via $\widetilde{H}^n(\mathrm{C}_f; R, M) = 0$.

## Main declarations

- `TauCeti.isIso_mappingConeApexPair_π_comp_reducedSingularCohomologyπ`,
  `TauCeti.mappingConeRelToReducedCohomologyIso`, `TauCeti.mappingConeFromCylinderCohomologyIso`,
  `TauCeti.isIso_singularCohomologyMap_mappingConeFromCylinderPairMap`: natural apex relative and
  cylinder-collapse isomorphisms in every degree $n \in \mathbb{N}$.
- `TauCeti.mappingConeCohomologyι`, `TauCeti.mappingConeCohomologyι_succ`,
  `TauCeti.reducedSingularCohomologyπ_comp_mappingConeCohomologyι_zero`,
  `TauCeti.mappingConeCohomologyι_naturality`, `TauCeti.mappingConeCohomologyδ`,
  `TauCeti.mappingConeCohomologyδ_naturality`: natural Puppe base and coboundary morphisms.
- `TauCeti.mono_mappingConeCohomologyι_zero`, `TauCeti.mappingConeCohomology_exact_cone`,
  `TauCeti.mappingConeCohomology_exact_target`, `TauCeti.mappingConeCohomology_exact_source`,
  `TauCeti.forall_isIso_singularCohomologyMap_iff_isZero_reducedSingularCohomology_mappingCone`:
  Puppe long exact cohomology sequence and cohomological equivalence acyclicity criterion.
- `TauCeti.isZero_reducedSingularCohomology_mappingCone_homotopyEquiv`,
  `TauCeti.isZero_reducedSingularCohomology_mappingCone_sphere_id`,
  `TauCeti.nontrivial_reducedSingularCohomology_two_mappingCone_sphere_const`,
  `TauCeti.not_isZero_reducedSingularCohomology_two_mappingCone_sphere_const`: positive and
  negative $\mathbb{Z}$-acyclicity witnesses on $S^1$.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory Limits Topology Set unitInterval

universe w v u

/-! ### 1. Cylinder collapse and apex relative cohomology isomorphisms -/

section CollapseCohomology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- **Apex relative identification**: in every degree `n : ℕ`, the composite
`Hⁿ(C_f, {v_f}; R, M) ⟶ Hⁿ(C_f; R, M) ⟶ H̃ⁿ(C_f; R, M)` is an isomorphism of `k`-modules. -/
theorem isIso_mappingConeApexPair_π_comp_reducedSingularCohomologyπ (n : ℕ) :
    IsIso ((mappingConeApexPair f).singularCohomologyπ R k M n ≫
      (TopCat.of (MappingCone f)).reducedSingularCohomologyπ R k M n) :=
  isIso_ofSubset_singularCohomologyπ_comp_reducedSingularCohomologyπ R k M
    ({MappingCone.apex f} : Set (MappingCone f)) n

/-- **Apex relative-to-reduced cohomology isomorphism**
`Hⁿ(C_f, {v_f}; R, M) ≅ H̃ⁿ(C_f; R, M)` in every degree `n : ℕ` (including `n = 0`). -/
def mappingConeRelToReducedCohomologyIso (n : ℕ) :
    (mappingConeApexPair f).singularCohomology R k M n ≅
      (TopCat.of (MappingCone f)).reducedSingularCohomology R k M n :=
  reducedSingularCohomologyIsoOfSubsetSingleton R k M (MappingCone.apex f) n

/-- Explicit formula for `(TauCeti.mappingConeRelToReducedCohomologyIso).hom`. -/
lemma mappingConeRelToReducedCohomologyIso_hom (n : ℕ) :
    (mappingConeRelToReducedCohomologyIso R k M f n).hom =
      (mappingConeApexPair f).singularCohomologyπ R k M n ≫
        (TopCat.of (MappingCone f)).reducedSingularCohomologyπ R k M n :=
  reducedSingularCohomologyIsoOfSubsetSingleton_hom R k M (MappingCone.apex f) n

variable {f} in
/-- **Naturality of `TauCeti.mappingConeRelToReducedCohomologyIso`** under commutative squares
`g.comp f = f'.comp h`. -/
@[reassoc]
lemma mappingConeRelToReducedCohomologyIso_hom_naturality
    {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) (n : ℕ) :
    TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
          (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))) n ≫
      (mappingConeRelToReducedCohomologyIso R k M f n).hom =
    (mappingConeRelToReducedCohomologyIso R k M f' n).hom ≫
      TopCat.reducedSingularCohomologyMap
        (TopCat.ofHom (MappingCone.map f f' h g hcomm)) n :=
  reducedSingularCohomologyIsoOfSubsetSingleton_hom_naturality R k M
    (MappingCone.map f f' h g hcomm) (MappingCone.map_apex hcomm) n

private lemma isIso_ofSubsetMap_id_of_homotopy_coh {Z : TopCat.{w}} {B N : Set Z}
    (hBN : Set.MapsTo (𝟙 Z) B N) {ρ : Z ⟶ Z} (H : (TopCat.Hom.hom (𝟙 Z)).Homotopy ρ.hom)
    (hB : ∀ (τ : I) (z : Z), z ∈ B → H (τ, z) ∈ B)
    (hN : ∀ (τ : I) (z : Z), z ∈ N → H (τ, z) ∈ N) (hρ : Set.MapsTo ρ N B) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 Z) hBN) n) := by
  refine TopPair.isIso_singularCohomologyMap _ (TopPair.ofSubsetMap ρ hρ) ?_ ?_ R k M n
  · rw [← TopPair.ofSubsetMap_comp _ _ hBN hρ (hρ.comp hBN),
      ← TopPair.ofSubsetMap_id (B := B) fun _ hx ↦ hx]
    simpa only [Category.id_comp] using (TopPair.ofSubsetHomotopy H hB).symm
  · rw [← TopPair.ofSubsetMap_comp _ _ hρ hBN (hBN.comp hρ),
      ← TopPair.ofSubsetMap_id (B := N) fun _ hx ↦ hx]
    simpa only [Category.comp_id] using (TopPair.ofSubsetHomotopy H hN).symm

private lemma isIso_ofSubsetMap_id_of_contractible_coh {Z : Type w} [TopologicalSpace Z]
    {S S' : Set Z} (hSS' : Set.MapsTo (𝟙 (TopCat.of Z)) S S')
    [ContractibleSpace S] [ContractibleSpace S'] (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of Z)) hSS') n) := by
  let α := TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
    (TopPair.ofSubsetMap (𝟙 (TopCat.of Z)) hSS') n
  let β := (TopPair.ofSubset (X := TopCat.of Z) S).singularCohomologyπ R k M n ≫
    (TopCat.of Z).reducedSingularCohomologyπ R k M n
  have hβ : IsIso β := isIso_ofSubset_singularCohomologyπ_comp_reducedSingularCohomologyπ R k M S n
  have h2 : IsIso ((TopPair.ofSubset (X := TopCat.of Z) S').singularCohomologyπ R k M n ≫
      (TopCat.of Z).reducedSingularCohomologyπ R k M n) :=
    isIso_ofSubset_singularCohomologyπ_comp_reducedSingularCohomologyπ R k M S' n
  have hfac : α ≫ β = (TopPair.ofSubset (X := TopCat.of Z) S').singularCohomologyπ R k M n ≫
      (TopCat.of Z).reducedSingularCohomologyπ R k M n :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
        (R := R) (k := k) (M := M) hSS' n))
  have : IsIso (α ≫ β) := hfac.symm ▸ h2
  exact IsIso.of_isIso_comp_right α β

private lemma isIso_cylCollar_thickening_coh (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCylinder f)))
        (MappingCylinder.mapsTo_range_incl_collarSet f)) n) :=
  isIso_ofSubsetMap_id_of_homotopy_coh R k M
    (MappingCylinder.mapsTo_range_incl_collarSet f) (MappingCylinder.collarHomotopy f)
    (MappingCylinder.collarHomotopy_mem_range_incl f)
    (MappingCylinder.collarHomotopy_mem_collarSet f)
    (MappingCylinder.mapsTo_collarRetract_collarSet_range_incl f) n

private lemma isIso_coneCollar_thickening_coh (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCone f)))
        (mapsTo_singleton.2 (MappingCone.apex_mem_upperConeSet f))) n) :=
  isIso_ofSubsetMap_id_of_contractible_coh R k M
    (mapsTo_singleton.2 (MappingCone.apex_mem_upperConeSet f)) n

/-- **Cohomological cylinder-collapse theorem**: in every degree `n : ℕ` (including `n = 0`), the
pair collapse map `q_f : (M_f, A_f) ⟶ (C_f, {v_f})` induces an isomorphism
`Hⁿ(C_f, {v_f}; R, M) ⟶ Hⁿ(M_f, A_f; R, M)` on relative singular cohomology. -/
theorem isIso_singularCohomologyMap_mappingConeFromCylinderPairMap (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (mappingConeFromCylinderPairMap f) n) := by
  let Z_cyl : Set (TopCat.of (MappingCylinder f)) := MappingCylinder.lowerClosedSet f
  let B_cyl : Set (TopCat.of (MappingCylinder f)) := MappingCylinder.collarSet f
  let Z_cone : Set (TopCat.of (MappingCone f)) := MappingCone.lowerClosedSet f
  let B_cone : Set (TopCat.of (MappingCone f)) := MappingCone.upperConeSet f
  have h_thick_cyl := isIso_cylCollar_thickening_coh R k M f n
  have h_thick_cone := isIso_coneCollar_thickening_coh R k M f n
  have h_exc_cyl : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.excisionMap Z_cylᶜ B_cyl) n) := by
    refine TopPair.isIso_singularCohomologyMap_excisionMap_compl R k M B_cyl Z_cyl ?_ n
    rw [(MappingCylinder.isClosed_lowerClosedSet f).closure_eq,
      (MappingCylinder.isOpen_collarSet f).interior_eq]
    exact MappingCylinder.lowerClosedSet_subset_collarSet f
  have h_exc_cone : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (TopPair.excisionMap Z_coneᶜ B_cone) n) := by
    refine TopPair.isIso_singularCohomologyMap_excisionMap_compl R k M B_cone Z_cone ?_ n
    rw [(MappingCone.isClosed_lowerClosedSet f).closure_eq,
      (MappingCone.isOpen_upperConeSet f).interior_eq]
    exact MappingCone.lowerClosedSet_subset_upperConeSet f
  have h_inter_pair := MappingCylinder.isIso_interPairMap_complLowerClosed f
  let φ := TopPair.interPairMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
    (MappingCylinder.mapsTo_fromMappingCylinder_compl_lowerClosedSet f)
    (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f)
  have h_inter : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) φ n) :=
    ⟨TopPair.singularCohomologyMap (inv φ) n,
      by rw [← TopPair.singularCohomologyMap_comp, IsIso.inv_hom_id,
          TopPair.singularCohomologyMap_id],
      by rw [← TopPair.singularCohomologyMap_comp, IsIso.hom_inv_id,
          TopPair.singularCohomologyMap_id]⟩
  have hsq_exc := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n)
    (TopPair.interPairMap_comp_excisionMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
      (MappingCylinder.mapsTo_fromMappingCylinder_compl_lowerClosedSet f)
      (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f))
  rw [TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp] at hsq_exc
  let q_col := TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.fromMappingCylinder f))
    (MappingCylinder.mapsTo_fromMappingCylinder_collarSet f)
  have h_col : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) q_col n) := by
    have : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) q_col n ≫
        TopPair.singularCohomologyMap (TopPair.excisionMap Z_cylᶜ B_cyl) n) :=
      hsq_exc ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h_exc_cone h_inter
    exact IsIso.of_isIso_comp_right _
      (TopPair.singularCohomologyMap (TopPair.excisionMap Z_cylᶜ B_cyl) n)
  let j_cone := TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCone f)))
    (mapsTo_singleton.2 (MappingCone.apex_mem_upperConeSet f))
  let j_cyl := TopPair.ofSubsetMap (𝟙 (TopCat.of (MappingCylinder f)))
    (MappingCylinder.mapsTo_range_incl_collarSet f)
  have hsq_thick : mappingConeFromCylinderPairMap f ≫ j_cone = j_cyl ≫ q_col := by
    rw [mappingConeFromCylinderPairMap_def]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hsq_H := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · n) hsq_thick
  rw [TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp] at hsq_H
  have : IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) j_cone n ≫
      TopPair.singularCohomologyMap (mappingConeFromCylinderPairMap f) n) :=
    hsq_H.symm ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h_col h_thick_cyl
  exact IsIso.of_isIso_comp_left (TopPair.singularCohomologyMap j_cone n) _

/-- **Bundled cylinder-collapse cohomology isomorphism**
`Hⁿ(C_f, {v_f}; R, M) ≅ Hⁿ(M_f, A_f; R, M)` in every degree `n : ℕ`. -/
def mappingConeFromCylinderCohomologyIso (n : ℕ) :
    (mappingConeApexPair f).singularCohomology R k M n ≅
      (mappingCylinderSourcePair f).singularCohomology R k M n :=
  @asIso _ _ _ _
    (TopPair.singularCohomologyMap (R := R) (k := k) (M := M)
      (mappingConeFromCylinderPairMap f) n)
    (isIso_singularCohomologyMap_mappingConeFromCylinderPairMap R k M f n)

/-- Explicit formula for `(TauCeti.mappingConeFromCylinderCohomologyIso).hom`. -/
@[simp, grind =]
lemma mappingConeFromCylinderCohomologyIso_hom (n : ℕ) :
    (mappingConeFromCylinderCohomologyIso R k M f n).hom =
      TopPair.singularCohomologyMap (mappingConeFromCylinderPairMap f) n := (rfl)

end CollapseCohomology

/-! ### 2. Natural Puppe long exact cohomology sequence and acyclicity criterion -/

section PuppeExactSequence

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)
  {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

private lemma coneApexCohomologyπ_naturality
    {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) (n : ℕ) :
    (mappingConeApexPair f').singularCohomologyπ R k M n ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.map f f' h g hcomm)) n =
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
            (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))) n ≫
        (mappingConeApexPair f).singularCohomologyπ R k M n := by
  have h1 := TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := M)
    (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
      (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))) n
  rwa [TopPair.ofSubsetMap_fst] at h1

/-- **The Puppe base cohomology morphism**
`j̄_f^* : H̃ⁿ(C_f; R, M) ⟶ Hⁿ(Y; R, M)`, defined as the composite
`H̃ⁿ(C_f; R, M) ≅ Hⁿ(C_f, {v_f}; R, M) ⟶ Hⁿ(C_f; R, M) ⟶ Hⁿ(Y; R, M)` along `MappingCone.mkBase f`.
-/
def mappingConeCohomologyι (n : ℕ) :
    (TopCat.of (MappingCone f)).reducedSingularCohomology R k M n ⟶
      (TopCat.of Y).singularCohomology R k M n :=
  (mappingConeRelToReducedCohomologyIso R k M f n).inv ≫
    (mappingConeApexPair f).singularCohomologyπ R k M n ≫
    TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) n

/-- Explicit definition of `TauCeti.mappingConeCohomologyι`. -/
lemma mappingConeCohomologyι_def (n : ℕ) :
    mappingConeCohomologyι R k M f n =
      (mappingConeRelToReducedCohomologyIso R k M f n).inv ≫
        (mappingConeApexPair f).singularCohomologyπ R k M n ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) n := (rfl)

/-- Precomposing `TauCeti.mappingConeCohomologyι` with
`(TauCeti.mappingConeRelToReducedCohomologyIso).hom` recovers relative restriction followed by
pullback along `MappingCone.mkBase f`. -/
@[reassoc (attr := simp)]
theorem mappingConeRelToReducedCohomologyIso_hom_comp_mappingConeCohomologyι (n : ℕ) :
    (mappingConeRelToReducedCohomologyIso R k M f n).hom ≫
        mappingConeCohomologyι R k M f n =
      (mappingConeApexPair f).singularCohomologyπ R k M n ≫
        TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) n :=
  Iso.hom_inv_id_assoc _ _

/-- **Comparison with `MappingCone.mkBase` in positive degrees**: for `n + 1`,
`TauCeti.mappingConeCohomologyι` coincides directly with pullback `(j_f)^*` along
`MappingCone.mkBase f`. -/
@[simp, grind =]
theorem mappingConeCohomologyι_succ (n : ℕ) :
    mappingConeCohomologyι R k M f (n + 1) =
      TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) (n + 1) := by
  have h1 := mappingConeRelToReducedCohomologyIso_hom_comp_mappingConeCohomologyι R k M f (n + 1)
  have h2 : (mappingConeRelToReducedCohomologyIso R k M f (n + 1)).hom =
      (mappingConeApexPair f).singularCohomologyπ R k M (n + 1) :=
    (mappingConeRelToReducedCohomologyIso_hom R k M f (n + 1)).trans (Category.comp_id _)
  exact (cancel_epi (mappingConeRelToReducedCohomologyIso R k M f (n + 1)).hom).1
    (h1.trans (congrArg (· ≫ _) h2.symm))

/-- **Comparison with `MappingCone.mkBase` in degree zero**: precomposing
`TauCeti.mappingConeCohomologyι` with `TopCat.reducedSingularCohomologyπ` subtracts evaluation at
`MappingCone.apex f` from `(MappingCone.mkBase f)^*`. -/
theorem reducedSingularCohomologyπ_comp_mappingConeCohomologyι_zero :
    (TopCat.of (MappingCone f)).reducedSingularCohomologyπ R k M 0 ≫
        mappingConeCohomologyι R k M f 0 =
      TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) 0 -
        (TopCat.of (MappingCone f)).singularCohomology₀Eval R k M (MappingCone.apex f) ≫
          (TopCat.of Y).singularCohomology₀η R k M := by
  let Z := TopCat.of (MappingCone f)
  let v := MappingCone.apex f
  let P := mappingConeApexPair f
  let vP : P.snd := ⟨v, rfl⟩
  let s := biprod.inr ≫ (Z.singularCohomology₀SplitIso R k M v).inv
  have hker : s ≫ TopCat.singularCohomologyMap P.map 0 = 0 := by
    have : Unique P.snd := ⟨⟨vP⟩, fun ⟨_, hx⟩ ↦ Subtype.ext (mem_singleton_iff.1 hx)⟩
    have hcomp : IsIso (P.snd.singularCohomology₀η R k M ≫
        P.snd.singularCohomology₀Eval R k M vP) := by
      rw [P.snd.singularCohomology₀η_comp_singularCohomology₀Eval R k M vP]; infer_instance
    have hiso_ev : IsIso (P.snd.singularCohomology₀Eval R k M vP) :=
      IsIso.of_isIso_comp_left (P.snd.singularCohomology₀η R k M)
        (P.snd.singularCohomology₀Eval R k M vP)
    exact (cancel_mono (P.snd.singularCohomology₀Eval R k M vP)).1 <|
      ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
        (TopCat.singularCohomologyMap_comp_singularCohomology₀Eval P.map vP)).trans
        (Z.inr_singularCohomology₀SplitIso_inv_comp_eval R k M v))).trans zero_comp.symm
  obtain ⟨g, hg⟩ := (P.singularCohomology_exact_space R k M 0).lift' _ hker
  have hg' : g ≫ P.singularCohomologyπ R k M 0 = s := hg
  have hg_iso : g ≫ (mappingConeRelToReducedCohomologyIso R k M f 0).hom = 𝟙 _ := by
    rw [mappingConeRelToReducedCohomologyIso_hom]
    exact ((Category.assoc g _ _).symm.trans
      (congrArg (· ≫ Z.reducedSingularCohomologyπ R k M 0) hg')).trans
      (Z.inr_singularCohomology₀SplitIso_inv_comp_π R k M v)
  have hginv : (mappingConeRelToReducedCohomologyIso R k M f 0).inv = g :=
    (cancel_mono (mappingConeRelToReducedCohomologyIso R k M f 0).hom).1
      ((Iso.inv_hom_id _).trans hg_iso.symm)
  have hι_eq : mappingConeCohomologyι R k M f 0 =
      s ≫ TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) 0 :=
    (congrArg (· ≫ (P.singularCohomologyπ R k M 0 ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) 0)) hginv).trans
      ((Category.assoc g _ _).symm.trans (congrArg (· ≫ _) hg'))
  refine (cancel_epi (Z.singularCohomology₀SplitIso R k M v).inv).1 ?_
  apply biprod.hom_ext'
  · rw [TopCat.inl_singularCohomology₀SplitIso_inv_assoc,
      TopCat.singularCohomology₀η_comp_reducedSingularCohomologyπ_assoc, zero_comp,
      Preadditive.comp_sub, Preadditive.comp_sub,
      TopCat.inl_singularCohomology₀SplitIso_inv_assoc, TopCat.singularCohomology₀η_naturality,
      TopCat.inl_singularCohomology₀SplitIso_inv_assoc,
      TopCat.singularCohomology₀η_comp_singularCohomology₀Eval_assoc, sub_self]
  · rw [Preadditive.comp_sub, Preadditive.comp_sub, hι_eq]
    have hlhs : biprod.inr ≫ (Z.singularCohomology₀SplitIso R k M v).inv ≫
        Z.reducedSingularCohomologyπ R k M 0 ≫
        (s ≫ TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) 0) =
        (biprod.inr ≫ (Z.singularCohomology₀SplitIso R k M v).inv ≫
          Z.reducedSingularCohomologyπ R k M 0) ≫
          (s ≫ TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) 0) := by
      simp only [Category.assoc]
    have hrhs : biprod.inr ≫ (Z.singularCohomology₀SplitIso R k M v).inv ≫
        Z.singularCohomology₀Eval R k M v ≫ (TopCat.of Y).singularCohomology₀η R k M =
        (biprod.inr ≫ (Z.singularCohomology₀SplitIso R k M v).inv ≫
          Z.singularCohomology₀Eval R k M v) ≫ (TopCat.of Y).singularCohomology₀η R k M := by
      simp only [Category.assoc]
    rw [hlhs, Z.inr_singularCohomology₀SplitIso_inv_comp_π R k M v, Category.id_comp,
      hrhs, Z.inr_singularCohomology₀SplitIso_inv_comp_eval R k M v, zero_comp, sub_zero]
    rfl

variable {f} in
/-- **Naturality of `TauCeti.mappingConeCohomologyι`** under commutative squares
`g.comp f = f'.comp h`. -/
@[reassoc]
theorem mappingConeCohomologyι_naturality
    {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h) (n : ℕ) :
    TopCat.reducedSingularCohomologyMap (TopCat.ofHom (MappingCone.map f f' h g hcomm)) n ≫
        mappingConeCohomologyι R k M f n =
      mappingConeCohomologyι R k M f' n ≫
        TopCat.singularCohomologyMap (TopCat.ofHom g) n := by
  let π_f : (mappingConeApexPair f).singularCohomology R k M n ⟶
      (TopCat.of (MappingCone f)).singularCohomology R k M n :=
    (mappingConeApexPair f).singularCohomologyπ R k M n
  let π_f' : (mappingConeApexPair f').singularCohomology R k M n ⟶
      (TopCat.of (MappingCone f')).singularCohomology R k M n :=
    (mappingConeApexPair f').singularCohomologyπ R k M n
  rw [← cancel_epi (mappingConeRelToReducedCohomologyIso R k M f' n).hom]
  change _ ≫ _ ≫ ((mappingConeRelToReducedCohomologyIso R k M f n).inv ≫ π_f ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f)) n) =
    _ ≫ ((mappingConeRelToReducedCohomologyIso R k M f' n).inv ≫ π_f' ≫
      TopCat.singularCohomologyMap (TopCat.ofHom (MappingCone.mkBase f')) n) ≫ _
  simp only [← mappingConeRelToReducedCohomologyIso_hom_naturality_assoc R k M hcomm n,
    Category.assoc, Iso.hom_inv_id_assoc]
  have hnat : π_f' ≫ TopCat.singularCohomologyMap
        (TopCat.ofHom (MappingCone.map f f' h g hcomm)) n =
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
            (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))) n ≫ π_f :=
    coneApexCohomologyπ_naturality R k M f hcomm n
  rw [← Category.assoc, ← hnat, Category.assoc, ← TopCat.singularCohomologyMap_comp,
    ← TopCat.ofHom_comp, MappingCone.map_comp_mkBase, TopCat.ofHom_comp,
    TopCat.singularCohomologyMap_comp]

/-- **The Puppe coboundary morphism**
`δ_{C_f}^n : Hⁿ(X; R, M) ⟶ H̃ᵐ(C_f; R, M)` (`n + 1 = m`), transported from the connecting morphism
of the mapping-cylinder pair `(M_f, A_f)` along the source homeomorphism `X ≃ₜ A_f` and the
isomorphisms `Hᵐ(M_f, A_f; R, M) ≅ Hᵐ(C_f, {v_f}; R, M) ≅ H̃ᵐ(C_f; R, M)`. -/
def mappingConeCohomologyδ (n m : ℕ) (h : n + 1 = m := by lia) :
    (TopCat.of X).singularCohomology R k M n ⟶
      (TopCat.of (MappingCone f)).reducedSingularCohomology R k M m :=
  TopCat.singularCohomologyMap (TopCat.ofHom (MappingCylinder.inclHomeomorph f).symm) n ≫
    (mappingCylinderSourcePair f).singularCohomologyδ R k M n m h ≫
    (mappingConeFromCylinderCohomologyIso R k M f m).inv ≫
    (mappingConeRelToReducedCohomologyIso R k M f m).hom

/-- Explicit definition of `TauCeti.mappingConeCohomologyδ`. -/
lemma mappingConeCohomologyδ_def (n m : ℕ) (h : n + 1 = m := by lia) :
    mappingConeCohomologyδ R k M f n m h =
      TopCat.singularCohomologyMap (TopCat.ofHom (MappingCylinder.inclHomeomorph f).symm) n ≫
        (mappingCylinderSourcePair f).singularCohomologyδ R k M n m h ≫
        (mappingConeFromCylinderCohomologyIso R k M f m).inv ≫
        (mappingConeRelToReducedCohomologyIso R k M f m).hom := (rfl)

variable {f} in
/-- **Naturality of `TauCeti.mappingConeCohomologyδ`** under commutative squares
`g.comp f = f'.comp h`. -/
@[reassoc]
theorem mappingConeCohomologyδ_naturality
    {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {h : C(X, X')} {g : C(Y, Y')} (hcomm : g.comp f = f'.comp h)
    (n m : ℕ) (hm : n + 1 = m := by lia) :
    TopCat.singularCohomologyMap (TopCat.ofHom h) n ≫
        mappingConeCohomologyδ R k M f n m hm =
      mappingConeCohomologyδ R k M f' n m hm ≫
        TopCat.reducedSingularCohomologyMap
          (TopCat.ofHom (MappingCone.map f f' h g hcomm)) m := by
  set ψ_cyl := TopPair.ofSubsetMap (TopCat.ofHom (MappingCylinder.map f f' h g hcomm))
    (MappingCylinder.mapsTo_map_range_incl hcomm)
  set ψ_cone := TopPair.ofSubsetMap (TopCat.ofHom (MappingCone.map f f' h g hcomm))
    (mapsTo_singleton.2 (mem_singleton_iff.2 (MappingCone.map_apex hcomm)))
  let δ_f : (TopCat.of (Set.range (MappingCylinder.incl f))).singularCohomology R k M n ⟶
      (mappingCylinderSourcePair f).singularCohomology R k M m :=
    (mappingCylinderSourcePair f).singularCohomologyδ R k M n m hm
  let δ_f' : (TopCat.of (Set.range (MappingCylinder.incl f'))).singularCohomology R k M n ⟶
      (mappingCylinderSourcePair f').singularCohomology R k M m :=
    (mappingCylinderSourcePair f').singularCohomologyδ R k M n m hm
  change TopCat.singularCohomologyMap (TopCat.ofHom h) n ≫
      (TopCat.singularCohomologyMap (TopCat.ofHom (MappingCylinder.inclHomeomorph f).symm) n ≫
        δ_f ≫ (mappingConeFromCylinderCohomologyIso R k M f m).inv ≫
        (mappingConeRelToReducedCohomologyIso R k M f m).hom) =
    (TopCat.singularCohomologyMap (TopCat.ofHom (MappingCylinder.inclHomeomorph f').symm) n ≫
      δ_f' ≫ (mappingConeFromCylinderCohomologyIso R k M f' m).inv ≫
      (mappingConeRelToReducedCohomologyIso R k M f' m).hom) ≫ _
  have hpair : (mappingConeFromCylinderCohomologyIso R k M f' m).hom ≫
      TopPair.singularCohomologyMap ψ_cyl m =
      TopPair.singularCohomologyMap ψ_cone m ≫
        (mappingConeFromCylinderCohomologyIso R k M f m).hom := by
    have h1 := congrArg (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) · m)
      (mappingCylinderSourcePairMap_comp f hcomm)
    rwa [TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp,
      ← mappingConeFromCylinderCohomologyIso_hom, ← mappingConeFromCylinderCohomologyIso_hom] at h1
  have hinv : TopPair.singularCohomologyMap ψ_cyl m ≫
      (mappingConeFromCylinderCohomologyIso R k M f m).inv =
      (mappingConeFromCylinderCohomologyIso R k M f' m).inv ≫
        TopPair.singularCohomologyMap ψ_cone m := by
    rw [← cancel_epi (mappingConeFromCylinderCohomologyIso R k M f' m).hom,
      ← Category.assoc, hpair, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  let φ_snd : TopCat.of (Set.range (MappingCylinder.incl f)) ⟶
      TopCat.of (Set.range (MappingCylinder.incl f')) := TopPair.Hom.snd ψ_cyl
  have hsnd_map : φ_snd ≫ TopCat.ofHom (MappingCylinder.inclHomeomorph f').symm =
      TopCat.ofHom (MappingCylinder.inclHomeomorph f).symm ≫ TopCat.ofHom h := by
    ext ⟨_, x, rfl⟩
    change (MappingCylinder.inclHomeomorph f').symm
        (φ_snd ⟨MappingCylinder.incl f x, ⟨x, rfl⟩⟩) =
      h ((MappingCylinder.inclHomeomorph f).symm ⟨MappingCylinder.incl f x, ⟨x, rfl⟩⟩)
    rw [MappingCylinder.inclHomeomorph_symm_incl]
    have hφ : φ_snd ⟨MappingCylinder.incl f x, ⟨x, rfl⟩⟩ =
        ⟨MappingCylinder.incl f' (h x), ⟨h x, rfl⟩⟩ := by
      apply Subtype.ext
      refine (TopPair.ofSubsetMap_snd_apply (TopCat.ofHom (MappingCylinder.map f f' h g hcomm))
        (MappingCylinder.mapsTo_map_range_incl hcomm)
        ⟨MappingCylinder.incl f x, ⟨x, rfl⟩⟩).trans ?_
      exact MappingCylinder.map_incl hcomm x
    rw [hφ, MappingCylinder.inclHomeomorph_symm_incl]
  have hδ : δ_f' ≫ TopPair.singularCohomologyMap ψ_cyl m =
      TopCat.singularCohomologyMap φ_snd n ≫ δ_f :=
    TopPair.singularCohomologyδ_naturality ψ_cyl n m hm
  simp only [Category.assoc]
  rw [← mappingConeRelToReducedCohomologyIso_hom_naturality R k M hcomm m,
    ← Category.assoc ((mappingConeFromCylinderCohomologyIso R k M f' m).inv), ← hinv,
    ← Category.assoc δ_f', ← Category.assoc δ_f', hδ,
    Category.assoc, Category.assoc, ← TopCat.singularCohomologyMap_comp_assoc, ← hsnd_map,
    TopCat.singularCohomologyMap_comp_assoc]

private def cylRelToConeRedCohIso (n : ℕ) :
    (mappingCylinderSourcePair f).singularCohomology R k M n ≅
      (TopCat.of (MappingCone f)).reducedSingularCohomology R k M n :=
  (mappingConeFromCylinderCohomologyIso R k M f n).symm ≪≫
    mappingConeRelToReducedCohomologyIso R k M f n

private def cylInclHom : TopCat.of X ⟶ (mappingCylinderSourcePair f).snd :=
  TopCat.ofHom (MappingCylinder.inclHomeomorph f)

private def cylInclSymmHom : (mappingCylinderSourcePair f).snd ⟶ TopCat.of X :=
  TopCat.ofHom (MappingCylinder.inclHomeomorph f).symm

private def cylMkBaseHom : TopCat.of Y ⟶ (mappingCylinderSourcePair f).fst :=
  TopCat.ofHom (MappingCylinder.mkBase f)

private def cylProjHom : (mappingCylinderSourcePair f).fst ⟶ TopCat.of Y :=
  TopCat.ofHom (MappingCylinder.proj f)

private def cylSourceCohomologyIso (n : ℕ) :
    (mappingCylinderSourcePair f).snd.singularCohomology R k M n ≅
      (TopCat.of X).singularCohomology R k M n where
  hom := TopCat.singularCohomologyMap (cylInclHom f) n
  inv := TopCat.singularCohomologyMap (cylInclSymmHom f) n
  hom_inv_id := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
    congr 1; ext a; exact (MappingCylinder.inclHomeomorph f).apply_symm_apply a
  inv_hom_id := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
    congr 1; ext x; exact (MappingCylinder.inclHomeomorph f).symm_apply_apply x

private def cylTargetCohomologyIso (n : ℕ) :
    (mappingCylinderSourcePair f).fst.singularCohomology R k M n ≅
      (TopCat.of Y).singularCohomology R k M n where
  hom := TopCat.singularCohomologyMap (cylMkBaseHom f) n
  inv := TopCat.singularCohomologyMap (cylProjHom f) n
  hom_inv_id := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
    exact TopCat.Homotopy.congr_singularCohomologyMap
      (MappingCylinder.deformation f).toHomotopy.symm R k M n
  inv_hom_id := by
    rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_id]
    have hcomp : cylMkBaseHom f ≫ cylProjHom f = 𝟙 (TopCat.of Y) := by
      ext y; exact MappingCylinder.proj_mkBase y
    rw [hcomp]

private lemma cylTargetCohomologyIso_comm_f (n : ℕ) :
    (cylTargetCohomologyIso R k M f n).hom ≫
        TopCat.singularCohomologyMap (TopCat.ofHom f) n =
      TopCat.singularCohomologyMap (mappingCylinderSourcePair f).map n ≫
        (cylSourceCohomologyIso R k M f n).hom := by
  refine (cancel_epi (cylTargetCohomologyIso R k M f n).inv).1 ?_
  rw [Iso.inv_hom_id_assoc]
  dsimp only [cylTargetCohomologyIso, cylSourceCohomologyIso]
  rw [← TopCat.singularCohomologyMap_comp, ← TopCat.singularCohomologyMap_comp]
  congr 1; ext x
  exact (DFunLike.congr_fun MappingCylinder.proj_comp_subtypeVal_comp_inclHomeomorph x).symm

private lemma cylRelToConeRedCohIso_comm_ι (n : ℕ) :
    (cylRelToConeRedCohIso R k M f n).hom ≫ mappingConeCohomologyι R k M f n =
      (mappingCylinderSourcePair f).singularCohomologyπ R k M n ≫
        (cylTargetCohomologyIso R k M f n).hom := by
  let π_cone : (mappingConeApexPair f).singularCohomology R k M n ⟶
      (mappingConeApexPair f).fst.singularCohomology R k M n :=
    (mappingConeApexPair f).singularCohomologyπ R k M n
  let π_cyl : (mappingCylinderSourcePair f).singularCohomology R k M n ⟶
      (mappingCylinderSourcePair f).fst.singularCohomology R k M n :=
    (mappingCylinderSourcePair f).singularCohomologyπ R k M n
  let coneMkBaseHom : TopCat.of Y ⟶ (mappingConeApexPair f).fst :=
    TopCat.ofHom (MappingCone.mkBase f)
  have hι : mappingConeCohomologyι R k M f n =
      (mappingConeRelToReducedCohomologyIso R k M f n).inv ≫ π_cone ≫
        TopCat.singularCohomologyMap coneMkBaseHom n := rfl
  change _ = π_cyl ≫ _
  rw [← cancel_epi (mappingConeFromCylinderCohomologyIso R k M f n).hom]
  dsimp only [cylRelToConeRedCohIso, cylTargetCohomologyIso, Iso.trans_hom, Iso.symm_hom]
  rw [hι]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hnat : π_cone ≫
        TopCat.singularCohomologyMap (TopPair.Hom.fst (mappingConeFromCylinderPairMap f)) n =
      (mappingConeFromCylinderCohomologyIso R k M f n).hom ≫ π_cyl := by
    rw [mappingConeFromCylinderCohomologyIso_hom]
    exact TopPair.singularCohomologyπ_naturality (R := R) (k := k) (M := M)
      (mappingConeFromCylinderPairMap f) n
  have hbase : cylMkBaseHom f ≫ TopPair.Hom.fst (mappingConeFromCylinderPairMap f) =
      coneMkBaseHom := by
    ext y
    exact (mappingConeFromCylinderPairMap_fst_apply f (MappingCylinder.mkBase f y)).trans
      (MappingCone.fromMappingCylinder_mkBase y)
  rw [← hbase, TopCat.singularCohomologyMap_comp, ← Category.assoc, hnat, Category.assoc]

private lemma cylSourceCohomologyIso_comm_δ (n m : ℕ) (h : n + 1 = m) :
    (cylSourceCohomologyIso R k M f n).hom ≫ mappingConeCohomologyδ R k M f n m h =
      (mappingCylinderSourcePair f).singularCohomologyδ R k M n m h ≫
        (cylRelToConeRedCohIso R k M f m).hom := by
  let δ_cyl : (mappingCylinderSourcePair f).snd.singularCohomology R k M n ⟶
      (mappingCylinderSourcePair f).singularCohomology R k M m :=
    (mappingCylinderSourcePair f).singularCohomologyδ R k M n m h
  have hδ_def : mappingConeCohomologyδ R k M f n m h =
      (cylSourceCohomologyIso R k M f n).inv ≫ δ_cyl ≫
        (cylRelToConeRedCohIso R k M f m).hom := rfl
  rw [hδ_def, Iso.hom_inv_id_assoc]

/-- The composite `H̃ⁿ(C_f; R, M) ⟶ Hⁿ(Y; R, M) ⟶ Hⁿ(X; R, M)` vanishes in every degree `n : ℕ`. -/
@[reassoc (attr := simp)]
theorem mappingConeCohomologyι_comp_singularCohomologyMap (n : ℕ) :
    mappingConeCohomologyι R k M f n ≫ TopCat.singularCohomologyMap (TopCat.ofHom f) n = 0 := by
  rw [← cancel_epi (cylRelToConeRedCohIso R k M f n).hom, comp_zero, ← Category.assoc,
    cylRelToConeRedCohIso_comm_ι, Category.assoc, cylTargetCohomologyIso_comm_f, ← Category.assoc,
    (mappingCylinderSourcePair f).singularCohomologyπ_comp_singularCohomologyMap R k M n,
    zero_comp]

/-- The composite `Hⁿ(Y; R, M) ⟶ Hⁿ(X; R, M) ⟶ H̃ᵐ(C_f; R, M)` (`n + 1 = m`) vanishes in every
degree `n : ℕ`. -/
@[reassoc (attr := simp)]
theorem singularCohomologyMap_comp_mappingConeCohomologyδ
    (n m : ℕ) (h : n + 1 = m := by lia) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) n ≫
      mappingConeCohomologyδ R k M f n m h = 0 := by
  rw [← cancel_epi (cylTargetCohomologyIso R k M f n).hom, comp_zero, ← Category.assoc,
    cylTargetCohomologyIso_comm_f, Category.assoc, cylSourceCohomologyIso_comm_δ, ← Category.assoc,
    (mappingCylinderSourcePair f).singularCohomologyMap_comp_singularCohomologyδ R k M n m h,
    zero_comp]

/-- The composite `Hⁿ(X; R, M) ⟶ H̃ᵐ(C_f; R, M) ⟶ Hᵐ(Y; R, M)` (`n + 1 = m`) vanishes in every
degree `n : ℕ`. -/
@[reassoc (attr := simp)]
theorem mappingConeCohomologyδ_comp_mappingConeCohomologyι
    (n m : ℕ) (h : n + 1 = m := by lia) :
    mappingConeCohomologyδ R k M f n m h ≫ mappingConeCohomologyι R k M f m = 0 := by
  rw [← cancel_epi (cylSourceCohomologyIso R k M f n).hom, comp_zero, ← Category.assoc,
    cylSourceCohomologyIso_comm_δ, Category.assoc, cylRelToConeRedCohIso_comm_ι, ← Category.assoc,
    ((mappingCylinderSourcePair f).shortExact_singularCochainComplexShortComplex R k M).δ_comp
      n m (by simpa),
    zero_comp]

/-- **Degree-zero monomorphy in the Puppe cohomology sequence**:
`0 ⟶ H̃⁰(C_f; R, M) ⟶ H⁰(Y; R, M)` is exact. -/
instance mono_mappingConeCohomologyι_zero : Mono (mappingConeCohomologyι R k M f 0) := by
  have : Mono ((mappingCylinderSourcePair f).singularCohomologyπ R k M 0 ≫
      (cylTargetCohomologyIso R k M f 0).hom) := mono_comp _ _
  rw [show mappingConeCohomologyι R k M f 0 = (cylRelToConeRedCohIso R k M f 0).inv ≫
      ((mappingCylinderSourcePair f).singularCohomologyπ R k M 0 ≫
        (cylTargetCohomologyIso R k M f 0).hom) by
    rw [← cylRelToConeRedCohIso_comm_ι, Iso.inv_hom_id_assoc]]
  exact mono_comp _ _

/-- **Exactness at `H̃ᵐ(C_f; R, M)` (`n + 1 = m`) in the Puppe long exact cohomology sequence**:
`Hⁿ(X; R, M) ⟶ H̃ᵐ(C_f; R, M) ⟶ Hᵐ(Y; R, M)` is exact in every degree `n : ℕ`. -/
theorem mappingConeCohomology_exact_cone (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk (mappingConeCohomologyδ R k M f n m h)
      (mappingConeCohomologyι R k M f m)
      (mappingConeCohomologyδ_comp_mappingConeCohomologyι R k M f n m h)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk (cylSourceCohomologyIso R k M f n)
      (cylRelToConeRedCohIso R k M f m) (cylTargetCohomologyIso R k M f m)
      (cylSourceCohomologyIso_comm_δ R k M f n m h)
      (cylRelToConeRedCohIso_comm_ι R k M f m))
    ((mappingCylinderSourcePair f).singularCohomology_exact_relative R k M n m h)

/-- **Exactness at `Hⁿ(Y; R, M)` in the Puppe long exact cohomology sequence**:
`H̃ⁿ(C_f; R, M) ⟶ Hⁿ(Y; R, M) ⟶ Hⁿ(X; R, M)` is exact in every degree `n : ℕ`. -/
theorem mappingConeCohomology_exact_target (n : ℕ) :
    (ShortComplex.mk (mappingConeCohomologyι R k M f n)
      (TopCat.singularCohomologyMap (TopCat.ofHom f) n)
      (mappingConeCohomologyι_comp_singularCohomologyMap R k M f n)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk (cylRelToConeRedCohIso R k M f n)
      (cylTargetCohomologyIso R k M f n) (cylSourceCohomologyIso R k M f n)
      (cylRelToConeRedCohIso_comm_ι R k M f n)
      (cylTargetCohomologyIso_comm_f R k M f n))
    ((mappingCylinderSourcePair f).singularCohomology_exact_space R k M n)

/-- **Exactness at `Hⁿ(X; R, M)` (`n + 1 = m`) in the Puppe long exact cohomology sequence**:
`Hⁿ(Y; R, M) ⟶ Hⁿ(X; R, M) ⟶ H̃ᵐ(C_f; R, M)` is exact in every degree `n : ℕ`. -/
theorem mappingConeCohomology_exact_source (n m : ℕ) (h : n + 1 = m := by lia) :
    (ShortComplex.mk (TopCat.singularCohomologyMap (TopCat.ofHom f) n)
      (mappingConeCohomologyδ R k M f n m h)
      (singularCohomologyMap_comp_mappingConeCohomologyδ R k M f n m h)).Exact :=
  ShortComplex.exact_of_iso
    (ShortComplex.isoMk (cylTargetCohomologyIso R k M f n)
      (cylSourceCohomologyIso R k M f n) (cylRelToConeRedCohIso R k M f m)
      (cylTargetCohomologyIso_comm_f R k M f n)
      (cylSourceCohomologyIso_comm_δ R k M f n m h))
    ((mappingCylinderSourcePair f).singularCohomology_exact_subspace R k M n m h)

/-- **Cohomological equivalence acyclicity criterion**: `f^* : Hⁿ(Y; R, M) ⟶ Hⁿ(X; R, M)` is an
isomorphism in every degree `n : ℕ` iff `H̃ⁿ(C_f; R, M) = 0` in every degree `n : ℕ`. -/
theorem forall_isIso_singularCohomologyMap_iff_isZero_reducedSingularCohomology_mappingCone :
    (∀ n : ℕ, IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (TopCat.ofHom f) n)) ↔
      ∀ n : ℕ, IsZero ((TopCat.of (MappingCone f)).reducedSingularCohomology R k M n) := by
  constructor
  · intro hiso n
    cases n with
    | zero =>
      have := hiso 0
      have h0 : mappingConeCohomologyι R k M f 0 = 0 :=
        (mappingConeCohomology_exact_target R k M f 0).mono_g_iff.1 inferInstance
      rw [IsZero.iff_id_eq_zero, ← cancel_mono (mappingConeCohomologyι R k M f 0),
        Category.id_comp, zero_comp]
      exact h0
    | succ n =>
      have := hiso n
      have := hiso (n + 1)
      have hδ0 : mappingConeCohomologyδ R k M f n (n + 1) rfl = 0 :=
        (mappingConeCohomology_exact_source R k M f n (n + 1) rfl).epi_f_iff.1 inferInstance
      have hι0 : mappingConeCohomologyι R k M f (n + 1) = 0 :=
        (mappingConeCohomology_exact_target R k M f (n + 1)).mono_g_iff.1 inferInstance
      exact (mappingConeCohomology_exact_cone R k M f n (n + 1) rfl).isZero_X₂ hδ0 hι0
  · intro hzero n
    have hmono : Mono (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom f) n) :=
      (mappingConeCohomology_exact_target R k M f n).mono_g ((hzero n).eq_of_src _ _)
    have hepi : Epi (TopCat.singularCohomologyMap (R := R) (k := k) (M := M)
        (TopCat.ofHom f) n) :=
      (mappingConeCohomology_exact_source R k M f n (n + 1) rfl).epi_f
        ((hzero (n + 1)).eq_of_tgt _ _)
    exact isIso_of_mono_of_epi _

variable {f} in
/-- **Positive acyclicity witness (homotopy equivalence)**: for any homotopy equivalence
`e : X ≃ₕ Y`, the reduced singular cohomology `H̃ⁿ(C_e; R, M)` vanishes in every degree `n : ℕ`. -/
theorem isZero_reducedSingularCohomology_mappingCone_homotopyEquiv
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    IsZero ((TopCat.of (MappingCone e.toFun)).reducedSingularCohomology R k M n) :=
  (forall_isIso_singularCohomologyMap_iff_isZero_reducedSingularCohomology_mappingCone
    R k M e.toFun).1 (fun m ↦ e.isIso_singularCohomologyMap R k M m) n

end PuppeExactSequence

/-! ### 3. Integral circle witnesses for mapping-cone cohomology -/

section SphereWitnesses

/-- **Positive non-vacuity witness**: over `ℤ`, the mapping cone of `id_{S¹}` has vanishing reduced
singular cohomology in every degree `n : ℕ`. -/
theorem isZero_reducedSingularCohomology_mappingCone_sphere_id (n : ℕ) :
    IsZero (TopCat.reducedSingularCohomology
      (TopCat.of (MappingCone (ContinuousMap.id (TopCat.sphere.{0} 1))))
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n) :=
  isZero_reducedSingularCohomology_mappingCone_homotopyEquiv
    (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    (ContinuousMap.HomotopyEquiv.refl (TopCat.sphere.{0} 1)) n

/-- **Negative non-tautology witness**: for the constant map `c : S¹ ⟶ pt` (`PUnit.{1}`) over `ℤ`,
the reduced second singular cohomology `H̃²(C_c; ℤ) ≅ H¹(S¹; ℤ) ≅ ℤ` is nontrivial. -/
theorem nontrivial_reducedSingularCohomology_two_mappingCone_sphere_const :
    Nontrivial (TopCat.reducedSingularCohomology
      (TopCat.of (MappingCone
        (ContinuousMap.const (TopCat.sphere.{0} 1) (PUnit.unit : PUnit.{1}))))
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) := by
  let c : C(TopCat.sphere.{0} 1, PUnit.{1}) :=
    ContinuousMap.const (TopCat.sphere.{0} 1) (PUnit.unit : PUnit.{1})
  have h1pt := isZero_singularCohomology_point (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    (TopCat.of PUnit.{1}) (n := 1) one_ne_zero
  have h2pt := isZero_singularCohomology_point (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
    (TopCat.of PUnit.{1}) (n := 2) (by norm_num)
  have hc1 : TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
      (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom c) 1 = 0 := h1pt.eq_of_src _ _
  have hι2 : mappingConeCohomologyι (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) c 2 = 0 :=
    h2pt.eq_of_tgt _ _
  have hmono : Mono (mappingConeCohomologyδ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) c 1 2 rfl) :=
    (mappingConeCohomology_exact_source (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) c 1 2 rfl).mono_g
      hc1
  have hepi : Epi (mappingConeCohomologyδ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) c 1 2 rfl) :=
    (mappingConeCohomology_exact_cone (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) c 1 2 rfl).epi_f hι2
  have hiso : IsIso (mappingConeCohomologyδ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) c 1 2 rfl) :=
    isIso_of_mono_of_epi _
  have : Nontrivial ((TopCat.sphere.{0} 1).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 1) :=
    nontrivial_reducedSingularCohomology_sphere_one_one_int
  let eIso := asIso (mappingConeCohomologyδ (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) c 1 2 rfl)
  exact eIso.symm.toLinearEquiv.toEquiv.nontrivial

/-- **Negative non-tautology witness (categorical form)**: for `c : S¹ ⟶ pt` (`PUnit.{1}`),
`H̃²(C_c; ℤ)` is not a zero object in `ModuleCat ℤ`. -/
theorem not_isZero_reducedSingularCohomology_two_mappingCone_sphere_const :
    ¬ IsZero (TopCat.reducedSingularCohomology
      (TopCat.of (MappingCone
        (ContinuousMap.const (TopCat.sphere.{0} 1) (PUnit.unit : PUnit.{1}))))
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) := by
  intro hz
  have := nontrivial_reducedSingularCohomology_two_mappingCone_sphere_const
  exact not_subsingleton _ (ModuleCat.subsingleton_of_isZero hz)

end SphereWitnesses

end TauCeti
