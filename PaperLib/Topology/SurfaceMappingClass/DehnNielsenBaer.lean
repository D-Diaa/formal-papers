module

public import PaperLib.Topology.SurfaceMappingClass.TorelliCongruence
public import PaperLib.Topology.SurfaceMappingClass.Torus
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus

import PaperLib.AlgebraicTopology.Singular.SimplicialVolume
import PaperLib.Topology.Surface.EulerGenus
import PaperLib.Topology.SurfaceMappingClass.BaerIsotopy
import PaperLib.Topology.SurfaceMappingClass.BaseCases
import PaperLib.Topology.SurfaceMappingClass.DeckMappingClass
import PaperLib.Topology.SurfaceMappingClass.DehnNielsenBaerProof.ClosedGroupTorelli
import PaperLib.Topology.SurfaceMappingClass.DehnNielsenBaerProof.HomologicalTorelliBridge
import PaperLib.Topology.SurfaceMappingClass.DnbSurfaceClassification
import PaperLib.Topology.SurfaceMappingClass.NielsenRealization
import PaperLib.Topology.SurfaceMappingClass.TorusBaer

/-!
# Dehn--Nielsen--Baer and Torelli Torsion-Freeness Theorems

Pure-proofs under standard Lean axioms of the classical mapping class group pillars for closed
orientable surfaces of
positive genus together with their standard structural consequences:

1. **Dehn--Nielsen--Baer outer automorphism isomorphism theorem** (Dehn 1938; Nielsen 1927;
   Baer 1928): on every closed, path-connected, homologically orientable topological $2$-manifold
   $S$ of genus $g(S) \ge 1$, the outer fundamental-group representation
   `Homeomorph.MappingClassGroup.toOutFundamentalGroup x₀` is a group isomorphism
   $\mathrm{Mod}^\pm(S) \simeq^* \mathrm{Out}(\pi_1(S, x_0))$.
2. **Dehn--Nielsen--Baer corollaries**: injectivity, surjectivity, trivial kernel, bundled
   isomorphism `mulEquivOutFundamentalGroup`, Baer's homotopy-implies-isotopy theorem
   (`Homeomorph.mem_isotopyIdentitySubgroup_iff_homotopic_id`), unconditional torus
   Dehn--Nielsen--Baer (`Homeomorph.torusDehnNielsenBaerProperty`), the unconditional isomorphism
   $\mathrm{Mod}^\pm(S^1 \times S^1) \simeq^* \mathrm{GL}_2(\mathbb{Z})$, meridian/longitude
   Dehn twist generation of the $\mathrm{SL}_2(\mathbb{Z})$ preimage, triviality of the torus
   Torelli subgroup, and Minkowski torsion-freeness of torus congruence subgroups at level
   $\ell \ge 3$.
3. **Torelli subgroup torsion-freeness theorem** (Hurwitz 1893; Nielsen 1942; Serre 1960): on
   every closed, path-connected, homologically orientable topological $2$-manifold $S$ of genus
   $g(S) \ge 1$, the homological Torelli subgroup $\mathcal{I}(S) \trianglelefteq
   \mathrm{Mod}^\pm(S)$ is torsion-free (`IsMulTorsionFree`).
4. **Torelli and Serre finite-subgroup rigidity corollaries**: triviality of finite-order Torelli
   classes, injectivity of the abelianized Hurewicz action on every finite subgroup of
   $\mathrm{Mod}^\pm(S)$, and Serre virtual torsion-freeness, modulo-$\ell$ finite-subgroup
   embedding, and cardinality divisibility at every level $\ell \ge 3$ for any integral symplectic
   representation whose Torelli kernel lies in $\mathcal{I}(S)$.

## Main declarations

- `Homeomorph.MappingClassGroup.dehn_nielsen_baer_bijective_toOutFundamentalGroup`,
  `Homeomorph.MappingClassGroup.injective_toOutFundamentalGroup`,
  `Homeomorph.MappingClassGroup.surjective_toOutFundamentalGroup`,
  `Homeomorph.MappingClassGroup.ker_toOutFundamentalGroup_eq_bot`,
  `Homeomorph.MappingClassGroup.mulEquivOutFundamentalGroup`,
  `Homeomorph.mem_isotopyIdentitySubgroup_iff_homotopic_id`
- `Homeomorph.torusDehnNielsenBaerProperty`,
  `Homeomorph.MappingClassGroup.bijective_toOutFundamentalGroup_torus`,
  `Homeomorph.MappingClassGroup.ker_torusGLHom_eq_bot`,
  `Homeomorph.MappingClassGroup.bijective_torusGLHom`,
  `Homeomorph.MappingClassGroup.torusMappingClassMulEquiv`,
  `Homeomorph.MappingClassGroup.comap_sl2_torusGLHom_eq_closure`,
  `Homeomorph.MappingClassGroup.homologicalTorelliSubgroup_torus_eq_bot`,
  `Homeomorph.MappingClassGroup.isMulTorsionFree_comap_principalCongruenceSubgroupZMod_torus`
- `Homeomorph.MappingClassGroup.torelli_isMulTorsionFree`,
  `eq_one_of_isOfFinOrder_of_mem_homologicalTorelliSubgroup`,
  `injective_domRestrict_toAbelianizationAut_of_finite`,
  `isMulTorsionFree_torelliSubgroup_of_le_homologicalTorelliSubgroup`,
  `isMulTorsionFree_comap_principalCongruenceSubgroup_of_closedSurface`,
  `injective_domRestrict_modHom_comp_of_closedSurface`,
  `card_subgroup_dvd_card_zmod_of_closedSurface`
-/

public section

open Topology

/-! ### 1. Dehn--Nielsen--Baer Outer Automorphism Isomorphism Theorem and Corollaries -/

namespace Homeomorph.MappingClassGroup

section DehnNielsenBaer

/-- **Dehn--Nielsen--Baer Outer Automorphism Isomorphism Theorem** (Dehn 1938; Nielsen 1927;
Baer 1928): for every closed, path-connected, homologically orientable topological $2$-manifold
$S$ modeled on a $2$-dimensional real normed space $E$ with homological surface genus
$g(S) \ge 1$ and basepoint $x_0 \in S$, the outer fundamental-group representation
`toOutFundamentalGroup x₀ : MappingClassGroup S →* MulAut.OutAut (FundamentalGroup S x₀)` is
bijective.

The proof combines topological surface classification
(`exists_torus_or_hyperbolicSurface_homeomorph`) with the unconditional genus-$1$ torus theorem
(`bijective_toOutFundamentalGroup_torus_proved`), hyperbolic Nielsen realization
(`surjective_toOutFundamentalGroup_hyperbolicSurface`), and hyperbolic Baer isotopy
(`injective_toOutFundamentalGroup_hyperbolicSurface`). -/
theorem dehn_nielsen_baer_bijective_toOutFundamentalGroup
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S) :
    Function.Bijective (toOutFundamentalGroup x₀) := by
  rcases exists_torus_or_hyperbolicSurface_homeomorph hE ho hg with hT | ⟨g, hg2, hH⟩
  · obtain ⟨e⟩ := hT
    rw [bijective_toOutFundamentalGroup_iff_of_homeomorph e x₀,
      bijective_toOutFundamentalGroup_iff_of_pathConnected (e x₀) ((1 : Circle), (1 : Circle))]
    exact bijective_toOutFundamentalGroup_torus_proved
  · obtain ⟨e⟩ := hH
    rw [bijective_toOutFundamentalGroup_iff_of_homeomorph e x₀,
      bijective_toOutFundamentalGroup_iff_of_pathConnected (e x₀)
        (TauCeti.UpperHalfPlane.hyperbolicSurfaceBasepoint hg2)]
    exact ⟨TauCeti.UpperHalfPlane.injective_toOutFundamentalGroup_hyperbolicSurface hg2,
      TauCeti.UpperHalfPlane.surjective_toOutFundamentalGroup_hyperbolicSurface hg2⟩

/-- Injectivity of the outer fundamental-group representation on a closed orientable surface of
genus at least `1`. -/
theorem injective_toOutFundamentalGroup
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S) :
    Function.Injective (toOutFundamentalGroup x₀) :=
  (dehn_nielsen_baer_bijective_toOutFundamentalGroup hE ho hg x₀).1

/-- Surjectivity of the outer fundamental-group representation on a closed orientable surface of
genus at least `1`. -/
theorem surjective_toOutFundamentalGroup
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S) :
    Function.Surjective (toOutFundamentalGroup x₀) :=
  (dehn_nielsen_baer_bijective_toOutFundamentalGroup hE ho hg x₀).2

/-- On a closed orientable surface of genus at least `1`, `toOutFundamentalGroup x₀` has trivial
kernel. -/
theorem ker_toOutFundamentalGroup_eq_bot
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S) :
    (toOutFundamentalGroup x₀).ker = ⊥ :=
  (toOutFundamentalGroup x₀).ker_eq_bot_iff.mpr
    (injective_toOutFundamentalGroup hE ho hg x₀)

/-- Canonical Dehn--Nielsen--Baer group isomorphism
$\mathrm{Mod}^\pm(S) \simeq^* \mathrm{Out}(\pi_1(S, x_0))$ on a closed orientable surface of
genus at least `1`. -/
noncomputable def mulEquivOutFundamentalGroup
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S) :
    MappingClassGroup S ≃* MulAut.OutAut (FundamentalGroup S x₀) :=
  MulEquiv.ofBijective (toOutFundamentalGroup x₀)
    (dehn_nielsen_baer_bijective_toOutFundamentalGroup hE ho hg x₀)

/-- Definitional unfolding of `mulEquivOutFundamentalGroup`. -/
theorem mulEquivOutFundamentalGroup_def
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S) :
    mulEquivOutFundamentalGroup hE ho hg x₀ =
      MulEquiv.ofBijective (toOutFundamentalGroup x₀)
        (dehn_nielsen_baer_bijective_toOutFundamentalGroup hE ho hg x₀) := by rfl

/-- Evaluation of `mulEquivOutFundamentalGroup` agrees with `toOutFundamentalGroup`. -/
@[simp, grind =]
theorem mulEquivOutFundamentalGroup_apply
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S) (x : MappingClassGroup S) :
    mulEquivOutFundamentalGroup hE ho hg x₀ x = toOutFundamentalGroup x₀ x := by rfl

end DehnNielsenBaer

end Homeomorph.MappingClassGroup

namespace Homeomorph

section BaerAndTorus

/-- **Baer's homotopy-implies-isotopy theorem**: on a closed, path-connected, homologically
orientable topological $2$-manifold $S$ of genus $g(S) \ge 1$, a self-homeomorphism $f$ is
ambiently isotopic to the identity if and only if it is homotopic to the identity map. -/
theorem mem_isotopyIdentitySubgroup_iff_homotopic_id
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) {f : S ≃ₜ S} :
    f ∈ isotopyIdentitySubgroup S ↔ (ContinuousMap.id S).Homotopic (f : C(S, S)) := by
  refine ⟨homotopic_id_of_mem_isotopyIdentitySubgroup, fun hf ↦ ?_⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
  have hmk : MappingClassGroup.mk f = 1 :=
    MappingClassGroup.injective_toOutFundamentalGroup hE ho hg x₀ <| by
      rw [MappingClassGroup.toOutFundamentalGroup_mk, map_one]
      exact toOutFundamentalGroupHom_eq_one_of_homotopic_id hf
  exact mem_isotopyIdentitySubgroup_iff.mpr (MappingClassGroup.mk_eq_one_iff.mp hmk)

private lemma homotopic_id_homeoCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {h : X ≃ₜ X} (hh : (h : C(X, X)).Homotopic (ContinuousMap.id X)) :
    (ContinuousMap.id Y).Homotopic ((homeoCongr e h : Y ≃ₜ Y) : C(Y, Y)) := by
  have h1 := ((ContinuousMap.Homotopic.refl (e : C(X, Y))).comp hh.symm).comp
    (ContinuousMap.Homotopic.refl (e.symm : C(Y, X)))
  have hlhs : ((e : C(X, Y)).comp (ContinuousMap.id X)).comp (e.symm : C(Y, X)) =
      ContinuousMap.id Y := ContinuousMap.ext fun y ↦ by simp
  have hrhs : ((e : C(X, Y)).comp (h : C(X, X))).comp (e.symm : C(Y, X)) =
      ((homeoCongr e h : Y ≃ₜ Y) : C(Y, Y)) := ContinuousMap.ext fun y ↦ by simp
  rwa [hlhs, hrhs] at h1

/-- **Unconditional Torus Dehn--Nielsen--Baer property**: every self-homeomorphism of
`Circle × Circle` homotopic to the identity is ambiently isotopic to the identity. -/
theorem torusDehnNielsenBaerProperty : TorusDehnNielsenBaerProperty :=
  torusDehnNielsenBaerProperty_iff.mpr fun h hh ↦ by
    let e : (Circle × Circle) ≃ₜ (Fin 2 → AddCircle (1 : ℝ)) :=
      TauCeti.circleProdHomeomorphUnitAddTorus
    have : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
    have : PathConnectedSpace (Fin 2 → AddCircle (1 : ℝ)) :=
      e.surjective.pathConnectedSpace e.continuous
    obtain ⟨cs, ho⟩ :=
      TauCeti.HomologicalOrientation.exists_chartedSpace_homologicalOrientation_pi_addCircle_of_pos
        1 (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    have hg : 1 ≤ TauCeti.surfaceGenus (Fin 2 → AddCircle (1 : ℝ)) := by
      rw [← e.surfaceGenus_eq, TauCeti.surfaceGenus_circle_prod_circle]
    have hg_mem : homeoCongr e h ∈ isotopyIdentitySubgroup (Fin 2 → AddCircle (1 : ℝ)) :=
      (@mem_isotopyIdentitySubgroup_iff_homotopic_id
        (Fin 2 → AddCircle (1 : ℝ)) (Fin 2 → ℝ) _ _ _ _ _ _ _ cs
        (Module.finrank_fin_fun ℝ) ho hg (homeoCongr e h)).mpr
        (homotopic_id_homeoCongr e hh)
    have hmk_congr : MappingClassGroup.congr e (MappingClassGroup.mk h) = 1 := by
      rw [MappingClassGroup.congr_mk]
      exact MappingClassGroup.mk_eq_one_iff.mpr (mem_isotopyIdentitySubgroup_iff.mp hg_mem)
    have hmk : MappingClassGroup.mk h = 1 :=
      (MappingClassGroup.congr e).injective (hmk_congr.trans (map_one _).symm)
    exact mem_isotopyIdentitySubgroup_iff.mpr (MappingClassGroup.mk_eq_one_iff.mp hmk)

end BaerAndTorus

end Homeomorph

/-! ### 2. Unconditional Torus Isomorphisms and Twist Generation -/

namespace Homeomorph.MappingClassGroup

section UnconditionalTorus

/-- Unconditional kernel triviality of `torusGLHom : MappingClassGroup (Circle × Circle) →*
GL (Fin 2) ℤ`. -/
theorem ker_torusGLHom_eq_bot : torusGLHom.ker = ⊥ :=
  torusDehnNielsenBaerProperty.ker_torusGLHom_eq_bot

/-- Unconditional bijectivity of `torusGLHom : MappingClassGroup (Circle × Circle) →*
GL (Fin 2) ℤ`. -/
theorem bijective_torusGLHom : Function.Bijective torusGLHom :=
  torusDehnNielsenBaerProperty.bijective_torusGLHom

/-- Unconditional bijectivity of the outer fundamental-group representation on `Circle × Circle`.
-/
theorem bijective_toOutFundamentalGroup_torus :
    Function.Bijective (toOutFundamentalGroup ((1 : Circle), (1 : Circle))) :=
  (Function.Bijective.of_comp_iff' outAutFundamentalGroupTorusMulEquiv.bijective _).mp <| by
    change Function.Bijective
      (outAutFundamentalGroupTorusMulEquiv.toMonoidHom.comp
        (toOutFundamentalGroup ((1 : Circle), (1 : Circle))))
    rw [outAutFundamentalGroupTorusMulEquiv_comp_toOutFundamentalGroup]
    exact bijective_torusGLHom

/-- Unconditional canonical group isomorphism
$\mathrm{Mod}^\pm(S^1 \times S^1) \simeq^* \mathrm{GL}_2(\mathbb{Z})$ with inverse
`Matrix.GeneralLinearGroup.torusMappingClassHom`. -/
noncomputable def torusMappingClassMulEquiv :
    MappingClassGroup (Circle × Circle) ≃* GL (Fin 2) ℤ :=
  torusDehnNielsenBaerProperty.torusMappingClassMulEquiv

/-- Definitional unfolding of `torusMappingClassMulEquiv`. -/
theorem torusMappingClassMulEquiv_def :
    torusMappingClassMulEquiv = torusDehnNielsenBaerProperty.torusMappingClassMulEquiv := by rfl

/-- Evaluation of `torusMappingClassMulEquiv` agrees with `torusGLHom`. -/
@[simp, grind =]
theorem torusMappingClassMulEquiv_apply (x : MappingClassGroup (Circle × Circle)) :
    torusMappingClassMulEquiv x = torusGLHom x :=
  torusDehnNielsenBaerProperty.torusMappingClassMulEquiv_apply x

/-- Inverse evaluation of `torusMappingClassMulEquiv` agrees with `torusMappingClassHom`. -/
@[simp, grind =]
theorem torusMappingClassMulEquiv_symm_apply (A : GL (Fin 2) ℤ) :
    torusMappingClassMulEquiv.symm A = Matrix.GeneralLinearGroup.torusMappingClassHom A :=
  torusDehnNielsenBaerProperty.torusMappingClassMulEquiv_symm_apply A

/-- Unconditional Dehn twist generation on the two-torus: the preimage of `SL(2, ℤ)` under
`torusGLHom` is generated by `[torusMeridianTwist]` and `[torusLongitudeTwist]`. -/
theorem comap_sl2_torusGLHom_eq_closure :
    Matrix.SpecialLinearGroup.toGL.range.comap torusGLHom =
      Subgroup.closure {mk torusMeridianTwist, mk torusLongitudeTwist} :=
  torusDehnNielsenBaerProperty.comap_sl2_torusGLHom_eq_closure

/-- On `Circle × Circle`, the homological Torelli subgroup $\mathcal{I}(S^1 \times S^1)$ is
trivial. -/
theorem homologicalTorelliSubgroup_torus_eq_bot :
    homologicalTorelliSubgroup ((1 : Circle), (1 : Circle)) = ⊥ := by
  rw [homologicalTorelliSubgroup_torus_eq_ker_torusGLHom, ker_torusGLHom_eq_bot]

/-- For every level $\ell \ge 3$, the principal level-$\ell$ congruence subgroup of
`MappingClassGroup (Circle × Circle)` pulled back along `torusGLHom` is torsion-free. -/
theorem isMulTorsionFree_comap_principalCongruenceSubgroupZMod_torus {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    IsMulTorsionFree
      ((Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 2) ℓ).comap torusGLHom) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun g hg1 hfin ↦ hg1 (Subtype.ext ?_)
  have hgl : torusGLHom g.1 = 1 :=
    Matrix.GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder
      hℓ g.2 (torusGLHom.isOfFinOrder
        (((Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin 2) ℓ).comap
          torusGLHom).subtype.isOfFinOrder hfin))
  exact bijective_torusGLHom.1 (hgl.trans (map_one torusGLHom).symm)

end UnconditionalTorus

/-! ### 3. Torelli Subgroup Torsion-Freeness Theorem and Serre Rigidity Corollaries -/

section TorelliAndSerre

/-- **Torelli Subgroup Torsion-Freeness Theorem** (Hurwitz 1893; Nielsen 1942; Serre 1960):
for every closed, path-connected, homologically orientable topological $2$-manifold $S$ modeled on
a $2$-dimensional real normed space $E$ with homological surface genus $g(S) \ge 1$ and basepoint
$x_0 \in S$, the homological Torelli subgroup `homologicalTorelliSubgroup x₀` is torsion-free.

The proof combines closed-surface Dehn--Nielsen--Baer injectivity
(`injective_toOutFundamentalGroup`), surface classification
(`exists_surfaceGroupOrientableZeroMulEquiv_of_closedSurface`), and (under standard Lean axioms)
torsion-freeness of
the outer abelianization kernel of closed orientable surface groups
(`TauCeti.SurfaceGroup.Orientable.isMulTorsionFree_ker_toAbelianizationAut_orientable_zero`). -/
theorem torelli_isMulTorsionFree
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S) :
    IsMulTorsionFree (homologicalTorelliSubgroup x₀) := by
  obtain ⟨g, _, ⟨e⟩⟩ :=
    exists_surfaceGroupOrientableZeroMulEquiv_of_closedSurface hE ho hg x₀
  rw [homologicalTorelliSubgroup_def, toAbelianizationAut_def]
  exact MulAut.OutAut.isMulTorsionFree_ker_toAbelianizationAut_comp_of_injective
    (injective_toOutFundamentalGroup hE ho hg x₀) e
    (TauCeti.SurfaceGroup.Orientable.isMulTorsionFree_ker_toAbelianizationAut_orientable_zero g)

/-- Every finite-order mapping class on a closed orientable surface of genus at least `1` acting
trivially on `Abelianization (FundamentalGroup S x₀)` is trivial. -/
theorem eq_one_of_isOfFinOrder_of_mem_homologicalTorelliSubgroup
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) {x₀ : S} {g : MappingClassGroup S}
    (hmem : g ∈ homologicalTorelliSubgroup x₀) (hfin : IsOfFinOrder g) :
    g = 1 := by
  have _ : IsMulTorsionFree (homologicalTorelliSubgroup x₀) :=
    torelli_isMulTorsionFree hE ho hg x₀
  have hfin' : IsOfFinOrder (⟨g, hmem⟩ : homologicalTorelliSubgroup x₀) := by
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    obtain ⟨n, hn0, hn⟩ := hfin
    exact ⟨n, hn0, Subtype.ext (by simpa using hn)⟩
  by_contra hg1
  exact not_isOfFinOrder_of_isMulTorsionFree (fun h ↦ hg1 (congrArg Subtype.val h)) hfin'

/-- On a closed orientable surface of genus at least `1`, the abelianized Hurewicz representation
`toAbelianizationAut x₀` is injective on every finite subgroup of `MappingClassGroup S`. -/
theorem injective_domRestrict_toAbelianizationAut_of_finite
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) (x₀ : S)
    (K : Subgroup (MappingClassGroup S)) [Finite K] :
    Function.Injective ((toAbelianizationAut x₀).domRestrict K) := by
  intro x y hxy
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  have hmem : (x : MappingClassGroup S)⁻¹ * (y : MappingClassGroup S) ∈
      homologicalTorelliSubgroup x₀ := by
    rw [mem_homologicalTorelliSubgroup_iff, map_mul, map_inv,
      ← MonoidHom.domRestrict_apply (toAbelianizationAut x₀) K x,
      ← MonoidHom.domRestrict_apply (toAbelianizationAut x₀) K y, hxy, inv_mul_cancel]
  have hfin : IsOfFinOrder ((x : MappingClassGroup S)⁻¹ * (y : MappingClassGroup S)) :=
    K.subtype.isOfFinOrder (isOfFinOrder_of_finite (x⁻¹ * y : K))
  exact eq_one_of_isOfFinOrder_of_mem_homologicalTorelliSubgroup hE ho hg hmem hfin

/-- Any symplectic representation `ρ : MappingClassGroup S →* TauCeti.GLSymplecticFin m ℤ` on a
closed orientable surface of genus at least `1` whose Torelli kernel is contained in
`homologicalTorelliSubgroup x₀` has a torsion-free Torelli kernel. -/
theorem isMulTorsionFree_torelliSubgroup_of_le_homologicalTorelliSubgroup
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) {x₀ : S} {m : ℕ}
    {ρ : MappingClassGroup S →* TauCeti.GLSymplecticFin m ℤ}
    (hρ : TauCeti.GLSymplecticFin.torelliSubgroup ρ ≤ homologicalTorelliSubgroup x₀) :
    IsMulTorsionFree (TauCeti.GLSymplecticFin.torelliSubgroup ρ) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun g hg1 hfin ↦ hg1 (Subtype.ext ?_)
  exact eq_one_of_isOfFinOrder_of_mem_homologicalTorelliSubgroup hE ho hg (hρ g.2)
    ((TauCeti.GLSymplecticFin.torelliSubgroup ρ).subtype.isOfFinOrder hfin)

/-- **Serre virtual torsion-freeness for closed surfaces**: for any symplectic representation
`ρ : MappingClassGroup S →* TauCeti.GLSymplecticFin m ℤ` on a closed orientable surface of genus
at least `1` with `torelliSubgroup ρ ≤ homologicalTorelliSubgroup x₀` and every level $\ell \ge 3$,
the finite-index normal level-$\ell$ subgroup $\rho^{-1}(\Gamma_{2m}(\ell))$ is torsion-free. -/
theorem isMulTorsionFree_comap_principalCongruenceSubgroup_of_closedSurface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) {x₀ : S} {m : ℕ}
    {ρ : MappingClassGroup S →* TauCeti.GLSymplecticFin m ℤ}
    (hρ : TauCeti.GLSymplecticFin.torelliSubgroup ρ ≤ homologicalTorelliSubgroup x₀)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    IsMulTorsionFree ((TauCeti.GLSymplecticFin.principalCongruenceSubgroup m ℓ).comap ρ) :=
  TauCeti.GLSymplecticFin.isMulTorsionFree_comap_principalCongruenceSubgroup
    (isMulTorsionFree_torelliSubgroup_of_le_homologicalTorelliSubgroup hE ho hg hρ) hℓ

/-- **Serre finite-subgroup rigidity (injectivity) for closed surfaces**: for any symplectic
representation `ρ : MappingClassGroup S →* TauCeti.GLSymplecticFin m ℤ` on a closed orientable
surface of genus at least `1` with `torelliSubgroup ρ ≤ homologicalTorelliSubgroup x₀`, every
level $\ell \ge 3$, and every finite subgroup $K \le \mathrm{Mod}^\pm(S)$, the modulo-$\ell$
reduction `(modHom m ℓ ∘ ρ)|_K` is injective. -/
theorem injective_domRestrict_modHom_comp_of_closedSurface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) {x₀ : S} {m : ℕ}
    {ρ : MappingClassGroup S →* TauCeti.GLSymplecticFin m ℤ}
    (hρ : TauCeti.GLSymplecticFin.torelliSubgroup ρ ≤ homologicalTorelliSubgroup x₀)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (K : Subgroup (MappingClassGroup S)) [Finite K] :
    Function.Injective (((TauCeti.GLSymplecticFin.modHom m ℓ).comp ρ).domRestrict K) :=
  TauCeti.GLSymplecticFin.injective_domRestrict_modHom_comp_of_finite
    (isMulTorsionFree_torelliSubgroup_of_le_homologicalTorelliSubgroup hE ho hg hρ) hℓ K

/-- **Serre finite-subgroup rigidity (order divisibility) for closed surfaces**: under the same
hypotheses as `injective_domRestrict_modHom_comp_of_closedSurface`, the cardinality of every finite
subgroup $K \le \mathrm{Mod}^\pm(S)$ divides $|\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})|$. -/
theorem card_subgroup_dvd_card_zmod_of_closedSurface
    {S E : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2)
    (ho : Nonempty (TauCeti.HomologicalOrientation S E 2))
    (hg : 1 ≤ TauCeti.surfaceGenus S) {x₀ : S} {m : ℕ}
    {ρ : MappingClassGroup S →* TauCeti.GLSymplecticFin m ℤ}
    (hρ : TauCeti.GLSymplecticFin.torelliSubgroup ρ ≤ homologicalTorelliSubgroup x₀)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (K : Subgroup (MappingClassGroup S)) [Finite K] :
    Nat.card K ∣ Nat.card (TauCeti.GLSymplecticFin m (ZMod ℓ)) :=
  TauCeti.GLSymplecticFin.card_subgroup_dvd_card_zmod_of_isMulTorsionFree_torelliSubgroup
    (isMulTorsionFree_torelliSubgroup_of_le_homologicalTorelliSubgroup hE ho hg hρ) hℓ K

end TorelliAndSerre

end Homeomorph.MappingClassGroup
