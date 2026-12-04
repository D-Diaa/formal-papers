module

public import Mathlib.Algebra.Module.Torsion.Basic
public import PaperLib.KnotTheory.Alexander.KnotComplement.Peripheral
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.SubgroupQuotient
public import TauCeti.KnotTheory.KnotGroup

import PaperLib.KnotTheory.Alexander.KnotComplement.Basic
import PaperLib.KnotTheory.Alexander.KnotComplement.InfiniteCyclicCover
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Circle.EilenbergMacLane
import TauCeti.AlgebraicTopology.UniversalCover.Classification.EilenbergMacLane
import TauCeti.LowDimTopology.DehnSurgery.Unknot

/-!
# Asphericity of Knot Complements, Infinite Cyclic Coverings, and Sharpness Witnesses

Foundational asphericity pillar, unconditional infinite-cyclic-cover homology vanishing,
`@[megatheorem_corollary]` consequences, and unconditional base-case and sharpness results (under
standard Lean axioms) for smooth knot complements $S^3 \setminus K(S^1)$ in the unit $3$-sphere
$S^3 \subset \mathbb{R}^4$:

1. **Papakyriakopoulos's Asphericity Theorem** (`papakyriakopoulos_knot_asphericity`): the universal
   covering space $\widetilde{X}_{K, x_0}$ of the complement of any smooth knot
   $K \colon S^1 \hookrightarrow S^3$ is contractible.
2. **Milnor's Infinite Cyclic Covering Theorem** (`milnor_infinite_cyclic_cover_homology`, proved
   unconditionally under standard Lean axioms via
   `InfiniteCyclicCover.isZero_singularHomology_infiniteCyclicCover`): the integral singular
   homology $H_q(\widetilde{E}_{K, x_0}; \mathbb{Z})$ of the infinite cyclic covering associated to
   $[\pi_K(x_0), \pi_K(x_0)]$ vanishes for every degree $q \ge 2$.
3. **Proved `@[megatheorem_corollary]` consequences**: asphericity of $S^3 \setminus K(S^1)$,
   canonical comparison $H_q(S^3 \setminus K(S^1); R) \cong H_q(\pi_K(x_0); R)$ and vanishing
   $H_q(\pi_K(x_0); R) = 0$ for $q \ge 2$, vanishing
   $H_q([\pi_K(x_0), \pi_K(x_0)]; \mathbb{Z}) = 0$ for $q \ge 2$, and membership of the preferred
   longitude $\mathfrak{l}_\Phi$ in the second derived subgroup $[[\pi_K, \pi_K], [\pi_K, \pi_K]]$.
4. **Unconditional great-circle (unknot) base case and sharpness witnesses** (under standard Lean
   axioms): contractibility of the universal cover and group-homology vanishing for great circles
   and the standard unknot in $S^3$, disconnection of the complement of the equatorial circle
   $S^1 \hookrightarrow S^2$, and non-asphericity of the closed $3$-manifold $S^1 \times S^2$.

## Main definitions

In `PaperLib.KnotTheory.Alexander.KnotComplement.Asphericity`:
- `singularHomologyComplRangeIsoGroupHomology`,
  `singularHomologyInfiniteCyclicCoverIsoGroupHomology`: canonical comparison isomorphisms between
  singular homology of the knot complement / infinite cyclic covering and group homology.
- `equatorCircleS2`: the equatorial embedding $S^1 \hookrightarrow S^2 \subset \mathbb{R}^3$.
- `circleProdSphere2Basepoint`, `fundamentalGroupCircleProdSphere2MulEquiv`: basepoint and
  identification $\pi_1(S^1 \times S^2, m_0) \simeq^* \mathrm{Multiplicative}\ \mathbb{Z}$.

## Main results

In `PaperLib.KnotTheory.Alexander.KnotComplement.Asphericity`:
- `papakyriakopoulos_knot_asphericity` (`@[megatheorem]`): contractibility of the universal cover
  of $S^3 \setminus K(S^1)$ for any smooth knot $K$.
- `milnor_infinite_cyclic_cover_homology`: unconditional vanishing of
  $H_q(\widetilde{E}_{K, x_0}; \mathbb{Z})$ for $q \ge 2$.
- `isAspherical_compl_range`, `isZero_groupHomology_knotGroup`,
  `subsingleton_groupHomology_knotGroup`, `isTorsion_groupHomology_knotGroup_int`,
  `isZero_groupHomology_commutator_knotGroup`, `isTorsion_groupHomology_commutator_knotGroup`,
  `preferredLongitude_mem_secondDerived` (`@[megatheorem_corollary]`): group-homological and
  peripheral consequences for smooth knots in $S^3$.
- `contractibleSpace_of_homotopyEquiv_addCircle`,
  `contractibleSpace_universalCover_compl_range_greatCircle`,
  `isAspherical_compl_range_greatCircle`, `commutator_knotGroup_greatCircle_eq_bot`,
  `isZero_groupHomology_knotGroup_greatCircle`,
  `isZero_groupHomology_commutator_knotGroup_greatCircle`,
  `contractibleSpace_universalCover_compl_range_unknot`: unconditional standard-axiom base cases
  for great circles and the unknot in $S^3$.
- `coe_equatorCircleS2_apply`, `continuous_equatorCircleS2`, `injective_equatorCircleS2`,
  `not_isPreconnected_compl_range_equatorCircleS2`,
  `not_pathConnectedSpace_compl_range_equatorCircleS2`: equatorial circle properties and
  codimension-$1$ connectivity sharpness in $S^2$.
- `circleProdSphere2Basepoint_fst`, `coe_circleProdSphere2Basepoint_snd`,
  `commutator_fundamentalGroup_circleProdSphere2_eq_bot`,
  `not_isZero_singularHomology_two_circleProdSphere2`,
  `isZero_groupHomology_two_fundamentalGroup_circleProdSphere2`,
  `not_contractibleSpace_universalCover_circleProdSphere2`: basepoint coordinates and
  non-asphericity sharpness on $S^1 \times S^2$.

## References

- C. D. Papakyriakopoulos, *On Dehn's lemma and the asphericity of knots*, Ann. of Math. (2) 66
  (1957), 1–26, Theorem 25.1, DOI: `10.2307/1970113`.
- J. Milnor, *Infinite cyclic coverings*, in *Conference on the Topology of Manifolds* (Michigan
  State Univ., 1967), Prindle, Weber & Schmidt, Boston, 1968, pp. 115–133.
- R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Ginn and Co., 1963 (reprinted
  Graduate Texts in Mathematics 57, Springer, 1977, Chapter VII,
  DOI: `10.1007/978-1-4612-9935-6`).
- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series 7, Publish or Perish, 1976,
  ISBN: `0-914098-16-0`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN: `0-521-79540-0`.
- G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics 5, Walter de
  Gruyter, Berlin, 2003, DOI: `10.1515/9783110198034`, ISBN: `3-11-017005-1`.
-/

public section

noncomputable section

namespace PaperLib.KnotTheory.Alexander.KnotComplement.Asphericity

open CategoryTheory Limits _root_.AlgebraicTopology Metric Set Topology TauCeti
open PaperLib.KnotTheory.Alexander.KnotComplement
open scoped unitInterval Manifold ContinuousMap

/-! ### Papakyriakopoulos's Asphericity and Milnor's Homology Vanishing -/

/-- **Papakyriakopoulos's Asphericity of Knots** (C. D. Papakyriakopoulos, *On Dehn's lemma and
the asphericity of knots*, Ann. of Math. (2) 66 (1957), 1–26, Theorem 25.1, DOI:
`10.2307/1970113`; combined with Whitehead's theorem on smooth manifolds): for every smooth knot
$K \colon S^1 \hookrightarrow S^3$ and every basepoint $x_0 \in S^3 \setminus K(S^1)$, the
universal covering space of $S^3 \setminus K(S^1)$ is contractible. -/
public megatheorem papakyriakopoulos_knot_asphericity
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ContractibleSpace (UniversalCover x₀)

/-- **Milnor's Infinite Cyclic Covering Homology Vanishing** (J. Milnor, *Infinite cyclic
coverings*, in *Conference on the Topology of Manifolds*, Prindle, Weber & Schmidt, 1968,
pp. 115–133; R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Ginn and Co., 1963 /
Graduate Texts in Mathematics 57, Springer, 1977, Chapter VII, DOI: `10.1007/978-1-4612-9935-6`):
for every smooth knot $K \colon S^1 \hookrightarrow S^3$, basepoint
$x_0 \in S^3 \setminus K(S^1)$, and degree $q \ge 2$, the integral singular homology
$H_q(\widetilde{E}_{K, x_0}; \mathbb{Z})$ of the regular covering corresponding to
$[\pi_K(x_0), \pi_K(x_0)]$ vanishes. Proved unconditionally under standard Lean axioms via
non-compact Poincaré duality, one-endedness, and the deck-transformation exact sequence. -/
theorem milnor_infinite_cyclic_cover_homology
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {q : ℕ} (hq : 2 ≤ q) :
    IsZero (((singularChains ℤ).obj
      (TopCat.of (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))))).homology q) :=
  InfiniteCyclicCover.isZero_singularHomology_infiniteCyclicCover K x₀ hq

/-! ### Megatheorem Consequences for Knot Groups and Longitudes -/

/-- Every smooth knot complement $S^3 \setminus K(S^1)$ is aspherical. -/
@[megatheorem_corollary]
theorem isAspherical_compl_range
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    IsAspherical ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x₀ := by
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  have := papakyriakopoulos_knot_asphericity K x₀
  exact (UniversalCover.isAspherical_iff x₀).mpr fun _ ↦ inferInstance

/-- Canonical comparison isomorphism $H_q(S^3 \setminus K(S^1); R) \cong H_q(\pi_K(x_0); R)$
for every smooth knot $K \colon S^1 \hookrightarrow S^3$, commutative ring $R$, and degree $q$. -/
@[megatheorem_corollary]
def singularHomologyComplRangeIsoGroupHomology
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (R : Type) [CommRing R] (q : ℕ) :
    ((singularChains R).obj (TopCat.of ↥(range K)ᶜ)).homology q ≅
      groupHomology (Rep.trivial R (K.KnotGroup x₀) R) q :=
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  have := papakyriakopoulos_knot_asphericity K x₀
  let hcov : IsQuotientCoveringMap
      (TopCat.ofHom ⟨UniversalCover.proj (x₀ := x₀), UniversalCover.continuous_proj x₀⟩)
      (K.KnotGroup x₀) := UniversalCover.isQuotientCoveringMap
  hcov.singularHomologyIsoGroupHomology R q

/-- For every smooth knot $K \colon S^1 \hookrightarrow S^3$, commutative ring $R$, and integer
$q \ge 2$, the group homology $H_q(\pi_K(x_0); R)$ vanishes. -/
@[megatheorem_corollary]
theorem isZero_groupHomology_knotGroup
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (R : Type) [CommRing R] {q : ℕ} (hq : 2 ≤ q) :
    IsZero (groupHomology (Rep.trivial R (K.KnotGroup x₀) R) q) :=
  (SmoothCircleEmbedding.isZero_singularHomology_compl_range K R hq).of_iso
    (singularHomologyComplRangeIsoGroupHomology K x₀ R q).symm

/-- For every smooth knot $K \colon S^1 \hookrightarrow S^3$, commutative ring $R$, and integer
$q \ge 2$, $H_q(\pi_K(x_0); R)$ is a subsingleton. -/
@[megatheorem_corollary]
theorem subsingleton_groupHomology_knotGroup
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (R : Type) [CommRing R] {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (groupHomology (Rep.trivial R (K.KnotGroup x₀) R) q) :=
  ModuleCat.subsingleton_of_isZero (isZero_groupHomology_knotGroup K x₀ R hq)

/-- In particular, $H_q(\pi_K(x_0); \mathbb{Z})$ is $\mathbb{Z}$-torsion for every $q \ge 2$. -/
@[megatheorem_corollary]
theorem isTorsion_groupHomology_knotGroup_int
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {q : ℕ} (hq : 2 ≤ q) :
    Module.IsTorsion ℤ (groupHomology (Rep.trivial ℤ (K.KnotGroup x₀) ℤ) q) := fun x ↦ by
  have := subsingleton_groupHomology_knotGroup K x₀ ℤ hq
  exact ⟨⟨1, one_mem _⟩, Subsingleton.elim _ _⟩

/-- Canonical comparison isomorphism
$H_q(\widetilde{E}_{K, x_0}; R) \cong H_q([\pi_K(x_0), \pi_K(x_0)]; R)$ for the infinite cyclic
covering of a smooth knot complement. -/
@[megatheorem_corollary]
def singularHomologyInfiniteCyclicCoverIsoGroupHomology
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (R : Type) [CommRing R] (q : ℕ) :
    ((singularChains R).obj
      (TopCat.of (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))))).homology q ≅
      groupHomology (Rep.trivial R (commutator (K.KnotGroup x₀)) R) q :=
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  have := papakyriakopoulos_knot_asphericity K x₀
  let hcov : IsQuotientCoveringMap
      (TopCat.ofHom ⟨UniversalCover.subgroupQuotientMap x₀ (commutator (K.KnotGroup x₀)),
        (UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀
          (commutator (K.KnotGroup x₀))).isCoveringMap.continuous⟩)
      (commutator (K.KnotGroup x₀)) :=
    UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀ (commutator (K.KnotGroup x₀))
  hcov.singularHomologyIsoGroupHomology R q

/-- For every smooth knot $K \colon S^1 \hookrightarrow S^3$, basepoint
$x_0 \in S^3 \setminus K(S^1)$, and integer $q \ge 2$, the integral group homology
$H_q([\pi_K(x_0), \pi_K(x_0)]; \mathbb{Z})$ vanishes. -/
@[megatheorem_corollary]
theorem isZero_groupHomology_commutator_knotGroup
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {q : ℕ} (hq : 2 ≤ q) :
    IsZero (groupHomology (Rep.trivial ℤ (commutator (K.KnotGroup x₀)) ℤ) q) :=
  (milnor_infinite_cyclic_cover_homology K x₀ hq).of_iso
    (singularHomologyInfiniteCyclicCoverIsoGroupHomology K x₀ ℤ q).symm

/-- In particular, $H_q([\pi_K(x_0), \pi_K(x_0)]; \mathbb{Z})$ is $\mathbb{Z}$-torsion for every
$q \ge 2$. -/
@[megatheorem_corollary]
theorem isTorsion_groupHomology_commutator_knotGroup
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {q : ℕ} (hq : 2 ≤ q) :
    Module.IsTorsion ℤ (groupHomology (Rep.trivial ℤ (commutator (K.KnotGroup x₀)) ℤ) q) :=
  fun x ↦ by
    have := ModuleCat.subsingleton_of_isZero
      (isZero_groupHomology_commutator_knotGroup K x₀ hq)
    exact ⟨⟨1, one_mem _⟩, Subsingleton.elim _ _⟩

/-- For any solid-torus neighborhood $\Phi$ of a smooth knot $K \colon S^1 \hookrightarrow S^3$,
the preferred longitude $\mathfrak{l}_\Phi$ lies in the second derived subgroup
$[[\pi_K, \pi_K], [\pi_K, \pi_K]]$. -/
@[megatheorem_corollary]
theorem preferredLongitude_mem_secondDerived
    {K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : IsSolidTorusNeighborhood K Φ) :
    (⟨IsSolidTorusNeighborhood.preferredLongitude hΦ,
      IsSolidTorusNeighborhood.preferredLongitude_mem_commutator hΦ⟩ :
      commutator (K.KnotGroup (IsSolidTorusNeighborhood.boundaryBasepoint hΦ))) ∈
        commutator (commutator (K.KnotGroup (IsSolidTorusNeighborhood.boundaryBasepoint hΦ))) := by
  let x₀ := IsSolidTorusNeighborhood.boundaryBasepoint hΦ
  let e := IsSolidTorusNeighborhood.fundamentalGroupSemidirectEquiv hΦ
  let eIso : groupHomology (Rep.trivial ℤ
      (commutator (K.KnotGroup x₀) ⋊[zpowersHom _ (IsSolidTorusNeighborhood.meridianConjAut hΦ)]
        Multiplicative ℤ) ℤ) 2 ≅
      groupHomology (Rep.trivial ℤ (K.KnotGroup x₀) ℤ) 2 :=
    groupHomology.mapIso e (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) 2
  have hH2 : IsZero (groupHomology (Rep.trivial ℤ
      (commutator (K.KnotGroup x₀) ⋊[zpowersHom _ (IsSolidTorusNeighborhood.meridianConjAut hΦ)]
        Multiplicative ℤ) ℤ) 2) :=
    (isZero_groupHomology_knotGroup K x₀ ℤ (by decide)).of_iso eIso
  exact mem_commutator_of_fixed_of_isZero_groupHomology_two
    (IsSolidTorusNeighborhood.meridianConjAut hΦ) hH2
    (IsSolidTorusNeighborhood.meridianConjAut_preferredLongitude hΦ)

/-! ### Lifting Contractibility from $S^1$ to Universal Covers -/

/-- The universal covering space of any locally path-connected, path-connected, semilocally simply
connected space homotopy equivalent to $\mathbb{R}/\mathbb{Z}$ is contractible. -/
theorem contractibleSpace_of_homotopyEquiv_addCircle
    {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X)
    (e : X ≃ₕ AddCircle (1 : ℝ)) :
    ContractibleSpace (UniversalCover x₀) := by
  have hcov_X : IsCoveringMap (UniversalCover.proj : UniversalCover x₀ → X) :=
    UniversalCover.isCoveringMap x₀
  have hcov_S : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  have : LocallyPathConnectedSpace (UniversalCover x₀) :=
    hcov_X.isLocalHomeomorph.locallyPathConnectedSpace
  let e₀ : UniversalCover x₀ := UniversalCover.basepointLift x₀
  let projC : C(UniversalCover x₀, X) := ⟨UniversalCover.proj, UniversalCover.continuous_proj x₀⟩
  let qC : C(ℝ, AddCircle (1 : ℝ)) := ⟨((↑) : ℝ → AddCircle (1 : ℝ)), continuous_quot_mk⟩
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (e.toFun (UniversalCover.proj e₀))
  obtain ⟨F, ⟨_, hFproj⟩, -⟩ :=
    hcov_S.existsUnique_continuousMap_lifts (e.toFun.comp projC) e₀ r₀ hr₀
  obtain ⟨u₀, hu₀⟩ := UniversalCover.proj_surjective (x₀ := x₀) (e.invFun (qC r₀))
  obtain ⟨G, ⟨_, hGproj⟩, -⟩ :=
    hcov_X.existsUnique_continuousMap_lifts (e.invFun.comp qC) r₀ u₀ hu₀
  have hGF_proj : ∀ y : UniversalCover x₀,
      UniversalCover.proj (G (F y)) = e.invFun (e.toFun (UniversalCover.proj y)) := by
    intro y
    have h1 := congrFun hGproj (F y)
    have h2 := congrFun hFproj y
    simpa [projC, qC] using h1.trans (congrArg e.invFun h2)
  obtain ⟨H⟩ := e.left_inv
  have hI_contr : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hI_sc : SimplyConnectedSpace I := inferInstance
  have hI_lpc : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let Hmap : C(I × UniversalCover x₀, X) :=
    ⟨fun p ↦ H (p.1, UniversalCover.proj p.2),
      H.continuous.comp (continuous_id.prodMap (UniversalCover.continuous_proj x₀))⟩
  have hL0 : UniversalCover.proj (G (F e₀)) = Hmap (0, e₀) := by
    rw [hGF_proj e₀]
    change e.invFun (e.toFun (UniversalCover.proj e₀)) = H (0, UniversalCover.proj e₀)
    exact (H.map_zero_left (UniversalCover.proj e₀)).symm
  obtain ⟨L, ⟨hLe₀, hLproj⟩, -⟩ :=
    hcov_X.existsUnique_continuousMap_lifts Hmap (0, e₀) (G (F e₀)) hL0
  have hL_zero : ∀ y : UniversalCover x₀, L (0, y) = G (F y) := by
    have hEq := hcov_X.eq_of_comp_eq
      (g₁ := fun y ↦ L (0, y)) (g₂ := fun y ↦ G (F y))
      (L.continuous.comp (continuous_const.prodMk continuous_id))
      (G.continuous.comp F.continuous)
      (funext fun y ↦ by
        change UniversalCover.proj (L (0, y)) = UniversalCover.proj (G (F y))
        have h1 := congrFun hLproj (0, y)
        change UniversalCover.proj (L (0, y)) = H (0, UniversalCover.proj y) at h1
        rw [h1, hGF_proj]
        exact H.apply_zero (UniversalCover.proj y))
      e₀ hLe₀
    exact congrFun hEq
  have hproj_one : UniversalCover.proj (L (1, e₀)) = UniversalCover.proj e₀ := by
    have h1 := congrFun hLproj (1, e₀)
    change UniversalCover.proj (L (1, e₀)) = H (1, UniversalCover.proj e₀) at h1
    rw [h1]
    exact H.apply_one (UniversalCover.proj e₀)
  obtain ⟨g, hg⟩ :=
    (UniversalCover.proj_eq_iff_mem_orbit (p₁ := L (1, e₀)) (p₂ := e₀)).mp hproj_one
  have hL_one : ∀ y : UniversalCover x₀, L (1, y) = g • y := by
    have hEq := hcov_X.eq_of_comp_eq
      (g₁ := fun y ↦ L (1, y)) (g₂ := fun y ↦ g • y)
      (L.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_const_smul g)
      (funext fun y ↦ by
        change UniversalCover.proj (L (1, y)) = UniversalCover.proj (g • y)
        have h1 := congrFun hLproj (1, y)
        change UniversalCover.proj (L (1, y)) = H (1, UniversalCover.proj y) at h1
        rw [h1, UniversalCover.proj_smul]
        exact H.apply_one (UniversalCover.proj y))
      e₀ hg.symm
    exact congrFun hEq
  let fGF : C(UniversalCover x₀, UniversalCover x₀) :=
    ⟨fun y ↦ g⁻¹ • G (F y), (continuous_const_smul g⁻¹).comp (G.continuous.comp F.continuous)⟩
  have hH₁ : ContinuousMap.Homotopic fGF (ContinuousMap.id (UniversalCover x₀)) :=
    ⟨{ toFun := fun p ↦ g⁻¹ • L p
       continuous_toFun := (continuous_const_smul g⁻¹).comp L.continuous
       map_zero_left := fun y ↦ by simp [fGF, hL_zero y]
       map_one_left := fun y ↦ by simp [hL_one y] }⟩
  have hF_null : ContinuousMap.Homotopic F (ContinuousMap.const (UniversalCover x₀) (0 : ℝ)) :=
    ⟨{ toFun := fun p ↦ ((1 : ℝ) - p.1) * F p.2
       continuous_toFun := by fun_prop
       map_zero_left := fun y ↦ by simp
       map_one_left := fun y ↦ by simp }⟩
  have hH₂ : ContinuousMap.Homotopic fGF
      (ContinuousMap.const (UniversalCover x₀) (g⁻¹ • G 0)) := by
    obtain ⟨K⟩ := hF_null
    exact ⟨{ toFun := fun p ↦ g⁻¹ • G (K p)
             continuous_toFun := (continuous_const_smul g⁻¹).comp (G.continuous.comp K.continuous)
             map_zero_left := fun y ↦ by simp [fGF]
             map_one_left := fun y ↦ by simp }⟩
  exact contractible_iff_id_nullhomotopic (UniversalCover x₀) |>.mpr
    ⟨g⁻¹ • G 0, hH₁.symm.trans hH₂⟩

/-! ### Unconditional Great-Circle and Unknot Asphericity -/

section GreatCircle

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable (ι : ℂ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))

/-- The complement of any great circle in $S^3$ has contractible universal covering space. -/
theorem contractibleSpace_universalCover_compl_range_greatCircle
    (x₀ : ((range (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι))ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ContractibleSpace (UniversalCover x₀) := by
  let K := TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  let e : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₕ AddCircle (1 : ℝ) :=
    (TauCeti.SmoothCircleEmbedding.complRangeGreatCircleHomotopyEquiv ι).trans
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.toHomotopyEquiv
  exact contractibleSpace_of_homotopyEquiv_addCircle x₀ e

/-- The complement of any great circle in $S^3$ is aspherical. -/
theorem isAspherical_compl_range_greatCircle
    (x₀ : ((range (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι))ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    IsAspherical ((range (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι))ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x₀ := by
  let K := TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  have := contractibleSpace_universalCover_compl_range_greatCircle ι x₀
  exact (UniversalCover.isAspherical_iff x₀).mpr fun _ ↦ inferInstance

/-- The commutator subgroup of the knot group of any great circle in $S^3$ is trivial. -/
theorem commutator_knotGroup_greatCircle_eq_bot
    (x₀ : ((range (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι))ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    commutator ((TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι).KnotGroup x₀) = ⊥ :=
  commutator_eq_bot _

/-- Higher group homology $H_q(\pi_{K_\iota}; R)$ of any great circle in $S^3$ vanishes for all
$q \ge 2$, proved unconditionally under standard Lean axioms. -/
theorem isZero_groupHomology_knotGroup_greatCircle
    (R : Type) [CommRing R]
    (x₀ : ((range (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι))ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {q : ℕ} (hq : 2 ≤ q) :
    IsZero (groupHomology (Rep.trivial R
      ((TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι).KnotGroup x₀) R) q) := by
  let K := TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  have := contractibleSpace_universalCover_compl_range_greatCircle ι x₀
  have hcov : IsQuotientCoveringMap
      (TopCat.ofHom ⟨UniversalCover.proj (x₀ := x₀), UniversalCover.continuous_proj x₀⟩)
      (K.KnotGroup x₀) := UniversalCover.isQuotientCoveringMap
  exact (SmoothCircleEmbedding.isZero_singularHomology_compl_range K R hq).of_iso
    (hcov.singularHomologyIsoGroupHomology R q).symm

/-- All positive-degree group homology $H_q([\pi_{K_\iota}, \pi_{K_\iota}]; R)$ of the commutator
subgroup of a great circle vanishes for $q \ge 1$. -/
theorem isZero_groupHomology_commutator_knotGroup_greatCircle
    (R : Type) [CommRing R]
    (x₀ : ((range (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι))ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {q : ℕ} (hq : 1 ≤ q) :
    IsZero (groupHomology
      (Rep.trivial R (commutator
        ((TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι).KnotGroup x₀)) R) q) := by
  let K := TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) ι
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  have := contractibleSpace_universalCover_compl_range_greatCircle ι x₀
  have hbot : commutator (K.KnotGroup x₀) = ⊥ := commutator_eq_bot _
  let H := commutator (K.KnotGroup x₀)
  have hcov : IsQuotientCoveringMap
      (TopCat.ofHom ⟨UniversalCover.subgroupQuotientMap x₀ H,
        (UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀ H).isCoveringMap.continuous⟩)
      H :=
    UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀ H
  have : ContractibleSpace (UniversalCover.SubgroupQuotient x₀ H) := by
    have hEq : ∀ (L : Subgroup (K.KnotGroup x₀)), L = ⊥ →
        ContractibleSpace (UniversalCover.SubgroupQuotient x₀ L) := by
      rintro L rfl
      exact (UniversalCover.subgroupQuotientBotHomeomorph x₀).symm.contractibleSpace
    exact hEq H hbot
  have hsing : IsZero (((singularChains R).obj
      (TopCat.of (UniversalCover.SubgroupQuotient x₀ H))).homology q) := by
    have hq0 : q ≠ 0 := by omega
    exact isZero_singularHomologyFunctor_of_contractibleSpace
      (C := ModuleCat R) (ModuleCat.of R R)
      (TopCat.of (UniversalCover.SubgroupQuotient x₀ H)) hq0
  exact hsing.of_iso (hcov.singularHomologyIsoGroupHomology R q).symm

end GreatCircle

/-- The standard unknot in $S^3$ has contractible universal cover, proved unconditionally under
standard Lean axioms. -/
theorem contractibleSpace_universalCover_compl_range_unknot
    (x₀ : ((range unknot)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ContractibleSpace (UniversalCover x₀) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have h : unknot = TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) complexToEuclideanFour :=
    unknot_eq_greatCircle
  revert x₀
  rw [h]
  exact contractibleSpace_universalCover_compl_range_greatCircle complexToEuclideanFour

/-! ### Sharpness Counterexample 1: Equatorial Circle in $S^2$ -/

/-- The equatorial circle embedding $S^1 \hookrightarrow S^2 \subset \mathbb{R}^3$,
$z \mapsto (\mathrm{Re}\ z, \mathrm{Im}\ z, 0)$. -/
def equatorCircleS2 (z : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![Complex.re (z : ℂ), Complex.im (z : ℂ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    have hnorm : (Complex.re (z : ℂ)) ^ 2 + (Complex.im (z : ℂ)) ^ 2 = 1 := by
      have hz := Circle.norm_coe z
      rw [Complex.norm_eq_sqrt_sq_add_sq] at hz
      have hsq := congrArg (· ^ 2) hz
      rwa [Real.sq_sqrt (by positivity), one_pow] at hsq
    simp [Fin.sum_univ_three, hnorm]⟩

@[simp]
theorem coe_equatorCircleS2_apply (z : Circle) :
    (equatorCircleS2 z : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![Complex.re (z : ℂ), Complex.im (z : ℂ), 0] := by
  rfl

theorem continuous_equatorCircleS2 : Continuous equatorCircleS2 := by
  refine Continuous.subtype_mk ?_ _
  have hfn : Continuous (fun z : Circle ↦ ![(z : ℂ).re, (z : ℂ).im, (0 : ℝ)]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hfn

theorem injective_equatorCircleS2 : Function.Injective equatorCircleS2 := by
  intro z₁ z₂ h
  apply Subtype.ext
  apply Complex.ext
  · have h0 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (p : EuclideanSpace ℝ (Fin 3)).ofLp 0) h
    simpa [equatorCircleS2] using h0
  · have h1 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (p : EuclideanSpace ℝ (Fin 3)).ofLp 1) h
    simpa [equatorCircleS2] using h1

/-- Codimension-$1$ sharpness: $S^2 \setminus K_{\mathrm{eq}}(S^1)$ is not preconnected. -/
theorem not_isPreconnected_compl_range_equatorCircleS2 :
    ¬ _root_.IsPreconnected
        ((range equatorCircleS2)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  let h : sphere (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    equatorCircleS2 ∘ Circle.homeomorphSphere.symm
  have hrange : range h = range equatorCircleS2 :=
    Circle.homeomorphSphere.symm.surjective.range_comp equatorCircleS2
  rw [← hrange]
  exact not_isPreconnected_compl_range_sphere (by rw [Complex.finrank_real_complex]; simp)
    (continuous_equatorCircleS2.comp Circle.homeomorphSphere.symm.continuous)
    (injective_equatorCircleS2.comp Circle.homeomorphSphere.symm.injective)

/-- Codimension-$1$ sharpness: $S^2 \setminus K_{\mathrm{eq}}(S^1)$ is not path-connected. -/
theorem not_pathConnectedSpace_compl_range_equatorCircleS2 :
    ¬ PathConnectedSpace ↥((range equatorCircleS2)ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  intro hpc
  have : ConnectedSpace ↥((range equatorCircleS2)ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := inferInstance
  have hpre : _root_.IsPreconnected
      ((range equatorCircleS2)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact not_isPreconnected_compl_range_equatorCircleS2 hpre

/-! ### Sharpness Counterexample 2: Closed $3$-Manifold $S^1 \times S^2$ -/

/-- A distinguished basepoint $(1, e_1) \in S^1 \times S^2$. -/
def circleProdSphere2Basepoint :
    Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (1, ⟨WithLp.toLp 2 ![1, 0, 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]⟩)

@[simp]
theorem circleProdSphere2Basepoint_fst : circleProdSphere2Basepoint.1 = 1 := by
  rfl

@[simp]
theorem coe_circleProdSphere2Basepoint_snd :
    (circleProdSphere2Basepoint.2 : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![1, 0, 0] := by
  rfl

/-- The fundamental group of $S^1 \times S^2$ is infinite cyclic:
$\pi_1(S^1 \times S^2, m_0) \simeq^* \mathrm{Multiplicative}\ \mathbb{Z}$. -/
def fundamentalGroupCircleProdSphere2MulEquiv :
    FundamentalGroup (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      circleProdSphere2Basepoint ≃* Multiplicative ℤ :=
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let eFst : FundamentalGroup Circle circleProdSphere2Basepoint.1 ×
      FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        circleProdSphere2Basepoint.2 ≃*
      FundamentalGroup Circle circleProdSphere2Basepoint.1 :=
    { toFun := Prod.fst
      invFun := fun a ↦ (a, 1)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  ((FundamentalGroup.prodMulEquiv circleProdSphere2Basepoint.1
      circleProdSphere2Basepoint.2).trans eFst).trans
    (Circle.fundamentalGroupMulEquiv 1)

/-- The commutator subgroup of $\pi_1(S^1 \times S^2, m_0)$ is trivial. -/
theorem commutator_fundamentalGroup_circleProdSphere2_eq_bot :
    commutator (FundamentalGroup (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      circleProdSphere2Basepoint) = ⊥ := by
  have : IsMulCommutative (FundamentalGroup (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      circleProdSphere2Basepoint) :=
    ⟨⟨fun a b ↦ fundamentalGroupCircleProdSphere2MulEquiv.injective
      (by rw [map_mul, map_mul, mul_comm])⟩⟩
  exact commutator_eq_bot _

/-- The second integral singular homology $H_2(S^1 \times S^2; \mathbb{Z})$ is nontrivial. -/
theorem not_isZero_singularHomology_two_circleProdSphere2 :
    ¬ IsZero (((singularChains ℤ).obj
      (TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 2) := by
  intro hzero
  let ι : TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⟶
      TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TopCat.ofHom ⟨fun y ↦ (1, y), continuous_const.prodMk continuous_id⟩
  let pr : TopCat.of (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ⟶
      TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  have hcomp : ι ≫ pr = 𝟙 _ := rfl
  have hid :
      HomologicalComplex.homologyMap ((singularChains ℤ).map ι) 2 ≫
        HomologicalComplex.homologyMap ((singularChains ℤ).map pr) 2 = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, hcomp,
      CategoryTheory.Functor.map_id]
    exact HomologicalComplex.homologyMap_id _ 2
  have hS2zero : IsZero (((singularChains ℤ).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).homology 2) := by
    refine IsZero.of_mono_eq_zero (𝟙 _) ?_
    rw [← hid, hzero.eq_of_tgt (HomologicalComplex.homologyMap ((singularChains ℤ).map ι) 2) 0,
      Limits.zero_comp]
  have hred : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
    hS2zero.of_iso ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 1).app _)
  have hZ : IsZero (ModuleCat.of ℤ ℤ) :=
    hred.of_iso (reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
      (EuclideanSpace.basisFun (Fin 3) ℝ)).symm
  exact not_subsingleton ℤ (ModuleCat.subsingleton_of_isZero hZ)

/-- By contrast, $H_2(\pi_1(S^1 \times S^2, m_0); \mathbb{Z}) = 0$. -/
theorem isZero_groupHomology_two_fundamentalGroup_circleProdSphere2 :
    IsZero (groupHomology (Rep.trivial ℤ
      (FundamentalGroup (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        circleProdSphere2Basepoint) ℤ) 2) := by
  let e := fundamentalGroupCircleProdSphere2MulEquiv
  let eIso : groupHomology (Rep.trivial ℤ
      (FundamentalGroup (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        circleProdSphere2Basepoint) ℤ) 2 ≅
      groupHomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) 2 :=
    groupHomology.mapIso e (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) 2
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have ⟨x₀⟩ := SmoothCircleEmbedding.nonempty_compl_range unknot
  let y₀ : ((range (TauCeti.SmoothCircleEmbedding.greatCircle (n := 3) complexToEuclideanFour))ᶜ :
      Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨x₀.1, by rw [← unknot_eq_greatCircle]; exact x₀.2⟩
  have hU := isZero_groupHomology_knotGroup_greatCircle
    complexToEuclideanFour ℤ y₀ (by decide : 2 ≤ 2)
  let eU := TauCeti.SmoothCircleEmbedding.knotGroupGreatCircleMulEquiv complexToEuclideanFour y₀
  let eUIso : groupHomology (Rep.trivial ℤ
      ((TauCeti.SmoothCircleEmbedding.greatCircle (n := 3)
        complexToEuclideanFour).KnotGroup y₀) ℤ) 2 ≅
      groupHomology (Rep.trivial ℤ (Multiplicative ℤ) ℤ) 2 :=
    groupHomology.mapIso eU (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) 2
  exact (hU.of_iso eUIso.symm).of_iso eIso

/-- Closed $3$-manifold sharpness: the universal cover of $S^1 \times S^2$ is not contractible,
even though $\pi_1(S^1 \times S^2) \cong \mathbb{Z}$ matches the unknot group. -/
theorem not_contractibleSpace_universalCover_circleProdSphere2 :
    ¬ ContractibleSpace (UniversalCover circleProdSphere2Basepoint) := by
  intro hcontr
  have : StronglyLocallyContractibleSpace (EuclideanSpace ℝ (Fin 2)) :=
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))).stronglyLocallyContractibleSpace
  have : StronglyLocallyContractibleSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.stronglyLocallyContractibleSpace (H := EuclideanSpace ℝ (Fin 2))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  have hcov : IsQuotientCoveringMap
      (TopCat.ofHom ⟨UniversalCover.proj (x₀ := circleProdSphere2Basepoint),
        UniversalCover.continuous_proj circleProdSphere2Basepoint⟩)
      (FundamentalGroup (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        circleProdSphere2Basepoint) := UniversalCover.isQuotientCoveringMap
  exact not_isZero_singularHomology_two_circleProdSphere2 <|
    isZero_groupHomology_two_fundamentalGroup_circleProdSphere2.of_iso
      (hcov.singularHomologyIsoGroupHomology ℤ 2)

/-- Joint non-vacuity witness under standard Lean axioms: the standard unknot in $S^3$ admits
both a complement basepoint and a solid-torus neighborhood. -/
example :
    ∃ (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (hΦ : IsSolidTorusNeighborhood K Φ),
      (IsSolidTorusNeighborhood.boundaryBasepoint hΦ :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ (range K)ᶜ := by
  obtain ⟨Φ, hΦ⟩ := SmoothCircleEmbedding.exists_isSolidTorusNeighborhood unknot
  exact ⟨unknot, Φ, hΦ, (IsSolidTorusNeighborhood.boundaryBasepoint hΦ).2⟩

end PaperLib.KnotTheory.Alexander.KnotComplement.Asphericity

end
end
