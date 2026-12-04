module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import PaperLib.AlgebraicTopology.Duality.NoncompactPoincareDuality
public import PaperLib.KnotTheory.Alexander.KnotComplement.Basic
public import PaperLib.KnotTheory.Alexander.KnotComplement.Peripheral
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Existence
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.SubgroupQuotient
public import TauCeti.KnotTheory.KnotGroup

import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Relative
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.Coinvariants
import TauCeti.AlgebraicTopology.Singular.CompactSupport
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.AlgebraicTopology.UniversalCover.Action
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Bijection
import TauCeti.AlgebraicTopology.UniversalCover.Classification.DeckGroup
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Fiber.Monodromy
import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Covering
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.Geometry.Manifold.Instances.Comap
import TauCeti.LowDimTopology.DehnSurgery.SeifertFraming
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.Homotopy.Monodromy.BasepointChange
import TauCeti.Topology.Homotopy.Monodromy.Functoriality
import TauCeti.Topology.Homotopy.Monodromy.PreimageComponents

/-!
# Higher Homology Vanishing of the Infinite Cyclic Knot Covering

Unconditional formalization (under standard Lean axioms) of Milnor's theorem that the integral
singular homology $H_q(\widetilde{E}_{K, x_0}; \mathbb{Z})$ of the infinite cyclic covering space
of any smooth knot complement $X_K := S^3 \setminus K(S^1)$ vanishes for every degree $q \ge 2$.

## Main results

In `PaperLib.KnotTheory.Alexander.KnotComplement.InfiniteCyclicCover`:
- `isQuotientCoveringMap_subgroupQuotientProj_commutator`: the projection
  $p \colon \widetilde{E}_{K, x_0} \to S^3 \setminus K(S^1)$ is a quotient covering map for
  $\mathrm{Multiplicative}\ \mathbb{Z}$.
- `noncompactSpace_infiniteCyclicCover`: $\widetilde{E}_{K, x_0}$ is noncompact.
- `nonempty_homologicalOrientation_infiniteCyclicCover`: $\widetilde{E}_{K, x_0}$ admits a
  homological orientation.
- `injective_compactSupportCohomologyToOrdinary_one`: one-endedness and injectivity of
  $H^1_c(\widetilde{E}_{K, x_0}; \mathbb{Z}) \to H^1(\widetilde{E}_{K, x_0}; \mathbb{Z})$.
- `surjective_id_sub_deckHomologyMap_one`: surjectivity of $1 - t_*$ on
  $H_1(\widetilde{E}_{K, x_0}; \mathbb{Z})$.
- `eq_zero_of_finite_support_orbit`: support-width vanishing lemma for $\mathbb{Z}$-equivariant
  homomorphisms.
- `isZero_singularHomology_infiniteCyclicCover`: $H_q(\widetilde{E}_{K, x_0}; \mathbb{Z}) = 0$
  for all $q \ge 2$.

## References

- J. Milnor, *Infinite cyclic coverings*, in *Conference on the Topology of Manifolds* (Michigan
  State Univ., 1967), Prindle, Weber & Schmidt, Boston, 1968, pp. 115–133.
- R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Ginn and Co., 1963 (reprinted
  Graduate Texts in Mathematics 57, Springer, 1977, Chapter VII,
  DOI: `10.1007/978-1-4612-9935-6`).
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.2–3.3,
  ISBN: `0-521-79540-0`.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Set Topology TauCeti Module
open PaperLib.AlgebraicTopology.Duality.NoncompactPoincareDuality
open PaperLib.KnotTheory.Alexander.KnotComplement
open scoped unitInterval Manifold ContinuousMap

namespace PaperLib.KnotTheory.Alexander.KnotComplement.InfiniteCyclicCover

/-! ### Proper Discontinuity of Quotient Covering Actions -/

section ProperAction

/-- Any quotient covering action of a group `G` on `E` over a Hausdorff base `B` is properly
discontinuous. -/
private theorem properlyDiscontinuousSMul_of_isQuotientCoveringMap
    {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
    [Group G] [MulAction G E] {p : E → B} (hG : IsQuotientCoveringMap p G) :
    ProperlyDiscontinuousSMul G E where
  finite_disjoint_inter_image {K₁ K₂} hK₁ hK₂ := by
    let _ : ContinuousConstSMul G E := ⟨hG.continuous_const_smul⟩
    have hpair : ∀ q : E × E, ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ q.1 ∈ U ∧ q.2 ∈ V ∧
        {g : G | ((g • ·) '' U ∩ V).Nonempty}.Finite := by
      rintro ⟨x, y⟩
      by_cases hxy : p x = p y
      · obtain ⟨g₀, hg₀⟩ := (hG.apply_eq_iff_mem_orbit (e₁ := y) (e₂ := x)).1 hxy.symm
        obtain ⟨U, hU, hdisj⟩ := hG.disjoint x
        obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.1 hU
        refine ⟨W, (g₀ • ·) '' W, hWopen, hWopen.smul g₀, hxW, ⟨x, hxW, hg₀⟩, ?_⟩
        refine (Set.finite_singleton g₀).subset ?_
        rintro g ⟨z, ⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hw₂eq⟩⟩
        have hw₂eq' : g₀ • w₂ = g • w₁ := hw₂eq
        have hmem : (g₀⁻¹ * g) • w₁ = w₂ := by
          rw [mul_smul, ← hw₂eq', inv_smul_smul]
        have h1 : g₀⁻¹ * g = 1 :=
          hdisj (g₀⁻¹ * g) ⟨w₂, ⟨w₁, hWsub hw₁, hmem⟩, hWsub hw₂⟩
        exact Set.mem_singleton_iff.2 (inv_mul_eq_one.1 h1).symm
      · obtain ⟨U', V', hU'open, hV'open, hxU', hyV', hUV'disj⟩ := t2_separation hxy
        refine ⟨p ⁻¹' U', p ⁻¹' V', hU'open.preimage hG.continuous,
          hV'open.preimage hG.continuous, hxU', hyV', ?_⟩
        refine Set.finite_empty.subset ?_
        rintro g ⟨z, ⟨w, hw, rfl⟩, hgw⟩
        have hpw : p (g • w) = p w :=
          (hG.apply_eq_iff_mem_orbit (e₁ := g • w) (e₂ := w)).2 ⟨g, rfl⟩
        exact Set.disjoint_left.1 hUV'disj (hpw ▸ hw) hgw
    choose U V hUo hVo hxU hyV hfin using hpair
    have hcov : K₁ ×ˢ K₂ ⊆ ⋃ q : E × E, U q ×ˢ V q := fun q _ ↦
      Set.mem_iUnion.2 ⟨q, hxU q, hyV q⟩
    obtain ⟨s, hs⟩ := (hK₁.prod hK₂).elim_finite_subcover (fun q ↦ U q ×ˢ V q)
      (fun q ↦ (hUo q).prod (hVo q)) hcov
    refine (s.finite_toSet.biUnion fun q _ ↦ hfin q).subset ?_
    rintro g ⟨z, ⟨x, hx, rfl⟩, hy⟩
    have hxy : (x, g • x) ∈ ⋃ q ∈ s, U q ×ˢ V q := hs ⟨hx, hy⟩
    obtain ⟨q, hqs, hxUq, hgxVq⟩ := Set.mem_iUnion₂.1 hxy
    exact Set.mem_iUnion₂.2 ⟨q, hqs, g • x, ⟨x, hxUq, rfl⟩, hgxVq⟩

end ProperAction

/-! ### Geometric and Covering Setup for the Infinite Cyclic Knot Covering -/

section Setup

variable (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
variable (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))

/-- Canonical isomorphism between the deck group of the infinite cyclic covering and
`Multiplicative ℤ`, constructed from a solid-torus neighborhood of `K`. -/
def deckMulEquivInt :
    deck (UniversalCover.subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀))) ≃*
      Multiplicative ℤ :=
  let hΦ_ex := SmoothCircleEmbedding.exists_isSolidTorusNeighborhood K
  let Φ := hΦ_ex.choose
  let hΦ := hΦ_ex.choose_spec
  let _ := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  let _ := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  let _ := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  let xB := IsSolidTorusNeighborhood.boundaryBasepoint hΦ
  let α : Path x₀ xB := PathConnectedSpace.somePath x₀ xB
  let eπ : K.KnotGroup x₀ ≃*
      FundamentalGroup ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) xB :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath α
  let eab : (K.KnotGroup x₀ ⧸ commutator (K.KnotGroup x₀)) ≃*
      Group.Abelianization
        (FundamentalGroup ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) xB) :=
    QuotientGroup.congr (commutator (K.KnotGroup x₀))
      (commutator
        (FundamentalGroup ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) xB))
      eπ
      (by
        change Subgroup.map eπ.toMonoidHom ⁅(⊤ : Subgroup (K.KnotGroup x₀)), ⊤⁆ =
          ⁅(⊤ : Subgroup _), ⊤⁆
        rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ eπ.surjective])
  (UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀
    (commutator (K.KnotGroup x₀))).symm.trans
      (eab.trans (IsSolidTorusNeighborhood.abelianizationEquiv hΦ))

private lemma deckMulEquivInt_deckSubgroupQuotientProjEquivOfNormal (g : K.KnotGroup x₀) :
    let hΦ_ex := SmoothCircleEmbedding.exists_isSolidTorusNeighborhood K
    let hΦ := hΦ_ex.choose_spec
    have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
    have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
    have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
    let xB := IsSolidTorusNeighborhood.boundaryBasepoint hΦ
    let α : Path x₀ xB := PathConnectedSpace.somePath x₀ xB
    deckMulEquivInt K x₀
        (UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀
          (commutator (K.KnotGroup x₀)) (QuotientGroup.mk g)) =
      IsSolidTorusNeighborhood.abelianizationHom hΦ
        (FundamentalGroup.fundamentalGroupMulEquivOfPath α g) := by
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  let hΦ_ex := SmoothCircleEmbedding.exists_isSolidTorusNeighborhood K
  let hΦ := hΦ_ex.choose_spec
  let xB := IsSolidTorusNeighborhood.boundaryBasepoint hΦ
  let α : Path x₀ xB := PathConnectedSpace.somePath x₀ xB
  let eπ := FundamentalGroup.fundamentalGroupMulEquivOfPath α
  let eab : (K.KnotGroup x₀ ⧸ commutator (K.KnotGroup x₀)) ≃*
      Group.Abelianization
        (FundamentalGroup ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) xB) :=
    QuotientGroup.congr (commutator (K.KnotGroup x₀))
      (commutator
        (FundamentalGroup ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) xB))
      eπ
      (by
        change Subgroup.map eπ.toMonoidHom ⁅(⊤ : Subgroup (K.KnotGroup x₀)), ⊤⁆ =
          ⁅(⊤ : Subgroup _), ⊤⁆
        rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ eπ.surjective])
  change ((UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀
      (commutator (K.KnotGroup x₀))).symm.trans
        (eab.trans (IsSolidTorusNeighborhood.abelianizationEquiv hΦ)))
      (UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀
        (commutator (K.KnotGroup x₀)) (QuotientGroup.mk g)) = _
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulEquiv.trans_apply]
  have heab : eab (QuotientGroup.mk g) = Group.Abelianization.of (eπ g) :=
    QuotientGroup.congr_mk _ _ _ _ g
  rw [heab]
  exact IsSolidTorusNeighborhood.abelianizationEquiv_apply hΦ (eπ g)

/-- The `Multiplicative ℤ` deck action on the infinite cyclic covering space
$\widetilde{E}_{K, x_0}$. -/
@[instance_reducible]
def infiniteCyclicDeckAction :
    MulAction (Multiplicative ℤ)
      (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) :=
  MulAction.compHom _ (deckMulEquivInt K x₀).symm.toMonoidHom

private theorem isQuotientCoveringMap_compHom {E B G H : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [Group G] [Group H] [MulAction G E]
    {p : E → B} (hG : IsQuotientCoveringMap p G) (e : G ≃* H) :
    let _ := MulAction.compHom E e.symm.toMonoidHom
    IsQuotientCoveringMap p H := by
  let _ := MulAction.compHom E e.symm.toMonoidHom
  exact hG.of_smul_eq e fun {g y} ↦ congrArg (· • y) (e.symm_apply_apply g)

/-- The covering projection $p \colon \widetilde{E}_{K, x_0} \to S^3 \setminus K(S^1)$ is a
quotient covering map for the infinite cyclic deck action of
$\mathrm{Multiplicative}\ \mathbb{Z}$. -/
theorem isQuotientCoveringMap_subgroupQuotientProj_commutator :
    let _ := infiniteCyclicDeckAction K x₀
    IsQuotientCoveringMap
      (UniversalCover.subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀)))
      (Multiplicative ℤ) := by
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  have hp : IsCoveringMap (UniversalCover.subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀))) :=
    UniversalCover.isCoveringMap_subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀))
  have hreg : Deck.IsRegular
      (UniversalCover.subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀))) :=
    (UniversalCover.isRegular_subgroupQuotientProj_iff_normal x₀
      (commutator (K.KnotGroup x₀))).2 inferInstance
  exact isQuotientCoveringMap_compHom (hreg.isQuotientCoveringMap hp) (deckMulEquivInt K x₀)

/-- The infinite cyclic covering space $\widetilde{E}_{K, x_0}$ is noncompact. -/
theorem noncompactSpace_infiniteCyclicCover :
    NoncompactSpace (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) := by
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  rw [← not_compactSpace_iff]
  intro hcomp
  have hp_cont : Continuous
      (UniversalCover.subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀))) :=
    (UniversalCover.isCoveringMap_subgroupQuotientProj x₀ _).continuous
  have hp_surj : Function.Surjective
      (UniversalCover.subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀))) :=
    UniversalCover.subgroupQuotientProj_surjective x₀ _
  have hX_comp : CompactSpace ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [← isCompact_univ_iff, ← hp_surj.range_eq]
    exact isCompact_range hp_cont
  have hclosed : IsClosed ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    (isCompact_iff_compactSpace.2 hX_comp).isClosed
  have hclopen : IsClopen ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨hclosed, SmoothCircleEmbedding.isOpen_compl_range K⟩
  have hne : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty :=
    Set.nonempty_coe_sort.1 (SmoothCircleEmbedding.nonempty_compl_range K)
  have huniv : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = Set.univ :=
    (isClopen_iff.1 hclopen).resolve_left hne.ne_empty
  have hmem : K 1 ∈ ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [huniv]
    trivial
  exact hmem (Set.mem_range_self 1)

/-- The charted space structure on the infinite cyclic covering space $\widetilde{E}_{K, x_0}$
modelled on $\mathbb{R}^3$, pulled back along the covering projection. -/
@[instance_reducible]
def chartedSpaceInfiniteCyclicCover :
    ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) :=
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    TopologicalSpace.Opens.instChartedSpace
      ⟨(range K)ᶜ, SmoothCircleEmbedding.isOpen_compl_range K⟩
  (UniversalCover.isCoveringMap_subgroupQuotientProj x₀
    (commutator (K.KnotGroup x₀))).isLocalHomeomorph.chartedSpaceComap

/-- The infinite cyclic covering space $\widetilde{E}_{K, x_0}$ admits a homological orientation
in dimension $3$. -/
theorem nonempty_homologicalOrientation_infiniteCyclicCover :
    let _ := chartedSpaceInfiniteCyclicCover K x₀
    have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
    have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
    Nonempty (HomologicalOrientation
      (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀)))
      (EuclideanSpace ℝ (Fin 3)) 3) := by
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    TopologicalSpace.Opens.instChartedSpace
      ⟨(range K)ᶜ, SmoothCircleEmbedding.isOpen_compl_range K⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) :=
    chartedSpaceInfiniteCyclicCover K x₀
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨oS3⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (E := EuclideanSpace ℝ (Fin 3)) hdim
  let oX : HomologicalOrientation
      ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (EuclideanSpace ℝ (Fin 3)) 3 :=
    oS3.comap (SmoothCircleEmbedding.isOpen_compl_range K).isOpenEmbedding_subtypeVal
  exact ⟨homologicalOrientationComapOfIsLocalHomeomorph
    (UniversalCover.isCoveringMap_subgroupQuotientProj x₀ _).isLocalHomeomorph oX⟩

end Setup

/-! ### One-Endedness and Injectivity of $H^1_c \to H^1$ -/

section OneEnded

/-- The canonical comparison morphism $H^n_c(X; R, M) \to H^n(X; R, M)$ from compactly supported
singular cohomology to ordinary singular cohomology. -/
def compactSupportCohomologyToOrdinary
    (X : TopCat.{0}) (R M : ModuleCat.{0} ℤ) (n : ℕ) :
    X.compactSupportCohomology R ℤ M n ⟶ X.singularCohomology R ℤ M n :=
  TopCat.compactSupportCohomologyDesc
    (fun K ↦ (TopPair.ofSubset (K : Set X)ᶜ).singularCohomologyπ R ℤ M n)
    (fun _ _ h ↦ TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
      (TopCat.mapsTo_id_compl_compacts h) n)

@[reassoc (attr := simp)]
private lemma compactSupportCohomologyι_comp_toOrdinary
    (X : TopCat.{0}) (R M : ModuleCat.{0} ℤ) (n : ℕ) (K : TopologicalSpace.Compacts X) :
    TopCat.compactSupportCohomologyι (R := R) (k := ℤ) (M := M) n K ≫
      compactSupportCohomologyToOrdinary X R M n =
      (TopPair.ofSubset (K : Set X)ᶜ).singularCohomologyπ R ℤ M n :=
  TopCat.compactSupportCohomologyι_desc _ _ K

/-- The open solid torus of radius `ε ∈ (0, 1)` inside `S³`. -/
private def openTube {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (ε : ℝ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < ε}

private lemma isOpen_openTube {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : IsSolidTorusNeighborhood f Φ) {ε : ℝ} (hε1 : ε ≤ 1) :
    IsOpen (openTube (Φ := Φ) ε) := by
  have hS : IsOpen {p : SolidTorus | ‖(p.1 : ℂ)‖ < ε} :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const
  obtain ⟨W, hW, hpre⟩ := hΦ.isEmbedding.isInducing.isOpen_iff.1 hS
  have heq : openTube (Φ := Φ) ε = W ∩ (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1}) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, p, lt_of_lt_of_le hp hε1, rfl⟩
      have : p ∈ Φ ⁻¹' W := hpre.symm ▸ hp
      exact this
    · rintro ⟨hxW, p, _, rfl⟩
      have hp : p ∈ {p : SolidTorus | ‖(p.1 : ℂ)‖ < ε} := hpre ▸ hxW
      exact ⟨p, hp, rfl⟩
  rw [heq]
  exact hW.inter hΦ.isOpen_image

private lemma range_subset_openTube {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : IsSolidTorusNeighborhood f Φ) {ε : ℝ} (hε0 : 0 < ε) :
    range f ⊆ openTube (Φ := Φ) ε := by
  rintro _ ⟨z, rfl⟩
  exact ⟨(0, z), by simpa using hε0, hΦ.apply_zero z⟩

private lemma isCompact_compl_puncturedTube
    {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : IsSolidTorusNeighborhood f Φ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    IsCompact ((Subtype.val ⁻¹' openTube (Φ := Φ) ε :
      Set ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))ᶜ) := by
  rw [IsEmbedding.subtypeVal.isInducing.isCompact_iff]
  have himg : Subtype.val '' ((Subtype.val ⁻¹' openTube (Φ := Φ) ε :
      Set ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))ᶜ) =
      (openTube (Φ := Φ) ε)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hxr : x ∈ (range f)ᶜ := fun hmem ↦ hx (range_subset_openTube hΦ hε0 hmem)
      exact ⟨⟨x, hxr⟩, hx, rfl⟩
  rw [himg]
  exact (isOpen_openTube hΦ hε1).isClosed_compl.isCompact

private lemma exists_radius_disjoint_puncturedTube
    {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : IsSolidTorusNeighborhood f Φ)
    {C : Set ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))} (hC : IsCompact C) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      Disjoint C (Subtype.val ⁻¹' openTube (Φ := Φ) ε) := by
  let C' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.val '' C
  have hC'_closed : IsClosed C' := (hC.image continuous_subtype_val).isClosed
  have hpre_comp : IsCompact (Φ ⁻¹' C') :=
    (hC'_closed.preimage hΦ.isEmbedding.continuous).isCompact
  by_cases hne : (Φ ⁻¹' C').Nonempty
  · have hcont : Continuous fun p : SolidTorus ↦ ‖(p.1 : ℂ)‖ :=
      continuous_norm.comp (continuous_subtype_val.comp continuous_fst)
    obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hpre_comp.exists_isMinOn hne hcont.continuousOn
    have hp₀_ne : (p₀.1 : ℂ) ≠ 0 := by
      intro h0
      obtain ⟨y, _, hy⟩ := hp₀_mem
      have : Φ p₀ ∈ range f := (hΦ.apply_mem_range_iff p₀).2 h0
      exact y.2 (hy ▸ this)
    have hm : 0 < ‖(p₀.1 : ℂ)‖ := norm_pos_iff.2 hp₀_ne
    refine ⟨min (1 / 2) (‖(p₀.1 : ℂ)‖ / 2), by positivity,
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
    rw [Set.disjoint_left]
    rintro x hxC ⟨p, hp_lt, hpx⟩
    have hp_mem : p ∈ Φ ⁻¹' C' := ⟨x, hxC, hpx.symm⟩
    have hle : ‖(p₀.1 : ℂ)‖ ≤ ‖(p.1 : ℂ)‖ := hp₀_min hp_mem
    have hlt : ‖(p.1 : ℂ)‖ < ‖(p₀.1 : ℂ)‖ / 2 := lt_of_lt_of_le hp_lt (min_le_right _ _)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [Set.disjoint_left]
    rintro x hxC ⟨p, _, hpx⟩
    have hp_mem : p ∈ Φ ⁻¹' C' := ⟨x, hxC, hpx.symm⟩
    rw [hne] at hp_mem
    exact hp_mem

private lemma isPathConnected_puncturedTube
    {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : IsSolidTorusNeighborhood f Φ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsPathConnected (Subtype.val ⁻¹' openTube (Φ := Φ) ε :
      Set ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  let U : Set ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Subtype.val ⁻¹' openTube (Φ := Φ) ε
  have hnorm_half : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hmem_ball_half : ((ε / 2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_half]; linarith
  have hx0_compl : Φ (⟨((ε / 2 : ℝ) : ℂ), hmem_ball_half⟩, 1) ∈ (range f)ᶜ := by
    intro hmem
    have h0 := (hΦ.apply_mem_range_iff _).1 hmem
    have : (ε / 2 : ℝ) = 0 := Complex.ofReal_eq_zero.1 h0
    linarith
  let xε : ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨Φ (⟨((ε / 2 : ℝ) : ℂ), hmem_ball_half⟩, 1), hx0_compl⟩
  have hxε_mem : xε ∈ U := ⟨(⟨((ε / 2 : ℝ) : ℂ), hmem_ball_half⟩, 1), by
    change ‖((ε / 2 : ℝ) : ℂ)‖ < ε; rw [hnorm_half]; linarith, rfl⟩
  refine ⟨xε, hxε_mem, ?_⟩
  rintro y ⟨⟨⟨w, hw_ball⟩, z⟩, hw_lt, hwy⟩
  change ‖w‖ < ε at hw_lt
  have hw_ne : w ≠ 0 := by
    intro h0
    have : Φ (⟨w, hw_ball⟩, z) ∈ range f := (hΦ.apply_mem_range_iff _).2 h0
    exact y.2 (hwy ▸ this)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  let u : Circle := ⟨‖w‖⁻¹ • w, by
    change ‖w‖⁻¹ • w ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw_pos),
      inv_mul_cancel₀ hw_pos.ne']⟩
  have hu_norm : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
  let γ1_w : I → ℂ := fun t ↦ (((1 - (t : ℝ)) * ‖w‖ + (t : ℝ) * (ε / 2) : ℝ) : ℂ) * (u : ℂ)
  have hγ1_norm : ∀ t : I, ‖γ1_w t‖ = (1 - (t : ℝ)) * ‖w‖ + (t : ℝ) * (ε / 2) := fun t ↦ by
    have hpos : 0 ≤ (1 - (t : ℝ)) * ‖w‖ + (t : ℝ) * (ε / 2) := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
      nlinarith
    simp only [γ1_w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, hu_norm, mul_one]
  have hγ1_pos : ∀ t : I, 0 < ‖γ1_w t‖ := fun t ↦ by
    rw [hγ1_norm t]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    by_cases ht : (t : ℝ) = 0
    · rw [ht]; linarith
    · have : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith
  have hγ1_lt : ∀ t : I, ‖γ1_w t‖ < ε := fun t ↦ by
    rw [hγ1_norm t]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    nlinarith
  have hγ1_ball : ∀ t : I, γ1_w t ∈ Metric.closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [hγ1_lt t]
  have hγ1_compl : ∀ t : I, Φ (⟨γ1_w t, hγ1_ball t⟩, z) ∈ (range f)ᶜ := fun t hmem ↦
    (norm_pos_iff.1 (hγ1_pos t)) ((hΦ.apply_mem_range_iff _).1 hmem)
  have hγ1_0 : γ1_w 0 = w := by
    simp only [γ1_w, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, u, Complex.real_smul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hw_pos.ne', Complex.ofReal_one, one_mul]
  let y1 : ↥((range f)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨Φ (⟨γ1_w 1, hγ1_ball 1⟩, z), hγ1_compl 1⟩
  have hjoin1 : JoinedIn U y y1 := by
    refine ⟨{
      toFun := fun t ↦ ⟨Φ (⟨γ1_w t, hγ1_ball t⟩, z), hγ1_compl t⟩
      continuous_toFun := by
        refine (hΦ.isEmbedding.continuous.comp ?_).subtype_mk _
        refine Continuous.prodMk ?_ continuous_const
        refine Continuous.subtype_mk ?_ _
        exact (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const
      source' := Subtype.ext (by
        change Φ (⟨γ1_w 0, hγ1_ball 0⟩, z) = y.1
        rw [← hwy]
        exact congrArg Φ (Prod.ext (Subtype.ext hγ1_0) rfl))
      target' := rfl }, fun t ↦ ⟨(⟨γ1_w t, hγ1_ball t⟩, z), hγ1_lt t, rfl⟩⟩
  let σ_u : Path u (1 : Circle) := PathConnectedSpace.somePath u 1
  let τ : Path z (1 : Circle) := PathConnectedSpace.somePath z 1
  have hγ2_ball : ∀ t : I, ((ε / 2 : ℝ) : ℂ) * (σ_u t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun t ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, hnorm_half, Circle.norm_coe, mul_one]
      linarith
  have hγ2_compl : ∀ t : I,
      Φ (⟨((ε / 2 : ℝ) : ℂ) * (σ_u t : ℂ), hγ2_ball t⟩, τ t) ∈ (range f)ᶜ := fun t hmem ↦ by
    have h0 := (hΦ.apply_mem_range_iff _).1 hmem
    have h0' : ((ε / 2 : ℝ) : ℂ) * (σ_u t : ℂ) = 0 := h0
    have hnorm0 : ‖((ε / 2 : ℝ) : ℂ) * (σ_u t : ℂ)‖ = 0 := by rw [h0', norm_zero]
    rw [norm_mul, hnorm_half, Circle.norm_coe, mul_one] at hnorm0
    linarith
  have hjoin2 : JoinedIn U y1 xε := by
    refine ⟨{
      toFun := fun t ↦ ⟨Φ (⟨((ε / 2 : ℝ) : ℂ) * (σ_u t : ℂ), hγ2_ball t⟩, τ t), hγ2_compl t⟩
      continuous_toFun := by
        refine (hΦ.isEmbedding.continuous.comp ?_).subtype_mk _
        refine Continuous.prodMk ?_ τ.continuous
        exact Continuous.subtype_mk
          (continuous_const.mul (continuous_subtype_val.comp σ_u.continuous)) _
      source' := Subtype.ext (by
        change Φ (⟨((ε / 2 : ℝ) : ℂ) * (σ_u 0 : ℂ), hγ2_ball 0⟩, τ 0) =
          Φ (⟨γ1_w 1, hγ1_ball 1⟩, z)
        apply congrArg Φ
        refine Prod.ext (Subtype.ext ?_) τ.source
        simp [γ1_w, σ_u.source])
      target' := Subtype.ext (by
        change Φ (⟨((ε / 2 : ℝ) : ℂ) * (σ_u 1 : ℂ), hγ2_ball 1⟩, τ 1) =
          Φ (⟨((ε / 2 : ℝ) : ℂ), hmem_ball_half⟩, 1)
        apply congrArg Φ
        refine Prod.ext (Subtype.ext ?_) τ.target
        simp [σ_u.target]) }, fun t ↦ ⟨(⟨((ε / 2 : ℝ) : ℂ) * (σ_u t : ℂ), hγ2_ball t⟩, τ t), by
          change ‖((ε / 2 : ℝ) : ℂ) * (σ_u t : ℂ)‖ < ε
          rw [norm_mul, hnorm_half, Circle.norm_coe, mul_one]; linarith, rfl⟩⟩
  exact (hjoin1.trans hjoin2).symm

/-- Monodromy along any loop `g ∈ π₁(X, x₀)` on a normal subgroup quotient cover acts via the deck
transformation attached to `g⁻¹`. -/
private lemma monodromy_subgroupQuotientProj_normal
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) [H.Normal]
    [IsMulCommutative (FundamentalGroup X x₀ ⧸ H)]
    (g : FundamentalGroup X x₀)
    (e : (UniversalCover.subgroupQuotientProj x₀ H) ⁻¹' {x₀}) :
    ((UniversalCover.isCoveringMap_subgroupQuotientProj x₀ H).monodromy g.toPath e :
      UniversalCover.SubgroupQuotient x₀ H) =
      (UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ H (QuotientGroup.mk g⁻¹)) •
        (e : UniversalCover.SubgroupQuotient x₀ H) := by
  let p := UniversalCover.subgroupQuotientProj x₀ H
  let hp := UniversalCover.isCoveringMap_subgroupQuotientProj x₀ H
  let q := UniversalCover.subgroupQuotientMap x₀ H
  let qC : C(UniversalCover x₀, UniversalCover.SubgroupQuotient x₀ H) :=
    ⟨q, (UniversalCover.isQuotientCoveringMap_subgroupQuotientMap x₀ H).isCoveringMap.continuous⟩
  let hcovU := UniversalCover.isCoveringMap x₀
  let b0 : UniversalCover x₀ := UniversalCover.basepointLift x₀
  let e0 : p ⁻¹' {x₀} := ⟨q b0, by
    change p (q b0) = x₀
    rw [show p (q b0) = UniversalCover.proj b0 from
      congrFun (UniversalCover.subgroupQuotientProj_comp_subgroupQuotientMap x₀ H) b0]
    exact (UniversalCover.basepointLift x₀).2⟩
  have hbase : (hp.monodromy g.toPath e0 : UniversalCover.SubgroupQuotient x₀ H) =
      (UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ H (QuotientGroup.mk g⁻¹)) •
        (e0 : UniversalCover.SubgroupQuotient x₀ H) := by
    have hcomp : p ∘ qC = UniversalCover.proj :=
      UniversalCover.subgroupQuotientProj_comp_subgroupQuotientMap x₀ H
    have hfib := IsCoveringMap.fiberMap_monodromy hcovU hp qC hcomp g.toPath
      (UniversalCover.basepointLift x₀)
    have hfe0 : Function.fiberMap qC hcomp x₀ (UniversalCover.basepointLift x₀) = e0 :=
      Subtype.ext (Function.fiberMap_apply_coe qC hcomp x₀ (UniversalCover.basepointLift x₀))
    rw [hfe0] at hfib
    have hfib_val := congrArg Subtype.val hfib.symm
    rw [Function.fiberMap_apply_coe, UniversalCover.monodromy_basepointLift x₀ g] at hfib_val
    refine hfib_val.trans ?_
    change UniversalCover.subgroupQuotientMap x₀ H (g⁻¹ • b0) =
      (UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ H (QuotientGroup.mk g⁻¹)).1
        (UniversalCover.subgroupQuotientMap x₀ H b0)
    rw [UniversalCover.subgroupQuotientMap_apply, UniversalCover.subgroupQuotientMap_apply]
    exact (UniversalCover.deckSubgroupQuotientProjEquivOfNormal_mk_apply x₀ H g⁻¹ b0).symm
  have hreg : Deck.IsRegular p :=
    (UniversalCover.isRegular_subgroupQuotientProj_iff_normal x₀ H).2 inferInstance
  have hqcov : IsQuotientCoveringMap p (deck p) := hreg.isQuotientCoveringMap hp
  obtain ⟨d, hd⟩ := (hqcov.apply_eq_iff_mem_orbit (e₁ := e.1) (e₂ := e0.1)).1 (e.2.trans e0.2.symm)
  have hd_fib : d • e0 = e := Subtype.ext hd
  rw [← hd_fib, Deck.monodromy_smul, deck.fiber_smul_coe, hbase]
  change d • ((UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ H (QuotientGroup.mk g⁻¹)) •
      (e0 : UniversalCover.SubgroupQuotient x₀ H)) =
    (UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ H (QuotientGroup.mk g⁻¹)) •
      (d • (e0 : UniversalCover.SubgroupQuotient x₀ H))
  rw [← mul_smul, ← mul_smul]
  let eqv := UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ H
  have hcomm : d * eqv (QuotientGroup.mk g⁻¹) = eqv (QuotientGroup.mk g⁻¹) * d :=
    eqv.symm.injective (by rw [map_mul, map_mul, IsMulCommutative.is_comm.comm])
  rw [hcomm]

/-- If a group homomorphism `φ : G →* Equiv.Perm (p ⁻¹' {x})` satisfies that `φ c` acts on the
fiber by `Multiplicative.ofAdd (-1 : ℤ) • ·`, then `φ (c ^ n)` acts by
`Multiplicative.ofAdd (-n) • ·` for all `n : ℤ`. -/
private theorem monodromyPerm_zpow_smul {G M B : Type*} [Group G] [MulAction (Multiplicative ℤ) M]
    {p : M → B} {x : B} (φ : G →* Equiv.Perm (p ⁻¹' {x})) (c : G)
    (hc : ∀ e : p ⁻¹' {x}, (φ c e : M) = Multiplicative.ofAdd (-1 : ℤ) • (e : M)) :
    ∀ (n : ℤ) (e : p ⁻¹' {x}), (φ (c ^ n) e : M) = Multiplicative.ofAdd (-n) • (e : M) := by
  have hinv : ∀ e : p ⁻¹' {x}, (φ c⁻¹ e : M) = Multiplicative.ofAdd (1 : ℤ) • (e : M) := fun e ↦ by
    have h1 := hc (φ c⁻¹ e)
    have hcancel : φ c (φ c⁻¹ e) = e := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    rw [hcancel] at h1
    have h2 := congrArg (Multiplicative.ofAdd (1 : ℤ) • ·) h1
    rw [← mul_smul, ← ofAdd_add] at h2
    simpa using h2.symm
  intro n
  induction n using Int.induction_on with
  | zero =>
    intro e; simp
  | succ k ih =>
    intro e
    rw [zpow_add, zpow_one, map_mul, Equiv.Perm.mul_apply, ih, hc, ← mul_smul, ← ofAdd_add]
    congr 1
    exact congrArg Multiplicative.ofAdd (by ring)
  | pred k ih =>
    intro e
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, map_mul, Equiv.Perm.mul_apply, ih, hinv,
      ← mul_smul, ← ofAdd_add]
    congr 1
    exact congrArg Multiplicative.ofAdd (by ring)

/-- The preimage $p^{-1}(U_\varepsilon)$ of any punctured open tube around $K$ in the infinite
cyclic covering space $\widetilde{E}_{K, x_0}$ is path-connected. -/
private theorem isPathConnected_preimage_puncturedTube
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let hΦ_ex := SmoothCircleEmbedding.exists_isSolidTorusNeighborhood K
    let Φ := hΦ_ex.choose
    IsPathConnected
      ((UniversalCover.subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀))) ⁻¹'
        (Subtype.val ⁻¹' openTube (Φ := Φ) ε)) := by
  dsimp only
  let hΦ_ex := SmoothCircleEmbedding.exists_isSolidTorusNeighborhood K
  let Φ := hΦ_ex.choose
  let hΦ := hΦ_ex.choose_spec
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  let p := UniversalCover.subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀))
  have hp : IsCoveringMap p := UniversalCover.isCoveringMap_subgroupQuotientProj x₀ _
  let _ : MulAction (Multiplicative ℤ)
      (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) :=
    infiniteCyclicDeckAction K x₀
  have hG : IsQuotientCoveringMap p (Multiplicative ℤ) :=
    isQuotientCoveringMap_subgroupQuotientProj_commutator K x₀
  let U : Set ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Subtype.val ⁻¹' openTube (Φ := Φ) ε
  have hU_pc : IsPathConnected U := isPathConnected_puncturedTube hΦ hε0 hε1
  have hnorm_half : ‖((ε / 2 : ℝ) : ℂ)‖ = ε / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hscale_ball : ∀ (s : I) (w : Circle),
      (((1 - (s : ℝ)) * (ε / 2) + (s : ℝ) : ℝ) : ℂ) * (w : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro s w
    have hpos : 0 ≤ (1 - (s : ℝ)) * (ε / 2) + (s : ℝ) := by
      have hs0 : 0 ≤ (s : ℝ) := s.2.1; have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2; nlinarith
    have hle1 : (1 - (s : ℝ)) * (ε / 2) + (s : ℝ) ≤ 1 := by
      have hs0 : 0 ≤ (s : ℝ) := s.2.1; have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2; nlinarith
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hpos, Circle.norm_coe, mul_one]
    exact hle1
  have hscale_compl : ∀ (s : I) (q : Circle × Circle),
      Φ (⟨(((1 - (s : ℝ)) * (ε / 2) + (s : ℝ) : ℝ) : ℂ) * (q.1 : ℂ),
        hscale_ball s q.1⟩, q.2) ∈ (range K)ᶜ := by
    intro s q hmem
    have h0 : (((1 - (s : ℝ)) * (ε / 2) + (s : ℝ) : ℝ) : ℂ) * (q.1 : ℂ) = 0 :=
      (hΦ.apply_mem_range_iff _).1 hmem
    have hpos : 0 < (1 - (s : ℝ)) * (ε / 2) + (s : ℝ) := by
      have hs0 : 0 ≤ (s : ℝ) := s.2.1; have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2
      by_cases hs : (s : ℝ) = 0
      · rw [hs]; linarith
      · have : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs); nlinarith
    have hnorm0 : ‖(((1 - (s : ℝ)) * (ε / 2) + (s : ℝ) : ℝ) : ℂ) * (q.1 : ℂ)‖ = 0 := by
      rw [h0, norm_zero]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, Circle.norm_coe] at hnorm0
    linarith
  let f₀_U : C(Circle × Circle, U) :=
    { toFun := fun q ↦ ⟨⟨Φ (⟨(((1 - (0 : ℝ)) * (ε / 2) + (0 : ℝ) : ℝ) : ℂ) * (q.1 : ℂ),
          hscale_ball 0 q.1⟩, q.2), hscale_compl 0 q⟩,
        ⟨(⟨(((1 - (0 : ℝ)) * (ε / 2) + (0 : ℝ) : ℝ) : ℂ) * (q.1 : ℂ), hscale_ball 0 q.1⟩, q.2), by
          change ‖(((1 - (0 : ℝ)) * (ε / 2) + (0 : ℝ) : ℝ) : ℂ) * (q.1 : ℂ)‖ < ε
          rw [sub_zero, one_mul, add_zero, norm_mul, hnorm_half, Circle.norm_coe, mul_one]
          linarith, rfl⟩⟩
      continuous_toFun := by
        refine ((hΦ.isEmbedding.continuous.comp ?_).subtype_mk _).subtype_mk _
        refine Continuous.prodMk ?_ continuous_snd
        exact Continuous.subtype_mk
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) _ }
  let f₀ : C(Circle × Circle, ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    (ContinuousMap.mk Subtype.val continuous_subtype_val).comp f₀_U
  let f₁ : C(Circle × Circle, ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    IsSolidTorusNeighborhood.boundaryToComplement hΦ
  let H : f₀.Homotopy f₁ :=
    { toFun := fun sq ↦ ⟨Φ (⟨(((1 - (sq.1 : ℝ)) * (ε / 2) + (sq.1 : ℝ) : ℝ) : ℂ) * (sq.2.1 : ℂ),
        hscale_ball sq.1 sq.2.1⟩, sq.2.2), hscale_compl sq.1 sq.2⟩
      continuous_toFun := by
        refine (hΦ.isEmbedding.continuous.comp ?_).subtype_mk _
        refine Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)
        refine Continuous.subtype_mk ?_ _
        exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
      map_zero_left := fun _ ↦ Subtype.ext rfl
      map_one_left := fun q ↦ Subtype.ext (by
        change Φ (⟨(((1 - (1 : ℝ)) * (ε / 2) + (1 : ℝ) : ℝ) : ℂ) * (q.1 : ℂ), _⟩, q.2) =
          (f₁ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        rw [IsSolidTorusNeighborhood.coe_boundaryToComplement_apply]
        apply congrArg Φ
        refine Prod.ext (Subtype.ext ?_) (SolidTorus.boundaryInclusion_snd q).symm
        simp [SolidTorus.coe_boundaryInclusion_fst]) }
  let xε : ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := f₀ (1, 1)
  have hxε : xε ∈ U := (f₀_U (1, 1)).2
  let cU : FundamentalGroup U ⟨xε, hxε⟩ :=
    FundamentalGroup.map f₀_U (1, 1) (FundamentalGroup.fromPath (.mk (torusCurve 1 0)))
  let cX : FundamentalGroup ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) xε :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨xε, hxε⟩ cU
  have hcX_eq : cX = FundamentalGroup.map f₀ (1, 1)
      (FundamentalGroup.fromPath (.mk (torusCurve 1 0))) := by
    dsimp only [cX, cU, f₀]
    exact (DFunLike.congr_fun
      (FundamentalGroup.map_comp ⟨Subtype.val, continuous_subtype_val⟩ f₀_U (1, 1)) _).symm
  let ρ : Path xε (IsSolidTorusNeighborhood.boundaryBasepoint hΦ) := H.evalAt (1, 1)
  have hmer : FundamentalGroup.fundamentalGroupMulEquivOfPath ρ cX =
      IsSolidTorusNeighborhood.meridian hΦ := by
    rw [hcX_eq, H.fundamentalGroupMulEquivOfPath_evalAt_map (1, 1),
      IsSolidTorusNeighborhood.meridian_eq_torusLoopClass]
    exact (IsSolidTorusNeighborhood.torusLoopClass_eq_map hΦ 1 0).symm
  let xB := IsSolidTorusNeighborhood.boundaryBasepoint hΦ
  let α : Path x₀ xB := PathConnectedSpace.somePath x₀ xB
  let β : Path x₀ xε := α.trans ρ.symm
  have hβ_cX : FundamentalGroup.fundamentalGroupMulEquivOfPath α
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm cX) =
      IsSolidTorusNeighborhood.meridian hΦ := by
    have htr : FundamentalGroup.fundamentalGroupMulEquivOfPath β =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath α).trans
          (FundamentalGroup.fundamentalGroupMulEquivOfPath ρ).symm := by
      dsimp only [β]
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_symm]
    rw [htr, MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.apply_symm_apply, hmer]
  -- Compute the monodromy of `cX` on any element of the fibre `p ⁻¹' {xε}`.
  have hmon_cX : ∀ e : p ⁻¹' {xε},
      (hp.monodromy cX.toPath e :
        UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) =
      Multiplicative.ofAdd (-1 : ℤ) • (e :
        UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) := by
    intro e
    let g₀ : K.KnotGroup x₀ := (FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm cX
    let e₀ : p ⁻¹' {x₀} := (coveringFiberEquiv hp (.mk β)).symm e
    have he_eq : hp.monodromy (.mk β) e₀ = e := by
      rw [← coveringFiberEquiv_apply hp (.mk β)]
      exact (coveringFiberEquiv hp (.mk β)).apply_symm_apply e
    have hbase := hp.monodromy_fundamentalGroupMulEquivOfPath_symm_apply β cX e₀
    rw [he_eq] at hbase
    have hmon_e : hp.monodromy cX.toPath e = hp.monodromy (.mk β) (hp.monodromy g₀.toPath e₀) := by
      rw [← coveringFiberEquiv_apply hp (.mk β)]
      exact ((coveringFiberEquiv hp (.mk β)).apply_symm_apply _).symm.trans
        (congrArg (coveringFiberEquiv hp (.mk β)) hbase).symm
    have hmon_g0 := monodromy_subgroupQuotientProj_normal x₀ (commutator (K.KnotGroup x₀)) g₀ e₀
    let d : deck p := UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀
      (commutator (K.KnotGroup x₀)) (QuotientGroup.mk g₀⁻¹)
    have hd_img : deckMulEquivInt K x₀ d = Multiplicative.ofAdd (-1 : ℤ) := by
      dsimp only [d]
      rw [deckMulEquivInt_deckSubgroupQuotientProjEquivOfNormal K x₀ g₀⁻¹,
        map_inv, map_inv, hβ_cX, IsSolidTorusNeighborhood.meridian_eq_torusLoopClass,
        IsSolidTorusNeighborhood.abelianizationHom_torusLoopClass]
      simp [ofAdd_neg]
    have hd_eq : d = (deckMulEquivInt K x₀).symm (Multiplicative.ofAdd (-1 : ℤ)) :=
      ((deckMulEquivInt K x₀).eq_symm_apply).2 hd_img
    have hmon_g0_fib : hp.monodromy g₀.toPath e₀ = d • e₀ :=
      Subtype.ext (hmon_g0.trans (deck.fiber_smul_coe d e₀).symm)
    rw [hmon_e, hmon_g0_fib, Deck.monodromy_smul, deck.fiber_smul_coe, he_eq, hd_eq]
    rfl
  -- Monodromy of `cX ^ n` acts by `Multiplicative.ofAdd (-n)`.
  have hperm := monodromyPerm_zpow_smul (hp.monodromyPerm xε) cX fun e ↦ by
    rw [IsCoveringMap.coe_monodromyPerm]
    exact hmon_cX e
  have hmon_zpow : ∀ (n : ℤ) (e : p ⁻¹' {xε}),
      (hp.monodromy (cX ^ n).toPath e :
        UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) =
      Multiplicative.ofAdd (-n) • (e :
        UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) := fun n e ↦ by
    rw [← IsCoveringMap.coe_monodromyPerm]
    exact hperm n e
  -- Now prove `IsPathConnected (p ⁻¹' U)`.
  obtain ⟨e_base, he_base⟩ := UniversalCover.subgroupQuotientProj_surjective x₀
    (commutator (K.KnotGroup x₀)) xε
  refine ⟨e_base, by simpa [Set.mem_preimage, he_base, U] using hxε, ?_⟩
  intro y hy
  obtain ⟨e', hye'⟩ := hp.exists_joinedIn_preimage hU_pc hxε hy
  let eb : p ⁻¹' {xε} := ⟨e_base, he_base⟩
  obtain ⟨g, hg⟩ := (hG.apply_eq_iff_mem_orbit (e₁ := e'.1) (e₂ := eb.1)).1 (e'.2.trans eb.2.symm)
  have hjoin_fib : JoinedIn (p ⁻¹' U) (eb :
      UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) (e' :
      UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) := by
    rw [hp.joinedIn_preimage_iff hxε eb e']
    refine ⟨cU ^ (-(Multiplicative.toAdd g)), Subtype.ext ?_⟩
    rw [map_zpow]
    change (hp.monodromy (cX ^ (-(Multiplicative.toAdd g))).toPath eb :
      UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) = e'.1
    rw [hmon_zpow, neg_neg, ofAdd_toAdd]
    exact hg
  exact hjoin_fib.trans hye'.symm

/-- Abstract one-endedness criterion for a quotient covering space $p \colon M \to B$ over a
Hausdorff $3$-manifold base: if $U \subseteq B$ has compact complement and path-connected preimage
disjoint from a compact set $K_0 \subseteq M$, then $K_0$ lies in a compact set $K' \subseteq M$
whose complement lies in a single path component of $M \setminus K_0$. -/
private theorem exists_isCompact_compl_subset_pathComponent_of_isQuotientCoveringMap
    {M B G : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] [TopologicalSpace B] [T2Space B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]
    [Group G] [MulAction G M] {p : M → B} (hG : IsQuotientCoveringMap p G)
    (hp_surj : Function.Surjective p)
    {U : Set B} (hEc : IsCompact Uᶜ) (hUpc : IsPathConnected (p ⁻¹' U))
    {K₀ : Set M} (hK₀ : IsCompact K₀) (hUsub : p ⁻¹' U ⊆ K₀ᶜ) :
    ∃ K' : Set M, IsCompact K' ∧ K₀ ⊆ K' ∧ ∀ u ∈ K'ᶜ, ∀ v ∈ K'ᶜ, JoinedIn K₀ᶜ u v := by
  have hp : IsCoveringMap p := hG.isCoveringMap
  have hprop : ProperlyDiscontinuousSMul G M :=
    properlyDiscontinuousSMul_of_isQuotientCoveringMap hG
  obtain ⟨z₀, hz₀⟩ := hUpc.nonempty
  let V : Set M := pathComponentIn K₀ᶜ z₀
  let K' : Set M := Vᶜ
  have hK₀_sub : K₀ ⊆ K' := fun _ hy hyV ↦ hyV.target_mem hy
  have hU_sub_V : p ⁻¹' U ⊆ V := fun y hy ↦ (hUpc.joinedIn z₀ hz₀ y hy).mono hUsub
  have hK'_sub_E : K' ⊆ p ⁻¹' Uᶜ := fun _ hy hyU ↦ hy (hU_sub_V hyU)
  have hV_open : IsOpen V := hK₀.isClosed.isOpen_compl.pathComponentIn z₀
  have hlocal : ∀ b : B, ∃ (O : Set B) (A D : Set M),
      IsOpen O ∧ b ∈ O ∧ IsCompact A ∧ IsCompact D ∧ IsPathConnected D ∧ z₀ ∈ D ∧
      A ⊆ D ∧ ∀ y : M, p y ∈ O → ∃ g : G, y ∈ (g • ·) '' A := by
    intro b
    obtain ⟨s₀, hs₀⟩ := hp_surj b
    let _ : Nonempty (p ⁻¹' {b}) := ⟨⟨s₀, hs₀⟩⟩
    let t := (hp b).toTrivialization
    have htb : b ∈ t.baseSet := (hp b).mem_toTrivialization_baseSet
    let φ := chartAt (EuclideanSpace ℝ (Fin 3)) b
    have hW_open : IsOpen (φ.target ∩ φ.symm ⁻¹' t.baseSet) :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target t.open_baseSet
    have hφb_mem : φ b ∈ φ.target ∩ φ.symm ⁻¹' t.baseSet :=
      ⟨φ.map_source (mem_chart_source _ b), by
        simpa [Set.mem_preimage, φ.left_inv (mem_chart_source _ b)] using htb⟩
    obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.1 hW_open (φ b) hφb_mem
    let r2 : ℝ := r / 2
    have hr2_pos : 0 < r2 := half_pos hr0
    have hcb_sub : Metric.closedBall (φ b) r2 ⊆ φ.target ∩ φ.symm ⁻¹' t.baseSet :=
      (Metric.closedBall_subset_ball (half_lt_self hr0)).trans hr_sub
    let O : Set B := φ.source ∩ φ ⁻¹' Metric.ball (φ b) r2
    have hO_open : IsOpen O :=
      φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
    have hbO : b ∈ O := ⟨mem_chart_source _ b, Metric.mem_ball_self hr2_pos⟩
    let C : Set B := φ.symm '' Metric.closedBall (φ b) r2
    have hO_sub_C : O ⊆ C := fun x hx ↦ ⟨φ x, Metric.ball_subset_closedBall hx.2, φ.left_inv hx.1⟩
    have hC_sub_base : C ⊆ t.baseSet := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hcb_sub hv).2
    have hC_comp : IsCompact C :=
      (isCompact_closedBall (φ b) r2).image_of_continuousOn
        (φ.continuousOn_symm.mono fun v hv ↦ (hcb_sub hv).1)
    have hC_pc : IsPathConnected C :=
      ((convex_closedBall (φ b) r2).isPathConnected
        (Metric.nonempty_closedBall.2 hr2_pos.le)).image'
        (φ.continuousOn_symm.mono fun v hv ↦ (hcb_sub hv).1)
    let f₀ : p ⁻¹' {b} := ⟨s₀, hs₀⟩
    have hmem_t : ∀ x ∈ C, (x, f₀) ∈ t.target := fun x hx ↦ by
      rw [t.target_eq]; exact ⟨hC_sub_base hx, trivial⟩
    let σ_loc : B → M := fun x ↦ t.invFun (x, f₀)
    have hσ_cont : ContinuousOn σ_loc C :=
      t.continuousOn_invFun.comp (continuousOn_id.prodMk continuousOn_const) hmem_t
    have hσ_proj : ∀ x ∈ C, p (σ_loc x) = x := fun x hx ↦
      t.proj_symm_apply' (hC_sub_base hx)
    let A : Set M := σ_loc '' C
    have hA_comp : IsCompact A := hC_comp.image_of_continuousOn hσ_cont
    have hA_pc : IsPathConnected A := hC_pc.image' hσ_cont
    have hσb_mem : σ_loc b ∈ A := ⟨b, hO_sub_C hbO, rfl⟩
    let γ : Path (σ_loc b) z₀ := PathConnectedSpace.somePath (σ_loc b) z₀
    let D : Set M := A ∪ range γ
    have hD_comp : IsCompact D := hA_comp.union (isCompact_range γ.continuous)
    have : PathConnectedSpace I :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩)
    have hD_pc : IsPathConnected D := by
      refine ⟨σ_loc b, Or.inl hσb_mem, ?_⟩
      rintro w (hwA | ⟨t, rfl⟩)
      · exact (hA_pc.joinedIn (σ_loc b) hσb_mem w hwA).mono Set.subset_union_left
      · exact ((isPathConnected_range γ.continuous).joinedIn (σ_loc b) ⟨0, γ.source⟩ (γ t)
          ⟨t, rfl⟩).mono Set.subset_union_right
    refine ⟨O, A, D, hO_open, hbO, hA_comp, hD_comp, hD_pc, Or.inr ⟨1, γ.target⟩,
      Set.subset_union_left, ?_⟩
    intro y hyO
    have hyC : p y ∈ C := hO_sub_C hyO
    obtain ⟨g, hg⟩ := (hG.apply_eq_iff_mem_orbit (e₁ := y) (e₂ := σ_loc (p y))).1
      (hσ_proj (p y) hyC).symm
    exact ⟨g, σ_loc (p y), ⟨p y, hyC, rfl⟩, hg⟩
  choose O A D hO_open hbO hA_comp hD_comp hD_pc hz₀D hAD hcover using hlocal
  obtain ⟨S, hS⟩ := hEc.elim_finite_subcover O hO_open fun b _ ↦ Set.mem_iUnion.2 ⟨b, hbO b⟩
  let Fset (b : B) : Set G := {g : G | ((g • ·) '' D b ∩ K₀).Nonempty}
  have hFfin : ∀ b : B, (Fset b).Finite := fun b ↦
    hprop.finite_disjoint_inter_image (hD_comp b) hK₀
  have hK'_sub : K' ⊆ ⋃ b ∈ S, ⋃ g ∈ (hFfin b).toFinset, (g • ·) '' A b := by
    intro y hyK'
    have hpy : p y ∈ Uᶜ := hK'_sub_E hyK'
    obtain ⟨b, hbS, hpyO⟩ := Set.mem_iUnion₂.1 (hS hpy)
    obtain ⟨g, a, haA, rfl⟩ := hcover b y hpyO
    have hgF : g ∈ Fset b := by
      by_contra hg_not
      have hdisj_g : (g • ·) '' D b ⊆ K₀ᶜ := fun w hw hwK ↦ hg_not ⟨w, hw, hwK⟩
      have hpc_g : IsPathConnected ((g • ·) '' D b) :=
        (hD_pc b).image (hG.continuous_const_smul g)
      have hgz₀_mem : g • z₀ ∈ (g • ·) '' D b := ⟨z₀, hz₀D b, rfl⟩
      have hga_mem : g • a ∈ (g • ·) '' D b := ⟨a, hAD b haA, rfl⟩
      have hjoin_a : JoinedIn K₀ᶜ (g • z₀) (g • a) :=
        (hpc_g.joinedIn (g • z₀) hgz₀_mem (g • a) hga_mem).mono hdisj_g
      have hgz₀_U : g • z₀ ∈ p ⁻¹' U := by
        change p (g • z₀) ∈ U
        have hp_eq : p (g • z₀) = p z₀ :=
          (hG.apply_eq_iff_mem_orbit (e₁ := g • z₀) (e₂ := z₀)).2 ⟨g, rfl⟩
        rw [hp_eq]
        exact hz₀
      have hjoin_z : JoinedIn K₀ᶜ z₀ (g • z₀) := hU_sub_V hgz₀_U
      exact hyK' (hjoin_z.trans hjoin_a)
    exact Set.mem_iUnion₂.2 ⟨b, hbS, Set.mem_iUnion₂.2
      ⟨g, (hFfin b).mem_toFinset.2 hgF, a, haA, rfl⟩⟩
  have hbig_comp : IsCompact (⋃ b ∈ S, ⋃ g ∈ (hFfin b).toFinset, (g • ·) '' A b) :=
    S.isCompact_biUnion fun b _ ↦ (hFfin b).toFinset.isCompact_biUnion fun g _ ↦
      (hA_comp b).image (hG.continuous_const_smul g)
  refine ⟨K', hbig_comp.of_isClosed_subset hV_open.isClosed_compl hK'_sub, hK₀_sub, ?_⟩
  intro u hu v hv
  have huV : u ∈ V := not_not.1 hu
  have hvV : v ∈ V := not_not.1 hv
  exact huV.symm.trans hvV

/-- **One-endedness of $\widetilde{E}_{K, x_0}$**: every compact subset $K_0$ of
$\widetilde{E}_{K, x_0}$ is contained in a compact subset $K'$ whose complement lies in a single
path component of $\widetilde{E}_{K, x_0} \setminus K_0$. -/
private theorem exists_isCompact_compl_subset_pathComponent
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {K₀ : Set (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀)))}
    (hK₀ : IsCompact K₀) :
    ∃ K' : Set (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))),
      IsCompact K' ∧ K₀ ⊆ K' ∧ ∀ u ∈ K'ᶜ, ∀ v ∈ K'ᶜ, JoinedIn K₀ᶜ u v := by
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  let p := UniversalCover.subgroupQuotientProj x₀ (commutator (K.KnotGroup x₀))
  have hp : IsCoveringMap p := UniversalCover.isCoveringMap_subgroupQuotientProj x₀ _
  have : LocallyPathConnectedSpace
      (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) :=
    hp.isLocalHomeomorph.locallyPathConnectedSpace
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    TopologicalSpace.Opens.instChartedSpace
      ⟨(range K)ᶜ, SmoothCircleEmbedding.isOpen_compl_range K⟩
  let _ := infiniteCyclicDeckAction K x₀
  have hG := isQuotientCoveringMap_subgroupQuotientProj_commutator K x₀
  let hΦ_ex := SmoothCircleEmbedding.exists_isSolidTorusNeighborhood K
  let Φ := hΦ_ex.choose
  let hΦ := hΦ_ex.choose_spec
  obtain ⟨ε, hε0, hε1, hdisj⟩ := exists_radius_disjoint_puncturedTube hΦ (hK₀.image hp.continuous)
  exact exists_isCompact_compl_subset_pathComponent_of_isQuotientCoveringMap
    (G := Multiplicative ℤ) hG
    (UniversalCover.subgroupQuotientProj_surjective x₀ _)
    (isCompact_compl_puncturedTube hΦ hε0 hε1.le)
    (isPathConnected_preimage_puncturedTube K x₀ hε0 hε1)
    hK₀ (fun y hy hyK ↦ Set.disjoint_left.1 hdisj ⟨y, hyK, rfl⟩ hy)

/-- Abstract degree-1 injectivity of $H^1_c(E; R, M) \to H^1(E; R, M)$ for any noncompact
one-ended space $E$. -/
private theorem injective_compactSupportCohomologyToOrdinary_one_of_oneEnded
    {E : Type} [TopologicalSpace E] [NoncompactSpace E]
    (h1end : ∀ K₀ : Set E, IsCompact K₀ →
      ∃ K' : Set E, IsCompact K' ∧ K₀ ⊆ K' ∧ ∀ u ∈ K'ᶜ, ∀ v ∈ K'ᶜ, JoinedIn K₀ᶜ u v)
    (R M : ModuleCat.{0} ℤ) :
    Function.Injective (compactSupportCohomologyToOrdinary (TopCat.of E) R M 1) := by
  let X : TopCat.{0} := TopCat.of E
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨K₀, _, a, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq (R := R) (k := ℤ) (M := M)
    (X := X) x ⊥
  let P₀ : TopPair.{0} := TopPair.ofSubset (X := X) (K₀ : Set X)ᶜ
  have hπa : P₀.singularCohomologyπ R ℤ M 1 a = 0 := by
    have h1 := ConcreteCategory.congr_hom (compactSupportCohomologyι_comp_toOrdinary X R M 1 K₀) a
    rw [ConcreteCategory.comp_apply, hx] at h1
    exact h1.symm
  have hex := P₀.singularCohomology_exact_relative R ℤ M 0 1 rfl
  obtain ⟨β, hβ⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex a hπa
  obtain ⟨K'set, hK'comp, hK₀K', hjoin⟩ := h1end K₀ K₀.2
  let K' : TopologicalSpace.Compacts X := ⟨K'set, hK'comp⟩
  have hle : K₀ ≤ K' := hK₀K'
  have hne : (K' : Set E)ᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have : CompactSpace E := isCompact_univ_iff.1 (hemp ▸ hK'comp)
    exact (not_compactSpace_iff.2 ‹NoncompactSpace E›) this
  obtain ⟨y₀, hy₀⟩ := hne
  let P' : TopPair.{0} := TopPair.ofSubset (X := X) (K' : Set X)ᶜ
  let f : P' ⟶ P₀ := TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hle)
  have hy₀_K₀ : y₀ ∈ (K₀ : Set X)ᶜ := fun h ↦ hy₀ (hK₀K' h)
  let c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).obj P'.fst ⟶ M :=
    P'.fst.singularHomology₀ε R ≫
      (singularHomology₀Section R (⟨y₀, hy₀_K₀⟩ : P₀.snd) ≫ P₀.snd.singularKronecker ℤ 0 β)
  obtain ⟨w, hw⟩ := (P'.fst.singularKronecker_bijective_zero (R := R) (M := M) ℤ).2 c
  have hres_β : TopCat.singularCohomologyMap (TopPair.Hom.snd f) 0 β =
      TopCat.singularCohomologyMap P'.map 0 w := by
    apply (P'.snd.singularKronecker_bijective_zero (R := R) (M := M) ℤ).1
    rw [TopCat.singularKronecker_naturality, TopCat.singularKronecker_naturality, hw]
    exact singularHomology₀_hom_ext (C := ModuleCat.{0} ℤ) (X := P'.snd) R fun y ↦ by
      rw [singularHomology₀Section_naturality_assoc, singularHomology₀Section_naturality_assoc]
      dsimp only [c]
      rw [singularHomology₀Section_singularHomology₀ε_assoc]
      have hfy : ((TopPair.Hom.snd f) y).1 = y.1 :=
        TopPair.ofSubsetMap_snd_apply (𝟙 X) (TopCat.mapsTo_id_compl_compacts hle) y
      have hj : Joined ((TopPair.Hom.snd f) y) (⟨y₀, hy₀_K₀⟩ : P₀.snd) :=
        (joinedIn_iff_joined ((TopPair.Hom.snd f) y).2 hy₀_K₀).1
          (hfy.symm ▸ hjoin y.1 y.2 y₀ hy₀)
      rw [singularHomology₀Section_eq_of_joined R hj]
  have hmap0 : (TopPair.singularCohomologyMap f 1) a = 0 := by
    have hnat := ConcreteCategory.congr_hom
      (TopPair.singularCohomologyδ_naturality (R := R) (k := ℤ) (M := M) f 0 1 rfl) β
    have hcomp0 := ConcreteCategory.congr_hom
      (P'.singularCohomologyMap_comp_singularCohomologyδ R ℤ M 0 1 rfl) w
    simp only [ConcreteCategory.comp_apply, ModuleCat.hom_zero] at hnat hcomp0
    rw [← hβ]
    exact hnat.trans (by rw [hres_β]; exact hcomp0)
  rw [TopCat.compactSupportCohomologyι_eq_zero_iff]
  exact ⟨K', hle, hmap0⟩

/-- **Injectivity of $H^1_c(\widetilde{E}_{K, x_0}; R, M) \to H^1(\widetilde{E}_{K, x_0}; R, M)$**:
because $\widetilde{E}_{K, x_0}$ is one-ended and noncompact, the comparison map from compactly
supported cohomology to ordinary cohomology is injective in degree $1$. -/
theorem injective_compactSupportCohomologyToOrdinary_one
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (R M : ModuleCat.{0} ℤ) :
    Function.Injective (compactSupportCohomologyToOrdinary
      (TopCat.of (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀)))) R M 1) := by
  have := noncompactSpace_infiniteCyclicCover K x₀
  exact injective_compactSupportCohomologyToOrdinary_one_of_oneEnded
    (fun _ hK₀ ↦ exists_isCompact_compl_subset_pathComponent K x₀ hK₀) R M

end OneEnded

/-! ### Section 4: Infinite Cyclic Cover Short Exact Sequence and Orbit Vanishing -/

section CyclicCoverSequence

/-- Support-width vanishing lemma: for an abelian group $A$ with an automorphism
$T \colon A \simeq^+ A$ such that $1 - T$ is surjective, any homomorphism
$\varphi \colon A \to^+ \mathbb{Z}$ whose evaluation along every $T$-orbit has finite support
must vanish identically. -/
theorem eq_zero_of_finite_support_orbit {A : Type*} [AddCommGroup A]
    (T : A ≃+ A) (hsurj : Function.Surjective (fun a ↦ a - T a))
    (φ : A →+ ℤ) (hfin : ∀ a : A, {n : ℤ | φ ((T.toEquiv ^ n) a) ≠ 0}.Finite) :
    φ = 0 := by
  classical
  by_contra hne
  have hex : ∃ a : A, {n : ℤ | φ ((T.toEquiv ^ n) a) ≠ 0}.Nonempty := by
    have ⟨a, ha⟩ : ∃ a : A, φ a ≠ 0 := by
      by_contra h; push Not at h; exact hne (AddMonoidHom.ext h)
    exact ⟨a, 0, by simpa using ha⟩
  let S (a : A) : Set ℤ := {n : ℤ | φ ((T.toEquiv ^ n) a) ≠ 0}
  have hS_fin (a : A) : (S a).Finite := hfin a
  have hpow_add : ∀ (k : ℤ) (x y : A),
      (T.toEquiv ^ k) (x - y) = (T.toEquiv ^ k) x - (T.toEquiv ^ k) y := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change (T.toEquiv ^ (m : ℤ)) (T (x - y)) = _; rw [map_sub, ih]; rfl
    | pred m ih =>
      intro x y
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply]
      change (T.toEquiv ^ (-m : ℤ)) (T.symm (x - y)) = _; rw [map_sub, ih]; rfl
  have hex_width : ∃ w : ℕ, ∃ a : A, ∃ ha : (S a).Nonempty,
      ((hS_fin a).toFinset.max' ((Set.Finite.toFinset_nonempty _).2 ha) -
        (hS_fin a).toFinset.min' ((Set.Finite.toFinset_nonempty _).2 ha)).toNat = w := by
    obtain ⟨a, ha⟩ := hex; exact ⟨_, a, ha, rfl⟩
  let w0 : ℕ := Nat.find hex_width
  obtain ⟨a, ha_ne, hw0⟩ := Nat.find_spec hex_width
  obtain ⟨b, hb⟩ := hsurj a
  have hstep : ∀ k : ℤ, φ ((T.toEquiv ^ k) a) =
      φ ((T.toEquiv ^ k) b) - φ ((T.toEquiv ^ (k + 1)) b) := fun k ↦ by
    rw [← hb, hpow_add, map_sub]
    have h1 : (T.toEquiv ^ k) (T b) = (T.toEquiv ^ (k + 1)) b := by
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]; rfl
    rw [h1]
  have hb_ne : (S b).Nonempty := by
    obtain ⟨n, hn⟩ := ha_ne
    by_contra hbe; rw [Set.not_nonempty_iff_eq_empty] at hbe
    have h0 : ∀ m : ℤ, φ ((T.toEquiv ^ m) b) = 0 := fun m ↦ by
      by_contra hnz; have : m ∈ S b := hnz; rw [hbe] at this; exact this
    exact hn (by rw [hstep n, h0 n, h0 (n + 1), sub_self])
  let Fb := (hS_fin b).toFinset; let Fa := (hS_fin a).toFinset
  have hFb_ne : Fb.Nonempty := (Set.Finite.toFinset_nonempty _).2 hb_ne
  have hFa_ne : Fa.Nonempty := (Set.Finite.toFinset_nonempty _).2 ha_ne
  let M : ℤ := Fb.max' hFb_ne; let m : ℤ := Fb.min' hFb_ne
  have hM_mem : M ∈ S b := (Set.Finite.mem_toFinset _).1 (Finset.max'_mem Fb hFb_ne)
  have hm_mem : m ∈ S b := (Set.Finite.mem_toFinset _).1 (Finset.min'_mem Fb hFb_ne)
  have hm_le_M : m ≤ M := Finset.min'_le Fb M (Finset.max'_mem Fb hFb_ne)
  have hM_in_a : M ∈ Fa := by
    rw [Set.Finite.mem_toFinset]; change φ ((T.toEquiv ^ M) a) ≠ 0; rw [hstep M]
    have hM1 : φ ((T.toEquiv ^ (M + 1)) b) = 0 := by
      by_contra hnz
      have hle := Finset.le_max' Fb (M + 1) ((Set.Finite.mem_toFinset _).2 hnz); omega
    rw [hM1, sub_zero]; exact hM_mem
  have hm1_in_a : m - 1 ∈ Fa := by
    rw [Set.Finite.mem_toFinset]; change φ ((T.toEquiv ^ (m - 1)) a) ≠ 0
    rw [hstep (m - 1), sub_add_cancel]
    have hm1 : φ ((T.toEquiv ^ (m - 1)) b) = 0 := by
      by_contra hnz
      have hge := Finset.min'_le Fb (m - 1) ((Set.Finite.mem_toFinset _).2 hnz); omega
    rw [hm1, zero_sub]; exact neg_ne_zero.2 hm_mem
  have hM_le_max : M ≤ Fa.max' hFa_ne := Finset.le_max' Fa M hM_in_a
  have hmin_le_m1 : Fa.min' hFa_ne ≤ m - 1 := Finset.min'_le Fa (m - 1) hm1_in_a
  have hlt : (M - m).toNat < w0 := by
    dsimp only [w0, M, m, Fa, Fb] at hw0 hM_le_max hmin_le_m1 hm_le_M ⊢; rw [← hw0]; omega
  exact Nat.find_min hex_width hlt ⟨b, hb_ne, rfl⟩

/-- Any surjective $\mathbb{Z}$-linear endomorphism of $\mathbb{Z}$ is injective. -/
private theorem injective_of_surjective_int_linearMap (f : ℤ →ₗ[ℤ] ℤ)
    (hsurj : Function.Surjective f) : Function.Injective f := by
  obtain ⟨k, hk⟩ := hsurj 1
  have h1 : f 1 * k = 1 := by
    have h := map_smul f k (1 : ℤ); simp only [smul_eq_mul, mul_one] at h; rw [hk] at h; linarith
  have hf1 : f 1 ≠ 0 := fun h0 ↦ zero_ne_one (by rw [h0, zero_mul] at h1; exact h1)
  rw [injective_iff_map_eq_zero]; intro x hx
  have hfx : x * f 1 = 0 := by have h := map_smul f x (1 : ℤ); simpa [hx] using h.symm
  exact (mul_eq_zero.1 hfx).resolve_right hf1

/-- Abstract Milnor exact-sequence surjectivity: for any path-connected infinite cyclic covering
$p \colon E \to B$ whose base satisfies $H_1(B; R) \cong \mathbb{Z}$ (with $R \cong \mathbb{Z}$),
the endomorphism $1 - t_*$ on $H_1(E; R)$ induced by the generator $t$ of the deck action is
surjective. -/
private theorem surjective_id_sub_homologyMap_one_of_isQuotientCoveringMap
    {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [MulAction (Multiplicative ℤ) E]
    {p : E → B} [PathConnectedSpace E]
    (hG : IsQuotientCoveringMap p (Multiplicative ℤ))
    (R : ModuleCat.{0} ℤ) (eR : R ≃ₗ[ℤ] ℤ)
    (eB : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj (TopCat.of B)) ≃ₗ[ℤ] ℤ)
    (tHomeo : E ≃ₜ E) (ht : ∀ y : E, tHomeo y = Multiplicative.ofAdd (1 : ℤ) • y) :
    Function.Surjective (fun x :
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj (TopCat.of E) ↦
        x - ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
          (TopCat.ofHom (tHomeo : C(E, E))) x) := by
  let tHom : TopCat.of E ⟶ TopCat.of E := TopCat.ofHom (tHomeo : C(E, E))
  let pHom : TopCat.of E ⟶ TopCat.of B := TopCat.ofHom ⟨p, hG.isCoveringMap.continuous⟩
  let deckChainMap := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map tHom
  let coverChainMap := ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj R).map pHom
  have hcomp : deckChainMap ≫ coverChainMap = coverChainMap := by
    rw [← Functor.map_comp]; congr 1; ext y; change p (tHomeo y) = p y; rw [ht y]
    exact (hG.apply_eq_iff_mem_orbit (e₁ := Multiplicative.ofAdd (1 : ℤ) • y) (e₂ := y)).2
      ⟨Multiplicative.ofAdd 1, rfl⟩
  let S : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
    ShortComplex.mk (𝟙 _ - deckChainMap) coverChainMap (by simp [Preadditive.sub_comp, hcomp])
  have hc : IsColimit (CokernelCofork.ofπ (f := 𝟙 _ - deckChainMap) coverChainMap
      (by simp [Preadditive.sub_comp, hcomp])) := by
    refine SingleObj.isColimitCokernelCoforkOfIsColimit _
      (hG.isColimitMapCoconeSingularChainComplex R) ?_
    simp only [Functor.comp_map, TopCat.actionFunctor_map]
    exact congrArg _ (congrArg _ (ContinuousMap.ext fun y ↦ (ht y).symm))
  have hfree : ∀ (g : Multiplicative ℤ) (y : E), g • y = y → g = 1 := fun g y hgy ↦ by
    obtain ⟨U, hU, hdisj⟩ := hG.disjoint y
    exact hdisj g ⟨y, ⟨y, mem_of_mem_nhds hU, hgy⟩, mem_of_mem_nhds hU⟩
  let base : MulAction.orbitRel.Quotient (Multiplicative ℤ) E → E := fun q ↦ Quotient.out q
  have hbase_orbit : ∀ y : E, ∃ n : ℤ, Multiplicative.ofAdd n • base (Quotient.mk _ y) = y := by
    intro y
    obtain ⟨g, hg⟩ : MulAction.orbitRel (Multiplicative ℤ) E (Quotient.out (Quotient.mk _ y)) y :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) E) y))
    exact ⟨Multiplicative.toAdd g⁻¹, by rw [ofAdd_toAdd]; exact inv_smul_eq_iff.2 hg.symm⟩
  let height : E → ℤ := fun y ↦ (hbase_orbit y).choose
  have hheight_spec : ∀ y : E, Multiplicative.ofAdd (height y) • base (Quotient.mk _ y) = y :=
    fun y ↦ (hbase_orbit y).choose_spec
  have hheight_step : ∀ y : E, height (Multiplicative.ofAdd (1 : ℤ) • y) = height y + 1 := by
    intro y
    have hq : Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) E)
        (Multiplicative.ofAdd (1 : ℤ) • y) =
        Quotient.mk (MulAction.orbitRel (Multiplicative ℤ) E) y :=
      Quotient.sound ⟨Multiplicative.ofAdd 1, rfl⟩
    have h1 := hheight_spec (Multiplicative.ofAdd (1 : ℤ) • y); rw [hq] at h1
    have h2 : Multiplicative.ofAdd (height y + 1) • base (Quotient.mk _ y) =
        Multiplicative.ofAdd (1 : ℤ) • y := by
      rw [add_comm, ofAdd_add, mul_smul, hheight_spec y]
    have h3 : (Multiplicative.ofAdd (height (Multiplicative.ofAdd (1 : ℤ) • y)) *
        (Multiplicative.ofAdd (height y + 1))⁻¹) • (Multiplicative.ofAdd (1 : ℤ) • y) =
        Multiplicative.ofAdd (1 : ℤ) • y := by
      rw [mul_smul, inv_smul_eq_iff.2 h2.symm, h1]
    exact Multiplicative.ofAdd.injective (eq_of_mul_inv_eq_one (hfree _ _ h3))
  have hsplit : ∀ n : ℕ, IsSplitMono (𝟙 _ - deckChainMap.f n) := fun n ↦ by
    let X := TopCat.toSSet.obj (TopCat.of E)
    let x0 : SimplexCategory.toTop.{0}.obj (SimplexCategory.mk n) :=
      SimplexCategory.toTopInitialVertex _
    let deckPerm : Equiv.Perm (X.obj (Opposite.op (SimplexCategory.mk n))) :=
      ((TopCat.toSSet.mapIso (TopCat.isoOfHomeo tHomeo)).app
        (Opposite.op (SimplexCategory.mk n))).toEquiv
    refine TauCeti.isSplitMono_id_sub (X.isColimitChainComplexXCofan R n)
      (e := deckPerm) (h := fun s ↦ height (TauCeti.TopCat.simplexMap s x0))
      (fun s ↦ ?_) fun s ↦ ?_
    · dsimp only
      change height (TauCeti.TopCat.simplexMap
        ((TopCat.toSSet.map tHom).app (Opposite.op (SimplexCategory.mk n)) s) x0) = _
      rw [TauCeti.TopCat.simplexMap_app]
      change height (tHomeo (TauCeti.TopCat.simplexMap s x0)) = _
      rw [ht]; exact hheight_step _
    · exact SSet.ι_chainComplexMap_f (x := s) ..
  have hS : S.ShortExact := by
    have hmono : Mono S.f := HomologicalComplex.mono_of_mono_f _ fun n ↦ by
      have := hsplit n; simpa [S] using (inferInstance : Mono (𝟙 _ - deckChainMap.f n))
    exact .mk' (ShortComplex.exact_of_g_is_cokernel _ hc) hmono (epi_of_isColimit_cofork hc)
  have h0_zero : HomologicalComplex.homologyMap S.f 0 = 0 := by
    change HomologicalComplex.homologyMap (𝟙 _ - deckChainMap) 0 = 0
    have ht0 : HomologicalComplex.homologyMap deckChainMap 0 = 𝟙 _ :=
      TauCeti.singularHomology₀_map_eq_id_of_pathConnectedSpace R tHom
    rw [HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_id, ht0, sub_self]
  have hepi_δ : Epi (hS.δ 1 0 (by simp)) :=
    (hS.homology_exact₁ 1 0 (by simp)).epi_f h0_zero
  have hsurj_δ : Function.Surjective (hS.δ 1 0 (by simp)) :=
    (ModuleCat.epi_iff_surjective _).1 hepi_δ
  let eE0 : S.X₁.homology 0 ≃ₗ[ℤ] ℤ :=
    ((asIso ((TopCat.of E).singularHomology₀ε R)).toLinearEquiv).trans eR
  let δlin : ℤ →ₗ[ℤ] ℤ :=
    (eE0.toLinearMap.comp (hS.δ 1 0 (by simp)).hom).comp eB.symm.toLinearMap
  have hδ_inj : Function.Injective (hS.δ 1 0 (by simp)) := by
    have hlin_inj : Function.Injective δlin :=
      injective_of_surjective_int_linearMap δlin
        (eE0.surjective.comp (hsurj_δ.comp eB.symm.surjective))
    intro x y hxy
    let x' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj (TopCat.of B) := x
    let y' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj (TopCat.of B) := y
    apply eB.injective
    apply hlin_inj
    change eE0 ((hS.δ 1 0 (by simp)) (eB.symm (eB x'))) =
      eE0 ((hS.δ 1 0 (by simp)) (eB.symm (eB y')))
    rw [eB.symm_apply_apply, eB.symm_apply_apply]
    exact congrArg eE0 hxy
  have hp1_zero : HomologicalComplex.homologyMap S.g 1 = 0 := by
    ext x
    apply hδ_inj
    have hcomp0 := ConcreteCategory.congr_hom (hS.comp_δ 1 0 (by simp)) x
    rw [ConcreteCategory.comp_apply] at hcomp0
    exact hcomp0.trans (by simp)
  have hepi_1 : Epi (HomologicalComplex.homologyMap S.f 1) :=
    (hS.homology_exact₂ 1).epi_f hp1_zero
  have hsurj_1 : Function.Surjective (HomologicalComplex.homologyMap S.f 1) :=
    (ModuleCat.epi_iff_surjective _).1 hepi_1
  intro y
  obtain ⟨x, hx⟩ := hsurj_1 y
  refine ⟨x, ?_⟩
  have hsub : HomologicalComplex.homologyMap S.f 1 =
      𝟙 _ - HomologicalComplex.homologyMap deckChainMap 1 := by
    change HomologicalComplex.homologyMap (𝟙 _ - deckChainMap) 1 = _
    rw [HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_id]
  have hsub' : (HomologicalComplex.homologyMap S.f 1).hom x =
      (𝟙 _ - HomologicalComplex.homologyMap deckChainMap 1).hom x :=
    congrArg (fun f ↦ f.hom x) hsub
  rw [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_id, LinearMap.id_apply] at hsub'
  exact hsub'.symm.trans hx

/-- The canonical generator $t \colon \widetilde{E}_{K, x_0} \simeq_t \widetilde{E}_{K, x_0}$ of
the infinite cyclic deck transformation group. -/
def deckGeneratorHomeomorph
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀)) ≃ₜ
      UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀)) :=
  let _ := infiniteCyclicDeckAction K x₀
  let _ : ContinuousConstSMul (Multiplicative ℤ)
      (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))) :=
    ⟨fun g ↦ (isQuotientCoveringMap_subgroupQuotientProj_commutator K x₀).continuous_const_smul g⟩
  Homeomorph.smul (Multiplicative.ofAdd (1 : ℤ))

/-- **Surjectivity of $1 - t_*$ on $H_1(\widetilde{E}_{K, x_0}; R)$** (Milnor 1968, §1):
for any coefficient module $R \cong \mathbb{Z}$, the endomorphism $1 - t_*$ induced by the
deck generator $t$ on $H_1(\widetilde{E}_{K, x_0}; R)$ is surjective. -/
theorem surjective_id_sub_deckHomologyMap_one
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (R : ModuleCat.{0} ℤ) (eR : R ≃ₗ[ℤ] ℤ) :
    Function.Surjective (fun x :
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj
        (TopCat.of (UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀)))) ↦
        x - ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
          (TopCat.ofHom (deckGeneratorHomeomorph K x₀ : C(_, _))) x) := by
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  let _ := infiniteCyclicDeckAction K x₀
  have hG := isQuotientCoveringMap_subgroupQuotientProj_commutator K x₀
  let hΦ_ex := SmoothCircleEmbedding.exists_isSolidTorusNeighborhood K
  let hΦ := hΦ_ex.choose_spec
  let isoR : R ≅ ModuleCat.of ℤ ℤ := LinearEquiv.toModuleIso eR
  let eB_int : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) ≃ₗ[ℤ] ℤ :=
    hΦ.complementHomologyEquiv isZero_reducedSingularHomology_sphere3_one
      isZero_reducedSingularHomology_sphere3_two
  let eB : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj
      (TopCat.of ↥((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) ≃ₗ[ℤ] ℤ :=
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso isoR).app _).toLinearEquiv).trans eB_int
  exact surjective_id_sub_homologyMap_one_of_isQuotientCoveringMap hG R eR eB
    (deckGeneratorHomeomorph K x₀) (fun _ ↦ rfl)

end CyclicCoverSequence

/-! ### Section 5: Milnor's Higher Homology Vanishing Theorem -/

section MainTheorem

/-- **Milnor's Infinite Cyclic Covering Homology Vanishing** (J. Milnor, *Infinite cyclic
coverings*, in *Conference on the Topology of Manifolds*, Prindle, Weber & Schmidt, 1968,
pp. 115–133): for every smooth knot $K \colon S^1 \hookrightarrow S^3$, basepoint
$x_0 \in S^3 \setminus K(S^1)$, and degree $q \ge 2$, the integral singular homology
$H_q(\widetilde{E}_{K, x_0}; \mathbb{Z})$ vanishes. Proved unconditionally under standard Lean
axioms via noncompact manifold top-homology vanishing ($q \ge 3$) and Poincaré duality combined
with one-endedness, the universal coefficient theorem, and the Milnor exact sequence ($q = 2$). -/
theorem isZero_singularHomology_infiniteCyclicCover
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (x₀ : ((range K)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {q : ℕ} (hq : 2 ≤ q) :
    IsZero (((singularChains ℤ).obj
      (TopCat.of (UniversalCover.SubgroupQuotient x₀
        (commutator (K.KnotGroup x₀))))).homology q) := by
  have := SmoothCircleEmbedding.pathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.locallyPathConnectedSpace_compl_range K
  have := SmoothCircleEmbedding.semilocallySimplyConnectedSpace_compl_range K
  let M := UniversalCover.SubgroupQuotient x₀ (commutator (K.KnotGroup x₀))
  let X : TopCat.{0} := TopCat.of M
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M := chartedSpaceInfiniteCyclicCover K x₀
  have : NoncompactSpace M := noncompactSpace_infiniteCyclicCover K x₀
  rw [← TauCeti.singularHomologyFunctor_obj_obj]
  by_cases hq3 : 3 ≤ q
  · exact TauCeti.isZero_singularHomology_of_noncompactSpace (ModuleCat.of ℤ ℤ)
      (E := EuclideanSpace ℝ (Fin 3)) finrank_euclideanSpace_fin hq3
  · have hq2 : q = 2 := by omega
    subst hq2
    obtain ⟨o⟩ := nonempty_homologicalOrientation_infiniteCyclicCover K x₀
    let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let L : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
    let eD := dualityIso (E := EuclideanSpace ℝ (Fin 3)) finrank_euclideanSpace_fin o L 1 2 rfl
    refine IsZero.of_iso ?_ eD.symm
    rw [IsZero.iff_id_eq_zero]; apply ModuleCat.hom_ext; ext x; change x = 0
    apply injective_compactSupportCohomologyToOrdinary_one K x₀ R L; rw [map_zero]
    let eR : R ≃ₗ[ℤ] ℤ :=
      { toFun := ULift.down, invFun := ULift.up, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have : Module.Projective ℤ R := Module.Projective.of_equiv eR.symm
    have : Projective R := Projective.of_iso (LinearEquiv.toModuleIso eR).symm inferInstance
    have : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).obj X) :=
      Projective.of_iso (asIso (X.singularHomology₀ε R)).symm inferInstance
    have hbij : Function.Bijective (X.singularKronecker (R := R) (M := L) ℤ 1) := by
      have hlin : (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) =
          ModuleCat.instLinear := by
        cases (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ))
        cases (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ))
        congr; funext U V; exact Subsingleton.elim _ _
      have h0 := X.singularKronecker_bijective_succ_of_projective_homology
        (k := ℤ) (R := R) (M := L) 0
      rw [← hlin] at h0
      exact h0
    apply hbij.1
    rw [map_zero]
    let _ := infiniteCyclicDeckAction K x₀
    have hG := isQuotientCoveringMap_subgroupQuotientProj_commutator K x₀
    have hprop : ProperlyDiscontinuousSMul (Multiplicative ℤ) M :=
      properlyDiscontinuousSMul_of_isQuotientCoveringMap hG
    let _ : ContinuousConstSMul (Multiplicative ℤ) M := ⟨fun g ↦ hG.continuous_const_smul g⟩
    let tHomeo : M ≃ₜ M := deckGeneratorHomeomorph K x₀
    let tIso := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).mapIso
      (TopCat.isoOfHomeo (X := X) (Y := X) tHomeo)
    let T : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj X) ≃+
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj X) :=
      tIso.toLinearEquiv.toAddEquiv
    let smulMap (n : ℤ) : X ⟶ X :=
      TopCat.ofHom ⟨fun y : M ↦ Multiplicative.ofAdd n • y, hG.continuous_const_smul _⟩
    have hT_zpow : ∀ (n : ℤ) (γ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).obj X),
        (T.toEquiv ^ n) γ =
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map (smulMap n) γ := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        intro γ
        have hid : smulMap 0 = 𝟙 X := by ext y; simp [smulMap, ofAdd_zero]
        rw [zpow_zero, Equiv.Perm.one_apply, hid, CategoryTheory.Functor.map_id]; rfl
      | succ k ih =>
        intro γ
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
        have hstep : T γ = ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
            (smulMap 1) γ := by
          change ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map _ γ = _
          have heq : (TopCat.isoOfHomeo (X := X) (Y := X) tHomeo).hom = smulMap 1 := by ext y; rfl
          rw [heq]
        have hcomp : smulMap 1 ≫ smulMap (k : ℤ) = smulMap ((k : ℤ) + 1) := by
          ext y
          change Multiplicative.ofAdd (k : ℤ) • (Multiplicative.ofAdd (1 : ℤ) • y) =
            Multiplicative.ofAdd ((k : ℤ) + 1) • y
          rw [← mul_smul, ← ofAdd_add]
        change ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
          (smulMap (k : ℤ)) (T γ) = _
        rw [hstep, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, hcomp]
      | pred k ih =>
        intro γ
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih]
        have hinv : T.symm γ = ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
            (smulMap (-1)) γ := by
          change ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map _ γ = _
          have heq : (TopCat.isoOfHomeo (X := X) (Y := X) tHomeo).inv = smulMap (-1) := by
            ext y
            change (Multiplicative.ofAdd (1 : ℤ))⁻¹ • y = Multiplicative.ofAdd (-1 : ℤ) • y
            rw [ofAdd_neg]
          rw [heq]
        have hcomp : smulMap (-1) ≫ smulMap (-(k : ℤ)) = smulMap (-(k : ℤ) + -1) := by
          ext y
          change Multiplicative.ofAdd (-(k : ℤ)) • (Multiplicative.ofAdd (-1 : ℤ) • y) =
            Multiplicative.ofAdd (-(k : ℤ) + -1) • y
          rw [← mul_smul, ← ofAdd_add]
        change ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map
          (smulMap (-(k : ℤ))) (T.symm γ) = _
        rw [hinv, ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, hcomp]
    obtain ⟨K₀, _, a, rfl⟩ := TopCat.exists_compactSupportCohomologyι_eq
      (R := R) (k := ℤ) (M := L) (X := X) x ⊥
    let P₀ : TopPair.{0} := TopPair.ofSubset (X := X) (K₀ : Set X)ᶜ
    let φhom := X.singularKronecker ℤ 1
      (compactSupportCohomologyToOrdinary X R L 1 (X.compactSupportCohomologyι 1 K₀ a))
    have hφ_eq : φhom = P₀.singularHomologyπ R 1 ≫ P₀.singularKronecker ℤ 1 a := by
      have h1 := ConcreteCategory.congr_hom (compactSupportCohomologyι_comp_toOrdinary X R L 1 K₀) a
      rw [ConcreteCategory.comp_apply] at h1; dsimp only [φhom]; rw [h1]
      exact P₀.singularKronecker_singularCohomologyπ ℤ 1 a
    have hφ_zero : φhom.hom.toAddMonoidHom = 0 := by
      refine eq_zero_of_finite_support_orbit T
        (surjective_id_sub_deckHomologyMap_one K x₀ R eR) φhom.hom.toAddMonoidHom fun γ ↦ ?_
      obtain ⟨Kγ, hKγ, γ₀, hγ₀⟩ := TauCeti.exists_isCompact_singularHomologyMap_subtypeVal_eq R 1 γ
      have hfin_G : {g : Multiplicative ℤ | ((g • ·) '' Kγ ∩ (K₀ : Set M)).Nonempty}.Finite :=
        hprop.finite_disjoint_inter_image hKγ K₀.2
      have hfin_Z : {n : ℤ |
          ((Multiplicative.ofAdd n • ·) '' Kγ ∩ (K₀ : Set M)).Nonempty}.Finite :=
        hfin_G.preimage (Multiplicative.ofAdd.injective.injOn)
      refine hfin_Z.subset fun n hn ↦ ?_
      by_contra hdisj; apply hn
      have hsub : Set.MapsTo (fun y : M ↦ Multiplicative.ofAdd n • y) Kγ (K₀ : Set M)ᶜ :=
        fun y hy hyK₀ ↦ hdisj ⟨Multiplicative.ofAdd n • y, ⟨y, hy, rfl⟩, hyK₀⟩
      let g_sub : TopCat.of ↥Kγ ⟶ P₀.snd := TopCat.ofHom
        { toFun := fun y ↦ ⟨Multiplicative.ofAdd n • y.1, hsub y.2⟩
          continuous_toFun :=
            ((hG.continuous_const_smul _).comp continuous_subtype_val).subtype_mk _ }
      have hval : (T.toEquiv ^ n) γ =
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map P₀.map
            (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map g_sub γ₀) := by
        rw [hT_zpow, ← hγ₀, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
        have hEq : TopCat.ofHom (ContinuousMap.subtypeVal Kγ) ≫ smulMap n =
            (g_sub ≫ P₀.map : TopCat.of ↥Kγ ⟶ X) := by ext y; rfl
        rw [hEq]
        exact (ConcreteCategory.congr_hom
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map_comp g_sub P₀.map) γ₀).trans
          (ConcreteCategory.comp_apply _ _ γ₀)
      have hπ0 : P₀.singularHomologyπ R 1 ((T.toEquiv ^ n) γ) = 0 := by
        rw [hval]
        have h0 := ConcreteCategory.congr_hom (P₀.homologyMap_comp_singularHomologyπ R 1)
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R).map g_sub γ₀)
        exact (ConcreteCategory.comp_apply _ _ _).symm.trans h0
      have hφ_apply : φhom ((T.toEquiv ^ n) γ) =
          (P₀.singularKronecker ℤ 1 a) (P₀.singularHomologyπ R 1 ((T.toEquiv ^ n) γ)) :=
        (ConcreteCategory.congr_hom hφ_eq ((T.toEquiv ^ n) γ)).trans
          (ConcreteCategory.comp_apply (P₀.singularHomologyπ R 1)
            (P₀.singularKronecker ℤ 1 a) ((T.toEquiv ^ n) γ))
      change φhom ((T.toEquiv ^ n) γ) = 0
      rw [hφ_apply, hπ0, map_zero]
    ext γ
    exact DFunLike.congr_fun hφ_zero γ

end MainTheorem

end PaperLib.KnotTheory.Alexander.KnotComplement.InfiniteCyclicCover
