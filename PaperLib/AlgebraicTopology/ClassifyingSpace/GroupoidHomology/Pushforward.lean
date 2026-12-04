module

public import PaperLib.Topology.CategoryTheory.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.ContinuousMap.CocompactMap
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Topology.LocallyConstant.Basic

import PaperLib.AlgebraicTopology.SimplicialSpace.Segal
import TauCeti.Data.Set.Prod
import TauCeti.Topology.Constructions.Basic
import TauCeti.Topology.IsLocalHomeomorph

/-!
# Compactly Supported Fiber-Sum Pushforward and Étale Nerve Local Homeomorphisms

Foundations of covariant fiber-sum pushforwards on compactly supported discrete-valued functions
and local-homeomorphism permanence on topological nerves of étale categories:

1. **Pullback local-homeomorphism permanence**: `PaperLib.IsLocalHomeomorph.pullback_fst` and
   `PaperLib.IsLocalHomeomorph.pullback_map_snd` show that fiber-product projections and
   base-changed maps along local homeomorphisms remain local homeomorphisms without separation
   hypotheses.
2. **Discrete-target compactly supported functions and pushforward**: for a discrete topological
   additive commutative monoid `M`, every `f : C_c(Y, M)` is locally constant with closed compact
   support (`PaperLib.CompactlySupportedContinuousMap.isLocallyConstant`, `tsupport_eq_support`,
   `isCompact_support`, `locallyConstantEquiv`). For any local homeomorphism `p : Y → Z` between
   Hausdorff spaces, `PaperLib.CompactlySupportedContinuousMap.pushforward hp f : C_c(Z, M)` and
   `PaperLib.CompactlySupportedContinuousMap.pushforwardHom hp : C_c(Y, M) →+ C_c(Z, M)` sum
   over fibers without local compactness assumptions on `Y` or `Z`, satisfying `pushforward_id`,
   `pushforward_comp`, `pushforward_homeomorph`, and linearity laws.
3. **Hausdorffness and local homeomorphisms of étale topological nerves**:
   `PaperLib.CategoryTheory.ComposableArrows.instT2Space` transfers `T2Space` from
   `Quiver.Total C` to every simplex space `ComposableArrows C n` of `TauCeti.topologicalNerve C`.
   For any étale topological category `C`, every vertex evaluation `F ↦ F.obj k` and every
   simplicial operator `(TauCeti.topologicalNerve C).map f.op` (including all faces `δ i` and
   degeneracies `σ i`, the latter being open embeddings) is a local homeomorphism.
4. **Nontrivial witnesses**: explicit positive and sharpness witnesses for `pullback_map_snd`,
   `pushforwardHom`, the étale `ℤˣ`-action groupoid on `ℝ`, and the non-étale pair groupoid
   `Codiscrete ℝ`.

## Main declarations

- `PaperLib.IsLocalHomeomorph.pullback_fst`, `PaperLib.IsLocalHomeomorph.pullback_map_snd`.
- `PaperLib.CompactlySupportedContinuousMap.isLocallyConstant`,
  `PaperLib.CompactlySupportedContinuousMap.tsupport_eq_support`,
  `PaperLib.CompactlySupportedContinuousMap.isCompact_support`,
  `PaperLib.CompactlySupportedContinuousMap.locallyConstantEquiv`,
  `PaperLib.CompactlySupportedContinuousMap.pushforward`,
  `PaperLib.CompactlySupportedContinuousMap.pushforward_id`,
  `PaperLib.CompactlySupportedContinuousMap.pushforward_comp`,
  `PaperLib.CompactlySupportedContinuousMap.pushforwardHom`.
- `PaperLib.CategoryTheory.ComposableArrows.instT2Space`,
  `PaperLib.CategoryTheory.ComposableArrows.isLocalHomeomorph_obj`,
  `PaperLib.CategoryTheory.SimplicialObject.instT2SpaceTopologicalNerve`,
  `PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_map`,
  `PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_δ`,
  `PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_σ`,
  `PaperLib.CategoryTheory.SimplicialObject.isOpenEmbedding_topologicalNerve_σ`.
- `PaperLib.AlgebraicTopology.exists_pullback_map_snd_not_injective`,
  `PaperLib.AlgebraicTopology.exists_nontrivial_pushforwardHom_Icc`,
  `PaperLib.AlgebraicTopology.exists_nontrivial_etale_actionGroupoid_nerve`,
  `PaperLib.AlgebraicTopology.not_isLocalHomeomorph_topologicalNerve_codiscrete_real_δ_zero`.

## References

- M. Crainic and I. Moerdijk, *A homology theory for étale groupoids*, Journal für die reine und
  angewandte Mathematik (2000), doi:10.1515/crll.2000.029.
- H. Matui, *Homology and topological full groups of étale groupoids on totally disconnected
  spaces*, Proceedings of the London Mathematical Society (2012), doi:10.1112/plms/pdr029.
- S. Mac Lane and I. Moerdijk, *Sheaves in geometry and logic: A first introduction to topos
  theory*, Springer, 1992, doi:10.1007/978-1-4612-0927-0.
- G. E. Bredon, *Sheaf Theory*, Springer, 1997, doi:10.1007/978-1-4612-0647-7.
- P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, 2009,
  doi:10.1007/978-3-0346-0189-4.
-/

public section

open CategoryTheory Set Topology

universe v u

namespace PaperLib.IsLocalHomeomorph

/-- Swapping the two factors of a topological fiber product `f.Pullback g ≃ₜ g.Pullback f`. -/
private def pullbackSwapHomeomorph {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (f : X → Y) (g : Z → Y) : f.Pullback g ≃ₜ g.Pullback f where
  toFun p := ⟨(p.snd, p.fst), p.2.symm⟩
  invFun q := ⟨(q.snd, q.fst), q.2.symm⟩
  left_inv _ := Function.Pullback.ext rfl rfl
  right_inv _ := Function.Pullback.ext rfl rfl
  continuous_toFun :=
    (Function.Pullback.continuous_snd.prodMk Function.Pullback.continuous_fst).subtype_mk _
  continuous_invFun :=
    (Function.Pullback.continuous_snd.prodMk Function.Pullback.continuous_fst).subtype_mk _

/-- Base-changing a local homeomorphism `g : Z → Y` along a continuous map `f : X → Y` makes the
first projection `f.Pullback g → X` a local homeomorphism. -/
theorem pullback_fst {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : Z → Y} (hf : Continuous f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Function.Pullback.fst : f.Pullback g → X) :=
  (hg.pullback_snd hf).comp (pullbackSwapHomeomorph f g).isLocalHomeomorph

/-- A local homeomorphism `k : Z' → Z` satisfying `g ∘ k = h` induces a local homeomorphism
`f.Pullback h → f.Pullback g` on fiber products over `f : X → Y`, acting as the identity on the
first factor and as `k` on the second. -/
theorem pullback_map_snd {X Y Z Z' : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace Z'] {f : X → Y} {g : Z → Y} {h : Z' → Y} {k : Z' → Z}
    (hk : IsLocalHomeomorph k) (hcomp : ∀ z', g (k z') = h z') :
    IsLocalHomeomorph (fun p : f.Pullback h ↦
      (⟨(p.fst, k p.snd), (p.2 : f p.fst = h p.snd).trans (hcomp p.snd).symm⟩ : f.Pullback g)) := by
  classical
  intro p₀
  obtain ⟨e, hp₀e, rfl⟩ := hk p₀.snd
  let inv (q : f.Pullback g) : f.Pullback h :=
    if hq : q.snd ∈ e.target then
      ⟨(q.fst, e.symm q.snd),
        (q.2 : f q.fst = g q.snd).trans
          ((congrArg g (e.right_inv hq)).symm.trans (hcomp (e.symm q.snd)))⟩
    else p₀
  have hinv_eq (q : f.Pullback g) (hq : q.snd ∈ e.target) :
      inv q =
        ⟨(q.fst, e.symm q.snd),
          (q.2 : f q.fst = g q.snd).trans
            ((congrArg g (e.right_inv hq)).symm.trans (hcomp (e.symm q.snd)))⟩ :=
    dite_eq_left hq
  let E : OpenPartialHomeomorph (f.Pullback h) (f.Pullback g) :=
    { toFun := fun p ↦ ⟨(p.fst, e p.snd), (p.2 : f p.fst = h p.snd).trans (hcomp p.snd).symm⟩
      invFun := inv
      source := Function.Pullback.snd ⁻¹' e.source
      target := Function.Pullback.snd ⁻¹' e.target
      map_source' := fun _ hp ↦ e.map_source' hp
      map_target' := fun q hq ↦ by
        change (inv q).snd ∈ e.source
        rw [hinv_eq q hq]
        exact e.map_target' hq
      left_inv' := fun p hp ↦ by
        let q : f.Pullback g :=
          ⟨(p.fst, e p.snd), (p.2 : f p.fst = h p.snd).trans (hcomp p.snd).symm⟩
        change inv q = p
        rw [hinv_eq q (e.map_source hp)]
        exact Function.Pullback.ext rfl (e.left_inv hp)
      right_inv' := fun q hq ↦ by
        change (⟨((inv q).fst, e (inv q).snd), _⟩ : f.Pullback g) = q
        rw [hinv_eq q hq]
        exact Function.Pullback.ext rfl (e.right_inv hq)
      open_source := e.open_source.preimage Function.Pullback.continuous_snd
      open_target := e.open_target.preimage Function.Pullback.continuous_snd
      continuousOn_toFun :=
        (IsEmbedding.subtypeVal.isInducing.continuousOn_iff).mpr <|
          Function.Pullback.continuous_fst.continuousOn.prodMk
            (e.continuousOn.comp Function.Pullback.continuous_snd.continuousOn
              (mapsTo_preimage _ _))
      continuousOn_invFun := by
        rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
        refine ContinuousOn.congr
          (Function.Pullback.continuous_fst.continuousOn.prodMk
            (e.continuousOn_symm.comp Function.Pullback.continuous_snd.continuousOn
              (mapsTo_preimage _ _))) ?_
        intro q hq
        change (inv q).1 = (q.fst, e.symm q.snd)
        rw [hinv_eq q hq] }
  exact ⟨E, hp₀e, rfl⟩

end PaperLib.IsLocalHomeomorph

namespace PaperLib.CompactlySupportedContinuousMap

open scoped CompactlySupported

section DiscreteTarget

variable {Y M : Type*} [TopologicalSpace Y] [Zero M] [TopologicalSpace M] [DiscreteTopology M]

/-- Every compactly supported continuous map into a discrete space is locally constant. -/
theorem isLocallyConstant (f : C_c(Y, M)) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_continuous (f : Y → M)).mpr f.continuous

/-- The support `{y | f y ≠ 0}` of a continuous map into a discrete space is closed. -/
theorem isClosed_support (f : C_c(Y, M)) : IsClosed (Function.support f) :=
  (isClosed_discrete ({(0 : M)}ᶜ)).preimage f.continuous

/-- For a discrete codomain, the topological support `tsupport f` coincides with
`Function.support f`. -/
theorem tsupport_eq_support (f : C_c(Y, M)) : tsupport f = Function.support f :=
  (isClosed_support f).closure_eq

/-- A compactly supported continuous map into a discrete space has compact `Function.support f`. -/
theorem isCompact_support (f : C_c(Y, M)) : IsCompact (Function.support f) :=
  tsupport_eq_support f ▸ f.hasCompactSupport

variable (Y M)

/-- Compactly supported continuous maps into a discrete space `M` are canonically equivalent to
locally constant maps with compact support. -/
def locallyConstantEquiv :
    C_c(Y, M) ≃ {f : Y → M // IsLocallyConstant f ∧ IsCompact (Function.support f)} where
  toFun f := ⟨f, isLocallyConstant f, isCompact_support f⟩
  invFun g :=
    ⟨⟨g.1, g.2.1.continuous⟩, by
      have hcl : IsClosed (Function.support g.1) :=
        (isClosed_discrete ({(0 : M)}ᶜ)).preimage g.2.1.continuous
      simpa only [HasCompactSupport, tsupport, hcl.closure_eq] using g.2.2⟩
  left_inv _ := DFunLike.ext _ _ fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- Definitional unfolding of `PaperLib.CompactlySupportedContinuousMap.locallyConstantEquiv`. -/
theorem locallyConstantEquiv_def :
    locallyConstantEquiv Y M =
      { toFun := fun f ↦ ⟨f, isLocallyConstant f, isCompact_support f⟩
        invFun := fun g ↦
          ⟨⟨g.1, g.2.1.continuous⟩, by
            have hcl : IsClosed (Function.support g.1) :=
              (isClosed_discrete ({(0 : M)}ᶜ)).preimage g.2.1.continuous
            simpa only [HasCompactSupport, tsupport, hcl.closure_eq] using g.2.2⟩
        left_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl
        right_inv := fun _ ↦ Subtype.ext rfl } := by
  rfl

/-- Evaluation of `PaperLib.CompactlySupportedContinuousMap.locallyConstantEquiv` extracts the
underlying function. -/
@[simp, grind =]
theorem locallyConstantEquiv_apply (f : C_c(Y, M)) :
    (locallyConstantEquiv Y M f).1 = f := by
  rfl

/-- Evaluation of the inverse of `PaperLib.CompactlySupportedContinuousMap.locallyConstantEquiv`
recovers the original function pointwise. -/
@[simp, grind =]
theorem locallyConstantEquiv_symm_apply
    (g : {f : Y → M // IsLocallyConstant f ∧ IsCompact (Function.support f)}) (y : Y) :
    ((locallyConstantEquiv Y M).symm g) y = g.1 y := by
  rfl

end DiscreteTarget

section Pushforward

/-- Along a local homeomorphism `p : Y → Z` into a Hausdorff space, the fiber intersection
`p ⁻¹' {z} ∩ Function.support f` is finite for every compactly supported continuous `f`. -/
private theorem finite_preimage_singleton_inter_support {Y Z M : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] [Zero M] [TopologicalSpace M] {p : Y → Z}
    (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) (z : Z) :
    (p ⁻¹' {z} ∩ Function.support f).Finite := by
  have hc : IsCompact (p ⁻¹' {z} ∩ tsupport f) :=
    f.hasCompactSupport.inter_left (isClosed_singleton.preimage hp.continuous)
  exact (hp.isLocallyInjective.finite_preimage_singleton_inter hc).subset
    (Set.inter_subset_inter_right _ (subset_tsupport f))

/-- For a local homeomorphism `p : Y → Z` between Hausdorff spaces and a discrete additive monoid
`M`, the fiber sum `z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y` of `f : C_c(Y, M)` is locally constant. -/
private theorem isLocallyConstant_finsum_fiber {Y Z M : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M]
    [DiscreteTopology M] {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) :
    IsLocallyConstant (fun z : Z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y) := by
  classical
  refine (IsLocallyConstant.iff_exists_open _).mpr fun z₀ ↦ ?_
  have hc : IsCompact (p ⁻¹' {z₀} ∩ tsupport f) :=
    f.hasCompactSupport.inter_left (isClosed_singleton.preimage hp.continuous)
  have hF : (p ⁻¹' {z₀} ∩ tsupport f).Finite :=
    hp.isLocallyInjective.finite_preimage_singleton_inter hc
  obtain ⟨O, hO, hdisj⟩ := hF.t2_separation
  let W (y : Y) : Set Y := O y ∩ (hp.localInverseAt y).target ∩ f ⁻¹' {f y}
  have hWo (y : Y) : IsOpen (W y) :=
    ((hO y).2.inter (hp.localInverseAt y).open_target).inter
      ((isOpen_discrete {f y}).preimage f.continuous)
  have hWy (y : Y) : y ∈ W y :=
    ⟨⟨(hO y).1, hp.self_mem_localInverseAt_target⟩, rfl⟩
  have hWinj (y : Y) : Set.InjOn p (W y) :=
    hp.injOn_localInverseAt_target.mono (Set.inter_subset_left.trans Set.inter_subset_right)
  let F : Finset Y := hF.toFinset
  let L : Set Y := tsupport f \ ⋃ y ∈ F, W y
  have hLc : IsCompact L :=
    f.hasCompactSupport.of_isClosed_subset
      ((isClosed_tsupport f).sdiff (isOpen_biUnion fun y _ ↦ hWo y)) Set.sdiff_subset
  have hpL_closed : IsClosed (p '' L) := (hLc.image hp.continuous).isClosed
  have hz₀_notMem : z₀ ∉ p '' L := by
    rintro ⟨y, ⟨hy_supp, hy_not⟩, hy_p⟩
    apply hy_not
    refine Set.mem_biUnion (hF.mem_toFinset.mpr ⟨hy_p, hy_supp⟩) (hWy y)
  let V : Set Z := (p '' L)ᶜ ∩ ⋂ y ∈ F, p '' W y
  have hVo : IsOpen V :=
    hpL_closed.isOpen_compl.inter (isOpen_biInter_finset fun y _ ↦ hp.isOpenMap _ (hWo y))
  have hz₀V : z₀ ∈ V := by
    refine ⟨hz₀_notMem, Set.mem_iInter₂.mpr fun y hy ↦ ⟨y, hWy y, ?_⟩⟩
    exact (hF.mem_toFinset.mp hy).1
  have hconst (z : Z) (hz : z ∈ V) :
      ∑ᶠ x ∈ p ⁻¹' {z}, f x = ∑ y ∈ F, f y := by
    have hloc (y : Y) (hy : y ∈ F) :
        hp.localInverseAt y z ∈ W y ∧ p (hp.localInverseAt y z) = z := by
      obtain ⟨y', hy'W, hy'p⟩ := Set.mem_iInter₂.mp hz.2 y hy
      have hy'T : y' ∈ (hp.localInverseAt y).target := hy'W.1.2
      have hzS : z ∈ (hp.localInverseAt y).source := by
        simpa only [← hy'p, hp.localInverseAt_symm] using (hp.localInverseAt y).map_target hy'T
      have hlinv : hp.localInverseAt y z = y' := by
        have h := (hp.localInverseAt y).right_inv hy'T
        rw [hp.localInverseAt_symm, hy'p] at h
        exact h
      refine ⟨hlinv ▸ hy'W, ?_⟩
      have h := (hp.localInverseAt y).left_inv hzS
      rwa [hp.localInverseAt_symm] at h
    let σ (y : Y) : Y := hp.localInverseAt y z
    have hσ_inj : Set.InjOn σ F := by
      intro y₁ hy₁ y₂ hy₂ heq
      by_contra hne
      have hdis := hdisj (hF.mem_toFinset.mp hy₁) (hF.mem_toFinset.mp hy₂) hne
      have hy₁O : σ y₁ ∈ O y₁ := (hloc y₁ hy₁).1.1.1
      have hy₂O : σ y₁ ∈ O y₂ := heq ▸ show σ y₂ ∈ O y₂ from (hloc y₂ hy₂).1.1.1
      exact Set.disjoint_left.mp hdis hy₁O hy₂O
    rw [finsum_mem_eq_sum_of_subset f (t := F.image σ), Finset.sum_image hσ_inj]
    · refine Finset.sum_congr rfl fun y hy ↦ (hloc y hy).1.2
    · rintro x ⟨hpx, hfx⟩
      have hxL : x ∉ L := fun hx ↦ hz.1 ⟨x, hx, hpx⟩
      have hxsupp : x ∈ tsupport f := subset_tsupport f hfx
      have hxU : x ∈ ⋃ y ∈ F, W y := by
        by_contra hnot
        exact hxL ⟨hxsupp, hnot⟩
      obtain ⟨y, hy, hxW⟩ := Set.mem_iUnion₂.mp hxU
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hy, ?_⟩)
      exact hWinj y (hloc y hy).1 hxW ((hloc y hy).2.trans hpx.symm)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (hloc y hy).2
  exact ⟨V, hVo, hz₀V, fun z hz ↦ (hconst z hz).trans (hconst z₀ hz₀V).symm⟩

/-- For a local homeomorphism `p : Y → Z` into a Hausdorff space `Z`, the fiber sum
`z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y` of `f : C_c(Y, M)` has compact support contained in
`p '' tsupport f`. -/
private theorem hasCompactSupport_finsum_fiber {Y Z M : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] {p : Y → Z}
    (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) :
    HasCompactSupport (fun z : Z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (f.hasCompactSupport.image hp.continuous) fun z hz ↦ ?_
  rw [Function.mem_support] at hz
  by_contra hz_not
  apply hz
  refine finsum_mem_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  by_contra hfy
  exact hz_not ⟨y, subset_tsupport f hfy, hy⟩

/-- Fiber-sum pushforward `C_c(Y, M) → C_c(Z, M)` along a local homeomorphism `p : Y → Z` between
Hausdorff spaces, valued in a discrete additive commutative monoid `M`. -/
noncomputable def pushforward {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) : C_c(Z, M) :=
  ⟨⟨fun z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y, (isLocallyConstant_finsum_fiber hp f).continuous⟩,
    hasCompactSupport_finsum_fiber hp f⟩

/-- Definitional unfolding of `PaperLib.CompactlySupportedContinuousMap.pushforward`. -/
theorem pushforward_def {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) :
    (pushforward hp f : Z → M) = fun z ↦ ∑ᶠ y ∈ p ⁻¹' {z}, f y := by
  rfl

/-- Pointwise evaluation of `PaperLib.CompactlySupportedContinuousMap.pushforward` as a fiber
sum. -/
@[simp, grind =]
theorem pushforward_apply {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) (z : Z) :
    pushforward hp f z = ∑ᶠ y ∈ p ⁻¹' {z}, f y := by
  rfl

/-- Proof irrelevance / extensionality for `PaperLib.CompactlySupportedContinuousMap.pushforward`
along pointwise equal local homeomorphisms. -/
theorem pushforward_congr {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p q : Y → Z} (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q)
    (h : ∀ y, p y = q y) (f : C_c(Y, M)) :
    pushforward hp f = pushforward hq f := by
  ext z
  simp only [pushforward_apply, funext h]

/-- Pushing forward along the identity map fixes every compactly supported function. -/
@[simp]
theorem pushforward_id {Y M : Type*} [TopologicalSpace Y] [T2Space Y]
    [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    (hp : IsLocalHomeomorph (id : Y → Y)) (f : C_c(Y, M)) :
    pushforward hp f = f := by
  ext y
  simp only [pushforward_apply, Set.preimage_id, finsum_mem_singleton]

/-- Pushing forward along a composition of local homeomorphisms equals the iterated pushforward. -/
theorem pushforward_comp {Y Z W M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [T2Space Y] [T2Space Z] [T2Space W]
    [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} {q : Z → W} (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q)
    (f : C_c(Y, M)) :
    pushforward (hq.comp hp) f = pushforward hq (pushforward hp f) := by
  classical
  ext w
  rw [pushforward_apply, pushforward_apply]
  have hS : ((q ∘ p) ⁻¹' {w} ∩ Function.support f).Finite :=
    finite_preimage_singleton_inter_support (hq.comp hp) f w
  let S : Finset Y := hS.toFinset
  rw [finsum_mem_eq_sum f hS]
  have hT₁ : q ⁻¹' {w} ∩ Function.support (pushforward hp f) ⊆ ↑(S.image p) := by
    rintro z ⟨hzq, hzg⟩
    rw [Function.mem_support, pushforward_apply] at hzg
    obtain ⟨y, hyp, hfy⟩ := exists_ne_zero_of_finsum_mem_ne_zero hzg
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hS.mem_toFinset.mpr ⟨?_, hfy⟩, hyp⟩)
    change q (p y) = w
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hyp hzq
    rw [hyp, hzq]
  have hT₂ : (S.image p : Set Z) ⊆ q ⁻¹' {w} := by
    intro z hz
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact (hS.mem_toFinset.mp hyS).1
  rw [finsum_mem_eq_sum_of_subset _ hT₁ hT₂]
  have hfiber (z : Z) (hz : z ∈ S.image p) :
      pushforward hp f z = ∑ y ∈ S with p y = z, f y := by
    rw [pushforward_apply]
    refine finsum_mem_eq_sum_of_subset f ?_ ?_
    · rintro y ⟨hyp, hfy⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr ⟨?_, hfy⟩, hyp⟩)
      have hzw : q z = w := hT₂ (Finset.mem_coe.mpr hz)
      change q (p y) = w
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hyp
      rw [hyp, hzw]
    · intro y hy
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  rw [Finset.sum_congr rfl hfiber]
  exact (Finset.sum_fiberwise_of_maps_to (fun y hy ↦ Finset.mem_image_of_mem p hy) f).symm

/-- Pushing forward the zero function yields zero. -/
@[simp]
theorem pushforward_zero {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) :
    pushforward hp (0 : C_c(Y, M)) = 0 := by
  ext z
  have h0 (y : Y) : (0 : C_c(Y, M)) y = 0 := rfl
  have h0z : (0 : C_c(Z, M)) z = 0 := rfl
  simp only [pushforward_apply, h0, h0z, finsum_mem_zero]

/-- Pushing forward commutes with pointwise addition in `C_c(Y, M)`. -/
@[simp]
theorem pushforward_add {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f g : C_c(Y, M)) :
    pushforward hp (f + g) = pushforward hp f + pushforward hp g := by
  ext z
  have hadd (y : Y) : (f + g) y = f y + g y := rfl
  have haddz : (pushforward hp f + pushforward hp g) z =
      pushforward hp f z + pushforward hp g z := rfl
  simp only [pushforward_apply, hadd, haddz]
  exact finsum_mem_add_distrib'
    (finite_preimage_singleton_inter_support hp f z)
    (finite_preimage_singleton_inter_support hp g z)

/-- Pushing forward commutes with pointwise negation when `M` is a discrete abelian group. -/
@[simp]
theorem pushforward_neg {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) :
    pushforward hp (-f) = -pushforward hp f := by
  ext z
  have hneg (y : Y) : (-f) y = -f y := rfl
  have hnegz : (-pushforward hp f) z = -pushforward hp f z := rfl
  simp only [pushforward_apply, hneg, hnegz]
  exact ((AddEquiv.neg M).toAddMonoidHom.map_finsum_mem'
    (finite_preimage_singleton_inter_support hp f z)).symm

/-- Pushing forward commutes with pointwise subtraction when `M` is a discrete abelian group. -/
@[simp]
theorem pushforward_sub {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f g : C_c(Y, M)) :
    pushforward hp (f - g) = pushforward hp f - pushforward hp g := by
  rw [sub_eq_add_neg, pushforward_add, pushforward_neg, ← sub_eq_add_neg]

/-- Evaluating the pushforward along a homeomorphism `e : Y ≃ₜ Z` evaluates at `e.symm z`. -/
theorem pushforward_homeomorph_apply {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    (e : Y ≃ₜ Z) (f : C_c(Y, M)) (z : Z) :
    pushforward e.isLocalHomeomorph f z = f (e.symm z) := by
  have hpre : (e : Y → Z) ⁻¹' {z} = {e.symm z} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← e.eq_symm_apply]
  rw [pushforward_apply, hpre, finsum_mem_singleton]

/-- Pushing forward along a homeomorphism `e : Y ≃ₜ Z` equals precomposition by `e.symm`. -/
theorem pushforward_homeomorph {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    (e : Y ≃ₜ Z) (f : C_c(Y, M)) :
    pushforward e.isLocalHomeomorph f = f.comp e.symm.toCocompactMap := by
  ext z
  exact pushforward_homeomorph_apply e f z

/-- Bundled additive monoid homomorphism `C_c(Y, M) →+ C_c(Z, M)` induced by fiber-sum pushforward
along a local homeomorphism `p : Y → Z`. -/
noncomputable def pushforwardHom {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) : C_c(Y, M) →+ C_c(Z, M) where
  toFun := pushforward hp
  map_zero' := pushforward_zero hp
  map_add' := pushforward_add hp

/-- Definitional unfolding of `PaperLib.CompactlySupportedContinuousMap.pushforwardHom`. -/
theorem pushforwardHom_def {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) :
    pushforwardHom (M := M) hp =
      { toFun := pushforward hp
        map_zero' := pushforward_zero hp
        map_add' := pushforward_add hp } := by
  rfl

/-- Applying `PaperLib.CompactlySupportedContinuousMap.pushforwardHom` computes `pushforward`. -/
@[simp, grind =]
theorem pushforwardHom_apply {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} (hp : IsLocalHomeomorph p) (f : C_c(Y, M)) :
    pushforwardHom (M := M) hp f = pushforward hp f := by
  rfl

/-- Extensionality for `PaperLib.CompactlySupportedContinuousMap.pushforwardHom` under pointwise
equality of local homeomorphisms. -/
theorem pushforwardHom_congr {Y Z M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p q : Y → Z} (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q)
    (h : ∀ y, p y = q y) :
    pushforwardHom (M := M) hp = pushforwardHom (M := M) hq := by
  ext f z
  exact congrArg (fun g : C_c(Z, M) ↦ g z) (pushforward_congr hp hq h f)

/-- `PaperLib.CompactlySupportedContinuousMap.pushforwardHom` sends the identity map to the
identity homomorphism. -/
@[simp]
theorem pushforwardHom_id {Y M : Type*} [TopologicalSpace Y] [T2Space Y]
    [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    (hp : IsLocalHomeomorph (id : Y → Y)) :
    pushforwardHom (M := M) hp = AddMonoidHom.id C_c(Y, M) := by
  ext f y
  simp only [pushforwardHom_apply, pushforward_id, AddMonoidHom.id_apply]

/-- `PaperLib.CompactlySupportedContinuousMap.pushforwardHom` preserves composition of local
homeomorphisms. -/
theorem pushforwardHom_comp {Y Z W M : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [T2Space Y] [T2Space Z] [T2Space W]
    [AddCommMonoid M] [TopologicalSpace M] [DiscreteTopology M]
    {p : Y → Z} {q : Z → W} (hp : IsLocalHomeomorph p) (hq : IsLocalHomeomorph q) :
    pushforwardHom (M := M) (hq.comp hp) =
      (pushforwardHom (M := M) hq).comp (pushforwardHom (M := M) hp) := by
  ext f w
  simp only [pushforwardHom_apply, AddMonoidHom.comp_apply]
  rw [pushforward_comp hp hq f]

end Pushforward

end PaperLib.CompactlySupportedContinuousMap

section ComposableArrows

open CategoryTheory.ComposableArrows

namespace PaperLib.CategoryTheory.ComposableArrows

/-- If the total-arrow space `Quiver.Total C` is Hausdorff, then every simplex space
`ComposableArrows C n` of the topological nerve is Hausdorff. -/
scoped instance instT2Space {C : Type u} [Category.{v} C]
    [TopologicalSpace (Quiver.Total C)] [T2Space (Quiver.Total C)] (n : ℕ) :
    T2Space (ComposableArrows C n) where
  t2 F G hFG := by
    have hex : ∃ i j : Fin (n + 1), ∃ hij : i ≤ j,
        F.totalArrow i j hij ≠ G.totalArrow i j hij := by
      by_contra h
      push Not at h
      exact hFG (ext_of_totalArrow h)
    obtain ⟨i, j, hij, hne⟩ := hex
    obtain ⟨U, V, hUo, hVo, hFU, hGV, hUV⟩ := t2_separation hne
    have hc := continuous_totalArrow (C := C) (n := n) i j hij
    exact ⟨_, _, hUo.preimage hc, hVo.preimage hc, hFU, hGV, hUV.preimage _⟩

/-- In an étale topological category `C`, every vertex evaluation
`F ↦ F.obj k : ComposableArrows C n → C` is a local homeomorphism. -/
theorem isLocalHomeomorph_obj (C : Type u) [Category.{v} C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C] :
    ∀ (n : ℕ) (k : Fin (n + 1)),
      IsLocalHomeomorph (fun F : ComposableArrows C n ↦ F.obj k)
  | 0, k => by
    have heq : (fun F : ComposableArrows C 0 ↦ F.obj k) =
        ⇑(zeroHomeomorphOfIsTopologicalCategory C) := funext fun F ↦ by
      fin_cases k
      exact (zeroHomeomorphOfIsTopologicalCategory_apply F).symm
    rw [heq]
    exact (zeroHomeomorphOfIsTopologicalCategory C).isLocalHomeomorph
  | n + 1, k => by
    induction k using Fin.cases with
    | zero =>
      have hl : IsLocalHomeomorph
          (Function.Pullback.fst :
            (Quiver.Total.right : Quiver.Total C → C).Pullback
              (left : ComposableArrows C n → C) → Quiver.Total C) :=
        PaperLib.IsLocalHomeomorph.pullback_fst IsTopologicalCategory.continuous_target
          (isLocalHomeomorph_obj C n 0)
      have heq : (fun F : ComposableArrows C (n + 1) ↦ F.obj 0) =
          (Quiver.Total.left : Quiver.Total C → C) ∘
            Function.Pullback.fst ∘
            ⇑(precompHomeomorphOfIsTopologicalCategory C n) := by
        funext F
        simp only [Function.comp_apply, Function.Pullback.fst,
          precompHomeomorphOfIsTopologicalCategory_apply, totalArrow_left]
      rw [heq]
      exact IsEtaleCategory.isLocalHomeomorph_source.comp
        (hl.comp (precompHomeomorphOfIsTopologicalCategory C n).isLocalHomeomorph)
    | succ k =>
      have hr : IsLocalHomeomorph
          (Function.Pullback.snd :
            (Quiver.Total.right : Quiver.Total C → C).Pullback
              (left : ComposableArrows C n → C) → ComposableArrows C n) :=
        IsEtaleCategory.isLocalHomeomorph_target.pullback_snd
          (continuous_obj IsTopologicalCategory.continuous_source 0)
      have heq : (fun F : ComposableArrows C (n + 1) ↦ F.obj k.succ) =
          (fun G : ComposableArrows C n ↦ G.obj k) ∘
            Function.Pullback.snd ∘
            ⇑(precompHomeomorphOfIsTopologicalCategory C n) := by
        funext F
        simp only [Function.comp_apply, Function.Pullback.snd,
          precompHomeomorphOfIsTopologicalCategory_apply]
        rfl
      rw [heq]
      exact (isLocalHomeomorph_obj C n k).comp
        (hr.comp (precompHomeomorphOfIsTopologicalCategory C n).isLocalHomeomorph)

end PaperLib.CategoryTheory.ComposableArrows

end ComposableArrows

section SimplicialObject

open CategoryTheory.SimplicialObject

namespace PaperLib.CategoryTheory.SimplicialObject

/-- Every level `(TauCeti.topologicalNerve C).obj Δ` (in particular `(TauCeti.topologicalNerve C)
_⦋n⦌`) is Hausdorff whenever `Quiver.Total C` is Hausdorff. -/
scoped instance instT2SpaceTopologicalNerve {C : Type u} [Category.{v} C]
    [TopologicalSpace (Quiver.Total C)] [T2Space (Quiver.Total C)] (Δ : SimplexCategoryᵒᵖ) :
    T2Space ((TauCeti.topologicalNerve C).obj Δ) :=
  PaperLib.CategoryTheory.ComposableArrows.instT2Space Δ.unop.len

/-- In an étale topological category `C`, every simplicial operator
`(TauCeti.topologicalNerve C).map f.op` is a local homeomorphism. -/
theorem isLocalHomeomorph_topologicalNerve_map (C : Type u) [Category.{v} C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C]
    {m n : SimplexCategory} (f : m ⟶ n) :
    IsLocalHomeomorph ((TauCeti.topologicalNerve C).map f.op) := by
  have hg : IsLocalHomeomorph (fun G : ComposableArrows C m.len ↦ G.obj 0) :=
    ComposableArrows.isLocalHomeomorph_obj C m.len 0
  have hgf : IsLocalHomeomorph
      ((fun G : ComposableArrows C m.len ↦ G.obj 0) ∘
        ⇑((TauCeti.topologicalNerve C).map f.op)) :=
    ComposableArrows.isLocalHomeomorph_obj C n.len (f.toOrderHom 0)
  exact hgf.of_comp hg ((TauCeti.topologicalNerve C).map f.op).hom.continuous

/-- In an étale topological category `C`, every face map
`SimplicialObject.δ (TauCeti.topologicalNerve C) i` is a local homeomorphism. -/
theorem isLocalHomeomorph_topologicalNerve_δ (C : Type u) [Category.{v} C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C]
    {n : ℕ} (i : Fin (n + 2)) :
    IsLocalHomeomorph (δ (TauCeti.topologicalNerve C) i) :=
  isLocalHomeomorph_topologicalNerve_map C (SimplexCategory.δ i)

/-- In an étale topological category `C`, every degeneracy map
`SimplicialObject.σ (TauCeti.topologicalNerve C) i` is a local homeomorphism. -/
theorem isLocalHomeomorph_topologicalNerve_σ (C : Type u) [Category.{v} C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C]
    {n : ℕ} (i : Fin (n + 1)) :
    IsLocalHomeomorph (σ (TauCeti.topologicalNerve C) i) :=
  isLocalHomeomorph_topologicalNerve_map C (SimplexCategory.σ i)

/-- In an étale topological category `C`, every degeneracy map
`SimplicialObject.σ (TauCeti.topologicalNerve C) i` is an open embedding. -/
theorem isOpenEmbedding_topologicalNerve_σ (C : Type u) [Category.{v} C] [TopologicalSpace C]
    [TopologicalSpace (Quiver.Total C)] [IsTopologicalCategory C] [IsEtaleCategory C]
    {n : ℕ} (i : Fin (n + 1)) :
    Topology.IsOpenEmbedding (σ (TauCeti.topologicalNerve C) i) := by
  refine (isLocalHomeomorph_topologicalNerve_σ C i).isOpenEmbedding_of_injective fun F G hFG ↦ ?_
  have hret := ConcreteCategory.congr_hom
    (δ_comp_σ_self (TauCeti.topologicalNerve C) (i := i)) F
  have hret' := ConcreteCategory.congr_hom
    (δ_comp_σ_self (TauCeti.topologicalNerve C) (i := i)) G
  simp only [TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.hom_id,
    ContinuousMap.id_apply] at hret hret'
  rw [← hret, hFG, hret']

end PaperLib.CategoryTheory.SimplicialObject

end SimplicialObject

namespace PaperLib.AlgebraicTopology

section Witnesses

open PaperLib.CategoryTheory.SimplicialObject
open scoped CompactlySupported Simplicial PaperLib.CategoryTheory.ComposableArrows
  PaperLib.CategoryTheory.SimplicialObject

/-- The projection `Fin 2 × Z → Z` from a two-sheeted product is a local homeomorphism for any
topological space `Z`. -/
private theorem isLocalHomeomorph_snd_fin_two (Z : Type*) [TopologicalSpace Z] :
    IsLocalHomeomorph (Prod.snd : Fin 2 × Z → Z) := by
  intro p₀
  let E : OpenPartialHomeomorph (Fin 2 × Z) Z :=
    { toFun := Prod.snd
      invFun := fun z ↦ (p₀.1, z)
      source := {p₀.1} ×ˢ Set.univ
      target := Set.univ
      map_source' := fun _ _ ↦ Set.mem_univ _
      map_target' := fun _ _ ↦ ⟨rfl, Set.mem_univ _⟩
      left_inv' := fun p hp ↦ Prod.ext hp.1.symm rfl
      right_inv' := fun _ _ ↦ rfl
      open_source := (isOpen_discrete {p₀.1}).prod isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := continuous_snd.continuousOn
      continuousOn_invFun := (continuous_const.prodMk continuous_id).continuousOn }
  exact ⟨E, ⟨rfl, Set.mem_univ _⟩, rfl⟩

/-- Nontrivial non-injective witness for `PaperLib.IsLocalHomeomorph.pullback_map_snd`: pulling
back `x ↦ x ^ 2` along the two-sheeted covering `Fin 2 × ℝ → ℝ` yields a local homeomorphism on
`Pullback` that is not globally injective. -/
theorem exists_pullback_map_snd_not_injective :
    ∃ (X Y Z Z' : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Z) (_ : TopologicalSpace Z')
      (f : X → Y) (g : Z → Y) (h : Z' → Y) (k : Z' → Z)
      (_ : IsLocalHomeomorph k) (hcomp : ∀ z', g (k z') = h z'),
      IsLocalHomeomorph (fun p : f.Pullback h ↦
        (⟨(p.fst, k p.snd), (p.2 : f p.fst = h p.snd).trans (hcomp p.snd).symm⟩ : f.Pullback g)) ∧
      ¬ Function.Injective (fun p : f.Pullback h ↦
        (⟨(p.fst, k p.snd), (p.2 : f p.fst = h p.snd).trans (hcomp p.snd).symm⟩ :
          f.Pullback g)) := by
  refine ⟨ℝ, ℝ, ℝ, Fin 2 × ℝ, inferInstance, inferInstance, inferInstance,
    (fun x : ℝ ↦ x ^ 2), id, Prod.snd, Prod.snd, isLocalHomeomorph_snd_fin_two ℝ, fun _ ↦ rfl,
    PaperLib.IsLocalHomeomorph.pullback_map_snd (f := fun x : ℝ ↦ x ^ 2) (g := id)
      (h := Prod.snd) (isLocalHomeomorph_snd_fin_two ℝ) fun _ ↦ rfl,
    fun hinj ↦ ?_⟩
  let p₀ : (fun x : ℝ ↦ x ^ 2).Pullback (Prod.snd : Fin 2 × ℝ → ℝ) := ⟨(0, (0, 0)), by norm_num⟩
  let p₁ : (fun x : ℝ ↦ x ^ 2).Pullback (Prod.snd : Fin 2 × ℝ → ℝ) := ⟨(0, (1, 0)), by norm_num⟩
  have hne : p₀ ≠ p₁ := fun h ↦ absurd (congrArg (fun p ↦ p.snd.1) h) (by decide)
  exact hne (hinj (Subtype.ext rfl))

/-- Nontrivial witness for `PaperLib.CompactlySupportedContinuousMap.pushforwardHom` on the
non-discrete compact connected Hausdorff base `Icc (0 : ℝ) 1`: pushing forward along the
two-sheeted covering `Fin 2 × Icc 0 1 → Icc 0 1` sums the two sheet values (`2 + 3 = 5`) and has
nontrivial kernel. -/
theorem exists_nontrivial_pushforwardHom_Icc :
    ∃ (Y Z : Type) (_ : TopologicalSpace Y) (_ : TopologicalSpace Z)
      (_ : T2Space Y) (_ : T2Space Z) (p : Y → Z) (hp : IsLocalHomeomorph p),
      ¬ DiscreteTopology Z ∧
      CompactlySupportedContinuousMap.pushforwardHom (M := ℤ) hp ≠ 0 ∧
      ∃ f : C_c(Y, ℤ),
        f ≠ 0 ∧ CompactlySupportedContinuousMap.pushforwardHom (M := ℤ) hp f = 0 := by
  let I := Set.Icc (0 : ℝ) 1
  have hconn : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hnot_disc : ¬ DiscreteTopology I := fun hdisc ↦ by
    have hclopen : IsClopen ({(⟨0, left_mem_Icc.mpr zero_le_one⟩ : I)} : Set I) :=
      ⟨isClosed_discrete _, isOpen_discrete _⟩
    have huniv := hclopen.eq_univ ⟨_, Set.mem_singleton _⟩
    have hmem : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : I) ∈
        ({(⟨0, left_mem_Icc.mpr zero_le_one⟩ : I)} : Set I) := huniv ▸ Set.mem_univ _
    exact one_ne_zero (congrArg Subtype.val (Set.mem_singleton_iff.mp hmem))
  let hp := isLocalHomeomorph_snd_fin_two I
  let mkCC (c₀ c₁ : ℤ) : C_c(Fin 2 × I, ℤ) :=
    ⟨⟨fun q ↦ if q.1 = 0 then c₀ else c₁,
      (continuous_of_discreteTopology (f := fun i : Fin 2 ↦ if i = 0 then c₀ else c₁)).comp
        continuous_fst⟩,
      HasCompactSupport.of_compactSpace _⟩
  let z₀ : I := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hfiber (c₀ c₁ : ℤ) :
      CompactlySupportedContinuousMap.pushforwardHom (M := ℤ) hp (mkCC c₀ c₁) z₀ = c₀ + c₁ := by
    rw [CompactlySupportedContinuousMap.pushforwardHom_apply,
      CompactlySupportedContinuousMap.pushforward_apply]
    have hpre : (Prod.snd : Fin 2 × I → I) ⁻¹' {z₀} =
        ↑(Finset.univ.image (fun i : Fin 2 ↦ (i, z₀))) := by
      ext ⟨i, z⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_range, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨i, rfl, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
    rw [hpre, finsum_mem_coe_finset, Finset.sum_image (fun i _ j _ h ↦ (Prod.mk.inj h).1)]
    simp [mkCC, Fin.sum_univ_two]
  refine ⟨Fin 2 × I, I, inferInstance, inferInstance, inferInstance, inferInstance, Prod.snd, hp,
    hnot_disc, fun hzero ↦ ?_, mkCC 1 (-1), fun hne ↦ ?_, ?_⟩
  · have h5 := DFunLike.congr_fun (DFunLike.congr_fun hzero (mkCC 2 3)) z₀
    rw [hfiber 2 3] at h5
    norm_num at h5
  · have h1 := DFunLike.congr_fun hne (0, z₀)
    norm_num [mkCC] at h1
  · ext z
    rw [CompactlySupportedContinuousMap.pushforwardHom_apply,
      CompactlySupportedContinuousMap.pushforward_apply]
    have h0 : (0 : C_c(I, ℤ)) z = 0 := rfl
    rw [h0]
    have hpre : (Prod.snd : Fin 2 × I → I) ⁻¹' {z} =
        ↑(Finset.univ.image (fun i : Fin 2 ↦ (i, z))) := by
      ext ⟨i, z'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_range, Prod.mk.injEq]
      exact ⟨fun h ↦ ⟨i, rfl, h.symm⟩, fun ⟨_, _, h⟩ ↦ h.symm⟩
    rw [hpre, finsum_mem_coe_finset, Finset.sum_image (fun i _ j _ h ↦ (Prod.mk.inj h).1)]
    simp [mkCC, Fin.sum_univ_two]

/-- Nontrivial witness on the non-discrete Hausdorff étale action groupoid `ℤˣ ⋉ ℝ`: its
topological nerve has Hausdorff levels, local-homeomorphism faces, and open-embedding degeneracies,
with nontrivial isotropy at `0 : ℝ`. -/
theorem exists_nontrivial_etale_actionGroupoid_nerve :
    ∃ (G : Type) (_ : SmallCategory G) (_ : IsGroupoid G) (_ : TopologicalSpace G)
      (_ : TopologicalSpace (Quiver.Total G)),
      TauCeti.IsTopologicalGroupoid G ∧ IsEtaleCategory G ∧ T2Space (Quiver.Total G) ∧
      ¬ DiscreteTopology G ∧ (∃ x : G, Nontrivial (Aut x)) ∧
      (∀ n : ℕ, T2Space ((TauCeti.topologicalNerve G) _⦋n⦌)) ∧
      (∀ (n : ℕ) (i : Fin (n + 2)),
        IsLocalHomeomorph (SimplicialObject.δ (TauCeti.topologicalNerve G) i)) ∧
      (∀ (n : ℕ) (i : Fin (n + 1)),
        Topology.IsOpenEmbedding (SimplicialObject.σ (TauCeti.topologicalNerve G) i)) := by
  have : ContinuousSMul ℤˣ ℝ := ⟨continuous_prod_of_discrete_left.mpr fun u ↦
    ((continuous_const (y := ((u : ℤ) : ℝ))).mul continuous_id).congr fun x ↦ by
      simp [Units.smul_def, zsmul_eq_mul]⟩
  have : TauCeti.IsTopologicalGroupoid (ActionCategory ℤˣ ℝ) :=
    { continuous_source := TauCeti.ActionGroupoid.continuous_source ℤˣ ℝ
      continuous_target := TauCeti.ActionGroupoid.continuous_target ℤˣ ℝ
      continuous_unit := TauCeti.ActionGroupoid.continuous_unit ℤˣ ℝ
      continuous_inverse := TauCeti.ActionGroupoid.continuous_inverse ℤˣ ℝ
      continuous_comp := TauCeti.ActionGroupoid.continuous_comp ℤˣ ℝ }
  have : IsEtaleCategory (ActionCategory ℤˣ ℝ) :=
    { isLocalHomeomorph_source := TauCeti.ActionGroupoid.isLocalHomeomorph_source ℤˣ ℝ
      isLocalHomeomorph_target := TauCeti.ActionGroupoid.isLocalHomeomorph_target ℤˣ ℝ }
  have hnot_disc : ¬ DiscreteTopology (ActionCategory ℤˣ ℝ) := by
    rw [(TauCeti.ActionGroupoid.objectHomeomorph ℤˣ ℝ).discreteTopology_iff]
    intro hdisc
    have hclopen : IsClopen ({(0 : ℝ)} : Set ℝ) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have huniv := hclopen.eq_univ ⟨(0 : ℝ), Set.mem_singleton _⟩
    have hmem : (1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := huniv ▸ Set.mem_univ _
    exact one_ne_zero (Set.mem_singleton_iff.mp hmem)
  have : Nontrivial ℤˣ := ⟨1, -1, by decide⟩
  have h0fix : (0 : ℝ) ∈ MulAction.fixedPoints ℤˣ ℝ := fun u ↦ smul_zero u
  have haut : Nontrivial (Aut (ActionCategory.objEquiv ℤˣ ℝ (0 : ℝ))) :=
    (ActionCategory.autMulEquivOfMemFixedPoints ℤˣ h0fix).toEquiv.nontrivial
  refine ⟨ActionCategory ℤˣ ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hnot_disc, ⟨ActionCategory.objEquiv ℤˣ ℝ 0, haut⟩,
    fun n ↦ inferInstance,
    fun n i ↦ isLocalHomeomorph_topologicalNerve_δ (ActionCategory ℤˣ ℝ) i,
    fun n i ↦ isOpenEmbedding_topologicalNerve_σ (ActionCategory ℤˣ ℝ) i⟩

/-- Sharpness witness for
`PaperLib.CategoryTheory.SimplicialObject.isLocalHomeomorph_topologicalNerve_δ`: the pair groupoid
`Codiscrete ℝ` has Hausdorff topological nerve levels, yet its degree-zero face map
`SimplicialObject.δ (TauCeti.topologicalNerve (Codiscrete ℝ)) 0` is not a local homeomorphism. -/
theorem not_isLocalHomeomorph_topologicalNerve_codiscrete_real_δ_zero :
    T2Space ((TauCeti.topologicalNerve (Codiscrete ℝ)) _⦋1⦌) ∧
    T2Space ((TauCeti.topologicalNerve (Codiscrete ℝ)) _⦋0⦌) ∧
    ¬ IsLocalHomeomorph
      (SimplicialObject.δ (TauCeti.topologicalNerve (Codiscrete ℝ)) (0 : Fin 2)) := by
  have : T2Space (Quiver.Total (Codiscrete ℝ)) :=
    (TauCeti.PairGroupoid.arrowHomeomorph ℝ).symm.t2Space
  refine ⟨inferInstance, inferInstance, fun hloc ↦ ?_⟩
  let γ : ℝ → ComposableArrows (Codiscrete ℝ) 1 := fun t ↦
    (ComposableArrows.oneHomeomorphOfIsTopologicalCategory (Codiscrete ℝ)).symm
      ((TauCeti.PairGroupoid.arrowHomeomorph ℝ).symm (0, t))
  have hγc : Continuous γ :=
    (ComposableArrows.oneHomeomorphOfIsTopologicalCategory (Codiscrete ℝ)).symm.continuous.comp
      ((TauCeti.PairGroupoid.arrowHomeomorph ℝ).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
  have hγinj : Function.Injective γ :=
    (ComposableArrows.oneHomeomorphOfIsTopologicalCategory (Codiscrete ℝ)).symm.injective.comp
      ((TauCeti.PairGroupoid.arrowHomeomorph ℝ).symm.injective.comp fun _ _ h ↦
        (Prod.mk.inj h).2)
  have hδconst (t : ℝ) :
      SimplicialObject.δ (TauCeti.topologicalNerve (Codiscrete ℝ)) (0 : Fin 2) (γ t) =
        ComposableArrows.mk₀ (Codiscrete.mk (0 : ℝ)) := by
    apply ComposableArrows.ext₀
    simp only [γ, ComposableArrows.oneHomeomorphOfIsTopologicalCategory_symm_apply,
      TauCeti.PairGroupoid.arrowHomeomorph_symm_apply]
    rfl
  obtain ⟨U, hUo, h0U, hUinj⟩ := hloc.isLocallyInjective (γ 0)
  have hpre : (γ ⁻¹' U) ∈ 𝓝 (0 : ℝ) := (hUo.preimage hγc).mem_nhds h0U
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hpre
  obtain ⟨t, ht0, htb⟩ := exists_between hab.2
  have htU : γ t ∈ U := hsub ⟨hab.1.trans ht0, htb⟩
  have hγeq : γ t = γ 0 := hUinj htU h0U ((hδconst t).trans (hδconst 0).symm)
  exact ht0.ne' (hγinj hγeq)

end Witnesses

end PaperLib.AlgebraicTopology
