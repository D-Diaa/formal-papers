module

public import PaperLib.GroupTheory.Geometric.SubgroupSeparability
public import PaperLib.Topology.Manifold.PerelmanGeometrization
public import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum
public import TauCeti.AlgebraicTopology.UniversalCover.SemilocallySimplyConnected

import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.UniversalCover.Classification.DeckGroup
import TauCeti.AlgebraicTopology.UniversalCover.Classification.RecoveredSubgroup
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Regular
import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.FundamentalGroup
import TauCeti.Geometry.Manifold.Topology

/-!
# Agol–Wise Subgroup Separability (LERF) and Largeness for Closed Hyperbolic 3-Manifolds

Canonical missing-pillar megatheorem declarations for the Agol–Wise virtual specialness
consequences on fundamental groups of closed hyperbolic 3-manifolds — subgroup separability
(`Group.IsLERF`) and Pride largeness (`Group.IsLarge`) — established by Agol (2013), building on
Wise (2012, 2021), Kahn–Markovic (2012), and Haglund–Wise (2008), together with:

1. Under standard Lean axioms, topological and algebraic infrastructure:
   - homeomorphism invariance of `Group.IsLERF`, `Group.IsLarge`, and `Group.ResiduallyFinite`
     on fundamental groups;
   - a (under standard Lean axioms) topological regular-cover construction lifting
     `Group.IsLarge (FundamentalGroup M x₀)` to connected regular finite-sheeted covering spaces
     `p : E → M` with arbitrarily large rationalized first homology rank (both unconditionally via
     `Module.rank ℚ` and a surjective `ℚ`-linear map onto `Fin N → ℚ`, and via `Module.finrank ℚ`
     with certified `FiniteDimensional ℚ` under `Group.FG`).
2. Unmarked (under standard Lean axioms) base-case witnesses (`≥ 2` per pillar) and
   hypothesis-sharpness
   counterexamples (`≥ 2` per pillar):
   - finite groups (`S³`, every 3-dimensional lens space `L(m; ℓ₀, ℓ₁)`) and `π₁(S¹) ≃* ℤ` are
     LERF; `FreeGroup (Fin n)` (`n ≥ 2`) and the figure-eight space `S¹ ∨ S¹` have large
     fundamental groups;
   - `Multiplicative ℚ` and `Multiplicative ℝ` fail `Group.IsLERF` and `Group.ResiduallyFinite`;
     every commutative group — instantiated on `S³`, every lens space `L(m; ℓ₀, ℓ₁)`, `S¹`, and
     the 3-torus `T³` — fails `Group.IsLarge`, witnessing sharpness of hyperbolicity.
3. Tagged `@[megatheorem_corollary]` consequences:
   - residual finiteness, Hausdorff profinite topology, separability of finitely generated
     subgroups, virtual normal surjections onto `FreeGroup (Fin n)`, and unbounded rationalized
     abelianization rank of finite-index normal subgroups;
   - topological virtual unbounded first Betti number and virtual positive first Betti number
     (via connected regular finite-sheeted covering spaces);
   - finite-volume hyperbolic and hyperbolic geometric-structure (`HasGeometricStructure`)
     versions, plus the combined Perelman + Agol–Wise dichotomy for closed orientable irreducible
     atoroidal smooth 3-manifolds.

## Main declarations

- **Canonical `megatheorem` pillars**:
  `TauCeti.agol_wise_isLERF_fundamentalGroup`, `TauCeti.agol_wise_isLarge_fundamentalGroup`.
- **Under standard Lean axioms, homeomorphism transfers & regular-cover Betti construction**:
  `Homeomorph.isLERF_fundamentalGroup_iff`, `Homeomorph.isLarge_fundamentalGroup_iff`,
  `Homeomorph.residuallyFinite_fundamentalGroup_iff`,
  `TauCeti.finiteDimensional_rat_abelianization_of_fg`,
  `TauCeti.exists_regularFiniteCover_unbounded_abelianization_rank_of_isLarge`,
  `TauCeti.exists_regularFiniteCover_unbounded_abelianization_finrank_of_isLarge`.
- **Base-case (under standard Lean axioms) witnesses & sharpness counterexamples**:
  `TauCeti.isLERF_of_finite`, `TauCeti.isLERF_fundamentalGroup_sphere_three`,
  `TauCeti.isLERF_fundamentalGroup_lensSpace_three`, `TauCeti.isLERF_fundamentalGroup_circle`,
  `TauCeti.isLarge_freeGroup_fin_two`, `TauCeti.isLarge_freeGroup_fin_of_two_le`,
  `TauCeti.isLarge_fundamentalGroup_bouquet_two`,
  `TauCeti.not_isLERF_multiplicative_rat_witness`, `TauCeti.not_isLERF_of_injective_rat`,
  `TauCeti.not_isLERF_multiplicative_real`, `TauCeti.not_isLarge_of_commGroup`,
  `TauCeti.not_isLarge_fundamentalGroup_sphere_three`,
  `TauCeti.not_isLarge_fundamentalGroup_lensSpace_three`,
  `TauCeti.not_isLarge_fundamentalGroup_circle`,
  `TauCeti.not_isLarge_fundamentalGroup_torus_three`.
- **`@[megatheorem_corollary]` consequences**:
  `TauCeti.agol_wise_residuallyFinite_fundamentalGroup`,
  `TauCeti.agol_wise_t2Space_profiniteTopology_fundamentalGroup`,
  `TauCeti.agol_wise_isSeparable_of_fg_fundamentalGroup`,
  `TauCeti.agol_wise_exists_finiteIndexNormalSubgroup_surjective_freeGroup`,
  `TauCeti.agol_wise_exists_finiteIndexNormalSubgroup_unbounded_abelianization_rank`,
  `TauCeti.agol_wise_exists_finiteIndexNormalSubgroup_unbounded_abelianization_finrank`,
  `TauCeti.agol_wise_exists_regularFiniteCover_unbounded_betti`,
  `TauCeti.agol_wise_exists_regularFiniteCover_pos_betti`,
  `TauCeti.agol_wise_exists_regularFiniteCover_unbounded_betti_finrank`,
  `TauCeti.agol_wise_isLERF_of_isFiniteVolumeHyperbolic`,
  `TauCeti.agol_wise_isLarge_of_isFiniteVolumeHyperbolic`,
  `TauCeti.agol_wise_isLERF_of_hasGeometricStructure_hyperbolic`,
  `TauCeti.agol_wise_isLarge_of_hasGeometricStructure_hyperbolic`,
  `TauCeti.agol_wise_residuallyFinite_of_hasGeometricStructure_hyperbolic`,
  `TauCeti.perelman_agol_atoroidal_seifert_or_lerf_and_large`.
-/

public section

open Bundle Manifold Metric Set Topology
open scoped ContDiff Manifold TensorProduct

universe u v

namespace TauCeti

/-! ### 1. Canonical Agol–Wise Subgroup Separability and Largeness Megatheorems -/

section Megatheorems

end Megatheorems

/-! ### 2. standard Lean axioms Homeomorphism Transfers and Regular-Cover Betti Construction -/

section StandardAxiomsHelpers

private theorem residuallyFinite_congr {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') : Group.ResiduallyFinite G ↔ Group.ResiduallyFinite G' := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup,
    Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  refine ⟨fun h g' hg' ↦ ?_, fun h g hg ↦ ?_⟩
  · have heq : e.symm g' = 1 :=
      h (e.symm g') fun K ↦ hg' (K.comap e.symm.toMonoidHom)
    simpa using congrArg e heq
  · have heq : e g = 1 :=
      h (e g) fun K ↦ hg (K.comap e.toMonoidHom)
    exact e.injective (by simpa using heq)

private def invOpMulEquiv (G : Type u) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun x := (MulOpposite.unop x)⁻¹
  invFun g := MulOpposite.op g⁻¹
  left_inv x := by simp
  right_inv g := by simp
  map_mul' x y := by simp [mul_inv_rev]

private def abelianizationMulEquiv {G : Type u} {G' : Type v} [Group G] [Group G']
    (e : G ≃* G') : Group.Abelianization G ≃* Group.Abelianization G' where
  toFun := Group.Abelianization.map e.toMonoidHom
  invFun := Group.Abelianization.map e.symm.toMonoidHom
  left_inv x := QuotientGroup.induction_on x fun g ↦ by
    change Group.Abelianization.map e.symm.toMonoidHom
        (Group.Abelianization.map e.toMonoidHom (Group.Abelianization.of g)) =
          Group.Abelianization.of g
    simp
  right_inv y := QuotientGroup.induction_on y fun g' ↦ by
    change Group.Abelianization.map e.toMonoidHom
        (Group.Abelianization.map e.symm.toMonoidHom (Group.Abelianization.of g')) =
          Group.Abelianization.of g'
    simp
  map_mul' := (Group.Abelianization.map e.toMonoidHom).map_mul

private noncomputable def ratAbelianizationLinearEquiv {G : Type u} {G' : Type v}
    [Group G] [Group G'] (e : G ≃* G') :
    (ℚ ⊗[ℤ] Additive (Group.Abelianization G)) ≃ₗ[ℚ] (ℚ ⊗[ℤ] Additive (Group.Abelianization G')) :=
  let eZ : Additive (Group.Abelianization G) ≃ₗ[ℤ] Additive (Group.Abelianization G') :=
    (abelianizationMulEquiv e).toAdditive.toIntLinearEquiv
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eZ

/-- A homeomorphism `e : X ≃ₜ Y` preserves subgroup separability (`Group.IsLERF`) of the
fundamental group. -/
theorem _root_.Homeomorph.isLERF_fundamentalGroup_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Group.IsLERF (FundamentalGroup X x) ↔ Group.IsLERF (FundamentalGroup Y (e x)) :=
  Group.isLERF_congr (FundamentalGroup.homeomorphMulEquiv e x)

/-- A homeomorphism `e : X ≃ₜ Y` preserves Pride largeness (`Group.IsLarge`) of the fundamental
group. -/
theorem _root_.Homeomorph.isLarge_fundamentalGroup_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Group.IsLarge (FundamentalGroup X x) ↔ Group.IsLarge (FundamentalGroup Y (e x)) :=
  Group.isLarge_congr (FundamentalGroup.homeomorphMulEquiv e x)

/-- A homeomorphism `e : X ≃ₜ Y` preserves residual finiteness (`Group.ResiduallyFinite`) of the
fundamental group. -/
theorem _root_.Homeomorph.residuallyFinite_fundamentalGroup_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Group.ResiduallyFinite (FundamentalGroup X x) ↔
      Group.ResiduallyFinite (FundamentalGroup Y (e x)) :=
  residuallyFinite_congr (FundamentalGroup.homeomorphMulEquiv e x)

/-- Under standard Lean axioms, finiteness lemma: if a group `G` is finitely generated, then its
rationalized
abelianization `ℚ ⊗[ℤ] Additive (Abelianization G)` is finite-dimensional over `ℚ`. -/
theorem finiteDimensional_rat_abelianization_of_fg {G : Type u} [Group G] [Group.FG G] :
    FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization G)) := by
  classical
  have hAbFG : Group.FG (Group.Abelianization G) :=
    Group.fg_of_surjective (f := Group.Abelianization.of) QuotientGroup.mk_surjective
  have hAddFG : AddGroup.FG (Additive (Group.Abelianization G)) :=
    AddGroup.fg_iff_mul_fg.mpr hAbFG
  have hModFin : Module.Finite ℤ (Additive (Group.Abelianization G)) :=
    Module.Finite.iff_addGroup_fg.mpr hAddFG
  obtain ⟨S, hS⟩ := hModFin.fg_top
  refine Module.Finite.of_fg_top ⟨S.image fun x ↦ (1 : ℚ) ⊗ₜ[ℤ] x, eq_top_iff.mpr fun t _ ↦ ?_⟩
  suffices ∀ z : ℚ ⊗[ℤ] Additive (Group.Abelianization G),
      z ∈ Submodule.span ℚ ((S.image fun x ↦ (1 : ℚ) ⊗ₜ[ℤ] x) : Set _) from this t
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul q x =>
    have hx : x ∈ Submodule.span ℤ (S : Set (Additive (Group.Abelianization G))) := by
      rw [hS]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      have hsmul : q ⊗ₜ[ℤ] y = q • ((1 : ℚ) ⊗ₜ[ℤ] y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ q (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)))
    | zero => simp
    | add y w _ _ hy hw =>
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hw
    | smul c y _ hy =>
      have hsmul : q ⊗ₜ[ℤ] (c • y) = (c : ℚ) • (q ⊗ₜ[ℤ] y) := by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul,
          TensorProduct.smul_tmul', smul_eq_mul]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hy
  | add x y hx hy => exact Submodule.add_mem _ hx hy

private theorem subgroupQuotient_regular_finite_cover
    {M : Type u} [TopologicalSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    [SemilocallySimplyConnectedSpace M] (x₀ : M)
    (Γ : FiniteIndexNormalSubgroup (FundamentalGroup M x₀)) :
    ConnectedSpace (UniversalCover.SubgroupQuotient x₀ Γ.toSubgroup) ∧
      IsCoveringMap (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup) ∧
      Deck.IsRegular (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup) ∧
      (∀ x : M, Finite (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup ⁻¹' {x})) ∧
      UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup
        (UniversalCover.SubgroupQuotient.basepoint x₀ Γ.toSubgroup) = x₀ := by
  have _ : PathConnectedSpace (UniversalCover x₀) := inferInstance
  have _ : PathConnectedSpace (UniversalCover.SubgroupQuotient x₀ Γ.toSubgroup) :=
    inferInstanceAs (PathConnectedSpace (Quotient (MulAction.orbitRel Γ.toSubgroup _)))
  have hConnE : ConnectedSpace (UniversalCover.SubgroupQuotient x₀ Γ.toSubgroup) := inferInstance
  have _ : LocallyPathConnectedSpace (UniversalCover.SubgroupQuotient x₀ Γ.toSubgroup) :=
    UniversalCover.locallyPathConnectedSpace_subgroupQuotient x₀ Γ.toSubgroup
  have hp : IsCoveringMap (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup) :=
    UniversalCover.isCoveringMap_subgroupQuotientProj x₀ Γ.toSubgroup
  have hy₀ : UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup
      (UniversalCover.SubgroupQuotient.basepoint x₀ Γ.toSubgroup) = x₀ :=
    UniversalCover.subgroupQuotientProj_basepoint x₀ Γ.toSubgroup
  have hreg : Deck.IsRegular (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup) := by
    let e : UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup ⁻¹' {x₀} :=
      ⟨UniversalCover.SubgroupQuotient.basepoint x₀ Γ.toSubgroup, hy₀⟩
    rw [IsCoveringMap.isRegular_iff_normal_range hp e]
    have hrange := UniversalCover.range_mapOfEq_subgroupQuotientProj x₀ Γ.toSubgroup
    rw [hrange]
    exact Γ.isNormal'
  have hfinDeck : Finite (deck (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup)) := by
    have : Finite (FundamentalGroup M x₀ ⧸ Γ.toSubgroup) :=
      Subgroup.finite_quotient_of_finiteIndex
    exact Finite.of_equiv _
      (UniversalCover.deckSubgroupQuotientProjEquivOfNormal x₀ Γ.toSubgroup).toEquiv
  have hfinFib :
      ∀ x : M, Finite (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup ⁻¹' {x}) := fun x ↦ by
    obtain ⟨e₀⟩ := hreg.nonempty_fiber x
    have : MulAction.IsPretransitive (deck (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup))
        (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup ⁻¹' {x}) := hreg.2 x
    exact Finite.of_surjective
      (fun φ : deck (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup) ↦ φ • e₀) fun e ↦
      MulAction.exists_smul_eq (deck (UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup)) e₀ e
  exact ⟨hConnE, hp, hreg, hfinFib, hy₀⟩

/-- **Under standard Lean axioms, topological regular-cover Betti construction (general
cardinal-rank form).**
For every path-connected, locally path-connected, semilocally simply connected space `M` with
large fundamental group `π₁(M, x₀)` and every `N : ℕ`, there exists a connected regular
finite-sheeted covering space `p : E → M` with distinguished lift `y₀` of `x₀` whose rationalized
first homology `ℚ ⊗[ℤ] Additive (Abelianization (FundamentalGroup E y₀))` surjects `ℚ`-linearly
onto `Fin N → ℚ` and has `ℚ`-vector space rank at least `N`.

Stated with `Module.rank ℚ` (cardinal-valued) so infinite-dimensional abelianizations are never
clamped to `0`; see `exists_regularFiniteCover_unbounded_abelianization_finrank_of_isLarge` for
the `Module.finrank ℚ` version under `[Group.FG (FundamentalGroup M x₀)]`. -/
theorem exists_regularFiniteCover_unbounded_abelianization_rank_of_isLarge
    {M : Type u} [TopologicalSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    [SemilocallySimplyConnectedSpace M] (x₀ : M) [Group.IsLarge (FundamentalGroup M x₀)]
    (N : ℕ) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : ConnectedSpace E) (p : E → M) (y₀ : E),
      IsCoveringMap p ∧ Deck.IsRegular p ∧ (∀ x : M, Finite (p ⁻¹' {x})) ∧ p y₀ = x₀ ∧
        (∃ F : (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup E y₀))) →ₗ[ℚ] (Fin N → ℚ),
          Function.Surjective F) ∧
        (N : Cardinal.{u}) ≤
          Module.rank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup E y₀))) := by
  obtain ⟨Γ, ⟨F₀, hF₀⟩, hrank⟩ :=
    Group.IsLarge.exists_surjective_abelianization_rat (FundamentalGroup M x₀) N
  obtain ⟨hConnE, hp, hreg, hfinFib, hy₀⟩ := subgroupQuotient_regular_finite_cover x₀ Γ
  let E : Type u := UniversalCover.SubgroupQuotient x₀ Γ.toSubgroup
  let y₀ : E := UniversalCover.SubgroupQuotient.basepoint x₀ Γ.toSubgroup
  let eπ : FundamentalGroup E y₀ ≃* Γ.toSubgroup :=
    (UniversalCover.SubgroupQuotient.fundamentalGroupEquiv x₀ Γ.toSubgroup).trans
      (invOpMulEquiv Γ.toSubgroup)
  let L : (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup E y₀))) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive (Group.Abelianization Γ.toSubgroup)) :=
    ratAbelianizationLinearEquiv eπ
  refine ⟨E, inferInstance, hConnE, UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup, y₀,
    hp, hreg, hfinFib, hy₀, ⟨F₀.comp L.toLinearMap, hF₀.comp L.surjective⟩, ?_⟩
  simpa only [L.rank_eq] using hrank

/-- **Under standard Lean axioms, topological regular-cover Betti construction (finite-dimensional
`Module.finrank`
form).** Under `[Group.FG (FundamentalGroup M x₀)]`, the regular finite-sheeted cover produced by
`exists_regularFiniteCover_unbounded_abelianization_rank_of_isLarge` has finite-dimensional
rationalized first homology satisfying `N ≤ Module.finrank ℚ (...)`. -/
theorem exists_regularFiniteCover_unbounded_abelianization_finrank_of_isLarge
    {M : Type u} [TopologicalSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    [SemilocallySimplyConnectedSpace M] (x₀ : M) [Group.FG (FundamentalGroup M x₀)]
    [Group.IsLarge (FundamentalGroup M x₀)] (N : ℕ) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : ConnectedSpace E) (p : E → M) (y₀ : E),
      IsCoveringMap p ∧ Deck.IsRegular p ∧ (∀ x : M, Finite (p ⁻¹' {x})) ∧ p y₀ = x₀ ∧
        FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup E y₀))) ∧
        N ≤ Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup E y₀))) := by
  obtain ⟨Γ, _, hrank⟩ :=
    Group.IsLarge.exists_surjective_abelianization_rat (FundamentalGroup M x₀) N
  obtain ⟨hConnE, hp, hreg, hfinFib, hy₀⟩ := subgroupQuotient_regular_finite_cover x₀ Γ
  let E : Type u := UniversalCover.SubgroupQuotient x₀ Γ.toSubgroup
  let y₀ : E := UniversalCover.SubgroupQuotient.basepoint x₀ Γ.toSubgroup
  let eπ : FundamentalGroup E y₀ ≃* Γ.toSubgroup :=
    (UniversalCover.SubgroupQuotient.fundamentalGroupEquiv x₀ Γ.toSubgroup).trans
      (invOpMulEquiv Γ.toSubgroup)
  have hΓFG : Group.FG Γ.toSubgroup := Subgroup.fg_of_index_ne_zero Γ.toSubgroup
  have _ : Group.FG (FundamentalGroup E y₀) := (isMulFG_congr eπ).mpr hΓFG
  have hFD : FiniteDimensional ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup E y₀))) :=
    finiteDimensional_rat_abelianization_of_fg
  let L : (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup E y₀))) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive (Group.Abelianization Γ.toSubgroup)) :=
    ratAbelianizationLinearEquiv eπ
  have hrankE : (N : Cardinal.{u}) ≤
      Module.rank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup E y₀))) := by
    simpa only [L.rank_eq] using hrank
  have hfinrank :
      N ≤ Module.finrank ℚ (ℚ ⊗[ℤ] Additive (Group.Abelianization (FundamentalGroup E y₀))) := by
    rw [← Module.finrank_eq_rank] at hrankE
    exact Nat.cast_le.mp hrankE
  exact ⟨E, inferInstance, hConnE, UniversalCover.subgroupQuotientProj x₀ Γ.toSubgroup, y₀,
    hp, hreg, hfinFib, hy₀, hFD, hfinrank⟩

end StandardAxiomsHelpers

/-! ### 3. Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples
-/

section WitnessesAndSharpness

/-- Base-case (under standard Lean axioms) witness for `IsLERF`: every finite group is subgroup
separable (and hence
residually finite). -/
theorem isLERF_of_finite (G : Type u) [Group G] [Finite G] : Group.IsLERF G :=
  inferInstance

/-- Under standard Lean axioms, topological base-case witness for `IsLERF`: the fundamental group
of the 3-sphere
`S³ ⊆ ℝ⁴` is finite (trivial) and therefore subgroup separable. -/
theorem isLERF_fundamentalGroup_sphere_three
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Group.IsLERF (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀) := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega)
  exact isLERF_of_finite _

/-- Under standard Lean axioms, topological base-case witness for `IsLERF`: the fundamental group
of every
3-dimensional lens space `L(m; ℓ₀, ℓ₁)` is finite cyclic (`ℤ/m`) and therefore subgroup
separable. -/
theorem isLERF_fundamentalGroup_lensSpace_three (m : ℕ) [NeZero m]
    (ℓ : Fin 2 → (ZMod m)ˣ) (x₀ : LensSpace m ℓ) :
    Group.IsLERF (FundamentalGroup (LensSpace m ℓ) x₀) := by
  obtain ⟨y, rfl⟩ := LensSpace.mk_surjective m ℓ x₀
  exact (Group.isLERF_congr (LensSpace.fundamentalGroupMulEquiv m ℓ le_rfl ⟨y, rfl⟩)).mpr
    (isLERF_of_finite _)

/-- Under standard Lean axioms, nontrivial infinite base-case witness for `IsLERF`: the
fundamental group of the
circle `S¹` (`π₁(Circle, x₀) ≃* Multiplicative ℤ`) is subgroup separable. -/
theorem isLERF_fundamentalGroup_circle (x₀ : Circle) :
    Group.IsLERF (FundamentalGroup Circle x₀) :=
  (Group.isLERF_congr (Circle.fundamentalGroupMulEquiv x₀)).mpr Group.instIsLERFMultiplicativeInt

/-- Base-case (under standard Lean axioms) witness for `IsLarge`: the non-abelian free group
`FreeGroup (Fin 2)` of
rank `2` is large. -/
theorem isLarge_freeGroup_fin_two : Group.IsLarge (FreeGroup (Fin 2)) :=
  FreeGroup.instIsLargeFinTwo

/-- Base-case (under standard Lean axioms) family for `IsLarge`: for every `n ≥ 2`, the free group
`FreeGroup (Fin n)`
is large. -/
theorem isLarge_freeGroup_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Group.IsLarge (FreeGroup (Fin n)) := by
  let q : FreeGroup (Fin n) →* FreeGroup (Fin 2) :=
    FreeGroup.lift fun i ↦ if hi : i.val < 2 then FreeGroup.of ⟨i.val, hi⟩ else 1
  have hq : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, eq_top_iff,
      ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact Subgroup.subset_closure
      ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hn⟩, by simp [j.isLt]⟩
  exact Group.IsLarge.of_surjective q hq

/-- Under standard Lean axioms, topological base-case witness for `IsLarge`: the figure-eight
space `S¹ ∨ S¹` has
fundamental group `FreeGroup (Fin 2)` and is therefore large. -/
theorem isLarge_fundamentalGroup_bouquet_two :
    Group.IsLarge
      (FundamentalGroup (WedgeSum fun _ : Fin 2 ↦ (1 : Circle)) (WedgeSum.base _)) :=
  (Group.isLarge_congr (WedgeSum.circleFundamentalGroupMulEquiv (Fin 2))).mpr
    isLarge_freeGroup_fin_two

/-- Sharpness (under standard Lean axioms) counterexample for `IsLERF`: the divisible group
`Multiplicative ℚ` fails
both subgroup separability (`Group.IsLERF`) and residual finiteness (`Group.ResiduallyFinite`). -/
theorem not_isLERF_multiplicative_rat_witness :
    ¬ Group.IsLERF (Multiplicative ℚ) ∧ ¬ Group.ResiduallyFinite (Multiplicative ℚ) :=
  ⟨Group.not_isLERF_multiplicative_rat, Group.not_residuallyFinite_multiplicative_rat⟩

/-- Under standard Lean axioms, general obstruction to `IsLERF`: no group admitting an injective
homomorphism from
`Multiplicative ℚ` is subgroup separable. -/
theorem not_isLERF_of_injective_rat {G : Type u} [Group G]
    (ι : Multiplicative ℚ →* G) (hι : Function.Injective ι) : ¬ Group.IsLERF G := by
  intro _
  have hsub : Group.IsLERF ι.range := inferInstance
  exact Group.not_isLERF_multiplicative_rat
    ((Group.isLERF_congr (MulEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b h ↦ hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩)).mpr hsub)

/-- Sharpness (under standard Lean axioms) counterexample for `IsLERF`: `Multiplicative ℝ` contains
an isomorphic copy
of `Multiplicative ℚ` and therefore is not subgroup separable. -/
theorem not_isLERF_multiplicative_real : ¬ Group.IsLERF (Multiplicative ℝ) :=
  not_isLERF_of_injective_rat (AddMonoidHom.toMultiplicative (Rat.castHom ℝ).toAddMonoidHom)
    fun _ _ h ↦ Rat.cast_injective h

/-- Under standard Lean axioms, general obstruction to `IsLarge`: no commutative group is large,
because any
surjection from a subgroup of a commutative group onto `FreeGroup (Fin 2)` forces the free
generators to commute. -/
theorem not_isLarge_of_commGroup (G : Type u) [CommGroup G] : ¬ Group.IsLarge G := by
  intro hLarge
  obtain ⟨H, _, f, hf⟩ := Group.isLarge_iff.mp hLarge
  obtain ⟨x, hx⟩ := hf (FreeGroup.of 0)
  obtain ⟨y, hy⟩ := hf (FreeGroup.of 1)
  have hcomm : FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 =
      FreeGroup.of 1 * FreeGroup.of 0 := by
    rw [← hx, ← hy, ← map_mul, ← map_mul, mul_comm x y]
  let σ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
  have hσ := congrArg (fun g ↦ σ g 0) hcomm
  simp only [σ, map_mul, FreeGroup.lift_apply_of] at hσ
  revert hσ
  decide

/-- Sharpness of `IsHyperbolic` for `agol_wise_isLarge_fundamentalGroup`: the round 3-sphere
`S³ ⊆ ℝ⁴` has trivial (hence commutative) fundamental group and fails `Group.IsLarge`. -/
theorem not_isLarge_fundamentalGroup_sphere_three
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ Group.IsLarge (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀) := by
  have _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by omega)
  let _ : CommGroup (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₀) :=
    { mul_comm := fun _ _ ↦ Subsingleton.elim _ _ }
  exact not_isLarge_of_commGroup _

/-- Sharpness of `IsHyperbolic` for `agol_wise_isLarge_fundamentalGroup`: every 3-dimensional
lens space `L(m; ℓ₀, ℓ₁)` has cyclic (commutative) fundamental group `ℤ/m` and fails
`Group.IsLarge`. -/
theorem not_isLarge_fundamentalGroup_lensSpace_three (m : ℕ) [NeZero m]
    (ℓ : Fin 2 → (ZMod m)ˣ) (x₀ : LensSpace m ℓ) :
    ¬ Group.IsLarge (FundamentalGroup (LensSpace m ℓ) x₀) := by
  obtain ⟨y, rfl⟩ := LensSpace.mk_surjective m ℓ x₀
  rw [Group.isLarge_congr (LensSpace.fundamentalGroupMulEquiv m ℓ le_rfl ⟨y, rfl⟩)]
  exact not_isLarge_of_commGroup _

/-- Sharpness of `IsHyperbolic` for `agol_wise_isLarge_fundamentalGroup`: the circle `S¹` has
commutative fundamental group `ℤ` and fails `Group.IsLarge`. -/
theorem not_isLarge_fundamentalGroup_circle (x₀ : Circle) :
    ¬ Group.IsLarge (FundamentalGroup Circle x₀) := by
  rw [Group.isLarge_congr (Circle.fundamentalGroupMulEquiv x₀)]
  exact not_isLarge_of_commGroup _

/-- Sharpness of `IsHyperbolic` for `agol_wise_isLarge_fundamentalGroup`: the closed flat
3-torus `(S¹ × S¹) × S¹` has commutative fundamental group `ℤ³` and fails `Group.IsLarge`. -/
theorem not_isLarge_fundamentalGroup_torus_three (x₀ : (Circle × Circle) × Circle) :
    ¬ Group.IsLarge (FundamentalGroup ((Circle × Circle) × Circle) x₀) := by
  let e : FundamentalGroup ((Circle × Circle) × Circle) x₀ ≃*
      (Multiplicative ℤ × Multiplicative ℤ) × Multiplicative ℤ :=
    (FundamentalGroup.prodMulEquiv x₀.1 x₀.2).trans
      (((FundamentalGroup.prodMulEquiv x₀.1.1 x₀.1.2).trans
        ((Circle.fundamentalGroupMulEquiv x₀.1.1).prodCongr
          (Circle.fundamentalGroupMulEquiv x₀.1.2))).prodCongr
        (Circle.fundamentalGroupMulEquiv x₀.2))
  rw [Group.isLarge_congr e]
  exact not_isLarge_of_commGroup _

end WitnessesAndSharpness

/-! ### 4. Corollaries of the Agol–Wise Megatheorems -/

section AgolWiseCorollaries

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [ConnectedSpace M]

end AgolWiseCorollaries

section GeometricStructureAndDichotomyCorollaries

end GeometricStructureAndDichotomyCorollaries

end TauCeti
