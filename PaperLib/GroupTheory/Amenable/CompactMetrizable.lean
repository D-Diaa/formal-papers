module

public import PaperLib.GroupTheory.Amenable.FixedPoint

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.CompactOpen
import PaperLib.Analysis.LocallyConvex.CompactStateSpace
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Compact-Metrizable Reduction of Amenability for Countable Discrete Groups

For a countable discrete group `Q`, amenability (Furstenberg's compact-space fixed-state
characterization) reduces to the existence of a `Q`-invariant state on `C(Z, ℝ)` for every
nonempty compact Hausdorff second-countable `Q`-space `Z`.

Given an arbitrary nonempty compact Hausdorff `Q`-space `X` and a finite subset
`F ⊆ C(X, ℝ)`, evaluating `(f, q) ↦ f (q • x)` maps `X` onto a compact Hausdorff
second-countable quotient `FinsetFactor Q X F`, pulling back an invariant state via Hahn--Banach
norm-preserving extension and passing to a weak-$*$ limit over directed finite subsets `F`.

## Main declarations

- `PaperLib.GroupTheory.Amenable.amenable_of_forall_compact_secondCountable_exists_isInvariantState`
  shows countable discrete groups are amenable if every nonempty compact Hausdorff second-countable
  `Q`-space admits a `Q`-invariant state.
-/

open Filter PaperLib.Analysis Set Topology

universe u

namespace PaperLib.GroupTheory.Amenable

section AmenableReduction

private lemma hahnBanach_extend_state
    {X Z : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [CompactSpace Z]
    (Φ' : C(X, Z)) (hΦ'_surj : Function.Surjective Φ')
    (Λ : C(Z, ℝ) →ₚ[ℝ] ℝ) (hΛ1 : Λ 1 = 1) :
    ∃ L : WeakDual ℝ C(X, ℝ),
      L ∈ StateSpace X ∧ ∀ g : C(Z, ℝ), L (g.comp Φ') = Λ g := by
  let ι : C(Z, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun g := g.comp Φ'
      map_add' _ _ := by ext x; rfl
      map_smul' _ _ := by ext x; rfl }
  have hι_norm : ∀ g : C(Z, ℝ), ‖ι g‖ = ‖g‖ := fun g ↦ by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (norm_nonneg g)]
      intro x; exact ContinuousMap.norm_coe_le_norm g (Φ' x)
    · rw [ContinuousMap.norm_le _ (norm_nonneg (ι g))]
      intro z
      obtain ⟨x, rfl⟩ := hΦ'_surj z
      exact ContinuousMap.norm_coe_le_norm (ι g) x
  have hι_inj : Function.Injective ι := fun g₁ g₂ h ↦ by
    ext z
    obtain ⟨x, rfl⟩ := hΦ'_surj z
    exact congrFun (congrArg DFunLike.coe h) x
  let V : Subspace ℝ C(X, ℝ) := LinearMap.range ι
  let eV : V ≃ₗ[ℝ] C(Z, ℝ) := (LinearEquiv.ofInjective ι hι_inj).symm
  have hΛ_bound : ∀ g : C(Z, ℝ), |Λ g| ≤ ‖g‖ := fun g ↦ by
    simpa [positiveLinearMapToState_apply] using
      abs_stateSpace_apply_le (positiveLinearMapToState Λ hΛ1) g
  let ℓ : StrongDual ℝ V :=
    LinearMap.mkContinuous (Λ.toLinearMap.comp eV.toLinearMap) 1 fun v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      have hv : ι (eV v) = v.1 :=
        congrArg Subtype.val ((LinearEquiv.ofInjective ι hι_inj).apply_symm_apply v)
      have hnorm_eq : ‖eV v‖ = ‖v‖ := by rw [← hι_norm (eV v), hv]; rfl
      exact (hΛ_bound (eV v)).trans hnorm_eq.le
  have hℓ_norm : ‖ℓ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  obtain ⟨L, hL_ext, hL_norm⟩ := exists_extension_norm_eq V ℓ
  have hL_apply_ι : ∀ g : C(Z, ℝ), L (ι g) = Λ g := fun g ↦ by
    have he : eV ⟨ι g, ⟨g, rfl⟩⟩ = g :=
      (LinearEquiv.ofInjective ι hι_inj).symm_apply_apply g
    calc L (ι g) = ℓ ⟨ι g, ⟨g, rfl⟩⟩ := hL_ext ⟨ι g, ⟨g, rfl⟩⟩
      _ = Λ (eV ⟨ι g, ⟨g, rfl⟩⟩) := rfl
      _ = Λ g := by rw [he]
  have hL_one : L 1 = 1 := by
    have h1 : (1 : C(X, ℝ)) = ι 1 := by ext x; rfl
    rw [h1, hL_apply_ι, hΛ1]
  have hL_le1 : ‖L‖ ≤ 1 := hL_norm.le.trans hℓ_norm
  exact ⟨WeakDual.toStrongDual.symm L,
    mem_stateSpace_iff.mpr
      ⟨fun f hf ↦ pos_of_norm_le_one_of_apply_one hL_le1 hL_one hf, hL_one⟩,
    hL_apply_ι⟩

private abbrev finsetCube {Q X : Type u} [TopologicalSpace X] [CompactSpace X]
    (F : Finset C(X, ℝ)) : Type u :=
  ∀ p : F × Q, Set.Icc (-‖p.1.1‖) ‖p.1.1‖

private def finsetMap {Q X : Type u} [TopologicalSpace X] [CompactSpace X] [SMul Q X]
    (F : Finset C(X, ℝ)) (x : X) : finsetCube (Q := Q) F :=
  fun p ↦ ⟨p.1.1 (p.2 • x), abs_le.mp (ContinuousMap.norm_coe_le_norm p.1.1 (p.2 • x))⟩

private lemma continuous_finsetMap {Q X : Type u} [TopologicalSpace X] [CompactSpace X] [SMul Q X]
    [ContinuousConstSMul Q X] (F : Finset C(X, ℝ)) :
    Continuous (finsetMap (Q := Q) (X := X) F) :=
  continuous_pi fun p ↦ Continuous.subtype_mk
    (p.1.1.continuous.comp (continuous_const_smul p.2)) _

private structure FinsetFactor (Q X : Type u) [TopologicalSpace X] [CompactSpace X] [SMul Q X]
    (F : Finset C(X, ℝ)) where
  val : Set.range (finsetMap (Q := Q) (X := X) F)

private instance instTopologicalSpaceFinsetFactor {Q X : Type u} [TopologicalSpace X]
    [CompactSpace X] [SMul Q X] {F : Finset C(X, ℝ)} : TopologicalSpace (FinsetFactor Q X F) :=
  TopologicalSpace.induced FinsetFactor.val inferInstance

private def finsetFactorHomeo {Q X : Type u} [TopologicalSpace X] [CompactSpace X] [SMul Q X]
    (F : Finset C(X, ℝ)) : FinsetFactor Q X F ≃ₜ Set.range (finsetMap (Q := Q) (X := X) F) :=
  ⟨⟨FinsetFactor.val, FinsetFactor.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    continuous_induced_dom, continuous_induced_rng.mpr continuous_id⟩

private instance instCompactSpaceFinsetFactor {Q X : Type u} [TopologicalSpace X] [CompactSpace X]
    [SMul Q X] [ContinuousConstSMul Q X] {F : Finset C(X, ℝ)} :
    CompactSpace (FinsetFactor Q X F) := by
  have _ : CompactSpace (Set.range (finsetMap (Q := Q) (X := X) F)) :=
    isCompact_iff_compactSpace.mp (isCompact_range (continuous_finsetMap F))
  exact (finsetFactorHomeo (Q := Q) F).symm.compactSpace

private instance instT2SpaceFinsetFactor {Q X : Type u} [TopologicalSpace X] [CompactSpace X]
    [SMul Q X] {F : Finset C(X, ℝ)} : T2Space (FinsetFactor Q X F) :=
  (finsetFactorHomeo (Q := Q) F).symm.t2Space

private instance instSecondCountableFinsetFactor {Q X : Type u} [Countable Q] [TopologicalSpace X]
    [CompactSpace X] [SMul Q X] {F : Finset C(X, ℝ)} :
    SecondCountableTopology (FinsetFactor Q X F) := by
  have _ : Countable (F × Q) := inferInstance
  exact (finsetFactorHomeo (Q := Q) F).secondCountableTopology

private instance instNonemptyFinsetFactor {Q X : Type u} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [SMul Q X] {F : Finset C(X, ℝ)} : Nonempty (FinsetFactor Q X F) :=
  ⟨⟨⟨finsetMap F (Classical.arbitrary X), Classical.arbitrary X, rfl⟩⟩⟩

private instance instMulActionFinsetFactor {Q X : Type u} [Group Q] [TopologicalSpace X]
    [CompactSpace X] [MulAction Q X] {F : Finset C(X, ℝ)} :
    MulAction Q (FinsetFactor Q X F) where
  smul r z := ⟨⟨fun p ↦ z.val.1 (p.1, p.2 * r), by
    obtain ⟨x, hx⟩ := z.val.2
    refine ⟨r • x, funext fun p ↦ ?_⟩
    simpa [finsetMap, mul_smul] using congrFun hx (p.1, p.2 * r)⟩⟩
  one_smul z := congrArg FinsetFactor.mk (Subtype.ext (funext fun ⟨f, q⟩ ↦
    Subtype.ext (by change (z.val.1 (f, q * 1)).1 = (z.val.1 (f, q)).1; rw [mul_one])))
  mul_smul r₁ r₂ z := congrArg FinsetFactor.mk (Subtype.ext (funext fun ⟨f, q⟩ ↦
    Subtype.ext (by
      change (z.val.1 (f, q * (r₁ * r₂))).1 = (z.val.1 (f, q * r₁ * r₂)).1
      rw [mul_assoc])))

private instance instContinuousSMulFinsetFactor {Q X : Type u} [Group Q] [TopologicalSpace Q]
    [DiscreteTopology Q] [TopologicalSpace X] [CompactSpace X] [MulAction Q X]
    {F : Finset C(X, ℝ)} : ContinuousSMul Q (FinsetFactor Q X F) where
  continuous_smul := continuous_iff_continuousAt.mpr fun ⟨r₀, _⟩ ↦ by
    have hval : Continuous (fun z : FinsetFactor Q X F ↦ z.val.1) :=
      continuous_subtype_val.comp (continuous_induced_dom (f := FinsetFactor.val))
    have hc : Continuous (fun z : FinsetFactor Q X F ↦ r₀ • z) :=
      continuous_induced_rng.mpr (Continuous.subtype_mk
        ((continuous_pi fun p : F × Q ↦ continuous_apply (p.1, p.2 * r₀)).comp hval) _)
    refine (hc.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [prod_mem_nhds ((isOpen_discrete {r₀}).mem_nhds rfl) Filter.univ_mem]
      with ⟨r, z⟩ ⟨hr, _⟩
    have hr' : r = r₀ := hr
    subst hr'; rfl

private lemma exists_finset_invariant_state
    {Q X : Type u} [Group Q] [Countable Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [MulAction Q X] [ContinuousSMul Q X]
    (hZ : ∀ (Z : Type u) [Nonempty Z] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      [SecondCountableTopology Z] [MulAction Q Z] [ContinuousSMul Q Z],
      ∃ Λ : C(Z, ℝ) →ₚ[ℝ] ℝ, ContinuousMap.IsInvariantState Q Λ)
    (F : Finset C(X, ℝ)) :
    ∃ L : WeakDual ℝ C(X, ℝ),
      L ∈ StateSpace X ∧ ∀ f ∈ F, ∀ q : Q, L (stateCompSMul q f) = L f := by
  obtain ⟨Λ, hΛ⟩ := hZ (FinsetFactor Q X F)
  have ⟨hΛ1, hΛinv⟩ := (ContinuousMap.isInvariantState_iff (G := Q)).mp hΛ
  let Φ' : C(X, FinsetFactor Q X F) :=
    ⟨fun x ↦ ⟨⟨finsetMap F x, x, rfl⟩⟩,
      continuous_induced_rng.mpr (Continuous.subtype_mk (continuous_finsetMap F) _)⟩
  have hΦ'_surj : Function.Surjective Φ' := fun ⟨⟨_, x, hx⟩⟩ ↦ ⟨x, by cases hx; rfl⟩
  obtain ⟨L, hL_state, hL_apply⟩ := hahnBanach_extend_state Φ' hΦ'_surj Λ hΛ1
  refine ⟨L, hL_state, fun f hf q ↦ ?_⟩
  let coord : C(FinsetFactor Q X F, ℝ) :=
    ⟨fun z ↦ (z.val.1 ((⟨f, hf⟩ : F), 1)).1,
      continuous_subtype_val.comp ((continuous_apply ((⟨f, hf⟩ : F), (1 : Q))).comp
        (continuous_subtype_val.comp (continuous_induced_dom (f := FinsetFactor.val))))⟩
  have hcoord_base : coord.comp Φ' = f := by ext x; simp [coord, Φ', finsetMap]
  have hcoord_smul : (coord.comp ⟨(q • ·), continuous_const_smul q⟩).comp Φ' =
      stateCompSMul q f := by
    ext x; rw [stateCompSMul_apply]
    change (finsetMap F x (⟨f, hf⟩, 1 * q)).1 = f (q • x)
    simp [finsetMap]
  rw [← hcoord_smul, ← hcoord_base, hL_apply, hL_apply]
  exact hΛinv q coord

/-- A countable discrete group `Q` is amenable if every nonempty compact Hausdorff second-countable
`Q`-space `Z` admits a `Q`-invariant state on `C(Z, ℝ)`. -/
public theorem amenable_of_forall_compact_secondCountable_exists_isInvariantState
    {Q : Type u} [Group Q] [Countable Q] [TopologicalSpace Q] [DiscreteTopology Q]
    (hZ : ∀ (Z : Type u) [Nonempty Z] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
      [SecondCountableTopology Z] [MulAction Q Z] [ContinuousSMul Q Z],
      ∃ Λ : C(Z, ℝ) →ₚ[ℝ] ℝ, ContinuousMap.IsInvariantState Q Λ) :
    TauCeti.Amenable Q := by
  classical
  rw [TauCeti.amenable_iff_forall_compact_exists_isInvariantState]
  intro X _ _ _ _ _ _
  let S : Finset C(X, ℝ) → Set (WeakDual ℝ C(X, ℝ)) := fun F ↦
    {L ∈ StateSpace X | ∀ f ∈ F, ∀ q : Q, L (stateCompSMul q f) = L f}
  have hS_closed : ∀ F : Finset C(X, ℝ), IsClosed (S F) := fun F ↦ by
    have heq : S F = StateSpace X ∩
        ⋂ f ∈ F, ⋂ q : Q, {L : WeakDual ℝ C(X, ℝ) | L (stateCompSMul q f) = L f} := by
      ext L; simp [S]
    rw [heq]
    refine isClosed_stateSpace.inter (isClosed_biInter fun f _ ↦ isClosed_iInter fun q ↦ ?_)
    exact isClosed_eq
      (WeakBilin.eval_continuous (topDualPairing ℝ C(X, ℝ)) (stateCompSMul q f))
      (WeakBilin.eval_continuous (topDualPairing ℝ C(X, ℝ)) f)
  have hS_compact : ∀ F : Finset C(X, ℝ), IsCompact (S F) := fun F ↦
    isCompact_stateSpace.of_isClosed_subset (hS_closed F) (fun _ hL ↦ hL.1)
  have hS_dir : Directed (· ⊇ ·) S := fun F₁ F₂ ↦
    ⟨F₁ ∪ F₂,
      fun L ⟨hL, hinv⟩ ↦ ⟨hL, fun f hf ↦ hinv f (Finset.mem_union_left _ hf)⟩,
      fun L ⟨hL, hinv⟩ ↦ ⟨hL, fun f hf ↦ hinv f (Finset.mem_union_right _ hf)⟩⟩
  have hS_ne : ∀ F : Finset C(X, ℝ), (S F).Nonempty := fun F ↦
    exists_finset_invariant_state hZ F
  obtain ⟨L, hL⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hS_dir hS_ne hS_compact hS_closed
  have hL_mem : ∀ F : Finset C(X, ℝ), L ∈ S F := Set.mem_iInter.mp hL
  have hL_state : L ∈ StateSpace X := (hL_mem ∅).1
  refine ⟨stateToPositiveLinearMap ⟨L, hL_state⟩,
    ContinuousMap.isInvariantState_iff.mpr
      ⟨by simp [stateToPositiveLinearMap_apply, stateSpace_apply_one ⟨L, hL_state⟩], fun q f ↦ ?_⟩⟩
  rw [stateToPositiveLinearMap_apply, stateToPositiveLinearMap_apply]
  have hf : f.comp ⟨(q • ·), continuous_const_smul q⟩ = stateCompSMul q f := by
    ext x; simp [stateCompSMul_apply]
  rw [hf]
  exact (hL_mem {f}).2 f (Finset.mem_singleton_self f) q

end AmenableReduction

end PaperLib.GroupTheory.Amenable
