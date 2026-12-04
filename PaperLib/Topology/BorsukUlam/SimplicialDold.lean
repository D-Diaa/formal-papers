module

public import PaperLib.AlgebraicTopology.Duality.HurewiczWhitehead
public import PaperLib.AlgebraicTopology.SimplicialComplex.FreeQuotientCovering
public import PaperLib.AlgebraicTopology.SimplicialComplex.GroupComplexity
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Indexed

import PaperLib.AlgebraicTopology.ClassifyingSpace.BalancedProduct
import PaperLib.AlgebraicTopology.ClassifyingSpace.FiniteCyclic
import PaperLib.AlgebraicTopology.Equivariant.BorelConstruction
import PaperLib.AlgebraicTopology.Homotopy.CWCompression
import PaperLib.AlgebraicTopology.SimplicialComplex.IndexedJoinConnectivity
import Mathlib.Algebra.Ring.ULift
import Mathlib.GroupTheory.Sylow
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Cellular.Comparison
import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.Topology.Homotopy.SerreFibration.Connected

/-!
# Simplicial Dold's Theorem

This module proves the **simplicial Dold theorem**: for any nontrivial finite group `G`, any
`d`-connected topological `G`-space `X` (`TopologicalSpace.IsConnBelow (d + 1) X`, equivalently
`TopologicalSpace.IsNConnected d X`) with continuous `G`-translations, and any abstract simplicial
complex `K` of dimension at most `d` equipped with a simplicial `G`-action acting freely on `|K|`,
there is no continuous `G`-equivariant map `X → |K|`.

The proof reduces `G` by Cauchy's theorem to a cyclic subgroup of prime order `p`, lifts to a
common universe via `ULift`, replaces `K` by the free simplicial quotient `sd² K / H`, compresses
the `(d + 1)`-skeleton inclusion `BH^{(d+1)} ↪ BH` up to homotopy into the Borel space `X_H` via
`(d + 1)`-connectivity of the Borel projection `X_H → BH`, and derives a contradiction in mod-`p`
cohomology `H^{d+1}(-; 𝔽_p)` between nonvanishing of `H^{d+1}(BH; 𝔽_p)`, injectivity of
`H^{d+1}(BH; 𝔽_p) → H^{d+1}(BH^{(d+1)}; 𝔽_p)`, and vanishing of `H^{d+1}(|(sd² K)/H|; 𝔽_p)`.

## Main declarations

- `AbstractSimplicialComplex.IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer`:
  freeness on `|K|` from trivial simplex stabilizers.
- `AbstractSimplicialComplex.isEmpty_equivariantMap_realization`: simplicial Dold theorem for
  `IsConnBelow (d + 1) X` and `IsFreeAction G K.Realization`.
- `AbstractSimplicialComplex.isEmpty_equivariantMap_realization_of_isFreeSimplicialAction`:
  specialization for `[K.IsFreeSimplicialAction G]`.
- `AbstractSimplicialComplex.isEmpty_equivariantMap_realization_of_isNConnected`: formulation
  with `TopologicalSpace.IsNConnected d X`.
- `AbstractSimplicialComplex.lt_dimension_of_equivariantMap_realization`: dimension lower bound
  `(d : WithBot ℕ∞) < K.dimension` from an equivariant map `X → |K|`.
- Witness infrastructure and sharpness witnesses (`zmod2JoinMulAction`,
  `zmod2Join_isSimplicialAction`, `bot_isSimplicialAction`,
  `isEmpty_equivariantMap_indexedJoin_fin2_bot`, `nonempty_equivariantMap_indexedJoin_fin2_self`,
  `nonempty_equivariantMap_indexedJoin_fin1_bot`).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Set TauCeti Topology Topology.RelCWComplex
open scoped ContinuousMap Pointwise TauCeti.SetLike

universe u v w

namespace AbstractSimplicialComplex

section SimplicialDoldProof

private lemma prime_dvd_card_of_finite_nontrivial (G : Type*) [Finite G]
    [Nontrivial G] : ∃ p : ℕ, Nat.Prime p ∧ p ∣ Nat.card G := by
  have hne : Nat.card G ≠ 1 := (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne'
  exact ⟨(Nat.card G).minFac, Nat.minFac_prime hne, Nat.minFac_dvd _⟩

private lemma exists_inj_hom_zmod_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ Nat.card G) :
    ∃ φ : Multiplicative (ZMod p) →* G, Function.Injective φ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  let φ : Multiplicative (ZMod p) →* G :=
    { toFun := fun a ↦ g ^ a.toAdd.val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        change g ^ (a.toAdd + b.toAdd).val = g ^ a.toAdd.val * g ^ b.toAdd.val
        rw [ZMod.val_add, ← pow_add]
        have hmod : g ^ ((a.toAdd.val + b.toAdd.val) % orderOf g) =
            g ^ (a.toAdd.val + b.toAdd.val) := pow_mod_orderOf _ _
        rwa [hg] at hmod }
  refine ⟨φ, (injective_iff_map_eq_one φ).mpr fun a ha ↦ ?_⟩
  have hpow : g ^ a.toAdd.val = 1 := ha
  have hdvd' : orderOf g ∣ a.toAdd.val := orderOf_dvd_iff_pow_eq_one.mpr hpow
  rw [hg] at hdvd'
  have hzero : a.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' (ZMod.val_lt a.toAdd)
  have hz : a.toAdd = 0 := by rw [← ZMod.natCast_zmod_val a.toAdd, hzero, Nat.cast_zero]
  exact Multiplicative.toAdd.injective hz

private def liftComplex {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex (ULift V) where
  faces := {σ : Finset (ULift V) | σ.image ULift.down ∈ K}
  isRelLowerSet_faces := fun {σ} hσ ↦ by
    obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
    obtain ⟨w, hw, -⟩ := Finset.mem_image.mp hv
    refine ⟨⟨w, hw⟩, fun τ hτσ hτne ↦ ?_⟩
    exact K.isRelLowerSet_faces.mem_of_le hσ (Finset.image_subset_image hτσ) (hτne.image _)
  singleton_mem v := by
    change ({v} : Finset (ULift V)).image ULift.down ∈ K
    rw [Finset.image_singleton]
    exact K.singleton_mem v.down

private lemma liftComplex_dimension_eq {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) :
    (liftComplex K).dimension = K.dimension := by
  apply le_antisymm
  · rw [AbstractSimplicialComplex.dimension_le_iff]
    intro σ hσ
    have hmem : σ.image ULift.down ∈ K := hσ
    have hcard : (σ.image ULift.down).card = σ.card :=
      Finset.card_image_of_injective σ ULift.down_injective
    exact hcard ▸ AbstractSimplicialComplex.le_dimension hmem
  · rw [AbstractSimplicialComplex.dimension_le_iff]
    intro σ hσ
    let τ : Finset (ULift V) := σ.image ULift.up
    have hmem : τ ∈ liftComplex K := by
      change τ.image ULift.down ∈ K
      have himg : τ.image ULift.down = σ := by
        dsimp [τ]; rw [Finset.image_image]
        simp [Function.comp_def]
      rw [himg]
      exact hσ
    have hcard : τ.card = σ.card := Finset.card_image_of_injective σ ULift.up_injective
    exact hcard ▸ AbstractSimplicialComplex.le_dimension hmem

private def liftRealizationEquiv {V : Type*} [DecidableEq V]
    (K : AbstractSimplicialComplex V) :
    K.Realization ≃ₜ (liftComplex K).Realization := by
  let e : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex (liftComplex K).toPreAbstractSimplicialComplex :=
    { toFun := ULift.up
      map_face' := fun {σ} hσ ↦ by
        change (σ.image ULift.up).image ULift.down ∈ K
        rw [Finset.image_image]
        have himg : σ.image (ULift.down ∘ ULift.up) = σ := by
          simp [Function.comp_def]
        rw [himg]
        exact hσ }
  let einv : PreAbstractSimplicialComplex.SimplicialMap
      (liftComplex K).toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    { toFun := ULift.down
      map_face' := fun {σ} hσ ↦ hσ }
  refine
    { toFun := e.realizationMap
      invFun := einv.realizationMap
      left_inv := fun x ↦ Subtype.ext <| by
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
          PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
        have hcomp : (⇑einv ∘ ⇑e : V → V) = id := funext fun _ ↦ rfl
        rw [hcomp, Finsupp.mapDomain_id]
      right_inv := fun y ↦ Subtype.ext <| by
        rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
          PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]
        have hcomp : (⇑e ∘ ⇑einv : ULift V → ULift V) = id := funext fun _ ↦ rfl
        rw [hcomp, Finsupp.mapDomain_id]
      continuous_toFun := e.realizationMap.continuous
      continuous_invFun := einv.realizationMap.continuous }

private lemma eq_bot_or_nontrivial_cohomology (k : Type u) [Field k] (H : Type u) [CommGroup H]
    [Finite H] {p : ℕ} (hcard : Nat.card H = p) (hchar : (p : k) = 0)
    (g : H) (hg : ∀ x, x ∈ Subgroup.zpowers g) (n : ℕ) [NeZero n] :
    Nontrivial ((TopCat.of (classifyingSpace H)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  let _ : Fintype H := Fintype.ofFinite H
  have hcast : (Nat.card H : k) = 0 := by rw [hcard, hchar]
  rcases Nat.even_or_odd n with hn | hn
  · let e := TauCeti.classifyingSpaceSingularCohomologyLinearEquivEven k k g hg n hn
    have hq : Nontrivial (QuotSMulTop (Nat.card H : k) k) := by
      rw [hcast]
      refine ⟨⟨Submodule.Quotient.mk 1, Submodule.Quotient.mk 0, fun h ↦ ?_⟩⟩
      rw [Submodule.Quotient.eq, sub_zero] at h
      obtain ⟨r, _, hr⟩ := (Submodule.mem_smul_pointwise_iff_exists 1 0 (⊤ : Submodule k k)).mp h
      simp only [zero_smul] at hr
      exact one_ne_zero hr.symm
    exact e.toEquiv.nontrivial
  · let e := TauCeti.classifyingSpaceSingularCohomologyLinearEquivOdd k k g hg n hn
    have ht : Nontrivial (Submodule.torsionBy k k (Nat.card H : k)) := by
      rw [hcast]
      refine ⟨⟨⟨1, by simp⟩, ⟨0, by simp⟩, fun h ↦ ?_⟩⟩
      exact one_ne_zero (congrArg Subtype.val h)
    exact e.toEquiv.nontrivial

private lemma subsingleton_quotient_cohomology_of_dim_le
    {V : Type u} (L : AbstractSimplicialComplex V) (k : Type u) [Field k]
    {d : ℕ} (hdim : L.dimension ≤ (d : WithBot ℕ∞)) :
    Subsingleton ((TopCat.of L.Realization).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) (d + 1)) := by
  let _ : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let _ : CWComplex (univ : Set L.Realization) := realizationCWComplex L
  have hEmpty : IsEmpty (cell (univ : Set L.Realization) (d + 1)) := by
    refine ⟨fun c ↦ ?_⟩
    let rc := realizationCellEquiv L (d + 1) c
    have hle := (AbstractSimplicialComplex.dimension_le_iff.mp hdim) rc.1.1 rc.1.2
    have hc : rc.1.1.card - 1 ≤ d := by exact_mod_cast hle
    have hcard : rc.1.1.card = (d + 1) + 1 := rc.2
    omega
  have hzero_chain : IsZero (TauCeti.cellularChainGroup (univ : Set L.Realization)
      (ModuleCat.of k k) (d + 1)) :=
    TauCeti.isZero_cellularChainGroup (univ : Set L.Realization) (d + 1) (ModuleCat.of k k)
  have hzero_X : IsZero ((TauCeti.cellularChainComplex (univ : Set L.Realization)
      (ModuleCat.of k k)).X (d + 1)) := by
    rw [TauCeti.cellularChainComplex_X]
    exact hzero_chain
  have hzero_hom : IsZero ((TauCeti.cellularChainComplex (univ : Set L.Realization)
      (ModuleCat.of k k)).homology (d + 1)) :=
    (HomologicalComplex.ExactAt.of_isZero hzero_X).isZero_homology
  have : HasColimitsOfShape ℕ (ModuleCat.{u} k) := inferInstance
  have : AB5OfSize.{0, 0} (ModuleCat.{u} k) := TauCeti.moduleCat_ab5OfSize.{0, 0, u} k
  have : HasExactColimitsOfShape ℕ (ModuleCat.{u} k) := inferInstance
  have hIso := TauCeti.cellularSingularHomologyIsoUniv (X := L.Realization) (ModuleCat.of k k)
    (d + 1)
  have hzero_sing : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k)
      (d + 1)).obj (ModuleCat.of k k)).obj (TopCat.of L.Realization)) :=
    hzero_hom.of_iso hIso.symm
  have hsub_hom : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k)
      (d + 1)).obj (ModuleCat.of k k)).obj (TopCat.of L.Realization)) :=
    ModuleCat.subsingleton_of_isZero hzero_sing
  have hsub_dual : Subsingleton (Module.Dual k (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{u} k) (d + 1)).obj (ModuleCat.of k k)).obj (TopCat.of L.Realization))) :=
    ⟨fun φ ψ ↦ LinearMap.ext fun x ↦ by
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]⟩
  exact ((TopCat.of L.Realization).singularCohomologyDualEquiv (d + 1)).toEquiv.subsingleton

private lemma borelBaseProj_isNConnected {H X : Type u} [Group H] [TopologicalSpace X]
    [MulAction H X] [ContinuousConstSMul H X] {d : ℕ}
    (hconn : TopologicalSpace.IsConnBelow (d + 1) X) :
    (borelBaseProj H X).IsNConnected (d + 1) := by
  have hcov := isQuotientCoveringMap_classifyingSpaceProj H
  have hp : TauCeti.TopCat.serreFibrations (TopCat.ofHom (borelBaseProj H X)) :=
    hcov.mem_serreFibrations_balancedProductProj X
  have hiff := TauCeti.TopCat.isNConnected_iff_of_mem_serreFibrations hp (d + 1)
  rw [TopCat.hom_ofHom] at hiff
  rw [hiff]
  intro b
  obtain ⟨e₀, rfl⟩ := classifyingSpaceProj_surjective H b
  let φ : X ≃ₜ (TopCat.ofHom (borelBaseProj H X)).fiber (classifyingSpaceProj H e₀) :=
    hcov.balancedProductFiberHomeomorph X e₀
  refine ⟨⟨φ (Classical.choice hconn.1)⟩, fun e k hk ↦ ?_⟩
  have hsub := hconn.2 (φ.symm e) k hk
  exact (HomotopyGroup.homeomorphEquivOfEq φ.symm rfl).subsingleton

private lemma injective_inclusion_skeleton_singularCohomology (H : Type u) [Group H]
    (k : Type u) [Field k] (d : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom ((Homeomorph.Set.univ
        (classifyingSpace H) : C(↥(univ : Set (classifyingSpace H)), classifyingSpace H)).comp
          (ContinuousMap.inclusion
            (skeletonLT (univ : Set (classifyingSpace H)) ((d + 2 : ℕ) : ℕ∞)).subset_complex)))
      (d + 1)) := by
  let C : Set (classifyingSpace H) := univ
  let ι_inc : C(↥(skeletonLT C ((d + 2 : ℕ) : ℕ∞) : Set (classifyingSpace H)),
      classifyingSpace H) :=
    (Homeomorph.Set.univ (classifyingSpace H) : C(↥C, classifyingSpace H)).comp
      (ContinuousMap.inclusion (skeletonLT C ((d + 2 : ℕ) : ℕ∞)).subset_complex)
  have hι : (ContinuousMap.inclusion
      (skeletonLT C ((d + 2 : ℕ) : ℕ∞)).subset_complex).IsNConnected (d + 1) :=
    isNConnected_inclusion_skeletonLT (C := C) (n := d + 1) rfl
      (skeletonLT C ((d + 2 : ℕ) : ℕ∞)).subset_complex
  have he : (Homeomorph.Set.univ (classifyingSpace H)).toHomotopyEquiv.toFun.IsNConnected
      (d + 1) :=
    let hwe := (Homeomorph.Set.univ (classifyingSpace H)).toHomotopyEquiv.isWeakHomotopyEquivalence
    hwe.isNConnected (d + 1)
  have hcomp_nconn : ι_inc.IsNConnected (d + 1) := he.comp hι
  have hepi : Epi (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) (d + 1)).obj
      (ModuleCat.of k k)).map (TopCat.ofHom ι_inc)) :=
    hcomp_nconn.epi_singularHomologyMap k le_rfl
  have hsurj : Function.Surjective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k)
      (d + 1)).obj (ModuleCat.of k k)).map (TopCat.ofHom ι_inc)).hom :=
    (ModuleCat.epi_iff_surjective _).mp hepi
  intro α β hab
  apply ((TopCat.of (classifyingSpace H)).singularCohomologyDualEquiv (d + 1)).injective
  have hdual := congrArg ((TopCat.of (skeletonLT C ((d + 2 : ℕ) : ℕ∞) :
      Set (classifyingSpace H))).singularCohomologyDualEquiv (d + 1)) hab
  rw [TopCat.singularCohomologyDualEquiv_singularCohomologyMap,
    TopCat.singularCohomologyDualEquiv_singularCohomologyMap] at hdual
  ext z
  obtain ⟨w, rfl⟩ := hsurj z
  exact congrArg (fun f : Module.Dual k _ ↦ f w) hdual

end SimplicialDoldProof

section SimplicialDoldTheorems

/-- If a simplicial `G`-action on `K` has trivial setwise simplex stabilizers, then `G` acts
freely on the geometric realization `|K|`. -/
theorem IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer
    {V : Type*} (K : AbstractSimplicialComplex V) (G : Type*) [Group G] [MulAction G V]
    [K.IsSimplicialAction G]
    (htriv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ K →
      σ.map ⟨(g • ·), MulAction.injective g⟩ = σ → g = 1) :
    let _ := K.realizationMulAction G
    IsFreeAction G K.Realization := by
  let _ := K.faceMulAction G
  have _ := IsSimplicialAction.barycentricSubdivision (K := K) (G := G)
  let _ := K.barycentricSubdivision.faceMulAction G
  have _ := IsSimplicialAction.barycentricSubdivision
    (K := K.barycentricSubdivision) (G := G)
  have hfree_sd2_simp : K.barycentricSubdivision.barycentricSubdivision.IsFreeSimplicialAction G :=
    IsSimplicialAction.isFreeSimplicialAction_sd2 htriv
  have hfree_sd2 := IsFreeSimplicialAction.isFreeAction_realization
    K.barycentricSubdivision.barycentricSubdivision G
  have hfree_sd1 :=
    (IsSimplicialAction.isFreeAction_barycentricSubdivision_iff K.barycentricSubdivision G).mp
      hfree_sd2
  exact (IsSimplicialAction.isFreeAction_barycentricSubdivision_iff K G).mp hfree_sd1

/-- **Simplicial Dold's Theorem**: If a nontrivial finite group `G` acts continuously on a
`d`-connected topological `G`-space `X` (`TopologicalSpace.IsConnBelow (d + 1) X`) and
simplicially on an abstract simplicial complex `K` of dimension at most `d` with a free action on
`|K|`, then there exists no continuous `G`-equivariant map `X → |K|`. -/
theorem isEmpty_equivariantMap_realization
    {G : Type u} [Group G] [Finite G] [Nontrivial G]
    {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {V : Type w} (K : AbstractSimplicialComplex V) [MulAction G V] [K.IsSimplicialAction G]
    {d : ℕ} (hconn : TopologicalSpace.IsConnBelow (d + 1) X)
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization)
    (hdim : K.dimension ≤ (d : WithBot ℕ∞)) :
    let _ := K.realizationMulAction G
    IsEmpty (EquivariantMap G X K.Realization) := by
  classical
  intro _
  refine ⟨fun f₀ ↦ ?_⟩
  obtain ⟨p, hp, hdvd⟩ := prime_dvd_card_of_finite_nontrivial G
  obtain ⟨φ₀, hφ₀⟩ := exists_inj_hom_zmod_prime hp hdvd
  let H : Type (max u v w) := ULift.{max u v w} (Multiplicative (ZMod p))
  let k : Type (max u v w) := ULift.{max u v w} (ZMod p)
  have : Fact p.Prime := ⟨hp⟩
  let φ : H →* G := φ₀.comp (MulEquiv.ulift : H ≃* Multiplicative (ZMod p)).toMonoidHom
  have hφ : Function.Injective φ := hφ₀.comp Equiv.ulift.injective
  let X₀ : Type (max u v w) := ULift.{max u w} X
  let _ : MulAction H X₀ := MulAction.compHom X₀ φ
  have _ : ContinuousConstSMul H X₀ := ⟨fun h ↦ by
    change Continuous (fun x : X₀ ↦ ULift.up (φ h • x.down))
    exact continuous_uliftUp.comp ((continuous_const_smul (φ h)).comp continuous_uliftDown)⟩
  let V₀ : Type (max u v w) := ULift.{max u v} V
  let K₀ : AbstractSimplicialComplex V₀ := liftComplex K
  let _ : MulAction H V₀ :=
    { smul := fun h v ↦ ULift.up (φ h • v.down)
      one_smul := fun v ↦ by
        apply ULift.down_injective
        change φ 1 • v.down = v.down
        rw [map_one, one_smul]
      mul_smul := fun h₁ h₂ v ↦ by
        apply ULift.down_injective
        change φ (h₁ * h₂) • v.down = φ h₁ • φ h₂ • v.down
        rw [map_mul, mul_smul] }
  have : K₀.IsSimplicialAction H := ⟨fun h σ hσ ↦ by
    change (σ.map ⟨(h • ·), MulAction.injective h⟩).image ULift.down ∈ K
    have heq : (σ.map ⟨(h • ·), MulAction.injective h⟩).image ULift.down =
        (σ.image ULift.down).map ⟨(φ h • ·), MulAction.injective (φ h)⟩ := by
      ext u
      simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v.down, ⟨v, hv, rfl⟩, rfl⟩
      · rintro ⟨u', ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨h • v, ⟨v, hv, rfl⟩, rfl⟩
    rw [heq]
    exact IsSimplicialAction.smul_mem (φ h) hσ⟩
  let _ := K₀.realizationMulAction H
  let _ := K.realizationMulAction G
  have heq_K₀ : ∀ (h : H) (y : K.Realization),
      liftRealizationEquiv K (φ h • y) = h • liftRealizationEquiv K y := fun h y ↦
    Subtype.ext <| by
      have hval : ∀ z : K.Realization,
          (liftRealizationEquiv K z).1 = Finsupp.mapDomain ULift.up z.1 := fun z ↦
        PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ z
      rw [hval (φ h • y), realizationMulAction_smul_val K₀ h (liftRealizationEquiv K y), hval y,
        realizationMulAction_smul_val K (φ h) y, ← Finsupp.mapDomain_comp,
        ← Finsupp.mapDomain_comp]
      rfl
  have hfree₀ : IsFreeAction H K₀.Realization := fun h y hy ↦ by
    have hy' : φ h • (liftRealizationEquiv K).symm y = (liftRealizationEquiv K).symm y := by
      apply (liftRealizationEquiv K).injective
      rw [heq_K₀, (liftRealizationEquiv K).apply_symm_apply, hy]
    exact hφ ((hfree hy').trans φ.map_one.symm)
  let L := K₀.barycentricSubdivision.barycentricSubdivision
  let _ := K₀.faceMulAction H
  have := IsSimplicialAction.barycentricSubdivision (K := K₀) (G := H)
  let _ := K₀.barycentricSubdivision.faceMulAction H
  have := IsSimplicialAction.barycentricSubdivision (K := K₀.barycentricSubdivision) (G := H)
  let _ := K₀.barycentricSubdivision.realizationMulAction H
  let _ := L.realizationMulAction H
  have : L.IsFreeSimplicialAction H :=
    IsSimplicialAction.isFreeSimplicialAction_sd2_of_isFreeAction_realization hfree₀
  let f₁ : EquivariantMap H X₀ K₀.Realization :=
    { toFun := fun x ↦ liftRealizationEquiv K (f₀ x.down)
      continuous_toFun := (liftRealizationEquiv K).continuous.comp
        (f₀.continuous.comp continuous_uliftDown)
      map_smul' := fun h x ↦ by
        change liftRealizationEquiv K (f₀ (φ h • x.down)) = h • liftRealizationEquiv K (f₀ x.down)
        rw [f₀.map_smul, heq_K₀] }
  let e₁ := (K₀.barycentricSubdivisionEquivariantHomeomorph H).symm.toEquivariantMap
  let e₂ :=
    (K₀.barycentricSubdivision.barycentricSubdivisionEquivariantHomeomorph H).symm.toEquivariantMap
  let f : EquivariantMap H X₀ L.Realization := e₂.comp (e₁.comp f₁)
  have hconn₀ : TopologicalSpace.IsConnBelow (d + 1) X₀ :=
    (TopologicalSpace.IsConnBelow.homeomorph_iff Homeomorph.ulift (d + 1)).mpr hconn
  have hπ : (borelBaseProj H X₀).IsNConnected (d + 1) := borelBaseProj_isNConnected hconn₀
  let E := skeletonLT (univ : Set (classifyingSpace H)) ((d + 2 : ℕ) : ℕ∞)
  have hE : ∀ m > d + 1, IsEmpty (cell (E : Set (classifyingSpace H)) m) := fun m hm ↦ by
    rw [CWComplex.Subcomplex.cell_def, RelCWComplex.skeletonLT_I]
    refine ⟨fun c ↦ ?_⟩
    have hm' : m < d + 2 := by exact_mod_cast c.2
    omega
  let ιE : C(↥(E : Set (classifyingSpace H)), classifyingSpace H) :=
    (Homeomorph.Set.univ (classifyingSpace H) :
      C(↥(univ : Set (classifyingSpace H)), classifyingSpace H)).comp
        (ContinuousMap.inclusion E.subset_complex)
  obtain ⟨s, hs⟩ := hπ.exists_comp_homotopic_of_isEmpty_cell hE ιE
  have hcomp_hom : ((borelBaseProj H L.Realization).comp ((borelMap f).comp s)).Homotopic ιE := by
    have hcomp : (borelBaseProj H L.Realization).comp ((borelMap f).comp s) =
        (borelBaseProj H X₀).comp s := by
      rw [← ContinuousMap.comp_assoc, borelBaseProj_comp_borelMap]
    rw [hcomp]
    exact hs
  have hcovL := IsSimplicialAction.isQuotientCoveringMap_sd2_of_isFreeAction_realization hfree₀
  let _ := L.quotient H
  have hequivB := borelCohomologyFieldEquivOfQuotientCovering hcovL k (d + 1)
  have hdimL : (L.quotient H).dimension ≤ (d : WithBot ℕ∞) := by
    rw [dimension_quotient]
    exact dimension_barycentricSubdivision_le (dimension_barycentricSubdivision_le
      (liftComplex_dimension_eq K ▸ hdim))
  have hsubQ : Subsingleton ((TopCat.of (L.quotient H).Realization).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) (d + 1)) :=
    subsingleton_quotient_cohomology_of_dim_le (L.quotient H) k hdimL
  have hsubBorel : Subsingleton (borelCohomology H L.Realization (ModuleCat.of k k) k
      (ModuleCat.of k k) (d + 1)) :=
    hequivB.toEquiv.symm.subsingleton
  have hcardH : Nat.card H = p := by
    rw [Nat.card_ulift, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hchar : (p : k) = 0 := by
    apply ULift.down_injective
    exact ZMod.natCast_self p
  let genH : H := ULift.up (Multiplicative.ofAdd (1 : ZMod p))
  have hgenH : ∀ x : H, x ∈ Subgroup.zpowers genH := fun x ↦ by
    refine ⟨(x.down.toAdd.val : ℤ), ?_⟩
    apply ULift.down_injective
    apply Multiplicative.toAdd.injective
    change ((x.down.toAdd.val : ℤ) • (1 : ZMod p)) = x.down.toAdd
    rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hnontriv : Nontrivial ((TopCat.of (classifyingSpace H)).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) (d + 1)) :=
    eq_bot_or_nontrivial_cohomology k H hcardH hchar genH hgenH (d + 1)
  obtain ⟨α, β, hab⟩ := exists_pair_ne ((TopCat.of (classifyingSpace H)).singularCohomology
    (ModuleCat.of k k) k (ModuleCat.of k k) (d + 1))
  have hinj := injective_inclusion_skeleton_singularCohomology H k d
  have hpull_eq : TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom ιE) (d + 1) α =
      TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
        (TopCat.ofHom ιE) (d + 1) β := by
    have hHom : TopCat.Homotopy
        (TopCat.ofHom ((borelBaseProj H L.Realization).comp ((borelMap f).comp s)))
        (TopCat.ofHom ιE) := hcomp_hom.some
    have hcongr := TopCat.Homotopy.congr_singularCohomologyMap hHom
      (ModuleCat.of k k) k (ModuleCat.of k k) (d + 1)
    rw [← ConcreteCategory.congr_hom hcongr α, ← ConcreteCategory.congr_hom hcongr β]
    simp only [TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp, CategoryTheory.comp_apply]
    congr 2
    exact hsubBorel.elim _ _
  exact hab (hinj hpull_eq)

/-- Specialization of `AbstractSimplicialComplex.isEmpty_equivariantMap_realization` for a free
simplicial `G`-action (`K.IsFreeSimplicialAction G`). -/
theorem isEmpty_equivariantMap_realization_of_isFreeSimplicialAction
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {V : Type*} (K : AbstractSimplicialComplex V) [MulAction G V] [K.IsFreeSimplicialAction G]
    {d : ℕ} (hconn : TopologicalSpace.IsConnBelow (d + 1) X)
    (hdim : K.dimension ≤ (d : WithBot ℕ∞)) :
    let _ := K.realizationMulAction G
    IsEmpty (EquivariantMap G X K.Realization) :=
  K.isEmpty_equivariantMap_realization hconn (IsFreeSimplicialAction.isFreeAction_realization K G)
    hdim

/-- Formulation of `AbstractSimplicialComplex.isEmpty_equivariantMap_realization` using
`TopologicalSpace.IsNConnected d X`. -/
theorem isEmpty_equivariantMap_realization_of_isNConnected
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {V : Type*} (K : AbstractSimplicialComplex V) [MulAction G V] [K.IsSimplicialAction G]
    {d : ℕ} (hconn : TopologicalSpace.IsNConnected d X)
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization)
    (hdim : K.dimension ≤ (d : WithBot ℕ∞)) :
    let _ := K.realizationMulAction G
    IsEmpty (EquivariantMap G X K.Realization) := by
  rw [TopologicalSpace.isNConnected_iff] at hconn
  have hconn' : TopologicalSpace.IsConnBelow (d + 1) X := by
    rw [TopologicalSpace.isConnBelow_iff]
    refine ⟨hconn.1, fun x k hk ↦ hconn.2 k (Nat.lt_succ_iff.mp hk) x⟩
  exact K.isEmpty_equivariantMap_realization hconn' hfree hdim

/-- Dimension lower bound from Dold's theorem: if a continuous `G`-equivariant map `X → |K|`
exists for a nontrivial finite group `G`, a `d`-connected `G`-space `X`, and a simplicial complex
`K` on which `G` acts freely on `|K|`, then `K.dimension > d`. -/
theorem lt_dimension_of_equivariantMap_realization
    {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {V : Type*} (K : AbstractSimplicialComplex V) [MulAction G V] [K.IsSimplicialAction G]
    {d : ℕ} (hconn : TopologicalSpace.IsConnBelow (d + 1) X)
    (hfree : let _ := K.realizationMulAction G; IsFreeAction G K.Realization)
    (f : let _ := K.realizationMulAction G; EquivariantMap G X K.Realization) :
    (d : WithBot ℕ∞) < K.dimension :=
  not_le.mp fun hdim ↦ (K.isEmpty_equivariantMap_realization hconn hfree hdim).false f

end SimplicialDoldTheorems

/-! ### Positive Obstruction and Sharpness Witnesses -/

section SimplicialDoldWitnesses

/-- Diagonal left-multiplication action of `ℤ/2ℤ` on the vertices of the `n`-fold join
`(ℤ/2ℤ)^{*n}`. -/
@[instance_reducible]
def zmod2JoinMulAction (n : ℕ) :
    MulAction (Multiplicative (ZMod 2)) (Σ _ : Fin n, Multiplicative (ZMod 2)) where
  smul g v := ⟨v.1, g * v.2⟩
  one_smul v := by
    cases v
    simp only [HSMul.hSMul, SMul.smul, one_mul]
  mul_smul g₁ g₂ v := by
    cases v
    simp only [HSMul.hSMul, SMul.smul, mul_assoc]

/-- The diagonal left-multiplication action of `ℤ/2ℤ` on `(ℤ/2ℤ)^{*n}` is simplicial. -/
theorem zmod2Join_isSimplicialAction (n : ℕ) :
    let _ := zmod2JoinMulAction n
    (TauCeti.indexedJoin fun _ : Fin n ↦ Multiplicative (ZMod 2)).IsSimplicialAction
      (Multiplicative (ZMod 2)) := by
  let _ := zmod2JoinMulAction n
  refine ⟨fun g σ hσ ↦ ?_⟩
  rw [TauCeti.mem_indexedJoin_iff] at hσ ⊢
  refine ⟨hσ.1.map, fun v hv w hw hvw ↦ ?_⟩
  obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hv)
  obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
  exact congrArg (g • ·) (hσ.2 hv' hw' hvw)

/-- Left multiplication of any group `G` on itself is a simplicial action on the discrete
`0`-dimensional complex `⊥ : AbstractSimplicialComplex G`. -/
theorem bot_isSimplicialAction (G : Type*) [Group G] :
    (⊥ : AbstractSimplicialComplex G).IsSimplicialAction G :=
  ⟨fun g σ hσ ↦ by
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨g • v, by simp⟩⟩

/-- Positive obstruction witness (`d = 1`): there is no continuous `ℤ/2ℤ`-equivariant map from
the `1`-connected join `|(ℤ/2ℤ)^{*3}|` (`S²`) to the `0`-dimensional discrete `ℤ/2ℤ`-complex
`|⊥_{ℤ/2ℤ}|`. -/
theorem isEmpty_equivariantMap_indexedJoin_fin2_bot :
    let X := (TauCeti.indexedJoin fun _ : Fin 3 ↦ Multiplicative (ZMod 2)).Realization
    let _ := zmod2JoinMulAction 3
    have _ := zmod2Join_isSimplicialAction 3
    let _ := (TauCeti.indexedJoin fun _ : Fin 3 ↦ Multiplicative (ZMod 2)).realizationMulAction
      (Multiplicative (ZMod 2))
    let _ :=
      (TauCeti.indexedJoin fun _ : Fin 3 ↦ Multiplicative (ZMod 2)).continuousConstSMul_realization
        (Multiplicative (ZMod 2))
    let K := (⊥ : AbstractSimplicialComplex (Multiplicative (ZMod 2)))
    have _ := bot_isSimplicialAction (Multiplicative (ZMod 2))
    let _ := K.realizationMulAction (Multiplicative (ZMod 2))
    IsEmpty (EquivariantMap (Multiplicative (ZMod 2)) X K.Realization) := by
  let _ := zmod2JoinMulAction 3
  have _ := zmod2Join_isSimplicialAction 3
  let _ := (TauCeti.indexedJoin fun _ : Fin 3 ↦ Multiplicative (ZMod 2)).realizationMulAction
    (Multiplicative (ZMod 2))
  let _ :=
    (TauCeti.indexedJoin fun _ : Fin 3 ↦ Multiplicative (ZMod 2)).continuousConstSMul_realization
      (Multiplicative (ZMod 2))
  let K := (⊥ : AbstractSimplicialComplex (Multiplicative (ZMod 2)))
  have _ := bot_isSimplicialAction (Multiplicative (ZMod 2))
  let _ := K.realizationMulAction (Multiplicative (ZMod 2))
  have hfree : IsFreeAction (Multiplicative (ZMod 2)) K.Realization := by
    refine IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer K
      (Multiplicative (ZMod 2)) fun g σ hσ hmap ↦ ?_
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    have hv : g • v ∈ ({v} : Finset (Multiplicative (ZMod 2))) :=
      hmap ▸ Finset.mem_map.mpr ⟨v, Finset.mem_singleton_self v, rfl⟩
    exact mul_eq_right.mp (Finset.mem_singleton.mp hv)
  have hconn : TopologicalSpace.IsConnBelow 2
      (TauCeti.indexedJoin fun _ : Fin 3 ↦ Multiplicative (ZMod 2)).Realization :=
    TopologicalSpace.isConnBelow_indexedJoin_realization (by omega) _
  have hdim : K.dimension ≤ (1 : WithBot ℕ∞) := by
    rw [AbstractSimplicialComplex.dimension_le_iff]
    intro σ hσ
    obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
    simp
  exact K.isEmpty_equivariantMap_realization hconn hfree hdim

/-- Sharpness witness in target dimension (`dim = d + 1`): when the target dimension equals `d + 1`,
`EquivariantMap` from `|(ℤ/2ℤ)^{*3}|` to `|(ℤ/2ℤ)^{*3}|` is nonempty via the identity map. -/
theorem nonempty_equivariantMap_indexedJoin_fin2_self :
    let X := (TauCeti.indexedJoin fun _ : Fin 3 ↦ Multiplicative (ZMod 2)).Realization
    let _ := zmod2JoinMulAction 3
    have _ := zmod2Join_isSimplicialAction 3
    let _ := (TauCeti.indexedJoin fun _ : Fin 3 ↦ Multiplicative (ZMod 2)).realizationMulAction
      (Multiplicative (ZMod 2))
    Nonempty (EquivariantMap (Multiplicative (ZMod 2)) X X) :=
  let _ := zmod2JoinMulAction 3
  have _ := zmod2Join_isSimplicialAction 3
  let _ := (TauCeti.indexedJoin fun _ : Fin 3 ↦ Multiplicative (ZMod 2)).realizationMulAction
    (Multiplicative (ZMod 2))
  ⟨EquivariantMap.id _ _⟩

/-- Sharpness witness in domain connectivity (`0`-connected only): when the domain has
connectivity strictly below `d`, `|(ℤ/2ℤ)^{*1}| = S⁰` maps equivariantly to the `0`-dimensional
discrete complex `|⊥_{ℤ/2ℤ}|`. -/
theorem nonempty_equivariantMap_indexedJoin_fin1_bot :
    let X := (TauCeti.indexedJoin fun _ : Fin 1 ↦ Multiplicative (ZMod 2)).Realization
    let _ := zmod2JoinMulAction 1
    have _ := zmod2Join_isSimplicialAction 1
    let _ := (TauCeti.indexedJoin fun _ : Fin 1 ↦ Multiplicative (ZMod 2)).realizationMulAction
      (Multiplicative (ZMod 2))
    let K := (⊥ : AbstractSimplicialComplex (Multiplicative (ZMod 2)))
    have _ := bot_isSimplicialAction (Multiplicative (ZMod 2))
    let _ := K.realizationMulAction (Multiplicative (ZMod 2))
    Nonempty (EquivariantMap (Multiplicative (ZMod 2)) X K.Realization) := by
  classical
  let _ := zmod2JoinMulAction 1
  have _ := zmod2Join_isSimplicialAction 1
  let _ :=
    (TauCeti.indexedJoin fun _ : Fin 1 ↦ Multiplicative (ZMod 2)).realizationMulAction
      (Multiplicative (ZMod 2))
  let K := (⊥ : AbstractSimplicialComplex (Multiplicative (ZMod 2)))
  have _ := bot_isSimplicialAction (Multiplicative (ZMod 2))
  let _ := K.realizationMulAction (Multiplicative (ZMod 2))
  let φ : PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.indexedJoin fun _ : Fin 1 ↦ Multiplicative (ZMod 2)).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex :=
    { toFun := Sigma.snd
      map_face' := fun {σ} hσ ↦ by
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.mem_indexedJoin_iff] at hσ
        obtain ⟨⟨i₀, g₀⟩, hv⟩ := hσ.1
        have hsub : σ = {⟨i₀, g₀⟩} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hv, fun ⟨j, h⟩ hj ↦ hσ.2 hj hv (Fin.fin_one_eq_zero j ▸ Fin.fin_one_eq_zero i₀ ▸ rfl)⟩
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, hsub,
          Finset.image_singleton]
        exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨g₀, rfl⟩ }
  refine ⟨⟨φ.realizationMap, fun g x ↦ Subtype.ext ?_⟩⟩
  rw [realizationMulAction_smul_val K g,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    realizationMulAction_smul_val
      (TauCeti.indexedJoin fun _ : Fin 1 ↦ Multiplicative (ZMod 2)) g,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

end SimplicialDoldWitnesses

end AbstractSimplicialComplex

end
