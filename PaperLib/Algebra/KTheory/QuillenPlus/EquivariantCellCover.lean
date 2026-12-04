/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.CellAttachment
public import TauCeti.AlgebraicTopology.ClassifyingSpace.CWComplex
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Constructions.Basic

import TauCeti.AlgebraicTopology.Cellular.Boundary
import TauCeti.AlgebraicTopology.ClassifyingSpace.Cellular
import TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.CWComplex.Abstract.OpenCell
import TauCeti.Topology.Covering.Pullback
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Regular Pullback Covers, Cell-Attachment Relative Homology, and Equivariant `2`-Cell Covers

Develops the covering-space and cellular-homology infrastructure underlying two-stage cell
attachments such as Quillen's topological plus construction:

1. **Classifying Maps and Regular Pullback Covers**: Every path-connected Hausdorff space
   `X : TopCat.{0}` of CW type and normal subgroup `P ⊴ FundamentalGroup X x₀` admit a map
   `f : C(X, B(π₁(X, x₀) / P))` inducing a surjection on `π₁` with kernel `P`
   (`exists_map_classifyingSpace_quotient`). Pulling back `classifyingSpaceProj G` along `f`
   yields a path-connected Hausdorff regular `G`-cover `PullbackCover f` with `π₁`-image `P`
   (`isQuotientCoveringMap_pullbackCover_fst`, `pullbackCover_pathConnected_and_range`).
2. **Relative Integral Singular Homology of `(n + 1)`-Cell Attachments**: Identifies the pair
   `cellAttachmentPair φ = (X ∪_φ e^{n+1}, X)` with the skeletal pair of the attached-cell
   relative CW complex, giving vanishing outside degree `n + 1`
   (`isZero_singularHomology_cellAttachmentPair_of_ne`), the free basis isomorphism
   `cellAttachmentPairHomologyIso φ` on `H_{n+1}(X ∪_φ e^{n+1}, X; ℤ) ≅ ∐_ι ℤ`, and the
   connecting morphism formula `ι_cellAttachmentPairHomologyIso_inv_comp_δ_apply_one`.
3. **Equivariant `2`-Cell Attachments over Quotient Covering Maps**: Lifting attaching circles
   `φ₀ : ι → (S¹ ⟶ E)` across a `G`-quotient covering map `pX : E ⟶ B` to the `G × ι`
   translates `φLift (g, i) = g • φ₀ i` produces a `G`-quotient covering map
   `EquivTwoCellCover.proj : E ∪ e² ⟶ B ∪ e²` (`isQuotientCoveringMap_proj`) whose pair map
   sends the `(1, i)`-cell generator to the `i`-cell generator on `H₂(-, -; ℤ)`
   (`EquivTwoCellCover.projPair_homology_one`).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 1.3, 2.2, and 4.2.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics, Vol. 145, American Mathematical Society, 2013, Chapter IV, Section 1.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Topology Topology.RelCWComplex
open scoped Topology.Homotopy unitInterval

namespace PaperLib.Algebra.KTheory.QuillenPlus.EquivariantCellCover

/-! ### 1. Classifying Maps and Regular Pullback Covers -/

section PullbackCover

private lemma mapOfEq_fundamentalGroupMulEquivOfPath {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (f : C(A, B)) {a₀ a₁ : A} {b₁ : B} (hb : f a₁ = b₁)
    (p : Path a₀ a₁) (u : FundamentalGroup A a₀) :
    FundamentalGroup.mapOfEq f hb (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath ((p.map f.continuous).cast rfl hb.symm)
        (FundamentalGroup.map f a₀ u) := by
  subst hb
  rw [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  rfl

/-- Every path-connected Hausdorff space `X : TopCat.{0}` of CW type admits a continuous map into
the Milnor classifying space `B(π₁(X, x₀) ⧸ P)` inducing a surjection on `π₁` with kernel
`P`. -/
theorem exists_map_classifyingSpace_quotient (X : TopCat.{0}) [PathConnectedSpace X]
    [T2Space X] [TauCeti.CWType X] (x₀ : X) (P : Subgroup (FundamentalGroup X x₀)) [P.Normal] :
    ∃ f : C(X, TauCeti.classifyingSpace (FundamentalGroup X x₀ ⧸ P)),
      Function.Surjective (FundamentalGroup.map f x₀) ∧
        (FundamentalGroup.map f x₀).ker = P := by
  let π := FundamentalGroup X x₀
  let G := π ⧸ P
  let ev : FreeGroup π →* π := FreeGroup.lift id
  have hev : Function.Surjective ev := fun g ↦ ⟨FreeGroup.of g, FreeGroup.lift_apply_of⟩
  let pres :=
    Group.Presentation.ofFreeGroupHom ev hev ev.ker (Subgroup.normalClosure_eq_self _).symm
  let K := TauCeti.cellularClassifyingSpace pres.rel
  let k₀ := TauCeti.cellularClassifyingSpaceBasepoint pres.rel
  let eK : FundamentalGroup K k₀ ≃* π :=
    (TauCeti.cellularClassifyingSpaceFundamentalGroupMulEquiv pres.rel).trans
      pres.presentedGroupEquiv
  let Z := TauCeti.killHomotopyGroups 2 X x₀
  let j : X ⟶ Z := TauCeti.killHomotopyGroupsIncl 2 X x₀
  let eZ : π ≃* FundamentalGroup Z (j x₀) :=
    TauCeti.killHomotopyGroupsFundamentalGroupMulEquiv 2 X x₀ one_lt_two
  have hZ_k1 := TauCeti.isEilenbergMacLaneSpaceOne_killHomotopyGroups X x₀
  have hZ_h : ∀ k, 2 ≤ k → Subsingleton (π_ k Z (j x₀)) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hZ_k1.isAspherical.subsingleton_homotopyGroup m
  obtain ⟨b, hb₀, hbπ⟩ :=
    TauCeti.exists_mapOfEq_cellularClassifyingSpace pres.rel hZ_h (eK.trans eZ).toMonoidHom
  have hK_asph :=
    (TauCeti.isEilenbergMacLaneSpaceOne_cellularClassifyingSpace pres.rel).isAspherical
  have hb_we : b.IsWeakHomotopyEquivalence :=
    (hK_asph.isWeakHomotopyEquivalence_iff hZ_k1.isAspherical hb₀).2
      (hbπ ▸ (eK.trans eZ).bijective)
  obtain ⟨g, ⟨H⟩⟩ := hb_we.exists_comp_homotopic j.hom
  let hBG_k1 := TauCeti.isEilenbergMacLaneSpaceOne_classifyingSpace G
  have hBG_h : ∀ k, 2 ≤ k → Subsingleton (π_ k (TauCeti.classifyingSpace G)
      (TauCeti.classifyingSpaceBasepoint G)) := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact hBG_k1.isAspherical.subsingleton_homotopyGroup m
  let qHom : FundamentalGroup K k₀ →*
      FundamentalGroup (TauCeti.classifyingSpace G) (TauCeti.classifyingSpaceBasepoint G) :=
    (TauCeti.classifyingSpaceFundamentalGroupMulEquiv G).symm.toMonoidHom.comp
      ((QuotientGroup.mk' P).comp eK.toMonoidHom)
  obtain ⟨h, hh₀, hhπ⟩ :=
    TauCeti.exists_mapOfEq_cellularClassifyingSpace pres.rel hBG_h qHom
  let f : C(X, TauCeti.classifyingSpace G) := h.comp g
  have hK_pc : PathConnectedSpace K := hK_asph.pathConnectedSpace
  let β : Path (g x₀) k₀ := PathConnectedSpace.somePath (g x₀) k₀
  let α : Path (b (g x₀)) (j x₀) := H.evalAt x₀
  let ω : Path (j x₀) (j x₀) := ((β.map b.continuous).symm.cast hb₀.symm rfl).trans α
  let c : π := eZ.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω))
  have h_key : ∀ γ : π,
      TauCeti.classifyingSpaceFundamentalGroupMulEquiv G
        (FundamentalGroup.fundamentalGroupMulEquivOfPath ((β.map h.continuous).cast rfl hh₀.symm)
          (FundamentalGroup.map f x₀ γ)) =
        QuotientGroup.mk (c⁻¹ * γ * c) := fun γ ↦ by
    let g' := FundamentalGroup.fundamentalGroupMulEquivOfPath β (FundamentalGroup.map g x₀ γ)
    have hbg : FundamentalGroup.mapOfEq b hb₀ g' =
        FundamentalGroup.fundamentalGroupMulEquivOfPath
          ((β.map b.continuous).cast rfl hb₀.symm)
          (FundamentalGroup.map (b.comp g) x₀ γ) := by
      simpa [g', FundamentalGroup.map_comp] using
        mapOfEq_fundamentalGroupMulEquivOfPath b hb₀ β (FundamentalGroup.map g x₀ γ)
    have hbg_eq :
        FundamentalGroup.fundamentalGroupMulEquivOfPath ω (FundamentalGroup.mapOfEq b hb₀ g') =
          FundamentalGroup.map j.hom x₀ γ := by
      rw [hbg]
      dsimp only [ω]
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, MulEquiv.trans_apply,
        show ((β.map b.continuous).symm.cast hb₀.symm rfl) =
          ((β.map b.continuous).cast rfl hb₀.symm).symm from by ext t; rfl,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_symm, MulEquiv.symm_apply_apply]
      exact H.fundamentalGroupMulEquivOfPath_evalAt_map x₀ γ
    have hconj : eZ c * eZ (eK g') * (eZ c)⁻¹ = eZ γ := by
      have h1 : FundamentalGroup.fundamentalGroupMulEquivOfPath ω (eZ (eK g')) = eZ γ := by
        have hbg' : FundamentalGroup.mapOfEq b hb₀ g' = eZ (eK g') := by rw [hbπ]; rfl
        have hj' : FundamentalGroup.map j.hom x₀ γ = eZ γ := by
          rw [TauCeti.killHomotopyGroupsFundamentalGroupMulEquiv_apply,
            FundamentalGroup.mapOfEq_rfl]
        rwa [hbg', hj'] at hbg_eq
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_conj, MulAut.conj_apply] at h1
      simpa [c] using h1
    have heKg' : eK g' = c⁻¹ * γ * c := eZ.injective <| by
      rw [map_mul, map_mul, map_inv]
      calc eZ (eK g') = (eZ c)⁻¹ * (eZ c * eZ (eK g') * (eZ c)⁻¹) * eZ c := by group
        _ = (eZ c)⁻¹ * eZ γ * eZ c := by rw [hconj]
    have hhf :
        FundamentalGroup.fundamentalGroupMulEquivOfPath ((β.map h.continuous).cast rfl hh₀.symm)
          (FundamentalGroup.map f x₀ γ) = qHom g' := by
      rw [← hhπ]
      simpa [f, g', FundamentalGroup.map_comp] using
        (mapOfEq_fundamentalGroupMulEquivOfPath h hh₀ β (FundamentalGroup.map g x₀ γ)).symm
    rw [hhf]
    simp only [qHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply,
      QuotientGroup.mk'_apply, heKg']
  let eOut : FundamentalGroup (TauCeti.classifyingSpace G) (f x₀) ≃* G :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((β.map h.continuous).cast rfl hh₀.symm)).trans
      (TauCeti.classifyingSpaceFundamentalGroupMulEquiv G)
  refine ⟨f, fun y ↦ ?_, ?_⟩
  · obtain ⟨γ₀, hγ₀⟩ := QuotientGroup.mk_surjective (eOut y)
    refine ⟨c * γ₀ * c⁻¹, eOut.injective ?_⟩
    have hk := h_key (c * γ₀ * c⁻¹)
    change TauCeti.classifyingSpaceFundamentalGroupMulEquiv G
      (FundamentalGroup.fundamentalGroupMulEquivOfPath ((β.map h.continuous).cast rfl hh₀.symm)
        (FundamentalGroup.map f x₀ (c * γ₀ * c⁻¹))) = eOut y
    rw [hk, show c⁻¹ * (c * γ₀ * c⁻¹) * c = γ₀ by group, hγ₀]
  · ext γ
    rw [MonoidHom.mem_ker, ← eOut.map_eq_one_iff]
    have hOut :
        eOut (FundamentalGroup.map f x₀ γ) = QuotientGroup.mk (c⁻¹ * γ * c) := h_key γ
    rw [hOut, QuotientGroup.eq_one_iff]
    exact ⟨fun hmem ↦ by simpa [mul_assoc] using (inferInstance : P.Normal).conj_mem _ hmem c,
      fun hmem ↦ by simpa [mul_assoc] using (inferInstance : P.Normal).conj_mem _ hmem c⁻¹⟩

variable {X : TopCat.{0}} {G : Type} [Group G]

/-- The pullback of the universal principal `G`-bundle `EG → BG` along a continuous map
`f : C(X, BG)`. -/
abbrev PullbackCover (f : C(X, TauCeti.classifyingSpace G)) : Type :=
  Function.Pullback f (TauCeti.classifyingSpaceProj G)

/-- Fibrewise `G`-action on `PullbackCover f` inherited from `universalGSpace G`. -/
@[expose, instance_reducible]
def pullbackCoverMulAction (f : C(X, TauCeti.classifyingSpace G)) :
    MulAction G (PullbackCover f) where
  smul g p := ⟨(p.1.1, g • p.1.2), by
    change f p.1.1 = TauCeti.classifyingSpaceProj G (g • p.1.2)
    rw [TauCeti.classifyingSpaceProj_smul]; exact p.2⟩
  one_smul p := Subtype.ext (Prod.ext rfl (one_smul G p.1.2))
  mul_smul g h p := Subtype.ext (Prod.ext rfl (mul_smul g h p.1.2))

/-- The fibrewise `G`-action on `PullbackCover f` acts by continuous maps. -/
theorem pullbackCover_continuousConstSMul (f : C(X, TauCeti.classifyingSpace G)) :
    let := pullbackCoverMulAction f
    ContinuousConstSMul G (PullbackCover f) := by
  let := pullbackCoverMulAction f
  exact ⟨fun g ↦ Continuous.subtype_mk
    (Function.Pullback.continuous_fst.prodMk
      ((continuous_const_smul g).comp Function.Pullback.continuous_snd)) _⟩

/-- The projection `PullbackCover f → X` is a `G`-quotient covering map. -/
theorem isQuotientCoveringMap_pullbackCover_fst (f : C(X, TauCeti.classifyingSpace G)) :
    let := pullbackCoverMulAction f
    IsQuotientCoveringMap (Function.Pullback.fst : PullbackCover f → X) G := by
  let := pullbackCoverMulAction f
  let := pullbackCover_continuousConstSMul f
  have hcovG := (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G).isCoveringMap
  have hcov : IsCoveringMap (Function.Pullback.fst : PullbackCover f → X) :=
    hcovG.pullback_fst f.continuous
  have hsurj : Function.Surjective (Function.Pullback.fst : PullbackCover f → X) := fun x ↦ by
    obtain ⟨e, he⟩ := TauCeti.classifyingSpaceProj_surjective G (f x)
    exact ⟨⟨(x, e), he.symm⟩, rfl⟩
  refine
    { toIsQuotientMap := hcov.isQuotientMap hsurj
      continuous_const_smul := continuous_const_smul
      apply_eq_iff_mem_orbit := fun {p₁ p₂} ↦
        ⟨fun hfst ↦ ?_, fun ⟨_, h⟩ ↦ h ▸ rfl⟩
      disjoint := fun p ↦ ?_ }
  · have hproj :
        TauCeti.classifyingSpaceProj G p₁.1.2 = TauCeti.classifyingSpaceProj G p₂.1.2 :=
      p₁.2.symm.trans ((congrArg f hfst).trans p₂.2)
    obtain ⟨g, hg⟩ := TauCeti.classifyingSpaceProj_eq_iff.mp hproj
    exact ⟨g, Subtype.ext (Prod.ext hfst.symm hg)⟩
  · obtain ⟨V, hV, hVdisj⟩ :=
      (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G).disjoint p.1.2
    refine ⟨Function.Pullback.snd ⁻¹' V,
      Function.Pullback.continuous_snd.continuousAt.preimage_mem_nhds hV, ?_⟩
    rintro g ⟨_, ⟨r, hr, rfl⟩, hq⟩
    exact hVdisj g ⟨g • r.1.2, ⟨r.1.2, hr, rfl⟩, hq⟩

/-- The total space of a quotient covering map over a Hausdorff base is Hausdorff. -/
theorem t2Space_of_isQuotientCoveringMap {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [T2Space B] {H : Type*} [Group H] [MulAction H E] {p : E → B}
    (hp : IsQuotientCoveringMap p H) : T2Space E := by
  refine ⟨fun x y hne ↦ ?_⟩
  by_cases hpx : p x = p y
  · obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hpx
    have hg : g ≠ 1 := fun h1 ↦ hne (by simp [h1])
    obtain ⟨V₀, hV₀, hV₀d⟩ := hp.disjoint y
    obtain ⟨V, hVV₀, hVopen, hyV⟩ := mem_nhds_iff.1 hV₀
    let U : Set E := (fun z : E ↦ g⁻¹ • z) ⁻¹' V
    have hUopen : IsOpen U := hVopen.preimage (hp.continuous_const_smul g⁻¹)
    have hxU : g • y ∈ U := by simpa [U] using hyV
    refine ⟨U, V, hUopen, hVopen, hxU, hyV, Set.disjoint_left.2 fun z hzU hzV ↦ hg ?_⟩
    exact hV₀d g ⟨z, ⟨g⁻¹ • z, hVV₀ hzU, by simp⟩, hVV₀ hzV⟩
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hpx
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.continuous, hV.preimage hp.continuous, hx, hy,
      hd.preimage p⟩

private lemma pullbackCover_monodromy_snd (f : C(X, TauCeti.classifyingSpace G)) {x₀ : X}
    (e₀ : PullbackCover f) (he₀ : e₀.1.1 = x₀) (γ : FundamentalGroup X x₀) :
    let hp := (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G).isCoveringMap
    let hpf := hp.pullback_fst f.continuous
    ((hpf.monodromy γ.toPath ⟨e₀, he₀⟩ : PullbackCover f).1.2) =
      (hp.monodromy (FundamentalGroup.map f x₀ γ).toPath
        ⟨e₀.1.2, e₀.2.symm.trans (congrArg f he₀)⟩ : TauCeti.universalGSpace G) := by
  intro hp hpf
  obtain ⟨p, hp_eq⟩ := Quotient.exists_rep γ.toPath
  have hγ : γ.toPath = Path.Homotopic.Quotient.mk p := hp_eq.symm
  let Γ : C(I, PullbackCover f) := hpf.liftPath p e₀ (p.source.trans he₀.symm)
  let Γ' : C(I, TauCeti.universalGSpace G) :=
    (⟨Function.Pullback.snd, Function.Pullback.continuous_snd⟩ :
      C(PullbackCover f, TauCeti.universalGSpace G)).comp Γ
  have h1 : (hpf.monodromy γ.toPath ⟨e₀, he₀⟩ : PullbackCover f) = Γ 1 := by
    rw [hγ]; exact hpf.coe_monodromy_mk p ⟨e₀, he₀⟩
  have hmap : (FundamentalGroup.map f x₀ γ).toPath =
      Path.Homotopic.Quotient.mk (p.map f.continuous) := by
    change (FundamentalGroup.map f x₀ γ).asHom = _
    rw [FundamentalGroup.map_apply_asHom]
    change γ.toPath.map f = _
    rw [hγ]; rfl
  have h2 :
      (hp.monodromy (FundamentalGroup.map f x₀ γ).toPath
        ⟨e₀.1.2, e₀.2.symm.trans (congrArg f he₀)⟩ :
          TauCeti.universalGSpace G) = Γ' 1 := by
    rw [hmap]
    refine hp.monodromy_eq_apply_one (Γ := Γ') ?_ ?_
    · funext t
      have ht := congrFun (hpf.liftPath_lifts p e₀ (p.source.trans he₀.symm)) t
      simp only [Function.comp_apply, Γ', ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      change TauCeti.classifyingSpaceProj G (Γ t).1.2 = f (p t)
      rw [← (Γ t).2]
      exact congrArg f ht
    · simp only [Γ', ContinuousMap.comp_apply, ContinuousMap.coe_mk, Γ]
      rw [hpf.liftPath_zero]
      rfl
  rw [h1, h2]
  rfl

/-- If `f : C(X, BG)` induces a surjection on `π₁(X, x₀)`, then `PullbackCover f` is
path-connected and the `π₁`-image of `PullbackCover f → X` equals `ker(π₁(f))`. -/
theorem pullbackCover_pathConnected_and_range [PathConnectedSpace X]
    (f : C(X, TauCeti.classifyingSpace G)) {x₀ : X}
    (hf_surj : Function.Surjective (FundamentalGroup.map f x₀))
    (e₀ : PullbackCover f) (he₀ : e₀.1.1 = x₀) :
    PathConnectedSpace (PullbackCover f) ∧
      (FundamentalGroup.mapOfEq
        ⟨(Function.Pullback.fst : PullbackCover f → X), Function.Pullback.continuous_fst⟩
        he₀).range = (FundamentalGroup.map f x₀).ker := by
  let hp := (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G).isCoveringMap
  let hpf := hp.pullback_fst f.continuous
  have h_eq : ∀ γ : FundamentalGroup X x₀,
      hpf.monodromy γ.toPath ⟨e₀, he₀⟩ = ⟨e₀, he₀⟩ ↔
        FundamentalGroup.map f x₀ γ = 1 := fun γ ↦ by
    have hsnd := pullbackCover_monodromy_snd f e₀ he₀ γ
    constructor
    · intro hfix
      have hfix' : hp.monodromy (FundamentalGroup.map f x₀ γ).toPath
          ⟨e₀.1.2, e₀.2.symm.trans (congrArg f he₀)⟩ =
          ⟨e₀.1.2, e₀.2.symm.trans (congrArg f he₀)⟩ :=
        Subtype.ext (hsnd.symm.trans (congrArg (fun q : _ ↦ q.1.1.2) hfix))
      obtain ⟨δ, hδ⟩ := (hp.monodromy_eq_self_iff_mem_range
        ⟨e₀.1.2, e₀.2.symm.trans (congrArg f he₀)⟩
        (FundamentalGroup.map f x₀ γ)).1 hfix'
      have _ : Subsingleton (FundamentalGroup (TauCeti.universalGSpace G) e₀.1.2) := inferInstance
      rw [← hδ, Subsingleton.elim δ 1, map_one]
    · intro h1
      refine Subtype.ext (Subtype.ext (Prod.ext
        ((hpf.monodromy γ.toPath ⟨e₀, he₀⟩).2.trans he₀.symm) ?_))
      rw [hsnd, h1]
      change (hp.monodromy (Path.Homotopic.Quotient.refl _) _ : TauCeti.universalGSpace G) = _
      rw [hp.monodromy_refl]; rfl
  refine ⟨?_, ?_⟩
  · rw [hpf.pathConnectedSpace_iff x₀]
    let := hpf.fundamentalGroupMulAction x₀
    refine ⟨⟨⟨e₀, he₀⟩⟩, ⟨fun a b ↦ ?_⟩⟩
    obtain ⟨δ, hδ⟩ := hp.exists_monodromy_eq
      ⟨a.1.1.2, a.1.2.symm.trans (congrArg f a.2)⟩
      ⟨b.1.1.2, b.1.2.symm.trans (congrArg f b.2)⟩
    obtain ⟨γ, hγ⟩ := hf_surj δ
    refine ⟨γ, Subtype.ext (Subtype.ext (Prod.ext
      ((hpf.monodromy γ.toPath a).2.trans b.2.symm) ?_))⟩
    change (hpf.monodromy γ.toPath a : PullbackCover f).1.2 = b.1.1.2
    rw [pullbackCover_monodromy_snd f a.1 a.2 γ, hγ]
    exact congrArg Subtype.val hδ
  · ext γ
    rw [MonoidHom.mem_ker, ← h_eq γ, hpf.monodromy_eq_self_iff_mem_range ⟨e₀, he₀⟩ γ]

end PullbackCover

/-! ### 2. Relative Integral Singular Homology of `(n + 1)`-Cell Attachments -/

section CellAttachmentHomology

variable {X : TopCat.{0}} {ι : Type} {n : ℕ}

/-- The topological pair `(cellAttachment φ, X)` determined by attaching `(n + 1)`-cells. -/
abbrev cellAttachmentPair (φ : ι → (TopCat.diskBoundary.{0} (n + 1) ⟶ X)) : TopPair.{0} :=
  TopPair.of (TauCeti.cellAttachmentIncl φ)
    (TauCeti.isClosedEmbedding_cellAttachmentIncl φ).isEmbedding

/-- Characteristic map of the `i`-th attached cell, as a morphism of topological pairs
`(𝔻^{n+1}, Sⁿ) ⟶ (cellAttachment φ, X)`. -/
@[expose]
def cellAttachmentDiskPairMap (φ : ι → (TopCat.diskBoundary.{0} (n + 1) ⟶ X)) (i : ι) :
    TauCeti.diskBoundaryPair.{0} (n + 1) ⟶ cellAttachmentPair φ :=
  TopPair.ofHom (TauCeti.cellAttachmentCell φ i) (φ i) (TauCeti.cellAttachment_boundary φ i)

@[instance_reducible]
private def cellAttachmentPair_relCW
    (φ : ι → (TopCat.diskBoundary.{0} (n + 1) ⟶ X)) :
    RelCWComplex (Set.univ : Set (TauCeti.cellAttachment φ))
      (Set.range (TauCeti.cellAttachmentIncl φ)) :=
  (TauCeti.cellAttachmentAttachCells φ).toRelativeCWComplex.toRelCWComplex

attribute [local instance] cellAttachmentPair_relCW

private def cellAttachmentPairIsoSkeleton [T2Space X]
    (φ : ι → (TopCat.diskBoundary.{0} (n + 1) ⟶ X)) :
    cellAttachmentPair φ ≅
      TauCeti.skeletonPair (Set.univ : Set (TauCeti.cellAttachment φ)) (n + 1) := by
  have hD : (skeletonLT (Set.univ : Set (TauCeti.cellAttachment φ)) ((n + 1 : ℕ) : ℕ∞) :
      Set (TauCeti.cellAttachment φ)) = Set.range (TauCeti.cellAttachmentIncl φ) :=
    (TauCeti.cellAttachmentAttachCells φ).skeletonLT_toRelCWComplex le_rfl
  have hY : (skeletonLT (Set.univ : Set (TauCeti.cellAttachment φ)) ((n + 2 : ℕ) : ℕ∞) :
      Set (TauCeti.cellAttachment φ)) = Set.univ :=
    TauCeti.skeletonLT_eq_complex_of_isEmpty_cell _ (n + 2) fun m hm ↦
      (TauCeti.cellAttachmentAttachCells φ).isEmpty_cell_toRelCWComplex (by omega)
  let eSnd : X ≅ TauCeti.skeletonObj (Set.univ : Set (TauCeti.cellAttachment φ)) (n + 1) :=
    TopCat.isoOfHomeo
      ((TauCeti.isClosedEmbedding_cellAttachmentIncl φ).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hD.symm))
  let eFst : TauCeti.cellAttachment φ ≅
      TauCeti.skeletonObj (Set.univ : Set (TauCeti.cellAttachment φ)) (n + 2) :=
    TopCat.isoOfHomeo ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hY.symm))
  exact
    { hom := TopPair.ofHom eFst.hom eSnd.hom (by ext x; rfl)
      inv := TopPair.ofHom eFst.inv eSnd.inv (by
        ext x; exact congrArg Subtype.val (ConcreteCategory.congr_hom eSnd.inv_hom_id x))
      hom_inv_id := TopPair.hom_ext_of_fst _ (by ext x; rfl)
      inv_hom_id := TopPair.hom_ext_of_fst _ (by ext x; rfl) }

/-- Relative integral singular homology of `(cellAttachment φ, X)` vanishes outside degree
`n + 1`. -/
theorem isZero_singularHomology_cellAttachmentPair_of_ne [T2Space X] {k : ℕ}
    (φ : ι → (TopCat.diskBoundary.{0} (n + 1) ⟶ X)) (hk : k ≠ n + 1) :
    IsZero ((cellAttachmentPair φ).singularHomology (ModuleCat.of ℤ ℤ) k) := by
  have hz := TauCeti.isZero_singularHomology_skeletonPair_of_ne
    (Set.univ : Set (TauCeti.cellAttachment φ)) (ModuleCat.of ℤ ℤ) (n := n + 1) (k := k) hk
  exact hz.of_iso
    (TopPair.singularHomologyMapIso (ModuleCat.of ℤ ℤ) (cellAttachmentPairIsoSkeleton φ) k)

/-- Relative integral singular homology `H_{n+1}(cellAttachment φ, X; ℤ)` is free on the attached
cells `ι`. -/
def cellAttachmentPairHomologyIso [T2Space X]
    (φ : ι → (TopCat.diskBoundary.{0} (n + 1) ⟶ X)) :
    (cellAttachmentPair φ).singularHomology (ModuleCat.of ℤ ℤ) (n + 1) ≅
      ∐ fun _ : ι ↦ ModuleCat.of ℤ ℤ :=
  (SSetPair.homologyFunctor (ModuleCat.of ℤ ℤ) (n + 1)).mapIso
      (TopPair.toSSetPair.mapIso (cellAttachmentPairIsoSkeleton φ)) ≪≫
    TauCeti.cellularChainGroupIso (Set.univ : Set (TauCeti.cellAttachment φ))
      (ModuleCat.of ℤ ℤ) (n + 1) ≪≫
    Sigma.reindex (show cell (Set.univ : Set (TauCeti.cellAttachment φ)) (n + 1) ≃ ι from
      (TauCeti.cellAttachmentAttachCells φ).cellToRelCWComplexEquiv)
      (fun _ : ι ↦ ModuleCat.of ℤ ℤ)

/-- The `i`-th summand of `(cellAttachmentPairHomologyIso φ).inv` is induced by the `i`-th
characteristic pair map `(𝔻^{n+1}, Sⁿ) ⟶ (cellAttachment φ, X)`. -/
theorem ι_cellAttachmentPairHomologyIso_inv [T2Space X]
    (φ : ι → (TopCat.diskBoundary.{0} (n + 1) ⟶ X)) (i : ι) :
    Sigma.ι (fun _ : ι ↦ ModuleCat.of ℤ ℤ) i ≫ (cellAttachmentPairHomologyIso φ).inv =
      (TauCeti.singularHomologyDiskBoundaryPairIso (ModuleCat.of ℤ ℤ) (n + 1)).inv ≫
        TopPair.singularHomologyMap (cellAttachmentDiskPairMap φ i)
          (ModuleCat.of ℤ ℤ) (n + 1) := by
  let e : cell (Set.univ : Set (TauCeti.cellAttachment φ)) (n + 1) ≃ ι :=
    (TauCeti.cellAttachmentAttachCells φ).cellToRelCWComplexEquiv
  have hchar : cellAttachmentDiskPairMap φ i ≫ (cellAttachmentPairIsoSkeleton φ).hom =
      TauCeti.characteristicCellPairMap
        (Set.univ : Set (TauCeti.cellAttachment φ)) (e.symm i) := by
    refine TopPair.hom_ext_of_fst _ ?_
    ext z; apply Subtype.ext
    have h2 := TauCeti.coe_characteristicCellPairMap_fst_apply
      (Set.univ : Set (TauCeti.cellAttachment φ)) (e.symm i) z
    have h3 := (TauCeti.cellAttachmentAttachCells φ).map_cellToRelCWComplexEquiv_symm i
      (TauCeti.diskHomeomorphClosedBall (n + 1) z)
    rw [Homeomorph.symm_apply_apply (TauCeti.diskHomeomorphClosedBall (n + 1)) z,
      TauCeti.cellAttachmentAttachCells_cell] at h3
    have hball : ((TauCeti.diskHomeomorphClosedBall (n + 1) z : _) : _) =
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).unitBallHomeomorph z.down.1 :=
      TauCeti.coe_diskHomeomorphClosedBall_apply z
    have h23 :=
      h2.trans ((congrArg (fun x ↦ (map (n + 1) (e.symm i) x : _)) hball.symm).trans h3)
    exact h23.symm
  unfold cellAttachmentPairHomologyIso
  simp only [Iso.trans_inv]
  have hre : Sigma.ι (fun _ : ι ↦ ModuleCat.of ℤ ℤ) i ≫
      (Sigma.reindex e (fun _ : ι ↦ ModuleCat.of ℤ ℤ)).inv =
      Sigma.ι (fun _ ↦ ModuleCat.of ℤ ℤ) (e.symm i) := by
    have h := Sigma.ι_reindex_hom e (fun _ : ι ↦ ModuleCat.of ℤ ℤ) (e.symm i)
    rw [e.apply_symm_apply] at h
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  rw [← Category.assoc, ← Category.assoc, hre, Category.assoc,
    TauCeti.ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap_assoc]
  congr 1
  rw [← hchar]
  have hcomp : TopPair.singularHomologyMap
      (cellAttachmentDiskPairMap φ i ≫ (cellAttachmentPairIsoSkeleton φ).hom)
      (ModuleCat.of ℤ ℤ) (n + 1) =
      TopPair.singularHomologyMap (cellAttachmentDiskPairMap φ i)
          (ModuleCat.of ℤ ℤ) (n + 1) ≫
        ((SSetPair.homologyFunctor (ModuleCat.of ℤ ℤ) (n + 1)).mapIso
          (TopPair.toSSetPair.mapIso (cellAttachmentPairIsoSkeleton φ))).hom := by
    simp [TopPair.singularHomologyMap, SSetPair.homologyMap, HomologicalComplex.homologyMap_comp]
  rw [hcomp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Standard generator `[Sᵐ] ∈ Hₘ(∂𝔻(m + 1); ℤ)`. -/
abbrev sphereGen (m : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.diskBoundary.{0} (m + 1)) :=
  (TauCeti.reducedSingularHomologyι (ModuleCat.of ℤ ℤ) m).app (TopCat.diskBoundary.{0} (m + 1))
    ((TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) m).inv 1)

/-- The connecting morphism `δ : H_{n+1}(cellAttachment φ, X; ℤ) ⟶ Hₙ(X; ℤ)` sends the
`i`-th attached-cell generator to `(φ i)_*[Sⁿ]`. -/
theorem ι_cellAttachmentPairHomologyIso_inv_comp_δ_apply_one [T2Space X]
    (φ : ι → (TopCat.diskBoundary.{0} (n + 1) ⟶ X)) (i : ι) :
    ((Sigma.ι (fun _ : ι ↦ ModuleCat.of ℤ ℤ) i ≫
        (cellAttachmentPairHomologyIso φ).inv ≫
        (cellAttachmentPair φ).singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 1) n).hom 1 :
        ((TauCeti.singularChains ℤ).obj X).homology n) =
      (SSet.homologyMap (TopCat.toSSet.map (φ i)) (ModuleCat.of ℤ ℤ) n).hom (sphereGen n) := by
  have h3 :
      Sigma.ι (fun _ : ι ↦ ModuleCat.of ℤ ℤ) i ≫
        (cellAttachmentPairHomologyIso φ).inv ≫
        (cellAttachmentPair φ).singularHomologyδ (ModuleCat.of ℤ ℤ) (n + 1) n =
      (TauCeti.reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) n).inv ≫
        (TauCeti.reducedSingularHomologyι (ModuleCat.of ℤ ℤ) n).app
          (TopCat.diskBoundary.{0} (n + 1)) ≫
          SSet.homologyMap (TopCat.toSSet.map (φ i)) (ModuleCat.of ℤ ℤ) n := by
    rw [← Category.assoc, ι_cellAttachmentPairHomologyIso_inv, Category.assoc]
    erw [← TopPair.singularHomologyδ_naturality (ModuleCat.of ℤ ℤ)
      (cellAttachmentDiskPairMap φ i) (n + 1) n,
      TauCeti.singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ_assoc, Category.assoc]
  exact ConcreteCategory.congr_hom h3 1

end CellAttachmentHomology

/-! ### 3. Equivariant `2`-Cell Attachments over Quotient Covering Maps -/

section EquivariantAttachment

private def diskRadialProj (d : TopCat.disk.{0} 2) (hd : (2 : ℝ)⁻¹ < ‖d.down.1‖) :
    TopCat.diskBoundary.{0} 2 :=
  ULift.up ⟨‖d.down.1‖⁻¹ • d.down.1, by
    have hpos : 0 < ‖d.down.1‖ := lt_trans (by norm_num) hd
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩

private lemma diskRadialProj_boundary (s : TopCat.diskBoundary.{0} 2) :
    diskRadialProj (TopCat.diskBoundaryInclusion 2 s) (by
      change (2 : ℝ)⁻¹ < ‖(s.down : EuclideanSpace ℝ (Fin 2))‖
      have h1 : ‖(s.down : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        simp [mem_sphere_zero_iff_norm.mp s.down.2]
      rw [h1]; norm_num) = s := by
  apply ULift.ext; apply Subtype.ext
  have h1 : ‖(s.down : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    simp [mem_sphere_zero_iff_norm.mp s.down.2]
  change ‖(s.down : EuclideanSpace ℝ (Fin 2))‖⁻¹ •
      (s.down : EuclideanSpace ℝ (Fin 2)) = s.down.1
  rw [h1, inv_one, one_smul]

private lemma isOpen_cellAttachment_iff {A : TopCat.{0}} {ι : Type} {n : ℕ}
    (φ : ι → (TopCat.diskBoundary.{0} n ⟶ A)) (U : Set (TauCeti.cellAttachment φ)) :
    IsOpen U ↔ IsOpen (TauCeti.cellAttachmentIncl φ ⁻¹' U) ∧
      ∀ i : ι, IsOpen (TauCeti.cellAttachmentCell φ i ⁻¹' U) := by
  let c := TauCeti.cellAttachmentAttachCells φ
  rw [← isClosed_compl_iff, TauCeti.TopCat.isClosed_iff_of_isPushout c.isPushout,
    Set.preimage_compl, Set.preimage_compl, isClosed_compl_iff, isClosed_compl_iff]
  refine and_congr Iff.rfl ?_
  rw [TopCat.isOpen_iff_of_isColimit _ c.isColimit₂]
  have hpre (i : ι) :
      c.cofan₂.ι.app ⟨i⟩ ⁻¹' (c.g₂ ⁻¹' U) =
        TauCeti.cellAttachmentCell φ i ⁻¹' U := by
    rw [← TauCeti.cellAttachmentAttachCells_cell φ i]
    rfl
  exact ⟨fun h i ↦ (hpre i) ▸ h ⟨i⟩, fun h ⟨i⟩ ↦ (hpre i).symm ▸ h i⟩

private lemma ne_cellAttachmentCell_of_not_mem_range {A : TopCat.{0}} {ι : Type} {n : ℕ}
    (φ : ι → (TopCat.diskBoundary.{0} n ⟶ A)) (i : ι) {a : A} {d : TopCat.disk.{0} n}
    (hd : d ∉ Set.range (TopCat.diskBoundaryInclusion.{0} n)) :
    TauCeti.cellAttachmentIncl φ a ≠ TauCeti.cellAttachmentCell φ i d := fun h ↦ by
  have hmem :
      TauCeti.cellAttachmentCell φ i d ∈ (Set.range (TauCeti.cellAttachmentIncl φ))ᶜ := by
    rw [(TauCeti.cellAttachmentAttachCells φ).compl_range_eq_iUnion_image_cell]
    refine Set.mem_iUnion.2 ⟨i, d, hd, ?_⟩
    rw [TauCeti.cellAttachmentAttachCells_cell]
  exact hmem ⟨a, h⟩

/-- Data packaging an equivariant `2`-cell attachment over a `G`-quotient covering map
`pX : TopCat.of E ⟶ B` with lifted attaching circles `φ₀ : ι → (S¹ ⟶ E)`. -/
structure EquivTwoCellCover {B : TopCat.{0}} {E G ι : Type} [TopologicalSpace E] [Group G]
    [MulAction G E] [ContinuousConstSMul G E]
    (pX : TopCat.of E ⟶ B) (hpX : IsQuotientCoveringMap pX G)
    (φ₀ : ι → (TopCat.diskBoundary.{0} 2 ⟶ TopCat.of E)) : Prop where

/-- Base attaching circles `S¹ ⟶ B` obtained by composing `φ₀` with `pX`. -/
abbrev EquivTwoCellCover.baseMap {B : TopCat.{0}} {E ι : Type} [TopologicalSpace E]
    (pX : TopCat.of E ⟶ B) (φ₀ : ι → (TopCat.diskBoundary.{0} 2 ⟶ TopCat.of E)) :
    ι → (TopCat.diskBoundary.{0} 2 ⟶ B) :=
  fun i ↦ φ₀ i ≫ pX

/-- Equivariant lifted attaching circles `S¹ ⟶ E` indexed by `G × ι`. -/
abbrev EquivTwoCellCover.liftMap {E ι : Type} [TopologicalSpace E] (G : Type) [Group G]
    [MulAction G E] [ContinuousConstSMul G E]
    (φ₀ : ι → (TopCat.diskBoundary.{0} 2 ⟶ TopCat.of E)) :
    G × ι → (TopCat.diskBoundary.{0} 2 ⟶ TopCat.of E) :=
  fun gi ↦ φ₀ gi.2 ≫ TopCat.ofHom ⟨(gi.1 • ·), continuous_const_smul gi.1⟩

section EquivCoverOps

variable {B : TopCat.{0}} {E G ι : Type} [TopologicalSpace E] [Group G] [MulAction G E]
  [ContinuousConstSMul G E] {pX : TopCat.of E ⟶ B} {hpX : IsQuotientCoveringMap pX G}
  {φ₀ : ι → (TopCat.diskBoundary.{0} 2 ⟶ TopCat.of E)}

private def EquivTwoCellCover.smulHomeo (_C : EquivTwoCellCover pX hpX φ₀) (g : G) :
    TauCeti.cellAttachment (EquivTwoCellCover.liftMap G φ₀) ⟶
      TauCeti.cellAttachment (EquivTwoCellCover.liftMap G φ₀) :=
  TauCeti.cellAttachmentLift (EquivTwoCellCover.liftMap G φ₀)
    (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩ ≫
      TauCeti.cellAttachmentIncl (EquivTwoCellCover.liftMap G φ₀))
    (fun hi ↦ TauCeti.cellAttachmentCell (EquivTwoCellCover.liftMap G φ₀) (g * hi.1, hi.2))
    (fun ⟨h, i⟩ ↦ by
      have hcomm : EquivTwoCellCover.liftMap G φ₀ (h, i) ≫
            TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩ =
          EquivTwoCellCover.liftMap G φ₀ (g * h, i) := by
        ext s; change g • (h • φ₀ i s) = (g * h) • φ₀ i s; rw [mul_smul]
      rw [← Category.assoc, hcomm, TauCeti.cellAttachment_boundary])

/-- The deck `G`-action on the equivariant `2`-cell cover `E ∪ e²`. -/
@[instance_reducible]
def EquivTwoCellCover.mulAction (C : EquivTwoCellCover pX hpX φ₀) :
    MulAction G (TauCeti.cellAttachment (EquivTwoCellCover.liftMap G φ₀)) where
  smul g z := C.smulHomeo g z
  one_smul z := by
    have h : C.smulHomeo 1 = 𝟙 _ := by
      refine (TauCeti.cellAttachmentAttachCells
        (EquivTwoCellCover.liftMap G φ₀)).hom_ext ?_ fun ⟨h, i⟩ ↦ ?_
      · rw [EquivTwoCellCover.smulHomeo, TauCeti.cellAttachmentIncl_lift, Category.comp_id]
        ext e; exact congrArg (TauCeti.cellAttachmentIncl _) (one_smul G e)
      · rw [TauCeti.cellAttachmentAttachCells_cell, EquivTwoCellCover.smulHomeo,
          TauCeti.cellAttachmentCell_lift, one_mul, Category.comp_id]
    exact ConcreteCategory.congr_hom h z
  mul_smul g₁ g₂ z := by
    have h : C.smulHomeo (g₁ * g₂) = C.smulHomeo g₂ ≫ C.smulHomeo g₁ := by
      refine (TauCeti.cellAttachmentAttachCells
        (EquivTwoCellCover.liftMap G φ₀)).hom_ext ?_ fun ⟨h, i⟩ ↦ ?_
      · rw [EquivTwoCellCover.smulHomeo, TauCeti.cellAttachmentIncl_lift, ← Category.assoc,
          EquivTwoCellCover.smulHomeo, TauCeti.cellAttachmentIncl_lift, Category.assoc,
          EquivTwoCellCover.smulHomeo, TauCeti.cellAttachmentIncl_lift]
        ext e; exact congrArg (TauCeti.cellAttachmentIncl _) (mul_smul g₁ g₂ e)
      · simp only [TauCeti.cellAttachmentAttachCells_cell, EquivTwoCellCover.smulHomeo,
          TauCeti.cellAttachmentCell_lift, TauCeti.cellAttachmentCell_lift_assoc, mul_assoc]
    exact ConcreteCategory.congr_hom h z

/-- Covering projection `E ∪ e² ⟶ B ∪ e²` extending `pX : E ⟶ B`. -/
def EquivTwoCellCover.proj (_C : EquivTwoCellCover pX hpX φ₀) :
    TauCeti.cellAttachment (EquivTwoCellCover.liftMap G φ₀) ⟶
      TauCeti.cellAttachment (EquivTwoCellCover.baseMap pX φ₀) :=
  TauCeti.cellAttachmentLift (EquivTwoCellCover.liftMap G φ₀)
    (pX ≫ TauCeti.cellAttachmentIncl (EquivTwoCellCover.baseMap pX φ₀))
    (fun gi ↦ TauCeti.cellAttachmentCell (EquivTwoCellCover.baseMap pX φ₀) gi.2)
    (fun ⟨g, i⟩ ↦ by
      have hcov : EquivTwoCellCover.liftMap G φ₀ (g, i) ≫ pX =
          EquivTwoCellCover.baseMap pX φ₀ i := by
        ext s; change pX (g • φ₀ i s) = pX (φ₀ i s); exact hpX.map_smul g
      rw [← Category.assoc, hcov, TauCeti.cellAttachment_boundary])

/-- Compatibility of `EquivTwoCellCover.proj` with the `0`-stage inclusions. -/
@[simp]
theorem EquivTwoCellCover.proj_incl (C : EquivTwoCellCover pX hpX φ₀) :
    TauCeti.cellAttachmentIncl (EquivTwoCellCover.liftMap G φ₀) ≫ C.proj =
      pX ≫ TauCeti.cellAttachmentIncl (EquivTwoCellCover.baseMap pX φ₀) :=
  TauCeti.cellAttachmentIncl_lift ..

/-- Compatibility of `EquivTwoCellCover.proj` with attached `2`-cell characteristic maps. -/
@[simp]
theorem EquivTwoCellCover.proj_cell (C : EquivTwoCellCover pX hpX φ₀) (g : G) (i : ι) :
    TauCeti.cellAttachmentCell (EquivTwoCellCover.liftMap G φ₀) (g, i) ≫ C.proj =
      TauCeti.cellAttachmentCell (EquivTwoCellCover.baseMap pX φ₀) i :=
  TauCeti.cellAttachmentCell_lift ..

/-- Morphism of topological pairs `(E ∪ e², E) ⟶ (B ∪ e², B)` induced by
`EquivTwoCellCover.proj`. -/
@[expose]
def EquivTwoCellCover.projPair (C : EquivTwoCellCover pX hpX φ₀) :
    cellAttachmentPair (EquivTwoCellCover.liftMap G φ₀) ⟶
      cellAttachmentPair (EquivTwoCellCover.baseMap pX φ₀) :=
  TopPair.ofHom C.proj pX C.proj_incl.symm

/-- On relative `H₂(-, -; ℤ)`, `EquivTwoCellCover.projPair` sends the `(1, i)`-cell generator of
`(E ∪ e², E)` to the `i`-cell generator of `(B ∪ e², B)`. -/
theorem EquivTwoCellCover.projPair_homology_one [T2Space B] [T2Space E]
    (C : EquivTwoCellCover pX hpX φ₀) (i : ι) :
    Sigma.ι (fun _ : G × ι ↦ ModuleCat.of ℤ ℤ) (1, i) ≫
        (cellAttachmentPairHomologyIso (EquivTwoCellCover.liftMap G φ₀)).inv ≫
        TopPair.singularHomologyMap C.projPair (ModuleCat.of ℤ ℤ) 2 =
      Sigma.ι (fun _ : ι ↦ ModuleCat.of ℤ ℤ) i ≫
        (cellAttachmentPairHomologyIso (EquivTwoCellCover.baseMap pX φ₀)).inv := by
  rw [← Category.assoc, ι_cellAttachmentPairHomologyIso_inv, Category.assoc,
    ← TopPair.singularHomologyMap_comp, ι_cellAttachmentPairHomologyIso_inv]
  congr 2
  exact TopPair.hom_ext_of_fst _ (C.proj_cell 1 i)

/-- The equivariant `2`-cell attachment projection `E ∪ e² ⟶ B ∪ e²` is a `G`-quotient
covering map. -/
theorem EquivTwoCellCover.isQuotientCoveringMap_proj (C : EquivTwoCellCover pX hpX φ₀) :
    let := C.mulAction
    IsQuotientCoveringMap C.proj G := by
  let := C.mulAction
  let φ := EquivTwoCellCover.baseMap pX φ₀
  let φL := EquivTwoCellCover.liftMap G φ₀
  let cLift := TauCeti.cellAttachmentAttachCells φL
  let cBase := TauCeti.cellAttachmentAttachCells φ
  have hsmul_incl (g : G) (e : E) :
      g • TauCeti.cellAttachmentIncl φL e = TauCeti.cellAttachmentIncl φL (g • e) := by
    change (TauCeti.cellAttachmentIncl φL ≫ C.smulHomeo g) e = _
    rw [EquivTwoCellCover.smulHomeo, TauCeti.cellAttachmentIncl_lift]
    rfl
  have hsmul_cell (g h : G) (i : ι) (d : TopCat.disk.{0} 2) :
      g • TauCeti.cellAttachmentCell φL (h, i) d =
        TauCeti.cellAttachmentCell φL (g * h, i) d := by
    change (TauCeti.cellAttachmentCell φL (h, i) ≫ C.smulHomeo g) d = _
    rw [EquivTwoCellCover.smulHomeo, TauCeti.cellAttachmentCell_lift]
  have hproj_smul (g : G) (z : TauCeti.cellAttachment φL) : C.proj (g • z) = C.proj z := by
    have hcomp : C.smulHomeo g ≫ C.proj = C.proj := by
      refine cLift.hom_ext ?_ fun ⟨h, i⟩ ↦ ?_
      · rw [EquivTwoCellCover.smulHomeo, ← Category.assoc, TauCeti.cellAttachmentIncl_lift,
          Category.assoc, C.proj_incl]
        ext e
        change TauCeti.cellAttachmentIncl φ (pX (g • e)) = TauCeti.cellAttachmentIncl φ (pX e)
        rw [hpX.map_smul g]
      · rw [TauCeti.cellAttachmentAttachCells_cell, EquivTwoCellCover.smulHomeo,
          ← Category.assoc, TauCeti.cellAttachmentCell_lift, C.proj_cell, C.proj_cell]
    exact ConcreteCategory.congr_hom hcomp z
  have hmem_case (z : TauCeti.cellAttachment φL) :
      (∃ e : E, TauCeti.cellAttachmentIncl φL e = z) ∨
        ∃ (gi : G × ι) (d : TopCat.disk.{0} 2),
          d ∉ Set.range (TopCat.diskBoundaryInclusion.{0} 2) ∧
            TauCeti.cellAttachmentCell φL gi d = z := by
    by_cases hz : z ∈ Set.range (TauCeti.cellAttachmentIncl φL)
    · exact Or.inl hz
    · have hz' : z ∈ (Set.range (TauCeti.cellAttachmentIncl φL))ᶜ := hz
      rw [cLift.compl_range_eq_iUnion_image_cell] at hz'
      obtain ⟨gi, d, hd, hdz⟩ := Set.mem_iUnion.1 hz'
      rw [show cLift.cell gi = TauCeti.cellAttachmentCell φL gi from
        TauCeti.cellAttachmentAttachCells_cell φL gi] at hdz
      exact Or.inr ⟨gi, d, hd, hdz⟩
  have hopen_lift (gi : G × ι) := cLift.isOpenEmbedding_domRestrict_cell
    (fun _ ↦ (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion 2).isClosed_range) gi
  have hopen_base (i : ι) := cBase.isOpenEmbedding_domRestrict_cell
    (fun _ ↦ (TauCeti.TopCat.isClosedEmbedding_diskBoundaryInclusion 2).isClosed_range) i
  have hsurj : Function.Surjective C.proj := fun y ↦ by
    by_cases hy : y ∈ Set.range (TauCeti.cellAttachmentIncl φ)
    · obtain ⟨b, rfl⟩ := hy; obtain ⟨e, rfl⟩ := hpX.surjective b
      exact ⟨TauCeti.cellAttachmentIncl φL e, ConcreteCategory.congr_hom C.proj_incl e⟩
    · have hy' : y ∈ (Set.range (TauCeti.cellAttachmentIncl φ))ᶜ := hy
      rw [cBase.compl_range_eq_iUnion_image_cell] at hy'
      obtain ⟨i, d, -, hdy⟩ := Set.mem_iUnion.1 hy'
      rw [show cBase.cell i = TauCeti.cellAttachmentCell φ i from
        TauCeti.cellAttachmentAttachCells_cell φ i] at hdy
      exact ⟨TauCeti.cellAttachmentCell φL (1, i) d,
        (ConcreteCategory.congr_hom (C.proj_cell 1 i) d).trans hdy⟩
  refine
    { toIsQuotientMap := (isQuotientMap_iff_isClosed).2
        ⟨hsurj, fun s ↦ ⟨fun hs ↦ hs.preimage C.proj.hom.continuous, fun hpre ↦ ?_⟩⟩
      continuous_const_smul := fun g ↦ (C.smulHomeo g).hom.continuous
      apply_eq_iff_mem_orbit := fun {z₁ z₂} ↦
        ⟨fun hpeq ↦ ?_, fun ⟨g, h⟩ ↦ h ▸ hproj_smul g z₂⟩
      disjoint := fun z ↦ ?_ }
  · rw [← isOpen_compl_iff, isOpen_cellAttachment_iff, Set.preimage_compl, isOpen_compl_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [← hpX.toIsQuotientMap.isClosed_preimage]
      have heq : pX ⁻¹' (TauCeti.cellAttachmentIncl φ ⁻¹' s) =
          TauCeti.cellAttachmentIncl φL ⁻¹' (C.proj ⁻¹' s) := by
        ext e; simp only [Set.mem_preimage]
        rw [← ConcreteCategory.comp_apply, ← C.proj_incl, ConcreteCategory.comp_apply]
      rw [heq]; exact hpre.preimage (TauCeti.cellAttachmentIncl φL).hom.continuous
    · rw [Set.preimage_compl, isOpen_compl_iff]
      have heq : TauCeti.cellAttachmentCell φ i ⁻¹' s =
          TauCeti.cellAttachmentCell φL (1, i) ⁻¹' (C.proj ⁻¹' s) := by
        ext d; simp only [Set.mem_preimage]; rw [← ConcreteCategory.comp_apply, C.proj_cell 1 i]
      rw [heq]; exact hpre.preimage (TauCeti.cellAttachmentCell φL (1, i)).hom.continuous
  · rcases hmem_case z₁ with ⟨e₁, rfl⟩ | ⟨⟨g₁, i₁⟩, d₁, hd₁, rfl⟩ <;>
      rcases hmem_case z₂ with ⟨e₂, rfl⟩ | ⟨⟨g₂, i₂⟩, d₂, hd₂, rfl⟩
    · have heq : pX e₁ = pX e₂ :=
        (TauCeti.isClosedEmbedding_cellAttachmentIncl φ).injective <|
          (ConcreteCategory.congr_hom C.proj_incl e₁).symm.trans <|
            hpeq.trans (ConcreteCategory.congr_hom C.proj_incl e₂)
      obtain ⟨g, hg⟩ := hpX.apply_eq_iff_mem_orbit.1 heq
      exact ⟨g, (hsmul_incl g e₂).trans (congrArg _ hg)⟩
    · exact (ne_cellAttachmentCell_of_not_mem_range φ i₂ hd₂ <|
        (ConcreteCategory.congr_hom C.proj_incl e₁).symm.trans
          (hpeq.trans (ConcreteCategory.congr_hom (C.proj_cell g₂ i₂) d₂))).elim
    · exact (ne_cellAttachmentCell_of_not_mem_range φ i₁ hd₁ <|
        (ConcreteCategory.congr_hom C.proj_incl e₂).symm.trans
          (hpeq.symm.trans (ConcreteCategory.congr_hom (C.proj_cell g₁ i₁) d₁))).elim
    · have hcell :
          TauCeti.cellAttachmentCell φ i₁ d₁ = TauCeti.cellAttachmentCell φ i₂ d₂ :=
        (ConcreteCategory.congr_hom (C.proj_cell g₁ i₁) d₁).symm.trans
          (hpeq.trans (ConcreteCategory.congr_hom (C.proj_cell g₂ i₂) d₂))
      have hcell' : cBase.cell i₁ d₁ = cBase.cell i₂ d₂ := by
        simpa only [cBase, TauCeti.cellAttachmentAttachCells_cell] using hcell
      have hi : i₁ = i₂ := by
        by_contra hne
        exact (cBase.disjoint_image_cell hne).ne_of_mem
          ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, rfl⟩ hcell'
      subst hi
      have hd : d₁ = d₂ := congrArg Subtype.val
        ((hopen_base i₁).injective (a₁ := ⟨d₁, hd₁⟩) (a₂ := ⟨d₂, hd₂⟩) hcell')
      subst hd
      exact ⟨g₁ * g₂⁻¹, by dsimp only; rw [hsmul_cell, inv_mul_cancel_right]⟩
  · rcases hmem_case z with ⟨e, rfl⟩ | ⟨⟨g₀, i₀⟩, d₀, hd₀, rfl⟩
    · obtain ⟨V₀, hV₀, hV₀disj⟩ := hpX.disjoint e
      obtain ⟨V, hVV₀, hVopen, heV⟩ := mem_nhds_iff.1 hV₀
      have hVdisj (g : G) (h : ((g • ·) '' V ∩ V).Nonempty) : g = 1 := by
        rcases h with ⟨_, ⟨w, hw, rfl⟩, hy⟩
        exact hV₀disj g ⟨g • w, ⟨w, hVV₀ hw, rfl⟩, hVV₀ hy⟩
      let S (gi : G × ι) : Set (TopCat.disk.{0} 2) :=
        {d | (2 : ℝ)⁻¹ < ‖d.down.1‖ ∧ ∃ h : (2 : ℝ)⁻¹ < ‖d.down.1‖,
          φL gi (diskRadialProj d h) ∈ V}
      let U : Set (TauCeti.cellAttachment φL) :=
        TauCeti.cellAttachmentIncl φL '' V ∪
          ⋃ gi : G × ι, TauCeti.cellAttachmentCell φL gi ''
            (S gi ∩ (Set.range (TopCat.diskBoundaryInclusion.{0} 2))ᶜ)
      have hpre_incl : TauCeti.cellAttachmentIncl φL ⁻¹' U = V := by
        ext e'; constructor
        · rintro (⟨e'', he'', h⟩ | h)
          · exact (TauCeti.isClosedEmbedding_cellAttachmentIncl φL).injective h ▸ he''
          · obtain ⟨gi, d, ⟨-, hd⟩, h⟩ := Set.mem_iUnion.1 h
            exact (ne_cellAttachmentCell_of_not_mem_range φL gi hd h.symm).elim
        · intro he'; exact Or.inl ⟨e', he', rfl⟩
      have hpre_cell (gi : G × ι) : TauCeti.cellAttachmentCell φL gi ⁻¹' U = S gi := by
        ext d; by_cases hd : d ∈ Set.range (TopCat.diskBoundaryInclusion.{0} 2)
        · obtain ⟨s, rfl⟩ := hd
          have hbd := ConcreteCategory.congr_hom (TauCeti.cellAttachment_boundary φL gi) s
          have hnorm : (2 : ℝ)⁻¹ < ‖(TopCat.diskBoundaryInclusion 2 s).down.1‖ := by
            change (2 : ℝ)⁻¹ < ‖(s.down : EuclideanSpace ℝ (Fin 2))‖
            have h1 : ‖(s.down : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
              simp [mem_sphere_zero_iff_norm.mp s.down.2]
            rw [h1]; norm_num
          simp only [Set.mem_preimage, S, Set.mem_ofPred_eq]
          rw [← ConcreteCategory.comp_apply, ← hbd, ConcreteCategory.comp_apply]
          constructor
          · intro hmem
            have hVmem : φL gi s ∈ V := by rwa [← hpre_incl]
            exact ⟨hnorm, hnorm, by rwa [diskRadialProj_boundary]⟩
          · rintro ⟨-, _, hmem⟩
            exact Or.inl ⟨φL gi s, by rwa [diskRadialProj_boundary] at hmem, rfl⟩
        · constructor
          · rintro (⟨e', -, h⟩ | h)
            · exact (ne_cellAttachmentCell_of_not_mem_range φL gi hd h).elim
            · obtain ⟨gi', d', ⟨hd'S, hd'⟩, h⟩ := Set.mem_iUnion.1 h
              have h' : cLift.cell gi' d' = cLift.cell gi d := by
                simpa only [cLift, TauCeti.cellAttachmentAttachCells_cell] using h
              have hgi : gi' = gi := by
                by_contra hne
                exact (cLift.disjoint_image_cell hne).ne_of_mem
                  ⟨d', hd', rfl⟩ ⟨d, hd, rfl⟩ h'
              subst hgi
              have hdd : d' = d := congrArg Subtype.val
                ((hopen_lift gi').injective (a₁ := ⟨d', hd'⟩) (a₂ := ⟨d, hd⟩) h')
              exact hdd ▸ hd'S
          · intro hdS; exact Or.inr (Set.mem_iUnion.2 ⟨gi, d, ⟨hdS, hd⟩, rfl⟩)
      have hS_open (gi : G × ι) : IsOpen (S gi) := by
        let W : Set (TopCat.disk.{0} 2) := {d | (2 : ℝ)⁻¹ < ‖d.down.1‖}
        have hW : IsOpen W := isOpen_lt continuous_const
          (continuous_norm.comp (continuous_subtype_val.comp continuous_uliftDown))
        let s₀ : TopCat.diskBoundary.{0} 2 :=
          ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
        let gProj : TopCat.disk.{0} 2 → TopCat.diskBoundary.{0} 2 := fun d ↦
          if h : (2 : ℝ)⁻¹ < ‖d.down.1‖ then diskRadialProj d h else s₀
        have hgProj_eq (d : TopCat.disk.{0} 2) (hd : (2 : ℝ)⁻¹ < ‖d.down.1‖) :
            gProj d = diskRadialProj d hd :=
          dite_eq_left hd
        have hgProj_on : ContinuousOn gProj W := by
          let gRaw : TopCat.disk.{0} 2 → EuclideanSpace ℝ (Fin 2) :=
            fun d ↦ ‖d.down.1‖⁻¹ • d.down.1
          have hgRaw : ContinuousOn gRaw W := by
            have hd_c : Continuous (fun d : TopCat.disk.{0} 2 ↦ d.down.1) :=
              continuous_subtype_val.comp continuous_uliftDown
            exact ((continuous_norm.comp hd_c).continuousOn.inv₀
              fun d hd ↦ (lt_trans (by norm_num) hd).ne').smul hd_c.continuousOn
          have hval : ContinuousOn (fun d ↦ (gProj d).down.1) W :=
            hgRaw.congr fun d hd ↦ by rw [hgProj_eq d hd]; rfl
          have hsph : ContinuousOn (fun d ↦ (gProj d).down) W :=
            continuousOn_iff_continuous_domRestrict.2
              ((continuousOn_iff_continuous_domRestrict.1 hval).subtype_mk _)
          exact continuous_uliftUp.comp_continuousOn hsph
        have hSeq : S gi = W ∩ (φL gi ∘ gProj) ⁻¹' V := by
          ext d
          simp only [S, W, Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply,
            Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hd, _, hmem⟩
            exact ⟨hd, by rwa [hgProj_eq d hd]⟩
          · rintro ⟨hd, hmem⟩
            exact ⟨hd, hd, by rwa [hgProj_eq d hd] at hmem⟩
        rw [hSeq]
        exact ((φL gi).hom.continuous.comp_continuousOn hgProj_on).isOpen_inter_preimage hW hVopen
      have hUopen : IsOpen U := (isOpen_cellAttachment_iff φL U).2
        ⟨hpre_incl.symm ▸ hVopen, fun gi ↦ (hpre_cell gi).symm ▸ hS_open gi⟩
      refine ⟨U, hUopen.mem_nhds (Or.inl ⟨e, heV, rfl⟩), ?_⟩
      rintro g ⟨_, ⟨w, hw, rfl⟩, hgy⟩
      dsimp only at hgy
      rcases hw with ⟨e', he', rfl⟩ | hw
      · rw [hsmul_incl] at hgy
        exact hVdisj g ⟨g • e', ⟨e', he', rfl⟩, by rwa [← hpre_incl]⟩
      · obtain ⟨⟨h, i⟩, d, ⟨⟨hd, _, hφV⟩, -⟩, rfl⟩ := Set.mem_iUnion.1 hw
        rw [hsmul_cell] at hgy
        rcases (show d ∈ S (g * h, i) by rwa [← hpre_cell (g * h, i)]) with ⟨-, _, hφV'⟩
        have hge : φL (g * h, i) (diskRadialProj d hd) =
            g • φL (h, i) (diskRadialProj d hd) := by
          change (g * h) • φ₀ i _ = g • (h • φ₀ i _); rw [mul_smul]
        rw [hge] at hφV'
        exact hVdisj g ⟨g • φL (h, i) (diskRadialProj d hd),
          ⟨φL (h, i) (diskRadialProj d hd), hφV, rfl⟩, hφV'⟩
    · let U : Set (TauCeti.cellAttachment φL) :=
        TauCeti.cellAttachmentCell φL (g₀, i₀) ''
          (Set.range (TopCat.diskBoundaryInclusion.{0} 2))ᶜ
      have hUopen : IsOpen U := by
        have h := (hopen_lift (g₀, i₀)).isOpen_range
        rw [Set.range_domRestrict] at h
        simpa only [U, cLift, TauCeti.cellAttachmentAttachCells_cell] using h
      refine ⟨U, hUopen.mem_nhds ⟨d₀, hd₀, rfl⟩, ?_⟩
      rintro g ⟨_, ⟨_, ⟨d₁, hd₁, rfl⟩, rfl⟩, ⟨d₂, hd₂, h2⟩⟩
      dsimp only at h2
      rw [hsmul_cell] at h2
      have h2' : cLift.cell (g * g₀, i₀) d₁ = cLift.cell (g₀, i₀) d₂ := by
        simpa only [cLift, TauCeti.cellAttachmentAttachCells_cell] using h2.symm
      by_contra hg
      have hne : (g * g₀, i₀) ≠ (g₀, i₀) := fun heq ↦ hg <| by
        simpa using mul_right_cancel ((congrArg Prod.fst heq).trans (one_mul g₀).symm)
      exact (cLift.disjoint_image_cell hne).ne_of_mem
        ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, rfl⟩ h2'

end EquivCoverOps

end EquivariantAttachment

end PaperLib.Algebra.KTheory.QuillenPlus.EquivariantCellCover
