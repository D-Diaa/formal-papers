/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.LocallyEuclidean
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.AlmostAbelian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.PontryaginDuality
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.AnnihilatorDual
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.AnnihilatorDuality
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.LocallyEuclideanStructure
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_5.StructuralPairs
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.ElementaryStructure
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.GroupStructure
import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Circle.AddCircle

/-!
# Compactly Generated Hausdorff LCA Groups and the Filtered Colimit $\mathrm{CG}(G)$

This module develops compactly generated topological groups in the Hausdorff locally compact
abelian setting, establishing Pontryagin duality between compact generation and local Euclideanity
(**Theorem D.1.4.3**), hereditary compact generation for closed subgroups, classification of
compactly generated locally Euclidean Hausdorff LCA groups via `ElementaryAbelianGroup`, and the
directed open-subgroup exhaustion `SchwartzBruhat.CompactlyGeneratedOpenSubgroup` realizing every
locally compact group as the topological group colimit of its compactly generated open subgroups.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `TopologicalGroup.isCompactlyGenerated_iff_exists_isCompact_nhds_one`: characterization via a
  compact generating neighborhood of `1` in a locally compact group.
* `TopologicalGroup.IsCompactlyGenerated.prod`,
  `TopologicalGroup.isCompactlyGenerated_multiplicative_elementaryAbelianGroup`,
  `TopologicalGroup.IsCompactlyGenerated.quotient`: closure under finite products, quotients, and
  canonical model elementary abelian Lie groups.
* `TopologicalGroup.isCompactlyGenerated_iff_isLocallyEuclidean_pontryaginDual`
  (**Theorem D.1.4.3**): `G` is compactly generated iff `PontryaginDual G` is locally Euclidean.
* `TopologicalGroup.IsCompactlyGenerated.of_isClosed`: closed subgroups of compactly generated
  Hausdorff LCA groups are compactly generated.
* `TopologicalGroup.isCompactlyGenerated_and_isLocallyEuclidean_iff_elementaryAbelian`,
  `TopologicalGroup.isCompactlyGenerated_and_isLocallyEuclidean_iff_prod_factors`:
  classification of compactly generated locally Euclidean Hausdorff LCA groups.
* `SchwartzBruhat.CompactlyGeneratedOpenSubgroup`: the directed poset (and semilattice) of
  compactly generated open subgroups of a locally compact group `G`, with
  `exists_isCompact_subset`, `iSup_eq_top`, `existsUnique_lift`, `finalTopology_eq`, and
  `continuous_iff_forall_cgOpenSubgroup`.
* `TopologicalGroup.isCompactlyGenerated_multiplicative_int`,
  `TopologicalGroup.isCompactlyGenerated_real_prod_circle_prod_int`,
  `TopologicalGroup.not_isCompactlyGenerated_discrete_rat`: positive and sharpness witnesses.
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace Topology
open scoped Pointwise

universe u

/-! ### Section 1: Basic Closure Properties and Model Groups -/

namespace TopologicalGroup

private lemma isCompactlyGenerated_multiplicative_of_finiteDimensional {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] :
    IsCompactlyGenerated (Multiplicative W) := by
  have _ : ProperSpace W := FiniteDimensional.proper ℝ W
  refine ⟨Multiplicative.ofAdd '' Metric.closedBall (0 : W) 1,
    (isCompact_closedBall (0 : W) 1).image continuous_ofAdd, eq_top_iff.mpr ?_⟩
  rintro x -
  let w : W := Multiplicative.toAdd x
  obtain ⟨N, hN⟩ := exists_nat_gt ‖w‖
  have hN_pos : 0 < (N + 1 : ℝ) := by positivity
  let y : W := (N + 1 : ℝ)⁻¹ • w
  have hy_mem : y ∈ Metric.closedBall (0 : W) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), inv_mul_le_iff₀ hN_pos]
    linarith
  have hy_pow : (Multiplicative.ofAdd y) ^ (N + 1) = x := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, ← Nat.cast_smul_eq_nsmul ℝ]
    simp [y, w, smul_smul, hN_pos.ne']
  rw [← hy_pow]
  exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_image_of_mem _ hy_mem)) _

/-- A group equipped with a locally compact topology (in particular, any locally compact
topological group) is compactly generated if and only if it is generated by a compact neighborhood
of the identity. -/
theorem isCompactlyGenerated_iff_exists_isCompact_nhds_one {G : Type*} [Group G]
    [TopologicalSpace G] [LocallyCompactSpace G] :
    IsCompactlyGenerated G ↔
      ∃ U : Set G, IsCompact U ∧ U ∈ 𝓝 (1 : G) ∧ Subgroup.closure U = ⊤ := by
  refine ⟨fun ⟨K, hK_comp, hK_cl⟩ ↦ ?_, fun ⟨U, hU_comp, _, hU_cl⟩ ↦ ⟨U, hU_comp, hU_cl⟩⟩
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds (1 : G)
  exact ⟨K ∪ V, hK_comp.union hV_comp, Filter.mem_of_superset hV_nhds subset_union_right,
    eq_top_iff.mpr (hK_cl ▸ Subgroup.closure_mono subset_union_left)⟩

/-- The direct product of two compactly generated topological groups is compactly generated. -/
theorem IsCompactlyGenerated.prod {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H]
    (hG : IsCompactlyGenerated G) (hH : IsCompactlyGenerated H) :
    IsCompactlyGenerated (G × H) := by
  obtain ⟨KG, hKG_comp, hKG_cl⟩ := hG
  obtain ⟨KH, hKH_comp, hKH_cl⟩ := hH
  refine ⟨(KG ×ˢ {(1 : H)}) ∪ ({(1 : G)} ×ˢ KH),
    (hKG_comp.prod isCompact_singleton).union (isCompact_singleton.prod hKH_comp),
    eq_top_iff.mpr ?_⟩
  rintro ⟨g, h⟩ -
  have hg_mem : g ∈ Subgroup.closure KG := hKG_cl ▸ trivial
  have hh_mem : h ∈ Subgroup.closure KH := hKH_cl ▸ trivial
  have h1 : (g, (1 : H)) ∈ Subgroup.closure ((KG ×ˢ {(1 : H)}) ∪ ({(1 : G)} ×ˢ KH)) := by
    have hmap : MonoidHom.inl G H g ∈ (Subgroup.closure KG).map (MonoidHom.inl G H) :=
      ⟨g, hg_mem, rfl⟩
    rw [MonoidHom.map_closure] at hmap
    refine Subgroup.closure_mono ?_ hmap
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inl ⟨hx, rfl⟩
  have h2 : ((1 : G), h) ∈ Subgroup.closure ((KG ×ˢ {(1 : H)}) ∪ ({(1 : G)} ×ˢ KH)) := by
    have hmap : MonoidHom.inr G H h ∈ (Subgroup.closure KH).map (MonoidHom.inr G H) :=
      ⟨h, hh_mem, rfl⟩
    rw [MonoidHom.map_closure] at hmap
    refine Subgroup.closure_mono ?_ hmap
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inr ⟨rfl, hy⟩
  have hmul : (g, h) = (g, (1 : H)) * ((1 : G), h) := by simp
  rw [hmul]
  exact Subgroup.mul_mem _ h1 h2

/-- Every canonical model elementary abelian Lie group
`Multiplicative (ElementaryAbelianGroup sig)` is compactly generated. -/
theorem isCompactlyGenerated_multiplicative_elementaryAbelianGroup
    (sig : SchwartzBruhat.ElementaryLieSignature) :
    IsCompactlyGenerated (Multiplicative (SchwartzBruhat.ElementaryAbelianGroup sig)) := by
  obtain ⟨K, hK_comp, hK_cl⟩ := SchwartzBruhat.exists_compact_closure_eq_top sig
  refine ⟨Multiplicative.ofAdd '' K, hK_comp.image continuous_ofAdd, eq_top_iff.mpr ?_⟩
  have hmem : ∀ y, y ∈ AddSubgroup.closure K →
      Multiplicative.ofAdd y ∈ Subgroup.closure (Multiplicative.ofAdd '' K) := fun y hy ↦
    AddSubgroup.closure_induction (p := fun y _ ↦
        Multiplicative.ofAdd y ∈ Subgroup.closure (Multiplicative.ofAdd '' K))
      (fun z hz ↦ Subgroup.subset_closure ⟨z, hz, rfl⟩)
      (Subgroup.one_mem _)
      (fun _ _ _ _ ha hb ↦ Subgroup.mul_mem _ ha hb)
      (fun _ _ ha ↦ Subgroup.inv_mem _ ha) hy
  rintro x -
  exact hmem (Multiplicative.toAdd x) (hK_cl ▸ trivial)

/-- Every topological quotient of a compactly generated group by a normal subgroup is compactly
generated. -/
theorem IsCompactlyGenerated.quotient {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) [H.Normal] (hG : IsCompactlyGenerated G) :
    IsCompactlyGenerated (G ⧸ H) :=
  hG.of_surjective (f := QuotientGroup.mk' H) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective H)

end TopologicalGroup

/-! ### Section 2: Pontryagin Duality, Closed Subgroups, and Elementary Lie Classification -/

section DualityHelpers

private def prodCongrMulEquiv {A B C D : Type*} [Mul A] [TopologicalSpace A]
    [Mul B] [TopologicalSpace B] [Mul C] [TopologicalSpace C] [Mul D] [TopologicalSpace D]
    (e₁ : A ≃ₜ* C) (e₂ : B ≃ₜ* D) :
    A × B ≃ₜ* C × D where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  map_mul' _ _ := Prod.ext (map_mul e₁ _ _) (map_mul e₂ _ _)
  continuous_toFun :=
    (e₁.continuous.comp continuous_fst).prodMk (e₂.continuous.comp continuous_snd)
  continuous_invFun :=
    (e₁.symm.continuous.comp continuous_fst).prodMk (e₂.symm.continuous.comp continuous_snd)

private def multProdEquiv (A B : Type*) [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] :
    Multiplicative (A × B) ≃ₜ* Multiplicative A × Multiplicative B where
  toFun x := (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
    Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)).prodMk
      (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd))
  continuous_invFun :=
    continuous_ofAdd.comp ((continuous_toAdd.comp continuous_fst).prodMk
      (continuous_toAdd.comp continuous_snd))

private def multPiEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, TopologicalSpace (A i)] :
    Multiplicative (∀ i, A i) ≃ₜ* (∀ i, Multiplicative (A i)) where
  toFun x i := Multiplicative.ofAdd (Multiplicative.toAdd x i)
  invFun f := Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    continuous_pi fun i ↦ continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd)
  continuous_invFun :=
    continuous_ofAdd.comp (continuous_pi fun i ↦ continuous_toAdd.comp (continuous_apply i))

private def homeomorphMult (X : Type*) [TopologicalSpace X] : Multiplicative X ≃ₜ X where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toAdd
  continuous_invFun := continuous_ofAdd

private def uliftMulEquiv (A : Type*) [CommGroup A] [TopologicalSpace A] :
    ULift.{u} A ≃ₜ* A where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_uliftDown
  continuous_invFun := continuous_uliftUp

private lemma isLocallyEuclidean_elementaryDualTarget
    (sig : SchwartzBruhat.ElementaryLieSignature) :
    TopologicalSpace.IsLocallyEuclidean
      (Multiplicative (EuclideanSpace ℝ (Fin sig.realDim)) ×
        (Fin sig.torusDim → Multiplicative ℤ) ×
        (Fin sig.freeRank → Circle) ×
        PontryaginDual (Multiplicative (SchwartzBruhat.TorsionFactor sig))) := by
  have _ :
      DiscreteTopology (PontryaginDual (Multiplicative (SchwartzBruhat.TorsionFactor sig))) :=
    SchwartzBruhat.discreteTopology_pontryaginDual_torsionFactor sig
  let eAddMul : Additive (Fin sig.freeRank → Circle) ≃ₜ (Fin sig.freeRank → Circle) :=
    { toFun := Additive.toMul
      invFun := Additive.ofMul
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_toMul
      continuous_invFun := continuous_ofMul }
  let eTorus : (Fin sig.freeRank → Circle) ≃ₜ UnitAddTorus (Fin sig.freeRank) :=
    (TauCeti.unitAddTorusEquivPiCircle.toHomeomorph.trans eAddMul).symm
  let eReassoc :
      (Multiplicative (EuclideanSpace ℝ (Fin sig.realDim)) ×
        (Fin sig.torusDim → Multiplicative ℤ) ×
        (Fin sig.freeRank → Circle) ×
        PontryaginDual (Multiplicative (SchwartzBruhat.TorsionFactor sig))) ≃ₜ
      ((EuclideanSpace ℝ (Fin sig.realDim) × UnitAddTorus (Fin sig.freeRank)) ×
        ((Fin sig.torusDim → Multiplicative ℤ) ×
          PontryaginDual (Multiplicative (SchwartzBruhat.TorsionFactor sig)))) :=
    { toFun p := ((Multiplicative.toAdd p.1, eTorus p.2.2.1), (p.2.1, p.2.2.2))
      invFun q := (Multiplicative.ofAdd q.1.1, q.2.1, eTorus.symm q.1.2, q.2.2)
      left_inv p := by simp [eTorus]
      right_inv q := by simp [eTorus]
      continuous_toFun :=
        ((continuous_toAdd.comp continuous_fst).prodMk
          (eTorus.continuous.comp
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))
      continuous_invFun :=
        (continuous_ofAdd.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_fst.comp continuous_snd).prodMk
            ((eTorus.symm.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_snd))) }
  have hBase : TopologicalSpace.IsLocallyEuclidean
      ((EuclideanSpace ℝ (Fin sig.realDim) × UnitAddTorus (Fin sig.freeRank)) ×
        ((Fin sig.torusDim → Multiplicative ℤ) ×
          PontryaginDual (Multiplicative (SchwartzBruhat.TorsionFactor sig)))) :=
    ⟨sig.realDim + sig.freeRank,
      ((TopologicalSpace.isLocallyEuclideanOfDim_euclideanSpace sig.realDim).prod
        (TopologicalSpace.isLocallyEuclideanOfDim_unitAddTorus sig.freeRank)).prod_discrete⟩
  exact hBase.of_homeomorph eReassoc.symm

end DualityHelpers

namespace TopologicalGroup

/-- **Theorem D.1.4.3 (Pontryagin duality between compact generation and local Euclideanity)**:
a Hausdorff locally compact abelian group `G` is compactly generated if and only if its
Pontryagin dual `PontryaginDual G` is locally Euclidean. -/
theorem isCompactlyGenerated_iff_isLocallyEuclidean_pontryaginDual
    {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    IsCompactlyGenerated G ↔ TopologicalSpace.IsLocallyEuclidean (PontryaginDual G) := by
  constructor
  · intro hG
    obtain ⟨K, sig, hK_comp, -, ⟨eQ⟩⟩ :=
      SchwartzBruhat.exists_compact_ker_continuousMulEquiv_elementaryAbelianGroup
        hG Filter.univ_mem
    have hK_closed : IsClosed (K : Set G) := hK_comp.isClosed
    have hAnn_open :
        IsOpen (PontryaginDual.dualAnnihilator K : Set (PontryaginDual G)) :=
      (PontryaginDual.isCompact_iff_isOpen_dualAnnihilator hK_closed).mp hK_comp
    let U : OpenSubgroup (PontryaginDual G) :=
      ⟨PontryaginDual.dualAnnihilator K, hAnn_open⟩
    let eU : U ≃ₜ* PontryaginDual (G ⧸ K) :=
      PontryaginDual.dualAnnihilatorEquivQuotientDual hK_closed
    let eTotal :=
      (eU.trans (PontryaginDual.congr eQ)).trans
        (SchwartzBruhat.pontryaginDualElementaryAbelianGroupEquiv sig)
    have hU_euc : TopologicalSpace.IsLocallyEuclidean U :=
      (isLocallyEuclidean_elementaryDualTarget sig).of_homeomorph eTotal.toHomeomorph.symm
    exact IsLocallyEuclidean.of_openSubgroup hU_euc
  · intro hDual
    obtain ⟨m, n, D₀, _, _, _, _, ⟨eDual⟩⟩ :=
      IsLocallyEuclidean.exists_continuousMulEquiv_euclidean_prod_torus_prod_discrete hDual
    let e1 : G ≃ₜ* PontryaginDual (PontryaginDual G) := PontryaginDual.bidualEquiv G
    let e2 : PontryaginDual (PontryaginDual G) ≃ₜ*
        PontryaginDual
          (Multiplicative (EuclideanSpace ℝ (Fin m)) ×
            Multiplicative (UnitAddTorus (Fin n)) × D₀) :=
      PontryaginDual.congr eDual
    let e3 : PontryaginDual
          (Multiplicative (EuclideanSpace ℝ (Fin m)) ×
            Multiplicative (UnitAddTorus (Fin n)) × D₀) ≃ₜ*
        PontryaginDual (Multiplicative (EuclideanSpace ℝ (Fin m))) ×
          PontryaginDual (Multiplicative (UnitAddTorus (Fin n))) ×
          PontryaginDual D₀ :=
      (PontryaginDual.prodMulEquiv _ _).trans
        (prodCongrMulEquiv (ContinuousMulEquiv.refl _) (PontryaginDual.prodMulEquiv _ _))
    let e4 :
        (PontryaginDual (Multiplicative (EuclideanSpace ℝ (Fin m))) ×
          PontryaginDual (Multiplicative (UnitAddTorus (Fin n))) ×
          PontryaginDual D₀) ≃ₜ*
        (Multiplicative (EuclideanSpace ℝ (Fin m)) ×
          (Fin n → Multiplicative ℤ) × PontryaginDual D₀) :=
      prodCongrMulEquiv (SchwartzBruhat.pontryaginDualEuclideanSpaceEquiv m)
        (prodCongrMulEquiv (SchwartzBruhat.pontryaginDualUnitAddTorusEquiv n)
          (ContinuousMulEquiv.refl _))
    let eTotal := ((e1.trans e2).trans e3).trans e4
    have hEuc_cg : IsCompactlyGenerated (Multiplicative (EuclideanSpace ℝ (Fin m))) :=
      isCompactlyGenerated_multiplicative_of_finiteDimensional
    have hZ_cg : IsCompactlyGenerated (Fin n → Multiplicative ℤ) :=
      isCompactlyGenerated_of_fg _
    have _ : CompactSpace (PontryaginDual D₀) :=
      (PontryaginDual.discreteTopology_iff_compactSpace D₀).mp inferInstance
    have hD_cg : IsCompactlyGenerated (PontryaginDual D₀) :=
      isCompactlyGenerated_of_compactSpace _
    exact (hEuc_cg.prod (hZ_cg.prod hD_cg)).of_continuousMulEquiv eTotal.symm

end TopologicalGroup

section ClosedSubgroupHelpers

private lemma isCompactlyGenerated_closed_addSubgroup_euclideanSpace (N : ℕ)
    (B : AddSubgroup (EuclideanSpace ℝ (Fin N)))
    (hB : IsClosed (B : Set (EuclideanSpace ℝ (Fin N)))) :
    TopologicalGroup.IsCompactlyGenerated (Multiplicative B) := by
  let E := EuclideanSpace ℝ (Fin N)
  let W : Submodule ℝ E :=
    { carrier := {x : E | ∀ t : ℝ, t • x ∈ B}
      add_mem' := fun hx hy t ↦ by simpa [smul_add] using B.add_mem (hx t) (hy t)
      zero_mem' := fun t ↦ by simp
      smul_mem' := fun c x hx t ↦ by simpa [smul_smul] using hx (t * c) }
  have hWB : (W : Set E) ⊆ B := fun x hx ↦ by simpa using hx 1
  have _ : W.HasOrthogonalProjection := inferInstance
  let D : AddSubgroup Wᗮ := B.comap Wᗮ.subtype.toAddMonoidHom
  have hdecomp : ∀ b : B,
      W.starProjection b.1 ∈ W ∧ (b.1 - W.starProjection b.1) ∈ Wᗮ ∧
        (b.1 - W.starProjection b.1) ∈ B := fun b ↦
    ⟨W.starProjection_apply_mem b.1, Submodule.sub_starProjection_mem_orthogonal b.1,
      B.sub_mem b.2 (hWB (W.starProjection_apply_mem b.1))⟩
  let eBD : Multiplicative B ≃ₜ* Multiplicative W × Multiplicative D :=
    { toFun b :=
        let x := Multiplicative.toAdd b
        (Multiplicative.ofAdd (W.orthogonalProjectionOnto x.1),
          Multiplicative.ofAdd
            ⟨Wᗮ.orthogonalProjectionOnto x.1, by
              change ((Wᗮ.orthogonalProjectionOnto x.1 : Wᗮ) : E) ∈ B
              rw [Submodule.coe_orthogonalProjectionOnto_apply,
                Submodule.starProjection_orthogonal_val]
              exact (hdecomp x).2.2⟩)
      invFun p :=
        let w := Multiplicative.toAdd p.1
        let d := Multiplicative.toAdd p.2
        Multiplicative.ofAdd ⟨(w : E) + ((d : Wᗮ) : E), B.add_mem (hWB w.2) d.2⟩
      left_inv b := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        dsimp only [toAdd_ofAdd, ofAdd_toAdd]
        rw [Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.starProjection_orthogonal_val, add_sub_cancel]
      right_inv p := by
        rcases p with ⟨w, d⟩
        let w' : W := Multiplicative.toAdd w
        let d' : D := Multiplicative.toAdd d
        have hproj : W.starProjection ((w' : E) + ((d' : Wᗮ) : E)) = (w' : E) :=
          Submodule.eq_starProjection_of_mem_orthogonal' w'.2 d'.1.2 rfl
        refine Prod.ext (Multiplicative.toAdd.injective (Subtype.ext ?_))
          (Multiplicative.toAdd.injective (Subtype.ext (Subtype.ext ?_)))
        · simpa [w', Submodule.coe_orthogonalProjectionOnto_apply] using hproj
        · dsimp only
          change ((Wᗮ.orthogonalProjectionOnto ((w' : E) + ((d' : Wᗮ) : E)) : Wᗮ) : E) =
            ((d' : Wᗮ) : E)
          rw [Submodule.coe_orthogonalProjectionOnto_apply,
            Submodule.starProjection_orthogonal_val, hproj, add_sub_cancel_left]
      map_mul' b₁ b₂ := by
        refine Prod.ext (Multiplicative.toAdd.injective (Subtype.ext ?_))
          (Multiplicative.toAdd.injective (Subtype.ext (Subtype.ext ?_))) <;>
        simp [toAdd_mul, map_add]
      continuous_toFun :=
        (continuous_ofAdd.comp
          (W.orthogonalProjectionOnto.continuous.comp
            (continuous_subtype_val.comp continuous_toAdd))).prodMk
          (continuous_ofAdd.comp
            ((Wᗮ.orthogonalProjectionOnto.continuous.comp
              (continuous_subtype_val.comp continuous_toAdd)).subtype_mk _))
      continuous_invFun :=
        continuous_ofAdd.comp
          (Continuous.subtype_mk
            (Continuous.add ((continuous_subtype_val.comp continuous_toAdd).comp continuous_fst)
              ((continuous_subtype_val.comp
                (continuous_subtype_val.comp continuous_toAdd)).comp continuous_snd)) _) }
  have hD_norm_lb : ∃ r : ℝ, 0 < r ∧ ∀ d : D, d ≠ 0 → r ≤ ‖((d : Wᗮ) : E)‖ := by
    by_contra hno
    push Not at hno
    choose d hd_ne hd_norm using fun k : ℕ ↦ hno (1 / (k + 1 : ℝ)) (by positivity)
    let u : ℕ → E := fun k ↦ ‖((d k : Wᗮ) : E)‖⁻¹ • ((d k : Wᗮ) : E)
    have hu_sphere : ∀ k, u k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
      have hd_e_ne : ((d k : Wᗮ) : E) ≠ 0 := fun h0 ↦
        hd_ne k (Subtype.ext (Subtype.ext h0))
      have hpos : 0 < ‖((d k : Wᗮ) : E)‖ := norm_pos_iff.mpr hd_e_ne
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hu_orth : ∀ k, u k ∈ Wᗮ := fun k ↦ Wᗮ.smul_mem _ (d k).1.2
    obtain ⟨u₀, hu₀_sphere, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere (0 : E) 1).isSeqCompact hu_sphere
    have hu₀_orth : u₀ ∈ Wᗮ :=
      (Submodule.isClosed_orthogonal W).mem_of_tendsto hφ_lim
        (Eventually.of_forall fun k ↦ hu_orth (φ k))
    have hu₀_W : u₀ ∈ W := by
      intro t
      let m : ℕ → ℤ := fun k ↦ ⌊t / ‖((d (φ k) : Wᗮ) : E)‖⌋
      have hlim_vec : Tendsto (fun k ↦ m k • ((d (φ k) : Wᗮ) : E)) atTop (𝓝 (t • u₀)) := by
        have hdiff_zero :
            Tendsto (fun k ↦ m k • ((d (φ k) : Wᗮ) : E) - t • u (φ k)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
            (tendsto_one_div_add_atTop_nhds_zero_nat)
          have hd_e_ne : ((d (φ k) : Wᗮ) : E) ≠ 0 := fun h0 ↦
            hd_ne (φ k) (Subtype.ext (Subtype.ext h0))
          have hpos : 0 < ‖((d (φ k) : Wᗮ) : E)‖ := norm_pos_iff.mpr hd_e_ne
          have hdiff_eq : m k • ((d (φ k) : Wᗮ) : E) - t • u (φ k) =
              ((m k : ℝ) * ‖((d (φ k) : Wᗮ) : E)‖ - t) • u (φ k) := by
            simp only [u, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
            rw [← sub_smul]
            congr 1
            field_simp [hpos.ne']
          have hu_norm : ‖u (φ k)‖ = 1 := by
            simpa [Metric.mem_sphere, dist_zero_right] using hu_sphere (φ k)
          rw [hdiff_eq, norm_smul, hu_norm, mul_one, Real.norm_eq_abs]
          have hfloor1 : (m k : ℝ) ≤ t / ‖((d (φ k) : Wᗮ) : E)‖ := Int.floor_le _
          have hfloor2 : t / ‖((d (φ k) : Wᗮ) : E)‖ < (m k : ℝ) + 1 := Int.lt_floor_add_one _
          have habs : |(m k : ℝ) * ‖((d (φ k) : Wᗮ) : E)‖ - t| ≤ ‖((d (φ k) : Wᗮ) : E)‖ := by
            have h1 : (m k : ℝ) * ‖((d (φ k) : Wᗮ) : E)‖ ≤ t := (le_div_iff₀ hpos).mp hfloor1
            have h2 : t < ((m k : ℝ) + 1) * ‖((d (φ k) : Wᗮ) : E)‖ :=
              (div_lt_iff₀ hpos).mp hfloor2
            rw [abs_sub_le_iff]
            constructor <;> linarith
          have hk_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
          have hk_inv : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          exact habs.trans ((hd_norm (φ k)).le.trans hk_inv)
        have hlim_tu : Tendsto (fun k ↦ t • u (φ k)) atTop (𝓝 (t • u₀)) :=
          (continuous_const_smul t).continuousAt.tendsto.comp hφ_lim
        simpa using hdiff_zero.add hlim_tu
      exact hB.mem_of_tendsto hlim_vec
        (Eventually.of_forall fun k ↦ B.zsmul_mem (d (φ k)).2 (m k))
    have hu₀_zero : u₀ = 0 := by
      have hmem : u₀ ∈ W ⊓ Wᗮ := ⟨hu₀_W, hu₀_orth⟩
      rw [Submodule.inf_orthogonal_eq_bot] at hmem
      exact hmem
    have hu₀_norm : ‖u₀‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hu₀_sphere
    rw [hu₀_zero, norm_zero] at hu₀_norm
    norm_num at hu₀_norm
  have hD_disc : DiscreteTopology D := by
    obtain ⟨r, hr_pos, hr_lb⟩ := hD_norm_lb
    have hzero_open : IsOpen ({(0 : D)} : Set D) := by
      have heq : ({(0 : D)} : Set D) =
          (fun d : D ↦ ((d : Wᗮ) : E)) ⁻¹' Metric.ball (0 : E) r := by
        ext d
        simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
        refine ⟨fun hd ↦ by simp [hd, hr_pos], fun hd ↦ ?_⟩
        by_contra hd0
        linarith [hr_lb d hd0]
      rw [heq]
      exact Metric.isOpen_ball.preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    rw [discreteTopology_iff_isOpen_singleton]
    intro d
    have heq : ({d} : Set D) = (fun x : D ↦ x - d) ⁻¹' {(0 : D)} := by
      ext x; simp [sub_eq_zero]
    rw [heq]
    exact hzero_open.preimage (continuous_id.sub continuous_const)
  let L : Submodule ℤ E := (B ⊓ Wᗮ.toAddSubgroup).toIntSubmodule
  let eLD : L ≃+ D :=
    { toFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun d := ⟨((d : Wᗮ) : E), d.2, (d : Wᗮ).2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl }
  have hL_disc : DiscreteTopology L := by
    have heLD_cont : Continuous eLD :=
      ((continuous_subtype_val.subtype_mk _).subtype_mk _)
    exact hD_disc.of_continuous_injective heLD_cont eLD.injective
  have _ : Module.Finite ℤ L := instModuleFinite_of_discrete_submodule L
  have hL_fg : AddGroup.FG L := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := ℤ) (M := L)
    refine AddGroup.fg_iff.mpr ⟨(S : Set L), eq_top_iff.mpr fun x _ ↦ ?_, S.finite_toSet⟩
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ AddSubgroup.closure (S : Set L))
      (fun _ hy ↦ AddSubgroup.subset_closure hy) (AddSubgroup.zero_mem _)
      (fun _ _ _ _ ha hb ↦ AddSubgroup.add_mem _ ha hb)
      (fun c _ _ ha ↦ AddSubgroup.zsmul_mem _ ha c)
      (by rw [hS]; trivial)
  have hD_fg : AddGroup.FG D := AddGroup.fg_of_surjective (f := eLD.toAddMonoidHom) eLD.surjective
  have _ : Group.FG (Multiplicative D) := AddGroup.fg_iff_mul_fg.mp hD_fg
  have hW_cg : TopologicalGroup.IsCompactlyGenerated (Multiplicative W) :=
    TopologicalGroup.isCompactlyGenerated_multiplicative_of_finiteDimensional
  have hD_cg : TopologicalGroup.IsCompactlyGenerated (Multiplicative D) :=
    TopologicalGroup.isCompactlyGenerated_of_fg _
  exact (hW_cg.prod hD_cg).of_continuousMulEquiv eBD.symm

private lemma closed_embedding_euclidean_prod_int (m n : ℕ) :
    ∃ (B : AddSubgroup (EuclideanSpace ℝ (Fin (m + n)))),
      IsClosed (B : Set (EuclideanSpace ℝ (Fin (m + n)))) ∧
      Nonempty
        ((Multiplicative (EuclideanSpace ℝ (Fin m)) × (Fin n → Multiplicative ℤ)) ≃ₜ*
          Multiplicative B) := by
  let E := EuclideanSpace ℝ (Fin (m + n))
  let eLp_m := EuclideanSpace.equiv (Fin m) ℝ
  let eLp_mn := EuclideanSpace.equiv (Fin (m + n)) ℝ
  let S := Multiplicative (EuclideanSpace ℝ (Fin m)) × (Fin n → Multiplicative ℤ)
  let ι : S →ₜ* Multiplicative E :=
    { toFun p := Multiplicative.ofAdd (eLp_mn.symm (Fin.append
        (eLp_m (Multiplicative.toAdd p.1))
        (fun j ↦ ((Multiplicative.toAdd (p.2 j) : ℤ) : ℝ))))
      map_one' := by
        apply Multiplicative.toAdd.injective; apply eLp_mn.injective; ext k
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [eLp_mn, eLp_m]
      map_mul' p₁ p₂ := by
        apply Multiplicative.toAdd.injective; apply eLp_mn.injective; ext k
        rw [toAdd_mul, map_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, eLp_mn.apply_symm_apply,
          eLp_mn.apply_symm_apply, eLp_mn.apply_symm_apply, Pi.add_apply]
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
        · rw [Fin.append_left, Fin.append_left, Fin.append_left, Prod.fst_mul, toAdd_mul,
            map_add, Pi.add_apply]
        · rw [Fin.append_right, Fin.append_right, Fin.append_right, Prod.snd_mul, Pi.mul_apply,
            toAdd_mul, Int.cast_add]
      continuous_toFun :=
        continuous_ofAdd.comp (eLp_mn.symm.continuous.comp (continuous_pi fun k ↦ by
          refine Fin.addCases (motive := fun k ↦
            Continuous fun p : S ↦ Fin.append (eLp_m (Multiplicative.toAdd p.1))
              (fun j ↦ ((Multiplicative.toAdd (p.2 j) : ℤ) : ℝ)) k)
            (fun i ↦ ?_) (fun j ↦ ?_) k
          · simp_rw [Fin.append_left]
            exact (continuous_apply i).comp
              (eLp_m.continuous.comp (continuous_toAdd.comp continuous_fst))
          · simp_rw [Fin.append_right]
            exact continuous_of_discreteTopology.comp ((continuous_apply j).comp continuous_snd))) }
  have hι_inj : Function.Injective ι := by
    intro p₁ p₂ h
    have he := congrArg (fun x ↦ eLp_mn (Multiplicative.toAdd x)) h
    refine Prod.ext (Multiplicative.toAdd.injective (eLp_m.injective (funext fun i ↦ ?_)))
      (funext fun j ↦ Multiplicative.toAdd.injective (Int.cast_injective (α := ℝ) ?_))
    · simpa [ι, eLp_mn, eLp_m] using congrFun he (Fin.castAdd n i)
    · simpa [ι, eLp_mn] using congrFun he (Fin.natAdd m j)
  let Bmul : Subgroup (Multiplicative E) := ι.toMonoidHom.range
  have hBmul_closed : IsClosed (Bmul : Set (Multiplicative E)) := by
    have heq : (Bmul : Set (Multiplicative E)) =
        {w : Multiplicative E |
          ∀ j : Fin n,
            ((Multiplicative.toAdd w (Fin.natAdd m j) : ℝ) : UnitAddCircle) = 0} := by
      ext w
      simp only [Bmul, SetLike.mem_coe, MonoidHom.mem_range, ContinuousMonoidHom.coe_toMonoidHom,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨x, k⟩, rfl⟩ j
        have hv : Multiplicative.toAdd (ι (x, k)) (Fin.natAdd m j) =
            ((Multiplicative.toAdd (k j) : ℤ) : ℝ) := by
          change (eLp_mn (Multiplicative.toAdd (ι (x, k)))) (Fin.natAdd m j) = _
          simp [ι, eLp_mn]
        change ((Multiplicative.toAdd (ι (x, k)) (Fin.natAdd m j) : ℝ) : UnitAddCircle) = 0
        rw [hv, ← zsmul_one (Multiplicative.toAdd (k j))]
        exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨Multiplicative.toAdd (k j), rfl⟩
      · intro hw
        choose k hk using fun j : Fin n ↦
          AddSubgroup.mem_zmultiples_iff.mp ((AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (hw j))
        let x : Multiplicative (EuclideanSpace ℝ (Fin m)) :=
          Multiplicative.ofAdd (eLp_m.symm fun i ↦ Multiplicative.toAdd w (Fin.castAdd n i))
        refine ⟨(x, fun j ↦ Multiplicative.ofAdd (k j)), ?_⟩
        apply Multiplicative.toAdd.injective; apply eLp_mn.injective; ext idx
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · change (eLp_mn (eLp_mn.symm _)) (Fin.castAdd n i) = _
          rw [eLp_mn.apply_symm_apply, Fin.append_left]
          change (eLp_m (eLp_m.symm _)) i = _
          rw [eLp_m.apply_symm_apply]
          rfl
        · change (eLp_mn (eLp_mn.symm _)) (Fin.natAdd m j) = _
          rw [eLp_mn.apply_symm_apply, Fin.append_right, toAdd_ofAdd]
          have hkj := hk j
          rw [zsmul_one] at hkj
          exact hkj
    rw [heq]
    simp_rw [Set.ofPred_forall]
    refine isClosed_iInter fun j ↦ isClosed_singleton.preimage ?_
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_apply (Fin.natAdd m j)).comp (eLp_mn.continuous.comp continuous_toAdd))
  let eS_alg : S ≃* Bmul := MulEquiv.ofBijective (ι.toMonoidHom.rangeRestrict)
    ⟨fun a b h ↦ hι_inj (congrArg Subtype.val h), fun ⟨y, p, hp⟩ ↦ ⟨p, Subtype.ext hp⟩⟩
  have heS_cont : Continuous eS_alg := ι.continuous.subtype_mk _
  have heS_inv_cont : Continuous eS_alg.symm := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨p₀, hp₀⟩ := eS_alg.surjective y
    have hcont1 : ContinuousAt (fun z : Bmul ↦ (eS_alg.symm z).1) y := by
      have heq1 : (fun z : Bmul ↦ (eS_alg.symm z).1) =
          fun z : Bmul ↦
            Multiplicative.ofAdd
              (eLp_m.symm fun i ↦ Multiplicative.toAdd z.1 (Fin.castAdd n i)) := by
        ext1 z
        obtain ⟨p, rfl⟩ := eS_alg.surjective z
        rw [eS_alg.symm_apply_apply]
        apply Multiplicative.toAdd.injective; apply eLp_m.injective; ext i
        change _ = (eLp_mn (Multiplicative.toAdd (ι p))) (Fin.castAdd n i)
        simp [ι, eLp_mn, eLp_m]
      rw [heq1]
      exact (continuous_ofAdd.comp (eLp_m.symm.continuous.comp (continuous_pi fun i ↦
        (continuous_apply (Fin.castAdd n i)).comp
          (eLp_mn.continuous.comp (continuous_toAdd.comp continuous_subtype_val))))).continuousAt
    have hcont2 : ContinuousAt (fun z : Bmul ↦ (eS_alg.symm z).2) y := by
      rw [continuousAt_pi]
      intro j
      let U : Set Bmul :=
        ((↑) : Bmul → Multiplicative E) ⁻¹'
          ((homeomorphMult E).symm '' Metric.ball (Multiplicative.toAdd y.1) (1 / 2))
      have hU_open : IsOpen U :=
        ((homeomorphMult E).isOpenMap _ Metric.isOpen_ball).preimage continuous_subtype_val
      have hyU : y ∈ U := ⟨Multiplicative.toAdd y.1, Metric.mem_ball_self (by norm_num), rfl⟩
      have hev : (fun z : Bmul ↦ (eS_alg.symm z).2 j) =ᶠ[𝓝 y] fun _ ↦ (eS_alg.symm y).2 j := by
        filter_upwards [hU_open.mem_nhds hyU] with z hz
        obtain ⟨v, hv, hvz⟩ := hz
        have hv_eq : v = Multiplicative.toAdd z.1 := by
          simpa [homeomorphMult] using congrArg (homeomorphMult E) hvz
        have hdist : ‖Multiplicative.toAdd z.1 - Multiplicative.toAdd y.1‖ < 1 / 2 := by
          simpa [Metric.mem_ball, dist_eq_norm, hv_eq] using hv
        have hcoord := (PiLp.norm_apply_le (Multiplicative.toAdd z.1 - Multiplicative.toAdd y.1)
          (Fin.natAdd m j)).trans_lt hdist
        obtain ⟨pz, hpz⟩ := eS_alg.surjective z
        have hz_eq : (eS_alg.symm z).2 j = pz.2 j := by rw [← hpz, eS_alg.symm_apply_apply]
        have hy_eq : (eS_alg.symm y).2 j = p₀.2 j := by rw [← hp₀, eS_alg.symm_apply_apply]
        have hval_z : Multiplicative.toAdd z.1 (Fin.natAdd m j) =
            ((Multiplicative.toAdd (pz.2 j) : ℤ) : ℝ) := by
          rw [← hpz]; change (eLp_mn (Multiplicative.toAdd (ι pz))) (Fin.natAdd m j) = _
          simp [ι, eLp_mn]
        have hval_y : Multiplicative.toAdd y.1 (Fin.natAdd m j) =
            ((Multiplicative.toAdd (p₀.2 j) : ℤ) : ℝ) := by
          rw [← hp₀]; change (eLp_mn (Multiplicative.toAdd (ι p₀))) (Fin.natAdd m j) = _
          simp [ι, eLp_mn]
        rw [PiLp.sub_apply, Real.norm_eq_abs, hval_z, hval_y] at hcoord
        have hdiff_r :
            ((|Multiplicative.toAdd (pz.2 j) - Multiplicative.toAdd (p₀.2 j)| : ℤ) : ℝ) <
              ((1 : ℤ) : ℝ) := by
          push_cast
          linarith
        have hsub0 : Multiplicative.toAdd (pz.2 j) - Multiplicative.toAdd (p₀.2 j) = 0 :=
          Int.abs_lt_one_iff.mp (Int.cast_lt.mp hdiff_r)
        rw [hz_eq, hy_eq]
        exact Multiplicative.toAdd.injective (sub_eq_zero.mp hsub0)
      exact continuousAt_const.congr hev.symm
    exact hcont1.prodMk hcont2
  let eS : S ≃ₜ* Bmul := ContinuousMulEquiv.mk'
    { toEquiv := eS_alg.toEquiv
      continuous_toFun := heS_cont
      continuous_invFun := heS_inv_cont } (map_mul eS_alg)
  let B : AddSubgroup E := Bmul.toAddSubgroup
  have hB_closed : IsClosed (B : Set E) := hBmul_closed.preimage continuous_ofAdd
  let eBmul : Bmul ≃ₜ* Multiplicative B :=
    { toFun b := Multiplicative.ofAdd ⟨Multiplicative.toAdd b.1, b.2⟩
      invFun b := ⟨Multiplicative.ofAdd (Multiplicative.toAdd b).1, (Multiplicative.toAdd b).2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      continuous_toFun :=
        continuous_ofAdd.comp ((continuous_toAdd.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun :=
        (continuous_ofAdd.comp (continuous_subtype_val.comp continuous_toAdd)).subtype_mk _ }
  exact ⟨B, hB_closed, ⟨eS.trans eBmul⟩⟩

end ClosedSubgroupHelpers

namespace TopologicalGroup

/-- Every closed subgroup of a compactly generated Hausdorff locally compact abelian group is
compactly generated. -/
theorem IsCompactlyGenerated.of_isClosed {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) (hG : IsCompactlyGenerated G) :
    IsCompactlyGenerated H := by
  have _ : LocallyCompactSpace H := hH.locallyCompactSpace
  rw [isCompactlyGenerated_iff_isLocallyEuclidean_pontryaginDual] at hG ⊢
  let Γ := PontryaginDual G
  have _ : LocallyConnectedSpace Γ := hG.locallyConnectedSpace
  let U : OpenSubgroup Γ := ⟨Subgroup.connectedComponentOfOne Γ, isOpen_connectedComponent⟩
  have _ : LocallyCompactSpace U := U.isClosed.locallyCompactSpace
  have _ : ConnectedSpace U := by
    rw [connectedSpace_iff_univ]
    refine ⟨Set.univ_nonempty, ?_⟩
    have hpre : IsPreconnected ((Subtype.val : U → Γ) '' Set.univ) := by
      rw [Set.image_univ, Subtype.range_coe_subtype]
      exact isPreconnected_connectedComponent
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp hpre
  obtain ⟨m, n, ⟨eU⟩⟩ := IsLocallyEuclidean.exists_connected_euclidean_prod_torus
    (IsLocallyEuclidean.openSubgroup hG U)
  let L : Subgroup Γ := PontryaginDual.dualAnnihilator H
  have hL_closed : IsClosed (L : Set Γ) := PontryaginDual.isClosed_dualAnnihilator H
  let q : Γ →ₜ* (Γ ⧸ L) := ⟨QuotientGroup.mk' L, QuotientGroup.continuous_mk⟩
  have hq_open : IsOpenMap q := QuotientGroup.isOpenMap_coe (G := Γ) (N := L)
  let U' : OpenSubgroup (Γ ⧸ L) :=
    ⟨U.toSubgroup.map q.toMonoidHom, hq_open _ U.isOpen⟩
  let φ : U →* U' :=
    { toFun u := ⟨q u.1, ⟨u.1, u.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one q)
      map_mul' u₁ u₂ := Subtype.ext (map_mul q u₁.1 u₂.1) }
  have hφ_cont : Continuous φ := (q.continuous.comp continuous_subtype_val).subtype_mk _
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨_, ⟨u, hu, rfl⟩⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  have hφ_open : IsOpenMap φ := by
    intro W hW
    have hW_gam : IsOpen (((↑) : U → Γ) '' W) :=
      U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W hW
    have hq_img : IsOpen (q '' (((↑) : U → Γ) '' W)) := hq_open _ hW_gam
    have himg : φ '' W = ((↑) : U' → Γ ⧸ L) ⁻¹' (q '' (((↑) : U → Γ) '' W)) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨u, huW, rfl⟩
        exact ⟨u.1, ⟨u, huW, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, huW, rfl⟩, hqu⟩
        exact ⟨u, huW, Subtype.ext hqu⟩
    rw [himg]
    exact hq_img.preimage continuous_subtype_val
  let eQuotU : (U ⧸ φ.ker) ≃ₜ* U' :=
    ContinuousMulEquiv.quotientKerEquivOfSurjective φ (hφ_open.isStrictMap hφ_cont) hφ_surj
  have hker_closed : IsClosed (φ.ker : Set U) := isClosed_singleton.preimage hφ_cont
  let eDualU : PontryaginDual U ≃ₜ*
      Multiplicative (EuclideanSpace ℝ (Fin m)) × (Fin n → Multiplicative ℤ) :=
    ((PontryaginDual.congr eU).trans (PontryaginDual.prodMulEquiv _ _)).trans
      (prodCongrMulEquiv (SchwartzBruhat.pontryaginDualEuclideanSpaceEquiv m)
        (SchwartzBruhat.pontryaginDualUnitAddTorusEquiv n))
  obtain ⟨Bambient, hBambient_closed, ⟨eAmb⟩⟩ := closed_embedding_euclidean_prod_int m n
  let eToAmb : PontryaginDual U ≃ₜ* Multiplicative Bambient := eDualU.trans eAmb
  let K_sub : Subgroup (Multiplicative Bambient) :=
    (PontryaginDual.dualAnnihilator φ.ker).map eToAmb.toMonoidHom
  have hK_closed_amb : IsClosed (K_sub : Set (Multiplicative Bambient)) := by
    have hcl : IsClosed (PontryaginDual.dualAnnihilator φ.ker : Set (PontryaginDual U)) :=
      PontryaginDual.isClosed_dualAnnihilator φ.ker
    rw [show (K_sub : Set (Multiplicative Bambient)) =
        eToAmb.symm ⁻¹' (PontryaginDual.dualAnnihilator φ.ker : Set _) from by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hEq : eToAmb.symm (eToAmb.toMonoidHom x) = x := eToAmb.symm_apply_apply x
        rw [Set.mem_preimage, hEq]
        exact hx
      · intro hy
        exact ⟨eToAmb.symm y, hy, eToAmb.apply_symm_apply y⟩]
    exact hcl.preimage eToAmb.symm.continuous
  let K_add : AddSubgroup Bambient :=
    { carrier := Multiplicative.ofAdd ⁻¹' (K_sub : Set (Multiplicative Bambient))
      zero_mem' := K_sub.one_mem
      add_mem' ha hb := K_sub.mul_mem ha hb
      neg_mem' ha := K_sub.inv_mem ha }
  let B : AddSubgroup (EuclideanSpace ℝ (Fin (m + n))) := K_add.map Bambient.subtype
  have hB_closed : IsClosed (B : Set (EuclideanSpace ℝ (Fin (m + n)))) := by
    have hK_add_closed : IsClosed (K_add : Set Bambient) :=
      hK_closed_amb.preimage continuous_ofAdd
    have himg : (B : Set (EuclideanSpace ℝ (Fin (m + n)))) =
        ((↑) : Bambient → EuclideanSpace ℝ (Fin (m + n))) '' (K_add : Set Bambient) := rfl
    rw [himg]
    exact hBambient_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
      hK_add_closed
  have hinv_mem : ∀ y : K_sub, eToAmb.symm y.1 ∈ PontryaginDual.dualAnnihilator φ.ker :=
    fun y ↦ by
      obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
      have hx' : eToAmb.symm y.1 = x := by rw [← hxy]; exact eToAmb.symm_apply_apply x
      rwa [hx']
  let eAnn_K : PontryaginDual.dualAnnihilator φ.ker ≃ₜ* K_sub :=
    { toFun x := ⟨eToAmb x.1, Subgroup.mem_map_of_mem _ x.2⟩
      invFun y := ⟨eToAmb.symm y.1, hinv_mem y⟩
      left_inv x := Subtype.ext (eToAmb.symm_apply_apply x.1)
      right_inv y := Subtype.ext (eToAmb.apply_symm_apply y.1)
      map_mul' x₁ x₂ := Subtype.ext (map_mul eToAmb x₁.1 x₂.1)
      continuous_toFun := (eToAmb.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (eToAmb.symm.continuous.comp continuous_subtype_val).subtype_mk hinv_mem }
  have hb_amb : ∀ b : Multiplicative B, (Multiplicative.toAdd b).1 ∈ Bambient := fun b ↦ by
    obtain ⟨x, _, hx_eq⟩ := (Multiplicative.toAdd b).2
    exact hx_eq ▸ x.2
  have hb_ksub : ∀ b : Multiplicative B,
      Multiplicative.ofAdd ⟨(Multiplicative.toAdd b).1, hb_amb b⟩ ∈ K_sub := fun b ↦ by
    obtain ⟨x, hx, hx_eq⟩ := (Multiplicative.toAdd b).2
    have hx_sub : (⟨(Multiplicative.toAdd b).1, hb_amb b⟩ : Bambient) = x :=
      Subtype.ext hx_eq.symm
    exact hx_sub.symm ▸ hx
  let eK_B : K_sub ≃ₜ* Multiplicative B :=
    { toFun y := Multiplicative.ofAdd ⟨(Multiplicative.toAdd y.1 : Bambient).1,
        ⟨Multiplicative.toAdd y.1, y.2, rfl⟩⟩
      invFun b := ⟨Multiplicative.ofAdd ⟨(Multiplicative.toAdd b).1, hb_amb b⟩, hb_ksub b⟩
      left_inv y := Subtype.ext rfl
      right_inv b := Multiplicative.toAdd.injective (Subtype.ext rfl)
      map_mul' _ _ := Multiplicative.toAdd.injective (Subtype.ext rfl)
      continuous_toFun :=
        continuous_ofAdd.comp
          ((continuous_subtype_val.comp (continuous_toAdd.comp continuous_subtype_val)).subtype_mk
            _)
      continuous_invFun :=
        (continuous_ofAdd.comp ((continuous_subtype_val.comp continuous_toAdd).subtype_mk
          hb_amb)).subtype_mk hb_ksub }
  let eQDual : PontryaginDual (U ⧸ φ.ker) ≃ₜ* Multiplicative B :=
    ((PontryaginDual.quotientDualEquivDualAnnihilator hker_closed).trans eAnn_K).trans eK_B
  have hQDual_cg : IsCompactlyGenerated (PontryaginDual (U ⧸ φ.ker)) :=
    (isCompactlyGenerated_closed_addSubgroup_euclideanSpace (m + n) B
      hB_closed).of_continuousMulEquiv eQDual.symm
  have hQDual_euc :
      TopologicalSpace.IsLocallyEuclidean (PontryaginDual (PontryaginDual (U ⧸ φ.ker))) :=
    (isCompactlyGenerated_iff_isLocallyEuclidean_pontryaginDual).mp hQDual_cg
  have hQuotU_euc : TopologicalSpace.IsLocallyEuclidean (U ⧸ φ.ker) :=
    hQDual_euc.of_homeomorph (PontryaginDual.bidualEquiv (U ⧸ φ.ker)).toHomeomorph.symm
  have hU'_euc : TopologicalSpace.IsLocallyEuclidean U' :=
    hQuotU_euc.of_homeomorph eQuotU.toHomeomorph
  have hGamQ_euc : TopologicalSpace.IsLocallyEuclidean (Γ ⧸ L) :=
    IsLocallyEuclidean.of_openSubgroup hU'_euc
  exact hGamQ_euc.of_homeomorph
    (PontryaginDual.quotientDualAnnihilatorEquivSubgroupDual hH).toHomeomorph

/-- A Hausdorff locally compact abelian group is both compactly generated and locally Euclidean if
and only if it is topologically isomorphic to `Multiplicative (ElementaryAbelianGroup sig)` for
some `sig : ElementaryLieSignature`. -/
theorem isCompactlyGenerated_and_isLocallyEuclidean_iff_elementaryAbelian
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    (IsCompactlyGenerated G ∧ TopologicalSpace.IsLocallyEuclidean G) ↔
      ∃ sig : SchwartzBruhat.ElementaryLieSignature,
        Nonempty (G ≃ₜ* Multiplicative (SchwartzBruhat.ElementaryAbelianGroup sig)) := by
  constructor
  · rintro ⟨hCG, hEuc⟩
    obtain ⟨m, n, D, _, _, _, _, ⟨e⟩⟩ :=
      IsLocallyEuclidean.exists_continuousMulEquiv_euclidean_prod_torus_prod_discrete hEuc
    let projD :
        (Multiplicative (EuclideanSpace ℝ (Fin m)) ×
          Multiplicative (UnitAddTorus (Fin n)) × D) →* D :=
      (MonoidHom.snd _ _).comp (MonoidHom.snd _ _)
    have hD_cg : IsCompactlyGenerated D :=
      (hCG.of_continuousMulEquiv e).of_surjective (f := projD)
        (continuous_snd.comp continuous_snd) fun d ↦ ⟨(1, 1, d), rfl⟩
    have _ : Group.FG D :=
      (isCompactlyGenerated_iff_fg_of_discreteTopology D).mp hD_cg
    have _ : AddGroup.FG (Additive D) := GroupFG.iff_add_fg.mp inferInstance
    obtain ⟨r, l, d, ⟨eAdd⟩⟩ := SchwartzBruhat.exists_addEquiv_discreteFactor (D := Additive D)
    let sig : SchwartzBruhat.ElementaryLieSignature := ⟨m, n, r, l, d⟩
    let eD : D ≃ₜ* Multiplicative (SchwartzBruhat.DiscreteFactor sig) :=
      { toFun x := Multiplicative.ofAdd (eAdd (Additive.ofMul x))
        invFun y := Additive.toMul (eAdd.symm (Multiplicative.toAdd y))
        left_inv x := by simp
        right_inv y := by simp
        map_mul' x y := by simp [ofMul_mul, map_add, ofAdd_add]
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    let e1 := prodCongrMulEquiv
      (ContinuousMulEquiv.refl (Multiplicative (EuclideanSpace ℝ (Fin m))))
      (prodCongrMulEquiv (ContinuousMulEquiv.refl (Multiplicative (UnitAddTorus (Fin n)))) eD)
    let e2 := prodCongrMulEquiv
      (ContinuousMulEquiv.refl (Multiplicative (EuclideanSpace ℝ (Fin m))))
      (multProdEquiv (UnitAddTorus (Fin n)) (SchwartzBruhat.DiscreteFactor sig)).symm
    let e3 := (multProdEquiv (EuclideanSpace ℝ (Fin m))
      (UnitAddTorus (Fin n) × SchwartzBruhat.DiscreteFactor sig)).symm
    exact ⟨sig, ⟨(e.trans e1).trans (e2.trans e3)⟩⟩
  · rintro ⟨sig, ⟨e⟩⟩
    exact ⟨(isCompactlyGenerated_multiplicative_elementaryAbelianGroup sig).of_continuousMulEquiv
        e.symm,
      (SchwartzBruhat.isLocallyEuclidean_multiplicative_elementaryAbelianGroup sig).of_homeomorph
        e.toHomeomorph.symm⟩

/-- Explicit four-factor product classification of compactly generated locally Euclidean Hausdorff
LCA groups: `G ≃ₜ* ℝ^m × 𝕋^n × ℤ^k × F` with `F : Type u` finite and discrete. -/
theorem isCompactlyGenerated_and_isLocallyEuclidean_iff_prod_factors
    {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    (IsCompactlyGenerated G ∧ TopologicalSpace.IsLocallyEuclidean G) ↔
      ∃ (m n k : ℕ) (F : Type u) (_ : CommGroup F) (_ : TopologicalSpace F)
        (_ : IsTopologicalGroup F) (_ : Finite F) (_ : DiscreteTopology F),
        Nonempty (G ≃ₜ*
          Multiplicative (EuclideanSpace ℝ (Fin m)) ×
            Multiplicative (UnitAddTorus (Fin n)) ×
            (Fin k → Multiplicative ℤ) × F) := by
  constructor
  · intro h
    obtain ⟨sig, ⟨e⟩⟩ := isCompactlyGenerated_and_isLocallyEuclidean_iff_elementaryAbelian.mp h
    let F : Type u := ULift.{u} (Multiplicative (SchwartzBruhat.TorsionFactor sig))
    let eF : Multiplicative (SchwartzBruhat.TorsionFactor sig) ≃ₜ* F :=
      (uliftMulEquiv (Multiplicative (SchwartzBruhat.TorsionFactor sig))).symm
    let e1 := multProdEquiv (EuclideanSpace ℝ (Fin sig.realDim))
      (UnitAddTorus (Fin sig.torusDim) × SchwartzBruhat.DiscreteFactor sig)
    let e2 := prodCongrMulEquiv
      (ContinuousMulEquiv.refl (Multiplicative (EuclideanSpace ℝ (Fin sig.realDim))))
      (multProdEquiv (UnitAddTorus (Fin sig.torusDim)) (SchwartzBruhat.DiscreteFactor sig))
    let e3 := prodCongrMulEquiv
      (ContinuousMulEquiv.refl (Multiplicative (EuclideanSpace ℝ (Fin sig.realDim))))
      (prodCongrMulEquiv
        (ContinuousMulEquiv.refl (Multiplicative (UnitAddTorus (Fin sig.torusDim))))
        ((multProdEquiv (Fin sig.freeRank → ℤ) (SchwartzBruhat.TorsionFactor sig)).trans
          (prodCongrMulEquiv (multPiEquiv fun _ : Fin sig.freeRank ↦ ℤ) eF)))
    have _ : Finite F := Equiv.ulift.finite_iff.mpr inferInstance
    exact ⟨sig.realDim, sig.torusDim, sig.freeRank, F, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ⟨((e.trans e1).trans e2).trans e3⟩⟩
  · rintro ⟨m, n, k, F, _, _, _, _, _, ⟨e⟩⟩
    have h1_cg : IsCompactlyGenerated (Multiplicative (EuclideanSpace ℝ (Fin m))) :=
      isCompactlyGenerated_multiplicative_of_finiteDimensional
    have h2_cg : IsCompactlyGenerated (Multiplicative (UnitAddTorus (Fin n))) :=
      isCompactlyGenerated_of_compactSpace _
    have h3_cg : IsCompactlyGenerated (Fin k → Multiplicative ℤ) :=
      isCompactlyGenerated_of_fg _
    have h4_cg : IsCompactlyGenerated F := isCompactlyGenerated_of_compactSpace _
    have hProd_cg : IsCompactlyGenerated
        (Multiplicative (EuclideanSpace ℝ (Fin m)) ×
          Multiplicative (UnitAddTorus (Fin n)) × (Fin k → Multiplicative ℤ) × F) :=
      h1_cg.prod (h2_cg.prod (h3_cg.prod h4_cg))
    let eCont :
        (Multiplicative (EuclideanSpace ℝ (Fin m)) ×
          Multiplicative (UnitAddTorus (Fin n)) × (Fin k → Multiplicative ℤ) × F) ≃ₜ
        ((EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n)) ×
          ((Fin k → Multiplicative ℤ) × F)) :=
      { toFun p := ((Multiplicative.toAdd p.1, Multiplicative.toAdd p.2.1), p.2.2)
        invFun q := (Multiplicative.ofAdd q.1.1, Multiplicative.ofAdd q.1.2, q.2)
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun :=
          ((continuous_toAdd.comp continuous_fst).prodMk
            (continuous_toAdd.comp (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd)
        continuous_invFun :=
          (continuous_ofAdd.comp (continuous_fst.comp continuous_fst)).prodMk
            ((continuous_ofAdd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd) }
    have hBase : TopologicalSpace.IsLocallyEuclidean
        ((EuclideanSpace ℝ (Fin m) × UnitAddTorus (Fin n)) ×
          ((Fin k → Multiplicative ℤ) × F)) :=
      ⟨m + n, ((TopologicalSpace.isLocallyEuclideanOfDim_euclideanSpace m).prod
        (TopologicalSpace.isLocallyEuclideanOfDim_unitAddTorus n)).prod_discrete⟩
    have hProd_euc : TopologicalSpace.IsLocallyEuclidean
        (Multiplicative (EuclideanSpace ℝ (Fin m)) ×
          Multiplicative (UnitAddTorus (Fin n)) × (Fin k → Multiplicative ℤ) × F) :=
      hBase.of_homeomorph eCont.symm
    exact ⟨hProd_cg.of_continuousMulEquiv e.symm, hProd_euc.of_homeomorph e.toHomeomorph.symm⟩

end TopologicalGroup

/-! ### Section 3: The Directed Exhaustion $\mathrm{CG}(G)$ and Colimit Property -/

namespace SchwartzBruhat

/-- A compactly generated open subgroup of a topological group `G`. -/
structure CompactlyGeneratedOpenSubgroup (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The underlying open subgroup of `G`. -/
  toOpenSubgroup : OpenSubgroup G
  /-- Witness that `toOpenSubgroup` is compactly generated. -/
  isCompactlyGenerated' : TopologicalGroup.IsCompactlyGenerated toOpenSubgroup

namespace CompactlyGeneratedOpenSubgroup

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Injectivity of `toOpenSubgroup`. -/
theorem toOpenSubgroup_injective :
    Function.Injective (toOpenSubgroup : CompactlyGeneratedOpenSubgroup G → OpenSubgroup G)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `SetLike` instance viewing a `CompactlyGeneratedOpenSubgroup G` as a subset of `G`. -/
instance instSetLike : SetLike (CompactlyGeneratedOpenSubgroup G) G where
  coe H := H.toOpenSubgroup
  coe_injective _ _ h := toOpenSubgroup_injective (SetLike.ext' h)

/-- `SubgroupClass` instance for `CompactlyGeneratedOpenSubgroup G`. -/
instance instSubgroupClass : SubgroupClass (CompactlyGeneratedOpenSubgroup G) G where
  mul_mem {H} := H.toOpenSubgroup.mul_mem
  one_mem H := H.toOpenSubgroup.one_mem
  inv_mem {H} := H.toOpenSubgroup.inv_mem

/-- Coercion from `CompactlyGeneratedOpenSubgroup G` to `OpenSubgroup G`. -/
instance instCoeOut :
    CoeOut (CompactlyGeneratedOpenSubgroup G) (OpenSubgroup G) :=
  ⟨toOpenSubgroup⟩

/-- Coercion from `CompactlyGeneratedOpenSubgroup G` to `Subgroup G`. -/
instance instCoeOutSubgroup :
    CoeOut (CompactlyGeneratedOpenSubgroup G) (Subgroup G) :=
  ⟨fun H ↦ H.toOpenSubgroup.toSubgroup⟩

/-- Extensionality for `CompactlyGeneratedOpenSubgroup G`. -/
@[ext]
theorem ext {H₁ H₂ : CompactlyGeneratedOpenSubgroup G} (h : ∀ x : G, x ∈ H₁ ↔ x ∈ H₂) :
    H₁ = H₂ :=
  SetLike.ext h

@[simp]
theorem coe_toOpenSubgroup (H : CompactlyGeneratedOpenSubgroup G) :
    ((H.toOpenSubgroup : OpenSubgroup G) : Set G) = H :=
  rfl

@[simp]
theorem coe_toSubgroup (H : CompactlyGeneratedOpenSubgroup G) :
    ((H : Subgroup G) : Set G) = H :=
  rfl

@[simp]
theorem mem_toOpenSubgroup (H : CompactlyGeneratedOpenSubgroup G) (x : G) :
    x ∈ H.toOpenSubgroup ↔ x ∈ H :=
  Iff.rfl

/-- Every `H : CompactlyGeneratedOpenSubgroup G` is open in `G`. -/
theorem isOpen (H : CompactlyGeneratedOpenSubgroup G) : IsOpen (H : Set G) :=
  H.toOpenSubgroup.isOpen

/-- Every `H : CompactlyGeneratedOpenSubgroup G` is compactly generated. -/
theorem isCompactlyGenerated (H : CompactlyGeneratedOpenSubgroup G) :
    TopologicalGroup.IsCompactlyGenerated H :=
  H.isCompactlyGenerated'

/-- Partial order on `CompactlyGeneratedOpenSubgroup G` by set inclusion. -/
instance instPartialOrder : PartialOrder (CompactlyGeneratedOpenSubgroup G) :=
  PartialOrder.ofSetLike (CompactlyGeneratedOpenSubgroup G)

/-- Definitional characterization of `≤` on `CompactlyGeneratedOpenSubgroup G`. -/
theorem le_def (H₁ H₂ : CompactlyGeneratedOpenSubgroup G) :
    (H₁ ≤ H₂) = ((H₁ : Set G) ⊆ (H₂ : Set G)) :=
  rfl

@[simp, grind =]
theorem le_iff {H₁ H₂ : CompactlyGeneratedOpenSubgroup G} :
    H₁ ≤ H₂ ↔ H₁.toOpenSubgroup ≤ H₂.toOpenSubgroup :=
  Iff.rfl

/-- Inclusion preserves membership. -/
theorem mem_of_le {H₁ H₂ : CompactlyGeneratedOpenSubgroup G} (h : H₁ ≤ H₂) {x : G}
    (hx : x ∈ H₁) : x ∈ H₂ :=
  h hx

end Basic

section LatticeAndColimit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Join of two compactly generated open subgroups. -/
instance instMax : Max (CompactlyGeneratedOpenSubgroup G) where
  max H₁ H₂ :=
    { toOpenSubgroup := H₁.toOpenSubgroup ⊔ H₂.toOpenSubgroup
      isCompactlyGenerated' := by
        obtain ⟨K₁, hK₁_comp, hK₁_cl⟩ := H₁.isCompactlyGenerated
        obtain ⟨K₂, hK₂_comp, hK₂_cl⟩ := H₂.isCompactlyGenerated
        let H := H₁.toOpenSubgroup ⊔ H₂.toOpenSubgroup
        let ι₁ : H₁.toOpenSubgroup →* H := Subgroup.inclusion (le_sup_left :
          H₁.toOpenSubgroup.toSubgroup ≤ H.toSubgroup)
        let ι₂ : H₂.toOpenSubgroup →* H := Subgroup.inclusion (le_sup_right :
          H₂.toOpenSubgroup.toSubgroup ≤ H.toSubgroup)
        let K : Set H := (ι₁ '' K₁) ∪ (ι₂ '' K₂)
        refine ⟨K, (hK₁_comp.image (continuous_subtype_val.subtype_mk _)).union
          (hK₂_comp.image (continuous_subtype_val.subtype_mk _)), ?_⟩
        refine Subgroup.map_injective H.toSubgroup.subtype_injective ?_
        rw [Subgroup.map_top, Subgroup.range_subtype, MonoidHom.map_closure]
        have himg : H.toSubgroup.subtype '' K =
            (H₁.toOpenSubgroup.toSubgroup.subtype '' K₁) ∪
              (H₂.toOpenSubgroup.toSubgroup.subtype '' K₂) := by
          simp only [K, Set.image_union, ← Set.image_comp]
          rfl
        rw [himg, Subgroup.closure_union, ← MonoidHom.map_closure, ← MonoidHom.map_closure,
          hK₁_cl, hK₂_cl, Subgroup.map_top, Subgroup.map_top, Subgroup.range_subtype,
          Subgroup.range_subtype]
        exact (OpenSubgroup.toSubgroup_sup H₁.toOpenSubgroup H₂.toOpenSubgroup).symm }

@[simp]
theorem toOpenSubgroup_sup (H₁ H₂ : CompactlyGeneratedOpenSubgroup G) :
    (H₁ ⊔ H₂).toOpenSubgroup = H₁.toOpenSubgroup ⊔ H₂.toOpenSubgroup :=
  rfl

/-- `CompactlyGeneratedOpenSubgroup G` forms a join-semilattice under `⊔`. -/
instance instSemilatticeSup : SemilatticeSup (CompactlyGeneratedOpenSubgroup G) :=
  toOpenSubgroup_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

/-- `CompactlyGeneratedOpenSubgroup G` is directed upward under inclusion. -/
theorem isDirected : IsDirected (CompactlyGeneratedOpenSubgroup G) (· ≤ ·) :=
  inferInstance

variable [LocallyCompactSpace G]

/-- Every compact subset of a locally compact topological group `G` is contained in a compactly
generated open subgroup of `G`. -/
theorem exists_isCompact_subset {C : Set G} (hC : IsCompact C) :
    ∃ H : CompactlyGeneratedOpenSubgroup G, C ⊆ H := by
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let Hsub : Subgroup G := Subgroup.closure (C ∪ V)
  have hCV_sub : C ∪ V ⊆ (Hsub : Set G) := Subgroup.subset_closure
  have hH_open : IsOpen (Hsub : Set G) :=
    Hsub.isOpen_of_mem_nhds (Filter.mem_of_superset hV_nhds (subset_union_right.trans hCV_sub))
  let Hopen : OpenSubgroup G := ⟨Hsub, hH_open⟩
  let K : Set Hopen := ((↑) : Hopen → G) ⁻¹' (C ∪ V)
  have himg : ((↑) : Hopen → G) '' K = C ∪ V := by
    ext x
    simp only [K, Set.mem_image, Set.mem_preimage, Subtype.exists]
    exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx, fun hx ↦ ⟨x, hCV_sub hx, hx, rfl⟩⟩
  have hInd : Topology.IsInducing ((↑) : Hopen → G) := Topology.IsInducing.subtypeVal
  have hK_comp : IsCompact K :=
    hInd.isCompact_iff.mpr (by rw [himg]; exact hC.union hV_comp)
  have hK_cl : Subgroup.closure K = ⊤ := by
    refine Subgroup.map_injective Hopen.toSubgroup.subtype_injective ?_
    rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
    change Subgroup.closure (((↑) : Hopen → G) '' K) = Hsub
    rw [himg]
  exact ⟨⟨Hopen, ⟨K, hK_comp, hK_cl⟩⟩, subset_union_left.trans hCV_sub⟩

/-- A locally compact topological group admits at least one compactly generated open subgroup. -/
instance instNonempty : Nonempty (CompactlyGeneratedOpenSubgroup G) :=
  let ⟨H, _⟩ := exists_isCompact_subset (G := G) isCompact_empty
  ⟨H⟩

/-- Every element `g : G` belongs to some `H : CompactlyGeneratedOpenSubgroup G`. -/
theorem exists_mem_of_mem (g : G) :
    ∃ H : CompactlyGeneratedOpenSubgroup G, g ∈ H := by
  obtain ⟨H, hH⟩ := exists_isCompact_subset (isCompact_singleton (x := g))
  exact ⟨H, hH rfl⟩

/-- The compactly generated open subgroups of a locally compact topological group exhaust `G`. -/
theorem iSup_eq_top :
    (⨆ H : CompactlyGeneratedOpenSubgroup G, (H : Subgroup G)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨H, hg⟩ := exists_mem_of_mem g
  exact (le_iSup (fun H : CompactlyGeneratedOpenSubgroup G ↦ (H : Subgroup G)) H) hg

/-- **Filtered colimit universal property `(D.1.4.3)`**: any compatible family of continuous group
homomorphisms `f H : H →ₜ* A` defined on all `H : CompactlyGeneratedOpenSubgroup G` extends
uniquely to a continuous homomorphism `F : G →ₜ* A`. -/
theorem existsUnique_lift {A : Type*} [Group A] [TopologicalSpace A]
    (f : ∀ H : CompactlyGeneratedOpenSubgroup G, H →ₜ* A)
    (hf : ∀ {H₁ H₂ : CompactlyGeneratedOpenSubgroup G} (hle : H₁ ≤ H₂) (x : H₁),
      f H₂ ⟨x.1, hle x.2⟩ = f H₁ x) :
    ∃! F : G →ₜ* A, ∀ (H : CompactlyGeneratedOpenSubgroup G) (x : H), F x.1 = f H x := by
  classical
  have hwd : ∀ (H₁ H₂ : CompactlyGeneratedOpenSubgroup G) {g : G} (h1 : g ∈ H₁) (h2 : g ∈ H₂),
      f H₁ ⟨g, h1⟩ = f H₂ ⟨g, h2⟩ := fun H₁ H₂ {g} h1 h2 ↦ by
    have hsup1 := hf (le_sup_left : H₁ ≤ H₁ ⊔ H₂) ⟨g, h1⟩
    have hsup2 := hf (le_sup_right : H₂ ≤ H₁ ⊔ H₂) ⟨g, h2⟩
    exact hsup1.symm.trans hsup2
  let pick (g : G) : CompactlyGeneratedOpenSubgroup G := (exists_mem_of_mem g).choose
  have hpick (g : G) : g ∈ pick g := (exists_mem_of_mem g).choose_spec
  let F_fun (g : G) : A := f (pick g) ⟨g, hpick g⟩
  have hF_eq : ∀ (H : CompactlyGeneratedOpenSubgroup G) (x : H), F_fun x.1 = f H x :=
    fun H x ↦ hwd (pick x.1) H (hpick x.1) x.2
  let H₀ : CompactlyGeneratedOpenSubgroup G := Classical.arbitrary _
  let F : G →ₜ* A :=
    { toFun := F_fun
      map_one' := by
        change F_fun (1 : H₀).1 = 1
        rw [hF_eq H₀ (1 : H₀)]
        exact map_one (f H₀)
      map_mul' g₁ g₂ := by
        let H := pick g₁ ⊔ pick g₂
        have hg1 : g₁ ∈ H := (le_sup_left : pick g₁ ≤ H) (hpick g₁)
        have hg2 : g₂ ∈ H := (le_sup_right : pick g₂ ≤ H) (hpick g₂)
        have hg12 : g₁ * g₂ ∈ H := mul_mem hg1 hg2
        change F_fun (⟨g₁ * g₂, hg12⟩ : H).1 = F_fun (⟨g₁, hg1⟩ : H).1 * F_fun (⟨g₂, hg2⟩ : H).1
        rw [hF_eq H ⟨g₁ * g₂, hg12⟩, hF_eq H ⟨g₁, hg1⟩, hF_eq H ⟨g₂, hg2⟩]
        exact map_mul (f H) ⟨g₁, hg1⟩ ⟨g₂, hg2⟩
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro g
        have hcontOn : ContinuousOn F_fun (pick g : Set G) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hrestr : (pick g : Set G).domRestrict F_fun = f (pick g) := by
            ext1 x; exact hF_eq (pick g) x
          rw [hrestr]
          exact (f (pick g)).continuous
        exact hcontOn.continuousAt ((pick g).isOpen.mem_nhds (hpick g)) }
  refine ⟨F, hF_eq, fun F' hF' ↦ ?_⟩
  ext g
  have h1 := hF' (pick g) ⟨g, hpick g⟩
  have h2 := hF_eq (pick g) ⟨g, hpick g⟩
  exact h1.trans h2.symm

/-- A locally compact topological group `G` carries the final topology induced by the inclusions
of all its compactly generated open subgroups. -/
theorem finalTopology_eq :
    (‹TopologicalSpace G›) =
      ⨆ H : CompactlyGeneratedOpenSubgroup G,
        TopologicalSpace.coinduced ((↑) : H → G) inferInstance := by
  refine le_antisymm ?_ (iSup_le fun H ↦ continuous_iff_coinduced_le.mp continuous_subtype_val)
  intro U hU
  rw [isOpen_iSup_iff] at hU
  rw [isOpen_iff_mem_nhds]
  intro x hxU
  obtain ⟨H, hxH⟩ := exists_mem_of_mem x
  have hpre_open : IsOpen (((↑) : H → G) ⁻¹' U) := isOpen_coinduced.mp (hU H)
  have himg_open : IsOpen (((↑) : H → G) '' (((↑) : H → G) ⁻¹' U)) :=
    (CompactlyGeneratedOpenSubgroup.isOpen H).isOpenEmbedding_subtypeVal.isOpenMap _ hpre_open
  exact Filter.mem_of_superset (himg_open.mem_nhds ⟨⟨x, hxH⟩, hxU, rfl⟩)
    (Set.image_preimage_subset _ _)

/-- A map out of a locally compact topological group `G` is continuous if and only if its
restriction to every compactly generated open subgroup is continuous. -/
theorem continuous_iff_forall_cgOpenSubgroup {Y : Type*} [TopologicalSpace Y] (φ : G → Y) :
    Continuous φ ↔ ∀ H : CompactlyGeneratedOpenSubgroup G, Continuous (fun x : H ↦ φ x.1) := by
  refine ⟨fun hφ H ↦ hφ.comp continuous_subtype_val, fun hcont ↦ ?_⟩
  rw [continuous_def]
  intro V hV
  have hpre : ∀ H : CompactlyGeneratedOpenSubgroup G,
      IsOpen (((↑) : H → G) ⁻¹' (φ ⁻¹' V)) := fun H ↦ hV.preimage (hcont H)
  have htop := finalTopology_eq (G := G)
  have hcoind :
      (⨆ H : CompactlyGeneratedOpenSubgroup G,
        TopologicalSpace.coinduced ((↑) : H → G) inferInstance).IsOpen (φ ⁻¹' V) :=
    isOpen_iSup_iff.mpr fun H ↦ isOpen_coinduced.mpr (hpre H)
  exact htop ▸ hcoind

end LatticeAndColimit

end CompactlyGeneratedOpenSubgroup

end SchwartzBruhat

/-! ### Section 4: Positive and Sharpness Witnesses -/

namespace TopologicalGroup

/-- Positive witness: `Multiplicative ℤ` is compactly generated. -/
theorem isCompactlyGenerated_multiplicative_int :
    IsCompactlyGenerated (Multiplicative ℤ) :=
  isCompactlyGenerated_of_fg _

/-- Positive witness: `Multiplicative ℝ × Circle × Multiplicative ℤ` is compactly generated. -/
theorem isCompactlyGenerated_real_prod_circle_prod_int :
    IsCompactlyGenerated (Multiplicative ℝ × Circle × Multiplicative ℤ) := by
  let e1 : Multiplicative (EuclideanSpace ℝ (Fin 1)) ≃ₜ* Multiplicative ℝ :=
    { toFun x := Multiplicative.ofAdd (Multiplicative.toAdd x 0)
      invFun r := Multiplicative.ofAdd ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦
        Multiplicative.toAdd r)
      left_inv x := by
        apply Multiplicative.toAdd.injective
        apply (EuclideanSpace.equiv (Fin 1) ℝ).injective
        ext i; fin_cases i; rfl
      right_inv r := rfl
      map_mul' _ _ := rfl
      continuous_toFun :=
        continuous_ofAdd.comp ((EuclideanSpace.proj 0).continuous.comp continuous_toAdd)
      continuous_invFun :=
        continuous_ofAdd.comp ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_toAdd)) }
  have hR : IsCompactlyGenerated (Multiplicative ℝ) :=
    (isCompactlyGenerated_multiplicative_of_finiteDimensional
      (W := EuclideanSpace ℝ (Fin 1))).of_continuousMulEquiv e1
  exact hR.prod ((isCompactlyGenerated_of_compactSpace Circle).prod
    isCompactlyGenerated_multiplicative_int)

/-- Sharpness witness: discrete `(ℚ, +)` (`Multiplicative ℚ` with the discrete topology `⊥`) is
not compactly generated, since no finite subset generates `(ℚ, +)`. -/
theorem not_isCompactlyGenerated_discrete_rat :
    ¬ @IsCompactlyGenerated (Multiplicative ℚ) _ ⊥ := by
  intro ⟨K, hK_comp, hK_cl⟩
  obtain ⟨F₀, hF₀⟩ :=
    @IsCompact.elim_finite_subcover (Multiplicative ℚ) ⊥ K (Multiplicative ℚ) hK_comp
      (fun x ↦ {x}) (fun _ ↦ trivial) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, rfl⟩)
  have hK_sub : K ⊆ (F₀ : Set (Multiplicative ℚ)) := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hF₀ hx)
    exact hyx ▸ hy
  have hF0_cl : Subgroup.closure (F₀ : Set (Multiplicative ℚ)) = ⊤ :=
    eq_top_iff.mpr (hK_cl ▸ Subgroup.closure_mono hK_sub)
  let F : Finset ℚ := F₀.image Multiplicative.toAdd
  let D : ℕ := ∏ q ∈ F, q.den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ q.pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let M : AddSubgroup ℚ :=
    { carrier := {x : ℚ | ∃ m : ℤ, x = (m : ℚ) / (D : ℚ)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
        exact ⟨m₁ + m₂, by push_cast; ring⟩
      neg_mem' := by
        rintro _ ⟨m, rfl⟩
        exact ⟨-m, by push_cast; ring⟩ }
  have hF_sub : ∀ q ∈ F, q ∈ M := fun q hqF ↦ by
    have hdvd : q.den ∣ D := Finset.dvd_prod_of_mem _ hqF
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨q.num * (c : ℤ), ?_⟩
    have hc_q : (D : ℚ) = (q.den : ℚ) * (c : ℚ) := by exact_mod_cast hc
    have hq_den_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hc_ne : (c : ℚ) ≠ 0 := by
      intro hc0
      rw [hc0, mul_zero] at hc_q
      exact hD_ne hc_q
    conv_lhs => rw [← Rat.num_div_den q]
    rw [hc_q]
    push_cast
    field_simp [hq_den_ne, hD_ne, hc_ne]
  have hcl_sub : ∀ z : Multiplicative ℚ,
      z ∈ Subgroup.closure (F₀ : Set (Multiplicative ℚ)) →
        Multiplicative.toAdd z ∈ M := fun z hz ↦
    Subgroup.closure_induction (p := fun w _ ↦ Multiplicative.toAdd w ∈ M)
      (fun w hw ↦ hF_sub (Multiplicative.toAdd w) (Finset.mem_image_of_mem _ hw))
      M.zero_mem
      (fun _ _ _ _ ha hb ↦ by rw [toAdd_mul]; exact M.add_mem ha hb)
      (fun _ _ ha ↦ by rw [toAdd_inv]; exact M.neg_mem ha) hz
  obtain ⟨m, hm⟩ := hcl_sub (Multiplicative.ofAdd (1 / (2 * (D : ℚ)))) (hF0_cl ▸ trivial)
  have hm' : 1 / (2 * (D : ℚ)) = (m : ℚ) / (D : ℚ) := hm
  have hmul : (1 : ℚ) = 2 * (m : ℚ) := by
    have h1 := congrArg (· * (2 * (D : ℚ))) hm'
    field_simp [hD_ne] at h1
    linarith
  have h2m : (1 : ℤ) = 2 * m := by exact_mod_cast hmul
  omega

end TopologicalGroup

end
