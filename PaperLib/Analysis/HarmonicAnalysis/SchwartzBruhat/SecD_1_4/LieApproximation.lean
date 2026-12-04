/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.AnnihilatorDuality
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.CompactlyGenerated
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.LocallyEuclidean
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_9.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.ProjectiveLimit
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.PontryaginDual

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.PontryaginDuality
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.AnnihilatorDual
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_4.LocallyEuclideanStructure
import Mathlib.Topology.Instances.Int
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Projective and Inductive Lie Approximation for Hausdorff LCA Groups

This module establishes the projective and double projective–inductive Lie approximation theorems
for Hausdorff locally compact abelian groups (**Lemma D.1.4.4** and **Lemma D.1.4.7**,
`(D.1.4.4)` and `(D.1.4.15)`–`(D.1.4.16)`), unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

1. **Cofiltered inverse limit of locally Euclidean duals (`(D.1.4.4)`)**: every compactly
   generated open subgroup `H ∈ CG(PontryaginDual G)` has locally Euclidean finite-dimensional
   real Lie dual `PontryaginDual H`, and canonical restriction induces `G ≃ₜ* InverseLimitDualCG G`.
   Equivalently, `annihilatorCGSubgroup` is a `Subgroup.IsLieApproximationTower` on `G`, yielding
   `TopologicalGroup.admitsLieApproximation_of_lca`.
2. **Projective Lie approximation of compactly generated open subgroups (`(D.1.4.15)`)**: for
   each `j ∈ CG(G)`, `SmallDualIndex j` is nonempty and directed, each quotient
   `SmallDualQuotient j i` is an elementary abelian Lie group, and
   `j ≃ₜ* SmallDualProjectiveLimit j`.
3. **Filtered colimit presentation (`(D.1.4.16)`)**: inclusions `j₁ ≤ j₂` induce continuous open
   embeddings `smallDualProjectiveTransition` with explicit coordinate formulas, realizing `G` as
   the filtered topological group colimit of `SmallDualProjectiveLimit j`.
4. **Summary theorem and witnesses**: packages the arbitrarily small compact kernel tower and
   gives positive and sharpness witnesses on `Circle`,
   `Multiplicative ℝ × Circle × Multiplicative ℤ`, `Multiplicative ℤ`, and `CantorGroup`.

## Main declarations

* `SchwartzBruhat.annihilatorCGSubgroup`, `SchwartzBruhat.InverseLimitDualCG`,
  `SchwartzBruhat.InverseLimitDualCG.transitionMap`, `SchwartzBruhat.bidualRestrict`,
  `SchwartzBruhat.quotientAnnihilatorEquivPontryaginDual`,
  `SchwartzBruhat.equivInverseLimitDualCG`,
  `SchwartzBruhat.isLocallyEuclidean_pontryaginDual_cgOpenSubgroup`,
  `SchwartzBruhat.isFiniteDimRealLieGroup_pontryaginDual_cgOpenSubgroup`,
  `SchwartzBruhat.hasNoSmallSubgroups_pontryaginDual_cgOpenSubgroup`,
  `SchwartzBruhat.isLieApproximationTower_annihilatorCGSubgroup`,
  `TopologicalGroup.admitsLieApproximation_of_lca`.
* `SchwartzBruhat.SmallDualIndex`, `SchwartzBruhat.smallDualKernel`,
  `SchwartzBruhat.SmallDualQuotient`, `SchwartzBruhat.SmallDualProjectiveLimit`,
  `SchwartzBruhat.exists_elementaryAbelian_smallDualQuotient`,
  `SchwartzBruhat.cgOpenSubgroupEquivProjectiveLimit`,
  `SchwartzBruhat.smallDualProjectiveTransition`,
  `SchwartzBruhat.existsUnique_lift_projectiveLimit`, `SchwartzBruhat.equivColimitProjectiveCG`,
  `SchwartzBruhat.exists_small_compact_tower_and_elementaryAbelian_quotients`,
  `SchwartzBruhat.isLocallyEuclidean_compactlyGenerated_witness`,
  `SchwartzBruhat.exists_inverseLimit_locallyEuclidean_witness`.
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace Topology
open scoped Pointwise Topology

universe u

namespace SchwartzBruhat

/-! ### Section 1: Dual-CG Annihilators and Inverse Limit Presentation (`(D.1.4.4)`) -/

section DualCGAnnihilators

section Basic

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

/-- Compact annihilator subgroup $k_U = U^\perp \le G$ associated to a compactly generated open
subgroup `U` of `PontryaginDual G`. -/
def annihilatorCGSubgroup (U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) : Subgroup G :=
  PontryaginDual.annihilator (U : Subgroup (PontryaginDual G))

/-- Definitional unfolding of `annihilatorCGSubgroup`. -/
lemma annihilatorCGSubgroup_def (U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    annihilatorCGSubgroup U = PontryaginDual.annihilator (U : Subgroup (PontryaginDual G)) := by
  rfl

@[simp, grind =]
theorem mem_annihilatorCGSubgroup_iff
    (U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) (x : G) :
    x ∈ annihilatorCGSubgroup U ↔ ∀ χ ∈ U, χ x = 1 := by rfl

/-- `annihilatorCGSubgroup` reverses inclusion of compactly generated open subgroups of
`PontryaginDual G`. -/
theorem annihilatorCGSubgroup_antitone : Antitone (annihilatorCGSubgroup (G := G)) :=
  fun _ _ hle ↦ PontryaginDual.annihilator_antitone hle

@[simp]
theorem annihilatorCGSubgroup_sup
    (U₁ U₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    annihilatorCGSubgroup (U₁ ⊔ U₂) = annihilatorCGSubgroup U₁ ⊓ annihilatorCGSubgroup U₂ := by
  have hsup : ((U₁ ⊔ U₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
      Subgroup (PontryaginDual G)) = (U₁ : Subgroup (PontryaginDual G)) ⊔ U₂ := by
    ext χ
    change χ ∈ (U₁.toOpenSubgroup ⊔ U₂.toOpenSubgroup).toSubgroup ↔
      χ ∈ (U₁ : Subgroup (PontryaginDual G)) ⊔ U₂
    rw [OpenSubgroup.toSubgroup_sup]
  simpa only [annihilatorCGSubgroup_def, hsup] using
    PontryaginDual.annihilator_sup (U₁ : Subgroup (PontryaginDual G)) U₂

/-- The annihilator `annihilatorCGSubgroup U` is closed in `G`. -/
theorem isClosed_annihilatorCGSubgroup (U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    IsClosed (annihilatorCGSubgroup U : Set G) :=
  PontryaginDual.isClosed_annihilator _

end Basic

section LCA

variable {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- The annihilator `annihilatorCGSubgroup U` of an open compactly generated character subgroup is
compact in `G`. -/
theorem isCompact_annihilatorCGSubgroup (U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    IsCompact (annihilatorCGSubgroup U : Set G) :=
  PontryaginDual.isCompact_annihilator_of_isOpen U.isOpen

/-- `CompactSpace` characterization of `annihilatorCGSubgroup U`. -/
theorem compactSpace_annihilatorCGSubgroup
    (U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    CompactSpace (annihilatorCGSubgroup U) :=
  isCompact_iff_compactSpace.mp (isCompact_annihilatorCGSubgroup U)

/-- Double annihilator identity `(annihilatorCGSubgroup U)^⊥ = U` in `PontryaginDual G`. -/
theorem dualAnnihilator_annihilatorCGSubgroup
    (U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U) =
      (U : Subgroup (PontryaginDual G)) :=
  PontryaginDual.dualAnnihilator_annihilator_eq U.toOpenSubgroup.isClosed

/-- The dual annihilator of `annihilatorCGSubgroup U` is open in `PontryaginDual G`. -/
theorem isOpen_dualAnnihilator_annihilatorCGSubgroup
    (U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    IsOpen (PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U) :
      Set (PontryaginDual G)) := by
  rw [dualAnnihilator_annihilatorCGSubgroup U]; exact U.isOpen

/-- The dual annihilator of `annihilatorCGSubgroup U` is compactly generated in
`PontryaginDual G`. -/
theorem isCompactlyGenerated_dualAnnihilator_annihilatorCGSubgroup
    (U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    TopologicalGroup.IsCompactlyGenerated
      (PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U)) := by
  have heq := dualAnnihilator_annihilatorCGSubgroup U
  let e : PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U) ≃ₜ* U :=
    { toFun x := ⟨x.1, heq.le x.2⟩
      invFun y := ⟨y.1, heq.ge y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact TopologicalGroup.IsCompactlyGenerated.of_surjective (f := (e.symm : U →* _))
    e.symm.continuous e.symm.surjective U.isCompactlyGenerated

/-- The intersection of `annihilatorCGSubgroup U` over all `U ∈ CG(PontryaginDual G)` is
trivial. -/
theorem iInf_annihilatorCGSubgroup_eq_bot :
    (⨅ U : CompactlyGeneratedOpenSubgroup (PontryaginDual G), annihilatorCGSubgroup U) = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]; by_contra hne
  obtain ⟨χ, hχ⟩ := PontryaginDual.exists_char_ne_one_of_ne_one hne
  obtain ⟨U, hχU⟩ := CompactlyGeneratedOpenSubgroup.exists_mem_of_mem χ
  exact hχ ((Subgroup.mem_iInf.mp hg) U χ hχU)

/-- Every identity neighborhood in a Hausdorff LCA group `G` contains `annihilatorCGSubgroup U` for
some `U : CompactlyGeneratedOpenSubgroup (PontryaginDual G)`. -/
theorem exists_annihilatorCGSubgroup_subset_nhds {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ U : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
      (annihilatorCGSubgroup U : Set G) ⊆ V :=
  Subgroup.exists_subset_nhds_of_iInf_eq_bot (annihilatorCGSubgroup (G := G))
    (compactSpace_annihilatorCGSubgroup (G := G)) (annihilatorCGSubgroup_antitone (G := G))
    (iInf_annihilatorCGSubgroup_eq_bot (G := G)) hV

end LCA

end DualCGAnnihilators

section InverseLimitDualCGDef

section Transition

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

/-- Continuous restriction transition map `PontryaginDual H₂ →ₜ* PontryaginDual H₁` induced by
an inclusion `H₁ ≤ H₂` of compactly generated open subgroups of `PontryaginDual G`. -/
def InverseLimitDualCG.transitionMap
    {H₁ H₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)} (h : H₁ ≤ H₂) :
    PontryaginDual H₂ →ₜ* PontryaginDual H₁ :=
  PontryaginDual.map ⟨Subgroup.inclusion (show (H₁ : Subgroup (PontryaginDual G)) ≤ H₂ from h),
    continuous_subtype_val.subtype_mk _⟩

/-- Definitional unfolding of `InverseLimitDualCG.transitionMap`. -/
lemma InverseLimitDualCG.transitionMap_def
    {H₁ H₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)} (h : H₁ ≤ H₂) :
    InverseLimitDualCG.transitionMap h =
      PontryaginDual.map ⟨Subgroup.inclusion (show (H₁ : Subgroup (PontryaginDual G)) ≤ H₂ from h),
        continuous_subtype_val.subtype_mk _⟩ := by rfl

@[simp, grind =]
theorem InverseLimitDualCG.transitionMap_apply
    {H₁ H₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)} (h : H₁ ≤ H₂)
    (ψ : PontryaginDual H₂) (χ : H₁) :
    InverseLimitDualCG.transitionMap h ψ χ = ψ ⟨χ.1, h χ.2⟩ := by rfl

@[simp]
theorem InverseLimitDualCG.transitionMap_refl
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    InverseLimitDualCG.transitionMap (le_refl H) = ContinuousMonoidHom.id (PontryaginDual H) := by
  ext ψ χ; rfl

@[simp]
theorem InverseLimitDualCG.transitionMap_comp
    {H₁ H₂ H₃ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)}
    (h₁₂ : H₁ ≤ H₂) (h₂₃ : H₂ ≤ H₃) :
    (InverseLimitDualCG.transitionMap h₁₂).comp (InverseLimitDualCG.transitionMap h₂₃) =
      InverseLimitDualCG.transitionMap (h₁₂.trans h₂₃) := by
  ext ψ χ; rfl

end Transition

/-- Concrete inverse limit $\varprojlim_{H \in \mathrm{CG}(\widehat{G})} \widehat{H}$ of the
Pontryagin duals of compactly generated open subgroups of `PontryaginDual G`. -/
@[ext]
structure InverseLimitDualCG (G : Type u) [CommGroup G] [TopologicalSpace G] : Type u where
  /-- Underlying family of characters `toFun H : PontryaginDual H`. -/
  toFun : ∀ H : CompactlyGeneratedOpenSubgroup (PontryaginDual G), PontryaginDual H
  /-- Compatibility along inclusions `H₁ ≤ H₂`. -/
  compatible' : ∀ ⦃H₁ H₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)⦄ (h : H₁ ≤ H₂),
    InverseLimitDualCG.transitionMap h (toFun H₂) = toFun H₁

namespace InverseLimitDualCG

section API

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

/-- Function coercion evaluating a thread `x : InverseLimitDualCG G` at `H`. -/
instance instCoeFun : CoeFun (InverseLimitDualCG G)
    (fun _ ↦ ∀ H : CompactlyGeneratedOpenSubgroup (PontryaginDual G), PontryaginDual H) where
  coe := toFun

@[simp]
theorem coe_mk
    (f : ∀ H : CompactlyGeneratedOpenSubgroup (PontryaginDual G), PontryaginDual H)
    (hf : ∀ ⦃H₁ H₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)⦄ (h : H₁ ≤ H₂),
      transitionMap h (f H₂) = f H₁)
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    (mk f hf :
        ∀ K : CompactlyGeneratedOpenSubgroup (PontryaginDual G), PontryaginDual K) H =
      f H := by rfl

/-- Compatibility of any thread `x : InverseLimitDualCG G` along `h : H₁ ≤ H₂`. -/
theorem compatible (x : InverseLimitDualCG G)
    {H₁ H₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)} (h : H₁ ≤ H₂) :
    transitionMap h (x H₂) = x H₁ :=
  x.compatible' h

/-- Componentwise commutative group instance on `InverseLimitDualCG G`. -/
instance instCommGroup : CommGroup (InverseLimitDualCG G) where
  mul x y := ⟨fun H ↦ x H * y H, fun _ _ h ↦ by rw [map_mul, x.compatible' h, y.compatible' h]⟩
  one := ⟨fun _ ↦ 1, fun _ _ h ↦ map_one (transitionMap h)⟩
  inv x := ⟨fun H ↦ (x H)⁻¹, fun _ _ h ↦ by rw [map_inv, x.compatible' h]⟩
  mul_assoc a b c := InverseLimitDualCG.ext (funext fun H ↦ mul_assoc (a H) (b H) (c H))
  one_mul a := InverseLimitDualCG.ext (funext fun H ↦ one_mul (a H))
  mul_one a := InverseLimitDualCG.ext (funext fun H ↦ mul_one (a H))
  inv_mul_cancel a := InverseLimitDualCG.ext (funext fun H ↦ inv_mul_cancel (a H))
  mul_comm a b := InverseLimitDualCG.ext (funext fun H ↦ mul_comm (a H) (b H))

@[simp]
theorem one_apply (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    (1 : InverseLimitDualCG G) H = 1 := by rfl

@[simp, grind =]
theorem mul_apply (x y : InverseLimitDualCG G)
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) : (x * y) H = x H * y H := by rfl

@[simp, grind =]
theorem inv_apply (x : InverseLimitDualCG G)
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) : (x⁻¹) H = (x H)⁻¹ := by rfl

/-- Subspace topology on `InverseLimitDualCG G` inherited from
`∀ H : CompactlyGeneratedOpenSubgroup (PontryaginDual G), PontryaginDual H`. -/
instance instTopologicalSpace : TopologicalSpace (InverseLimitDualCG G) :=
  TopologicalSpace.induced toFun inferInstance

/-- `InverseLimitDualCG G` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (InverseLimitDualCG G) := by
  let φ : InverseLimitDualCG G →*
      (∀ H : CompactlyGeneratedOpenSubgroup (PontryaginDual G), PontryaginDual H) :=
    { toFun := toFun
      map_one' := funext fun _ ↦ rfl
      map_mul' _ _ := funext fun _ ↦ rfl }
  exact (⟨rfl⟩ : Topology.IsInducing toFun).isTopologicalGroup φ

/-- `InverseLimitDualCG G` is Hausdorff. -/
instance instT2Space : T2Space (InverseLimitDualCG G) :=
  (⟨⟨rfl⟩, fun _ _ hxy ↦ InverseLimitDualCG.ext hxy⟩ :
    Topology.IsEmbedding (toFun : InverseLimitDualCG G →
      ∀ H : CompactlyGeneratedOpenSubgroup (PontryaginDual G), PontryaginDual H)).t2Space

end API

end InverseLimitDualCG

section BidualRestrictAndIso

section BidualRestrict

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [WeaklyLocallyCompactSpace G]

/-- Canonical continuous restriction homomorphism `G →ₜ* PontryaginDual H` sending `g : G` to
`fun χ : H ↦ χ.1 g`. -/
def bidualRestrict (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    G →ₜ* PontryaginDual H :=
  (PontryaginDual.map
    ⟨(H : Subgroup (PontryaginDual G)).subtype, continuous_subtype_val⟩).comp
    (PontryaginDual.eval G)

/-- Definitional unfolding of `bidualRestrict`. -/
lemma bidualRestrict_def (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    bidualRestrict H = (PontryaginDual.map ⟨(H : Subgroup (PontryaginDual G)).subtype,
      continuous_subtype_val⟩).comp (PontryaginDual.eval G) := by rfl

@[simp, grind =]
theorem bidualRestrict_apply (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G))
    (g : G) (χ : H) : bidualRestrict H g χ = χ.1 g := by rfl

@[simp]
theorem transitionMap_bidualRestrict
    {H₁ H₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)} (h : H₁ ≤ H₂) (g : G) :
    InverseLimitDualCG.transitionMap h (bidualRestrict H₂ g) = bidualRestrict H₁ g :=
  PontryaginDual.ext fun _ ↦ rfl

end BidualRestrict

private def subgroupSubtypeEquiv {A : Type*} [CommGroup A] [TopologicalSpace A]
    (H : CompactlyGeneratedOpenSubgroup A) : H ≃ₜ* (H : Subgroup A) where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

section DualCGLocallyEuclidean

variable {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Every compactly generated open subgroup `H` of `PontryaginDual G` has locally Euclidean
Pontryagin dual `PontryaginDual H`. -/
theorem isLocallyEuclidean_pontryaginDual_cgOpenSubgroup
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    TopologicalSpace.IsLocallyEuclidean (PontryaginDual H) :=
  let _ : LocallyCompactSpace H := H.isOpen.locallyCompactSpace
  (TopologicalGroup.isCompactlyGenerated_iff_isLocallyEuclidean_pontryaginDual).mp
    H.isCompactlyGenerated

/-- Every compactly generated open subgroup `H` of `PontryaginDual G` has a finite-dimensional
smooth real Lie group dual `PontryaginDual H`. -/
theorem isFiniteDimRealLieGroup_pontryaginDual_cgOpenSubgroup
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    TopologicalGroup.IsFiniteDimRealLieGroup (PontryaginDual H) :=
  let _ : LocallyCompactSpace H := H.isOpen.locallyCompactSpace
  let _ : LocallyCompactSpace (PontryaginDual H) := inferInstance
  TopologicalGroup.IsLocallyEuclidean.isFiniteDimRealLieGroup
    (isLocallyEuclidean_pontryaginDual_cgOpenSubgroup H)

/-- Every compactly generated open subgroup `H` of `PontryaginDual G` has dual `PontryaginDual H`
with no small subgroups. -/
theorem hasNoSmallSubgroups_pontryaginDual_cgOpenSubgroup
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    TopologicalGroup.HasNoSmallSubgroups (PontryaginDual H) :=
  (isFiniteDimRealLieGroup_pontryaginDual_cgOpenSubgroup H).hasNoSmallSubgroups

end DualCGLocallyEuclidean

section LCADualIso

variable {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- Canonical topological group isomorphism
`G ⧸ annihilatorCGSubgroup H ≃ₜ* PontryaginDual H` for any compactly generated open subgroup
`H` of `PontryaginDual G`. -/
def quotientAnnihilatorEquivPontryaginDual
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    (G ⧸ annihilatorCGSubgroup H) ≃ₜ* PontryaginDual H := by
  let Hsub : Subgroup (PontryaginDual G) := H
  have hH_closed : IsClosed (Hsub : Set (PontryaginDual G)) := H.toOpenSubgroup.isClosed
  let eB := PontryaginDual.bidualEquiv G
  let qFwd := QuotientGroup.map (annihilatorCGSubgroup H) (PontryaginDual.dualAnnihilator Hsub)
    (eB : G →* PontryaginDual (PontryaginDual G)) fun g hg χ hχ ↦ hg χ hχ
  let qInv := QuotientGroup.map (PontryaginDual.dualAnnihilator Hsub) (annihilatorCGSubgroup H)
    (eB.symm : PontryaginDual (PontryaginDual G) →* G)
    fun Φ hΦ χ hχ ↦ (DFunLike.congr_fun (eB.apply_symm_apply Φ) χ).trans (hΦ χ hχ)
  let eQ : (G ⧸ annihilatorCGSubgroup H) ≃ₜ*
      (PontryaginDual (PontryaginDual G) ⧸ PontryaginDual.dualAnnihilator Hsub) :=
    { toFun := qFwd
      invFun := qInv
      map_mul' := qFwd.map_mul
      left_inv q := QuotientGroup.induction_on q fun g ↦ by
        change QuotientGroup.mk (eB.symm (eB g)) = QuotientGroup.mk g; rw [eB.symm_apply_apply]
      right_inv q := QuotientGroup.induction_on q fun Φ ↦ by
        change QuotientGroup.mk (eB (eB.symm Φ)) = QuotientGroup.mk Φ; rw [eB.apply_symm_apply]
      continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp eB.continuous)
      continuous_invFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp eB.symm.continuous) }
  exact (eQ.trans (PontryaginDual.quotientDualAnnihilatorEquivSubgroupDual hH_closed)).trans
    (PontryaginDual.mapEquiv (subgroupSubtypeEquiv H))

@[simp, grind =]
theorem quotientAnnihilatorEquivPontryaginDual_apply_mk
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) (g : G) :
    quotientAnnihilatorEquivPontryaginDual H (QuotientGroup.mk g) = bidualRestrict H g := by
  dsimp only [quotientAnnihilatorEquivPontryaginDual]
  refine PontryaginDual.ext fun χ ↦ ?_
  rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply,
    PontryaginDual.mapEquiv_apply]
  change (PontryaginDual.quotientDualAnnihilatorEquivSubgroupDual H.toOpenSubgroup.isClosed
      (QuotientGroup.mk (PontryaginDual.bidualEquiv G g))) (subgroupSubtypeEquiv H χ) =
    bidualRestrict H g χ
  rw [PontryaginDual.quotientDualAnnihilatorEquivSubgroupDual_apply_mk, bidualRestrict_apply]; rfl

/-- Each `annihilatorCGSubgroup H` is a compact-kernel Lie quotient subgroup of `G`. -/
theorem isLieQuotientKernel_annihilatorCGSubgroup
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    (annihilatorCGSubgroup H).IsLieQuotientKernel := by
  rw [Subgroup.isLieQuotientKernel_iff]
  exact ⟨compactSpace_annihilatorCGSubgroup H, inferInstance,
    (isFiniteDimRealLieGroup_pontryaginDual_cgOpenSubgroup H).of_continuousMulEquiv
      (quotientAnnihilatorEquivPontryaginDual H)⟩

/-- The dual-CG annihilator family `annihilatorCGSubgroup` forms a projective Lie approximation
tower on any Hausdorff locally compact abelian group `G`. -/
theorem isLieApproximationTower_annihilatorCGSubgroup :
    Subgroup.IsLieApproximationTower (annihilatorCGSubgroup (G := G)) :=
  Subgroup.isLieApproximationTower_of_iInf_eq_bot
    (annihilatorCGSubgroup (G := G)) (isLieQuotientKernel_annihilatorCGSubgroup (G := G))
    (annihilatorCGSubgroup_antitone (G := G)) (iInf_annihilatorCGSubgroup_eq_bot (G := G))

end LCADualIso

/-- **Lemma D.1.4.4 (`(D.1.4.4)`)**: every Hausdorff locally compact abelian group `G` is
canonically topologically isomorphic to the cofiltered inverse limit `InverseLimitDualCG G` of
the locally Euclidean finite-dimensional Lie groups `PontryaginDual H` for
`H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)`. -/
def equivInverseLimitDualCG (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    G ≃ₜ* InverseLimitDualCG G := by
  have _ : ∀ H : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
      T2Space (G ⧸ annihilatorCGSubgroup H) := fun H ↦
    let _ := isClosed_annihilatorCGSubgroup H; inferInstance
  let eLim := Subgroup.continuousMulEquivProjectiveLimit
    (annihilatorCGSubgroup (G := G)) (annihilatorCGSubgroup_antitone (G := G))
    (compactSpace_annihilatorCGSubgroup (G := G)) (iInf_annihilatorCGSubgroup_eq_bot (G := G))
    (fun _ hV ↦ exists_annihilatorCGSubgroup_subset_nhds hV)
  let eH (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :=
    quotientAnnihilatorEquivPontryaginDual H
  have hcomm : ∀ {H₁ H₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)} (h : H₁ ≤ H₂)
      (q : G ⧸ annihilatorCGSubgroup H₂),
      InverseLimitDualCG.transitionMap h (eH H₂ q) = eH H₁ (Subgroup.towerTransitionMap
        (annihilatorCGSubgroup (G := G)) (annihilatorCGSubgroup_antitone (G := G)) h q) := by
    intro H₁ H₂ h q; induction q using QuotientGroup.induction_on with | H g =>
    simp only [eH, Subgroup.towerTransitionMap_mk,
      quotientAnnihilatorEquivPontryaginDual_apply_mk, transitionMap_bidualRestrict]
  have hcomm_symm : ∀ {H₁ H₂ : CompactlyGeneratedOpenSubgroup (PontryaginDual G)} (h : H₁ ≤ H₂)
      (ψ : PontryaginDual H₂),
      Subgroup.towerTransitionMap (annihilatorCGSubgroup (G := G))
        (annihilatorCGSubgroup_antitone (G := G)) h ((eH H₂).symm ψ) =
        (eH H₁).symm (InverseLimitDualCG.transitionMap h ψ) := fun h ψ ↦ by
    apply (eH _).injective
    rw [(eH _).apply_symm_apply, ← hcomm h ((eH _).symm ψ), (eH _).apply_symm_apply]
  let eProd : Subgroup.ProjectiveLimit (annihilatorCGSubgroup (G := G))
      (annihilatorCGSubgroup_antitone (G := G)) ≃ₜ* InverseLimitDualCG G :=
    { toFun x := ⟨fun H ↦ eH H (x.1 H), fun _ _ h ↦ by rw [hcomm h (x.1 _), x.2 h]⟩
      invFun y := ⟨fun H ↦ (eH H).symm (y H), fun _ _ h ↦ by
        rw [hcomm_symm h (y _), y.compatible h]⟩
      left_inv x := Subgroup.ProjectiveLimit.ext fun H ↦ (eH H).symm_apply_apply (x.1 H)
      right_inv y := InverseLimitDualCG.ext (funext fun H ↦ (eH H).apply_symm_apply (y H))
      map_mul' x₁ x₂ := InverseLimitDualCG.ext (funext fun H ↦ by
        simp only [InverseLimitDualCG.mul_apply]
        rw [Subgroup.ProjectiveLimit.coe_mul, Pi.mul_apply, map_mul])
      continuous_toFun := continuous_induced_rng.mpr (continuous_pi fun H ↦
        (eH H).continuous.comp ((continuous_apply H).comp continuous_subtype_val))
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun H ↦
        (eH H).symm.continuous.comp ((continuous_apply H).comp continuous_induced_dom)) _ }
  exact eLim.trans eProd

@[simp, grind =]
theorem equivInverseLimitDualCG_apply_coe {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (g : G)
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) :
    equivInverseLimitDualCG G g H = bidualRestrict H g := by
  have _ : ∀ K : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
      T2Space (G ⧸ annihilatorCGSubgroup K) := fun K ↦
    let _ := isClosed_annihilatorCGSubgroup K; inferInstance
  change quotientAnnihilatorEquivPontryaginDual H
    ((Subgroup.continuousMulEquivProjectiveLimit _ _ _ _ _ g).1 H) = bidualRestrict H g
  rw [Subgroup.continuousMulEquivProjectiveLimit_apply_coe,
    quotientAnnihilatorEquivPontryaginDual_apply_mk]

/-- Pointwise evaluation formula `equivInverseLimitDualCG G g H χ = χ.1 g`. -/
theorem equivInverseLimitDualCG_apply_apply {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (g : G)
    (H : CompactlyGeneratedOpenSubgroup (PontryaginDual G)) (χ : H) :
    equivInverseLimitDualCG G g H χ = χ.1 g := by
  rw [equivInverseLimitDualCG_apply_coe, bidualRestrict_apply]

end BidualRestrictAndIso

end InverseLimitDualCGDef

end SchwartzBruhat

namespace TopologicalGroup

/-- **Every Hausdorff locally compact abelian group admits projective Lie approximation**:
`TopologicalGroup.AdmitsLieApproximation G` holds unconditionally under standard Lean axioms. -/
theorem admitsLieApproximation_of_lca {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    AdmitsLieApproximation G :=
  ⟨SchwartzBruhat.CompactlyGeneratedOpenSubgroup (PontryaginDual G), inferInstance, inferInstance,
    inferInstance, SchwartzBruhat.annihilatorCGSubgroup (G := G),
    SchwartzBruhat.isLieApproximationTower_annihilatorCGSubgroup⟩

end TopologicalGroup

namespace SchwartzBruhat

/-! ### Section 2: Small Dual Index, Elementary Abelian Quotients, and `(D.1.4.15)` -/

section SmallDualProjective

/-- Index type $I_j$ of compactly generated open subgroups `U ∈ CG(PontryaginDual G)` whose
annihilator $U^\perp$ is contained in a fixed compactly generated open subgroup `j ∈ CG(G)`. -/
@[ext]
structure SmallDualIndex {G : Type u} [CommGroup G] [TopologicalSpace G]
    (j : CompactlyGeneratedOpenSubgroup G) : Type u where
  /-- Underlying compactly generated open subgroup of `PontryaginDual G`. -/
  toDualCG : CompactlyGeneratedOpenSubgroup (PontryaginDual G)
  /-- Annihilator containment `U^⊥ ≤ j`. -/
  annihilator_le' : annihilatorCGSubgroup toDualCG ≤ (j : Subgroup G)

namespace SmallDualIndex

section Order

variable {G : Type u} [CommGroup G] [TopologicalSpace G] {j : CompactlyGeneratedOpenSubgroup G}

/-- Injectivity of the underlying `CompactlyGeneratedOpenSubgroup` coercion `toDualCG`. -/
theorem toDualCG_injective : Function.Injective (toDualCG (G := G) (j := j))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Annihilator containment `annihilatorCGSubgroup i.toDualCG ≤ j`. -/
theorem annihilator_le (i : SmallDualIndex j) :
    annihilatorCGSubgroup i.toDualCG ≤ (j : Subgroup G) :=
  i.annihilator_le'

/-- Partial order on `SmallDualIndex j` pulled back from `CompactlyGeneratedOpenSubgroup`. -/
instance instPartialOrder : PartialOrder (SmallDualIndex j) :=
  PartialOrder.lift toDualCG toDualCG_injective

/-- Definitional characterization of `≤` on `SmallDualIndex j`. -/
lemma le_def (i₁ i₂ : SmallDualIndex j) : (i₁ ≤ i₂) = (i₁.toDualCG ≤ i₂.toDualCG) := rfl

@[simp, grind =]
theorem le_iff (i₁ i₂ : SmallDualIndex j) : i₁ ≤ i₂ ↔ i₁.toDualCG ≤ i₂.toDualCG := Iff.rfl

/-- Join in `SmallDualIndex j` induced by `⊔` in `CompactlyGeneratedOpenSubgroup`. -/
instance instMax : Max (SmallDualIndex j) where
  max i₁ i₂ := ⟨i₁.toDualCG ⊔ i₂.toDualCG, by
    rw [annihilatorCGSubgroup_sup]; exact inf_le_of_left_le i₁.annihilator_le⟩

@[simp]
theorem toDualCG_sup (i₁ i₂ : SmallDualIndex j) :
    (i₁ ⊔ i₂).toDualCG = i₁.toDualCG ⊔ i₂.toDualCG := rfl

/-- `SmallDualIndex j` is a join-semilattice under `⊔`. -/
instance instSemilatticeSup : SemilatticeSup (SmallDualIndex j) :=
  toDualCG_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

/-- `SmallDualIndex j` is directed upward under `≤`. -/
theorem isDirected : IsDirected (SmallDualIndex j) (· ≤ ·) :=
  inferInstance

/-- Functorial transport along `j₁ ≤ j₂` sending `I_{j₁}` into `I_{j₂}`. -/
def mapLe {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (h : j₁ ≤ j₂)
    (i : SmallDualIndex j₁) : SmallDualIndex j₂ where
  toDualCG := i.toDualCG
  annihilator_le' := i.annihilator_le.trans h

@[simp, grind =]
theorem toDualCG_mapLe {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (h : j₁ ≤ j₂)
    (i : SmallDualIndex j₁) : (i.mapLe h).toDualCG = i.toDualCG := by rfl

/-- For every locally compact abelian group `G` and `j ∈ CG(G)`, `SmallDualIndex j` is nonempty
because `dualAnnihilator j` is compact in `PontryaginDual G`. -/
instance instNonempty [IsTopologicalGroup G] [LocallyCompactSpace G] :
    Nonempty (SmallDualIndex j) := by
  have hj_closed : IsClosed (j : Set G) := j.toOpenSubgroup.isClosed
  have hK_comp : IsCompact (PontryaginDual.dualAnnihilator (j : Subgroup G) :
      Set (PontryaginDual G)) :=
    (PontryaginDual.isOpen_iff_isCompact_dualAnnihilator hj_closed).mp j.isOpen
  obtain ⟨U₀, hU₀⟩ := CompactlyGeneratedOpenSubgroup.exists_isCompact_subset hK_comp
  refine ⟨⟨U₀, (PontryaginDual.annihilator_antitone ?_).trans_eq
    (PontryaginDual.annihilator_dualAnnihilator_eq hj_closed)⟩⟩
  exact hU₀

/-- Cofinality: for `i₂ : SmallDualIndex j₂` and any `j₁`, there exists `i₁ : SmallDualIndex j₁`
above `i₂` in `CompactlyGeneratedOpenSubgroup (PontryaginDual G)`. -/
theorem exists_ge_toDualCG [IsTopologicalGroup G] [LocallyCompactSpace G]
    (j₁ : CompactlyGeneratedOpenSubgroup G) {j₂ : CompactlyGeneratedOpenSubgroup G}
    (i₂ : SmallDualIndex j₂) :
    ∃ i₁ : SmallDualIndex j₁, i₂.toDualCG ≤ i₁.toDualCG := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (SmallDualIndex j₁))
  refine ⟨⟨i₂.toDualCG ⊔ i₀.toDualCG, ?_⟩, le_sup_left⟩
  rw [annihilatorCGSubgroup_sup]; exact inf_le_of_right_le i₀.annihilator_le

end Order

end SmallDualIndex

section SmallDualKernelAndQuotient

section KernelBasic

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

/-- Compact normal subgroup $k_i = (U^\perp) \cap j \le j$ associated to
`i : SmallDualIndex j`. -/
def smallDualKernel (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) : Subgroup j :=
  (annihilatorCGSubgroup i.toDualCG).subgroupOf (j : Subgroup G)

/-- Definitional unfolding of `smallDualKernel`. -/
lemma smallDualKernel_def (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    smallDualKernel j i = (annihilatorCGSubgroup i.toDualCG).subgroupOf (j : Subgroup G) := by rfl

@[simp, grind =]
theorem mem_smallDualKernel_iff
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) (x : j) :
    x ∈ smallDualKernel j i ↔ x.1 ∈ annihilatorCGSubgroup i.toDualCG := by rfl

/-- `smallDualKernel j` is antitone on `SmallDualIndex j`. -/
theorem smallDualKernel_antitone (j : CompactlyGeneratedOpenSubgroup G) :
    Antitone (smallDualKernel (G := G) j) :=
  fun _ _ hle _ hx ↦ annihilatorCGSubgroup_antitone hle hx

/-- Each `smallDualKernel j i` is closed in `j`. -/
theorem isClosed_smallDualKernel (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    IsClosed (smallDualKernel j i : Set j) :=
  (isClosed_annihilatorCGSubgroup i.toDualCG).preimage continuous_subtype_val

/-- Elementary abelian quotient $A_{ij} = G_j / k_i$ associated to `j ∈ CG(G)` and
`i : SmallDualIndex j`. -/
abbrev SmallDualQuotient (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) : Type u :=
  j ⧸ smallDualKernel j i

/-- Each quotient `SmallDualQuotient j i` is Hausdorff. -/
theorem t2Space_smallDualQuotient [IsTopologicalGroup G]
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    T2Space (SmallDualQuotient j i) :=
  let _ := isClosed_smallDualKernel j i; inferInstance

/-- Each quotient `SmallDualQuotient j i` is compactly generated. -/
theorem isCompactlyGenerated_smallDualQuotient
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    TopologicalGroup.IsCompactlyGenerated (SmallDualQuotient j i) :=
  TopologicalGroup.IsCompactlyGenerated.quotient (smallDualKernel j i) j.isCompactlyGenerated

end KernelBasic

section KernelLCA

variable {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- Each `smallDualKernel j i` is compact in `j`. -/
theorem isCompact_smallDualKernel (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    IsCompact (smallDualKernel j i : Set j) := by
  have himg : (Subtype.val : j → G) '' (smallDualKernel j i : Set j) =
      (annihilatorCGSubgroup i.toDualCG : Set G) := by
    ext g; simp only [Set.mem_image, SetLike.mem_coe, mem_smallDualKernel_iff]
    exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨⟨g, i.annihilator_le hg⟩, hg, rfl⟩⟩
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
    (himg ▸ isCompact_annihilatorCGSubgroup i.toDualCG)

/-- `CompactSpace` characterization of `smallDualKernel j i`. -/
theorem compactSpace_smallDualKernel
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    CompactSpace (smallDualKernel j i) :=
  isCompact_iff_compactSpace.mp (isCompact_smallDualKernel j i)

/-- The intersection of `smallDualKernel j i` over all `i : SmallDualIndex j` is trivial. -/
theorem iInf_smallDualKernel_eq_bot (j : CompactlyGeneratedOpenSubgroup G) :
    (⨅ i : SmallDualIndex j, smallDualKernel j i) = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Subgroup.mem_bot]; by_contra hne
  obtain ⟨χ, hχ⟩ := PontryaginDual.exists_char_ne_one_of_ne_one (fun h ↦ hne (Subtype.ext h))
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (SmallDualIndex j))
  obtain ⟨U₁, hχU₁⟩ := CompactlyGeneratedOpenSubgroup.exists_mem_of_mem χ
  let i : SmallDualIndex j := ⟨i₀.toDualCG ⊔ U₁, by
    rw [annihilatorCGSubgroup_sup]; exact inf_le_of_left_le i₀.annihilator_le⟩
  exact hχ (((Subgroup.mem_iInf.mp hx) i) χ ((le_sup_right : U₁ ≤ i₀.toDualCG ⊔ U₁) hχU₁))

/-- Every identity neighborhood in `j` contains `smallDualKernel j i` for some
`i : SmallDualIndex j`. -/
theorem exists_smallDualKernel_subset_nhds
    (j : CompactlyGeneratedOpenSubgroup G) {V : Set j} (hV : V ∈ 𝓝 (1 : j)) :
    ∃ i : SmallDualIndex j, (smallDualKernel j i : Set j) ⊆ V :=
  Subgroup.exists_subset_nhds_of_iInf_eq_bot (smallDualKernel j) (compactSpace_smallDualKernel j)
    (smallDualKernel_antitone j) (iInf_smallDualKernel_eq_bot j) hV

/-- The Pontryagin dual `PontryaginDual (SmallDualQuotient j i)` is a continuous surjective image
of `i.toDualCG`, hence compactly generated. -/
theorem isCompactlyGenerated_pontryaginDual_smallDualQuotient
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    TopologicalGroup.IsCompactlyGenerated (PontryaginDual (SmallDualQuotient j i)) := by
  have _ : LocallyCompactSpace j := j.isOpen.locallyCompactSpace
  have hk_closed : IsClosed (smallDualKernel j i : Set j) := isClosed_smallDualKernel j i
  let rest_j : PontryaginDual G →ₜ* PontryaginDual j :=
    PontryaginDual.map ⟨(j : Subgroup G).subtype, continuous_subtype_val⟩
  let incl_U : i.toDualCG →ₜ* PontryaginDual G :=
    ⟨(i.toDualCG : Subgroup (PontryaginDual G)).subtype, continuous_subtype_val⟩
  have hmem : ∀ u : i.toDualCG,
      rest_j (incl_U u) ∈ PontryaginDual.dualAnnihilator (smallDualKernel j i) :=
    fun u _ hx ↦ hx u.1 u.2
  let φ₀ : i.toDualCG →ₜ* PontryaginDual.dualAnnihilator (smallDualKernel j i) :=
    { toFun u := ⟨rest_j (incl_U u), hmem u⟩
      map_one' := Subtype.ext (map_one (rest_j.comp incl_U))
      map_mul' u₁ u₂ := Subtype.ext (map_mul (rest_j.comp incl_U) u₁ u₂)
      continuous_toFun := ((rest_j.continuous.comp incl_U.continuous).subtype_mk hmem) }
  let eQ := PontryaginDual.dualAnnihilatorEquivQuotientDual hk_closed
  let φ : i.toDualCG →ₜ* PontryaginDual (SmallDualQuotient j i) := (eQ : _ →ₜ* _).comp φ₀
  refine TopologicalGroup.IsCompactlyGenerated.of_surjective φ.continuous (fun ψ ↦ ?_)
    i.toDualCG.isCompactlyGenerated
  obtain ⟨χ, hχ_rest⟩ :=
    PontryaginDual.surjective_restrict_of_isClosed j.toOpenSubgroup.isClosed (eQ.symm ψ).1
  have hχ_U : χ ∈ i.toDualCG := (dualAnnihilator_annihilatorCGSubgroup i.toDualCG).le fun g hg ↦
    (DFunLike.congr_fun hχ_rest ⟨g, i.annihilator_le hg⟩).trans
      ((eQ.symm ψ).2 ⟨g, i.annihilator_le hg⟩ hg)
  refine ⟨⟨χ, hχ_U⟩, ?_⟩
  change eQ (φ₀ ⟨χ, hχ_U⟩) = ψ
  rw [show φ₀ ⟨χ, hχ_U⟩ = eQ.symm ψ from Subtype.ext hχ_rest, eQ.apply_symm_apply]

omit [T2Space G] in
private lemma locallyCompactSpace_smallDualQuotient
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    LocallyCompactSpace (SmallDualQuotient j i) :=
  let _ := j.isOpen.locallyCompactSpace
  (QuotientGroup.isOpenQuotientMap_mk (G := j) (N := smallDualKernel j i)).locallyCompactSpace

/-- Each quotient `SmallDualQuotient j i` is locally Euclidean. -/
theorem isLocallyEuclidean_smallDualQuotient
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    TopologicalSpace.IsLocallyEuclidean (SmallDualQuotient j i) :=
  let _ := t2Space_smallDualQuotient j i
  let _ := locallyCompactSpace_smallDualQuotient j i
  ((TopologicalGroup.isCompactlyGenerated_iff_isLocallyEuclidean_pontryaginDual).mp
    (isCompactlyGenerated_pontryaginDual_smallDualQuotient j i)).of_homeomorph
    (PontryaginDual.bidualEquiv (SmallDualQuotient j i)).toHomeomorph.symm

/-- Each quotient `SmallDualQuotient j i` is a finite-dimensional smooth real Lie group. -/
theorem isFiniteDimRealLieGroup_smallDualQuotient
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    TopologicalGroup.IsFiniteDimRealLieGroup (SmallDualQuotient j i) :=
  let _ := t2Space_smallDualQuotient j i
  let _ := locallyCompactSpace_smallDualQuotient j i
  TopologicalGroup.IsLocallyEuclidean.isFiniteDimRealLieGroup
    (isLocallyEuclidean_smallDualQuotient j i)

/-- Each quotient `SmallDualQuotient j i` has no small subgroups. -/
theorem hasNoSmallSubgroups_smallDualQuotient
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    TopologicalGroup.HasNoSmallSubgroups (SmallDualQuotient j i) :=
  (isFiniteDimRealLieGroup_smallDualQuotient j i).hasNoSmallSubgroups

/-- Every quotient `SmallDualQuotient j i` is topologically isomorphic to a canonical elementary
abelian Lie group `Multiplicative (ElementaryAbelianGroup sig)`. -/
theorem exists_elementaryAbelian_smallDualQuotient
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    ∃ sig : ElementaryLieSignature,
      Nonempty (SmallDualQuotient j i ≃ₜ* Multiplicative (ElementaryAbelianGroup sig)) :=
  let _ := t2Space_smallDualQuotient j i
  let _ := locallyCompactSpace_smallDualQuotient j i
  TopologicalGroup.isCompactlyGenerated_and_isLocallyEuclidean_iff_elementaryAbelian.mp
    ⟨isCompactlyGenerated_smallDualQuotient j i, isLocallyEuclidean_smallDualQuotient j i⟩

/-- Each `smallDualKernel j i` is a compact-kernel Lie quotient subgroup of `j`. -/
theorem isLieQuotientKernel_smallDualKernel
    (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j) :
    (smallDualKernel j i).IsLieQuotientKernel := by
  rw [Subgroup.isLieQuotientKernel_iff]
  exact ⟨compactSpace_smallDualKernel j i, inferInstance,
    isFiniteDimRealLieGroup_smallDualQuotient j i⟩

/-- The family `(smallDualKernel j i)_{i : SmallDualIndex j}` is a projective Lie approximation
tower on `j`. -/
theorem isLieApproximationTower_smallDualKernel (j : CompactlyGeneratedOpenSubgroup G) :
    Subgroup.IsLieApproximationTower (smallDualKernel j) :=
  Subgroup.isLieApproximationTower_of_iInf_eq_bot (smallDualKernel j)
    (isLieQuotientKernel_smallDualKernel j) (smallDualKernel_antitone j)
    (iInf_smallDualKernel_eq_bot j)

end KernelLCA

end SmallDualKernelAndQuotient

section ProjectiveLimitIso

/-- Projective limit $\varprojlim_{i \in I_j} G_j / k_i$ approximating a compactly generated
open subgroup `j ∈ CG(G)`. -/
abbrev SmallDualProjectiveLimit {G : Type u} [CommGroup G] [TopologicalSpace G]
    (j : CompactlyGeneratedOpenSubgroup G) : Type u :=
  Subgroup.ProjectiveLimit (smallDualKernel (G := G) j) (smallDualKernel_antitone (G := G) j)

variable {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- **Lemma D.1.4.7, projective approximation (`(D.1.4.15)`)**: every compactly generated open
subgroup `j : CompactlyGeneratedOpenSubgroup G` of a Hausdorff LCA group `G` is canonically
topologically isomorphic to `SmallDualProjectiveLimit j`. -/
def cgOpenSubgroupEquivProjectiveLimit (j : CompactlyGeneratedOpenSubgroup G) :
    j ≃ₜ* SmallDualProjectiveLimit j :=
  let _ := t2Space_smallDualQuotient j
  Subgroup.continuousMulEquivProjectiveLimit (smallDualKernel j) (smallDualKernel_antitone j)
    (compactSpace_smallDualKernel j) (iInf_smallDualKernel_eq_bot j)
    (fun _ hV ↦ exists_smallDualKernel_subset_nhds j hV)

@[simp, grind =]
theorem cgOpenSubgroupEquivProjectiveLimit_apply_coe
    (j : CompactlyGeneratedOpenSubgroup G) (x : j) (i : SmallDualIndex j) :
    (cgOpenSubgroupEquivProjectiveLimit j x).1 i =
      QuotientGroup.mk (s := smallDualKernel j i) x :=
  let _ := t2Space_smallDualQuotient j
  Subgroup.continuousMulEquivProjectiveLimit_apply_coe
    (smallDualKernel j) (smallDualKernel_antitone j) (compactSpace_smallDualKernel j)
    (iInf_smallDualKernel_eq_bot j) (fun _ hV ↦ exists_smallDualKernel_subset_nhds j hV) x i

end ProjectiveLimitIso

end SmallDualProjective

/-! ### Section 3: Colimit of Projective Limits (`(D.1.4.16)`) and Summary Theorem -/

section ColimitOfProjectiveLimits

private theorem isOpenEmbedding_inclusion_cg {G : Type u} [Group G] [TopologicalSpace G]
    {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (h : j₁ ≤ j₂) :
    Topology.IsOpenEmbedding (Subgroup.inclusion (show (j₁ : Subgroup G) ≤ j₂ from h)) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_subtype_val.subtype_mk _) (Subgroup.inclusion_injective h) fun W hW ↦ ?_
  have hW_G : IsOpen (((↑) : j₁ → G) '' W) := j₁.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W hW
  have himg : Subgroup.inclusion (show (j₁ : Subgroup G) ≤ j₂ from h) '' W =
      ((↑) : j₂ → G) ⁻¹' (((↑) : j₁ → G) '' W) := by
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hyW, hyx⟩ ↦ ⟨y, hyW, congrArg Subtype.val hyx⟩,
      fun ⟨y, hyW, hyx⟩ ↦ ⟨y, hyW, Subtype.ext hyx⟩⟩
  rw [himg]; exact hW_G.preimage continuous_subtype_val

section ColimitMaps

variable {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- Canonical transition homomorphism `SmallDualProjectiveLimit j₁ →ₜ* SmallDualProjectiveLimit j₂`
induced by an inclusion `j₁ ≤ j₂` in `CompactlyGeneratedOpenSubgroup G`. -/
def smallDualProjectiveTransition {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (h : j₁ ≤ j₂) :
    SmallDualProjectiveLimit j₁ →ₜ* SmallDualProjectiveLimit j₂ :=
  ((cgOpenSubgroupEquivProjectiveLimit j₂ : j₂ →ₜ* SmallDualProjectiveLimit j₂)).comp
    ((⟨Subgroup.inclusion (show (j₁ : Subgroup G) ≤ j₂ from h),
        continuous_subtype_val.subtype_mk _⟩ : j₁ →ₜ* j₂).comp
      ((cgOpenSubgroupEquivProjectiveLimit j₁).symm : SmallDualProjectiveLimit j₁ →ₜ* j₁))

/-- Definitional unfolding of `smallDualProjectiveTransition`. -/
lemma smallDualProjectiveTransition_def {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (h : j₁ ≤ j₂) :
    smallDualProjectiveTransition h =
      ((cgOpenSubgroupEquivProjectiveLimit j₂ : j₂ →ₜ* SmallDualProjectiveLimit j₂)).comp
        ((⟨Subgroup.inclusion (show (j₁ : Subgroup G) ≤ j₂ from h),
            continuous_subtype_val.subtype_mk _⟩ : j₁ →ₜ* j₂).comp
          ((cgOpenSubgroupEquivProjectiveLimit j₁).symm :
            SmallDualProjectiveLimit j₁ →ₜ* j₁)) := by rfl

@[simp, grind =]
theorem smallDualProjectiveTransition_cgOpenSubgroupEquivProjectiveLimit
    {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (h : j₁ ≤ j₂) (x : j₁) :
    smallDualProjectiveTransition h (cgOpenSubgroupEquivProjectiveLimit j₁ x) =
      cgOpenSubgroupEquivProjectiveLimit j₂ ⟨x.1, h x.2⟩ := by
  change cgOpenSubgroupEquivProjectiveLimit j₂ ⟨((cgOpenSubgroupEquivProjectiveLimit j₁).symm
      (cgOpenSubgroupEquivProjectiveLimit j₁ x)).1, _⟩ =
    cgOpenSubgroupEquivProjectiveLimit j₂ ⟨x.1, h x.2⟩
  exact congrArg (cgOpenSubgroupEquivProjectiveLimit j₂) (Subtype.ext
    (congrArg (fun y : j₁ ↦ (y : G)) ((cgOpenSubgroupEquivProjectiveLimit j₁).symm_apply_apply x)))

@[simp]
theorem smallDualProjectiveTransition_refl (j : CompactlyGeneratedOpenSubgroup G) :
    smallDualProjectiveTransition (le_refl j) =
      ContinuousMonoidHom.id (SmallDualProjectiveLimit j) := by
  ext1 x; obtain ⟨y, rfl⟩ := (cgOpenSubgroupEquivProjectiveLimit j).surjective x
  exact smallDualProjectiveTransition_cgOpenSubgroupEquivProjectiveLimit (le_refl j) y

@[simp]
theorem smallDualProjectiveTransition_comp
    {j₁ j₂ j₃ : CompactlyGeneratedOpenSubgroup G} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) :
    (smallDualProjectiveTransition h₂₃).comp (smallDualProjectiveTransition h₁₂) =
      smallDualProjectiveTransition (h₁₂.trans h₂₃) := by
  ext1 x; obtain ⟨y, rfl⟩ := (cgOpenSubgroupEquivProjectiveLimit j₁).surjective x
  change smallDualProjectiveTransition h₂₃
      (smallDualProjectiveTransition h₁₂ (cgOpenSubgroupEquivProjectiveLimit j₁ y)) =
    smallDualProjectiveTransition (h₁₂.trans h₂₃) (cgOpenSubgroupEquivProjectiveLimit j₁ y)
  simp only [smallDualProjectiveTransition_cgOpenSubgroupEquivProjectiveLimit]

/-- Each transition homomorphism `smallDualProjectiveTransition h` is an open topological
embedding. -/
theorem isOpenEmbedding_smallDualProjectiveTransition
    {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (h : j₁ ≤ j₂) :
    Topology.IsOpenEmbedding (smallDualProjectiveTransition h) :=
  (cgOpenSubgroupEquivProjectiveLimit j₂).toHomeomorph.isOpenEmbedding.comp
    ((isOpenEmbedding_inclusion_cg h).comp
      (cgOpenSubgroupEquivProjectiveLimit j₁).symm.toHomeomorph.isOpenEmbedding)

/-- Explicit coordinate formula for `smallDualProjectiveTransition h` at `i₁.mapLe h`. -/
theorem smallDualProjectiveTransition_apply_mapLe
    {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (h : j₁ ≤ j₂)
    (x : SmallDualProjectiveLimit j₁) (i₁ : SmallDualIndex j₁) :
    (smallDualProjectiveTransition h x).1 (i₁.mapLe h) =
      QuotientGroup.map (smallDualKernel j₁ i₁) (smallDualKernel j₂ (i₁.mapLe h))
        (Subgroup.inclusion (show (j₁ : Subgroup G) ≤ j₂ from h))
        (fun z hz ↦ by simpa [smallDualKernel_def, Subgroup.mem_comap] using hz) (x.1 i₁) := by
  obtain ⟨y, rfl⟩ := (cgOpenSubgroupEquivProjectiveLimit j₁).surjective x
  rw [smallDualProjectiveTransition_cgOpenSubgroupEquivProjectiveLimit,
    cgOpenSubgroupEquivProjectiveLimit_apply_coe, cgOpenSubgroupEquivProjectiveLimit_apply_coe]; rfl

/-- Explicit cofinal coordinate formula for `smallDualProjectiveTransition h` at any
`i₂ : SmallDualIndex j₂` given any `i₁ : SmallDualIndex j₁` with `i₂.toDualCG ≤ i₁.toDualCG`. -/
theorem smallDualProjectiveTransition_apply_of_le
    {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (h : j₁ ≤ j₂)
    (x : SmallDualProjectiveLimit j₁) {i₁ : SmallDualIndex j₁} {i₂ : SmallDualIndex j₂}
    (hle : i₂.toDualCG ≤ i₁.toDualCG) :
    (smallDualProjectiveTransition h x).1 i₂ =
      QuotientGroup.map (smallDualKernel j₁ i₁) (smallDualKernel j₂ i₂)
        (Subgroup.inclusion (show (j₁ : Subgroup G) ≤ j₂ from h))
        (fun z hz ↦ (mem_smallDualKernel_iff j₂ i₂ _).mpr
          (annihilatorCGSubgroup_antitone hle ((mem_smallDualKernel_iff j₁ i₁ z).mp hz)))
        (x.1 i₁) := by
  obtain ⟨y, rfl⟩ := (cgOpenSubgroupEquivProjectiveLimit j₁).surjective x
  rw [smallDualProjectiveTransition_cgOpenSubgroupEquivProjectiveLimit,
    cgOpenSubgroupEquivProjectiveLimit_apply_coe, cgOpenSubgroupEquivProjectiveLimit_apply_coe]; rfl

/-- **Lemma D.1.4.7, filtered colimit universal property (`(D.1.4.16)`)**: any compatible family
of continuous homomorphisms `f j : SmallDualProjectiveLimit j →ₜ* A` extends uniquely along
`cgOpenSubgroupEquivProjectiveLimit` to a continuous homomorphism `F : G →ₜ* A`. -/
theorem existsUnique_lift_projectiveLimit {A : Type*} [Group A] [TopologicalSpace A]
    (f : ∀ j : CompactlyGeneratedOpenSubgroup G, SmallDualProjectiveLimit j →ₜ* A)
    (hf : ∀ ⦃j₁ j₂ : CompactlyGeneratedOpenSubgroup G⦄ (h : j₁ ≤ j₂),
      (f j₂).comp (smallDualProjectiveTransition h) = f j₁) :
    ∃! F : G →ₜ* A, ∀ (j : CompactlyGeneratedOpenSubgroup G) (x : j),
      F x.1 = f j (cgOpenSubgroupEquivProjectiveLimit j x) := by
  let g : ∀ j : CompactlyGeneratedOpenSubgroup G, j →ₜ* A :=
    fun j ↦ (f j).comp (cgOpenSubgroupEquivProjectiveLimit j : j →ₜ* SmallDualProjectiveLimit j)
  have hg : ∀ {j₁ j₂ : CompactlyGeneratedOpenSubgroup G} (hle : j₁ ≤ j₂) (x : j₁),
      g j₂ ⟨x.1, hle x.2⟩ = g j₁ x := fun {j₁ j₂} hle x ↦ by
    change f j₂ (cgOpenSubgroupEquivProjectiveLimit j₂ ⟨x.1, hle x.2⟩) =
      f j₁ (cgOpenSubgroupEquivProjectiveLimit j₁ x)
    rw [← smallDualProjectiveTransition_cgOpenSubgroupEquivProjectiveLimit hle x]
    exact DFunLike.congr_fun (hf hle) (cgOpenSubgroupEquivProjectiveLimit j₁ x)
  simpa [g] using CompactlyGeneratedOpenSubgroup.existsUnique_lift g hg

end ColimitMaps

private def colimitConeOfHom {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {A : Type*} [Group A] [TopologicalSpace A] (F : G →ₜ* A) :
    {f : ∀ j : CompactlyGeneratedOpenSubgroup G, SmallDualProjectiveLimit j →ₜ* A //
      ∀ ⦃j₁ j₂ : CompactlyGeneratedOpenSubgroup G⦄ (h : j₁ ≤ j₂),
        (f j₂).comp (smallDualProjectiveTransition h) = f j₁} :=
  ⟨fun j ↦ (F.comp (⟨(j : Subgroup G).subtype, continuous_subtype_val⟩ : j →ₜ* G)).comp
      ((cgOpenSubgroupEquivProjectiveLimit j).symm : SmallDualProjectiveLimit j →ₜ* j),
    fun _ _ h ↦ by
      ext1 z; obtain ⟨x, rfl⟩ := (cgOpenSubgroupEquivProjectiveLimit _).surjective z
      change F ((cgOpenSubgroupEquivProjectiveLimit _).symm
          (smallDualProjectiveTransition h (cgOpenSubgroupEquivProjectiveLimit _ x))).1 =
        F ((cgOpenSubgroupEquivProjectiveLimit _).symm
          (cgOpenSubgroupEquivProjectiveLimit _ x)).1
      rw [smallDualProjectiveTransition_cgOpenSubgroupEquivProjectiveLimit,
        ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply]⟩

/-- Canonical colimit bijection identifying `G →ₜ* A` with compatible families of continuous
homomorphisms `(f j : SmallDualProjectiveLimit j →ₜ* A)`. -/
def equivColimitProjectiveCG (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (A : Type*) [Group A] [TopologicalSpace A] :
    (G →ₜ* A) ≃
      {f : ∀ j : CompactlyGeneratedOpenSubgroup G, SmallDualProjectiveLimit j →ₜ* A //
        ∀ ⦃j₁ j₂ : CompactlyGeneratedOpenSubgroup G⦄ (h : j₁ ≤ j₂),
          (f j₂).comp (smallDualProjectiveTransition h) = f j₁} where
  toFun := colimitConeOfHom
  invFun f := (existsUnique_lift_projectiveLimit f.1 f.2).choose
  left_inv F := by
    have hspec := (existsUnique_lift_projectiveLimit (colimitConeOfHom F).1
      (colimitConeOfHom F).2).choose_spec
    ext g; obtain ⟨j, hg⟩ := CompactlyGeneratedOpenSubgroup.exists_mem_of_mem g
    have hval := hspec.1 j ⟨g, hg⟩
    change (existsUnique_lift_projectiveLimit (colimitConeOfHom F).1
        (colimitConeOfHom F).2).choose g =
      F ((cgOpenSubgroupEquivProjectiveLimit j).symm
        (cgOpenSubgroupEquivProjectiveLimit j ⟨g, hg⟩)).1 at hval
    rwa [ContinuousMulEquiv.symm_apply_apply] at hval
  right_inv f := by
    ext j z; obtain ⟨x, rfl⟩ := (cgOpenSubgroupEquivProjectiveLimit j).surjective z
    have hspec := (existsUnique_lift_projectiveLimit f.1 f.2).choose_spec
    change (existsUnique_lift_projectiveLimit f.1 f.2).choose
        ((cgOpenSubgroupEquivProjectiveLimit j).symm
          (cgOpenSubgroupEquivProjectiveLimit j x)).1 =
      f.1 j (cgOpenSubgroupEquivProjectiveLimit j x)
    rw [ContinuousMulEquiv.symm_apply_apply]; exact hspec.1 j x

@[simp, grind =]
theorem equivColimitProjectiveCG_apply {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {A : Type*} [Group A] [TopologicalSpace A] (F : G →ₜ* A)
    (j : CompactlyGeneratedOpenSubgroup G) (x : j) :
    (equivColimitProjectiveCG G A F).1 j (cgOpenSubgroupEquivProjectiveLimit j x) = F x.1 := by
  dsimp only [equivColimitProjectiveCG, colimitConeOfHom]
  change F ((cgOpenSubgroupEquivProjectiveLimit j).symm
    (cgOpenSubgroupEquivProjectiveLimit j x)).1 = F x.1
  rw [(cgOpenSubgroupEquivProjectiveLimit j).symm_apply_apply x]

/-- **Takeaway summary theorem for Hausdorff LCA groups**: packages the arbitrarily small
compact kernel family `(annihilatorCGSubgroup U)`, its dual-annihilator recovery `U`, directed
exhaustion by compactly generated open subgroups containing `annihilatorCGSubgroup U`,
elementary abelian Lie quotients `j ⧸ smallDualKernel j i`, and the projective limit isomorphism
`j ≃ₜ* SmallDualProjectiveLimit j`. -/
theorem exists_small_compact_tower_and_elementaryAbelian_quotients {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    (∀ V ∈ 𝓝 (1 : G), ∃ U : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
      IsCompact (annihilatorCGSubgroup U : Set G) ∧ (annihilatorCGSubgroup U : Set G) ⊆ V) ∧
    (∀ U : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
      PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U) =
        (U : Subgroup (PontryaginDual G)) ∧
      IsOpen (PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U) :
        Set (PontryaginDual G)) ∧
      TopologicalGroup.IsCompactlyGenerated
        (PontryaginDual.dualAnnihilator (annihilatorCGSubgroup U))) ∧
    (∀ U : CompactlyGeneratedOpenSubgroup (PontryaginDual G),
      IsDirected
        {Γ : CompactlyGeneratedOpenSubgroup G // annihilatorCGSubgroup U ≤ (Γ : Subgroup G)}
        (fun Γ₁ Γ₂ ↦ Γ₁.1 ≤ Γ₂.1) ∧
      (⨆ Γ : {Γ : CompactlyGeneratedOpenSubgroup G // annihilatorCGSubgroup U ≤ (Γ : Subgroup G)},
        (Γ.1 : Subgroup G)) = ⊤) ∧
    (∀ (j : CompactlyGeneratedOpenSubgroup G) (i : SmallDualIndex j),
      (TopologicalGroup.IsCompactlyGenerated (SmallDualQuotient j i) ∧
        TopologicalSpace.IsLocallyEuclidean (SmallDualQuotient j i) ∧
        TopologicalGroup.IsFiniteDimRealLieGroup (SmallDualQuotient j i) ∧
        ∃ sig : ElementaryLieSignature,
          Nonempty (SmallDualQuotient j i ≃ₜ* Multiplicative (ElementaryAbelianGroup sig))) ∧
      Nonempty (j ≃ₜ* SmallDualProjectiveLimit j)) := by
  refine ⟨fun V hV ↦ ?_, fun U ↦ ?_, fun U ↦ ?_, fun j i ↦ ?_⟩
  · obtain ⟨U, hU⟩ := exists_annihilatorCGSubgroup_subset_nhds hV
    exact ⟨U, isCompact_annihilatorCGSubgroup U, hU⟩
  · exact ⟨dualAnnihilator_annihilatorCGSubgroup U,
      isOpen_dualAnnihilator_annihilatorCGSubgroup U,
      isCompactlyGenerated_dualAnnihilator_annihilatorCGSubgroup U⟩
  · refine ⟨⟨fun Γ₁ Γ₂ ↦ ⟨⟨Γ₁.1 ⊔ Γ₂.1, Γ₁.2.trans le_sup_left⟩, le_sup_left, le_sup_right⟩⟩,
      eq_top_iff.mpr fun g _ ↦ ?_⟩
    obtain ⟨Γ₀, hΓ₀⟩ := CompactlyGeneratedOpenSubgroup.exists_isCompact_subset
      (isCompact_annihilatorCGSubgroup U)
    obtain ⟨Γg, hg⟩ := CompactlyGeneratedOpenSubgroup.exists_mem_of_mem g
    let Γ : {Γ : CompactlyGeneratedOpenSubgroup G // annihilatorCGSubgroup U ≤ (Γ : Subgroup G)} :=
      ⟨Γ₀ ⊔ Γg, le_trans hΓ₀ (fun _ hx ↦ Subgroup.mem_sup_left hx)⟩
    exact (le_iSup (fun Γ : {Γ : CompactlyGeneratedOpenSubgroup G //
      annihilatorCGSubgroup U ≤ (Γ : Subgroup G)} ↦ (Γ.1 : Subgroup G)) Γ)
      (Subgroup.mem_sup_right hg)
  · exact ⟨⟨isCompactlyGenerated_smallDualQuotient j i, isLocallyEuclidean_smallDualQuotient j i,
      isFiniteDimRealLieGroup_smallDualQuotient j i,
      exists_elementaryAbelian_smallDualQuotient j i⟩, ⟨cgOpenSubgroupEquivProjectiveLimit j⟩⟩

end ColimitOfProjectiveLimits

/-! ### Section 4: Positive and Sharpness Witnesses -/

section Witnesses

private lemma isLocallyEuclidean_real_prod_circle_prod_int :
    TopologicalSpace.IsLocallyEuclidean (Multiplicative ℝ × Circle × Multiplicative ℤ) := by
  let e1 : Multiplicative ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    { toFun r := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ Multiplicative.toAdd r
      invFun v := Multiplicative.ofAdd (v 0)
      left_inv _ := rfl
      right_inv v := (EuclideanSpace.equiv (Fin 1) ℝ).injective (by ext i; fin_cases i; rfl)
      continuous_toFun :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun _ ↦ continuous_toAdd)
      continuous_invFun := continuous_ofAdd.comp (EuclideanSpace.proj 0).continuous }
  let e2 : Circle ≃ₜ UnitAddTorus (Fin 1) :=
    (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.trans
      (Homeomorph.funUnique (Fin 1) UnitAddCircle).symm
  let e := (e1.prodCongr e2).prodCongr (Homeomorph.refl (Multiplicative ℤ))
  have hBase : TopologicalSpace.IsLocallyEuclidean
      ((EuclideanSpace ℝ (Fin 1) × UnitAddTorus (Fin 1)) × Multiplicative ℤ) :=
    ⟨1 + 1, ((TopologicalSpace.isLocallyEuclideanOfDim_euclideanSpace 1).prod
      (TopologicalSpace.isLocallyEuclideanOfDim_unitAddTorus 1)).prod_discrete⟩
  exact hBase.of_homeomorph (e.symm.trans (Homeomorph.prodAssoc _ _ _))

/-- Positive witness: `Circle` and `Multiplicative ℝ × Circle × Multiplicative ℤ` are compactly
generated, locally Euclidean, finite-dimensional smooth real Lie groups admitting canonical
isomorphisms to their dual-CG inverse limits `InverseLimitDualCG`. -/
theorem isLocallyEuclidean_compactlyGenerated_witness :
    (TopologicalGroup.IsCompactlyGenerated Circle ∧
      TopologicalSpace.IsLocallyEuclidean Circle ∧
      TopologicalGroup.IsFiniteDimRealLieGroup Circle ∧
      Nonempty (Circle ≃ₜ* InverseLimitDualCG Circle)) ∧
    (TopologicalGroup.IsCompactlyGenerated (Multiplicative ℝ × Circle × Multiplicative ℤ) ∧
      TopologicalSpace.IsLocallyEuclidean (Multiplicative ℝ × Circle × Multiplicative ℤ) ∧
      TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative ℝ × Circle × Multiplicative ℤ) ∧
      Nonempty ((Multiplicative ℝ × Circle × Multiplicative ℤ) ≃ₜ*
        InverseLimitDualCG (Multiplicative ℝ × Circle × Multiplicative ℤ))) :=
  ⟨⟨TopologicalGroup.isCompactlyGenerated_of_compactSpace Circle,
      TopologicalSpace.isLocallyEuclidean_circle, TopologicalGroup.isFiniteDimRealLieGroup_circle,
      ⟨equivInverseLimitDualCG Circle⟩⟩,
    ⟨TopologicalGroup.isCompactlyGenerated_real_prod_circle_prod_int,
      isLocallyEuclidean_real_prod_circle_prod_int,
      TopologicalGroup.IsLocallyEuclidean.isFiniteDimRealLieGroup
        isLocallyEuclidean_real_prod_circle_prod_int,
      ⟨equivInverseLimitDualCG (Multiplicative ℝ × Circle × Multiplicative ℤ)⟩⟩⟩

/-- Positive and sharpness witnesses for inverse limits of locally Euclidean groups:
`Multiplicative ℤ` is a discrete compactly generated locally Euclidean group admitting
`Multiplicative ℤ ≃ₜ* InverseLimitDualCG (Multiplicative ℤ)`, whereas `CantorGroup` is isomorphic
to `InverseLimitDualCG CantorGroup` (every factor of which is a locally Euclidean Lie group) while
failing local Euclideanity, failing finite-dimensional Lie structure, and having a
non-compactly-generated Pontryagin dual. -/
theorem exists_inverseLimit_locallyEuclidean_witness :
    (TopologicalGroup.IsCompactlyGenerated (Multiplicative ℤ) ∧
      TopologicalSpace.IsLocallyEuclidean (Multiplicative ℤ) ∧
      Nonempty (Multiplicative ℤ ≃ₜ* InverseLimitDualCG (Multiplicative ℤ))) ∧
    (Nonempty (TopologicalGroup.CantorGroup ≃ₜ* InverseLimitDualCG TopologicalGroup.CantorGroup) ∧
      (∀ H : CompactlyGeneratedOpenSubgroup (PontryaginDual TopologicalGroup.CantorGroup),
        TopologicalSpace.IsLocallyEuclidean (PontryaginDual H) ∧
          TopologicalGroup.IsFiniteDimRealLieGroup (PontryaginDual H)) ∧
      ¬ TopologicalSpace.IsLocallyEuclidean TopologicalGroup.CantorGroup ∧
      ¬ TopologicalGroup.IsFiniteDimRealLieGroup TopologicalGroup.CantorGroup ∧
      ¬ TopologicalGroup.IsCompactlyGenerated (PontryaginDual TopologicalGroup.CantorGroup)) := by
  refine ⟨⟨TopologicalGroup.isCompactlyGenerated_multiplicative_int,
      TopologicalSpace.isLocallyEuclidean_of_discreteTopology (Multiplicative ℤ),
      ⟨equivInverseLimitDualCG (Multiplicative ℤ)⟩⟩,
    ⟨⟨equivInverseLimitDualCG TopologicalGroup.CantorGroup⟩,
      fun H ↦ ⟨isLocallyEuclidean_pontryaginDual_cgOpenSubgroup H,
        isFiniteDimRealLieGroup_pontryaginDual_cgOpenSubgroup H⟩,
      TopologicalGroup.not_isLocallyEuclidean_cantorGroup,
      TopologicalGroup.not_isFiniteDimRealLieGroup_cantorGroup,
      fun hcg ↦ ?_⟩⟩
  have hEucDual :=
    (TopologicalGroup.isCompactlyGenerated_iff_isLocallyEuclidean_pontryaginDual).mp hcg
  exact TopologicalGroup.not_isLocallyEuclidean_cantorGroup
    (hEucDual.of_homeomorph
      (PontryaginDual.bidualEquiv TopologicalGroup.CantorGroup).toHomeomorph.symm)

end Witnesses

end SchwartzBruhat

end
