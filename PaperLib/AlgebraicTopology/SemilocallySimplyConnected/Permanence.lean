module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.On

import TauCeti.AlgebraicTopology.FundamentalGroup.Incompressible
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Manifold.LocallyContractible

/-!
# Subspace, Categorical, and Infinite-Product Permanence of Semilocal Simple Connectivity

This module develops subspace, categorical, coproduct, open-cover, and arbitrary Cartesian product
permanence theorems for pointwise (`SemilocallySimplyConnectedAt`), set-level
(`SemilocallySimplyConnectedOn`), and global (`TauCeti.SemilocallySimplyConnectedSpace`) semilocal
simple connectivity:

1. **Retracts, homeomorphisms, clopen embeddings, and disjoint unions**:
   - Continuous retractions (`Function.LeftInverse r i`) pull semilocal simple connectivity back at
     individual points (`SemilocallySimplyConnectedAt.of_leftInverse`), along subsets
     (`SemilocallySimplyConnectedOn.of_leftInverse`), globally
     (`TauCeti.SemilocallySimplyConnectedSpace.of_leftInverse`), and across categorical retracts in
     `TopCat` (`CategoryTheory.Retract.semilocallySimplyConnectedSpace`).
   - Homeomorphisms (`X ≃ₜ Y`) preserve semilocal simple connectivity pointwise
     (`Homeomorph.semilocallySimplyConnectedAt_iff`,
     `Homeomorph.semilocallySimplyConnectedAt_apply`), on images and preimages
     (`Homeomorph.semilocallySimplyConnectedOn_image`,
     `Homeomorph.semilocallySimplyConnectedOn_preimage`), and globally
     (`Homeomorph.semilocallySimplyConnectedSpace`,
     `Homeomorph.semilocallySimplyConnectedSpace_iff`).
   - Clopen topological embeddings reflect and push forward semilocal simple connectivity pointwise
     and on subsets (`Topology.IsEmbedding.semilocallySimplyConnectedAt_iff_of_isClopen`,
     `Topology.IsEmbedding.semilocallySimplyConnectedOn_iff_of_isClopen`,
     `IsClopen.semilocallySimplyConnectedSpace`), yielding exact pointwise and global
     characterizations and typeclass instances for binary disjoint unions `X ⊕ Y`
     (`semilocallySimplyConnectedAt_inl_iff`, `semilocallySimplyConnectedAt_inr_iff`,
     `TauCeti.semilocallySimplyConnectedSpace_sum_iff`,
     `TauCeti.instSemilocallySimplyConnectedSpaceSum`) and arbitrary indexed disjoint unions
     `Σ i, X i` (`semilocallySimplyConnectedAt_sigmaMk_iff`,
     `TauCeti.semilocallySimplyConnectedSpace_sigma_iff`,
     `TauCeti.instSemilocallySimplyConnectedSpaceSigma`).
2. **Open embeddings, open covers, and `π₁`-injective open subsets**:
   - Open embeddings push semilocal simple connectivity forward unconditionally
     (`Topology.IsOpenEmbedding.semilocallySimplyConnectedAt`,
     `Topology.IsOpenEmbedding.semilocallySimplyConnectedOn_image`), so open covers by semilocally
     simply connected subspaces glue to a semilocally simply connected ambient space
     (`TauCeti.SemilocallySimplyConnectedSpace.of_isOpen_cover`,
     `TauCeti.SemilocallySimplyConnectedSpace.of_iUnion_eq_univ`).
   - Pullback along an open embedding is characterized exactly by ambient semilocal simple
     connectivity at the image together with local reflection of ambiently null-homotopic loops
     (`Topology.IsOpenEmbedding.semilocallySimplyConnectedAt_iff`), specializing to an unconditional
     equivalence at basepoints of `π₁`-injective open subsets
     (`IsOpen.semilocallySimplyConnectedAt_subtype_iff`).
3. **Arbitrary indexed Cartesian products and infinite tori**:
   - On `∀ i : ι, X i`, `SemilocallySimplyConnectedAt x` holds if and only if every coordinate
     `X i` is semilocally simply connected at `x i` and all loops at `x i` are null-homotopic
     (equivalently, `FundamentalGroup (X i) (x i)` is trivial) for cofinitely many indices `i : ι`
     (`semilocallySimplyConnectedAt_pi_iff_loops`, `semilocallySimplyConnectedAt_pi_iff`), with
     pointwise and global specializations to binary and finite products
     (`semilocallySimplyConnectedAt_prod_iff`, `TauCeti.semilocallySimplyConnectedSpace_prod_iff`,
     `semilocallySimplyConnectedAt_pi_iff_of_finite`,
     `TauCeti.instSemilocallySimplyConnectedSpacePi`) and global cofinite criteria and converses
     (`TauCeti.SemilocallySimplyConnectedSpace.of_finite_nontrivial_fundamentalGroup`,
     `TauCeti.SemilocallySimplyConnectedSpace.of_finite_not_simplyConnectedSpace`,
     `TauCeti.SemilocallySimplyConnectedSpace.of_cofinite_simplyConnectedSpace`,
     `TauCeti.semilocallySimplyConnectedSpace_pi_imp`,
     `TauCeti.semilocallySimplyConnectedSpace_pi_iff_of_pathConnectedSpace`).
   - For any infinite index type `ι`, every factor of the compact infinite torus `ι → Circle` is
     compact, connected, locally path-connected, and strongly locally contractible, yet `ι → Circle`
     fails to be semilocally simply connected at every point
     (`not_semilocallySimplyConnectedAt_pi_circle`,
     `TauCeti.not_semilocallySimplyConnectedSpace_pi_circle`,
     `TauCeti.infinite_torus_not_semilocallySimplyConnected`,
     `TauCeti.nat_pi_circle_not_semilocallySimplyConnectedSpace`), contrasted with the contractible
     countable product `ℕ → ℝ` (`TauCeti.nat_pi_real_semilocallySimplyConnectedSpace`).

## Main declarations

* `SemilocallySimplyConnectedAt.of_leftInverse`,
  `SemilocallySimplyConnectedOn.of_leftInverse`,
  `TauCeti.SemilocallySimplyConnectedSpace.of_leftInverse`,
  `CategoryTheory.Retract.semilocallySimplyConnectedSpace`: retract permanence.
* `Homeomorph.semilocallySimplyConnectedAt_iff`,
  `Homeomorph.semilocallySimplyConnectedAt_apply`,
  `Homeomorph.semilocallySimplyConnectedOn_image`,
  `Homeomorph.semilocallySimplyConnectedOn_preimage`,
  `Homeomorph.semilocallySimplyConnectedSpace`,
  `Homeomorph.semilocallySimplyConnectedSpace_iff`: homeomorphism invariance.
* `Topology.IsEmbedding.semilocallySimplyConnectedAt_iff_of_isClopen`,
  `Topology.IsEmbedding.semilocallySimplyConnectedOn_iff_of_isClopen`,
  `IsClopen.semilocallySimplyConnectedSpace`,
  `semilocallySimplyConnectedAt_inl_iff`,
  `semilocallySimplyConnectedAt_inr_iff`,
  `TauCeti.semilocallySimplyConnectedSpace_sum_iff`,
  `TauCeti.instSemilocallySimplyConnectedSpaceSum`,
  `semilocallySimplyConnectedAt_sigmaMk_iff`,
  `TauCeti.semilocallySimplyConnectedSpace_sigma_iff`,
  `TauCeti.instSemilocallySimplyConnectedSpaceSigma`: clopen embeddings and binary/indexed
  disjoint unions.
* `Topology.IsOpenEmbedding.semilocallySimplyConnectedAt`,
  `Topology.IsOpenEmbedding.semilocallySimplyConnectedOn_image`,
  `TauCeti.SemilocallySimplyConnectedSpace.of_isOpen_cover`,
  `TauCeti.SemilocallySimplyConnectedSpace.of_iUnion_eq_univ`,
  `Topology.IsOpenEmbedding.semilocallySimplyConnectedAt_iff`,
  `IsOpen.semilocallySimplyConnectedAt_subtype_iff`: open embeddings, open covers, and local loop
  reflection.
* `semilocallySimplyConnectedAt_pi_iff_loops`,
  `semilocallySimplyConnectedAt_pi_iff`,
  `semilocallySimplyConnectedAt_prod_iff`,
  `TauCeti.semilocallySimplyConnectedSpace_prod_iff`,
  `semilocallySimplyConnectedAt_pi_iff_of_finite`,
  `TauCeti.instSemilocallySimplyConnectedSpacePi`,
  `TauCeti.SemilocallySimplyConnectedSpace.of_finite_nontrivial_fundamentalGroup`,
  `TauCeti.SemilocallySimplyConnectedSpace.of_finite_not_simplyConnectedSpace`,
  `TauCeti.SemilocallySimplyConnectedSpace.of_cofinite_simplyConnectedSpace`,
  `TauCeti.semilocallySimplyConnectedSpace_pi_imp`,
  `TauCeti.semilocallySimplyConnectedSpace_pi_iff_of_pathConnectedSpace`: finite and arbitrary
  Cartesian products.
* `not_semilocallySimplyConnectedAt_pi_circle`,
  `TauCeti.not_semilocallySimplyConnectedSpace_pi_circle`,
  `TauCeti.infinite_torus_not_semilocallySimplyConnected`,
  `TauCeti.nat_pi_circle_not_semilocallySimplyConnectedSpace`,
  `TauCeti.nat_pi_real_semilocallySimplyConnectedSpace`: infinite-torus failure and countable real
  product contrast witnesses.
-/

public section

noncomputable section

open CategoryTheory Filter Set Topology

universe u

/-! ### Private Helpers -/

private lemma semilocallySimplyConnectedOn_forall_iff {X : Type*} [TopologicalSpace X]
    {S : Set X} :
    SemilocallySimplyConnectedOn S ↔ ∀ x ∈ S, SemilocallySimplyConnectedAt x := by
  rw [semilocallySimplyConnectedOn_iff]
  exact forall₂_congr fun _ _ ↦ semilocallySimplyConnectedAt_iff.symm

/-! ### Retracts -/

section Retracts

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

/-- If `i : A → X` and `r : X → A` are continuous maps with `Function.LeftInverse r i`, then
semilocal simple connectivity of `X` at `i a` pulls back to `A` at `a`. -/
theorem SemilocallySimplyConnectedAt.of_leftInverse {i : A → X} {r : X → A}
    (hi : Continuous i) (hr : Continuous r) (hri : Function.LeftInverse r i) {a : A}
    (h : SemilocallySimplyConnectedAt (i a)) : SemilocallySimplyConnectedAt a :=
  h.of_map_injective ⟨i, hi⟩
    ((TauCeti.isIncompressible_of_leftInverse (f := ⟨i, hi⟩) (r := ⟨r, hr⟩)
      (ContinuousMap.ext hri)).fundamentalGroup_injective a)

/-- If `i : A → X` and `r : X → A` are continuous maps with `Function.LeftInverse r i`, then
semilocal simple connectivity of `X` on `i '' S` pulls back to `A` on `S`. -/
theorem SemilocallySimplyConnectedOn.of_leftInverse {i : A → X} {r : X → A}
    (hi : Continuous i) (hr : Continuous r) (hri : Function.LeftInverse r i) {S : Set A}
    (h : SemilocallySimplyConnectedOn (i '' S)) : SemilocallySimplyConnectedOn S :=
  semilocallySimplyConnectedOn_forall_iff.mpr fun _ ha ↦
    (h.at (mem_image_of_mem i ha)).of_leftInverse hi hr hri

/-- A topological space admitting a continuous map into a semilocally simply connected space with a
continuous left inverse is itself semilocally simply connected. -/
theorem TauCeti.SemilocallySimplyConnectedSpace.of_leftInverse
    [TauCeti.SemilocallySimplyConnectedSpace X] {i : A → X} {r : X → A}
    (hi : Continuous i) (hr : Continuous r) (hri : Function.LeftInverse r i) :
    TauCeti.SemilocallySimplyConnectedSpace A :=
  ⟨fun a ↦
    (TauCeti.SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt (i a)).of_leftInverse
      hi hr hri⟩

end Retracts

section TopCatRetract

variable {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]

/-- A categorical retract of a semilocally simply connected space in `TopCat` is semilocally simply
connected. -/
theorem CategoryTheory.Retract.semilocallySimplyConnectedSpace
    [TauCeti.SemilocallySimplyConnectedSpace X]
    (R : CategoryTheory.Retract (TopCat.of A) (TopCat.of X)) :
    TauCeti.SemilocallySimplyConnectedSpace A :=
  .of_leftInverse R.i.hom.continuous R.r.hom.continuous fun a ↦
    DFunLike.congr_fun (congrArg TopCat.Hom.hom R.retract) a

end TopCatRetract

/-! ### Homeomorphisms -/

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism `h : X ≃ₜ Y` preserves semilocal simple connectivity at every point. -/
theorem semilocallySimplyConnectedAt_iff (h : X ≃ₜ Y) {x : X} :
    SemilocallySimplyConnectedAt x ↔ SemilocallySimplyConnectedAt (h x) :=
  ⟨fun hx ↦
    (show SemilocallySimplyConnectedAt (h.symm (h x)) from (h.symm_apply_apply x).symm ▸ hx)
      |>.of_leftInverse h.symm.continuous h.continuous h.right_inv,
    fun hhx ↦ hhx.of_leftInverse h.continuous h.symm.continuous h.left_inv⟩

/-- Simplification form of pointwise semilocal simple connectivity across a homeomorphism. -/
@[simp, grind =]
theorem semilocallySimplyConnectedAt_apply (h : X ≃ₜ Y) {x : X} :
    SemilocallySimplyConnectedAt (h x) ↔ SemilocallySimplyConnectedAt x :=
  (h.semilocallySimplyConnectedAt_iff).symm

/-- Set-level semilocal simple connectivity on the image under a homeomorphism. -/
@[simp, grind =]
theorem semilocallySimplyConnectedOn_image (h : X ≃ₜ Y) {S : Set X} :
    SemilocallySimplyConnectedOn (h '' S) ↔ SemilocallySimplyConnectedOn S := by
  simp only [semilocallySimplyConnectedOn_forall_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, semilocallySimplyConnectedAt_apply]

/-- A homeomorphism `h : X ≃ₜ Y` preserves semilocal simple connectivity on subsets (`S` vs
`h '' S`). -/
theorem semilocallySimplyConnectedOn_image_iff (h : X ≃ₜ Y) {S : Set X} :
    SemilocallySimplyConnectedOn S ↔ SemilocallySimplyConnectedOn (h '' S) :=
  h.semilocallySimplyConnectedOn_image.symm

/-- Set-level semilocal simple connectivity on the preimage under a homeomorphism. -/
@[simp, grind =]
theorem semilocallySimplyConnectedOn_preimage (h : X ≃ₜ Y) {T : Set Y} :
    SemilocallySimplyConnectedOn (h ⁻¹' T) ↔ SemilocallySimplyConnectedOn T := by
  rw [← h.image_symm]
  exact h.symm.semilocallySimplyConnectedOn_image

/-- Semilocal simple connectivity pulls back across a homeomorphism `X ≃ₜ Y`. -/
theorem semilocallySimplyConnectedSpace [TauCeti.SemilocallySimplyConnectedSpace Y]
    (h : X ≃ₜ Y) : TauCeti.SemilocallySimplyConnectedSpace X :=
  .of_leftInverse h.continuous h.symm.continuous h.left_inv

/-- Global semilocal simple connectivity is invariant under homeomorphisms. -/
theorem semilocallySimplyConnectedSpace_iff (h : X ≃ₜ Y) :
    TauCeti.SemilocallySimplyConnectedSpace X ↔ TauCeti.SemilocallySimplyConnectedSpace Y :=
  ⟨fun _ ↦ h.symm.semilocallySimplyConnectedSpace, fun _ ↦ h.semilocallySimplyConnectedSpace⟩

end Homeomorph

/-! ### Open Embeddings, Open Covers, and `π₁`-Injective Open Subsets -/

section OpenEmbeddings

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open embedding `e : Y → X` unconditionally pushes semilocal simple connectivity forward from
`y` to `e y`. -/
theorem Topology.IsOpenEmbedding.semilocallySimplyConnectedAt {e : Y → X}
    (he : Topology.IsOpenEmbedding e) {y : Y} (hy : SemilocallySimplyConnectedAt y) :
    SemilocallySimplyConnectedAt (e y) := by
  obtain ⟨V, hVo, hyV, hVloop⟩ := semilocallySimplyConnectedAt_iff.mp hy
  refine semilocallySimplyConnectedAt_iff.mpr
    ⟨e '' V, he.isOpenMap V hVo, mem_image_of_mem e hyV, fun δ hδ ↦ ?_⟩
  let φ := he.isEmbedding.toHomeomorph
  have hδ_range : ∀ t, δ t ∈ range e := fun t ↦ image_subset_range e V (hδ ⟨t, rfl⟩)
  let γ : Path y y :=
    { toFun := fun t ↦ φ.symm ⟨δ t, hδ_range t⟩
      continuous_toFun := φ.symm.continuous.comp (δ.continuous.subtype_mk hδ_range)
      source' := by
        have h0 : (⟨δ 0, hδ_range 0⟩ : range e) = φ y := Subtype.ext δ.source
        rw [h0]
        exact φ.symm_apply_apply y
      target' := by
        have h1 : (⟨δ 1, hδ_range 1⟩ : range e) = φ y := Subtype.ext δ.target
        rw [h1]
        exact φ.symm_apply_apply y }
  have hγV : range γ ⊆ V := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨w, hwV, hwe⟩ := hδ ⟨t, rfl⟩
    have h1 : e (γ t) = δ t :=
      congrArg Subtype.val (φ.apply_symm_apply ⟨δ t, hδ_range t⟩)
    rwa [he.injective (h1.trans hwe.symm)]
  have hγ_null : γ.Homotopic (Path.refl y) := hVloop γ hγV
  have hmap : γ.map he.continuous = δ := by
    ext t
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨δ t, hδ_range t⟩)
  rw [← hmap]
  exact hγ_null.map ⟨e, he.continuous⟩

/-- An open embedding `e : Y → X` unconditionally pushes set-level semilocal simple connectivity
forward from `S` to `e '' S`. -/
theorem Topology.IsOpenEmbedding.semilocallySimplyConnectedOn_image {e : Y → X}
    (he : Topology.IsOpenEmbedding e) {S : Set Y} (hS : SemilocallySimplyConnectedOn S) :
    SemilocallySimplyConnectedOn (e '' S) := by
  rw [semilocallySimplyConnectedOn_forall_iff]
  rintro x ⟨y, hyS, rfl⟩
  exact he.semilocallySimplyConnectedAt (hS.at hyS)

/-- If a topological space `X` is covered by open subsets `U α`, each of which is semilocally simply
connected in the subspace topology, then `X` is semilocally simply connected. -/
theorem TauCeti.SemilocallySimplyConnectedSpace.of_isOpen_cover {α : Sort*} {U : α → Set X}
    (hUo : ∀ a, IsOpen (U a)) (hcover : ∀ x : X, ∃ a, x ∈ U a)
    (hU : ∀ a, TauCeti.SemilocallySimplyConnectedSpace (U a)) :
    TauCeti.SemilocallySimplyConnectedSpace X :=
  ⟨fun x ↦ by
    obtain ⟨a, hxa⟩ := hcover x
    exact (hUo a).isOpenEmbedding_subtypeVal.semilocallySimplyConnectedAt
      ((hU a).semilocallySimplyConnectedAt ⟨x, hxa⟩)⟩

/-- Open-cover gluing formulated with `(⋃ a, U a) = Set.univ` and subtype typeclass instances. -/
theorem TauCeti.SemilocallySimplyConnectedSpace.of_iUnion_eq_univ {α : Sort*} {U : α → Set X}
    (hUo : ∀ a, IsOpen (U a)) (hcover : (⋃ a, U a) = univ)
    [∀ a, TauCeti.SemilocallySimplyConnectedSpace (U a)] :
    TauCeti.SemilocallySimplyConnectedSpace X :=
  .of_isOpen_cover hUo (fun x ↦ mem_iUnion.mp (hcover ▸ mem_univ x)) inferInstance

/-- Exact pullback characterization along an open embedding `e : Y → X`: `Y` is semilocally simply
connected at `y` if and only if `X` is semilocally simply connected at `e y` and `y` admits a
neighbourhood `W ∈ 𝓝 y` in which every loop at `y` whose image in `X` is null-homotopic is already
null-homotopic in `Y`. -/
theorem Topology.IsOpenEmbedding.semilocallySimplyConnectedAt_iff {e : Y → X}
    (he : Topology.IsOpenEmbedding e) {y : Y} :
    SemilocallySimplyConnectedAt y ↔
      SemilocallySimplyConnectedAt (e y) ∧
        ∃ W ∈ 𝓝 y, ∀ γ : Path y y, range γ ⊆ W →
          (γ.map he.continuous).Homotopic (Path.refl (e y)) → γ.Homotopic (Path.refl y) := by
  constructor
  · intro hy
    obtain ⟨W, hW, hW_loops⟩ := semilocallySimplyConnectedAt_def.mp hy
    exact ⟨he.semilocallySimplyConnectedAt hy, W, hW, fun γ hγ _ ↦ hW_loops γ hγ⟩
  · rintro ⟨hey, W, hW, hrefl⟩
    obtain ⟨U, hU, hU_loops⟩ := semilocallySimplyConnectedAt_def.mp hey
    refine semilocallySimplyConnectedAt_def.mpr
      ⟨e ⁻¹' U ∩ W, inter_mem (he.continuous.continuousAt.preimage_mem_nhds hU) hW, fun γ hγ ↦ ?_⟩
    refine hrefl γ (hγ.trans inter_subset_right) (hU_loops (γ.map he.continuous) ?_)
    rintro _ ⟨t, rfl⟩
    exact (hγ ⟨t, rfl⟩).1

/-- If `U : Set X` is open and its subtype inclusion induces an injective homomorphism
`π₁(U, x) → π₁(X, x)` at `x : U`, then `U` is semilocally simply connected at `x` if and only if
`X` is semilocally simply connected at `(x : X)`. -/
theorem IsOpen.semilocallySimplyConnectedAt_subtype_iff {U : Set X} (hU : IsOpen U) {x : U}
    (hinj : Function.Injective (FundamentalGroup.map (ContinuousMap.subtypeVal U) x)) :
    SemilocallySimplyConnectedAt x ↔ SemilocallySimplyConnectedAt (x : X) :=
  ⟨hU.isOpenEmbedding_subtypeVal.semilocallySimplyConnectedAt,
   fun hx ↦ hx.of_map_injective (ContinuousMap.subtypeVal U) hinj⟩

end OpenEmbeddings

/-! ### Clopen Embeddings and Disjoint Unions -/

section ClopenAndCoproducts

variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]

/-- A topological embedding `e : A → X` with clopen range preserves and reflects semilocal simple
connectivity at every point `a : A`. -/
theorem Topology.IsEmbedding.semilocallySimplyConnectedAt_iff_of_isClopen {e : A → X}
    (he : Topology.IsEmbedding e) (hcl : IsClopen (range e)) {a : A} :
    SemilocallySimplyConnectedAt a ↔ SemilocallySimplyConnectedAt (e a) := by
  refine ⟨Topology.IsOpenEmbedding.semilocallySimplyConnectedAt
    { he with isOpen_range := hcl.isOpen }, fun hea ↦ ?_⟩
  classical
  let φ := he.toHomeomorph
  let r : X → A := fun x ↦ if hx : x ∈ range e then φ.symm ⟨x, hx⟩ else a
  have hre : Function.LeftInverse r e := fun b ↦ by
    have hb : e b ∈ range e := ⟨b, rfl⟩
    have hφ : (⟨e b, hb⟩ : range e) = φ b := rfl
    simp only [r, hb, ↓reduceDIte, hφ, Homeomorph.symm_apply_apply]
  have hr_cont : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [continuousAt_def]
    intro V hV
    by_cases hx : x ∈ range e
    · simp only [r, hx, ↓reduceDIte] at hV
      have hsub : Subtype.val '' (φ.symm ⁻¹' V) ∈ 𝓝 x :=
        hcl.isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr
          (φ.symm.continuous.continuousAt.preimage_mem_nhds hV)
      refine mem_of_superset hsub ?_
      rintro z ⟨⟨z, hz⟩, hzV, rfl⟩
      simpa only [mem_preimage, r, hz, ↓reduceDIte] using hzV
    · have haV : a ∈ V := by simpa only [r, hx, ↓reduceDIte] using mem_of_mem_nhds hV
      refine mem_of_superset (hcl.isClosed.isOpen_compl.mem_nhds hx) fun z hz ↦ ?_
      have hz' : z ∉ range e := hz
      simpa only [mem_preimage, r, hz', ↓reduceDIte] using haV
  exact hea.of_leftInverse he.continuous hr_cont hre

/-- A topological embedding `e : A → X` with clopen range preserves and reflects set-level semilocal
simple connectivity (`S` vs `e '' S`). -/
theorem Topology.IsEmbedding.semilocallySimplyConnectedOn_iff_of_isClopen {e : A → X}
    (he : Topology.IsEmbedding e) (hcl : IsClopen (range e)) {S : Set A} :
    SemilocallySimplyConnectedOn S ↔ SemilocallySimplyConnectedOn (e '' S) := by
  simp only [semilocallySimplyConnectedOn_forall_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun a _ ↦ he.semilocallySimplyConnectedAt_iff_of_isClopen hcl

/-- Every clopen subspace of a semilocally simply connected space is semilocally simply connected in
the subspace topology. -/
theorem IsClopen.semilocallySimplyConnectedSpace [TauCeti.SemilocallySimplyConnectedSpace X]
    {U : Set X} (hU : IsClopen U) : TauCeti.SemilocallySimplyConnectedSpace U :=
  ⟨fun u ↦
    (Topology.IsEmbedding.subtypeVal.semilocallySimplyConnectedAt_iff_of_isClopen
      (by simpa only [Subtype.range_coe_subtype, ofPred_mem_eq] using hU)).mpr
      (TauCeti.SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt (u : X))⟩

/-- A binary disjoint union `X ⊕ Y` is semilocally simply connected at `Sum.inl x` if and only if
`X` is semilocally simply connected at `x`. -/
@[simp, grind =]
theorem semilocallySimplyConnectedAt_inl_iff {x : X} :
    SemilocallySimplyConnectedAt (Sum.inl x : X ⊕ Y) ↔ SemilocallySimplyConnectedAt x :=
  (Topology.IsEmbedding.inl.semilocallySimplyConnectedAt_iff_of_isClopen isClopen_range_inl).symm

/-- A binary disjoint union `X ⊕ Y` is semilocally simply connected at `Sum.inr y` if and only if
`Y` is semilocally simply connected at `y`. -/
@[simp, grind =]
theorem semilocallySimplyConnectedAt_inr_iff {y : Y} :
    SemilocallySimplyConnectedAt (Sum.inr y : X ⊕ Y) ↔ SemilocallySimplyConnectedAt y :=
  (Topology.IsEmbedding.inr.semilocallySimplyConnectedAt_iff_of_isClopen isClopen_range_inr).symm

/-- A binary disjoint union `X ⊕ Y` is semilocally simply connected if and only if both `X` and `Y`
are semilocally simply connected. -/
theorem TauCeti.semilocallySimplyConnectedSpace_sum_iff :
    TauCeti.SemilocallySimplyConnectedSpace (X ⊕ Y) ↔
      TauCeti.SemilocallySimplyConnectedSpace X ∧ TauCeti.SemilocallySimplyConnectedSpace Y := by
  refine ⟨fun h ↦ ⟨⟨fun x ↦ semilocallySimplyConnectedAt_inl_iff.mp
      (h.semilocallySimplyConnectedAt (Sum.inl x))⟩,
    ⟨fun y ↦ semilocallySimplyConnectedAt_inr_iff.mp
      (h.semilocallySimplyConnectedAt (Sum.inr y))⟩⟩, ?_⟩
  rintro ⟨hX, hY⟩
  refine ⟨?_⟩
  rintro (x | y)
  · exact semilocallySimplyConnectedAt_inl_iff.mpr (hX.semilocallySimplyConnectedAt x)
  · exact semilocallySimplyConnectedAt_inr_iff.mpr (hY.semilocallySimplyConnectedAt y)

namespace TauCeti

/-- The binary disjoint union of two semilocally simply connected spaces is semilocally simply
connected. -/
instance instSemilocallySimplyConnectedSpaceSum
    [SemilocallySimplyConnectedSpace X] [SemilocallySimplyConnectedSpace Y] :
    SemilocallySimplyConnectedSpace (X ⊕ Y) :=
  semilocallySimplyConnectedSpace_sum_iff.mpr ⟨inferInstance, inferInstance⟩

end TauCeti

end ClopenAndCoproducts

section IndexedCoproducts

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- An indexed disjoint union `Σ j, X j` is semilocally simply connected at `⟨i, x⟩` if and only if
the `i`-th summand `X i` is semilocally simply connected at `x`. -/
@[simp, grind =]
theorem semilocallySimplyConnectedAt_sigmaMk_iff {i : ι} {x : X i} :
    SemilocallySimplyConnectedAt (⟨i, x⟩ : Σ j, X j) ↔ SemilocallySimplyConnectedAt x :=
  (Topology.IsOpenEmbedding.sigmaMk.isEmbedding.semilocallySimplyConnectedAt_iff_of_isClopen
    isClopen_range_sigmaMk).symm

/-- An indexed disjoint union `Σ i, X i` is semilocally simply connected if and only if every
summand `X i` is semilocally simply connected. -/
theorem TauCeti.semilocallySimplyConnectedSpace_sigma_iff :
    TauCeti.SemilocallySimplyConnectedSpace (Σ i, X i) ↔
      ∀ i, TauCeti.SemilocallySimplyConnectedSpace (X i) :=
  ⟨fun h i ↦ ⟨fun x ↦ semilocallySimplyConnectedAt_sigmaMk_iff.mp
    (h.semilocallySimplyConnectedAt ⟨i, x⟩)⟩,
   fun h ↦ ⟨fun ⟨i, x⟩ ↦ semilocallySimplyConnectedAt_sigmaMk_iff.mpr
    ((h i).semilocallySimplyConnectedAt x)⟩⟩

namespace TauCeti

/-- An arbitrary indexed disjoint union of semilocally simply connected spaces is semilocally simply
connected. -/
instance instSemilocallySimplyConnectedSpaceSigma
    [∀ i, SemilocallySimplyConnectedSpace (X i)] :
    SemilocallySimplyConnectedSpace (Σ i, X i) :=
  semilocallySimplyConnectedSpace_sigma_iff.mpr inferInstance

end TauCeti

end IndexedCoproducts

/-! ### Finite and Arbitrary Indexed Products -/

section Products

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- **Arbitrary indexed product criterion (loop form).** An indexed product `∀ i, X i` is
semilocally simply connected at `x` if and only if each factor `X i` is semilocally simply connected
at `x i` and for all but finitely many indices `i : ι`, every loop in `X i` based at `x i` is
null-homotopic in `X i`. -/
theorem semilocallySimplyConnectedAt_pi_iff_loops {x : ∀ i, X i} :
    SemilocallySimplyConnectedAt x ↔
      (∀ i, SemilocallySimplyConnectedAt (x i)) ∧
        {i : ι | ¬ ∀ γ : Path (x i) (x i), γ.Homotopic (Path.refl (x i))}.Finite := by
  classical
  have hcont_upd : ∀ j : ι, Continuous (Function.update x j) :=
    fun j ↦ continuous_const.update j continuous_id
  constructor
  · intro hx
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hxj : SemilocallySimplyConnectedAt (Function.update x j (x j)) := by
        rwa [Function.update_eq_self]
      exact hxj.of_leftInverse (hcont_upd j) (continuous_apply j)
        (fun y ↦ Function.update_self j y x)
    · obtain ⟨W, hW, hW_loops⟩ := semilocallySimplyConnectedAt_def.mp hx
      rw [nhds_pi, Filter.mem_pi'] at hW
      obtain ⟨F, U, hU, hFUW⟩ := hW
      refine F.finite_toSet.subset fun j hj ↦ ?_
      by_contra hjF
      apply hj
      intro γ
      have hupd : x = Function.update x j (x j) := (Function.update_eq_self j x).symm
      let δ : Path x x := (γ.map (hcont_upd j)).cast hupd hupd
      have hδW : range δ ⊆ W := by
        refine Subset.trans ?_ hFUW
        rintro _ ⟨t, rfl⟩ i hi
        have hij : i ≠ j := fun h ↦ hjF (h ▸ hi)
        change Function.update x j (γ t) i ∈ U i
        simpa only [Function.update_of_ne hij] using mem_of_mem_nhds (hU i)
      have hmap : δ.map (continuous_apply j) = γ := by
        ext t
        exact Function.update_self j (γ t) x
      have hδ_null := (hW_loops δ hδW).map (ContinuousMap.eval j)
      change (δ.map (continuous_apply j)).Homotopic (Path.refl (x j)) at hδ_null
      rwa [hmap] at hδ_null
  · rintro ⟨h_at, h_fin⟩
    choose U hU hU_loops using fun i ↦ semilocallySimplyConnectedAt_def.mp (h_at i)
    set S : Set ι := {i : ι | ¬ ∀ γ : Path (x i) (x i), γ.Homotopic (Path.refl (x i))}
    refine semilocallySimplyConnectedAt_def.mpr
      ⟨S.pi U, set_pi_mem_nhds h_fin fun i _ ↦ hU i, fun γ hγ ↦ ?_⟩
    have hcoord : ∀ i, (γ.map (continuous_apply i)).Homotopic (Path.refl (x i)) := fun i ↦ by
      by_cases hi : i ∈ S
      · refine hU_loops i (γ.map (continuous_apply i)) ?_
        rintro _ ⟨t, rfl⟩
        exact hγ ⟨t, rfl⟩ i hi
      · exact (not_not.mp hi) (γ.map (continuous_apply i))
    let H : ∀ i, (γ.map (continuous_apply i)).Homotopy (Path.refl (x i)) :=
      fun i ↦ Classical.choice (hcoord i)
    have hpi : (Path.pi fun i ↦ γ.map (continuous_apply i)).Homotopic
        (Path.pi fun i ↦ Path.refl (x i)) :=
      ⟨Path.Homotopic.piHomotopy (fun i ↦ γ.map (continuous_apply i))
        (fun i ↦ Path.refl (x i)) H⟩
    have hleft : (Path.pi fun i ↦ γ.map (continuous_apply i)) = γ := by
      ext t i
      rfl
    have hright : (Path.pi fun i ↦ Path.refl (x i)) = Path.refl x := by
      ext t i
      rfl
    rwa [hleft, hright] at hpi

/-- **Arbitrary indexed product criterion (fundamental-group form).** An indexed product
`∀ i, X i` is semilocally simply connected at `x` if and only if each factor `X i` is semilocally
simply connected at `x i` and `{i : ι | Nontrivial (FundamentalGroup (X i) (x i))}` is finite. -/
theorem semilocallySimplyConnectedAt_pi_iff {x : ∀ i, X i} :
    SemilocallySimplyConnectedAt x ↔
      (∀ i, SemilocallySimplyConnectedAt (x i)) ∧
        {i : ι | Nontrivial (FundamentalGroup (X i) (x i))}.Finite := by
  have hset : {i : ι | Nontrivial (FundamentalGroup (X i) (x i))} =
      {i : ι | ¬ ∀ γ : Path (x i) (x i), γ.Homotopic (Path.refl (x i))} := by
    ext i
    simp only [mem_ofPred_eq, ← not_subsingleton_iff_nontrivial,
      TauCeti.subsingleton_fundamentalGroup_iff]
  rw [hset]
  exact semilocallySimplyConnectedAt_pi_iff_loops

/-- A finite indexed product `∀ i, X i` is semilocally simply connected at `x` if and only if every
factor `X i` is semilocally simply connected at `x i`. -/
theorem semilocallySimplyConnectedAt_pi_iff_of_finite [Finite ι] {x : ∀ i, X i} :
    SemilocallySimplyConnectedAt x ↔ ∀ i, SemilocallySimplyConnectedAt (x i) := by
  rw [semilocallySimplyConnectedAt_pi_iff_loops]
  exact and_iff_left (toFinite _)

namespace TauCeti

/-- A finite indexed product of semilocally simply connected spaces is semilocally simply
connected. -/
instance instSemilocallySimplyConnectedSpacePi [Finite ι]
    [∀ i, SemilocallySimplyConnectedSpace (X i)] :
    SemilocallySimplyConnectedSpace (∀ i, X i) :=
  ⟨fun x ↦ semilocallySimplyConnectedAt_pi_iff_of_finite.mpr fun i ↦
    SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt (x i)⟩

end TauCeti

/-- If every factor `X i` is semilocally simply connected and only finitely many indices `i : ι`
admit a basepoint with nontrivial fundamental group, then `∀ i, X i` is semilocally simply
connected. -/
theorem TauCeti.SemilocallySimplyConnectedSpace.of_finite_nontrivial_fundamentalGroup
    [∀ i, TauCeti.SemilocallySimplyConnectedSpace (X i)]
    (hfin : {i : ι | ∃ y : X i, Nontrivial (FundamentalGroup (X i) y)}.Finite) :
    TauCeti.SemilocallySimplyConnectedSpace (∀ i, X i) :=
  ⟨fun x ↦ semilocallySimplyConnectedAt_pi_iff.mpr
    ⟨fun i ↦ TauCeti.SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt (x i),
      hfin.subset fun i hi ↦ ⟨x i, hi⟩⟩⟩

/-- If every factor `X i` is semilocally simply connected and
`{i : ι | ¬ SimplyConnectedSpace (X i)}` is finite, then `∀ i, X i` is semilocally simply
connected. -/
theorem TauCeti.SemilocallySimplyConnectedSpace.of_finite_not_simplyConnectedSpace
    [∀ i, TauCeti.SemilocallySimplyConnectedSpace (X i)]
    (hfin : {i : ι | ¬ SimplyConnectedSpace (X i)}.Finite) :
    TauCeti.SemilocallySimplyConnectedSpace (∀ i, X i) :=
  .of_finite_nontrivial_fundamentalGroup <| hfin.subset fun _ ⟨y, _⟩ ↦
    TauCeti.not_simplyConnectedSpace_of_nontrivial_fundamentalGroup y

/-- If every factor `X i` is semilocally simply connected and `X i` is simply connected for
cofinitely many `i : ι`, then `∀ i, X i` is semilocally simply connected. -/
theorem TauCeti.SemilocallySimplyConnectedSpace.of_cofinite_simplyConnectedSpace
    [∀ i, TauCeti.SemilocallySimplyConnectedSpace (X i)]
    (hcofin : ∀ᶠ i in Filter.cofinite, SimplyConnectedSpace (X i)) :
    TauCeti.SemilocallySimplyConnectedSpace (∀ i, X i) :=
  .of_finite_not_simplyConnectedSpace hcofin

/-- Converse on nonempty products: if `∀ i, X i` is semilocally simply connected and
`x : ∀ i, X i`, then every factor `X i` is semilocally simply connected and
`{i : ι | Nontrivial (FundamentalGroup (X i) (x i))}` is finite. -/
theorem TauCeti.semilocallySimplyConnectedSpace_pi_imp
    [TauCeti.SemilocallySimplyConnectedSpace (∀ i, X i)] (x : ∀ i, X i) :
    (∀ i, TauCeti.SemilocallySimplyConnectedSpace (X i)) ∧
      {i : ι | Nontrivial (FundamentalGroup (X i) (x i))}.Finite := by
  classical
  refine ⟨fun j ↦ ?_,
    (semilocallySimplyConnectedAt_pi_iff.mp
      (TauCeti.SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt x)).2⟩
  exact .of_leftInverse (continuous_const.update j continuous_id) (continuous_apply j)
    (fun y ↦ Function.update_self j y x)

/-- Exact global characterization on products of path-connected spaces: given `x : ∀ i, X i`, the
product `∀ i, X i` is semilocally simply connected if and only if every `X i` is semilocally simply
connected and `{i : ι | Nontrivial (FundamentalGroup (X i) (x i))}` is finite. -/
theorem TauCeti.semilocallySimplyConnectedSpace_pi_iff_of_pathConnectedSpace
    [∀ i, PathConnectedSpace (X i)] (x : ∀ i, X i) :
    TauCeti.SemilocallySimplyConnectedSpace (∀ i, X i) ↔
      (∀ i, TauCeti.SemilocallySimplyConnectedSpace (X i)) ∧
        {i : ι | Nontrivial (FundamentalGroup (X i) (x i))}.Finite := by
  refine ⟨fun _ ↦ TauCeti.semilocallySimplyConnectedSpace_pi_imp x, fun ⟨hX, hfin⟩ ↦ ?_⟩
  refine @TauCeti.SemilocallySimplyConnectedSpace.of_finite_nontrivial_fundamentalGroup ι X _ hX ?_
  refine hfin.subset fun i ⟨y, _⟩ ↦ ?_
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (x i) y).toEquiv.nontrivial

end Products

section BinaryProducts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A binary product `X × Y` is semilocally simply connected at `p` if and only if `X` is
semilocally simply connected at `p.1` and `Y` is semilocally simply connected at `p.2`. -/
@[simp, grind =]
theorem semilocallySimplyConnectedAt_prod_iff {p : X × Y} :
    SemilocallySimplyConnectedAt p ↔
      SemilocallySimplyConnectedAt p.1 ∧ SemilocallySimplyConnectedAt p.2 := by
  constructor
  · intro hp
    exact ⟨hp.of_leftInverse (Continuous.prodMk_left p.2) continuous_fst (fun x ↦ rfl),
      hp.of_leftInverse (Continuous.prodMk_right p.1) continuous_snd (fun y ↦ rfl)⟩
  · rintro ⟨hp1, hp2⟩
    obtain ⟨U, hU, hUloop⟩ := semilocallySimplyConnectedAt_def.mp hp1
    obtain ⟨V, hV, hVloop⟩ := semilocallySimplyConnectedAt_def.mp hp2
    refine semilocallySimplyConnectedAt_def.mpr ⟨U ×ˢ V, prod_mem_nhds hU hV, fun γ hγ ↦ ?_⟩
    obtain ⟨F₁⟩ := hUloop (γ.map continuous_fst)
      (range_subset_iff.mpr fun t ↦ (mem_prod.mp (hγ ⟨t, rfl⟩)).1)
    obtain ⟨F₂⟩ := hVloop (γ.map continuous_snd)
      (range_subset_iff.mpr fun t ↦ (mem_prod.mp (hγ ⟨t, rfl⟩)).2)
    have hprod : ((γ.map continuous_fst).prod (γ.map continuous_snd)).Homotopic
        ((Path.refl p.1).prod (Path.refl p.2)) :=
      ⟨Path.Homotopic.prodHomotopy F₁ F₂⟩
    have hleft : (γ.map continuous_fst).prod (γ.map continuous_snd) = γ := by
      ext t <;> rfl
    have hright : (Path.refl p.1).prod (Path.refl p.2) = Path.refl p := by
      ext t <;> rfl
    rwa [hleft, hright] at hprod

/-- A product of two nonempty spaces `X` and `Y` is semilocally simply connected if and only if
both `X` and `Y` are semilocally simply connected. -/
theorem TauCeti.semilocallySimplyConnectedSpace_prod_iff [Nonempty X] [Nonempty Y] :
    TauCeti.SemilocallySimplyConnectedSpace (X × Y) ↔
      TauCeti.SemilocallySimplyConnectedSpace X ∧ TauCeti.SemilocallySimplyConnectedSpace Y := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨⟨fun x ↦ (semilocallySimplyConnectedAt_prod_iff.mp
      (h.semilocallySimplyConnectedAt (x, y₀))).1⟩,
    ⟨fun y ↦ (semilocallySimplyConnectedAt_prod_iff.mp
      (h.semilocallySimplyConnectedAt (x₀, y))).2⟩⟩

end BinaryProducts

/-! ### Infinite Tori Failure and Countable Real Product Contrast -/

section InfiniteTorusWitnesses

/-- For any infinite index type `ι`, the infinite torus `ι → Circle` is not semilocally simply
connected at any point `z : ι → Circle`. -/
theorem not_semilocallySimplyConnectedAt_pi_circle {ι : Type*} [Infinite ι] (z : ι → Circle) :
    ¬ SemilocallySimplyConnectedAt z := by
  intro hz
  have hfin := (semilocallySimplyConnectedAt_pi_iff.mp hz).2
  have huniv : {i : ι | Nontrivial (FundamentalGroup Circle (z i))} = univ :=
    eq_univ_of_forall fun i ↦ Circle.nontrivial_fundamentalGroup (z i)
  rw [huniv] at hfin
  exact infinite_univ hfin

/-- For any infinite index type `ι`, the infinite torus `ι → Circle` is not a semilocally simply
connected space. -/
theorem TauCeti.not_semilocallySimplyConnectedSpace_pi_circle (ι : Type*) [Infinite ι] :
    ¬ TauCeti.SemilocallySimplyConnectedSpace (ι → Circle) := fun h ↦
  not_semilocallySimplyConnectedAt_pi_circle (Function.const ι (1 : Circle))
    (h.semilocallySimplyConnectedAt (Function.const ι (1 : Circle)))

/-- **Infinite-torus failure (`[Nontrivial]` negative witness).** For any infinite index type `ι`,
`ι → Circle` is nontrivial and compact, and every factor `Circle` is compact, connected, locally
path-connected, and strongly locally contractible, yet `ι → Circle` is not semilocally simply
connected at any point (and hence is not semilocally simply connected). -/
theorem TauCeti.infinite_torus_not_semilocallySimplyConnected (ι : Type*) [Infinite ι] :
    Nontrivial (ι → Circle) ∧
      CompactSpace Circle ∧
      ConnectedSpace Circle ∧
      LocallyPathConnectedSpace Circle ∧
      StronglyLocallyContractibleSpace Circle ∧
      CompactSpace (ι → Circle) ∧
      (∀ z : ι → Circle, ¬ SemilocallySimplyConnectedAt z) ∧
      ¬ TauCeti.SemilocallySimplyConnectedSpace (ι → Circle) := by
  have : Nontrivial Circle := ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    not_semilocallySimplyConnectedAt_pi_circle,
    TauCeti.not_semilocallySimplyConnectedSpace_pi_circle ι⟩

/-- Concrete countable negative `[Nontrivial]` witness: `ℕ → Circle` is nontrivial and compact, yet
fails to be semilocally simply connected at every point. -/
theorem TauCeti.nat_pi_circle_not_semilocallySimplyConnectedSpace :
    Nontrivial (ℕ → Circle) ∧
      CompactSpace (ℕ → Circle) ∧
      (∀ z : ℕ → Circle, ¬ SemilocallySimplyConnectedAt z) ∧
      ¬ TauCeti.SemilocallySimplyConnectedSpace (ℕ → Circle) := by
  obtain ⟨hnt, -, -, -, -, hcomp, hpt, hsp⟩ :=
    TauCeti.infinite_torus_not_semilocallySimplyConnected ℕ
  exact ⟨hnt, hcomp, hpt, hsp⟩

/-- Concrete countable positive `[Nontrivial]` contrast witness: `ℕ → ℝ` is nontrivial,
contractible, simply connected, and semilocally simply connected. -/
theorem TauCeti.nat_pi_real_semilocallySimplyConnectedSpace :
    Nontrivial (ℕ → ℝ) ∧
      ContractibleSpace (ℕ → ℝ) ∧
      SimplyConnectedSpace (ℕ → ℝ) ∧
      TauCeti.SemilocallySimplyConnectedSpace (ℕ → ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end InfiniteTorusWitnesses

end

end
