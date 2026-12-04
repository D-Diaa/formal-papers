module

public import PaperLib.Topology.Connected.Continuum

import Mathlib.Topology.Metrizable.Urysohn

/-!
# Light Maps and the Eilenberg–Whyburn Monotone-Light Factorization

This module develops light maps (continuous maps with totally disconnected point fibers), their
closure under composition and homeomorphisms, the connected-component fiber equivalence relation
`TopologicalSpace.MonotoneLightRel`, the quotient middle space
`TopologicalSpace.MonotoneLightMiddle`, and the Eilenberg–Whyburn monotone-light factorization
`v = lightFactor v ∘ monotoneFactor v` on compact Hausdorff and compact metrizable spaces (reusing
`TopologicalSpace.exists_isClopen_bipartition_of_connectedComponent_ne`,
`TopologicalSpace.isConnected_preimage_of_isMonotoneSurjection`, and
`TopologicalSpace.secondCountableTopology_of_isClosedMap_surjective` from
`PaperLib.Topology.Connected.Continuum`).

## Main declarations

- `IsLightMap`, `IsLightMap.of_injective`, `isLightMap_id`, `IsLightMap.comp`,
  `Homeomorph.isLightMap`, `Homeomorph.isLightMap_comp_iff`: light maps and their closure under
  composition and homeomorphisms.
- `MonotoneLightRel`, `monotoneLightSetoid`, `MonotoneLightMiddle`, `monotoneFactor`,
  `lightFactor`: the connected-component fiber relation, quotient middle space, monotone projection
  factor, and light factor.
- `preimage_monotoneFactor_singleton_mk`, `exists_preimage_monotoneFactor_eq_connectedComponentIn`,
  `isMonotoneSurjection_monotoneFactor`: exact connected-component fiber identity and monotonicity
  of `monotoneFactor`.
- `t2Space_monotoneLightMiddle`, `isClosedMap_monotoneFactor`, `isLightMap_lightFactor`,
  `secondCountableTopology_monotoneLightMiddle`, `metrizableSpace_monotoneLightMiddle`,
  `exists_monotone_light_factorization_compact_metrizable`: Hausdorffness, closedness, lightness,
  second-countability, metrizability, and bundled Eilenberg–Whyburn monotone-light factorization.

## Axioms

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

namespace TopologicalSpace

section LightMaps

open Set

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` between topological spaces is a *light map* if `f` is continuous and every
point fiber `f ⁻¹' {y}` is totally disconnected. -/
def IsLightMap (f : X → Y) : Prop :=
  Continuous f ∧ ∀ y : Y, IsTotallyDisconnected (f ⁻¹' {y})

/-- Definitional unfolding of `TopologicalSpace.IsLightMap`. -/
lemma isLightMap_def (f : X → Y) :
    IsLightMap f = (Continuous f ∧ ∀ y : Y, IsTotallyDisconnected (f ⁻¹' {y})) := rfl

/-- Characterization of `TopologicalSpace.IsLightMap` as continuity with totally disconnected
point fibers. -/
@[simp, grind =]
lemma isLightMap_iff {f : X → Y} :
    IsLightMap f ↔ Continuous f ∧ ∀ y : Y, IsTotallyDisconnected (f ⁻¹' {y}) := Iff.rfl

/-- Every light map `f : X → Y` is continuous. -/
lemma IsLightMap.continuous {f : X → Y} (hf : IsLightMap f) : Continuous f := hf.1

/-- Every point fiber `f ⁻¹' {y}` of a light map `f : X → Y` is totally disconnected. -/
lemma IsLightMap.isTotallyDisconnected_preimage {f : X → Y} (hf : IsLightMap f) (y : Y) :
    IsTotallyDisconnected (f ⁻¹' {y}) := hf.2 y

/-- Every continuous injective map is a light map because its point fibers are subsingletons. -/
theorem IsLightMap.of_injective {f : X → Y} (hc : Continuous f) (hinj : Function.Injective f) :
    IsLightMap f := by
  refine ⟨hc, fun y s hs _ a ha b hb ↦ hinj ?_⟩
  have hay : f a = y := hs ha
  have hby : f b = y := hs hb
  exact hay.trans hby.symm

/-- The identity map on any topological space is a light map. -/
theorem isLightMap_id : IsLightMap (id : X → X) :=
  IsLightMap.of_injective continuous_id Function.injective_id

/-- Composition of two light maps `f : X → Y` and `g : Y → Z` is a light map. -/
theorem IsLightMap.comp {f : X → Y} {g : Y → Z} (hg : IsLightMap g) (hf : IsLightMap f) :
    IsLightMap (g ∘ f) := by
  refine ⟨hg.continuous.comp hf.continuous, fun z C hC_sub hC_pre a ha b hb ↦ ?_⟩
  have himg_pre : IsPreconnected (f '' C) := hC_pre.image f hf.continuous.continuousOn
  have himg_sub : f '' C ⊆ g ⁻¹' {z} := by rintro _ ⟨x, hx, rfl⟩; exact hC_sub hx
  have hC_fib : C ⊆ f ⁻¹' {f a} := fun x hx ↦
    hg.isTotallyDisconnected_preimage z (f '' C) himg_sub himg_pre
      (mem_image_of_mem f hx) (mem_image_of_mem f ha)
  exact hf.isTotallyDisconnected_preimage (f a) C hC_fib hC_pre ha hb

/-- Every constant map on `ℝ` fails to be a light map. -/
theorem not_isLightMap_const_real (c : ℝ) : ¬ IsLightMap (fun _ : ℝ ↦ c) := by
  intro h
  exact zero_ne_one (h.isTotallyDisconnected_preimage c (Icc (0 : ℝ) 1) (fun _ _ ↦ rfl)
    isPreconnected_Icc (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one))

/-- Positive non-vacuity witness for `TopologicalSpace.IsLightMap` on `ℝ`. -/
theorem exists_nontrivial_isLightMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y), IsLightMap f :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, id, isLightMap_id⟩

/-- Negative non-tautology witness for `TopologicalSpace.IsLightMap` on `ℝ`. -/
theorem exists_nontrivial_not_isLightMap :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : Nontrivial X) (_ : Nontrivial Y) (f : X → Y), ¬ IsLightMap f :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, fun _ ↦ 0,
    not_isLightMap_const_real 0⟩

end LightMaps

section MonotoneLightQuotient

open Set Topology

variable {X Y : Type*} [TopologicalSpace X]

/-- The equivalence relation on `X` associated with a map `v : X → Y`, identifying points
`x₁, x₂ ∈ X` that lie in the same connected component of the fiber `v ⁻¹' {v x₁}`. -/
def MonotoneLightRel (v : X → Y) (x₁ x₂ : X) : Prop :=
  x₂ ∈ connectedComponentIn (v ⁻¹' {v x₁}) x₁

/-- Definitional unfolding of `TopologicalSpace.MonotoneLightRel`. -/
lemma monotoneLightRel_def (v : X → Y) (x₁ x₂ : X) :
    MonotoneLightRel v x₁ x₂ = (x₂ ∈ connectedComponentIn (v ⁻¹' {v x₁}) x₁) := rfl

/-- Characterization of `TopologicalSpace.MonotoneLightRel` via fiber connected components. -/
@[simp, grind =]
lemma monotoneLightRel_iff {v : X → Y} {x₁ x₂ : X} :
    MonotoneLightRel v x₁ x₂ ↔ x₂ ∈ connectedComponentIn (v ⁻¹' {v x₁}) x₁ := Iff.rfl

/-- Reflexivity of `TopologicalSpace.MonotoneLightRel`. -/
lemma monotoneLightRel_refl (v : X → Y) (x : X) : MonotoneLightRel v x x :=
  mem_connectedComponentIn rfl

/-- Points related by `MonotoneLightRel v` lie in the same point fiber of `v`. -/
lemma MonotoneLightRel.apply_eq {v : X → Y} {x₁ x₂ : X} (h : MonotoneLightRel v x₁ x₂) :
    v x₁ = v x₂ :=
  (connectedComponentIn_subset (v ⁻¹' {v x₁}) x₁ h).symm

/-- Points related by `MonotoneLightRel v` determine the same fiber connected component. -/
lemma MonotoneLightRel.connectedComponentIn_eq {v : X → Y} {x₁ x₂ : X}
    (h : MonotoneLightRel v x₁ x₂) :
    connectedComponentIn (v ⁻¹' {v x₁}) x₁ = connectedComponentIn (v ⁻¹' {v x₂}) x₂ := by
  rw [← h.apply_eq]
  exact _root_.connectedComponentIn_eq h

/-- Symmetry of `TopologicalSpace.MonotoneLightRel`. -/
lemma MonotoneLightRel.symm {v : X → Y} {x₁ x₂ : X} (h : MonotoneLightRel v x₁ x₂) :
    MonotoneLightRel v x₂ x₁ := by
  rw [monotoneLightRel_iff, ← h.connectedComponentIn_eq]
  exact mem_connectedComponentIn rfl

/-- Transitivity of `TopologicalSpace.MonotoneLightRel`. -/
lemma MonotoneLightRel.trans {v : X → Y} {x₁ x₂ x₃ : X}
    (h₁₂ : MonotoneLightRel v x₁ x₂) (h₂₃ : MonotoneLightRel v x₂ x₃) :
    MonotoneLightRel v x₁ x₃ := by
  rw [monotoneLightRel_iff, h₁₂.connectedComponentIn_eq]
  exact h₂₃

/-- Positive non-vacuity witness for `TopologicalSpace.MonotoneLightRel` on distinct points of `ℝ`.
-/
theorem exists_ne_and_monotoneLightRel :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (v : X → Y) (x₁ x₂ : X),
      x₁ ≠ x₂ ∧ MonotoneLightRel v x₁ x₂ :=
  ⟨ℝ, ℝ, inferInstance, fun _ ↦ 0, 0, 1, zero_ne_one,
    isPreconnected_Icc.subset_connectedComponentIn
      (left_mem_Icc.mpr zero_le_one) (fun _ _ ↦ rfl) (right_mem_Icc.mpr zero_le_one)⟩

/-- Negative non-tautology witness for `TopologicalSpace.MonotoneLightRel` on `ℝ`. -/
theorem exists_not_monotoneLightRel :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : Nontrivial X) (_ : Nontrivial Y)
      (v : X → Y) (x₁ x₂ : X), ¬ MonotoneLightRel v x₁ x₂ :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, id, 0, 1, fun h ↦ zero_ne_one h.apply_eq⟩

/-- The setoid on `X` identifying points in the same connected component of a point fiber of
`v : X → Y`. -/
def monotoneLightSetoid (v : X → Y) : Setoid X where
  r := MonotoneLightRel v
  iseqv := ⟨monotoneLightRel_refl v, MonotoneLightRel.symm, MonotoneLightRel.trans⟩

/-- Definitional unfolding of `TopologicalSpace.monotoneLightSetoid`. -/
lemma monotoneLightSetoid_def (v : X → Y) :
    monotoneLightSetoid v =
      ⟨MonotoneLightRel v, monotoneLightRel_refl v, MonotoneLightRel.symm,
        MonotoneLightRel.trans⟩ := rfl

/-- The equivalence relation of `monotoneLightSetoid v` is `MonotoneLightRel v`. -/
@[simp]
lemma monotoneLightSetoid_rel_iff {v : X → Y} {x₁ x₂ : X} :
    (monotoneLightSetoid v).r x₁ x₂ ↔ MonotoneLightRel v x₁ x₂ := Iff.rfl

/-- The quotient middle space `Z_v` in the Eilenberg–Whyburn monotone-light factorization of
`v : X → Y`. -/
def MonotoneLightMiddle (v : X → Y) : Type _ :=
  Quotient (monotoneLightSetoid v)

/-- Definitional unfolding of `TopologicalSpace.MonotoneLightMiddle`. -/
lemma MonotoneLightMiddle_def (v : X → Y) :
    MonotoneLightMiddle v = Quotient (monotoneLightSetoid v) := rfl

/-- Quotient topological space structure on `MonotoneLightMiddle v`. -/
instance instTopologicalSpaceMonotoneLightMiddle (v : X → Y) :
    TopologicalSpace (MonotoneLightMiddle v) :=
  instTopologicalSpaceQuotient

/-- The canonical monotone quotient projection `v₁ : X → MonotoneLightMiddle v`. -/
def monotoneFactor (v : X → Y) (x : X) : MonotoneLightMiddle v :=
  Quotient.mk (monotoneLightSetoid v) x

/-- Definitional unfolding of `TopologicalSpace.monotoneFactor`. -/
lemma monotoneFactor_def (v : X → Y) (x : X) :
    monotoneFactor v x = Quotient.mk (monotoneLightSetoid v) x := rfl

/-- The canonical light factor `v₂ : MonotoneLightMiddle v → Y` satisfying `v₂ ∘ v₁ = v`. -/
def lightFactor (v : X → Y) : MonotoneLightMiddle v → Y :=
  Quotient.lift v fun _ _ h ↦ h.apply_eq

/-- Definitional unfolding of `TopologicalSpace.lightFactor`. -/
lemma lightFactor_def (v : X → Y) :
    lightFactor v = Quotient.lift v (s := monotoneLightSetoid v) fun _ _ h ↦ h.apply_eq := rfl

/-- Pointwise factorization identity `lightFactor v (monotoneFactor v x) = v x`. -/
@[simp, grind =]
lemma lightFactor_monotoneFactor (v : X → Y) (x : X) :
    lightFactor v (monotoneFactor v x) = v x := rfl

/-- The factorization identity `lightFactor v ∘ monotoneFactor v = v`. -/
@[simp]
theorem lightFactor_comp_monotoneFactor (v : X → Y) :
    lightFactor v ∘ monotoneFactor v = v := rfl

/-- The monotone factor `monotoneFactor v` is surjective. -/
theorem surjective_monotoneFactor (v : X → Y) : Function.Surjective (monotoneFactor v) :=
  Quotient.mk_surjective

/-- The monotone factor `monotoneFactor v` is a topological quotient map. -/
theorem isQuotientMap_monotoneFactor (v : X → Y) : IsQuotientMap (monotoneFactor v) :=
  isQuotientMap_quot_mk

/-- The monotone factor `monotoneFactor v` is continuous. -/
theorem continuous_monotoneFactor (v : X → Y) : Continuous (monotoneFactor v) :=
  (isQuotientMap_monotoneFactor v).continuous

/-- Two points `x₁, x₂ ∈ X` have the same image under `monotoneFactor v` if and only if `x₂` lies
in the connected component of `x₁` in the fiber `v ⁻¹' {v x₁}`. -/
lemma monotoneFactor_eq_iff {v : X → Y} {x₁ x₂ : X} :
    monotoneFactor v x₁ = monotoneFactor v x₂ ↔
      x₂ ∈ connectedComponentIn (v ⁻¹' {v x₁}) x₁ :=
  Quotient.eq

/-- If `X` is compact, the middle space `MonotoneLightMiddle v` is compact. -/
instance instCompactSpaceMonotoneLightMiddle [CompactSpace X] (v : X → Y) :
    CompactSpace (MonotoneLightMiddle v) :=
  ⟨by
    rw [← range_eq_univ.mpr (surjective_monotoneFactor v)]
    exact isCompact_range (continuous_monotoneFactor v)⟩

/-- If `X` is nonempty, `MonotoneLightMiddle v` is nonempty. -/
instance instNonemptyMonotoneLightMiddle [Nonempty X] (v : X → Y) :
    Nonempty (MonotoneLightMiddle v) :=
  Nonempty.map (monotoneFactor v) inferInstance

/-- For every `x ∈ X`, the fiber of `monotoneFactor v` over `monotoneFactor v x` equals the
connected component of `x` in `v ⁻¹' {v x}`. -/
@[simp]
theorem preimage_monotoneFactor_singleton_mk (v : X → Y) (x : X) :
    monotoneFactor v ⁻¹' {monotoneFactor v x} = connectedComponentIn (v ⁻¹' {v x}) x := by
  ext x'
  simp only [mem_preimage, mem_singleton_iff]
  rw [eq_comm, monotoneFactor_eq_iff]

/-- Every point fiber of `monotoneFactor v` over `z` is the connected component of a point of
`v ⁻¹' {lightFactor v z}`. -/
theorem exists_preimage_monotoneFactor_eq_connectedComponentIn (v : X → Y)
    (z : MonotoneLightMiddle v) :
    ∃ x ∈ v ⁻¹' {lightFactor v z},
      monotoneFactor v ⁻¹' {z} = connectedComponentIn (v ⁻¹' {lightFactor v z}) x := by
  obtain ⟨x, rfl⟩ := surjective_monotoneFactor v z
  exact ⟨x, rfl, preimage_monotoneFactor_singleton_mk v x⟩

/-- Every point fiber of `monotoneFactor v` is connected. -/
theorem isConnected_preimage_monotoneFactor (v : X → Y) (z : MonotoneLightMiddle v) :
    IsConnected (monotoneFactor v ⁻¹' {z}) := by
  obtain ⟨x, rfl⟩ := surjective_monotoneFactor v z
  rw [preimage_monotoneFactor_singleton_mk]
  exact isConnected_connectedComponentIn_iff.mpr rfl

/-- The canonical projection `monotoneFactor v` is a monotone surjection. -/
theorem isMonotoneSurjection_monotoneFactor (v : X → Y) :
    IsMonotoneSurjection (monotoneFactor v) :=
  isMonotoneSurjection_iff.mpr
    ⟨continuous_monotoneFactor v, surjective_monotoneFactor v,
      isConnected_preimage_monotoneFactor v⟩

/-- If `v : X → Y` is surjective, `lightFactor v` is surjective. -/
theorem surjective_lightFactor {v : X → Y} (hsurj : Function.Surjective v) :
    Function.Surjective (lightFactor v) :=
  fun y ↦ let ⟨x, hx⟩ := hsurj y; ⟨monotoneFactor v x, hx⟩

end MonotoneLightQuotient

section EilenbergWhyburnFactorization

open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `v : X → Y` is continuous, `lightFactor v` is continuous. -/
theorem continuous_lightFactor {v : X → Y} (hv : Continuous v) : Continuous (lightFactor v) :=
  hv.quotient_lift fun _ _ (h : MonotoneLightRel v _ _) ↦ h.apply_eq

/-- Disjoint open saturated separation of distinct fibers of `monotoneFactor v` when `X` is compact
Hausdorff, `Y` is Hausdorff, and `v : X → Y` is continuous. -/
theorem exists_disjoint_isOpen_saturated_of_monotoneFactor_ne [CompactSpace X] [T2Space X]
    [T2Space Y] {v : X → Y} (hv : Continuous v) {x₁ x₂ : X}
    (hne : monotoneFactor v x₁ ≠ monotoneFactor v x₂) :
    ∃ W₁ W₂ : Set X, IsOpen W₁ ∧ IsOpen W₂ ∧ Disjoint W₁ W₂ ∧
      (∀ a b, MonotoneLightRel v a b → a ∈ W₁ → b ∈ W₁) ∧
      (∀ a b, MonotoneLightRel v a b → a ∈ W₂ → b ∈ W₂) ∧
      x₁ ∈ W₁ ∧ x₂ ∈ W₂ := by
  by_cases hv_eq : v x₁ = v x₂
  · let F : Set X := v ⁻¹' {v x₁}
    have hF_closed : IsClosed F := isClosed_singleton.preimage hv
    have : CompactSpace F := isCompact_iff_compactSpace.mp hF_closed.isCompact
    let p₁ : F := ⟨x₁, rfl⟩
    let p₂ : F := ⟨x₂, hv_eq.symm⟩
    have hx₁F : x₁ ∈ F := rfl
    have hcomp_ne : connectedComponent p₁ ≠ connectedComponent p₂ := fun heq ↦ hne <| by
      rw [monotoneFactor_eq_iff, connectedComponentIn_eq_image hx₁F]
      exact ⟨p₂, heq ▸ mem_connectedComponent, rfl⟩
    obtain ⟨A, B, hA, hB, hdisj, hcov, hp₁A, hp₂B⟩ :=
      exists_isClopen_bipartition_of_connectedComponent_ne hcomp_ne
    let A₀ : Set X := Subtype.val '' A
    let B₀ : Set X := Subtype.val '' B
    have hA₀_closed : IsClosed A₀ :=
      hF_closed.isClosedEmbedding_subtypeVal.isClosedMap A hA.isClosed
    have hB₀_closed : IsClosed B₀ :=
      hF_closed.isClosedEmbedding_subtypeVal.isClosedMap B hB.isClosed
    have hAB_cov : F ⊆ A₀ ∪ B₀ := fun x hx ↦ by
      have hxAB : (⟨x, hx⟩ : F) ∈ A ∪ B := hcov.symm ▸ mem_univ _
      exact hxAB.imp (fun hxA ↦ ⟨⟨x, hx⟩, hxA, rfl⟩) fun hxB ↦ ⟨⟨x, hx⟩, hxB, rfl⟩
    have hAB_disj : Disjoint A₀ B₀ := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨a, haA, rfl⟩ ⟨b, hbB, hba⟩
      exact disjoint_left.mp hdisj haA (Subtype.ext hba.symm ▸ hbB)
    obtain ⟨U, V, hU_open, hV_open, hAU, hBV, hUV_disj⟩ :=
      normal_separation hA₀_closed hB₀_closed hAB_disj
    have hF_UV : F ⊆ U ∪ V := hAB_cov.trans (union_subset_union hAU hBV)
    let K : Set X := (U ∪ V)ᶜ
    have hvK_closed : IsClosed (v '' K) :=
      ((hU_open.union hV_open).isClosed_compl.isCompact.image hv).isClosed
    have hvx₁_notMem : v x₁ ∉ v '' K := fun ⟨x, hxK, hvx⟩ ↦ hxK (hF_UV hvx)
    let O : Set Y := (v '' K)ᶜ
    have hO_open : IsOpen O := hvK_closed.isOpen_compl
    have hpreO_sub : v ⁻¹' O ⊆ U ∪ V := fun x hxO ↦
      by_contra fun hxUV ↦ hxO (mem_image_of_mem v hxUV)
    have hsat_aux : ∀ {S T : Set X}, IsOpen S → IsOpen T → Disjoint S T → v ⁻¹' O ⊆ S ∪ T →
        ∀ a b, MonotoneLightRel v a b → a ∈ v ⁻¹' O ∩ S → b ∈ v ⁻¹' O ∩ S := by
      intro S T hS hT hST hOST a b hab ⟨haO, haS⟩
      have hbO : b ∈ v ⁻¹' O := by rw [mem_preimage, ← hab.apply_eq]; exact haO
      have hsub_ST : connectedComponentIn (v ⁻¹' {v a}) a ⊆ S ∪ T :=
        ((connectedComponentIn_subset _ _).trans fun z hz ↦ by
          have hvz : v z = v a := hz; rw [mem_preimage, hvz]; exact haO).trans hOST
      have h_disj : connectedComponentIn (v ⁻¹' {v a}) a ∩ (S ∩ T) = ∅ := by
        rw [hST.inter_eq, inter_empty]
      rcases isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn
        S T hS hT hsub_ST h_disj with hsubS | hsubT
      · exact ⟨hbO, hsubS hab⟩
      · exact (disjoint_left.mp hST haS (hsubT (mem_connectedComponentIn rfl))).elim
    have hx₁O : x₁ ∈ v ⁻¹' O := hvx₁_notMem
    have hx₂O : x₂ ∈ v ⁻¹' O := by rw [mem_preimage, ← hv_eq]; exact hvx₁_notMem
    exact ⟨v ⁻¹' O ∩ U, v ⁻¹' O ∩ V, (hO_open.preimage hv).inter hU_open,
      (hO_open.preimage hv).inter hV_open, hUV_disj.mono inter_subset_right inter_subset_right,
      hsat_aux hU_open hV_open hUV_disj hpreO_sub,
      hsat_aux hV_open hU_open hUV_disj.symm (hpreO_sub.trans (union_comm U V).subset),
      ⟨hx₁O, hAU ⟨p₁, hp₁A mem_connectedComponent, rfl⟩⟩,
      ⟨hx₂O, hBV ⟨p₂, hp₂B mem_connectedComponent, rfl⟩⟩⟩
  · obtain ⟨O₁, O₂, hO₁, hO₂, hx₁O₁, hx₂O₂, hO_disj⟩ := t2_separation hv_eq
    refine ⟨v ⁻¹' O₁, v ⁻¹' O₂, hO₁.preimage hv, hO₂.preimage hv, hO_disj.preimage v,
      fun a b hab ha ↦ by rw [mem_preimage, ← hab.apply_eq]; exact ha,
      fun a b hab ha ↦ by rw [mem_preimage, ← hab.apply_eq]; exact ha, hx₁O₁, hx₂O₂⟩

/-- When `X` is compact Hausdorff, `Y` is Hausdorff, and `v : X → Y` is continuous, the middle
space `MonotoneLightMiddle v` is Hausdorff (`T2Space`). -/
theorem t2Space_monotoneLightMiddle [CompactSpace X] [T2Space X] [T2Space Y]
    {v : X → Y} (hv : Continuous v) : T2Space (MonotoneLightMiddle v) := by
  refine ⟨fun z₁ z₂ hne ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := surjective_monotoneFactor v z₁
  obtain ⟨x₂, rfl⟩ := surjective_monotoneFactor v z₂
  obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hdisj, hsat₁, hsat₂, hx₁, hx₂⟩ :=
    exists_disjoint_isOpen_saturated_of_monotoneFactor_ne hv hne
  have hopen_img : ∀ {W : Set X}, IsOpen W → (∀ a b, MonotoneLightRel v a b → a ∈ W → b ∈ W) →
      IsOpen (monotoneFactor v '' W) := fun {W} hWo hsat ↦ by
    rw [← (isQuotientMap_monotoneFactor v).isOpen_preimage]
    have hpre : monotoneFactor v ⁻¹' (monotoneFactor v '' W) = W :=
      Subset.antisymm (fun x ⟨x', hx', hxx'⟩ ↦ hsat x' x (monotoneFactor_eq_iff.mp hxx') hx')
        (subset_preimage_image _ _)
    rwa [hpre]
  have hdisj_img : Disjoint (monotoneFactor v '' W₁) (monotoneFactor v '' W₂) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact disjoint_left.mp hdisj ha (hsat₂ b a (monotoneFactor_eq_iff.mp hba) hb)
  exact ⟨monotoneFactor v '' W₁, monotoneFactor v '' W₂, hopen_img hW₁_open hsat₁,
    hopen_img hW₂_open hsat₂, mem_image_of_mem _ hx₁, mem_image_of_mem _ hx₂, hdisj_img⟩

/-- When `X` is compact Hausdorff, `Y` is Hausdorff, and `v : X → Y` is continuous,
`monotoneFactor v` is a closed map. -/
theorem isClosedMap_monotoneFactor [CompactSpace X] [T2Space X] [T2Space Y]
    {v : X → Y} (hv : Continuous v) : IsClosedMap (monotoneFactor v) := by
  have : T2Space (MonotoneLightMiddle v) := t2Space_monotoneLightMiddle hv
  exact (continuous_monotoneFactor v).isClosedMap

/-- When `X` is compact Hausdorff, `Y` is Hausdorff, and `v : X → Y` is continuous,
`lightFactor v : MonotoneLightMiddle v → Y` is a light map. -/
theorem isLightMap_lightFactor [CompactSpace X] [T2Space X] [T2Space Y]
    {v : X → Y} (hv : Continuous v) : IsLightMap (lightFactor v) := by
  have : T2Space (MonotoneLightMiddle v) := t2Space_monotoneLightMiddle hv
  refine ⟨continuous_lightFactor hv, fun y C hC_sub hC_pre z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hcl_sub : closure C ⊆ lightFactor v ⁻¹' {y} :=
    closure_minimal hC_sub (isClosed_singleton.preimage (continuous_lightFactor hv))
  have hcl_conn : IsConnected (closure C) := ⟨⟨z₁, subset_closure hz₁⟩, hC_pre.closure⟩
  have hpre_conn : IsConnected (monotoneFactor v ⁻¹' closure C) :=
    isConnected_preimage_of_isMonotoneSurjection (isMonotoneSurjection_monotoneFactor v)
      (isClosedMap_monotoneFactor hv) hcl_conn
  have hpre_fib : monotoneFactor v ⁻¹' closure C ⊆ v ⁻¹' {y} := fun x hx ↦ hcl_sub hx
  obtain ⟨x₁, rfl⟩ := surjective_monotoneFactor v z₁
  obtain ⟨x₂, rfl⟩ := surjective_monotoneFactor v z₂
  have hx₁_mem : x₁ ∈ monotoneFactor v ⁻¹' closure C := subset_closure hz₁
  have hx₂_mem : x₂ ∈ monotoneFactor v ⁻¹' closure C := subset_closure hz₂
  have hvx₁ : v x₁ = y := hpre_fib hx₁_mem
  rw [monotoneFactor_eq_iff, hvx₁]
  exact hpre_conn.isPreconnected.subset_connectedComponentIn hx₁_mem hpre_fib hx₂_mem

/-- When `X` is compact metrizable, `Y` is Hausdorff, and `v : X → Y` is continuous, the middle
space `MonotoneLightMiddle v` is second-countable. -/
theorem secondCountableTopology_monotoneLightMiddle [CompactSpace X] [MetrizableSpace X]
    [T2Space Y] {v : X → Y} (hv : Continuous v) :
    SecondCountableTopology (MonotoneLightMiddle v) := by
  let : MetricSpace X := metrizableSpaceMetric X
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : T2Space (MonotoneLightMiddle v) := t2Space_monotoneLightMiddle hv
  exact secondCountableTopology_of_isClosedMap_surjective (continuous_monotoneFactor v)
    (isClosedMap_monotoneFactor hv) (surjective_monotoneFactor v)
    fun z ↦ (isClosed_singleton.preimage (continuous_monotoneFactor v)).isCompact

/-- When `X` is compact metrizable, `Y` is Hausdorff, and `v : X → Y` is continuous, the middle
space `MonotoneLightMiddle v` is metrizable (`MetrizableSpace`). -/
theorem metrizableSpace_monotoneLightMiddle [CompactSpace X] [MetrizableSpace X] [T2Space Y]
    {v : X → Y} (hv : Continuous v) : MetrizableSpace (MonotoneLightMiddle v) := by
  let : MetricSpace X := metrizableSpaceMetric X
  have : T2Space (MonotoneLightMiddle v) := t2Space_monotoneLightMiddle hv
  have : SecondCountableTopology (MonotoneLightMiddle v) :=
    secondCountableTopology_monotoneLightMiddle hv
  exact metrizableSpace_of_t3_secondCountable (MonotoneLightMiddle v)

end EilenbergWhyburnFactorization

section BundledMonotoneLightFactorization

open Set

/-- **Eilenberg–Whyburn Monotone-Light Factorization Theorem**: for every continuous surjection
`v : X → Y` from a compact metrizable space `X` onto a Hausdorff space `Y`, there exist a compact
metrizable space `Z`, a closed monotone surjection `v₁ : X → Z`, and a surjective light map
`v₂ : Z → Y` such that `v₂ ∘ v₁ = v` and every fiber `v₁ ⁻¹' {z}` is an exact connected component
of `v ⁻¹' {v₂ z}`. -/
theorem exists_monotone_light_factorization_compact_metrizable.{uX, uY}
    {X : Type uX} {Y : Type uY}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [MetrizableSpace X] [T2Space Y]
    {v : X → Y} (hv_cont : Continuous v) (hv_surj : Function.Surjective v) :
    ∃ (Z : Type uX) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : MetrizableSpace Z)
      (v₁ : X → Z) (v₂ : Z → Y),
      IsClosedMonotoneSurjection v₁ ∧ IsLightMap v₂ ∧ Function.Surjective v₂ ∧
        v₂ ∘ v₁ = v ∧
        ∀ z : Z, ∃ x ∈ v ⁻¹' {v₂ z},
          v₁ ⁻¹' {z} = connectedComponentIn (v ⁻¹' {v₂ z}) x := by
  let : MetricSpace X := metrizableSpaceMetric X
  exact ⟨MonotoneLightMiddle v, inferInstance, inferInstance,
    metrizableSpace_monotoneLightMiddle hv_cont, monotoneFactor v, lightFactor v,
    isClosedMonotoneSurjection_iff.mpr
      ⟨isMonotoneSurjection_monotoneFactor v, isClosedMap_monotoneFactor hv_cont⟩,
    isLightMap_lightFactor hv_cont, surjective_lightFactor hv_surj,
    lightFactor_comp_monotoneFactor v, exists_preimage_monotoneFactor_eq_connectedComponentIn v⟩

end BundledMonotoneLightFactorization

end TopologicalSpace

namespace Homeomorph

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- Every homeomorphism `e : X ≃ₜ Y` is a light map. -/
theorem isLightMap (e : X ≃ₜ Y) : TopologicalSpace.IsLightMap e :=
  TopologicalSpace.IsLightMap.of_injective e.continuous e.injective

/-- Invariance of `TopologicalSpace.IsLightMap` under pre- and post-composition with
homeomorphisms. -/
theorem isLightMap_comp_iff {f : X → Y} (e₁ : Z ≃ₜ X) (e₂ : Y ≃ₜ W) :
    TopologicalSpace.IsLightMap (e₂ ∘ f ∘ e₁) ↔ TopologicalSpace.IsLightMap f := by
  refine ⟨fun h ↦ ?_, fun h ↦ e₂.isLightMap.comp (h.comp e₁.isLightMap)⟩
  convert e₂.symm.isLightMap.comp (h.comp e₁.symm.isLightMap) using 1
  ext x; simp

end Homeomorph
