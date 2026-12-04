module

public import PaperLib.Topology.BooleanSpace.RegularExtension

/-!
# Direct-Sum Gluing, Branch Spaces, and Existence of Trim Partitions

Existence theory for trim poset-indexed partitions of Boolean spaces, following Pierce (1972),
Hanf (1974), Hansoul (1985), and Apps (2023): homeomorphism transport and direct-sum / open-cover
gluing of trim partitions, the compact Boolean tree-branch space of a rooted partially ordered
system, and existence of second-countable Boolean spaces realizing prescribed extended PO systems.

## Main declarations

Inside `TopologicalSpace` and `TopologicalSpace.PosetPartition`:
- `CompactOpens.mapHomeomorph`, `CompactOpens.sigmaMk`, `openCoverHomeomorph`,
  `PosetPartition.mapHomeomorph`, `PosetPartition.sigma`, `PosetPartition.openCover`: transport
  and direct-sum / pairwise-disjoint open-cover gluing of trim partitions.
- `PosetPartition.BranchSpace`, `PosetPartition.branchPartition`,
  `PosetPartition.branchPartition_isTrim`, `PosetPartition.branchPartition_isTrimSet_top`,
  `PosetPartition.branchPartition_ncard_part_root_of_mem_irreflexiveSet`: compact Boolean
  tree-branch space of a rooted PO system `(Q, r)` and its canonical `r`-trim `Q`-partition.
- `PosetPartition.exists_trim_partition_of_extended`,
  `PosetPartition.exists_bounded_trim_partition`, `PosetPartition.exists_compact_trim_partition`,
  `PosetPartition.exists_unbounded_trim_partition`, `PosetPartition.exists_trim_partition`,
  `PosetPartition.exists_bounded_and_unbounded_trim_partitions_same_invariants`: existence of
  second-countable Boolean spaces with prescribed trim `(P, L, f)`-partitions and a concrete
  bounded/unbounded realization witness.
-/

public section

universe u v w

namespace TopologicalSpace

open PaperLib (IsBooleanSpace)
open scoped PaperLib

section TransportAndSigmaHelpers

/-- Pushforward of a compact-open subset along a homeomorphism. -/
def CompactOpens.mapHomeomorph {W : Type u} {Z : Type v}
    [TopologicalSpace W] [TopologicalSpace Z] (e : W ≃ₜ Z) (A : CompactOpens W) :
    CompactOpens Z :=
  ⟨⟨e '' (A : Set W), A.isCompact.image e.continuous⟩, e.isOpenMap _ A.isOpen⟩

/-- Carrier coercion of `CompactOpens.mapHomeomorph`. -/
@[simp, grind =]
theorem CompactOpens.coe_mapHomeomorph {W : Type u} {Z : Type v}
    [TopologicalSpace W] [TopologicalSpace Z] (e : W ≃ₜ Z) (A : CompactOpens W) :
    (CompactOpens.mapHomeomorph e A : Set Z) = e '' (A : Set W) := by rfl

/-- Inclusion of a compact-open subset of the `i`-th summand into `CompactOpens (Σ j, W j)`. -/
def CompactOpens.sigmaMk {ι : Type w} {W : ι → Type u} [∀ i, TopologicalSpace (W i)]
    (i : ι) (K : CompactOpens (W i)) : CompactOpens (Σ j, W j) :=
  ⟨⟨Sigma.mk i '' (K : Set (W i)), K.isCompact.image continuous_sigmaMk⟩,
    Topology.IsOpenEmbedding.sigmaMk.isOpenMap _ K.isOpen⟩

/-- Carrier coercion of `CompactOpens.sigmaMk`. -/
@[simp, grind =]
theorem CompactOpens.coe_sigmaMk {ι : Type w} {W : ι → Type u} [∀ i, TopologicalSpace (W i)]
    (i : ι) (K : CompactOpens (W i)) :
    (CompactOpens.sigmaMk i K : Set (Σ j, W j)) = Sigma.mk i '' (K : Set (W i)) := by rfl

/-- Canonical homeomorphism `(Σ i, ↥(C i)) ≃ₜ W` induced by a pairwise-disjoint open cover `C`. -/
noncomputable def openCoverHomeomorph {W : Type u} [TopologicalSpace W] {ι : Type v}
    (C : ι → Set W) (hopen : ∀ i : ι, IsOpen (C i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hcov : (⋃ i : ι, C i) = Set.univ) : (Σ i : ι, ↥(C i)) ≃ₜ W :=
  let f : (Σ i : ι, ↥(C i)) → W := fun x ↦ (x.2 : W)
  have hf_bij : Function.Bijective f :=
    ⟨fun ⟨i, x⟩ ⟨j, y⟩ hxy ↦ by
      have hval : (x : W) = (y : W) := hxy
      have hij : i = j := by
        by_contra hne; exact Set.disjoint_left.mp (hdisj hne) x.2 (hval ▸ y.2)
      subst hij; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval)),
     fun w ↦ let ⟨i, hwi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ w); ⟨⟨i, ⟨w, hwi⟩⟩, rfl⟩⟩
  let e := Equiv.ofBijective f hf_bij
  { toEquiv := e
    continuous_toFun := continuous_sigma fun _ ↦ continuous_subtype_val
    continuous_invFun := continuous_def.mpr fun U hU ↦ by
      let mkC (i : ι) : ↥(C i) → Σ j : ι, ↥(C j) := @Sigma.mk ι (fun j ↦ ↥(C j)) i
      have heq : e.symm ⁻¹' U = ⋃ i : ι, Subtype.val '' (mkC i ⁻¹' U) := Set.ext fun w ↦ by
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
        refine ⟨fun hw ↦ ?_, fun ⟨i, x, hxU, hxw⟩ ↦ ?_⟩
        · rcases hr : e.symm w with ⟨i, x⟩
          have hw_eq := congrArg e hr; rw [e.apply_symm_apply] at hw_eq
          exact ⟨i, x, by dsimp [mkC]; rw [← hr]; exact hw, hw_eq.symm⟩
        · have hEq : e ⟨i, x⟩ = w := hxw
          rw [← hEq, e.symm_apply_apply]; exact hxU
      change IsOpen (e.symm ⁻¹' U); rw [heq]
      exact isOpen_iUnion fun i ↦ (hopen i).isOpenMap_subtype_val _ (isOpen_sigma_iff.mp hU i) }

/-- Evaluation of `openCoverHomeomorph` on a summand element. -/
@[simp, grind =]
theorem openCoverHomeomorph_apply {W : Type u} [TopologicalSpace W] {ι : Type v}
    (C : ι → Set W) (hopen : ∀ i : ι, IsOpen (C i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hcov : (⋃ i : ι, C i) = Set.univ) (x : Σ i : ι, ↥(C i)) :
    openCoverHomeomorph C hopen hdisj hcov x = (x.2 : W) := by rfl

end TransportAndSigmaHelpers

namespace PosetPartition

section DirectSumGluing

variable {W : Type u} {P : Type v} [TopologicalSpace W] [Order.PosetOrder P]

private lemma mem_derivedSet_iff_forall_open {X : Type*} [TopologicalSpace X] {S : Set X}
    {x : X} : x ∈ derivedSet S ↔ ∀ U : Set X, IsOpen U → x ∈ U → ∃ y ∈ U ∩ S, y ≠ x := by
  rw [mem_derivedSet, accPt_iff_nhds]
  exact ⟨fun h U hU hx ↦ h U (hU.mem_nhds hx), fun h U hU ↦
    let ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    let ⟨y, ⟨hyV, hyS⟩, hne⟩ := h V hVo hxV; ⟨y, ⟨hVU hyV, hyS⟩, hne⟩⟩

private lemma image_homeomorph_derivedSet {Z : Type w} [TopologicalSpace Z]
    (e : W ≃ₜ Z) (S : Set W) : derivedSet (e '' S) = e '' derivedSet S := by
  ext z; rw [mem_derivedSet_iff_forall_open]
  refine ⟨fun hz ↦ ⟨e.symm z, mem_derivedSet_iff_forall_open.mpr fun U hU hxU ↦ ?_,
    e.apply_symm_apply z⟩, fun ⟨x, hx, hxz⟩ U hU hxU ↦ ?_⟩
  · obtain ⟨_, ⟨⟨u, huU, hEq⟩, w, hwS, rfl⟩, hne⟩ :=
      hz (e '' U) (e.isOpenMap U hU) ⟨e.symm z, hxU, e.apply_symm_apply z⟩
    exact ⟨w, ⟨e.injective hEq ▸ huU, hwS⟩, fun hweq ↦ hne (by simp [hweq])⟩
  · subst hxz; obtain ⟨y, ⟨hyU, hyS⟩, hne⟩ :=
      mem_derivedSet_iff_forall_open.mp hx (e ⁻¹' U) (hU.preimage e.continuous) hxU
    exact ⟨e y, ⟨hyU, y, hyS, rfl⟩, e.injective.ne hne⟩

/-- Pushforward of a `P`-partition along a homeomorphism `e : W ≃ₜ Z`. -/
def mapHomeomorph {Z : Type w} [TopologicalSpace Z]
    (X : PosetPartition W P) (e : W ≃ₜ Z) : PosetPartition Z P where
  part p := e '' X.part p
  nonempty' p := (X.nonempty' p).image e
  pairwiseDisjoint' _ _ hne :=
    Set.disjoint_image_of_injective e.injective (X.pairwiseDisjoint' hne)
  derivedSet_inter_support' p := by
    rw [image_homeomorph_derivedSet, ← Set.image_iUnion,
      ← Set.image_inter e.injective, X.derivedSet_inter_support']
    ext z; simp only [Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, ⟨q, hqp, hwq⟩, hwz⟩ ↦ ⟨q, hqp, w, hwq, hwz⟩,
      fun ⟨q, hqp, w, hwq, hwz⟩ ↦ ⟨w, ⟨q, hqp, hwq⟩, hwz⟩⟩

/-- Part projection of `PosetPartition.mapHomeomorph`. -/
@[simp, grind =]
theorem mapHomeomorph_part {Z : Type w} [TopologicalSpace Z]
    (X : PosetPartition W P) (e : W ≃ₜ Z) (p : P) :
    (X.mapHomeomorph e).part p = e '' X.part p := by rfl

/-- `e` is a `P`-homeomorphism from `X` onto `X.mapHomeomorph e`. -/
theorem isPosetHomeomorph_mapHomeomorph {Z : Type w} [TopologicalSpace Z]
    (X : PosetPartition W P) (e : W ≃ₜ Z) :
    X.IsPosetHomeomorph (X.mapHomeomorph e) e := isPosetHomeomorph_iff.mpr fun _ ↦ rfl

/-- Trim-set equivalence along a homeomorphism. -/
theorem mapHomeomorph_isTrimSet_iff {Z : Type w} [TopologicalSpace Z]
    (X : PosetPartition W P) (e : W ≃ₜ Z) (p : P) (A : CompactOpens Z) :
    (X.mapHomeomorph e).IsTrimSet p A ↔ X.IsTrimSet p (CompactOpens.mapHomeomorph e.symm A) := by
  have htype : (X.mapHomeomorph e).type (A : Set Z) =
      X.type (CompactOpens.mapHomeomorph e.symm A : Set W) := Set.ext fun q ↦ by
    simp only [mem_type, mapHomeomorph_part, CompactOpens.coe_mapHomeomorph]
    exact ⟨fun ⟨_, hzA, w, hw, hwz⟩ ↦ ⟨w, ⟨e w, hwz ▸ hzA, e.symm_apply_apply w⟩, hw⟩,
      fun ⟨_, ⟨z, hzA, rfl⟩, hw⟩ ↦ ⟨z, hzA, e.symm z, hw, e.apply_symm_apply z⟩⟩
  rw [isTrimSet_iff, isTrimSet_iff, htype]
  refine and_congr_right fun _ ↦ imp_congr_right fun _ ↦
    ⟨fun hsub w₁ hw₁ w₂ hw₂ ↦ ?_, fun hsub z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · have hw₁' : w₁ ∈ (CompactOpens.mapHomeomorph e.symm A : Set W) := hw₁.1
    have hw₂' : w₂ ∈ (CompactOpens.mapHomeomorph e.symm A : Set W) := hw₂.1
    rw [CompactOpens.coe_mapHomeomorph, Set.mem_image] at hw₁' hw₂'
    rcases hw₁' with ⟨z₁, hz₁, rfl⟩; rcases hw₂' with ⟨z₂, hz₂, rfl⟩
    exact congrArg e.symm (hsub ⟨hz₁, e.symm z₁, hw₁.2, e.apply_symm_apply z₁⟩
      ⟨hz₂, e.symm z₂, hw₂.2, e.apply_symm_apply z₂⟩)
  · have hz₁' := hz₁.2; have hz₂' := hz₂.2
    rw [mapHomeomorph_part, Set.mem_image] at hz₁' hz₂'
    rcases hz₁' with ⟨w₁, hw₁p, rfl⟩; rcases hz₂' with ⟨w₂, hw₂p, rfl⟩
    have h₁ : w₁ ∈ (CompactOpens.mapHomeomorph e.symm A : Set W) := by
      rw [CompactOpens.coe_mapHomeomorph]; exact ⟨e w₁, hz₁.1, e.symm_apply_apply w₁⟩
    have h₂ : w₂ ∈ (CompactOpens.mapHomeomorph e.symm A : Set W) := by
      rw [CompactOpens.coe_mapHomeomorph]; exact ⟨e w₂, hz₂.1, e.symm_apply_apply w₂⟩
    exact congrArg e (hsub ⟨h₁, hw₁p⟩ ⟨h₂, hw₂p⟩)

/-- Trimness is preserved under `mapHomeomorph`. -/
theorem IsTrim.mapHomeomorph {Z : Type w} [TopologicalSpace Z]
    {X : PosetPartition W P} (hX : X.IsTrim) (e : W ≃ₜ Z) : (X.mapHomeomorph e).IsTrim := by
  obtain ⟨hbas, hfull, hclean⟩ := isTrim_iff.mp hX
  refine isTrim_iff.mpr ⟨hasTrimBasis_iff.mpr fun z U hU hzU ↦ ?_,
    isFull_iff.mpr fun p _ z hz ↦ ?_, allClean_iff.mpr fun z hz ↦ ?_⟩
  · obtain ⟨p, A, hwA, hAU, hAt⟩ := hasTrimBasis_iff.mp hbas (e.symm z) (e ⁻¹' U)
      (hU.preimage e.continuous) (by simpa using hzU)
    have hzA : z ∈ (CompactOpens.mapHomeomorph e A : Set Z) := by
      rw [CompactOpens.coe_mapHomeomorph]; exact ⟨e.symm z, hwA, e.apply_symm_apply z⟩
    have hAU' : (CompactOpens.mapHomeomorph e A : Set Z) ⊆ U := fun _ h ↦ by
      rw [CompactOpens.coe_mapHomeomorph] at h
      obtain ⟨w, hw, rfl⟩ := h; exact hAU hw
    refine ⟨p, CompactOpens.mapHomeomorph e A, hzA, hAU', ?_⟩
    rw [mapHomeomorph_isTrimSet_iff]; convert hAt; ext w; simp
  · refine ⟨e.symm z, isFull_iff.mp hfull p (hX.trimIndex_eq_univ ▸ trivial) (e.symm z)
      fun V hV hwV ↦ ?_, e.apply_symm_apply z⟩
    obtain ⟨B, hzB, hBV, hBt⟩ := hz (e '' V) (e.isOpenMap V hV)
      ⟨e.symm z, hwV, e.apply_symm_apply z⟩
    have hwB : e.symm z ∈ (CompactOpens.mapHomeomorph e.symm B : Set W) := by
      rw [CompactOpens.coe_mapHomeomorph]; exact ⟨z, hzB, rfl⟩
    have hBV' : (CompactOpens.mapHomeomorph e.symm B : Set W) ⊆ V := fun _ h ↦ by
      rw [CompactOpens.coe_mapHomeomorph] at h
      obtain ⟨y, hyB, rfl⟩ := h; obtain ⟨v, hvV, hvy⟩ := hBV hyB; rwa [← hvy, e.symm_apply_apply]
    exact ⟨CompactOpens.mapHomeomorph e.symm B, hwB, hBV',
      (mapHomeomorph_isTrimSet_iff X e p B).mp hBt⟩
  · obtain ⟨p, w, hwp, rfl⟩ := mem_support.mp hz
    have hw_clean := allClean_iff.mp hclean w (X.part_subset_support p hwp)
    obtain ⟨A, hwA, hAt⟩ := mem_trimTypeSet.mp ((X.isClean_iff_of_mem_part hwp).mp hw_clean)
    have heA : e w ∈ (CompactOpens.mapHomeomorph e A : Set Z) := by
      rw [CompactOpens.coe_mapHomeomorph]; exact ⟨w, hwA, rfl⟩
    refine isClean_iff.mpr ⟨p, ⟨w, hwp, rfl⟩, mem_trimTypeSet.mpr
      ⟨CompactOpens.mapHomeomorph e A, heA, ?_⟩⟩
    rw [mapHomeomorph_isTrimSet_iff]; convert hAt; ext y; simp

/-- Compactness of part-union closures is preserved under `mapHomeomorph`. -/
theorem mapHomeomorph_isCompact_closure_partUnion_iff {Z : Type w} [TopologicalSpace Z]
    (X : PosetPartition W P) (e : W ≃ₜ Z) (N : Set P) :
    IsCompact (closure ((X.mapHomeomorph e).partUnion N)) ↔
      IsCompact (closure (X.partUnion N)) := by
  have hpart : (X.mapHomeomorph e).partUnion N = e '' X.partUnion N := Set.ext fun z ↦ by
    simp only [mem_partUnion, mapHomeomorph_part, Set.mem_image]
    exact ⟨fun ⟨p, hp, w, hw, hwz⟩ ↦ ⟨w, ⟨p, hp, hw⟩, hwz⟩,
      fun ⟨w, ⟨p, hp, hw⟩, hwz⟩ ↦ ⟨p, hp, w, hw, hwz⟩⟩
  rw [hpart, ← e.image_closure]
  exact ⟨fun h ↦ by simpa using h.image e.symm.continuous, fun h ↦ h.image e.continuous⟩

/-- Compactness of single-part closures is preserved under `mapHomeomorph`. -/
theorem mapHomeomorph_isCompact_closure_part_iff {Z : Type w} [TopologicalSpace Z]
    (X : PosetPartition W P) (e : W ≃ₜ Z) (p : P) :
    IsCompact (closure ((X.mapHomeomorph e).part p)) ↔ IsCompact (closure (X.part p)) := by
  simpa [partUnion_singleton] using mapHomeomorph_isCompact_closure_partUnion_iff X e {p}

/-- Part cardinalities `Set.ncard` are preserved under `mapHomeomorph`. -/
theorem mapHomeomorph_ncard_part {Z : Type w} [TopologicalSpace Z]
    (X : PosetPartition W P) (e : W ≃ₜ Z) (p : P) :
    ((X.mapHomeomorph e).part p).ncard = (X.part p).ncard :=
  Set.ncard_image_of_injective _ e.injective

private lemma sigma_mem_derivedSet_iff {ι : Type w} {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] {S : Set (Σ j, Y j)} {i : ι} {y : Y i} :
    (⟨i, y⟩ : Σ j, Y j) ∈ derivedSet S ↔ y ∈ derivedSet (Sigma.mk i ⁻¹' S) := by
  rw [mem_derivedSet_iff_forall_open, mem_derivedSet_iff_forall_open]
  refine ⟨fun h V hV hyV ↦ ?_, fun h U hU hyU ↦ ?_⟩
  · obtain ⟨⟨_, _⟩, ⟨⟨w, hwV, hEq⟩, hy'S⟩, hne⟩ :=
      h (Sigma.mk i '' V) (Topology.IsOpenEmbedding.sigmaMk.isOpenMap _ hV) ⟨y, hyV, rfl⟩
    cases hEq; exact ⟨w, ⟨hwV, hy'S⟩, fun hwy ↦ hne (congrArg (Sigma.mk i) hwy)⟩
  · obtain ⟨y', ⟨hy'U, hy'S⟩, hne⟩ := h (Sigma.mk i ⁻¹' U) (isOpen_sigma_iff.mp hU i) hyU
    exact ⟨⟨i, y'⟩, ⟨hy'U, hy'S⟩, fun hEq ↦ hne (sigma_mk_injective hEq)⟩

private lemma sigma_mem_closure_iff {ι : Type w} {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] {S : Set (Σ j, Y j)} {i : ι} {y : Y i} :
    (⟨i, y⟩ : Σ j, Y j) ∈ closure S ↔ y ∈ closure (Sigma.mk i ⁻¹' S) := by
  rw [mem_closure_iff, mem_closure_iff]
  refine ⟨fun h V hV hyV ↦ ?_, fun h U hU hyU ↦ ?_⟩
  · obtain ⟨⟨_, _⟩, ⟨w, hwV, hEq⟩, hy'S⟩ :=
      h (Sigma.mk i '' V) (Topology.IsOpenEmbedding.sigmaMk.isOpenMap _ hV) ⟨y, hyV, rfl⟩
    cases hEq; exact ⟨w, hwV, hy'S⟩
  · obtain ⟨y', hy'U, hy'S⟩ := h (Sigma.mk i ⁻¹' U) (isOpen_sigma_iff.mp hU i) hyU
    exact ⟨⟨i, y'⟩, hy'U, hy'S⟩

private lemma isCompact_sigma_iff {ι : Type w} {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] {K : Set (Σ j, Y j)} :
    IsCompact K ↔ (∀ i : ι, IsCompact (Sigma.mk i ⁻¹' K)) ∧
      {i : ι | (Sigma.mk i ⁻¹' K).Nonempty}.Finite := by
  refine ⟨fun hK ↦ ⟨fun i ↦ Topology.IsClosedEmbedding.sigmaMk.isCompact_preimage hK, ?_⟩,
    fun ⟨hKi, hfin⟩ ↦ ?_⟩
  · obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover hK (fun i : ι ↦ Set.range (Sigma.mk i))
      (fun _ ↦ Topology.IsOpenEmbedding.sigmaMk.isOpen_range)
      fun ⟨i, y⟩ _ ↦ Set.mem_iUnion.mpr ⟨i, y, rfl⟩
    refine t.finite_toSet.subset fun i ⟨y, hyK⟩ ↦ ?_
    obtain ⟨j, hj, _, hEq⟩ := Set.mem_iUnion₂.mp (ht hyK)
    have hij : j = i := congrArg Sigma.fst hEq; exact hij ▸ hj
  · have hEq : K = ⋃ i ∈ hfin.toFinset, Sigma.mk i '' (Sigma.mk i ⁻¹' K) := Set.ext fun ⟨i, y⟩ ↦ by
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_image]
      exact ⟨fun h ↦ ⟨i, ⟨y, h⟩, y, h, rfl⟩, fun ⟨_, _, _, hw, hEq⟩ ↦ by cases hEq; exact hw⟩
    rw [hEq]; exact hfin.toFinset.isCompact_biUnion fun i _ ↦ (hKi i).image continuous_sigmaMk

/-- Direct-sum gluing of a family of `↥(Q i)`-partitions `Z i` over upper sets `Q i ⊆ P` covering
`P` into a single `P`-partition on `Σ i, Y i`. -/
def sigma {ι : Type w} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]
    (Q : ι → Set P) (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) (Z : ∀ i : ι, PosetPartition (Y i) ↥(Q i)) :
    PosetPartition (Σ i, Y i) P where
  part p := {x | ∃ hp : p ∈ Q x.1, x.2 ∈ (Z x.1).part ⟨p, hp⟩}
  nonempty' p :=
    let ⟨i, hp⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ p)
    let ⟨y, hy⟩ := (Z i).nonempty' ⟨p, hp⟩; ⟨⟨i, y⟩, hp, hy⟩
  pairwiseDisjoint' _ _ hne := Set.disjoint_left.mpr fun _ ⟨_, hyp⟩ ⟨_, hyq⟩ ↦
    hne (congrArg Subtype.val ((Z _).eq_of_mem_part hyp hyq))
  derivedSet_inter_support' p := by
    ext ⟨i, y⟩; rw [Set.mem_inter_iff, sigma_mem_derivedSet_iff]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    by_cases hp : p ∈ Q i
    · have hpre : Sigma.mk i ⁻¹' {x : Σ j, Y j | ∃ h : p ∈ Q x.1, x.2 ∈ (Z x.1).part ⟨p, h⟩} =
          (Z i).part ⟨p, hp⟩ := Set.ext fun _ ↦ ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hp, hw⟩⟩
      have hsup : (∃ (q : P) (hq : q ∈ Q i), y ∈ (Z i).part ⟨q, hq⟩) ↔
          y ∈ ⋃ q' : ↥(Q i), (Z i).part q' := by simp only [Set.mem_iUnion, Subtype.exists]
      rw [hpre, hsup, ← Set.mem_inter_iff, (Z i).derivedSet_inter_support']
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨q, hq, hlt, hyq⟩ ↦ ⟨q, hlt, hq, hyq⟩,
        fun ⟨q, hlt, hq, hyq⟩ ↦ ⟨q, hq, hlt, hyq⟩⟩
    · refine ⟨fun ⟨hder, _⟩ ↦ ?_, fun ⟨q, hqp, hq, _⟩ ↦
        False.elim (hp (hupper i (Order.PosetOrder.le_of_lt hqp) hq))⟩
      obtain ⟨_, ⟨_, hwp⟩, _⟩ :=
        mem_derivedSet_iff_forall_open.mp hder Set.univ isOpen_univ trivial
      exact False.elim (hp hwp.1)

/-- Definitional unfolding of `(sigma Q hupper hcover Z).part`. -/
theorem sigma_part_def {ι : Type w} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]
    (Q : ι → Set P) (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) (Z : ∀ i : ι, PosetPartition (Y i) ↥(Q i)) (p : P) :
    (sigma Q hupper hcover Z).part p =
      {x : Σ i, Y i | ∃ hp : p ∈ Q x.1, x.2 ∈ (Z x.1).part ⟨p, hp⟩} := by rfl

/-- Membership in `(sigma Q hupper hcover Z).part p`. -/
@[simp, grind =]
theorem mem_sigma_part {ι : Type w} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]
    {Q : ι → Set P} {hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i)}
    {hcover : (⋃ i : ι, Q i) = Set.univ} {Z : ∀ i : ι, PosetPartition (Y i) ↥(Q i)}
    {p : P} {x : Σ i, Y i} :
    x ∈ (sigma Q hupper hcover Z).part p ↔ ∃ hp : p ∈ Q x.1, x.2 ∈ (Z x.1).part ⟨p, hp⟩ := by
  exact Iff.rfl

/-- `CompactOpens.sigmaMk i K` is `p`-trim for `sigma ...` iff `K` is `⟨p, hp⟩`-trim for `Z i`. -/
theorem sigma_isTrimSet_sigmaMk_iff {ι : Type w} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]
    {Q : ι → Set P} (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) (Z : ∀ i : ι, PosetPartition (Y i) ↥(Q i))
    {i : ι} {p : P} (hp : p ∈ Q i) (K : CompactOpens (Y i)) :
    (sigma Q hupper hcover Z).IsTrimSet p (CompactOpens.sigmaMk i K) ↔
      (Z i).IsTrimSet ⟨p, hp⟩ K := by
  rw [isTrimSet_iff, isTrimSet_iff]
  have htype : (sigma Q hupper hcover Z).type (CompactOpens.sigmaMk i K : Set (Σ j, Y j)) =
      Subtype.val '' (Z i).type (K : Set (Y i)) := Set.ext fun q ↦ by
    simp only [mem_type, CompactOpens.coe_sigmaMk, Set.mem_image, Subtype.exists]
    exact ⟨fun ⟨⟨_, _⟩, ⟨w, hwK, hEq⟩, hq, hyq⟩ ↦ by cases hEq; exact ⟨q, hq, ⟨w, hwK, hyq⟩, rfl⟩,
      fun ⟨_, hq, ⟨w, hwK, hwq⟩, rfl⟩ ↦ ⟨⟨i, w⟩, ⟨w, hwK, rfl⟩, hq, hwq⟩⟩
  have htype_eq :
      (sigma Q hupper hcover Z).type (CompactOpens.sigmaMk i K : Set (Σ j, Y j)) =
        Order.PosetOrder.upperClosure {p} ↔
      (Z i).type (K : Set (Y i)) = Order.PosetOrder.upperClosure {⟨p, hp⟩} := by
    rw [htype]; refine ⟨fun h ↦ Set.ext fun ⟨q, hq⟩ ↦ ?_, fun h ↦ Set.ext fun q ↦ ?_⟩
    · have hq_mem : q ∈ Subtype.val '' (Z i).type (K : Set (Y i)) ↔
          q ∈ Order.PosetOrder.upperClosure {p} := by rw [h]
      simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
        Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff, exists_eq_left,
        Order.PosetOrder.subtype_le_iff] at hq_mem ⊢
      exact ⟨fun hK ↦ hq_mem.mp ⟨hq, hK⟩, fun hle ↦ (hq_mem.mpr hle).2⟩
    · rw [h]; simp only [Set.mem_image, Subtype.exists, Order.PosetOrder.mem_upperClosure,
        Set.mem_singleton_iff, exists_eq_left, Order.PosetOrder.subtype_le_iff]
      exact ⟨fun ⟨_, _, hle, rfl⟩ ↦ hle, fun hle ↦ ⟨q, hupper i hle hp, hle, rfl⟩⟩
  refine and_congr htype_eq ⟨fun hsub hp_irr y₁ hy₁ y₂ hy₂ ↦ ?_,
    fun hsub hp_irr x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · have h₁ : (⟨i, y₁⟩ : Σ j, Y j) ∈ (CompactOpens.sigmaMk i K : Set (Σ j, Y j)) := by
      rw [CompactOpens.coe_sigmaMk]; exact ⟨y₁, hy₁.1, rfl⟩
    have h₂ : (⟨i, y₂⟩ : Σ j, Y j) ∈ (CompactOpens.sigmaMk i K : Set (Σ j, Y j)) := by
      rw [CompactOpens.coe_sigmaMk]; exact ⟨y₂, hy₂.1, rfl⟩
    exact sigma_mk_injective (hsub hp_irr ⟨h₁, hp, hy₁.2⟩ ⟨h₂, hp, hy₂.2⟩)
  · have hx₁' := hx₁.1; have hx₂' := hx₂.1
    rw [CompactOpens.coe_sigmaMk, Set.mem_image] at hx₁' hx₂'
    rcases hx₁' with ⟨y₁, hy₁K, rfl⟩; rcases hx₂' with ⟨y₂, hy₂K, rfl⟩
    exact congrArg (Sigma.mk i) (hsub hp_irr ⟨hy₁K, hx₁.2.2⟩ ⟨hy₂K, hx₂.2.2⟩)

/-- Direct-sum gluing of trim partitions produces a trim `P`-partition. -/
theorem sigma_isTrim {ι : Type w} {Y : ι → Type u} [∀ i, TopologicalSpace (Y i)]
    {Q : ι → Set P} (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) {Z : ∀ i : ι, PosetPartition (Y i) ↥(Q i)}
    (hZ : ∀ i : ι, (Z i).IsTrim) : (sigma Q hupper hcover Z).IsTrim := by
  refine isTrim_iff.mpr ⟨hasTrimBasis_iff.mpr fun ⟨i, y⟩ U hU hyU ↦ ?_,
    isFull_iff.mpr fun p _ ⟨i, y⟩ hy ↦ ?_, allClean_iff.mpr fun ⟨i, y⟩ hy ↦ ?_⟩
  · obtain ⟨q', K, hyK, hKU, hKt⟩ := hasTrimBasis_iff.mp (isTrim_iff.mp (hZ i)).1
      y (Sigma.mk i ⁻¹' U) (isOpen_sigma_iff.mp hU i) hyU
    have hy' : (⟨i, y⟩ : Σ j, Y j) ∈ (CompactOpens.sigmaMk i K : Set (Σ j, Y j)) := by
      rw [CompactOpens.coe_sigmaMk]; exact ⟨y, hyK, rfl⟩
    have hKU' : (CompactOpens.sigmaMk i K : Set (Σ j, Y j)) ⊆ U := fun _ h ↦ by
      rw [CompactOpens.coe_sigmaMk] at h
      obtain ⟨w, hwK, rfl⟩ := h; exact hKU hwK
    exact ⟨q'.1, CompactOpens.sigmaMk i K, hy', hKU',
      (sigma_isTrimSet_sigmaMk_iff hupper hcover Z q'.2 K).mpr hKt⟩
  · obtain ⟨A₀, _, hA₀_sub, hA₀_trim⟩ :=
      hy (Set.range (Sigma.mk i)) Topology.IsOpenEmbedding.sigmaMk.isOpen_range ⟨y, rfl⟩
    obtain ⟨⟨j, _⟩, hw₀A, hpj, _⟩ := hA₀_trim.nonempty_inter_part
    obtain ⟨_, hEq⟩ := hA₀_sub hw₀A
    have hij : i = j := congrArg Sigma.fst hEq; subst hij
    refine ⟨hpj, isFull_iff.mp (isTrim_iff.mp (hZ i)).2.1 ⟨p, hpj⟩
      ((hZ i).trimIndex_eq_univ ▸ trivial) y fun V hV hyV ↦ ?_⟩
    obtain ⟨A, hyA, hAV, hAt⟩ :=
      hy (Sigma.mk i '' V) (Topology.IsOpenEmbedding.sigmaMk.isOpenMap _ hV) ⟨y, hyV, rfl⟩
    let K : CompactOpens (Y i) := ⟨⟨Sigma.mk i ⁻¹' (A : Set (Σ k, Y k)),
      Topology.IsClosedEmbedding.sigmaMk.isCompact_preimage A.isCompact⟩,
      isOpen_sigma_iff.mp A.isOpen i⟩
    have hKA : CompactOpens.sigmaMk i K = A := SetLike.ext fun ⟨k, w⟩ ↦ by
      rw [← SetLike.mem_coe, ← SetLike.mem_coe, CompactOpens.coe_sigmaMk, Set.mem_image]
      refine ⟨fun ⟨w', hw'A, hEq⟩ ↦ by cases hEq; exact hw'A, fun hwA ↦ ?_⟩
      obtain ⟨w', _, hEq⟩ := hAV hwA; cases hEq; exact ⟨w', hwA, rfl⟩
    have hyK : y ∈ (K : Set (Y i)) := hyA
    have hKV : (K : Set (Y i)) ⊆ V := fun w hwK ↦ by
      obtain ⟨w', hw'V, hEq⟩ := hAV hwK; cases sigma_mk_injective hEq; exact hw'V
    exact ⟨K, hyK, hKV,
      (sigma_isTrimSet_sigmaMk_iff hupper hcover Z hpj K).mp (hKA.symm ▸ hAt)⟩
  · obtain ⟨p, hp, hyp⟩ := mem_support.mp hy
    have hy_clean := allClean_iff.mp (isTrim_iff.mp (hZ i)).2.2 y
      ((Z i).part_subset_support ⟨p, hp⟩ hyp)
    obtain ⟨K, hyK, hKt⟩ := mem_trimTypeSet.mp (((Z i).isClean_iff_of_mem_part hyp).mp hy_clean)
    have hy' : (⟨i, y⟩ : Σ j, Y j) ∈ (CompactOpens.sigmaMk i K : Set (Σ j, Y j)) := by
      rw [CompactOpens.coe_sigmaMk]; exact ⟨y, hyK, rfl⟩
    exact isClean_iff.mpr ⟨p, ⟨hp, hyp⟩, mem_trimTypeSet.mpr
      ⟨CompactOpens.sigmaMk i K, hy',
        (sigma_isTrimSet_sigmaMk_iff hupper hcover Z hp K).mpr hKt⟩⟩

/-- Compactness of `closure ((sigma ...).partUnion N)` via summand closures and active indices. -/
theorem sigma_isCompact_closure_partUnion_iff {ι : Type w} {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] (Q : ι → Set P)
    (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) (Z : ∀ i : ι, PosetPartition (Y i) ↥(Q i))
    (N : Set P) :
    IsCompact (closure ((sigma Q hupper hcover Z).partUnion N)) ↔
      (∀ i : ι, IsCompact (closure ((Z i).partUnion {q : ↥(Q i) | q.1 ∈ N}))) ∧
        {i : ι | (Q i ∩ N).Nonempty}.Finite := by
  have hpre : ∀ i : ι, Sigma.mk i ⁻¹' closure ((sigma Q hupper hcover Z).partUnion N) =
      closure ((Z i).partUnion {q : ↥(Q i) | q.1 ∈ N}) := fun i ↦ Set.ext fun y ↦ by
    change (⟨i, y⟩ : Σ j, Y j) ∈ closure _ ↔ _; rw [sigma_mem_closure_iff]
    have hset : Sigma.mk i ⁻¹' (sigma Q hupper hcover Z).partUnion N =
        (Z i).partUnion {q : ↥(Q i) | q.1 ∈ N} := by ext w; simp [mem_partUnion, Subtype.exists]
    rw [hset]
  have hne : ∀ i : ι,
      (closure ((Z i).partUnion {q : ↥(Q i) | q.1 ∈ N})).Nonempty ↔ (Q i ∩ N).Nonempty :=
    fun i ↦ closure_nonempty_iff.trans
      ⟨fun ⟨_, hy⟩ ↦ let ⟨⟨p, hpQ⟩, hpN, _⟩ := mem_partUnion.mp hy; ⟨p, hpQ, hpN⟩,
       fun ⟨p, hpQ, hpN⟩ ↦ let ⟨y, hy⟩ := (Z i).nonempty' ⟨p, hpQ⟩;
         ⟨y, mem_partUnion.mpr ⟨⟨p, hpQ⟩, hpN, hy⟩⟩⟩
  rw [isCompact_sigma_iff]; simp only [hpre, hne]

/-- Over compact summands, `closure ((sigma ...).partUnion N)` is compact iff finitely many
summands have `(Q i ∩ N).Nonempty`. -/
theorem sigma_isCompact_closure_partUnion_of_compactSpace {ι : Type w} {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] [∀ i, CompactSpace (Y i)] (Q : ι → Set P)
    (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) (Z : ∀ i : ι, PosetPartition (Y i) ↥(Q i)) (N : Set P) :
    IsCompact (closure ((sigma Q hupper hcover Z).partUnion N)) ↔
      {i : ι | (Q i ∩ N).Nonempty}.Finite :=
  (sigma_isCompact_closure_partUnion_iff Q hupper hcover Z N).trans
    (and_iff_right fun _ ↦ isClosed_closure.isCompact)

/-- Compactness of `closure ((sigma ...).part p)` via summand closures and `{i | p ∈ Q i}`. -/
theorem sigma_isCompact_closure_part_iff {ι : Type w} {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] (Q : ι → Set P)
    (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) (Z : ∀ i : ι, PosetPartition (Y i) ↥(Q i)) (p : P) :
    IsCompact (closure ((sigma Q hupper hcover Z).part p)) ↔
      (∀ (i : ι) (hp : p ∈ Q i), IsCompact (closure ((Z i).part ⟨p, hp⟩))) ∧
        {i : ι | p ∈ Q i}.Finite := by
  rw [← partUnion_singleton, sigma_isCompact_closure_partUnion_iff]
  have hset : {i : ι | (Q i ∩ {p}).Nonempty} = {i : ι | p ∈ Q i} := by ext i; simp
  rw [hset]
  have hpart : ∀ (i : ι) (hp : p ∈ Q i),
      (Z i).partUnion {q : ↥(Q i) | q.1 ∈ ({p} : Set P)} = (Z i).part ⟨p, hp⟩ :=
    fun i hp ↦ Set.ext fun y ↦ by
      simp only [mem_partUnion, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.exists]
      exact ⟨fun ⟨_, _, rfl, hy⟩ ↦ hy, fun hy ↦ ⟨p, hp, rfl, hy⟩⟩
  refine and_congr_left fun _ ↦ ⟨fun h i hp ↦ hpart i hp ▸ h i, fun h i ↦ ?_⟩
  by_cases hp : p ∈ Q i
  · exact (hpart i hp).symm ▸ h i hp
  · have hEq : (Z i).partUnion {q : ↥(Q i) | q.1 ∈ ({p} : Set P)} = ∅ := by
      ext y; simp [mem_partUnion, hp]
    rw [hEq, closure_empty]; exact isCompact_empty

/-- Gluing a family of `↥(Q i)`-partitions `Z i` defined on a pairwise-disjoint open cover
`(C i)_{i : ι}` of `W` into a single `P`-partition of `W`. -/
noncomputable def openCover {ι : Type w} (C : ι → Set W) (hopen : ∀ i : ι, IsOpen (C i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (hcov : (⋃ i : ι, C i) = Set.univ)
    (Q : ι → Set P) (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) (Z : ∀ i : ι, PosetPartition ↥(C i) ↥(Q i)) :
    PosetPartition W P :=
  (sigma Q hupper hcover Z).mapHomeomorph (openCoverHomeomorph C hopen hdisj hcov)

/-- Membership in `(openCover ...).part p`. -/
@[simp, grind =]
theorem mem_openCover_part {ι : Type w} {C : ι → Set W} {hopen : ∀ i : ι, IsOpen (C i)}
    {hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j))} {hcov : (⋃ i : ι, C i) = Set.univ}
    {Q : ι → Set P} {hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i)}
    {hcover : (⋃ i : ι, Q i) = Set.univ} {Z : ∀ i : ι, PosetPartition ↥(C i) ↥(Q i)}
    {p : P} {w : W} :
    w ∈ (openCover C hopen hdisj hcov Q hupper hcover Z).part p ↔
      ∃ (i : ι) (hw : w ∈ C i) (hp : p ∈ Q i), ⟨w, hw⟩ ∈ (Z i).part ⟨p, hp⟩ := by
  simp only [openCover, mapHomeomorph_part, Set.mem_image, Sigma.exists, Subtype.exists,
    mem_sigma_part, openCoverHomeomorph_apply]
  exact ⟨fun ⟨i, _, hw, ⟨hp, hmem⟩, rfl⟩ ↦ ⟨i, hw, hp, hmem⟩,
    fun ⟨i, hw, hp, hmem⟩ ↦ ⟨i, w, hw, ⟨hp, hmem⟩, rfl⟩⟩

/-- Gluing trim partitions across a pairwise-disjoint open cover produces a trim `P`-partition. -/
theorem openCover_isTrim {ι : Type w} (C : ι → Set W) (hopen : ∀ i : ι, IsOpen (C i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j))) (hcov : (⋃ i : ι, C i) = Set.univ)
    (Q : ι → Set P) (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) {Z : ∀ i : ι, PosetPartition ↥(C i) ↥(Q i)}
    (hZ : ∀ i : ι, (Z i).IsTrim) :
    (openCover C hopen hdisj hcov Q hupper hcover Z).IsTrim :=
  (sigma_isTrim hupper hcover hZ).mapHomeomorph _

/-- Compactness of `closure ((openCover ...).part p)` in `W`. -/
theorem openCover_isCompact_closure_part_iff {ι : Type w} (C : ι → Set W)
    (hopen : ∀ i : ι, IsOpen (C i)) (hdisj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hcov : (⋃ i : ι, C i) = Set.univ) (Q : ι → Set P)
    (hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i))
    (hcover : (⋃ i : ι, Q i) = Set.univ) (Z : ∀ i : ι, PosetPartition ↥(C i) ↥(Q i)) (p : P) :
    IsCompact (closure ((openCover C hopen hdisj hcov Q hupper hcover Z).part p)) ↔
      (∀ (i : ι) (hp : p ∈ Q i), IsCompact (closure ((Z i).part ⟨p, hp⟩))) ∧
        {i : ι | p ∈ Q i}.Finite := by
  rw [openCover, mapHomeomorph_isCompact_closure_part_iff, sigma_isCompact_closure_part_iff]

end DirectSumGluing

section BranchSpace

section FullnessClosure

variable {W : Type u} {Q : Type v} [TopologicalSpace W] [Order.PosetOrder Q]

private def fullPart (Z : PosetPartition W Q) (q : Q) : Set W :=
  {w : W | ∀ U : Set W, IsOpen U → w ∈ U →
    ∃ A : CompactOpens W, w ∈ A ∧ (A : Set W) ⊆ U ∧ Z.IsTrimSet q A}

private lemma part_subset_fullPart {Z : PosetPartition W Q}
    (hbas : Z.HasTrimBasis) (hclean : Z.AllClean) (q : Q) :
    Z.part q ⊆ fullPart Z q := fun w hw U hU hwU ↦ by
  have hw_clean := allClean_iff.mp hclean w (Z.part_subset_support q hw)
  obtain ⟨A₀, hwA₀, hA₀⟩ := mem_trimTypeSet.mp ((Z.isClean_iff_of_mem_part hw).mp hw_clean)
  obtain ⟨s, B, hwB, hBU, hBt⟩ :=
    hasTrimBasis_iff.mp hbas w (U ∩ (A₀ : Set W)) (hU.inter A₀.isOpen) ⟨hwU, hwA₀⟩
  have hsq : Order.PosetOrder.le s q := by
    simpa [(isTrimSet_iff.mp hBt).1] using (mem_type.mpr ⟨w, hwB, hw⟩ : q ∈ Z.type (B : Set W))
  have hqs : Order.PosetOrder.le q s := by
    obtain ⟨y, hyB, hys⟩ := hBt.nonempty_inter_part
    simpa [(isTrimSet_iff.mp hA₀).1] using
      (mem_type.mpr ⟨y, (hBU hyB).2, hys⟩ : s ∈ Z.type (A₀ : Set W))
  exact ⟨B, hwB, fun x hx ↦ (hBU hx).1, Order.PosetOrder.le_antisymm hsq hqs ▸ hBt⟩

private lemma fullPart_subset_closure (Z : PosetPartition W Q) (q : Q) :
    fullPart Z q ⊆ closure (Z.part q) := fun _ hw ↦ mem_closure_iff.mpr fun U hU hwU ↦
  let ⟨_, _, hAU, hAt⟩ := hw U hU hwU
  let ⟨y, hyA, hyq⟩ := hAt.nonempty_inter_part; ⟨y, hAU hyA, hyq⟩

private lemma fullPart_pairwiseDisjoint (Z : PosetPartition W Q) :
    Pairwise fun q₁ q₂ ↦ Disjoint (fullPart Z q₁) (fullPart Z q₂) :=
  fun q₁ q₂ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦ hne <| by
    obtain ⟨A₁, hwA₁, _, ht₁⟩ := hw₁ Set.univ isOpen_univ trivial
    obtain ⟨A₂, hwA₂, h₂₁, ht₂⟩ := hw₂ (A₁ : Set W) A₁.isOpen hwA₁
    obtain ⟨_, _, h₃₂, ht₃⟩ := hw₁ (A₂ : Set W) A₂.isOpen hwA₂
    obtain ⟨y₂, hy₂A, hy₂⟩ := ht₂.nonempty_inter_part
    obtain ⟨y₃, hy₃A, hy₃⟩ := ht₃.nonempty_inter_part
    have h₁₂ : Order.PosetOrder.le q₁ q₂ := by
      simpa [(isTrimSet_iff.mp ht₁).1] using
        (mem_type.mpr ⟨y₂, h₂₁ hy₂A, hy₂⟩ : q₂ ∈ Z.type (A₁ : Set W))
    have h₂₁' : Order.PosetOrder.le q₂ q₁ := by
      simpa [(isTrimSet_iff.mp ht₂).1] using
        (mem_type.mpr ⟨y₃, h₃₂ hy₃A, hy₃⟩ : q₁ ∈ Z.type (A₂ : Set W))
    exact Order.PosetOrder.le_antisymm h₁₂ h₂₁'

private lemma fullPart_eq_part_of_mem_irreflexiveSet [T1Space W] {Z : PosetPartition W Q}
    (hbas : Z.HasTrimBasis) (hclean : Z.AllClean) {q : Q}
    (hq : q ∈ Order.PosetOrder.irreflexiveSet Q) : fullPart Z q = Z.part q :=
  Set.Subset.antisymm (fun w hw ↦ by
    obtain ⟨A, hwA, _, hAt⟩ := hw Set.univ isOpen_univ trivial
    obtain ⟨x, hxEq, _⟩ := hAt.eq_singleton_and_notMem_derivedSet hq
    have hxmem : x ∈ (A : Set W) ∩ Z.part q := hxEq ▸ Set.mem_singleton x
    by_cases hwx : w = x
    · exact hwx ▸ hxmem.2
    · obtain ⟨_, _, hBA, hBt⟩ :=
        hw ((A : Set W) \ {x}) (A.isOpen.sdiff isClosed_singleton) ⟨hwA, hwx⟩
      obtain ⟨y, hyB, hyq⟩ := hBt.nonempty_inter_part
      exact False.elim ((hBA hyB).2 (Set.mem_singleton_iff.mp (hxEq ▸ ⟨(hBA hyB).1, hyq⟩))))
    (part_subset_fullPart hbas hclean q)

private lemma derivedSet_fullPart [T1Space W] {Z : PosetPartition W Q}
    (hbas : Z.HasTrimBasis) (hclean : Z.AllClean) (q : Q) :
    derivedSet (fullPart Z q) = derivedSet (Z.part q) := Set.ext fun x ↦ by
  rw [mem_derivedSet_iff_forall_open, mem_derivedSet_iff_forall_open]
  refine ⟨fun h U hU hxU ↦ ?_, fun h U hU hxU ↦
    let ⟨y, ⟨hyU, hyq⟩, hne⟩ := h U hU hxU
    ⟨y, ⟨hyU, part_subset_fullPart hbas hclean q hyq⟩, hne⟩⟩
  obtain ⟨y, ⟨hyU, hyf⟩, hyx⟩ := h U hU hxU
  obtain ⟨z, ⟨hzU, hzx⟩, hzq⟩ := mem_closure_iff.mp (fullPart_subset_closure Z q hyf)
    (U \ {x}) (hU.sdiff isClosed_singleton) ⟨hyU, hyx⟩
  exact ⟨z, ⟨hzU, hzq⟩, hzx⟩

private def fullClosure [T1Space W] {Z : PosetPartition W Q}
    (hbas : Z.HasTrimBasis) (hclean : Z.AllClean) : PosetPartition W Q where
  part := fullPart Z
  nonempty' q := (Z.nonempty' q).mono (part_subset_fullPart hbas hclean q)
  pairwiseDisjoint' := fullPart_pairwiseDisjoint Z
  derivedSet_inter_support' p := by
    rw [derivedSet_fullPart hbas hclean p]
    ext w; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hder, q, hwq⟩ ↦ ⟨q, ?_, hwq⟩, fun ⟨q, hqp, hwq⟩ ↦ ⟨?_, q, hwq⟩⟩
    · obtain ⟨A, hwA, _, hAt⟩ := hwq Set.univ isOpen_univ trivial
      obtain ⟨y, ⟨hyA, hyp⟩, _⟩ := mem_derivedSet_iff_forall_open.mp hder (A : Set W) A.isOpen hwA
      have hqp : Order.PosetOrder.le q p := by
        simpa [(isTrimSet_iff.mp hAt).1] using
          (mem_type.mpr ⟨y, hyA, hyp⟩ : p ∈ Z.type (A : Set W))
      rcases hqp with hlt | rfl
      · exact hlt
      · by_contra hnp
        have hp_irr : q ∈ Order.PosetOrder.irreflexiveSet Q := hnp
        have hwZ : w ∈ Z.part q := fullPart_eq_part_of_mem_irreflexiveSet hbas hclean hp_irr ▸ hwq
        exact Z.notMem_derivedSet_self_of_mem_irreflexiveSet hp_irr hwZ hder
    · rw [mem_derivedSet_iff_forall_open]; intro U hU hwU
      by_cases hwZ : w ∈ Z.part p
      · have hqp_eq : q = p := by_contra fun hne ↦
          Set.disjoint_left.mp (fullPart_pairwiseDisjoint Z hne) hwq
            (part_subset_fullPart hbas hclean p hwZ)
        subst hqp_eq
        have hmem : w ∈ derivedSet (Z.part q) ∩ ⋃ r : Q, Z.part r := by
          rw [Z.derivedSet_inter_support']; exact Set.mem_iUnion₂.mpr ⟨q, hqp, hwZ⟩
        exact mem_derivedSet_iff_forall_open.mp hmem.1 U hU hwU
      · obtain ⟨A, _, hAU, hAt⟩ := hwq U hU hwU
        have hpA : p ∈ Z.type (A : Set W) := by
          rw [(isTrimSet_iff.mp hAt).1]
          exact Order.PosetOrder.mem_upperClosure.mpr ⟨q, rfl, Order.PosetOrder.le_of_lt hqp⟩
        obtain ⟨y, hyA, hyp⟩ := mem_type.mp hpA
        exact ⟨y, ⟨hAU hyA, hyp⟩, fun hyw ↦ hwZ (hyw ▸ hyp)⟩

private lemma fullClosure_isTrimSet_iff [T1Space W] {Z : PosetPartition W Q}
    (hbas : Z.HasTrimBasis) (hclean : Z.AllClean) (p : Q) (A : CompactOpens W) :
    (fullClosure hbas hclean).IsTrimSet p A ↔ Z.IsTrimSet p A := by
  have htype : (fullClosure hbas hclean).type (A : Set W) = Z.type (A : Set W) :=
    Set.ext fun q ↦ by
      simp only [mem_type]
      exact ⟨fun ⟨w, hwA, hwf⟩ ↦
          mem_closure_iff.mp (fullPart_subset_closure Z q hwf) (A : Set W) A.isOpen hwA,
        fun ⟨w, hwA, hwZ⟩ ↦ ⟨w, hwA, part_subset_fullPart hbas hclean q hwZ⟩⟩
  rw [isTrimSet_iff, isTrimSet_iff, htype]
  refine and_congr_right fun _ ↦ imp_congr_right fun hp ↦ ?_
  change ((A : Set W) ∩ fullPart Z p).Subsingleton ↔ ((A : Set W) ∩ Z.part p).Subsingleton
  rw [fullPart_eq_part_of_mem_irreflexiveSet hbas hclean hp]

private lemma fullClosure_isTrim [T1Space W] {Z : PosetPartition W Q}
    (hbas : Z.HasTrimBasis) (hclean : Z.AllClean) : (fullClosure hbas hclean).IsTrim :=
  isTrim_iff.mpr
    ⟨hasTrimBasis_iff.mpr fun w U hU hwU ↦
      let ⟨p, A, hwA, hAU, hAt⟩ := hasTrimBasis_iff.mp hbas w U hU hwU
      ⟨p, A, hwA, hAU, (fullClosure_isTrimSet_iff hbas hclean p A).mpr hAt⟩,
     isFull_iff.mpr fun p _ _ hw U hU hwU ↦
      let ⟨A, hwA, hAU, hAt⟩ := hw U hU hwU
      ⟨A, hwA, hAU, (fullClosure_isTrimSet_iff hbas hclean p A).mp hAt⟩,
     allClean_iff.mpr fun _ hw ↦
      let ⟨p, hwp⟩ := mem_support.mp hw
      let ⟨A, hwA, _, hAt⟩ := hwp Set.univ isOpen_univ trivial
      isClean_iff.mpr ⟨p, hwp, mem_trimTypeSet.mpr
        ⟨A, hwA, (fullClosure_isTrimSet_iff hbas hclean p A).mpr hAt⟩⟩⟩

end FullnessClosure

section TreeModel

private def IsValidFrom {Q : Type u} [Order.PosetOrder Q] (p : Q) : List (Q × ℕ) → Prop
  | [] => True
  | a :: σ => p < a.1 ∧ IsValidFrom a.1 σ

private def lastFrom {Q : Type u} (p : Q) : List (Q × ℕ) → Q
  | [] => p
  | a :: σ => lastFrom a.1 σ

private lemma lastFrom_append {Q : Type u} (p : Q) (σ₁ σ₂ : List (Q × ℕ)) :
    lastFrom p (σ₁ ++ σ₂) = lastFrom (lastFrom p σ₁) σ₂ := by
  induction σ₁ generalizing p with
  | nil => rfl
  | cons a _ ih => exact ih a.1

private lemma isValidFrom_append {Q : Type u} [Order.PosetOrder Q] (p : Q)
    (σ₁ σ₂ : List (Q × ℕ)) :
    IsValidFrom p (σ₁ ++ σ₂) ↔ IsValidFrom p σ₁ ∧ IsValidFrom (lastFrom p σ₁) σ₂ := by
  induction σ₁ generalizing p with
  | nil => simp [IsValidFrom, lastFrom]
  | cons _ _ ih => simp only [List.cons_append, IsValidFrom, lastFrom, ih, and_assoc]

private lemma lt_lastFrom_of_ne_nil {Q : Type u} [Order.PosetOrder Q] {p : Q}
    {σ : List (Q × ℕ)} (hσ : IsValidFrom p σ) (hne : σ ≠ []) : p < lastFrom p σ := by
  induction σ generalizing p with
  | nil => exact (hne rfl).elim
  | cons _ tail ih =>
    cases tail with
    | nil => exact hσ.1
    | cons b rest => exact Order.PosetOrder.lt_trans hσ.1 (ih hσ.2 (List.cons_ne_nil b rest))

private lemma append_singleton_prefix_eq {α : Type*} {σ τ : List α} {a b : α}
    (ha : σ ++ [a] <+: τ) (hb : σ ++ [b] <+: τ) : a = b := by
  obtain ⟨ρ₁, h₁⟩ := ha; obtain ⟨ρ₂, h₂⟩ := hb
  have hcanc : σ ++ a :: ρ₁ = σ ++ b :: ρ₂ := by simpa [List.append_assoc] using h₁.trans h₂.symm
  exact List.head_eq_of_cons_eq (List.append_cancel_left hcanc)

/-- The Stone tree-branch space associated to a PO system `Q` and root element `r : Q`,
consisting of downward-closed valid `r`-rooted chains in `List (Q × ℕ) → Bool`. -/
@[ext]
structure BranchSpace (Q : Type u) [Order.PosetOrder Q] (r : Q) : Type u where
  /-- Indicator function of the branch on finite paths `List (Q × ℕ)`. -/
  val : List (Q × ℕ) → Bool
  /-- Every branch contains the empty root path `[]`. -/
  root_true' : val [] = true
  /-- Every initial step `[a]` in the branch satisfies `r < a.1`. -/
  step_root' : ∀ a : Q × ℕ, val [a] = true → r < a.1
  /-- Every consecutive step `σ ++ [a, b]` in the branch satisfies `a.1 < b.1`. -/
  step_lt' : ∀ (σ : List (Q × ℕ)) (a b : Q × ℕ), val (σ ++ [a, b]) = true → a.1 < b.1
  /-- The branch is downward-closed under single-step path extensions. -/
  prefix_closed' : ∀ (σ : List (Q × ℕ)) (a : Q × ℕ), val (σ ++ [a]) = true → val σ = true
  /-- At most one immediate successor of `σ` belongs to the branch. -/
  chain' : ∀ (σ : List (Q × ℕ)) (a b : Q × ℕ), a ≠ b →
    ¬ (val (σ ++ [a]) = true ∧ val (σ ++ [b]) = true)

/-- Subspace topology on `BranchSpace Q r` induced from `List (Q × ℕ) → Bool`. -/
instance instTopologicalSpaceBranchSpace (Q : Type u) [Order.PosetOrder Q] (r : Q) :
    TopologicalSpace (BranchSpace Q r) :=
  TopologicalSpace.induced BranchSpace.val inferInstance

private lemma isEmbedding_branchSpace_val (Q : Type u) [Order.PosetOrder Q] (r : Q) :
    Topology.IsEmbedding (BranchSpace.val : BranchSpace Q r → List (Q × ℕ) → Bool) :=
  ⟨Topology.IsInducing.induced BranchSpace.val, fun _ _ ↦ BranchSpace.ext⟩

private lemma isClosedEmbedding_branchSpace_val (Q : Type u) [Order.PosetOrder Q] (r : Q) :
    Topology.IsClosedEmbedding (BranchSpace.val : BranchSpace Q r → List (Q × ℕ) → Bool) := by
  refine ⟨isEmbedding_branchSpace_val Q r, ?_⟩
  let S : Set (List (Q × ℕ) → Bool) :=
    {g | g [] = true} ∩ (⋂ (a : Q × ℕ) (_ : ¬ r < a.1), {g | g [a] = false}) ∩
    (⋂ (σ : List (Q × ℕ)) (a : Q × ℕ) (b : Q × ℕ) (_ : ¬ a.1 < b.1),
      {g | g (σ ++ [a, b]) = false}) ∩
    (⋂ (σ : List (Q × ℕ)) (a : Q × ℕ), ({g | g (σ ++ [a]) = false} ∪ {g | g σ = true})) ∩
    (⋂ (σ : List (Q × ℕ)) (a : Q × ℕ) (b : Q × ℕ) (_ : a ≠ b),
      ({g | g (σ ++ [a]) = false} ∪ {g | g (σ ++ [b]) = false}))
  have hrange : Set.range (BranchSpace.val : BranchSpace Q r → List (Q × ℕ) → Bool) = S := by
    ext g; simp only [S, Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
      Set.mem_union]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ ↦
      ⟨⟨g, h₁, fun a ha ↦ by_contra fun hn ↦ by simpa [ha] using h₂ a hn,
        fun σ a b hab ↦ by_contra fun hn ↦ by simpa [hab] using h₃ σ a b hn,
        fun σ a ha ↦ (h₄ σ a).resolve_left (by simp [ha]),
        fun σ a b hab ⟨ha, hb⟩ ↦ by rcases h₅ σ a b hab with h | h <;> simp_all⟩, rfl⟩⟩
    subst hf
    refine ⟨⟨⟨⟨f.root_true', fun a hn ↦ Bool.eq_false_iff.mpr fun ha ↦ hn (f.step_root' a ha)⟩,
      fun σ a b hn ↦ Bool.eq_false_iff.mpr fun hab ↦ hn (f.step_lt' σ a b hab)⟩,
      fun σ a ↦ ?_⟩, fun σ a b hab ↦ ?_⟩
    · cases hv : f.val (σ ++ [a])
      · exact Or.inl rfl
      · exact Or.inr (f.prefix_closed' σ a hv)
    · cases ha : f.val (σ ++ [a])
      · exact Or.inl rfl
      · cases hb : f.val (σ ++ [b])
        · exact Or.inr rfl
        · exact False.elim (f.chain' σ a b hab ⟨ha, hb⟩)
  rw [hrange]
  have hc : ∀ (τ : List (Q × ℕ)) (v : Bool), IsClosed {g : List (Q × ℕ) → Bool | g τ = v} :=
    fun τ v ↦ isClosed_eq (continuous_apply τ) continuous_const
  exact ((((hc [] true).inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ hc [a] false)).inter
    (isClosed_iInter fun σ ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_iInter fun _ ↦ hc (σ ++ [a, b]) false)).inter
    (isClosed_iInter fun σ ↦ isClosed_iInter fun a ↦
      (hc (σ ++ [a]) false).union (hc σ true))).inter
    (isClosed_iInter fun σ ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_iInter fun _ ↦ (hc (σ ++ [a]) false).union (hc (σ ++ [b]) false))

/-- `BranchSpace Q r` is Hausdorff. -/
instance instT2SpaceBranchSpace (Q : Type u) [Order.PosetOrder Q] (r : Q) :
    T2Space (BranchSpace Q r) := (isEmbedding_branchSpace_val Q r).t2Space

/-- `BranchSpace Q r` is compact. -/
instance instCompactSpaceBranchSpace (Q : Type u) [Order.PosetOrder Q] (r : Q) :
    CompactSpace (BranchSpace Q r) := (isClosedEmbedding_branchSpace_val Q r).compactSpace

/-- When `Q` is countable, `BranchSpace Q r` is second-countable. -/
instance instSecondCountableTopologyBranchSpace (Q : Type u) [Order.PosetOrder Q] [Countable Q]
    (r : Q) : SecondCountableTopology (BranchSpace Q r) :=
  (isEmbedding_branchSpace_val Q r).secondCountableTopology

private lemma branch_valid {Q : Type u} [Order.PosetOrder Q] {r : Q}
    (f : BranchSpace Q r) : ∀ {σ : List (Q × ℕ)}, f.val σ = true → IsValidFrom r σ := by
  intro σ; induction σ using List.reverseRecOn with
  | nil => intro _; trivial
  | append_singleton τ b ih =>
    intro hb; rw [isValidFrom_append]; refine ⟨ih (f.prefix_closed' τ b hb), ?_, trivial⟩
    induction τ using List.reverseRecOn with
    | nil => exact f.step_root' b hb
    | append_singleton ρ a _ =>
      have hab : f.val (ρ ++ [a, b]) = true := by simpa [List.append_assoc] using hb
      simpa [lastFrom_append, lastFrom] using f.step_lt' ρ a b hab

private lemma branch_of_isPrefix {Q : Type u} [Order.PosetOrder Q] {r : Q}
    (f : BranchSpace Q r) {σ₁ σ₂ : List (Q × ℕ)} (hp : σ₁ <+: σ₂) (h₂ : f.val σ₂ = true) :
    f.val σ₁ = true := by
  obtain ⟨τ, rfl⟩ := hp; induction τ using List.reverseRecOn with
  | nil => simpa using h₂
  | append_singleton τ a ih =>
    rw [← List.append_assoc] at h₂; exact ih (f.prefix_closed' (σ₁ ++ τ) a h₂)

private lemma branch_eq_of_length_eq {Q : Type u} [Order.PosetOrder Q] {r : Q}
    (f : BranchSpace Q r) : ∀ {k : ℕ} {σ₁ σ₂ : List (Q × ℕ)},
      σ₁.length = k → σ₂.length = k → f.val σ₁ = true → f.val σ₂ = true → σ₁ = σ₂
  | 0, σ₁, σ₂, h₁, h₂, _, _ =>
    (List.eq_nil_of_length_eq_zero h₁).trans (List.eq_nil_of_length_eq_zero h₂).symm
  | k + 1, σ₁, σ₂, h₁, h₂, hf₁, hf₂ => by
    induction σ₁ using List.reverseRecOn with
    | nil => simp at h₁
    | append_singleton τ₁ a₁ _ =>
      induction σ₂ using List.reverseRecOn with
      | nil => simp at h₂
      | append_singleton τ₂ a₂ _ =>
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at h₁ h₂
        have hτ : τ₁ = τ₂ := branch_eq_of_length_eq f h₁ h₂
          (f.prefix_closed' τ₁ a₁ hf₁) (f.prefix_closed' τ₂ a₂ hf₂)
        subst hτ; rw [by_contra fun hne ↦ f.chain' τ₁ a₁ a₂ hne ⟨hf₁, hf₂⟩]

private lemma branch_prefix_total {Q : Type u} [Order.PosetOrder Q] {r : Q}
    (f : BranchSpace Q r) {σ₁ σ₂ : List (Q × ℕ)} (hf₁ : f.val σ₁ = true) (hf₂ : f.val σ₂ = true) :
    σ₁ <+: σ₂ ∨ σ₂ <+: σ₁ := by
  rcases le_total σ₁.length σ₂.length with hle | hle
  · left; have hpre : σ₂.take σ₁.length <+: σ₂ := ⟨σ₂.drop σ₁.length, List.take_append_drop _ _⟩
    have hlen : (σ₂.take σ₁.length).length = σ₁.length := by
      rw [List.length_take, min_eq_left hle]
    exact branch_eq_of_length_eq f hlen rfl (branch_of_isPrefix f hpre hf₂) hf₁ ▸ hpre
  · right; have hpre : σ₁.take σ₂.length <+: σ₁ := ⟨σ₁.drop σ₂.length, List.take_append_drop _ _⟩
    have hlen : (σ₁.take σ₂.length).length = σ₂.length := by
      rw [List.length_take, min_eq_left hle]
    exact branch_eq_of_length_eq f hlen rfl (branch_of_isPrefix f hpre hf₁) hf₂ ▸ hpre

private noncomputable def finBranch {Q : Type u} [Order.PosetOrder Q] (r : Q)
    (σ : List (Q × ℕ)) (hσ : IsValidFrom r σ) : BranchSpace Q r := by
  classical
  refine ⟨fun τ ↦ decide (τ <+: σ), decide_eq_true List.nil_prefix, fun a ha ↦ ?_,
    fun τ a b hab ↦ ?_, fun τ a h ↦ decide_eq_true ?_, fun τ a b hab ⟨ha, hb⟩ ↦ hab ?_⟩
  · obtain ⟨_, rfl⟩ := of_decide_eq_true ha; exact hσ.1
  · obtain ⟨ρ, rfl⟩ := of_decide_eq_true hab
    exact ((isValidFrom_append r τ ([a, b] ++ ρ)).mp
      (by simpa [List.append_assoc] using hσ)).2.2.1
  · obtain ⟨ρ, hρ⟩ := of_decide_eq_true h; exact ⟨a :: ρ, by simpa [List.append_assoc] using hρ⟩
  · exact append_singleton_prefix_eq (of_decide_eq_true ha) (of_decide_eq_true hb)

private lemma finBranch_apply {Q : Type u} [Order.PosetOrder Q] {r : Q}
    {σ : List (Q × ℕ)} {hσ : IsValidFrom r σ} {τ : List (Q × ℕ)} :
    (finBranch r σ hσ).val τ = true ↔ τ <+: σ := by
  classical change decide (τ <+: σ) = true ↔ τ <+: σ; exact decide_eq_true_iff

private lemma finBranch_injective {Q : Type u} [Order.PosetOrder Q] {r : Q}
    {σ₁ σ₂ : List (Q × ℕ)} {h₁ : IsValidFrom r σ₁} {h₂ : IsValidFrom r σ₂}
    (heq : finBranch r σ₁ h₁ = finBranch r σ₂ h₂) : σ₁ = σ₂ := by
  have hp₁ : σ₁ <+: σ₂ := finBranch_apply.mp
    (congrArg (fun f : BranchSpace Q r ↦ f.val σ₁) heq ▸ finBranch_apply.mpr List.prefix_rfl)
  have hp₂ : σ₂ <+: σ₁ := finBranch_apply.mp
    (congrArg (fun f : BranchSpace Q r ↦ f.val σ₂) heq.symm ▸ finBranch_apply.mpr List.prefix_rfl)
  exact hp₁.eq_of_length (Nat.le_antisymm hp₁.length_le hp₂.length_le)

private lemma eq_finBranch_or_forall_length {Q : Type u} [Order.PosetOrder Q] {r : Q}
    (f : BranchSpace Q r) :
    (∃ (σ : List (Q × ℕ)) (hσ : IsValidFrom r σ), f = finBranch r σ hσ) ∨
      (∀ n : ℕ, ∃ σ : List (Q × ℕ), σ.length = n ∧ f.val σ = true) := by
  classical
  by_cases hall : ∀ n : ℕ, ∃ σ : List (Q × ℕ), σ.length = n ∧ f.val σ = true
  · exact Or.inr hall
  · left; push Not at hall
    have hex : ∃ n : ℕ, ∀ σ : List (Q × ℕ), σ.length = n + 1 → f.val σ ≠ true := by
      obtain ⟨n, hn⟩ := hall; cases n with
      | zero => exact False.elim (hn [] rfl f.root_true')
      | succ m => exact ⟨m, hn⟩
    let N := Nat.find hex
    have hN_none : ∀ σ : List (Q × ℕ), σ.length = N + 1 → f.val σ ≠ true := Nat.find_spec hex
    have hN_exists : ∃ σ : List (Q × ℕ), σ.length = N ∧ f.val σ = true := by
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · exact ⟨[], hN0.symm, f.root_true'⟩
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNpos)
        have hnot := Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
        push Not at hnot; simpa [hm] using hnot
    obtain ⟨σ, hσ_len, hσ_true⟩ := hN_exists
    refine ⟨σ, branch_valid f hσ_true, BranchSpace.ext (funext fun τ ↦ Bool.eq_iff_iff.mpr
      ⟨fun hτ ↦ finBranch_apply.mpr ?_,
       fun hEq ↦ branch_of_isPrefix f (finBranch_apply.mp hEq) hσ_true⟩)⟩
    have hlen_le : τ.length ≤ N := by
      by_contra hgt
      have hge : N + 1 ≤ τ.length := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hpre : τ.take (N + 1) <+: τ := ⟨τ.drop (N + 1), List.take_append_drop _ _⟩
      have htake_len : (τ.take (N + 1)).length = N + 1 := by
        rw [List.length_take, min_eq_left hge]
      exact hN_none (τ.take (N + 1)) htake_len (branch_of_isPrefix f hpre hτ)
    rcases branch_prefix_total f hτ hσ_true with hp | hp
    · exact hp
    · exact (hp.eq_of_length (Nat.le_antisymm (hσ_len ▸ hp.length_le)
        (hσ_len.symm ▸ hlen_le))) ▸ List.prefix_rfl

private def basicClopen {Q : Type u} [Order.PosetOrder Q] (r : Q)
    (σ : List (Q × ℕ)) (S : Set (Q × ℕ)) (hS : S.Finite) :
    CompactOpens (BranchSpace Q r) :=
  let hc : ∀ (τ : List (Q × ℕ)) (v : Bool), IsClosed {f : BranchSpace Q r | f.val τ = v} :=
    fun τ v ↦ isClosed_eq ((continuous_apply τ).comp continuous_induced_dom) continuous_const
  let ho : ∀ (τ : List (Q × ℕ)) (v : Bool), IsOpen {f : BranchSpace Q r | f.val τ = v} :=
    fun τ v ↦ by
      have hEq : {f : BranchSpace Q r | f.val τ = v} = {f | f.val τ = !v}ᶜ := by
        ext f; cases f.val τ <;> cases v <;> simp
      exact hEq ▸ isOpen_compl_iff.mpr (hc τ (!v))
  let s : Set (BranchSpace Q r) :=
    {f : BranchSpace Q r | f.val σ = true ∧ ∀ a ∈ S, f.val (σ ++ [a]) = false}
  have hEq : s = {f | f.val σ = true} ∩ ⋂ a ∈ S, {f | f.val (σ ++ [a]) = false} := by
    ext f; simp [s]
  have hs_comp : IsCompact s := by
    rw [hEq]
    exact ((hc σ true).inter (isClosed_biInter fun a _ ↦ hc (σ ++ [a]) false)).isCompact
  have hs_open : IsOpen s := by
    rw [hEq]
    exact (ho σ true).inter (hS.isOpen_biInter fun a _ ↦ ho (σ ++ [a]) false)
  ⟨⟨s, hs_comp⟩, hs_open⟩

private lemma mem_basicClopen_iff {Q : Type u} [Order.PosetOrder Q] {r : Q}
    {σ : List (Q × ℕ)} {S : Set (Q × ℕ)} {hS : S.Finite} {f : BranchSpace Q r} :
    f ∈ (basicClopen r σ S hS : Set (BranchSpace Q r)) ↔
      f.val σ = true ∧ ∀ a ∈ S, f.val (σ ++ [a]) = false := Iff.rfl

private lemma exists_basicClopen_finBranch_subset {Q : Type u} [Order.PosetOrder Q] {r : Q}
    (σ : List (Q × ℕ)) (hσ : IsValidFrom r σ) {U : Set (BranchSpace Q r)}
    (hU : IsOpen U) (hfU : finBranch r σ hσ ∈ U) :
    ∃ (S : Set (Q × ℕ)) (hS : S.Finite), finBranch r σ hσ ∈ basicClopen r σ S hS ∧
      (basicClopen r σ S hS : Set (BranchSpace Q r)) ⊆ U := by
  obtain ⟨V, hVo, rfl⟩ := (isEmbedding_branchSpace_val Q r).isInducing.isOpen_iff.mp hU
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hVo (finBranch r σ hσ).val hfU
  let S : Set (Q × ℕ) := ⋃ τ ∈ (I : Set (List (Q × ℕ))), {a : Q × ℕ | σ ++ [a] <+: τ}
  have hS : S.Finite := I.finite_toSet.biUnion fun _ _ ↦
    Set.Subsingleton.finite fun _ ha _ hb ↦ append_singleton_prefix_eq ha hb
  refine ⟨S, hS, mem_basicClopen_iff.mpr ⟨finBranch_apply.mpr List.prefix_rfl, fun a _ ↦
    Bool.eq_false_iff.mpr fun hEq ↦
      by have hle := (finBranch_apply.mp hEq).length_le; simp at hle⟩,
    fun g hg ↦ hIu fun τ hτI ↦ ?_⟩
  have hg' := mem_basicClopen_iff.mp hg
  have hsame : g.val τ = (finBranch r σ hσ).val τ := Bool.eq_iff_iff.mpr
    ⟨fun hgτ ↦ finBranch_apply.mpr <| by
      by_contra hp
      rcases branch_prefix_total g hg'.1 hgτ with ⟨ρ, hρ⟩ | hτσ
      · cases ρ with
        | nil => exact hp ((List.append_nil σ ▸ hρ) ▸ List.prefix_rfl)
        | cons a rest =>
          subst hρ
          have haS : a ∈ S := Set.mem_iUnion₂.mpr
            ⟨σ ++ a :: rest, hτI, rest, List.append_assoc σ [a] rest⟩
          have htrue := branch_of_isPrefix g ⟨rest, List.append_assoc σ [a] rest⟩ hgτ
          rw [hg'.2 a haS] at htrue; exact Bool.noConfusion htrue
      · exact hp hτσ,
     fun hfb ↦ branch_of_isPrefix g (finBranch_apply.mp hfb) hg'.1⟩
  rw [hsame]; exact (hu τ hτI).2

private lemma exists_basicClopen_subset {Q : Type u} [Order.PosetOrder Q] {r : Q}
    (f : BranchSpace Q r) {U : Set (BranchSpace Q r)} (hU : IsOpen U) (hfU : f ∈ U) :
    ∃ (σ : List (Q × ℕ)) (_ : IsValidFrom r σ) (S : Set (Q × ℕ)) (hS : S.Finite),
      f ∈ basicClopen r σ S hS ∧ (basicClopen r σ S hS : Set (BranchSpace Q r)) ⊆ U := by
  rcases eq_finBranch_or_forall_length f with ⟨σ, hσ, rfl⟩ | hinf
  · obtain ⟨S, hS, hfB, hBU⟩ := exists_basicClopen_finBranch_subset σ hσ hU hfU
    exact ⟨σ, hσ, S, hS, hfB, hBU⟩
  · obtain ⟨V, hVo, rfl⟩ := (isEmbedding_branchSpace_val Q r).isInducing.isOpen_iff.mp hU
    obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hVo f.val hfU
    obtain ⟨σ, hσ_len, hσ_true⟩ := hinf (I.sup List.length + 1)
    refine ⟨σ, branch_valid f hσ_true, ∅, Set.finite_empty,
      mem_basicClopen_iff.mpr ⟨hσ_true, by simp⟩,
      fun g hg ↦ hIu fun τ hτI ↦ ?_⟩
    have hg' := mem_basicClopen_iff.mp hg
    have hlt : τ.length < σ.length := hσ_len ▸ Nat.lt_succ_of_le (Finset.le_sup hτI)
    have hchar : ∀ h : BranchSpace Q r, h.val σ = true → (h.val τ = true ↔ τ <+: σ) :=
      fun h hh ↦ ⟨fun hτ ↦ (branch_prefix_total h hτ hh).resolve_right
        fun hστ ↦ Nat.not_lt_of_ge hστ.length_le hlt, fun hp ↦ branch_of_isPrefix h hp hh⟩
    rw [Bool.eq_iff_iff.mpr ((hchar g hg'.1).trans (hchar f hσ_true).symm)]
    exact (hu τ hτI).2

/-- `BranchSpace Q r` is a Boolean space. -/
instance instIsBooleanSpaceBranchSpace (Q : Type u) [Order.PosetOrder Q] (r : Q) :
    IsBooleanSpace (BranchSpace Q r) :=
  IsBooleanSpace.mk inferInstance <|
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.2) fun f _ hfU hU ↦
      let ⟨σ, _, S, hS, hfB, hBU⟩ := exists_basicClopen_subset f hU hfU
      ⟨(basicClopen r σ S hS : Set (BranchSpace Q r)),
        ⟨(basicClopen r σ S hS).isCompact, (basicClopen r σ S hS).isOpen⟩, hfB, hBU⟩

private lemma exists_step_mem_basicClopen {Q : Type u} [Order.PosetOrder Q] {r : Q}
    (σ : List (Q × ℕ)) (hσ : IsValidFrom r σ) {q : Q} (hlt : lastFrom r σ < q)
    (S : Set (Q × ℕ)) (hS : S.Finite) :
    ∃ (k : ℕ) (hτ : IsValidFrom r (σ ++ [(q, k)])),
      finBranch r (σ ++ [(q, k)]) hτ ∈ basicClopen r σ S hS := by
  have hfin_k : {k : ℕ | (q, k) ∈ S}.Finite :=
    hS.preimage (Function.Injective.injOn fun _ _ h ↦ (Prod.mk.inj h).2)
  obtain ⟨k, hk⟩ := (Set.infinite_univ.sdiff hfin_k).nonempty
  have hτ : IsValidFrom r (σ ++ [(q, k)]) :=
    (isValidFrom_append r σ [(q, k)]).mpr ⟨hσ, hlt, trivial⟩
  refine ⟨k, hτ, mem_basicClopen_iff.mpr ⟨finBranch_apply.mpr ⟨[(q, k)], rfl⟩,
    fun a haS ↦ Bool.eq_false_iff.mpr fun hEq ↦ ?_⟩⟩
  have ha : a = (q, k) := append_singleton_prefix_eq (finBranch_apply.mp hEq) ⟨[], by simp⟩
  exact hk.2 (by simpa [ha] using haS)

private noncomputable def rawBranchPartition (Q : Type u) [Order.PosetOrder Q]
    (r : Q) (hr : ∀ q : Q, Order.PosetOrder.le r q) : PosetPartition (BranchSpace Q r) Q where
  part q := {f | ∃ (σ : List (Q × ℕ)) (hσ : IsValidFrom r σ),
    lastFrom r σ = q ∧ f = finBranch r σ hσ}
  nonempty' q := by
    rcases hr q with hrq | rfl
    · exact ⟨finBranch r [(q, 0)] ⟨hrq, trivial⟩, [(q, 0)], ⟨hrq, trivial⟩, rfl, rfl⟩
    · exact ⟨finBranch r [] trivial, [], trivial, rfl, rfl⟩
  pairwiseDisjoint' _ _ hne := Set.disjoint_left.mpr fun _ ⟨σ₁, h₁, hl₁, he₁⟩ ⟨σ₂, h₂, hl₂, he₂⟩ ↦
    hne (hl₁ ▸ hl₂ ▸ congrArg (lastFrom r) (finBranch_injective (he₁.symm.trans he₂)))
  derivedSet_inter_support' p := by
    ext f; rw [Set.mem_inter_iff, mem_derivedSet_iff_forall_open]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hder, q, σ, hσ, hlq, hfeq⟩ ↦ ?_, fun ⟨q, hqp, σ, hσ, hlq, hfeq⟩ ↦ ?_⟩
    · subst hlq; subst hfeq
      obtain ⟨y, ⟨hyB, τ, hτ, hlτ, hy_eq⟩, hne⟩ := hder (basicClopen r σ ∅ Set.finite_empty)
        (basicClopen r σ ∅ Set.finite_empty).isOpen
        (mem_basicClopen_iff.mpr ⟨finBranch_apply.mpr List.prefix_rfl, by simp⟩)
      subst hlτ; subst hy_eq
      obtain ⟨ρ, hρ⟩ := finBranch_apply.mp (mem_basicClopen_iff.mp hyB).1
      subst hρ
      refine ⟨lastFrom r σ, ?_, σ, hσ, rfl, rfl⟩
      rw [lastFrom_append]; exact lt_lastFrom_of_ne_nil ((isValidFrom_append r σ ρ).mp hτ).2
        fun hnil ↦ hne (by simp [hnil])
    · subst hlq; subst hfeq
      refine ⟨fun U hU hfU ↦ ?_, lastFrom r σ, σ, hσ, rfl, rfl⟩
      obtain ⟨S, hS, _, hSU⟩ := exists_basicClopen_finBranch_subset σ hσ hU hfU
      obtain ⟨k, hτ, hmemB⟩ := exists_step_mem_basicClopen σ hσ hqp S hS
      refine ⟨finBranch r (σ ++ [(p, k)]) hτ,
        ⟨hSU hmemB, σ ++ [(p, k)], hτ, by simp [lastFrom_append, lastFrom], rfl⟩, fun heq ↦ ?_⟩
      have hlen := congrArg List.length (finBranch_injective heq); simp at hlen

private lemma rawBranchPartition_isTrimSet_basicClopen {Q : Type u} [Order.PosetOrder Q]
    (r : Q) (hr : ∀ q : Q, Order.PosetOrder.le r q)
    (σ : List (Q × ℕ)) (hσ : IsValidFrom r σ) (S : Set (Q × ℕ)) (hS : S.Finite) :
    (rawBranchPartition Q r hr).IsTrimSet (lastFrom r σ) (basicClopen r σ S hS) := by
  rw [isTrimSet_iff]; refine ⟨?_, fun hp_irr x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · ext q; rw [mem_type, Order.PosetOrder.mem_upperClosure]
    simp only [Set.mem_singleton_iff, exists_eq_left]
    refine ⟨fun ⟨_, hfB, τ, hτ, hlτ, hfeq⟩ ↦ ?_, fun hle ↦ ?_⟩
    · subst hlτ; subst hfeq
      obtain ⟨ρ, hρ⟩ := finBranch_apply.mp (mem_basicClopen_iff.mp hfB).1
      subst hρ
      by_cases hρnil : ρ = []
      · subst hρnil; simp
      · rw [lastFrom_append]
        exact Order.PosetOrder.le_of_lt
          (lt_lastFrom_of_ne_nil ((isValidFrom_append r σ ρ).mp hτ).2 hρnil)
    · rcases hle with hlt | rfl
      · obtain ⟨k, hτ, hmemB⟩ := exists_step_mem_basicClopen σ hσ hlt S hS
        exact ⟨finBranch r (σ ++ [(q, k)]) hτ, hmemB, σ ++ [(q, k)], hτ,
          by simp [lastFrom_append, lastFrom], rfl⟩
      · refine ⟨finBranch r σ hσ, mem_basicClopen_iff.mpr ⟨finBranch_apply.mpr List.prefix_rfl,
          fun a _ ↦ Bool.eq_false_iff.mpr fun hEq ↦ ?_⟩, σ, hσ, rfl, rfl⟩
        have hlen := (finBranch_apply.mp hEq).length_le; simp at hlen
  · have hsingle : ∀ x, x ∈ (basicClopen r σ S hS : Set (BranchSpace Q r)) ∩
        (rawBranchPartition Q r hr).part (lastFrom r σ) → x = finBranch r σ hσ := by
      rintro _ ⟨hxB, τ, hτ, hlast, rfl⟩
      obtain ⟨ρ, hρ⟩ := finBranch_apply.mp (mem_basicClopen_iff.mp hxB).1
      subst hρ
      by_cases hρnil : ρ = []
      · subst hρnil; simp
      · rw [lastFrom_append] at hlast
        have hlt := lt_lastFrom_of_ne_nil ((isValidFrom_append r σ ρ).mp hτ).2 hρnil
        rw [hlast] at hlt; exact False.elim (hp_irr hlt)
    exact (hsingle x₁ hx₁).trans (hsingle x₂ hx₂).symm

/-- Canonical trim `Q`-partition of `BranchSpace Q r` when `r` is a `≤`-minimum of `Q`. -/
noncomputable def branchPartition (Q : Type u) [Order.PosetOrder Q]
    (r : Q) (hr : ∀ q : Q, Order.PosetOrder.le r q) : PosetPartition (BranchSpace Q r) Q :=
  fullClosure (Z := rawBranchPartition Q r hr)
    (hasTrimBasis_iff.mpr fun f U hU hfU ↦
      let ⟨σ, hσ, S, hS, hfB, hBU⟩ := exists_basicClopen_subset f hU hfU
      ⟨lastFrom r σ, basicClopen r σ S hS, hfB, hBU,
        rawBranchPartition_isTrimSet_basicClopen r hr σ hσ S hS⟩)
    (allClean_iff.mpr fun _ hf ↦ by
      obtain ⟨_, σ, hσ, hl, hfeq⟩ := mem_support.mp hf; subst hl; subst hfeq
      exact isClean_iff.mpr ⟨lastFrom r σ, ⟨σ, hσ, rfl, rfl⟩, mem_trimTypeSet.mpr
        ⟨basicClopen r σ ∅ Set.finite_empty,
          mem_basicClopen_iff.mpr ⟨finBranch_apply.mpr List.prefix_rfl, by simp⟩,
          rawBranchPartition_isTrimSet_basicClopen r hr σ hσ ∅ Set.finite_empty⟩⟩)

/-- `branchPartition Q r hr` is a trim `Q`-partition of `BranchSpace Q r`. -/
theorem branchPartition_isTrim (Q : Type u) [Order.PosetOrder Q]
    (r : Q) (hr : ∀ q : Q, Order.PosetOrder.le r q) :
    (branchPartition Q r hr).IsTrim := fullClosure_isTrim _ _

/-- The whole compact space `⊤ : CompactOpens (BranchSpace Q r)` is `r`-trim for
`branchPartition Q r hr`. -/
theorem branchPartition_isTrimSet_top (Q : Type u) [Order.PosetOrder Q]
    (r : Q) (hr : ∀ q : Q, Order.PosetOrder.le r q) :
    (branchPartition Q r hr).IsTrimSet r ⊤ := by
  have htop : (⊤ : CompactOpens (BranchSpace Q r)) = basicClopen r [] ∅ Set.finite_empty :=
    SetLike.ext fun f ↦ by
      rw [← SetLike.mem_coe, ← SetLike.mem_coe, CompactOpens.coe_top, mem_basicClopen_iff]
      simp [f.root_true']
  rw [htop, branchPartition, fullClosure_isTrimSet_iff]
  exact rawBranchPartition_isTrimSet_basicClopen r hr [] trivial ∅ Set.finite_empty

/-- When `r` is irreflexive in `Q`, `(branchPartition Q r hr).part r` has cardinality `1`. -/
theorem branchPartition_ncard_part_root_of_mem_irreflexiveSet (Q : Type u) [Order.PosetOrder Q]
    (r : Q) (hr : ∀ q : Q, Order.PosetOrder.le r q)
    (hr_irr : r ∈ Order.PosetOrder.irreflexiveSet Q) :
    ((branchPartition Q r hr).part r).ncard = 1 := by
  simpa using (isTrimSet_iff_ncard_eq_one.mp (branchPartition_isTrimSet_top Q r hr)).2 hr_irr

end TreeModel

end BranchSpace

section ExistenceTheorems

private lemma exists_min_of_finset {P : Type u} [Order.PosetOrder P] :
    ∀ {s : Finset P}, s.Nonempty → ∃ m ∈ s, ∀ y ∈ s, Order.PosetOrder.le y m → y = m := by
  classical
  intro s; induction s using Finset.induction_on with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | insert a s _ ih =>
    intro _; by_cases hs : s.Nonempty
    · obtain ⟨m, hms, hmin⟩ := ih hs
      by_cases ham : Order.PosetOrder.le a m
      · refine ⟨a, Finset.mem_insert_self a s, fun y hy hya ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · rfl
        · have hym := hmin y hys (Order.PosetOrder.le_trans hya ham)
          exact hym.trans (Order.PosetOrder.le_antisymm (hym ▸ hya) ham)
      · refine ⟨m, Finset.mem_insert_of_mem hms, fun y hy hym ↦ ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hys
        · exact (ham hym).elim
        · exact hmin y hys hym
    · exact ⟨a, Finset.mem_insert_self a s, fun y hy _ ↦
        (Finset.mem_insert.mp hy).elim id fun hys ↦ (hs ⟨y, hys⟩).elim⟩

private lemma exists_mem_minElems_and_finite_below {P : Type u} [Order.PosetOrder P]
    {L : Set P} (hL_lower : Order.PosetOrder.IsLowerSet L)
    (hL_ff : L ⊆ Order.PosetOrder.finiteFoundationSet P) {q : P} (hq : q ∈ L) :
    (∃ m ∈ Order.PosetOrder.minElems L, Order.PosetOrder.le m q) ∧
      {m ∈ Order.PosetOrder.minElems L | Order.PosetOrder.le m q}.Finite := by
  obtain ⟨F, hF_fin, hF_sub, hF_cov⟩ := hL_ff hq
  have hF_L : F ⊆ L := fun x hx ↦
    let ⟨_, hy, hxy⟩ := hF_sub hx; hL_lower (Set.mem_singleton_iff.mp hy ▸ hxy) hq
  obtain ⟨x₀, hx₀, _⟩ := hF_cov (Order.PosetOrder.subset_lowerClosure {q} rfl)
  obtain ⟨m, hmF, hm_min⟩ := exists_min_of_finset (s := hF_fin.toFinset)
    ⟨x₀, hF_fin.mem_toFinset.mpr hx₀⟩
  have hmF' : m ∈ F := hF_fin.mem_toFinset.mp hmF
  have hmq : Order.PosetOrder.le m q :=
    let ⟨_, hy, hmy⟩ := hF_sub hmF'; Set.mem_singleton_iff.mp hy ▸ hmy
  refine ⟨⟨m, ⟨hF_L hmF', fun r _ hrm ↦ ?_⟩, hmq⟩, hF_fin.subset fun p ⟨hp_min, hpq⟩ ↦ ?_⟩
  · obtain ⟨y, hyF, hyr⟩ := hF_cov ⟨q, rfl, Order.PosetOrder.le_trans hrm hmq⟩
    have hym := hm_min y (hF_fin.mem_toFinset.mpr hyF) (Order.PosetOrder.le_trans hyr hrm)
    exact Order.PosetOrder.le_antisymm hrm (hym ▸ hyr)
  · obtain ⟨y, hyF, hyp⟩ := hF_cov ⟨q, rfl, hpq⟩
    exact hp_min.2 y (hF_L hyF) hyp ▸ hyF

private lemma finite_minElems_of_hasFiniteFoundation {P : Type u} [Order.PosetOrder P]
    {L : Set P} (hL_lower : Order.PosetOrder.IsLowerSet L)
    (hFF : Order.PosetOrder.HasFiniteFoundation L) : (Order.PosetOrder.minElems L).Finite := by
  obtain ⟨F, hF_fin, hF_sub, hF_cov⟩ := hFF
  refine hF_fin.subset fun m hm ↦ ?_
  obtain ⟨x, hxF, hxm⟩ := hF_cov (Order.PosetOrder.subset_lowerClosure L hm.1)
  obtain ⟨y, hyL, hxy⟩ := hF_sub hxF
  exact hm.2 x (hL_lower hxy hyL) hxm ▸ hxF

private inductive SummandIdx {P : Type u} [Order.PosetOrder P]
    (L : Set P) (f : P → ℕ) (S : Set P) : Type u
  | minIrr (p : ↥(Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P))
      (k : Fin (f p.1))
  | minRefl (p : ↥(Order.PosetOrder.minElems L \ Order.PosetOrder.irreflexiveSet P))
  | extra (s : ↥(S \ (Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P)))
  | outside (r : ↥Lᶜ) (k : ℕ)

private def summandRoot {P : Type u} [Order.PosetOrder P] {L : Set P} {f : P → ℕ} {S : Set P} :
    SummandIdx L f S → P
  | .minIrr p _ => p.1
  | .minRefl p => p.1
  | .extra s => s.1
  | .outside r _ => r.1

private lemma countable_summandIdx {P : Type u} [Order.PosetOrder P] [Countable P]
    (L : Set P) (f : P → ℕ) (S : Set P) : Countable (SummandIdx L f S) := by
  let enc : SummandIdx L f S → (P × ℕ) ⊕ (P ⊕ (P ⊕ (P × ℕ)))
    | .minIrr p k => Sum.inl (p.1, k.1)
    | .minRefl p => Sum.inr (Sum.inl p.1)
    | .extra s => Sum.inr (Sum.inr (Sum.inl s.1))
    | .outside r k => Sum.inr (Sum.inr (Sum.inr (r.1, k)))
  refine Function.Injective.countable (f := enc) fun i₁ i₂ h ↦ ?_
  cases i₁ <;> cases i₂ <;> simp only [enc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
    reduceCtorEq] at h
  · obtain ⟨hp, hk⟩ := h; cases Subtype.ext hp; cases Fin.ext hk; rfl
  · cases Subtype.ext h; rfl
  · cases Subtype.ext h; rfl
  · obtain ⟨hr, hk⟩ := h; cases Subtype.ext hr; cases hk; rfl

private lemma finite_summandIdx_of_subset {P : Type u} [Order.PosetOrder P]
    {L : Set P} {f : P → ℕ} {S : Set P} {A : Set P} (hAL : A ⊆ L)
    (hmin : (Order.PosetOrder.minElems L ∩ A).Finite) (hSA : (S ∩ A).Finite) :
    {i : SummandIdx L f S | summandRoot i ∈ A}.Finite := by
  let M₁ := Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P
  let M₂ := Order.PosetOrder.minElems L \ Order.PosetOrder.irreflexiveSet P
  have hf₁ : (⋃ (p : P) (hp : p ∈ M₁ ∩ A),
      Set.range fun k : Fin (f p) ↦ SummandIdx.minIrr (S := S) ⟨p, hp.1⟩ k).Finite :=
    (hmin.subset (t := M₁ ∩ A) fun _ h ↦ ⟨h.1.1, h.2⟩).biUnion' fun _ _ ↦ Set.finite_range _
  have hf₂ : (⋃ (p : P) (hp : p ∈ M₂ ∩ A),
      ({SummandIdx.minRefl (f := f) (S := S) ⟨p, hp.1⟩} : Set (SummandIdx L f S))).Finite :=
    (hmin.subset (t := M₂ ∩ A) fun _ h ↦ ⟨h.1.1, h.2⟩).biUnion' fun _ _ ↦ Set.finite_singleton _
  have hf₃ : (⋃ (s : P) (hs : s ∈ (S \ M₁) ∩ A),
      ({SummandIdx.extra (f := f) ⟨s, hs.1⟩} : Set (SummandIdx L f S))).Finite :=
    (hSA.subset (t := (S \ M₁) ∩ A) fun _ h ↦ ⟨h.1.1, h.2⟩).biUnion' fun _ _ ↦
      Set.finite_singleton _
  refine ((hf₁.union hf₂).union hf₃).subset fun i hi ↦ ?_
  cases i with
  | minIrr p k => exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨p.1, ⟨p.2, hi⟩, k, rfl⟩))
  | minRefl p => exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨p.1, ⟨p.2, hi⟩, rfl⟩))
  | extra s => exact Or.inr (Set.mem_iUnion₂.mpr ⟨s.1, ⟨s.2, hi⟩, rfl⟩)
  | outside r _ => exact False.elim (r.2 (hAL hi))

/-- General existence of a second-countable Boolean space `W : Type u` admitting a trim
`P`-partition `X` realizing a countable extended PO system `(P, L, f)`, parameterized by an
optional subset `S ⊆ L` controlling boundedness vs. unboundedness of `closure (X.partUnion L)`. -/
theorem exists_trim_partition_of_extended (P : Type u) [Order.PosetOrder P] [Countable P]
    (L : Set P) (hL_lower : Order.PosetOrder.IsLowerSet L)
    (hL_ff : L ⊆ Order.PosetOrder.finiteFoundationSet P) (f : P → ℕ)
    (hf : ∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P, 0 < f p)
    (S : Set P) (hS_sub : S ⊆ L)
    (hS_fin : ∀ q ∈ L, {s ∈ S | Order.PosetOrder.le s q}.Finite) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : IsBooleanSpace W) (_ : SecondCountableTopology W)
      (X : PosetPartition W P),
      X.IsTrim ∧
      (∀ p : P, IsCompact (closure (X.part p)) ↔ p ∈ L) ∧
      (∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P,
        (X.part p).ncard = f p) ∧
      (S = ∅ → Order.PosetOrder.HasFiniteFoundation L → IsCompact (closure (X.partUnion L))) ∧
      (S = ∅ → L = Set.univ → Order.PosetOrder.HasFiniteFoundation (Set.univ : Set P) →
        IsCompact (Set.univ : Set W)) ∧
      (S.Infinite → ¬ IsCompact (closure (X.partUnion L))) := by
  let ι := SummandIdx L f S
  have _ : Countable ι := countable_summandIdx L f S
  let Q : ι → Set P := fun i ↦ Order.PosetOrder.upperClosure {summandRoot i}
  have hupper : ∀ i : ι, Order.PosetOrder.IsUpperSet (Q i) :=
    fun _ ↦ Order.PosetOrder.isUpperSet_upperClosure _
  have hcover : (⋃ i : ι, Q i) = Set.univ := by
    ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q,
      Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff, exists_eq_left]
    by_cases hpL : p ∈ L
    · obtain ⟨⟨m, hm_min, hmp⟩, _⟩ := exists_mem_minElems_and_finite_below hL_lower hL_ff hpL
      by_cases hmirr : m ∈ Order.PosetOrder.irreflexiveSet P
      · exact ⟨.minIrr ⟨m, hm_min, hmirr⟩ ⟨0, hf m ⟨hm_min, hmirr⟩⟩, hmp⟩
      · exact ⟨.minRefl ⟨m, hm_min, hmirr⟩, hmp⟩
    · exact ⟨.outside ⟨p, hpL⟩ 0, Order.PosetOrder.le_refl p⟩
  let Y : ι → Type u := fun i ↦
    BranchSpace ↥(Q i) ⟨summandRoot i, Order.PosetOrder.subset_upperClosure _ rfl⟩
  let Z : ∀ i : ι, PosetPartition (Y i) ↥(Q i) := fun i ↦
    branchPartition ↥(Q i) ⟨summandRoot i, Order.PosetOrder.subset_upperClosure _ rfl⟩ fun q ↦ by
      rw [Order.PosetOrder.subtype_le_iff]; obtain ⟨_, hx, hle⟩ := q.2
      exact Set.mem_singleton_iff.mp hx ▸ hle
  let W := Σ i : ι, Y i
  let X : PosetPartition W P := sigma Q hupper hcover Z
  have hX_trim : X.IsTrim := sigma_isTrim hupper hcover fun _ ↦ branchPartition_isTrim _ _ _
  have hactive_L : {i : ι | (Q i ∩ L).Nonempty} = {i : ι | summandRoot i ∈ L} := by
    ext i; simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Q,
      Order.PosetOrder.mem_upperClosure, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨_, hle, hqL⟩ ↦ hL_lower hle hqL,
      fun hiL ↦ ⟨summandRoot i, Order.PosetOrder.le_refl _, hiL⟩⟩
  have hcomp_part : ∀ q : P, IsCompact (closure (X.part q)) ↔ q ∈ L := fun q ↦ by
    rw [← partUnion_singleton, sigma_isCompact_closure_partUnion_of_compactSpace]
    have hset : {i : ι | (Q i ∩ {q}).Nonempty} = {i : ι | Order.PosetOrder.le (summandRoot i) q} :=
      by ext i; simp [Q]
    rw [hset]
    refine ⟨fun hfin ↦ by_contra fun hqL ↦ ?_, fun hqL ↦ ?_⟩
    · have hinj : Function.Injective (fun k : ℕ ↦ (SummandIdx.outside ⟨q, hqL⟩ k : ι)) :=
        fun _ _ h ↦ by injection h
      exact Set.infinite_univ (hfin.preimage hinj.injOn |>.subset fun _ _ ↦
        Order.PosetOrder.le_refl q)
    · obtain ⟨_, hmin_fin⟩ := exists_mem_minElems_and_finite_below hL_lower hL_ff hqL
      let A := {x ∈ L | Order.PosetOrder.le x q}
      refine (finite_summandIdx_of_subset (A := A) (fun _ h ↦ h.1)
        (hmin_fin.subset (t := Order.PosetOrder.minElems L ∩ A) fun _ h ↦ ⟨h.1, h.2.2⟩)
        ((hS_fin q hqL).subset (t := S ∩ A) fun _ h ↦ ⟨h.1, h.2.2⟩)).subset fun _ hi ↦
          ⟨hL_lower hi hqL, hi⟩
  have hncard : ∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P,
      (X.part p).ncard = f p := fun p hp ↦ by
    let p₀ : ↥(Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P) := ⟨p, hp⟩
    let Qp : Set P := Order.PosetOrder.upperClosure {p}
    let rp : ↥Qp := ⟨p, Order.PosetOrder.subset_upperClosure _ rfl⟩
    have hrp_min : ∀ q : ↥Qp, Order.PosetOrder.le rp q := fun q ↦ by
      rw [Order.PosetOrder.subtype_le_iff]; obtain ⟨_, hx, hle⟩ := q.2
      change Order.PosetOrder.le p q.1; exact Set.mem_singleton_iff.mp hx ▸ hle
    have hcard1 := branchPartition_ncard_part_root_of_mem_irreflexiveSet ↥Qp rp hrp_min hp.2
    obtain ⟨w₀, hw₀_eq⟩ := Set.ncard_eq_one.mp hcard1
    have hw₀_mem : w₀ ∈ (branchPartition ↥Qp rp hrp_min).part rp := hw₀_eq ▸ Set.mem_singleton w₀
    let g : Fin (f p) → W := fun k ↦ ⟨.minIrr p₀ k, w₀⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦ by cases h; rfl
    have hpart_eq : X.part p = Set.range g := by
      ext ⟨i, y⟩; simp only [X, Set.mem_range, g]
      refine ⟨fun ⟨hpi, hyp⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · have hle : Order.PosetOrder.le (summandRoot i) p := by simpa [Q] using hpi
        cases i with
        | minIrr q k =>
          have hqeq : q = p₀ := Subtype.ext (hp.1.2 q.1 q.2.1.1 hle)
          subst hqeq
          have hyw : y = w₀ := Set.mem_singleton_iff.mp (hw₀_eq ▸ hyp)
          exact ⟨k, by subst hyw; rfl⟩
        | minRefl q => exact False.elim (q.2.2 (hp.1.2 q.1 q.2.1.1 hle ▸ hp.2))
        | extra s => exact False.elim (s.2.2 (hp.1.2 s.1 (hS_sub s.2.1) hle ▸ hp))
        | outside r _ => exact False.elim (r.2 (hL_lower hle hp.1.1))
      · cases hk; exact ⟨Order.PosetOrder.subset_upperClosure _ rfl, hw₀_mem⟩
    rw [hpart_eq, Set.ncard_range_of_injective hg_inj, Nat.card_fin]
  refine ⟨W, inferInstance, inferInstance, inferInstance, X, hX_trim, hcomp_part, hncard,
    fun hS0 hFF ↦ ?_, fun hS0 hLuniv hFF ↦ ?_, fun hSinf hcompL ↦ ?_⟩
  · rw [sigma_isCompact_closure_partUnion_of_compactSpace, hactive_L]
    exact finite_summandIdx_of_subset Set.Subset.rfl
      ((finite_minElems_of_hasFiniteFoundation hL_lower hFF).subset Set.inter_subset_left)
      (hS0 ▸ Set.finite_empty.subset Set.inter_subset_left)
  · rw [isCompact_sigma_iff]
    refine ⟨fun _ ↦ isCompact_univ, ?_⟩
    have hL_ff' : Order.PosetOrder.HasFiniteFoundation L := hLuniv ▸ hFF
    exact (finite_summandIdx_of_subset (A := L) Set.Subset.rfl
      ((finite_minElems_of_hasFiniteFoundation hL_lower hL_ff').subset Set.inter_subset_left)
      (hS0 ▸ Set.finite_empty.subset Set.inter_subset_left)).subset fun i _ ↦
        hLuniv.symm ▸ Set.mem_univ (summandRoot i)
  · have hfin_act : {i : ι | summandRoot i ∈ L}.Finite := by
      rwa [sigma_isCompact_closure_partUnion_of_compactSpace, hactive_L] at hcompL
    let M := Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P
    by_cases hSM : (S ∩ M).Infinite
    · exact hSM ((hfin_act.image summandRoot).subset fun p ⟨_, hpM⟩ ↦
        ⟨.minIrr ⟨p, hpM⟩ ⟨0, hf p hpM⟩, hpM.1.1, rfl⟩)
    · have hSdiff : (S \ M).Infinite := fun hfd ↦
        hSinf ((Set.inter_union_sdiff S M) ▸ (Set.not_infinite.mp hSM).union hfd)
      exact hSdiff ((hfin_act.image summandRoot).subset fun s hs ↦
        ⟨.extra ⟨s, hs⟩, hS_sub hs.1, rfl⟩)

/-- Existence of a second-countable Boolean space `W : Type u` admitting a trim `P`-partition with
prescribed compact-closure lower set `L ⊆ P_Δ` and discrete minimal cardinalities `f`, which is
bounded (`closure (X.partUnion L)` compact) whenever `HasFiniteFoundation L` holds. -/
theorem exists_bounded_trim_partition (P : Type u) [Order.PosetOrder P] [Countable P]
    (L : Set P) (hL_lower : Order.PosetOrder.IsLowerSet L)
    (hL_ff : L ⊆ Order.PosetOrder.finiteFoundationSet P) (f : P → ℕ)
    (hf : ∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P, 0 < f p) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : IsBooleanSpace W) (_ : SecondCountableTopology W)
      (X : PosetPartition W P),
      X.IsTrim ∧
      (∀ p : P, IsCompact (closure (X.part p)) ↔ p ∈ L) ∧
      (∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P,
        (X.part p).ncard = f p) ∧
      (Order.PosetOrder.HasFiniteFoundation L → IsCompact (closure (X.partUnion L))) := by
  obtain ⟨W, instT, instB, instS, X, htrim, hcomp, hncard, hbnd, _, _⟩ :=
    exists_trim_partition_of_extended P L hL_lower hL_ff f hf ∅ (Set.empty_subset L)
      (fun _ _ ↦ Set.finite_empty.subset fun _ h ↦ h.1)
  exact ⟨W, instT, instB, instS, X, htrim, hcomp, hncard, hbnd rfl⟩

/-- When `P` is countable and admits a finite foundation, there exists a compact second-countable
Boolean space `W : Type u` admitting a trim `P`-partition with prescribed discrete minimal
cardinalities `f`. -/
theorem exists_compact_trim_partition (P : Type u) [Order.PosetOrder P] [Countable P]
    (hP_ff : Order.PosetOrder.HasFiniteFoundation (Set.univ : Set P)) (f : P → ℕ)
    (hf : ∀ p ∈ Order.PosetOrder.minElems (Set.univ : Set P) ∩
      Order.PosetOrder.irreflexiveSet P, 0 < f p) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : IsBooleanSpace W)
      (_ : SecondCountableTopology W) (X : PosetPartition W P),
      X.IsTrim ∧
      ∀ p ∈ Order.PosetOrder.minElems (Set.univ : Set P) ∩ Order.PosetOrder.irreflexiveSet P,
        (X.part p).ncard = f p := by
  have huniv_ff : (Set.univ : Set P) ⊆ Order.PosetOrder.finiteFoundationSet P := fun p _ ↦ by
    obtain ⟨F, hF_fin, _, hF_cov⟩ := hP_ff
    refine ⟨{x ∈ F | Order.PosetOrder.le x p}, hF_fin.subset fun _ h ↦ h.1,
      fun _ h ↦ ⟨p, rfl, h.2⟩, fun q ⟨_, hq, hqp⟩ ↦ ?_⟩
    subst hq; obtain ⟨x, hxF, hxq⟩ := hF_cov ⟨q, trivial, Order.PosetOrder.le_refl q⟩
    exact ⟨x, ⟨hxF, Order.PosetOrder.le_trans hxq hqp⟩, hxq⟩
  obtain ⟨W, instT, instB, instS, X, htrim, _, hncard, _, hcompW, _⟩ :=
    exists_trim_partition_of_extended P Set.univ (fun _ _ _ _ ↦ trivial) huniv_ff f hf ∅
      (Set.empty_subset _) (fun _ _ ↦ Set.finite_empty.subset fun _ h ↦ h.1)
  have _ : CompactSpace W := ⟨hcompW rfl rfl hP_ff⟩
  exact ⟨W, instT, inferInstance, instB, instS, X, htrim, hncard⟩

/-- Existence of a second-countable Boolean space `W : Type u` admitting an unbounded trim
`(P, L, f)`-partition (`¬ IsCompact (closure (X.partUnion L))`) whenever `L` contains an infinite
subset `S` with finite principal intersections `{s ∈ S | le s q}` for all `q ∈ L`. -/
theorem exists_unbounded_trim_partition (P : Type u) [Order.PosetOrder P] [Countable P]
    (L : Set P) (hL_lower : Order.PosetOrder.IsLowerSet L)
    (hL_ff : L ⊆ Order.PosetOrder.finiteFoundationSet P) (f : P → ℕ)
    (hf : ∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P, 0 < f p)
    (S : Set P) (hS_sub : S ⊆ L) (hS_fin : ∀ q ∈ L, {s ∈ S | Order.PosetOrder.le s q}.Finite)
    (hS_inf : S.Infinite) :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : IsBooleanSpace W) (_ : SecondCountableTopology W)
      (X : PosetPartition W P),
      X.IsTrim ∧
      (∀ p : P, IsCompact (closure (X.part p)) ↔ p ∈ L) ∧
      (∀ p ∈ Order.PosetOrder.minElems L ∩ Order.PosetOrder.irreflexiveSet P,
        (X.part p).ncard = f p) ∧
      ¬ IsCompact (closure (X.partUnion L)) := by
  obtain ⟨W, instT, instB, instS, X, htrim, hcomp, hncard, _, _, hunbnd⟩ :=
    exists_trim_partition_of_extended P L hL_lower hL_ff f hf S hS_sub hS_fin
  exact ⟨W, instT, instB, instS, X, htrim, hcomp, hncard, hunbnd hS_inf⟩

/-- Every countable partially ordered system `P : Type u` admits a second-countable Boolean space
`W : Type u` equipped with a trim `P`-partition. -/
theorem exists_trim_partition (P : Type u) [Order.PosetOrder P] [Countable P] :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : IsBooleanSpace W) (_ : SecondCountableTopology W)
      (X : PosetPartition W P), X.IsTrim := by
  obtain ⟨W, instT, instB, instS, X, htrim, _, _, _⟩ :=
    exists_bounded_trim_partition P ∅ (fun _ _ _ h ↦ False.elim h) (Set.empty_subset _)
      (fun _ ↦ 1) (fun _ h ↦ False.elim h.1.1)
  exact ⟨W, instT, instB, instS, X, htrim⟩

/-- Concrete witness: an infinite countable PO system `P` with finite foundation `L = Set.univ`
admitting both a bounded (compact) trim `P`-partition `X₁` and an unbounded trim `P`-partition
`X₂` having identical compact-closure parts (`∀ p, IsCompact (closure (part p))`) and identical
discrete minimal part cardinalities (`ncard = 1`). -/
theorem exists_bounded_and_unbounded_trim_partitions_same_invariants :
    ∃ (P : Type) (instP : Order.PosetOrder P) (_ : Countable P)
      (W₁ : Type) (_ : TopologicalSpace W₁) (_ : IsBooleanSpace W₁)
      (_ : SecondCountableTopology W₁) (X₁ : @PosetPartition W₁ P _ instP)
      (W₂ : Type) (_ : TopologicalSpace W₂) (_ : IsBooleanSpace W₂)
      (_ : SecondCountableTopology W₂) (X₂ : @PosetPartition W₂ P _ instP),
      @IsTrim W₁ P _ instP X₁ ∧ @IsTrim W₂ P _ instP X₂ ∧
      (∀ p : P, IsCompact (closure (X₁.part p))) ∧
      (∀ p : P, IsCompact (closure (X₂.part p))) ∧
      IsCompact (closure (@partUnion W₁ P _ instP X₁ Set.univ)) ∧
      ¬ IsCompact (closure (@partUnion W₂ P _ instP X₂ Set.univ)) := by
  let instP : Order.PosetOrder (Option ℕ) :=
    { lt := fun x y ↦ x = none ∧ ∃ n : ℕ, y = some n
      lt_trans := fun ⟨_, _, h₁⟩ ⟨h₂, _⟩ ↦ by simp [h₁] at h₂
      lt_antisymm := fun ⟨hx, _⟩ ⟨_, _, h⟩ ↦ by simp [hx] at h }
  let _ : Order.PosetOrder (Option ℕ) := instP
  have hle_none : ∀ x : Option ℕ, Order.PosetOrder.le none x := fun x ↦ by
    cases x with
    | none => exact Or.inr rfl
    | some n => exact Or.inl ⟨rfl, n, rfl⟩
  have hFF : Order.PosetOrder.HasFiniteFoundation (Set.univ : Set (Option ℕ)) :=
    ⟨{none}, Set.finite_singleton none,
      fun _ _ ↦ Order.PosetOrder.subset_lowerClosure Set.univ trivial,
      fun x _ ↦ ⟨none, rfl, hle_none x⟩⟩
  have huniv_ff : (Set.univ : Set (Option ℕ)) ⊆ Order.PosetOrder.finiteFoundationSet (Option ℕ) :=
    fun p _ ↦ ⟨{none}, Set.finite_singleton none,
      fun _ h ↦ ⟨p, rfl, Set.mem_singleton_iff.mp h ▸ hle_none p⟩,
      fun q _ ↦ ⟨none, rfl, hle_none q⟩⟩
  obtain ⟨W₁, t₁, b₁, s₁, X₁, htr₁, hcp₁, _, hbnd₁⟩ :=
    exists_bounded_trim_partition (Option ℕ) Set.univ (fun _ _ _ _ ↦ trivial) huniv_ff
      (fun _ ↦ 1) (fun _ _ ↦ Nat.zero_lt_one)
  let S : Set (Option ℕ) := Set.range Option.some
  have hS_fin : ∀ q ∈ (Set.univ : Set (Option ℕ)),
      {s ∈ S | Order.PosetOrder.le s q}.Finite := fun q _ ↦ by
    cases q with
    | none =>
      refine Set.finite_empty.subset fun _ ⟨⟨_, hn⟩, hle⟩ ↦ ?_
      subst hn; rcases hle with ⟨h, _⟩ | h <;> simp at h
    | some m =>
      refine (Set.finite_singleton (some m)).subset fun _ ⟨⟨_, hn⟩, hle⟩ ↦ ?_
      subst hn; rcases hle with ⟨h, _⟩ | h
      · simp at h
      · exact h
  have hS_inf : S.Infinite := Set.infinite_range_of_injective fun _ _ h ↦ Option.some.inj h
  obtain ⟨W₂, t₂, b₂, s₂, X₂, htr₂, hcp₂, _, hunbnd₂⟩ :=
    exists_unbounded_trim_partition (Option ℕ) Set.univ (fun _ _ _ _ ↦ trivial) huniv_ff
      (fun _ ↦ 1) (fun _ _ ↦ Nat.zero_lt_one) S (Set.subset_univ _) hS_fin hS_inf
  exact ⟨Option ℕ, instP, inferInstance, W₁, t₁, b₁, s₁, X₁, W₂, t₂, b₂, s₂, X₂,
    htr₁, htr₂, fun p ↦ (hcp₁ p).mpr trivial, fun p ↦ (hcp₂ p).mpr trivial,
    hbnd₁ hFF, hunbnd₂⟩

end ExistenceTheorems

end PosetPartition

end TopologicalSpace
