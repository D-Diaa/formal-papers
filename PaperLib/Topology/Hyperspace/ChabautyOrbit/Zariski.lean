module

public import PaperLib.Topology.Hyperspace.ChabautyOrbit.Cotoral
public import PaperLib.Topology.Sets.SpecializationClosure.Defs

/-!
# Zariski Topology on the Chabauty Orbit Space and Dominated Block Partitions

This module defines the **cotoral specialization closure** $\Lambda_{\mathrm{ct}}$, the
**Zariski topology** `zariskiTopology` on `TopologicalGroup.ChabautyOrbitSpace G`, the
finite-Weyl dominated **block** predicate `IsBlockDominatedBy`, and **finite dominated block
partitions** `AdmitsBlockPartition`.

## Main declarations

- `TopologicalGroup.ChabautyOrbitSpace.cotoralClosure`,
  `TopologicalGroup.ChabautyOrbitSpace.cotoralClosure_idem`,
  `TopologicalGroup.ChabautyOrbitSpace.isClosed_cotoralClosure_singleton`.
- `TopologicalGroup.ChabautyOrbitSpace.IsZariskiClosed`,
  `TopologicalGroup.ChabautyOrbitSpace.zariskiTopology`,
  `TopologicalGroup.ChabautyOrbitSpace.compactSpace_zariskiTopology`,
  `TopologicalGroup.ChabautyOrbitSpace.specializes_zariskiTopology_iff`,
  `TopologicalGroup.ChabautyOrbitSpace.cotoralClosure_eq_specializationClosure_zariski`,
  `TopologicalGroup.ChabautyOrbitSpace.t0Space_zariskiTopology`,
  `TopologicalGroup.ChabautyOrbitSpace.continuous_mapIncl_zariskiTopology`.
- `TopologicalGroup.ChabautyOrbitSpace.IsZariskiClopen`,
  `TopologicalGroup.ChabautyOrbitSpace.IsFiniteWeylSet`,
  `TopologicalGroup.ChabautyOrbitSpace.IsBlockDominatedBy`,
  `TopologicalGroup.ChabautyOrbitSpace.isBlockDominatedBy_iff_nhds_inter`,
  `TopologicalGroup.ChabautyOrbitSpace.IsBlockPartition`,
  `TopologicalGroup.ChabautyOrbitSpace.AdmitsBlockPartition`,
  `TopologicalGroup.ChabautyOrbitSpace.isCotoralClass_iff_eq_of_finite`,
  `TopologicalGroup.ChabautyOrbitSpace.zariskiTopology_eq_bot_of_finite`,
  `TopologicalGroup.ChabautyOrbitSpace.admitsBlockPartition_of_finite`.
-/

@[expose] public section

open Filter Function Set Topology

namespace TopologicalGroup.ChabautyOrbitSpace

section ZariskiAndBlocks

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The **cotoral specialization closure** $\Lambda_{\mathrm{ct}}(S) = \{x \in \mathfrak{X}_G \mid
\exists y \in S,\, x \le_{\mathrm{ct}} y\}$ of a subset $S \subseteq \mathfrak{X}_G$. -/
def cotoralClosure (S : Set (ChabautyOrbitSpace G)) : Set (ChabautyOrbitSpace G) :=
  {x | ∃ y ∈ S, IsCotoralClass x y}

/-- Definitional unfolding of `ChabautyOrbitSpace.cotoralClosure`. -/
theorem cotoralClosure_def (S : Set (ChabautyOrbitSpace G)) :
    cotoralClosure S = {x | ∃ y ∈ S, IsCotoralClass x y} := rfl

@[simp, grind =] theorem mem_cotoralClosure_iff {S : Set (ChabautyOrbitSpace G)}
    {x : ChabautyOrbitSpace G} :
    x ∈ cotoralClosure S ↔ ∃ y ∈ S, IsCotoralClass x y := Iff.rfl

/-- Every subset is contained in its cotoral specialization closure. -/
theorem subset_cotoralClosure {S : Set (ChabautyOrbitSpace G)} : S ⊆ cotoralClosure S :=
  fun x hx ↦ ⟨x, hx, IsCotoralClass.refl x⟩

@[simp] theorem cotoralClosure_empty :
    cotoralClosure (∅ : Set (ChabautyOrbitSpace G)) = ∅ := by
  ext x; simp

@[simp] theorem cotoralClosure_univ :
    cotoralClosure (Set.univ : Set (ChabautyOrbitSpace G)) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ subset_cotoralClosure (mem_univ x)

/-- Monotonicity of `cotoralClosure`. -/
@[gcongr, mono] theorem cotoralClosure_mono :
    Monotone (cotoralClosure : Set (ChabautyOrbitSpace G) → Set (ChabautyOrbitSpace G)) :=
  fun _ _ h _ ⟨y, hy, hxy⟩ ↦ ⟨y, h hy, hxy⟩

@[simp] theorem cotoralClosure_union (S₁ S₂ : Set (ChabautyOrbitSpace G)) :
    cotoralClosure (S₁ ∪ S₂) = cotoralClosure S₁ ∪ cotoralClosure S₂ := by
  ext x; simp [or_and_right, exists_or]

@[simp] theorem cotoralClosure_iUnion {ι : Sort*} (S : ι → Set (ChabautyOrbitSpace G)) :
    cotoralClosure (⋃ i, S i) = ⋃ i, cotoralClosure (S i) := by
  ext x; simp only [mem_cotoralClosure_iff, mem_iUnion]
  exact ⟨fun ⟨y, ⟨i, hy⟩, hxy⟩ ↦ ⟨i, y, hy, hxy⟩, fun ⟨i, y, hy, hxy⟩ ↦ ⟨y, ⟨i, hy⟩, hxy⟩⟩

/-- Idempotence of `cotoralClosure` when `G` is compact. -/
@[simp] theorem cotoralClosure_idem [CompactSpace G] (S : Set (ChabautyOrbitSpace G)) :
    cotoralClosure (cotoralClosure S) = cotoralClosure S :=
  Subset.antisymm (fun _ ⟨_, ⟨z, hzS, hyz⟩, hxy⟩ ↦ ⟨z, hzS, hxy.trans hyz⟩)
    subset_cotoralClosure

/-- Characterization of sets equal to their cotoral specialization closure. -/
theorem cotoralClosure_eq_self_iff {S : Set (ChabautyOrbitSpace G)} :
    cotoralClosure S = S ↔ ∀ x y, IsCotoralClass x y → y ∈ S → x ∈ S :=
  ⟨fun h _ y hxy hy ↦ h ▸ ⟨y, hy, hxy⟩,
    fun h ↦ Subset.antisymm (fun x ⟨y, hy, hxy⟩ ↦ h x y hxy hy) subset_cotoralClosure⟩

/-- For any compact topological group `G` and any point `y : ChabautyOrbitSpace G`, the singleton
cotoral closure `cotoralClosure {y}` is $h$-closed in `ChabautyOrbitSpace G`. -/
theorem isClosed_cotoralClosure_singleton [CompactSpace G] (y : ChabautyOrbitSpace G) :
    IsClosed (cotoralClosure ({y} : Set (ChabautyOrbitSpace G))) := by
  induction y using ChabautyOrbitSpace.ind with | h H =>
  have himg : cotoralClosure ({mk H} : Set (ChabautyOrbitSpace G)) =
      mk '' {K : ChabautySubgroups G | K.IsCotoral H} := by
    ext x
    simp only [mem_cotoralClosure_iff, mem_singleton_iff, exists_eq_left, mem_image,
      Set.mem_ofPred_eq]
    induction x using ChabautyOrbitSpace.ind with | h K =>
    rw [isCotoralClass_mk_iff]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g • K, hg, mk_smul g K⟩
    · rintro ⟨K', hK', hmk⟩
      obtain ⟨g, rfl⟩ := mk_eq_mk_iff_exists_smul.mp hmk.symm
      exact ⟨g, hK'⟩
  rw [himg]
  exact isClosedMap_mk _ (ChabautySubgroups.isClosed_setOf_isCotoral_right H)

/-- A subset `F ⊆ ChabautyOrbitSpace G` is **Zariski closed** if it is closed in the Chabauty
orbit ($h$-)topology and downward-closed under cotoral specialization. -/
def IsZariskiClosed (F : Set (ChabautyOrbitSpace G)) : Prop :=
  IsClosed F ∧ ∀ x y, IsCotoralClass x y → y ∈ F → x ∈ F

/-- Definitional unfolding of `ChabautyOrbitSpace.IsZariskiClosed`. -/
theorem isZariskiClosed_def (F : Set (ChabautyOrbitSpace G)) :
    IsZariskiClosed F = (IsClosed F ∧ ∀ x y, IsCotoralClass x y → y ∈ F → x ∈ F) := rfl

@[simp, grind =] theorem isZariskiClosed_iff {F : Set (ChabautyOrbitSpace G)} :
    IsZariskiClosed F ↔ IsClosed F ∧ ∀ x y, IsCotoralClass x y → y ∈ F → x ∈ F := Iff.rfl

/-- Characterization of `IsZariskiClosed` via $h$-closedness and `cotoralClosure F = F`. -/
theorem isZariskiClosed_iff_isClosed_and_cotoralClosure_eq {F : Set (ChabautyOrbitSpace G)} :
    IsZariskiClosed F ↔ IsClosed F ∧ cotoralClosure F = F := by
  rw [isZariskiClosed_iff, cotoralClosure_eq_self_iff]

/-- Every Zariski-closed set is $h$-closed. -/
theorem IsZariskiClosed.isClosed {F : Set (ChabautyOrbitSpace G)} (hF : IsZariskiClosed F) :
    IsClosed F := hF.1

/-- Every Zariski-closed set equals its own cotoral specialization closure. -/
theorem IsZariskiClosed.cotoralClosure_eq {F : Set (ChabautyOrbitSpace G)}
    (hF : IsZariskiClosed F) : cotoralClosure F = F :=
  (isZariskiClosed_iff_isClosed_and_cotoralClosure_eq.mp hF).2

/-- The empty set is Zariski closed. -/
theorem isZariskiClosed_empty : IsZariskiClosed (∅ : Set (ChabautyOrbitSpace G)) :=
  ⟨isClosed_empty, fun _ _ _ h ↦ h⟩

/-- The whole orbit space `Set.univ` is Zariski closed. -/
theorem isZariskiClosed_univ : IsZariskiClosed (Set.univ : Set (ChabautyOrbitSpace G)) :=
  ⟨isClosed_univ, fun _ _ _ _ ↦ mem_univ _⟩

/-- Finite unions of Zariski-closed sets are Zariski closed. -/
theorem IsZariskiClosed.union {F₁ F₂ : Set (ChabautyOrbitSpace G)}
    (h₁ : IsZariskiClosed F₁) (h₂ : IsZariskiClosed F₂) : IsZariskiClosed (F₁ ∪ F₂) :=
  ⟨h₁.1.union h₂.1, fun x y hxy hy ↦
    hy.elim (fun hy₁ ↦ Or.inl (h₁.2 x y hxy hy₁)) (fun hy₂ ↦ Or.inr (h₂.2 x y hxy hy₂))⟩

/-- Arbitrary intersections of Zariski-closed sets are Zariski closed. -/
theorem isZariskiClosed_sInter {𝒮 : Set (Set (ChabautyOrbitSpace G))}
    (h𝒮 : ∀ F ∈ 𝒮, IsZariskiClosed F) : IsZariskiClosed (⋂₀ 𝒮) :=
  ⟨isClosed_sInter fun F hF ↦ (h𝒮 F hF).1,
    fun x y hxy hy F hF ↦ (h𝒮 F hF).2 x y hxy (hy F hF)⟩

/-- Indexed intersections of Zariski-closed sets are Zariski closed. -/
theorem isZariskiClosed_iInter {ι : Sort*} {F : ι → Set (ChabautyOrbitSpace G)}
    (hF : ∀ i, IsZariskiClosed (F i)) : IsZariskiClosed (⋂ i, F i) := by
  rw [← sInter_range]
  exact isZariskiClosed_sInter (by rintro _ ⟨i, rfl⟩; exact hF i)

variable (G) in
/-- The **Zariski topology** on `ChabautyOrbitSpace G`, whose closed sets are the $h$-closed
subsets closed under cotoral specialization (`IsZariskiClosed`). -/
@[instance_reducible] def zariskiTopology : TopologicalSpace (ChabautyOrbitSpace G) :=
  TopologicalSpace.ofClosed {F | IsZariskiClosed F}
    isZariskiClosed_empty
    (fun _ h ↦ isZariskiClosed_sInter h)
    (fun _ h₁ _ h₂ ↦ h₁.union h₂)

@[simp] theorem isClosed_zariskiTopology_iff {F : Set (ChabautyOrbitSpace G)} :
    @IsClosed _ (zariskiTopology G) F ↔ IsZariskiClosed F :=
  ⟨fun h ↦ by
      have h' := @IsClosed.isOpen_compl _ (zariskiTopology G) F h
      change IsZariskiClosed Fᶜᶜ at h'
      rwa [compl_compl] at h',
    fun h ↦ @IsClosed.mk _ (zariskiTopology G) F
      (by change IsZariskiClosed Fᶜᶜ; rwa [compl_compl])⟩

@[simp] theorem isOpen_zariskiTopology_iff {U : Set (ChabautyOrbitSpace G)} :
    @IsOpen _ (zariskiTopology G) U ↔ IsOpen U ∧ ∀ x y, IsCotoralClass x y → x ∈ U → y ∈ U := by
  rw [← @isClosed_compl_iff _ (zariskiTopology G), isClosed_zariskiTopology_iff,
    isZariskiClosed_iff, isClosed_compl_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h x y hxy hx ↦ by_contra fun hy ↦ h x y hxy hy hx,
      fun h x y hxy hy hx ↦ hy (h x y hxy hx)⟩

/-- The Chabauty orbit ($h$-)topology is finer than `zariskiTopology G`. -/
theorem quotientTopology_le_zariskiTopology :
    (inferInstance : TopologicalSpace (ChabautyOrbitSpace G)) ≤ zariskiTopology G := by
  intro U hU
  exact (isOpen_zariskiTopology_iff.mp hU).1

/-- The identity map from the $h$-topology to `zariskiTopology G` is continuous. -/
theorem continuous_id_zariskiTopology :
    @Continuous _ _ inferInstance (zariskiTopology G) id :=
  continuous_id_iff_le.mpr quotientTopology_le_zariskiTopology

/-- When `G` is compact, `zariskiTopology G` is compact. -/
theorem compactSpace_zariskiTopology [CompactSpace G] :
    @CompactSpace (ChabautyOrbitSpace G) (zariskiTopology G) :=
  @CompactSpace.mk (ChabautyOrbitSpace G) (zariskiTopology G)
    ((Set.image_univ.trans Set.range_id) ▸
      @IsCompact.image (ChabautyOrbitSpace G) (ChabautyOrbitSpace G)
        inferInstance (zariskiTopology G) Set.univ id
        (@isCompact_univ (ChabautyOrbitSpace G) inferInstance inferInstance)
        continuous_id_zariskiTopology)

/-- When `G` is compact, `cotoralClosure {y}` is Zariski-closed. -/
theorem isZariskiClosed_cotoralClosure_singleton [CompactSpace G] (y : ChabautyOrbitSpace G) :
    IsZariskiClosed (cotoralClosure ({y} : Set (ChabautyOrbitSpace G))) :=
  ⟨isClosed_cotoralClosure_singleton y, fun _ b hab ⟨_, hw, hbw⟩ ↦ by
    rw [mem_singleton_iff] at hw
    exact ⟨y, rfl, hab.trans (hw ▸ hbw)⟩⟩

/-- When `G` is compact, the Zariski closure of `{y}` is `cotoralClosure {y}`. -/
theorem closure_singleton_zariskiTopology [CompactSpace G] (y : ChabautyOrbitSpace G) :
    @closure _ (zariskiTopology G) ({y} : Set (ChabautyOrbitSpace G)) = cotoralClosure {y} := by
  refine Subset.antisymm ?_ ?_
  · refine @closure_minimal _ (zariskiTopology G) _ _ subset_cotoralClosure ?_
    rw [isClosed_zariskiTopology_iff]
    exact isZariskiClosed_cotoralClosure_singleton y
  · intro x hx
    rw [mem_cotoralClosure_iff] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    rw [mem_singleton_iff] at hw
    refine @mem_closure_iff _ (zariskiTopology G) _ _ |>.mpr fun U hU hxU ↦ ?_
    exact ⟨y, (isOpen_zariskiTopology_iff.mp hU).2 x y (hw ▸ hxw) hxU, rfl⟩

/-- When `G` is compact, Zariski specialization `y ⤳ x` coincides with `IsCotoralClass x y`. -/
theorem specializes_zariskiTopology_iff [CompactSpace G] (y x : ChabautyOrbitSpace G) :
    @Specializes _ (zariskiTopology G) y x ↔ IsCotoralClass x y := by
  rw [@specializes_iff_mem_closure _ (zariskiTopology G), closure_singleton_zariskiTopology,
    mem_cotoralClosure_iff]
  simp

/-- When `G` is compact, `cotoralClosure S` coincides with
`PaperLib.TopologicalSpace.specializationClosure S` with respect to `zariskiTopology G`. -/
theorem cotoralClosure_eq_specializationClosure_zariski [CompactSpace G]
    (S : Set (ChabautyOrbitSpace G)) :
    cotoralClosure S =
      @PaperLib.TopologicalSpace.specializationClosure _ (zariskiTopology G) S := by
  ext x
  simp only [mem_cotoralClosure_iff,
    @PaperLib.TopologicalSpace.mem_specializationClosure_iff _ (zariskiTopology G),
    specializes_zariskiTopology_iff]

/-- When `G` is compact, `zariskiTopology G` is $T_0$. -/
theorem t0Space_zariskiTopology [CompactSpace G] :
    @T0Space (ChabautyOrbitSpace G) (zariskiTopology G) := by
  rw [@t0Space_iff_inseparable _ (zariskiTopology G)]
  intro x y hxy
  have h1 := @Inseparable.specializes _ (zariskiTopology G) _ _ hxy
  have h2 := @Inseparable.specializes' _ (zariskiTopology G) _ _ hxy
  rw [specializes_zariskiTopology_iff] at h1 h2
  exact IsCotoralClass.antisymm h2 h1

/-- The fusion map `ChabautyOrbitSpace.mapIncl H` is continuous with respect to the Zariski
topologies on `ChabautyOrbitSpace H.toSubgroup` and `ChabautyOrbitSpace G`. -/
theorem continuous_mapIncl_zariskiTopology (H : ClosedSubgroup G) :
    @Continuous _ _ (zariskiTopology H.toSubgroup) (zariskiTopology G) (mapIncl H) := by
  rw [@continuous_iff_isClosed _ _ (zariskiTopology H.toSubgroup) (zariskiTopology G)]
  intro F hF
  rw [isClosed_zariskiTopology_iff, isZariskiClosed_iff] at hF ⊢
  exact ⟨hF.1.preimage (continuous_mapIncl H), fun x y hxy hy ↦
    hF.2 (mapIncl H x) (mapIncl H y) (hxy.mapIncl H) hy⟩

/-- A subset `B ⊆ ChabautyOrbitSpace G` is **Zariski clopen** if both `B` and `Bᶜ` are Zariski
closed. -/
def IsZariskiClopen (B : Set (ChabautyOrbitSpace G)) : Prop :=
  IsZariskiClosed B ∧ IsZariskiClosed Bᶜ

/-- Definitional unfolding of `ChabautyOrbitSpace.IsZariskiClopen`. -/
theorem isZariskiClopen_def (B : Set (ChabautyOrbitSpace G)) :
    IsZariskiClopen B = (IsZariskiClosed B ∧ IsZariskiClosed Bᶜ) := rfl

/-- Characterization of `IsZariskiClopen`: $h$-clopen and invariant under cotoral equivalence. -/
theorem isZariskiClopen_iff {B : Set (ChabautyOrbitSpace G)} :
    IsZariskiClopen B ↔ IsClopen B ∧ ∀ x y, IsCotoralClass x y → (x ∈ B ↔ y ∈ B) := by
  rw [isZariskiClopen_def, isZariskiClosed_iff, isZariskiClosed_iff]
  refine ⟨fun ⟨⟨hB, hc1⟩, ⟨hBc, hc2⟩⟩ ↦
      ⟨⟨hB, by simpa using hBc.isOpen_compl⟩, fun x y hxy ↦
        ⟨fun hx ↦ by_contra fun hy ↦ hc2 x y hxy hy hx, fun hy ↦ hc1 x y hxy hy⟩⟩,
    fun ⟨hB_clopen, hiff⟩ ↦
      ⟨⟨hB_clopen.isClosed, fun x y hxy hy ↦ (hiff x y hxy).mpr hy⟩,
       ⟨hB_clopen.isOpen.isClosed_compl, fun x y hxy hy hx ↦ hy ((hiff x y hxy).mp hx)⟩⟩⟩

/-- Equivalence between `IsZariskiClopen B` and clopenness in `zariskiTopology G`. -/
theorem isZariskiClopen_iff_isClopen_zariskiTopology {B : Set (ChabautyOrbitSpace G)} :
    IsZariskiClopen B ↔ @IsClopen _ (zariskiTopology G) B :=
  ⟨fun hB ↦ ⟨isClosed_zariskiTopology_iff.mpr hB.1, hB.2⟩,
    fun hB ↦ ⟨isClosed_zariskiTopology_iff.mp hB.1, hB.2⟩⟩

/-- The empty set is Zariski clopen. -/
theorem isZariskiClopen_empty : IsZariskiClopen (∅ : Set (ChabautyOrbitSpace G)) :=
  ⟨isZariskiClosed_empty, by simp⟩

/-- The full space `Set.univ` is Zariski clopen. -/
theorem isZariskiClopen_univ : IsZariskiClopen (Set.univ : Set (ChabautyOrbitSpace G)) :=
  ⟨isZariskiClosed_univ, by simp⟩

/-- Complements of Zariski-clopen sets are Zariski clopen. -/
theorem IsZariskiClopen.compl {B : Set (ChabautyOrbitSpace G)} (hB : IsZariskiClopen B) :
    IsZariskiClopen Bᶜ :=
  ⟨hB.2, by rw [compl_compl]; exact hB.1⟩

/-- Intersections of Zariski-clopen sets are Zariski clopen. -/
theorem IsZariskiClopen.inter {B₁ B₂ : Set (ChabautyOrbitSpace G)}
    (h₁ : IsZariskiClopen B₁) (h₂ : IsZariskiClopen B₂) : IsZariskiClopen (B₁ ∩ B₂) := by
  rw [isZariskiClopen_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.inter h₂.1, fun x y hxy ↦ and_congr (h₁.2 x y hxy) (h₂.2 x y hxy)⟩

/-- Unions of Zariski-clopen sets are Zariski clopen. -/
theorem IsZariskiClopen.union {B₁ B₂ : Set (ChabautyOrbitSpace G)}
    (h₁ : IsZariskiClopen B₁) (h₂ : IsZariskiClopen B₂) : IsZariskiClopen (B₁ ∪ B₂) := by
  rw [isZariskiClopen_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.union h₂.1, fun x y hxy ↦ or_congr (h₁.2 x y hxy) (h₂.2 x y hxy)⟩

/-- Set differences of Zariski-clopen sets are Zariski clopen. -/
theorem IsZariskiClopen.sdiff {B₁ B₂ : Set (ChabautyOrbitSpace G)}
    (h₁ : IsZariskiClopen B₁) (h₂ : IsZariskiClopen B₂) : IsZariskiClopen (B₁ \ B₂) :=
  h₁.inter h₂.compl

/-- A subset `S ⊆ ChabautyOrbitSpace G` is a **finite-Weyl set** if every class `x ∈ S` has finite
Weyl group. -/
def IsFiniteWeylSet (S : Set (ChabautyOrbitSpace G)) : Prop :=
  S ⊆ finiteWeylLocus G

/-- Definitional unfolding of `ChabautyOrbitSpace.IsFiniteWeylSet`. -/
theorem isFiniteWeylSet_def (S : Set (ChabautyOrbitSpace G)) :
    IsFiniteWeylSet S = (S ⊆ finiteWeylLocus G) := rfl

@[simp, grind =] theorem isFiniteWeylSet_iff {S : Set (ChabautyOrbitSpace G)} :
    IsFiniteWeylSet S ↔ ∀ x ∈ S, ∀ H : ChabautySubgroups G, mk H = x →
      Finite H.toSubgroup.normalizerQuotient := by
  refine ⟨fun hS x hx H hHx ↦ (hasFiniteWeylGroup_iff_forall x).mp (hS hx) H hHx,
    fun h x hx ↦ (hasFiniteWeylGroup_iff_forall x).mpr (h x hx)⟩

/-- A Zariski-clopen set `B ⊆ ChabautyOrbitSpace G` is a **block dominated by `H`** if `H` has
finite Weyl group, `B = cotoralClosure N` for an $h$-neighborhood `N` of `mk H` in the finite-Weyl
locus `finiteWeylLocus G`, and every `x ∈ B` is subconjugate to `H`. -/
def IsBlockDominatedBy (B : Set (ChabautyOrbitSpace G)) (H : ChabautySubgroups G) : Prop :=
  Finite H.toSubgroup.normalizerQuotient ∧ IsZariskiClopen B ∧
    (∃ N : Set (ChabautyOrbitSpace G), IsFiniteWeylSet N ∧
      N ∈ 𝓝[finiteWeylLocus G] (mk H) ∧ B = cotoralClosure N) ∧
    ∀ x ∈ B, ∃ K : ChabautySubgroups G, mk K = x ∧ K ≤ H

/-- Definitional unfolding of `ChabautyOrbitSpace.IsBlockDominatedBy`. -/
theorem isBlockDominatedBy_def (B : Set (ChabautyOrbitSpace G)) (H : ChabautySubgroups G) :
    IsBlockDominatedBy B H =
      (Finite H.toSubgroup.normalizerQuotient ∧ IsZariskiClopen B ∧
        (∃ N : Set (ChabautyOrbitSpace G), IsFiniteWeylSet N ∧
          N ∈ 𝓝[finiteWeylLocus G] (mk H) ∧ B = cotoralClosure N) ∧
        ∀ x ∈ B, ∃ K : ChabautySubgroups G, mk K = x ∧ K ≤ H) := rfl

/-- Equivalent neighborhood formulation of `IsBlockDominatedBy`: `B = cotoralClosure (U ∩ Φ₀)` for
some $h$-neighborhood `U ∈ 𝓝 (mk H)` in `ChabautyOrbitSpace G`. -/
theorem isBlockDominatedBy_iff_nhds_inter {B : Set (ChabautyOrbitSpace G)}
    {H : ChabautySubgroups G} :
    IsBlockDominatedBy B H ↔
      Finite H.toSubgroup.normalizerQuotient ∧ IsZariskiClopen B ∧
        (∃ U ∈ 𝓝 (mk H), B = cotoralClosure (U ∩ finiteWeylLocus G)) ∧
        ∀ x ∈ B, ∃ K : ChabautySubgroups G, mk K = x ∧ K ≤ H := by
  rw [isBlockDominatedBy_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · rintro ⟨N, hN_fin, hN_nhds, rfl⟩
    obtain ⟨U, hU, hUN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN_nhds
    refine ⟨U ∪ N, Filter.mem_of_superset hU subset_union_left, ?_⟩
    have hEq : (U ∪ N) ∩ finiteWeylLocus G = N := by
      rw [union_inter_distrib_right, inter_eq_left.mpr hN_fin]
      exact union_eq_self_of_subset_left hUN
    rw [hEq]
  · rintro ⟨U, hU, rfl⟩
    exact ⟨U ∩ finiteWeylLocus G, inter_subset_right,
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨U, hU, Subset.rfl⟩, rfl⟩

/-- Any block dominated by `H` contains `mk H`. -/
theorem IsBlockDominatedBy.mem_self {B : Set (ChabautyOrbitSpace G)} {H : ChabautySubgroups G}
    (hB : IsBlockDominatedBy B H) : mk H ∈ B := by
  obtain ⟨hfin, _, ⟨U, hU, rfl⟩, _⟩ := isBlockDominatedBy_iff_nhds_inter.mp hB
  refine subset_cotoralClosure ⟨mem_of_mem_nhds hU, ?_⟩
  rw [mem_finiteWeylLocus_iff, hasFiniteWeylGroup_mk_iff]
  exact hfin

/-- Any block dominated by `H` is Zariski clopen. -/
theorem IsBlockDominatedBy.isZariskiClopen {B : Set (ChabautyOrbitSpace G)}
    {H : ChabautySubgroups G} (hB : IsBlockDominatedBy B H) : IsZariskiClopen B :=
  hB.2.1

/-- Any block dominated by `H` is $h$-clopen. -/
theorem IsBlockDominatedBy.isClopen {B : Set (ChabautyOrbitSpace G)}
    {H : ChabautySubgroups G} (hB : IsBlockDominatedBy B H) : IsClopen B :=
  (isZariskiClopen_iff.mp hB.2.1).1

/-- A **finite dominated block partition** of `ChabautyOrbitSpace G` indexed by `Fin n`. -/
def IsBlockPartition {n : ℕ} (B : Fin n → Set (ChabautyOrbitSpace G))
    (H : Fin n → ChabautySubgroups G) : Prop :=
  Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ ∧ ∀ i, IsBlockDominatedBy (B i) (H i)

/-- Definitional unfolding of `ChabautyOrbitSpace.IsBlockPartition`. -/
theorem isBlockPartition_def {n : ℕ} (B : Fin n → Set (ChabautyOrbitSpace G))
    (H : Fin n → ChabautySubgroups G) :
    IsBlockPartition B H =
      (Pairwise (Disjoint on B) ∧ (⋃ i, B i) = Set.univ ∧ ∀ i, IsBlockDominatedBy (B i) (H i)) :=
  rfl

end ZariskiAndBlocks

section AdmitsBlockPartitionSection

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Existence predicate for a finite dominated block partition of `ChabautyOrbitSpace G`. -/
def AdmitsBlockPartition : Prop :=
  ∃ (n : ℕ) (B : Fin n → Set (ChabautyOrbitSpace G)) (H : Fin n → ChabautySubgroups G),
    IsBlockPartition B H

/-- Definitional unfolding of `ChabautyOrbitSpace.AdmitsBlockPartition`. -/
theorem admitsBlockPartition_def :
    AdmitsBlockPartition G =
      ∃ (n : ℕ) (B : Fin n → Set (ChabautyOrbitSpace G)) (H : Fin n → ChabautySubgroups G),
        IsBlockPartition B H := rfl

end AdmitsBlockPartitionSection

section FiniteDiscreteBlocks

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- On any finite discrete topological group `G`, `IsCotoralClass` coincides with equality. -/
theorem isCotoralClass_iff_eq_of_finite [Finite G] [DiscreteTopology G]
    (x y : ChabautyOrbitSpace G) : IsCotoralClass x y ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ IsCotoralClass.refl x⟩
  induction x using ChabautyOrbitSpace.ind with | h K =>
  induction y using ChabautyOrbitSpace.ind with | h H =>
  obtain ⟨g, hg⟩ := isCotoralClass_mk_iff.mp h
  have hK_eq : g • K = H :=
    ChabautySubgroups.toSubgroup_injective (Subgroup.isCotoral_iff_eq_of_finite.mp hg)
  exact mk_eq_mk_iff_exists_smul.mpr ⟨g, hK_eq⟩

/-- On any finite discrete topological group `G`, `zariskiTopology G` is discrete. -/
theorem zariskiTopology_eq_bot_of_finite [Finite G] [DiscreteTopology G] :
    zariskiTopology G = ⊥ := by
  rw [eq_bot_iff]
  intro U _
  rw [isOpen_zariskiTopology_iff]
  refine ⟨isOpen_discrete U, fun x y hxy hx ↦ ?_⟩
  rwa [← (isCotoralClass_iff_eq_of_finite x y).mp hxy]

/-- Every finite discrete topological group `G` admits a finite dominated block partition into
singletons. -/
theorem admitsBlockPartition_of_finite [Finite G] [DiscreteTopology G] :
    AdmitsBlockPartition G := by
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Finite (Subgroup G) := inferInstance
  have _ : Finite (ChabautySubgroups G) :=
    Finite.of_injective ChabautySubgroups.toSubgroup ChabautySubgroups.toSubgroup_injective
  have _ : Finite (ChabautyOrbitSpace G) := Quotient.finite _
  let _ : Fintype (ChabautyOrbitSpace G) := Fintype.ofFinite _
  let e := Fintype.equivFin (ChabautyOrbitSpace G)
  let B : Fin (Fintype.card (ChabautyOrbitSpace G)) → Set (ChabautyOrbitSpace G) :=
    fun i ↦ {e.symm i}
  let H : Fin (Fintype.card (ChabautyOrbitSpace G)) → ChabautySubgroups G :=
    fun i ↦ (e.symm i).out
  refine ⟨_, B, H, ?_, ?_, fun i ↦ ?_⟩
  · intro i j hij
    exact disjoint_singleton.mpr (e.symm.injective.ne hij)
  · ext x
    simp only [mem_iUnion, B, mem_singleton_iff, mem_univ, iff_true]
    exact ⟨e x, (e.symm_apply_apply x).symm⟩
  · have hHmk : mk (H i) = e.symm i := mk_out (e.symm i)
    have hcl : IsZariskiClopen (B i) :=
      isZariskiClopen_iff.mpr
        ⟨⟨isClosed_discrete _, isOpen_discrete _⟩, fun x y hxy ↦ by
          rw [(isCotoralClass_iff_eq_of_finite x y).mp hxy]⟩
    have hfinWeyl : finiteWeylLocus G = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      induction x using ChabautyOrbitSpace.ind with | h L =>
      rw [mem_finiteWeylLocus_iff, hasFiniteWeylGroup_mk_iff]
      infer_instance
    refine ⟨inferInstance, hcl, ?_, fun x hx ↦ ?_⟩
    · have _ : CompactSpace G := Finite.compactSpace
      have _ : DiscreteTopology (ChabautyOrbitSpace G) := Finite.instDiscreteTopology
      refine ⟨{e.symm i}, fun _ _ ↦ hfinWeyl ▸ mem_univ _, ?_, ?_⟩
      · rw [hfinWeyl, nhdsWithin_univ, hHmk]
        exact (isOpen_discrete ({e.symm i} : Set (ChabautyOrbitSpace G))).mem_nhds rfl
      · ext x
        simp only [B, mem_singleton_iff, mem_cotoralClosure_iff, exists_eq_left]
        exact (isCotoralClass_iff_eq_of_finite x (e.symm i)).symm
    · rw [mem_singleton_iff] at hx
      subst hx
      exact ⟨H i, hHmk, le_rfl⟩

end FiniteDiscreteBlocks

end TopologicalGroup.ChabautyOrbitSpace
