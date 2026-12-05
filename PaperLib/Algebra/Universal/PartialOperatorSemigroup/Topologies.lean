module

public import PaperLib.Algebra.Universal.PartialOperatorSemigroup.Galois
import Mathlib.Tactic.FinCases

/-!
# Closed-Subbasis Topologies for Partial-Operator Generalized Semigroups

This module develops the four closed-subbasis topologies `topoIntEnd` (`𝒯₁`), `topoIntAut` (`𝒯₂`),
`topoGSMn` (`𝒯₃`), and `topoGSGr` (`𝒯₄`) associated with a partial-operator generalized semigroup
`T : UniversalAlgebra.PartialOperatorGenSemigroup D` and a `T`-space `S : Set D`
(`hS : T.IsTSpace S`) above a base subset `B : Set D`:

1. **Subspace and stabilizer families**: `intEndSub`, `intAutSub`, `subTSpaceAbove`, `gSMnSub`,
   `submonoidAbove`, `gSGrSub`, and `subgroupAbove`.
2. **Closed-subbasis topologies**: `topoIntEnd`, `topoIntAut`, `topoGSMn`, and `topoGSGr` via
   `TopologicalSpace.ofClosedSubbasis`.
3. **Realizability criteria**: `List.TFAE` characterizations via
   `TopologicalSpace.closedSubbasis_realizable_tfae` and join-closure (`qSpan` / `sSup`)
   sufficiency theorems.
4. **Non-vacuity witness on `Fin 3`**: `exists_fin3_galois_and_topoIntEnd_witness` exhibiting a
   genuinely partial binary operation, a non-union `qSpan` join in `SubTSpace`, a nontrivial
   `galoisEndOrderIso` above `{2}`, and realizability of `topoIntEnd`.

All declarations rely only on standard Lean axioms.
-/

public section

namespace UniversalAlgebra.PartialOperatorGenSemigroup

open scoped Topology

/-! ### 1. Closed-Subbasis Topologies `𝒯₁` through `𝒯₄` -/

section Topologies

variable {D : Type*}

/-- Subsets of `↥S` whose images in `D` lie in `T.intEnd hS B`. -/
def intEndSub (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set ↥S) := {K : Set ↥S | Subtype.val '' K ∈ T.intEnd hS B}

theorem intEndSub_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.intEndSub hS B = {K : Set ↥S | Subtype.val '' K ∈ T.intEnd hS B} := by rfl

@[simp, grind =] theorem mem_intEndSub_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) (K : Set ↥S) :
    K ∈ T.intEndSub hS B ↔ Subtype.val '' K ∈ T.intEnd hS B := by rfl

/-- Subsets of `↥S` whose images in `D` lie in `T.intAut hS B`. -/
def intAutSub (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set ↥S) := {K : Set ↥S | Subtype.val '' K ∈ T.intAut hS B}

theorem intAutSub_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.intAutSub hS B = {K : Set ↥S | Subtype.val '' K ∈ T.intAut hS B} := by rfl

@[simp, grind =] theorem mem_intAutSub_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) (K : Set ↥S) :
    K ∈ T.intAutSub hS B ↔ Subtype.val '' K ∈ T.intAut hS B := by rfl

/-- Subsets of `↥S` whose images in `D` are quasi-`T`-spaces containing `B ∩ S`. -/
def subTSpaceAbove (T : PartialOperatorGenSemigroup D) (S B : Set D) : Set (Set ↥S) :=
  {K : Set ↥S | T.IsQuasiTSpace (Subtype.val '' K) ∧ Subtype.val ⁻¹' B ⊆ K}

theorem subTSpaceAbove_def (T : PartialOperatorGenSemigroup D) (S B : Set D) :
    T.subTSpaceAbove S B =
      {K : Set ↥S | T.IsQuasiTSpace (Subtype.val '' K) ∧ Subtype.val ⁻¹' B ⊆ K} := by rfl

@[simp, grind =] theorem mem_subTSpaceAbove_iff (T : PartialOperatorGenSemigroup D) (S B : Set D)
    (K : Set ↥S) : K ∈ T.subTSpaceAbove S B ↔
      T.IsQuasiTSpace (Subtype.val '' K) ∧ Subtype.val ⁻¹' B ⊆ K := by rfl

/-- Subsets of `↥(T.endSubmonoid hS)` arising as carriers of submonoids in `T.gSMn hS B`. -/
def gSMnSub (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set ↥(T.endSubmonoid hS)) :=
  {H | ∃ M ∈ T.gSMn hS B, (M : Set (Function.End S)) = Subtype.val '' H}

theorem gSMnSub_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.gSMnSub hS B =
      {H | ∃ M ∈ T.gSMn hS B, (M : Set (Function.End S)) = Subtype.val '' H} := by rfl

@[simp, grind =] theorem mem_gSMnSub_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) (H : Set ↥(T.endSubmonoid hS)) : H ∈ T.gSMnSub hS B ↔
      ∃ M ∈ T.gSMn hS B, (M : Set (Function.End S)) = Subtype.val '' H := by rfl

/-- Subsets of `↥(T.endSubmonoid hS)` forming submonoids contained in `T.galoisSubmonoid hS B`.
-/
def submonoidAbove (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : Set (Set ↥(T.endSubmonoid hS)) :=
  {H | ∃ M : Submonoid (Function.End S),
    M ≤ T.galoisSubmonoid hS B ∧ (M : Set (Function.End S)) = Subtype.val '' H}

theorem submonoidAbove_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.submonoidAbove hS B = {H | ∃ M : Submonoid (Function.End S),
      M ≤ T.galoisSubmonoid hS B ∧ (M : Set (Function.End S)) = Subtype.val '' H} := by rfl

@[simp, grind =] theorem mem_submonoidAbove_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) (H : Set ↥(T.endSubmonoid hS)) :
    H ∈ T.submonoidAbove hS B ↔ ∃ M : Submonoid (Function.End S),
      M ≤ T.galoisSubmonoid hS B ∧ (M : Set (Function.End S)) = Subtype.val '' H := by rfl

/-- Subsets of `↥(T.autSubgroup hS)` arising as carriers of subgroups in `T.gSGr hS B`. -/
def gSGrSub (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    Set (Set ↥(T.autSubgroup hS)) :=
  {H | ∃ G ∈ T.gSGr hS B, (G : Set (Equiv.Perm S)) = Subtype.val '' H}

theorem gSGrSub_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.gSGrSub hS B =
      {H | ∃ G ∈ T.gSGr hS B, (G : Set (Equiv.Perm S)) = Subtype.val '' H} := by rfl

@[simp, grind =] theorem mem_gSGrSub_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) (H : Set ↥(T.autSubgroup hS)) : H ∈ T.gSGrSub hS B ↔
      ∃ G ∈ T.gSGr hS B, (G : Set (Equiv.Perm S)) = Subtype.val '' H := by rfl

/-- Subsets of `↥(T.autSubgroup hS)` forming subgroups contained in `T.galoisSubgroup hS B`. -/
def subgroupAbove (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : Set (Set ↥(T.autSubgroup hS)) :=
  {H | ∃ G : Subgroup (Equiv.Perm S),
    G ≤ T.galoisSubgroup hS B ∧ (G : Set (Equiv.Perm S)) = Subtype.val '' H}

theorem subgroupAbove_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) : T.subgroupAbove hS B = {H | ∃ G : Subgroup (Equiv.Perm S),
      G ≤ T.galoisSubgroup hS B ∧ (G : Set (Equiv.Perm S)) = Subtype.val '' H} := by rfl

@[simp, grind =] theorem mem_subgroupAbove_iff (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) (H : Set ↥(T.autSubgroup hS)) :
    H ∈ T.subgroupAbove hS B ↔ ∃ G : Subgroup (Equiv.Perm S),
      G ≤ T.galoisSubgroup hS B ∧ (G : Set (Equiv.Perm S)) = Subtype.val '' H := by rfl

/-- Coarsest topology `𝒯₁` on `↥S` making all members of `T.intEndSub hS B` closed. -/
@[instance_reducible]
def topoIntEnd (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    TopologicalSpace ↥S := TopologicalSpace.ofClosedSubbasis (T.intEndSub hS B)

theorem topoIntEnd_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) :
    T.topoIntEnd hS B = TopologicalSpace.ofClosedSubbasis (T.intEndSub hS B) := by rfl

theorem le_topoIntEnd_iff (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) {t : TopologicalSpace ↥S} :
    t ≤ T.topoIntEnd hS B ↔ ∀ K ∈ T.intEndSub hS B, IsClosed[t] K :=
  TopologicalSpace.le_ofClosedSubbasis_iff

theorem isClosed_of_mem_topoIntEnd (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {K : Set ↥S} (hK : K ∈ T.intEndSub hS B) :
    IsClosed[T.topoIntEnd hS B] K := TopologicalSpace.isClosed_of_mem_ofClosedSubbasis hK

/-- Coarsest topology `𝒯₂` on `↥S` making all members of `T.intAutSub hS B` closed. -/
@[instance_reducible]
def topoIntAut (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    TopologicalSpace ↥S := TopologicalSpace.ofClosedSubbasis (T.intAutSub hS B)

theorem topoIntAut_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) :
    T.topoIntAut hS B = TopologicalSpace.ofClosedSubbasis (T.intAutSub hS B) := by rfl

theorem le_topoIntAut_iff (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) {t : TopologicalSpace ↥S} :
    t ≤ T.topoIntAut hS B ↔ ∀ K ∈ T.intAutSub hS B, IsClosed[t] K :=
  TopologicalSpace.le_ofClosedSubbasis_iff

theorem isClosed_of_mem_topoIntAut (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {K : Set ↥S} (hK : K ∈ T.intAutSub hS B) :
    IsClosed[T.topoIntAut hS B] K := TopologicalSpace.isClosed_of_mem_ofClosedSubbasis hK

/-- Coarsest topology `𝒯₃` on `↥(T.endSubmonoid hS)` making `T.gSMnSub hS B` closed. -/
@[instance_reducible]
def topoGSMn (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    TopologicalSpace ↥(T.endSubmonoid hS) := TopologicalSpace.ofClosedSubbasis (T.gSMnSub hS B)

theorem topoGSMn_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) :
    T.topoGSMn hS B = TopologicalSpace.ofClosedSubbasis (T.gSMnSub hS B) := by rfl

theorem le_topoGSMn_iff (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) {t : TopologicalSpace ↥(T.endSubmonoid hS)} :
    t ≤ T.topoGSMn hS B ↔ ∀ H ∈ T.gSMnSub hS B, IsClosed[t] H :=
  TopologicalSpace.le_ofClosedSubbasis_iff

theorem isClosed_of_mem_topoGSMn (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {H : Set ↥(T.endSubmonoid hS)} (hH : H ∈ T.gSMnSub hS B) :
    IsClosed[T.topoGSMn hS B] H := TopologicalSpace.isClosed_of_mem_ofClosedSubbasis hH

/-- Coarsest topology `𝒯₄` on `↥(T.autSubgroup hS)` making `T.gSGrSub hS B` closed. -/
@[instance_reducible]
def topoGSGr (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S) (B : Set D) :
    TopologicalSpace ↥(T.autSubgroup hS) := TopologicalSpace.ofClosedSubbasis (T.gSGrSub hS B)

theorem topoGSGr_def (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) :
    T.topoGSGr hS B = TopologicalSpace.ofClosedSubbasis (T.gSGrSub hS B) := by rfl

theorem le_topoGSGr_iff (T : PartialOperatorGenSemigroup D) {S : Set D} (hS : T.IsTSpace S)
    (B : Set D) {t : TopologicalSpace ↥(T.autSubgroup hS)} :
    t ≤ T.topoGSGr hS B ↔ ∀ H ∈ T.gSGrSub hS B, IsClosed[t] H :=
  TopologicalSpace.le_ofClosedSubbasis_iff

theorem isClosed_of_mem_topoGSGr (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} {H : Set ↥(T.autSubgroup hS)} (hH : H ∈ T.gSGrSub hS B) :
    IsClosed[T.topoGSGr hS B] H := TopologicalSpace.isClosed_of_mem_ofClosedSubbasis hH

private lemma image_biInter_biUnion_eq {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {𝒞 : Set (Finset (Set α))} (h𝒞ne : 𝒞.Nonempty) :
    f '' (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) = ⋃ c : (∀ F : 𝒞, F.1), ⋂ F : 𝒞, f '' (c F).1 := by
  classical
  have : Nonempty 𝒞 := h𝒞ne.to_subtype
  ext y; simp only [Set.mem_image, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hex : ∀ F : 𝒞, ∃ s : F.1, x ∈ s.1 := fun F ↦
      let ⟨s, hsF, hxs⟩ := hx F.1 F.2; ⟨⟨s, hsF⟩, hxs⟩
    choose c hc using hex; exact ⟨c, fun F ↦ ⟨x, hc F, rfl⟩⟩
  · rintro ⟨c, hc⟩; rcases h𝒞ne with ⟨F₀, hF₀⟩; obtain ⟨x, _, rfl⟩ := hc ⟨F₀, hF₀⟩
    refine ⟨x, fun F hF ↦ ?_, rfl⟩
    obtain ⟨x', hx', hfx⟩ := hc ⟨F, hF⟩; exact ⟨(c ⟨F, hF⟩).1, (c ⟨F, hF⟩).2, hf hfx ▸ hx'⟩

private lemma realizable_of_qSpan_closed_aux (T : PartialOperatorGenSemigroup D) {S B : Set D}
    {ℱ : Set (Set D)} (hsInter : ∀ 𝒞' : Set (Set D), 𝒞'.Nonempty → 𝒞' ⊆ ℱ → ⋂₀ 𝒞' ∈ ℱ)
    (hq : ∀ 𝒞 : Set (Set D), 𝒞.Nonempty → 𝒞 ⊆ ℱ → T.qSpan S (⋃ K ∈ 𝒞, K) ∈ ℱ)
    {𝒞 : Set (Finset (Set ↥S))} (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, Subtype.val '' s ∈ ℱ)
    (hK𝒜 : (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.subTSpaceAbove S B) :
    Subtype.val '' (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ ℱ := by
  have : Nonempty (∀ F : 𝒞, F.1) :=
    ⟨fun F ↦ ⟨(h𝒞 F.1 F.2).1.choose, (h𝒞 F.1 F.2).1.choose_spec⟩⟩
  have : Nonempty 𝒞 := h𝒞ne.to_subtype
  let A : (∀ F : 𝒞, F.1) → Set D := fun c ↦ ⋂ F : 𝒞, Subtype.val '' (c F).1
  have hA : ∀ c, A c ∈ ℱ := fun c ↦ by
    dsimp only [A]; rw [← Set.sInter_range]
    exact hsInter _ (Set.range_nonempty _)
      (Set.range_subset_iff.mpr fun F ↦ (h𝒞 F.1 F.2).2 (c F).1 (c F).2)
  have hKeq : Subtype.val '' (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) = ⋃ c, A c :=
    image_biInter_biUnion_eq Subtype.val_injective h𝒞ne
  have hUn : (⋃ K ∈ Set.range A, K) = ⋃ c, A c := Set.biUnion_range
  have hqEq : T.qSpan S (⋃ K ∈ Set.range A, K) = Subtype.val '' (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) := by
    rw [hUn, ← hKeq]
    exact Set.Subset.antisymm (T.qSpan_minimal Set.Subset.rfl hK𝒜.1
      (Subtype.coe_image_subset S _)) (T.subset_qSpan S _)
  exact hqEq ▸ hq (Set.range A) (Set.range_nonempty A) (Set.range_subset_iff.mpr hA)

private lemma realizable_of_sSup_closed_aux {F M : Type*} [CompleteLattice M] [SetLike M F]
    [IsConcreteLE M F] {U : Set F} {𝒢 : Set M} {𝒞 : Set (Finset (Set ↥U))}
    (coe_iInf : ∀ f : 𝒞 → M, ((⨅ i, f i : M) : Set F) = ⋂ i, (f i : Set F))
    (hiInf : ∀ [Nonempty 𝒞] (m : 𝒞 → M), (∀ i, m i ∈ 𝒢) → (⨅ i, m i) ∈ 𝒢)
    (hSup : ∀ 𝒞' : Set M, 𝒞'.Nonempty → 𝒞' ⊆ 𝒢 → sSup 𝒞' ∈ 𝒢) (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : ∀ Fin ∈ 𝒞, Fin.Nonempty ∧ ∀ s ∈ Fin, ∃ m ∈ 𝒢, (m : Set F) = Subtype.val '' s)
    {m : M} (hmEq : (m : Set F) = Subtype.val '' (⋂ Fin ∈ 𝒞, ⋃ s ∈ Fin, s)) : m ∈ 𝒢 := by
  have : Nonempty (∀ Fin : 𝒞, Fin.1) :=
    ⟨fun Fin ↦ ⟨(h𝒞 Fin.1 Fin.2).1.choose, (h𝒞 Fin.1 Fin.2).1.choose_spec⟩⟩
  have : Nonempty 𝒞 := h𝒞ne.to_subtype
  choose N hNg hNEq using fun (Fin : 𝒞) (s : Fin.1) ↦ (h𝒞 Fin.1 Fin.2).2 s.1 s.2
  let A : (∀ Fin : 𝒞, Fin.1) → M := fun c ↦ ⨅ Fin : 𝒞, N Fin (c Fin)
  have hHeq : Subtype.val '' (⋂ Fin ∈ 𝒞, ⋃ s ∈ Fin, s) = ⋃ c, (A c : Set F) := by
    rw [image_biInter_biUnion_eq Subtype.val_injective h𝒞ne]
    refine Set.iUnion_congr fun c ↦ ?_
    change ⋂ Fin : 𝒞, Subtype.val '' (c Fin).1 = ((⨅ Fin : 𝒞, N Fin (c Fin) : M) : Set F)
    rw [coe_iInf]; exact Set.iInter_congr fun Fin ↦ (hNEq Fin (c Fin)).symm
  have hmEq' : (m : Set F) = ⋃ c, (A c : Set F) := hmEq.trans hHeq
  have hm_sSup : m = sSup (Set.range A) := le_antisymm
    (SetLike.coe_subset_coe.mp fun x hx ↦ by
      obtain ⟨c, hxc⟩ := Set.mem_iUnion.mp (hmEq' ▸ hx)
      exact SetLike.coe_subset_coe.mpr (le_sSup (Set.mem_range_self c)) hxc)
    (sSup_le fun _ ⟨c, hce⟩ ↦ SetLike.coe_subset_coe.mp fun x hx ↦
      hmEq'.symm ▸ Set.mem_iUnion.mpr ⟨c, hce ▸ hx⟩)
  exact hm_sSup ▸ hSup (Set.range A) (Set.range_nonempty A)
    (Set.range_subset_iff.mpr fun c ↦ hiInf _ fun Fin ↦ hNg Fin (c Fin))

private lemma qSpan_biUnion_subTSpace_mem {T : PartialOperatorGenSemigroup D} {S : Set D}
    (hS : T.IsQuasiTSpace S) {ℱ : Set (Set D)} (hsub : ∀ K ∈ ℱ, T.IsQuasiTSpace K ∧ K ⊆ S)
    (hSup : ∀ 𝒞' : Set (SubTSpace T hS), 𝒞'.Nonempty → (∀ A ∈ 𝒞', (A : Set D) ∈ ℱ) →
      ((sSup 𝒞' : SubTSpace T hS) : Set D) ∈ ℱ)
    {𝒞 : Set (Set D)} (h𝒞ne : 𝒞.Nonempty) (h𝒞 : 𝒞 ⊆ ℱ) : T.qSpan S (⋃ K ∈ 𝒞, K) ∈ ℱ := by
  let 𝒞' : Set (SubTSpace T hS) :=
    Set.range fun K : 𝒞 ↦ (⟨K.1, (hsub K.1 (h𝒞 K.2)).1, (hsub K.1 (h𝒞 K.2)).2⟩ : SubTSpace T hS)
  have : Nonempty 𝒞 := h𝒞ne.to_subtype
  have hSup' := hSup 𝒞' (Set.range_nonempty _) (by rintro _ ⟨K, rfl⟩; exact h𝒞 K.2)
  rw [SubTSpace.coe_sSup] at hSup'
  have hEq : (⋃ K ∈ 𝒞', (K : Set D)) = ⋃ K ∈ 𝒞, K := by
    ext x; simp only [𝒞', Set.mem_iUnion, Set.mem_range]
    exact ⟨fun ⟨_, ⟨⟨K, hK⟩, rfl⟩, hx⟩ ↦ ⟨K, hK, hx⟩,
      fun ⟨K, hK, hx⟩ ↦ ⟨⟨K, (hsub K (h𝒞 hK)).1, (hsub K (h𝒞 hK)).2⟩, ⟨⟨K, hK⟩, rfl⟩, hx⟩⟩
  rwa [← hEq]

/-- Realizability equivalence for `T.topoIntEnd hS B` relative to `T.subTSpaceAbove S B`. -/
theorem topoIntEnd_realizable_tfae (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (hBne : B.Nonempty) :
    List.TFAE [
      {t : TopologicalSpace ↥S |
        {K ∈ T.subTSpaceAbove S B | IsClosed[t] K} = T.intEndSub hS B}.Nonempty,
      ∀ 𝒞 : Set (Finset (Set ↥S)), 𝒞.Nonempty →
        (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ T.intEndSub hS B) →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.subTSpaceAbove S B →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.intEndSub hS B,
      T.topoIntEnd hS B ∈
        {t : TopologicalSpace ↥S | {K ∈ T.subTSpaceAbove S B | IsClosed[t] K} = T.intEndSub hS B}
    ] :=
  TopologicalSpace.closedSubbasis_realizable_tfae
    (fun _ hK ↦ ⟨isQuasiTSpace_of_mem_intEnd hS hK,
      (Set.preimage_mono ((mem_intEnd_iff T hS B _).mp hK).1).trans
        (Set.preimage_image_eq _ Subtype.val_injective).le⟩)
    (fun ⟨_, hsub⟩ ↦ by rcases hBne with ⟨b, hb⟩; exact hsub (show (⟨b, hBS hb⟩ : ↥S) ∈ _ from hb))
    ⟨Set.univ, by rw [mem_intEndSub_iff, Subtype.coe_image_univ]; exact self_mem_intEnd T hS hBS,
      fun _ _ ↦ Set.subset_univ _⟩

theorem topoIntEnd_realizable_of_qSpan_closed (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (hBne : B.Nonempty)
    (hq : ∀ 𝒞 : Set (Set D), 𝒞.Nonempty → 𝒞 ⊆ T.intEnd hS B →
      T.qSpan S (⋃ K ∈ 𝒞, K) ∈ T.intEnd hS B) :
    {K ∈ T.subTSpaceAbove S B | IsClosed[T.topoIntEnd hS B] K} = T.intEndSub hS B := by
  change T.topoIntEnd hS B ∈ {t : TopologicalSpace ↥S |
    {K ∈ T.subTSpaceAbove S B | IsClosed[t] K} = T.intEndSub hS B}
  refine ((topoIntEnd_realizable_tfae T hS hBS hBne).out 2 3).mp fun _ h𝒞ne h𝒞 hK𝒜 ↦ ?_
  exact realizable_of_qSpan_closed_aux T (fun _ hne h ↦ sInter_mem_intEnd hS hne h) hq h𝒞ne h𝒞 hK𝒜

theorem topoIntEnd_realizable_of_sSup_closed (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (hBne : B.Nonempty)
    (hSup : ∀ 𝒞 : Set (SubTSpace T hS.isQuasiTSpace), 𝒞.Nonempty →
      (∀ K ∈ 𝒞, (K : Set D) ∈ T.intEnd hS B) →
      ((sSup 𝒞 : SubTSpace T hS.isQuasiTSpace) : Set D) ∈ T.intEnd hS B) :
    {K ∈ T.subTSpaceAbove S B | IsClosed[T.topoIntEnd hS B] K} = T.intEndSub hS B :=
  topoIntEnd_realizable_of_qSpan_closed T hS hBS hBne fun _ hne h𝒞 ↦
    qSpan_biUnion_subTSpace_mem hS.isQuasiTSpace
      (fun _ hK ↦ ⟨isQuasiTSpace_of_mem_intEnd hS hK, ((mem_intEnd_iff T hS B _).mp hK).2.1⟩)
      hSup hne h𝒞

/-- Realizability equivalence for `T.topoIntAut hS B` relative to `T.subTSpaceAbove S B`. -/
theorem topoIntAut_realizable_tfae (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (hBne : B.Nonempty) :
    List.TFAE [
      {t : TopologicalSpace ↥S |
        {K ∈ T.subTSpaceAbove S B | IsClosed[t] K} = T.intAutSub hS B}.Nonempty,
      ∀ 𝒞 : Set (Finset (Set ↥S)), 𝒞.Nonempty →
        (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ T.intAutSub hS B) →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.subTSpaceAbove S B →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.intAutSub hS B,
      T.topoIntAut hS B ∈
        {t : TopologicalSpace ↥S | {K ∈ T.subTSpaceAbove S B | IsClosed[t] K} = T.intAutSub hS B}
    ] :=
  TopologicalSpace.closedSubbasis_realizable_tfae
    (fun _ hK ↦ ⟨isQuasiTSpace_of_mem_intAut hS hK,
      (Set.preimage_mono ((mem_intAut_iff T hS B _).mp hK).1).trans
        (Set.preimage_image_eq _ Subtype.val_injective).le⟩)
    (fun ⟨_, hsub⟩ ↦ by rcases hBne with ⟨b, hb⟩; exact hsub (show (⟨b, hBS hb⟩ : ↥S) ∈ _ from hb))
    ⟨Set.univ, by rw [mem_intAutSub_iff, Subtype.coe_image_univ]; exact self_mem_intAut T hS hBS,
      fun _ _ ↦ Set.subset_univ _⟩

theorem topoIntAut_realizable_of_qSpan_closed (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (hBne : B.Nonempty)
    (hq : ∀ 𝒞 : Set (Set D), 𝒞.Nonempty → 𝒞 ⊆ T.intAut hS B →
      T.qSpan S (⋃ K ∈ 𝒞, K) ∈ T.intAut hS B) :
    {K ∈ T.subTSpaceAbove S B | IsClosed[T.topoIntAut hS B] K} = T.intAutSub hS B := by
  change T.topoIntAut hS B ∈ {t : TopologicalSpace ↥S |
    {K ∈ T.subTSpaceAbove S B | IsClosed[t] K} = T.intAutSub hS B}
  refine ((topoIntAut_realizable_tfae T hS hBS hBne).out 2 3).mp fun _ h𝒞ne h𝒞 hK𝒜 ↦ ?_
  exact realizable_of_qSpan_closed_aux T (fun _ hne h ↦ sInter_mem_intAut hS hne h) hq h𝒞ne h𝒞 hK𝒜

theorem topoIntAut_realizable_of_sSup_closed (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) {B : Set D} (hBS : B ⊆ S) (hBne : B.Nonempty)
    (hSup : ∀ 𝒞 : Set (SubTSpace T hS.isQuasiTSpace), 𝒞.Nonempty →
      (∀ K ∈ 𝒞, (K : Set D) ∈ T.intAut hS B) →
      ((sSup 𝒞 : SubTSpace T hS.isQuasiTSpace) : Set D) ∈ T.intAut hS B) :
    {K ∈ T.subTSpaceAbove S B | IsClosed[T.topoIntAut hS B] K} = T.intAutSub hS B :=
  topoIntAut_realizable_of_qSpan_closed T hS hBS hBne fun _ hne h𝒞 ↦
    qSpan_biUnion_subTSpace_mem hS.isQuasiTSpace
      (fun _ hK ↦ ⟨isQuasiTSpace_of_mem_intAut hS hK, ((mem_intAut_iff T hS B _).mp hK).2.1⟩)
      hSup hne h𝒞

private lemma image_preimage_sub {α : Type*} {S K : Set α} (hKS : K ⊆ S) :
    (Subtype.val : ↥S → α) '' (Subtype.val ⁻¹' K) = K :=
  Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hKS)

/-- Realizability equivalence for `T.topoGSMn hS B` relative to `T.submonoidAbove hS B`. -/
theorem topoGSMn_realizable_tfae (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) :
    List.TFAE [
      {t : TopologicalSpace ↥(T.endSubmonoid hS) |
        {H ∈ T.submonoidAbove hS B | IsClosed[t] H} = T.gSMnSub hS B}.Nonempty,
      ∀ 𝒞 : Set (Finset (Set ↥(T.endSubmonoid hS))), 𝒞.Nonempty →
        (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ T.gSMnSub hS B) →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.submonoidAbove hS B →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.gSMnSub hS B,
      T.topoGSMn hS B ∈ {t : TopologicalSpace ↥(T.endSubmonoid hS) |
        {H ∈ T.submonoidAbove hS B | IsClosed[t] H} = T.gSMnSub hS B}
    ] :=
  TopologicalSpace.closedSubbasis_realizable_tfae
    (fun _ ⟨M, hM, hEq⟩ ↦ ⟨M, ((mem_gSMn_iff T hS B M).mp hM).1, hEq⟩)
    (fun ⟨M, _, hEq⟩ ↦ by
      have h1 : (1 : Function.End S) ∈ (M : Set (Function.End S)) := M.one_mem
      rw [hEq] at h1; exact h1.choose_spec.1)
    ⟨Subtype.val ⁻¹' (T.galoisSubmonoid hS B : Set (Function.End S)),
      ⟨T.galoisSubmonoid hS B, galoisSubmonoid_mem_gSMn T hS B,
        (image_preimage_sub (T.galoisSubmonoid_le_endSubmonoid hS B)).symm⟩,
      fun _ ⟨M, hMB, hEq⟩ σ hσH ↦ hMB (show σ.1 ∈ (M : Set (Function.End S)) from
        hEq.symm ▸ ⟨σ, hσH, rfl⟩)⟩

theorem topoGSMn_realizable_of_sSup_closed (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D)
    (hSup : ∀ 𝒞 : Set (Submonoid (Function.End S)), 𝒞.Nonempty → 𝒞 ⊆ T.gSMn hS B →
      sSup 𝒞 ∈ T.gSMn hS B) :
    {H ∈ T.submonoidAbove hS B | IsClosed[T.topoGSMn hS B] H} = T.gSMnSub hS B := by
  change T.topoGSMn hS B ∈ {t : TopologicalSpace ↥(T.endSubmonoid hS) |
    {H ∈ T.submonoidAbove hS B | IsClosed[t] H} = T.gSMnSub hS B}
  refine ((topoGSMn_realizable_tfae T hS B).out 2 3).mp ?_
  rintro _ h𝒞ne h𝒞 ⟨M, _, hMEq⟩
  exact ⟨M, realizable_of_sSup_closed_aux (fun _ ↦ Submonoid.coe_iInf)
    (fun m hm ↦ iInf_mem_gSMn hS m hm) hSup h𝒞ne h𝒞 hMEq, hMEq⟩

/-- Realizability equivalence for `T.topoGSGr hS B` relative to `T.subgroupAbove hS B`. -/
theorem topoGSGr_realizable_tfae (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D) :
    List.TFAE [
      {t : TopologicalSpace ↥(T.autSubgroup hS) |
        {H ∈ T.subgroupAbove hS B | IsClosed[t] H} = T.gSGrSub hS B}.Nonempty,
      ∀ 𝒞 : Set (Finset (Set ↥(T.autSubgroup hS))), 𝒞.Nonempty →
        (∀ F ∈ 𝒞, F.Nonempty ∧ ∀ s ∈ F, s ∈ T.gSGrSub hS B) →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.subgroupAbove hS B →
        (⋂ F ∈ 𝒞, ⋃ s ∈ F, s) ∈ T.gSGrSub hS B,
      T.topoGSGr hS B ∈ {t : TopologicalSpace ↥(T.autSubgroup hS) |
        {H ∈ T.subgroupAbove hS B | IsClosed[t] H} = T.gSGrSub hS B}
    ] :=
  TopologicalSpace.closedSubbasis_realizable_tfae
    (fun _ ⟨G, hG, hEq⟩ ↦ ⟨G, ((mem_gSGr_iff T hS B G).mp hG).1, hEq⟩)
    (fun ⟨G, _, hEq⟩ ↦ by
      have h1 : (1 : Equiv.Perm S) ∈ (G : Set (Equiv.Perm S)) := G.one_mem
      rw [hEq] at h1; exact h1.choose_spec.1)
    ⟨Subtype.val ⁻¹' (T.galoisSubgroup hS B : Set (Equiv.Perm S)),
      ⟨T.galoisSubgroup hS B, galoisSubgroup_mem_gSGr T hS B,
        (image_preimage_sub (T.galoisSubgroup_le_autSubgroup hS B)).symm⟩,
      fun _ ⟨G, hGB, hEq⟩ σ hσH ↦ hGB (show σ.1 ∈ (G : Set (Equiv.Perm S)) from
        hEq.symm ▸ ⟨σ, hσH, rfl⟩)⟩

theorem topoGSGr_realizable_of_sSup_closed (T : PartialOperatorGenSemigroup D) {S : Set D}
    (hS : T.IsTSpace S) (B : Set D)
    (hSup : ∀ 𝒞 : Set (Subgroup (Equiv.Perm S)), 𝒞.Nonempty → 𝒞 ⊆ T.gSGr hS B →
      sSup 𝒞 ∈ T.gSGr hS B) :
    {H ∈ T.subgroupAbove hS B | IsClosed[T.topoGSGr hS B] H} = T.gSGrSub hS B := by
  change T.topoGSGr hS B ∈ {t : TopologicalSpace ↥(T.autSubgroup hS) |
    {H ∈ T.subgroupAbove hS B | IsClosed[t] H} = T.gSGrSub hS B}
  refine ((topoGSGr_realizable_tfae T hS B).out 2 3).mp ?_
  rintro _ h𝒞ne h𝒞 ⟨G, _, hGEq⟩
  exact ⟨G, realizable_of_sSup_closed_aux (fun _ ↦ Subgroup.coe_iInf)
    (fun m hm ↦ iInf_mem_gSGr hS m hm) hSup h𝒞ne h𝒞 hGEq, hGEq⟩

end Topologies

/-! ### 2. Non-Vacuity Witness on `Fin 3` -/

section Witness

private def fin3BinOp : PartialOp (Fin 3) where
  arity := 2
  arity_pos := by decide
  op x :=
    if x 0 = x 1 then Part.some (x 0)
    else if (x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 0) then Part.some 2
    else Part.none

private def fin3Swap (x : Fin 3) : Fin 3 :=
  if x = 0 then 1 else if x = 1 then 0 else 2

private lemma fin3Swap_invol (x : Fin 3) : fin3Swap (fin3Swap x) = x := by fin_cases x <;> decide

private def fin3Perm : Equiv.Perm (Set.univ : Set (Fin 3)) where
  toFun x := ⟨fin3Swap x.1, Set.mem_univ _⟩
  invFun x := ⟨fin3Swap x.1, Set.mem_univ _⟩
  left_inv x := Subtype.ext (fin3Swap_invol x.1)
  right_inv x := Subtype.ext (fin3Swap_invol x.1)

private lemma fin3BinOp_swap (u : Fin 2 → Fin 3) (y : Fin 3) (hy : y ∈ fin3BinOp.op u) :
    fin3Swap y ∈ fin3BinOp.op (fun i ↦ fin3Swap (u i)) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, u = ![a, b] :=
    ⟨u 0, u 1, funext fun i ↦ by fin_cases i <;> rfl⟩
  fin_cases a <;> fin_cases b <;> simp [fin3BinOp, fin3Swap] at hy ⊢ <;> simp [hy]

private lemma fin3_compClosed_perm {f : PartialOp (Fin 3)} (hf : CompClosedMem {fin3BinOp} f) :
    ∀ a : Fin f.arity → (Set.univ : Set (Fin 3)),
      ((f.op fun i ↦ (a i : Fin 3)).Dom ↔ (f.op fun i ↦ (fin3Perm (a i) : Fin 3)).Dom) ∧
      ∀ y, y ∈ f.op (fun i ↦ (a i : Fin 3)) → ∀ hy : y ∈ (Set.univ : Set (Fin 3)),
        (fin3Perm ⟨y, hy⟩ : Fin 3) ∈ f.op (fun i ↦ (fin3Perm (a i) : Fin 3)) := by
  have hmem : ∀ {f : PartialOp (Fin 3)}, CompClosedMem {fin3BinOp} f →
      ∀ a : Fin f.arity → (Set.univ : Set (Fin 3)),
        ∀ y, y ∈ f.op (fun i ↦ (a i : Fin 3)) → ∀ hy : y ∈ (Set.univ : Set (Fin 3)),
          (fin3Perm ⟨y, hy⟩ : Fin 3) ∈ f.op (fun i ↦ (fin3Perm (a i) : Fin 3)) := by
    intro g hg; induction hg with
    | basic h =>
      rcases h with rfl; intro a y hy _
      exact fin3BinOp_swap (fun i : Fin 2 ↦ (a ⟨i.1, i.2⟩).1) y hy
    | @comp f g _ _ ihf ihg =>
      intro a y hy _; obtain ⟨u, hu, hfy⟩ := (PartialOp.mem_comp_iff f g _ y).mp hy
      let u' : Fin f.arity → (Set.univ : Set (Fin 3)) := fun i ↦ ⟨u i, Set.mem_univ _⟩
      exact (PartialOp.mem_comp_iff f g _ _).mpr ⟨fun i ↦ (fin3Perm (u' i) : Fin 3),
        fun i ↦ ihg i (fun j ↦ a (finSigmaFinEquiv ⟨i, j⟩)) (u i) (hu i) (Set.mem_univ _),
        ihf u' y hfy (Set.mem_univ _)⟩
  have hdom : ∀ (a : Fin f.arity → (Set.univ : Set (Fin 3))),
      (f.op fun i ↦ (a i : Fin 3)).Dom → (f.op fun i ↦ (fin3Perm (a i) : Fin 3)).Dom :=
    fun a ha ↦ let ⟨y, hy⟩ := Part.dom_iff_mem.mp ha
      Part.dom_iff_mem.mpr ⟨_, hmem hf a y hy (Set.mem_univ _)⟩
  intro a; refine ⟨⟨hdom a, fun h ↦ ?_⟩, hmem hf a⟩
  have ha : (fun i ↦ (fin3Perm (fin3Perm (a i)) : Fin 3)) = fun i ↦ (a i : Fin 3) :=
    funext fun i ↦ fin3Swap_invol (a i).1
  exact ha ▸ hdom (fun i ↦ fin3Perm (a i)) h

private lemma fin3_compClosure_isQuasiTSpace {K : Set (Fin 3)}
    (hK : ∀ u : Fin 2 → Fin 3, (∀ i, u i ∈ K) → ∀ y, y ∈ fin3BinOp.op u → y ∈ K) :
    (compClosure {fin3BinOp}).IsQuasiTSpace K := by
  rw [isQuasiTSpace_iff]; intro f hf u hu y hy; rw [mem_compClosure_iff] at hf
  induction hf generalizing y with
  | basic h => rcases h with rfl; exact hK u hu y hy
  | @comp f g _ _ ihf ihg =>
    obtain ⟨v, hv, hfv⟩ := (PartialOp.mem_comp_iff f g u y).mp hy
    exact ihf v (fun i ↦ ihg i (fun j ↦ u (finSigmaFinEquiv ⟨i, j⟩)) (fun j ↦ hu _) (v i) (hv i))
      y hfv

private lemma fin3_end_eq_id_or_perm {T : PartialOperatorGenSemigroup (Fin 3)}
    (hfin : fin3BinOp ∈ T) (hS : T.IsTSpace Set.univ) {σ : Function.End (Set.univ : Set (Fin 3))}
    (hσ : σ ∈ T.endSubmonoid hS) :
    σ = 1 ∨ σ = (⇑fin3Perm : Function.End (Set.univ : Set (Fin 3))) := by
  have h := (mem_endSubmonoid_iff T hS σ).mp hσ fin3BinOp hfin
  let p (x : Fin 3) : (Set.univ : Set (Fin 3)) := ⟨x, Set.mem_univ x⟩
  let s0 := (σ (p 0)).1; let s1 := (σ (p 1)).1; let s2 := (σ (p 2)).1
  have hne : ∀ k : Fin 2, (σ (p k.castSucc)).1 ≠ s2 := fun k heq ↦ by
    have hdom : (fin3BinOp.op fun i : Fin 2 ↦ (σ (![p k.castSucc, p 2] i) : Fin 3)).Dom := by
      have harg : (fun i : Fin 2 ↦ (σ (![p k.castSucc, p 2] i) : Fin 3)) = ![s2, s2] :=
        funext fun i ↦ by fin_cases i <;> [exact heq; rfl]
      exact harg ▸ Part.dom_iff_mem.mpr ⟨s2, by simp [fin3BinOp]⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (((h ![p k.castSucc, p 2]).1).mpr hdom)
    fin_cases k <;> simp [fin3BinOp, p] at hy
  have h2mem : s2 ∈ fin3BinOp.op ![s0, s1] := by
    have hm := (h ![p 0, p 1]).2 2 (by simp [fin3BinOp, p]) (Set.mem_univ 2)
    have harg : (fun i : Fin 2 ↦ (σ (![p 0, p 1] i) : Fin 3)) = ![s0, s1] :=
      funext fun i ↦ by fin_cases i <;> rfl
    exact harg ▸ hm
  have h01 : s0 ≠ s1 := fun heq ↦ hne 0 (by
    simp only [fin3BinOp, Matrix.cons_val_zero, Matrix.cons_val_one, heq, ↓reduceIte,
      Part.mem_some_iff] at h2mem
    exact heq.trans h2mem.symm)
  simp only [fin3BinOp, Matrix.cons_val_zero, Matrix.cons_val_one] at h2mem
  by_cases hsame : s0 = s1
  · exact absurd hsame h01
  · simp only [hsame, ↓reduceIte] at h2mem
    by_cases hcond : (s0 = 0 ∧ s1 = 1) ∨ (s0 = 1 ∧ s1 = 0)
    · simp only [hcond, ↓reduceIte, Part.mem_some_iff] at h2mem
      rcases hcond with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
      · left; exact funext fun ⟨x, _⟩ ↦ Subtype.ext (by
          fin_cases x <;> [exact hs0; exact hs1; exact h2mem])
      · right; exact funext fun ⟨x, _⟩ ↦ Subtype.ext (by
          fin_cases x <;> [exact hs0; exact hs1; exact h2mem])
    · simp [hcond] at h2mem

/-- Non-vacuity witness on `Fin 3` exhibiting a genuinely partial binary operation, a non-union
`qSpan` join in `SubTSpace`, a nontrivial `galoisEndOrderIso` above `{2}`, and realizability of
`topoIntEnd`. -/
theorem exists_fin3_galois_and_topoIntEnd_witness :
    ∃ (T : PartialOperatorGenSemigroup (Fin 3)) (S : Set (Fin 3)) (hS : T.IsTSpace S),
      (∃ f ∈ T, f.arity = 2 ∧ f.op.Dom ≠ Set.univ) ∧
      (∃ A B : SubTSpace T hS.isQuasiTSpace,
        ((A ⊔ B : SubTSpace T hS.isQuasiTSpace) : Set (Fin 3)) ≠
          (A : Set (Fin 3)) ∪ (B : Set (Fin 3))) ∧
      (∃ h2 : ({2} : Set (Fin 3)) ∈ T.intEnd hS {2},
        ∃ _ : S ∈ T.intEnd hS {2},
          ({2} : Set (Fin 3)) ≠ S ∧
          ({0, 2} : Set (Fin 3)) ∉ T.intEnd hS {2} ∧
          T.IsQuasiTSpace ({0, 2} : Set (Fin 3)) ∧
          ({2} : Set (Fin 3)) ⊆ ({0, 2} : Set (Fin 3)) ∧
          ∃ σ ∈ (T.galoisEndOrderIso hS {2} ((mem_intEnd_iff T hS {2} {2}).mp h2).2.1
            (OrderDual.toDual ⟨{2}, h2⟩) : Submonoid (Function.End S)), σ ≠ 1) ∧
      {K ∈ T.subTSpaceAbove S {2} | IsClosed[T.topoIntEnd hS {2}] K} = T.intEndSub hS {2} := by
  let T := compClosure {fin3BinOp}
  have hfin : fin3BinOp ∈ T := subset_compClosure _ rfl
  have hS : T.IsTSpace Set.univ := (isTSpace_def T Set.univ).mpr ⟨Set.univ,
    Set.Subset.antisymm (Set.subset_univ _) fun x _ ↦ (mem_tSpan_iff T Set.univ x).mpr
      ⟨fin3BinOp, hfin, fun _ ↦ x, fun _ ↦ Set.mem_univ _, by simp [fin3BinOp]⟩⟩
  have hpermEnd : (⇑fin3Perm : Function.End (Set.univ : Set (Fin 3))) ∈ T.endSubmonoid hS :=
    T.mem_endSubmonoid_of_mem_autSubgroup hS ((mem_autSubgroup_iff T hS fin3Perm).mpr fun _ hf a ↦
      fin3_compClosed_perm ((mem_compClosure_iff _ _).mp hf) a)
  have h0q : T.IsQuasiTSpace ({0} : Set (Fin 3)) := fin3_compClosure_isQuasiTSpace
    fun u hu y hy ↦ by
      simp only [Set.mem_singleton_iff] at hu; simpa [fin3BinOp, hu 0, hu 1] using hy
  have h1q : T.IsQuasiTSpace ({1} : Set (Fin 3)) := fin3_compClosure_isQuasiTSpace
    fun u hu y hy ↦ by
      simp only [Set.mem_singleton_iff] at hu; simpa [fin3BinOp, hu 0, hu 1] using hy
  have h02q : T.IsQuasiTSpace ({0, 2} : Set (Fin 3)) := fin3_compClosure_isQuasiTSpace
    fun u hu y hy ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu 0 with h0 | h0 <;> rcases hu 1 with h1 | h1 <;>
        simp [fin3BinOp, h0, h1] at hy ⊢ <;> simp [hy]
  have hpermGal : (⇑fin3Perm : Function.End (Set.univ : Set (Fin 3))) ∈
      T.galoisSubmonoid hS {2} :=
    (mem_galoisSubmonoid_iff T hS {2} _).mpr ⟨hpermEnd, fun a ha _ ↦
      (Set.mem_singleton_iff.mp ha) ▸ rfl⟩
  have h2int : ({2} : Set (Fin 3)) ∈ T.intEnd hS {2} :=
    (mem_intEnd_iff T hS {2} {2}).mpr ⟨Set.Subset.rfl, Set.subset_univ _,
      Set.Subset.antisymm (fun x hx ↦ by
        obtain ⟨_, hfix⟩ := mem_fixedBy_iff.mp hx
        fin_cases x
        · exact absurd (hfix (⇑fin3Perm) hpermGal) (by simp [fin3Perm, fin3Swap])
        · exact absurd (hfix (⇑fin3Perm) hpermGal) (by simp [fin3Perm, fin3Swap])
        · rfl) (subset_fixedBy_galoisSubmonoid hS (Set.subset_univ _))⟩
  have hint_cases : ∀ K ∈ T.intEnd hS {2}, K = ({2} : Set (Fin 3)) ∨ K = Set.univ := by
    intro K hK
    have huniv : ∀ x : Fin 3, x ∈ K →
        (⇑fin3Perm : Function.End (Set.univ : Set (Fin 3))) ⟨x, Set.mem_univ x⟩ ≠
          ⟨x, Set.mem_univ x⟩ → K = Set.univ := fun x hxK hne ↦ by
      have hfix := ((mem_intEnd_iff T hS {2} K).mp hK).2.2
      have hxfix : x ∈ fixedBy Set.univ (T.galoisSubmonoid hS K : Set _) := by
        rw [hfix]; exact hxK
      have hpermNot : (⇑fin3Perm : Function.End (Set.univ : Set (Fin 3))) ∉
          T.galoisSubmonoid hS K := fun hp ↦
        hne (Subtype.ext ((mem_fixedBy_iff.mp hxfix).2 (⇑fin3Perm) hp))
      have hGalBot : T.galoisSubmonoid hS K = ⊥ := le_antisymm (fun σ hσ ↦ by
        rcases fin3_end_eq_id_or_perm hfin hS (T.galoisSubmonoid_le_endSubmonoid hS K hσ) with
          rfl | rfl <;> [exact Submonoid.one_mem _; exact absurd hσ hpermNot]) bot_le
      rw [← hfix, hGalBot]; ext y; simp [mem_fixedBy_iff]; rfl
    by_cases h0 : (0 : Fin 3) ∈ K
    · exact .inr (huniv 0 h0 (by simp [fin3Perm, fin3Swap]))
    · by_cases h1 : (1 : Fin 3) ∈ K
      · exact .inr (huniv 1 h1 (by simp [fin3Perm, fin3Swap]))
      · have h2 : (2 : Fin 3) ∈ K := ((mem_intEnd_iff T hS {2} K).mp hK).1 (Set.mem_singleton 2)
        exact .inl (by ext x; fin_cases x <;> simp [h0, h1, h2])
  refine ⟨T, Set.univ, hS, ?_, ?_, ?_, ?_⟩
  · refine ⟨fin3BinOp, hfin, rfl, fun hdom ↦ ?_⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (hdom ▸ Set.mem_univ (![0, 2] : Fin 2 → Fin 3))
    simp [fin3BinOp] at hy
  · refine ⟨⟨{0}, h0q, Set.subset_univ _⟩, ⟨{1}, h1q, Set.subset_univ _⟩, fun heq ↦ ?_⟩
    rw [SubTSpace.coe_sup, SubTSpace.coe_mk, SubTSpace.coe_mk] at heq
    have h2in : (2 : Fin 3) ∈ T.qSpan Set.univ ({0} ∪ {1}) := (T.mem_qSpan_iff _ _ _).mpr
      fun K hAB hKq _ ↦ (isQuasiTSpace_iff T K).mp hKq fin3BinOp hfin ![0, 1]
        (fun i ↦ by fin_cases i <;> [exact hAB (.inl rfl); exact hAB (.inr rfl)]) 2
        (by simp [fin3BinOp])
    rw [heq] at h2in; rcases h2in with h2 | h2 <;> revert h2 <;> decide
  · refine ⟨h2int, self_mem_intEnd T hS (Set.subset_univ _), fun heq ↦ ?_,
      fun h02 ↦ ?_, h02q, fun x hx ↦ .inr hx, ⇑fin3Perm, ?_, fun h1 ↦ ?_⟩
    · have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := heq.symm ▸ Set.mem_univ 0
      revert h0; decide
    · rcases hint_cases {0, 2} h02 with heq | heq
      · have h0 : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := heq ▸ .inl rfl
        revert h0; decide
      · have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := heq.symm ▸ Set.mem_univ 1
        rcases h1 with h1 | h1 <;> revert h1 <;> decide
    · rw [galoisEndOrderIso_apply_coe (B := {2})
        (hBS := ((mem_intEnd_iff T hS {2} {2}).mp h2int).2.1)]
      exact hpermGal
    · have hp0 := congrArg (fun σ : Function.End (Set.univ : Set (Fin 3)) ↦
        (σ ⟨0, Set.mem_univ 0⟩).1) h1
      dsimp [fin3Perm, fin3Swap] at hp0; revert hp0; decide
  · refine topoIntEnd_realizable_of_sSup_closed T hS (Set.subset_univ _) ⟨2, rfl⟩ fun 𝒞 hne h𝒞 ↦ ?_
    rw [SubTSpace.coe_sSup]
    by_cases hU : ∃ K ∈ 𝒞, (K : Set (Fin 3)) = Set.univ
    · rcases hU with ⟨K, hK, hKU⟩
      have hEq : T.qSpan Set.univ (⋃ A ∈ 𝒞, (A : Set (Fin 3))) = Set.univ :=
        Set.Subset.antisymm (Set.subset_univ _) fun x hx ↦
          T.subset_qSpan Set.univ _ (Set.mem_biUnion hK (by rw [hKU]; exact hx))
      rw [hEq]; exact self_mem_intEnd T hS (Set.subset_univ _)
    · have hall2 : ∀ K ∈ 𝒞, (K : Set (Fin 3)) = {2} := fun K hK ↦
        (hint_cases K (h𝒞 K hK)).resolve_right fun hKU ↦ hU ⟨K, hK, hKU⟩
      have hUn : (⋃ K ∈ 𝒞, (K : Set (Fin 3))) = {2} := by
        rcases hne with ⟨K₀, hK₀⟩
        ext x; simp only [Set.mem_iUnion, Set.mem_singleton_iff]
        exact ⟨fun ⟨K, hK, hx⟩ ↦ by rw [hall2 K hK] at hx; exact hx,
          fun hx ↦ ⟨K₀, hK₀, by rw [hall2 K₀ hK₀]; exact hx⟩⟩
      have hEq : T.qSpan Set.univ (⋃ K ∈ 𝒞, (K : Set (Fin 3))) = {2} := by
        rw [hUn]; exact Set.Subset.antisymm (T.qSpan_minimal Set.Subset.rfl
          (isQuasiTSpace_of_mem_intEnd hS h2int) (Set.subset_univ _)) (T.subset_qSpan Set.univ _)
      rw [hEq]; exact h2int

end Witness

end UniversalAlgebra.PartialOperatorGenSemigroup
