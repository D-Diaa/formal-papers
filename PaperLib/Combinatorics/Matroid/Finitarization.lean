module

public import PaperLib.Combinatorics.Matroid.Rank

/-!
# Matroid Finitarization and Base Containment

This module develops the finitarization `M.finitarization` of an arbitrary (possibly infinite)
matroid `M : Matroid α`, establishing its independence axioms via
`IndepMatroid.ofFinitaryCardAugment`, base extension and base containment between `M` and
`M.finitarization`, coloop inclusion, commutation with restrictions, deletions, coloop contractions,
direct sums, and `mapEquiv`, as well as benchmark infinite non-finitary witnesses from duals of
uniform matroids `(unifOn E k)✶`.

Declarations are placed in `namespace Matroid` for dot-notation ergonomics on `Matroid α` values
and predicates (e.g., `M.finitarization`, `hI.finitarization_indep`, `he.finitarization_isColoop`).

## Main declarations

- Shared base-difference equicardinality: `Matroid.IsBase.encard_sdiff_eq_of_subset`,
  `Matroid.IsBase.encard_sdiff_eq_of_superset`.
- Finitarization constructor and API: `Matroid.finitarization`, `Matroid.finitarization_def`,
  `Matroid.finitarization_ground`, `Matroid.finitarization_indep_iff`,
  `Matroid.instFinitaryFinitarization`, `Matroid.finitarization_indep_iff_of_finite`,
  `Matroid.Indep.finitarization_indep`, `Matroid.finitarization_eq_self`,
  `Matroid.finitarization_finitarization`, `Matroid.finitarization_eq_self_iff`,
  `Matroid.finitarization_freeOn`, `Matroid.finitarization_loopyOn`.
- Base extension, base containment, and duality/coloop relations:
  `Matroid.isBase_exists_finitarization_isBase_superset`,
  `Matroid.finitarization_isBase_closure_eq`,
  `Matroid.finitarization_isBase_exists_isBase_subset`,
  `Matroid.finitarization_dual_indep_of_dual_indep`,
  `Matroid.IsColoop.finitarization_isColoop`, `Matroid.coloops_subset_finitarization_coloops`.
- Structural commutation laws: `Matroid.finitarization_mapEquiv`,
  `Matroid.finitarization_restrict`, `Matroid.finitarization_delete`,
  `Matroid.finitarization_contract_of_subset_coloops`, `Matroid.finitarization_sum`,
  `Matroid.finitarization_disjointSum`.
- Non-finitary infinite benchmark witnesses: `Matroid.unifOn_univ_dual_finitarization`,
  `Matroid.unifOn_univ_dual_not_finitary`.
-/

@[expose] public section

open Set

namespace Matroid

section BaseDiffCard

variable {α : Type*} {M : Matroid α} {B₁ B₂ S F : Set α}

/-- If `B₁` and `B₂` are both bases of `M` containing a common set `S`, then `B₁ \ S` and `B₂ \ S`
have equal `ℕ∞`-cardinality. -/
theorem IsBase.encard_sdiff_eq_of_subset (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hSB₁ : S ⊆ B₁) (hSB₂ : S ⊆ B₂) : (B₁ \ S).encard = (B₂ \ S).encard := by
  have h₁ : B₁ \ S = (B₁ \ B₂) ∪ ((B₁ ∩ B₂) \ S) := by
    ext x
    simp only [mem_sdiff, mem_union, mem_inter_iff]
    tauto
  have h₂ : B₂ \ S = (B₂ \ B₁) ∪ ((B₁ ∩ B₂) \ S) := by
    ext x
    simp only [mem_sdiff, mem_union, mem_inter_iff]
    tauto
  have hd₁ : Disjoint (B₁ \ B₂) ((B₁ ∩ B₂) \ S) := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    exact hx₁.2 hx₂.1.2
  have hd₂ : Disjoint (B₂ \ B₁) ((B₁ ∩ B₂) \ S) := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    exact hx₁.2 hx₂.1.1
  rw [h₁, h₂, encard_union_eq hd₁, encard_union_eq hd₂, hB₁.encard_sdiff_comm hB₂]

/-- If `B₁` and `B₂` are both bases of `M` contained in a common set `F`, then `F \ B₁` and `F \ B₂`
have equal `ℕ∞`-cardinality. -/
theorem IsBase.encard_sdiff_eq_of_superset (hB₁ : M.IsBase B₁) (hB₂ : M.IsBase B₂)
    (hB₁F : B₁ ⊆ F) (hB₂F : B₂ ⊆ F) : (F \ B₁).encard = (F \ B₂).encard := by
  have h₁ : F \ B₁ = (F \ (B₁ ∪ B₂)) ∪ (B₂ \ B₁) := by
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨hxF, hxB₁⟩ ↦ by
        by_cases hxB₂ : x ∈ B₂
        · exact Or.inr ⟨hxB₂, hxB₁⟩
        · exact Or.inl ⟨hxF, fun h ↦ h.elim hxB₁ hxB₂⟩,
      fun h ↦ h.elim (fun ⟨hxF, hxU⟩ ↦ ⟨hxF, fun h1 ↦ hxU (Or.inl h1)⟩)
        (fun ⟨hxB₂, hxB₁⟩ ↦ ⟨hB₂F hxB₂, hxB₁⟩)⟩
  have h₂ : F \ B₂ = (F \ (B₁ ∪ B₂)) ∪ (B₁ \ B₂) := by
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun ⟨hxF, hxB₂⟩ ↦ by
        by_cases hxB₁ : x ∈ B₁
        · exact Or.inr ⟨hxB₁, hxB₂⟩
        · exact Or.inl ⟨hxF, fun h ↦ h.elim hxB₁ hxB₂⟩,
      fun h ↦ h.elim (fun ⟨hxF, hxU⟩ ↦ ⟨hxF, fun h2 ↦ hxU (Or.inr h2)⟩)
        (fun ⟨hxB₁, hxB₂⟩ ↦ ⟨hB₁F hxB₁, hxB₂⟩)⟩
  have hd₁ : Disjoint (F \ (B₁ ∪ B₂)) (B₂ \ B₁) := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    exact hx₁.2 (Or.inr hx₂.1)
  have hd₂ : Disjoint (F \ (B₁ ∪ B₂)) (B₁ \ B₂) := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    exact hx₁.2 (Or.inl hx₂.1)
  rw [h₁, h₂, encard_union_eq hd₁, encard_union_eq hd₂, hB₁.encard_sdiff_comm hB₂]

end BaseDiffCard

section Finitarization

variable {α β : Type*} {M N : Matroid α} {I B F R D T : Set α} {e : α}

/-- The finitarization `M.finitarization` of an arbitrary matroid `M : Matroid α`, having ground
set `M.E` and independent sets precisely those sets all of whose finite subsets are `M`-independent.
-/
def finitarization (M : Matroid α) : Matroid α :=
  (IndepMatroid.ofFinitaryCardAugment M.E
    (fun I ↦ ∀ J, J ⊆ I → J.Finite → M.Indep J)
    (fun J hJ _ ↦ by
      rw [subset_empty_iff.mp hJ]
      exact M.empty_indep)
    (fun _ _ hJ hIJ _ hKJ hKfin ↦ hJ _ (hKJ.trans hIJ) hKfin)
    (fun {I J} hI hIfin hJ hJfin hcard ↦ by
      have hlt : I.encard < J.encard := by
        rwa [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq, Nat.cast_lt]
      obtain ⟨e, ⟨heJ, heI⟩, hins⟩ :=
        (hI I Subset.rfl hIfin).exists_insert_of_encard_lt (hJ J Subset.rfl hJfin) hlt
      exact ⟨e, heJ, heI, fun K hK _ ↦ hins.subset hK⟩)
    (fun _ h J hJI hJfin ↦ h J hJI hJfin J Subset.rfl hJfin)
    (fun I hI x hxI ↦
      (hI {x} (singleton_subset_iff.mpr hxI) (finite_singleton x)).subset_ground rfl)).matroid

/-- Unfolded characterization of `Matroid.finitarization` via its ground set and independent sets.
-/
lemma finitarization_def (M : Matroid α) :
    M.finitarization.E = M.E ∧
      ∀ I, M.finitarization.Indep I ↔ ∀ J, J ⊆ I → J.Finite → M.Indep J :=
  ⟨rfl, fun _ ↦ Iff.rfl⟩

/-- The ground set of `M.finitarization` equals `M.E`. -/
@[simp, grind =] lemma finitarization_ground (M : Matroid α) : M.finitarization.E = M.E := rfl

/-- A set `I` is independent in `M.finitarization` if and only if every finite subset of `I` is
independent in `M`. -/
@[simp, grind =] lemma finitarization_indep_iff :
    M.finitarization.Indep I ↔ ∀ J, J ⊆ I → J.Finite → M.Indep J := Iff.rfl

/-- The finitarization `M.finitarization` is always a finitary matroid. -/
instance instFinitaryFinitarization (M : Matroid α) : M.finitarization.Finitary where
  indep_of_forall_finite _ hI J hJI hJfin := hI J hJI hJfin J Subset.rfl hJfin

/-- On finite sets, independence in `M.finitarization` agrees with independence in `M`. -/
lemma finitarization_indep_iff_of_finite (hI : I.Finite) :
    M.finitarization.Indep I ↔ M.Indep I :=
  ⟨fun h ↦ h I Subset.rfl hI, fun h _ hJI _ ↦ h.subset hJI⟩

/-- Every `M`-independent set is independent in `M.finitarization`. -/
lemma Indep.finitarization_indep (hI : M.Indep I) : M.finitarization.Indep I :=
  fun _ hJI _ ↦ hI.subset hJI

/-- The finitarization of a finitary matroid coincides with itself. -/
lemma finitarization_eq_self (M : Matroid α) [M.Finitary] : M.finitarization = M :=
  ext_indep rfl fun I _ ↦ (indep_iff_forall_finite_subset_indep (M := M) (I := I)).symm

/-- Taking finitarization is idempotent: `M.finitarization.finitarization = M.finitarization`. -/
@[simp] theorem finitarization_finitarization (M : Matroid α) :
    M.finitarization.finitarization = M.finitarization :=
  finitarization_eq_self M.finitarization

/-- A matroid equals its own finitarization if and only if it is finitary. -/
theorem finitarization_eq_self_iff (M : Matroid α) : M.finitarization = M ↔ M.Finitary :=
  ⟨fun h ↦ h ▸ M.instFinitaryFinitarization, fun _ ↦ finitarization_eq_self M⟩

/-- Finitarization fixes `freeOn E`. -/
@[simp] lemma finitarization_freeOn (E : Set α) : (freeOn E).finitarization = freeOn E :=
  finitarization_eq_self (freeOn E)

/-- Finitarization fixes `loopyOn E`. -/
@[simp] lemma finitarization_loopyOn (E : Set α) : (loopyOn E).finitarization = loopyOn E :=
  finitarization_eq_self (loopyOn E)

/-- Every base `B` of `M` extends to a base `F` of `M.finitarization`. -/
theorem isBase_exists_finitarization_isBase_superset (hB : M.IsBase B) :
    ∃ F, M.finitarization.IsBase F ∧ B ⊆ F :=
  hB.indep.finitarization_indep.exists_isBase_superset

/-- Every base `F` of `M.finitarization` is spanning in `M` (`M.closure F = M.E`). -/
theorem finitarization_isBase_closure_eq (hF : M.finitarization.IsBase F) :
    M.closure F = M.E := by
  refine Subset.antisymm (M.closure_subset_ground F) fun e heE ↦ by_contra fun hecl ↦ ?_
  have hins : M.finitarization.Indep (insert e F) := by
    intro K hK hKfin
    have hKsdiff_fin : (K \ {e}).Finite := hKfin.sdiff
    have hKsdiff : M.Indep (K \ {e}) :=
      hF.indep (K \ {e}) (sdiff_subset_iff.mpr (by simpa [union_comm] using hK)) hKsdiff_fin
    have hecl_sdiff : e ∉ M.closure (K \ {e}) := fun hmem ↦
      hecl (M.closure_mono (sdiff_subset_iff.mpr (by simpa [union_comm] using hK)) hmem)
    exact (hKsdiff.insert_indep_iff.mpr (Or.inl ⟨heE, hecl_sdiff⟩)).subset fun x hxK ↦ by
      by_cases hxe : x = e
      · exact hxe ▸ mem_insert x (K \ {e})
      · exact mem_insert_of_mem e ⟨hxK, hxe⟩
  exact hecl (M.subset_closure F hF.subset_ground
    (IsBase.eq_of_subset_indep hF hins (subset_insert e F) ▸ mem_insert e F))

/-- Every base `F` of `M.finitarization` contains a base `B` of `M`. -/
theorem finitarization_isBase_exists_isBase_subset (hF : M.finitarization.IsBase F) :
    ∃ B, M.IsBase B ∧ B ⊆ F := by
  obtain ⟨B, hB⟩ := M.exists_isBasis F hF.subset_ground
  have hsp : M.Spanning B := by
    rw [spanning_iff_closure_eq, hB.closure_eq_closure, finitarization_isBase_closure_eq hF]
  exact ⟨B, hB.indep.isBase_of_spanning hsp, hB.subset⟩

/-- Every independent set of `M.finitarization✶` is independent in `M✶`. -/
theorem finitarization_dual_indep_of_dual_indep (hI : M.finitarization✶.Indep I) :
    M✶.Indep I := by
  rw [dual_indep_iff_exists', finitarization_ground] at hI
  obtain ⟨hIE, F, hF, hIF⟩ := hI
  obtain ⟨B, hB, hBF⟩ := finitarization_isBase_exists_isBase_subset hF
  exact (dual_indep_iff_exists hIE).mpr ⟨B, hB, hIF.mono_right hBF⟩

/-- Every coloop of `M` is also a coloop of `M.finitarization`. -/
theorem IsColoop.finitarization_isColoop (he : M.IsColoop e) : M.finitarization.IsColoop e := by
  rw [isColoop_iff_forall_mem_isBase] at he ⊢
  intro F hF
  obtain ⟨B, hB, hBF⟩ := finitarization_isBase_exists_isBase_subset hF
  exact hBF (he hB)

/-- Every coloop of `M` belongs to `(M.finitarization).coloops`. -/
theorem coloops_subset_finitarization_coloops (M : Matroid α) :
    M.coloops ⊆ M.finitarization.coloops :=
  fun _ he ↦ IsColoop.finitarization_isColoop he

/-- Finitarization commutes with `mapEquiv`. -/
theorem finitarization_mapEquiv (M : Matroid α) (e : α ≃ β) :
    (M.mapEquiv e).finitarization = M.finitarization.mapEquiv e := by
  refine ext_indep rfl fun I _ ↦ ?_
  simp only [finitarization_indep_iff, mapEquiv_indep_iff]
  refine ⟨fun h J hJ hJfin ↦ ?_, fun h J hJ hJfin ↦ ?_⟩
  · have himg := h (e '' J) (image_subset_iff.mpr fun x hx ↦ by
      simpa using hJ hx) (hJfin.image e)
    rwa [e.symm_image_image] at himg
  · exact h (e.symm '' J) (image_mono hJ) (hJfin.image e.symm)

/-- Finitarization commutes with restriction to any set `R`. -/
theorem finitarization_restrict (M : Matroid α) (R : Set α) :
    (M ↾ R).finitarization = M.finitarization ↾ R := by
  refine ext_indep rfl fun I _ ↦ ?_
  simp only [finitarization_indep_iff, restrict_indep_iff]
  refine ⟨fun h ↦ ⟨fun J hJI hJfin ↦ (h J hJI hJfin).1, fun e heI ↦
      (h {e} (singleton_subset_iff.mpr heI) (finite_singleton e)).2 rfl⟩,
    fun ⟨hI, hIR⟩ J hJI hJfin ↦ ⟨hI J hJI hJfin, hJI.trans hIR⟩⟩

/-- Finitarization commutes with deletion of any set `D`. -/
theorem finitarization_delete (M : Matroid α) (D : Set α) :
    (M ＼ D).finitarization = M.finitarization ＼ D := by
  rw [delete_eq_restrict, finitarization_restrict, ← finitarization_ground M, ← delete_eq_restrict]

/-- Finitarization commutes with contracting any subset `T ⊆ M.coloops`. -/
theorem finitarization_contract_of_subset_coloops {T : Set α} (hT : T ⊆ M.coloops) :
    (M ／ T).finitarization = M.finitarization ／ T := by
  rw [contract_eq_delete_of_subset_coloops hT,
    contract_eq_delete_of_subset_coloops (hT.trans (coloops_subset_finitarization_coloops M)),
    finitarization_delete]

/-- Finitarization commutes with binary matroid sum `Matroid.sum`. -/
theorem finitarization_sum (M : Matroid α) (N : Matroid β) :
    (M.sum N).finitarization = M.finitarization.sum N.finitarization := by
  refine ext_indep (by simp) fun I _ ↦ ?_
  simp only [finitarization_indep_iff, sum_indep_iff]
  refine ⟨fun h ↦ ⟨fun J hJ hJfin ↦ ?_, fun J hJ hJfin ↦ ?_⟩,
    fun ⟨hM, hN⟩ J hJ hJfin ↦ ⟨hM _ (preimage_mono hJ) (hJfin.preimage Sum.inl_injective.injOn),
      hN _ (preimage_mono hJ) (hJfin.preimage Sum.inr_injective.injOn)⟩⟩
  · have h' := (h (Sum.inl '' J) (image_subset_iff.mpr fun x hx ↦ hJ hx) (hJfin.image _)).1
    rwa [Sum.inl_injective.preimage_image] at h'
  · have h' := (h (Sum.inr '' J) (image_subset_iff.mpr fun x hx ↦ hJ hx) (hJfin.image _)).2
    rwa [Sum.inr_injective.preimage_image] at h'

/-- Finitarization commutes with disjoint sum `Matroid.disjointSum`. -/
theorem finitarization_disjointSum (M N : Matroid α) (h : Disjoint M.E N.E) :
    (M.disjointSum N h).finitarization =
      M.finitarization.disjointSum N.finitarization (by simpa using h) := by
  refine ext_indep (by simp) fun I _ ↦ ?_
  simp only [finitarization_indep_iff, disjointSum_indep_iff]
  refine ⟨fun hI ↦ ⟨fun J hJ hJfin ↦ ?_, fun J hJ hJfin ↦ ?_, fun x hxI ↦ ?_⟩,
    fun ⟨hM, hN, hIE⟩ J hJ hJfin ↦ ⟨hM _ (inter_subset_inter_left M.E hJ) (hJfin.inter_of_left _),
      hN _ (inter_subset_inter_left N.E hJ) (hJfin.inter_of_left _), hJ.trans hIE⟩⟩
  · have hJM : J ⊆ M.E := hJ.trans inter_subset_right
    have h' := (hI J (hJ.trans inter_subset_left) hJfin).1
    rwa [inter_eq_self_of_subset_left hJM] at h'
  · have hJN : J ⊆ N.E := hJ.trans inter_subset_right
    have h' := (hI J (hJ.trans inter_subset_left) hJfin).2.1
    rwa [inter_eq_self_of_subset_left hJN] at h'
  · exact (hI {x} (singleton_subset_iff.mpr hxI) (finite_singleton x)).2.2 rfl

/-- On an infinite ground type `α`, the dual of the uniform matroid `unifOn univ k` has
finitarization equal to `freeOn univ`. -/
theorem unifOn_univ_dual_finitarization (α : Type*) [Infinite α] (k : ℕ) :
    ((unifOn (univ : Set α) k)✶).finitarization = freeOn univ := by
  refine ext_indep rfl fun I _ ↦ ?_
  rw [finitarization_indep_iff, freeOn_indep_iff]
  refine ⟨fun _ ↦ subset_univ I, fun _ J _ hJfin ↦ ?_⟩
  rw [dual_indep_iff_exists (subset_univ J)]
  have hinf : (univ \ J : Set α).Infinite := infinite_univ.sdiff hJfin
  have hk_le : (k : ℕ∞) ≤ (univ \ J : Set α).encard := by
    rw [hinf.encard_eq]
    exact le_top
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_encard_eq hk_le
  have hk_univ : (k : ℕ∞) ≤ (univ : Set α).encard := by
    rw [infinite_univ.encard_eq]
    exact le_top
  refine ⟨B, (unifOn_isBase_iff_of_le hk_univ).mpr ⟨subset_univ B, hBcard⟩, ?_⟩
  exact disjoint_sdiff_right.mono_right hBsub

/-- On an infinite ground type `α`, for every `1 ≤ k`, `(unifOn univ k)✶` is not finitary
(showing that `M.finitarization = M` fails in general even for uniform duals). -/
theorem unifOn_univ_dual_not_finitary (α : Type*) [Infinite α] {k : ℕ} (hk : 1 ≤ k) :
    ¬ ((unifOn (univ : Set α) k)✶).Finitary := by
  intro hfin
  have heq : ((unifOn (univ : Set α) k)✶).finitarization = (unifOn (univ : Set α) k)✶ :=
    finitarization_eq_self _
  rw [unifOn_univ_dual_finitarization] at heq
  have hind : ((unifOn (univ : Set α) k)✶).Indep (univ : Set α) := by
    rw [← heq]
    exact freeOn_indep Subset.rfl
  rw [dual_indep_iff_exists (subset_univ univ)] at hind
  obtain ⟨B, hB, hdj⟩ := hind
  have hBne : B.Nonempty := by
    rw [unifOn_isBase_iff_of_le (by rw [infinite_univ.encard_eq]; exact le_top)] at hB
    exact nonempty_of_encard_ne_zero (by rw [hB.2]; exact Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨x, hxB⟩ := hBne
  exact hdj.ne_of_mem (mem_univ x) hxB rfl

end Finitarization

end Matroid
