module

public import PaperLib.Combinatorics.Matroid.Quotient
public import PaperLib.GroupTheory.Perm.Bruhat

/-!
# Flag Matroids, Elementary Quotients, and Gale-Extremal Bases

This module develops two-step flag matroids, strict rank-drop elementary quotients, minor and
isomorphism permanence of matroid quotients, subtraction-free and integer forms of White's
rank-difference characterization, and the Gale-minimal and Gale-maximal bases of Borovik, Gelfand,
and White on finite linearly ordered ground sets:

1. **Flag matroids, elementary quotients, minor permanence, and isomorphism transport**:
   `Matroid.IsFlagMatroid`, `Matroid.IsElementaryQuotient`, monotonicity of dependence, loops, and
   coloops, permanence under restriction and deletion, elementary contraction-deletion quotients,
   and transport along `Matroid.Iso` and `Matroid.mapEquiv`.
2. **Addition and integer rank-difference criteria and elementary quotient duality**:
   `Matroid.IsQuotient.rk_add_le`, `Matroid.isQuotient_iff_rk_add_le`,
   `Matroid.isQuotient_iff_int_rk_sub_le` (deriving `RankFinite M` from `[RankFinite N]`),
   `Matroid.IsQuotient.dual`, and `Matroid.dual_isElementaryQuotient_dual_iff`.
3. **Gale-minimal and Gale-maximal bases**: `Matroid.galeMinBase` and `Matroid.galeMaxBase`,
   prefix/suffix relative-basis and rank-count identities, Gale optimality and uniqueness among
   bases, quotient base inclusions, full-ground dual complementation, and the all-permutations
   quotient characterization.
4. **Uniform matroid quotients and single-order sharpness**:
   `Matroid.unifOn_isQuotient_unifOn`, `Matroid.unif_isQuotient_unif`,
   `Matroid.unif_isElementaryQuotient_unif`, and an explicit four-element counterexample showing
   that inclusion of both `galeMinBase` and `galeMaxBase` for a single linear order does not imply
   `IsQuotient`.

## Main declarations

- Flag matroids, elementary quotients, and transport: `Matroid.IsFlagMatroid`,
  `Matroid.IsElementaryQuotient`, `Matroid.isElementaryQuotient_iff_rank`,
  `Matroid.IsQuotient.restrict`, `Matroid.IsQuotient.delete`,
  `Matroid.contractElem_isElementaryQuotient_deleteElem`, `Matroid.Iso.isQuotient`,
  `Matroid.Iso.isQuotient_iff`, `Matroid.mapEquiv_isQuotient_iff`.
- Rank-difference criteria and duality: `Matroid.IsQuotient.rk_add_le`,
  `Matroid.isQuotient_iff_rk_add_le`, `Matroid.isQuotient_iff_int_rk_sub_le`,
  `Matroid.IsQuotient.dual`, `Matroid.dual_isElementaryQuotient_dual_iff`.
- Gale-extremal bases: `Matroid.galeMinBase`, `Matroid.galeMaxBase`,
  `Matroid.galeMinBase_galeLe_of_isBase`, `Matroid.galeLe_galeMaxBase_of_isBase`,
  `Matroid.IsQuotient.galeMinBase_subset`, `Matroid.IsQuotient.galeMaxBase_subset`,
  `Matroid.galeMinBase_dual`, `Matroid.galeMaxBase_dual`,
  `Matroid.isQuotient_iff_forall_perm_galeMinBase_subset`.
- Uniform quotients and sharpness: `Matroid.unifOn_isQuotient_unifOn`,
  `Matroid.unif_isQuotient_unif`, `Matroid.unif_isElementaryQuotient_unif`,
  `Matroid.exists_galeMinBase_galeMaxBase_subset_not_isQuotient`.
-/

public section

open Set

namespace Matroid

/-! ### 1. Flag Matroids, Elementary Quotients, Minor Permanence, and Transport -/

section FlagAndElementaryQuotient

variable {α β : Type*} {M N : Matroid α} {D R : Set α} {e : α}

/-- `M.IsFlagMatroid N` states that the pair `(M, N)` forms a two-step flag matroid, i.e., `M` is
a quotient of `N`. -/
def IsFlagMatroid (M N : Matroid α) : Prop := M.IsQuotient N

/-- Unfolded definition of `Matroid.IsFlagMatroid`. -/
lemma isFlagMatroid_def (M N : Matroid α) : M.IsFlagMatroid N ↔ M.IsQuotient N := Iff.rfl

/-- Characterization of `Matroid.IsFlagMatroid` in terms of `Matroid.IsQuotient`. -/
@[simp, grind =] lemma isFlagMatroid_iff : M.IsFlagMatroid N ↔ M.IsQuotient N := Iff.rfl

/-- `M.IsElementaryQuotient N` states that `M` is an elementary quotient of `N`: `M` is a quotient
of `N` and `M.eRank + 1 = N.eRank`. -/
def IsElementaryQuotient (M N : Matroid α) : Prop :=
  M.IsQuotient N ∧ M.eRank + 1 = N.eRank

/-- Unfolded definition of `Matroid.IsElementaryQuotient`. -/
lemma isElementaryQuotient_def (M N : Matroid α) :
    M.IsElementaryQuotient N ↔ M.IsQuotient N ∧ M.eRank + 1 = N.eRank :=
  Iff.rfl

/-- Characterization of `Matroid.IsElementaryQuotient`. -/
@[grind =] lemma isElementaryQuotient_iff :
    M.IsElementaryQuotient N ↔ M.IsQuotient N ∧ M.eRank + 1 = N.eRank :=
  Iff.rfl

/-- Every elementary quotient is a matroid quotient. -/
lemma IsElementaryQuotient.isQuotient (h : M.IsElementaryQuotient N) : M.IsQuotient N := h.1

/-- Extended rank step identity `M.eRank + 1 = N.eRank` for an elementary quotient. -/
lemma IsElementaryQuotient.eRank_add_one_eq (h : M.IsElementaryQuotient N) :
    M.eRank + 1 = N.eRank := h.2

/-- Natural-number rank characterization of elementary quotients when `N` has finite rank. -/
theorem isElementaryQuotient_iff_rank [RankFinite N] :
    M.IsElementaryQuotient N ↔ M.IsQuotient N ∧ M.rank + 1 = N.rank := by
  rw [isElementaryQuotient_iff]
  refine and_congr_right fun h ↦ ?_
  have := h.rankFinite
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, Nat.cast_one, cast_rank_eq, cast_rank_eq]

/-- Every dependent set of `N` is dependent in any quotient `M` of `N`. -/
theorem IsQuotient.dep (h : M.IsQuotient N) (hD : N.Dep D) : M.Dep D := by
  rw [dep_iff] at hD ⊢
  exact ⟨fun hI ↦ hD.1 (h.indep hI), hD.2.trans_eq h.ground_eq.symm⟩

/-- Every loop of `N` is a loop of any quotient `M` of `N`. -/
theorem IsQuotient.isLoop (h : M.IsQuotient N) (he : N.IsLoop e) : M.IsLoop e := by
  rw [isLoop_iff, ← closure_empty] at he ⊢
  exact h.closure_subset ∅ he

/-- Every coloop of a quotient `M` is a coloop of `N`. -/
theorem IsQuotient.isColoop (h : M.IsQuotient N) (he : M.IsColoop e) : N.IsColoop e := by
  have heN : e ∈ N.E := h.ground_eq ▸ he.mem_ground
  rw [isColoop_iff_notMem_closure_compl heN, ← h.ground_eq]
  exact fun hmem ↦
    (isColoop_iff_notMem_closure_compl he.mem_ground).mp he (h.closure_subset _ hmem)

/-- Restriction preserves matroid quotients for any subset `R : Set α`. -/
theorem IsQuotient.restrict (h : M.IsQuotient N) (R : Set α) : (M ↾ R).IsQuotient (N ↾ R) :=
  isQuotient_iff_closure_subset.mpr ⟨rfl, fun X ↦ by
    rw [restrict_closure_eq', restrict_closure_eq', h.ground_eq]
    exact union_subset_union_left _ (inter_subset_inter_left R (h.closure_subset _))⟩

/-- Deletion preserves matroid quotients for any subset `D : Set α`. -/
theorem IsQuotient.delete (h : M.IsQuotient N) (D : Set α) : (M ＼ D).IsQuotient (N ＼ D) := by
  rw [delete_eq_restrict, delete_eq_restrict, h.ground_eq]
  exact h.restrict (N.E \ D)

/-- For every matroid `M` and subset `C : Set α`, the contraction `M ／ C` is a quotient of the
deletion `M ＼ C`. -/
theorem contract_isQuotient_delete (M : Matroid α) (C : Set α) :
    (M ／ C).IsQuotient (M ＼ C) :=
  isQuotient_of_delete_contract M C

/-- If `e` is a nonloop and not a coloop of `M`, then `M ／ {e}` is an elementary quotient of
`M ＼ {e}`. -/
theorem contractElem_isElementaryQuotient_deleteElem (he : M.IsNonloop e) (hc : ¬ M.IsColoop e) :
    (M ／ {e}).IsElementaryQuotient (M ＼ {e}) :=
  ⟨M.contract_isQuotient_delete {e}, by
    rw [he.contractElem_eRank_add_one_eq, deleteElem_eRank_eq_of_not_isColoop hc]⟩

/-- Forward transport of `IsQuotient` along bundled matroid isomorphisms `eM : M₁.Iso M₂` and
`eN : N₁.Iso N₂` agreeing pointwise on `M₁.E = N₁.E`. -/
theorem Iso.isQuotient {M₁ N₁ : Matroid α} {M₂ N₂ : Matroid β}
    (h : M₁.IsQuotient N₁) (eM : M₁.Iso M₂) (eN : N₁.Iso N₂)
    (heq : ∀ x (hxM : x ∈ M₁.E) (hxN : x ∈ N₁.E),
      (eM.toEquiv ⟨x, hxM⟩ : β) = (eN.toEquiv ⟨x, hxN⟩ : β)) :
    M₂.IsQuotient N₂ := by
  have himg : ∀ ⦃S : Set α⦄, S ⊆ M₁.E → eM.image S = eN.image S := by
    intro S _
    ext y
    simp only [Iso.image_def, mem_image, mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨w, _, ⟨x, hxM, hxS, hxw⟩, rfl⟩
      have hxN : x ∈ N₁.E := h.ground_eq ▸ hxM
      have hw : w = (eN.toEquiv ⟨x, hxN⟩ : β) :=
        (congr_arg Subtype.val hxw).symm.trans (heq x hxM hxN)
      exact ⟨_, (eN.toEquiv ⟨x, hxN⟩).2, ⟨x, hxN, hxS, rfl⟩, hw.symm⟩
    · rintro ⟨w, _, ⟨x, hxN, hxS, hxw⟩, rfl⟩
      have hxM : x ∈ M₁.E := h.ground_eq.symm ▸ hxN
      have hw : w = (eM.toEquiv ⟨x, hxM⟩ : β) :=
        (congr_arg Subtype.val hxw).symm.trans (heq x hxM hxN).symm
      exact ⟨_, (eM.toEquiv ⟨x, hxM⟩).2, ⟨x, hxM, hxS, rfl⟩, hw.symm⟩
  have hE₂ : M₂.E = N₂.E := by
    rw [← eM.image_ground, himg Subset.rfl, h.ground_eq, eN.image_ground]
  refine isQuotient_iff_closure_subset.mpr ⟨hE₂, fun Z ↦ ?_⟩
  rw [← N₂.closure_inter_ground Z, ← M₂.closure_inter_ground Z, ← hE₂]
  set Y := Z ∩ M₂.E
  have hY : Y ⊆ M₂.E := inter_subset_right
  set X := eM.symm.image Y
  have hXM : X ⊆ M₁.E := eM.symm.image_subset_ground Y
  have hXN : X ⊆ N₁.E := hXM.trans_eq h.ground_eq
  have hYM : eM.image X = Y := eM.image_symm_image hY
  have hYN : eN.image X = Y := (himg hXM).symm.trans hYM
  calc
    N₂.closure Y = N₂.closure (eN.image X) := by rw [hYN]
    _ = eN.image (N₁.closure X) := eN.closure_image hXN
    _ = eM.image (N₁.closure X) :=
      (himg ((N₁.closure_subset_ground X).trans_eq h.ground_eq.symm)).symm
    _ ⊆ eM.image (M₁.closure X) := eM.image_mono (h.closure_subset X)
    _ = M₂.closure (eM.image X) := (eM.closure_image hXM).symm
    _ = M₂.closure Y := by rw [hYM]

/-- Equivalence of `IsQuotient` across bundled matroid isomorphisms `eM : M₁.Iso M₂` and
`eN : N₁.Iso N₂` on matroids sharing a common ground set `M₁.E = N₁.E`. -/
theorem Iso.isQuotient_iff {M₁ N₁ : Matroid α} {M₂ N₂ : Matroid β}
    (hE : M₁.E = N₁.E) (eM : M₁.Iso M₂) (eN : N₁.Iso N₂)
    (heq : ∀ x (hxM : x ∈ M₁.E) (hxN : x ∈ N₁.E),
      (eM.toEquiv ⟨x, hxM⟩ : β) = (eN.toEquiv ⟨x, hxN⟩ : β)) :
    M₁.IsQuotient N₁ ↔ M₂.IsQuotient N₂ := by
  refine ⟨fun h ↦ Iso.isQuotient h eM eN heq, fun h₂ ↦ Iso.isQuotient h₂ eM.symm eN.symm ?_⟩
  intro y hyM hyN
  obtain ⟨⟨x, hxM⟩, hx_eq⟩ := eM.toEquiv.surjective ⟨y, hyM⟩
  have hxN : x ∈ N₁.E := hE ▸ hxM
  have hy_eq : eN.toEquiv ⟨x, hxN⟩ = ⟨y, hyN⟩ :=
    Subtype.ext ((heq x hxM hxN).symm.trans (congr_arg Subtype.val hx_eq))
  simp [Iso.symm_toEquiv, ← hx_eq, ← hy_eq]

private lemma IsQuotient.mapEquiv (h : M.IsQuotient N) (e : α ≃ β) :
    (M.mapEquiv e).IsQuotient (N.mapEquiv e) :=
  Iso.isQuotient h (Iso.ofEquiv rfl) (Iso.ofEquiv rfl) (fun _ _ _ ↦ rfl)

/-- Transporting two matroids along an ambient equivalence `e : α ≃ β` preserves and reflects
`IsQuotient`. -/
@[simp] theorem mapEquiv_isQuotient_iff (e : α ≃ β) :
    (M.mapEquiv e).IsQuotient (N.mapEquiv e) ↔ M.IsQuotient N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mapEquiv e⟩
  have h' := h.mapEquiv e.symm
  have hsymm : ∀ P : Matroid α, (P.mapEquiv e).mapEquiv e.symm = P := fun P ↦
    ext_indep (by simp) fun I _ ↦ by simp
  rwa [hsymm M, hsymm N] at h'

end FlagAndElementaryQuotient

/-! ### 2. Addition and Integer Rank-Difference Criteria and Quotient Duality -/

section RankDiffAndDuality

variable {α : Type*} {M N : Matroid α} {A B : Set α}

/-- Unconditional addition-form rank-difference inequality for a quotient `M` of a finite-rank
matroid `N`: `M.rk B + N.rk A ≤ N.rk B + M.rk A` whenever `A ⊆ B`. -/
theorem IsQuotient.rk_add_le [RankFinite N] (h : M.IsQuotient N) (hAB : A ⊆ B) :
    M.rk B + N.rk A ≤ N.rk B + M.rk A := by
  have hle : (M ／ A).rk B ≤ (N ／ A).rk B := (h.contract A).rk_le B
  have hM := @contract_rk_add_rk_eq _ M h.rankFinite A B
  have hN := N.contract_rk_add_rk_eq A B
  rw [union_eq_self_of_subset_right hAB] at hM hN
  omega

private lemma rankFinite_of_rk_empty_bound (N : Matroid α) [RankFinite N]
    (h : ∀ ⦃F : Set α⦄, F ⊆ M.E → M.rk F ≤ N.rk F) : RankFinite M := by
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  refine hB₀.rankFinite_of_finite (by_contra fun hinf ↦ ?_)
  have hinf' : B₀.Infinite := hinf
  obtain ⟨F, hFB₀, _, hFcard⟩ := hinf'.exists_subset_ncard_eq (N.rank + 1)
  have hMF : M.rk F = N.rank + 1 := by rw [(hB₀.indep.subset hFB₀).rk_eq_ncard, hFcard]
  have hle : M.rk F ≤ N.rk F := h (hFB₀.trans hB₀.subset_ground)
  have hNF : N.rk F ≤ N.rank := N.rk_le_rank F
  omega

/-- White's rank-difference characterization of matroid quotients (subtraction-free addition form):
for `[RankFinite N]`, `M` is a quotient of `N` if and only if `M.E = N.E` and
`M.rk B + N.rk A ≤ N.rk B + M.rk A` for all `A ⊆ B ⊆ M.E`. -/
theorem isQuotient_iff_rk_add_le [RankFinite N] :
    M.IsQuotient N ↔
      M.E = N.E ∧ ∀ ⦃A B : Set α⦄, A ⊆ B → B ⊆ M.E → M.rk B + N.rk A ≤ N.rk B + M.rk A := by
  refine ⟨fun h ↦ ⟨h.ground_eq, fun A B hAB _ ↦ h.rk_add_le hAB⟩, fun ⟨hE, hadd⟩ ↦ ?_⟩
  have hfinM : RankFinite M := rankFinite_of_rk_empty_bound N fun F hF ↦ by
    have h0 := hadd (empty_subset F) hF
    rw [rk_empty, rk_empty, add_zero, add_zero] at h0
    exact h0
  refine isQuotient_iff_closure_subset.mpr ⟨hE, fun Z e heN ↦ ?_⟩
  rw [← N.closure_inter_ground Z] at heN
  rw [← M.closure_inter_ground Z, hE]
  set X := Z ∩ N.E
  have hX : X ⊆ M.E := inter_subset_right.trans_eq hE.symm
  have heNE : e ∈ N.E := N.closure_subset_ground X heN
  have heME : e ∈ M.E := hE ▸ heNE
  have hNRk : N.rk (insert e X) = N.rk X :=
    (N.mem_closure_iff_rk_insert_eq (N.isRkFinite_set X) heNE).mp heN
  have hle := hadd (subset_insert e X) (insert_subset heME hX)
  have hmono : M.rk X ≤ M.rk (insert e X) := @rk_mono _ M hfinM _ _ (subset_insert e X)
  have hMRk : M.rk (insert e X) = M.rk X := by omega
  exact (M.mem_closure_iff_rk_insert_eq (@isRkFinite_set _ M hfinM X) heME).mpr hMRk

/-- White's rank-difference characterization of matroid quotients (integer form): for
`[RankFinite N]`, `M` is a quotient of `N` if and only if `M.E = N.E` and
`(M.rk B : ℤ) - M.rk A ≤ (N.rk B : ℤ) - N.rk A` for all `A ⊆ B ⊆ M.E`. -/
theorem isQuotient_iff_int_rk_sub_le [RankFinite N] :
    M.IsQuotient N ↔
      M.E = N.E ∧ ∀ ⦃A B : Set α⦄, A ⊆ B → B ⊆ M.E →
        (M.rk B : ℤ) - M.rk A ≤ (N.rk B : ℤ) - N.rk A := by
  rw [isQuotient_iff_rk_add_le]
  refine and_congr_right fun _ ↦
    ⟨fun h A B hAB hBE ↦ by have := h hAB hBE; omega,
      fun h A B hAB hBE ↦ by have := h hAB hBE; omega⟩

/-- Whitney duality for matroid quotients: if `M` is a quotient of `N`, then `N✶` is a quotient of
`M✶`. -/
theorem IsQuotient.dual (h : M.IsQuotient N) : N✶.IsQuotient M✶ :=
  isQuotient_dual_iff.mp h

/-- Whitney duality reverses elementary quotients on finite matroids:
`M✶.IsElementaryQuotient N✶ ↔ N.IsElementaryQuotient M`. -/
@[simp] theorem dual_isElementaryQuotient_dual_iff [M.Finite] [N.Finite] :
    M✶.IsElementaryQuotient N✶ ↔ N.IsElementaryQuotient M := by
  rw [isElementaryQuotient_iff_rank, isElementaryQuotient_iff_rank, ← isQuotient_dual_iff]
  refine and_congr_right fun h ↦ ?_
  have hM := M.rank_add_dual_rank
  have hN := N.rank_add_dual_rank
  rw [h.ground_eq] at hN
  omega

end RankDiffAndDuality

/-! ### 3. Gale-Minimal and Gale-Maximal Bases -/

section GaleExtremalBases

variable {α : Type*} [LinearOrder α] [Fintype α] {M N : Matroid α} {B : Finset α} {x : α}

/-- The Gale-minimal base of a matroid `M` on a finite linearly ordered type `α`, consisting of all
`x ∈ M.E` not lying in the closure of the strictly smaller elements `{y ∈ M.E | y < x}`. -/
noncomputable def galeMinBase (M : Matroid α) : Finset α :=
  @Finset.filter α (fun x ↦ x ∈ M.E ∧ x ∉ M.closure {y ∈ M.E | y < x})
    (Classical.decPred _) Finset.univ

/-- Unfolded definition of `Matroid.galeMinBase`. -/
lemma galeMinBase_def (M : Matroid α) :
    M.galeMinBase =
      @Finset.filter α (fun x ↦ x ∈ M.E ∧ x ∉ M.closure {y ∈ M.E | y < x})
        (Classical.decPred _) Finset.univ := by
  unfold galeMinBase; rfl

/-- Membership characterization for `Matroid.galeMinBase`. -/
@[simp, grind =] theorem mem_galeMinBase_iff :
    x ∈ M.galeMinBase ↔ x ∈ M.E ∧ x ∉ M.closure {y ∈ M.E | y < x} := by
  simp [galeMinBase_def]

/-- Every element of `M.galeMinBase` lies in `M.E`. -/
theorem galeMinBase_subset_ground (M : Matroid α) : (M.galeMinBase : Set α) ⊆ M.E :=
  fun _ hx ↦ (mem_galeMinBase_iff.mp hx).1

/-- The set `M.galeMinBase` is independent in `M`. -/
theorem galeMinBase_indep (M : Matroid α) : M.Indep (M.galeMinBase : Set α) := by
  classical
  rw [indep_iff_forall_subset_not_isCircuit M.galeMinBase_subset_ground]
  intro C hCM hC
  let CF : Finset α := C.toFinite.toFinset
  have hCF_nonempty : CF.Nonempty := (Set.toFinite C).toFinset_nonempty.mpr hC.nonempty
  let m : α := CF.max' hCF_nonempty
  have hmC : m ∈ C := (Set.toFinite C).mem_toFinset.mp (CF.max'_mem hCF_nonempty)
  have hm_gale : m ∈ M.galeMinBase := hCM hmC
  have hsub : C \ {m} ⊆ {y ∈ M.E | y < m} := by
    rintro y ⟨hyC, hym⟩
    have hyCF : y ∈ CF := (Set.toFinite C).mem_toFinset.mpr hyC
    exact ⟨hC.subset_ground hyC, lt_of_le_of_ne (CF.le_max' y hyCF) hym⟩
  exact (mem_galeMinBase_iff.mp hm_gale).2
    (M.closure_subset_closure hsub (hC.mem_closure_sdiff_singleton_of_mem hmC))

/-- For every threshold `t : α`, the prefix `M.galeMinBase.filter (· ≤ t)` forms a basis of
`{y ∈ M.E | y ≤ t}` in `M`. -/
theorem galeMinBase_filter_le_isBasis (M : Matroid α) (t : α) :
    M.IsBasis ((M.galeMinBase.filter (· ≤ t) : Finset α) : Set α) {y ∈ M.E | y ≤ t} := by
  classical
  set It : Set α := ((M.galeMinBase.filter (· ≤ t) : Finset α) : Set α)
  have hIt_sub : It ⊆ {y ∈ M.E | y ≤ t} := fun y hy ↦ by
    simp only [It, Finset.mem_coe, Finset.mem_filter, mem_galeMinBase_iff] at hy
    exact ⟨hy.1.1, hy.2⟩
  have hIt_indep : M.Indep It :=
    M.galeMinBase_indep.subset fun y hy ↦ (Finset.mem_filter.mp hy).1
  refine hIt_indep.isBasis_of_subset_of_subset_closure hIt_sub fun y hy ↦ ?_
  by_contra hycl
  let Bad : Finset α := Finset.univ.filter fun z ↦ z ∈ M.E ∧ z ≤ t ∧ z ∉ M.closure It
  have hBad : Bad.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy.1, hy.2, hycl⟩⟩
  let z : α := Bad.min' hBad
  have hz : z ∈ M.E ∧ z ≤ t ∧ z ∉ M.closure It := (Finset.mem_filter.mp (Bad.min'_mem hBad)).2
  have hz_not_It : z ∉ It := fun hzIt ↦ hz.2.2 (M.mem_closure_of_mem' hzIt hz.1)
  have hz_not_gale : z ∉ M.galeMinBase := fun hzg ↦
    hz_not_It (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hzg, hz.2.1⟩))
  have hz_cl : z ∈ M.closure {w ∈ M.E | w < z} :=
    by_contra fun hnot ↦ hz_not_gale (mem_galeMinBase_iff.mpr ⟨hz.1, hnot⟩)
  have hlt_sub : {w ∈ M.E | w < z} ⊆ M.closure It := fun w ⟨hwE, hwz⟩ ↦ by_contra fun hwcl ↦
    not_lt_of_ge (Bad.min'_le w
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwE, hwz.le.trans hz.2.1, hwcl⟩)) hwz
  exact hz.2.2 (M.closure_subset_closure_of_subset_closure hlt_sub hz_cl)

/-- Prefix cardinality identity for `Matroid.galeMinBase`: the number of elements `≤ t` in
`M.galeMinBase` equals `M.rk {y | y ≤ t}`. -/
theorem card_galeMinBase_filter_le (M : Matroid α) (t : α) :
    (M.galeMinBase.filter (· ≤ t)).card = M.rk {y | y ≤ t} := by
  have hbasis := M.galeMinBase_filter_le_isBasis t
  have hset : {y ∈ M.E | y ≤ t} = {y | y ≤ t} ∩ M.E := by ext y; exact and_comm
  rw [← M.rk_inter_ground {y | y ≤ t}, ← hset, hbasis.rk_eq_ncard, Set.ncard_coe_finset]

/-- `M.galeMinBase` is a base of `M`. -/
theorem galeMinBase_isBase (M : Matroid α) : M.IsBase (M.galeMinBase : Set α) := by
  refine M.galeMinBase_indep.isBase_of_ground_subset_closure fun y hy ↦ ?_
  have hsub : ((M.galeMinBase.filter (· ≤ y) : Finset α) : Set α) ⊆ (M.galeMinBase : Set α) :=
    fun z hz ↦ (Finset.mem_filter.mp hz).1
  exact M.closure_subset_closure hsub
    ((M.galeMinBase_filter_le_isBasis y).subset_closure ⟨hy, le_rfl⟩)

/-- The cardinality of `M.galeMinBase` equals `M.rank`. -/
@[simp] theorem card_galeMinBase (M : Matroid α) : M.galeMinBase.card = M.rank := by
  rw [← Set.ncard_coe_finset, M.galeMinBase_isBase.ncard_eq_rank]

/-- `M.galeMinBase` is the minimum base of `M` in Gale dominance order (`Finset.GaleLe`). -/
theorem galeMinBase_galeLe_of_isBase (hB : M.IsBase (B : Set α)) : M.galeMinBase.GaleLe B := by
  rw [Finset.galeLe_iff_card_filter_le]
  refine ⟨by rw [card_galeMinBase, ← Set.ncard_coe_finset, hB.ncard_eq_rank], fun t ↦ ?_⟩
  rw [card_galeMinBase_filter_le, ← Set.ncard_coe_finset]
  have hind : M.Indep ((B.filter (· ≤ t) : Finset α) : Set α) :=
    hB.indep.subset fun y hy ↦ (Finset.mem_filter.mp hy).1
  rw [← hind.rk_eq_ncard]
  exact M.rk_mono fun y hy ↦ (Finset.mem_filter.mp hy).2

/-- Uniqueness characterization of `M.galeMinBase` as the Gale-minimum base of `M`. -/
theorem eq_galeMinBase_of_isBase_of_forall_galeLe (hB : M.IsBase (B : Set α))
    (hle : ∀ B' : Finset α, M.IsBase (B' : Set α) → B.GaleLe B') : B = M.galeMinBase :=
  (hle M.galeMinBase M.galeMinBase_isBase).antisymm (M.galeMinBase_galeLe_of_isBase hB)

/-- If `M` is a quotient of `N`, then `M.galeMinBase ⊆ N.galeMinBase`. -/
theorem IsQuotient.galeMinBase_subset (h : M.IsQuotient N) : M.galeMinBase ⊆ N.galeMinBase :=
  fun _ hx ↦ by
    rw [mem_galeMinBase_iff] at hx ⊢; rw [← h.ground_eq]
    exact ⟨hx.1, fun hcl ↦ hx.2 (h.closure_subset _ hcl)⟩

/-- The Gale-maximal base of a matroid `M` on a finite linearly ordered type `α`, consisting of all
`x ∈ M.E` not lying in the closure of the strictly larger elements `{y ∈ M.E | x < y}`. -/
noncomputable def galeMaxBase (M : Matroid α) : Finset α :=
  @Finset.filter α (fun x ↦ x ∈ M.E ∧ x ∉ M.closure {y ∈ M.E | x < y})
    (Classical.decPred _) Finset.univ

/-- Unfolded definition of `Matroid.galeMaxBase`. -/
lemma galeMaxBase_def (M : Matroid α) :
    M.galeMaxBase =
      @Finset.filter α (fun x ↦ x ∈ M.E ∧ x ∉ M.closure {y ∈ M.E | x < y})
        (Classical.decPred _) Finset.univ := by
  unfold galeMaxBase; rfl

/-- Membership characterization for `Matroid.galeMaxBase`. -/
@[simp, grind =] theorem mem_galeMaxBase_iff :
    x ∈ M.galeMaxBase ↔ x ∈ M.E ∧ x ∉ M.closure {y ∈ M.E | x < y} := by
  simp [galeMaxBase_def]

/-- Every element of `M.galeMaxBase` lies in `M.E`. -/
theorem galeMaxBase_subset_ground (M : Matroid α) : (M.galeMaxBase : Set α) ⊆ M.E :=
  fun _ hx ↦ (mem_galeMaxBase_iff.mp hx).1

/-- The set `M.galeMaxBase` is independent in `M`. -/
theorem galeMaxBase_indep (M : Matroid α) : M.Indep (M.galeMaxBase : Set α) := by
  classical
  rw [indep_iff_forall_subset_not_isCircuit M.galeMaxBase_subset_ground]
  intro C hCM hC
  let CF : Finset α := C.toFinite.toFinset
  have hCF_nonempty : CF.Nonempty := (Set.toFinite C).toFinset_nonempty.mpr hC.nonempty
  let m : α := CF.min' hCF_nonempty
  have hmC : m ∈ C := (Set.toFinite C).mem_toFinset.mp (CF.min'_mem hCF_nonempty)
  have hm_gale : m ∈ M.galeMaxBase := hCM hmC
  have hsub : C \ {m} ⊆ {y ∈ M.E | m < y} := by
    rintro y ⟨hyC, hym⟩
    have hyCF : y ∈ CF := (Set.toFinite C).mem_toFinset.mpr hyC
    exact ⟨hC.subset_ground hyC, lt_of_le_of_ne (CF.min'_le y hyCF) (Ne.symm hym)⟩
  exact (mem_galeMaxBase_iff.mp hm_gale).2
    (M.closure_subset_closure hsub (hC.mem_closure_sdiff_singleton_of_mem hmC))

/-- For every threshold `t : α`, the suffix `M.galeMaxBase.filter (t ≤ ·)` forms a basis of
`{y ∈ M.E | t ≤ y}` in `M`. -/
theorem galeMaxBase_filter_ge_isBasis (M : Matroid α) (t : α) :
    M.IsBasis ((M.galeMaxBase.filter (t ≤ ·) : Finset α) : Set α) {y ∈ M.E | t ≤ y} := by
  classical
  set Jt : Set α := ((M.galeMaxBase.filter (t ≤ ·) : Finset α) : Set α)
  have hJt_sub : Jt ⊆ {y ∈ M.E | t ≤ y} := fun y hy ↦ by
    simp only [Jt, Finset.mem_coe, Finset.mem_filter, mem_galeMaxBase_iff] at hy
    exact ⟨hy.1.1, hy.2⟩
  have hJt_indep : M.Indep Jt :=
    M.galeMaxBase_indep.subset fun y hy ↦ (Finset.mem_filter.mp hy).1
  refine hJt_indep.isBasis_of_subset_of_subset_closure hJt_sub fun y hy ↦ ?_
  by_contra hycl
  let Bad : Finset α := Finset.univ.filter fun z ↦ z ∈ M.E ∧ t ≤ z ∧ z ∉ M.closure Jt
  have hBad : Bad.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy.1, hy.2, hycl⟩⟩
  let z : α := Bad.max' hBad
  have hz : z ∈ M.E ∧ t ≤ z ∧ z ∉ M.closure Jt := (Finset.mem_filter.mp (Bad.max'_mem hBad)).2
  have hz_not_Jt : z ∉ Jt := fun hzJt ↦ hz.2.2 (M.mem_closure_of_mem' hzJt hz.1)
  have hz_not_gale : z ∉ M.galeMaxBase := fun hzg ↦
    hz_not_Jt (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hzg, hz.2.1⟩))
  have hz_cl : z ∈ M.closure {w ∈ M.E | z < w} :=
    by_contra fun hnot ↦ hz_not_gale (mem_galeMaxBase_iff.mpr ⟨hz.1, hnot⟩)
  have hgt_sub : {w ∈ M.E | z < w} ⊆ M.closure Jt := fun w ⟨hwE, hzw⟩ ↦ by_contra fun hwcl ↦
    not_lt_of_ge (Bad.le_max' w
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwE, hz.2.1.trans hzw.le, hwcl⟩)) hzw
  exact hz.2.2 (M.closure_subset_closure_of_subset_closure hgt_sub hz_cl)

/-- Suffix cardinality identity for `Matroid.galeMaxBase`: the number of elements `≥ t` in
`M.galeMaxBase` equals `M.rk {y | t ≤ y}`. -/
theorem card_galeMaxBase_filter_ge (M : Matroid α) (t : α) :
    (M.galeMaxBase.filter (t ≤ ·)).card = M.rk {y | t ≤ y} := by
  have hbasis := M.galeMaxBase_filter_ge_isBasis t
  have hset : {y ∈ M.E | t ≤ y} = {y | t ≤ y} ∩ M.E := by ext y; exact and_comm
  rw [← M.rk_inter_ground {y | t ≤ y}, ← hset, hbasis.rk_eq_ncard, Set.ncard_coe_finset]

/-- `M.galeMaxBase` is a base of `M`. -/
theorem galeMaxBase_isBase (M : Matroid α) : M.IsBase (M.galeMaxBase : Set α) := by
  refine M.galeMaxBase_indep.isBase_of_ground_subset_closure fun y hy ↦ ?_
  have hsub : ((M.galeMaxBase.filter (y ≤ ·) : Finset α) : Set α) ⊆ (M.galeMaxBase : Set α) :=
    fun z hz ↦ (Finset.mem_filter.mp hz).1
  exact M.closure_subset_closure hsub
    ((M.galeMaxBase_filter_ge_isBasis y).subset_closure ⟨hy, le_rfl⟩)

/-- The cardinality of `M.galeMaxBase` equals `M.rank`. -/
@[simp] theorem card_galeMaxBase (M : Matroid α) : M.galeMaxBase.card = M.rank := by
  rw [← Set.ncard_coe_finset, M.galeMaxBase_isBase.ncard_eq_rank]

/-- `M.galeMaxBase` is the maximum base of `M` in Gale dominance order (`Finset.GaleLe`). -/
theorem galeLe_galeMaxBase_of_isBase (hB : M.IsBase (B : Set α)) : B.GaleLe M.galeMaxBase := by
  rw [Finset.galeLe_iff_card_filter_ge]
  refine ⟨by rw [card_galeMaxBase, ← Set.ncard_coe_finset, hB.ncard_eq_rank], fun t ↦ ?_⟩
  rw [card_galeMaxBase_filter_ge, ← Set.ncard_coe_finset]
  have hind : M.Indep ((B.filter (t ≤ ·) : Finset α) : Set α) :=
    hB.indep.subset fun y hy ↦ (Finset.mem_filter.mp hy).1
  rw [← hind.rk_eq_ncard]
  exact M.rk_mono fun y hy ↦ (Finset.mem_filter.mp hy).2

/-- Uniqueness characterization of `M.galeMaxBase` as the Gale-maximum base of `M`. -/
theorem eq_galeMaxBase_of_isBase_of_forall_galeLe (hB : M.IsBase (B : Set α))
    (hle : ∀ B' : Finset α, M.IsBase (B' : Set α) → B'.GaleLe B) : B = M.galeMaxBase :=
  (M.galeLe_galeMaxBase_of_isBase hB).antisymm (hle M.galeMaxBase M.galeMaxBase_isBase)

/-- If `M` is a quotient of `N`, then `M.galeMaxBase ⊆ N.galeMaxBase`. -/
theorem IsQuotient.galeMaxBase_subset (h : M.IsQuotient N) : M.galeMaxBase ⊆ N.galeMaxBase :=
  fun _ hx ↦ by
    rw [mem_galeMaxBase_iff] at hx ⊢; rw [← h.ground_eq]
    exact ⟨hx.1, fun hcl ↦ hx.2 (h.closure_subset _ hcl)⟩

private lemma sdiff_univ_galeLe_iff (S T : Finset α) :
    (Finset.univ \ T).GaleLe (Finset.univ \ S) ↔ S.GaleLe T := by
  rw [Finset.galeLe_iff_card_filter_le, Finset.galeLe_iff_card_filter_le]
  have hS : (Finset.univ \ S).card + S.card = (Finset.univ : Finset α).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hT : (Finset.univ \ T).card + T.card = (Finset.univ : Finset α).card :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  have hfilt : ∀ (U : Finset α) (x : α),
      ((Finset.univ \ U).filter (· ≤ x)).card + (U.filter (· ≤ x)).card =
        ((Finset.univ : Finset α).filter (· ≤ x)).card := fun U x ↦ by
    have heq : (Finset.univ \ U).filter (· ≤ x) =
        ((Finset.univ : Finset α).filter (· ≤ x)) \ (U.filter (· ≤ x)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ha, hx⟩ ↦ ⟨hx, fun h ↦ ha h.1⟩, fun ⟨hx, ha⟩ ↦ ⟨fun hU ↦ ha ⟨hU, hx⟩, hx⟩⟩
    rw [heq]
    exact Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset_filter (· ≤ x) (Finset.subset_univ U))
  refine ⟨fun ⟨hcard, hle⟩ ↦ ⟨by omega, fun x ↦ ?_⟩, fun ⟨hcard, hle⟩ ↦ ⟨by omega, fun x ↦ ?_⟩⟩
  · have hSx := hfilt S x; have hTx := hfilt T x; have hx := hle x; omega
  · have hSx := hfilt S x; have hTx := hfilt T x; have hx := hle x; omega

/-- For a matroid `M` with full ground set `M.E = Set.univ`, the Gale-minimal base of the dual `M✶`
is the complement `Finset.univ \ M.galeMaxBase`. -/
theorem galeMinBase_dual (hE : M.E = Set.univ) :
    M✶.galeMinBase = Finset.univ \ M.galeMaxBase := by
  symm
  refine M✶.eq_galeMinBase_of_isBase_of_forall_galeLe ?_ fun B' hB' ↦ ?_
  · rw [Finset.coe_sdiff, Finset.coe_univ, dual_isBase_iff (by simp [hE]), hE,
      sdiff_sdiff_right_self, univ_inter]
    exact M.galeMaxBase_isBase
  · rw [dual_isBase_iff (by simp [hE]), hE] at hB'
    have hB'compl : M.IsBase (((Finset.univ \ B' : Finset α) : Set α)) := by
      simpa only [Finset.coe_sdiff, Finset.coe_univ] using hB'
    have hgale := (sdiff_univ_galeLe_iff (Finset.univ \ B') M.galeMaxBase).mpr
      (M.galeLe_galeMaxBase_of_isBase hB'compl)
    rwa [sdiff_sdiff_eq_self (Finset.subset_univ B')] at hgale

/-- For a matroid `M` with full ground set `M.E = Set.univ`, the Gale-maximal base of the dual `M✶`
is the complement `Finset.univ \ M.galeMinBase`. -/
theorem galeMaxBase_dual (hE : M.E = Set.univ) :
    M✶.galeMaxBase = Finset.univ \ M.galeMinBase := by
  have h := M✶.galeMinBase_dual (by rw [dual_ground, hE])
  rw [dual_dual] at h
  rw [h, sdiff_sdiff_eq_self (Finset.subset_univ M✶.galeMaxBase)]

private lemma exists_perm_lt_iff_mem {β : Type*} [LinearOrder β] [Finite β]
    {X : Set β} {e : β} (heX : e ∉ X) :
    ∃ σ : Equiv.Perm β, ∀ a : β, σ a < σ e ↔ a ∈ X := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let S : Finset β := X.toFinite.toFinset
  have heS : e ∉ S := by simpa [S] using heX
  have hlt : S.card < Fintype.card β := by
    have hcard := Finset.card_le_card (Finset.subset_univ (insert e S))
    rw [Finset.card_insert_of_notMem heS, Finset.card_univ] at hcard
    omega
  let ψ : Fin (Fintype.card β) ≃o ↥(Finset.univ : Finset β) :=
    Finset.univ.orderIsoOfFin Finset.card_univ
  let φEmb : Fin (Fintype.card β) ↪ β :=
    ⟨fun i ↦ (ψ i).1, fun _ _ h ↦ ψ.injective (Subtype.ext h)⟩
  let k : Fin (Fintype.card β) := ⟨S.card, hlt⟩
  let x₀ : β := (ψ k).1
  let T : Finset β := (Finset.univ.filter fun i : Fin (Fintype.card β) ↦ i.val < S.card).map φEmb
  have hT_mem : ∀ z : β, z ∈ T ↔ z < x₀ := by
    intro z
    simp only [T, x₀, φEmb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hiz⟩ ↦ hiz ▸ (ψ.strictMono hi : (ψ i).1 < (ψ k).1), fun hzx ↦ ?_⟩
    let iz : Fin (Fintype.card β) := ψ.symm ⟨z, Finset.mem_univ z⟩
    have hiz_eq : (ψ iz).1 = z := congr_arg Subtype.val (ψ.apply_symm_apply ⟨z, Finset.mem_univ z⟩)
    exact ⟨iz, ψ.lt_iff_lt.mp (show (ψ iz).1 < (ψ k).1 by rwa [hiz_eq]), hiz_eq⟩
  have hx₀T : x₀ ∉ T := fun hmem ↦ lt_irrefl x₀ ((hT_mem x₀).mp hmem)
  have hST : S.card = T.card := by
    simp only [T, Finset.card_map, Fin.card_filter_val_lt, Nat.min_eq_right hlt.le]
  let eST : ↥S ≃ ↥T := Fintype.equivOfCardEq (by simp [hST])
  let U : Finset β := Finset.univ \ insert e S
  let V : Finset β := Finset.univ \ insert x₀ T
  have hUV : U.card = V.card := by
    have hU := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert e S))
    have hV := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert x₀ T))
    rw [Finset.card_insert_of_notMem heS] at hU
    rw [Finset.card_insert_of_notMem hx₀T, ← hST] at hV
    dsimp only [U, V]; omega
  let eUV : ↥U ≃ ↥V := Fintype.equivOfCardEq (by simp [hUV])
  have hmU : ∀ a, a ≠ e → a ∉ S → a ∈ U := fun a hne hnS ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simp [hne, hnS]⟩
  let σFun : β → β := fun a ↦
    if hae : a = e then x₀
    else if haS : a ∈ S then (eST ⟨a, haS⟩).1
    else (eUV ⟨a, hmU a hae haS⟩).1
  have hpart : ∀ a, (σFun a = x₀ ↔ a = e) ∧ (σFun a ∈ T ↔ a ∈ S) := fun a ↦ by
    dsimp only [σFun]; split_ifs with hae haS
    · exact ⟨iff_of_true rfl hae, iff_of_false hx₀T (hae ▸ heS)⟩
    · exact ⟨iff_of_false (fun h ↦ hx₀T (h ▸ (eST ⟨a, haS⟩).2)) hae,
        iff_of_true (eST ⟨a, haS⟩).2 haS⟩
    · have haV := (Finset.mem_sdiff.mp (eUV ⟨a, hmU a hae haS⟩).2).2
      exact ⟨iff_of_false (fun h ↦ haV (h ▸ Finset.mem_insert_self x₀ T)) hae,
        iff_of_false (fun h ↦ haV (Finset.mem_insert_of_mem h)) haS⟩
  have hinj : Function.Injective σFun := fun a b hab ↦ by
    have he_iff : a = e ↔ b = e := (hpart a).1.symm.trans (hab ▸ (hpart b).1)
    have hS_iff : a ∈ S ↔ b ∈ S := (hpart a).2.symm.trans (hab ▸ (hpart b).2)
    by_cases hae : a = e
    · exact hae.trans (he_iff.mp hae).symm
    · have hbe : b ≠ e := mt he_iff.mpr hae
      by_cases haS : a ∈ S
      · have hbS : b ∈ S := hS_iff.mp haS
        simp only [σFun, ↓reduceDIte, hae, hbe, haS, hbS] at hab
        exact congr_arg Subtype.val (eST.injective (Subtype.ext hab))
      · have hbS : b ∉ S := mt hS_iff.mpr haS
        simp only [σFun, ↓reduceDIte, hae, hbe, haS, hbS] at hab
        exact congr_arg Subtype.val (eUV.injective (Subtype.ext hab))
  refine ⟨Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hinj), fun a ↦ ?_⟩
  change σFun a < σFun e ↔ a ∈ X
  rw [(hpart e).1.mpr rfl, ← hT_mem, (hpart a).2]
  simp [S]

/-- All-permutations characterization of matroid quotients: `M` is a quotient of `N` if and only if
`M.E = N.E` and `(M.mapEquiv σ).galeMinBase ⊆ (N.mapEquiv σ).galeMinBase` for every permutation
`σ : Equiv.Perm α`. -/
theorem isQuotient_iff_forall_perm_galeMinBase_subset :
    M.IsQuotient N ↔
      M.E = N.E ∧ ∀ σ : Equiv.Perm α, (M.mapEquiv σ).galeMinBase ⊆ (N.mapEquiv σ).galeMinBase := by
  refine ⟨fun h ↦ ⟨h.ground_eq, fun σ ↦ ((mapEquiv_isQuotient_iff σ).mpr h).galeMinBase_subset⟩,
    fun ⟨hE, hperm⟩ ↦ isQuotient_iff_closure_subset.mpr ⟨hE, fun Z e heN ↦ ?_⟩⟩
  rw [← N.closure_inter_ground Z] at heN
  rw [← M.closure_inter_ground Z, hE]
  set X := Z ∩ N.E
  have hX : X ⊆ M.E := inter_subset_right.trans_eq hE.symm
  by_contra heM
  have heME : e ∈ M.E := hE ▸ N.closure_subset_ground X heN
  have heX : e ∉ X := fun hxX ↦ heM (M.mem_closure_of_mem' hxX heME)
  obtain ⟨σ, hσ⟩ := exists_perm_lt_iff_mem heX
  have hpre : ∀ E₀ : Set α, E₀ = M.E → σ ⁻¹' {y ∈ σ '' E₀ | y < σ e} = X := fun E₀ hE₀ ↦ by
    ext a
    simp only [mem_preimage, mem_ofPred_eq, σ.injective.mem_set_image, hE₀, hσ]
    exact ⟨fun h ↦ h.2, fun haX ↦ ⟨hX haX, haX⟩⟩
  have hmem_M : σ e ∈ (M.mapEquiv σ).galeMinBase := by
    rw [mem_galeMinBase_iff, mapEquiv_ground_eq, mapEquiv_eq_map, map_closure_eq,
      σ.injective.mem_set_image, σ.injective.mem_set_image, hpre M.E rfl]
    exact ⟨heME, heM⟩
  have hnot_N : σ e ∉ (N.mapEquiv σ).galeMinBase := by
    rw [mem_galeMinBase_iff, mapEquiv_ground_eq, mapEquiv_eq_map, map_closure_eq,
      σ.injective.mem_set_image, σ.injective.mem_set_image, hpre N.E hE.symm]
    exact fun h ↦ h.2 heN
  exact hnot_N (hperm σ hmem_M)

end GaleExtremalBases

/-! ### 4. Uniform Matroid Quotients and Single-Order Sharpness -/

section UniformAndSharpness

variable {α : Type*} {E : Set α} {k l n : ℕ}

/-- On any ground set `E : Set α`, the uniform matroid `unifOn E k` is a quotient of `unifOn E l`
whenever `k ≤ l`. -/
theorem unifOn_isQuotient_unifOn (hkl : k ≤ l) :
    (Matroid.unifOn E k).IsQuotient (Matroid.unifOn E l) := by
  refine isQuotient_iff_forall_isCircuit_sUnion.mpr ⟨rfl, fun C hC ↦ ?_⟩
  rw [unifOn_isCircuit_iff] at hC
  refine ⟨{C' | C' ⊆ C ∧ C'.encard = k + 1}, fun C' hC' ↦
    unifOn_isCircuit_iff.mpr ⟨hC'.1.trans hC.1, hC'.2⟩,
    subset_antisymm (fun e heC ↦ ?_) (sUnion_subset fun C' hC' ↦ hC'.1)⟩
  have hfin : (C \ {e}).Finite :=
    (finite_of_encard_le_coe (k := l + 1) (by simp [hC.2])).subset sdiff_subset
  have h1 := encard_sdiff_singleton_add_one heC
  rw [hC.2, ← hfin.cast_ncard_eq] at h1
  have h1' : (((C \ {e}).ncard + 1 : ℕ) : ℕ∞) = ((l + 1 : ℕ) : ℕ∞) := by simpa using h1
  have h2 : (C \ {e}).ncard = l := by have := Nat.cast_inj.mp h1'; omega
  have hle : (k : ℕ∞) ≤ (C \ {e}).encard := by rw [← hfin.cast_ncard_eq, h2]; exact mod_cast hkl
  obtain ⟨I, hIC, hIcard⟩ := exists_subset_encard_eq hle
  refine mem_sUnion.mpr ⟨insert e I, ⟨insert_subset heC (hIC.trans sdiff_subset), ?_⟩,
    mem_insert e I⟩
  rw [encard_insert_of_notMem (fun hm ↦ (hIC hm).2 rfl), hIcard]

/-- On `Fin n`, `unif k n` is a quotient of `unif l n` whenever `k ≤ l`. -/
theorem unif_isQuotient_unif (hkl : k ≤ l) :
    (Matroid.unif k n).IsQuotient (Matroid.unif l n) := by
  rw [unif_def, unif_def]
  exact unifOn_isQuotient_unifOn hkl

/-- On `Fin n`, `unif k n` is an elementary quotient of `unif (k + 1) n` whenever `k + 1 ≤ n`. -/
theorem unif_isElementaryQuotient_unif (hkn : k + 1 ≤ n) :
    (Matroid.unif k n).IsElementaryQuotient (Matroid.unif (k + 1) n) := by
  rw [isElementaryQuotient_iff_rank]
  refine ⟨unif_isQuotient_unif (Nat.le_succ k), ?_⟩
  rw [unif_rank_eq, unif_rank_eq, Nat.min_eq_right (Nat.le_of_succ_le hkn), Nat.min_eq_right hkn]

/-- Sharpness of the all-permutations quotient characterization on `Fin 4`: there exist matroids
`M` and `N` with `M.E = N.E = Set.univ` satisfying both `M.galeMinBase ⊆ N.galeMinBase` and
`M.galeMaxBase ⊆ N.galeMaxBase` in the standard linear order on `Fin 4`, yet `¬ M.IsQuotient N`. -/
theorem exists_galeMinBase_galeMaxBase_subset_not_isQuotient :
    ∃ M N : Matroid (Fin 4),
      M.E = N.E ∧
      M.galeMinBase ⊆ N.galeMinBase ∧
      M.galeMaxBase ⊆ N.galeMaxBase ∧
      ¬ M.IsQuotient N := by
  let M : Matroid (Fin 4) := (Matroid.unifOn ({0, 3} : Set (Fin 4)) 1) ↾ Set.univ
  let N : Matroid (Fin 4) := Matroid.unif 2 4
  have h03_circ : M.IsCircuit ({0, 3} : Set (Fin 4)) := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, restrict_indep_iff,
      unifOn_indep_iff, restrict_ground_eq]
    refine ⟨⟨fun ⟨⟨_, hc⟩, _⟩ ↦ ?_, subset_univ _⟩, fun e he ↦ ?_⟩
    · have hc2 : ({0, 3} : Set (Fin 4)).encard = ((2 : ℕ) : ℕ∞) := encard_pair (by decide)
      rw [hc2] at hc
      exact absurd ((Nat.cast_le (α := ℕ∞)).mp hc) (by omega)
    · rw [restrict_indep_iff, unifOn_indep_iff]
      rcases he with rfl | rfl
      · have hs : ({0, 3} : Set (Fin 4)) \ {0} = {3} := by ext x; fin_cases x <;> simp
        rw [hs]; exact ⟨⟨by simp, by simp⟩, subset_univ _⟩
      · have hs : ({0, 3} : Set (Fin 4)) \ {3} = {0} := by ext x; fin_cases x <;> simp
        rw [hs]; exact ⟨⟨by simp, by simp⟩, subset_univ _⟩
  refine ⟨M, N, rfl, fun x hx ↦ ?_, fun x hx ↦ ?_, fun hquot ↦ ?_⟩
  · rw [mem_galeMinBase_iff] at hx ⊢
    have hx03 : x ∈ ({0, 3} : Set (Fin 4)) := by
      by_contra hnot
      exact hx.2 (by simp [M, restrict_closure_eq', hnot])
    rcases hx03 with rfl | rfl
    · refine ⟨mem_univ 0, ?_⟩
      have hemp : {y ∈ N.E | y < (0 : Fin 4)} = ∅ := by ext y; simp
      rw [hemp, closure_empty, ← isLoop_iff]
      exact fun hl ↦ hl.not_indep_of_mem (mem_singleton 0) (by simp [N])
    · exfalso
      have h03 : ({0, 3} : Set (Fin 4)) \ {3} ⊆ {y ∈ M.E | y < 3} := by
        intro y hy; dsimp only [M]; fin_cases y <;> simp_all
      exact hx.2 (M.closure_subset_closure h03 (h03_circ.mem_closure_sdiff_singleton_of_mem
        (by simp)))
  · rw [mem_galeMaxBase_iff] at hx ⊢
    have hx03 : x ∈ ({0, 3} : Set (Fin 4)) := by
      by_contra hnot
      exact hx.2 (by simp [M, restrict_closure_eq', hnot])
    rcases hx03 with rfl | rfl
    · exfalso
      have h30 : ({0, 3} : Set (Fin 4)) \ {0} ⊆ {y ∈ M.E | 0 < y} := by
        intro y hy; dsimp only [M]; fin_cases y <;> simp_all
      exact hx.2 (M.closure_subset_closure h30 (h03_circ.mem_closure_sdiff_singleton_of_mem
        (by simp)))
    · refine ⟨mem_univ 3, ?_⟩
      have hemp : {y ∈ N.E | (3 : Fin 4) < y} = ∅ := by
        ext y; dsimp only [N]; rw [unif_ground]
        simp only [mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false, not_lt]
        fin_cases y <;> decide
      rw [hemp, closure_empty, ← isLoop_iff]
      exact fun hl ↦ hl.not_indep_of_mem (mem_singleton 3) (by simp [N])
  · have hsub := hquot.rk_sub_le (show ({1, 2} : Set (Fin 4)) ⊆ {0, 1, 2} by intro y; aesop)
    have hMrk12 : M.rk ({1, 2} : Set (Fin 4)) = 0 := by
      obtain ⟨I, hI⟩ := M.exists_isBasis ({1, 2} : Set (Fin 4)) (subset_univ _)
      have hIemp : I = ∅ := subset_empty_iff.mp fun y hy ↦ by
        have hy03 : y ∈ ({0, 3} : Set (Fin 4)) :=
          (unifOn_indep_iff.mp (restrict_indep_iff.mp hI.indep).1).1 hy
        have hy12 : y ∈ ({1, 2} : Set (Fin 4)) := hI.subset hy
        fin_cases y <;> simp_all
      rw [hI.rk_eq_ncard, hIemp, ncard_empty]
    have hMind0 : M.Indep {(0 : Fin 4)} := by
      dsimp only [M]; rw [restrict_indep_iff, unifOn_indep_iff]; exact ⟨⟨by simp, by simp⟩, by simp⟩
    have hMrk012 : 1 ≤ M.rk ({0, 1, 2} : Set (Fin 4)) := by
      have h1 : M.rk {(0 : Fin 4)} = 1 := by rw [hMind0.rk_eq_ncard, ncard_singleton]
      exact h1 ▸ M.rk_mono (by simp)
    have hNrk12 : N.rk ({1, 2} : Set (Fin 4)) = 2 := by
      dsimp only [N]; rw [unif_rk_eq]; have : ({1, 2} : Set (Fin 4)).ncard = 2 :=
        ncard_pair (by decide); omega
    have hNrk012 : N.rk ({0, 1, 2} : Set (Fin 4)) ≤ 2 := by
      dsimp only [N]; rw [unif_rk_eq]; exact Nat.min_le_right _ _
    omega

end UniformAndSharpness

end Matroid

end
