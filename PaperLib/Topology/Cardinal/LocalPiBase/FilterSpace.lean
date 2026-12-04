module

public import PaperLib.Order.Filter.Character.Defs
public import PaperLib.Order.Filter.Character.Uniform
public import PaperLib.Topology.Cardinal.LocalPiBase.Chains
public import Mathlib.Topology.Separation.CompletelyRegular

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# One-Point Filter Spaces, Trace Preservation, Extensions, and Sum Lemmas

This module constructs the one-point filter space $X(\mathcal{F}) = S \cup \{p\}$
(`PaperLib.TopologicalSpace.FilterSpace F`) for any filter $\mathcal{F}$ on $S$, establishes its
topological properties when $\mathcal{F}$ is free (Hausdorff, zero-dimensional, Tychonoff,
cardinality $\#S$, unique non-isolated point $p$, and all four $\pi$-characters equal to $\aleph_0$
at every isolated point), proves the trace correspondence for local $\pi$-bases, the
filter-extension formula for centered local $\pi$-character, the binary and finite filter-sum
character formulas, the linked local $\pi$-character bounds for ultrafilter sums, and the exact
local $\pi$-characters of uniform ultrafilter spaces.

## Main definitions

- `PaperLib.TopologicalSpace.FilterSpace`, `PaperLib.TopologicalSpace.FilterSpace.pt`,
  `PaperLib.TopologicalSpace.FilterSpace.of`, `PaperLib.TopologicalSpace.FilterSpace.trace`,
  `PaperLib.TopologicalSpace.FilterSpace.nbhd`,
  `PaperLib.TopologicalSpace.FilterSpace.instTopologicalSpace`: one-point filter space and its
  topology.

## Main results

- `PaperLib.TopologicalSpace.FilterSpace.t2Space`,
  `PaperLib.TopologicalSpace.FilterSpace.zeroDimensionalSpace`,
  `PaperLib.TopologicalSpace.FilterSpace.t35Space`,
  `PaperLib.TopologicalSpace.FilterSpace.card_nonIsolatedPoints_eq_one`: separation,
  zero-dimensionality, and unique non-isolated point for free filters.
- `PaperLib.TopologicalSpace.FilterSpace.isLocalPiBaseAt_pt_iff_trace_isCoinitial`,
  `PaperLib.TopologicalSpace.FilterSpace.infinite_biInter_trace_of_isCentered`: trace preservation
  for linkedness, $r$-linkedness, centeredness, chains, and infinite trace intersections.
- `PaperLib.TopologicalSpace.FilterSpace.centeredPiCharacterAt_pt_eq_sInf_character`: exact
  expression
  $\pi\chi_c(p, X(\mathcal{F})) = \min\{\chi(\mathcal{G}) : \mathcal{G} \ge_{\mathrm{set}}
  \mathcal{F} \text{ proper}\}$.
- `PaperLib.TopologicalSpace.FilterSpace.piCharacterAt_pt_sum`,
  `PaperLib.TopologicalSpace.FilterSpace.centeredPiCharacterAt_pt_sum`,
  `PaperLib.TopologicalSpace.FilterSpace.hasDecreasingLocalPiBaseAt_pt_sum_iff`,
  `PaperLib.TopologicalSpace.FilterSpace.decreasingPiCharacterAt_pt_sum_of_both`,
  `PaperLib.TopologicalSpace.FilterSpace.piCharacterAt_pt_iSup`,
  `PaperLib.TopologicalSpace.FilterSpace.centeredPiCharacterAt_pt_iSup`,
  `PaperLib.TopologicalSpace.FilterSpace.hasDecreasingLocalPiBaseAt_pt_iSup_iff`,
  `PaperLib.TopologicalSpace.FilterSpace.decreasingPiCharacterAt_pt_iSup`: binary and finite sum
  formulas.
- `PaperLib.TopologicalSpace.FilterSpace.le_linkedPiCharacterAt_pt_ultrafilter_sum`,
  `PaperLib.TopologicalSpace.FilterSpace.linkedPiCharacterAt_pt_ultrafilter_sum_le`: linked local
  $\pi$-character bounds for $\mathcal{U} \oplus \mathcal{F}$.
- `PaperLib.TopologicalSpace.FilterSpace.piCharactersAt_pt_ultrafilter`: exact local
  $\pi$-characters and absence of decreasing local $\pi$-bases for $X(\mathcal{U})$.

## References

- N. Bourbaki, *General Topology*, Springer, 1989, doi:10.1007/978-3-642-61703-4.
- R. C. Walker, *The Stone–Čech Compactification*, Springer, 1974,
  doi:10.1007/978-3-642-61935-9.
- R. Hodel, *Cardinal Functions I*, Handbook of Set-Theoretic Topology, North-Holland, 1984,
  doi:10.1016/b978-0-444-86580-9.50004-5.
-/

public section

open Cardinal Filter Set Topology

universe u v

namespace PaperLib.TopologicalSpace

section FilterSpaceDef

/-- Carrier type $X(\mathcal{F}) = S \cup \{p\}$ of the one-point filter space associated with a
filter $\mathcal{F}$ on $S$. -/
@[ext]
structure FilterSpace {S : Type u} (F : Filter S) where
  /-- Underlying `Option S` value (`none` represents the non-isolated point, `some s` represents
  `s : S`). -/
  toOption : Option S

namespace FilterSpace

section BasicAPI

variable {S : Type u} {F : Filter S}

/-- The distinguished point $p$ of `FilterSpace F`. -/
def pt : FilterSpace F :=
  ⟨none⟩

/-- Injection of the ground set $S$ into `FilterSpace F`. -/
def of (s : S) : FilterSpace F :=
  ⟨some s⟩

lemma pt_def : (pt : FilterSpace F) = ⟨none⟩ := by
  rfl

lemma of_def (s : S) : (of s : FilterSpace F) = ⟨some s⟩ := by
  rfl

@[simp]
lemma of_ne_pt (s : S) : (of s : FilterSpace F) ≠ pt :=
  fun h ↦ Option.some_ne_none s (congrArg FilterSpace.toOption h)

@[simp]
lemma pt_ne_of (s : S) : (pt : FilterSpace F) ≠ of s :=
  (of_ne_pt s).symm

@[simp, grind =]
lemma of_inj {s₁ s₂ : S} : (of s₁ : FilterSpace F) = of s₂ ↔ s₁ = s₂ :=
  ⟨fun h ↦ Option.some.inj (congrArg FilterSpace.toOption h), congrArg of⟩

lemma of_injective : Function.Injective (of : S → FilterSpace F) :=
  fun _ _ h ↦ of_inj.mp h

lemma eq_pt_or_exists_of (x : FilterSpace F) : x = pt ∨ ∃ s : S, x = of s := by
  rcases x with ⟨_ | s⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s, rfl⟩

variable (F) in
/-- Canonical bijection `FilterSpace F ≃ Option S`. -/
def equivOption : FilterSpace F ≃ Option S where
  toFun := FilterSpace.toOption
  invFun := FilterSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma equivOption_apply (x : FilterSpace F) : equivOption F x = x.toOption := by
  rfl

@[simp, grind =]
lemma equivOption_symm_apply (o : Option S) : (equivOption F).symm o = ⟨o⟩ := by
  rfl

/-- Cardinality of `FilterSpace F` equals `#S` whenever `S` is infinite. -/
theorem card_eq_mk_of_infinite [Infinite S] : #(FilterSpace F) = #S := by
  rw [Cardinal.mk_congr (equivOption F), Cardinal.mk_option]
  refine le_antisymm ?_ le_self_add
  exact (add_le_add le_rfl (Cardinal.one_lt_aleph0.le.trans (Cardinal.aleph0_le_mk S))).trans
    (Cardinal.add_eq_self (Cardinal.infinite_iff.mp ‹Infinite S›)).le

/-- Cardinality of `FilterSpace F` equals `#S` whenever `F` is free. -/
theorem card_eq_mk (hF : F.IsFree) : #(FilterSpace F) = #S :=
  @card_eq_mk_of_infinite S F hF.infinite

/-- Trace `B ∩ S` of a subset `B ⊆ FilterSpace F`. -/
def trace (B : Set (FilterSpace F)) : Set S :=
  of ⁻¹' B

lemma trace_def (B : Set (FilterSpace F)) : trace B = of ⁻¹' B := by
  rfl

@[simp, grind =]
lemma mem_trace_iff {B : Set (FilterSpace F)} {s : S} : s ∈ trace B ↔ of s ∈ B :=
  Iff.rfl

@[simp]
lemma trace_inter (B₁ B₂ : Set (FilterSpace F)) : trace (B₁ ∩ B₂) = trace B₁ ∩ trace B₂ := by
  rfl

@[simp]
lemma trace_iInter {ι : Type*} (B : ι → Set (FilterSpace F)) :
    trace (⋂ i, B i) = ⋂ i, trace (B i) :=
  Set.preimage_iInter

/-- Basic neighborhood `{p} ∪ A` in `FilterSpace F` associated with `A : Set S`. -/
def nbhd (A : Set S) : Set (FilterSpace F) :=
  insert pt (of '' A)

lemma nbhd_def (A : Set S) : (nbhd A : Set (FilterSpace F)) = insert pt (of '' A) := by
  rfl

@[simp]
lemma pt_mem_nbhd (A : Set S) : (pt : FilterSpace F) ∈ nbhd A :=
  Set.mem_insert pt _

@[simp, grind =]
lemma of_mem_nbhd_iff {A : Set S} {s : S} : (of s : FilterSpace F) ∈ nbhd A ↔ s ∈ A := by
  simp [nbhd]

@[simp]
lemma trace_nbhd (A : Set S) : trace (nbhd A : Set (FilterSpace F)) = A := by
  ext s
  simp

lemma trace_mono {B₁ B₂ : Set (FilterSpace F)} (h : B₁ ⊆ B₂) : trace B₁ ⊆ trace B₂ :=
  Set.preimage_mono h

lemma image_of_trace_subset (B : Set (FilterSpace F)) : of '' trace B ⊆ B := by
  rintro _ ⟨s, hs, rfl⟩
  exact hs

lemma subset_nbhd_trace (B : Set (FilterSpace F)) : B ⊆ nbhd (trace B) := by
  intro x hx
  rcases eq_pt_or_exists_of x with rfl | ⟨s, rfl⟩
  · exact pt_mem_nbhd _
  · exact of_mem_nbhd_iff.mpr hx

end BasicAPI

section Topology

variable {S : Type u} {F : Filter S}

/-- Topology on `FilterSpace F`: every point of $S$ is isolated and basic neighborhoods of `pt`
are `{pt} ∪ A` with $A \in F$. -/
instance instTopologicalSpace (F : Filter S) : TopologicalSpace (FilterSpace F) where
  IsOpen U := (pt : FilterSpace F) ∈ U → trace U ∈ F
  isOpen_univ _ := by rw [trace_def]; exact Filter.univ_mem
  isOpen_inter U V hU hV hpt := by rw [trace_inter]; exact Filter.inter_mem (hU hpt.1) (hV hpt.2)
  isOpen_sUnion 𝒮 h𝒮 hpt := by
    rcases Set.mem_sUnion.mp hpt with ⟨U, hU𝒮, hptU⟩
    exact Filter.mem_of_superset (h𝒮 U hU𝒮 hptU) (trace_mono (Set.subset_sUnion_of_mem hU𝒮))

lemma isOpen_iff {U : Set (FilterSpace F)} :
    IsOpen U ↔ ((pt : FilterSpace F) ∈ U → trace U ∈ F) :=
  Iff.rfl

@[simp]
lemma isOpen_singleton_of (s : S) : IsOpen ({(of s : FilterSpace F)} : Set (FilterSpace F)) :=
  fun h ↦ False.elim (pt_ne_of s h)

lemma isOpen_image_of (A : Set S) : IsOpen (of '' A : Set (FilterSpace F)) := by
  rintro ⟨s, -, hs⟩
  exact False.elim (of_ne_pt s hs)

lemma isOpen_nbhd {A : Set S} (hA : A ∈ F) : IsOpen (nbhd A : Set (FilterSpace F)) := by
  intro _
  simpa using hA

lemma isClopen_nbhd {A : Set S} (hA : A ∈ F) : IsClopen (nbhd A : Set (FilterSpace F)) := by
  refine ⟨⟨fun hpt ↦ False.elim (hpt (pt_mem_nbhd A))⟩, isOpen_nbhd hA⟩

lemma isClopen_singleton_of (hF : F.IsFree) (s : S) :
    IsClopen ({(of s : FilterSpace F)} : Set (FilterSpace F)) := by
  refine ⟨⟨fun _ ↦ ?_⟩, isOpen_singleton_of s⟩
  have heq : trace ({(of s : FilterSpace F)}ᶜ : Set (FilterSpace F)) = ({s} : Set S)ᶜ := by
    ext t
    simp
  rw [heq]
  exact hF.compl_mem_of_finite (Set.finite_singleton s)

lemma mem_nhds_pt_iff {U : Set (FilterSpace F)} :
    U ∈ 𝓝 (pt : FilterSpace F) ↔ (pt : FilterSpace F) ∈ U ∧ trace U ∈ F := by
  rw [mem_nhds_iff]
  refine ⟨fun ⟨V, hVU, hVo, hptV⟩ ↦ ⟨hVU hptV, Filter.mem_of_superset (hVo hptV) (trace_mono hVU)⟩,
    fun ⟨hptU, htr⟩ ↦ ⟨nbhd (trace U), fun x hx ↦ ?_, isOpen_nbhd htr, pt_mem_nbhd _⟩⟩
  rcases eq_pt_or_exists_of x with rfl | ⟨s, rfl⟩
  · exact hptU
  · exact mem_trace_iff.mp ((of_mem_nbhd_iff (A := trace U) (s := s)).mp hx)

lemma not_isOpen_singleton_pt (hF : F.IsFree) :
    ¬ IsOpen ({(pt : FilterSpace F)} : Set (FilterSpace F)) := by
  intro h
  have hmem : trace ({(pt : FilterSpace F)} : Set (FilterSpace F)) ∈ F := h rfl
  have heq : trace ({(pt : FilterSpace F)} : Set (FilterSpace F)) = ∅ := by
    ext s
    simp
  rw [heq] at hmem
  exact have := hF.neBot; Filter.empty_notMem F hmem

/-- The unique non-isolated point of `FilterSpace F` (when `F` is free) is `pt`. -/
theorem nonIsolatedPoints_eq (hF : F.IsFree) :
    nonIsolatedPoints (FilterSpace F) = {pt} := by
  ext x
  rw [mem_nonIsolatedPoints_iff, Set.mem_singleton_iff]
  rcases eq_pt_or_exists_of x with rfl | ⟨s, rfl⟩
  · exact iff_of_true (not_isOpen_singleton_pt hF) rfl
  · exact iff_of_false (fun h ↦ h (isOpen_singleton_of s)) (of_ne_pt s)

/-- Whenever `F` is free, `FilterSpace F` has exactly one non-isolated point. -/
theorem card_nonIsolatedPoints_eq_one (hF : F.IsFree) :
    #(nonIsolatedPoints (FilterSpace F)) = 1 := by
  rw [nonIsolatedPoints_eq hF, Cardinal.mk_singleton]

/-- Whenever `F` is free, `FilterSpace F` is Hausdorff. -/
theorem t2Space (hF : F.IsFree) : T2Space (FilterSpace F) := by
  refine ⟨fun {x y} hne ↦ ?_⟩
  rcases eq_pt_or_exists_of x with rfl | ⟨s, rfl⟩ <;>
    rcases eq_pt_or_exists_of y with rfl | ⟨t, rfl⟩
  · exact (hne rfl).elim
  · refine ⟨nbhd ({t}ᶜ : Set S), {of t},
      isOpen_nbhd (hF.compl_mem_of_finite (Set.finite_singleton t)), isOpen_singleton_of t,
      pt_mem_nbhd _, Set.mem_singleton _, Set.disjoint_left.mpr ?_⟩
    rintro z hz rfl
    exact (of_mem_nbhd_iff.mp hz) rfl
  · refine ⟨{of s}, nbhd ({s}ᶜ : Set S), isOpen_singleton_of s,
      isOpen_nbhd (hF.compl_mem_of_finite (Set.finite_singleton s)), Set.mem_singleton _,
      pt_mem_nbhd _, Set.disjoint_left.mpr ?_⟩
    rintro z rfl hz
    exact (of_mem_nbhd_iff.mp hz) rfl
  · refine ⟨{of s}, {of t}, isOpen_singleton_of s, isOpen_singleton_of t,
      Set.mem_singleton _, Set.mem_singleton _, Set.disjoint_singleton.mpr hne⟩

/-- Whenever `F` is free, `FilterSpace F` is zero-dimensional. -/
theorem zeroDimensionalSpace (hF : F.IsFree) : ZeroDimensionalSpace (FilterSpace F) := by
  refine ZeroDimensionalSpace.of_hasBasis fun x ↦ ?_
  rcases eq_pt_or_exists_of x with rfl | ⟨s, rfl⟩
  · refine ⟨Set (FilterSpace F), fun V ↦ ∃ A ∈ F, V = nbhd A, id, ?_, ?_⟩
    · rintro _ ⟨A, hA, rfl⟩
      exact isClopen_nbhd hA
    · refine Filter.hasBasis_iff.mpr fun U ↦ ?_
      rw [mem_nhds_pt_iff]
      refine ⟨fun ⟨hptU, htr⟩ ↦ ⟨nbhd (trace U), ⟨trace U, htr, rfl⟩, fun z hz ↦ ?_⟩,
        fun ⟨_, ⟨A, hAF, hEq⟩, hVU⟩ ↦ ⟨hVU (hEq ▸ pt_mem_nbhd A),
          Filter.mem_of_superset hAF fun s hs ↦ hVU (hEq ▸ of_mem_nbhd_iff.mpr hs)⟩⟩
      rcases eq_pt_or_exists_of z with rfl | ⟨s, rfl⟩
      · exact hptU
      · exact (of_mem_nbhd_iff (A := trace U) (s := s)).mp hz
  · refine ⟨PUnit.{u + 1}, fun _ ↦ True, fun _ ↦ {(of s : FilterSpace F)},
      fun _ _ ↦ isClopen_singleton_of hF s, ?_⟩
    refine Filter.hasBasis_iff.mpr fun U ↦ ?_
    exact ⟨fun hU ↦ ⟨PUnit.unit, trivial, Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)⟩,
      fun ⟨_, _, hVU⟩ ↦ Filter.mem_of_superset ((isOpen_singleton_of s).mem_nhds rfl) hVU⟩

/-- Whenever `F` is free, `FilterSpace F` is Tychonoff (`T35Space`). -/
theorem t35Space (hF : F.IsFree) : T35Space (FilterSpace F) :=
  let _ : T2Space (FilterSpace F) := t2Space hF
  let _ : ZeroDimensionalSpace (FilterSpace F) := zeroDimensionalSpace hF
  inferInstance

/-- In `FilterSpace F` with $F$ free, every nonempty open set meets $S$. -/
lemma trace_nonempty_of_isOpen (hF : F.IsFree) {U : Set (FilterSpace F)} (hUo : IsOpen U)
    (hUne : U.Nonempty) : (trace U).Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  obtain ⟨x, hxU⟩ := hUne
  rcases eq_pt_or_exists_of x with rfl | ⟨s, rfl⟩
  · have htr : trace U ∈ F := hUo hxU
    rw [hEmpty] at htr
    exact have := hF.neBot; Filter.empty_notMem F htr
  · exact Set.notMem_empty s (hEmpty ▸ hxU)

/-- At every isolated point `of s`, `FilterSpace F` admits a decreasing local $\pi$-base and all
four local $\pi$-characters equal $\aleph_0$. -/
theorem piCharactersAt_of (s : S) :
    HasDecreasingLocalPiBaseAt (of s : FilterSpace F) ∧
      piCharacterAt (of s : FilterSpace F) = Cardinal.aleph0 ∧
      linkedPiCharacterAt (of s : FilterSpace F) = Cardinal.aleph0 ∧
      centeredPiCharacterAt (of s : FilterSpace F) = Cardinal.aleph0 ∧
      decreasingPiCharacterAt (of s : FilterSpace F) = Cardinal.aleph0 :=
  piCharactersAt_eq_aleph0_of_isOpen_singleton (isOpen_singleton_of s)

end Topology

section CoinitialBridge

private lemma isCoinitial_iff_trace_localPiBase {S : Type u} {F : Filter S} (hF : F.IsFree)
    {ℬ : Set (Set (FilterSpace F))} :
    IsLocalPiBaseAt (pt : FilterSpace F) ℬ ↔
      (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧ PaperLib.Filter.IsCoinitial F (trace '' ℬ) := by
  rw [isLocalPiBaseAt_iff]
  refine ⟨fun ⟨hopen, hcov⟩ ↦ ⟨hopen, ⟨?_, fun A hAF ↦ ?_⟩⟩, fun ⟨hopen, _, hco⟩ ↦ ⟨hopen, ?_⟩⟩
  · rintro _ ⟨B, hBℬ, rfl⟩
    exact trace_nonempty_of_isOpen hF (hopen B hBℬ).1 (hopen B hBℬ).2
  · obtain ⟨B, hBℬ, hBsub⟩ := hcov (nbhd A) (mem_nhds_pt_iff.mpr ⟨pt_mem_nbhd A, by simpa⟩)
    exact ⟨trace B, ⟨B, hBℬ, rfl⟩, fun s hs ↦ of_mem_nbhd_iff.mp (hBsub hs)⟩
  · intro U hU
    rw [mem_nhds_pt_iff] at hU
    obtain ⟨_, ⟨B, hBℬ, rfl⟩, hBsub⟩ := hco (trace U) hU.2
    refine ⟨B, hBℬ, fun x hxB ↦ ?_⟩
    rcases eq_pt_or_exists_of x with rfl | ⟨s, rfl⟩
    · exact hU.1
    · exact hBsub hxB

/-- **Lemma on Traces (Local $\pi$-Base Equivalence)**: in $X(\mathcal{F})$ with $\mathcal{F}$
free, $\mathcal{B}$ is a local $\pi$-base at `pt` if and only if every member of $\mathcal{B}$ is
open and nonempty and `{trace B | B ∈ ℬ}` is coinitial in $\mathcal{F}$. -/
theorem isLocalPiBaseAt_pt_iff_trace_isCoinitial {S : Type u} {F : Filter S} (hF : F.IsFree)
    {ℬ : Set (Set (FilterSpace F))} :
    IsLocalPiBaseAt (pt : FilterSpace F) ℬ ↔
      (∀ B ∈ ℬ, IsOpen B ∧ B.Nonempty) ∧ PaperLib.Filter.IsCoinitial F (trace '' ℬ) :=
  isCoinitial_iff_trace_localPiBase hF

/-- Trace preserves linkedness of open families in $X(\mathcal{F})$ when $\mathcal{F}$ is free. -/
theorem isLinked_trace_of_isOpen {S : Type u} {F : Filter S} (hF : F.IsFree)
    {ℬ : Set (Set (FilterSpace F))} (hopen : ∀ B ∈ ℬ, IsOpen B)
    (hlink : PaperLib.Set.IsLinked ℬ) :
    PaperLib.Set.IsLinked (trace '' ℬ) := by
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩
  have hopen_inter : IsOpen (B₁ ∩ B₂) := (hopen B₁ hB₁).inter (hopen B₂ hB₂)
  exact trace_nonempty_of_isOpen hF hopen_inter (hlink B₁ hB₁ B₂ hB₂)

/-- Trace preserves $r$-linkedness of open families in $X(\mathcal{F})$ when $\mathcal{F}$ is
free. -/
theorem isRLinked_trace_of_isOpen {S : Type u} {F : Filter S} (hF : F.IsFree) {r : ℕ}
    {ℬ : Set (Set (FilterSpace F))} (hopen : ∀ B ∈ ℬ, IsOpen B)
    (hr : PaperLib.Set.IsRLinked r ℬ) :
    PaperLib.Set.IsRLinked r (trace '' ℬ) := by
  classical
  intro G hGsub hGne hGc
  have hex : ∀ A : G, ∃ B ∈ ℬ, trace B = A.1 := fun A ↦ hGsub A.2
  choose g hgℬ hg_eq using hex
  let Bfam : Finset (Set (FilterSpace F)) := G.attach.image g
  have hBsub : (Bfam : Set (Set (FilterSpace F))) ⊆ ℬ := by
    rintro _ hB
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨A, -, rfl⟩
    exact hgℬ A
  have hBne : Bfam.Nonempty := by
    rcases hGne with ⟨A, hA⟩
    exact ⟨g ⟨A, hA⟩, Finset.mem_image_of_mem g (Finset.mem_attach G ⟨A, hA⟩)⟩
  have hBc : Bfam.card ≤ r := Finset.card_image_le.trans (by simpa using hGc)
  have hopen_inter : IsOpen (⋂ B ∈ Bfam, B) :=
    isOpen_biInter_finset fun B hB ↦ hopen B (hBsub hB)
  have hinter_ne := trace_nonempty_of_isOpen hF hopen_inter (hr Bfam hBsub hBne hBc)
  refine hinter_ne.mono fun s hs ↦ Set.mem_iInter₂.mpr fun A hAG ↦ ?_
  have htr : trace (g ⟨A, hAG⟩) = A := hg_eq ⟨A, hAG⟩
  rw [← htr]
  exact Set.mem_iInter₂.mp hs (g ⟨A, hAG⟩)
    (Finset.mem_image_of_mem g (Finset.mem_attach G ⟨A, hAG⟩))

/-- Trace preserves centeredness of open families in $X(\mathcal{F})$ when $\mathcal{F}$ is
free. -/
theorem isCentered_trace_of_isOpen {S : Type u} {F : Filter S} (hF : F.IsFree)
    {ℬ : Set (Set (FilterSpace F))} (hopen : ∀ B ∈ ℬ, IsOpen B)
    (hcent : PaperLib.Set.IsCentered ℬ) :
    PaperLib.Set.IsCentered (trace '' ℬ) := by
  intro G hGsub hGne
  exact isRLinked_trace_of_isOpen hF hopen (PaperLib.Set.IsCentered.isRLinked hcent G.card)
    G hGsub hGne le_rfl

/-- Trace preserves inclusion chains in $X(\mathcal{F})$. -/
theorem isChain_trace {S : Type u} {F : Filter S} {ℬ : Set (Set (FilterSpace F))}
    (hchain : IsChain (· ⊆ ·) ℬ) : IsChain (· ⊆ ·) (trace '' ℬ) :=
  hchain.image_of_map_rel _ _ _ fun _ _ h ↦ trace_mono h

/-- In $X(\mathcal{F})$ with $\mathcal{F}$ free, every finite intersection of traces of a centered
local $\pi$-base at `pt` is infinite. -/
theorem infinite_biInter_trace_of_isCentered {S : Type u} {F : Filter S} (hF : F.IsFree)
    {ℬ : Set (Set (FilterSpace F))} (hℬ : IsLocalPiBaseAt (pt : FilterSpace F) ℬ)
    (hcent : PaperLib.Set.IsCentered ℬ) {G : Finset (Set S)}
    (hGsub : (G : Set (Set S)) ⊆ trace '' ℬ) :
    (⋂ A ∈ G, A).Infinite := by
  classical
  have hex : ∀ A : G, ∃ B ∈ ℬ, trace B = A.1 := fun A ↦ hGsub A.2
  choose g hgℬ hg_eq using hex
  let Bfam : Finset (Set (FilterSpace F)) := G.attach.image g
  by_cases hall : ∀ A : G, (pt : FilterSpace F) ∈ g A
  · have hmem : (⋂ A ∈ G, A) ∈ F := by
      refine (Filter.biInter_finset_mem G).mpr fun A hAG ↦ ?_
      have htr : trace (g ⟨A, hAG⟩) = A := hg_eq ⟨A, hAG⟩
      rw [← htr]
      exact (hℬ.isOpen (hgℬ ⟨A, hAG⟩)) (hall ⟨A, hAG⟩)
    exact PaperLib.Filter.IsFree.infinite_of_mem hF hmem
  · push Not at hall
    obtain ⟨A₀, hptA₀⟩ := hall
    intro hfin
    have hnbhd : nbhd (⋂ A ∈ G, A)ᶜ ∈ 𝓝 (pt : FilterSpace F) :=
      mem_nhds_pt_iff.mpr ⟨pt_mem_nbhd _, by simpa using hF.compl_mem_of_finite hfin⟩
    obtain ⟨B₁, hB₁ℬ, hB₁sub⟩ := hℬ.exists_subset hnbhd
    let Bfam' : Finset (Set (FilterSpace F)) := insert B₁ Bfam
    have hBfam'_sub : (Bfam' : Set (Set (FilterSpace F))) ⊆ ℬ := by
      intro B hB
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hB) with rfl | hBfam
      · exact hB₁ℬ
      · rcases Finset.mem_image.mp hBfam with ⟨A, -, rfl⟩
        exact hgℬ A
    obtain ⟨x, hx⟩ := hcent Bfam' hBfam'_sub (Finset.insert_nonempty B₁ Bfam)
    have hxB₁ : x ∈ B₁ := Set.mem_iInter₂.mp hx B₁ (Finset.mem_insert_self B₁ Bfam)
    have hxgA₀ : x ∈ g A₀ := Set.mem_iInter₂.mp hx (g A₀)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_attach G A₀)))
    have hxne : x ≠ pt := fun h ↦ hptA₀ (h ▸ hxgA₀)
    rcases eq_pt_or_exists_of x with rfl | ⟨s, rfl⟩
    · exact (hxne rfl).elim
    · have hs_compl : s ∈ (⋂ A ∈ G, A)ᶜ := of_mem_nbhd_iff.mp (hB₁sub hxB₁)
      apply hs_compl
      refine Set.mem_iInter₂.mpr fun A hAG ↦ ?_
      have htr : trace (g ⟨A, hAG⟩) = A := hg_eq ⟨A, hAG⟩
      rw [← htr]
      exact Set.mem_iInter₂.mp hx (g ⟨A, hAG⟩)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_attach G ⟨A, hAG⟩)))

private lemma isLocalPiBaseAt_image_of_isCoinitial {S : Type u} {F : Filter S} {𝒞 : Set (Set S)}
    (h𝒞 : PaperLib.Filter.IsCoinitial F 𝒞) :
    IsLocalPiBaseAt (pt : FilterSpace F) ((fun A ↦ (of '' A : Set (FilterSpace F))) '' 𝒞) := by
  refine isLocalPiBaseAt_iff.mpr ⟨?_, fun U hU ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact ⟨isOpen_image_of A, (h𝒞.1 A hA).image of⟩
  · rw [mem_nhds_pt_iff] at hU
    obtain ⟨A, hA𝒞, hAU⟩ := h𝒞.2 (trace U) hU.2
    exact ⟨of '' A, ⟨A, hA𝒞, rfl⟩, Set.image_subset_iff.mpr hAU⟩

private lemma isCoinitial_sets {S : Type u} {F : Filter S} (hF : F.IsFree) :
    PaperLib.Filter.IsCoinitial F F.sets :=
  have := hF.neBot
  PaperLib.Filter.IsBaseFor.isCoinitial (PaperLib.Filter.isBaseFor_sets F)

private lemma isLinked_sets {S : Type u} {F : Filter S} (hF : F.IsFree) :
    PaperLib.Set.IsLinked F.sets :=
  fun _ hA _ hB ↦ @Filter.nonempty_of_mem _ F hF.neBot _ (Filter.inter_mem hA hB)

private lemma isCentered_sets {S : Type u} {F : Filter S} (hF : F.IsFree) :
    PaperLib.Set.IsCentered F.sets :=
  fun G hG _ ↦ @Filter.nonempty_of_mem _ F hF.neBot _
    ((Filter.biInter_finset_mem G).mpr fun _ hA ↦ hG hA)

/-- Coinitial-family characterization of $\pi\chi(\mathrm{pt}, X(\mathcal{F}))$. -/
theorem piCharacterAt_pt_eq_sInf_isCoinitial {S : Type u} {F : Filter S} (hF : F.IsFree) :
    piCharacterAt (pt : FilterSpace F) =
      sInf {max Cardinal.aleph0 #𝒞 |
        (𝒞 : Set (Set S)) (_ : PaperLib.Filter.IsCoinitial F 𝒞)} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, F.sets, isCoinitial_sets hF, rfl⟩ ?_
    rintro _ ⟨𝒞, h𝒞, rfl⟩
    exact (piCharacterAt_le_of_isLocalPiBaseAt (isLocalPiBaseAt_image_of_isCoinitial h𝒞)).trans
      (max_le_max_left _ mk_image_le)
  · obtain ⟨ℬ, hℬ, hcard⟩ := exists_isLocalPiBaseAt_piCharacterAt (pt : FilterSpace F)
    rw [← hcard]
    have hco : PaperLib.Filter.IsCoinitial F (trace '' ℬ) :=
      (isCoinitial_iff_trace_localPiBase hF).mp hℬ |>.2
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨trace '' ℬ, hco, rfl⟩)
      (max_le_max_left _ mk_image_le)

/-- Coinitial-family characterization of $\pi\chi_l(\mathrm{pt}, X(\mathcal{F}))$. -/
theorem linkedPiCharacterAt_pt_eq_sInf_isCoinitial {S : Type u} {F : Filter S} (hF : F.IsFree) :
    linkedPiCharacterAt (pt : FilterSpace F) =
      sInf {max Cardinal.aleph0 #𝒞 |
        (𝒞 : Set (Set S)) (_ : PaperLib.Filter.IsCoinitial F 𝒞 ∧ PaperLib.Set.IsLinked 𝒞)} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, F.sets, ⟨isCoinitial_sets hF, isLinked_sets hF⟩, rfl⟩ ?_
    rintro _ ⟨𝒞, ⟨h𝒞, hlink⟩, rfl⟩
    refine (linkedPiCharacterAt_le_of_isLocalPiBaseAt (isLocalPiBaseAt_image_of_isCoinitial h𝒞)
      (PaperLib.Set.IsLinked.image hlink of)).trans (max_le_max_left _ mk_image_le)
  · obtain ⟨ℬ, hℬ, hlink, hcard⟩ :=
      exists_isLocalPiBaseAt_linkedPiCharacterAt (pt : FilterSpace F)
    rw [← hcard]
    have hco : PaperLib.Filter.IsCoinitial F (trace '' ℬ) :=
      (isCoinitial_iff_trace_localPiBase hF).mp hℬ |>.2
    have htr_link : PaperLib.Set.IsLinked (trace '' ℬ) :=
      isLinked_trace_of_isOpen hF (fun B hB ↦ hℬ.isOpen hB) hlink
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨trace '' ℬ, ⟨hco, htr_link⟩, rfl⟩)
      (max_le_max_left _ mk_image_le)

/-- Coinitial-family characterization of $\pi\chi_c(\mathrm{pt}, X(\mathcal{F}))$. -/
theorem centeredPiCharacterAt_pt_eq_sInf_isCoinitial {S : Type u} {F : Filter S}
    (hF : F.IsFree) :
    centeredPiCharacterAt (pt : FilterSpace F) =
      sInf {max Cardinal.aleph0 #𝒞 |
        (𝒞 : Set (Set S))
        (_ : PaperLib.Filter.IsCoinitial F 𝒞 ∧ PaperLib.Set.IsCentered 𝒞)} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, F.sets, ⟨isCoinitial_sets hF, isCentered_sets hF⟩, rfl⟩ ?_
    rintro _ ⟨𝒞, ⟨h𝒞, hcent⟩, rfl⟩
    refine (centeredPiCharacterAt_le_of_isLocalPiBaseAt (isLocalPiBaseAt_image_of_isCoinitial h𝒞)
      (PaperLib.Set.IsCentered.image hcent of)).trans (max_le_max_left _ mk_image_le)
  · obtain ⟨ℬ, hℬ, hcent, hcard⟩ :=
      exists_isLocalPiBaseAt_centeredPiCharacterAt (pt : FilterSpace F)
    rw [← hcard]
    have hco : PaperLib.Filter.IsCoinitial F (trace '' ℬ) :=
      (isCoinitial_iff_trace_localPiBase hF).mp hℬ |>.2
    have htr_cent : PaperLib.Set.IsCentered (trace '' ℬ) :=
      isCentered_trace_of_isOpen hF (fun B hB ↦ hℬ.isOpen hB) hcent
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨trace '' ℬ, ⟨hco, htr_cent⟩, rfl⟩)
      (max_le_max_left _ mk_image_le)

/-- Coinitial-family characterization of `HasDecreasingLocalPiBaseAt` at `pt`. -/
theorem hasDecreasingLocalPiBaseAt_pt_iff_isCoinitial {S : Type u} {F : Filter S}
    (hF : F.IsFree) :
    HasDecreasingLocalPiBaseAt (pt : FilterSpace F) ↔
      ∃ 𝒞 : Set (Set S), PaperLib.Filter.IsCoinitial F 𝒞 ∧ IsChain (· ⊆ ·) 𝒞 := by
  rw [hasDecreasingLocalPiBaseAt_iff]
  refine ⟨fun ⟨ℬ, hℬ, hchain⟩ ↦ ⟨trace '' ℬ,
    (isCoinitial_iff_trace_localPiBase hF).mp hℬ |>.2, isChain_trace hchain⟩,
    fun ⟨𝒞, h𝒞, hchain⟩ ↦ ⟨_, isLocalPiBaseAt_image_of_isCoinitial h𝒞,
      hchain.image_of_map_rel _ _ _ fun _ _ h ↦ Set.image_mono h⟩⟩

/-- Coinitial-family characterization of $\pi\chi_d(\mathrm{pt}, X(\mathcal{F}))$. -/
theorem decreasingPiCharacterAt_pt_eq_sInf_isCoinitial {S : Type u} {F : Filter S}
    (hF : F.IsFree) (hdec : HasDecreasingLocalPiBaseAt (pt : FilterSpace F)) :
    decreasingPiCharacterAt (pt : FilterSpace F) =
      sInf {max Cardinal.aleph0 #𝒞 |
        (𝒞 : Set (Set S)) (_ : PaperLib.Filter.IsCoinitial F 𝒞 ∧ IsChain (· ⊆ ·) 𝒞)} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨𝒞₀, h𝒞₀, hch₀⟩ := (hasDecreasingLocalPiBaseAt_pt_iff_isCoinitial hF).mp hdec
    refine le_csInf ⟨_, 𝒞₀, ⟨h𝒞₀, hch₀⟩, rfl⟩ ?_
    rintro _ ⟨𝒞, ⟨h𝒞, hchain⟩, rfl⟩
    refine (decreasingPiCharacterAt_le_of_isLocalPiBaseAt (isLocalPiBaseAt_image_of_isCoinitial h𝒞)
      (hchain.image_of_map_rel _ _ _ fun _ _ h ↦ Set.image_mono h)).trans
      (max_le_max_left _ mk_image_le)
  · obtain ⟨ℬ, hℬ, hchain, hcard⟩ :=
      exists_isLocalPiBaseAt_decreasingPiCharacterAt hdec
    rw [← hcard]
    have hco : PaperLib.Filter.IsCoinitial F (trace '' ℬ) :=
      (isCoinitial_iff_trace_localPiBase hF).mp hℬ |>.2
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨trace '' ℬ, ⟨hco, isChain_trace hchain⟩, rfl⟩)
      (max_le_max_left _ mk_image_le)

/-- Coinitial-family characterization of having an $r$-linked local $\pi$-base at `pt` of
cardinality at most $\nu$. -/
theorem exists_rLinked_localPiBaseAt_pt_iff_isCoinitial {S : Type u} {F : Filter S}
    (hF : F.IsFree) (r : ℕ) (ν : Cardinal.{u}) :
    (∃ ℬ : Set (Set (FilterSpace F)), IsLocalPiBaseAt (pt : FilterSpace F) ℬ ∧ #ℬ ≤ ν ∧
      PaperLib.Set.IsRLinked r ℬ) ↔
    (∃ 𝒞 : Set (Set S), PaperLib.Filter.IsCoinitial F 𝒞 ∧ #𝒞 ≤ ν ∧
      PaperLib.Set.IsRLinked r 𝒞) := by
  refine ⟨fun ⟨ℬ, hℬ, hcard, hr⟩ ↦ ⟨trace '' ℬ,
    (isCoinitial_iff_trace_localPiBase hF).mp hℬ |>.2, mk_image_le.trans hcard,
    isRLinked_trace_of_isOpen hF (fun B hB ↦ hℬ.isOpen hB) hr⟩,
    fun ⟨𝒞, h𝒞, hcard, hr⟩ ↦ ⟨_, isLocalPiBaseAt_image_of_isCoinitial h𝒞,
      mk_image_le.trans hcard, PaperLib.Set.IsRLinked.image hr of⟩⟩

end CoinitialBridge

section ExtensionsFormula

/-- **Extension Characterization of $\pi\chi_c$**: for any free filter
$\mathcal{F}$ on $S$, $\pi\chi_c(p, X(\mathcal{F}))$ equals the minimum character
$\chi(\mathcal{G})$ over all proper filters $\mathcal{G}$ on $S$ extending $\mathcal{F}$
($\mathcal{G} \le \mathcal{F}$). -/
theorem centeredPiCharacterAt_pt_eq_sInf_character {S : Type u} {F : Filter S} (hF : F.IsFree) :
    centeredPiCharacterAt (pt : FilterSpace F) =
      sInf {κ : Cardinal.{u} |
        ∃ G : Filter S, G.NeBot ∧ G ≤ F ∧ PaperLib.Filter.character G = κ} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨PaperLib.Filter.character F, F, hF.neBot, le_rfl, rfl⟩ ?_
    rintro _ ⟨G, hne, hGF, rfl⟩
    obtain ⟨ℬ, hℬ_base, hℬ_card⟩ := PaperLib.Filter.exists_isBaseFor_character G
    let ℬ' : Set (Set (FilterSpace F)) := (fun A ↦ (of '' A : Set (FilterSpace F))) '' ℬ
    have hℬ'_base : IsLocalPiBaseAt (pt : FilterSpace F) ℬ' := by
      refine isLocalPiBaseAt_iff.mpr ⟨?_, fun U hU ↦ ?_⟩
      · rintro _ ⟨A, hAℬ, rfl⟩
        exact ⟨isOpen_image_of A,
          (have := hne; PaperLib.Filter.IsBaseFor.nonempty_of_neBot hℬ_base hAℬ).image of⟩
      · rw [mem_nhds_pt_iff] at hU
        obtain ⟨A, hAℬ, hAU⟩ := hℬ_base.2 (trace U) (hGF hU.2)
        exact ⟨of '' A, ⟨A, hAℬ, rfl⟩, Set.image_subset_iff.mpr hAU⟩
    have hℬ'_cent : PaperLib.Set.IsCentered ℬ' := by
      intro H hHsub _
      classical
      have hex : ∀ V : H, ∃ A ∈ ℬ, of '' A = V.1 := fun V ↦ hHsub V.2
      choose g hgℬ hgf using hex
      let Gfam : Finset (Set S) := H.attach.image g
      have hG_mem : (⋂ A ∈ Gfam, A) ∈ G :=
        (Filter.biInter_finset_mem Gfam).mpr fun A hAG ↦ by
          rcases Finset.mem_image.mp hAG with ⟨V, -, rfl⟩
          exact hℬ_base.1 (hgℬ V)
      obtain ⟨s, hs⟩ := @Filter.nonempty_of_mem _ G hne _ hG_mem
      refine ⟨of s, Set.mem_iInter₂.mpr fun V hVH ↦ ?_⟩
      have htr : of '' g ⟨V, hVH⟩ = V := hgf ⟨V, hVH⟩
      rw [← htr]
      exact Set.mem_image_of_mem of (Set.mem_iInter₂.mp hs (g ⟨V, hVH⟩)
        (Finset.mem_image_of_mem g (Finset.mem_attach H ⟨V, hVH⟩)))
    exact (centeredPiCharacterAt_le_of_isLocalPiBaseAt hℬ'_base hℬ'_cent).trans
      ((max_le_max_left _ mk_image_le).trans_eq hℬ_card)
  · obtain ⟨ℬ, hℬ, hcent, hcard⟩ :=
      exists_isLocalPiBaseAt_centeredPiCharacterAt (pt : FilterSpace F)
    have hco : PaperLib.Filter.IsCoinitial F (trace '' ℬ) :=
      (isCoinitial_iff_trace_localPiBase hF).mp hℬ |>.2
    have htr_cent : PaperLib.Set.IsCentered (trace '' ℬ) :=
      isCentered_trace_of_isOpen hF (fun B hB ↦ hℬ.isOpen hB) hcent
    have htr_ne : (trace '' ℬ).Nonempty := hℬ.mem_nonempty.image trace
    obtain ⟨hne, 𝒞, h𝒞_base, h𝒞_card⟩ :=
      PaperLib.Filter.exists_isBaseFor_generate_of_isCentered htr_ne htr_cent
    let G : Filter S := Filter.generate (trace '' ℬ)
    have hGF : G ≤ F := by
      intro A hAF
      obtain ⟨T, hT, hTA⟩ := hco.2 A hAF
      exact Filter.mem_of_superset (Filter.mem_generate_of_mem hT) hTA
    have hG_char : PaperLib.Filter.character G ≤ centeredPiCharacterAt (pt : FilterSpace F) := by
      rw [← hcard]
      exact PaperLib.Filter.character_le_of_isBaseFor h𝒞_base (le_max_left _ _)
        (h𝒞_card.trans (max_le_max_left _ mk_image_le))
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨G, hne, hGF, rfl⟩) hG_char

end ExtensionsFormula

section FiniteSumLemmas

private lemma isCoinitial_iSup_of_component {ι : Type u} {S : ι → Type u}
    {F : ∀ i, Filter (S i)} (i : ι) {𝒞 : Set (Set (S i))}
    (h𝒞 : PaperLib.Filter.IsCoinitial (F i) 𝒞) :
    PaperLib.Filter.IsCoinitial (⨆ j, Filter.map (Sigma.mk j) (F j))
      ((fun A ↦ Sigma.mk i '' A) '' 𝒞) := by
  refine ⟨?_, fun U hU ↦ ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact (h𝒞.1 A hA).image (Sigma.mk i)
  · rw [Filter.mem_iSup] at hU
    obtain ⟨A, hA𝒞, hAU⟩ := h𝒞.2 (Sigma.mk i ⁻¹' U) (hU i)
    exact ⟨Sigma.mk i '' A, ⟨A, hA𝒞, rfl⟩, Set.image_subset_iff.mpr hAU⟩

private lemma exists_coord_isCoinitial_of_isCoinitial_iSup {ι : Type u}
    {S : ι → Type u} {F : ∀ i, Filter (S i)} {𝒞 : Set (Set (Σ i, S i))}
    (h𝒞 : PaperLib.Filter.IsCoinitial (⨆ i, Filter.map (Sigma.mk i) (F i)) 𝒞) :
    ∃ i : ι, PaperLib.Filter.IsCoinitial (F i)
      {Sigma.mk i ⁻¹' T | (T ∈ 𝒞) (_ : (Sigma.mk i ⁻¹' T).Nonempty)} := by
  classical
  by_contra! hnone
  have hmem : ∀ i : ι, ∃ A ∈ F i, ∀ T ∈ 𝒞, (Sigma.mk i ⁻¹' T).Nonempty →
      ¬ Sigma.mk i ⁻¹' T ⊆ A := by
    intro i
    have hi := hnone i
    rw [PaperLib.Filter.isCoinitial_iff] at hi
    push Not at hi
    obtain ⟨A, hAF, hno⟩ := hi (by rintro _ ⟨_, _, hne, rfl⟩; exact hne)
    exact ⟨A, hAF, fun T hT hne hsub ↦ hno _ ⟨T, hT, hne, rfl⟩ hsub⟩
  choose A hAF hAno using hmem
  let U : Set (Σ i, S i) := {p | p.2 ∈ A p.1}
  have hU_mem : U ∈ ⨆ i, Filter.map (Sigma.mk i) (F i) := by
    rw [Filter.mem_iSup]
    intro i
    exact hAF i
  obtain ⟨T, hT𝒞, hTU⟩ := h𝒞.2 U hU_mem
  obtain ⟨⟨i, s⟩, hmemT⟩ := h𝒞.1 T hT𝒞
  have hne : (Sigma.mk i ⁻¹' T).Nonempty := ⟨s, hmemT⟩
  exact hAno i T hT𝒞 hne (fun s' hs' ↦ hTU hs')

private lemma exists_coord_centered_of_isCentered_iSup {ι : Type u} [Finite ι] [Nonempty ι]
    {S : ι → Type u} {F : ∀ i, Filter (S i)} {𝒞 : Set (Set (Σ i, S i))}
    (h𝒞 : PaperLib.Filter.IsCoinitial (⨆ i, Filter.map (Sigma.mk i) (F i)) 𝒞)
    (hcent : PaperLib.Set.IsCentered 𝒞) :
    ∃ i : ι, PaperLib.Filter.IsCoinitial (F i) ((fun T ↦ Sigma.mk i ⁻¹' T) '' 𝒞) ∧
      PaperLib.Set.IsCentered ((fun T ↦ Sigma.mk i ⁻¹' T) '' 𝒞) := by
  classical
  have hco_all : ∀ i : ι, ∀ A ∈ F i, ∃ T ∈ 𝒞, Sigma.mk i ⁻¹' T ⊆ A := by
    intro i A hA
    let U : Set (Σ j, S j) := {p | (h : p.1 = i) → (h ▸ p.2) ∈ A}
    have hU_mem : U ∈ ⨆ j, Filter.map (Sigma.mk j) (F j) := by
      rw [Filter.mem_iSup]
      intro j
      change Sigma.mk j ⁻¹' U ∈ F j
      by_cases hij : j = i
      · subst hij
        simpa [U] using hA
      · have heq : Sigma.mk j ⁻¹' U = Set.univ := by
          ext s
          simp [U, hij]
        rw [heq]
        exact Filter.univ_mem
    obtain ⟨T, hT𝒞, hTU⟩ := h𝒞.2 U hU_mem
    refine ⟨T, hT𝒞, fun s hs ↦ ?_⟩
    simpa [U] using hTU hs
  by_contra! hno
  have hbad : ∀ i : ι, ∃ G : Finset (Set (Σ j, S j)),
      (G : Set (Set (Σ j, S j))) ⊆ 𝒞 ∧ G.Nonempty ∧
        ⋂ T ∈ G, Sigma.mk i ⁻¹' T = ∅ := by
    intro i
    have hi := hno i
    by_cases hne_mem : ∀ T ∈ 𝒞, (Sigma.mk i ⁻¹' T).Nonempty
    · have hco_i : PaperLib.Filter.IsCoinitial (F i) ((fun T ↦ Sigma.mk i ⁻¹' T) '' 𝒞) :=
        ⟨by rintro _ ⟨T, hT, rfl⟩; exact hne_mem T hT, fun A hA ↦
          let ⟨T, hT𝒞, hsub⟩ := hco_all i A hA
          ⟨Sigma.mk i ⁻¹' T, ⟨T, hT𝒞, rfl⟩, hsub⟩⟩
      have hncent := hi hco_i
      rw [PaperLib.Set.isCentered_iff] at hncent
      push Not at hncent
      obtain ⟨G', hG'sub, hG'ne, hG'empty⟩ := hncent
      have hex : ∀ A : G', ∃ T ∈ 𝒞, Sigma.mk i ⁻¹' T = A.1 := fun A ↦ hG'sub A.2
      choose g hg𝒞 hg_eq using hex
      let G : Finset (Set (Σ j, S j)) := G'.attach.image g
      refine ⟨G, ?_, ?_, ?_⟩
      · rintro _ hT
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hT) with ⟨A, -, rfl⟩
        exact hg𝒞 A
      · rcases hG'ne with ⟨A, hA⟩
        exact ⟨g ⟨A, hA⟩, Finset.mem_image_of_mem g (Finset.mem_attach G' ⟨A, hA⟩)⟩
      · ext s
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          not_forall]
        have hnot : s ∉ ⋂ A ∈ G', A := hG'empty ▸ Set.notMem_empty s
        simp only [Set.mem_iInter, not_forall] at hnot
        obtain ⟨A, hAG', hsA⟩ := hnot
        refine ⟨g ⟨A, hAG'⟩, Finset.mem_image_of_mem g (Finset.mem_attach G' ⟨A, hAG'⟩), ?_⟩
        rw [← Set.mem_preimage, hg_eq ⟨A, hAG'⟩]
        exact hsA
    · push Not at hne_mem
      obtain ⟨T, hT𝒞, hTempty⟩ := hne_mem
      exact ⟨{T}, by simpa using hT𝒞, Finset.singleton_nonempty T, by
        simpa [Set.not_nonempty_iff_eq_empty] using hTempty⟩
  choose Gfam hGsub hGne hGempty using hbad
  have : Fintype ι := Fintype.ofFinite ι
  let Gall : Finset (Set (Σ j, S j)) := Finset.univ.biUnion Gfam
  have hGall_sub : (Gall : Set (Set (Σ j, S j))) ⊆ 𝒞 := by
    intro T hT
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hT) with ⟨i, -, hTi⟩
    exact hGsub i hTi
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hGall_ne : Gall.Nonempty := by
    obtain ⟨T, hT⟩ := hGne i₀
    exact ⟨T, Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hT⟩⟩
  obtain ⟨⟨i, s⟩, hs⟩ := hcent Gall hGall_sub hGall_ne
  have hs_empty : s ∈ ⋂ T ∈ Gfam i, Sigma.mk i ⁻¹' T :=
    Set.mem_iInter₂.mpr fun T hT ↦
      Set.mem_iInter₂.mp hs T (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hT⟩)
  rw [hGempty i] at hs_empty
  exact hs_empty

/-- **Disjoint-Sum Formula for $\pi\chi$**: for a nonempty family of free filters
$(F_i)_{i \in \iota}$,
$\pi\chi(p, X(\bigoplus_{i} F_i)) = \inf_{i \in \iota} \pi\chi(p_i, X(F_i))$. -/
theorem piCharacterAt_pt_iSup {ι : Type u} [Nonempty ι] {S : ι → Type u}
    {F : ∀ i, Filter (S i)} (hF : ∀ i, (F i).IsFree) :
    piCharacterAt (pt : FilterSpace (⨆ i, Filter.map (Sigma.mk i) (F i))) =
      ⨅ i : ι, piCharacterAt (pt : FilterSpace (F i)) := by
  have hFree : (⨆ i, Filter.map (Sigma.mk i) (F i)).IsFree :=
    PaperLib.Filter.isFree_iSup_map_sigmaMk hF
  rw [piCharacterAt_pt_eq_sInf_isCoinitial hFree]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun i ↦ ?_
    rw [piCharacterAt_pt_eq_sInf_isCoinitial (hF i)]
    refine le_csInf ⟨_, (F i).sets, isCoinitial_sets (hF i), rfl⟩ ?_
    rintro _ ⟨𝒞, h𝒞, rfl⟩
    exact le_trans
      (csInf_le (OrderBot.bddBelow _) ⟨_, isCoinitial_iSup_of_component i h𝒞, rfl⟩)
      (max_le_max_left _ mk_image_le)
  · refine le_csInf ⟨_, (⨆ i, Filter.map (Sigma.mk i) (F i)).sets, isCoinitial_sets hFree, rfl⟩ ?_
    rintro _ ⟨𝒞, h𝒞, rfl⟩
    obtain ⟨i, hi⟩ := exists_coord_isCoinitial_of_isCoinitial_iSup h𝒞
    let 𝒞_i : Set (Set (S i)) := {Sigma.mk i ⁻¹' T | (T ∈ 𝒞) (_ : (Sigma.mk i ⁻¹' T).Nonempty)}
    have hcard_le : #𝒞_i ≤ #𝒞 := by
      let φ : {T : ↥𝒞 // (Sigma.mk i ⁻¹' T.1).Nonempty} → 𝒞_i := fun T ↦
        ⟨Sigma.mk i ⁻¹' T.1.1, T.1.1, T.1.2, T.2, rfl⟩
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨_, T, hT𝒞, hne, rfl⟩
        exact ⟨⟨⟨T, hT𝒞⟩, hne⟩, rfl⟩
      exact (Cardinal.mk_le_of_surjective hφ_surj).trans (Cardinal.mk_subtype_le _)
    have hi_le : piCharacterAt (pt : FilterSpace (F i)) ≤ max Cardinal.aleph0 #𝒞 := by
      rw [piCharacterAt_pt_eq_sInf_isCoinitial (hF i)]
      exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨𝒞_i, hi, rfl⟩)
        (max_le_max_left _ hcard_le)
    exact (ciInf_le (OrderBot.bddBelow _) i).trans hi_le

/-- **Finite-Sum Formula for $\pi\chi_c$**: for a nonempty finite family of free
filters $(F_i)_{i \in \iota}$,
$\pi\chi_c(p, X(\bigoplus_{i} F_i)) = \inf_{i \in \iota} \pi\chi_c(p_i, X(F_i))$. -/
theorem centeredPiCharacterAt_pt_iSup {ι : Type u} [Finite ι] [Nonempty ι] {S : ι → Type u}
    {F : ∀ i, Filter (S i)} (hF : ∀ i, (F i).IsFree) :
    centeredPiCharacterAt (pt : FilterSpace (⨆ i, Filter.map (Sigma.mk i) (F i))) =
      ⨅ i : ι, centeredPiCharacterAt (pt : FilterSpace (F i)) := by
  have hFree : (⨆ i, Filter.map (Sigma.mk i) (F i)).IsFree :=
    PaperLib.Filter.isFree_iSup_map_sigmaMk hF
  rw [centeredPiCharacterAt_pt_eq_sInf_isCoinitial hFree]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun i ↦ ?_
    rw [centeredPiCharacterAt_pt_eq_sInf_isCoinitial (hF i)]
    refine le_csInf ⟨_, (F i).sets, ⟨isCoinitial_sets (hF i), isCentered_sets (hF i)⟩, rfl⟩ ?_
    rintro _ ⟨𝒞, ⟨h𝒞, hcent⟩, rfl⟩
    exact le_trans (csInf_le (OrderBot.bddBelow _)
      ⟨_, ⟨isCoinitial_iSup_of_component i h𝒞, PaperLib.Set.IsCentered.image hcent (Sigma.mk i)⟩,
        rfl⟩)
      (max_le_max_left _ mk_image_le)
  · refine le_csInf ⟨_, (⨆ i, Filter.map (Sigma.mk i) (F i)).sets,
      ⟨isCoinitial_sets hFree, isCentered_sets hFree⟩, rfl⟩ ?_
    rintro _ ⟨𝒞, ⟨h𝒞, hcent⟩, rfl⟩
    obtain ⟨i, hco_i, hcent_i⟩ := exists_coord_centered_of_isCentered_iSup h𝒞 hcent
    have hi_le : centeredPiCharacterAt (pt : FilterSpace (F i)) ≤ max Cardinal.aleph0 #𝒞 := by
      rw [centeredPiCharacterAt_pt_eq_sInf_isCoinitial (hF i)]
      exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨_, ⟨hco_i, hcent_i⟩, rfl⟩)
        (max_le_max_left _ mk_image_le)
    exact (ciInf_le (OrderBot.bddBelow _) i).trans hi_le

/-- **Finite-Sum Existence of Decreasing Local $\pi$-Base**: a finite sum of free
filters has a decreasing local $\pi$-base at `pt` iff some component does. -/
theorem hasDecreasingLocalPiBaseAt_pt_iSup_iff {ι : Type u} [Finite ι] [Nonempty ι]
    {S : ι → Type u} {F : ∀ i, Filter (S i)} (hF : ∀ i, (F i).IsFree) :
    HasDecreasingLocalPiBaseAt (pt : FilterSpace (⨆ i, Filter.map (Sigma.mk i) (F i))) ↔
      ∃ i : ι, HasDecreasingLocalPiBaseAt (pt : FilterSpace (F i)) := by
  have hFree : (⨆ i, Filter.map (Sigma.mk i) (F i)).IsFree :=
    PaperLib.Filter.isFree_iSup_map_sigmaMk hF
  rw [hasDecreasingLocalPiBaseAt_pt_iff_isCoinitial hFree]
  refine ⟨fun ⟨𝒞, h𝒞, hchain⟩ ↦ ?_, fun ⟨i, hdec⟩ ↦ ?_⟩
  · have hcent : PaperLib.Set.IsCentered 𝒞 :=
      PaperLib.Set.isCentered_of_isChain_of_nonempty hchain h𝒞.1
    obtain ⟨i, hco_i, -⟩ := exists_coord_centered_of_isCentered_iSup h𝒞 hcent
    exact ⟨i, (hasDecreasingLocalPiBaseAt_pt_iff_isCoinitial (hF i)).mpr
      ⟨_, hco_i, hchain.image_of_map_rel _ _ _ fun _ _ h ↦ Set.preimage_mono h⟩⟩
  · obtain ⟨𝒞, h𝒞, hchain⟩ := (hasDecreasingLocalPiBaseAt_pt_iff_isCoinitial (hF i)).mp hdec
    exact ⟨_, isCoinitial_iSup_of_component i h𝒞,
      hchain.image_of_map_rel _ _ _ fun _ _ h ↦ Set.image_mono h⟩

/-- **Finite-Sum Formula for $\pi\chi_d$**: when a nonempty finite sum of free filters
admits a decreasing local $\pi$-base at `pt`, $\pi\chi_d$ equals the minimum over components in
which it exists. -/
theorem decreasingPiCharacterAt_pt_iSup {ι : Type u} [Finite ι] [Nonempty ι] {S : ι → Type u}
    {F : ∀ i, Filter (S i)} (hF : ∀ i, (F i).IsFree)
    (hdec : ∃ i : ι, HasDecreasingLocalPiBaseAt (pt : FilterSpace (F i))) :
    decreasingPiCharacterAt (pt : FilterSpace (⨆ i, Filter.map (Sigma.mk i) (F i))) =
      sInf {decreasingPiCharacterAt (pt : FilterSpace (F i)) |
        (i : ι) (_ : HasDecreasingLocalPiBaseAt (pt : FilterSpace (F i)))} := by
  have hFree : (⨆ i, Filter.map (Sigma.mk i) (F i)).IsFree :=
    PaperLib.Filter.isFree_iSup_map_sigmaMk hF
  have hdec_sum : HasDecreasingLocalPiBaseAt
      (pt : FilterSpace (⨆ i, Filter.map (Sigma.mk i) (F i))) :=
    (hasDecreasingLocalPiBaseAt_pt_iSup_iff hF).mpr hdec
  rw [decreasingPiCharacterAt_pt_eq_sInf_isCoinitial hFree hdec_sum]
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, hi₀⟩ := hdec
    refine le_csInf ⟨_, i₀, hi₀, rfl⟩ ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨𝒞, h𝒞, hchain, hcard⟩ :=
      exists_isLocalPiBaseAt_decreasingPiCharacterAt hi
    let 𝒞_S : Set (Set (S i)) := trace '' 𝒞
    have h𝒞_co : PaperLib.Filter.IsCoinitial (F i) 𝒞_S :=
      (isCoinitial_iff_trace_localPiBase (hF i)).mp h𝒞 |>.2
    have h𝒞_ch : IsChain (· ⊆ ·) 𝒞_S := isChain_trace hchain
    exact le_trans (csInf_le (OrderBot.bddBelow _)
      ⟨_, ⟨isCoinitial_iSup_of_component i h𝒞_co,
        h𝒞_ch.image_of_map_rel _ _ _ fun _ _ h ↦ Set.image_mono h⟩, rfl⟩)
      ((max_le_max_left _ (mk_image_le.trans mk_image_le)).trans_eq hcard)
  · obtain ⟨𝒞₀, h𝒞₀, hch₀⟩ := (hasDecreasingLocalPiBaseAt_pt_iff_isCoinitial hFree).mp hdec_sum
    refine le_csInf ⟨_, 𝒞₀, ⟨h𝒞₀, hch₀⟩, rfl⟩ ?_
    rintro _ ⟨𝒞, ⟨h𝒞, hchain⟩, rfl⟩
    have hcent : PaperLib.Set.IsCentered 𝒞 :=
      PaperLib.Set.isCentered_of_isChain_of_nonempty hchain h𝒞.1
    obtain ⟨i, hco_i, -⟩ := exists_coord_centered_of_isCentered_iSup h𝒞 hcent
    have hch_i : IsChain (· ⊆ ·) ((fun T ↦ Sigma.mk i ⁻¹' T) '' 𝒞) :=
      hchain.image_of_map_rel _ _ _ fun _ _ h ↦ Set.preimage_mono h
    have hi : HasDecreasingLocalPiBaseAt (pt : FilterSpace (F i)) :=
      (hasDecreasingLocalPiBaseAt_pt_iff_isCoinitial (hF i)).mpr ⟨_, hco_i, hch_i⟩
    have hi_le : decreasingPiCharacterAt (pt : FilterSpace (F i)) ≤ max Cardinal.aleph0 #𝒞 := by
      rw [decreasingPiCharacterAt_pt_eq_sInf_isCoinitial (hF i) hi]
      exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨_, ⟨hco_i, hch_i⟩, rfl⟩)
        (max_le_max_left _ mk_image_le)
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨i, hi, rfl⟩) hi_le

private abbrev boolType (S₀ S₁ : Type u) (b : ULift.{u} Bool) : Type u :=
  Bool.rec S₀ S₁ b.down

private def boolFilter {S₀ S₁ : Type u} (F₀ : Filter S₀) (F₁ : Filter S₁) :
    ∀ b : ULift.{u} Bool, Filter (boolType S₀ S₁ b)
  | ⟨false⟩ => F₀
  | ⟨true⟩ => F₁

private lemma isFree_boolFilter {S₀ S₁ : Type u} {F₀ : Filter S₀} {F₁ : Filter S₁}
    (h₀ : F₀.IsFree) (h₁ : F₁.IsFree) : ∀ b : ULift.{u} Bool, (boolFilter F₀ F₁ b).IsFree
  | ⟨false⟩ => h₀
  | ⟨true⟩ => h₁

private def sumEquivSigma {S₀ S₁ : Type u} :
    S₀ ⊕ S₁ ≃ Σ b : ULift.{u} Bool, boolType S₀ S₁ b where
  toFun s := match s with
    | Sum.inl a => ⟨ULift.up false, a⟩
    | Sum.inr b => ⟨ULift.up true, b⟩
  invFun p := match p with
    | ⟨⟨false⟩, a⟩ => Sum.inl a
    | ⟨⟨true⟩, b⟩ => Sum.inr b
  left_inv s := by cases s <;> rfl
  right_inv p := by rcases p with ⟨⟨_ | _⟩, _⟩ <;> rfl

private lemma map_sumEquivSigma_sum {S₀ S₁ : Type u} (F₀ : Filter S₀) (F₁ : Filter S₁) :
    Filter.map sumEquivSigma (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁) =
      ⨆ b : ULift.{u} Bool, Filter.map (Sigma.mk b) (boolFilter F₀ F₁ b) := by
  rw [Filter.map_sup, Filter.map_map, Filter.map_map]
  have hinl : Filter.map (⇑(sumEquivSigma (S₀ := S₀) (S₁ := S₁)) ∘ Sum.inl) F₀ =
      Filter.map (Sigma.mk (ULift.up false)) (boolFilter F₀ F₁ (ULift.up false)) := by
    ext A
    simp [sumEquivSigma, boolFilter]
    rfl
  have hinr : Filter.map (⇑(sumEquivSigma (S₀ := S₀) (S₁ := S₁)) ∘ Sum.inr) F₁ =
      Filter.map (Sigma.mk (ULift.up true)) (boolFilter F₀ F₁ (ULift.up true)) := by
    ext A
    simp [sumEquivSigma, boolFilter]
    rfl
  rw [hinl, hinr]
  refine le_antisymm (sup_le ?_ ?_) (iSup_le ?_)
  · exact le_iSup (fun b ↦ Filter.map (Sigma.mk b) (boolFilter F₀ F₁ b)) (ULift.up false)
  · exact le_iSup (fun b ↦ Filter.map (Sigma.mk b) (boolFilter F₀ F₁ b)) (ULift.up true)
  · rintro ⟨_ | _⟩
    · exact le_sup_left
    · exact le_sup_right

private def homeomorphFilterSpaceMap {S T : Type u} (e : S ≃ T) (F : Filter S) :
    FilterSpace F ≃ₜ FilterSpace (Filter.map e F) :=
  let f : FilterSpace F → FilterSpace (Filter.map e F) := fun x ↦ match x.toOption with
    | none => pt
    | some s => of (e s)
  let g : FilterSpace (Filter.map e F) → FilterSpace F := fun y ↦ match y.toOption with
    | none => pt
    | some t => of (e.symm t)
  { toFun := f
    invFun := g
    left_inv := fun x ↦ by rcases x with ⟨_ | s⟩ <;> simp [f, g, pt, of]
    right_inv := fun y ↦ by rcases y with ⟨_ | t⟩ <;> simp [f, g, pt, of]
    continuous_toFun := by
      rw [continuous_def]
      intro U hUo
      have hpre : trace (f ⁻¹' U) = e ⁻¹' trace U := by
        ext s
        simp [f, trace, of]
      rw [isOpen_iff]
      intro hpt
      rw [hpre]
      exact hUo (by simpa [f, pt] using hpt)
    continuous_invFun := by
      rw [continuous_def]
      intro U hUo
      have hpre : trace (g ⁻¹' U) = e.symm ⁻¹' trace U := by
        ext t
        simp [g, trace, of]
      rw [isOpen_iff]
      intro hpt
      rw [hpre, Filter.mem_map, ← Set.preimage_comp]
      simpa [Function.comp_def] using hUo (by simpa [g, pt] using hpt) }

private lemma homeomorphFilterSpaceMap_pt {S T : Type u} (e : S ≃ T) (F : Filter S) :
    homeomorphFilterSpaceMap e F pt = pt :=
  rfl

/-- **Binary-Sum Formula for $\pi\chi$**:
$\pi\chi(p, X(F_0 \oplus F_1)) = \min\{\pi\chi(p_0, X(F_0)), \pi\chi(p_1, X(F_1))\}$. -/
theorem piCharacterAt_pt_sum {S₀ S₁ : Type u} {F₀ : Filter S₀} {F₁ : Filter S₁}
    (h₀ : F₀.IsFree) (h₁ : F₁.IsFree) :
    piCharacterAt (pt : FilterSpace (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)) =
      min (piCharacterAt (pt : FilterSpace F₀)) (piCharacterAt (pt : FilterSpace F₁)) := by
  let e := homeomorphFilterSpaceMap (sumEquivSigma (S₀ := S₀) (S₁ := S₁))
    (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)
  rw [PaperLib.Topology.IsOpenEmbedding.piCharacterAt_eq e.isOpenEmbedding pt,
    homeomorphFilterSpaceMap_pt, map_sumEquivSigma_sum]
  rw [piCharacterAt_pt_iSup (isFree_boolFilter h₀ h₁)]
  refine le_antisymm (le_min ?_ ?_) (le_ciInf fun ⟨b⟩ ↦ ?_)
  · exact (ciInf_le (OrderBot.bddBelow _) (ULift.up false)).trans_eq rfl
  · exact (ciInf_le (OrderBot.bddBelow _) (ULift.up true)).trans_eq rfl
  · cases b
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- **Binary-Sum Formula for $\pi\chi_c$**:
$\pi\chi_c(p, X(F_0 \oplus F_1)) = \min\{\pi\chi_c(p_0, X(F_0)), \pi\chi_c(p_1, X(F_1))\}$. -/
theorem centeredPiCharacterAt_pt_sum {S₀ S₁ : Type u} {F₀ : Filter S₀} {F₁ : Filter S₁}
    (h₀ : F₀.IsFree) (h₁ : F₁.IsFree) :
    centeredPiCharacterAt (pt : FilterSpace (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)) =
      min (centeredPiCharacterAt (pt : FilterSpace F₀))
        (centeredPiCharacterAt (pt : FilterSpace F₁)) := by
  let e := homeomorphFilterSpaceMap (sumEquivSigma (S₀ := S₀) (S₁ := S₁))
    (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)
  rw [PaperLib.Topology.IsOpenEmbedding.centeredPiCharacterAt_eq e.isOpenEmbedding pt,
    homeomorphFilterSpaceMap_pt, map_sumEquivSigma_sum]
  rw [centeredPiCharacterAt_pt_iSup (isFree_boolFilter h₀ h₁)]
  refine le_antisymm (le_min ?_ ?_) (le_ciInf fun ⟨b⟩ ↦ ?_)
  · exact (ciInf_le (OrderBot.bddBelow _) (ULift.up false)).trans_eq rfl
  · exact (ciInf_le (OrderBot.bddBelow _) (ULift.up true)).trans_eq rfl
  · cases b
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- **Binary-Sum Existence of Decreasing Local $\pi$-Base**. -/
theorem hasDecreasingLocalPiBaseAt_pt_sum_iff {S₀ S₁ : Type u} {F₀ : Filter S₀} {F₁ : Filter S₁}
    (h₀ : F₀.IsFree) (h₁ : F₁.IsFree) :
    HasDecreasingLocalPiBaseAt
        (pt : FilterSpace (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)) ↔
      HasDecreasingLocalPiBaseAt (pt : FilterSpace F₀) ∨
        HasDecreasingLocalPiBaseAt (pt : FilterSpace F₁) := by
  let e := homeomorphFilterSpaceMap (sumEquivSigma (S₀ := S₀) (S₁ := S₁))
    (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)
  rw [PaperLib.Topology.IsOpenEmbedding.hasDecreasingLocalPiBaseAt_iff e.isOpenEmbedding pt,
    homeomorphFilterSpaceMap_pt, map_sumEquivSigma_sum,
    hasDecreasingLocalPiBaseAt_pt_iSup_iff (isFree_boolFilter h₀ h₁)]
  refine ⟨?_, fun h ↦ h.elim (fun h ↦ ⟨⟨false⟩, h⟩) (fun h ↦ ⟨⟨true⟩, h⟩)⟩
  rintro ⟨⟨_ | _⟩, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **Binary-Sum Formula for $\pi\chi_d$** when both components admit decreasing
local $\pi$-bases. -/
theorem decreasingPiCharacterAt_pt_sum_of_both {S₀ S₁ : Type u} {F₀ : Filter S₀} {F₁ : Filter S₁}
    (h₀ : F₀.IsFree) (h₁ : F₁.IsFree)
    (hd₀ : HasDecreasingLocalPiBaseAt (pt : FilterSpace F₀))
    (hd₁ : HasDecreasingLocalPiBaseAt (pt : FilterSpace F₁)) :
    decreasingPiCharacterAt (pt : FilterSpace (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)) =
      min (decreasingPiCharacterAt (pt : FilterSpace F₀))
        (decreasingPiCharacterAt (pt : FilterSpace F₁)) := by
  let e := homeomorphFilterSpaceMap (sumEquivSigma (S₀ := S₀) (S₁ := S₁))
    (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)
  have hd : HasDecreasingLocalPiBaseAt
      (pt : FilterSpace (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)) :=
    (hasDecreasingLocalPiBaseAt_pt_sum_iff h₀ h₁).mpr (Or.inl hd₀)
  rw [PaperLib.Topology.IsOpenEmbedding.decreasingPiCharacterAt_eq e.isOpenEmbedding pt hd,
    homeomorphFilterSpaceMap_pt, map_sumEquivSigma_sum,
    decreasingPiCharacterAt_pt_iSup (isFree_boolFilter h₀ h₁) ⟨⟨false⟩, hd₀⟩]
  refine le_antisymm (le_min ?_ ?_) (le_csInf ⟨_, ⟨false⟩, hd₀, rfl⟩ ?_)
  · exact csInf_le (OrderBot.bddBelow _) ⟨⟨false⟩, hd₀, rfl⟩
  · exact csInf_le (OrderBot.bddBelow _) ⟨⟨true⟩, hd₁, rfl⟩
  · rintro _ ⟨⟨_ | _⟩, _, rfl⟩
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- **Binary-Sum Formula for $\pi\chi_d$** when only the left component admits a
decreasing local $\pi$-base. -/
theorem decreasingPiCharacterAt_pt_sum_of_left {S₀ S₁ : Type u} {F₀ : Filter S₀} {F₁ : Filter S₁}
    (h₀ : F₀.IsFree) (h₁ : F₁.IsFree)
    (hd₀ : HasDecreasingLocalPiBaseAt (pt : FilterSpace F₀))
    (hnd₁ : ¬ HasDecreasingLocalPiBaseAt (pt : FilterSpace F₁)) :
    decreasingPiCharacterAt (pt : FilterSpace (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)) =
      decreasingPiCharacterAt (pt : FilterSpace F₀) := by
  let e := homeomorphFilterSpaceMap (sumEquivSigma (S₀ := S₀) (S₁ := S₁))
    (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)
  have hd : HasDecreasingLocalPiBaseAt
      (pt : FilterSpace (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)) :=
    (hasDecreasingLocalPiBaseAt_pt_sum_iff h₀ h₁).mpr (Or.inl hd₀)
  rw [PaperLib.Topology.IsOpenEmbedding.decreasingPiCharacterAt_eq e.isOpenEmbedding pt hd,
    homeomorphFilterSpaceMap_pt, map_sumEquivSigma_sum,
    decreasingPiCharacterAt_pt_iSup (isFree_boolFilter h₀ h₁) ⟨⟨false⟩, hd₀⟩]
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨⟨false⟩, hd₀, rfl⟩)
    (le_csInf ⟨_, ⟨false⟩, hd₀, rfl⟩ ?_)
  rintro _ ⟨⟨_ | _⟩, hdi, rfl⟩
  · exact le_rfl
  · exact False.elim (hnd₁ hdi)

/-- **Binary-Sum Formula for $\pi\chi_d$** when only the right component admits a
decreasing local $\pi$-base. -/
theorem decreasingPiCharacterAt_pt_sum_of_right {S₀ S₁ : Type u} {F₀ : Filter S₀} {F₁ : Filter S₁}
    (h₀ : F₀.IsFree) (h₁ : F₁.IsFree)
    (hnd₀ : ¬ HasDecreasingLocalPiBaseAt (pt : FilterSpace F₀))
    (hd₁ : HasDecreasingLocalPiBaseAt (pt : FilterSpace F₁)) :
    decreasingPiCharacterAt (pt : FilterSpace (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)) =
      decreasingPiCharacterAt (pt : FilterSpace F₁) := by
  let e := homeomorphFilterSpaceMap (sumEquivSigma (S₀ := S₀) (S₁ := S₁))
    (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)
  have hd : HasDecreasingLocalPiBaseAt
      (pt : FilterSpace (Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁)) :=
    (hasDecreasingLocalPiBaseAt_pt_sum_iff h₀ h₁).mpr (Or.inr hd₁)
  rw [PaperLib.Topology.IsOpenEmbedding.decreasingPiCharacterAt_eq e.isOpenEmbedding pt hd,
    homeomorphFilterSpaceMap_pt, map_sumEquivSigma_sum,
    decreasingPiCharacterAt_pt_iSup (isFree_boolFilter h₀ h₁) ⟨⟨true⟩, hd₁⟩]
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨⟨true⟩, hd₁, rfl⟩)
    (le_csInf ⟨_, ⟨true⟩, hd₁, rfl⟩ ?_)
  rintro _ ⟨⟨_ | _⟩, hdi, rfl⟩
  · exact False.elim (hnd₀ hdi)
  · exact le_rfl

end FiniteSumLemmas

section UltrafilterSumAndSpace

/-- **Ultrafilter-Sum Linked Upper Bound**:
$\pi\chi_l(p, X(\mathcal{U} \oplus \mathcal{F})) \le
\min\{\chi(\mathcal{U}), \pi\chi_l(p_1, X(\mathcal{F}))\}$. -/
theorem linkedPiCharacterAt_pt_ultrafilter_sum_le {S₀ S₁ : Type u} (U : Ultrafilter S₀)
    (hU : U.IsFree) {F : Filter S₁} (hF : F.IsFree) :
    linkedPiCharacterAt
        (pt : FilterSpace (Filter.map Sum.inl (U : Filter S₀) ⊔ Filter.map Sum.inr F)) ≤
      min (PaperLib.Ultrafilter.character U) (linkedPiCharacterAt (pt : FilterSpace F)) := by
  have hFree : (Filter.map Sum.inl (U : Filter S₀) ⊔ Filter.map Sum.inr F).IsFree :=
    PaperLib.Filter.isFree_sum (PaperLib.Ultrafilter.isFree_coe_iff.mpr hU) hF
  rw [linkedPiCharacterAt_pt_eq_sInf_isCoinitial hFree]
  refine le_min ?_ ?_
  · obtain ⟨ℬ, hℬ_base, hℬ_card⟩ := PaperLib.Filter.exists_isBaseFor_character (U : Filter S₀)
    have hℬ_co : PaperLib.Filter.IsCoinitial (U : Filter S₀) ℬ :=
      PaperLib.Filter.IsBaseFor.isCoinitial hℬ_base
    have hlink : PaperLib.Set.IsLinked ℬ := fun A hA B hB ↦
      Filter.nonempty_of_mem (Filter.inter_mem (hℬ_base.1 hA) (hℬ_base.1 hB))
    let 𝒞 : Set (Set (S₀ ⊕ S₁)) := (fun A ↦ Sum.inl '' A) '' ℬ
    have h𝒞_co : PaperLib.Filter.IsCoinitial
        (Filter.map Sum.inl (U : Filter S₀) ⊔ Filter.map Sum.inr F) 𝒞 := by
      refine ⟨?_, fun V hV ↦ ?_⟩
      · rintro _ ⟨A, hA, rfl⟩
        exact (hℬ_co.1 A hA).image Sum.inl
      · rw [Filter.mem_sup, Filter.mem_map, Filter.mem_map] at hV
        obtain ⟨A, hAℬ, hAV⟩ := hℬ_co.2 (Sum.inl ⁻¹' V) hV.1
        exact ⟨Sum.inl '' A, ⟨A, hAℬ, rfl⟩, Set.image_subset_iff.mpr hAV⟩
    exact le_trans
      (csInf_le (OrderBot.bddBelow _)
        ⟨𝒞, ⟨h𝒞_co, PaperLib.Set.IsLinked.image hlink Sum.inl⟩, rfl⟩)
      ((max_le_max_left _ mk_image_le).trans_eq hℬ_card)
  · obtain ⟨ℬ, hℬ, hlink, hcard⟩ :=
      exists_isLocalPiBaseAt_linkedPiCharacterAt (pt : FilterSpace F)
    have hℬ_co : PaperLib.Filter.IsCoinitial F (trace '' ℬ) :=
      (isCoinitial_iff_trace_localPiBase hF).mp hℬ |>.2
    have htr_link : PaperLib.Set.IsLinked (trace '' ℬ) :=
      isLinked_trace_of_isOpen hF (fun B hB ↦ hℬ.isOpen hB) hlink
    let 𝒞 : Set (Set (S₀ ⊕ S₁)) := (fun A ↦ Sum.inr '' A) '' (trace '' ℬ)
    have h𝒞_co : PaperLib.Filter.IsCoinitial
        (Filter.map Sum.inl (U : Filter S₀) ⊔ Filter.map Sum.inr F) 𝒞 := by
      refine ⟨?_, fun V hV ↦ ?_⟩
      · rintro _ ⟨A, hA, rfl⟩
        exact (hℬ_co.1 A hA).image Sum.inr
      · rw [Filter.mem_sup, Filter.mem_map, Filter.mem_map] at hV
        obtain ⟨A, hA, hAV⟩ := hℬ_co.2 (Sum.inr ⁻¹' V) hV.2
        exact ⟨Sum.inr '' A, ⟨A, hA, rfl⟩, Set.image_subset_iff.mpr hAV⟩
    exact le_trans
      (csInf_le (OrderBot.bddBelow _)
        ⟨𝒞, ⟨h𝒞_co, PaperLib.Set.IsLinked.image htr_link Sum.inr⟩, rfl⟩)
      ((max_le_max_left _ (mk_image_le.trans mk_image_le)).trans_eq hcard)

/-- **Ultrafilter-Sum Linked Lower Bound**:
$\min\{\chi(\mathcal{U}), \pi\chi(p_1, X(\mathcal{F}))\} \le
\pi\chi_l(p, X(\mathcal{U} \oplus \mathcal{F}))$. -/
theorem le_linkedPiCharacterAt_pt_ultrafilter_sum {S₀ S₁ : Type u} (U : Ultrafilter S₀)
    (hU : U.IsFree) {F : Filter S₁} (hF : F.IsFree) :
    min (PaperLib.Ultrafilter.character U) (piCharacterAt (pt : FilterSpace F)) ≤
      linkedPiCharacterAt
        (pt : FilterSpace (Filter.map Sum.inl (U : Filter S₀) ⊔ Filter.map Sum.inr F)) := by
  classical
  have hFree : (Filter.map Sum.inl (U : Filter S₀) ⊔ Filter.map Sum.inr F).IsFree :=
    PaperLib.Filter.isFree_sum (PaperLib.Ultrafilter.isFree_coe_iff.mpr hU) hF
  by_contra! hlt
  obtain ⟨ℬ, hℬ, hlink, hcard⟩ := exists_isLocalPiBaseAt_linkedPiCharacterAt
    (pt : FilterSpace (Filter.map Sum.inl (U : Filter S₀) ⊔ Filter.map Sum.inr F))
  let 𝒯 : Set (Set (S₀ ⊕ S₁)) := trace '' ℬ
  have h𝒯_co := (isCoinitial_iff_trace_localPiBase hFree).mp hℬ |>.2
  have h𝒯_link : PaperLib.Set.IsLinked 𝒯 :=
    isLinked_trace_of_isOpen hFree (fun B hB ↦ hℬ.isOpen hB) hlink
  have h𝒯_le :
      max Cardinal.aleph0 #𝒯 < min (PaperLib.Ultrafilter.character U)
        (piCharacterAt (pt : FilterSpace F)) :=
    (max_le_max_left _ mk_image_le).trans_lt (hcard.symm ▸ hlt)
  let 𝒯₁ : Set (Set S₁) := {Sum.inr ⁻¹' T | (T ∈ 𝒯) (_ : (Sum.inr ⁻¹' T).Nonempty)}
  have h𝒯₁_card : #𝒯₁ ≤ #𝒯 := by
    let φ : {T : ↥𝒯 // (Sum.inr ⁻¹' T.1).Nonempty} → 𝒯₁ := fun T ↦
      ⟨Sum.inr ⁻¹' T.1.1, T.1.1, T.1.2, T.2, rfl⟩
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨_, T, hT𝒯, hne, rfl⟩
      exact ⟨⟨⟨T, hT𝒯⟩, hne⟩, rfl⟩
    exact (Cardinal.mk_le_of_surjective hφ_surj).trans (Cardinal.mk_subtype_le _)
  have hnot_co₁ : ¬ PaperLib.Filter.IsCoinitial F 𝒯₁ := by
    intro hco₁
    have hle₁ : piCharacterAt (pt : FilterSpace F) ≤ max Cardinal.aleph0 #𝒯 := by
      rw [piCharacterAt_pt_eq_sInf_isCoinitial hF]
      exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨𝒯₁, hco₁, rfl⟩)
        (max_le_max_left _ h𝒯₁_card)
    exact (hle₁.trans_lt (h𝒯_le.trans_le (min_le_right _ _))).false
  have hco₁_fail : ¬ ∀ A ∈ F, ∃ T₁ ∈ 𝒯₁, T₁ ⊆ A := fun hcov ↦
    hnot_co₁ ⟨by rintro _ ⟨_, _, hne, rfl⟩; exact hne, hcov⟩
  push Not at hco₁_fail
  obtain ⟨A₁, hA₁F, hA₁no⟩ := hco₁_fail
  let 𝒯₀ : Set (Set S₀) := {Sum.inl ⁻¹' T | (T ∈ 𝒯) (_ : T ⊆ Set.range Sum.inl)}
  have h𝒯₀_co : PaperLib.Filter.IsCoinitial (U : Filter S₀) 𝒯₀ := by
    refine ⟨?_, fun A₀ hA₀U ↦ ?_⟩
    · rintro _ ⟨T, hT𝒯, hTrng, rfl⟩
      obtain ⟨x, hxT⟩ := h𝒯_co.1 T hT𝒯
      obtain ⟨s, rfl⟩ := hTrng hxT
      exact ⟨s, hxT⟩
    · let V : Set (S₀ ⊕ S₁) := Sum.inl '' A₀ ∪ Sum.inr '' A₁
      have hV_mem : V ∈ Filter.map Sum.inl (U : Filter S₀) ⊔ Filter.map Sum.inr F := by
        rw [Filter.mem_sup, Filter.mem_map, Filter.mem_map]
        refine ⟨Filter.mem_of_superset hA₀U fun s hs ↦ Or.inl ⟨s, hs, rfl⟩,
          Filter.mem_of_superset hA₁F fun s hs ↦ Or.inr ⟨s, hs, rfl⟩⟩
      obtain ⟨T, hT𝒯, hTV⟩ := h𝒯_co.2 V hV_mem
      have hT_disj : Sum.inr ⁻¹' T = ∅ := by
        by_contra hne
        have hne' : (Sum.inr ⁻¹' T).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        apply hA₁no (Sum.inr ⁻¹' T) ⟨T, hT𝒯, hne', rfl⟩
        intro s hs
        rcases hTV hs with ⟨a, -, ha⟩ | ⟨b, hb, hb'⟩
        · exact absurd ha Sum.inl_ne_inr
        · exact (Sum.inr.inj hb') ▸ hb
      have hT_sub : T ⊆ Set.range Sum.inl := by
        intro x hxT
        rcases x with s | t
        · exact ⟨s, rfl⟩
        · exact False.elim (Set.notMem_empty t (hT_disj ▸ hxT))
      refine ⟨Sum.inl ⁻¹' T, ⟨T, hT𝒯, hT_sub, rfl⟩, fun s hs ↦ ?_⟩
      rcases hTV hs with ⟨a, ha, ha'⟩ | ⟨b, -, hb'⟩
      · exact (Sum.inl.inj ha') ▸ ha
      · exact absurd hb' Sum.inr_ne_inl
  have h𝒯₀_link : PaperLib.Set.IsLinked 𝒯₀ := by
    rintro _ ⟨T₁, hT₁𝒯, hT₁sub, rfl⟩ _ ⟨T₂, hT₂𝒯, _, rfl⟩
    obtain ⟨x, hx₁, hx₂⟩ := h𝒯_link T₁ hT₁𝒯 T₂ hT₂𝒯
    obtain ⟨s, rfl⟩ := hT₁sub hx₁
    exact ⟨s, hx₁, hx₂⟩
  have h𝒯₀_base : PaperLib.Filter.IsBaseFor (U : Filter S₀) 𝒯₀ :=
    PaperLib.Ultrafilter.isBaseFor_of_isCoinitial_of_isLinked h𝒯₀_co h𝒯₀_link
  have h𝒯₀_card : #𝒯₀ ≤ #𝒯 := by
    let φ : {T : ↥𝒯 // T.1 ⊆ Set.range Sum.inl} → 𝒯₀ := fun T ↦
      ⟨Sum.inl ⁻¹' T.1.1, T.1.1, T.1.2, T.2, rfl⟩
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨_, T, hT𝒯, hsub, rfl⟩
      exact ⟨⟨⟨T, hT𝒯⟩, hsub⟩, rfl⟩
    exact (Cardinal.mk_le_of_surjective hφ_surj).trans (Cardinal.mk_subtype_le _)
  have hU_le : PaperLib.Ultrafilter.character U ≤ max Cardinal.aleph0 #𝒯 :=
    (PaperLib.Filter.character_le_max_aleph0_of_isBaseFor h𝒯₀_base).trans
      (max_le_max_left _ h𝒯₀_card)
  exact (hU_le.trans_lt (h𝒯_le.trans_le (min_le_left _ _))).false

/-- **Uniform Ultrafilter Space Invariants**: if $\mathcal{U}$ is a uniform
ultrafilter on an infinite type $S$, then at the non-isolated point `pt` of $X(\mathcal{U})$,
$\pi\chi = \#S$, $\pi\chi_l = \pi\chi_c = \chi(\mathcal{U})$, and no decreasing local $\pi$-base
exists. -/
theorem piCharactersAt_pt_ultrafilter {S : Type u} [Infinite S] (U : Ultrafilter S)
    (hU : PaperLib.Ultrafilter.IsUniform U) :
    piCharacterAt (pt : FilterSpace (U : Filter S)) = #S ∧
      linkedPiCharacterAt (pt : FilterSpace (U : Filter S)) = PaperLib.Ultrafilter.character U ∧
      centeredPiCharacterAt (pt : FilterSpace (U : Filter S)) = PaperLib.Ultrafilter.character U ∧
      ¬ HasDecreasingLocalPiBaseAt (pt : FilterSpace (U : Filter S)) := by
  have hFree : (U : Filter S).IsFree :=
    PaperLib.Ultrafilter.isFree_coe_iff.mpr (PaperLib.Ultrafilter.IsUniform.isFree hU)
  have hpi : piCharacterAt (pt : FilterSpace (U : Filter S)) = #S := by
    refine le_antisymm ?_ ?_
    · rw [piCharacterAt_pt_eq_sInf_isCoinitial hFree]
      let 𝒞 : Set (Set S) := Set.range fun s : S ↦ ({s} : Set S)
      have h𝒞_co : PaperLib.Filter.IsCoinitial (U : Filter S) 𝒞 := by
        refine ⟨by rintro _ ⟨s, rfl⟩; exact Set.singleton_nonempty s, fun A hA ↦ ?_⟩
        obtain ⟨s, hs⟩ := Filter.nonempty_of_mem hA
        exact ⟨{s}, Set.mem_range_self s, Set.singleton_subset_iff.mpr hs⟩
      exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨𝒞, h𝒞_co, rfl⟩)
        (max_le (Cardinal.aleph0_le_mk S) Cardinal.mk_range_le)
    · rw [piCharacterAt_pt_eq_sInf_isCoinitial hFree]
      refine le_csInf ⟨_, (U : Filter S).sets, isCoinitial_sets hFree, rfl⟩ ?_
      rintro _ ⟨𝒞, h𝒞, rfl⟩
      by_contra! hlt
      have h𝒞_lt : #𝒞 < #S := (le_max_right Cardinal.aleph0 #𝒞).trans_lt hlt
      choose pick hpick using fun A : ↥𝒞 ↦ h𝒞.1 A.1 A.2
      let C : Set S := Set.range pick
      have hC_lt : #C < #S := Cardinal.mk_range_le.trans_lt h𝒞_lt
      have hCc_mem : Cᶜ ∈ U := by
        by_contra hCc_not
        have hC_mem : C ∈ U := (Ultrafilter.compl_notMem_iff.mp hCc_not)
        exact hC_lt.ne (hU C hC_mem)
      obtain ⟨A, hA𝒞, hACc⟩ := h𝒞.2 Cᶜ hCc_mem
      exact hACc (hpick ⟨A, hA𝒞⟩) (Set.mem_range_self (⟨A, hA𝒞⟩ : ↥𝒞))
  have hlink :
      linkedPiCharacterAt (pt : FilterSpace (U : Filter S)) = PaperLib.Ultrafilter.character U := by
    refine le_antisymm ?_ ?_
    · rw [linkedPiCharacterAt_pt_eq_sInf_isCoinitial hFree]
      obtain ⟨ℬ, hℬ_base, hℬ_card⟩ := PaperLib.Filter.exists_isBaseFor_character (U : Filter S)
      have hℬ_link : PaperLib.Set.IsLinked ℬ := fun A hA B hB ↦
        Filter.nonempty_of_mem (Filter.inter_mem (hℬ_base.1 hA) (hℬ_base.1 hB))
      rw [← PaperLib.Ultrafilter.character_coe, ← hℬ_card]
      exact csInf_le (OrderBot.bddBelow _)
        ⟨ℬ, ⟨PaperLib.Filter.IsBaseFor.isCoinitial hℬ_base, hℬ_link⟩, rfl⟩
    · rw [linkedPiCharacterAt_pt_eq_sInf_isCoinitial hFree]
      refine le_csInf ⟨_, (U : Filter S).sets, ⟨isCoinitial_sets hFree, isLinked_sets hFree⟩,
        rfl⟩ ?_
      rintro _ ⟨𝒞, ⟨h𝒞_co, h𝒞_link⟩, rfl⟩
      exact PaperLib.Filter.character_le_max_aleph0_of_isBaseFor
        (PaperLib.Ultrafilter.isBaseFor_of_isCoinitial_of_isLinked h𝒞_co h𝒞_link)
  have hcent :
      centeredPiCharacterAt (pt : FilterSpace (U : Filter S)) =
        PaperLib.Ultrafilter.character U := by
    refine le_antisymm ?_ ?_
    · rw [centeredPiCharacterAt_pt_eq_sInf_character hFree]
      exact csInf_le (OrderBot.bddBelow _) ⟨(U : Filter S), U.neBot, le_rfl, rfl⟩
    · exact hlink ▸ linkedPiCharacterAt_le_centeredPiCharacterAt _
  have hndec : ¬ HasDecreasingLocalPiBaseAt (pt : FilterSpace (U : Filter S)) := by
    intro hdec
    have hle : PaperLib.Ultrafilter.character U ≤ #S := by
      calc PaperLib.Ultrafilter.character U =
            centeredPiCharacterAt (pt : FilterSpace (U : Filter S)) := hcent.symm
        _ ≤ decreasingPiCharacterAt (pt : FilterSpace (U : Filter S)) :=
            centeredPiCharacterAt_le_decreasingPiCharacterAt hdec
        _ ≤ max Cardinal.aleph0 #(FilterSpace (U : Filter S)) :=
            decreasingPiCharacterAt_le_max_aleph0_mk hdec
        _ = max Cardinal.aleph0 #S := by rw [card_eq_mk hFree]
        _ = #S := max_eq_right (Cardinal.aleph0_le_mk S)
    exact (PaperLib.Ultrafilter.IsUniform.lt_character hU).not_ge hle
  exact ⟨hpi, hlink, hcent, hndec⟩

end UltrafilterSumAndSpace

end FilterSpace

end FilterSpaceDef

end PaperLib.TopologicalSpace
